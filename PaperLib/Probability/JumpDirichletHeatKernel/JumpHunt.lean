/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.JumpDirichletHeatKernel.DirichletForm
public import PaperLib.Probability.JumpDirichletHeatKernel.JumpProfile
public import PaperLib.Probability.JumpDirichletHeatKernel.SubMarkovKernel

import PaperLib.Probability.JumpDirichletHeatKernel.DomainGeometry
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Nonlocal Jump Dirichlet Forms and Pure-Jump Hunt Heat-Kernel Systems

Under standard Lean axioms, this module develops nonlocal jump Dirichlet forms and energy domains
over arbitrary measure spaces with a measurable nonnegative jump kernel density $J(x, y)$,
Beurling–Deny normal contraction calculus, compactly supported Lipschitz inclusion under general
Lévy and stable-type upper bounds with explicit unit tent witnesses, and the pure-jump Dirichlet
and Hunt killed heat-kernel predicates `PaperLib.ProbabilityTheory.IsJumpDirichletHeatKernel` and
`PaperLib.ProbabilityTheory.IsJumpHuntHeatKernel`.

## Main declarations

* `PaperLib.ProbabilityTheory.nonlocalJumpDirichletForm`,
  `PaperLib.ProbabilityTheory.nonlocalJumpDirichletDomain`: nonlocal bilinear jump Dirichlet form
  $\mathcal{E}_{J, D}(u, v) = \int_D \int_D (u(x) - u(y))(v(x) - v(y))\,J(x, y)\,d\mu(y)\,d\mu(x)$
  and maximal energy domain $\mathcal{F}_J(D)$ over an arbitrary measure space $(E, \mu)$ and jump
  kernel density $J : E \to E \to \mathbb{R}$, together with symmetry, nonnegativity, Fubini
  product representations, Cauchy–Schwarz, domain monotonicity, and Beurling–Deny normal
  contraction inequalities (`mem_nonlocalJumpDirichletDomain_comp`,
  `nonlocalJumpDirichletForm_comp_le`).
* `PaperLib.ProbabilityTheory.nonlocalEuclideanDirichletForm`,
  `PaperLib.ProbabilityTheory.nonlocalEuclideanDirichletDomain`: specialization to Euclidean
  stable-like jump kernels `stableLikeJumpKernel β α ψ κ`.
* `PaperLib.ProbabilityTheory.mem_nonlocalJumpDirichletDomain_of_lipschitzWith_of_levyBound`,
  `PaperLib.ProbabilityTheory.mem_nonlocalJumpDirichletDomain_of_lipschitzWith_of_rpow_le`,
  `PaperLib.ProbabilityTheory.mem_nonlocalEuclideanDirichletDomain_of_lipschitzWith`,
  `PaperLib.ProbabilityTheory.unitTentProfile`,
  `PaperLib.ProbabilityTheory.not_mem_nonlocalJumpDirichletDomain_coord_of_local_lower`,
  `PaperLib.ProbabilityTheory.not_mem_nonlocalEuclideanDirichletDomain_coord`: inclusion of
  compactly supported Lipschitz functions under general Lévy and stable-type upper bounds, explicit
  unit tent profile, and linear-coordinate exclusion under local lower bounds.
* `PaperLib.ProbabilityTheory.IsJumpDirichletHeatKernel`,
  `PaperLib.ProbabilityTheory.IsJumpHuntHeatKernel`: pure-jump Dirichlet heat-kernel predicate for
  arbitrary jump kernels $J$ and its canonical Euclidean Hunt specialization, generator uniqueness,
  Green-function domain monotonicity, exterior balayage transition probability lower bounds, and
  negative non-tautology witnesses.
-/

public section

open Filter MeasureTheory Set Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace PaperLib.ProbabilityTheory

/-! ### 1. General Nonlocal Jump Dirichlet Form and Energy Domain -/

section NonlocalJumpDirichletForm

/-- Nonlocal bilinear jump Dirichlet form
$\mathcal{E}_{J, D}(u, v) = \int_D \int_D (u(x) - u(y))(v(x) - v(y))\,J(x, y)\,d\mu(y)\,d\mu(x)$
for an arbitrary jump kernel density $J : E \to E \to \mathbb{R}$ on a measure space $(E, \mu)$. -/
@[expose] noncomputable def nonlocalJumpDirichletForm {E : Type*} [MeasurableSpace E]
    (J : E → E → ℝ) (D : Set E) (u v : E → ℝ) (μ : Measure E := by volume_tac) : ℝ :=
  ∫ x in D, ∫ y in D, (u x - u y) * (v x - v y) * J x y ∂μ ∂μ
/-- Maximal energy domain $\mathcal{F}_J(D)$ of measurable functions $u : E \to \mathbb{R}$ for
which $(x, y) \mapsto (u(x) - u(y))^2 J(x, y)$ is integrable on $D \times D$ with respect to
$\mu \otimes \mu$. -/
@[expose] def nonlocalJumpDirichletDomain {E : Type*} [MeasurableSpace E]
    (J : E → E → ℝ) (D : Set E) (μ : Measure E := by volume_tac) : Set (E → ℝ) :=
  {u | Measurable u ∧
    IntegrableOn (fun q : E × E ↦ (u q.1 - u q.2) ^ 2 * J q.1 q.2) (D ×ˢ D) (μ.prod μ)}

section GeneralExplicitAPI

variable {E : Type*} [MeasurableSpace E] (J : E → E → ℝ)

/-- Definitional unfolding of `nonlocalJumpDirichletForm`. -/
lemma nonlocalJumpDirichletForm_def (D : Set E) (u v : E → ℝ) (μ : Measure E) :
    nonlocalJumpDirichletForm J D u v μ =
      ∫ x in D, ∫ y in D, (u x - u y) * (v x - v y) * J x y ∂μ ∂μ := rfl
/-- Definitional unfolding of `nonlocalJumpDirichletDomain`. -/
lemma nonlocalJumpDirichletDomain_def (D : Set E) (μ : Measure E) :
    nonlocalJumpDirichletDomain J D μ =
      {u | Measurable u ∧
        IntegrableOn (fun q : E × E ↦ (u q.1 - u q.2) ^ 2 * J q.1 q.2) (D ×ˢ D) (μ.prod μ)} :=
  rfl
/-- Membership characterization for `nonlocalJumpDirichletDomain`. -/
@[simp, grind =]
lemma mem_nonlocalJumpDirichletDomain_iff (D : Set E) (μ : Measure E) (u : E → ℝ) :
    u ∈ nonlocalJumpDirichletDomain J D μ ↔
      Measurable u ∧
        IntegrableOn (fun q : E × E ↦ (u q.1 - u q.2) ^ 2 * J q.1 q.2) (D ×ˢ D) (μ.prod μ) :=
  Iff.rfl
/-- The nonlocal jump Dirichlet form vanishes when its left argument is zero. -/
@[simp] lemma nonlocalJumpDirichletForm_zero_left (D : Set E) (v : E → ℝ) (μ : Measure E) :
    nonlocalJumpDirichletForm J D 0 v μ = 0 := by
  simp [nonlocalJumpDirichletForm_def]
/-- The nonlocal jump Dirichlet form vanishes when its right argument is zero. -/
@[simp] lemma nonlocalJumpDirichletForm_zero_right (D : Set E) (u : E → ℝ) (μ : Measure E) :
    nonlocalJumpDirichletForm J D u 0 μ = 0 := by
  simp [nonlocalJumpDirichletForm_def]
/-- The nonlocal jump Dirichlet form vanishes when its left argument is constant. -/
@[simp] lemma nonlocalJumpDirichletForm_const_left (D : Set E) (c : ℝ) (v : E → ℝ)
    (μ : Measure E) : nonlocalJumpDirichletForm J D (fun _ ↦ c) v μ = 0 := by
  simp [nonlocalJumpDirichletForm_def]
/-- The nonlocal jump Dirichlet form vanishes when its right argument is constant. -/
@[simp] lemma nonlocalJumpDirichletForm_const_right (D : Set E) (u : E → ℝ) (c : ℝ)
    (μ : Measure E) : nonlocalJumpDirichletForm J D u (fun _ ↦ c) μ = 0 := by
  simp [nonlocalJumpDirichletForm_def]
/-- The nonlocal jump Dirichlet form over the empty domain vanishes identically. -/
@[simp] lemma nonlocalJumpDirichletForm_empty (u v : E → ℝ) (μ : Measure E) :
    nonlocalJumpDirichletForm J ∅ u v μ = 0 := by
  simp [nonlocalJumpDirichletForm_def]
/-- Symmetry $\mathcal{E}_{J, D}(u, v) = \mathcal{E}_{J, D}(v, u)$ of the nonlocal jump Dirichlet
form. -/
theorem nonlocalJumpDirichletForm_symm (D : Set E) (u v : E → ℝ) (μ : Measure E) :
    nonlocalJumpDirichletForm J D u v μ = nonlocalJumpDirichletForm J D v u μ := by
  simp only [nonlocalJumpDirichletForm_def]
  exact integral_congr_ae (ae_of_all _ fun x ↦ integral_congr_ae (ae_of_all _ fun y ↦ by ring))
/-- Left scalar homogeneity of `nonlocalJumpDirichletForm`. -/
lemma nonlocalJumpDirichletForm_const_mul_left (D : Set E) (c : ℝ) (u v : E → ℝ) (μ : Measure E) :
    nonlocalJumpDirichletForm J D (fun x ↦ c * u x) v μ =
      c * nonlocalJumpDirichletForm J D u v μ := by
  simp only [nonlocalJumpDirichletForm_def, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun x ↦
    integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; ring))
/-- Right scalar homogeneity of `nonlocalJumpDirichletForm`. -/
lemma nonlocalJumpDirichletForm_const_mul_right (D : Set E) (c : ℝ) (u v : E → ℝ) (μ : Measure E) :
    nonlocalJumpDirichletForm J D u (fun x ↦ c * v x) μ =
      c * nonlocalJumpDirichletForm J D u v μ := by
  rw [nonlocalJumpDirichletForm_symm, nonlocalJumpDirichletForm_const_mul_left,
    nonlocalJumpDirichletForm_symm]
/-- The zero function belongs to `nonlocalJumpDirichletDomain`. -/
lemma zero_mem_nonlocalJumpDirichletDomain (D : Set E) (μ : Measure E) :
    (0 : E → ℝ) ∈ nonlocalJumpDirichletDomain J D μ := by
  refine ⟨measurable_const, ?_⟩; simp
/-- Every constant function belongs to `nonlocalJumpDirichletDomain`. -/
lemma const_mem_nonlocalJumpDirichletDomain (D : Set E) (c : ℝ) (μ : Measure E) :
    (fun _ ↦ c) ∈ nonlocalJumpDirichletDomain J D μ := by
  refine ⟨measurable_const, ?_⟩; simp

end GeneralExplicitAPI

section GeneralImplicitAlgebra

variable {E : Type*} [MeasurableSpace E] {J : E → E → ℝ} {D : Set E} {μ : Measure E}

/-- Nonnegativity $\mathcal{E}_{J, D}(u, u) \ge 0$ for every nonnegative jump kernel $J$. -/
theorem nonlocalJumpDirichletForm_self_nonneg (hJ_nn : ∀ x y, 0 ≤ J x y)
    (D : Set E) (u : E → ℝ) (μ : Measure E) :
    0 ≤ nonlocalJumpDirichletForm J D u u μ := by
  rw [nonlocalJumpDirichletForm_def]
  exact integral_nonneg fun x ↦ integral_nonneg fun y ↦
    mul_nonneg (mul_self_nonneg _) (hJ_nn x y)
/-- Domain antimonotonicity: `nonlocalJumpDirichletDomain` restricts to subsets. -/
lemma mem_nonlocalJumpDirichletDomain_mono_domain {D₁ D₂ : Set E} (hsub : D₁ ⊆ D₂) {u : E → ℝ}
    (hu : u ∈ nonlocalJumpDirichletDomain J D₂ μ) :
    u ∈ nonlocalJumpDirichletDomain J D₁ μ :=
  ⟨hu.1, hu.2.mono_set (Set.prod_mono hsub hsub)⟩

private lemma pair_sub_measurable {u : E → ℝ} (hu : Measurable u) :
    Measurable (fun q : E × E ↦ u q.1 - u q.2) :=
  (hu.comp measurable_fst).sub (hu.comp measurable_snd)
/-- Product-measure integrability of $(u(x) - u(y))(v(x) - v(y))\,J(x, y)$ on $D \times D$ for
functions $u, v \in \mathcal{F}_J(D)$. -/
theorem integrableOn_mul_sub_of_mem_nonlocalJumpDirichletDomain
    (hJ_meas : Measurable (Function.uncurry J)) (hJ_nn : ∀ x y, 0 ≤ J x y)
    {u v : E → ℝ} (hu : u ∈ nonlocalJumpDirichletDomain J D μ)
    (hv : v ∈ nonlocalJumpDirichletDomain J D μ) :
    IntegrableOn (fun q : E × E ↦ (u q.1 - u q.2) * (v q.1 - v q.2) * J q.1 q.2)
      (D ×ˢ D) (μ.prod μ) := by
  have hm : Measurable (fun q : E × E ↦ (u q.1 - u q.2) * (v q.1 - v q.2) * J q.1 q.2) :=
    ((pair_sub_measurable hu.1).mul (pair_sub_measurable hv.1)).mul hJ_meas
  refine (hu.2.add hv.2).mono' hm.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
  have hJ := hJ_nn q.1 q.2
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hJ, abs_mul]
  have hsq : (|u q.1 - u q.2| - |v q.1 - v q.2|) ^ 2 =
      (u q.1 - u q.2) ^ 2 - 2 * |u q.1 - u q.2| * |v q.1 - v q.2| + (v q.1 - v q.2) ^ 2 := by
    rw [sub_sq, sq_abs, sq_abs]
  have hab : |u q.1 - u q.2| * |v q.1 - v q.2| ≤ (u q.1 - u q.2) ^ 2 + (v q.1 - v q.2) ^ 2 := by
    nlinarith [sq_nonneg (|u q.1 - u q.2| - |v q.1 - v q.2|), hsq]
  simpa only [Pi.add_apply, add_mul] using mul_le_mul_of_nonneg_right hab hJ
/-- Fubini identification expressing `nonlocalJumpDirichletForm` as a single product-measure
Bochner integral over $D \times D$ on the energy domain $\mathcal{F}_J(D)$. -/
theorem nonlocalJumpDirichletForm_eq_integral_prod [SFinite μ]
    (hJ_meas : Measurable (Function.uncurry J)) (hJ_nn : ∀ x y, 0 ≤ J x y)
    {u v : E → ℝ} (hu : u ∈ nonlocalJumpDirichletDomain J D μ)
    (hv : v ∈ nonlocalJumpDirichletDomain J D μ) :
    nonlocalJumpDirichletForm J D u v μ =
      ∫ q in D ×ˢ D, (u q.1 - u q.2) * (v q.1 - v q.2) * J q.1 q.2 ∂(μ.prod μ) := by
  have hint' : Integrable (fun q : E × E ↦ (u q.1 - u q.2) * (v q.1 - v q.2) * J q.1 q.2)
      ((μ.restrict D).prod (μ.restrict D)) := by
    rw [Measure.prod_restrict]
    exact integrableOn_mul_sub_of_mem_nonlocalJumpDirichletDomain hJ_meas hJ_nn hu hv
  rw [nonlocalJumpDirichletForm_def, ← Measure.prod_restrict, integral_prod _ hint']
/-- Quadratic Fubini identification expressing $\mathcal{E}_{J, D}(u, u)$ as the product integral
of $(u(x) - u(y))^2 J(x, y)$ over $D \times D$ for $u \in \mathcal{F}_J(D)$. -/
theorem nonlocalJumpDirichletForm_self_eq_integral_prod [SFinite μ] {u : E → ℝ}
    (hu : u ∈ nonlocalJumpDirichletDomain J D μ) :
    nonlocalJumpDirichletForm J D u u μ =
      ∫ q in D ×ˢ D, (u q.1 - u q.2) ^ 2 * J q.1 q.2 ∂(μ.prod μ) := by
  have hint' : Integrable (fun q : E × E ↦ (u q.1 - u q.2) ^ 2 * J q.1 q.2)
      ((μ.restrict D).prod (μ.restrict D)) := by
    rw [Measure.prod_restrict]; exact hu.2
  rw [nonlocalJumpDirichletForm_def, ← Measure.prod_restrict, integral_prod _ hint']
  exact integral_congr_ae (ae_of_all _ fun x ↦
    integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; rw [sq]))
/-- Cauchy–Schwarz inequality
$\mathcal{E}_{J, D}(u, v)^2 \le \mathcal{E}_{J, D}(u, u)\,\mathcal{E}_{J, D}(v, v)$ on
$\mathcal{F}_J(D)$ for any measurable nonnegative jump kernel $J$. -/
theorem sq_nonlocalJumpDirichletForm_le [SFinite μ]
    (hJ_meas : Measurable (Function.uncurry J)) (hJ_nn : ∀ x y, 0 ≤ J x y)
    {u v : E → ℝ} (hu : u ∈ nonlocalJumpDirichletDomain J D μ)
    (hv : v ∈ nonlocalJumpDirichletDomain J D μ) :
    nonlocalJumpDirichletForm J D u v μ ^ 2 ≤
      nonlocalJumpDirichletForm J D u u μ * nonlocalJumpDirichletForm J D v v μ := by
  set A := nonlocalJumpDirichletForm J D u u μ
  set B := nonlocalJumpDirichletForm J D u v μ
  set C := nonlocalJumpDirichletForm J D v v μ
  have huv := integrableOn_mul_sub_of_mem_nonlocalJumpDirichletDomain hJ_meas hJ_nn hu hv
  have hquad : ∀ t : ℝ, 0 ≤ A + 2 * t * B + t ^ 2 * C := fun t ↦ by
    have hnn : 0 ≤ ∫ q in D ×ˢ D,
        ((u q.1 - u q.2) + t * (v q.1 - v q.2)) ^ 2 * J q.1 q.2 ∂(μ.prod μ) :=
      integral_nonneg fun q ↦ mul_nonneg (sq_nonneg _) (hJ_nn q.1 q.2)
    have h1 := hu.2
    have h2 := huv.const_mul (2 * t)
    have h3 := hv.2.const_mul (t ^ 2)
    have hpt : (fun q : E × E ↦
        ((u q.1 - u q.2) + t * (v q.1 - v q.2)) ^ 2 * J q.1 q.2) =
        fun q ↦ ((u q.1 - u q.2) ^ 2 * J q.1 q.2 +
          (2 * t) * ((u q.1 - u q.2) * (v q.1 - v q.2) * J q.1 q.2)) +
          t ^ 2 * ((v q.1 - v q.2) ^ 2 * J q.1 q.2) := by
      ext q; ring
    have h12 : IntegrableOn (fun q : E × E ↦ (u q.1 - u q.2) ^ 2 * J q.1 q.2 +
        (2 * t) * ((u q.1 - u q.2) * (v q.1 - v q.2) * J q.1 q.2)) (D ×ˢ D) (μ.prod μ) :=
      h1.add h2
    rw [hpt, integral_add h12 h3, integral_add h1 h2, integral_const_mul, integral_const_mul] at hnn
    rwa [← nonlocalJumpDirichletForm_self_eq_integral_prod hu,
      ← nonlocalJumpDirichletForm_eq_integral_prod hJ_meas hJ_nn hu hv,
      ← nonlocalJumpDirichletForm_self_eq_integral_prod hv] at hnn
  have hC0 : 0 ≤ C := nonlocalJumpDirichletForm_self_nonneg hJ_nn D v μ
  rcases eq_or_lt_of_le hC0 with hC | hC
  · have hB0 : B = 0 := by
      by_contra hB
      have h1 := hquad (-(A + 1) / (2 * B))
      rw [← hC, mul_zero, add_zero] at h1
      have h2 : 2 * (-(A + 1) / (2 * B)) * B = -(A + 1) := by field_simp [hB]
      linarith
    rw [hB0, sq, zero_mul]
    exact mul_nonneg (nonlocalJumpDirichletForm_self_nonneg hJ_nn D u μ) hC0
  · have h1 := hquad (-B / C)
    have h2 : (A + 2 * (-B / C) * B + (-B / C) ^ 2 * C) * C = A * C - B ^ 2 := by
      field_simp [hC.ne']; ring
    nlinarith [mul_nonneg h1 hC.le]
/-- Domain monotonicity $\mathcal{E}_{J, D_1}(u, u) \le \mathcal{E}_{J, D_2}(u, u)$ for
$D_1 \subseteq D_2$ and $u \in \mathcal{F}_J(D_2)$. -/
theorem nonlocalJumpDirichletForm_self_mono_domain [SFinite μ] (hJ_nn : ∀ x y, 0 ≤ J x y)
    {D₁ D₂ : Set E} (hsub : D₁ ⊆ D₂) {u : E → ℝ} (hu : u ∈ nonlocalJumpDirichletDomain J D₂ μ) :
    nonlocalJumpDirichletForm J D₁ u u μ ≤ nonlocalJumpDirichletForm J D₂ u u μ := by
  rw [nonlocalJumpDirichletForm_self_eq_integral_prod
      (mem_nonlocalJumpDirichletDomain_mono_domain hsub hu),
    nonlocalJumpDirichletForm_self_eq_integral_prod hu]
  exact setIntegral_mono_set hu.2
    (ae_of_all _ fun q ↦ mul_nonneg (sq_nonneg _) (hJ_nn q.1 q.2))
    (Filter.EventuallySubset.of_subset (Set.prod_mono hsub hsub))

/-! ### 2. Beurling–Deny Normal Contraction Inequality -/

private lemma sq_normalContraction_sub_le {φ : ℝ → ℝ} (hφ : IsNormalContraction φ) (a b : ℝ) :
    (φ a - φ b) ^ 2 ≤ (a - b) ^ 2 := by
  have habs := ((isNormalContraction_iff_abs_sub_le φ).mp hφ).2 a b
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
/-- Normal contractions preserve the nonlocal jump Dirichlet energy domain $\mathcal{F}_J(D)$. -/
theorem mem_nonlocalJumpDirichletDomain_comp (hJ_meas : Measurable (Function.uncurry J))
    (hJ_nn : ∀ x y, 0 ≤ J x y) {φ : ℝ → ℝ} (hφ : IsNormalContraction φ)
    {u : E → ℝ} (hu : u ∈ nonlocalJumpDirichletDomain J D μ) :
    φ ∘ u ∈ nonlocalJumpDirichletDomain J D μ := by
  have hφm : Measurable (φ ∘ u) :=
    ((isNormalContraction_iff φ).mp hφ).2.continuous.measurable.comp hu.1
  refine ⟨hφm, hu.2.mono' (((pair_sub_measurable hφm).pow_const 2).mul hJ_meas).aestronglyMeasurable
    (ae_of_all _ fun q ↦ ?_)⟩
  have hJ := hJ_nn q.1 q.2
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hJ)]
  exact mul_le_mul_of_nonneg_right (sq_normalContraction_sub_le hφ (u q.1) (u q.2)) hJ
/-- Beurling–Deny Markovian contraction inequality
$\mathcal{E}_{J, D}(\varphi \circ u, \varphi \circ u) \le \mathcal{E}_{J, D}(u, u)$ for every
normal contraction $\varphi$ and $u \in \mathcal{F}_J(D)$. -/
theorem nonlocalJumpDirichletForm_comp_le [SFinite μ] (hJ_meas : Measurable (Function.uncurry J))
    (hJ_nn : ∀ x y, 0 ≤ J x y) {φ : ℝ → ℝ} (hφ : IsNormalContraction φ)
    {u : E → ℝ} (hu : u ∈ nonlocalJumpDirichletDomain J D μ) :
    nonlocalJumpDirichletForm J D (φ ∘ u) (φ ∘ u) μ ≤ nonlocalJumpDirichletForm J D u u μ := by
  have hcomp := mem_nonlocalJumpDirichletDomain_comp hJ_meas hJ_nn hφ hu
  rw [nonlocalJumpDirichletForm_self_eq_integral_prod hcomp,
    nonlocalJumpDirichletForm_self_eq_integral_prod hu]
  exact integral_mono hcomp.2 hu.2 fun q ↦
    mul_le_mul_of_nonneg_right (sq_normalContraction_sub_le hφ (u q.1) (u q.2)) (hJ_nn q.1 q.2)
/-- Absolute-value Beurling–Deny contraction for `nonlocalJumpDirichletForm`. -/
theorem nonlocalJumpDirichletForm_abs_le [SFinite μ] (hJ_meas : Measurable (Function.uncurry J))
    (hJ_nn : ∀ x y, 0 ≤ J x y) {u : E → ℝ} (hu : u ∈ nonlocalJumpDirichletDomain J D μ) :
    nonlocalJumpDirichletForm J D (fun x ↦ |u x|) (fun x ↦ |u x|) μ ≤
      nonlocalJumpDirichletForm J D u u μ :=
  nonlocalJumpDirichletForm_comp_le hJ_meas hJ_nn isNormalContraction_abs hu
/-- Positive-part Beurling–Deny contraction for `nonlocalJumpDirichletForm`. -/
theorem nonlocalJumpDirichletForm_posPart_le [SFinite μ] (hJ_meas : Measurable (Function.uncurry J))
    (hJ_nn : ∀ x y, 0 ≤ J x y) {u : E → ℝ} (hu : u ∈ nonlocalJumpDirichletDomain J D μ) :
    nonlocalJumpDirichletForm J D (fun x ↦ max (u x) 0) (fun x ↦ max (u x) 0) μ ≤
      nonlocalJumpDirichletForm J D u u μ :=
  nonlocalJumpDirichletForm_comp_le hJ_meas hJ_nn isNormalContraction_posPart hu
/-- Unit-clamping Beurling–Deny contraction for `nonlocalJumpDirichletForm`. -/
theorem nonlocalJumpDirichletForm_unitClamp_le [SFinite μ]
    (hJ_meas : Measurable (Function.uncurry J)) (hJ_nn : ∀ x y, 0 ≤ J x y)
    {u : E → ℝ} (hu : u ∈ nonlocalJumpDirichletDomain J D μ) :
    nonlocalJumpDirichletForm J D (fun x ↦ min (max (u x) 0) 1) (fun x ↦ min (max (u x) 0) 1) μ ≤
      nonlocalJumpDirichletForm J D u u μ :=
  nonlocalJumpDirichletForm_comp_le hJ_meas hJ_nn isNormalContraction_unitClamp hu

end GeneralImplicitAlgebra

end NonlocalJumpDirichletForm

/-! ### 2a. Specialization to Euclidean Stable-Like Jump Kernels -/

section NonlocalEuclideanDirichletForm

/-- Nonlocal symmetric bilinear jump Dirichlet form
$\mathcal{E}_D(u, v) = \int_D \int_D (u(x) - u(y))(v(x) - v(y))\,J(x, y)\,dy\,dx$ associated with
the Euclidean stable-like jump kernel `stableLikeJumpKernel β α ψ κ`. -/
@[expose] noncomputable def nonlocalEuclideanDirichletForm {d : ℕ} (β : ℝ≥0∞) (α : ℝ) (ψ : ℝ → ℝ)
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin d))) (u v : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  nonlocalJumpDirichletForm (stableLikeJumpKernel β α ψ κ) D u v volume
/-- Maximal energy domain $\mathcal{F}(D)$ of Borel functions $u : \mathbb{R}^d \to \mathbb{R}$
for which $(x, y) \mapsto (u(x) - u(y))^2 J(x, y)$ is integrable on $D \times D$ for
$J = \mathrm{stableLikeJumpKernel}\,\beta\,\alpha\,\psi\,\kappa$. -/
@[expose] noncomputable def nonlocalEuclideanDirichletDomain {d : ℕ} (β : ℝ≥0∞) (α : ℝ) (ψ : ℝ → ℝ)
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  nonlocalJumpDirichletDomain (stableLikeJumpKernel β α ψ κ) D volume

section ExplicitAPI
variable {d : ℕ} (β : ℝ≥0∞) (α : ℝ) (ψ : ℝ → ℝ)
variable (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)

/-- Definitional unfolding of `nonlocalEuclideanDirichletForm`. -/
lemma nonlocalEuclideanDirichletForm_def (D : Set (EuclideanSpace ℝ (Fin d)))
    (u v : EuclideanSpace ℝ (Fin d) → ℝ) :
    nonlocalEuclideanDirichletForm β α ψ κ D u v =
      ∫ x in D, ∫ y in D, (u x - u y) * (v x - v y) * stableLikeJumpKernel β α ψ κ x y := rfl
/-- Definitional unfolding of `nonlocalEuclideanDirichletDomain`. -/
lemma nonlocalEuclideanDirichletDomain_def (D : Set (EuclideanSpace ℝ (Fin d))) :
    nonlocalEuclideanDirichletDomain β α ψ κ D =
      {u | Measurable u ∧
        IntegrableOn (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (u q.1 - u q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2)
          (D ×ˢ D) (volume.prod volume)} := rfl
/-- Membership characterization for `nonlocalEuclideanDirichletDomain`. -/
@[simp, grind =]
lemma mem_nonlocalEuclideanDirichletDomain_iff (D : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    u ∈ nonlocalEuclideanDirichletDomain β α ψ κ D ↔
      Measurable u ∧
        IntegrableOn (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (u q.1 - u q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2)
          (D ×ˢ D) (volume.prod volume) := Iff.rfl
/-- The nonlocal Euclidean jump Dirichlet form vanishes when its left argument is zero. -/
@[simp] lemma nonlocalEuclideanDirichletForm_zero_left (D : Set (EuclideanSpace ℝ (Fin d)))
    (v : EuclideanSpace ℝ (Fin d) → ℝ) : nonlocalEuclideanDirichletForm β α ψ κ D 0 v = 0 :=
  nonlocalJumpDirichletForm_zero_left _ D v volume
/-- The nonlocal Euclidean jump Dirichlet form vanishes when its right argument is zero. -/
@[simp] lemma nonlocalEuclideanDirichletForm_zero_right (D : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : nonlocalEuclideanDirichletForm β α ψ κ D u 0 = 0 :=
  nonlocalJumpDirichletForm_zero_right _ D u volume
/-- The nonlocal Euclidean jump Dirichlet form vanishes when its left argument is constant. -/
@[simp] lemma nonlocalEuclideanDirichletForm_const_left (D : Set (EuclideanSpace ℝ (Fin d)))
    (c : ℝ) (v : EuclideanSpace ℝ (Fin d) → ℝ) :
    nonlocalEuclideanDirichletForm β α ψ κ D (fun _ ↦ c) v = 0 :=
  nonlocalJumpDirichletForm_const_left _ D c v volume
/-- The nonlocal Euclidean jump Dirichlet form vanishes when its right argument is constant. -/
@[simp] lemma nonlocalEuclideanDirichletForm_const_right (D : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ) :
    nonlocalEuclideanDirichletForm β α ψ κ D u (fun _ ↦ c) = 0 :=
  nonlocalJumpDirichletForm_const_right _ D u c volume
/-- The nonlocal Euclidean jump Dirichlet form over the empty domain vanishes identically. -/
@[simp] lemma nonlocalEuclideanDirichletForm_empty (u v : EuclideanSpace ℝ (Fin d) → ℝ) :
    nonlocalEuclideanDirichletForm β α ψ κ ∅ u v = 0 :=
  nonlocalJumpDirichletForm_empty _ u v volume
/-- Symmetry $\mathcal{E}_D(u, v) = \mathcal{E}_D(v, u)$ of `nonlocalEuclideanDirichletForm`. -/
theorem nonlocalEuclideanDirichletForm_symm (D : Set (EuclideanSpace ℝ (Fin d)))
    (u v : EuclideanSpace ℝ (Fin d) → ℝ) :
    nonlocalEuclideanDirichletForm β α ψ κ D u v =
      nonlocalEuclideanDirichletForm β α ψ κ D v u :=
  nonlocalJumpDirichletForm_symm _ D u v volume
/-- Left scalar homogeneity of `nonlocalEuclideanDirichletForm`. -/
lemma nonlocalEuclideanDirichletForm_const_mul_left (D : Set (EuclideanSpace ℝ (Fin d))) (c : ℝ)
    (u v : EuclideanSpace ℝ (Fin d) → ℝ) :
    nonlocalEuclideanDirichletForm β α ψ κ D (fun x ↦ c * u x) v =
      c * nonlocalEuclideanDirichletForm β α ψ κ D u v :=
  nonlocalJumpDirichletForm_const_mul_left _ D c u v volume
/-- Right scalar homogeneity of `nonlocalEuclideanDirichletForm`. -/
lemma nonlocalEuclideanDirichletForm_const_mul_right (D : Set (EuclideanSpace ℝ (Fin d))) (c : ℝ)
    (u v : EuclideanSpace ℝ (Fin d) → ℝ) :
    nonlocalEuclideanDirichletForm β α ψ κ D u (fun x ↦ c * v x) =
      c * nonlocalEuclideanDirichletForm β α ψ κ D u v :=
  nonlocalJumpDirichletForm_const_mul_right _ D c u v volume
/-- The zero function belongs to `nonlocalEuclideanDirichletDomain`. -/
lemma zero_mem_nonlocalEuclideanDirichletDomain (D : Set (EuclideanSpace ℝ (Fin d))) :
    (0 : EuclideanSpace ℝ (Fin d) → ℝ) ∈ nonlocalEuclideanDirichletDomain β α ψ κ D :=
  zero_mem_nonlocalJumpDirichletDomain _ D volume
/-- Every constant function belongs to `nonlocalEuclideanDirichletDomain`. -/
lemma const_mem_nonlocalEuclideanDirichletDomain (D : Set (EuclideanSpace ℝ (Fin d))) (c : ℝ) :
    (fun _ ↦ c) ∈ nonlocalEuclideanDirichletDomain β α ψ κ D :=
  const_mem_nonlocalJumpDirichletDomain _ D c volume
end ExplicitAPI

section ImplicitAlgebra

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {D : Set (EuclideanSpace ℝ (Fin d))}

/-- Nonnegativity $\mathcal{E}_D(u, u) \ge 0$ whenever $\psi$ is a tempering profile and $\kappa$
is a symmetric elliptic Hölder jump coefficient. -/
theorem nonlocalEuclideanDirichletForm_self_nonneg (hψ : HasTemperingProfile β ψ)
    (hκ : HasEllipticHolderJumpCoeff α κ) (D : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ nonlocalEuclideanDirichletForm β α ψ κ D u u :=
  nonlocalJumpDirichletForm_self_nonneg (stableLikeJumpKernel_nonneg hψ hκ) D u volume
/-- Domain antimonotonicity: `nonlocalEuclideanDirichletDomain` restricts to subsets. -/
lemma mem_nonlocalEuclideanDirichletDomain_mono_domain {D₁ D₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hsub : D₁ ⊆ D₂) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : u ∈ nonlocalEuclideanDirichletDomain β α ψ κ D₂) :
    u ∈ nonlocalEuclideanDirichletDomain β α ψ κ D₁ :=
  mem_nonlocalJumpDirichletDomain_mono_domain hsub hu
/-- Product-measure integrability of $(u(x) - u(y))(v(x) - v(y))\,J(x, y)$ on $D \times D$ for
functions $u, v \in \mathcal{F}(D)$. -/
theorem integrableOn_mul_sub_of_mem_nonlocalEuclideanDirichletDomain
    (hψ : HasTemperingProfile β ψ) (hκ : HasEllipticHolderJumpCoeff α κ)
    {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : u ∈ nonlocalEuclideanDirichletDomain β α ψ κ D)
    (hv : v ∈ nonlocalEuclideanDirichletDomain β α ψ κ D) :
    IntegrableOn (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (u q.1 - u q.2) * (v q.1 - v q.2) * stableLikeJumpKernel β α ψ κ q.1 q.2)
      (D ×ˢ D) (volume.prod volume) :=
  integrableOn_mul_sub_of_mem_nonlocalJumpDirichletDomain
    (measurable_uncurry_stableLikeJumpKernel hψ hκ) (stableLikeJumpKernel_nonneg hψ hκ) hu hv
/-- Fubini identification expressing `nonlocalEuclideanDirichletForm` as a single product-measure
Bochner integral over $D \times D$ on the energy domain $\mathcal{F}(D)$. -/
theorem nonlocalEuclideanDirichletForm_eq_integral_prod (hψ : HasTemperingProfile β ψ)
    (hκ : HasEllipticHolderJumpCoeff α κ) {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : u ∈ nonlocalEuclideanDirichletDomain β α ψ κ D)
    (hv : v ∈ nonlocalEuclideanDirichletDomain β α ψ κ D) :
    nonlocalEuclideanDirichletForm β α ψ κ D u v =
      ∫ q in D ×ˢ D, (u q.1 - u q.2) * (v q.1 - v q.2) *
        stableLikeJumpKernel β α ψ κ q.1 q.2 ∂(volume.prod volume) :=
  nonlocalJumpDirichletForm_eq_integral_prod
    (measurable_uncurry_stableLikeJumpKernel hψ hκ) (stableLikeJumpKernel_nonneg hψ hκ) hu hv
/-- Quadratic Fubini identification expressing $\mathcal{E}_D(u, u)$ as the product integral of
$(u(x) - u(y))^2 J(x, y)$ over $D \times D$ for $u \in \mathcal{F}(D)$. -/
theorem nonlocalEuclideanDirichletForm_self_eq_integral_prod {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : u ∈ nonlocalEuclideanDirichletDomain β α ψ κ D) :
    nonlocalEuclideanDirichletForm β α ψ κ D u u =
      ∫ q in D ×ˢ D, (u q.1 - u q.2) ^ 2 *
        stableLikeJumpKernel β α ψ κ q.1 q.2 ∂(volume.prod volume) :=
  nonlocalJumpDirichletForm_self_eq_integral_prod hu
/-- Cauchy–Schwarz inequality $\mathcal{E}_D(u, v)^2 \le \mathcal{E}_D(u, u)\,\mathcal{E}_D(v, v)$
on $\mathcal{F}(D)$. -/
theorem sq_nonlocalEuclideanDirichletForm_le (hψ : HasTemperingProfile β ψ)
    (hκ : HasEllipticHolderJumpCoeff α κ) {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : u ∈ nonlocalEuclideanDirichletDomain β α ψ κ D)
    (hv : v ∈ nonlocalEuclideanDirichletDomain β α ψ κ D) :
    nonlocalEuclideanDirichletForm β α ψ κ D u v ^ 2 ≤
      nonlocalEuclideanDirichletForm β α ψ κ D u u *
        nonlocalEuclideanDirichletForm β α ψ κ D v v :=
  sq_nonlocalJumpDirichletForm_le
    (measurable_uncurry_stableLikeJumpKernel hψ hκ) (stableLikeJumpKernel_nonneg hψ hκ) hu hv
/-- Domain monotonicity $\mathcal{E}_{D_1}(u, u) \le \mathcal{E}_{D_2}(u, u)$ for $D_1 \subseteq
D_2$ and $u \in \mathcal{F}(D_2)$. -/
theorem nonlocalEuclideanDirichletForm_self_mono_domain (hψ : HasTemperingProfile β ψ)
    (hκ : HasEllipticHolderJumpCoeff α κ) {D₁ D₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hsub : D₁ ⊆ D₂) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : u ∈ nonlocalEuclideanDirichletDomain β α ψ κ D₂) :
    nonlocalEuclideanDirichletForm β α ψ κ D₁ u u ≤
      nonlocalEuclideanDirichletForm β α ψ κ D₂ u u :=
  nonlocalJumpDirichletForm_self_mono_domain (stableLikeJumpKernel_nonneg hψ hκ) hsub hu
/-- Normal contractions preserve the nonlocal Euclidean jump Dirichlet energy domain
$\mathcal{F}(D)$. -/
theorem mem_nonlocalEuclideanDirichletDomain_comp (hψ : HasTemperingProfile β ψ)
    (hκ : HasEllipticHolderJumpCoeff α κ) {φ : ℝ → ℝ} (hφ : IsNormalContraction φ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : u ∈ nonlocalEuclideanDirichletDomain β α ψ κ D) :
    φ ∘ u ∈ nonlocalEuclideanDirichletDomain β α ψ κ D :=
  mem_nonlocalJumpDirichletDomain_comp
    (measurable_uncurry_stableLikeJumpKernel hψ hκ) (stableLikeJumpKernel_nonneg hψ hκ) hφ hu
/-- Beurling–Deny Markovian contraction inequality
$\mathcal{E}_D(\varphi \circ u, \varphi \circ u) \le \mathcal{E}_D(u, u)$ for every normal
contraction $\varphi$ and $u \in \mathcal{F}(D)$. -/
theorem nonlocalEuclideanDirichletForm_comp_le (hψ : HasTemperingProfile β ψ)
    (hκ : HasEllipticHolderJumpCoeff α κ) {φ : ℝ → ℝ} (hφ : IsNormalContraction φ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : u ∈ nonlocalEuclideanDirichletDomain β α ψ κ D) :
    nonlocalEuclideanDirichletForm β α ψ κ D (φ ∘ u) (φ ∘ u) ≤
      nonlocalEuclideanDirichletForm β α ψ κ D u u :=
  nonlocalJumpDirichletForm_comp_le
    (measurable_uncurry_stableLikeJumpKernel hψ hκ) (stableLikeJumpKernel_nonneg hψ hκ) hφ hu
/-- Absolute-value Beurling–Deny contraction for `nonlocalEuclideanDirichletForm`. -/
theorem nonlocalEuclideanDirichletForm_abs_le (hψ : HasTemperingProfile β ψ)
    (hκ : HasEllipticHolderJumpCoeff α κ) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : u ∈ nonlocalEuclideanDirichletDomain β α ψ κ D) :
    nonlocalEuclideanDirichletForm β α ψ κ D (fun x ↦ |u x|) (fun x ↦ |u x|) ≤
      nonlocalEuclideanDirichletForm β α ψ κ D u u :=
  nonlocalEuclideanDirichletForm_comp_le hψ hκ isNormalContraction_abs hu
/-- Positive-part Beurling–Deny contraction for `nonlocalEuclideanDirichletForm`. -/
theorem nonlocalEuclideanDirichletForm_posPart_le (hψ : HasTemperingProfile β ψ)
    (hκ : HasEllipticHolderJumpCoeff α κ) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : u ∈ nonlocalEuclideanDirichletDomain β α ψ κ D) :
    nonlocalEuclideanDirichletForm β α ψ κ D (fun x ↦ max (u x) 0) (fun x ↦ max (u x) 0) ≤
      nonlocalEuclideanDirichletForm β α ψ κ D u u :=
  nonlocalEuclideanDirichletForm_comp_le hψ hκ isNormalContraction_posPart hu
/-- Unit-clamping Beurling–Deny contraction for `nonlocalEuclideanDirichletForm`. -/
theorem nonlocalEuclideanDirichletForm_unitClamp_le (hψ : HasTemperingProfile β ψ)
    (hκ : HasEllipticHolderJumpCoeff α κ) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : u ∈ nonlocalEuclideanDirichletDomain β α ψ κ D) :
    nonlocalEuclideanDirichletForm β α ψ κ D
      (fun x ↦ min (max (u x) 0) 1) (fun x ↦ min (max (u x) 0) 1) ≤
      nonlocalEuclideanDirichletForm β α ψ κ D u u :=
  nonlocalEuclideanDirichletForm_comp_le hψ hκ isNormalContraction_unitClamp hu

end ImplicitAlgebra

end NonlocalEuclideanDirichletForm

/-! ### 3. Compactly Supported Lipschitz Inclusion and Unit Tent Witness -/

section CompactLipschitzAndUnitTent

private lemma integrableOn_norm_rpow_ball_euclidean {d : ℕ} (hd : 1 ≤ d) {p R : ℝ}
    (hp : -(d : ℝ) < p) (hR : 0 < R) :
    IntegrableOn (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ p)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) volume := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_of_one_le hd
  refine ⟨(continuous_norm.measurable.pow_const p).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  let A : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun n ↦
    Metric.ball 0 ((2 : ℝ)⁻¹ ^ n * R) \ Metric.ball 0 ((2 : ℝ)⁻¹ ^ (n + 1) * R)
  have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R \ {0} ⊆ ⋃ n : ℕ, A n := by
    intro z ⟨hz_ball, hz_ne⟩
    rw [Metric.mem_ball, dist_zero_right] at hz_ball
    have hlim : Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n * R) atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)).mul_const R
    have hex : ∃ n : ℕ, (2 : ℝ)⁻¹ ^ n * R ≤ ‖z‖ := by
      obtain ⟨N, hN⟩ := (hlim.eventually (gt_mem_nhds (norm_pos_iff.mpr hz_ne))).exists
      exact ⟨N, hN.le⟩
    classical
    let m := Nat.find hex
    have hm_le : (2 : ℝ)⁻¹ ^ m * R ≤ ‖z‖ := Nat.find_spec hex
    have hm_pos : 0 < m := by
      by_contra h0; rw [Nat.eq_zero_of_not_pos h0, pow_zero, one_mul] at hm_le; linarith
    refine mem_iUnion.mpr ⟨m - 1, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right]
      exact lt_of_not_ge (Nat.find_min hex (Nat.sub_lt hm_pos Nat.one_pos))
    · rw [Metric.mem_ball, dist_zero_right, not_lt, Nat.sub_add_cancel hm_pos]; exact hm_le
  have hdiff_ae : (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R : Set _) =ᵐ[volume]
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R \ {0} : Set _) :=
    (sdiff_null_ae_eq_self (measure_singleton (0 : EuclideanSpace ℝ (Fin d)))).symm
  have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by simp
  let C₁ : ℝ := max ((R / 2) ^ p) (R ^ p)
  have hC₁_nn : 0 ≤ C₁ := le_trans (Real.rpow_nonneg hR.le _) (le_max_right _ _)
  let q : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (p + (d : ℝ)))
  have hshell : ∀ n : ℕ, ∫⁻ z in A n, ‖‖z‖ ^ p‖ₑ ≤
      (ENNReal.ofReal (C₁ * R ^ d) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) *
        q ^ n := fun n ↦ by
    have hpt : ∀ z ∈ A n, ‖‖z‖ ^ p‖ₑ ≤ ENNReal.ofReal (C₁ * ((2 : ℝ)⁻¹ ^ p) ^ n) := fun z hz ↦ by
      rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg z) _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hlo : (2 : ℝ)⁻¹ ^ n * (R / 2) ≤ ‖z‖ := by
        have h := hz.2; rw [Metric.mem_ball, dist_zero_right, not_lt, pow_succ] at h; linarith
      have hhi : ‖z‖ ≤ (2 : ℝ)⁻¹ ^ n * R := by
        have h := hz.1; rw [Metric.mem_ball, dist_zero_right] at h; exact h.le
      have h2n : ((2 : ℝ)⁻¹ ^ n) ^ p = ((2 : ℝ)⁻¹ ^ p) ^ n := by
        rw [← Real.rpow_natCast (2 : ℝ)⁻¹, ← Real.rpow_mul (by norm_num), mul_comm,
          Real.rpow_mul (by norm_num), Real.rpow_natCast]
      rcases le_total 0 p with hp0 | hp0
      · calc ‖z‖ ^ p ≤ ((2 : ℝ)⁻¹ ^ n * R) ^ p := Real.rpow_le_rpow (norm_nonneg z) hhi hp0
          _ = R ^ p * ((2 : ℝ)⁻¹ ^ p) ^ n := by
              rw [Real.mul_rpow (by positivity) hR.le, h2n, mul_comm]
          _ ≤ C₁ * ((2 : ℝ)⁻¹ ^ p) ^ n :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      · calc ‖z‖ ^ p ≤ ((2 : ℝ)⁻¹ ^ n * (R / 2)) ^ p :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hlo hp0
          _ = (R / 2) ^ p * ((2 : ℝ)⁻¹ ^ p) ^ n := by
              rw [Real.mul_rpow (by positivity) (by positivity), h2n, mul_comm]
          _ ≤ C₁ * ((2 : ℝ)⁻¹ ^ p) ^ n :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    have hvol : volume (A n) ≤
        ENNReal.ofReal (R ^ d * ((2 : ℝ)⁻¹ ^ (d : ℝ)) ^ n) *
          volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
      refine (measure_mono sdiff_subset).trans_eq ?_
      rw [Measure.addHaar_ball _ _ (by positivity), hfinrank]
      congr 2; rw [mul_pow, Real.rpow_natCast, ← pow_mul, mul_comm n d, pow_mul, mul_comm]
    have hmul : ENNReal.ofReal (C₁ * ((2 : ℝ)⁻¹ ^ p) ^ n) *
        ENNReal.ofReal (R ^ d * ((2 : ℝ)⁻¹ ^ (d : ℝ)) ^ n) =
        ENNReal.ofReal (C₁ * R ^ d) * q ^ n := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; rw [Real.rpow_add (by norm_num), mul_pow]; ring
    calc ∫⁻ z in A n, ‖‖z‖ ^ p‖ₑ
        ≤ ∫⁻ _ in A n, ENNReal.ofReal (C₁ * ((2 : ℝ)⁻¹ ^ p) ^ n) := setLIntegral_mono'
            (Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet) hpt
      _ = ENNReal.ofReal (C₁ * ((2 : ℝ)⁻¹ ^ p) ^ n) * volume (A n) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (C₁ * ((2 : ℝ)⁻¹ ^ p) ^ n) *
            (ENNReal.ofReal (R ^ d * ((2 : ℝ)⁻¹ ^ (d : ℝ)) ^ n) *
              volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) := by gcongr
      _ = (ENNReal.ofReal (C₁ * R ^ d) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) *
            q ^ n := by rw [← mul_assoc, hmul, mul_right_comm]
  have hlt1 : q < 1 := by
    rw [ENNReal.ofReal_lt_one]; exact Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
  calc ∫⁻ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, ‖‖z‖ ^ p‖ₑ
      = ∫⁻ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R \ {0}, ‖‖z‖ ^ p‖ₑ :=
        setLIntegral_congr hdiff_ae
    _ ≤ ∫⁻ z in ⋃ n : ℕ, A n, ‖‖z‖ ^ p‖ₑ := lintegral_mono_set hsub
    _ ≤ ∑' n : ℕ, ∫⁻ z in A n, ‖‖z‖ ^ p‖ₑ := lintegral_iUnion_le _ _
    _ ≤ ∑' n : ℕ,
          (ENNReal.ofReal (C₁ * R ^ d) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) *
            q ^ n := tsum_le_tsum hshell
    _ = (ENNReal.ofReal (C₁ * R ^ d) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) *
          ∑' n : ℕ, q ^ n := ENNReal.tsum_mul_left
    _ < ⊤ := by
        rw [ENNReal.tsum_geometric]
        exact ENNReal.mul_lt_top
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top Metric.isBounded_ball.measure_lt_top)
          (ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hlt1))

private lemma integrableOn_norm_rpow_compl_closedBall_euclidean {d : ℕ} {p R : ℝ}
    (hp : p < -(d : ℝ)) (hR : 0 < R) :
    IntegrableOn (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ p)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ volume := by
  have hp_neg : p ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) d]
  refine ⟨(continuous_norm.measurable.pow_const p).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  let C : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun n ↦
    Metric.closedBall 0 ((2 : ℝ) ^ (n + 1) * R) \ Metric.closedBall 0 ((2 : ℝ) ^ n * R)
  have hsub : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ ⊆ ⋃ n : ℕ, C n := by
    intro z hz
    rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hz
    have hlim : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ n * R) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const hR
    have hex : ∃ n : ℕ, ‖z‖ ≤ (2 : ℝ) ^ n * R :=
      (hlim.eventually (eventually_ge_atTop ‖z‖)).exists
    classical
    let m := Nat.find hex
    have hm_ge : ‖z‖ ≤ (2 : ℝ) ^ m * R := Nat.find_spec hex
    have hm_pos : 0 < m := by
      by_contra h0; rw [Nat.eq_zero_of_not_pos h0, pow_zero, one_mul] at hm_ge; linarith
    refine mem_iUnion.mpr ⟨m - 1, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, Nat.sub_add_cancel hm_pos]; exact hm_ge
    · rw [Metric.mem_closedBall, dist_zero_right]
      exact Nat.find_min hex (Nat.sub_lt hm_pos Nat.one_pos)
  have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by simp
  let q : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ (p + (d : ℝ)))
  have hshell : ∀ n : ℕ, ∫⁻ z in C n, ‖‖z‖ ^ p‖ₑ ≤
      (ENNReal.ofReal (R ^ p * (2 * R) ^ d) *
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) * q ^ n := fun n ↦ by
    have hpt : ∀ z ∈ C n, ‖‖z‖ ^ p‖ₑ ≤ ENNReal.ofReal (R ^ p * ((2 : ℝ) ^ p) ^ n) := fun z hz ↦ by
      rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg z) _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hlo : (2 : ℝ) ^ n * R < ‖z‖ := by
        have h := hz.2; rw [Metric.mem_closedBall, dist_zero_right, not_le] at h; exact h
      have h2n : ((2 : ℝ) ^ n) ^ p = ((2 : ℝ) ^ p) ^ n := by
        rw [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul (by norm_num), mul_comm,
          Real.rpow_mul (by norm_num), Real.rpow_natCast]
      calc ‖z‖ ^ p ≤ ((2 : ℝ) ^ n * R) ^ p :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hlo.le hp_neg
        _ = R ^ p * ((2 : ℝ) ^ p) ^ n := by rw [Real.mul_rpow (by positivity) hR.le, h2n, mul_comm]
    have hvol : volume (C n) ≤
        ENNReal.ofReal ((2 * R) ^ d * ((2 : ℝ) ^ (d : ℝ)) ^ n) *
          volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
      refine (measure_mono sdiff_subset).trans_eq ?_
      rw [Measure.addHaar_closedBall _ _ (by positivity), hfinrank]
      congr 2
      have hpow : (2 : ℝ) ^ (n + 1) * R = (2 * R) * (2 : ℝ) ^ n := by rw [pow_succ]; ring
      rw [hpow, mul_pow, Real.rpow_natCast, ← pow_mul, mul_comm n d, pow_mul]
    have hmul : ENNReal.ofReal (R ^ p * ((2 : ℝ) ^ p) ^ n) *
        ENNReal.ofReal ((2 * R) ^ d * ((2 : ℝ) ^ (d : ℝ)) ^ n) =
        ENNReal.ofReal (R ^ p * (2 * R) ^ d) * q ^ n := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; rw [Real.rpow_add (by norm_num), mul_pow]; ring
    calc ∫⁻ z in C n, ‖‖z‖ ^ p‖ₑ
        ≤ ∫⁻ _ in C n, ENNReal.ofReal (R ^ p * ((2 : ℝ) ^ p) ^ n) := setLIntegral_mono'
            (Metric.isClosed_closedBall.measurableSet.diff Metric.isClosed_closedBall.measurableSet)
            hpt
      _ = ENNReal.ofReal (R ^ p * ((2 : ℝ) ^ p) ^ n) * volume (C n) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (R ^ p * ((2 : ℝ) ^ p) ^ n) *
            (ENNReal.ofReal ((2 * R) ^ d * ((2 : ℝ) ^ (d : ℝ)) ^ n) *
              volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) := by gcongr
      _ = (ENNReal.ofReal (R ^ p * (2 * R) ^ d) *
            volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) * q ^ n := by
            rw [← mul_assoc, hmul, mul_right_comm]
  have hlt1 : q < 1 := by
    rw [ENNReal.ofReal_lt_one]; exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  calc ∫⁻ z in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ, ‖‖z‖ ^ p‖ₑ
      ≤ ∫⁻ z in ⋃ n : ℕ, C n, ‖‖z‖ ^ p‖ₑ := lintegral_mono_set hsub
    _ ≤ ∑' n : ℕ, ∫⁻ z in C n, ‖‖z‖ ^ p‖ₑ := lintegral_iUnion_le _ _
    _ ≤ ∑' n : ℕ,
          (ENNReal.ofReal (R ^ p * (2 * R) ^ d) *
            volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) * q ^ n := tsum_le_tsum hshell
    _ = (ENNReal.ofReal (R ^ p * (2 * R) ^ d) *
          volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) *
          ∑' n : ℕ, q ^ n := ENNReal.tsum_mul_left
    _ < ⊤ := by
        rw [ENNReal.tsum_geometric]
        exact ENNReal.mul_lt_top
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top Metric.isBounded_ball.measure_lt_top)
          (ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hlt1))

private lemma integrable_min_sq_one_mul_norm_rpow {d : ℕ} (hd : 1 ≤ d) {α : ℝ}
    (hα₀ : 0 < α) (hα₂ : α < 2) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
      if z = 0 then (0 : ℝ) else min (‖z‖ ^ 2) 1 * ‖z‖ ^ (-(d : ℝ) - α)) volume := by
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
    if z = 0 then (0 : ℝ) else min (‖z‖ ^ 2) 1 * ‖z‖ ^ (-(d : ℝ) - α)
  have hg_meas : Measurable g :=
    Measurable.ite (measurableSet_singleton (0 : EuclideanSpace ℝ (Fin d))) measurable_const
      (((continuous_norm.pow 2).min continuous_const).measurable.mul
        (continuous_norm.measurable.pow_const _))
  have hg_nn : ∀ z, 0 ≤ g z := fun z ↦ by
    dsimp only [g]; split_ifs
    · exact le_rfl
    · exact mul_nonneg (le_min (sq_nonneg _) zero_le_one) (Real.rpow_nonneg (norm_nonneg _) _)
  have hball_int : IntegrableOn g (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2) volume := by
    have hpow : IntegrableOn (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ (2 - (d : ℝ) - α))
        (Metric.ball 0 2) volume :=
      integrableOn_norm_rpow_ball_euclidean hd (by linarith) two_pos
    refine hpow.mono' hg_meas.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (hg_nn z)]; dsimp only [g]; split_ifs with hz
    · exact Real.rpow_nonneg (norm_nonneg z) _
    · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
      calc min (‖z‖ ^ 2) 1 * ‖z‖ ^ (-(d : ℝ) - α)
          ≤ ‖z‖ ^ 2 * ‖z‖ ^ (-(d : ℝ) - α) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hz_pos.le _)
        _ = ‖z‖ ^ (2 : ℝ) * ‖z‖ ^ (-(d : ℝ) - α) := by rw [Real.rpow_two]
        _ = ‖z‖ ^ (2 - (d : ℝ) - α) := by rw [← Real.rpow_add hz_pos]; congr 1; ring
  have hcompl_int :
      IntegrableOn g (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ volume := by
    have hpow : IntegrableOn (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ (-(d : ℝ) - α))
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ volume :=
      integrableOn_norm_rpow_compl_closedBall_euclidean (by linarith) one_pos
    refine hpow.mono' hg_meas.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (hg_nn z)]; dsimp only [g]; split_ifs
    · exact Real.rpow_nonneg (norm_nonneg z) _
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _)
        (Real.rpow_nonneg (norm_nonneg z) _)).trans_eq (one_mul _)
  have hunion : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2 ∪
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ = Set.univ := by
    ext z; simp only [mem_union, Metric.mem_ball, mem_compl_iff, Metric.mem_closedBall,
      dist_zero_right, mem_univ, iff_true, not_le]
    rcases le_or_gt ‖z‖ 1 with h | h; exacts [Or.inl (by linarith), Or.inr h]
  rw [← integrableOn_univ, ← hunion]; exact hball_int.union hcompl_int
/-- Every compactly supported Lipschitz function on $\mathbb{R}^d$ belongs to
`nonlocalJumpDirichletDomain J D volume` for any measurable nonnegative jump kernel $J$ dominated
off the diagonal by a symmetric nonnegative Lévy-integrable radial/translation profile $g$, i.e.,
$\int_{\mathbb{R}^d} \min(\|z\|^2, 1)\,g(z)\,dz < \infty$. -/
theorem mem_nonlocalJumpDirichletDomain_of_lipschitzWith_of_levyBound {d : ℕ}
    {J : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hJ_meas : Measurable (Function.uncurry J)) (hJ_nn : ∀ x y, 0 ≤ J x y)
    (hg_meas : Measurable g) (hg_nn : ∀ z, 0 ≤ g z) (hg_symm : ∀ z, g (-z) = g z)
    (hg_int : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ min (‖z‖ ^ 2) 1 * g z) volume)
    (hJ_le : ∀ x y, x ≠ y → J x y ≤ g (x - y))
    (D : Set (EuclideanSpace ℝ (Fin d)))
    {K : ℝ≥0} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_supp : HasCompactSupport u) (hu_lip : LipschitzWith K u) :
    u ∈ nonlocalJumpDirichletDomain J D volume := by
  have hu_meas : Measurable u := hu_lip.continuous.measurable
  refine mem_nonlocalJumpDirichletDomain_mono_domain (subset_univ D) ⟨hu_meas, ?_⟩
  rw [univ_prod_univ, integrableOn_univ]
  obtain ⟨M₀, hM₀⟩ := hu_supp.exists_bound_of_continuous hu_lip.continuous
  let M : ℝ := max M₀ 0
  have hM : ∀ x, |u x| ≤ M := fun x ↦ by
    simpa only [Real.norm_eq_abs] using (hM₀ x).trans (le_max_left M₀ 0)
  let S : Set (EuclideanSpace ℝ (Fin d)) := tsupport u
  let indS : EuclideanSpace ℝ (Fin d) → ℝ := S.indicator 1
  have hS_meas : MeasurableSet S := hu_supp.isCompact.isClosed.measurableSet
  have hS_fin : volume S ≠ ⊤ := hu_supp.isCompact.measure_lt_top.ne
  have hindS_nn : ∀ x, 0 ≤ indS x := fun x ↦ by by_cases hx : x ∈ S <;> simp [indS, hx]
  let h : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ min (‖z‖ ^ 2) 1 * g z
  have hh_meas : Measurable h :=
    (((continuous_norm.pow 2).min continuous_const).measurable).mul hg_meas
  have hh_nn : ∀ z, 0 ≤ h z := fun z ↦ mul_nonneg (le_min (sq_nonneg _) zero_le_one) (hg_nn z)
  have hh_symm : ∀ z, h (-z) = h z := fun z ↦ by simp [h, hg_symm]
  have h1_int : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      indS q.1 * h (q.1 - q.2)) (volume.prod volume) := by
    have hsm : AEStronglyMeasurable
        (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ indS q.1 * h (q.1 - q.2))
        (volume.prod volume) :=
      (((measurable_const.indicator hS_meas).comp measurable_fst).mul
        (hh_meas.comp (measurable_fst.sub measurable_snd))).aestronglyMeasurable
    rw [integrable_prod_iff hsm]
    refine ⟨ae_of_all _ fun x ↦ by simpa using (hg_int.comp_sub_left x).const_mul (indS x), ?_⟩
    have hinner : (fun x : EuclideanSpace ℝ (Fin d) ↦ ∫ y, ‖indS x * h (x - y)‖) =
        fun x ↦ indS x * ∫ z, h z := by
      ext x
      have hpt : (fun y ↦ ‖indS x * h (x - y)‖) = fun y ↦ indS x * h (x - y) :=
        funext fun y ↦ Real.norm_of_nonneg (mul_nonneg (hindS_nn x) (hh_nn _))
      rw [hpt, integral_const_mul, integral_sub_left_eq_self h volume x]
    rw [hinner]
    exact ((integrable_indicator_iff hS_meas).mpr (integrableOn_const hS_fin)).mul_const _
  have h2_int : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      indS q.2 * h (q.1 - q.2)) (volume.prod volume) :=
    h1_int.swap.congr (ae_of_all _ fun q ↦ by
      dsimp only [Function.comp_apply, Prod.swap]
      rw [show q.2 - q.1 = -(q.1 - q.2) by abel, hh_symm])
  let C : ℝ := max ((K : ℝ) ^ 2) (4 * M ^ 2)
  have hC0 : 0 ≤ C := le_trans (sq_nonneg _) (le_max_left _ _)
  have hdom_int : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      C * ((indS q.1 + indS q.2) * h (q.1 - q.2))) (volume.prod volume) := by
    have heq : (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        C * ((indS q.1 + indS q.2) * h (q.1 - q.2))) =
        fun q ↦ C * (indS q.1 * h (q.1 - q.2) + indS q.2 * h (q.1 - q.2)) := by ext q; ring
    rw [heq]; exact (h1_int.add h2_int).const_mul C
  refine hdom_int.mono'
    (((pair_sub_measurable hu_meas).pow_const 2).mul hJ_meas).aestronglyMeasurable
    (ae_of_all _ fun q ↦ ?_)
  have hJ_q := hJ_nn q.1 q.2
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hJ_q)]
  have hind_nn : 0 ≤ indS q.1 + indS q.2 := add_nonneg (hindS_nn q.1) (hindS_nn q.2)
  by_cases hxy : q.1 = q.2
  · have hzero : (u q.1 - u q.2) ^ 2 * J q.1 q.2 = 0 := by
      rw [hxy, sub_self, sq, zero_mul, zero_mul]
    rw [hzero]; exact mul_nonneg hC0 (mul_nonneg hind_nn (hh_nn _))
  · by_cases hmem : q.1 ∈ S ∨ q.2 ∈ S
    · have hind_ge : 1 ≤ indS q.1 + indS q.2 := by
        rcases hmem with h1 | h2
        · have : indS q.1 = 1 := by simp [indS, h1]
          linarith [hindS_nn q.2]
        · have : indS q.2 = 1 := by simp [indS, h2]
          linarith [hindS_nn q.1]
      have hlip_sq : (u q.1 - u q.2) ^ 2 ≤ (K : ℝ) ^ 2 * ‖q.1 - q.2‖ ^ 2 := by
        have hdist := hu_lip.dist_le_mul q.1 q.2; rw [Real.dist_eq, dist_eq_norm] at hdist
        have hsq := pow_le_pow_left₀ (abs_nonneg _) hdist 2; rwa [sq_abs, mul_pow] at hsq
      have hbdd_sq : (u q.1 - u q.2) ^ 2 ≤ 4 * M ^ 2 := by
        have habs : |u q.1 - u q.2| ≤ 2 * M :=
          (abs_sub (u q.1) (u q.2)).trans (by linarith [hM q.1, hM q.2])
        have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2; rw [sq_abs] at hsq; linarith
      have hu_sq : (u q.1 - u q.2) ^ 2 ≤ C * min (‖q.1 - q.2‖ ^ 2) 1 := by
        rw [mul_min_of_nonneg _ _ hC0]
        exact le_min (hlip_sq.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)))
          (hbdd_sq.trans ((le_max_right _ _).trans_eq (mul_one _).symm))
      calc (u q.1 - u q.2) ^ 2 * J q.1 q.2
          ≤ (C * min (‖q.1 - q.2‖ ^ 2) 1) * g (q.1 - q.2) :=
            mul_le_mul hu_sq (hJ_le q.1 q.2 hxy) hJ_q
              (mul_nonneg hC0 (le_min (sq_nonneg _) zero_le_one))
        _ = C * h (q.1 - q.2) := by dsimp only [h]; ring
        _ ≤ C * ((indS q.1 + indS q.2) * h (q.1 - q.2)) :=
            mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (hh_nn _) hind_ge) hC0
    · push Not at hmem
      rw [image_eq_zero_of_notMem_tsupport hmem.1, image_eq_zero_of_notMem_tsupport hmem.2,
        sub_self, sq, zero_mul, zero_mul]
      exact mul_nonneg hC0 (mul_nonneg hind_nn (hh_nn _))
/-- Every compactly supported Lipschitz function on $\mathbb{R}^d$ ($d \ge 1$) belongs to
`nonlocalJumpDirichletDomain J D volume` for any measurable nonnegative jump kernel $J$ satisfying
a stable-type upper bound $J(x, y) \le C \|x - y\|^{-d - \alpha}$ ($0 < \alpha < 2$). -/
theorem mem_nonlocalJumpDirichletDomain_of_lipschitzWith_of_rpow_le {d : ℕ} (hd : 1 ≤ d)
    {α C : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) (hC : 0 ≤ C)
    {J : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hJ_meas : Measurable (Function.uncurry J)) (hJ_nn : ∀ x y, 0 ≤ J x y)
    (hJ_le : ∀ x y, x ≠ y → J x y ≤ C * ‖x - y‖ ^ (-(d : ℝ) - α))
    (D : Set (EuclideanSpace ℝ (Fin d)))
    {K : ℝ≥0} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_supp : HasCompactSupport u) (hu_lip : LipschitzWith K u) :
    u ∈ nonlocalJumpDirichletDomain J D volume := by
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
    if z = 0 then (0 : ℝ) else C * ‖z‖ ^ (-(d : ℝ) - α)
  have hg_meas : Measurable g :=
    Measurable.ite (measurableSet_singleton (0 : EuclideanSpace ℝ (Fin d))) measurable_const
      (measurable_const.mul (continuous_norm.measurable.pow_const _))
  have hg_nn : ∀ z, 0 ≤ g z := fun z ↦ by
    dsimp only [g]; split_ifs
    · exact le_rfl
    · exact mul_nonneg hC (Real.rpow_nonneg (norm_nonneg _) _)
  have hg_symm : ∀ z, g (-z) = g z := fun z ↦ by dsimp only [g]; simp [neg_eq_zero]
  have hg_int : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ min (‖z‖ ^ 2) 1 * g z) volume := by
    have heq : (fun z : EuclideanSpace ℝ (Fin d) ↦ min (‖z‖ ^ 2) 1 * g z) =
        fun z ↦ C * (if z = 0 then (0 : ℝ) else min (‖z‖ ^ 2) 1 * ‖z‖ ^ (-(d : ℝ) - α)) := by
      ext z; dsimp only [g]; split_ifs <;> ring
    rw [heq]
    exact (integrable_min_sq_one_mul_norm_rpow hd hα₀ hα₂).const_mul C
  refine mem_nonlocalJumpDirichletDomain_of_lipschitzWith_of_levyBound
    hJ_meas hJ_nn hg_meas hg_nn hg_symm hg_int (fun x y hxy ↦ ?_) D hu_supp hu_lip
  simpa [g, sub_ne_zero.mpr hxy] using hJ_le x y hxy
/-- Every compactly supported Lipschitz function on $\mathbb{R}^d$ belongs to
`nonlocalEuclideanDirichletDomain β α ψ κ D` for any admissible jump kernel $(\beta, \alpha, \psi,
\kappa)$ and any subset $D \subseteq \mathbb{R}^d$. -/
theorem mem_nonlocalEuclideanDirichletDomain_of_lipschitzWith {d : ℕ} {β : ℝ≥0∞} {α : ℝ}
    {ψ : ℝ → ℝ} {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hadm : IsAdmissibleJumpKernel β α ψ κ) (D : Set (EuclideanSpace ℝ (Fin d)))
    {K : ℝ≥0} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_supp : HasCompactSupport u) (hu_lip : LipschitzWith K u) :
    u ∈ nonlocalEuclideanDirichletDomain β α ψ κ D := by
  obtain ⟨L₃, L₄, ρ, hκ⟩ := (hasEllipticHolderJumpCoeff_iff α κ).mp hadm.hasEllipticHolderJumpCoeff
  refine mem_nonlocalJumpDirichletDomain_of_lipschitzWith_of_rpow_le
    hadm.one_le_dim hadm.alpha_pos hadm.alpha_lt_two hκ.L₃_pos.le
    (measurable_uncurry_stableLikeJumpKernel hadm.hasTemperingProfile
      hadm.hasEllipticHolderJumpCoeff)
    (stableLikeJumpKernel_nonneg hadm.hasTemperingProfile hadm.hasEllipticHolderJumpCoeff)
    (fun x y hxy ↦ (stableLikeJumpKernel_bounds hadm.hasTemperingProfile hκ x y).2.trans
      (mul_le_mul_of_nonneg_left
        (stableLikeRadialProfile_le_rpow d α hadm.hasTemperingProfile
          (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)))
        hκ.L₃_pos.le))
    D hu_supp hu_lip
/-- Explicit compactly supported $1$-Lipschitz unit tent function $x \mapsto \max(1 - \|x\|, 0)$
on $\mathbb{R}^d$. -/
@[expose] noncomputable def unitTentProfile (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  max (1 - ‖x‖) 0
/-- Evaluation formula for `unitTentProfile`. -/
@[simp, grind =] lemma unitTentProfile_apply (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    unitTentProfile d x = max (1 - ‖x‖) 0 := rfl
/-- `unitTentProfile` is nonnegative everywhere. -/
lemma unitTentProfile_nonneg (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ unitTentProfile d x :=
  le_max_right _ _
/-- `unitTentProfile` evaluates to $1$ at the origin. -/
lemma unitTentProfile_zero (d : ℕ) : unitTentProfile d 0 = 1 := by
  simp [unitTentProfile_apply]
/-- `unitTentProfile` vanishes outside the open unit ball ($\|x\| \ge 1$). -/
lemma unitTentProfile_eq_zero_of_one_le {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} (hx : 1 ≤ ‖x‖) :
    unitTentProfile d x = 0 := by rw [unitTentProfile_apply, max_eq_right (by linarith)]
/-- `PaperLib.ProbabilityTheory.unitTentProfile` is $1$-Lipschitz on $\mathbb{R}^d$. -/
theorem lipschitzWith_unitTentProfile (d : ℕ) : LipschitzWith 1 (unitTentProfile d) := by
  rw [lipschitzWith_iff_dist_le_mul]; intro x y
  simp only [NNReal.coe_one, one_mul, dist_eq_norm, unitTentProfile_apply, Real.norm_eq_abs]
  refine (((isNormalContraction_iff_abs_sub_le _).mp isNormalContraction_posPart).2
    (1 - ‖x‖) (1 - ‖y‖)).trans ?_
  rw [show (1 - ‖x‖) - (1 - ‖y‖) = -(‖x‖ - ‖y‖) by ring, abs_neg]
  exact abs_norm_sub_norm_le x y
/-- `PaperLib.ProbabilityTheory.unitTentProfile` has compact support contained in
$\overline{B}(0, 1)$. -/
theorem hasCompactSupport_unitTentProfile (d : ℕ) : HasCompactSupport (unitTentProfile d) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : _) 1) ?_
  intro x hx; rw [Function.mem_support] at hx; rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hgt; push Not at hgt; exact hx (unitTentProfile_eq_zero_of_one_le hgt.le)
/-- `PaperLib.ProbabilityTheory.unitTentProfile` is not almost everywhere zero with respect to
Lebesgue measure on $\mathbb{R}^d$. -/
theorem not_ae_eq_zero_unitTentProfile (d : ℕ) :
    ¬ (unitTentProfile d =ᵐ[volume] (0 : EuclideanSpace ℝ (Fin d) → ℝ)) := by
  intro hae
  have hball_pos : 0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) :=
    Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr (by norm_num))
  have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2) ⊆
      {x | unitTentProfile d x ≠ (0 : EuclideanSpace ℝ (Fin d) → ℝ) x} := by
    intro x hx; rw [Metric.mem_ball, dist_zero_right] at hx
    simp only [mem_ofPred_eq, Pi.zero_apply, unitTentProfile_apply]
    exact ne_of_gt ((by linarith : (0 : ℝ) < 1 - ‖x‖).trans_le (le_max_left _ _))
  exact hball_pos.ne' (measure_mono_null hsub (ae_iff.mp hae))
/-- `unitTentProfile` belongs to `nonlocalJumpDirichletDomain J D volume` for every measurable
nonnegative jump kernel $J$ with a stable-type upper bound. -/
theorem unitTentProfile_mem_nonlocalJumpDirichletDomain_of_rpow_le {d : ℕ} (hd : 1 ≤ d)
    {α C : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) (hC : 0 ≤ C)
    {J : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hJ_meas : Measurable (Function.uncurry J)) (hJ_nn : ∀ x y, 0 ≤ J x y)
    (hJ_le : ∀ x y, x ≠ y → J x y ≤ C * ‖x - y‖ ^ (-(d : ℝ) - α))
    (D : Set (EuclideanSpace ℝ (Fin d))) :
    unitTentProfile d ∈ nonlocalJumpDirichletDomain J D volume :=
  mem_nonlocalJumpDirichletDomain_of_lipschitzWith_of_rpow_le hd hα₀ hα₂ hC hJ_meas hJ_nn hJ_le D
    (hasCompactSupport_unitTentProfile d) (lipschitzWith_unitTentProfile d)
/-- `PaperLib.ProbabilityTheory.unitTentProfile` belongs to
`nonlocalEuclideanDirichletDomain β α ψ κ D` for every admissible jump kernel and every subset
$D \subseteq \mathbb{R}^d$. -/
theorem unitTentProfile_mem_nonlocalEuclideanDirichletDomain {d : ℕ} {β : ℝ≥0∞} {α : ℝ}
    {ψ : ℝ → ℝ} {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hadm : IsAdmissibleJumpKernel β α ψ κ) (D : Set (EuclideanSpace ℝ (Fin d))) :
    unitTentProfile d ∈ nonlocalEuclideanDirichletDomain β α ψ κ D :=
  mem_nonlocalEuclideanDirichletDomain_of_lipschitzWith hadm D
    (hasCompactSupport_unitTentProfile d) (lipschitzWith_unitTentProfile d)
/-- Linear-coordinate exclusion: for any nonnegative jump kernel $J$ on $\mathbb{R}^d$ ($d \ge 1$)
bounded below by a positive constant $c > 0$ on $0 < \|x - y\| \le r$ ($r > 0$), the first
coordinate functional $x \mapsto x_0$ fails to belong to
`nonlocalJumpDirichletDomain J Set.univ volume`. -/
theorem not_mem_nonlocalJumpDirichletDomain_coord_of_local_lower {d : ℕ} (hd : 1 ≤ d)
    {J : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {r c : ℝ} (hr : 0 < r) (hc : 0 < c) (hJ_nn : ∀ x y, 0 ≤ J x y)
    (hJ_ge : ∀ x y, 0 < ‖x - y‖ → ‖x - y‖ ≤ r → c ≤ J x y) :
    (fun x : EuclideanSpace ℝ (Fin d) ↦ x ⟨0, hd⟩) ∉
      nonlocalJumpDirichletDomain J Set.univ volume := by
  intro hmem
  have hint : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (q.1 ⟨0, hd⟩ - q.2 ⟨0, hd⟩) ^ 2 * J q.1 q.2) (volume.prod volume) := by
    simpa [univ_prod_univ, integrableOn_univ] using hmem.2
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  let c₀ : ℝ := (r / 3) ^ 2 * c * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r / 3))
  have hball_pos : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r / 3)) := by
    rw [volume_real_ball_eq d 0 (by positivity)]
    exact mul_pos (by positivity) (volume_real_unitBall_pos d)
  have hc₀_pos : 0 < c₀ := by positivity
  have hint_prod := (integrable_prod_iff hint.aestronglyMeasurable).mp hint
  have hinner_lb : ∀ᵐ x : EuclideanSpace ℝ (Fin d),
      c₀ ≤ ∫ y, ‖(x ⟨0, hd⟩ - y ⟨0, hd⟩) ^ 2 * J x y‖ := by
    filter_upwards [hint_prod.1] with x hx_int
    let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball (x + (2 * r / 3 : ℝ) • e₀) (r / 3)
    have hB_fin : volume B ≠ ⊤ := Metric.isBounded_ball.measure_lt_top.ne
    have hB_vol : volume.real B =
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r / 3)) := by
      simp only [B, measureReal_def, Measure.addHaar_ball_center]
    have hset_le : ∫ _ in B, ((r / 3) ^ 2 * c) ≤
        ∫ y in B, ‖(x ⟨0, hd⟩ - y ⟨0, hd⟩) ^ 2 * J x y‖ := by
      refine setIntegral_mono_on (integrableOn_const hB_fin) hx_int.norm.integrableOn
        Metric.isOpen_ball.measurableSet fun y hy ↦ ?_
      rw [Metric.mem_ball, dist_eq_norm] at hy
      have hdiff_le : ‖x - y‖ ≤ r := by
        have hsplit : x - y = -(y - (x + (2 * r / 3 : ℝ) • e₀)) - (2 * r / 3 : ℝ) • e₀ := by abel
        have hshift : ‖(2 * r / 3 : ℝ) • e₀‖ = 2 * r / 3 := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity), he₀_norm, mul_one]
        have htri := norm_sub_le (-(y - (x + (2 * r / 3 : ℝ) • e₀))) ((2 * r / 3 : ℝ) • e₀)
        rw [← hsplit, norm_neg, hshift] at htri; linarith
      have hcoord_ge : r / 3 ≤ y ⟨0, hd⟩ - x ⟨0, hd⟩ := by
        have hcomp : |y ⟨0, hd⟩ - (x + (2 * r / 3 : ℝ) • e₀) ⟨0, hd⟩| ≤
            ‖y - (x + (2 * r / 3 : ℝ) • e₀)‖ := by
          simpa only [PiLp.sub_apply, Real.norm_eq_abs] using
            PiLp.norm_apply_le (y - (x + (2 * r / 3 : ℝ) • e₀)) ⟨0, hd⟩
        have heval : (x + (2 * r / 3 : ℝ) • e₀) ⟨0, hd⟩ = x ⟨0, hd⟩ + 2 * r / 3 := by simp [e₀]
        rw [heval] at hcomp; linarith [(abs_le.mp (hcomp.trans hy.le)).1]
      have hdiff_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun heq ↦ by
        rw [heq, sub_self] at hcoord_ge; linarith)
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hJ_nn x y))]
      exact mul_le_mul (by nlinarith) (hJ_ge x y hdiff_pos hdiff_le) hc.le (sq_nonneg _)
    have hconst_eval : ∫ _ in B, ((r / 3) ^ 2 * c) = c₀ := by
      rw [setIntegral_const, smul_eq_mul, hB_vol]; dsimp only [c₀]; ring
    rw [hconst_eval] at hset_le
    exact hset_le.trans (setIntegral_le_integral hx_int.norm (ae_of_all _ fun _ ↦ norm_nonneg _))
  have hconst_int : Integrable (fun _ : EuclideanSpace ℝ (Fin d) ↦ c₀) volume :=
    hint_prod.2.mono' aestronglyMeasurable_const (by
      filter_upwards [hinner_lb] with x hx; rw [Real.norm_of_nonneg hc₀_pos.le]; exact hx)
  have hfin : IsFiniteMeasure (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    (integrable_const_iff.mp hconst_int).resolve_left hc₀_pos.ne'
  have hunit := volume_real_unitBall_pos d
  let R : ℝ := max 1 ((volume.real (Set.univ : Set (EuclideanSpace ℝ (Fin d))) + 1) /
    volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1))
  have hR1 : 1 ≤ R := le_max_left _ _
  have hRpos : 0 < R := zero_lt_one.trans_le hR1
  have hRpow : R ≤ R ^ d := le_self_pow₀ hR1 (Nat.ne_of_gt hd)
  have hball_le : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) ≤
      volume.real (Set.univ : Set (EuclideanSpace ℝ (Fin d))) :=
    measureReal_mono (subset_univ _) (measure_ne_top volume _)
  rw [volume_real_ball_eq d 0 hRpos] at hball_le
  have hdiv : volume.real (Set.univ : Set (EuclideanSpace ℝ (Fin d))) + 1 ≤
      R * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    have hle := le_max_right (1 : ℝ)
      ((volume.real (Set.univ : Set (EuclideanSpace ℝ (Fin d))) + 1) /
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1))
    rwa [div_le_iff₀ hunit] at hle
  linarith [mul_le_mul_of_nonneg_right hRpow hunit.le]
/-- Negative non-tautology witness: for every admissible jump kernel on $\mathbb{R}^d$ ($d \ge 1$),
the first coordinate functional $x \mapsto x_0$ fails to belong to
`nonlocalEuclideanDirichletDomain β α ψ κ Set.univ`. -/
theorem not_mem_nonlocalEuclideanDirichletDomain_coord {d : ℕ} {β : ℝ≥0∞} {α : ℝ}
    {ψ : ℝ → ℝ} {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hadm : IsAdmissibleJumpKernel β α ψ κ) :
    (fun x : EuclideanSpace ℝ (Fin d) ↦ x ⟨0, hadm.one_le_dim⟩) ∉
      nonlocalEuclideanDirichletDomain β α ψ κ Set.univ := by
  obtain ⟨L₃, L₄, ρ, hκ⟩ := (hasEllipticHolderJumpCoeff_iff α κ).mp hadm.hasEllipticHolderJumpCoeff
  have hrpow_pos : 0 < (3 / 4 : ℝ) ^ (-(d : ℝ) - α) := Real.rpow_pos_of_pos (by norm_num) _
  refine not_mem_nonlocalJumpDirichletDomain_coord_of_local_lower hadm.one_le_dim
    (r := 3 / 4) (c := L₃⁻¹ * (3 / 4 : ℝ) ^ (-(d : ℝ) - α)) (by norm_num)
    (mul_pos (inv_pos.mpr hκ.L₃_pos) hrpow_pos)
    (stableLikeJumpKernel_nonneg hadm.hasTemperingProfile hadm.hasEllipticHolderJumpCoeff)
    (fun x y hpos hle ↦ ?_)
  have hj_eq : stableLikeRadialProfile β d α ψ ‖x - y‖ = ‖x - y‖ ^ (-(d : ℝ) - α) := by
    by_cases hβ : β = ⊤
    · subst hβ; exact stableLikeRadialProfile_top_of_mem_Ioc d α ψ ⟨hpos, by linarith⟩
    · rw [stableLikeRadialProfile_of_ne_top_of_pos hβ d α ψ hpos,
        hadm.hasTemperingProfile.eq_one_of_mem_Ioc ⟨hpos, by linarith⟩, inv_one, mul_one]
  have hj_ge : (3 / 4 : ℝ) ^ (-(d : ℝ) - α) ≤ stableLikeRadialProfile β d α ψ ‖x - y‖ := by
    rw [hj_eq]
    exact Real.rpow_le_rpow_of_nonpos hpos hle
      (by linarith [hadm.alpha_pos, Nat.cast_nonneg (α := ℝ) d])
  exact (mul_le_mul_of_nonneg_left hj_ge (inv_nonneg.mpr hκ.L₃_pos.le)).trans
    (stableLikeJumpKernel_bounds hadm.hasTemperingProfile hκ x y).1

private theorem exists_mem_nonlocalEuclideanDirichletDomain_witness {d : ℕ} (hd : 1 ≤ d)
    (β : ℝ≥0∞) :
    ∃ (_ : Nontrivial (EuclideanSpace ℝ (Fin d))) (ψ : ℝ → ℝ)
      (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ),
      IsAdmissibleJumpKernel β 1 ψ κ ∧
        (∃ x y, κ x y ≠ κ x x) ∧
        unitTentProfile d ∈ nonlocalEuclideanDirichletDomain β 1 ψ κ Set.univ ∧
        ¬ (unitTentProfile d =ᵐ[volume] 0) ∧
        (fun x : EuclideanSpace ℝ (Fin d) ↦ x ⟨0, hd⟩) ∉
          nonlocalEuclideanDirichletDomain β 1 ψ κ Set.univ := by
  have hadm := isAdmissibleJumpKernel_canonical hd zero_lt_one one_lt_two β zero_lt_one
  exact ⟨hadm.nontrivial_space, canonicalTemperingProfile β 1, perturbedEllipticJumpCoeff d,
    hadm, exists_ne_perturbedEllipticJumpCoeff hd,
    unitTentProfile_mem_nonlocalEuclideanDirichletDomain hadm Set.univ,
    not_ae_eq_zero_unitTentProfile d, not_mem_nonlocalEuclideanDirichletDomain_coord hadm⟩

end CompactLipschitzAndUnitTent

/-! ### 4. Pure-Jump Dirichlet and Hunt Heat-Kernel Predicates -/

section JumpHuntHeatKernel

/-- General Euclidean pure-jump Dirichlet heat-kernel specification for an arbitrary jump kernel
density $J : \mathbb{R}^d \to \mathbb{R}^d \to \mathbb{R}$, ambient transition density $p$, and
killed open-domain density family $p_D$:
1. $(p, p_D)$ is a conservative open-domain killed heat-kernel family
   (`IsConservativeKilledHeatKernelFamily`);
2. For every open set $D \subseteq \mathbb{R}^d$ and all compactly supported Lipschitz functions
   $u, v$ with $\mathrm{tsupport}\,u, \mathrm{tsupport}\,v \subseteq D$, the small-time semigroup
   difference quotient converges to $\frac{1}{2}\mathcal{E}_{J, \mathbb{R}^d}(u, v)$;
3. For all open $U \subseteq D$ and measurable $V' \subseteq V \subseteq D$ disjoint from $U$,
   `SatisfiesIkedaWatanabeLowerBound` holds with kernel $J$. -/
@[expose] def IsJumpDirichletHeatKernel {d : ℕ}
    (J : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  IsConservativeKilledHeatKernelFamily p pD ∧
    (∀ D : Set (EuclideanSpace ℝ (Fin d)), IsOpen D →
      ∀ {K_u K_v : ℝ≥0} {u v : EuclideanSpace ℝ (Fin d) → ℝ},
        HasCompactSupport u → HasCompactSupport v → LipschitzWith K_u u → LipschitzWith K_v v →
        tsupport u ⊆ D → tsupport v ⊆ D →
        Tendsto (fun t : ℝ ↦ t⁻¹ * ∫ x in D, u x * (v x - ∫ y in D, pD D t x y * v y))
          (nhdsWithin 0 (Set.Ioi 0))
          (nhds ((1 / 2 : ℝ) * nonlocalJumpDirichletForm J Set.univ u v volume))) ∧
    (∀ D U V' V : Set (EuclideanSpace ℝ (Fin d)),
      IsOpen D → IsOpen U → U ⊆ D → MeasurableSet V' → MeasurableSet V → V' ⊆ V → V ⊆ D →
        Disjoint U V' → SatisfiesIkedaWatanabeLowerBound (pD U) (pD D) J U V' V volume)
/-- Definitional characterization of `IsJumpDirichletHeatKernel`. -/
@[grind =] lemma isJumpDirichletHeatKernel_iff {d : ℕ}
    (J : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsJumpDirichletHeatKernel J p pD ↔
      IsConservativeKilledHeatKernelFamily p pD ∧
        (∀ D : Set (EuclideanSpace ℝ (Fin d)), IsOpen D →
          ∀ {K_u K_v : ℝ≥0} {u v : EuclideanSpace ℝ (Fin d) → ℝ},
            HasCompactSupport u → HasCompactSupport v → LipschitzWith K_u u → LipschitzWith K_v v →
            tsupport u ⊆ D → tsupport v ⊆ D →
            Tendsto (fun t : ℝ ↦ t⁻¹ * ∫ x in D, u x * (v x - ∫ y in D, pD D t x y * v y))
              (nhdsWithin 0 (Set.Ioi 0))
              (nhds ((1 / 2 : ℝ) * nonlocalJumpDirichletForm J Set.univ u v volume))) ∧
        (∀ D U V' V : Set (EuclideanSpace ℝ (Fin d)),
          IsOpen D → IsOpen U → U ⊆ D → MeasurableSet V' → MeasurableSet V → V' ⊆ V → V ⊆ D →
            Disjoint U V' → SatisfiesIkedaWatanabeLowerBound (pD U) (pD D) J U V' V volume) :=
  Iff.rfl

namespace IsJumpDirichletHeatKernel
section Core
variable {d : ℕ} {J : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
/-- Underlying conservative killed heat-kernel family from `IsJumpDirichletHeatKernel`. -/
lemma killedFamily (h : IsJumpDirichletHeatKernel J p pD) :
    IsConservativeKilledHeatKernelFamily p pD := h.1
/-- Small-time Dirichlet form convergence on open sets for compactly supported Lipschitz maps. -/
lemma tendsto_dirichletForm (h : IsJumpDirichletHeatKernel J p pD)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {K_u K_v : ℝ≥0} {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_supp : HasCompactSupport u) (hv_supp : HasCompactSupport v)
    (hu_lip : LipschitzWith K_u u) (hv_lip : LipschitzWith K_v v)
    (hu_D : tsupport u ⊆ D) (hv_D : tsupport v ⊆ D) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * ∫ x in D, u x * (v x - ∫ y in D, pD D t x y * v y))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((1 / 2 : ℝ) * nonlocalJumpDirichletForm J Set.univ u v volume)) :=
  h.2.1 D hD hu_supp hv_supp hu_lip hv_lip hu_D hv_D
/-- Ikeda–Watanabe single-jump lower bound between disjoint subsets of an open domain. -/
lemma ikedaWatanabe (h : IsJumpDirichletHeatKernel J p pD)
    {D U V' V : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hU : IsOpen U) (hUD : U ⊆ D)
    (hV' : MeasurableSet V') (hV : MeasurableSet V) (hV'V : V' ⊆ V) (hVD : V ⊆ D)
    (hdisj : Disjoint U V') :
    SatisfiesIkedaWatanabeLowerBound (pD U) (pD D) J U V' V volume :=
  h.2.2 D U V' V hD hU hUD hV' hV hV'V hVD hdisj
/-- Whole-space small-time generator convergence of the ambient transition density $p$ to
$\frac{1}{2}\mathcal{E}_{J, \mathbb{R}^d}(u, v)$ on compactly supported Lipschitz functions. -/
theorem tendsto_dirichletForm_ambient (h : IsJumpDirichletHeatKernel J p pD)
    {K_u K_v : ℝ≥0} {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_supp : HasCompactSupport u) (hv_supp : HasCompactSupport v)
    (hu_lip : LipschitzWith K_u u) (hv_lip : LipschitzWith K_v v) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * ∫ x, u x * (v x - ∫ y, p t x y * v y))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((1 / 2 : ℝ) * nonlocalJumpDirichletForm J Set.univ u v volume)) := by
  have hlim := h.tendsto_dirichletForm isOpen_univ hu_supp hv_supp hu_lip hv_lip
    (subset_univ _) (subset_univ _)
  simpa only [setIntegral_univ, h.killedFamily.pD_univ] using hlim
/-- Green-function domain monotonicity $G_{p_{D_1}}(x, y) \le G_{p_{D_2}}(x, y)$ across open
domains $D_1 \subseteq D_2$ whenever $t \mapsto p(t, x, y)$ is integrable on $(0, \infty)$. -/
theorem greenFunction_mono_domain (h : IsJumpDirichletHeatKernel J p pD)
    {D₁ D₂ : Set (EuclideanSpace ℝ (Fin d))} (hD₁ : IsOpen D₁) (hD₂ : IsOpen D₂)
    (hsub : D₁ ⊆ D₂) {x y : EuclideanSpace ℝ (Fin d)}
    (hint : IntegrableOn (fun t ↦ p t x y) (Ioi 0) volume) :
    greenFunction (pD D₁) x y ≤ greenFunction (pD D₂) x y :=
  h.killedFamily.greenFunction_mono_domain hD₁ hD₂ hsub hint
/-- Ambient Green-function domination $G_{p_D}(x, y) \le G_p(x, y)$ for every open
$D \subseteq \mathbb{R}^d$ whenever $t \mapsto p(t, x, y)$ is integrable on $(0, \infty)$. -/
theorem greenFunction_le_ambient (h : IsJumpDirichletHeatKernel J p pD)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) {x y : EuclideanSpace ℝ (Fin d)}
    (hint : IntegrableOn (fun t ↦ p t x y) (Ioi 0) volume) :
    greenFunction (pD D) x y ≤ greenFunction p x y :=
  h.killedFamily.greenFunction_le_ambient hD hint
/-- Constant-bound Ikeda–Watanabe single-jump lower bound for `IsJumpDirichletHeatKernel`. -/
theorem ikedaWatanabe_lower_of_const_bounds (h : IsJumpDirichletHeatKernel J p pD)
    (hJ_meas : Measurable (Function.uncurry J))
    {D U V' V : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hU : IsOpen U) (hUD : U ⊆ D)
    (hV' : MeasurableSet V') (hV : MeasurableSet V) (hV'V : V' ⊆ V) (hVD : V ⊆ D)
    (hdisj : Disjoint U V') (hV'fin : volume V' ≠ ⊤)
    {t c_s c_J c_v M_J : ℝ} (ht : 0 < t) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U)
    (hcs : 0 ≤ c_s) (hcJ : 0 ≤ c_J) (hcv : 0 ≤ c_v)
    (hJ : ∀ z ∈ U, ∀ w ∈ V', c_J ≤ J z w ∧ J z w ≤ M_J)
    (hsurv : ∀ s ∈ Ioo 0 t, c_s ≤ survivalProb (pD U) U s x volume)
    (htrans : ∀ s ∈ Ioo 0 t, ∀ w ∈ V', c_v ≤ transitionProb (pD D) (t - s) w V volume) :
    t * c_s * c_J * c_v * volume.real V' ≤ transitionProb (pD D) t x V volume :=
  (h.ikedaWatanabe hD hU hUD hV' hV hV'V hVD hdisj).lower_of_const_bounds
    (h.killedFamily.isSymmetricSubMarkovDensity hU)
    (h.killedFamily.isSymmetricSubMarkovDensity hD) hV' hV'fin hJ_meas
    ht hx hcs hcJ hcv hJ hsurv htrans
end Core
/-- Uniqueness of the nonlocal Dirichlet form from the killed transition density on any open
set $D \subseteq \mathbb{R}^d$. -/
theorem dirichletForm_eq_of_pD_eq {d : ℕ}
    {J₁ J₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {p₁ p₂ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {pD₁ pD₂ : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (h₁ : IsJumpDirichletHeatKernel J₁ p₁ pD₁) (h₂ : IsJumpDirichletHeatKernel J₂ p₂ pD₂)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hpD : pD₁ D = pD₂ D)
    {K_u K_v : ℝ≥0} {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_supp : HasCompactSupport u) (hv_supp : HasCompactSupport v)
    (hu_lip : LipschitzWith K_u u) (hv_lip : LipschitzWith K_v v)
    (hu_D : tsupport u ⊆ D) (hv_D : tsupport v ⊆ D) :
    nonlocalJumpDirichletForm J₁ Set.univ u v volume =
      nonlocalJumpDirichletForm J₂ Set.univ u v volume := by
  have : (nhdsWithin (0 : ℝ) (Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hlim₁ := h₁.tendsto_dirichletForm hD hu_supp hv_supp hu_lip hv_lip hu_D hv_D
  have hlim₂ := h₂.tendsto_dirichletForm hD hu_supp hv_supp hu_lip hv_lip hu_D hv_D
  rw [hpD] at hlim₁; have heq := tendsto_nhds_unique hlim₁ hlim₂; linarith

end IsJumpDirichletHeatKernel

/-- Non-tautology witness: vanishing densities $(p, p_D) = (0, 0)$ refute
`IsJumpDirichletHeatKernel` for every jump kernel $J$. -/
theorem not_isJumpDirichletHeatKernel_zero (d : ℕ)
    (J : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    ¬ IsJumpDirichletHeatKernel J
      (0 : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
      (0 : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) := fun h ↦
  not_isConservativeKilledHeatKernelFamily_zero d h.killedFamily
/-- Canonical Euclidean pure-jump Hunt and Dynkin–Hunt killed Dirichlet heat-kernel specification
for a jump kernel $(\beta, \alpha, \psi, \kappa)$, ambient transition density $p$, and killed
open-domain density family $p_D$ on $\mathbb{R}^d$:
1. $(\beta, \alpha, \psi, \kappa)$ is an admissible jump kernel (`IsAdmissibleJumpKernel`);
2. $(p, p_D)$ is a conservative open-domain killed heat-kernel family
   (`IsConservativeKilledHeatKernelFamily`);
3. For every open set $D \subseteq \mathbb{R}^d$ and all compactly supported Lipschitz functions
   $u, v$ with $\mathrm{tsupport}\,u, \mathrm{tsupport}\,v \subseteq D$, the small-time semigroup
   difference quotient converges to $\frac{1}{2}\mathcal{E}_{\mathbb{R}^d}(u, v)$;
4. For all open $U \subseteq D$ and measurable $V' \subseteq V \subseteq D$ disjoint from $U$,
   `SatisfiesIkedaWatanabeLowerBound` holds with `stableLikeJumpKernel β α ψ κ`;
5. In the transient dimension regime $(d : \mathbb{R}) > \alpha\cdot\mathbf{1}_{\beta = 0} +
   2\cdot\mathbf{1}_{\beta \ne 0}$, every nonempty compact obstacle $K \subseteq \mathbb{R}^d$
   admits a Green-potential balayage kernel $\nu_K$ for `greenFunction p` dominating the
   finite-time exit probability $1 - \mathrm{survivalProb}\,(p_{K^c})\,K^c\,t\,x$ on $K^c$. -/
@[expose] def IsJumpHuntHeatKernel {d : ℕ} (β : ℝ≥0∞) (α : ℝ) (ψ : ℝ → ℝ)
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  IsAdmissibleJumpKernel β α ψ κ ∧
    IsConservativeKilledHeatKernelFamily p pD ∧
    (∀ D : Set (EuclideanSpace ℝ (Fin d)), IsOpen D →
      ∀ {K_u K_v : ℝ≥0} {u v : EuclideanSpace ℝ (Fin d) → ℝ},
        HasCompactSupport u → HasCompactSupport v →
        LipschitzWith K_u u → LipschitzWith K_v v →
        tsupport u ⊆ D → tsupport v ⊆ D →
        Tendsto (fun t : ℝ ↦
          t⁻¹ * ∫ x in D, u x * (v x - ∫ y in D, pD D t x y * v y))
          (nhdsWithin 0 (Set.Ioi 0))
          (nhds ((1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ u v))) ∧
    (∀ D U V' V : Set (EuclideanSpace ℝ (Fin d)),
      IsOpen D → IsOpen U → U ⊆ D → MeasurableSet V' → MeasurableSet V →
        V' ⊆ V → V ⊆ D → Disjoint U V' →
        SatisfiesIkedaWatanabeLowerBound (pD U) (pD D)
          (stableLikeJumpKernel β α ψ κ) U V' V volume) ∧
    (((if β = 0 then α else 2) < (d : ℝ)) →
      ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → K.Nonempty →
        ∃ ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)),
          IsGreenBalayageKernel (greenFunction p) K ν ∧
          ∀ t > 0, ∀ x ∈ Kᶜ,
            1 - survivalProb (pD Kᶜ) Kᶜ t x volume ≤ balayageHittingProb ν K x)
/-- Definitional characterization of `IsJumpHuntHeatKernel`. -/
@[grind =] lemma isJumpHuntHeatKernel_iff {d : ℕ} (β : ℝ≥0∞) (α : ℝ) (ψ : ℝ → ℝ)
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsJumpHuntHeatKernel β α ψ κ p pD ↔
      IsAdmissibleJumpKernel β α ψ κ ∧ IsConservativeKilledHeatKernelFamily p pD ∧
        (∀ D : Set (EuclideanSpace ℝ (Fin d)), IsOpen D →
          ∀ {K_u K_v : ℝ≥0} {u v : EuclideanSpace ℝ (Fin d) → ℝ},
            HasCompactSupport u → HasCompactSupport v → LipschitzWith K_u u → LipschitzWith K_v v →
            tsupport u ⊆ D → tsupport v ⊆ D →
            Tendsto (fun t : ℝ ↦ t⁻¹ * ∫ x in D, u x * (v x - ∫ y in D, pD D t x y * v y))
              (nhdsWithin 0 (Set.Ioi 0))
              (nhds ((1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ u v))) ∧
        (∀ D U V' V : Set (EuclideanSpace ℝ (Fin d)),
          IsOpen D → IsOpen U → U ⊆ D → MeasurableSet V' → MeasurableSet V → V' ⊆ V → V ⊆ D →
            Disjoint U V' → SatisfiesIkedaWatanabeLowerBound (pD U) (pD D)
              (stableLikeJumpKernel β α ψ κ) U V' V volume) ∧
        (((if β = 0 then α else 2) < (d : ℝ)) →
          ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → K.Nonempty →
            ∃ ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)),
              IsGreenBalayageKernel (greenFunction p) K ν ∧
              ∀ t > 0, ∀ x ∈ Kᶜ,
                1 - survivalProb (pD Kᶜ) Kᶜ t x volume ≤ balayageHittingProb ν K x) := Iff.rfl

namespace IsJumpHuntHeatKernel
section ProjectionsAndCore
variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
/-- Underlying jump kernel admissibility condition from `IsJumpHuntHeatKernel`. -/
lemma admissible (h : IsJumpHuntHeatKernel β α ψ κ p pD) : IsAdmissibleJumpKernel β α ψ κ := h.1
/-- Every `IsJumpHuntHeatKernel` realizes `IsJumpDirichletHeatKernel`. -/
lemma isJumpDirichletHeatKernel (h : IsJumpHuntHeatKernel β α ψ κ p pD) :
    IsJumpDirichletHeatKernel (stableLikeJumpKernel β α ψ κ) p pD := ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩
/-- Underlying conservative killed heat-kernel family from `IsJumpHuntHeatKernel`. -/
lemma killedFamily (h : IsJumpHuntHeatKernel β α ψ κ p pD) :
    IsConservativeKilledHeatKernelFamily p pD := h.2.1
/-- Small-time Dirichlet form convergence on open sets for compactly supported Lipschitz maps. -/
lemma tendsto_dirichletForm (h : IsJumpHuntHeatKernel β α ψ κ p pD)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {K_u K_v : ℝ≥0} {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_supp : HasCompactSupport u) (hv_supp : HasCompactSupport v)
    (hu_lip : LipschitzWith K_u u) (hv_lip : LipschitzWith K_v v)
    (hu_D : tsupport u ⊆ D) (hv_D : tsupport v ⊆ D) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * ∫ x in D, u x * (v x - ∫ y in D, pD D t x y * v y))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ u v)) :=
  h.2.2.1 D hD hu_supp hv_supp hu_lip hv_lip hu_D hv_D
/-- Ikeda–Watanabe single-jump lower bound between disjoint subsets of an open domain. -/
lemma ikedaWatanabe (h : IsJumpHuntHeatKernel β α ψ κ p pD)
    {D U V' V : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hU : IsOpen U) (hUD : U ⊆ D)
    (hV' : MeasurableSet V') (hV : MeasurableSet V) (hV'V : V' ⊆ V) (hVD : V ⊆ D)
    (hdisj : Disjoint U V') :
    SatisfiesIkedaWatanabeLowerBound (pD U) (pD D) (stableLikeJumpKernel β α ψ κ) U V' V volume :=
  h.2.2.2.1 D U V' V hD hU hUD hV' hV hV'V hVD hdisj
/-- Existence of a Green-potential balayage kernel on compact obstacles in the transient regime. -/
lemma exists_balayage (h : IsJumpHuntHeatKernel β α ψ κ p pD)
    (htrans : (if β = 0 then α else 2) < (d : ℝ))
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (hKne : K.Nonempty) :
    ∃ ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)),
      IsGreenBalayageKernel (greenFunction p) K ν ∧
      ∀ t > 0, ∀ x ∈ Kᶜ, 1 - survivalProb (pD Kᶜ) Kᶜ t x volume ≤ balayageHittingProb ν K x :=
  h.2.2.2.2 htrans K hK hKne
/-- Whole-space small-time generator convergence of the ambient Hunt transition density $p$ to
$\frac{1}{2}\mathcal{E}_{\mathbb{R}^d}(u, v)$ on compactly supported Lipschitz functions. -/
theorem tendsto_dirichletForm_ambient (h : IsJumpHuntHeatKernel β α ψ κ p pD)
    {K_u K_v : ℝ≥0} {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_supp : HasCompactSupport u) (hv_supp : HasCompactSupport v)
    (hu_lip : LipschitzWith K_u u) (hv_lip : LipschitzWith K_v v) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * ∫ x, u x * (v x - ∫ y, p t x y * v y))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ u v)) :=
  h.isJumpDirichletHeatKernel.tendsto_dirichletForm_ambient hu_supp hv_supp hu_lip hv_lip
/-- Green-function domain monotonicity $G_{p_{D_1}}(x, y) \le G_{p_{D_2}}(x, y)$ across open
domains $D_1 \subseteq D_2$ whenever $t \mapsto p(t, x, y)$ is integrable on $(0, \infty)$. -/
theorem greenFunction_mono_domain (h : IsJumpHuntHeatKernel β α ψ κ p pD)
    {D₁ D₂ : Set (EuclideanSpace ℝ (Fin d))} (hD₁ : IsOpen D₁) (hD₂ : IsOpen D₂)
    (hsub : D₁ ⊆ D₂) {x y : EuclideanSpace ℝ (Fin d)}
    (hint : IntegrableOn (fun t ↦ p t x y) (Ioi 0) volume) :
    greenFunction (pD D₁) x y ≤ greenFunction (pD D₂) x y :=
  h.isJumpDirichletHeatKernel.greenFunction_mono_domain hD₁ hD₂ hsub hint
/-- Ambient Green-function domination $G_{p_D}(x, y) \le G_p(x, y)$ for every open
$D \subseteq \mathbb{R}^d$ whenever $t \mapsto p(t, x, y)$ is integrable on $(0, \infty)$. -/
theorem greenFunction_le_ambient (h : IsJumpHuntHeatKernel β α ψ κ p pD)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) {x y : EuclideanSpace ℝ (Fin d)}
    (hint : IntegrableOn (fun t ↦ p t x y) (Ioi 0) volume) :
    greenFunction (pD D) x y ≤ greenFunction p x y :=
  h.isJumpDirichletHeatKernel.greenFunction_le_ambient hD hint
/-- Exterior balayage transition probability lower bound: in the transient dimension regime, every
nonempty compact obstacle $K \subseteq \mathbb{R}^d$ admits a Green balayage kernel $\nu_K$ such
that for every target $H \subseteq K^c$, $t > 0$, and $x \in K^c$,
$\mathrm{transitionProb}\,p\,t\,x\,H - \mathrm{balayageHittingProb}\,\nu_K\,K\,x \le
\mathrm{transitionProb}\,(p_{K^c})\,t\,x\,H$. -/
theorem exists_balayage_transitionProb_lower (h : IsJumpHuntHeatKernel β α ψ κ p pD)
    (htrans : (if β = 0 then α else 2) < (d : ℝ))
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (hKne : K.Nonempty) :
    ∃ ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)),
      IsGreenBalayageKernel (greenFunction p) K ν ∧
      ∀ {H : Set (EuclideanSpace ℝ (Fin d))}, H ⊆ Kᶜ →
        ∀ {t : ℝ}, 0 < t → ∀ x ∈ Kᶜ,
          transitionProb p t x H volume - balayageHittingProb ν K x ≤
            transitionProb (pD Kᶜ) t x H volume := by
  obtain ⟨ν, hbal, hexit⟩ := h.exists_balayage htrans hK hKne
  refine ⟨ν, hbal, fun {H} hHK {t} ht x hx ↦ ?_⟩
  have hopen : IsOpen Kᶜ := hK.isClosed.isOpen_compl
  exact balayage_transitionProb_lower (h.killedFamily.isSymmetricSubMarkovDensity hopen)
    h.killedFamily.isSymmetricSubMarkovDensity_ambient ht hHK
    (fun y _ ↦ h.killedFamily.le_ambient hopen ht x y) (hexit t ht x hx)
/-- Constant-bound Ikeda–Watanabe single-jump lower bound for a pure-jump Hunt heat-kernel system
from an inner open domain $U \subseteq D$ into a disjoint finite-measure landing set
$V' \subseteq V \subseteq D$. -/
theorem ikedaWatanabe_lower_of_const_bounds (h : IsJumpHuntHeatKernel β α ψ κ p pD)
    {D U V' V : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hU : IsOpen U) (hUD : U ⊆ D)
    (hV' : MeasurableSet V') (hV : MeasurableSet V) (hV'V : V' ⊆ V) (hVD : V ⊆ D)
    (hdisj : Disjoint U V') (hV'fin : volume V' ≠ ⊤)
    {t c_s c_J c_v M_J : ℝ} (ht : 0 < t) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U)
    (hcs : 0 ≤ c_s) (hcJ : 0 ≤ c_J) (hcv : 0 ≤ c_v)
    (hJ : ∀ z ∈ U, ∀ w ∈ V',
      c_J ≤ stableLikeJumpKernel β α ψ κ z w ∧ stableLikeJumpKernel β α ψ κ z w ≤ M_J)
    (hsurv : ∀ s ∈ Ioo 0 t, c_s ≤ survivalProb (pD U) U s x volume)
    (htrans : ∀ s ∈ Ioo 0 t, ∀ w ∈ V', c_v ≤ transitionProb (pD D) (t - s) w V volume) :
    t * c_s * c_J * c_v * volume.real V' ≤ transitionProb (pD D) t x V volume :=
  h.isJumpDirichletHeatKernel.ikedaWatanabe_lower_of_const_bounds
    (measurable_uncurry_stableLikeJumpKernel h.admissible.hasTemperingProfile
      h.admissible.hasEllipticHolderJumpCoeff)
    hD hU hUD hV' hV hV'V hVD hdisj hV'fin ht hx hcs hcJ hcv hJ hsurv htrans

end ProjectionsAndCore

/-- Uniqueness of the nonlocal Dirichlet form from the killed transition density on any open set
$D \subseteq \mathbb{R}^d$: if two pure-jump Hunt heat-kernel systems share the same killed density
on $D$, their whole-space nonlocal Dirichlet forms agree on all compactly supported Lipschitz
functions supported in $D$. -/
theorem dirichletForm_eq_of_pD_eq {d : ℕ}
    {β₁ β₂ : ℝ≥0∞} {α₁ α₂ : ℝ} {ψ₁ ψ₂ : ℝ → ℝ}
    {κ₁ κ₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {p₁ p₂ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {pD₁ pD₂ : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (h₁ : IsJumpHuntHeatKernel β₁ α₁ ψ₁ κ₁ p₁ pD₁)
    (h₂ : IsJumpHuntHeatKernel β₂ α₂ ψ₂ κ₂ p₂ pD₂)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hpD : pD₁ D = pD₂ D)
    {K_u K_v : ℝ≥0} {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_supp : HasCompactSupport u) (hv_supp : HasCompactSupport v)
    (hu_lip : LipschitzWith K_u u) (hv_lip : LipschitzWith K_v v)
    (hu_D : tsupport u ⊆ D) (hv_D : tsupport v ⊆ D) :
    nonlocalEuclideanDirichletForm β₁ α₁ ψ₁ κ₁ Set.univ u v =
      nonlocalEuclideanDirichletForm β₂ α₂ ψ₂ κ₂ Set.univ u v :=
  IsJumpDirichletHeatKernel.dirichletForm_eq_of_pD_eq
    h₁.isJumpDirichletHeatKernel h₂.isJumpDirichletHeatKernel hD hpD
    hu_supp hv_supp hu_lip hv_lip hu_D hv_D

end IsJumpHuntHeatKernel

/-- Non-tautology witness: vanishing densities $(p, p_D) = (0, 0)$ refute `IsJumpHuntHeatKernel`
for every parameter tuple $(\beta, \alpha, \psi, \kappa)$. -/
theorem not_isJumpHuntHeatKernel_zero (d : ℕ) (β : ℝ≥0∞) (α : ℝ) (ψ : ℝ → ℝ)
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    ¬ IsJumpHuntHeatKernel β α ψ κ
      (0 : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
      (0 : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) := fun h ↦
  not_isConservativeKilledHeatKernelFamily_zero d h.killedFamily
/-- Non-tautology witness: a vanishing jump coefficient $\kappa \equiv 0$ refutes
`IsJumpHuntHeatKernel` for every transition-density pair $(p, p_D)$. -/
theorem not_isJumpHuntHeatKernel_zero_coeff (d : ℕ) (β : ℝ≥0∞) (α : ℝ) (ψ : ℝ → ℝ)
    (p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    ¬ IsJumpHuntHeatKernel β α ψ (fun _ _ ↦ 0) p pD := fun h ↦
  not_isAdmissibleJumpKernel_zero_coeff d β α ψ h.admissible
/-- Explicit `Nontrivial` negative witness for `IsJumpHuntHeatKernel`: in every dimension
$d \ge 1$, there exists an admissible jump kernel $(\beta, \alpha, \psi, \kappa)$ together with
vanishing densities $(0, 0)$ violating `IsJumpHuntHeatKernel`. -/
theorem exists_not_isJumpHuntHeatKernel {d : ℕ} (hd : 1 ≤ d) :
    ∃ (_ : Nontrivial (EuclideanSpace ℝ (Fin d)))
      (β : ℝ≥0∞) (α : ℝ) (ψ : ℝ → ℝ)
      (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
      (p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
      (pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ),
      IsAdmissibleJumpKernel β α ψ κ ∧ ¬ IsJumpHuntHeatKernel β α ψ κ p pD := by
  have hadm := isAdmissibleJumpKernel_canonical hd zero_lt_one one_lt_two 1 zero_lt_one
  exact ⟨hadm.nontrivial_space, 1, 1, canonicalTemperingProfile 1 1,
    perturbedEllipticJumpCoeff d, 0, 0, hadm,
    not_isJumpHuntHeatKernel_zero d 1 1 (canonicalTemperingProfile 1 1)
      (perturbedEllipticJumpCoeff d)⟩

end JumpHuntHeatKernel

end PaperLib.ProbabilityTheory
