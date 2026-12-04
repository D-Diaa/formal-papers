module

public import PaperLib.Analysis.MagneticSchrodinger.CovariantCalculus
public import PaperLib.Analysis.Sobolev.GagliardoNirenberg.PlanarInterpolation

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Planar Magnetic Gagliardo--Nirenberg--Sobolev and $L^4$ Ladyzhenskaya Inequalities

Develops whole-space magnetic Gagliardo--Nirenberg--Sobolev and $L^4$ Ladyzhenskaya interpolation
inequalities on the Euclidean plane `EuclideanSpace ℝ (Fin 2)` for abelian $U(1)$ connections
$A \colon \mathbb{R}^2 \to \mathbb{R}^2$ acting on complex scalar fields
$\Phi \colon \mathbb{R}^2 \to \mathbb{C}$:

1. **Pointwise covariant gradient and Hessian norms**: Euclidean norms
   `MagneticSchrodinger.covariantGradNorm` ($\lvert \mathbf{D} \Phi \rvert$) and
   `MagneticSchrodinger.covariantHessNorm` ($\lvert \mathbf{D}^{(2)} \Phi \rvert$), exact gauge
   invariance, and the smooth regularized diamagnetic Fréchet-derivative bound
   $\lVert D(\sqrt{\lVert \Phi \rVert^2 + \varepsilon^2} - \varepsilon)(x) \rVert \le
     \lvert \mathbf{D} \Phi(x) \rvert$.
2. **All-exponent planar magnetic Gagliardo--Nirenberg--Sobolev inequality (`2 ≤ p < ∞`)**:
   $$\lVert \Phi \rVert_{L^p(\mathbb{R}^2)} \le \mathrm{planarGNSConst}(p)\,
     \lVert \Phi \rVert_{L^2(\mathbb{R}^2)}^{2/p}\,
     \lVert \lvert \mathbf{D} \Phi \rvert \rVert_{L^2(\mathbb{R}^2)}^{1 - 2/p}.$$
3. **Planar magnetic $L^2$ gradient and $L^4$ Ladyzhenskaya interpolations**: proves via radial
   cutoff integration by parts and the covariant Hermitian product rule (requiring no decay of
   $\Phi$ at infinity in the $L^\infty$--$H^2$ case) that
   $$\lVert \mathbf{D}_a \Phi \rVert_{L^2(\mathbb{R}^2)} \le \sqrt{2}\,
     \lVert \Phi \rVert_{L^2(\mathbb{R}^2)}^{1/2}\,
     \lVert \mathbf{D}_a \mathbf{D}_a \Phi \rVert_{L^2(\mathbb{R}^2)}^{1/2},$$
   $$\lVert \lvert \mathbf{D} \Phi \rvert \rVert_{L^4(\mathbb{R}^2)} \le 2 \sqrt{6}\,
     \lVert \Phi \rVert_{L^\infty(\mathbb{R}^2)}^{1/2}\,
     \lVert \lvert \mathbf{D}^{(2)} \Phi \rvert \rVert_{L^2(\mathbb{R}^2)}^{1/2}.$$

## Main declarations

* `MagneticSchrodinger.covariantGradNorm`, `MagneticSchrodinger.covariantHessNorm`,
  `MagneticSchrodinger.covariantGradNorm_gaugeTransform`,
  `MagneticSchrodinger.covariantHessNorm_gaugeTransform`.
* `MagneticSchrodinger.eLpNorm_le_magnetic_planar_gns`,
  `MagneticSchrodinger.eLpNorm_two_covariantCoordDeriv_le`,
  `MagneticSchrodinger.eLpNorm_four_covariantCoordDeriv_le`,
  `MagneticSchrodinger.eLpNorm_four_covariantGradNorm_le`,
  `MagneticSchrodinger.exists_planar_magnetic_gn4_witness`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace MagneticSchrodinger

section CovariantNorms

variable {d : ℕ}

/-- Pointwise Euclidean norm $\lvert \mathbf{D} \Phi(x) \rvert =
\bigl(\sum_{a} \lVert \mathbf{D}_a \Phi(x) \rVert^2\bigr)^{1/2}$ of the abelian covariant
gradient on `EuclideanSpace ℝ (Fin d)`. -/
@[expose] def covariantGradNorm
    (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Φ : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  √(∑ a : Fin d, ‖covariantCoordDeriv A a Φ x‖ ^ 2)

/-- Definitional equality for `MagneticSchrodinger.covariantGradNorm`. -/
theorem covariantGradNorm_def
    (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Φ : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    covariantGradNorm A Φ x = √(∑ a : Fin d, ‖covariantCoordDeriv A a Φ x‖ ^ 2) := rfl

theorem covariantGradNorm_nonneg
    (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Φ : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ covariantGradNorm A Φ x := Real.sqrt_nonneg _

@[simp]
theorem covariantGradNorm_zero
    (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    covariantGradNorm A 0 x = 0 := by simp [covariantGradNorm]

/-- Pointwise Hilbert--Schmidt norm $\lvert \mathbf{D}^{(2)} \Phi(x) \rvert =
\bigl(\sum_{a, b} \lVert \mathbf{D}_a \mathbf{D}_b \Phi(x) \rVert^2\bigr)^{1/2}$ of the second
covariant derivative tensor on `EuclideanSpace ℝ (Fin d)`. -/
@[expose] def covariantHessNorm
    (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Φ : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  √(∑ a : Fin d, ∑ b : Fin d, ‖covariantCoordDeriv A a (covariantCoordDeriv A b Φ) x‖ ^ 2)

/-- Definitional equality for `MagneticSchrodinger.covariantHessNorm`. -/
theorem covariantHessNorm_def
    (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Φ : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    covariantHessNorm A Φ x =
      √(∑ a : Fin d, ∑ b : Fin d,
        ‖covariantCoordDeriv A a (covariantCoordDeriv A b Φ) x‖ ^ 2) := rfl

theorem covariantHessNorm_nonneg
    (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Φ : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ covariantHessNorm A Φ x := Real.sqrt_nonneg _

@[simp]
theorem covariantHessNorm_zero
    (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    covariantHessNorm A 0 x = 0 := by
  have h0 (b : Fin d) : covariantCoordDeriv A b 0 = 0 :=
    funext (covariantCoordDeriv_zero_field A b)
  simp [covariantHessNorm, h0]

theorem norm_covariantCoordDeriv_le_covariantGradNorm
    (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Φ : EuclideanSpace ℝ (Fin d) → ℂ) (a : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    ‖covariantCoordDeriv A a Φ x‖ ≤ covariantGradNorm A Φ x :=
  Real.le_sqrt_of_sq_le
    (Finset.single_le_sum
      (f := fun b : Fin d ↦ ‖covariantCoordDeriv A b Φ x‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ a))

theorem norm_covariantCoordDeriv_two_le_covariantHessNorm
    (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Φ : EuclideanSpace ℝ (Fin d) → ℂ) (a b : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    ‖covariantCoordDeriv A a (covariantCoordDeriv A b Φ) x‖ ≤ covariantHessNorm A Φ x := by
  refine Real.le_sqrt_of_sq_le ?_
  have h1 : ‖covariantCoordDeriv A a (covariantCoordDeriv A b Φ) x‖ ^ 2 ≤
      ∑ c : Fin d, ‖covariantCoordDeriv A a (covariantCoordDeriv A c Φ) x‖ ^ 2 :=
    Finset.single_le_sum
      (f := fun c : Fin d ↦ ‖covariantCoordDeriv A a (covariantCoordDeriv A c Φ) x‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ b)
  have h2 : ∑ c : Fin d, ‖covariantCoordDeriv A a (covariantCoordDeriv A c Φ) x‖ ^ 2 ≤
      ∑ r : Fin d, ∑ c : Fin d, ‖covariantCoordDeriv A r (covariantCoordDeriv A c Φ) x‖ ^ 2 :=
    Finset.single_le_sum
      (f := fun r : Fin d ↦
        ∑ c : Fin d, ‖covariantCoordDeriv A r (covariantCoordDeriv A c Φ) x‖ ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ a)
  exact h1.trans h2

theorem covariantGradNorm_planar_le_add
    (A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (Φ : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    covariantGradNorm A Φ x ≤
      ‖covariantCoordDeriv A 0 Φ x‖ + ‖covariantCoordDeriv A 1 Φ x‖ := by
  rw [covariantGradNorm_def, Fin.sum_univ_two]
  exact Real.sqrt_le_iff.mpr
    ⟨add_nonneg (norm_nonneg _) (norm_nonneg _),
      by nlinarith [norm_nonneg (covariantCoordDeriv A 0 Φ x),
        norm_nonneg (covariantCoordDeriv A 1 Φ x)]⟩

/-- Gauge invariance of `covariantGradNorm` under
$(A, \Phi) \mapsto (A + \nabla \chi, e^{i\chi}\Phi)$. -/
theorem covariantGradNorm_gaugeTransform
    (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {χ : EuclideanSpace ℝ (Fin d) → ℝ} {Φ : EuclideanSpace ℝ (Fin d) → ℂ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hχ : DifferentiableAt ℝ χ x) (hΦ : DifferentiableAt ℝ Φ x) :
    covariantGradNorm (fun y ↦ A y + ∇ χ y)
        (fun y ↦ Complex.exp (Complex.I * (χ y : ℂ)) * Φ y) x =
      covariantGradNorm A Φ x := by
  simp only [covariantGradNorm_def]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [covariantCoordDeriv_gaugeTransform A a hχ hΦ, norm_mul,
    mul_comm Complex.I (χ x : ℂ), Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Gauge invariance of `covariantHessNorm` under
$(A, \Phi) \mapsto (A + \nabla \chi, e^{i\chi}\Phi)$ for $A \in C^1$, $\chi \in C^2$, and
$\Phi \in C^2$. -/
theorem covariantHessNorm_gaugeTransform
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {χ : EuclideanSpace ℝ (Fin d) → ℝ} {Φ : EuclideanSpace ℝ (Fin d) → ℂ}
    (hA : ContDiff ℝ 1 A) (hχ : ContDiff ℝ 2 χ) (hΦ : ContDiff ℝ 2 Φ)
    (x : EuclideanSpace ℝ (Fin d)) :
    covariantHessNorm (fun y ↦ A y + ∇ χ y)
        (fun y ↦ Complex.exp (Complex.I * (χ y : ℂ)) * Φ y) x =
      covariantHessNorm A Φ x := by
  simp only [covariantHessNorm_def]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  have hfn (c : Fin d) : covariantCoordDeriv (fun y ↦ A y + ∇ χ y) c
      (fun y ↦ Complex.exp (Complex.I * (χ y : ℂ)) * Φ y) =
      fun y ↦ Complex.exp (Complex.I * (χ y : ℂ)) * covariantCoordDeriv A c Φ y := by
    ext y
    exact covariantCoordDeriv_gaugeTransform A c
      (hχ.differentiable (by norm_num) y) (hΦ.differentiable (by norm_num) y)
  have hDb_diff : DifferentiableAt ℝ (covariantCoordDeriv A b Φ) x :=
    (contDiff_covariantCoordDeriv hA (hΦ.of_le (by norm_num)) b).differentiable one_ne_zero x
  rw [hfn b, covariantCoordDeriv_gaugeTransform A a (hχ.differentiable (by norm_num) x) hDb_diff,
    norm_mul, mul_comm Complex.I (χ x : ℂ), Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma continuous_sum_finset {ι X : Type*} [TopologicalSpace X]
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | @insert a t hat ih =>
    have ha : Continuous (f a) := hf a (Finset.mem_insert_self a t)
    have ht : Continuous (fun x ↦ ∑ i ∈ t, f i x) :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum : (fun x ↦ ∑ i ∈ insert a t, f i x) = f a + fun x ↦ ∑ i ∈ t, f i x := by
      ext x
      exact Finset.sum_insert hat
    rw [hsum]
    exact ha.add ht

private lemma continuous_covariantCoordDeriv_of_contDiff
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Φ : EuclideanSpace ℝ (Fin d) → ℂ}
    (hA : Continuous A) (hΦ : ContDiff ℝ 1 Φ) (a : Fin d) :
    Continuous (covariantCoordDeriv A a Φ) := by
  have heq : covariantCoordDeriv A a Φ = fun x ↦
      fderiv ℝ Φ x (coordBasisVec a) - Complex.I * ((A x a : ℝ) : ℂ) * Φ x := by
    ext x
    rw [covariantCoordDeriv_def,
      ((hΦ.differentiable one_ne_zero x).hasFDerivAt.hasLineDerivAt (coordBasisVec a)).lineDeriv]
  rw [heq]
  have h1 : Continuous (fun x ↦ fderiv ℝ Φ x (coordBasisVec a)) :=
    (hΦ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h2 : Continuous (fun x ↦ Complex.I * ((A x a : ℝ) : ℂ) * Φ x) :=
    (continuous_const.mul (Complex.continuous_ofReal.comp
      ((EuclideanSpace.proj a : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous.comp hA))).mul
      hΦ.continuous
  exact h1.sub h2

theorem continuous_covariantGradNorm
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Φ : EuclideanSpace ℝ (Fin d) → ℂ}
    (hA : Continuous A) (hΦ : ContDiff ℝ 1 Φ) :
    Continuous (covariantGradNorm A Φ) := by
  unfold covariantGradNorm
  exact Real.continuous_sqrt.comp <| continuous_sum_finset Finset.univ fun a _ ↦
    (continuous_covariantCoordDeriv_of_contDiff hA hΦ a).norm.pow 2

theorem continuous_covariantHessNorm
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Φ : EuclideanSpace ℝ (Fin d) → ℂ}
    (hA : ContDiff ℝ 1 A) (hΦ : ContDiff ℝ 2 Φ) :
    Continuous (covariantHessNorm A Φ) := by
  unfold covariantHessNorm
  refine Real.continuous_sqrt.comp <| continuous_sum_finset Finset.univ fun a _ ↦
    continuous_sum_finset Finset.univ fun b _ ↦ ?_
  have hDb : ContDiff ℝ 1 (covariantCoordDeriv A b Φ) :=
    contDiff_covariantCoordDeriv hA (hΦ.of_le (by norm_num)) b
  exact (continuous_covariantCoordDeriv_of_contDiff hA.continuous hDb a).norm.pow 2

private lemma norm_fderiv_real_eq_sqrt_sum_lineDeriv
    {g : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hg : DifferentiableAt ℝ g x) :
    ‖fderiv ℝ g x‖ = √(∑ a : Fin d, |lineDeriv ℝ g x (coordBasisVec a)| ^ 2) := by
  rw [← toDual_gradient (𝕜 := ℝ) (f := g) (x := x), LinearIsometryEquiv.norm_map,
    EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have h1 : ⟪∇ g x, coordBasisVec a⟫_ℝ = fderiv ℝ g x (coordBasisVec a) := by
    rw [← InnerProductSpace.toDual_apply_apply, toDual_gradient]
  have h2 : ⟪∇ g x, coordBasisVec a⟫_ℝ = (∇ g x) a := by
    rw [coordBasisVec_def, EuclideanSpace.inner_single_right, conj_trivial, one_mul]
  have h3 : fderiv ℝ g x (coordBasisVec a) = lineDeriv ℝ g x (coordBasisVec a) :=
    ((hg.hasFDerivAt.hasLineDerivAt (coordBasisVec a)).lineDeriv).symm
  rw [Real.norm_eq_abs, h2.symm.trans (h1.trans h3)]

private def regModulus (ε : ℝ) (Φ : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  √(‖Φ x‖ ^ 2 + ε ^ 2) - ε

private lemma regModulus_props {ε : ℝ} (hε : 0 < ε)
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Φ : EuclideanSpace ℝ (Fin d) → ℂ} (hΦ : ContDiff ℝ 1 Φ) :
    ContDiff ℝ 1 (regModulus ε Φ) ∧
    (∀ x, 0 ≤ regModulus ε Φ x) ∧
    (∀ x, regModulus ε Φ x ≤ ‖Φ x‖) ∧
    (∀ x, ‖fderiv ℝ (regModulus ε Φ) x‖ ≤ covariantGradNorm A Φ x) := by
  have hsq0 : ContDiff ℝ 1 (fun y ↦ ‖Φ y‖ ^ 2) := by
    have heq : (fun y ↦ ‖Φ y‖ ^ 2) = fun y ↦ Complex.reCLM (starRingEnd ℂ (Φ y) * Φ y) := by
      ext y; rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; rfl
    rw [heq]
    exact Complex.reCLM.contDiff.comp ((Complex.conjCLE.contDiff.comp hΦ).mul hΦ)
  have hsqrt_cd : ContDiff ℝ 1 (fun y ↦ √(‖Φ y‖ ^ 2 + ε ^ 2)) :=
    (hsq0.add contDiff_const).sqrt fun _ ↦ by positivity
  have hcd : ContDiff ℝ 1 (regModulus ε Φ) := hsqrt_cd.sub contDiff_const
  refine ⟨hcd, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · dsimp [regModulus]
    have hle : ε ≤ √(‖Φ x‖ ^ 2 + ε ^ 2) :=
      Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖Φ x‖])
    linarith
  · dsimp [regModulus]
    have hle : √(‖Φ x‖ ^ 2 + ε ^ 2) ≤ ‖Φ x‖ + ε :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [norm_nonneg (Φ x)]⟩
    linarith
  · rw [norm_fderiv_real_eq_sqrt_sum_lineDeriv (hcd.differentiable one_ne_zero x),
      covariantGradNorm_def]
    refine Real.sqrt_le_sqrt <| Finset.sum_le_sum fun a _ ↦ ?_
    have hsub_ld : lineDeriv ℝ (regModulus ε Φ) x (coordBasisVec a) =
        lineDeriv ℝ (fun y ↦ √(‖Φ y‖ ^ 2 + ε ^ 2)) x (coordBasisVec a) := by
      have hf := ((hsqrt_cd.differentiable one_ne_zero x).hasFDerivAt.sub_const ε).hasLineDerivAt
        (coordBasisVec a)
      exact hf.lineDeriv.trans
        (((hsqrt_cd.differentiable one_ne_zero x).hasFDerivAt.hasLineDerivAt
          (coordBasisVec a)).lineDeriv.symm)
    rw [hsub_ld]
    exact sq_le_sq.mpr (by
      rw [abs_abs, abs_norm]
      exact abs_lineDeriv_sqrt_norm_sq_add_le A a hε (hΦ.differentiable one_ne_zero x))

private lemma tendsto_regModulus (Φ : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun k : ℕ ↦ regModulus ((k : ℝ) + 1)⁻¹ Φ x) atTop (𝓝 ‖Φ x‖) := by
  have hε0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hsq : Tendsto (fun k : ℕ ↦ ‖Φ x‖ ^ 2 + (((k : ℝ) + 1)⁻¹) ^ 2) atTop
      (𝓝 (‖Φ x‖ ^ 2 + 0 ^ 2)) := tendsto_const_nhds.add (hε0.pow 2)
  have hsqrt : Tendsto (fun k : ℕ ↦ √(‖Φ x‖ ^ 2 + (((k : ℝ) + 1)⁻¹) ^ 2)) atTop
      (𝓝 √(‖Φ x‖ ^ 2 + 0 ^ 2)) := (Real.continuous_sqrt.tendsto _).comp hsq
  simpa [regModulus, Real.sqrt_sq (norm_nonneg (Φ x))] using hsqrt.sub hε0

end CovariantNorms

section PlanarMagneticInequalities

private lemma eLpNorm_le_of_tendsto_norm {F : Type*} [NormedAddCommGroup F]
    {p : ℝ≥0} (hp : 0 < p)
    {f : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ} {g : EuclideanSpace ℝ (Fin 2) → F}
    (hf : ∀ k, Continuous (f k)) (hg : Continuous g)
    {M : ℕ → ℝ≥0∞} {M_lim : ℝ≥0∞}
    (hM : ∀ k, eLpNorm (f k) (p : ℝ≥0∞) volume ≤ M k)
    (hM_lim : Tendsto M atTop (𝓝 M_lim))
    (hlim : ∀ x, Tendsto (fun k ↦ |f k x|) atTop (𝓝 ‖g x‖)) :
    eLpNorm g (p : ℝ≥0∞) volume ≤ M_lim := by
  have hp0 : (p : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hp.ne'
  have hptop : (p : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  have hpr : 0 < (p : ℝ) := mod_cast hp
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop (hg.aestronglyMeasurable (μ := volume)),
    ENNReal.coe_toReal]
  have hpt_liminf (x : EuclideanSpace ℝ (Fin 2)) :
      ‖g x‖ₑ ^ (p : ℝ) = liminf (fun k ↦ ‖f k x‖ₑ ^ (p : ℝ)) atTop := by
    have ht1 : Tendsto (fun k ↦ ‖f k x‖ₑ) atTop (𝓝 ‖g x‖ₑ) := by
      simpa only [Real.eNorm_eq_ofReal_abs, ofReal_norm] using
        ENNReal.tendsto_ofReal (hlim x)
    exact (ht1.ennrpow_const (p : ℝ)).liminf_eq.symm
  have hfatou : ∫⁻ x, ‖g x‖ₑ ^ (p : ℝ) ≤
      liminf (fun k ↦ ∫⁻ x, ‖f k x‖ₑ ^ (p : ℝ)) atTop := by
    simp_rw [hpt_liminf]
    exact lintegral_liminf_le fun k ↦ (hf k).measurable.eNorm.pow_const (p : ℝ)
  have hk_lint (k : ℕ) : ∫⁻ x, ‖f k x‖ₑ ^ (p : ℝ) ≤ M k ^ (p : ℝ) := by
    have heq := eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop
      ((hf k).aestronglyMeasurable (μ := volume))
    rw [ENNReal.coe_toReal] at heq
    have hpow := ENNReal.rpow_le_rpow (hM k) hpr.le
    rw [heq, ← ENNReal.rpow_mul, one_div_mul_cancel hpr.ne', ENNReal.rpow_one] at hpow
    exact hpow
  have hM_pow_lim : Tendsto (fun k ↦ M k ^ (p : ℝ)) atTop (𝓝 (M_lim ^ (p : ℝ))) :=
    hM_lim.ennrpow_const (p : ℝ)
  have hlint_le : ∫⁻ x, ‖g x‖ₑ ^ (p : ℝ) ≤ M_lim ^ (p : ℝ) :=
    hfatou.trans ((liminf_le_liminf (Eventually.of_forall hk_lint)).trans_eq hM_pow_lim.liminf_eq)
  have hroot := ENNReal.rpow_le_rpow hlint_le (one_div_nonneg.mpr hpr.le)
  rwa [← ENNReal.rpow_mul, mul_one_div_cancel hpr.ne', ENNReal.rpow_one] at hroot

/-- **Planar magnetic Gagliardo--Nirenberg--Sobolev inequality (`2 ≤ p < ∞`)**: for every
connection $A \colon \mathbb{R}^2 \to \mathbb{R}^2$, field
$\Phi \in C^1(\mathbb{R}^2; \mathbb{C}) \cap L^2(\mathbb{R}^2)$, and finite exponent $p \ge 2$,
$\lVert \Phi \rVert_{L^p(\mathbb{R}^2)} \le \mathrm{planarGNSConst}(p)\,
  \lVert \Phi \rVert_{L^2(\mathbb{R}^2)}^{2/p}\,
  \lVert \mathrm{covariantGradNorm}\ A\ \Phi \rVert_{L^2(\mathbb{R}^2)}^{1 - 2/p}$. -/
theorem eLpNorm_le_magnetic_planar_gns
    {A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {Φ : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hΦ : ContDiff ℝ 1 Φ) (hΦ2 : MemLp Φ 2 volume)
    {p : ℝ≥0} (hp : 2 ≤ p) :
    eLpNorm Φ (p : ℝ≥0∞) volume ≤
      (MeasureTheory.planarGNSConst p : ℝ≥0∞) *
        eLpNorm Φ 2 volume ^ (2 / (p : ℝ)) *
        eLpNorm (covariantGradNorm A Φ) 2 volume ^ (1 - 2 / (p : ℝ)) := by
  let u : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun k ↦ regModulus ((k : ℝ) + 1)⁻¹ Φ
  have hε_pos (k : ℕ) : 0 < ((k : ℝ) + 1)⁻¹ :=
    inv_pos.mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hu_props (k : ℕ) := regModulus_props (hε_pos k) (A := A) hΦ
  have hu_l2_le (k : ℕ) : eLpNorm (u k) 2 volume ≤ eLpNorm Φ 2 volume :=
    eLpNorm_mono_ae ((hu_props k).1.continuous.aestronglyMeasurable (μ := volume))
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg ((hu_props k).2.1 x)]
        exact (hu_props k).2.2.1 x)
  have hdu_l2_le (k : ℕ) :
      eLpNorm (fderiv ℝ (u k)) 2 volume ≤ eLpNorm (covariantGradNorm A Φ) 2 volume :=
    eLpNorm_mono_real
      (((hu_props k).1.continuous_fderiv one_ne_zero).aestronglyMeasurable (μ := volume))
      (hu_props k).2.2.2
  set B : ℝ≥0∞ := (MeasureTheory.planarGNSConst p : ℝ≥0∞) *
    eLpNorm Φ 2 volume ^ (2 / (p : ℝ)) *
    eLpNorm (covariantGradNorm A Φ) 2 volume ^ (1 - 2 / (p : ℝ))
  have hk_bound (k : ℕ) : eLpNorm (u k) (p : ℝ≥0∞) volume ≤ B := by
    have hu2_k : MemLp (u k) 2 volume := (hu_l2_le k).trans_lt hΦ2.eLpNorm_lt_top
    have hgns := MeasureTheory.eLpNorm_le_planar_gns (hu_props k).1 hu2_k hp
    have hθ0 : 0 ≤ 2 / (p : ℝ) := by have : (2 : ℝ) ≤ p := mod_cast hp; positivity
    have h1θ0 : 0 ≤ 1 - 2 / (p : ℝ) := by
      have hp_r : (2 : ℝ) ≤ p := mod_cast hp
      exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr hp_r)
    refine hgns.trans ?_
    dsimp [B]
    gcongr
    · exact hu_l2_le k
    · exact hdu_l2_le k
  refine eLpNorm_le_of_tendsto_norm (zero_lt_two.trans_le hp)
    (fun k ↦ (hu_props k).1.continuous) hΦ.continuous
    hk_bound tendsto_const_nhds (fun x ↦ ?_)
  have ht := tendsto_regModulus Φ x
  exact ht.congr fun k ↦ (abs_of_nonneg ((hu_props k).2.1 x)).symm

private lemma integral_lineDeriv_eq_zero_of_hasCompactSupport {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContDiff ℝ 1 g) (hcs : HasCompactSupport g) (a : Fin d) :
    ∫ x, lineDeriv ℝ g x (coordBasisVec a) = 0 := by
  obtain ⟨R, hR⟩ := hcs.isCompact.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin d))
  let R1 : ℝ := max R 1
  have hR1_pos : 0 < R1 := lt_of_lt_of_le one_pos (le_max_right R 1)
  have htsub : tsupport g ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) R1 :=
    hR.trans (ball_subset_ball (le_max_left R 1))
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
    ⟨R1, R1 + 1, hR1_pos, by linarith⟩
  let ζ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ) :=
    ⟨b, b.contDiff, b.hasCompactSupport, subset_univ _⟩
  have hw := (TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn (μ := volume)
    (Ω := (⊤ : Opens (EuclideanSpace ℝ (Fin d)))) hg.contDiffOn).hasWeakLineDerivOn
    (coordBasisVec a)
  have hibp := hw.integral_lineDeriv_smul_eq_neg_integral_smul ζ
  have hgrad_eq (x : EuclideanSpace ℝ (Fin d)) :
      innerSL ℝ (∇ g x) (coordBasisVec a) = lineDeriv ℝ g x (coordBasisVec a) := by
    rw [innerSL_apply_apply, ← InnerProductSpace.toDual_apply_apply, toDual_gradient,
      ((hg.differentiable one_ne_zero x).hasFDerivAt.hasLineDerivAt (coordBasisVec a)).lineDeriv]
  simp only [smul_eq_mul, hgrad_eq] at hibp
  have hlhs_zero (x : EuclideanSpace ℝ (Fin d)) :
      lineDeriv ℝ (ζ : EuclideanSpace ℝ (Fin d) → ℝ) x (coordBasisVec a) * g x = 0 := by
    by_cases hx : g x = 0
    · simp [hx]
    · have hmem : x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) R1 :=
        htsub (subset_tsupport g (Function.mem_support.mpr hx))
      have hconst_ev : (ζ : EuclideanSpace ℝ (Fin d) → ℝ) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hmem) fun y hy ↦
          b.one_of_mem_closedBall (ball_subset_closedBall hy)
      have hfd0 : HasFDerivAt (ζ : EuclideanSpace ℝ (Fin d) → ℝ) 0 x :=
        (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) x).congr_of_eventuallyEq hconst_ev
      rw [(hfd0.hasLineDerivAt (coordBasisVec a)).lineDeriv]
      simp
  have hrhs_eq (x : EuclideanSpace ℝ (Fin d)) :
      (ζ : EuclideanSpace ℝ (Fin d) → ℝ) x * lineDeriv ℝ g x (coordBasisVec a) =
        lineDeriv ℝ g x (coordBasisVec a) := by
    by_cases hx : x ∈ tsupport g
    · have h1 : (ζ : EuclideanSpace ℝ (Fin d) → ℝ) x = 1 :=
        b.one_of_mem_closedBall (ball_subset_closedBall (htsub hx))
      rw [h1, one_mul]
    · have hzero_ev : g =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem ((isClosed_tsupport g).isOpen_compl.mem_nhds hx) fun y hy ↦
          image_eq_zero_of_notMem_tsupport hy
      have hfd0 : HasFDerivAt g 0 x :=
        (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x).congr_of_eventuallyEq hzero_ev
      rw [(hfd0.hasLineDerivAt (coordBasisVec a)).lineDeriv]
      simp
  simp only [hlhs_zero, integral_zero, hrhs_eq] at hibp
  linarith

private abbrev planarBump : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) :=
  ⟨1, 2, one_pos, one_lt_two⟩

private lemma integrable_of_vanish_outside_compact {F : Type*} [NormedAddCommGroup F]
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K)
    {u : EuclideanSpace ℝ (Fin 2) → F} (hu : Continuous u)
    (hvan : ∀ x, x ∉ K → u x = 0) :
    Integrable u volume := by
  refine hu.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact hK fun x hx ↦ ?_)
  by_contra hnot
  exact Function.mem_support.mp hx (hvan x hnot)

private lemma exists_planarBump_lineDeriv_bound :
    ∃ B1 : ℝ, 0 ≤ B1 ∧
      ∀ (a : Fin 2) (x : EuclideanSpace ℝ (Fin 2)),
        |lineDeriv ℝ (planarBump : EuclideanSpace ℝ (Fin 2) → ℝ) x (coordBasisVec a)| ≤ B1 := by
  obtain ⟨B1, hB1⟩ := ((planarBump.contDiff (n := 2)).continuous_fderiv
    (by norm_num)).bounded_above_of_compact_support (planarBump.hasCompactSupport.fderiv (𝕜 := ℝ))
  refine ⟨max B1 0, le_max_right _ _, fun a x ↦ ?_⟩
  have hld : lineDeriv ℝ (planarBump : EuclideanSpace ℝ (Fin 2) → ℝ) x (coordBasisVec a) =
      fderiv ℝ (planarBump : EuclideanSpace ℝ (Fin 2) → ℝ) x (coordBasisVec a) :=
    (((planarBump.contDiff (n := 1)).differentiable one_ne_zero x).hasFDerivAt.hasLineDerivAt
      (coordBasisVec a)).lineDeriv
  rw [hld, ← Real.norm_eq_abs]
  calc ‖fderiv ℝ (planarBump : EuclideanSpace ℝ (Fin 2) → ℝ) x (coordBasisVec a)‖
      ≤ ‖fderiv ℝ (planarBump : EuclideanSpace ℝ (Fin 2) → ℝ) x‖ * ‖coordBasisVec a‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ = ‖fderiv ℝ (planarBump : EuclideanSpace ℝ (Fin 2) → ℝ) x‖ := by simp
    _ ≤ max B1 0 := (hB1 x).trans (le_max_left _ _)

private lemma scaled_planarBump_props {R : ℝ} (hR : 0 < R)
    {B1 : ℝ} (hB1 : ∀ (a : Fin 2) (x : EuclideanSpace ℝ (Fin 2)),
      |lineDeriv ℝ (planarBump : EuclideanSpace ℝ (Fin 2) → ℝ) x (coordBasisVec a)| ≤ B1) :
    let χ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ planarBump (R⁻¹ • x)
    ContDiff ℝ 2 χ ∧ HasCompactSupport χ ∧
    (∀ x, 0 ≤ χ x) ∧ (∀ x, χ x ≤ 1) ∧
    (∀ x, x ∉ ball (0 : EuclideanSpace ℝ (Fin 2)) (2 * R) → χ x = 0) ∧
    (∀ (a : Fin 2) (x : EuclideanSpace ℝ (Fin 2)),
      |lineDeriv ℝ χ x (coordBasisVec a)| ≤ B1 * R⁻¹) := by
  intro χ
  have hcd : ContDiff ℝ 2 χ := (planarBump.contDiff (n := 2)).comp (contDiff_const_smul R⁻¹)
  have hcs : HasCompactSupport χ :=
    planarBump.hasCompactSupport.comp_smul (inv_ne_zero hR.ne')
  refine ⟨hcd, hcs, fun x ↦ planarBump.nonneg, fun x ↦ planarBump.le_one,
    fun x hx ↦ ?_, fun a x ↦ ?_⟩
  · apply planarBump.zero_of_le_dist
    rw [dist_zero_right]
    rw [mem_ball, dist_zero_right, not_lt] at hx
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
    calc (2 : ℝ) = R⁻¹ * (2 * R) := by field_simp [hR.ne']
      _ ≤ R⁻¹ * ‖x‖ := mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr hR.le)
  · have hfd_smul : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ R⁻¹ • y)
        (R⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) x :=
      (hasFDerivAt_id x).const_smul R⁻¹
    have hfd_comp := (((planarBump.contDiff (n := 1)).differentiable one_ne_zero
      (R⁻¹ • x)).hasFDerivAt.comp x hfd_smul).hasLineDerivAt (coordBasisVec a)
    have hld_b := (((planarBump.contDiff (n := 1)).differentiable one_ne_zero
      (R⁻¹ • x)).hasFDerivAt.hasLineDerivAt (coordBasisVec a)).lineDeriv
    have heq : lineDeriv ℝ χ x (coordBasisVec a) =
        R⁻¹ * lineDeriv ℝ (planarBump : EuclideanSpace ℝ (Fin 2) → ℝ) (R⁻¹ • x)
          (coordBasisVec a) :=
      hfd_comp.lineDeriv.trans (by
        simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
          map_smul, smul_eq_mul, hld_b])
    rw [heq, abs_mul, abs_of_pos (inv_pos.mpr hR), mul_comm]
    exact mul_le_mul_of_nonneg_right (hB1 a (R⁻¹ • x)) (inv_nonneg.mpr hR.le)

/-- Direct identity `(∫ x, ‖u x‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = (eLpNorm u 2 volume).toReal`. -/
private lemma rpow_half_integral_norm_sq_eq {F : Type*} [NormedAddCommGroup F]
    {u : EuclideanSpace ℝ (Fin 2) → F} (hu : MemLp u 2 volume) :
    (∫ x, ‖u x‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = (eLpNorm u 2 volume).toReal := by
  have hu_nn : 0 ≤ᵐ[volume] fun x ↦ ‖u x‖ ^ (2 : ℝ) :=
    Eventually.of_forall fun x ↦ by positivity
  have hu_meas : AEStronglyMeasurable (fun x ↦ ‖u x‖ ^ (2 : ℝ)) volume :=
    (Continuous.rpow_const continuous_norm fun _ ↦ Or.inr (by norm_num)).comp_aestronglyMeasurable
      hu.aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae hu_nn hu_meas,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hu.aestronglyMeasurable,
    ENNReal.toReal_ofNat, ← ENNReal.toReal_rpow]
  congr 2
  refine lintegral_congr fun x ↦ ?_
  rw [← ofReal_norm (u x), ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]

/-- **Planar magnetic $L^2$ gradient interpolation**: for $A \in C^1(\mathbb{R}^2; \mathbb{R}^2)$
and $\Phi \in C^2(\mathbb{R}^2; \mathbb{C})$ with $\Phi \in L^2$ and
$\mathbf{D}_a \mathbf{D}_a \Phi \in L^2$,
$\lVert \mathbf{D}_a \Phi \rVert_{L^2(\mathbb{R}^2)} \le \sqrt{2}\,
  \lVert \Phi \rVert_{L^2(\mathbb{R}^2)}^{1/2}\,
  \lVert \mathbf{D}_a \mathbf{D}_a \Phi \rVert_{L^2(\mathbb{R}^2)}^{1/2}$. -/
theorem eLpNorm_two_covariantCoordDeriv_le
    {A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {Φ : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hA : ContDiff ℝ 1 A) (hΦ : ContDiff ℝ 2 Φ)
    (hΦ2 : MemLp Φ 2 volume)
    (a : Fin 2)
    (hDaa2 : MemLp (covariantCoordDeriv A a (covariantCoordDeriv A a Φ)) 2 volume) :
    eLpNorm (covariantCoordDeriv A a Φ) 2 volume ≤
      ENNReal.ofReal (√2) *
        eLpNorm Φ 2 volume ^ (1 / 2 : ℝ) *
        eLpNorm (covariantCoordDeriv A a (covariantCoordDeriv A a Φ)) 2 volume ^ (1 / 2 : ℝ) := by
  obtain ⟨B1, hB1_nn, hB1⟩ := exists_planarBump_lineDeriv_bound
  set Ψ := covariantCoordDeriv A a Φ
  set DΨ := covariantCoordDeriv A a Ψ
  have hΨ_cd : ContDiff ℝ 1 Ψ := contDiff_covariantCoordDeriv hA (hΦ.of_le (by norm_num)) a
  have hDΨ_cont : Continuous DΨ := continuous_covariantCoordDeriv_of_contDiff hA.continuous hΨ_cd a
  set NΦ : ℝ := (eLpNorm Φ 2 volume).toReal
  set NH : ℝ := (eLpNorm DΨ 2 volume).toReal
  have hNΦ_nn : 0 ≤ NΦ := ENNReal.toReal_nonneg
  have hNH_nn : 0 ≤ NH := ENNReal.toReal_nonneg
  let f : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun k x ↦ planarBump (((k : ℝ) + 1)⁻¹ • x) * ‖Ψ x‖
  let M : ℕ → ℝ≥0∞ := fun k ↦
    ENNReal.ofReal (√(2 * NΦ * NH + 4 * B1 ^ 2 * (((k : ℝ) + 1)⁻¹) ^ 2 * NΦ ^ 2))
  have hf_cont (k : ℕ) : Continuous (f k) :=
    ((planarBump.contDiff (n := 1)).continuous.comp (continuous_const_smul _)).mul
      hΨ_cd.continuous.norm
  have hk_bound (k : ℕ) : eLpNorm (f k) ((2 : ℝ≥0) : ℝ≥0∞) volume ≤ M k := by
    set R : ℝ := (k : ℝ) + 1
    have hR : 0 < R := by dsimp [R]; positivity
    obtain ⟨hχ_cd, hχ_cs, hχ_nn, hχ_le1, hχ_supp, hχ_ld⟩ := scaled_planarBump_props hR hB1
    set χ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ planarBump (R⁻¹ • x)
    let hre : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (starRingEnd ℂ (Φ x) * Ψ x).re
    have hhre_cd : ContDiff ℝ 1 hre :=
      Complex.reCLM.contDiff.comp
        ((Complex.conjCLE.contDiff.comp (hΦ.of_le (by norm_num))).mul hΨ_cd)
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (χ ^ 2) x * hre x
    have hg_cd : ContDiff ℝ 1 g := ((hχ_cd.of_le (by norm_num)).pow 2).mul hhre_cd
    have hg_cs : HasCompactSupport g := (hχ_cs.comp_left (zero_pow two_ne_zero)).mul_right
    have hint0 := integral_lineDeriv_eq_zero_of_hasCompactSupport hg_cd hg_cs a
    have hld_pt (x : EuclideanSpace ℝ (Fin 2)) :
        χ x ^ 2 * ‖Ψ x‖ ^ 2 ≤
          lineDeriv ℝ g x (coordBasisVec a) +
            (χ x ^ 2 * (‖Φ x‖ * ‖DΨ x‖) +
              (2 * B1 * R⁻¹) * (‖Φ x‖ * (χ x * ‖Ψ x‖))) := by
      have hχ1 := (hχ_cd.of_le (by norm_num)).differentiable one_ne_zero x
      have hΦ1 := (hΦ.of_le (by norm_num)).differentiable one_ne_zero x
      have hΨ1 := hΨ_cd.differentiable one_ne_zero x
      have hhre1 := hhre_cd.differentiable one_ne_zero x
      have hχ2_fd := (hχ1.hasFDerivAt.pow 2).hasLineDerivAt (coordBasisVec a)
      have hχ_ld_eq := (hχ1.hasFDerivAt.hasLineDerivAt (coordBasisVec a)).lineDeriv
      have hχ2_ld : lineDeriv ℝ (χ ^ 2) x (coordBasisVec a) =
          2 * χ x * lineDeriv ℝ χ x (coordBasisVec a) :=
        hχ2_fd.lineDeriv.trans (by simp [smul_apply, smul_eq_mul, ← hχ_ld_eq])
      have hhre_ld : lineDeriv ℝ hre x (coordBasisVec a) =
          ‖Ψ x‖ ^ 2 + (starRingEnd ℂ (Φ x) * DΨ x).re := by
        have hprod_diff : DifferentiableAt ℝ (fun y ↦ starRingEnd ℂ (Φ y) * Ψ y) x :=
          (Complex.conjCLE.differentiableAt.comp x hΦ1).mul hΨ1
        have hclm := (Complex.reCLM.hasFDerivAt.comp x hprod_diff.hasFDerivAt).hasLineDerivAt
          (coordBasisVec a)
        have hm := covariant_mul_conj_deriv A a hΦ1 hΨ1
        have hψψ : (starRingEnd ℂ (Ψ x) * Ψ x).re = ‖Ψ x‖ ^ 2 := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
        exact hclm.lineDeriv.trans (by
          rw [ContinuousLinearMap.comp_apply,
            ← (hprod_diff.hasFDerivAt.hasLineDerivAt (coordBasisVec a)).lineDeriv,
            hm, Complex.reCLM_apply, Complex.add_re, hψψ])
      have hg_ld : lineDeriv ℝ g x (coordBasisVec a) =
          2 * χ x * lineDeriv ℝ χ x (coordBasisVec a) * hre x +
            χ x ^ 2 * (‖Ψ x‖ ^ 2 + (starRingEnd ℂ (Φ x) * DΨ x).re) := by
        have hm := (((hχ1.pow 2).hasFDerivAt.mul hhre1.hasFDerivAt).hasLineDerivAt
          (coordBasisVec a)).lineDeriv
        exact hm.trans (by
          rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
            ← (((hχ1.pow 2).hasFDerivAt.hasLineDerivAt (coordBasisVec a)).lineDeriv),
            ← ((hhre1.hasFDerivAt.hasLineDerivAt (coordBasisVec a)).lineDeriv),
            hχ2_ld, hhre_ld, Pi.pow_apply]
          ring)
      have hb1 : |(starRingEnd ℂ (Φ x) * DΨ x).re| ≤ ‖Φ x‖ * ‖DΨ x‖ :=
        (Complex.abs_re_le_norm _).trans (by simp)
      have hb2 : |hre x| ≤ ‖Φ x‖ * ‖Ψ x‖ :=
        (Complex.abs_re_le_norm _).trans (by simp)
      have hterm1 : -(χ x ^ 2 * (starRingEnd ℂ (Φ x) * DΨ x).re) ≤
          χ x ^ 2 * (‖Φ x‖ * ‖DΨ x‖) := by
        have := neg_abs_le ((starRingEnd ℂ (Φ x) * DΨ x).re)
        nlinarith [sq_nonneg (χ x), hb1]
      have hterm2 : -(2 * χ x * lineDeriv ℝ χ x (coordBasisVec a) * hre x) ≤
          (2 * B1 * R⁻¹) * (‖Φ x‖ * (χ x * ‖Ψ x‖)) := by
        have habs : |2 * χ x * lineDeriv ℝ χ x (coordBasisVec a) * hre x| ≤
            (2 * B1 * R⁻¹) * (‖Φ x‖ * (χ x * ‖Ψ x‖)) := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg zero_le_two, abs_of_nonneg (hχ_nn x)]
          have h2χB : 0 ≤ 2 * χ x * (B1 * R⁻¹) :=
            mul_nonneg (mul_nonneg zero_le_two (hχ_nn x))
              (mul_nonneg hB1_nn (inv_nonneg.mpr hR.le))
          calc 2 * χ x * |lineDeriv ℝ χ x (coordBasisVec a)| * |hre x|
              ≤ 2 * χ x * (B1 * R⁻¹) * (‖Φ x‖ * ‖Ψ x‖) :=
                mul_le_mul
                  (mul_le_mul_of_nonneg_left (hχ_ld a x) (mul_nonneg zero_le_two (hχ_nn x)))
                  hb2 (abs_nonneg _) h2χB
            _ = (2 * B1 * R⁻¹) * (‖Φ x‖ * (χ x * ‖Ψ x‖)) := by ring
        linarith [neg_abs_le (2 * χ x * lineDeriv ℝ χ x (coordBasisVec a) * hre x)]
      linarith [hg_ld]
    have hK_ball : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin 2)) (2 * R)) :=
      isCompact_closedBall _ _
    have hχ_out (x : EuclideanSpace ℝ (Fin 2))
        (hx : x ∉ closedBall (0 : EuclideanSpace ℝ (Fin 2)) (2 * R)) : χ x = 0 :=
      hχ_supp x (fun hmem ↦ hx (ball_subset_closedBall hmem))
    have hint_lhs : Integrable (fun x ↦ χ x ^ 2 * ‖Ψ x‖ ^ 2) volume :=
      integrable_of_vanish_outside_compact hK_ball
        ((hχ_cd.continuous.pow 2).mul (hΨ_cd.continuous.norm.pow 2))
        (fun x hx ↦ by simp [hχ_out x hx])
    have hint_dg : Integrable (fun x ↦ lineDeriv ℝ g x (coordBasisVec a)) volume := by
      have hcont : Continuous (fun x ↦ lineDeriv ℝ g x (coordBasisVec a)) := by
        have hfn : (fun x ↦ lineDeriv ℝ g x (coordBasisVec a)) =
            fun x ↦ fderiv ℝ g x (coordBasisVec a) :=
          funext fun x ↦
            ((hg_cd.differentiable one_ne_zero x).hasFDerivAt.hasLineDerivAt
              (coordBasisVec a)).lineDeriv
        rw [hfn]
        exact (hg_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const
      refine hcont.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hg_cs.isCompact fun x hx ↦ ?_)
      by_contra hnot
      have hzero_ev : g =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem ((isClosed_tsupport g).isOpen_compl.mem_nhds hnot) fun y hy ↦
          image_eq_zero_of_notMem_tsupport hy
      have hfd0 : HasFDerivAt g 0 x :=
        (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x).congr_of_eventuallyEq hzero_ev
      exact Function.mem_support.mp hx
        (by simp [(hfd0.hasLineDerivAt (coordBasisVec a)).lineDeriv])
    have hint_e1 : Integrable (fun x ↦ χ x ^ 2 * (‖Φ x‖ * ‖DΨ x‖)) volume :=
      integrable_of_vanish_outside_compact hK_ball
        ((hχ_cd.continuous.pow 2).mul (hΦ.continuous.norm.mul hDΨ_cont.norm))
        (fun x hx ↦ by simp [hχ_out x hx])
    have hint_e2 : Integrable (fun x ↦ (2 * B1 * R⁻¹) * (‖Φ x‖ * (χ x * ‖Ψ x‖))) volume :=
      integrable_of_vanish_outside_compact hK_ball
        (continuous_const.mul (hΦ.continuous.norm.mul (hχ_cd.continuous.mul hΨ_cd.continuous.norm)))
        (fun x hx ↦ by simp [hχ_out x hx])
    have hint_le : ∫ x, χ x ^ 2 * ‖Ψ x‖ ^ 2 ≤
        (∫ x, lineDeriv ℝ g x (coordBasisVec a)) +
          (∫ x, χ x ^ 2 * (‖Φ x‖ * ‖DΨ x‖)) +
          (2 * B1 * R⁻¹) * (∫ x, ‖Φ x‖ * (χ x * ‖Ψ x‖)) := by
      let e1 : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ χ x ^ 2 * (‖Φ x‖ * ‖DΨ x‖)
      let e2 : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (2 * B1 * R⁻¹) * (‖Φ x‖ * (χ x * ‖Ψ x‖))
      let dg : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ lineDeriv ℝ g x (coordBasisVec a)
      have hm1 : ∫ x, χ x ^ 2 * ‖Ψ x‖ ^ 2 ≤ ∫ x, (dg + (e1 + e2)) x :=
        integral_mono hint_lhs (hint_dg.add (hint_e1.add hint_e2)) hld_pt
      have hadd1 : ∫ x, (dg + (e1 + e2)) x = (∫ x, dg x) + ∫ x, (e1 + e2) x :=
        integral_add hint_dg (hint_e1.add hint_e2)
      have hadd2 : ∫ x, (e1 + e2) x = (∫ x, e1 x) + ∫ x, e2 x :=
        integral_add hint_e1 hint_e2
      have hcmul : ∫ x, e2 x = (2 * B1 * R⁻¹) * (∫ x, ‖Φ x‖ * (χ x * ‖Ψ x‖)) :=
        integral_const_mul _ _
      exact hm1.trans_eq (by rw [hadd1, hadd2, hcmul, ← add_assoc])
    rw [hint0, zero_add] at hint_le
    set Ik : ℝ := ∫ x, (χ x * ‖Ψ x‖) ^ (2 : ℝ)
    have hIk_eq : ∫ x, χ x ^ 2 * ‖Ψ x‖ ^ 2 = Ik := by
      dsimp [Ik]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [Real.rpow_two]; ring
    have hIk_nn : 0 ≤ Ik := by
      rw [← hIk_eq]
      exact integral_nonneg fun x ↦ by positivity
    have hfk_l2 : MemLp (f k) 2 volume :=
      (hf_cont k).memLp_of_hasCompactSupport (hχ_cs.mul_right)
    have hcs1 : ∫ x, χ x ^ 2 * (‖Φ x‖ * ‖DΨ x‖) ≤ NΦ * NH := by
      have hle_pt : ∀ x, χ x ^ 2 * (‖Φ x‖ * ‖DΨ x‖) ≤ ‖Φ x‖ * ‖DΨ x‖ := fun x ↦
        mul_le_of_le_one_left (by positivity) (pow_le_one₀ (hχ_nn x) (hχ_le1 x))
      have hint_prod : Integrable (fun x ↦ ‖Φ x‖ * ‖DΨ x‖) volume :=
        hΦ2.norm.integrable_mul hDaa2.norm
      calc ∫ x, χ x ^ 2 * (‖Φ x‖ * ‖DΨ x‖)
          ≤ ∫ x, ‖Φ x‖ * ‖DΨ x‖ := integral_mono hint_e1 hint_prod hle_pt
        _ ≤ (∫ x, ‖Φ x‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
              (∫ x, ‖DΨ x‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
            integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
              (Eventually.of_forall fun x ↦ norm_nonneg (Φ x))
              (Eventually.of_forall fun x ↦ norm_nonneg (DΨ x))
              (by simpa using hΦ2.norm) (by simpa using hDaa2.norm)
        _ = NΦ * NH := by
            rw [rpow_half_integral_norm_sq_eq hΦ2, rpow_half_integral_norm_sq_eq hDaa2]
    have hcs2 : ∫ x, ‖Φ x‖ * (χ x * ‖Ψ x‖) ≤ NΦ * √Ik := by
      have hh := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
        (Eventually.of_forall fun x ↦ norm_nonneg (Φ x))
        (Eventually.of_forall fun x ↦ mul_nonneg (hχ_nn x) (norm_nonneg (Ψ x)))
        (by simpa using hΦ2.norm) (by simpa [f, R] using hfk_l2)
      rw [rpow_half_integral_norm_sq_eq hΦ2, ← Real.sqrt_eq_rpow] at hh
      exact hh
    rw [hIk_eq] at hint_le
    have hquad : Ik ≤ 2 * NΦ * NH + 4 * B1 ^ 2 * (R⁻¹) ^ 2 * NΦ ^ 2 := by
      have h2B1R : 0 ≤ 2 * B1 * R⁻¹ :=
        mul_nonneg (mul_nonneg zero_le_two hB1_nn) (inv_nonneg.mpr hR.le)
      have hstep : Ik ≤ NΦ * NH + (2 * B1 * R⁻¹) * (NΦ * √Ik) :=
        hint_le.trans (add_le_add hcs1 (mul_le_mul_of_nonneg_left hcs2 h2B1R))
      have hsq_id : (√Ik) ^ 2 = Ik := Real.sq_sqrt hIk_nn
      have hyoung : 0 ≤ (√Ik - 2 * B1 * R⁻¹ * NΦ) ^ 2 := sq_nonneg _
      nlinarith
    have hfk_norm : (eLpNorm (f k) 2 volume).toReal = √Ik := by
      rw [← rpow_half_integral_norm_sq_eq hfk_l2, Real.sqrt_eq_rpow]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      have hf_eq : |f k x| = χ x * ‖Ψ x‖ := abs_of_nonneg (mul_nonneg (hχ_nn x) (norm_nonneg _))
      rw [Real.norm_eq_abs, hf_eq]
    have henn : eLpNorm (f k) ((2 : ℝ≥0) : ℝ≥0∞) volume = ENNReal.ofReal (√Ik) := by
      rw [ENNReal.coe_ofNat, ← hfk_norm, ENNReal.ofReal_toReal hfk_l2.eLpNorm_ne_top]
    rw [henn]
    exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt hquad)
  have hM_lim : Tendsto M atTop (𝓝 (ENNReal.ofReal (√(2 * NΦ * NH)))) := by
    have h0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hin : Tendsto
        (fun k : ℕ ↦ 2 * NΦ * NH + 4 * B1 ^ 2 * (((k : ℝ) + 1)⁻¹) ^ 2 * NΦ ^ 2) atTop
        (𝓝 (2 * NΦ * NH + 4 * B1 ^ 2 * 0 ^ 2 * NΦ ^ 2)) :=
      tendsto_const_nhds.add ((tendsto_const_nhds.mul (h0.pow 2)).mul tendsto_const_nhds)
    have hcomp : Tendsto
        (fun k : ℕ ↦ √(2 * NΦ * NH + 4 * B1 ^ 2 * (((k : ℝ) + 1)⁻¹) ^ 2 * NΦ ^ 2)) atTop
        (𝓝 (√(2 * NΦ * NH + 4 * B1 ^ 2 * 0 ^ 2 * NΦ ^ 2))) :=
      (Real.continuous_sqrt.tendsto _).comp hin
    have hrt : Tendsto
        (fun k : ℕ ↦ √(2 * NΦ * NH + 4 * B1 ^ 2 * (((k : ℝ) + 1)⁻¹) ^ 2 * NΦ ^ 2)) atTop
        (𝓝 (√(2 * NΦ * NH))) := by simpa using hcomp
    exact ENNReal.tendsto_ofReal hrt
  have hf_lim (x : EuclideanSpace ℝ (Fin 2)) :
      Tendsto (fun k : ℕ ↦ |f k x|) atTop (𝓝 ‖Ψ x‖) := by
    have ht : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ • x) atTop
        (𝓝 (0 : EuclideanSpace ℝ (Fin 2))) := by
      simpa only [one_div, zero_smul] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const x
    have hb1 : ∀ᶠ k : ℕ in atTop, planarBump (((k : ℝ) + 1)⁻¹ • x) = 1 :=
      ht.eventually planarBump.eventuallyEq_one
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hb1] with k hk
    simp [f, hk]
  have hres := eLpNorm_le_of_tendsto_norm (p := 2) zero_lt_two hf_cont hΨ_cd.continuous
    hk_bound hM_lim hf_lim
  rw [ENNReal.coe_ofNat] at hres
  refine hres.trans_eq ?_
  rw [mul_assoc 2 NΦ NH, Real.sqrt_mul zero_le_two, Real.sqrt_mul hNΦ_nn,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    Real.sqrt_eq_rpow NΦ, Real.sqrt_eq_rpow NH,
    ← ENNReal.ofReal_rpow_of_nonneg hNΦ_nn (by norm_num),
    ← ENNReal.ofReal_rpow_of_nonneg hNH_nn (by norm_num),
    ENNReal.ofReal_toReal hΦ2.eLpNorm_ne_top,
    ENNReal.ofReal_toReal hDaa2.eLpNorm_ne_top, ← mul_assoc]

private lemma norm_le_toReal_eLpNorm_top {F : Type*} [NormedAddCommGroup F]
    {u : EuclideanSpace ℝ (Fin 2) → F} (hu : Continuous u) (hu_top : MemLp u ⊤ volume)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ‖u x‖ ≤ (eLpNorm u ⊤ volume).toReal := by
  set M : ℝ := (eLpNorm u ⊤ volume).toReal
  have hae : ∀ᵐ y ∂volume, ‖u y‖ ≤ M := by
    have h1 := ae_le_eLpNormEssSup (f := u) (μ := volume)
    rw [← eLpNorm_exponent_top (hu.aestronglyMeasurable (μ := volume))] at h1
    filter_upwards [h1] with y hy
    have htr := ENNReal.toReal_mono hu_top.eLpNorm_ne_top hy
    rwa [toReal_eNorm] at htr
  have hdense : Dense {y | ‖u y‖ ≤ M} := volume.dense_of_ae hae
  have hclosed : IsClosed {y | ‖u y‖ ≤ M} := isClosed_le hu.norm continuous_const
  have huniv : closure {y | ‖u y‖ ≤ M} = univ := hdense.closure_eq
  have hx_mem : x ∈ closure {y | ‖u y‖ ≤ M} := by rw [huniv]; trivial
  exact hclosed.closure_subset hx_mem

/-- **Coordinate planar magnetic $L^4$ Ladyzhenskaya inequality**: for
$A \in C^1(\mathbb{R}^2; \mathbb{R}^2)$ and $\Phi \in C^2(\mathbb{R}^2; \mathbb{C})$ with
$\Phi \in L^\infty(\mathbb{R}^2)$ and $\mathbf{D}_a \mathbf{D}_a \Phi \in L^2(\mathbb{R}^2)$
(with no decay condition on $\Phi$ at infinity),
$\lVert \mathbf{D}_a \Phi \rVert_{L^4(\mathbb{R}^2)} \le \sqrt{6}\,
  \lVert \Phi \rVert_{L^\infty(\mathbb{R}^2)}^{1/2}\,
  \lVert \mathbf{D}_a \mathbf{D}_a \Phi \rVert_{L^2(\mathbb{R}^2)}^{1/2}$. -/
theorem eLpNorm_four_covariantCoordDeriv_le
    {A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {Φ : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hA : ContDiff ℝ 1 A) (hΦ : ContDiff ℝ 2 Φ)
    (hΦ_top : MemLp Φ ⊤ volume)
    (a : Fin 2)
    (hDaa2 : MemLp (covariantCoordDeriv A a (covariantCoordDeriv A a Φ)) 2 volume) :
    eLpNorm (covariantCoordDeriv A a Φ) 4 volume ≤
      ENNReal.ofReal (√6) *
        eLpNorm Φ ⊤ volume ^ (1 / 2 : ℝ) *
        eLpNorm (covariantCoordDeriv A a (covariantCoordDeriv A a Φ)) 2 volume ^ (1 / 2 : ℝ) := by
  obtain ⟨B1, hB1_nn, hB1⟩ := exists_planarBump_lineDeriv_bound
  set Ψ := covariantCoordDeriv A a Φ
  set DΨ := covariantCoordDeriv A a Ψ
  have hΨ_cd : ContDiff ℝ 1 Ψ := contDiff_covariantCoordDeriv hA (hΦ.of_le (by norm_num)) a
  have hDΨ_cont : Continuous DΨ := continuous_covariantCoordDeriv_of_contDiff hA.continuous hΨ_cd a
  set Minf : ℝ := (eLpNorm Φ ⊤ volume).toReal
  set NH : ℝ := (eLpNorm DΨ 2 volume).toReal
  have hMinf_nn : 0 ≤ Minf := ENNReal.toReal_nonneg
  have hNH_nn : 0 ≤ NH := ENNReal.toReal_nonneg
  have hΦ_pt (x : EuclideanSpace ℝ (Fin 2)) : ‖Φ x‖ ≤ Minf :=
    norm_le_toReal_eLpNorm_top hΦ.continuous hΦ_top x
  set vBall : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) with hvBall_def
  have hvBall_pos : 0 < vBall := Metric.measureReal_ball_pos volume 0 one_pos
  set C_cut : ℝ := 4 * B1 * √(√(4 * vBall))
  have hC_cut_nn : 0 ≤ C_cut := by positivity
  let f : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun k x ↦ planarBump (((k : ℝ) + 1)⁻¹ • x) * ‖Ψ x‖
  let M : ℕ → ℝ≥0∞ := fun k ↦
    ENNReal.ofReal (√(6 * Minf * NH + (C_cut * Minf) ^ 2 * ((k : ℝ) + 1)⁻¹))
  have hf_cont (k : ℕ) : Continuous (f k) :=
    ((planarBump.contDiff (n := 1)).continuous.comp (continuous_const_smul _)).mul
      hΨ_cd.continuous.norm
  have hk_bound (k : ℕ) : eLpNorm (f k) ((4 : ℝ≥0) : ℝ≥0∞) volume ≤ M k := by
    set R : ℝ := (k : ℝ) + 1
    have hR : 0 < R := by dsimp [R]; positivity
    obtain ⟨hχ_cd, hχ_cs, hχ_nn, hχ_le1, hχ_supp, hχ_ld⟩ := scaled_planarBump_props hR hB1
    set χ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ planarBump (R⁻¹ • x)
    let f1 : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (χ ^ 4) x * ‖Ψ x‖ ^ 2
    let f2 : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (starRingEnd ℂ (Φ x) * Ψ x).re
    have hΨsq_cd : ContDiff ℝ 1 (fun x ↦ ‖Ψ x‖ ^ 2) := by
      have heq : (fun x ↦ ‖Ψ x‖ ^ 2) = fun x ↦ Complex.reCLM (starRingEnd ℂ (Ψ x) * Ψ x) := by
        ext x; rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; rfl
      rw [heq]
      exact Complex.reCLM.contDiff.comp ((Complex.conjCLE.contDiff.comp hΨ_cd).mul hΨ_cd)
    have hf1_cd : ContDiff ℝ 1 f1 := ((hχ_cd.of_le (by norm_num)).pow 4).mul hΨsq_cd
    have hf2_cd : ContDiff ℝ 1 f2 :=
      Complex.reCLM.contDiff.comp
        ((Complex.conjCLE.contDiff.comp (hΦ.of_le (by norm_num))).mul hΨ_cd)
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ f1 x * f2 x
    have hg_cd : ContDiff ℝ 1 g := hf1_cd.mul hf2_cd
    have hg_cs : HasCompactSupport g :=
      ((hχ_cs.comp_left (zero_pow (by norm_num : 4 ≠ 0))).mul_right).mul_right
    have hint0 := integral_lineDeriv_eq_zero_of_hasCompactSupport hg_cd hg_cs a
    have hld_pt (x : EuclideanSpace ℝ (Fin 2)) :
        χ x ^ 4 * ‖Ψ x‖ ^ 4 ≤
          lineDeriv ℝ g x (coordBasisVec a) +
            ((3 * Minf) * ((χ x ^ 2 * ‖Ψ x‖ ^ 2) * ‖DΨ x‖) +
              (4 * B1 * R⁻¹ * Minf) * (χ x ^ 3 * ‖Ψ x‖ ^ 3)) := by
      have hχ1 := (hχ_cd.of_le (by norm_num)).differentiable one_ne_zero x
      have hΦ1 := (hΦ.of_le (by norm_num)).differentiable one_ne_zero x
      have hΨ1 := hΨ_cd.differentiable one_ne_zero x
      have hΨsq1 := hΨsq_cd.differentiable one_ne_zero x
      have hf1_1 := hf1_cd.differentiable one_ne_zero x
      have hf2_1 := hf2_cd.differentiable one_ne_zero x
      have hχ4_ld : lineDeriv ℝ (χ ^ 4) x (coordBasisVec a) =
          4 * χ x ^ 3 * lineDeriv ℝ χ x (coordBasisVec a) := by
        have hfd := (hχ1.hasFDerivAt.pow 4).hasLineDerivAt (coordBasisVec a)
        exact hfd.lineDeriv.trans (by
          simp [smul_apply, smul_eq_mul,
            ← (hχ1.hasFDerivAt.hasLineDerivAt (coordBasisVec a)).lineDeriv])
      have hΨsq_ld : lineDeriv ℝ (fun y ↦ ‖Ψ y‖ ^ 2) x (coordBasisVec a) =
          2 * (starRingEnd ℂ (Ψ x) * DΨ x).re :=
        covariant_norm_sq_deriv A a hΨ1
      have hf1_ld : lineDeriv ℝ f1 x (coordBasisVec a) =
          4 * χ x ^ 3 * lineDeriv ℝ χ x (coordBasisVec a) * ‖Ψ x‖ ^ 2 +
            χ x ^ 4 * (2 * (starRingEnd ℂ (Ψ x) * DΨ x).re) := by
        have hm := (((hχ1.pow 4).hasFDerivAt.mul hΨsq1.hasFDerivAt).hasLineDerivAt
          (coordBasisVec a)).lineDeriv
        exact hm.trans (by
          rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
            ← (((hχ1.pow 4).hasFDerivAt.hasLineDerivAt (coordBasisVec a)).lineDeriv),
            ← ((hΨsq1.hasFDerivAt.hasLineDerivAt (coordBasisVec a)).lineDeriv),
            hχ4_ld, hΨsq_ld, Pi.pow_apply]
          ring)
      have hf2_ld : lineDeriv ℝ f2 x (coordBasisVec a) =
          ‖Ψ x‖ ^ 2 + (starRingEnd ℂ (Φ x) * DΨ x).re := by
        have hprod_diff : DifferentiableAt ℝ (fun y ↦ starRingEnd ℂ (Φ y) * Ψ y) x :=
          (Complex.conjCLE.differentiableAt.comp x hΦ1).mul hΨ1
        have hclm := (Complex.reCLM.hasFDerivAt.comp x hprod_diff.hasFDerivAt).hasLineDerivAt
          (coordBasisVec a)
        have hm := covariant_mul_conj_deriv A a hΦ1 hΨ1
        have hψψ : (starRingEnd ℂ (Ψ x) * Ψ x).re = ‖Ψ x‖ ^ 2 := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
        exact hclm.lineDeriv.trans (by
          rw [ContinuousLinearMap.comp_apply,
            ← (hprod_diff.hasFDerivAt.hasLineDerivAt (coordBasisVec a)).lineDeriv,
            hm, Complex.reCLM_apply, Complex.add_re, hψψ])
      have hg_ld : lineDeriv ℝ g x (coordBasisVec a) =
          f1 x * (‖Ψ x‖ ^ 2 + (starRingEnd ℂ (Φ x) * DΨ x).re) +
            (4 * χ x ^ 3 * lineDeriv ℝ χ x (coordBasisVec a) * ‖Ψ x‖ ^ 2 +
              χ x ^ 4 * (2 * (starRingEnd ℂ (Ψ x) * DΨ x).re)) * f2 x := by
        have hm := ((hf1_1.hasFDerivAt.mul hf2_1.hasFDerivAt).hasLineDerivAt
          (coordBasisVec a)).lineDeriv
        exact hm.trans (by
          rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
            ← ((hf1_1.hasFDerivAt.hasLineDerivAt (coordBasisVec a)).lineDeriv),
            ← ((hf2_1.hasFDerivAt.hasLineDerivAt (coordBasisVec a)).lineDeriv),
            hf1_ld, hf2_ld]
          ring)
      have hb_ΦDΨ : |(starRingEnd ℂ (Φ x) * DΨ x).re| ≤ Minf * ‖DΨ x‖ :=
        ((Complex.abs_re_le_norm _).trans (by simp)).trans
          (mul_le_mul_of_nonneg_right (hΦ_pt x) (norm_nonneg _))
      have hb_ΨDΨ : |(starRingEnd ℂ (Ψ x) * DΨ x).re| ≤ ‖Ψ x‖ * ‖DΨ x‖ :=
        (Complex.abs_re_le_norm _).trans (by simp)
      have hb_f2 : |f2 x| ≤ Minf * ‖Ψ x‖ :=
        ((Complex.abs_re_le_norm _).trans (by simp)).trans
          (mul_le_mul_of_nonneg_right (hΦ_pt x) (norm_nonneg _))
      have hχ4_le_χ2 : χ x ^ 4 ≤ χ x ^ 2 :=
        pow_le_pow_of_le_one (hχ_nn x) (hχ_le1 x) (by norm_num : 2 ≤ 4)
      have ht1 : -(χ x ^ 4 * ‖Ψ x‖ ^ 2 * (starRingEnd ℂ (Φ x) * DΨ x).re) ≤
          Minf * ((χ x ^ 2 * ‖Ψ x‖ ^ 2) * ‖DΨ x‖) := by
        have hle1 : -(starRingEnd ℂ (Φ x) * DΨ x).re ≤ Minf * ‖DΨ x‖ :=
          (neg_le_abs ((starRingEnd ℂ (Φ x) * DΨ x).re)).trans hb_ΦDΨ
        have hle2 : χ x ^ 4 * ‖Ψ x‖ ^ 2 * (-(starRingEnd ℂ (Φ x) * DΨ x).re) ≤
            χ x ^ 4 * ‖Ψ x‖ ^ 2 * (Minf * ‖DΨ x‖) :=
          mul_le_mul_of_nonneg_left hle1 (mul_nonneg (pow_nonneg (hχ_nn x) 4) (sq_nonneg _))
        have hle3 : χ x ^ 4 * ‖Ψ x‖ ^ 2 * (Minf * ‖DΨ x‖) ≤
            Minf * ((χ x ^ 2 * ‖Ψ x‖ ^ 2) * ‖DΨ x‖) := by
          calc χ x ^ 4 * ‖Ψ x‖ ^ 2 * (Minf * ‖DΨ x‖)
              = (Minf * ‖Ψ x‖ ^ 2 * ‖DΨ x‖) * χ x ^ 4 := by ring
            _ ≤ (Minf * ‖Ψ x‖ ^ 2 * ‖DΨ x‖) * χ x ^ 2 :=
                mul_le_mul_of_nonneg_left hχ4_le_χ2 (by positivity)
            _ = Minf * ((χ x ^ 2 * ‖Ψ x‖ ^ 2) * ‖DΨ x‖) := by ring
        linarith
      have ht2 : -(χ x ^ 4 * (2 * (starRingEnd ℂ (Ψ x) * DΨ x).re) * f2 x) ≤
          (2 * Minf) * ((χ x ^ 2 * ‖Ψ x‖ ^ 2) * ‖DΨ x‖) := by
        have habs : |χ x ^ 4 * (2 * (starRingEnd ℂ (Ψ x) * DΨ x).re) * f2 x| ≤
            (2 * Minf) * ((χ x ^ 2 * ‖Ψ x‖ ^ 2) * ‖DΨ x‖) := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (hχ_nn x) 4),
            abs_of_nonneg zero_le_two]
          have hnonneg_l : 0 ≤ χ x ^ 4 * (2 * (‖Ψ x‖ * ‖DΨ x‖)) :=
            mul_nonneg (pow_nonneg (hχ_nn x) 4) (by positivity)
          calc χ x ^ 4 * (2 * |(starRingEnd ℂ (Ψ x) * DΨ x).re|) * |f2 x|
              ≤ χ x ^ 4 * (2 * (‖Ψ x‖ * ‖DΨ x‖)) * (Minf * ‖Ψ x‖) :=
                mul_le_mul
                  (mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left hb_ΨDΨ zero_le_two) (pow_nonneg (hχ_nn x) 4))
                  hb_f2 (abs_nonneg _) hnonneg_l
            _ = (2 * Minf * ‖Ψ x‖ ^ 2 * ‖DΨ x‖) * χ x ^ 4 := by ring
            _ ≤ (2 * Minf * ‖Ψ x‖ ^ 2 * ‖DΨ x‖) * χ x ^ 2 :=
                mul_le_mul_of_nonneg_left hχ4_le_χ2 (by positivity)
            _ = (2 * Minf) * ((χ x ^ 2 * ‖Ψ x‖ ^ 2) * ‖DΨ x‖) := by ring
        linarith [neg_abs_le (χ x ^ 4 * (2 * (starRingEnd ℂ (Ψ x) * DΨ x).re) * f2 x)]
      have ht3 : -(4 * χ x ^ 3 * lineDeriv ℝ χ x (coordBasisVec a) * ‖Ψ x‖ ^ 2 * f2 x) ≤
          (4 * B1 * R⁻¹ * Minf) * (χ x ^ 3 * ‖Ψ x‖ ^ 3) := by
        have habs : |4 * χ x ^ 3 * lineDeriv ℝ χ x (coordBasisVec a) * ‖Ψ x‖ ^ 2 * f2 x| ≤
            (4 * B1 * R⁻¹ * Minf) * (χ x ^ 3 * ‖Ψ x‖ ^ 3) := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
            abs_of_nonneg (pow_nonneg (hχ_nn x) 3), abs_of_nonneg (sq_nonneg ‖Ψ x‖)]
          have h4χ3 : 0 ≤ 4 * χ x ^ 3 := mul_nonneg (by norm_num) (pow_nonneg (hχ_nn x) 3)
          have hnonneg_l : 0 ≤ 4 * χ x ^ 3 * (B1 * R⁻¹) * ‖Ψ x‖ ^ 2 :=
            mul_nonneg (mul_nonneg h4χ3 (mul_nonneg hB1_nn (inv_nonneg.mpr hR.le))) (sq_nonneg _)
          calc 4 * χ x ^ 3 * |lineDeriv ℝ χ x (coordBasisVec a)| * ‖Ψ x‖ ^ 2 * |f2 x|
              ≤ 4 * χ x ^ 3 * (B1 * R⁻¹) * ‖Ψ x‖ ^ 2 * (Minf * ‖Ψ x‖) :=
                mul_le_mul
                  (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left (hχ_ld a x) h4χ3) (sq_nonneg _))
                  hb_f2 (abs_nonneg _) hnonneg_l
            _ = (4 * B1 * R⁻¹ * Minf) * (χ x ^ 3 * ‖Ψ x‖ ^ 3) := by ring
        linarith [neg_abs_le (4 * χ x ^ 3 * lineDeriv ℝ χ x (coordBasisVec a) * ‖Ψ x‖ ^ 2 * f2 x)]
      simp only [f1, Pi.pow_apply] at hg_ld
      linarith [hg_ld, ht1, ht2, ht3]
    have hK_ball : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin 2)) (2 * R)) :=
      isCompact_closedBall _ _
    have hχ_out (x : EuclideanSpace ℝ (Fin 2))
        (hx : x ∉ closedBall (0 : EuclideanSpace ℝ (Fin 2)) (2 * R)) : χ x = 0 :=
      hχ_supp x (fun hmem ↦ hx (ball_subset_closedBall hmem))
    have hint_lhs : Integrable (fun x ↦ χ x ^ 4 * ‖Ψ x‖ ^ 4) volume :=
      integrable_of_vanish_outside_compact hK_ball
        ((hχ_cd.continuous.pow 4).mul (hΨ_cd.continuous.norm.pow 4))
        (fun x hx ↦ by simp [hχ_out x hx])
    have hint_dg : Integrable (fun x ↦ lineDeriv ℝ g x (coordBasisVec a)) volume := by
      have hcont : Continuous (fun x ↦ lineDeriv ℝ g x (coordBasisVec a)) := by
        have hfn : (fun x ↦ lineDeriv ℝ g x (coordBasisVec a)) =
            fun x ↦ fderiv ℝ g x (coordBasisVec a) :=
          funext fun x ↦
            ((hg_cd.differentiable one_ne_zero x).hasFDerivAt.hasLineDerivAt
              (coordBasisVec a)).lineDeriv
        rw [hfn]
        exact (hg_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const
      refine hcont.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hg_cs.isCompact fun x hx ↦ ?_)
      by_contra hnot
      have hzero_ev : g =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem ((isClosed_tsupport g).isOpen_compl.mem_nhds hnot) fun y hy ↦
          image_eq_zero_of_notMem_tsupport hy
      have hfd0 : HasFDerivAt g 0 x :=
        (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x).congr_of_eventuallyEq hzero_ev
      exact Function.mem_support.mp hx
        (by simp [(hfd0.hasLineDerivAt (coordBasisVec a)).lineDeriv])
    have hint_e1 : Integrable (fun x ↦ (3 * Minf) * ((χ x ^ 2 * ‖Ψ x‖ ^ 2) * ‖DΨ x‖)) volume :=
      integrable_of_vanish_outside_compact hK_ball
        (continuous_const.mul (((hχ_cd.continuous.pow 2).mul (hΨ_cd.continuous.norm.pow 2)).mul
          hDΨ_cont.norm))
        (fun x hx ↦ by simp [hχ_out x hx])
    have hint_e2 : Integrable (fun x ↦ (4 * B1 * R⁻¹ * Minf) * (χ x ^ 3 * ‖Ψ x‖ ^ 3)) volume :=
      integrable_of_vanish_outside_compact hK_ball
        (continuous_const.mul ((hχ_cd.continuous.pow 3).mul (hΨ_cd.continuous.norm.pow 3)))
        (fun x hx ↦ by simp [hχ_out x hx])
    have hint_le : ∫ x, χ x ^ 4 * ‖Ψ x‖ ^ 4 ≤
        (3 * Minf) * (∫ x, (χ x ^ 2 * ‖Ψ x‖ ^ 2) * ‖DΨ x‖) +
          (4 * B1 * R⁻¹ * Minf) * (∫ x, χ x ^ 3 * ‖Ψ x‖ ^ 3) := by
      let e1 : EuclideanSpace ℝ (Fin 2) → ℝ :=
        fun x ↦ (3 * Minf) * ((χ x ^ 2 * ‖Ψ x‖ ^ 2) * ‖DΨ x‖)
      let e2 : EuclideanSpace ℝ (Fin 2) → ℝ :=
        fun x ↦ (4 * B1 * R⁻¹ * Minf) * (χ x ^ 3 * ‖Ψ x‖ ^ 3)
      let dg : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ lineDeriv ℝ g x (coordBasisVec a)
      have hm1 : ∫ x, χ x ^ 4 * ‖Ψ x‖ ^ 4 ≤ ∫ x, (dg + (e1 + e2)) x :=
        integral_mono hint_lhs (hint_dg.add (hint_e1.add hint_e2)) hld_pt
      have hadd1 : ∫ x, (dg + (e1 + e2)) x = (∫ x, dg x) + ∫ x, (e1 + e2) x :=
        integral_add hint_dg (hint_e1.add hint_e2)
      have hadd2 : ∫ x, (e1 + e2) x = (∫ x, e1 x) + ∫ x, e2 x :=
        integral_add hint_e1 hint_e2
      have hcmul1 : ∫ x, e1 x = (3 * Minf) * (∫ x, (χ x ^ 2 * ‖Ψ x‖ ^ 2) * ‖DΨ x‖) :=
        integral_const_mul _ _
      have hcmul2 : ∫ x, e2 x = (4 * B1 * R⁻¹ * Minf) * (∫ x, χ x ^ 3 * ‖Ψ x‖ ^ 3) :=
        integral_const_mul _ _
      exact hm1.trans_eq (by rw [hadd1, hint0, zero_add, hadd2, hcmul1, hcmul2])
    set Ik : ℝ := ∫ x, χ x ^ 4 * ‖Ψ x‖ ^ 4
    have hIk_nn : 0 ≤ Ik := integral_nonneg fun x ↦ by positivity
    let q2 : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ χ x ^ 2 * ‖Ψ x‖ ^ 2
    have hq2_cont : Continuous q2 := (hχ_cd.continuous.pow 2).mul (hΨ_cd.continuous.norm.pow 2)
    have hq2_cs : HasCompactSupport q2 := (hχ_cs.comp_left (zero_pow two_ne_zero)).mul_right
    have hq2_l2 : MemLp q2 2 volume := hq2_cont.memLp_of_hasCompactSupport hq2_cs
    have hq2_norm_sq : (∫ x, q2 x ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = √Ik := by
      rw [← Real.sqrt_eq_rpow]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp [q2]; rw [Real.rpow_two]; ring
    have hcs1 : ∫ x, (χ x ^ 2 * ‖Ψ x‖ ^ 2) * ‖DΨ x‖ ≤ √Ik * NH := by
      have hh := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
        (Eventually.of_forall fun x ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (Eventually.of_forall fun x ↦ norm_nonneg (DΨ x))
        (by simpa using hq2_l2) (by simpa using hDaa2.norm)
      rw [hq2_norm_sq, rpow_half_integral_norm_sq_eq hDaa2] at hh
      exact hh
    let indB : EuclideanSpace ℝ (Fin 2) → ℝ :=
      (ball (0 : EuclideanSpace ℝ (Fin 2)) (2 * R)).indicator fun _ ↦ 1
    have hindB_l2 : MemLp indB 2 volume :=
      memLp_indicator_const 2
        (measurableSet_ball (x := (0 : EuclideanSpace ℝ (Fin 2))) (ε := 2 * R)).nullMeasurableSet
        (1 : ℝ)
        (Or.inr ((measure_ball_lt_top (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 2 * R)).ne))
    have hmeas_2R :
        volume.real (ball (0 : EuclideanSpace ℝ (Fin 2)) (2 * R)) = 4 * R ^ 2 * vBall := by
      have h2R : 0 < 2 * R := by positivity
      have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
      have hm : volume (ball (0 : EuclideanSpace ℝ (Fin 2)) (2 * R)) =
          ENNReal.ofReal ((2 * R) ^ 2 * vBall) := by
        rw [Measure.addHaar_ball_of_pos volume (0 : EuclideanSpace ℝ (Fin 2)) h2R, hfin,
          ← ofReal_measureReal
            ((measure_ball_lt_top (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 1)).ne),
          ← hvBall_def, ← ENNReal.ofReal_mul (sq_nonneg (2 * R))]
      rw [measureReal_def, hm, ENNReal.toReal_ofReal (by positivity)]
      ring
    have hindB_sq_int : (∫ x, indB x ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = 2 * R * √vBall := by
      rw [← Real.sqrt_eq_rpow]
      have hint_ind : ∫ x, indB x ^ (2 : ℝ) = 4 * R ^ 2 * vBall := by
        have hfn : (fun x ↦ indB x ^ (2 : ℝ)) =
            (ball (0 : EuclideanSpace ℝ (Fin 2)) (2 * R)).indicator fun _ ↦ (1 : ℝ) := by
          ext x
          by_cases hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) (2 * R) <;> simp [indB, hx]
        rw [hfn, integral_indicator_const _ measurableSet_ball, smul_eq_mul, mul_one, hmeas_2R]
      rw [hint_ind, show 4 * R ^ 2 * vBall = (2 * R) ^ 2 * vBall by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hcs_q2 : ∫ x, q2 x ≤ (2 * R * √vBall) * √Ik := by
      have hfn : q2 = fun x ↦ indB x * q2 x := by
        ext x
        by_cases hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) (2 * R)
        · simp [indB, hx]
        · simp [indB, hx, q2, hχ_supp x hx]
      rw [hfn]
      have hh := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
        (Eventually.of_forall fun x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)
        (Eventually.of_forall fun x ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (by simpa using hindB_l2) (by simpa using hq2_l2)
      rwa [hindB_sq_int, hq2_norm_sq] at hh
    let q1 : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ χ x * ‖Ψ x‖
    have hq1_l2 : MemLp q1 2 volume :=
      (hχ_cd.continuous.mul hΨ_cd.continuous.norm).memLp_of_hasCompactSupport (hχ_cs.mul_right)
    have hq1_sq_int : (∫ x, q1 x ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
        √(2 * R * √vBall) * √(√Ik) := by
      rw [← Real.sqrt_eq_rpow]
      have heq_q1 : (fun x ↦ q1 x ^ (2 : ℝ)) = q2 := by
        ext x; dsimp [q1, q2]; rw [Real.rpow_two]; ring
      rw [heq_q1, ← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt hcs_q2
    have hcs2 : ∫ x, χ x ^ 3 * ‖Ψ x‖ ^ 3 ≤ √(2 * R * √vBall) * (√(√Ik)) ^ 3 := by
      have hfn : (fun x ↦ χ x ^ 3 * ‖Ψ x‖ ^ 3) = fun x ↦ q2 x * q1 x := by
        ext x; dsimp [q1, q2]; ring
      rw [hfn]
      have hh := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
        (Eventually.of_forall fun x ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (Eventually.of_forall fun x ↦ mul_nonneg (hχ_nn x) (norm_nonneg (Ψ x)))
        (by simpa using hq2_l2) (by simpa using hq1_l2)
      rw [hq2_norm_sq] at hh
      refine hh.trans ?_
      have h1 := mul_le_mul_of_nonneg_left hq1_sq_int (Real.sqrt_nonneg Ik)
      have hrt4 : √Ik * (√(2 * R * √vBall) * √(√Ik)) = √(2 * R * √vBall) * (√(√Ik)) ^ 3 := by
        set s : ℝ := √(√Ik)
        have hs2 : s ^ 2 = √Ik := Real.sq_sqrt (Real.sqrt_nonneg Ik)
        calc √Ik * (√(2 * R * √vBall) * s) = s ^ 2 * (√(2 * R * √vBall) * s) := by rw [← hs2]
          _ = √(2 * R * √vBall) * s ^ 3 := by ring
      exact h1.trans_eq hrt4
    have hR_simp : (4 * B1 * R⁻¹ * Minf) * √(2 * R * √vBall) = C_cut * Minf * √(R⁻¹) := by
      have h2R : 2 * R * √vBall = √(4 * vBall) * R := by
        have h4 : √(4 * vBall) = 2 * √vBall := by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
            show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
        rw [h4]; ring
      have hR_rt : R⁻¹ * √R = √(R⁻¹) := by
        rw [Real.sqrt_inv]
        field_simp [(Real.sqrt_pos.mpr hR).ne']
        exact Real.sq_sqrt hR.le
      rw [h2R, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ √(4 * vBall))]
      calc (4 * B1 * R⁻¹ * Minf) * (√(√(4 * vBall)) * √R)
          = (4 * B1 * √(√(4 * vBall))) * Minf * (R⁻¹ * √R) := by ring
        _ = C_cut * Minf * √(R⁻¹) := by rw [hR_rt]
    set t : ℝ := √(√Ik)
    have ht_nn : 0 ≤ t := Real.sqrt_nonneg _
    have ht2 : t ^ 2 = √Ik := Real.sq_sqrt (Real.sqrt_nonneg Ik)
    have ht4 : t ^ 4 = Ik := by
      calc t ^ 4 = (t ^ 2) ^ 2 := by ring
        _ = (√Ik) ^ 2 := by rw [ht2]
        _ = Ik := Real.sq_sqrt hIk_nn
    have hpoly : t ^ 4 ≤ (3 * Minf * NH) * t ^ 2 + (C_cut * Minf * √(R⁻¹)) * t ^ 3 := by
      rw [ht4, ht2]
      have h4B1RM : 0 ≤ 4 * B1 * R⁻¹ * Minf :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hB1_nn) (inv_nonneg.mpr hR.le)) hMinf_nn
      have hstep := hint_le.trans (add_le_add
        (mul_le_mul_of_nonneg_left hcs1 (by positivity))
        (mul_le_mul_of_nonneg_left hcs2 h4B1RM))
      calc Ik ≤ 3 * Minf * (√Ik * NH) + 4 * B1 * R⁻¹ * Minf * (√(2 * R * √vBall) * t ^ 3) := hstep
        _ = (3 * Minf * NH) * √Ik + ((4 * B1 * R⁻¹ * Minf) * √(2 * R * √vBall)) * t ^ 3 := by ring
        _ = (3 * Minf * NH) * √Ik + (C_cut * Minf * √(R⁻¹)) * t ^ 3 := by rw [hR_simp]
    have ht2_bound : t ^ 2 ≤ 6 * Minf * NH + (C_cut * Minf) ^ 2 * R⁻¹ := by
      by_cases ht0 : t = 0
      · rw [ht0, zero_pow two_ne_zero]
        exact add_nonneg (by positivity)
          (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr hR.le))
      · have ht_pos : 0 < t := lt_of_le_of_ne ht_nn (Ne.symm ht0)
        have hdiv : t ^ 2 ≤ 3 * Minf * NH + (C_cut * Minf * √(R⁻¹)) * t := by
          have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos ht_pos
          nlinarith [hpoly]
        have hyoung : 0 ≤ (t - C_cut * Minf * √(R⁻¹)) ^ 2 := sq_nonneg _
        have hsq_R : (√(R⁻¹)) ^ 2 = R⁻¹ := Real.sq_sqrt (inv_nonneg.mpr hR.le)
        nlinarith [hyoung, hsq_R]
    have hfk_l4 : MemLp (f k) 4 volume :=
      (hf_cont k).memLp_of_hasCompactSupport (hχ_cs.mul_right)
    have hfk_pow4 : eLpNorm (f k) ((4 : ℝ≥0) : ℝ≥0∞) volume = ENNReal.ofReal t := by
      have hfn_nn : 0 ≤ᵐ[volume] fun x ↦ |f k x| ^ (4 : ℝ) :=
        Eventually.of_forall fun x ↦ by positivity
      have hfn_meas : AEStronglyMeasurable (fun x ↦ |f k x| ^ (4 : ℝ)) volume :=
        (Continuous.rpow_const (hf_cont k).abs fun _ ↦ Or.inr (by norm_num)).aestronglyMeasurable
      have heq_Ik : ∫ x, |f k x| ^ (4 : ℝ) = Ik := by
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only
        have h1 : |f k x| = χ x * ‖Ψ x‖ := abs_of_nonneg (mul_nonneg (hχ_nn x) (norm_nonneg _))
        rw [h1, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        ring
      have hlint : ∫⁻ x, ‖f k x‖ₑ ^ (4 : ℝ) = ENNReal.ofReal Ik := by
        have h1 := integral_eq_lintegral_of_nonneg_ae hfn_nn hfn_meas
        rw [heq_Ik] at h1
        have h2 : ∫⁻ x, ENNReal.ofReal (|f k x| ^ (4 : ℝ)) = ∫⁻ x, ‖f k x‖ₑ ^ (4 : ℝ) := by
          refine lintegral_congr fun x ↦ ?_
          rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
        have hfin := (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top
          (by norm_num) (by norm_num) hfk_l4).ne
        rw [ENNReal.toReal_ofNat] at hfin
        have h1' : Ik = (∫⁻ x, ‖f k x‖ₑ ^ (4 : ℝ)).toReal := by
          rw [← h2]
          exact h1
        rw [h1', ENNReal.ofReal_toReal hfin]
      have hrpow_ik : ENNReal.ofReal Ik ^ (1 / 4 : ℝ) = ENNReal.ofReal (Ik ^ (1 / 4 : ℝ)) :=
        ENNReal.ofReal_rpow_of_nonneg hIk_nn (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [ENNReal.coe_ofNat,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
          ((hf_cont k).aestronglyMeasurable (μ := volume)),
        ENNReal.toReal_ofNat, hlint, hrpow_ik,
        ← ht4, show (t ^ 4) ^ (1 / 4 : ℝ) = t by
          rw [← Real.rpow_natCast t 4, ← Real.rpow_mul ht_nn]; norm_num]
    rw [hfk_pow4]
    exact ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le ht2_bound)
  have hM_lim : Tendsto M atTop (𝓝 (ENNReal.ofReal (√(6 * Minf * NH)))) := by
    have h0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hin : Tendsto
        (fun k : ℕ ↦ 6 * Minf * NH + (C_cut * Minf) ^ 2 * ((k : ℝ) + 1)⁻¹) atTop
        (𝓝 (6 * Minf * NH + (C_cut * Minf) ^ 2 * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul h0)
    have hcomp : Tendsto
        (fun k : ℕ ↦ √(6 * Minf * NH + (C_cut * Minf) ^ 2 * ((k : ℝ) + 1)⁻¹)) atTop
        (𝓝 (√(6 * Minf * NH + (C_cut * Minf) ^ 2 * 0))) :=
      (Real.continuous_sqrt.tendsto _).comp hin
    have hrt : Tendsto
        (fun k : ℕ ↦ √(6 * Minf * NH + (C_cut * Minf) ^ 2 * ((k : ℝ) + 1)⁻¹)) atTop
        (𝓝 (√(6 * Minf * NH))) := by simpa using hcomp
    exact ENNReal.tendsto_ofReal hrt
  have hf_lim (x : EuclideanSpace ℝ (Fin 2)) :
      Tendsto (fun k : ℕ ↦ |f k x|) atTop (𝓝 ‖Ψ x‖) := by
    have ht : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ • x) atTop
        (𝓝 (0 : EuclideanSpace ℝ (Fin 2))) := by
      simpa only [one_div, zero_smul] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const x
    have hb1 : ∀ᶠ k : ℕ in atTop, planarBump (((k : ℝ) + 1)⁻¹ • x) = 1 :=
      ht.eventually planarBump.eventuallyEq_one
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hb1] with k hk
    simp [f, hk]
  have hres := eLpNorm_le_of_tendsto_norm (p := 4) (by norm_num) hf_cont hΨ_cd.continuous
    hk_bound hM_lim hf_lim
  rw [ENNReal.coe_ofNat] at hres
  refine hres.trans_eq ?_
  rw [mul_assoc 6 Minf NH, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6), Real.sqrt_mul hMinf_nn,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    Real.sqrt_eq_rpow Minf, Real.sqrt_eq_rpow NH,
    ← ENNReal.ofReal_rpow_of_nonneg hMinf_nn (by norm_num),
    ← ENNReal.ofReal_rpow_of_nonneg hNH_nn (by norm_num),
    ENNReal.ofReal_toReal hΦ_top.eLpNorm_ne_top,
    ENNReal.ofReal_toReal hDaa2.eLpNorm_ne_top, ← mul_assoc]

/-- **Planar magnetic $L^4$ Ladyzhenskaya inequality for the full covariant gradient**:
for $A \in C^1(\mathbb{R}^2; \mathbb{R}^2)$ and $\Phi \in C^2(\mathbb{R}^2; \mathbb{C})$ with
$\Phi \in L^\infty(\mathbb{R}^2)$ and $\mathrm{covariantHessNorm}\ A\ \Phi \in L^2(\mathbb{R}^2)$,
$\lVert \mathrm{covariantGradNorm}\ A\ \Phi \rVert_{L^4(\mathbb{R}^2)} \le 2\sqrt{6}\,
  \lVert \Phi \rVert_{L^\infty(\mathbb{R}^2)}^{1/2}\,
  \lVert \mathrm{covariantHessNorm}\ A\ \Phi \rVert_{L^2(\mathbb{R}^2)}^{1/2}$. -/
theorem eLpNorm_four_covariantGradNorm_le
    {A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {Φ : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hA : ContDiff ℝ 1 A) (hΦ : ContDiff ℝ 2 Φ)
    (hΦ_top : MemLp Φ ⊤ volume)
    (hHess2 : MemLp (covariantHessNorm A Φ) 2 volume) :
    eLpNorm (covariantGradNorm A Φ) 4 volume ≤
      ENNReal.ofReal (2 * √6) *
        eLpNorm Φ ⊤ volume ^ (1 / 2 : ℝ) *
        eLpNorm (covariantHessNorm A Φ) 2 volume ^ (1 / 2 : ℝ) := by
  have hDaa_cont (a : Fin 2) :
      Continuous (covariantCoordDeriv A a (covariantCoordDeriv A a Φ)) :=
    continuous_covariantCoordDeriv_of_contDiff hA.continuous
      (contDiff_covariantCoordDeriv hA (hΦ.of_le (by norm_num)) a) a
  have hDaa_le (a : Fin 2) :
      eLpNorm (covariantCoordDeriv A a (covariantCoordDeriv A a Φ)) 2 volume ≤
        eLpNorm (covariantHessNorm A Φ) 2 volume :=
    eLpNorm_mono_real ((hDaa_cont a).aestronglyMeasurable (μ := volume))
      (norm_covariantCoordDeriv_two_le_covariantHessNorm A Φ a a)
  have hDaa_mem (a : Fin 2) :
      MemLp (covariantCoordDeriv A a (covariantCoordDeriv A a Φ)) 2 volume :=
    (hDaa_le a).trans_lt hHess2.eLpNorm_lt_top
  have hc (a : Fin 2) :
      eLpNorm (covariantCoordDeriv A a Φ) 4 volume ≤
        ENNReal.ofReal (√6) *
          eLpNorm Φ ⊤ volume ^ (1 / 2 : ℝ) *
          eLpNorm (covariantHessNorm A Φ) 2 volume ^ (1 / 2 : ℝ) :=
    (eLpNorm_four_covariantCoordDeriv_le hA hΦ hΦ_top a (hDaa_mem a)).trans
      (by gcongr; exact hDaa_le a)
  have hpt_le : eLpNorm (covariantGradNorm A Φ) 4 volume ≤
      eLpNorm ((fun x ↦ ‖covariantCoordDeriv A 0 Φ x‖) +
        fun x ↦ ‖covariantCoordDeriv A 1 Φ x‖) 4 volume :=
    eLpNorm_mono_real
      ((continuous_covariantGradNorm hA.continuous (hΦ.of_le (by norm_num))).aestronglyMeasurable
        (μ := volume))
      fun x ↦ by
        rw [Real.norm_of_nonneg (covariantGradNorm_nonneg A Φ x), Pi.add_apply]
        exact covariantGradNorm_planar_le_add A Φ x
  have htri : eLpNorm ((fun x ↦ ‖covariantCoordDeriv A 0 Φ x‖) +
      fun x ↦ ‖covariantCoordDeriv A 1 Φ x‖) 4 volume ≤
      eLpNorm (covariantCoordDeriv A 0 Φ) 4 volume +
        eLpNorm (covariantCoordDeriv A 1 Φ) 4 volume := by
    have hDa_meas (a : Fin 2) : AEStronglyMeasurable (covariantCoordDeriv A a Φ) volume :=
      (continuous_covariantCoordDeriv_of_contDiff hA.continuous
        (hΦ.of_le (by norm_num)) a).aestronglyMeasurable
    have ht := eLpNorm_add_le
      (f := fun x ↦ ‖covariantCoordDeriv A 0 Φ x‖)
      (g := fun x ↦ ‖covariantCoordDeriv A 1 Φ x‖)
      (μ := volume) (by norm_num : (1 : ℝ≥0∞) ≤ 4)
    rw [eLpNorm_norm, eLpNorm_norm] at ht <;>
      first | exact ht | exact hDa_meas 0 | exact hDa_meas 1
  calc eLpNorm (covariantGradNorm A Φ) 4 volume
      ≤ eLpNorm (covariantCoordDeriv A 0 Φ) 4 volume +
          eLpNorm (covariantCoordDeriv A 1 Φ) 4 volume := hpt_le.trans htri
    _ ≤ ENNReal.ofReal (√6) * eLpNorm Φ ⊤ volume ^ (1 / 2 : ℝ) *
            eLpNorm (covariantHessNorm A Φ) 2 volume ^ (1 / 2 : ℝ) +
          ENNReal.ofReal (√6) * eLpNorm Φ ⊤ volume ^ (1 / 2 : ℝ) *
            eLpNorm (covariantHessNorm A Φ) 2 volume ^ (1 / 2 : ℝ) :=
        add_le_add (hc 0) (hc 1)
    _ = ENNReal.ofReal (2 * √6) * eLpNorm Φ ⊤ volume ^ (1 / 2 : ℝ) *
          eLpNorm (covariantHessNorm A Φ) 2 volume ^ (1 / 2 : ℝ) := by
        rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
        ring

/-- **Non-vacuity witness on $\mathbb{R}^2$**: a non-vanishing unit-at-infinity perturbation
$\Phi(x) = 1 + \chi(x)$ in a zero potential satisfies all hypotheses of
`eLpNorm_four_covariantGradNorm_le` (despite $\Phi \notin L^2(\mathbb{R}^2)$) with
$\Phi(0) = 2$. -/
theorem exists_planar_magnetic_gn4_witness :
    ∃ (A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (Φ : EuclideanSpace ℝ (Fin 2) → ℂ),
      ContDiff ℝ 1 A ∧ ContDiff ℝ 2 Φ ∧ MemLp Φ ⊤ volume ∧
      MemLp (covariantHessNorm A Φ) 2 volume ∧ Φ 0 = 2 := by
  let A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := 0
  let Φ : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ 1 + (planarBump x : ℂ)
  have hA : ContDiff ℝ 1 A := contDiff_const
  have hΦ : ContDiff ℝ 2 Φ :=
    contDiff_const.add (Complex.ofRealCLM.contDiff.comp (planarBump.contDiff (n := 2)))
  have hΦ_top : MemLp Φ ⊤ volume := by
    refine memLp_top_of_bound hΦ.continuous.aestronglyMeasurable 2
      (Eventually.of_forall fun x ↦ ?_)
    have hb0 : 0 ≤ planarBump x := planarBump.nonneg
    have hb1 : planarBump x ≤ 1 := planarBump.le_one
    calc ‖Φ x‖ = ‖(1 : ℂ) + (planarBump x : ℂ)‖ := rfl
      _ ≤ ‖(1 : ℂ)‖ + ‖(planarBump x : ℂ)‖ := norm_add_le _ _
      _ = 1 + planarBump x := by simp [abs_of_nonneg hb0]
      _ ≤ 2 := by linarith
  have hHess_cs : HasCompactSupport (covariantHessNorm A Φ) := by
    refine HasCompactSupport.of_support_subset_isCompact planarBump.hasCompactSupport.isCompact ?_
    intro x hx
    rw [Function.mem_support] at hx
    by_contra hnot
    have hHess0 : covariantHessNorm A Φ x = 0 := by
      rw [covariantHessNorm_def]
      have hzero_ab (a b : Fin 2) :
          covariantCoordDeriv A a (covariantCoordDeriv A b Φ) x = 0 := by
        have hopen := (isClosed_tsupport
          (planarBump : EuclideanSpace ℝ (Fin 2) → ℝ)).isOpen_compl
        have hDb_ev : covariantCoordDeriv A b Φ =ᶠ[𝓝 x] fun _ ↦ (0 : ℂ) := by
          filter_upwards [hopen.mem_nhds hnot] with y hy
          have hy_ev : Φ =ᶠ[𝓝 y] fun _ ↦ (1 : ℂ) := by
            filter_upwards [hopen.mem_nhds hy] with z hz
            simp [Φ, image_eq_zero_of_notMem_tsupport hz]
          have hfd0 : HasFDerivAt Φ 0 y :=
            (hasFDerivAt_const (𝕜 := ℝ) (1 : ℂ) y).congr_of_eventuallyEq hy_ev
          simp [A, covariantCoordDeriv_def, (hfd0.hasLineDerivAt (coordBasisVec b)).lineDeriv]
        have hfd2 : HasFDerivAt (covariantCoordDeriv A b Φ) 0 x :=
          (hasFDerivAt_const (𝕜 := ℝ) (0 : ℂ) x).congr_of_eventuallyEq hDb_ev
        simp [A, covariantCoordDeriv_def, (hfd2.hasLineDerivAt (coordBasisVec a)).lineDeriv]
      simp [hzero_ab]
    exact hx hHess0
  have hHess2 : MemLp (covariantHessNorm A Φ) 2 volume :=
    (continuous_covariantHessNorm hA hΦ).memLp_of_hasCompactSupport hHess_cs
  have hΦ0 : Φ 0 = 2 := by
    have h1 : planarBump (0 : EuclideanSpace ℝ (Fin 2)) = 1 :=
      planarBump.one_of_mem_closedBall (mem_closedBall_self zero_le_one)
    simp [Φ, h1]
    norm_num
  exact ⟨A, Φ, hA, hΦ, hΦ_top, hHess2, hΦ0⟩

end PlanarMagneticInequalities

end MagneticSchrodinger

end
