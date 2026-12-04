module

public import PaperLib.Analysis.CompletelyMonotone.Schoenberg
public import PaperLib.Analysis.Fourier.MaternKernel
public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.CompletelyMonotone.Bernstein.Power
import TauCeti.Probability.Distributions.Beta.Uniform
import TauCeti.Probability.Distributions.Uniform.Basic
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Isotropic Correlation Classes and Unbounded-Support Parametric Families

This module develops the isotropic correlation classes $\Phi_d$ and $\Phi_\infty$ on Euclidean
spaces, Kolmogorov realization of centered Gaussian random fields from positive-semidefinite
covariance kernels, the three-dimensional turning-bands projection, and four foundational
parametric isotropic correlation families:

1. **Isotropic correlation classes $\Phi_d$ and $\Phi_\infty$**:
   `ProbabilityTheory.IsIsotropicCorrelation`, `ProbabilityTheory.IsUniversalIsotropicCorrelation`,
   dimension monotonicity (`IsIsotropicCorrelation.mono_dim`), isometric pullback with variance
   scaling (`IsIsotropicCorrelation.posSemidef_comp_isometry`), radial rescaling, convex-combination
   and Hadamard-product closure, Schoenberg's completely-monotone radial bridge, three-dimensional
   turning-bands projection (`IsIsotropicCorrelation.turningBandsThree`), and nugget
   regularization (`Matrix.PosSemidef.add_nugget`, `Matrix.PosSemidef.nugget_convexComb`).
2. **Kolmogorov centered Gaussian random field realization**:
   `Matrix.PosSemidef.exists_centered_gaussian_field` and
   `ProbabilityTheory.IsIsotropicCorrelation.exists_centered_gaussian_field`.
3. **Parametric isotropic correlation families**:
   - Powered exponential (`ProbabilityTheory.poweredExpCorrelation`, valid in $\Phi_\infty$ for
     $0 < \alpha \le 2$, $a > 0$).
   - Matérn (`ProbabilityTheory.maternCorrelationRadial`, valid in $\Phi_\infty$ for $\nu > 0$,
     $a > 0$).
   - Generalized Cauchy (`ProbabilityTheory.generalizedCauchyCorrelation`, valid in $\Phi_\infty$
     for $0 < \alpha \le 2$, $\beta > 0$, $a > 0$).
   - Cardinal sine (`ProbabilityTheory.cardinalSineCorrelation`, valid in $\Phi_d$ for $d \le 3$,
     $a > 0$, via the unit-sphere Fourier representation in $\mathbb{R}^3$).

## Main declarations

* `ProbabilityTheory.IsIsotropicCorrelation`,
  `ProbabilityTheory.IsUniversalIsotropicCorrelation`: isotropic correlation classes $\Phi_d$ and
  $\Phi_\infty$.
* `ProbabilityTheory.IsIsotropicCorrelation.mono_dim`,
  `ProbabilityTheory.IsIsotropicCorrelation.posSemidef_comp_isometry`,
  `ProbabilityTheory.IsIsotropicCorrelation.turningBandsThree`,
  `Matrix.PosSemidef.nugget_convexComb`: dimension monotonicity, isometric covariance pullbacks,
  turning-bands projection, and nugget regularization.
* `Matrix.PosSemidef.exists_centered_gaussian_field`: Kolmogorov realization of a centered
  Gaussian random field on an arbitrary index type.
* `ProbabilityTheory.poweredExpCorrelation`,
  `ProbabilityTheory.isUniversalIsotropicCorrelation_poweredExpCorrelation`: powered exponential
  family in $\Phi_\infty$.
* `ProbabilityTheory.maternCorrelationRadial`,
  `ProbabilityTheory.isUniversalIsotropicCorrelation_maternCorrelationRadial`: Matérn family in
  $\Phi_\infty$.
* `ProbabilityTheory.generalizedCauchyCorrelation`,
  `ProbabilityTheory.isUniversalIsotropicCorrelation_generalizedCauchyCorrelation`: generalized
  Cauchy family in $\Phi_\infty$.
* `ProbabilityTheory.cardinalSineCorrelation`,
  `ProbabilityTheory.isIsotropicCorrelation_cardinalSineCorrelation`: cardinal sine family in
  $\Phi_d$ ($d \le 3$).
-/

public section

open Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal NNReal RealInnerProductSpace Topology

universe u

section Helpers

private lemma posSemidef_congr_entry {X : Type*} {K L : X → X → ℝ}
    (hK : Matrix.PosSemidef K) (h : ∀ x y, K x y = L x y) :
    Matrix.PosSemidef L := by
  have heq : K = L := funext fun x ↦ funext fun y ↦ h x y
  exact heq ▸ hK

private lemma posSemidef_of_isPositiveDefiniteSub {E : Type*} [AddCommGroup E]
    {g : E → ℝ} (hg : TauCeti.IsPositiveDefiniteSub (fun h : E ↦ (g h : ℂ)))
    (hsymm : ∀ x y : E, g (y - x) = g (x - y)) :
    Matrix.PosSemidef (fun x y : E ↦ g (x - y)) := by
  refine ⟨by ext x y; exact hsymm x y, fun v ↦ ?_⟩
  have hforall := (TauCeti.isPositiveDefiniteSub_iff_forall_sum_nonneg.mp hg)
  let e : v.support ≃ Fin v.support.card := v.support.equivFin
  have hnonneg := hforall v.support.card
    (fun i : Fin v.support.card ↦ (v (e.symm i).1 : ℂ))
    (fun i : Fin v.support.card ↦ (e.symm i).1)
  have hsum_eq :
      (∑ i : Fin v.support.card, ∑ j : Fin v.support.card,
        (v (e.symm i).1 : ℂ) * conj (v (e.symm j).1 : ℂ) *
          (g ((e.symm i).1 - (e.symm j).1) : ℂ)).re =
      v.sum fun a va ↦ v.sum fun b wb ↦ star va * g (a - b) * wb := by
    simp only [Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
      Complex.ofReal_re, Finsupp.sum, star_trivial]
    have hinner (i : Fin v.support.card) :
        (∑ j : Fin v.support.card,
          v (e.symm i).1 * v (e.symm j).1 * g ((e.symm i).1 - (e.symm j).1)) =
        ∑ w : v.support, v (e.symm i).1 * v w.1 * g ((e.symm i).1 - w.1) :=
      Equiv.sum_comp e.symm (fun w : v.support ↦ v (e.symm i).1 * v w.1 * g ((e.symm i).1 - w.1))
    simp_rw [hinner]
    calc (∑ i : Fin v.support.card,
            ∑ w : v.support, v (e.symm i).1 * v w.1 * g ((e.symm i).1 - w.1))
        = ∑ u : v.support, ∑ w : v.support, v u.1 * v w.1 * g (u.1 - w.1) :=
          Equiv.sum_comp e.symm (fun u : v.support ↦
            ∑ w : v.support, v u.1 * v w.1 * g (u.1 - w.1))
      _ = ∑ a ∈ v.support, ∑ w : v.support, v a * v w.1 * g (a - w.1) :=
          Finset.sum_attach v.support fun a ↦ ∑ w : v.support, v a * v w.1 * g (a - w.1)
      _ = ∑ a ∈ v.support, ∑ b ∈ v.support, v a * g (a - b) * v b := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.univ_eq_attach, Finset.sum_attach v.support (fun b ↦ v a * v b * g (a - b))]
          refine Finset.sum_congr rfl fun b _ ↦ by ring
  rw [← hsum_eq]
  exact (Complex.le_def.mp hnonneg).1

private lemma posSemidef_mul_self {X : Type*} (f : X → ℝ) :
    Matrix.PosSemidef (fun x y ↦ f x * f y) := by
  refine ⟨by ext x y; exact mul_comm (f y) (f x), fun v ↦ ?_⟩
  have hsq : (v.sum fun i vi ↦ v.sum fun j vj ↦ star vi * (f i * f j) * vj) =
      (v.sum fun i vi ↦ vi * f i) ^ 2 := by
    simp only [Finsupp.sum, star_trivial, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsq]
  exact sq_nonneg _

private lemma posSemidef_integral {X Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {K : Ω → X → X → ℝ} (hK : ∀ᵐ ω ∂μ, Matrix.PosSemidef (K ω))
    (hint : ∀ x y, Integrable (fun ω ↦ K ω x y) μ) :
    Matrix.PosSemidef (fun x y ↦ ∫ ω, K ω x y ∂μ) := by
  refine ⟨?_, fun v ↦ ?_⟩
  · ext x y
    change (∫ ω, K ω y x ∂μ) = ∫ ω, K ω x y ∂μ
    refine integral_congr_ae ?_
    filter_upwards [hK] with ω hω
    exact congrFun (congrFun hω.1 x) y
  · have hsum_eq : (v.sum fun i vi ↦ v.sum fun j vj ↦ star vi * (∫ ω, K ω i j ∂μ) * vj) =
        ∫ ω, v.sum fun i vi ↦ v.sum fun j vj ↦ star vi * K ω i j * vj ∂μ := by
      simp only [Finsupp.sum, star_trivial]
      have hint_term (i j : X) : Integrable (fun ω ↦ v i * K ω i j * v j) μ := by
        have h1 : Integrable (fun ω ↦ v i * (K ω i j * v j)) μ :=
          ((hint i j).mul_const (v j)).const_mul (v i)
        exact h1.congr (Eventually.of_forall fun ω ↦ by ring)
      have h_inner (i : X) :
          (∑ j ∈ v.support, v i * (∫ ω, K ω i j ∂μ) * v j) =
            ∫ ω, ∑ j ∈ v.support, v i * K ω i j * v j ∂μ := by
        rw [integral_finsetSum v.support fun j _ ↦ hint_term i j]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hpull : (∫ ω, v i * K ω i j * v j ∂μ) = v i * (∫ ω, K ω i j ∂μ) * v j := by
          have : (fun ω ↦ v i * K ω i j * v j) = fun ω ↦ (v i * v j) * K ω i j := by
            ext ω; ring
          rw [this, integral_const_mul]; ring
        exact hpull.symm
      simp_rw [h_inner]
      rw [integral_finsetSum v.support fun i _ ↦
        integrable_finsetSum v.support fun j _ ↦ hint_term i j]
    rw [hsum_eq]
    refine integral_nonneg_of_ae ?_
    filter_upwards [hK] with ω hω
    exact hω.2 v

private noncomputable def embedEuclideanFin (d₁ d₂ : ℕ)
    (x : EuclideanSpace ℝ (Fin d₁)) : EuclideanSpace ℝ (Fin d₂) :=
  WithLp.toLp 2 fun j : Fin d₂ ↦ if hj : j.1 < d₁ then x.ofLp ⟨j.1, hj⟩ else 0

private lemma norm_embedEuclideanFin_sub {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    (x y : EuclideanSpace ℝ (Fin d₁)) :
    ‖embedEuclideanFin d₁ d₂ x - embedEuclideanFin d₁ d₂ y‖ = ‖x - y‖ := by
  have hsq : ‖embedEuclideanFin d₁ d₂ x - embedEuclideanFin d₁ d₂ y‖ ^ 2 = ‖x - y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hsum : (∑ j : Fin d₂, ‖(embedEuclideanFin d₁ d₂ x - embedEuclideanFin d₁ d₂ y) j‖ ^ 2) =
        ∑ j : Fin d₂, if hj : j.1 < d₁ then ‖(x - y) ⟨j.1, hj⟩‖ ^ 2 else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [embedEuclideanFin, PiLp.sub_apply]
      split_ifs with hj
      · rfl
      · simp
    rw [hsum]
    have hsub : Finset.univ.map (Fin.castLEEmb hd) ⊆ (Finset.univ : Finset (Fin d₂)) :=
      Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Fin.castLEEmb_apply, Fin.val_castLE, Fin.eta, i.2, ↓reduceDIte]
    · intro j _ hjmem
      have hnot : ¬ j.1 < d₁ := by
        intro hlt
        apply hjmem
        rw [Finset.mem_map]
        exact ⟨⟨j.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
      simp [hnot]
  nlinarith [norm_nonneg (embedEuclideanFin d₁ d₂ x - embedEuclideanFin d₁ d₂ y),
    norm_nonneg (x - y)]

private noncomputable def realToEuclidOne (x : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ : Fin 1 ↦ x

private noncomputable def euclidOneToReal (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  x.ofLp 0

private lemma norm_realToEuclidOne_sub (x y : ℝ) :
    ‖realToEuclidOne x - realToEuclidOne y‖ = |x - y| := by
  have hsq : ‖realToEuclidOne x - realToEuclidOne y‖ ^ 2 = |x - y| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    simp [realToEuclidOne, Real.norm_eq_abs]
  nlinarith [norm_nonneg (realToEuclidOne x - realToEuclidOne y), abs_nonneg (x - y)]

private lemma realToEuclidOne_euclidOneToReal (x : EuclideanSpace ℝ (Fin 1)) :
    realToEuclidOne (euclidOneToReal x) = x := by
  ext i
  fin_cases i
  rfl

private lemma integral_cos_mul_Ioc_zero_one (r : ℝ) :
    ∫ t : ℝ in (0 : ℝ)..1, Real.cos (r * (-1 + 2 * t)) = Real.sinc r := by
  by_cases hr : r = 0
  · simp [hr]
  · have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun u : ℝ ↦ Real.sin (r * (-1 + 2 * u)) / (2 * r))
          (Real.cos (r * (-1 + 2 * t))) t := by
      intro t _
      have h1 : HasDerivAt (fun u : ℝ ↦ r * (-1 + 2 * u)) (2 * r) t := by
        have hlin : HasDerivAt (fun u : ℝ ↦ -1 + 2 * u) 2 t := by
          simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).const_add (-1 : ℝ)
        simpa [mul_comm] using hlin.const_mul r
      have h2 := (Real.hasDerivAt_sin (r * (-1 + 2 * t))).comp t h1
      refine (h2.div_const (2 * r)).congr_deriv ?_
      change Real.cos (r * (-1 + 2 * t)) * (2 * r) / (2 * r) = Real.cos (r * (-1 + 2 * t))
      field_simp [hr]
    have hint : IntervalIntegrable (fun u : ℝ ↦ Real.cos (r * (-1 + 2 * u))) volume 0 1 :=
      (Real.continuous_cos.comp (continuous_const.mul
        (continuous_const.add (continuous_const.mul continuous_id)))).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have h1 : r * (-1 + 2 * (1 : ℝ)) = r := by ring
    have h0 : r * (-1 + 2 * (0 : ℝ)) = -r := by ring
    rw [h1, h0, Real.sin_neg, Real.sinc_of_ne_zero hr]
    field_simp [hr]
    ring

private lemma max_div_self_const {a r : ℝ} (ha : 0 < a) :
    max r 0 / a = max (r / a) 0 := by
  rcases le_total r 0 with hr | hr
  · rw [max_eq_right hr, zero_div, max_eq_right (div_nonpos_of_nonpos_of_nonneg hr ha.le)]
  · rw [max_eq_left hr, max_eq_left (div_nonneg hr ha.le)]

end Helpers

/-! ### 1. Isotropic correlation classes $\Phi_d$ and $\Phi_\infty$ -/

namespace Matrix.PosSemidef

/-- Adding a nonnegative diagonal nugget $\tau^2 I$ preserves positive semidefiniteness of a real
kernel. -/
theorem add_nugget {X : Type*} [DecidableEq X] {K : X → X → ℝ} (hK : Matrix.PosSemidef K)
    {τSq : ℝ} (hτ : 0 ≤ τSq) :
    Matrix.PosSemidef (fun s t ↦ K s t + τSq * (if s = t then 1 else 0)) := by
  have hdiag : Matrix.PosSemidef (τSq • (1 : Matrix X X ℝ)) :=
    (Matrix.PosSemidef.one (n := X) (R := ℝ)).smul hτ
  exact posSemidef_congr_entry (hK.add hdiag) fun s t ↦ by
    change K s t + τSq * (1 : Matrix X X ℝ) s t = K s t + τSq * (if s = t then 1 else 0)
    simp [Matrix.one_apply]

/-- A convex combination $(1 - \gamma) K + \gamma I$ ($\gamma \in [0, 1]$) of a
positive-semidefinite real kernel $K$ with the white-noise nugget preserves positive
semidefiniteness. -/
theorem nugget_convexComb {X : Type*} [DecidableEq X] {K : X → X → ℝ} (hK : Matrix.PosSemidef K)
    {γ : ℝ} (hγ : γ ∈ Set.Icc 0 1) :
    Matrix.PosSemidef (fun s t ↦ (1 - γ) * K s t + γ * (if s = t then 1 else 0)) := by
  have hscaled : Matrix.PosSemidef ((1 - γ) • K) := hK.smul (sub_nonneg.mpr hγ.2)
  exact posSemidef_congr_entry (hscaled.add_nugget hγ.1) fun s t ↦ rfl

end Matrix.PosSemidef

namespace ProbabilityTheory

/-- A radial function $\varphi : \mathbb{R} \to \mathbb{R}$ belongs to the isotropic correlation
class $\Phi_d$ if $\varphi$ is continuous on $[0, \infty)$, satisfies $\varphi(0) = 1$, and induces
a positive-semidefinite kernel $(x, y) \mapsto \varphi(\|x - y\|)$ on $\mathbb{R}^d$. -/
@[expose]
def IsIsotropicCorrelation (d : ℕ) (φ : ℝ → ℝ) : Prop :=
  ContinuousOn φ (Set.Ici 0) ∧ φ 0 = 1 ∧
    Matrix.PosSemidef (fun x y : EuclideanSpace ℝ (Fin d) ↦ φ ‖x - y‖)

/-- Definitional unfolding of `ProbabilityTheory.IsIsotropicCorrelation`. -/
theorem isIsotropicCorrelation_def (d : ℕ) (φ : ℝ → ℝ) :
    IsIsotropicCorrelation d φ = (ContinuousOn φ (Set.Ici 0) ∧ φ 0 = 1 ∧
      Matrix.PosSemidef (fun x y : EuclideanSpace ℝ (Fin d) ↦ φ ‖x - y‖)) := rfl

/-- Characterization of `ProbabilityTheory.IsIsotropicCorrelation`. -/
@[simp, grind =]
theorem isIsotropicCorrelation_iff {d : ℕ} {φ : ℝ → ℝ} :
    IsIsotropicCorrelation d φ ↔ ContinuousOn φ (Set.Ici 0) ∧ φ 0 = 1 ∧
      Matrix.PosSemidef (fun x y : EuclideanSpace ℝ (Fin d) ↦ φ ‖x - y‖) := Iff.rfl

namespace IsIsotropicCorrelation

/-- Every correlation function in $\Phi_d$ is continuous on $[0, \infty)$. -/
theorem continuousOn {d : ℕ} {φ : ℝ → ℝ} (h : IsIsotropicCorrelation d φ) :
    ContinuousOn φ (Set.Ici 0) := h.1

/-- Every correlation function in $\Phi_d$ satisfies $\varphi(0) = 1$. -/
theorem map_zero {d : ℕ} {φ : ℝ → ℝ} (h : IsIsotropicCorrelation d φ) : φ 0 = 1 := h.2.1

/-- Every correlation function in $\Phi_d$ induces a positive-semidefinite radial kernel on
$\mathbb{R}^d$. -/
theorem posSemidef {d : ℕ} {φ : ℝ → ℝ} (h : IsIsotropicCorrelation d φ) :
    Matrix.PosSemidef (fun x y : EuclideanSpace ℝ (Fin d) ↦ φ ‖x - y‖) := h.2.2

/-- For $d \ge 1$ and $r \ge 0$, every correlation function in $\Phi_d$ satisfies
$|\varphi(r)| \le 1$. -/
theorem abs_le_one {d : ℕ} (hd : 1 ≤ d) {φ : ℝ → ℝ} (h : IsIsotropicCorrelation d φ)
    {r : ℝ} (hr : 0 ≤ r) : |φ r| ≤ 1 := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp [h.map_zero]
  · let i₀ : Fin d := ⟨0, hd⟩
    let x₀ : EuclideanSpace ℝ (Fin d) := 0
    let x₁ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun j : Fin d ↦ if j = i₀ then r else 0
    have hx_ne : x₀ ≠ x₁ := by
      intro heq
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp i₀) heq
      change (0 : ℝ) = (if i₀ = i₀ then r else 0) at h0
      simp only [↓reduceIte] at h0
      exact hr_pos.ne h0
    have hnorm : ‖x₁ - x₀‖ = r := by
      have hsq : ‖x₁ - x₀‖ ^ 2 = r ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hsum : (∑ j : Fin d, ‖(x₁ - x₀) j‖ ^ 2) =
            ∑ j : Fin d, if j = i₀ then r ^ 2 else 0 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [x₁, x₀, sub_zero, Real.norm_eq_abs]
          split_ifs <;> simp [sq_abs]
        rw [hsum, Finset.sum_ite_eq' Finset.univ i₀]
        simp
      nlinarith [norm_nonneg (x₁ - x₀)]
    have heval (c : ℝ) : 0 ≤ (1 + c ^ 2) + 2 * c * φ r := by
      let v : EuclideanSpace ℝ (Fin d) →₀ ℝ :=
        Finsupp.single x₀ 1 + Finsupp.single x₁ c
      have hv_nonneg := h.posSemidef.2 v
      have hv_apply (z : EuclideanSpace ℝ (Fin d)) :
          v z = (if z = x₀ then 1 else 0) + (if z = x₁ then c else 0) := by
        simp [v, Finsupp.single_apply, eq_comm]
      have hsub : v.support ⊆ ({x₀, x₁} : Finset _) := by
        intro z hz
        rw [Finsupp.mem_support_iff, hv_apply] at hz
        rw [Finset.mem_insert, Finset.mem_singleton]
        by_contra hnot
        push Not at hnot
        simp [hnot.1, hnot.2] at hz
      have hrewrite (f : EuclideanSpace ℝ (Fin d) → ℝ) :
          (∑ z ∈ v.support, v z * f z) = f x₀ + c * f x₁ := by
        rw [Finset.sum_subset hsub (fun z _ hzn ↦ by
          rw [Finsupp.notMem_support_iff.mp hzn, zero_mul]),
          Finset.sum_pair hx_ne, hv_apply x₀, hv_apply x₁]
        simp [hx_ne, hx_ne.symm]
      have hsum : (v.sum fun a va ↦ v.sum fun b vb ↦ star va * φ ‖a - b‖ * vb) =
          (1 + c ^ 2) + 2 * c * φ r := by
        simp only [Finsupp.sum, star_trivial]
        have h_inner (a : EuclideanSpace ℝ (Fin d)) :
            (∑ b ∈ v.support, v a * φ ‖a - b‖ * v b) =
              v a * (φ ‖a - x₀‖ + c * φ ‖a - x₁‖) := by
          have h1 : (∑ b ∈ v.support, v a * φ ‖a - b‖ * v b) =
              v a * ∑ b ∈ v.support, v b * φ ‖a - b‖ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ ↦ by ring
          rw [h1, hrewrite (fun b ↦ φ ‖a - b‖)]
        simp_rw [h_inner]
        rw [hrewrite (fun a ↦ φ ‖a - x₀‖ + c * φ ‖a - x₁‖), sub_self, sub_self,
          norm_zero, h.map_zero, norm_sub_rev x₀ x₁, hnorm]
        ring
      rw [hsum] at hv_nonneg
      exact hv_nonneg
    have hpos := heval (-1)
    have hneg := heval 1
    rw [abs_le]
    constructor <;> linarith

/-- Dimension monotonicity $\Phi_{d_2} \subseteq \Phi_{d_1}$ for $d_1 \le d_2$. -/
theorem mono_dim {d₁ d₂ : ℕ} {φ : ℝ → ℝ} (h : IsIsotropicCorrelation d₂ φ) (hd : d₁ ≤ d₂) :
    IsIsotropicCorrelation d₁ φ := by
  refine ⟨h.continuousOn, h.map_zero, ?_⟩
  exact posSemidef_congr_entry (h.posSemidef.submatrix (embedEuclideanFin d₁ d₂)) fun x y ↦ by
    change φ ‖embedEuclideanFin d₁ d₂ x - embedEuclideanFin d₁ d₂ y‖ = φ ‖x - y‖
    rw [norm_embedEuclideanFin_sub hd]

/-- Pulling back a correlation function $\varphi \in \Phi_d$ along an isometric embedding
$\Psi : X \to \mathbb{R}^d$ with variance scale $\sigma^2 \ge 0$ yields a positive-semidefinite
kernel $(s, t) \mapsto \sigma^2 \varphi(\delta(s, t))$. -/
theorem posSemidef_comp_isometry {X : Type*} {d : ℕ} {φ : ℝ → ℝ}
    (hφ : IsIsotropicCorrelation d φ) (Ψ : X → EuclideanSpace ℝ (Fin d))
    {δ : X → X → ℝ} (hδ : ∀ s t, ‖Ψ s - Ψ t‖ = δ s t) {σSq : ℝ} (hσ : 0 ≤ σSq) :
    Matrix.PosSemidef (fun s t ↦ σSq * φ (δ s t)) := by
  exact posSemidef_congr_entry ((hφ.posSemidef.submatrix Ψ).smul hσ) fun s t ↦ by
    change σSq * φ ‖Ψ s - Ψ t‖ = σSq * φ (δ s t)
    rw [hδ s t]

/-- Positive spatial rescaling $r \mapsto \varphi(r / a)$ ($a > 0$) preserves membership in
$\Phi_d$. -/
theorem comp_div_const {d : ℕ} {φ : ℝ → ℝ} (hφ : IsIsotropicCorrelation d φ)
    {a : ℝ} (ha : 0 < a) :
    IsIsotropicCorrelation d (fun r ↦ φ (r / a)) := by
  refine ⟨hφ.continuousOn.comp (continuous_id.div_const a).continuousOn
      fun r hr ↦ div_nonneg hr ha.le, ?_, ?_⟩
  · simp [hφ.map_zero]
  · have h := hφ.posSemidef_comp_isometry
      (fun x : EuclideanSpace ℝ (Fin d) ↦ a⁻¹ • x)
      (δ := fun x y ↦ ‖x - y‖ / a)
      (fun x y ↦ by
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le), inv_mul_eq_div])
      zero_le_one
    exact posSemidef_congr_entry h fun x y ↦ by simp

/-- Convex combinations of isotropic correlation functions in $\Phi_d$ belong to $\Phi_d$. -/
theorem add_convexComb {d : ℕ} {φ₁ φ₂ : ℝ → ℝ}
    (h₁ : IsIsotropicCorrelation d φ₁) (h₂ : IsIsotropicCorrelation d φ₂)
    {γ : ℝ} (hγ : γ ∈ Set.Icc 0 1) :
    IsIsotropicCorrelation d (fun r ↦ (1 - γ) * φ₁ r + γ * φ₂ r) := by
  refine ⟨((continuousOn_const.mul h₁.continuousOn).add (continuousOn_const.mul h₂.continuousOn)),
    ?_, ?_⟩
  · simp [h₁.map_zero, h₂.map_zero]
  · have hsum := (h₁.posSemidef.smul (sub_nonneg.mpr hγ.2)).add (h₂.posSemidef.smul hγ.1)
    exact posSemidef_congr_entry hsum fun x y ↦ rfl

/-- Pointwise products of isotropic correlation functions in $\Phi_d$ belong to $\Phi_d$. -/
theorem mul {d : ℕ} {φ₁ φ₂ : ℝ → ℝ}
    (h₁ : IsIsotropicCorrelation d φ₁) (h₂ : IsIsotropicCorrelation d φ₂) :
    IsIsotropicCorrelation d (fun r ↦ φ₁ r * φ₂ r) := by
  refine ⟨h₁.continuousOn.mul h₂.continuousOn, by simp [h₁.map_zero, h₂.map_zero], ?_⟩
  exact posSemidef_congr_entry (h₁.posSemidef.hadamard h₂.posSemidef) fun x y ↦ rfl

/-- **Three-dimensional turning-bands projection**: if $\varphi_1 \in \Phi_1$, then its spherical
average $r \mapsto \int_0^1 \varphi_1(r t)\,\mathrm{d}t$ belongs to $\Phi_3$. -/
theorem turningBandsThree {φ₁ : ℝ → ℝ} (hφ₁ : IsIsotropicCorrelation 1 φ₁) :
    IsIsotropicCorrelation 3 (fun r ↦ ∫ t : ℝ in (0 : ℝ)..1, φ₁ (r * t)) := by
  have hcont1 : Continuous (fun u : ℝ ↦ φ₁ |u|) :=
    hφ₁.continuousOn.comp_continuous continuous_abs fun _ ↦ abs_nonneg _
  have hpsd1 : Matrix.PosSemidef (fun s t : ℝ ↦ φ₁ |s - t|) := by
    refine posSemidef_congr_entry (hφ₁.posSemidef.submatrix realToEuclidOne) fun s t ↦ ?_
    change φ₁ ‖realToEuclidOne s - realToEuclidOne t‖ = φ₁ |s - t|
    rw [norm_realToEuclidOne_sub]
  have hcont_abs : Continuous (fun r : ℝ ↦ ∫ t : ℝ in (0 : ℝ)..1, φ₁ |r * t|) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun r t : ℝ ↦ φ₁ |r * t|) (hcont1.comp (continuous_fst.mul continuous_snd)) 0 1
  have hcont3 : ContinuousOn (fun r : ℝ ↦ ∫ t : ℝ in (0 : ℝ)..1, φ₁ (r * t)) (Set.Ici 0) := by
    refine hcont_abs.continuousOn.congr fun r hr ↦ ?_
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    rw [abs_of_nonneg (mul_nonneg hr ht.1)]
  refine ⟨hcont3, by simp [hφ₁.map_zero], ?_⟩
  let E := EuclideanSpace ℝ (Fin 3)
  let μ : Measure (Metric.sphere (0 : E) 1) := TauCeti.Probability.uniformSphereMeasure E
  have hfinrank : Module.finrank ℝ E = 3 := finrank_euclideanSpace_fin
  have hK_psd : ∀ u : Metric.sphere (0 : E) 1,
      Matrix.PosSemidef (fun x y : E ↦ φ₁ |⟪x - y, (u : E)⟫|) := by
    intro u
    refine posSemidef_congr_entry (hpsd1.submatrix fun x : E ↦ ⟪x, (u : E)⟫) fun x y ↦ ?_
    change φ₁ |⟪x, (u : E)⟫ - ⟪y, (u : E)⟫| = φ₁ |⟪x - y, (u : E)⟫|
    rw [inner_sub_left]
  have hK_int : ∀ x y : E,
      Integrable (fun u : Metric.sphere (0 : E) 1 ↦ φ₁ |⟪x - y, (u : E)⟫|) μ := by
    intro x y
    have hinner_cont : Continuous (fun u : Metric.sphere (0 : E) 1 ↦ ⟪x - y, (u : E)⟫) :=
      continuous_const.inner continuous_subtype_val
    have hcont_u : Continuous (fun u : Metric.sphere (0 : E) 1 ↦ φ₁ |⟪x - y, (u : E)⟫|) :=
      hcont1.comp hinner_cont
    refine Integrable.of_bound hcont_u.aestronglyMeasurable 1 (Eventually.of_forall fun u ↦ ?_)
    rw [Real.norm_eq_abs]
    exact hφ₁.abs_le_one le_rfl (abs_nonneg _)
  refine posSemidef_congr_entry (posSemidef_integral (Eventually.of_forall hK_psd) hK_int)
    fun x y ↦ ?_
  have hmap := TauCeti.Probability.map_inner_uniformSphereMeasure (E := E) (by omega) (x - y)
  have hparam : (((Module.finrank ℝ E : ℝ) - 1) / 2) = 1 := by rw [hfinrank]; norm_num
  rw [hparam, TauCeti.Probability.betaMeasure_one_one] at hmap
  have hmeas_inner : AEMeasurable (fun u : Metric.sphere (0 : E) 1 ↦ ⟪x - y, (u : E)⟫) μ :=
    (continuous_const.inner continuous_subtype_val).aemeasurable
  have hmeas_aff : AEMeasurable (fun t : ℝ ↦ ‖x - y‖ * (-1 + 2 * t))
      (TauCeti.Probability.uniformMeasure 0 1) :=
    (continuous_const.mul (continuous_const.add (continuous_const.mul continuous_id))).aemeasurable
  have hint_eq : (∫ u : Metric.sphere (0 : E) 1, φ₁ |⟪x - y, (u : E)⟫| ∂μ) =
      ∫ t : ℝ, φ₁ |‖x - y‖ * (-1 + 2 * t)| ∂TauCeti.Probability.uniformMeasure 0 1 := by
    calc (∫ u : Metric.sphere (0 : E) 1, φ₁ |⟪x - y, (u : E)⟫| ∂μ)
        = ∫ z : ℝ, φ₁ |z| ∂(μ.map fun u : Metric.sphere (0 : E) 1 ↦ ⟪x - y, (u : E)⟫) :=
          (MeasureTheory.integral_map hmeas_inner hcont1.aestronglyMeasurable).symm
      _ = ∫ z : ℝ, φ₁ |z| ∂((TauCeti.Probability.uniformMeasure 0 1).map
            fun t : ℝ ↦ ‖x - y‖ * (-1 + 2 * t)) := by rw [hmap]
      _ = ∫ t : ℝ, φ₁ |‖x - y‖ * (-1 + 2 * t)| ∂TauCeti.Probability.uniformMeasure 0 1 :=
          MeasureTheory.integral_map hmeas_aff hcont1.aestronglyMeasurable
  rw [hint_eq, TauCeti.Probability.integral_uniformMeasure zero_le_one, sub_zero, inv_one, one_smul]
  have hint_ab : Continuous (fun t : ℝ ↦ φ₁ |‖x - y‖ * (-1 + 2 * t)|) :=
    hcont1.comp (continuous_const.mul (continuous_const.add (continuous_const.mul continuous_id)))
  have hsplit : (∫ t : ℝ in (0 : ℝ)..1, φ₁ |‖x - y‖ * (-1 + 2 * t)|) =
      (∫ t : ℝ in (0 : ℝ)..(1 / 2), φ₁ |‖x - y‖ * (-1 + 2 * t)|) +
        (∫ t : ℝ in (1 / 2 : ℝ)..1, φ₁ |‖x - y‖ * (-1 + 2 * t)|) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hint_ab.intervalIntegrable 0 (1 / 2))
      (hint_ab.intervalIntegrable (1 / 2) 1)).symm
  have hleft : (∫ t : ℝ in (0 : ℝ)..(1 / 2), φ₁ |‖x - y‖ * (-1 + 2 * t)|) =
      (1 / 2 : ℝ) * ∫ s : ℝ in (0 : ℝ)..1, φ₁ (‖x - y‖ * s) := by
    have hcongr : (∫ t : ℝ in (0 : ℝ)..(1 / 2), φ₁ |‖x - y‖ * (-1 + 2 * t)|) =
        ∫ t : ℝ in (0 : ℝ)..(1 / 2), φ₁ (‖x - y‖ * (1 - 2 * t)) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le (by norm_num)] at ht
      have hneg : ‖x - y‖ * (-1 + 2 * t) = -(‖x - y‖ * (1 - 2 * t)) := by ring
      rw [hneg, abs_neg, abs_of_nonneg (mul_nonneg (norm_nonneg _) (by linarith [ht.2]))]
    have hsub := intervalIntegral.integral_comp_sub_mul (fun s ↦ φ₁ (‖x - y‖ * s)) (a := 0)
      (b := 1 / 2) (c := 2) (d := 1) two_ne_zero
    norm_num at hsub
    rw [hcongr, ← hsub]
  have hright : (∫ t : ℝ in (1 / 2 : ℝ)..1, φ₁ |‖x - y‖ * (-1 + 2 * t)|) =
      (1 / 2 : ℝ) * ∫ s : ℝ in (0 : ℝ)..1, φ₁ (‖x - y‖ * s) := by
    have hcongr : (∫ t : ℝ in (1 / 2 : ℝ)..1, φ₁ |‖x - y‖ * (-1 + 2 * t)|) =
        ∫ t : ℝ in (1 / 2 : ℝ)..1, φ₁ (‖x - y‖ * (2 * t - 1)) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le (by norm_num)] at ht
      have hpos : ‖x - y‖ * (-1 + 2 * t) = ‖x - y‖ * (2 * t - 1) := by ring
      rw [hpos, abs_of_nonneg (mul_nonneg (norm_nonneg _) (by linarith [ht.1]))]
    have hsub := intervalIntegral.integral_comp_mul_sub (fun s ↦ φ₁ (‖x - y‖ * s)) (a := 1 / 2)
      (b := 1) (c := 2) (d := 1) two_ne_zero
    norm_num at hsub
    rw [hcongr, ← hsub]
  rw [hsplit, hleft, hright]
  ring

end IsIsotropicCorrelation

/-- A radial function $\varphi : \mathbb{R} \to \mathbb{R}$ belongs to the universal isotropic
correlation class $\Phi_\infty = \bigcap_{d \ge 0} \Phi_d$ if $\varphi \in \Phi_d$ for every
dimension $d \in \mathbb{N}$. -/
@[expose]
def IsUniversalIsotropicCorrelation (φ : ℝ → ℝ) : Prop :=
  ∀ d : ℕ, IsIsotropicCorrelation d φ

/-- Definitional unfolding of `ProbabilityTheory.IsUniversalIsotropicCorrelation`. -/
theorem isUniversalIsotropicCorrelation_def (φ : ℝ → ℝ) :
    IsUniversalIsotropicCorrelation φ = ∀ d : ℕ, IsIsotropicCorrelation d φ := rfl

/-- Characterization of `ProbabilityTheory.IsUniversalIsotropicCorrelation`. -/
@[simp, grind =]
theorem isUniversalIsotropicCorrelation_iff {φ : ℝ → ℝ} :
    IsUniversalIsotropicCorrelation φ ↔ ∀ d : ℕ, IsIsotropicCorrelation d φ := Iff.rfl

namespace IsUniversalIsotropicCorrelation

/-- Every universal isotropic correlation function belongs to $\Phi_d$ for every
$d \in \mathbb{N}$. -/
theorem isIsotropicCorrelation {φ : ℝ → ℝ} (h : IsUniversalIsotropicCorrelation φ) (d : ℕ) :
    IsIsotropicCorrelation d φ := h d

/-- Every universal isotropic correlation function is continuous on $[0, \infty)$. -/
theorem continuousOn {φ : ℝ → ℝ} (h : IsUniversalIsotropicCorrelation φ) :
    ContinuousOn φ (Set.Ici 0) := (h 0).continuousOn

/-- Every universal isotropic correlation function satisfies $\varphi(0) = 1$. -/
theorem map_zero {φ : ℝ → ℝ} (h : IsUniversalIsotropicCorrelation φ) : φ 0 = 1 := (h 0).map_zero

/-- Every universal isotropic correlation function induces a positive-semidefinite radial kernel
on $\mathbb{R}^d$ for every $d \in \mathbb{N}$. -/
theorem posSemidef {φ : ℝ → ℝ} (h : IsUniversalIsotropicCorrelation φ) (d : ℕ) :
    Matrix.PosSemidef (fun x y : EuclideanSpace ℝ (Fin d) ↦ φ ‖x - y‖) := (h d).posSemidef

/-- Positive spatial rescaling preserves membership in $\Phi_\infty$. -/
theorem comp_div_const {φ : ℝ → ℝ} (h : IsUniversalIsotropicCorrelation φ)
    {a : ℝ} (ha : 0 < a) :
    IsUniversalIsotropicCorrelation (fun r ↦ φ (r / a)) :=
  fun d ↦ (h d).comp_div_const ha

end IsUniversalIsotropicCorrelation

/-- **Schoenberg radial sufficiency**: if $f : \mathbb{R} \to \mathbb{R}$ is continuous on
$[0, \infty)$, completely monotone on $(0, \infty)$, and satisfies $f(0) = 1$, then
$r \mapsto f(r^2)$ belongs to $\Phi_\infty$. -/
theorem isUniversalIsotropicCorrelation_comp_sq {f : ℝ → ℝ}
    (hf : TauCeti.IsContinuousCompletelyMonotoneOnIoi f) (hf0 : f 0 = 1) :
    IsUniversalIsotropicCorrelation (fun r ↦ f (r ^ 2)) := by
  intro d
  refine ⟨hf.continuousOn.comp (continuous_pow 2).continuousOn fun r _ ↦ sq_nonneg r,
    by simpa using hf0, ?_⟩
  have hpsd := hf.posSemidef_real_comp_isConditionallyNegDef
    (TauCeti.isConditionallyNegDef_norm_sub_rpow (V := EuclideanSpace ℝ (Fin d))
      zero_lt_two le_rfl)
    (fun x y ↦ Real.rpow_nonneg (norm_nonneg (x - y)) _)
  exact posSemidef_congr_entry hpsd fun x y ↦ by
    have hsq : ‖x - y‖ ^ (2 : ℝ) = ‖x - y‖ ^ 2 := by norm_cast
    rw [hsq]

end ProbabilityTheory

/-! ### 2. Kolmogorov centered Gaussian random field realization -/

namespace Matrix.PosSemidef

/-- **Kolmogorov realization of a centered Gaussian random field**: for every real
positive-semidefinite covariance kernel $K : \iota \times \iota \to \mathbb{R}$ on an arbitrary
index type $\iota : \mathrm{Type}\ u$, there exist a probability space $(\Omega, \mathcal{F}, P)$
with $\Omega : \mathrm{Type}\ u$ and a family of square-integrable real random variables
$Z_i : \Omega \to \mathbb{R}$ with $\mathbb{E}[Z_i] = 0$ and $\mathrm{Cov}(Z_i, Z_j) = K(i, j)$. -/
theorem exists_centered_gaussian_field {ι : Type u} {K : ι → ι → ℝ} (hK : Matrix.PosSemidef K) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : MeasureTheory.Measure Ω)
      (_ : MeasureTheory.IsProbabilityMeasure P) (Z : ι → Ω → ℝ),
      (∀ i, MeasureTheory.MemLp (Z i) 2 P) ∧
      (∀ i, ∫ ω, Z i ω ∂P = 0) ∧
      (∀ i j, ProbabilityTheory.covariance (Z i) (Z j) P = K i j) := by
  have hK_cov : ProbabilityTheory.IsCovarianceKernel K := fun I ↦ hK.submatrix Subtype.val
  let P : MeasureTheory.Measure (ι → ℝ) :=
    ProbabilityTheory.gaussianProcessLaw (0 : ι → ℝ) K hK_cov
  refine ⟨ι → ℝ, inferInstance, P,
    ProbabilityTheory.instIsProbabilityMeasureGaussianProcessLaw (0 : ι → ℝ) K hK_cov,
    fun i ω ↦ ω i, ?_, ?_, ?_⟩
  · intro i
    have hlaw := ProbabilityTheory.hasLaw_eval_gaussianProcessLaw (0 : ι → ℝ) K hK_cov i
    have hmem_map : MeasureTheory.MemLp id 2 (P.map fun ω : ι → ℝ ↦ ω i) :=
      hlaw.map_eq ▸ ProbabilityTheory.memLp_id_gaussianReal _
    exact (MeasureTheory.memLp_map_measure_iff
      hmem_map.aestronglyMeasurable hlaw.aemeasurable).mp hmem_map
  · intro i
    exact ProbabilityTheory.integral_eval_gaussianProcessLaw (0 : ι → ℝ) K hK_cov i
  · intro i j
    exact ProbabilityTheory.covariance_eval_gaussianProcessLaw (0 : ι → ℝ) K hK_cov i j

end Matrix.PosSemidef

namespace ProbabilityTheory.IsIsotropicCorrelation

/-- Realization of a centered isotropic Gaussian random field on $\mathbb{R}^d$ with marginal
variance $\sigma^2 \ge 0$ and correlation function $\varphi \in \Phi_d$. -/
theorem exists_centered_gaussian_field {d : ℕ} {φ : ℝ → ℝ} (hφ : IsIsotropicCorrelation d φ)
    {σSq : ℝ} (hσ : 0 ≤ σSq) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : MeasureTheory.Measure Ω)
      (_ : MeasureTheory.IsProbabilityMeasure P) (Z : EuclideanSpace ℝ (Fin d) → Ω → ℝ),
      (∀ x, MeasureTheory.MemLp (Z x) 2 P) ∧
      (∀ x, ∫ ω, Z x ω ∂P = 0) ∧
      (∀ x y, ProbabilityTheory.covariance (Z x) (Z y) P = σSq * φ ‖x - y‖) :=
  (hφ.posSemidef.smul hσ).exists_centered_gaussian_field

end ProbabilityTheory.IsIsotropicCorrelation

/-! ### 3. Parametric isotropic correlation families -/

namespace ProbabilityTheory

/-! #### 3.1 Powered exponential family -/

/-- Powered exponential (stretched exponential) radial correlation function
$\varphi(r) = \exp(-(r / a)^\alpha)$ for $r \ge 0$, extended continuously to $\mathbb{R}$ via
$\max(r, 0)$. -/
@[expose]
noncomputable def poweredExpCorrelation (α a r : ℝ) : ℝ :=
  Real.exp (-((max r 0 / a) ^ α))

/-- Definitional unfolding of `ProbabilityTheory.poweredExpCorrelation`. -/
theorem poweredExpCorrelation_def (α a r : ℝ) :
    poweredExpCorrelation α a r = Real.exp (-((max r 0 / a) ^ α)) := rfl

/-- Evaluation of `ProbabilityTheory.poweredExpCorrelation` at nonnegative radii $r \ge 0$. -/
@[simp, grind =]
theorem poweredExpCorrelation_apply_nonneg (α a : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    poweredExpCorrelation α a r = Real.exp (-((r / a) ^ α)) := by
  simp [poweredExpCorrelation_def, max_eq_left hr]

/-- At $r = 0$, the powered exponential correlation with $\alpha > 0$ equals $1$. -/
theorem poweredExpCorrelation_zero {α : ℝ} (hα : 0 < α) (a : ℝ) :
    poweredExpCorrelation α a 0 = 1 := by
  simp [Real.zero_rpow hα.ne']

/-- The powered exponential correlation is strictly positive everywhere. -/
theorem poweredExpCorrelation_pos (α a r : ℝ) : 0 < poweredExpCorrelation α a r :=
  Real.exp_pos _

/-- For $a \ge 0$, the powered exponential correlation is bounded above by $1$. -/
theorem poweredExpCorrelation_le_one (α : ℝ) {a : ℝ} (ha : 0 ≤ a) (r : ℝ) :
    poweredExpCorrelation α a r ≤ 1 := by
  rw [poweredExpCorrelation_def, Real.exp_le_one_iff, neg_nonpos]
  exact Real.rpow_nonneg (div_nonneg (le_max_right r 0) ha) α

/-- **Powered exponential correlation in $\Phi_\infty$**: for $0 < \alpha \le 2$ and $a > 0$,
$r \mapsto \exp(-(r / a)^\alpha)$ belongs to $\Phi_\infty$. -/
theorem isUniversalIsotropicCorrelation_poweredExpCorrelation {α a : ℝ}
    (hα₀ : 0 < α) (hα₂ : α ≤ 2) (ha : 0 < a) :
    IsUniversalIsotropicCorrelation (poweredExpCorrelation α a) := by
  have hunit : IsUniversalIsotropicCorrelation (poweredExpCorrelation α 1) := by
    intro d
    have hcont : ContinuousOn (poweredExpCorrelation α 1) (Set.Ici 0) := by
      have hcont_all : Continuous (fun r : ℝ ↦ Real.exp (-(r ^ α))) :=
        Real.continuous_exp.comp (Real.continuous_rpow_const hα₀.le).neg
      exact hcont_all.continuousOn.congr fun r hr ↦ by
        simp [poweredExpCorrelation_apply_nonneg α 1 hr]
    refine ⟨hcont, poweredExpCorrelation_zero hα₀ 1, ?_⟩
    have hpsd := TauCeti.posSemidef_real_exp_neg_mul_norm_sub_rpow
      (V := EuclideanSpace ℝ (Fin d)) hα₀ hα₂ zero_le_one
    exact posSemidef_congr_entry hpsd fun x y ↦ by simp
  have heq : poweredExpCorrelation α a = fun r ↦ poweredExpCorrelation α 1 (r / a) := by
    ext r
    simp only [poweredExpCorrelation_def, div_one]
    congr 2
    rw [max_div_self_const ha]
  rw [heq]
  exact hunit.comp_div_const ha

/-! #### 3.2 Matérn radial correlation family -/

/-- Matérn radial correlation function with smoothness $\nu > 0$ and spatial range scale $a > 0$,
defined via the one-dimensional evaluation of `Real.maternCorrelation` at inverse scale $1 / a$. -/
@[expose]
noncomputable def maternCorrelationRadial (ν a r : ℝ) : ℝ :=
  Real.maternCorrelation ν (1 / a) (WithLp.toLp 2 fun _ : Fin 1 ↦ r)

/-- Definitional unfolding of `ProbabilityTheory.maternCorrelationRadial`. -/
theorem maternCorrelationRadial_def (ν a r : ℝ) :
    maternCorrelationRadial ν a r =
      Real.maternCorrelation ν (1 / a) (WithLp.toLp 2 fun _ : Fin 1 ↦ r) := rfl

/-- At $r = 0$, the Matérn radial correlation equals $1$. -/
@[simp, grind =]
theorem maternCorrelationRadial_zero (ν a : ℝ) : maternCorrelationRadial ν a 0 = 1 := by
  have h0 : (WithLp.toLp 2 fun _ : Fin 1 ↦ (0 : ℝ)) = 0 := by ext; simp
  rw [maternCorrelationRadial_def, h0, Real.maternCorrelation_zero]

/-- Explicit modified-Bessel formula for `ProbabilityTheory.maternCorrelationRadial` at
$r \ne 0$. -/
theorem maternCorrelationRadial_of_ne_zero (ν a : ℝ) {r : ℝ} (hr : r ≠ 0) :
    maternCorrelationRadial ν a r =
      (2 ^ (1 - ν) / Real.Gamma ν) * (|r| / a) ^ ν * Real.besselK ν (|r| / a) := by
  let u : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ : Fin 1 ↦ r
  have hu : u ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) h
    change r = 0 at h0
    exact hr h0
  have hnorm : ‖u‖ = |r| := by
    have hsq : ‖u‖ ^ 2 = |r| ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      simp [u, Real.norm_eq_abs]
    nlinarith [norm_nonneg u, abs_nonneg r]
  rw [maternCorrelationRadial_def, Real.maternCorrelation_of_ne_zero ν (1 / a) hu, hnorm,
    one_div_mul_eq_div]

/-- For $\nu > 0$ and $a > 0$, the Matérn radial correlation is strictly positive everywhere. -/
theorem maternCorrelationRadial_pos {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a) (r : ℝ) :
    0 < maternCorrelationRadial ν a r :=
  Real.maternCorrelation_pos hν (one_div_pos.mpr ha) _

/-- Exponential specialization $\nu = 1/2$ of the Matérn radial correlation. -/
theorem maternCorrelationRadial_one_half {a : ℝ} (ha : 0 < a) (r : ℝ) :
    maternCorrelationRadial (1 / 2) a r = Real.exp (-|r| / a) := by
  rw [maternCorrelationRadial_def, Real.maternCorrelation_one_half (one_div_pos.mpr ha)]
  have hnorm : ‖(WithLp.toLp 2 fun _ : Fin 1 ↦ r : EuclideanSpace ℝ (Fin 1))‖ = |r| := by
    have hsq : ‖(WithLp.toLp 2 fun _ : Fin 1 ↦ r : EuclideanSpace ℝ (Fin 1))‖ ^ 2 = |r| ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      simp [Real.norm_eq_abs]
    nlinarith [norm_nonneg (WithLp.toLp 2 fun _ : Fin 1 ↦ r : EuclideanSpace ℝ (Fin 1)),
      abs_nonneg r]
  rw [hnorm]
  ring_nf

/-- Matérn-$3/2$ closed form $(1 + |r| / a) \exp(-|r| / a)$. -/
theorem maternCorrelationRadial_three_halves {a : ℝ} (ha : 0 < a) (r : ℝ) :
    maternCorrelationRadial (3 / 2) a r = (1 + |r| / a) * Real.exp (-|r| / a) := by
  rw [maternCorrelationRadial_def, Real.maternCorrelation_three_halves (one_div_pos.mpr ha)]
  have hnorm : ‖(WithLp.toLp 2 fun _ : Fin 1 ↦ r : EuclideanSpace ℝ (Fin 1))‖ = |r| := by
    have hsq : ‖(WithLp.toLp 2 fun _ : Fin 1 ↦ r : EuclideanSpace ℝ (Fin 1))‖ ^ 2 = |r| ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      simp [Real.norm_eq_abs]
    nlinarith [norm_nonneg (WithLp.toLp 2 fun _ : Fin 1 ↦ r : EuclideanSpace ℝ (Fin 1)),
      abs_nonneg r]
  rw [hnorm]
  ring_nf

/-- **Matérn correlation in $\Phi_\infty$**: for every smoothness $\nu > 0$ and range $a > 0$,
`maternCorrelationRadial ν a` belongs to $\Phi_\infty$. -/
theorem isUniversalIsotropicCorrelation_maternCorrelationRadial {ν a : ℝ}
    (hν : 0 < ν) (ha : 0 < a) :
    IsUniversalIsotropicCorrelation (maternCorrelationRadial ν a) := by
  have ha' : 0 < 1 / a := one_div_pos.mpr ha
  have hcont : Continuous (maternCorrelationRadial ν a) := by
    refine (Real.continuous_maternCorrelation (E := EuclideanSpace ℝ (Fin 1)) hν ha').comp ?_
    exact (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).symm.toContinuousLinearEquiv.continuous.comp
      (continuous_pi fun _ ↦ continuous_id)
  intro d
  refine ⟨hcont.continuousOn, maternCorrelationRadial_zero ν a, ?_⟩
  have hpsd_sub : Matrix.PosSemidef
      (fun x y : EuclideanSpace ℝ (Fin d) ↦ Real.maternCorrelation ν (1 / a) (x - y)) :=
    posSemidef_of_isPositiveDefiniteSub
      (Real.isPositiveDefiniteSub_maternCorrelation (E := EuclideanSpace ℝ (Fin d)) hν ha')
      fun x y ↦ by
        simp only [Real.maternCorrelation_def, norm_sub_rev, eq_comm]
  refine posSemidef_congr_entry hpsd_sub fun x y ↦ ?_
  have hnorm : ‖(WithLp.toLp 2 fun _ : Fin 1 ↦ ‖x - y‖ : EuclideanSpace ℝ (Fin 1))‖ = ‖x - y‖ := by
    have hsq : ‖(WithLp.toLp 2 fun _ : Fin 1 ↦ ‖x - y‖ : EuclideanSpace ℝ (Fin 1))‖ ^ 2 =
        ‖x - y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      simp
    nlinarith [norm_nonneg (WithLp.toLp 2 fun _ : Fin 1 ↦ ‖x - y‖ : EuclideanSpace ℝ (Fin 1)),
      norm_nonneg (x - y)]
  rw [maternCorrelationRadial_def, Real.maternCorrelation_def, Real.maternCorrelation_def, hnorm]

/-! #### 3.3 Generalized Cauchy correlation family -/

/-- Generalized Cauchy radial correlation function
$\varphi(r) = (1 + (r / a)^\alpha)^{-\beta / \alpha}$ for $r \ge 0$, extended continuously to
$\mathbb{R}$ via $\max(r, 0)$. -/
@[expose]
noncomputable def generalizedCauchyCorrelation (α β a r : ℝ) : ℝ :=
  (1 + (max r 0 / a) ^ α) ^ (-β / α)

/-- Definitional unfolding of `ProbabilityTheory.generalizedCauchyCorrelation`. -/
theorem generalizedCauchyCorrelation_def (α β a r : ℝ) :
    generalizedCauchyCorrelation α β a r = (1 + (max r 0 / a) ^ α) ^ (-β / α) := rfl

/-- Evaluation of `ProbabilityTheory.generalizedCauchyCorrelation` at nonnegative radii
$r \ge 0$. -/
@[simp, grind =]
theorem generalizedCauchyCorrelation_apply_nonneg (α β a : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    generalizedCauchyCorrelation α β a r = (1 + (r / a) ^ α) ^ (-β / α) := by
  simp [generalizedCauchyCorrelation_def, max_eq_left hr]

/-- At $r = 0$, the generalized Cauchy correlation with $\alpha > 0$ equals $1$. -/
theorem generalizedCauchyCorrelation_zero {α : ℝ} (hα : 0 < α) (β a : ℝ) :
    generalizedCauchyCorrelation α β a 0 = 1 := by
  simp [Real.zero_rpow hα.ne']

/-- For $a > 0$, the generalized Cauchy correlation is strictly positive everywhere. -/
theorem generalizedCauchyCorrelation_pos (α β : ℝ) {a : ℝ} (ha : 0 < a) (r : ℝ) :
    0 < generalizedCauchyCorrelation α β a r := by
  rw [generalizedCauchyCorrelation_def]
  have hbase : 0 < 1 + (max r 0 / a) ^ α := by
    have : 0 ≤ (max r 0 / a) ^ α := Real.rpow_nonneg (div_nonneg (le_max_right r 0) ha.le) α
    linarith
  exact Real.rpow_pos_of_pos hbase _

/-- **Generalized Cauchy correlation in $\Phi_\infty$**: for $0 < \alpha \le 2$, $\beta > 0$, and
$a > 0$, $r \mapsto (1 + (r / a)^\alpha)^{-\beta / \alpha}$ belongs to $\Phi_\infty$. -/
theorem isUniversalIsotropicCorrelation_generalizedCauchyCorrelation {α β a : ℝ}
    (hα₀ : 0 < α) (hα₂ : α ≤ 2) (hβ : 0 < β) (ha : 0 < a) :
    IsUniversalIsotropicCorrelation (generalizedCauchyCorrelation α β a) := by
  have hcm_base : TauCeti.IsCompletelyMonotoneOnIoi (fun t : ℝ ↦ (1 + t) ^ (-β / α)) := by
    have hrpow := TauCeti.isCompletelyMonotoneOnIoi_rpow_neg (div_nonneg hβ.le hα₀.le)
    have haff := TauCeti.isBernsteinFunction_affine zero_le_one zero_le_one
    have hcomp := hrpow.comp_isBernsteinFunction haff fun t ht ↦ by linarith
    refine hcomp.congr fun t _ ↦ ?_
    simp [Function.comp_apply, neg_div]
  have hccm_base :
      TauCeti.IsContinuousCompletelyMonotoneOnIoi (fun t : ℝ ↦ (1 + t) ^ (-β / α)) := by
    rw [TauCeti.isContinuousCompletelyMonotoneOnIoi_iff]
    refine ⟨?_, hcm_base⟩
    refine (continuous_const.add continuous_id).continuousOn.rpow_const
      fun t (ht : 0 ≤ t) ↦ Or.inl ?_
    intro hzero
    dsimp at hzero
    linarith
  have hbern_pow : TauCeti.IsBernsteinFunction (fun t : ℝ ↦ t ^ (α / 2)) :=
    TauCeti.isBernsteinFunction_rpow (by linarith) (by linarith)
  have hccm : TauCeti.IsContinuousCompletelyMonotoneOnIoi
      (fun t : ℝ ↦ (1 + t ^ (α / 2)) ^ (-β / α)) :=
    hccm_base.comp_isBernsteinFunction hbern_pow
  have hunit : IsUniversalIsotropicCorrelation (generalizedCauchyCorrelation α β 1) := by
    have hsq := isUniversalIsotropicCorrelation_comp_sq hccm (by
      simp [Real.zero_rpow (by linarith : α / 2 ≠ 0)])
    have hexp : ((2 : ℕ) : ℝ) * (α / 2) = α := by ring
    intro d
    refine ⟨(hsq d).continuousOn.congr fun r hr ↦ ?_,
      generalizedCauchyCorrelation_zero hα₀ β 1, ?_⟩
    · simp only [generalizedCauchyCorrelation_apply_nonneg α β 1 hr, div_one]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr, hexp]
    · refine posSemidef_congr_entry ((hsq d).posSemidef) fun x y ↦ ?_
      simp only [generalizedCauchyCorrelation_apply_nonneg α β 1 (norm_nonneg (x - y)), div_one]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg (x - y)), hexp]
  have heq : generalizedCauchyCorrelation α β a =
      fun r ↦ generalizedCauchyCorrelation α β 1 (r / a) := by
    ext r
    simp only [generalizedCauchyCorrelation_def, div_one]
    congr 3
    rw [max_div_self_const ha]
  rw [heq]
  exact hunit.comp_div_const ha

/-! #### 3.4 Cardinal sine correlation family -/

/-- Cardinal sine radial correlation function $\varphi(r) = \sin(r / a) / (r / a)$ for $r \ne 0$
and $\varphi(0) = 1$, defined via `Real.sinc (r / a)`. -/
@[expose]
noncomputable def cardinalSineCorrelation (a r : ℝ) : ℝ :=
  Real.sinc (r / a)

/-- Definitional unfolding of `ProbabilityTheory.cardinalSineCorrelation`. -/
theorem cardinalSineCorrelation_def (a r : ℝ) :
    cardinalSineCorrelation a r = Real.sinc (r / a) := rfl

/-- At $r = 0$, the cardinal sine correlation equals $1$. -/
@[simp, grind =]
theorem cardinalSineCorrelation_zero (a : ℝ) : cardinalSineCorrelation a 0 = 1 := by
  simp [cardinalSineCorrelation_def]

/-- Explicit trigonometric formula for `ProbabilityTheory.cardinalSineCorrelation` at $r \ne 0$. -/
theorem cardinalSineCorrelation_of_ne_zero {a : ℝ} (ha : a ≠ 0) {r : ℝ} (hr : r ≠ 0) :
    cardinalSineCorrelation a r = Real.sin (r / a) / (r / a) :=
  Real.sinc_of_ne_zero (div_ne_zero hr ha)

/-- Symmetry of the cardinal sine correlation under negation. -/
theorem cardinalSineCorrelation_neg (a r : ℝ) :
    cardinalSineCorrelation a (-r) = cardinalSineCorrelation a r := by
  simp [cardinalSineCorrelation_def, neg_div]

/-- Continuity of the cardinal sine correlation for $a \ne 0$. -/
theorem continuous_cardinalSineCorrelation (a : ℝ) :
    Continuous (cardinalSineCorrelation a) :=
  Real.continuous_sinc.comp (continuous_id.div_const a)

/-- **Cardinal sine correlation in $\Phi_d$ ($d \le 3$)**: for $d \le 3$ and $a > 0$,
$r \mapsto \mathrm{sinc}(r / a)$ belongs to $\Phi_d$. -/
theorem isIsotropicCorrelation_cardinalSineCorrelation {d : ℕ} (hd : d ≤ 3)
    {a : ℝ} (ha : 0 < a) :
    IsIsotropicCorrelation d (cardinalSineCorrelation a) := by
  have hunit3 : IsIsotropicCorrelation 3 (cardinalSineCorrelation 1) := by
    refine ⟨(continuous_cardinalSineCorrelation 1).continuousOn,
      cardinalSineCorrelation_zero 1, ?_⟩
    let E := EuclideanSpace ℝ (Fin 3)
    let μ : Measure (Metric.sphere (0 : E) 1) := TauCeti.Probability.uniformSphereMeasure E
    have hfinrank : Module.finrank ℝ E = 3 := finrank_euclideanSpace_fin
    have hK_psd : ∀ u : Metric.sphere (0 : E) 1,
        Matrix.PosSemidef (fun x y : E ↦ Real.cos ⟪x - y, (u : E)⟫) := by
      intro u
      have h1 := posSemidef_mul_self (fun x : E ↦ Real.cos ⟪x, (u : E)⟫)
      have h2 := posSemidef_mul_self (fun x : E ↦ Real.sin ⟪x, (u : E)⟫)
      refine posSemidef_congr_entry (h1.add h2) fun x y ↦ ?_
      rw [inner_sub_left, Real.cos_sub]
      rfl
    have hK_int : ∀ x y : E,
        Integrable (fun u : Metric.sphere (0 : E) 1 ↦ Real.cos ⟪x - y, (u : E)⟫) μ := by
      intro x y
      have hinner_cont : Continuous (fun u : Metric.sphere (0 : E) 1 ↦ ⟪x - y, (u : E)⟫) :=
        continuous_const.inner continuous_subtype_val
      have hcont_u : Continuous (fun u : Metric.sphere (0 : E) 1 ↦ Real.cos ⟪x - y, (u : E)⟫) :=
        Real.continuous_cos.comp hinner_cont
      refine Integrable.of_bound hcont_u.aestronglyMeasurable 1 (Eventually.of_forall fun u ↦ ?_)
      rw [Real.norm_eq_abs]
      exact Real.abs_cos_le_one _
    refine posSemidef_congr_entry (posSemidef_integral (Eventually.of_forall hK_psd) hK_int)
      fun x y ↦ ?_
    have hmap := TauCeti.Probability.map_inner_uniformSphereMeasure (E := E) (by omega) (x - y)
    have hparam : (((Module.finrank ℝ E : ℝ) - 1) / 2) = 1 := by rw [hfinrank]; norm_num
    rw [hparam, TauCeti.Probability.betaMeasure_one_one] at hmap
    have hmeas_inner : AEMeasurable (fun u : Metric.sphere (0 : E) 1 ↦ ⟪x - y, (u : E)⟫) μ :=
      (continuous_const.inner continuous_subtype_val).aemeasurable
    have hmeas_aff : AEMeasurable (fun t : ℝ ↦ ‖x - y‖ * (-1 + 2 * t))
        (TauCeti.Probability.uniformMeasure 0 1) :=
      (continuous_const.mul
        (continuous_const.add (continuous_const.mul continuous_id))).aemeasurable
    have hint_eq : (∫ u : Metric.sphere (0 : E) 1, Real.cos ⟪x - y, (u : E)⟫ ∂μ) =
        ∫ t : ℝ, Real.cos (‖x - y‖ * (-1 + 2 * t)) ∂TauCeti.Probability.uniformMeasure 0 1 := by
      calc (∫ u : Metric.sphere (0 : E) 1, Real.cos ⟪x - y, (u : E)⟫ ∂μ)
          = ∫ z : ℝ, Real.cos z ∂(μ.map fun u : Metric.sphere (0 : E) 1 ↦ ⟪x - y, (u : E)⟫) :=
            (MeasureTheory.integral_map hmeas_inner
              Real.continuous_cos.aestronglyMeasurable).symm
        _ = ∫ z : ℝ, Real.cos z ∂((TauCeti.Probability.uniformMeasure 0 1).map
              fun t : ℝ ↦ ‖x - y‖ * (-1 + 2 * t)) := by rw [hmap]
        _ = ∫ t : ℝ, Real.cos (‖x - y‖ * (-1 + 2 * t)) ∂TauCeti.Probability.uniformMeasure 0 1 :=
            MeasureTheory.integral_map hmeas_aff
              Real.continuous_cos.aestronglyMeasurable
    rw [hint_eq, TauCeti.Probability.integral_uniformMeasure zero_le_one, sub_zero, inv_one,
      one_smul, integral_cos_mul_Ioc_zero_one]
    simp [cardinalSineCorrelation_def]
  have heq : cardinalSineCorrelation a = fun r ↦ cardinalSineCorrelation 1 (r / a) := by
    ext r; simp [cardinalSineCorrelation_def]
  rw [heq]
  exact (hunit3.comp_div_const ha).mono_dim hd

end ProbabilityTheory
