module

public import PaperLib.Analysis.PDE.KineticGalileanCylinder
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

/-!
# Hypoelliptic Kolmogorov Equations, Rough Velocity Diffusion, and Cascade Geometry

This module develops the functional-analytic and geometric foundations for divergence-form kinetic
Kolmogorov equations
$$(\partial_t + v \cdot \nabla_x) f = \nabla_v \cdot (\mathfrak{a} \nabla_v f) + S$$
with rough measurable diffusion matrices $\mathfrak{a}(t, x, v)$, together with Chebyshev weak-$L^1$
level-set estimates, Steklov time regularization, the explicit constant-coefficient Kolmogorov
fundamental solution, and higher-order hypoelliptic cascade dimensions.

## Main declarations

* `KolmogorovPDE.matAct`, `KolmogorovPDE.diffusionBilinForm`, `KolmogorovPDE.diffusionQuadForm`,
  `KolmogorovPDE.diffusionSeminorm`, `KolmogorovPDE.HasEllipticLowerBoundOn`,
  `KolmogorovPDE.HasEllipticUpperBoundOn`, `KolmogorovPDE.HasRoughEllipticityOn`,
  `KolmogorovPDE.ellipticityRatio`: Bella--Schäffner rough ellipticity hypotheses **(H1)**--**(H2)**
  on velocity diffusion matrices, proving $|\langle \mathfrak{a}\xi, \eta\rangle| \le
  \sqrt{\Lambda}|\xi|_{\mathfrak{a}}\|\eta\|$, $\lambda \le \Lambda$, $\mu = \lambda^{-1} + \Lambda
  \ge 2$, and invariance under Galilean translations and kinetic dilations.
* `KolmogorovPDE.velGrad`, `KolmogorovPDE.IsTestFunctionOn`, `KolmogorovPDE.IsWeakVelGradOn`,
  `KolmogorovPDE.MemKineticEnergySpace`, `KolmogorovPDE.kolmogorovIntegrand`,
  `KolmogorovPDE.IsKolmogorovWeakSolOn`, `KolmogorovPDE.IsKolmogorovWeakSubsolOn`,
  `KolmogorovPDE.IsKolmogorovWeakSupersolOn`, `KolmogorovPDE.HasKineticTransportDiv`: weak velocity
  gradients, kinetic energy spaces, distributional weak (sub-, super-) solutions of Kolmogorov
  equations, and global kinetic transport-divergence equations.
* `KolmogorovPDE.steklovTimeAvg`, `KolmogorovPDE.kolmogorovFundSol`,
  `KolmogorovPDE.kolmogorovFundSol_pos`, `KolmogorovPDE.kolmogorovFundSol_kineticDilation`:
  Steklov time-averaging operators and Kolmogorov's explicit fundamental solution kernel
  $\Gamma(t, x, v)$ with exact $r^{-4n}$ homogeneous scaling under $\delta_r$.
* `KolmogorovPDE.IsNestedMeasurableFamily`, `KolmogorovPDE.chebyshev_abs_sub_level_le`,
  `KolmogorovPDE.chebyshev_pos_sub_level_le`, `KolmogorovPDE.chebyshev_neg_sub_level_le`: nested
  measurable domain families for De Giorgi--Moser--Bombieri--Giusti iterations and quantitative
  $L^1 \to L^{1,\infty}$ level-set estimates around a constant $c$.
* `KolmogorovPDE.higherHomDim`, `KolmogorovPDE.higherHomDim_one`,
  `KolmogorovPDE.higherHomDim_two_const`, `KolmogorovPDE.higherHomDim_const_eq`,
  `KolmogorovPDE.building_dim_sum_eq`: homogeneous dimension of $k$-step hypoelliptic cascades
  ($2 + n$ for $k = 1$, $2 + 4n$ for $k = 2$, $2 + k^2 n$ for equal block dimensions) and the
  staircase building-dimension decomposition identity.

## References

* A. N. Kolmogorov, *Zufällige Bewegungen (zur Theorie der Brownschen Bewegung)*, Ann. of Math.
  (2) 35 (1934), 116--117.
* L. Hörmander, *Hypoelliptic second order differential equations*, Acta Math. 119 (1967),
  147--171.
* E. Bombieri and E. Giusti, *Harnack's inequality for elliptic differential equations on minimal
  surfaces*, Invent. Math. 15 (1972), 24--46.
* F. Golse, C. Imbert, C. Mouhot, and A. F. Vasseur, *Harnack inequality for kinetic
  Fokker--Planck equations with rough coefficients and application to the Landau equation*, Ann.
  Sc. Norm. Super. Pisa Cl. Sci. (5) 19 (2019), 253--295.
* P. Bella and M. Schäffner, *Local boundedness and Harnack inequality for solutions of linear
  nonuniformly elliptic equations*, Comm. Pure Appl. Math. 74 (2021), 453--477.
-/

public section

noncomputable section

open Filter Function KineticGeometry MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Matrix NNReal Topology

namespace KolmogorovPDE

/-! ### 1. Rough Velocity Diffusion Matrices and Bella--Schäffner Ellipticity -/

section RoughEllipticity

/-- Action of an $n \times n$ real matrix on `EuclideanSpace ℝ (Fin n)`. -/
def matAct {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (M *ᵥ ξ.ofLp)

/-- Definitional unfolding of `matAct`. -/
theorem matAct_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    matAct M ξ = WithLp.toLp 2 (M *ᵥ ξ.ofLp) := (rfl)

@[simp] theorem matAct_one {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) : matAct 1 ξ = ξ := by
  simp [matAct]

@[simp] theorem matAct_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : matAct M 0 = 0 := by
  simp [matAct]

@[simp] theorem matAct_neg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) : matAct M (-ξ) = -matAct M ξ := by
  ext i
  simp [matAct, Matrix.mulVec_neg]

/-- Pointwise velocity diffusion bilinear form $\langle \mathfrak{a}(z)\xi, \eta\rangle$. -/
def diffusionBilinForm {α : Type*} {n : ℕ} (A : α → Matrix (Fin n) (Fin n) ℝ) (z : α)
    (ξ η : EuclideanSpace ℝ (Fin n)) : ℝ :=
  inner ℝ (matAct (A z) ξ) η

/-- Definitional unfolding of `diffusionBilinForm`. -/
theorem diffusionBilinForm_def {α : Type*} {n : ℕ} (A : α → Matrix (Fin n) (Fin n) ℝ) (z : α)
    (ξ η : EuclideanSpace ℝ (Fin n)) :
    diffusionBilinForm A z ξ η = inner ℝ (matAct (A z) ξ) η := (rfl)

/-- Pointwise velocity diffusion quadratic form $\langle \mathfrak{a}(z)\xi, \xi\rangle$. -/
def diffusionQuadForm {α : Type*} {n : ℕ} (A : α → Matrix (Fin n) (Fin n) ℝ) (z : α)
    (ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  diffusionBilinForm A z ξ ξ

/-- Definitional unfolding of `diffusionQuadForm`. -/
theorem diffusionQuadForm_def {α : Type*} {n : ℕ} (A : α → Matrix (Fin n) (Fin n) ℝ) (z : α)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    diffusionQuadForm A z ξ = diffusionBilinForm A z ξ ξ := (rfl)

/-- Pointwise velocity diffusion seminorm $|\xi|_{\mathfrak{a}(z)} = \sqrt{\max(0, \langle
\mathfrak{a}(z)\xi, \xi\rangle)}$. -/
def diffusionSeminorm {α : Type*} {n : ℕ} (A : α → Matrix (Fin n) (Fin n) ℝ) (z : α)
    (ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.sqrt (max 0 (diffusionQuadForm A z ξ))

/-- Definitional unfolding of `diffusionSeminorm`. -/
theorem diffusionSeminorm_def {α : Type*} {n : ℕ} (A : α → Matrix (Fin n) (Fin n) ℝ) (z : α)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    diffusionSeminorm A z ξ = Real.sqrt (max 0 (diffusionQuadForm A z ξ)) := (rfl)

/-- **Hypothesis (H1)**: uniform lower coercivity $\lambda \|\xi\|^2 \le \langle
\mathfrak{a}(z)\xi, \xi\rangle$ on $U$ with $\lambda > 0$. -/
def HasEllipticLowerBoundOn {α : Type*} {n : ℕ} (A : α → Matrix (Fin n) (Fin n) ℝ) (U : Set α)
    (lam : ℝ) : Prop :=
  0 < lam ∧ ∀ z ∈ U, ∀ ξ : EuclideanSpace ℝ (Fin n), lam * ‖ξ‖ ^ 2 ≤ diffusionQuadForm A z ξ

@[simp] theorem hasEllipticLowerBoundOn_iff {α : Type*} {n : ℕ}
    (A : α → Matrix (Fin n) (Fin n) ℝ) (U : Set α) (lam : ℝ) :
    HasEllipticLowerBoundOn A U lam ↔
      0 < lam ∧ ∀ z ∈ U, ∀ ξ : EuclideanSpace ℝ (Fin n),
        lam * ‖ξ‖ ^ 2 ≤ diffusionQuadForm A z ξ := (Iff.rfl)

/-- **Hypothesis (H2)** (Bella--Schäffner form): $\|\mathfrak{a}(z)\xi\|^2 \le \Lambda \max(0,
\langle \mathfrak{a}(z)\xi, \xi\rangle)$ on $U$ with $\Lambda > 0$. -/
def HasEllipticUpperBoundOn {α : Type*} {n : ℕ} (A : α → Matrix (Fin n) (Fin n) ℝ) (U : Set α)
    (Lam : ℝ) : Prop :=
  0 < Lam ∧ ∀ z ∈ U, ∀ ξ : EuclideanSpace ℝ (Fin n),
    ‖matAct (A z) ξ‖ ^ 2 ≤ Lam * max 0 (diffusionQuadForm A z ξ)

@[simp] theorem hasEllipticUpperBoundOn_iff {α : Type*} {n : ℕ}
    (A : α → Matrix (Fin n) (Fin n) ℝ) (U : Set α) (Lam : ℝ) :
    HasEllipticUpperBoundOn A U Lam ↔
      0 < Lam ∧ ∀ z ∈ U, ∀ ξ : EuclideanSpace ℝ (Fin n),
        ‖matAct (A z) ξ‖ ^ 2 ≤ Lam * max 0 (diffusionQuadForm A z ξ) := (Iff.rfl)

/-- Combined measurable rough ellipticity **(H1)**--**(H2)** on $U$. -/
def HasRoughEllipticityOn {α : Type*} [MeasurableSpace α] {n : ℕ}
    (A : α → Matrix (Fin n) (Fin n) ℝ) (U : Set α) (lam Lam : ℝ) : Prop :=
  (∀ i j : Fin n, Measurable fun z ↦ A z i j) ∧
    HasEllipticLowerBoundOn A U lam ∧
    HasEllipticUpperBoundOn A U Lam

@[simp] theorem hasRoughEllipticityOn_iff {α : Type*} [MeasurableSpace α] {n : ℕ}
    (A : α → Matrix (Fin n) (Fin n) ℝ) (U : Set α) (lam Lam : ℝ) :
    HasRoughEllipticityOn A U lam Lam ↔
      (∀ i j : Fin n, Measurable fun z ↦ A z i j) ∧
        HasEllipticLowerBoundOn A U lam ∧
        HasEllipticUpperBoundOn A U Lam :=
  (Iff.rfl)

/-- Combined ellipticity ratio $\mu = \lambda^{-1} + \Lambda$. -/
def ellipticityRatio (lam Lam : ℝ) : ℝ := lam⁻¹ + Lam

/-- Definitional unfolding of `ellipticityRatio`. -/
theorem ellipticityRatio_def (lam Lam : ℝ) : ellipticityRatio lam Lam = lam⁻¹ + Lam := (rfl)

/-- Cauchy--Schwarz--Bella--Schäffner pairing estimate $|\langle \mathfrak{a}(z)\xi, \eta\rangle|
\le \sqrt{\Lambda} |\xi|_{\mathfrak{a}(z)} \|\eta\|$ under **(H2)**. -/
theorem abs_diffusionBilinForm_le {α : Type*} {n : ℕ} {A : α → Matrix (Fin n) (Fin n) ℝ}
    {U : Set α} {Lam : ℝ} (hU : HasEllipticUpperBoundOn A U Lam) {z : α} (hz : z ∈ U)
    (ξ η : EuclideanSpace ℝ (Fin n)) :
    |diffusionBilinForm A z ξ η| ≤ Real.sqrt Lam * diffusionSeminorm A z ξ * ‖η‖ := by
  have hnorm : ‖matAct (A z) ξ‖ ≤ Real.sqrt Lam * diffusionSeminorm A z ξ := by
    have hsq := hU.2 z hz ξ
    have h1 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hU.1.le, ← diffusionSeminorm_def] at h1
  calc |diffusionBilinForm A z ξ η|
      = |inner ℝ (matAct (A z) ξ) η| := rfl
    _ ≤ ‖matAct (A z) ξ‖ * ‖η‖ := abs_real_inner_le_norm _ _
    _ ≤ Real.sqrt Lam * diffusionSeminorm A z ξ * ‖η‖ :=
        mul_le_mul_of_nonneg_right hnorm (norm_nonneg η)

/-- Upper bound $|\xi|_{\mathfrak{a}(z)} \le \sqrt{\Lambda} \|\xi\|$ under **(H2)**. -/
theorem diffusionSeminorm_le_sqrt_mul_norm {α : Type*} {n : ℕ}
    {A : α → Matrix (Fin n) (Fin n) ℝ} {U : Set α} {Lam : ℝ}
    (hU : HasEllipticUpperBoundOn A U Lam) {z : α} (hz : z ∈ U)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    diffusionSeminorm A z ξ ≤ Real.sqrt Lam * ‖ξ‖ := by
  by_cases hpos : 0 < diffusionSeminorm A z ξ
  · have hmax : max 0 (diffusionQuadForm A z ξ) = (diffusionSeminorm A z ξ) ^ 2 := by
      rw [diffusionSeminorm_def, Real.sq_sqrt (le_max_left 0 _)]
    have hq_le : max 0 (diffusionQuadForm A z ξ) ≤
        Real.sqrt Lam * diffusionSeminorm A z ξ * ‖ξ‖ := by
      refine max_le (by positivity) ?_
      exact (le_abs_self _).trans (abs_diffusionBilinForm_le hU hz ξ ξ)
    rw [hmax] at hq_le
    nlinarith
  · have hzero : diffusionSeminorm A z ξ = 0 :=
      le_antisymm (not_lt.mp hpos) (Real.sqrt_nonneg _)
    rw [hzero]
    positivity

/-- Operator norm bound $\|\mathfrak{a}(z)\xi\| \le \Lambda \|\xi\|$ under **(H2)**. -/
theorem norm_matAct_le {α : Type*} {n : ℕ} {A : α → Matrix (Fin n) (Fin n) ℝ} {U : Set α}
    {Lam : ℝ} (hU : HasEllipticUpperBoundOn A U Lam) {z : α} (hz : z ∈ U)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    ‖matAct (A z) ξ‖ ≤ Lam * ‖ξ‖ := by
  have h1 := Real.sqrt_le_sqrt (hU.2 z hz ξ)
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hU.1.le, ← diffusionSeminorm_def] at h1
  calc ‖matAct (A z) ξ‖
      ≤ Real.sqrt Lam * diffusionSeminorm A z ξ := h1
    _ ≤ Real.sqrt Lam * (Real.sqrt Lam * ‖ξ‖) :=
        mul_le_mul_of_nonneg_left (diffusionSeminorm_le_sqrt_mul_norm hU hz ξ)
          (Real.sqrt_nonneg Lam)
    _ = Lam * ‖ξ‖ := by rw [← mul_assoc, Real.mul_self_sqrt hU.1.le]

/-- Ordering $\lambda \le \Lambda$ whenever $U \neq \emptyset$ and $n \ge 1$. -/
theorem le_of_hasRoughEllipticityOn {α : Type*} {n : ℕ} [NeZero n]
    {A : α → Matrix (Fin n) (Fin n) ℝ} {U : Set α} {lam Lam : ℝ}
    (hU_ne : U.Nonempty) (h1 : HasEllipticLowerBoundOn A U lam)
    (h2 : HasEllipticUpperBoundOn A U Lam) :
    lam ≤ Lam := by
  rcases hU_ne with ⟨z, hz⟩
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, NeZero.pos n⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hlow := h1.2 z hz e₀
  rw [he₀, one_pow, mul_one] at hlow
  have hsem := diffusionSeminorm_le_sqrt_mul_norm h2 hz e₀
  rw [he₀, mul_one] at hsem
  have hsq : (diffusionSeminorm A z e₀) ^ 2 ≤ Lam := by
    have hle := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsem 2
    rwa [Real.sq_sqrt h2.1.le] at hle
  have hq : diffusionQuadForm A z e₀ ≤ (diffusionSeminorm A z e₀) ^ 2 := by
    rw [diffusionSeminorm_def, Real.sq_sqrt (le_max_left 0 _)]
    exact le_max_right 0 _
  linarith

/-- Universal lower bound $2 \le \mu = \lambda^{-1} + \Lambda$ whenever $0 < \lambda \le \Lambda$.
-/
theorem two_le_ellipticityRatio {lam Lam : ℝ} (hlam : 0 < lam) (hle : lam ≤ Lam) :
    2 ≤ ellipticityRatio lam Lam := by
  rw [ellipticityRatio_def, ← sub_nonneg]
  have hamgm : 2 * lam ≤ 1 + lam * Lam := by
    nlinarith [sq_nonneg (lam - 1)]
  have hrew : lam⁻¹ + Lam - 2 = (1 + lam * Lam - 2 * lam) / lam := by
    field_simp [hlam.ne']
  rw [hrew]
  exact div_nonneg (by linarith) hlam.le

/-- Identity diffusion matrix $\mathfrak{a}(z) \equiv I_n$ satisfies **(H1)**--**(H2)** with
$\lambda = \Lambda = 1$. -/
theorem hasRoughEllipticityOn_const_one {α : Type*} [MeasurableSpace α] (n : ℕ) (U : Set α) :
    HasRoughEllipticityOn (fun _ : α ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) U 1 1 := by
  refine ⟨fun _ _ ↦ measurable_const, ⟨zero_lt_one, ?_⟩, ⟨zero_lt_one, ?_⟩⟩
  · intro _ _ ξ
    simp [diffusionQuadForm_def, diffusionBilinForm_def]
  · intro _ _ ξ
    simp only [matAct_one, diffusionQuadForm_def, diffusionBilinForm_def,
      real_inner_self_eq_norm_sq, one_mul]
    exact le_max_right 0 (‖ξ‖ ^ 2)

/-- Invariance of `HasRoughEllipticityOn` under left Galilean translation. -/
theorem hasRoughEllipticityOn_comp_galilean {n : ℕ}
    {A : KineticPhaseSpace n → Matrix (Fin n) (Fin n) ℝ} {U : Set (KineticPhaseSpace n)}
    {lam Lam : ℝ} (hA : HasRoughEllipticityOn A U lam Lam) (z₀ : KineticPhaseSpace n) :
    HasRoughEllipticityOn (fun z ↦ A (galileanMul z₀ z))
      ((galileanMul z₀) ⁻¹' U) lam Lam := by
  have hc : Continuous (galileanMul z₀ : KineticPhaseSpace n → KineticPhaseSpace n) := by
    rw [funext (galileanMul_def z₀)]
    exact ((continuous_const (y := z₀.1)).add continuous_fst).prodMk
      ((((continuous_const (y := z₀.2.1)).add (continuous_fst.comp continuous_snd)).add
        (continuous_fst.smul (continuous_const (y := z₀.2.2)))).prodMk
        ((continuous_const (y := z₀.2.2)).add (continuous_snd.comp continuous_snd)))
  refine ⟨fun i j ↦ (hA.1 i j).comp hc.measurable, ⟨hA.2.1.1, ?_⟩, ⟨hA.2.2.1, ?_⟩⟩
  · intro z hz ξ
    exact hA.2.1.2 (galileanMul z₀ z) hz ξ
  · intro z hz ξ
    exact hA.2.2.2 (galileanMul z₀ z) hz ξ

/-- Invariance of `HasRoughEllipticityOn` under kinetic dilation $\delta_r$. -/
theorem hasRoughEllipticityOn_comp_kineticDilation {n : ℕ}
    {A : KineticPhaseSpace n → Matrix (Fin n) (Fin n) ℝ} {U : Set (KineticPhaseSpace n)}
    {lam Lam : ℝ} (hA : HasRoughEllipticityOn A U lam Lam) (r : ℝ) :
    HasRoughEllipticityOn (fun z ↦ A (kineticDilation r z))
      ((kineticDilation r) ⁻¹' U) lam Lam := by
  have hc : Continuous (kineticDilation r : KineticPhaseSpace n → KineticPhaseSpace n) := by
    rw [funext (kineticDilation_def r)]
    exact ((continuous_const (y := r ^ 2)).mul continuous_fst).prodMk
      (((continuous_const (y := r ^ 3)).smul (continuous_fst.comp continuous_snd)).prodMk
        ((continuous_const (y := r)).smul (continuous_snd.comp continuous_snd)))
  refine ⟨fun i j ↦ (hA.1 i j).comp hc.measurable, ⟨hA.2.1.1, ?_⟩, ⟨hA.2.2.1, ?_⟩⟩
  · intro z hz ξ
    exact hA.2.1.2 (kineticDilation r z) hz ξ
  · intro z hz ξ
    exact hA.2.2.2 (kineticDilation r z) hz ξ

end RoughEllipticity

/-! ### 2. Weak Velocity Gradients, Kolmogorov Weak Solutions, and Fundamental Solution -/

section WeakSolutions

/-- Pointwise velocity gradient $\nabla_v \varphi(z) \in \mathbb{R}^n$ on `KineticPhaseSpace n`. -/
def velGrad {n : ℕ} (φ : KineticPhaseSpace n → ℝ) (z : KineticPhaseSpace n) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦ velDirectionalOp (EuclideanSpace.single i 1) φ z

/-- Definitional unfolding of `velGrad`. -/
theorem velGrad_def {n : ℕ} (φ : KineticPhaseSpace n → ℝ) (z : KineticPhaseSpace n) :
    velGrad φ z =
      WithLp.toLp 2 fun i : Fin n ↦ velDirectionalOp (EuclideanSpace.single i 1) φ z := (rfl)

/-- Smooth compactly supported test function $\varphi \in C_c^\infty(U)$. -/
def IsTestFunctionOn {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α] (U : Set α)
    (φ : α → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U

@[simp] theorem isTestFunctionOn_iff {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    (U : Set α) (φ : α → ℝ) :
    IsTestFunctionOn U φ ↔ ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U :=
  (Iff.rfl)

/-- Distributional weak velocity gradient $g = \nabla_v f$ on $U \subseteq \mathbb{R}^{1+2n}$. -/
def IsWeakVelGradOn {n : ℕ} (U : Set (KineticPhaseSpace n)) (f : KineticPhaseSpace n → ℝ)
    (g : KineticPhaseSpace n → EuclideanSpace ℝ (Fin n)) : Prop :=
  LocallyIntegrableOn f U volume ∧
    LocallyIntegrableOn g U volume ∧
    ∀ (i : Fin n) (φ : KineticPhaseSpace n → ℝ), IsTestFunctionOn U φ →
      ∫ z in U, f z * velDirectionalOp (EuclideanSpace.single i 1) φ z =
        -∫ z in U, (g z).ofLp i * φ z

@[simp] theorem isWeakVelGradOn_iff {n : ℕ} (U : Set (KineticPhaseSpace n))
    (f : KineticPhaseSpace n → ℝ) (g : KineticPhaseSpace n → EuclideanSpace ℝ (Fin n)) :
    IsWeakVelGradOn U f g ↔
      LocallyIntegrableOn f U volume ∧
        LocallyIntegrableOn g U volume ∧
        ∀ (i : Fin n) (φ : KineticPhaseSpace n → ℝ), IsTestFunctionOn U φ →
          ∫ z in U, f z * velDirectionalOp (EuclideanSpace.single i 1) φ z =
            -∫ z in U, (g z).ofLp i * φ z := (Iff.rfl)

/-- Local $L^2$ kinetic energy regularity for $(f, \nabla_v f)$ on $U$. -/
def MemKineticEnergySpace {n : ℕ} (U : Set (KineticPhaseSpace n)) (f : KineticPhaseSpace n → ℝ)
    (g : KineticPhaseSpace n → EuclideanSpace ℝ (Fin n)) : Prop :=
  LocallyIntegrableOn (fun z ↦ (f z) ^ 2) U volume ∧
    LocallyIntegrableOn (fun z ↦ ‖g z‖ ^ 2) U volume ∧
    IsWeakVelGradOn U f g

@[simp] theorem memKineticEnergySpace_iff {n : ℕ} (U : Set (KineticPhaseSpace n))
    (f : KineticPhaseSpace n → ℝ) (g : KineticPhaseSpace n → EuclideanSpace ℝ (Fin n)) :
    MemKineticEnergySpace U f g ↔
      LocallyIntegrableOn (fun z ↦ (f z) ^ 2) U volume ∧
        LocallyIntegrableOn (fun z ↦ ‖g z‖ ^ 2) U volume ∧
        IsWeakVelGradOn U f g := (Iff.rfl)

/-- Pointwise distributional Kolmogorov integrand
$-f (\partial_t + v \cdot \nabla_x)\varphi + \langle \mathfrak{a} g, \nabla_v \varphi\rangle -
S \varphi$. -/
def kolmogorovIntegrand {n : ℕ} (A : KineticPhaseSpace n → Matrix (Fin n) (Fin n) ℝ)
    (S f : KineticPhaseSpace n → ℝ) (g : KineticPhaseSpace n → EuclideanSpace ℝ (Fin n))
    (φ : KineticPhaseSpace n → ℝ) (z : KineticPhaseSpace n) : ℝ :=
  -(f z) * kineticTransportOp φ z + diffusionBilinForm A z (g z) (velGrad φ z) - S z * φ z

/-- Definitional unfolding of `kolmogorovIntegrand`. -/
theorem kolmogorovIntegrand_def {n : ℕ} (A : KineticPhaseSpace n → Matrix (Fin n) (Fin n) ℝ)
    (S f : KineticPhaseSpace n → ℝ) (g : KineticPhaseSpace n → EuclideanSpace ℝ (Fin n))
    (φ : KineticPhaseSpace n → ℝ) (z : KineticPhaseSpace n) :
    kolmogorovIntegrand A S f g φ z =
      -(f z) * kineticTransportOp φ z +
        diffusionBilinForm A z (g z) (velGrad φ z) - S z * φ z := (rfl)

/-- Distributional weak solution $(f, g)$ of $(\partial_t + v \cdot \nabla_x) f =
\nabla_v \cdot (\mathfrak{a} \nabla_v f) + S$ on $U$. -/
def IsKolmogorovWeakSolOn {n : ℕ} (A : KineticPhaseSpace n → Matrix (Fin n) (Fin n) ℝ)
    (U : Set (KineticPhaseSpace n)) (S f : KineticPhaseSpace n → ℝ)
    (g : KineticPhaseSpace n → EuclideanSpace ℝ (Fin n)) : Prop :=
  MemKineticEnergySpace U f g ∧
    LocallyIntegrableOn S U volume ∧
    ∀ φ : KineticPhaseSpace n → ℝ, IsTestFunctionOn U φ →
      ∫ z in U, kolmogorovIntegrand A S f g φ z = 0

@[simp] theorem isKolmogorovWeakSolOn_iff {n : ℕ}
    (A : KineticPhaseSpace n → Matrix (Fin n) (Fin n) ℝ) (U : Set (KineticPhaseSpace n))
    (S f : KineticPhaseSpace n → ℝ) (g : KineticPhaseSpace n → EuclideanSpace ℝ (Fin n)) :
    IsKolmogorovWeakSolOn A U S f g ↔
      MemKineticEnergySpace U f g ∧
        LocallyIntegrableOn S U volume ∧
        ∀ φ : KineticPhaseSpace n → ℝ, IsTestFunctionOn U φ →
          ∫ z in U, kolmogorovIntegrand A S f g φ z = 0 := (Iff.rfl)

/-- Distributional weak subsolution of $(\partial_t + v \cdot \nabla_x) f \le
\nabla_v \cdot (\mathfrak{a} \nabla_v f) + S$ on $U$. -/
def IsKolmogorovWeakSubsolOn {n : ℕ} (A : KineticPhaseSpace n → Matrix (Fin n) (Fin n) ℝ)
    (U : Set (KineticPhaseSpace n)) (S f : KineticPhaseSpace n → ℝ)
    (g : KineticPhaseSpace n → EuclideanSpace ℝ (Fin n)) : Prop :=
  MemKineticEnergySpace U f g ∧
    LocallyIntegrableOn S U volume ∧
    ∀ φ : KineticPhaseSpace n → ℝ, IsTestFunctionOn U φ → (∀ z, 0 ≤ φ z) →
      ∫ z in U, kolmogorovIntegrand A S f g φ z ≤ 0

@[simp] theorem isKolmogorovWeakSubsolOn_iff {n : ℕ}
    (A : KineticPhaseSpace n → Matrix (Fin n) (Fin n) ℝ) (U : Set (KineticPhaseSpace n))
    (S f : KineticPhaseSpace n → ℝ) (g : KineticPhaseSpace n → EuclideanSpace ℝ (Fin n)) :
    IsKolmogorovWeakSubsolOn A U S f g ↔
      MemKineticEnergySpace U f g ∧
        LocallyIntegrableOn S U volume ∧
        ∀ φ : KineticPhaseSpace n → ℝ, IsTestFunctionOn U φ → (∀ z, 0 ≤ φ z) →
          ∫ z in U, kolmogorovIntegrand A S f g φ z ≤ 0 := (Iff.rfl)

/-- Distributional weak supersolution of $(\partial_t + v \cdot \nabla_x) f \ge
\nabla_v \cdot (\mathfrak{a} \nabla_v f) + S$ on $U$. -/
def IsKolmogorovWeakSupersolOn {n : ℕ} (A : KineticPhaseSpace n → Matrix (Fin n) (Fin n) ℝ)
    (U : Set (KineticPhaseSpace n)) (S f : KineticPhaseSpace n → ℝ)
    (g : KineticPhaseSpace n → EuclideanSpace ℝ (Fin n)) : Prop :=
  MemKineticEnergySpace U f g ∧
    LocallyIntegrableOn S U volume ∧
    ∀ φ : KineticPhaseSpace n → ℝ, IsTestFunctionOn U φ → (∀ z, 0 ≤ φ z) →
      0 ≤ ∫ z in U, kolmogorovIntegrand A S f g φ z

@[simp] theorem isKolmogorovWeakSupersolOn_iff {n : ℕ}
    (A : KineticPhaseSpace n → Matrix (Fin n) (Fin n) ℝ) (U : Set (KineticPhaseSpace n))
    (S f : KineticPhaseSpace n → ℝ) (g : KineticPhaseSpace n → EuclideanSpace ℝ (Fin n)) :
    IsKolmogorovWeakSupersolOn A U S f g ↔
      MemKineticEnergySpace U f g ∧
        LocallyIntegrableOn S U volume ∧
        ∀ φ : KineticPhaseSpace n → ℝ, IsTestFunctionOn U φ → (∀ z, 0 ≤ φ z) →
          0 ≤ ∫ z in U, kolmogorovIntegrand A S f g φ z := (Iff.rfl)

/-- Global distributional kinetic transport-divergence equation
$(\partial_t + v \cdot \nabla_x) f = g_0 + \nabla_v \cdot G$ on $\mathbb{R}^{1+2n}$. -/
def HasKineticTransportDiv {n : ℕ} (f g₀ : KineticPhaseSpace n → ℝ)
    (G : KineticPhaseSpace n → EuclideanSpace ℝ (Fin n)) : Prop :=
  LocallyIntegrable f volume ∧
    LocallyIntegrable g₀ volume ∧
    LocallyIntegrable G volume ∧
    ∀ φ : KineticPhaseSpace n → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      -∫ z, f z * kineticTransportOp φ z =
        ∫ z, (g₀ z * φ z - inner ℝ (G z) (velGrad φ z))

@[simp] theorem hasKineticTransportDiv_iff {n : ℕ} (f g₀ : KineticPhaseSpace n → ℝ)
    (G : KineticPhaseSpace n → EuclideanSpace ℝ (Fin n)) :
    HasKineticTransportDiv f g₀ G ↔
      LocallyIntegrable f volume ∧
        LocallyIntegrable g₀ volume ∧
        LocallyIntegrable G volume ∧
        ∀ φ : KineticPhaseSpace n → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
          -∫ z, f z * kineticTransportOp φ z =
            ∫ z, (g₀ z * φ z - inner ℝ (G z) (velGrad φ z)) := (Iff.rfl)

/-- Every weak solution is a weak subsolution. -/
theorem IsKolmogorovWeakSolOn.toSubsol {n : ℕ}
    {A : KineticPhaseSpace n → Matrix (Fin n) (Fin n) ℝ} {U : Set (KineticPhaseSpace n)}
    {S f : KineticPhaseSpace n → ℝ} {g : KineticPhaseSpace n → EuclideanSpace ℝ (Fin n)}
    (h : IsKolmogorovWeakSolOn A U S f g) :
    IsKolmogorovWeakSubsolOn A U S f g :=
  ⟨h.1, h.2.1, fun φ hφ _ ↦ (h.2.2 φ hφ).le⟩

/-- Every weak solution is a weak supersolution. -/
theorem IsKolmogorovWeakSolOn.toSupersol {n : ℕ}
    {A : KineticPhaseSpace n → Matrix (Fin n) (Fin n) ℝ} {U : Set (KineticPhaseSpace n)}
    {S f : KineticPhaseSpace n → ℝ} {g : KineticPhaseSpace n → EuclideanSpace ℝ (Fin n)}
    (h : IsKolmogorovWeakSolOn A U S f g) :
    IsKolmogorovWeakSupersolOn A U S f g :=
  ⟨h.1, h.2.1, fun φ hφ _ ↦ (h.2.2 φ hφ).ge⟩

/-- Sign reversal of `kolmogorovIntegrand` under $(S, f, g) \mapsto (-S, -f, -g)$. -/
theorem kolmogorovIntegrand_neg {n : ℕ} (A : KineticPhaseSpace n → Matrix (Fin n) (Fin n) ℝ)
    (S f : KineticPhaseSpace n → ℝ) (g : KineticPhaseSpace n → EuclideanSpace ℝ (Fin n))
    (φ : KineticPhaseSpace n → ℝ) (z : KineticPhaseSpace n) :
    kolmogorovIntegrand A (-S) (-f) (-g) φ z = -kolmogorovIntegrand A S f g φ z := by
  simp only [kolmogorovIntegrand_def, diffusionBilinForm_def, Pi.neg_apply, matAct_neg,
    inner_neg_left]
  ring

/-- Zero is a distributional weak solution of the homogeneous Kolmogorov equation on every set $U$.
-/
theorem isKolmogorovWeakSolOn_zero {n : ℕ} (A : KineticPhaseSpace n → Matrix (Fin n) (Fin n) ℝ)
    (U : Set (KineticPhaseSpace n)) :
    IsKolmogorovWeakSolOn A U 0 0 0 := by
  have hli0 : ∀ {β : Type} [NormedAddCommGroup β],
      LocallyIntegrableOn (0 : KineticPhaseSpace n → β) U volume :=
    fun {_} [_] ↦ (integrableOn_zero (μ := volume) (s := U)).locallyIntegrableOn
  have hsq0 : (fun z : KineticPhaseSpace n ↦ ((0 : KineticPhaseSpace n → ℝ) z) ^ 2) = 0 := by
    funext; simp
  have hng0 : (fun z : KineticPhaseSpace n ↦
      ‖(0 : KineticPhaseSpace n → EuclideanSpace ℝ (Fin n)) z‖ ^ 2) = 0 := by
    funext; simp
  refine ⟨⟨?_, ?_, ⟨hli0, hli0, fun _ _ _ ↦ by simp⟩⟩, hli0, fun φ _ ↦ ?_⟩
  · rw [hsq0]; exact hli0
  · rw [hng0]; exact hli0
  · simp [kolmogorovIntegrand_def, diffusionBilinForm_def]

/-- Forward Steklov time average $(S_h f)(t, x, v) = h^{-1} \int_0^h f(t + s, x, v)\,\mathrm{d}s$.
-/
def steklovTimeAvg {E : Type*} (h : ℝ) (f : ℝ × E × E → ℝ) (z : ℝ × E × E) : ℝ :=
  h⁻¹ * ∫ s in Set.Ioo 0 h, f (z.1 + s, z.2.1, z.2.2)

/-- Definitional unfolding of `steklovTimeAvg`. -/
theorem steklovTimeAvg_def {E : Type*} (h : ℝ) (f : ℝ × E × E → ℝ) (z : ℝ × E × E) :
    steklovTimeAvg h f z = h⁻¹ * ∫ s in Set.Ioo 0 h, f (z.1 + s, z.2.1, z.2.2) := (rfl)

/-- Constant reproduction $S_h(c) = c$ for $h > 0$. -/
theorem steklovTimeAvg_const {E : Type*} {h : ℝ} (hh : 0 < h) (c : ℝ) (z : ℝ × E × E) :
    steklovTimeAvg h (fun _ ↦ c) z = c := by
  rw [steklovTimeAvg_def, MeasureTheory.setIntegral_const, Measure.real_def, Real.volume_Ioo,
    sub_zero, ENNReal.toReal_ofReal hh.le, smul_eq_mul]
  field_simp [hh.ne']

/-- Explicit Kolmogorov fundamental solution kernel $\Gamma(t, x, v) =
\frac{\sqrt{3}^n}{(2\pi)^n t^{2n}} \exp\bigl(-\frac{1}{t}\|v\|^2 + \frac{3}{t^2}\langle v, x\rangle
- \frac{3}{t^3}\|x\|^2\bigr)$ for $t > 0$ (extended by $0$ for $t \le 0$). -/
def kolmogorovFundSol (n : ℕ) (z : KineticPhaseSpace n) : ℝ :=
  if 0 < z.1 then
    ((Real.sqrt 3) ^ n / ((2 * Real.pi) ^ n * z.1 ^ (2 * n))) *
      Real.exp (-(1 / z.1) * ‖z.2.2‖ ^ 2 + (3 / z.1 ^ 2) * inner ℝ z.2.2 z.2.1 -
        (3 / z.1 ^ 3) * ‖z.2.1‖ ^ 2)
  else 0

/-- Definitional unfolding of `kolmogorovFundSol`. -/
theorem kolmogorovFundSol_def (n : ℕ) (z : KineticPhaseSpace n) :
    kolmogorovFundSol n z =
      if 0 < z.1 then
        ((Real.sqrt 3) ^ n / ((2 * Real.pi) ^ n * z.1 ^ (2 * n))) *
          Real.exp (-(1 / z.1) * ‖z.2.2‖ ^ 2 + (3 / z.1 ^ 2) * inner ℝ z.2.2 z.2.1 -
            (3 / z.1 ^ 3) * ‖z.2.1‖ ^ 2)
      else 0 := (rfl)

/-- Strict positivity $\Gamma(t, x, v) > 0$ for all $t > 0$. -/
theorem kolmogorovFundSol_pos (n : ℕ) {z : KineticPhaseSpace n} (ht : 0 < z.1) :
    0 < kolmogorovFundSol n z := by
  rw [kolmogorovFundSol_def]
  simp only [ht, ↓reduceIte]
  have hpi : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  exact mul_pos (div_pos (pow_pos (Real.sqrt_pos.mpr (by norm_num)) n)
    (mul_pos (pow_pos hpi n) (pow_pos ht (2 * n)))) (Real.exp_pos _)

/-- Exact homogeneous scaling $\Gamma(\delta_r(z)) = r^{-4n} \Gamma(z)$ of Kolmogorov's fundamental
solution for $r > 0$ and $t > 0$. -/
theorem kolmogorovFundSol_kineticDilation (n : ℕ) {r : ℝ} (hr : 0 < r) {z : KineticPhaseSpace n}
    (ht : 0 < z.1) :
    kolmogorovFundSol n (kineticDilation r z) = r ^ (-(4 * n : ℤ)) * kolmogorovFundSol n z := by
  have hrt : 0 < r ^ 2 * z.1 := mul_pos (sq_pos_of_pos hr) ht
  rw [kolmogorovFundSol_def, kolmogorovFundSol_def]
  simp only [kineticDilation_fst, kineticDilation_pos, kineticDilation_vel, ht, hrt, ↓reduceIte]
  have hnorm_v : ‖r • z.2.2‖ ^ 2 = r ^ 2 * ‖z.2.2‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hr.le, mul_pow]
  have hnorm_x : ‖(r ^ 3) • z.2.1‖ ^ 2 = r ^ 6 * ‖z.2.1‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hr.le 3), mul_pow, ← pow_mul]
  have hinner : inner ℝ (r • z.2.2) ((r ^ 3) • z.2.1) = r ^ 4 * inner ℝ z.2.2 z.2.1 := by
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    ring
  have hexp_arg : -(1 / (r ^ 2 * z.1)) * ‖r • z.2.2‖ ^ 2 +
      (3 / (r ^ 2 * z.1) ^ 2) * inner ℝ (r • z.2.2) ((r ^ 3) • z.2.1) -
      (3 / (r ^ 2 * z.1) ^ 3) * ‖(r ^ 3) • z.2.1‖ ^ 2 =
      -(1 / z.1) * ‖z.2.2‖ ^ 2 + (3 / z.1 ^ 2) * inner ℝ z.2.2 z.2.1 -
        (3 / z.1 ^ 3) * ‖z.2.1‖ ^ 2 := by
    rw [hnorm_v, hnorm_x, hinner]
    field_simp [hr.ne', ht.ne']
  have hzpow : r ^ (-(4 * n : ℤ)) = (r ^ (4 * n))⁻¹ := by
    have hcast : (-(4 * n : ℤ)) = -((4 * n : ℕ) : ℤ) := by push_cast; rfl
    rw [hcast, zpow_neg, zpow_natCast]
  rw [hexp_arg, hzpow]
  have hpow : (r ^ 2 * z.1) ^ (2 * n) = r ^ (4 * n) * z.1 ^ (2 * n) := by
    rw [mul_pow, ← pow_mul]
    congr 2
    ring
  rw [hpow]
  have hpi_ne : (2 * Real.pi) ^ n ≠ 0 := pow_ne_zero n (mul_pos two_pos Real.pi_pos).ne'
  field_simp [hr.ne', ht.ne', hpi_ne]

end WeakSolutions

/-! ### 3. Nested Measurable Families, Chebyshev Weak-$L^1$ Bounds, and Cascade Dimensions -/

section ChebyshevAndCascade

/-- Monotone family $\{U_\sigma\}_{0 < \sigma \le 1}$ of measurable subsets for De Giorgi--Moser
and Bombieri--Giusti iterations. -/
def IsNestedMeasurableFamily {Ω : Type*} [MeasurableSpace Ω] (U : ℝ → Set Ω) : Prop :=
  (∀ σ ∈ Set.Ioc (0 : ℝ) 1, MeasurableSet (U σ)) ∧
    ∀ ⦃σ σ' : ℝ⦄, σ ∈ Set.Ioc (0 : ℝ) 1 → σ' ∈ Set.Ioc (0 : ℝ) 1 → σ ≤ σ' → U σ ⊆ U σ'

@[simp] theorem isNestedMeasurableFamily_iff {Ω : Type*} [MeasurableSpace Ω] (U : ℝ → Set Ω) :
    IsNestedMeasurableFamily U ↔
      (∀ σ ∈ Set.Ioc (0 : ℝ) 1, MeasurableSet (U σ)) ∧
        ∀ ⦃σ σ' : ℝ⦄, σ ∈ Set.Ioc (0 : ℝ) 1 → σ' ∈ Set.Ioc (0 : ℝ) 1 → σ ≤ σ' → U σ ⊆ U σ' :=
  (Iff.rfl)

/-- **Chebyshev $L^1 \to L^{1,\infty}$ level-set estimate**: if $\int_K |f - c|\,\mathrm{d}\mu \le
B$, then $\mu(\{z \in K : s < |f(z) - c|\}) \le B / s$ for all $s > 0$. -/
theorem chebyshev_abs_sub_level_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {K : Set Ω}
    (hK : MeasurableSet K) {f : Ω → ℝ} {c B : ℝ}
    (hf : IntegrableOn (fun z ↦ f z - c) K μ) (hB : ∫ z in K, |f z - c| ∂μ ≤ B)
    {s : ℝ} (hs : 0 < s) :
    μ {z ∈ K | s < |f z - c|} ≤ ENNReal.ofReal (B / s) := by
  have hm : AEMeasurable (fun z ↦ ‖f z - c‖ₑ) (μ.restrict K) :=
    hf.aestronglyMeasurable.eNorm
  have hcheb := MeasureTheory.mul_meas_ge_le_lintegral₀ hm (ENNReal.ofReal s)
  have hsub : {z ∈ K | s < |f z - c|} ⊆ {z | ENNReal.ofReal s ≤ ‖f z - c‖ₑ} ∩ K := by
    rintro z ⟨hzK, hzs⟩
    refine ⟨?_, hzK⟩
    rw [Set.mem_ofPred_eq, Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal hzs.le
  have hmeas_le : μ {z ∈ K | s < |f z - c|} ≤
      (μ.restrict K) {z | ENNReal.ofReal s ≤ ‖f z - c‖ₑ} := by
    rw [Measure.restrict_apply' hK]
    exact measure_mono hsub
  have hint_eq : (∫⁻ z in K, ‖f z - c‖ₑ ∂μ) = ENNReal.ofReal (∫ z in K, |f z - c| ∂μ) := by
    simpa [Real.norm_eq_abs] using (ofReal_integral_norm_eq_lintegral_eNorm hf).symm
  have hprod : ENNReal.ofReal s * μ {z ∈ K | s < |f z - c|} ≤ ENNReal.ofReal B := by
    calc ENNReal.ofReal s * μ {z ∈ K | s < |f z - c|}
        ≤ ENNReal.ofReal s * (μ.restrict K) {z | ENNReal.ofReal s ≤ ‖f z - c‖ₑ} :=
          mul_le_mul_right hmeas_le _
      _ ≤ ∫⁻ z in K, ‖f z - c‖ₑ ∂μ := hcheb
      _ = ENNReal.ofReal (∫ z in K, |f z - c| ∂μ) := hint_eq
      _ ≤ ENNReal.ofReal B := ENNReal.ofReal_le_ofReal hB
  have hs_pos : ENNReal.ofReal s ≠ 0 := (ENNReal.ofReal_pos.mpr hs).ne'
  have hs_top : ENNReal.ofReal s ≠ ⊤ := ENNReal.ofReal_ne_top
  rcases le_or_gt 0 B with hB0 | hBneg
  · have hdiv : ENNReal.ofReal B = ENNReal.ofReal s * ENNReal.ofReal (B / s) := by
      rw [← ENNReal.ofReal_mul hs.le, mul_div_cancel₀ _ hs.ne']
    rw [hdiv] at hprod
    exact (ENNReal.mul_le_mul_iff_right hs_pos hs_top).mp hprod
  · have hint_nonneg : 0 ≤ ∫ z in K, |f z - c| ∂μ :=
      MeasureTheory.setIntegral_nonneg hK fun _ _ ↦ abs_nonneg _
    linarith

/-- One-sided upper level-set bound $\mu(\{z \in K : s < f(z) - c\}) \le B / s$. -/
theorem chebyshev_pos_sub_level_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {K : Set Ω}
    (hK : MeasurableSet K) {f : Ω → ℝ} {c B : ℝ}
    (hf : IntegrableOn (fun z ↦ f z - c) K μ) (hB : ∫ z in K, |f z - c| ∂μ ≤ B)
    {s : ℝ} (hs : 0 < s) :
    μ {z ∈ K | s < f z - c} ≤ ENNReal.ofReal (B / s) := by
  have hsub : {z ∈ K | s < f z - c} ⊆ {z ∈ K | s < |f z - c|} :=
    fun _ hz ↦ ⟨hz.1, lt_of_lt_of_le hz.2 (le_abs_self _)⟩
  exact (measure_mono hsub).trans (chebyshev_abs_sub_level_le hK hf hB hs)

/-- One-sided lower level-set bound $\mu(\{z \in K : s < c - f(z)\}) \le B / s$. -/
theorem chebyshev_neg_sub_level_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {K : Set Ω}
    (hK : MeasurableSet K) {f : Ω → ℝ} {c B : ℝ}
    (hf : IntegrableOn (fun z ↦ f z - c) K μ) (hB : ∫ z in K, |f z - c| ∂μ ≤ B)
    {s : ℝ} (hs : 0 < s) :
    μ {z ∈ K | s < c - f z} ≤ ENNReal.ofReal (B / s) := by
  have hsub : {z ∈ K | s < c - f z} ⊆ {z ∈ K | s < |f z - c|} := fun z hz ↦
    ⟨hz.1, lt_of_lt_of_le hz.2 (by simpa only [neg_sub] using neg_le_abs (f z - c))⟩
  exact (measure_mono hsub).trans (chebyshev_abs_sub_level_le hK hf hB hs)

/-- Homogeneous dimension $Q = 2 + \sum_{j=0}^{k-1} (2(k - 1 - j) + 1) d_j$ of a $k$-step
hypoelliptic cascade with block dimensions $d_0, \dots, d_{k-1}$. -/
def higherHomDim (k : ℕ) (d : Fin k → ℕ) : ℕ :=
  2 + ∑ j : Fin k, (2 * (k - 1 - j.1) + 1) * d j

/-- Definitional unfolding of `higherHomDim`. -/
theorem higherHomDim_def (k : ℕ) (d : Fin k → ℕ) :
    higherHomDim k d = 2 + ∑ j : Fin k, (2 * (k - 1 - j.1) + 1) * d j := (rfl)

/-- Parabolic specialization ($k = 1$): $Q = 2 + n$. -/
@[simp] theorem higherHomDim_one (n : ℕ) : higherHomDim 1 (fun _ ↦ n) = 2 + n := by
  simp [higherHomDim]

/-- Kinetic specialization ($k = 2$, $d = (n, n)$): $Q = 2 + 4n = \mathrm{kineticHomDim}\,n$. -/
theorem higherHomDim_two_const (n : ℕ) :
    higherHomDim 2 (fun _ ↦ n) = kineticHomDim n := by
  rw [higherHomDim_def, kineticHomDim_def, Fin.sum_univ_two]
  dsimp only [Fin.val_zero, Fin.val_one]
  ring

private lemma sum_odd_fin (k : ℕ) :
    ∑ j : Fin k, (2 * (k - 1 - j.1) + 1) = k ^ 2 := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ]
    have hhead : 2 * (m + 1 - 1 - 0) + 1 = 2 * m + 1 := by omega
    have htail : (∑ x : Fin m, (2 * (m + 1 - 1 - (x.1 + 1)) + 1)) =
        ∑ x : Fin m, (2 * (m - 1 - x.1) + 1) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      omega
    rw [hhead, htail, ih]
    ring

/-- Equal-block $k$-step cascade dimension identity $Q = 2 + k^2 n$. -/
theorem higherHomDim_const_eq (k n : ℕ) :
    higherHomDim k (fun _ ↦ n) = 2 + k ^ 2 * n := by
  rw [higherHomDim_def, ← Finset.sum_mul, sum_odd_fin]

/-- Staircase building-dimension telescoping identity: for any $k \ge 1$ and sequence
$d : \mathbb{N} \to \mathbb{Z}$,
$k \cdot d_0 + \sum_{j=0}^{k-2} (k - 1 - j)(d_{j+1} - d_j) = \sum_{j=0}^{k-1} d_j$. -/
theorem building_dim_sum_eq (k : ℕ) (hk : 1 ≤ k) (d : ℕ → ℤ) :
    (k : ℤ) * d 0 + ∑ j ∈ Finset.range (k - 1), ((k - 1 - j : ℕ) : ℤ) * (d (j + 1) - d j) =
      ∑ j ∈ Finset.range k, d j := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  clear hk
  simp only [Nat.add_sub_cancel]
  induction m with
  | zero => simp
  | succ p ih =>
    have hsplit : (∑ j ∈ Finset.range (p + 1), ((p + 1 - j : ℕ) : ℤ) * (d (j + 1) - d j)) =
        (∑ j ∈ Finset.range (p + 1), ((p - j : ℕ) : ℤ) * (d (j + 1) - d j)) +
          ∑ j ∈ Finset.range (p + 1), (d (j + 1) - d j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjp : j ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hcast : ((p + 1 - j : ℕ) : ℤ) = ((p - j : ℕ) : ℤ) + 1 := by omega
      rw [hcast]
      ring
    have htrim : (∑ j ∈ Finset.range (p + 1), ((p - j : ℕ) : ℤ) * (d (j + 1) - d j)) =
        ∑ j ∈ Finset.range p, ((p - j : ℕ) : ℤ) * (d (j + 1) - d j) := by
      rw [Finset.sum_range_succ]
      simp
    have htel : (∑ j ∈ Finset.range (p + 1), (d (j + 1) - d j)) = d (p + 1) - d 0 :=
      Finset.sum_range_sub d (p + 1)
    rw [hsplit, htrim, htel, Finset.sum_range_succ _ (p + 1)]
    push_cast at ih ⊢
    linarith

end ChebyshevAndCascade

end KolmogorovPDE
