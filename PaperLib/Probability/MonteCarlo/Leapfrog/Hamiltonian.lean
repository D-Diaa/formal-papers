module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Separable Mass-Matrix Hamiltonians and Energy Conservation

Quadratic mass-matrix kinetic energies, separable Hamiltonians, continuous-time Hamiltonian
trajectories, exact energy conservation, centered multivariate Gaussian log-density bridges to
`TauCeti.Probability.multivariateGaussianPDFReal`, and planar harmonic oscillator witnesses on
`EuclideanSpace ℝ ι × EuclideanSpace ℝ ι`.

## Main declarations

* `ProbabilityTheory.hmcKineticEnergy`, `ProbabilityTheory.separableHamiltonian`,
  `ProbabilityTheory.IsHamiltonianTrajectory`, `ProbabilityTheory.hmcGaussianLogDensity`,
  `ProbabilityTheory.hasFDerivAt_hmcKineticEnergy`,
  `ProbabilityTheory.hasGradientAt_hmcKineticEnergy`,
  `ProbabilityTheory.gradient_hmcKineticEnergy`,
  `ProbabilityTheory.exp_hmcGaussianLogDensity_eq_multivariateGaussianPDFReal`,
  `ProbabilityTheory.hasDerivAt_separableHamiltonian_of_isHamiltonianTrajectory`,
  `ProbabilityTheory.separableHamiltonian_eq_of_isHamiltonianTrajectory`.
* `ProbabilityTheory.hmcHarmonicPotential`, `ProbabilityTheory.planarHarmonicTrajectoryPos`,
  `ProbabilityTheory.planarHarmonicTrajectoryNeg`,
  `ProbabilityTheory.isHamiltonianTrajectory_planarHarmonicTrajectoryPos`,
  `ProbabilityTheory.not_isHamiltonianTrajectory_planarHarmonicTrajectoryNeg`.
-/

@[expose] public section

open InnerProductSpace Real
open scoped RealInnerProductSpace Gradient

namespace ProbabilityTheory

section GeneralIndex

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Quadratic kinetic energy $K_M(p) = \frac{1}{2}\langle p, M^{-1} p \rangle$ on $\ell^2(\iota)$.
-/
noncomputable def hmcKineticEnergy (M : Matrix ι ι ℝ) (p : EuclideanSpace ℝ ι) : ℝ :=
  (1 / 2 : ℝ) * ⟪p, M⁻¹.toEuclideanLin p⟫

/-- Definitional unfolding of `ProbabilityTheory.hmcKineticEnergy`. -/
theorem hmcKineticEnergy_def (M : Matrix ι ι ℝ) (p : EuclideanSpace ℝ ι) :
    hmcKineticEnergy M p = (1 / 2 : ℝ) * ⟪p, M⁻¹.toEuclideanLin p⟫ := rfl

/-- Separable Hamiltonian $H_{M, U}(\theta, p) = U(\theta) + K_M(p)$ on
$\ell^2(\iota) \times \ell^2(\iota)$. -/
noncomputable def separableHamiltonian (M : Matrix ι ι ℝ) (U : EuclideanSpace ℝ ι → ℝ)
    (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) : ℝ := U z.1 + hmcKineticEnergy M z.2

/-- Definitional unfolding of `ProbabilityTheory.separableHamiltonian`. -/
theorem separableHamiltonian_def (M : Matrix ι ι ℝ) (U : EuclideanSpace ℝ ι → ℝ)
    (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    separableHamiltonian M U z = U z.1 + hmcKineticEnergy M z.2 := rfl

/-- Evaluation of `ProbabilityTheory.separableHamiltonian` on an explicit position-momentum pair
$(\theta, p)$. -/
theorem separableHamiltonian_mk (M : Matrix ι ι ℝ) (U : EuclideanSpace ℝ ι → ℝ)
    (θ p : EuclideanSpace ℝ ι) :
    separableHamiltonian M U (θ, p) = U θ + hmcKineticEnergy M p := rfl

/-- A phase-space curve $\gamma : \mathbb{R} \to \ell^2(\iota) \times \ell^2(\iota)$ is a
*Hamiltonian trajectory* for $(M, U)$ if $U$ is Fréchet differentiable at $\gamma_1(t)$,
$\dot{\gamma}_1(t) = M^{-1}\gamma_2(t)$, and $\dot{\gamma}_2(t) = -\nabla U(\gamma_1(t))$ for all
$t \in \mathbb{R}$. -/
def IsHamiltonianTrajectory (M : Matrix ι ι ℝ) (U : EuclideanSpace ℝ ι → ℝ)
    (γ : ℝ → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) : Prop :=
  ∀ t : ℝ, DifferentiableAt ℝ U (γ t).1 ∧
    HasDerivAt (fun s ↦ (γ s).1) (M⁻¹.toEuclideanLin (γ t).2) t ∧
    HasDerivAt (fun s ↦ (γ s).2) (-gradient U (γ t).1) t

/-- Definitional unfolding of `ProbabilityTheory.IsHamiltonianTrajectory`. -/
theorem isHamiltonianTrajectory_def (M : Matrix ι ι ℝ) (U : EuclideanSpace ℝ ι → ℝ)
    (γ : ℝ → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    IsHamiltonianTrajectory M U γ =
      ∀ t : ℝ, DifferentiableAt ℝ U (γ t).1 ∧
        HasDerivAt (fun s ↦ (γ s).1) (M⁻¹.toEuclideanLin (γ t).2) t ∧
        HasDerivAt (fun s ↦ (γ s).2) (-gradient U (γ t).1) t := rfl

/-- Characterization of `ProbabilityTheory.IsHamiltonianTrajectory` via Hamilton's equations and
differentiability of $U$ along the position curve. -/
@[simp, grind =]
theorem isHamiltonianTrajectory_iff {M : Matrix ι ι ℝ} {U : EuclideanSpace ℝ ι → ℝ}
    {γ : ℝ → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι} :
    IsHamiltonianTrajectory M U γ ↔
      ∀ t : ℝ, DifferentiableAt ℝ U (γ t).1 ∧
        HasDerivAt (fun s ↦ (γ s).1) (M⁻¹.toEuclideanLin (γ t).2) t ∧
        HasDerivAt (fun s ↦ (γ s).2) (-gradient U (γ t).1) t := Iff.rfl

/-- Differentiability of $U$ at the position $\gamma_1(t)$ of a Hamiltonian trajectory $\gamma$. -/
theorem IsHamiltonianTrajectory.differentiableAt {M : Matrix ι ι ℝ} {U : EuclideanSpace ℝ ι → ℝ}
    {γ : ℝ → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι} (hγ : IsHamiltonianTrajectory M U γ)
    (t : ℝ) : DifferentiableAt ℝ U (γ t).1 := (hγ t).1

/-- Position equation $\dot{\gamma}_1(t) = M^{-1}\gamma_2(t)$ along a Hamiltonian trajectory
$\gamma$. -/
theorem IsHamiltonianTrajectory.hasDerivAt_fst {M : Matrix ι ι ℝ} {U : EuclideanSpace ℝ ι → ℝ}
    {γ : ℝ → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι} (hγ : IsHamiltonianTrajectory M U γ)
    (t : ℝ) : HasDerivAt (fun s ↦ (γ s).1) (M⁻¹.toEuclideanLin (γ t).2) t := (hγ t).2.1

/-- Momentum equation $\dot{\gamma}_2(t) = -\nabla U(\gamma_1(t))$ along a Hamiltonian trajectory
$\gamma$. -/
theorem IsHamiltonianTrajectory.hasDerivAt_snd {M : Matrix ι ι ℝ} {U : EuclideanSpace ℝ ι → ℝ}
    {γ : ℝ → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι} (hγ : IsHamiltonianTrajectory M U γ)
    (t : ℝ) : HasDerivAt (fun s ↦ (γ s).2) (-gradient U (γ t).1) t := (hγ t).2.2

/-- The quadratic kinetic energy vanishes at zero momentum. -/
@[simp, grind =]
theorem hmcKineticEnergy_zero (M : Matrix ι ι ℝ) : hmcKineticEnergy M 0 = 0 := by
  simp [hmcKineticEnergy]

/-- The quadratic kinetic energy is an even function of momentum: $K_M(-p) = K_M(p)$. -/
@[simp, grind =]
theorem hmcKineticEnergy_neg (M : Matrix ι ι ℝ) (p : EuclideanSpace ℝ ι) :
    hmcKineticEnergy M (-p) = hmcKineticEnergy M p := by simp [hmcKineticEnergy]

/-- At zero momentum, the separable Hamiltonian reduces to the potential energy:
$H_{M, U}(\theta, 0) = U(\theta)$. -/
@[simp, grind =]
theorem separableHamiltonian_zero_right (M : Matrix ι ι ℝ) (U : EuclideanSpace ℝ ι → ℝ)
    (θ : EuclideanSpace ℝ ι) : separableHamiltonian M U (θ, 0) = U θ := by
  simp [separableHamiltonian]

/-- For the identity mass matrix, $K_I(p) = \frac{1}{2}\|p\|^2$. -/
theorem hmcKineticEnergy_one (p : EuclideanSpace ℝ ι) :
    hmcKineticEnergy (1 : Matrix ι ι ℝ) p = (1 / 2 : ℝ) * ‖p‖ ^ 2 := by
  rw [hmcKineticEnergy_def, inv_one, Matrix.toLpLin_one, LinearMap.id_apply,
    real_inner_self_eq_norm_sq]

/-- When $M$ is positive definite, every $p \neq 0$ satisfies $K_M(p) > 0$. -/
theorem hmcKineticEnergy_pos_of_ne_zero {M : Matrix ι ι ℝ} (hM : M.PosDef)
    {p : EuclideanSpace ℝ ι} (hp : p ≠ 0) : 0 < hmcKineticEnergy M p := by
  rw [hmcKineticEnergy_def]
  have hp' : p.ofLp ≠ 0 := fun h ↦ hp (WithLp.ofLp_injective 2 h)
  have hdot : 0 < ⟪p, M⁻¹.toEuclideanLin p⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, star_trivial,
      dotProduct_comm]
    exact hM.inv.dotProduct_mulVec_pos hp'
  positivity

/-- When $M$ is positive definite, $K_M(p) \ge 0$ everywhere. -/
theorem hmcKineticEnergy_nonneg {M : Matrix ι ι ℝ} (hM : M.PosDef) (p : EuclideanSpace ℝ ι) :
    0 ≤ hmcKineticEnergy M p := by
  by_cases hp : p = 0
  · rw [hp, hmcKineticEnergy_zero]
  · exact (hmcKineticEnergy_pos_of_ne_zero hM hp).le

/-- When $M$ is positive definite, $K_M(p) = 0 \iff p = 0$. -/
theorem hmcKineticEnergy_eq_zero_iff {M : Matrix ι ι ℝ} (hM : M.PosDef)
    {p : EuclideanSpace ℝ ι} : hmcKineticEnergy M p = 0 ↔ p = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hp ↦ by rw [hp, hmcKineticEnergy_zero]⟩
  by_contra hp; exact (hmcKineticEnergy_pos_of_ne_zero hM hp).ne' h0

/-- For symmetric $M$, $K_M$ has Fréchet derivative $h \mapsto \langle M^{-1} p, h \rangle$ at $p$.
-/
theorem hasFDerivAt_hmcKineticEnergy {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    (p : EuclideanSpace ℝ ι) :
    HasFDerivAt (hmcKineticEnergy M)
      (toDual ℝ (EuclideanSpace ℝ ι) (M⁻¹.toEuclideanLin p)) p := by
  let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := Matrix.toEuclideanCLM (𝕜 := ℝ) M⁻¹
  have hsymm : ∀ x y, ⟪L x, y⟫ = ⟪x, L y⟫ := fun x y ↦ by
    have h1 : M⁻¹.IsHermitian := by simpa using hM.inv
    simpa [L, Matrix.toEuclideanCLM_apply] using (Matrix.isSymmetric_toEuclideanLin_iff.mpr h1) x y
  have hraw : HasFDerivAt (fun q : EuclideanSpace ℝ ι ↦ (1 / 2 : ℝ) * ⟪q, L q⟫)
      ((1 / 2 : ℝ) • ((fderivInnerCLM ℝ (p, L p)).comp ((ContinuousLinearMap.id ℝ _).prod L))) p :=
    ((hasFDerivAt_id p).inner ℝ L.hasFDerivAt).const_mul (1 / 2 : ℝ)
  have hfun : hmcKineticEnergy M = fun q : EuclideanSpace ℝ ι ↦ (1 / 2 : ℝ) * ⟪q, L q⟫ := by
    ext q; simp [hmcKineticEnergy, L, Matrix.toEuclideanCLM_apply]
  rw [hfun]; refine hraw.congr_fderiv ?_; ext h
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
    toDual_apply_apply, smul_eq_mul]
  rw [(hsymm p h).symm, real_inner_comm (L p) h]
  simp only [L, Matrix.toEuclideanCLM_apply]; ring

/-- For symmetric $M$, $K_M$ has gradient $\nabla K_M(p) = M^{-1} p$ at every $p$. -/
theorem hasGradientAt_hmcKineticEnergy {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    (p : EuclideanSpace ℝ ι) :
    HasGradientAt (hmcKineticEnergy M) (M⁻¹.toEuclideanLin p) p :=
  hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_hmcKineticEnergy hM p)

/-- Gradient formula $\nabla K_M(p) = M^{-1} p$ for symmetric $M$. -/
theorem gradient_hmcKineticEnergy {M : Matrix ι ι ℝ} (hM : M.IsSymm) (p : EuclideanSpace ℝ ι) :
    gradient (hmcKineticEnergy M) p = M⁻¹.toEuclideanLin p :=
  (hasGradientAt_hmcKineticEnergy hM p).gradient

/-- Centered multivariate Gaussian log-density
$\ell_{0, M}(p) = -\frac{|\iota|}{2}\log(2\pi) - \frac{1}{2}\log(\det M) - K_M(p)$. -/
noncomputable def hmcGaussianLogDensity (M : Matrix ι ι ℝ) (p : EuclideanSpace ℝ ι) : ℝ :=
  -((Fintype.card ι : ℝ) / 2) * Real.log (2 * Real.pi) -
    (1 / 2 : ℝ) * Real.log M.det - hmcKineticEnergy M p

/-- Definitional unfolding of `ProbabilityTheory.hmcGaussianLogDensity`. -/
theorem hmcGaussianLogDensity_def (M : Matrix ι ι ℝ) (p : EuclideanSpace ℝ ι) :
    hmcGaussianLogDensity M p =
      -((Fintype.card ι : ℝ) / 2) * Real.log (2 * Real.pi) -
        (1 / 2 : ℝ) * Real.log M.det - hmcKineticEnergy M p := rfl

/-- The centered multivariate Gaussian log-density is even in momentum:
$\ell_{0, M}(-p) = \ell_{0, M}(p)$. -/
@[simp, grind =]
theorem hmcGaussianLogDensity_neg (M : Matrix ι ι ℝ) (p : EuclideanSpace ℝ ι) :
    hmcGaussianLogDensity M (-p) = hmcGaussianLogDensity M p := by simp [hmcGaussianLogDensity]

/-- Gaussian log-density difference identity $\ell_{0, M}(p') - \ell_{0, M}(p) = K_M(p) - K_M(p')$.
-/
theorem hmcGaussianLogDensity_sub_hmcGaussianLogDensity (M : Matrix ι ι ℝ)
    (p p' : EuclideanSpace ℝ ι) :
    hmcGaussianLogDensity M p' - hmcGaussianLogDensity M p =
      hmcKineticEnergy M p - hmcKineticEnergy M p' := by
  simp only [hmcGaussianLogDensity_def]; ring

/-- When $\det M > 0$, $\exp(\ell_{0, M}(p)) = \rho_{0, M}(p)$
(`TauCeti.Probability.multivariateGaussianPDFReal 0 M p`). -/
theorem exp_hmcGaussianLogDensity_eq_multivariateGaussianPDFReal {M : Matrix ι ι ℝ}
    (hdet : 0 < M.det) (p : EuclideanSpace ℝ ι) :
    Real.exp (hmcGaussianLogDensity M p) =
      TauCeti.Probability.multivariateGaussianPDFReal 0 M p := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have h1 : Real.exp (-((Fintype.card ι : ℝ) / 2) * Real.log (2 * Real.pi)) =
      (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) := by
    rw [Real.rpow_def_of_pos h2pi]; congr 1; ring
  have h2 : Real.exp (-(1 / 2 : ℝ) * Real.log M.det) = M.det ^ (-(1 : ℝ) / 2) := by
    rw [Real.rpow_def_of_pos hdet]; congr 1; ring
  have hsplit : hmcGaussianLogDensity M p =
      (-((Fintype.card ι : ℝ) / 2) * Real.log (2 * Real.pi)) +
        (-(1 / 2 : ℝ) * Real.log M.det) + (-hmcKineticEnergy M p) := by
    rw [hmcGaussianLogDensity_def]; ring
  rw [hsplit, Real.exp_add, Real.exp_add, h1, h2,
    congrFun (TauCeti.Probability.multivariateGaussianPDFReal_def 0 M) p, sub_zero,
    hmcKineticEnergy_def]
  congr 2; ring

/-- When $\det M > 0$, $\log(\rho_{0, M}(p)) = \ell_{0, M}(p)$. -/
theorem log_multivariateGaussianPDFReal_zero_eq_hmcGaussianLogDensity {M : Matrix ι ι ℝ}
    (hdet : 0 < M.det) (p : EuclideanSpace ℝ ι) :
    Real.log (TauCeti.Probability.multivariateGaussianPDFReal 0 M p) =
      hmcGaussianLogDensity M p := by
  rw [← exp_hmcGaussianLogDensity_eq_multivariateGaussianPDFReal hdet p, Real.log_exp]

/-- Evenness of `TauCeti.Probability.multivariateGaussianPDFReal 0 M`. -/
theorem multivariateGaussianPDFReal_zero_neg (M : Matrix ι ι ℝ) (p : EuclideanSpace ℝ ι) :
    TauCeti.Probability.multivariateGaussianPDFReal 0 M (-p) =
      TauCeti.Probability.multivariateGaussianPDFReal 0 M p := by
  rw [congrFun (TauCeti.Probability.multivariateGaussianPDFReal_def 0 M) (-p),
    congrFun (TauCeti.Probability.multivariateGaussianPDFReal_def 0 M) p]
  simp only [sub_zero, map_neg, inner_neg_left, inner_neg_right, neg_neg]

/-- Evenness of `TauCeti.Probability.multivariateGaussianPDF 0 M`. -/
theorem multivariateGaussianPDF_zero_neg (M : Matrix ι ι ℝ) (p : EuclideanSpace ℝ ι) :
    TauCeti.Probability.multivariateGaussianPDF 0 M (-p) =
      TauCeti.Probability.multivariateGaussianPDF 0 M p := by
  rw [congrFun (TauCeti.Probability.multivariateGaussianPDF_def 0 M) (-p),
    congrFun (TauCeti.Probability.multivariateGaussianPDF_def 0 M) p,
    multivariateGaussianPDFReal_zero_neg]

/-- Infinitesimal energy conservation: for symmetric $M$ and any Hamiltonian trajectory $\gamma$,
$t \mapsto H_{M, U}(\gamma(t))$ has derivative $0$ everywhere. -/
theorem hasDerivAt_separableHamiltonian_of_isHamiltonianTrajectory {M : Matrix ι ι ℝ}
    (hM : M.IsSymm) {U : EuclideanSpace ℝ ι → ℝ}
    {γ : ℝ → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι}
    (hγ : IsHamiltonianTrajectory M U γ) (t : ℝ) :
    HasDerivAt (fun s ↦ separableHamiltonian M U (γ s)) 0 t := by
  have hU0 := ((hγ.differentiableAt t).hasGradientAt.hasFDerivAt.comp_hasDerivAt t
    (hγ.hasDerivAt_fst t))
  rw [toDual_apply_apply] at hU0
  have hU : HasDerivAt (fun s ↦ U (γ s).1)
      ⟪gradient U (γ t).1, M⁻¹.toEuclideanLin (γ t).2⟫ t := hU0
  have hK0 := ((hasFDerivAt_hmcKineticEnergy hM (γ t).2).comp_hasDerivAt t
    (hγ.hasDerivAt_snd t))
  rw [toDual_apply_apply] at hK0
  have hK : HasDerivAt (fun s ↦ hmcKineticEnergy M (γ s).2)
      ⟪M⁻¹.toEuclideanLin (γ t).2, -gradient U (γ t).1⟫ t := hK0
  have hsum : HasDerivAt (fun s ↦ separableHamiltonian M U (γ s))
      (⟪gradient U (γ t).1, M⁻¹.toEuclideanLin (γ t).2⟫ +
        ⟪M⁻¹.toEuclideanLin (γ t).2, -gradient U (γ t).1⟫) t := hU.add hK
  refine hsum.congr_deriv ?_
  rw [inner_neg_right, real_inner_comm (M⁻¹.toEuclideanLin (γ t).2)]; ring

/-- Global energy conservation: $H_{M, U}(\gamma(t)) = H_{M, U}(\gamma(s))$ along any Hamiltonian
trajectory for symmetric $M$. -/
theorem separableHamiltonian_eq_of_isHamiltonianTrajectory {M : Matrix ι ι ℝ}
    (hM : M.IsSymm) {U : EuclideanSpace ℝ ι → ℝ}
    {γ : ℝ → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι}
    (hγ : IsHamiltonianTrajectory M U γ) (t s : ℝ) :
    separableHamiltonian M U (γ t) = separableHamiltonian M U (γ s) := by
  have hd := hasDerivAt_separableHamiltonian_of_isHamiltonianTrajectory hM hγ
  exact is_const_of_deriv_eq_zero (fun r ↦ (hd r).differentiableAt) (fun r ↦ (hd r).deriv) t s

end GeneralIndex

section HarmonicPotential

/-- Isotropic quadratic harmonic potential $U_{\mathrm{harm}}(\theta) = \frac{1}{2}\|\theta\|^2$. -/
noncomputable def hmcHarmonicPotential {ι : Type*} [Fintype ι] (θ : EuclideanSpace ℝ ι) : ℝ :=
  (1 / 2 : ℝ) * ‖θ‖ ^ 2

/-- Definitional unfolding of `ProbabilityTheory.hmcHarmonicPotential`. -/
theorem hmcHarmonicPotential_def {ι : Type*} [Fintype ι] (θ : EuclideanSpace ℝ ι) :
    hmcHarmonicPotential θ = (1 / 2 : ℝ) * ‖θ‖ ^ 2 := rfl

/-- The isotropic harmonic potential coincides with the unit-mass kinetic energy $K_I(\theta)$. -/
theorem hmcHarmonicPotential_eq_hmcKineticEnergy_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (θ : EuclideanSpace ℝ ι) :
    hmcHarmonicPotential θ = hmcKineticEnergy (1 : Matrix ι ι ℝ) θ := (hmcKineticEnergy_one θ).symm

/-- $\nabla U_{\mathrm{harm}}(\theta) = \theta$ at every $\theta \in \ell^2(\iota)$. -/
theorem hasGradientAt_hmcHarmonicPotential {ι : Type*} [Fintype ι] (θ : EuclideanSpace ℝ ι) :
    HasGradientAt hmcHarmonicPotential θ θ := by
  classical
  have heq : (hmcHarmonicPotential : EuclideanSpace ℝ ι → ℝ) =
      hmcKineticEnergy (1 : Matrix ι ι ℝ) := funext hmcHarmonicPotential_eq_hmcKineticEnergy_one
  rw [heq]
  have hg := hasGradientAt_hmcKineticEnergy Matrix.isSymm_one θ
  rwa [inv_one, Matrix.toLpLin_one, LinearMap.id_apply] at hg

/-- The isotropic harmonic potential is Fréchet differentiable everywhere on $\ell^2(\iota)$. -/
@[simp]
theorem differentiableAt_hmcHarmonicPotential {ι : Type*} [Fintype ι] (θ : EuclideanSpace ℝ ι) :
    DifferentiableAt ℝ hmcHarmonicPotential θ :=
  (hasGradientAt_hmcHarmonicPotential θ).differentiableAt

/-- Explicit gradient $\nabla U_{\mathrm{harm}}(\theta) = \theta$ of the isotropic harmonic
potential. -/
@[simp]
theorem gradient_hmcHarmonicPotential {ι : Type*} [Fintype ι] (θ : EuclideanSpace ℝ ι) :
    gradient hmcHarmonicPotential θ = θ := (hasGradientAt_hmcHarmonicPotential θ).gradient

end HarmonicPotential

section PlanarHarmonicWitnesses

/-- Planar harmonic-oscillator curve $\gamma_+(t) = ((\cos t, \sin t), (-\sin t, \cos t))$. -/
noncomputable def planarHarmonicTrajectoryPos (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  (Real.cos t • EuclideanSpace.single 0 1 + Real.sin t • EuclideanSpace.single 1 1,
   (-Real.sin t) • EuclideanSpace.single 0 1 + Real.cos t • EuclideanSpace.single 1 1)

/-- Reversed-momentum planar curve $\gamma_-(t) = ((\cos t, \sin t), (\sin t, -\cos t))$. -/
noncomputable def planarHarmonicTrajectoryNeg (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  (Real.cos t • EuclideanSpace.single 0 1 + Real.sin t • EuclideanSpace.single 1 1,
   Real.sin t • EuclideanSpace.single 0 1 + (-Real.cos t) • EuclideanSpace.single 1 1)

/-- `ProbabilityTheory.planarHarmonicTrajectoryPos` satisfies Hamilton's equations for
`(1, hmcHarmonicPotential)` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isHamiltonianTrajectory_planarHarmonicTrajectoryPos :
    IsHamiltonianTrajectory (1 : Matrix (Fin 2) (Fin 2) ℝ)
      hmcHarmonicPotential planarHarmonicTrajectoryPos := by
  intro t
  refine ⟨differentiableAt_hmcHarmonicPotential _, ?_, ?_⟩
  · have hd1 : HasDerivAt (fun s ↦ (planarHarmonicTrajectoryPos s).1)
        ((-Real.sin t) • EuclideanSpace.single 0 1 +
          Real.cos t • EuclideanSpace.single 1 1) t :=
      ((Real.hasDerivAt_cos t).smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add
        ((Real.hasDerivAt_sin t).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
    refine hd1.congr_deriv ?_
    rw [inv_one, Matrix.toLpLin_one, LinearMap.id_apply, planarHarmonicTrajectoryPos]
  · have hd2 : HasDerivAt (fun s ↦ (planarHarmonicTrajectoryPos s).2)
        ((-Real.cos t) • EuclideanSpace.single 0 1 +
          (-Real.sin t) • EuclideanSpace.single 1 1) t :=
      ((Real.hasDerivAt_sin t).neg.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add
        ((Real.hasDerivAt_cos t).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
    refine hd2.congr_deriv ?_
    rw [gradient_hmcHarmonicPotential, planarHarmonicTrajectoryPos]
    simp [neg_add_rev, neg_smul, add_comm]

/-- Non-constancy of `ProbabilityTheory.planarHarmonicTrajectoryPos`:
$\gamma_+(0) \neq \gamma_+(\pi / 2)$. -/
theorem planarHarmonicTrajectoryPos_zero_ne_pi_div_two :
    planarHarmonicTrajectoryPos 0 ≠ planarHarmonicTrajectoryPos (Real.pi / 2) := by
  intro h; have h0 := congrArg (fun z ↦ z.1 0) h; simp [planarHarmonicTrajectoryPos] at h0

/-- `ProbabilityTheory.planarHarmonicTrajectoryNeg` is not a Hamiltonian trajectory for
`(1, hmcHarmonicPotential)` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem not_isHamiltonianTrajectory_planarHarmonicTrajectoryNeg :
    ¬ IsHamiltonianTrajectory (1 : Matrix (Fin 2) (Fin 2) ℝ)
      hmcHarmonicPotential planarHarmonicTrajectoryNeg := by
  intro hγ
  have h1 := hγ.hasDerivAt_fst 0
  rw [inv_one, Matrix.toLpLin_one, LinearMap.id_apply] at h1
  have h2 : HasDerivAt (fun s ↦ (planarHarmonicTrajectoryNeg s).1)
      ((-Real.sin 0) • EuclideanSpace.single 0 1 + Real.cos 0 • EuclideanSpace.single 1 1) 0 :=
    ((Real.hasDerivAt_cos 0).smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add
      ((Real.hasDerivAt_sin 0).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
  have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) (h1.unique h2)
  simp [planarHarmonicTrajectoryNeg] at hcoord; linarith

/-- Non-vacuity witness for `ProbabilityTheory.IsHamiltonianTrajectory` on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_isHamiltonianTrajectory_fin_two :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
      IsHamiltonianTrajectory (1 : Matrix (Fin 2) (Fin 2) ℝ) hmcHarmonicPotential γ ∧
        γ 0 ≠ γ (Real.pi / 2) :=
  ⟨planarHarmonicTrajectoryPos, isHamiltonianTrajectory_planarHarmonicTrajectoryPos,
    planarHarmonicTrajectoryPos_zero_ne_pi_div_two⟩

/-- Non-tautology witness for `ProbabilityTheory.IsHamiltonianTrajectory` on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_not_isHamiltonianTrajectory_fin_two :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
      ¬ IsHamiltonianTrajectory (1 : Matrix (Fin 2) (Fin 2) ℝ) hmcHarmonicPotential γ :=
  ⟨planarHarmonicTrajectoryNeg, not_isHamiltonianTrajectory_planarHarmonicTrajectoryNeg⟩

end PlanarHarmonicWitnesses

end ProbabilityTheory
