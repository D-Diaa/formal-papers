/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.MoralesRamisIntegrability.KimuraTable
public import PaperLib.Dynamics.MoralesRamisIntegrability.LiouvilleIntegrability
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.NumberTheory.Real.Irrational

import PaperLib.Dynamics.MoralesRamisIntegrability.IsoscelesThreeBody
import PaperLib.Dynamics.MoralesRamisIntegrability.YoshidaPotential
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Harmonic Oscillator, Planar Kepler Problem, and Morales–Ramis Sharpness Witnesses

Base-case models and hypothesis-sharpness counterexamples for the Morales–Ramis–Simó homogeneous
potential integrability theorem, proved unconditionally under standard Lean axioms:

1. **2D Harmonic Oscillator ($k = 2$)**: `PaperLib.Dynamics.harmonicPotential` is globally
   analytic, degree-$2$ homogeneous, and unconditionally meromorphically integrable on every open
   $\Omega \subseteq \mathbb{C}^2$, with Darboux point $e_0 = (1, 0)$ and Yoshida coefficients
   $1, \omega \in \mathrm{MR}(2)$; $\omega = \sqrt{2}$ and $\omega = -2$ witness sharpness of
   $k \ne 2$ for the irrationality and Shibayama corollaries.
2. **Complexified Planar Kepler Problem ($k = -1$)**: `PaperLib.Dynamics.keplerPotential` on
   `PaperLib.Dynamics.keplerCone` agrees with $-(q_0^2 + q_1^2)^{-1/2}$ on
   $(0, \infty) \times \mathbb{R}$, is unconditionally meromorphically integrable via angular
   momentum $L = q_0 p_1 - q_1 p_0$, and has Yoshida spectrum $\{1, -2\} \subseteq \mathrm{MR}(-1)$
   at every Darboux point.
3. **Hypothesis-Sharpness Counterexamples**: `PaperLib.Dynamics.inhomogeneousQuarticPotential`
   shows homogeneity cannot be dropped; `yoshidaQuarticPotential 2` ($k = 4$) and
   `isoscelesThreeBodyPotential 1` ($k = -1$) show integrability cannot be dropped.

## Main definitions

* `PaperLib.Dynamics.harmonicPotential`: 2D anisotropic harmonic oscillator potential
  `U_ω(q₀, q₁) = (1 / 2) * (q₀ ^ 2 + ω * q₁ ^ 2)`.
* `PaperLib.Dynamics.keplerAspectTerm`, `PaperLib.Dynamics.keplerCone`,
  `PaperLib.Dynamics.keplerPotential`: complexified planar Kepler aspect ratio, slit-plane scaling
  cone, and principal-branch gravitational potential.
* `PaperLib.Dynamics.inhomogeneousQuarticPotential`: decoupled inhomogeneous quartic–quadratic
  potential `(1 / 4) * q₀ ^ 4 + q₁ ^ 2`.

## Main results

* `PaperLib.Dynamics.isMeromorphicallyIntegrable_harmonicPotential`,
  `PaperLib.Dynamics.inMoralesRamisTable_of_isDarbouxPoint_harmonicPotential`,
  `PaperLib.Dynamics.exists_baseCase_harmonicPotential`: unconditional integrability, Darboux
  point, Yoshida spectrum, and Morales–Ramis base case at degree `k = 2`.
* `PaperLib.Dynamics.keplerPotential_real_eq`,
  `PaperLib.Dynamics.isMeromorphicallyIntegrable_keplerPotential`,
  `PaperLib.Dynamics.eq_one_or_neg_two_of_isDarbouxPoint_keplerPotential`,
  `PaperLib.Dynamics.inMoralesRamisTable_of_isDarbouxPoint_keplerPotential`,
  `PaperLib.Dynamics.exists_baseCase_keplerPotential`: real-slice agreement, angular-momentum
  Liouville integrability, complete Yoshida spectrum `{1, -2}`, and degree `-1` base case for the
  planar Kepler problem.
* `PaperLib.Dynamics.exists_sharpness_harmonic_irrational`,
  `PaperLib.Dynamics.exists_sharpness_harmonic_shibayama`,
  `PaperLib.Dynamics.exists_sharpness_not_homogeneous`,
  `PaperLib.Dynamics.exists_sharpness_not_integrable_yoshida`,
  `PaperLib.Dynamics.exists_sharpness_not_integrable_isosceles`: sharpness counterexamples for
  `k ≠ 2`, homogeneity, and Liouville integrability.

## References

* H. Yoshida, *A criterion for the non-existence of an additional integral in Hamiltonian systems
  with a homogeneous potential* (1987), Physica D: Nonlinear Phenomena 29(1-2), 128-142, Sections
  2–4, doi:10.1016/0167-2789(87)90050-9.
* J. J. Morales-Ruiz and J.-P. Ramis, *A note on the non-integrability of some Hamiltonian systems
  with a homogeneous potential* (2001), Methods and Applications of Analysis 8(1), 113-120, Section
  2, Theorem 1, doi:10.4310/maa.2001.v8.n1.a4.
* V. I. Arnold, *Mathematical Methods of Classical Mechanics* (1989), Graduate Texts in Mathematics
  60, Chapter 10, Sections 49–50, ISBN 0-387-96890-3.
* J. J. Morales-Ruiz, *Differential Galois Theory and Non-Integrability of Hamiltonian Systems*
  (1999), Progress in Mathematics 179, Chapters 4–5, ISBN 3-7643-6078-X.

## Tags

Hamiltonian system, Morales–Ramis theory, harmonic oscillator, Kepler problem, Yoshida coefficient
-/

public section

open Dynamics

namespace PaperLib.Dynamics

section CoordinateHelpers

private noncomputable def exCoordProj (i : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ :=
  ContinuousLinearMap.proj (R := ℂ) i

private noncomputable def exMomProj (i : Fin 2) : (Fin 2 → ℂ) × (Fin 2 → ℂ) →L[ℂ] ℂ :=
  (exCoordProj i).comp (ContinuousLinearMap.fst ℂ (Fin 2 → ℂ) (Fin 2 → ℂ))

private noncomputable def exPosProj (i : Fin 2) : (Fin 2 → ℂ) × (Fin 2 → ℂ) →L[ℂ] ℂ :=
  (exCoordProj i).comp (ContinuousLinearMap.snd ℂ (Fin 2 → ℂ) (Fin 2 → ℂ))

@[simp] private lemma exCoordProj_apply (i : Fin 2) (v : Fin 2 → ℂ) : exCoordProj i v = v i := rfl

@[simp] private lemma exMomProj_apply (i : Fin 2) (z : (Fin 2 → ℂ) × (Fin 2 → ℂ)) :
    exMomProj i z = z.1 i := rfl

@[simp] private lemma exPosProj_apply (i : Fin 2) (z : (Fin 2 → ℂ) × (Fin 2 → ℂ)) :
    exPosProj i z = z.2 i := rfl

private lemma ex_single_ne_zero (i : Fin 2) : (Pi.single i 1 : Fin 2 → ℂ) ≠ 0 := fun h ↦ by
  have hi : (Pi.single i 1 : Fin 2 → ℂ) i = 0 := congr_fun h i; simp at hi

private lemma ex_hasFDerivAt_coord {f : (Fin 2 → ℂ) → ℂ} {L : (Fin 2 → ℂ) →L[ℂ] ℂ}
    {a0 a1 : ℂ} {c : Fin 2 → ℂ} (hL : HasFDerivAt f L c) (hval : ∀ v, L v = a0 * v 0 + a1 * v 1) :
    HasFDerivAt f (a0 • exCoordProj 0 + a1 • exCoordProj 1) c :=
  (ContinuousLinearMap.ext fun v ↦ by
    rw [hval v]; simp only [add_apply, smul_apply, exCoordProj_apply, smul_eq_mul] :
      L = a0 • exCoordProj 0 + a1 • exCoordProj 1) ▸ hL

private lemma ex_hasFDerivAt_phase {F : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ}
    {L : (Fin 2 → ℂ) × (Fin 2 → ℂ) →L[ℂ] ℂ} {fp0 fp1 fq0 fq1 : ℂ}
    {z : (Fin 2 → ℂ) × (Fin 2 → ℂ)} (hL : HasFDerivAt F L z)
    (hval : ∀ v, L v = fp0 * v.1 0 + fp1 * v.1 1 + fq0 * v.2 0 + fq1 * v.2 1) :
    HasFDerivAt F
      (fp0 • exMomProj 0 + fp1 • exMomProj 1 + fq0 • exPosProj 0 + fq1 • exPosProj 1) z :=
  (ContinuousLinearMap.ext fun v ↦ by
    rw [hval v]; simp only [add_apply, smul_apply, exMomProj_apply, exPosProj_apply, smul_eq_mul] :
      L = fp0 • exMomProj 0 + fp1 • exMomProj 1 + fq0 • exPosProj 0 + fq1 • exPosProj 1) ▸ hL

private lemma isMeromorphicallyIntegrable_decoupled {U : (Fin 2 → ℂ) → ℂ}
    {U₀ U₁ dU₀ dU₁ : ℂ → ℂ} {Ω : Set (Fin 2 → ℂ)} (hΩ : IsOpen Ω)
    (hU : ∀ q, U q = U₀ (q 0) + U₁ (q 1))
    (hU₀_an : AnalyticOnNhd ℂ U₀ Set.univ) (hU₁_an : AnalyticOnNhd ℂ U₁ Set.univ)
    (hd₀ : ∀ x, HasDerivAt U₀ (dU₀ x) x) (hd₁ : ∀ x, HasDerivAt U₁ (dU₁ x) x) :
    IsMeromorphicallyIntegrable U Ω := by
  -- Step 1: define the second-mode energy F and establish global analyticity of H and F.
  let F : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ :=
    fun z ↦ (2 : ℂ)⁻¹ * exMomProj 1 z ^ 2 + U₁ (exPosProj 1 z)
  have hH_eq : naturalHamiltonian U = fun z ↦
      (2 : ℂ)⁻¹ * (exMomProj 0 z ^ 2 + exMomProj 1 z ^ 2) +
        (U₀ (exPosProj 0 z) + U₁ (exPosProj 1 z)) := by
    ext z; rw [naturalHamiltonian_apply, complexKineticEnergy_apply, Fin.sum_univ_two, hU]; rfl
  have hH_an : AnalyticOnNhd ℂ (naturalHamiltonian U) Set.univ := by
    rw [hH_eq]
    exact fun z ↦ imp_intro <|
      (analyticAt_const.mul ((((exMomProj 0).analyticAt z).pow 2).add
        (((exMomProj 1).analyticAt z).pow 2))).add
      (((hU₀_an (exPosProj 0 z) trivial).comp ((exPosProj 0).analyticAt z)).add
        ((hU₁_an (exPosProj 1 z) trivial).comp ((exPosProj 1).analyticAt z)))
  have hF_an : AnalyticOnNhd ℂ F Set.univ := fun z ↦ imp_intro <|
    (analyticAt_const.mul (((exMomProj 1).analyticAt z).pow 2)).add
      ((hU₁_an (exPosProj 1 z) trivial).comp ((exPosProj 1).analyticAt z))
  -- Step 2: compute the Fréchet derivatives of H and F.
  have hH_fd : ∀ z : (Fin 2 → ℂ) × (Fin 2 → ℂ), HasFDerivAt (naturalHamiltonian U)
      (z.1 0 • exMomProj 0 + z.1 1 • exMomProj 1 +
        dU₀ (z.2 0) • exPosProj 0 + dU₁ (z.2 1) • exPosProj 1) z := fun z ↦ by
    rw [hH_eq]
    refine ex_hasFDerivAt_phase
      ((HasFDerivAt.const_mul (HasFDerivAt.add (((exMomProj 0).hasFDerivAt (x := z)).pow 2)
        (((exMomProj 1).hasFDerivAt (x := z)).pow 2)) (2 : ℂ)⁻¹).add
      (((hd₀ (z.2 0)).comp_hasFDerivAt z ((exPosProj 0).hasFDerivAt (x := z))).add
        ((hd₁ (z.2 1)).comp_hasFDerivAt z ((exPosProj 1).hasFDerivAt (x := z))))) fun v ↦ by
      simp only [add_apply, smul_apply, exMomProj_apply, exPosProj_apply, smul_eq_mul]; ring
  have hF_fd : ∀ z : (Fin 2 → ℂ) × (Fin 2 → ℂ), HasFDerivAt F
      ((0 : ℂ) • exMomProj 0 + z.1 1 • exMomProj 1 +
        (0 : ℂ) • exPosProj 0 + dU₁ (z.2 1) • exPosProj 1) z := fun z ↦
    ex_hasFDerivAt_phase
      ((HasFDerivAt.const_mul (((exMomProj 1).hasFDerivAt (x := z)).pow 2) (2 : ℂ)⁻¹).add
        ((hd₁ (z.2 1)).comp_hasFDerivAt z ((exPosProj 1).hasFDerivAt (x := z)))) fun v ↦ by
      simp only [add_apply, smul_apply, exMomProj_apply, exPosProj_apply, smul_eq_mul]; ring
  -- Step 3: verify vanishing Poisson bracket and nonvanishing momentum Jacobian at ((1, 1), 0).
  let z₀ : (Fin 2 → ℂ) × (Fin 2 → ℂ) := (Function.const (Fin 2) 1, 0)
  exact isMeromorphicallyIntegrable_of_momentumJacobian_ne_zero (F := F) hΩ hH_an hF_an
    (fun z ↦ by
      rw [complexPoissonBracket_apply, Fin.sum_univ_two, (hF_fd z).fderiv, (hH_fd z).fderiv]
      simp; ring)
    (z₀ := z₀) (by rw [(hH_fd z₀).fderiv, (hF_fd z₀).fderiv]; simp [z₀])

end CoordinateHelpers

section HarmonicOscillator

/-- Complex 2D anisotropic harmonic oscillator potential
$U_\omega(q_0, q_1) = \frac{1}{2}(q_0^2 + \omega q_1^2)$ (isotropic at $\omega = 1$). -/
@[expose] noncomputable def harmonicPotential (ω : ℂ) (q : Fin 2 → ℂ) : ℂ :=
  (2 : ℂ)⁻¹ * (q 0 ^ 2 + ω * q 1 ^ 2)

/-- Definitional equality for `harmonicPotential`. -/
lemma harmonicPotential_def (ω : ℂ) :
    harmonicPotential ω = fun q ↦ (2 : ℂ)⁻¹ * (q 0 ^ 2 + ω * q 1 ^ 2) := rfl

/-- Evaluation formula for `harmonicPotential`. -/
lemma harmonicPotential_apply (ω : ℂ) (q : Fin 2 → ℂ) :
    harmonicPotential ω q = (2 : ℂ)⁻¹ * (q 0 ^ 2 + ω * q 1 ^ 2) := rfl

/-- `harmonicPotential ω` is complex-homogeneous of degree $2$ on every $\Omega$. -/
theorem isComplexHomogeneousOn_harmonicPotential (ω : ℂ) (Ω : Set (Fin 2 → ℂ)) :
    IsComplexHomogeneousOn 2 (harmonicPotential ω) Ω := by
  rw [isComplexHomogeneousOn_iff]
  refine fun ζ ↦ imp_intro fun q ↦ imp_intro ?_
  simp only [harmonicPotential_apply, Pi.smul_apply, smul_eq_mul, zpow_two]; ring

private lemma analyticAt_harmonicPotential (ω : ℂ) (q : Fin 2 → ℂ) :
    AnalyticAt ℂ (harmonicPotential ω) q :=
  analyticAt_const.mul ((((exCoordProj 0).analyticAt q).pow 2).add
    (analyticAt_const.mul (((exCoordProj 1).analyticAt q).pow 2)))

/-- `harmonicPotential ω` is complex-analytic on neighborhoods of every $\Omega$. -/
theorem analyticOnNhd_harmonicPotential (ω : ℂ) (Ω : Set (Fin 2 → ℂ)) :
    AnalyticOnNhd ℂ (harmonicPotential ω) Ω := fun q ↦ imp_intro (analyticAt_harmonicPotential ω q)

private noncomputable def harmonicFDeriv (ω : ℂ) (q : Fin 2 → ℂ) : (Fin 2 → ℂ) →L[ℂ] ℂ :=
  q 0 • exCoordProj 0 + (ω * q 1) • exCoordProj 1

private lemma fderiv_harmonicPotential_eq (ω : ℂ) :
    fderiv ℂ (harmonicPotential ω) = harmonicFDeriv ω := by
  ext q v
  rw [(ex_hasFDerivAt_coord (f := harmonicPotential ω) (a0 := q 0) (a1 := ω * q 1)
    (HasFDerivAt.const_mul (HasFDerivAt.add ((exCoordProj 0).hasFDerivAt.pow 2)
      (HasFDerivAt.const_mul ((exCoordProj 1).hasFDerivAt.pow 2) ω)) (2 : ℂ)⁻¹)
    fun w ↦ by simp only [add_apply, smul_apply, exCoordProj_apply, smul_eq_mul]; ring).fderiv]; rfl

private lemma hasFDerivAt_harmonicFDeriv (ω : ℂ) (c : Fin 2 → ℂ) :
    HasFDerivAt (harmonicFDeriv ω)
      (ContinuousLinearMap.smulRight (exCoordProj 0) (exCoordProj 0) +
        ContinuousLinearMap.smulRight (ω • exCoordProj 1) (exCoordProj 1)) c :=
  HasFDerivAt.add (HasFDerivAt.smul_const (exCoordProj 0).hasFDerivAt (exCoordProj 0))
    (HasFDerivAt.smul_const (HasFDerivAt.const_mul (exCoordProj 1).hasFDerivAt ω) (exCoordProj 1))

/-- First coordinate $\nabla U_\omega(c)_0 = c_0$ of the complex gradient. -/
theorem complexGrad_harmonicPotential_apply_zero (ω : ℂ) (c : Fin 2 → ℂ) :
    complexGrad (harmonicPotential ω) c 0 = c 0 := by
  rw [complexGrad_apply, fderiv_harmonicPotential_eq]; simp [harmonicFDeriv]

/-- Second coordinate $\nabla U_\omega(c)_1 = \omega c_1$ of the complex gradient. -/
theorem complexGrad_harmonicPotential_apply_one (ω : ℂ) (c : Fin 2 → ℂ) :
    complexGrad (harmonicPotential ω) c 1 = ω * c 1 := by
  rw [complexGrad_apply, fderiv_harmonicPotential_eq]; simp [harmonicFDeriv]

/-- First coordinate $\bigl(D^2 U_\omega(c)(v)\bigr)_0 = v_0$ of the complex Hessian. -/
theorem complexHessian_harmonicPotential_apply_zero (ω : ℂ) (c v : Fin 2 → ℂ) :
    complexHessian (harmonicPotential ω) c v 0 = v 0 := by
  rw [complexHessian_apply, fderiv_harmonicPotential_eq, (hasFDerivAt_harmonicFDeriv ω c).fderiv]
  simp

/-- Second coordinate $\bigl(D^2 U_\omega(c)(v)\bigr)_1 = \omega v_1$ of the complex Hessian. -/
theorem complexHessian_harmonicPotential_apply_one (ω : ℂ) (c v : Fin 2 → ℂ) :
    complexHessian (harmonicPotential ω) c v 1 = ω * v 1 := by
  rw [complexHessian_apply, fderiv_harmonicPotential_eq, (hasFDerivAt_harmonicFDeriv ω c).fderiv]
  simp [smul_eq_mul]

/-- $e_0 = (1, 0)$ is a complex Darboux point of `harmonicPotential ω` on
$\mathbb{C}^2 \setminus \{0\}$. -/
theorem isDarbouxPoint_harmonicPotential_axis (ω : ℂ) :
    IsDarbouxPoint (harmonicPotential ω) {q : Fin 2 → ℂ | q ≠ 0} (Pi.single 0 1) := by
  rw [isDarbouxPoint_iff]
  refine ⟨ex_single_ne_zero 0, ex_single_ne_zero 0,
    analyticAt_harmonicPotential ω (Pi.single 0 1), ?_⟩
  ext i; fin_cases i
  · rw [Fin.zero_eta, complexGrad_harmonicPotential_apply_zero]
  · rw [Fin.mk_one, complexGrad_harmonicPotential_apply_one]; simp

/-- At $e_0 = (1, 0)$, $\omega$ is a Yoshida coefficient of `harmonicPotential ω`. -/
theorem isYoshidaCoefficient_harmonicPotential_axis (ω : ℂ) :
    IsYoshidaCoefficient (harmonicPotential ω) (Pi.single 0 1) ω := by
  rw [isYoshidaCoefficient_iff]
  refine Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr ?_,
    ex_single_ne_zero 1⟩
  ext i; fin_cases i
  · rw [Fin.zero_eta, complexHessian_harmonicPotential_apply_zero]; simp
  · rw [Fin.mk_one, complexHessian_harmonicPotential_apply_one]; simp

/-- At $e_0 = (1, 0)$, the radial eigenvalue $1$ is a Yoshida coefficient of
`harmonicPotential ω`. -/
theorem isYoshidaCoefficient_harmonicPotential_axis_one (ω : ℂ) :
    IsYoshidaCoefficient (harmonicPotential ω) (Pi.single 0 1) 1 := by
  have hrad := isYoshidaCoefficient_radial_of_isDarbouxPoint isOpenScalingCone_puncturedPlane
    (isComplexHomogeneousOn_harmonicPotential ω {q : Fin 2 → ℂ | q ≠ 0})
    (analyticOnNhd_harmonicPotential ω {q : Fin 2 → ℂ | q ≠ 0})
    (isDarbouxPoint_harmonicPotential_axis ω)
  rw [show (((2 : ℤ) : ℂ) - 1) = 1 by norm_num] at hrad; exact hrad

/-- **Unconditional Meromorphic Liouville Integrability of the 2D Harmonic Oscillator**:
`harmonicPotential ω` is meromorphically integrable on every open $\Omega \subseteq \mathbb{C}^2$
via the decoupled second-mode energy $F_1(p, q) = \frac{1}{2}(p_1^2 + \omega q_1^2)$. -/
theorem isMeromorphicallyIntegrable_harmonicPotential (ω : ℂ) {Ω : Set (Fin 2 → ℂ)}
    (hΩ : IsOpen Ω) :
    IsMeromorphicallyIntegrable (harmonicPotential ω) Ω :=
  isMeromorphicallyIntegrable_decoupled hΩ
    (U₀ := fun x ↦ (2 : ℂ)⁻¹ * x ^ 2) (U₁ := fun x ↦ (2 : ℂ)⁻¹ * (ω * x ^ 2))
    (dU₀ := fun x ↦ x) (dU₁ := fun x ↦ ω * x)
    (fun q ↦ by rw [harmonicPotential_apply]; ring)
    (fun x ↦ imp_intro (analyticAt_const.mul (analyticAt_id.pow 2)))
    (fun x ↦ imp_intro (analyticAt_const.mul (analyticAt_const.mul (analyticAt_id.pow 2))))
    (fun x ↦ (((hasDerivAt_id x).pow 2).const_mul (2 : ℂ)⁻¹).congr_deriv (by simp))
    (fun x ↦ ((((hasDerivAt_id x).pow 2).const_mul ω).const_mul (2 : ℂ)⁻¹).congr_deriv
      (by simp; ring))

/-- At every Darboux point of `harmonicPotential ω` on any set `Ω`, every Yoshida coefficient lies
unconditionally in `InMoralesRamisTable 2`. -/
theorem inMoralesRamisTable_of_isDarbouxPoint_harmonicPotential {ω : ℂ} {Ω : Set (Fin 2 → ℂ)}
    {c : Fin 2 → ℂ} {lam : ℂ} (_hdarb : IsDarbouxPoint (harmonicPotential ω) Ω c)
    (_hyosh : IsYoshidaCoefficient (harmonicPotential ω) c lam) : InMoralesRamisTable 2 lam :=
  inMoralesRamisTable_two lam

/-- **Harmonic Oscillator Base Case ($k = 2$)**: `harmonicPotential ω` satisfies all hypotheses of
the Morales–Ramis–Simó theorem at $k = 2$ with $\omega \in \mathrm{MR}(2)$. -/
theorem exists_baseCase_harmonicPotential (ω : ℂ) :
    ∃ c : Fin 2 → ℂ, IsOpenScalingCone {q : Fin 2 → ℂ | q ≠ 0} ∧
      IsComplexHomogeneousOn 2 (harmonicPotential ω) {q : Fin 2 → ℂ | q ≠ 0} ∧
      AnalyticOnNhd ℂ (harmonicPotential ω) {q : Fin 2 → ℂ | q ≠ 0} ∧
      IsMeromorphicallyIntegrable (harmonicPotential ω) {q : Fin 2 → ℂ | q ≠ 0} ∧
      IsDarbouxPoint (harmonicPotential ω) {q : Fin 2 → ℂ | q ≠ 0} c ∧
      IsYoshidaCoefficient (harmonicPotential ω) c ω ∧ InMoralesRamisTable 2 ω :=
  ⟨Pi.single 0 1, isOpenScalingCone_puncturedPlane,
    isComplexHomogeneousOn_harmonicPotential ω {q : Fin 2 → ℂ | q ≠ 0},
    analyticOnNhd_harmonicPotential ω {q : Fin 2 → ℂ | q ≠ 0},
    isMeromorphicallyIntegrable_harmonicPotential ω isOpenScalingCone_puncturedPlane.isOpen,
    isDarbouxPoint_harmonicPotential_axis ω, isYoshidaCoefficient_harmonicPotential_axis ω,
    inMoralesRamisTable_two ω⟩

/-- **Sharpness of $k \ne 2$ for the Irrationality Obstruction**: `harmonicPotential (√2)` is
integrable at $k = 2$ with irrational real Yoshida coefficient $\sqrt{2}$. -/
theorem exists_sharpness_harmonic_irrational :
    ∃ (U : (Fin 2 → ℂ) → ℂ) (Ω : Set (Fin 2 → ℂ)) (c : Fin 2 → ℂ) (lam : ℝ),
      IsOpenScalingCone Ω ∧ IsComplexHomogeneousOn 2 U Ω ∧ AnalyticOnNhd ℂ U Ω ∧
        IsMeromorphicallyIntegrable U Ω ∧ IsDarbouxPoint U Ω c ∧
        IsYoshidaCoefficient U c (lam : ℂ) ∧ Irrational lam :=
  ⟨harmonicPotential (Real.sqrt 2 : ℂ), {q : Fin 2 → ℂ | q ≠ 0}, Pi.single 0 1, Real.sqrt 2,
    isOpenScalingCone_puncturedPlane,
    isComplexHomogeneousOn_harmonicPotential (Real.sqrt 2 : ℂ) {q : Fin 2 → ℂ | q ≠ 0},
    analyticOnNhd_harmonicPotential (Real.sqrt 2 : ℂ) {q : Fin 2 → ℂ | q ≠ 0},
    isMeromorphicallyIntegrable_harmonicPotential (Real.sqrt 2 : ℂ)
      isOpenScalingCone_puncturedPlane.isOpen,
    isDarbouxPoint_harmonicPotential_axis (Real.sqrt 2 : ℂ),
    isYoshidaCoefficient_harmonicPotential_axis (Real.sqrt 2 : ℂ), irrational_sqrt_two⟩

/-- **Sharpness of $k \ne 2$ for Shibayama's Bound**: `harmonicPotential (-2)` is integrable at
$k = 2$ with real Yoshida coefficient $-2$ violating Shibayama's inequality. -/
theorem exists_sharpness_harmonic_shibayama :
    ∃ (U : (Fin 2 → ℂ) → ℂ) (Ω : Set (Fin 2 → ℂ)) (c : Fin 2 → ℂ) (lam : ℝ),
      IsOpenScalingCone Ω ∧ IsComplexHomogeneousOn 2 U Ω ∧ AnalyticOnNhd ℂ U Ω ∧
        IsMeromorphicallyIntegrable U Ω ∧ IsDarbouxPoint U Ω c ∧
        IsYoshidaCoefficient U c (lam : ℂ) ∧
        (lam - 1) * (2 : ℝ) < -(1 / 8 : ℝ) * ((2 : ℝ) + 2) ^ 2 :=
  ⟨harmonicPotential (-2 : ℂ), {q : Fin 2 → ℂ | q ≠ 0}, Pi.single 0 1, (-2 : ℝ),
    isOpenScalingCone_puncturedPlane,
    isComplexHomogeneousOn_harmonicPotential (-2 : ℂ) {q : Fin 2 → ℂ | q ≠ 0},
    analyticOnNhd_harmonicPotential (-2 : ℂ) {q : Fin 2 → ℂ | q ≠ 0},
    isMeromorphicallyIntegrable_harmonicPotential (-2 : ℂ) isOpenScalingCone_puncturedPlane.isOpen,
    isDarbouxPoint_harmonicPotential_axis (-2 : ℂ),
    by simpa using isYoshidaCoefficient_harmonicPotential_axis (-2 : ℂ), by norm_num⟩

end HarmonicOscillator

section PlanarKepler

open scoped Topology

/-- The complexified Kepler aspect-ratio expression $w(q_0, q_1) = (q_0^2 + q_1^2) / q_0^2$. -/
@[expose] noncomputable def keplerAspectTerm (q : Fin 2 → ℂ) : ℂ := (q 0 ^ 2 + q 1 ^ 2) / q 0 ^ 2

/-- Definitional equality for `keplerAspectTerm`. -/
lemma keplerAspectTerm_def : keplerAspectTerm = fun q ↦ (q 0 ^ 2 + q 1 ^ 2) / q 0 ^ 2 := rfl

/-- Evaluation formula for `keplerAspectTerm`. -/
lemma keplerAspectTerm_apply (q : Fin 2 → ℂ) :
    keplerAspectTerm q = (q 0 ^ 2 + q 1 ^ 2) / q 0 ^ 2 := rfl

/-- Complexified planar Kepler slit-plane cone
$\Omega_{\mathrm{Kep}} = \{q \in \mathbb{C}^2 \mid q_0 \ne 0 \text{ and } w(q) \in
\mathbb{C} \setminus (-\infty, 0]\}$. -/
@[expose] def keplerCone : Set (Fin 2 → ℂ) :=
  {q : Fin 2 → ℂ | q 0 ≠ 0 ∧ keplerAspectTerm q ∈ Complex.slitPlane}

/-- Definitional equality for `keplerCone`. -/
lemma keplerCone_def :
    keplerCone = {q : Fin 2 → ℂ | q 0 ≠ 0 ∧ keplerAspectTerm q ∈ Complex.slitPlane} := rfl

/-- Membership characterization for `keplerCone`. -/
lemma mem_keplerCone_iff {q : Fin 2 → ℂ} :
    q ∈ keplerCone ↔ q 0 ≠ 0 ∧ keplerAspectTerm q ∈ Complex.slitPlane := Iff.rfl

/-- Principal-branch complexified planar Kepler potential
$U_{\mathrm{Kep}}(q_0, q_1) = -q_0^{-1} w(q_0, q_1)^{-1/2}$. -/
@[expose] noncomputable def keplerPotential (q : Fin 2 → ℂ) : ℂ :=
  -(q 0)⁻¹ * (keplerAspectTerm q) ^ (-1 / 2 : ℂ)

/-- Definitional equality for `keplerPotential`. -/
lemma keplerPotential_def :
    keplerPotential = fun q ↦ -(q 0)⁻¹ * (keplerAspectTerm q) ^ (-1 / 2 : ℂ) := rfl

/-- Evaluation formula for `keplerPotential`. -/
lemma keplerPotential_apply (q : Fin 2 → ℂ) :
    keplerPotential q = -(q 0)⁻¹ * (keplerAspectTerm q) ^ (-1 / 2 : ℂ) := rfl

/-- For $q_0 \ne 0$, the Kepler aspect term equals $1 + (q_1 q_0^{-1})^2$. -/
lemma keplerAspectTerm_eq_one_add {q : Fin 2 → ℂ} (hq0 : q 0 ≠ 0) :
    keplerAspectTerm q = 1 + (q 1 * (q 0)⁻¹) ^ 2 := by
  rw [keplerAspectTerm_apply]; field_simp [hq0]

/-- Scaling invariance of `keplerAspectTerm`: $w(\zeta q) = w(q)$ for $\zeta, q_0 \ne 0$. -/
lemma keplerAspectTerm_smul {ζ : ℂ} (hζ : ζ ≠ 0) {q : Fin 2 → ℂ} (hq0 : q 0 ≠ 0) :
    keplerAspectTerm (ζ • q) = keplerAspectTerm q := by
  rw [keplerAspectTerm_eq_one_add (mul_ne_zero hζ hq0), keplerAspectTerm_eq_one_add hq0]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [show ζ * q 1 * (ζ * q 0)⁻¹ = q 1 * (q 0)⁻¹ by field_simp [hζ, hq0]]

/-- `keplerCone` is an open $\mathbb{C}^\times$-scaling cone in $\mathbb{C}^2$. -/
theorem isOpenScalingCone_keplerCone : IsOpenScalingCone keplerCone := by
  rw [isOpenScalingCone_iff]
  refine ⟨?_, ⟨Pi.single 0 1, mem_keplerCone_iff.mpr ⟨by simp, by
      rw [keplerAspectTerm_eq_one_add (by simp)]; simp [Complex.one_mem_slitPlane]⟩⟩,
    fun ζ hζ q hq ↦ mem_keplerCone_iff.mpr ⟨mul_ne_zero hζ (mem_keplerCone_iff.mp hq).1, by
      rw [keplerAspectTerm_smul hζ (mem_keplerCone_iff.mp hq).1]
      exact (mem_keplerCone_iff.mp hq).2⟩⟩
  rw [isOpen_iff_mem_nhds]; intro q hq
  obtain ⟨hq0, hslit⟩ := mem_keplerCone_iff.mp hq
  have hcont : ContinuousAt keplerAspectTerm q :=
    ((((continuous_apply 0).continuousAt.pow 2).add ((continuous_apply 1).continuousAt.pow 2)).div
      ((continuous_apply 0).continuousAt.pow 2) (pow_ne_zero 2 hq0))
  filter_upwards [(isOpen_ne.preimage (continuous_apply 0)).mem_nhds hq0,
    hcont.eventually_mem (Complex.isOpen_slitPlane.mem_nhds hslit)] with x hx0 hxslit
  exact mem_keplerCone_iff.mpr ⟨hx0, hxslit⟩

/-- `keplerPotential` is complex-homogeneous of degree $-1$ on `keplerCone`. -/
theorem isComplexHomogeneousOn_keplerPotential :
    IsComplexHomogeneousOn (-1) keplerPotential keplerCone := by
  rw [isComplexHomogeneousOn_iff]; intro ζ hζ q hq
  simp only [keplerPotential_apply, keplerAspectTerm_smul hζ (mem_keplerCone_iff.mp hq).1,
    Pi.smul_apply, smul_eq_mul, zpow_neg_one, mul_inv_rev]; ring

/-- `keplerPotential` is complex-analytic on neighborhoods of `keplerCone`. -/
theorem analyticOnNhd_keplerPotential : AnalyticOnNhd ℂ keplerPotential keplerCone := by
  intro q hq; obtain ⟨hq0, hslit⟩ := mem_keplerCone_iff.mp hq
  have ha0 : AnalyticAt ℂ (fun x : Fin 2 → ℂ ↦ x 0) q := (exCoordProj 0).analyticAt q
  have haw : AnalyticAt ℂ keplerAspectTerm q :=
    ((ha0.pow 2).add (((exCoordProj 1).analyticAt q).pow 2)).div (ha0.pow 2) (pow_ne_zero 2 hq0)
  exact (ha0.inv hq0).neg.mul (haw.cpow analyticAt_const hslit)

private lemma keplerAspectTerm_ofReal {q₀ q₁ : ℝ} (hq₀ : 0 < q₀) :
    keplerAspectTerm (fun i : Fin 2 ↦ if i = 0 then (q₀ : ℂ) else (q₁ : ℂ)) =
      ((1 + (q₁ * q₀⁻¹) ^ 2 : ℝ) : ℂ) := by
  rw [keplerAspectTerm_eq_one_add (by simpa using Complex.ofReal_ne_zero.mpr hq₀.ne')]; simp

/-- **Physical Real-Slice Cone Inclusion**: every $(q_0, q_1) \in (0, \infty) \times \mathbb{R}$
embedded in $\mathbb{C}^2$ lies in `keplerCone`. -/
theorem ofReal_mem_keplerCone {q₀ q₁ : ℝ} (hq₀ : 0 < q₀) :
    (fun i : Fin 2 ↦ if i = 0 then (q₀ : ℂ) else (q₁ : ℂ)) ∈ keplerCone :=
  mem_keplerCone_iff.mpr ⟨Complex.ofReal_ne_zero.mpr hq₀.ne', by
    rw [keplerAspectTerm_ofReal hq₀, Complex.ofReal_mem_slitPlane]; positivity⟩

/-- **Physical Real-Slice Kepler Agreement**: on $(0, \infty) \times \mathbb{R}$, `keplerPotential`
equals the real Newtonian gravitational potential $-(q_0^2 + q_1^2)^{-1/2}$. -/
theorem keplerPotential_real_eq {q₀ q₁ : ℝ} (hq₀ : 0 < q₀) :
    keplerPotential (fun i : Fin 2 ↦ if i = 0 then (q₀ : ℂ) else (q₁ : ℂ)) =
      ((-(Real.sqrt (q₀ ^ 2 + q₁ ^ 2))⁻¹ : ℝ) : ℂ) := by
  have h1pos : 0 < 1 + (q₁ * q₀⁻¹) ^ 2 := by positivity
  simp only [keplerPotential_apply, ↓reduceIte, keplerAspectTerm_ofReal hq₀]
  rw [show ((1 + (q₁ * q₀⁻¹) ^ 2 : ℝ) : ℂ) ^ (-1 / 2 : ℂ) =
      (((1 + (q₁ * q₀⁻¹) ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) by
    rw [Complex.ofReal_cpow h1pos.le (-1 / 2 : ℝ)]; congr 1; push_cast; rfl]
  have hsqrt : Real.sqrt (q₀ ^ 2 + q₁ ^ 2) = q₀ * Real.sqrt (1 + (q₁ * q₀⁻¹) ^ 2) := by
    rw [show q₀ ^ 2 + q₁ ^ 2 = q₀ ^ 2 * (1 + (q₁ * q₀⁻¹) ^ 2) by field_simp [hq₀.ne'],
      Real.sqrt_mul (by positivity), Real.sqrt_sq hq₀.le]
  have hrpow : (1 + (q₁ * q₀⁻¹) ^ 2) ^ (-1 / 2 : ℝ) = (Real.sqrt (1 + (q₁ * q₀⁻¹) ^ 2))⁻¹ := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg h1pos.le, Real.sqrt_eq_rpow]
  have hreal : -q₀⁻¹ * (1 + (q₁ * q₀⁻¹) ^ 2) ^ (-1 / 2 : ℝ) = -(Real.sqrt (q₀ ^ 2 + q₁ ^ 2))⁻¹ := by
    rw [hrpow, hsqrt]; field_simp [hq₀.ne', (Real.sqrt_pos.mpr h1pos).ne']
  calc -(q₀ : ℂ)⁻¹ * (((1 + (q₁ * q₀⁻¹) ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ)
      = ((-q₀⁻¹ * (1 + (q₁ * q₀⁻¹) ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    _ = ((-(Real.sqrt (q₀ ^ 2 + q₁ ^ 2))⁻¹ : ℝ) : ℂ) := congr_arg Complex.ofReal hreal

private noncomputable def keplerRadialFactor (q : Fin 2 → ℂ) : ℂ :=
  (q 0)⁻¹ ^ 3 * (keplerAspectTerm q) ^ (-3 / 2 : ℂ)

private lemma hasFDerivAt_coordZero_inv {q : Fin 2 → ℂ} (hq0 : q 0 ≠ 0) :
    HasFDerivAt (fun x : Fin 2 → ℂ ↦ (x 0)⁻¹) (-(q 0 ^ 2)⁻¹ • exCoordProj 0) q :=
  (hasDerivAt_inv hq0).comp_hasFDerivAt q (exCoordProj 0).hasFDerivAt

private lemma hasFDerivAt_keplerAspectTerm {q : Fin 2 → ℂ} (hq0 : q 0 ≠ 0) :
    HasFDerivAt keplerAspectTerm
      ((-2 * q 1 ^ 2 * (q 0)⁻¹ ^ 3) • exCoordProj 0 +
        (2 * q 1 * (q 0)⁻¹ ^ 2) • exCoordProj 1) q := by
  have hrat : HasFDerivAt (fun x : Fin 2 → ℂ ↦ x 1 * (x 0)⁻¹)
      ((-(q 1 * (q 0 ^ 2)⁻¹)) • exCoordProj 0 + (q 0)⁻¹ • exCoordProj 1) q :=
    ex_hasFDerivAt_coord ((exCoordProj 1).hasFDerivAt.mul (hasFDerivAt_coordZero_inv hq0))
      fun v ↦ by simp only [add_apply, smul_apply, exCoordProj_apply, smul_eq_mul]; ring
  have hw_eq : keplerAspectTerm =ᶠ[𝓝 q] fun x ↦ 1 + (x 1 * (x 0)⁻¹) ^ 2 := by
    filter_upwards [(isOpen_ne.preimage (continuous_apply 0)).mem_nhds hq0] with x hx0
    exact keplerAspectTerm_eq_one_add hx0
  exact ex_hasFDerivAt_coord (((hrat.pow 2).const_add (1 : ℂ)).congr_of_eventuallyEq hw_eq)
    fun v ↦ by
      simp only [add_apply, smul_apply, exCoordProj_apply, smul_eq_mul, Nat.reduceSub, pow_one,
        nsmul_eq_mul, Nat.cast_ofNat]; field_simp [hq0]

private lemma hasFDerivAt_keplerPotential {q : Fin 2 → ℂ} (hq : q ∈ keplerCone) :
    HasFDerivAt keplerPotential
      ((q 0 * keplerRadialFactor q) • exCoordProj 0 +
        (q 1 * keplerRadialFactor q) • exCoordProj 1) q := by
  obtain ⟨hq0, hslit⟩ := mem_keplerCone_iff.mp hq
  have hw_ne : keplerAspectTerm q ≠ 0 := Complex.slitPlane_ne_zero hslit
  have hcpow_d : HasDerivAt (fun w : ℂ ↦ w ^ (-1 / 2 : ℂ))
      ((-1 / 2 : ℂ) * (keplerAspectTerm q) ^ (-3 / 2 : ℂ)) (keplerAspectTerm q) :=
    ((hasDerivAt_id (keplerAspectTerm q)).cpow_const (c := (-1 / 2 : ℂ)) hslit).congr_deriv
      (by rw [id_eq, mul_one, show (-1 / 2 : ℂ) - 1 = -3 / 2 by norm_num])
  have hcpow_rel : (keplerAspectTerm q) ^ (-1 / 2 : ℂ) =
      keplerAspectTerm q * (keplerAspectTerm q) ^ (-3 / 2 : ℂ) := by
    rw [show (-1 / 2 : ℂ) = (1 : ℂ) + (-3 / 2 : ℂ) by norm_num,
      Complex.cpow_add 1 (-3 / 2) hw_ne, Complex.cpow_one]
  exact ex_hasFDerivAt_coord ((hasFDerivAt_coordZero_inv hq0).neg.mul
      (hcpow_d.comp_hasFDerivAt q (hasFDerivAt_keplerAspectTerm hq0))) fun v ↦ by
    simp only [add_apply, smul_apply, neg_apply, Pi.neg_apply, exCoordProj_apply, smul_eq_mul,
      keplerRadialFactor]
    rw [hcpow_rel, keplerAspectTerm_eq_one_add hq0]; field_simp [hq0]; ring

/-- First coordinate $\nabla U_{\mathrm{Kep}}(q)_0 = q_0 q_0^{-3} w(q)^{-3/2}$ on `keplerCone`. -/
theorem complexGrad_keplerPotential_apply_zero {q : Fin 2 → ℂ} (hq : q ∈ keplerCone) :
    complexGrad keplerPotential q 0 = q 0 * (q 0)⁻¹ ^ 3 * (keplerAspectTerm q) ^ (-3 / 2 : ℂ) := by
  rw [complexGrad_apply, (hasFDerivAt_keplerPotential hq).fderiv]
  simp [keplerRadialFactor, mul_assoc]

/-- Second coordinate $\nabla U_{\mathrm{Kep}}(q)_1 = q_1 q_0^{-3} w(q)^{-3/2}$ on `keplerCone`. -/
theorem complexGrad_keplerPotential_apply_one {q : Fin 2 → ℂ} (hq : q ∈ keplerCone) :
    complexGrad keplerPotential q 1 = q 1 * (q 0)⁻¹ ^ 3 * (keplerAspectTerm q) ^ (-3 / 2 : ℂ) := by
  rw [complexGrad_apply, (hasFDerivAt_keplerPotential hq).fderiv]
  simp [keplerRadialFactor, mul_assoc]

/-- **Unconditional Meromorphic Liouville Integrability of the Planar Kepler Problem**:
`keplerPotential` is meromorphically Liouville integrable on `keplerCone`, witnessed by angular
momentum $L(p, q) = q_0 p_1 - q_1 p_0$ on $\{p_0 q_0 + p_1 q_1 \ne 0\}$. -/
theorem isMeromorphicallyIntegrable_keplerPotential :
    IsMeromorphicallyIntegrable keplerPotential keplerCone := by
  -- Step 1: define angular momentum L and open independence locus W, and check analyticity.
  let L : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ := fun z ↦ z.2 0 * z.1 1 - z.2 1 * z.1 0
  let W : Set ((Fin 2 → ℂ) × (Fin 2 → ℂ)) :=
    {z | z.2 ∈ keplerCone ∧ z.1 0 * z.2 0 + z.1 1 * z.2 1 ≠ 0}
  have hH_eq : naturalHamiltonian keplerPotential = fun z ↦
      (2 : ℂ)⁻¹ * (exMomProj 0 z ^ 2 + exMomProj 1 z ^ 2) + keplerPotential z.2 := by
    ext z; rw [naturalHamiltonian_apply, complexKineticEnergy_apply, Fin.sum_univ_two]; rfl
  have hH_an : AnalyticOnNhd ℂ (naturalHamiltonian keplerPotential)
      (complexPhaseDomain keplerCone) := by
    rw [hH_eq]
    exact fun z hz ↦ (analyticAt_const.mul ((((exMomProj 0).analyticAt z).pow 2).add
        (((exMomProj 1).analyticAt z).pow 2))).add
      ((analyticOnNhd_keplerPotential z.2 (mem_complexPhaseDomain_iff.mp hz)).comp
        ((ContinuousLinearMap.snd ℂ (Fin 2 → ℂ) (Fin 2 → ℂ)).analyticAt z))
  have hL_an : AnalyticOnNhd ℂ L (complexPhaseDomain keplerCone) := fun z ↦ imp_intro <|
    (((exPosProj 0).analyticAt z).mul ((exMomProj 1).analyticAt z)).sub
      (((exPosProj 1).analyticAt z).mul ((exMomProj 0).analyticAt z))
  -- Step 2: compute the Fréchet derivatives of H and L on the complex phase domain.
  have hH_fd : ∀ z ∈ complexPhaseDomain keplerCone, HasFDerivAt
      (naturalHamiltonian keplerPotential)
      (z.1 0 • exMomProj 0 + z.1 1 • exMomProj 1 +
        (z.2 0 * keplerRadialFactor z.2) • exPosProj 0 +
        (z.2 1 * keplerRadialFactor z.2) • exPosProj 1) z := fun z hz ↦ by
    rw [hH_eq]
    refine ex_hasFDerivAt_phase
      ((HasFDerivAt.const_mul (HasFDerivAt.add (((exMomProj 0).hasFDerivAt (x := z)).pow 2)
        (((exMomProj 1).hasFDerivAt (x := z)).pow 2)) (2 : ℂ)⁻¹).add
      ((hasFDerivAt_keplerPotential (mem_complexPhaseDomain_iff.mp hz)).comp z
        (ContinuousLinearMap.snd ℂ (Fin 2 → ℂ) (Fin 2 → ℂ)).hasFDerivAt)) fun v ↦ by
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_snd', exCoordProj_apply, exMomProj_apply, smul_eq_mul]; ring
  have hL_fd : ∀ z : (Fin 2 → ℂ) × (Fin 2 → ℂ), HasFDerivAt L
      ((-z.2 1) • exMomProj 0 + z.2 0 • exMomProj 1 +
        z.1 1 • exPosProj 0 + (-z.1 0) • exPosProj 1) z := fun z ↦
    ex_hasFDerivAt_phase
      (HasFDerivAt.sub
        (((exPosProj 0).hasFDerivAt (x := z)).mul ((exMomProj 1).hasFDerivAt (x := z)))
        (((exPosProj 1).hasFDerivAt (x := z)).mul ((exMomProj 0).hasFDerivAt (x := z)))) fun v ↦ by
      simp only [sub_apply, add_apply, smul_apply, exMomProj_apply, exPosProj_apply, smul_eq_mul]
      ring
  -- Step 3: verify vanishing Poisson bracket and reduce to density and linear independence on W.
  refine isMeromorphicallyIntegrable_of_analyticOnNhd_fin_two (F := L) (W := W)
    isOpenScalingCone_keplerCone.isOpen hH_an hL_an
    (fun z hz ↦ by
      rw [complexPoissonBracket_apply, Fin.sum_univ_two, (hL_fd z).fderiv, (hH_fd z hz).fderiv]
      simp; ring)
    (fun z hz ↦ mem_complexPhaseDomain_iff.mpr hz.1)
    ((isOpenScalingCone_keplerCone.isOpen.preimage continuous_snd).inter
      (isOpen_ne.preimage (((exMomProj 0).continuous.mul (exPosProj 0).continuous).add
        ((exMomProj 1).continuous.mul (exPosProj 1).continuous)))) ?_ ?_
  · -- Step 4a: density of W in the complex phase domain via perturbation in p₀.
    intro z hz; rw [mem_closure_iff]; intro V hV hzV
    have hq_mem : z.2 ∈ keplerCone := mem_complexPhaseDomain_iff.mp hz
    have hq0 : z.2 0 ≠ 0 := (mem_keplerCone_iff.mp hq_mem).1
    by_cases hdot : z.1 0 * z.2 0 + z.1 1 * z.2 1 ≠ 0
    · exact ⟨z, hzV, hq_mem, hdot⟩
    · push Not at hdot; obtain ⟨r, hr0, hball⟩ := Metric.isOpen_iff.mp hV z hzV
      have ht0 : 0 < r / 2 := half_pos hr0
      refine ⟨(z.1 + ((r / 2 : ℝ) : ℂ) • Pi.single 0 1, z.2), hball ?_, hq_mem, ?_⟩
      · rw [Metric.mem_ball, Prod.dist_eq, dist_self]
        refine max_lt ?_ hr0
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg ht0.le, Pi.norm_single, norm_one, mul_one]
        exact half_lt_self hr0
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
          Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), mul_one, mul_zero, add_zero]
        rw [show (z.1 0 + ((r / 2 : ℝ) : ℂ)) * z.2 0 + z.1 1 * z.2 1 =
          ((r / 2 : ℝ) : ℂ) * z.2 0 by linear_combination hdot]
        exact mul_ne_zero (Complex.ofReal_ne_zero.mpr ht0.ne') hq0
  · -- Step 4b: pointwise linear independence of dH and dL on W.
    intro z hz
    have hzD : z ∈ complexPhaseDomain keplerCone := mem_complexPhaseDomain_iff.mpr hz.1
    rw [Fintype.linearIndependent_iff]; intro g hg
    have e0 : g 0 * z.1 0 + g 1 * (-z.2 1) = 0 := by
      have hv := DFunLike.congr_fun hg (Pi.single 0 1, 0)
      rw [FunLike.coe_sum, Finset.sum_apply, Fin.sum_univ_two] at hv
      simpa [(hH_fd z hzD).fderiv, (hL_fd z).fderiv] using hv
    have e1 : g 0 * z.1 1 + g 1 * z.2 0 = 0 := by
      have hv := DFunLike.congr_fun hg (Pi.single 1 1, 0)
      rw [FunLike.coe_sum, Finset.sum_apply, Fin.sum_univ_two] at hv
      simpa [(hH_fd z hzD).fderiv, (hL_fd z).fderiv] using hv
    intro i; fin_cases i
    · exact (mul_eq_zero.mp (by linear_combination z.2 0 * e0 + z.2 1 * e1 :
        g 0 * (z.1 0 * z.2 0 + z.1 1 * z.2 1) = 0)).resolve_right hz.2
    · exact (mul_eq_zero.mp (by linear_combination z.1 0 * e1 - z.1 1 * e0 :
        g 1 * (z.1 0 * z.2 0 + z.1 1 * z.2 1) = 0)).resolve_right hz.2

private lemma hasFDerivAt_keplerRadialFactor {c : Fin 2 → ℂ} (hc : c ∈ keplerCone) :
    HasFDerivAt keplerRadialFactor
      ((-3 * (c 0 / (c 0 ^ 2 + c 1 ^ 2)) * keplerRadialFactor c) • exCoordProj 0 +
        (-3 * (c 1 / (c 0 ^ 2 + c 1 ^ 2)) * keplerRadialFactor c) • exCoordProj 1) c := by
  obtain ⟨hc0, hslit⟩ := mem_keplerCone_iff.mp hc
  have hw_ne : keplerAspectTerm c ≠ 0 := Complex.slitPlane_ne_zero hslit
  have hr2_ne : c 0 ^ 2 + c 1 ^ 2 ≠ 0 :=
    fun h0 ↦ hw_ne (by rw [keplerAspectTerm_apply, h0, zero_div])
  have hcpow_d : HasDerivAt (fun w : ℂ ↦ w ^ (-3 / 2 : ℂ))
      ((-3 / 2 : ℂ) * (keplerAspectTerm c) ^ (-5 / 2 : ℂ)) (keplerAspectTerm c) :=
    ((hasDerivAt_id (keplerAspectTerm c)).cpow_const (c := (-3 / 2 : ℂ)) hslit).congr_deriv
      (by rw [id_eq, mul_one, show (-3 / 2 : ℂ) - 1 = -5 / 2 by norm_num])
  have hrel : (keplerAspectTerm c) ^ (-5 / 2 : ℂ) =
      (keplerAspectTerm c)⁻¹ * (keplerAspectTerm c) ^ (-3 / 2 : ℂ) := by
    rw [show (-5 / 2 : ℂ) = (-1 : ℂ) + (-3 / 2 : ℂ) by norm_num,
      Complex.cpow_add (-1) (-3 / 2) hw_ne, Complex.cpow_neg_one]
  exact ex_hasFDerivAt_coord (((hasFDerivAt_coordZero_inv hc0).pow 3).mul
      (hcpow_d.comp_hasFDerivAt c (hasFDerivAt_keplerAspectTerm hc0))) fun v ↦ by
    simp only [add_apply, smul_apply, exCoordProj_apply, smul_eq_mul,
      Nat.reduceSub, nsmul_eq_mul, Nat.cast_ofNat, keplerRadialFactor]
    rw [hrel, keplerAspectTerm_apply]; field_simp [hc0, hr2_ne]; ring

private lemma complexHessian_keplerPotential_apply {c : Fin 2 → ℂ} (hc : c ∈ keplerCone)
    (v : Fin 2 → ℂ) (i : Fin 2) :
    complexHessian keplerPotential c v i =
      keplerRadialFactor c *
        (v i - 3 * ((c 0 * v 0 + c 1 * v 1) / (c 0 ^ 2 + c 1 ^ 2)) * c i) := by
  have hev : fderiv ℂ keplerPotential =ᶠ[𝓝 c]
      fun x ↦ (x 0 * keplerRadialFactor x) • exCoordProj 0 +
        (x 1 * keplerRadialFactor x) • exCoordProj 1 := by
    filter_upwards [isOpenScalingCone_keplerCone.isOpen.mem_nhds hc] with x hx
    exact (hasFDerivAt_keplerPotential hx).fderiv
  have hs := hasFDerivAt_keplerRadialFactor hc
  have hfd := ((HasFDerivAt.smul_const ((exCoordProj 0).hasFDerivAt.mul hs) (exCoordProj 0)).add
    (HasFDerivAt.smul_const ((exCoordProj 1).hasFDerivAt.mul hs)
      (exCoordProj 1))).congr_of_eventuallyEq hev
  rw [complexHessian_apply, hfd.fderiv]
  fin_cases i <;>
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, exCoordProj_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul]; ring

/-- $e_0 = (1, 0)$ is a complex Darboux point of `keplerPotential` on `keplerCone`. -/
theorem isDarbouxPoint_keplerPotential_axis :
    IsDarbouxPoint keplerPotential keplerCone (Pi.single 0 1) := by
  have hmem : (Pi.single 0 1 : Fin 2 → ℂ) ∈ keplerCone := mem_keplerCone_iff.mpr ⟨by simp, by
    rw [keplerAspectTerm_eq_one_add (by simp)]; simp [Complex.one_mem_slitPlane]⟩
  rw [isDarbouxPoint_iff]
  refine ⟨hmem, ex_single_ne_zero 0, analyticOnNhd_keplerPotential (Pi.single 0 1) hmem, ?_⟩
  ext i; fin_cases i
  · rw [Fin.zero_eta, complexGrad_keplerPotential_apply_zero hmem,
      keplerAspectTerm_eq_one_add (by simp)]; simp
  · rw [Fin.mk_one, complexGrad_keplerPotential_apply_one hmem]; simp

/-- At $e_0 = (1, 0)$, $\lambda = 1$ is a Yoshida coefficient of `keplerPotential`, attaining the
sharp degree-$(-1)$ upper bound $\lambda \le 1$. -/
theorem isYoshidaCoefficient_keplerPotential_axis_one :
    IsYoshidaCoefficient keplerPotential (Pi.single 0 1) 1 := by
  have hs1 : keplerRadialFactor (Pi.single 0 1) = 1 := by
    simp [keplerRadialFactor, keplerAspectTerm_apply]
  rw [isYoshidaCoefficient_iff]
  refine Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr ?_,
    ex_single_ne_zero 1⟩
  ext i; rw [complexHessian_keplerPotential_apply isDarbouxPoint_keplerPotential_axis.mem, hs1]
  fin_cases i <;> simp

/-- At $e_0 = (1, 0)$, the radial eigenvalue $\lambda = -2$ is a Yoshida coefficient of
`keplerPotential`. -/
theorem isYoshidaCoefficient_keplerPotential_axis_neg_two :
    IsYoshidaCoefficient keplerPotential (Pi.single 0 1) (-2) := by
  have hrad := isYoshidaCoefficient_radial_of_isDarbouxPoint isOpenScalingCone_keplerCone
    isComplexHomogeneousOn_keplerPotential analyticOnNhd_keplerPotential
    isDarbouxPoint_keplerPotential_axis
  rw [show (((-1 : ℤ) : ℂ) - 1) = -2 by norm_num] at hrad; exact hrad

/-- **Complete Yoshida Spectrum of the Planar Kepler Problem**: at every complex Darboux point
$c \in \Omega_{\mathrm{Kep}}$ of `keplerPotential`, every Yoshida coefficient is $1$ or $-2$. -/
theorem eq_one_or_neg_two_of_isDarbouxPoint_keplerPotential {c : Fin 2 → ℂ} {lam : ℂ}
    (hdarb : IsDarbouxPoint keplerPotential keplerCone c)
    (hyosh : IsYoshidaCoefficient keplerPotential c lam) : lam = 1 ∨ lam = -2 := by
  have hc0 : c 0 ≠ 0 := (mem_keplerCone_iff.mp hdarb.mem).1
  have hr2_ne : c 0 ^ 2 + c 1 ^ 2 ≠ 0 := fun h0 ↦
    Complex.slitPlane_ne_zero (mem_keplerCone_iff.mp hdarb.mem).2
      (by rw [keplerAspectTerm_apply, h0, zero_div])
  have hs1 : keplerRadialFactor c = 1 := by
    have hg0 : complexGrad keplerPotential c 0 = c 0 := congr_fun hdarb.complexGrad_eq 0
    rw [complexGrad_keplerPotential_apply_zero hdarb.mem] at hg0
    exact mul_left_cancel₀ hc0 (by simpa [keplerRadialFactor, mul_assoc] using hg0)
  obtain ⟨v, hv_eig, hv_ne⟩ := (isYoshidaCoefficient_iff.mp hyosh).exists_hasEigenvector
  rw [Module.End.mem_eigenspace_iff] at hv_eig
  let α : ℂ := c 0 * v 0 + c 1 * v 1
  by_cases hα : α = 0
  · refine Or.inl ?_; by_contra hlam; apply hv_ne; ext i
    have hi := congr_fun hv_eig i
    rw [complexHessian_keplerPotential_apply hdarb.mem, hs1] at hi
    simp only [Pi.smul_apply, smul_eq_mul, one_mul] at hi
    rw [show c 0 * v 0 + c 1 * v 1 = 0 from hα, zero_div, mul_zero, zero_mul, sub_zero] at hi
    exact (mul_eq_zero.mp (by linear_combination -hi : (lam - 1) * v i = 0)).resolve_left
      (sub_ne_zero.mpr hlam)
  · refine Or.inr ?_
    have h0 := congr_fun hv_eig 0; have h1 := congr_fun hv_eig 1
    rw [complexHessian_keplerPotential_apply hdarb.mem, hs1] at h0 h1
    simp only [Pi.smul_apply, smul_eq_mul, one_mul] at h0 h1
    refine mul_right_cancel₀ hα ?_
    calc lam * α = c 0 * (lam * v 0) + c 1 * (lam * v 1) := by dsimp [α]; ring
      _ = c 0 * (v 0 - 3 * (α / (c 0 ^ 2 + c 1 ^ 2)) * c 0) +
            c 1 * (v 1 - 3 * (α / (c 0 ^ 2 + c 1 ^ 2)) * c 1) := by dsimp [α]; rw [← h0, ← h1]
      _ = -2 * α := by dsimp [α]; field_simp [hr2_ne]; ring

/-- At every Darboux point of `keplerPotential` on `keplerCone`, every Yoshida coefficient lies
unconditionally in `InMoralesRamisTable (-1)`. -/
theorem inMoralesRamisTable_of_isDarbouxPoint_keplerPotential {c : Fin 2 → ℂ} {lam : ℂ}
    (hdarb : IsDarbouxPoint keplerPotential keplerCone c)
    (hyosh : IsYoshidaCoefficient keplerPotential c lam) : InMoralesRamisTable (-1) lam := by
  rcases eq_one_or_neg_two_of_isDarbouxPoint_keplerPotential hdarb hyosh with rfl | rfl
  · exact inMoralesRamisTable_neg_one_iff.mpr ⟨1, by norm_num⟩
  · exact inMoralesRamisTable_neg_one_iff.mpr ⟨-1, by norm_num⟩

/-- **Planar Kepler Base Case ($k = -1$)**: `keplerPotential` on `keplerCone` satisfies all
hypotheses of the Morales–Ramis–Simó theorem at $k = -1$ with $1, -2 \in \mathrm{MR}(-1)$. -/
theorem exists_baseCase_keplerPotential :
    ∃ c : Fin 2 → ℂ, IsOpenScalingCone keplerCone ∧
      IsComplexHomogeneousOn (-1) keplerPotential keplerCone ∧
      AnalyticOnNhd ℂ keplerPotential keplerCone ∧
      IsMeromorphicallyIntegrable keplerPotential keplerCone ∧
      IsDarbouxPoint keplerPotential keplerCone c ∧
      IsYoshidaCoefficient keplerPotential c 1 ∧ IsYoshidaCoefficient keplerPotential c (-2) ∧
      InMoralesRamisTable (-1) 1 ∧ InMoralesRamisTable (-1) (-2) :=
  ⟨Pi.single 0 1, isOpenScalingCone_keplerCone, isComplexHomogeneousOn_keplerPotential,
    analyticOnNhd_keplerPotential, isMeromorphicallyIntegrable_keplerPotential,
    isDarbouxPoint_keplerPotential_axis, isYoshidaCoefficient_keplerPotential_axis_one,
    isYoshidaCoefficient_keplerPotential_axis_neg_two,
    inMoralesRamisTable_neg_one_iff.mpr ⟨1, by norm_num⟩,
    inMoralesRamisTable_neg_one_iff.mpr ⟨-1, by norm_num⟩⟩

/-- The cone `keplerCone` contains a nonzero point, namely $e_0 = (1, 0)$. -/
theorem exists_nontrivial_mem_keplerCone : ∃ q : Fin 2 → ℂ, q ≠ 0 ∧ q ∈ keplerCone :=
  ⟨Pi.single 0 1, ex_single_ne_zero 0, isDarbouxPoint_keplerPotential_axis.mem⟩

/-- The cone `keplerCone` is a proper subset of $\mathbb{C}^2 \setminus \{0\}$, excluding
$e_1 = (0, 1)$. -/
theorem exists_nontrivial_not_mem_keplerCone : ∃ q : Fin 2 → ℂ, q ≠ 0 ∧ q ∉ keplerCone :=
  ⟨Pi.single 1 1, ex_single_ne_zero 1, fun h ↦ (mem_keplerCone_iff.mp h).1 (by simp)⟩

end PlanarKepler

section SharpnessCounterexamples

/-- Decoupled inhomogeneous potential $U(q_0, q_1) = \frac{1}{4} q_0^4 + q_1^2$ on $\mathbb{C}^2$,
witnessing sharpness of homogeneity in the Morales–Ramis–Simó theorem. -/
@[expose] noncomputable def inhomogeneousQuarticPotential (q : Fin 2 → ℂ) : ℂ :=
  (4 : ℂ)⁻¹ * q 0 ^ 4 + q 1 ^ 2

/-- Definitional equality for `inhomogeneousQuarticPotential`. -/
lemma inhomogeneousQuarticPotential_def :
    inhomogeneousQuarticPotential = fun q ↦ (4 : ℂ)⁻¹ * q 0 ^ 4 + q 1 ^ 2 := rfl

/-- Evaluation formula for `inhomogeneousQuarticPotential`. -/
lemma inhomogeneousQuarticPotential_apply (q : Fin 2 → ℂ) :
    inhomogeneousQuarticPotential q = (4 : ℂ)⁻¹ * q 0 ^ 4 + q 1 ^ 2 := rfl

private lemma analyticAt_inhomogeneousQuarticPotential (q : Fin 2 → ℂ) :
    AnalyticAt ℂ inhomogeneousQuarticPotential q :=
  (analyticAt_const.mul (((exCoordProj 0).analyticAt q).pow 4)).add
    (((exCoordProj 1).analyticAt q).pow 2)

/-- `inhomogeneousQuarticPotential` is complex-analytic on neighborhoods of every $\Omega$. -/
theorem analyticOnNhd_inhomogeneousQuarticPotential (Ω : Set (Fin 2 → ℂ)) :
    AnalyticOnNhd ℂ inhomogeneousQuarticPotential Ω :=
  fun q ↦ imp_intro (analyticAt_inhomogeneousQuarticPotential q)

/-- `inhomogeneousQuarticPotential` fails degree-$4$ complex homogeneity on
$\mathbb{C}^2 \setminus \{0\}$. -/
theorem not_isComplexHomogeneousOn_inhomogeneousQuarticPotential :
    ¬ IsComplexHomogeneousOn 4 inhomogeneousQuarticPotential {q : Fin 2 → ℂ | q ≠ 0} := by
  intro hhom
  have h2 := (isComplexHomogeneousOn_iff.mp hhom) 2 two_ne_zero (Pi.single 1 1)
    (ex_single_ne_zero 1)
  simp only [inhomogeneousQuarticPotential_apply, Pi.smul_apply, smul_eq_mul,
    Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)] at h2
  norm_num at h2

private noncomputable def inhomogeneousQuarticFDeriv (q : Fin 2 → ℂ) : (Fin 2 → ℂ) →L[ℂ] ℂ :=
  q 0 ^ 3 • exCoordProj 0 + (2 * q 1) • exCoordProj 1

private lemma fderiv_inhomogeneousQuarticPotential_eq :
    fderiv ℂ inhomogeneousQuarticPotential = inhomogeneousQuarticFDeriv := by
  ext q v
  rw [(ex_hasFDerivAt_coord (f := inhomogeneousQuarticPotential) (a0 := q 0 ^ 3) (a1 := 2 * q 1)
    (HasFDerivAt.add (HasFDerivAt.const_mul ((exCoordProj 0).hasFDerivAt.pow 4) (4 : ℂ)⁻¹)
      ((exCoordProj 1).hasFDerivAt.pow 2))
    fun w ↦ by simp only [add_apply, smul_apply, exCoordProj_apply, smul_eq_mul]; ring).fderiv]; rfl

private lemma hasFDerivAt_inhomogeneousQuarticFDeriv (c : Fin 2 → ℂ) :
    HasFDerivAt inhomogeneousQuarticFDeriv
      (ContinuousLinearMap.smulRight ((3 * c 0 ^ 2) • exCoordProj 0) (exCoordProj 0) +
        ContinuousLinearMap.smulRight ((2 : ℂ) • exCoordProj 1) (exCoordProj 1)) c :=
  HasFDerivAt.add
    (HasFDerivAt.smul_const (((exCoordProj 0).hasFDerivAt.pow 3).congr_fderiv
      (by ext v; simp [smul_eq_mul])) (exCoordProj 0))
    (HasFDerivAt.smul_const (HasFDerivAt.const_mul (exCoordProj 1).hasFDerivAt (2 : ℂ))
      (exCoordProj 1))

/-- **Unconditional Meromorphic Liouville Integrability of the Decoupled Inhomogeneous Quartic**:
`inhomogeneousQuarticPotential` is meromorphically integrable on every open $\Omega \subseteq
\mathbb{C}^2$ via $F_1(p, q) = \frac{1}{2} p_1^2 + q_1^2$. -/
theorem isMeromorphicallyIntegrable_inhomogeneousQuarticPotential {Ω : Set (Fin 2 → ℂ)}
    (hΩ : IsOpen Ω) :
    IsMeromorphicallyIntegrable inhomogeneousQuarticPotential Ω :=
  isMeromorphicallyIntegrable_decoupled hΩ
    (U₀ := fun x ↦ (4 : ℂ)⁻¹ * x ^ 4) (U₁ := fun x ↦ x ^ 2)
    (dU₀ := fun x ↦ x ^ 3) (dU₁ := fun x ↦ 2 * x)
    (fun q ↦ inhomogeneousQuarticPotential_apply q)
    (fun x ↦ imp_intro (analyticAt_const.mul (analyticAt_id.pow 4)))
    (fun x ↦ imp_intro (analyticAt_id.pow 2))
    (fun x ↦ (((hasDerivAt_id x).pow 4).const_mul (4 : ℂ)⁻¹).congr_deriv (by simp))
    (fun x ↦ ((hasDerivAt_id x).pow 2).congr_deriv (by simp))

/-- $e_0 = (1, 0)$ is a complex Darboux point of `inhomogeneousQuarticPotential` on
$\mathbb{C}^2 \setminus \{0\}$. -/
theorem isDarbouxPoint_inhomogeneousQuarticPotential_axis :
    IsDarbouxPoint inhomogeneousQuarticPotential {q : Fin 2 → ℂ | q ≠ 0} (Pi.single 0 1) := by
  rw [isDarbouxPoint_iff]
  refine ⟨ex_single_ne_zero 0, ex_single_ne_zero 0,
    analyticAt_inhomogeneousQuarticPotential (Pi.single 0 1), ?_⟩
  ext i; rw [complexGrad_apply, fderiv_inhomogeneousQuarticPotential_eq]
  fin_cases i <;> simp [inhomogeneousQuarticFDeriv]

/-- At $e_0 = (1, 0)$, $\lambda = 2$ is a Yoshida coefficient of `inhomogeneousQuarticPotential`. -/
theorem isYoshidaCoefficient_inhomogeneousQuarticPotential_axis :
    IsYoshidaCoefficient inhomogeneousQuarticPotential (Pi.single 0 1) 2 := by
  rw [isYoshidaCoefficient_iff]
  refine Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr ?_,
    ex_single_ne_zero 1⟩
  ext i
  rw [complexHessian_apply, fderiv_inhomogeneousQuarticPotential_eq,
    (hasFDerivAt_inhomogeneousQuarticFDeriv (Pi.single 0 1)).fderiv]
  fin_cases i <;> simp [smul_eq_mul]

private lemma not_inMoralesRamisTable_four_two : ¬ InMoralesRamisTable 4 (2 : ℂ) := by
  intro h
  have hR : InRealMoralesRamisTable 4 (2 : ℝ) :=
    inMoralesRamisTable_ofReal_iff.mp (by simpa using h)
  rcases inRealMoralesRamisTable_four_iff.mp hR with ⟨p, hp⟩ | ⟨p, hp⟩ | ⟨p, hp⟩
  · have hZ : p * (2 * p - 1) = 2 := by exact_mod_cast hp.symm
    have hlo : -1 ≤ p := by nlinarith
    have hhi : p ≤ 2 := by nlinarith
    rcases (by omega : p = -1 ∨ p = 0 ∨ p = 1 ∨ p = 2) with rfl | rfl | rfl | rfl <;> omega
  · have hZ : 16 * (p * (p + 1)) = 13 := by
      exact_mod_cast (show ((16 * (p * (p + 1)) : ℤ) : ℝ) = (13 : ℤ) by push_cast; linarith)
    have h16 : (16 : ℤ) ∣ 13 := ⟨p * (p + 1), hZ.symm⟩; norm_num at h16
  · have hZ : 16 * (1 + 3 * p) ^ 2 = 153 := by
      exact_mod_cast (show ((16 * (1 + 3 * p) ^ 2 : ℤ) : ℝ) = (153 : ℤ) by push_cast; linarith)
    have h16 : (16 : ℤ) ∣ 153 := ⟨(1 + 3 * p) ^ 2, hZ.symm⟩; norm_num at h16

/-- **Sharpness of the Homogeneity Hypothesis**: `inhomogeneousQuarticPotential` is analytic and
meromorphically integrable with Yoshida coefficient $2 \notin \mathrm{MR}(4)$ at $e_0 = (1, 0)$,
failing only degree-$4$ homogeneity. -/
theorem exists_sharpness_not_homogeneous :
    ∃ (U : (Fin 2 → ℂ) → ℂ) (Ω : Set (Fin 2 → ℂ)) (c : Fin 2 → ℂ) (lam : ℂ),
      IsOpenScalingCone Ω ∧ ¬ IsComplexHomogeneousOn 4 U Ω ∧ AnalyticOnNhd ℂ U Ω ∧
        IsMeromorphicallyIntegrable U Ω ∧ IsDarbouxPoint U Ω c ∧
        IsYoshidaCoefficient U c lam ∧ ¬ InMoralesRamisTable 4 lam :=
  ⟨inhomogeneousQuarticPotential, {q : Fin 2 → ℂ | q ≠ 0}, Pi.single 0 1, 2,
    isOpenScalingCone_puncturedPlane, not_isComplexHomogeneousOn_inhomogeneousQuarticPotential,
    analyticOnNhd_inhomogeneousQuarticPotential {q : Fin 2 → ℂ | q ≠ 0},
    isMeromorphicallyIntegrable_inhomogeneousQuarticPotential
      isOpenScalingCone_puncturedPlane.isOpen,
    isDarbouxPoint_inhomogeneousQuarticPotential_axis,
    isYoshidaCoefficient_inhomogeneousQuarticPotential_axis, not_inMoralesRamisTable_four_two⟩

/-- **Sharpness of the Integrability Hypothesis ($k = 4$)**: `yoshidaQuarticPotential 2` is
analytic and degree-$4$ homogeneous with Yoshida coefficient $2 \notin \mathrm{MR}(4)$. -/
theorem exists_sharpness_not_integrable_yoshida :
    ∃ (U : (Fin 2 → ℂ) → ℂ) (Ω : Set (Fin 2 → ℂ)) (c : Fin 2 → ℂ) (lam : ℂ),
      IsOpenScalingCone Ω ∧ IsComplexHomogeneousOn 4 U Ω ∧ AnalyticOnNhd ℂ U Ω ∧
        IsDarbouxPoint U Ω c ∧ IsYoshidaCoefficient U c lam ∧ ¬ InMoralesRamisTable 4 lam :=
  ⟨yoshidaQuarticPotential 2, {q : Fin 2 → ℂ | q ≠ 0}, Pi.single 0 1, 2,
    isOpenScalingCone_puncturedPlane,
    isComplexHomogeneousOn_yoshidaQuarticPotential 2 {q : Fin 2 → ℂ | q ≠ 0},
    analyticOnNhd_yoshidaQuarticPotential 2 {q : Fin 2 → ℂ | q ≠ 0},
    isDarbouxPoint_yoshidaQuartic_axis 2, isYoshidaCoefficient_yoshidaQuartic_axis 2,
    not_inMoralesRamisTable_four_two⟩

/-- **Sharpness of the Integrability Hypothesis ($k = -1$)**: `isoscelesThreeBodyPotential 1` on
`isoscelesThreeBodyCone 1` is analytic and degree-$(-1)$ homogeneous with Yoshida coefficient
$\frac{12}{5} \notin \mathrm{MR}(-1)$. -/
theorem exists_sharpness_not_integrable_isosceles :
    ∃ (U : (Fin 2 → ℂ) → ℂ) (Ω : Set (Fin 2 → ℂ)) (c : Fin 2 → ℂ) (lam : ℂ),
      IsOpenScalingCone Ω ∧ IsComplexHomogeneousOn (-1) U Ω ∧ AnalyticOnNhd ℂ U Ω ∧
        IsDarbouxPoint U Ω c ∧ IsYoshidaCoefficient U c lam ∧ ¬ InMoralesRamisTable (-1) lam := by
  obtain ⟨c, hdarb, hyosh⟩ := exists_isDarbouxPoint_isoscelesThreeBody (α := 1) one_pos
  exact ⟨isoscelesThreeBodyPotential 1, isoscelesThreeBodyCone 1, c,
    (((8 + 4 * 1) / (1 + 4 * 1) : ℝ) : ℂ),
    isOpenScalingCone_isoscelesThreeBodyCone one_ne_zero,
    isComplexHomogeneousOn_isoscelesThreeBodyPotential one_ne_zero,
    analyticOnNhd_isoscelesThreeBodyPotential one_ne_zero,
    hdarb, hyosh, not_inMoralesRamisTable_isoscelesThreeBody one_pos⟩

end SharpnessCounterexamples

end PaperLib.Dynamics
