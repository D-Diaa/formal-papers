/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.DirichletStokesResolvent.ComplexSpaces

import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Parameter-Dependent Dirichlet Stokes Resolvent Estimates

This module establishes (under standard Lean axioms) the parameter-dependent $H^2 \times H^1$
a priori resolvent estimate for the Dirichlet Stokes system with inhomogeneous divergence on
connected bounded $C^{k,\gamma}$ ($k \ge 2$) domains $\Omega \subseteq \mathbb{R}^d$ ($d \ge 2$)
and, in particular, on bounded $C^2$ planar domains $\Omega \subseteq \mathbb{R}^2$.

For $s \in \mathbb{C}$ with $\mathrm{Re}\,s \ge 0$, $u \in H^2(\Omega; \mathbb{C}^d) \cap
H^1_0(\Omega; \mathbb{C}^d)$, $p \in H^1(\Omega; \mathbb{C})$, $f \in L^2(\Omega; \mathbb{C}^d)$,
and $g \in H^1(\Omega; \mathbb{C})$ solving
$$s u - \Delta u - \nabla(\mathrm{div}\,u) + \nabla p = f, \qquad -\mathrm{div}\,u = g
  \quad \text{a.e. in } \Omega,$$
we prove the $s$-uniform estimate
$$\|u\|_{H^2(\Omega)} + |s|\,\|u\|_{L^2(\Omega)} + \|\nabla p\|_{L^2(\Omega)}
  \le C\Bigl(\|f\|_{L^2(\Omega)} + \|g\|_{H^1(\Omega)} + |s|\,\|g\|_{(H^1(\Omega))^*}\Bigr),$$
together with its planar $C^2$ specialization, solenoidal specialization, and homogeneous
uniqueness. Complex Sobolev spaces, dual norms, complex IBP identities, and complex
Helmholtz--Leray bounds live in
`PaperLib.Analysis.PDE.DirichletStokesResolvent.ComplexSpaces`, and unit-disk non-vacuity and
sharpness witnesses live in `PaperLib.Analysis.PDE.DirichletStokesResolvent.UnitDiskExamples`.

## Main results

* `PaperLib.Analysis.PDE.complex_stokes_pressure_commutator_estimate`: complex Liu--Liu--Pego
  Stokes pressure commutator estimate.
* `PaperLib.Analysis.PDE.complex_stokes_h1_grad_bound`: velocity $H^1$ absorption via pressure
  gradient.
* `PaperLib.Analysis.PDE.dirichlet_stokes_resolvent_estimate`: main parameter-dependent
  Dirichlet Stokes resolvent estimate on connected bounded $C^{k,\gamma}$ ($k \ge 2$) domains.
* `PaperLib.Analysis.PDE.planar_c2_dirichlet_stokes_resolvent_estimate`,
  `PaperLib.Analysis.PDE.dirichlet_stokes_resolvent_estimate_solenoidal`,
  `PaperLib.Analysis.PDE.dirichlet_stokes_homogeneous_uniqueness`: planar $C^2$, solenoidal, and
  homogeneous uniqueness corollaries.

## References

* V. A. Solonnikov, *Estimates for solutions of the nonstationary Stokes problem in anisotropic
  Sobolev spaces and estimates for the resolvent of the Stokes operator*, Uspekhi Mat. Nauk
  **58** (2003), no. 2 (350), 123--156.
* V. Kozlov and J. Rossmann, *Asymptotics of solutions of the Navier-Stokes equations near
  edges and vertices*, Math. Nachr. **289** (2016), no. 14--15, 1819--1853.
* V. Kozlov and J. Rossmann, *On the Stokes system in domains with edges*, J. Math. Fluid Mech.
  **22** (2020), art. 22.
* J.-G. Liu, J. Liu, and R. L. Pego, *Stability and convergence of efficient Navier-Stokes
  solvers via a commutator estimate*, Comm. Pure Appl. Math. **60** (2007), no. 10, 1443--1487.
  DOI: `10.1002/cpa.20178`.
* G. P. Galdi, *An Introduction to the Mathematical Theory of the Navier-Stokes Equations*, 2nd ed.,
  Springer Monographs in Mathematics, Springer, 2011. DOI: `10.1007/978-0-387-09620-9`.
* R. Temam, *Navier-Stokes Equations and Nonlinear Functional Analysis*, 2nd ed., SIAM, 1995.
  DOI: `10.1137/1.9781611970050`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TauCeti TauCeti.PDE TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace LineDeriv NNReal Real

namespace PaperLib.Analysis.PDE

/-! ### Section 3: Complex Liu--Liu--Pego Estimate and Velocity `H¹` Absorption -/

section ComplexCommutatorAndH1

variable {d : ℕ}

/-- **Complex Liu--Liu--Pego Stokes pressure commutator estimate**: on any connected bounded
`C^{k,γ}` domain `Ω ⊆ ℝ^d` (`d ≥ 2`, `k ≥ 2`), for every `ε > 0`, there exists `C ≥ 0` such that
every `u ∈ H²(Ω; ℂ^d) ∩ H¹₀(Ω; ℂ^d)` satisfies
`‖𝒫_∇^ℂ(Δ u - ∇(div u))‖² ≤ (1/2 + ε) ‖Δ u‖² + C ‖∇ u‖²`. -/
theorem complex_stokes_pressure_commutator_estimate {k : ℕ} {γ : ℝ} (hk : 2 ≤ k)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedCkHolderDomain k γ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ u : ComplexSobolevHkVec Ω 2, ComplexHasZeroDirichletTrace u →
        ‖complexGradProjectionL (Nat.lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim)
            hΩ.isBoundedLipschitzDomain (complexDivGradSubLaplacianL Ω u)‖ ^ 2 ≤
          (1 / 2 + ε) * ‖complexVecLaplacianL Ω u‖ ^ 2 +
            C * ‖complexVecGradL Ω (complexSobolevHkVecCastLEL Ω (show 1 ≤ 2 by omega) u)‖ ^ 2 := by
  obtain ⟨C, hC, hreal⟩ := stokes_pressure_commutator_estimate hk hΩ hconn hε
  refine ⟨C, hC, fun u hu ↦ ?_⟩
  have h1 := hreal u.ofLp.re hu.1
  have h2 := hreal u.ofLp.im hu.2
  have hLHS : ‖complexGradProjectionL (Nat.lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim)
      hΩ.isBoundedLipschitzDomain (complexDivGradSubLaplacianL Ω u)‖ ^ 2 =
      ‖stokesPressureGradL (Nat.lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim)
        hΩ.isBoundedLipschitzDomain u.ofLp.re‖ ^ 2 +
      ‖stokesPressureGradL (Nat.lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim)
        hΩ.isBoundedLipschitzDomain u.ofLp.im‖ ^ 2 := by
    rw [WithLp.complexification_norm_sq_eq, complexGradProjectionL_re, complexGradProjectionL_im,
      complexDivGradSubLaplacianL_re, complexDivGradSubLaplacianL_im, stokesPressureGradL_apply,
      stokesPressureGradL_apply]
  rw [hLHS, complexVecLaplacianL_norm_sq, complexVecGradL_cast_norm_sq]
  linarith

private lemma norm_value_zeroMean_w12_le {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    {C_PW : ℝ} (hCPW : 0 < C_PW)
    (hPW : ∀ q : W1p volume Ω 2,
      ‖q - constW1p hfin (⨍ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), W1p.value q x)‖ ≤
        C_PW * ‖W1p.gradient q‖)
    (p : W12Complex volume Ω) :
    let p₀ := W12Complex.mk
      (p.re - constW1p hfin (⨍ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), W1p.value p.re x))
      (p.im - constW1p hfin (⨍ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), W1p.value p.im x))
    ‖W12Complex.value p₀‖ ≤ C_PW * ‖complexGradL Ω p‖ := by
  intro p₀
  refine le_of_sq_le_sq ?_ (mul_nonneg hCPW.le (norm_nonneg _))
  have h1 := pow_le_pow_left₀ (norm_nonneg p₀.re) (hPW p.re) 2
  have h2 := pow_le_pow_left₀ (norm_nonneg p₀.im) (hPW p.im) 2
  have hp₀_val := pow_le_pow_left₀ (norm_nonneg _) (norm_W12Complex_value_le Ω p₀) 2
  rw [W12Complex.norm_sq_eq, W12Complex.re_mk, W12Complex.im_mk] at hp₀_val
  rw [mul_pow, complexGradL_norm_sq]
  rw [mul_pow] at h1 h2
  have h12 : ‖p₀.re‖ ^ 2 + ‖p₀.im‖ ^ 2 ≤
      C_PW ^ 2 * (‖W1p.gradient p.re‖ ^ 2 + ‖W1p.gradient p.im‖ ^ 2) := by
    dsimp only [p₀] at h1 h2 ⊢
    linarith only [h1, h2]
  exact hp₀_val.trans h12

private lemma norm_sobolevH1VecValueL_le_grad {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {C_P : ℝ}
    (hPoinc : ∀ v : W1p volume Ω 2, v ∈ w1p0Submodule volume Ω 2 →
      ‖W1p.value v‖ ≤ C_P * ‖W1p.gradient v‖)
    (w : SobolevHkVec Ω 2) (hw : ∀ i : Fin d, HasZeroDirichletTrace (w i)) :
    ‖piLpLpEquiv (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
        (sobolevH1VecValueL (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) w))‖ ^ 2 ≤
      C_P ^ 2 * ‖sobolevGradL (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) w)‖ ^ 2 := by
  let v : SobolevH1Vec Ω := sobolevHkVecCastLEL (show 1 ≤ 2 by omega) w
  have hv : ∀ i : Fin d, v i ∈ w1p0Submodule volume Ω 2 := fun i ↦ by
    change (sobolevHkVecCastLEL (show 1 ≤ 2 by omega) w) i ∈ w1p0Submodule volume Ω 2
    rw [sobolevHkVecCastLEL_apply, wkpCastLEL_one_eq_firstOrderL, Wkp.firstOrderL_apply]
    exact hasZeroDirichletTrace_iff.mp (hw i)
  change ‖piLpLpEquiv (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
      (sobolevH1VecValueL v)‖ ^ 2 ≤ C_P ^ 2 * ‖sobolevGradL v‖ ^ 2
  rw [LinearIsometryEquiv.norm_map, norm_sobolevH1VecValueL_sq_eq, norm_sobolevGradL_sq_eq,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hPoinc (v i) (hv i)) 2

private lemma norm_complexVecH2ValueL_le_grad {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {C_P : ℝ} (hCP : 0 < C_P)
    (hPoinc : ∀ v : W1p volume Ω 2, v ∈ w1p0Submodule volume Ω 2 →
      ‖W1p.value v‖ ≤ C_P * ‖W1p.gradient v‖)
    (u : ComplexSobolevHkVec Ω 2) (hu : ComplexHasZeroDirichletTrace u) :
    ‖complexVecH2ValueL Ω u‖ ≤
      C_P * ‖complexVecGradL Ω (complexSobolevHkVecCastLEL Ω (show 1 ≤ 2 by omega) u)‖ := by
  refine le_of_sq_le_sq ?_ (mul_nonneg hCP.le (norm_nonneg _))
  have hvre := norm_sobolevH1VecValueL_le_grad hPoinc u.ofLp.re hu.1
  have hvim := norm_sobolevH1VecValueL_le_grad hPoinc u.ofLp.im hu.2
  rw [mul_pow, complexVecH2ValueL_norm_sq, complexVecGradL_cast_norm_sq Ω u]
  linarith only [hvre, hvim]

private lemma complex_stokes_h1_inner_identity {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {s : ℂ} (u : ComplexSobolevHkVec Ω 2) (hu : ComplexHasZeroDirichletTrace u)
    (p₀ : W12Complex volume Ω) (f_tilde : ComplexVecL2 Ω)
    (hmom : s • complexVecH2ValueL Ω u + (-complexVecLaplacianL Ω u) + complexGradL Ω p₀ =
      f_tilde) :
    s * ((‖complexVecH2ValueL Ω u‖ ^ 2 : ℝ) : ℂ) +
      ((‖complexVecGradL Ω (complexSobolevHkVecCastLEL Ω (show 1 ≤ 2 by omega) u)‖ ^ 2 : ℝ) :
        ℂ) -
      complexL2Inner Ω (W12Complex.value p₀) (W12Complex.value (complexDivL Ω u)) =
      complexVecL2Inner Ω f_tilde (complexVecH2ValueL Ω u) := by
  subst hmom
  rw [complexVecL2Inner_add_left, complexVecL2Inner_add_left, complexVecL2Inner_smul_left,
    complexVecL2Inner_self, complexVecL2Inner_neg_laplacian_self Ω u hu,
    complexVecL2Inner_grad_eq_neg_div Ω u hu p₀]
  ring

private lemma add_comm_group_momentum_zeroMean {E : Type*} [AddCommGroup E]
    {a b c d d₀ g f : E} (hmom : a - b - c + d = f) (hgd : c = -g) (hd0 : d₀ = d) :
    a + (-b) + d₀ = f - g := by
  subst hgd hd0 hmom
  abel

private lemma add_comm_group_momentum_tilde {E : Type*} [AddCommGroup E]
    {a b c d g f f_tilde : E} (hmom : a - b - c + d = f) (hgd : c = -g)
    (hft : f - g = f_tilde) :
    a - b = f_tilde - d := by
  subst hgd hmom hft
  abel

private lemma add_comm_group_pressure_eq {E : Type*} [AddCommGroup E]
    {a b c d e g f_tilde : E} (htilde : a - b = f_tilde - d) (he : e = b - c) (hgd : c = -g) :
    d = e - g + f_tilde - a := by
  have hd : d = f_tilde - (a - b) := eq_sub_of_add_eq' (by rw [htilde, sub_add_cancel])
  subst he hgd
  rw [hd]
  abel

private lemma complexGradL_mk_sub_const {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) (p : W12Complex volume Ω)
    (c_re c_im : ℝ) :
    complexGradL Ω (W12Complex.mk (p.re - constW1p hfin c_re) (p.im - constW1p hfin c_im)) =
      complexGradL Ω p := by
  apply WithLp.ofLp_injective 2; apply Complexification.ext
  · rw [complexGradL_re, complexGradL_re, W12Complex.re_mk, map_sub, gradientL_constW1p hfin c_re,
      sub_zero]
  · rw [complexGradL_im, complexGradL_im, W12Complex.im_mk, map_sub, gradientL_constW1p hfin c_im,
      sub_zero]

private lemma h1_absorption_real {nu nf np ng C_P C_PW δ : ℝ}
    (hCP : 0 < C_P) (hCPW : 0 < C_PW) (hδ : 0 < δ)
    (_hnu : 0 ≤ nu) (hnf : 0 ≤ nf) (hnp : 0 ≤ np) (hng : 0 ≤ ng)
    (hsq : nu ^ 2 ≤ C_P * nf * nu + C_PW * np * ng) :
    nu ≤ δ * np + C_P * nf + (C_PW / δ) * ng := by
  have hy1 : C_P * nf * nu ≤ (1 / 2 : ℝ) * nu ^ 2 + (1 / 2 : ℝ) * (C_P * nf) ^ 2 := by
    nlinarith only [sq_nonneg (nu - C_P * nf)]
  have hy2 : C_PW * np * ng ≤
      (δ ^ 2 / 2) * np ^ 2 + (C_PW ^ 2 / (2 * δ ^ 2)) * ng ^ 2 := by
    have hmul : 2 * (δ * np) * ((C_PW / δ) * ng) = 2 * (C_PW * np * ng) := by
      field_simp [hδ.ne']
    have h1 : 2 * (C_PW * np * ng) ≤ (δ * np) ^ 2 + ((C_PW / δ) * ng) ^ 2 := by
      nlinarith only [sq_nonneg (δ * np - (C_PW / δ) * ng), hmul]
    have h2 : (δ * np) ^ 2 = 2 * ((δ ^ 2 / 2) * np ^ 2) := by ring
    have h3 : ((C_PW / δ) * ng) ^ 2 = 2 * ((C_PW ^ 2 / (2 * δ ^ 2)) * ng ^ 2) := by
      field_simp [hδ.ne']
    linarith only [h1, h2, h3]
  have hdiv_eq : ((C_PW / δ) * ng) ^ 2 = (C_PW ^ 2 / (2 * δ ^ 2)) * ng ^ 2 * 2 := by
    field_simp [hδ.ne']
  have hsum_sq : nu ^ 2 ≤ (δ * np) ^ 2 + (C_P * nf) ^ 2 + ((C_PW / δ) * ng) ^ 2 := by
    linarith only [hsq, hy1, hy2, hdiv_eq]
  have hpos1 : 0 ≤ δ * np := mul_nonneg hδ.le hnp
  have hpos2 : 0 ≤ C_P * nf := mul_nonneg hCP.le hnf
  have hpos3 : 0 ≤ (C_PW / δ) * ng := by positivity
  have hsq_final : nu ^ 2 ≤ (δ * np + C_P * nf + (C_PW / δ) * ng) ^ 2 := by
    nlinarith only [hsum_sq, mul_nonneg hpos1 hpos2, mul_nonneg hpos1 hpos3,
      mul_nonneg hpos2 hpos3]
  exact le_of_sq_le_sq hsq_final (by positivity)

/-- **A priori `H¹` velocity bound via pressure gradient**: on a connected bounded Lipschitz
domain with Dirichlet Poincaré constant `C_P > 0` and Poincaré--Wirtinger constant `C_PW > 0`,
if `(u, p)` solves `s u - Δ u - ∇(div u) + ∇ p = f` and `-div u = g` with `0 ≤ Re s`, then
setting `f_tilde = f - ∇ g`, for every `δ > 0`,
`‖∇ u‖_{L²} ≤ δ ‖∇ p‖_{L²} + C_P ‖f_tilde‖_{L²} + (C_PW / δ) ‖g‖_{L²}`. -/
theorem complex_stokes_h1_grad_bound {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hLip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {C_P C_PW : ℝ} (hCP : 0 < C_P) (hCPW : 0 < C_PW)
    (hPoinc : ∀ v : W1p volume Ω 2, v ∈ w1p0Submodule volume Ω 2 →
      ‖W1p.value v‖ ≤ C_P * ‖W1p.gradient v‖)
    (hPW : ∀ q : W1p volume Ω 2,
      ‖q - constW1p ((isBoundedLipschitzDomain_iff.mp hLip).1.measure_lt_top (μ := volume))
        (⨍ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), W1p.value q x)‖ ≤
        C_PW * ‖W1p.gradient q‖)
    {s : ℂ} (hs : 0 ≤ s.re) (u : ComplexSobolevHkVec Ω 2) (hu : ComplexHasZeroDirichletTrace u)
    (p : W12Complex volume Ω) (f : ComplexVecL2 Ω) (g : W12Complex volume Ω)
    (hmom : s • complexVecH2ValueL Ω u - complexVecLaplacianL Ω u -
      complexGradL Ω (complexDivL Ω u) + complexGradL Ω p = f)
    (hdiv : -(W12Complex.value (complexDivL Ω u)) = W12Complex.value g)
    {δ : ℝ} (hδ : 0 < δ) :
    ‖complexVecGradL Ω (complexSobolevHkVecCastLEL Ω (show 1 ≤ 2 by omega) u)‖ ≤
      δ * ‖complexGradL Ω p‖ + C_P * ‖f - complexGradL Ω g‖ +
        (C_PW / δ) * ‖W12Complex.value g‖ := by
  have hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤ :=
    (isBoundedLipschitzDomain_iff.mp hLip).1.measure_lt_top
  have hdiv_eq : -complexDivL Ω u = g := W12Complex.ext_value (by
    rw [← W12Complex.valueL_apply, map_neg, W12Complex.valueL_apply, hdiv])
  have hgd : complexGradL Ω (complexDivL Ω u) = -complexGradL Ω g := by
    rw [← hdiv_eq, map_neg, neg_neg]
  generalize hf_tilde : f - complexGradL Ω g = f_tilde
  have hp₀_L2 := norm_value_zeroMean_w12_le hfin hCPW hPW p
  let c_re : ℝ := ⨍ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), W1p.value p.re x
  let c_im : ℝ := ⨍ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), W1p.value p.im x
  have hgrad_p₀ : complexGradL Ω (W12Complex.mk (p.re - constW1p hfin c_re)
      (p.im - constW1p hfin c_im)) = complexGradL Ω p :=
    complexGradL_mk_sub_const hfin p c_re c_im
  have hu_L2 := norm_complexVecH2ValueL_le_grad hCP hPoinc u hu
  have hmom_p0 : s • complexVecH2ValueL Ω u + (-complexVecLaplacianL Ω u) +
      complexGradL Ω (W12Complex.mk (p.re - constW1p hfin c_re)
        (p.im - constW1p hfin c_im)) = f_tilde :=
    (add_comm_group_momentum_zeroMean hmom hgd hgrad_p₀).trans hf_tilde
  have h_id := complex_stokes_h1_inner_identity u hu
    (W12Complex.mk (p.re - constW1p hfin c_re) (p.im - constW1p hfin c_im)) f_tilde hmom_p0
  have hre_id : s.re * ‖complexVecH2ValueL Ω u‖ ^ 2 +
      ‖complexVecGradL Ω (complexSobolevHkVecCastLEL Ω (show 1 ≤ 2 by omega) u)‖ ^ 2 =
      (complexVecL2Inner Ω f_tilde (complexVecH2ValueL Ω u)).re +
      (complexL2Inner Ω (W12Complex.value (W12Complex.mk (p.re - constW1p hfin c_re)
        (p.im - constW1p hfin c_im))) (W12Complex.value (complexDivL Ω u))).re := by
    have h := congrArg Complex.re h_id
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_im, mul_zero, sub_zero] at h
    linarith only [h]
  have hdiv_val : W12Complex.value (complexDivL Ω u) = -W12Complex.value g :=
    neg_eq_iff_eq_neg.mp hdiv
  have hCS1 : (complexVecL2Inner Ω f_tilde (complexVecH2ValueL Ω u)).re ≤
      ‖f_tilde‖ * ‖complexVecH2ValueL Ω u‖ :=
    (Complex.re_le_norm _).trans (norm_complexVecL2Inner_le Ω f_tilde (complexVecH2ValueL Ω u))
  have hCS2 : (complexL2Inner Ω (W12Complex.value (W12Complex.mk (p.re - constW1p hfin c_re)
      (p.im - constW1p hfin c_im))) (W12Complex.value (complexDivL Ω u))).re ≤
      ‖W12Complex.value (W12Complex.mk (p.re - constW1p hfin c_re)
        (p.im - constW1p hfin c_im))‖ * ‖W12Complex.value g‖ := by
    refine (Complex.re_le_norm _).trans ?_
    rw [hdiv_val, complexL2Inner_neg_right, norm_neg]
    exact norm_complexL2Inner_le Ω _ (W12Complex.value g)
  have hgrad_sq_le :
      ‖complexVecGradL Ω (complexSobolevHkVecCastLEL Ω (show 1 ≤ 2 by omega) u)‖ ^ 2 ≤
        C_P * ‖f_tilde‖ *
          ‖complexVecGradL Ω (complexSobolevHkVecCastLEL Ω (show 1 ≤ 2 by omega) u)‖ +
          C_PW * ‖complexGradL Ω p‖ * ‖W12Complex.value g‖ := by
    have hs1 : 0 ≤ s.re * ‖complexVecH2ValueL Ω u‖ ^ 2 := mul_nonneg hs (sq_nonneg _)
    have hm1 := mul_le_mul_of_nonneg_left hu_L2 (norm_nonneg f_tilde)
    have hm2 := mul_le_mul_of_nonneg_right hp₀_L2 (norm_nonneg (W12Complex.value g))
    nlinarith only [hre_id, hCS1, hCS2, hs1, hm1, hm2]
  exact h1_absorption_real hCP hCPW hδ (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (norm_nonneg _) hgrad_sq_le

end ComplexCommutatorAndH1

/-! ### Section 4: Main Resolvent Estimate, Planar Specialization, and Homogeneous Uniqueness -/

section MainResolventTheorem

variable {d : ℕ}

private lemma dirichlet_stokes_absorption_exists {C_P C_PW C_CZ C₁ : ℝ}
    (hCP : 0 < C_P) (hCPW : 0 < C_PW) (hCCZ : 0 < C_CZ) (_hC₁ : 0 ≤ C₁) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (a_u a_su a_lap a_grad_u a_grad_p a_f a_ftilde a_g a_gval a_dual : ℝ),
        0 ≤ a_u → 0 ≤ a_su → 0 ≤ a_lap → 0 ≤ a_grad_u →
        0 ≤ a_grad_p → 0 ≤ a_f → 0 ≤ a_g → 0 ≤ a_dual →
        a_gval ≤ a_g → a_ftilde ≤ a_f + a_g →
        a_su ≤ a_ftilde + a_grad_p →
        a_lap ≤ a_ftilde + a_grad_p →
        a_grad_p ≤ (Real.sqrt 3 / 2) * a_lap + Real.sqrt C₁ * a_grad_u + a_g +
          a_ftilde + C_PW * a_dual →
        (∀ δ : ℝ, 0 < δ → a_grad_u ≤ δ * a_grad_p + C_P * a_ftilde + (C_PW / δ) * a_gval) →
        a_u ≤ C_CZ * a_lap →
        a_u + a_su + a_grad_p ≤ C * (a_f + a_g + a_dual) := by
  let δ := (1 - Real.sqrt 3 / 2) / (2 * (Real.sqrt C₁ + 1))
  let θ := (Real.sqrt 3 / 2) / (1 - Real.sqrt C₁ * δ)
  let K₀ := Real.sqrt C₁ * C_P + 1 + Real.sqrt C₁ * C_PW / δ + 1 + C_PW
  let K₁ := (1 - θ)⁻¹ * (1 + K₀ / (1 - Real.sqrt C₁ * δ))
  let K₂ := θ * K₁ + K₀ / (1 - Real.sqrt C₁ * δ)
  let C := C_CZ * K₁ + 1 + 2 * K₂
  have hsqrt3_lt : Real.sqrt 3 / 2 < 1 := by
    have : Real.sqrt 3 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    linarith
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hC1_delta : Real.sqrt C₁ * δ ≤ (1 - Real.sqrt 3 / 2) / 2 := by
    dsimp only [δ]
    have h1 : Real.sqrt C₁ / (Real.sqrt C₁ + 1) ≤ 1 :=
      (div_le_one (by positivity)).mpr (le_add_of_nonneg_right zero_le_one)
    have heq : Real.sqrt C₁ * ((1 - Real.sqrt 3 / 2) / (2 * (Real.sqrt C₁ + 1))) =
        (Real.sqrt C₁ / (Real.sqrt C₁ + 1)) * ((1 - Real.sqrt 3 / 2) / 2) := by
      field_simp
    rw [heq]
    calc (Real.sqrt C₁ / (Real.sqrt C₁ + 1)) * ((1 - Real.sqrt 3 / 2) / 2)
        ≤ 1 * ((1 - Real.sqrt 3 / 2) / 2) := mul_le_mul_of_nonneg_right h1 (by linarith)
      _ = (1 - Real.sqrt 3 / 2) / 2 := one_mul _
  have h1m_pos : 0 < 1 - Real.sqrt C₁ * δ := by linarith [Real.sqrt_nonneg 3]
  have hθ_nonneg : 0 ≤ θ := by dsimp only [θ]; positivity
  have h1mθ_pos : 0 < 1 - θ := by
    have heq : 1 - θ = (1 - Real.sqrt C₁ * δ - Real.sqrt 3 / 2) / (1 - Real.sqrt C₁ * δ) := by
      dsimp only [θ]; field_simp [h1m_pos.ne']
    rw [heq]; exact div_pos (by linarith) h1m_pos
  have hK₀ : 0 ≤ K₀ := by dsimp only [K₀]; positivity
  have hK₁ : 0 < K₁ := by dsimp only [K₁]; positivity
  have hK₂ : 0 < K₂ := by dsimp only [K₂]; positivity
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC_pos, fun a_u a_su a_lap a_grad_u a_grad_p a_f a_ftilde a_g a_gval a_dual
      _ha_u _ha_su _ha_lap _ha_grad_u _ha_grad_p ha_f ha_g ha_dual hg_val hft_le hstep1_s
      hstep1_lap hstep2 hh1 hcz ↦ ?_⟩
  let D := a_f + a_g + a_dual
  have hft_D : a_ftilde ≤ D := by dsimp only [D]; linarith only [hft_le, ha_dual]
  have h1_bd := hh1 δ hδ
  let R₁ := (Real.sqrt C₁ * C_P + 1) * a_ftilde +
    (Real.sqrt C₁ * C_PW / δ + 1) * a_g + C_PW * a_dual
  have hR1_le : R₁ ≤ K₀ * D := by
    have ha := mul_le_mul_of_nonneg_left hft_D (by positivity : 0 ≤ Real.sqrt C₁ * C_P + 1)
    have hb := mul_le_mul_of_nonneg_left
      (show a_g ≤ D by dsimp only [D]; linarith only [ha_f, ha_dual])
      (by positivity : 0 ≤ Real.sqrt C₁ * C_PW / δ + 1)
    have hc := mul_le_mul_of_nonneg_left
      (show a_dual ≤ D by dsimp only [D]; linarith only [ha_f, ha_g])
      hCPW.le
    dsimp only [R₁, K₀]; linarith only [ha, hb, hc]
  have hstep3_mul : (1 - Real.sqrt C₁ * δ) * a_grad_p ≤ (Real.sqrt 3 / 2) * a_lap + R₁ := by
    have hsub1 := mul_le_mul_of_nonneg_left h1_bd (Real.sqrt_nonneg C₁)
    have hsub2 := mul_le_mul_of_nonneg_left hg_val (by positivity : 0 ≤ Real.sqrt C₁ * (C_PW / δ))
    dsimp only [R₁]
    linarith only [hstep2, hsub1, hsub2, show Real.sqrt C₁ * (C_PW / δ * a_g) =
      (Real.sqrt C₁ * C_PW / δ) * a_g by ring]
  have hstep3 : a_grad_p ≤ θ * a_lap + R₁ / (1 - Real.sqrt C₁ * δ) := by
    have hdiv_le : a_grad_p ≤ ((Real.sqrt 3 / 2) * a_lap + R₁) / (1 - Real.sqrt C₁ * δ) :=
      (le_div_iff₀ h1m_pos).mpr (by linarith only [hstep3_mul])
    refine hdiv_le.trans_eq (by dsimp only [θ]; ring)
  have hlap_mul : (1 - θ) * a_lap ≤ a_ftilde + R₁ / (1 - Real.sqrt C₁ * δ) := by
    linarith only [hstep1_lap, hstep3]
  have hdiv_R1 : R₁ / (1 - Real.sqrt C₁ * δ) ≤ (K₀ / (1 - Real.sqrt C₁ * δ)) * D := by
    have h := div_le_div_of_nonneg_right hR1_le h1m_pos.le
    have hmul : (K₀ * D) / (1 - Real.sqrt C₁ * δ) = (K₀ / (1 - Real.sqrt C₁ * δ)) * D := by ring
    linarith only [h, hmul]
  have hlap_D : a_lap ≤ K₁ * D := by
    have h1 : a_ftilde + R₁ / (1 - Real.sqrt C₁ * δ) ≤
        (1 + K₀ / (1 - Real.sqrt C₁ * δ)) * D := by linarith only [hft_D, hdiv_R1]
    have h2 : a_lap ≤ (1 - θ)⁻¹ * (a_ftilde + R₁ / (1 - Real.sqrt C₁ * δ)) :=
      (le_inv_mul_iff₀ h1mθ_pos).mpr hlap_mul
    have h3 : (1 - θ)⁻¹ * (a_ftilde + R₁ / (1 - Real.sqrt C₁ * δ)) ≤
        (1 - θ)⁻¹ * ((1 + K₀ / (1 - Real.sqrt C₁ * δ)) * D) :=
      mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr h1mθ_pos.le)
    exact h2.trans (h3.trans_eq (by dsimp only [K₁]; ring))
  have hgradp_D : a_grad_p ≤ K₂ * D := by
    have hth := mul_le_mul_of_nonneg_left hlap_D hθ_nonneg
    dsimp only [K₂]; linarith only [hstep3, hth, hdiv_R1]
  have hu_D : a_u ≤ (C_CZ * K₁) * D :=
    hcz.trans ((mul_le_mul_of_nonneg_left hlap_D hCCZ.le).trans_eq (by ring))
  have hs_D : a_su ≤ (1 + K₂) * D := by linarith only [hstep1_s, hft_D, hgradp_D]
  dsimp only [C, D] at hu_D hs_D hgradp_D ⊢
  linarith only [hu_D, hs_D, hgradp_D]

private lemma complexGradL_pressure_decomp (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hLip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (s : ℂ) (u : ComplexSobolevHkVec Ω 2) (p g : W12Complex volume Ω) (f_tilde : ComplexVecL2 Ω)
    (hmom_tilde : s • complexVecH2ValueL Ω u - complexVecLaplacianL Ω u =
      f_tilde - complexGradL Ω p)
    (hgd : complexGradL Ω (complexDivL Ω u) = -complexGradL Ω g) :
    complexGradL Ω p =
      complexGradProjectionL hd hLip (complexDivGradSubLaplacianL Ω u) - complexGradL Ω g +
        complexGradProjectionL hd hLip f_tilde -
        s • complexGradProjectionL hd hLip (complexVecH2ValueL Ω u) := by
  have heq := add_comm_group_pressure_eq hmom_tilde
    (complexDivGradSubLaplacianL_apply Ω u) hgd
  have hap := congrArg (complexGradProjectionL hd hLip) heq
  rw [complexGradProjectionL_grad hd hLip p] at hap
  rw [hap, map_sub, map_add, map_sub, complexGradProjectionL_grad hd hLip g, map_smul]

private lemma norm_sub_add_sub_le {E : Type*} [SeminormedAddCommGroup E] (a b c d : E) :
    ‖a - b + c - d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ :=
  (norm_sub_le (a - b + c) d).trans
    (add_le_add ((norm_add_le (a - b) c).trans (add_le_add (norm_sub_le a b) le_rfl)) le_rfl)

private lemma norm_complexSobolevHkVec_le_laplacian {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {C_CZ : ℝ} (hCCZ : 0 < C_CZ)
    (hCZ : ∀ w : SobolevHkVec Ω 2, (∀ i : Fin d, HasZeroDirichletTrace (w i)) →
      ‖w‖ ≤ C_CZ * ‖vecRealLaplacianL w‖)
    (u : ComplexSobolevHkVec Ω 2) (hu : ComplexHasZeroDirichletTrace u) :
    ‖u‖ ≤ C_CZ * ‖complexVecLaplacianL Ω u‖ := by
  refine le_of_sq_le_sq ?_ (mul_nonneg hCCZ.le (norm_nonneg _))
  rw [WithLp.complexification_norm_sq_eq, mul_pow, complexVecLaplacianL_norm_sq]
  have h1 := pow_le_pow_left₀ (norm_nonneg u.ofLp.re) (hCZ u.ofLp.re hu.1) 2
  have h2 := pow_le_pow_left₀ (norm_nonneg u.ofLp.im) (hCZ u.ofLp.im hu.2) 2
  rw [mul_pow] at h1 h2
  linarith only [h1, h2]

private lemma dirichlet_stokes_step2_bound (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hLip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {C_PW C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    {u : ComplexSobolevHkVec Ω 2} {g : W12Complex volume Ω}
    (hLLP : ‖complexGradProjectionL hd hLip (complexDivGradSubLaplacianL Ω u)‖ ^ 2 ≤
      (1 / 2 + 1 / 4 : ℝ) * ‖complexVecLaplacianL Ω u‖ ^ 2 +
        C₁ * ‖complexVecGradL Ω (complexSobolevHkVecCastLEL Ω (show 1 ≤ 2 by omega) u)‖ ^ 2)
    (hPu_le : ‖complexGradProjectionL hd hLip (complexVecH2ValueL Ω u)‖ ≤
      C_PW * ‖complexH1DualFunctional Ω (W12Complex.value g)‖)
    {s : ℂ} (p : W12Complex volume Ω) (f_tilde : ComplexVecL2 Ω)
    (hp_proj_eq : complexGradL Ω p =
      complexGradProjectionL hd hLip (complexDivGradSubLaplacianL Ω u) - complexGradL Ω g +
        complexGradProjectionL hd hLip f_tilde -
        s • complexGradProjectionL hd hLip (complexVecH2ValueL Ω u)) :
    ‖complexGradL Ω p‖ ≤
      (Real.sqrt 3 / 2) * ‖complexVecLaplacianL Ω u‖ +
        Real.sqrt C₁ *
          ‖complexVecGradL Ω (complexSobolevHkVecCastLEL Ω (show 1 ≤ 2 by omega) u)‖ +
        ‖g‖ + ‖f_tilde‖ + C_PW * (‖s‖ * ‖complexH1DualFunctional Ω (W12Complex.value g)‖) := by
  have hLLP_norm : ‖complexGradProjectionL hd hLip (complexDivGradSubLaplacianL Ω u)‖ ≤
      (Real.sqrt 3 / 2) * ‖complexVecLaplacianL Ω u‖ +
        Real.sqrt C₁ *
          ‖complexVecGradL Ω (complexSobolevHkVecCastLEL Ω (show 1 ≤ 2 by omega) u)‖ := by
    rw [show (1 / 2 + 1 / 4 : ℝ) = (Real.sqrt 3 / 2) ^ 2 by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num] at hLLP
    refine le_of_sq_le_sq ?_ (by positivity)
    have hcross : 0 ≤ 2 * ((Real.sqrt 3 / 2) * ‖complexVecLaplacianL Ω u‖) *
        (Real.sqrt C₁ *
          ‖complexVecGradL Ω (complexSobolevHkVecCastLEL Ω (show 1 ≤ 2 by omega) u)‖) := by
      positivity
    calc ‖complexGradProjectionL hd hLip (complexDivGradSubLaplacianL Ω u)‖ ^ 2
        ≤ (Real.sqrt 3 / 2) ^ 2 * ‖complexVecLaplacianL Ω u‖ ^ 2 +
            C₁ * ‖complexVecGradL Ω (complexSobolevHkVecCastLEL Ω (show 1 ≤ 2 by omega) u)‖ ^ 2 :=
          hLLP
      _ = ((Real.sqrt 3 / 2) * ‖complexVecLaplacianL Ω u‖) ^ 2 +
            (Real.sqrt C₁ *
              ‖complexVecGradL Ω (complexSobolevHkVecCastLEL Ω (show 1 ≤ 2 by omega) u)‖) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hC₁]
      _ ≤ _ := by linarith only [hcross]
  have hgrad_g_le := norm_complexGradL_le Ω g
  have hP_f := norm_complexGradProjectionL_le hd hLip f_tilde
  have hP_u : ‖s • complexGradProjectionL hd hLip (complexVecH2ValueL Ω u)‖ ≤
      C_PW * (‖s‖ * ‖complexH1DualFunctional Ω (W12Complex.value g)‖) := by
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left hPu_le (norm_nonneg s)).trans_eq (by ring)
  have ht0 := norm_sub_add_sub_le
    (complexGradProjectionL hd hLip (complexDivGradSubLaplacianL Ω u))
    (complexGradL Ω g)
    (complexGradProjectionL hd hLip f_tilde)
    (s • complexGradProjectionL hd hLip (complexVecH2ValueL Ω u))
  rw [← hp_proj_eq] at ht0
  linarith only [ht0, hLLP_norm, hgrad_g_le, hP_f, hP_u]

private lemma dirichlet_stokes_resolvent_core (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hLip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {C_P C_PW C_CZ C₁ C : ℝ}
    (hCP : 0 < C_P) (hCPW : 0 < C_PW) (_hCCZ : 0 < C_CZ) (hC₁ : 0 ≤ C₁)
    (hPoinc : ∀ v : W1p volume Ω 2, v ∈ w1p0Submodule volume Ω 2 →
      ‖W1p.value v‖ ≤ C_P * ‖W1p.gradient v‖)
    (hPW : ∀ q : W1p volume Ω 2,
      ‖q - constW1p ((isBoundedLipschitzDomain_iff.mp hLip).1.measure_lt_top (μ := volume))
        (⨍ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), W1p.value q x)‖ ≤
        C_PW * ‖W1p.gradient q‖)
    (hCZ : ∀ w : SobolevHkVec Ω 2, (∀ i : Fin d, HasZeroDirichletTrace (w i)) →
      ‖w‖ ≤ C_CZ * ‖vecRealLaplacianL w‖)
    (hLLP : ∀ u : ComplexSobolevHkVec Ω 2, ComplexHasZeroDirichletTrace u →
      ‖complexGradProjectionL hd hLip (complexDivGradSubLaplacianL Ω u)‖ ^ 2 ≤
        (1 / 2 + 1 / 4 : ℝ) * ‖complexVecLaplacianL Ω u‖ ^ 2 +
          C₁ * ‖complexVecGradL Ω (complexSobolevHkVecCastLEL Ω (show 1 ≤ 2 by omega) u)‖ ^ 2)
    (halg : ∀ (a_u a_su a_lap a_grad_u a_grad_p a_f a_ftilde a_g a_gval a_dual : ℝ),
      0 ≤ a_u → 0 ≤ a_su → 0 ≤ a_lap → 0 ≤ a_grad_u →
      0 ≤ a_grad_p → 0 ≤ a_f → 0 ≤ a_g → 0 ≤ a_dual →
      a_gval ≤ a_g → a_ftilde ≤ a_f + a_g →
      a_su ≤ a_ftilde + a_grad_p →
      a_lap ≤ a_ftilde + a_grad_p →
      a_grad_p ≤ (Real.sqrt 3 / 2) * a_lap + Real.sqrt C₁ * a_grad_u + a_g +
        a_ftilde + C_PW * a_dual →
      (∀ δ : ℝ, 0 < δ → a_grad_u ≤ δ * a_grad_p + C_P * a_ftilde + (C_PW / δ) * a_gval) →
      a_u ≤ C_CZ * a_lap →
      a_u + a_su + a_grad_p ≤ C * (a_f + a_g + a_dual))
    (s : ℂ) (hs : 0 ≤ s.re) (u : ComplexSobolevHkVec Ω 2) (hu : ComplexHasZeroDirichletTrace u)
    (p : W12Complex volume Ω) (f f_tilde : ComplexVecL2 Ω) (g : W12Complex volume Ω)
    (hf_tilde : f - complexGradL Ω g = f_tilde)
    (hmom : s • complexVecH2ValueL Ω u - complexVecLaplacianL Ω u -
      complexGradL Ω (complexDivL Ω u) + complexGradL Ω p = f)
    (hdiv : -(W12Complex.value (complexDivL Ω u)) = W12Complex.value g) :
    ‖u‖ + ‖s‖ * ‖complexVecH2ValueL Ω u‖ + ‖complexGradL Ω p‖ ≤
      C * (‖f‖ + ‖g‖ + ‖s‖ * ‖complexH1DualFunctional Ω (W12Complex.value g)‖) := by
  have _ := hconn
  have hdiv_eq : -complexDivL Ω u = g := W12Complex.ext_value (by
    rw [← W12Complex.valueL_apply, map_neg, W12Complex.valueL_apply, hdiv])
  have hgd : complexGradL Ω (complexDivL Ω u) = -complexGradL Ω g := by
    rw [← hdiv_eq, map_neg, neg_neg]
  have hmom_tilde : s • complexVecH2ValueL Ω u - complexVecLaplacianL Ω u =
      f_tilde - complexGradL Ω p :=
    add_comm_group_momentum_tilde hmom hgd hf_tilde
  have hf_tilde_le : ‖f_tilde‖ ≤ ‖f‖ + ‖g‖ := by
    rw [← hf_tilde]
    exact (norm_sub_le f (complexGradL Ω g)).trans (add_le_add le_rfl (norm_complexGradL_le Ω g))
  have hstep1_s : ‖s‖ * ‖complexVecH2ValueL Ω u‖ ≤ ‖f_tilde‖ + ‖complexGradL Ω p‖ :=
    (norm_smul_value_le_smul_sub_complexVecLaplacianL Ω u hu hs).trans
      ((congrArg norm hmom_tilde).trans_le (norm_sub_le f_tilde (complexGradL Ω p)))
  have hstep1_lap : ‖complexVecLaplacianL Ω u‖ ≤ ‖f_tilde‖ + ‖complexGradL Ω p‖ :=
    (norm_laplacian_le_smul_sub_complexVecLaplacianL Ω u hu hs).trans
      ((congrArg norm hmom_tilde).trans_le (norm_sub_le f_tilde (complexGradL Ω p)))
  have hPu_le := norm_complexGradProjectionL_value_le hd hLip hCPW hPW u hu
  rw [hdiv_eq] at hPu_le
  have hstep2 := dirichlet_stokes_step2_bound hd hLip hC₁ (hLLP u hu) hPu_le p f_tilde
    (complexGradL_pressure_decomp hd hLip s u p g f_tilde hmom_tilde hgd)
  have hu_CZ := norm_complexSobolevHkVec_le_laplacian _hCCZ hCZ u hu
  have hh1 : ∀ δ' : ℝ, 0 < δ' →
      ‖complexVecGradL Ω (complexSobolevHkVecCastLEL Ω (show 1 ≤ 2 by omega) u)‖ ≤
        δ' * ‖complexGradL Ω p‖ + C_P * ‖f_tilde‖ + (C_PW / δ') * ‖W12Complex.value g‖ := by
    intro δ' hδ'
    have hb := complex_stokes_h1_grad_bound hLip hCP hCPW hPoinc hPW hs u hu p f g hmom hdiv hδ'
    rwa [hf_tilde] at hb
  exact halg ‖u‖ (‖s‖ * ‖complexVecH2ValueL Ω u‖) ‖complexVecLaplacianL Ω u‖
    ‖complexVecGradL Ω (complexSobolevHkVecCastLEL Ω (show 1 ≤ 2 by omega) u)‖
    ‖complexGradL Ω p‖ ‖f‖ ‖f_tilde‖ ‖g‖ ‖W12Complex.value g‖
    (‖s‖ * ‖complexH1DualFunctional Ω (W12Complex.value g)‖)
    (norm_nonneg _) (by positivity) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (norm_nonneg _) (norm_nonneg _) (by positivity)
    (norm_W12Complex_value_le Ω g) hf_tilde_le hstep1_s hstep1_lap hstep2 hh1 hu_CZ

/-- **Parameter-dependent Dirichlet Stokes resolvent estimate on connected bounded `C^{k,γ}`
domains (`k ≥ 2`, `d ≥ 2`)**: there exists `C > 0` depending only on `(Ω, d, k, γ)` such that
for every `s ∈ ℂ` with `0 ≤ Re s` and every `(u, p) ∈ (H²(Ω; ℂ^d) ∩ H¹₀(Ω; ℂ^d)) × H¹(Ω; ℂ)`,
`f ∈ L²(Ω; ℂ^d)`, and `g ∈ H¹(Ω; ℂ)` solving
`s u - Δ u - ∇(div u) + ∇ p = f` and `-div u = g` a.e. in `Ω`,
`‖u‖_{H²} + |s| ‖u‖_{L²} + ‖∇ p‖_{L²} ≤ C (‖f‖_{L²} + ‖g‖_{H¹} + |s| ‖g‖_{(H¹)*})`. -/
theorem dirichlet_stokes_resolvent_estimate {k : ℕ} {γ : ℝ} (hk : 2 ≤ k)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedCkHolderDomain k γ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (s : ℂ), 0 ≤ s.re →
        ∀ (u : ComplexSobolevHkVec Ω 2), ComplexHasZeroDirichletTrace u →
          ∀ (p : W12Complex volume Ω) (f : ComplexVecL2 Ω) (g : W12Complex volume Ω),
            s • complexVecH2ValueL Ω u - complexVecLaplacianL Ω u -
              complexGradL Ω (complexDivL Ω u) + complexGradL Ω p = f →
            -(W12Complex.value (complexDivL Ω u)) = W12Complex.value g →
            ‖u‖ + ‖s‖ * ‖complexVecH2ValueL Ω u‖ + ‖complexGradL Ω p‖ ≤
              C * (‖f‖ + ‖g‖ + ‖s‖ * ‖complexH1DualFunctional Ω (W12Complex.value g)‖) := by
  have hd : 0 < d := Nat.lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim
  have hLip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    hΩ.isBoundedLipschitzDomain
  exact
    (PaperLib.Analysis.EllipticPDE.IsC11Domain.exists_poincare_w1p0
      (hΩ.isC11Domain hk) (p := 2)).elim fun C_P ⟨hCP, hPoinc⟩ ↦
    (exists_poincare_wirtinger_connected_w1p hd hLip hconn).elim fun C_PW ⟨hCPW, hPW⟩ ↦
    (exists_w22_norm_le_vecRealLaplacianL_of_hasZeroDirichletTrace hk hΩ).elim
      fun C_CZ ⟨hCCZ, hCZ⟩ ↦
    (complex_stokes_pressure_commutator_estimate hk hΩ hconn
      (by norm_num : (0 : ℝ) < 1 / 4)).elim fun C₁ ⟨hC₁, hLLP⟩ ↦
    (dirichlet_stokes_absorption_exists hCP hCPW hCCZ hC₁).elim fun C ⟨hC, halg⟩ ↦
    ⟨C, hC, fun s hs u hu p f g hmom hdiv ↦
      dirichlet_stokes_resolvent_core hd hLip hconn hCP hCPW hCCZ hC₁ hPoinc hPW hCZ hLLP halg
        s hs u hu p f (f - complexGradL Ω g) g rfl hmom hdiv⟩

/-- **Planar `C²` Dirichlet Stokes resolvent estimate**: specialization of
`dirichlet_stokes_resolvent_estimate` to connected bounded `C²` domains `Ω ⊆ ℝ²` and `s ≠ 0`
with `0 ≤ Re s`. -/
theorem planar_c2_dirichlet_stokes_resolvent_estimate
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsBoundedCkHolderDomain 2 0 (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (s : ℂ), 0 ≤ s.re → s ≠ 0 →
        ∀ (u : ComplexSobolevHkVec Ω 2), ComplexHasZeroDirichletTrace u →
          ∀ (p : W12Complex volume Ω) (f : ComplexVecL2 Ω) (g : W12Complex volume Ω),
            s • complexVecH2ValueL Ω u - complexVecLaplacianL Ω u -
              complexGradL Ω (complexDivL Ω u) + complexGradL Ω p = f →
            -(W12Complex.value (complexDivL Ω u)) = W12Complex.value g →
            ‖u‖ + ‖s‖ * ‖complexVecH2ValueL Ω u‖ + ‖complexGradL Ω p‖ ≤
              C * (‖f‖ + ‖g‖ + ‖s‖ * ‖complexH1DualFunctional Ω (W12Complex.value g)‖) := by
  obtain ⟨C, hC, hest⟩ := dirichlet_stokes_resolvent_estimate (le_refl 2) hΩ hconn
  exact ⟨C, hC, fun s hs _ u hu p f g hmom hdiv ↦ hest s hs u hu p f g hmom hdiv⟩

/-- **Solenoidal specialization (Corollary 2(a))**: under `div u = 0` a.e. in `Ω`,
`‖u‖_{H²(Ω)} + |s| ‖u‖_{L²(Ω)} + ‖∇ p‖_{L²(Ω)} ≤ C ‖f‖_{L²(Ω)}`. -/
theorem dirichlet_stokes_resolvent_estimate_solenoidal {k : ℕ} {γ : ℝ} (hk : 2 ≤ k)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedCkHolderDomain k γ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (s : ℂ), 0 ≤ s.re →
        ∀ (u : ComplexSobolevHkVec Ω 2), ComplexHasZeroDirichletTrace u →
          ∀ (p : W12Complex volume Ω) (f : ComplexVecL2 Ω),
            s • complexVecH2ValueL Ω u - complexVecLaplacianL Ω u -
              complexGradL Ω (complexDivL Ω u) + complexGradL Ω p = f →
            W12Complex.value (complexDivL Ω u) = 0 →
            ‖u‖ + ‖s‖ * ‖complexVecH2ValueL Ω u‖ + ‖complexGradL Ω p‖ ≤ C * ‖f‖ := by
  obtain ⟨C, hC, hest⟩ := dirichlet_stokes_resolvent_estimate hk hΩ hconn
  refine ⟨C, hC, fun s hs u hu p f hmom hdiv0 ↦ ?_⟩
  have heq0 : -(W12Complex.value (complexDivL Ω u)) =
      W12Complex.value (0 : W12Complex volume Ω) := by
    rw [hdiv0, neg_zero, ← W12Complex.valueL_apply, map_zero]
  have h := hest s hs u hu p f 0 hmom heq0
  have hval0 : W12Complex.value (0 : W12Complex volume Ω) = 0 := by
    rw [← W12Complex.valueL_apply, map_zero]
  have hdual0 : complexH1DualFunctional Ω (W12Complex.value (0 : W12Complex volume Ω)) = 0 := by
    ext φ
    rw [complexH1DualFunctional_apply, hval0, zero_apply]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))] with
      x hx
    rw [hx, Pi.zero_apply, zero_mul]
  rw [hdual0, ContinuousLinearMap.opNorm_zero, mul_zero, add_zero, norm_zero, add_zero] at h
  exact h

/-- **Homogeneous uniqueness (Corollary 2(b))**: if `f = 0` and `g = 0` a.e. in `Ω`, then `u = 0`,
`∇ p = 0`, and `p` is equal a.e. in `Ω` to a constant `c ∈ ℂ`. -/
theorem dirichlet_stokes_homogeneous_uniqueness {k : ℕ} {γ : ℝ} (hk : 2 ≤ k)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedCkHolderDomain k γ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {s : ℂ} (hs : 0 ≤ s.re)
    {u : ComplexSobolevHkVec Ω 2} (hu : ComplexHasZeroDirichletTrace u)
    {p : W12Complex volume Ω}
    (hmom : s • complexVecH2ValueL Ω u - complexVecLaplacianL Ω u -
      complexGradL Ω (complexDivL Ω u) + complexGradL Ω p = 0)
    (hdiv : W12Complex.value (complexDivL Ω u) = 0) :
    u = 0 ∧ complexGradL Ω p = 0 ∧
      ∃ c : ℂ, (W12Complex.value p : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] fun _ ↦ c := by
  obtain ⟨C, _, hsol⟩ := dirichlet_stokes_resolvent_estimate_solenoidal hk hΩ hconn
  have hle0 := hsol s hs u hu p 0 hmom hdiv
  rw [norm_zero, mul_zero] at hle0
  have h1 : ‖u‖ ≤ 0 := by
    linarith only [hle0, norm_nonneg (complexVecH2ValueL Ω u),
      norm_nonneg (complexGradL Ω p),
      mul_nonneg (norm_nonneg s) (norm_nonneg (complexVecH2ValueL Ω u))]
  have h2 : ‖complexGradL Ω p‖ ≤ 0 := by
    linarith only [hle0, norm_nonneg u,
      mul_nonneg (norm_nonneg s) (norm_nonneg (complexVecH2ValueL Ω u))]
  have hu0 : u = 0 := norm_eq_zero.mp (le_antisymm h1 (norm_nonneg u))
  have hgp0 : complexGradL Ω p = 0 := norm_eq_zero.mp (le_antisymm h2 (norm_nonneg _))
  have hd : 0 < d := Nat.lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim
  have hLip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    hΩ.isBoundedLipschitzDomain
  have hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤ :=
    (isBoundedLipschitzDomain_iff.mp hLip).1.measure_lt_top
  obtain ⟨C_PW, _, hPW⟩ := exists_poincare_wirtinger_connected_w1p hd hLip hconn
  have hgrad_re : W1p.gradient p.re = 0 := by
    have h := congrArg (fun x : ComplexVecL2 Ω ↦ x.ofLp.re) hgp0
    rwa [complexGradL_re, W1p.gradientL_apply, WithLp.ofLp_zero, Complexification.zero_re] at h
  have hgrad_im : W1p.gradient p.im = 0 := by
    have h := congrArg (fun x : ComplexVecL2 Ω ↦ x.ofLp.im) hgp0
    rwa [complexGradL_im, W1p.gradientL_apply, WithLp.ofLp_zero, Complexification.zero_im] at h
  let c_re : ℝ := ⨍ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), W1p.value p.re x
  let c_im : ℝ := ⨍ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), W1p.value p.im x
  have hpre : p.re = constW1p hfin c_re := by
    have hle := hPW p.re
    rw [hgrad_re, norm_zero, mul_zero] at hle
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))
  have hpim : p.im = constW1p hfin c_im := by
    have hle := hPW p.im
    rw [hgrad_im, norm_zero, mul_zero] at hle
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))
  refine ⟨hu0, hgp0, (c_re : ℂ) + Complex.I * (c_im : ℂ), ?_⟩
  filter_upwards [W12Complex.value_apply_ae p, value_constW1p_ae hfin c_re,
    value_constW1p_ae hfin c_im] with x hx hr hi
  rw [hx, hpre, hpim, hr, hi]

end MainResolventTheorem

end PaperLib.Analysis.PDE

end

end
