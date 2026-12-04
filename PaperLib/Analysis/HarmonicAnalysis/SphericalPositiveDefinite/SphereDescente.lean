module

public import PaperLib.Analysis.HarmonicAnalysis.SphericalPositiveDefinite.SchoenbergSphere

import PaperLib.Analysis.MvPolynomial.SphericalZonal
import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerKernel
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Beatson–zu Castell $C^1$ Spherical Descente Operator on $\mathbb{S}^d$

Establishes the spherical derivative-shift identity and *descente* theorem (Beatson and zu Castell
2017, Theorem 2.3) for $C^1([-1, 1])$ geodesically isotropic positive-definite functions on unit
spheres $\mathbb{S}^d \subset \mathbb{R}^{d+1}$ ($d \ge 1$), proved under standard Lean axioms:

1. **Spherical Gegenbauer derivative shift**
   `PaperLib.InnerProductSpace.derivative_sphericalGegenbauerPoly`:
   $(P_{n+1}^{(d+1)})' = \frac{(n + 1)(n + d)}{d}\,P_n^{(d+3)}$ uniformly for all $d \ge 1$.
2. **Coefficient-shift identity**
   `PaperLib.InnerProductSpace.sphereRenormGegenbauerCoeff_deriv_eq`:
   for any $\psi \in C^1([-1, 1])$ with derivative $\psi'$, the degree-$n$ Szegő coefficient of
   $\psi'$ on $\mathbb{S}^{d+2}$ equals $\delta_{(d-1)/2}$ times the degree-$(n + 1)$ Szegő
   coefficient of $\psi$ on $\mathbb{S}^d$, proved uniformly for all $d \ge 1$ via $[0, \pi]$
   Sturm–Liouville integration by parts.
3. **Spherical *descente* theorem** `PaperLib.InnerProductSpace.IsSpherePositiveDefinite.deriv`:
   if $\psi \in \mathcal{P}(\mathbb{S}^d)$ is $C^1$ on $[-1, 1]$, then $\psi' \in
   \mathcal{P}(\mathbb{S}^{d+2})$.

## Main declarations

* `PaperLib.InnerProductSpace.derivative_sphericalGegenbauerPoly`,
  `PaperLib.InnerProductSpace.sphereRenormGegenbauerCoeff_deriv_eq`,
  `PaperLib.InnerProductSpace.IsSpherePositiveDefinite.deriv`.

## References

* Kendall Atkinson and Weimin Han, *Spherical Harmonics and Approximations on the Unit Sphere: An
  Introduction*, Springer, 2012, `doi:10.1007/978-3-642-25983-8`.
* Gábor Szegő, *Orthogonal Polynomials*, Colloquium Publications, vol. 23, American Mathematical
  Society, 1939, `doi:10.1090/coll/023`.
* D. Daley and E. Porcu, *Dimension walks and Schoenberg spectral measures*, Proceedings of the
  American Mathematical Society (2014), `doi:10.1090/s0002-9939-2014-11894-6`.
* Christian Berg and Emilio Porcu, *From Schoenberg Coefficients to Schoenberg Functions*,
  Constructive Approximation (2016), `doi:10.1007/s00365-016-9323-9`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric PaperLib.Polynomial Polynomial Set TauCeti.Probability
open scoped Nat Real RealInnerProductSpace

namespace PaperLib.InnerProductSpace

open _root_.InnerProductSpace

/-- Uniform derivative shift identity for normalized spherical Gegenbauer polynomials (`1 ≤ d`):
`(P_{n+1}^{(d+1)})' = C (((n + 1) * (n + d)) / d) * P_n^{(d+3)}`. -/
theorem derivative_sphericalGegenbauerPoly {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    (sphericalGegenbauerPoly ℝ (d + 1) (n + 1)).derivative =
      C (((n : ℝ) + 1) * ((n : ℝ) + (d : ℝ)) / (d : ℝ)) *
        sphericalGegenbauerPoly ℝ (d + 3) n := by
  have hd_real : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hlam : 0 ≤ ((d : ℝ) - 1) / 2 := by linarith
  let α : ℝ := ((renormGegenbauerPoly (((d : ℝ) - 1) / 2) (n + 1)).eval 1)⁻¹ *
      deltaGegenbauer (((d : ℝ) - 1) / 2) *
      (renormGegenbauerPoly ((((d + 2 : ℕ) : ℝ) - 1) / 2) n).eval 1
  have hderiv : (sphericalGegenbauerPoly ℝ (d + 1) (n + 1)).derivative =
      C α * sphericalGegenbauerPoly ℝ (d + 3) n := by
    rw [sphericalGegenbauerPoly_eq_C_inv_mul_renormGegenbauerPoly hd (n + 1),
      derivative_C_mul, derivative_renormGegenbauerPoly hlam n,
      show (((d : ℝ) - 1) / 2) + 1 = (((d + 2 : ℕ) : ℝ) - 1) / 2 by push_cast; ring,
      renormGegenbauerPoly_eq_C_mul_sphericalGegenbauerPoly (by omega : 1 ≤ d + 2) n,
      show d + 2 + 1 = d + 3 by omega]
    simp only [map_mul, α]
    ring
  have hα : α = ((n : ℝ) + 1) * ((n : ℝ) + (d : ℝ)) / (d : ℝ) := by
    have hode := congrArg (eval (1 : ℝ))
      (sphericalGegenbauerPoly_ode ℝ (by omega : 2 ≤ d + 1) (n + 1))
    simp only [eval_add, eval_sub, eval_mul, eval_one, eval_pow, eval_X, eval_C, one_pow,
      sub_self, zero_mul, zero_sub, mul_one, eval_zero,
      eval_one_sphericalGegenbauerPoly ℝ (by omega : 2 ≤ d + 1)] at hode
    have hev := congrArg (eval (1 : ℝ)) hderiv
    rw [eval_mul, eval_C, eval_one_sphericalGegenbauerPoly ℝ (by omega : 2 ≤ d + 3),
      mul_one] at hev
    rw [hev] at hode
    have hd_ne : (d : ℝ) ≠ 0 := by linarith
    push_cast at hode
    field_simp [hd_ne]
    linarith
  rwa [hα] at hderiv

private lemma integral_cos_deriv_sin_pow_eq {d : ℕ} (hd : 1 ≤ d) (n : ℕ) {ψ ψ' : ℝ → ℝ}
    (hψ'_cont : ContinuousOn ψ' (Icc (-1 : ℝ) 1))
    (hψ_deriv : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt ψ (ψ' x) (Icc (-1 : ℝ) 1) x) :
    ∫ θ in (0 : ℝ)..Real.pi,
        ψ' (Real.cos θ) * (sphericalGegenbauerPoly ℝ (d + 3) n).eval (Real.cos θ) *
          (Real.sin θ) ^ (d + 1) =
      (d : ℝ) *
        ∫ θ in (0 : ℝ)..Real.pi,
          ψ (Real.cos θ) * (sphericalGegenbauerPoly ℝ (d + 1) (n + 1)).eval (Real.cos θ) *
            (Real.sin θ) ^ (d - 1) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  let P := sphericalGegenbauerPoly ℝ (d + 1) (n + 1)
  let Q := sphericalGegenbauerPoly ℝ (d + 3) n
  let u : ℝ → ℝ := fun θ ↦ ψ (Real.cos θ)
  let u' : ℝ → ℝ := fun θ ↦ ψ' (Real.cos θ) * (-Real.sin θ)
  let v : ℝ → ℝ := fun θ ↦ P.derivative.eval (Real.cos θ) * (Real.sin θ) ^ d
  let v' : ℝ → ℝ := fun θ ↦
    (((n : ℝ) + 1) * ((n : ℝ) + (d : ℝ))) * (P.eval (Real.cos θ) * (Real.sin θ) ^ (d - 1))
  have hu : ∀ θ ∈ uIcc (0 : ℝ) Real.pi, HasDerivAt u (u' θ) θ := fun θ _ ↦
    ((hψ_deriv (Real.cos θ) ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩).comp θ
      (Real.hasDerivAt_cos θ).hasDerivWithinAt
      (fun _ _ ↦ ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩)).hasDerivAt Filter.univ_mem
  have hv : ∀ θ ∈ uIcc (0 : ℝ) Real.pi, HasDerivAt v (v' θ) θ := fun θ _ ↦ by
    have hP1 : HasDerivAt (fun t ↦ P.derivative.eval (Real.cos t))
        (P.derivative.derivative.eval (Real.cos θ) * (-Real.sin θ)) θ :=
      (Polynomial.hasDerivAt P.derivative (Real.cos θ)).comp θ (Real.hasDerivAt_cos θ)
    have hS : HasDerivAt (fun t ↦ (Real.sin t) ^ d)
        ((d : ℝ) * (Real.sin θ) ^ (d - 1) * Real.cos θ) θ := by
      refine ((Real.hasDerivAt_sin θ).pow d).congr_deriv ?_
      ring
    refine (hP1.mul hS).congr_deriv ?_
    have hode := congrArg (eval (Real.cos θ))
      (sphericalGegenbauerPoly_ode ℝ (by omega : 2 ≤ d + 1) (n + 1))
    simp only [eval_add, eval_sub, eval_mul, eval_one, eval_pow, eval_X, eval_C,
      eval_zero] at hode
    have h1cos : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by
      linear_combination -Real.sin_sq_add_cos_sq θ
    have hpow2 : Real.sin θ ^ d = Real.sin θ * Real.sin θ ^ (d - 1) := by
      rw [← pow_succ', show d - 1 + 1 = d by omega]
    have hsin_mul : -Real.sin θ * Real.sin θ ^ d = -(Real.sin θ ^ 2 * Real.sin θ ^ (d - 1)) := by
      rw [hpow2]; ring
    dsimp [v']
    calc P.derivative.derivative.eval (Real.cos θ) * (-Real.sin θ) * Real.sin θ ^ d +
          P.derivative.eval (Real.cos θ) * ((d : ℝ) * Real.sin θ ^ (d - 1) * Real.cos θ)
        = (-(Real.sin θ ^ 2 * P.derivative.derivative.eval (Real.cos θ)) +
            (d : ℝ) * Real.cos θ * P.derivative.eval (Real.cos θ)) * Real.sin θ ^ (d - 1) := by
            rw [mul_assoc _ (-Real.sin θ), hsin_mul]
            ring
      _ = ((-(1 - Real.cos θ ^ 2) * P.derivative.derivative.eval (Real.cos θ)) +
            (((d + 1 : ℕ) : ℝ) - 1) * Real.cos θ * P.derivative.eval (Real.cos θ)) *
            Real.sin θ ^ (d - 1) := by
            rw [h1cos]; push_cast; ring
      _ = ((((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + ((d + 1 : ℕ) : ℝ) - 2)) *
            P.eval (Real.cos θ)) * Real.sin θ ^ (d - 1) := by
            congr 1; linear_combination -hode
      _ = ((n : ℝ) + 1) * ((n : ℝ) + (d : ℝ)) * (P.eval (Real.cos θ) * Real.sin θ ^ (d - 1)) := by
            push_cast; ring
  have hu'_cont : Continuous u' :=
    (hψ'_cont.comp_continuous Real.continuous_cos fun t ↦
      ⟨Real.neg_one_le_cos t, Real.cos_le_one t⟩).mul (Real.continuous_sin.neg)
  have hv'_cont : Continuous v' :=
    continuous_const.mul ((P.continuous.comp Real.continuous_cos).mul
      (Real.continuous_sin.pow (d - 1)))
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
    (hu'_cont.intervalIntegrable 0 Real.pi) (hv'_cont.intervalIntegrable 0 Real.pi)
  have hv0 : v 0 = 0 := by
    dsimp [v]; rw [Real.sin_zero, zero_pow (by omega : d ≠ 0), mul_zero]
  have hvpi : v Real.pi = 0 := by
    dsimp [v]; rw [Real.sin_pi, zero_pow (by omega : d ≠ 0), mul_zero]
  rw [hvpi, hv0, mul_zero, mul_zero, sub_zero] at hibp
  have hL_eq : ∫ θ in (0 : ℝ)..Real.pi,
        ψ' (Real.cos θ) * Q.eval (Real.cos θ) * Real.sin θ ^ (d + 1) =
      (((d : ℝ)) / (((n : ℝ) + 1) * ((n : ℝ) + (d : ℝ)))) *
        (-∫ θ in (0 : ℝ)..Real.pi, u' θ * v θ) := by
    rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hPd := congrArg (eval (Real.cos θ)) (derivative_sphericalGegenbauerPoly hd n)
    simp only [eval_mul, eval_C] at hPd
    change _ = _ * -(u' θ * v θ)
    dsimp [u', v]
    rw [hPd, show Real.sin θ ^ (d + 1) = Real.sin θ * Real.sin θ ^ d by rw [pow_succ']]
    have hnd : ((n : ℝ) + 1) * ((n : ℝ) + (d : ℝ)) ≠ 0 := by positivity
    field_simp [hd_pos.ne', hnd]
    ring
  have hR_eq : ∫ θ in (0 : ℝ)..Real.pi, u θ * v' θ =
      (((n : ℝ) + 1) * ((n : ℝ) + (d : ℝ))) *
        ∫ θ in (0 : ℝ)..Real.pi, ψ (Real.cos θ) * P.eval (Real.cos θ) * Real.sin θ ^ (d - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    dsimp [u, v']
    ring
  rw [hL_eq, show -∫ θ in (0 : ℝ)..Real.pi, u' θ * v θ = ∫ θ in (0 : ℝ)..Real.pi, u θ * v' θ by
    linarith, hR_eq]
  have hnd : ((n : ℝ) + 1) * ((n : ℝ) + (d : ℝ)) ≠ 0 := by positivity
  field_simp [hnd]
  dsimp [P]

private lemma sphereRenormCoeff_eq_zonal_integral (m k : ℕ) (hm : 1 ≤ m)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (-1 : ℝ) 1)) :
    sphereRenormGegenbauerCoeff m g k =
      ((renormGegenbauerPoly (((m : ℝ) - 1) / 2) k).eval 1)⁻¹ *
        (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (m + 1)) ℝ k) : ℝ) *
        sphereZonalNormConst (m + 1) *
        ∫ θ in (0 : ℝ)..Real.pi,
          g (Real.cos θ) * (sphericalGegenbauerPoly ℝ (m + 1) k).eval (Real.cos θ) *
            Real.sin θ ^ (m - 1) := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let e : sphere (0 : E) 1 := ⟨EuclideanSpace.single 0 1, by dsimp [E]; simp⟩
  rw [sphereRenormGegenbauerCoeff_def, sphereGegenbauerCoeff_def]
  have hcont : ContinuousOn (fun x : ℝ ↦
      g x * (sphericalGegenbauerPoly ℝ (m + 1) k).eval x) (Icc (-1 : ℝ) 1) :=
    hg.mul (sphericalGegenbauerPoly ℝ (m + 1) k).continuous.continuousOn
  have hzon := integral_zonal_uniformSphereMeasure (by omega : 2 ≤ m + 1) e
    (MvPolynomial.aestronglyMeasurable_map_inner_of_continuousOn e hcont)
  have heq : (∫ u : sphere (0 : E) 1,
      g ⟪u.1, e.1⟫ * (sphericalGegenbauerPoly ℝ (m + 1) k).eval ⟪u.1, e.1⟫
      ∂uniformSphereMeasure E) =
      ∫ u : sphere (0 : E) 1,
      (fun x ↦ g x * (sphericalGegenbauerPoly ℝ (m + 1) k).eval x) ⟪e.1, u.1⟫
      ∂uniformSphereMeasure E :=
    integral_congr_ae (ae_of_all _ fun u ↦ by simp only [real_inner_comm u.1 e.1])
  change _ * (_ * ∫ u : sphere (0 : E) 1, _ ∂uniformSphereMeasure E) = _
  rw [heq, hzon, show m + 1 - 2 = m - 1 by omega]
  ring

/-- Exact $C^1$ Gegenbauer derivative-shift identity (`1 ≤ d`):
`sphereRenormGegenbauerCoeff (d + 2) ψ' n = deltaGegenbauer ((d - 1) / 2) *`
`sphereRenormGegenbauerCoeff d ψ (n + 1)`. -/
theorem sphereRenormGegenbauerCoeff_deriv_eq {d : ℕ} (hd : 1 ≤ d) {ψ ψ' : ℝ → ℝ}
    (hψ_cont : ContinuousOn ψ (Icc (-1 : ℝ) 1))
    (hψ'_cont : ContinuousOn ψ' (Icc (-1 : ℝ) 1))
    (hψ_deriv : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt ψ (ψ' x) (Icc (-1 : ℝ) 1) x)
    (n : ℕ) :
    sphereRenormGegenbauerCoeff (d + 2) ψ' n =
      deltaGegenbauer (((d : ℝ) - 1) / 2) * sphereRenormGegenbauerCoeff d ψ (n + 1) := by
  let E₁ := EuclideanSpace ℝ (Fin (d + 1))
  let e₁ : sphere (0 : E₁) 1 := ⟨EuclideanSpace.single 0 1, by dsimp [E₁]; simp⟩
  have hlam : 0 ≤ ((d : ℝ) - 1) / 2 := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hc_pos : 0 < (renormGegenbauerPoly (((d : ℝ) - 1) / 2) (n + 1)).eval 1 :=
    eval_one_renormGegenbauerPoly_pos hlam (n + 1)
  let P₀ := renormGegenbauerPoly (((d : ℝ) - 1) / 2) (n + 1)
  let P₀' := P₀.derivative
  have hP₀_deriv : P₀' = C (deltaGegenbauer (((d : ℝ) - 1) / 2)) *
      renormGegenbauerPoly ((((d + 2 : ℕ) : ℝ) - 1) / 2) n := by
    rw [show ((((d + 2 : ℕ) : ℝ) - 1) / 2) = (((d : ℝ) - 1) / 2) + 1 by push_cast; ring]
    exact derivative_renormGegenbauerPoly hlam n
  have hcal_L : sphereRenormGegenbauerCoeff (d + 2) (fun x ↦ P₀'.eval x) n =
      deltaGegenbauer (((d : ℝ) - 1) / 2) := by
    rw [show (fun x : ℝ ↦ P₀'.eval x) =
        fun x ↦ deltaGegenbauer (((d : ℝ) - 1) / 2) *
          (renormGegenbauerPoly ((((d + 2 : ℕ) : ℝ) - 1) / 2) n).eval x from by
      ext x; rw [hP₀_deriv, eval_mul, eval_C]]
    rw [sphereRenormGegenbauerCoeff_const_mul,
      sphereRenormGegenbauerCoeff_renormGegenbauerPoly (by omega : 1 ≤ d + 2) n n,
      ite_eq_left rfl, mul_one]
  have hcal_R : deltaGegenbauer (((d : ℝ) - 1) / 2) *
      sphereRenormGegenbauerCoeff d (fun x ↦ P₀.eval x) (n + 1) =
      deltaGegenbauer (((d : ℝ) - 1) / 2) := by
    rw [sphereRenormGegenbauerCoeff_renormGegenbauerPoly hd (n + 1) (n + 1),
      ite_eq_left rfl, mul_one]
  let I₀ : ℝ := ∫ θ in (0 : ℝ)..Real.pi,
    P₀.eval (Real.cos θ) * (sphericalGegenbauerPoly ℝ (d + 1) (n + 1)).eval (Real.cos θ) *
      Real.sin θ ^ (d - 1)
  have hI₀_ne : I₀ ≠ 0 := by
    have hcont : ContinuousOn (fun x : ℝ ↦
        P₀.eval x * (sphericalGegenbauerPoly ℝ (d + 1) (n + 1)).eval x) (Icc (-1 : ℝ) 1) :=
      (P₀.continuous.mul (sphericalGegenbauerPoly ℝ (d + 1) (n + 1)).continuous).continuousOn
    have hzon := integral_zonal_uniformSphereMeasure (by omega : 2 ≤ d + 1) e₁
      (MvPolynomial.aestronglyMeasurable_map_inner_of_continuousOn e₁ hcont)
    have hsq := integral_sphericalGegenbauerPoly_inner_sq hd (n + 1) e₁
    have heq : (∫ u : sphere (0 : E₁) 1,
        (fun x ↦ P₀.eval x * (sphericalGegenbauerPoly ℝ (d + 1) (n + 1)).eval x) ⟪e₁.1, u.1⟫
        ∂uniformSphereMeasure E₁) =
        P₀.eval 1 * ∫ u : sphere (0 : E₁) 1,
          ((sphericalGegenbauerPoly ℝ (d + 1) (n + 1)).eval ⟪u.1, e₁.1⟫) ^ 2
          ∂uniformSphereMeasure E₁ := by
      have hex : (fun u : sphere (0 : E₁) 1 ↦
          P₀.eval ⟪e₁.1, u.1⟫ * (sphericalGegenbauerPoly ℝ (d + 1) (n + 1)).eval ⟪e₁.1, u.1⟫) =
          fun u ↦ P₀.eval 1 *
            ((sphericalGegenbauerPoly ℝ (d + 1) (n + 1)).eval ⟪u.1, e₁.1⟫) ^ 2 := by
        ext u
        have hr := congrArg (eval ⟪e₁.1, u.1⟫)
          (renormGegenbauerPoly_eq_C_mul_sphericalGegenbauerPoly hd (n + 1))
        simp only [eval_mul, eval_C] at hr
        rw [real_inner_comm e₁.1 u.1]
        dsimp only [P₀]
        rw [hr]
        ring
      rw [hex, integral_const_mul]
    rw [heq, hsq, show d + 1 - 2 = d - 1 by omega] at hzon
    have hpos_rhs : 0 < P₀.eval 1 *
        (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ (n + 1)) : ℝ)⁻¹ :=
      mul_pos hc_pos (inv_pos.mpr (Nat.cast_pos.mpr (finrank_harmonicSubmodule_pos hd (n + 1))))
    have hpos_lhs : 0 < sphereZonalNormConst (d + 1) * I₀ := hzon.symm ▸ hpos_rhs
    intro h0
    rw [h0, mul_zero] at hpos_lhs
    exact lt_irrefl 0 hpos_lhs
  let c₁ : ℝ := ((renormGegenbauerPoly ((((d + 2 : ℕ) : ℝ) - 1) / 2) n).eval 1)⁻¹ *
      (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 3)) ℝ n) : ℝ) *
      sphereZonalNormConst (d + 3) * (d : ℝ)
  let c₂ : ℝ := deltaGegenbauer (((d : ℝ) - 1) / 2) *
      ((renormGegenbauerPoly (((d : ℝ) - 1) / 2) (n + 1)).eval 1)⁻¹ *
      (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ (n + 1)) : ℝ) *
      sphereZonalNormConst (d + 1)
  have hc_eq : c₁ = c₂ := by
    have hL₀ := sphereRenormCoeff_eq_zonal_integral (d + 2) n (by omega) P₀'.continuous.continuousOn
    rw [show d + 2 + 1 = d + 3 by omega, show d + 2 - 1 = d + 1 by omega,
      integral_cos_deriv_sin_pow_eq hd n P₀'.continuous.continuousOn
        (fun x _ ↦ (Polynomial.hasDerivAt P₀ x).hasDerivWithinAt)] at hL₀
    have hR₀ := sphereRenormCoeff_eq_zonal_integral d (n + 1) hd P₀.continuous.continuousOn
    have hc1I : c₁ * I₀ = deltaGegenbauer (((d : ℝ) - 1) / 2) := by
      rw [← hcal_L, hL₀]; dsimp [c₁, I₀]; ring
    have hc2I : c₂ * I₀ = deltaGegenbauer (((d : ℝ) - 1) / 2) := by
      rw [← hcal_R, hR₀]; dsimp [c₂, I₀]; ring
    exact mul_right_cancel₀ hI₀_ne (hc1I.trans hc2I.symm)
  have hL := sphereRenormCoeff_eq_zonal_integral (d + 2) n (by omega) hψ'_cont
  rw [show d + 2 + 1 = d + 3 by omega, show d + 2 - 1 = d + 1 by omega,
    integral_cos_deriv_sin_pow_eq hd n hψ'_cont hψ_deriv] at hL
  have hR := sphereRenormCoeff_eq_zonal_integral d (n + 1) hd hψ_cont
  rw [hL, hR, show ((renormGegenbauerPoly ((((d + 2 : ℕ) : ℝ) - 1) / 2) n).eval 1)⁻¹ *
      (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 3)) ℝ n) : ℝ) *
      sphereZonalNormConst (d + 3) * ((d : ℝ) *
        ∫ θ in (0 : ℝ)..Real.pi, ψ (Real.cos θ) *
          (sphericalGegenbauerPoly ℝ (d + 1) (n + 1)).eval (Real.cos θ) *
          Real.sin θ ^ (d - 1)) = c₁ * ∫ θ in (0 : ℝ)..Real.pi, ψ (Real.cos θ) *
          (sphericalGegenbauerPoly ℝ (d + 1) (n + 1)).eval (Real.cos θ) *
          Real.sin θ ^ (d - 1) by dsimp [c₁]; ring, hc_eq]
  dsimp [c₂]; ring

/-- **Beatson–zu Castell (2017) spherical descente**: if `ψ ∈ IsSpherePositiveDefinite d` (`1 ≤ d`)
is continuously differentiable on `[-1, 1]` with derivative `ψ'`, then
`ψ' ∈ IsSpherePositiveDefinite (d + 2)`. -/
theorem IsSpherePositiveDefinite.deriv {d : ℕ} (hd : 1 ≤ d) {ψ ψ' : ℝ → ℝ}
    (hψ : IsSpherePositiveDefinite d ψ)
    (hψ'_cont : ContinuousOn ψ' (Icc (-1 : ℝ) 1))
    (hψ_deriv : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt ψ (ψ' x) (Icc (-1 : ℝ) 1) x) :
    IsSpherePositiveDefinite (d + 2) ψ' := by
  refine isSpherePositiveDefinite_of_continuousOn_of_coeff_nonneg (by omega : 1 ≤ d + 2)
    hψ'_cont fun n ↦ ?_
  have hlam : 0 ≤ ((d : ℝ) - 1) / 2 := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hlam2 : 0 ≤ (((d + 2 : ℕ) : ℝ) - 1) / 2 := by push_cast; linarith
  have hc2_pos := eval_one_renormGegenbauerPoly_pos hlam2 n
  have hshift := sphereRenormGegenbauerCoeff_deriv_eq hd hψ.1 hψ'_cont hψ_deriv n
  have hcoeff : sphereGegenbauerCoeff (d + 2) ψ' n =
      (renormGegenbauerPoly ((((d + 2 : ℕ) : ℝ) - 1) / 2) n).eval 1 *
        (deltaGegenbauer (((d : ℝ) - 1) / 2) * sphereRenormGegenbauerCoeff d ψ (n + 1)) := by
    rw [← hshift, sphereRenormGegenbauerCoeff_def, ← mul_assoc,
      mul_inv_cancel₀ hc2_pos.ne', one_mul]
  rw [hcoeff]
  exact mul_nonneg hc2_pos.le (mul_nonneg (deltaGegenbauer_pos hlam).le
    (sphereRenormGegenbauerCoeff_nonneg hd hψ (n + 1)))

end PaperLib.InnerProductSpace

end
