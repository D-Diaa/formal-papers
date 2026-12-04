module

public import PaperLib.Analysis.ODE.LieBracketAveraging.PracticalStability

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Active Noncommuting Lie-Bracket Witnesses and $\Omega(\sqrt{\varepsilon})$ Sharpness

Concrete non-vacuity and order-sharpness witnesses for Lie-bracket averaging and practical
exponential stability:

1. **Closed-form noncommuting Lie-bracket motion witness
   (`PaperLib.ODE.nonholonomicWitness_prop`)**:
   a 2-input driftless system on $(\mathbb{R}^3, \|\cdot\|_\infty)$ (`PiLp ⊤ (fun _ : Fin 3 ↦ ℝ)`)
   whose actuating fields $b_0, b_1$ have zero third component at the origin, yet their Lie bracket
   $[b_0, b_1](z) = (0, 0, 1) \neq 0$ generates macroscopic drift $z(t) = (0, 0, t/2)$ tracked by
   explicit global trajectories $x_\varepsilon(t)$ within $2\sqrt{\varepsilon}$ on $[0, \infty)$.
2. **Bounded-rate infinite-horizon stabilizing witness (`PaperLib.ODE.boundedStabilizer_prop`)**:
   a smooth scalar system on $\mathbb{R}$ with uniformly bounded oscillatory right-hand side
   $\sqrt{2/\varepsilon}\sin(t/\varepsilon + x^2/2)$, unique global trajectories via space-time
   suspension, nonvanishing Lie bracket $[b_0, b_1](z) = 2z$, and averaged dynamics
   $F_{\mathrm{LB}}(z) = -z$ satisfying all hypotheses of
   `PaperLib.ODE.homLieBracket_infiniteHorizon_practicalExp_finiteDimensional` around $x^\ast = 0$.
3. **Sharp $\Omega(\sqrt{\varepsilon})$ counterexample
   (`PaperLib.ODE.sharpSqrtError_counterexample`)**:
   a 1-input scalar system satisfying all hypotheses of
   `PaperLib.ODE.gurvitsLi_finiteHorizon_hom_driftless`
   whose exact error $\sup_{t \in [0, t_f]} |x_\varepsilon(t) - z(t)| = \sqrt{\varepsilon}$
   proves that $\mathcal{O}(\sqrt{\varepsilon})$ cannot be tightened to $\mathcal{O}(\varepsilon)$
   on any positive horizon $t_f > 0$.

## Main declarations

- `PaperLib.ODE.nonholonomicField`, `PaperLib.ODE.nonholonomicAvgSol`,
  `PaperLib.ODE.nonholonomicWitnessSol`, `PaperLib.ODE.nonholonomicWitness_prop`.
- `PaperLib.ODE.boundedStabilizerField`, `PaperLib.ODE.boundedStabilizerDither`,
  `PaperLib.ODE.boundedStabilizer_prop`.
- `PaperLib.ODE.sharpSqrtField`, `PaperLib.ODE.sharpSqrtWitnessSol`,
  `PaperLib.ODE.sharpSqrtError_counterexample`.

## References

- J. A. Sanders, F. Verhulst, and J. Murdock,
  *Averaging Methods in Nonlinear Dynamical Systems* (2007), Springer,
  doi:10.1007/978-0-387-48918-6.
- J.-M. Coron, *Control and Nonlinearity* (2009), American Mathematical Society,
  ISBN 9780821849187, doi:10.1090/surv/136.
- L. Moreau and D. Aeyels, *Practical stability and stabilization* (2000),
  IEEE Transactions on Automatic Control 45(8), 1554--1558, doi:10.1109/9.871771.
- H.-B. Dürr, M. S. Stanković, C. Ebenbauer, and K. H. Johansson,
  *Lie bracket approximation of extremum seeking systems* (2013), Automatica 49(6),
  1538--1552, doi:10.1016/j.automatica.2013.02.016.
- H.-B. Dürr, M. Krstić, A. Scheinker, and C. Ebenbauer,
  *Singularly Perturbed Lie Bracket Approximation* (2015),
  IEEE Transactions on Automatic Control 60(12), 3287--3292, doi:10.1109/tac.2015.2416925.
-/

public section

open Filter MeasureTheory Set
open scoped Topology ContDiff

namespace PaperLib.ODE

section NonholonomicWitness

/-- Type alias for $\mathbb{R}^3$ equipped with the $\ell_\infty$ supremum norm. -/
abbrev R3LInf : Type := PiLp ⊤ (fun _ : Fin 3 ↦ ℝ)

/-- Pair of noncommuting actuation vector fields $b_0(x) = (1, 0, 0)$ and
$b_1(x) = (0, 1, x_1)$ on $(\mathbb{R}^3, \|\cdot\|_\infty)$. -/
@[expose]
def nonholonomicField (i : Fin 2) (x : R3LInf) : R3LInf :=
  match i with
  | 0 => WithLp.toLp ⊤ fun | 0 => 1 | 1 => 0 | 2 => 0
  | 1 => WithLp.toLp ⊤ fun | 0 => 0 | 1 => 1 | 2 => x 0

/-- Definitional evaluation of `PaperLib.ODE.nonholonomicField 0`. -/
@[simp, grind =]
theorem nonholonomicField_zero (x : R3LInf) :
    nonholonomicField 0 x = WithLp.toLp ⊤ fun | 0 => 1 | 1 => 0 | 2 => 0 := rfl

/-- Definitional evaluation of `PaperLib.ODE.nonholonomicField 1`. -/
@[simp, grind =]
theorem nonholonomicField_one (x : R3LInf) :
    nonholonomicField 1 x = WithLp.toLp ⊤ fun | 0 => 0 | 1 => 1 | 2 => x 0 := rfl

/-- Cosine-sine dither pair $(\cos, \sin)$ driving the nonholonomic witness. -/
@[expose]
noncomputable def nonholonomicDither (i : Fin 2) (θ : ℝ) : ℝ :=
  match i with
  | 0 => Real.cos θ
  | 1 => Real.sin θ

/-- Averaged drift trajectory $z(t) = (0, 0, t/2)$ for the nonholonomic witness. -/
@[expose]
noncomputable def nonholonomicAvgSol (t : ℝ) : R3LInf :=
  WithLp.toLp ⊤ fun | 0 => 0 | 1 => 0 | 2 => t / 2

/-- Explicit global oscillatory trajectory $x_\varepsilon(t)$ of the nonholonomic witness. -/
@[expose]
noncomputable def nonholonomicWitnessSol (ε t : ℝ) : R3LInf :=
  WithLp.toLp ⊤ fun
    | 0 => Real.sqrt ε * Real.sin (t / ε)
    | 1 => Real.sqrt ε * (1 - Real.cos (t / ε))
    | 2 => t / 2 - (ε / 4) * Real.sin (2 * t / ε)

private noncomputable def r3Equiv : R3LInf ≃L[ℝ] (Fin 3 → ℝ) :=
  (PiLp.equivₗᵢ (𝕜 := ℝ) (β := fun _ : Fin 3 ↦ ℝ)).toContinuousLinearEquiv

private lemma r3Equiv_apply (x : R3LInf) (j : Fin 3) : r3Equiv x j = x j := rfl

private lemma r3Equiv_symm_apply (y : Fin 3 → ℝ) (j : Fin 3) : r3Equiv.symm y j = y j := rfl

private noncomputable def r3Proj (j : Fin 3) : R3LInf →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).comp
    (r3Equiv : R3LInf →L[ℝ] (Fin 3 → ℝ))

private lemma r3Proj_apply (j : Fin 3) (x : R3LInf) : r3Proj j x = x j := rfl

/-- Smoothness (`ContDiff ℝ n`) of the nonholonomic actuation fields
`PaperLib.ODE.nonholonomicField`. -/
theorem contDiff_nonholonomicField (i : Fin 2) (n : WithTop ℕ∞) :
    ContDiff ℝ n (nonholonomicField i) := by
  fin_cases i
  · exact contDiff_const
  · have hpi : ContDiff ℝ n (fun x : R3LInf ↦ fun j : Fin 3 ↦
        match j with | 0 => (0 : ℝ) | 1 => 1 | 2 => x 0) := by
      rw [contDiff_pi]
      intro j
      fin_cases j
      · exact contDiff_const
      · exact contDiff_const
      · exact (r3Proj 0).contDiff
    exact (r3Equiv.symm : (Fin 3 → ℝ) →L[ℝ] R3LInf).contDiff.comp hpi

private lemma hasFDerivAt_nonholonomicField_one (z : R3LInf) :
    HasFDerivAt (nonholonomicField 1)
      ((r3Equiv.symm : (Fin 3 → ℝ) →L[ℝ] R3LInf).comp
        ((r3Proj 0).smulRight (fun | 0 => 0 | 1 => 0 | 2 => (1 : ℝ)))) z := by
  let L : R3LInf →L[ℝ] R3LInf :=
    (r3Equiv.symm : (Fin 3 → ℝ) →L[ℝ] R3LInf).comp
      ((r3Proj 0).smulRight (fun | 0 => 0 | 1 => 0 | 2 => (1 : ℝ)))
  let c : R3LInf := WithLp.toLp ⊤ fun | 0 => 0 | 1 => 1 | 2 => 0
  have heq : nonholonomicField 1 = fun x ↦ c + L x := by
    ext x j
    fin_cases j <;> simp [c, L, r3Proj_apply, r3Equiv_symm_apply]
  rw [heq]
  simpa only [zero_add] using (hasFDerivAt_const c z).fun_add L.hasFDerivAt

/-- Exact evaluation of the Lie bracket $[b_0, b_1](z) = (0, 0, 1) \neq 0$ for the nonholonomic
integrator fields. -/
theorem lieBracket_nonholonomicField (z : R3LInf) :
    VectorField.lieBracket ℝ (nonholonomicField 0) (nonholonomicField 1) z =
      (WithLp.toLp ⊤ fun | 0 => 0 | 1 => 0 | 2 => 1) := by
  have hd0 : fderiv ℝ (nonholonomicField 0) z = 0 := by
    have hc : HasFDerivAt (nonholonomicField 0) (0 : R3LInf →L[ℝ] R3LInf) z :=
      hasFDerivAt_const _ z
    exact hc.fderiv
  have hd1 := (hasFDerivAt_nonholonomicField_one z).fderiv
  rw [VectorField.lieBracket_eq]
  dsimp only
  rw [hd0, zero_apply, sub_zero, hd1]
  ext j
  fin_cases j <;> simp [r3Equiv_symm_apply, r3Proj_apply]

/-- Averaged Lie-bracket field evaluation $F_{\mathrm{LB}}(z) = (0, 0, 1/2)$ for the nonholonomic
integrator. -/
theorem homLieBracketAvgField_nonholonomicField (z : R3LInf) :
    homLieBracketAvgField nonholonomicField nonholonomicDither (2 * Real.pi) z =
      (WithLp.toLp ⊤ fun | 0 => 0 | 1 => 0 | 2 => (1 / 2 : ℝ)) := by
  have hsum : (∑ i : Fin 2, ∑ j ∈ Finset.Ioi i,
      iteratedInteraction (2 * Real.pi) (nonholonomicDither i) (nonholonomicDither j) •
        VectorField.lieBracket ℝ (nonholonomicField i) (nonholonomicField j) z) =
      iteratedInteraction (2 * Real.pi) (nonholonomicDither 0) (nonholonomicDither 1) •
        VectorField.lieBracket ℝ (nonholonomicField 0) (nonholonomicField 1) z := by
    rw [Fin.sum_univ_two]
    have h0 : Finset.Ioi (0 : Fin 2) = {1} := by decide
    have h1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
    rw [h0, h1, Finset.sum_singleton, Finset.sum_empty, add_zero]
  have hnu : iteratedInteraction (2 * Real.pi) (nonholonomicDither 0) (nonholonomicDither 1) =
      Real.pi := by
    have h0' : nonholonomicDither 0 = fun θ ↦ Real.cos (((1 : ℕ) : ℝ) * θ) := by
      ext θ; simp [nonholonomicDither]
    have h1' : nonholonomicDither 1 = fun θ ↦ Real.sin (((1 : ℕ) : ℝ) * θ) := by
      ext θ; simp [nonholonomicDither]
    rw [h0', h1', iteratedInteraction_cos_sin one_ne_zero one_ne_zero]
    simp
  rw [homLieBracketAvgField_apply, hsum, hnu, lieBracket_nonholonomicField]
  ext j
  fin_cases j <;> simp [field]

/-- Closed-form noncommuting Lie-bracket motion witness (`Proposition (i)`): on
$(\mathbb{R}^3, \|\cdot\|_\infty)$, $[b_0, b_1](z) = (0, 0, 1) \neq 0$, $F_{\mathrm{LB}}(z) =
(0, 0, 1/2)$, $z(t) = (0, 0, t/2)$ solves the averaged ODE from $0$, and for every
$\varepsilon > 0$ the explicit trajectory `PaperLib.ODE.nonholonomicWitnessSol ε` is the unique
global solution of the oscillatory system from $0$ and satisfies
$\|x_\varepsilon(t) - z(t)\|_\infty \le 2\sqrt{\varepsilon}$
for all $t \ge 0$ and $\varepsilon \in (0, 64]$. -/
theorem nonholonomicWitness_prop :
    (∀ z : R3LInf,
      VectorField.lieBracket ℝ (nonholonomicField 0) (nonholonomicField 1) z ≠ 0 ∧
        homLieBracketAvgField nonholonomicField nonholonomicDither (2 * Real.pi) z =
          WithLp.toLp ⊤ fun | 0 => 0 | 1 => 0 | 2 => (1 / 2 : ℝ)) ∧
      (nonholonomicAvgSol 0 = 0 ∧
        ∀ t : ℝ, HasDerivAt nonholonomicAvgSol
          (homLieBracketAvgField nonholonomicField nonholonomicDither (2 * Real.pi)
            (nonholonomicAvgSol t)) t) ∧
      (∀ ε > 0,
        (∃! x : ℝ → R3LInf, x 0 = 0 ∧
          ∀ t : ℝ, HasDerivAt x
            (homOscillatoryAffineField nonholonomicField nonholonomicDither ε t (x t)) t) ∧
        (nonholonomicWitnessSol ε 0 = 0 ∧
          ∀ t : ℝ, HasDerivAt (nonholonomicWitnessSol ε)
            (homOscillatoryAffineField nonholonomicField nonholonomicDither ε t
              (nonholonomicWitnessSol ε t)) t) ∧
        (ε ≤ 64 → ∀ t ≥ 0,
          ‖nonholonomicWitnessSol ε t - nonholonomicAvgSol t‖ ≤ 2 * Real.sqrt ε)) := by
  refine ⟨fun z ↦ ?_, ⟨?_, ?_⟩, fun ε hε ↦ ?_⟩
  · refine ⟨?_, homLieBracketAvgField_nonholonomicField z⟩
    rw [lieBracket_nonholonomicField]
    intro h0
    have h2 := congrFun (congrArg WithLp.ofLp h0) 2
    simp at h2
  · ext j; fin_cases j <;> simp [nonholonomicAvgSol]
  · intro t
    rw [homLieBracketAvgField_nonholonomicField]
    have hpi : HasDerivAt (fun s : ℝ ↦ fun j : Fin 3 ↦ (nonholonomicAvgSol s) j)
        (fun | 0 => 0 | 1 => 0 | 2 => (1 / 2 : ℝ)) t := by
      rw [hasDerivAt_pi]
      intro j
      fin_cases j
      · simpa [nonholonomicAvgSol] using hasDerivAt_const t (0 : ℝ)
      · simpa [nonholonomicAvgSol] using hasDerivAt_const t (0 : ℝ)
      · simpa [nonholonomicAvgSol, one_div] using ((hasDerivAt_id' t).div_const (2 : ℝ))
    refine (r3Equiv.symm.hasFDerivAt.comp_hasDerivAt t hpi).congr_deriv ?_
    ext j
    fin_cases j <;> simp [r3Equiv_symm_apply]
  · have hε_ne : ε ≠ 0 := hε.ne'
    have hsq_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
    have hsq_sq : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε.le
    have hsol0 : nonholonomicWitnessSol ε 0 = 0 := by
      ext j
      fin_cases j <;> simp [nonholonomicWitnessSol]
    have hsold : ∀ t : ℝ, HasDerivAt (nonholonomicWitnessSol ε)
        (homOscillatoryAffineField nonholonomicField nonholonomicDither ε t
          (nonholonomicWitnessSol ε t)) t := by
      intro t
      have hdiv : HasDerivAt (fun s ↦ s / ε) ε⁻¹ t := by
        simpa only [one_div] using (hasDerivAt_id' t).div_const ε
      have hdiv2 : HasDerivAt (fun s ↦ 2 * s / ε) (2 * ε⁻¹) t := by
        have h2s : HasDerivAt (fun s ↦ 2 * s) 2 t := by
          simpa using (hasDerivAt_id' t).const_mul (2 : ℝ)
        simpa only [div_eq_mul_inv] using h2s.div_const ε
      have hpi : HasDerivAt (fun s : ℝ ↦ fun j : Fin 3 ↦ (nonholonomicWitnessSol ε s) j)
          (fun j : Fin 3 ↦ (homOscillatoryAffineField nonholonomicField nonholonomicDither ε t
            (nonholonomicWitnessSol ε t)) j) t := by
        rw [hasDerivAt_pi]
        intro j
        fin_cases j
        · simp only [homOscillatoryAffineField_apply, Fin.sum_univ_two, nonholonomicDither,
            nonholonomicField, Fin.isValue, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
          have hd := (hdiv.sin).const_mul (Real.sqrt ε)
          refine hd.congr_deriv ?_
          field_simp [hsq_pos.ne']
          rw [Real.sq_sqrt hε.le]
          ring
        · simp only [homOscillatoryAffineField_apply, Fin.sum_univ_two, nonholonomicDither,
            nonholonomicField, Fin.isValue, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
          have hd := ((hdiv.cos).const_sub (1 : ℝ)).const_mul (Real.sqrt ε)
          refine hd.congr_deriv ?_
          field_simp [hsq_pos.ne']
          rw [Real.sq_sqrt hε.le]
          ring
        · simp only [homOscillatoryAffineField_apply, Fin.sum_univ_two, nonholonomicDither,
            nonholonomicField, nonholonomicWitnessSol, Fin.isValue, PiLp.smul_apply,
            PiLp.add_apply, smul_eq_mul, WithLp.ofLp_toLp]
          have h1 := (hasDerivAt_id' t).div_const (2 : ℝ)
          have h2 := (hdiv2.sin).const_mul (ε / 4)
          refine (h1.fun_sub h2).congr_deriv ?_
          field_simp [hsq_pos.ne']
          have hcs : (Real.cos (t / ε)) ^ 2 = 1 - (Real.sin (t / ε)) ^ 2 :=
            eq_sub_of_add_eq (Real.cos_sq_add_sin_sq (t / ε))
          rw [show 2 * t / ε = 2 * (t / ε) by ring, Real.cos_two_mul, hcs]
          ring
      refine (r3Equiv.symm.hasFDerivAt.comp_hasDerivAt t hpi).congr_deriv ?_
      ext j
      simp [r3Equiv_symm_apply]
    refine ⟨⟨nonholonomicWitnessSol ε, ⟨hsol0, hsold⟩, ?_⟩, ⟨hsol0, hsold⟩, ?_⟩
    · rintro y ⟨hy0, hyd⟩
      have hcoord_eq : ∀ j : Fin 3,
          (∀ s : ℝ, r3Proj j (homOscillatoryAffineField nonholonomicField nonholonomicDither ε s
              (y s)) =
            r3Proj j (homOscillatoryAffineField nonholonomicField nonholonomicDither ε s
              (nonholonomicWitnessSol ε s))) →
          ∀ t : ℝ, y t j = nonholonomicWitnessSol ε t j := by
        intro j hrhs t
        have hc : ∀ s : ℝ,
            HasDerivAt (fun u ↦ r3Proj j (y u) - r3Proj j (nonholonomicWitnessSol ε u)) 0 s :=
          fun s ↦ by
            have hy_s := (r3Proj j).hasFDerivAt.comp_hasDerivAt s (hyd s)
            have hx_s := (r3Proj j).hasFDerivAt.comp_hasDerivAt s (hsold s)
            rw [hrhs s] at hy_s
            simpa only [Function.comp_apply, sub_self] using hy_s.fun_sub hx_s
        have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hc s).differentiableAt)
          (fun s ↦ (hc s).deriv) t 0
        rw [r3Proj_apply, r3Proj_apply, r3Proj_apply, r3Proj_apply, hy0, hsol0, sub_self,
          sub_eq_zero] at hconst
        exact hconst
      have hcoord0 : ∀ t : ℝ, y t 0 = nonholonomicWitnessSol ε t 0 :=
        hcoord_eq 0 fun s ↦ by
          simp [r3Proj_apply, homOscillatoryAffineField_apply, Fin.sum_univ_two]
      have hcoord1 : ∀ t : ℝ, y t 1 = nonholonomicWitnessSol ε t 1 :=
        hcoord_eq 1 fun s ↦ by
          simp [r3Proj_apply, homOscillatoryAffineField_apply, Fin.sum_univ_two]
      have hcoord2 : ∀ t : ℝ, y t 2 = nonholonomicWitnessSol ε t 2 :=
        hcoord_eq 2 fun s ↦ by
          simp [r3Proj_apply, homOscillatoryAffineField_apply, Fin.sum_univ_two, hcoord0 s]
      ext t j
      fin_cases j
      · exact hcoord0 t
      · exact hcoord1 t
      · exact hcoord2 t
    · intro hε64 t _
      rw [← PiLp.norm_ofLp, pi_norm_le_iff_of_nonneg (by positivity)]
      intro j
      have hsq_le8 : Real.sqrt ε ≤ 8 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)]
        exact Real.sqrt_le_sqrt (by linarith)
      fin_cases j
      · simp only [WithLp.ofLp_sub, Pi.sub_apply, nonholonomicWitnessSol, nonholonomicAvgSol,
          sub_zero, Real.norm_eq_abs, abs_mul, abs_of_nonneg hsq_pos.le]
        calc
          Real.sqrt ε * |Real.sin (t / ε)| ≤ Real.sqrt ε * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) hsq_pos.le
          _ ≤ 2 * Real.sqrt ε := by linarith
      · simp only [WithLp.ofLp_sub, Pi.sub_apply, nonholonomicWitnessSol, nonholonomicAvgSol,
          sub_zero, Real.norm_eq_abs, abs_mul, abs_of_nonneg hsq_pos.le]
        have h1cos : |1 - Real.cos (t / ε)| ≤ 2 := by
          linarith [abs_sub_le 1 0 (Real.cos (t / ε)), Real.abs_cos_le_one (t / ε),
            show |(1 : ℝ) - 0| = 1 by norm_num, show |(0 : ℝ) - Real.cos (t / ε)| =
              |Real.cos (t / ε)| by simp]
        calc
          Real.sqrt ε * |1 - Real.cos (t / ε)| ≤ Real.sqrt ε * 2 :=
            mul_le_mul_of_nonneg_left h1cos hsq_pos.le
          _ = 2 * Real.sqrt ε := by ring
      · simp only [WithLp.ofLp_sub, Pi.sub_apply, nonholonomicWitnessSol, nonholonomicAvgSol,
          Real.norm_eq_abs]
        have heq2 :
            t / 2 - ε / 4 * Real.sin (2 * t / ε) - t / 2 = -(ε / 4 * Real.sin (2 * t / ε)) := by
          ring
        rw [heq2, abs_neg, abs_mul, abs_of_nonneg (by positivity)]
        calc
          ε / 4 * |Real.sin (2 * t / ε)| ≤ ε / 4 * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)
          _ = (Real.sqrt ε * Real.sqrt ε) / 4 := by rw [hsq_sq]; ring
          _ = (Real.sqrt ε / 4) * Real.sqrt ε := by ring
          _ ≤ 2 * Real.sqrt ε :=
            mul_le_mul_of_nonneg_right (by linarith) hsq_pos.le

end NonholonomicWitness

section BoundedStabilizerWitness

/-- Smooth oscillatory vector fields $b_0(x) = \sqrt{2}\cos(x^2/2)$ and
$b_1(x) = \sqrt{2}\sin(x^2/2)$ on $\mathbb{R}$. -/
@[expose]
noncomputable def boundedStabilizerField (i : Fin 2) (x : ℝ) : ℝ :=
  match i with
  | 0 => Real.sqrt 2 * Real.cos (x ^ 2 / 2)
  | 1 => Real.sqrt 2 * Real.sin (x ^ 2 / 2)

/-- Sine-cosine dither pair $(\sin, \cos)$ for the bounded-rate stabilizing witness. -/
@[expose]
noncomputable def boundedStabilizerDither (i : Fin 2) (θ : ℝ) : ℝ :=
  match i with
  | 0 => Real.sin θ
  | 1 => Real.cos θ

/-- Smoothness (`ContDiff ℝ n`) of `PaperLib.ODE.boundedStabilizerField`. -/
theorem contDiff_boundedStabilizerField (i : Fin 2) (n : WithTop ℕ∞) :
    ContDiff ℝ n (boundedStabilizerField i) := by
  fin_cases i
  · exact contDiff_const.mul (Real.contDiff_cos.comp ((contDiff_id.pow 2).div_const 2))
  · exact contDiff_const.mul (Real.contDiff_sin.comp ((contDiff_id.pow 2).div_const 2))

/-- Bounded-rate infinite-horizon stabilizing witness (`Proposition (ii)`): on $E = \mathbb{R}$,
$F_\varepsilon^{\mathrm{hom}}(t, x) = \sqrt{2/\varepsilon}\sin(t/\varepsilon + x^2/2)$ is $C^1$
and uniformly bounded by $\sqrt{2/\varepsilon}$, admitting unique global trajectories through every
$(t_0, x_0)$, while $[b_0, b_1](z) = 2z$ and $F_{\mathrm{LB}}(z) = -z$ satisfy all hypotheses of
`PaperLib.ODE.homLieBracket_infiniteHorizon_practicalExp_finiteDimensional` around $x^\ast = 0$
with $A = -\mathrm{id}_{\mathbb{R}}$, $M = 1$, and $r = 1$. -/
theorem boundedStabilizer_prop :
    (∀ ε > 0,
      (∀ t x : ℝ,
        homOscillatoryAffineField boundedStabilizerField boundedStabilizerDither ε t x =
          Real.sqrt (2 / ε) * Real.sin (t / ε + x ^ 2 / 2)) ∧
      (∀ t x : ℝ,
        ‖homOscillatoryAffineField boundedStabilizerField boundedStabilizerDither ε t x‖ ≤
          Real.sqrt (2 / ε)) ∧
      (∀ t₀ x₀ : ℝ, ∃! x : ℝ → ℝ, x t₀ = x₀ ∧
        ∀ t : ℝ, HasDerivAt x
          (homOscillatoryAffineField boundedStabilizerField boundedStabilizerDither ε t (x t)) t)) ∧
      (∀ z : ℝ,
        VectorField.lieBracket ℝ (boundedStabilizerField 0) (boundedStabilizerField 1) z = 2 * z ∧
          homLieBracketAvgField boundedStabilizerField boundedStabilizerDither (2 * Real.pi) z =
            (-ContinuousLinearMap.id ℝ ℝ) (z - 0)) ∧
      (∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • (-ContinuousLinearMap.id ℝ ℝ))‖ ≤
        1 * Real.exp (-1 * t)) ∧
      (∀ r₀ : ℝ, 0 < r₀ →
        ∃ ε₀ > 0, ∃ C > 0, ∀ ε ∈ Set.Ioo 0 ε₀, ∀ x₀ ∈ Metric.closedBall (0 : ℝ) r₀,
          ∀ z x : ℝ → ℝ, z 0 = x₀ →
          (∀ t ∈ Set.Ici (0 : ℝ),
            HasDerivWithinAt z (homLieBracketAvgField boundedStabilizerField
              boundedStabilizerDither (2 * Real.pi) (z t)) (Set.Ici 0) t) →
          x 0 = x₀ →
          (∀ t ∈ Set.Ici (0 : ℝ),
            HasDerivWithinAt x (homOscillatoryAffineField boundedStabilizerField
              boundedStabilizerDither ε t (x t)) (Set.Ici 0) t) →
          ∀ t ≥ 0,
            ‖x t - z t‖ ≤ C * Real.sqrt ε ∧
              ‖x t - 0‖ ≤ 1 * Real.exp (-1 * t) * ‖x₀ - 0‖ + C * Real.sqrt ε) := by
  have hF_eq : ∀ ε > 0, ∀ t x : ℝ,
      homOscillatoryAffineField boundedStabilizerField boundedStabilizerDither ε t x =
        Real.sqrt (2 / ε) * Real.sin (t / ε + x ^ 2 / 2) := fun ε _hε t x ↦ by
    rw [homOscillatoryAffineField_apply, Fin.sum_univ_two]
    simp only [boundedStabilizerDither, boundedStabilizerField, smul_eq_mul]
    rw [Real.sqrt_div zero_le_two, Real.sin_add]
    ring
  have hF_bnd : ∀ ε > 0, ∀ t x : ℝ,
      ‖homOscillatoryAffineField boundedStabilizerField boundedStabilizerDither ε t x‖ ≤
        Real.sqrt (2 / ε) := fun ε hε t x ↦ by
    rw [hF_eq ε hε t x, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_sin_le_one _)
  have hF_uniq : ∀ ε > 0, ∀ t₀ x₀ : ℝ, ∃! x : ℝ → ℝ, x t₀ = x₀ ∧
      ∀ t : ℝ, HasDerivAt x
        (homOscillatoryAffineField boundedStabilizerField boundedStabilizerDither ε t (x t)) t := by
    intro ε hε t₀ x₀
    have hc1 : ContDiff ℝ 1 (Function.uncurry
        (homOscillatoryAffineField boundedStabilizerField boundedStabilizerDither ε)) := by
      have heq : Function.uncurry
          (homOscillatoryAffineField boundedStabilizerField boundedStabilizerDither ε) =
          fun p : ℝ × ℝ ↦ Real.sqrt (2 / ε) * Real.sin (p.1 / ε + p.2 ^ 2 / 2) := by
        ext p
        exact hF_eq ε hε p.1 p.2
      rw [heq]
      exact contDiff_const.mul (Real.contDiff_sin.comp
        ((contDiff_fst.div_const ε).add ((contDiff_snd.pow 2).div_const 2)))
    exact existsUnique_globalSolution_nonautonomous hc1 ⟨Real.sqrt (2 / ε), hF_bnd ε hε⟩ t₀ x₀
  have hLB : ∀ z : ℝ,
      VectorField.lieBracket ℝ (boundedStabilizerField 0) (boundedStabilizerField 1) z = 2 * z ∧
        homLieBracketAvgField boundedStabilizerField boundedStabilizerDither (2 * Real.pi) z =
          (-ContinuousLinearMap.id ℝ ℝ) (z - 0) := by
    intro z
    have hd0 :
        HasDerivAt (boundedStabilizerField 0) (-Real.sqrt 2 * z * Real.sin (z ^ 2 / 2)) z := by
      have harg : HasDerivAt (fun w : ℝ ↦ w ^ 2 / 2) z z := by
        have hp := (hasDerivAt_pow 2 z).div_const (2 : ℝ)
        refine hp.congr_deriv ?_
        ring
      have h := (harg.cos).const_mul (Real.sqrt 2)
      refine h.congr_deriv ?_
      ring
    have hd1 :
        HasDerivAt (boundedStabilizerField 1) (Real.sqrt 2 * z * Real.cos (z ^ 2 / 2)) z := by
      have harg : HasDerivAt (fun w : ℝ ↦ w ^ 2 / 2) z z := by
        have hp := (hasDerivAt_pow 2 z).div_const (2 : ℝ)
        refine hp.congr_deriv ?_
        ring
      have h := (harg.sin).const_mul (Real.sqrt 2)
      refine h.congr_deriv ?_
      ring
    have hlb : VectorField.lieBracket ℝ (boundedStabilizerField 0) (boundedStabilizerField 1) z =
        2 * z := by
      rw [VectorField.lieBracket_eq]
      dsimp only
      rw [fderiv_eq_smul_deriv, fderiv_eq_smul_deriv, hd0.deriv, hd1.deriv]
      simp only [smul_eq_mul, boundedStabilizerField]
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
      calc
        Real.sqrt 2 * Real.cos (z ^ 2 / 2) * (Real.sqrt 2 * z * Real.cos (z ^ 2 / 2)) -
            Real.sqrt 2 * Real.sin (z ^ 2 / 2) * (-Real.sqrt 2 * z * Real.sin (z ^ 2 / 2))
            = (Real.sqrt 2 * Real.sqrt 2) * z *
                ((Real.cos (z ^ 2 / 2)) ^ 2 + (Real.sin (z ^ 2 / 2)) ^ 2) := by ring
        _ = 2 * z * 1 := by rw [hsq, Real.cos_sq_add_sin_sq]
        _ = 2 * z := mul_one _
    have hsum : (∑ i : Fin 2, ∑ j ∈ Finset.Ioi i,
        iteratedInteraction (2 * Real.pi) (boundedStabilizerDither i) (boundedStabilizerDither j) •
          VectorField.lieBracket ℝ (boundedStabilizerField i) (boundedStabilizerField j) z) =
        iteratedInteraction (2 * Real.pi) (boundedStabilizerDither 0) (boundedStabilizerDither 1) •
          VectorField.lieBracket ℝ (boundedStabilizerField 0) (boundedStabilizerField 1) z := by
      rw [Fin.sum_univ_two]
      have h0 : Finset.Ioi (0 : Fin 2) = {1} := by decide
      have h1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
      rw [h0, h1, Finset.sum_singleton, Finset.sum_empty, add_zero]
    have hnu : iteratedInteraction (2 * Real.pi) (boundedStabilizerDither 0)
        (boundedStabilizerDither 1) = -Real.pi := by
      have hd0' : boundedStabilizerDither 0 = fun θ ↦ Real.sin (((1 : ℕ) : ℝ) * θ) := by
        ext θ; simp [boundedStabilizerDither]
      have hd1' : boundedStabilizerDither 1 = fun θ ↦ Real.cos (((1 : ℕ) : ℝ) * θ) := by
        ext θ; simp [boundedStabilizerDither]
      rw [hd0', hd1', iteratedInteraction_sin_cos one_ne_zero one_ne_zero]
      simp
    refine ⟨hlb, ?_⟩
    rw [homLieBracketAvgField_apply, hsum, hnu, hlb]
    simp only [smul_eq_mul, neg_apply, ContinuousLinearMap.coe_id', id_eq, sub_zero]
    field_simp [Real.pi_ne_zero]
  have hexp : ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • (-ContinuousLinearMap.id ℝ ℝ))‖ ≤
      1 * Real.exp (-1 * t) := fun t _ ↦ by
    have heq : NormedSpace.exp (t • (-ContinuousLinearMap.id ℝ ℝ)) =
        Real.exp (-t) • ContinuousLinearMap.id ℝ ℝ := by
      rw [show t • (-ContinuousLinearMap.id ℝ ℝ) = (-t) • (1 : ℝ →L[ℝ] ℝ) from by ext; simp,
        NormedSpace.exp_real_smul_one]
      rfl
    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    calc
      Real.exp (-t) * ‖ContinuousLinearMap.id ℝ ℝ‖ ≤ Real.exp (-t) * 1 :=
        mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (Real.exp_pos _).le
      _ = 1 * Real.exp (-1 * t) := by rw [mul_one, one_mul, neg_one_mul]
  refine ⟨fun ε hε ↦ ⟨hF_eq ε hε, hF_bnd ε hε, hF_uniq ε hε⟩, hLB, hexp, fun r₀ hr₀ ↦ ?_⟩
  exact homLieBracket_infiniteHorizon_practicalExp_finiteDimensional (by positivity)
    boundedStabilizerField (fun i ↦ contDiff_boundedStabilizerField i 2) boundedStabilizerDither
    (fun i ↦ by
      fin_cases i
      · exact Real.continuous_sin
      · exact Real.continuous_cos)
    (fun i ↦ by
      fin_cases i
      · intro θ; simp [boundedStabilizerDither]
      · intro θ; simp [boundedStabilizerDither])
    (fun i ↦ by
      fin_cases i
      · simpa [boundedStabilizerDither] using integral_sin_nat_mul_two_pi 1
      · simpa [boundedStabilizerDither] using integral_cos_nat_mul_two_pi (n := 1) one_ne_zero)
    (0 : ℝ) (-ContinuousLinearMap.id ℝ ℝ) zero_lt_one zero_lt_one
    (fun z ↦ (hLB z).2) hexp hr₀

end BoundedStabilizerWitness

section SharpSqrtCounterexample

/-- Unit actuation field $b_0(x) = 1$ on $\mathbb{R}$ for the $\Omega(\sqrt{\varepsilon})$
sharpness counterexample. -/
@[expose]
def sharpSqrtField (_ : Fin 1) (_ : ℝ) : ℝ := 1

/-- Pointwise evaluation of `PaperLib.ODE.sharpSqrtField`. -/
@[grind =]
theorem sharpSqrtField_apply (i : Fin 1) (x : ℝ) : sharpSqrtField i x = 1 := rfl

/-- Explicit solution $x_\varepsilon(t) = \sqrt{\varepsilon}\sin(t/\varepsilon)$ of the scalar
oscillatory system $\dot{x}_\varepsilon(t) = \varepsilon^{-1/2}\cos(t/\varepsilon)$. -/
@[expose]
noncomputable def sharpSqrtWitnessSol (ε t : ℝ) : ℝ :=
  Real.sqrt ε * Real.sin (t / ε)

/-- Sharp $\Omega(\sqrt{\varepsilon})$ lower-bound counterexample (`Proposition (iii)`): on
$E = \mathbb{R}$ with $m = 1$, $b_0 \equiv 1$, $\bar{u}_0 \equiv 0$, $\tilde{u}_0(\theta) =
\cos\theta$, and $x_0 = 0$, the averaged trajectory is $z \equiv 0$ and the unique global
oscillatory trajectory is $x_\varepsilon(t) = \sqrt{\varepsilon}\sin(t/\varepsilon)$, satisfying all
hypotheses of `PaperLib.ODE.gurvitsLi_finiteHorizon_hom_driftless` on every $[0, t_f]$ with peak
deviation $\sqrt{\varepsilon}$ attained at $t_\varepsilon = \frac{\pi}{2}\varepsilon$, so no
$\mathcal{O}(\varepsilon)$ error bound holds for any $t_f > 0$. -/
theorem sharpSqrtError_counterexample :
    (∀ t : ℝ, HasDerivAt (fun _ : ℝ ↦ (0 : ℝ))
      (lieBracketAvgField sharpSqrtField (fun _ _ ↦ 0) (fun _ _ θ ↦ Real.cos θ)
        (2 * Real.pi) t 0) t) ∧
      (∀ ε > 0,
        (∃! x : ℝ → ℝ, x 0 = 0 ∧
          ∀ t : ℝ, HasDerivAt x
            (oscillatoryAffineField sharpSqrtField (fun _ _ ↦ 0) (fun _ _ θ ↦ Real.cos θ)
              ε t (x t)) t) ∧
        (sharpSqrtWitnessSol ε 0 = 0 ∧
          ∀ t : ℝ, HasDerivAt (sharpSqrtWitnessSol ε)
            (oscillatoryAffineField sharpSqrtField (fun _ _ ↦ 0) (fun _ _ θ ↦ Real.cos θ)
              ε t (sharpSqrtWitnessSol ε t)) t) ∧
        (∀ t : ℝ, |sharpSqrtWitnessSol ε t - 0| ≤ Real.sqrt ε) ∧
        |sharpSqrtWitnessSol ε ((Real.pi / 2) * ε) - 0| = Real.sqrt ε) ∧
      (∀ tf > 0, ¬ ∃ ε₀ > 0, ∃ C : ℝ, 0 ≤ C ∧
        ∀ ε ∈ Set.Ioo 0 ε₀, ∀ t ∈ Set.Icc 0 tf,
          |sharpSqrtWitnessSol ε t - 0| ≤ C * ε) := by
  have hLB0 : ∀ t (z : ℝ), lieBracketAvgField sharpSqrtField (fun _ _ ↦ 0)
      (fun _ _ θ ↦ Real.cos θ) (2 * Real.pi) t z = 0 := fun t z ↦ by
    simp [lieBracketAvgField_apply]
  have hsol_d : ∀ ε > 0, ∀ t : ℝ, HasDerivAt (sharpSqrtWitnessSol ε)
      (oscillatoryAffineField sharpSqrtField (fun _ _ ↦ 0) (fun _ _ θ ↦ Real.cos θ)
        ε t (sharpSqrtWitnessSol ε t)) t := by
    intro ε hε t
    have hsq_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
    have hdiv : HasDerivAt (fun s ↦ s / ε) ε⁻¹ t := by
      simpa only [one_div] using (hasDerivAt_id' t).div_const ε
    have hd := (hdiv.sin).const_mul (Real.sqrt ε)
    refine hd.congr_deriv ?_
    simp only [oscillatoryAffineField_apply, Fin.sum_univ_one, oscillatoryControl_zero_slow,
      sharpSqrtField, smul_eq_mul, mul_one]
    field_simp [hsq_pos.ne']
    rw [Real.sq_sqrt hε.le]
  refine ⟨fun t ↦ by rw [hLB0]; exact hasDerivAt_const t (0 : ℝ), fun ε hε ↦ ?_, fun tf htf ↦ ?_⟩
  · have hF_c1 : ContDiff ℝ 1 (Function.uncurry fun t (_ : ℝ) ↦
        oscillatoryAffineField sharpSqrtField (fun _ _ ↦ 0) (fun _ _ θ ↦ Real.cos θ)
          ε t 0) := by
      have heq : (Function.uncurry fun t (_ : ℝ) ↦
            oscillatoryAffineField sharpSqrtField (fun _ _ ↦ 0) (fun _ _ θ ↦ Real.cos θ)
              ε t 0) =
          fun p : ℝ × ℝ ↦ (Real.sqrt ε)⁻¹ * Real.cos (p.1 / ε) := by
        ext p
        simp [oscillatoryAffineField_apply, sharpSqrtField, Function.uncurry]
      rw [heq]
      exact contDiff_const.mul (Real.contDiff_cos.comp (contDiff_fst.div_const ε))
    have hF_eq : ∀ t x : ℝ,
        oscillatoryAffineField sharpSqrtField (fun _ _ ↦ 0) (fun _ _ θ ↦ Real.cos θ) ε t x =
          oscillatoryAffineField sharpSqrtField (fun _ _ ↦ 0) (fun _ _ θ ↦ Real.cos θ)
            ε t 0 := fun _ _ ↦ rfl
    have hF_bdd : ∃ B : ℝ, ∀ t x : ℝ,
        ‖oscillatoryAffineField sharpSqrtField (fun _ _ ↦ 0) (fun _ _ θ ↦ Real.cos θ)
          ε t x‖ ≤ B := by
      refine ⟨(Real.sqrt ε)⁻¹, fun t x ↦ ?_⟩
      rw [hF_eq, oscillatoryAffineField_apply, Fin.sum_univ_one, oscillatoryControl_zero_slow]
      simp only [sharpSqrtField, smul_eq_mul, mul_one, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      exact mul_le_of_le_one_right (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.abs_cos_le_one _)
    have huniq := existsUnique_globalSolution_nonautonomous hF_c1 hF_bdd 0 0
    have huniq' : ∃! x : ℝ → ℝ, x 0 = 0 ∧
        ∀ t : ℝ, HasDerivAt x
          (oscillatoryAffineField sharpSqrtField (fun _ _ ↦ 0) (fun _ _ θ ↦ Real.cos θ)
            ε t (x t)) t := by
      simpa only [hF_eq] using huniq
    refine ⟨huniq', ⟨by simp [sharpSqrtWitnessSol], hsol_d ε hε⟩, fun t ↦ ?_, ?_⟩
    · simp only [sub_zero, sharpSqrtWitnessSol, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_sin_le_one _)
    · have harg : (Real.pi / 2 * ε) / ε = Real.pi / 2 := mul_div_cancel_right₀ _ hε.ne'
      simp [sharpSqrtWitnessSol, harg, abs_of_nonneg (Real.sqrt_nonneg _)]
  · rintro ⟨ε₀, hε₀, C, hC, hbound⟩
    let ε : ℝ := (1 / 2 : ℝ) * min ε₀ (min (2 * tf / Real.pi) (1 / (C + 1) ^ 2))
    have hε_pos : 0 < ε := by
      dsimp [ε]
      positivity
    have hε_lt_ε₀ : ε < ε₀ := by
      have hle : min ε₀ (min (2 * tf / Real.pi) (1 / (C + 1) ^ 2)) ≤ ε₀ := min_le_left _ _
      dsimp [ε]
      linarith
    have hε_lt_tf : ε < 2 * tf / Real.pi := by
      have hle : min ε₀ (min (2 * tf / Real.pi) (1 / (C + 1) ^ 2)) ≤ 2 * tf / Real.pi :=
        (min_le_right _ _).trans (min_le_left _ _)
      have hpos_rhs : 0 < 2 * tf / Real.pi := div_pos (by positivity) Real.pi_pos
      dsimp [ε]
      linarith
    have hε_lt_C : ε < 1 / (C + 1) ^ 2 := by
      have hle : min ε₀ (min (2 * tf / Real.pi) (1 / (C + 1) ^ 2)) ≤ 1 / (C + 1) ^ 2 :=
        (min_le_right _ _).trans (min_le_right _ _)
      have hpos_rhs : 0 < 1 / (C + 1) ^ 2 := div_pos one_pos (by positivity)
      dsimp [ε]
      linarith
    let tε : ℝ := (Real.pi / 2) * ε
    have htε_mem : tε ∈ Set.Icc 0 tf := by
      refine ⟨by dsimp [tε]; positivity, ?_⟩
      have hmul := (lt_div_iff₀ Real.pi_pos).mp hε_lt_tf
      dsimp [tε]
      linarith
    have hstep := hbound ε ⟨hε_pos, hε_lt_ε₀⟩ tε htε_mem
    have hpeak : |sharpSqrtWitnessSol ε tε - 0| = Real.sqrt ε := by
      have harg : tε / ε = Real.pi / 2 := mul_div_cancel_right₀ _ hε_pos.ne'
      simp [sharpSqrtWitnessSol, tε, harg, abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [hpeak] at hstep
    have hsq_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε_pos
    have hsq_sq : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε_pos.le
    have hsqrt_lt : Real.sqrt ε < 1 / (C + 1) := by
      have hr : Real.sqrt (1 / (C + 1) ^ 2) = 1 / (C + 1) := by
        rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq (by positivity)]
      rw [← hr]
      exact Real.sqrt_lt_sqrt hε_pos.le hε_lt_C
    have hle1 : 1 ≤ C * Real.sqrt ε := by
      have hmul : Real.sqrt ε * 1 ≤ Real.sqrt ε * (C * Real.sqrt ε) := by
        calc
          Real.sqrt ε * 1 = Real.sqrt ε := mul_one _
          _ ≤ C * ε := hstep
          _ = C * (Real.sqrt ε * Real.sqrt ε) := by rw [hsq_sq]
          _ = Real.sqrt ε * (C * Real.sqrt ε) := by ring
      exact le_of_mul_le_mul_left hmul hsq_pos
    have hlt1 : C * Real.sqrt ε < 1 := by
      have hC_lt : C / (C + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      calc
        C * Real.sqrt ε ≤ C * (1 / (C + 1)) :=
          mul_le_mul_of_nonneg_left hsqrt_lt.le hC
        _ = C / (C + 1) := by ring
        _ < 1 := hC_lt
    linarith

end SharpSqrtCounterexample

end PaperLib.ODE
