/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Sobolev.PeriodicVector.SobolevBall
public import PaperLib.Probability.EmpiricalProcess.UniformStability
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Matrix.Basic

import PaperLib.NumericalAnalysis.NeuralNetwork.FourierNeuralOperator
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Semi-Implicit Spectral Schemes and Constrained Empirical Risk Minimization

This module formalizes semi-implicit Fourier spectral time-stepping schemes with multivariate
polynomial nonlinearity (`PaperLib.NeuralNetwork.SemiImplicitSpectralStep`,
`PaperLib.NeuralNetwork.SemiImplicitSpectralScheme`) on `UnitAddTorus.TorusEuclideanL2 d_x d_out`,
the spectral PDE operator class $\mathsf{S}^{\mathrm{poly}}$ (`PaperLib.NeuralNetwork.InClassSPoly`,
following Condition 3.3 of Chandramoorthy, Sanz-Alonso, and Waniorek (2026)) with verification
for the negation flow $u \mapsto -u$ (`PaperLib.NeuralNetwork.neg_id_inClassSPoly`), and
constrained empirical risk minimization (ERM) over `PaperLib.ProbabilityTheory.empiricalRisk`
(`PaperLib.NeuralNetwork.IsConstrainedERM`). All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.NeuralNetwork.SemiImplicitSpectralStep`,
  `PaperLib.NeuralNetwork.SemiImplicitSpectralStep.apply`,
  `PaperLib.NeuralNetwork.SemiImplicitSpectralScheme`,
  `PaperLib.NeuralNetwork.SemiImplicitSpectralScheme.eval`:
  single-step and multi-step semi-implicit Fourier spectral time integrators on
  `UnitAddTorus.TorusEuclideanL2 d_x d_out`.
- `PaperLib.NeuralNetwork.InClassSPoly`: operator class $\mathsf{S}^{\mathrm{poly}}$ of
  operators approximated in $L^2$ to order $O((K + 1)^{-a})$ on bounded Sobolev balls
  $\mathbb{B}_a(c_a)$ by stable semi-implicit Fourier spectral schemes.
- `PaperLib.NeuralNetwork.IsConstrainedERM`: constrained empirical risk minimizer over a
  hypothesis class on exact input-output operator pairs.

## Main results

- `PaperLib.NeuralNetwork.SemiImplicitSpectralStep.torusCosCoeff_apply_of_notMem`,
  `PaperLib.NeuralNetwork.SemiImplicitSpectralStep.torusSinCoeff_apply_of_notMem`,
  `PaperLib.NeuralNetwork.SemiImplicitSpectralStep.torusCosCoeff_apply_of_dt_zero`,
  `PaperLib.NeuralNetwork.SemiImplicitSpectralStep.torusSinCoeff_apply_of_dt_zero`:
  mode-truncation vanishing and explicit linear-step (`dt = 0`) Fourier coefficient formulas.
- `PaperLib.NeuralNetwork.SemiImplicitSpectralScheme.eval_apply`: realization unfolding for
  multi-step semi-implicit spectral schemes.
- `PaperLib.NeuralNetwork.inClassSPoly_iff`, `PaperLib.NeuralNetwork.neg_id_inClassSPoly`:
  unfolding characterization of $\mathsf{S}^{\mathrm{poly}}$ and verification for the negation
  operator $u \mapsto -u$.
- `PaperLib.NeuralNetwork.isConstrainedERM_def`, `PaperLib.NeuralNetwork.isConstrainedERM_iff`,
  `PaperLib.NeuralNetwork.isConstrainedERM_empiricalRisk_eq_zero`: definitional equivalences
  and zero empirical risk whenever the ground-truth operator lies in the hypothesis class.

## References

- M. Ledoux and M. Talagrand, *Probability in Banach Spaces*, Springer, 1991,
  `doi:10.1007/978-3-642-20212-4`.
- Z. Li, N. Kovachki, K. Azizzadenesheli, B. Liu, K. Bhattacharya, A. Stuart, and A. Anandkumar,
  *Fourier neural operator for parametric partial differential equations*, ICLR 2021,
  `arXiv:2010.08895`, `doi:10.48550/arxiv.2010.08895`.
- N. Chandramoorthy, D. Sanz-Alonso, and N. Waniorek, *From spectral methods to sample complexity
  bounds for Fourier neural operators*, 2026, `arXiv:2607.00320`, `doi:10.48550/arxiv.2607.00320`.

## Tags

spectral methods, Fourier neural operator, empirical risk minimization, Sobolev space
-/

public section

noncomputable section

section

open MeasureTheory UnitAddTorus
open NeuralNetwork

namespace PaperLib.NeuralNetwork

section SPolyAndERM

/-- Single step of a semi-implicit Fourier spectral time-stepping scheme on
`UnitAddTorus (Fin d_x)` with polynomial nonlinearity `nonlin` and frequency-domain linear
multiplier `symbol` truncated at mode cutoff `K`. -/
structure SemiImplicitSpectralStep (d_x d_out K : ℕ) where
  /-- Time step size `Δt`. -/
  dt : ℝ
  /-- Multivariate polynomial nonlinearity `P : ℝ^{d_out} → ℝ^{d_out}`. -/
  nonlin : Fin d_out → MvPolynomial (Fin d_out) ℝ
  /-- Linear Fourier multiplier matrix `A(k) ∈ ℂ^{d_out × d_out}` for the implicit step. -/
  symbol : (Fin d_x → ℤ) → Matrix (Fin d_out) (Fin d_out) ℂ
  /-- Conjugate symmetry `A(-k) = A(k)*_entrywise` preserving real-valuedness. -/
  symbol_neg : ∀ k, symbol (-k) = (symbol k).map star

namespace SemiImplicitSpectralStep

private def symbolLayer {d_x d_out K : ℕ} (S : SemiImplicitSpectralStep d_x d_out K) :
    FourierNeuralLayer d_x d_out K where
  weight := 0
  bias := 0
  spectralWeight := S.symbol
  spectralWeight_neg := S.symbol_neg

private lemma continuous_mvPolynomial_eval {d_x d_out : ℕ}
    (uK : C(UnitAddTorus (Fin d_x), EuclideanSpace ℝ (Fin d_out)))
    (P : MvPolynomial (Fin d_out) ℝ) :
    Continuous fun x : UnitAddTorus (Fin d_x) ↦ MvPolynomial.eval (fun i ↦ (uK x).ofLp i) P := by
  induction P using MvPolynomial.induction_on with
  | C r => simpa only [MvPolynomial.eval_C] using continuous_const
  | add p q hp hq =>
      simp_rw [MvPolynomial.eval_add]
      fun_prop
  | mul_X p i hp =>
      simp_rw [MvPolynomial.eval_mul, MvPolynomial.eval_X]
      have _hi : Continuous fun x : UnitAddTorus (Fin d_x) ↦ (uK x).ofLp i :=
        (PiLp.continuous_apply 2 (fun _ : Fin d_out ↦ ℝ) i).comp uK.continuous
      fun_prop

private def rhsCont {d_x d_out K : ℕ} (S : SemiImplicitSpectralStep d_x d_out K)
    (u : TorusEuclideanL2 d_x d_out) :
    C(UnitAddTorus (Fin d_x), EuclideanSpace ℝ (Fin d_out)) where
  toFun x :=
    let uK := torusBoxFourierProjCont (K + 1) u x
    uK + S.dt • WithLp.toLp 2 fun j : Fin d_out ↦
      MvPolynomial.eval (fun i : Fin d_out ↦ uK.ofLp i) (S.nonlin j)
  continuous_toFun := by
    let uK := torusBoxFourierProjCont (K + 1) u
    have hpoly : Continuous fun x : UnitAddTorus (Fin d_x) ↦
        WithLp.toLp 2 fun j : Fin d_out ↦
          MvPolynomial.eval (fun i : Fin d_out ↦ (uK x).ofLp i) (S.nonlin j) := by
      have hvec : Continuous fun x : UnitAddTorus (Fin d_x) ↦
          fun j : Fin d_out ↦
            MvPolynomial.eval (fun i : Fin d_out ↦ (uK x).ofLp i) (S.nonlin j) :=
        continuous_pi fun j ↦ continuous_mvPolynomial_eval uK (S.nonlin j)
      exact (by fun_prop :
        Continuous (WithLp.toLp 2 : (Fin d_out → ℝ) → EuclideanSpace ℝ (Fin d_out))).comp hvec
    exact uK.continuous.add (hpoly.const_smul S.dt)

/-- Evaluate one semi-implicit Fourier spectral step on `TorusEuclideanL2 d_x d_out`: evaluate the
box-truncated field `u_K` in physical space on `[-K, K]^{d_x} = torusModeBox d_x (K + 1)`, form
`w = u_K + dt * P(u_K)`, and apply `symbol k` modewise on `torusModeBox d_x (K + 1)`. -/
def apply {d_x d_out K : ℕ} (S : SemiImplicitSpectralStep d_x d_out K)
    (u : TorusEuclideanL2 d_x d_out) : TorusEuclideanL2 d_x d_out :=
  S.symbolLayer.spectralConvCLM
    (ContinuousMap.toLp 2 (volume : Measure (UnitAddTorus (Fin d_x))) ℝ (S.rhsCont u))

private lemma toLp_rhsCont_of_dt_zero {d_x d_out K : ℕ}
    (S : SemiImplicitSpectralStep d_x d_out K) (hdt : S.dt = 0)
    (u : TorusEuclideanL2 d_x d_out) :
    ContinuousMap.toLp 2 (volume : Measure (UnitAddTorus (Fin d_x))) ℝ (S.rhsCont u) =
      torusBoxFourierProjL2 (K + 1) u := by
  apply Lp.ext
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) volume (S.rhsCont u),
    coeFn_torusBoxFourierProjL2 (K + 1) u] with x h1 h2
  rw [h1, h2]
  simp [rhsCont, hdt]

/-- All cosine Fourier coefficients of `S.apply u` outside `torusModeBox d_x (K + 1)` vanish. -/
@[simp]
theorem torusCosCoeff_apply_of_notMem {d_x d_out K : ℕ}
    (S : SemiImplicitSpectralStep d_x d_out K) (u : TorusEuclideanL2 d_x d_out)
    {k : Fin d_x → ℤ} (hk : k ∉ torusModeBox d_x (K + 1)) :
    torusCosCoeff (S.apply u) k = 0 := by
  rw [apply, S.symbolLayer.torusCosCoeff_spectralConvCLM]
  simp [hk]

/-- All sine Fourier coefficients of `S.apply u` outside `torusModeBox d_x (K + 1)` vanish. -/
@[simp]
theorem torusSinCoeff_apply_of_notMem {d_x d_out K : ℕ}
    (S : SemiImplicitSpectralStep d_x d_out K) (u : TorusEuclideanL2 d_x d_out)
    {k : Fin d_x → ℤ} (hk : k ∉ torusModeBox d_x (K + 1)) :
    torusSinCoeff (S.apply u) k = 0 := by
  rw [apply, S.symbolLayer.torusSinCoeff_spectralConvCLM]
  simp [hk]

/-- Exact cosine Fourier coefficient formula for a linear semi-implicit step (`S.dt = 0`). -/
theorem torusCosCoeff_apply_of_dt_zero {d_x d_out K : ℕ}
    (S : SemiImplicitSpectralStep d_x d_out K) (hdt : S.dt = 0)
    (u : TorusEuclideanL2 d_x d_out) (k : Fin d_x → ℤ) :
    torusCosCoeff (S.apply u) k =
      if k ∈ torusModeBox d_x (K + 1) then
        WithLp.toLp 2 fun i ↦ (∑ j : Fin d_out, S.symbol k i j *
          ((torusCosCoeff u k).ofLp j + Complex.I * (torusSinCoeff u k).ofLp j)).re
      else 0 := by
  rw [apply, S.toLp_rhsCont_of_dt_zero hdt u, S.symbolLayer.torusCosCoeff_spectralConvCLM]
  by_cases hk : k ∈ torusModeBox d_x (K + 1)
  · simp [symbolLayer, hk, torusCosCoeff_torusBoxFourierProjL2,
      torusSinCoeff_torusBoxFourierProjL2]
  · simp [hk]

/-- Exact sine Fourier coefficient formula for a linear semi-implicit step (`S.dt = 0`). -/
theorem torusSinCoeff_apply_of_dt_zero {d_x d_out K : ℕ}
    (S : SemiImplicitSpectralStep d_x d_out K) (hdt : S.dt = 0)
    (u : TorusEuclideanL2 d_x d_out) (k : Fin d_x → ℤ) :
    torusSinCoeff (S.apply u) k =
      if k ∈ torusModeBox d_x (K + 1) then
        WithLp.toLp 2 fun i ↦ (∑ j : Fin d_out, S.symbol k i j *
          ((torusCosCoeff u k).ofLp j + Complex.I * (torusSinCoeff u k).ofLp j)).im
      else 0 := by
  rw [apply, S.toLp_rhsCont_of_dt_zero hdt u, S.symbolLayer.torusSinCoeff_spectralConvCLM]
  by_cases hk : k ∈ torusModeBox d_x (K + 1)
  · simp [symbolLayer, hk, torusCosCoeff_torusBoxFourierProjL2,
      torusSinCoeff_torusBoxFourierProjL2]
  · simp [hk]

end SemiImplicitSpectralStep

/-- Multi-step semi-implicit Fourier spectral scheme iterating `step.apply` for `numSteps` steps
starting from `torusBoxFourierProjL2 (modeCutoff + 1) u`. -/
structure SemiImplicitSpectralScheme (d_x d_out : ℕ) where
  /-- Spectral mode truncation cutoff `K`. -/
  modeCutoff : ℕ
  /-- Number of time steps. -/
  numSteps : ℕ
  /-- Single semi-implicit time step. -/
  step : SemiImplicitSpectralStep d_x d_out modeCutoff

namespace SemiImplicitSpectralScheme

/-- Realization of a `SemiImplicitSpectralScheme` on `TorusEuclideanL2 d_x d_out`. -/
def eval {d_x d_out : ℕ} (sc : SemiImplicitSpectralScheme d_x d_out)
    (u : TorusEuclideanL2 d_x d_out) : TorusEuclideanL2 d_x d_out :=
  Nat.iterate sc.step.apply sc.numSteps (torusBoxFourierProjL2 (sc.modeCutoff + 1) u)

/-- Unfolding of `SemiImplicitSpectralScheme.eval` on an input field `u`. -/
theorem eval_apply {d_x d_out : ℕ} (sc : SemiImplicitSpectralScheme d_x d_out)
    (u : TorusEuclideanL2 d_x d_out) :
    sc.eval u =
      Nat.iterate sc.step.apply sc.numSteps (torusBoxFourierProjL2 (sc.modeCutoff + 1) u) := by
  rfl

end SemiImplicitSpectralScheme

/-- Operator class $\mathsf{S}^{\mathrm{poly}}$ (Condition 3.3 of Chandramoorthy, Sanz-Alonso,
and Waniorek, 2026) on $\mathbb{B}_a(c_a)$:
`Φ` is approximated on $\mathbb{B}_a(c_a)$ to
$O((K + 1)^{-a})$ in $L^2$ by a family of stable semi-implicit Fourier spectral schemes of
polynomial degree `≤ d_poly`, polynomially bounded step counts `≤ C_coeff * (K + 1) ^ α`, bounded
step sizes and polynomial/spectral coefficients, and uniformly bounded intermediate iterates on
$\mathbb{B}_a(c_a)$. -/
def InClassSPoly (d_x d_out : ℕ) (a c_a : ℝ)
    (Φ : TorusEuclideanL2 d_x d_out → TorusEuclideanL2 d_x d_out) : Prop :=
  ∃ (d_poly : ℕ) (C_approx C_coeff C_stab α : ℝ),
    0 < C_approx ∧ 0 < C_coeff ∧ 0 < C_stab ∧ 0 < α ∧
    ∃ schemes : ℕ → SemiImplicitSpectralScheme d_x d_out,
      (∀ K : ℕ, (schemes K).modeCutoff = K ∧
        (∀ j : Fin d_out, ((schemes K).step.nonlin j).totalDegree ≤ d_poly) ∧
        (∀ (j : Fin d_out) (m : Fin d_out →₀ ℕ),
          |((schemes K).step.nonlin j).coeff m| ≤ C_coeff) ∧
        ((schemes K).numSteps : ℝ) ≤ C_coeff * ((K : ℝ) + 1) ^ α ∧
        |(schemes K).step.dt| ≤ C_coeff ∧
        (∀ k ∈ torusModeBox d_x (K + 1), ∀ i j : Fin d_out,
          ‖(schemes K).step.symbol k i j‖ ≤ C_coeff) ∧
        (∀ u ∈ euclideanSobolevBall d_x d_out a c_a, ∀ m ≤ (schemes K).numSteps,
          ‖Nat.iterate (schemes K).step.apply m (torusBoxFourierProjL2 (K + 1) u)‖ ≤ C_stab)) ∧
      (∀ u ∈ euclideanSobolevBall d_x d_out a c_a, ∀ K : ℕ,
        ‖(schemes K).eval u - Φ u‖ ≤ C_approx * ((K : ℝ) + 1) ^ (-a))

/-- Characterization equivalence unfolding `InClassSPoly`. -/
theorem inClassSPoly_iff (d_x d_out : ℕ) (a c_a : ℝ)
    (Φ : TorusEuclideanL2 d_x d_out → TorusEuclideanL2 d_x d_out) :
    InClassSPoly d_x d_out a c_a Φ ↔
      ∃ (d_poly : ℕ) (C_approx C_coeff C_stab α : ℝ),
        0 < C_approx ∧ 0 < C_coeff ∧ 0 < C_stab ∧ 0 < α ∧
        ∃ schemes : ℕ → SemiImplicitSpectralScheme d_x d_out,
          (∀ K : ℕ, (schemes K).modeCutoff = K ∧
            (∀ j : Fin d_out, ((schemes K).step.nonlin j).totalDegree ≤ d_poly) ∧
            (∀ (j : Fin d_out) (m : Fin d_out →₀ ℕ),
              |((schemes K).step.nonlin j).coeff m| ≤ C_coeff) ∧
            ((schemes K).numSteps : ℝ) ≤ C_coeff * ((K : ℝ) + 1) ^ α ∧
            |(schemes K).step.dt| ≤ C_coeff ∧
            (∀ k ∈ torusModeBox d_x (K + 1), ∀ i j : Fin d_out,
              ‖(schemes K).step.symbol k i j‖ ≤ C_coeff) ∧
            (∀ u ∈ euclideanSobolevBall d_x d_out a c_a, ∀ m ≤ (schemes K).numSteps,
              ‖Nat.iterate (schemes K).step.apply m (torusBoxFourierProjL2 (K + 1) u)‖ ≤
                C_stab)) ∧
          (∀ u ∈ euclideanSobolevBall d_x d_out a c_a, ∀ K : ℕ,
            ‖(schemes K).eval u - Φ u‖ ≤ C_approx * ((K : ℝ) + 1) ^ (-a)) := by
  rfl

/-- The negation flow `u ↦ -u` satisfies `InClassSPoly` on `euclideanSobolevBall d_x d_out a c_a`
for all `0 ≤ a` and `0 ≤ c_a`. -/
theorem neg_id_inClassSPoly {d_x d_out : ℕ} {a c_a : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c_a) :
    InClassSPoly d_x d_out a c_a (fun u : TorusEuclideanL2 d_x d_out ↦ -u) := by
  let negStep (K : ℕ) : SemiImplicitSpectralStep d_x d_out K :=
    { dt := 0
      nonlin := 0
      symbol := fun _ ↦ (-1 : Matrix (Fin d_out) (Fin d_out) ℂ)
      symbol_neg := fun _ ↦ by ext i j; by_cases h : i = j <;> simp [h] }
  let schemes (K : ℕ) : SemiImplicitSpectralScheme d_x d_out :=
    { modeCutoff := K
      numSteps := 1
      step := negStep K }
  have hstep_neg (K : ℕ) (u : TorusEuclideanL2 d_x d_out) :
      (negStep K).apply u = -torusBoxFourierProjL2 (K + 1) u := by
    refine eq_of_torusCoeff_eq (fun k ↦ ?_) (fun k ↦ ?_)
    · by_cases hk : k ∈ torusModeBox d_x (K + 1)
      · rw [(negStep K).torusCosCoeff_apply_of_dt_zero rfl u k, torusCosCoeff_lp_neg,
          torusCosCoeff_torusBoxFourierProjL2]
        simp only [hk, ↓reduceIte]
        ext i
        simp only [negStep, PiLp.neg_apply]
        rw [Finset.sum_eq_single i]
        · simp [Complex.neg_re]
        · intro j _ hji; simp [hji.symm]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · rw [(negStep K).torusCosCoeff_apply_of_notMem u hk, torusCosCoeff_lp_neg,
          torusCosCoeff_torusBoxFourierProjL2]
        simp [hk]
    · by_cases hk : k ∈ torusModeBox d_x (K + 1)
      · rw [(negStep K).torusSinCoeff_apply_of_dt_zero rfl u k, torusSinCoeff_lp_neg,
          torusSinCoeff_torusBoxFourierProjL2]
        simp only [hk, ↓reduceIte]
        ext i
        simp only [negStep, PiLp.neg_apply]
        rw [Finset.sum_eq_single i]
        · simp [Complex.neg_im]
        · intro j _ hji; simp [hji.symm]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · rw [(negStep K).torusSinCoeff_apply_of_notMem u hk, torusSinCoeff_lp_neg,
          torusSinCoeff_torusBoxFourierProjL2]
        simp [hk]
  have htrunc_le (K : ℕ) (u : TorusEuclideanL2 d_x d_out)
      (hu : u ∈ euclideanSobolevBall d_x d_out a c_a) :
      ‖torusBoxFourierProjL2 (K + 1) u‖ ≤ c_a :=
    (norm_torusBoxFourierProjL2_le (K + 1) u).trans (norm_le_of_mem_sobolevBall ha hu)
  refine ⟨0, max c_a 1, 1, max c_a 1, 1, by positivity, one_pos, by positivity, one_pos,
    schemes, fun K ↦ ?_, fun u hu K ↦ ?_⟩
  · refine ⟨rfl, fun _ ↦ by simp [schemes, negStep], fun _ _ ↦ by simp [schemes, negStep],
      by simp only [schemes, Nat.cast_one, one_mul, Real.rpow_one]
         linarith [Nat.cast_nonneg (α := ℝ) K],
      by simp [schemes, negStep], fun k _ i j ↦ ?_, fun u hu m hm ↦ ?_⟩
    · dsimp only [schemes, negStep]
      by_cases hij : i = j <;> simp [hij]
    · have hm01 : m = 0 ∨ m = 1 := by simp only [schemes] at hm; omega
      rcases hm01 with rfl | rfl
      · simpa using (htrunc_le K u hu).trans (le_max_left c_a 1)
      · simp only [schemes, Function.iterate_one, hstep_neg, torusBoxFourierProjL2_idem, norm_neg]
        exact (htrunc_le K u hu).trans (le_max_left c_a 1)
  · simp only [SemiImplicitSpectralScheme.eval, schemes, Function.iterate_one, hstep_neg,
      torusBoxFourierProjL2_idem]
    rw [show -torusBoxFourierProjL2 (K + 1) u - -u = -(torusBoxFourierProjL2 (K + 1) u - u) by
        abel, norm_neg]
    exact (norm_torusBoxFourierProjL2_succ_sub_le_of_mem_sobolevBall ha hc hu).trans
      (mul_le_mul_of_nonneg_right (le_max_left c_a 1) (by positivity))

/-- Constrained empirical risk minimizer (ERM) over hypothesis class `ℱ ⊆ (Ω → Ω)` on exact
input-output pairs `(s i, Φ (s i))` minimizing `PaperLib.ProbabilityTheory.empiricalRisk`. -/
def IsConstrainedERM {ι Ω : Type*} [Fintype ι] [PseudoMetricSpace Ω]
    (ℱ : Set (Ω → Ω)) (Φ : Ω → Ω) (s : ι → Ω) (Φ_hat : Ω → Ω) : Prop :=
  Φ_hat ∈ ℱ ∧ ∀ f ∈ ℱ,
    PaperLib.ProbabilityTheory.empiricalRisk (fun h u ↦ dist (h u) (Φ u) ^ 2) Φ_hat s ≤
      PaperLib.ProbabilityTheory.empiricalRisk (fun h u ↦ dist (h u) (Φ u) ^ 2) f s

/-- Definitional unfolding of `IsConstrainedERM`. -/
theorem isConstrainedERM_def {ι Ω : Type*} [Fintype ι] [PseudoMetricSpace Ω]
    (ℱ : Set (Ω → Ω)) (Φ : Ω → Ω) (s : ι → Ω) (Φ_hat : Ω → Ω) :
    IsConstrainedERM ℱ Φ s Φ_hat =
      (Φ_hat ∈ ℱ ∧ ∀ f ∈ ℱ,
        PaperLib.ProbabilityTheory.empiricalRisk (fun h u ↦ dist (h u) (Φ u) ^ 2) Φ_hat s ≤
          PaperLib.ProbabilityTheory.empiricalRisk (fun h u ↦ dist (h u) (Φ u) ^ 2) f s) := by
  rfl

/-- Characterization equivalence unfolding `IsConstrainedERM`. -/
theorem isConstrainedERM_iff {ι Ω : Type*} [Fintype ι] [PseudoMetricSpace Ω]
    (ℱ : Set (Ω → Ω)) (Φ : Ω → Ω) (s : ι → Ω) (Φ_hat : Ω → Ω) :
    IsConstrainedERM ℱ Φ s Φ_hat ↔
      Φ_hat ∈ ℱ ∧ ∀ f ∈ ℱ,
        PaperLib.ProbabilityTheory.empiricalRisk (fun h u ↦ dist (h u) (Φ u) ^ 2) Φ_hat s ≤
          PaperLib.ProbabilityTheory.empiricalRisk (fun h u ↦ dist (h u) (Φ u) ^ 2) f s := by
  rfl

/-- Whenever the ground-truth operator `Φ` lies in the hypothesis class `ℱ`, any constrained
empirical risk minimizer attains zero empirical risk on the exact pairs `(s i, Φ (s i))`. -/
theorem isConstrainedERM_empiricalRisk_eq_zero {ι Ω : Type*} [Fintype ι] [PseudoMetricSpace Ω]
    {ℱ : Set (Ω → Ω)} {Φ : Ω → Ω} {s : ι → Ω} {Φ_hat : Ω → Ω}
    (hERM : IsConstrainedERM ℱ Φ s Φ_hat) (hΦ : Φ ∈ ℱ) :
    PaperLib.ProbabilityTheory.empiricalRisk (fun h u ↦ dist (h u) (Φ u) ^ 2) Φ_hat s = 0 := by
  have hle := hERM.2 Φ hΦ
  have hzero :
      PaperLib.ProbabilityTheory.empiricalRisk (fun h u ↦ dist (h u) (Φ u) ^ 2) Φ s = 0 := by
    simp [PaperLib.ProbabilityTheory.empiricalRisk_apply]
  have hge :
      0 ≤ PaperLib.ProbabilityTheory.empiricalRisk (fun h u ↦ dist (h u) (Φ u) ^ 2) Φ_hat s :=
    PaperLib.ProbabilityTheory.empiricalRisk_nonneg fun _ ↦ sq_nonneg _
  linarith

end SPolyAndERM

end PaperLib.NeuralNetwork

end
