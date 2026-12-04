module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Linear Variational and Adjoint Delay Equations and Bilinear Conservation

This module develops the differential and integral duality between the $\mu$-shifted forward
Floquet variational delay equation and the $\mu$-shifted backward adjoint delay equation for
retarded delay-differential equations with constant delay $\tau \in \mathbb{R}$, together with the
Hale--Novi\v{c}enko--Pyragas $e^{-\mu\tau}$-weighted structural bilinear conservation law,
proved under standard Lean axioms.

## Main definitions

* `PaperLib.Dynamics.delayVarRHS`: the $\mu$-shifted linear variational delay operator.
* `PaperLib.Dynamics.delayAdjRHS`: the $\mu$-shifted formal adjoint delay operator.
* `PaperLib.Dynamics.delayBilinearPairing`: the $e^{-\mu\tau}$-weighted
  Hale--Novi\v{c}enko--Pyragas structural bilinear pairing.

## Main results

* `PaperLib.Dynamics.delayVarRHS_zero`, `PaperLib.Dynamics.delayAdjRHS_zero`: reduction of the
  $\mu$-shifted operators to the unshifted equations at $\mu = 0$.
* `PaperLib.Dynamics.delayVarRHS_exp_mul`, `PaperLib.Dynamics.delayAdjRHS_exp_neg_mul`:
  exponential-shift algebraic identities for the variational and adjoint operators.
* `PaperLib.Dynamics.hasDerivAt_exp_mul_delayVar_iff`,
  `PaperLib.Dynamics.hasDerivAt_exp_neg_mul_delayAdj_iff`: exponential conjugation equivalences
  reducing the $\mu$-shifted variational and adjoint delay equations to the unshifted equations
  ($\mu = 0$).
* `PaperLib.Dynamics.hasDerivAt_delayBilinearPairing_zero`,
  `PaperLib.Dynamics.delayBilinearPairing_eq_const`: the Hale--Novi\v{c}enko--Pyragas bilinear
  conservation law showing that the structural bilinear pairing has zero time derivative and is
  constant along paired solutions.

## References

* J. K. Hale and S. M. Verduyn Lunel, *Introduction to Functional Differential Equations*,
  Applied Mathematical Sciences, Springer, 1993, doi:10.1007/978-1-4612-4342-7.
* V. Novičenko and K. Pyragas, *Phase reduction of weakly perturbed limit cycle oscillations in
  time-delay systems*, Physica D: Nonlinear Phenomena (2012), doi:10.1016/j.physd.2012.03.001.
* R. Nicks, R. Allen, and S. Coombes, *Phase and amplitude responses for delay equations using
  harmonic balance*, Physical Review E (2024), doi:10.1103/physreve.110.l012202.
-/

public section

open Matrix MeasureTheory
open scoped Topology

namespace PaperLib.Dynamics

/-! ### Linear Variational and Adjoint Delay Operators and Bilinear Pairing -/

section Operators

/-- The $\mu$-shifted linear variational delay operator
$(\mathcal{L}_{A_0, A_1, \tau, \mu}\rho)(t) =
  (A_0(t) - \mu I_m)\rho(t) + e^{-\mu\tau} A_1(t)\rho(t - \tau)$
acting on trajectories $\rho : \mathbb{R} \to \mathbb{R}^m$. -/
noncomputable def delayVarRHS {m : ℕ} (A₀ A₁ : ℝ → Matrix (Fin m) (Fin m) ℝ) (τ μ : ℝ)
    (ρ : ℝ → Fin m → ℝ) (t : ℝ) : Fin m → ℝ :=
  (A₀ t - μ • (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ ρ t +
    Real.exp (-μ * τ) • (A₁ t *ᵥ ρ (t - τ))

/-- Definitional equality for `PaperLib.Dynamics.delayVarRHS`. -/
theorem delayVarRHS_def {m : ℕ} (A₀ A₁ : ℝ → Matrix (Fin m) (Fin m) ℝ) (τ μ : ℝ)
    (ρ : ℝ → Fin m → ℝ) :
    delayVarRHS A₀ A₁ τ μ ρ = fun t ↦
      (A₀ t - μ • (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ ρ t +
        Real.exp (-μ * τ) • (A₁ t *ᵥ ρ (t - τ)) := by
  rfl

/-- Pointwise evaluation of `PaperLib.Dynamics.delayVarRHS`. -/
@[simp, grind =]
theorem delayVarRHS_apply {m : ℕ} (A₀ A₁ : ℝ → Matrix (Fin m) (Fin m) ℝ) (τ μ : ℝ)
    (ρ : ℝ → Fin m → ℝ) (t : ℝ) :
    delayVarRHS A₀ A₁ τ μ ρ t =
      (A₀ t - μ • (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ ρ t +
        Real.exp (-μ * τ) • (A₁ t *ᵥ ρ (t - τ)) := by
  rfl

/-- At Floquet exponent `μ = 0`, `PaperLib.Dynamics.delayVarRHS` reduces to the unshifted
variational delay operator $A_0(t)\rho(t) + A_1(t)\rho(t - \tau)$. -/
theorem delayVarRHS_zero {m : ℕ} (A₀ A₁ : ℝ → Matrix (Fin m) (Fin m) ℝ) (τ : ℝ)
    (ρ : ℝ → Fin m → ℝ) (t : ℝ) :
    delayVarRHS A₀ A₁ τ 0 ρ t = A₀ t *ᵥ ρ t + A₁ t *ᵥ ρ (t - τ) := by
  simp

/-- The $\mu$-shifted formal adjoint delay operator
$(\mathcal{L}^*_{A_0, A_1, \tau, \mu} q)(t) =
  -(A_0(t)^{\mathsf{T}} - \mu I_m)q(t) - e^{-\mu\tau} A_1(t + \tau)^{\mathsf{T}} q(t + \tau)$
acting on adjoint trajectories $q : \mathbb{R} \to \mathbb{R}^m$. -/
noncomputable def delayAdjRHS {m : ℕ} (A₀ A₁ : ℝ → Matrix (Fin m) (Fin m) ℝ) (τ μ : ℝ)
    (q : ℝ → Fin m → ℝ) (t : ℝ) : Fin m → ℝ :=
  -((A₀ t)ᵀ - μ • (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ q t -
    Real.exp (-μ * τ) • ((A₁ (t + τ))ᵀ *ᵥ q (t + τ))

/-- Definitional equality for `PaperLib.Dynamics.delayAdjRHS`. -/
theorem delayAdjRHS_def {m : ℕ} (A₀ A₁ : ℝ → Matrix (Fin m) (Fin m) ℝ) (τ μ : ℝ)
    (q : ℝ → Fin m → ℝ) :
    delayAdjRHS A₀ A₁ τ μ q = fun t ↦
      -((A₀ t)ᵀ - μ • (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ q t -
        Real.exp (-μ * τ) • ((A₁ (t + τ))ᵀ *ᵥ q (t + τ)) := by
  rfl

/-- Pointwise evaluation of `PaperLib.Dynamics.delayAdjRHS`. -/
@[simp, grind =]
theorem delayAdjRHS_apply {m : ℕ} (A₀ A₁ : ℝ → Matrix (Fin m) (Fin m) ℝ) (τ μ : ℝ)
    (q : ℝ → Fin m → ℝ) (t : ℝ) :
    delayAdjRHS A₀ A₁ τ μ q t =
      -((A₀ t)ᵀ - μ • (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ q t -
        Real.exp (-μ * τ) • ((A₁ (t + τ))ᵀ *ᵥ q (t + τ)) := by
  rfl

/-- At Floquet exponent `μ = 0`, `PaperLib.Dynamics.delayAdjRHS` reduces to the unshifted phase
adjoint delay operator $-A_0(t)^{\mathsf{T}} q(t) - A_1(t + \tau)^{\mathsf{T}} q(t + \tau)$. -/
theorem delayAdjRHS_zero {m : ℕ} (A₀ A₁ : ℝ → Matrix (Fin m) (Fin m) ℝ) (τ : ℝ)
    (q : ℝ → Fin m → ℝ) (t : ℝ) :
    delayAdjRHS A₀ A₁ τ 0 q t = -(A₀ t)ᵀ *ᵥ q t - (A₁ (t + τ))ᵀ *ᵥ q (t + τ) := by
  simp

/-- The $e^{-\mu\tau}$-weighted Hale--Novi\v{c}enko--Pyragas structural bilinear pairing
$\langle q, \rho \rangle_{\tau, \mu}(t) = q(t)^{\mathsf{T}}\rho(t) +
  e^{-\mu\tau} \int_{-\tau}^0 q(t + \tau + \zeta)^{\mathsf{T}}
  A_1(t + \tau + \zeta)\rho(t + \zeta)\,\mathrm{d}\zeta$. -/
noncomputable def delayBilinearPairing {m : ℕ} (A₁ : ℝ → Matrix (Fin m) (Fin m) ℝ) (τ μ : ℝ)
    (q ρ : ℝ → Fin m → ℝ) (t : ℝ) : ℝ :=
  dotProduct (q t) (ρ t) +
    Real.exp (-μ * τ) *
      ∫ ζ in (-τ)..0, dotProduct (q (t + τ + ζ)) (A₁ (t + τ + ζ) *ᵥ ρ (t + ζ))

/-- Definitional equality for `PaperLib.Dynamics.delayBilinearPairing`. -/
theorem delayBilinearPairing_def {m : ℕ} (A₁ : ℝ → Matrix (Fin m) (Fin m) ℝ) (τ μ : ℝ)
    (q ρ : ℝ → Fin m → ℝ) :
    delayBilinearPairing A₁ τ μ q ρ = fun t ↦
      dotProduct (q t) (ρ t) +
        Real.exp (-μ * τ) *
          ∫ ζ in (-τ)..0, dotProduct (q (t + τ + ζ)) (A₁ (t + τ + ζ) *ᵥ ρ (t + ζ)) := by
  rfl

/-- Pointwise evaluation of `PaperLib.Dynamics.delayBilinearPairing`. -/
@[simp, grind =]
theorem delayBilinearPairing_apply {m : ℕ} (A₁ : ℝ → Matrix (Fin m) (Fin m) ℝ) (τ μ : ℝ)
    (q ρ : ℝ → Fin m → ℝ) (t : ℝ) :
    delayBilinearPairing A₁ τ μ q ρ t =
      dotProduct (q t) (ρ t) +
        Real.exp (-μ * τ) *
          ∫ ζ in (-τ)..0, dotProduct (q (t + τ + ζ)) (A₁ (t + τ + ζ) *ᵥ ρ (t + ζ)) := by
  rfl

end Operators

/-! ### Exponential Conjugation of Shifted Delay Equations -/

section ExponentialConjugation

/-- Algebraic identity relating the unshifted variational operator on $s \mapsto e^{\mu s}\rho(s)$
to the $\mu$-shifted variational operator on $\rho$. -/
theorem delayVarRHS_exp_mul {m : ℕ} (A₀ A₁ : ℝ → Matrix (Fin m) (Fin m) ℝ) (τ μ : ℝ)
    (ρ : ℝ → Fin m → ℝ) (t : ℝ) :
    delayVarRHS A₀ A₁ τ 0 (fun s ↦ Real.exp (μ * s) • ρ s) t =
      Real.exp (μ * t) • (delayVarRHS A₀ A₁ τ μ ρ t + μ • ρ t) := by
  ext i
  simp only [delayVarRHS_apply, zero_smul, sub_zero, neg_zero, zero_mul, Real.exp_zero, one_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_smul, Matrix.sub_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply]
  have hexp : Real.exp (μ * (t - τ)) = Real.exp (μ * t) * Real.exp (-μ * τ) := by
    rw [← Real.exp_add]
    ring_nf
  rw [hexp]
  ring

/-- Algebraic identity relating the unshifted adjoint operator on $s \mapsto e^{-\mu s}q(s)$
to the $\mu$-shifted adjoint operator on $q$. -/
theorem delayAdjRHS_exp_neg_mul {m : ℕ} (A₀ A₁ : ℝ → Matrix (Fin m) (Fin m) ℝ) (τ μ : ℝ)
    (q : ℝ → Fin m → ℝ) (t : ℝ) :
    delayAdjRHS A₀ A₁ τ 0 (fun s ↦ Real.exp (-μ * s) • q s) t =
      Real.exp (-μ * t) • (delayAdjRHS A₀ A₁ τ μ q t - μ • q t) := by
  ext i
  simp only [delayAdjRHS_apply, zero_smul, sub_zero, neg_zero, zero_mul, Real.exp_zero, one_smul,
    Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_smul, Matrix.neg_mulVec,
    Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hexp : Real.exp (-μ * (t + τ)) = Real.exp (-μ * t) * Real.exp (-μ * τ) := by
    rw [← Real.exp_add]
    ring_nf
  rw [hexp]
  ring

private lemma hasDerivAt_exp_mul_smul {m : ℕ} (c : ℝ) {f : ℝ → Fin m → ℝ} {f' : Fin m → ℝ}
    {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ Real.exp (c * s) • f s)
      (Real.exp (c * t) • (c • f t + f')) t := by
  have hexp : HasDerivAt (fun s ↦ Real.exp (c * s)) (Real.exp (c * t) * c) t := by
    simpa using ((hasDerivAt_id t).const_mul c).exp
  convert hexp.smul hf using 1
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Exponential conjugation for the forward variational delay equation: $s \mapsto e^{\mu s}\rho(s)$
solves the unshifted variational equation ($\mu = 0$) at $t$ if and only if $\rho$ solves the
$\mu$-shifted variational equation at $t$. -/
theorem hasDerivAt_exp_mul_delayVar_iff {m : ℕ}
    (A₀ A₁ : ℝ → Matrix (Fin m) (Fin m) ℝ) (τ μ : ℝ) (ρ : ℝ → Fin m → ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ Real.exp (μ * s) • ρ s)
      (delayVarRHS A₀ A₁ τ 0 (fun s ↦ Real.exp (μ * s) • ρ s) t) t ↔
      HasDerivAt ρ (delayVarRHS A₀ A₁ τ μ ρ t) t := by
  constructor
  · intro hh
    have hρ' := hasDerivAt_exp_mul_smul (-μ) hh
    have hfun : (fun s ↦ Real.exp (-μ * s) • (Real.exp (μ * s) • ρ s)) = ρ := by
      ext s i
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul]
    rw [hfun] at hρ'
    convert hρ' using 1
    rw [delayVarRHS_exp_mul]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : Real.exp (-μ * t) * Real.exp (μ * t) = 1 := by
      rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
    have h2 : Real.exp (-μ * t) * (-μ * (Real.exp (μ * t) * ρ t i)) = -μ * ρ t i := by
      linear_combination (-μ * ρ t i) * h1
    have h3 : Real.exp (-μ * t) * (Real.exp (μ * t) * (delayVarRHS A₀ A₁ τ μ ρ t i + μ * ρ t i)) =
        delayVarRHS A₀ A₁ τ μ ρ t i + μ * ρ t i := by
      rw [← mul_assoc, h1, one_mul]
    rw [mul_add, h2, h3]
    ring
  · intro hρ
    convert hasDerivAt_exp_mul_smul μ hρ using 1
    rw [delayVarRHS_exp_mul, add_comm]

/-- Exponential conjugation for the backward adjoint delay equation: $s \mapsto e^{-\mu s}q(s)$
solves the unshifted adjoint equation ($\mu = 0$) at $t$ if and only if $q$ solves the
$\mu$-shifted adjoint equation at $t$. -/
theorem hasDerivAt_exp_neg_mul_delayAdj_iff {m : ℕ}
    (A₀ A₁ : ℝ → Matrix (Fin m) (Fin m) ℝ) (τ μ : ℝ) (q : ℝ → Fin m → ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ Real.exp (-μ * s) • q s)
      (delayAdjRHS A₀ A₁ τ 0 (fun s ↦ Real.exp (-μ * s) • q s) t) t ↔
      HasDerivAt q (delayAdjRHS A₀ A₁ τ μ q t) t := by
  constructor
  · intro hw
    have hq' := hasDerivAt_exp_mul_smul μ hw
    have hfun : (fun s ↦ Real.exp (μ * s) • (Real.exp (-μ * s) • q s)) = q := by
      ext s i
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [← mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_mul]
    rw [hfun] at hq'
    convert hq' using 1
    rw [delayAdjRHS_exp_neg_mul]
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : Real.exp (μ * t) * Real.exp (-μ * t) = 1 := by
      rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]
    have h2 : Real.exp (μ * t) * (μ * (Real.exp (-μ * t) * q t i)) = μ * q t i := by
      linear_combination (μ * q t i) * h1
    have h3 : Real.exp (μ * t) * (Real.exp (-μ * t) * (delayAdjRHS A₀ A₁ τ μ q t i - μ * q t i)) =
        delayAdjRHS A₀ A₁ τ μ q t i - μ * q t i := by
      rw [← mul_assoc, h1, one_mul]
    rw [mul_add, h2, h3]
    ring
  · intro hq
    convert hasDerivAt_exp_mul_smul (-μ) hq using 1
    rw [delayAdjRHS_exp_neg_mul]
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

end ExponentialConjugation

/-! ### Hale--Novičenko--Pyragas Bilinear Conservation Law -/

section BilinearConservation

private lemma hasDerivAt_dotProduct {m : ℕ} {q ρ : ℝ → Fin m → ℝ} {q' ρ' : Fin m → ℝ} {t : ℝ}
    (hq : HasDerivAt q q' t) (hρ : HasDerivAt ρ ρ' t) :
    HasDerivAt (fun s ↦ dotProduct (q s) (ρ s)) (dotProduct q' (ρ t) + dotProduct (q t) ρ') t := by
  have hcoord : ∀ i : Fin m,
      HasDerivAt (fun s ↦ q s i * ρ s i) (q' i * ρ t i + q t i * ρ' i) t := by
    intro i
    have hqi : HasDerivAt (fun s ↦ q s i) (q' i) t :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt
        t hq
    have hρi : HasDerivAt (fun s ↦ ρ s i) (ρ' i) t :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt
        t hρ
    convert hqi.mul hρi using 1
  simpa [dotProduct, Finset.sum_add_distrib] using HasDerivAt.fun_sum fun i _ ↦ hcoord i

private lemma dotProduct_transpose_mulVec {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (u v : Fin m → ℝ) :
    dotProduct (Mᵀ *ᵥ u) v = dotProduct u (M *ᵥ v) := by
  rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]

private lemma dotProduct_delayAdjRHS_add_delayVarRHS {m : ℕ}
    (A₀ A₁ : ℝ → Matrix (Fin m) (Fin m) ℝ) (τ μ : ℝ) (q ρ : ℝ → Fin m → ℝ) (t : ℝ) :
    dotProduct (delayAdjRHS A₀ A₁ τ μ q t) (ρ t) +
      dotProduct (q t) (delayVarRHS A₀ A₁ τ μ ρ t) =
      Real.exp (-μ * τ) *
        (dotProduct (q t) (A₁ t *ᵥ ρ (t - τ)) -
          dotProduct (q (t + τ)) (A₁ (t + τ) *ᵥ ρ t)) := by
  simp only [delayAdjRHS_apply, delayVarRHS_apply, Matrix.neg_mulVec, sub_dotProduct,
    neg_dotProduct, smul_dotProduct, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hT₀ : ((A₀ t)ᵀ - μ • (1 : Matrix (Fin m) (Fin m) ℝ)) =
      (A₀ t - μ • (1 : Matrix (Fin m) (Fin m) ℝ))ᵀ := by
    simp
  rw [hT₀, dotProduct_transpose_mulVec, dotProduct_transpose_mulVec]
  ring

private lemma continuous_sum_finset {α ι M : Type*} [TopologicalSpace α] [TopologicalSpace M]
    [AddCommMonoid M] [ContinuousAdd M] (s : Finset ι) {f : ι → α → M}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_delayBilinearIntegrand {m : ℕ}
    {A₁ : ℝ → Matrix (Fin m) (Fin m) ℝ} {q ρ : ℝ → Fin m → ℝ} (τ : ℝ)
    (hA₁ : Continuous A₁) (hq : Continuous q) (hρ : Continuous ρ) :
    Continuous (fun s ↦ dotProduct (q (s + τ)) (A₁ (s + τ) *ᵥ ρ s)) := by
  have hshift : Continuous (fun s : ℝ ↦ s + τ) := continuous_id.add continuous_const
  refine continuous_sum_finset (Finset.univ : Finset (Fin m)) fun i _ ↦ ?_
  refine ((continuous_apply i).comp (hq.comp hshift)).mul ?_
  refine continuous_sum_finset (Finset.univ : Finset (Fin m)) fun j _ ↦ ?_
  exact ((continuous_apply j).comp ((continuous_apply i).comp (hA₁.comp hshift))).mul
    ((continuous_apply j).comp hρ)

/-- Along continuous global solutions $\rho$ and $q$ of the $\mu$-shifted variational and adjoint
delay equations, the Hale--Novi\v{c}enko--Pyragas bilinear pairing has zero time derivative at every
$t \in \mathbb{R}$. -/
theorem hasDerivAt_delayBilinearPairing_zero {m : ℕ}
    (A₀ A₁ : ℝ → Matrix (Fin m) (Fin m) ℝ) (τ μ : ℝ) (q ρ : ℝ → Fin m → ℝ)
    (hA₁ : Continuous A₁) (hq_cont : Continuous q) (hρ_cont : Continuous ρ)
    (hρ : ∀ s, HasDerivAt ρ (delayVarRHS A₀ A₁ τ μ ρ s) s)
    (hq : ∀ s, HasDerivAt q (delayAdjRHS A₀ A₁ τ μ q s) s) (t : ℝ) :
    HasDerivAt (delayBilinearPairing A₁ τ μ q ρ) 0 t := by
  let g : ℝ → ℝ := fun s ↦ dotProduct (q (s + τ)) (A₁ (s + τ) *ᵥ ρ s)
  have hg_cont : Continuous g := continuous_delayBilinearIntegrand τ hA₁ hq_cont hρ_cont
  let F : ℝ → ℝ := fun u ↦ ∫ s in (0 : ℝ)..u, g s
  have hF : ∀ u : ℝ, HasDerivAt F (g u) u := fun u ↦
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 u)
      (hg_cont.stronglyMeasurableAtFilter volume (𝓝 u)) hg_cont.continuousAt
  have hint_eq : (fun u ↦ ∫ ζ in (-τ)..0,
      dotProduct (q (u + τ + ζ)) (A₁ (u + τ + ζ) *ᵥ ρ (u + ζ))) =
      fun u ↦ F u - F (u - τ) := by
    ext u
    have hre : (fun ζ ↦ dotProduct (q (u + τ + ζ)) (A₁ (u + τ + ζ) *ᵥ ρ (u + ζ))) =
        fun ζ ↦ g (u + ζ) := by
      ext ζ
      simp only [g, add_right_comm u τ ζ]
    rw [hre, intervalIntegral.integral_comp_add_left (a := -τ) (b := 0) (d := u),
      ← sub_eq_add_neg, add_zero]
    have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hg_cont.intervalIntegrable 0 (u - τ)) (hg_cont.intervalIntegrable (u - τ) u)
    change F (u - τ) + ∫ s in (u - τ)..u, g s = F u at hadj
    linarith
  have hF_sub : HasDerivAt (fun u ↦ F u - F (u - τ)) (g t - g (t - τ)) t := by
    have hsub : HasDerivAt (fun u : ℝ ↦ u - τ) 1 t := by
      simpa using (hasDerivAt_id t).sub_const τ
    have hcomp : HasDerivAt (fun u ↦ F (u - τ)) (g (t - τ)) t :=
      (HasDerivAt.comp (h₂ := F) t (hF (t - τ)) hsub).congr_deriv (mul_one _)
    exact (hF t).sub hcomp
  have hint_deriv : HasDerivAt
      (fun u ↦ ∫ ζ in (-τ)..0, dotProduct (q (u + τ + ζ)) (A₁ (u + τ + ζ) *ᵥ ρ (u + ζ)))
      (g t - g (t - τ)) t := by
    rw [hint_eq]
    exact hF_sub
  have hdot := hasDerivAt_dotProduct (hq t) (hρ t)
  rw [delayBilinearPairing_def]
  convert hdot.fun_add (hint_deriv.const_mul (Real.exp (-μ * τ))) using 1
  symm
  rw [dotProduct_delayAdjRHS_add_delayVarRHS]
  simp only [g, sub_add_cancel]
  ring

/-- Hale--Novi\v{c}enko--Pyragas bilinear conservation law: along continuous global solutions
$\rho$ and $q$ of the $\mu$-shifted variational and adjoint delay equations, the structural
bilinear pairing $\langle q, \rho \rangle_{\tau, \mu}(t)$ is constant for all $t \in \mathbb{R}$. -/
theorem delayBilinearPairing_eq_const {m : ℕ}
    (A₀ A₁ : ℝ → Matrix (Fin m) (Fin m) ℝ) (τ μ : ℝ) (q ρ : ℝ → Fin m → ℝ)
    (hA₁ : Continuous A₁) (hq_cont : Continuous q) (hρ_cont : Continuous ρ)
    (hρ : ∀ s, HasDerivAt ρ (delayVarRHS A₀ A₁ τ μ ρ s) s)
    (hq : ∀ s, HasDerivAt q (delayAdjRHS A₀ A₁ τ μ q s) s) (t : ℝ) :
    delayBilinearPairing A₁ τ μ q ρ t = delayBilinearPairing A₁ τ μ q ρ 0 := by
  have h := hasDerivAt_delayBilinearPairing_zero A₀ A₁ τ μ q ρ hA₁ hq_cont hρ_cont hρ hq
  exact is_const_of_deriv_eq_zero (fun s ↦ (h s).differentiableAt) (fun s ↦ (h s).deriv) t 0

end BilinearConservation

/-! ### Harmonic Delay Oscillator Witnesses and Weight Sharpness -/

section Witnesses

private lemma integral_sin_mul_cos_shift (t : ℝ) :
    ∫ ζ in -(Real.pi / 2)..0, Real.sin (t + ζ) * Real.cos (t + ζ) =
      (1 / 2 : ℝ) * (Real.sin t ^ 2 - Real.cos t ^ 2) := by
  let F : ℝ → ℝ := fun ζ ↦ (1 / 2 : ℝ) * Real.sin (t + ζ) ^ 2
  have hF : ∀ ζ : ℝ, HasDerivAt F (Real.sin (t + ζ) * Real.cos (t + ζ)) ζ := by
    intro ζ
    have h1 : HasDerivAt (fun x ↦ t + x) 1 ζ := (hasDerivAt_id ζ).const_add t
    have h2 : HasDerivAt (fun x ↦ Real.sin (t + x)) (Real.cos (t + ζ) * 1) ζ := h1.sin
    have h3 : HasDerivAt (fun x ↦ Real.sin (t + x) ^ 2)
        ((2 : ℕ) * Real.sin (t + ζ) ^ (2 - 1) * (Real.cos (t + ζ) * 1)) ζ := h2.pow 2
    convert h3.const_mul (1 / 2 : ℝ) using 1
    ring
  have hcont : Continuous (fun ζ ↦ Real.sin (t + ζ) * Real.cos (t + ζ)) :=
    (Real.continuous_sin.comp (continuous_id.const_add t)).mul
      (Real.continuous_cos.comp (continuous_id.const_add t))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ζ _ ↦ hF ζ)
    (hcont.intervalIntegrable _ _)]
  have hsin : Real.sin (t + -(Real.pi / 2)) = -Real.cos t := by
    rw [← sub_eq_add_neg, Real.sin_sub_pi_div_two]
  simp only [F, add_zero, hsin]
  ring

private lemma hasDerivAt_fin1_const {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s (_ : Fin 1) ↦ f s) (fun _ ↦ f') t := by
  have h : HasFDerivAt (fun s (_ : Fin 1) ↦ f s)
      (ContinuousLinearMap.pi fun _ : Fin 1 ↦
        ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) f') t :=
    hasFDerivAt_pi.mpr fun _ ↦ hf.hasFDerivAt
  convert h.hasDerivAt using 1
  ext _
  simp

/-- Scalar phase-response witness on $m = 1$ with delay $\tau = \pi/2$, $A_0(t) \equiv 0$,
$A_1(t) \equiv -1$, and $\mu = 0$: $\rho(t) = -\sin t$ solves the variational equation,
$z(t) = -2\sin t$ solves the adjoint equation, and $\langle z, \rho \rangle_{\pi/2, 0}(t) = 1$
for all $t \in \mathbb{R}$. -/
private theorem harmonicDelay_phasePairing_witness :
    let A₀ : ℝ → Matrix (Fin 1) (Fin 1) ℝ := 0
    let A₁ : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ -1
    let ρ : ℝ → Fin 1 → ℝ := fun t _ ↦ -Real.sin t
    let z : ℝ → Fin 1 → ℝ := fun t _ ↦ -2 * Real.sin t
    ∀ t : ℝ,
      HasDerivAt ρ (delayVarRHS A₀ A₁ (Real.pi / 2) 0 ρ t) t ∧
      HasDerivAt z (delayAdjRHS A₀ A₁ (Real.pi / 2) 0 z t) t ∧
      delayBilinearPairing A₁ (Real.pi / 2) 0 z ρ t = 1 := by
  intro A₀ A₁ ρ z t
  refine ⟨?_, ?_, ?_⟩
  · convert hasDerivAt_fin1_const ((Real.hasDerivAt_sin t).const_mul (-1)) using 1
    · ext s _; simp [ρ]
    · ext _
      simp [A₀, A₁, ρ, Matrix.neg_mulVec, Matrix.one_mulVec, Real.sin_sub_pi_div_two]
  · convert hasDerivAt_fin1_const ((Real.hasDerivAt_sin t).const_mul (-2)) using 1
    ext _
    simp [A₀, A₁, z, Matrix.neg_mulVec, Matrix.one_mulVec, Real.sin_add_pi_div_two]
  · simp only [delayBilinearPairing_apply, neg_zero, zero_mul, Real.exp_zero, one_mul]
    have hdot : dotProduct (z t) (ρ t) = 2 * Real.sin t ^ 2 := by
      simp [dotProduct, z, ρ]
      ring
    have hint : (∫ ζ in -(Real.pi / 2)..0,
        dotProduct (z (t + Real.pi / 2 + ζ)) (A₁ (t + Real.pi / 2 + ζ) *ᵥ ρ (t + ζ))) =
        Real.cos t ^ 2 - Real.sin t ^ 2 := by
      have hre : (fun ζ ↦ dotProduct (z (t + Real.pi / 2 + ζ))
          (A₁ (t + Real.pi / 2 + ζ) *ᵥ ρ (t + ζ))) =
          fun ζ ↦ -2 * (Real.sin (t + ζ) * Real.cos (t + ζ)) := by
        ext ζ
        have harg : t + Real.pi / 2 + ζ = (t + ζ) + Real.pi / 2 := by ring
        simp only [dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
          Matrix.mulVec, A₁, Matrix.neg_apply, Matrix.one_apply_eq, neg_mul, one_mul, z, ρ, harg,
          Real.sin_add_pi_div_two]
        ring
      rw [hre, intervalIntegral.integral_const_mul, integral_sin_mul_cos_shift]
      ring
    rw [hdot, hint]
    linarith [Real.sin_sq_add_cos_sq t]

/-- Scalar amplitude-response witness on $m = 1$ with delay $\tau = \pi/2$, $\mu = -1$,
$A_0(t) \equiv -1$, and $A_1(t) \equiv -e^{-\pi/2}$: $\rho(t) = \cos t$ solves the $\mu$-shifted
variational equation, $q(t) = \cos t$ solves the $\mu$-shifted adjoint equation, their
$e^{-\mu\tau}$-weighted pairing equals $1 / 2$ for all $t \in \mathbb{R}$, and omitting the
$e^{-\mu\tau}$ weight ($\mu = 0$ in the pairing weight with $q, \rho$ fixed) gives distinct values
at $t = 0$ and $t = \pi/2$. -/
private theorem harmonicDelay_amplitudePairing_witness :
    let A₀ : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ -1
    let A₁ : ℝ → Matrix (Fin 1) (Fin 1) ℝ :=
      fun _ ↦ (-Real.exp (-Real.pi / 2)) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let ρ : ℝ → Fin 1 → ℝ := fun t _ ↦ Real.cos t
    let q : ℝ → Fin 1 → ℝ := fun t _ ↦ Real.cos t
    (∀ t : ℝ,
      HasDerivAt ρ (delayVarRHS A₀ A₁ (Real.pi / 2) (-1) ρ t) t ∧
      HasDerivAt q (delayAdjRHS A₀ A₁ (Real.pi / 2) (-1) q t) t ∧
      delayBilinearPairing A₁ (Real.pi / 2) (-1) q ρ t = 1 / 2) ∧
    delayBilinearPairing A₁ (Real.pi / 2) 0 q ρ 0 ≠
      delayBilinearPairing A₁ (Real.pi / 2) 0 q ρ (Real.pi / 2) := by
  intro A₀ A₁ ρ q
  have hexp_cancel : Real.exp (-(-1 : ℝ) * (Real.pi / 2)) * Real.exp (-Real.pi / 2) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  have hint_eval : ∀ t : ℝ,
      (∫ ζ in -(Real.pi / 2)..0,
        dotProduct (q (t + Real.pi / 2 + ζ)) (A₁ (t + Real.pi / 2 + ζ) *ᵥ ρ (t + ζ))) =
        (1 / 2 : ℝ) * Real.exp (-Real.pi / 2) * (Real.sin t ^ 2 - Real.cos t ^ 2) := by
    intro t
    have hre : (fun ζ ↦ dotProduct (q (t + Real.pi / 2 + ζ))
        (A₁ (t + Real.pi / 2 + ζ) *ᵥ ρ (t + ζ))) =
        fun ζ ↦ Real.exp (-Real.pi / 2) * (Real.sin (t + ζ) * Real.cos (t + ζ)) := by
      ext ζ
      have harg : t + Real.pi / 2 + ζ = (t + ζ) + Real.pi / 2 := by ring
      simp only [dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        A₁, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, q, ρ, harg,
        Real.cos_add_pi_div_two]
      ring
    rw [hre, intervalIntegral.integral_const_mul, integral_sin_mul_cos_shift]
    ring
  refine ⟨fun t ↦ ⟨?_, ?_, ?_⟩, ?_⟩
  · convert hasDerivAt_fin1_const ((Real.hasDerivAt_cos t).const_mul 1) using 1
    · ext s _; simp [ρ]
    · ext _
      simp only [A₀, A₁, ρ, delayVarRHS_apply, Matrix.sub_mulVec, Matrix.neg_mulVec,
        Matrix.one_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.sub_apply, Pi.neg_apply,
        Pi.smul_apply, smul_eq_mul, Real.cos_sub_pi_div_two]
      linear_combination -Real.sin t * hexp_cancel
  · convert hasDerivAt_fin1_const ((Real.hasDerivAt_cos t).const_mul 1) using 1
    · ext s _; simp [q]
    · ext _
      simp only [A₀, A₁, q, delayAdjRHS_apply, Matrix.transpose_neg, Matrix.transpose_one,
        Matrix.transpose_smul, Matrix.sub_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec,
        Matrix.smul_mulVec, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
        Real.cos_add_pi_div_two]
      linear_combination -Real.sin t * hexp_cancel
  · rw [delayBilinearPairing_apply, hint_eval t]
    have hdot : dotProduct (q t) (ρ t) = Real.cos t ^ 2 := by
      simp [dotProduct, q, ρ]
      ring
    have hterm : Real.exp (-(-1 : ℝ) * (Real.pi / 2)) *
        ((1 / 2 : ℝ) * Real.exp (-Real.pi / 2) * (Real.sin t ^ 2 - Real.cos t ^ 2)) =
        (1 / 2 : ℝ) * (Real.sin t ^ 2 - Real.cos t ^ 2) := by
      linear_combination (1 / 2 : ℝ) * (Real.sin t ^ 2 - Real.cos t ^ 2) * hexp_cancel
    rw [hdot, hterm]
    linarith [Real.sin_sq_add_cos_sq t]
  · rw [delayBilinearPairing_apply, hint_eval 0, delayBilinearPairing_apply,
      hint_eval (Real.pi / 2)]
    have h0 : dotProduct (q 0) (ρ 0) = 1 := by simp [dotProduct, q, ρ]
    have hpi : dotProduct (q (Real.pi / 2)) (ρ (Real.pi / 2)) = 0 := by
      simp [dotProduct, q, ρ]
    rw [h0, hpi]
    simp only [neg_zero, zero_mul, Real.exp_zero, one_mul, Real.sin_zero, ne_eq, Real.cos_zero,
      Real.sin_pi_div_two, Real.cos_pi_div_two]
    intro heq
    have hexp_eq : Real.exp (-Real.pi / 2) = 1 := by linarith
    have hexp_lt : Real.exp (-Real.pi / 2) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])
    exact hexp_lt.ne hexp_eq

/-- Scalar amplitude-response witness on the harmonic delay oscillator $A_0(t) \equiv 0$,
$A_1(t) \equiv -1$, $\tau = \pi/2$, $\mu = -1$, with $\rho(t) = e^t \cos t$ and
$q(t) = e^{-t} \cos t$: both $\mu$-shifted delay equations hold for all $t \in \mathbb{R}$,
$\langle q, \rho \rangle_{\pi/2, -1}(t) = 1 / 2$ for all $t \in \mathbb{R}$, and omitting the
$e^{-\mu\tau}$ weight ($\mu = 0$ in the pairing weight with $q, \rho$ fixed) gives distinct values
at $t = 0$ and $t = \pi/2$. -/
private theorem harmonicDelay_amplitudePairing_harmonic_witness :
    let A₀ : ℝ → Matrix (Fin 1) (Fin 1) ℝ := 0
    let A₁ : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ -1
    let ρ : ℝ → Fin 1 → ℝ := fun t _ ↦ Real.exp t * Real.cos t
    let q : ℝ → Fin 1 → ℝ := fun t _ ↦ Real.exp (-t) * Real.cos t
    (∀ t : ℝ,
      HasDerivAt ρ (delayVarRHS A₀ A₁ (Real.pi / 2) (-1) ρ t) t ∧
      HasDerivAt q (delayAdjRHS A₀ A₁ (Real.pi / 2) (-1) q t) t ∧
      delayBilinearPairing A₁ (Real.pi / 2) (-1) q ρ t = 1 / 2) ∧
    delayBilinearPairing A₁ (Real.pi / 2) 0 q ρ 0 ≠
      delayBilinearPairing A₁ (Real.pi / 2) 0 q ρ (Real.pi / 2) := by
  intro A₀ A₁ ρ q
  have hexp_deriv : ∀ c t : ℝ, HasDerivAt (fun s ↦ Real.exp (c * s) * Real.cos s)
      (Real.exp (c * t) * (c * Real.cos t - Real.sin t)) t := by
    intro c t
    have hexp : HasDerivAt (fun s ↦ Real.exp (c * s)) (Real.exp (c * t) * c) t := by
      simpa using ((hasDerivAt_id t).const_mul c).exp
    convert hexp.mul (Real.hasDerivAt_cos t) using 1
    ring
  have hint_eval : ∀ t : ℝ,
      (∫ ζ in -(Real.pi / 2)..0,
        dotProduct (q (t + Real.pi / 2 + ζ)) (A₁ (t + Real.pi / 2 + ζ) *ᵥ ρ (t + ζ))) =
        (1 / 2 : ℝ) * Real.exp (-Real.pi / 2) * (Real.sin t ^ 2 - Real.cos t ^ 2) := by
    intro t
    have hre : (fun ζ ↦ dotProduct (q (t + Real.pi / 2 + ζ))
        (A₁ (t + Real.pi / 2 + ζ) *ᵥ ρ (t + ζ))) =
        fun ζ ↦ Real.exp (-Real.pi / 2) * (Real.sin (t + ζ) * Real.cos (t + ζ)) := by
      ext ζ
      have harg : t + Real.pi / 2 + ζ = (t + ζ) + Real.pi / 2 := by ring
      simp only [dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        A₁, Matrix.mulVec, Matrix.neg_apply, Matrix.one_apply_eq, neg_mul, one_mul, q, ρ]
      rw [harg, Real.cos_add_pi_div_two]
      have hexp : Real.exp (-((t + ζ) + Real.pi / 2)) * Real.exp (t + ζ) =
          Real.exp (-Real.pi / 2) := by
        rw [← Real.exp_add]
        ring_nf
      calc
        Real.exp (-((t + ζ) + Real.pi / 2)) * -Real.sin (t + ζ) *
            -(Real.exp (t + ζ) * Real.cos (t + ζ))
          = Real.exp (-((t + ζ) + Real.pi / 2)) * Real.exp (t + ζ) *
              (Real.sin (t + ζ) * Real.cos (t + ζ)) := by
            ring
        _ = Real.exp (-Real.pi / 2) * (Real.sin (t + ζ) * Real.cos (t + ζ)) := by
            rw [hexp]
    rw [hre, intervalIntegral.integral_const_mul, integral_sin_mul_cos_shift]
    ring
  refine ⟨fun t ↦ ⟨?_, ?_, ?_⟩, ?_⟩
  · convert hasDerivAt_fin1_const (hexp_deriv 1 t) using 1
    · ext s _; simp [ρ]
    · ext _
      simp only [A₀, A₁, ρ, delayVarRHS_apply, Pi.zero_apply, zero_sub, Matrix.neg_mulVec,
        Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.smul_apply, Pi.neg_apply,
        smul_eq_mul, one_mul, Real.cos_sub_pi_div_two]
      have hexp : Real.exp (-(-1 : ℝ) * (Real.pi / 2)) * Real.exp (t - Real.pi / 2) =
          Real.exp t := by
        rw [← Real.exp_add]
        ring_nf
      calc
        -(-1 * (Real.exp t * Real.cos t)) +
            Real.exp (-(-1 : ℝ) * (Real.pi / 2)) * -(Real.exp (t - Real.pi / 2) * Real.sin t)
          = Real.exp t * Real.cos t -
              (Real.exp (-(-1 : ℝ) * (Real.pi / 2)) * Real.exp (t - Real.pi / 2)) * Real.sin t := by
            ring
        _ = Real.exp t * (Real.cos t - Real.sin t) := by
            rw [hexp]
            ring
  · convert hasDerivAt_fin1_const (hexp_deriv (-1) t) using 1
    · ext s _; simp [q]
    · ext _
      simp only [A₀, A₁, q, delayAdjRHS_apply, Pi.zero_apply, Matrix.transpose_zero, zero_sub,
        neg_neg, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.transpose_neg,
        Matrix.transpose_one, Matrix.neg_mulVec, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply,
        smul_eq_mul, neg_one_mul, Real.cos_add_pi_div_two]
      have hexp : Real.exp (1 * (Real.pi / 2)) * Real.exp (-(t + Real.pi / 2)) = Real.exp (-t) := by
        rw [← Real.exp_add]
        ring_nf
      calc
        -(Real.exp (-t) * Real.cos t) -
            Real.exp (1 * (Real.pi / 2)) * -(Real.exp (-(t + Real.pi / 2)) * -Real.sin t)
          = -Real.exp (-t) * Real.cos t -
              (Real.exp (1 * (Real.pi / 2)) * Real.exp (-(t + Real.pi / 2))) * Real.sin t := by
            ring
        _ = Real.exp (-t) * (-Real.cos t - Real.sin t) := by
            rw [hexp]
            ring
  · rw [delayBilinearPairing_apply, hint_eval t]
    have hdot : dotProduct (q t) (ρ t) = Real.cos t ^ 2 := by
      have hexp : Real.exp (-t) * Real.exp t = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      simp only [dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, q, ρ]
      calc
        Real.exp (-t) * Real.cos t * (Real.exp t * Real.cos t)
          = (Real.exp (-t) * Real.exp t) * Real.cos t ^ 2 := by ring
        _ = Real.cos t ^ 2 := by rw [hexp, one_mul]
    have hexp : Real.exp (-(-1 : ℝ) * (Real.pi / 2)) * Real.exp (-Real.pi / 2) = 1 := by
      rw [← Real.exp_add]
      ring_nf
      exact Real.exp_zero
    have hterm : Real.exp (-(-1 : ℝ) * (Real.pi / 2)) *
        ((1 / 2 : ℝ) * Real.exp (-Real.pi / 2) * (Real.sin t ^ 2 - Real.cos t ^ 2)) =
        (1 / 2 : ℝ) * (Real.sin t ^ 2 - Real.cos t ^ 2) := by
      linear_combination (1 / 2 : ℝ) * (Real.sin t ^ 2 - Real.cos t ^ 2) * hexp
    rw [hdot, hterm]
    linarith [Real.sin_sq_add_cos_sq t]
  · rw [delayBilinearPairing_apply, hint_eval 0, delayBilinearPairing_apply,
      hint_eval (Real.pi / 2)]
    have h0 : dotProduct (q 0) (ρ 0) = 1 := by simp [dotProduct, q, ρ]
    have hpi : dotProduct (q (Real.pi / 2)) (ρ (Real.pi / 2)) = 0 := by
      simp [dotProduct, q, ρ]
    rw [h0, hpi]
    simp only [neg_zero, zero_mul, Real.exp_zero, one_mul, Real.sin_zero, ne_eq, Real.cos_zero,
      Real.sin_pi_div_two, Real.cos_pi_div_two]
    intro heq
    have hexp_eq : Real.exp (-Real.pi / 2) = 1 := by linarith
    have hexp_lt : Real.exp (-Real.pi / 2) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])
    exact hexp_lt.ne hexp_eq

/-- Non-resonant constant-matrix counterexample: for $m = 1$, $\tau = \pi/2$, $\mu = -1$,
$A_0(t) \equiv (-1 - e^{\pi/2})I_1$, $A_1(t) \equiv -I_1$, and $\rho(t) = q(t) = \cos t$, neither
the variational equation nor the adjoint equation holds at $t = 0$, and the weighted pairing
takes distinct values at $t = 0$ and $t = \pi/2$ (differing from $1 - \frac{\pi}{2}e^{\pi/2}$ at
$t = 0$). -/
private theorem harmonicDelay_amplitudePairing_nonresonant_counterexample :
    let A₀ : ℝ → Matrix (Fin 1) (Fin 1) ℝ :=
      fun _ ↦ (-1 - Real.exp (Real.pi / 2)) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let A₁ : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ -1
    let ρ : ℝ → Fin 1 → ℝ := fun t _ ↦ Real.cos t
    let q : ℝ → Fin 1 → ℝ := fun t _ ↦ Real.cos t
    ¬ HasDerivAt ρ (delayVarRHS A₀ A₁ (Real.pi / 2) (-1) ρ 0) 0 ∧
    ¬ HasDerivAt q (delayAdjRHS A₀ A₁ (Real.pi / 2) (-1) q 0) 0 ∧
    delayBilinearPairing A₁ (Real.pi / 2) (-1) q ρ 0 ≠
      delayBilinearPairing A₁ (Real.pi / 2) (-1) q ρ (Real.pi / 2) ∧
    delayBilinearPairing A₁ (Real.pi / 2) (-1) q ρ 0 ≠
      1 - (Real.pi / 2) * Real.exp (Real.pi / 2) := by
  intro A₀ A₁ ρ q
  have hρ_zero : HasDerivAt ρ 0 0 := by
    convert hasDerivAt_fin1_const ((Real.hasDerivAt_cos 0).const_mul 1) using 1
    · ext s _; simp [ρ]
    · ext _; simp
  have hint_eval : ∀ t : ℝ,
      (∫ ζ in -(Real.pi / 2)..0,
        dotProduct (q (t + Real.pi / 2 + ζ)) (A₁ (t + Real.pi / 2 + ζ) *ᵥ ρ (t + ζ))) =
        (1 / 2 : ℝ) * (Real.sin t ^ 2 - Real.cos t ^ 2) := by
    intro t
    have hre : (fun ζ ↦ dotProduct (q (t + Real.pi / 2 + ζ))
        (A₁ (t + Real.pi / 2 + ζ) *ᵥ ρ (t + ζ))) =
        fun ζ ↦ Real.sin (t + ζ) * Real.cos (t + ζ) := by
      ext ζ
      have harg : t + Real.pi / 2 + ζ = (t + ζ) + Real.pi / 2 := by ring
      simp only [dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        A₁, Matrix.mulVec, Matrix.neg_apply, Matrix.one_apply_eq, neg_mul, one_mul, q, ρ, harg,
        Real.cos_add_pi_div_two]
      ring
    rw [hre, integral_sin_mul_cos_shift]
  have hp0 : delayBilinearPairing A₁ (Real.pi / 2) (-1) q ρ 0 =
      1 - (1 / 2 : ℝ) * Real.exp (Real.pi / 2) := by
    rw [delayBilinearPairing_apply, hint_eval 0]
    have hdot : dotProduct (q 0) (ρ 0) = 1 := by simp [dotProduct, q, ρ]
    rw [hdot]
    simp only [Real.sin_zero, Real.cos_zero]
    ring_nf
  have hppi : delayBilinearPairing A₁ (Real.pi / 2) (-1) q ρ (Real.pi / 2) =
      (1 / 2 : ℝ) * Real.exp (Real.pi / 2) := by
    rw [delayBilinearPairing_apply, hint_eval (Real.pi / 2)]
    have hdot : dotProduct (q (Real.pi / 2)) (ρ (Real.pi / 2)) = 0 := by
      simp [dotProduct, q, ρ]
    rw [hdot]
    simp only [Real.sin_pi_div_two, Real.cos_pi_div_two]
    ring_nf
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have heq := congrFun (h.unique hρ_zero) 0
    simp only [A₀, A₁, ρ, delayVarRHS_apply, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, Matrix.neg_mulVec, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      Pi.neg_apply, Pi.zero_apply, smul_eq_mul, Real.cos_zero, mul_one, zero_sub, Real.cos_neg,
      Real.cos_pi_div_two, neg_zero, mul_zero, add_zero] at heq
    have hexp_eq : Real.exp (Real.pi / 2) = 0 := by linarith
    exact (Real.exp_pos (Real.pi / 2)).ne' hexp_eq
  · intro h
    have heq := congrFun (h.unique hρ_zero) 0
    simp only [A₀, A₁, q, delayAdjRHS_apply, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.transpose_neg, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.neg_mulVec, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, Pi.zero_apply, smul_eq_mul,
      Real.cos_zero, mul_one, zero_add, Real.cos_pi_div_two, neg_zero, mul_zero, sub_zero] at heq
    have hexp_eq : Real.exp (Real.pi / 2) = 0 := by linarith
    exact (Real.exp_pos (Real.pi / 2)).ne' hexp_eq
  · rw [hp0, hppi]
    intro heq
    have hexp_eq : Real.exp (Real.pi / 2) = 1 := by linarith
    have hexp_gt : 1 < Real.exp (Real.pi / 2) :=
      Real.one_lt_exp_iff.mpr (by linarith [Real.pi_pos])
    exact hexp_gt.ne' hexp_eq
  · rw [hp0]
    intro heq
    have hmul : (1 / 2 : ℝ) * Real.exp (Real.pi / 2) = (Real.pi / 2) * Real.exp (Real.pi / 2) := by
      linarith
    have hpi_eq : (1 / 2 : ℝ) = Real.pi / 2 :=
      mul_right_cancel₀ (Real.exp_pos (Real.pi / 2)).ne' hmul
    have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
    linarith

end Witnesses

end PaperLib.Dynamics
