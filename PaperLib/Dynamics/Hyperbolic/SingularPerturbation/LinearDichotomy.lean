/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Dynamics.SingularPerturbation.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Augmented Fast--Slow Systems, Spectral Gaps, and Linear Exponential Dichotomies

Foundational linear-dichotomy and fast--slow ODE definitions for geometric singular perturbation
theory (Fenichel 1979, Sections 5--6; Jones 1995; Coppel 1978):

1. **Augmented autonomous fast--slow vector field (`augmentedFastSlowField`)**: embeds the
   singular perturbation parameter $\varepsilon$ as a stationary state variable
   $(x, y, \varepsilon)' = (f(x, y, \varepsilon), \varepsilon g(x, y, \varepsilon), 0)$, with
   exact trajectory equivalence with `Dynamics.slowFastRescale`.
2. **Spectral gaps (`HasSpectralGap`, `HasUniformSpectralGap`)**: quantitative separation
   $|\mathrm{Re}(z)| \ge \gamma > 0$ of the complexified spectrum $\sigma_{\mathbb{C}}(A)$ from
   the imaginary axis.
3. **Linear exponential dichotomies (`HasLinearExpDichotomy`)**: time-reversal duality (`.neg`),
   conjugation invariance (`.conj`), uniqueness of the commuting dichotomy projection (`.proj_eq`),
   forward and backward bounded-orbit characterizations of $\mathrm{range}(P)$ and $\ker(P)$, and
   the finite-dimensional spectral gap implication (`.hasSpectralGap`).

All declarations in this module are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations (in `PaperLib.Dynamics.Hyperbolic.SingularPerturbation`)

* `augmentedFastSlowField`, `hasDerivAt_augmentedFastSlowField_iff`,
  `hasDerivAt_augmentedFastSlowField_const_eps`.
* `HasSpectralGap`, `HasUniformSpectralGap`.
* `HasLinearExpDichotomy`, `HasLinearExpDichotomy.neg`, `HasLinearExpDichotomy.conj`,
  `HasLinearExpDichotomy.proj_eq`, `HasLinearExpDichotomy.mem_range_iff_bounded_forward`,
  `HasLinearExpDichotomy.mem_ker_iff_bounded_backward`, `HasLinearExpDichotomy.hasSpectralGap`.

## References

* N. Fenichel, *Geometric singular perturbation theory for ordinary differential equations*,
  J. Differential Equations **31** (1979), 53--98, Sections 5--6.
* C. K. R. T. Jones, *Geometric singular perturbation theory*, in *Dynamical Systems*
  (Montecatini Terme, 1994), Lecture Notes in Math. **1609**, Springer, Berlin, 1995, pp. 44--118.
* W. A. Coppel, *Dichotomies in Stability Theory*, Lecture Notes in Math. **629**,
  Springer-Verlag, Berlin, 1978.
-/

public section

namespace PaperLib.Dynamics.Hyperbolic.SingularPerturbation

open Filter Metric Set Topology
open scoped TensorProduct

/-! ### Section 1: Augmented autonomous fast--slow vector field -/

section AugmentedFastSlow

variable {Ef Es : Type*}

/-- The augmented autonomous fast--slow vector field
$(x, y, \varepsilon) \mapsto (f(x, y, \varepsilon), \varepsilon g(x, y, \varepsilon), 0)$
on $E_f \times E_s \times \mathbb{R}$, embedding the singular perturbation parameter $\varepsilon$
as a stationary state variable. -/
@[expose] def augmentedFastSlowField [SMul ℝ Es] (f : Ef → Es → ℝ → Ef)
    (g : Ef → Es → ℝ → Es) : Ef × Es × ℝ → Ef × Es × ℝ :=
  fun q ↦ (f q.1 q.2.1 q.2.2, q.2.2 • g q.1 q.2.1 q.2.2, 0)

/-- Definitional equality for `augmentedFastSlowField`. -/
lemma augmentedFastSlowField_def [SMul ℝ Es] (f : Ef → Es → ℝ → Ef) (g : Ef → Es → ℝ → Es) :
    augmentedFastSlowField f g =
      fun q ↦ (f q.1 q.2.1 q.2.2, q.2.2 • g q.1 q.2.1 q.2.2, 0) :=
  rfl

/-- Pointwise evaluation of `augmentedFastSlowField`. -/
@[simp, grind =]
lemma augmentedFastSlowField_apply [SMul ℝ Es] (f : Ef → Es → ℝ → Ef) (g : Ef → Es → ℝ → Es)
    (x : Ef) (y : Es) (ε : ℝ) :
    augmentedFastSlowField f g (x, y, ε) = (f x y ε, ε • g x y ε, 0) :=
  rfl

/-- For fixed parameter $\varepsilon$, a curve $(x(\tau), y(\tau), \varepsilon)$ solves the
augmented autonomous system `augmentedFastSlowField f g` at $\tau$ if and only if
$(x(\tau), y(\tau))$ solves `Dynamics.slowFastRescale f g ε` at $\tau$. -/
theorem hasDerivAt_augmentedFastSlowField_iff
    [NormedAddCommGroup Ef] [NormedSpace ℝ Ef]
    [NormedAddCommGroup Es] [NormedSpace ℝ Es]
    {f : Ef → Es → ℝ → Ef} {g : Ef → Es → ℝ → Es}
    {x : ℝ → Ef} {y : ℝ → Es} {ε τ : ℝ} :
    HasDerivAt (fun s ↦ (x s, y s, ε))
        (augmentedFastSlowField f g (x τ, y τ, ε)) τ ↔
      HasDerivAt (fun s ↦ (x s, y s))
        (Dynamics.slowFastRescale f g ε (x τ, y τ)) τ := by
  constructor
  · intro h
    have hx := (ContinuousLinearMap.fst ℝ Ef (Es × ℝ)).hasFDerivAt.comp_hasDerivAt τ h
    have hyz := (ContinuousLinearMap.snd ℝ Ef (Es × ℝ)).hasFDerivAt.comp_hasDerivAt τ h
    have hy := (ContinuousLinearMap.fst ℝ Es ℝ).hasFDerivAt.comp_hasDerivAt τ hyz
    simpa [Function.comp_def, Dynamics.slowFastRescale_apply] using hx.prodMk hy
  · intro h
    have hx := (ContinuousLinearMap.fst ℝ Ef Es).hasFDerivAt.comp_hasDerivAt τ h
    have hy := (ContinuousLinearMap.snd ℝ Ef Es).hasFDerivAt.comp_hasDerivAt τ h
    simpa [Function.comp_def, augmentedFastSlowField_apply] using
      hx.prodMk (hy.prodMk (hasDerivAt_const τ ε))

/-- Every global solution $(x(\tau), y(\tau), e(\tau))$ of `augmentedFastSlowField f g` has
constant parameter component $e(\tau) = e(0)$, and $(x, y)$ solves `Dynamics.slowFastRescale`
at $\varepsilon = e(0)$. -/
theorem hasDerivAt_augmentedFastSlowField_const_eps
    [NormedAddCommGroup Ef] [NormedSpace ℝ Ef]
    [NormedAddCommGroup Es] [NormedSpace ℝ Es]
    {f : Ef → Es → ℝ → Ef} {g : Ef → Es → ℝ → Es}
    {x : ℝ → Ef} {y : ℝ → Es} {e : ℝ → ℝ}
    (hsol : ∀ τ : ℝ, HasDerivAt (fun s ↦ (x s, y s, e s))
      (augmentedFastSlowField f g (x τ, y τ, e τ)) τ) :
    (∀ τ : ℝ, e τ = e 0) ∧
      ∀ τ : ℝ, HasDerivAt (fun s ↦ (x s, y s))
        (Dynamics.slowFastRescale f g (e 0) (x τ, y τ)) τ := by
  have he_deriv : ∀ τ : ℝ, HasDerivAt e 0 τ := fun τ ↦ by
    have h1 := (ContinuousLinearMap.snd ℝ Ef (Es × ℝ)).hasFDerivAt.comp_hasDerivAt τ (hsol τ)
    simpa [Function.comp_def, augmentedFastSlowField_apply] using
      (ContinuousLinearMap.snd ℝ Es ℝ).hasFDerivAt.comp_hasDerivAt τ h1
  have he_const : ∀ τ : ℝ, e τ = e 0 :=
    fun τ ↦ is_const_of_deriv_eq_zero (fun s ↦ (he_deriv s).differentiableAt)
      (fun s ↦ (he_deriv s).deriv) τ 0
  refine ⟨he_const, fun τ ↦ ?_⟩
  have h1 := hsol τ
  have h2 : (fun s ↦ (x s, y s, e s)) = (fun s ↦ (x s, y s, e 0)) := by
    ext s <;> simp [he_const s]
  rw [h2, he_const τ] at h1
  exact hasDerivAt_augmentedFastSlowField_iff.mp h1

end AugmentedFastSlow

/-! ### Section 2: Spectral gaps and linear exponential dichotomies -/

section SpectralGapAndDichotomy

variable {Ef Es : Type*}

/-- Predicate that a real bounded linear endomorphism $A \in \mathcal{L}(E_f)$ on a real Banach
space $E_f$ has spectral gap $\gamma > 0$ off the imaginary axis: every
$z \in \sigma_{\mathbb{C}}(A)$ satisfies $|\mathrm{Re}(z)| \ge \gamma$. -/
@[expose] def HasSpectralGap [NormedAddCommGroup Ef] [NormedSpace ℝ Ef]
    (A : Ef →L[ℝ] Ef) (γ : ℝ) : Prop :=
  0 < γ ∧ (∀ z ∈ Dynamics.complexifiedSpectrum A.toLinearMap, γ ≤ |z.re|) ∧ CompleteSpace Ef

/-- Definitional equality for `HasSpectralGap`. -/
lemma hasSpectralGap_def [NormedAddCommGroup Ef] [NormedSpace ℝ Ef]
    (A : Ef →L[ℝ] Ef) (γ : ℝ) :
    HasSpectralGap A γ =
      (0 < γ ∧ (∀ z ∈ Dynamics.complexifiedSpectrum A.toLinearMap, γ ≤ |z.re|) ∧
        CompleteSpace Ef) :=
  rfl

/-- Characterization of `HasSpectralGap`. -/
lemma hasSpectralGap_iff [NormedAddCommGroup Ef] [NormedSpace ℝ Ef]
    {A : Ef →L[ℝ] Ef} {γ : ℝ} :
    HasSpectralGap A γ ↔
      0 < γ ∧ (∀ z ∈ Dynamics.complexifiedSpectrum A.toLinearMap, γ ≤ |z.re|) ∧
        CompleteSpace Ef :=
  Iff.rfl

section SpectralGapAPI

variable [NormedAddCommGroup Ef] [NormedSpace ℝ Ef]

lemma HasSpectralGap.pos {A : Ef →L[ℝ] Ef} {γ : ℝ} (h : HasSpectralGap A γ) : 0 < γ := h.1

lemma HasSpectralGap.le_abs_re {A : Ef →L[ℝ] Ef} {γ : ℝ} (h : HasSpectralGap A γ)
    {z : ℂ} (hz : z ∈ Dynamics.complexifiedSpectrum A.toLinearMap) : γ ≤ |z.re| :=
  h.2.1 z hz

lemma HasSpectralGap.completeSpace {A : Ef →L[ℝ] Ef} {γ : ℝ} (h : HasSpectralGap A γ) :
    CompleteSpace Ef := h.2.2

lemma HasSpectralGap.re_ne_zero {A : Ef →L[ℝ] Ef} {γ : ℝ} (h : HasSpectralGap A γ)
    {z : ℂ} (hz : z ∈ Dynamics.complexifiedSpectrum A.toLinearMap) : z.re ≠ 0 := by
  intro hre
  have := h.2.1 z hz
  rw [hre, abs_zero] at this
  linarith [h.1]

lemma HasSpectralGap.mono {A : Ef →L[ℝ] Ef} {γ γ' : ℝ} (h : HasSpectralGap A γ)
    (hγ' : 0 < γ') (hle : γ' ≤ γ) : HasSpectralGap A γ' :=
  ⟨hγ', fun z hz ↦ hle.trans (h.2.1 z hz), h.2.2⟩

lemma HasSpectralGap.zero_notMem_spectrum {A : Ef →L[ℝ] Ef} {γ : ℝ}
    (h : HasSpectralGap A γ) : (0 : ℂ) ∉ Dynamics.complexifiedSpectrum A.toLinearMap :=
  fun h0 ↦ h.re_ne_zero h0 rfl

end SpectralGapAPI

/-- Predicate that a family of operators $L : E_s \to \mathcal{L}(E_f)$ on a real Banach space
$E_f$ enjoys a uniform spectral gap $\gamma > 0$ off the imaginary axis across $K \subseteq E_s$. -/
@[expose] def HasUniformSpectralGap [NormedAddCommGroup Ef] [NormedSpace ℝ Ef]
    (L : Es → Ef →L[ℝ] Ef) (K : Set Es) (γ : ℝ) : Prop :=
  0 < γ ∧ (∀ y ∈ K, HasSpectralGap (L y) γ) ∧ CompleteSpace Ef

/-- Definitional equality for `HasUniformSpectralGap`. -/
lemma hasUniformSpectralGap_def [NormedAddCommGroup Ef] [NormedSpace ℝ Ef]
    (L : Es → Ef →L[ℝ] Ef) (K : Set Es) (γ : ℝ) :
    HasUniformSpectralGap L K γ =
      (0 < γ ∧ (∀ y ∈ K, HasSpectralGap (L y) γ) ∧ CompleteSpace Ef) :=
  rfl

/-- Characterization of `HasUniformSpectralGap`. -/
lemma hasUniformSpectralGap_iff [NormedAddCommGroup Ef] [NormedSpace ℝ Ef]
    {L : Es → Ef →L[ℝ] Ef} {K : Set Es} {γ : ℝ} :
    HasUniformSpectralGap L K γ ↔
      0 < γ ∧ (∀ y ∈ K, HasSpectralGap (L y) γ) ∧ CompleteSpace Ef :=
  Iff.rfl

/-- Predicate that $(A, P)$ on a real Banach space $E_f$ satisfies a linear exponential dichotomy
with constant $K \ge 1$ and decay rate $\alpha > 0$: $P$ is idempotent, commutes with $A$,
contracts exponentially forward on $\mathrm{range}(P)$, and contracts exponentially backward on
$\mathrm{range}(I - P)$. -/
@[expose] def HasLinearExpDichotomy [NormedAddCommGroup Ef] [NormedSpace ℝ Ef]
    (A P : Ef →L[ℝ] Ef) (K α : ℝ) : Prop :=
  1 ≤ K ∧ 0 < α ∧ IsIdempotentElem P ∧ Commute A P ∧
    (∀ t : ℝ, 0 ≤ t → ∀ v : Ef,
      ‖NormedSpace.exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖) ∧
    (∀ t : ℝ, t ≤ 0 → ∀ v : Ef,
      ‖NormedSpace.exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖) ∧
    CompleteSpace Ef

/-- Definitional equality for `HasLinearExpDichotomy`. -/
lemma hasLinearExpDichotomy_def [NormedAddCommGroup Ef] [NormedSpace ℝ Ef]
    (A P : Ef →L[ℝ] Ef) (K α : ℝ) :
    HasLinearExpDichotomy A P K α =
      (1 ≤ K ∧ 0 < α ∧ IsIdempotentElem P ∧ Commute A P ∧
        (∀ t : ℝ, 0 ≤ t → ∀ v : Ef,
          ‖NormedSpace.exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖) ∧
        (∀ t : ℝ, t ≤ 0 → ∀ v : Ef,
          ‖NormedSpace.exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖) ∧
        CompleteSpace Ef) :=
  rfl

/-- Characterization of `HasLinearExpDichotomy`. -/
lemma hasLinearExpDichotomy_iff [NormedAddCommGroup Ef] [NormedSpace ℝ Ef]
    {A P : Ef →L[ℝ] Ef} {K α : ℝ} :
    HasLinearExpDichotomy A P K α ↔
      1 ≤ K ∧ 0 < α ∧ IsIdempotentElem P ∧ Commute A P ∧
        (∀ t : ℝ, 0 ≤ t → ∀ v : Ef,
          ‖NormedSpace.exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖) ∧
        (∀ t : ℝ, t ≤ 0 → ∀ v : Ef,
          ‖NormedSpace.exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖) ∧
        CompleteSpace Ef :=
  Iff.rfl

section DichotomyAPI

variable [NormedAddCommGroup Ef] [NormedSpace ℝ Ef]

lemma HasLinearExpDichotomy.one_le_const {A P : Ef →L[ℝ] Ef} {K α : ℝ}
    (h : HasLinearExpDichotomy A P K α) : 1 ≤ K := h.1

lemma HasLinearExpDichotomy.rate_pos {A P : Ef →L[ℝ] Ef} {K α : ℝ}
    (h : HasLinearExpDichotomy A P K α) : 0 < α := h.2.1

lemma HasLinearExpDichotomy.isIdempotentElem {A P : Ef →L[ℝ] Ef} {K α : ℝ}
    (h : HasLinearExpDichotomy A P K α) : IsIdempotentElem P := h.2.2.1

lemma HasLinearExpDichotomy.commute {A P : Ef →L[ℝ] Ef} {K α : ℝ}
    (h : HasLinearExpDichotomy A P K α) : Commute A P := h.2.2.2.1

lemma HasLinearExpDichotomy.stable_bound {A P : Ef →L[ℝ] Ef} {K α : ℝ}
    (h : HasLinearExpDichotomy A P K α) {t : ℝ} (ht : 0 ≤ t) (v : Ef) :
    ‖NormedSpace.exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖ :=
  h.2.2.2.2.1 t ht v

lemma HasLinearExpDichotomy.unstable_bound {A P : Ef →L[ℝ] Ef} {K α : ℝ}
    (h : HasLinearExpDichotomy A P K α) {t : ℝ} (ht : t ≤ 0) (v : Ef) :
    ‖NormedSpace.exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖ :=
  h.2.2.2.2.2.1 t ht v

lemma HasLinearExpDichotomy.completeSpace {A P : Ef →L[ℝ] Ef} {K α : ℝ}
    (h : HasLinearExpDichotomy A P K α) : CompleteSpace Ef :=
  h.2.2.2.2.2.2

lemma HasLinearExpDichotomy.mono_const {A P : Ef →L[ℝ] Ef} {K K' α : ℝ}
    (h : HasLinearExpDichotomy A P K α) (hKK' : K ≤ K') :
    HasLinearExpDichotomy A P K' α := by
  refine ⟨h.1.trans hKK', h.2.1, h.2.2.1, h.2.2.2.1, ?_, ?_, h.completeSpace⟩
  · intro t ht v
    exact (h.stable_bound ht v).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hKK' (Real.exp_nonneg _)) (norm_nonneg v))
  · intro t ht v
    exact (h.unstable_bound ht v).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hKK' (Real.exp_nonneg _)) (norm_nonneg v))

lemma HasLinearExpDichotomy.mono_rate {A P : Ef →L[ℝ] Ef} {K α α' : ℝ}
    (h : HasLinearExpDichotomy A P K α) (hα' : 0 < α') (hle : α' ≤ α) :
    HasLinearExpDichotomy A P K α' := by
  have hK0 : 0 ≤ K := by linarith [h.1]
  refine ⟨h.1, hα', h.2.2.1, h.2.2.2.1, ?_, ?_, h.completeSpace⟩
  · intro t ht v
    have hexp : Real.exp (-α * t) ≤ Real.exp (-α' * t) :=
      Real.exp_le_exp.mpr (by nlinarith)
    exact (h.stable_bound ht v).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hexp hK0) (norm_nonneg v))
  · intro t ht v
    have hexp : Real.exp (α * t) ≤ Real.exp (α' * t) :=
      Real.exp_le_exp.mpr (by nlinarith)
    exact (h.unstable_bound ht v).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hexp hK0) (norm_nonneg v))

/-- Time-reversal duality: negating $A$ swaps $P$ with $1 - P$ while preserving $(K, \alpha)$. -/
theorem HasLinearExpDichotomy.neg {A P : Ef →L[ℝ] Ef} {K α : ℝ}
    (h : HasLinearExpDichotomy A P K α) :
    HasLinearExpDichotomy (-A) (1 - P) K α := by
  have hQ_idem : IsIdempotentElem (1 - P) := by
    rw [IsIdempotentElem, mul_sub, sub_mul, sub_mul, one_mul, mul_one, h.isIdempotentElem.eq]
    abel
  have hQ_comm : Commute (-A) (1 - P) :=
    (Commute.one_right A |>.sub_right h.commute).neg_left
  refine ⟨h.1, h.2.1, hQ_idem, hQ_comm, ?_, ?_, h.completeSpace⟩
  · intro t ht v
    have hsmul : t • (-A) = (-t) • A := by rw [smul_neg, ← neg_smul]
    rw [hsmul, sub_apply, one_apply_eq_self]
    simpa [mul_neg, neg_mul] using h.unstable_bound (neg_nonpos.mpr ht) v
  · intro t ht v
    have hsmul : t • (-A) = (-t) • A := by rw [smul_neg, ← neg_smul]
    have hsub : v - (1 - P) v = P v := by
      rw [sub_apply, one_apply_eq_self]
      abel
    rw [hsmul, hsub]
    simpa [mul_neg, neg_mul] using h.stable_bound (neg_nonneg.mpr ht) v

variable [CompleteSpace Ef]

/-- Commutation of $\exp(t A)$ with any bounded operator commuting with $A$. -/
theorem commute_exp_smul {A P : Ef →L[ℝ] Ef}
    (hcomm : Commute A P) (t : ℝ) :
    Commute (NormedSpace.exp (t • A)) P := by
  have hts : Commute (t • A) P := hcomm.smul_left t
  have hsumm : Summable fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ • (t • A) ^ n :=
    NormedSpace.expSeries_summable' (𝕂 := ℝ) (t • A)
  rw [Commute, SemiconjBy, NormedSpace.exp_eq_tsum ℝ]
  have h1 := ((ContinuousLinearMap.mul ℝ (Ef →L[ℝ] Ef)).flip P).map_tsum hsumm
  have h2 := (ContinuousLinearMap.mul ℝ (Ef →L[ℝ] Ef) P).map_tsum hsumm
  change (∑' n : ℕ, (n.factorial : ℝ)⁻¹ • (t • A) ^ n) * P =
    P * (∑' n : ℕ, (n.factorial : ℝ)⁻¹ • (t • A) ^ n)
  rw [show (∑' n : ℕ, (n.factorial : ℝ)⁻¹ • (t • A) ^ n) * P =
      ∑' n : ℕ, ((n.factorial : ℝ)⁻¹ • (t • A) ^ n) * P from h1,
    show P * (∑' n : ℕ, (n.factorial : ℝ)⁻¹ • (t • A) ^ n) =
      ∑' n : ℕ, P * ((n.factorial : ℝ)⁻¹ • (t • A) ^ n) from h2]
  refine tsum_congr fun n ↦ ?_
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, (hts.pow_left n).eq]

private lemma exp_neg_mul_exp (A : Ef →L[ℝ] Ef) (t : ℝ) (v : Ef) :
    NormedSpace.exp ((-t) • A) (NormedSpace.exp (t • A) v) = v := by
  let +nondep : NormedAlgebra ℚ (Ef →L[ℝ] Ef) := .restrictScalars ℚ ℝ _
  have hcomm : Commute ((-t) • A) (t • A) :=
    (Commute.refl A).smul_left (-t) |>.smul_right t
  have hmul : NormedSpace.exp ((-t) • A) * NormedSpace.exp (t • A) = 1 := by
    rw [← NormedSpace.exp_add_of_commute hcomm, ← add_smul, neg_add_cancel, zero_smul,
      NormedSpace.exp_zero]
  simpa [mul_apply_eq_comp] using DFunLike.congr_fun hmul v

private lemma exp_conj_apply {Ef' : Type*}
    [NormedAddCommGroup Ef'] [NormedSpace ℝ Ef']
    (T : Ef ≃L[ℝ] Ef') (A : Ef →L[ℝ] Ef) (t : ℝ) (w : Ef') :
    NormedSpace.exp (t • ((T : Ef →L[ℝ] Ef').comp (A.comp (T.symm : Ef' →L[ℝ] Ef)))) w =
      T (NormedSpace.exp (t • A) (T.symm w)) := by
  let +nondep : NormedAlgebra ℚ (Ef →L[ℝ] Ef) := .restrictScalars ℚ ℝ _
  let +nondep : Algebra ℚ (Ef' →L[ℝ] Ef') := Algebra.restrictScalars ℚ ℝ _
  let conjHom : (Ef →L[ℝ] Ef) →+* (Ef' →L[ℝ] Ef') :=
    { toFun := fun B ↦ (T : Ef →L[ℝ] Ef').comp (B.comp (T.symm : Ef' →L[ℝ] Ef))
      map_one' := by ext x; simp
      map_mul' := fun B₁ B₂ ↦ by ext x; simp [mul_apply_eq_comp]
      map_zero' := by ext x; simp
      map_add' := fun B₁ B₂ ↦ by ext x; simp }
  have hcont : Continuous conjHom := by
    have h1 : Continuous fun B : Ef →L[ℝ] Ef ↦ B.comp (T.symm : Ef' →L[ℝ] Ef) :=
      ((ContinuousLinearMap.compL ℝ Ef' Ef Ef).flip (T.symm : Ef' →L[ℝ] Ef)).continuous
    exact (ContinuousLinearMap.compL ℝ Ef' Ef Ef' (T : Ef →L[ℝ] Ef')).continuous.comp h1
  have hmap := NormedSpace.map_exp conjHom hcont (t • A)
  have hsmul : conjHom (t • A) =
      t • ((T : Ef →L[ℝ] Ef').comp (A.comp (T.symm : Ef' →L[ℝ] Ef))) := by
    ext x; simp [conjHom]
  rw [← hsmul, ← hmap]
  rfl

/-- Conjugation of a linear exponential dichotomy by a continuous linear equivalence $T$. -/
theorem HasLinearExpDichotomy.conj {Ef' : Type*}
    [NormedAddCommGroup Ef'] [NormedSpace ℝ Ef'] [CompleteSpace Ef']
    {A P : Ef →L[ℝ] Ef} {K α : ℝ} (h : HasLinearExpDichotomy A P K α)
    (T : Ef ≃L[ℝ] Ef') :
    HasLinearExpDichotomy
      ((T : Ef →L[ℝ] Ef').comp (A.comp (T.symm : Ef' →L[ℝ] Ef)))
      ((T : Ef →L[ℝ] Ef').comp (P.comp (T.symm : Ef' →L[ℝ] Ef)))
      (max 1 (‖(T : Ef →L[ℝ] Ef')‖ * ‖(T.symm : Ef' →L[ℝ] Ef)‖ * K)) α := by
  let A' := (T : Ef →L[ℝ] Ef').comp (A.comp (T.symm : Ef' →L[ℝ] Ef))
  let P' := (T : Ef →L[ℝ] Ef').comp (P.comp (T.symm : Ef' →L[ℝ] Ef))
  have hK0 : 0 ≤ K := by linarith [h.1]
  have hP'_idem : IsIdempotentElem P' := by
    rw [IsIdempotentElem]
    ext w
    have hp := DFunLike.congr_fun h.isIdempotentElem.eq (T.symm w)
    simp only [mul_apply_eq_comp, P', ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] at hp ⊢
    exact congrArg T hp
  have hcomm' : Commute A' P' := by
    rw [Commute, SemiconjBy]
    ext w
    have hc := DFunLike.congr_fun h.commute.eq (T.symm w)
    simp only [mul_apply_eq_comp, A', P', ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] at hc ⊢
    exact congrArg T hc
  refine ⟨le_max_left _ _, h.rate_pos, hP'_idem, hcomm', ?_, ?_, inferInstance⟩
  · intro t ht w
    rw [exp_conj_apply T A t (P' w), show T.symm (P' w) = P (T.symm w) by simp [P']]
    calc ‖T (NormedSpace.exp (t • A) (P (T.symm w)))‖
        ≤ ‖(T : Ef →L[ℝ] Ef')‖ * ‖NormedSpace.exp (t • A) (P (T.symm w))‖ :=
          (T : Ef →L[ℝ] Ef').le_opNorm _
      _ ≤ ‖(T : Ef →L[ℝ] Ef')‖ * (K * Real.exp (-α * t) * ‖T.symm w‖) :=
          mul_le_mul_of_nonneg_left (h.stable_bound ht (T.symm w)) (norm_nonneg _)
      _ ≤ ‖(T : Ef →L[ℝ] Ef')‖ *
            (K * Real.exp (-α * t) * (‖(T.symm : Ef' →L[ℝ] Ef)‖ * ‖w‖)) := by
          gcongr; exact (T.symm : Ef' →L[ℝ] Ef).le_opNorm w
      _ = (‖(T : Ef →L[ℝ] Ef')‖ * ‖(T.symm : Ef' →L[ℝ] Ef)‖ * K) *
            Real.exp (-α * t) * ‖w‖ := by ring
      _ ≤ max 1 (‖(T : Ef →L[ℝ] Ef')‖ * ‖(T.symm : Ef' →L[ℝ] Ef)‖ * K) *
            Real.exp (-α * t) * ‖w‖ := by gcongr; exact le_max_right _ _
  · intro t ht w
    rw [exp_conj_apply T A t (w - P' w),
      show T.symm (w - P' w) = T.symm w - P (T.symm w) by simp [P']]
    calc ‖T (NormedSpace.exp (t • A) (T.symm w - P (T.symm w)))‖
        ≤ ‖(T : Ef →L[ℝ] Ef')‖ * ‖NormedSpace.exp (t • A) (T.symm w - P (T.symm w))‖ :=
          (T : Ef →L[ℝ] Ef').le_opNorm _
      _ ≤ ‖(T : Ef →L[ℝ] Ef')‖ * (K * Real.exp (α * t) * ‖T.symm w‖) :=
          mul_le_mul_of_nonneg_left (h.unstable_bound ht (T.symm w)) (norm_nonneg _)
      _ ≤ ‖(T : Ef →L[ℝ] Ef')‖ *
            (K * Real.exp (α * t) * (‖(T.symm : Ef' →L[ℝ] Ef)‖ * ‖w‖)) := by
          gcongr; exact (T.symm : Ef' →L[ℝ] Ef).le_opNorm w
      _ = (‖(T : Ef →L[ℝ] Ef')‖ * ‖(T.symm : Ef' →L[ℝ] Ef)‖ * K) *
            Real.exp (α * t) * ‖w‖ := by ring
      _ ≤ max 1 (‖(T : Ef →L[ℝ] Ef')‖ * ‖(T.symm : Ef' →L[ℝ] Ef)‖ * K) *
            Real.exp (α * t) * ‖w‖ := by gcongr; exact le_max_right _ _

private lemma proj_comp_eq_of_dichotomy
    {A P₁ P₂ : Ef →L[ℝ] Ef} {K₁ α₁ K₂ α₂ : ℝ}
    (h₁ : HasLinearExpDichotomy A P₁ K₁ α₁)
    (h₂ : HasLinearExpDichotomy A P₂ K₂ α₂) (v : Ef) :
    P₂ (P₁ v) = P₁ v := by
  let w : Ef := P₁ v - P₂ (P₁ v)
  suffices hw : w = 0 from (sub_eq_zero.mp hw).symm
  have hw_Q : w - P₂ w = w := by
    have hidem := DFunLike.congr_fun h₂.isIdempotentElem.eq (P₁ v)
    simp only [mul_apply_eq_comp] at hidem
    simp [w, map_sub, hidem]
  have hle : ∀ t : ℝ, 0 ≤ t →
      ‖w‖ ≤ (K₂ * ‖(1 : Ef →L[ℝ] Ef) - P₂‖ * K₁ * ‖v‖) * Real.exp (-(α₁ + α₂) * t) := by
    intro t ht
    have hcomm₂ := commute_exp_smul h₂.commute t
    have h1 : w = NormedSpace.exp ((-t) • A)
        (NormedSpace.exp (t • A) w - P₂ (NormedSpace.exp (t • A) w)) := by
      have hc : P₂ (NormedSpace.exp (t • A) w) = NormedSpace.exp (t • A) (P₂ w) := by
        simpa [mul_apply_eq_comp] using (DFunLike.congr_fun hcomm₂.eq w).symm
      rw [hc, ← map_sub, hw_Q, exp_neg_mul_exp]
    have h2 : ‖w‖ ≤ K₂ * Real.exp (α₂ * (-t)) * ‖NormedSpace.exp (t • A) w‖ := by
      conv_lhs => rw [h1]
      exact h₂.unstable_bound (neg_nonpos.mpr ht) (NormedSpace.exp (t • A) w)
    have h3 : NormedSpace.exp (t • A) w =
        ((1 : Ef →L[ℝ] Ef) - P₂) (NormedSpace.exp (t • A) (P₁ v)) := by
      have hc : P₂ (NormedSpace.exp (t • A) (P₁ v)) = NormedSpace.exp (t • A) (P₂ (P₁ v)) := by
        simpa [mul_apply_eq_comp] using (DFunLike.congr_fun hcomm₂.eq (P₁ v)).symm
      simp [w, map_sub, hc]
    have h4 : ‖NormedSpace.exp (t • A) w‖ ≤
        ‖(1 : Ef →L[ℝ] Ef) - P₂‖ * (K₁ * Real.exp (-α₁ * t) * ‖v‖) := by
      rw [h3]
      exact (((1 : Ef →L[ℝ] Ef) - P₂).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (h₁.stable_bound ht v) (norm_nonneg _))
    have hK₂ : 0 ≤ K₂ := by linarith [h₂.1]
    calc ‖w‖ ≤ K₂ * Real.exp (α₂ * (-t)) *
            (‖(1 : Ef →L[ℝ] Ef) - P₂‖ * (K₁ * Real.exp (-α₁ * t) * ‖v‖)) :=
          h2.trans (mul_le_mul_of_nonneg_left h4 (by positivity))
      _ = (K₂ * ‖(1 : Ef →L[ℝ] Ef) - P₂‖ * K₁ * ‖v‖) *
            (Real.exp (-α₁ * t) * Real.exp (-α₂ * t)) := by
          rw [show α₂ * (-t) = -α₂ * t by ring]; ring
      _ = (K₂ * ‖(1 : Ef →L[ℝ] Ef) - P₂‖ * K₁ * ‖v‖) * Real.exp (-(α₁ + α₂) * t) := by
          rw [← Real.exp_add]; congr 2; ring
  have htend : Tendsto
      (fun t : ℝ ↦ (K₂ * ‖(1 : Ef →L[ℝ] Ef) - P₂‖ * K₁ * ‖v‖) * Real.exp (-(α₁ + α₂) * t))
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ ↦ Real.exp (-(α₁ + α₂) * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr (add_pos h₁.rate_pos h₂.rate_pos)))
    simpa using h0.const_mul (K₂ * ‖(1 : Ef →L[ℝ] Ef) - P₂‖ * K₁ * ‖v‖)
  exact norm_le_zero_iff.mp (ge_of_tendsto htend (eventually_atTop.mpr ⟨0, fun t ht ↦ hle t ht⟩))

/-- **Uniqueness of the dichotomy projection**: on any real Banach space, if $(A, P_1)$ and
$(A, P_2)$ both satisfy linear exponential dichotomies, then $P_1 = P_2$. -/
theorem HasLinearExpDichotomy.proj_eq
    {A P₁ P₂ : Ef →L[ℝ] Ef} {K₁ α₁ K₂ α₂ : ℝ}
    (h₁ : HasLinearExpDichotomy A P₁ K₁ α₁)
    (h₂ : HasLinearExpDichotomy A P₂ K₂ α₂) :
    P₁ = P₂ := by
  ext v
  have hf := proj_comp_eq_of_dichotomy h₁ h₂ v
  have hb := proj_comp_eq_of_dichotomy h₁.neg h₂.neg v
  simp only [sub_apply, one_apply_eq_self, map_sub] at hb
  rw [hf] at hb
  have hsub : v - P₂ v = v - P₁ v := by
    calc v - P₂ v = v - P₁ v - (P₂ v - P₁ v) := by abel
      _ = v - P₁ v := by simpa [sub_sub] using hb
  exact (sub_right_inj.mp hsub).symm

/-- **Forward bounded-orbit characterization**: $v \in \mathrm{range}(P)$ if and only if the
forward orbit $\{\exp(t A) v : t \ge 0\}$ is bounded. -/
theorem HasLinearExpDichotomy.mem_range_iff_bounded_forward
    {A P : Ef →L[ℝ] Ef} {K α : ℝ} (h : HasLinearExpDichotomy A P K α) (v : Ef) :
    v ∈ LinearMap.range P.toLinearMap ↔
      ∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • A) v‖ ≤ M := by
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨K * ‖u‖, fun t ht ↦ ?_⟩
    have hK0 : 0 ≤ K := by linarith [h.1]
    have hexp : Real.exp (-α * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [h.rate_pos])
    calc ‖NormedSpace.exp (t • A) (P u)‖
        ≤ K * Real.exp (-α * t) * ‖u‖ := h.stable_bound ht u
      _ ≤ K * 1 * ‖u‖ := by gcongr
      _ = K * ‖u‖ := by ring
  · rintro ⟨M, hM⟩
    refine ⟨v, ?_⟩
    let w : Ef := v - P v
    suffices hw : w = 0 from (sub_eq_zero.mp hw).symm
    have hw_Q : w - P w = w := by
      have hidem := DFunLike.congr_fun h.isIdempotentElem.eq v
      simp only [mul_apply_eq_comp] at hidem
      simp [w, map_sub, hidem]
    have hle : ∀ t : ℝ, 0 ≤ t →
        ‖w‖ ≤ (K * ‖(1 : Ef →L[ℝ] Ef) - P‖ * max M 0) * Real.exp (-α * t) := by
      intro t ht
      have hcomm := commute_exp_smul h.commute t
      have h1 : w = NormedSpace.exp ((-t) • A)
          (NormedSpace.exp (t • A) w - P (NormedSpace.exp (t • A) w)) := by
        have hc : P (NormedSpace.exp (t • A) w) = NormedSpace.exp (t • A) (P w) := by
          simpa [mul_apply_eq_comp] using (DFunLike.congr_fun hcomm.eq w).symm
        rw [hc, ← map_sub, hw_Q, exp_neg_mul_exp]
      have h2 : ‖w‖ ≤ K * Real.exp (α * (-t)) * ‖NormedSpace.exp (t • A) w‖ := by
        conv_lhs => rw [h1]
        exact h.unstable_bound (neg_nonpos.mpr ht) (NormedSpace.exp (t • A) w)
      have h3 : NormedSpace.exp (t • A) w =
          ((1 : Ef →L[ℝ] Ef) - P) (NormedSpace.exp (t • A) v) := by
        have hc : P (NormedSpace.exp (t • A) v) = NormedSpace.exp (t • A) (P v) := by
          simpa [mul_apply_eq_comp] using (DFunLike.congr_fun hcomm.eq v).symm
        simp [w, map_sub, hc]
      have h4 : ‖NormedSpace.exp (t • A) w‖ ≤ ‖(1 : Ef →L[ℝ] Ef) - P‖ * max M 0 := by
        rw [h3]
        exact (((1 : Ef →L[ℝ] Ef) - P).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left ((hM t ht).trans (le_max_left M 0)) (norm_nonneg _))
      have hK0 : 0 ≤ K := by linarith [h.1]
      calc ‖w‖ ≤ K * Real.exp (α * (-t)) * (‖(1 : Ef →L[ℝ] Ef) - P‖ * max M 0) :=
            h2.trans (mul_le_mul_of_nonneg_left h4 (by positivity))
        _ = (K * ‖(1 : Ef →L[ℝ] Ef) - P‖ * max M 0) * Real.exp (-α * t) := by
            rw [show α * (-t) = -α * t by ring]; ring
    have htend : Tendsto
        (fun t : ℝ ↦ (K * ‖(1 : Ef →L[ℝ] Ef) - P‖ * max M 0) * Real.exp (-α * t))
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun t : ℝ ↦ Real.exp (-α * t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr h.rate_pos))
      simpa using h0.const_mul (K * ‖(1 : Ef →L[ℝ] Ef) - P‖ * max M 0)
    exact norm_le_zero_iff.mp (ge_of_tendsto htend (eventually_atTop.mpr ⟨0, fun t ht ↦ hle t ht⟩))

/-- **Backward bounded-orbit characterization**: $v \in \ker(P)$ if and only if the backward orbit
$\{\exp(t A) v : t \le 0\}$ is bounded. -/
theorem HasLinearExpDichotomy.mem_ker_iff_bounded_backward
    {A P : Ef →L[ℝ] Ef} {K α : ℝ} (h : HasLinearExpDichotomy A P K α) (v : Ef) :
    v ∈ LinearMap.ker P.toLinearMap ↔
      ∃ M : ℝ, ∀ t : ℝ, t ≤ 0 → ‖NormedSpace.exp (t • A) v‖ ≤ M := by
  have hker : v ∈ LinearMap.ker P.toLinearMap ↔
      v ∈ LinearMap.range ((1 : Ef →L[ℝ] Ef) - P).toLinearMap := by
    constructor
    · intro hv
      refine ⟨v, ?_⟩
      change v - P v = v
      have : P v = 0 := hv
      rw [this, sub_zero]
    · rintro ⟨u, rfl⟩
      change P (u - P u) = 0
      have hidem := DFunLike.congr_fun h.isIdempotentElem.eq u
      simp only [mul_apply_eq_comp] at hidem
      rw [map_sub, hidem, sub_self]
  rw [hker, h.neg.mem_range_iff_bounded_forward]
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨M, fun t ht ↦ ?_⟩
    rw [show t • A = (-t) • (-A) by rw [smul_neg, ← neg_smul, neg_neg]]
    exact hM (-t) (neg_nonneg.mpr ht)
  · rintro ⟨M, hM⟩
    refine ⟨M, fun t ht ↦ ?_⟩
    rw [show t • (-A) = (-t) • A by rw [smul_neg, ← neg_smul]]
    exact hM (-t) (neg_nonpos.mpr ht)

omit [CompleteSpace Ef] in
private lemma exists_real_pair_of_mem_complexifiedSpectrum [FiniteDimensional ℝ Ef]
    (A : Ef →L[ℝ] Ef) {z : ℂ} (hz : z ∈ Dynamics.complexifiedSpectrum A.toLinearMap) :
    ∃ u v : Ef, (u ≠ 0 ∨ v ≠ 0) ∧
      A u = z.re • u - z.im • v ∧ A v = z.im • u + z.re • v := by
  have : FiniteDimensional ℂ (ℂ ⊗[ℝ] Ef) :=
    Module.Finite.of_basis ((Module.finBasis ℝ Ef).baseChange ℂ)
  have heig : Module.End.HasEigenvalue (A.toLinearMap.baseChange ℂ) z :=
    Module.End.hasEigenvalue_iff_mem_spectrum.mpr hz
  obtain ⟨w, hw_mem, hw_ne⟩ := heig.exists_hasEigenvector
  have hw_eq : (A.toLinearMap.baseChange ℂ) w = z • w :=
    Module.End.mem_eigenspace_iff.mp hw_mem
  let toProd : ℂ ⊗[ℝ] Ef →ₗ[ℝ] Ef × Ef :=
    TensorProduct.lift (LinearMap.mk₂ ℝ (fun (c : ℂ) (x : Ef) ↦ (c.re • x, c.im • x))
      (fun c₁ c₂ x ↦ by ext <;> simp [add_smul])
      (fun r c x ↦ by ext <;> simp [mul_smul])
      (fun c x₁ x₂ ↦ by ext <;> simp [smul_add])
      (fun r c x ↦ by ext <;> exact smul_comm _ _ _))
  have htoProd_tmul : ∀ (c : ℂ) (x : Ef), toProd (c ⊗ₜ[ℝ] x) = (c.re • x, c.im • x) :=
    fun _ _ ↦ rfl
  let u : Ef := (toProd w).1
  let v : Ef := (toProd w).2
  have hreconstruct : ∀ t : ℂ ⊗[ℝ] Ef,
      (1 : ℂ) ⊗ₜ[ℝ] (toProd t).1 + Complex.I ⊗ₜ[ℝ] (toProd t).2 = t := fun t ↦ by
    induction t using TensorProduct.inductionOn with
    | tmul c x =>
      simp only [htoProd_tmul]
      rw [← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul, ← TensorProduct.add_tmul]
      congr 1
      apply Complex.ext <;> simp
    | add x y ihx ihy =>
      rw [map_add, Prod.fst_add, Prod.snd_add, TensorProduct.tmul_add, TensorProduct.tmul_add]
      calc ((1 : ℂ) ⊗ₜ[ℝ] (toProd x).1 + (1 : ℂ) ⊗ₜ[ℝ] (toProd y).1) +
            (Complex.I ⊗ₜ[ℝ] (toProd x).2 + Complex.I ⊗ₜ[ℝ] (toProd y).2)
          = ((1 : ℂ) ⊗ₜ[ℝ] (toProd x).1 + Complex.I ⊗ₜ[ℝ] (toProd x).2) +
            ((1 : ℂ) ⊗ₜ[ℝ] (toProd y).1 + Complex.I ⊗ₜ[ℝ] (toProd y).2) := by abel
        _ = x + y := by rw [ihx, ihy]
  have hw_decomp : w = (1 : ℂ) ⊗ₜ[ℝ] u + Complex.I ⊗ₜ[ℝ] v := (hreconstruct w).symm
  have hne : u ≠ 0 ∨ v ≠ 0 := by
    by_contra h
    push Not at h
    apply hw_ne
    rw [hw_decomp, h.1, h.2, TensorProduct.tmul_zero, TensorProduct.tmul_zero, add_zero]
  have hL : toProd ((A.toLinearMap.baseChange ℂ) w) = (A u, A v) := by
    rw [hw_decomp, map_add, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
      map_add, htoProd_tmul, htoProd_tmul]
    ext <;> simp
  have hR : toProd (z • w) = (z.re • u - z.im • v, z.im • u + z.re • v) := by
    rw [hw_decomp, smul_add, TensorProduct.smul_tmul', TensorProduct.smul_tmul',
      smul_eq_mul, mul_one, smul_eq_mul, map_add, htoProd_tmul, htoProd_tmul]
    ext
    · simp [Complex.mul_re, sub_eq_add_neg]
    · simp [Complex.mul_im, add_comm]
  have heq : (A u, A v) = (z.re • u - z.im • v, z.im • u + z.re • v) := by
    rw [← hL, hw_eq, hR]
  exact ⟨u, v, hne, congrArg Prod.fst heq, congrArg Prod.snd heq⟩

private lemma exp_apply_real_pair
    (A : Ef →L[ℝ] Ef) {a b : ℝ} {u v : Ef}
    (hAu : A u = a • u - b • v) (hAv : A v = b • u + a • v) (t : ℝ) :
    NormedSpace.exp (t • A) u =
        Real.exp (a * t) • (Real.cos (b * t) • u - Real.sin (b * t) • v) ∧
      NormedSpace.exp (t • A) v =
        Real.exp (a * t) • (Real.sin (b * t) • u + Real.cos (b * t) • v) := by
  let c₁ : ℝ → Ef := fun s ↦ Real.exp (a * s) • (Real.cos (b * s) • u - Real.sin (b * s) • v)
  let c₂ : ℝ → Ef := fun s ↦ Real.exp (a * s) • (Real.sin (b * s) • u + Real.cos (b * s) • v)
  have hlin_d : ∀ (r s : ℝ), HasDerivAt (fun x : ℝ ↦ r * x) r s := fun r s ↦ by
    simpa using (hasDerivAt_id s).const_mul r
  have hc₁_deriv : ∀ s : ℝ, HasDerivAt c₁ (A (c₁ s)) s := fun s ↦ by
    have hrot := ((hlin_d b s).cos.smul_const u).sub ((hlin_d b s).sin.smul_const v)
    refine ((hlin_d a s).exp.smul hrot).congr_deriv ?_
    simp only [c₁, Pi.sub_apply, map_smul, map_sub, hAu, hAv, smul_sub, smul_add, smul_smul]
    module
  have hc₂_deriv : ∀ s : ℝ, HasDerivAt c₂ (A (c₂ s)) s := fun s ↦ by
    have hrot := ((hlin_d b s).sin.smul_const u).add ((hlin_d b s).cos.smul_const v)
    refine ((hlin_d a s).exp.smul hrot).congr_deriv ?_
    simp only [c₂, Pi.add_apply, map_smul, map_add, hAu, hAv, smul_sub, smul_add, smul_smul]
    module
  have huniq : ∀ (c : ℝ → Ef), (∀ s : ℝ, HasDerivAt c (A (c s)) s) →
      NormedSpace.exp (t • A) (c 0) = c t := fun c hc ↦ by
    let w : ℝ → Ef := fun s ↦ NormedSpace.exp ((-s) • A) (c s)
    have hw_deriv : ∀ s : ℝ, HasDerivAt w 0 s := fun s ↦ by
      have he : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp ((-r) • A))
          (NormedSpace.exp ((-s) • A) * (-A)) s := by
        have h1 := hasDerivAt_exp_smul_const (-A) s
        have hfun : (fun r : ℝ ↦ NormedSpace.exp (r • (-A))) =
            (fun r : ℝ ↦ NormedSpace.exp ((-r) • A)) := by
          ext r; rw [smul_neg, ← neg_smul]
        rw [hfun, show s • (-A) = (-s) • A by rw [smul_neg, ← neg_smul]] at h1
        exact h1
      refine (he.clm_apply (hc s)).congr_deriv ?_
      simp [mul_apply_eq_comp]
    have hw_eq : w t = w 0 :=
      is_const_of_deriv_eq_zero (fun s ↦ (hw_deriv s).differentiableAt)
        (fun s ↦ (hw_deriv s).deriv) t 0
    have hw0 : w 0 = c 0 := by simp [w]
    have hwt : NormedSpace.exp (t • A) (w t) = c t := by
      simpa [w] using exp_neg_mul_exp A (-t) (c t)
    rw [← hw0, ← hw_eq, hwt]
  refine ⟨?_, ?_⟩
  · simpa [c₁] using huniq c₁ hc₁_deriv
  · simpa [c₂] using huniq c₂ hc₂_deriv

private lemma le_neg_rate_of_dichotomy_real_pair
    {A P : Ef →L[ℝ] Ef} {K α a b : ℝ} {u v : Ef}
    (h : HasLinearExpDichotomy A P K α)
    (hAu : A u = a • u - b • v) (hAv : A v = b • u + a • v)
    (hPne : P u ≠ 0 ∨ P v ≠ 0) :
    a ≤ -α := by
  have hK0 : 0 ≤ K := by linarith [h.1]
  have hrot : ∀ t : ℝ, 0 ≤ t →
      Real.exp (a * t) * ‖P u‖ ≤ K * Real.exp (-α * t) * (‖u‖ + ‖v‖) ∧
      Real.exp (a * t) * ‖P v‖ ≤ K * Real.exp (-α * t) * (‖u‖ + ‖v‖) := by
    intro t ht
    obtain ⟨h1, h2⟩ := exp_apply_real_pair A hAu hAv t
    have hcomm := commute_exp_smul h.commute t
    have hPu : NormedSpace.exp (t • A) (P u) =
        Real.exp (a * t) • (Real.cos (b * t) • P u - Real.sin (b * t) • P v) := by
      have hc : NormedSpace.exp (t • A) (P u) = P (NormedSpace.exp (t • A) u) := by
        simpa [mul_apply_eq_comp] using DFunLike.congr_fun hcomm.eq u
      rw [hc, h1, map_smul, map_sub, map_smul, map_smul]
    have hPv : NormedSpace.exp (t • A) (P v) =
        Real.exp (a * t) • (Real.sin (b * t) • P u + Real.cos (b * t) • P v) := by
      have hc : NormedSpace.exp (t • A) (P v) = P (NormedSpace.exp (t • A) v) := by
        simpa [mul_apply_eq_comp] using DFunLike.congr_fun hcomm.eq v
      rw [hc, h2, map_smul, map_add, map_smul, map_smul]
    have hsc := Real.cos_sq_add_sin_sq (b * t)
    have hinv_u : Real.exp (a * t) • P u =
        Real.cos (b * t) • NormedSpace.exp (t • A) (P u) +
          Real.sin (b * t) • NormedSpace.exp (t • A) (P v) := by
      rw [hPu, hPv]
      have hlin : Real.cos (b * t) •
            (Real.exp (a * t) • (Real.cos (b * t) • P u - Real.sin (b * t) • P v)) +
            Real.sin (b * t) •
            (Real.exp (a * t) • (Real.sin (b * t) • P u + Real.cos (b * t) • P v)) =
          Real.exp (a * t) • ((Real.cos (b * t) ^ 2 + Real.sin (b * t) ^ 2) • P u) := by
        simp only [smul_sub, smul_add, smul_smul, sq]; module
      rw [hlin, hsc, one_smul]
    have hinv_v : Real.exp (a * t) • P v =
        -(Real.sin (b * t) • NormedSpace.exp (t • A) (P u)) +
          Real.cos (b * t) • NormedSpace.exp (t • A) (P v) := by
      rw [hPu, hPv]
      have hlin : -(Real.sin (b * t) •
            (Real.exp (a * t) • (Real.cos (b * t) • P u - Real.sin (b * t) • P v))) +
            Real.cos (b * t) •
            (Real.exp (a * t) • (Real.sin (b * t) • P u + Real.cos (b * t) • P v)) =
          Real.exp (a * t) • ((Real.cos (b * t) ^ 2 + Real.sin (b * t) ^ 2) • P v) := by
        simp only [smul_sub, smul_add, smul_smul, sq]; module
      rw [hlin, hsc, one_smul]
    have hbd_u := h.stable_bound ht u
    have hbd_v := h.stable_bound ht v
    have hcos_le : |Real.cos (b * t)| ≤ 1 := Real.abs_cos_le_one _
    have hsin_le : |Real.sin (b * t)| ≤ 1 := Real.abs_sin_le_one _
    constructor
    · have hn := congrArg norm hinv_u
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)] at hn
      rw [hn]
      calc ‖Real.cos (b * t) • NormedSpace.exp (t • A) (P u) +
              Real.sin (b * t) • NormedSpace.exp (t • A) (P v)‖
          ≤ |Real.cos (b * t)| * ‖NormedSpace.exp (t • A) (P u)‖ +
              |Real.sin (b * t)| * ‖NormedSpace.exp (t • A) (P v)‖ := by
            simpa [norm_smul, Real.norm_eq_abs] using norm_add_le
              (Real.cos (b * t) • NormedSpace.exp (t • A) (P u))
              (Real.sin (b * t) • NormedSpace.exp (t • A) (P v))
        _ ≤ 1 * (K * Real.exp (-α * t) * ‖u‖) + 1 * (K * Real.exp (-α * t) * ‖v‖) := by gcongr
        _ = K * Real.exp (-α * t) * (‖u‖ + ‖v‖) := by ring
    · have hn := congrArg norm hinv_v
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)] at hn
      rw [hn]
      calc ‖-(Real.sin (b * t) • NormedSpace.exp (t • A) (P u)) +
              Real.cos (b * t) • NormedSpace.exp (t • A) (P v)‖
          ≤ |Real.sin (b * t)| * ‖NormedSpace.exp (t • A) (P u)‖ +
              |Real.cos (b * t)| * ‖NormedSpace.exp (t • A) (P v)‖ := by
            simpa [norm_neg, norm_smul, Real.norm_eq_abs] using norm_add_le
              (-(Real.sin (b * t) • NormedSpace.exp (t • A) (P u)))
              (Real.cos (b * t) • NormedSpace.exp (t • A) (P v))
        _ ≤ 1 * (K * Real.exp (-α * t) * ‖u‖) + 1 * (K * Real.exp (-α * t) * ‖v‖) := by gcongr
        _ = K * Real.exp (-α * t) * (‖u‖ + ‖v‖) := by ring
  have hstep : ∀ w : Ef, w ≠ 0 →
      (∀ t : ℝ, 0 ≤ t → Real.exp (a * t) * ‖w‖ ≤ K * Real.exp (-α * t) * (‖u‖ + ‖v‖)) →
      a ≤ -α := by
    intro w hw hbd
    by_contra hlt
    push Not at hlt
    have hpos : 0 < a + α := by linarith
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hexp_bd : ∀ t : ℝ, 0 ≤ t → (1 + (a + α) * t) * ‖w‖ ≤ K * (‖u‖ + ‖v‖) := by
      intro t ht
      have h1 := mul_le_mul_of_nonneg_left (hbd t ht) (Real.exp_nonneg (α * t))
      have h2 : Real.exp ((a + α) * t) * ‖w‖ ≤ K * (‖u‖ + ‖v‖) := by
        calc Real.exp ((a + α) * t) * ‖w‖
            = Real.exp (α * t) * (Real.exp (a * t) * ‖w‖) := by
              rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
          _ ≤ Real.exp (α * t) * (K * Real.exp (-α * t) * (‖u‖ + ‖v‖)) := h1
          _ = K * (Real.exp (α * t) * Real.exp (-α * t)) * (‖u‖ + ‖v‖) := by ring
          _ = K * (‖u‖ + ‖v‖) := by rw [← Real.exp_add]; simp
      have h3 : 1 + (a + α) * t ≤ Real.exp ((a + α) * t) := by
        linarith [Real.add_one_le_exp ((a + α) * t)]
      exact (mul_le_mul_of_nonneg_right h3 hw_pos.le).trans h2
    let T : ℝ := max 0 ((K * (‖u‖ + ‖v‖) / ‖w‖) / (a + α))
    have hT := hexp_bd T (le_max_left _ _)
    have hT2 : K * (‖u‖ + ‖v‖) / ‖w‖ ≤ (a + α) * T := by
      linarith [(div_le_iff₀ hpos).mp (le_max_right 0 ((K * (‖u‖ + ‖v‖) / ‖w‖) / (a + α)))]
    have hT3 : K * (‖u‖ + ‖v‖) ≤ (a + α) * T * ‖w‖ := (div_le_iff₀ hw_pos).mp hT2
    nlinarith
  rcases hPne with hPu | hPv
  · exact hstep (P u) hPu (fun t ht ↦ (hrot t ht).1)
  · exact hstep (P v) hPv (fun t ht ↦ (hrot t ht).2)

/-- **Spectral gap from exponential dichotomy**: on a finite-dimensional real normed space, if
$(A, P)$ satisfies a linear exponential dichotomy with decay rate $\alpha > 0$, then every
complexified eigenvalue $z \in \sigma_{\mathbb{C}}(A)$ satisfies $|\mathrm{Re}(z)| \ge \alpha$. -/
theorem HasLinearExpDichotomy.hasSpectralGap [FiniteDimensional ℝ Ef]
    {A P : Ef →L[ℝ] Ef} {K α : ℝ} (h : HasLinearExpDichotomy A P K α) :
    HasSpectralGap A α := by
  refine ⟨h.rate_pos, fun z hz ↦ ?_, h.completeSpace⟩
  obtain ⟨u, v, huv_ne, hAu, hAv⟩ := exists_real_pair_of_mem_complexifiedSpectrum A hz
  by_cases hPne : P u ≠ 0 ∨ P v ≠ 0
  · have hre := le_neg_rate_of_dichotomy_real_pair h hAu hAv hPne
    rw [abs_of_nonpos (by linarith [h.rate_pos])]; linarith
  · push Not at hPne
    have hQne : (1 - P) u ≠ 0 ∨ (1 - P) v ≠ 0 := by
      rcases huv_ne with hu | hv
      · left; simpa [hPne.1] using hu
      · right; simpa [hPne.2] using hv
    have hAu' : (-A) u = (-z.re) • u - (-z.im) • v := by
      simp [hAu, sub_eq_add_neg]; abel
    have hAv' : (-A) v = (-z.im) • u + (-z.re) • v := by
      simp [hAv]; abel
    have hre := le_neg_rate_of_dichotomy_real_pair h.neg hAu' hAv' hQne
    rw [abs_of_nonneg (by linarith [h.rate_pos])]; linarith

end DichotomyAPI

end SpectralGapAndDichotomy

/-! ### Section 3: Non-degenerate positive and sharpness witnesses -/

section Witnesses

-- Non-degenerate positive witness: `A = -2 • id` on `ℝ` satisfies `HasLinearExpDichotomy A 1 1 2`
-- with spectral gap `2`, and `(t ↦ (Real.exp (-2 * t), t, 1))` solves the augmented fast--slow ODE
-- for `f(x, y, ε) = -2 * x`, `g(x, y, ε) = 1`.
example :
    let A : ℝ →L[ℝ] ℝ := (-2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
    HasLinearExpDichotomy A 1 1 2 ∧ HasSpectralGap A 2 ∧
    (∀ τ : ℝ, HasDerivAt (fun t : ℝ ↦ (Real.exp (-2 * t), t, (1 : ℝ)))
      (augmentedFastSlowField (fun x _ _ ↦ -2 * x) (fun _ _ _ ↦ (1 : ℝ))
        (Real.exp (-2 * τ), τ, 1)) τ) := by
  intro A
  have hdich : HasLinearExpDichotomy A 1 1 2 := by
    refine ⟨le_rfl, by norm_num, by simp [IsIdempotentElem], Commute.one_right A,
      ?_, ?_, inferInstance⟩
    · intro t _ v
      have hexp : NormedSpace.exp (t • A) = Real.exp (-2 * t) • (1 : ℝ →L[ℝ] ℝ) := by
        let +nondep : NormedAlgebra ℚ (ℝ →L[ℝ] ℝ) := .restrictScalars ℚ ℝ _
        have hsmul : t • A = algebraMap ℝ (ℝ →L[ℝ] ℝ) (-2 * t) := by
          ext; simp [A, Algebra.algebraMap_eq_smul_one]; ring
        rw [hsmul, ← NormedSpace.map_exp (algebraMap ℝ (ℝ →L[ℝ] ℝ))
          (continuous_algebraMap ℝ (ℝ →L[ℝ] ℝ)) (-2 * t), ← Real.exp_eq_exp_ℝ]
        ext; simp [Algebra.algebraMap_eq_smul_one]
      rw [hexp]
      simp [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    · intro t _ v
      simp only [one_apply_eq_self, sub_self, map_zero, norm_zero, one_mul]
      positivity
  refine ⟨hdich, hdich.hasSpectralGap, fun τ ↦ ?_⟩
  rw [hasDerivAt_augmentedFastSlowField_iff]
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-2 * t)) (-2 * Real.exp (-2 * τ)) τ := by
    have := (Real.hasDerivAt_exp (-2 * τ)).comp τ ((hasDerivAt_id τ).const_mul (-2 : ℝ))
    simpa [Function.comp_def, mul_comm] using this
  have h2 : HasDerivAt (fun t : ℝ ↦ t) (1 : ℝ) τ := hasDerivAt_id τ
  simpa using h1.prodMk h2

-- Sharpness check: when `0 ∈ complexifiedSpectrum A`, no linear exponential dichotomy can exist.
example : ¬ ∃ (P : ℝ →L[ℝ] ℝ) (K α : ℝ), HasLinearExpDichotomy (0 : ℝ →L[ℝ] ℝ) P K α := by
  rintro ⟨P, K, α, h⟩
  have h0 : (0 : ℂ) ∈ Dynamics.complexifiedSpectrum (0 : ℝ →L[ℝ] ℝ).toLinearMap :=
    Dynamics.mem_complexifiedSpectrum_of_smul (v := (1 : ℝ)) one_ne_zero (by simp)
  exact h.hasSpectralGap.zero_notMem_spectrum h0

end Witnesses

end PaperLib.Dynamics.Hyperbolic.SingularPerturbation
