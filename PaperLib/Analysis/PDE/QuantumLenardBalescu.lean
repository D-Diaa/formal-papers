/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Quantum and Classical Lenard–Balescu Collision Operator, Screening, and H-Theorem

Foundational formalization under standard Lean axioms of the quantum and classical
Lenard–Balescu collision operator on `EuclideanSpace ℝ (Fin d)` with dynamic dielectric screening
and unified quantum statistics parameter `σ ∈ ℝ` (specializing to Fermi–Dirac `σ = -1`,
Maxwell–Boltzmann `σ = 0`, and Bose–Einstein `σ = 1`).

## Main definitions

* `PaperLib.Analysis.PDE.binaryEnergyTransfer`: energy transfer `(‖p‖² - ‖p - k‖²) / 2` in a
  momentum exchange `p ↦ p - k`.
* `PaperLib.Analysis.PDE.binaryCollisionSet`: binary elastic collision manifold
  `{(p, p', k) : ‖p‖² + ‖p'‖² = ‖p - k‖² + ‖p' + k‖²}`.
* `PaperLib.Analysis.PDE.binarySwapParticles`, `PaperLib.Analysis.PDE.binaryTimeReverse`:
  particle-exchange and time-reversal involutions generating the Klein-4 collision symmetry group.
* `PaperLib.Analysis.PDE.quantumExchangeFactor`: unified quantum binary exchange factor
  `f(p₁) f(p₁') (1 + σ f(p)) (1 + σ f(p')) - f(p) f(p') (1 + σ f(p₁)) (1 + σ f(p₁'))`.
* `PaperLib.Analysis.PDE.lenardBalescuKernel`: dynamically screened transition kernel
  `‖Vhat k‖² / ‖ε k ω‖²`.
* `PaperLib.Analysis.PDE.IsLenardBalescuMeasure`: symmetric collision measure preserved by
  particle exchange and time reversal and supported almost everywhere on `binaryCollisionSet`.
* `PaperLib.Analysis.PDE.quantumLenardBalescuWeak`: weak quantum Lenard–Balescu collision pairing
  `⟨φ, Q_LB[f]⟩_μ`.
* `PaperLib.Analysis.PDE.quantumEntropyDeriv`: chemical-potential test function
  `log(f(p) / (1 + σ f(p)))`.
* `PaperLib.Analysis.PDE.quantumEquilibriumProfile`: unified Bose–Einstein, Fermi–Dirac, and
  Maxwell–Boltzmann statistical equilibrium profile `(exp(a + ⟪b, p⟫ + c ‖p‖²) - σ)⁻¹`.
* `PaperLib.Analysis.PDE.binaryRectMeasure`: explicit 4-point discrete symmetric binary collision
  measure on `(ℝ²)³`.

## Main results

* `PaperLib.Analysis.PDE.quantumLenardBalescuWeak_eq_symm`: four-fold Klein-4 weak symmetrization
  of the quantum Lenard–Balescu collision operator.
* `PaperLib.Analysis.PDE.quantumLenardBalescuWeak_const_eq_zero`,
  `PaperLib.Analysis.PDE.quantumLenardBalescuWeak_coord_eq_zero`,
  `PaperLib.Analysis.PDE.quantumLenardBalescuWeak_energy_eq_zero`: exact conservation of particle
  number (mass), momentum, and kinetic energy.
* `PaperLib.Analysis.PDE.quantumLenardBalescuWeak_entropyDeriv_nonpos`: quantum H-theorem showing
  nonpositive entropy-dissipation pairing for admissible distributions (`0 < f`, `0 < 1 + σ f`).
* `PaperLib.Analysis.PDE.quantumExchangeFactor_equilibrium_eq_zero`,
  `PaperLib.Analysis.PDE.quantumLenardBalescuWeak_equilibrium_eq_zero`: exact stationarity of
  Bose–Einstein, Fermi–Dirac, and Maxwell–Boltzmann equilibrium profiles.
* `PaperLib.Analysis.PDE.isLenardBalescuMeasure_binaryRectMeasure`,
  `PaperLib.Analysis.PDE.exists_strict_quantumLenardBalescu_dissipation`: discrete symmetric
  collision measure construction and strict non-equilibrium bosonic entropy dissipation under
  dynamic dielectric screening.

## References

* A. Lenard, *On Bogoliubov's kinetic equation for a spatially homogeneous plasma*, Ann. Physics
  **10** (1960), 390–400, doi:10.1016/0003-4916(60)90003-8.
* R. Balescu, *Irreversible processes in ionized gases*, Phys. Fluids **3** (1960), 52–63,
  doi:10.1063/1.1706002.
* C. Cercignani, *The Boltzmann Equation and Its Applications*, Applied Mathematical Sciences
  **67**, Springer, New York, 1988, doi:10.1007/978-1-4612-1039-9.
* E. H. Lieb and M. Loss, *Analysis*, 2nd ed., Graduate Studies in Mathematics **14**, American
  Mathematical Society, Providence, RI, 2001, doi:10.1090/gsm/014.

## Tags

Lenard–Balescu, kinetic theory, quantum Boltzmann, H-theorem, dynamic screening
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped InnerProductSpace RealInnerProductSpace

namespace PaperLib.Analysis.PDE

/-! ### Binary Elastic Collisions and Symmetries -/

section BinaryCollision

variable {d : ℕ}

/-- Energy transfer `ΔE(p, k) = (‖p‖² - ‖p - k‖²) / 2` in a momentum exchange `p ↦ p - k`. -/
def binaryEnergyTransfer (p k : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * (‖p‖ ^ 2 - ‖p - k‖ ^ 2)

/-- Evaluation formula for `binaryEnergyTransfer`. -/
theorem binaryEnergyTransfer_apply (p k : EuclideanSpace ℝ (Fin d)) :
    binaryEnergyTransfer p k = (1 / 2 : ℝ) * (‖p‖ ^ 2 - ‖p - k‖ ^ 2) :=
  by rfl

/-- Reversal identity `ΔE(p - k, -k) = -ΔE(p, k)`. -/
theorem binaryEnergyTransfer_sub_neg (p k : EuclideanSpace ℝ (Fin d)) :
    binaryEnergyTransfer (p - k) (-k) = -binaryEnergyTransfer p k := by
  simp only [binaryEnergyTransfer_apply, sub_neg_eq_add, sub_add_cancel]
  ring

/-- Binary elastic collision set `{(p, p', k) : ‖p‖² + ‖p'‖² = ‖p - k‖² + ‖p' + k‖²}`. -/
def binaryCollisionSet {d : ℕ} :
    Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  {q | ‖q.1‖ ^ 2 + ‖q.2.1‖ ^ 2 = ‖q.1 - q.2.2‖ ^ 2 + ‖q.2.1 + q.2.2‖ ^ 2}

/-- Membership characterization of `binaryCollisionSet`. -/
@[simp, grind =]
theorem mem_binaryCollisionSet_iff
    {q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)} :
    q ∈ binaryCollisionSet ↔
      ‖q.1‖ ^ 2 + ‖q.2.1‖ ^ 2 = ‖q.1 - q.2.2‖ ^ 2 + ‖q.2.1 + q.2.2‖ ^ 2 :=
  by rfl

/-- On `binaryCollisionSet`, exchanging particles reverses the energy transfer:
`ΔE(p', -k) = -ΔE(p, k)`. -/
theorem binaryEnergyTransfer_swap_of_mem {p p' k : EuclideanSpace ℝ (Fin d)}
    (hq : (p, p', k) ∈ binaryCollisionSet) :
    binaryEnergyTransfer p' (-k) = -binaryEnergyTransfer p k := by
  rw [mem_binaryCollisionSet_iff] at hq
  simp only [binaryEnergyTransfer_apply, sub_neg_eq_add]
  linarith

/-- Particle-exchange involution `(p, p', k) ↦ (p', p, -k)`. -/
def binarySwapParticles
    (q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  (q.2.1, q.1, -q.2.2)

/-- Time-reversal involution `(p, p', k) ↦ (p - k, p' + k, -k)`. -/
def binaryTimeReverse
    (q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  (q.1 - q.2.2, q.2.1 + q.2.2, -q.2.2)

/-- Evaluation of `binarySwapParticles` on a triple. -/
@[simp, grind =]
theorem binarySwapParticles_apply (p p' k : EuclideanSpace ℝ (Fin d)) :
    binarySwapParticles (p, p', k) = (p', p, -k) :=
  by rfl

/-- Evaluation of `binaryTimeReverse` on a triple. -/
@[simp, grind =]
theorem binaryTimeReverse_apply (p p' k : EuclideanSpace ℝ (Fin d)) :
    binaryTimeReverse (p, p', k) = (p - k, p' + k, -k) :=
  by rfl

/-- `binarySwapParticles` is an involution. -/
theorem binarySwapParticles_involutive {d : ℕ} :
    Function.Involutive (@binarySwapParticles d) := fun ⟨p, p', k⟩ ↦ by
  simp [binarySwapParticles_apply]

/-- `binaryTimeReverse` is an involution. -/
theorem binaryTimeReverse_involutive {d : ℕ} :
    Function.Involutive (@binaryTimeReverse d) := fun ⟨p, p', k⟩ ↦ by
  simp [binaryTimeReverse_apply]

/-- `binarySwapParticles` is measurable. -/
@[fun_prop]
theorem measurable_binarySwapParticles {d : ℕ} : Measurable (@binarySwapParticles d) := by
  unfold binarySwapParticles
  exact (measurable_fst.comp measurable_snd).prodMk
    (measurable_fst.prodMk (measurable_snd.comp measurable_snd).neg)

/-- `binaryTimeReverse` is measurable. -/
@[fun_prop]
theorem measurable_binaryTimeReverse {d : ℕ} : Measurable (@binaryTimeReverse d) := by
  unfold binaryTimeReverse
  exact (measurable_fst.sub (measurable_snd.comp measurable_snd)).prodMk
    (((measurable_fst.comp measurable_snd).add (measurable_snd.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd).neg)

/-- `binaryCollisionSet` is invariant under `binarySwapParticles`. -/
theorem binarySwapParticles_mem_binaryCollisionSet
    {q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hq : q ∈ binaryCollisionSet) :
    binarySwapParticles q ∈ binaryCollisionSet := by
  rcases q with ⟨p, p', k⟩
  rw [mem_binaryCollisionSet_iff] at hq ⊢
  simp only [binarySwapParticles_apply, sub_neg_eq_add, ← sub_eq_add_neg]
  linarith

/-- `binaryCollisionSet` is invariant under `binaryTimeReverse`. -/
theorem binaryTimeReverse_mem_binaryCollisionSet
    {q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hq : q ∈ binaryCollisionSet) :
    binaryTimeReverse q ∈ binaryCollisionSet := by
  rcases q with ⟨p, p', k⟩
  rw [mem_binaryCollisionSet_iff] at hq ⊢
  simp only [binaryTimeReverse_apply, sub_neg_eq_add, sub_add_cancel, add_neg_cancel_right]
  exact hq.symm

end BinaryCollision

/-! ### Quantum Exchange Factor and Screened Lenard–Balescu Kernel -/

section ExchangeAndKernel

variable {d : ℕ}

/-- Quantum binary exchange factor with statistics parameter `σ ∈ ℝ` (`σ = -1` Fermi–Dirac,
`σ = 0` Maxwell–Boltzmann, `σ = 1` Bose–Einstein):
`f(p₁) f(p₁') (1 + σ f(p)) (1 + σ f(p')) - f(p) f(p') (1 + σ f(p₁)) (1 + σ f(p₁'))`. -/
def quantumExchangeFactor (σ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (p p' p₁ p₁' : EuclideanSpace ℝ (Fin d)) : ℝ :=
  f p₁ * f p₁' * (1 + σ * f p) * (1 + σ * f p') -
    f p * f p' * (1 + σ * f p₁) * (1 + σ * f p₁')

/-- Evaluation formula for `quantumExchangeFactor`. -/
theorem quantumExchangeFactor_apply (σ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (p p' p₁ p₁' : EuclideanSpace ℝ (Fin d)) :
    quantumExchangeFactor σ f p p' p₁ p₁' =
      f p₁ * f p₁' * (1 + σ * f p) * (1 + σ * f p') -
        f p * f p' * (1 + σ * f p₁) * (1 + σ * f p₁') :=
  by rfl

/-- Classical specialization `σ = 0` reduces to the Boltzmann gain–loss difference
`f(p₁) f(p₁') - f(p) f(p')`. -/
@[simp]
theorem quantumExchangeFactor_zero (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (p p' p₁ p₁' : EuclideanSpace ℝ (Fin d)) :
    quantumExchangeFactor 0 f p p' p₁ p₁' = f p₁ * f p₁' - f p * f p' := by
  simp only [quantumExchangeFactor_apply]
  ring

/-- Symmetry of `quantumExchangeFactor` under swapping `(p, p')` and `(p₁, p₁')` simultaneously. -/
theorem quantumExchangeFactor_swapParticles (σ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (p p' p₁ p₁' : EuclideanSpace ℝ (Fin d)) :
    quantumExchangeFactor σ f p' p p₁' p₁ = quantumExchangeFactor σ f p p' p₁ p₁' := by
  simp only [quantumExchangeFactor_apply]
  ring

/-- Antisymmetry of `quantumExchangeFactor` under time reversal `(p, p') ↔ (p₁, p₁')`. -/
theorem quantumExchangeFactor_timeReverse (σ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (p p' p₁ p₁' : EuclideanSpace ℝ (Fin d)) :
    quantumExchangeFactor σ f p₁ p₁' p p' = -quantumExchangeFactor σ f p p' p₁ p₁' := by
  simp only [quantumExchangeFactor_apply]
  ring

/-- Screened Lenard–Balescu transition kernel `|V̂(k)|² / |ε(k, ω)|²`. -/
def lenardBalescuKernel (Vhat : EuclideanSpace ℝ (Fin d) → ℂ)
    (ε : EuclideanSpace ℝ (Fin d) → ℝ → ℂ) (k : EuclideanSpace ℝ (Fin d)) (ω : ℝ) : ℝ :=
  ‖Vhat k‖ ^ 2 / ‖ε k ω‖ ^ 2

/-- Evaluation formula for `lenardBalescuKernel`. -/
theorem lenardBalescuKernel_apply (Vhat : EuclideanSpace ℝ (Fin d) → ℂ)
    (ε : EuclideanSpace ℝ (Fin d) → ℝ → ℂ) (k : EuclideanSpace ℝ (Fin d)) (ω : ℝ) :
    lenardBalescuKernel Vhat ε k ω = ‖Vhat k‖ ^ 2 / ‖ε k ω‖ ^ 2 :=
  by rfl

/-- `lenardBalescuKernel` is everywhere nonnegative. -/
theorem lenardBalescuKernel_nonneg (Vhat : EuclideanSpace ℝ (Fin d) → ℂ)
    (ε : EuclideanSpace ℝ (Fin d) → ℝ → ℂ) (k : EuclideanSpace ℝ (Fin d)) (ω : ℝ) :
    0 ≤ lenardBalescuKernel Vhat ε k ω :=
  div_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Unscreened (`ε ≡ 1`) weak-coupling / Landau specialization:
`lenardBalescuKernel Vhat (fun _ _ ↦ 1) k ω = ‖Vhat k‖²`. -/
@[simp]
theorem lenardBalescuKernel_unscreened (Vhat : EuclideanSpace ℝ (Fin d) → ℂ)
    (k : EuclideanSpace ℝ (Fin d)) (ω : ℝ) :
    lenardBalescuKernel Vhat (fun _ _ ↦ (1 : ℂ)) k ω = ‖Vhat k‖ ^ 2 := by
  simp [lenardBalescuKernel_apply]

/-- Parity invariance of `lenardBalescuKernel` under `(k, ω) ↦ (-k, -ω)` when `‖Vhat‖` is even
and `‖ε(-k, -ω)‖ = ‖ε(k, ω)‖`. -/
theorem lenardBalescuKernel_neg {Vhat : EuclideanSpace ℝ (Fin d) → ℂ}
    {ε : EuclideanSpace ℝ (Fin d) → ℝ → ℂ}
    (hV : ∀ k, ‖Vhat (-k)‖ = ‖Vhat k‖) (hε : ∀ k ω, ‖ε (-k) (-ω)‖ = ‖ε k ω‖)
    (k : EuclideanSpace ℝ (Fin d)) (ω : ℝ) :
    lenardBalescuKernel Vhat ε (-k) (-ω) = lenardBalescuKernel Vhat ε k ω := by
  simp only [lenardBalescuKernel_apply, hV k, hε k ω]

end ExchangeAndKernel

/-! ### Weak Quantum Lenard–Balescu Operator, Conservation Laws, and Quantum H-Theorem -/

section WeakOperator

variable {d : ℕ}

/-- A measure `μ` on `(ℝ^d)³` (coordinates `(p, p', k)`) is a *symmetric Lenard–Balescu collision
measure* if it is preserved by particle exchange `binarySwapParticles` and time reversal
`binaryTimeReverse` and is supported almost everywhere on `binaryCollisionSet`. -/
structure IsLenardBalescuMeasure {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d))) : Prop where
  /-- Invariance under particle exchange `(p, p', k) ↦ (p', p, -k)`. -/
  mp_swap : MeasurePreserving (@binarySwapParticles d) μ μ
  /-- Invariance under time reversal `(p, p', k) ↦ (p - k, p' + k, -k)`. -/
  mp_rev : MeasurePreserving (@binaryTimeReverse d) μ μ
  /-- Almost everywhere support on the binary elastic collision manifold. -/
  ae_collision : ∀ᵐ q ∂μ, q ∈ binaryCollisionSet

/-- Weak quantum Lenard–Balescu collision pairing `⟨φ, Q_LB[f]⟩_μ` with statistics parameter `σ`,
interaction potential `Vhat`, and dynamic dielectric function `ε`. -/
def quantumLenardBalescuWeak
    (μ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d)))
    (σ : ℝ) (Vhat : EuclideanSpace ℝ (Fin d) → ℂ)
    (ε : EuclideanSpace ℝ (Fin d) → ℝ → ℂ)
    (f φ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ q, φ q.1 * lenardBalescuKernel Vhat ε q.2.2 (binaryEnergyTransfer q.1 q.2.2) *
    quantumExchangeFactor σ f q.1 q.2.1 (q.1 - q.2.2) (q.2.1 + q.2.2) ∂μ

/-- Evaluation formula for `quantumLenardBalescuWeak`. -/
theorem quantumLenardBalescuWeak_apply
    (μ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d)))
    (σ : ℝ) (Vhat : EuclideanSpace ℝ (Fin d) → ℂ)
    (ε : EuclideanSpace ℝ (Fin d) → ℝ → ℂ)
    (f φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    quantumLenardBalescuWeak μ σ Vhat ε f φ =
      ∫ q, φ q.1 * lenardBalescuKernel Vhat ε q.2.2 (binaryEnergyTransfer q.1 q.2.2) *
        quantumExchangeFactor σ f q.1 q.2.1 (q.1 - q.2.2) (q.2.1 + q.2.2) ∂μ :=
  by rfl

/-- `quantumLenardBalescuWeak` vanishes when the measure is zero. -/
@[simp]
theorem quantumLenardBalescuWeak_zero_measure (σ : ℝ) (Vhat : EuclideanSpace ℝ (Fin d) → ℂ)
    (ε : EuclideanSpace ℝ (Fin d) → ℝ → ℂ) (f φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    quantumLenardBalescuWeak (0 : Measure _) σ Vhat ε f φ = 0 := by
  simp [quantumLenardBalescuWeak_apply]

/-- `quantumLenardBalescuWeak` vanishes when the test function is zero. -/
@[simp]
theorem quantumLenardBalescuWeak_zero_test
    (μ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d)))
    (σ : ℝ) (Vhat : EuclideanSpace ℝ (Fin d) → ℂ)
    (ε : EuclideanSpace ℝ (Fin d) → ℝ → ℂ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    quantumLenardBalescuWeak μ σ Vhat ε f 0 = 0 := by
  simp [quantumLenardBalescuWeak_apply]

private lemma qlb_integrand_swap_ae
    {μ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d))}
    (hμ : IsLenardBalescuMeasure μ)
    {Vhat : EuclideanSpace ℝ (Fin d) → ℂ} {ε : EuclideanSpace ℝ (Fin d) → ℝ → ℂ}
    (hV : ∀ k, ‖Vhat (-k)‖ = ‖Vhat k‖) (hε : ∀ k ω, ‖ε (-k) (-ω)‖ = ‖ε k ω‖)
    (σ : ℝ) (f φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    (fun q ↦ (fun r ↦ φ r.1 * lenardBalescuKernel Vhat ε r.2.2 (binaryEnergyTransfer r.1 r.2.2) *
      quantumExchangeFactor σ f r.1 r.2.1 (r.1 - r.2.2) (r.2.1 + r.2.2))
      (binarySwapParticles q)) =ᵐ[μ]
      fun q ↦ φ q.2.1 * lenardBalescuKernel Vhat ε q.2.2 (binaryEnergyTransfer q.1 q.2.2) *
        quantumExchangeFactor σ f q.1 q.2.1 (q.1 - q.2.2) (q.2.1 + q.2.2) := by
  filter_upwards [hμ.ae_collision] with q hq
  rcases q with ⟨p, p', k⟩
  simp only [binarySwapParticles_apply, sub_neg_eq_add, ← sub_eq_add_neg,
    binaryEnergyTransfer_swap_of_mem hq, lenardBalescuKernel_neg hV hε]
  rw [quantumExchangeFactor_swapParticles]

private lemma qlb_integrand_rev_ae
    {μ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d))}
    {Vhat : EuclideanSpace ℝ (Fin d) → ℂ} {ε : EuclideanSpace ℝ (Fin d) → ℝ → ℂ}
    (hV : ∀ k, ‖Vhat (-k)‖ = ‖Vhat k‖) (hε : ∀ k ω, ‖ε (-k) (-ω)‖ = ‖ε k ω‖)
    (σ : ℝ) (f φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    (fun q ↦ (fun r ↦ φ r.1 * lenardBalescuKernel Vhat ε r.2.2 (binaryEnergyTransfer r.1 r.2.2) *
      quantumExchangeFactor σ f r.1 r.2.1 (r.1 - r.2.2) (r.2.1 + r.2.2))
      (binaryTimeReverse q)) =ᵐ[μ]
      fun q ↦ -(φ (q.1 - q.2.2) *
        lenardBalescuKernel Vhat ε q.2.2 (binaryEnergyTransfer q.1 q.2.2) *
        quantumExchangeFactor σ f q.1 q.2.1 (q.1 - q.2.2) (q.2.1 + q.2.2)) := by
  refine .of_forall fun ⟨p, p', k⟩ ↦ ?_
  simp only [binaryTimeReverse_apply, sub_neg_eq_add, sub_add_cancel, add_neg_cancel_right,
    binaryEnergyTransfer_sub_neg, lenardBalescuKernel_neg hV hε]
  rw [quantumExchangeFactor_timeReverse, mul_neg]

private lemma qlb_integrand_swap_rev_ae
    {μ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d))}
    (hμ : IsLenardBalescuMeasure μ)
    {Vhat : EuclideanSpace ℝ (Fin d) → ℂ} {ε : EuclideanSpace ℝ (Fin d) → ℝ → ℂ}
    (hV : ∀ k, ‖Vhat (-k)‖ = ‖Vhat k‖) (hε : ∀ k ω, ‖ε (-k) (-ω)‖ = ‖ε k ω‖)
    (σ : ℝ) (f φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    (fun q ↦ (fun r ↦ -(φ (r.1 - r.2.2) *
      lenardBalescuKernel Vhat ε r.2.2 (binaryEnergyTransfer r.1 r.2.2) *
      quantumExchangeFactor σ f r.1 r.2.1 (r.1 - r.2.2) (r.2.1 + r.2.2)))
      (binarySwapParticles q)) =ᵐ[μ]
      fun q ↦ -(φ (q.2.1 + q.2.2) *
        lenardBalescuKernel Vhat ε q.2.2 (binaryEnergyTransfer q.1 q.2.2) *
        quantumExchangeFactor σ f q.1 q.2.1 (q.1 - q.2.2) (q.2.1 + q.2.2)) := by
  filter_upwards [hμ.ae_collision] with q hq
  rcases q with ⟨p, p', k⟩
  simp only [binarySwapParticles_apply, sub_neg_eq_add, ← sub_eq_add_neg,
    binaryEnergyTransfer_swap_of_mem hq, lenardBalescuKernel_neg hV hε]
  rw [quantumExchangeFactor_swapParticles]

private def binarySwapEquiv {d : ℕ} :
    (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ≃ᵐ
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) where
  toFun := binarySwapParticles
  invFun := binarySwapParticles
  left_inv := binarySwapParticles_involutive
  right_inv := binarySwapParticles_involutive
  measurable_toFun := measurable_binarySwapParticles
  measurable_invFun := measurable_binarySwapParticles

private def binaryRevEquiv {d : ℕ} :
    (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ≃ᵐ
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) where
  toFun := binaryTimeReverse
  invFun := binaryTimeReverse
  left_inv := binaryTimeReverse_involutive
  right_inv := binaryTimeReverse_involutive
  measurable_toFun := measurable_binaryTimeReverse
  measurable_invFun := measurable_binaryTimeReverse

/-- **Four-fold weak symmetrization of the quantum Lenard–Balescu operator**:
for any symmetric Lenard–Balescu measure `μ` and parity-invariant `Vhat, ε`,
`⟨φ, Q_LB[f]⟩_μ = (1/4) ∫ (φ(p) + φ(p') - φ(p - k) - φ(p' + k)) B_LB(k, ΔE) J_σ[f] dμ`. -/
theorem quantumLenardBalescuWeak_eq_symm
    {μ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d))}
    (hμ : IsLenardBalescuMeasure μ)
    {Vhat : EuclideanSpace ℝ (Fin d) → ℂ} {ε : EuclideanSpace ℝ (Fin d) → ℝ → ℂ}
    (hV : ∀ k, ‖Vhat (-k)‖ = ‖Vhat k‖) (hε : ∀ k ω, ‖ε (-k) (-ω)‖ = ‖ε k ω‖)
    {σ : ℝ} {f φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hint : Integrable
      (fun q ↦ φ q.1 * lenardBalescuKernel Vhat ε q.2.2 (binaryEnergyTransfer q.1 q.2.2) *
        quantumExchangeFactor σ f q.1 q.2.1 (q.1 - q.2.2) (q.2.1 + q.2.2)) μ) :
    quantumLenardBalescuWeak μ σ Vhat ε f φ =
      (1 / 4 : ℝ) * ∫ q, (φ q.1 + φ q.2.1 - φ (q.1 - q.2.2) - φ (q.2.1 + q.2.2)) *
        lenardBalescuKernel Vhat ε q.2.2 (binaryEnergyTransfer q.1 q.2.2) *
        quantumExchangeFactor σ f q.1 q.2.1 (q.1 - q.2.2) (q.2.1 + q.2.2) ∂μ := by
  -- Step 1: express the four Klein-4 pullbacks of the weak integrand.
  let g₁ := fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) ↦
    φ q.1 * lenardBalescuKernel Vhat ε q.2.2 (binaryEnergyTransfer q.1 q.2.2) *
      quantumExchangeFactor σ f q.1 q.2.1 (q.1 - q.2.2) (q.2.1 + q.2.2)
  let g₂ := fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) ↦
    φ q.2.1 * lenardBalescuKernel Vhat ε q.2.2 (binaryEnergyTransfer q.1 q.2.2) *
      quantumExchangeFactor σ f q.1 q.2.1 (q.1 - q.2.2) (q.2.1 + q.2.2)
  let g₃ := fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) ↦
    -(φ (q.1 - q.2.2) * lenardBalescuKernel Vhat ε q.2.2 (binaryEnergyTransfer q.1 q.2.2) *
      quantumExchangeFactor σ f q.1 q.2.1 (q.1 - q.2.2) (q.2.1 + q.2.2))
  let g₄ := fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) ↦
    -(φ (q.2.1 + q.2.2) * lenardBalescuKernel Vhat ε q.2.2 (binaryEnergyTransfer q.1 q.2.2) *
      quantumExchangeFactor σ f q.1 q.2.1 (q.1 - q.2.2) (q.2.1 + q.2.2))
  have hmpS : MeasurePreserving (binarySwapEquiv (d := d)) μ μ := hμ.mp_swap
  have hmpT : MeasurePreserving (binaryRevEquiv (d := d)) μ μ := hμ.mp_rev
  have h_id : quantumLenardBalescuWeak μ σ Vhat ε f φ = ∫ q, g₁ q ∂μ := rfl
  have h_swap : quantumLenardBalescuWeak μ σ Vhat ε f φ = ∫ q, g₂ q ∂μ := by
    rw [h_id, ← hmpS.integral_comp' g₁]
    exact integral_congr_ae (qlb_integrand_swap_ae hμ hV hε σ f φ)
  have h_rev : quantumLenardBalescuWeak μ σ Vhat ε f φ = ∫ q, g₃ q ∂μ := by
    rw [h_id, ← hmpT.integral_comp' g₁]
    exact integral_congr_ae (qlb_integrand_rev_ae hV hε σ f φ)
  have h_swapRev : quantumLenardBalescuWeak μ σ Vhat ε f φ = ∫ q, g₄ q ∂μ := by
    rw [h_rev, ← hmpS.integral_comp' g₃]
    exact integral_congr_ae (qlb_integrand_swap_rev_ae hμ hV hε σ f φ)
  -- Step 2: transfer integrability along the measure-preserving involutions and average.
  have hint₁ : Integrable g₁ μ := hint
  have hint₂ : Integrable g₂ μ :=
    ((hmpS.integrable_comp_emb binarySwapEquiv.measurableEmbedding).mpr hint₁).congr
      (qlb_integrand_swap_ae hμ hV hε σ f φ)
  have hint₃ : Integrable g₃ μ :=
    ((hmpT.integrable_comp_emb binaryRevEquiv.measurableEmbedding).mpr hint₁).congr
      (qlb_integrand_rev_ae hV hε σ f φ)
  have hint₄ : Integrable g₄ μ :=
    ((hmpS.integrable_comp_emb binarySwapEquiv.measurableEmbedding).mpr hint₃).congr
      (qlb_integrand_swap_rev_ae hμ hV hε σ f φ)
  have hint₁₂ : Integrable (fun q ↦ g₁ q + g₂ q) μ := hint₁.add hint₂
  have hint₁₂₃ : Integrable (fun q ↦ g₁ q + g₂ q + g₃ q) μ := hint₁₂.add hint₃
  have hsum :
      4 * quantumLenardBalescuWeak μ σ Vhat ε f φ =
        ∫ q, (φ q.1 + φ q.2.1 - φ (q.1 - q.2.2) - φ (q.2.1 + q.2.2)) *
          lenardBalescuKernel Vhat ε q.2.2 (binaryEnergyTransfer q.1 q.2.2) *
          quantumExchangeFactor σ f q.1 q.2.1 (q.1 - q.2.2) (q.2.1 + q.2.2) ∂μ := by
    calc
      4 * quantumLenardBalescuWeak μ σ Vhat ε f φ
          = ((∫ q, g₁ q ∂μ) + (∫ q, g₂ q ∂μ)) + (∫ q, g₃ q ∂μ) + (∫ q, g₄ q ∂μ) := by
            rw [← h_id, ← h_swap, ← h_rev, ← h_swapRev]
            ring
      _ = ∫ q, (((g₁ q + g₂ q) + g₃ q) + g₄ q) ∂μ := by
            rw [← integral_add hint₁ hint₂, ← integral_add hint₁₂ hint₃,
              ← integral_add hint₁₂₃ hint₄]
      _ = ∫ q, (φ q.1 + φ q.2.1 - φ (q.1 - q.2.2) - φ (q.2.1 + q.2.2)) *
            lenardBalescuKernel Vhat ε q.2.2 (binaryEnergyTransfer q.1 q.2.2) *
            quantumExchangeFactor σ f q.1 q.2.1 (q.1 - q.2.2) (q.2.1 + q.2.2) ∂μ := by
            refine integral_congr_ae (.of_forall fun q ↦ ?_)
            dsimp only [g₁, g₂, g₃, g₄]
            ring
  linarith

/-- Collision-invariant conservation law for the quantum Lenard–Balescu operator. -/
theorem quantumLenardBalescuWeak_eq_zero_of_invariant
    {μ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d))}
    (hμ : IsLenardBalescuMeasure μ)
    {Vhat : EuclideanSpace ℝ (Fin d) → ℂ} {ε : EuclideanSpace ℝ (Fin d) → ℝ → ℂ}
    (hV : ∀ k, ‖Vhat (-k)‖ = ‖Vhat k‖) (hε : ∀ k ω, ‖ε (-k) (-ω)‖ = ‖ε k ω‖)
    {σ : ℝ} {f φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hint : Integrable
      (fun q ↦ φ q.1 * lenardBalescuKernel Vhat ε q.2.2 (binaryEnergyTransfer q.1 q.2.2) *
        quantumExchangeFactor σ f q.1 q.2.1 (q.1 - q.2.2) (q.2.1 + q.2.2)) μ)
    (hinv : ∀ q ∈ binaryCollisionSet, φ q.1 + φ q.2.1 = φ (q.1 - q.2.2) + φ (q.2.1 + q.2.2)) :
    quantumLenardBalescuWeak μ σ Vhat ε f φ = 0 := by
  rw [quantumLenardBalescuWeak_eq_symm hμ hV hε hint]
  have hzero :
      (fun q ↦ (φ q.1 + φ q.2.1 - φ (q.1 - q.2.2) - φ (q.2.1 + q.2.2)) *
        lenardBalescuKernel Vhat ε q.2.2 (binaryEnergyTransfer q.1 q.2.2) *
        quantumExchangeFactor σ f q.1 q.2.1 (q.1 - q.2.2) (q.2.1 + q.2.2)) =ᵐ[μ]
      fun _ ↦ (0 : ℝ) := by
    filter_upwards [hμ.ae_collision] with q hq
    have hdiff : φ q.1 + φ q.2.1 - φ (q.1 - q.2.2) - φ (q.2.1 + q.2.2) = 0 := by
      linarith [hinv q hq]
    rw [hdiff, zero_mul, zero_mul]
  rw [integral_congr_ae hzero, integral_zero, mul_zero]

/-- **Conservation of particle number (mass)** for the quantum Lenard–Balescu operator. -/
theorem quantumLenardBalescuWeak_const_eq_zero
    {μ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d))}
    (hμ : IsLenardBalescuMeasure μ)
    {Vhat : EuclideanSpace ℝ (Fin d) → ℂ} {ε : EuclideanSpace ℝ (Fin d) → ℝ → ℂ}
    (hV : ∀ k, ‖Vhat (-k)‖ = ‖Vhat k‖) (hε : ∀ k ω, ‖ε (-k) (-ω)‖ = ‖ε k ω‖)
    {σ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (c : ℝ)
    (hint : Integrable
      (fun q ↦ c * lenardBalescuKernel Vhat ε q.2.2 (binaryEnergyTransfer q.1 q.2.2) *
        quantumExchangeFactor σ f q.1 q.2.1 (q.1 - q.2.2) (q.2.1 + q.2.2)) μ) :
    quantumLenardBalescuWeak μ σ Vhat ε f (fun _ ↦ c) = 0 :=
  quantumLenardBalescuWeak_eq_zero_of_invariant hμ hV hε hint fun _ _ ↦ rfl

/-- **Conservation of momentum** for the quantum Lenard–Balescu operator. -/
theorem quantumLenardBalescuWeak_coord_eq_zero
    {μ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d))}
    (hμ : IsLenardBalescuMeasure μ)
    {Vhat : EuclideanSpace ℝ (Fin d) → ℂ} {ε : EuclideanSpace ℝ (Fin d) → ℝ → ℂ}
    (hV : ∀ k, ‖Vhat (-k)‖ = ‖Vhat k‖) (hε : ∀ k ω, ‖ε (-k) (-ω)‖ = ‖ε k ω‖)
    {σ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (j : Fin d)
    (hint : Integrable
      (fun q ↦ q.1 j * lenardBalescuKernel Vhat ε q.2.2 (binaryEnergyTransfer q.1 q.2.2) *
        quantumExchangeFactor σ f q.1 q.2.1 (q.1 - q.2.2) (q.2.1 + q.2.2)) μ) :
    quantumLenardBalescuWeak μ σ Vhat ε f (fun p ↦ p j) = 0 :=
  quantumLenardBalescuWeak_eq_zero_of_invariant hμ hV hε hint fun q _ ↦ by
    simp only [PiLp.sub_apply, PiLp.add_apply]
    ring

/-- **Conservation of kinetic energy** for the quantum Lenard–Balescu operator. -/
theorem quantumLenardBalescuWeak_energy_eq_zero
    {μ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d))}
    (hμ : IsLenardBalescuMeasure μ)
    {Vhat : EuclideanSpace ℝ (Fin d) → ℂ} {ε : EuclideanSpace ℝ (Fin d) → ℝ → ℂ}
    (hV : ∀ k, ‖Vhat (-k)‖ = ‖Vhat k‖) (hε : ∀ k ω, ‖ε (-k) (-ω)‖ = ‖ε k ω‖)
    {σ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hint : Integrable
      (fun q ↦ ‖q.1‖ ^ 2 * lenardBalescuKernel Vhat ε q.2.2 (binaryEnergyTransfer q.1 q.2.2) *
        quantumExchangeFactor σ f q.1 q.2.1 (q.1 - q.2.2) (q.2.1 + q.2.2)) μ) :
    quantumLenardBalescuWeak μ σ Vhat ε f (fun p ↦ ‖p‖ ^ 2) = 0 :=
  quantumLenardBalescuWeak_eq_zero_of_invariant hμ hV hε hint fun _ hq ↦ hq

/-- Quantum entropy derivative (chemical potential test function) `log(f(p) / (1 + σ f(p)))`. -/
def quantumEntropyDeriv (σ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (p : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.log (f p / (1 + σ * f p))

/-- Evaluation formula for `quantumEntropyDeriv`. -/
theorem quantumEntropyDeriv_apply (σ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (p : EuclideanSpace ℝ (Fin d)) :
    quantumEntropyDeriv σ f p = Real.log (f p / (1 + σ * f p)) :=
  by rfl

private lemma mul_log_sub_nonpos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (Real.log b - Real.log a) * (a - b) ≤ 0 := by
  rcases le_total a b with hab | hba
  · exact mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr (Real.log_le_log ha hab)) (sub_nonpos.mpr hab)
  · exact mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (Real.log_le_log hb hba)) (sub_nonneg.mpr hba)

private lemma quantumEntropyDeriv_combo_eq {σ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_pos : ∀ p, 0 < f p) (hf_adm : ∀ p, 0 < 1 + σ * f p)
    (p p' p₁ p₁' : EuclideanSpace ℝ (Fin d)) :
    quantumEntropyDeriv σ f p + quantumEntropyDeriv σ f p' -
      quantumEntropyDeriv σ f p₁ - quantumEntropyDeriv σ f p₁' =
      Real.log (f p * f p' * (1 + σ * f p₁) * (1 + σ * f p₁')) -
        Real.log (f p₁ * f p₁' * (1 + σ * f p) * (1 + σ * f p')) := by
  simp only [quantumEntropyDeriv_apply]
  have hdiv : ∀ x, Real.log (f x / (1 + σ * f x)) = Real.log (f x) - Real.log (1 + σ * f x) :=
    fun x ↦ Real.log_div (hf_pos x).ne' (hf_adm x).ne'
  rw [hdiv p, hdiv p', hdiv p₁, hdiv p₁',
    Real.log_mul (mul_ne_zero (mul_ne_zero (hf_pos p).ne' (hf_pos p').ne') (hf_adm p₁).ne')
      (hf_adm p₁').ne',
    Real.log_mul (mul_ne_zero (hf_pos p).ne' (hf_pos p').ne') (hf_adm p₁).ne',
    Real.log_mul (hf_pos p).ne' (hf_pos p').ne',
    Real.log_mul (mul_ne_zero (mul_ne_zero (hf_pos p₁).ne' (hf_pos p₁').ne') (hf_adm p).ne')
      (hf_adm p').ne',
    Real.log_mul (mul_ne_zero (hf_pos p₁).ne' (hf_pos p₁').ne') (hf_adm p).ne',
    Real.log_mul (hf_pos p₁).ne' (hf_pos p₁').ne']
  ring

/-- **Quantum H-theorem for the Lenard–Balescu operator**: for every admissible distribution `f`
(`0 < f` and `0 < 1 + σ * f`), the entropy-dissipation pairing
`⟨log(f / (1 + σ f)), Q_LB[f]⟩_μ` is nonpositive (so quantum entropy is nondecreasing). -/
theorem quantumLenardBalescuWeak_entropyDeriv_nonpos
    {μ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d))}
    (hμ : IsLenardBalescuMeasure μ)
    {Vhat : EuclideanSpace ℝ (Fin d) → ℂ} {ε : EuclideanSpace ℝ (Fin d) → ℝ → ℂ}
    (hV : ∀ k, ‖Vhat (-k)‖ = ‖Vhat k‖) (hε : ∀ k ω, ‖ε (-k) (-ω)‖ = ‖ε k ω‖)
    {σ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_pos : ∀ p, 0 < f p) (hf_adm : ∀ p, 0 < 1 + σ * f p)
    (hint : Integrable
      (fun q ↦ quantumEntropyDeriv σ f q.1 *
        lenardBalescuKernel Vhat ε q.2.2 (binaryEnergyTransfer q.1 q.2.2) *
        quantumExchangeFactor σ f q.1 q.2.1 (q.1 - q.2.2) (q.2.1 + q.2.2)) μ) :
    quantumLenardBalescuWeak μ σ Vhat ε f (quantumEntropyDeriv σ f) ≤ 0 := by
  rw [quantumLenardBalescuWeak_eq_symm hμ hV hε hint]
  refine mul_nonpos_of_nonneg_of_nonpos (by norm_num) (integral_nonpos fun q ↦ ?_)
  rw [quantumEntropyDeriv_combo_eq hf_pos hf_adm, quantumExchangeFactor_apply]
  set a := f (q.1 - q.2.2) * f (q.2.1 + q.2.2) * (1 + σ * f q.1) * (1 + σ * f q.2.1)
  set b := f q.1 * f q.2.1 * (1 + σ * f (q.1 - q.2.2)) * (1 + σ * f (q.2.1 + q.2.2))
  have ha : 0 < a :=
    mul_pos (mul_pos (mul_pos (hf_pos _) (hf_pos _)) (hf_adm _)) (hf_adm _)
  have hb : 0 < b :=
    mul_pos (mul_pos (mul_pos (hf_pos _) (hf_pos _)) (hf_adm _)) (hf_adm _)
  have hprod : (Real.log b - Real.log a) *
      lenardBalescuKernel Vhat ε q.2.2 (binaryEnergyTransfer q.1 q.2.2) * (a - b) =
      lenardBalescuKernel Vhat ε q.2.2 (binaryEnergyTransfer q.1 q.2.2) *
        ((Real.log b - Real.log a) * (a - b)) := by ring
  rw [hprod]
  exact mul_nonpos_of_nonneg_of_nonpos (lenardBalescuKernel_nonneg _ _ _ _)
    (mul_log_sub_nonpos ha hb)

end WeakOperator

/-! ### Unified Quantum Statistical Equilibria -/

section QuantumEquilibria

variable {d : ℕ}

/-- Unified quantum statistical equilibrium profile
`f(p) = (exp(a + ⟪b, p⟫ + c * ‖p‖²) - σ)⁻¹`, specializing to Maxwell–Boltzmann (`σ = 0`),
Bose–Einstein (`σ = 1`), and Fermi–Dirac (`σ = -1`). -/
def quantumEquilibriumProfile (σ a : ℝ) (b : EuclideanSpace ℝ (Fin d)) (c : ℝ)
    (p : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (Real.exp (a + ⟪b, p⟫_ℝ + c * ‖p‖ ^ 2) - σ)⁻¹

/-- Evaluation formula for `quantumEquilibriumProfile`. -/
theorem quantumEquilibriumProfile_apply (σ a : ℝ) (b : EuclideanSpace ℝ (Fin d)) (c : ℝ)
    (p : EuclideanSpace ℝ (Fin d)) :
    quantumEquilibriumProfile σ a b c p =
      (Real.exp (a + ⟪b, p⟫_ℝ + c * ‖p‖ ^ 2) - σ)⁻¹ :=
  by rfl

/-- Positivity of `quantumEquilibriumProfile` when `σ < exp(a + ⟪b, p⟫ + c * ‖p‖²)`. -/
theorem quantumEquilibriumProfile_pos {σ a c : ℝ} {b p : EuclideanSpace ℝ (Fin d)}
    (hden : σ < Real.exp (a + ⟪b, p⟫_ℝ + c * ‖p‖ ^ 2)) :
    0 < quantumEquilibriumProfile σ a b c p :=
  inv_pos.mpr (sub_pos.mpr hden)

/-- Admissibility identity `1 + σ * f(p) = exp(a + ⟪b, p⟫ + c * ‖p‖²) * f(p)` for
`quantumEquilibriumProfile`. -/
theorem one_add_mul_quantumEquilibriumProfile {σ a c : ℝ} {b p : EuclideanSpace ℝ (Fin d)}
    (hden : Real.exp (a + ⟪b, p⟫_ℝ + c * ‖p‖ ^ 2) - σ ≠ 0) :
    1 + σ * quantumEquilibriumProfile σ a b c p =
      Real.exp (a + ⟪b, p⟫_ℝ + c * ‖p‖ ^ 2) * quantumEquilibriumProfile σ a b c p := by
  simp only [quantumEquilibriumProfile_apply]
  field_simp [hden]
  ring

/-- On every elastic binary collision `(p, p', k) ∈ binaryCollisionSet`, the quantum exchange
factor vanishes identically at every quantum equilibrium profile (Bose–Einstein, Fermi–Dirac,
or Maxwell–Boltzmann). -/
theorem quantumExchangeFactor_equilibrium_eq_zero {σ a c : ℝ} {b : EuclideanSpace ℝ (Fin d)}
    {p p' k : EuclideanSpace ℝ (Fin d)} (hq : (p, p', k) ∈ binaryCollisionSet)
    (hden : ∀ x, Real.exp (a + ⟪b, x⟫_ℝ + c * ‖x‖ ^ 2) - σ ≠ 0) :
    quantumExchangeFactor σ (quantumEquilibriumProfile σ a b c) p p' (p - k) (p' + k) = 0 := by
  rw [quantumExchangeFactor_apply,
    one_add_mul_quantumEquilibriumProfile (hden p),
    one_add_mul_quantumEquilibriumProfile (hden p'),
    one_add_mul_quantumEquilibriumProfile (hden (p - k)),
    one_add_mul_quantumEquilibriumProfile (hden (p' + k))]
  have hexp :
      Real.exp (a + ⟪b, p⟫_ℝ + c * ‖p‖ ^ 2) * Real.exp (a + ⟪b, p'⟫_ℝ + c * ‖p'‖ ^ 2) =
        Real.exp (a + ⟪b, p - k⟫_ℝ + c * ‖p - k‖ ^ 2) *
          Real.exp (a + ⟪b, p' + k⟫_ℝ + c * ‖p' + k‖ ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    have hmom : ⟪b, p - k⟫_ℝ + ⟪b, p' + k⟫_ℝ = ⟪b, p⟫_ℝ + ⟪b, p'⟫_ℝ := by
      rw [inner_sub_right, inner_add_right]
      ring
    rw [mem_binaryCollisionSet_iff] at hq
    have hc : c * (‖p‖ ^ 2 + ‖p'‖ ^ 2) = c * (‖p - k‖ ^ 2 + ‖p' + k‖ ^ 2) := congrArg (c * ·) hq
    linarith
  have hrearr :
      quantumEquilibriumProfile σ a b c (p - k) * quantumEquilibriumProfile σ a b c (p' + k) *
          (Real.exp (a + ⟪b, p⟫_ℝ + c * ‖p‖ ^ 2) * quantumEquilibriumProfile σ a b c p) *
          (Real.exp (a + ⟪b, p'⟫_ℝ + c * ‖p'‖ ^ 2) * quantumEquilibriumProfile σ a b c p') -
        quantumEquilibriumProfile σ a b c p * quantumEquilibriumProfile σ a b c p' *
          (Real.exp (a + ⟪b, p - k⟫_ℝ + c * ‖p - k‖ ^ 2) *
            quantumEquilibriumProfile σ a b c (p - k)) *
          (Real.exp (a + ⟪b, p' + k⟫_ℝ + c * ‖p' + k‖ ^ 2) *
            quantumEquilibriumProfile σ a b c (p' + k)) =
        quantumEquilibriumProfile σ a b c p * quantumEquilibriumProfile σ a b c p' *
          quantumEquilibriumProfile σ a b c (p - k) * quantumEquilibriumProfile σ a b c (p' + k) *
          (Real.exp (a + ⟪b, p⟫_ℝ + c * ‖p‖ ^ 2) * Real.exp (a + ⟪b, p'⟫_ℝ + c * ‖p'‖ ^ 2) -
            Real.exp (a + ⟪b, p - k⟫_ℝ + c * ‖p - k‖ ^ 2) *
              Real.exp (a + ⟪b, p' + k⟫_ℝ + c * ‖p' + k‖ ^ 2)) := by ring
  rw [hrearr, hexp, sub_self, mul_zero]

/-- **Stationarity of quantum statistical equilibria**: Bose–Einstein, Fermi–Dirac, and
Maxwell–Boltzmann profiles annihilate `quantumLenardBalescuWeak` for every test function `φ`. -/
theorem quantumLenardBalescuWeak_equilibrium_eq_zero
    {μ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d))}
    (hμ : IsLenardBalescuMeasure μ)
    (σ a c : ℝ) (b : EuclideanSpace ℝ (Fin d))
    (hden : ∀ x, Real.exp (a + ⟪b, x⟫_ℝ + c * ‖x‖ ^ 2) - σ ≠ 0)
    (Vhat : EuclideanSpace ℝ (Fin d) → ℂ) (ε : EuclideanSpace ℝ (Fin d) → ℝ → ℂ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    quantumLenardBalescuWeak μ σ Vhat ε (quantumEquilibriumProfile σ a b c) φ = 0 := by
  rw [quantumLenardBalescuWeak_apply]
  have hzero :
      (fun q ↦ φ q.1 * lenardBalescuKernel Vhat ε q.2.2 (binaryEnergyTransfer q.1 q.2.2) *
        quantumExchangeFactor σ (quantumEquilibriumProfile σ a b c)
          q.1 q.2.1 (q.1 - q.2.2) (q.2.1 + q.2.2)) =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hμ.ae_collision] with q hq
    rw [quantumExchangeFactor_equilibrium_eq_zero hq hden, mul_zero]
  rw [integral_congr_ae hzero, integral_zero]

end QuantumEquilibria

/-! ### Discrete Symmetric Collision Measure and Strict Entropy Dissipation -/

section DiscreteExamples

private def qlbE1 : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, 0]

private def qlbE2 : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![0, 1]

private lemma norm_sq_qlbE1 : ‖qlbE1‖ ^ 2 = 1 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [qlbE1, Fin.sum_univ_two]

private lemma norm_sq_qlbE2 : ‖qlbE2‖ ^ 2 = 1 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [qlbE2, Fin.sum_univ_two]

private lemma rect_neg_add_sub (u v : EuclideanSpace ℝ (Fin 2)) : -u + (u - v) = -v := by abel

private lemma rect_neg_sub_sub (u v : EuclideanSpace ℝ (Fin 2)) : -u - (v - u) = -v := by abel

private lemma rect_add_sub_cancel (u v : EuclideanSpace ℝ (Fin 2)) : u + (v - u) = v := by abel

private lemma qlb_base_mem :
    (qlbE1, -qlbE1, qlbE1 - qlbE2) ∈ binaryCollisionSet := by
  rw [mem_binaryCollisionSet_iff, sub_sub_cancel, rect_neg_add_sub, norm_neg, norm_neg,
    norm_sq_qlbE1, norm_sq_qlbE2]

/-- Explicit 4-point discrete symmetric binary collision measure on `(ℝ²)³`, formed as the Klein-4
orbit of `(e₁, -e₁, e₁ - e₂)` under particle exchange and time reversal. -/
def binaryRectMeasure :
    Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
  Measure.dirac (qlbE1, -qlbE1, qlbE1 - qlbE2) +
  Measure.dirac (-qlbE1, qlbE1, qlbE2 - qlbE1) +
  Measure.dirac (qlbE2, -qlbE2, qlbE2 - qlbE1) +
  Measure.dirac (-qlbE2, qlbE2, qlbE1 - qlbE2)

private lemma binaryRect_map_swap :
    Measure.map (@binarySwapParticles 2) binaryRectMeasure = binaryRectMeasure := by
  have hm : Measurable (@binarySwapParticles 2) := measurable_binarySwapParticles
  simp only [binaryRectMeasure, Measure.map_add _ _ hm, Measure.map_dirac,
    binarySwapParticles_apply, neg_sub]
  abel

private lemma binaryRect_map_rev :
    Measure.map (@binaryTimeReverse 2) binaryRectMeasure = binaryRectMeasure := by
  have hm : Measurable (@binaryTimeReverse 2) := measurable_binaryTimeReverse
  simp only [binaryRectMeasure, Measure.map_add _ _ hm, Measure.map_dirac,
    binaryTimeReverse_apply, neg_sub, sub_sub_cancel, rect_neg_add_sub, rect_neg_sub_sub,
    rect_add_sub_cancel]
  abel

/-- `binaryRectMeasure` is a symmetric Lenard–Balescu collision measure. -/
theorem isLenardBalescuMeasure_binaryRectMeasure :
    IsLenardBalescuMeasure binaryRectMeasure := by
  refine ⟨⟨measurable_binarySwapParticles, binaryRect_map_swap⟩,
    ⟨measurable_binaryTimeReverse, binaryRect_map_rev⟩, ?_⟩
  have h1 := qlb_base_mem
  have h2 : (-qlbE1, qlbE1, qlbE2 - qlbE1) ∈ binaryCollisionSet := by
    simpa [binarySwapParticles_apply, neg_sub] using
      binarySwapParticles_mem_binaryCollisionSet h1
  have h3 : (qlbE2, -qlbE2, qlbE2 - qlbE1) ∈ binaryCollisionSet := by
    simpa [binaryTimeReverse_apply, neg_sub, sub_sub_cancel, rect_neg_add_sub] using
      binaryTimeReverse_mem_binaryCollisionSet h1
  have h4 : (-qlbE2, qlbE2, qlbE1 - qlbE2) ∈ binaryCollisionSet := by
    simpa [binarySwapParticles_apply, neg_sub] using
      binarySwapParticles_mem_binaryCollisionSet h3
  have hdirac : ∀ {a : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ×
      EuclideanSpace ℝ (Fin 2)},
      a ∈ binaryCollisionSet → ∀ᵐ q ∂Measure.dirac a, q ∈ binaryCollisionSet :=
    fun {a} ha ↦ by rw [ae_iff, Measure.dirac_apply, Set.indicator_of_notMem (not_not.mpr ha)]
  simp only [binaryRectMeasure, ae_add_measure_iff]
  exact ⟨⟨⟨hdirac h1, hdirac h2⟩, hdirac h3⟩, hdirac h4⟩

private lemma integral_binaryRectMeasure (g : EuclideanSpace ℝ (Fin 2) ×
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ) :
    ∫ q, g q ∂binaryRectMeasure =
      g (qlbE1, -qlbE1, qlbE1 - qlbE2) +
      g (-qlbE1, qlbE1, qlbE2 - qlbE1) +
      g (qlbE2, -qlbE2, qlbE2 - qlbE1) +
      g (-qlbE2, qlbE2, qlbE1 - qlbE2) := by
  have hd : ∀ x, Integrable g (Measure.dirac x) := fun _ ↦ integrable_dirac (by simp)
  have ha : ∀ {μ ν : Measure _}, Integrable g μ → Integrable g ν →
      ∫ q, g q ∂(μ + ν) = (∫ q, g q ∂μ) + (∫ q, g q ∂ν) :=
    fun hμ hν ↦ integral_add_measure hμ hν
  simp only [binaryRectMeasure]
  repeat rw [ha (by simp [hd]) (by simp [hd])]
  simp [integral_dirac]

/-- Strict non-equilibrium quantum entropy-dissipation theorem: for bosonic statistics `σ = 1`
on `binaryRectMeasure`, there exist a parity-invariant potential `Vhat`, a parity-invariant dynamic
dielectric function `ε`, and an admissible non-equilibrium profile `f` with strictly negative
`quantumLenardBalescuWeak` (strictly positive entropy production), while the Bose–Einstein
equilibrium `(exp(1 + ‖p‖²) - 1)⁻¹` gives exact zero against `quantumEntropyDeriv 1 f`. -/
theorem exists_strict_quantumLenardBalescu_dissipation :
    ∃ (Vhat : EuclideanSpace ℝ (Fin 2) → ℂ) (ε : EuclideanSpace ℝ (Fin 2) → ℝ → ℂ)
      (f : EuclideanSpace ℝ (Fin 2) → ℝ),
      (∀ k, ‖Vhat (-k)‖ = ‖Vhat k‖) ∧
      (∀ k ω, ‖ε (-k) (-ω)‖ = ‖ε k ω‖) ∧
      (∀ p, 0 < f p ∧ 0 < 1 + f p) ∧
      quantumLenardBalescuWeak binaryRectMeasure 1 Vhat ε f (quantumEntropyDeriv 1 f) < 0 ∧
      quantumLenardBalescuWeak binaryRectMeasure 1 Vhat ε
        (quantumEquilibriumProfile 1 1 0 1) (quantumEntropyDeriv 1 f) = 0 := by
  let Vhat : EuclideanSpace ℝ (Fin 2) → ℂ := fun _ ↦ 1
  let ε : EuclideanSpace ℝ (Fin 2) → ℝ → ℂ := fun _ ω ↦ 1 + (ω : ℂ) * Complex.I
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ if p 0 = 0 then 2 else 1
  have hV : ∀ k, ‖Vhat (-k)‖ = ‖Vhat k‖ := fun _ ↦ rfl
  have hε : ∀ k ω, ‖ε (-k) (-ω)‖ = ‖ε k ω‖ := fun _ ω ↦ by
    have hconj : starRingEnd ℂ (ε 0 ω) = ε 0 (-ω) := by
      simp [ε, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    dsimp only [ε] at hconj ⊢
    rw [← hconj, Complex.norm_conj]
  have hf_adm : ∀ p, 0 < f p ∧ 0 < 1 + f p := fun p ↦ by
    dsimp only [f]
    split_ifs <;> norm_num
  have hfe1 : f qlbE1 = 1 := by simp [f, qlbE1]
  have hfne1 : f (-qlbE1) = 1 := by simp [f, qlbE1]
  have hfe2 : f qlbE2 = 2 := by simp [f, qlbE2]
  have hfne2 : f (-qlbE2) = 2 := by simp [f, qlbE2]
  have hE0 : ∀ p k : EuclideanSpace ℝ (Fin 2), ‖p‖ ^ 2 = 1 → ‖p - k‖ ^ 2 = 1 →
      binaryEnergyTransfer p k = 0 := fun p k hp hpk ↦ by
    rw [binaryEnergyTransfer_apply, hp, hpk, sub_self, mul_zero]
  refine ⟨Vhat, ε, f, hV, hε, hf_adm, ?_, ?_⟩
  · rw [quantumLenardBalescuWeak_apply, integral_binaryRectMeasure]
    have hET1 : binaryEnergyTransfer qlbE1 (qlbE1 - qlbE2) = 0 :=
      hE0 _ _ norm_sq_qlbE1 (by rw [sub_sub_cancel, norm_sq_qlbE2])
    have hET2 : binaryEnergyTransfer (-qlbE1) (qlbE2 - qlbE1) = 0 :=
      hE0 _ _ (by rw [norm_neg, norm_sq_qlbE1]) (by rw [rect_neg_sub_sub, norm_neg, norm_sq_qlbE2])
    have hET3 : binaryEnergyTransfer qlbE2 (qlbE2 - qlbE1) = 0 :=
      hE0 _ _ norm_sq_qlbE2 (by rw [sub_sub_cancel, norm_sq_qlbE1])
    have hET4 : binaryEnergyTransfer (-qlbE2) (qlbE1 - qlbE2) = 0 :=
      hE0 _ _ (by rw [norm_neg, norm_sq_qlbE2]) (by rw [rect_neg_sub_sub, norm_neg, norm_sq_qlbE1])
    simp only [sub_sub_cancel, rect_neg_add_sub, rect_neg_sub_sub, rect_add_sub_cancel,
      hET1, hET2, hET3, hET4, lenardBalescuKernel_apply, Vhat, ε, Complex.ofReal_zero, zero_mul,
      add_zero, norm_one, one_pow, div_one, quantumEntropyDeriv_apply, quantumExchangeFactor_apply,
      hfe1, hfne1, hfe2, hfne2]
    have hlog : Real.log ((1 : ℝ) / (1 + 1 * 1)) < Real.log ((2 : ℝ) / (1 + 1 * 2)) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    linarith
  · refine quantumLenardBalescuWeak_equilibrium_eq_zero isLenardBalescuMeasure_binaryRectMeasure
      1 1 1 0 (fun x ↦ ?_) Vhat ε _
    have hgt : (1 : ℝ) < Real.exp (1 + ⟪(0 : EuclideanSpace ℝ (Fin 2)), x⟫_ℝ + 1 * ‖x‖ ^ 2) := by
      rw [inner_zero_left, add_zero, one_mul]
      exact Real.one_lt_exp_iff.mpr (by linarith [sq_nonneg ‖x‖])
    linarith

/-- Non-membership sanity check: `(e₁, e₁, e₁)` fails elastic energy conservation
`‖e₁‖² + ‖e₁‖² = 2 ≠ 4 = ‖0‖² + ‖2 e₁‖²`. -/
example :
    ((WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)),
      (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)),
      (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))) ∉ binaryCollisionSet := by
  change (qlbE1, qlbE1, qlbE1) ∉ binaryCollisionSet
  intro h
  rw [mem_binaryCollisionSet_iff] at h
  have hadd : qlbE1 + qlbE1 = (2 : ℝ) • qlbE1 := (two_smul ℝ qlbE1).symm
  rw [sub_self, norm_zero, zero_pow two_ne_zero, zero_add, hadd, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_pow, norm_sq_qlbE1] at h
  norm_num at h

end DiscreteExamples

end PaperLib.Analysis.PDE
