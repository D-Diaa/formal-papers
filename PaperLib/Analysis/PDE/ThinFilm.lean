/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# One-Dimensional Thin-Film Equation and Contact-Line Dissipation Conjecture

This module develops foundational definitions and properties for the one-dimensional fourth-order
degenerate parabolic thin-film equation
$\partial_t h + \partial_x (h^n \partial_x^3 h) = 0$ and its slip-regularized counterpart
$\partial_t h + \partial_x ((h^3 + \varepsilon^{3 - n} h^n) \partial_x^3 h) = 0$ near an
isolated moving contact point $x = s(t)$, including the moving wedge domain, mobility functions,
capillary thin-film energy functional, classical local solution predicate, and the canonical
open conjecture that finite viscous dissipation implies a stationary contact line for $n \ge 3$.

All results in this module are proved unconditionally under standard Lean axioms.

## Main definitions

* `ThinFilm.movingContactDomain`: the local space-time wedge
  $\{(x, t) \in \mathbb{R}^2 : s(t) < x < s(t) + \delta,\, 0 < t < T\}$.
* `ThinFilm.pureThinFilmMobility` and `ThinFilm.thinFilmMobility`: power-law and Navier-slip
  mobility coefficients.
* `ThinFilm.thinFilmEnergy`: one-dimensional capillary thin-film energy functional.
* `ThinFilm.IsClassicalThinFilmSolution`: classical solution predicate for the no-slip thin-film
  equation in a moving contact-line wedge.
* `ThinFilm.FiniteDissipationImpliesFixedSupportConjecture`: canonical open conjecture on finite
  viscous dissipation and contact-line immobility for $n \ge 3$.

## Main results

* `ThinFilm.movingContactDomain_nonempty`: nonemptiness of the moving contact wedge for
  $\delta, T > 0$.
* `ThinFilm.pureThinFilmMobility_pos`, `ThinFilm.thinFilmMobility_pos`, and
  `ThinFilm.thinFilmMobility_zero_slip`: positivity and zero-slip reduction of the mobilities.
* `ThinFilm.thinFilmEnergy_nonneg`: nonnegativity of the capillary thin-film energy for $a \le b$.
* `ThinFilm.constant_contact_of_stationary`: stationary contact-line witness.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., Graduate Studies in Mathematics 19,
  AMS, Providence, RI, 2010, doi:10.1090/gsm/019, ISBN 978-0-8218-4974-3.
-/

public section

noncomputable section

namespace ThinFilm

open MeasureTheory Set

/-! ### Moving contact-line domain -/

/-- The local space-time wedge
$\{(x, t) \in \mathbb{R}^2 : s(t) < x < s(t) + \delta,\, 0 < t < T\}$
to the right of an isolated contact point $x = s(t)$. -/
@[expose]
def movingContactDomain (s : ℝ → ℝ) (δ T : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | s p.2 < p.1 ∧ p.1 < s p.2 + δ ∧ 0 < p.2 ∧ p.2 < T}

/-- Definitional unfolding of `ThinFilm.movingContactDomain`. -/
lemma movingContactDomain_def (s : ℝ → ℝ) (δ T : ℝ) :
    movingContactDomain s δ T =
      {p : ℝ × ℝ | s p.2 < p.1 ∧ p.1 < s p.2 + δ ∧ 0 < p.2 ∧ p.2 < T} :=
  rfl

/-- Membership characterization for `ThinFilm.movingContactDomain`. -/
@[simp, grind =]
lemma mem_movingContactDomain_iff {s : ℝ → ℝ} {δ T : ℝ} {p : ℝ × ℝ} :
    p ∈ movingContactDomain s δ T ↔
      s p.2 < p.1 ∧ p.1 < s p.2 + δ ∧ 0 < p.2 ∧ p.2 < T :=
  Iff.rfl

/-- Whenever $\delta > 0$ and $T > 0$, the local moving contact wedge
`ThinFilm.movingContactDomain` is nonempty. -/
theorem movingContactDomain_nonempty (s : ℝ → ℝ) {δ T : ℝ} (hδ : 0 < δ) (hT : 0 < T) :
    (movingContactDomain s δ T).Nonempty := by
  refine ⟨(s (T / 2) + δ / 2, T / 2), ?_⟩
  simp only [mem_movingContactDomain_iff]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-! ### Mobility functions and capillary thin-film energy -/

/-- Pure power-law thin-film mobility $M_n(h) = h^n$. -/
@[expose]
def pureThinFilmMobility (n h : ℝ) : ℝ :=
  h ^ n

/-- Definitional unfolding of `ThinFilm.pureThinFilmMobility`. -/
lemma pureThinFilmMobility_def (n h : ℝ) :
    pureThinFilmMobility n h = h ^ n :=
  rfl

/-- Slip-regularized thin-film mobility $M_{n, \varepsilon}(h) = h^3 + \varepsilon^{3 - n} h^n$. -/
@[expose]
def thinFilmMobility (n ε h : ℝ) : ℝ :=
  h ^ (3 : ℝ) + ε ^ (3 - n) * h ^ n

/-- Definitional unfolding of `ThinFilm.thinFilmMobility`. -/
lemma thinFilmMobility_def (n ε h : ℝ) :
    thinFilmMobility n ε h = h ^ (3 : ℝ) + ε ^ (3 - n) * h ^ n :=
  rfl

/-- Positivity of the pure power-law mobility $h^n$ for positive film thickness $h > 0$. -/
theorem pureThinFilmMobility_pos (n : ℝ) {h : ℝ} (hh : 0 < h) :
    0 < pureThinFilmMobility n h :=
  Real.rpow_pos_of_pos hh n

/-- Positivity of the slip-regularized mobility $h^3 + \varepsilon^{3 - n} h^n$ for $h > 0$ and
$\varepsilon \ge 0$. -/
theorem thinFilmMobility_pos (n : ℝ) {ε h : ℝ} (hε : 0 ≤ ε) (hh : 0 < h) :
    0 < thinFilmMobility n ε h := by
  rw [thinFilmMobility_def]
  positivity

/-- For $n < 3$, setting the slip length $\varepsilon = 0$ reduces `ThinFilm.thinFilmMobility` to
the cubic no-slip mobility $h^3$. -/
theorem thinFilmMobility_zero_slip {n : ℝ} (hn : n < 3) (h : ℝ) :
    thinFilmMobility n 0 h = h ^ (3 : ℝ) := by
  rw [thinFilmMobility_def, Real.zero_rpow (sub_ne_zero.mpr (ne_of_gt hn)), zero_mul, add_zero]

/-- One-dimensional capillary thin-film energy
$\mathcal{F}_\theta[h; a, b] = \frac{1}{2} \int_a^b ((\partial_x h(x))^2 + \theta^2)\, dx$. -/
@[expose]
def thinFilmEnergy (θ : ℝ) (h : ℝ → ℝ) (a b : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ x in a..b, ((deriv h x) ^ 2 + θ ^ 2)

/-- Definitional unfolding of `ThinFilm.thinFilmEnergy`. -/
lemma thinFilmEnergy_def (θ : ℝ) (h : ℝ → ℝ) (a b : ℝ) :
    thinFilmEnergy θ h a b = (1 / 2 : ℝ) * ∫ x in a..b, ((deriv h x) ^ 2 + θ ^ 2) :=
  rfl

/-- For $a \le b$, the capillary thin-film energy `ThinFilm.thinFilmEnergy` is nonnegative. -/
theorem thinFilmEnergy_nonneg (θ : ℝ) (h : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) :
    0 ≤ thinFilmEnergy θ h a b :=
  mul_nonneg (by norm_num) <| intervalIntegral.integral_nonneg hab fun _ _ ↦ by positivity

/-! ### Classical local solutions and the finite-dissipation conjecture -/

/-- Pointwise classical local solution predicate for the one-dimensional thin-film equation
$\partial_t h + \partial_x (h^n \partial_x^3 h) = 0$ in the moving contact wedge
$D = \{(x, t) : s(t) < x < s(t) + \delta,\, 0 < t < T\}$, requiring vanishing height
$h(s(t), t) = 0$ at the contact point, positivity $h > 0$, pointwise existence of $\partial_t h$
and $\partial_x^k h$ ($1 \le k \le 4$), and the PDE pointwise on $D$. -/
@[expose]
def IsClassicalThinFilmSolution (n : ℝ) (s : ℝ → ℝ) (δ T : ℝ) (h : ℝ → ℝ → ℝ) : Prop :=
  (∀ t ∈ Ioo (0 : ℝ) T, h (s t) t = 0) ∧
  ∀ p ∈ movingContactDomain s δ T,
    0 < h p.1 p.2 ∧
    DifferentiableAt ℝ (fun τ ↦ h p.1 τ) p.2 ∧
    DifferentiableAt ℝ (fun y ↦ h y p.2) p.1 ∧
    DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ h z p.2) y) p.1 ∧
    DifferentiableAt ℝ (fun y ↦ iteratedDeriv 2 (fun z ↦ h z p.2) y) p.1 ∧
    DifferentiableAt ℝ (fun y ↦ iteratedDeriv 3 (fun z ↦ h z p.2) y) p.1 ∧
    deriv (fun τ ↦ h p.1 τ) p.2 +
      deriv (fun y ↦ (h y p.2) ^ n * iteratedDeriv 3 (fun z ↦ h z p.2) y) p.1 = 0

/-- Definitional unfolding of `ThinFilm.IsClassicalThinFilmSolution`. -/
lemma isClassicalThinFilmSolution_def (n : ℝ) (s : ℝ → ℝ) (δ T : ℝ) (h : ℝ → ℝ → ℝ) :
    IsClassicalThinFilmSolution n s δ T h =
      ((∀ t ∈ Ioo (0 : ℝ) T, h (s t) t = 0) ∧
        ∀ p ∈ movingContactDomain s δ T,
          0 < h p.1 p.2 ∧
          DifferentiableAt ℝ (fun τ ↦ h p.1 τ) p.2 ∧
          DifferentiableAt ℝ (fun y ↦ h y p.2) p.1 ∧
          DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ h z p.2) y) p.1 ∧
          DifferentiableAt ℝ (fun y ↦ iteratedDeriv 2 (fun z ↦ h z p.2) y) p.1 ∧
          DifferentiableAt ℝ (fun y ↦ iteratedDeriv 3 (fun z ↦ h z p.2) y) p.1 ∧
          deriv (fun τ ↦ h p.1 τ) p.2 +
            deriv (fun y ↦ (h y p.2) ^ n * iteratedDeriv 3 (fun z ↦ h z p.2) y) p.1 = 0) :=
  rfl

/-- Logical characterization of `ThinFilm.IsClassicalThinFilmSolution`. -/
lemma isClassicalThinFilmSolution_iff (n : ℝ) (s : ℝ → ℝ) (δ T : ℝ) (h : ℝ → ℝ → ℝ) :
    IsClassicalThinFilmSolution n s δ T h ↔
      ((∀ t ∈ Ioo (0 : ℝ) T, h (s t) t = 0) ∧
        ∀ p ∈ movingContactDomain s δ T,
          0 < h p.1 p.2 ∧
          DifferentiableAt ℝ (fun τ ↦ h p.1 τ) p.2 ∧
          DifferentiableAt ℝ (fun y ↦ h y p.2) p.1 ∧
          DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ h z p.2) y) p.1 ∧
          DifferentiableAt ℝ (fun y ↦ iteratedDeriv 2 (fun z ↦ h z p.2) y) p.1 ∧
          DifferentiableAt ℝ (fun y ↦ iteratedDeriv 3 (fun z ↦ h z p.2) y) p.1 ∧
          deriv (fun τ ↦ h p.1 τ) p.2 +
            deriv (fun y ↦ (h y p.2) ^ n * iteratedDeriv 3 (fun z ↦ h z p.2) y) p.1 = 0) :=
  Iff.rfl

/-- **Finite dissipation implies fixed support conjecture** (no-slip paradox for the thin-film
equation; Knüpfer–Velázquez, 2025): for $n \ge 3$, $\delta > 0$, and $T > 0$, if
$h \in C^0(\overline{D})$ and $s \in C^0((0, T))$ form a classical positive solution of
$\partial_t h + \partial_x (h^n \partial_x^3 h) = 0$ in
$D = \{(x, t) : s(t) < x < s(t) + \delta,\, 0 < t < T\}$ with $h(s(t), t) = 0$ and finite total
viscous dissipation $\iint_D h^n (\partial_x^3 h)^2 \, dx \, dt < \infty$, then the contact line
$s(t) = s_0$ is constant on $(0, T)$. -/
@[expose]
def FiniteDissipationImpliesFixedSupportConjecture : Prop :=
  ∀ n δ T : ℝ, 3 ≤ n → 0 < δ → 0 < T →
  ∀ s : ℝ → ℝ, ContinuousOn s (Ioo 0 T) →
  ∀ h : ℝ → ℝ → ℝ, ContinuousOn (fun p : ℝ × ℝ ↦ h p.1 p.2) (closure (movingContactDomain s δ T)) →
    IsClassicalThinFilmSolution n s δ T h →
    IntegrableOn
      (fun p : ℝ × ℝ ↦ (h p.1 p.2) ^ n * (iteratedDeriv 3 (fun y ↦ h y p.2) p.1) ^ 2)
      (movingContactDomain s δ T) →
    ∃ s₀ : ℝ, ∀ t ∈ Ioo 0 T, s t = s₀

/-- Definitional unfolding of `ThinFilm.FiniteDissipationImpliesFixedSupportConjecture`. -/
lemma finiteDissipationImpliesFixedSupportConjecture_def :
    FiniteDissipationImpliesFixedSupportConjecture =
      (∀ n δ T : ℝ, 3 ≤ n → 0 < δ → 0 < T →
      ∀ s : ℝ → ℝ, ContinuousOn s (Ioo 0 T) →
      ∀ h : ℝ → ℝ → ℝ,
        ContinuousOn (fun p : ℝ × ℝ ↦ h p.1 p.2) (closure (movingContactDomain s δ T)) →
        IsClassicalThinFilmSolution n s δ T h →
        IntegrableOn
          (fun p : ℝ × ℝ ↦ (h p.1 p.2) ^ n * (iteratedDeriv 3 (fun y ↦ h y p.2) p.1) ^ 2)
          (movingContactDomain s δ T) →
        ∃ s₀ : ℝ, ∀ t ∈ Ioo 0 T, s t = s₀) :=
  rfl

/-- Logical characterization of `ThinFilm.FiniteDissipationImpliesFixedSupportConjecture`. -/
lemma finiteDissipationImpliesFixedSupportConjecture_iff :
    FiniteDissipationImpliesFixedSupportConjecture ↔
      (∀ n δ T : ℝ, 3 ≤ n → 0 < δ → 0 < T →
      ∀ s : ℝ → ℝ, ContinuousOn s (Ioo 0 T) →
      ∀ h : ℝ → ℝ → ℝ,
        ContinuousOn (fun p : ℝ × ℝ ↦ h p.1 p.2) (closure (movingContactDomain s δ T)) →
        IsClassicalThinFilmSolution n s δ T h →
        IntegrableOn
          (fun p : ℝ × ℝ ↦ (h p.1 p.2) ^ n * (iteratedDeriv 3 (fun y ↦ h y p.2) p.1) ^ 2)
          (movingContactDomain s δ T) →
        ∃ s₀ : ℝ, ∀ t ∈ Ioo 0 T, s t = s₀) :=
  Iff.rfl

/-- Unconditional stationary contact-line witness: if $s(t) = s_0$ for all $t \in (0, T)$, then
$s$ has fixed support on $(0, T)$. -/
theorem constant_contact_of_stationary {s : ℝ → ℝ} {T s₀ : ℝ}
    (hs : ∀ t ∈ Ioo (0 : ℝ) T, s t = s₀) :
    ∃ c : ℝ, ∀ t ∈ Ioo (0 : ℝ) T, s t = c :=
  ⟨s₀, hs⟩

end ThinFilm
