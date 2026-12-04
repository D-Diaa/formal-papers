module

public import PaperLib.Dynamics.Complex.Multiplier.Defs
public import PaperLib.Dynamics.Polynomial.PostcriticallyFinite
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Multiplier Chain Rule, Conjugacy Invariance, Trichotomy, and Witnesses

This module establishes the orbit chain rule for iterates over nontrivially normed fields, cyclic
invariance of periodic and minimal multipliers along periodic orbits, local, global, and
affine-linear polynomial conjugacy invariance of multipliers and dynamical classifications,
the attracting/indifferent/repelling trichotomy, and explicit complex witnesses distinguishing
superattracting, attracting, parabolic, non-parabolic indifferent, and repelling fixed points.

## Main declarations

- `Dynamics.hasDerivAt_iterate_of_orbit`, `Dynamics.differentiableAt_iterate_of_orbit`,
  `Dynamics.deriv_iterate_eq_prod`, `Dynamics.periodicMultiplier_eq_prod`: orbit chain rule for
  derivatives and periodic multipliers.
- `Dynamics.differentiableAt_iterate_of_isPeriodicPt`, `Dynamics.periodicMultiplier_iterate_eq`,
  `Dynamics.minimalMultiplier_iterate_eq`: cyclic invariance along periodic orbits.
- `Dynamics.fixedPtMultiplier_eq_of_eventuallyEq_comp`,
  `Dynamics.periodicMultiplier_eq_of_eventuallyEq_comp`, `Function.Semiconj.periodicMultiplier_eq`,
  `Polynomial.IsLinearConjugacy.periodicMultiplier_eval_eq`: local, global, and affine-linear
  polynomial conjugacy invariance.
- `Dynamics.IsSuperattractingFixedPt.isAttractingFixedPt`,
  `Dynamics.IsParabolicFixedPt.isIndifferentFixedPt`, `Dynamics.fixedPt_trichotomy`,
  `Dynamics.periodicPt_trichotomy`: classification hierarchy, disjointness, trichotomy, and
  explicit complex witnesses.
-/

@[expose] public section

open Filter Topology
open scoped Polynomial

namespace Dynamics

section ChainRuleAndInvariance

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- If $f \colon \mathbb{K} \to \mathbb{K}$ is differentiable at $f^{[k]}(z)$ for all $0 \le k < n$,
then $f^{[n]}$ has derivative $\prod_{k=0}^{n-1} f'(f^{[k]}(z))$ at $z$. -/
theorem hasDerivAt_iterate_of_orbit {f : 𝕜 → 𝕜} {n : ℕ} {z : 𝕜}
    (h : ∀ k < n, DifferentiableAt 𝕜 f (f^[k] z)) :
    HasDerivAt (f^[n]) (∏ k ∈ Finset.range n, deriv f (f^[k] z)) z := by
  induction n with
  | zero => rw [Function.iterate_zero, Finset.prod_range_zero]; exact hasDerivAt_id z
  | succ n ih =>
    rw [Function.iterate_succ', Finset.prod_range_succ, mul_comm]
    exact (h n (Nat.lt_succ_self n)).hasDerivAt.comp z (ih fun k hk ↦ h k (Nat.lt_succ_of_lt hk))

/-- Differentiability of $f$ along $\{f^{[k]}(z) \mid k < n\}$ implies differentiability of
$f^{[n]}$ at $z$. -/
theorem differentiableAt_iterate_of_orbit {f : 𝕜 → 𝕜} {n : ℕ} {z : 𝕜}
    (h : ∀ k < n, DifferentiableAt 𝕜 f (f^[k] z)) : DifferentiableAt 𝕜 (f^[n]) z :=
  (hasDerivAt_iterate_of_orbit h).differentiableAt

/-- Orbit chain rule for $(f^{[n]})'(z)$. -/
theorem deriv_iterate_eq_prod {f : 𝕜 → 𝕜} {n : ℕ} {z : 𝕜}
    (h : ∀ k < n, DifferentiableAt 𝕜 f (f^[k] z)) :
    deriv (f^[n]) z = ∏ k ∈ Finset.range n, deriv f (f^[k] z) :=
  (hasDerivAt_iterate_of_orbit h).deriv

/-- Orbit chain rule for `Dynamics.periodicMultiplier`. -/
theorem periodicMultiplier_eq_prod {f : 𝕜 → 𝕜} {n : ℕ} {z : 𝕜}
    (h : ∀ k < n, DifferentiableAt 𝕜 f (f^[k] z)) :
    periodicMultiplier f n z = ∏ k ∈ Finset.range n, deriv f (f^[k] z) :=
  (periodicMultiplier_def f n z).trans (deriv_iterate_eq_prod h)

private lemma differentiableAt_orbit_of_isPeriodicPt {f : 𝕜 → 𝕜} {n : ℕ} {z : 𝕜} (hn : 0 < n)
    (hz : Function.IsPeriodicPt f n z) (hd : ∀ k < n, DifferentiableAt 𝕜 f (f^[k] z)) (m : ℕ) :
    DifferentiableAt 𝕜 f (f^[m] z) := by
  rw [← hz.iterate_mod_apply m]; exact hd (m % n) (Nat.mod_lt m hn)

/-- If $f^{[n]}(z) = z$ and $f$ is differentiable at $f^{[k]}(z)$ for $k < n$, then $f^{[n]}$ is
differentiable at every forward iterate $f^{[j]}(z)$. -/
theorem differentiableAt_iterate_of_isPeriodicPt {f : 𝕜 → 𝕜} {n : ℕ} {z : 𝕜}
    (hz : Function.IsPeriodicPt f n z) (hd : ∀ k < n, DifferentiableAt 𝕜 f (f^[k] z)) (j : ℕ) :
    DifferentiableAt 𝕜 (f^[n]) (f^[j] z) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Function.iterate_zero]; exact differentiableAt_id
  · refine differentiableAt_iterate_of_orbit fun k _ ↦ ?_
    rw [← Function.iterate_add_apply]; exact differentiableAt_orbit_of_isPeriodicPt hn hz hd (k + j)

/-- Cyclic invariance of `Dynamics.periodicMultiplier` along a periodic orbit. -/
theorem periodicMultiplier_iterate_eq {f : 𝕜 → 𝕜} {n : ℕ} {z : 𝕜}
    (hz : Function.IsPeriodicPt f n z) (hd : ∀ k < n, DifferentiableAt 𝕜 f (f^[k] z)) (j : ℕ) :
    periodicMultiplier f n (f^[j] z) = periodicMultiplier f n z := by
  rcases n with _ | m
  · simp
  · have hn : 0 < m + 1 := Nat.succ_pos m
    have hstep : ∀ w : 𝕜, Function.IsPeriodicPt f (m + 1) w →
        (∀ k < m + 1, DifferentiableAt 𝕜 f (f^[k] w)) →
        periodicMultiplier f (m + 1) (f w) = periodicMultiplier f (m + 1) w := fun w hw hdw ↦ by
      have hdw' : ∀ k < m + 1, DifferentiableAt 𝕜 f (f^[k] (f w)) := fun k _ ↦ by
        rw [← Function.iterate_succ_apply]
        exact differentiableAt_orbit_of_isPeriodicPt hn hw hdw (k + 1)
      rw [periodicMultiplier_eq_prod hdw', periodicMultiplier_eq_prod hdw]
      simp_rw [← Function.iterate_succ_apply]
      rw [Finset.prod_range_succ, Finset.prod_range_succ' (fun k ↦ deriv f (f^[k] w)) m]
      have hper : f^[m + 1] w = w := hw
      rw [hper, Function.iterate_zero_apply]
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      refine (hstep (f^[j] z) (hz.apply_iterate j) fun k _ ↦ ?_).trans ih
      rw [← Function.iterate_add_apply]
      exact differentiableAt_orbit_of_isPeriodicPt hn hz hd (k + j)

/-- Cyclic invariance of `Dynamics.minimalMultiplier` along a periodic orbit. -/
theorem minimalMultiplier_iterate_eq {f : 𝕜 → 𝕜} {z : 𝕜} (hz : z ∈ Function.periodicPts f)
    (hd : ∀ k < Function.minimalPeriod f z, DifferentiableAt 𝕜 f (f^[k] z)) (j : ℕ) :
    minimalMultiplier f (f^[j] z) = minimalMultiplier f z := by
  rw [minimalMultiplier_def, Function.minimalPeriod_apply_iterate hz j, minimalMultiplier_def]
  exact periodicMultiplier_iterate_eq (Function.isPeriodicPt_minimalPeriod f z) hd j

/-- Orbit invariance of `Dynamics.IsSuperattractingPeriodicPt`. -/
theorem IsSuperattractingPeriodicPt.iterate {f : 𝕜 → 𝕜} {n : ℕ} {z : 𝕜}
    (h : IsSuperattractingPeriodicPt f n z) (hd : ∀ k < n, DifferentiableAt 𝕜 f (f^[k] z))
    (j : ℕ) : IsSuperattractingPeriodicPt f n (f^[j] z) :=
  ⟨h.1, h.isPeriodicPt.apply_iterate j,
    differentiableAt_iterate_of_isPeriodicPt h.isPeriodicPt hd j,
    (periodicMultiplier_iterate_eq h.isPeriodicPt hd j).trans h.2.2.2⟩

/-- Orbit invariance of `Dynamics.IsAttractingPeriodicPt`. -/
theorem IsAttractingPeriodicPt.iterate {f : 𝕜 → 𝕜} {n : ℕ} {z : 𝕜}
    (h : IsAttractingPeriodicPt f n z) (hd : ∀ k < n, DifferentiableAt 𝕜 f (f^[k] z)) (j : ℕ) :
    IsAttractingPeriodicPt f n (f^[j] z) :=
  have hmul : deriv (f^[n]) (f^[j] z) = deriv (f^[n]) z :=
    periodicMultiplier_iterate_eq h.isPeriodicPt hd j
  ⟨h.1, h.isPeriodicPt.apply_iterate j,
    differentiableAt_iterate_of_isPeriodicPt h.isPeriodicPt hd j, hmul ▸ h.2.2.2⟩

/-- Orbit invariance of `Dynamics.IsIndifferentPeriodicPt`. -/
theorem IsIndifferentPeriodicPt.iterate {f : 𝕜 → 𝕜} {n : ℕ} {z : 𝕜}
    (h : IsIndifferentPeriodicPt f n z) (hd : ∀ k < n, DifferentiableAt 𝕜 f (f^[k] z)) (j : ℕ) :
    IsIndifferentPeriodicPt f n (f^[j] z) :=
  have hmul : deriv (f^[n]) (f^[j] z) = deriv (f^[n]) z :=
    periodicMultiplier_iterate_eq h.isPeriodicPt hd j
  ⟨h.1, h.isPeriodicPt.apply_iterate j,
    differentiableAt_iterate_of_isPeriodicPt h.isPeriodicPt hd j, hmul ▸ h.2.2.2⟩

/-- Orbit invariance of `Dynamics.IsParabolicPeriodicPt`. -/
theorem IsParabolicPeriodicPt.iterate {f : 𝕜 → 𝕜} {n : ℕ} {z : 𝕜}
    (h : IsParabolicPeriodicPt f n z) (hd : ∀ k < n, DifferentiableAt 𝕜 f (f^[k] z)) (j : ℕ) :
    IsParabolicPeriodicPt f n (f^[j] z) :=
  have hmul : deriv (f^[n]) (f^[j] z) = deriv (f^[n]) z :=
    periodicMultiplier_iterate_eq h.isPeriodicPt hd j
  ⟨h.1, h.isPeriodicPt.apply_iterate j,
    differentiableAt_iterate_of_isPeriodicPt h.isPeriodicPt hd j, hmul ▸ h.2.2.2⟩

/-- Orbit invariance of `Dynamics.IsRepellingPeriodicPt`. -/
theorem IsRepellingPeriodicPt.iterate {f : 𝕜 → 𝕜} {n : ℕ} {z : 𝕜}
    (h : IsRepellingPeriodicPt f n z) (hd : ∀ k < n, DifferentiableAt 𝕜 f (f^[k] z)) (j : ℕ) :
    IsRepellingPeriodicPt f n (f^[j] z) :=
  have hmul : deriv (f^[n]) (f^[j] z) = deriv (f^[n]) z :=
    periodicMultiplier_iterate_eq h.isPeriodicPt hd j
  ⟨h.1, h.isPeriodicPt.apply_iterate j,
    differentiableAt_iterate_of_isPeriodicPt h.isPeriodicPt hd j, hmul ▸ h.2.2.2⟩

private lemma isFixedPt_of_eventuallyEq_comp {α β : Type*} [TopologicalSpace α] {f : α → α}
    {g : β → β} {φ : α → β} {z : α} (hz : Function.IsFixedPt f z) (hconj : φ ∘ f =ᶠ[𝓝 z] g ∘ φ) :
    Function.IsFixedPt g (φ z) := by
  have heval : φ (f z) = g (φ z) := hconj.self_of_nhds
  rw [hz.eq] at heval; exact heval.symm

/-- Local conjugacy invariance of `Dynamics.fixedPtMultiplier` when $\varphi'(z) \ne 0$. -/
theorem fixedPtMultiplier_eq_of_eventuallyEq_comp {f g φ : 𝕜 → 𝕜} {z : 𝕜}
    (hz : Function.IsFixedPt f z) (hf : DifferentiableAt 𝕜 f z)
    (hφ : DifferentiableAt 𝕜 φ z) (hφ' : deriv φ z ≠ 0)
    (hg : DifferentiableAt 𝕜 g (φ z)) (hconj : φ ∘ f =ᶠ[𝓝 z] g ∘ φ) :
    fixedPtMultiplier g (φ z) = fixedPtMultiplier f z := by
  rw [fixedPtMultiplier_apply, fixedPtMultiplier_apply]
  have hφ_fz : HasDerivAt φ (deriv φ z) (f z) := hz.eq.symm ▸ hφ.hasDerivAt
  have hlhs : HasDerivAt (φ ∘ f) (deriv φ z * deriv f z) z := hφ_fz.comp z hf.hasDerivAt
  have hrhs : HasDerivAt (g ∘ φ) (deriv g (φ z) * deriv φ z) z :=
    hg.hasDerivAt.comp z hφ.hasDerivAt
  have heq : deriv φ z * deriv f z = deriv g (φ z) * deriv φ z :=
    hlhs.unique (hrhs.congr_of_eventuallyEq hconj)
  exact mul_right_cancel₀ hφ' (by linear_combination -heq)

/-- Local conjugacy invariance of `Dynamics.periodicMultiplier` when $\varphi'(z) \ne 0$. -/
theorem periodicMultiplier_eq_of_eventuallyEq_comp {f g φ : 𝕜 → 𝕜} {n : ℕ} {z : 𝕜}
    (hz : Function.IsPeriodicPt f n z) (hf : DifferentiableAt 𝕜 (f^[n]) z)
    (hφ : DifferentiableAt 𝕜 φ z) (hφ' : deriv φ z ≠ 0)
    (hg : DifferentiableAt 𝕜 (g^[n]) (φ z)) (hconj : φ ∘ f^[n] =ᶠ[𝓝 z] g^[n] ∘ φ) :
    periodicMultiplier g n (φ z) = periodicMultiplier f n z :=
  fixedPtMultiplier_eq_of_eventuallyEq_comp hz hf hφ hφ' hg hconj

/-- Local semiconjugacy with $\varphi'(z) \ne 0$ preserves `Dynamics.IsSuperattractingFixedPt`. -/
theorem IsSuperattractingFixedPt.of_eventuallyEq_comp {f g φ : 𝕜 → 𝕜} {z : 𝕜}
    (h : IsSuperattractingFixedPt f z) (hφ : DifferentiableAt 𝕜 φ z) (hφ' : deriv φ z ≠ 0)
    (hg : DifferentiableAt 𝕜 g (φ z)) (hconj : φ ∘ f =ᶠ[𝓝 z] g ∘ φ) :
    IsSuperattractingFixedPt g (φ z) :=
  ⟨isFixedPt_of_eventuallyEq_comp h.1 hconj, hg,
    (fixedPtMultiplier_eq_of_eventuallyEq_comp h.1 h.2.1 hφ hφ' hg hconj).trans h.2.2⟩

/-- Local semiconjugacy with $\varphi'(z) \ne 0$ preserves `Dynamics.IsAttractingFixedPt`. -/
theorem IsAttractingFixedPt.of_eventuallyEq_comp {f g φ : 𝕜 → 𝕜} {z : 𝕜}
    (h : IsAttractingFixedPt f z) (hφ : DifferentiableAt 𝕜 φ z) (hφ' : deriv φ z ≠ 0)
    (hg : DifferentiableAt 𝕜 g (φ z)) (hconj : φ ∘ f =ᶠ[𝓝 z] g ∘ φ) :
    IsAttractingFixedPt g (φ z) :=
  have hmul : deriv g (φ z) = deriv f z :=
    fixedPtMultiplier_eq_of_eventuallyEq_comp h.1 h.2.1 hφ hφ' hg hconj
  ⟨isFixedPt_of_eventuallyEq_comp h.1 hconj, hg, hmul ▸ h.2.2⟩

/-- Local semiconjugacy with $\varphi'(z) \ne 0$ preserves `Dynamics.IsIndifferentFixedPt`. -/
theorem IsIndifferentFixedPt.of_eventuallyEq_comp {f g φ : 𝕜 → 𝕜} {z : 𝕜}
    (h : IsIndifferentFixedPt f z) (hφ : DifferentiableAt 𝕜 φ z) (hφ' : deriv φ z ≠ 0)
    (hg : DifferentiableAt 𝕜 g (φ z)) (hconj : φ ∘ f =ᶠ[𝓝 z] g ∘ φ) :
    IsIndifferentFixedPt g (φ z) :=
  have hmul : deriv g (φ z) = deriv f z :=
    fixedPtMultiplier_eq_of_eventuallyEq_comp h.1 h.2.1 hφ hφ' hg hconj
  ⟨isFixedPt_of_eventuallyEq_comp h.1 hconj, hg, hmul ▸ h.2.2⟩

/-- Local semiconjugacy with $\varphi'(z) \ne 0$ preserves `Dynamics.IsParabolicFixedPt`. -/
theorem IsParabolicFixedPt.of_eventuallyEq_comp {f g φ : 𝕜 → 𝕜} {z : 𝕜}
    (h : IsParabolicFixedPt f z) (hφ : DifferentiableAt 𝕜 φ z) (hφ' : deriv φ z ≠ 0)
    (hg : DifferentiableAt 𝕜 g (φ z)) (hconj : φ ∘ f =ᶠ[𝓝 z] g ∘ φ) :
    IsParabolicFixedPt g (φ z) :=
  have hmul : deriv g (φ z) = deriv f z :=
    fixedPtMultiplier_eq_of_eventuallyEq_comp h.1 h.2.1 hφ hφ' hg hconj
  ⟨isFixedPt_of_eventuallyEq_comp h.1 hconj, hg, hmul ▸ h.2.2⟩

/-- Local semiconjugacy with $\varphi'(z) \ne 0$ preserves `Dynamics.IsRepellingFixedPt`. -/
theorem IsRepellingFixedPt.of_eventuallyEq_comp {f g φ : 𝕜 → 𝕜} {z : 𝕜}
    (h : IsRepellingFixedPt f z) (hφ : DifferentiableAt 𝕜 φ z) (hφ' : deriv φ z ≠ 0)
    (hg : DifferentiableAt 𝕜 g (φ z)) (hconj : φ ∘ f =ᶠ[𝓝 z] g ∘ φ) :
    IsRepellingFixedPt g (φ z) :=
  have hmul : deriv g (φ z) = deriv f z :=
    fixedPtMultiplier_eq_of_eventuallyEq_comp h.1 h.2.1 hφ hφ' hg hconj
  ⟨isFixedPt_of_eventuallyEq_comp h.1 hconj, hg, hmul ▸ h.2.2⟩

/-- Local semiconjugacy of $n$-th iterates preserves `Dynamics.IsSuperattractingPeriodicPt`. -/
theorem IsSuperattractingPeriodicPt.of_eventuallyEq_comp {f g φ : 𝕜 → 𝕜} {n : ℕ} {z : 𝕜}
    (h : IsSuperattractingPeriodicPt f n z) (hφ : DifferentiableAt 𝕜 φ z) (hφ' : deriv φ z ≠ 0)
    (hg : DifferentiableAt 𝕜 (g^[n]) (φ z)) (hconj : φ ∘ f^[n] =ᶠ[𝓝 z] g^[n] ∘ φ) :
    IsSuperattractingPeriodicPt g n (φ z) := ⟨h.1, h.2.of_eventuallyEq_comp hφ hφ' hg hconj⟩

/-- Local semiconjugacy of $n$-th iterates preserves `Dynamics.IsAttractingPeriodicPt`. -/
theorem IsAttractingPeriodicPt.of_eventuallyEq_comp {f g φ : 𝕜 → 𝕜} {n : ℕ} {z : 𝕜}
    (h : IsAttractingPeriodicPt f n z) (hφ : DifferentiableAt 𝕜 φ z) (hφ' : deriv φ z ≠ 0)
    (hg : DifferentiableAt 𝕜 (g^[n]) (φ z)) (hconj : φ ∘ f^[n] =ᶠ[𝓝 z] g^[n] ∘ φ) :
    IsAttractingPeriodicPt g n (φ z) := ⟨h.1, h.2.of_eventuallyEq_comp hφ hφ' hg hconj⟩

/-- Local semiconjugacy of $n$-th iterates preserves `Dynamics.IsIndifferentPeriodicPt`. -/
theorem IsIndifferentPeriodicPt.of_eventuallyEq_comp {f g φ : 𝕜 → 𝕜} {n : ℕ} {z : 𝕜}
    (h : IsIndifferentPeriodicPt f n z) (hφ : DifferentiableAt 𝕜 φ z) (hφ' : deriv φ z ≠ 0)
    (hg : DifferentiableAt 𝕜 (g^[n]) (φ z)) (hconj : φ ∘ f^[n] =ᶠ[𝓝 z] g^[n] ∘ φ) :
    IsIndifferentPeriodicPt g n (φ z) := ⟨h.1, h.2.of_eventuallyEq_comp hφ hφ' hg hconj⟩

/-- Local semiconjugacy of $n$-th iterates preserves `Dynamics.IsParabolicPeriodicPt`. -/
theorem IsParabolicPeriodicPt.of_eventuallyEq_comp {f g φ : 𝕜 → 𝕜} {n : ℕ} {z : 𝕜}
    (h : IsParabolicPeriodicPt f n z) (hφ : DifferentiableAt 𝕜 φ z) (hφ' : deriv φ z ≠ 0)
    (hg : DifferentiableAt 𝕜 (g^[n]) (φ z)) (hconj : φ ∘ f^[n] =ᶠ[𝓝 z] g^[n] ∘ φ) :
    IsParabolicPeriodicPt g n (φ z) := ⟨h.1, h.2.of_eventuallyEq_comp hφ hφ' hg hconj⟩

/-- Local semiconjugacy of $n$-th iterates preserves `Dynamics.IsRepellingPeriodicPt`. -/
theorem IsRepellingPeriodicPt.of_eventuallyEq_comp {f g φ : 𝕜 → 𝕜} {n : ℕ} {z : 𝕜}
    (h : IsRepellingPeriodicPt f n z) (hφ : DifferentiableAt 𝕜 φ z) (hφ' : deriv φ z ≠ 0)
    (hg : DifferentiableAt 𝕜 (g^[n]) (φ z)) (hconj : φ ∘ f^[n] =ᶠ[𝓝 z] g^[n] ∘ φ) :
    IsRepellingPeriodicPt g n (φ z) := ⟨h.1, h.2.of_eventuallyEq_comp hφ hφ' hg hconj⟩

/-- Global semiconjugacy with $\varphi'(z) \ne 0$ preserves `Dynamics.periodicMultiplier`. -/
theorem _root_.Function.Semiconj.periodicMultiplier_eq {f g φ : 𝕜 → 𝕜} {n : ℕ} {z : 𝕜}
    (hsemi : Function.Semiconj φ f g) (hz : Function.IsPeriodicPt f n z)
    (hf : DifferentiableAt 𝕜 (f^[n]) z) (hφ : DifferentiableAt 𝕜 φ z) (hφ' : deriv φ z ≠ 0)
    (hg : DifferentiableAt 𝕜 (g^[n]) (φ z)) :
    periodicMultiplier g n (φ z) = periodicMultiplier f n z :=
  periodicMultiplier_eq_of_eventuallyEq_comp hz hf hφ hφ' hg
    (EventuallyEq.of_eq (hsemi.iterate_right n).comp_eq)

/-- Global semiconjugacy with $\varphi'(z) \ne 0$ preserves `Dynamics.IsSuperattractingPeriodicPt`.
-/
theorem _root_.Function.Semiconj.isSuperattractingPeriodicPt {f g φ : 𝕜 → 𝕜} {n : ℕ} {z : 𝕜}
    (hsemi : Function.Semiconj φ f g) (h : IsSuperattractingPeriodicPt f n z)
    (hφ : DifferentiableAt 𝕜 φ z) (hφ' : deriv φ z ≠ 0)
    (hg : DifferentiableAt 𝕜 (g^[n]) (φ z)) : IsSuperattractingPeriodicPt g n (φ z) :=
  h.of_eventuallyEq_comp hφ hφ' hg (EventuallyEq.of_eq (hsemi.iterate_right n).comp_eq)

/-- Global semiconjugacy with $\varphi'(z) \ne 0$ preserves `Dynamics.IsAttractingPeriodicPt`. -/
theorem _root_.Function.Semiconj.isAttractingPeriodicPt {f g φ : 𝕜 → 𝕜} {n : ℕ} {z : 𝕜}
    (hsemi : Function.Semiconj φ f g) (h : IsAttractingPeriodicPt f n z)
    (hφ : DifferentiableAt 𝕜 φ z) (hφ' : deriv φ z ≠ 0)
    (hg : DifferentiableAt 𝕜 (g^[n]) (φ z)) : IsAttractingPeriodicPt g n (φ z) :=
  h.of_eventuallyEq_comp hφ hφ' hg (EventuallyEq.of_eq (hsemi.iterate_right n).comp_eq)

/-- Global semiconjugacy with $\varphi'(z) \ne 0$ preserves `Dynamics.IsIndifferentPeriodicPt`. -/
theorem _root_.Function.Semiconj.isIndifferentPeriodicPt {f g φ : 𝕜 → 𝕜} {n : ℕ} {z : 𝕜}
    (hsemi : Function.Semiconj φ f g) (h : IsIndifferentPeriodicPt f n z)
    (hφ : DifferentiableAt 𝕜 φ z) (hφ' : deriv φ z ≠ 0)
    (hg : DifferentiableAt 𝕜 (g^[n]) (φ z)) : IsIndifferentPeriodicPt g n (φ z) :=
  h.of_eventuallyEq_comp hφ hφ' hg (EventuallyEq.of_eq (hsemi.iterate_right n).comp_eq)

/-- Global semiconjugacy with $\varphi'(z) \ne 0$ preserves `Dynamics.IsParabolicPeriodicPt`. -/
theorem _root_.Function.Semiconj.isParabolicPeriodicPt {f g φ : 𝕜 → 𝕜} {n : ℕ} {z : 𝕜}
    (hsemi : Function.Semiconj φ f g) (h : IsParabolicPeriodicPt f n z)
    (hφ : DifferentiableAt 𝕜 φ z) (hφ' : deriv φ z ≠ 0)
    (hg : DifferentiableAt 𝕜 (g^[n]) (φ z)) : IsParabolicPeriodicPt g n (φ z) :=
  h.of_eventuallyEq_comp hφ hφ' hg (EventuallyEq.of_eq (hsemi.iterate_right n).comp_eq)

/-- Global semiconjugacy with $\varphi'(z) \ne 0$ preserves `Dynamics.IsRepellingPeriodicPt`. -/
theorem _root_.Function.Semiconj.isRepellingPeriodicPt {f g φ : 𝕜 → 𝕜} {n : ℕ} {z : 𝕜}
    (hsemi : Function.Semiconj φ f g) (h : IsRepellingPeriodicPt f n z)
    (hφ : DifferentiableAt 𝕜 φ z) (hφ' : deriv φ z ≠ 0)
    (hg : DifferentiableAt 𝕜 (g^[n]) (φ z)) : IsRepellingPeriodicPt g n (φ z) :=
  h.of_eventuallyEq_comp hφ hφ' hg (EventuallyEq.of_eq (hsemi.iterate_right n).comp_eq)

private lemma differentiableAt_eval_iterate (P : 𝕜[X]) (n : ℕ) (z : 𝕜) :
    DifferentiableAt 𝕜 (P.eval^[n]) z :=
  differentiableAt_iterate_of_orbit fun k _ ↦ (P.hasDerivAt (P.eval^[k] z)).differentiableAt

/-- Explicit affine-linear polynomial conjugacy `Polynomial.IsLinearConjugacy` preserves
`Dynamics.periodicMultiplier` at every $z \in \mathbb{K}$ and $n \in \mathbb{N}$. -/
theorem _root_.Polynomial.IsLinearConjugacy.periodicMultiplier_eval_eq {P Q : 𝕜[X]} {a b : 𝕜}
    (hlin : P.IsLinearConjugacy Q a b) (n : ℕ) (z : 𝕜) :
    periodicMultiplier Q.eval n (a * z + b) = periodicMultiplier P.eval n z := by
  rw [periodicMultiplier_def, periodicMultiplier_def]
  have hP := (differentiableAt_eval_iterate P n z).hasDerivAt
  have hQ := (differentiableAt_eval_iterate Q n (a * z + b)).hasDerivAt
  have haff : HasDerivAt (fun x : 𝕜 ↦ a * x + b) a z := by
    have hab := ((hasDerivAt_id z).const_mul a).add (hasDerivAt_const z b)
    rwa [mul_one, add_zero] at hab
  have hlhs : HasDerivAt (fun x : 𝕜 ↦ a * (P.eval^[n] x) + b) (a * deriv (P.eval^[n]) z) z := by
    have hab := (hP.const_mul a).add (hasDerivAt_const z b)
    rwa [add_zero] at hab
  have hrhs : HasDerivAt (fun x : 𝕜 ↦ Q.eval^[n] (a * x + b))
      (deriv (Q.eval^[n]) (a * z + b) * a) z := hQ.comp z haff
  have hfun : (fun x : 𝕜 ↦ a * (P.eval^[n] x) + b) = fun x : 𝕜 ↦ Q.eval^[n] (a * x + b) :=
    funext (hlin.iterate_eval_eq n)
  have heq : a * deriv (P.eval^[n]) z = deriv (Q.eval^[n]) (a * z + b) * a :=
    hlhs.unique (hfun ▸ hrhs)
  exact mul_right_cancel₀ hlin.1.ne_zero (by linear_combination -heq)

private lemma isFixedPt_eval_iterate_iff_of_isLinearConjugacy {P Q : 𝕜[X]} {a b : 𝕜}
    (hlin : P.IsLinearConjugacy Q a b) (n : ℕ) (z : 𝕜) :
    Function.IsFixedPt (Q.eval^[n]) (a * z + b) ↔ Function.IsFixedPt (P.eval^[n]) z := by
  simp only [Function.IsFixedPt, ← hlin.iterate_eval_eq n z]
  exact ⟨fun h ↦ mul_left_cancel₀ hlin.1.ne_zero (by linear_combination h), fun h ↦ by rw [h]⟩

/-- Affine-linear polynomial conjugacy preserves `Dynamics.IsSuperattractingPeriodicPt`. -/
theorem _root_.Polynomial.IsLinearConjugacy.isSuperattractingPeriodicPt_eval_iff {P Q : 𝕜[X]}
    {a b : 𝕜} (hlin : P.IsLinearConjugacy Q a b) (n : ℕ) (z : 𝕜) :
    IsSuperattractingPeriodicPt Q.eval n (a * z + b) ↔
      IsSuperattractingPeriodicPt P.eval n z := by
  have hmul : deriv (Q.eval^[n]) (a * z + b) = deriv (P.eval^[n]) z :=
    hlin.periodicMultiplier_eval_eq n z
  simp only [isSuperattractingPeriodicPt_iff, isSuperattractingFixedPt_iff,
    isFixedPt_eval_iterate_iff_of_isLinearConjugacy hlin, differentiableAt_eval_iterate, hmul]

/-- Affine-linear polynomial conjugacy preserves `Dynamics.IsAttractingPeriodicPt`. -/
theorem _root_.Polynomial.IsLinearConjugacy.isAttractingPeriodicPt_eval_iff {P Q : 𝕜[X]}
    {a b : 𝕜} (hlin : P.IsLinearConjugacy Q a b) (n : ℕ) (z : 𝕜) :
    IsAttractingPeriodicPt Q.eval n (a * z + b) ↔ IsAttractingPeriodicPt P.eval n z := by
  have hmul : deriv (Q.eval^[n]) (a * z + b) = deriv (P.eval^[n]) z :=
    hlin.periodicMultiplier_eval_eq n z
  simp only [isAttractingPeriodicPt_iff, isAttractingFixedPt_iff,
    isFixedPt_eval_iterate_iff_of_isLinearConjugacy hlin, differentiableAt_eval_iterate, hmul]

/-- Affine-linear polynomial conjugacy preserves `Dynamics.IsIndifferentPeriodicPt`. -/
theorem _root_.Polynomial.IsLinearConjugacy.isIndifferentPeriodicPt_eval_iff {P Q : 𝕜[X]}
    {a b : 𝕜} (hlin : P.IsLinearConjugacy Q a b) (n : ℕ) (z : 𝕜) :
    IsIndifferentPeriodicPt Q.eval n (a * z + b) ↔ IsIndifferentPeriodicPt P.eval n z := by
  have hmul : deriv (Q.eval^[n]) (a * z + b) = deriv (P.eval^[n]) z :=
    hlin.periodicMultiplier_eval_eq n z
  simp only [isIndifferentPeriodicPt_iff, isIndifferentFixedPt_iff,
    isFixedPt_eval_iterate_iff_of_isLinearConjugacy hlin, differentiableAt_eval_iterate, hmul]

/-- Affine-linear polynomial conjugacy preserves `Dynamics.IsParabolicPeriodicPt`. -/
theorem _root_.Polynomial.IsLinearConjugacy.isParabolicPeriodicPt_eval_iff {P Q : 𝕜[X]}
    {a b : 𝕜} (hlin : P.IsLinearConjugacy Q a b) (n : ℕ) (z : 𝕜) :
    IsParabolicPeriodicPt Q.eval n (a * z + b) ↔ IsParabolicPeriodicPt P.eval n z := by
  have hmul : deriv (Q.eval^[n]) (a * z + b) = deriv (P.eval^[n]) z :=
    hlin.periodicMultiplier_eval_eq n z
  simp only [isParabolicPeriodicPt_iff, isParabolicFixedPt_iff,
    isFixedPt_eval_iterate_iff_of_isLinearConjugacy hlin, differentiableAt_eval_iterate, hmul]

/-- Affine-linear polynomial conjugacy preserves `Dynamics.IsRepellingPeriodicPt`. -/
theorem _root_.Polynomial.IsLinearConjugacy.isRepellingPeriodicPt_eval_iff {P Q : 𝕜[X]}
    {a b : 𝕜} (hlin : P.IsLinearConjugacy Q a b) (n : ℕ) (z : 𝕜) :
    IsRepellingPeriodicPt Q.eval n (a * z + b) ↔ IsRepellingPeriodicPt P.eval n z := by
  have hmul : deriv (Q.eval^[n]) (a * z + b) = deriv (P.eval^[n]) z :=
    hlin.periodicMultiplier_eval_eq n z
  simp only [isRepellingPeriodicPt_iff, isRepellingFixedPt_iff,
    isFixedPt_eval_iterate_iff_of_isLinearConjugacy hlin, differentiableAt_eval_iterate, hmul]

end ChainRuleAndInvariance

section HierarchyTrichotomyAndWitnesses

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- Every superattracting fixed point is an attracting fixed point. -/
theorem IsSuperattractingFixedPt.isAttractingFixedPt {f : 𝕜 → 𝕜} {z : 𝕜}
    (h : IsSuperattractingFixedPt f z) : IsAttractingFixedPt f z := ⟨h.1, h.2.1, by simp [h.2.2]⟩

/-- Every parabolic fixed point is an indifferent fixed point. -/
theorem IsParabolicFixedPt.isIndifferentFixedPt {f : 𝕜 → 𝕜} {z : 𝕜}
    (h : IsParabolicFixedPt f z) : IsIndifferentFixedPt f z := by
  rcases h with ⟨hfix, hd, m, hm, hpow⟩
  have hnorm : ‖deriv f z‖ ^ m = 1 := by rw [← norm_pow, hpow, norm_one]
  exact ⟨hfix, hd, (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm.ne').mp hnorm⟩

/-- Every superattracting $n$-periodic point is an attracting $n$-periodic point. -/
theorem IsSuperattractingPeriodicPt.isAttractingPeriodicPt {f : 𝕜 → 𝕜} {n : ℕ} {z : 𝕜}
    (h : IsSuperattractingPeriodicPt f n z) : IsAttractingPeriodicPt f n z :=
  ⟨h.1, h.2.isAttractingFixedPt⟩

/-- Every parabolic $n$-periodic point is an indifferent $n$-periodic point. -/
theorem IsParabolicPeriodicPt.isIndifferentPeriodicPt {f : 𝕜 → 𝕜} {n : ℕ} {z : 𝕜}
    (h : IsParabolicPeriodicPt f n z) : IsIndifferentPeriodicPt f n z :=
  ⟨h.1, h.2.isIndifferentFixedPt⟩

/-- Attracting and indifferent fixed points are disjoint. -/
lemma IsAttractingFixedPt.not_isIndifferentFixedPt {f : 𝕜 → 𝕜} {z : 𝕜}
    (h : IsAttractingFixedPt f z) : ¬ IsIndifferentFixedPt f z := fun hi ↦ h.2.2.ne hi.2.2

/-- Attracting and repelling fixed points are disjoint. -/
lemma IsAttractingFixedPt.not_isRepellingFixedPt {f : 𝕜 → 𝕜} {z : 𝕜}
    (h : IsAttractingFixedPt f z) : ¬ IsRepellingFixedPt f z := fun hr ↦ (h.2.2.trans hr.2.2).false

/-- Indifferent and repelling fixed points are disjoint. -/
lemma IsIndifferentFixedPt.not_isRepellingFixedPt {f : 𝕜 → 𝕜} {z : 𝕜}
    (h : IsIndifferentFixedPt f z) : ¬ IsRepellingFixedPt f z := fun hr ↦ hr.2.2.ne h.2.2.symm

/-- Every fixed point $z$ at which $f$ is differentiable is attracting, indifferent, or repelling.
-/
theorem fixedPt_trichotomy {f : 𝕜 → 𝕜} {z : 𝕜} (hz : Function.IsFixedPt f z)
    (hf : DifferentiableAt 𝕜 f z) :
    IsAttractingFixedPt f z ∨ IsIndifferentFixedPt f z ∨ IsRepellingFixedPt f z := by
  rcases lt_trichotomy ‖deriv f z‖ 1 with hlt | heq | hgt
  · exact Or.inl ⟨hz, hf, hlt⟩
  · exact Or.inr (Or.inl ⟨hz, hf, heq⟩)
  · exact Or.inr (Or.inr ⟨hz, hf, hgt⟩)

/-- Every $n$-periodic point $z$ ($n \ge 1$) at which $f^{[n]}$ is differentiable is attracting,
indifferent, or repelling of period $n$. -/
theorem periodicPt_trichotomy {f : 𝕜 → 𝕜} {n : ℕ} {z : 𝕜} (hn : 0 < n)
    (hz : Function.IsPeriodicPt f n z) (hf : DifferentiableAt 𝕜 (f^[n]) z) :
    IsAttractingPeriodicPt f n z ∨ IsIndifferentPeriodicPt f n z ∨ IsRepellingPeriodicPt f n z := by
  rcases fixedPt_trichotomy hz hf with ha | hi | hr
  · exact Or.inl ⟨hn, ha⟩
  · exact Or.inr (Or.inl ⟨hn, hi⟩)
  · exact Or.inr (Or.inr ⟨hn, hr⟩)

/-- Over $\mathbb{C}$, $z \mapsto z^2$ has a superattracting fixed point at $0$. -/
theorem isSuperattractingFixedPt_sq_zero :
    IsSuperattractingFixedPt (fun z : ℂ ↦ z ^ 2) 0 := by
  have hd : HasDerivAt (fun z : ℂ ↦ z ^ 2) 0 0 := by simpa using hasDerivAt_pow 2 (0 : ℂ)
  exact hd.isSuperattractingFixedPt (by simp [Function.IsFixedPt])

/-- Over $\mathbb{C}$, $z \mapsto z / 2$ has an attracting fixed point at $0$. -/
theorem isAttractingFixedPt_div_two_zero :
    IsAttractingFixedPt (fun z : ℂ ↦ z / 2) 0 := by
  have hd : HasDerivAt (fun z : ℂ ↦ z / 2) ((2 : ℂ)⁻¹) 0 := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id (0 : ℂ)).mul_const ((2 : ℂ)⁻¹)
  exact ⟨by simp [Function.IsFixedPt], hd.differentiableAt, hd.deriv.symm ▸ by norm_num⟩

/-- Over $\mathbb{C}$, the fixed point $0$ of $z \mapsto z / 2$ is not superattracting. -/
theorem not_isSuperattractingFixedPt_div_two_zero :
    ¬ IsSuperattractingFixedPt (fun z : ℂ ↦ z / 2) 0 := by
  have hd : HasDerivAt (fun z : ℂ ↦ z / 2) ((2 : ℂ)⁻¹) 0 := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id (0 : ℂ)).mul_const ((2 : ℂ)⁻¹)
  intro h
  have hzero : (2 : ℂ)⁻¹ = 0 := hd.deriv.symm.trans h.deriv_eq_zero
  norm_num at hzero

/-- Over $\mathbb{C}$, $z \mapsto \mathrm{i} z$ has a parabolic fixed point at $0$. -/
theorem isParabolicFixedPt_mul_I_zero :
    IsParabolicFixedPt (fun z : ℂ ↦ Complex.I * z) 0 := by
  have hd : HasDerivAt (fun z : ℂ ↦ Complex.I * z) Complex.I 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_mul Complex.I
  exact ⟨by simp [Function.IsFixedPt], hd.differentiableAt, 4, by decide,
    hd.deriv.symm ▸ Complex.I_pow_four⟩

/-- For every integer $m \ge 1$, $(3 + 4 \mathrm{i})^m = x + y \mathrm{i}$ for rational integers
$x \equiv 3 \pmod{5}$ and $y \equiv 4 \pmod{5}$. -/
theorem exists_int_pow_three_add_four_I_modEq {m : ℕ} (hm : 1 ≤ m) :
    ∃ x y : ℤ, ((3 : ℂ) + 4 * Complex.I) ^ m = (x : ℂ) + (y : ℂ) * Complex.I ∧
      x % 5 = 3 ∧ y % 5 = 4 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  induction k with
  | zero => refine ⟨3, 4, ?_, by omega, by omega⟩; norm_num
  | succ k ih =>
    rcases ih (Nat.succ_le_succ (Nat.zero_le k)) with ⟨x, y, hpow, hx, hy⟩
    refine ⟨3 * x - 4 * y, 4 * x + 3 * y, ?_, by omega, by omega⟩
    rw [pow_succ, hpow]; push_cast
    linear_combination (4 * (y : ℂ)) * Complex.I_sq

/-- Over $\mathbb{C}$, $z \mapsto (\frac{3}{5} + \frac{4}{5}\mathrm{i}) z$ has an indifferent fixed
point at $0$. -/
theorem isIndifferentFixedPt_pythagorean_zero :
    IsIndifferentFixedPt (fun z : ℂ ↦ ((3 / 5 : ℂ) + (4 / 5 : ℂ) * Complex.I) * z) 0 := by
  set ζ : ℂ := (3 / 5 : ℂ) + (4 / 5 : ℂ) * Complex.I
  have hd : HasDerivAt (fun z : ℂ ↦ ζ * z) ζ 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_mul ζ
  refine ⟨by simp [Function.IsFixedPt], hd.differentiableAt, hd.deriv.symm ▸ ?_⟩
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  have hre : ζ.re = 3 / 5 := by simp [ζ]
  have him : ζ.im = 4 / 5 := by simp [ζ]
  rw [hre, him]; norm_num

/-- Over $\mathbb{C}$, the indifferent fixed point $0$ of
$z \mapsto (\frac{3}{5} + \frac{4}{5}\mathrm{i}) z$ is not parabolic. -/
theorem not_isParabolicFixedPt_pythagorean_zero :
    ¬ IsParabolicFixedPt (fun z : ℂ ↦ ((3 / 5 : ℂ) + (4 / 5 : ℂ) * Complex.I) * z) 0 := by
  set ζ : ℂ := (3 / 5 : ℂ) + (4 / 5 : ℂ) * Complex.I
  have hd : HasDerivAt (fun z : ℂ ↦ ζ * z) ζ 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_mul ζ
  rintro ⟨_, _, m, hm, hpow⟩
  rw [hd.deriv] at hpow
  have hmul : ζ * 5 = (3 : ℂ) + 4 * Complex.I := by simp only [ζ]; ring
  have hpow5 : ((3 : ℂ) + 4 * Complex.I) ^ m = (5 : ℂ) ^ m := by
    rw [← hmul, mul_pow, hpow, one_mul]
  rcases exists_int_pow_three_add_four_I_modEq hm with ⟨x, y, hxy, _, hy⟩
  have him := congr_arg Complex.im (hxy.symm.trans hpow5)
  have hlhs : ((x : ℂ) + (y : ℂ) * Complex.I).im = (y : ℝ) := by simp
  have hrhs : ((5 : ℂ) ^ m).im = 0 := by
    rw [← Nat.cast_ofNat, ← Nat.cast_pow, Complex.natCast_im]
  rw [hlhs, hrhs] at him
  have hy0 : y = 0 := Int.cast_eq_zero.mp him
  omega

/-- Over $\mathbb{C}$, $z \mapsto 2 z$ has a repelling fixed point at $0$. -/
theorem isRepellingFixedPt_two_mul_zero :
    IsRepellingFixedPt (fun z : ℂ ↦ 2 * z) 0 := by
  have hd : HasDerivAt (fun z : ℂ ↦ 2 * z) 2 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_mul (2 : ℂ)
  exact ⟨by simp [Function.IsFixedPt], hd.differentiableAt, hd.deriv.symm ▸ by norm_num⟩

/-- Over $\mathbb{C}$, the repelling fixed point $0$ of $z \mapsto 2 z$ is not attracting. -/
theorem not_isAttractingFixedPt_two_mul_zero :
    ¬ IsAttractingFixedPt (fun z : ℂ ↦ 2 * z) 0 := fun h ↦
  h.not_isRepellingFixedPt isRepellingFixedPt_two_mul_zero

/-- Over $\mathbb{C}$, the repelling fixed point $0$ of $z \mapsto 2 z$ is not indifferent. -/
theorem not_isIndifferentFixedPt_two_mul_zero :
    ¬ IsIndifferentFixedPt (fun z : ℂ ↦ 2 * z) 0 := fun h ↦
  h.not_isRepellingFixedPt isRepellingFixedPt_two_mul_zero

/-- Over $\mathbb{C}$, the attracting fixed point $0$ of $z \mapsto z / 2$ is not repelling. -/
theorem not_isRepellingFixedPt_div_two_zero :
    ¬ IsRepellingFixedPt (fun z : ℂ ↦ z / 2) 0 :=
  isAttractingFixedPt_div_two_zero.not_isRepellingFixedPt

end HierarchyTrichotomyAndWitnesses

end Dynamics

end
