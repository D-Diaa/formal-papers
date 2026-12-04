/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.ScalarLaxOleinik.OleinikRegularity
public import PaperLib.Analysis.NonlinearKineticDecoupling.CounterPropRiemann

import PaperLib.Analysis.PDE.ScalarLaxOleinik.VanishingViscosityLimit
import PaperLib.Analysis.PDE.ScalarLaxOleinik.ViscousOleinikBounds
import PaperLib.Analysis.PDE.ScalarLaxOleinik.ViscousUniqueness
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Scalar Conservation Law Vanishing-Viscosity Theorem, Concave Duality, and Sharpness

Proves the Oleĭnik–Kružkov vanishing-viscosity theorem for one-dimensional scalar conservation
laws $\partial_t u + \partial_x f(u) = 0$ with uniformly convex $C^3$ flux under standard Lean
axioms, together with negation-duality equivalences, concave and sequential corollaries, and
base-case and hypothesis-sharpness theorems.

## Main declarations

* `ConservationLaw.isViscousConservationSolutionOn_neg_flux`,
  `ConservationLaw.isViscousConservationSolutionOn_neg_flux_iff`,
  `ConservationLaw.isKruzkovEntropySolution1D_neg_flux`,
  `ConservationLaw.isKruzkovEntropySolution1D_neg_flux_iff`: state-flux negation duality
  $(u, f) \mapsto (-u, s \mapsto -f(-s))$ for classical parabolic viscosity solutions and global
  1D Kružkov entropy solutions under standard Lean axioms.
* `ConservationLaw.oleinik_kruzkov_vanishingViscosity`: unconditional proof under standard Lean
  axioms providing global classical parabolic approximations $u^\varepsilon$ ($\varepsilon > 0$),
  uniqueness among uniformly bounded classical viscous solutions, the $L^\infty$ maximum principle
  $|u^\varepsilon(t, x)| \le M$, the uniform viscous lower Oleĭnik estimate with slope $1 / (c t)$,
  and strong $L^1_{\mathrm{loc}}(\mathbb{R})$ vanishing-viscosity convergence at every $t > 0$ to
  any 1D Kružkov entropy solution.
* `ConservationLaw.oleinik_kruzkov_vanishingViscosity_concave`,
  `ConservationLaw.oleinik_kruzkov_vanishingViscosity_seq`,
  `ConservationLaw.oleinik_kruzkov_vanishingViscosity_concave_seq`: unconditional consequences for
  uniformly concave fluxes ($f'' \le -c$ on $[-M, M]$, yielding upper Oleĭnik regularity) and
  vanishing-viscosity sequences $\varepsilon_n \to 0^+$.
* `ConservationLaw.isViscousConservationSolutionOn_const_oleinik`,
  `ConservationLaw.isViscousConservationSolutionOn_const_vanishingViscosity`: unconditional
  constant-state base-case verification under standard Lean axioms.
* `ConservationLaw.viscousBurgersConcaveShock`,
  `ConservationLaw.viscousBurgersConcaveShock_def`,
  `ConservationLaw.viscousBurgersConcaveShock_apply`,
  `ConservationLaw.isViscousConservationSolutionOn_viscousBurgersConcaveShock`,
  `ConservationLaw.abs_viscousBurgersConcaveShock_le_one`,
  `ConservationLaw.viscousBurgersConcaveShock_not_uniform_lowerOleinik`: explicit smooth stationary
  viscous shock $u^\varepsilon(t, x) = \tanh(x / (2 \varepsilon))$ for the concave Burgers flux
  $f(s) = -s^2 / 2$, refuting any $\varepsilon$-uniform lower Oleĭnik bound without convexity.
* `ConservationLaw.viscousLinearSine`,
  `ConservationLaw.viscousLinearSine_def`,
  `ConservationLaw.viscousLinearSine_apply`,
  `ConservationLaw.isViscousConservationSolutionOn_viscousLinearSine`,
  `ConservationLaw.viscousLinearSine_not_uniform_lowerOleinik`: explicit damped traveling sine
  family for the degenerate convex linear flux $f(s) = s$ ($f'' \equiv 0$), refuting any
  data-independent uniform lower Oleĭnik bound when $c > 0$ is dropped.
-/

public section

noncomputable section

namespace ConservationLaw
open PaperLib.ConservationLaw

open TauCeti.PDE MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

/-! ### Section 1: State-Flux Negation Duality Under Standard Lean Axioms -/

section NegationDuality

private lemma kruzkovFlux_neg_flux (f : ℝ → ℝ) (k z : ℝ) :
    kruzkovFlux (fun s ↦ -f (-s)) k (-z) = kruzkovFlux f (-k) z := by
  rw [kruzkovFlux_apply, kruzkovFlux_apply]
  rcases lt_trichotomy (-z) k with hlt | heq | hgt
  · simp only [not_le.mpr hlt, ↓reduceIte, show -k ≤ z by linarith, neg_neg]; ring
  · simp only [show k ≤ -z by linarith, ↓reduceIte, show -k ≤ z by linarith, neg_neg]
    rw [show z = -k by linarith]; ring
  · simp only [hgt.le, ↓reduceIte, show ¬ -k ≤ z by linarith, neg_neg]; ring

private lemma deriv_deriv_neg_comp_neg_of_contDiff2 {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (s : ℝ) :
    deriv (deriv (fun r ↦ -f (-r))) s = -deriv (deriv f) (-s) := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hf'1_cd : ContDiff ℝ 1 (deriv f) := by
    have h := (contDiff_succ_iff_deriv (n := 1)).mp
      (by simpa [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by norm_num] using hf)
    simpa using h.2.2
  have hf'1 : Differentiable ℝ (deriv f) := hf'1_cd.differentiable one_ne_zero
  have hd1 : deriv (fun r ↦ -f (-r)) = fun r ↦ deriv f (-r) := funext fun r ↦ by
    simpa [Function.comp_def] using ((hf1 (-r)).hasDerivAt.comp r (hasDerivAt_id' r).neg).neg.deriv
  rw [hd1]
  simpa [Function.comp_def] using ((hf'1 (-s)).hasDerivAt.comp s (hasDerivAt_id' s).neg).deriv

/-- Negating the state and reflecting the flux $(u^\varepsilon, f) \mapsto
(-u^\varepsilon, s \mapsto -f(-s))$ preserves `IsViscousConservationSolutionOn`. -/
theorem isViscousConservationSolutionOn_neg_flux {f : ℝ → ℝ} {ε : ℝ} {u₀ : ℝ → ℝ}
    {uε : ℝ → ℝ → ℝ} (hu : IsViscousConservationSolutionOn f ε u₀ uε) :
    IsViscousConservationSolutionOn (fun s ↦ -f (-s)) ε (-u₀) (fun t x ↦ -uε t x) := by
  refine ⟨hu.epsilon_pos, ?_, hu.ae_eq_zero.neg, fun K hK ↦ ?_, fun t ht x ↦ ?_⟩
  · have hunc : Function.uncurry (fun t x ↦ -uε t x) = -(Function.uncurry uε) := by
      ext ⟨t, x⟩; rfl
    rw [hunc]
    exact hu.contDiffOn.neg
  · refine (hu.tendsto_zero hK).congr fun t ↦ ?_
    have hsub : (fun x ↦ -uε t x - (-u₀) x) = -(fun x ↦ uε t x - u₀ x) := by
      ext x; simp only [Pi.neg_apply]; ring
    rw [hsub, eLpNorm_neg]
  · have hpde := hu.pde_eq ht x
    have hdt : deriv (fun s ↦ -uε s x) t = -deriv (fun s ↦ uε s x) t := deriv.neg
    have hflux : (fun y ↦ -f (-(-uε t y))) = fun y ↦ -f (uε t y) := by
      ext y; rw [neg_neg]
    have hdx_f : deriv (fun y ↦ -f (-(-uε t y))) x = -deriv (fun y ↦ f (uε t y)) x := by
      rw [hflux]; exact deriv.neg
    have hd1 : deriv (fun y ↦ -uε t y) = fun y ↦ -deriv (uε t) y := funext fun _ ↦ deriv.neg
    have hd2 : deriv (deriv (fun y ↦ -uε t y)) x = -deriv (deriv (uε t)) x := by
      rw [hd1]; exact deriv.neg
    rw [hdt, hdx_f, hd2, smul_eq_mul]
    rw [smul_eq_mul] at hpde
    linarith

/-- Exact equivalence of `IsViscousConservationSolutionOn` under $(u^\varepsilon, f) \mapsto
(-u^\varepsilon, s \mapsto -f(-s))$. -/
theorem isViscousConservationSolutionOn_neg_flux_iff {f : ℝ → ℝ} {ε : ℝ} {u₀ : ℝ → ℝ}
    {uε : ℝ → ℝ → ℝ} :
    IsViscousConservationSolutionOn (fun s ↦ -f (-s)) ε (-u₀) (fun t x ↦ -uε t x) ↔
      IsViscousConservationSolutionOn f ε u₀ uε := by
  refine ⟨fun h ↦ ?_, isViscousConservationSolutionOn_neg_flux⟩
  have h' := isViscousConservationSolutionOn_neg_flux h
  simpa only [neg_neg] using h'

/-- Negating the state and reflecting the flux $(u, f) \mapsto (-u, s \mapsto -f(-s))$ preserves
`IsKruzkovEntropySolution1D`. -/
theorem isKruzkovEntropySolution1D_neg_flux {f : ℝ → ℝ} {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsKruzkovEntropySolution1D f u₀ u) :
    IsKruzkovEntropySolution1D (fun s ↦ -f (-s)) (-u₀) (fun t x ↦ -u t x) := by
  have hunc : Function.uncurry (fun t x ↦ -u t x) = -(Function.uncurry u) := by
    ext ⟨t, x⟩; rfl
  refine ⟨hunc ▸ hu.memLp_top.neg, fun t ht ↦ (hu.locallyIntegrable ht).neg, hu.ae_eq_zero.neg,
    fun K hK t₀ ht₀ ↦ (hu.tendsto_l1 hK ht₀).congr fun t ↦ ?_,
    hunc ▸ hu.satisfiesKruzkovEntropy1DOn.locallyIntegrableOn.neg, ?_, fun k φ hφ ↦ ?_⟩
  · have hsub : (fun x ↦ -u t x - -u t₀ x) = -(fun x ↦ u t x - u t₀ x) := by
      ext x; simp only [Pi.neg_apply]; ring
    rw [hsub, eLpNorm_neg]
  · have hcomp : (fun s ↦ -f (-s)) ∘ Function.uncurry (fun t x ↦ -u t x) =
        -(f ∘ Function.uncurry u) := by
      ext ⟨t, x⟩; simp [Function.uncurry]
    rw [hcomp]
    exact hu.satisfiesKruzkovEntropy1DOn.locallyIntegrableOn_flux.neg
  · have hint : (fun p : ℝ × ℝ ↦
        |Function.uncurry (fun t x ↦ -u t x) p - k| * deriv (fun s ↦ φ (s, p.2)) p.1 +
          kruzkovFlux (fun s ↦ -f (-s)) k (Function.uncurry (fun t x ↦ -u t x) p) *
            deriv (fun w ↦ φ (p.1, w)) p.2) =
        fun p : ℝ × ℝ ↦
          |Function.uncurry u p - (-k)| * deriv (fun s ↦ φ (s, p.2)) p.1 +
            kruzkovFlux f (-k) (Function.uncurry u p) * deriv (fun w ↦ φ (p.1, w)) p.2 := by
      ext ⟨t, x⟩
      have habs : |-u t x - k| = |u t x - (-k)| := by
        rw [show -u t x - k = -(u t x - (-k)) by ring, abs_neg]
      dsimp only [Function.uncurry]
      rw [habs, kruzkovFlux_neg_flux]
    rw [hint]
    exact hu.satisfiesKruzkovEntropy1DOn.entropy_ineq (-k) hφ

/-- Exact equivalence of `IsKruzkovEntropySolution1D` under $(u, f) \mapsto
(-u, s \mapsto -f(-s))$. -/
theorem isKruzkovEntropySolution1D_neg_flux_iff {f : ℝ → ℝ} {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} :
    IsKruzkovEntropySolution1D (fun s ↦ -f (-s)) (-u₀) (fun t x ↦ -u t x) ↔
      IsKruzkovEntropySolution1D f u₀ u := by
  refine ⟨fun h ↦ ?_, isKruzkovEntropySolution1D_neg_flux⟩
  have h' := isKruzkovEntropySolution1D_neg_flux h
  simpa only [neg_neg] using h'

end NegationDuality

/-! ### Section 2: Oleĭnik–Kružkov Vanishing-Viscosity Theorem and Corollaries -/

section VanishingViscosity

/-- **Oleĭnik–Kružkov vanishing-viscosity theorem for uniformly convex 1D conservation laws.**

Let $f \in C^3(\mathbb{R})$ be uniformly convex on $[-M, M]$ ($M \ge 0$) with $f''(s) \ge c > 0$
for all $s \in [-M, M]$, and let $u_0 \in L^\infty(\mathbb{R})$ satisfy $|u_0(x)| \le M$ almost
everywhere. Then there exists a classical parabolic viscosity family
$(u^\varepsilon)_{\varepsilon > 0}$ solving
$\partial_t u^\varepsilon + \partial_x f(u^\varepsilon) = \varepsilon \partial_{xx} u^\varepsilon$
on $(0, \infty) \times \mathbb{R}$ such that for every $\varepsilon > 0$:
1. $u^\varepsilon$ is a classical parabolic viscosity solution (`IsViscousConservationSolutionOn`)
   attaining $u_0$ in $L^1_{\mathrm{loc}}(\mathbb{R})$ as $t \to 0^+$;
2. $u^\varepsilon$ is unique on $(0, \infty) \times \mathbb{R}$ among all uniformly bounded
   classical parabolic viscosity solutions with initial datum $u_0$;
3. $|u^\varepsilon(t, x)| \le M$ for all $t > 0$ and $x \in \mathbb{R}$;
4. for every $t > 0$, $u^\varepsilon(t, \cdot)$ satisfies the $\varepsilon$-uniform pointwise
   lower Oleĭnik bound with slope $1 / (c t)$;
5. for every global 1D Kružkov entropy solution $u$ of $\partial_t u + \partial_x f(u) = 0$ with
   initial datum $u_0$, every $t > 0$, and every compact set $K \subseteq \mathbb{R}$,
   $\|u^\eta(t, \cdot) - u(t, \cdot)\|_{L^1(K)} \to 0$ as $\eta \to 0^+$.

Published references:
- O. A. Oleĭnik (1957), *"Discontinuous solutions of non-linear differential equations"*,
  *Uspekhi Mat. Nauk* 12(3), 3–73 (AMS Transl. Ser. 2, Vol. 26, 95–172, Lemma 2 & Theorem 1).
- S. N. Kružkov (1970), *"First order quasilinear equations in several independent variables"*,
  *Mat. Sb. (N.S.)* 81(123), 228–255 (§4, Theorem 4).
- C. M. Dafermos (2016), *Hyperbolic Conservation Laws in Continuum Physics*, 4th ed.,
  Grundlehren der mathematischen Wissenschaften 325, Springer, Sections 6.3 & 11.2
  (Theorems 6.3.1 & 11.2.1).
- O. A. Ladyženskaja, V. A. Solonnikov, and N. N. Ural'ceva (1968), *Linear and Quasilinear
  Equations of Parabolic Type*, Translations of Mathematical Monographs 23, AMS, Chapter V, §6
  (Theorem 6.1). -/
theorem oleinik_kruzkov_vanishingViscosity
    {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) {M c : ℝ} (hM : 0 ≤ M) (hc : 0 < c)
    (hconv : ∀ s ∈ Set.Icc (-M) M, c ≤ deriv (deriv f) s)
    {u₀ : ℝ → ℝ} (hu₀ : MemLp u₀ ∞ volume) (hu₀_bdd : ∀ᵐ x ∂volume, |u₀ x| ≤ M) :
    ∃ uε : ℝ → ℝ → ℝ → ℝ, ∀ ε > 0,
      IsViscousConservationSolutionOn f ε u₀ (uε ε) ∧
      (∀ w : ℝ → ℝ → ℝ, IsViscousConservationSolutionOn f ε u₀ w →
        (∃ C : ℝ, ∀ t > 0, ∀ x : ℝ, |w t x| ≤ C) → ∀ t > 0, ∀ x : ℝ, w t x = uε ε t x) ∧
      (∀ t > 0, ∀ x : ℝ, |uε ε t x| ≤ M) ∧
      (∀ t > 0, HasLowerOleinikBound (1 / (c * t)) (uε ε t) 0) ∧
      (∀ u : ℝ → ℝ → ℝ, IsKruzkovEntropySolution1D f u₀ u →
        ∀ t > 0, ∀ K : Set ℝ, IsCompact K →
          Tendsto (fun η ↦ eLpNorm (fun x ↦ uε η t x - u t x) 1 (volume.restrict K))
            (𝓝[>] 0) (𝓝 0)) := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  obtain ⟨uε, huε⟩ := exists_viscousConservationSolutionOn_of_convex hf hM hc hconv hu₀ hu₀_bdd
  refine ⟨uε, fun ε hε ↦ ?_⟩
  obtain ⟨hsol_ε, hbdd_ε, hol_ε⟩ := huε ε hε
  refine ⟨hsol_ε, ?_, hbdd_ε, hol_ε, ?_⟩
  · intro w hw hw_bdd
    exact viscousConservationSolutionOn_unique_of_bdd hf1 hsol_ε hw ⟨M, hbdd_ε⟩ hw_bdd
  · intro u hu t ht K hK
    exact tendsto_l1_vanishingViscosity_of_oleinik hf1 hM hc hu₀ hu₀_bdd
      (fun η hη ↦ (huε η hη).1) (fun η hη ↦ (huε η hη).2.1) (fun η hη ↦ (huε η hη).2.2)
      hu ht hK

/-- **Concave Oleĭnik–Kružkov vanishing-viscosity theorem**: for a $C^3$ flux $f$ satisfying
$f''(s) \le -c < 0$ on $[-M, M]$ ($M \ge 0$) and $u_0 \in L^\infty(\mathbb{R})$ with
$|u_0| \le M$ almost everywhere, the unique bounded classical parabolic viscosity family
$u^\varepsilon$ satisfies $|u^\varepsilon(t, x)| \le M$, the $\varepsilon$-uniform pointwise upper
Oleĭnik bound with slope $1 / (c t)$, and strong $L^1_{\mathrm{loc}}(\mathbb{R})$ convergence as
$\eta \to 0^+$ at every $t > 0$ to any 1D Kružkov entropy solution. -/
theorem oleinik_kruzkov_vanishingViscosity_concave
    {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) {M c : ℝ} (hM : 0 ≤ M) (hc : 0 < c)
    (hconc : ∀ s ∈ Set.Icc (-M) M, deriv (deriv f) s ≤ -c)
    {u₀ : ℝ → ℝ} (hu₀ : MemLp u₀ ∞ volume) (hu₀_bdd : ∀ᵐ x ∂volume, |u₀ x| ≤ M) :
    ∃ uε : ℝ → ℝ → ℝ → ℝ, ∀ ε > 0,
      IsViscousConservationSolutionOn f ε u₀ (uε ε) ∧
      (∀ w : ℝ → ℝ → ℝ, IsViscousConservationSolutionOn f ε u₀ w →
        (∃ C : ℝ, ∀ t > 0, ∀ x : ℝ, |w t x| ≤ C) → ∀ t > 0, ∀ x : ℝ, w t x = uε ε t x) ∧
      (∀ t > 0, ∀ x : ℝ, |uε ε t x| ≤ M) ∧
      (∀ t > 0, HasUpperOleinikBound (1 / (c * t)) (uε ε t) 0) ∧
      (∀ u : ℝ → ℝ → ℝ, IsKruzkovEntropySolution1D f u₀ u →
        ∀ t > 0, ∀ K : Set ℝ, IsCompact K →
          Tendsto (fun η ↦ eLpNorm (fun x ↦ uε η t x - u t x) 1 (volume.restrict K))
            (𝓝[>] 0) (𝓝 0)) := by
  let g : ℝ → ℝ := fun s ↦ -f (-s)
  have hg : ContDiff ℝ 3 g := (hf.comp contDiff_neg).neg
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have hg_conv : ∀ s ∈ Set.Icc (-M) M, c ≤ deriv (deriv g) s := fun s hs ↦ by
    rw [deriv_deriv_neg_comp_neg_of_contDiff2 hf2 s]
    linarith [hconc (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩]
  have hv₀_bdd : ∀ᵐ x ∂volume, |(-u₀) x| ≤ M :=
    hu₀_bdd.mono fun x hx ↦ by simpa only [Pi.neg_apply, abs_neg] using hx
  obtain ⟨vε, hvε⟩ := oleinik_kruzkov_vanishingViscosity hg hM hc hg_conv hu₀.neg hv₀_bdd
  refine ⟨fun ε t x ↦ -vε ε t x, fun ε hε ↦ ?_⟩
  obtain ⟨hv_sol, hv_uniq, hv_bdd, hv_ol, hv_l1⟩ := hvε ε hε
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hsol := isViscousConservationSolutionOn_neg_flux hv_sol
    simpa only [g, neg_neg] using hsol
  · intro w hw ⟨C, hC⟩ t ht x
    have hw_neg : IsViscousConservationSolutionOn g ε (-u₀) (fun s y ↦ -w s y) :=
      isViscousConservationSolutionOn_neg_flux hw
    have hC_neg : ∃ C' : ℝ, ∀ s > 0, ∀ y : ℝ, |-w s y| ≤ C' :=
      ⟨C, fun s hs y ↦ by simpa only [abs_neg] using hC s hs y⟩
    have heq := hv_uniq (fun s y ↦ -w s y) hw_neg hC_neg t ht x
    linarith
  · intro t ht x
    simpa only [abs_neg] using hv_bdd t ht x
  · intro t ht
    exact (hv_ol t ht).neg
  · intro u hu t ht K hK
    have hu_neg : IsKruzkovEntropySolution1D g (-u₀) (fun s y ↦ -u s y) :=
      isKruzkovEntropySolution1D_neg_flux hu
    refine (hv_l1 (fun s y ↦ -u s y) hu_neg t ht K hK).congr fun η ↦ ?_
    have hsub : (fun x ↦ vε η t x - -u t x) = -(fun x ↦ -vε η t x - u t x) := by
      ext x; simp only [Pi.neg_apply]; ring
    rw [hsub, eLpNorm_neg]

/-- Sequential extraction corollary of `oleinik_kruzkov_vanishingViscosity` along any positive
sequence $\varepsilon_n \to 0$. -/
theorem oleinik_kruzkov_vanishingViscosity_seq
    {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) {M c : ℝ} (hM : 0 ≤ M) (hc : 0 < c)
    (hconv : ∀ s ∈ Set.Icc (-M) M, c ≤ deriv (deriv f) s)
    {u₀ : ℝ → ℝ} (hu₀ : MemLp u₀ ∞ volume) (hu₀_bdd : ∀ᵐ x ∂volume, |u₀ x| ≤ M)
    {ε_n : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε_n n) (hε_lim : Tendsto ε_n atTop (𝓝 0)) :
    ∃ u_n : ℕ → ℝ → ℝ → ℝ,
      (∀ n, IsViscousConservationSolutionOn f (ε_n n) u₀ (u_n n)) ∧
      (∀ n (w : ℝ → ℝ → ℝ), IsViscousConservationSolutionOn f (ε_n n) u₀ w →
        (∃ C : ℝ, ∀ t > 0, ∀ x : ℝ, |w t x| ≤ C) → ∀ t > 0, ∀ x : ℝ, w t x = u_n n t x) ∧
      (∀ n, ∀ t > 0, ∀ x : ℝ, |u_n n t x| ≤ M) ∧
      (∀ n, ∀ t > 0, HasLowerOleinikBound (1 / (c * t)) (u_n n t) 0) ∧
      (∀ u : ℝ → ℝ → ℝ, IsKruzkovEntropySolution1D f u₀ u →
        ∀ t > 0, ∀ K : Set ℝ, IsCompact K →
          Tendsto (fun n ↦ eLpNorm (fun x ↦ u_n n t x - u t x) 1 (volume.restrict K))
            atTop (𝓝 0)) := by
  obtain ⟨uε, huε⟩ := oleinik_kruzkov_vanishingViscosity hf hM hc hconv hu₀ hu₀_bdd
  have hε_gt : Tendsto ε_n atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hε_lim, Filter.Eventually.of_forall hε_pos⟩
  refine ⟨fun n ↦ uε (ε_n n),
    fun n ↦ (huε (ε_n n) (hε_pos n)).1,
    fun n ↦ (huε (ε_n n) (hε_pos n)).2.1,
    fun n ↦ (huε (ε_n n) (hε_pos n)).2.2.1,
    fun n ↦ (huε (ε_n n) (hε_pos n)).2.2.2.1,
    fun u hu t ht K hK ↦ ((huε 1 zero_lt_one).2.2.2.2 u hu t ht K hK).comp hε_gt⟩

/-- Sequential extraction corollary of `oleinik_kruzkov_vanishingViscosity_concave` along any
positive sequence $\varepsilon_n \to 0$. -/
theorem oleinik_kruzkov_vanishingViscosity_concave_seq
    {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) {M c : ℝ} (hM : 0 ≤ M) (hc : 0 < c)
    (hconc : ∀ s ∈ Set.Icc (-M) M, deriv (deriv f) s ≤ -c)
    {u₀ : ℝ → ℝ} (hu₀ : MemLp u₀ ∞ volume) (hu₀_bdd : ∀ᵐ x ∂volume, |u₀ x| ≤ M)
    {ε_n : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε_n n) (hε_lim : Tendsto ε_n atTop (𝓝 0)) :
    ∃ u_n : ℕ → ℝ → ℝ → ℝ,
      (∀ n, IsViscousConservationSolutionOn f (ε_n n) u₀ (u_n n)) ∧
      (∀ n (w : ℝ → ℝ → ℝ), IsViscousConservationSolutionOn f (ε_n n) u₀ w →
        (∃ C : ℝ, ∀ t > 0, ∀ x : ℝ, |w t x| ≤ C) → ∀ t > 0, ∀ x : ℝ, w t x = u_n n t x) ∧
      (∀ n, ∀ t > 0, ∀ x : ℝ, |u_n n t x| ≤ M) ∧
      (∀ n, ∀ t > 0, HasUpperOleinikBound (1 / (c * t)) (u_n n t) 0) ∧
      (∀ u : ℝ → ℝ → ℝ, IsKruzkovEntropySolution1D f u₀ u →
        ∀ t > 0, ∀ K : Set ℝ, IsCompact K →
          Tendsto (fun n ↦ eLpNorm (fun x ↦ u_n n t x - u t x) 1 (volume.restrict K))
            atTop (𝓝 0)) := by
  obtain ⟨uε, huε⟩ := oleinik_kruzkov_vanishingViscosity_concave hf hM hc hconc hu₀ hu₀_bdd
  have hε_gt : Tendsto ε_n atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hε_lim, Filter.Eventually.of_forall hε_pos⟩
  refine ⟨fun n ↦ uε (ε_n n),
    fun n ↦ (huε (ε_n n) (hε_pos n)).1,
    fun n ↦ (huε (ε_n n) (hε_pos n)).2.1,
    fun n ↦ (huε (ε_n n) (hε_pos n)).2.2.1,
    fun n ↦ (huε (ε_n n) (hε_pos n)).2.2.2.1,
    fun u hu t ht K hK ↦ ((huε 1 zero_lt_one).2.2.2.2 u hu t ht K hK).comp hε_gt⟩

end VanishingViscosity

/-! ### Section 3: Base Cases and Sharpness Witnesses Under Standard Lean Axioms -/

section BaseCasesAndSharpness

private lemma eLpNorm_sub_eq_zero_of_ae_eq {u v : ℝ → ℝ} (huv : u =ᵐ[volume] v) (K : Set ℝ) :
    eLpNorm (fun x ↦ u x - v x) 1 (volume.restrict K) = 0 := by
  have haeK : (fun x ↦ u x - v x) =ᵐ[volume.restrict K] 0 :=
    (ae_restrict_of_ae huv).mono fun x hx ↦ by simp [hx]
  rw [eLpNorm_congr_ae haeK, eLpNorm_zero]

/-- **Unconditional constant-state base case**: for any flux $f \colon \mathbb{R} \to \mathbb{R}$,
any $M, c, a \in \mathbb{R}$ with $c > 0$ and $|a| \le M$, and almost-everywhere constant initial
datum $u_0 =^{\mathrm{a.e.}} a$, the constant family $u^\varepsilon(t, x) \equiv a$ satisfies
`IsViscousConservationSolutionOn`, the $L^\infty$ bound $|u^\varepsilon(t, x)| \le M$, the lower
Oleĭnik bound with slope $1 / (c t)$, and zero $L^1(K)$ error on every set $K \subseteq \mathbb{R}$
under standard Lean axioms. -/
theorem isViscousConservationSolutionOn_const_oleinik (f : ℝ → ℝ) {M c a : ℝ}
    (hc : 0 < c) (ha : |a| ≤ M) {u₀ : ℝ → ℝ}
    (hu₀ : u₀ =ᵐ[volume] fun _ ↦ a) {ε : ℝ} (hε : 0 < ε) :
    IsViscousConservationSolutionOn f ε u₀ (fun _ _ ↦ a) ∧
      (∀ t > 0, ∀ x : ℝ, |(fun (_ _ : ℝ) ↦ a) t x| ≤ M) ∧
      (∀ t > 0, HasLowerOleinikBound (1 / (c * t)) ((fun (_ _ : ℝ) ↦ a) t) 0) ∧
      (∀ K : Set ℝ, ∀ t : ℝ,
        eLpNorm (fun x ↦ (fun (_ _ : ℝ) ↦ a) t x - a) 1 (volume.restrict K) = 0) := by
  refine ⟨⟨hε, contDiffOn_const, hu₀.symm, fun K _ ↦ ?_, fun t _ x ↦ ?_⟩,
    fun _ _ _ ↦ ha, fun t ht x₁ x₂ hx ↦ ?_, fun K _ ↦ by simp⟩
  · have hzero : (fun t : ℝ ↦ eLpNorm (fun x ↦ a - u₀ x) 1 (volume.restrict K)) = fun _ ↦ 0 :=
      funext fun _ ↦ eLpNorm_sub_eq_zero_of_ae_eq hu₀.symm K
    rw [hzero]
    exact tendsto_const_nhds
  · have hd0 : deriv (fun _ : ℝ ↦ a) = fun _ ↦ (0 : ℝ) := funext fun y ↦ deriv_const y a
    simp [deriv_const, hd0]
  · have hpos : 0 ≤ 1 / (c * t) * (x₂ - x₁) :=
      mul_nonneg (one_div_nonneg.mpr (mul_pos hc ht).le) (sub_pos.mpr hx).le
    linarith

/-- **Unconditional constant-state vanishing-viscosity convergence**: for any $C^1$ flux $f$,
$c > 0$, $|a| \le M$, and $u_0 =^{\mathrm{a.e.}} a$, the constant family
$u^\varepsilon(t, x) \equiv a$ satisfies all viscous, maximum-principle, Oleĭnik, and Kružkov
entropy $L^1_{\mathrm{loc}}(\mathbb{R})$ convergence properties under standard Lean axioms. -/
theorem isViscousConservationSolutionOn_const_vanishingViscosity {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) {M c a : ℝ} (hc : 0 < c) (ha : |a| ≤ M)
    {u₀ : ℝ → ℝ} (hu₀ : u₀ =ᵐ[volume] fun _ ↦ a) :
    let uε : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ a
    ∀ ε > 0,
      IsViscousConservationSolutionOn f ε u₀ (uε ε) ∧
      (∀ t > 0, ∀ x : ℝ, |uε ε t x| ≤ M) ∧
      (∀ t > 0, HasLowerOleinikBound (1 / (c * t)) (uε ε t) 0) ∧
      (∀ u : ℝ → ℝ → ℝ, IsKruzkovEntropySolution1D f u₀ u →
        ∀ t > 0, ∀ K : Set ℝ, IsCompact K →
          Tendsto (fun η ↦ eLpNorm (fun x ↦ uε η t x - u t x) 1 (volume.restrict K))
            (𝓝[>] 0) (𝓝 0)) := by
  intro uε ε hε
  obtain ⟨hvisc, hbdd, hol, _⟩ := isViscousConservationSolutionOn_const_oleinik f hc ha hu₀ hε
  refine ⟨hvisc, hbdd, hol, fun u hu t ht K _ ↦ ?_⟩
  have hconst_sol : IsKruzkovEntropySolution1D f u₀ (fun _ _ ↦ a) := by
    have hc0 := isKruzkovEntropySolution1D_const f a
    exact ⟨hc0.memLp_top, fun s hs ↦ hc0.locallyIntegrable hs, hc0.ae_eq_zero.trans hu₀.symm,
      fun L hL t₀ ht₀ ↦ hc0.tendsto_l1 hL ht₀, hc0.satisfiesKruzkovEntropy1DOn⟩
  have hu₀_mlp : MemLp u₀ ∞ volume :=
    (memLp_top_const a).ae_eq hu₀.symm
  have hae : u t =ᵐ[volume] fun _ ↦ a :=
    kruzkov1D_uniqueness_ae hf hu₀_mlp hconst_sol hu ht.le
  have hzero : (fun η : ℝ ↦ eLpNorm (fun x ↦ uε η t x - u t x) 1 (volume.restrict K)) =
      fun _ ↦ 0 := funext fun _ ↦ eLpNorm_sub_eq_zero_of_ae_eq hae.symm K
  rw [hzero]
  exact tendsto_const_nhds

/-- Stationary classical viscous shock profile $u^\varepsilon(t, x) = \tanh(x / (2 \varepsilon))$
for the concave Burgers conservation law
$\partial_t u + \partial_x(-u^2 / 2) = \varepsilon \partial_{xx} u$. -/
def viscousBurgersConcaveShock (ε _ x : ℝ) : ℝ :=
  Real.tanh (x / (2 * ε))

/-- Definitional unfolding of `viscousBurgersConcaveShock`. -/
theorem viscousBurgersConcaveShock_def :
    viscousBurgersConcaveShock = fun ε _ x ↦ Real.tanh (x / (2 * ε)) := by rfl

/-- Pointwise evaluation of `viscousBurgersConcaveShock`. -/
@[simp, grind =]
theorem viscousBurgersConcaveShock_apply (ε t x : ℝ) :
    viscousBurgersConcaveShock ε t x = Real.tanh (x / (2 * ε)) := by rfl

private lemma abs_tanh_le_one (z : ℝ) : |Real.tanh z| ≤ 1 := by
  have hpos1 : 0 < 1 + Real.tanh z := by
    rw [Real.one_add_tanh]; exact div_pos (Real.exp_pos z) (Real.cosh_pos z)
  have hpos2 : 0 < 1 - Real.tanh z := by
    rw [Real.one_sub_tanh]; exact div_pos (Real.exp_pos (-z)) (Real.cosh_pos z)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma hasDerivAt_tanh_sub_sq (z : ℝ) :
    HasDerivAt Real.tanh (1 - Real.tanh z ^ 2) z := by
  rw [Real.one_sub_tanh_sq]
  exact Real.hasDerivAt_tanh z

/-- Uniform $L^\infty$ bound `|viscousBurgersConcaveShock ε t x| ≤ 1` for all `ε, t, x : ℝ`. -/
theorem abs_viscousBurgersConcaveShock_le_one (ε t x : ℝ) :
    |viscousBurgersConcaveShock ε t x| ≤ 1 :=
  abs_tanh_le_one (x / (2 * ε))

/-- For every $\varepsilon > 0$, `viscousBurgersConcaveShock ε` is a classical parabolic viscosity
solution for the concave Burgers flux $f(s) = -s^2 / 2$. -/
theorem isViscousConservationSolutionOn_viscousBurgersConcaveShock {ε : ℝ} (hε : 0 < ε) :
    IsViscousConservationSolutionOn (fun s ↦ -s ^ 2 / 2) ε
      (viscousBurgersConcaveShock ε 0) (viscousBurgersConcaveShock ε) := by
  have hcd : ContDiff ℝ 2 (Function.uncurry (viscousBurgersConcaveShock ε)) :=
    Real.contDiff_tanh.comp (contDiff_snd.div_const (2 * ε))
  refine ⟨hε, hcd.contDiffOn, Filter.EventuallyEq.rfl, fun K _ ↦ ?_, fun t _ x ↦ ?_⟩
  · simp [viscousBurgersConcaveShock]
  · let a : ℝ := (2 * ε)⁻¹
    have ha_eq : ∀ y : ℝ, y / (2 * ε) = a * y := fun y ↦ by dsimp only [a]; ring
    have hd1_raw : ∀ y : ℝ, HasDerivAt (fun z : ℝ ↦ Real.tanh (a * z))
        (a * (1 - Real.tanh (a * y) ^ 2)) y := fun y ↦ by
      have hlin : HasDerivAt (fun z : ℝ ↦ a * z) a y := by
        simpa only [mul_one] using (hasDerivAt_id' y).const_mul a
      have h := (hasDerivAt_tanh_sub_sq (a * y)).comp y hlin
      exact h.congr_deriv (by ring)
    have hfun_eq : viscousBurgersConcaveShock ε t = fun y : ℝ ↦ Real.tanh (a * y) :=
      funext fun y ↦ by dsimp only [viscousBurgersConcaveShock]; rw [ha_eq y]
    have hd1 : ∀ y : ℝ, HasDerivAt (viscousBurgersConcaveShock ε t)
        (a * (1 - Real.tanh (a * y) ^ 2)) y := fun y ↦ by
      rw [hfun_eq]; exact hd1_raw y
    have hderiv1 : deriv (viscousBurgersConcaveShock ε t) =
        fun y ↦ a * (1 - Real.tanh (a * y) ^ 2) := funext fun y ↦ (hd1 y).deriv
    have hd_flux : HasDerivAt (fun y ↦ -(viscousBurgersConcaveShock ε t y) ^ 2 / 2)
        (-(Real.tanh (a * x) * (a * (1 - Real.tanh (a * x) ^ 2)))) x := by
      have hsq := ((hd1 x).pow 2).neg.div_const 2
      refine hsq.congr_deriv ?_
      simp only [viscousBurgersConcaveShock, ha_eq x]
      ring
    have hd2 : HasDerivAt (deriv (viscousBurgersConcaveShock ε t))
        (a * (-(2 * Real.tanh (a * x) * (a * (1 - Real.tanh (a * x) ^ 2))))) x := by
      rw [hderiv1]
      have h_sub : HasDerivAt (fun y : ℝ ↦ 1 - Real.tanh (a * y) ^ 2)
          (-(2 * Real.tanh (a * x) * (a * (1 - Real.tanh (a * x) ^ 2)))) x := by
        have hp := (hasDerivAt_const x (1 : ℝ)).sub ((hd1_raw x).pow 2)
        exact hp.congr_deriv (by ring)
      exact h_sub.const_mul a
    have hdt : deriv (fun s ↦ viscousBurgersConcaveShock ε s x) t = 0 :=
      deriv_const t (Real.tanh (x / (2 * ε)))
    rw [hdt, hd_flux.deriv, hd2.deriv, zero_add, smul_eq_mul]
    have hε_ne : ε ≠ 0 := hε.ne'
    dsimp only [a]
    field_simp

/-- **Hypothesis-sharpness #1 (necessity of flux convexity $f'' \ge c > 0$)**: for the concave
Burgers flux $f(s) = -s^2 / 2$ ($f \in C^3(\mathbb{R})$ with $f''(s) = -1 < 0$), every member of
`viscousBurgersConcaveShock` is a classical parabolic viscosity solution bounded by $1$ in
$L^\infty$, yet for **every** slope $K \in \mathbb{R}$ there exists $\varepsilon > 0$ such that
`viscousBurgersConcaveShock ε 1` fails `HasLowerOleinikBound K · 0`. -/
theorem viscousBurgersConcaveShock_not_uniform_lowerOleinik :
    ContDiff ℝ 3 (fun s : ℝ ↦ -s ^ 2 / 2) ∧
      (∀ ε > 0, IsViscousConservationSolutionOn (fun s ↦ -s ^ 2 / 2) ε
        (viscousBurgersConcaveShock ε 0) (viscousBurgersConcaveShock ε) ∧
        ∀ t x : ℝ, |viscousBurgersConcaveShock ε t x| ≤ 1) ∧
      ∀ K : ℝ, ∃ ε > 0, ¬ HasLowerOleinikBound K (viscousBurgersConcaveShock ε 1) 0 := by
  refine ⟨((contDiff_id.pow 2).neg).div_const 2,
    fun ε hε ↦ ⟨isViscousConservationSolutionOn_viscousBurgersConcaveShock hε,
      abs_viscousBurgersConcaveShock_le_one ε⟩,
    fun K ↦ ?_⟩
  have htanh1 : 0 < Real.tanh 1 := by
    have h0 : Real.tanh 0 = 0 := by simp [Real.tanh_eq_sinh_div_cosh]
    rw [← h0]
    exact Real.tanh_lt_tanh_iff.mpr zero_lt_one
  let ε : ℝ := Real.tanh 1 / (4 * (max K 0 + 1))
  have hε : 0 < ε := div_pos htanh1 (by positivity)
  refine ⟨ε, hε, fun hol ↦ ?_⟩
  have hstep := hol 0 (2 * ε) (by positivity)
  have hx2 : (2 * ε) / (2 * ε) = 1 := div_self (by positivity)
  simp only [viscousBurgersConcaveShock_apply, zero_div, Real.tanh_eq_sinh_div_cosh,
    Real.sinh_zero, hx2, sub_zero, add_zero] at hstep
  rw [← Real.tanh_eq_sinh_div_cosh] at hstep
  have hle1 : K * (2 * ε) ≤ max K 0 * (2 * ε) :=
    mul_le_mul_of_nonneg_right (le_max_left K 0) (by positivity)
  have hlt2 : max K 0 * (2 * ε) < Real.tanh 1 := by
    have hrew : max K 0 * (2 * ε) = Real.tanh 1 * (max K 0 / (2 * (max K 0 + 1))) := by
      dsimp only [ε]; field_simp; ring
    rw [hrew]
    have hfrac : max K 0 / (2 * (max K 0 + 1)) < 1 :=
      (div_lt_one (by positivity)).mpr (by linarith [le_max_right K 0])
    nlinarith
  linarith

/-- Damped traveling sine solution $u_{\varepsilon, \nu}(t, x) =
e^{-\varepsilon \nu^2 t} \sin(\nu (x - t))$ for the linear advection-diffusion equation
$\partial_t u + \partial_x u = \varepsilon \partial_{xx} u$. -/
def viscousLinearSine (freq ε t x : ℝ) : ℝ :=
  Real.exp (-ε * freq ^ 2 * t) * Real.sin (freq * (x - t))

/-- Definitional unfolding of `viscousLinearSine`. -/
theorem viscousLinearSine_def :
    viscousLinearSine = fun freq ε t x ↦
      Real.exp (-ε * freq ^ 2 * t) * Real.sin (freq * (x - t)) := by rfl

/-- Pointwise evaluation of `viscousLinearSine`. -/
@[simp, grind =]
theorem viscousLinearSine_apply (freq ε t x : ℝ) :
    viscousLinearSine freq ε t x = Real.exp (-ε * freq ^ 2 * t) * Real.sin (freq * (x - t)) := by
  rfl

private lemma norm_viscousLinearSine_sub_le (freq ε t x : ℝ) :
    ‖viscousLinearSine freq ε t x - Real.sin (freq * x)‖ ≤
      |Real.exp (-ε * freq ^ 2 * t) - 1| + |Real.cos (freq * t) - 1| + |Real.sin (freq * t)| := by
  rw [Real.norm_eq_abs]
  have hrew : viscousLinearSine freq ε t x - Real.sin (freq * x) =
      (Real.exp (-ε * freq ^ 2 * t) - 1) * Real.sin (freq * (x - t)) +
        (Real.sin (freq * x) * (Real.cos (freq * t) - 1) +
          -(Real.cos (freq * x) * Real.sin (freq * t))) := by
    dsimp only [viscousLinearSine]
    rw [show freq * (x - t) = freq * x - freq * t by ring, Real.sin_sub]
    ring
  rw [hrew]
  have h1 : |(Real.exp (-ε * freq ^ 2 * t) - 1) * Real.sin (freq * (x - t))| ≤
      |Real.exp (-ε * freq ^ 2 * t) - 1| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  have h2 : |Real.sin (freq * x) * (Real.cos (freq * t) - 1)| ≤ |Real.cos (freq * t) - 1| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)
  have h3 : |-(Real.cos (freq * x) * Real.sin (freq * t))| ≤ |Real.sin (freq * t)| := by
    rw [abs_neg, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)
  have h23 := (abs_add_le (Real.sin (freq * x) * (Real.cos (freq * t) - 1))
    (-(Real.cos (freq * x) * Real.sin (freq * t)))).trans (add_le_add h2 h3)
  exact (abs_add_le _ _).trans (by linarith)

/-- For every frequency `freq : ℝ` and viscosity $\varepsilon > 0$, `viscousLinearSine freq ε`
solves `IsViscousConservationSolutionOn id ε (fun x ↦ Real.sin (freq * x))` with
$\varepsilon$-independent bounded initial datum $u_0(x) = \sin(\mathrm{freq} \cdot x)$. -/
theorem isViscousConservationSolutionOn_viscousLinearSine (freq : ℝ) {ε : ℝ} (hε : 0 < ε) :
    IsViscousConservationSolutionOn id ε (fun x ↦ Real.sin (freq * x))
      (viscousLinearSine freq ε) := by
  have hcd : ContDiff ℝ 2 (Function.uncurry (viscousLinearSine freq ε)) := by
    have hexp : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ Real.exp (-ε * freq ^ 2 * p.1)) :=
      Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst)
    have hsin : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ Real.sin (freq * (p.2 - p.1))) :=
      Real.contDiff_sin.comp (contDiff_const.mul (contDiff_snd.sub contDiff_fst))
    exact hexp.mul hsin
  refine ⟨hε, hcd.contDiffOn, Filter.Eventually.of_forall fun x ↦ by simp [viscousLinearSine],
    fun K hK ↦ ?_, fun t _ x ↦ ?_⟩
  · let b : ℝ → ℝ := fun t ↦
      |Real.exp (-ε * freq ^ 2 * t) - 1| + |Real.cos (freq * t) - 1| + |Real.sin (freq * t)|
    have hb_cont : Continuous b := by fun_prop
    have hb0 : b 0 = 0 := by simp [b]
    have hub : ∀ t : ℝ,
        eLpNorm (fun x ↦ viscousLinearSine freq ε t x - Real.sin (freq * x)) 1
          (volume.restrict K) ≤ volume K * ENNReal.ofReal (b t) := fun t ↦ by
      have hcont_t : Continuous (fun x ↦ viscousLinearSine freq ε t x - Real.sin (freq * x)) := by
        dsimp only [viscousLinearSine]; fun_prop
      have hle := eLpNorm_le_of_ae_bound (μ := volume.restrict K) (p := 1)
        hcont_t.aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ norm_viscousLinearSine_sub_le freq ε t x)
      simpa [Measure.restrict_apply_univ, b] using hle
    have hlim_b : Tendsto (fun t ↦ volume K * ENNReal.ofReal (b t)) (𝓝 0) (𝓝 0) := by
      have hof : Tendsto (fun t ↦ ENNReal.ofReal (b t)) (𝓝 0) (𝓝 0) := by
        have h0 := (ENNReal.continuous_ofReal.comp hb_cont).tendsto 0
        simpa [Function.comp_def, hb0] using h0
      simpa using ENNReal.Tendsto.const_mul hof (Or.inr hK.measure_lt_top.ne)
    exact (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_b
      (fun _ ↦ bot_le) hub).mono_left nhdsWithin_le_nhds
  · have hdt : HasDerivAt (fun s ↦ viscousLinearSine freq ε s x)
        ((-ε * freq ^ 2 * Real.exp (-ε * freq ^ 2 * t)) * Real.sin (freq * (x - t)) +
          Real.exp (-ε * freq ^ 2 * t) * (-freq * Real.cos (freq * (x - t)))) t := by
      have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-ε * freq ^ 2 * s))
          (-ε * freq ^ 2 * Real.exp (-ε * freq ^ 2 * t)) t := by
        have hlin : HasDerivAt (fun s : ℝ ↦ -ε * freq ^ 2 * s) (-ε * freq ^ 2) t := by
          simpa only [mul_one] using (hasDerivAt_id' t).const_mul (-ε * freq ^ 2)
        change HasDerivAt (Real.exp ∘ fun s : ℝ ↦ -ε * freq ^ 2 * s) _ t
        exact ((Real.hasDerivAt_exp _).comp t hlin).congr_deriv (by ring)
      have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (freq * (x - s)))
          (-freq * Real.cos (freq * (x - t))) t := by
        have hlin : HasDerivAt (fun s : ℝ ↦ freq * (x - s)) (-freq) t := by
          have hs : HasDerivAt (fun s : ℝ ↦ x - s) (-1) t :=
            ((hasDerivAt_const t x).sub (hasDerivAt_id' t)).congr_deriv (by ring)
          exact (hs.const_mul freq).congr_deriv (by ring)
        change HasDerivAt (Real.sin ∘ fun s : ℝ ↦ freq * (x - s)) _ t
        exact ((Real.hasDerivAt_sin _).comp t hlin).congr_deriv (by ring)
      exact hexp.mul hsin
    have hdx : ∀ y : ℝ, HasDerivAt (viscousLinearSine freq ε t)
        (Real.exp (-ε * freq ^ 2 * t) * (freq * Real.cos (freq * (y - t)))) y := fun y ↦ by
      have hlin : HasDerivAt (fun z : ℝ ↦ freq * (z - t)) freq y := by
        simpa only [mul_one] using ((hasDerivAt_id' y).sub_const t).const_mul freq
      have hsin : HasDerivAt (fun z : ℝ ↦ Real.sin (freq * (z - t)))
          (freq * Real.cos (freq * (y - t))) y := by
        change HasDerivAt (Real.sin ∘ fun z : ℝ ↦ freq * (z - t)) _ y
        exact ((Real.hasDerivAt_sin (freq * (y - t))).comp y hlin).congr_deriv (by ring)
      exact hsin.const_mul (Real.exp (-ε * freq ^ 2 * t))
    have hderiv1 : deriv (viscousLinearSine freq ε t) =
        fun y ↦ Real.exp (-ε * freq ^ 2 * t) * (freq * Real.cos (freq * (y - t))) :=
      funext fun y ↦ (hdx y).deriv
    have hdxx : HasDerivAt (deriv (viscousLinearSine freq ε t))
        (Real.exp (-ε * freq ^ 2 * t) * (-freq ^ 2 * Real.sin (freq * (x - t)))) x := by
      rw [hderiv1]
      have hlin : HasDerivAt (fun z : ℝ ↦ freq * (z - t)) freq x := by
        simpa only [mul_one] using ((hasDerivAt_id' x).sub_const t).const_mul freq
      have hcos : HasDerivAt (fun z : ℝ ↦ Real.cos (freq * (z - t)))
          (-Real.sin (freq * (x - t)) * freq) x := by
        change HasDerivAt (Real.cos ∘ fun z : ℝ ↦ freq * (z - t)) _ x
        exact (Real.hasDerivAt_cos (freq * (x - t))).comp x hlin
      exact ((hcos.const_mul freq).const_mul (Real.exp (-ε * freq ^ 2 * t))).congr_deriv (by ring)
    have hid : (fun y ↦ id (viscousLinearSine freq ε t y)) = viscousLinearSine freq ε t := rfl
    rw [hdt.deriv, hid, (hdx x).deriv, hdxx.deriv, smul_eq_mul]
    ring

/-- **Hypothesis-sharpness #2 (necessity of strict convexity $c > 0$)**: the linear flux
$f(s) = s$ is $C^3$ and convex ($f'' \equiv 0$, failing only $c > 0$), yet at $t = 1$ there is no
uniform slope bound $K \in \mathbb{R}$ valid across unit-bounded smooth initial data
$|u_0(x)| \le 1$ and $\varepsilon > 0$. -/
theorem viscousLinearSine_not_uniform_lowerOleinik :
    ContDiff ℝ 3 (id : ℝ → ℝ) ∧ (∀ s : ℝ, 0 ≤ deriv (deriv (id : ℝ → ℝ)) s) ∧
      ∀ K : ℝ, ∃ (u₀ : ℝ → ℝ) (ε : ℝ) (uε : ℝ → ℝ → ℝ),
        MemLp u₀ ∞ volume ∧ (∀ᵐ x ∂volume, |u₀ x| ≤ 1) ∧ 0 < ε ∧
        IsViscousConservationSolutionOn id ε u₀ uε ∧
        (∀ t ≥ 0, ∀ x : ℝ, |uε t x| ≤ 1) ∧
        ¬ HasLowerOleinikBound K (uε 1) 0 := by
  refine ⟨contDiff_id, fun s ↦ ?_, fun K ↦ ?_⟩
  · have hd1 : deriv (id : ℝ → ℝ) = fun _ ↦ (1 : ℝ) := funext fun y ↦ deriv_id y
    rw [hd1, deriv_const]
  · let freq : ℝ := Real.pi * Real.exp 1 * (max K 0 + 1)
    have hpi : 0 < Real.pi := Real.pi_pos
    have hexp1 : 0 < Real.exp 1 := Real.exp_pos 1
    have hfreq : 0 < freq := by dsimp only [freq]; positivity
    let ε : ℝ := 1 / (2 * freq ^ 2)
    have hε : 0 < ε := by dsimp only [ε]; positivity
    let u₀ : ℝ → ℝ := fun x ↦ Real.sin (freq * x)
    have hu₀_cont : Continuous u₀ := Real.continuous_sin.comp (continuous_const.mul continuous_id)
    have hu₀_bdd : ∀ᵐ x ∂volume, |u₀ x| ≤ 1 :=
      Filter.Eventually.of_forall fun x ↦ Real.abs_sin_le_one (freq * x)
    have hu₀_mlp : MemLp u₀ ∞ volume :=
      memLp_top_of_bound hu₀_cont.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one (freq * x))
    refine ⟨u₀, ε, viscousLinearSine freq ε, hu₀_mlp, hu₀_bdd, hε,
      isViscousConservationSolutionOn_viscousLinearSine freq hε, fun t ht x ↦ ?_, fun hol ↦ ?_⟩
    · rw [viscousLinearSine_apply, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp_le : Real.exp (-ε * freq ^ 2 * t) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have hnp : -ε * freq ^ 2 ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε.le) (sq_nonneg freq)
        exact mul_nonpos_of_nonpos_of_nonneg hnp ht
      exact (mul_le_mul hexp_le (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one).trans_eq
        (mul_one 1)
    · let hstep_x : ℝ := Real.pi / (2 * freq)
      have hhstep_pos : 0 < hstep_x := div_pos hpi (by positivity)
      have hstep := hol 1 (1 + hstep_x) (by linarith)
      have harg2 : freq * hstep_x = Real.pi / 2 := by
        dsimp only [hstep_x]; have hne : freq ≠ 0 := hfreq.ne'; field_simp
      have hexp_arg : -ε * freq ^ 2 * 1 = -(1 / 2 : ℝ) := by
        dsimp only [ε]; have hne : freq ≠ 0 := hfreq.ne'; field_simp
      simp only [viscousLinearSine_apply, sub_self, mul_zero, Real.sin_zero,
        sub_zero, hexp_arg, add_sub_cancel_left, add_zero] at hstep
      rw [harg2, Real.sin_pi_div_two, mul_one] at hstep
      have hle1 : K * hstep_x ≤ max K 0 * hstep_x :=
        mul_le_mul_of_nonneg_right (le_max_left K 0) hhstep_pos.le
      have hrew : max K 0 * hstep_x =
          (Real.exp 1)⁻¹ * (max K 0 / (2 * (max K 0 + 1))) := by
        dsimp only [hstep_x, freq]
        have hpi_ne : Real.pi ≠ 0 := hpi.ne'
        have hexp_ne : Real.exp 1 ≠ 0 := hexp1.ne'
        field_simp
      have hlt_inv : max K 0 * hstep_x < (Real.exp 1)⁻¹ := by
        rw [hrew]
        have hfrac : max K 0 / (2 * (max K 0 + 1)) < 1 :=
          (div_lt_one (by positivity)).mpr (by linarith [le_max_right K 0])
        have hinv_pos : 0 < (Real.exp 1)⁻¹ := inv_pos.mpr hexp1
        nlinarith
      have hexp_lt : (Real.exp 1)⁻¹ < Real.exp (-(1 / 2 : ℝ)) := by
        rw [← Real.exp_neg]
        exact Real.exp_lt_exp.mpr (by norm_num)
      linarith

end BaseCasesAndSharpness

end ConservationLaw
