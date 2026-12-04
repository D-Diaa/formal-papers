/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import PaperLib.KnotTheory.Hyperbolic.BlochWignerBounds

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lobachevsky Kubert Identities, $S_3$ Symmetries, Link Gluings, and Twist-Bound Sharpness

This module completes the hyperbolic ideal tetrahedron and octahedral twist-volume bound theory
built on `BlochWignerBounds`, `BlochWignerCocycle`, and `IdealTetrahedronVolume`:

1. Complete analytic and integral identities for `lobachevskyMilnorVolume` (integral definition,
   continuity, $\pi$-periodicity, oddness, reflection, special values, Kubert duplication and
   quadruplication identities, and global upper bound $\Lambda(\theta) \le \Lambda(\pi/6)$).
2. Full $S_3$ permutation symmetry of `idealTetraAngleVolume` and the full six-element anharmonic
   group action on `TauCeti.Polylog.blochWigner`, together with the absolute-value maximality
   characterization $|D(z)| = v_3 \iff z = e^{\pm i\pi/3}$.
3. Explicit complete Thurston gluing realizations `whiteheadLinkGluing` and
   `borromeanRingsGluing` for the Whitehead link complement (4 regular right-angled ideal
   tetrahedra, volume $v_8 = 8\Lambda(\pi/4) = 4 G$) and the Borromean rings complement
   (8 regular right-angled ideal tetrahedra, volume $2 v_8 = 16\Lambda(\pi/4) = 8 G$),
   establishing the strict hyperbolic knot/link volume hierarchy and exact sharpness against the
   Agol–Lackenby combinatorial octahedral upper bound $v_8 (t - 1)$ at $t = 2$ and $t = 3$.
4. A concrete non-degenerate 5-point Pachner 2–3 volume identity witness in `OnePoint ℂ`
   with all five constituent ideal tetrahedra strictly positively oriented.

All proofs use standard Lean axioms only.

## Main definitions

* `PaperLib.KnotTheory.Hyperbolic.whiteheadLinkGluing`,
  `PaperLib.KnotTheory.Hyperbolic.borromeanRingsGluing`: complete Thurston gluing realizations
  for the Whitehead link and Borromean rings complements built from regular right-angled ideal
  tetrahedra.

## Main results

* `PaperLib.KnotTheory.Hyperbolic.lobachevskyMilnorVolume_kubert_duplication`,
  `PaperLib.KnotTheory.Hyperbolic.lobachevskyMilnorVolume_kubert_quadruplication`,
  `PaperLib.KnotTheory.Hyperbolic.lobachevskyMilnorVolume_le_pi_div_six`: complete
  Lobachevsky integral properties and higher Kubert identities.
* `PaperLib.KnotTheory.Hyperbolic.idealTetraAngleVolume_perm`,
  `PaperLib.KnotTheory.Hyperbolic.blochWigner_inv_one_sub`,
  `PaperLib.KnotTheory.Hyperbolic.blochWigner_one_sub_inv`,
  `PaperLib.KnotTheory.Hyperbolic.blochWigner_div_sub_one`,
  `PaperLib.KnotTheory.Hyperbolic.abs_blochWigner_eq_regularIdealTetrahedronVolume_iff`:
  full $S_3$ dihedral-angle and anharmonic symmetries, plus $|D(z)| = v_3$ characterization.
* `PaperLib.KnotTheory.Hyperbolic.gluingVolume_whiteheadLink`,
  `PaperLib.KnotTheory.Hyperbolic.gluingVolume_borromeanRings`,
  `PaperLib.KnotTheory.Hyperbolic.hyperbolicLinkVolume_hierarchy`,
  `PaperLib.KnotTheory.Hyperbolic.agolLackenby_sharpness_hierarchy`:
  exact volumes and strict sharpness hierarchy against the Agol–Lackenby upper volume bound.
* `PaperLib.KnotTheory.Hyperbolic.pachnerTwoThree_witness_eq`: concrete non-degenerate
  five-point Pachner 2–3 move witness in `OnePoint ℂ`.

## References

* John Milnor, *Hyperbolic geometry: The first 150 years*, Bull. Amer. Math. Soc. (N.S.) 6
  (1982), no. 1, 9–24, `doi:10.1090/s0273-0979-1982-14958-8`.
* Don Zagier, *The Dilogarithm Function*, in *Frontiers in Number Theory, Physics, and
  Geometry II*, Springer (2007), `doi:10.1007/978-3-540-30308-4_1`.
* William P. Thurston, *The Geometry and Topology of Three-Manifolds*, Princeton University
  lecture notes (1980), Chapter 4.
* Marc Lackenby, *The volume of hyperbolic alternating link complements* (with an appendix by
  Ian Agol and Dylan Thurston), Proc. London Math. Soc. (2004),
  `doi:10.1112/s0024611503014291`.
* John G. Ratcliffe, *Foundations of Hyperbolic Manifolds*, 2nd ed., Springer (2006),
  `doi:10.1007/978-0-387-47322-2`.
-/

public section

namespace PaperLib.KnotTheory.Hyperbolic

open scoped Real
open OnePoint

/-! ## Section 1: Lobachevsky Integral Properties and Higher Kubert Identities -/

/-- Definitional integral formula $\Lambda(\theta) = -\int_0^\theta \log |2\sin t|\,dt$ for
`lobachevskyMilnorVolume`. -/
theorem lobachevskyMilnorVolume_def (θ : ℝ) :
    lobachevskyMilnorVolume θ = -∫ t in (0 : ℝ)..θ, Real.log |2 * Real.sin t| :=
  HyperbolicSurface.lobachevsky_def θ

/-- Global continuity of Milnor's Lobachevsky function on $\mathbb{R}$. -/
theorem lobachevskyMilnorVolume_continuous : Continuous lobachevskyMilnorVolume :=
  HyperbolicSurface.continuous_lobachevsky

/-- Periodicity of Milnor's Lobachevsky function with period $\pi$:
$\Lambda(\theta + \pi) = \Lambda(\theta)$. -/
theorem lobachevskyMilnorVolume_periodic : Function.Periodic lobachevskyMilnorVolume Real.pi :=
  HyperbolicSurface.lobachevsky_periodic

/-- Integer-multiple $\pi$-periodicity $\Lambda(\theta + k\pi) = \Lambda(\theta)$ for
$k \in \mathbb{Z}$. -/
theorem lobachevskyMilnorVolume_add_int_mul_pi (θ : ℝ) (k : ℤ) :
    lobachevskyMilnorVolume (θ + (k : ℝ) * Real.pi) = lobachevskyMilnorVolume θ :=
  HyperbolicSurface.lobachevsky_periodic.int_mul k θ

/-- Oddness of Milnor's Lobachevsky function: $\Lambda(-\theta) = -\Lambda(\theta)$. -/
theorem lobachevskyMilnorVolume_neg (θ : ℝ) :
    lobachevskyMilnorVolume (-θ) = -lobachevskyMilnorVolume θ :=
  HyperbolicSurface.lobachevsky_neg θ

/-- Special value $\Lambda(0) = 0$. -/
theorem lobachevskyMilnorVolume_zero : lobachevskyMilnorVolume 0 = 0 :=
  HyperbolicSurface.lobachevsky_zero

/-- Special value $\Lambda(\pi/2) = 0$. -/
theorem lobachevskyMilnorVolume_pi_div_two : lobachevskyMilnorVolume (Real.pi / 2) = 0 :=
  HyperbolicSurface.lobachevsky_pi_div_two

/-- Special value $\Lambda(\pi) = 0$. -/
theorem lobachevskyMilnorVolume_pi : lobachevskyMilnorVolume Real.pi = 0 :=
  HyperbolicSurface.lobachevsky_pi

/-- Reflection identity $\Lambda(\pi - \theta) = -\Lambda(\theta)$ for all
$\theta \in \mathbb{R}$. -/
theorem lobachevskyMilnorVolume_pi_sub (θ : ℝ) :
    lobachevskyMilnorVolume (Real.pi - θ) = -lobachevskyMilnorVolume θ :=
  HyperbolicSurface.lobachevsky_pi_sub θ

/-- Reflection evaluation $\Lambda(3\pi/4) = -\Lambda(\pi/4)$. -/
theorem lobachevskyMilnorVolume_three_pi_div_four :
    lobachevskyMilnorVolume (3 * Real.pi / 4) = -lobachevskyMilnorVolume (Real.pi / 4) := by
  rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, lobachevskyMilnorVolume_pi_sub]

/-- Kubert duplication identity for Milnor's Lobachevsky function:
$\Lambda(2\theta) = 2\Lambda(\theta) + 2\Lambda(\theta + \pi/2)$. -/
theorem lobachevskyMilnorVolume_kubert_duplication (θ : ℝ) :
    lobachevskyMilnorVolume (2 * θ) =
      2 * lobachevskyMilnorVolume θ + 2 * lobachevskyMilnorVolume (θ + Real.pi / 2) :=
  HyperbolicSurface.lobachevsky_two_mul θ

/-- Kubert quadruplication identity for Milnor's Lobachevsky function:
$\Lambda(4\theta) = 4(\Lambda(\theta) + \Lambda(\theta + \pi/4) + \Lambda(\theta + \pi/2) +
\Lambda(\theta + 3\pi/4))$. -/
theorem lobachevskyMilnorVolume_kubert_quadruplication (θ : ℝ) :
    lobachevskyMilnorVolume (4 * θ) =
      4 * (lobachevskyMilnorVolume θ + lobachevskyMilnorVolume (θ + Real.pi / 4) +
        lobachevskyMilnorVolume (θ + Real.pi / 2) +
        lobachevskyMilnorVolume (θ + 3 * Real.pi / 4)) := by
  have h1 := lobachevskyMilnorVolume_kubert_duplication (2 * θ)
  have h2 := lobachevskyMilnorVolume_kubert_duplication θ
  have h3 := lobachevskyMilnorVolume_kubert_duplication (θ + Real.pi / 4)
  rw [show 2 * (2 * θ) = 4 * θ by ring,
    show 2 * θ + Real.pi / 2 = 2 * (θ + Real.pi / 4) by ring] at h1
  rw [show θ + Real.pi / 4 + Real.pi / 2 = θ + 3 * Real.pi / 4 by ring] at h3
  linear_combination h1 + 2 * h2 + 2 * h3

/-- Global upper bound $\Lambda(\theta) \le \Lambda(\pi/6)$ for all $\theta \in \mathbb{R}$. -/
theorem lobachevskyMilnorVolume_le_pi_div_six (θ : ℝ) :
    lobachevskyMilnorVolume θ ≤ lobachevskyMilnorVolume (Real.pi / 6) :=
  HyperbolicSurface.lobachevsky_le_lobachevsky_pi_div_six θ

/-- Global absolute upper bound $|\Lambda(\theta)| \le \Lambda(\pi/6)$ for all
$\theta \in \mathbb{R}$. -/
theorem abs_lobachevskyMilnorVolume_le_pi_div_six (θ : ℝ) :
    |lobachevskyMilnorVolume θ| ≤ lobachevskyMilnorVolume (Real.pi / 6) :=
  abs_le.mpr
    ⟨by linarith [lobachevskyMilnorVolume_le_pi_div_six (-θ), lobachevskyMilnorVolume_neg θ],
     lobachevskyMilnorVolume_le_pi_div_six θ⟩

/-! ## Section 2: $S_3$ Symmetries and $|D(z)| = v_3$ Characterization -/

/-- Transposition symmetry of `idealTetraAngleVolume` in the first two dihedral angles. -/
theorem idealTetraAngleVolume_swap₁₂ (α β γ : ℝ) :
    idealTetraAngleVolume β α γ = idealTetraAngleVolume α β γ := by
  rw [idealTetraAngleVolume_def, idealTetraAngleVolume_def]; ring

/-- Transposition symmetry of `idealTetraAngleVolume` in the last two dihedral angles. -/
theorem idealTetraAngleVolume_swap₂₃ (α β γ : ℝ) :
    idealTetraAngleVolume α γ β = idealTetraAngleVolume α β γ := by
  rw [idealTetraAngleVolume_def, idealTetraAngleVolume_def]; ring

/-- Transposition symmetry of `idealTetraAngleVolume` in the first and third dihedral angles. -/
theorem idealTetraAngleVolume_swap₁₃ (α β γ : ℝ) :
    idealTetraAngleVolume γ β α = idealTetraAngleVolume α β γ := by
  rw [idealTetraAngleVolume_def, idealTetraAngleVolume_def]; ring

/-- Cyclic shift symmetry of `idealTetraAngleVolume`: $V(\beta, \gamma, \alpha) =
V(\alpha, \beta, \gamma)$. -/
theorem idealTetraAngleVolume_cycle (α β γ : ℝ) :
    idealTetraAngleVolume β γ α = idealTetraAngleVolume α β γ := by
  rw [idealTetraAngleVolume_def, idealTetraAngleVolume_def]; ring

/-- Inverse cyclic shift symmetry of `idealTetraAngleVolume`: $V(\gamma, \alpha, \beta) =
V(\alpha, \beta, \gamma)$. -/
theorem idealTetraAngleVolume_cycle_inv (α β γ : ℝ) :
    idealTetraAngleVolume γ α β = idealTetraAngleVolume α β γ := by
  rw [idealTetraAngleVolume_def, idealTetraAngleVolume_def]; ring

/-- Full $S_3$ permutation invariance of `idealTetraAngleVolume` for every
$\sigma \in \mathrm{Sym}(\mathrm{Fin}\, 3)$. -/
theorem idealTetraAngleVolume_perm (a : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)) :
    idealTetraAngleVolume (a (σ 0)) (a (σ 1)) (a (σ 2)) =
      idealTetraAngleVolume (a 0) (a 1) (a 2) := by
  rw [idealTetraAngleVolume_def, idealTetraAngleVolume_def]
  have hsum := Equiv.sum_comp σ (fun i ↦ lobachevskyMilnorVolume (a i))
  simp only [Fin.sum_univ_three] at hsum
  exact hsum

/-- Sign reversal of `idealTetraAngleVolume` under simultaneous negation of angles. -/
theorem idealTetraAngleVolume_neg (α β γ : ℝ) :
    idealTetraAngleVolume (-α) (-β) (-γ) = -idealTetraAngleVolume α β γ := by
  rw [idealTetraAngleVolume_def, idealTetraAngleVolume_def, lobachevskyMilnorVolume_neg,
    lobachevskyMilnorVolume_neg, lobachevskyMilnorVolume_neg]
  ring

/-- Odd $S_3$ anharmonic inversion symmetry $D(z^{-1}) = -D(z)$ for all $z \in \mathbb{C}$
(including $z = 0$ via $0^{-1} = 0$). -/
theorem blochWigner_inv (z : ℂ) :
    TauCeti.Polylog.blochWigner z⁻¹ = -TauCeti.Polylog.blochWigner z :=
  TauCeti.Polylog.blochWigner_inv z

/-- Odd $S_3$ anharmonic reflection symmetry $D(1 - z) = -D(z)$ for all $z \in \mathbb{C}$. -/
theorem blochWigner_one_sub (z : ℂ) :
    TauCeti.Polylog.blochWigner (1 - z) = -TauCeti.Polylog.blochWigner z :=
  TauCeti.Polylog.blochWigner_one_sub z

/-- Even $S_3$ anharmonic symmetry $D(1 / (1 - z)) = D(z)$ for all $z \in \mathbb{C}$
(including $z = 1$ via totalized division $1 / 0 = 0$, where $D(0) = 0 = D(1)$). -/
theorem blochWigner_inv_one_sub (z : ℂ) :
    TauCeti.Polylog.blochWigner (1 / (1 - z)) = TauCeti.Polylog.blochWigner z := by
  rw [one_div, TauCeti.Polylog.blochWigner_inv_one_sub]

/-- Even $S_3$ anharmonic symmetry $D(1 - z^{-1}) = D(z)$ for all $z \in \mathbb{C}$
(including $z = 0$ via $1 - 0^{-1} = 1$, where $D(1) = 0 = D(0)$). -/
theorem blochWigner_one_sub_inv (z : ℂ) :
    TauCeti.Polylog.blochWigner (1 - z⁻¹) = TauCeti.Polylog.blochWigner z :=
  TauCeti.Polylog.blochWigner_one_sub_inv z

/-- Even $S_3$ anharmonic symmetry $D((z - 1) / z) = D(z)$ for all $z \in \mathbb{C}$
(including $z = 0$ via totalized division $(-1) / 0 = 0$). -/
theorem blochWigner_sub_one_div (z : ℂ) :
    TauCeti.Polylog.blochWigner ((z - 1) / z) = TauCeti.Polylog.blochWigner z :=
  TauCeti.Polylog.blochWigner_sub_one_div z

/-- Odd $S_3$ anharmonic symmetry $D(z / (z - 1)) = -D(z)$ for all $z \in \mathbb{C}$
(including the boundary cases $z = 0$, where $0 / (-1) = 0$, and $z = 1$, where $1 / 0 = 0$ and
$D(0) = 0 = -D(1)$). -/
theorem blochWigner_div_sub_one (z : ℂ) :
    TauCeti.Polylog.blochWigner (z / (z - 1)) = -TauCeti.Polylog.blochWigner z :=
  TauCeti.Polylog.blochWigner_div_sub_one z

/-- Full six-element anharmonic $S_3$-orbit symmetry of `TauCeti.Polylog.blochWigner` on
$\mathbb{C}$, uniting the three even ($A_3$) transformations preserving $D$ and the three odd
transformations negating $D$. -/
theorem blochWigner_anharmonic_orbit (z : ℂ) :
    TauCeti.Polylog.blochWigner (1 / (1 - z)) = TauCeti.Polylog.blochWigner z ∧
      TauCeti.Polylog.blochWigner (1 - z⁻¹) = TauCeti.Polylog.blochWigner z ∧
      TauCeti.Polylog.blochWigner ((z - 1) / z) = TauCeti.Polylog.blochWigner z ∧
      TauCeti.Polylog.blochWigner (1 - z) = -TauCeti.Polylog.blochWigner z ∧
      TauCeti.Polylog.blochWigner z⁻¹ = -TauCeti.Polylog.blochWigner z ∧
      TauCeti.Polylog.blochWigner (z / (z - 1)) = -TauCeti.Polylog.blochWigner z :=
  ⟨blochWigner_inv_one_sub z, blochWigner_one_sub_inv z, blochWigner_sub_one_div z,
   blochWigner_one_sub z, blochWigner_inv z, blochWigner_div_sub_one z⟩

/-- Global absolute upper bound $|D(z)| \le v_3$ for all $z \in \mathbb{C}$. -/
theorem abs_blochWigner_le_regularIdealTetrahedronVolume (z : ℂ) :
    |TauCeti.Polylog.blochWigner z| ≤ regularIdealTetrahedronVolume := by
  rw [regularIdealTetrahedronVolume_eq_three_mul]
  exact TauCeti.Polylog.abs_blochWigner_le_three_mul_lobachevsky_pi_div_three z

/-- Global characterization of absolute-value maximizers of `TauCeti.Polylog.blochWigner`:
$|D(z)| = v_3$ if and only if $z = e^{i\pi/3}$ or $z = e^{-i\pi/3}$. -/
theorem abs_blochWigner_eq_regularIdealTetrahedronVolume_iff (z : ℂ) :
    |TauCeti.Polylog.blochWigner z| = regularIdealTetrahedronVolume ↔
      z = Complex.exp ((Real.pi / 3 : ℝ) * Complex.I) ∨
        z = Complex.exp (-((Real.pi / 3 : ℝ) * Complex.I)) := by
  have hconj_exp :
      starRingEnd ℂ (Complex.exp ((Real.pi / 3 : ℝ) * Complex.I)) =
        Complex.exp (-((Real.pi / 3 : ℝ) * Complex.I)) := by
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
  constructor
  · intro heq
    rcases abs_eq regularIdealTetrahedronVolume_pos.le |>.mp heq with hpos | hneg
    · exact Or.inl ((blochWigner_eq_regularIdealTetrahedronVolume_iff z).mp hpos)
    · have hconj_eq :
          TauCeti.Polylog.blochWigner (starRingEnd ℂ z) = regularIdealTetrahedronVolume := by
        rw [TauCeti.Polylog.blochWigner_conj, hneg, neg_neg]
      have hz_conj := (blochWigner_eq_regularIdealTetrahedronVolume_iff (starRingEnd ℂ z)).mp
        hconj_eq
      refine Or.inr ?_
      have h := congrArg (starRingEnd ℂ) hz_conj
      simpa only [RingHomCompTriple.comp_apply, RingHom.id_apply] using h.trans hconj_exp
  · rintro (rfl | rfl)
    · rw [blochWigner_exp_pi_div_three_mul_I_eq_regular,
        abs_of_pos regularIdealTetrahedronVolume_pos]
    · rw [← hconj_exp, TauCeti.Polylog.blochWigner_conj,
        blochWigner_exp_pi_div_three_mul_I_eq_regular, abs_neg,
        abs_of_pos regularIdealTetrahedronVolume_pos]

/-! ## Section 3: Whitehead Link and Borromean Rings Gluings and Agol–Lackenby Sharpness -/

private lemma one_sub_I_ne_zero : (1 : ℂ) - Complex.I ≠ 0 := by
  intro h
  have him := congrArg Complex.im (eq_of_sub_eq_zero h)
  simp at him

private lemma arg_one_sub_I_inv : Complex.arg (1 - Complex.I⁻¹) = Real.pi / 4 := by
  have h1pI : (1 : ℂ) + Complex.I =
      ((Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by
    have hsq : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by
      rw [← mul_div_assoc, Real.mul_self_sqrt (by norm_num)]; norm_num
    apply Complex.ext
    · rw [Complex.add_re, Complex.one_re, Complex.I_re, add_zero, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_four, hsq]
    · rw [Complex.add_im, Complex.one_im, Complex.I_im, zero_add, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_four, hsq]
  rw [Complex.inv_I, sub_neg_eq_add, h1pI,
    Complex.arg_real_mul _ (by positivity), Complex.arg_exp_mul_I]
  exact (toIocMod_eq_self Real.two_pi_pos).mpr
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

private lemma arg_inv_one_sub_I : Complex.arg ((1 - Complex.I)⁻¹) = Real.pi / 4 := by
  have hsum := TauCeti.Polylog.arg_add_arg_one_sub_inv_add_arg_inv_one_sub
    (show (0 : ℝ) < Complex.I.im by simp)
  rw [Complex.arg_I, arg_one_sub_I_inv] at hsum
  linarith

/-- Complete Thurston gluing realization of the Whitehead link complement $S^3 \setminus W$
obtained by subdividing a single regular ideal octahedron around its central axis into four
right-angled ideal tetrahedra of shape parameter $z_i = i$, with four edge classes of degree
four: the central axis (`Edge 0`), the equatorial cycle (`Edge 1`), and the two four-edge polar
cycles (`Edge 2`, `Edge 3`). -/
noncomputable def whiteheadLinkGluing : ThurstonIdealGluing 4 4 where
  z := fun _ ↦ Complex.I
  im_pos := fun _ ↦ by simp
  a := ![![1, 1, 1, 1], ![1, 1, 1, 1], ![0, 0, 0, 0], ![0, 0, 0, 0]]
  b := ![![0, 0, 0, 0], ![0, 0, 0, 0], ![1, 1, 1, 1], ![1, 1, 1, 1]]
  c := ![![0, 0, 0, 0], ![0, 0, 0, 0], ![2, 2, 0, 0], ![0, 0, 2, 2]]
  edge_prod := fun j ↦ by
    rw [Fin.prod_univ_four]
    fin_cases j <;> norm_num
    all_goals
      field_simp [one_sub_I_ne_zero]
      ring_nf
      simp [Complex.I_sq]
      ring
  edge_angle := fun j ↦ by
    rw [Fin.sum_univ_four]
    fin_cases j <;> (
      dsimp
      rw [Complex.arg_I, arg_one_sub_I_inv, arg_inv_one_sub_I]
      norm_num; ring)

/-- Each ideal tetrahedron of `whiteheadLinkGluing` has shape parameter $i$. -/
@[simp] theorem whiteheadLinkGluing_z (i : Fin 4) :
    whiteheadLinkGluing.z i = Complex.I := by
  rfl

/-- Every ideal tetrahedron in `whiteheadLinkGluing` contributes two edges of each dihedral type
$(a, b, c)$ across the four edge classes of the Whitehead link complement. -/
theorem whiteheadLinkGluing_tetraEdgeCounts (i : Fin 4) :
    (∑ j : Fin 4, whiteheadLinkGluing.a j i) = 2 ∧
      (∑ j : Fin 4, whiteheadLinkGluing.b j i) = 2 ∧
      (∑ j : Fin 4, whiteheadLinkGluing.c j i) = 2 := by
  fin_cases i <;> (
    refine ⟨?_, ?_, ?_⟩ <;> (
      rw [Fin.sum_univ_four]
      dsimp [whiteheadLinkGluing]
      norm_num))

/-- Exact hyperbolic volume of the Whitehead link complement:
$\mathrm{Vol}(S^3 \setminus W) = v_8 = 8\Lambda(\pi/4) = 4 G$. -/
theorem gluingVolume_whiteheadLink :
    gluingVolume whiteheadLinkGluing = regularIdealOctahedronVolume ∧
      gluingVolume whiteheadLinkGluing = 8 * lobachevskyMilnorVolume (Real.pi / 4) ∧
      gluingVolume whiteheadLinkGluing =
        4 * ∑' n : ℕ, (-1 : ℝ) ^ n / ((2 * n + 1 : ℝ) ^ 2) := by
  have hvol : gluingVolume whiteheadLinkGluing = regularIdealOctahedronVolume := by
    rw [gluingVolume_def, Fin.sum_univ_four]
    simp_rw [whiteheadLinkGluing_z]
    rw [regularIdealOctahedronVolume_eq_four_blochWigner_I]
    ring
  exact ⟨hvol, hvol.trans regularIdealOctahedronVolume_def,
    hvol.trans regularIdealOctahedronVolume_eq_four_catalan⟩

/-- Complete Thurston gluing realization of the Borromean rings complement obtained by gluing two
regular ideal octahedra (subdivided into 8 right-angled ideal tetrahedra of shape parameter
$z_i = i$) along their bipartite checkerboard faces, with 8 edge classes of degree four: the two
octahedral central axes (`Edge 0`, `Edge 1`), two equatorial four-cycles (`Edge 2`, `Edge 3`), and
four polar four-cycles (`Edge 4` through `Edge 7`). -/
noncomputable def borromeanRingsGluing : ThurstonIdealGluing 8 8 where
  z := fun _ ↦ Complex.I
  im_pos := fun _ ↦ by simp
  a := ![
    ![1, 1, 1, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 1, 1, 1],
    ![1, 0, 1, 0, 1, 0, 1, 0],
    ![0, 1, 0, 1, 0, 1, 0, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0]]
  b := ![
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 0, 1, 0, 0, 1, 0, 1],
    ![0, 1, 0, 1, 1, 0, 1, 0],
    ![0, 1, 0, 1, 1, 0, 1, 0],
    ![1, 0, 1, 0, 0, 1, 0, 1]]
  c := ![
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 1, 1, 0, 1, 0],
    ![1, 0, 1, 0, 0, 1, 0, 1],
    ![1, 0, 1, 0, 0, 1, 0, 1],
    ![0, 1, 0, 1, 1, 0, 1, 0]]
  edge_prod := fun j ↦ by
    rw [Fin.prod_univ_eight]
    fin_cases j <;> norm_num
    all_goals
      field_simp [one_sub_I_ne_zero]
      ring_nf
      simp [Complex.I_sq]
      ring
  edge_angle := fun j ↦ by
    rw [Fin.sum_univ_eight]
    fin_cases j <;> (
      dsimp
      rw [Complex.arg_I, arg_one_sub_I_inv, arg_inv_one_sub_I]
      norm_num; ring)

/-- Each ideal tetrahedron of `borromeanRingsGluing` has shape parameter $i$. -/
@[simp] theorem borromeanRingsGluing_z (i : Fin 8) :
    borromeanRingsGluing.z i = Complex.I := by
  rfl

/-- Every ideal tetrahedron in `borromeanRingsGluing` contributes two edges of each dihedral type
$(a, b, c)$ across the eight edge classes of the Borromean rings complement. -/
theorem borromeanRingsGluing_tetraEdgeCounts (i : Fin 8) :
    (∑ j : Fin 8, borromeanRingsGluing.a j i) = 2 ∧
      (∑ j : Fin 8, borromeanRingsGluing.b j i) = 2 ∧
      (∑ j : Fin 8, borromeanRingsGluing.c j i) = 2 := by
  fin_cases i <;> (
    refine ⟨?_, ?_, ?_⟩ <;> (
      rw [Fin.sum_univ_eight]
      dsimp [borromeanRingsGluing]
      norm_num))

/-- Exact hyperbolic volume of the Borromean rings complement:
$\mathrm{Vol}(S^3 \setminus L_{\mathrm{Borr}}) = 2 v_8 = 16\Lambda(\pi/4) = 8 G$. -/
theorem gluingVolume_borromeanRings :
    gluingVolume borromeanRingsGluing = 2 * regularIdealOctahedronVolume ∧
      gluingVolume borromeanRingsGluing = 16 * lobachevskyMilnorVolume (Real.pi / 4) ∧
      gluingVolume borromeanRingsGluing =
        8 * ∑' n : ℕ, (-1 : ℝ) ^ n / ((2 * n + 1 : ℝ) ^ 2) := by
  have hvol : gluingVolume borromeanRingsGluing = 2 * regularIdealOctahedronVolume := by
    rw [gluingVolume_def, Fin.sum_univ_eight]
    simp_rw [borromeanRingsGluing_z]
    rw [regularIdealOctahedronVolume_eq_four_blochWigner_I]
    ring
  refine ⟨hvol, ?_, ?_⟩
  · rw [hvol, regularIdealOctahedronVolume_def]; ring
  · rw [hvol, regularIdealOctahedronVolume_eq_four_catalan]; ring

/-- Strict hyperbolic knot and link volume hierarchy:
$0 < v_3 < \mathrm{Vol}(S^3 \setminus 4_1) < \mathrm{Vol}(S^3 \setminus W) <
\mathrm{Vol}(S^3 \setminus L_{\mathrm{Borr}})$. -/
theorem hyperbolicLinkVolume_hierarchy :
    0 < regularIdealTetrahedronVolume ∧
      regularIdealTetrahedronVolume < gluingVolume figureEightGluing ∧
      gluingVolume figureEightGluing < gluingVolume whiteheadLinkGluing ∧
      gluingVolume whiteheadLinkGluing < gluingVolume borromeanRingsGluing := by
  have hv3 := regularIdealTetrahedronVolume_pos
  have hv8 := regularIdealOctahedronVolume_pos
  have h41 := gluingVolume_figureEight.1
  have hW := gluingVolume_whiteheadLink.1
  have hB := gluingVolume_borromeanRings.1
  refine ⟨hv3, by linarith, ?_, by linarith⟩
  rw [h41, hW]
  exact two_mul_regularIdealTetrahedronVolume_lt_regularIdealOctahedronVolume

/-- Agol–Lackenby sharpness hierarchy: at $t = 2$, the figure-eight knot complement is strictly
below $v_8 (t - 1)$ whereas the Whitehead link complement attains exact equality $v_8 (2 - 1)$;
at $t = 3$, the Borromean rings complement attains exact equality $v_8 (3 - 1) < 4 v_3 (3 - 1)$. -/
theorem agolLackenby_sharpness_hierarchy :
    gluingVolume figureEightGluing < regularIdealOctahedronVolume * ((2 : ℝ) - 1) ∧
      gluingVolume whiteheadLinkGluing = regularIdealOctahedronVolume * ((2 : ℝ) - 1) ∧
      gluingVolume whiteheadLinkGluing =
        octahedralTwistVolume (regularOctahedralTwistDecomposition 2 (by norm_num)) ∧
      gluingVolume borromeanRingsGluing = regularIdealOctahedronVolume * ((3 : ℝ) - 1) ∧
      gluingVolume borromeanRingsGluing =
        octahedralTwistVolume (regularOctahedralTwistDecomposition 3 (by norm_num)) ∧
      gluingVolume borromeanRingsGluing < 4 * regularIdealTetrahedronVolume * ((3 : ℝ) - 1) := by
  have h41 := gluingVolume_figureEight.1
  have hW := gluingVolume_whiteheadLink.1
  have hB := gluingVolume_borromeanRings.1
  have hreg2 := (octahedralTwistVolume_regular 2 (by norm_num)).1
  have hreg3 := (octahedralTwistVolume_regular 3 (by norm_num)).1
  have hlt := regularIdealOctahedronVolume_lt_four_mul_regularIdealTetrahedronVolume
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h41]; linarith [two_mul_regularIdealTetrahedronVolume_lt_regularIdealOctahedronVolume]
  · rw [hW]; ring
  · rw [hW, hreg2]; ring
  · rw [hB]; ring
  · rw [hB, hreg3]; ring
  · rw [hB]; linarith

/-! ## Section 4: Non-Degenerate Five-Point Pachner 2–3 Witness in `OnePoint ℂ` -/

/-- Pairwise distinctness of the five ideal points
`(\infty, 1 + i, 1, 2 + i, 2i)` in `OnePoint ℂ` witnessing a non-degenerate 2–3 Pachner move. -/
theorem pachnerTwoThree_witness_injective :
    Function.Injective
      ![(∞ : OnePoint ℂ), ((1 + Complex.I : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ),
        ((2 + Complex.I : ℂ) : OnePoint ℂ), ((2 * Complex.I : ℂ) : OnePoint ℂ)] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [Complex.ext_iff]

/-- Exact evaluation and strict positivity of all five ideal tetrahedra in the 2–3 Pachner move
configuration with poles $(\infty, 1 + i)$ and equatorial triangle $(1, 2 + i, 2i)$. -/
theorem pachnerTwoThree_witness_volumes :
    (HyperbolicSurface.idealTetraVolume ((1 : ℂ) : OnePoint ℂ) ((2 + Complex.I : ℂ) : OnePoint ℂ)
        ((2 * Complex.I : ℂ) : OnePoint ℂ) ∞ =
      TauCeti.Polylog.blochWigner (((1 : ℂ) + 3 * Complex.I) / 5) ∧
      0 < HyperbolicSurface.idealTetraVolume ((1 : ℂ) : OnePoint ℂ)
        ((2 + Complex.I : ℂ) : OnePoint ℂ) ((2 * Complex.I : ℂ) : OnePoint ℂ) ∞) ∧
    (HyperbolicSurface.idealTetraVolume ((1 + Complex.I : ℂ) : OnePoint ℂ)
        ((1 : ℂ) : OnePoint ℂ) ((2 + Complex.I : ℂ) : OnePoint ℂ)
        ((2 * Complex.I : ℂ) : OnePoint ℂ) =
      TauCeti.Polylog.blochWigner (((1 : ℂ) + 2 * Complex.I) / 2) ∧
      0 < HyperbolicSurface.idealTetraVolume ((1 + Complex.I : ℂ) : OnePoint ℂ)
        ((1 : ℂ) : OnePoint ℂ) ((2 + Complex.I : ℂ) : OnePoint ℂ)
        ((2 * Complex.I : ℂ) : OnePoint ℂ)) ∧
    (HyperbolicSurface.idealTetraVolume ((1 + Complex.I : ℂ) : OnePoint ℂ) ∞
        ((1 : ℂ) : OnePoint ℂ) ((2 + Complex.I : ℂ) : OnePoint ℂ) =
      TauCeti.Polylog.blochWigner Complex.I ∧
      0 < HyperbolicSurface.idealTetraVolume ((1 + Complex.I : ℂ) : OnePoint ℂ) ∞
        ((1 : ℂ) : OnePoint ℂ) ((2 + Complex.I : ℂ) : OnePoint ℂ)) ∧
    (HyperbolicSurface.idealTetraVolume ((1 + Complex.I : ℂ) : OnePoint ℂ) ∞
        ((2 + Complex.I : ℂ) : OnePoint ℂ) ((2 * Complex.I : ℂ) : OnePoint ℂ) =
      TauCeti.Polylog.blochWigner ((-1 : ℂ) + Complex.I) ∧
      0 < HyperbolicSurface.idealTetraVolume ((1 + Complex.I : ℂ) : OnePoint ℂ) ∞
        ((2 + Complex.I : ℂ) : OnePoint ℂ) ((2 * Complex.I : ℂ) : OnePoint ℂ)) ∧
    (HyperbolicSurface.idealTetraVolume ((1 + Complex.I : ℂ) : OnePoint ℂ) ∞
        ((2 * Complex.I : ℂ) : OnePoint ℂ) ((1 : ℂ) : OnePoint ℂ) =
      TauCeti.Polylog.blochWigner (((-1 : ℂ) + Complex.I) / 2) ∧
      0 < HyperbolicSurface.idealTetraVolume ((1 + Complex.I : ℂ) : OnePoint ℂ) ∞
        ((2 * Complex.I : ℂ) : OnePoint ℂ) ((1 : ℂ) : OnePoint ℂ)) := by
  have ht1 : HyperbolicSurface.idealTetraVolume ((1 : ℂ) : OnePoint ℂ)
      ((2 + Complex.I : ℂ) : OnePoint ℂ) ((2 * Complex.I : ℂ) : OnePoint ℂ) ∞ =
      TauCeti.Polylog.blochWigner (((1 : ℂ) + 3 * Complex.I) / 5) := by
    rw [HyperbolicSurface.idealTetraVolume_coe_coe_infty]
    congr 1
    have hden : (2 * Complex.I : ℂ) - (2 + Complex.I) ≠ 0 := by
      intro h; have := congrArg Complex.re (eq_of_sub_eq_zero h); simp at this
    rw [div_eq_div_iff hden (by norm_num)]
    apply Complex.ext <;> simp <;> norm_num
  have ht2 : HyperbolicSurface.idealTetraVolume ((1 + Complex.I : ℂ) : OnePoint ℂ)
      ((1 : ℂ) : OnePoint ℂ) ((2 + Complex.I : ℂ) : OnePoint ℂ)
      ((2 * Complex.I : ℂ) : OnePoint ℂ) =
      TauCeti.Polylog.blochWigner (((1 : ℂ) + 2 * Complex.I) / 2) := by
    rw [HyperbolicSurface.idealTetraVolume_coe]
    congr 1
    have hden1 : (1 : ℂ) - (2 + Complex.I) ≠ 0 := by
      intro h; have := congrArg Complex.re (eq_of_sub_eq_zero h); norm_num at this
    have hden2 : (2 * Complex.I : ℂ) - (1 + Complex.I) ≠ 0 := by
      intro h; have := congrArg Complex.re (eq_of_sub_eq_zero h); norm_num at this
    rw [div_eq_div_iff (mul_ne_zero hden1 hden2) (by norm_num)]
    apply Complex.ext <;> simp <;> norm_num
  have hperm_cycle : ∀ x y z : OnePoint ℂ,
      HyperbolicSurface.idealTetraVolume x ∞ y z = HyperbolicSurface.idealTetraVolume z x y ∞ := by
    intro x y z
    rw [HyperbolicSurface.idealTetraVolume_swap₂₃ x y ∞ z,
      HyperbolicSurface.idealTetraVolume_swap₃₄ x y z ∞,
      HyperbolicSurface.idealTetraVolume_swap₂₃ x z y ∞,
      HyperbolicSurface.idealTetraVolume_swap₁₂ z x y ∞]
    ring
  have ht3 : HyperbolicSurface.idealTetraVolume ((1 + Complex.I : ℂ) : OnePoint ℂ) ∞
      ((1 : ℂ) : OnePoint ℂ) ((2 + Complex.I : ℂ) : OnePoint ℂ) =
      TauCeti.Polylog.blochWigner Complex.I := by
    rw [hperm_cycle, HyperbolicSurface.idealTetraVolume_coe_coe_infty]
    congr 1
    have hden : (1 : ℂ) - (1 + Complex.I) ≠ 0 := by
      intro h; have := congrArg Complex.im (eq_of_sub_eq_zero h); simp at this
    rw [div_eq_iff hden]
    apply Complex.ext
    · simp; norm_num
    · simp
  have ht4 : HyperbolicSurface.idealTetraVolume ((1 + Complex.I : ℂ) : OnePoint ℂ) ∞
      ((2 + Complex.I : ℂ) : OnePoint ℂ) ((2 * Complex.I : ℂ) : OnePoint ℂ) =
      TauCeti.Polylog.blochWigner ((-1 : ℂ) + Complex.I) := by
    rw [hperm_cycle, HyperbolicSurface.idealTetraVolume_coe_coe_infty]
    congr 1
    ring
  have ht5 : HyperbolicSurface.idealTetraVolume ((1 + Complex.I : ℂ) : OnePoint ℂ) ∞
      ((2 * Complex.I : ℂ) : OnePoint ℂ) ((1 : ℂ) : OnePoint ℂ) =
      TauCeti.Polylog.blochWigner (((-1 : ℂ) + Complex.I) / 2) := by
    rw [hperm_cycle, HyperbolicSurface.idealTetraVolume_coe_coe_infty]
    congr 1
    have hden : (2 * Complex.I : ℂ) - (1 + Complex.I) ≠ 0 := by
      intro h; have := congrArg Complex.re (eq_of_sub_eq_zero h); norm_num at this
    rw [div_eq_div_iff hden (by norm_num)]
    apply Complex.ext <;> simp <;> norm_num
  refine ⟨⟨ht1, ?_⟩, ⟨ht2, ?_⟩, ⟨ht3, ?_⟩, ⟨ht4, ?_⟩, ⟨ht5, ?_⟩⟩
  · rw [ht1, TauCeti.Polylog.blochWigner_pos_iff]; simp
  · rw [ht2, TauCeti.Polylog.blochWigner_pos_iff]; simp
  · rw [ht3]; exact TauCeti.Polylog.blochWigner_I_pos
  · rw [ht4, TauCeti.Polylog.blochWigner_pos_iff]; simp
  · rw [ht5, TauCeti.Polylog.blochWigner_pos_iff]; simp

/-- Non-degenerate concrete 5-point Pachner 2–3 volume identity in `OnePoint ℂ` and its
explicit Bloch–Wigner dilogarithm evaluation:
$D((1 + 3i)/5) + D((1 + 2i)/2) = D(i) + D(-1 + i) + D((-1 + i)/2)$. -/
theorem pachnerTwoThree_witness_eq :
    HyperbolicSurface.idealTetraVolume ((1 : ℂ) : OnePoint ℂ) ((2 + Complex.I : ℂ) : OnePoint ℂ)
        ((2 * Complex.I : ℂ) : OnePoint ℂ) ∞ +
      HyperbolicSurface.idealTetraVolume ((1 + Complex.I : ℂ) : OnePoint ℂ)
        ((1 : ℂ) : OnePoint ℂ) ((2 + Complex.I : ℂ) : OnePoint ℂ)
        ((2 * Complex.I : ℂ) : OnePoint ℂ) =
      HyperbolicSurface.idealTetraVolume ((1 + Complex.I : ℂ) : OnePoint ℂ) ∞
        ((1 : ℂ) : OnePoint ℂ) ((2 + Complex.I : ℂ) : OnePoint ℂ) +
      HyperbolicSurface.idealTetraVolume ((1 + Complex.I : ℂ) : OnePoint ℂ) ∞
        ((2 + Complex.I : ℂ) : OnePoint ℂ) ((2 * Complex.I : ℂ) : OnePoint ℂ) +
      HyperbolicSurface.idealTetraVolume ((1 + Complex.I : ℂ) : OnePoint ℂ) ∞
        ((2 * Complex.I : ℂ) : OnePoint ℂ) ((1 : ℂ) : OnePoint ℂ) ∧
    TauCeti.Polylog.blochWigner (((1 : ℂ) + 3 * Complex.I) / 5) +
        TauCeti.Polylog.blochWigner (((1 : ℂ) + 2 * Complex.I) / 2) =
      TauCeti.Polylog.blochWigner Complex.I +
        TauCeti.Polylog.blochWigner ((-1 : ℂ) + Complex.I) +
        TauCeti.Polylog.blochWigner (((-1 : ℂ) + Complex.I) / 2) := by
  have hpachner := pachnerTwoThree_idealTetraVolume_eq ∞
    ((1 + Complex.I : ℂ) : OnePoint ℂ) ((1 : ℂ) : OnePoint ℂ)
    ((2 + Complex.I : ℂ) : OnePoint ℂ) ((2 * Complex.I : ℂ) : OnePoint ℂ)
  obtain ⟨⟨h1, _⟩, ⟨h2, _⟩, ⟨h3, _⟩, ⟨h4, _⟩, ⟨h5, _⟩⟩ := pachnerTwoThree_witness_volumes
  refine ⟨hpachner, ?_⟩
  rw [← h1, ← h2, ← h3, ← h4, ← h5]
  exact hpachner

end PaperLib.KnotTheory.Hyperbolic
