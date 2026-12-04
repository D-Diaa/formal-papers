/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import PaperLib.Geometry.HyperbolicPolyhedra.IdealTetrahedron

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ideal Hyperbolic Tetrahedra, Shape Volume, Gluing Equations, and Twist Bounds

Volume theory for ideal hyperbolic tetrahedra and octahedra built directly on the canonical
`HyperbolicSurface.lobachevsky` and `TauCeti.Polylog.blochWigner` carriers: global strict
maximization of Milnor's Lobachevsky function at $\pi / 6 + k\pi$, Milnor's strict maximum for
ideal tetrahedra (in both dihedral angles and complex shape parameters) and ideal octahedra
($v_8 = 8\Lambda(\pi/4) = 4 G$), Thurston's algebraic and angle-sum gluing equations for the
figure-eight knot complement in Neumann–Zagier orthogonal coordinates, and the Agol–Lackenby
combinatorial octahedral upper volume bound.

All proofs use standard Lean axioms only.

## Main definitions

* `PaperLib.KnotTheory.Hyperbolic.lobachevskyMilnorVolume`: transparent alias for
  `HyperbolicSurface.lobachevsky`.
* `PaperLib.KnotTheory.Hyperbolic.regularIdealTetrahedronVolume`,
  `PaperLib.KnotTheory.Hyperbolic.idealTetraAngleVolume`: hyperbolic volume
  $v_3 = 3\Lambda(\pi/3)$ of the regular ideal tetrahedron and dihedral-angle volume of an ideal
  tetrahedron.
* `PaperLib.KnotTheory.Hyperbolic.regularIdealOctahedronVolume`,
  `PaperLib.KnotTheory.Hyperbolic.IdealOctahedronAngles`,
  `PaperLib.KnotTheory.Hyperbolic.octahedronVolume`: regular ideal octahedron volume $v_8$,
  dihedral angle decomposition into four ideal tetrahedra around a central axis, and total
  octahedral volume.
* `PaperLib.KnotTheory.Hyperbolic.ThurstonIdealGluing`,
  `PaperLib.KnotTheory.Hyperbolic.gluingVolume`,
  `PaperLib.KnotTheory.Hyperbolic.figureEightGluing`: positively oriented Thurston gluing equations,
  gluing volume, and the canonical 2-tetrahedron gluing of the figure-eight knot complement.
* `PaperLib.KnotTheory.Hyperbolic.TwistOctahedralDecomposition`,
  `PaperLib.KnotTheory.Hyperbolic.decompositionVolume`: combinatorial decomposition into at most
  $t(D) - 1$ ideal octahedra and its total hyperbolic volume.

## Main results

* `PaperLib.KnotTheory.Hyperbolic.lobachevskyMilnorVolume_eq_pi_div_six_iff`,
  `PaperLib.KnotTheory.Hyperbolic.lobachevskyMilnorVolume_add_two_mul_half_sub`: strict global
  maximum characterization of `HyperbolicSurface.lobachevsky` at $\pi / 6 + k\pi$ and
  Kubert-derived half-angle identity.
* `PaperLib.KnotTheory.Hyperbolic.regularIdealTetrahedron_maxVolume`,
  `PaperLib.KnotTheory.Hyperbolic.blochWigner_eq_regularIdealTetrahedronVolume_iff`: strict
  maximization of ideal tetrahedron volume on dihedral angles and on
  `TauCeti.Polylog.blochWigner`.
* `PaperLib.KnotTheory.Hyperbolic.octahedronVolume_le_regular`,
  `PaperLib.KnotTheory.Hyperbolic.regularIdealOctahedronVolume_eq_four_catalan`: strict
  maximization of ideal octahedral volume at the regular ideal octahedron with volume
  $v_8 = 8\Lambda(\pi/4) = 4\,\mathrm{blochWigner}(i) = 4 G < 4 v_3$.
* `PaperLib.KnotTheory.Hyperbolic.figureEightGluing_completeness`,
  `PaperLib.KnotTheory.Hyperbolic.gluingVolume_figureEight`,
  `PaperLib.KnotTheory.Hyperbolic.figureEightGluing_unique`: Thurston gluing equations,
  completeness, existence, volume $2 v_3$, and uniqueness for the figure-eight knot complement.
* `PaperLib.KnotTheory.Hyperbolic.lacknerTwistNumber_upperVolumeBound`,
  `PaperLib.KnotTheory.Hyperbolic.lacknerTwistNumber_upperVolumeBound_eq_iff`,
  `PaperLib.KnotTheory.Hyperbolic.lacknerTwistNumber_upperVolumeBound_lt_tetrahedral`:
  Agol–Lackenby combinatorial octahedral upper volume bound $v_8 (t(D) - 1)$, with equality
  characterization, sharpness, and strict improvement over $4 v_3 (t(D) - 1)$.

## References

* John Milnor, *Hyperbolic geometry: The first 150 years*, Bull. Amer. Math. Soc. (N.S.) 6 (1982),
  no. 1, 9–24, `doi:10.1090/s0273-0979-1982-14958-8`.
* Uffe Haagerup and Hans J. Munkholm, *Simplices of maximal volume in hyperbolic $n$-space*,
  Acta Math. 147 (1981), 1–11, `doi:10.1007/bf02392865`.
* William P. Thurston, *The Geometry and Topology of Three-Manifolds*, Princeton University
  lecture notes (1980), Chapter 4.
* Igor Rivin, *Euclidean Structures on Simplicial Surfaces and Hyperbolic Volume*,
  Ann. of Math. (1994), `doi:10.2307/2118572`.
* Marc Lackenby, *The volume of hyperbolic alternating link complements* (with an appendix by
  Ian Agol and Dylan Thurston), Proc. London Math. Soc. (2004),
  `doi:10.1112/s0024611503014291`.
* Jessica S. Purcell, *Hyperbolic Knot Theory*, Graduate Studies in Mathematics, Vol. 209,
  Amer. Math. Soc. (2020), `doi:10.1090/gsm/209`.
-/

public section

namespace PaperLib.KnotTheory.Hyperbolic

open scoped Real

/-! ## Section 1: Strict Global Maximum and Half-Angle Identity for Lobachevsky's Function -/

/-- Transparent alias for the canonical Milnor Lobachevsky function
$\Lambda(\theta) = -\int_0^\theta \log |2\sin t|\,dt$. -/
noncomputable abbrev lobachevskyMilnorVolume : ℝ → ℝ :=
  HyperbolicSurface.lobachevsky

private lemma exists_mem_Icc_add_int_mul {p : ℝ} (hp : 0 < p) (θ : ℝ) :
    ∃ (θ₀ : ℝ) (m : ℤ), θ₀ ∈ Set.Icc 0 p ∧ θ = θ₀ + m * p :=
  ⟨θ - ⌊θ / p⌋ * p, ⌊θ / p⌋, ⟨by linarith [(le_div_iff₀ hp).mp (Int.floor_le (θ / p))],
    by linarith [(div_lt_iff₀ hp).mp (Int.lt_floor_add_one (θ / p))]⟩, by ring⟩

/-- Positivity of Milnor's Lobachevsky function at $\pi / 4$. -/
theorem lobachevskyMilnorVolume_pi_div_four_pos : 0 < lobachevskyMilnorVolume (Real.pi / 4) :=
  HyperbolicSurface.lobachevsky_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

/-- Strictness of the maximum at $\pi/6$ on $[0, \pi/2]$: if $\theta \in [0, \pi/2]$ and
$\theta \ne \pi/6$, then $\Lambda(\theta) < \Lambda(\pi/6)$. -/
theorem lobachevskyMilnorVolume_lt_pi_div_six_of_mem_Icc {θ : ℝ}
    (hθ : θ ∈ Set.Icc 0 (Real.pi / 2)) (hne : θ ≠ Real.pi / 6) :
    lobachevskyMilnorVolume θ < lobachevskyMilnorVolume (Real.pi / 6) := by
  refine lt_of_le_of_ne (HyperbolicSurface.lobachevsky_le_lobachevsky_pi_div_six θ) fun heq ↦ ?_
  have hsc := HyperbolicSurface.strictConcaveOn_lobachevsky.2 hθ
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hne
    (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  have hmid_le := HyperbolicSurface.lobachevsky_le_lobachevsky_pi_div_six
    ((1 / 2 : ℝ) • θ + (1 / 2 : ℝ) • (Real.pi / 6))
  simp only [smul_eq_mul] at hsc hmid_le
  linarith

/-- Global characterization of maximizers of Milnor's Lobachevsky function:
$\Lambda(\theta) = \Lambda(\pi/6)$ if and only if $\theta = \pi/6 + k\pi$ for some
$k \in \mathbb{Z}$. -/
theorem lobachevskyMilnorVolume_eq_pi_div_six_iff (θ : ℝ) :
    lobachevskyMilnorVolume θ = lobachevskyMilnorVolume (Real.pi / 6) ↔
      ∃ k : ℤ, θ = Real.pi / 6 + (k : ℝ) * Real.pi := by
  constructor
  · intro heq
    obtain ⟨r, k, hr, hθ_eq⟩ := exists_mem_Icc_add_int_mul Real.pi_pos θ
    have hr_eq : lobachevskyMilnorVolume r = lobachevskyMilnorVolume (Real.pi / 6) := by
      dsimp only [lobachevskyMilnorVolume] at heq ⊢
      rw [hθ_eq, (HyperbolicSurface.lobachevsky_periodic.int_mul k) r] at heq; exact heq
    have hr_le : r ≤ Real.pi / 2 := by
      by_contra hgt; push Not at hgt
      rcases eq_or_lt_of_le hr.2 with rfl | hlt
      · linarith [HyperbolicSurface.lobachevsky_pi, HyperbolicSurface.lobachevsky_pi_div_six_pos]
      · linarith [HyperbolicSurface.lobachevsky_neg_of_mem_Ioo ⟨hgt, hlt⟩,
          HyperbolicSurface.lobachevsky_pi_div_six_pos]
    have hr_pi6 : r = Real.pi / 6 := by
      by_contra hne
      linarith [lobachevskyMilnorVolume_lt_pi_div_six_of_mem_Icc ⟨hr.1, hr_le⟩ hne]
    exact ⟨k, by linarith⟩
  · rintro ⟨k, rfl⟩
    exact HyperbolicSurface.lobachevsky_periodic.int_mul k (Real.pi / 6)

/-- Kubert-derived identity $\Lambda(\theta) + 2\Lambda((\pi - \theta)/2) = 2\Lambda(\theta/2)$
valid for all $\theta \in \mathbb{R}$. -/
theorem lobachevskyMilnorVolume_add_two_mul_half_sub (θ : ℝ) :
    lobachevskyMilnorVolume θ + 2 * lobachevskyMilnorVolume ((Real.pi - θ) / 2) =
      2 * lobachevskyMilnorVolume (θ / 2) := by
  have hdup := HyperbolicSurface.lobachevsky_two_mul (θ / 2)
  have hrefl := HyperbolicSurface.lobachevsky_pi_sub ((Real.pi - θ) / 2)
  rw [show 2 * (θ / 2) = θ by ring] at hdup
  rw [show Real.pi - (Real.pi - θ) / 2 = θ / 2 + Real.pi / 2 by ring] at hrefl
  linarith

/-! ## Section 2: Ideal Hyperbolic Tetrahedron Volume and Unique Strict Maximum -/

/-- Hyperbolic volume of the regular ideal tetrahedron,
$v_3 = 3\Lambda(\pi/3) = 2\Lambda(\pi/6) \approx 1.01494$. -/
noncomputable def regularIdealTetrahedronVolume : ℝ :=
  3 * lobachevskyMilnorVolume (Real.pi / 3)

/-- Hyperbolic volume of an ideal tetrahedron with dihedral angles $\alpha, \beta, \gamma$:
$\Lambda(\alpha) + \Lambda(\beta) + \Lambda(\gamma)$. -/
noncomputable def idealTetraAngleVolume (α β γ : ℝ) : ℝ :=
  lobachevskyMilnorVolume α + lobachevskyMilnorVolume β + lobachevskyMilnorVolume γ

/-- Definitional formula for `idealTetraAngleVolume`. -/
theorem idealTetraAngleVolume_def (α β γ : ℝ) :
    idealTetraAngleVolume α β γ =
      lobachevskyMilnorVolume α + lobachevskyMilnorVolume β + lobachevskyMilnorVolume γ := by
  rfl

/-- Regular ideal tetrahedron volume as $3\Lambda(\pi/3)$. -/
theorem regularIdealTetrahedronVolume_eq_three_mul :
    regularIdealTetrahedronVolume = 3 * lobachevskyMilnorVolume (Real.pi / 3) := by
  rfl

/-- Regular ideal tetrahedron volume as $2\Lambda(\pi/6)$. -/
theorem regularIdealTetrahedronVolume_eq_two_mul :
    regularIdealTetrahedronVolume = 2 * lobachevskyMilnorVolume (Real.pi / 6) := by
  rw [regularIdealTetrahedronVolume_eq_three_mul]
  exact HyperbolicSurface.two_mul_lobachevsky_pi_div_six_eq.symm

/-- Strict positivity of the regular ideal tetrahedron volume $v_3 > 0$. -/
theorem regularIdealTetrahedronVolume_pos : 0 < regularIdealTetrahedronVolume := by
  rw [regularIdealTetrahedronVolume_eq_three_mul]
  linarith [HyperbolicSurface.lobachevsky_pi_div_three_pos]

/-- The regular ideal tetrahedron $(\pi/3, \pi/3, \pi/3)$ achieves volume $v_3$. -/
@[simp] theorem idealTetraAngleVolume_regular :
    idealTetraAngleVolume (Real.pi / 3) (Real.pi / 3) (Real.pi / 3) =
      regularIdealTetrahedronVolume := by
  rw [idealTetraAngleVolume_def, regularIdealTetrahedronVolume_eq_three_mul]
  ring

private theorem lobachevsky_pair_strictMonoOn {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ < Real.pi) :
    StrictMonoOn (fun x ↦ lobachevskyMilnorVolume x + lobachevskyMilnorVolume (Real.pi - θ - x))
      (Set.Icc 0 ((Real.pi - θ) / 2)) := by
  let c : ℝ := (Real.pi - θ) / 2
  have hc : c = (Real.pi - θ) / 2 := rfl
  have hg_cont : Continuous
      (fun x ↦ lobachevskyMilnorVolume x + lobachevskyMilnorVolume (Real.pi - θ - x)) :=
    HyperbolicSurface.continuous_lobachevsky.add
      (HyperbolicSurface.continuous_lobachevsky.comp (continuous_const.sub continuous_id))
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 c) hg_cont.continuousOn fun x hx ↦ ?_
  rw [interior_Icc] at hx
  have hx_mem : x ∈ Set.Ioo 0 Real.pi := ⟨hx.1, by linarith [hx.2, hc]⟩
  have hy_mem : Real.pi - θ - x ∈ Set.Ioo 0 Real.pi := ⟨by linarith [hx.2, hc], by linarith [hx.1]⟩
  have hd2 := (HyperbolicSurface.hasDerivAt_lobachevsky hy_mem).comp x
    (by simpa using (hasDerivAt_id x).const_sub (Real.pi - θ))
  have hd : HasDerivAt (fun t ↦ lobachevskyMilnorVolume t +
    lobachevskyMilnorVolume (Real.pi - θ - t))
      (Real.log (2 * Real.sin (Real.pi - θ - x)) - Real.log (2 * Real.sin x)) x :=
    ((HyperbolicSurface.hasDerivAt_lobachevsky hx_mem).add hd2).congr_deriv (by ring)
  rw [hd.deriv]
  have hsin_x : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx_mem.1 hx_mem.2
  have hsin_diff : Real.sin (Real.pi - θ - x) - Real.sin x = 2 * Real.sin (c - x) * Real.cos c := by
    rw [Real.sin_sub_sin, show (Real.pi - θ - x - x) / 2 = c - x by linarith [hc],
      show (Real.pi - θ - x + x) / 2 = c by linarith [hc]]
  have hsin_cx : 0 < Real.sin (c - x) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.2]) (by linarith [hx.1, hc])
  have hcos_c : 0 < Real.cos c := Real.cos_pos_of_mem_Ioo ⟨by linarith [hc], by linarith [hc]⟩
  have hsin_lt : 2 * Real.sin x < 2 * Real.sin (Real.pi - θ - x) := by
    have : 0 < Real.sin (Real.pi - θ - x) - Real.sin x := by rw [hsin_diff]; positivity
    linarith
  linarith [Real.log_lt_log (by positivity) hsin_lt]

/-- Fixed-angle maximization lemma for ideal tetrahedra: for any positive angles
$\theta, \alpha, \beta > 0$ with $\theta + \alpha + \beta = \pi$,
`idealTetraAngleVolume θ α β ≤ 2 * lobachevskyMilnorVolume (θ / 2)`, with equality if and only
if $\alpha = \beta = (\pi - \theta)/2$. -/
theorem idealTetraAngleVolume_le_two_mul_half {θ α β : ℝ}
    (hθ : 0 < θ) (hα : 0 < α) (hβ : 0 < β) (hsum : θ + α + β = Real.pi) :
    idealTetraAngleVolume θ α β ≤ 2 * lobachevskyMilnorVolume (θ / 2) ∧
      (idealTetraAngleVolume θ α β = 2 * lobachevskyMilnorVolume (θ / 2) ↔
        α = (Real.pi - θ) / 2 ∧ β = (Real.pi - θ) / 2) := by
  let c : ℝ := (Real.pi - θ) / 2
  have hc : c = (Real.pi - θ) / 2 := rfl
  let g : ℝ → ℝ := fun x ↦ lobachevskyMilnorVolume x + lobachevskyMilnorVolume (Real.pi - θ - x)
  have hmono := lobachevsky_pair_strictMonoOn hθ (by linarith : θ < Real.pi)
  have hgc_id : lobachevskyMilnorVolume θ + g c = 2 * lobachevskyMilnorVolume (θ / 2) := by
    have hc2 : Real.pi - θ - c = c := by linarith [hc]
    dsimp only [g]; rw [hc2]; linarith [lobachevskyMilnorVolume_add_two_mul_half_sub θ]
  have hvol_eq : idealTetraAngleVolume θ α β = lobachevskyMilnorVolume θ + g α := by
    rw [idealTetraAngleVolume_def, show β = Real.pi - θ - α by linarith]; dsimp only [g]; ring
  have hg_symm : ∀ x : ℝ, g (Real.pi - θ - x) = g x := fun x ↦ by
    dsimp only [g]; rw [show Real.pi - θ - (Real.pi - θ - x) = x by ring, add_comm]
  have hlt_of_ne : α ≠ c → g α < g c := fun hne ↦ by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hmono ⟨hα.le, hlt.le⟩ ⟨by linarith [hc], le_rfl⟩ hlt
    · rw [← hg_symm α]
      exact hmono ⟨by linarith, by linarith [hc]⟩ ⟨by linarith [hc], le_rfl⟩ (by linarith [hc])
  constructor
  · rw [hvol_eq, ← hgc_id]
    by_cases hαc : α = c
    · rw [hαc]
    · linarith [hlt_of_ne hαc]
  · constructor
    · intro heq
      rw [hvol_eq, ← hgc_id] at heq
      have hαc : α = c := by_contra fun hne ↦ by linarith [hlt_of_ne hne]
      exact ⟨by linarith [hc], by linarith [hc]⟩
    · rintro ⟨rfl, rfl⟩
      rw [hvol_eq, ← hgc_id]

/-- Strict maximization of ideal hyperbolic tetrahedron volume: for all positive dihedral angles
$\alpha, \beta, \gamma > 0$ summing to $\pi$,
`idealTetraAngleVolume α β γ ≤ regularIdealTetrahedronVolume`, with equality if and only if
$\alpha = \beta = \gamma = \pi / 3$. -/
theorem regularIdealTetrahedron_maxVolume {α β γ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hsum : α + β + γ = Real.pi) :
    idealTetraAngleVolume α β γ ≤ regularIdealTetrahedronVolume ∧
      (idealTetraAngleVolume α β γ = regularIdealTetrahedronVolume ↔
        α = Real.pi / 3 ∧ β = Real.pi / 3 ∧ γ = Real.pi / 3) := by
  have hfix := idealTetraAngleVolume_le_two_mul_half hα hβ hγ hsum
  have hv3 := regularIdealTetrahedronVolume_eq_two_mul
  refine ⟨by linarith [hfix.1, HyperbolicSurface.lobachevsky_le_lobachevsky_pi_div_six (α / 2)], ?_⟩
  refine ⟨fun heq ↦ ?_, fun ⟨h1, h2, h3⟩ ↦ by rw [h1, h2, h3]; exact idealTetraAngleVolume_regular⟩
  have hα_half : α / 2 = Real.pi / 6 := by_contra fun hne ↦ by
    have hlt := lobachevskyMilnorVolume_lt_pi_div_six_of_mem_Icc ⟨by linarith, by linarith⟩ hne
    linarith [hfix.1]
  have hmid : idealTetraAngleVolume α β γ = 2 * lobachevskyMilnorVolume (α / 2) := by
    rw [hα_half, ← hv3]; exact heq
  obtain ⟨hβ_eq, _⟩ := hfix.2.mp hmid
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Projection of `regularIdealTetrahedron_maxVolume`: upper bound on ideal tetrahedron volume. -/
theorem idealTetraAngleVolume_le_regular {α β γ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hsum : α + β + γ = Real.pi) :
    idealTetraAngleVolume α β γ ≤ regularIdealTetrahedronVolume :=
  (regularIdealTetrahedron_maxVolume hα hβ hγ hsum).1

/-- Projection of `regularIdealTetrahedron_maxVolume`: uniqueness of the regular maximizer. -/
theorem idealTetraAngleVolume_eq_regular_iff {α β γ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hsum : α + β + γ = Real.pi) :
    idealTetraAngleVolume α β γ = regularIdealTetrahedronVolume ↔
      α = Real.pi / 3 ∧ β = Real.pi / 3 ∧ γ = Real.pi / 3 :=
  (regularIdealTetrahedron_maxVolume hα hβ hγ hsum).2

/-- Non-regular ideal tetrahedron witness: the right-angled ideal tetrahedron
$(\pi/2, \pi/4, \pi/4)$ has volume strictly less than $v_3$. -/
theorem idealTetraAngleVolume_rightAngled_lt_regular :
    idealTetraAngleVolume (Real.pi / 2) (Real.pi / 4) (Real.pi / 4) <
      regularIdealTetrahedronVolume := by
  have hmax := regularIdealTetrahedron_maxVolume
    (show (0 : ℝ) < Real.pi / 2 by linarith [Real.pi_pos])
    (show (0 : ℝ) < Real.pi / 4 by linarith [Real.pi_pos])
    (show (0 : ℝ) < Real.pi / 4 by linarith [Real.pi_pos]) (by ring)
  refine lt_of_le_of_ne hmax.1 fun heq ↦ ?_
  linarith [(hmax.2.mp heq).1, Real.pi_pos]

private lemma lobachevsky_subadditive_of_sum_le_pi_div_two {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b ≤ Real.pi / 2) :
    lobachevskyMilnorVolume (a + b) <
      lobachevskyMilnorVolume a + lobachevskyMilnorVolume b := by
  have hp : 0 < a + b := add_pos ha hb
  have hpart : ∀ x y : ℝ, 0 < x → 0 < y → x + y = a + b →
      x / (a + b) * lobachevskyMilnorVolume (a + b) < lobachevskyMilnorVolume x :=
    fun x y hx hy hxy ↦ by
      have hc := HyperbolicSurface.strictConcaveOn_lobachevsky.2
        ⟨le_rfl, (half_pos Real.pi_pos).le⟩ ⟨hp.le, hab⟩ hp.ne (div_pos hy hp) (div_pos hx hp)
        (by rw [← add_div, add_comm y x, hxy, div_self hp.ne'])
      simp only [zero_add, smul_eq_mul, HyperbolicSurface.lobachevsky_zero, mul_zero] at hc
      rwa [div_mul_cancel₀ _ hp.ne'] at hc
  have hsum : (a / (a + b) + b / (a + b)) * lobachevskyMilnorVolume (a + b) <
      lobachevskyMilnorVolume a + lobachevskyMilnorVolume b := by
    linarith [hpart a b ha hb rfl, hpart b a hb ha (add_comm b a)]
  rwa [← add_div, div_self hp.ne', one_mul] at hsum

private lemma lobachevsky_sum_pos_of_sum_eq_pi {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (habc : a + b + c = Real.pi) :
    0 < lobachevskyMilnorVolume a + lobachevskyMilnorVolume b + lobachevskyMilnorVolume c := by
  have hpi2 : ∀ u v w : ℝ, 0 < u → 0 < v → u + v + w = Real.pi → Real.pi / 2 ≤ w →
      0 < lobachevskyMilnorVolume u + lobachevskyMilnorVolume v + lobachevskyMilnorVolume w :=
    fun u v w hu hv huvw hw_ge ↦ by
      dsimp only [lobachevskyMilnorVolume]
      rw [show w = Real.pi - (u + v) by linarith, HyperbolicSurface.lobachevsky_pi_sub]
      linarith [lobachevsky_subadditive_of_sum_le_pi_div_two hu hv (by linarith)]
  rcases le_or_gt (Real.pi / 2) a with ha_ge | ha_lt
  · linarith [hpi2 b c a hb hc (by linarith) ha_ge]
  rcases le_or_gt (Real.pi / 2) b with hb_ge | hb_lt
  · linarith [hpi2 a c b ha hc (by linarith) hb_ge]
  rcases le_or_gt (Real.pi / 2) c with hc_ge | hc_lt
  · exact hpi2 a b c ha hb habc hc_ge
  linarith [HyperbolicSurface.lobachevsky_pos_of_mem_Ioo ⟨ha, ha_lt⟩,
    HyperbolicSurface.lobachevsky_pos_of_mem_Ioo ⟨hb, hb_lt⟩,
    HyperbolicSurface.lobachevsky_pos_of_mem_Ioo ⟨hc, hc_lt⟩]

/-- Every positively oriented ideal tetrahedron (with dihedral angles $\alpha, \beta, \gamma > 0$
summing to $\pi$) has strictly positive hyperbolic volume. -/
theorem idealTetraAngleVolume_pos {α β γ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hsum : α + β + γ = Real.pi) :
    0 < idealTetraAngleVolume α β γ := by
  rw [idealTetraAngleVolume_def]
  exact lobachevsky_sum_pos_of_sum_eq_pi hα hβ hγ hsum

/-- Milnor's angle-sum identification of the canonical Bloch–Wigner dilogarithm
`TauCeti.Polylog.blochWigner` with `idealTetraAngleVolume`. -/
theorem blochWigner_eq_idealTetraAngleVolume (z : ℂ) :
    TauCeti.Polylog.blochWigner z =
      idealTetraAngleVolume (Complex.arg z) (Complex.arg (1 - z⁻¹)) (Complex.arg (1 - z)⁻¹) :=
  TauCeti.Polylog.blochWigner_eq_lobachevsky_arg z

/-- Universal upper bound $D(z) \le v_3$ for the canonical Bloch–Wigner dilogarithm. -/
theorem blochWigner_le_regularIdealTetrahedronVolume (z : ℂ) :
    TauCeti.Polylog.blochWigner z ≤ regularIdealTetrahedronVolume :=
  TauCeti.Polylog.blochWigner_le_three_mul_lobachevsky_pi_div_three z

/-- Regular ideal tetrahedron evaluation $D(e^{i\pi/3}) = v_3$. -/
theorem blochWigner_exp_pi_div_three_mul_I_eq_regular :
    TauCeti.Polylog.blochWigner (Complex.exp ((Real.pi / 3 : ℝ) * Complex.I)) =
      regularIdealTetrahedronVolume :=
  TauCeti.Polylog.blochWigner_exp_pi_div_three_mul_I

private lemma arg_pos_of_im_pos {z : ℂ} (hz : 0 < z.im) : 0 < Complex.arg z :=
  lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hz.le) fun h ↦
    ne_of_gt hz (Complex.arg_eq_zero_iff.mp h.symm).2

private lemma one_sub_inv_im_pos {z : ℂ} (hz : 0 < z.im) : 0 < (1 - z⁻¹).im := by
  rw [Complex.sub_im, Complex.one_im, Complex.inv_im, zero_sub, neg_div, neg_neg]
  exact div_pos hz (Complex.normSq_pos.mpr fun h ↦ by simp [h] at hz)

private lemma inv_one_sub_im_pos {z : ℂ} (hz : 0 < z.im) : 0 < ((1 - z)⁻¹).im := by
  have h1z : 1 - z ≠ 0 := fun h ↦ by
    have := congrArg Complex.im (eq_of_sub_eq_zero h); simp at this; linarith
  rw [Complex.inv_im, Complex.sub_im, Complex.one_im, zero_sub, neg_neg]
  exact div_pos hz (Complex.normSq_pos.mpr h1z)

private theorem exp_pi_div_three_mul_I_re_im :
    (Complex.exp ((Real.pi / 3 : ℝ) * Complex.I)).re = 1 / 2 ∧
      (Complex.exp ((Real.pi / 3 : ℝ) * Complex.I)).im = Real.sqrt 3 / 2 :=
  ⟨by rw [Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_three],
   by rw [Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_three]⟩

/-- Unique strict global maximizer of `TauCeti.Polylog.blochWigner` on $\mathbb{C}$:
$D(z) = v_3$ if and only if $z = e^{i\pi/3}$. -/
theorem blochWigner_eq_regularIdealTetrahedronVolume_iff (z : ℂ) :
    TauCeti.Polylog.blochWigner z = regularIdealTetrahedronVolume ↔
      z = Complex.exp ((Real.pi / 3 : ℝ) * Complex.I) := by
  constructor
  · intro heq
    have hz_im : 0 < z.im := (TauCeti.Polylog.blochWigner_pos_iff z).mp
      (by linarith [regularIdealTetrahedronVolume_pos])
    have harg_sum := TauCeti.Polylog.arg_add_arg_one_sub_inv_add_arg_inv_one_sub hz_im
    have ha1 := arg_pos_of_im_pos hz_im
    have ha2 := arg_pos_of_im_pos (one_sub_inv_im_pos hz_im)
    have ha3 := arg_pos_of_im_pos (inv_one_sub_im_pos hz_im)
    rw [blochWigner_eq_idealTetraAngleVolume] at heq
    obtain ⟨harg_z, _, harg_inv⟩ :=
      (idealTetraAngleVolume_eq_regular_iff ha1 ha2 ha3 harg_sum).mp heq
    have hz_ne : z ≠ 0 := fun h0 ↦ by simp [h0] at hz_im
    have hz_re : z.re = ‖z‖ * (1 / 2) := by
      have h := Complex.cos_arg hz_ne
      rw [harg_z, Real.cos_pi_div_three] at h
      have hmul := (div_eq_iff (norm_ne_zero_iff.mpr hz_ne)).mp h.symm; linarith
    have hz_im_eq : z.im = ‖z‖ * (Real.sqrt 3 / 2) := by
      have h := Complex.sin_arg z
      rw [harg_z, Real.sin_pi_div_three] at h
      have hmul := (div_eq_iff (norm_ne_zero_iff.mpr hz_ne)).mp h.symm; linarith
    have h1z0 : 1 - z ≠ 0 := fun h0 ↦ by
      have : (1 - z).im = 0 := by rw [h0]; simp
      simp only [Complex.sub_im, Complex.one_im] at this; linarith
    have h1z_ne : (1 - z)⁻¹ ≠ 0 := inv_ne_zero h1z0
    have hinv_re : ((1 - z)⁻¹).re = ‖(1 - z)⁻¹‖ * (1 / 2) := by
      have h := Complex.cos_arg h1z_ne
      rw [harg_inv, Real.cos_pi_div_three] at h
      have hmul := (div_eq_iff (norm_ne_zero_iff.mpr h1z_ne)).mp h.symm; linarith
    have hinv_im : ((1 - z)⁻¹).im = ‖(1 - z)⁻¹‖ * (Real.sqrt 3 / 2) := by
      have h := Complex.sin_arg (1 - z)⁻¹
      rw [harg_inv, Real.sin_pi_div_three] at h
      have hmul := (div_eq_iff (norm_ne_zero_iff.mpr h1z_ne)).mp h.symm; linarith
    have hratio : ((1 - z)⁻¹).im = Real.sqrt 3 * ((1 - z)⁻¹).re := by rw [hinv_re, hinv_im]; ring
    rw [Complex.inv_im, Complex.inv_re, Complex.sub_im, Complex.one_im, Complex.sub_re,
      Complex.one_re] at hratio
    have hrel : z.im = Real.sqrt 3 * (1 - z.re) := by
      have hns : Complex.normSq (1 - z) ≠ 0 := (Complex.normSq_pos.mpr h1z0).ne'
      field_simp [hns] at hratio; linarith
    have hnorm_z : ‖z‖ = 1 := by
      rw [hz_re, hz_im_eq] at hrel
      have hmul : Real.sqrt 3 * (‖z‖ - 1) = 0 := by linarith
      linarith [(mul_eq_zero.mp hmul).resolve_left (Real.sqrt_pos.mpr (by norm_num)).ne']
    obtain ⟨hre_exp, him_exp⟩ := exp_pi_div_three_mul_I_re_im
    apply Complex.ext
    · rw [hz_re, hnorm_z, hre_exp]; ring
    · rw [hz_im_eq, hnorm_z, him_exp]; ring
  · rintro rfl
    exact blochWigner_exp_pi_div_three_mul_I_eq_regular

/-- Exact value of the Bloch–Wigner dilogarithm at $i$ in terms of Lobachevsky's function:
$D(i) = 2\Lambda(\pi/4)$. -/
theorem blochWigner_I_eq_two_mul_lobachevsky :
    TauCeti.Polylog.blochWigner Complex.I = 2 * lobachevskyMilnorVolume (Real.pi / 4) := by
  have h1pI : (1 : ℂ) + Complex.I =
      ((Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by
    have hsq : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by
      rw [← mul_div_assoc, Real.mul_self_sqrt (by norm_num)]; norm_num
    apply Complex.ext
    · rw [Complex.add_re, Complex.one_re, Complex.I_re, add_zero, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_four]; linarith
    · rw [Complex.add_im, Complex.one_im, Complex.I_im, zero_add, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_four]; linarith
  have harg_1pI : Complex.arg ((1 : ℂ) + Complex.I) = Real.pi / 4 := by
    rw [h1pI, Complex.arg_real_mul _ (Real.sqrt_pos.mpr (by norm_num)), Complex.arg_exp_mul_I]
    exact (toIocMod_eq_self Real.two_pi_pos).mpr
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have h2 : Complex.arg (1 - Complex.I⁻¹) = Real.pi / 4 := by
    rw [Complex.inv_I, sub_neg_eq_add, harg_1pI]
  have h3 : Complex.arg ((1 - Complex.I)⁻¹) = Real.pi / 4 := by
    have hmul : (1 - Complex.I) * ((1 / 2 : ℝ) * ((1 : ℂ) + Complex.I)) = 1 := by
      push_cast
      calc (1 - Complex.I) * (1 / 2 * (1 + Complex.I))
          = (1 - Complex.I ^ 2) / 2 := by ring
        _ = (1 - (-1)) / 2 := by rw [Complex.I_sq]
        _ = 1 := by norm_num
    have hinv : (1 - Complex.I)⁻¹ = ((1 / 2 : ℝ) : ℂ) * ((1 : ℂ) + Complex.I) :=
      inv_eq_of_mul_eq_one_right (by simpa using hmul)
    rw [hinv, Complex.arg_real_mul _ (by norm_num), harg_1pI]
  rw [blochWigner_eq_idealTetraAngleVolume, idealTetraAngleVolume_def, Complex.arg_I, h2, h3]
  dsimp only [lobachevskyMilnorVolume]
  rw [HyperbolicSurface.lobachevsky_pi_div_two]
  ring

/-! ## Section 3: Regular Ideal Octahedron Volume and Strict Octahedral Maximization -/

/-- Hyperbolic volume of the regular ideal octahedron,
$v_8 = 8\Lambda(\pi/4) = 4 D(i) = 4 G$. -/
noncomputable def regularIdealOctahedronVolume : ℝ :=
  8 * lobachevskyMilnorVolume (Real.pi / 4)

/-- Definitional formula for `regularIdealOctahedronVolume`. -/
theorem regularIdealOctahedronVolume_def :
    regularIdealOctahedronVolume = 8 * lobachevskyMilnorVolume (Real.pi / 4) := by
  rfl

/-- Regular ideal octahedron volume as four right-angled ideal tetrahedra
$(\pi/2, \pi/4, \pi/4)$. -/
theorem regularIdealOctahedronVolume_eq_four_tetra :
    regularIdealOctahedronVolume =
      4 * idealTetraAngleVolume (Real.pi / 2) (Real.pi / 4) (Real.pi / 4) := by
  rw [regularIdealOctahedronVolume, idealTetraAngleVolume_def]
  dsimp only [lobachevskyMilnorVolume]
  rw [HyperbolicSurface.lobachevsky_pi_div_two]
  ring

/-- Regular ideal octahedron volume via the Bloch–Wigner dilogarithm at $i$:
$v_8 = 4 D(i)$. -/
theorem regularIdealOctahedronVolume_eq_four_blochWigner_I :
    regularIdealOctahedronVolume = 4 * TauCeti.Polylog.blochWigner Complex.I := by
  rw [regularIdealOctahedronVolume_def, blochWigner_I_eq_two_mul_lobachevsky]
  ring

/-- The regular ideal octahedron volume equals four times Catalan's constant:
$v_8 = 4 G = 4 \sum_{n=0}^{\infty} (-1)^n / (2n + 1)^2$. -/
theorem regularIdealOctahedronVolume_eq_four_catalan :
    regularIdealOctahedronVolume =
      4 * ∑' n : ℕ, (-1 : ℝ) ^ n / ((2 * n + 1 : ℝ) ^ 2) := by
  rw [regularIdealOctahedronVolume_eq_four_blochWigner_I, TauCeti.Polylog.blochWigner_I]

/-- Strict positivity of the regular ideal octahedron volume $v_8 > 0$. -/
theorem regularIdealOctahedronVolume_pos : 0 < regularIdealOctahedronVolume := by
  rw [regularIdealOctahedronVolume]
  linarith [lobachevskyMilnorVolume_pi_div_four_pos]

/-- Strict inequality $v_8 < 4 v_3$ between the regular ideal octahedron and four regular ideal
tetrahedra. -/
theorem regularIdealOctahedronVolume_lt_four_mul_regularIdealTetrahedronVolume :
    regularIdealOctahedronVolume < 4 * regularIdealTetrahedronVolume := by
  rw [regularIdealOctahedronVolume, regularIdealTetrahedronVolume_eq_two_mul]
  have hlt : lobachevskyMilnorVolume (Real.pi / 4) < lobachevskyMilnorVolume (Real.pi / 6) := by
    apply lobachevskyMilnorVolume_lt_pi_div_six_of_mem_Icc
    · constructor <;> linarith [Real.pi_pos]
    · linarith [Real.pi_pos]
  linarith

/-- Dihedral angle assignment of an ideal hyperbolic octahedron decomposed into four ideal
tetrahedra sharing a central axis, with positive dihedral angles summing to $\pi$ on each ideal
tetrahedron and central-axis angles summing to $2\pi$. -/
structure IdealOctahedronAngles where
  /-- Central-axis dihedral angles of the four ideal tetrahedra around the axis. -/
  θ : Fin 4 → ℝ
  /-- First off-axis dihedral angles of the four ideal tetrahedra. -/
  α : Fin 4 → ℝ
  /-- Second off-axis dihedral angles of the four ideal tetrahedra. -/
  β : Fin 4 → ℝ
  /-- Positivity of the central-axis dihedral angles. -/
  θ_pos : ∀ k : Fin 4, 0 < θ k
  /-- Positivity of the first off-axis dihedral angles. -/
  α_pos : ∀ k : Fin 4, 0 < α k
  /-- Positivity of the second off-axis dihedral angles. -/
  β_pos : ∀ k : Fin 4, 0 < β k
  /-- Euclidean angle sum $\theta_k + \alpha_k + \beta_k = \pi$ at each ideal tetrahedron. -/
  angle_sum : ∀ k : Fin 4, θ k + α k + β k = Real.pi
  /-- Total dihedral angle $2\pi$ around the central axis. -/
  axis_sum : ∑ k : Fin 4, θ k = 2 * Real.pi

/-- Total hyperbolic volume of an ideal octahedron given by `IdealOctahedronAngles`. -/
noncomputable def octahedronVolume (O : IdealOctahedronAngles) : ℝ :=
  ∑ k : Fin 4, idealTetraAngleVolume (O.θ k) (O.α k) (O.β k)

/-- Definitional formula for `octahedronVolume`. -/
theorem octahedronVolume_def (O : IdealOctahedronAngles) :
    octahedronVolume O = ∑ k : Fin 4, idealTetraAngleVolume (O.θ k) (O.α k) (O.β k) := by
  rfl

/-- Strict positivity of the volume of every positively oriented ideal octahedron. -/
theorem octahedronVolume_pos (O : IdealOctahedronAngles) : 0 < octahedronVolume O := by
  rw [octahedronVolume_def]
  apply Finset.sum_pos
  · intro k _
    exact idealTetraAngleVolume_pos (O.θ_pos k) (O.α_pos k) (O.β_pos k) (O.angle_sum k)
  · exact Finset.univ_nonempty

private theorem jensen_four_strictConcave {f : ℝ → ℝ} {s : Set ℝ}
    (hf : StrictConcaveOn ℝ s f) {x : Fin 4 → ℝ} (hx : ∀ k : Fin 4, x k ∈ s) :
    (∑ k : Fin 4, f (x k)) ≤ 4 * f ((∑ k : Fin 4, x k) / 4) ∧
      ((∑ k : Fin 4, f (x k)) = 4 * f ((∑ k : Fin 4, x k) / 4) ↔
        ∀ k : Fin 4, x k = (∑ j : Fin 4, x j) / 4) := by
  have hsum_eq : (∑ k : Fin 4, x k) = x 0 + x 1 + x 2 + x 3 := Fin.sum_univ_four x
  have hf_sum_eq : (∑ k : Fin 4, f (x k)) = f (x 0) + f (x 1) + f (x 2) + f (x 3) :=
    Fin.sum_univ_four (fun k ↦ f (x k))
  have hconc := hf.concaveOn
  have hnn : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hpos : (0 : ℝ) < 1 / 2 := by norm_num
  have h1 : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have h01_mem : (x 0 + x 1) / 2 ∈ s := by
    have h := hconc.1 (hx 0) (hx 1) hnn hnn h1
    simp only [smul_eq_mul] at h; convert h using 1; ring
  have h23_mem : (x 2 + x 3) / 2 ∈ s := by
    have h := hconc.1 (hx 2) (hx 3) hnn hnn h1
    simp only [smul_eq_mul] at h; convert h using 1; ring
  have h01_le : (f (x 0) + f (x 1)) / 2 ≤ f ((x 0 + x 1) / 2) := by
    have h := hconc.2 (hx 0) (hx 1) hnn hnn h1
    simp only [smul_eq_mul] at h
    convert h using 1
    · ring
    · congr 1; ring
  have h23_le : (f (x 2) + f (x 3)) / 2 ≤ f ((x 2 + x 3) / 2) := by
    have h := hconc.2 (hx 2) (hx 3) hnn hnn h1
    simp only [smul_eq_mul] at h
    convert h using 1
    · ring
    · congr 1; ring
  have hmid_le : (f ((x 0 + x 1) / 2) + f ((x 2 + x 3) / 2)) / 2 ≤
      f ((x 0 + x 1 + x 2 + x 3) / 4) := by
    have h := hconc.2 h01_mem h23_mem hnn hnn h1
    simp only [smul_eq_mul] at h
    convert h using 1
    · ring
    · congr 1; ring
  refine ⟨by rw [hf_sum_eq, hsum_eq]; linarith, ⟨fun heq ↦ ?_, fun hall ↦ ?_⟩⟩
  · rw [hf_sum_eq, hsum_eq] at heq
    have h01_eq : x 0 = x 1 := by_contra fun hne ↦ by
      have hlt := hf.2 (hx 0) (hx 1) hne hpos hpos h1
      simp only [smul_eq_mul] at hlt
      have hlt' : (f (x 0) + f (x 1)) / 2 < f ((x 0 + x 1) / 2) := by
        convert hlt using 1
        · ring
        · congr 1; ring
      linarith
    have h23_eq : x 2 = x 3 := by_contra fun hne ↦ by
      have hlt := hf.2 (hx 2) (hx 3) hne hpos hpos h1
      simp only [smul_eq_mul] at hlt
      have hlt' : (f (x 2) + f (x 3)) / 2 < f ((x 2 + x 3) / 2) := by
        convert hlt using 1
        · ring
        · congr 1; ring
      linarith
    have hpair_eq : (x 0 + x 1) / 2 = (x 2 + x 3) / 2 := by_contra fun hne ↦ by
      have hlt := hf.2 h01_mem h23_mem hne hpos hpos h1
      simp only [smul_eq_mul] at hlt
      have hlt' : (f ((x 0 + x 1) / 2) + f ((x 2 + x 3) / 2)) / 2 <
          f ((x 0 + x 1 + x 2 + x 3) / 4) := by
        convert hlt using 1
        · ring
        · congr 1; ring
      linarith
    intro k; rw [hsum_eq]; fin_cases k <;> dsimp <;> linarith
  · have hconst : ∀ k : Fin 4, f (x k) = f ((∑ j : Fin 4, x j) / 4) := fun k ↦ by rw [hall k]
    simp [hconst]

/-- Strict maximization of ideal hyperbolic octahedron volume: every ideal octahedron has volume
at most $v_8 = 8\Lambda(\pi/4) = 4 G$, with equality if and only if all four constituent
tetrahedra are right-angled with dihedral angles $(\pi/2, \pi/4, \pi/4)$. -/
theorem octahedronVolume_le_regular (O : IdealOctahedronAngles) :
    octahedronVolume O ≤ regularIdealOctahedronVolume ∧
      (octahedronVolume O = regularIdealOctahedronVolume ↔
        ∀ k : Fin 4, O.θ k = Real.pi / 2 ∧ O.α k = Real.pi / 4 ∧ O.β k = Real.pi / 4) := by
  have hfix : ∀ k : Fin 4, idealTetraAngleVolume (O.θ k) (O.α k) (O.β k) ≤
      2 * lobachevskyMilnorVolume (O.θ k / 2) := fun k ↦
    (idealTetraAngleVolume_le_two_mul_half (O.θ_pos k) (O.α_pos k) (O.β_pos k) (O.angle_sum k)).1
  have hsum_le : octahedronVolume O ≤ 2 * ∑ k : Fin 4, lobachevskyMilnorVolume (O.θ k / 2) := by
    rw [octahedronVolume_def, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ ↦ hfix k
  have hmem : ∀ k : Fin 4, O.θ k / 2 ∈ Set.Icc 0 (Real.pi / 2) := fun k ↦
    ⟨by linarith [O.θ_pos k], by linarith [O.α_pos k, O.β_pos k, O.angle_sum k]⟩
  have havg : (∑ k : Fin 4, O.θ k / 2) / 4 = Real.pi / 4 := by
    rw [← Finset.sum_div, O.axis_sum]; ring
  have hjensen := jensen_four_strictConcave HyperbolicSurface.strictConcaveOn_lobachevsky hmem
  rw [havg] at hjensen
  have hv8 : regularIdealOctahedronVolume = 8 * lobachevskyMilnorVolume (Real.pi / 4) :=
    regularIdealOctahedronVolume_def
  refine ⟨by linarith [hjensen.1], ⟨fun heq ↦ ?_, fun hall ↦ ?_⟩⟩
  · have hj_eq : (∑ k : Fin 4, lobachevskyMilnorVolume (O.θ k / 2)) =
        4 * lobachevskyMilnorVolume (Real.pi / 4) := by linarith [hjensen.1]
    have hθ_half : ∀ k : Fin 4, O.θ k / 2 = Real.pi / 4 := hjensen.2.mp hj_eq
    have hsum_eq : octahedronVolume O = ∑ k : Fin 4, (2 * lobachevskyMilnorVolume (O.θ k / 2)) := by
      rw [← Finset.mul_sum, hj_eq]; linarith
    have hterm_eq : ∀ k : Fin 4,
        idealTetraAngleVolume (O.θ k) (O.α k) (O.β k) = 2 * lobachevskyMilnorVolume (O.θ k / 2) :=
      fun k ↦ (Finset.sum_eq_sum_iff_of_le (fun j _ ↦ hfix j)).mp hsum_eq k (Finset.mem_univ k)
    intro k
    have hθk : O.θ k = Real.pi / 2 := by linarith [hθ_half k]
    obtain ⟨hαk, hβk⟩ := (idealTetraAngleVolume_le_two_mul_half
      (O.θ_pos k) (O.α_pos k) (O.β_pos k) (O.angle_sum k)).2.mp (hterm_eq k)
    exact ⟨hθk, by linarith, by linarith⟩
  · rw [octahedronVolume_def, regularIdealOctahedronVolume_eq_four_tetra]
    have hterm : ∀ k : Fin 4, idealTetraAngleVolume (O.θ k) (O.α k) (O.β k) =
        idealTetraAngleVolume (Real.pi / 2) (Real.pi / 4) (Real.pi / 4) := fun k ↦ by
      obtain ⟨h1, h2, h3⟩ := hall k; rw [h1, h2, h3]
    simp [hterm]

/-- The canonical regular ideal octahedron with angles $(\pi/2, \pi/4, \pi/4)$ on all four
constituent ideal tetrahedra. -/
noncomputable def regularIdealOctahedronAngles : IdealOctahedronAngles where
  θ := fun _ ↦ Real.pi / 2
  α := fun _ ↦ Real.pi / 4
  β := fun _ ↦ Real.pi / 4
  θ_pos := fun _ ↦ by linarith [Real.pi_pos]
  α_pos := fun _ ↦ by linarith [Real.pi_pos]
  β_pos := fun _ ↦ by linarith [Real.pi_pos]
  angle_sum := fun _ ↦ by ring
  axis_sum := by rw [Fin.sum_univ_four]; ring

/-- The regular ideal octahedron achieves exact volume $v_8$. -/
@[simp] theorem octahedronVolume_regular :
    octahedronVolume regularIdealOctahedronAngles = regularIdealOctahedronVolume :=
  (octahedronVolume_le_regular regularIdealOctahedronAngles).2.mpr (fun _ ↦ ⟨rfl, rfl, rfl⟩)

/-- A concrete non-regular (skew) ideal octahedron with central-axis angles
$(\pi/3, \pi/3, 2\pi/3, 2\pi/3)$. -/
noncomputable def skewIdealOctahedronAngles : IdealOctahedronAngles where
  θ := ![Real.pi / 3, Real.pi / 3, 2 * Real.pi / 3, 2 * Real.pi / 3]
  α := ![Real.pi / 3, Real.pi / 3, Real.pi / 6, Real.pi / 6]
  β := ![Real.pi / 3, Real.pi / 3, Real.pi / 6, Real.pi / 6]
  θ_pos := fun k ↦ by fin_cases k <;> dsimp <;> linarith [Real.pi_pos]
  α_pos := fun k ↦ by fin_cases k <;> dsimp <;> linarith [Real.pi_pos]
  β_pos := fun k ↦ by fin_cases k <;> dsimp <;> linarith [Real.pi_pos]
  angle_sum := fun k ↦ by fin_cases k <;> dsimp <;> ring
  axis_sum := by rw [Fin.sum_univ_four]; dsimp; ring

/-- The skew ideal octahedron has volume strictly less than $v_8$. -/
theorem octahedronVolume_skew_lt_regular :
    octahedronVolume skewIdealOctahedronAngles < regularIdealOctahedronVolume := by
  have h := octahedronVolume_le_regular skewIdealOctahedronAngles
  refine lt_of_le_of_ne h.1 fun heq ↦ ?_
  have h0 := (h.2.mp heq 0).1
  dsimp [skewIdealOctahedronAngles] at h0; linarith [Real.pi_pos]

/-! ## Section 4: Thurston Gluing Equations and the Figure-Eight Knot Complement -/

/-- A positively oriented Thurston gluing system of `m` ideal tetrahedra and `e` edges, encoding
both the algebraic edge-product equations and the dihedral angle-sum completeness equations. -/
structure ThurstonIdealGluing (m e : ℕ) where
  /-- Complex shape parameters of the `m` positively oriented ideal tetrahedra. -/
  z : Fin m → ℂ
  /-- Positive orientation ($\mathrm{Im} z_i > 0$) of each ideal tetrahedron. -/
  im_pos : ∀ i : Fin m, 0 < (z i).im
  /-- Multiplicity of shape parameter $z_i$ around edge $j$. -/
  a : Fin e → Fin m → ℕ
  /-- Multiplicity of shape parameter $1 - z_i^{-1}$ around edge $j$. -/
  b : Fin e → Fin m → ℕ
  /-- Multiplicity of shape parameter $(1 - z_i)^{-1}$ around edge $j$. -/
  c : Fin e → Fin m → ℕ
  /-- Algebraic Thurston edge-product equation at each edge $j$. -/
  edge_prod : ∀ j : Fin e,
    ∏ i : Fin m, (z i) ^ (a j i) * (1 - (z i)⁻¹) ^ (b j i) * ((1 - z i)⁻¹) ^ (c j i) = 1
  /-- Dihedral angle-sum completeness equation ($\sum = 2\pi$) at each edge $j$. -/
  edge_angle : ∀ j : Fin e,
    ∑ i : Fin m, ((a j i : ℝ) * Complex.arg (z i) +
      (b j i : ℝ) * Complex.arg (1 - (z i)⁻¹) +
      (c j i : ℝ) * Complex.arg ((1 - z i)⁻¹)) = 2 * Real.pi

/-- Total hyperbolic volume of a Thurston gluing system, given by the sum of Bloch–Wigner
volumes of its shape parameters. -/
noncomputable def gluingVolume {m e : ℕ} (G : ThurstonIdealGluing m e) : ℝ :=
  ∑ i : Fin m, TauCeti.Polylog.blochWigner (G.z i)

/-- Definitional formula for `gluingVolume`. -/
theorem gluingVolume_def {m e : ℕ} (G : ThurstonIdealGluing m e) :
    gluingVolume G = ∑ i : Fin m, TauCeti.Polylog.blochWigner (G.z i) := by
  rfl

/-- Positivity of the hyperbolic volume of any nonempty Thurston gluing system. -/
theorem gluingVolume_pos {m e : ℕ} (hm : 0 < m) (G : ThurstonIdealGluing m e) :
    0 < gluingVolume G := by
  rw [gluingVolume_def]
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  exact Finset.sum_pos
    (fun i _ ↦ (TauCeti.Polylog.blochWigner_pos_iff (G.z i)).mpr (G.im_pos i))
    Finset.univ_nonempty

/-- Universal upper bound $\mathrm{Vol}(G) \le m \cdot v_3$ for a Thurston gluing system of $m$
ideal tetrahedra, with equality if and only if every shape parameter is $e^{i\pi/3}$. -/
theorem gluingVolume_le_regular {m e : ℕ} (G : ThurstonIdealGluing m e) :
    gluingVolume G ≤ (m : ℝ) * regularIdealTetrahedronVolume ∧
      (gluingVolume G = (m : ℝ) * regularIdealTetrahedronVolume ↔
        ∀ i : Fin m, G.z i = Complex.exp ((Real.pi / 3 : ℝ) * Complex.I)) := by
  have hterm : ∀ i : Fin m, TauCeti.Polylog.blochWigner (G.z i) ≤ regularIdealTetrahedronVolume :=
    fun i ↦ blochWigner_le_regularIdealTetrahedronVolume (G.z i)
  have hsum_const : ∑ _i : Fin m, regularIdealTetrahedronVolume =
      (m : ℝ) * regularIdealTetrahedronVolume := by simp
  refine ⟨by rw [gluingVolume_def, ← hsum_const]; exact Finset.sum_le_sum fun i _ ↦ hterm i,
    ⟨fun heq i ↦ ?_, fun hall ↦ ?_⟩⟩
  · rw [gluingVolume_def, ← hsum_const] at heq
    exact (blochWigner_eq_regularIdealTetrahedronVolume_iff (G.z i)).mp
      ((Finset.sum_eq_sum_iff_of_le (fun j _ ↦ hterm j)).mp heq i (Finset.mem_univ i))
  · rw [gluingVolume_def]
    simp [fun i ↦ (blochWigner_eq_regularIdealTetrahedronVolume_iff (G.z i)).mpr (hall i)]

/-- Algebraic identities satisfied by the regular ideal tetrahedron shape parameter
$\omega = e^{i\pi/3}$. -/
theorem regularShapeParam_sq_sub_add_one :
    let ω : ℂ := Complex.exp ((Real.pi / 3 : ℝ) * Complex.I)
    ω ^ 2 - ω + 1 = 0 ∧ ω * (1 - ω) = 1 ∧ 1 - ω⁻¹ = ω ∧ (1 - ω)⁻¹ = ω := by
  set ω : ℂ := Complex.exp ((Real.pi / 3 : ℝ) * Complex.I)
  obtain ⟨hre, him⟩ := exp_pi_div_three_mul_I_re_im
  have hω_eq : ω = (1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> [ (rw [hre]; norm_num) ; (rw [him]; simp) ]
  have hsq : ω ^ 2 - ω + 1 = 0 := by
    rw [hω_eq]
    apply Complex.ext <;> [ (simp [sq]; ring_nf; norm_num) ; (simp [sq]; ring_nf) ]
  have hmul : ω * (1 - ω) = 1 := by linear_combination -hsq
  exact ⟨hsq, hmul, by rw [inv_eq_of_mul_eq_one_right hmul]; ring, inv_eq_of_mul_eq_one_left hmul⟩

/-- The canonical 2-tetrahedron Thurston gluing system of the figure-eight knot complement in
Thurston–Neumann–Zagier coordinates, where Edge 0 is
$z^2 (1 - z^{-1}) w^2 (1 - w^{-1}) = z (1 - z) w (1 - w) = 1$ and Edge 1 is
$(1 - z^{-1}) (1 - z)^{-2} (1 - w^{-1}) (1 - w)^{-2} = (z (1 - z) w (1 - w))^{-1} = 1$,
realized at the regular shape parameters $z = w = e^{i\pi/3}$. -/
noncomputable def figureEightGluing : ThurstonIdealGluing 2 2 where
  z := ![Complex.exp ((Real.pi / 3 : ℝ) * Complex.I),
         Complex.exp ((Real.pi / 3 : ℝ) * Complex.I)]
  im_pos := fun i ↦ by
    obtain ⟨_, him⟩ := exp_pi_div_three_mul_I_re_im
    fin_cases i <;> dsimp <;> rw [him] <;> positivity
  a := ![![2, 2], ![0, 0]]
  b := ![![1, 1], ![1, 1]]
  c := ![![0, 0], ![2, 2]]
  edge_prod := fun j ↦ by
    set ω : ℂ := Complex.exp ((Real.pi / 3 : ℝ) * Complex.I)
    obtain ⟨hsq, _, hinv2, hinv1⟩ := regularShapeParam_sq_sub_add_one
    have hω6 : ω ^ 6 = 1 := by
      have hω3 : ω ^ 3 = -1 := by linear_combination (ω + 1) * hsq
      rw [show ω ^ 6 = (ω ^ 3) ^ 2 by ring, hω3]; norm_num
    fin_cases j <;> · rw [Fin.prod_univ_two]; dsimp; rw [hinv2, hinv1]; linear_combination hω6
  edge_angle := fun j ↦ by
    set ω : ℂ := Complex.exp ((Real.pi / 3 : ℝ) * Complex.I)
    obtain ⟨_, _, hinv2, hinv1⟩ := regularShapeParam_sq_sub_add_one
    have harg_ω : Complex.arg ω = Real.pi / 3 := by
      dsimp [ω]; rw [Complex.arg_exp_mul_I]
      exact (toIocMod_eq_self Real.two_pi_pos).mpr
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    fin_cases j <;> · rw [Fin.sum_univ_two]; dsimp; rw [hinv2, hinv1, harg_ω]; ring

/-- Algebraic simplification of the two figure-eight edge products in the Neumann–Zagier
parametrization of `figureEightGluing`. -/
theorem figureEight_edge_products_eq {z w : ℂ} (hz0 : z ≠ 0) (hw0 : w ≠ 0)
    (h1z : 1 - z ≠ 0) (h1w : 1 - w ≠ 0) :
    z ^ 2 * (1 - z⁻¹) * (w ^ 2 * (1 - w⁻¹)) = z * (1 - z) * w * (1 - w) ∧
      (1 - z⁻¹) * ((1 - z)⁻¹) ^ 2 * ((1 - w⁻¹) * ((1 - w)⁻¹) ^ 2) =
        (z * (1 - z) * w * (1 - w))⁻¹ := by
  refine ⟨by field_simp [hz0, hw0]; ring, ?_⟩
  field_simp [hz0, hw0, h1z, h1w]; ring

/-- Meridian ($w(1 - z) = 1$) and longitude ($z^2(1 - z)^2 = 1$) completeness equations in the
matching Neumann–Zagier parametrization of `figureEightGluing`, verified at
$z = w = e^{i\pi/3}$. -/
theorem figureEightGluing_completeness :
    let z := figureEightGluing.z 0
    let w := figureEightGluing.z 1
    w * (1 - z) = 1 ∧ z ^ 2 * (1 - z) ^ 2 = 1 := by
  obtain ⟨_, hmul, _, _⟩ := regularShapeParam_sq_sub_add_one
  refine ⟨hmul, ?_⟩
  change (Complex.exp ((Real.pi / 3 : ℝ) * Complex.I)) ^ 2 *
      (1 - Complex.exp ((Real.pi / 3 : ℝ) * Complex.I)) ^ 2 = 1
  rw [show (Complex.exp ((Real.pi / 3 : ℝ) * Complex.I)) ^ 2 *
      (1 - Complex.exp ((Real.pi / 3 : ℝ) * Complex.I)) ^ 2 =
    (Complex.exp ((Real.pi / 3 : ℝ) * Complex.I) *
      (1 - Complex.exp ((Real.pi / 3 : ℝ) * Complex.I))) ^ 2 by ring, hmul]; norm_num

/-- Exact hyperbolic volume of the figure-eight knot complement:
$\mathrm{Vol}(S^3 \setminus 4_1) = 2 v_3 = 6\Lambda(\pi/3) = 4\Lambda(\pi/6)$. -/
theorem gluingVolume_figureEight :
    gluingVolume figureEightGluing = 2 * regularIdealTetrahedronVolume ∧
      gluingVolume figureEightGluing = 6 * lobachevskyMilnorVolume (Real.pi / 3) ∧
      gluingVolume figureEightGluing = 4 * lobachevskyMilnorVolume (Real.pi / 6) := by
  have hvol : gluingVolume figureEightGluing = 2 * regularIdealTetrahedronVolume := by
    rw [gluingVolume_def, Fin.sum_univ_two]
    dsimp [figureEightGluing]
    rw [blochWigner_exp_pi_div_three_mul_I_eq_regular]; ring
  exact ⟨hvol, by rw [hvol, regularIdealTetrahedronVolume_eq_three_mul]; ring,
    by rw [hvol, regularIdealTetrahedronVolume_eq_two_mul]; ring⟩

/-- Uniqueness of the complete positively oriented hyperbolic structure on the figure-eight knot
complement in the Neumann–Zagier parametrization of `figureEightGluing`: any $z, w \in \mathbb{C}$
with $\mathrm{Im}\, z > 0$, $\mathrm{Im}\, w > 0$ satisfying Edge 0
($z^2 (1 - z^{-1}) w^2 (1 - w^{-1}) = z (1 - z) w (1 - w) = 1$) and meridian completeness
($w (1 - z) = 1$) must equal $z = w = e^{i\pi/3}$. -/
theorem figureEightGluing_unique {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im)
    (hedge0 : z ^ 2 * (1 - z⁻¹) * (w ^ 2 * (1 - w⁻¹)) = 1)
    (hmerid : w * (1 - z) = 1) :
    z = Complex.exp ((Real.pi / 3 : ℝ) * Complex.I) ∧
      w = Complex.exp ((Real.pi / 3 : ℝ) * Complex.I) := by
  have hz_ne : z ≠ 0 := fun h0 ↦ by simp [h0] at hz
  have hw_ne : w ≠ 0 := fun h0 ↦ by simp [h0] at hw
  have h1z_ne : 1 - z ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hmerid; exact zero_ne_one hmerid
  have h1w_ne : 1 - w ≠ 0 := fun h0 ↦ by
    have : (1 - w).im = 0 := by rw [h0]; simp
    simp only [Complex.sub_im, Complex.one_im] at this; linarith
  have hedge : z * (1 - z) * w * (1 - w) = 1 := by
    rw [← (figureEight_edge_products_eq hz_ne hw_ne h1z_ne h1w_ne).1]; exact hedge0
  have hdual : z * (1 - w) = 1 := by
    calc z * (1 - w) = z * (1 - w) * (w * (1 - z)) := by rw [hmerid, mul_one]
      _ = z * (1 - z) * w * (1 - w) := by ring
      _ = 1 := hedge
  have hzw_eq : w = z := by linear_combination hmerid - hdual
  have hquad : z ^ 2 - z + 1 = 0 := by rw [hzw_eq] at hmerid; linear_combination -hmerid
  set s : ℂ := ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I
  have hfactor : (z - (1 / 2 : ℂ) - s) * (z - (1 / 2 : ℂ) + s) = 0 := by
    have hs2 : s ^ 2 = -(3 / 4 : ℂ) := by
      dsimp [s]; rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow,
        show (Real.sqrt 3 / 2) ^ 2 = (3 / 4 : ℝ) by
          rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num]
      push_cast; ring
    linear_combination hquad - hs2
  have hz_eq : z = (1 / 2 : ℂ) + s := by
    rcases mul_eq_zero.mp hfactor with h1 | h2
    · linear_combination h1
    · exfalso
      have hneg : z = (1 / 2 : ℂ) - s := by linear_combination h2
      have him_neg : z.im = -(Real.sqrt 3 / 2) := by rw [hneg]; dsimp [s]; simp
      linarith [show 0 < Real.sqrt 3 / 2 by positivity]
  obtain ⟨hre, him⟩ := exp_pi_div_three_mul_I_re_im
  have hz_exp : z = Complex.exp ((Real.pi / 3 : ℝ) * Complex.I) := by
    rw [hz_eq]; apply Complex.ext <;> [ (rw [hre]; simp [s]) ; (rw [him]; simp [s]) ]
  exact ⟨hz_exp, hzw_eq.trans hz_exp⟩

/-! ## Section 5: Agol–Lackenby Combinatorial Octahedral Upper Volume Bound -/

/-- Agol–Lackenby combinatorial octahedral decomposition with parameter $t \ge 2$, decomposing
into at most $t - 1$ ideal octahedron angle assignments. -/
structure TwistOctahedralDecomposition where
  /-- Twist-number parameter $t \ge 2$. -/
  twistNumber : ℕ
  /-- Non-degeneracy lower bound $2 \le t$. -/
  two_le_twistNumber : 2 ≤ twistNumber
  /-- Constituent ideal hyperbolic octahedra in the combinatorial decomposition. -/
  octahedra : List IdealOctahedronAngles
  /-- Agol–Lackenby count bound: at most $t - 1$ ideal octahedra. -/
  length_le : octahedra.length ≤ twistNumber - 1

/-- Total hyperbolic volume of a combinatorial octahedral decomposition. -/
noncomputable def decompositionVolume (D : TwistOctahedralDecomposition) : ℝ :=
  (D.octahedra.map octahedronVolume).sum

/-- Definitional formula for `decompositionVolume`. -/
theorem decompositionVolume_def (D : TwistOctahedralDecomposition) :
    decompositionVolume D = (D.octahedra.map octahedronVolume).sum := by
  rfl

/-- Nonnegativity of the volume of any combinatorial octahedral decomposition. -/
theorem decompositionVolume_nonneg (D : TwistOctahedralDecomposition) :
    0 ≤ decompositionVolume D := by
  rw [decompositionVolume_def]
  refine List.sum_nonneg fun x hx ↦ ?_
  rcases List.mem_map.mp hx with ⟨O, _, rfl⟩
  exact (octahedronVolume_pos O).le

private theorem list_sum_map_le_const {α : Type*} (L : List α) (f : α → ℝ) (c : ℝ)
    (hf : ∀ x ∈ L, f x ≤ c) : (L.map f).sum ≤ (L.length : ℝ) * c := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith [hf a (List.mem_cons_self ..), ih fun x hx ↦ hf x (List.mem_cons_of_mem a hx)]

/-- Agol–Lackenby combinatorial octahedral upper volume bound: for any octahedral decomposition
with parameter $t(D) \ge 2$, its hyperbolic volume is bounded above by $v_8 (t(D) - 1)$. -/
theorem lacknerTwistNumber_upperVolumeBound (D : TwistOctahedralDecomposition) :
    decompositionVolume D ≤ regularIdealOctahedronVolume * ((D.twistNumber : ℝ) - 1) := by
  rw [decompositionVolume_def]
  have hsum : (D.octahedra.map octahedronVolume).sum ≤
      (D.octahedra.length : ℝ) * regularIdealOctahedronVolume :=
    list_sum_map_le_const D.octahedra octahedronVolume regularIdealOctahedronVolume
      fun O _ ↦ (octahedronVolume_le_regular O).1
  have hlen : (D.octahedra.length : ℝ) ≤ (D.twistNumber : ℝ) - 1 := by
    have hnat : D.octahedra.length + 1 ≤ D.twistNumber := by
      have h1 := D.length_le; have h2 := D.two_le_twistNumber; omega
    linarith [show (D.octahedra.length : ℝ) + 1 ≤ (D.twistNumber : ℝ) by exact_mod_cast hnat]
  calc (D.octahedra.map octahedronVolume).sum
      ≤ (D.octahedra.length : ℝ) * regularIdealOctahedronVolume := hsum
    _ ≤ ((D.twistNumber : ℝ) - 1) * regularIdealOctahedronVolume :=
        mul_le_mul_of_nonneg_right hlen regularIdealOctahedronVolume_pos.le
    _ = regularIdealOctahedronVolume * ((D.twistNumber : ℝ) - 1) := mul_comm _ _

private theorem list_sum_map_eq_const_iff {α : Type*} (L : List α) (f : α → ℝ) (c : ℝ)
    (hf : ∀ x ∈ L, f x ≤ c) :
    (L.map f).sum = (L.length : ℝ) * c ↔ ∀ x ∈ L, f x = c := by
  induction L with
  | nil => simp
  | cons a t ih =>
    have ha : f a ≤ c := hf a (List.mem_cons_self ..)
    have ht : ∀ x ∈ t, f x ≤ c := fun x hx ↦ hf x (List.mem_cons_of_mem a hx)
    have hsum_t : (t.map f).sum ≤ (t.length : ℝ) * c := list_sum_map_le_const t f c ht
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
      List.mem_cons, forall_eq_or_imp]
    constructor
    · intro heq
      have hfa : f a = c := by linarith
      have hts : (t.map f).sum = (t.length : ℝ) * c := by linarith
      exact ⟨hfa, (ih ht).mp hts⟩
    · rintro ⟨hfa, hft⟩
      rw [hfa, (ih ht).mpr hft]
      ring

/-- Equality characterization for the Agol–Lackenby octahedral upper volume bound:
`decompositionVolume D = v_8 (t(D) - 1)` if and only if `D` consists of exactly `t(D) - 1`
ideal octahedra and every constituent ideal octahedron is regular
(`∀ k : Fin 4, O.θ k = π/2 ∧ O.α k = π/4 ∧ O.β k = π/4`). -/
theorem lacknerTwistNumber_upperVolumeBound_eq_iff (D : TwistOctahedralDecomposition) :
    decompositionVolume D = regularIdealOctahedronVolume * ((D.twistNumber : ℝ) - 1) ↔
      D.octahedra.length = D.twistNumber - 1 ∧
        ∀ O ∈ D.octahedra, ∀ k : Fin 4,
          O.θ k = Real.pi / 2 ∧ O.α k = Real.pi / 4 ∧ O.β k = Real.pi / 4 := by
  have hle_each : ∀ O ∈ D.octahedra, octahedronVolume O ≤ regularIdealOctahedronVolume :=
    fun O _ ↦ (octahedronVolume_le_regular O).1
  have hsum : (D.octahedra.map octahedronVolume).sum ≤
      (D.octahedra.length : ℝ) * regularIdealOctahedronVolume :=
    list_sum_map_le_const D.octahedra octahedronVolume regularIdealOctahedronVolume hle_each
  have hlen : (D.octahedra.length : ℝ) ≤ (D.twistNumber : ℝ) - 1 := by
    have hnat : D.octahedra.length + 1 ≤ D.twistNumber := by
      have h1 := D.length_le; have h2 := D.two_le_twistNumber; omega
    linarith [show (D.octahedra.length : ℝ) + 1 ≤ (D.twistNumber : ℝ) by exact_mod_cast hnat]
  have hmul : (D.octahedra.length : ℝ) * regularIdealOctahedronVolume ≤
      regularIdealOctahedronVolume * ((D.twistNumber : ℝ) - 1) := by
    rw [mul_comm regularIdealOctahedronVolume]
    exact mul_le_mul_of_nonneg_right hlen regularIdealOctahedronVolume_pos.le
  rw [decompositionVolume_def]
  constructor
  · intro heq
    have hsum_eq : (D.octahedra.map octahedronVolume).sum =
        (D.octahedra.length : ℝ) * regularIdealOctahedronVolume := by linarith
    have hmul_eq : (D.octahedra.length : ℝ) * regularIdealOctahedronVolume =
        ((D.twistNumber : ℝ) - 1) * regularIdealOctahedronVolume := by linarith
    have hlen_real : (D.octahedra.length : ℝ) = (D.twistNumber : ℝ) - 1 :=
      mul_right_cancel₀ regularIdealOctahedronVolume_pos.ne' hmul_eq
    have hlen_nat : D.octahedra.length = D.twistNumber - 1 := by
      have hcast : ((D.octahedra.length : ℕ) : ℝ) = ((D.twistNumber - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by have := D.two_le_twistNumber; omega), Nat.cast_one]
        exact hlen_real
      exact Nat.cast_injective hcast
    have hall : ∀ O ∈ D.octahedra, octahedronVolume O = regularIdealOctahedronVolume :=
      (list_sum_map_eq_const_iff D.octahedra octahedronVolume regularIdealOctahedronVolume
        hle_each).mp hsum_eq
    exact ⟨hlen_nat, fun O hO ↦ (octahedronVolume_le_regular O).2.mp (hall O hO)⟩
  · rintro ⟨hlen_nat, hall⟩
    have hsum_eq : (D.octahedra.map octahedronVolume).sum =
        (D.octahedra.length : ℝ) * regularIdealOctahedronVolume :=
      (list_sum_map_eq_const_iff D.octahedra octahedronVolume regularIdealOctahedronVolume
        hle_each).mpr fun O hO ↦ (octahedronVolume_le_regular O).2.mpr (hall O hO)
    rw [hsum_eq, hlen_nat, Nat.cast_sub (by have := D.two_le_twistNumber; omega), Nat.cast_one,
      mul_comm]

/-- Strict improvement of the octahedral upper bound $v_8 (t(D) - 1)$ over the naive tetrahedral
upper bound $4 v_3 (t(D) - 1)$. -/
theorem lacknerTwistNumber_upperVolumeBound_lt_tetrahedral (D : TwistOctahedralDecomposition) :
    decompositionVolume D < 4 * regularIdealTetrahedronVolume * ((D.twistNumber : ℝ) - 1) := by
  have ht_pos : 0 < (D.twistNumber : ℝ) - 1 := by
    linarith [show (2 : ℝ) ≤ (D.twistNumber : ℝ) by exact_mod_cast D.two_le_twistNumber]
  exact (lacknerTwistNumber_upperVolumeBound D).trans_lt
    (mul_lt_mul_of_pos_right regularIdealOctahedronVolume_lt_four_mul_regularIdealTetrahedronVolume
      ht_pos)

/-- Regular octahedral decomposition witness achieving exact equality $v_8 (t - 1)$ for every
parameter $t \ge 2$. -/
noncomputable def regularTwistDecomposition (t : ℕ) (ht : 2 ≤ t) :
    TwistOctahedralDecomposition where
  twistNumber := t
  two_le_twistNumber := ht
  octahedra := List.replicate (t - 1) regularIdealOctahedronAngles
  length_le := by simp

/-- Sharpness of `lacknerTwistNumber_upperVolumeBound`: `regularTwistDecomposition t ht` attains
exact equality $v_8 (t - 1)$. -/
@[simp] theorem decompositionVolume_regularTwistDecomposition (t : ℕ) (ht : 2 ≤ t) :
    decompositionVolume (regularTwistDecomposition t ht) =
      regularIdealOctahedronVolume * ((t : ℝ) - 1) := by
  rw [decompositionVolume_def]; dsimp [regularTwistDecomposition]
  rw [List.map_replicate, List.sum_replicate, nsmul_eq_mul, octahedronVolume_regular,
    show ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 by rw [Nat.cast_sub (by omega), Nat.cast_one], mul_comm]

/-- A 2-twist-parameter decomposition with one regular ideal octahedron of volume $v_8$. -/
noncomputable def whiteheadTwistDecomposition : TwistOctahedralDecomposition :=
  regularTwistDecomposition 2 (le_refl 2)

/-- Exact volume $v_8$ of `whiteheadTwistDecomposition`. -/
@[simp] theorem decompositionVolume_whiteheadTwistDecomposition :
    decompositionVolume whiteheadTwistDecomposition = regularIdealOctahedronVolume := by
  have h := decompositionVolume_regularTwistDecomposition 2 (le_refl 2)
  dsimp [whiteheadTwistDecomposition]; rw [h]; norm_num

/-- Non-sharpness witness: a 2-twist-parameter decomposition built from one skew ideal octahedron
has volume strictly less than the upper bound $v_8 (2 - 1) = v_8$. -/
noncomputable def skewTwistDecomposition : TwistOctahedralDecomposition where
  twistNumber := 2
  two_le_twistNumber := le_refl 2
  octahedra := [skewIdealOctahedronAngles]
  length_le := by simp

/-- The skew 2-twist-parameter decomposition satisfies strict inequality in
`lacknerTwistNumber_upperVolumeBound`. -/
theorem decompositionVolume_skewTwistDecomposition_lt :
    decompositionVolume skewTwistDecomposition <
      regularIdealOctahedronVolume * ((skewTwistDecomposition.twistNumber : ℝ) - 1) := by
  rw [decompositionVolume_def]; dsimp [skewTwistDecomposition]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  linarith [octahedronVolume_skew_lt_regular]

end PaperLib.KnotTheory.Hyperbolic
