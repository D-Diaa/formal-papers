/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Probability.CDF
public import TauCeti.MeasureTheory.OptimalTransport.CTransform.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Cost.CyclicalMonotonicity
public import TauCeti.MeasureTheory.OptimalTransport.Duality.Certificate
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import PaperLib.MeasureTheory.OptimalTransport.LipschitzDuality
import TauCeti.MeasureTheory.OptimalTransport.CTransform.CyclicalMonotonicity
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.OneDimensional

/-!
# Infimal `c`-Transform Calculus, Kantorovich–Rubinstein Duality, and the 1D Vallender Formula

This module develops a unified, universe-polymorphic interface for the optimal transport
`c`-transform $\varphi^c(y) = \inf_{x} (c(x, y) - \varphi(x))$, `c`-concavity, regularity
inheritance from the ground cost, the exact metric specialization characterizing $1$-Lipschitz
potentials, Kantorovich weak duality, complementary-slackness optimality certificates,
$c$-cyclical monotonicity, Kantorovich–Rubinstein $W_1$ duality, $W_p$ Hölder monotonicity and
$c$-transform duality, and Vallender's one-dimensional $L^1$ cumulative-distribution formula
$W_1(\mu, \nu) = \int_{\mathbb{R}} |F_\mu(t) - F_\nu(t)|\,\mathrm{d}t$. All results are proved
unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.ProbabilityTheory.KantorovichDuality.cTransform`,
  `PaperLib.ProbabilityTheory.KantorovichDuality.cTransformSymm`,
  `PaperLib.ProbabilityTheory.KantorovichDuality.IsCConcave`: curried infimal `c`-transforms and
  `c`-concavity backed by `TauCeti.cTransform`, `TauCeti.cTransformSymm`, and `TauCeti.IsCConcave`.

## Main results

* `PaperLib.ProbabilityTheory.KantorovichDuality.cTransform_triple`,
  `PaperLib.ProbabilityTheory.KantorovichDuality.cTransform_involutive_iff_isCConcave`:
  triple-transform stabilization $\varphi^{ccc} = \varphi^c$ and characterization of `c`-concavity
  via involutivity of the double transform.
* `PaperLib.ProbabilityTheory.KantorovichDuality.upperSemicontinuous_cTransform`,
  `PaperLib.ProbabilityTheory.KantorovichDuality.lipschitzWith_of_coe_eq_cTransform`,
  `PaperLib.ProbabilityTheory.KantorovichDuality.exists_boundedContinuous_lipschitz_of_cConjugate`:
  regularity inheritance of upper semicontinuity and $K$-Lipschitz continuity from the cost $c$.
* `PaperLib.ProbabilityTheory.KantorovichDuality.cTransform_metric_eq_itself_iff_lipschitzOne`,
  `PaperLib.ProbabilityTheory.KantorovichDuality.isCConcave_metric_iff_lipschitzOne`: exact metric
  specialization showing $\varphi^d = -\varphi$ (and $d$-concavity of a real potential) if and only
  if $\varphi$ is $1$-Lipschitz.
* `PaperLib.ProbabilityTheory.KantorovichDuality.kantorovich_weakDuality`,
  `PaperLib.ProbabilityTheory.KantorovichDuality.kantorovich_weakDuality_toReal`,
  `PaperLib.ProbabilityTheory.KantorovichDuality.kantorovich_complementarySlackness_iff`,
  `PaperLib.ProbabilityTheory.KantorovichDuality.isOptimalCoupling_of_ae_cTransform_contact`,
  `PaperLib.ProbabilityTheory.KantorovichDuality.isCyclicallyMonotone_iff_exists_isCConcave`:
  weak duality, $\pi$-a.e. complementary-slackness optimality certificates, and
  Rockafellar–Rüschendorf $c$-cyclical monotonicity.
* `PaperLib.ProbabilityTheory.KantorovichDuality.wasserstein_holder_mono_toReal`,
  `PaperLib.ProbabilityTheory.KantorovichDuality.isLUB_kantorovichRubinstein_w1`,
  `PaperLib.ProbabilityTheory.KantorovichDuality.kantorovichRubinstein_w1_eq_sup_lipschitz`,
  `PaperLib.ProbabilityTheory.KantorovichDuality.kantorovichRubinstein_w1_eq_sup_abs_lipschitz`,
  `PaperLib.ProbabilityTheory.KantorovichDuality.wasserstein_rpow_eq_sSup_cTransform_lipschitz`:
  Kantorovich–Rubinstein $W_1$ duality, real $W_p \le W_q$ Hölder monotonicity, and Polish $W_p^p$
  Lipschitz $c$-transform duality.
* `PaperLib.ProbabilityTheory.KantorovichDuality.w1_oneDim_edist_eq_lintegral_abs_cdf`,
  `PaperLib.ProbabilityTheory.KantorovichDuality.integrable_abs_cdf_sub_of_hasFiniteMoment`,
  `PaperLib.ProbabilityTheory.KantorovichDuality.w1_oneDim_eq_l1_cdf`:
  Vallender's exact one-dimensional formula $W_1(\mu, \nu) = \int_{\mathbb{R}} |F_\mu - F_\nu|$.
* `PaperLib.ProbabilityTheory.KantorovichDuality.cTransform_metric_id_eq_neg`,
  `PaperLib.ProbabilityTheory.KantorovichDuality.cTransform_metric_two_mul_eq_bot`,
  `PaperLib.ProbabilityTheory.KantorovichDuality.w1_dirac_eq_abs_sub`:
  attainment, sharpness, and Dirac Wasserstein distance theorems.

## References

* C. Villani, *Topics in Optimal Transportation*, GSM 58, AMS, 2003, §§1.1, 2.2, 2.4.
* C. Villani, *Optimal Transport: Old and New*, Grundlehren 338, Springer, 2009, Ch. 5.
* F. Santambrogio, *Optimal Transport for Applied Mathematicians*, Birkhäuser, 2015,
  §§1.6, 2.2, 3.1.
* S. S. Vallender, *Calculation of the Wasserstein distance between probability distributions on
  the line*, Theory Probab. Appl. 18 (1974), 784–786.

## Tags

optimal transport, c-transform, c-concavity, Kantorovich duality, Kantorovich-Rubinstein,
Wasserstein distance, Vallender formula
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal

namespace PaperLib.ProbabilityTheory.KantorovichDuality

/-! ### 1. General `c`-Transform Calculus and `c`-Concavity -/

section CTransformCalculus

universe u v

variable {X : Type u} {Y : Type v}

/-- The infimal `c`-transform of an extended-real potential `φ : X → EReal` with respect to a
curried real cost `c : X → Y → ℝ`, defined pointwise by
`cTransform c φ y = ⨅ x, ((c x y : EReal) - φ x)`. -/
def cTransform (c : X → Y → ℝ) (φ : X → EReal) (y : Y) : EReal :=
  TauCeti.cTransform (Function.uncurry c) φ y

/-- The symmetric infimal `c`-transform of an extended-real potential `ψ : Y → EReal` with respect
to a curried real cost `c : X → Y → ℝ`, defined pointwise by
`cTransformSymm c ψ x = ⨅ y, ((c x y : EReal) - ψ y)`. -/
def cTransformSymm (c : X → Y → ℝ) (ψ : Y → EReal) (x : X) : EReal :=
  TauCeti.cTransformSymm (Function.uncurry c) ψ x

/-- A potential `φ : X → EReal` is `c`-concave when it arises as the symmetric `c`-transform of
some potential `ψ : Y → EReal`. -/
def IsCConcave (c : X → Y → ℝ) (φ : X → EReal) : Prop :=
  TauCeti.IsCConcave (Function.uncurry c) φ

theorem cTransform_eq_tauCeti (c : X → Y → ℝ) (φ : X → EReal) :
    cTransform c φ = TauCeti.cTransform (Function.uncurry c) φ :=
  (rfl)

theorem cTransformSymm_eq_tauCeti (c : X → Y → ℝ) (ψ : Y → EReal) :
    cTransformSymm c ψ = TauCeti.cTransformSymm (Function.uncurry c) ψ :=
  (rfl)

@[grind =]
theorem cTransform_apply (c : X → Y → ℝ) (φ : X → EReal) (y : Y) :
    cTransform c φ y = ⨅ x, ((c x y : EReal) - φ x) :=
  TauCeti.cTransform_apply (Function.uncurry c) φ y

theorem cTransform_def (c : X → Y → ℝ) (φ : X → EReal) :
    cTransform c φ = fun y ↦ ⨅ x, ((c x y : EReal) - φ x) :=
  funext fun y ↦ cTransform_apply c φ y

@[grind =]
theorem cTransformSymm_apply (c : X → Y → ℝ) (ψ : Y → EReal) (x : X) :
    cTransformSymm c ψ x = ⨅ y, ((c x y : EReal) - ψ y) :=
  TauCeti.cTransformSymm_apply (Function.uncurry c) ψ x

theorem cTransformSymm_def (c : X → Y → ℝ) (ψ : Y → EReal) :
    cTransformSymm c ψ = fun x ↦ ⨅ y, ((c x y : EReal) - ψ y) :=
  funext fun x ↦ cTransformSymm_apply c ψ x

theorem cTransformSymm_eq_cTransform (c : X → Y → ℝ) (ψ : Y → EReal) :
    cTransformSymm c ψ = cTransform (flip c) ψ :=
  funext fun x ↦ by
    rw [cTransformSymm_apply, cTransform_apply]
    rfl

/-- Pointwise upper bound on the `c`-transform from each source point `x`. -/
theorem cTransform_le (c : X → Y → ℝ) (φ : X → EReal) (x : X) (y : Y) :
    cTransform c φ y ≤ (c x y : EReal) - φ x :=
  TauCeti.cTransform_le (Function.uncurry c) φ x y

/-- Pointwise upper bound on the symmetric `c`-transform from each target point `y`. -/
theorem cTransformSymm_le (c : X → Y → ℝ) (ψ : Y → EReal) (x : X) (y : Y) :
    cTransformSymm c ψ x ≤ (c x y : EReal) - ψ y :=
  TauCeti.cTransformSymm_le (Function.uncurry c) ψ x y

/-- Pointwise dual feasibility of the canonical conjugate pair `(φ, φ^c)`. -/
theorem add_cTransform_le (c : X → Y → ℝ) (φ : X → EReal) (x : X) (y : Y) :
    φ x + cTransform c φ y ≤ (c x y : EReal) :=
  TauCeti.add_cTransform_le (Function.uncurry c) φ x y

/-- Pointwise dual feasibility of the canonical symmetric conjugate pair `(ψ^c, ψ)`. -/
theorem cTransformSymm_add_le (c : X → Y → ℝ) (ψ : Y → EReal) (x : X) (y : Y) :
    cTransformSymm c ψ x + ψ y ≤ (c x y : EReal) :=
  TauCeti.cTransformSymm_add_le (Function.uncurry c) ψ x y

/-- `cTransform c φ` is the largest potential dual-feasible against `φ`. -/
theorem le_cTransform_iff {c : X → Y → ℝ} {φ : X → EReal} {ψ : Y → EReal} :
    ψ ≤ cTransform c φ ↔ ∀ x y, φ x + ψ y ≤ (c x y : EReal) :=
  TauCeti.le_cTransform_iff

/-- `cTransformSymm c ψ` is the largest potential dual-feasible against `ψ`. -/
theorem le_cTransformSymm_iff {c : X → Y → ℝ} {φ : X → EReal} {ψ : Y → EReal} :
    φ ≤ cTransformSymm c ψ ↔ ∀ x y, φ x + ψ y ≤ (c x y : EReal) :=
  TauCeti.le_cTransformSymm_iff

/-- The `c`-transform reverses the pointwise order on potentials. -/
theorem cTransform_antitone (c : X → Y → ℝ) : Antitone (cTransform c) :=
  TauCeti.cTransform_antitone (Function.uncurry c)

/-- The symmetric `c`-transform reverses the pointwise order on potentials. -/
theorem cTransformSymm_antitone (c : X → Y → ℝ) : Antitone (cTransformSymm c) :=
  TauCeti.cTransformSymm_antitone (Function.uncurry c)

/-- Every potential is dominated pointwise by its double `c`-transform. -/
theorem le_cTransformSymm_cTransform (c : X → Y → ℝ) (φ : X → EReal) :
    φ ≤ cTransformSymm c (cTransform c φ) :=
  TauCeti.le_cTransformSymm_cTransform (Function.uncurry c) φ

/-- Triple-transform stabilization: `φ^{ccc} = φ^c`. -/
@[simp]
theorem cTransform_triple (c : X → Y → ℝ) (φ : X → EReal) :
    cTransform c (cTransformSymm c (cTransform c φ)) = cTransform c φ :=
  TauCeti.cTransform_cTransformSymm_cTransform (Function.uncurry c) φ

/-- Triple-transform stabilization on the target factor: `ψ^{ccc} = ψ^c`. -/
@[simp]
theorem cTransformSymm_triple (c : X → Y → ℝ) (ψ : Y → EReal) :
    cTransformSymm c (cTransform c (cTransformSymm c ψ)) = cTransformSymm c ψ :=
  TauCeti.cTransformSymm_cTransform_cTransformSymm (Function.uncurry c) ψ

/-- **Involutivity characterization of `c`-concavity.**
A potential `φ : X → EReal` is fixed by the double `c`-transform if and only if it is
`c`-concave. -/
theorem cTransform_involutive_iff_isCConcave (c : X → Y → ℝ) (φ : X → EReal) :
    cTransformSymm c (cTransform c φ) = φ ↔ IsCConcave c φ :=
  (TauCeti.isCConcave_iff (c := Function.uncurry c) (φ := φ)).symm

/-- Existential characterization of `c`-concavity. -/
theorem isCConcave_def (c : X → Y → ℝ) (φ : X → EReal) :
    IsCConcave c φ ↔ ∃ ψ : Y → EReal, φ = cTransformSymm c ψ := by
  constructor
  · intro h
    exact ⟨cTransform c φ, ((cTransform_involutive_iff_isCConcave c φ).2 h).symm⟩
  · rintro ⟨ψ, rfl⟩
    exact (cTransform_involutive_iff_isCConcave c _).1 (cTransformSymm_triple c ψ)

/-- Every symmetric `c`-transform is `c`-concave. -/
theorem isCConcave_cTransformSymm (c : X → Y → ℝ) (ψ : Y → EReal) :
    IsCConcave c (cTransformSymm c ψ) :=
  (isCConcave_def c _).2 ⟨ψ, rfl⟩

/-- Shifting a potential by a finite real constant shifts its `c`-transform by the opposite
constant. -/
theorem cTransform_add_const (c : X → Y → ℝ) (φ : X → EReal) (a : ℝ) (y : Y) :
    cTransform c (fun x ↦ φ x + (a : EReal)) y = cTransform c φ y - (a : EReal) :=
  TauCeti.cTransform_add_const (Function.uncurry c) φ a y

/-- Monotonicity of the `c`-transform in the cost function. -/
@[gcongr]
theorem cTransform_mono_cost {c c' : X → Y → ℝ} (h : ∀ x y, c x y ≤ c' x y) (φ : X → EReal) :
    cTransform c φ ≤ cTransform c' φ :=
  TauCeti.cTransform_mono_cost (fun z ↦ h z.1 z.2) φ

end CTransformCalculus

/-! ### 2. Regularity Inheritance and Exact Metric Specialization -/

section RegularityAndMetric

/-- If every target section `y ↦ c x y` is upper semicontinuous, then `cTransform c φ` is upper
semicontinuous for every extended-real potential `φ`. -/
theorem upperSemicontinuous_cTransform {X Y : Type*} [TopologicalSpace Y]
    {c : X → Y → ℝ} (hc : ∀ x, UpperSemicontinuous (c x)) (φ : X → EReal) :
    UpperSemicontinuous (cTransform c φ) :=
  TauCeti.upperSemicontinuous_cTransform_of_upperSemicontinuous (c := Function.uncurry c) hc φ

/-- **Lipschitz regularity inheritance from the cost.**
If every section `y ↦ c x y` is `K`-Lipschitz on a pseudometric space `Y` and `ψ : Y → ℝ` is a
finite real realization of `cTransform c φ`, then `ψ` is `K`-Lipschitz. -/
theorem lipschitzWith_of_coe_eq_cTransform {X Y : Type*} [PseudoMetricSpace Y]
    {c : X → Y → ℝ} {K : ℝ≥0} (hc : ∀ x, LipschitzWith K (c x))
    {φ : X → EReal} {ψ : Y → ℝ} (hψ : ∀ y, (ψ y : EReal) = cTransform c φ y) :
    LipschitzWith K ψ := by
  refine LipschitzWith.of_le_add_mul K fun y₁ y₂ ↦ ?_
  have hle : ((ψ y₁ - (K : ℝ) * dist y₁ y₂ : ℝ) : EReal) ≤ (ψ y₂ : EReal) := by
    rw [hψ y₂, cTransform_apply]
    refine le_iInf fun x ↦ ?_
    have hstep : (ψ y₁ : EReal) ≤ (c x y₁ : EReal) - φ x := by
      rw [hψ y₁]
      exact cTransform_le c φ x y₁
    have hcdist : c x y₁ ≤ c x y₂ + (K : ℝ) * dist y₁ y₂ := by
      have hd := (hc x).dist_le_mul y₁ y₂
      rw [Real.dist_eq] at hd
      linarith [(le_abs_self (c x y₁ - c x y₂)).trans hd]
    rcases eq_or_ne (φ x) ⊥ with hbot | hbot
    · simp [hbot]
    rcases eq_or_ne (φ x) ⊤ with htop | htop
    · simp [htop] at hstep
    · have hφx : ((φ x).toReal : EReal) = φ x := EReal.coe_toReal htop hbot
      have hreal : ψ y₁ ≤ c x y₁ - (φ x).toReal := by
        rw [← EReal.coe_le_coe_iff, EReal.coe_sub, hφx]
        exact hstep
      rw [← hφx, ← EReal.coe_sub]
      exact EReal.coe_le_coe_iff.2 (by linarith)
  have hreal : ψ y₁ - (K : ℝ) * dist y₁ y₂ ≤ ψ y₂ := EReal.coe_le_coe_iff.1 hle
  linarith

/-- Bounded nonnegative `K`-Lipschitz costs produce bounded continuous `K`-Lipschitz conjugate
potentials. -/
theorem exists_boundedContinuous_lipschitz_of_cConjugate {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] [Nonempty X] [Nonempty Y]
    {c : X → Y → ℝ} {K : ℝ≥0} {M : ℝ}
    (hc : LipschitzWith K (Function.uncurry c)) (hc0 : ∀ x y, 0 ≤ c x y)
    (hcM : ∀ x y, c x y ≤ M) {φ : X → ℝ} {ψ : Y → ℝ}
    (hφ : ∀ x, φ x = ⨅ y, (c x y - ψ y)) (hψ : ∀ y, ψ y = ⨅ x, (c x y - φ x)) :
    ∃ (φ' : X →ᵇ ℝ) (ψ' : Y →ᵇ ℝ),
      ⇑φ' = φ ∧ ⇑ψ' = ψ ∧ LipschitzWith K φ' ∧ LipschitzWith K ψ' :=
  MeasureTheory.exists_boundedContinuousFunction_lipschitzWith_of_eq_iInf_sub
    hc (fun z ↦ hc0 z.1 z.2) (fun z ↦ hcM z.1 z.2) hφ hψ

/-- **Exact metric specialization of the `c`-transform.**
For the ground metric cost `c(x, y) = dist x y` on a pseudometric space `X`, a real potential
`φ : X → ℝ` satisfies `φ^d = -φ` if and only if `φ` is `1`-Lipschitz. -/
theorem cTransform_metric_eq_itself_iff_lipschitzOne {X : Type*} [PseudoMetricSpace X]
    (φ : X → ℝ) :
    cTransform (fun x y : X ↦ dist x y) (fun x ↦ (φ x : EReal)) = (fun y ↦ -(φ y : EReal)) ↔
      LipschitzWith 1 φ := by
  constructor
  · intro h
    refine LipschitzWith.of_le_add fun x y ↦ ?_
    have hxy := add_cTransform_le (fun a b : X ↦ dist a b) (fun a ↦ (φ a : EReal)) x y
    rw [h] at hxy
    have hsub : ((φ x - φ y : ℝ) : EReal) ≤ (dist x y : EReal) := by
      simpa [sub_eq_add_neg, EReal.coe_add, EReal.coe_neg] using hxy
    have hreal : φ x - φ y ≤ dist x y := EReal.coe_le_coe_iff.1 hsub
    linarith
  · intro hLip
    funext y
    refine le_antisymm ?_ ?_
    · have hy := cTransform_le (fun a b : X ↦ dist a b) (fun a ↦ (φ a : EReal)) y y
      simpa [dist_self] using hy
    · rw [cTransform_apply]
      refine le_iInf fun x ↦ ?_
      have hd : φ x - φ y ≤ dist x y := by
        have h := hLip.dist_le_mul x y
        rw [Real.dist_eq, NNReal.coe_one, one_mul] at h
        exact (le_abs_self _).trans h
      have hsub : ((-φ y : ℝ) : EReal) ≤ ((dist x y - φ x : ℝ) : EReal) :=
        EReal.coe_le_coe_iff.2 (by linarith)
      simpa [EReal.coe_neg, EReal.coe_sub] using hsub

/-- **Metric `d`-concavity characterizes `1`-Lipschitz potentials.**
On a pseudometric space `X`, a real potential `φ : X → ℝ` is `dist`-concave if and only if it is
`1`-Lipschitz. -/
theorem isCConcave_metric_iff_lipschitzOne {X : Type*} [PseudoMetricSpace X] (φ : X → ℝ) :
    IsCConcave (fun x y : X ↦ dist x y) (fun x ↦ (φ x : EReal)) ↔ LipschitzWith 1 φ := by
  constructor
  · intro hconc
    obtain ⟨ψ, hψ⟩ := (isCConcave_def _ _).1 hconc
    have hψ_sym : ∀ x, (φ x : EReal) = cTransform (fun y x : X ↦ dist y x) ψ x := fun x ↦ by
      have hx := congrFun hψ x
      simpa [cTransformSymm_apply, cTransform_apply, dist_comm] using hx
    refine lipschitzWith_of_coe_eq_cTransform (c := fun y x : X ↦ dist y x) (K := 1) ?_ hψ_sym
    intro y
    refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_comm y x₁, dist_comm y x₂]
    exact abs_dist_sub_le x₁ x₂ y
  · intro hLip
    rw [← cTransform_involutive_iff_isCConcave]
    have h1 : cTransform (fun x y : X ↦ dist x y) (fun x ↦ (φ x : EReal)) =
        fun y ↦ ((-φ y : ℝ) : EReal) := by
      simpa [EReal.coe_neg] using (cTransform_metric_eq_itself_iff_lipschitzOne φ).2 hLip
    have hnegLip : LipschitzWith 1 (fun y : X ↦ -φ y) :=
      LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
        simpa [Real.dist_eq, neg_sub_neg, abs_sub_comm] using hLip.dist_le_mul y₁ y₂
    have h2 := (cTransform_metric_eq_itself_iff_lipschitzOne (fun y : X ↦ -φ y)).2 hnegLip
    have hsym : cTransformSymm (fun x y : X ↦ dist x y) (fun y ↦ ((-φ y : ℝ) : EReal)) =
        cTransform (fun x y : X ↦ dist x y) (fun y ↦ ((-φ y : ℝ) : EReal)) := by
      funext x
      simp [cTransformSymm_apply, cTransform_apply, dist_comm]
    rw [h1, hsym, h2]
    funext x
    simp [EReal.coe_neg]

end RegularityAndMetric

/-! ### 3. Kantorovich Weak Duality, Complementary Slackness, and `c`-Cyclical Monotonicity -/

section WeakDualityAndSlackness

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- **Kantorovich weak duality (extended-nonnegative form).**
For any nonnegative real cost `c : X → Y → ℝ` and integrable real potentials `φ, ψ` satisfying
`φ x + ψ y ≤ c x y`, the positive part of the dual value `∫ φ dμ + ∫ ψ dν` is bounded above by
the primal transport cost. -/
theorem kantorovich_weakDuality {c : X → Y → ℝ} {μ : Measure X} {ν : Measure Y}
    {φ : X → ℝ} {ψ : Y → ℝ} (hc : ∀ x y, 0 ≤ c x y) (hfeas : ∀ x y, φ x + ψ y ≤ c x y)
    (hφ : Integrable φ μ) (hψ : Integrable ψ ν) :
    ENNReal.ofReal (TauCeti.kantorovichDualValue μ ν φ ψ) ≤
      TauCeti.transportCost (fun z : X × Y ↦ ENNReal.ofReal (c z.1 z.2)) μ ν := by
  have hdf : TauCeti.DualFeasible (fun z : X × Y ↦ (ENNReal.ofReal (c z.1 z.2) : EReal)) φ ψ :=
    (TauCeti.dualFeasible_ofReal_iff (c := Function.uncurry c) (fun z ↦ hc z.1 z.2) φ ψ).2 hfeas
  exact hdf.ofReal_kantorovichDualValue_le_transportCost hφ hψ

/-- **Kantorovich weak duality (finite real form).** -/
theorem kantorovich_weakDuality_toReal {c : X → Y → ℝ} {μ : Measure X} {ν : Measure Y}
    {φ : X → ℝ} {ψ : Y → ℝ} (hc : ∀ x y, 0 ≤ c x y) (hfeas : ∀ x y, φ x + ψ y ≤ c x y)
    (hfin : TauCeti.transportCost (fun z : X × Y ↦ ENNReal.ofReal (c z.1 z.2)) μ ν ≠ ⊤)
    (hφ : Integrable φ μ) (hψ : Integrable ψ ν) :
    TauCeti.kantorovichDualValue μ ν φ ψ ≤
      (TauCeti.transportCost (fun z : X × Y ↦ ENNReal.ofReal (c z.1 z.2)) μ ν).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal hfin).1 (kantorovich_weakDuality hc hfeas hφ hψ)

/-- Weak duality specialized to a real realization `ψ` dominated by the `c`-transform `φ^c`. -/
theorem kantorovich_weakDuality_cTransform {c : X → Y → ℝ} {μ : Measure X} {ν : Measure Y}
    {φ : X → ℝ} {ψ : Y → ℝ} (hc : ∀ x y, 0 ≤ c x y)
    (hψle : ∀ y, (ψ y : EReal) ≤ cTransform c (fun x ↦ (φ x : EReal)) y)
    (hφ : Integrable φ μ) (hψ : Integrable ψ ν) :
    ENNReal.ofReal (TauCeti.kantorovichDualValue μ ν φ ψ) ≤
      TauCeti.transportCost (fun z : X × Y ↦ ENNReal.ofReal (c z.1 z.2)) μ ν := by
  refine kantorovich_weakDuality hc (fun x y ↦ ?_) hφ hψ
  have h1 : (φ x : EReal) + (ψ y : EReal) ≤ (c x y : EReal) :=
    (le_cTransform_iff (c := c) (φ := fun x ↦ (φ x : EReal)) (ψ := fun y ↦ (ψ y : EReal))).1
      hψle x y
  exact EReal.coe_le_coe_iff.1 (by simpa only [EReal.coe_add] using h1)

/-- **Kantorovich complementary slackness characterization.**
For a nonnegative real cost `c`, a coupling `π` of `μ` and `ν`, and integrable feasible potentials
`φ, ψ` (`φ x + ψ y ≤ c x y`), the `π`-a.e. contact identity `φ(x) + ψ(y) = c(x, y)` holds if and
only if the coupling has finite cost equal to the dual value `∫ φ dμ + ∫ ψ dν`. -/
theorem kantorovich_complementarySlackness_iff {c : X → Y → ℝ} {μ : Measure X} {ν : Measure Y}
    {π : Measure (X × Y)} {φ : X → ℝ} {ψ : Y → ℝ} (hc0 : ∀ x y, 0 ≤ c x y)
    (hc : AEMeasurable (fun z : X × Y ↦ ENNReal.ofReal (c z.1 z.2)) π)
    (hπ : TauCeti.IsCoupling π μ ν) (hfeas : ∀ x y, φ x + ψ y ≤ c x y)
    (hφ : Integrable φ μ) (hψ : Integrable ψ ν) :
    (∀ᵐ z ∂π, φ z.1 + ψ z.2 = c z.1 z.2) ↔
      (∫⁻ z, ENNReal.ofReal (c z.1 z.2) ∂π ≠ ⊤ ∧
        (∫⁻ z, ENNReal.ofReal (c z.1 z.2) ∂π).toReal = TauCeti.kantorovichDualValue μ ν φ ψ) := by
  have hdf : TauCeti.DualFeasible (fun z : X × Y ↦ (ENNReal.ofReal (c z.1 z.2) : EReal)) φ ψ :=
    (TauCeti.dualFeasible_ofReal_iff (c := Function.uncurry c) (fun z ↦ hc0 z.1 z.2) φ ψ).2 hfeas
  have hcert := TauCeti.isDualCertificate_iff hc hπ hdf hφ hψ
  have hmem : ∀ z : X × Y,
      z ∈ TauCeti.dualContactSet (fun w : X × Y ↦ ENNReal.ofReal (c w.1 w.2)) φ ψ ↔
        φ z.1 + ψ z.2 = c z.1 z.2 := by
    intro z
    rw [TauCeti.mem_dualContactSet_iff_ofReal_eq]
    constructor
    · rintro ⟨hnn, heq⟩
      exact (ENNReal.ofReal_eq_ofReal_iff hnn (hc0 z.1 z.2)).1 heq
    · intro heq
      exact ⟨heq ▸ hc0 z.1 z.2, congrArg ENNReal.ofReal heq⟩
  constructor
  · intro hae
    have hcert' : TauCeti.IsDualCertificate (fun z : X × Y ↦ ENNReal.ofReal (c z.1 z.2))
        π μ ν φ ψ :=
      { toIsCoupling := hπ
        dualFeasible := hdf
        integrable_left := hφ
        integrable_right := hψ
        ae_mem_dualContactSet := hae.mono fun z hz ↦ (hmem z).2 hz }
    obtain ⟨hfin, hle⟩ := hcert.1 hcert'
    have hge : TauCeti.kantorovichDualValue μ ν φ ψ ≤
        (∫⁻ z, ENNReal.ofReal (c z.1 z.2) ∂π).toReal :=
      (ENNReal.ofReal_le_iff_le_toReal hfin).1
        (hdf.ofReal_kantorovichDualValue_le_lintegral hφ hψ hπ)
    exact ⟨hfin, le_antisymm hle hge⟩
  · rintro ⟨hfin, heq⟩
    exact (hcert.2 ⟨hfin, heq.le⟩).ae_mem_dualContactSet.mono fun z hz ↦ (hmem z).1 hz

/-- **Complementary slackness optimality certificate with `c`-transform partner.**
If `ψ` is a real realization of `φ^c = cTransform c φ` and `φ(x) + ψ(y) = c(x, y)` holds `π`-a.e.
for a coupling `π` of `μ` and `ν`, then `π` is an optimal coupling, `(π, φ, ψ)` is a dual
certificate, and the primal transport cost equals the dual value `∫ φ dμ + ∫ ψ dν`. -/
theorem isOptimalCoupling_of_ae_cTransform_contact {c : X → Y → ℝ} {μ : Measure X} {ν : Measure Y}
    {π : Measure (X × Y)} {φ : X → ℝ} {ψ : Y → ℝ} (hc0 : ∀ x y, 0 ≤ c x y)
    (hπ : TauCeti.IsCoupling π μ ν)
    (hψeq : ∀ y, (ψ y : EReal) = cTransform c (fun x ↦ (φ x : EReal)) y)
    (hφ : Integrable φ μ) (hψ : Integrable ψ ν)
    (hae : ∀ᵐ z ∂π, φ z.1 + ψ z.2 = c z.1 z.2) :
    TauCeti.IsOptimalCoupling (fun z : X × Y ↦ ENNReal.ofReal (c z.1 z.2)) π μ ν ∧
      (TauCeti.transportCost (fun z : X × Y ↦ ENNReal.ofReal (c z.1 z.2)) μ ν).toReal =
        TauCeti.kantorovichDualValue μ ν φ ψ := by
  have hfeas : ∀ x y, φ x + ψ y ≤ c x y := fun x y ↦ by
    have h1 := add_cTransform_le c (fun a ↦ (φ a : EReal)) x y
    rw [← hψeq y, ← EReal.coe_add] at h1
    exact EReal.coe_le_coe_iff.1 h1
  have hdf : TauCeti.DualFeasible (fun z : X × Y ↦ (ENNReal.ofReal (c z.1 z.2) : EReal)) φ ψ :=
    (TauCeti.dualFeasible_ofReal_iff (c := Function.uncurry c) (fun z ↦ hc0 z.1 z.2) φ ψ).2 hfeas
  have hcert : TauCeti.IsDualCertificate (fun z : X × Y ↦ ENNReal.ofReal (c z.1 z.2))
      π μ ν φ ψ :=
    { toIsCoupling := hπ
      dualFeasible := hdf
      integrable_left := hφ
      integrable_right := hψ
      ae_mem_dualContactSet := hae.mono fun z hz ↦ by
        rw [TauCeti.mem_dualContactSet_iff_ofReal_eq]
        exact ⟨hz ▸ hc0 z.1 z.2, congrArg ENNReal.ofReal hz⟩ }
  exact ⟨hcert.isOptimalCoupling, hcert.toReal_transportCost_eq⟩

/-- **Rockafellar–Rüschendorf characterization of `c`-cyclical monotonicity.**
A set `S ⊆ X × Y` is `c`-cyclically monotone if and only if it is contained in the
`c`-superdifferential of a `c`-concave potential `φ`. -/
theorem isCyclicallyMonotone_iff_exists_isCConcave {X' Y' : Type*} (c : X' → Y' → ℝ)
    (S : Set (X' × Y')) :
    TauCeti.IsCyclicallyMonotone (Function.uncurry c) S ↔
      ∃ φ : X' → EReal, IsCConcave c φ ∧ S ⊆ TauCeti.cSuperdifferential (Function.uncurry c) φ :=
  TauCeti.isCyclicallyMonotone_iff_exists_isCConcave (Function.uncurry c) S

/-- The contact set `{z | φ z.1 + ψ z.2 = c z.1 z.2}` of any dual-feasible pair is `c`-cyclically
monotone. -/
theorem isCyclicallyMonotone_contactSet_of_le {X' Y' : Type*} {c : X' → Y' → ℝ}
    {φ : X' → ℝ} {ψ : Y' → ℝ} (hfeas : ∀ x y, φ x + ψ y ≤ c x y) :
    TauCeti.IsCyclicallyMonotone (Function.uncurry c)
      {z : X' × Y' | φ z.1 + ψ z.2 = c z.1 z.2} := by
  have hsub : {z : X' × Y' | φ z.1 + ψ z.2 = c z.1 z.2} =
      TauCeti.contactSet (Function.uncurry c) (fun x ↦ (φ x : EReal)) (fun y ↦ (ψ y : EReal)) := by
    ext ⟨x, y⟩
    simp [TauCeti.mem_contactSet_iff, ← EReal.coe_add, EReal.coe_eq_coe_iff]
  rw [hsub]
  exact TauCeti.isCyclicallyMonotone_contactSet fun x y ↦ by
    simpa only [← EReal.coe_add, Function.uncurry_apply_pair] using
      EReal.coe_le_coe_iff.2 (hfeas x y)

end WeakDualityAndSlackness

/-! ### 4. Kantorovich–Rubinstein `W_1` Duality, `W_p` Monotonicity, and `c`-Transform `W_p` -/

section KantorovichRubinsteinAndWp

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Finite real form of `W_p ≤ W_q` monotonicity when `W_q(μ, ν) < ∞`. -/
theorem wasserstein_holder_mono_toReal {p q : ℝ≥0∞} (hpq : p ≤ q) {μ ν : Measure X}
    [IsProbabilityMeasure μ] (hq : TauCeti.wassersteinEDist q μ ν ≠ ⊤) :
    (TauCeti.wassersteinEDist p μ ν).toReal ≤ (TauCeti.wassersteinEDist q μ ν).toReal :=
  ENNReal.toReal_mono hq (TauCeti.wassersteinEDist_mono_exponent hpq μ ν)

section StandardBorel

variable [OpensMeasurableSpace X] [SecondCountableTopology X] [StandardBorelSpace X]

/-- **Least upper bound form of Kantorovich–Rubinstein `W_1` duality.** -/
theorem isLUB_kantorovichRubinstein_w1 {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 1 μ) (hν : TauCeti.HasFiniteMoment 1 ν) :
    IsLUB {r : ℝ | ∃ f : X → ℝ, LipschitzWith 1 f ∧ ∫ x, f x ∂μ - ∫ x, f x ∂ν = r}
      (TauCeti.wassersteinEDist 1 μ ν).toReal := by
  have hfin : TauCeti.wassersteinEDist 1 μ ν ≠ ⊤ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
      measurable_edist hμ).1 hν
  constructor
  · rintro r ⟨f, hf, rfl⟩
    have hle := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hf
      (hμ.integrable_of_lipschitzWith hf) (hν.integrable_of_lipschitzWith hf)
    exact (ENNReal.ofReal_le_iff_le_toReal hfin).1 hle
  · intro b hb
    have h0 : (0 : ℝ) ∈ {r : ℝ | ∃ f : X → ℝ, LipschitzWith 1 f ∧
        ∫ x, f x ∂μ - ∫ x, f x ∂ν = r} :=
      ⟨fun _ ↦ 0, (LipschitzWith.const 0).weaken zero_le_one, by simp⟩
    have hb0 : 0 ≤ b := hb h0
    have hle_enn : TauCeti.wassersteinEDist 1 μ ν ≤ ENNReal.ofReal b := by
      rw [TauCeti.wassersteinEDist_one_eq_iSup hμ hν]
      refine iSup₂_le fun f hf ↦ ENNReal.ofReal_le_ofReal (hb ⟨f, hf, rfl⟩)
    exact ENNReal.toReal_le_of_le_ofReal hb0 hle_enn

/-- **Kantorovich–Rubinstein `W_1` duality theorem.**
For probability measures `μ, ν` with finite first moments on a second-countable standard Borel
pseudometric space,
`W_1(μ, ν) = sSup {∫ f dμ - ∫ f dν | LipschitzWith 1 f}`. -/
theorem kantorovichRubinstein_w1_eq_sup_lipschitz {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 1 μ) (hν : TauCeti.HasFiniteMoment 1 ν) :
    (TauCeti.wassersteinEDist 1 μ ν).toReal =
      sSup {r : ℝ | ∃ f : X → ℝ, LipschitzWith 1 f ∧ ∫ x, f x ∂μ - ∫ x, f x ∂ν = r} :=
  ((isLUB_kantorovichRubinstein_w1 hμ hν).csSup_eq
    ⟨0, fun _ ↦ 0, (LipschitzWith.const 0).weaken zero_le_one, by simp⟩).symm

/-- Symmetric absolute-value form of Kantorovich–Rubinstein `W_1` duality:
`W_1(μ, ν) = sSup {|∫ f dμ - ∫ f dν| | LipschitzWith 1 f}`. -/
theorem kantorovichRubinstein_w1_eq_sup_abs_lipschitz {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 1 μ) (hν : TauCeti.HasFiniteMoment 1 ν) :
    (TauCeti.wassersteinEDist 1 μ ν).toReal =
      sSup {r : ℝ | ∃ f : X → ℝ, LipschitzWith 1 f ∧ |∫ x, f x ∂μ - ∫ x, f x ∂ν| = r} := by
  have hlub : IsLUB
      {r : ℝ | ∃ f : X → ℝ, LipschitzWith 1 f ∧ |∫ x, f x ∂μ - ∫ x, f x ∂ν| = r}
      (TauCeti.wassersteinEDist 1 μ ν).toReal := by
    have h1 := isLUB_kantorovichRubinstein_w1 hμ hν
    constructor
    · rintro r ⟨f, hf, rfl⟩
      rcases le_total 0 (∫ x, f x ∂μ - ∫ x, f x ∂ν) with hpos | hneg
      · rw [abs_of_nonneg hpos]
        exact h1.1 ⟨f, hf, rfl⟩
      · rw [abs_of_nonpos hneg]
        have hfneg : LipschitzWith 1 (fun x ↦ -f x) :=
          LipschitzWith.of_dist_le_mul fun x y ↦ by
            simpa [Real.dist_eq, neg_sub_neg, abs_sub_comm] using hf.dist_le_mul x y
        have hval : ∫ x, -f x ∂μ - ∫ x, -f x ∂ν = -(∫ x, f x ∂μ - ∫ x, f x ∂ν) := by
          rw [integral_neg, integral_neg]
          ring
        exact h1.1 ⟨fun x ↦ -f x, hfneg, hval⟩
    · intro b hb
      refine h1.2 ?_
      rintro r ⟨f, hf, rfl⟩
      exact (le_abs_self _).trans (hb ⟨f, hf, rfl⟩)
  exact (hlub.csSup_eq
    ⟨0, fun _ ↦ 0, (LipschitzWith.const 0).weaken zero_le_one, by simp⟩).symm

end StandardBorel

section PolishWpCTransform

variable [PolishSpace X] [BorelSpace X]

/-- **Polish `W_p^p` Kantorovich duality via `c`-transform admissibility.**
For `1 ≤ p < ∞` and probability measures with finite `p`-moment on a Polish pseudometric space,
`(W_p(μ, ν) ^ p.toReal).toReal` equals the supremum of `∫ φ dμ + ∫ ψ dν` over globally Lipschitz
pairs `(φ, ψ)` with `ψ ≤ φ^{d^p}` (equivalently `φ x + ψ y ≤ dist x y ^ p.toReal`). -/
theorem wasserstein_rpow_eq_sSup_cTransform_lipschitz {p : ℝ≥0∞}
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    (hμ : TauCeti.HasFiniteMoment p μ) (hν : TauCeti.HasFiniteMoment p ν) :
    (TauCeti.wassersteinEDist p μ ν ^ p.toReal).toReal =
      sSup {r : ℝ | ∃ φ ψ : X → ℝ,
        (∃ K : ℝ≥0, LipschitzWith K φ) ∧ (∃ K : ℝ≥0, LipschitzWith K ψ) ∧
        (∀ y, (ψ y : EReal) ≤
          cTransform (fun x y : X ↦ dist x y ^ p.toReal) (fun x ↦ (φ x : EReal)) y) ∧
        TauCeti.kantorovichDualValue μ ν φ ψ = r} := by
  rw [MeasureTheory.wassersteinEDist_rpow_toReal_eq_sSup_lipschitz hp1 hp hμ hν]
  congr 1
  ext r
  constructor
  · rintro ⟨φ, ψ, hfeas, rfl⟩
    obtain ⟨hLφ, hLψ, hle⟩ := MeasureTheory.isWassersteinLipschitzDualFeasible_def.1 hfeas
    refine ⟨φ, ψ, hLφ, hLψ, ?_, rfl⟩
    exact (le_cTransform_iff (c := fun x y : X ↦ dist x y ^ p.toReal)
      (φ := fun x ↦ (φ x : EReal)) (ψ := fun y ↦ (ψ y : EReal))).2 fun x y ↦ by
        simpa only [← EReal.coe_add] using EReal.coe_le_coe_iff.2 (hle x y)
  · rintro ⟨φ, ψ, hLφ, hLψ, hψle, rfl⟩
    refine ⟨φ, ψ, MeasureTheory.isWassersteinLipschitzDualFeasible_def.2 ⟨hLφ, hLψ, fun x y ↦ ?_⟩,
      rfl⟩
    have h1 := (le_cTransform_iff (c := fun x y : X ↦ dist x y ^ p.toReal)
      (φ := fun x ↦ (φ x : EReal)) (ψ := fun y ↦ (ψ y : EReal))).1 hψle x y
    exact EReal.coe_le_coe_iff.1 (by simpa only [← EReal.coe_add] using h1)

end PolishWpCTransform

end KantorovichRubinsteinAndWp

/-! ### 5. One-Dimensional Vallender Formula -/

section VallenderOneDim

/-- **One-dimensional Vallender formula (extended-nonnegative form, no moment assumptions).**
For any two probability measures `μ, ν` on `ℝ`,
`W_1(μ, ν) = ∫⁻ t, ENNReal.ofReal |F_μ(t) - F_ν(t)|`. -/
theorem w1_oneDim_edist_eq_lintegral_abs_cdf (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    TauCeti.wassersteinEDist 1 μ ν =
      ∫⁻ t : ℝ, ENNReal.ofReal |ProbabilityTheory.cdf μ t - ProbabilityTheory.cdf ν t| := by
  rw [TauCeti.wassersteinEDist_one_eq_lintegral_enorm_cdf_sub μ ν]
  refine lintegral_congr fun t ↦ ?_
  rw [Real.eNorm_eq_ofReal_abs]

/-- Integrability of `t ↦ |F_μ(t) - F_ν(t)|` under finite first moments. -/
theorem integrable_abs_cdf_sub_of_hasFiniteMoment {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 1 μ) (hν : TauCeti.HasFiniteMoment 1 ν) :
    Integrable (fun t : ℝ ↦ |ProbabilityTheory.cdf μ t - ProbabilityTheory.cdf ν t|) volume := by
  have hfin : TauCeti.wassersteinEDist 1 μ ν ≠ ⊤ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
      measurable_edist hμ).1 hν
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ |ProbabilityTheory.cdf μ t - ProbabilityTheory.cdf ν t|) volume :=
    (continuous_abs.measurable.comp ((ProbabilityTheory.monotone_cdf (μ := μ)).measurable.sub
      (ProbabilityTheory.monotone_cdf (μ := ν)).measurable)).aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ abs_nonneg _)]
  rw [← w1_oneDim_edist_eq_lintegral_abs_cdf μ ν]
  exact hfin.lt_top

/-- **Vallender's one-dimensional `W_1` formula (real Bochner integral form).**
For any two probability measures `μ, ν` on `ℝ` with finite first moments,
`(W_1(μ, ν)).toReal = ∫ t : ℝ, |F_μ(t) - F_ν(t)|`. -/
theorem w1_oneDim_eq_l1_cdf {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 1 μ) (hν : TauCeti.HasFiniteMoment 1 ν) :
    (TauCeti.wassersteinEDist 1 μ ν).toReal =
      ∫ t : ℝ, |ProbabilityTheory.cdf μ t - ProbabilityTheory.cdf ν t| := by
  have hint := integrable_abs_cdf_sub_of_hasFiniteMoment hμ hν
  rw [w1_oneDim_edist_eq_lintegral_abs_cdf μ ν,
    ← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ abs_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)]

end VallenderOneDim

/-! ### 6. Non-Degenerate Positive and Negative Witnesses -/

section Witnesses

/-- **Positive `c`-transform witness.** The identity `id : ℝ → ℝ` is `1`-Lipschitz, hence satisfies
`id^d = -id` and is `dist`-concave. -/
theorem cTransform_metric_id_eq_neg :
    cTransform (fun x y : ℝ ↦ dist x y) (fun x ↦ (x : EReal)) = (fun y : ℝ ↦ -(y : EReal)) ∧
      IsCConcave (fun x y : ℝ ↦ dist x y) (fun x ↦ (x : EReal)) :=
  ⟨(cTransform_metric_eq_itself_iff_lipschitzOne id).2 LipschitzWith.id,
    (isCConcave_metric_iff_lipschitzOne id).2 LipschitzWith.id⟩

/-- **Negative sharpness witness.** The slope-`2` map `x ↦ 2 * x` on `ℝ` is not `1`-Lipschitz,
and its metric `c`-transform collapses identically to `⊥` (so `φ^d ≠ -φ` everywhere). -/
theorem cTransform_metric_two_mul_eq_bot (y : ℝ) :
    cTransform (fun x y : ℝ ↦ dist x y) (fun x ↦ ((2 * x : ℝ) : EReal)) y = ⊥ ∧
      ¬ LipschitzWith 1 (fun x : ℝ ↦ 2 * x) := by
  refine ⟨?_, ?_⟩
  · refine eq_bot_iff.2 (le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_)
    rcases eq_top_or_lt_top b with rfl | hbt
    · exact le_top
    · have hbot : b ≠ ⊥ := hb.ne'
      set r : ℝ := b.toReal
      have hbr : (r : EReal) = b := EReal.coe_toReal hbt.ne hbot
      let x : ℝ := max y (-y - r + 1)
      have hxy : y ≤ x := le_max_left _ _
      have hxr : -y - r + 1 ≤ x := le_max_right _ _
      have hle := cTransform_le (fun a b : ℝ ↦ dist a b)
        (fun a ↦ ((2 * a : ℝ) : EReal)) x y
      have hval : dist x y - 2 * x ≤ r := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hxy)]
        linarith
      refine hle.trans ?_
      rw [← EReal.coe_sub, ← hbr]
      exact EReal.coe_le_coe_iff.2 hval
  · intro hLip
    have h := hLip.dist_le_mul (0 : ℝ) 1
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at h
    norm_num at h

/-- **Positive Dirac witness.** For any `a, b : ℝ`, the `1`-Wasserstein distance between `δ_a`
and `δ_b` is `|a - b|`, matching both Kantorovich–Rubinstein and Vallender's CDF integral. -/
theorem w1_dirac_eq_abs_sub (a b : ℝ) :
    (TauCeti.wassersteinEDist 1 (Measure.dirac a) (Measure.dirac b)).toReal = |a - b| ∧
      ∫ t : ℝ, |ProbabilityTheory.cdf (Measure.dirac a) t -
        ProbabilityTheory.cdf (Measure.dirac b) t| = |a - b| := by
  have hW : (TauCeti.wassersteinEDist 1 (Measure.dirac a) (Measure.dirac b)).toReal = |a - b| := by
    rw [TauCeti.wassersteinEDist_dirac_dirac one_ne_zero, edist_dist, Real.dist_eq,
      ENNReal.toReal_ofReal (abs_nonneg _)]
  refine ⟨hW, ?_⟩
  rw [← w1_oneDim_eq_l1_cdf (TauCeti.hasFiniteMoment_dirac 1 a)
    (TauCeti.hasFiniteMoment_dirac 1 b), hW]

/- Positive non-Dirac witness: for the two-point symmetric mixture
`μ = (1/2) δ_0 + (1/2) δ_2` and `ν = δ_1`, both laws have finite first moments,
`(W_1(μ, ν)).toReal = 1`, and Vallender's CDF integral equals `1`. -/
example :
    let μ : Measure ℝ :=
      (2⁻¹ : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (2 : ℝ)
    let ν : Measure ℝ := Measure.dirac (1 : ℝ)
    IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      TauCeti.HasFiniteMoment 1 μ ∧ TauCeti.HasFiniteMoment 1 ν ∧
      (TauCeti.wassersteinEDist 1 μ ν).toReal = 1 ∧
      ∫ t : ℝ, |ProbabilityTheory.cdf μ t - ProbabilityTheory.cdf ν t| = 1 := by
  intro μ ν
  have hμ_prob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
    exact ENNReal.inv_two_add_inv_two
  have hν_prob : IsProbabilityMeasure ν := inferInstance
  have _ : IsFiniteMeasure ((2⁻¹ : ℝ≥0∞) • Measure.dirac (0 : ℝ)) :=
    Measure.smul_finite _ (by simp)
  have _ : IsFiniteMeasure ((2⁻¹ : ℝ≥0∞) • Measure.dirac (2 : ℝ)) :=
    Measure.smul_finite _ (by simp)
  have hμ_mom : TauCeti.HasFiniteMoment 1 μ :=
    ((TauCeti.hasFiniteMoment_dirac 1 (0 : ℝ)).smul_measure (by simp)).add_measure
      ((TauCeti.hasFiniteMoment_dirac 1 (2 : ℝ)).smul_measure (by simp))
  have hν_mom : TauCeti.HasFiniteMoment 1 ν := TauCeti.hasFiniteMoment_dirac 1 (1 : ℝ)
  have hW : (TauCeti.wassersteinEDist 1 μ ν).toReal = 1 := by
    have hed : TauCeti.wassersteinEDist 1 μ ν = 1 := by
      rw [TauCeti.wassersteinEDist_dirac_right measurable_edist]
      have hm : AEStronglyMeasurable (fun x : ℝ ↦ edist x (1 : ℝ)) μ :=
        measurable_edist_left.aestronglyMeasurable
      rw [eLpNorm_one_eq_lintegral_eNorm hm]
      simp only [μ, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac, smul_eq_mul,
        eNorm_eq_self, edist_dist, Real.dist_eq]
      norm_num
      exact ENNReal.inv_two_add_inv_two
    rw [hed, ENNReal.toReal_one]
  refine ⟨hμ_prob, hν_prob, hμ_mom, hν_mom, hW, ?_⟩
  rw [← w1_oneDim_eq_l1_cdf hμ_mom hν_mom, hW]

end Witnesses

end PaperLib.ProbabilityTheory.KantorovichDuality
