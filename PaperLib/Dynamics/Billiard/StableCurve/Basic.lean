module

public import PaperLib.Dynamics.Billiard.HomogeneityStrip
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Homogeneity-Adapted Stable Curve Graphs and Approximate Foliations

This module develops homogeneity-adapted $C^2$ stable curve graphs, $C^1$ overlap distances,
arclength-weighted test-function differences, and approximate stable curve foliations in dispersing
billiard phase space, building on `PaperLib.Dynamics.Billiard.HomogeneityStrip`:

- **Homogeneity-adapted $C^2$ stable curve graphs and $C^1$ overlap distance
  (`\label{sec:billiard-stable-curve}`, `\label{def:stable-curve-graphs-and-approx-foliations}`,
  `\label{thm:stable-curve-graphs-and-approx-foliations}`)**: `Dynamics.StableCurve`,
  `Dynamics.StableCurve.interval`, `Dynamics.StableCurve.graph`,
  `Dynamics.StableCurve.arclengthDensity`, `Dynamics.IsAdaptedStableCurve`,
  `Dynamics.curveC1PointwiseDiff`, `Dynamics.curveOverlapC1Sup`, `Dynamics.stableCurveDist`,
  `Dynamics.testFnDiffZero`, `Dynamics.testFnDiffStar`, and metric separation
  (`Dynamics.stableCurveDist_eq_zero_iff`).
- **Approximate stable curve foliations and concrete parabolic two-leaf foliation
  (`\label{def:stable-curve-graphs-and-approx-foliations}`,
  `\label{thm:stable-curve-graphs-and-approx-foliations}`)**: `Dynamics.approxFoliationUnion`,
  `Dynamics.IsApproxStableFoliation`, `Dynamics.parabolicStableCurve`,
  `Dynamics.parabolicLeafFamily`, `Dynamics.parabolicFoliationBox`, and
  `Dynamics.isApproxStableFoliation_parabolicLeafFamily`.

## Main declarations

- `Dynamics.StableCurve`, `Dynamics.StableCurve.interval`, `Dynamics.StableCurve.graph`,
  `Dynamics.StableCurve.arclengthDensity`, `Dynamics.IsAdaptedStableCurve`: stable curve carrier
  and homogeneity-adapted $C^2$ regularity predicate.
- `Dynamics.curveC1PointwiseDiff`, `Dynamics.curveOverlapC1Sup`, `Dynamics.stableCurveDist`,
  `Dynamics.testFnDiffZero`, `Dynamics.testFnDiffStar`, `Dynamics.stableCurveDist_eq_zero_iff`:
  $C^1$ overlap distance, separation theorem, and arclength-weighted test-function differences.
- `Dynamics.approxFoliationUnion`, `Dynamics.IsApproxStableFoliation`,
  `Dynamics.parabolicStableCurve`, `Dynamics.parabolicLeafFamily`,
  `Dynamics.parabolicFoliationBox`, `Dynamics.isApproxStableFoliation_parabolicLeafFamily`:
  approximate stable curve foliations and parabolic two-leaf existence theorem.
-/

@[expose] public section

namespace Dynamics

/-! ### Homogeneity-adapted $C^2$ stable curve graphs and $C^1$ overlap distance -/

section StableCurveGraphs

/-- Data of a stable curve graph over $I_W = [a_W, b_W]$ in $(r, \varphi)$ collision coordinates,
recording endpoints, integer strip index, cone slope and curvature bounds, and angle profile with
first and second within-interval derivative profiles. -/
@[ext]
structure StableCurve where
  /-- Left endpoint $a_W$ of $I_W = [a_W, b_W]$. -/
  a : ℝ
  /-- Right endpoint $b_W$ of $I_W = [a_W, b_W]$. -/
  b : ℝ
  /-- Signed homogeneity strip index $k_W \in \mathbb{Z}$. -/
  stripIdx : ℤ
  /-- Cone slope bound $C_s$. -/
  slopeBound : ℝ
  /-- Curvature bound $B_s$. -/
  curvBound : ℝ
  /-- Angle profile $\varphi_W : \mathbb{R} \to \mathbb{R}$. -/
  profile : ℝ → ℝ
  /-- First derivative profile $\varphi_W' : \mathbb{R} \to \mathbb{R}$. -/
  derivProfile : ℝ → ℝ
  /-- Second derivative profile $\varphi_W'' : \mathbb{R} \to \mathbb{R}$. -/
  secondDerivProfile : ℝ → ℝ

/-- `Dynamics.StableCurve` is nontrivial because curves with distinct right endpoints differ. -/
instance instNontrivialStableCurve : Nontrivial StableCurve :=
  ⟨⟨0, 1, 1, 1, 1, 0, 0, 0⟩, ⟨0, 2, 1, 1, 1, 0, 0, 0⟩, fun h ↦ by
    have hb : (1 : ℝ) = 2 := congrArg StableCurve.b h; norm_num at hb⟩

/-- Parameter interval $I_W = [a_W, b_W]$ of a `Dynamics.StableCurve`. -/
def StableCurve.interval (W : StableCurve) : Set ℝ := Set.Icc W.a W.b

/-- Interval representation of `Dynamics.StableCurve.interval`. -/
lemma StableCurve.interval_eq_Icc (W : StableCurve) : W.interval = Set.Icc W.a W.b := rfl

/-- Membership characterization for `Dynamics.StableCurve.interval`. -/
@[simp, grind =]
lemma StableCurve.mem_interval_iff (W : StableCurve) (r : ℝ) :
    r ∈ W.interval ↔ W.a ≤ r ∧ r ≤ W.b := Iff.rfl

/-- Phase-space graph $G_W(I_W) = \{(r, \varphi_W(r)) \mid r \in I_W\}$ of a
`Dynamics.StableCurve`. -/
def StableCurve.graph (W : StableCurve) : Set (ℝ × ℝ) :=
  (fun r ↦ (r, W.profile r)) '' W.interval

/-- Definitional expansion of `Dynamics.StableCurve.graph`. -/
lemma StableCurve.graph_def (W : StableCurve) :
    W.graph = (fun r ↦ (r, W.profile r)) '' W.interval := rfl

/-- Membership characterization for `Dynamics.StableCurve.graph`. -/
@[simp, grind =]
lemma StableCurve.mem_graph_iff (W : StableCurve) (p : ℝ × ℝ) :
    p ∈ W.graph ↔ p.1 ∈ W.interval ∧ p.2 = W.profile p.1 :=
  ⟨fun ⟨_, hr, h⟩ ↦ h ▸ ⟨hr, rfl⟩, fun ⟨hr, h2⟩ ↦ ⟨p.1, hr, Prod.ext rfl h2.symm⟩⟩

/-- Arclength density $\rho_W(r) = \|G_W'(r)\| = \sqrt{1 + (\varphi_W'(r))^2}$ along a
`Dynamics.StableCurve`. -/
noncomputable def StableCurve.arclengthDensity (W : StableCurve) (r : ℝ) : ℝ :=
  Real.sqrt (1 + W.derivProfile r ^ 2)

/-- Definitional expansion of `Dynamics.StableCurve.arclengthDensity`. -/
lemma StableCurve.arclengthDensity_def (W : StableCurve) (r : ℝ) :
    W.arclengthDensity r = Real.sqrt (1 + W.derivProfile r ^ 2) := rfl

/-- Arclength density $\|G_W'(r)\| = \sqrt{1 + (\varphi_W'(r))^2}$ is at least $1$ everywhere. -/
theorem one_le_arclengthDensity (W : StableCurve) (r : ℝ) : 1 ≤ W.arclengthDensity r := by
  rw [StableCurve.arclengthDensity_def]
  exact Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg (W.derivProfile r)])

/-- Nonnegativity of `Dynamics.StableCurve.arclengthDensity`. -/
lemma arclengthDensity_nonneg (W : StableCurve) (r : ℝ) : 0 ≤ W.arclengthDensity r :=
  zero_le_one.trans (one_le_arclengthDensity W r)

/-- Strict positivity of `Dynamics.StableCurve.arclengthDensity`. -/
lemma arclengthDensity_pos (W : StableCurve) (r : ℝ) : 0 < W.arclengthDensity r :=
  zero_lt_one.trans_le (one_le_arclengthDensity W r)

/-- Homogeneity-adapted $C^2$ regularity predicate on a `Dynamics.StableCurve`: $a_W < b_W$,
$k_W \ne 0$, $C_s > 0$, $B_s > 0$, $\varphi_W$ has first and second derivatives $\varphi_W'$,
$\varphi_W''$ within $I_W$, $\varphi_W(r)$ lies in $\overline{\mathbb{H}}_{|k_W|}(2)$ when
$k_W > 0$ and in $\overline{\mathbb{H}}_{-|k_W|}(2)$ when $k_W < 0$, and $|\varphi_W'(r)| \le C_s$
and $|\varphi_W''(r)| \le B_s$ on $I_W$. -/
def IsAdaptedStableCurve (W : StableCurve) : Prop :=
  W.a < W.b ∧ W.stripIdx ≠ 0 ∧ 0 < W.slopeBound ∧ 0 < W.curvBound ∧
  (∀ r ∈ W.interval, HasDerivWithinAt W.profile (W.derivProfile r) W.interval r) ∧
  (∀ r ∈ W.interval, HasDerivWithinAt W.derivProfile (W.secondDerivProfile r) W.interval r) ∧
  (0 < W.stripIdx →
    ∀ r ∈ W.interval, W.profile r ∈ standardClosedHomogeneityStripPos W.stripIdx.natAbs) ∧
  (W.stripIdx < 0 →
    ∀ r ∈ W.interval, W.profile r ∈ standardClosedHomogeneityStripNeg W.stripIdx.natAbs) ∧
  (∀ r ∈ W.interval, |W.derivProfile r| ≤ W.slopeBound) ∧
  (∀ r ∈ W.interval, |W.secondDerivProfile r| ≤ W.curvBound)

/-- Definitional expansion of `Dynamics.IsAdaptedStableCurve`. -/
lemma isAdaptedStableCurve_def (W : StableCurve) :
    IsAdaptedStableCurve W =
      (W.a < W.b ∧ W.stripIdx ≠ 0 ∧ 0 < W.slopeBound ∧ 0 < W.curvBound ∧
      (∀ r ∈ W.interval, HasDerivWithinAt W.profile (W.derivProfile r) W.interval r) ∧
      (∀ r ∈ W.interval, HasDerivWithinAt W.derivProfile (W.secondDerivProfile r) W.interval r) ∧
      (0 < W.stripIdx →
        ∀ r ∈ W.interval, W.profile r ∈ standardClosedHomogeneityStripPos W.stripIdx.natAbs) ∧
      (W.stripIdx < 0 →
        ∀ r ∈ W.interval, W.profile r ∈ standardClosedHomogeneityStripNeg W.stripIdx.natAbs) ∧
      (∀ r ∈ W.interval, |W.derivProfile r| ≤ W.slopeBound) ∧
      (∀ r ∈ W.interval, |W.secondDerivProfile r| ≤ W.curvBound)) := rfl

/-- Characterization of `Dynamics.IsAdaptedStableCurve`. -/
@[simp, grind =]
lemma isAdaptedStableCurve_iff (W : StableCurve) :
    IsAdaptedStableCurve W ↔
      W.a < W.b ∧ W.stripIdx ≠ 0 ∧ 0 < W.slopeBound ∧ 0 < W.curvBound ∧
      (∀ r ∈ W.interval, HasDerivWithinAt W.profile (W.derivProfile r) W.interval r) ∧
      (∀ r ∈ W.interval, HasDerivWithinAt W.derivProfile (W.secondDerivProfile r) W.interval r) ∧
      (0 < W.stripIdx →
        ∀ r ∈ W.interval, W.profile r ∈ standardClosedHomogeneityStripPos W.stripIdx.natAbs) ∧
      (W.stripIdx < 0 →
        ∀ r ∈ W.interval, W.profile r ∈ standardClosedHomogeneityStripNeg W.stripIdx.natAbs) ∧
      (∀ r ∈ W.interval, |W.derivProfile r| ≤ W.slopeBound) ∧
      (∀ r ∈ W.interval, |W.secondDerivProfile r| ≤ W.curvBound) := Iff.rfl

namespace IsAdaptedStableCurve

/-- An adapted stable curve has strictly ordered endpoints $a_W < b_W$. -/
lemma a_lt_b {W : StableCurve} (hW : IsAdaptedStableCurve W) : W.a < W.b := hW.1

/-- An adapted stable curve has nonzero homogeneity strip index $k_W \ne 0$. -/
lemma stripIdx_ne_zero {W : StableCurve} (hW : IsAdaptedStableCurve W) : W.stripIdx ≠ 0 := hW.2.1

/-- The absolute homogeneity strip index $|k_W|$ of an adapted stable curve is at least $1$. -/
lemma one_le_natAbs_stripIdx {W : StableCurve} (hW : IsAdaptedStableCurve W) :
    1 ≤ W.stripIdx.natAbs :=
  Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hW.stripIdx_ne_zero)

/-- An adapted stable curve has strictly positive slope bound $C_s > 0$. -/
lemma slopeBound_pos {W : StableCurve} (hW : IsAdaptedStableCurve W) : 0 < W.slopeBound :=
  hW.2.2.1

/-- An adapted stable curve has strictly positive curvature bound $B_s > 0$. -/
lemma curvBound_pos {W : StableCurve} (hW : IsAdaptedStableCurve W) : 0 < W.curvBound :=
  hW.2.2.2.1

/-- On an adapted stable curve, `W.derivProfile` is the within-interval derivative of
`W.profile`. -/
lemma hasDerivWithinAt_profile {W : StableCurve} (hW : IsAdaptedStableCurve W) (r : ℝ)
    (hr : r ∈ W.interval) : HasDerivWithinAt W.profile (W.derivProfile r) W.interval r :=
  hW.2.2.2.2.1 r hr

/-- On an adapted stable curve, `W.secondDerivProfile` is the within-interval derivative of
`W.derivProfile`. -/
lemma hasDerivWithinAt_derivProfile {W : StableCurve} (hW : IsAdaptedStableCurve W) (r : ℝ)
    (hr : r ∈ W.interval) : HasDerivWithinAt W.derivProfile (W.secondDerivProfile r) W.interval r :=
  hW.2.2.2.2.2.1 r hr

/-- When $k_W > 0$, an adapted stable curve lies in $\overline{\mathbb{H}}_{|k_W|}(2)$. -/
lemma mem_stripPos {W : StableCurve} (hW : IsAdaptedStableCurve W) (hk : 0 < W.stripIdx) {r : ℝ}
    (hr : r ∈ W.interval) : W.profile r ∈ standardClosedHomogeneityStripPos W.stripIdx.natAbs :=
  hW.2.2.2.2.2.2.1 hk r hr

/-- When $k_W < 0$, an adapted stable curve lies in $\overline{\mathbb{H}}_{-|k_W|}(2)$. -/
lemma mem_stripNeg {W : StableCurve} (hW : IsAdaptedStableCurve W) (hk : W.stripIdx < 0) {r : ℝ}
    (hr : r ∈ W.interval) : W.profile r ∈ standardClosedHomogeneityStripNeg W.stripIdx.natAbs :=
  hW.2.2.2.2.2.2.2.1 hk r hr

/-- On an adapted stable curve, $|\varphi_W'(r)| \le C_s$ for all $r \in I_W$. -/
lemma abs_derivProfile_le {W : StableCurve} (hW : IsAdaptedStableCurve W) {r : ℝ}
    (hr : r ∈ W.interval) : |W.derivProfile r| ≤ W.slopeBound :=
  hW.2.2.2.2.2.2.2.2.1 r hr

/-- On an adapted stable curve, $|\varphi_W''(r)| \le B_s$ for all $r \in I_W$. -/
lemma abs_secondDerivProfile_le {W : StableCurve} (hW : IsAdaptedStableCurve W) {r : ℝ}
    (hr : r ∈ W.interval) : |W.secondDerivProfile r| ≤ W.curvBound :=
  hW.2.2.2.2.2.2.2.2.2 r hr

/-- On any homogeneity-adapted $C^2$ stable curve graph $W$, $\varphi_W$ is continuous on $I_W$. -/
theorem continuousOn_profile {W : StableCurve} (hW : IsAdaptedStableCurve W) :
    ContinuousOn W.profile W.interval :=
  fun r hr ↦ (hW.hasDerivWithinAt_profile r hr).continuousWithinAt

/-- On any homogeneity-adapted $C^2$ stable curve graph $W$, $\varphi_W'$ is continuous on $I_W$. -/
theorem continuousOn_derivProfile {W : StableCurve} (hW : IsAdaptedStableCurve W) :
    ContinuousOn W.derivProfile W.interval :=
  fun r hr ↦ (hW.hasDerivWithinAt_derivProfile r hr).continuousWithinAt

/-- On any homogeneity-adapted $C^2$ stable curve graph $W$, the arclength density
$\|G_W'\| = \sqrt{1 + (\varphi_W')^2}$ is continuous on $I_W$. -/
theorem continuousOn_arclengthDensity {W : StableCurve} (hW : IsAdaptedStableCurve W) :
    ContinuousOn W.arclengthDensity W.interval :=
  Real.continuous_sqrt.comp_continuousOn
    (continuousOn_const.add (hW.continuousOn_derivProfile.pow 2))

/-- Along any homogeneity-adapted stable curve, $\|G_W'(r)\| \le \sqrt{1 + C_s^2}$ on $I_W$. -/
theorem arclengthDensity_le {W : StableCurve} (hW : IsAdaptedStableCurve W) {r : ℝ}
    (hr : r ∈ W.interval) : W.arclengthDensity r ≤ Real.sqrt (1 + W.slopeBound ^ 2) := by
  rw [StableCurve.arclengthDensity_def]
  have h1 := abs_le.mp (hW.abs_derivProfile_le hr)
  exact Real.sqrt_le_sqrt (by nlinarith [h1.1, h1.2, hW.slopeBound_pos])

/-- Every point on a homogeneity-adapted stable curve has $\cos(\varphi_W(r)) > 0$. -/
theorem cos_profile_pos {W : StableCurve} (hW : IsAdaptedStableCurve W) {r : ℝ}
    (hr : r ∈ W.interval) : 0 < Real.cos (W.profile r) := by
  rcases lt_trichotomy W.stripIdx 0 with hk | hk | hk
  · have hmem := hW.mem_stripNeg hk hr
    rw [standardClosedHomogeneityStripNeg_def] at hmem
    exact cos_pos_of_mem_closedHomogeneityStripNeg (by norm_num) hW.one_le_natAbs_stripIdx hmem
  · exact absurd hk hW.stripIdx_ne_zero
  · have hmem := hW.mem_stripPos hk hr
    rw [standardClosedHomogeneityStripPos_def] at hmem
    exact cos_pos_of_mem_closedHomogeneityStripPos (by norm_num) hW.one_le_natAbs_stripIdx hmem

end IsAdaptedStableCurve

/-- Arclength density bound $\|G_W'(r)\| \le \sqrt{1 + C_s^2}$ from $|\varphi_W'(r)| \le C_s$. -/
lemma arclengthDensity_le_of_abs_derivProfile_le {W : StableCurve} {r : ℝ}
    (hderiv : |W.derivProfile r| ≤ W.slopeBound) :
    W.arclengthDensity r ≤ Real.sqrt (1 + W.slopeBound ^ 2) := by
  rw [StableCurve.arclengthDensity_def]
  have hCs : 0 ≤ W.slopeBound := (abs_nonneg _).trans hderiv
  have h1 := abs_le.mp hderiv
  exact Real.sqrt_le_sqrt (by nlinarith [h1.1, h1.2, hCs])

/-- Pointwise $C^1$ profile difference
$\Delta_{W_1, W_2}(r) = |\varphi_{W_1}(r) - \varphi_{W_2}(r)| +
|\varphi_{W_1}'(r) - \varphi_{W_2}'(r)|$. -/
def curveC1PointwiseDiff (W₁ W₂ : StableCurve) (r : ℝ) : ℝ :=
  |W₁.profile r - W₂.profile r| + |W₁.derivProfile r - W₂.derivProfile r|

/-- Definitional expansion of `Dynamics.curveC1PointwiseDiff`. -/
lemma curveC1PointwiseDiff_def (W₁ W₂ : StableCurve) (r : ℝ) :
    curveC1PointwiseDiff W₁ W₂ r =
      |W₁.profile r - W₂.profile r| + |W₁.derivProfile r - W₂.derivProfile r| := rfl

/-- Nonnegativity of `Dynamics.curveC1PointwiseDiff`. -/
lemma curveC1PointwiseDiff_nonneg (W₁ W₂ : StableCurve) (r : ℝ) :
    0 ≤ curveC1PointwiseDiff W₁ W₂ r := by
  rw [curveC1PointwiseDiff_def]; positivity

/-- Symmetry of `Dynamics.curveC1PointwiseDiff` in its curve arguments. -/
lemma curveC1PointwiseDiff_comm (W₁ W₂ : StableCurve) (r : ℝ) :
    curveC1PointwiseDiff W₁ W₂ r = curveC1PointwiseDiff W₂ W₁ r := by
  simp only [curveC1PointwiseDiff_def, abs_sub_comm]

/-- Self-difference of `Dynamics.curveC1PointwiseDiff` vanishes identically. -/
@[simp, grind =]
lemma curveC1PointwiseDiff_self (W : StableCurve) (r : ℝ) : curveC1PointwiseDiff W W r = 0 := by
  simp [curveC1PointwiseDiff_def]

/-- Overlap $C^1$ supremum
$\|\varphi_{W_1} - \varphi_{W_2}\|_{C^1(I_{W_1} \cap I_{W_2})} =
\sup_{r \in I_{W_1} \cap I_{W_2}} \Delta_{W_1, W_2}(r)$ (equal to $0$ when
$I_{W_1} \cap I_{W_2} = \emptyset$). -/
noncomputable def curveOverlapC1Sup (W₁ W₂ : StableCurve) : ℝ :=
  sSup (curveC1PointwiseDiff W₁ W₂ '' (W₁.interval ∩ W₂.interval))

/-- Definitional expansion of `Dynamics.curveOverlapC1Sup`. -/
lemma curveOverlapC1Sup_def (W₁ W₂ : StableCurve) :
    curveOverlapC1Sup W₁ W₂ =
      sSup (curveC1PointwiseDiff W₁ W₂ '' (W₁.interval ∩ W₂.interval)) := rfl

/-- When $I_{W_1} \cap I_{W_2} = \emptyset$, the $C^1$ overlap supremum vanishes. -/
theorem curveOverlapC1Sup_of_inter_eq_empty {W₁ W₂ : StableCurve}
    (h : W₁.interval ∩ W₂.interval = ∅) : curveOverlapC1Sup W₁ W₂ = 0 := by
  rw [curveOverlapC1Sup_def, h, Set.image_empty, Real.sSup_empty]

/-- Nonnegativity of `Dynamics.curveOverlapC1Sup`. -/
lemma curveOverlapC1Sup_nonneg (W₁ W₂ : StableCurve) : 0 ≤ curveOverlapC1Sup W₁ W₂ := by
  rw [curveOverlapC1Sup_def]
  exact Real.sSup_nonneg fun _ ⟨r, _, h⟩ ↦ h ▸ curveC1PointwiseDiff_nonneg W₁ W₂ r

/-- Symmetry of `Dynamics.curveOverlapC1Sup` in its curve arguments. -/
lemma curveOverlapC1Sup_comm (W₁ W₂ : StableCurve) :
    curveOverlapC1Sup W₁ W₂ = curveOverlapC1Sup W₂ W₁ := by
  have hfun : curveC1PointwiseDiff W₁ W₂ = curveC1PointwiseDiff W₂ W₁ :=
    funext (curveC1PointwiseDiff_comm W₁ W₂)
  rw [curveOverlapC1Sup_def, curveOverlapC1Sup_def, hfun, Set.inter_comm]

/-- Self-overlap $C^1$ supremum `Dynamics.curveOverlapC1Sup W W` vanishes. -/
@[simp, grind =]
lemma curveOverlapC1Sup_self (W : StableCurve) : curveOverlapC1Sup W W = 0 := by
  rw [curveOverlapC1Sup_def]
  rcases Set.eq_empty_or_nonempty (W.interval ∩ W.interval) with hemp | hne
  · rw [hemp, Set.image_empty, Real.sSup_empty]
  · have himg : curveC1PointwiseDiff W W '' (W.interval ∩ W.interval) = {0} := by
      ext y; simp only [Set.mem_image, curveC1PointwiseDiff_self, exists_and_right,
        Set.mem_singleton_iff]
      exact ⟨fun ⟨_, hy⟩ ↦ hy.symm, fun hy ↦ ⟨hne, hy.symm⟩⟩
    rw [himg, csSup_singleton]

/-- On homogeneity-adapted stable curves, $\Delta_{W_1, W_2}$ is continuous on
$I_{W_1} \cap I_{W_2}$. -/
theorem continuousOn_curveC1PointwiseDiff_inter {W₁ W₂ : StableCurve}
    (hW₁ : IsAdaptedStableCurve W₁) (hW₂ : IsAdaptedStableCurve W₂) :
    ContinuousOn (curveC1PointwiseDiff W₁ W₂) (W₁.interval ∩ W₂.interval) :=
  ((hW₁.continuousOn_profile.mono Set.inter_subset_left).sub
    (hW₂.continuousOn_profile.mono Set.inter_subset_right)).abs.add
    (((hW₁.continuousOn_derivProfile.mono Set.inter_subset_left).sub
      (hW₂.continuousOn_derivProfile.mono Set.inter_subset_right)).abs)

/-- On homogeneity-adapted stable curves, the image of $I_{W_1} \cap I_{W_2}$ under
$\Delta_{W_1, W_2}$ is bounded above in $\mathbb{R}$. -/
theorem bddAbove_curveC1PointwiseDiff_inter {W₁ W₂ : StableCurve}
    (hW₁ : IsAdaptedStableCurve W₁) (hW₂ : IsAdaptedStableCurve W₂) :
    BddAbove (curveC1PointwiseDiff W₁ W₂ '' (W₁.interval ∩ W₂.interval)) := by
  have hcomp : IsCompact (W₁.interval ∩ W₂.interval) := by
    rw [StableCurve.interval_eq_Icc, StableCurve.interval_eq_Icc]
    exact isCompact_Icc.inter isCompact_Icc
  exact (hcomp.image_of_continuousOn (continuousOn_curveC1PointwiseDiff_inter hW₁ hW₂)).bddAbove

/-- Pointwise domination $\Delta_{W_1, W_2}(r) \le
\|\varphi_{W_1} - \varphi_{W_2}\|_{C^1(I_{W_1} \cap I_{W_2})}$ on $I_{W_1} \cap I_{W_2}$. -/
theorem curveC1PointwiseDiff_le_curveOverlapC1Sup {W₁ W₂ : StableCurve}
    (hW₁ : IsAdaptedStableCurve W₁) (hW₂ : IsAdaptedStableCurve W₂) {r : ℝ}
    (hr : r ∈ W₁.interval ∩ W₂.interval) :
    curveC1PointwiseDiff W₁ W₂ r ≤ curveOverlapC1Sup W₁ W₂ :=
  le_csSup (bddAbove_curveC1PointwiseDiff_inter hW₁ hW₂) ⟨r, hr, rfl⟩

/-- Stable curve distance
$d_{\mathcal{W}^s}(W_1, W_2) = |a_{W_1} - a_{W_2}| + |b_{W_1} - b_{W_2}| +
\|\varphi_{W_1} - \varphi_{W_2}\|_{C^1(I_{W_1} \cap I_{W_2})}$. -/
noncomputable def stableCurveDist (W₁ W₂ : StableCurve) : ℝ :=
  |W₁.a - W₂.a| + |W₁.b - W₂.b| + curveOverlapC1Sup W₁ W₂

/-- Definitional expansion of `Dynamics.stableCurveDist`. -/
lemma stableCurveDist_def (W₁ W₂ : StableCurve) :
    stableCurveDist W₁ W₂ = |W₁.a - W₂.a| + |W₁.b - W₂.b| + curveOverlapC1Sup W₁ W₂ := rfl

/-- Nonnegativity of $d_{\mathcal{W}^s}$. -/
theorem stableCurveDist_nonneg (W₁ W₂ : StableCurve) : 0 ≤ stableCurveDist W₁ W₂ := by
  rw [stableCurveDist_def]
  have hsup := curveOverlapC1Sup_nonneg W₁ W₂
  positivity

/-- Symmetry of $d_{\mathcal{W}^s}$. -/
theorem stableCurveDist_comm (W₁ W₂ : StableCurve) :
    stableCurveDist W₁ W₂ = stableCurveDist W₂ W₁ := by
  rw [stableCurveDist_def, stableCurveDist_def, abs_sub_comm W₁.a W₂.a,
    abs_sub_comm W₁.b W₂.b, curveOverlapC1Sup_comm]

/-- Self-distance $d_{\mathcal{W}^s}(W, W) = 0$. -/
@[simp, grind =]
theorem stableCurveDist_self (W : StableCurve) : stableCurveDist W W = 0 := by
  simp [stableCurveDist_def]

/-- Metric separation of $d_{\mathcal{W}^s}$ on homogeneity-adapted $C^2$ stable curve graphs:
$d_{\mathcal{W}^s}(W_1, W_2) = 0$ iff $a_{W_1} = a_{W_2}$, $b_{W_1} = b_{W_2}$, and
$(\varphi_{W_1}, \varphi_{W_1}') = (\varphi_{W_2}, \varphi_{W_2}')$ on $I_{W_1}$. -/
theorem stableCurveDist_eq_zero_iff {W₁ W₂ : StableCurve}
    (hW₁ : IsAdaptedStableCurve W₁) (hW₂ : IsAdaptedStableCurve W₂) :
    stableCurveDist W₁ W₂ = 0 ↔
      W₁.a = W₂.a ∧ W₁.b = W₂.b ∧
        ∀ r ∈ W₁.interval, W₁.profile r = W₂.profile r ∧ W₁.derivProfile r = W₂.derivProfile r := by
  constructor
  · intro h0
    rw [stableCurveDist_def] at h0
    have ha0 : 0 ≤ |W₁.a - W₂.a| := abs_nonneg _
    have hb0 : 0 ≤ |W₁.b - W₂.b| := abs_nonneg _
    have hc0 : 0 ≤ curveOverlapC1Sup W₁ W₂ := curveOverlapC1Sup_nonneg W₁ W₂
    have ha_eq : W₁.a = W₂.a := sub_eq_zero.mp (abs_eq_zero.mp (by linarith))
    have hb_eq : W₁.b = W₂.b := sub_eq_zero.mp (abs_eq_zero.mp (by linarith))
    have hsup_eq : curveOverlapC1Sup W₁ W₂ = 0 := by linarith
    have hint_eq : W₁.interval = W₂.interval := by
      rw [StableCurve.interval_eq_Icc, StableCurve.interval_eq_Icc, ha_eq, hb_eq]
    refine ⟨ha_eq, hb_eq, fun r hr ↦ ?_⟩
    have hle := curveC1PointwiseDiff_le_curveOverlapC1Sup hW₁ hW₂ ⟨hr, hint_eq ▸ hr⟩
    rw [hsup_eq, curveC1PointwiseDiff_def] at hle
    have hp0 : 0 ≤ |W₁.profile r - W₂.profile r| := abs_nonneg _
    have hd0 : 0 ≤ |W₁.derivProfile r - W₂.derivProfile r| := abs_nonneg _
    exact ⟨sub_eq_zero.mp (abs_eq_zero.mp (by linarith)),
      sub_eq_zero.mp (abs_eq_zero.mp (by linarith))⟩
  · rintro ⟨ha_eq, hb_eq, hprof⟩
    rw [stableCurveDist_def, ha_eq, hb_eq, sub_self, sub_self, abs_zero, add_zero, zero_add]
    have hint_eq : W₁.interval = W₂.interval := by
      rw [StableCurve.interval_eq_Icc, StableCurve.interval_eq_Icc, ha_eq, hb_eq]
    rw [curveOverlapC1Sup_def, ← hint_eq, Set.inter_self]
    have hne : W₁.interval.Nonempty := ⟨W₁.a, ⟨le_refl _, hW₁.a_lt_b.le⟩⟩
    have himg : curveC1PointwiseDiff W₁ W₂ '' W₁.interval = {0} := by
      ext y; simp only [Set.mem_image, Set.mem_singleton_iff]
      constructor
      · rintro ⟨r, hr, rfl⟩
        obtain ⟨hp, hd⟩ := hprof r hr
        simp [curveC1PointwiseDiff_def, hp, hd]
      · rintro rfl
        obtain ⟨r, hr⟩ := hne
        obtain ⟨hp, hd⟩ := hprof r hr
        exact ⟨r, hr, by simp [curveC1PointwiseDiff_def, hp, hd]⟩
    rw [himg, csSup_singleton]

/-- Equality of intervals $I_{W_1} = I_{W_2}$ when $d_{\mathcal{W}^s}(W_1, W_2) = 0$. -/
theorem interval_eq_of_stableCurveDist_eq_zero {W₁ W₂ : StableCurve}
    (hW₁ : IsAdaptedStableCurve W₁) (hW₂ : IsAdaptedStableCurve W₂)
    (h0 : stableCurveDist W₁ W₂ = 0) : W₁.interval = W₂.interval := by
  obtain ⟨ha, hb, _⟩ := (stableCurveDist_eq_zero_iff hW₁ hW₂).mp h0
  rw [StableCurve.interval_eq_Icc, StableCurve.interval_eq_Icc, ha, hb]

/-- Unweighted pointwise test-function difference
$d_0(\psi_1, \psi_2)(r) = |\psi_1(r) - \psi_2(r)|$. -/
def testFnDiffZero (ψ₁ ψ₂ : ℝ → ℝ) (r : ℝ) : ℝ := |ψ₁ r - ψ₂ r|

/-- Definitional expansion of `Dynamics.testFnDiffZero`. -/
lemma testFnDiffZero_def (ψ₁ ψ₂ : ℝ → ℝ) (r : ℝ) : testFnDiffZero ψ₁ ψ₂ r = |ψ₁ r - ψ₂ r| := rfl

/-- Self-difference of `Dynamics.testFnDiffZero` vanishes identically. -/
@[simp, grind =]
lemma testFnDiffZero_self (ψ : ℝ → ℝ) (r : ℝ) : testFnDiffZero ψ ψ r = 0 := by
  simp [testFnDiffZero_def]

/-- Arclength-weighted pointwise test-function difference
$d_*(\psi_1, \psi_2)(r) = |\psi_1(r)\|G_{W_1}'(r)\| - \psi_2(r)\|G_{W_2}'(r)\||$. -/
noncomputable def testFnDiffStar (W₁ W₂ : StableCurve) (ψ₁ ψ₂ : ℝ → ℝ) (r : ℝ) : ℝ :=
  |ψ₁ r * W₁.arclengthDensity r - ψ₂ r * W₂.arclengthDensity r|

/-- Definitional expansion of `Dynamics.testFnDiffStar`. -/
lemma testFnDiffStar_def (W₁ W₂ : StableCurve) (ψ₁ ψ₂ : ℝ → ℝ) (r : ℝ) :
    testFnDiffStar W₁ W₂ ψ₁ ψ₂ r =
      |ψ₁ r * W₁.arclengthDensity r - ψ₂ r * W₂.arclengthDensity r| := rfl

/-- Self-difference of `Dynamics.testFnDiffStar` vanishes identically. -/
@[simp, grind =]
lemma testFnDiffStar_self (W : StableCurve) (ψ : ℝ → ℝ) (r : ℝ) :
    testFnDiffStar W W ψ ψ r = 0 := by
  simp [testFnDiffStar_def]

/-- On a single stable curve $W$, $d_*(\psi_1, \psi_2)(r) = d_0(\psi_1, \psi_2)(r)\,\|G_W'(r)\|$. -/
theorem testFnDiffStar_self_curve (W : StableCurve) (ψ₁ ψ₂ : ℝ → ℝ) (r : ℝ) :
    testFnDiffStar W W ψ₁ ψ₂ r = testFnDiffZero ψ₁ ψ₂ r * W.arclengthDensity r := by
  rw [testFnDiffStar_def, testFnDiffZero_def, ← sub_mul, abs_mul,
    abs_of_nonneg (arclengthDensity_nonneg W r)]

end StableCurveGraphs

/-! ### Approximate stable curve foliations and concrete parabolic two-leaf foliation -/

section ApproxStableFoliations

/-- Union of leaf graphs $\Omega_\rho = \bigcup_{i \in \iota} G_{W_i}(I_{W_i})$ of an indexed
family of stable curves. -/
def approxFoliationUnion {ι : Type*} (W : ι → StableCurve) : Set (ℝ × ℝ) := ⋃ i : ι, (W i).graph

/-- Definitional expansion of `Dynamics.approxFoliationUnion`. -/
lemma approxFoliationUnion_def {ι : Type*} (W : ι → StableCurve) :
    approxFoliationUnion W = ⋃ i : ι, (W i).graph := rfl

/-- Membership characterization for `Dynamics.approxFoliationUnion`. -/
@[simp, grind =]
lemma mem_approxFoliationUnion_iff {ι : Type*} (W : ι → StableCurve) (p : ℝ × ℝ) :
    p ∈ approxFoliationUnion W ↔ ∃ i : ι, p ∈ (W i).graph := Set.mem_iUnion

/-- Approximate stable curve foliation indexed over nonempty $\iota$ at scale $\rho > 0$,
constant $C > 0$, horizon $0 < \varkappa \le C\rho$, and tangency curvature bound
$L_{\mathrm{tan}} \le C\rho^{-4/5}$, with ambient region $\Omega \subseteq \mathbb{R}^2$,
homogeneity-adapted leaves $W_i$, and uncut sets $\Delta_\varkappa(i) \subseteq I_{W_i}$. -/
def IsApproxStableFoliation {ι : Type*} (ρ C ϰ Ltan : ℝ)
    (Ω : Set (ℝ × ℝ)) (W : ι → StableCurve) (uncutSet : ι → Set ℝ) : Prop :=
  Nonempty ι ∧ 0 < ρ ∧ 0 < C ∧ 0 < ϰ ∧ ϰ ≤ C * ρ ∧ Ltan ≤ C * ρ ^ (-(4 : ℝ) / 5) ∧
  approxFoliationUnion W ⊆ Ω ∧ (∀ i : ι, IsAdaptedStableCurve (W i)) ∧
  (∀ i : ι, uncutSet i ⊆ (W i).interval) ∧ (∀ i : ι, ρ ≤ (W i).b - (W i).a) ∧
  (∀ i : ι, (W i).curvBound ≤ Ltan) ∧
  (∀ i : ι, MeasureTheory.volume ((W i).interval \ uncutSet i) ≤ ENNReal.ofReal (C * ρ)) ∧
  MeasureTheory.volume (Ω \ approxFoliationUnion W) ≤ ENNReal.ofReal (C * ρ ^ ((4 : ℝ) / 5))

/-- Characterization of `Dynamics.IsApproxStableFoliation`. -/
@[simp, grind =]
lemma isApproxStableFoliation_iff {ι : Type*} (ρ C ϰ Ltan : ℝ)
    (Ω : Set (ℝ × ℝ)) (W : ι → StableCurve) (uncutSet : ι → Set ℝ) :
    IsApproxStableFoliation ρ C ϰ Ltan Ω W uncutSet ↔
      Nonempty ι ∧ 0 < ρ ∧ 0 < C ∧ 0 < ϰ ∧ ϰ ≤ C * ρ ∧ Ltan ≤ C * ρ ^ (-(4 : ℝ) / 5) ∧
      approxFoliationUnion W ⊆ Ω ∧ (∀ i : ι, IsAdaptedStableCurve (W i)) ∧
      (∀ i : ι, uncutSet i ⊆ (W i).interval) ∧ (∀ i : ι, ρ ≤ (W i).b - (W i).a) ∧
      (∀ i : ι, (W i).curvBound ≤ Ltan) ∧
      (∀ i : ι, MeasureTheory.volume ((W i).interval \ uncutSet i) ≤ ENNReal.ofReal (C * ρ)) ∧
      MeasureTheory.volume (Ω \ approxFoliationUnion W) ≤
        ENNReal.ofReal (C * ρ ^ ((4 : ℝ) / 5)) := Iff.rfl

/-- Parabolic stable curve leaf $\varphi_c(r) = \pi / 2 - 1 + c r^2$ over $[0, 1]$ with strip
index $k = 1$ and bounds $C_s = B_s = 1$. -/
noncomputable def parabolicStableCurve (c : ℝ) : StableCurve :=
  ⟨0, 1, 1, 1, 1, fun r ↦ Real.pi / 2 - 1 + c * r ^ 2, fun r ↦ 2 * c * r, fun _ ↦ 2 * c⟩

/-- Definitional expansion of `Dynamics.parabolicStableCurve`. -/
lemma parabolicStableCurve_def (c : ℝ) :
    parabolicStableCurve c =
      ⟨0, 1, 1, 1, 1, fun r ↦ Real.pi / 2 - 1 + c * r ^ 2, fun r ↦ 2 * c * r,
        fun _ ↦ 2 * c⟩ := rfl

/-- Left endpoint of `Dynamics.parabolicStableCurve`. -/
@[simp, grind =] lemma parabolicStableCurve_a (c : ℝ) : (parabolicStableCurve c).a = 0 := rfl

/-- Right endpoint of `Dynamics.parabolicStableCurve`. -/
@[simp, grind =] lemma parabolicStableCurve_b (c : ℝ) : (parabolicStableCurve c).b = 1 := rfl

/-- Homogeneity strip index of `Dynamics.parabolicStableCurve`. -/
@[simp, grind =] lemma parabolicStableCurve_stripIdx (c : ℝ) :
    (parabolicStableCurve c).stripIdx = 1 := rfl

/-- Slope bound of `Dynamics.parabolicStableCurve`. -/
@[simp, grind =] lemma parabolicStableCurve_slopeBound (c : ℝ) :
    (parabolicStableCurve c).slopeBound = 1 := rfl

/-- Curvature bound of `Dynamics.parabolicStableCurve`. -/
@[simp, grind =] lemma parabolicStableCurve_curvBound (c : ℝ) :
    (parabolicStableCurve c).curvBound = 1 := rfl

/-- Angle profile of `Dynamics.parabolicStableCurve`. -/
@[simp, grind =] lemma parabolicStableCurve_profile (c r : ℝ) :
    (parabolicStableCurve c).profile r = Real.pi / 2 - 1 + c * r ^ 2 := rfl

/-- First derivative profile of `Dynamics.parabolicStableCurve`. -/
@[simp, grind =] lemma parabolicStableCurve_derivProfile (c r : ℝ) :
    (parabolicStableCurve c).derivProfile r = 2 * c * r := rfl

/-- Second derivative profile of `Dynamics.parabolicStableCurve`. -/
@[simp, grind =] lemma parabolicStableCurve_secondDerivProfile (c r : ℝ) :
    (parabolicStableCurve c).secondDerivProfile r = 2 * c := rfl

/-- Parameter interval of `Dynamics.parabolicStableCurve`. -/
@[simp, grind =] lemma parabolicStableCurve_interval (c : ℝ) :
    (parabolicStableCurve c).interval = Set.Icc 0 1 := rfl

/-- For every $c \in [0, 1 / 2]$, `Dynamics.parabolicStableCurve` at $c$ is a homogeneity-adapted
$C^2$ stable curve graph in $\overline{\mathbb{H}}_1(2)$. -/
theorem isAdaptedStableCurve_parabolicStableCurve {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 2) :
    IsAdaptedStableCurve (parabolicStableCurve c) := by
  refine ⟨zero_lt_one, by simp, zero_lt_one, zero_lt_one, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r _
    have hd : HasDerivAt (fun x : ℝ ↦ Real.pi / 2 - 1 + c * x ^ 2) (2 * c * r) r := by
      convert (hasDerivAt_const r (Real.pi / 2 - 1)).add ((hasDerivAt_pow 2 r).const_mul c) using 1
      ring
    exact hd.hasDerivWithinAt
  · intro r _
    have hd : HasDerivAt (fun x : ℝ ↦ 2 * c * x) (2 * c) r := by
      simpa only [mul_one] using (hasDerivAt_id' r).const_mul (2 * c)
    exact hd.hasDerivWithinAt
  · intro _ r hr
    rw [parabolicStableCurve_interval, Set.mem_Icc] at hr
    change (parabolicStableCurve c).profile r ∈ standardClosedHomogeneityStripPos 1
    rw [parabolicStableCurve_profile, mem_standardClosedHomogeneityStripPos_iff]
    constructor <;> nlinarith [sq_nonneg r, hr.1, hr.2]
  · intro hk; rw [parabolicStableCurve_stripIdx] at hk; omega
  · intro r hr
    rw [parabolicStableCurve_interval, Set.mem_Icc] at hr
    rw [parabolicStableCurve_derivProfile, parabolicStableCurve_slopeBound,
      abs_of_nonneg (by nlinarith [hr.1])]
    nlinarith [hr.2]
  · intro r _
    rw [parabolicStableCurve_secondDerivProfile, parabolicStableCurve_curvBound,
      abs_of_nonneg (by linarith)]
    linarith

/-- Two-leaf parabolic family $\varphi_{1/4}$ and $\varphi_{1/8}$ indexed over `Bool`. -/
noncomputable def parabolicLeafFamily (b : Bool) : StableCurve :=
  if b then parabolicStableCurve (1 / 4) else parabolicStableCurve (1 / 8)

/-- Definitional expansion of `Dynamics.parabolicLeafFamily`. -/
lemma parabolicLeafFamily_def (b : Bool) :
    parabolicLeafFamily b =
      if b then parabolicStableCurve (1 / 4) else parabolicStableCurve (1 / 8) := rfl

/-- Evaluation of `Dynamics.parabolicLeafFamily` at `true`. -/
@[simp, grind =] lemma parabolicLeafFamily_true :
    parabolicLeafFamily true = parabolicStableCurve (1 / 4) := rfl

/-- Evaluation of `Dynamics.parabolicLeafFamily` at `false`. -/
@[simp, grind =] lemma parabolicLeafFamily_false :
    parabolicLeafFamily false = parabolicStableCurve (1 / 8) := rfl

/-- The two leaves of `Dynamics.parabolicLeafFamily` are distinct stable curves. -/
theorem parabolicLeafFamily_true_ne_false :
    parabolicLeafFamily true ≠ parabolicLeafFamily false := fun h ↦ by
  have h1 := congrFun (congrArg StableCurve.profile h) 1
  simp only [parabolicLeafFamily_true, parabolicLeafFamily_false,
    parabolicStableCurve_profile] at h1
  linarith

/-- Ambient phase-space rectangle $[0, 1] \times [\pi / 2 - 1,\; \pi / 2 - 1 + 1 / 4]$ containing
`Dynamics.parabolicLeafFamily`. -/
noncomputable def parabolicFoliationBox : Set (ℝ × ℝ) :=
  Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (Real.pi / 2 - 1) (Real.pi / 2 - 1 + 1 / 4)

/-- Definitional expansion of `Dynamics.parabolicFoliationBox`. -/
lemma parabolicFoliationBox_def :
    parabolicFoliationBox =
      Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (Real.pi / 2 - 1) (Real.pi / 2 - 1 + 1 / 4) := rfl

/-- Distinct parabolic leaves $\varphi_c(r) = \pi / 2 - 1 + c r^2$ ($c \in \{1 / 4, 1 / 8\}$) over
$[0, 1]$ in $\overline{\mathbb{H}}_1(2)$ with uncut set $\Delta_\varkappa = [1 / 4, 1]$ form a
two-leaf approximate stable curve foliation on `Dynamics.parabolicFoliationBox`. -/
theorem isApproxStableFoliation_parabolicLeafFamily :
    IsApproxStableFoliation (1 / 4) 1 (1 / 4) 1 parabolicFoliationBox parabolicLeafFamily
      (fun _ ↦ Set.Icc (1 / 4) 1) := by
  refine ⟨⟨true⟩, by norm_num, by norm_num, by norm_num, by norm_num,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [one_mul]
    have hinv : ((1 / 4 : ℝ) ^ (-(4 : ℝ) / 5)) = (4 : ℝ) ^ ((4 : ℝ) / 5) := by
      rw [show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num),
        ← Real.rpow_neg (by norm_num)]
      congr 1; ring
    rw [hinv]
    exact Real.one_le_rpow (by norm_num) (by norm_num)
  · rintro ⟨r, φ⟩ hp
    obtain ⟨b, hb⟩ := (mem_approxFoliationUnion_iff _ _).mp hp
    rw [parabolicFoliationBox_def, Set.mem_prod]
    cases b <;>
    · simp only [parabolicLeafFamily_true, parabolicLeafFamily_false, StableCurve.mem_graph_iff,
        parabolicStableCurve_interval, parabolicStableCurve_profile, Set.mem_Icc] at hb ⊢
      exact ⟨hb.1, by nlinarith [sq_nonneg r, hb.2],
        by nlinarith [sq_nonneg r, hb.1.1, hb.1.2, hb.2]⟩
  · intro b; cases b <;> exact isAdaptedStableCurve_parabolicStableCurve (by norm_num) (by norm_num)
  · intro b r hr
    cases b <;>
    · simp only [parabolicLeafFamily_true, parabolicLeafFamily_false,
        parabolicStableCurve_interval, Set.mem_Icc] at hr ⊢
      exact ⟨by linarith [hr.1], hr.2⟩
  · intro b; cases b <;> norm_num
  · intro b; cases b <;> norm_num
  · intro b
    have hint : (parabolicLeafFamily b).interval = Set.Icc (0 : ℝ) 1 := by cases b <;> rfl
    have hsdiff : Set.Icc (0 : ℝ) 1 \ Set.Icc (1 / 4) 1 = Set.Ico (0 : ℝ) (1 / 4) := by
      ext r; simp only [Set.mem_sdiff, Set.mem_Icc, Set.mem_Ico]
      exact ⟨fun ⟨⟨h0, h1⟩, hnot⟩ ↦ ⟨h0, lt_of_not_ge fun hge ↦ hnot ⟨hge, h1⟩⟩,
        fun ⟨h0, hlt⟩ ↦ ⟨⟨h0, by linarith⟩, fun ⟨hge, _⟩ ↦ by linarith⟩⟩
    rw [hint, hsdiff, Real.volume_Ico]; norm_num
  · have hsub : MeasureTheory.volume (parabolicFoliationBox \
        approxFoliationUnion parabolicLeafFamily) ≤ MeasureTheory.volume parabolicFoliationBox :=
      MeasureTheory.measure_mono Set.sdiff_subset
    have hbox : MeasureTheory.volume parabolicFoliationBox = ENNReal.ofReal (1 / 4) := by
      rw [parabolicFoliationBox_def, MeasureTheory.Measure.volume_eq_prod,
        MeasureTheory.Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
      rw [sub_zero, show Real.pi / 2 - 1 + 1 / 4 - (Real.pi / 2 - 1) = 1 / 4 by ring,
        ENNReal.ofReal_one, one_mul]
    refine hsub.trans (hbox ▸ ENNReal.ofReal_le_ofReal ?_)
    rw [one_mul]
    nth_rw 1 [← Real.rpow_one (1 / 4 : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)

/-- Positive and negative witnesses for `Dynamics.IsAdaptedStableCurve`. -/
theorem exists_isAdaptedStableCurve :
    (∃ W : StableCurve, IsAdaptedStableCurve W) ∧
      (∃ W : StableCurve, ¬ IsAdaptedStableCurve W) :=
  ⟨⟨parabolicStableCurve (1 / 4),
    isAdaptedStableCurve_parabolicStableCurve (by norm_num) (by norm_num)⟩,
   ⟨⟨1, 0, 0, 1, 1, 0, 0, 0⟩, fun h ↦ by have hlt := h.a_lt_b; norm_num at hlt⟩⟩

/-- Negative witness for `Dynamics.IsApproxStableFoliation` over `Bool`. -/
theorem exists_not_isApproxStableFoliation :
    ∃ W : Bool → StableCurve,
      ¬ IsApproxStableFoliation (-1) 1 (1 / 4) 1 parabolicFoliationBox W
        (fun _ ↦ Set.Icc (1 / 4) 1) :=
  ⟨parabolicLeafFamily, fun h ↦ by linarith [h.2.1]⟩

end ApproxStableFoliations

end Dynamics
