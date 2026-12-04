module

public import PaperLib.Topology.FixedPoint.ThetaPhiContraction
public import PaperLib.Topology.MetricSpace.QuasiRectangularBMetricSpace.Basic
public import PaperLib.Topology.MetricSpace.QuasiRectangularBMetricSpace.LimitBounds
public import Mathlib.Dynamics.FixedPoints.Basic

import PaperLib.Topology.BMetricSpace.Hyperspace
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-!
# $(\theta, \varphi)$-Contractions in Quasi-Rectangular $b$-Metric and $b$-Metric Spaces

This module develops fixed-point theory for $(\theta, \varphi)$-contractions, $\theta$-contractions,
and linear contractions in complete quasi-rectangular $b$-metric spaces (QRB-MS) and complete
$b$-metric spaces, and relates them to `PaperLib.FixedPoint.IsThetaPhiContraction` from
`PaperLib.Topology.FixedPoint.ThetaPhiContraction`:

1. **$(\theta, \varphi)$- and $\theta$-contractions on QRB-MS**:
   `PaperLib.QuasiRectBMetric.IsQRBThetaPhiContraction` (with transparent compatibility alias
   `PaperLib.QuasiRectBMetric.IsThetaPhiContraction`),
   `PaperLib.QuasiRectBMetric.IsThetaContraction`, unfolding and projection APIs, duality
   invariance, and the embedding of $\theta$-contractions into $(\theta, \varphi)$-contractions
   via $\varphi(t) = t^r$.
   Unlike `PaperLib.FixedPoint.IsThetaPhiContraction` (which existentially quantifies over
   strictly increasing $\theta \in \Theta_{\mathrm{strict}}$ and $\varphi \in \Phi$ on a
   pseudometric space), `PaperLib.QuasiRectBMetric.IsQRBThetaPhiContraction s η T θ φ` fixes
   explicit control functions $\theta \in \Theta_{\mathrm{weak}}$ (nondecreasing on $(0, \infty)$)
   and $\varphi \in \Phi$ with quadratic scaling factor $s^2$ on an arbitrary (possibly asymmetric)
   space `(X, η)`.
2. **QRB-MS fixed-point theorem and specializations**:
   Fixed-point uniqueness (`PaperLib.QuasiRectBMetric.IsQRBThetaPhiContraction.eq_of_isFixedPt`),
   orbit Cauchyness via directional non-Cauchy subsequence extraction, unique fixed-point existence
   and global bidirectional Picard convergence
   (`PaperLib.QuasiRectBMetric.IsQRBThetaPhiContraction.existsUnique_fixedPt`,
   `PaperLib.QuasiRectBMetric.IsQRBThetaPhiContraction.fixedPoint`,
   `PaperLib.QuasiRectBMetric.IsQRBThetaPhiContraction.tendsto_iterate`), bicomplete
   specialization, $\theta$-contraction specialization, and linear contractions
   (`PaperLib.QuasiRectBMetric.existsUnique_fixedPt_of_mul_le`).
3. **Concrete examples**:
   A contraction `PaperLib.QuasiRectBMetric.nhAsymWitnessMap` on the non-Hausdorff asymmetric
   non-$b$-metric space `(Bool ⊕ ℕ, nonHausdorffAsymDist)` ($s = 2$), a continuum asymmetric
   complete QRB-MS `PaperLib.QuasiRectBMetric.asymIntervalDist` on $[1, 2]$ ($s = 3$) with
   contraction `PaperLib.QuasiRectBMetric.asymIntervalMap` and $\theta(t) = \exp(\sqrt{t})$, and a
   $b$-metric example on $(\mathbb{R}, \mathrm{sqDist})$ ($s = 2$).
4. **$b$-Metric $(\theta, \varphi)$-contractions and `PaperLib.FixedPoint.IsThetaPhiContraction`**:
   `PaperLib.QuasiRectBMetric.IsQRBThetaPhiContraction.existsUnique_fixedPt_of_isBMetric`
   (resolving $s > 1$ sharply with factor $s^2$ via the Miculescu–Mihail dyadic Cauchy criterion
   `BMetric.IsBMetric.isCauchySeq_of_ratio_lt_one`), bridges
   `PaperLib.QuasiRectBMetric.exists_isQRBThetaPhiContraction_of_fixedPoint` and
   `PaperLib.QuasiRectBMetric.IsQRBThetaPhiContraction.to_fixedPoint`, and explicit separation
   examples `PaperLib.QuasiRectBMetric.exists_isQRBThetaPhiContraction_not_strictMonoOn_theta`
   and `PaperLib.QuasiRectBMetric.exists_isQRBThetaPhiContraction_nonMetric_asymmetric`.

## Main definitions

- `PaperLib.QuasiRectBMetric.IsQRBThetaPhiContraction`,
  `PaperLib.QuasiRectBMetric.IsThetaPhiContraction`,
  `PaperLib.QuasiRectBMetric.IsThetaContraction`,
  `PaperLib.QuasiRectBMetric.IsQRBThetaPhiContraction.fixedPoint`,
  `PaperLib.QuasiRectBMetric.IsThetaContraction.fixedPoint`,
  `PaperLib.QuasiRectBMetric.IsQRBThetaPhiContraction.bMetricFixedPoint`,
  `PaperLib.QuasiRectBMetric.nhAsymWitnessMap`,
  `PaperLib.QuasiRectBMetric.asymIntervalDist`,
  `PaperLib.QuasiRectBMetric.asymIntervalMap`.

## Main results

- `PaperLib.QuasiRectBMetric.IsThetaContraction.isQRBThetaPhiContraction`,
  `PaperLib.QuasiRectBMetric.IsQRBThetaPhiContraction.eq_of_isFixedPt`,
  `PaperLib.QuasiRectBMetric.IsQRBThetaPhiContraction.existsUnique_fixedPt`,
  `PaperLib.QuasiRectBMetric.IsQRBThetaPhiContraction.tendsto_iterate`,
  `PaperLib.QuasiRectBMetric.IsThetaContraction.existsUnique_fixedPt`,
  `PaperLib.QuasiRectBMetric.existsUnique_fixedPt_of_mul_le`.
- `PaperLib.QuasiRectBMetric.IsQRBThetaPhiContraction.eq_of_isFixedPt_of_isBMetric`,
  `PaperLib.QuasiRectBMetric.IsQRBThetaPhiContraction.existsUnique_fixedPt_of_isBMetric`,
  `PaperLib.QuasiRectBMetric.IsQRBThetaPhiContraction.tendsto_iterate_of_isBMetric`.
- `PaperLib.QuasiRectBMetric.isThetaContraction_nhAsymWitnessMap`,
  `PaperLib.QuasiRectBMetric.isQuasiRectBMetric_asymIntervalDist`,
  `PaperLib.QuasiRectBMetric.isComplete_asymIntervalDist`,
  `PaperLib.QuasiRectBMetric.isThetaContraction_asymIntervalMap`,
  `PaperLib.QuasiRectBMetric.isThetaPhiContraction_sqDist_div_three`.
- `PaperLib.QuasiRectBMetric.isThetaFunction_of_fixedPoint`,
  `PaperLib.QuasiRectBMetric.exists_isQRBThetaPhiContraction_of_fixedPoint`,
  `PaperLib.QuasiRectBMetric.IsQRBThetaPhiContraction.to_fixedPoint`,
  `PaperLib.QuasiRectBMetric.exists_isQRBThetaPhiContraction_not_strictMonoOn_theta`,
  `PaperLib.QuasiRectBMetric.exists_isQRBThetaPhiContraction_nonMetric_asymmetric`.

## References

- A. Kari, M. Rossafi, E. M. Marhrani, and M. Aamri, *New Fixed Point Theorems for
  $\theta$-$\phi$-Contraction on Rectangular $b$-Metric Spaces*, Abstract and Applied Analysis
  2020 (2020), DOI `10.1155/2020/8833214`.
- R. George, S. Radenović, K. P. Reshma, and S. Shukla, *Rectangular $b$-metric space and
  contraction principles*, J. Nonlinear Sci. Appl. 8 (2015), DOI `10.22436/jnsa.008.06.11`.
- D. Zheng, Z. Cai, and P. Wang, *New fixed point theorems for $\theta$-$\phi$ contraction in
  complete metric spaces*, J. Nonlinear Sci. Appl. 10 (2017), DOI `10.22436/jnsa.010.05.32`.
- M. Jleli and B. Samet, *A new generalization of the Banach contraction principle*, J. Inequal.
  Appl. 2014 (2014), DOI `10.1186/1029-242x-2014-38`.
- M. Jovanović, Z. Kadelburg, and S. Radenović, *Common Fixed Point Results in Metric-Type
  Spaces*, Fixed Point Theory Appl. 2010 (2010), DOI `10.1155/2010/978121`.
- W. Kirk and N. Shahzad, *Fixed Point Theory in Distance Spaces*, Springer, 2014,
  DOI `10.1007/978-3-319-10927-5`, ISBN `978-3-319-10926-8`.
-/

public section

open Filter Set
open scoped Topology

namespace PaperLib.QuasiRectBMetric

/-! ### $(\theta, \varphi)$-Contractions and $\theta$-Contractions -/

section ContractionDefinitions

variable {X : Type*} {s : ℝ} {η : X → X → ℝ} {T : X → X} {θ φ : ℝ → ℝ} {r : ℝ}

/-- A self-mapping $T : X \to X$ on a space equipped with $\eta : X \times X \to \mathbb{R}$ is
a *QRB-MS $(\theta, \varphi)$-contraction* with respect to constant $s$ if
$\theta \in \Theta_{\mathrm{weak}}$, $\varphi \in \Phi$, and
$\theta(s^2 \eta(Tx, Ty)) \le \varphi(\theta(\eta(x, y)))$ whenever $\eta(Tx, Ty) > 0$. Unlike
`PaperLib.FixedPoint.IsThetaPhiContraction` (which existentially quantifies over strictly increasing
$\theta \in \Theta_{\mathrm{strict}}$ and $\varphi \in \Phi$ on a pseudometric space),
`IsQRBThetaPhiContraction` fixes explicit control functions $(\theta, \varphi)$ with nondecreasing
$\theta$ on an arbitrary (possibly asymmetric) space `(X, η)`. -/
def IsQRBThetaPhiContraction {X : Type*} (s : ℝ) (η : X → X → ℝ) (T : X → X)
    (θ φ : ℝ → ℝ) : Prop :=
  FixedPoint.IsWeakThetaFunction θ ∧ FixedPoint.IsPhiFunction φ ∧
    ∀ x y : X, 0 < η (T x) (T y) → θ (s ^ 2 * η (T x) (T y)) ≤ φ (θ (η x y))

/-- Definitional unfolding of `PaperLib.QuasiRectBMetric.IsQRBThetaPhiContraction`. -/
lemma isQRBThetaPhiContraction_def (s : ℝ) (η : X → X → ℝ) (T : X → X) (θ φ : ℝ → ℝ) :
    IsQRBThetaPhiContraction s η T θ φ =
      (FixedPoint.IsWeakThetaFunction θ ∧ FixedPoint.IsPhiFunction φ ∧
        ∀ x y : X, 0 < η (T x) (T y) → θ (s ^ 2 * η (T x) (T y)) ≤ φ (θ (η x y))) := by rfl

/-- Unfolding characterization of `PaperLib.QuasiRectBMetric.IsQRBThetaPhiContraction`. -/
lemma isQRBThetaPhiContraction_iff :
    IsQRBThetaPhiContraction s η T θ φ ↔
      FixedPoint.IsWeakThetaFunction θ ∧ FixedPoint.IsPhiFunction φ ∧
        ∀ x y : X, 0 < η (T x) (T y) → θ (s ^ 2 * η (T x) (T y)) ≤ φ (θ (η x y)) := Iff.rfl

/-- Extract `PaperLib.FixedPoint.IsWeakThetaFunction θ` from a QRB-MS
$(\theta, \varphi)$-contraction. -/
lemma IsQRBThetaPhiContraction.isTheta (h : IsQRBThetaPhiContraction s η T θ φ) :
    FixedPoint.IsWeakThetaFunction θ :=
  h.1

/-- Extract `PaperLib.FixedPoint.IsPhiFunction φ` from a QRB-MS
$(\theta, \varphi)$-contraction. -/
lemma IsQRBThetaPhiContraction.isPhi (h : IsQRBThetaPhiContraction s η T θ φ) :
    FixedPoint.IsPhiFunction φ := h.2.1

/-- Compatibility alias for `PaperLib.QuasiRectBMetric.IsQRBThetaPhiContraction.isPhi`. -/
lemma IsQRBThetaPhiContraction.isZhengPhi (h : IsQRBThetaPhiContraction s η T θ φ) :
    FixedPoint.IsPhiFunction φ := h.isPhi

/-- Extract the contraction inequality from a QRB-MS $(\theta, \varphi)$-contraction. -/
lemma IsQRBThetaPhiContraction.contraction (h : IsQRBThetaPhiContraction s η T θ φ) {x y : X}
    (hxy : 0 < η (T x) (T y)) : θ (s ^ 2 * η (T x) (T y)) ≤ φ (θ (η x y)) :=
  h.2.2 x y hxy

/-- A QRB-MS $(\theta, \varphi)$-contraction with respect to $\eta$ is also a QRB-MS
$(\theta, \varphi)$-contraction with respect to the dual function $\eta^{\mathrm{op}}(x, y) =
\eta(y, x)$. -/
lemma IsQRBThetaPhiContraction.dual (h : IsQRBThetaPhiContraction s η T θ φ) :
    IsQRBThetaPhiContraction s (fun x y ↦ η y x) T θ φ :=
  ⟨h.isTheta, h.isPhi, fun _ _ hxy ↦ h.contraction hxy⟩

/-- Transparent compatibility alias for `PaperLib.QuasiRectBMetric.IsQRBThetaPhiContraction`.
Distinct from `PaperLib.FixedPoint.IsThetaPhiContraction` (which existentially quantifies over
strictly increasing $\theta \in \Theta_{\mathrm{strict}}$ and $\varphi \in \Phi$ on a pseudometric
space). -/
abbrev IsThetaPhiContraction {X : Type*} (s : ℝ) (η : X → X → ℝ) (T : X → X)
    (θ φ : ℝ → ℝ) : Prop :=
  IsQRBThetaPhiContraction s η T θ φ

/-- Definitional unfolding of `PaperLib.QuasiRectBMetric.IsThetaPhiContraction`. -/
lemma isThetaPhiContraction_def (s : ℝ) (η : X → X → ℝ) (T : X → X) (θ φ : ℝ → ℝ) :
    IsThetaPhiContraction s η T θ φ =
      (FixedPoint.IsWeakThetaFunction θ ∧ FixedPoint.IsPhiFunction φ ∧
        ∀ x y : X, 0 < η (T x) (T y) → θ (s ^ 2 * η (T x) (T y)) ≤ φ (θ (η x y))) := by rfl

/-- Unfolding characterization of `PaperLib.QuasiRectBMetric.IsThetaPhiContraction`. -/
lemma isThetaPhiContraction_iff :
    IsThetaPhiContraction s η T θ φ ↔
      FixedPoint.IsWeakThetaFunction θ ∧ FixedPoint.IsPhiFunction φ ∧
        ∀ x y : X, 0 < η (T x) (T y) → θ (s ^ 2 * η (T x) (T y)) ≤ φ (θ (η x y)) := Iff.rfl

/-- Extract `PaperLib.FixedPoint.IsWeakThetaFunction θ` from a $(\theta, \varphi)$-contraction. -/
lemma IsThetaPhiContraction.isTheta (h : IsThetaPhiContraction s η T θ φ) :
    FixedPoint.IsWeakThetaFunction θ :=
  IsQRBThetaPhiContraction.isTheta h

/-- Extract `PaperLib.FixedPoint.IsPhiFunction φ` from a $(\theta, \varphi)$-contraction. -/
lemma IsThetaPhiContraction.isZhengPhi (h : IsThetaPhiContraction s η T θ φ) :
    FixedPoint.IsPhiFunction φ := IsQRBThetaPhiContraction.isZhengPhi h

/-- Extract the contraction inequality from a $(\theta, \varphi)$-contraction. -/
lemma IsThetaPhiContraction.contraction (h : IsThetaPhiContraction s η T θ φ) {x y : X}
    (hxy : 0 < η (T x) (T y)) : θ (s ^ 2 * η (T x) (T y)) ≤ φ (θ (η x y)) :=
  IsQRBThetaPhiContraction.contraction h hxy

/-- A $(\theta, \varphi)$-contraction with respect to $\eta$ is also a
$(\theta, \varphi)$-contraction with respect to the dual function $\eta^{\mathrm{op}}(x, y) =
\eta(y, x)$. -/
lemma IsThetaPhiContraction.dual (h : IsThetaPhiContraction s η T θ φ) :
    IsThetaPhiContraction s (fun x y ↦ η y x) T θ φ :=
  IsQRBThetaPhiContraction.dual h

/-- A self-mapping $T : X \to X$ is a *$\theta$-contraction* with exponent $r \in (0, 1)$ and
constant $s$ if $\theta \in \Theta_{\mathrm{weak}}$, $0 < r < 1$, and
$\theta(s^2 \eta(Tx, Ty)) \le (\theta(\eta(x, y)))^r$ whenever $\eta(Tx, Ty) > 0$. -/
def IsThetaContraction {X : Type*} (s : ℝ) (η : X → X → ℝ) (T : X → X) (θ : ℝ → ℝ) (r : ℝ) :
    Prop :=
  FixedPoint.IsWeakThetaFunction θ ∧ 0 < r ∧ r < 1 ∧
    ∀ x y : X, 0 < η (T x) (T y) → θ (s ^ 2 * η (T x) (T y)) ≤ (θ (η x y)) ^ r

/-- Definitional unfolding of `PaperLib.QuasiRectBMetric.IsThetaContraction`. -/
lemma isThetaContraction_def (s : ℝ) (η : X → X → ℝ) (T : X → X) (θ : ℝ → ℝ) (r : ℝ) :
    IsThetaContraction s η T θ r =
      (FixedPoint.IsWeakThetaFunction θ ∧ 0 < r ∧ r < 1 ∧
        ∀ x y : X, 0 < η (T x) (T y) → θ (s ^ 2 * η (T x) (T y)) ≤ (θ (η x y)) ^ r) := by rfl

/-- Unfolding characterization of `PaperLib.QuasiRectBMetric.IsThetaContraction`. -/
lemma isThetaContraction_iff :
    IsThetaContraction s η T θ r ↔
      FixedPoint.IsWeakThetaFunction θ ∧ 0 < r ∧ r < 1 ∧
        ∀ x y : X, 0 < η (T x) (T y) → θ (s ^ 2 * η (T x) (T y)) ≤ (θ (η x y)) ^ r := Iff.rfl

/-- Extract `PaperLib.FixedPoint.IsWeakThetaFunction θ` from a $\theta$-contraction. -/
lemma IsThetaContraction.isTheta (h : IsThetaContraction s η T θ r) :
    FixedPoint.IsWeakThetaFunction θ := h.1

/-- Positivity of the exponent $r$ of a $\theta$-contraction. -/
lemma IsThetaContraction.r_pos (h : IsThetaContraction s η T θ r) : 0 < r := h.2.1

/-- Upper bound $r < 1$ on the exponent of a $\theta$-contraction. -/
lemma IsThetaContraction.r_lt_one (h : IsThetaContraction s η T θ r) : r < 1 := h.2.2.1

/-- Extract the power-contraction inequality from a $\theta$-contraction. -/
lemma IsThetaContraction.contraction (h : IsThetaContraction s η T θ r) {x y : X}
    (hxy : 0 < η (T x) (T y)) : θ (s ^ 2 * η (T x) (T y)) ≤ (θ (η x y)) ^ r :=
  h.2.2.2 x y hxy

/-- Every $\theta$-contraction with exponent $r \in (0, 1)$ is a QRB-MS
$(\theta, \varphi)$-contraction for the power map $\varphi(t) = t^r$. -/
theorem IsThetaContraction.isQRBThetaPhiContraction (h : IsThetaContraction s η T θ r) :
    IsQRBThetaPhiContraction s η T θ (fun t ↦ t ^ r) :=
  ⟨h.isTheta, FixedPoint.isPhiFunction_rpow h.r_pos h.r_lt_one, fun _ _ hxy ↦ h.contraction hxy⟩

/-- Compatibility alias for
`PaperLib.QuasiRectBMetric.IsThetaContraction.isQRBThetaPhiContraction`. -/
theorem IsThetaContraction.isThetaPhiContraction (h : IsThetaContraction s η T θ r) :
    IsThetaPhiContraction s η T θ (fun t ↦ t ^ r) :=
  h.isQRBThetaPhiContraction

/-- Duality invariance of $\theta$-contractions. -/
lemma IsThetaContraction.dual (h : IsThetaContraction s η T θ r) :
    IsThetaContraction s (fun x y ↦ η y x) T θ r :=
  ⟨h.isTheta, h.r_pos, h.r_lt_one, fun _ _ hxy ↦ h.contraction hxy⟩

end ContractionDefinitions

/-! ### Fixed-Point Theory in Complete Quasi-Rectangular $b$-Metric Spaces -/

section FixedPoint

variable {X : Type*} {s : ℝ} {η : X → X → ℝ} {T : X → X} {θ φ : ℝ → ℝ} {r : ℝ}

/-- Fixed points of a QRB-MS $(\theta, \varphi)$-contraction are unique. -/
theorem IsQRBThetaPhiContraction.eq_of_isFixedPt (h : IsQRBThetaPhiContraction s η T θ φ)
    (hη : IsQuasiRectBMetric s η) {a b : X}
    (ha : Function.IsFixedPt T a) (hb : Function.IsFixedPt T b) : a = b := by
  by_contra hne
  have hpos : 0 < η (T a) (T b) := by
    rw [ha.eq, hb.eq]
    exact hη.pos_of_ne hne
  have hs2 : 1 ≤ s ^ 2 := by nlinarith [hη.one_le]
  have hle : η a b ≤ s ^ 2 * η a b := le_mul_of_one_le_left (hη.pos_of_ne hne).le hs2
  have hineq := h.contraction hpos
  rw [ha.eq, hb.eq] at hineq
  have hlt := h.isPhi.apply_lt_self (h.isTheta.one_lt (hη.pos_of_ne hne))
  have hθ_le : θ (η a b) ≤ θ (s ^ 2 * η a b) := h.isTheta.le_of_le (hη.pos_of_ne hne) hle
  linarith

/-- Compatibility forwarder for
`PaperLib.QuasiRectBMetric.IsQRBThetaPhiContraction.eq_of_isFixedPt`. -/
theorem IsThetaPhiContraction.eq_of_isFixedPt (h : IsThetaPhiContraction s η T θ φ)
    (hη : IsQuasiRectBMetric s η) {a b : X}
    (ha : Function.IsFixedPt T a) (hb : Function.IsFixedPt T b) : a = b :=
  IsQRBThetaPhiContraction.eq_of_isFixedPt h hη ha hb

/-- The fixed-point set of a QRB-MS $(\theta, \varphi)$-contraction is a subsingleton. -/
lemma IsQRBThetaPhiContraction.fixedPoints_subsingleton (h : IsQRBThetaPhiContraction s η T θ φ)
    (hη : IsQuasiRectBMetric s η) : (Function.fixedPoints T).Subsingleton :=
  fun _ ha _ hb ↦ h.eq_of_isFixedPt hη ha hb

/-- Compatibility forwarder for
`PaperLib.QuasiRectBMetric.IsQRBThetaPhiContraction.fixedPoints_subsingleton`. -/
lemma IsThetaPhiContraction.fixedPoints_subsingleton (h : IsThetaPhiContraction s η T θ φ)
    (hη : IsQuasiRectBMetric s η) : (Function.fixedPoints T).Subsingleton :=
  IsQRBThetaPhiContraction.fixedPoints_subsingleton h hη

private lemma eventually_ne_of_injective {x : ℕ → X} (hinj : Function.Injective x) (a : X) :
    ∀ᶠ n in atTop, x n ≠ a := by
  by_cases hex : ∃ k, x k = a
  · rcases hex with ⟨k, rfl⟩
    exact eventually_atTop.mpr ⟨k + 1, fun n hn hnk ↦ by have := hinj hnk; omega⟩
  · push Not at hex
    exact Eventually.of_forall hex

private lemma orbit_step_lt_and_injective (h : IsQRBThetaPhiContraction s η T θ φ)
    (hη : IsQuasiRectBMetric s η) {x₀ : X}
    (hne : ∀ n : ℕ, (T^[n]) x₀ ≠ (T^[n + 1]) x₀) :
    (∀ n : ℕ, η ((T^[n + 1]) x₀) ((T^[n + 2]) x₀) < η ((T^[n]) x₀) ((T^[n + 1]) x₀)) ∧
      Function.Injective (fun n ↦ (T^[n]) x₀) := by
  let x : ℕ → X := fun n ↦ (T^[n]) x₀
  have hstep : ∀ n : ℕ, η (x (n + 1)) (x (n + 2)) < η (x n) (x (n + 1)) := by
    intro n
    have h01 : 0 < η (x n) (x (n + 1)) := hη.pos_of_ne (hne n)
    have h12 : 0 < η (x (n + 1)) (x (n + 2)) := hη.pos_of_ne (hne (n + 1))
    have h12' : 0 < η (T (x n)) (T (x (n + 1))) := by
      simpa only [x, ← Function.iterate_succ_apply'] using h12
    have hcon : θ (s ^ 2 * η (x (n + 1)) (x (n + 2))) ≤ φ (θ (η (x n) (x (n + 1)))) := by
      simpa only [x, ← Function.iterate_succ_apply'] using h.contraction h12'
    have hs2 : 1 ≤ s ^ 2 := by nlinarith [hη.one_le]
    have hle : η (x (n + 1)) (x (n + 2)) ≤ s ^ 2 * η (x (n + 1)) (x (n + 2)) :=
      le_mul_of_one_le_left h12.le hs2
    have hθ_le : θ (η (x (n + 1)) (x (n + 2))) ≤ θ (s ^ 2 * η (x (n + 1)) (x (n + 2))) :=
      h.isTheta.le_of_le h12 hle
    have hφ_lt : φ (θ (η (x n) (x (n + 1)))) < θ (η (x n) (x (n + 1))) :=
      h.isPhi.apply_lt_self (h.isTheta.one_lt h01)
    exact h.isTheta.lt_of_apply_lt h01 (lt_of_le_of_lt (hθ_le.trans hcon) hφ_lt)
  refine ⟨hstep, fun m n hmn ↦ ?_⟩
  have hanti : StrictAnti (fun k ↦ η (x k) (x (k + 1))) := strictAnti_nat_of_succ_lt hstep
  have hsucc : x (m + 1) = x (n + 1) := by
    dsimp only [x] at hmn ⊢
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hmn]
  have heq : η (x m) (x (m + 1)) = η (x n) (x (n + 1)) := by
    rw [show x m = x n from hmn, hsucc]
  exact hanti.injective heq

private lemma tendsto_zero_of_contraction_seq (h : IsQRBThetaPhiContraction s η T θ φ)
    (hη : IsQuasiRectBMetric s η) {a : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n)
    (ha_step : ∀ n, θ (s ^ 2 * a (n + 1)) ≤ φ (θ (a n))) :
    Tendsto a atTop (𝓝 0) := by
  have hs2 : 1 ≤ s ^ 2 := by nlinarith [hη.one_le]
  have hle_iter : ∀ n : ℕ, θ (a n) ≤ (φ^[n]) (θ (a 0)) := fun n ↦ by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply' φ]
      have ha1 : θ (a (k + 1)) ≤ θ (s ^ 2 * a (k + 1)) :=
        h.isTheta.le_of_le (ha_pos (k + 1)) (le_mul_of_one_le_left (ha_pos (k + 1)).le hs2)
      have hφ_le : φ (θ (a k)) ≤ φ ((φ^[k]) (θ (a 0))) :=
        h.isPhi.le_of_le (h.isTheta.one_lt (ha_pos k)).le ih
      exact (ha1.trans (ha_step k)).trans hφ_le
  have hlim_iter : Tendsto (fun n ↦ (φ^[n]) (θ (a 0))) atTop (𝓝 1) :=
    h.isPhi.tendsto_iterate (h.isTheta.one_lt (ha_pos 0))
  have hlim_theta : Tendsto (fun n ↦ θ (a n)) atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_iter
      (fun n ↦ (h.isTheta.one_lt (ha_pos n)).le) hle_iter
  exact h.isTheta.tendsto_zero_of_tendsto_one ha_pos hlim_theta

private lemma backwardCauchySeq_of_contraction (h : IsQRBThetaPhiContraction s η T θ φ)
    (hη : IsQuasiRectBMetric s η) {x₀ : X}
    (hinj : Function.Injective (fun n ↦ (T^[n]) x₀))
    (h01 : Tendsto (fun n ↦ η ((T^[n]) x₀) ((T^[n + 1]) x₀)) atTop (𝓝 0))
    (h10 : Tendsto (fun n ↦ η ((T^[n + 1]) x₀) ((T^[n]) x₀)) atTop (𝓝 0))
    (h20 : Tendsto (fun n ↦ η ((T^[n + 2]) x₀) ((T^[n]) x₀)) atTop (𝓝 0)) :
    BackwardCauchySeq η (fun n ↦ (T^[n]) x₀) := by
  let x : ℕ → X := fun n ↦ (T^[n]) x₀
  by_contra hnb
  rcases exists_backward_nonCauchy_subseq hη hinj h01 h10 h20 hnb with
    ⟨ε, hε, m, n, h_ord, _, _, _, _, h_ev⟩
  let δ : ℕ → ℝ := fun j ↦ ε / (2 * s * ((j : ℝ) + 1))
  have hδ_pos : ∀ j : ℕ, 0 < δ j := fun j ↦ by
    have hs : 0 < s := hη.pos
    positivity
  have hpick : ∀ j : ℕ, ∃ k : ℕ,
      η (x (m k)) (x (n k)) ≤ s * ε + δ j ∧
        ε / s - δ j ≤ η (x (m k + 1)) (x (n k + 1)) := fun j ↦ by
    rcases eventually_atTop.mp (h_ev (δ j) (hδ_pos j)) with ⟨K, hK⟩
    exact ⟨K, (hK K le_rfl).1, (hK K le_rfl).2.1⟩
  let k : ℕ → ℕ := fun j ↦ (hpick j).choose
  have hk_ub : ∀ j : ℕ, η (x (m (k j))) (x (n (k j))) ≤ s * ε + δ j := fun j ↦
    (hpick j).choose_spec.1
  have hk_lb : ∀ j : ℕ, ε / s - δ j ≤ η (x (m (k j) + 1)) (x (n (k j) + 1)) := fun j ↦
    (hpick j).choose_spec.2
  have hs_pos : 0 < s := hη.pos
  have hs2_pos : 0 < s ^ 2 := sq_pos_of_pos hs_pos
  have hsε_pos : 0 < s * ε := mul_pos hs_pos hε
  have hs2δ_le : ∀ j : ℕ, s ^ 2 * δ j ≤ s * ε / 2 := fun j ↦ by
    have hj : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
    have hmul : s ^ 2 * δ j = (s * ε / 2) / ((j : ℝ) + 1) := by
      dsimp only [δ]
      field_simp [hs_pos.ne']
    rw [hmul]
    exact div_le_self (by positivity) hj
  have hlo_pos : ∀ j : ℕ, 0 < s * ε - s ^ 2 * δ j := fun j ↦ by
    linarith [hs2δ_le j]
  have hineq : ∀ j : ℕ, θ (s * ε - s ^ 2 * δ j) ≤ φ (θ (s * ε + δ j)) := by
    intro j
    have hne_succ : m (k j) + 1 ≠ n (k j) + 1 := by
      have := (h_ord (k j)).2
      omega
    have hpos_succ : 0 < η (T (x (m (k j)))) (T (x (n (k j)))) := by
      have hne' : x (m (k j) + 1) ≠ x (n (k j) + 1) := hinj.ne hne_succ
      simpa only [x, ← Function.iterate_succ_apply'] using hη.pos_of_ne hne'
    have hpos_mn : 0 < η (x (m (k j))) (x (n (k j))) :=
      hη.pos_of_ne (hinj.ne (h_ord (k j)).2.ne')
    have h1 : s * ε - s ^ 2 * δ j ≤ s ^ 2 * η (x (m (k j) + 1)) (x (n (k j) + 1)) := by
      have hmul := mul_le_mul_of_nonneg_left (hk_lb j) hs2_pos.le
      have heq : s ^ 2 * (ε / s - δ j) = s * ε - s ^ 2 * δ j := by
        field_simp [hs_pos.ne']
      linarith
    have hθ1 : θ (s * ε - s ^ 2 * δ j) ≤
        θ (s ^ 2 * η (T (x (m (k j)))) (T (x (n (k j))))) := by
      have h1' : s * ε - s ^ 2 * δ j ≤ s ^ 2 * η (T (x (m (k j)))) (T (x (n (k j)))) := by
        simpa only [x, ← Function.iterate_succ_apply'] using h1
      exact h.isTheta.le_of_le (hlo_pos j) h1'
    have hcon := h.contraction hpos_succ
    have hθ2 : θ (η (x (m (k j))) (x (n (k j)))) ≤ θ (s * ε + δ j) :=
      h.isTheta.le_of_le hpos_mn (hk_ub j)
    have hφ2 : φ (θ (η (x (m (k j))) (x (n (k j))))) ≤ φ (θ (s * ε + δ j)) :=
      h.isPhi.le_of_le (h.isTheta.one_lt hpos_mn).le hθ2
    exact (hθ1.trans hcon).trans hφ2
  have hδ_lim : Tendsto δ atTop (𝓝 0) := by
    have hinv : Tendsto (fun j : ℕ ↦ 1 / ((j : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have heq : δ = fun j : ℕ ↦ (ε / (2 * s)) * (1 / ((j : ℝ) + 1)) := by
      funext j
      dsimp only [δ]
      field_simp
    rw [heq]
    simpa only [mul_zero] using tendsto_const_nhds.mul hinv
  have hlo_lim : Tendsto (fun j ↦ s * ε - s ^ 2 * δ j) atTop (𝓝 (s * ε)) := by
    simpa only [mul_zero, sub_zero] using tendsto_const_nhds.sub (tendsto_const_nhds.mul hδ_lim)
  have hhi_lim : Tendsto (fun j ↦ s * ε + δ j) atTop (𝓝 (s * ε)) := by
    simpa only [add_zero] using tendsto_const_nhds.add hδ_lim
  have hθ_lo : Tendsto (fun j ↦ θ (s * ε - s ^ 2 * δ j)) atTop (𝓝 (θ (s * ε))) :=
    (h.isTheta.continuousAt hsε_pos).tendsto.comp hlo_lim
  have hφ_hi : Tendsto (fun j ↦ φ (θ (s * ε + δ j))) atTop (𝓝 (φ (θ (s * ε)))) :=
    ((h.isPhi.continuousAt_of_one_lt (h.isTheta.one_lt hsε_pos)).tendsto.comp
      ((h.isTheta.continuousAt hsε_pos).tendsto.comp hhi_lim))
  have hlim_le : θ (s * ε) ≤ φ (θ (s * ε)) := le_of_tendsto_of_tendsto hθ_lo hφ_hi
    (Eventually.of_forall hineq)
  exact not_lt_of_ge hlim_le (h.isPhi.apply_lt_self (h.isTheta.one_lt hsε_pos))

private lemma exists_isFixedPt_and_convergesTo_iterate (h : IsQRBThetaPhiContraction s η T θ φ)
    (hη : IsQuasiRectBMetric s η) (hc : IsComplete η) (x₀ : X) :
    ∃ z : X, Function.IsFixedPt T z ∧ ConvergesTo η (fun n ↦ (T^[n]) x₀) z := by
  let x : ℕ → X := fun n ↦ (T^[n]) x₀
  by_cases hterm : ∃ n : ℕ, x n = x (n + 1)
  · rcases hterm with ⟨n, hn⟩
    have hfp : Function.IsFixedPt T (x n) := by
      change T (x n) = x n
      simpa only [x, ← Function.iterate_succ_apply'] using hn.symm
    have hconst : ∀ m ≥ n, x m = x n := by
      intro m hm
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
      induction k with
      | zero => simp
      | succ j ih =>
        rw [← add_assoc]
        dsimp only [x]
        rw [Function.iterate_succ_apply']
        exact (congrArg T (ih (Nat.le_add_right n j))).trans hfp.eq
    refine ⟨x n, hfp, hη.convergesTo_of_eventually_eq (eventually_atTop.mpr ⟨n, hconst⟩)⟩
  · push Not at hterm
    have ⟨_, hinj⟩ := orbit_step_lt_and_injective h hη hterm
    have hdir : ∀ i j : ℕ, i ≠ j →
        Tendsto (fun n ↦ η (x (n + i)) (x (n + j))) atTop (𝓝 0) :=
      fun i j hij ↦ tendsto_zero_of_contraction_seq h hη
        (fun n ↦ hη.pos_of_ne (hinj.ne (by omega))) fun n ↦ by
          rw [show n + 1 + i = (n + i) + 1 by omega, show n + 1 + j = (n + j) + 1 by omega]
          have hpos' : 0 < η (T (x (n + i))) (T (x (n + j))) := by
            simpa only [x, ← Function.iterate_succ_apply'] using
              hη.pos_of_ne (hinj.ne (by omega))
          simpa only [x, ← Function.iterate_succ_apply'] using h.contraction hpos'
    have h01 := hdir 0 1 (by omega)
    have h10 := hdir 1 0 (by omega)
    have h02 := hdir 0 2 (by omega)
    have h20 := hdir 2 0 (by omega)
    have hbc : BackwardCauchySeq η x :=
      backwardCauchySeq_of_contraction h hη hinj h01 h10 h20
    have hfc : ForwardCauchySeq η x :=
      backwardCauchySeq_of_contraction h.dual hη.dual hinj h10 h01 h02
    rcases hc x (isCauchySeq_iff_forward_and_backward.mpr ⟨hfc, hbc⟩) with ⟨z, hz⟩
    refine ⟨z, ?_, hz⟩
    change T z = z
    by_contra hne
    have hne' : z ≠ T z := Ne.symm hne
    have hpos_zTz : 0 < η z (T z) := hη.pos_of_ne hne'
    have hs2 : 1 ≤ s ^ 2 := by nlinarith [hη.one_le]
    have hev_bd : ∀ᶠ n in atTop,
        η z (T z) ≤ s * (η z (x (n + 1)) + η (x (n + 1)) (x (n + 2)) + η (x (n + 1)) z) := by
      rcases eventually_atTop.mp (eventually_ne_of_injective hinj z) with ⟨N₁, hN₁⟩
      rcases eventually_atTop.mp (eventually_ne_of_injective hinj (T z)) with ⟨N₂, hN₂⟩
      refine eventually_atTop.mpr ⟨max N₁ N₂, fun n hn ↦ ?_⟩
      have hn1 : N₁ ≤ n + 1 := (le_max_left N₁ N₂).trans (hn.trans (Nat.le_succ n))
      have hn2 : N₁ ≤ n + 2 := hn1.trans (Nat.le_succ (n + 1))
      have hm1 : N₂ ≤ n + 1 := (le_max_right N₁ N₂).trans (hn.trans (Nat.le_succ n))
      have hm2 : N₂ ≤ n + 2 := hm1.trans (Nat.le_succ (n + 1))
      have hn1z : x (n + 1) ≠ z := hN₁ (n + 1) hn1
      have hn2z : x (n + 2) ≠ z := hN₁ (n + 2) hn2
      have hn1Tz : x (n + 1) ≠ T z := hN₂ (n + 1) hm1
      have hn2Tz : x (n + 2) ≠ T z := hN₂ (n + 2) hm2
      have h12 : x (n + 1) ≠ x (n + 2) := hinj.ne (by omega)
      have hrect := hη.rect hn1z hn1Tz hn2z hn2Tz h12
      have hpos_2Tz : 0 < η (T (x (n + 1))) (T z) := by
        simpa only [x, ← Function.iterate_succ_apply'] using hη.pos_of_ne hn2Tz
      have hpos_1z : 0 < η (x (n + 1)) z := hη.pos_of_ne hn1z
      have hcon := h.contraction hpos_2Tz
      have hlt_θ : θ (s ^ 2 * η (x (n + 2)) (T z)) < θ (η (x (n + 1)) z) := by
        have hcon' : θ (s ^ 2 * η (x (n + 2)) (T z)) ≤ φ (θ (η (x (n + 1)) z)) := by
          simpa only [x, ← Function.iterate_succ_apply'] using hcon
        exact hcon'.trans_lt (h.isPhi.apply_lt_self (h.isTheta.one_lt hpos_1z))
      have hlt_s2 : s ^ 2 * η (x (n + 2)) (T z) < η (x (n + 1)) z :=
        h.isTheta.lt_of_apply_lt hpos_1z hlt_θ
      have h2Tz_lt : η (x (n + 2)) (T z) < η (x (n + 1)) z :=
        (le_mul_of_one_le_left (hη.nonneg _ _) hs2).trans_lt hlt_s2
      have hsum : η z (x (n + 1)) + η (x (n + 1)) (x (n + 2)) + η (x (n + 2)) (T z) ≤
          η z (x (n + 1)) + η (x (n + 1)) (x (n + 2)) + η (x (n + 1)) z := by linarith
      exact hrect.trans (mul_le_mul_of_nonneg_left hsum hη.s_nonneg)
    have hrhs_lim : Tendsto
        (fun n ↦ s * (η z (x (n + 1)) + η (x (n + 1)) (x (n + 2)) + η (x (n + 1)) z))
        atTop (𝓝 0) := by
      have hsum_lim : Tendsto
          (fun n ↦ η z (x (n + 1)) + η (x (n + 1)) (x (n + 2)) + η (x (n + 1)) z)
          atTop (𝓝 (0 + 0 + 0)) :=
        ((hz.1.shift 1).add (h01.comp (tendsto_add_atTop_nat 1))).add (hz.2.shift 1)
      simpa only [add_zero, mul_zero] using tendsto_const_nhds.mul hsum_lim
    have hzTz_le : η z (T z) ≤ 0 := ge_of_tendsto hrhs_lim hev_bd
    linarith

/-- **QRB-MS $(\theta, \varphi)$-Contraction Theorem**: every QRB-MS
$(\theta, \varphi)$-contraction on a nonempty complete quasi-rectangular $b$-metric space admits a
unique fixed point. -/
theorem IsQRBThetaPhiContraction.existsUnique_fixedPt [Nonempty X]
    (h : IsQRBThetaPhiContraction s η T θ φ) (hη : IsQuasiRectBMetric s η) (hc : IsComplete η) :
    ∃! z : X, Function.IsFixedPt T z := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨z, hz_fp, _⟩ := exists_isFixedPt_and_convergesTo_iterate h hη hc x₀
  exact ⟨z, hz_fp, fun w hw ↦ h.eq_of_isFixedPt hη hw hz_fp⟩

/-- Compatibility forwarder for
`PaperLib.QuasiRectBMetric.IsQRBThetaPhiContraction.existsUnique_fixedPt`. -/
theorem IsThetaPhiContraction.existsUnique_fixedPt [Nonempty X]
    (h : IsThetaPhiContraction s η T θ φ) (hη : IsQuasiRectBMetric s η) (hc : IsComplete η) :
    ∃! z : X, Function.IsFixedPt T z :=
  IsQRBThetaPhiContraction.existsUnique_fixedPt h hη hc

/-- Specialization of `IsQRBThetaPhiContraction.existsUnique_fixedPt` to bicomplete QRB-MS. -/
theorem IsQRBThetaPhiContraction.existsUnique_fixedPt_of_isBicomplete [Nonempty X]
    (h : IsQRBThetaPhiContraction s η T θ φ) (hη : IsQuasiRectBMetric s η)
    (hbi : IsBicomplete η) : ∃! z : X, Function.IsFixedPt T z :=
  h.existsUnique_fixedPt hη (hη.isComplete_of_isBicomplete hbi)

/-- Compatibility forwarder for
`PaperLib.QuasiRectBMetric.IsQRBThetaPhiContraction.existsUnique_fixedPt_of_isBicomplete`. -/
theorem IsThetaPhiContraction.existsUnique_fixedPt_of_isBicomplete [Nonempty X]
    (h : IsThetaPhiContraction s η T θ φ) (hη : IsQuasiRectBMetric s η) (hbi : IsBicomplete η) :
    ∃! z : X, Function.IsFixedPt T z :=
  IsQRBThetaPhiContraction.existsUnique_fixedPt_of_isBicomplete h hη hbi

/-- Distinguished unique fixed point of a QRB-MS $(\theta, \varphi)$-contraction. -/
noncomputable def IsQRBThetaPhiContraction.fixedPoint [Nonempty X]
    (h : IsQRBThetaPhiContraction s η T θ φ) (hη : IsQuasiRectBMetric s η) (hc : IsComplete η) :
    X :=
  (h.existsUnique_fixedPt hη hc).choose

/-- Compatibility forwarder for `PaperLib.QuasiRectBMetric.IsQRBThetaPhiContraction.fixedPoint`. -/
noncomputable def IsThetaPhiContraction.fixedPoint [Nonempty X]
    (h : IsThetaPhiContraction s η T θ φ) (hη : IsQuasiRectBMetric s η) (hc : IsComplete η) :
    X :=
  IsQRBThetaPhiContraction.fixedPoint h hη hc

/-- Definitional unfolding of `IsQRBThetaPhiContraction.fixedPoint`. -/
lemma IsQRBThetaPhiContraction.fixedPoint_def [Nonempty X]
    (h : IsQRBThetaPhiContraction s η T θ φ) (hη : IsQuasiRectBMetric s η) (hc : IsComplete η) :
    h.fixedPoint hη hc = (h.existsUnique_fixedPt hη hc).choose := by rfl

/-- Definitional unfolding of `IsThetaPhiContraction.fixedPoint`. -/
lemma IsThetaPhiContraction.fixedPoint_def [Nonempty X] (h : IsThetaPhiContraction s η T θ φ)
    (hη : IsQuasiRectBMetric s η) (hc : IsComplete η) :
    h.fixedPoint hη hc = (h.existsUnique_fixedPt hη hc).choose := by rfl

/-- `IsQRBThetaPhiContraction.fixedPoint` is a fixed point of $T$. -/
theorem IsQRBThetaPhiContraction.isFixedPt_fixedPoint [Nonempty X]
    (h : IsQRBThetaPhiContraction s η T θ φ) (hη : IsQuasiRectBMetric s η) (hc : IsComplete η) :
    Function.IsFixedPt T (h.fixedPoint hη hc) :=
  (h.existsUnique_fixedPt hη hc).choose_spec.1

/-- `IsThetaPhiContraction.fixedPoint` is a fixed point of $T$. -/
theorem IsThetaPhiContraction.isFixedPt_fixedPoint [Nonempty X]
    (h : IsThetaPhiContraction s η T θ φ) (hη : IsQuasiRectBMetric s η) (hc : IsComplete η) :
    Function.IsFixedPt T (h.fixedPoint hη hc) :=
  IsQRBThetaPhiContraction.isFixedPt_fixedPoint h hη hc

/-- Uniqueness characterization of `IsQRBThetaPhiContraction.fixedPoint`. -/
theorem IsQRBThetaPhiContraction.eq_fixedPoint_of_isFixedPt [Nonempty X]
    (h : IsQRBThetaPhiContraction s η T θ φ) (hη : IsQuasiRectBMetric s η) (hc : IsComplete η)
    {q : X} (hq : Function.IsFixedPt T q) : q = h.fixedPoint hη hc :=
  (h.existsUnique_fixedPt hη hc).choose_spec.2 q hq

/-- Uniqueness characterization of `IsThetaPhiContraction.fixedPoint`. -/
theorem IsThetaPhiContraction.eq_fixedPoint_of_isFixedPt [Nonempty X]
    (h : IsThetaPhiContraction s η T θ φ) (hη : IsQuasiRectBMetric s η) (hc : IsComplete η)
    {q : X} (hq : Function.IsFixedPt T q) : q = h.fixedPoint hη hc :=
  IsQRBThetaPhiContraction.eq_fixedPoint_of_isFixedPt h hη hc hq

/-- Every Picard orbit $n \mapsto T^{[n]}(x_0)$ of a QRB-MS $(\theta, \varphi)$-contraction
converges bidirectionally to `IsQRBThetaPhiContraction.fixedPoint`. -/
theorem IsQRBThetaPhiContraction.tendsto_iterate [Nonempty X]
    (h : IsQRBThetaPhiContraction s η T θ φ) (hη : IsQuasiRectBMetric s η) (hc : IsComplete η)
    (x₀ : X) : ConvergesTo η (fun n ↦ (T^[n]) x₀) (h.fixedPoint hη hc) := by
  obtain ⟨z, hz_fp, hz_conv⟩ := exists_isFixedPt_and_convergesTo_iterate h hη hc x₀
  rwa [← h.eq_fixedPoint_of_isFixedPt hη hc hz_fp]

/-- Every Picard orbit $n \mapsto T^{[n]}(x_0)$ of a QRB-MS $(\theta, \varphi)$-contraction
converges bidirectionally to `IsThetaPhiContraction.fixedPoint`. -/
theorem IsThetaPhiContraction.tendsto_iterate [Nonempty X]
    (h : IsThetaPhiContraction s η T θ φ) (hη : IsQuasiRectBMetric s η) (hc : IsComplete η)
    (x₀ : X) : ConvergesTo η (fun n ↦ (T^[n]) x₀) (h.fixedPoint hη hc) :=
  IsQRBThetaPhiContraction.tendsto_iterate h hη hc x₀

/-- Fixed points of a QRB-MS $\theta$-contraction are unique. -/
theorem IsThetaContraction.eq_of_isFixedPt (h : IsThetaContraction s η T θ r)
    (hη : IsQuasiRectBMetric s η) {a b : X}
    (ha : Function.IsFixedPt T a) (hb : Function.IsFixedPt T b) : a = b :=
  h.isQRBThetaPhiContraction.eq_of_isFixedPt hη ha hb

/-- The fixed-point set of a QRB-MS $\theta$-contraction is a subsingleton. -/
lemma IsThetaContraction.fixedPoints_subsingleton (h : IsThetaContraction s η T θ r)
    (hη : IsQuasiRectBMetric s η) : (Function.fixedPoints T).Subsingleton :=
  h.isQRBThetaPhiContraction.fixedPoints_subsingleton hη

/-- Every $\theta$-contraction on a nonempty complete QRB-MS admits a unique fixed point. -/
theorem IsThetaContraction.existsUnique_fixedPt [Nonempty X] (h : IsThetaContraction s η T θ r)
    (hη : IsQuasiRectBMetric s η) (hc : IsComplete η) :
    ∃! z : X, Function.IsFixedPt T z :=
  h.isQRBThetaPhiContraction.existsUnique_fixedPt hη hc

/-- Distinguished unique fixed point of a QRB-MS $\theta$-contraction. -/
noncomputable def IsThetaContraction.fixedPoint [Nonempty X] (h : IsThetaContraction s η T θ r)
    (hη : IsQuasiRectBMetric s η) (hc : IsComplete η) : X :=
  (h.existsUnique_fixedPt hη hc).choose

/-- Definitional unfolding of `IsThetaContraction.fixedPoint`. -/
lemma IsThetaContraction.fixedPoint_def [Nonempty X] (h : IsThetaContraction s η T θ r)
    (hη : IsQuasiRectBMetric s η) (hc : IsComplete η) :
    h.fixedPoint hη hc = (h.existsUnique_fixedPt hη hc).choose := by rfl

/-- `IsThetaContraction.fixedPoint` is a fixed point of $T$. -/
theorem IsThetaContraction.isFixedPt_fixedPoint [Nonempty X] (h : IsThetaContraction s η T θ r)
    (hη : IsQuasiRectBMetric s η) (hc : IsComplete η) :
    Function.IsFixedPt T (h.fixedPoint hη hc) :=
  (h.existsUnique_fixedPt hη hc).choose_spec.1

/-- Uniqueness characterization of `IsThetaContraction.fixedPoint`. -/
theorem IsThetaContraction.eq_fixedPoint_of_isFixedPt [Nonempty X]
    (h : IsThetaContraction s η T θ r) (hη : IsQuasiRectBMetric s η) (hc : IsComplete η)
    {q : X} (hq : Function.IsFixedPt T q) : q = h.fixedPoint hη hc :=
  (h.existsUnique_fixedPt hη hc).choose_spec.2 q hq

/-- Every Picard orbit $n \mapsto T^{[n]}(x_0)$ of a QRB-MS $\theta$-contraction converges
bidirectionally to `IsThetaContraction.fixedPoint`. -/
theorem IsThetaContraction.tendsto_iterate [Nonempty X] (h : IsThetaContraction s η T θ r)
    (hη : IsQuasiRectBMetric s η) (hc : IsComplete η) (x₀ : X) :
    ConvergesTo η (fun n ↦ (T^[n]) x₀) (h.fixedPoint hη hc) := by
  obtain ⟨z, hz_fp, hz_conv⟩ :=
    exists_isFixedPt_and_convergesTo_iterate h.isQRBThetaPhiContraction hη hc x₀
  rwa [← h.eq_fixedPoint_of_isFixedPt hη hc hz_fp]

/-- Every linear contraction $s^2 \eta(Tx, Ty) \le k\,\eta(x, y)$ with $0 < k < 1$ is an
`IsThetaContraction` for $\theta = \exp$ and exponent $r = k$. -/
theorem isThetaContraction_exp_of_mul_le {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (hlin : ∀ x y : X, 0 < η (T x) (T y) → s ^ 2 * η (T x) (T y) ≤ k * η x y) :
    IsThetaContraction s η T Real.exp k := by
  refine ⟨FixedPoint.isWeakThetaFunction_exp, hk0, hk1, fun x y hxy ↦ ?_⟩
  have hrhs : (Real.exp (η x y)) ^ k = Real.exp (k * η x y) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm]
  rw [hrhs]
  exact Real.exp_le_exp.mpr (hlin x y hxy)

/-- Linear contraction principle in a nonempty complete QRB-MS: if $0 \le k < 1$ and
$s^2 \eta(Tx, Ty) \le k\,\eta(x, y)$ whenever $\eta(Tx, Ty) > 0$, then $T$ admits a unique fixed
point. -/
theorem existsUnique_fixedPt_of_mul_le [Nonempty X] (hη : IsQuasiRectBMetric s η)
    (hc : IsComplete η) {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hlin : ∀ x y : X, 0 < η (T x) (T y) → s ^ 2 * η (T x) (T y) ≤ k * η x y) :
    ∃! z : X, Function.IsFixedPt T z := by
  rcases eq_or_lt_of_le hk0 with rfl | hk0_pos
  · have hconst : ∀ x y : X, T x = T y := by
      intro x y
      by_contra hne
      have hpos : 0 < η (T x) (T y) := hη.pos_of_ne hne
      have hle := hlin x y hpos
      have hs2_pos : 0 < s ^ 2 := sq_pos_of_pos hη.pos
      have hmul : 0 < s ^ 2 * η (T x) (T y) := mul_pos hs2_pos hpos
      linarith
    obtain ⟨x₀⟩ := ‹Nonempty X›
    refine ⟨T x₀, hconst (T x₀) x₀, fun w hw ↦ ?_⟩
    rw [← hw.eq]
    exact hconst w x₀
  · exact (isThetaContraction_exp_of_mul_le hk0_pos hk1 hlin).existsUnique_fixedPt hη hc

/-- Every Picard orbit of a linear contraction ($0 \le k < 1$) on a nonempty complete QRB-MS
converges bidirectionally to the unique fixed point. -/
theorem convergesTo_iterate_of_mul_le [Nonempty X] (hη : IsQuasiRectBMetric s η)
    (hc : IsComplete η) {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hlin : ∀ x y : X, 0 < η (T x) (T y) → s ^ 2 * η (T x) (T y) ≤ k * η x y) (x₀ : X) :
    ConvergesTo η (fun n ↦ (T^[n]) x₀)
      (existsUnique_fixedPt_of_mul_le hη hc hk0 hk1 hlin).choose := by
  let z := (existsUnique_fixedPt_of_mul_le hη hc hk0 hk1 hlin).choose
  have hz_fp : Function.IsFixedPt T z :=
    (existsUnique_fixedPt_of_mul_le hη hc hk0 hk1 hlin).choose_spec.1
  rcases eq_or_lt_of_le hk0 with rfl | hk0_pos
  · have hconst : ∀ x y : X, T x = T y := by
      intro x y
      by_contra hne
      have hpos : 0 < η (T x) (T y) := hη.pos_of_ne hne
      have hle := hlin x y hpos
      have hmul : 0 < s ^ 2 * η (T x) (T y) := mul_pos (sq_pos_of_pos hη.pos) hpos
      linarith
    have hev : ∀ᶠ n in atTop, (T^[n]) x₀ = z := by
      refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [add_comm, Function.iterate_succ_apply']
      exact (hconst ((T^[m]) x₀) z).trans hz_fp.eq
    exact hη.convergesTo_of_eventually_eq hev
  · have hcon := isThetaContraction_exp_of_mul_le hk0_pos hk1 hlin
    have heq : z = hcon.fixedPoint hη hc :=
      hcon.eq_fixedPoint_of_isFixedPt hη hc hz_fp
    change ConvergesTo η (fun n ↦ (T^[n]) x₀) z
    rw [heq]
    exact hcon.tendsto_iterate hη hc x₀

end FixedPoint

/-! ### Concrete Examples in Quasi-Rectangular $b$-Metric Spaces -/

section Witnesses

/-- Contraction map on `(Bool ⊕ ℕ, nonHausdorffAsymDist)` sending `Sum.inr 0` to `Sum.inr 100`
and all other points to `Sum.inl false`. -/
def nhAsymWitnessMap : (Bool ⊕ ℕ) → (Bool ⊕ ℕ)
  | Sum.inr 0 => Sum.inr 100
  | _ => Sum.inl false

/-- Definitional unfolding of `PaperLib.QuasiRectBMetric.nhAsymWitnessMap`. -/
lemma nhAsymWitnessMap_def (x : Bool ⊕ ℕ) :
    nhAsymWitnessMap x =
      match x with
      | Sum.inr 0 => Sum.inr 100
      | _ => Sum.inl false := by
  rcases x with b | (_ | n) <;> rfl

/-- Evaluation of `nhAsymWitnessMap` at `Sum.inr 0`. -/
@[simp, grind =]
lemma nhAsymWitnessMap_inr_zero : nhAsymWitnessMap (Sum.inr 0) = Sum.inr 100 := by rfl

/-- Evaluation of `nhAsymWitnessMap` at `Sum.inl b`. -/
@[simp, grind =]
lemma nhAsymWitnessMap_inl (b : Bool) : nhAsymWitnessMap (Sum.inl b) = Sum.inl false := by rfl

/-- Evaluation of `nhAsymWitnessMap` at `Sum.inr (n + 1)`. -/
@[simp, grind =]
lemma nhAsymWitnessMap_inr_succ (n : ℕ) :
    nhAsymWitnessMap (Sum.inr (n + 1)) = Sum.inl false := by rfl

/-- `nhAsymWitnessMap` is a $\theta$-contraction on `(Bool ⊕ ℕ, nonHausdorffAsymDist)` with
$s = 2$, $\theta = \exp$, and $r = 1 / 2$. -/
theorem isThetaContraction_nhAsymWitnessMap :
    IsThetaContraction 2 nonHausdorffAsymDist nhAsymWitnessMap Real.exp (1 / 2) := by
  refine isThetaContraction_exp_of_mul_le (by norm_num) (by norm_num) fun x y hpos ↦ ?_
  rcases x with b₁ | (_ | m) <;> rcases y with b₂ | (_ | n) <;>
    simp only [nhAsymWitnessMap_inl, nhAsymWitnessMap_inr_zero, nhAsymWitnessMap_inr_succ,
      nonHausdorffAsymDist_self, lt_self_iff_false] at hpos ⊢ <;>
    norm_num [nonHausdorffAsymDist_def]

/-- `nhAsymWitnessMap` is a $(\theta, \varphi)$-contraction on `(Bool ⊕ ℕ, nonHausdorffAsymDist)`
with $s = 2$, $\theta = \exp$, and $\varphi(t) = t^{1 / 2}$. -/
theorem isThetaPhiContraction_nhAsymWitnessMap :
    IsThetaPhiContraction 2 nonHausdorffAsymDist nhAsymWitnessMap
      Real.exp (fun t ↦ t ^ (1 / 2 : ℝ)) :=
  isThetaContraction_nhAsymWitnessMap.isThetaPhiContraction

/-- The unique fixed point of `nhAsymWitnessMap` on `(Bool ⊕ ℕ, nonHausdorffAsymDist)` is
`Sum.inl false`. -/
theorem fixedPoint_nhAsymWitnessMap_eq_inl_false :
    isThetaContraction_nhAsymWitnessMap.fixedPoint
      isQuasiRectBMetric_nonHausdorffAsymDist isComplete_nonHausdorffAsymDist =
        Sum.inl false := by
  symm
  refine isThetaContraction_nhAsymWitnessMap.eq_fixedPoint_of_isFixedPt
    isQuasiRectBMetric_nonHausdorffAsymDist isComplete_nonHausdorffAsymDist ?_
  rfl

/-- Asymmetric squared-difference quasi-distance on $[1, 2] \subseteq \mathbb{R}$:
$(x - y)^2$ when $y \le x$ and $\frac{1}{2}(y - x)^2$ when $x < y$. -/
noncomputable def asymIntervalDist (x y : Set.Icc (1 : ℝ) 2) : ℝ :=
  if (y : ℝ) ≤ x then ((x : ℝ) - y) ^ 2 else (1 / 2) * ((y : ℝ) - x) ^ 2

/-- Definitional unfolding of `PaperLib.QuasiRectBMetric.asymIntervalDist`. -/
lemma asymIntervalDist_def (x y : Set.Icc (1 : ℝ) 2) :
    asymIntervalDist x y =
      if (y : ℝ) ≤ x then ((x : ℝ) - y) ^ 2 else (1 / 2) * ((y : ℝ) - x) ^ 2 := by rfl

/-- Pointwise evaluation formula for `PaperLib.QuasiRectBMetric.asymIntervalDist`. -/
@[grind =]
lemma asymIntervalDist_apply (x y : Set.Icc (1 : ℝ) 2) :
    asymIntervalDist x y =
      if (y : ℝ) ≤ x then ((x : ℝ) - y) ^ 2 else (1 / 2) * ((y : ℝ) - x) ^ 2 := by rfl

/-- Self-distance vanishes for `asymIntervalDist`. -/
@[grind =]
lemma asymIntervalDist_self (x : Set.Icc (1 : ℝ) 2) : asymIntervalDist x x = 0 := by
  simp [asymIntervalDist_apply]

private noncomputable def asymStepFn (t : ℝ) : ℝ := if t ≤ 0 then t ^ 2 else (1 / 2) * t ^ 2

private lemma asymStepFn_half_sq_le (t : ℝ) : (1 / 2) * t ^ 2 ≤ asymStepFn t := by
  dsimp only [asymStepFn]
  split_ifs <;> nlinarith [sq_nonneg t]

private lemma asymStepFn_nonneg (t : ℝ) : 0 ≤ asymStepFn t :=
  (by positivity : 0 ≤ (1 / 2 : ℝ) * t ^ 2).trans (asymStepFn_half_sq_le t)

private lemma asymStepFn_le_sq (t : ℝ) : asymStepFn t ≤ t ^ 2 := by
  dsimp only [asymStepFn]
  split_ifs <;> nlinarith [sq_nonneg t]

private lemma asymIntervalDist_eq_stepFn (x y : Set.Icc (1 : ℝ) 2) :
    asymIntervalDist x y = asymStepFn ((y : ℝ) - x) := by
  dsimp only [asymIntervalDist, asymStepFn]
  split_ifs with h₁ h₂ h₂
  · ring
  · linarith
  · linarith
  · rfl

private lemma asymStepFn_add3_le_aux {a b c : ℝ} (hsum : a + b + c ≤ 0) (ha : 0 < a) :
    (a + b + c) ^ 2 ≤ 3 * (asymStepFn a + asymStepFn b + asymStepFn c) := by
  have ha0 := asymStepFn_nonneg a
  have hb0 := asymStepFn_nonneg b
  have hc0 := asymStepFn_nonneg c
  by_cases hb : 0 < b
  · have hc : c ≤ 0 := by linarith
    have hc_eq : asymStepFn c = c ^ 2 := by simp [asymStepFn, hc]
    have hsq : (a + b + c) ^ 2 ≤ c ^ 2 := by nlinarith
    nlinarith
  · push Not at hb
    by_cases hc : 0 < c
    · have hb_eq : asymStepFn b = b ^ 2 := by simp [asymStepFn, hb]
      have hsq : (a + b + c) ^ 2 ≤ b ^ 2 := by nlinarith
      nlinarith
    · push Not at hc
      have hb_eq : asymStepFn b = b ^ 2 := by simp [asymStepFn, hb]
      have hc_eq : asymStepFn c = c ^ 2 := by simp [asymStepFn, hc]
      have hsq : (a + b + c) ^ 2 ≤ (b + c) ^ 2 := by nlinarith
      have h2 : (b + c) ^ 2 ≤ 2 * (b ^ 2 + c ^ 2) := by nlinarith [sq_nonneg (b - c)]
      nlinarith

private lemma asymStepFn_add3_le (a b c : ℝ) :
    asymStepFn (a + b + c) ≤ 3 * (asymStepFn a + asymStepFn b + asymStepFn c) := by
  by_cases hpos : 0 < a + b + c
  · have h_eq : asymStepFn (a + b + c) = (1 / 2) * (a + b + c) ^ 2 := by
      simp [asymStepFn, not_le.mpr hpos]
    have hcs : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
      nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
    have ha := asymStepFn_half_sq_le a
    have hb := asymStepFn_half_sq_le b
    have hc := asymStepFn_half_sq_le c
    linarith
  · push Not at hpos
    have h_eq : asymStepFn (a + b + c) = (a + b + c) ^ 2 := by simp [asymStepFn, hpos]
    rw [h_eq]
    by_cases ha : 0 < a
    · exact asymStepFn_add3_le_aux hpos ha
    · by_cases hb : 0 < b
      · have hsum' : b + a + c ≤ 0 := by linarith
        have h := asymStepFn_add3_le_aux hsum' hb
        linarith
      · by_cases hc : 0 < c
        · have hsum' : c + a + b ≤ 0 := by linarith
          have h := asymStepFn_add3_le_aux hsum' hc
          linarith
        · push Not at ha hb hc
          have ha_eq : asymStepFn a = a ^ 2 := by simp [asymStepFn, ha]
          have hb_eq : asymStepFn b = b ^ 2 := by simp [asymStepFn, hb]
          have hc_eq : asymStepFn c = c ^ 2 := by simp [asymStepFn, hc]
          rw [ha_eq, hb_eq, hc_eq]
          nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

/-- `([1, 2], asymIntervalDist, 3)` is a quasi-rectangular $b$-metric space with constant
$s = 3$. -/
theorem isQuasiRectBMetric_asymIntervalDist : IsQuasiRectBMetric 3 asymIntervalDist := by
  refine ⟨by norm_num, fun x y ↦ ?_, fun x y ↦ ?_, fun x y u v _ _ _ _ _ ↦ ?_⟩
  · rw [asymIntervalDist_eq_stepFn]
    exact asymStepFn_nonneg _
  · constructor
    · intro h0
      rw [asymIntervalDist_eq_stepFn] at h0
      have hsq : (1 / 2 : ℝ) * ((y : ℝ) - x) ^ 2 ≤ 0 :=
        (asymStepFn_half_sq_le _).trans_eq h0
      have hyx : (y : ℝ) - x = 0 := by nlinarith [sq_nonneg ((y : ℝ) - x)]
      exact Subtype.ext (by linarith)
    · rintro rfl
      exact asymIntervalDist_self x
  · simp only [asymIntervalDist_eq_stepFn]
    have hsum : (y : ℝ) - x = ((u : ℝ) - x) + ((v : ℝ) - u) + ((y : ℝ) - v) := by ring
    rw [hsum]
    exact asymStepFn_add3_le ((u : ℝ) - x) ((v : ℝ) - u) ((y : ℝ) - v)

/-- `asymIntervalDist` is asymmetric on $[1, 2]$. -/
theorem asymIntervalDist_not_symm :
    asymIntervalDist ⟨2, by norm_num⟩ ⟨1, by norm_num⟩ ≠
      asymIntervalDist ⟨1, by norm_num⟩ ⟨2, by norm_num⟩ := by
  norm_num [asymIntervalDist_apply]

/-- Sharpness of the constant $s = 3$ for `asymIntervalDist`: no $s' < 3$ satisfies the
quasi-rectangular $b$-metric axioms. -/
theorem not_isQuasiRectBMetric_lt_three_asymIntervalDist {s' : ℝ} (hs' : s' < 3) :
    ¬ IsQuasiRectBMetric s' asymIntervalDist := by
  intro hρ
  let x : Set.Icc (1 : ℝ) 2 := ⟨2, by norm_num⟩
  let y : Set.Icc (1 : ℝ) 2 := ⟨1, by norm_num⟩
  let u : Set.Icc (1 : ℝ) 2 := ⟨5 / 3, by norm_num⟩
  let v : Set.Icc (1 : ℝ) 2 := ⟨4 / 3, by norm_num⟩
  have hrect := hρ.rect (ne_of_apply_ne Subtype.val (by norm_num) : u ≠ x)
    (ne_of_apply_ne Subtype.val (by norm_num) : u ≠ y)
    (ne_of_apply_ne Subtype.val (by norm_num) : v ≠ x)
    (ne_of_apply_ne Subtype.val (by norm_num) : v ≠ y)
    (ne_of_apply_ne Subtype.val (by norm_num) : u ≠ v)
  norm_num [asymIntervalDist_apply, x, y, u, v] at hrect
  linarith

/-- `([1, 2], asymIntervalDist)` is complete. -/
theorem isComplete_asymIntervalDist : IsComplete asymIntervalDist := by
  intro x hx
  have hcauchy : CauchySeq (fun n ↦ (x n : ℝ)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    rcases hx (ε ^ 2 / 2) (by positivity) with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hlt : asymIntervalDist (x m) (x n) < ε ^ 2 / 2 := hN m n hm hn
    rw [asymIntervalDist_eq_stepFn] at hlt
    have hsq : ((x n : ℝ) - x m) ^ 2 < ε ^ 2 := by
      linarith [asymStepFn_half_sq_le ((x n : ℝ) - x m)]
    rw [Real.dist_eq]
    have habs : |(x m : ℝ) - x n| = |(x n : ℝ) - x m| := abs_sub_comm _ _
    rw [habs]
    simpa only [Real.sqrt_sq_eq_abs, abs_of_pos hε] using
      Real.sqrt_lt_sqrt (sq_nonneg _) hsq
  rcases cauchySeq_tendsto_of_complete hcauchy with ⟨l, hl⟩
  have hl_mem : l ∈ Set.Icc (1 : ℝ) 2 :=
    isClosed_Icc.mem_of_tendsto hl (Eventually.of_forall fun n ↦ (x n).2)
  let z : Set.Icc (1 : ℝ) 2 := ⟨l, hl_mem⟩
  have hfwd : ForwardConvergesTo asymIntervalDist x z := by
    rw [forwardConvergesTo_iff]
    have hlim_sq : Tendsto (fun n ↦ ((x n : ℝ) - l) ^ 2) atTop (𝓝 0) := by
      simpa only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using
        (hl.sub_const l).pow 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_sq
      (fun n ↦ isQuasiRectBMetric_asymIntervalDist.nonneg z (x n)) fun n ↦ ?_
    rw [asymIntervalDist_eq_stepFn]
    exact asymStepFn_le_sq _
  have hbwd : BackwardConvergesTo asymIntervalDist x z := by
    rw [backwardConvergesTo_iff]
    have hlim_sq : Tendsto (fun n ↦ (l - (x n : ℝ)) ^ 2) atTop (𝓝 0) := by
      simpa only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using
        (tendsto_const_nhds (x := l).sub hl).pow 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_sq
      (fun n ↦ isQuasiRectBMetric_asymIntervalDist.nonneg (x n) z) fun n ↦ ?_
    rw [asymIntervalDist_eq_stepFn]
    exact asymStepFn_le_sq _
  exact ⟨z, hfwd, hbwd⟩

/-- Contraction self-map $T(x) = (x + 5) / 6$ on $[1, 2]$. -/
noncomputable def asymIntervalMap (x : Set.Icc (1 : ℝ) 2) : Set.Icc (1 : ℝ) 2 :=
  ⟨((x : ℝ) + 5) / 6, by constructor <;> linarith [x.2.1, x.2.2]⟩

/-- Definitional unfolding of `PaperLib.QuasiRectBMetric.asymIntervalMap`. -/
lemma asymIntervalMap_def (x : Set.Icc (1 : ℝ) 2) :
    asymIntervalMap x = ⟨((x : ℝ) + 5) / 6, by constructor <;> linarith [x.2.1, x.2.2]⟩ := by rfl

/-- Coercion formula for `PaperLib.QuasiRectBMetric.asymIntervalMap`. -/
@[simp, grind =]
lemma coe_asymIntervalMap (x : Set.Icc (1 : ℝ) 2) :
    (asymIntervalMap x : ℝ) = ((x : ℝ) + 5) / 6 := by rfl

/-- `asymIntervalMap` satisfies `IsThetaContraction 3 asymIntervalDist asymIntervalMap
(fun t ↦ Real.exp (Real.sqrt t)) (1 / 2)`. -/
theorem isThetaContraction_asymIntervalMap :
    IsThetaContraction 3 asymIntervalDist asymIntervalMap
      (fun t ↦ Real.exp (Real.sqrt t)) (1 / 2) := by
  refine ⟨FixedPoint.isWeakThetaFunction_exp_sqrt, by norm_num, by norm_num, fun x y _ ↦ ?_⟩
  have hdist : asymIntervalDist (asymIntervalMap x) (asymIntervalMap y) =
      (1 / 36 : ℝ) * asymIntervalDist x y := by
    dsimp only [asymIntervalDist]
    have hiff : (asymIntervalMap y : ℝ) ≤ (asymIntervalMap x : ℝ) ↔ (y : ℝ) ≤ (x : ℝ) := by
      simp only [coe_asymIntervalMap]
      constructor <;> intro h <;> linarith
    rw [if_congr hiff rfl rfl]
    simp only [coe_asymIntervalMap]
    split_ifs <;> ring
  have hmul9 : 3 ^ 2 * asymIntervalDist (asymIntervalMap x) (asymIntervalMap y) =
      (1 / 4 : ℝ) * asymIntervalDist x y := by
    rw [hdist]
    ring
  have hsqrt : Real.sqrt ((1 / 4 : ℝ) * asymIntervalDist x y) =
      (1 / 2 : ℝ) * Real.sqrt (asymIntervalDist x y) := by
    rw [Real.sqrt_mul (by norm_num), show Real.sqrt (1 / 4 : ℝ) = 1 / 2 by norm_num]
  have hrpow : (Real.exp (Real.sqrt (asymIntervalDist x y))) ^ (1 / 2 : ℝ) =
      Real.exp ((1 / 2 : ℝ) * Real.sqrt (asymIntervalDist x y)) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm]
  dsimp only
  rw [hmul9, hsqrt, hrpow]

/-- Existence and uniqueness of the fixed point of `asymIntervalMap` on
`([1, 2], asymIntervalDist)`. -/
theorem existsUnique_fixedPt_asymIntervalMap :
    ∃! z : Set.Icc (1 : ℝ) 2, Function.IsFixedPt asymIntervalMap z := by
  have : Nonempty (Set.Icc (1 : ℝ) 2) := ⟨⟨1, by norm_num⟩⟩
  exact isThetaContraction_asymIntervalMap.existsUnique_fixedPt
    isQuasiRectBMetric_asymIntervalDist isComplete_asymIntervalDist

/-- The unique fixed point of `asymIntervalMap` on `([1, 2], asymIntervalDist)` is $1$. -/
theorem fixedPoint_asymIntervalMap_eq_one :
    existsUnique_fixedPt_asymIntervalMap.choose = ⟨1, by norm_num⟩ := by
  symm
  refine existsUnique_fixedPt_asymIntervalMap.choose_spec.2 ⟨1, by norm_num⟩ ?_
  ext
  norm_num

/-- Fixed-point characterization for `asymIntervalMap` on $[1, 2]$. -/
theorem isFixedPt_asymIntervalMap_iff {z : Set.Icc (1 : ℝ) 2} :
    Function.IsFixedPt asymIntervalMap z ↔ z = ⟨1, by norm_num⟩ := by
  constructor
  · intro hz
    have heq := existsUnique_fixedPt_asymIntervalMap.choose_spec.2 z hz
    rwa [fixedPoint_asymIntervalMap_eq_one] at heq
  · rintro rfl
    ext
    norm_num

end Witnesses

/-! ### $(\theta, \varphi)$-Contractions in Complete $b$-Metric Spaces -/

section BMetricFixedPoint

variable {X : Type*} {s : ℝ} {η : X → X → ℝ} {T : X → X} {θ φ : ℝ → ℝ}

/-- Fixed points of a QRB-MS $(\theta, \varphi)$-contraction on a $b$-metric space are unique. -/
theorem IsQRBThetaPhiContraction.eq_of_isFixedPt_of_isBMetric
    (h : IsQRBThetaPhiContraction s η T θ φ) (hη : BMetric.IsBMetric s η) {a b : X}
    (ha : Function.IsFixedPt T a) (hb : Function.IsFixedPt T b) : a = b := by
  by_contra hne
  have hpos : 0 < η (T a) (T b) := by
    rw [ha.eq, hb.eq]
    exact hη.pos_of_ne hne
  have hs2 : 1 ≤ s ^ 2 := by nlinarith [hη.one_le]
  have hle : η a b ≤ s ^ 2 * η a b := le_mul_of_one_le_left (hη.pos_of_ne hne).le hs2
  have hineq := h.contraction hpos
  rw [ha.eq, hb.eq] at hineq
  have hlt := h.isZhengPhi.apply_lt_self (h.isTheta.one_lt (hη.pos_of_ne hne))
  have hθ_le : θ (η a b) ≤ θ (s ^ 2 * η a b) := h.isTheta.le_of_le (hη.pos_of_ne hne) hle
  linarith

/-- Compatibility forwarder for
`PaperLib.QuasiRectBMetric.IsQRBThetaPhiContraction.eq_of_isFixedPt_of_isBMetric`. -/
theorem IsThetaPhiContraction.eq_of_isFixedPt_of_isBMetric (h : IsThetaPhiContraction s η T θ φ)
    (hη : BMetric.IsBMetric s η) {a b : X}
    (ha : Function.IsFixedPt T a) (hb : Function.IsFixedPt T b) : a = b :=
  IsQRBThetaPhiContraction.eq_of_isFixedPt_of_isBMetric h hη ha hb

/-- The fixed-point set of a QRB-MS $(\theta, \varphi)$-contraction on a $b$-metric space is a
subsingleton. -/
lemma IsQRBThetaPhiContraction.fixedPoints_subsingleton_of_isBMetric
    (h : IsQRBThetaPhiContraction s η T θ φ) (hη : BMetric.IsBMetric s η) :
    (Function.fixedPoints T).Subsingleton :=
  fun _ ha _ hb ↦ h.eq_of_isFixedPt_of_isBMetric hη ha hb

/-- Compatibility forwarder for
`PaperLib.QuasiRectBMetric.IsQRBThetaPhiContraction.fixedPoints_subsingleton_of_isBMetric`. -/
lemma IsThetaPhiContraction.fixedPoints_subsingleton_of_isBMetric
    (h : IsThetaPhiContraction s η T θ φ) (hη : BMetric.IsBMetric s η) :
    (Function.fixedPoints T).Subsingleton :=
  IsQRBThetaPhiContraction.fixedPoints_subsingleton_of_isBMetric h hη

private lemma exists_isFixedPt_and_convergesTo_iterate_of_isBMetric
    (h : IsQRBThetaPhiContraction s η T θ φ) (hη : BMetric.IsBMetric s η)
    (hc : BMetric.IsComplete η) (x₀ : X) :
    ∃ z : X, Function.IsFixedPt T z ∧ BMetric.ConvergesTo η (fun n ↦ (T^[n]) x₀) z := by
  rcases eq_or_lt_of_le hη.one_le with rfl | hs1
  · have : Nonempty X := ⟨x₀⟩
    have hqrb : IsQuasiRectBMetric 1 η := by
      simpa only [one_pow] using isQuasiRectBMetric_sq_of_isBMetric hη
    have hqrb_c : IsComplete η := isComplete_of_bMetric hc hη
    let z := h.fixedPoint hqrb hqrb_c
    have hconv := h.tendsto_iterate hqrb hqrb_c x₀
    exact ⟨z, h.isFixedPt_fixedPoint hqrb hqrb_c, hconv.2⟩
  · have hs2_pos : 0 < s ^ 2 := sq_pos_of_pos hη.pos
    have hstep : ∀ u v : X, η (T u) (T v) ≤ (1 / s ^ 2) * η u v := by
      intro u v
      by_cases hpos : 0 < η (T u) (T v)
      · have huv_ne : u ≠ v := by
          rintro rfl
          rw [hη.self] at hpos
          exact lt_irrefl 0 hpos
        have huv : 0 < η u v := hη.pos_of_ne huv_ne
        have hlt : θ (s ^ 2 * η (T u) (T v)) < θ (η u v) :=
          (h.contraction hpos).trans_lt (h.isZhengPhi.apply_lt_self (h.isTheta.one_lt huv))
        have hlt' : s ^ 2 * η (T u) (T v) < η u v :=
          h.isTheta.lt_of_apply_lt huv hlt
        rw [one_div_mul_eq_div, le_div_iff₀' hs2_pos]
        exact hlt'.le
      · have h0 : η (T u) (T v) = 0 := le_antisymm (not_lt.mp hpos) (hη.nonneg _ _)
        rw [h0]
        exact mul_nonneg (one_div_nonneg.mpr hs2_pos.le) (hη.nonneg u v)
    let γ : ℝ := 1 / s ^ 2
    have hγ0 : 0 ≤ γ := by positivity
    have hγ1 : γ < 1 := by
      dsimp only [γ]
      rw [one_div, inv_lt_one_iff₀]
      right
      nlinarith
    let x : ℕ → X := fun n ↦ (T^[n]) x₀
    have hratio : ∀ n : ℕ, η (x (n + 2)) (x (n + 1)) ≤ γ * η (x (n + 1)) (x n) := by
      intro n
      simpa only [x, ← Function.iterate_succ_apply'] using hstep (x (n + 1)) (x n)
    have hcauchy : BMetric.IsCauchySeq η x := hη.isCauchySeq_of_ratio_lt_one hγ0 hγ1 hratio
    rcases hc x hcauchy with ⟨z, hz⟩
    refine ⟨z, ?_, hz⟩
    change T z = z
    have h1 : Tendsto (fun n ↦ η (x (n + 1)) z) atTop (𝓝 0) := hz.shift 1
    have h2 : Tendsto (fun n ↦ η (x (n + 1)) (T z)) atTop (𝓝 0) := by
      have hγ_lim : Tendsto (fun n ↦ γ * η (x n) z) atTop (𝓝 0) := by
        simpa only [mul_zero] using tendsto_const_nhds.mul hz
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hγ_lim
        (fun n ↦ hη.nonneg _ _) fun n ↦ ?_
      simpa only [x, ← Function.iterate_succ_apply'] using hstep (x n) z
    have htri : ∀ n : ℕ, η z (T z) ≤ s * (η (x (n + 1)) z + η (x (n + 1)) (T z)) := by
      intro n
      have h := hη.triangle z (T z) (x (n + 1))
      rwa [hη.symm z (x (n + 1))] at h
    have hrhs_lim : Tendsto (fun n ↦ s * (η (x (n + 1)) z + η (x (n + 1)) (T z)))
        atTop (𝓝 0) := by
      simpa only [add_zero, mul_zero] using tendsto_const_nhds.mul (h1.add h2)
    have hle0 : η z (T z) ≤ 0 := ge_of_tendsto hrhs_lim (Eventually.of_forall htri)
    have h0 : η z (T z) = 0 := le_antisymm hle0 (hη.nonneg z (T z))
    exact (hη.eq_zero_iff.mp h0).symm

/-- **$b$-Metric $(\theta, \varphi)$-Contraction Theorem**: every QRB-MS
$(\theta, \varphi)$-contraction on a nonempty complete $b$-metric space with constant $s \ge 1$
admits a unique fixed point. -/
theorem IsQRBThetaPhiContraction.existsUnique_fixedPt_of_isBMetric [Nonempty X]
    (h : IsQRBThetaPhiContraction s η T θ φ) (hη : BMetric.IsBMetric s η)
    (hc : BMetric.IsComplete η) : ∃! z : X, Function.IsFixedPt T z := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨z, hz_fp, _⟩ := exists_isFixedPt_and_convergesTo_iterate_of_isBMetric h hη hc x₀
  exact ⟨z, hz_fp, fun w hw ↦ h.eq_of_isFixedPt_of_isBMetric hη hw hz_fp⟩

/-- Compatibility forwarder for
`PaperLib.QuasiRectBMetric.IsQRBThetaPhiContraction.existsUnique_fixedPt_of_isBMetric`. -/
theorem IsThetaPhiContraction.existsUnique_fixedPt_of_isBMetric [Nonempty X]
    (h : IsThetaPhiContraction s η T θ φ) (hη : BMetric.IsBMetric s η)
    (hc : BMetric.IsComplete η) : ∃! z : X, Function.IsFixedPt T z :=
  IsQRBThetaPhiContraction.existsUnique_fixedPt_of_isBMetric h hη hc

/-- Distinguished unique fixed point of a QRB-MS $(\theta, \varphi)$-contraction on a complete
$b$-metric space. -/
noncomputable def IsQRBThetaPhiContraction.bMetricFixedPoint [Nonempty X]
    (h : IsQRBThetaPhiContraction s η T θ φ) (hη : BMetric.IsBMetric s η)
    (hc : BMetric.IsComplete η) : X :=
  (h.existsUnique_fixedPt_of_isBMetric hη hc).choose

/-- Compatibility forwarder for
`PaperLib.QuasiRectBMetric.IsQRBThetaPhiContraction.bMetricFixedPoint`. -/
noncomputable def IsThetaPhiContraction.bMetricFixedPoint [Nonempty X]
    (h : IsThetaPhiContraction s η T θ φ) (hη : BMetric.IsBMetric s η)
    (hc : BMetric.IsComplete η) : X :=
  IsQRBThetaPhiContraction.bMetricFixedPoint h hη hc

/-- Definitional unfolding of
`PaperLib.QuasiRectBMetric.IsQRBThetaPhiContraction.bMetricFixedPoint`. -/
lemma IsQRBThetaPhiContraction.bMetricFixedPoint_def [Nonempty X]
    (h : IsQRBThetaPhiContraction s η T θ φ) (hη : BMetric.IsBMetric s η)
    (hc : BMetric.IsComplete η) :
    h.bMetricFixedPoint hη hc = (h.existsUnique_fixedPt_of_isBMetric hη hc).choose := by rfl

/-- Definitional unfolding of
`PaperLib.QuasiRectBMetric.IsThetaPhiContraction.bMetricFixedPoint`. -/
lemma IsThetaPhiContraction.bMetricFixedPoint_def [Nonempty X]
    (h : IsThetaPhiContraction s η T θ φ) (hη : BMetric.IsBMetric s η)
    (hc : BMetric.IsComplete η) :
    h.bMetricFixedPoint hη hc = (h.existsUnique_fixedPt_of_isBMetric hη hc).choose := by rfl

/-- `PaperLib.QuasiRectBMetric.IsQRBThetaPhiContraction.bMetricFixedPoint` is a fixed point
of $T$. -/
theorem IsQRBThetaPhiContraction.isFixedPt_bMetricFixedPoint [Nonempty X]
    (h : IsQRBThetaPhiContraction s η T θ φ) (hη : BMetric.IsBMetric s η)
    (hc : BMetric.IsComplete η) :
    Function.IsFixedPt T (h.bMetricFixedPoint hη hc) :=
  (h.existsUnique_fixedPt_of_isBMetric hη hc).choose_spec.1

/-- `PaperLib.QuasiRectBMetric.IsThetaPhiContraction.bMetricFixedPoint` is a fixed point of $T$. -/
theorem IsThetaPhiContraction.isFixedPt_bMetricFixedPoint [Nonempty X]
    (h : IsThetaPhiContraction s η T θ φ) (hη : BMetric.IsBMetric s η)
    (hc : BMetric.IsComplete η) :
    Function.IsFixedPt T (h.bMetricFixedPoint hη hc) :=
  IsQRBThetaPhiContraction.isFixedPt_bMetricFixedPoint h hη hc

/-- Uniqueness characterization of
`PaperLib.QuasiRectBMetric.IsQRBThetaPhiContraction.bMetricFixedPoint`. -/
theorem IsQRBThetaPhiContraction.eq_bMetricFixedPoint_of_isFixedPt [Nonempty X]
    (h : IsQRBThetaPhiContraction s η T θ φ) (hη : BMetric.IsBMetric s η)
    (hc : BMetric.IsComplete η) {q : X} (hq : Function.IsFixedPt T q) :
    q = h.bMetricFixedPoint hη hc :=
  (h.existsUnique_fixedPt_of_isBMetric hη hc).choose_spec.2 q hq

/-- Uniqueness characterization of
`PaperLib.QuasiRectBMetric.IsThetaPhiContraction.bMetricFixedPoint`. -/
theorem IsThetaPhiContraction.eq_bMetricFixedPoint_of_isFixedPt [Nonempty X]
    (h : IsThetaPhiContraction s η T θ φ) (hη : BMetric.IsBMetric s η)
    (hc : BMetric.IsComplete η) {q : X} (hq : Function.IsFixedPt T q) :
    q = h.bMetricFixedPoint hη hc :=
  IsQRBThetaPhiContraction.eq_bMetricFixedPoint_of_isFixedPt h hη hc hq

/-- Every Picard orbit $n \mapsto T^{[n]}(x_0)$ of a QRB-MS $(\theta, \varphi)$-contraction on a
complete $b$-metric space converges to
`PaperLib.QuasiRectBMetric.IsQRBThetaPhiContraction.bMetricFixedPoint`. -/
theorem IsQRBThetaPhiContraction.tendsto_iterate_of_isBMetric [Nonempty X]
    (h : IsQRBThetaPhiContraction s η T θ φ) (hη : BMetric.IsBMetric s η)
    (hc : BMetric.IsComplete η) (x₀ : X) :
    BMetric.ConvergesTo η (fun n ↦ (T^[n]) x₀) (h.bMetricFixedPoint hη hc) := by
  obtain ⟨z, hz_fp, hz_conv⟩ := exists_isFixedPt_and_convergesTo_iterate_of_isBMetric h hη hc x₀
  rwa [← h.eq_bMetricFixedPoint_of_isFixedPt hη hc hz_fp]

/-- Every Picard orbit $n \mapsto T^{[n]}(x_0)$ of a $(\theta, \varphi)$-contraction on a complete
$b$-metric space converges to
`PaperLib.QuasiRectBMetric.IsThetaPhiContraction.bMetricFixedPoint`. -/
theorem IsThetaPhiContraction.tendsto_iterate_of_isBMetric [Nonempty X]
    (h : IsThetaPhiContraction s η T θ φ) (hη : BMetric.IsBMetric s η)
    (hc : BMetric.IsComplete η) (x₀ : X) :
    BMetric.ConvergesTo η (fun n ↦ (T^[n]) x₀) (h.bMetricFixedPoint hη hc) :=
  IsQRBThetaPhiContraction.tendsto_iterate_of_isBMetric h hη hc x₀

/-- Concrete $b$-metric witness on $(\mathbb{R}, \mathrm{sqDist})$ ($s = 2$): $x \mapsto x / 3$
is a $(\theta, \varphi)$-contraction for $\theta = \exp$ and $\varphi(t) = t^{1 / 2}$. -/
theorem isThetaPhiContraction_sqDist_div_three :
    IsThetaPhiContraction 2 BMetric.sqDist (fun x : ℝ ↦ x / 3) Real.exp
      (fun t ↦ t ^ (1 / 2 : ℝ)) := by
  refine ⟨FixedPoint.isWeakThetaFunction_exp,
    FixedPoint.isPhiFunction_rpow (by norm_num) (by norm_num), fun x y _ ↦ ?_⟩
  have hrhs : (Real.exp (BMetric.sqDist x y)) ^ (1 / 2 : ℝ) =
      Real.exp ((1 / 2 : ℝ) * BMetric.sqDist x y) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm]
  dsimp only
  rw [hrhs]
  apply Real.exp_le_exp.mpr
  simp only [BMetric.sqDist_apply]
  nlinarith [sq_nonneg (x - y)]

/-- The unique fixed point of `x ↦ x / 3` on $(\mathbb{R}, \mathrm{sqDist})$ is $0$. -/
theorem fixedPoint_sqDist_div_three_eq_zero :
    isThetaPhiContraction_sqDist_div_three.bMetricFixedPoint
      BMetric.isBMetric_two_sqDist BMetric.isComplete_sqDist = 0 := by
  symm
  refine isThetaPhiContraction_sqDist_div_three.eq_bMetricFixedPoint_of_isFixedPt
    BMetric.isBMetric_two_sqDist BMetric.isComplete_sqDist ?_
  change (0 : ℝ) / 3 = 0
  norm_num

end BMetricFixedPoint

/-! ### Comparison and Separation with `PaperLib.FixedPoint.IsThetaPhiContraction` -/

section MetricComparisonAndDistinction

/-- Every `PaperLib.FixedPoint.IsThetaFunction` is a
`PaperLib.FixedPoint.IsWeakThetaFunction`. -/
theorem isThetaFunction_of_fixedPoint {θ : ℝ → ℝ} (hθ : FixedPoint.IsThetaFunction θ) :
    FixedPoint.IsWeakThetaFunction θ :=
  hθ.isWeakThetaFunction

/-- Every `PaperLib.FixedPoint.IsThetaPhiContraction` gives a
`PaperLib.QuasiRectBMetric.IsQRBThetaPhiContraction` for `(1, dist)`. -/
theorem exists_isQRBThetaPhiContraction_of_fixedPoint {X : Type*} [PseudoMetricSpace X]
    {T : X → X} (hT : FixedPoint.IsThetaPhiContraction T) :
    ∃ θ φ : ℝ → ℝ, FixedPoint.IsThetaFunction θ ∧ FixedPoint.IsPhiFunction φ ∧
      IsQRBThetaPhiContraction 1 (dist : X → X → ℝ) T θ φ := by
  obtain ⟨θ, φ, hθ, hφ, hcontr⟩ := FixedPoint.isThetaPhiContraction_iff.mp hT
  refine ⟨θ, φ, hθ, hφ, isThetaFunction_of_fixedPoint hθ, hφ, fun x y hxy ↦ ?_⟩
  simpa only [one_pow, one_mul] using hcontr x y hxy

/-- Conversely, a `PaperLib.QuasiRectBMetric.IsQRBThetaPhiContraction 1 dist T θ φ` with strictly
increasing `θ` yields `PaperLib.FixedPoint.IsThetaPhiContraction T`. -/
theorem IsQRBThetaPhiContraction.to_fixedPoint {X : Type*} [PseudoMetricSpace X]
    {T : X → X} {θ φ : ℝ → ℝ} (h : IsQRBThetaPhiContraction 1 (dist : X → X → ℝ) T θ φ)
    (hstrict : StrictMonoOn θ (Ioi 0)) : FixedPoint.IsThetaPhiContraction T := by
  rw [FixedPoint.isThetaPhiContraction_iff]
  refine ⟨θ, φ, FixedPoint.isThetaFunction_iff.mpr
    ⟨h.isTheta.mapsTo, hstrict, fun _ hx ↦ h.isTheta.tendsto_iff hx, h.isTheta.continuousOn⟩,
    h.isZhengPhi, fun x y hxy ↦ ?_⟩
  simpa only [one_pow, one_mul] using h.contraction hxy

/-- Compatibility forwarder for
`PaperLib.QuasiRectBMetric.IsQRBThetaPhiContraction.to_fixedPoint`. -/
theorem IsThetaPhiContraction.to_fixedPoint {X : Type*} [PseudoMetricSpace X]
    {T : X → X} {θ φ : ℝ → ℝ} (h : IsThetaPhiContraction 1 (dist : X → X → ℝ) T θ φ)
    (hstrict : StrictMonoOn θ (Ioi 0)) : FixedPoint.IsThetaPhiContraction T :=
  IsQRBThetaPhiContraction.to_fixedPoint h hstrict

private noncomputable def plateauTheta (t : ℝ) : ℝ :=
  Real.exp (min t 1 + max 0 (t - 2))

private lemma isThetaFunction_plateauTheta : FixedPoint.IsWeakThetaFunction plateauTheta := by
  have hcont : Continuous plateauTheta := by unfold plateauTheta; fun_prop
  refine FixedPoint.isWeakThetaFunction_iff.mpr ⟨fun t ht ↦ Real.one_lt_exp_iff.mpr
      (add_pos_of_pos_of_nonneg (lt_min (mem_Ioi.mp ht) zero_lt_one) (le_max_left 0 (t - 2))),
    fun a _ b _ hab ↦ Real.exp_le_exp.mpr
      (add_le_add (min_le_min_right 1 hab) (max_le_max_left 0 (sub_le_sub_right hab 2))),
    fun x hx ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩, hcont.continuousOn⟩
  · simpa only [Function.comp_def, plateauTheta, min_eq_left zero_le_one,
      sub_self, zero_sub, max_eq_left (by norm_num : (-2 : ℝ) ≤ 0), add_zero, Real.exp_zero] using
      (hcont.tendsto 0).comp h
  · have hlog : Tendsto (fun n ↦ min (x n) 1 + max 0 (x n - 2)) atTop (𝓝 0) := by
      have h' := (Real.continuousAt_log one_ne_zero).tendsto.comp h
      simpa only [Function.comp_def, plateauTheta, Real.log_exp, Real.log_one] using h'
    have hmin : Tendsto (fun n ↦ min (x n) 1) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlog
        (fun n ↦ le_min (hx n).le zero_le_one) (fun n ↦ by linarith [le_max_left (0 : ℝ) (x n - 2)])
    have hev : ∀ᶠ n in atTop, min (x n) 1 = x n := by
      filter_upwards [hmin.eventually (gt_mem_nhds zero_lt_one)] with n hn
      exact min_eq_left
        (le_of_not_gt fun hgt ↦ by rw [min_eq_right hgt.le] at hn; exact lt_irrefl 1 hn)
    exact hmin.congr' hev

/-- Separation witness (control-function side): on `(ℝ, dist)` with `s = 1`, `x ↦ x / 4` is a
`PaperLib.QuasiRectBMetric.IsQRBThetaPhiContraction` for a nondecreasing `θ` failing
`PaperLib.FixedPoint.IsThetaFunction`. -/
theorem exists_isQRBThetaPhiContraction_not_strictMonoOn_theta :
    ∃ θ : ℝ → ℝ,
      IsQRBThetaPhiContraction 1 (dist : ℝ → ℝ → ℝ) (fun x : ℝ ↦ x / 4) θ
        (fun t ↦ t ^ (1 / 2 : ℝ)) ∧ ¬ FixedPoint.IsThetaFunction θ := by
  refine ⟨plateauTheta, ⟨isThetaFunction_plateauTheta,
    FixedPoint.isPhiFunction_rpow (by norm_num) (by norm_num), fun x y _ ↦ ?_⟩, fun h ↦ ?_⟩
  · have hdist : dist (x / 4) (y / 4) = dist x y / 4 := by
      rw [Real.dist_eq, Real.dist_eq, show x / 4 - y / 4 = (x - y) / 4 by ring,
        abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hrpow : (plateauTheta (dist x y)) ^ (1 / 2 : ℝ) =
        Real.exp ((1 / 2 : ℝ) * (min (dist x y) 1 + max 0 (dist x y - 2))) := by
      rw [plateauTheta, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm]
    dsimp only
    rw [one_pow, one_mul, hdist, hrpow, plateauTheta]
    apply Real.exp_le_exp.mpr
    rcases le_total (dist x y) 1 with h1 | h1
    · rw [min_eq_left h1, min_eq_left (by linarith),
        max_eq_left (by linarith), max_eq_left (by linarith)]
      linarith [dist_nonneg (x := x) (y := y)]
    · rcases le_total (dist x y) 2 with h2 | h2
      · rw [min_eq_right h1, min_eq_left (by linarith),
          max_eq_left (by linarith), max_eq_left (by linarith)]; linarith
      · rcases le_total (dist x y) 4 with h4 | h4
        · rw [min_eq_right h1, min_eq_left (by linarith),
            max_eq_left (by linarith), max_eq_right (by linarith)]; linarith
        · rcases le_total (dist x y) 8 with h8 | h8
          · rw [min_eq_right h1, min_eq_right (by linarith),
              max_eq_left (by linarith), max_eq_right (by linarith)]; linarith
          · rw [min_eq_right h1, min_eq_right (by linarith),
              max_eq_right (by linarith), max_eq_right (by linarith)]; linarith
  · have hlt : plateauTheta 1 < plateauTheta 2 := h.lt_of_lt (by norm_num) (by norm_num)
    have heq : plateauTheta 1 = plateauTheta 2 := by norm_num [plateauTheta]
    linarith

/-- Separation witness (carrier side): `PaperLib.QuasiRectBMetric.IsQRBThetaPhiContraction`
applies to asymmetric non-$b$-metric QRB-MS spaces with `s > 1`, outside
`PaperLib.FixedPoint.IsThetaPhiContraction`. -/
theorem exists_isQRBThetaPhiContraction_nonMetric_asymmetric :
    ∃ (X : Type) (s : ℝ) (η : X → X → ℝ) (T : X → X) (θ φ : ℝ → ℝ),
      IsQuasiRectBMetric s η ∧ ¬ (∀ x y : X, η x y = η y x) ∧
        (∀ s' : ℝ, ¬ (∀ x y z : X, η x y ≤ s' * (η x z + η z y))) ∧
        IsQRBThetaPhiContraction s η T θ φ :=
  ⟨Bool ⊕ ℕ, 2, nonHausdorffAsymDist, nhAsymWitnessMap, Real.exp, fun t ↦ t ^ (1 / 2 : ℝ),
    isQuasiRectBMetric_nonHausdorffAsymDist, fun h ↦ nonHausdorffAsymDist_not_symm (h _ _),
    not_bmetric_nonHausdorffAsymDist, isThetaPhiContraction_nhAsymWitnessMap⟩

end MetricComparisonAndDistinction

end PaperLib.QuasiRectBMetric
