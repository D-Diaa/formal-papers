module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Supervised Loss Functions, Nemitski Growth Conditions, and Risk Functionals

Foundational theory of supervised learning loss functions $L : X \times Y \times \mathbb{R} \to
[0, \infty)$, their regularity and growth properties (continuity, differentiability, convexity,
uniform Lipschitz and local Lipschitz continuity, and Nemitski bounds), and population, empirical,
and regularized risk functionals (Steinwart and Christmann, 2008, Chapters 2.2 and 2.4):

1. **Supervised loss regularity classes (`PaperLib.Statistics.IsSupervisedLoss`,
   `PaperLib.Statistics.IsDistanceBasedLoss`, `PaperLib.Statistics.IsMarginBasedLoss`,
   `PaperLib.Statistics.IsContinuousLoss`, `PaperLib.Statistics.IsDifferentiableLoss`,
   `PaperLib.Statistics.IsConvexLoss`, `PaperLib.Statistics.IsLipschitzLoss`,
   `PaperLib.Statistics.IsLocallyLipschitzLoss`, `PaperLib.Statistics.IsBoundedLoss`)**:
   joint measurability, nonnegativity, continuity, partial differentiability
   (`PaperLib.Statistics.lossDeriv`), convexity, and uniform Lipschitz/local Lipschitz continuity
   with respect to the third argument.
2. **Nemitski growth conditions (`PaperLib.Statistics.IsNemitskiLoss`,
   `PaperLib.Statistics.IsPIntegrableNemitskiLoss`,
   `PaperLib.Statistics.IsNemitskiLossOfOrder`)**: separation bounds
   $L(x, y, t) \le b(x, y) + h(|t|)$, $P$-integrable Nemitski losses, order-$p$ polynomial growth,
   and `PaperLib.Statistics.isPIntegrableNemitskiLoss_iff_riskENNReal_zero_lt_top` for locally
   Lipschitz losses.
3. **Population, empirical, and regularized risk (`PaperLib.Statistics.riskENNReal`,
   `PaperLib.Statistics.risk`, `PaperLib.Statistics.empiricalSupervisedRisk`,
   `PaperLib.Statistics.regularizedRisk`)**: extended nonnegative and real-valued population risks,
   finite-sample empirical averages, regularized objectives, and convexity of the risk functional
   (`PaperLib.Statistics.convex_riskENNReal`, `PaperLib.Statistics.convexOn_risk_Lp`).

## Main declarations

* `PaperLib.Statistics.IsSupervisedLoss`, `PaperLib.Statistics.IsDistanceBasedLoss`,
  `PaperLib.Statistics.IsMarginBasedLoss`, `PaperLib.Statistics.IsContinuousLoss`,
  `PaperLib.Statistics.IsDifferentiableLoss`, `PaperLib.Statistics.lossDeriv`,
  `PaperLib.Statistics.IsConvexLoss`, `PaperLib.Statistics.IsLipschitzLoss`,
  `PaperLib.Statistics.IsLocallyLipschitzLoss`, `PaperLib.Statistics.IsBoundedLoss`.
* `PaperLib.Statistics.IsNemitskiLoss`, `PaperLib.Statistics.IsPIntegrableNemitskiLoss`,
  `PaperLib.Statistics.IsNemitskiLossOfOrder`,
  `PaperLib.Statistics.isPIntegrableNemitskiLoss_iff_riskENNReal_zero_lt_top`.
* `PaperLib.Statistics.riskENNReal`, `PaperLib.Statistics.risk`,
  `PaperLib.Statistics.empiricalSupervisedRisk`, `PaperLib.Statistics.regularizedRisk`,
  `PaperLib.Statistics.convex_riskENNReal`, `PaperLib.Statistics.convexOn_risk_Lp`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace PaperLib.Statistics

/-! ### 1. Supervised loss functions and uniform regularity properties -/

section SupervisedLossDefs

variable {X : Type*} {Y : Type*}

/-- A nonnegative, jointly measurable function `L : X × Y × ℝ → ℝ` is a supervised loss function. -/
def IsSupervisedLoss [MeasurableSpace X] [MeasurableSpace Y] (L : X → Y → ℝ → ℝ) : Prop :=
  Measurable (fun p : (X × Y) × ℝ ↦ L p.1.1 p.1.2 p.2) ∧ ∀ x y t, 0 ≤ L x y t

theorem isSupervisedLoss_def [MeasurableSpace X] [MeasurableSpace Y] (L : X → Y → ℝ → ℝ) :
    IsSupervisedLoss L ↔
      Measurable (fun p : (X × Y) × ℝ ↦ L p.1.1 p.1.2 p.2) ∧ ∀ x y t, 0 ≤ L x y t :=
  Iff.rfl

@[grind =]
theorem isSupervisedLoss_iff [MeasurableSpace X] [MeasurableSpace Y] {L : X → Y → ℝ → ℝ} :
    IsSupervisedLoss L ↔
      Measurable (fun p : (X × Y) × ℝ ↦ L p.1.1 p.1.2 p.2) ∧ ∀ x y t, 0 ≤ L x y t :=
  Iff.rfl

theorem IsSupervisedLoss.measurable [MeasurableSpace X] [MeasurableSpace Y]
    {L : X → Y → ℝ → ℝ} (hL : IsSupervisedLoss L) :
    Measurable (fun p : (X × Y) × ℝ ↦ L p.1.1 p.1.2 p.2) :=
  hL.1

theorem IsSupervisedLoss.nonneg [MeasurableSpace X] [MeasurableSpace Y]
    {L : X → Y → ℝ → ℝ} (hL : IsSupervisedLoss L) (x : X) (y : Y) (t : ℝ) :
    0 ≤ L x y t :=
  hL.2 x y t

theorem IsSupervisedLoss.measurable_eval [MeasurableSpace X] [MeasurableSpace Y]
    {L : X → Y → ℝ → ℝ} (hL : IsSupervisedLoss L) {f : X → ℝ} (hf : Measurable f) :
    Measurable (fun p : X × Y ↦ L p.1 p.2 (f p.1)) :=
  hL.measurable.comp ((measurable_id).prodMk (hf.comp measurable_fst))

theorem IsSupervisedLoss.aemeasurable_eval [MeasurableSpace X] [MeasurableSpace Y]
    {L : X → Y → ℝ → ℝ} (hL : IsSupervisedLoss L) {P : Measure (X × Y)}
    {f : X → ℝ} (hf : AEMeasurable f (P.map Prod.fst)) :
    AEMeasurable (fun p : X × Y ↦ L p.1 p.2 (f p.1)) P := by
  have hcomp : AEMeasurable (fun p : X × Y ↦ f p.1) P :=
    hf.comp_measurable measurable_fst
  have hprod : AEMeasurable (fun p : X × Y ↦ (p, f p.1)) P :=
    measurable_id.aemeasurable.prodMk hcomp
  exact hL.measurable.comp_aemeasurable hprod

/-- A loss `L : X → ℝ → ℝ → ℝ` is distance-based if `L x y t = ψ (y - t)` for some measurable
nonnegative representing function `ψ : ℝ → ℝ` with `ψ 0 = 0`. -/
def IsDistanceBasedLoss (L : X → ℝ → ℝ → ℝ) : Prop :=
  ∃ ψ : ℝ → ℝ, Measurable ψ ∧ (∀ r, 0 ≤ ψ r) ∧ ψ 0 = 0 ∧ ∀ x y t, L x y t = ψ (y - t)

theorem isDistanceBasedLoss_def (L : X → ℝ → ℝ → ℝ) :
    IsDistanceBasedLoss L ↔
      ∃ ψ : ℝ → ℝ, Measurable ψ ∧ (∀ r, 0 ≤ ψ r) ∧ ψ 0 = 0 ∧ ∀ x y t, L x y t = ψ (y - t) :=
  Iff.rfl

@[grind =]
theorem isDistanceBasedLoss_iff {L : X → ℝ → ℝ → ℝ} :
    IsDistanceBasedLoss L ↔
      ∃ ψ : ℝ → ℝ, Measurable ψ ∧ (∀ r, 0 ≤ ψ r) ∧ ψ 0 = 0 ∧ ∀ x y t, L x y t = ψ (y - t) :=
  Iff.rfl

/-- A loss `L : X → ℝ → ℝ → ℝ` is margin-based if `L x y t = φ (y * t)` for some measurable
nonnegative representing function `φ : ℝ → ℝ`. -/
def IsMarginBasedLoss (L : X → ℝ → ℝ → ℝ) : Prop :=
  ∃ φ : ℝ → ℝ, Measurable φ ∧ (∀ r, 0 ≤ φ r) ∧ ∀ x y t, L x y t = φ (y * t)

theorem isMarginBasedLoss_def (L : X → ℝ → ℝ → ℝ) :
    IsMarginBasedLoss L ↔
      ∃ φ : ℝ → ℝ, Measurable φ ∧ (∀ r, 0 ≤ φ r) ∧ ∀ x y t, L x y t = φ (y * t) :=
  Iff.rfl

@[grind =]
theorem isMarginBasedLoss_iff {L : X → ℝ → ℝ → ℝ} :
    IsMarginBasedLoss L ↔
      ∃ φ : ℝ → ℝ, Measurable φ ∧ (∀ r, 0 ≤ φ r) ∧ ∀ x y t, L x y t = φ (y * t) :=
  Iff.rfl

/-- A loss `L : X → Y → ℝ → ℝ` is continuous if `t ↦ L x y t` is continuous for all `(x, y)`. -/
def IsContinuousLoss (L : X → Y → ℝ → ℝ) : Prop :=
  ∀ x y, Continuous (L x y)

theorem isContinuousLoss_def (L : X → Y → ℝ → ℝ) :
    IsContinuousLoss L ↔ ∀ x y, Continuous (L x y) :=
  Iff.rfl

@[grind =]
theorem isContinuousLoss_iff {L : X → Y → ℝ → ℝ} :
    IsContinuousLoss L ↔ ∀ x y, Continuous (L x y) :=
  Iff.rfl

/-- A loss `L : X → Y → ℝ → ℝ` is differentiable if `t ↦ L x y t` is differentiable on `ℝ` for
all `(x, y)`. -/
def IsDifferentiableLoss (L : X → Y → ℝ → ℝ) : Prop :=
  ∀ x y, Differentiable ℝ (L x y)

theorem isDifferentiableLoss_def (L : X → Y → ℝ → ℝ) :
    IsDifferentiableLoss L ↔ ∀ x y, Differentiable ℝ (L x y) :=
  Iff.rfl

@[grind =]
theorem isDifferentiableLoss_iff {L : X → Y → ℝ → ℝ} :
    IsDifferentiableLoss L ↔ ∀ x y, Differentiable ℝ (L x y) :=
  Iff.rfl

theorem IsDifferentiableLoss.isContinuousLoss {L : X → Y → ℝ → ℝ}
    (hL : IsDifferentiableLoss L) : IsContinuousLoss L :=
  fun x y ↦ (hL x y).continuous

/-- Partial derivative $L'(x, y, t) = \frac{\partial}{\partial t} L(x, y, t)$ of a loss function
with respect to its third argument. -/
noncomputable def lossDeriv (L : X → Y → ℝ → ℝ) (x : X) (y : Y) (t : ℝ) : ℝ :=
  deriv (L x y) t

theorem lossDeriv_def (L : X → Y → ℝ → ℝ) (x : X) (y : Y) (t : ℝ) :
    lossDeriv L x y t = deriv (L x y) t := by
  unfold lossDeriv; rfl

@[simp, grind =]
theorem lossDeriv_apply (L : X → Y → ℝ → ℝ) (x : X) (y : Y) (t : ℝ) :
    lossDeriv L x y t = deriv (L x y) t := by
  unfold lossDeriv; rfl

/-- A loss `L : X → Y → ℝ → ℝ` is convex if `t ↦ L x y t` is convex on `ℝ` for all `(x, y)`. -/
def IsConvexLoss (L : X → Y → ℝ → ℝ) : Prop :=
  ∀ x y, ConvexOn ℝ univ (L x y)

theorem isConvexLoss_def (L : X → Y → ℝ → ℝ) :
    IsConvexLoss L ↔ ∀ x y, ConvexOn ℝ univ (L x y) :=
  Iff.rfl

@[grind =]
theorem isConvexLoss_iff {L : X → Y → ℝ → ℝ} :
    IsConvexLoss L ↔ ∀ x y, ConvexOn ℝ univ (L x y) :=
  Iff.rfl

theorem IsConvexLoss.isContinuousLoss {L : X → Y → ℝ → ℝ} (hL : IsConvexLoss L) :
    IsContinuousLoss L := fun x y ↦ by
  rw [← continuousOn_univ]
  simpa [interior_univ] using ConvexOn.continuousOn_interior (hL x y)

/-- A loss `L : X → Y → ℝ → ℝ` is (uniformly) Lipschitz continuous with constant `K : ℝ≥0` if
`t ↦ L x y t` is `K`-Lipschitz uniformly for all `(x, y)`. -/
def IsLipschitzLoss (L : X → Y → ℝ → ℝ) (K : ℝ≥0) : Prop :=
  ∀ x y, LipschitzWith K (L x y)

theorem isLipschitzLoss_def (L : X → Y → ℝ → ℝ) (K : ℝ≥0) :
    IsLipschitzLoss L K ↔ ∀ x y, LipschitzWith K (L x y) :=
  Iff.rfl

@[grind =]
theorem isLipschitzLoss_iff {L : X → Y → ℝ → ℝ} {K : ℝ≥0} :
    IsLipschitzLoss L K ↔ ∀ x y, LipschitzWith K (L x y) :=
  Iff.rfl

theorem IsLipschitzLoss.isContinuousLoss {L : X → Y → ℝ → ℝ} {K : ℝ≥0}
    (hL : IsLipschitzLoss L K) : IsContinuousLoss L :=
  fun x y ↦ (hL x y).continuous

/-- A loss `L : X → Y → ℝ → ℝ` is (uniformly) locally Lipschitz continuous if for every radius
`d ≥ 0`, there is a constant `K : ℝ≥0` such that `t ↦ L x y t` is `K`-Lipschitz on `[-d, d]`
uniformly for all `(x, y)`. -/
def IsLocallyLipschitzLoss (L : X → Y → ℝ → ℝ) : Prop :=
  ∀ d : ℝ, 0 ≤ d → ∃ K : ℝ≥0, ∀ x y, LipschitzOnWith K (L x y) (Icc (-d) d)

theorem isLocallyLipschitzLoss_def (L : X → Y → ℝ → ℝ) :
    IsLocallyLipschitzLoss L ↔
      ∀ d : ℝ, 0 ≤ d → ∃ K : ℝ≥0, ∀ x y, LipschitzOnWith K (L x y) (Icc (-d) d) :=
  Iff.rfl

@[grind =]
theorem isLocallyLipschitzLoss_iff {L : X → Y → ℝ → ℝ} :
    IsLocallyLipschitzLoss L ↔
      ∀ d : ℝ, 0 ≤ d → ∃ K : ℝ≥0, ∀ x y, LipschitzOnWith K (L x y) (Icc (-d) d) :=
  Iff.rfl

theorem IsLipschitzLoss.isLocallyLipschitzLoss {L : X → Y → ℝ → ℝ} {K : ℝ≥0}
    (hL : IsLipschitzLoss L K) : IsLocallyLipschitzLoss L :=
  fun _ _ ↦ ⟨K, fun x y ↦ (hL x y).lipschitzOnWith⟩

theorem IsLocallyLipschitzLoss.isContinuousLoss {L : X → Y → ℝ → ℝ}
    (hL : IsLocallyLipschitzLoss L) : IsContinuousLoss L := fun x y ↦ by
  rw [continuous_iff_continuousAt]
  intro t
  set d := |t| + 1
  have hd : 0 ≤ d := by positivity
  obtain ⟨K, hK⟩ := hL d hd
  have ht_mem : Icc (-d) d ∈ 𝓝 t := by
    refine Icc_mem_nhds ?_ ?_
    · have : -|t| ≤ t := neg_abs_le t
      linarith
    · have : t ≤ |t| := le_abs_self t
      linarith
  exact ((hK x y).continuousOn).continuousAt ht_mem

/-- A loss `L : X → Y → ℝ → ℝ` is bounded by `M : ℝ` if `|L x y t| ≤ M` everywhere. -/
def IsBoundedLoss (L : X → Y → ℝ → ℝ) (M : ℝ) : Prop :=
  ∀ x y t, |L x y t| ≤ M

theorem isBoundedLoss_def (L : X → Y → ℝ → ℝ) (M : ℝ) :
    IsBoundedLoss L M ↔ ∀ x y t, |L x y t| ≤ M :=
  Iff.rfl

@[grind =]
theorem isBoundedLoss_iff {L : X → Y → ℝ → ℝ} {M : ℝ} :
    IsBoundedLoss L M ↔ ∀ x y t, |L x y t| ≤ M :=
  Iff.rfl

end SupervisedLossDefs

/-! ### 2. Nemitski growth conditions -/

section NemitskiDefs

variable {X Y : Type*}

/-- A loss `L : X → Y → ℝ → ℝ` is a Nemitski loss if there exist a measurable function
`b : X × Y → ℝ` with `0 ≤ b` and a monotone function `h : ℝ → ℝ` with `0 ≤ h` on `[0, ∞)` such
that `L x y t ≤ b (x, y) + h |t|` for all `(x, y, t)`. -/
def IsNemitskiLoss [MeasurableSpace X] [MeasurableSpace Y] (L : X → Y → ℝ → ℝ) : Prop :=
  ∃ (b : X × Y → ℝ) (h : ℝ → ℝ),
    Measurable b ∧ (∀ p, 0 ≤ b p) ∧ MonotoneOn h (Ici 0) ∧ (∀ s, 0 ≤ s → 0 ≤ h s) ∧
      ∀ x y t, L x y t ≤ b (x, y) + h |t|

theorem isNemitskiLoss_def [MeasurableSpace X] [MeasurableSpace Y] (L : X → Y → ℝ → ℝ) :
    IsNemitskiLoss L ↔
      ∃ (b : X × Y → ℝ) (h : ℝ → ℝ),
        Measurable b ∧ (∀ p, 0 ≤ b p) ∧ MonotoneOn h (Ici 0) ∧ (∀ s, 0 ≤ s → 0 ≤ h s) ∧
          ∀ x y t, L x y t ≤ b (x, y) + h |t| :=
  Iff.rfl

@[grind =]
theorem isNemitskiLoss_iff [MeasurableSpace X] [MeasurableSpace Y] {L : X → Y → ℝ → ℝ} :
    IsNemitskiLoss L ↔
      ∃ (b : X × Y → ℝ) (h : ℝ → ℝ),
        Measurable b ∧ (∀ p, 0 ≤ b p) ∧ MonotoneOn h (Ici 0) ∧ (∀ s, 0 ≤ s → 0 ≤ h s) ∧
          ∀ x y t, L x y t ≤ b (x, y) + h |t| :=
  Iff.rfl

/-- A loss `L : X → Y → ℝ → ℝ` is a `P`-integrable Nemitski loss if it satisfies a Nemitski bound
with `b ∈ L¹(P)`. -/
def IsPIntegrableNemitskiLoss [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure (X × Y)) (L : X → Y → ℝ → ℝ) : Prop :=
  ∃ (b : X × Y → ℝ) (h : ℝ → ℝ),
    Measurable b ∧ Integrable b P ∧ (∀ p, 0 ≤ b p) ∧ MonotoneOn h (Ici 0) ∧
      (∀ s, 0 ≤ s → 0 ≤ h s) ∧ ∀ x y t, L x y t ≤ b (x, y) + h |t|

theorem isPIntegrableNemitskiLoss_def [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure (X × Y)) (L : X → Y → ℝ → ℝ) :
    IsPIntegrableNemitskiLoss P L ↔
      ∃ (b : X × Y → ℝ) (h : ℝ → ℝ),
        Measurable b ∧ Integrable b P ∧ (∀ p, 0 ≤ b p) ∧ MonotoneOn h (Ici 0) ∧
          (∀ s, 0 ≤ s → 0 ≤ h s) ∧ ∀ x y t, L x y t ≤ b (x, y) + h |t| :=
  Iff.rfl

@[grind =]
theorem isPIntegrableNemitskiLoss_iff [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure (X × Y)} {L : X → Y → ℝ → ℝ} :
    IsPIntegrableNemitskiLoss P L ↔
      ∃ (b : X × Y → ℝ) (h : ℝ → ℝ),
        Measurable b ∧ Integrable b P ∧ (∀ p, 0 ≤ b p) ∧ MonotoneOn h (Ici 0) ∧
          (∀ s, 0 ≤ s → 0 ≤ h s) ∧ ∀ x y t, L x y t ≤ b (x, y) + h |t| :=
  Iff.rfl

theorem IsPIntegrableNemitskiLoss.isNemitskiLoss [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure (X × Y)} {L : X → Y → ℝ → ℝ} (hL : IsPIntegrableNemitskiLoss P L) :
    IsNemitskiLoss L :=
  let ⟨b, h, hb_meas, _, hb_nn, hh_mono, hh_nn, hbound⟩ := hL
  ⟨b, h, hb_meas, hb_nn, hh_mono, hh_nn, hbound⟩

/-- A loss `L : X → Y → ℝ → ℝ` is a `P`-integrable Nemitski loss of order `p > 0` if there exist
`b ∈ L¹(P)` with `0 ≤ b` and `λ > 0` such that `L x y t ≤ b (x, y) + λ * |t| ^ p`. -/
def IsNemitskiLossOfOrder [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure (X × Y)) (p : ℝ) (L : X → Y → ℝ → ℝ) : Prop :=
  0 < p ∧ ∃ (b : X × Y → ℝ) (lam : ℝ),
    Measurable b ∧ Integrable b P ∧ (∀ q, 0 ≤ b q) ∧ 0 < lam ∧
      ∀ x y t, L x y t ≤ b (x, y) + lam * |t| ^ p

theorem isNemitskiLossOfOrder_def [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure (X × Y)) (p : ℝ) (L : X → Y → ℝ → ℝ) :
    IsNemitskiLossOfOrder P p L ↔
      0 < p ∧ ∃ (b : X × Y → ℝ) (lam : ℝ),
        Measurable b ∧ Integrable b P ∧ (∀ q, 0 ≤ b q) ∧ 0 < lam ∧
          ∀ x y t, L x y t ≤ b (x, y) + lam * |t| ^ p :=
  Iff.rfl

@[grind =]
theorem isNemitskiLossOfOrder_iff [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure (X × Y)} {p : ℝ} {L : X → Y → ℝ → ℝ} :
    IsNemitskiLossOfOrder P p L ↔
      0 < p ∧ ∃ (b : X × Y → ℝ) (lam : ℝ),
        Measurable b ∧ Integrable b P ∧ (∀ q, 0 ≤ b q) ∧ 0 < lam ∧
          ∀ x y t, L x y t ≤ b (x, y) + lam * |t| ^ p :=
  Iff.rfl

theorem IsNemitskiLossOfOrder.isPIntegrableNemitskiLoss [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure (X × Y)} {p : ℝ} {L : X → Y → ℝ → ℝ}
    (hL : IsNemitskiLossOfOrder P p L) : IsPIntegrableNemitskiLoss P L := by
  rcases hL with ⟨hp, b, lam, hb_meas, hb_int, hb_nn, hlam, hbound⟩
  refine ⟨b, fun s ↦ lam * s ^ p, hb_meas, hb_int, hb_nn, ?_, ?_, ?_⟩
  · intro s hs t _ hst
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs hst hp.le) hlam.le
  · intro s hs
    exact mul_nonneg hlam.le (Real.rpow_nonneg hs p)
  · intro x y t
    exact hbound x y t

end NemitskiDefs

/-! ### 3. Population, empirical, and regularized risk functionals -/

section RiskDefs

variable {X Y : Type*}

/-- Extended nonnegative population `L`-risk $\mathcal{R}_{L, P}(f) =
\int_{X \times Y} L(x, y, f(x))\,\mathrm{d}P(x, y)$ taking values in `[0, ∞]`. -/
noncomputable def riskENNReal [MeasurableSpace X] [MeasurableSpace Y]
    (L : X → Y → ℝ → ℝ) (P : Measure (X × Y)) (f : X → ℝ) : ℝ≥0∞ :=
  ∫⁻ p : X × Y, ENNReal.ofReal (L p.1 p.2 (f p.1)) ∂P

theorem riskENNReal_def [MeasurableSpace X] [MeasurableSpace Y]
    (L : X → Y → ℝ → ℝ) (P : Measure (X × Y)) (f : X → ℝ) :
    riskENNReal L P f = ∫⁻ p : X × Y, ENNReal.ofReal (L p.1 p.2 (f p.1)) ∂P := by
  unfold riskENNReal; rfl

@[simp, grind =]
theorem riskENNReal_apply [MeasurableSpace X] [MeasurableSpace Y]
    (L : X → Y → ℝ → ℝ) (P : Measure (X × Y)) (f : X → ℝ) :
    riskENNReal L P f = ∫⁻ p : X × Y, ENNReal.ofReal (L p.1 p.2 (f p.1)) ∂P := by
  unfold riskENNReal; rfl

/-- Real-valued population `L`-risk $\mathcal{R}_{L, P}(f) =
\int_{X \times Y} L(x, y, f(x))\,\mathrm{d}P(x, y)$ (totalized to `0` when non-integrable). -/
noncomputable def risk [MeasurableSpace X] [MeasurableSpace Y]
    (L : X → Y → ℝ → ℝ) (P : Measure (X × Y)) (f : X → ℝ) : ℝ :=
  ∫ p : X × Y, L p.1 p.2 (f p.1) ∂P

theorem risk_def [MeasurableSpace X] [MeasurableSpace Y]
    (L : X → Y → ℝ → ℝ) (P : Measure (X × Y)) (f : X → ℝ) :
    risk L P f = ∫ p : X × Y, L p.1 p.2 (f p.1) ∂P := by
  unfold risk; rfl

@[simp, grind =]
theorem risk_apply [MeasurableSpace X] [MeasurableSpace Y]
    (L : X → Y → ℝ → ℝ) (P : Measure (X × Y)) (f : X → ℝ) :
    risk L P f = ∫ p : X × Y, L p.1 p.2 (f p.1) ∂P := by
  unfold risk; rfl

/-- Empirical `L`-risk $\mathcal{R}_{L, D}(f) = \frac{1}{|s|} \sum_{i \in s} L(x_i, y_i, f(x_i))$
over a finite index set `s : Finset ι` (totalized to `0` when `s = ∅`). -/
noncomputable def empiricalSupervisedRisk {ι : Type*} (L : X → Y → ℝ → ℝ)
    (s : Finset ι) (data : ι → X × Y) (f : X → ℝ) : ℝ :=
  (∑ i ∈ s, L (data i).1 (data i).2 (f (data i).1)) / (s.card : ℝ)

theorem empiricalSupervisedRisk_def {ι : Type*} (L : X → Y → ℝ → ℝ)
    (s : Finset ι) (data : ι → X × Y) (f : X → ℝ) :
    empiricalSupervisedRisk L s data f =
      (∑ i ∈ s, L (data i).1 (data i).2 (f (data i).1)) / (s.card : ℝ) := by
  unfold empiricalSupervisedRisk; rfl

@[simp, grind =]
theorem empiricalSupervisedRisk_apply {ι : Type*} (L : X → Y → ℝ → ℝ)
    (s : Finset ι) (data : ι → X × Y) (f : X → ℝ) :
    empiricalSupervisedRisk L s data f =
      (∑ i ∈ s, L (data i).1 (data i).2 (f (data i).1)) / (s.card : ℝ) := by
  unfold empiricalSupervisedRisk; rfl

/-- Regularized population `L`-risk $\mathcal{R}^{\mathrm{reg}}_{L, P, \lambda}(f) =
\mathcal{R}_{L, P}(f) + \lambda R(f)$. -/
noncomputable def regularizedRisk [MeasurableSpace X] [MeasurableSpace Y]
    (L : X → Y → ℝ → ℝ) (P : Measure (X × Y)) (lam : ℝ) (R : (X → ℝ) → ℝ)
    (f : X → ℝ) : ℝ :=
  risk L P f + lam * R f

theorem regularizedRisk_def [MeasurableSpace X] [MeasurableSpace Y]
    (L : X → Y → ℝ → ℝ) (P : Measure (X × Y)) (lam : ℝ) (R : (X → ℝ) → ℝ)
    (f : X → ℝ) :
    regularizedRisk L P lam R f = risk L P f + lam * R f := by
  unfold regularizedRisk; rfl

@[simp, grind =]
theorem regularizedRisk_apply [MeasurableSpace X] [MeasurableSpace Y]
    (L : X → Y → ℝ → ℝ) (P : Measure (X × Y)) (lam : ℝ) (R : (X → ℝ) → ℝ)
    (f : X → ℝ) :
    regularizedRisk L P lam R f = risk L P f + lam * R f := by
  unfold regularizedRisk; rfl

theorem risk_nonneg [MeasurableSpace X] [MeasurableSpace Y]
    {L : X → Y → ℝ → ℝ} (hL : ∀ x y t, 0 ≤ L x y t)
    (P : Measure (X × Y)) (f : X → ℝ) : 0 ≤ risk L P f := by
  rw [risk_apply]
  exact integral_nonneg fun p ↦ hL p.1 p.2 (f p.1)

theorem riskENNReal_eq_ofReal_risk [MeasurableSpace X] [MeasurableSpace Y]
    {L : X → Y → ℝ → ℝ} (hL : ∀ x y t, 0 ≤ L x y t) {P : Measure (X × Y)} {f : X → ℝ}
    (hint : Integrable (fun p : X × Y ↦ L p.1 p.2 (f p.1)) P) :
    riskENNReal L P f = ENNReal.ofReal (risk L P f) := by
  rw [riskENNReal_apply, risk_apply, ofReal_integral_eq_lintegral_ofReal hint]
  exact Filter.Eventually.of_forall fun p ↦ hL p.1 p.2 (f p.1)

theorem riskENNReal_lt_top_iff_integrable [MeasurableSpace X] [MeasurableSpace Y]
    {L : X → Y → ℝ → ℝ} (hL : IsSupervisedLoss L) {P : Measure (X × Y)}
    {f : X → ℝ} (hf : AEMeasurable f (P.map Prod.fst)) :
    riskENNReal L P f < ∞ ↔ Integrable (fun p : X × Y ↦ L p.1 p.2 (f p.1)) P := by
  have hae := hL.aemeasurable_eval hf
  constructor
  · intro hlt
    refine ⟨hae.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have heq : (fun p : X × Y ↦ ENNReal.ofReal ‖L p.1 p.2 (f p.1)‖) =
        fun p : X × Y ↦ ENNReal.ofReal (L p.1 p.2 (f p.1)) := by
      ext p
      rw [Real.norm_of_nonneg (hL.nonneg p.1 p.2 (f p.1))]
    rw [heq]
    exact hlt
  · intro hint
    rw [riskENNReal_eq_ofReal_risk hL.2 hint]
    exact ENNReal.ofReal_lt_top

theorem risk_eq_toReal_riskENNReal [MeasurableSpace X] [MeasurableSpace Y]
    {L : X → Y → ℝ → ℝ} (hL : IsSupervisedLoss L) {P : Measure (X × Y)}
    {f : X → ℝ} (hf : AEMeasurable f (P.map Prod.fst)) :
    risk L P f = (riskENNReal L P f).toReal := by
  rw [risk_apply, riskENNReal_apply]
  exact integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun p ↦ hL.nonneg p.1 p.2 (f p.1))
    (hL.aemeasurable_eval hf).aestronglyMeasurable

theorem riskENNReal_congr_ae [MeasurableSpace X] [MeasurableSpace Y]
    (L : X → Y → ℝ → ℝ) (P : Measure (X × Y)) {f g : X → ℝ}
    (hfg : f =ᵐ[P.map Prod.fst] g) :
    riskENNReal L P f = riskENNReal L P g := by
  have hfg' : ∀ᵐ p ∂P, f p.1 = g p.1 :=
    ae_of_ae_map (p := fun x ↦ f x = g x) measurable_fst.aemeasurable hfg
  refine lintegral_congr_ae ?_
  filter_upwards [hfg'] with p hp
  rw [hp]

theorem risk_congr_ae [MeasurableSpace X] [MeasurableSpace Y]
    (L : X → Y → ℝ → ℝ) (P : Measure (X × Y)) {f g : X → ℝ}
    (hfg : f =ᵐ[P.map Prod.fst] g) :
    risk L P f = risk L P g := by
  have hfg' : ∀ᵐ p ∂P, f p.1 = g p.1 :=
    ae_of_ae_map (p := fun x ↦ f x = g x) measurable_fst.aemeasurable hfg
  refine integral_congr_ae ?_
  filter_upwards [hfg'] with p hp
  rw [hp]

end RiskDefs

/-! ### 4. Nemitski finite-risk criterion and convexity of risk -/

section BasicRisk

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- A locally Lipschitz supervised loss `L` is `P`-integrable Nemitski if and only if
$\mathcal{R}_{L, P}(0) < \infty$. -/
theorem isPIntegrableNemitskiLoss_iff_riskENNReal_zero_lt_top
    {L : X → Y → ℝ → ℝ} (hL : IsSupervisedLoss L) (hloc : IsLocallyLipschitzLoss L)
    (P : Measure (X × Y)) [IsFiniteMeasure P] :
    IsPIntegrableNemitskiLoss P L ↔ riskENNReal L P (fun _ ↦ 0) < ∞ := by
  constructor
  · intro hnem
    rcases hnem with ⟨b, h, _, hb_int, _, _, _, hbound⟩
    have hmeas0 : Measurable (fun p : X × Y ↦ L p.1 p.2 0) :=
      hL.measurable_eval measurable_const
    have hint0 : Integrable (fun p : X × Y ↦ L p.1 p.2 0) P := by
      refine Integrable.mono' (hb_int.add (integrable_const (h 0)))
        hmeas0.aestronglyMeasurable ?_
      refine Filter.Eventually.of_forall fun p ↦ ?_
      rw [Real.norm_of_nonneg (hL.nonneg p.1 p.2 0)]
      simpa using hbound p.1 p.2 0
    exact (riskENNReal_lt_top_iff_integrable hL aemeasurable_const).mpr hint0
  · intro hlt
    have hint0 : Integrable (fun p : X × Y ↦ L p.1 p.2 0) P :=
      (riskENNReal_lt_top_iff_integrable hL aemeasurable_const).mp hlt
    let K : ℕ → ℝ≥0 := fun n ↦ (hloc n (Nat.cast_nonneg n)).choose
    have hK : ∀ n : ℕ, ∀ x y, LipschitzOnWith (K n) (L x y) (Icc (-(n : ℝ)) (n : ℝ)) :=
      fun n ↦ (hloc n (Nat.cast_nonneg n)).choose_spec
    let M : ℕ → ℝ := fun n ↦ (Finset.range (n + 1)).sup' (by simp) (fun k ↦ (K k : ℝ))
    have hM_mono : Monotone M := fun m n hmn ↦ by
      change (Finset.range (m + 1)).sup' _ (fun k ↦ (K k : ℝ)) ≤
        (Finset.range (n + 1)).sup' _ (fun k ↦ (K k : ℝ))
      refine (Finset.sup'_mono (f := fun k ↦ (K k : ℝ))
        (Finset.range_mono (Nat.succ_le_succ hmn)) (by simp))
    have hK_le_M : ∀ n : ℕ, (K n : ℝ) ≤ M n := fun n ↦
      Finset.le_sup' (fun k ↦ (K k : ℝ)) (Finset.mem_range.mpr (Nat.lt_succ_self n))
    have hM_nonneg : ∀ n : ℕ, 0 ≤ M n := fun n ↦
      (K n).coe_nonneg.trans (hK_le_M n)
    refine ⟨fun p ↦ L p.1 p.2 0, fun s ↦ s * M ⌈s⌉₊,
      hL.measurable_eval measurable_const, hint0, fun p ↦ hL.nonneg p.1 p.2 0, ?_, ?_, ?_⟩
    · intro s _ t ht hst
      have hceil : ⌈s⌉₊ ≤ ⌈t⌉₊ := Nat.ceil_mono hst
      exact mul_le_mul hst (hM_mono hceil) (hM_nonneg ⌈s⌉₊) ht
    · intro s hs
      exact mul_nonneg hs (hM_nonneg ⌈s⌉₊)
    · intro x y t
      set n := ⌈|t|⌉₊
      have hn : |t| ≤ (n : ℝ) := Nat.le_ceil |t|
      have ht_mem : t ∈ Icc (-(n : ℝ)) (n : ℝ) := abs_le.mp hn
      have h0_mem : (0 : ℝ) ∈ Icc (-(n : ℝ)) (n : ℝ) :=
        ⟨neg_nonpos.mpr (Nat.cast_nonneg n), Nat.cast_nonneg n⟩
      have hdist : dist (L x y t) (L x y 0) ≤ (K n : ℝ) * dist t 0 :=
        lipschitzOnWith_iff_dist_le_mul.mp (hK n x y) t ht_mem 0 h0_mem
      rw [Real.dist_eq, Real.dist_eq, sub_zero] at hdist
      have hle : L x y t - L x y 0 ≤ |t| * M n := by
        refine (le_abs_self _).trans (hdist.trans ?_)
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (hK_le_M n) (abs_nonneg t)
      linarith


/-- Convexity of the extended nonnegative risk functional $\mathcal{R}_{L, P}$ when $t \mapsto
L(x, y, t)$ is convex for all $(x, y)$. -/
theorem convex_riskENNReal
    {L : X → Y → ℝ → ℝ} (hL : IsSupervisedLoss L) (hconv : IsConvexLoss L)
    (P : Measure (X × Y)) {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    riskENNReal L P (fun x ↦ a * f x + b * g x) ≤
      ENNReal.ofReal a * riskENNReal L P f + ENNReal.ofReal b * riskENNReal L P g := by
  have hf_meas : Measurable (fun p : X × Y ↦ ENNReal.ofReal (L p.1 p.2 (f p.1))) :=
    ENNReal.measurable_ofReal.comp (hL.measurable_eval hf)
  have hg_meas : Measurable (fun p : X × Y ↦ ENNReal.ofReal (L p.1 p.2 (g p.1))) :=
    ENNReal.measurable_ofReal.comp (hL.measurable_eval hg)
  have hpoint : ∀ p : X × Y,
      ENNReal.ofReal (L p.1 p.2 (a * f p.1 + b * g p.1)) ≤
        ENNReal.ofReal a * ENNReal.ofReal (L p.1 p.2 (f p.1)) +
          ENNReal.ofReal b * ENNReal.ofReal (L p.1 p.2 (g p.1)) := fun p ↦ by
    have hpt := (hconv p.1 p.2).2 (mem_univ (f p.1)) (mem_univ (g p.1)) ha hb hab
    simp only [smul_eq_mul] at hpt
    calc ENNReal.ofReal (L p.1 p.2 (a * f p.1 + b * g p.1))
        ≤ ENNReal.ofReal (a * L p.1 p.2 (f p.1) + b * L p.1 p.2 (g p.1)) :=
          ENNReal.ofReal_le_ofReal hpt
      _ = ENNReal.ofReal a * ENNReal.ofReal (L p.1 p.2 (f p.1)) +
            ENNReal.ofReal b * ENNReal.ofReal (L p.1 p.2 (g p.1)) := by
          rw [ENNReal.ofReal_add (mul_nonneg ha (hL.nonneg p.1 p.2 (f p.1)))
            (mul_nonneg hb (hL.nonneg p.1 p.2 (g p.1))),
            ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb]
  calc riskENNReal L P (fun x ↦ a * f x + b * g x)
      ≤ ∫⁻ p : X × Y,
          (ENNReal.ofReal a * ENNReal.ofReal (L p.1 p.2 (f p.1)) +
            ENNReal.ofReal b * ENNReal.ofReal (L p.1 p.2 (g p.1))) ∂P :=
        lintegral_mono hpoint
    _ = ENNReal.ofReal a * riskENNReal L P f + ENNReal.ofReal b * riskENNReal L P g := by
        rw [lintegral_add_left (hf_meas.const_mul _) _,
          lintegral_const_mul _ hf_meas, lintegral_const_mul _ hg_meas]
        rfl

/-- Convexity of the real-valued risk functional on a convex set `S ⊆ Lp ℝ p (P.map Prod.fst)`
on which the loss is integrable. -/
theorem convexOn_risk_Lp
    {L : X → Y → ℝ → ℝ} (hconv : IsConvexLoss L)
    (P : Measure (X × Y)) {p : ℝ≥0∞} {S : Set (Lp ℝ p (P.map Prod.fst))}
    (hS : Convex ℝ S)
    (hint : ∀ f ∈ S, Integrable (fun q : X × Y ↦ L q.1 q.2 (f q.1)) P) :
    ConvexOn ℝ S (fun f : Lp ℝ p (P.map Prod.fst) ↦ risk L P f) := by
  refine ⟨hS, fun f hf g hg a b ha hb hab ↦ ?_⟩
  have hcoe : (⇑(a • f + b • g) : X → ℝ) =ᵐ[P.map Prod.fst] fun x ↦ a * f x + b * g x := by
    have hadd := Lp.coeFn_add (a • f) (b • g)
    have hsm1 := Lp.coeFn_smul a f
    have hsm2 := Lp.coeFn_smul b g
    filter_upwards [hadd, hsm1, hsm2] with x hx h1 h2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx h1 h2
    rw [hx, h1, h2]
  have hmem : a • f + b • g ∈ S := hS hf hg ha hb hab
  have hrisk_eq : risk L P (⇑(a • f + b • g)) = risk L P (fun x ↦ a * f x + b * g x) :=
    risk_congr_ae L P hcoe
  have h_prod : risk L P (fun x ↦ a * f x + b * g x) ≤ a * risk L P f + b * risk L P g := by
    have hint_comb : Integrable (fun q : X × Y ↦ L q.1 q.2 (a * f q.1 + b * g q.1)) P := by
      have hint_fg := hint (a • f + b • g) hmem
      refine hint_fg.congr ?_
      filter_upwards [ae_of_ae_map (p := fun x ↦ (⇑(a • f + b • g)) x = a * f x + b * g x)
        measurable_fst.aemeasurable hcoe] with q hq
      rw [hq]
    have hint_rhs :
        Integrable (fun q : X × Y ↦ a * L q.1 q.2 (f q.1) + b * L q.1 q.2 (g q.1)) P :=
      ((hint f hf).const_mul a).add ((hint g hg).const_mul b)
    have hle_int : ∫ q : X × Y, L q.1 q.2 (a * f q.1 + b * g q.1) ∂P ≤
        ∫ q : X × Y, (a * L q.1 q.2 (f q.1) + b * L q.1 q.2 (g q.1)) ∂P := by
      refine integral_mono_ae hint_comb hint_rhs ?_
      exact Filter.Eventually.of_forall fun q ↦ by
        simpa [smul_eq_mul] using (hconv q.1 q.2).2 (mem_univ (f q.1)) (mem_univ (g q.1)) ha hb hab
    rw [integral_add ((hint f hf).const_mul a) ((hint g hg).const_mul b),
      integral_const_mul, integral_const_mul] at hle_int
    exact hle_int
  calc risk L P (⇑(a • f + b • g))
      = risk L P (fun x ↦ a * f x + b * g x) := hrisk_eq
    _ ≤ a * risk L P f + b * risk L P g := h_prod
    _ = a • risk L P f + b • risk L P g := by simp [smul_eq_mul]

end BasicRisk

end PaperLib.Statistics
