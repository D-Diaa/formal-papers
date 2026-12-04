module

public import PaperLib.Topology.FixedPoint.Nadler
public import PaperLib.Topology.FixedPoint.Wardowski
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Multivalued Wardowski Contractions, Generalized Ćirić–Acar Gauges, and Integral-Type Extensions

This module develops multivalued Wardowski contraction classes on pseudometric and metric spaces:
Altun multivalued $F$-contractions on $CB(X)$ together with single-valued and logarithmic Nadler
bridges; the Ćirić–Acar generalized multivalued gauge $M_T(x, y)$ and generalized multivalued
$F$-contractions; positive Lebesgue-integrable kernels `IsPositiveIntegralKernel` and Sekman
generalized multivalued integral-type $F$-contractions on $K(X)$ specializing at $\varphi = 1$ to
compact-valued Altun contractions; and `[Nontrivial]` positive, negative, and separating witnesses
on $\mathbb{R}$.

## Main declarations

- `Metric.IsMultivaluedFContractionWith`, `Metric.IsMultivaluedFContraction`,
  `IsFContractionWith.isMultivaluedFContractionWith_singleton`,
  `Metric.IsMultivaluedContractionWith.isMultivaluedFContractionWith_log`: Altun multivalued
  $F$-contractions on pseudometric and metric spaces, single-valued bridges, and logarithmic
  Nadler bridges.
- `Metric.multivaluedCiricMax`, `Metric.IsGenMultivaluedFContractionWith`,
  `Metric.IsGenMultivaluedFContraction`,
  `Metric.IsMultivaluedFContractionWith.isGenMultivaluedFContractionWith`: Ćirić–Acar generalized
  quantity $M_T(x, y)$, generalized multivalued $F$-contractions, and hierarchy bridges from
  Altun contractions.
- `IsPositiveIntegralKernel`, `Metric.IsGenMultivaluedIntegralFContractionWith`,
  `Metric.IsGenMultivaluedIntegralFContraction`,
  `Metric.isGenMultivaluedIntegralFContractionWith_const_one_iff`: positive integral kernels on
  $[0, \infty)$, Sekman generalized multivalued integral-type $F$-contractions, and specialization
  at $\varphi \equiv 1$.
- `Metric.isMultivaluedFContractionWith_Icc_half`,
  `Metric.isGenMultivaluedFContractionWith_step_real`,
  `Metric.not_isGenMultivaluedIntegralFContraction_singleton_real`: `[Nontrivial]` positive,
  negative, and separating witnesses on $\mathbb{R}$.
-/

@[expose] public section

namespace Metric

/-! ### Altun Multivalued $F$-Contractions -/

section MultivaluedFContraction

open Set

variable {X : Type*} {F : ℝ → ℝ} {τ : ℝ} {T : X → Set X}

/-- A multivalued mapping $T : X \to \mathcal{P}(X)$ on a pseudometric space is an *Altun
multivalued $(F, \tau)$-contraction* if $T$ is closed-bounded valued, $F \in \mathcal{F}$,
$\tau > 0$, and $H(Tx, Ty) > 0$ implies $d(x, y) > 0$ and $\tau + F(H(Tx, Ty)) \le F(d(x, y))$. -/
def IsMultivaluedFContractionWith [PseudoMetricSpace X] (F : ℝ → ℝ) (τ : ℝ) (T : X → Set X) :
    Prop :=
  IsClosedBoundedValued T ∧ IsWardowskiFunction F ∧ 0 < τ ∧
    ∀ x y : X, 0 < hausdorffDist (T x) (T y) →
      0 < dist x y ∧ τ + F (hausdorffDist (T x) (T y)) ≤ F (dist x y)

/-- Unfolding identity for `Metric.IsMultivaluedFContractionWith`. -/
lemma isMultivaluedFContractionWith_def [PseudoMetricSpace X] (F : ℝ → ℝ) (τ : ℝ)
    (T : X → Set X) :
    IsMultivaluedFContractionWith F τ T =
      (IsClosedBoundedValued T ∧ IsWardowskiFunction F ∧ 0 < τ ∧
        ∀ x y : X, 0 < hausdorffDist (T x) (T y) →
          0 < dist x y ∧ τ + F (hausdorffDist (T x) (T y)) ≤ F (dist x y)) := rfl

/-- Unfolding characterization of `Metric.IsMultivaluedFContractionWith`. -/
@[grind =]
lemma isMultivaluedFContractionWith_iff [PseudoMetricSpace X] :
    IsMultivaluedFContractionWith F τ T ↔
      IsClosedBoundedValued T ∧ IsWardowskiFunction F ∧ 0 < τ ∧
        ∀ x y : X, 0 < hausdorffDist (T x) (T y) →
          0 < dist x y ∧ τ + F (hausdorffDist (T x) (T y)) ≤ F (dist x y) := Iff.rfl

/-- Every Altun multivalued $(F, \tau)$-contraction is closed-bounded valued. -/
lemma IsMultivaluedFContractionWith.isClosedBoundedValued [PseudoMetricSpace X]
    (h : IsMultivaluedFContractionWith F τ T) : IsClosedBoundedValued T := h.1

/-- The control function $F$ of an Altun multivalued $(F, \tau)$-contraction is in $\mathcal{F}$. -/
lemma IsMultivaluedFContractionWith.isWardowskiFunction [PseudoMetricSpace X]
    (h : IsMultivaluedFContractionWith F τ T) : IsWardowskiFunction F := h.2.1

/-- The shift constant $\tau$ of an Altun multivalued $(F, \tau)$-contraction is positive. -/
lemma IsMultivaluedFContractionWith.tau_pos [PseudoMetricSpace X]
    (h : IsMultivaluedFContractionWith F τ T) : 0 < τ := h.2.2.1

/-- On a pseudometric space, $H(Tx, Ty) > 0$ implies $d(x, y) > 0$. -/
lemma IsMultivaluedFContractionWith.dist_pos_of_hausdorffDist_pos [PseudoMetricSpace X]
    (h : IsMultivaluedFContractionWith F τ T) {x y : X} (hxy : 0 < hausdorffDist (T x) (T y)) :
    0 < dist x y := (h.2.2.2 x y hxy).1

/-- Contractive shift inequality $\tau + F(H(Tx, Ty)) \le F(d(x, y))$ whenever $H(Tx, Ty) > 0$. -/
lemma IsMultivaluedFContractionWith.add_apply_le [PseudoMetricSpace X]
    (h : IsMultivaluedFContractionWith F τ T) {x y : X} (hxy : 0 < hausdorffDist (T x) (T y)) :
    τ + F (hausdorffDist (T x) (T y)) ≤ F (dist x y) := (h.2.2.2 x y hxy).2

/-- Metric-space constructor for `Metric.IsMultivaluedFContractionWith` without $0 < d(x, y)$. -/
lemma IsMultivaluedFContractionWith.of_metricSpace [MetricSpace X]
    (hT_cb : IsClosedBoundedValued T) (hF : IsWardowskiFunction F) (hτ : 0 < τ)
    (hT : ∀ x y : X, 0 < hausdorffDist (T x) (T y) →
      τ + F (hausdorffDist (T x) (T y)) ≤ F (dist x y)) :
    IsMultivaluedFContractionWith F τ T :=
  ⟨hT_cb, hF, hτ, fun x y hxy ↦
    ⟨dist_pos.mpr fun heq ↦ by rw [heq, hausdorffDist_self_zero] at hxy; exact lt_irrefl 0 hxy,
      hT x y hxy⟩⟩

/-- On a metric space, `Metric.IsMultivaluedFContractionWith` drops the $0 < d(x, y)$ guard. -/
theorem isMultivaluedFContractionWith_iff_of_metricSpace [MetricSpace X] :
    IsMultivaluedFContractionWith F τ T ↔
      IsClosedBoundedValued T ∧ IsWardowskiFunction F ∧ 0 < τ ∧
        ∀ x y : X, 0 < hausdorffDist (T x) (T y) →
          τ + F (hausdorffDist (T x) (T y)) ≤ F (dist x y) :=
  ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.1, fun x y hxy ↦ (h.2.2.2 x y hxy).2⟩,
    fun ⟨hT_cb, hF, hτ, hT⟩ ↦ IsMultivaluedFContractionWith.of_metricSpace hT_cb hF hτ hT⟩

/-- Strictly decreases positive Hausdorff distances:
$0 < H(Tx, Ty) \implies H(Tx, Ty) < d(x, y)$. -/
lemma IsMultivaluedFContractionWith.hausdorffDist_lt_of_pos [PseudoMetricSpace X]
    (h : IsMultivaluedFContractionWith F τ T) {x y : X} (hxy : 0 < hausdorffDist (T x) (T y)) :
    hausdorffDist (T x) (T y) < dist x y :=
  h.isWardowskiFunction.lt_of_add_le h.tau_pos (h.add_apply_le hxy) hxy
    (h.dist_pos_of_hausdorffDist_pos hxy)

/-- Every Altun multivalued $(F, \tau)$-contraction is Hausdorff $1$-Lipschitz. -/
lemma IsMultivaluedFContractionWith.hausdorffDist_le [PseudoMetricSpace X]
    (h : IsMultivaluedFContractionWith F τ T) (x y : X) : hausdorffDist (T x) (T y) ≤ dist x y := by
  rcases eq_or_lt_of_le (hausdorffDist_nonneg : 0 ≤ hausdorffDist (T x) (T y)) with h0 | hpos
  · rw [← h0]; exact dist_nonneg
  · exact (h.hausdorffDist_lt_of_pos hpos).le

/-- Congruence of `Metric.IsMultivaluedFContractionWith` on $(0, \infty)$. -/
theorem IsMultivaluedFContractionWith.congr [PseudoMetricSpace X] {F₁ F₂ : ℝ → ℝ}
    (h : IsMultivaluedFContractionWith F₁ τ T) (heq : EqOn F₁ F₂ (Ioi 0)) :
    IsMultivaluedFContractionWith F₂ τ T :=
  ⟨h.isClosedBoundedValued, h.isWardowskiFunction.congr heq, h.tau_pos, fun x y hxy ↦ by
    have hpos := h.dist_pos_of_hausdorffDist_pos hxy
    have hle := h.add_apply_le hxy
    exact ⟨hpos, by rwa [← heq hxy, ← heq hpos]⟩⟩

/-- Agreement on $(0, \infty)$ preserves `Metric.IsMultivaluedFContractionWith`. -/
theorem isMultivaluedFContractionWith_congr [PseudoMetricSpace X] {F₁ F₂ : ℝ → ℝ}
    (heq : EqOn F₁ F₂ (Ioi 0)) :
    IsMultivaluedFContractionWith F₁ τ T ↔ IsMultivaluedFContractionWith F₂ τ T :=
  ⟨fun h ↦ h.congr heq, fun h ↦ h.congr heq.symm⟩

/-- A mapping $T : X \to \mathcal{P}(X)$ is an *Altun multivalued $F$-contraction* if some
$\tau > 0$ witnesses `Metric.IsMultivaluedFContractionWith F τ T`. -/
def IsMultivaluedFContraction [PseudoMetricSpace X] (F : ℝ → ℝ) (T : X → Set X) : Prop :=
  ∃ τ, IsMultivaluedFContractionWith F τ T

/-- Unfolding identity for `Metric.IsMultivaluedFContraction`. -/
lemma isMultivaluedFContraction_def [PseudoMetricSpace X] (F : ℝ → ℝ) (T : X → Set X) :
    IsMultivaluedFContraction F T = (∃ τ, IsMultivaluedFContractionWith F τ T) := rfl

/-- Unfolding characterization of `Metric.IsMultivaluedFContraction`. -/
@[grind =]
lemma isMultivaluedFContraction_iff [PseudoMetricSpace X] :
    IsMultivaluedFContraction F T ↔ ∃ τ, IsMultivaluedFContractionWith F τ T := Iff.rfl

/-- Every `Metric.IsMultivaluedFContractionWith F τ T` is a `Metric.IsMultivaluedFContraction`. -/
lemma IsMultivaluedFContractionWith.isMultivaluedFContraction [PseudoMetricSpace X]
    (h : IsMultivaluedFContractionWith F τ T) : IsMultivaluedFContraction F T := ⟨τ, h⟩

/-- Every Altun multivalued $F$-contraction is closed-bounded valued. -/
lemma IsMultivaluedFContraction.isClosedBoundedValued [PseudoMetricSpace X]
    (h : IsMultivaluedFContraction F T) : IsClosedBoundedValued T :=
  let ⟨_, hτ⟩ := isMultivaluedFContraction_iff.mp h; hτ.isClosedBoundedValued

/-- The control function $F$ of an Altun multivalued $F$-contraction is in $\mathcal{F}$. -/
lemma IsMultivaluedFContraction.isWardowskiFunction [PseudoMetricSpace X]
    (h : IsMultivaluedFContraction F T) : IsWardowskiFunction F :=
  let ⟨_, hτ⟩ := isMultivaluedFContraction_iff.mp h; hτ.isWardowskiFunction

/-- Every Altun multivalued $F$-contraction is Hausdorff $1$-Lipschitz. -/
lemma IsMultivaluedFContraction.hausdorffDist_le [PseudoMetricSpace X]
    (h : IsMultivaluedFContraction F T) (x y : X) : hausdorffDist (T x) (T y) ≤ dist x y :=
  let ⟨_, hτ⟩ := isMultivaluedFContraction_iff.mp h; hτ.hausdorffDist_le x y

/-- Metric-space constructor for `Metric.IsMultivaluedFContraction` without $0 < d(x, y)$. -/
lemma IsMultivaluedFContraction.of_metricSpace [MetricSpace X]
    (hT_cb : IsClosedBoundedValued T) (hF : IsWardowskiFunction F) {τ : ℝ} (hτ : 0 < τ)
    (hT : ∀ x y : X, 0 < hausdorffDist (T x) (T y) →
      τ + F (hausdorffDist (T x) (T y)) ≤ F (dist x y)) :
    IsMultivaluedFContraction F T :=
  ⟨τ, IsMultivaluedFContractionWith.of_metricSpace hT_cb hF hτ hT⟩

/-- Metric-space characterization of `Metric.IsMultivaluedFContraction`. -/
theorem isMultivaluedFContraction_iff_of_metricSpace [MetricSpace X] :
    IsMultivaluedFContraction F T ↔
      IsClosedBoundedValued T ∧ IsWardowskiFunction F ∧ ∃ τ > 0,
        ∀ x y : X, 0 < hausdorffDist (T x) (T y) →
          τ + F (hausdorffDist (T x) (T y)) ≤ F (dist x y) := by
  refine ⟨fun h ↦ ?_,
    fun ⟨hT_cb, hF, τ, hτ, hT⟩ ↦ IsMultivaluedFContraction.of_metricSpace hT_cb hF hτ hT⟩
  obtain ⟨τ, hτ⟩ := isMultivaluedFContraction_iff.mp h
  exact ⟨hτ.isClosedBoundedValued, hτ.isWardowskiFunction, τ, hτ.tau_pos,
    fun x y hxy ↦ hτ.add_apply_le hxy⟩

/-- Congruence of `Metric.IsMultivaluedFContraction` on $(0, \infty)$. -/
theorem IsMultivaluedFContraction.congr [PseudoMetricSpace X] {F₁ F₂ : ℝ → ℝ}
    (h : IsMultivaluedFContraction F₁ T) (heq : EqOn F₁ F₂ (Ioi 0)) :
    IsMultivaluedFContraction F₂ T :=
  let ⟨_, hτ⟩ := isMultivaluedFContraction_iff.mp h; ⟨_, hτ.congr heq⟩

/-- Agreement on $(0, \infty)$ preserves `Metric.IsMultivaluedFContraction`. -/
theorem isMultivaluedFContraction_congr [PseudoMetricSpace X] {F₁ F₂ : ℝ → ℝ}
    (heq : EqOn F₁ F₂ (Ioi 0)) :
    IsMultivaluedFContraction F₁ T ↔ IsMultivaluedFContraction F₂ T :=
  ⟨fun h ↦ h.congr heq, fun h ↦ h.congr heq.symm⟩

/-- Single-valued bridge: every Wardowski $(F, \tau)$-contraction $f : X \to X$ on a $T_1$
pseudometric space induces an Altun multivalued $(F, \tau)$-contraction $x \mapsto \{f(x)\}$. -/
theorem _root_.IsFContractionWith.isMultivaluedFContractionWith_singleton
    [PseudoMetricSpace X] [T1Space X] {f : X → X} (h : IsFContractionWith F τ f) :
    IsMultivaluedFContractionWith F τ (fun x ↦ {f x}) := by
  refine ⟨isClosedBoundedValued_singleton f, h.isWardowskiFunction, h.tau_pos, fun x y hxy ↦ ?_⟩
  rw [hausdorffDist_singleton] at hxy ⊢
  exact ⟨h.dist_pos_of_apply_pos hxy, h.add_apply_le hxy⟩

/-- Single-valued bridge: every Wardowski $F$-contraction $f : X \to X$ on a $T_1$ pseudometric
space induces an Altun multivalued $F$-contraction $x \mapsto \{f(x)\}$. -/
theorem _root_.IsFContraction.isMultivaluedFContraction_singleton
    [PseudoMetricSpace X] [T1Space X] {f : X → X} (h : IsFContraction F f) :
    IsMultivaluedFContraction F (fun x ↦ {f x}) :=
  let ⟨_, hτ⟩ := isFContraction_iff.mp h
  hτ.isMultivaluedFContractionWith_singleton.isMultivaluedFContraction

/-- Nadler-to-Altun logarithmic bridge: every multivalued contraction with constant $L \in [0, 1)$
on a pseudometric space is an Altun multivalued $(\ln, -\ln(\max(L, 1/2)))$-contraction. -/
theorem IsMultivaluedContractionWith.isMultivaluedFContractionWith_log [PseudoMetricSpace X]
    {L : ℝ} (hT : IsMultivaluedContractionWith L T) :
    IsMultivaluedFContractionWith Real.log (-Real.log (max L (1 / 2))) T := by
  have hc_pos : (0 : ℝ) < max L (1 / 2) := lt_max_of_lt_right (by norm_num)
  have hc_lt : max L (1 / 2) < 1 := max_lt hT.lt_one (by norm_num)
  refine ⟨hT.isClosedBoundedValued, isWardowskiFunction_real_log,
    neg_pos.mpr (Real.log_neg hc_pos hc_lt), fun x y hxy ↦ ?_⟩
  have hle : hausdorffDist (T x) (T y) ≤ max L (1 / 2) * dist x y :=
    (hT.hausdorffDist_le_mul x y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
  have hdist_pos : 0 < dist x y := by
    by_contra hle0
    have hnonpos : max L (1 / 2) * dist x y ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hc_pos.le (not_lt.mp hle0)
    linarith
  have hlog := Real.log_le_log hxy hle
  rw [Real.log_mul hc_pos.ne' hdist_pos.ne'] at hlog
  exact ⟨hdist_pos, by linarith⟩

/-- Nadler-to-Altun logarithmic bridge: every multivalued contraction on a pseudometric space is an
Altun multivalued $\ln$-contraction. -/
theorem IsMultivaluedContraction.isMultivaluedFContraction_log [PseudoMetricSpace X]
    (hT : IsMultivaluedContraction T) : IsMultivaluedFContraction Real.log T :=
  let ⟨_, hL⟩ := isMultivaluedContraction_iff.mp hT
  hL.isMultivaluedFContractionWith_log.isMultivaluedFContraction

end MultivaluedFContraction

/-! ### Ćirić–Acar Generalized Quantity and Generalized Multivalued $F$-Contractions -/

section GenMultivaluedFContraction

open Set

variable {X : Type*} {F : ℝ → ℝ} {τ : ℝ} {T : X → Set X}

/-- The Ćirić–Acar generalized multivalued quantity
$M_T(x, y) = \max\{d(x, y), D(x, Tx), D(y, Ty), \tfrac{1}{2}(D(x, Ty) + D(y, Tx))\}$. -/
noncomputable def multivaluedCiricMax [PseudoMetricSpace X] (T : X → Set X) (x y : X) : ℝ :=
  max (dist x y) (max (infDist x (T x)) (max (infDist y (T y))
    ((infDist x (T y) + infDist y (T x)) / 2)))

/-- Unfolding identity for `Metric.multivaluedCiricMax`. -/
lemma multivaluedCiricMax_def [PseudoMetricSpace X] (T : X → Set X) (x y : X) :
    multivaluedCiricMax T x y =
      max (dist x y) (max (infDist x (T x)) (max (infDist y (T y))
        ((infDist x (T y) + infDist y (T x)) / 2))) := rfl

/-- Evaluation formula for `Metric.multivaluedCiricMax`. -/
@[grind =]
lemma multivaluedCiricMax_apply [PseudoMetricSpace X] (T : X → Set X) (x y : X) :
    multivaluedCiricMax T x y =
      max (dist x y) (max (infDist x (T x)) (max (infDist y (T y))
        ((infDist x (T y) + infDist y (T x)) / 2))) := rfl

/-- Nonnegativity of `Metric.multivaluedCiricMax`. -/
lemma multivaluedCiricMax_nonneg [PseudoMetricSpace X] (T : X → Set X) (x y : X) :
    0 ≤ multivaluedCiricMax T x y := dist_nonneg.trans (le_max_left _ _)

/-- Lower bound $d(x, y) \le M_T(x, y)$. -/
lemma dist_le_multivaluedCiricMax [PseudoMetricSpace X] (T : X → Set X) (x y : X) :
    dist x y ≤ multivaluedCiricMax T x y := le_max_left _ _

/-- Lower bound $D(x, Tx) \le M_T(x, y)$. -/
lemma infDist_left_le_multivaluedCiricMax [PseudoMetricSpace X] (T : X → Set X) (x y : X) :
    infDist x (T x) ≤ multivaluedCiricMax T x y := (le_max_left _ _).trans (le_max_right _ _)

/-- Lower bound $D(y, Ty) \le M_T(x, y)$. -/
lemma infDist_right_le_multivaluedCiricMax [PseudoMetricSpace X] (T : X → Set X) (x y : X) :
    infDist y (T y) ≤ multivaluedCiricMax T x y :=
  ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)

/-- Lower bound $\tfrac{1}{2}(D(x, Ty) + D(y, Tx)) \le M_T(x, y)$. -/
lemma infDist_avg_le_multivaluedCiricMax [PseudoMetricSpace X] (T : X → Set X) (x y : X) :
    (infDist x (T y) + infDist y (T x)) / 2 ≤ multivaluedCiricMax T x y :=
  ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)

/-- Upper-bound equivalence for `Metric.multivaluedCiricMax`. -/
lemma multivaluedCiricMax_le_iff [PseudoMetricSpace X] {x y : X} {r : ℝ} :
    multivaluedCiricMax T x y ≤ r ↔
      dist x y ≤ r ∧ infDist x (T x) ≤ r ∧ infDist y (T y) ≤ r ∧
        (infDist x (T y) + infDist y (T x)) / 2 ≤ r := by
  simp only [multivaluedCiricMax_apply, max_le_iff]

/-- Symmetry of the Ćirić–Acar quantity: $M_T(x, y) = M_T(y, x)$. -/
theorem multivaluedCiricMax_comm [PseudoMetricSpace X] (T : X → Set X) (x y : X) :
    multivaluedCiricMax T x y = multivaluedCiricMax T y x := by
  refine le_antisymm ?_ ?_ <;>
  · rw [multivaluedCiricMax_le_iff, dist_comm, add_comm]
    exact ⟨dist_le_multivaluedCiricMax _ _ _, infDist_right_le_multivaluedCiricMax _ _ _,
      infDist_left_le_multivaluedCiricMax _ _ _, infDist_avg_le_multivaluedCiricMax _ _ _⟩

/-- Diagonal collapse $M_T(x, x) = D(x, Tx)$. -/
@[simp]
theorem multivaluedCiricMax_self_eq_infDist [PseudoMetricSpace X] (T : X → Set X) (x : X) :
    multivaluedCiricMax T x x = infDist x (T x) := by
  refine le_antisymm ?_ (infDist_left_le_multivaluedCiricMax T x x)
  rw [multivaluedCiricMax_le_iff, dist_self]
  exact ⟨infDist_nonneg, le_rfl, le_rfl, by linarith⟩

/-- Singleton simplification for `Metric.multivaluedCiricMax`. -/
@[simp]
theorem multivaluedCiricMax_singleton_eq [PseudoMetricSpace X] (f : X → X) (x y : X) :
    multivaluedCiricMax (fun z ↦ {f z}) x y =
      max (dist x y) (max (dist x (f x)) (max (dist y (f y))
        ((dist x (f y) + dist y (f x)) / 2))) := by
  simp only [multivaluedCiricMax_apply, infDist_singleton]

/-- A multivalued mapping $T : X \to \mathcal{P}(X)$ on a pseudometric space is a *generalized
multivalued $(F, \tau)$-contraction* if $T$ is closed-bounded valued, $F \in \mathcal{F}$,
$\tau > 0$, and $H(Tx, Ty) > 0$ implies $M_T(x, y) > 0$ and
$\tau + F(H(Tx, Ty)) \le F(M_T(x, y))$. -/
def IsGenMultivaluedFContractionWith [PseudoMetricSpace X] (F : ℝ → ℝ) (τ : ℝ) (T : X → Set X) :
    Prop :=
  IsClosedBoundedValued T ∧ IsWardowskiFunction F ∧ 0 < τ ∧
    ∀ x y : X, 0 < hausdorffDist (T x) (T y) →
      0 < multivaluedCiricMax T x y ∧
        τ + F (hausdorffDist (T x) (T y)) ≤ F (multivaluedCiricMax T x y)

/-- Unfolding identity for `Metric.IsGenMultivaluedFContractionWith`. -/
lemma isGenMultivaluedFContractionWith_def [PseudoMetricSpace X] (F : ℝ → ℝ) (τ : ℝ)
    (T : X → Set X) :
    IsGenMultivaluedFContractionWith F τ T =
      (IsClosedBoundedValued T ∧ IsWardowskiFunction F ∧ 0 < τ ∧
        ∀ x y : X, 0 < hausdorffDist (T x) (T y) →
          0 < multivaluedCiricMax T x y ∧
            τ + F (hausdorffDist (T x) (T y)) ≤ F (multivaluedCiricMax T x y)) := rfl

/-- Unfolding characterization of `Metric.IsGenMultivaluedFContractionWith`. -/
@[grind =]
lemma isGenMultivaluedFContractionWith_iff [PseudoMetricSpace X] :
    IsGenMultivaluedFContractionWith F τ T ↔
      IsClosedBoundedValued T ∧ IsWardowskiFunction F ∧ 0 < τ ∧
        ∀ x y : X, 0 < hausdorffDist (T x) (T y) →
          0 < multivaluedCiricMax T x y ∧
            τ + F (hausdorffDist (T x) (T y)) ≤ F (multivaluedCiricMax T x y) := Iff.rfl

/-- Every generalized multivalued $(F, \tau)$-contraction is closed-bounded valued. -/
lemma IsGenMultivaluedFContractionWith.isClosedBoundedValued [PseudoMetricSpace X]
    (h : IsGenMultivaluedFContractionWith F τ T) : IsClosedBoundedValued T := h.1

/-- The control function $F$ of a generalized multivalued $(F, \tau)$-contraction is in
$\mathcal{F}$. -/
lemma IsGenMultivaluedFContractionWith.isWardowskiFunction [PseudoMetricSpace X]
    (h : IsGenMultivaluedFContractionWith F τ T) : IsWardowskiFunction F := h.2.1

/-- The shift constant $\tau$ of a generalized multivalued $(F, \tau)$-contraction is positive. -/
lemma IsGenMultivaluedFContractionWith.tau_pos [PseudoMetricSpace X]
    (h : IsGenMultivaluedFContractionWith F τ T) : 0 < τ := h.2.2.1

/-- Positivity of $M_T(x, y)$ whenever $H(Tx, Ty) > 0$. -/
lemma IsGenMultivaluedFContractionWith.multivaluedCiricMax_pos_of_hausdorffDist_pos
    [PseudoMetricSpace X] (h : IsGenMultivaluedFContractionWith F τ T) {x y : X}
    (hxy : 0 < hausdorffDist (T x) (T y)) : 0 < multivaluedCiricMax T x y := (h.2.2.2 x y hxy).1

/-- Contractive shift inequality $\tau + F(H(Tx, Ty)) \le F(M_T(x, y))$ whenever $H(Tx, Ty) > 0$. -/
lemma IsGenMultivaluedFContractionWith.add_apply_le [PseudoMetricSpace X]
    (h : IsGenMultivaluedFContractionWith F τ T) {x y : X} (hxy : 0 < hausdorffDist (T x) (T y)) :
    τ + F (hausdorffDist (T x) (T y)) ≤ F (multivaluedCiricMax T x y) := (h.2.2.2 x y hxy).2

/-- Metric-space constructor for `Metric.IsGenMultivaluedFContractionWith` without
$0 < M_T(x, y)$. -/
lemma IsGenMultivaluedFContractionWith.of_metricSpace [MetricSpace X]
    (hT_cb : IsClosedBoundedValued T) (hF : IsWardowskiFunction F) (hτ : 0 < τ)
    (hT : ∀ x y : X, 0 < hausdorffDist (T x) (T y) →
      τ + F (hausdorffDist (T x) (T y)) ≤ F (multivaluedCiricMax T x y)) :
    IsGenMultivaluedFContractionWith F τ T := by
  refine ⟨hT_cb, hF, hτ, fun x y hxy ↦ ⟨?_, hT x y hxy⟩⟩
  have hdist : 0 < dist x y :=
    dist_pos.mpr fun heq ↦ by rw [heq, hausdorffDist_self_zero] at hxy; exact lt_irrefl 0 hxy
  exact lt_of_lt_of_le hdist (dist_le_multivaluedCiricMax T x y)

/-- On a metric space, `Metric.IsGenMultivaluedFContractionWith` drops the $0 < M_T(x, y)$ guard. -/
theorem isGenMultivaluedFContractionWith_iff_of_metricSpace [MetricSpace X] :
    IsGenMultivaluedFContractionWith F τ T ↔
      IsClosedBoundedValued T ∧ IsWardowskiFunction F ∧ 0 < τ ∧
        ∀ x y : X, 0 < hausdorffDist (T x) (T y) →
          τ + F (hausdorffDist (T x) (T y)) ≤ F (multivaluedCiricMax T x y) :=
  ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.1, fun x y hxy ↦ (h.2.2.2 x y hxy).2⟩,
    fun ⟨hT_cb, hF, hτ, hT⟩ ↦ IsGenMultivaluedFContractionWith.of_metricSpace hT_cb hF hτ hT⟩

/-- Every generalized multivalued $(F, \tau)$-contraction gives $H(Tx, Ty) < M_T(x, y)$ when
$H(Tx, Ty) > 0$. -/
lemma IsGenMultivaluedFContractionWith.hausdorffDist_lt_of_pos [PseudoMetricSpace X]
    (h : IsGenMultivaluedFContractionWith F τ T) {x y : X} (hxy : 0 < hausdorffDist (T x) (T y)) :
    hausdorffDist (T x) (T y) < multivaluedCiricMax T x y :=
  h.isWardowskiFunction.lt_of_add_le h.tau_pos (h.add_apply_le hxy) hxy
    (h.multivaluedCiricMax_pos_of_hausdorffDist_pos hxy)

/-- Every generalized multivalued $(F, \tau)$-contraction satisfies $H(Tx, Ty) \le M_T(x, y)$. -/
lemma IsGenMultivaluedFContractionWith.hausdorffDist_le [PseudoMetricSpace X]
    (h : IsGenMultivaluedFContractionWith F τ T) (x y : X) :
    hausdorffDist (T x) (T y) ≤ multivaluedCiricMax T x y := by
  rcases eq_or_lt_of_le (hausdorffDist_nonneg : 0 ≤ hausdorffDist (T x) (T y)) with h0 | hpos
  · rw [← h0]; exact multivaluedCiricMax_nonneg T x y
  · exact (h.hausdorffDist_lt_of_pos hpos).le

/-- Congruence of `Metric.IsGenMultivaluedFContractionWith` on $(0, \infty)$. -/
theorem IsGenMultivaluedFContractionWith.congr [PseudoMetricSpace X] {F₁ F₂ : ℝ → ℝ}
    (h : IsGenMultivaluedFContractionWith F₁ τ T) (heq : EqOn F₁ F₂ (Ioi 0)) :
    IsGenMultivaluedFContractionWith F₂ τ T :=
  ⟨h.isClosedBoundedValued, h.isWardowskiFunction.congr heq, h.tau_pos, fun x y hxy ↦ by
    have hpos := h.multivaluedCiricMax_pos_of_hausdorffDist_pos hxy
    have hle := h.add_apply_le hxy
    exact ⟨hpos, by rwa [← heq hxy, ← heq hpos]⟩⟩

/-- Agreement on $(0, \infty)$ preserves `Metric.IsGenMultivaluedFContractionWith`. -/
theorem isGenMultivaluedFContractionWith_congr [PseudoMetricSpace X] {F₁ F₂ : ℝ → ℝ}
    (heq : EqOn F₁ F₂ (Ioi 0)) :
    IsGenMultivaluedFContractionWith F₁ τ T ↔ IsGenMultivaluedFContractionWith F₂ τ T :=
  ⟨fun h ↦ h.congr heq, fun h ↦ h.congr heq.symm⟩

/-- A mapping $T : X \to \mathcal{P}(X)$ is a *generalized multivalued $F$-contraction* if some
$\tau > 0$ witnesses `Metric.IsGenMultivaluedFContractionWith F τ T`. -/
def IsGenMultivaluedFContraction [PseudoMetricSpace X] (F : ℝ → ℝ) (T : X → Set X) : Prop :=
  ∃ τ, IsGenMultivaluedFContractionWith F τ T

/-- Unfolding identity for `Metric.IsGenMultivaluedFContraction`. -/
lemma isGenMultivaluedFContraction_def [PseudoMetricSpace X] (F : ℝ → ℝ) (T : X → Set X) :
    IsGenMultivaluedFContraction F T = (∃ τ, IsGenMultivaluedFContractionWith F τ T) := rfl

/-- Unfolding characterization of `Metric.IsGenMultivaluedFContraction`. -/
@[grind =]
lemma isGenMultivaluedFContraction_iff [PseudoMetricSpace X] :
    IsGenMultivaluedFContraction F T ↔ ∃ τ, IsGenMultivaluedFContractionWith F τ T := Iff.rfl

/-- Every `Metric.IsGenMultivaluedFContractionWith` is a `Metric.IsGenMultivaluedFContraction`. -/
lemma IsGenMultivaluedFContractionWith.isGenMultivaluedFContraction [PseudoMetricSpace X]
    (h : IsGenMultivaluedFContractionWith F τ T) : IsGenMultivaluedFContraction F T := ⟨τ, h⟩

/-- Every generalized multivalued $F$-contraction is closed-bounded valued. -/
lemma IsGenMultivaluedFContraction.isClosedBoundedValued [PseudoMetricSpace X]
    (h : IsGenMultivaluedFContraction F T) : IsClosedBoundedValued T :=
  let ⟨_, hτ⟩ := isGenMultivaluedFContraction_iff.mp h; hτ.isClosedBoundedValued

/-- The control function $F$ of a generalized multivalued $F$-contraction is in $\mathcal{F}$. -/
lemma IsGenMultivaluedFContraction.isWardowskiFunction [PseudoMetricSpace X]
    (h : IsGenMultivaluedFContraction F T) : IsWardowskiFunction F :=
  let ⟨_, hτ⟩ := isGenMultivaluedFContraction_iff.mp h; hτ.isWardowskiFunction

/-- Every generalized multivalued $F$-contraction satisfies $H(Tx, Ty) \le M_T(x, y)$. -/
lemma IsGenMultivaluedFContraction.hausdorffDist_le [PseudoMetricSpace X]
    (h : IsGenMultivaluedFContraction F T) (x y : X) :
    hausdorffDist (T x) (T y) ≤ multivaluedCiricMax T x y :=
  let ⟨_, hτ⟩ := isGenMultivaluedFContraction_iff.mp h; hτ.hausdorffDist_le x y

/-- Metric-space constructor for `Metric.IsGenMultivaluedFContraction` without $0 < M_T(x, y)$. -/
lemma IsGenMultivaluedFContraction.of_metricSpace [MetricSpace X]
    (hT_cb : IsClosedBoundedValued T) (hF : IsWardowskiFunction F) {τ : ℝ} (hτ : 0 < τ)
    (hT : ∀ x y : X, 0 < hausdorffDist (T x) (T y) →
      τ + F (hausdorffDist (T x) (T y)) ≤ F (multivaluedCiricMax T x y)) :
    IsGenMultivaluedFContraction F T :=
  ⟨τ, IsGenMultivaluedFContractionWith.of_metricSpace hT_cb hF hτ hT⟩

/-- Metric-space characterization of `Metric.IsGenMultivaluedFContraction`. -/
theorem isGenMultivaluedFContraction_iff_of_metricSpace [MetricSpace X] :
    IsGenMultivaluedFContraction F T ↔
      IsClosedBoundedValued T ∧ IsWardowskiFunction F ∧ ∃ τ > 0,
        ∀ x y : X, 0 < hausdorffDist (T x) (T y) →
          τ + F (hausdorffDist (T x) (T y)) ≤ F (multivaluedCiricMax T x y) := by
  refine ⟨fun h ↦ ?_,
    fun ⟨hT_cb, hF, τ, hτ, hT⟩ ↦ IsGenMultivaluedFContraction.of_metricSpace hT_cb hF hτ hT⟩
  obtain ⟨τ, hτ⟩ := isGenMultivaluedFContraction_iff.mp h
  exact ⟨hτ.isClosedBoundedValued, hτ.isWardowskiFunction, τ, hτ.tau_pos,
    fun x y hxy ↦ hτ.add_apply_le hxy⟩

/-- Congruence of `Metric.IsGenMultivaluedFContraction` on $(0, \infty)$. -/
theorem IsGenMultivaluedFContraction.congr [PseudoMetricSpace X] {F₁ F₂ : ℝ → ℝ}
    (h : IsGenMultivaluedFContraction F₁ T) (heq : EqOn F₁ F₂ (Ioi 0)) :
    IsGenMultivaluedFContraction F₂ T :=
  let ⟨_, hτ⟩ := isGenMultivaluedFContraction_iff.mp h; ⟨_, hτ.congr heq⟩

/-- Agreement on $(0, \infty)$ preserves `Metric.IsGenMultivaluedFContraction`. -/
theorem isGenMultivaluedFContraction_congr [PseudoMetricSpace X] {F₁ F₂ : ℝ → ℝ}
    (heq : EqOn F₁ F₂ (Ioi 0)) :
    IsGenMultivaluedFContraction F₁ T ↔ IsGenMultivaluedFContraction F₂ T :=
  ⟨fun h ↦ h.congr heq, fun h ↦ h.congr heq.symm⟩

/-- Hierarchy bridge: every Altun multivalued $(F, \tau)$-contraction is a generalized multivalued
$(F, \tau)$-contraction. -/
theorem IsMultivaluedFContractionWith.isGenMultivaluedFContractionWith [PseudoMetricSpace X]
    (h : IsMultivaluedFContractionWith F τ T) : IsGenMultivaluedFContractionWith F τ T := by
  refine ⟨h.isClosedBoundedValued, h.isWardowskiFunction, h.tau_pos, fun x y hxy ↦ ?_⟩
  have hd : 0 < dist x y := h.dist_pos_of_hausdorffDist_pos hxy
  have hM : 0 < multivaluedCiricMax T x y := lt_of_lt_of_le hd (dist_le_multivaluedCiricMax T x y)
  have hF_mono : F (dist x y) ≤ F (multivaluedCiricMax T x y) :=
    (h.isWardowskiFunction.le_iff_le hd hM).mpr (dist_le_multivaluedCiricMax T x y)
  exact ⟨hM, (h.add_apply_le hxy).trans hF_mono⟩

/-- Hierarchy bridge: every Altun multivalued $F$-contraction is a generalized multivalued
$F$-contraction. -/
theorem IsMultivaluedFContraction.isGenMultivaluedFContraction [PseudoMetricSpace X]
    (h : IsMultivaluedFContraction F T) : IsGenMultivaluedFContraction F T :=
  let ⟨_, hτ⟩ := isMultivaluedFContraction_iff.mp h
  hτ.isGenMultivaluedFContractionWith.isGenMultivaluedFContraction

end GenMultivaluedFContraction

end Metric

/-! ### Positive Integral Kernels and Sekman Integral-Type Extensions -/

section PositiveIntegralKernel

open Filter MeasureTheory Set

variable {φ : ℝ → ℝ}

/-- A function $\varphi : \mathbb{R} \to \mathbb{R}$ is a *positive integral kernel* on
$[0, \infty)$ if it is interval-integrable on $[0, a]$ for $a \ge 0$, nonnegative on $[0, \infty)$,
and satisfies $\int_0^\varepsilon \varphi(t)\,dt > 0$ for all $\varepsilon > 0$. -/
def IsPositiveIntegralKernel (φ : ℝ → ℝ) : Prop :=
  (∀ a : ℝ, 0 ≤ a → IntervalIntegrable φ volume 0 a) ∧
    (∀ t : ℝ, 0 ≤ t → 0 ≤ φ t) ∧
    (∀ ε : ℝ, 0 < ε → 0 < ∫ t in (0 : ℝ)..ε, φ t)

/-- Unfolding identity for `IsPositiveIntegralKernel`. -/
lemma isPositiveIntegralKernel_def (φ : ℝ → ℝ) :
    IsPositiveIntegralKernel φ =
      ((∀ a : ℝ, 0 ≤ a → IntervalIntegrable φ volume 0 a) ∧
        (∀ t : ℝ, 0 ≤ t → 0 ≤ φ t) ∧
        (∀ ε : ℝ, 0 < ε → 0 < ∫ t in (0 : ℝ)..ε, φ t)) := rfl

/-- Unfolding characterization of `IsPositiveIntegralKernel`. -/
@[grind =]
lemma isPositiveIntegralKernel_iff :
    IsPositiveIntegralKernel φ ↔
      (∀ a : ℝ, 0 ≤ a → IntervalIntegrable φ volume 0 a) ∧
        (∀ t : ℝ, 0 ≤ t → 0 ≤ φ t) ∧
        (∀ ε : ℝ, 0 < ε → 0 < ∫ t in (0 : ℝ)..ε, φ t) := Iff.rfl

/-- Every positive integral kernel is interval-integrable on $[0, a]$ for $a \ge 0$. -/
lemma IsPositiveIntegralKernel.intervalIntegrable (hφ : IsPositiveIntegralKernel φ) {a : ℝ}
    (ha : 0 ≤ a) : IntervalIntegrable φ volume 0 a := hφ.1 a ha

/-- Every positive integral kernel is nonnegative on $[0, \infty)$. -/
lemma IsPositiveIntegralKernel.nonneg (hφ : IsPositiveIntegralKernel φ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ φ t := hφ.2.1 t ht

/-- For every $\varepsilon > 0$, $\int_0^\varepsilon \varphi(t)\,dt > 0$. -/
lemma IsPositiveIntegralKernel.integral_pos (hφ : IsPositiveIntegralKernel φ) {ε : ℝ}
    (hε : 0 < ε) : 0 < ∫ t in (0 : ℝ)..ε, φ t := hφ.2.2 ε hε

/-- A positive integral kernel is interval-integrable on $[a, b]$ whenever $0 \le a \le b$. -/
theorem IsPositiveIntegralKernel.intervalIntegrable_of_nonneg (hφ : IsPositiveIntegralKernel φ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : IntervalIntegrable φ volume a b :=
  (hφ.intervalIntegrable ha).symm.trans (hφ.intervalIntegrable (ha.trans hab))

/-- For $a \ge 0$, $\int_0^a \varphi(t)\,dt \ge 0$. -/
theorem IsPositiveIntegralKernel.integral_nonneg (hφ : IsPositiveIntegralKernel φ) {a : ℝ}
    (ha : 0 ≤ a) : 0 ≤ ∫ t in (0 : ℝ)..a, φ t :=
  intervalIntegral.integral_nonneg ha fun _ ht ↦ hφ.nonneg ht.1

/-- Monotonicity of $\int_0^a \varphi(t)\,dt$ for $0 \le a \le b$. -/
theorem IsPositiveIntegralKernel.integral_mono (hφ : IsPositiveIntegralKernel φ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) : (∫ t in (0 : ℝ)..a, φ t) ≤ ∫ t in (0 : ℝ)..b, φ t :=
  intervalIntegral.integral_mono_interval le_rfl ha hab
    ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun _ ht ↦ hφ.nonneg ht.1.le))
    (hφ.intervalIntegrable (ha.trans hab))

/-- Order reflection for positive integral kernels: $0 \le b$ and
$\int_0^a \varphi < \int_0^b \varphi$ imply $a < b$. -/
theorem IsPositiveIntegralKernel.lt_of_integral_lt (hφ : IsPositiveIntegralKernel φ) {a b : ℝ}
    (hb : 0 ≤ b) (hlt : (∫ t in (0 : ℝ)..a, φ t) < ∫ t in (0 : ℝ)..b, φ t) : a < b :=
  lt_of_not_ge fun hba ↦ hlt.not_ge (hφ.integral_mono hb hba)

/-- Congruence of `IsPositiveIntegralKernel` under pointwise agreement on $[0, \infty)$. -/
theorem IsPositiveIntegralKernel.congr {φ₁ φ₂ : ℝ → ℝ} (hφ : IsPositiveIntegralKernel φ₁)
    (heq : EqOn φ₁ φ₂ (Ici 0)) : IsPositiveIntegralKernel φ₂ := by
  refine ⟨fun a ha ↦ ?_, fun t ht ↦ ?_, fun ε hε ↦ ?_⟩
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha]
    have h1 := (intervalIntegrable_iff_integrableOn_Ioc_of_le ha).mp (hφ.intervalIntegrable ha)
    exact h1.congr_fun (heq.mono fun _ hx ↦ hx.1.le) measurableSet_Ioc
  · rw [← heq ht]; exact hφ.nonneg ht
  · have hint : (∫ t in (0 : ℝ)..ε, φ₁ t) = ∫ t in (0 : ℝ)..ε, φ₂ t :=
      intervalIntegral.integral_congr fun t ht ↦ heq (by rw [uIcc_of_le hε.le] at ht; exact ht.1)
    rw [← hint]; exact hφ.integral_pos hε

/-- Agreement on $[0, \infty)$ preserves `IsPositiveIntegralKernel`. -/
theorem isPositiveIntegralKernel_congr {φ₁ φ₂ : ℝ → ℝ} (heq : EqOn φ₁ φ₂ (Ici 0)) :
    IsPositiveIntegralKernel φ₁ ↔ IsPositiveIntegralKernel φ₂ :=
  ⟨fun h ↦ h.congr heq, fun h ↦ h.congr heq.symm⟩

/-- Every positive constant $c > 0$ defines a positive integral kernel. -/
theorem isPositiveIntegralKernel_const {c : ℝ} (hc : 0 < c) :
    IsPositiveIntegralKernel (fun _ ↦ c) :=
  ⟨fun _ _ ↦ intervalIntegrable_const, fun _ _ ↦ hc.le, fun ε hε ↦ by
    simpa [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using mul_pos hε hc⟩

/-- The constant kernel $t \mapsto 1$ is a positive integral kernel. -/
theorem isPositiveIntegralKernel_const_one : IsPositiveIntegralKernel (fun _ ↦ (1 : ℝ)) :=
  isPositiveIntegralKernel_const zero_lt_one

/-- The identity function $t \mapsto t$ is a positive integral kernel on $[0, \infty)$. -/
theorem isPositiveIntegralKernel_id : IsPositiveIntegralKernel (id : ℝ → ℝ) :=
  ⟨fun _ _ ↦ continuous_id.intervalIntegrable 0 _, fun _ ht ↦ ht, fun ε hε ↦ by
    have hint : (∫ t in (0 : ℝ)..ε, id t) = ε ^ 2 / 2 := by simp
    rw [hint]; positivity⟩

/-- The identically zero kernel fails `IsPositiveIntegralKernel`. -/
theorem not_isPositiveIntegralKernel_zero : ¬ IsPositiveIntegralKernel (fun _ ↦ (0 : ℝ)) :=
  fun h ↦ by simpa using h.integral_pos zero_lt_one

/-- Non-vacuity witness: there exists a positive integral kernel. -/
theorem exists_isPositiveIntegralKernel : ∃ φ : ℝ → ℝ, IsPositiveIntegralKernel φ :=
  ⟨fun _ ↦ 1, isPositiveIntegralKernel_const_one⟩

/-- Non-tautology witness: there exists a function failing `IsPositiveIntegralKernel`. -/
theorem exists_not_isPositiveIntegralKernel : ∃ φ : ℝ → ℝ, ¬ IsPositiveIntegralKernel φ :=
  ⟨fun _ ↦ 0, not_isPositiveIntegralKernel_zero⟩

end PositiveIntegralKernel

namespace Metric

section GenMultivaluedIntegralFContraction

open Set

variable {X : Type*} {F φ : ℝ → ℝ} {τ : ℝ} {T : X → Set X}

/-- A multivalued mapping $T : X \to \mathcal{P}(X)$ on a pseudometric space is a *Sekman
generalized multivalued integral-type $(F, \varphi, \tau)$-contraction* if $T$ is compact valued,
$F \in \mathcal{F}$, $\varphi$ is a positive integral kernel, $\tau > 0$, and $H(Tx, Ty) > 0$
implies $d(x, y) > 0$ and
$\tau + F(\int_0^{H(Tx, Ty)} \varphi(t)\,dt) \le F(\int_0^{d(x, y)} \varphi(t)\,dt)$. -/
def IsGenMultivaluedIntegralFContractionWith [PseudoMetricSpace X] (F φ : ℝ → ℝ) (τ : ℝ)
    (T : X → Set X) : Prop :=
  IsCompactValued T ∧ IsWardowskiFunction F ∧ IsPositiveIntegralKernel φ ∧ 0 < τ ∧
    ∀ x y : X, 0 < hausdorffDist (T x) (T y) →
      0 < dist x y ∧
        τ + F (∫ t in (0 : ℝ)..hausdorffDist (T x) (T y), φ t) ≤
          F (∫ t in (0 : ℝ)..dist x y, φ t)

/-- Unfolding identity for `Metric.IsGenMultivaluedIntegralFContractionWith`. -/
lemma isGenMultivaluedIntegralFContractionWith_def [PseudoMetricSpace X] (F φ : ℝ → ℝ) (τ : ℝ)
    (T : X → Set X) :
    IsGenMultivaluedIntegralFContractionWith F φ τ T =
      (IsCompactValued T ∧ IsWardowskiFunction F ∧ IsPositiveIntegralKernel φ ∧ 0 < τ ∧
        ∀ x y : X, 0 < hausdorffDist (T x) (T y) →
          0 < dist x y ∧
            τ + F (∫ t in (0 : ℝ)..hausdorffDist (T x) (T y), φ t) ≤
              F (∫ t in (0 : ℝ)..dist x y, φ t)) := rfl

/-- Unfolding characterization of `Metric.IsGenMultivaluedIntegralFContractionWith`. -/
@[grind =]
lemma isGenMultivaluedIntegralFContractionWith_iff [PseudoMetricSpace X] :
    IsGenMultivaluedIntegralFContractionWith F φ τ T ↔
      IsCompactValued T ∧ IsWardowskiFunction F ∧ IsPositiveIntegralKernel φ ∧ 0 < τ ∧
        ∀ x y : X, 0 < hausdorffDist (T x) (T y) →
          0 < dist x y ∧
            τ + F (∫ t in (0 : ℝ)..hausdorffDist (T x) (T y), φ t) ≤
              F (∫ t in (0 : ℝ)..dist x y, φ t) := Iff.rfl

/-- Every Sekman integral-type $(F, \varphi, \tau)$-contraction is compact valued. -/
lemma IsGenMultivaluedIntegralFContractionWith.isCompactValued [PseudoMetricSpace X]
    (h : IsGenMultivaluedIntegralFContractionWith F φ τ T) : IsCompactValued T := h.1

/-- On a Hausdorff pseudometric space, every Sekman contraction is closed-bounded valued. -/
lemma IsGenMultivaluedIntegralFContractionWith.isClosedBoundedValued
    [PseudoMetricSpace X] [T2Space X] (h : IsGenMultivaluedIntegralFContractionWith F φ τ T) :
    IsClosedBoundedValued T := h.isCompactValued.isClosedBoundedValued

/-- The control function $F$ of a Sekman contraction belongs to $\mathcal{F}$. -/
lemma IsGenMultivaluedIntegralFContractionWith.isWardowskiFunction [PseudoMetricSpace X]
    (h : IsGenMultivaluedIntegralFContractionWith F φ τ T) : IsWardowskiFunction F := h.2.1

/-- The kernel $\varphi$ of a Sekman contraction is a positive integral kernel. -/
lemma IsGenMultivaluedIntegralFContractionWith.isPositiveIntegralKernel [PseudoMetricSpace X]
    (h : IsGenMultivaluedIntegralFContractionWith F φ τ T) : IsPositiveIntegralKernel φ := h.2.2.1

/-- The shift constant $\tau$ of a Sekman contraction is positive. -/
lemma IsGenMultivaluedIntegralFContractionWith.tau_pos [PseudoMetricSpace X]
    (h : IsGenMultivaluedIntegralFContractionWith F φ τ T) : 0 < τ := h.2.2.2.1

/-- On a pseudometric space, $H(Tx, Ty) > 0$ implies $d(x, y) > 0$. -/
lemma IsGenMultivaluedIntegralFContractionWith.dist_pos_of_hausdorffDist_pos [PseudoMetricSpace X]
    (h : IsGenMultivaluedIntegralFContractionWith F φ τ T) {x y : X}
    (hxy : 0 < hausdorffDist (T x) (T y)) : 0 < dist x y := (h.2.2.2.2 x y hxy).1

/-- Integral contractive shift inequality whenever $H(Tx, Ty) > 0$. -/
lemma IsGenMultivaluedIntegralFContractionWith.add_apply_le [PseudoMetricSpace X]
    (h : IsGenMultivaluedIntegralFContractionWith F φ τ T) {x y : X}
    (hxy : 0 < hausdorffDist (T x) (T y)) :
    τ + F (∫ t in (0 : ℝ)..hausdorffDist (T x) (T y), φ t) ≤
      F (∫ t in (0 : ℝ)..dist x y, φ t) := (h.2.2.2.2 x y hxy).2

/-- Metric-space constructor for `Metric.IsGenMultivaluedIntegralFContractionWith`. -/
lemma IsGenMultivaluedIntegralFContractionWith.of_metricSpace [MetricSpace X]
    (hT_cp : IsCompactValued T) (hF : IsWardowskiFunction F) (hφ : IsPositiveIntegralKernel φ)
    (hτ : 0 < τ)
    (hT : ∀ x y : X, 0 < hausdorffDist (T x) (T y) →
      τ + F (∫ t in (0 : ℝ)..hausdorffDist (T x) (T y), φ t) ≤
        F (∫ t in (0 : ℝ)..dist x y, φ t)) :
    IsGenMultivaluedIntegralFContractionWith F φ τ T :=
  ⟨hT_cp, hF, hφ, hτ, fun x y hxy ↦
    ⟨dist_pos.mpr fun heq ↦ by rw [heq, hausdorffDist_self_zero] at hxy; exact lt_irrefl 0 hxy,
      hT x y hxy⟩⟩

/-- On a metric space, `Metric.IsGenMultivaluedIntegralFContractionWith` drops $0 < d(x, y)$. -/
theorem isGenMultivaluedIntegralFContractionWith_iff_of_metricSpace [MetricSpace X] :
    IsGenMultivaluedIntegralFContractionWith F φ τ T ↔
      IsCompactValued T ∧ IsWardowskiFunction F ∧ IsPositiveIntegralKernel φ ∧ 0 < τ ∧
        ∀ x y : X, 0 < hausdorffDist (T x) (T y) →
          τ + F (∫ t in (0 : ℝ)..hausdorffDist (T x) (T y), φ t) ≤
            F (∫ t in (0 : ℝ)..dist x y, φ t) :=
  ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun x y hxy ↦ (h.2.2.2.2 x y hxy).2⟩,
    fun ⟨hT_cp, hF, hφ, hτ, hT⟩ ↦
      IsGenMultivaluedIntegralFContractionWith.of_metricSpace hT_cp hF hφ hτ hT⟩

/-- Every Sekman contraction strictly decreases positive Hausdorff distances:
$0 < H(Tx, Ty) \implies H(Tx, Ty) < d(x, y)$. -/
lemma IsGenMultivaluedIntegralFContractionWith.hausdorffDist_lt_of_pos [PseudoMetricSpace X]
    (h : IsGenMultivaluedIntegralFContractionWith F φ τ T) {x y : X}
    (hxy : 0 < hausdorffDist (T x) (T y)) : hausdorffDist (T x) (T y) < dist x y := by
  have hd := h.dist_pos_of_hausdorffDist_pos hxy
  have hlt := h.isWardowskiFunction.lt_of_add_le h.tau_pos (h.add_apply_le hxy)
    (h.isPositiveIntegralKernel.integral_pos hxy) (h.isPositiveIntegralKernel.integral_pos hd)
  exact h.isPositiveIntegralKernel.lt_of_integral_lt hd.le hlt

/-- Every Sekman integral-type $(F, \varphi, \tau)$-contraction is Hausdorff $1$-Lipschitz. -/
lemma IsGenMultivaluedIntegralFContractionWith.hausdorffDist_le [PseudoMetricSpace X]
    (h : IsGenMultivaluedIntegralFContractionWith F φ τ T) (x y : X) :
    hausdorffDist (T x) (T y) ≤ dist x y := by
  rcases eq_or_lt_of_le (hausdorffDist_nonneg : 0 ≤ hausdorffDist (T x) (T y)) with h0 | hpos
  · rw [← h0]; exact dist_nonneg
  · exact (h.hausdorffDist_lt_of_pos hpos).le

/-- Congruence in $F$ on $(0, \infty)$ for `Metric.IsGenMultivaluedIntegralFContractionWith`. -/
theorem IsGenMultivaluedIntegralFContractionWith.congr [PseudoMetricSpace X] {F₁ F₂ : ℝ → ℝ}
    (h : IsGenMultivaluedIntegralFContractionWith F₁ φ τ T) (heq : EqOn F₁ F₂ (Ioi 0)) :
    IsGenMultivaluedIntegralFContractionWith F₂ φ τ T := by
  refine ⟨h.isCompactValued, h.isWardowskiFunction.congr heq, h.isPositiveIntegralKernel,
    h.tau_pos, fun x y hxy ↦ ?_⟩
  have hpos := h.dist_pos_of_hausdorffDist_pos hxy
  have hH_int := h.isPositiveIntegralKernel.integral_pos hxy
  have hd_int := h.isPositiveIntegralKernel.integral_pos hpos
  have hle := h.add_apply_le hxy
  exact ⟨hpos, by rwa [← heq hH_int, ← heq hd_int]⟩

/-- Agreement of $F$ on $(0, \infty)$ preserves `IsGenMultivaluedIntegralFContractionWith`. -/
theorem isGenMultivaluedIntegralFContractionWith_congr [PseudoMetricSpace X] {F₁ F₂ : ℝ → ℝ}
    (heq : EqOn F₁ F₂ (Ioi 0)) :
    IsGenMultivaluedIntegralFContractionWith F₁ φ τ T ↔
      IsGenMultivaluedIntegralFContractionWith F₂ φ τ T :=
  ⟨fun h ↦ h.congr heq, fun h ↦ h.congr heq.symm⟩

/-- Congruence in $\varphi$ on $[0, \infty)$ for `IsGenMultivaluedIntegralFContractionWith`. -/
theorem IsGenMultivaluedIntegralFContractionWith.congr_kernel [PseudoMetricSpace X]
    {φ₁ φ₂ : ℝ → ℝ} (h : IsGenMultivaluedIntegralFContractionWith F φ₁ τ T)
    (heq : EqOn φ₁ φ₂ (Ici 0)) : IsGenMultivaluedIntegralFContractionWith F φ₂ τ T := by
  refine ⟨h.isCompactValued, h.isWardowskiFunction, h.isPositiveIntegralKernel.congr heq,
    h.tau_pos, fun x y hxy ↦ ?_⟩
  have hpos := h.dist_pos_of_hausdorffDist_pos hxy
  have h1 : (∫ t in (0 : ℝ)..hausdorffDist (T x) (T y), φ₁ t) =
      ∫ t in (0 : ℝ)..hausdorffDist (T x) (T y), φ₂ t :=
    intervalIntegral.integral_congr fun t ht ↦ heq (by rw [uIcc_of_le hxy.le] at ht; exact ht.1)
  have h2 : (∫ t in (0 : ℝ)..dist x y, φ₁ t) = ∫ t in (0 : ℝ)..dist x y, φ₂ t :=
    intervalIntegral.integral_congr fun t ht ↦ heq (by rw [uIcc_of_le hpos.le] at ht; exact ht.1)
  have hle := h.add_apply_le hxy
  exact ⟨hpos, by rwa [← h1, ← h2]⟩

/-- Agreement of $\varphi$ on $[0, \infty)$ preserves `IsGenMultivaluedIntegralFContractionWith`. -/
theorem isGenMultivaluedIntegralFContractionWith_congr_kernel [PseudoMetricSpace X]
    {φ₁ φ₂ : ℝ → ℝ} (heq : EqOn φ₁ φ₂ (Ici 0)) :
    IsGenMultivaluedIntegralFContractionWith F φ₁ τ T ↔
      IsGenMultivaluedIntegralFContractionWith F φ₂ τ T :=
  ⟨fun h ↦ h.congr_kernel heq, fun h ↦ h.congr_kernel heq.symm⟩

/-- A mapping $T : X \to \mathcal{P}(X)$ is a *Sekman generalized multivalued integral-type
$(F, \varphi)$-contraction* if some $\tau > 0$ witnesses
`Metric.IsGenMultivaluedIntegralFContractionWith F φ τ T`. -/
def IsGenMultivaluedIntegralFContraction [PseudoMetricSpace X] (F φ : ℝ → ℝ) (T : X → Set X) :
    Prop :=
  ∃ τ, IsGenMultivaluedIntegralFContractionWith F φ τ T

/-- Unfolding identity for `Metric.IsGenMultivaluedIntegralFContraction`. -/
lemma isGenMultivaluedIntegralFContraction_def [PseudoMetricSpace X] (F φ : ℝ → ℝ)
    (T : X → Set X) :
    IsGenMultivaluedIntegralFContraction F φ T =
      (∃ τ, IsGenMultivaluedIntegralFContractionWith F φ τ T) := rfl

/-- Unfolding characterization of `Metric.IsGenMultivaluedIntegralFContraction`. -/
@[grind =]
lemma isGenMultivaluedIntegralFContraction_iff [PseudoMetricSpace X] :
    IsGenMultivaluedIntegralFContraction F φ T ↔
      ∃ τ, IsGenMultivaluedIntegralFContractionWith F φ τ T := Iff.rfl

/-- Every `Metric.IsGenMultivaluedIntegralFContractionWith` is a
`Metric.IsGenMultivaluedIntegralFContraction`. -/
lemma IsGenMultivaluedIntegralFContractionWith.isGenMultivaluedIntegralFContraction
    [PseudoMetricSpace X] (h : IsGenMultivaluedIntegralFContractionWith F φ τ T) :
    IsGenMultivaluedIntegralFContraction F φ T := ⟨τ, h⟩

/-- Every Sekman integral-type $(F, \varphi)$-contraction is compact valued. -/
lemma IsGenMultivaluedIntegralFContraction.isCompactValued [PseudoMetricSpace X]
    (h : IsGenMultivaluedIntegralFContraction F φ T) : IsCompactValued T :=
  let ⟨_, hτ⟩ := isGenMultivaluedIntegralFContraction_iff.mp h; hτ.isCompactValued

/-- On a Hausdorff pseudometric space, every Sekman contraction is closed-bounded valued. -/
lemma IsGenMultivaluedIntegralFContraction.isClosedBoundedValued
    [PseudoMetricSpace X] [T2Space X] (h : IsGenMultivaluedIntegralFContraction F φ T) :
    IsClosedBoundedValued T := h.isCompactValued.isClosedBoundedValued

/-- The control function $F$ of a Sekman contraction belongs to $\mathcal{F}$. -/
lemma IsGenMultivaluedIntegralFContraction.isWardowskiFunction [PseudoMetricSpace X]
    (h : IsGenMultivaluedIntegralFContraction F φ T) : IsWardowskiFunction F :=
  let ⟨_, hτ⟩ := isGenMultivaluedIntegralFContraction_iff.mp h; hτ.isWardowskiFunction

/-- The kernel $\varphi$ of a Sekman contraction is a positive integral kernel. -/
lemma IsGenMultivaluedIntegralFContraction.isPositiveIntegralKernel [PseudoMetricSpace X]
    (h : IsGenMultivaluedIntegralFContraction F φ T) : IsPositiveIntegralKernel φ :=
  let ⟨_, hτ⟩ := isGenMultivaluedIntegralFContraction_iff.mp h; hτ.isPositiveIntegralKernel

/-- Every Sekman integral-type $(F, \varphi)$-contraction is Hausdorff $1$-Lipschitz. -/
lemma IsGenMultivaluedIntegralFContraction.hausdorffDist_le [PseudoMetricSpace X]
    (h : IsGenMultivaluedIntegralFContraction F φ T) (x y : X) :
    hausdorffDist (T x) (T y) ≤ dist x y :=
  let ⟨_, hτ⟩ := isGenMultivaluedIntegralFContraction_iff.mp h; hτ.hausdorffDist_le x y

/-- Metric-space constructor for `Metric.IsGenMultivaluedIntegralFContraction`. -/
lemma IsGenMultivaluedIntegralFContraction.of_metricSpace [MetricSpace X]
    (hT_cp : IsCompactValued T) (hF : IsWardowskiFunction F) (hφ : IsPositiveIntegralKernel φ)
    {τ : ℝ} (hτ : 0 < τ)
    (hT : ∀ x y : X, 0 < hausdorffDist (T x) (T y) →
      τ + F (∫ t in (0 : ℝ)..hausdorffDist (T x) (T y), φ t) ≤
        F (∫ t in (0 : ℝ)..dist x y, φ t)) :
    IsGenMultivaluedIntegralFContraction F φ T :=
  ⟨τ, IsGenMultivaluedIntegralFContractionWith.of_metricSpace hT_cp hF hφ hτ hT⟩

/-- Metric-space characterization of `Metric.IsGenMultivaluedIntegralFContraction`. -/
theorem isGenMultivaluedIntegralFContraction_iff_of_metricSpace [MetricSpace X] :
    IsGenMultivaluedIntegralFContraction F φ T ↔
      IsCompactValued T ∧ IsWardowskiFunction F ∧ IsPositiveIntegralKernel φ ∧ ∃ τ > 0,
        ∀ x y : X, 0 < hausdorffDist (T x) (T y) →
          τ + F (∫ t in (0 : ℝ)..hausdorffDist (T x) (T y), φ t) ≤
            F (∫ t in (0 : ℝ)..dist x y, φ t) := by
  refine ⟨fun h ↦ ?_, fun ⟨hT_cp, hF, hφ, τ, hτ, hT⟩ ↦
    IsGenMultivaluedIntegralFContraction.of_metricSpace hT_cp hF hφ hτ hT⟩
  obtain ⟨τ, hτ⟩ := isGenMultivaluedIntegralFContraction_iff.mp h
  exact ⟨hτ.isCompactValued, hτ.isWardowskiFunction, hτ.isPositiveIntegralKernel, τ, hτ.tau_pos,
    fun x y hxy ↦ hτ.add_apply_le hxy⟩

/-- Congruence in $F$ on $(0, \infty)$ for `Metric.IsGenMultivaluedIntegralFContraction`. -/
theorem IsGenMultivaluedIntegralFContraction.congr [PseudoMetricSpace X] {F₁ F₂ : ℝ → ℝ}
    (h : IsGenMultivaluedIntegralFContraction F₁ φ T) (heq : EqOn F₁ F₂ (Ioi 0)) :
    IsGenMultivaluedIntegralFContraction F₂ φ T :=
  let ⟨_, hτ⟩ := isGenMultivaluedIntegralFContraction_iff.mp h; ⟨_, hτ.congr heq⟩

/-- Agreement of $F$ on $(0, \infty)$ preserves `IsGenMultivaluedIntegralFContraction`. -/
theorem isGenMultivaluedIntegralFContraction_congr [PseudoMetricSpace X] {F₁ F₂ : ℝ → ℝ}
    (heq : EqOn F₁ F₂ (Ioi 0)) :
    IsGenMultivaluedIntegralFContraction F₁ φ T ↔ IsGenMultivaluedIntegralFContraction F₂ φ T :=
  ⟨fun h ↦ h.congr heq, fun h ↦ h.congr heq.symm⟩

/-- Congruence in $\varphi$ on $[0, \infty)$ for `IsGenMultivaluedIntegralFContraction`. -/
theorem IsGenMultivaluedIntegralFContraction.congr_kernel [PseudoMetricSpace X]
    {φ₁ φ₂ : ℝ → ℝ} (h : IsGenMultivaluedIntegralFContraction F φ₁ T) (heq : EqOn φ₁ φ₂ (Ici 0)) :
    IsGenMultivaluedIntegralFContraction F φ₂ T :=
  let ⟨_, hτ⟩ := isGenMultivaluedIntegralFContraction_iff.mp h; ⟨_, hτ.congr_kernel heq⟩

/-- Agreement of $\varphi$ on $[0, \infty)$ preserves `IsGenMultivaluedIntegralFContraction`. -/
theorem isGenMultivaluedIntegralFContraction_congr_kernel [PseudoMetricSpace X]
    {φ₁ φ₂ : ℝ → ℝ} (heq : EqOn φ₁ φ₂ (Ici 0)) :
    IsGenMultivaluedIntegralFContraction F φ₁ T ↔ IsGenMultivaluedIntegralFContraction F φ₂ T :=
  ⟨fun h ↦ h.congr_kernel heq, fun h ↦ h.congr_kernel heq.symm⟩

/-- Specialization at $\varphi \equiv 1$: on a Hausdorff pseudometric space, a mapping is a
Sekman $(F, 1, \tau)$-contraction iff it is compact valued and an Altun $(F, \tau)$-contraction. -/
theorem isGenMultivaluedIntegralFContractionWith_const_one_iff
    [PseudoMetricSpace X] [T2Space X] :
    IsGenMultivaluedIntegralFContractionWith F (fun _ ↦ 1) τ T ↔
      IsCompactValued T ∧ IsMultivaluedFContractionWith F τ T := by
  constructor
  · intro h
    refine ⟨h.isCompactValued, h.isClosedBoundedValued, h.isWardowskiFunction, h.tau_pos,
      fun x y hxy ↦ ?_⟩
    have hle := h.add_apply_le hxy
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hle
    exact ⟨h.dist_pos_of_hausdorffDist_pos hxy, hle⟩
  · rintro ⟨hc, hm⟩
    refine ⟨hc, hm.isWardowskiFunction, isPositiveIntegralKernel_const_one, hm.tau_pos,
      fun x y hxy ↦ ?_⟩
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
    exact ⟨hm.dist_pos_of_hausdorffDist_pos hxy, hm.add_apply_le hxy⟩

/-- Specialization at $\varphi \equiv 1$: on a Hausdorff pseudometric space, a mapping is a
Sekman $(F, 1)$-contraction iff it is compact valued and an Altun $F$-contraction. -/
theorem isGenMultivaluedIntegralFContraction_const_one_iff [PseudoMetricSpace X] [T2Space X] :
    IsGenMultivaluedIntegralFContraction F (fun _ ↦ 1) T ↔
      IsCompactValued T ∧ IsMultivaluedFContraction F T := by
  constructor
  · intro h
    obtain ⟨τ, hτ⟩ := isGenMultivaluedIntegralFContraction_iff.mp h
    obtain ⟨hc, hm⟩ := isGenMultivaluedIntegralFContractionWith_const_one_iff.mp hτ
    exact ⟨hc, hm.isMultivaluedFContraction⟩
  · rintro ⟨hc, hm⟩
    obtain ⟨τ, hτ⟩ := isMultivaluedFContraction_iff.mp hm
    exact (isGenMultivaluedIntegralFContractionWith_const_one_iff.mpr
      ⟨hc, hτ⟩).isGenMultivaluedIntegralFContraction

end GenMultivaluedIntegralFContraction

/-! ### Concrete `[Nontrivial]` Witnesses on $\mathbb{R}$ -/

section Witnesses

private lemma step_real_log_bound {x y : ℝ} (hy : 2 < y) :
    Real.log 3 + Real.log (hausdorffDist ({0} : Set ℝ) {1 / 2}) ≤
      Real.log (multivaluedCiricMax (fun z : ℝ ↦ if z ≤ 2 then ({0} : Set ℝ) else {1 / 2})
        x y) := by
  have hH : hausdorffDist ({0} : Set ℝ) {1 / 2} = 1 / 2 := by
    rw [hausdorffDist_singleton]; norm_num [Real.dist_eq]
  have hinf : (3 / 2 : ℝ) < infDist y (if y ≤ 2 then ({0} : Set ℝ) else {1 / 2}) := by
    have hnot : ¬ y ≤ 2 := not_le.mpr hy
    simp only [hnot, ↓reduceIte, infDist_singleton, Real.dist_eq]
    rw [abs_of_pos (by linarith)]
    linarith
  have hM : (3 / 2 : ℝ) < multivaluedCiricMax
      (fun z : ℝ ↦ if z ≤ 2 then ({0} : Set ℝ) else {1 / 2}) x y :=
    lt_of_lt_of_le hinf
      (infDist_right_le_multivaluedCiricMax (fun z : ℝ ↦ if z ≤ 2 then ({0} : Set ℝ) else {1 / 2})
        x y)
  rw [hH]
  have hlog := (Real.log_lt_log (by norm_num) hM).le
  rw [show (3 / 2 : ℝ) = 3 * (1 / 2) by ring, Real.log_mul (by norm_num) (by norm_num)] at hlog
  exact hlog

/-- $T(x) = [x/2, x/2 + 1]$ on $\mathbb{R}$ is an Altun multivalued $(\ln, \ln 2)$-contraction. -/
theorem isMultivaluedFContractionWith_Icc_half :
    IsMultivaluedFContractionWith Real.log (Real.log 2)
      (fun x : ℝ ↦ Set.Icc (x / 2) (x / 2 + 1)) := by
  have hlog := isMultivaluedContractionWith_Icc_half.isMultivaluedFContractionWith_log
  have hmax : max (1 / 2 : ℝ) (1 / 2) = 2⁻¹ := by norm_num
  rwa [hmax, Real.log_inv, neg_neg] at hlog

/-- $T(x) = [x/2, x/2 + 1]$ on $\mathbb{R}$ is an Altun multivalued $\ln$-contraction. -/
theorem isMultivaluedFContraction_Icc_half :
    IsMultivaluedFContraction Real.log (fun x : ℝ ↦ Set.Icc (x / 2) (x / 2 + 1)) :=
  isMultivaluedFContractionWith_Icc_half.isMultivaluedFContraction

/-- $T(x) = [x/2, x/2 + 1]$ on $\mathbb{R}$ is a generalized multivalued
$(\ln, \ln 2)$-contraction. -/
theorem isGenMultivaluedFContractionWith_Icc_half :
    IsGenMultivaluedFContractionWith Real.log (Real.log 2)
      (fun x : ℝ ↦ Set.Icc (x / 2) (x / 2 + 1)) :=
  isMultivaluedFContractionWith_Icc_half.isGenMultivaluedFContractionWith

/-- $T(x) = [x/2, x/2 + 1]$ on $\mathbb{R}$ is a generalized multivalued $\ln$-contraction. -/
theorem isGenMultivaluedFContraction_Icc_half :
    IsGenMultivaluedFContraction Real.log (fun x : ℝ ↦ Set.Icc (x / 2) (x / 2 + 1)) :=
  isGenMultivaluedFContractionWith_Icc_half.isGenMultivaluedFContraction

/-- $T(x) = [x/2, x/2 + 1]$ on $\mathbb{R}$ is a Sekman integral-type
$(\ln, 1, \ln 2)$-contraction. -/
theorem isGenMultivaluedIntegralFContractionWith_Icc_half :
    IsGenMultivaluedIntegralFContractionWith Real.log (fun _ ↦ 1) (Real.log 2)
      (fun x : ℝ ↦ Set.Icc (x / 2) (x / 2 + 1)) :=
  isGenMultivaluedIntegralFContractionWith_const_one_iff.mpr
    ⟨isCompactValued_Icc_half, isMultivaluedFContractionWith_Icc_half⟩

/-- $T(x) = [x/2, x/2 + 1]$ on $\mathbb{R}$ is a Sekman integral-type $(\ln, 1)$-contraction. -/
theorem isGenMultivaluedIntegralFContraction_Icc_half :
    IsGenMultivaluedIntegralFContraction Real.log (fun _ ↦ 1)
      (fun x : ℝ ↦ Set.Icc (x / 2) (x / 2 + 1)) :=
  isGenMultivaluedIntegralFContractionWith_Icc_half.isGenMultivaluedIntegralFContraction

/-- With the non-constant kernel $\varphi(t) = t$, $T(x) = [x/2, x/2 + 1]$ is a Sekman
integral-type $(\ln, \mathrm{id}, \ln 4)$-contraction. -/
theorem isGenMultivaluedIntegralFContractionWith_Icc_half_id :
    IsGenMultivaluedIntegralFContractionWith Real.log (id : ℝ → ℝ) (Real.log 4)
      (fun x : ℝ ↦ Set.Icc (x / 2) (x / 2 + 1)) := by
  refine IsGenMultivaluedIntegralFContractionWith.of_metricSpace isCompactValued_Icc_half
    isWardowskiFunction_real_log isPositiveIntegralKernel_id (Real.log_pos (by norm_num)) ?_
  intro x y hxy
  have hH_le : hausdorffDist (Set.Icc (x / 2) (x / 2 + 1)) (Set.Icc (y / 2) (y / 2 + 1)) ≤
      1 / 2 * dist x y := isMultivaluedContractionWith_Icc_half.hausdorffDist_le_mul x y
  have hH_int : (∫ t in (0 : ℝ)..hausdorffDist (Set.Icc (x / 2) (x / 2 + 1))
      (Set.Icc (y / 2) (y / 2 + 1)), id t) =
      hausdorffDist (Set.Icc (x / 2) (x / 2 + 1)) (Set.Icc (y / 2) (y / 2 + 1)) ^ 2 / 2 := by simp
  have hd_int : (∫ t in (0 : ℝ)..dist x y, id t) = dist x y ^ 2 / 2 := by simp
  rw [hH_int, hd_int]
  have hpow : hausdorffDist (Set.Icc (x / 2) (x / 2 + 1)) (Set.Icc (y / 2) (y / 2 + 1)) ^ 2 ≤
      (1 / 2 * dist x y) ^ 2 := pow_le_pow_left₀ hausdorffDist_nonneg hH_le 2
  have hsq : hausdorffDist (Set.Icc (x / 2) (x / 2 + 1)) (Set.Icc (y / 2) (y / 2 + 1)) ^ 2 / 2 ≤
      (1 / 4 : ℝ) * (dist x y ^ 2 / 2) := by linarith
  have hpos_H2 : 0 < hausdorffDist (Set.Icc (x / 2) (x / 2 + 1))
      (Set.Icc (y / 2) (y / 2 + 1)) ^ 2 / 2 := by positivity
  have hdx : 0 < dist x y := by linarith
  have hlog := Real.log_le_log hpos_H2 hsq
  rw [Real.log_mul (by norm_num) (by positivity),
    show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num, Real.log_inv] at hlog
  linarith

/-- With $\varphi = \mathrm{id}$, $T(x) = [x/2, x/2 + 1]$ is a Sekman
$(\ln, \mathrm{id})$-contraction. -/
theorem isGenMultivaluedIntegralFContraction_Icc_half_id :
    IsGenMultivaluedIntegralFContraction Real.log (id : ℝ → ℝ)
      (fun x : ℝ ↦ Set.Icc (x / 2) (x / 2 + 1)) :=
  isGenMultivaluedIntegralFContractionWith_Icc_half_id.isGenMultivaluedIntegralFContraction

/-- Negative witness: $x \mapsto \{x\}$ fails `Metric.IsMultivaluedFContraction` for all $F$. -/
theorem not_isMultivaluedFContraction_singleton_real (F : ℝ → ℝ) :
    ¬ IsMultivaluedFContraction F (fun x : ℝ ↦ ({x} : Set ℝ)) := by
  intro h
  obtain ⟨_, hτ⟩ := isMultivaluedFContraction_iff.mp h
  have hpos : 0 < hausdorffDist ({(0 : ℝ)} : Set ℝ) {1} := by
    rw [hausdorffDist_singleton]; norm_num [Real.dist_eq]
  have hlt := hτ.hausdorffDist_lt_of_pos hpos
  rw [hausdorffDist_singleton] at hlt
  exact lt_irrefl _ hlt

/-- Negative witness: $x \mapsto \{x\}$ fails `Metric.IsGenMultivaluedFContraction` for all $F$. -/
theorem not_isGenMultivaluedFContraction_singleton_real (F : ℝ → ℝ) :
    ¬ IsGenMultivaluedFContraction F (fun x : ℝ ↦ ({x} : Set ℝ)) := by
  intro h
  obtain ⟨_, hτ⟩ := isGenMultivaluedFContraction_iff.mp h
  have hpos : 0 < hausdorffDist ({(0 : ℝ)} : Set ℝ) {1} := by
    rw [hausdorffDist_singleton]; norm_num [Real.dist_eq]
  have hlt := hτ.hausdorffDist_lt_of_pos hpos
  rw [hausdorffDist_singleton, multivaluedCiricMax_singleton_eq] at hlt
  norm_num [Real.dist_eq] at hlt

/-- Negative witness: $x \mapsto \{x\}$ fails `Metric.IsGenMultivaluedIntegralFContraction`
for all $F, \varphi$. -/
theorem not_isGenMultivaluedIntegralFContraction_singleton_real (F φ : ℝ → ℝ) :
    ¬ IsGenMultivaluedIntegralFContraction F φ (fun x : ℝ ↦ ({x} : Set ℝ)) := by
  intro h
  obtain ⟨_, hτ⟩ := isGenMultivaluedIntegralFContraction_iff.mp h
  have hpos : 0 < hausdorffDist ({(0 : ℝ)} : Set ℝ) {1} := by
    rw [hausdorffDist_singleton]; norm_num [Real.dist_eq]
  have hlt := hτ.hausdorffDist_lt_of_pos hpos
  rw [hausdorffDist_singleton] at hlt
  exact lt_irrefl _ hlt

/-- Separating witness: $T(x) = \{0\}$ ($x \le 2$) and $T(x) = \{1/2\}$ ($x > 2$) on $\mathbb{R}$
is a generalized multivalued $(\ln, \ln 3)$-contraction. -/
theorem isGenMultivaluedFContractionWith_step_real :
    IsGenMultivaluedFContractionWith Real.log (Real.log 3)
      (fun x : ℝ ↦ if x ≤ 2 then ({0} : Set ℝ) else {1 / 2}) := by
  refine IsGenMultivaluedFContractionWith.of_metricSpace ?_ isWardowskiFunction_real_log
    (Real.log_pos (by norm_num)) ?_
  · intro x
    dsimp only
    split_ifs <;> exact isClosedBounded_singleton _
  · intro x y hxy
    by_cases hx : x ≤ 2 <;> by_cases hy : y ≤ 2
    · simp [hx, hy] at hxy
    · simp only [hx, hy, ↓reduceIte]
      exact step_real_log_bound (lt_of_not_ge hy)
    · simp only [hx, hy, ↓reduceIte]
      rw [hausdorffDist_comm, multivaluedCiricMax_comm]
      exact step_real_log_bound (lt_of_not_ge hx)
    · simp [hx, hy] at hxy

/-- The separating step correspondence is NOT an Altun multivalued $F$-contraction for any $F$. -/
theorem not_isMultivaluedFContraction_step_real (F : ℝ → ℝ) :
    ¬ IsMultivaluedFContraction F (fun x : ℝ ↦ if x ≤ 2 then ({0} : Set ℝ) else {1 / 2}) := by
  intro h
  obtain ⟨_, hτ⟩ := isMultivaluedFContraction_iff.mp h
  have hpos : 0 < hausdorffDist
      (if (2 : ℝ) ≤ 2 then ({0} : Set ℝ) else {1 / 2})
      (if (9 / 4 : ℝ) ≤ 2 then ({0} : Set ℝ) else {1 / 2}) := by
    norm_num [hausdorffDist_singleton, Real.dist_eq]
  have hlt := hτ.hausdorffDist_lt_of_pos hpos
  norm_num [hausdorffDist_singleton, Real.dist_eq] at hlt

/-- The separating step correspondence is NOT a Sekman $(F, \varphi)$-contraction for any
$F, \varphi$. -/
theorem not_isGenMultivaluedIntegralFContraction_step_real (F φ : ℝ → ℝ) :
    ¬ IsGenMultivaluedIntegralFContraction F φ
      (fun x : ℝ ↦ if x ≤ 2 then ({0} : Set ℝ) else {1 / 2}) := by
  intro h
  obtain ⟨_, hτ⟩ := isGenMultivaluedIntegralFContraction_iff.mp h
  have hpos : 0 < hausdorffDist
      (if (2 : ℝ) ≤ 2 then ({0} : Set ℝ) else {1 / 2})
      (if (9 / 4 : ℝ) ≤ 2 then ({0} : Set ℝ) else {1 / 2}) := by
    norm_num [hausdorffDist_singleton, Real.dist_eq]
  have hlt := hτ.hausdorffDist_lt_of_pos hpos
  norm_num [hausdorffDist_singleton, Real.dist_eq] at hlt

/-- Non-vacuity witness for `Metric.IsMultivaluedFContraction` on a `Nontrivial` complete metric
space. -/
theorem exists_nontrivial_isMultivaluedFContraction :
    ∃ (X : Type) (m : MetricSpace X) (F : ℝ → ℝ) (T : X → Set X),
      Nontrivial X ∧ @CompleteSpace X m.toUniformSpace ∧
        @IsMultivaluedFContraction X m.toPseudoMetricSpace F T :=
  ⟨ℝ, inferInstance, Real.log, fun x ↦ Set.Icc (x / 2) (x / 2 + 1), inferInstance, inferInstance,
    isMultivaluedFContraction_Icc_half⟩

/-- Non-vacuity witness for `Metric.IsGenMultivaluedFContraction` on a `Nontrivial` complete
metric space. -/
theorem exists_nontrivial_isGenMultivaluedFContraction :
    ∃ (X : Type) (m : MetricSpace X) (F : ℝ → ℝ) (T : X → Set X),
      Nontrivial X ∧ @CompleteSpace X m.toUniformSpace ∧
        @IsGenMultivaluedFContraction X m.toPseudoMetricSpace F T :=
  ⟨ℝ, inferInstance, Real.log, fun x ↦ Set.Icc (x / 2) (x / 2 + 1), inferInstance, inferInstance,
    isGenMultivaluedFContraction_Icc_half⟩

/-- Non-vacuity witness for `Metric.IsGenMultivaluedIntegralFContraction` on a `Nontrivial`
complete metric space. -/
theorem exists_nontrivial_isGenMultivaluedIntegralFContraction :
    ∃ (X : Type) (m : MetricSpace X) (F φ : ℝ → ℝ) (T : X → Set X),
      Nontrivial X ∧ @CompleteSpace X m.toUniformSpace ∧
        @IsGenMultivaluedIntegralFContraction X m.toPseudoMetricSpace F φ T :=
  ⟨ℝ, inferInstance, Real.log, fun _ ↦ 1, fun x ↦ Set.Icc (x / 2) (x / 2 + 1),
    inferInstance, inferInstance, isGenMultivaluedIntegralFContraction_Icc_half⟩

end Witnesses

end Metric
