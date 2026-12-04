module

public import PaperLib.Analysis.InnerProductSpace.PositivePerturbation
public import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling
public import PaperLib.MeasureTheory.OptimalTransport.MomentConvergence
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

import PaperLib.Analysis.InnerProductSpace.BlockOperator
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-!
# Probabilistic Frames, Frame Operators, and Canonical Parseval Pushforwards

This module develops the general theory of probabilistic frames on real inner product spaces,
building directly on Layer 2 (`TauCeti.HasFiniteMoment`, `TauCeti.wassersteinEDist`, and
`TauCeti.wassersteinEDist_map_le_mul`) and Layer 3 (`ContinuousLinearMap.invSqrt`, `CFC.sqrt`,
`ContinuousLinearMap.cfcSqrtEquiv`,
`MeasureTheory.norm_integral_sub_integral_le_wassersteinEDist_toReal`, and
`MeasureTheory.finiteProbMeasure`).

1. **Probabilistic frame predicates**: `MeasureTheory.HasProbFrameBounds`,
   `MeasureTheory.IsProbFrame`, `MeasureTheory.IsTightProbFrame`, and
   `MeasureTheory.IsParsevalProbFrame`, with complete `_def`/`@[simp, grind =] *_iff` APIs,
   projections, monotonicity, and implication bridges.
2. **Rank-one and probabilistic frame operators**: `MeasureTheory.rankOneFrameOp` and the Bochner
   integral operator `MeasureTheory.probFrameOp`, Bochner integrability under finite second moments,
   quadratic-form identities, unconditional self-adjointness and Loewner nonnegativity, and the
   finite-dimensional trace identity $\int \lVert y \rVert^2 \, d\mu(y) = \mathrm{tr}(S_\mu)$.
3. **Spectral and support characterizations**: exact Loewner-order characterizations of frame
   bounds, strict positivity of $S_\mu$, tight/Parseval operator identities, and the
   finite-dimensional spanning-support characterization
   $\mathrm{IsProbFrame}(\mu) \iff \mu \in \mathcal{P}_2(E)$ and
   $\mathrm{span}(\mathrm{supp}\,\mu) = E$.
4. **Linear pushforwards, $W_2$-Lipschitz stability, canonical Parseval pushforward, and finite
   bridges**: $S_{T_\#\mu} = T S_\mu T^*$, quantitative $W_2$-bounds for linear pushforwards and for
   $\lVert S_\mu - S_\nu \rVert$, the canonical Parseval pushforward
   `MeasureTheory.canonicalParsevalProbFrame` ($\mu^\dagger = (S_\mu^{-1/2})_\# \mu$) with
   $\mu^\dagger(B) = \mu(S_\mu^{1/2}(B))$ and $S_{\mu^\dagger} = I$, and finite-measure bridges to
   `MeasureTheory.finiteProbMeasure` and `MeasureTheory.uniformProbMeasure`.
5. **Non-vacuity and sharpness witnesses on `EuclideanSpace ℝ (Fin 2)`**: tight non-Parseval,
   Parseval, anisotropic non-tight, and degenerate Dirac witnesses.

## Main declarations

- `MeasureTheory.HasProbFrameBounds`, `MeasureTheory.hasProbFrameBounds_def`,
  `MeasureTheory.hasProbFrameBounds_iff`, `MeasureTheory.IsProbFrame`,
  `MeasureTheory.isProbFrame_def`, `MeasureTheory.isProbFrame_iff`,
  `MeasureTheory.IsTightProbFrame`, `MeasureTheory.isTightProbFrame_def`,
  `MeasureTheory.isTightProbFrame_iff`, `MeasureTheory.IsParsevalProbFrame`,
  `MeasureTheory.isParsevalProbFrame_def`, `MeasureTheory.isParsevalProbFrame_iff`.
- `MeasureTheory.rankOneFrameOp`, `MeasureTheory.rankOneFrameOp_def`,
  `MeasureTheory.rankOneFrameOp_apply`, `MeasureTheory.norm_rankOneFrameOp`,
  `MeasureTheory.norm_rankOneFrameOp_le`, `MeasureTheory.norm_rankOneFrameOp_sub_le`,
  `MeasureTheory.continuous_rankOneFrameOp`.
- `MeasureTheory.integrable_inner_sq`, `MeasureTheory.integrable_inner_mul_inner`,
  `MeasureTheory.integrable_inner_smul`, `MeasureTheory.integrable_rankOneFrameOp`.
- `MeasureTheory.probFrameOp`, `MeasureTheory.probFrameOp_def`, `MeasureTheory.probFrameOp_apply`,
  `MeasureTheory.inner_probFrameOp_right`, `MeasureTheory.inner_probFrameOp_self`,
  `MeasureTheory.isSelfAdjoint_probFrameOp`, `MeasureTheory.probFrameOp_nonneg`,
  `MeasureTheory.integral_norm_sq_eq_trace_probFrameOp`,
  `MeasureTheory.HasProbFrameBounds.le_integral_norm_sq`,
  `MeasureTheory.HasProbFrameBounds.integral_norm_sq_le`.
- `MeasureTheory.hasProbFrameBounds_iff_probFrameOp`,
  `MeasureTheory.isProbFrame_iff_isStrictlyPositive_probFrameOp`,
  `MeasureTheory.isTightProbFrame_iff_probFrameOp_eq_smul_one`,
  `MeasureTheory.isParsevalProbFrame_iff_probFrameOp_eq_one`,
  `MeasureTheory.isProbFrame_iff_span_support_eq_top`.
- `MeasureTheory.hasFiniteMoment_map_clm`, `MeasureTheory.integral_inner_sq_map_clm`,
  `MeasureTheory.probFrameOp_map_clm`, `MeasureTheory.wassersteinEDist_two_map_clm_self_toReal_le`,
  `MeasureTheory.wassersteinEDist_two_map_clm_toReal_le`, `MeasureTheory.norm_probFrameOp_sub_le`,
  `MeasureTheory.abs_integral_inner_sq_sub_le`.
- `MeasureTheory.canonicalParsevalProbFrame`, `MeasureTheory.canonicalParsevalProbFrame_def`,
  `MeasureTheory.isProbabilityMeasure_canonicalParsevalProbFrame`,
  `MeasureTheory.hasFiniteMoment_canonicalParsevalProbFrame`,
  `MeasureTheory.probFrameOp_canonicalParsevalProbFrame`,
  `MeasureTheory.isParsevalProbFrame_canonicalParsevalProbFrame`,
  `MeasureTheory.canonicalParsevalProbFrame_eq_self_of_isParsevalProbFrame`,
  `MeasureTheory.canonicalParsevalProbFrame_apply_eq_image_cfcSqrt`,
  `MeasureTheory.integral_canonicalParsevalProbFrame`,
  `MeasureTheory.probFrameOp_finiteProbMeasure`,
  `MeasureTheory.probFrameOp_finiteProbMeasure_apply`,
  `MeasureTheory.probFrameOp_uniformProbMeasure_apply`,
  `MeasureTheory.canonicalParsevalProbFrame_finiteProbMeasure`.
- `MeasureTheory.exists_isTightProbFrame_not_isParsevalProbFrame_finTwo`,
  `MeasureTheory.exists_isParsevalProbFrame_finTwo`,
  `MeasureTheory.exists_isProbFrame_not_isTightProbFrame_finTwo`,
  `MeasureTheory.exists_not_isProbFrame_dirac_finTwo`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

namespace MeasureTheory

/-! ### 1. Probabilistic frame predicates -/

section Predicates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- A measure `μ` on a real inner product space `E` has **probabilistic frame bounds** `(A, B)` if
`μ` is a probability measure with finite second moment, `0 < A ≤ B`, and
`A * ‖x‖ ^ 2 ≤ ∫ y, ⟪x, y⟫_ℝ ^ 2 ∂μ ≤ B * ‖x‖ ^ 2` for every `x : E`. -/
def HasProbFrameBounds (A B : ℝ) (μ : Measure E) : Prop :=
  IsProbabilityMeasure μ ∧ TauCeti.HasFiniteMoment 2 μ ∧ 0 < A ∧ A ≤ B ∧
    ∀ x : E, A * ‖x‖ ^ 2 ≤ ∫ y, ⟪x, y⟫_ℝ ^ 2 ∂μ ∧ ∫ y, ⟪x, y⟫_ℝ ^ 2 ∂μ ≤ B * ‖x‖ ^ 2

/-- Definitional equation for `MeasureTheory.HasProbFrameBounds`. -/
theorem hasProbFrameBounds_def (A B : ℝ) (μ : Measure E) :
    HasProbFrameBounds A B μ =
      (IsProbabilityMeasure μ ∧ TauCeti.HasFiniteMoment 2 μ ∧ 0 < A ∧ A ≤ B ∧
        ∀ x : E, A * ‖x‖ ^ 2 ≤ ∫ y, ⟪x, y⟫_ℝ ^ 2 ∂μ ∧ ∫ y, ⟪x, y⟫_ℝ ^ 2 ∂μ ≤ B * ‖x‖ ^ 2) :=
  rfl

/-- Unfolding characterization of `MeasureTheory.HasProbFrameBounds`. -/
@[simp, grind =]
theorem hasProbFrameBounds_iff (A B : ℝ) (μ : Measure E) :
    HasProbFrameBounds A B μ ↔
      IsProbabilityMeasure μ ∧ TauCeti.HasFiniteMoment 2 μ ∧ 0 < A ∧ A ≤ B ∧
        ∀ x : E, A * ‖x‖ ^ 2 ≤ ∫ y, ⟪x, y⟫_ℝ ^ 2 ∂μ ∧ ∫ y, ⟪x, y⟫_ℝ ^ 2 ∂μ ≤ B * ‖x‖ ^ 2 :=
  Iff.rfl

/-- A measure `μ` on a real inner product space `E` is a **probabilistic frame** if it satisfies
`HasProbFrameBounds A B μ` for some positive constants `0 < A ≤ B`. -/
def IsProbFrame (μ : Measure E) : Prop :=
  ∃ A B, HasProbFrameBounds A B μ

/-- Definitional equation for `MeasureTheory.IsProbFrame`. -/
theorem isProbFrame_def (μ : Measure E) :
    IsProbFrame μ = (∃ A B, HasProbFrameBounds A B μ) :=
  rfl

/-- Unfolding characterization of `MeasureTheory.IsProbFrame`. -/
@[simp, grind =]
theorem isProbFrame_iff (μ : Measure E) :
    IsProbFrame μ ↔ ∃ A B, HasProbFrameBounds A B μ :=
  Iff.rfl

/-- A measure `μ` on a real inner product space `E` is a **tight probabilistic frame** with frame
bound `A` if `μ` is a probability measure with finite second moment, `0 < A`, and
`∫ y, ⟪x, y⟫_ℝ ^ 2 ∂μ = A * ‖x‖ ^ 2` for every `x : E`. -/
def IsTightProbFrame (A : ℝ) (μ : Measure E) : Prop :=
  IsProbabilityMeasure μ ∧ TauCeti.HasFiniteMoment 2 μ ∧ 0 < A ∧
    ∀ x : E, ∫ y, ⟪x, y⟫_ℝ ^ 2 ∂μ = A * ‖x‖ ^ 2

/-- Definitional equation for `MeasureTheory.IsTightProbFrame`. -/
theorem isTightProbFrame_def (A : ℝ) (μ : Measure E) :
    IsTightProbFrame A μ =
      (IsProbabilityMeasure μ ∧ TauCeti.HasFiniteMoment 2 μ ∧ 0 < A ∧
        ∀ x : E, ∫ y, ⟪x, y⟫_ℝ ^ 2 ∂μ = A * ‖x‖ ^ 2) :=
  rfl

/-- Unfolding characterization of `MeasureTheory.IsTightProbFrame`. -/
@[simp, grind =]
theorem isTightProbFrame_iff (A : ℝ) (μ : Measure E) :
    IsTightProbFrame A μ ↔
      IsProbabilityMeasure μ ∧ TauCeti.HasFiniteMoment 2 μ ∧ 0 < A ∧
        ∀ x : E, ∫ y, ⟪x, y⟫_ℝ ^ 2 ∂μ = A * ‖x‖ ^ 2 :=
  Iff.rfl

/-- A measure `μ` on a real inner product space `E` is a **Parseval probabilistic frame** if `μ` is
a probability measure with finite second moment satisfying `∫ y, ⟪x, y⟫_ℝ ^ 2 ∂μ = ‖x‖ ^ 2` for
every `x : E`. -/
def IsParsevalProbFrame (μ : Measure E) : Prop :=
  IsProbabilityMeasure μ ∧ TauCeti.HasFiniteMoment 2 μ ∧
    ∀ x : E, ∫ y, ⟪x, y⟫_ℝ ^ 2 ∂μ = ‖x‖ ^ 2

/-- Definitional equation for `MeasureTheory.IsParsevalProbFrame`. -/
theorem isParsevalProbFrame_def (μ : Measure E) :
    IsParsevalProbFrame μ =
      (IsProbabilityMeasure μ ∧ TauCeti.HasFiniteMoment 2 μ ∧
        ∀ x : E, ∫ y, ⟪x, y⟫_ℝ ^ 2 ∂μ = ‖x‖ ^ 2) :=
  rfl

/-- Unfolding characterization of `MeasureTheory.IsParsevalProbFrame`. -/
@[simp, grind =]
theorem isParsevalProbFrame_iff (μ : Measure E) :
    IsParsevalProbFrame μ ↔
      IsProbabilityMeasure μ ∧ TauCeti.HasFiniteMoment 2 μ ∧
        ∀ x : E, ∫ y, ⟪x, y⟫_ℝ ^ 2 ∂μ = ‖x‖ ^ 2 :=
  Iff.rfl

theorem HasProbFrameBounds.isProbabilityMeasure {A B : ℝ} {μ : Measure E}
    (h : HasProbFrameBounds A B μ) : IsProbabilityMeasure μ :=
  h.1

theorem HasProbFrameBounds.hasFiniteMoment {A B : ℝ} {μ : Measure E}
    (h : HasProbFrameBounds A B μ) : TauCeti.HasFiniteMoment 2 μ :=
  h.2.1

theorem HasProbFrameBounds.lower_pos {A B : ℝ} {μ : Measure E}
    (h : HasProbFrameBounds A B μ) : 0 < A :=
  h.2.2.1

theorem HasProbFrameBounds.lower_le_upper {A B : ℝ} {μ : Measure E}
    (h : HasProbFrameBounds A B μ) : A ≤ B :=
  h.2.2.2.1

theorem HasProbFrameBounds.upper_pos {A B : ℝ} {μ : Measure E}
    (h : HasProbFrameBounds A B μ) : 0 < B :=
  h.lower_pos.trans_le h.lower_le_upper

theorem HasProbFrameBounds.lower_bound {A B : ℝ} {μ : Measure E}
    (h : HasProbFrameBounds A B μ) (x : E) : A * ‖x‖ ^ 2 ≤ ∫ y, ⟪x, y⟫_ℝ ^ 2 ∂μ :=
  (h.2.2.2.2 x).1

theorem HasProbFrameBounds.upper_bound {A B : ℝ} {μ : Measure E}
    (h : HasProbFrameBounds A B μ) (x : E) : ∫ y, ⟪x, y⟫_ℝ ^ 2 ∂μ ≤ B * ‖x‖ ^ 2 :=
  (h.2.2.2.2 x).2

/-- Probabilistic frame bounds are monotone under relaxing `[A, B]` to `[A', B']` with `0 < A'`. -/
theorem HasProbFrameBounds.mono {A B A' B' : ℝ} {μ : Measure E}
    (h : HasProbFrameBounds A B μ) (hA' : 0 < A') (hAA' : A' ≤ A) (hBB' : B ≤ B') :
    HasProbFrameBounds A' B' μ :=
  ⟨h.isProbabilityMeasure, h.hasFiniteMoment, hA', hAA'.trans (h.lower_le_upper.trans hBB'),
    fun x ↦
      ⟨(mul_le_mul_of_nonneg_right hAA' (sq_nonneg ‖x‖)).trans (h.lower_bound x),
       (h.upper_bound x).trans (mul_le_mul_of_nonneg_right hBB' (sq_nonneg ‖x‖))⟩⟩

theorem HasProbFrameBounds.isProbFrame {A B : ℝ} {μ : Measure E}
    (h : HasProbFrameBounds A B μ) : IsProbFrame μ :=
  ⟨A, B, h⟩

theorem IsProbFrame.isProbabilityMeasure {μ : Measure E} (h : IsProbFrame μ) :
    IsProbabilityMeasure μ :=
  let ⟨_, _, hAB⟩ := h; hAB.isProbabilityMeasure

theorem IsProbFrame.hasFiniteMoment {μ : Measure E} (h : IsProbFrame μ) :
    TauCeti.HasFiniteMoment 2 μ :=
  let ⟨_, _, hAB⟩ := h; hAB.hasFiniteMoment

theorem IsTightProbFrame.isProbabilityMeasure {A : ℝ} {μ : Measure E}
    (h : IsTightProbFrame A μ) : IsProbabilityMeasure μ :=
  h.1

theorem IsTightProbFrame.hasFiniteMoment {A : ℝ} {μ : Measure E}
    (h : IsTightProbFrame A μ) : TauCeti.HasFiniteMoment 2 μ :=
  h.2.1

theorem IsTightProbFrame.bound_pos {A : ℝ} {μ : Measure E}
    (h : IsTightProbFrame A μ) : 0 < A :=
  h.2.2.1

theorem IsTightProbFrame.integral_inner_sq {A : ℝ} {μ : Measure E}
    (h : IsTightProbFrame A μ) (x : E) : ∫ y, ⟪x, y⟫_ℝ ^ 2 ∂μ = A * ‖x‖ ^ 2 :=
  h.2.2.2 x

theorem isTightProbFrame_iff_hasProbFrameBounds {A : ℝ} {μ : Measure E} :
    IsTightProbFrame A μ ↔ HasProbFrameBounds A A μ := by
  refine ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.1, le_rfl, fun x ↦ ⟨(h.2.2.2 x).ge, (h.2.2.2 x).le⟩⟩,
    fun h ↦ ⟨h.1, h.2.1, h.2.2.1, fun x ↦ le_antisymm (h.2.2.2.2 x).2 (h.2.2.2.2 x).1⟩⟩

theorem IsTightProbFrame.hasProbFrameBounds {A : ℝ} {μ : Measure E}
    (h : IsTightProbFrame A μ) : HasProbFrameBounds A A μ :=
  isTightProbFrame_iff_hasProbFrameBounds.mp h

theorem IsTightProbFrame.isProbFrame {A : ℝ} {μ : Measure E}
    (h : IsTightProbFrame A μ) : IsProbFrame μ :=
  h.hasProbFrameBounds.isProbFrame

theorem IsParsevalProbFrame.isProbabilityMeasure {μ : Measure E}
    (h : IsParsevalProbFrame μ) : IsProbabilityMeasure μ :=
  h.1

theorem IsParsevalProbFrame.hasFiniteMoment {μ : Measure E}
    (h : IsParsevalProbFrame μ) : TauCeti.HasFiniteMoment 2 μ :=
  h.2.1

theorem IsParsevalProbFrame.integral_inner_sq {μ : Measure E}
    (h : IsParsevalProbFrame μ) (x : E) : ∫ y, ⟪x, y⟫_ℝ ^ 2 ∂μ = ‖x‖ ^ 2 :=
  h.2.2 x

theorem isParsevalProbFrame_iff_isTightProbFrame_one {μ : Measure E} :
    IsParsevalProbFrame μ ↔ IsTightProbFrame 1 μ := by
  simp [one_mul]

theorem isParsevalProbFrame_iff_hasProbFrameBounds_one {μ : Measure E} :
    IsParsevalProbFrame μ ↔ HasProbFrameBounds 1 1 μ :=
  isParsevalProbFrame_iff_isTightProbFrame_one.trans isTightProbFrame_iff_hasProbFrameBounds

theorem IsParsevalProbFrame.isTightProbFrame {μ : Measure E}
    (h : IsParsevalProbFrame μ) : IsTightProbFrame 1 μ :=
  isParsevalProbFrame_iff_isTightProbFrame_one.mp h

theorem IsParsevalProbFrame.hasProbFrameBounds {μ : Measure E}
    (h : IsParsevalProbFrame μ) : HasProbFrameBounds 1 1 μ :=
  isParsevalProbFrame_iff_hasProbFrameBounds_one.mp h

theorem IsParsevalProbFrame.isProbFrame {μ : Measure E}
    (h : IsParsevalProbFrame μ) : IsProbFrame μ :=
  h.hasProbFrameBounds.isProbFrame

end Predicates

/-! ### 2. Rank-one operator, integrability, and the probabilistic frame operator -/

section RankOneOperator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Rank-one self-adjoint frame operator `x ↦ ⟪y, x⟫_ℝ • y` associated with a vector `y : E`. -/
def rankOneFrameOp (y : E) : E →L[ℝ] E :=
  (innerSL ℝ y).smulRight y

/-- Definitional equation for `MeasureTheory.rankOneFrameOp`. -/
theorem rankOneFrameOp_def (y : E) :
    rankOneFrameOp y = (innerSL ℝ y).smulRight y :=
  rfl

@[simp, grind =]
theorem rankOneFrameOp_apply (y x : E) :
    rankOneFrameOp y x = ⟪y, x⟫_ℝ • y :=
  rfl

/-- Exact operator norm of `MeasureTheory.rankOneFrameOp`: `‖rankOneFrameOp y‖ = ‖y‖ ^ 2`. -/
@[simp, grind =]
theorem norm_rankOneFrameOp (y : E) : ‖rankOneFrameOp y‖ = ‖y‖ ^ 2 := by
  rw [rankOneFrameOp_def, ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, sq]

/-- Upper bound `‖rankOneFrameOp y‖ ≤ ‖y‖ ^ 2`. -/
theorem norm_rankOneFrameOp_le (y : E) : ‖rankOneFrameOp y‖ ≤ ‖y‖ ^ 2 :=
  (norm_rankOneFrameOp y).le

/-- Quadratic-Lipschitz perturbation bound for `MeasureTheory.rankOneFrameOp`:
`‖rankOneFrameOp x - rankOneFrameOp y‖ ≤ (‖x‖ + ‖y‖) * ‖x - y‖`. -/
theorem norm_rankOneFrameOp_sub_le (x y : E) :
    ‖rankOneFrameOp x - rankOneFrameOp y‖ ≤ (‖x‖ + ‖y‖) * ‖x - y‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hsplit : (rankOneFrameOp x - rankOneFrameOp y) v =
      ⟪x - y, v⟫_ℝ • x + ⟪y, v⟫_ℝ • (x - y) := by
    simp only [sub_apply, rankOneFrameOp_apply, inner_sub_left, sub_smul, smul_sub]
    abel
  rw [hsplit]
  calc ‖⟪x - y, v⟫_ℝ • x + ⟪y, v⟫_ℝ • (x - y)‖
      ≤ ‖⟪x - y, v⟫_ℝ • x‖ + ‖⟪y, v⟫_ℝ • (x - y)‖ := norm_add_le _ _
    _ = |⟪x - y, v⟫_ℝ| * ‖x‖ + |⟪y, v⟫_ℝ| * ‖x - y‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ (‖x - y‖ * ‖v‖) * ‖x‖ + (‖y‖ * ‖v‖) * ‖x - y‖ :=
        add_le_add
          (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm (x - y) v) (norm_nonneg x))
          (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm y v) (norm_nonneg (x - y)))
    _ = (‖x‖ + ‖y‖) * ‖x - y‖ * ‖v‖ := by ring

/-- Continuity of `y ↦ rankOneFrameOp y` in operator norm. -/
@[fun_prop]
theorem continuous_rankOneFrameOp : Continuous (rankOneFrameOp (E := E)) := by
  rw [Metric.continuous_iff]
  intro x₀ ε hε
  let M : ℝ := 2 * ‖x₀‖ + 1
  have hM : 0 < M := by positivity
  refine ⟨min 1 (ε / M), lt_min zero_lt_one (div_pos hε hM), fun x hx ↦ ?_⟩
  have h1 : ‖x - x₀‖ < 1 := by simpa only [dist_eq_norm] using hx.trans_le (min_le_left _ _)
  have h2 : ‖x - x₀‖ < ε / M := by simpa only [dist_eq_norm] using hx.trans_le (min_le_right _ _)
  have hnx : ‖x‖ ≤ ‖x₀‖ + 1 := by
    have := norm_add_le (x - x₀) x₀
    rw [sub_add_cancel] at this
    linarith
  calc dist (rankOneFrameOp x) (rankOneFrameOp x₀)
      = ‖rankOneFrameOp x - rankOneFrameOp x₀‖ := dist_eq_norm _ _
    _ ≤ (‖x‖ + ‖x₀‖) * ‖x - x₀‖ := norm_rankOneFrameOp_sub_le x x₀
    _ ≤ M * ‖x - x₀‖ := mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith) (norm_nonneg _)
    _ < M * (ε / M) := mul_lt_mul_of_pos_left h2 hM
    _ = ε := mul_div_cancel₀ _ hM.ne'

end RankOneOperator

section Integrability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [OpensMeasurableSpace E]

/-- Under `TauCeti.HasFiniteMoment 2 μ` on a finite measure `μ`, `y ↦ ⟪x, y⟫_ℝ ^ 2` is
integrable. -/
theorem integrable_inner_sq {μ : Measure E} [IsFiniteMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (x : E) :
    Integrable (fun y : E ↦ ⟪x, y⟫_ℝ ^ 2) μ := by
  refine integrable_of_norm_le_one_add_dist_rpow hμ zero_le_two (by simp) (x₀ := 0)
    (C := ‖x‖ ^ 2) ((innerSL ℝ x).continuous.pow 2).aestronglyMeasurable fun y ↦ ?_
  rw [Real.norm_of_nonneg (sq_nonneg _), dist_zero_right, Real.rpow_two]
  have hcs : ⟪x, y⟫_ℝ ^ 2 ≤ (‖x‖ * ‖y‖) ^ 2 := by
    rw [← sq_abs ⟪x, y⟫_ℝ]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm x y) 2
  calc ⟪x, y⟫_ℝ ^ 2 ≤ ‖x‖ ^ 2 * ‖y‖ ^ 2 := by simpa only [mul_pow] using hcs
    _ ≤ ‖x‖ ^ 2 * (1 + ‖y‖ ^ 2) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)

/-- Under `TauCeti.HasFiniteMoment 2 μ` on a finite measure `μ`, `y ↦ ⟪x₁, y⟫_ℝ * ⟪x₂, y⟫_ℝ` is
integrable. -/
theorem integrable_inner_mul_inner {μ : Measure E} [IsFiniteMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (x₁ x₂ : E) :
    Integrable (fun y : E ↦ ⟪x₁, y⟫_ℝ * ⟪x₂, y⟫_ℝ) μ := by
  refine integrable_of_norm_le_one_add_dist_rpow hμ zero_le_two (by simp) (x₀ := 0)
    (C := ‖x₁‖ * ‖x₂‖)
    (((innerSL ℝ x₁).continuous).mul (innerSL ℝ x₂).continuous).aestronglyMeasurable fun y ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, dist_zero_right, Real.rpow_two]
  calc |⟪x₁, y⟫_ℝ| * |⟪x₂, y⟫_ℝ|
      ≤ (‖x₁‖ * ‖y‖) * (‖x₂‖ * ‖y‖) :=
        mul_le_mul (abs_real_inner_le_norm x₁ y) (abs_real_inner_le_norm x₂ y) (abs_nonneg _)
          (by positivity)
    _ = ‖x₁‖ * ‖x₂‖ * ‖y‖ ^ 2 := by ring
    _ ≤ ‖x₁‖ * ‖x₂‖ * (1 + ‖y‖ ^ 2) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

variable [SecondCountableTopology E]

/-- Under `TauCeti.HasFiniteMoment 2 μ` on a finite measure `μ` over a second-countable real inner
product space, `y ↦ ⟪x, y⟫_ℝ • y` is Bochner integrable. -/
theorem integrable_inner_smul {μ : Measure E} [IsFiniteMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (x : E) :
    Integrable (fun y : E ↦ ⟪x, y⟫_ℝ • y) μ := by
  refine integrable_of_norm_le_one_add_dist_rpow hμ zero_le_two (by simp) (x₀ := 0)
    (C := ‖x‖) (((innerSL ℝ x).continuous).smul continuous_id).aestronglyMeasurable fun y ↦ ?_
  rw [norm_smul, Real.norm_eq_abs, dist_zero_right, Real.rpow_two]
  calc |⟪x, y⟫_ℝ| * ‖y‖ ≤ (‖x‖ * ‖y‖) * ‖y‖ :=
        mul_le_mul_of_nonneg_right (abs_real_inner_le_norm x y) (norm_nonneg y)
    _ = ‖x‖ * ‖y‖ ^ 2 := by ring
    _ ≤ ‖x‖ * (1 + ‖y‖ ^ 2) := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg x)

/-- Under `TauCeti.HasFiniteMoment 2 μ` on a finite measure `μ` over a second-countable real inner
product space, `rankOneFrameOp : E → (E →L[ℝ] E)` is Bochner integrable. -/
theorem integrable_rankOneFrameOp {μ : Measure E} [IsFiniteMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 2 μ) :
    Integrable (rankOneFrameOp (E := E)) μ := by
  refine integrable_of_norm_le_one_add_dist_rpow hμ zero_le_two (by simp) (x₀ := 0)
    (C := 1) continuous_rankOneFrameOp.aestronglyMeasurable fun y ↦ ?_
  rw [norm_rankOneFrameOp, dist_zero_right, Real.rpow_two, one_mul]
  linarith

end Integrability

section FrameOperator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- The **probabilistic frame operator** `S_μ = ∫ y, rankOneFrameOp y ∂μ : E →L[ℝ] E` of a measure
`μ` on a real inner product space `E`. -/
def probFrameOp (μ : Measure E) : E →L[ℝ] E :=
  ∫ y, rankOneFrameOp y ∂μ

/-- Definitional equation for `MeasureTheory.probFrameOp`. -/
theorem probFrameOp_def (μ : Measure E) :
    probFrameOp μ = ∫ y, rankOneFrameOp y ∂μ :=
  rfl

/-- Evaluation of `probFrameOp μ` on a vector `x : E` under finite second moment. -/
theorem probFrameOp_apply [OpensMeasurableSpace E] [SecondCountableTopology E] {μ : Measure E}
    [IsFiniteMeasure μ] (hμ : TauCeti.HasFiniteMoment 2 μ) (x : E) :
    probFrameOp μ x = ∫ y, ⟪x, y⟫_ℝ • y ∂μ := by
  rw [probFrameOp_def, ContinuousLinearMap.integral_apply (integrable_rankOneFrameOp hμ)]
  exact integral_congr_ae (ae_of_all μ fun y ↦ by
    dsimp only
    rw [rankOneFrameOp_apply, real_inner_comm])

section CompleteFrameOp

variable [CompleteSpace E]

private lemma inner_probFrameOp_right_of_integrable {μ : Measure E}
    (hint : Integrable (rankOneFrameOp (E := E)) μ) (x z : E) :
    ⟪x, probFrameOp μ z⟫_ℝ = ∫ y, ⟪x, y⟫_ℝ * ⟪z, y⟫_ℝ ∂μ := by
  have hz : Integrable (fun y : E ↦ rankOneFrameOp y z) μ :=
    (ContinuousLinearMap.apply ℝ E z).integrable_comp hint
  rw [probFrameOp_def, ContinuousLinearMap.integral_apply hint z,
    ← innerSL_apply_apply (𝕜 := ℝ) x, ← (innerSL ℝ x).integral_comp_comm hz]
  refine integral_congr_ae (ae_of_all μ fun y ↦ ?_)
  simp only [innerSL_apply_apply, rankOneFrameOp_apply, inner_smul_right, real_inner_comm y z,
    mul_comm]

/-- Bilinear form identity `⟪x, probFrameOp μ z⟫_ℝ = ∫ y, ⟪x, y⟫_ℝ * ⟪z, y⟫_ℝ ∂μ` under finite
second moment. -/
theorem inner_probFrameOp_right [OpensMeasurableSpace E] [SecondCountableTopology E]
    {μ : Measure E} [IsFiniteMeasure μ] (hμ : TauCeti.HasFiniteMoment 2 μ) (x z : E) :
    ⟪x, probFrameOp μ z⟫_ℝ = ∫ y, ⟪x, y⟫_ℝ * ⟪z, y⟫_ℝ ∂μ :=
  inner_probFrameOp_right_of_integrable (integrable_rankOneFrameOp hμ) x z

/-- Quadratic form identity `⟪x, probFrameOp μ x⟫_ℝ = ∫ y, ⟪x, y⟫_ℝ ^ 2 ∂μ` under finite second
moment. -/
theorem inner_probFrameOp_self [OpensMeasurableSpace E] [SecondCountableTopology E]
    {μ : Measure E} [IsFiniteMeasure μ] (hμ : TauCeti.HasFiniteMoment 2 μ) (x : E) :
    ⟪x, probFrameOp μ x⟫_ℝ = ∫ y, ⟪x, y⟫_ℝ ^ 2 ∂μ := by
  simpa only [sq] using inner_probFrameOp_right hμ x x

/-- The probabilistic frame operator `probFrameOp μ` is unconditionally self-adjoint. -/
theorem isSelfAdjoint_probFrameOp (μ : Measure E) : IsSelfAdjoint (probFrameOp μ) := by
  by_cases hint : Integrable (rankOneFrameOp (E := E)) μ
  · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x z
    simp only [ContinuousLinearMap.coe_coe]
    rw [real_inner_comm, inner_probFrameOp_right_of_integrable hint z x,
      inner_probFrameOp_right_of_integrable hint x z]
    exact integral_congr_ae (ae_of_all μ fun y ↦ mul_comm _ _)
  · rw [probFrameOp_def, integral_undef hint]
    exact IsSelfAdjoint.zero _

/-- The probabilistic frame operator `probFrameOp μ` is unconditionally Loewner nonnegative. -/
theorem probFrameOp_nonneg (μ : Measure E) : 0 ≤ probFrameOp μ := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
  refine ⟨isSelfAdjoint_probFrameOp μ, fun x ↦ ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real, real_inner_comm]
  by_cases hint : Integrable (rankOneFrameOp (E := E)) μ
  · rw [inner_probFrameOp_right_of_integrable hint x x]
    exact integral_nonneg fun y ↦ mul_self_nonneg ⟪x, y⟫_ℝ
  · rw [probFrameOp_def, integral_undef hint, zero_apply, inner_zero_right]

end CompleteFrameOp

section FiniteDimensionalTrace

variable [FiniteDimensional ℝ E] [OpensMeasurableSpace E]

/-- In finite dimension, the second moment of `μ` equals the trace of `probFrameOp μ`. -/
theorem integral_norm_sq_eq_trace_probFrameOp {μ : Measure E} [IsFiniteMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 2 μ) :
    ∫ y, ‖y‖ ^ 2 ∂μ = LinearMap.trace ℝ E (probFrameOp μ).toLinearMap := by
  let b := stdOrthonormalBasis ℝ E
  rw [ContinuousLinearMap.trace_toLinearMap_eq_sum_inner_orthonormalBasis (probFrameOp μ) b]
  have hsum : ∑ i, ⟪b i, probFrameOp μ (b i)⟫_ℝ = ∑ i, ∫ y, ⟪b i, y⟫_ℝ ^ 2 ∂μ :=
    Finset.sum_congr rfl fun i _ ↦ inner_probFrameOp_self hμ (b i)
  rw [hsum, ← integral_finsetSum Finset.univ fun i _ ↦ integrable_inner_sq hμ (b i)]
  refine integral_congr_ae (ae_of_all μ fun y ↦ ?_)
  have hparseval := b.sum_sq_norm_inner_right y
  simp only [Real.norm_eq_abs, sq_abs] at hparseval
  exact hparseval.symm

/-- Lower second-moment bound `finrank ℝ E * A ≤ ∫ y, ‖y‖ ^ 2 ∂μ` for frame bounds `(A, B)`. -/
theorem HasProbFrameBounds.le_integral_norm_sq {A B : ℝ} {μ : Measure E}
    (h : HasProbFrameBounds A B μ) :
    (Module.finrank ℝ E : ℝ) * A ≤ ∫ y, ‖y‖ ^ 2 ∂μ := by
  have hprob : IsProbabilityMeasure μ := h.isProbabilityMeasure
  let b := stdOrthonormalBasis ℝ E
  rw [integral_norm_sq_eq_trace_probFrameOp h.hasFiniteMoment,
    ContinuousLinearMap.trace_toLinearMap_eq_sum_inner_orthonormalBasis (probFrameOp μ) b]
  have hcard : (Module.finrank ℝ E : ℝ) * A = ∑ _i : Fin (Module.finrank ℝ E), A := by
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [hcard]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [inner_probFrameOp_self h.hasFiniteMoment (b i)]
  simpa only [b.orthonormal.norm_eq_one i, one_pow, mul_one] using h.lower_bound (b i)

/-- Upper second-moment bound `∫ y, ‖y‖ ^ 2 ∂μ ≤ finrank ℝ E * B` for frame bounds `(A, B)`. -/
theorem HasProbFrameBounds.integral_norm_sq_le {A B : ℝ} {μ : Measure E}
    (h : HasProbFrameBounds A B μ) :
    ∫ y, ‖y‖ ^ 2 ∂μ ≤ (Module.finrank ℝ E : ℝ) * B := by
  have hprob : IsProbabilityMeasure μ := h.isProbabilityMeasure
  let b := stdOrthonormalBasis ℝ E
  rw [integral_norm_sq_eq_trace_probFrameOp h.hasFiniteMoment,
    ContinuousLinearMap.trace_toLinearMap_eq_sum_inner_orthonormalBasis (probFrameOp μ) b]
  have hcard : (Module.finrank ℝ E : ℝ) * B = ∑ _i : Fin (Module.finrank ℝ E), B := by
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [hcard]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [inner_probFrameOp_self h.hasFiniteMoment (b i)]
  simpa only [b.orthonormal.norm_eq_one i, one_pow, mul_one] using h.upper_bound (b i)

/-- In finite dimension, a tight probabilistic frame with bound `A` has second moment
`finrank ℝ E * A`. -/
theorem IsTightProbFrame.integral_norm_sq_eq {A : ℝ} {μ : Measure E}
    (h : IsTightProbFrame A μ) :
    ∫ y, ‖y‖ ^ 2 ∂μ = (Module.finrank ℝ E : ℝ) * A :=
  le_antisymm h.hasProbFrameBounds.integral_norm_sq_le h.hasProbFrameBounds.le_integral_norm_sq

/-- In finite dimension, a Parseval probabilistic frame has second moment `finrank ℝ E`. -/
theorem IsParsevalProbFrame.integral_norm_sq_eq {μ : Measure E}
    (h : IsParsevalProbFrame μ) :
    ∫ y, ‖y‖ ^ 2 ∂μ = (Module.finrank ℝ E : ℝ) := by
  simpa only [mul_one] using h.isTightProbFrame.integral_norm_sq_eq

end FiniteDimensionalTrace

end FrameOperator

/-! ### 3. Operator-order and topological-support characterizations -/

section Characterizations

section HilbertSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E] [MeasurableSpace E] [OpensMeasurableSpace E]

/-- Operator-order characterization of probabilistic frame bounds: `HasProbFrameBounds A B μ` holds
iff `μ` is a probability measure with finite second moment, `0 < A ≤ B`, and
`A • 1 ≤ probFrameOp μ ≤ B • 1` in the Loewner order. -/
theorem hasProbFrameBounds_iff_probFrameOp {A B : ℝ} {μ : Measure E} :
    HasProbFrameBounds A B μ ↔
      IsProbabilityMeasure μ ∧ TauCeti.HasFiniteMoment 2 μ ∧ 0 < A ∧ A ≤ B ∧
        A • (1 : E →L[ℝ] E) ≤ probFrameOp μ ∧ probFrameOp μ ≤ B • (1 : E →L[ℝ] E) := by
  constructor
  · intro h
    have hprob : IsProbabilityMeasure μ := h.isProbabilityMeasure
    refine ⟨hprob, h.hasFiniteMoment, h.lower_pos, h.lower_le_upper, ?_⟩
    rw [ContinuousLinearMap.smul_one_le_and_le_smul_one_iff_formBounds
      (isSelfAdjoint_probFrameOp μ), ContinuousLinearMap.lowerFormBoundOn_iff,
      ContinuousLinearMap.upperFormBoundOn_iff]
    refine ⟨fun x _ ↦ ?_, fun x _ ↦ ?_⟩
    · rw [RCLike.re_to_real, real_inner_comm, inner_probFrameOp_self h.hasFiniteMoment x]
      exact h.lower_bound x
    · rw [RCLike.re_to_real, real_inner_comm, inner_probFrameOp_self h.hasFiniteMoment x]
      exact h.upper_bound x
  · rintro ⟨hprob, hmom, hA, hAB, hlo, hhi⟩
    have hforms := (ContinuousLinearMap.smul_one_le_and_le_smul_one_iff_formBounds
      (isSelfAdjoint_probFrameOp μ) A B).mp ⟨hlo, hhi⟩
    refine ⟨hprob, hmom, hA, hAB, fun x ↦ ⟨?_, ?_⟩⟩
    · have hx := (ContinuousLinearMap.lowerFormBoundOn_iff _ ⊤ A).mp hforms.1 x Submodule.mem_top
      rwa [RCLike.re_to_real, real_inner_comm, inner_probFrameOp_self hmom x] at hx
    · have hx := (ContinuousLinearMap.upperFormBoundOn_iff _ ⊤ B).mp hforms.2 x Submodule.mem_top
      rwa [RCLike.re_to_real, real_inner_comm, inner_probFrameOp_self hmom x] at hx

theorem HasProbFrameBounds.smul_one_le_probFrameOp {A B : ℝ} {μ : Measure E}
    (h : HasProbFrameBounds A B μ) : A • (1 : E →L[ℝ] E) ≤ probFrameOp μ :=
  (hasProbFrameBounds_iff_probFrameOp.mp h).2.2.2.2.1

theorem HasProbFrameBounds.probFrameOp_le_smul_one {A B : ℝ} {μ : Measure E}
    (h : HasProbFrameBounds A B μ) : probFrameOp μ ≤ B • (1 : E →L[ℝ] E) :=
  (hasProbFrameBounds_iff_probFrameOp.mp h).2.2.2.2.2

theorem HasProbFrameBounds.isStrictlyPositive_probFrameOp {A B : ℝ} {μ : Measure E}
    (h : HasProbFrameBounds A B μ) : IsStrictlyPositive (probFrameOp μ) :=
  ContinuousLinearMap.isStrictlyPositive_of_smul_one_le (isSelfAdjoint_probFrameOp μ)
    h.lower_pos h.smul_one_le_probFrameOp

theorem HasProbFrameBounds.opNorm_probFrameOp_le {A B : ℝ} {μ : Measure E}
    (h : HasProbFrameBounds A B μ) : ‖probFrameOp μ‖ ≤ B :=
  (isSelfAdjoint_probFrameOp μ).opNorm_le_of_bounds h.lower_pos.le h.lower_le_upper
    h.smul_one_le_probFrameOp h.probFrameOp_le_smul_one

/-- Operator characterization of probabilistic frames on any separable real Hilbert space:
`IsProbFrame μ` holds iff `μ` is a probability measure with finite second moment whose frame
operator `probFrameOp μ` is strictly positive. -/
theorem isProbFrame_iff_isStrictlyPositive_probFrameOp {μ : Measure E} :
    IsProbFrame μ ↔
      IsProbabilityMeasure μ ∧ TauCeti.HasFiniteMoment 2 μ ∧
        IsStrictlyPositive (probFrameOp μ) := by
  constructor
  · rintro ⟨A, B, hAB⟩
    exact ⟨hAB.isProbabilityMeasure, hAB.hasFiniteMoment, hAB.isStrictlyPositive_probFrameOp⟩
  · rintro ⟨hprob, hmom, hsp⟩
    obtain ⟨_, A, hA, hcoerc⟩ :=
      ContinuousLinearMap.isStrictlyPositive_iff_exists_coercive.mp hsp
    let B : ℝ := max A ‖probFrameOp μ‖
    refine ⟨A, B, hasProbFrameBounds_iff_probFrameOp.mpr ⟨hprob, hmom, hA, le_max_left _ _, ?_, ?_⟩⟩
    · rw [ContinuousLinearMap.smul_one_le_iff_lowerFormBoundOn (isSelfAdjoint_probFrameOp μ),
        ContinuousLinearMap.lowerFormBoundOn_iff]
      intro x _
      simpa only [RCLike.re_to_real, real_inner_comm] using hcoerc x
    · exact (ContinuousLinearMap.opNorm_le_iff_le_smul_one_of_nonneg (probFrameOp_nonneg μ)
        (hA.le.trans (le_max_left _ _))).mp (le_max_right _ _)

theorem IsProbFrame.isStrictlyPositive_probFrameOp {μ : Measure E} (h : IsProbFrame μ) :
    IsStrictlyPositive (probFrameOp μ) :=
  (isProbFrame_iff_isStrictlyPositive_probFrameOp.mp h).2.2

/-- Operator characterization of tight probabilistic frames: `IsTightProbFrame A μ` holds iff `μ` is
a probability measure with finite second moment, `0 < A`, and `probFrameOp μ = A • 1`. -/
theorem isTightProbFrame_iff_probFrameOp_eq_smul_one {A : ℝ} {μ : Measure E} :
    IsTightProbFrame A μ ↔
      IsProbabilityMeasure μ ∧ TauCeti.HasFiniteMoment 2 μ ∧ 0 < A ∧
        probFrameOp μ = A • (1 : E →L[ℝ] E) := by
  rw [isTightProbFrame_iff_hasProbFrameBounds, hasProbFrameBounds_iff_probFrameOp]
  constructor
  · rintro ⟨hprob, hmom, hA, -, hlo, hhi⟩
    exact ⟨hprob, hmom, hA, le_antisymm hhi hlo⟩
  · rintro ⟨hprob, hmom, hA, heq⟩
    exact ⟨hprob, hmom, hA, le_rfl, heq.ge, heq.le⟩

/-- Operator characterization of Parseval probabilistic frames: `IsParsevalProbFrame μ` holds iff
`μ` is a probability measure with finite second moment and `probFrameOp μ = 1`. -/
theorem isParsevalProbFrame_iff_probFrameOp_eq_one {μ : Measure E} :
    IsParsevalProbFrame μ ↔
      IsProbabilityMeasure μ ∧ TauCeti.HasFiniteMoment 2 μ ∧ probFrameOp μ = 1 := by
  rw [isParsevalProbFrame_iff_isTightProbFrame_one, isTightProbFrame_iff_probFrameOp_eq_smul_one]
  simp only [zero_lt_one, true_and, one_smul]

end HilbertSpace

section SupportCharacterization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [OpensMeasurableSpace E]

/-- **Topological-support characterization of probabilistic frames.** On a finite-dimensional real
inner product space `E`, `IsProbFrame μ` holds if and only if `μ` is a probability measure with
finite second moment whose topological support spans `E`. -/
theorem isProbFrame_iff_span_support_eq_top {μ : Measure E} :
    IsProbFrame μ ↔
      IsProbabilityMeasure μ ∧ TauCeti.HasFiniteMoment 2 μ ∧
        Submodule.span ℝ (Measure.support μ) = ⊤ := by
  constructor
  · rintro ⟨A, B, hAB⟩
    have hprob : IsProbabilityMeasure μ := hAB.isProbabilityMeasure
    refine ⟨hprob, hAB.hasFiniteMoment, ?_⟩
    rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
    intro x hx
    have hae : ∀ᵐ y ∂μ, ⟪x, y⟫_ℝ ^ 2 = 0 := by
      filter_upwards [Measure.support_mem_ae (μ := μ)] with y hy
      have hxy : ⟪x, y⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal _ x).mp hx y (Submodule.subset_span hy)
      simp [hxy]
    have hzero : ∫ y, ⟪x, y⟫_ℝ ^ 2 ∂μ = 0 := by
      rw [integral_congr_ae hae, integral_zero]
    have hle : A * ‖x‖ ^ 2 ≤ 0 := hzero ▸ hAB.lower_bound x
    have hnorm0 : ‖x‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hle hAB.lower_pos
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnorm0 (sq_nonneg ‖x‖)))
  · rintro ⟨hprob, hmom, hspan⟩
    rw [isProbFrame_iff_isStrictlyPositive_probFrameOp]
    refine ⟨hprob, hmom, ?_⟩
    rw [ContinuousLinearMap.isStrictlyPositive_iff_forall_pos_eigenvalues
      (isSelfAdjoint_probFrameOp μ) rfl]
    intro i
    let hsym := (isSelfAdjoint_probFrameOp μ).isSymmetric
    let b := hsym.eigenvectorBasis rfl
    have heig : hsym.eigenvalues rfl i = ∫ y, ⟪b i, y⟫_ℝ ^ 2 ∂μ := by
      have hbi : probFrameOp μ (b i) = hsym.eigenvalues rfl i • b i :=
        hsym.apply_eigenvectorBasis rfl i
      rw [← inner_probFrameOp_self hmom (b i), hbi, inner_smul_right, real_inner_self_eq_norm_sq,
        b.orthonormal.norm_eq_one i, one_pow, mul_one]
    have hnn : 0 ≤ hsym.eigenvalues rfl i := by
      rw [heig]
      exact integral_nonneg fun _ ↦ sq_nonneg _
    refine lt_of_le_of_ne hnn fun h0 ↦ ?_
    have hint0 : ∫ y, ⟪b i, y⟫_ℝ ^ 2 ∂μ = 0 := heig.symm.trans h0.symm
    have hae : (fun y : E ↦ ⟪b i, y⟫_ℝ ^ 2) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) (integrable_inner_sq hmom (b i))).mp
        hint0
    have hopen : IsOpen {y : E | ⟪b i, y⟫_ℝ ≠ 0} :=
      isOpen_ne.preimage (innerSL ℝ (b i)).continuous
    have hmeas0 : μ {y : E | ⟪b i, y⟫_ℝ ≠ 0} = 0 := by
      rw [Filter.EventuallyEq, ae_iff] at hae
      have hset : {y : E | ⟪b i, y⟫_ℝ ≠ 0} = {y : E | ¬ ⟪b i, y⟫_ℝ ^ 2 = 0} := by
        ext y; simp
      simpa only [hset, Pi.zero_apply] using hae
    have hsub := Measure.subset_compl_support_of_isOpen hopen hmeas0
    have horth : b i ∈ (Submodule.span ℝ (Measure.support μ))ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
        (fun u₁ u₂ _ _ h₁ h₂ ↦ by rw [inner_add_left, h₁, h₂, add_zero])
        (fun c u₁ _ h₁ ↦ by rw [inner_smul_left, h₁, mul_zero]) hu
      rw [real_inner_comm]
      by_contra hne
      exact hsub hne hy
    rw [hspan, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at horth
    exact b.orthonormal.ne_zero i horth

end SupportCharacterization

end Characterizations

/-! ### 4. Pushforwards, $W_2$-Lipschitz stability, canonical Parseval pushforward, and finite
bridges -/

section PushforwardAndLipschitz

/-- Pushforward of a measure with finite `p`-moment along a continuous linear map has finite
`p`-moment. -/
theorem hasFiniteMoment_map_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace E] [OpensMeasurableSpace E]
    [MeasurableSpace F] [BorelSpace F] {p : ℝ≥0∞} {μ : Measure E}
    (hμ : TauCeti.HasFiniteMoment p μ) (T : E →L[ℝ] F) :
    TauCeti.HasFiniteMoment p (μ.map T) :=
  hμ.map (fun _ ↦ measurable_edist_right) T.continuous.measurable T.lipschitzWith

section HilbertPushforward

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **$W_2$-Lipschitz stability of `probFrameOp`.** For probability measures `μ, ν` with finite
second moments, `‖probFrameOp μ - probFrameOp ν‖` is bounded by
`(√(∫ ‖x‖² dμ) + √(∫ ‖y‖² dν)) * W₂(μ, ν)`. -/
theorem norm_probFrameOp_sub_le [SecondCountableTopology E] {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : TauCeti.HasFiniteMoment 2 μ)
    (hν : TauCeti.HasFiniteMoment 2 ν) :
    ‖probFrameOp μ - probFrameOp ν‖ ≤
      (Real.sqrt (∫ x, ‖x‖ ^ 2 ∂μ) + Real.sqrt (∫ y, ‖y‖ ^ 2 ∂ν)) *
        (TauCeti.wassersteinEDist 2 μ ν).toReal := by
  have h := norm_integral_sub_integral_le_wassersteinEDist_toReal hμ hν zero_le_one le_rfl
    (f := rankOneFrameOp (E := E)) fun x y ↦ by
      simpa only [zero_add, one_mul] using norm_rankOneFrameOp_sub_le x y
  simpa only [probFrameOp_def, zero_add, one_mul] using h

variable [CompleteSpace E]

/-- Change of variables for quadratic inner-product integrals under a continuous linear map. -/
theorem integral_inner_sq_map_clm {μ : Measure E} (T : E →L[ℝ] E) (x : E) :
    ∫ y, ⟪x, y⟫_ℝ ^ 2 ∂(μ.map T) = ∫ y, ⟪T.adjoint x, y⟫_ℝ ^ 2 ∂μ := by
  rw [integral_map T.continuous.aemeasurable
    ((continuous_const.inner continuous_id).pow 2).aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all μ fun y ↦ ?_)
  dsimp only
  rw [ContinuousLinearMap.adjoint_inner_left]

variable [SecondCountableTopology E]

/-- Congruence formula `probFrameOp (μ.map T) = T ∘L probFrameOp μ ∘L T.adjoint` for pushing forward
a finite-second-moment measure along a continuous linear map `T`. -/
theorem probFrameOp_map_clm {μ : Measure E} [IsFiniteMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (T : E →L[ℝ] E) :
    probFrameOp (μ.map T) = T ∘L probFrameOp μ ∘L T.adjoint := by
  have hmap : TauCeti.HasFiniteMoment 2 (μ.map T) := hasFiniteMoment_map_clm hμ T
  have hfin : IsFiniteMeasure (μ.map T) := Measure.isFiniteMeasure_map μ T
  ext z
  refine ext_inner_left ℝ fun x ↦ ?_
  rw [inner_probFrameOp_right hmap x z,
    integral_map T.continuous.aemeasurable
      ((continuous_const.inner continuous_id).mul
        (continuous_const.inner continuous_id)).aestronglyMeasurable]
  have hrew : ∫ y, ⟪x, T y⟫_ℝ * ⟪z, T y⟫_ℝ ∂μ =
      ∫ y, ⟪T.adjoint x, y⟫_ℝ * ⟪T.adjoint z, y⟫_ℝ ∂μ :=
    integral_congr_ae (ae_of_all μ fun y ↦ by
      dsimp only
      rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left])
  rw [hrew, ← inner_probFrameOp_right hμ (T.adjoint x) (T.adjoint z),
    ContinuousLinearMap.adjoint_inner_left]
  rfl

/-- Pointwise quadratic-form $W_2$-Lipschitz bound for `x ↦ ∫ ⟪x, y⟫² dμ`. -/
theorem abs_integral_inner_sq_sub_le {μ ν : Measure E} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : TauCeti.HasFiniteMoment 2 μ)
    (hν : TauCeti.HasFiniteMoment 2 ν) (x : E) :
    |∫ y, ⟪x, y⟫_ℝ ^ 2 ∂μ - ∫ y, ⟪x, y⟫_ℝ ^ 2 ∂ν| ≤
      ‖x‖ ^ 2 * (Real.sqrt (∫ y, ‖y‖ ^ 2 ∂μ) + Real.sqrt (∫ y, ‖y‖ ^ 2 ∂ν)) *
        (TauCeti.wassersteinEDist 2 μ ν).toReal := by
  have heq : ∫ y, ⟪x, y⟫_ℝ ^ 2 ∂μ - ∫ y, ⟪x, y⟫_ℝ ^ 2 ∂ν =
      ⟪x, (probFrameOp μ - probFrameOp ν) x⟫_ℝ := by
    rw [← inner_probFrameOp_self hμ x, ← inner_probFrameOp_self hν x,
      sub_apply, inner_sub_right]
  rw [heq]
  calc |⟪x, (probFrameOp μ - probFrameOp ν) x⟫_ℝ|
      ≤ ‖x‖ * ‖(probFrameOp μ - probFrameOp ν) x‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖x‖ * (‖probFrameOp μ - probFrameOp ν‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ x) (norm_nonneg x)
    _ = ‖x‖ ^ 2 * ‖probFrameOp μ - probFrameOp ν‖ := by ring
    _ ≤ ‖x‖ ^ 2 * ((Real.sqrt (∫ y, ‖y‖ ^ 2 ∂μ) + Real.sqrt (∫ y, ‖y‖ ^ 2 ∂ν)) *
          (TauCeti.wassersteinEDist 2 μ ν).toReal) :=
        mul_le_mul_of_nonneg_left (norm_probFrameOp_sub_le hμ hν) (sq_nonneg _)
    _ = ‖x‖ ^ 2 * (Real.sqrt (∫ y, ‖y‖ ^ 2 ∂μ) + Real.sqrt (∫ y, ‖y‖ ^ 2 ∂ν)) *
          (TauCeti.wassersteinEDist 2 μ ν).toReal := by ring

end HilbertPushforward

section WassersteinLinearPushforward

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

private lemma eLpNorm_enorm_id_toReal_eq_sqrt {μ : Measure E} [IsFiniteMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 2 μ) :
    (eLpNorm (fun x : E ↦ (‖x‖ₑ : ℝ≥0∞)) 2 μ).toReal = Real.sqrt (∫ x, ‖x‖ ^ 2 ∂μ) := by
  have hint : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ := by
    simpa only [dist_zero_right, Real.rpow_two] using
      integrable_dist_rpow_of_hasFiniteMoment hμ zero_le_two (by simp) (0 : E)
  have hpow : (eLpNorm (fun x : E ↦ (‖x‖ₑ : ℝ≥0∞)) 2 μ) ^ (2 : ℝ) =
      ENNReal.ofReal (∫ x, ‖x‖ ^ 2 ∂μ) := by
    have hr := TauCeti.eLpNorm_rpow_eq_lintegral (μ := μ) (f := fun x : E ↦ (‖x‖ₑ : ℝ≥0∞))
      two_ne_zero ENNReal.ofNat_ne_top continuous_eNorm.aemeasurable
    simp only [ENNReal.toReal_ofNat] at hr
    rw [hr, ofReal_integral_eq_lintegral_ofReal hint (ae_of_all μ fun _ ↦ sq_nonneg _)]
    refine lintegral_congr fun x ↦ ?_
    rw [ENNReal.rpow_two, ENNReal.ofReal_pow (norm_nonneg x), ofReal_norm]
  have hsq := congrArg ENNReal.toReal hpow
  rw [ENNReal.rpow_two, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)] at hsq
  rw [← hsq, Real.sqrt_sq ENNReal.toReal_nonneg]

variable [NormedSpace ℝ E] [SecondCountableTopology E]

/-- Operator-perturbation $W_2$-bound for pushing a single measure forward along two continuous
linear maps: `W₂(S_# μ, T_# μ).toReal ≤ ‖S - T‖ * √(∫ ‖x‖² dμ)`. -/
theorem wassersteinEDist_two_map_clm_self_toReal_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F] {μ : Measure E} [IsFiniteMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (S T : E →L[ℝ] F) :
    (TauCeti.wassersteinEDist 2 (μ.map S) (μ.map T)).toReal ≤
      ‖S - T‖ * Real.sqrt (∫ x, ‖x‖ ^ 2 ∂μ) := by
  have hπ : TauCeti.IsCoupling (TauCeti.graphPlan id μ) μ μ :=
    TauCeti.isCoupling_graphPlan_id μ
  have hW : TauCeti.wassersteinEDist 2 (μ.map S) (μ.map T) ≤
      ‖S - T‖ₑ * eLpNorm (fun x : E ↦ (‖x‖ₑ : ℝ≥0∞)) 2 μ := by
    calc TauCeti.wassersteinEDist 2 (μ.map S) (μ.map T)
        ≤ eLpNorm (fun z : E × E ↦ edist (S z.1) (T z.2)) 2 (TauCeti.graphPlan id μ) :=
          TauCeti.wassersteinEDist_map_le_eLpNorm hπ S.continuous.aestronglyMeasurable
            T.continuous.aestronglyMeasurable
      _ = eLpNorm (fun x : E ↦ edist (S x) (T x)) 2 μ := by
          rw [TauCeti.graphPlan_def]
          exact eLpNorm_map_measure
            (continuous_edist.comp ((S.continuous.comp continuous_fst).prodMk
              (T.continuous.comp continuous_snd))).aestronglyMeasurable
            (continuous_id.prodMk continuous_id).aemeasurable
      _ ≤ (‖S - T‖₊ : ℝ≥0) • eLpNorm (fun x : E ↦ (‖x‖ₑ : ℝ≥0∞)) 2 μ := by
          refine eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (p := 2)
            (continuous_edist.comp (S.continuous.prodMk T.continuous)).aestronglyMeasurable
            (ae_of_all μ fun x ↦ ?_)
          dsimp only [Function.comp_apply]
          rw [eNorm_eq_self, eNorm_eq_self, eDist_eq_eNorm_sub, ← sub_apply]
          exact ENNReal.coe_le_coe.mpr ((S - T).le_opNNNorm x)
      _ = ‖S - T‖ₑ * eLpNorm (fun x : E ↦ (‖x‖ₑ : ℝ≥0∞)) 2 μ := rfl
  have hne_id : eLpNorm (fun x : E ↦ (‖x‖ₑ : ℝ≥0∞)) 2 μ ≠ ∞ := by
    have hmem := hμ.memLp_id
    have heq : eLpNorm (fun x : E ↦ (‖x‖ₑ : ℝ≥0∞)) 2 μ = eLpNorm (id : E → E) 2 μ :=
      eLpNorm_congr_eNorm_ae continuous_eNorm.aestronglyMeasurable
        continuous_id.aestronglyMeasurable (ae_of_all μ fun x ↦ by simp)
    rw [heq]
    exact hmem.eLpNorm_ne_top
  have hne : ‖S - T‖ₑ * eLpNorm (fun x : E ↦ (‖x‖ₑ : ℝ≥0∞)) 2 μ ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top hne_id
  calc (TauCeti.wassersteinEDist 2 (μ.map S) (μ.map T)).toReal
      ≤ (‖S - T‖ₑ * eLpNorm (fun x : E ↦ (‖x‖ₑ : ℝ≥0∞)) 2 μ).toReal :=
        ENNReal.toReal_mono hne hW
    _ = ‖S - T‖ * (eLpNorm (fun x : E ↦ (‖x‖ₑ : ℝ≥0∞)) 2 μ).toReal := by
        rw [ENNReal.toReal_mul, toReal_eNorm]
    _ = ‖S - T‖ * Real.sqrt (∫ x, ‖x‖ ^ 2 ∂μ) := by
        rw [eLpNorm_enorm_id_toReal_eq_sqrt hμ]

/-- Combined operator-and-measure $W_2$-perturbation bound for linear pushforwards:
`W₂(S_# μ, T_# ν).toReal ≤ ‖S - T‖ * √(∫ ‖x‖² dμ) + ‖T‖ * W₂(μ, ν).toReal`. -/
theorem wassersteinEDist_two_map_clm_toReal_le [CompleteSpace E] {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : TauCeti.HasFiniteMoment 2 μ)
    (hν : TauCeti.HasFiniteMoment 2 ν) (S T : E →L[ℝ] E) :
    (TauCeti.wassersteinEDist 2 (μ.map S) (ν.map T)).toReal ≤
      ‖S - T‖ * Real.sqrt (∫ x, ‖x‖ ^ 2 ∂μ) + ‖T‖ * (TauCeti.wassersteinEDist 2 μ ν).toReal := by
  have hprobS : IsProbabilityMeasure (μ.map S) :=
    (Measure.isProbabilityMeasure_map_iff S.continuous.aemeasurable).2 inferInstance
  have hprobT : IsProbabilityMeasure (μ.map T) :=
    (Measure.isProbabilityMeasure_map_iff T.continuous.aemeasurable).2 inferInstance
  have hprobνT : IsProbabilityMeasure (ν.map T) :=
    (Measure.isProbabilityMeasure_map_iff T.continuous.aemeasurable).2 inferInstance
  have hW_ne : TauCeti.wassersteinEDist 2 μ ν ≠ ∞ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
      hμ).1 hν
  have h1_ne : TauCeti.wassersteinEDist 2 (μ.map S) (μ.map T) ≠ ∞ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
      (hasFiniteMoment_map_clm hμ S)).1 (hasFiniteMoment_map_clm hμ T)
  have h2_ne : TauCeti.wassersteinEDist 2 (μ.map T) (ν.map T) ≠ ∞ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
      (hasFiniteMoment_map_clm hμ T)).1 (hasFiniteMoment_map_clm hν T)
  have htri : TauCeti.wassersteinEDist 2 (μ.map S) (ν.map T) ≤
      TauCeti.wassersteinEDist 2 (μ.map S) (μ.map T) +
        TauCeti.wassersteinEDist 2 (μ.map T) (ν.map T) :=
    TauCeti.wassersteinEDist_triangle measurable_edist (by norm_num) (μ.map S) (μ.map T) (ν.map T)
  have hlip : TauCeti.wassersteinEDist 2 (μ.map T) (ν.map T) ≤
      ‖T‖ₑ * TauCeti.wassersteinEDist 2 μ ν :=
    TauCeti.wassersteinEDist_map_le_mul measurable_edist T.continuous.measurable T.lipschitzWith μ ν
  have hlip_real : (TauCeti.wassersteinEDist 2 (μ.map T) (ν.map T)).toReal ≤
      ‖T‖ * (TauCeti.wassersteinEDist 2 μ ν).toReal := by
    calc (TauCeti.wassersteinEDist 2 (μ.map T) (ν.map T)).toReal
        ≤ (‖T‖ₑ * TauCeti.wassersteinEDist 2 μ ν).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hW_ne) hlip
      _ = ‖T‖ * (TauCeti.wassersteinEDist 2 μ ν).toReal := by
          rw [ENNReal.toReal_mul, toReal_eNorm]
  calc (TauCeti.wassersteinEDist 2 (μ.map S) (ν.map T)).toReal
      ≤ (TauCeti.wassersteinEDist 2 (μ.map S) (μ.map T) +
          TauCeti.wassersteinEDist 2 (μ.map T) (ν.map T)).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h1_ne, h2_ne⟩) htri
    _ = (TauCeti.wassersteinEDist 2 (μ.map S) (μ.map T)).toReal +
          (TauCeti.wassersteinEDist 2 (μ.map T) (ν.map T)).toReal :=
        ENNReal.toReal_add h1_ne h2_ne
    _ ≤ ‖S - T‖ * Real.sqrt (∫ x, ‖x‖ ^ 2 ∂μ) +
          ‖T‖ * (TauCeti.wassersteinEDist 2 μ ν).toReal :=
        add_le_add (wassersteinEDist_two_map_clm_self_toReal_le hμ S T) hlip_real

end WassersteinLinearPushforward

section CanonicalParseval

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E]

/-- The **canonical Parseval pushforward** `μ† = (S_μ⁻¹/²)♯ μ` associated with a measure `μ` on a
complete real inner product space `E`. When `μ` is a probabilistic frame, `μ†` is a Parseval
probabilistic frame with frame operator `1`. -/
def canonicalParsevalProbFrame (μ : Measure E) : Measure E :=
  μ.map (probFrameOp μ).invSqrt

/-- Definitional equation for `MeasureTheory.canonicalParsevalProbFrame`. -/
theorem canonicalParsevalProbFrame_def (μ : Measure E) :
    canonicalParsevalProbFrame μ = μ.map (probFrameOp μ).invSqrt :=
  rfl

variable [BorelSpace E]

/-- Pushing a probability measure forward to its canonical Parseval transform preserves total
mass `1`. -/
theorem isProbabilityMeasure_canonicalParsevalProbFrame (μ : Measure E)
    [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (canonicalParsevalProbFrame μ) :=
  (Measure.isProbabilityMeasure_map_iff (probFrameOp μ).invSqrt.continuous.aemeasurable).2
    inferInstance

/-- The canonical Parseval pushforward preserves finite `p`-moments for every `p : ℝ≥0∞`. -/
theorem hasFiniteMoment_canonicalParsevalProbFrame {p : ℝ≥0∞} {μ : Measure E}
    (hμ : TauCeti.HasFiniteMoment p μ) :
    TauCeti.HasFiniteMoment p (canonicalParsevalProbFrame μ) :=
  hasFiniteMoment_map_clm hμ (probFrameOp μ).invSqrt

/-- Change of variables for Bochner integration against `MeasureTheory.canonicalParsevalProbFrame`.
-/
theorem integral_canonicalParsevalProbFrame {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure E) {f : E → F} (hf : AEStronglyMeasurable f (canonicalParsevalProbFrame μ)) :
    ∫ y, f y ∂canonicalParsevalProbFrame μ = ∫ y, f ((probFrameOp μ).invSqrt y) ∂μ :=
  integral_map (probFrameOp μ).invSqrt.continuous.aemeasurable hf

section SecondCountableCanonical

variable [SecondCountableTopology E]

/-- The frame operator of the canonical Parseval pushforward of any probabilistic frame is `1`. -/
theorem probFrameOp_canonicalParsevalProbFrame {μ : Measure E} (hμ : IsProbFrame μ) :
    probFrameOp (canonicalParsevalProbFrame μ) = 1 := by
  have hprob : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  rw [canonicalParsevalProbFrame_def, probFrameOp_map_clm hμ.hasFiniteMoment,
    ContinuousLinearMap.adjoint_invSqrt,
    ContinuousLinearMap.invSqrt_comp_self_comp_invSqrt hμ.isStrictlyPositive_probFrameOp]

/-- The canonical Parseval pushforward of any probabilistic frame is a Parseval probabilistic frame.
-/
theorem isParsevalProbFrame_canonicalParsevalProbFrame {μ : Measure E} (hμ : IsProbFrame μ) :
    IsParsevalProbFrame (canonicalParsevalProbFrame μ) := by
  have hprob : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  exact isParsevalProbFrame_iff_probFrameOp_eq_one.mpr
    ⟨isProbabilityMeasure_canonicalParsevalProbFrame μ,
     hasFiniteMoment_canonicalParsevalProbFrame hμ.hasFiniteMoment,
     probFrameOp_canonicalParsevalProbFrame hμ⟩

/-- A Parseval probabilistic frame is fixed by `MeasureTheory.canonicalParsevalProbFrame`. -/
theorem canonicalParsevalProbFrame_eq_self_of_isParsevalProbFrame {μ : Measure E}
    (hμ : IsParsevalProbFrame μ) :
    canonicalParsevalProbFrame μ = μ := by
  have hS : probFrameOp μ = 1 := (isParsevalProbFrame_iff_probFrameOp_eq_one.mp hμ).2.2
  have h1 : (1 : E →L[ℝ] E).invSqrt = 1 := ContinuousLinearMap.invSqrt_one
  rw [canonicalParsevalProbFrame_def, hS, h1]
  exact Measure.map_id

/-- Image-measure formula `μ†(s) = μ(S_μ^{1/2} '' s)` for measurable sets `s` and any probabilistic
frame `μ`. -/
theorem canonicalParsevalProbFrame_apply_eq_image_cfcSqrt {μ : Measure E} (hμ : IsProbFrame μ)
    {s : Set E} (hs : MeasurableSet s) :
    canonicalParsevalProbFrame μ s = μ (⇑(CFC.sqrt (probFrameOp μ)) '' s) := by
  have hsp : IsStrictlyPositive (probFrameOp μ) := hμ.isStrictlyPositive_probFrameOp
  rw [canonicalParsevalProbFrame_def,
    Measure.map_apply (probFrameOp μ).invSqrt.continuous.measurable hs]
  congr 1
  ext x
  simp only [Set.mem_preimage, Set.mem_image]
  constructor
  · intro hx
    exact ⟨(probFrameOp μ).invSqrt x, hx, ContinuousLinearMap.cfcSqrt_apply_invSqrt hsp x⟩
  · rintro ⟨y, hy, rfl⟩
    rwa [ContinuousLinearMap.invSqrt_apply_cfcSqrt hsp y]

end SecondCountableCanonical

end CanonicalParseval

section FiniteBridges

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [MeasurableSpace E]

/-- Operator formula for `probFrameOp` on a finite weighted probability measure with nonnegative
weights. -/
theorem probFrameOp_finiteProbMeasure [MeasurableSingletonClass E] (Φ : ι → E) {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) :
    probFrameOp (finiteProbMeasure Φ w) = ∑ i, w i • rankOneFrameOp (Φ i) := by
  rw [probFrameOp_def, integral_finiteProbMeasure Φ hw]

/-- Evaluation formula for `probFrameOp` on a finite weighted probability measure with nonnegative
weights. -/
theorem probFrameOp_finiteProbMeasure_apply [MeasurableSingletonClass E] (Φ : ι → E) {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (x : E) :
    probFrameOp (finiteProbMeasure Φ w) x = ∑ i, (w i * ⟪x, Φ i⟫_ℝ) • Φ i := by
  rw [probFrameOp_finiteProbMeasure Φ hw]
  simp only [sum_apply, smul_apply, rankOneFrameOp_apply, real_inner_comm _ x, smul_smul]

/-- Evaluation formula for `probFrameOp` on a uniform finite probability measure. -/
theorem probFrameOp_uniformProbMeasure_apply [MeasurableSingletonClass E] (Φ : ι → E) (x : E) :
    probFrameOp (uniformProbMeasure Φ) x =
      (Fintype.card ι : ℝ)⁻¹ • ∑ i, ⟪x, Φ i⟫_ℝ • Φ i := by
  rw [uniformProbMeasure_def, probFrameOp_finiteProbMeasure_apply Φ (fun _ ↦ by positivity),
    Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (smul_smul _ _ _).symm

/-- Pushforward formula for the canonical Parseval transform of a finite weighted measure. -/
theorem canonicalParsevalProbFrame_finiteProbMeasure [BorelSpace E] (Φ : ι → E) (w : ι → ℝ) :
    canonicalParsevalProbFrame (finiteProbMeasure Φ w) =
      finiteProbMeasure (fun i ↦ (probFrameOp (finiteProbMeasure Φ w)).invSqrt (Φ i)) w :=
  map_finiteProbMeasure Φ w (probFrameOp (finiteProbMeasure Φ w)).invSqrt.continuous.measurable

end FiniteBridges

end PushforwardAndLipschitz

/-! ### 5. Non-vacuity and sharpness witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private lemma integral_inner_sq_uniformProbMeasure_finTwo (Φ : Fin 2 → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    ∫ y, ⟪x, y⟫_ℝ ^ 2 ∂uniformProbMeasure Φ =
      (2 : ℝ)⁻¹ * (⟪x, Φ 0⟫_ℝ ^ 2 + ⟪x, Φ 1⟫_ℝ ^ 2) := by
  rw [integral_uniformProbMeasure, Fintype.card_fin, Fin.sum_univ_two, smul_eq_mul]
  norm_num

private lemma norm_sq_finTwo_eq_sum_inner_basis (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = ⟪x, EuclideanSpace.basisFun (Fin 2) ℝ 0⟫_ℝ ^ 2 +
      ⟪x, EuclideanSpace.basisFun (Fin 2) ℝ 1⟫_ℝ ^ 2 := by
  have h := (EuclideanSpace.basisFun (Fin 2) ℝ).sum_sq_norm_inner_right x
  rw [Fin.sum_univ_two] at h
  simp only [Real.norm_eq_abs, sq_abs, real_inner_comm] at h
  exact h.symm

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: the uniform measure on the standard
orthonormal basis is a tight probabilistic frame with bound `1/2`, and not Parseval. -/
theorem exists_isTightProbFrame_not_isParsevalProbFrame_finTwo :
    ∃ μ : Measure (EuclideanSpace ℝ (Fin 2)),
      IsTightProbFrame (2 : ℝ)⁻¹ μ ∧ ¬ IsParsevalProbFrame μ := by
  let Φ : Fin 2 → EuclideanSpace ℝ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℝ
  refine ⟨uniformProbMeasure Φ, ?_, ?_⟩
  · refine ⟨isProbabilityMeasure_uniformProbMeasure Φ,
      hasFiniteMoment_finiteProbMeasure 2 Φ _, by norm_num, fun x ↦ ?_⟩
    rw [integral_inner_sq_uniformProbMeasure_finTwo, norm_sq_finTwo_eq_sum_inner_basis]
  · intro hP
    have h0 := hP.integral_inner_sq (Φ 0)
    rw [integral_inner_sq_uniformProbMeasure_finTwo, norm_sq_finTwo_eq_sum_inner_basis] at h0
    have hnorm : ‖Φ 0‖ = 1 := (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.norm_eq_one 0
    have hsq : ⟪Φ 0, Φ 0⟫_ℝ ^ 2 + ⟪Φ 0, Φ 1⟫_ℝ ^ 2 = 1 := by
      rw [← norm_sq_finTwo_eq_sum_inner_basis (Φ 0), hnorm, one_pow]
    linarith

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: the uniform measure on `√2 • e₀, √2 • e₁`
is a Parseval probabilistic frame. -/
theorem exists_isParsevalProbFrame_finTwo :
    ∃ μ : Measure (EuclideanSpace ℝ (Fin 2)), IsParsevalProbFrame μ := by
  let Φ : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    fun i ↦ Real.sqrt 2 • EuclideanSpace.basisFun (Fin 2) ℝ i
  refine ⟨uniformProbMeasure Φ, isProbabilityMeasure_uniformProbMeasure Φ,
    hasFiniteMoment_finiteProbMeasure 2 Φ _, fun x ↦ ?_⟩
  rw [integral_inner_sq_uniformProbMeasure_finTwo]
  simp only [Φ, inner_smul_right, mul_pow, Real.sq_sqrt zero_le_two]
  rw [norm_sq_finTwo_eq_sum_inner_basis x]
  ring

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: the anisotropic uniform measure
`(1/2) δ_{e₀} + (1/2) δ_{2 e₁}` is a probabilistic frame with bounds `(1/2, 2)`, and not tight for
any constant `A`. -/
theorem exists_isProbFrame_not_isTightProbFrame_finTwo :
    ∃ μ : Measure (EuclideanSpace ℝ (Fin 2)),
      HasProbFrameBounds (2 : ℝ)⁻¹ 2 μ ∧ IsProbFrame μ ∧ ∀ A : ℝ, ¬ IsTightProbFrame A μ := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  let Φ : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ if i = 0 then e 0 else (2 : ℝ) • e 1
  have hval (x : EuclideanSpace ℝ (Fin 2)) :
      ∫ y, ⟪x, y⟫_ℝ ^ 2 ∂uniformProbMeasure Φ =
        (2 : ℝ)⁻¹ * ⟪x, e 0⟫_ℝ ^ 2 + 2 * ⟪x, e 1⟫_ℝ ^ 2 := by
    rw [integral_inner_sq_uniformProbMeasure_finTwo]
    simp only [Φ, ite_true, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ite_false, inner_smul_right]
    ring
  have hbounds : HasProbFrameBounds (2 : ℝ)⁻¹ 2 (uniformProbMeasure Φ) := by
    refine ⟨isProbabilityMeasure_uniformProbMeasure Φ, hasFiniteMoment_finiteProbMeasure 2 Φ _,
      by norm_num, by norm_num, fun x ↦ ?_⟩
    rw [hval x, norm_sq_finTwo_eq_sum_inner_basis x]
    constructor <;> nlinarith [sq_nonneg ⟪x, e 0⟫_ℝ, sq_nonneg ⟪x, e 1⟫_ℝ]
  refine ⟨uniformProbMeasure Φ, hbounds, hbounds.isProbFrame, fun A hT ↦ ?_⟩
  have h0 := hT.integral_inner_sq (e 0)
  have h1 := hT.integral_inner_sq (e 1)
  rw [hval] at h0 h1
  have he00 : ⟪e 0, e 0⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, e.orthonormal.norm_eq_one 0, one_pow]
  have he11 : ⟪e 1, e 1⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, e.orthonormal.norm_eq_one 1, one_pow]
  have he01 : ⟪e 0, e 1⟫_ℝ = 0 := e.orthonormal.2 (by decide)
  have he10 : ⟪e 1, e 0⟫_ℝ = 0 := e.orthonormal.2 (by decide)
  rw [he00, he01, e.orthonormal.norm_eq_one 0] at h0
  rw [he10, he11, e.orthonormal.norm_eq_one 1] at h1
  linarith

/-- Sharpness witness on `EuclideanSpace ℝ (Fin 2)`: the Dirac mass at `e₀` is a probability
measure with finite second moment, yet fails `IsProbFrame` because its support does not span. -/
theorem exists_not_isProbFrame_dirac_finTwo :
    ∃ μ : Measure (EuclideanSpace ℝ (Fin 2)),
      IsProbabilityMeasure μ ∧ TauCeti.HasFiniteMoment 2 μ ∧ ¬ IsProbFrame μ := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  refine ⟨Measure.dirac (e 0), inferInstance, TauCeti.hasFiniteMoment_dirac 2 (e 0), ?_⟩
  rintro ⟨A, B, hAB⟩
  have h1 := hAB.lower_bound (e 1)
  rw [integral_dirac, e.orthonormal.2 (by decide : (1 : Fin 2) ≠ 0), zero_pow two_ne_zero,
    e.orthonormal.norm_eq_one 1, one_pow, mul_one] at h1
  linarith [hAB.lower_pos]

end Witnesses

end MeasureTheory
