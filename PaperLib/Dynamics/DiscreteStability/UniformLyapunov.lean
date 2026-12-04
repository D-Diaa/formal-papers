module

public import PaperLib.Analysis.ODE.ControlBarrier
public import PaperLib.Optimization.Control.InvariantSet

import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Positive-Definite State Measures and Uniform Discrete-Time Lyapunov Stability

Reusable discrete-time nonlinear Lyapunov stability infrastructure on topological, pseudometric,
and normed spaces (Grüne & Pannek, *Nonlinear Model Predictive Control*, 2nd ed., Springer, 2017,
Chapter 2, Theorem 2.19; Grimm, Messina, Tuna & Teel, *IEEE Trans. Automat. Control* 50(5),
546–558, 2005), built on `ODE.IsClassK`, `ODE.IsClassKInf`, and
`Dynamics.IsPositiveInvariantSet`:

1. **Order reflection and unboundedness for comparison functions
   (`Dynamics.isClassK_eq_zero_iff`, `Dynamics.isClassK_pos_iff`, `Dynamics.isClassK_le_iff_le`,
   `Dynamics.isClassK_lt_iff_lt`, `Dynamics.isClassKInf_iff_unbounded`)**:
   zero-reflection, positivity, non-strict and strict order-reflection on `[0, ∞)` for
   `ODE.IsClassK`, radial unboundedness characterization of `ODE.IsClassKInf`, and the rational
   saturator witness `r ↦ r / (1 + r)` separating `ODE.IsClassK` from `ODE.IsClassKInf`
   (`Dynamics.isClassK_saturator`, `Dynamics.not_isClassKInf_saturator`).
2. **Positive-definite state measures (`Dynamics.IsStateMeasureOn`, `Dynamics.IsStateMeasure`)**:
   continuous nonnegative functions `σ : X → ℝ` on a region `R ⊆ X` vanishing on `R` precisely on
   `G ∩ R`, with `_def`/`_iff` characterizations, dot-notation projections, region monotonicity,
   class-$\mathcal{K}$ postcomposition, intersection addition, point-to-set distance realization
   `x ↦ Metric.infDist x G` for nonempty closed `G`, and the norm state measure `x ↦ ‖x‖`.
3. **Uniform discrete-time Lyapunov functions (`Dynamics.IsDiscreteLyapunovOn`)**:
   regional positive invariance, nonnegativity of `σ` and `V`, class-$\mathcal{K}_\infty$ sandwich
   bounds `α₁ (σ x) ≤ V x ≤ α₂ (σ x)`, strict class-$\mathcal{K}$ one-step descent
   `V (g x) ≤ V x - αV (σ x)`, positive invariance of closed and open sublevel sets via
   `Dynamics.IsPositiveInvariantSet`, uniform $\varepsilon$–$\delta$ Lyapunov stability, asymptotic
   convergence `σ (g^[k] x₀) → 0` and `V (g^[k] x₀) → 0`, and point-to-set distance convergence
   `Metric.infDist (g^[k] x₀) G → 0`.
4. **Contraction and descent-sharpness results
   (`Dynamics.isDiscreteLyapunovOn_smul_norm_sq`,
   `Dynamics.not_isDiscreteLyapunovOn_id_norm_of_nontrivial`,
   `Dynamics.euclideanHalfContraction_isDiscreteLyapunovOn`,
   `Dynamics.not_isDiscreteLyapunovOn_id_norm`)**:
   quadratic Lyapunov verification for linear contractions `g x = c • x` (`0 ≤ c < 1`) on real
   normed spaces (and specifically `(1 / 2) • x` on `EuclideanSpace ℝ (Fin 2)`), and sharpness of
   the strict class-$\mathcal{K}$ descent term `- αV (σ x)` via `g = id` and `V x = ‖x‖`.

## Main declarations

* `Dynamics.isClassK_eq_zero_iff`, `Dynamics.isClassK_pos_iff`, `Dynamics.isClassK_le_iff_le`,
  `Dynamics.isClassK_lt_iff_lt`, `Dynamics.isClassKInf_iff_unbounded`,
  `Dynamics.isClassK_saturator`, `Dynamics.not_isClassKInf_saturator`.
* `Dynamics.IsStateMeasureOn`, `Dynamics.isStateMeasureOn_def`, `Dynamics.isStateMeasureOn_iff`,
  `Dynamics.IsStateMeasure`, `Dynamics.isStateMeasure_iff`,
  `Dynamics.IsStateMeasureOn.continuousOn`, `Dynamics.IsStateMeasureOn.nonneg`,
  `Dynamics.IsStateMeasureOn.eq_zero_iff`, `Dynamics.IsStateMeasureOn.eq_zero_of_mem`,
  `Dynamics.IsStateMeasureOn.mem_of_eq_zero`, `Dynamics.IsStateMeasureOn.pos_iff`,
  `Dynamics.IsStateMeasureOn.pos_of_notMem`, `Dynamics.IsStateMeasureOn.mono`,
  `Dynamics.IsStateMeasureOn.comp_classK`, `Dynamics.IsStateMeasureOn.add`,
  `Dynamics.isStateMeasure_continuous`, `Dynamics.isStateMeasure_infDist_of_isClosed`,
  `Dynamics.isStateMeasure_norm`.
* `Dynamics.IsDiscreteLyapunovOn`, `Dynamics.isDiscreteLyapunovOn_def`,
  `Dynamics.isDiscreteLyapunovOn_iff`, `Dynamics.IsDiscreteLyapunovOn.mapsTo`,
  `Dynamics.IsDiscreteLyapunovOn.iterate_mem`, `Dynamics.IsDiscreteLyapunovOn.nonneg_measure`,
  `Dynamics.IsDiscreteLyapunovOn.nonneg_value`, `Dynamics.IsDiscreteLyapunovOn.step_le`,
  `Dynamics.IsDiscreteLyapunovOn.iterate_le`, `Dynamics.IsDiscreteLyapunovOn.antitone_iterate`,
  `Dynamics.IsDiscreteLyapunovOn.sublevel_le_invariant`,
  `Dynamics.IsDiscreteLyapunovOn.sublevel_lt_invariant`,
  `Dynamics.IsDiscreteLyapunovOn.lyapunov_stable`,
  `Dynamics.IsDiscreteLyapunovOn.tendsto_measure_zero`,
  `Dynamics.IsDiscreteLyapunovOn.tendsto_value_zero`,
  `Dynamics.IsDiscreteLyapunovOn.tendsto_infDist_zero`.
* `Dynamics.isDiscreteLyapunovOn_smul_norm_sq`,
  `Dynamics.not_isDiscreteLyapunovOn_id_norm_of_nontrivial`,
  `Dynamics.euclideanHalfContraction_isDiscreteLyapunovOn`,
  `Dynamics.not_isDiscreteLyapunovOn_id_norm`.
-/

public section

namespace Dynamics

/-! ### Section 1: Order and Unboundedness Characterizations for Class $\mathcal{K}$ -/

section ComparisonOrder

/-- A class-$\mathcal{K}$ function vanishes on `[0, ∞)` if and only if its argument is `0`. -/
theorem isClassK_eq_zero_iff {γ : ℝ → ℝ} (hγ : ODE.IsClassK γ) {r : ℝ} (hr : 0 ≤ r) :
    γ r = 0 ↔ r = 0 := by
  refine ⟨fun h ↦ eq_of_le_of_ge ?_ hr, fun h ↦ h ▸ hγ.map_zero⟩
  by_contra hlt; push Not at hlt; exact (hγ.pos hlt).ne' h

/-- A class-$\mathcal{K}$ function is strictly positive on `[0, ∞)` if and only if its argument is
strictly positive. -/
theorem isClassK_pos_iff {γ : ℝ → ℝ} (hγ : ODE.IsClassK γ) {r : ℝ} (hr : 0 ≤ r) :
    0 < γ r ↔ 0 < r :=
  ⟨fun h ↦ hγ.lt_of_apply_lt le_rfl hr (by simpa only [hγ.map_zero] using h), hγ.pos⟩
/-- A class-$\mathcal{K}$ function preserves and reflects non-strict order on `[0, ∞)`. -/
theorem isClassK_le_iff_le {γ : ℝ → ℝ} (hγ : ODE.IsClassK γ) {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) : γ r₁ ≤ γ r₂ ↔ r₁ ≤ r₂ :=
  ⟨hγ.le_of_apply_le hr₁ hr₂, fun h ↦ hγ.monotoneOn hr₁ hr₂ h⟩
/-- A class-$\mathcal{K}$ function preserves and reflects strict order on `[0, ∞)`. -/
theorem isClassK_lt_iff_lt {γ : ℝ → ℝ} (hγ : ODE.IsClassK γ) {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) : γ r₁ < γ r₂ ↔ r₁ < r₂ :=
  ⟨hγ.lt_of_apply_lt hr₁ hr₂, fun h ↦ hγ.strictMonoOn hr₁ hr₂ h⟩

/-- A scalar function belongs to class $\mathcal{K}_\infty$ if and only if it belongs to
class $\mathcal{K}$ and is unbounded above on `[0, ∞)`. -/
theorem isClassKInf_iff_unbounded {γ : ℝ → ℝ} :
    ODE.IsClassKInf γ ↔ ODE.IsClassK γ ∧ ∀ M : ℝ, ∃ r ≥ 0, M ≤ γ r := by
  refine ⟨fun h ↦ ⟨h.isClassK, fun M ↦ ?_⟩, fun ⟨hγ, hunb⟩ ↦ ⟨hγ, ?_⟩⟩
  · obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp (h.tendsto_atTop.eventually_ge_atTop M)
    exact ⟨max R 0, le_max_right R 0, hR (max R 0) (le_max_left R 0)⟩
  · refine Filter.tendsto_atTop.mpr fun M ↦ ?_
    obtain ⟨r, hr0, hrM⟩ := hunb M
    exact Filter.eventually_atTop.mpr
      ⟨r, fun x hrx ↦ hrM.trans (hγ.monotoneOn hr0 (hr0.trans hrx) hrx)⟩

/-- The rational saturation map `r ↦ r / (1 + r)` belongs to class $\mathcal{K}$. -/
theorem isClassK_saturator : ODE.IsClassK (fun r : ℝ ↦ r / (1 + r)) := ODE.isClassK_div_one_add
/-- The rational saturation map `r ↦ r / (1 + r)` is bounded above by `1` on `[0, ∞)`,
hence does not belong to class $\mathcal{K}_\infty$. -/
theorem not_isClassKInf_saturator : ¬ ODE.IsClassKInf (fun r : ℝ ↦ r / (1 + r)) := by
  rw [isClassKInf_iff_unbounded]; rintro ⟨_, hunb⟩; obtain ⟨r, hr0, hr1⟩ := hunb 1
  linarith [(div_lt_one (show 0 < 1 + r by linarith)).mpr (show r < 1 + r by linarith)]

end ComparisonOrder

/-! ### Section 2: Positive-Definite State Measures -/

section StateMeasures

/-- Positive-definite state measure with respect to target set `G` on region `R`:
continuous on `R`, nonnegative on `R`, and vanishing on `R` precisely on `G ∩ R`. -/
def IsStateMeasureOn {X : Type*} [TopologicalSpace X] (G R : Set X) (σ : X → ℝ) : Prop :=
  ContinuousOn σ R ∧ (∀ x ∈ R, 0 ≤ σ x) ∧ (∀ x ∈ R, σ x = 0 ↔ x ∈ G)

/-- Definitional equality for `Dynamics.IsStateMeasureOn`. -/
theorem isStateMeasureOn_def {X : Type*} [TopologicalSpace X] (G R : Set X) (σ : X → ℝ) :
    IsStateMeasureOn G R σ =
      (ContinuousOn σ R ∧ (∀ x ∈ R, 0 ≤ σ x) ∧ (∀ x ∈ R, σ x = 0 ↔ x ∈ G)) := by
  rw [IsStateMeasureOn]

/-- Logical equivalence characterizing `Dynamics.IsStateMeasureOn`. -/
theorem isStateMeasureOn_iff {X : Type*} [TopologicalSpace X] {G R : Set X} {σ : X → ℝ} :
    IsStateMeasureOn G R σ ↔
      ContinuousOn σ R ∧ (∀ x ∈ R, 0 ≤ σ x) ∧ (∀ x ∈ R, σ x = 0 ↔ x ∈ G) := by
  rw [isStateMeasureOn_def]

/-- Global positive-definite state measure with respect to target set `G` on `Set.univ`. -/
abbrev IsStateMeasure {X : Type*} [TopologicalSpace X] (G : Set X) (σ : X → ℝ) : Prop :=
  IsStateMeasureOn G Set.univ σ

/-- Characterization of a global positive-definite state measure `Dynamics.IsStateMeasure`. -/
theorem isStateMeasure_iff {X : Type*} [TopologicalSpace X] {G : Set X} {σ : X → ℝ} :
    IsStateMeasure G σ ↔ Continuous σ ∧ (∀ x, 0 ≤ σ x) ∧ (∀ x, σ x = 0 ↔ x ∈ G) := by
  simp [IsStateMeasure, isStateMeasureOn_iff, continuousOn_univ]

namespace IsStateMeasureOn

variable {X : Type*} [TopologicalSpace X] {G R : Set X} {σ : X → ℝ}

/-- Continuity of `σ` on the region `R`. -/
theorem continuousOn (h : IsStateMeasureOn G R σ) : ContinuousOn σ R := h.1
/-- Nonnegativity of `σ` on `R`. -/
theorem nonneg (h : IsStateMeasureOn G R σ) {x : X} (hx : x ∈ R) : 0 ≤ σ x := h.2.1 x hx
/-- On `R`, `σ x = 0` if and only if `x ∈ G`. -/
theorem eq_zero_iff (h : IsStateMeasureOn G R σ) {x : X} (hx : x ∈ R) : σ x = 0 ↔ x ∈ G :=
  h.2.2 x hx
/-- Points of `G ∩ R` have zero state measure. -/
theorem eq_zero_of_mem (h : IsStateMeasureOn G R σ) {x : X} (hxR : x ∈ R) (hxG : x ∈ G) :
    σ x = 0 := (h.eq_zero_iff hxR).mpr hxG
/-- Any point of `R` with zero state measure belongs to `G`. -/
theorem mem_of_eq_zero (h : IsStateMeasureOn G R σ) {x : X} (hxR : x ∈ R) (hσ : σ x = 0) :
    x ∈ G := (h.eq_zero_iff hxR).mp hσ

/-- On `R`, `0 < σ x` if and only if `x ∉ G`. -/
theorem pos_iff (h : IsStateMeasureOn G R σ) {x : X} (hxR : x ∈ R) : 0 < σ x ↔ x ∉ G := by
  rw [lt_iff_le_and_ne, and_iff_right (h.nonneg hxR), ne_comm]; exact (h.eq_zero_iff hxR).not

/-- Points of `R \ G` have strictly positive state measure. -/
theorem pos_of_notMem (h : IsStateMeasureOn G R σ) {x : X} (hxR : x ∈ R) (hxG : x ∉ G) :
    0 < σ x := (h.pos_iff hxR).mpr hxG

/-- Restricting the ambient region preserves positive-definite state measures. -/
theorem mono {R₁ R₂ : Set X} (h : IsStateMeasureOn G R₂ σ) (hsub : R₁ ⊆ R₂) :
    IsStateMeasureOn G R₁ σ :=
  ⟨h.continuousOn.mono hsub, fun _ hx ↦ h.nonneg (hsub hx), fun _ hx ↦ h.eq_zero_iff (hsub hx)⟩

/-- Postcomposing a positive-definite state measure with a class-$\mathcal{K}$ function yields a
positive-definite state measure with the same target set and region. -/
theorem comp_classK (hσ : IsStateMeasureOn G R σ) {γ : ℝ → ℝ} (hγ : ODE.IsClassK γ) :
    IsStateMeasureOn G R (γ ∘ σ) :=
  ⟨hγ.continuousOn.comp hσ.continuousOn fun _ hx ↦ hσ.nonneg hx,
    fun _ hx ↦ hγ.nonneg (hσ.nonneg hx),
    fun _ hx ↦ (isClassK_eq_zero_iff hγ (hσ.nonneg hx)).trans (hσ.eq_zero_iff hx)⟩

/-- Pointwise addition of positive-definite state measures on `R` yields a state measure with
respect to the intersection `G₁ ∩ G₂`. -/
theorem add {G₁ G₂ : Set X} {σ₁ σ₂ : X → ℝ}
    (h₁ : IsStateMeasureOn G₁ R σ₁) (h₂ : IsStateMeasureOn G₂ R σ₂) :
    IsStateMeasureOn (G₁ ∩ G₂) R (fun x ↦ σ₁ x + σ₂ x) :=
  ⟨h₁.continuousOn.add h₂.continuousOn, fun _ hx ↦ add_nonneg (h₁.nonneg hx) (h₂.nonneg hx),
    fun _ hx ↦ (add_eq_zero_iff_of_nonneg (h₁.nonneg hx) (h₂.nonneg hx)).trans
      (and_congr (h₁.eq_zero_iff hx) (h₂.eq_zero_iff hx))⟩

end IsStateMeasureOn

/-- A global positive-definite state measure is continuous everywhere. -/
theorem isStateMeasure_continuous {X : Type*} [TopologicalSpace X] {G : Set X} {σ : X → ℝ}
    (h : IsStateMeasure G σ) : Continuous σ :=
  continuousOn_univ.mp h.continuousOn

/-- On a pseudometric space, the point-to-set distance `x ↦ Metric.infDist x G` to a nonempty
closed set `G` is a global positive-definite state measure with respect to `G`. -/
theorem isStateMeasure_infDist_of_isClosed {X : Type*} [PseudoMetricSpace X]
    {G : Set X} (hG_closed : IsClosed G) (hG_ne : G.Nonempty) :
    IsStateMeasure G (fun x ↦ Metric.infDist x G) :=
  isStateMeasure_iff.mpr
    ⟨Metric.continuous_infDist_pt G, fun _ ↦ Metric.infDist_nonneg,
      fun _ ↦ (hG_closed.mem_iff_infDist_zero hG_ne).symm⟩

/-- On any normed additive commutative group, the norm `x ↦ ‖x‖` is a global positive-definite
state measure with respect to `{0}`. -/
theorem isStateMeasure_norm {E : Type*} [NormedAddCommGroup E] :
    IsStateMeasure ({0} : Set E) (fun x : E ↦ ‖x‖) :=
  isStateMeasure_iff.mpr
    ⟨continuous_norm, norm_nonneg, fun x ↦ by simp only [norm_eq_zero, Set.mem_singleton_iff]⟩

end StateMeasures

/-! ### Section 3: Discrete-Time Uniform Lyapunov Stability -/

section DiscreteLyapunov

private lemma tendsto_zero_of_isClassK_tendsto_zero {γ : ℝ → ℝ} (hγ : ODE.IsClassK γ)
    {u : ℕ → ℝ} (hu_nonneg : ∀ k, 0 ≤ u k)
    (hlim : Filter.Tendsto (fun k ↦ γ (u k)) Filter.atTop (nhds 0)) :
    Filter.Tendsto u Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop] at hlim ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hlim (γ ε) (hγ.pos hε)
  refine ⟨N, fun k hk ↦ ?_⟩
  have hdist : dist (γ (u k)) 0 < γ ε := hN k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hγ.nonneg (hu_nonneg k))] at hdist
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hu_nonneg k)]
  exact hγ.lt_of_apply_lt (hu_nonneg k) hε.le hdist

/-- A function `V : X → ℝ` is a uniform discrete-time Lyapunov function for `g : X → X` on a
region `R ⊆ X` with respect to `σ : X → ℝ` if `R` is positively invariant under `g`, `σ` is
nonnegative on `R`, `V` is sandwiched between class-$\mathcal{K}_\infty$ functions of `σ` on `R`,
and `V (g x) ≤ V x - αV (σ x)` on `R` for some class-$\mathcal{K}$ function `αV`. -/
def IsDiscreteLyapunovOn {X : Type*} (g : X → X) (R : Set X) (σ V : X → ℝ) : Prop :=
  (∀ x ∈ R, g x ∈ R) ∧ (∀ x ∈ R, 0 ≤ σ x) ∧
    (∃ α₁ α₂ : ℝ → ℝ, ODE.IsClassKInf α₁ ∧ ODE.IsClassKInf α₂ ∧
      ∀ x ∈ R, α₁ (σ x) ≤ V x ∧ V x ≤ α₂ (σ x)) ∧
    (∃ αV : ℝ → ℝ, ODE.IsClassK αV ∧ ∀ x ∈ R, V (g x) ≤ V x - αV (σ x))

/-- Definitional characterization of `Dynamics.IsDiscreteLyapunovOn`. -/
theorem isDiscreteLyapunovOn_def {X : Type*} (g : X → X) (R : Set X) (σ V : X → ℝ) :
    IsDiscreteLyapunovOn g R σ V =
      ((∀ x ∈ R, g x ∈ R) ∧ (∀ x ∈ R, 0 ≤ σ x) ∧
        (∃ α₁ α₂ : ℝ → ℝ, ODE.IsClassKInf α₁ ∧ ODE.IsClassKInf α₂ ∧
          ∀ x ∈ R, α₁ (σ x) ≤ V x ∧ V x ≤ α₂ (σ x)) ∧
        (∃ αV : ℝ → ℝ, ODE.IsClassK αV ∧ ∀ x ∈ R, V (g x) ≤ V x - αV (σ x))) := by
  rw [IsDiscreteLyapunovOn]

/-- Logical equivalence characterizing `Dynamics.IsDiscreteLyapunovOn`. -/
theorem isDiscreteLyapunovOn_iff {X : Type*} {g : X → X} {R : Set X} {σ V : X → ℝ} :
    IsDiscreteLyapunovOn g R σ V ↔
      (∀ x ∈ R, g x ∈ R) ∧ (∀ x ∈ R, 0 ≤ σ x) ∧
        (∃ α₁ α₂ : ℝ → ℝ, ODE.IsClassKInf α₁ ∧ ODE.IsClassKInf α₂ ∧
          ∀ x ∈ R, α₁ (σ x) ≤ V x ∧ V x ≤ α₂ (σ x)) ∧
        (∃ αV : ℝ → ℝ, ODE.IsClassK αV ∧ ∀ x ∈ R, V (g x) ≤ V x - αV (σ x)) := by
  rw [isDiscreteLyapunovOn_def]

namespace IsDiscreteLyapunovOn

variable {X : Type*} {g : X → X} {R : Set X} {σ V : X → ℝ}

/-- The region `R` is mapped into itself by `g`. -/
theorem mapsTo (h : IsDiscreteLyapunovOn g R σ V) : Set.MapsTo g R R := h.1
/-- Every forward iterate `g^[k] x` starting in `R` remains in `R`. -/
theorem iterate_mem (h : IsDiscreteLyapunovOn g R σ V) {x : X} (hx : x ∈ R) (k : ℕ) :
    g^[k] x ∈ R := h.mapsTo.iterate k hx
/-- The state measure `σ` is nonnegative on `R`. -/
theorem nonneg_measure (h : IsDiscreteLyapunovOn g R σ V) {x : X} (hx : x ∈ R) : 0 ≤ σ x :=
  h.2.1 x hx

/-- The Lyapunov function `V` is nonnegative on `R`. -/
theorem nonneg_value (h : IsDiscreteLyapunovOn g R σ V) {x : X} (hx : x ∈ R) : 0 ≤ V x := by
  obtain ⟨α₁, _, hα₁, _, hsand⟩ := h.2.2.1
  exact (hα₁.isClassK.nonneg (h.nonneg_measure hx)).trans (hsand x hx).1

/-- One-step non-increase `V (g x) ≤ V x` along `g` on `R`. -/
theorem step_le (h : IsDiscreteLyapunovOn g R σ V) {x : X} (hx : x ∈ R) : V (g x) ≤ V x := by
  obtain ⟨αV, hαV, hdec⟩ := h.2.2.2
  linarith [hdec x hx, hαV.nonneg (h.nonneg_measure hx)]

/-- Multi-step non-increase `V (g^[k] x) ≤ V x` along iterates starting in `R`. -/
theorem iterate_le (h : IsDiscreteLyapunovOn g R σ V) {x : X} (hx : x ∈ R) (k : ℕ) :
    V (g^[k] x) ≤ V x := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact (h.step_le (h.iterate_mem hx k)).trans ih

/-- Along any trajectory starting in `R`, `k ↦ V (g^[k] x)` is antitone. -/
theorem antitone_iterate (h : IsDiscreteLyapunovOn g R σ V) {x : X} (hx : x ∈ R) :
    Antitone (fun k ↦ V (g^[k] x)) := by
  intro m n hmn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  dsimp only; rw [Nat.add_comm, Function.iterate_add_apply]
  exact h.iterate_le (h.iterate_mem hx m) d

/-- Closed sublevel sets `{x ∈ R | V x ≤ c}` are positively invariant inside `R` under `g`. -/
theorem sublevel_le_invariant (h : IsDiscreteLyapunovOn g R σ V) (c : ℝ) :
    IsPositiveInvariantSet g R {x ∈ R | V x ≤ c} :=
  ⟨Set.sep_subset R _, fun _ hx ↦ ⟨h.mapsTo hx.1, (h.step_le hx.1).trans hx.2⟩⟩
/-- Open sublevel sets `{x ∈ R | V x < c}` are positively invariant inside `R` under `g`. -/
theorem sublevel_lt_invariant (h : IsDiscreteLyapunovOn g R σ V) (c : ℝ) :
    IsPositiveInvariantSet g R {x ∈ R | V x < c} :=
  ⟨Set.sep_subset R _, fun _ hx ↦ ⟨h.mapsTo hx.1, (h.step_le hx.1).trans_lt hx.2⟩⟩

/-- Uniform $\varepsilon$–$\delta$ Lyapunov stability on `R` with respect to `σ`. -/
theorem lyapunov_stable (h : IsDiscreteLyapunovOn g R σ V) :
    ∀ ε > 0, ∃ δ > 0, ∀ x₀ ∈ R, σ x₀ < δ → ∀ k : ℕ, σ (g^[k] x₀) < ε := by
  intro ε hε
  obtain ⟨α₁, α₂, hα₁, hα₂, hsand⟩ := h.2.2.1
  obtain ⟨δ, hδ, hlt⟩ := hα₂.isClassK.exists_pos_forall_lt (hα₁.isClassK.pos hε)
  refine ⟨δ, hδ, fun x₀ hx₀ hσ₀ k ↦ ?_⟩
  have hk_mem : g^[k] x₀ ∈ R := h.iterate_mem hx₀ k
  have hchain : α₁ (σ (g^[k] x₀)) < α₁ ε :=
    calc α₁ (σ (g^[k] x₀))
        ≤ V (g^[k] x₀) := (hsand _ hk_mem).1
      _ ≤ V x₀ := h.iterate_le hx₀ k
      _ ≤ α₂ (σ x₀) := (hsand x₀ hx₀).2
      _ < α₁ ε := hlt (σ x₀) ⟨h.nonneg_measure hx₀, hσ₀⟩
  exact hα₁.isClassK.lt_of_apply_lt (h.nonneg_measure hk_mem) hε.le hchain

/-- Asymptotic convergence of the state measure `σ (g^[k] x₀) → 0` for every `x₀ ∈ R`. -/
theorem tendsto_measure_zero (h : IsDiscreteLyapunovOn g R σ V) :
    ∀ x₀ ∈ R, Filter.Tendsto (fun k ↦ σ (g^[k] x₀)) Filter.atTop (nhds 0) := by
  intro x₀ hx₀
  obtain ⟨αV, hαV, hdec⟩ := h.2.2.2
  let v : ℕ → ℝ := fun k ↦ V (g^[k] x₀)
  have hbdd : BddBelow (Set.range v) :=
    ⟨0, Set.forall_mem_range.mpr fun k ↦ h.nonneg_value (h.iterate_mem hx₀ k)⟩
  have hv_lim : Filter.Tendsto v Filter.atTop (nhds (⨅ k, v k)) :=
    tendsto_atTop_ciInf (h.antitone_iterate hx₀) hbdd
  have hdiff_lim : Filter.Tendsto (fun k ↦ v k - v (k + 1)) Filter.atTop (nhds 0) := by
    simpa only [Function.comp_def, sub_self] using
      hv_lim.sub (hv_lim.comp (Filter.tendsto_add_atTop_nat 1))
  have hαV_lim : Filter.Tendsto (fun k ↦ αV (σ (g^[k] x₀))) Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiff_lim
      (fun k ↦ hαV.nonneg (h.nonneg_measure (h.iterate_mem hx₀ k))) (fun k ↦ ?_)
    have hstep := hdec (g^[k] x₀) (h.iterate_mem hx₀ k)
    dsimp only [v]
    rw [Function.iterate_succ_apply']
    linarith
  exact tendsto_zero_of_isClassK_tendsto_zero hαV
    (fun k ↦ h.nonneg_measure (h.iterate_mem hx₀ k)) hαV_lim

/-- Asymptotic convergence of the Lyapunov value `V (g^[k] x₀) → 0` for every `x₀ ∈ R`. -/
theorem tendsto_value_zero (h : IsDiscreteLyapunovOn g R σ V) :
    ∀ x₀ ∈ R, Filter.Tendsto (fun k ↦ V (g^[k] x₀)) Filter.atTop (nhds 0) := by
  intro x₀ hx₀
  obtain ⟨_, α₂, _, hα₂, hsand⟩ := h.2.2.1
  have hσ_within :
      Filter.Tendsto (fun k ↦ σ (g^[k] x₀)) Filter.atTop (nhdsWithin 0 (Set.Ici 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (h.tendsto_measure_zero x₀ hx₀)
      (Filter.Eventually.of_forall fun k ↦ h.nonneg_measure (h.iterate_mem hx₀ k))
  have hα₂_lim : Filter.Tendsto (fun k ↦ α₂ (σ (g^[k] x₀))) Filter.atTop (nhds 0) := by
    simpa only [Function.comp_def, hα₂.isClassK.map_zero] using
      (hα₂.isClassK.continuousOn 0 le_rfl).tendsto.comp hσ_within
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hα₂_lim
    (fun k ↦ h.nonneg_value (h.iterate_mem hx₀ k))
    (fun k ↦ (hsand _ (h.iterate_mem hx₀ k)).2)

/-- Convergence of point-to-set distance `Metric.infDist (g^[k] x₀) G → 0` under a
class-$\mathcal{K}$ lower bound `β (Metric.infDist x G) ≤ σ x` on `R`. -/
theorem tendsto_infDist_zero (h : IsDiscreteLyapunovOn g R σ V) [PseudoMetricSpace X]
    {G : Set X} {β : ℝ → ℝ} (hβ : ODE.IsClassK β)
    (hσ_lb : ∀ x ∈ R, β (Metric.infDist x G) ≤ σ x) :
    ∀ x₀ ∈ R, Filter.Tendsto (fun k ↦ Metric.infDist (g^[k] x₀) G) Filter.atTop (nhds 0) := by
  intro x₀ hx₀
  have hβ_lim :
      Filter.Tendsto (fun k ↦ β (Metric.infDist (g^[k] x₀) G)) Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h.tendsto_measure_zero x₀ hx₀)
      (fun _ ↦ hβ.nonneg Metric.infDist_nonneg)
      (fun k ↦ hσ_lb _ (h.iterate_mem hx₀ k))
  exact tendsto_zero_of_isClassK_tendsto_zero hβ (fun _ ↦ Metric.infDist_nonneg) hβ_lim

end IsDiscreteLyapunovOn

end DiscreteLyapunov

/-! ### Section 4: Planar Contraction and Descent-Sharpness Witnesses -/

section EuclideanWitnesses

/-- Concrete planar witness on `EuclideanSpace ℝ (Fin 2)`: for the linear contraction
`g x = (1 / 2 : ℝ) • x`, norm state measure `σ x = ‖x‖`, and quadratic Lyapunov function
`V x = ‖x‖ ^ 2` on `Set.univ`, `σ` is a global positive-definite state measure with respect to
`{0}`, `V` is a uniform discrete-time Lyapunov function on `Set.univ`, and every trajectory
converges to `0`. -/
theorem euclideanHalfContraction_isDiscreteLyapunovOn :
    IsStateMeasure ({0} : Set (EuclideanSpace ℝ (Fin 2))) (fun x ↦ ‖x‖) ∧
      IsDiscreteLyapunovOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) • x) Set.univ
        (fun x ↦ ‖x‖) (fun x ↦ ‖x‖ ^ 2) ∧
      ∀ x₀ : EuclideanSpace ℝ (Fin 2),
        Filter.Tendsto
          (fun k ↦ ((fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) • x)^[k] x₀))
          Filter.atTop (nhds 0) := by
  have hlyap : IsDiscreteLyapunovOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) • x) Set.univ
      (fun x ↦ ‖x‖) (fun x ↦ ‖x‖ ^ 2) := by
    refine ⟨fun _ _ ↦ Set.mem_univ _, fun x _ ↦ norm_nonneg x,
      ⟨fun r ↦ r ^ 2, fun r ↦ r ^ 2, ODE.isClassKInf_pow two_ne_zero,
        ODE.isClassKInf_pow two_ne_zero, fun _ _ ↦ ⟨le_rfl, le_rfl⟩⟩,
      ⟨fun r ↦ (3 / 4 : ℝ) * r ^ 2,
        (ODE.isClassK_pow two_ne_zero).const_mul (by norm_num), fun x _ ↦ ?_⟩⟩
    dsimp only
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith [sq_nonneg ‖x‖]
  refine ⟨isStateMeasure_norm, hlyap, fun x₀ ↦ ?_⟩
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (hlyap.tendsto_measure_zero x₀ (Set.mem_univ x₀))

/-- Sharpness of strict class-$\mathcal{K}$ descent on `EuclideanSpace ℝ (Fin 2)`: for `g = id`,
`σ x = ‖x‖`, and `V x = ‖x‖` on `Set.univ`, `Set.univ` is positively invariant, `V` satisfies
global `ODE.IsClassKInf` sandwich bounds and weak one-step non-increase `V (id x) ≤ V x`, yet
`¬ IsDiscreteLyapunovOn id Set.univ σ V` and no nonzero initial state converges to `0`. -/
theorem not_isDiscreteLyapunovOn_id_norm :
    IsPositiveInvariantSet (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        Set.univ Set.univ ∧
      (∃ α₁ α₂ : ℝ → ℝ, ODE.IsClassKInf α₁ ∧ ODE.IsClassKInf α₂ ∧
        ∀ x : EuclideanSpace ℝ (Fin 2), α₁ ‖x‖ ≤ ‖x‖ ∧ ‖x‖ ≤ α₂ ‖x‖) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), ‖(id x : EuclideanSpace ℝ (Fin 2))‖ ≤ ‖x‖) ∧
      ¬ IsDiscreteLyapunovOn (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
          Set.univ (fun x ↦ ‖x‖) (fun x ↦ ‖x‖) ∧
      (∃ x₀ : EuclideanSpace ℝ (Fin 2), x₀ ≠ 0) ∧
      ∀ x₀ : EuclideanSpace ℝ (Fin 2), x₀ ≠ 0 →
        ¬ Filter.Tendsto
            (fun k ↦ ((id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))^[k] x₀))
            Filter.atTop (nhds 0) := by
  have he₀ : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ≠ 0 := by
    intro h0
    have hnorm : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by
      rw [PiLp.norm_single, norm_one]
    rw [h0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hnot_tendsto : ∀ x₀ : EuclideanSpace ℝ (Fin 2), x₀ ≠ 0 →
      ¬ Filter.Tendsto
          (fun k ↦ ((id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))^[k] x₀))
          Filter.atTop (nhds 0) := by
    intro x₀ hx₀ hlim
    have hconst : (fun k ↦ ((id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))^[k] x₀)) =
        fun _ ↦ x₀ := funext fun k ↦ congrFun (Function.iterate_id k) x₀
    rw [hconst] at hlim
    exact hx₀ (tendsto_nhds_unique tendsto_const_nhds hlim)
  refine ⟨⟨Set.Subset.rfl, fun _ _ ↦ Set.mem_univ _⟩,
    ⟨id, id, ODE.isClassKInf_id, ODE.isClassKInf_id, fun _ ↦ ⟨le_rfl, le_rfl⟩⟩,
    fun _ ↦ le_rfl, fun hlyap ↦ ?_, ⟨_, he₀⟩, hnot_tendsto⟩
  apply hnot_tendsto (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) he₀
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (hlyap.tendsto_measure_zero _ (Set.mem_univ _))

end EuclideanWitnesses

end Dynamics
