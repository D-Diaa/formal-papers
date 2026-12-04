module

public import PaperLib.Analysis.FractionalCalculus.FractalCurve.Integral
public import PaperLib.Analysis.FractionalCalculus.FractalCurve.Mass

/-!
# $\mathfrak{F}^\alpha$-Differentiation and Fundamental Theorems of Fractal Curve Calculus

Intrinsic curve-domain $\mathfrak{F}^\alpha$-differentiation with respect to a staircase function
$J$, its algebraic, continuity, composition, and classical unit-speed reduction properties,
together with the First Fundamental Theorem, the Mean Value Theorem along a continuous strictly
increasing rise function $S$, and the Second Fundamental Theorem of Parvate–Gangal
$F^\alpha$-calculus on fractal curves.

## Main declarations

- `PaperLib.FractalCurveCalculus.HasFDerivCurveAt`, `PaperLib.FractalCurveCalculus.fDerivCurve`,
  `PaperLib.FractalCurveCalculus.hasFDerivCurveAt_iff_tendsto`,
  `PaperLib.FractalCurveCalculus.hasFDerivCurveAt_iff_hasPuncturedFLimitAt`,
  `PaperLib.FractalCurveCalculus.HasFDerivCurveAt.isFContinuousAt`,
  `PaperLib.FractalCurveCalculus.HasFDerivCurveAt.fDerivCurve_eq`,
  `PaperLib.FractalCurveCalculus.HasFDerivCurveAt.unique`:
  curve-domain $\mathfrak{F}^\alpha$-derivative, filter-limit and punctured-fractal-limit
  characterizations, continuity from $\mathfrak{F}^\alpha$-differentiability, and uniqueness at
  staircase accumulation points.
- `PaperLib.FractalCurveCalculus.hasFDerivCurveAt_comp_staircase`,
  `PaperLib.FractalCurveCalculus.fDerivCurve_comp_staircase`,
  `PaperLib.FractalCurveCalculus.hasFDerivCurveAt_smul_unit_iff_hasDerivAt`,
  `PaperLib.FractalCurveCalculus.fDerivCurve_smul_unit_eq_deriv`:
  chain rule for compositions $g \circ J$ and exact equivalence with classical `HasDerivAt` /
  `deriv` along unit-speed line segments at $\alpha = 1$.
- `PaperLib.FractalCurveCalculus.nhdsWithin_curveSection_staircase_ne_neBot`,
  `PaperLib.FractalCurveCalculus.hasFDerivCurveAt_fIntegral`,
  `PaperLib.FractalCurveCalculus.fDerivCurve_fIntegral_eq`,
  `PaperLib.FractalCurveCalculus.hasFDerivCurveAt_fIntegral_staircase`,
  `PaperLib.FractalCurveCalculus.fDerivCurve_fIntegral_staircase_eq`:
  First Fundamental Theorem of $F^\alpha$-calculus on fractal curves, both for abstract monotone
  rise/staircase pairs $(S, J)$ and specialized to `riseFunction` / `staircaseFunction`.
- `PaperLib.FractalCurveCalculus.exists_hasFDerivCurveAt_eq_slope`,
  `PaperLib.FractalCurveCalculus.lowerFSum_le_sub_of_hasFDerivCurveAt`,
  `PaperLib.FractalCurveCalculus.sub_le_upperFSum_of_hasFDerivCurveAt`,
  `PaperLib.FractalCurveCalculus.fIntegral_fDerivCurve_eq_sub`,
  `PaperLib.FractalCurveCalculus.fIntegral_fDerivCurve_eq_sub_of_hasFDerivCurveAt`,
  `PaperLib.FractalCurveCalculus.fIntegral_fDerivCurve_staircase_eq_sub`:
  Mean Value Theorem along $S$, Darboux-sum sandwiches, and the Second Fundamental Theorem of
  $F^\alpha$-calculus on fractal curves.
-/

public section

open Filter Set
open scoped Topology

namespace PaperLib.FractalCurveCalculus

/-! ### Curve-domain $\mathfrak{F}^\alpha$-differentiation -/

section Derivative

variable {X E : Type*} [SeminormedAddCommGroup X] [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- `HasFDerivCurveAt F J f θ d` states that `d` is the $\mathfrak{F}^\alpha$-derivative of `f`
at `θ` along the curve domain `F` with respect to the staircase function `J`. The guard
`J θ' ≠ J θ` avoids division by zero when `J` is not globally injective on `F`. -/
def HasFDerivCurveAt (F : Set X) (J : X → ℝ) (f : X → E) (θ : X) (d : E) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ θ' ∈ F, J θ' ≠ J θ → ‖θ' - θ‖ < δ →
    ‖(J θ' - J θ)⁻¹ • (f θ' - f θ) - d‖ < ε

/-- Explicit unfolding of `HasFDerivCurveAt`. -/
theorem hasFDerivCurveAt_def (F : Set X) (J : X → ℝ) (f : X → E) (θ : X) (d : E) :
    HasFDerivCurveAt F J f θ d =
      (∀ ε > 0, ∃ δ > 0, ∀ θ' ∈ F, J θ' ≠ J θ → ‖θ' - θ‖ < δ →
        ‖(J θ' - J θ)⁻¹ • (f θ' - f θ) - d‖ < ε) := by rfl

/-- Characterization of `HasFDerivCurveAt` in explicit $\varepsilon$-$\delta$ form. -/
theorem hasFDerivCurveAt_iff {F : Set X} {J : X → ℝ} {f : X → E} {θ : X} {d : E} :
    HasFDerivCurveAt F J f θ d ↔
      ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ θ' ∈ F, J θ' ≠ J θ → ‖θ' - θ‖ < δ →
        ‖(J θ' - J θ)⁻¹ • (f θ' - f θ) - d‖ < ε := by rfl

/-- Filter-limit characterization of `HasFDerivCurveAt` along `𝓝[{θ' ∈ F | J θ' ≠ J θ}] θ`. -/
theorem hasFDerivCurveAt_iff_tendsto {F : Set X} {J : X → ℝ} {f : X → E} {θ : X} {d : E} :
    HasFDerivCurveAt F J f θ d ↔
      Tendsto (fun θ' ↦ (J θ' - J θ)⁻¹ • (f θ' - f θ))
        (𝓝[{θ' ∈ F | J θ' ≠ J θ}] θ) (𝓝 d) := by
  rw [Metric.tendsto_nhdsWithin_nhds, hasFDerivCurveAt_iff]
  simp only [Set.mem_ofPred_eq, dist_eq_norm, gt_iff_lt, and_imp]

/-- When `J` is injective on `F` and `θ ∈ F`, `HasFDerivCurveAt F J f θ d` coincides with the
punctured fractal limit of the staircase difference quotient. -/
theorem hasFDerivCurveAt_iff_hasPuncturedFLimitAt {F : Set X} {J : X → ℝ} {f : X → E} {θ : X}
    {d : E} (hJ : Set.InjOn J F) (hθ : θ ∈ F) :
    HasFDerivCurveAt F J f θ d ↔
      HasPuncturedFLimitAt F (fun θ' ↦ (J θ' - J θ)⁻¹ • (f θ' - f θ)) θ d := by
  rw [hasFDerivCurveAt_iff, hasPuncturedFLimitAt_iff]
  refine forall₂_congr fun _ _ ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦
    forall₂_congr fun θ' hθ' ↦ ?_
  have hne : J θ' ≠ J θ ↔ θ' ≠ θ :=
    ⟨fun h heq ↦ h (congrArg J heq), fun h heq ↦ h (hJ hθ' hθ heq)⟩
  simp only [hne]

/-- The $\mathfrak{F}^\alpha$-derivative of `f` at `θ` along `F` with respect to `J`, defined as
the filter limit of the staircase difference quotient along `𝓝[{θ' ∈ F | J θ' ≠ J θ}] θ`. -/
noncomputable def fDerivCurve (F : Set X) (J : X → ℝ) (f : X → E) (θ : X) : E :=
  Filter.limUnder (𝓝[{θ' ∈ F | J θ' ≠ J θ}] θ) (fun θ' ↦ (J θ' - J θ)⁻¹ • (f θ' - f θ))

/-- Explicit unfolding of `fDerivCurve`. -/
theorem fDerivCurve_def (F : Set X) (J : X → ℝ) (f : X → E) (θ : X) :
    fDerivCurve F J f θ =
      Filter.limUnder (𝓝[{θ' ∈ F | J θ' ≠ J θ}] θ)
        (fun θ' ↦ (J θ' - J θ)⁻¹ • (f θ' - f θ)) := by rfl

/-- Restriction of `HasFDerivCurveAt` to a subset of the curve domain. -/
theorem HasFDerivCurveAt.mono {F₁ F₂ : Set X} {J : X → ℝ} {f : X → E} {θ : X} {d : E}
    (h : HasFDerivCurveAt F₂ J f θ d) (hsub : F₁ ⊆ F₂) : HasFDerivCurveAt F₁ J f θ d :=
  fun ε hε ↦ by
    obtain ⟨δ, hδ, hlt⟩ := h ε hε
    exact ⟨δ, hδ, fun θ' hθ' hJ hdist ↦ hlt θ' (hsub hθ') hJ hdist⟩

/-- Congruence of `HasFDerivCurveAt` under functions agreeing on `F` and at `θ`. -/
theorem HasFDerivCurveAt.congr {F : Set X} {J : X → ℝ} {f₁ f₂ : X → E} {θ : X} {d : E}
    (h : HasFDerivCurveAt F J f₁ θ d) (hF : ∀ θ' ∈ F, f₁ θ' = f₂ θ') (hθ : f₁ θ = f₂ θ) :
    HasFDerivCurveAt F J f₂ θ d := fun ε hε ↦ by
  obtain ⟨δ, hδ, hlt⟩ := h ε hε
  refine ⟨δ, hδ, fun θ' hθ' hJ hdist ↦ ?_⟩
  rw [← hF θ' hθ', ← hθ]
  exact hlt θ' hθ' hJ hdist

/-- Congruence of `HasFDerivCurveAt` under staircase functions agreeing on `F` and at `θ`. -/
theorem HasFDerivCurveAt.congr_staircase {F : Set X} {J₁ J₂ : X → ℝ} {f : X → E} {θ : X} {d : E}
    (h : HasFDerivCurveAt F J₁ f θ d) (hF : ∀ θ' ∈ F, J₁ θ' = J₂ θ') (hθ : J₁ θ = J₂ θ) :
    HasFDerivCurveAt F J₂ f θ d := fun ε hε ↦ by
  obtain ⟨δ, hδ, hlt⟩ := h ε hε
  refine ⟨δ, hδ, fun θ' hθ' hJ₂ hdist ↦ ?_⟩
  rw [← hF θ' hθ', ← hθ] at hJ₂ ⊢
  exact hlt θ' hθ' hJ₂ hdist

/-- Constant functions have $\mathfrak{F}^\alpha$-derivative `0` at every point. -/
theorem hasFDerivCurveAt_const (F : Set X) (J : X → ℝ) (c : E) (θ : X) :
    HasFDerivCurveAt F J (fun _ ↦ c) θ 0 := by
  rw [hasFDerivCurveAt_iff_tendsto]
  simp only [sub_self, smul_zero]
  exact tendsto_const_nhds

/-- The staircase function `J` itself has $\mathfrak{F}^\alpha$-derivative `1` at every point. -/
theorem hasFDerivCurveAt_staircase (F : Set X) (J : X → ℝ) (θ : X) :
    HasFDerivCurveAt F J J θ (1 : ℝ) := by
  rw [hasFDerivCurveAt_iff_tendsto]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with θ' hθ'
  simp only [smul_eq_mul, inv_mul_cancel₀ (sub_ne_zero.mpr hθ'.2)]

/-- Sum rule for curve-domain $\mathfrak{F}^\alpha$-differentiation. -/
theorem HasFDerivCurveAt.add {F : Set X} {J : X → ℝ} {f g : X → E} {θ : X} {d₁ d₂ : E}
    (hf : HasFDerivCurveAt F J f θ d₁) (hg : HasFDerivCurveAt F J g θ d₂) :
    HasFDerivCurveAt F J (fun θ' ↦ f θ' + g θ') θ (d₁ + d₂) := by
  rw [hasFDerivCurveAt_iff_tendsto] at hf hg ⊢
  refine (hf.add hg).congr fun θ' ↦ ?_
  rw [← smul_add, add_sub_add_comm]

/-- Scalar multiplication rule for curve-domain $\mathfrak{F}^\alpha$-differentiation. -/
theorem HasFDerivCurveAt.const_smul {F : Set X} {J : X → ℝ} {f : X → E} {θ : X} {d : E}
    (hf : HasFDerivCurveAt F J f θ d) (c : ℝ) :
    HasFDerivCurveAt F J (fun θ' ↦ c • f θ') θ (c • d) := by
  rw [hasFDerivCurveAt_iff_tendsto] at hf ⊢
  refine (hf.const_smul c).congr fun θ' ↦ ?_
  rw [← smul_sub, smul_comm]

/-- Negation rule for curve-domain $\mathfrak{F}^\alpha$-differentiation. -/
theorem HasFDerivCurveAt.neg {F : Set X} {J : X → ℝ} {f : X → E} {θ : X} {d : E}
    (hf : HasFDerivCurveAt F J f θ d) :
    HasFDerivCurveAt F J (fun θ' ↦ -f θ') θ (-d) := by
  simpa only [neg_one_smul] using hf.const_smul (-1 : ℝ)

/-- Difference rule for curve-domain $\mathfrak{F}^\alpha$-differentiation. -/
theorem HasFDerivCurveAt.sub {F : Set X} {J : X → ℝ} {f g : X → E} {θ : X} {d₁ d₂ : E}
    (hf : HasFDerivCurveAt F J f θ d₁) (hg : HasFDerivCurveAt F J g θ d₂) :
    HasFDerivCurveAt F J (fun θ' ↦ f θ' - g θ') θ (d₁ - d₂) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- $\mathfrak{F}^\alpha$-differentiability at `θ` implies $\mathfrak{F}$-continuity at `θ`
whenever `J` is continuous at `θ` along `F` and `f` agrees with `f θ` on the `J`-fiber of `θ` in
`F`. -/
theorem HasFDerivCurveAt.isFContinuousAt {F : Set X} {J : X → ℝ} {f : X → E} {θ : X} {d : E}
    (hf : HasFDerivCurveAt F J f θ d) (hJcont : ContinuousWithinAt J F θ)
    (hJfiber : ∀ θ' ∈ F, J θ' = J θ → f θ' = f θ) : IsFContinuousAt F f θ := by
  rw [isFContinuousAt_iff, hasFLimitAt_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hq⟩ := hf 1 one_pos
  have hM : 0 < ‖d‖ + 1 := by linarith [norm_nonneg d]
  obtain ⟨δ₂, hδ₂, hJlt⟩ :=
    Metric.continuousWithinAt_iff.mp hJcont (ε / (‖d‖ + 1)) (div_pos hε hM)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun θ' hθ' hdist ↦ ?_⟩
  by_cases hJeq : J θ' = J θ
  · rw [hJfiber θ' hθ' hJeq, sub_self, norm_zero]; exact hε
  · have hq1 := hq θ' hθ' hJeq (hdist.trans_le (min_le_left _ _))
    have hqnorm : ‖(J θ' - J θ)⁻¹ • (f θ' - f θ)‖ ≤ ‖d‖ + 1 := by
      have htri := norm_sub_le ((J θ' - J θ)⁻¹ • (f θ' - f θ) - d) (-d)
      simp only [sub_neg_eq_add, sub_add_cancel, norm_neg] at htri
      linarith
    have hJdiff : |J θ' - J θ| < ε / (‖d‖ + 1) := by
      have harg : dist θ' θ < δ₂ := by
        rw [dist_eq_norm]; exact hdist.trans_le (min_le_right _ _)
      simpa only [Real.dist_eq] using hJlt hθ' harg
    have hfac : f θ' - f θ = (J θ' - J θ) • ((J θ' - J θ)⁻¹ • (f θ' - f θ)) := by
      rw [smul_smul, mul_inv_cancel₀ (sub_ne_zero.mpr hJeq), one_smul]
    rw [hfac, norm_smul, Real.norm_eq_abs]
    calc
      |J θ' - J θ| * ‖(J θ' - J θ)⁻¹ • (f θ' - f θ)‖
        ≤ |J θ' - J θ| * (‖d‖ + 1) := by gcongr
      _ < (ε / (‖d‖ + 1)) * (‖d‖ + 1) := by gcongr
      _ = ε := div_mul_cancel₀ ε hM.ne'

/-- When `J` is continuous and injective on `F` and `θ ∈ F`, `HasFDerivCurveAt F J f θ d` implies
`IsFContinuousAt F f θ`. -/
theorem HasFDerivCurveAt.isFContinuousAt_of_injOn {F : Set X} {J : X → ℝ} {f : X → E} {θ : X}
    {d : E} (hf : HasFDerivCurveAt F J f θ d) (hJcont : ContinuousWithinAt J F θ)
    (hJinj : Set.InjOn J F) (hθ : θ ∈ F) : IsFContinuousAt F f θ :=
  hf.isFContinuousAt hJcont fun _ hθ' heq ↦ congrArg f (hJinj hθ' hθ heq)

end Derivative

section DerivativeNormed

variable {X E : Type*} [SeminormedAddCommGroup X] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- When `𝓝[{θ' ∈ F | J θ' ≠ J θ}] θ` is nontrivial, `HasFDerivCurveAt F J f θ d` identifies
`fDerivCurve F J f θ = d`. -/
theorem HasFDerivCurveAt.fDerivCurve_eq {F : Set X} {J : X → ℝ} {f : X → E} {θ : X} {d : E}
    [(𝓝[{θ' ∈ F | J θ' ≠ J θ}] θ).NeBot] (h : HasFDerivCurveAt F J f θ d) :
    fDerivCurve F J f θ = d :=
  (hasFDerivCurveAt_iff_tendsto.mp h).limUnder_eq

/-- Uniqueness of the $\mathfrak{F}^\alpha$-derivative when `𝓝[{θ' ∈ F | J θ' ≠ J θ}] θ` is
nontrivial. -/
theorem HasFDerivCurveAt.unique {F : Set X} {J : X → ℝ} {f : X → E} {θ : X} {d₁ d₂ : E}
    [(𝓝[{θ' ∈ F | J θ' ≠ J θ}] θ).NeBot]
    (h₁ : HasFDerivCurveAt F J f θ d₁) (h₂ : HasFDerivCurveAt F J f θ d₂) : d₁ = d₂ :=
  tendsto_nhds_unique (hasFDerivCurveAt_iff_tendsto.mp h₁) (hasFDerivCurveAt_iff_tendsto.mp h₂)

/-- Non-tautology witness: at a staircase accumulation point, a constant function does not admit
any nonzero $\mathfrak{F}^\alpha$-derivative. -/
theorem not_hasFDerivCurveAt_const_of_ne {F : Set X} {J : X → ℝ} {θ : X} {c d : E}
    [(𝓝[{θ' ∈ F | J θ' ≠ J θ}] θ).NeBot] (hd : d ≠ 0) :
    ¬ HasFDerivCurveAt F J (fun _ ↦ c) θ d :=
  fun h ↦ hd (h.unique (hasFDerivCurveAt_const F J c θ))

/-- Chain rule for compositions with the staircase function: if `g : ℝ → E` has classical
derivative `d` at `J θ` and `J` is continuous at `θ` along `F`, then `g ∘ J` has
$\mathfrak{F}^\alpha$-derivative `d` at `θ`. -/
theorem hasFDerivCurveAt_comp_staircase {F : Set X} {J : X → ℝ} {g : ℝ → E} {θ : X} {d : E}
    (hg : HasDerivAt g d (J θ)) (hJ : ContinuousWithinAt J F θ) :
    HasFDerivCurveAt F J (g ∘ J) θ d := by
  rw [hasFDerivCurveAt_iff_tendsto]
  have hslope : Tendsto (slope g (J θ)) (𝓝[≠] (J θ)) (𝓝 d) :=
    hasDerivAt_iff_tendsto_slope.mp hg
  have hJ_tendsto : Tendsto J (𝓝[{θ' ∈ F | J θ' ≠ J θ}] θ) (𝓝[≠] (J θ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within J
      (hJ.tendsto.mono_left (nhdsWithin_mono θ fun _ h ↦ h.1))
      (eventually_nhdsWithin_of_forall fun _ h ↦ h.2)
  exact (hslope.comp hJ_tendsto).congr fun _ ↦ by
    simp only [Function.comp_apply, slope_def_module]

/-- Chain rule for `fDerivCurve`: at a staircase accumulation point where `J` is continuous along
`F` and `g` is classically differentiable at `J θ`, `fDerivCurve F J (g ∘ J) θ = deriv g (J θ)`. -/
theorem fDerivCurve_comp_staircase {F : Set X} {J : X → ℝ} {g : ℝ → E} {θ : X}
    [(𝓝[{θ' ∈ F | J θ' ≠ J θ}] θ).NeBot]
    (hg : DifferentiableAt ℝ g (J θ)) (hJ : ContinuousWithinAt J F θ) :
    fDerivCurve F J (g ∘ J) θ = deriv g (J θ) :=
  (hasFDerivCurveAt_comp_staircase hg.hasDerivAt hJ).fDerivCurve_eq

end DerivativeNormed

/-! ### Classical unit-speed reduction at $\alpha = 1$ -/

section ClassicalBridge

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Along a unit-speed line `t ↦ t • v` (`‖v‖ = 1`) with linear staircase `J (s • v) = s`,
curve-domain $\mathfrak{F}^\alpha$-differentiation coincides with classical `HasDerivAt`. -/
theorem hasFDerivCurveAt_smul_unit_iff_hasDerivAt
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1)
    {J : EuclideanSpace ℝ (Fin n) → ℝ} (hJ : ∀ s : ℝ, J (s • v) = s)
    (f : EuclideanSpace ℝ (Fin n) → E) (t : ℝ) (d : E) :
    HasFDerivCurveAt (Set.range fun s : ℝ ↦ s • v) J f (t • v) d ↔
      HasDerivAt (fun s : ℝ ↦ f (s • v)) d t := by
  rw [hasFDerivCurveAt_iff, hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff, dist_eq_norm, slope_def_module, gt_iff_lt]
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, hlt⟩ := h ε hε
    refine ⟨δ, hδ, fun s hne hst ↦ ?_⟩
    have hJne : J (s • v) ≠ J (t • v) := by rwa [hJ s, hJ t]
    have hnorm : ‖s • v - t • v‖ < δ := by
      rwa [← sub_smul, norm_smul, hv, mul_one]
    simpa only [hJ s, hJ t] using hlt (s • v) ⟨s, rfl⟩ hJne hnorm
  · intro h ε hε
    obtain ⟨δ, hδ, hlt⟩ := h ε hε
    refine ⟨δ, hδ, ?_⟩
    rintro _ ⟨s, rfl⟩ hJne hnorm
    rw [hJ s, hJ t] at hJne ⊢
    rw [← sub_smul, norm_smul, hv, mul_one] at hnorm
    exact hlt hJne hnorm

/-- Every point on a unit-speed line `t ↦ t • v` (`‖v‖ = 1`) with `J (s • v) = s` is a staircase
accumulation point of the line. -/
theorem nhdsWithin_range_smul_unit_ne_neBot {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1)
    {J : EuclideanSpace ℝ (Fin n) → ℝ} (hJ : ∀ s : ℝ, J (s • v) = s) (t : ℝ) :
    (𝓝[{θ' ∈ Set.range (fun s : ℝ ↦ s • v) | J θ' ≠ J (t • v)}] (t • v)).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
  intro ε hε
  refine ⟨(t + ε / 2) • v, ⟨⟨t + ε / 2, rfl⟩, ?_⟩, ?_⟩
  · rw [hJ, hJ]; linarith
  · rw [dist_eq_norm, ← sub_smul, norm_smul, hv, mul_one, Real.norm_eq_abs]
    have : t - (t + ε / 2) = -(ε / 2) := by ring
    rw [this, abs_neg, abs_of_pos (half_pos hε)]
    exact half_lt_self hε

/-- Along a unit-speed line `t ↦ t • v` (`‖v‖ = 1`) with `J (s • v) = s`, `fDerivCurve` agrees
with classical `deriv` whenever `s ↦ f (s • v)` is differentiable at `t`. -/
theorem fDerivCurve_smul_unit_eq_deriv
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1)
    {J : EuclideanSpace ℝ (Fin n) → ℝ} (hJ : ∀ s : ℝ, J (s • v) = s)
    {f : EuclideanSpace ℝ (Fin n) → E} {t : ℝ}
    (hf : DifferentiableAt ℝ (fun s : ℝ ↦ f (s • v)) t) :
    fDerivCurve (Set.range fun s : ℝ ↦ s • v) J f (t • v) =
      deriv (fun s : ℝ ↦ f (s • v)) t := by
  have := nhdsWithin_range_smul_unit_ne_neBot hv hJ t
  exact ((hasFDerivCurveAt_smul_unit_iff_hasDerivAt hv hJ f t _).mpr hf.hasDerivAt).fDerivCurve_eq

end ClassicalBridge

/-! ### Topological compactness helpers -/

section Helpers

private lemma injOn_of_strictMonoOn_staircase {X : Type*} {u : ℝ → X} {S : ℝ → ℝ}
    {J : X → ℝ} {a b : ℝ} (hS : StrictMonoOn S (Icc a b))
    (hJ : ∀ s ∈ Icc a b, J (u s) = S s) : Set.InjOn u (Icc a b) :=
  fun s₁ hs₁ s₂ hs₂ h ↦ hS.injOn hs₁ hs₂ (by rw [← hJ s₁ hs₁, ← hJ s₂ hs₂, h])

private lemma exists_dist_lt_of_continuousOn_injOn {Y : Type*} [MetricSpace Y]
    {a b : ℝ} {φ : ℝ → Y} (hφ : ContinuousOn φ (Icc a b)) (hinj : Set.InjOn φ (Icc a b))
    {t : ℝ} (ht : t ∈ Icc a b) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ s ∈ Icc a b, dist (φ s) (φ t) < δ → |s - t| < η := by
  let K : Set ℝ := Icc a b ∩ {s : ℝ | η ≤ |s - t|}
  have hK_closed : IsClosed K :=
    isClosed_Icc.inter
      (isClosed_le continuous_const (continuous_abs.comp (continuous_id.sub continuous_const)))
  have hK_compact : IsCompact K := isCompact_Icc.of_isClosed_subset hK_closed inter_subset_left
  have hImg_closed : IsClosed (φ '' K) :=
    (hK_compact.image_of_continuousOn (hφ.mono inter_subset_left)).isClosed
  have hnotmem : φ t ∉ φ '' K := by
    rintro ⟨s, ⟨hs_icc, hs_far⟩, hseq⟩
    have hst : s = t := hinj hs_icc ht hseq
    have hle : η ≤ |s - t| := hs_far
    rw [hst, sub_self, abs_zero] at hle
    exact not_lt_of_ge hle hη
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hImg_closed.isOpen_compl (φ t) hnotmem
  refine ⟨δ, hδ, fun s hs hdist ↦ ?_⟩
  by_contra hge
  exact hball hdist ⟨s, ⟨hs, le_of_not_gt hge⟩, rfl⟩

/-- On a nondegenerate compact interval `[a, b]` (`a < b`), every point `u t` (`t ∈ [a, b]`) of a
continuous curve is a staircase accumulation point of `curveSection u a b` whenever `S` is strictly
increasing on `[a, b]` and `J ∘ u = S` on `[a, b]`. -/
theorem nhdsWithin_curveSection_staircase_ne_neBot {n : ℕ}
    {u : ℝ → EuclideanSpace ℝ (Fin n)} {S : ℝ → ℝ} {J : EuclideanSpace ℝ (Fin n) → ℝ}
    {a b t : ℝ} (hab : a < b) (hu : ContinuousOn u (Icc a b))
    (hS : StrictMonoOn S (Icc a b)) (hJ : ∀ s ∈ Icc a b, J (u s) = S s)
    (ht : t ∈ Icc a b) :
    (𝓝[{θ' ∈ curveSection u a b | J θ' ≠ J (u t)}] (u t)).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨δ, hδ, hlt⟩ := Metric.continuousOn_iff.mp hu t ht ε hε
  rcases lt_or_ge t b with htb | hbt
  · let s : ℝ := min b (t + δ / 2)
    have hts : t < s := lt_min htb (by linarith)
    have hs : s ∈ Icc a b := ⟨ht.1.trans hts.le, min_le_left _ _⟩
    have hst_dist : dist s t < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hts)]
      linarith [min_le_right b (t + δ / 2)]
    refine ⟨u s, ⟨mem_curveSection_iff.mpr ⟨s, hs, rfl⟩, ?_⟩, ?_⟩
    · rw [hJ s hs, hJ t ht]; exact (hS ht hs hts).ne'
    · rw [dist_comm]; exact hlt s hs hst_dist
  · have hat : a < t := hab.trans_le hbt
    let s : ℝ := max a (t - δ / 2)
    have hst : s < t := max_lt hat (by linarith)
    have hs : s ∈ Icc a b := ⟨le_max_left _ _, hst.le.trans ht.2⟩
    have hst_dist : dist s t < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hst)]
      linarith [le_max_right a (t - δ / 2)]
    refine ⟨u s, ⟨mem_curveSection_iff.mpr ⟨s, hs, rfl⟩, ?_⟩, ?_⟩
    · rw [hJ s hs, hJ t ht]; exact (hS hs ht hst).ne
    · rw [dist_comm]; exact hlt s hs hst_dist

end Helpers

/-! ### First Fundamental Theorem of $F^\alpha$-calculus on fractal curves -/

section FTC1

variable {n : ℕ}

private lemma abs_inv_mul_fIntegral_sub_lt
    {u : ℝ → EuclideanSpace ℝ (Fin n)} {S : ℝ → ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p q v ε : ℝ} (hpq : p < q) (hS : StrictMonoOn S (Icc p q)) (hε : 0 < ε)
    (hlo : BddBelow (f '' curveSection u p q)) (hhi : BddAbove (f '' curveSection u p q))
    (hbound : ∀ θ ∈ curveSection u p q, |f θ - v| < ε / 2) :
    |(S q - S p)⁻¹ * fIntegral u S f p q - v| < ε := by
  have hSpos : 0 < S q - S p :=
    sub_pos.mpr (hS (left_mem_Icc.mpr hpq.le) (right_mem_Icc.mpr hpq.le) hpq)
  have hm : ∀ θ ∈ curveSection u p q, v - ε / 2 ≤ f θ := fun θ hθ ↦ by
    have := (abs_lt.mp (hbound θ hθ)).1; linarith
  have hM : ∀ θ ∈ curveSection u p q, f θ ≤ v + ε / 2 := fun θ hθ ↦ by
    have := (abs_lt.mp (hbound θ hθ)).2; linarith
  have hlow := mul_sub_le_fIntegral hpq.le hS.monotoneOn hhi hm
  have hup := fIntegral_le_mul_sub hpq.le hS.monotoneOn hlo hM
  have hinv_pos : 0 < (S q - S p)⁻¹ := inv_pos.mpr hSpos
  have hlow' : v - ε / 2 ≤ (S q - S p)⁻¹ * fIntegral u S f p q := by
    have hmul := mul_le_mul_of_nonneg_left hlow hinv_pos.le
    have hlhs : (S q - S p)⁻¹ * ((v - ε / 2) * (S q - S p)) = v - ε / 2 := by
      field_simp [hSpos.ne']
    linarith
  have hup' : (S q - S p)⁻¹ * fIntegral u S f p q ≤ v + ε / 2 := by
    have hmul := mul_le_mul_of_nonneg_left hup hinv_pos.le
    have hrhs : (S q - S p)⁻¹ * ((v + ε / 2) * (S q - S p)) = v + ε / 2 := by
      field_simp [hSpos.ne']
    linarith
  rw [abs_lt]; constructor <;> linarith

/-- First Fundamental Theorem of $F^\alpha$-calculus on fractal curves (`HasFDerivCurveAt` form):
if `u` is continuous on `[a, b]`, `S` is strictly increasing on `[a, b]`, `J ∘ u = S` on `[a, b]`,
`f` is $\mathfrak{F}$-continuous on `curveSection u a b`, and `g (u s) = fIntegral u S f a s` for
all `s ∈ [a, b]`, then `g` has $\mathfrak{F}^\alpha$-derivative `f (u t)` at every `u t`
(`t ∈ [a, b]`). Continuity of `S` is not needed here. -/
theorem hasFDerivCurveAt_fIntegral {u : ℝ → EuclideanSpace ℝ (Fin n)} {S : ℝ → ℝ}
    {J f g : EuclideanSpace ℝ (Fin n) → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hu_cont : ContinuousOn u (Icc a b))
    (hS : StrictMonoOn S (Icc a b)) (hJ : ∀ s ∈ Icc a b, J (u s) = S s)
    (hf : IsFContinuousOn (curveSection u a b) f)
    (hg : ∀ s ∈ Icc a b, g (u s) = fIntegral u S f a s)
    {t : ℝ} (ht : t ∈ Icc a b) :
    HasFDerivCurveAt (curveSection u a b) J g (u t) (f (u t)) := by
  have hu_inj : Set.InjOn u (Icc a b) := injOn_of_strictMonoOn_staircase hS hJ
  have hf_int : IsFIntegrableOn u S f a b :=
    isFIntegrableOn_of_isFContinuousOn hab hS.monotoneOn hu_cont hf
  have hlo_ab : BddBelow (f '' curveSection u a b) := (isFIntegrableOn_iff.mp hf_int).1
  have hhi_ab : BddAbove (f '' curveSection u a b) := (isFIntegrableOn_iff.mp hf_int).2.1
  have hfu_cont : ContinuousOn (f ∘ u) (Icc a b) :=
    (isFContinuousOn_iff_continuousOn.mp hf).comp hu_cont
      (fun s hs ↦ mem_curveSection_iff.mpr ⟨s, hs, rfl⟩)
  intro ε hε
  obtain ⟨η, hη, hf_close⟩ := Metric.continuousOn_iff.mp hfu_cont t ht (ε / 2) (half_pos hε)
  obtain ⟨δ, hδ, hu_inv⟩ := exists_dist_lt_of_continuousOn_injOn hu_cont hu_inj ht hη
  refine ⟨δ, hδ, fun θ' hθ' hJne hdist ↦ ?_⟩
  obtain ⟨t', ht', rfl⟩ := mem_curveSection_iff.mp hθ'
  have htt' : |t' - t| < η := hu_inv t' ht' (by simpa only [dist_eq_norm] using hdist)
  have hne : t' ≠ t := fun h ↦ hJne (by rw [h])
  rw [hJ t' ht', hJ t ht, hg t' ht', hg t ht, smul_eq_mul, Real.norm_eq_abs]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hadd : fIntegral u S f a t' + fIntegral u S f t' t = fIntegral u S f a t :=
      fIntegral_add_adjacent (hS.monotoneOn.mono (Icc_subset_Icc_right ht.2))
        (isFIntegrableOn_subinterval hS.monotoneOn hf_int le_rfl ht.1 ht.2) ht'.1 hlt.le
    have hquot : (S t' - S t)⁻¹ * (fIntegral u S f a t' - fIntegral u S f a t) =
        (S t - S t')⁻¹ * fIntegral u S f t' t := by
      have hdiff : fIntegral u S f a t' - fIntegral u S f a t = -fIntegral u S f t' t := by
        linarith
      rw [hdiff, show S t' - S t = -(S t - S t') by ring, inv_neg, neg_mul_neg]
    rw [hquot]
    have hsub_icc : Icc t' t ⊆ Icc a b := Icc_subset_Icc ht'.1 ht.2
    have hsub_img : f '' curveSection u t' t ⊆ f '' curveSection u a b :=
      image_mono (curveSection_subset_of_Icc_subset u hsub_icc)
    refine abs_inv_mul_fIntegral_sub_lt hlt (hS.mono hsub_icc) hε
      (hlo_ab.mono hsub_img) (hhi_ab.mono hsub_img) fun θ hθ ↦ ?_
    obtain ⟨s, hs, rfl⟩ := mem_curveSection_iff.mp hθ
    have hst : dist s t < η := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs.2)]
      rw [abs_of_neg (sub_neg.mpr hlt)] at htt'
      linarith [hs.1]
    simpa only [Function.comp_apply, Real.dist_eq] using hf_close s (hsub_icc hs) hst
  · have hadd : fIntegral u S f a t + fIntegral u S f t t' = fIntegral u S f a t' :=
      fIntegral_add_adjacent (hS.monotoneOn.mono (Icc_subset_Icc_right ht'.2))
        (isFIntegrableOn_subinterval hS.monotoneOn hf_int le_rfl ht'.1 ht'.2) ht.1 hgt.le
    have hdiff : fIntegral u S f a t' - fIntegral u S f a t = fIntegral u S f t t' := by linarith
    rw [hdiff]
    have hsub_icc : Icc t t' ⊆ Icc a b := Icc_subset_Icc ht.1 ht'.2
    have hsub_img : f '' curveSection u t t' ⊆ f '' curveSection u a b :=
      image_mono (curveSection_subset_of_Icc_subset u hsub_icc)
    refine abs_inv_mul_fIntegral_sub_lt hgt (hS.mono hsub_icc) hε
      (hlo_ab.mono hsub_img) (hhi_ab.mono hsub_img) fun θ hθ ↦ ?_
    obtain ⟨s, hs, rfl⟩ := mem_curveSection_iff.mp hθ
    have hst : dist s t < η := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
      rw [abs_of_pos (sub_pos.mpr hgt)] at htt'
      linarith [hs.2]
    simpa only [Function.comp_apply, Real.dist_eq] using hf_close s (hsub_icc hs) hst

/-- First Fundamental Theorem of $F^\alpha$-calculus on fractal curves (`fDerivCurve` form):
under `a < b` and the hypotheses of `hasFDerivCurveAt_fIntegral`, the
$\mathfrak{F}^\alpha$-derivative `fDerivCurve (curveSection u a b) J g (u t)` equals `f (u t)` for
every `t ∈ [a, b]`. -/
theorem fDerivCurve_fIntegral_eq {u : ℝ → EuclideanSpace ℝ (Fin n)} {S : ℝ → ℝ}
    {J f g : EuclideanSpace ℝ (Fin n) → ℝ} {a b : ℝ} (hab : a < b)
    (hu_cont : ContinuousOn u (Icc a b))
    (hS : StrictMonoOn S (Icc a b)) (hJ : ∀ s ∈ Icc a b, J (u s) = S s)
    (hf : IsFContinuousOn (curveSection u a b) f)
    (hg : ∀ s ∈ Icc a b, g (u s) = fIntegral u S f a s)
    {t : ℝ} (ht : t ∈ Icc a b) :
    fDerivCurve (curveSection u a b) J g (u t) = f (u t) := by
  have := nhdsWithin_curveSection_staircase_ne_neBot hab hu_cont hS hJ ht
  exact (hasFDerivCurveAt_fIntegral hab.le hu_cont hS hJ hf hg ht).fDerivCurve_eq

/-- First Fundamental Theorem (`HasFDerivCurveAt`) specialized to `riseFunction` and
`staircaseFunction` for an injective continuous parameterization `u`. -/
theorem hasFDerivCurveAt_fIntegral_staircase {u : ℝ → EuclideanSpace ℝ (Fin n)}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} {α p₀ a b : ℝ} (hab : a ≤ b)
    (hu_cont : ContinuousOn u (Icc a b)) (hu_inj : Function.Injective u)
    (hS : StrictMonoOn (riseFunction u α p₀) (Icc a b))
    (hf : IsFContinuousOn (curveSection u a b) f)
    (hg : ∀ s ∈ Icc a b, g (u s) = fIntegral u (riseFunction u α p₀) f a s)
    {t : ℝ} (ht : t ∈ Icc a b) :
    HasFDerivCurveAt (curveSection u a b) (staircaseFunction u α p₀) g (u t) (f (u t)) :=
  hasFDerivCurveAt_fIntegral hab hu_cont hS
    (fun s _ ↦ staircaseFunction_apply_param hu_inj α p₀ s) hf hg ht

/-- First Fundamental Theorem (`fDerivCurve`) specialized to `riseFunction` and
`staircaseFunction` for an injective continuous parameterization `u` on `[a, b]` (`a < b`). -/
theorem fDerivCurve_fIntegral_staircase_eq {u : ℝ → EuclideanSpace ℝ (Fin n)}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} {α p₀ a b : ℝ} (hab : a < b)
    (hu_cont : ContinuousOn u (Icc a b)) (hu_inj : Function.Injective u)
    (hS : StrictMonoOn (riseFunction u α p₀) (Icc a b))
    (hf : IsFContinuousOn (curveSection u a b) f)
    (hg : ∀ s ∈ Icc a b, g (u s) = fIntegral u (riseFunction u α p₀) f a s)
    {t : ℝ} (ht : t ∈ Icc a b) :
    fDerivCurve (curveSection u a b) (staircaseFunction u α p₀) g (u t) = f (u t) :=
  fDerivCurve_fIntegral_eq hab hu_cont hS
    (fun s _ ↦ staircaseFunction_apply_param hu_inj α p₀ s) hf hg ht

end FTC1

/-! ### Mean Value Theorem along $S$ and Second Fundamental Theorem of $F^\alpha$-calculus -/

section FTC2

variable {n : ℕ}

/-- Mean Value Theorem along a continuous strictly increasing rise function `S`: if `u` is
continuous on `[a, b]` (`a < b`), `S` is strictly increasing and continuous on `[a, b]`,
`J ∘ u = S` on `[a, b]`, `f` is $\mathfrak{F}$-continuous on `curveSection u a b`, and `f` has
$\mathfrak{F}^\alpha$-derivative `h (u t)` at every interior point `t ∈ (a, b)`, then there exists
`c ∈ (a, b)` with `h (u c) * (S b - S a) = f (u b) - f (u a)`. -/
theorem exists_hasFDerivCurveAt_eq_slope {u : ℝ → EuclideanSpace ℝ (Fin n)} {S : ℝ → ℝ}
    {J f h : EuclideanSpace ℝ (Fin n) → ℝ} {a b : ℝ} (hab : a < b)
    (hu_cont : ContinuousOn u (Icc a b))
    (hS_mono : StrictMonoOn S (Icc a b)) (hS_cont : ContinuousOn S (Icc a b))
    (hJ : ∀ s ∈ Icc a b, J (u s) = S s)
    (hf_cont : IsFContinuousOn (curveSection u a b) f)
    (hf_deriv : ∀ t ∈ Ioo a b, HasFDerivCurveAt (curveSection u a b) J f (u t) (h (u t))) :
    ∃ c ∈ Ioo a b, h (u c) * (S b - S a) = f (u b) - f (u a) := by
  classical
  have hSab : S a < S b := hS_mono (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab
  have hS_img : S '' Icc a b = Icc (S a) (S b) :=
    hS_cont.image_Icc_of_monotoneOn hab.le hS_mono.monotoneOn
  let Sinv : ℝ → ℝ := Function.invFunOn S (Icc a b)
  have hSinv_mem : ∀ y ∈ Icc (S a) (S b), Sinv y ∈ Icc a b := fun y hy ↦ by
    rw [← hS_img] at hy
    exact Function.invFunOn_mem hy
  have hS_Sinv : ∀ y ∈ Icc (S a) (S b), S (Sinv y) = y := fun y hy ↦ by
    rw [← hS_img] at hy
    exact Function.invFunOn_eq hy
  have hSinv_S : ∀ t ∈ Icc a b, Sinv (S t) = t := fun t ht ↦ by
    have hmem : S t ∈ Icc (S a) (S b) := hS_img ▸ ⟨t, ht, rfl⟩
    exact hS_mono.injOn (hSinv_mem (S t) hmem) ht (hS_Sinv (S t) hmem)
  have hSinv_Ioo : ∀ y ∈ Ioo (S a) (S b), Sinv y ∈ Ioo a b := fun y hy ↦ by
    have hmem := hSinv_mem y (Ioo_subset_Icc_self hy)
    refine ⟨lt_of_le_of_ne hmem.1 fun heq ↦ ?_, lt_of_le_of_ne hmem.2 fun heq ↦ ?_⟩
    · have : y = S a := by rw [← hS_Sinv y (Ioo_subset_Icc_self hy), ← heq]
      exact hy.1.ne' this
    · have : y = S b := by rw [← hS_Sinv y (Ioo_subset_Icc_self hy), heq]
      exact hy.2.ne this
  have hSinv_cont : ContinuousOn Sinv (Icc (S a) (S b)) := by
    rw [Metric.continuousOn_iff]
    intro y hy η hη
    obtain ⟨δ, hδ, hlt⟩ := exists_dist_lt_of_continuousOn_injOn hS_cont hS_mono.injOn
      (hSinv_mem y hy) hη
    refine ⟨δ, hδ, fun y' hy' hdist ↦ ?_⟩
    rw [Real.dist_eq]
    exact hlt (Sinv y') (hSinv_mem y' hy') (by rwa [hS_Sinv y' hy', hS_Sinv y hy])
  let Φ : ℝ → ℝ := fun y ↦ f (u (Sinv y))
  have hfu_cont : ContinuousOn (f ∘ u) (Icc a b) :=
    (isFContinuousOn_iff_continuousOn.mp hf_cont).comp hu_cont
      (fun s hs ↦ mem_curveSection_iff.mpr ⟨s, hs, rfl⟩)
  have hΦ_cont : ContinuousOn Φ (Icc (S a) (S b)) := hfu_cont.comp hSinv_cont hSinv_mem
  have huSinv_cont : ContinuousOn (u ∘ Sinv) (Icc (S a) (S b)) :=
    hu_cont.comp hSinv_cont hSinv_mem
  have hΦ_deriv : ∀ y ∈ Ioo (S a) (S b), HasDerivAt Φ (h (u (Sinv y))) y := by
    intro y hy
    have hy_icc : y ∈ Icc (S a) (S b) := Ioo_subset_Icc_self hy
    have ht : Sinv y ∈ Ioo a b := hSinv_Ioo y hy
    have ht_icc : Sinv y ∈ Icc a b := Ioo_subset_Icc_self ht
    rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ₁, hδ₁, hq⟩ := hf_deriv (Sinv y) ht ε hε
    obtain ⟨δ₂, hδ₂, hu_close⟩ := Metric.continuousOn_iff.mp huSinv_cont y hy_icc δ₁ hδ₁
    let δ : ℝ := min δ₂ (min (y - S a) (S b - y))
    have hδ : 0 < δ := lt_min hδ₂ (lt_min (sub_pos.mpr hy.1) (sub_pos.mpr hy.2))
    refine ⟨δ, hδ, fun y' hy'ne hdist ↦ ?_⟩
    have hy'dist : |y' - y| < δ := by simpa only [Real.dist_eq] using hdist
    have hy'_icc : y' ∈ Icc (S a) (S b) := by
      have h1 : |y' - y| < y - S a :=
        hy'dist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have h2 : |y' - y| < S b - y :=
        hy'dist.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      rw [abs_lt] at h1 h2
      exact ⟨by linarith, by linarith⟩
    have ht'_icc : Sinv y' ∈ Icc a b := hSinv_mem y' hy'_icc
    have hJne : J (u (Sinv y')) ≠ J (u (Sinv y)) := by
      rw [hJ _ ht'_icc, hJ _ ht_icc, hS_Sinv y' hy'_icc, hS_Sinv y hy_icc]
      exact hy'ne
    have hnorm : ‖u (Sinv y') - u (Sinv y)‖ < δ₁ := by
      simpa only [Function.comp_apply, dist_eq_norm] using
        hu_close y' hy'_icc (hdist.trans_le (min_le_left _ _))
    have hres :=
      hq (u (Sinv y')) (mem_curveSection_iff.mpr ⟨Sinv y', ht'_icc, rfl⟩) hJne hnorm
    rw [hJ _ ht'_icc, hJ _ ht_icc, hS_Sinv y' hy'_icc, hS_Sinv y hy_icc] at hres
    simpa only [Φ, dist_eq_norm, slope_def_module, vsub_eq_sub] using hres
  obtain ⟨y₀, hy₀, hslope⟩ :=
    exists_hasDerivAt_eq_slope Φ (fun y ↦ h (u (Sinv y))) hSab hΦ_cont hΦ_deriv
  refine ⟨Sinv y₀, hSinv_Ioo y₀ hy₀, ?_⟩
  have hΦa : Φ (S a) = f (u a) := by
    dsimp only [Φ]; rw [hSinv_S a (left_mem_Icc.mpr hab.le)]
  have hΦb : Φ (S b) = f (u b) := by
    dsimp only [Φ]; rw [hSinv_S b (right_mem_Icc.mpr hab.le)]
  rw [hΦa, hΦb] at hslope
  rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hSab.ne')]

private lemma cell_eq_hasFDerivCurveAt_mul {u : ℝ → EuclideanSpace ℝ (Fin n)} {S : ℝ → ℝ}
    {J f h : EuclideanSpace ℝ (Fin n) → ℝ} {a b x y : ℝ} (hxy : x ≤ y)
    (hsub : Icc x y ⊆ Icc a b) (hu_cont : ContinuousOn u (Icc a b))
    (hS_mono : StrictMonoOn S (Icc a b)) (hS_cont : ContinuousOn S (Icc a b))
    (hJ : ∀ s ∈ Icc a b, J (u s) = S s)
    (hf_cont : IsFContinuousOn (curveSection u a b) f)
    (hf_deriv : ∀ t ∈ Ioo a b, HasFDerivCurveAt (curveSection u a b) J f (u t) (h (u t))) :
    ∃ c ∈ Icc x y, h (u c) * (S y - S x) = f (u y) - f (u x) := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact ⟨x, left_mem_Icc.mpr le_rfl, by ring⟩
  · have hsub_sec : curveSection u x y ⊆ curveSection u a b :=
      curveSection_subset_of_Icc_subset u hsub
    have hf_cont_sub : IsFContinuousOn (curveSection u x y) f :=
      isFContinuousOn_iff_continuousOn.mpr
        ((isFContinuousOn_iff_continuousOn.mp hf_cont).mono hsub_sec)
    have hf_deriv_sub :
        ∀ t ∈ Ioo x y, HasFDerivCurveAt (curveSection u x y) J f (u t) (h (u t)) := fun t ht ↦
      (hf_deriv t ⟨(hsub (left_mem_Icc.mpr hlt.le)).1.trans_lt ht.1,
        ht.2.trans_le (hsub (right_mem_Icc.mpr hlt.le)).2⟩).mono hsub_sec
    obtain ⟨c, hc, heq⟩ := exists_hasFDerivCurveAt_eq_slope hlt (hu_cont.mono hsub)
      (hS_mono.mono hsub) (hS_cont.mono hsub) (fun s hs ↦ hJ s (hsub hs)) hf_cont_sub hf_deriv_sub
    exact ⟨c, Ioo_subset_Icc_self hc, heq⟩

/-- Every lower Darboux $\mathfrak{F}^\alpha$-sum of `h` over `[a, b]` is bounded above by
`f (u b) - f (u a)` when `f` has interior $\mathfrak{F}^\alpha$-derivative `h`. -/
theorem lowerFSum_le_sub_of_hasFDerivCurveAt {u : ℝ → EuclideanSpace ℝ (Fin n)} {S : ℝ → ℝ}
    {J f h : EuclideanSpace ℝ (Fin n) → ℝ} {a b : ℝ}
    (hu_cont : ContinuousOn u (Icc a b))
    (hS_mono : StrictMonoOn S (Icc a b)) (hS_cont : ContinuousOn S (Icc a b))
    (hJ : ∀ s ∈ Icc a b, J (u s) = S s)
    (hf_cont : IsFContinuousOn (curveSection u a b) f)
    (hf_deriv : ∀ t ∈ Ioo a b, HasFDerivCurveAt (curveSection u a b) J f (u t) (h (u t)))
    (hlo : BddBelow (h '' curveSection u a b)) (P : IntervalSubdivision a b) :
    lowerFSum u S h P ≤ f (u b) - f (u a) := by
  rw [lowerFSum_def, ← Order.sum_sub_apply_of_endpoints (fun s ↦ f (u s)) P.pts_zero P.pts_last]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hsub : Icc (P.pts i.castSucc) (P.pts i.succ) ⊆ Icc a b :=
    Icc_subset_Icc (P.pts_mem_Icc i.castSucc).1 (P.pts_mem_Icc i.succ).2
  obtain ⟨c, hc, heq⟩ := cell_eq_hasFDerivCurveAt_mul (P.pts_castSucc_le_succ i) hsub
    hu_cont hS_mono hS_cont hJ hf_cont hf_deriv
  rw [← heq]
  have hSnonneg : 0 ≤ S (P.pts i.succ) - S (P.pts i.castSucc) :=
    sub_nonneg.mpr (hS_mono.monotoneOn (P.pts_mem_Icc i.castSucc) (P.pts_mem_Icc i.succ)
      (P.pts_castSucc_le_succ i))
  have hlo_cell : BddBelow (h '' curveSection u (P.pts i.castSucc) (P.pts i.succ)) :=
    hlo.mono (image_mono (curveSection_subset_of_Icc_subset u hsub))
  exact mul_le_mul_of_nonneg_right
    (lowerCurveBound_le hlo_cell (mem_curveSection_iff.mpr ⟨c, hc, rfl⟩)) hSnonneg

/-- Every upper Darboux $\mathfrak{F}^\alpha$-sum of `h` over `[a, b]` is bounded below by
`f (u b) - f (u a)` when `f` has interior $\mathfrak{F}^\alpha$-derivative `h`. -/
theorem sub_le_upperFSum_of_hasFDerivCurveAt {u : ℝ → EuclideanSpace ℝ (Fin n)} {S : ℝ → ℝ}
    {J f h : EuclideanSpace ℝ (Fin n) → ℝ} {a b : ℝ}
    (hu_cont : ContinuousOn u (Icc a b))
    (hS_mono : StrictMonoOn S (Icc a b)) (hS_cont : ContinuousOn S (Icc a b))
    (hJ : ∀ s ∈ Icc a b, J (u s) = S s)
    (hf_cont : IsFContinuousOn (curveSection u a b) f)
    (hf_deriv : ∀ t ∈ Ioo a b, HasFDerivCurveAt (curveSection u a b) J f (u t) (h (u t)))
    (hhi : BddAbove (h '' curveSection u a b)) (P : IntervalSubdivision a b) :
    f (u b) - f (u a) ≤ upperFSum u S h P := by
  rw [upperFSum_def, ← Order.sum_sub_apply_of_endpoints (fun s ↦ f (u s)) P.pts_zero P.pts_last]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hsub : Icc (P.pts i.castSucc) (P.pts i.succ) ⊆ Icc a b :=
    Icc_subset_Icc (P.pts_mem_Icc i.castSucc).1 (P.pts_mem_Icc i.succ).2
  obtain ⟨c, hc, heq⟩ := cell_eq_hasFDerivCurveAt_mul (P.pts_castSucc_le_succ i) hsub
    hu_cont hS_mono hS_cont hJ hf_cont hf_deriv
  rw [← heq]
  have hSnonneg : 0 ≤ S (P.pts i.succ) - S (P.pts i.castSucc) :=
    sub_nonneg.mpr (hS_mono.monotoneOn (P.pts_mem_Icc i.castSucc) (P.pts_mem_Icc i.succ)
      (P.pts_castSucc_le_succ i))
  have hhi_cell : BddAbove (h '' curveSection u (P.pts i.castSucc) (P.pts i.succ)) :=
    hhi.mono (image_mono (curveSection_subset_of_Icc_subset u hsub))
  exact mul_le_mul_of_nonneg_right
    (le_upperCurveBound hhi_cell (mem_curveSection_iff.mpr ⟨c, hc, rfl⟩)) hSnonneg

/-- Second Fundamental Theorem of $F^\alpha$-calculus on fractal curves: for `a ≤ b`, if `u` is
continuous on `[a, b]`, `S` is strictly increasing and continuous on `[a, b]`, `J ∘ u = S` on
`[a, b]`, `f` is $\mathfrak{F}$-continuous on `curveSection u a b` with interior
$\mathfrak{F}^\alpha$-derivative `h`, and `h` is $\mathfrak{F}$-continuous on
`curveSection u a b`, then `fIntegral u S h a b = f (u b) - f (u a)`. -/
theorem fIntegral_fDerivCurve_eq_sub {u : ℝ → EuclideanSpace ℝ (Fin n)} {S : ℝ → ℝ}
    {J f h : EuclideanSpace ℝ (Fin n) → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hu_cont : ContinuousOn u (Icc a b))
    (hS_mono : StrictMonoOn S (Icc a b)) (hS_cont : ContinuousOn S (Icc a b))
    (hJ : ∀ s ∈ Icc a b, J (u s) = S s)
    (hf_cont : IsFContinuousOn (curveSection u a b) f)
    (hf_deriv : ∀ t ∈ Ioo a b, HasFDerivCurveAt (curveSection u a b) J f (u t) (h (u t)))
    (hh_cont : IsFContinuousOn (curveSection u a b) h) :
    fIntegral u S h a b = f (u b) - f (u a) := by
  have hh_int : IsFIntegrableOn u S h a b :=
    isFIntegrableOn_of_isFContinuousOn hab hS_mono.monotoneOn hu_cont hh_cont
  have hlo : BddBelow (h '' curveSection u a b) := (isFIntegrableOn_iff.mp hh_int).1
  have hhi : BddAbove (h '' curveSection u a b) := (isFIntegrableOn_iff.mp hh_int).2.1
  have hne : IntervalSubdivision a b := IntervalSubdivision.uniform hab 1 one_pos
  have hle : fIntegral u S h a b ≤ f (u b) - f (u a) := by
    rw [fIntegral_def, lowerFIntegral_def]
    refine csSup_le ⟨lowerFSum u S h hne, hne, mem_univ _, rfl⟩ ?_
    rintro _ ⟨P, -, rfl⟩
    exact lowerFSum_le_sub_of_hasFDerivCurveAt hu_cont hS_mono hS_cont hJ hf_cont hf_deriv hlo P
  have hge : f (u b) - f (u a) ≤ fIntegral u S h a b := by
    rw [hh_int.fIntegral_eq_upperFIntegral, upperFIntegral_def]
    refine le_csInf ⟨upperFSum u S h hne, hne, mem_univ _, rfl⟩ ?_
    rintro _ ⟨P, -, rfl⟩
    exact sub_le_upperFSum_of_hasFDerivCurveAt hu_cont hS_mono hS_cont hJ hf_cont hf_deriv hhi P
  exact le_antisymm hle hge

/-- Second Fundamental Theorem of $F^\alpha$-calculus on fractal curves assuming
$\mathfrak{F}^\alpha$-differentiability on the full closed section `[a, b]`, deriving
$\mathfrak{F}$-continuity of `f` automatically. -/
theorem fIntegral_fDerivCurve_eq_sub_of_hasFDerivCurveAt {u : ℝ → EuclideanSpace ℝ (Fin n)}
    {S : ℝ → ℝ} {J f h : EuclideanSpace ℝ (Fin n) → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hu_cont : ContinuousOn u (Icc a b))
    (hS_mono : StrictMonoOn S (Icc a b)) (hS_cont : ContinuousOn S (Icc a b))
    (hJ : ∀ s ∈ Icc a b, J (u s) = S s)
    (hf_deriv : ∀ t ∈ Icc a b, HasFDerivCurveAt (curveSection u a b) J f (u t) (h (u t)))
    (hh_cont : IsFContinuousOn (curveSection u a b) h) :
    fIntegral u S h a b = f (u b) - f (u a) := by
  have hu_inj : Set.InjOn u (Icc a b) := injOn_of_strictMonoOn_staircase hS_mono hJ
  have hJ_inj : Set.InjOn J (curveSection u a b) := by
    intro θ₁ hθ₁ θ₂ hθ₂ heq
    obtain ⟨s₁, hs₁, rfl⟩ := mem_curveSection_iff.mp hθ₁
    obtain ⟨s₂, hs₂, rfl⟩ := mem_curveSection_iff.mp hθ₂
    rw [hJ s₁ hs₁, hJ s₂ hs₂] at heq
    exact congrArg u (hS_mono.injOn hs₁ hs₂ heq)
  have hJ_cont : ContinuousOn J (curveSection u a b) := by
    rw [Metric.continuousOn_iff]
    intro θ hθ ε hε
    obtain ⟨t, ht, rfl⟩ := mem_curveSection_iff.mp hθ
    obtain ⟨η, hη, hS_close⟩ := Metric.continuousOn_iff.mp hS_cont t ht ε hε
    obtain ⟨δ, hδ, hu_inv⟩ := exists_dist_lt_of_continuousOn_injOn hu_cont hu_inj ht hη
    refine ⟨δ, hδ, fun θ' hθ' hdist ↦ ?_⟩
    obtain ⟨s, hs, rfl⟩ := mem_curveSection_iff.mp hθ'
    rw [hJ s hs, hJ t ht]
    exact hS_close s hs (by rw [Real.dist_eq]; exact hu_inv s hs hdist)
  have hf_cont : IsFContinuousOn (curveSection u a b) f := by
    rw [isFContinuousOn_iff]
    intro θ hθ
    obtain ⟨t, ht, rfl⟩ := mem_curveSection_iff.mp hθ
    exact (hf_deriv t ht).isFContinuousAt_of_injOn (hJ_cont (u t) hθ) hJ_inj hθ
  exact fIntegral_fDerivCurve_eq_sub hab hu_cont hS_mono hS_cont hJ hf_cont
    (fun t ht ↦ hf_deriv t (Ioo_subset_Icc_self ht)) hh_cont

/-- Second Fundamental Theorem of $F^\alpha$-calculus specialized to `riseFunction` and
`staircaseFunction` for an injective continuous parameterization `u`. -/
theorem fIntegral_fDerivCurve_staircase_eq_sub {u : ℝ → EuclideanSpace ℝ (Fin n)}
    {f h : EuclideanSpace ℝ (Fin n) → ℝ} {α p₀ a b : ℝ} (hab : a ≤ b)
    (hu_cont : ContinuousOn u (Icc a b)) (hu_inj : Function.Injective u)
    (hS_mono : StrictMonoOn (riseFunction u α p₀) (Icc a b))
    (hS_cont : ContinuousOn (riseFunction u α p₀) (Icc a b))
    (hf_deriv : ∀ t ∈ Icc a b,
      HasFDerivCurveAt (curveSection u a b) (staircaseFunction u α p₀) f (u t) (h (u t)))
    (hh_cont : IsFContinuousOn (curveSection u a b) h) :
    fIntegral u (riseFunction u α p₀) h a b = f (u b) - f (u a) :=
  fIntegral_fDerivCurve_eq_sub_of_hasFDerivCurveAt hab hu_cont hS_mono hS_cont
    (fun s _ ↦ staircaseFunction_apply_param hu_inj α p₀ s) hf_deriv hh_cont

end FTC2

end PaperLib.FractalCurveCalculus
