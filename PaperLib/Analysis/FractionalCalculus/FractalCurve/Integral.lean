module

public import PaperLib.Analysis.BoundedVariation.Polygonal.Basic

/-!
# Fractal Curve Limits, Continuity, and Darboux $\mathfrak{F}^\alpha$-Integration

Intrinsic limit, continuity, and Darboux-Stieltjes integration theory for functions on a
parameterized fractal curve $u : \mathbb{R} \to \mathbb{R}^n$ with respect to an abstract rise
function $S : \mathbb{R} \to \mathbb{R}$.

## Main declarations

- `PaperLib.FractalCurveCalculus.HasFLimitAt`, `PaperLib.FractalCurveCalculus.fLimit`,
  `PaperLib.FractalCurveCalculus.HasPuncturedFLimitAt`,
  `PaperLib.FractalCurveCalculus.puncturedFLimit`,
  `PaperLib.FractalCurveCalculus.IsFContinuousAt`,
  `PaperLib.FractalCurveCalculus.IsFContinuousOn`: fractal limits, punctured fractal limits, and
  $\mathfrak{F}$-continuity with equivalences to `Filter.Tendsto`, `ContinuousWithinAt`, and
  `ContinuousOn`.
- `PaperLib.FractalCurveCalculus.curveSection`, `PaperLib.FractalCurveCalculus.upperCurveBound`,
  `PaperLib.FractalCurveCalculus.lowerCurveBound`, `PaperLib.FractalCurveCalculus.upperFSum`,
  `PaperLib.FractalCurveCalculus.lowerFSum`: curve sections $u([t_1, t_2])$, section extrema, and
  Darboux $\mathfrak{F}^\alpha$-sums over `IntervalSubdivision a b`.
- `PaperLib.FractalCurveCalculus.IsRefinement`,
  `PaperLib.FractalCurveCalculus.exists_common_refinement`,
  `PaperLib.FractalCurveCalculus.joinSubdivision`,
  `PaperLib.FractalCurveCalculus.lowerFSum_le_of_isRefinement`,
  `PaperLib.FractalCurveCalculus.upperFSum_le_of_isRefinement`,
  `PaperLib.FractalCurveCalculus.lowerFSum_le_upperFSum_any`: refinement, common refinements,
  adjacent joining, and refinement monotonicity of Darboux sums.
- `PaperLib.FractalCurveCalculus.lowerFIntegral`, `PaperLib.FractalCurveCalculus.upperFIntegral`,
  `PaperLib.FractalCurveCalculus.IsFIntegrableOn`, `PaperLib.FractalCurveCalculus.fIntegral`,
  `PaperLib.FractalCurveCalculus.isFIntegrableOn_of_forall_pos_exists_subdivision`,
  `PaperLib.FractalCurveCalculus.isFIntegrableOn_subinterval`,
  `PaperLib.FractalCurveCalculus.fIntegral_add_adjacent`,
  `PaperLib.FractalCurveCalculus.isFIntegrableOn_of_isFContinuousOn`: Darboux
  $\mathfrak{F}^\alpha$-integrals, $\mathfrak{F}^\alpha$-integrability, the Darboux
  $\varepsilon$-criterion, subinterval restriction, interval additivity, and integrability of
  $\mathfrak{F}$-continuous functions.
-/

public section

open Filter Set
open scoped Topology

namespace PaperLib.FractalCurveCalculus

/-! ### Fractal limits and $\mathfrak{F}$-continuity -/

section Limits
variable {X E : Type*} [SeminormedAddCommGroup X] [SeminormedAddCommGroup E]

/-- `HasFLimitAt F f θ l` states that `l` is the fractal limit of `f` at `θ` through `F`. -/
def HasFLimitAt (F : Set X) (f : X → E) (θ : X) (l : E) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ θ' ∈ F, ‖θ' - θ‖ < δ → ‖f θ' - l‖ < ε

theorem hasFLimitAt_def (F : Set X) (f : X → E) (θ : X) (l : E) :
    HasFLimitAt F f θ l = (∀ ε > 0, ∃ δ > 0, ∀ θ' ∈ F, ‖θ' - θ‖ < δ → ‖f θ' - l‖ < ε) := by rfl

theorem hasFLimitAt_iff {F : Set X} {f : X → E} {θ : X} {l : E} :
    HasFLimitAt F f θ l ↔
      ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ θ' ∈ F, ‖θ' - θ‖ < δ → ‖f θ' - l‖ < ε := by rfl

/-- Equivalence between `HasFLimitAt F f θ l` and `Filter.Tendsto f (𝓝[F] θ) (𝓝 l)`. -/
theorem hasFLimitAt_iff_tendsto_nhdsWithin {F : Set X} {f : X → E} {θ : X} {l : E} :
    HasFLimitAt F f θ l ↔ Tendsto f (𝓝[F] θ) (𝓝 l) := by
  rw [Metric.tendsto_nhdsWithin_nhds, hasFLimitAt_iff]; simp only [dist_eq_norm, gt_iff_lt]

/-- The fractal limit of `f` at `θ` through `F`, defined via `Filter.limUnder (𝓝[F] θ) f`. -/
noncomputable def fLimit [Nonempty E] (F : Set X) (f : X → E) (θ : X) : E :=
  Filter.limUnder (𝓝[F] θ) f

theorem fLimit_def [Nonempty E] (F : Set X) (f : X → E) (θ : X) :
    fLimit F f θ = Filter.limUnder (𝓝[F] θ) f := by rfl

/-- Constant functions have their constant value as a fractal limit at every point. -/
theorem hasFLimitAt_const (F : Set X) (c : E) (θ : X) : HasFLimitAt F (fun _ ↦ c) θ c :=
  hasFLimitAt_iff_tendsto_nhdsWithin.mpr tendsto_const_nhds

/-- `HasPuncturedFLimitAt F f θ l` states that `l` is the punctured fractal limit of `f` at `θ`
through `F \ {θ}`. -/
def HasPuncturedFLimitAt (F : Set X) (f : X → E) (θ : X) (l : E) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ θ' ∈ F, θ' ≠ θ → ‖θ' - θ‖ < δ → ‖f θ' - l‖ < ε

theorem hasPuncturedFLimitAt_def (F : Set X) (f : X → E) (θ : X) (l : E) :
    HasPuncturedFLimitAt F f θ l =
      (∀ ε > 0, ∃ δ > 0, ∀ θ' ∈ F, θ' ≠ θ → ‖θ' - θ‖ < δ → ‖f θ' - l‖ < ε) := by rfl

theorem hasPuncturedFLimitAt_iff {F : Set X} {f : X → E} {θ : X} {l : E} :
    HasPuncturedFLimitAt F f θ l ↔
      ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ θ' ∈ F, θ' ≠ θ → ‖θ' - θ‖ < δ → ‖f θ' - l‖ < ε := by rfl

/-- Equivalence between `HasPuncturedFLimitAt F f θ l` and `Tendsto f (𝓝[F \ {θ}] θ) (𝓝 l)`. -/
theorem hasPuncturedFLimitAt_iff_tendsto_nhdsWithin {F : Set X} {f : X → E} {θ : X} {l : E} :
    HasPuncturedFLimitAt F f θ l ↔ Tendsto f (𝓝[F \ {θ}] θ) (𝓝 l) := by
  rw [Metric.tendsto_nhdsWithin_nhds, hasPuncturedFLimitAt_iff]
  simp only [Set.mem_sdiff, Set.mem_singleton_iff, dist_eq_norm, gt_iff_lt, and_imp]

/-- The punctured fractal limit of `f` at `θ` through `F \ {θ}`. -/
noncomputable def puncturedFLimit [Nonempty E] (F : Set X) (f : X → E) (θ : X) : E :=
  Filter.limUnder (𝓝[F \ {θ}] θ) f

theorem puncturedFLimit_def [Nonempty E] (F : Set X) (f : X → E) (θ : X) :
    puncturedFLimit F f θ = Filter.limUnder (𝓝[F \ {θ}] θ) f := by rfl

/-- A fractal limit at `θ` implies the same punctured fractal limit at `θ`. -/
theorem HasFLimitAt.hasPuncturedFLimitAt {F : Set X} {f : X → E} {θ : X} {l : E}
    (h : HasFLimitAt F f θ l) : HasPuncturedFLimitAt F f θ l := fun ε hε ↦ by
  obtain ⟨δ, hδ, hlt⟩ := h ε hε; exact ⟨δ, hδ, fun θ' hθ' _ hdist ↦ hlt θ' hθ' hdist⟩

/-- Constant functions have their constant value as a punctured fractal limit at every point. -/
theorem hasPuncturedFLimitAt_const (F : Set X) (c : E) (θ : X) :
    HasPuncturedFLimitAt F (fun _ ↦ c) θ c :=
  hasPuncturedFLimitAt_iff_tendsto_nhdsWithin.mpr tendsto_const_nhds

/-- `IsFContinuousAt F f θ` states that `f` is $\mathfrak{F}$-continuous at `θ` along `F`. -/
def IsFContinuousAt (F : Set X) (f : X → E) (θ : X) : Prop := HasFLimitAt F f θ (f θ)

theorem isFContinuousAt_def (F : Set X) (f : X → E) (θ : X) :
    IsFContinuousAt F f θ = HasFLimitAt F f θ (f θ) := by rfl

theorem isFContinuousAt_iff {F : Set X} {f : X → E} {θ : X} :
    IsFContinuousAt F f θ ↔ HasFLimitAt F f θ (f θ) := by rfl

/-- Equivalence between `IsFContinuousAt F f θ` and `ContinuousWithinAt f F θ`. -/
theorem isFContinuousAt_iff_continuousWithinAt {F : Set X} {f : X → E} {θ : X} :
    IsFContinuousAt F f θ ↔ ContinuousWithinAt f F θ := hasFLimitAt_iff_tendsto_nhdsWithin

/-- Constant functions are $\mathfrak{F}$-continuous at every point. -/
theorem isFContinuousAt_const (F : Set X) (c : E) (θ : X) : IsFContinuousAt F (fun _ ↦ c) θ :=
  hasFLimitAt_const F c θ

/-- `IsFContinuousOn F f` states that `f` is $\mathfrak{F}$-continuous at every point of `F`. -/
def IsFContinuousOn (F : Set X) (f : X → E) : Prop := ∀ θ ∈ F, IsFContinuousAt F f θ

theorem isFContinuousOn_def (F : Set X) (f : X → E) :
    IsFContinuousOn F f = (∀ θ ∈ F, IsFContinuousAt F f θ) := by rfl

theorem isFContinuousOn_iff {F : Set X} {f : X → E} :
    IsFContinuousOn F f ↔ ∀ θ ∈ F, IsFContinuousAt F f θ := by rfl

/-- Equivalence between `IsFContinuousOn F f` and `ContinuousOn f F`. -/
theorem isFContinuousOn_iff_continuousOn {F : Set X} {f : X → E} :
    IsFContinuousOn F f ↔ ContinuousOn f F :=
  forall₂_congr fun _ _ ↦ isFContinuousAt_iff_continuousWithinAt

/-- Constant functions are $\mathfrak{F}$-continuous on every set. -/
theorem isFContinuousOn_const (F : Set X) (c : E) : IsFContinuousOn F (fun _ ↦ c) :=
  fun θ _ ↦ isFContinuousAt_const F c θ
end Limits

section LimitsNormed
variable {X E : Type*} [SeminormedAddCommGroup X] [NormedAddCommGroup E]

/-- When `𝓝[F] θ` is nontrivial, `HasFLimitAt F f θ l` identifies `fLimit F f θ = l`. -/
theorem HasFLimitAt.fLimit_eq {F : Set X} {f : X → E} {θ : X} {l : E} [(𝓝[F] θ).NeBot]
    (h : HasFLimitAt F f θ l) : fLimit F f θ = l :=
  (hasFLimitAt_iff_tendsto_nhdsWithin.mp h).limUnder_eq

/-- Uniqueness of fractal limits when `𝓝[F] θ` is nontrivial. -/
theorem HasFLimitAt.unique {F : Set X} {f : X → E} {θ : X} {l₁ l₂ : E} [(𝓝[F] θ).NeBot]
    (h₁ : HasFLimitAt F f θ l₁) (h₂ : HasFLimitAt F f θ l₂) : l₁ = l₂ :=
  tendsto_nhds_unique (hasFLimitAt_iff_tendsto_nhdsWithin.mp h₁)
    (hasFLimitAt_iff_tendsto_nhdsWithin.mp h₂)

/-- Non-tautology witness: when `θ ∈ F` and `c ≠ l`, the constant `c` does not tend to `l`. -/
theorem not_hasFLimitAt_const_of_ne {F : Set X} {θ : X} {c l : E} (hθ : θ ∈ F) (hne : c ≠ l) :
    ¬ HasFLimitAt F (fun _ ↦ c) θ l := by
  have : (𝓝[F] θ).NeBot := nhdsWithin_neBot_of_mem hθ
  exact fun h ↦ hne ((hasFLimitAt_const F c θ).unique h)

/-- When `𝓝[F \ {θ}] θ` is nontrivial, `HasPuncturedFLimitAt F f θ l` gives
`puncturedFLimit F f θ = l`. -/
theorem HasPuncturedFLimitAt.puncturedFLimit_eq {F : Set X} {f : X → E} {θ : X} {l : E}
    [(𝓝[F \ {θ}] θ).NeBot] (h : HasPuncturedFLimitAt F f θ l) : puncturedFLimit F f θ = l :=
  (hasPuncturedFLimitAt_iff_tendsto_nhdsWithin.mp h).limUnder_eq

/-- Uniqueness of punctured fractal limits when `𝓝[F \ {θ}] θ` is nontrivial. -/
theorem HasPuncturedFLimitAt.unique {F : Set X} {f : X → E} {θ : X} {l₁ l₂ : E}
    [(𝓝[F \ {θ}] θ).NeBot]
    (h₁ : HasPuncturedFLimitAt F f θ l₁) (h₂ : HasPuncturedFLimitAt F f θ l₂) : l₁ = l₂ :=
  tendsto_nhds_unique (hasPuncturedFLimitAt_iff_tendsto_nhdsWithin.mp h₁)
    (hasPuncturedFLimitAt_iff_tendsto_nhdsWithin.mp h₂)

/-- Non-tautology witness: at an accumulation point `θ` of `F` with `c ≠ l`, the constant `c`
does not have punctured fractal limit `l`. -/
theorem not_hasPuncturedFLimitAt_const_of_ne {F : Set X} {θ : X} {c l : E}
    [(𝓝[F \ {θ}] θ).NeBot] (hne : c ≠ l) : ¬ HasPuncturedFLimitAt F (fun _ ↦ c) θ l :=
  fun h ↦ hne ((hasPuncturedFLimitAt_const F c θ).unique h)

/-- Non-tautology witness: at an accumulation point `θ` of `F`, the singleton indicator of `{θ}`
with height `c ≠ 0` is not $\mathfrak{F}$-continuous at `θ`. -/
theorem not_isFContinuousAt_indicator_of_ne {F : Set X} {θ : X} {c : E}
    [(𝓝[F \ {θ}] θ).NeBot] (hc : c ≠ 0) :
    ¬ IsFContinuousAt F (Set.indicator {θ} fun _ ↦ c) θ := fun hcont ↦ by
  have hpunc : HasPuncturedFLimitAt F (Set.indicator {θ} fun _ ↦ c) θ c := by
    have hval : Set.indicator {θ} (fun _ ↦ c) θ = c := Set.indicator_of_mem (Set.mem_singleton θ) _
    simpa only [hval] using (isFContinuousAt_iff.mp hcont).hasPuncturedFLimitAt
  exact not_hasPuncturedFLimitAt_const_of_ne hc.symm fun ε hε ↦ by
    obtain ⟨δ, hδ, hlt⟩ := hpunc ε hε
    refine ⟨δ, hδ, fun θ' hθ' hne hdist ↦ ?_⟩
    have hind : Set.indicator {θ} (fun _ ↦ c) θ' = 0 :=
      Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr hne) _
    simpa only [hind] using hlt θ' hθ' hne hdist

/-- Non-tautology witness: when `θ ∈ F` is an accumulation point of `F` and `c ≠ 0`, the singleton
indicator of `{θ}` with height `c` is not $\mathfrak{F}$-continuous on `F`. -/
theorem not_isFContinuousOn_indicator_of_ne {F : Set X} {θ : X} {c : E}
    (hθ : θ ∈ F) [(𝓝[F \ {θ}] θ).NeBot] (hc : c ≠ 0) :
    ¬ IsFContinuousOn F (Set.indicator {θ} fun _ ↦ c) :=
  fun hcont ↦ not_isFContinuousAt_indicator_of_ne hc (hcont θ hθ)
end LimitsNormed

/-! ### Curve sections and Darboux $\mathfrak{F}^\alpha$-sums -/

section CurveSections
variable {n : ℕ}

/-- The curve section $C(a, b) = u([a, b]) \subset \mathbb{R}^n$ traced by `u` over `[a, b]`. -/
def curveSection (u : ℝ → EuclideanSpace ℝ (Fin n)) (a b : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  u '' Set.Icc a b

theorem curveSection_def (u : ℝ → EuclideanSpace ℝ (Fin n)) (a b : ℝ) :
    curveSection u a b = u '' Set.Icc a b := by rfl

@[grind =] theorem mem_curveSection_iff {u : ℝ → EuclideanSpace ℝ (Fin n)} {a b : ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} : θ ∈ curveSection u a b ↔ ∃ t ∈ Set.Icc a b, u t = θ := by rfl

/-- When `a ≤ b`, the curve section `curveSection u a b` is nonempty. -/
theorem curveSection_nonempty (u : ℝ → EuclideanSpace ℝ (Fin n)) {a b : ℝ} (hab : a ≤ b) :
    (curveSection u a b).Nonempty := (Set.nonempty_Icc.mpr hab).image u

/-- Monotonicity of `curveSection` under closed-interval inclusion. -/
theorem curveSection_subset_of_Icc_subset (u : ℝ → EuclideanSpace ℝ (Fin n))
    {a₁ b₁ a₂ b₂ : ℝ} (h : Set.Icc a₁ b₁ ⊆ Set.Icc a₂ b₂) :
    curveSection u a₁ b₁ ⊆ curveSection u a₂ b₂ := Set.image_mono h

/-- The upper bound $M[f, C(t_1, t_2)] = \sup_{\theta \in C(t_1, t_2)} f(\theta)$. -/
noncomputable def upperCurveBound (u : ℝ → EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (t₁ t₂ : ℝ) : ℝ := sSup (f '' curveSection u t₁ t₂)

theorem upperCurveBound_def (u : ℝ → EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (t₁ t₂ : ℝ) :
    upperCurveBound u f t₁ t₂ = sSup (f '' curveSection u t₁ t₂) := by rfl

/-- The lower bound $m[f, C(t_1, t_2)] = \inf_{\theta \in C(t_1, t_2)} f(\theta)$. -/
noncomputable def lowerCurveBound (u : ℝ → EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (t₁ t₂ : ℝ) : ℝ := sInf (f '' curveSection u t₁ t₂)

theorem lowerCurveBound_def (u : ℝ → EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (t₁ t₂ : ℝ) :
    lowerCurveBound u f t₁ t₂ = sInf (f '' curveSection u t₁ t₂) := by rfl

/-- The upper Darboux $\mathfrak{F}^\alpha$-sum of `f` along `(u, S)` over `P`. -/
noncomputable def upperFSum (u : ℝ → EuclideanSpace ℝ (Fin n)) (S : ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) {a b : ℝ} (P : IntervalSubdivision a b) : ℝ :=
  ∑ i : Fin P.n,
    upperCurveBound u f (P.pts i.castSucc) (P.pts i.succ) *
      (S (P.pts i.succ) - S (P.pts i.castSucc))

theorem upperFSum_def (u : ℝ → EuclideanSpace ℝ (Fin n)) (S : ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) {a b : ℝ} (P : IntervalSubdivision a b) :
    upperFSum u S f P = ∑ i : Fin P.n,
      upperCurveBound u f (P.pts i.castSucc) (P.pts i.succ) *
        (S (P.pts i.succ) - S (P.pts i.castSucc)) := by rfl

/-- The lower Darboux $\mathfrak{F}^\alpha$-sum of `f` along `(u, S)` over `P`. -/
noncomputable def lowerFSum (u : ℝ → EuclideanSpace ℝ (Fin n)) (S : ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) {a b : ℝ} (P : IntervalSubdivision a b) : ℝ :=
  ∑ i : Fin P.n,
    lowerCurveBound u f (P.pts i.castSucc) (P.pts i.succ) *
      (S (P.pts i.succ) - S (P.pts i.castSucc))

theorem lowerFSum_def (u : ℝ → EuclideanSpace ℝ (Fin n)) (S : ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) {a b : ℝ} (P : IntervalSubdivision a b) :
    lowerFSum u S f P = ∑ i : Fin P.n,
      lowerCurveBound u f (P.pts i.castSucc) (P.pts i.succ) *
        (S (P.pts i.succ) - S (P.pts i.castSucc)) := by rfl

private lemma sub_nonneg_of_monotoneOn {a b : ℝ} {S : ℝ → ℝ} (hS : MonotoneOn S (Set.Icc a b))
    (P : IntervalSubdivision a b) (i : Fin P.n) : 0 ≤ S (P.pts i.succ) - S (P.pts i.castSucc) :=
  sub_nonneg.mpr (hS (P.pts_mem_Icc i.castSucc) (P.pts_mem_Icc i.succ) (P.pts_castSucc_le_succ i))

private lemma cell_Icc_subset {a b : ℝ} (P : IntervalSubdivision a b) (i : Fin P.n) :
    Set.Icc (P.pts i.castSucc) (P.pts i.succ) ⊆ Set.Icc a b :=
  Set.Icc_subset_Icc (P.pts_mem_Icc i.castSucc).1 (P.pts_mem_Icc i.succ).2

section Bounds
variable {u : ℝ → EuclideanSpace ℝ (Fin n)} {S : ℝ → ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}

/-- Every value of `f` on `curveSection u t₁ t₂` is at most `upperCurveBound u f t₁ t₂`. -/
theorem le_upperCurveBound {t₁ t₂ : ℝ} (hbdd : BddAbove (f '' curveSection u t₁ t₂))
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ curveSection u t₁ t₂) :
    f θ ≤ upperCurveBound u f t₁ t₂ := le_csSup hbdd (Set.mem_image_of_mem f hθ)

/-- If `t₁ ≤ t₂` and `f ≤ M` on `curveSection u t₁ t₂`, then `upperCurveBound u f t₁ t₂ ≤ M`. -/
theorem upperCurveBound_le {t₁ t₂ M : ℝ} (ht : t₁ ≤ t₂)
    (hM : ∀ θ ∈ curveSection u t₁ t₂, f θ ≤ M) : upperCurveBound u f t₁ t₂ ≤ M :=
  csSup_le ((curveSection_nonempty u ht).image f) (by rintro _ ⟨θ, hθ, rfl⟩; exact hM θ hθ)

/-- Monotonicity of `upperCurveBound` under subinterval inclusion when bounded above. -/
theorem upperCurveBound_mono {s₁ s₂ t₁ t₂ : ℝ} (hs : s₁ ≤ s₂)
    (hsub : Set.Icc s₁ s₂ ⊆ Set.Icc t₁ t₂) (hbdd : BddAbove (f '' curveSection u t₁ t₂)) :
    upperCurveBound u f s₁ s₂ ≤ upperCurveBound u f t₁ t₂ :=
  csSup_le_csSup hbdd ((curveSection_nonempty u hs).image f)
    (Set.image_mono (curveSection_subset_of_Icc_subset u hsub))

/-- `lowerCurveBound u f t₁ t₂` is at most every value of `f` on `curveSection u t₁ t₂`. -/
theorem lowerCurveBound_le {t₁ t₂ : ℝ} (hbdd : BddBelow (f '' curveSection u t₁ t₂))
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ curveSection u t₁ t₂) :
    lowerCurveBound u f t₁ t₂ ≤ f θ := csInf_le hbdd (Set.mem_image_of_mem f hθ)

/-- If `t₁ ≤ t₂` and `m ≤ f` on `curveSection u t₁ t₂`, then `m ≤ lowerCurveBound u f t₁ t₂`. -/
theorem le_lowerCurveBound {t₁ t₂ m : ℝ} (ht : t₁ ≤ t₂)
    (hm : ∀ θ ∈ curveSection u t₁ t₂, m ≤ f θ) : m ≤ lowerCurveBound u f t₁ t₂ :=
  le_csInf ((curveSection_nonempty u ht).image f) (by rintro _ ⟨θ, hθ, rfl⟩; exact hm θ hθ)

/-- Antitonicity of `lowerCurveBound` under subinterval inclusion when bounded below. -/
theorem lowerCurveBound_anti {s₁ s₂ t₁ t₂ : ℝ} (hs : s₁ ≤ s₂)
    (hsub : Set.Icc s₁ s₂ ⊆ Set.Icc t₁ t₂) (hbdd : BddBelow (f '' curveSection u t₁ t₂)) :
    lowerCurveBound u f t₁ t₂ ≤ lowerCurveBound u f s₁ s₂ :=
  csInf_le_csInf hbdd ((curveSection_nonempty u hs).image f)
    (Set.image_mono (curveSection_subset_of_Icc_subset u hsub))

/-- On `[t₁, t₂]` (`t₁ ≤ t₂`), `lowerCurveBound u f t₁ t₂ ≤ upperCurveBound u f t₁ t₂`. -/
theorem lowerCurveBound_le_upperCurveBound {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂)
    (hlo : BddBelow (f '' curveSection u t₁ t₂)) (hhi : BddAbove (f '' curveSection u t₁ t₂)) :
    lowerCurveBound u f t₁ t₂ ≤ upperCurveBound u f t₁ t₂ := by
  obtain ⟨θ, hθ⟩ := curveSection_nonempty u ht
  exact (lowerCurveBound_le hlo hθ).trans (le_upperCurveBound hhi hθ)

/-- For monotone `S` and bounded `f`, `lowerFSum u S f P ≤ upperFSum u S f P`. -/
theorem lowerFSum_le_upperFSum {a b : ℝ} (hS : MonotoneOn S (Set.Icc a b))
    (hlo : BddBelow (f '' curveSection u a b)) (hhi : BddAbove (f '' curveSection u a b))
    (P : IntervalSubdivision a b) : lowerFSum u S f P ≤ upperFSum u S f P := by
  rw [lowerFSum_def, upperFSum_def]
  refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sub_nonneg_of_monotoneOn hS P i)
  have hsub := Set.image_mono (f := f) (curveSection_subset_of_Icc_subset u (cell_Icc_subset P i))
  exact lowerCurveBound_le_upperCurveBound (P.pts_castSucc_le_succ i)
    (hlo.mono hsub) (hhi.mono hsub)

/-- Lower bound on `lowerFSum` from a uniform lower bound `m ≤ f` on `curveSection u a b`. -/
theorem mul_sub_le_lowerFSum {a b m : ℝ} (hS : MonotoneOn S (Set.Icc a b))
    (hm : ∀ θ ∈ curveSection u a b, m ≤ f θ) (P : IntervalSubdivision a b) :
    m * (S b - S a) ≤ lowerFSum u S f P := by
  rw [← Order.sum_sub_apply_of_endpoints S P.pts_zero P.pts_last, Finset.mul_sum, lowerFSum_def]
  refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sub_nonneg_of_monotoneOn hS P i)
  exact le_lowerCurveBound (P.pts_castSucc_le_succ i) fun θ hθ ↦
    hm θ (curveSection_subset_of_Icc_subset u (cell_Icc_subset P i) hθ)

/-- Upper bound on `upperFSum` from a uniform upper bound `f ≤ M` on `curveSection u a b`. -/
theorem upperFSum_le_mul_sub {a b M : ℝ} (hS : MonotoneOn S (Set.Icc a b))
    (hM : ∀ θ ∈ curveSection u a b, f θ ≤ M) (P : IntervalSubdivision a b) :
    upperFSum u S f P ≤ M * (S b - S a) := by
  rw [← Order.sum_sub_apply_of_endpoints S P.pts_zero P.pts_last, Finset.mul_sum, upperFSum_def]
  refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sub_nonneg_of_monotoneOn hS P i)
  exact upperCurveBound_le (P.pts_castSucc_le_succ i) fun θ hθ ↦
    hM θ (curveSection_subset_of_Icc_subset u (cell_Icc_subset P i) hθ)
end Bounds

/-- The upper curve bound of a constant `c` on a nonempty interval `[t₁, t₂]` equals `c`. -/
theorem upperCurveBound_const (u : ℝ → EuclideanSpace ℝ (Fin n)) (c : ℝ) {t₁ t₂ : ℝ}
    (ht : t₁ ≤ t₂) : upperCurveBound u (fun _ ↦ c) t₁ t₂ = c := by
  obtain ⟨θ, hθ⟩ := curveSection_nonempty u ht
  exact le_antisymm (upperCurveBound_le ht fun _ _ ↦ le_rfl)
    (le_upperCurveBound ⟨c, by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩ hθ)

/-- The lower curve bound of a constant `c` on a nonempty interval `[t₁, t₂]` equals `c`. -/
theorem lowerCurveBound_const (u : ℝ → EuclideanSpace ℝ (Fin n)) (c : ℝ) {t₁ t₂ : ℝ}
    (ht : t₁ ≤ t₂) : lowerCurveBound u (fun _ ↦ c) t₁ t₂ = c := by
  obtain ⟨θ, hθ⟩ := curveSection_nonempty u ht
  exact le_antisymm (lowerCurveBound_le ⟨c, by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩ hθ)
    (le_lowerCurveBound ht fun _ _ ↦ le_rfl)

/-- The upper Darboux $\mathfrak{F}^\alpha$-sum of a constant `c` equals `c * (S b - S a)`. -/
theorem upperFSum_const (u : ℝ → EuclideanSpace ℝ (Fin n)) (S : ℝ → ℝ) (c : ℝ) {a b : ℝ}
    (P : IntervalSubdivision a b) : upperFSum u S (fun _ ↦ c) P = c * (S b - S a) := by
  rw [upperFSum_def, Finset.sum_congr rfl fun i _ ↦ by
      rw [upperCurveBound_const u c (P.pts_castSucc_le_succ i)],
    ← Finset.mul_sum, Order.sum_sub_apply_of_endpoints S P.pts_zero P.pts_last]

/-- The lower Darboux $\mathfrak{F}^\alpha$-sum of a constant `c` equals `c * (S b - S a)`. -/
theorem lowerFSum_const (u : ℝ → EuclideanSpace ℝ (Fin n)) (S : ℝ → ℝ) (c : ℝ) {a b : ℝ}
    (P : IntervalSubdivision a b) : lowerFSum u S (fun _ ↦ c) P = c * (S b - S a) := by
  rw [lowerFSum_def, Finset.sum_congr rfl fun i _ ↦ by
      rw [lowerCurveBound_const u c (P.pts_castSucc_le_succ i)],
    ← Finset.mul_sum, Order.sum_sub_apply_of_endpoints S P.pts_zero P.pts_last]
end CurveSections

/-! ### Subdivision refinement and adjacent joining -/

section Refinement

/-- A subdivision `Q` refines `P` when every node of `P` occurs among the nodes of `Q`. -/
def IsRefinement {a b : ℝ} (P Q : IntervalSubdivision a b) : Prop :=
  Set.range P.pts ⊆ Set.range Q.pts

theorem isRefinement_def {a b : ℝ} (P Q : IntervalSubdivision a b) :
    IsRefinement P Q = (Set.range P.pts ⊆ Set.range Q.pts) := by rfl

@[simp, grind =] theorem isRefinement_iff {a b : ℝ} {P Q : IntervalSubdivision a b} :
    IsRefinement P Q ↔ Set.range P.pts ⊆ Set.range Q.pts := by rfl

/-- Every subdivision refines itself. -/
theorem isRefinement_refl {a b : ℝ} (P : IntervalSubdivision a b) : IsRefinement P P :=
  Set.Subset.rfl

/-- Refinement of subdivisions is transitive. -/
theorem isRefinement_trans {a b : ℝ} {P Q R : IntervalSubdivision a b}
    (hPQ : IsRefinement P Q) (hQR : IsRefinement Q R) : IsRefinement P R := hPQ.trans hQR

/-- Non-vacuity witness: the 2-cell uniform subdivision of `[0, 1]` refines the 1-cell one. -/
theorem exists_isRefinement_unitInterval :
    ∃ P Q : IntervalSubdivision (0 : ℝ) 1, IsRefinement P Q := by
  let P := IntervalSubdivision.uniform (by norm_num : (0 : ℝ) ≤ 1) 1 one_pos
  let Q := IntervalSubdivision.uniform (by norm_num : (0 : ℝ) ≤ 1) 2 two_pos
  refine ⟨P, Q, ?_⟩
  rintro _ ⟨i, rfl⟩
  have hi : i.val = 0 ∨ i.val = 1 := by have := i.isLt; have : P.n = 1 := rfl; omega
  rcases hi with h0 | h1
  · exact ⟨0, by rw [(Fin.ext h0 : i = 0), Q.pts_zero, P.pts_zero]⟩
  · exact ⟨Fin.last Q.n, by
      rw [(Fin.ext (by rw [Fin.val_last]; exact h1) : i = Fin.last P.n), Q.pts_last, P.pts_last]⟩

/-- Non-tautology witness: the 1-cell uniform subdivision of `[0, 1]` does not refine the 2-cell
one. -/
theorem exists_not_isRefinement_unitInterval :
    ∃ P Q : IntervalSubdivision (0 : ℝ) 1, ¬ IsRefinement P Q := by
  let P := IntervalSubdivision.uniform (by norm_num : (0 : ℝ) ≤ 1) 2 two_pos
  let Q := IntervalSubdivision.uniform (by norm_num : (0 : ℝ) ≤ 1) 1 one_pos
  refine ⟨P, Q, fun href ↦ ?_⟩
  have hmid : P.pts 1 = 1 / 2 := by
    rw [show P.pts 1 = 0 + ((1 : Fin 3) : ℝ) * ((1 - 0) / (2 : ℝ)) from rfl]; norm_num
  obtain ⟨j, hj⟩ := href ⟨1, rfl⟩; rw [hmid] at hj
  have hjv : j.val = 0 ∨ j.val = 1 := by have := j.isLt; have : Q.n = 1 := rfl; omega
  rcases hjv with h0 | h1
  · rw [(Fin.ext h0 : j = 0), Q.pts_zero] at hj; norm_num at hj
  · rw [(Fin.ext (by rw [Fin.val_last]; exact h1) : j = Fin.last Q.n), Q.pts_last] at hj
    norm_num at hj

private lemma exists_subdivision_containing_finset {x y : ℝ} (hxy : x ≤ y) (F : Finset ℝ) :
    ∃ Q : IntervalSubdivision x y, ∀ p ∈ F, p ∈ Set.Icc x y → p ∈ Set.range Q.pts := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact ⟨IntervalSubdivision.uniform le_rfl 1 one_pos,
      fun p _ hp ↦ ⟨0, by simp [le_antisymm hp.2 hp.1]⟩⟩
  · obtain ⟨N, s, hN, hs, hrange, _⟩ :=
      Order.exists_strictIntervalSubdivision_disjoint_finset hlt F
    exact ⟨IntervalSubdivision.ofIsIntervalSubdivision hN hs.isIntervalSubdivision, hrange⟩

/-- Any two subdivisions `P` and `Q` of `[a, b]` admit a common refinement `R`. -/
theorem exists_common_refinement {a b : ℝ} (P Q : IntervalSubdivision a b) :
    ∃ R : IntervalSubdivision a b, IsRefinement P R ∧ IsRefinement Q R := by
  classical
  obtain ⟨R, hR⟩ := exists_subdivision_containing_finset P.hab
    (Finset.univ.image P.pts ∪ Finset.univ.image Q.pts)
  exact ⟨R,
    by rintro _ ⟨i, rfl⟩; exact hR _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ i))) (P.pts_mem_Icc i),
    by rintro _ ⟨j, rfl⟩; exact hR _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ j))) (Q.pts_mem_Icc j)⟩

private lemma exists_refine_index_map {a b : ℝ} {P Q : IntervalSubdivision a b}
    (href : IsRefinement P Q) :
    ∃ r : Fin (P.n + 1) → Fin (Q.n + 1),
      Monotone r ∧ r 0 = 0 ∧ r (Fin.last P.n) = Fin.last Q.n ∧
        ∀ i : Fin (P.n + 1), Q.pts (r i) = P.pts i := by
  classical
  have hne : ∀ i : Fin (P.n + 1),
      (Finset.univ.filter fun j : Fin (Q.n + 1) ↦ Q.pts j = P.pts i).Nonempty := fun i ↦ by
    obtain ⟨j, hj⟩ := href ⟨i, rfl⟩; exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  let r : Fin (P.n + 1) → Fin (Q.n + 1) := fun i ↦
    if i = 0 then 0 else if i = Fin.last P.n then Fin.last Q.n
    else (Finset.univ.filter fun j : Fin (Q.n + 1) ↦ Q.pts j = P.pts i).min' (hne i)
  have hr0 : r 0 = 0 := by simp [r]
  have hrlast : r (Fin.last P.n) = Fin.last Q.n := by
    have h0 : Fin.last P.n ≠ 0 := fun h ↦ by
      have hv := congrArg Fin.val h; simp only [Fin.val_last, Fin.val_zero] at hv
      have := P.hn; omega
    simp only [r, h0, ↓reduceIte]
  have hrpts : ∀ i : Fin (P.n + 1), Q.pts (r i) = P.pts i := fun i ↦ by
    dsimp only [r]; split_ifs with h0 hl
    · rw [h0, Q.pts_zero, P.pts_zero]
    · rw [hl, Q.pts_last, P.pts_last]
    · exact (Finset.mem_filter.mp (Finset.min'_mem _ (hne i))).2
  refine ⟨r, fun i₁ i₂ hij ↦ ?_, hr0, hrlast, hrpts⟩
  by_cases h1 : i₁ = 0
  · rw [h1, hr0]; exact Fin.zero_le _
  · by_cases h2 : i₂ = Fin.last P.n
    · rw [h2, hrlast]; exact Fin.le_last _
    · have h1l : i₁ ≠ Fin.last P.n := fun h ↦ h2 (le_antisymm (Fin.le_last _) (h ▸ hij))
      have h20 : i₂ ≠ 0 := fun h ↦ h1 (le_antisymm (h ▸ hij) (Fin.zero_le _))
      rcases eq_or_lt_of_le (P.monotone hij) with heq | hlt
      · have hset : (Finset.univ.filter fun j : Fin (Q.n + 1) ↦ Q.pts j = P.pts i₁) =
            (Finset.univ.filter fun j : Fin (Q.n + 1) ↦ Q.pts j = P.pts i₂) := by simp only [heq]
        simp only [r, h1, h1l, h20, h2, ↓reduceIte]; exact le_of_eq (by congr 1)
      · by_contra hnot
        have hqle := Q.monotone (le_of_not_ge hnot)
        rw [hrpts i₁, hrpts i₂] at hqle; exact not_lt_of_ge hqle hlt

private lemma finset_univ_eq_biUnion_refineBlocks {M N : ℕ} {r : Fin (N + 1) → Fin (M + 1)}
    (hr0 : r 0 = 0) (hrlast : r (Fin.last N) = Fin.last M) :
    (Finset.univ : Finset (Fin M)) = Finset.univ.biUnion (fun i : Fin N ↦
        Finset.univ.filter fun j : Fin M ↦ r i.castSucc ≤ j.castSucc ∧ j.succ ≤ r i.succ) := by
  classical
  ext j; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
  let S : Finset (Fin (N + 1)) := Finset.univ.filter fun k : Fin (N + 1) ↦ r k ≤ j.castSucc
  have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, hr0 ▸ Fin.zero_le _⟩⟩
  set k := S.max' hS
  have hk_le : r k ≤ j.castSucc := (Finset.mem_filter.mp (S.max'_mem hS)).2
  have hk_lt : k.val < N := by
    by_contra hge
    have hM : Fin.last M ≤ j.castSucc := hrlast ▸ (Fin.ext (by rw [Fin.val_last]; omega) :
      k = Fin.last N) ▸ hk_le
    rw [Fin.le_iff_val_le_val, Fin.val_last, Fin.val_castSucc] at hM; omega
  refine ⟨⟨k.val, hk_lt⟩, hk_le, ?_⟩
  by_contra hnot
  have hsucc_le : r (⟨k.val, hk_lt⟩ : Fin N).succ ≤ j.castSucc := by
    rw [Fin.le_iff_val_le_val, Fin.val_castSucc]; rw [Fin.le_iff_val_le_val, Fin.val_succ] at hnot
    omega
  have hmax : (⟨k.val, hk_lt⟩ : Fin N).succ ≤ k :=
    S.le_max' _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsucc_le⟩)
  rw [Fin.le_iff_val_le_val, Fin.val_succ] at hmax; dsimp only at hmax; omega

private lemma pairwiseDisjoint_refineBlocks {M N : ℕ} {r : Fin (N + 1) → Fin (M + 1)}
    (hrmono : Monotone r) :
    Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin N)) : Set (Fin N))
      (fun i : Fin N ↦
        Finset.univ.filter fun j : Fin M ↦ r i.castSucc ≤ j.castSucc ∧ j.succ ≤ r i.succ) := by
  intro i₁ _ i₂ _ hne
  refine Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦ ?_
  have h₁ := (Finset.mem_filter.mp hj₁).2; have h₂ := (Finset.mem_filter.mp hj₂).2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : i₁.succ ≤ i₂.castSucc := by
      rw [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]; rw [Fin.lt_def] at hlt; omega
    exact not_lt_of_ge (h₁.2.trans ((hrmono hle).trans h₂.1)) j.castSucc_lt_succ
  · have hle : i₂.succ ≤ i₁.castSucc := by
      rw [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]; rw [Fin.lt_def] at hgt; omega
    exact not_lt_of_ge (h₂.2.trans ((hrmono hle).trans h₁.1)) j.castSucc_lt_succ

private lemma sum_refine_le {a b : ℝ} {S : ℝ → ℝ} (g : ℝ → ℝ → ℝ)
    (hS : MonotoneOn S (Set.Icc a b)) {P Q : IntervalSubdivision a b} (href : IsRefinement P Q)
    (hcell : ∀ (i : Fin P.n) (j : Fin Q.n),
      Set.Icc (Q.pts j.castSucc) (Q.pts j.succ) ⊆ Set.Icc (P.pts i.castSucc) (P.pts i.succ) →
        g (P.pts i.castSucc) (P.pts i.succ) ≤ g (Q.pts j.castSucc) (Q.pts j.succ)) :
    (∑ i : Fin P.n, g (P.pts i.castSucc) (P.pts i.succ) * (S (P.pts i.succ) - S (P.pts i.castSucc)))
      ≤ ∑ j : Fin Q.n,
          g (Q.pts j.castSucc) (Q.pts j.succ) * (S (Q.pts j.succ) - S (Q.pts j.castSucc)) := by
  obtain ⟨r, hrmono, hr0, hrlast, hrpts⟩ := exists_refine_index_map href
  rw [finset_univ_eq_biUnion_refineBlocks hr0 hrlast,
    Finset.sum_biUnion (pairwiseDisjoint_refineBlocks hrmono)]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have htel : (∑ j ∈ Finset.univ.filter
      (fun j : Fin Q.n ↦ r i.castSucc ≤ j.castSucc ∧ j.succ ≤ r i.succ),
      (S (Q.pts j.succ) - S (Q.pts j.castSucc))) = S (P.pts i.succ) - S (P.pts i.castSucc) := by
    rw [Order.sum_filter_sub_apply_of_le S Q.pts (hrmono (Fin.castSucc_le_succ i)), hrpts, hrpts]
  rw [← htel, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hb := (Finset.mem_filter.mp hj).2
  have hsub : Set.Icc (Q.pts j.castSucc) (Q.pts j.succ) ⊆
      Set.Icc (P.pts i.castSucc) (P.pts i.succ) := by
    rw [← hrpts i.castSucc, ← hrpts i.succ]
    exact Order.Icc_subset_Icc_of_refine Q.monotone hb.1 hb.2
  exact mul_le_mul_of_nonneg_right (hcell i j hsub) (sub_nonneg_of_monotoneOn hS Q j)

/-- Lower Darboux $\mathfrak{F}^\alpha$-sums are monotone under subdivision refinement. -/
theorem lowerFSum_le_of_isRefinement {n : ℕ} {u : ℝ → EuclideanSpace ℝ (Fin n)} {S : ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {a b : ℝ} (hS : MonotoneOn S (Set.Icc a b))
    (hlo : BddBelow (f '' curveSection u a b)) {P Q : IntervalSubdivision a b}
    (href : IsRefinement P Q) : lowerFSum u S f P ≤ lowerFSum u S f Q :=
  sum_refine_le (lowerCurveBound u f) hS href fun i j hsub ↦
    lowerCurveBound_anti (Q.pts_castSucc_le_succ j) hsub
      (hlo.mono (Set.image_mono (curveSection_subset_of_Icc_subset u (cell_Icc_subset P i))))

/-- Upper Darboux $\mathfrak{F}^\alpha$-sums are antitone under subdivision refinement. -/
theorem upperFSum_le_of_isRefinement {n : ℕ} {u : ℝ → EuclideanSpace ℝ (Fin n)} {S : ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {a b : ℝ} (hS : MonotoneOn S (Set.Icc a b))
    (hhi : BddAbove (f '' curveSection u a b)) {P Q : IntervalSubdivision a b}
    (href : IsRefinement P Q) : upperFSum u S f Q ≤ upperFSum u S f P := by
  have hneg := sum_refine_le (fun x y ↦ -upperCurveBound u f x y) hS href fun i j hsub ↦
    neg_le_neg (upperCurveBound_mono (Q.pts_castSucc_le_succ j) hsub
      (hhi.mono (Set.image_mono (curveSection_subset_of_Icc_subset u (cell_Icc_subset P i)))))
  rw [upperFSum_def, upperFSum_def]
  simpa only [neg_mul, Finset.sum_neg_distrib, neg_le_neg_iff] using hneg

/-- Every lower Darboux $\mathfrak{F}^\alpha$-sum is at most every upper Darboux
$\mathfrak{F}^\alpha$-sum, even over different subdivisions `P` and `Q`. -/
theorem lowerFSum_le_upperFSum_any {n : ℕ} {u : ℝ → EuclideanSpace ℝ (Fin n)} {S : ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {a b : ℝ} (hS : MonotoneOn S (Set.Icc a b))
    (hlo : BddBelow (f '' curveSection u a b)) (hhi : BddAbove (f '' curveSection u a b))
    (P Q : IntervalSubdivision a b) : lowerFSum u S f P ≤ upperFSum u S f Q := by
  obtain ⟨R, hPR, hQR⟩ := exists_common_refinement P Q
  exact (lowerFSum_le_of_isRefinement hS hlo hPR).trans
    ((lowerFSum_le_upperFSum hS hlo hhi R).trans (upperFSum_le_of_isRefinement hS hhi hQR))

/-- Concatenation of adjacent subdivisions `P₁` of `[a, c]` and `P₂` of `[c, b]` into a
subdivision of `[a, b]`. -/
@[expose] def joinSubdivision {a c b : ℝ} (P₁ : IntervalSubdivision a c)
    (P₂ : IntervalSubdivision c b) : IntervalSubdivision a b where
  n := P₁.n + P₂.n
  hn := Nat.add_pos_left P₁.hn P₂.n
  pts k :=
    if h : k.val ≤ P₁.n then P₁.pts ⟨k.val, by omega⟩ else P₂.pts ⟨k.val - P₁.n, by omega⟩
  monotone i j hij := by
    dsimp only; have hij' : i.val ≤ j.val := hij
    split_ifs with hi hj hj
    · exact P₁.monotone (Fin.mk_le_mk.mpr hij')
    · exact ((P₁.monotone (Fin.le_last ⟨i.val, by omega⟩)).trans_eq P₁.pts_last).trans
        (P₂.pts_zero.symm.trans_le (P₂.monotone (Fin.zero_le ⟨j.val - P₁.n, by omega⟩)))
    · omega
    · exact P₂.monotone (Fin.mk_le_mk.mpr (by omega))
  pts_zero := by simp only [Fin.val_zero, Nat.zero_le, ↓reduceDIte]; exact P₁.pts_zero
  pts_last := by
    have hgt : ¬ (P₁.n + P₂.n ≤ P₁.n) := by have := P₂.hn; omega
    simp only [Fin.val_last, hgt, ↓reduceDIte]
    rw [show (⟨P₁.n + P₂.n - P₁.n, by omega⟩ : Fin (P₂.n + 1)) = Fin.last P₂.n from
      Fin.ext (by simp), P₂.pts_last]

@[simp, grind =] theorem joinSubdivision_n {a c b : ℝ} (P₁ : IntervalSubdivision a c)
    (P₂ : IntervalSubdivision c b) : (joinSubdivision P₁ P₂).n = P₁.n + P₂.n := by rfl

private lemma joinSubdivision_pts_left {a c b : ℝ} (P₁ : IntervalSubdivision a c)
    (P₂ : IntervalSubdivision c b) (k : Fin (P₁.n + 1)) :
    (joinSubdivision P₁ P₂).pts ⟨k.val, by dsimp [joinSubdivision]; omega⟩ = P₁.pts k := by
  have hk : k.val ≤ P₁.n := Nat.le_of_lt_succ k.isLt
  simp only [joinSubdivision, hk, ↓reduceDIte, Fin.eta]

private lemma joinSubdivision_pts_right {a c b : ℝ} (P₁ : IntervalSubdivision a c)
    (P₂ : IntervalSubdivision c b) (k : Fin (P₂.n + 1)) :
    (joinSubdivision P₁ P₂).pts ⟨P₁.n + k.val, by dsimp [joinSubdivision]; omega⟩ = P₂.pts k := by
  by_cases hk0 : k.val = 0
  · have hle : P₁.n + k.val ≤ P₁.n := by omega
    simp only [joinSubdivision, hle, ↓reduceDIte]
    rw [show (⟨P₁.n + k.val, by omega⟩ : Fin (P₁.n + 1)) = Fin.last P₁.n from
      Fin.ext (by simp [hk0]), P₁.pts_last, (Fin.ext hk0 : k = 0), P₂.pts_zero]
  · have hnot : ¬ (P₁.n + k.val ≤ P₁.n) := by omega
    simp only [joinSubdivision, hnot, ↓reduceDIte]
    rw [show (⟨P₁.n + k.val - P₁.n, by omega⟩ : Fin (P₂.n + 1)) = k from Fin.ext (by simp)]

private lemma sum_joinSubdivision {a c b : ℝ} (g : ℝ → ℝ → ℝ)
    (P₁ : IntervalSubdivision a c) (P₂ : IntervalSubdivision c b) :
    (∑ i : Fin (joinSubdivision P₁ P₂).n,
        g ((joinSubdivision P₁ P₂).pts i.castSucc) ((joinSubdivision P₁ P₂).pts i.succ)) =
      (∑ i : Fin P₁.n, g (P₁.pts i.castSucc) (P₁.pts i.succ)) +
        (∑ i : Fin P₂.n, g (P₂.pts i.castSucc) (P₂.pts i.succ)) := by
  rw [show (∑ i : Fin (joinSubdivision P₁ P₂).n,
        g ((joinSubdivision P₁ P₂).pts i.castSucc) ((joinSubdivision P₁ P₂).pts i.succ)) =
      ∑ i : Fin (P₁.n + P₂.n),
        g ((joinSubdivision P₁ P₂).pts ⟨i.val, by dsimp [joinSubdivision]; omega⟩)
          ((joinSubdivision P₁ P₂).pts ⟨i.val + 1, by dsimp [joinSubdivision]; omega⟩) from rfl,
    Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦
      congrArg₂ g (joinSubdivision_pts_left P₁ P₂ i.castSucc)
        (joinSubdivision_pts_left P₁ P₂ i.succ)
  · refine Finset.sum_congr rfl fun i _ ↦
      congrArg₂ g (joinSubdivision_pts_right P₁ P₂ i.castSucc) ?_
    rw [show (⟨(i.natAdd P₁.n).val + 1, by dsimp [joinSubdivision]; omega⟩ :
        Fin ((joinSubdivision P₁ P₂).n + 1)) =
      ⟨P₁.n + i.succ.val, by dsimp [joinSubdivision]; omega⟩ from
      Fin.ext (by simp [Fin.val_natAdd, Fin.val_succ, Nat.add_assoc])]
    exact joinSubdivision_pts_right P₁ P₂ i.succ

/-- Upper Darboux $\mathfrak{F}^\alpha$-sums are additive under `joinSubdivision`. -/
theorem upperFSum_joinSubdivision {n : ℕ} (u : ℝ → EuclideanSpace ℝ (Fin n)) (S : ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) {a c b : ℝ}
    (P₁ : IntervalSubdivision a c) (P₂ : IntervalSubdivision c b) :
    upperFSum u S f (joinSubdivision P₁ P₂) = upperFSum u S f P₁ + upperFSum u S f P₂ :=
  sum_joinSubdivision (fun x y ↦ upperCurveBound u f x y * (S y - S x)) P₁ P₂

/-- Lower Darboux $\mathfrak{F}^\alpha$-sums are additive under `joinSubdivision`. -/
theorem lowerFSum_joinSubdivision {n : ℕ} (u : ℝ → EuclideanSpace ℝ (Fin n)) (S : ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) {a c b : ℝ}
    (P₁ : IntervalSubdivision a c) (P₂ : IntervalSubdivision c b) :
    lowerFSum u S f (joinSubdivision P₁ P₂) = lowerFSum u S f P₁ + lowerFSum u S f P₂ :=
  sum_joinSubdivision (fun x y ↦ lowerCurveBound u f x y * (S y - S x)) P₁ P₂

/-- Every subdivision `P` of `[a, b]` can be refined by a concatenation `joinSubdivision P₁ P₂`
split at any intermediate point `c ∈ Set.Icc a b`. -/
theorem exists_joinSubdivision_refinement {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    (P : IntervalSubdivision a b) :
    ∃ (P₁ : IntervalSubdivision a c) (P₂ : IntervalSubdivision c b),
      IsRefinement P (joinSubdivision P₁ P₂) := by
  classical
  let F : Finset ℝ := Finset.univ.image P.pts
  obtain ⟨P₁, hP₁⟩ := exists_subdivision_containing_finset hac F
  obtain ⟨P₂, hP₂⟩ := exists_subdivision_containing_finset hcb F
  refine ⟨P₁, P₂, ?_⟩; rintro _ ⟨i, rfl⟩
  have hiF : P.pts i ∈ F := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  rcases le_total (P.pts i) c with hle | hge
  · obtain ⟨k, hk⟩ := hP₁ (P.pts i) hiF ⟨(P.pts_mem_Icc i).1, hle⟩
    exact ⟨⟨k.val, by dsimp [joinSubdivision]; omega⟩, (joinSubdivision_pts_left P₁ P₂ k).trans hk⟩
  · obtain ⟨k, hk⟩ := hP₂ (P.pts i) hiF ⟨hge, (P.pts_mem_Icc i).2⟩
    exact ⟨⟨P₁.n + k.val, by dsimp [joinSubdivision]; omega⟩,
      (joinSubdivision_pts_right P₁ P₂ k).trans hk⟩
end Refinement

/-! ### Darboux $\mathfrak{F}^\alpha$-integrals and $\mathfrak{F}^\alpha$-integrability -/

section Integral
variable {n : ℕ}

/-- The lower Darboux $\mathfrak{F}^\alpha$-integral of `f` along `(u, S)` over `[a, b]`. -/
noncomputable def lowerFIntegral (u : ℝ → EuclideanSpace ℝ (Fin n)) (S : ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (a b : ℝ) : ℝ :=
  sSup (lowerFSum u S f '' (Set.univ : Set (IntervalSubdivision a b)))

theorem lowerFIntegral_def (u : ℝ → EuclideanSpace ℝ (Fin n)) (S : ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (a b : ℝ) :
    lowerFIntegral u S f a b =
      sSup (lowerFSum u S f '' (Set.univ : Set (IntervalSubdivision a b))) := by rfl

/-- The upper Darboux $\mathfrak{F}^\alpha$-integral of `f` along `(u, S)` over `[a, b]`. -/
noncomputable def upperFIntegral (u : ℝ → EuclideanSpace ℝ (Fin n)) (S : ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (a b : ℝ) : ℝ :=
  sInf (upperFSum u S f '' (Set.univ : Set (IntervalSubdivision a b)))

theorem upperFIntegral_def (u : ℝ → EuclideanSpace ℝ (Fin n)) (S : ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (a b : ℝ) :
    upperFIntegral u S f a b =
      sInf (upperFSum u S f '' (Set.univ : Set (IntervalSubdivision a b))) := by rfl

/-- `IsFIntegrableOn u S f a b` states that `f` is bounded on `curveSection u a b` and its lower
and upper Darboux $\mathfrak{F}^\alpha$-integrals over `[a, b]` coincide. -/
def IsFIntegrableOn (u : ℝ → EuclideanSpace ℝ (Fin n)) (S : ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (a b : ℝ) : Prop :=
  BddBelow (f '' curveSection u a b) ∧ BddAbove (f '' curveSection u a b) ∧
    lowerFIntegral u S f a b = upperFIntegral u S f a b

theorem isFIntegrableOn_def (u : ℝ → EuclideanSpace ℝ (Fin n)) (S : ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (a b : ℝ) :
    IsFIntegrableOn u S f a b =
      (BddBelow (f '' curveSection u a b) ∧ BddAbove (f '' curveSection u a b) ∧
        lowerFIntegral u S f a b = upperFIntegral u S f a b) := by rfl

@[grind =] theorem isFIntegrableOn_iff {u : ℝ → EuclideanSpace ℝ (Fin n)} {S : ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {a b : ℝ} :
    IsFIntegrableOn u S f a b ↔
      BddBelow (f '' curveSection u a b) ∧ BddAbove (f '' curveSection u a b) ∧
        lowerFIntegral u S f a b = upperFIntegral u S f a b := by rfl

/-- The Darboux $\mathfrak{F}^\alpha$-integral of `f` along `(u, S)` over `[a, b]`. -/
noncomputable def fIntegral (u : ℝ → EuclideanSpace ℝ (Fin n)) (S : ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (a b : ℝ) : ℝ := lowerFIntegral u S f a b

theorem fIntegral_def (u : ℝ → EuclideanSpace ℝ (Fin n)) (S : ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (a b : ℝ) :
    fIntegral u S f a b = lowerFIntegral u S f a b := by rfl

private lemma image_univ_eq_singleton {α : Type*} (h : Nonempty α) (g : α → ℝ) (v : ℝ)
    (hg : ∀ x, g x = v) : g '' (Set.univ : Set α) = {v} := by
  ext x; simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_singleton_iff]
  exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ hg a, fun hx ↦ hx ▸ ⟨h.some, hg h.some⟩⟩

section IntegralProps
variable {u : ℝ → EuclideanSpace ℝ (Fin n)} {S : ℝ → ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}

/-- The set of lower Darboux sums is bounded above when `S` is monotone and `f` is bounded above. -/
theorem bddAbove_image_lowerFSum {a b : ℝ} (hS : MonotoneOn S (Set.Icc a b))
    (hhi : BddAbove (f '' curveSection u a b)) :
    BddAbove (lowerFSum u S f '' (Set.univ : Set (IntervalSubdivision a b))) := by
  obtain ⟨M, hM⟩ := hhi; refine ⟨max M 0 * (S b - S a), ?_⟩; rintro _ ⟨P, -, rfl⟩
  rw [← Order.sum_sub_apply_of_endpoints S P.pts_zero P.pts_last, Finset.mul_sum, lowerFSum_def]
  refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sub_nonneg_of_monotoneOn hS P i)
  by_cases hlo_cell : BddBelow (f '' curveSection u (P.pts i.castSucc) (P.pts i.succ))
  · obtain ⟨θ, hθ⟩ := curveSection_nonempty u (P.pts_castSucc_le_succ i)
    exact (lowerCurveBound_le hlo_cell hθ).trans
      ((hM ⟨θ, curveSection_subset_of_Icc_subset u (cell_Icc_subset P i) hθ, rfl⟩).trans
        (le_max_left M 0))
  · rw [lowerCurveBound_def, Real.sInf_of_not_bddBelow hlo_cell]; exact le_max_right M 0

/-- Every lower Darboux $\mathfrak{F}^\alpha$-sum is at most `lowerFIntegral u S f a b`. -/
theorem lowerFSum_le_lowerFIntegral {a b : ℝ} (hS : MonotoneOn S (Set.Icc a b))
    (hhi : BddAbove (f '' curveSection u a b)) (P : IntervalSubdivision a b) :
    lowerFSum u S f P ≤ lowerFIntegral u S f a b :=
  le_csSup (bddAbove_image_lowerFSum hS hhi) ⟨P, Set.mem_univ P, rfl⟩

/-- The set of upper Darboux sums is bounded below when `S` is monotone and `f` is bounded below. -/
theorem bddBelow_image_upperFSum {a b : ℝ} (hS : MonotoneOn S (Set.Icc a b))
    (hlo : BddBelow (f '' curveSection u a b)) :
    BddBelow (upperFSum u S f '' (Set.univ : Set (IntervalSubdivision a b))) := by
  obtain ⟨m, hm⟩ := hlo; refine ⟨min m 0 * (S b - S a), ?_⟩; rintro _ ⟨P, -, rfl⟩
  rw [← Order.sum_sub_apply_of_endpoints S P.pts_zero P.pts_last, Finset.mul_sum, upperFSum_def]
  refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sub_nonneg_of_monotoneOn hS P i)
  by_cases hhi_cell : BddAbove (f '' curveSection u (P.pts i.castSucc) (P.pts i.succ))
  · obtain ⟨θ, hθ⟩ := curveSection_nonempty u (P.pts_castSucc_le_succ i)
    exact (min_le_left m 0).trans
      ((hm ⟨θ, curveSection_subset_of_Icc_subset u (cell_Icc_subset P i) hθ, rfl⟩).trans
        (le_upperCurveBound hhi_cell hθ))
  · rw [upperCurveBound_def, Real.sSup_of_not_bddAbove hhi_cell]; exact min_le_right m 0

/-- `upperFIntegral u S f a b` is at most every upper Darboux $\mathfrak{F}^\alpha$-sum. -/
theorem upperFIntegral_le_upperFSum {a b : ℝ} (hS : MonotoneOn S (Set.Icc a b))
    (hlo : BddBelow (f '' curveSection u a b)) (P : IntervalSubdivision a b) :
    upperFIntegral u S f a b ≤ upperFSum u S f P :=
  csInf_le (bddBelow_image_upperFSum hS hlo) ⟨P, Set.mem_univ P, rfl⟩

private lemma nonempty_image_lowerFSum {a b : ℝ} (hab : a ≤ b) :
    (lowerFSum u S f '' (Set.univ : Set (IntervalSubdivision a b))).Nonempty :=
  ⟨_, IntervalSubdivision.uniform hab 1 one_pos, Set.mem_univ _, rfl⟩

private lemma nonempty_image_upperFSum {a b : ℝ} (hab : a ≤ b) :
    (upperFSum u S f '' (Set.univ : Set (IntervalSubdivision a b))).Nonempty :=
  ⟨_, IntervalSubdivision.uniform hab 1 one_pos, Set.mem_univ _, rfl⟩

/-- `lowerFIntegral u S f a b ≤ upperFIntegral u S f a b` for `a ≤ b`, monotone `S`, and
bounded `f`. -/
theorem lowerFIntegral_le_upperFIntegral {a b : ℝ} (hab : a ≤ b)
    (hS : MonotoneOn S (Set.Icc a b))
    (hlo : BddBelow (f '' curveSection u a b)) (hhi : BddAbove (f '' curveSection u a b)) :
    lowerFIntegral u S f a b ≤ upperFIntegral u S f a b := by
  rw [lowerFIntegral_def, upperFIntegral_def]
  refine csSup_le (nonempty_image_lowerFSum hab) ?_; rintro _ ⟨P, -, rfl⟩
  exact le_csInf (nonempty_image_upperFSum hab)
    (by rintro _ ⟨Q, -, rfl⟩; exact lowerFSum_le_upperFSum_any hS hlo hhi P Q)

/-- Negative witness criterion: unbounded-above functions on `curveSection u a b` are not
$\mathfrak{F}^\alpha$-integrable on `[a, b]`. -/
theorem not_isFIntegrableOn_of_not_bddAbove {a b : ℝ}
    (h : ¬ BddAbove (f '' curveSection u a b)) : ¬ IsFIntegrableOn u S f a b := fun hf ↦ h hf.2.1

/-- For an $\mathfrak{F}^\alpha$-integrable function, `fIntegral` equals `upperFIntegral`. -/
theorem IsFIntegrableOn.fIntegral_eq_upperFIntegral {a b : ℝ} (hf : IsFIntegrableOn u S f a b) :
    fIntegral u S f a b = upperFIntegral u S f a b := hf.2.2

/-- Every lower Darboux sum is at most `fIntegral` when `f` is $\mathfrak{F}^\alpha$-integrable. -/
theorem IsFIntegrableOn.lowerFSum_le_fIntegral {a b : ℝ} (hf : IsFIntegrableOn u S f a b)
    (hS : MonotoneOn S (Set.Icc a b)) (P : IntervalSubdivision a b) :
    lowerFSum u S f P ≤ fIntegral u S f a b := lowerFSum_le_lowerFIntegral hS hf.2.1 P

/-- `fIntegral` is at most every upper Darboux sum when `f` is $\mathfrak{F}^\alpha$-integrable. -/
theorem IsFIntegrableOn.fIntegral_le_upperFSum {a b : ℝ} (hf : IsFIntegrableOn u S f a b)
    (hS : MonotoneOn S (Set.Icc a b)) (P : IntervalSubdivision a b) :
    fIntegral u S f a b ≤ upperFSum u S f P := by
  rw [hf.fIntegral_eq_upperFIntegral]; exact upperFIntegral_le_upperFSum hS hf.1 P

/-- Lower bound on `fIntegral` from a uniform lower bound `m ≤ f` on `curveSection u a b`. -/
theorem mul_sub_le_fIntegral {a b m : ℝ} (hab : a ≤ b) (hS : MonotoneOn S (Set.Icc a b))
    (hhi : BddAbove (f '' curveSection u a b)) (hm : ∀ θ ∈ curveSection u a b, m ≤ f θ) :
    m * (S b - S a) ≤ fIntegral u S f a b :=
  (mul_sub_le_lowerFSum hS hm (IntervalSubdivision.uniform hab 1 one_pos)).trans
    (lowerFSum_le_lowerFIntegral hS hhi _)

/-- Upper bound on `fIntegral` from a uniform upper bound `f ≤ M` on `curveSection u a b`. -/
theorem fIntegral_le_mul_sub {a b M : ℝ} (hab : a ≤ b) (hS : MonotoneOn S (Set.Icc a b))
    (hlo : BddBelow (f '' curveSection u a b)) (hM : ∀ θ ∈ curveSection u a b, f θ ≤ M) :
    fIntegral u S f a b ≤ M * (S b - S a) := by
  have hhi : BddAbove (f '' curveSection u a b) := ⟨M, by rintro _ ⟨θ, hθ, rfl⟩; exact hM θ hθ⟩
  rw [fIntegral_def, lowerFIntegral_def]
  refine csSup_le (nonempty_image_lowerFSum hab) ?_; rintro _ ⟨P, -, rfl⟩
  exact (lowerFSum_le_upperFSum hS hlo hhi P).trans (upperFSum_le_mul_sub hS hM P)

/-- Darboux $\varepsilon$-criterion for $\mathfrak{F}^\alpha$-integrability on `[a, b]`. -/
theorem isFIntegrableOn_of_forall_pos_exists_subdivision {a b : ℝ} (hab : a ≤ b)
    (hS : MonotoneOn S (Set.Icc a b))
    (hlo : BddBelow (f '' curveSection u a b)) (hhi : BddAbove (f '' curveSection u a b))
    (h : ∀ ε > 0, ∃ P : IntervalSubdivision a b, upperFSum u S f P - lowerFSum u S f P < ε) :
    IsFIntegrableOn u S f a b := by
  refine ⟨hlo, hhi, le_antisymm (lowerFIntegral_le_upperFIntegral hab hS hlo hhi) ?_⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨P, hP⟩ := h ε hε
  linarith [upperFIntegral_le_upperFSum hS hlo P, lowerFSum_le_lowerFIntegral hS hhi P]

/-- Interval additivity of the lower Darboux $\mathfrak{F}^\alpha$-integral. -/
theorem lowerFIntegral_add_adjacent {a c b : ℝ} (hS : MonotoneOn S (Set.Icc a b))
    (hlo : BddBelow (f '' curveSection u a b)) (hhi : BddAbove (f '' curveSection u a b))
    (hac : a ≤ c) (hcb : c ≤ b) :
    lowerFIntegral u S f a c + lowerFIntegral u S f c b = lowerFIntegral u S f a b := by
  have hhi_ac := hhi.mono (Set.image_mono (curveSection_subset_of_Icc_subset u
    (Set.Icc_subset_Icc_right hcb)))
  have hhi_cb := hhi.mono (Set.image_mono (curveSection_subset_of_Icc_subset u
    (Set.Icc_subset_Icc_left hac)))
  refine le_antisymm ?_ ?_
  · rw [← le_sub_iff_add_le, lowerFIntegral_def]
    refine csSup_le (nonempty_image_lowerFSum hac) ?_; rintro _ ⟨P₁, -, rfl⟩
    rw [le_sub_iff_add_le, ← le_sub_iff_add_le', lowerFIntegral_def]
    refine csSup_le (nonempty_image_lowerFSum hcb) ?_; rintro _ ⟨P₂, -, rfl⟩
    rw [le_sub_iff_add_le', ← lowerFSum_joinSubdivision]
    exact lowerFSum_le_lowerFIntegral hS hhi (joinSubdivision P₁ P₂)
  · rw [lowerFIntegral_def]
    refine csSup_le (nonempty_image_lowerFSum (hac.trans hcb)) ?_; rintro _ ⟨P, -, rfl⟩
    obtain ⟨P₁, P₂, href⟩ := exists_joinSubdivision_refinement hac hcb P
    calc lowerFSum u S f P ≤ lowerFSum u S f (joinSubdivision P₁ P₂) :=
            lowerFSum_le_of_isRefinement hS hlo href
      _ = lowerFSum u S f P₁ + lowerFSum u S f P₂ := lowerFSum_joinSubdivision u S f P₁ P₂
      _ ≤ lowerFIntegral u S f a c + lowerFIntegral u S f c b :=
            add_le_add (lowerFSum_le_lowerFIntegral (hS.mono (Set.Icc_subset_Icc_right hcb))
              hhi_ac P₁)
              (lowerFSum_le_lowerFIntegral (hS.mono (Set.Icc_subset_Icc_left hac)) hhi_cb P₂)

/-- Interval additivity of the upper Darboux $\mathfrak{F}^\alpha$-integral. -/
theorem upperFIntegral_add_adjacent {a c b : ℝ} (hS : MonotoneOn S (Set.Icc a b))
    (hlo : BddBelow (f '' curveSection u a b)) (hhi : BddAbove (f '' curveSection u a b))
    (hac : a ≤ c) (hcb : c ≤ b) :
    upperFIntegral u S f a c + upperFIntegral u S f c b = upperFIntegral u S f a b := by
  have hlo_ac := hlo.mono (Set.image_mono (curveSection_subset_of_Icc_subset u
    (Set.Icc_subset_Icc_right hcb)))
  have hlo_cb := hlo.mono (Set.image_mono (curveSection_subset_of_Icc_subset u
    (Set.Icc_subset_Icc_left hac)))
  refine le_antisymm ?_ ?_
  · rw [upperFIntegral_def]
    refine le_csInf (nonempty_image_upperFSum (hac.trans hcb)) ?_; rintro _ ⟨P, -, rfl⟩
    obtain ⟨P₁, P₂, href⟩ := exists_joinSubdivision_refinement hac hcb P
    calc upperFIntegral u S f a c + upperFIntegral u S f c b
            ≤ upperFSum u S f P₁ + upperFSum u S f P₂ :=
              add_le_add (upperFIntegral_le_upperFSum (hS.mono (Set.Icc_subset_Icc_right hcb))
                hlo_ac P₁)
                (upperFIntegral_le_upperFSum (hS.mono (Set.Icc_subset_Icc_left hac)) hlo_cb P₂)
      _ = upperFSum u S f (joinSubdivision P₁ P₂) := (upperFSum_joinSubdivision u S f P₁ P₂).symm
      _ ≤ upperFSum u S f P := upperFSum_le_of_isRefinement hS hhi href
  · rw [← sub_le_iff_le_add, upperFIntegral_def]
    refine le_csInf (nonempty_image_upperFSum hac) ?_; rintro _ ⟨P₁, -, rfl⟩
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add', upperFIntegral_def]
    refine le_csInf (nonempty_image_upperFSum hcb) ?_; rintro _ ⟨P₂, -, rfl⟩
    rw [sub_le_iff_le_add', ← upperFSum_joinSubdivision]
    exact upperFIntegral_le_upperFSum hS hlo (joinSubdivision P₁ P₂)

private lemma isFIntegrableOn_split {a c b : ℝ} (hS : MonotoneOn S (Set.Icc a b))
    (hf : IsFIntegrableOn u S f a b) (hac : a ≤ c) (hcb : c ≤ b) :
    IsFIntegrableOn u S f a c ∧ IsFIntegrableOn u S f c b := by
  have hsub_ac : f '' curveSection u a c ⊆ f '' curveSection u a b :=
    Set.image_mono (curveSection_subset_of_Icc_subset u (Set.Icc_subset_Icc_right hcb))
  have hsub_cb : f '' curveSection u c b ⊆ f '' curveSection u a b :=
    Set.image_mono (curveSection_subset_of_Icc_subset u (Set.Icc_subset_Icc_left hac))
  have hle_ac := lowerFIntegral_le_upperFIntegral hac (hS.mono (Set.Icc_subset_Icc_right hcb))
    (hf.1.mono hsub_ac) (hf.2.1.mono hsub_ac)
  have hle_cb := lowerFIntegral_le_upperFIntegral hcb (hS.mono (Set.Icc_subset_Icc_left hac))
    (hf.1.mono hsub_cb) (hf.2.1.mono hsub_cb)
  have haddL := lowerFIntegral_add_adjacent hS hf.1 hf.2.1 hac hcb
  have haddU := upperFIntegral_add_adjacent hS hf.1 hf.2.1 hac hcb
  have heq := hf.2.2
  exact ⟨⟨hf.1.mono hsub_ac, hf.2.1.mono hsub_ac, by linarith⟩,
    ⟨hf.1.mono hsub_cb, hf.2.1.mono hsub_cb, by linarith⟩⟩

/-- Restriction of $\mathfrak{F}^\alpha$-integrability to any subinterval `[c, d] ⊆ [a, b]`. -/
theorem isFIntegrableOn_subinterval {a b c d : ℝ} (hS : MonotoneOn S (Set.Icc a b))
    (hf : IsFIntegrableOn u S f a b) (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) :
    IsFIntegrableOn u S f c d :=
  (isFIntegrableOn_split (hS.mono (Set.Icc_subset_Icc_left hac))
    (isFIntegrableOn_split hS hf hac (hcd.trans hdb)).2 hcd hdb).1

/-- Interval additivity of `fIntegral` across adjacent subintervals `[a, c]` and `[c, b]`. -/
theorem fIntegral_add_adjacent {a c b : ℝ} (hS : MonotoneOn S (Set.Icc a b))
    (hf : IsFIntegrableOn u S f a b) (hac : a ≤ c) (hcb : c ≤ b) :
    fIntegral u S f a c + fIntegral u S f c b = fIntegral u S f a b :=
  lowerFIntegral_add_adjacent hS hf.1 hf.2.1 hac hcb

/-- Every $\mathfrak{F}$-continuous function on `curveSection u a b` is
$\mathfrak{F}^\alpha$-integrable on `[a, b]` whenever `u` is continuous on `[a, b]` and `S` is
monotone on `[a, b]`. -/
theorem isFIntegrableOn_of_isFContinuousOn {a b : ℝ} (hab : a ≤ b)
    (hS : MonotoneOn S (Set.Icc a b)) (hu : ContinuousOn u (Set.Icc a b))
    (hf : IsFContinuousOn (curveSection u a b) f) : IsFIntegrableOn u S f a b := by
  have hfu : ContinuousOn (f ∘ u) (Set.Icc a b) :=
    (isFContinuousOn_iff_continuousOn.mp hf).comp hu (Set.mapsTo_image u (Set.Icc a b))
  have hcomp : IsCompact (f '' curveSection u a b) := by
    rw [curveSection_def, ← Set.image_comp]; exact isCompact_Icc.image_of_continuousOn hfu
  refine isFIntegrableOn_of_forall_pos_exists_subdivision hab hS hcomp.bddBelow hcomp.bddAbove
    fun ε hε ↦ ?_
  have hSab : 0 ≤ S b - S a :=
    sub_nonneg.mpr (hS (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab)
  rcases eq_or_lt_of_le hSab with hzero | hpos
  · let P : IntervalSubdivision a b := IntervalSubdivision.uniform hab 1 one_pos
    have hdiff : ∀ i : Fin P.n, S (P.pts i.succ) - S (P.pts i.castSucc) = 0 := fun i ↦ by
      linarith [hS (Set.left_mem_Icc.mpr hab) (P.pts_mem_Icc i.castSucc)
          (P.pts_mem_Icc i.castSucc).1,
        hS (P.pts_mem_Icc i.castSucc) (P.pts_mem_Icc i.succ) (P.pts_castSucc_le_succ i),
        hS (P.pts_mem_Icc i.succ) (Set.right_mem_Icc.mpr hab) (P.pts_mem_Icc i.succ).2]
    refine ⟨P, ?_⟩
    rw [show upperFSum u S f P = 0 from Finset.sum_eq_zero fun i _ ↦ by rw [hdiff i, mul_zero],
      show lowerFSum u S f P = 0 from Finset.sum_eq_zero fun i _ ↦ by rw [hdiff i, mul_zero]]
    linarith
  · set η : ℝ := ε / (2 * (S b - S a))
    obtain ⟨δ, hδ, hdist⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hfu) η (div_pos hε (mul_pos two_pos hpos))
    obtain ⟨k, hk⟩ := exists_nat_gt ((b - a) / δ)
    let P : IntervalSubdivision a b := IntervalSubdivision.uniform hab (k + 1) (Nat.succ_pos k)
    refine ⟨P, ?_⟩
    have hstep_lt : (b - a) / ((k + 1 : ℕ) : ℝ) < δ := by
      have hk1 : (b - a) / δ < ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
      rw [div_lt_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos k))]; linarith [(div_lt_iff₀ hδ).mp hk1]
    have hosc : ∀ i : Fin P.n,
        upperCurveBound u f (P.pts i.castSucc) (P.pts i.succ) -
          lowerCurveBound u f (P.pts i.castSucc) (P.pts i.succ) ≤ η := fun i ↦ by
      have hcell_lt : P.pts i.succ - P.pts i.castSucc < δ := (P.sub_le_mesh i).trans_lt
        (by simpa only [P, IntervalSubdivision.mesh_uniform] using hstep_lt)
      rw [sub_le_iff_le_add']
      refine upperCurveBound_le (P.pts_castSucc_le_succ i) fun θ₁ hθ₁ ↦ ?_
      rw [← sub_le_iff_le_add]
      refine le_lowerCurveBound (P.pts_castSucc_le_succ i) fun θ₂ hθ₂ ↦ ?_
      obtain ⟨t₁, ht₁, rfl⟩ := hθ₁; obtain ⟨t₂, ht₂, rfl⟩ := hθ₂
      have hdf : dist (f (u t₁)) (f (u t₂)) < η :=
        hdist t₁ (cell_Icc_subset P i ht₁) t₂ (cell_Icc_subset P i ht₂) (by
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht₁.1, ht₁.2, ht₂.1, ht₂.2])
      rw [Real.dist_eq, abs_lt] at hdf; linarith
    have hsum : upperFSum u S f P - lowerFSum u S f P ≤ η * (S b - S a) := by
      rw [upperFSum_def, lowerFSum_def, ← Finset.sum_sub_distrib,
        ← Order.sum_sub_apply_of_endpoints S P.pts_zero P.pts_last, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← sub_mul]; exact mul_le_mul_of_nonneg_right (hosc i) (sub_nonneg_of_monotoneOn hS P i)
    have hη_mul : η * (S b - S a) = ε / 2 := by simp only [η]; field_simp [hpos.ne']
    linarith
end IntegralProps

/-- Positive witness: every constant function is $\mathfrak{F}^\alpha$-integrable on `[a, b]`. -/
theorem isFIntegrableOn_const (u : ℝ → EuclideanSpace ℝ (Fin n)) (S : ℝ → ℝ) (c : ℝ)
    {a b : ℝ} (hab : a ≤ b) : IsFIntegrableOn u S (fun _ ↦ c) a b := by
  have hne : Nonempty (IntervalSubdivision a b) := ⟨IntervalSubdivision.uniform hab 1 one_pos⟩
  refine ⟨⟨c, by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩,
    ⟨c, by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩, ?_⟩
  rw [lowerFIntegral_def, upperFIntegral_def,
    image_univ_eq_singleton hne _ _ (lowerFSum_const u S c),
    image_univ_eq_singleton hne _ _ (upperFSum_const u S c), csSup_singleton, csInf_singleton]

/-- The $\mathfrak{F}^\alpha$-integral of a constant `c` over `[a, b]` (`a ≤ b`) equals
`c * (S b - S a)`. -/
theorem fIntegral_const (u : ℝ → EuclideanSpace ℝ (Fin n)) (S : ℝ → ℝ) (c : ℝ)
    {a b : ℝ} (hab : a ≤ b) : fIntegral u S (fun _ ↦ c) a b = c * (S b - S a) := by
  have hne : Nonempty (IntervalSubdivision a b) := ⟨IntervalSubdivision.uniform hab 1 one_pos⟩
  rw [fIntegral_def, lowerFIntegral_def,
    image_univ_eq_singleton hne _ _ (lowerFSum_const u S c), csSup_singleton]

/-- The $\mathfrak{F}^\alpha$-integral over a degenerate interval `[a, a]` is `0`. -/
theorem fIntegral_self (u : ℝ → EuclideanSpace ℝ (Fin n)) (S : ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (a : ℝ) : fIntegral u S f a a = 0 := by
  have hne : Nonempty (IntervalSubdivision a a) := ⟨IntervalSubdivision.uniform le_rfl 1 one_pos⟩
  have hzero : ∀ P : IntervalSubdivision a a, lowerFSum u S f P = 0 := fun P ↦ by
    rw [lowerFSum_def]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp [le_antisymm (P.pts_mem_Icc i.castSucc).2 (P.pts_mem_Icc i.castSucc).1,
      le_antisymm (P.pts_mem_Icc i.succ).2 (P.pts_mem_Icc i.succ).1]
  rw [fIntegral_def, lowerFIntegral_def, image_univ_eq_singleton hne _ _ hzero, csSup_singleton]

/-- Non-tautology witness on `EuclideanSpace ℝ (Fin 1)`: an unbounded function on `[0, 1]` fails
`IsFIntegrableOn`. -/
theorem exists_not_isFIntegrableOn :
    ∃ (u : ℝ → EuclideanSpace ℝ (Fin 1)) (S : ℝ → ℝ) (f : EuclideanSpace ℝ (Fin 1) → ℝ),
      ¬ IsFIntegrableOn u S f 0 1 := by
  let u : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 fun _ ↦ t
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun θ ↦ if θ 0 = 0 then 0 else (θ 0)⁻¹
  refine ⟨u, id, f, not_isFIntegrableOn_of_not_bddAbove fun ⟨M, hM⟩ ↦ ?_⟩
  let t : ℝ := (max M 0 + 1)⁻¹
  have ht_pos : 0 < t := inv_pos.mpr (by linarith [le_max_right M 0])
  have hle := hM ⟨u t, ⟨t, ⟨ht_pos.le,
    inv_le_one_of_one_le₀ (by linarith [le_max_right M 0])⟩, rfl⟩, rfl⟩
  have hval : f (u t) = max M 0 + 1 := by
    simp only [f, show u t 0 = t from rfl, ht_pos.ne', ↓reduceIte, t, inv_inv]
  rw [hval] at hle; linarith [le_max_left M 0]
end Integral

end PaperLib.FractalCurveCalculus
