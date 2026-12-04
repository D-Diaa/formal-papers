module

public import PaperLib.Topology.EMetricSpace.LipschitzDerivative
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Lipschitz Differentiability Spaces, Structured Charts, and Bate's Derivative Bound

Chart differentiability (`MeasureTheory.HasChartDerivAt`) of functions on metric spaces with
respect to Lipschitz maps into normed spaces, Euclidean Lipschitz charts
(`MeasureTheory.IsLipschitzChart`), Lipschitz differentiability spaces
(`MeasureTheory.IsLipschitzDiffSpace`), $\lambda$-independent and $\lambda$-structured Lipschitz
charts (`MeasureTheory.IsLipIndependentAt`, `MeasureTheory.IsStructuredLipschitzChart`), a proof in
standard Lean axioms of Bate's Lemma 3.4 bounding the operator norm of the chart derivative by
$\mathrm{Lip}(f, x_0) / \lambda$ (using `TauCeti.localLipschitzConstant`), directional-testing
criteria for $\lambda$-independence, and nontrivial positive and negative witnesses (including
Rademacher's theorem showing that $(\mathbb{R}^n, \mathcal{L}^n)$ and $(\mathbb{R}, \mathcal{L}^1)$
are Lipschitz differentiability spaces, while $(\mathbb{R}, \delta_0)$ is not).

## Main declarations

- Local Lipschitz constant calculus extending `TauCeti.localLipschitzConstant`:
  `MeasureTheory.localLipschitzConstant_comp_le_of_lipschitzWith`,
  `MeasureTheory.localLipschitzConstant_comp_le`,
  `MeasureTheory.localLipschitzConstant_sub_le`,
  `MeasureTheory.localLipschitzConstant_eq_zero_iff_tendsto_zero`.
- Chart differentiability: `MeasureTheory.HasChartDerivAt`, `MeasureTheory.hasChartDerivAt_def`,
  `MeasureTheory.hasChartDerivAt_iff`, `MeasureTheory.hasChartDerivAt_real_iff`,
  `MeasureTheory.hasChartDerivAt_iff_localLipschitzConstant_sub_eq_zero`,
  `MeasureTheory.HasChartDerivAt.localLipschitzConstant_comp_eq`,
  `MeasureTheory.HasChartDerivAt.sub`, `MeasureTheory.HasChartDerivAt.add`,
  `MeasureTheory.HasChartDerivAt.const_smul`,
  `MeasureTheory.hasChartDerivAt_const`,
  `MeasureTheory.hasChartDerivAt_id_of_hasFDerivAt`.
- Lipschitz charts and differentiability spaces: `MeasureTheory.IsLipschitzChart`,
  `MeasureTheory.isLipschitzChart_def`, `MeasureTheory.isLipschitzChart_iff`,
  `MeasureTheory.IsLipschitzDiffSpace`, `MeasureTheory.isLipschitzDiffSpace_def`,
  `MeasureTheory.isLipschitzDiffSpace_iff`,
  `MeasureTheory.IsLipschitzChart.isLipschitzDiffSpace_of_compl_eq_zero`.
- $\lambda$-independence, structured charts, and Bate's Lemma 3.4:
  `MeasureTheory.IsLipIndependentAt`, `MeasureTheory.isLipIndependentAt_def`,
  `MeasureTheory.isLipIndependentAt_iff`,
  `MeasureTheory.IsLipIndependentAt.unique_hasChartDerivAt`,
  `MeasureTheory.HasChartDerivAt.enorm_le_div_of_isLipIndependentAt`,
  `MeasureTheory.HasChartDerivAt.norm_le_div_of_isLipIndependentAt`,
  `MeasureTheory.HasChartDerivAt.norm_le_div_of_lipschitzWith`,
  `MeasureTheory.isLipIndependentAt_of_directional_lower_bound`,
  `MeasureTheory.IsStructuredLipschitzChart`, `MeasureTheory.isStructuredLipschitzChart_def`,
  `MeasureTheory.isStructuredLipschitzChart_iff`,
  `MeasureTheory.IsStructuredLipschitzChart.norm_deriv_le`.
- Nontrivial positive and negative witnesses:
  `MeasureTheory.isLipIndependentAt_id`,
  `MeasureTheory.isStructuredLipschitzChart_euclideanSpace_volume`,
  `MeasureTheory.isLipschitzChart_euclideanSpace_volume`,
  `MeasureTheory.isLipschitzDiffSpace_euclideanSpace_volume`,
  `MeasureTheory.isLipschitzDiffSpace_real_volume`,
  `MeasureTheory.not_isLipIndependentAt_const`,
  `MeasureTheory.not_isLipschitzChart_const`,
  `MeasureTheory.not_isLipschitzDiffSpace_dirac_real`.
-/

@[expose] public section

open Filter Function Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace MeasureTheory

/-! ### Additional Calculus for `TauCeti.localLipschitzConstant` -/

section LocalLipCalculus

/-- Composition bound for `TauCeti.localLipschitzConstant` with a globally `K`-Lipschitz outer
map. -/
theorem localLipschitzConstant_comp_le_of_lipschitzWith {X Y Z : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] [PseudoEMetricSpace Z] {f : X → Y} {g : Y → Z} {K : ℝ≥0}
    (hg : LipschitzWith K g) (x : X) :
    TauCeti.localLipschitzConstant (g ∘ f) x ≤ (K : ℝ≥0∞) * TauCeti.localLipschitzConstant f x := by
  rw [TauCeti.localLipschitzConstant_def, TauCeti.localLipschitzConstant_def,
    ← ENNReal.limsup_const_mul_of_ne_top ENNReal.coe_ne_top]
  refine limsup_le_limsup (Eventually.of_forall fun y ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [← mul_div_assoc]
  exact ENNReal.div_le_div_right (hg (f y) (f x)) _

/-- Chain rule inequality for `TauCeti.localLipschitzConstant` under continuity of `f` at `x` and
finiteness of the local Lipschitz constants. -/
theorem localLipschitzConstant_comp_le {X Y Z : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] [PseudoEMetricSpace Z] {f : X → Y} {g : Y → Z} {x : X}
    (hf_cont : ContinuousAt f x) (hg_fin : TauCeti.localLipschitzConstant g (f x) ≠ ⊤)
    (hf_fin : TauCeti.localLipschitzConstant f x ≠ ⊤) :
    TauCeti.localLipschitzConstant (g ∘ f) x ≤
      TauCeti.localLipschitzConstant g (f x) * TauCeti.localLipschitzConstant f x := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hδ_pos : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / (TauCeti.localLipschitzConstant f x + 1) :=
    ENNReal.div_pos (ENNReal.coe_pos.mpr hε).ne'
      (ENNReal.add_ne_top.mpr ⟨hf_fin, ENNReal.one_ne_top⟩)
  set A : ℝ≥0∞ := TauCeti.localLipschitzConstant g (f x) +
    min 1 ((ε : ℝ≥0∞) / (TauCeti.localLipschitzConstant f x + 1))
  have hA_gt : TauCeti.localLipschitzConstant g (f x) < A :=
    ENNReal.lt_add_right hg_fin (lt_min zero_lt_one hδ_pos).ne'
  have hA_top : A ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hg_fin, ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _)⟩
  have hev_g' : ∀ᶠ z in 𝓝 (f x), edist (g z) (g (f x)) ≤ A * edist z (f x) := by
    have hev_g := eventually_nhdsWithin_iff.mp
      (eventually_lt_of_limsup_lt (TauCeti.localLipschitzConstant_def g (f x) ▸ hA_gt))
    filter_upwards [hev_g] with z hz
    rcases eq_or_ne z (f x) with rfl | hne
    · simp
    · by_cases hd : edist z (f x) = 0
      · by_cases hgz : edist (g z) (g (f x)) = 0
        · simp [hgz]
        · have h0 := hz hne; rw [hd, ENNReal.div_zero hgz] at h0
          exact absurd h0 (not_lt_of_ge le_top)
      · by_cases htop : edist z (f x) = ⊤
        · rw [htop, ENNReal.mul_top (lt_of_le_of_lt zero_le hA_gt).ne']; exact le_top
        · exact (ENNReal.div_le_iff_le_mul (Or.inl hd) (Or.inl htop)).mp (hz hne).le
  have hcomp_le :
      TauCeti.localLipschitzConstant (g ∘ f) x ≤ A * TauCeti.localLipschitzConstant f x := by
    rw [TauCeti.localLipschitzConstant_def, TauCeti.localLipschitzConstant_def,
      ← ENNReal.limsup_const_mul_of_ne_top hA_top]
    refine limsup_le_limsup ?_
    filter_upwards [nhdsWithin_le_nhds (hf_cont.eventually hev_g')] with y hy
    dsimp only [Function.comp_apply]; rw [← mul_div_assoc]; exact ENNReal.div_le_div_right hy _
  refine hcomp_le.trans ?_
  rw [add_mul]
  gcongr
  exact (mul_le_mul' (min_le_right _ _) le_self_add).trans
    (by rw [mul_comm]; exact ENNReal.mul_div_le)

/-- Subadditivity of `TauCeti.localLipschitzConstant` under subtraction in a seminormed group. -/
theorem localLipschitzConstant_sub_le {X E : Type*} [PseudoEMetricSpace X]
    [SeminormedAddCommGroup E] (f g : X → E) (x : X) :
    TauCeti.localLipschitzConstant (f - g) x ≤
      TauCeti.localLipschitzConstant f x + TauCeti.localLipschitzConstant g x := by
  rw [sub_eq_add_neg]
  exact (TauCeti.localLipschitzConstant_add_le f (-g) x).trans_eq
    (by rw [TauCeti.localLipschitzConstant_neg])

/-- `TauCeti.localLipschitzConstant f x = 0` iff the difference quotients tend to `0` along
`𝓝[≠] x`. -/
theorem localLipschitzConstant_eq_zero_iff_tendsto_zero {X Y : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] {f : X → Y} {x : X} :
    TauCeti.localLipschitzConstant f x = 0 ↔
      Tendsto (fun y ↦ edist (f y) (f x) / edist y x) (𝓝[≠] x) (𝓝 0) := by
  rw [TauCeti.localLipschitzConstant_def, ENNReal.tendsto_nhds_zero]
  constructor
  · intro h ε hε
    have hlt : limsup (fun y ↦ edist (f y) (f x) / edist y x) (𝓝[≠] x) < ε := h.symm ▸ hε
    exact (eventually_lt_of_limsup_lt hlt).mono fun _ hy ↦ hy.le
  · intro h
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) zero_le
    rw [zero_add]
    exact limsup_le_of_le (by isBoundedDefault) (h ε (ENNReal.coe_pos.mpr hε))

end LocalLipCalculus

/-! ### Chart Differentiability (`HasChartDerivAt`) -/

section ChartDeriv

variable {X E F : Type*} [MetricSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A map $f \colon X \to F$ is *chart-differentiable at $x$ with respect to
$\varphi \colon X \to E$ with derivative $L \in \mathcal{L}(E, F)$* if
$\|f(y) - f(x) - L(\varphi(y) - \varphi(x))\| / d(y, x) \to 0$ as $y \to x$ ($y \ne x$). -/
def HasChartDerivAt (f : X → F) (φ : X → E) (L : E →L[ℝ] F) (x : X) : Prop :=
  Tendsto (fun y : X ↦ ‖f y - f x - L (φ y - φ x)‖ / dist y x) (𝓝[≠] x) (𝓝 0)

/-- Definitional unfolding of `MeasureTheory.HasChartDerivAt`. -/
theorem hasChartDerivAt_def (f : X → F) (φ : X → E) (L : E →L[ℝ] F) (x : X) :
    HasChartDerivAt f φ L x =
      Tendsto (fun y : X ↦ ‖f y - f x - L (φ y - φ x)‖ / dist y x) (𝓝[≠] x) (𝓝 0) := rfl

/-- Characterization of `MeasureTheory.HasChartDerivAt` by its defining limit. -/
@[simp, grind =]
theorem hasChartDerivAt_iff {f : X → F} {φ : X → E} {L : E →L[ℝ] F} {x : X} :
    HasChartDerivAt f φ L x ↔
      Tendsto (fun y : X ↦ ‖f y - f x - L (φ y - φ x)‖ / dist y x) (𝓝[≠] x) (𝓝 0) := Iff.rfl

/-- Real-valued specialization of `MeasureTheory.HasChartDerivAt` using absolute value. -/
theorem hasChartDerivAt_real_iff {f : X → ℝ} {φ : X → E} {L : E →L[ℝ] ℝ} {x : X} :
    HasChartDerivAt f φ L x ↔
      Tendsto (fun y : X ↦ |f y - f x - L (φ y - φ x)| / dist y x) (𝓝[≠] x) (𝓝 0) := by
  simp only [HasChartDerivAt, Real.norm_eq_abs]

/-- Chart differentiability `HasChartDerivAt f φ L x` is equivalent to the vanishing of the
pointwise local Lipschitz constant of `y ↦ f y - L (φ y)` at `x`. -/
theorem hasChartDerivAt_iff_localLipschitzConstant_sub_eq_zero {f : X → F} {φ : X → E}
    {L : E →L[ℝ] F} {x : X} :
    HasChartDerivAt f φ L x ↔
      TauCeti.localLipschitzConstant (fun y ↦ f y - L (φ y)) x = 0 := by
  rw [localLipschitzConstant_eq_zero_iff_tendsto_zero, hasChartDerivAt_iff]
  have hcongr : (fun y : X ↦ edist (f y - L (φ y)) (f x - L (φ x)) / edist y x) =ᶠ[𝓝[≠] x]
      (fun y : X ↦ ENNReal.ofReal (‖f y - f x - L (φ y - φ x)‖ / dist y x)) := by
    filter_upwards [self_mem_nhdsWithin] with y (hy : y ≠ x)
    have hdist_pos : 0 < dist y x := dist_pos.mpr hy
    rw [edist_dist, edist_dist, dist_eq_norm, ENNReal.ofReal_div_of_pos hdist_pos]
    congr 2
    rw [map_sub]
    abel_nf
  rw [tendsto_congr' hcongr]
  constructor
  · intro h
    simpa only [ENNReal.ofReal_zero, Function.comp_def] using
      (ENNReal.continuous_ofReal.tendsto 0).comp h
  · intro h
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hlt := (ENNReal.tendsto_nhds_zero.mp h) (ENNReal.ofReal (ε / 2))
      (ENNReal.ofReal_pos.mpr (half_pos hε))
    filter_upwards [hlt] with y hy
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (norm_nonneg _) dist_nonneg)]
    have hle := (ENNReal.ofReal_le_ofReal_iff (half_pos hε).le).mp hy
    linarith

/-- If $f$ is chart-differentiable at $x$ with respect to $\varphi$ with derivative $L$, then
$\mathrm{Lip}(L \circ \varphi)(x) = \mathrm{Lip}(f)(x)$. -/
theorem HasChartDerivAt.localLipschitzConstant_comp_eq {f : X → F} {φ : X → E} {L : E →L[ℝ] F}
    {x : X} (h : HasChartDerivAt f φ L x) :
    TauCeti.localLipschitzConstant (fun y ↦ L (φ y)) x = TauCeti.localLipschitzConstant f x := by
  have h0 : TauCeti.localLipschitzConstant (fun y ↦ f y - L (φ y)) x = 0 :=
    hasChartDerivAt_iff_localLipschitzConstant_sub_eq_zero.mp h
  refine le_antisymm ?_ ?_
  · have heq : (fun y ↦ L (φ y)) = f - (fun y ↦ f y - L (φ y)) := by
      ext y; simp
    rw [heq]
    exact (localLipschitzConstant_sub_le f (fun y ↦ f y - L (φ y)) x).trans (by rw [h0, add_zero])
  · have heq : f = (fun y ↦ L (φ y)) + (fun y ↦ f y - L (φ y)) := by
      ext y; simp
    conv_lhs => rw [heq]
    exact (TauCeti.localLipschitzConstant_add_le (fun y ↦ L (φ y)) (fun y ↦ f y - L (φ y)) x).trans
      (by rw [h0, add_zero])

/-- Sum rule for `MeasureTheory.HasChartDerivAt`. -/
theorem HasChartDerivAt.add {f g : X → F} {φ : X → E} {Lf Lg : E →L[ℝ] F} {x : X}
    (hf : HasChartDerivAt f φ Lf x) (hg : HasChartDerivAt g φ Lg x) :
    HasChartDerivAt (fun y ↦ f y + g y) φ (Lf + Lg) x := by
  rw [hasChartDerivAt_iff_localLipschitzConstant_sub_eq_zero] at hf hg ⊢
  have heq : (fun y ↦ f y + g y - (Lf + Lg) (φ y)) =
      (fun y ↦ f y - Lf (φ y)) + (fun y ↦ g y - Lg (φ y)) := by
    ext y; simp only [add_apply, Pi.add_apply]; abel_nf
  rw [heq]
  exact nonpos_iff_eq_zero.mp <|
    (TauCeti.localLipschitzConstant_add_le _ _ x).trans (by rw [hf, hg, add_zero])

/-- Difference rule for `MeasureTheory.HasChartDerivAt`. -/
theorem HasChartDerivAt.sub {f g : X → F} {φ : X → E} {Lf Lg : E →L[ℝ] F} {x : X}
    (hf : HasChartDerivAt f φ Lf x) (hg : HasChartDerivAt g φ Lg x) :
    HasChartDerivAt (fun y ↦ f y - g y) φ (Lf - Lg) x := by
  rw [hasChartDerivAt_iff_localLipschitzConstant_sub_eq_zero] at hf hg ⊢
  have heq : (fun y ↦ f y - g y - (Lf - Lg) (φ y)) =
      (fun y ↦ f y - Lf (φ y)) - (fun y ↦ g y - Lg (φ y)) := by
    ext y; simp only [sub_apply, Pi.sub_apply]; abel_nf
  rw [heq]
  exact nonpos_iff_eq_zero.mp <|
    (localLipschitzConstant_sub_le _ _ x).trans (by rw [hf, hg, add_zero])

/-- Scalar multiplication rule for `MeasureTheory.HasChartDerivAt`. -/
theorem HasChartDerivAt.const_smul {f : X → F} {φ : X → E} {L : E →L[ℝ] F} {x : X}
    (hf : HasChartDerivAt f φ L x) (c : ℝ) :
    HasChartDerivAt (fun y ↦ c • f y) φ (c • L) x := by
  rw [hasChartDerivAt_iff_localLipschitzConstant_sub_eq_zero] at hf ⊢
  have heq : (fun y ↦ c • f y - (c • L) (φ y)) = c • (fun y ↦ f y - L (φ y)) := by
    ext y; simp [smul_sub]
  rw [heq, TauCeti.localLipschitzConstant_const_smul, hf, mul_zero]

/-- Constant functions have chart derivative `0` with respect to every chart map. -/
theorem hasChartDerivAt_const (c : F) (φ : X → E) (x : X) :
    HasChartDerivAt (fun _ ↦ c) φ 0 x := by
  simpa [HasChartDerivAt] using
    (tendsto_const_nhds : Tendsto (fun _ : X ↦ (0 : ℝ)) (𝓝[≠] x) (𝓝 0))

/-- Classical Fréchet differentiability `HasFDerivAt f L x` implies chart differentiability with
respect to `id`. -/
theorem hasChartDerivAt_id_of_hasFDerivAt {f : E → F} {L : E →L[ℝ] F} {x : E}
    (h : HasFDerivAt f L x) : HasChartDerivAt f id L x := by
  rw [hasChartDerivAt_iff]
  have ho := h.isLittleO.norm_norm.tendsto_div_nhds_zero
  refine (ho.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y _
  simp [dist_eq_norm]

end ChartDeriv

/-! ### Lipschitz Charts and Lipschitz Differentiability Spaces -/

section ChartsAndSpaces

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- A *Euclidean Lipschitz chart* $(U, \varphi)$ of dimension $n$ for a measure $\mu$ on $X$:
$U$ is measurable with $\mu(U) > 0$, $\varphi \colon X \to \mathbb{R}^n$ is globally Lipschitz,
and every globally Lipschitz function $f \colon X \to \mathbb{R}$ has a unique chart derivative
with respect to $\varphi$ at $\mu$-almost every $x \in U$. -/
def IsLipschitzChart (μ : Measure X) (U : Set X) (n : ℕ)
    (φ : X → EuclideanSpace ℝ (Fin n)) : Prop :=
  MeasurableSet U ∧ 0 < μ U ∧ (∃ K : ℝ≥0, LipschitzWith K φ) ∧
    ∀ (f : X → ℝ), (∃ K : ℝ≥0, LipschitzWith K f) →
      ∀ᵐ x ∂μ, x ∈ U → ∃! L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ, HasChartDerivAt f φ L x

/-- Definitional unfolding of `MeasureTheory.IsLipschitzChart`. -/
theorem isLipschitzChart_def (μ : Measure X) (U : Set X) (n : ℕ)
    (φ : X → EuclideanSpace ℝ (Fin n)) :
    IsLipschitzChart μ U n φ =
      (MeasurableSet U ∧ 0 < μ U ∧ (∃ K : ℝ≥0, LipschitzWith K φ) ∧
        ∀ (f : X → ℝ), (∃ K : ℝ≥0, LipschitzWith K f) →
          ∀ᵐ x ∂μ, x ∈ U → ∃! L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ, HasChartDerivAt f φ L x) :=
  rfl

/-- Characterization of `MeasureTheory.IsLipschitzChart` by its defining conditions. -/
@[simp, grind =]
theorem isLipschitzChart_iff {μ : Measure X} {U : Set X} {n : ℕ}
    {φ : X → EuclideanSpace ℝ (Fin n)} :
    IsLipschitzChart μ U n φ ↔
      MeasurableSet U ∧ 0 < μ U ∧ (∃ K : ℝ≥0, LipschitzWith K φ) ∧
        ∀ (f : X → ℝ), (∃ K : ℝ≥0, LipschitzWith K f) →
          ∀ᵐ x ∂μ, x ∈ U → ∃! L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ, HasChartDerivAt f φ L x :=
  Iff.rfl

/-- A metric measure space $(X, d, \mu)$ is a *Lipschitz differentiability space* if $X$ is
covered $\mu$-a.e. by countably many Euclidean Lipschitz charts $(U_i, \varphi_i)$ of uniformly
bounded dimension $n_i \le N$. -/
def IsLipschitzDiffSpace (μ : Measure X) : Prop :=
  ∃ (I : Set ℕ) (n : ℕ → ℕ) (U : ℕ → Set X) (φ : ∀ i, X → EuclideanSpace ℝ (Fin (n i))) (N : ℕ),
    (∀ i ∈ I, n i ≤ N ∧ IsLipschitzChart μ (U i) (n i) (φ i)) ∧
      μ (Set.univ \ ⋃ i ∈ I, U i) = 0

/-- Definitional unfolding of `MeasureTheory.IsLipschitzDiffSpace`. -/
theorem isLipschitzDiffSpace_def (μ : Measure X) :
    IsLipschitzDiffSpace μ =
      (∃ (I : Set ℕ) (n : ℕ → ℕ) (U : ℕ → Set X)
        (φ : ∀ i, X → EuclideanSpace ℝ (Fin (n i))) (N : ℕ),
        (∀ i ∈ I, n i ≤ N ∧ IsLipschitzChart μ (U i) (n i) (φ i)) ∧
          μ (Set.univ \ ⋃ i ∈ I, U i) = 0) := rfl

/-- Characterization of `MeasureTheory.IsLipschitzDiffSpace` by its chart atlas. -/
@[simp, grind =]
theorem isLipschitzDiffSpace_iff {μ : Measure X} :
    IsLipschitzDiffSpace μ ↔
      ∃ (I : Set ℕ) (n : ℕ → ℕ) (U : ℕ → Set X)
        (φ : ∀ i, X → EuclideanSpace ℝ (Fin (n i))) (N : ℕ),
        (∀ i ∈ I, n i ≤ N ∧ IsLipschitzChart μ (U i) (n i) (φ i)) ∧
          μ (Set.univ \ ⋃ i ∈ I, U i) = 0 := Iff.rfl

/-- A single full-measure Lipschitz chart makes $(X, d, \mu)$ a Lipschitz differentiability
space. -/
theorem IsLipschitzChart.isLipschitzDiffSpace_of_compl_eq_zero {μ : Measure X} {U : Set X}
    {n : ℕ} {φ : X → EuclideanSpace ℝ (Fin n)} (hchart : IsLipschitzChart μ U n φ)
    (hcompl : μ Uᶜ = 0) : IsLipschitzDiffSpace μ := by
  refine ⟨{0}, fun _ ↦ n, fun _ ↦ U, fun _ ↦ φ, n, ?_, ?_⟩
  · intro i hi
    simp only [mem_singleton_iff] at hi
    subst hi
    exact ⟨le_rfl, hchart⟩
  · simpa [compl_eq_univ_sdiff] using hcompl

end ChartsAndSpaces

/-! ### $\lambda$-Independence, Structured Charts, and Bate's Lemma 3.4 -/

section StructuredCharts

variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A map $\varphi \colon X \to E$ is *$\lambda$-independent at $x_0$* if $\lambda > 0$ and
$\lambda \|L\| \le \mathrm{Lip}(L \circ \varphi)(x_0)$ for every $L \in E^*$. -/
def IsLipIndependentAt (φ : X → E) (lam : ℝ) (x₀ : X) : Prop :=
  0 < lam ∧ ∀ L : E →L[ℝ] ℝ,
    ENNReal.ofReal lam * ‖L‖ₑ ≤ TauCeti.localLipschitzConstant (fun y ↦ L (φ y)) x₀

/-- Definitional unfolding of `MeasureTheory.IsLipIndependentAt`. -/
theorem isLipIndependentAt_def (φ : X → E) (lam : ℝ) (x₀ : X) :
    IsLipIndependentAt φ lam x₀ =
      (0 < lam ∧ ∀ L : E →L[ℝ] ℝ,
        ENNReal.ofReal lam * ‖L‖ₑ ≤ TauCeti.localLipschitzConstant (fun y ↦ L (φ y)) x₀) := rfl

/-- Characterization of `MeasureTheory.IsLipIndependentAt` by its lower bound on all functionals.
-/
@[simp, grind =]
theorem isLipIndependentAt_iff {φ : X → E} {lam : ℝ} {x₀ : X} :
    IsLipIndependentAt φ lam x₀ ↔
      0 < lam ∧ ∀ L : E →L[ℝ] ℝ,
        ENNReal.ofReal lam * ‖L‖ₑ ≤ TauCeti.localLipschitzConstant (fun y ↦ L (φ y)) x₀ := Iff.rfl

/-- **Bate Lemma 3.4 (`ℝ≥0∞` form)**: if $\varphi$ is $\lambda$-independent at $x_0$ and $f$ is
chart-differentiable with respect to $\varphi$ at $x_0$ with derivative $L$, then
$\|L\|_e \le \mathrm{Lip}(f)(x_0) / \lambda$. -/
theorem HasChartDerivAt.enorm_le_div_of_isLipIndependentAt {f : X → ℝ} {φ : X → E}
    {L : E →L[ℝ] ℝ} {lam : ℝ} {x₀ : X}
    (hind : IsLipIndependentAt φ lam x₀) (hdiff : HasChartDerivAt f φ L x₀) :
    ‖L‖ₑ ≤ TauCeti.localLipschitzConstant f x₀ / ENNReal.ofReal lam := by
  have hlam0 : ENNReal.ofReal lam ≠ 0 := (ENNReal.ofReal_pos.mpr hind.1).ne'
  rw [ENNReal.le_div_iff_mul_le (Or.inl hlam0) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact (hind.2 L).trans_eq hdiff.localLipschitzConstant_comp_eq

/-- **Bate Lemma 3.4 (`ℝ` form)**: if $\varphi$ is $\lambda$-independent at $x_0$, $f$ is
chart-differentiable with respect to $\varphi$ at $x_0$ with derivative $L$, and
$\mathrm{Lip}(f)(x_0) < \infty$, then $\|L\| \le \mathrm{Lip}(f)(x_0) / \lambda$. -/
theorem HasChartDerivAt.norm_le_div_of_isLipIndependentAt {f : X → ℝ} {φ : X → E}
    {L : E →L[ℝ] ℝ} {lam : ℝ} {x₀ : X}
    (hind : IsLipIndependentAt φ lam x₀) (hdiff : HasChartDerivAt f φ L x₀)
    (hfin : TauCeti.localLipschitzConstant f x₀ ≠ ⊤) :
    ‖L‖ ≤ (TauCeti.localLipschitzConstant f x₀).toReal / lam := by
  have henn := hdiff.enorm_le_div_of_isLipIndependentAt hind
  have hdiv_top : TauCeti.localLipschitzConstant f x₀ / ENNReal.ofReal lam ≠ ⊤ :=
    (ENNReal.div_lt_top hfin (ENNReal.ofReal_pos.mpr hind.1).ne').ne
  have htoReal := ENNReal.toReal_mono hdiv_top henn
  rwa [ENNReal.toReal_div, ENNReal.toReal_ofReal hind.1.le, toReal_eNorm] at htoReal

/-- **Bate Lemma 3.4 for globally `K`-Lipschitz maps**: $\|L\| \le K / \lambda$. -/
theorem HasChartDerivAt.norm_le_div_of_lipschitzWith {f : X → ℝ} {φ : X → E}
    {L : E →L[ℝ] ℝ} {K : ℝ≥0} {lam : ℝ} {x₀ : X}
    (hind : IsLipIndependentAt φ lam x₀) (hdiff : HasChartDerivAt f φ L x₀)
    (hf : LipschitzWith K f) :
    ‖L‖ ≤ (K : ℝ) / lam := by
  have hlip : TauCeti.localLipschitzConstant f x₀ ≤ K := hf.localLipschitzConstant_le x₀
  have hfin : TauCeti.localLipschitzConstant f x₀ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top hlip
  refine (hdiff.norm_le_div_of_isLipIndependentAt hind hfin).trans ?_
  exact div_le_div_of_nonneg_right (by
    simpa using ENNReal.toReal_mono ENNReal.coe_ne_top hlip) hind.1.le

/-- Uniqueness of the chart derivative at any $\lambda$-independent point. -/
theorem IsLipIndependentAt.unique_hasChartDerivAt {f : X → ℝ} {φ : X → E} {lam : ℝ} {x₀ : X}
    (hind : IsLipIndependentAt φ lam x₀) {L₁ L₂ : E →L[ℝ] ℝ}
    (h₁ : HasChartDerivAt f φ L₁ x₀) (h₂ : HasChartDerivAt f φ L₂ x₀) : L₁ = L₂ := by
  have hsub : HasChartDerivAt (fun _ ↦ (0 : ℝ)) φ (L₁ - L₂) x₀ := by
    simpa only [sub_self] using h₁.sub h₂
  have hle := hsub.enorm_le_div_of_isLipIndependentAt hind
  rw [TauCeti.localLipschitzConstant_const, ENNReal.zero_div] at hle
  have h0 : ‖L₁ - L₂‖ₑ = 0 := nonpos_iff_eq_zero.mp hle
  exact sub_eq_zero.mp (eNorm_eq_zero.mp h0)

/-- Directional testing criterion for $\lambda$-independence into `EuclideanSpace ℝ (Fin n)`:
if for every scale $R > 0$ and every unit vector $v \in \mathbb{S}^{n-1}$ there exists a point
$y$ with $0 < d(y, x_0) < R$ and $|\langle \varphi(y) - \varphi(x_0), v \rangle| / d(y, x_0) \ge
\lambda$, then $\varphi$ is $\lambda$-independent at $x_0$. -/
theorem isLipIndependentAt_of_directional_lower_bound {n : ℕ} {φ : X → EuclideanSpace ℝ (Fin n)}
    {lam : ℝ} {x₀ : X} (hlam : 0 < lam)
    (hdir : ∀ R > 0, ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 →
      ∃ y : X, 0 < dist y x₀ ∧ dist y x₀ < R ∧
        lam ≤ |⟪φ y - φ x₀, v⟫| / dist y x₀) :
    IsLipIndependentAt φ lam x₀ := by
  refine ⟨hlam, fun L ↦ ?_⟩
  by_cases hL : L = 0
  · simp [hL]
  let w : EuclideanSpace ℝ (Fin n) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm L
  have hw_norm : ‖w‖ = ‖L‖ := by simp [w]
  have hL_pos : 0 < ‖L‖ := norm_pos_iff.mpr hL
  have hw_pos : 0 < ‖w‖ := hw_norm.symm ▸ hL_pos
  let v : EuclideanSpace ℝ (Fin n) := ‖w‖⁻¹ • w
  have hv_norm : ‖v‖ = 1 := by
    simp [v, norm_smul, inv_mul_cancel₀ hw_pos.ne']
  have hL_eq : ∀ z : EuclideanSpace ℝ (Fin n), L z = ⟪w, z⟫ := fun z ↦ by
    have := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).apply_symm_apply L
    exact (congrArg (fun T : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ T z) this).symm
  rw [TauCeti.localLipschitzConstant_def]
  refine le_limsup_of_frequently_le ?_
  rw [(Metric.nhdsWithin_basis_ball (x := x₀) (s := ({x₀} : Set X)ᶜ)).frequently_iff]
  intro R hR
  obtain ⟨y, hy_pos, hy_lt, hy_dir⟩ := hdir R hR v hv_norm
  refine ⟨y, ⟨Metric.mem_ball.mpr hy_lt, dist_pos.mp hy_pos⟩, ?_⟩
  have hinner : |L (φ y) - L (φ x₀)| = ‖L‖ * |⟪φ y - φ x₀, v⟫| := by
    have hv_inner : ⟪w, φ y - φ x₀⟫ = ‖w‖ * ⟪φ y - φ x₀, v⟫ := by
      calc ⟪w, φ y - φ x₀⟫ = ⟪φ y - φ x₀, w⟫ := real_inner_comm _ _
        _ = ‖w‖ * (‖w‖⁻¹ * ⟪φ y - φ x₀, w⟫) := by
            rw [← mul_assoc, mul_inv_cancel₀ hw_pos.ne', one_mul]
        _ = ‖w‖ * ⟪φ y - φ x₀, v⟫ := by rw [inner_smul_right]
    rw [← map_sub, hL_eq, hv_inner, abs_mul, abs_of_pos hw_pos, hw_norm]
  have hreal : lam * ‖L‖ ≤ |L (φ y) - L (φ x₀)| / dist y x₀ := by
    rw [hinner, mul_div_assoc, mul_comm lam ‖L‖]
    exact mul_le_mul_of_nonneg_left hy_dir hL_pos.le
  rw [edist_dist, edist_dist, Real.dist_eq, ← ENNReal.ofReal_div_of_pos hy_pos,
    ← ofReal_norm, ← ENNReal.ofReal_mul hlam.le]
  exact ENNReal.ofReal_le_ofReal hreal

/-- A *$\lambda$-structured Lipschitz chart* $(U, \varphi)$ of dimension $n$ for $\mu$: a
Lipschitz chart with $\lambda > 0$ on which $\varphi$ is $\lambda$-independent at every
$x \in U$. -/
def IsStructuredLipschitzChart [MeasurableSpace X] (μ : Measure X) (U : Set X) (n : ℕ)
    (φ : X → EuclideanSpace ℝ (Fin n)) (lam : ℝ) : Prop :=
  0 < lam ∧ IsLipschitzChart μ U n φ ∧ ∀ x ∈ U, IsLipIndependentAt φ lam x

/-- Definitional unfolding of `MeasureTheory.IsStructuredLipschitzChart`. -/
theorem isStructuredLipschitzChart_def [MeasurableSpace X] (μ : Measure X) (U : Set X) (n : ℕ)
    (φ : X → EuclideanSpace ℝ (Fin n)) (lam : ℝ) :
    IsStructuredLipschitzChart μ U n φ lam =
      (0 < lam ∧ IsLipschitzChart μ U n φ ∧ ∀ x ∈ U, IsLipIndependentAt φ lam x) := rfl

/-- Characterization of `MeasureTheory.IsStructuredLipschitzChart`. -/
@[simp, grind =]
theorem isStructuredLipschitzChart_iff [MeasurableSpace X] {μ : Measure X} {U : Set X} {n : ℕ}
    {φ : X → EuclideanSpace ℝ (Fin n)} {lam : ℝ} :
    IsStructuredLipschitzChart μ U n φ lam ↔
      0 < lam ∧ IsLipschitzChart μ U n φ ∧ ∀ x ∈ U, IsLipIndependentAt φ lam x := Iff.rfl

/-- Chart-level **Bate Lemma 3.4**: on a $\lambda$-structured Lipschitz chart $(U, \varphi)$, the
operator norm of any chart derivative at $x_0 \in U$ satisfies
$\|L\| \le \mathrm{Lip}(f)(x_0) / \lambda$. -/
theorem IsStructuredLipschitzChart.norm_deriv_le [MeasurableSpace X] {μ : Measure X} {U : Set X}
    {n : ℕ} {φ : X → EuclideanSpace ℝ (Fin n)} {lam : ℝ}
    (hchart : IsStructuredLipschitzChart μ U n φ lam) {f : X → ℝ}
    {L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {x₀ : X} (hx₀ : x₀ ∈ U) (hdiff : HasChartDerivAt f φ L x₀)
    (hfin : TauCeti.localLipschitzConstant f x₀ ≠ ⊤) :
    ‖L‖ ≤ (TauCeti.localLipschitzConstant f x₀).toReal / lam :=
  hdiff.norm_le_div_of_isLipIndependentAt (hchart.2.2 x₀ hx₀) hfin

end StructuredCharts

/-! ### Nontrivial Positive and Negative Witnesses -/

section Witnesses

/-- The identity map on any real normed space `E` is `1`-independent at every point. -/
theorem isLipIndependentAt_id {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x₀ : E) :
    IsLipIndependentAt (id : E → E) 1 x₀ := by
  refine ⟨zero_lt_one, fun L ↦ ?_⟩
  rw [ENNReal.ofReal_one, one_mul, TauCeti.localLipschitzConstant_def]
  refine le_of_forall_lt_imp_le_of_dense fun b hb ↦ ?_
  have hb_top : b ≠ ⊤ := ne_top_of_lt (hb.trans_le eNorm_lt_top.le)
  have hreal_lt : b.toReal < ‖L‖ := by
    rw [← ofReal_norm] at hb
    exact (ENNReal.toReal_lt_toReal hb_top ENNReal.ofReal_ne_top).mpr hb |>.trans_eq
      (ENNReal.toReal_ofReal (norm_nonneg L))
  obtain ⟨v, hv⟩ : ∃ v : E, v ≠ 0 ∧ b.toReal * ‖v‖ < ‖L v‖ := by
    by_contra! hall
    have hle : ‖L‖ ≤ b.toReal :=
      ContinuousLinearMap.opNorm_le_bound L ENNReal.toReal_nonneg fun v ↦ by
        rcases eq_or_ne v 0 with rfl | hv0
        · simp
        · exact hall v hv0
    linarith
  refine le_limsup_of_frequently_le ?_
  rw [(Metric.nhdsWithin_basis_ball (x := x₀) (s := ({x₀} : Set E)ᶜ)).frequently_iff]
  intro R hR
  let t : ℝ := (R / 2) / ‖v‖
  have ht_pos : 0 < t := div_pos (half_pos hR) (norm_pos_iff.mpr hv.1)
  let y : E := x₀ + t • v
  have hy_dist : dist y x₀ = R / 2 := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
    dsimp [t]; field_simp [(norm_pos_iff.mpr hv.1).ne']
  have hy_ne : y ≠ x₀ := dist_pos.mp (hy_dist.symm ▸ half_pos hR)
  refine ⟨y, ⟨Metric.mem_ball.mpr (hy_dist.symm ▸ half_lt_self hR), hy_ne⟩, ?_⟩
  have hquot : ‖L y - L x₀‖ / dist y x₀ = ‖L v‖ / ‖v‖ := by
    rw [← map_sub, show y - x₀ = t • v by simp [y], map_smul, norm_smul,
      Real.norm_of_nonneg ht_pos.le, dist_eq_norm, show y - x₀ = t • v by simp [y], norm_smul,
      Real.norm_of_nonneg ht_pos.le, mul_div_mul_left _ _ ht_pos.ne']
  have hreal : b.toReal ≤ ‖L y - L x₀‖ / dist y x₀ := by
    rw [hquot, le_div_iff₀ (norm_pos_iff.mpr hv.1)]
    exact hv.2.le
  rw [← ENNReal.ofReal_toReal hb_top, edist_dist, edist_dist, dist_eq_norm,
    ← ENNReal.ofReal_div_of_pos (dist_pos.mpr hy_ne)]
  exact ENNReal.ofReal_le_ofReal hreal

/-- By Rademacher's theorem, `(Set.univ, id)` is a `1`-structured Lipschitz chart on
`EuclideanSpace ℝ (Fin n)` with Lebesgue measure `volume`. -/
theorem isStructuredLipschitzChart_euclideanSpace_volume (n : ℕ) :
    IsStructuredLipschitzChart (volume : Measure (EuclideanSpace ℝ (Fin n))) Set.univ n id 1 := by
  refine ⟨zero_lt_one, ⟨MeasurableSet.univ, ?_, ⟨1, LipschitzWith.id⟩, ?_⟩,
    fun x _ ↦ isLipIndependentAt_id x⟩
  · exact pos_iff_ne_zero.mpr (IsOpen.measure_ne_zero volume isOpen_univ univ_nonempty)
  · intro f ⟨K, hf⟩
    filter_upwards [hf.ae_differentiableAt (μ := volume)] with x hx _
    refine ⟨fderiv ℝ f x, hasChartDerivAt_id_of_hasFDerivAt hx.hasFDerivAt, fun L hL ↦ ?_⟩
    exact (isLipIndependentAt_id x).unique_hasChartDerivAt hL
      (hasChartDerivAt_id_of_hasFDerivAt hx.hasFDerivAt)

/-- `(Set.univ, id)` is a Lipschitz chart on `EuclideanSpace ℝ (Fin n)` with Lebesgue measure. -/
theorem isLipschitzChart_euclideanSpace_volume (n : ℕ) :
    IsLipschitzChart (volume : Measure (EuclideanSpace ℝ (Fin n))) Set.univ n id :=
  (isStructuredLipschitzChart_euclideanSpace_volume n).2.1

/-- For every `n : ℕ`, `EuclideanSpace ℝ (Fin n)` with Lebesgue measure is a Lipschitz
differentiability space. -/
theorem isLipschitzDiffSpace_euclideanSpace_volume (n : ℕ) :
    IsLipschitzDiffSpace (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  (isLipschitzChart_euclideanSpace_volume n).isLipschitzDiffSpace_of_compl_eq_zero (by simp)

/-- The real line `ℝ` with Lebesgue measure is a Lipschitz differentiability space. -/
theorem isLipschitzDiffSpace_real_volume : IsLipschitzDiffSpace (volume : Measure ℝ) := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e₀]
  let φ : ℝ → EuclideanSpace ℝ (Fin 1) := fun x ↦ x • e₀
  let π : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hπφ : ∀ x : ℝ, π (φ x) = x := fun x ↦ by simp [φ, π, e₀]
  have hφπ : ∀ v : EuclideanSpace ℝ (Fin 1), φ (π v) = v := fun v ↦ by
    ext i; fin_cases i; simp [φ, π, e₀]
  have hφ_iso : Isometry φ := Isometry.of_dist_eq fun x y ↦ by
    rw [dist_eq_norm, Real.dist_eq, show φ x - φ y = (x - y) • e₀ by simp [φ, sub_smul],
      norm_smul, Real.norm_eq_abs, he₀_norm, mul_one]
  have hchart : IsLipschitzChart (volume : Measure ℝ) Set.univ 1 φ := by
    refine ⟨MeasurableSet.univ,
      pos_iff_ne_zero.mpr (IsOpen.measure_ne_zero volume isOpen_univ univ_nonempty),
      ⟨1, hφ_iso.lipschitzWith⟩, fun f ⟨K, hf⟩ ↦ ?_⟩
    filter_upwards [hf.ae_differentiableAt (μ := volume)] with x hx _
    have h1 := hasChartDerivAt_id_of_hasFDerivAt hx.hasFDerivAt
    refine ⟨(fderiv ℝ f x).comp π, ?_, fun L' hL' ↦ ?_⟩
    · exact h1.congr fun y ↦ by simp [map_sub, hπφ]
    · let T : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
        ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) e₀
      have hL'_id : HasChartDerivAt f id (L'.comp T) x :=
        hL'.congr fun y ↦ by simp [T, φ, map_sub]
      have heq := (isLipIndependentAt_id x).unique_hasChartDerivAt hL'_id h1
      ext v
      simpa [T, φ, hφπ] using congrArg (fun S : ℝ →L[ℝ] ℝ ↦ S (π v)) heq
  exact hchart.isLipschitzDiffSpace_of_compl_eq_zero (by simp)

/-- A constant map into `EuclideanSpace ℝ (Fin n)` with `0 < n` is never $\lambda$-independent. -/
theorem not_isLipIndependentAt_const {X : Type*} [MetricSpace X] {n : ℕ} (hn : 0 < n)
    (c : EuclideanSpace ℝ (Fin n)) (lam : ℝ) (x₀ : X) :
    ¬ IsLipIndependentAt (fun _ : X ↦ c) lam x₀ := by
  rintro ⟨hlam, hind⟩
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj ⟨0, hn⟩
  have hL_ne : L ≠ 0 := fun h0 ↦ by
    simpa [L] using congrArg (fun T : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦
      T (EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ))) h0
  have hle := hind L
  rw [TauCeti.localLipschitzConstant_const] at hle
  exact not_lt_of_ge hle
    (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hlam).ne' (eNorm_ne_zero.mpr hL_ne))

/-- A constant map into `EuclideanSpace ℝ (Fin n)` with `0 < n` is never a Lipschitz chart. -/
theorem not_isLipschitzChart_const {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (U : Set X) {n : ℕ} (hn : 0 < n) (c : EuclideanSpace ℝ (Fin n)) :
    ¬ IsLipschitzChart μ U n (fun _ ↦ c) := by
  rintro ⟨_, hμU, _, hdiff⟩
  have hae := hdiff (fun _ ↦ 0) ⟨0, LipschitzWith.const 0⟩
  have hne : ∃ x ∈ U, ∃! L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ,
      HasChartDerivAt (fun _ ↦ (0 : ℝ)) (fun _ ↦ c) L x := by
    by_contra! hnone
    exact hμU.ne' <| measure_mono_null
      (t := {x | ¬ (x ∈ U → ∃! L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ,
        HasChartDerivAt (fun _ ↦ (0 : ℝ)) (fun _ ↦ c) L x)})
      (fun x hx h ↦ hnone x hx (h hx)) hae
  obtain ⟨x, _, L, _, huniq⟩ := hne
  let L₁ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj ⟨0, hn⟩
  have h01 : L₁ = 0 := (huniq L₁ (by
    simpa [HasChartDerivAt] using
      (tendsto_const_nhds : Tendsto (fun _ : X ↦ (0 : ℝ)) (𝓝[≠] x) (𝓝 0)))).trans
    (huniq 0 (hasChartDerivAt_const 0 _ x)).symm
  simpa [L₁] using congrArg (fun T : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦
    T (EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ))) h01

/-- The Dirac measure $\delta_0$ on $\mathbb{R}$ is **not** a Lipschitz differentiability space
(even though it is a finite Borel measure on $\mathbb{R}$). -/
theorem not_isLipschitzDiffSpace_dirac_real :
    ¬ IsLipschitzDiffSpace (Measure.dirac (0 : ℝ)) := by
  rintro ⟨I, n, U, φ, _, hcharts, hcov⟩
  have hmem_union : (0 : ℝ) ∈ ⋃ i ∈ I, U i := by
    by_contra hnot
    have h1 : (Measure.dirac (0 : ℝ)) (Set.univ \ ⋃ i ∈ I, U i) = 1 :=
      Measure.dirac_apply_of_mem ⟨mem_univ 0, hnot⟩
    exact zero_ne_one (hcov.symm.trans h1)
  obtain ⟨i, hiI, h0Ui⟩ := mem_iUnion₂.mp hmem_union
  obtain ⟨_, _, ⟨K, hφK⟩, hdiff⟩ := (hcharts i hiI).2
  let t : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ k
  let w : ℕ → EuclideanSpace ℝ (Fin (n i)) := fun k ↦ (2 : ℝ) ^ k • (φ i (t k) - φ i 0)
  have hw_bdd : ∀ k : ℕ, w k ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n i))) (K : ℝ) := by
    intro k
    rw [Metric.mem_closedBall, dist_zero_right]
    dsimp [w]; rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hlip : ‖φ i (t k) - φ i 0‖ ≤ (K : ℝ) * (1 / 2 : ℝ) ^ k := by
      simpa [dist_eq_norm, Real.dist_eq, t, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2) ^ k)]
        using hφK.dist_le_mul (t k) 0
    calc (2 : ℝ) ^ k * ‖φ i (t k) - φ i 0‖
        ≤ (2 : ℝ) ^ k * ((K : ℝ) * (1 / 2 : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left hlip (by positivity)
      _ = (K : ℝ) * ((2 : ℝ) * (1 / 2 : ℝ)) ^ k := by rw [mul_pow]; ring
      _ = (K : ℝ) := by norm_num
  obtain ⟨wstar, _, a, ha_strict, ha_tend⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n i))) (K : ℝ)).tendsto_subseq hw_bdd
  let s : ℕ → ℝ := fun m ↦ t (a m)
  let g : ℕ → ℝ := fun m ↦ if Even m then 0 else (1 / 4 : ℝ) * s m
  have hs_pos : ∀ m, 0 < s m := fun m ↦ by dsimp [s, t]; positivity
  have hs_half : ∀ {p q : ℕ}, p < q → s q ≤ (1 / 2 : ℝ) * s p := fun {p q} hpq ↦ by
    dsimp [s, t]; rw [← pow_succ']
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (ha_strict hpq)
  have hg_nonneg : ∀ m, 0 ≤ g m := fun m ↦ by
    dsimp [g]; split_ifs
    · exact le_rfl
    · exact mul_nonneg (by norm_num) (hs_pos m).le
  have hg_le : ∀ m, g m ≤ (1 / 4 : ℝ) * s m := fun m ↦ by
    dsimp [g]; split_ifs
    · exact mul_nonneg (by norm_num) (hs_pos m).le
    · exact le_rfl
  have hg_lip_lt : ∀ {p q : ℕ}, p < q → |g p - g q| ≤ |s p - s q| := fun {p q} hpq ↦ by
    have hhalf := hs_half hpq
    have habs : |g p - g q| ≤ (1 / 4 : ℝ) * s p := abs_le.mpr
      ⟨by linarith [hg_nonneg p, hg_le q, hs_pos p], by linarith [hg_nonneg q, hg_le p]⟩
    have hdiff_s : (1 / 4 : ℝ) * s p ≤ s p - s q := by linarith [hs_pos p]
    exact habs.trans (hdiff_s.trans (le_abs_self _))
  have hg_lip : ∀ p q : ℕ, |g p - g q| ≤ |s p - s q| := fun p q ↦ by
    rcases lt_trichotomy p q with hpq | rfl | hqp
    · exact hg_lip_lt hpq
    · simp
    · rw [abs_sub_comm (g p) (g q), abs_sub_comm (s p) (s q)]; exact hg_lip_lt hqp
  let f : ℝ → ℝ := fun x ↦ min |x| (⨅ m : ℕ, (g m + |x - s m|))
  have hbdd : ∀ x : ℝ, BddBelow (Set.range fun m : ℕ ↦ g m + |x - s m|) := fun x ↦
    ⟨0, by rintro _ ⟨m, rfl⟩; exact add_nonneg (hg_nonneg m) (abs_nonneg _)⟩
  have hf_lip : LipschitzWith 1 f := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
    have hstep : ∀ u v : ℝ, f u ≤ f v + |u - v| := fun u v ↦ by
      dsimp only [f]; rw [min_add]
      refine min_le_min (by
        calc |u| = |(u - v) + v| := by ring_nf
          _ ≤ |u - v| + |v| := abs_add_le _ _
          _ = |v| + |u - v| := add_comm _ _) ?_
      rw [← sub_le_iff_le_add]
      refine le_ciInf fun m ↦ sub_le_iff_le_add.mpr ((ciInf_le (hbdd u) m).trans ?_)
      have htri : |u - s m| ≤ |v - s m| + |u - v| := by
        simpa [sub_add_sub_cancel'] using abs_add_le (v - s m) (u - v)
      linarith
    exact abs_sub_le_iff.mpr ⟨by linarith [hstep x y], by rw [abs_sub_comm]; linarith [hstep y x]⟩
  have hf0 : f 0 = 0 := le_antisymm ((min_le_left _ _).trans (by simp))
    (le_min (abs_nonneg _) (le_ciInf fun m ↦ add_nonneg (hg_nonneg m) (abs_nonneg _)))
  have hfs : ∀ m : ℕ, f (s m) = g m := fun m ↦
    le_antisymm ((min_le_right _ _).trans <| (ciInf_le (hbdd (s m)) m).trans_eq (by simp))
      (le_min (by rw [abs_of_pos (hs_pos m)]; linarith [hg_le m, hs_pos m])
        (le_ciInf fun k ↦ by linarith [(abs_sub_le_iff.mp (hg_lip m k)).1]))
  have hex_L : ∃! L : EuclideanSpace ℝ (Fin (n i)) →L[ℝ] ℝ, HasChartDerivAt f (φ i) L 0 := by
    by_contra hnot
    exact one_ne_zero <| (Measure.dirac_apply_of_mem (fun h ↦ hnot (h h0Ui))).symm.trans
      (ae_iff.mp (hdiff f ⟨1, hf_lip⟩))
  obtain ⟨L, hL, -⟩ := hex_L
  have hs_tend : Tendsto s atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        ha_strict.tendsto_atTop)
      (Eventually.of_forall fun m ↦ (hs_pos m).ne')
  have hquot_tend : Tendsto (fun m : ℕ ↦ |g m / s m - L (w (a m))|) atTop (𝓝 0) := by
    refine ((hasChartDerivAt_real_iff.mp hL).comp hs_tend).congr fun m ↦ ?_
    dsimp only [Function.comp_apply]
    have hsm_pos : 0 < s m := hs_pos m
    have hL_scale : L (φ i (s m) - φ i 0) = s m * L (w (a m)) := by
      have hinv : s m • w (a m) = φ i (s m) - φ i 0 := by
        dsimp only [w, s, t]; rw [smul_smul, ← mul_pow]; norm_num
      rw [← hinv, map_smul, smul_eq_mul]
    rw [hfs m, hf0, sub_zero, hL_scale, Real.dist_eq, sub_zero, abs_of_pos hsm_pos,
      ← abs_of_pos hsm_pos]
    nth_rw 3 [abs_of_pos hsm_pos]
    rw [← abs_div, abs_of_pos hsm_pos, sub_div, mul_div_cancel_left₀ _ hsm_pos.ne']
  have hL_tend : Tendsto (fun m : ℕ ↦ L (w (a m))) atTop (𝓝 (L wstar)) :=
    (L.continuous.tendsto wstar).comp ha_tend
  have h_even_atTop : Tendsto (fun k : ℕ ↦ 2 * k) atTop atTop :=
    StrictMono.tendsto_atTop fun _ _ h ↦ Nat.mul_lt_mul_of_pos_left h zero_lt_two
  have h_odd_atTop : Tendsto (fun k : ℕ ↦ 2 * k + 1) atTop atTop :=
    StrictMono.tendsto_atTop fun _ _ h ↦ Nat.add_lt_add_right
      (Nat.mul_lt_mul_of_pos_left h zero_lt_two) 1
  have heven : |0 - L wstar| = 0 := tendsto_nhds_unique
    ((continuous_abs.comp (continuous_const.sub continuous_id)).tendsto _ |>.comp
      (hL_tend.comp h_even_atTop))
    ((hquot_tend.comp h_even_atTop).congr fun k ↦ by simp [g, even_two_mul k])
  have hodd : |(1 / 4 : ℝ) - L wstar| = 0 := tendsto_nhds_unique
    ((continuous_abs.comp (continuous_const.sub continuous_id)).tendsto _ |>.comp
      (hL_tend.comp h_odd_atTop))
    ((hquot_tend.comp h_odd_atTop).congr fun k ↦ by
      simp [g, Nat.not_even_two_mul_add_one k, mul_div_cancel_right₀ _ (hs_pos (2 * k + 1)).ne'])
  have hLw0 : L wstar = 0 := by linarith [abs_eq_zero.mp heven]
  rw [hLw0, sub_zero] at hodd
  norm_num at hodd

end Witnesses

end MeasureTheory
