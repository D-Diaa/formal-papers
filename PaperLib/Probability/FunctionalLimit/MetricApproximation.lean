module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Metric Approximation Criteria and Unit Bounded-Lipschitz Testing for Weak Convergence

This module establishes two reusable metric criteria for weak convergence of probability measures
and convergence in distribution (`MeasureTheory.TendstoInDistribution`) on Borel metric and
pseudometric spaces:

1. **Billingsley's Uniform Metric Approximation Criterion (Varying Probability Spaces)**:
   if $X_n : \Omega_n \to E$ and $X : \Omega \to E$ can be approximated for every $\varepsilon > 0$
   by random variables $X_n^\varepsilon : \Omega_n \to E$ and $X^\varepsilon : \Omega \to E$ such
   that $d(X_n, X_n^\varepsilon) \le \varepsilon$ almost surely (eventually in $n$),
   $d(X, X^\varepsilon) \le \varepsilon$ almost surely, and $X_n^\varepsilon \Rightarrow
   X^\varepsilon$, then $X_n \Rightarrow X$. Both the varying-probability-space and single-space
   forms are provided (`MeasureTheory.tendstoInDistribution_of_forall_pos_approx`,
   `MeasureTheory.tendstoInDistribution_of_forall_pos_approx_same`).
2. **Unit Bounded-Lipschitz ($\mathrm{BL}_1$) Testing Equivalence and Product Factorization**:
   defining `MeasureTheory.IsBoundedLipschitzOne` ($\|f\|_\infty \le 1$ and
   $\mathrm{Lip}_1(f)$), weak convergence of probability measures along any countably generated
   filter on a Borel pseudometric space is equivalent to convergence of integrals against all
   $f \in \mathrm{BL}_1(E)$
   (`MeasureTheory.tendsto_probabilityMeasure_iff_forall_isBoundedLipschitzOne`).
   Moreover, on any Borel pseudometric space (`[OpensMeasurableSpace E]`), convergence of product
   expectations $\mathbb{E}[f_1(Y_n) f_2(Z_n)] \to \mathbb{E}[f_1(Y)] \mathbb{E}[f_2(Z)]$ holds for
   all $f_1, f_2 \in C_b(E)$ if and only if it holds for all $f_1, f_2 \in \mathrm{BL}_1(E)$
   (`MeasureTheory.forall_tendsto_integral_mul_bcf_iff_isBoundedLipschitzOne`).

## Main declarations

* `MeasureTheory.IsBoundedLipschitzOne`, `MeasureTheory.isBoundedLipschitzOne_def`,
  `MeasureTheory.isBoundedLipschitzOne_iff`,
  `MeasureTheory.IsBoundedLipschitzOne.toBoundedContinuousFunction`:
  unit bounded-Lipschitz test functions ($\|f\|_\infty \le 1$ and $1$-Lipschitz).
* `MeasureTheory.tendsto_probabilityMeasure_iff_forall_isBoundedLipschitzOne`,
  `MeasureTheory.tendstoInDistribution_iff_forall_isBoundedLipschitzOne`:
  unit bounded-Lipschitz characterization of weak convergence and `TendstoInDistribution`.
* `MeasureTheory.forall_tendsto_integral_mul_bcf_iff_isBoundedLipschitzOne`:
  equivalence between $C_b(E)$ and $\mathrm{BL}_1(E)$ product-expectation factorization on Borel
  pseudometric spaces.
* `MeasureTheory.tendstoInDistribution_of_forall_pos_approx`,
  `MeasureTheory.tendstoInDistribution_of_forall_pos_approx_same`:
  Billingsley's uniform metric approximation criterion for convergence in distribution.
* `MeasureTheory.exists_nontrivial_metricApproximation_witness`,
  `MeasureTheory.exists_not_tendstoInDistribution_fixed_eps_witness`:
  `[Nontrivial]` positive and sharpness witnesses on `ℝ`.
-/

@[expose] public section

noncomputable section

open Filter Set TopologicalSpace BoundedContinuousFunction
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### Unit Bounded-Lipschitz Test Functions -/

section BoundedLipschitzOne

variable {E : Type*} [PseudoMetricSpace E]

/-- A real-valued function `f : E → ℝ` lies in the unit bounded-Lipschitz ball $\mathrm{BL}_1(E)$
if $|f(x)| \le 1$ for all $x \in E$ and `f` is `1`-Lipschitz. -/
def IsBoundedLipschitzOne (f : E → ℝ) : Prop :=
  (∀ x : E, |f x| ≤ 1) ∧ LipschitzWith 1 f

theorem isBoundedLipschitzOne_def (f : E → ℝ) :
    IsBoundedLipschitzOne f = ((∀ x : E, |f x| ≤ 1) ∧ LipschitzWith 1 f) := rfl

@[simp, grind =]
theorem isBoundedLipschitzOne_iff {f : E → ℝ} :
    IsBoundedLipschitzOne f ↔ (∀ x : E, |f x| ≤ 1) ∧ LipschitzWith 1 f := Iff.rfl

/-- Every `f` satisfying `IsBoundedLipschitzOne f` defines a `BoundedContinuousFunction E ℝ` of
norm at most `1`. -/
def IsBoundedLipschitzOne.toBoundedContinuousFunction {f : E → ℝ}
    (hf : IsBoundedLipschitzOne f) : E →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup f hf.2.continuous 1 fun x ↦ by
    simpa [Real.norm_eq_abs] using hf.1 x

@[simp]
theorem IsBoundedLipschitzOne.coe_toBoundedContinuousFunction {f : E → ℝ}
    (hf : IsBoundedLipschitzOne f) (x : E) :
    hf.toBoundedContinuousFunction x = f x := by
  simp [toBoundedContinuousFunction]

theorem IsBoundedLipschitzOne.norm_toBoundedContinuousFunction_le {f : E → ℝ}
    (hf : IsBoundedLipschitzOne f) :
    ‖hf.toBoundedContinuousFunction‖ ≤ 1 :=
  (BoundedContinuousFunction.norm_le zero_le_one).mpr fun x ↦ by
    simp [Real.norm_eq_abs, hf.1 x]

/-- Scaling any bounded Lipschitz function by a small positive factor lands inside
`IsBoundedLipschitzOne`. -/
private lemma isBoundedLipschitzOne_smul_of_bounded_lipschitz {f : E → ℝ}
    (hbdd : ∃ C : ℝ, ∀ x y : E, dist (f x) (f y) ≤ C)
    (hlip : ∃ L : ℝ≥0, LipschitzWith L f) :
    (IsEmpty E) ∨ ∃ c : ℝ, 0 < c ∧ IsBoundedLipschitzOne (fun x ↦ c * f x) := by
  rcases isEmpty_or_nonempty E with hE | hne
  · exact Or.inl hE
  · obtain ⟨x₀⟩ := hne
    obtain ⟨C, hC⟩ := hbdd
    obtain ⟨L, hL⟩ := hlip
    let M : ℝ := max 1 (max (|f x₀| + max C 0) (L : ℝ))
    have hM_ge_one : 1 ≤ M := le_max_left _ _
    have hM_pos : 0 < M := zero_lt_one.trans_le hM_ge_one
    refine Or.inr ⟨M⁻¹, inv_pos.mpr hM_pos, ?_, ?_⟩
    · intro x
      have hfx : |f x| ≤ |f x₀| + max C 0 := by
        have hd : |f x - f x₀| ≤ C := by simpa [Real.dist_eq] using hC x x₀
        have htri : |f x| ≤ |f x₀| + |f x - f x₀| := by
          calc |f x| = |f x₀ + (f x - f x₀)| := by ring_nf
            _ ≤ |f x₀| + |f x - f x₀| := abs_add_le _ _
        linarith [le_max_left C 0]
      have hfxM : |f x| ≤ M := hfx.trans ((le_max_left _ _).trans (le_max_right _ _))
      rw [abs_mul, abs_of_pos (inv_pos.mpr hM_pos)]
      exact (inv_mul_le_iff₀ hM_pos).mpr (by linarith)
    · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      simp only [NNReal.coe_one, one_mul, Real.dist_eq, ← mul_sub, abs_mul,
        abs_of_pos (inv_pos.mpr hM_pos)]
      have hxy : |f x - f y| ≤ (L : ℝ) * dist x y := by
        simpa [Real.dist_eq] using hL.dist_le_mul x y
      have hLM : (L : ℝ) ≤ M := (le_max_right _ _).trans (le_max_right _ _)
      calc M⁻¹ * |f x - f y|
          ≤ M⁻¹ * ((L : ℝ) * dist x y) := mul_le_mul_of_nonneg_left hxy (inv_nonneg.mpr hM_pos.le)
        _ ≤ M⁻¹ * (M * dist x y) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hLM dist_nonneg) (inv_nonneg.mpr hM_pos.le)
        _ = dist x y := inv_mul_cancel_left₀ hM_pos.ne' _

/-- **Unit Bounded-Lipschitz ($\mathrm{BL}_1$) Characterization of Weak Convergence**:
along any countably generated filter on a Borel pseudometric space, a family of probability
measures `μs` converges weakly to `μ` if and only if `∫ x, f x ∂(μs i) → ∫ x, f x ∂μ` for every
`f` satisfying `IsBoundedLipschitzOne f`. -/
theorem tendsto_probabilityMeasure_iff_forall_isBoundedLipschitzOne
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    [MeasurableSpace E] [OpensMeasurableSpace E]
    {μs : ι → ProbabilityMeasure E} {μ : ProbabilityMeasure E} :
    Tendsto μs l (𝓝 μ) ↔
      ∀ f : E → ℝ, IsBoundedLipschitzOne f →
        Tendsto (fun i ↦ ∫ x, f x ∂(μs i : Measure E)) l (𝓝 (∫ x, f x ∂(μ : Measure E))) := by
  constructor
  · intro h f hf
    have h1 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h)
      hf.toBoundedContinuousFunction
    simpa only [IsBoundedLipschitzOne.coe_toBoundedContinuousFunction] using h1
  · intro h
    rw [tendsto_iff_forall_lipschitz_integral_tendsto]
    intro f hbdd hlip
    rcases isBoundedLipschitzOne_smul_of_bounded_lipschitz hbdd hlip with hE | ⟨c, hc_pos, hcf⟩
    · have h0 : ∀ ν : Measure E, ∫ x, f x ∂ν = 0 := fun ν ↦ by
        let _ := hE; exact integral_of_isEmpty
      simp only [h0]
      exact tendsto_const_nhds
    · have hconv := (h (fun x ↦ c * f x) hcf).const_mul c⁻¹
      have heq : ∀ ν : Measure E, c⁻¹ * ∫ x, c * f x ∂ν = ∫ x, f x ∂ν := fun ν ↦ by
        rw [integral_const_mul, inv_mul_cancel_left₀ hc_pos.ne']
      simpa only [heq] using hconv

/-- **Unit Bounded-Lipschitz Characterization of `TendstoInDistribution`**:
for a.e. measurable random variables `Xn i : Ω i → E` and `X : Ω' → E` into a Borel pseudometric
space, convergence in distribution along a countably generated filter `l` is equivalent to
convergence of expectations `∫ ω, f (Xn i ω) ∂(Pn i) → ∫ ω, f (X ω) ∂P'` for all
`f ∈ BL_1(E)`. -/
theorem tendstoInDistribution_iff_forall_isBoundedLipschitzOne
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {Pn : ∀ i, Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (Pn i)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [MeasurableSpace E] [OpensMeasurableSpace E]
    {Xn : ∀ i, Ω i → E} {X : Ω' → E}
    (hXn : ∀ i, AEMeasurable (Xn i) (Pn i)) (hX : AEMeasurable X P') :
    TendstoInDistribution Xn l X Pn P' ↔
      ∀ f : E → ℝ, IsBoundedLipschitzOne f →
        Tendsto (fun i ↦ ∫ ω, f (Xn i ω) ∂(Pn i)) l (𝓝 (∫ ω, f (X ω) ∂P')) := by
  let μs : ι → ProbabilityMeasure E := fun i ↦
    ⟨(Pn i).map (Xn i), (Measure.isProbabilityMeasure_map_iff (hXn i)).mpr inferInstance⟩
  let μ : ProbabilityMeasure E :=
    ⟨P'.map X, (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance⟩
  have heq_fn {f : E → ℝ} (hf : IsBoundedLipschitzOne f) :
      (fun i ↦ ∫ x, f x ∂(μs i : Measure E)) = fun i ↦ ∫ ω, f (Xn i ω) ∂(Pn i) :=
    funext fun i ↦ integral_map (hXn i) hf.2.continuous.aestronglyMeasurable
  have hint_lim {f : E → ℝ} (hf : IsBoundedLipschitzOne f) :
      ∫ x, f x ∂(μ : Measure E) = ∫ ω, f (X ω) ∂P' :=
    integral_map hX hf.2.continuous.aestronglyMeasurable
  refine ⟨fun h f hf ↦ ?_, fun h ↦ ⟨hXn, hX, ?_⟩⟩
  · have ht := (tendsto_probabilityMeasure_iff_forall_isBoundedLipschitzOne.mp h.tendsto) f hf
    rwa [heq_fn hf, hint_lim hf] at ht
  · refine tendsto_probabilityMeasure_iff_forall_isBoundedLipschitzOne.mpr fun f hf ↦ ?_
    rw [heq_fn hf, hint_lim hf]
    exact h f hf

/-- Auxiliary measure-tilting lemma: if `w : E → ℝ` is continuous with `1 / 3 ≤ w x ≤ 1`, its
marginal expectations `∫ ω, w (Yn i ω) ∂(Pn i)` converge to `∫ ω, w (Y ω) ∂P'`, and its product
expectations with every `f₂ ∈ BL_1(E)` factor in the limit, then its product expectations with
every `g₂ : E →ᵇ ℝ` also factor in the limit. -/
private lemma tendsto_integral_mul_bcf_of_bl_left
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {Pn : ∀ i, Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (Pn i)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [MeasurableSpace E] [OpensMeasurableSpace E]
    {Yn Zn : ∀ i, Ω i → E} {Y Z : Ω' → E}
    (hYn : ∀ i, AEMeasurable (Yn i) (Pn i)) (hZn : ∀ i, AEMeasurable (Zn i) (Pn i))
    (hY : AEMeasurable Y P') (hZ : AEMeasurable Z P')
    {w : E → ℝ} (hw_cont : Continuous w)
    (hw_ge : ∀ x : E, 1 / 3 ≤ w x) (hw_le : ∀ x : E, w x ≤ 1)
    (hw_marg : Tendsto (fun i ↦ ∫ ω, w (Yn i ω) ∂(Pn i)) l (𝓝 (∫ ω, w (Y ω) ∂P')))
    (hw_bl : ∀ f₂ : E → ℝ, IsBoundedLipschitzOne f₂ →
      Tendsto (fun i ↦ ∫ ω, w (Yn i ω) * f₂ (Zn i ω) ∂(Pn i)) l
        (𝓝 ((∫ ω, w (Y ω) ∂P') * (∫ ω, f₂ (Z ω) ∂P'))))
    (g₂ : E →ᵇ ℝ) :
    Tendsto (fun i ↦ ∫ ω, w (Yn i ω) * g₂ (Zn i ω) ∂(Pn i)) l
      (𝓝 ((∫ ω, w (Y ω) ∂P') * (∫ ω, g₂ (Z ω) ∂P'))) := by
  have hw_abs : ∀ x : E, |w x| ≤ 1 := fun x ↦ abs_le.mpr ⟨by linarith [hw_ge x], hw_le x⟩
  have hw_int_n : ∀ i, Integrable (fun ω ↦ w (Yn i ω)) (Pn i) := fun i ↦
    Integrable.of_bound (hw_cont.aestronglyMeasurable.comp_aemeasurable (hYn i)) 1
      (Filter.Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hw_abs (Yn i ω))
  have hw_int_lim : Integrable (fun ω ↦ w (Y ω)) P' :=
    Integrable.of_bound (hw_cont.aestronglyMeasurable.comp_aemeasurable hY) 1
      (Filter.Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hw_abs (Y ω))
  let cn : ι → ℝ := fun i ↦ ∫ ω, w (Yn i ω) ∂(Pn i)
  let c : ℝ := ∫ ω, w (Y ω) ∂P'
  have hcn_ge : ∀ i, 1 / 3 ≤ cn i := fun i ↦ by
    have hconst_int : ∫ _ : Ω i, (1 / 3 : ℝ) ∂(Pn i) = 1 / 3 := by
      simp [probReal_univ]
    rw [← hconst_int]
    exact integral_mono (integrable_const _) (hw_int_n i) fun ω ↦ hw_ge (Yn i ω)
  have hc_ge : 1 / 3 ≤ c := by
    have hconst_int : ∫ _ : Ω', (1 / 3 : ℝ) ∂P' = 1 / 3 := by
      simp [probReal_univ]
    rw [← hconst_int]
    exact integral_mono (integrable_const _) hw_int_lim fun ω ↦ hw_ge (Y ω)
  have hcn_pos : ∀ i, 0 < cn i := fun i ↦ by linarith [hcn_ge i]
  have hc_pos : 0 < c := by linarith [hc_ge]
  let Qn : ∀ i, Measure (Ω i) := fun i ↦
    (Pn i).withDensity (fun ω ↦ ENNReal.ofReal (w (Yn i ω) / cn i))
  have hQn_prob : ∀ i, IsProbabilityMeasure (Qn i) := fun i ↦ by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    have hnonneg : 0 ≤ᶠ[ae (Pn i)] fun ω ↦ w (Yn i ω) / cn i :=
      Filter.Eventually.of_forall fun ω ↦
        div_nonneg (by linarith [hw_ge (Yn i ω)]) (hcn_pos i).le
    rw [← ofReal_integral_eq_lintegral_ofReal ((hw_int_n i).div_const (cn i)) hnonneg,
      integral_div, div_self (hcn_pos i).ne', ENNReal.ofReal_one]
  have hZn_Qn : ∀ i, AEMeasurable (Zn i) (Qn i) := fun i ↦
    (hZn i).mono_ac (withDensity_absolutelyContinuous _ _)
  have hQn_int (i : ι) (φ : E → ℝ) (hφ_cont : Continuous φ) :
      ∫ x, φ x ∂((Qn i).map (Zn i)) = (cn i)⁻¹ * ∫ ω, w (Yn i ω) * φ (Zn i ω) ∂(Pn i) := by
    rw [integral_map (hZn_Qn i) hφ_cont.aestronglyMeasurable]
    have haesm_dens : AEMeasurable (fun ω ↦ ENNReal.ofReal (w (Yn i ω) / cn i)) (Pn i) :=
      ((hw_cont.measurable.div_const (cn i)).ennreal_ofReal).comp_aemeasurable (hYn i)
    have hlt_top : ∀ᵐ ω ∂(Pn i), ENNReal.ofReal (w (Yn i ω) / cn i) < ∞ :=
      Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
    rw [integral_withDensity_eq_integral_toReal_smul₀ haesm_dens hlt_top]
    have heq_fn : (fun ω ↦ (ENNReal.ofReal (w (Yn i ω) / cn i)).toReal • φ (Zn i ω)) =
        fun ω ↦ (cn i)⁻¹ * (w (Yn i ω) * φ (Zn i ω)) := by
      funext ω
      have hnn : 0 ≤ w (Yn i ω) / cn i :=
        div_nonneg (by linarith [hw_ge (Yn i ω)]) (hcn_pos i).le
      rw [ENNReal.toReal_ofReal hnn, smul_eq_mul]
      ring
    rw [heq_fn, integral_const_mul]
  let μsn : ι → ProbabilityMeasure E := fun i ↦
    ⟨(Qn i).map (Zn i), (Measure.isProbabilityMeasure_map_iff (hZn_Qn i)).mpr (hQn_prob i)⟩
  let μlim : ProbabilityMeasure E :=
    ⟨P'.map Z, (Measure.isProbabilityMeasure_map_iff hZ).mpr inferInstance⟩
  have hweak : Tendsto μsn l (𝓝 μlim) := by
    refine tendsto_probabilityMeasure_iff_forall_isBoundedLipschitzOne.mpr fun f₂ hf₂ ↦ ?_
    have hdiv := (hw_marg.inv₀ hc_pos.ne').mul (hw_bl f₂ hf₂)
    have heq_n : (fun i ↦ ∫ x, f₂ x ∂(μsn i : Measure E)) =
        fun i ↦ (cn i)⁻¹ * ∫ ω, w (Yn i ω) * f₂ (Zn i ω) ∂(Pn i) :=
      funext fun i ↦ hQn_int i f₂ hf₂.2.continuous
    have heq_l : ∫ x, f₂ x ∂(μlim : Measure E) =
        c⁻¹ * (c * ∫ ω, f₂ (Z ω) ∂P') := by
      change ∫ x, f₂ x ∂(P'.map Z) = _
      rw [integral_map hZ hf₂.2.continuous.aestronglyMeasurable,
        inv_mul_cancel_left₀ hc_pos.ne']
    rw [heq_n, heq_l]
    exact hdiv
  have hg₂_tend := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hweak) g₂
  have hg₂_mul := hw_marg.mul hg₂_tend
  have heq_n2 : (fun i ↦ cn i * ∫ x, g₂ x ∂(μsn i : Measure E)) =
      fun i ↦ ∫ ω, w (Yn i ω) * g₂ (Zn i ω) ∂(Pn i) := by
    funext i
    change cn i * ∫ x, g₂ x ∂((Qn i).map (Zn i)) = _
    rw [hQn_int i g₂ g₂.continuous, mul_inv_cancel_left₀ (hcn_pos i).ne']
  have heq_l2 : c * ∫ x, g₂ x ∂(μlim : Measure E) =
      (∫ ω, w (Y ω) ∂P') * (∫ ω, g₂ (Z ω) ∂P') := by
    change c * ∫ x, g₂ x ∂(P'.map Z) = _
    rw [integral_map hZ g₂.continuous.aestronglyMeasurable]
  rwa [heq_n2, heq_l2] at hg₂_mul

/-- **Product-Expectation Factorization: $C_b(E)$ vs. $\mathrm{BL}_1(E)$**:
on a Borel pseudometric space `E`, for any families of a.e. measurable random variables
`Yn i, Zn i : Ω i → E` and `Y, Z : Ω' → E` along a countably generated filter `l`, factorization
of product expectations
`∫ ω, g₁ (Yn i ω) * g₂ (Zn i ω) ∂(Pn i) → (∫ ω, g₁ (Y ω) ∂P') * (∫ ω, g₂ (Z ω) ∂P')`
holds for all `g₁, g₂ : E →ᵇ ℝ` if and only if it holds for all `g₁, g₂` satisfying
`IsBoundedLipschitzOne`. -/
theorem forall_tendsto_integral_mul_bcf_iff_isBoundedLipschitzOne
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {Pn : ∀ i, Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (Pn i)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [MeasurableSpace E] [OpensMeasurableSpace E]
    {Yn Zn : ∀ i, Ω i → E} {Y Z : Ω' → E}
    (hYn : ∀ i, AEMeasurable (Yn i) (Pn i)) (hZn : ∀ i, AEMeasurable (Zn i) (Pn i))
    (hY : AEMeasurable Y P') (hZ : AEMeasurable Z P') :
    (∀ g₁ g₂ : E →ᵇ ℝ,
      Tendsto (fun i ↦ ∫ ω, g₁ (Yn i ω) * g₂ (Zn i ω) ∂(Pn i)) l
        (𝓝 ((∫ ω, g₁ (Y ω) ∂P') * (∫ ω, g₂ (Z ω) ∂P')))) ↔
    (∀ f₁ f₂ : E → ℝ, IsBoundedLipschitzOne f₁ → IsBoundedLipschitzOne f₂ →
      Tendsto (fun i ↦ ∫ ω, f₁ (Yn i ω) * f₂ (Zn i ω) ∂(Pn i)) l
        (𝓝 ((∫ ω, f₁ (Y ω) ∂P') * (∫ ω, f₂ (Z ω) ∂P')))) := by
  constructor
  · intro h f₁ f₂ hf₁ hf₂
    simpa only [IsBoundedLipschitzOne.coe_toBoundedContinuousFunction] using
      h hf₁.toBoundedContinuousFunction hf₂.toBoundedContinuousFunction
  · intro hBL
    have hconst1 : IsBoundedLipschitzOne (fun _ : E ↦ (1 : ℝ)) :=
      ⟨fun _ ↦ by norm_num, (LipschitzWith.const 1).weaken zero_le_one⟩
    have h1_marg_of_bl : ∀ {w : E → ℝ}, IsBoundedLipschitzOne w →
        Tendsto (fun i ↦ ∫ ω, w (Yn i ω) ∂(Pn i)) l (𝓝 (∫ ω, w (Y ω) ∂P')) := fun hw ↦ by
      have hm := hBL _ (fun _ ↦ 1) hw hconst1
      simpa only [mul_one, integral_const, smul_eq_mul, probReal_univ] using hm
    -- Step 1: upgrade `f₂ ∈ BL_1(E)` to arbitrary `g₂ : E →ᵇ ℝ` for any `f₁ ∈ BL_1(E)`
    have hstep1 : ∀ (f₁ : E → ℝ), IsBoundedLipschitzOne f₁ → ∀ (g₂ : E →ᵇ ℝ),
        Tendsto (fun i ↦ ∫ ω, f₁ (Yn i ω) * g₂ (Zn i ω) ∂(Pn i)) l
          (𝓝 ((∫ ω, f₁ (Y ω) ∂P') * (∫ ω, g₂ (Z ω) ∂P'))) := by
      intro f₁ hf₁ g₂
      let w : E → ℝ := fun x ↦ (f₁ x + 2) / 3
      have hw_BL : IsBoundedLipschitzOne w := by
        refine ⟨fun x ↦ ?_, ?_⟩
        · have hx := abs_le.mp (hf₁.1 x)
          rw [abs_le]
          constructor <;> dsimp [w] <;> linarith
        · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
          simp only [w, NNReal.coe_one, one_mul, Real.dist_eq]
          have hxy : |f₁ x - f₁ y| ≤ dist x y := by
            simpa [Real.dist_eq] using hf₁.2.dist_le_mul x y
          calc |(f₁ x + 2) / 3 - (f₁ y + 2) / 3|
              = |f₁ x - f₁ y| / 3 := by
                rw [← sub_div, show (f₁ x + 2) - (f₁ y + 2) = f₁ x - f₁ y by ring,
                  abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
            _ ≤ dist x y := by linarith [dist_nonneg (x := x) (y := y)]
      have hw_ge : ∀ x : E, 1 / 3 ≤ w x := fun x ↦ by
        have hx := (abs_le.mp (hf₁.1 x)).1; dsimp [w]; linarith
      have hw_le : ∀ x : E, w x ≤ 1 := fun x ↦ by
        have hx := (abs_le.mp (hf₁.1 x)).2; dsimp [w]; linarith
      have hw_g2 := tendsto_integral_mul_bcf_of_bl_left hYn hZn hY hZ hw_BL.2.continuous
        hw_ge hw_le (h1_marg_of_bl hw_BL) (fun f₂ hf₂ ↦ hBL w f₂ hw_BL hf₂) g₂
      have h1_g2 := tendsto_integral_mul_bcf_of_bl_left hYn hZn hY hZ continuous_const
        (fun _ ↦ by norm_num) (fun _ ↦ le_rfl) (h1_marg_of_bl hconst1)
        (fun f₂ hf₂ ↦ hBL (fun _ ↦ 1) f₂ hconst1 hf₂) g₂
      have hcomb := (hw_g2.const_mul 3).sub (h1_g2.const_mul 2)
      have hg2_int_n : ∀ i, Integrable (fun ω ↦ g₂ (Zn i ω)) (Pn i) := fun i ↦
        Integrable.of_bound (g₂.continuous.aestronglyMeasurable.comp_aemeasurable (hZn i)) ‖g₂‖
          (Filter.Eventually.of_forall fun ω ↦ g₂.norm_coe_le_norm (Zn i ω))
      have hwg2_int_n : ∀ i, Integrable (fun ω ↦ w (Yn i ω) * g₂ (Zn i ω)) (Pn i) := fun i ↦
        Integrable.of_bound
          ((hw_BL.2.continuous.aestronglyMeasurable.comp_aemeasurable (hYn i)).mul
            (g₂.continuous.aestronglyMeasurable.comp_aemeasurable (hZn i)))
          ‖g₂‖ (Filter.Eventually.of_forall fun ω ↦ by
            rw [norm_mul, Real.norm_eq_abs]
            calc |w (Yn i ω)| * ‖g₂ (Zn i ω)‖
                ≤ 1 * ‖g₂‖ := mul_le_mul (hw_BL.1 _) (g₂.norm_coe_le_norm _) (norm_nonneg _)
                  zero_le_one
              _ = ‖g₂‖ := one_mul _)
      have heq_n : (fun i ↦ 3 * ∫ ω, w (Yn i ω) * g₂ (Zn i ω) ∂(Pn i) -
          2 * ∫ ω, (1 : ℝ) * g₂ (Zn i ω) ∂(Pn i)) =
          fun i ↦ ∫ ω, f₁ (Yn i ω) * g₂ (Zn i ω) ∂(Pn i) := by
        funext i
        have h1int : Integrable (fun ω ↦ (1 : ℝ) * g₂ (Zn i ω)) (Pn i) := by
          simpa only [one_mul] using hg2_int_n i
        rw [← integral_const_mul, ← integral_const_mul,
          ← integral_sub ((hwg2_int_n i).const_mul 3) (h1int.const_mul 2)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
        dsimp [w]; ring
      have hf1_int_lim : Integrable (fun ω ↦ f₁ (Y ω)) P' :=
        Integrable.of_bound (hf₁.2.continuous.aestronglyMeasurable.comp_aemeasurable hY) 1
          (Filter.Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hf₁.1 (Y ω))
      have hw_lim_eq : ∫ ω, w (Y ω) ∂P' = ((∫ ω, f₁ (Y ω) ∂P') + 2) / 3 := by
        change ∫ ω, (f₁ (Y ω) + 2) / 3 ∂P' = _
        rw [integral_div, integral_add hf1_int_lim (integrable_const 2), integral_const,
          smul_eq_mul, probReal_univ, one_mul]
      have heq_l : 3 * ((∫ ω, w (Y ω) ∂P') * (∫ ω, g₂ (Z ω) ∂P')) -
          2 * ((∫ _ : Ω', (1 : ℝ) ∂P') * (∫ ω, g₂ (Z ω) ∂P')) =
          (∫ ω, f₁ (Y ω) ∂P') * (∫ ω, g₂ (Z ω) ∂P') := by
        rw [hw_lim_eq, integral_const, smul_eq_mul, probReal_univ, one_mul]
        ring
      rwa [heq_n, heq_l] at hcomb
    -- Step 2: upgrade `f₁ ∈ BL_1(E)` to arbitrary `g₁ : E →ᵇ ℝ` by tilting with `g₂`
    intro g₁ g₂
    let M : ℝ := max 1 ‖g₂‖
    have hM1 : 1 ≤ M := le_max_left _ _
    have hM_pos : 0 < M := zero_lt_one.trans_le hM1
    let w₂ : E →ᵇ ℝ := (1 / 3 : ℝ) • (M⁻¹ • g₂ + BoundedContinuousFunction.const E 2)
    have hw₂_apply : ∀ z : E, w₂ z = (M⁻¹ * g₂ z + 2) / 3 := fun z ↦ by
      simp [w₂]; ring
    have hw₂_ge : ∀ z : E, 1 / 3 ≤ w₂ z := fun z ↦ by
      rw [hw₂_apply]
      have hgz : |g₂ z| ≤ M := by
        have h1 : |g₂ z| ≤ ‖g₂‖ := by simpa [Real.norm_eq_abs] using g₂.norm_coe_le_norm z
        exact h1.trans (le_max_right _ _)
      have hmin : -1 ≤ M⁻¹ * g₂ z := by
        have hl := (abs_le.mp hgz).1
        have hmul := mul_le_mul_of_nonneg_left hl (inv_nonneg.mpr hM_pos.le)
        rwa [mul_neg, inv_mul_cancel₀ hM_pos.ne'] at hmul
      linarith
    have hw₂_le : ∀ z : E, w₂ z ≤ 1 := fun z ↦ by
      rw [hw₂_apply]
      have hgz : |g₂ z| ≤ M := by
        have h1 : |g₂ z| ≤ ‖g₂‖ := by simpa [Real.norm_eq_abs] using g₂.norm_coe_le_norm z
        exact h1.trans (le_max_right _ _)
      have hmax : M⁻¹ * g₂ z ≤ 1 := by
        have hu := (abs_le.mp hgz).2
        have hmul := mul_le_mul_of_nonneg_left hu (inv_nonneg.mpr hM_pos.le)
        rwa [inv_mul_cancel₀ hM_pos.ne'] at hmul
      linarith
    have hw₂_marg : Tendsto (fun i ↦ ∫ ω, w₂ (Zn i ω) ∂(Pn i)) l (𝓝 (∫ ω, w₂ (Z ω) ∂P')) := by
      have hm := hstep1 (fun _ ↦ 1) hconst1 w₂
      simpa only [one_mul, integral_const, smul_eq_mul, probReal_univ] using hm
    have hw₂_bl : ∀ f₁ : E → ℝ, IsBoundedLipschitzOne f₁ →
        Tendsto (fun i ↦ ∫ ω, w₂ (Zn i ω) * f₁ (Yn i ω) ∂(Pn i)) l
          (𝓝 ((∫ ω, w₂ (Z ω) ∂P') * (∫ ω, f₁ (Y ω) ∂P'))) := fun f₁ hf₁ ↦ by
      simpa only [mul_comm] using hstep1 f₁ hf₁ w₂
    have hw₂_g1 := tendsto_integral_mul_bcf_of_bl_left hZn hYn hZ hY w₂.continuous
      hw₂_ge hw₂_le hw₂_marg hw₂_bl g₁
    have h1_marg_Z : Tendsto (fun i ↦ ∫ _ : Ω i, (1 : ℝ) ∂(Pn i)) l
        (𝓝 (∫ _ : Ω', (1 : ℝ) ∂P')) := by
      simp only [integral_const, smul_eq_mul, probReal_univ, mul_one]
      exact tendsto_const_nhds
    have h1_bl_Z : ∀ f₁ : E → ℝ, IsBoundedLipschitzOne f₁ →
        Tendsto (fun i ↦ ∫ ω, (1 : ℝ) * f₁ (Yn i ω) ∂(Pn i)) l
          (𝓝 ((∫ _ : Ω', (1 : ℝ) ∂P') * (∫ ω, f₁ (Y ω) ∂P'))) := fun f₁ hf₁ ↦ by
      simpa only [BoundedContinuousFunction.const_apply, mul_comm] using
        hstep1 f₁ hf₁ (BoundedContinuousFunction.const E 1)
    have h1_g1 := tendsto_integral_mul_bcf_of_bl_left hZn hYn hZ hY continuous_const
      (fun _ ↦ by norm_num) (fun _ ↦ le_rfl) h1_marg_Z h1_bl_Z g₁
    have hcomb := ((hw₂_g1.const_mul 3).sub (h1_g1.const_mul 2)).const_mul M
    have hg1_int_n : ∀ i, Integrable (fun ω ↦ g₁ (Yn i ω)) (Pn i) := fun i ↦
      Integrable.of_bound (g₁.continuous.aestronglyMeasurable.comp_aemeasurable (hYn i)) ‖g₁‖
        (Filter.Eventually.of_forall fun ω ↦ g₁.norm_coe_le_norm (Yn i ω))
    have hw2g1_int_n : ∀ i, Integrable (fun ω ↦ w₂ (Zn i ω) * g₁ (Yn i ω)) (Pn i) := fun i ↦
      Integrable.of_bound
        ((w₂.continuous.aestronglyMeasurable.comp_aemeasurable (hZn i)).mul
          (g₁.continuous.aestronglyMeasurable.comp_aemeasurable (hYn i)))
        (‖w₂‖ * ‖g₁‖) (Filter.Eventually.of_forall fun ω ↦ by
          rw [norm_mul]
          exact mul_le_mul (w₂.norm_coe_le_norm _) (g₁.norm_coe_le_norm _)
            (norm_nonneg _) (norm_nonneg _))
    have heq_n : (fun i ↦ M * (3 * ∫ ω, w₂ (Zn i ω) * g₁ (Yn i ω) ∂(Pn i) -
        2 * ∫ ω, (1 : ℝ) * g₁ (Yn i ω) ∂(Pn i))) =
        fun i ↦ ∫ ω, g₁ (Yn i ω) * g₂ (Zn i ω) ∂(Pn i) := by
      funext i
      have h1int : Integrable (fun ω ↦ (1 : ℝ) * g₁ (Yn i ω)) (Pn i) := by
        simpa only [one_mul] using hg1_int_n i
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_sub ((hw2g1_int_n i).const_mul 3) (h1int.const_mul 2),
        ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      dsimp only
      rw [hw₂_apply]
      calc M * (3 * ((M⁻¹ * g₂ (Zn i ω) + 2) / 3 * g₁ (Yn i ω)) - 2 * (1 * g₁ (Yn i ω)))
          = g₁ (Yn i ω) * (M * (M⁻¹ * g₂ (Zn i ω))) := by ring
        _ = g₁ (Yn i ω) * g₂ (Zn i ω) := by rw [mul_inv_cancel_left₀ hM_pos.ne']
    have hg2_int_lim : Integrable (fun ω ↦ g₂ (Z ω)) P' :=
      Integrable.of_bound (g₂.continuous.aestronglyMeasurable.comp_aemeasurable hZ) ‖g₂‖
        (Filter.Eventually.of_forall fun ω ↦ g₂.norm_coe_le_norm (Z ω))
    have hw2_lim_eq : ∫ ω, w₂ (Z ω) ∂P' = (M⁻¹ * (∫ ω, g₂ (Z ω) ∂P') + 2) / 3 := by
      have hfn : (fun ω ↦ w₂ (Z ω)) = fun ω ↦ (M⁻¹ * g₂ (Z ω) + 2) / 3 :=
        funext fun ω ↦ hw₂_apply (Z ω)
      rw [hfn, integral_div, integral_add (hg2_int_lim.const_mul M⁻¹) (integrable_const 2),
        integral_const_mul, integral_const, smul_eq_mul, probReal_univ, one_mul]
    have heq_l : M * (3 * ((∫ ω, w₂ (Z ω) ∂P') * (∫ ω, g₁ (Y ω) ∂P')) -
        2 * ((∫ _ : Ω', (1 : ℝ) ∂P') * (∫ ω, g₁ (Y ω) ∂P'))) =
        (∫ ω, g₁ (Y ω) ∂P') * (∫ ω, g₂ (Z ω) ∂P') := by
      rw [hw2_lim_eq, integral_const, smul_eq_mul, probReal_univ, one_mul, one_mul]
      calc M * (3 * ((M⁻¹ * ∫ ω, g₂ (Z ω) ∂P' + 2) / 3 * ∫ ω, g₁ (Y ω) ∂P') -
            2 * ∫ ω, g₁ (Y ω) ∂P')
          = (∫ ω, g₁ (Y ω) ∂P') * (M * (M⁻¹ * ∫ ω, g₂ (Z ω) ∂P')) := by ring
        _ = (∫ ω, g₁ (Y ω) ∂P') * (∫ ω, g₂ (Z ω) ∂P') := by
            rw [mul_inv_cancel_left₀ hM_pos.ne']
    rwa [heq_n, heq_l] at hcomb

end BoundedLipschitzOne

/-! ### Billingsley's Uniform Metric Approximation Criterion -/

section MetricApproximation

variable {E : Type*} [PseudoMetricSpace E]

/-- Helper bound: if `f ∈ BL_1(E)` and `dist (U ω) (V ω) ≤ ε` almost everywhere under a
probability measure `P`, then `dist (∫ ω, f (U ω) ∂P) (∫ ω, f (V ω) ∂P) ≤ ε`. -/
private lemma dist_integral_le_of_ae_dist_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace E] [OpensMeasurableSpace E]
    {U V : Ω → E} (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    {f : E → ℝ} (hf : IsBoundedLipschitzOne f) {ε : ℝ}
    (hdist : ∀ᵐ ω ∂P, dist (U ω) (V ω) ≤ ε) :
    dist (∫ ω, f (U ω) ∂P) (∫ ω, f (V ω) ∂P) ≤ ε := by
  have hU_int : Integrable (fun ω ↦ f (U ω)) P :=
    Integrable.of_bound (hf.2.continuous.aestronglyMeasurable.comp_aemeasurable hU) 1
      (Filter.Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hf.1 (U ω))
  have hV_int : Integrable (fun ω ↦ f (V ω)) P :=
    Integrable.of_bound (hf.2.continuous.aestronglyMeasurable.comp_aemeasurable hV) 1
      (Filter.Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hf.1 (V ω))
  rw [dist_eq_norm, ← integral_sub hU_int hV_int]
  calc ‖∫ ω, (f (U ω) - f (V ω)) ∂P‖
      ≤ ∫ ω, ‖f (U ω) - f (V ω)‖ ∂P := norm_integral_le_integral_norm _
    _ ≤ ∫ _ : Ω, ε ∂P := by
        refine integral_mono_ae (hU_int.sub hV_int).norm (integrable_const ε) ?_
        filter_upwards [hdist] with ω hω
        have hlip : dist (f (U ω)) (f (V ω)) ≤ 1 * dist (U ω) (V ω) := by
          simpa using hf.2.dist_le_mul (U ω) (V ω)
        rw [← dist_eq_norm]
        linarith
    _ = ε := by simp [probReal_univ]

/-- **Billingsley's Uniform Metric Approximation Criterion (Varying Probability Spaces)**:
let `Xn i : Ω i → E` and `X : Ω' → E` be a.e. measurable random variables taking values in a Borel
pseudometric space `E` along a countably generated filter `l`. If for every `ε > 0` there exist
a.e. measurable approximations `Xnε i : Ω i → E` and `Xε : Ω' → E` satisfying
`dist (Xn i ω) (Xnε i ω) ≤ ε` almost surely (eventually in `l`), `dist (X ω) (Xε ω) ≤ ε` almost
surely, and `TendstoInDistribution Xnε l Xε Pn P'`, then `TendstoInDistribution Xn l X Pn P'`. -/
theorem tendstoInDistribution_of_forall_pos_approx
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {Pn : ∀ i, Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (Pn i)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [MeasurableSpace E] [OpensMeasurableSpace E]
    {Xn : ∀ i, Ω i → E} {X : Ω' → E}
    (hXn : ∀ i, AEMeasurable (Xn i) (Pn i)) (hX : AEMeasurable X P')
    (happrox : ∀ ε : ℝ, 0 < ε →
      ∃ (Xnε : ∀ i, Ω i → E) (Xε : Ω' → E),
        (∀ i, AEMeasurable (Xnε i) (Pn i)) ∧
        AEMeasurable Xε P' ∧
        (∀ᶠ i in l, ∀ᵐ ω ∂(Pn i), dist (Xn i ω) (Xnε i ω) ≤ ε) ∧
        (∀ᵐ ω ∂P', dist (X ω) (Xε ω) ≤ ε) ∧
        TendstoInDistribution Xnε l Xε Pn P') :
    TendstoInDistribution Xn l X Pn P' := by
  refine (tendstoInDistribution_iff_forall_isBoundedLipschitzOne hXn hX).mpr fun f hf ↦ ?_
  rw [Metric.tendsto_nhds]
  intro δ hδ
  let ε : ℝ := δ / 4
  have hε : 0 < ε := by positivity
  obtain ⟨Xnε, Xε, hXnε, hXε, hdist_n, hdist_lim, htd⟩ := happrox ε hε
  have hconv := (Metric.tendsto_nhds.mp
    ((tendstoInDistribution_iff_forall_isBoundedLipschitzOne hXnε hXε).mp htd f hf)) ε hε
  have hd_lim : dist (∫ ω, f (Xε ω) ∂P') (∫ ω, f (X ω) ∂P') ≤ ε := by
    rw [dist_comm]
    exact dist_integral_le_of_ae_dist_le hX hXε hf hdist_lim
  filter_upwards [hdist_n, hconv] with i hdi hci
  have hd_n : dist (∫ ω, f (Xn i ω) ∂(Pn i)) (∫ ω, f (Xnε i ω) ∂(Pn i)) ≤ ε :=
    dist_integral_le_of_ae_dist_le (hXn i) (hXnε i) hf hdi
  have htri := dist_triangle4 (∫ ω, f (Xn i ω) ∂(Pn i)) (∫ ω, f (Xnε i ω) ∂(Pn i))
    (∫ ω, f (Xε ω) ∂P') (∫ ω, f (X ω) ∂P')
  dsimp [ε] at hd_n hci hd_lim
  linarith

/-- **Billingsley's Uniform Metric Approximation Criterion (Single Probability Space)**:
specialization of `tendstoInDistribution_of_forall_pos_approx` to random variables defined on a
common probability space `(Ω, P)` with uniform-in-`i` almost-sure error bounds
`dist (Xn i ω) (Xnε i ω) ≤ ε`. -/
theorem tendstoInDistribution_of_forall_pos_approx_same
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace E] [OpensMeasurableSpace E]
    {Xn : ι → Ω → E} {X : Ω → E}
    (hXn : ∀ i, AEMeasurable (Xn i) P) (hX : AEMeasurable X P)
    (happrox : ∀ ε : ℝ, 0 < ε →
      ∃ (Xnε : ι → Ω → E) (Xε : Ω → E),
        (∀ i, AEMeasurable (Xnε i) P) ∧
        AEMeasurable Xε P ∧
        (∀ i, ∀ᵐ ω ∂P, dist (Xn i ω) (Xnε i ω) ≤ ε) ∧
        (∀ᵐ ω ∂P, dist (X ω) (Xε ω) ≤ ε) ∧
        TendstoInDistribution Xnε l Xε (fun _ ↦ P) P) :
    TendstoInDistribution Xn l X (fun _ ↦ P) P := by
  refine tendstoInDistribution_of_forall_pos_approx hXn hX fun ε hε ↦ ?_
  obtain ⟨Xnε, Xε, hXnε, hXε, hdn, hd, htd⟩ := happrox ε hε
  exact ⟨Xnε, Xε, hXnε, hXε, Filter.Eventually.of_forall hdn, hd, htd⟩

end MetricApproximation

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete `[Nontrivial]` positive witness on `ℝ`: on `(Bool, Measure.dirac true)`, the sequence
`Xn n _ = 1 / (n + 1)` is non-constant across `n`, satisfies the hypotheses of Billingsley's
uniform metric approximation criterion via zero approximants `Xnε = 0`, `Xε = 0`, and converges in
distribution to `X = 0`. -/
theorem exists_nontrivial_metricApproximation_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (_ : Nontrivial Ω)
      (Xn : ℕ → Ω → ℝ) (X : Ω → ℝ),
      (∀ n, AEMeasurable (Xn n) P) ∧
      AEMeasurable X P ∧
      (Xn 0 ≠ X) ∧
      (∀ ε : ℝ, 0 < ε →
        ∃ (Xnε : ℕ → Ω → ℝ) (Xε : Ω → ℝ),
          (∀ n, AEMeasurable (Xnε n) P) ∧
          AEMeasurable Xε P ∧
          (∀ᶠ n in atTop, ∀ᵐ ω ∂P, dist (Xn n ω) (Xnε n ω) ≤ ε) ∧
          (∀ᵐ ω ∂P, dist (X ω) (Xε ω) ≤ ε) ∧
          TendstoInDistribution Xnε atTop Xε (fun _ ↦ P) P) ∧
      TendstoInDistribution Xn atTop X (fun _ ↦ P) P := by
  let P : Measure Bool := Measure.dirac true
  let Xn : ℕ → Bool → ℝ := fun n _ ↦ 1 / ((n : ℝ) + 1)
  let X : Bool → ℝ := fun _ ↦ 0
  have hXn : ∀ n, AEMeasurable (Xn n) P := fun _ ↦ aemeasurable_const
  have hX : AEMeasurable X P := aemeasurable_const
  have hne : Xn 0 ≠ X := by
    intro h
    have h0 := congrFun h true
    norm_num [Xn, X] at h0
  have happrox : ∀ ε : ℝ, 0 < ε →
      ∃ (Xnε : ℕ → Bool → ℝ) (Xε : Bool → ℝ),
        (∀ n, AEMeasurable (Xnε n) P) ∧
        AEMeasurable Xε P ∧
        (∀ᶠ n in atTop, ∀ᵐ ω ∂P, dist (Xn n ω) (Xnε n ω) ≤ ε) ∧
        (∀ᵐ ω ∂P, dist (X ω) (Xε ω) ≤ ε) ∧
        TendstoInDistribution Xnε atTop Xε (fun _ ↦ P) P := by
    intro ε hε
    refine ⟨fun _ _ ↦ 0, fun _ ↦ 0, fun _ ↦ aemeasurable_const, aemeasurable_const, ?_, ?_, ?_⟩
    · rw [Filter.eventually_atTop]
      refine ⟨⌈ε⁻¹⌉₊, fun n hn ↦ Filter.Eventually.of_forall fun _ ↦ ?_⟩
      simp only [Xn, Real.dist_eq, sub_zero]
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [abs_of_pos (one_div_pos.mpr hn_pos)]
      have hceil : ε⁻¹ ≤ (n : ℝ) := (Nat.le_ceil ε⁻¹).trans (Nat.cast_le.mpr hn)
      have hinv : ε⁻¹ ≤ (n : ℝ) + 1 := by linarith
      exact (div_le_iff₀ hn_pos).mpr (by
        have hm := mul_le_mul_of_nonneg_left hinv hε.le
        rwa [mul_inv_cancel₀ hε.ne'] at hm)
    · exact Filter.Eventually.of_forall fun _ ↦ by simp [X, hε.le]
    · exact ⟨fun _ ↦ aemeasurable_const, aemeasurable_const, tendsto_const_nhds⟩
  exact ⟨Bool, inferInstance, P, inferInstance, inferInstance, Xn, X, hXn, hX, hne, happrox,
    tendstoInDistribution_of_forall_pos_approx hXn hX happrox⟩

/-- Sharpness witness on `ℝ`: approximating at a single fixed positive tolerance `ε₀ > 0` (rather
than every `ε > 0`) does **not** imply convergence in distribution. Specifically, for `ε₀ = 1` on
`(Bool, Measure.dirac true)`, `Xn n _ = 1` and `X _ = 0` are within distance `1` of `Xnε = 0` and
`Xε = 0`, yet `¬ TendstoInDistribution Xn atTop X (fun _ ↦ P) P`. -/
theorem exists_not_tendstoInDistribution_fixed_eps_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (_ : Nontrivial Ω)
      (ε₀ : ℝ) (Xn Xnε : ℕ → Ω → ℝ) (X Xε : Ω → ℝ),
      0 < ε₀ ∧
      (∀ n, AEMeasurable (Xn n) P) ∧
      AEMeasurable X P ∧
      (∀ n, AEMeasurable (Xnε n) P) ∧
      AEMeasurable Xε P ∧
      (∀ n, ∀ᵐ ω ∂P, dist (Xn n ω) (Xnε n ω) ≤ ε₀) ∧
      (∀ᵐ ω ∂P, dist (X ω) (Xε ω) ≤ ε₀) ∧
      TendstoInDistribution Xnε atTop Xε (fun _ ↦ P) P ∧
      ¬ TendstoInDistribution Xn atTop X (fun _ ↦ P) P := by
  let P : Measure Bool := Measure.dirac true
  let Xn : ℕ → Bool → ℝ := fun _ _ ↦ 1
  let Xnε : ℕ → Bool → ℝ := fun _ _ ↦ 0
  let X : Bool → ℝ := fun _ ↦ 0
  let Xε : Bool → ℝ := fun _ ↦ 0
  have hXn : ∀ n, AEMeasurable (Xn n) P := fun _ ↦ aemeasurable_const
  have hX : AEMeasurable X P := aemeasurable_const
  refine ⟨Bool, inferInstance, P, inferInstance, inferInstance, 1, Xn, Xnε, X, Xε, zero_lt_one,
    hXn, hX, fun _ ↦ aemeasurable_const, aemeasurable_const,
    fun _ ↦ Filter.Eventually.of_forall fun _ ↦ by simp [Xn, Xnε],
    Filter.Eventually.of_forall fun _ ↦ by simp [X, Xε],
    ⟨fun _ ↦ aemeasurable_const, aemeasurable_const, tendsto_const_nhds⟩, ?_⟩
  intro htd
  let f : ℝ → ℝ := fun x ↦ min 1 (max (-1) x)
  have hf : IsBoundedLipschitzOne f := by
    refine ⟨fun x ↦ ?_, ?_⟩
    · rw [abs_le]
      exact ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩
    · exact ((LipschitzWith.const 1).min
        ((LipschitzWith.const (-1)).max LipschitzWith.id)).weaken (by norm_num)
  have hconv := (tendstoInDistribution_iff_forall_isBoundedLipschitzOne hXn hX).mp htd f hf
  have hint1 : (fun n : ℕ ↦ ∫ ω, f (Xn n ω) ∂P) = fun _ ↦ (1 : ℝ) := by
    funext n
    have hf1 : f 1 = 1 := by simp [f]
    simp [Xn, P, hf1]
  have hint0 : ∫ ω, f (X ω) ∂P = 0 := by
    have hf0 : f 0 = 0 := by simp [f]
    simp [X, P, hf0]
  rw [hint1, hint0] at hconv
  exact zero_ne_one (tendsto_nhds_unique hconv tendsto_const_nhds)

end Witnesses

end MeasureTheory

end
