module

public import PaperLib.Probability.SkorokhodSpace.Compactness
public import PaperLib.Probability.SkorokhodSpace.Convergence
public import PaperLib.Probability.SkorokhodSpace.Oscillation
public import PaperLib.Probability.SkorokhodSpace.TimeReversal

import Mathlib.Probability.BorelCantelli
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Pareto.Basic
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.StrongLaw

/-!
# Ranga Rao's Strong Law of Large Numbers on Skorokhod Spaces

Formalizes R. Ranga Rao's (1963) uniform and $J_1$ strong law of large numbers for random elements
in `ProbabilityTheory.SkorokhodD01` ($\mathcal{D}[0, 1]$) and `ProbabilityTheory.SkorokhodSpace ℝ`
($D([0, \infty), \mathbb{R})$), $D^2$ product/paired extensions, converse first-moment necessity
under mutual independence, a non-degenerate jump-plus-drift witness, and heavy-tailed sharpness.

## Main definitions

- `PaperLib.FunctionalLimit.empiricalMeanD01`: sample empirical mean in `SkorokhodD01`.
- `PaperLib.FunctionalLimit.meanD01`: pointwise expectation path in `SkorokhodD01` (totalized to `0`
  when measurability or uniform-norm integrability fails).
- `PaperLib.FunctionalLimit.rightOscD01`: rational right-oscillation functional on `SkorokhodD01`.
- `PaperLib.FunctionalLimit.empiricalMeanPath`: sample empirical mean path in `SkorokhodSpace ℝ`.
- `PaperLib.FunctionalLimit.meanPath`: pointwise expectation path in `SkorokhodSpace ℝ`.

## Main results

- `PaperLib.FunctionalLimit.measurable_skorokhodD01_leftLim`,
  `PaperLib.FunctionalLimit.leftLim_meanD01`,
  `PaperLib.FunctionalLimit.measurable_empiricalMeanD01`,
  `PaperLib.FunctionalLimit.exists_rightOscD01_integral_lt`: measurability, left-limit commutation,
  and vanishing right-oscillation expectation on `SkorokhodD01`.
- `PaperLib.FunctionalLimit.ae_tendsto_supAbsFunctional_empiricalMeanD01_sub`,
  `PaperLib.FunctionalLimit.ae_tendsto_empiricalMeanD01`,
  `PaperLib.FunctionalLimit.tendstoInMeasure_empiricalMeanD01`,
  `PaperLib.FunctionalLimit.tendstoInDistribution_empiricalMeanD01`: Ranga Rao's uniform and $J_1$
  strong law on $\mathcal{D}[0, 1]$ under pairwise independence.
- `PaperLib.FunctionalLimit.integrable_supAbsFunctional_of_ae_tendsto_empiricalMeanD01`,
  `PaperLib.FunctionalLimit.exists_ae_tendsto_supAbsFunctional_empiricalMeanD01_iff`: converse
  first-moment necessity under mutual independence.
- `PaperLib.FunctionalLimit.supAbsFunctional_toSkorokhodD01`,
  `PaperLib.FunctionalLimit.leftLim_meanPath`,
  `PaperLib.FunctionalLimit.toSkorokhodD01_meanPath`,
  `PaperLib.FunctionalLimit.ae_tendsto_supNormAt_empiricalMeanPath_sub`,
  `PaperLib.FunctionalLimit.ae_tendsto_empiricalMeanPath`,
  `PaperLib.FunctionalLimit.ae_tendsto_empiricalMeanPath_of_ae_le`,
  `PaperLib.FunctionalLimit.tendsto_measureReal_supNormAt_empiricalMeanPath_sub`,
  `PaperLib.FunctionalLimit.tendsto_measureReal_notMem_nhds_empiricalMeanPath`,
  `PaperLib.FunctionalLimit.tendstoInDistribution_empiricalMeanPath`: half-line Ranga Rao SLLN on
  `SkorokhodSpace ℝ`.
- `PaperLib.FunctionalLimit.ae_tendsto_empiricalMeanPath_pair`,
  `PaperLib.FunctionalLimit.tendsto_measureReal_notMem_nhds_empiricalMeanPath_pair`,
  `PaperLib.FunctionalLimit.ae_tendsto_empiricalMeanPath_prod`,
  `PaperLib.FunctionalLimit.tendsto_measureReal_notMem_nhds_empiricalMeanPath_prod`: joint $D^2$
  and product $D \times D$ Ranga Rao strong laws.
- `PaperLib.FunctionalLimit.exists_nondegenerate_jump_drift_rangaRao`,
  `PaperLib.FunctionalLimit.exists_heavy_tailed_not_tendsto_empiricalMeanD01`: jump-plus-drift
  witness and heavy-tailed Pareto counterexample.

## References

* [P. Billingsley, *Convergence of Probability Measures*][billingsley1999] (1999), John Wiley &
  Sons, Inc., New York, Ch. 3, Sections 12--16, doi:10.1002/9780470316962, ISBN 0-471-19745-9,
  MR1700749.
* R. R. Rao, *The Law of Large Numbers for D[0,1]-Valued Random Variables* (1963), Theory of
  Probability & Its Applications 8(1), 70--74, Theorem 1.

## Tags

Ranga Rao, strong law of large numbers, Skorokhod space, cadlag
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal unitInterval

namespace PaperLib.FunctionalLimit

/-! ### 1. Measurability and Supremum Bridges -/

section Bridges

/-- For every $t \in [0, 1]$, the left-limit evaluation $f \mapsto f(t-)$ is Borel measurable. -/
@[fun_prop] theorem measurable_skorokhodD01_leftLim (t : I) :
    Measurable (fun f : SkorokhodD01 ↦ f.leftLim t) := by
  have heq : (fun f : SkorokhodD01 ↦ f.leftLim t) =
      fun f : SkorokhodD01 ↦ f.timeReversal (unitInterval.symm t) := by
    ext f; simp [SkorokhodD01.timeReversal_apply]
  exact heq ▸ (SkorokhodD01.measurable_eval (unitInterval.symm t)).comp measurable_timeReversal

@[simp] lemma skorokhodD01_sum_apply {ι : Type*} (s : Finset ι) (f : ι → SkorokhodD01) (t : I) :
    (∑ i ∈ s, f i) t = ∑ i ∈ s, f i t := by
  classical induction s using Finset.induction_on <;> simp [*]

lemma supAbsFunctional_add_le (f g : SkorokhodD01) :
    supAbsFunctional (f + g) ≤ supAbsFunctional f + supAbsFunctional g :=
  supAbsFunctional_le fun t ↦ (abs_add_le (f t) (g t)).trans
    (add_le_add (abs_apply_le_supAbsFunctional f t) (abs_apply_le_supAbsFunctional g t))

lemma supAbsFunctional_sub_le (f g : SkorokhodD01) :
    supAbsFunctional (f - g) ≤ supAbsFunctional f + supAbsFunctional g := by
  simpa [sub_eq_add_neg] using supAbsFunctional_add_le f (-g)

lemma supAbsFunctional_timeReversal_le (f : SkorokhodD01) :
    supAbsFunctional f.timeReversal ≤ supAbsFunctional f :=
  supAbsFunctional_le fun s ↦
    SkorokhodD01.abs_leftLim_le_of_forall (abs_apply_le_supAbsFunctional f) (unitInterval.symm s)

/-- Uniform convergence (`supAbsFunctional (u n - x) → 0`) implies $J_1$-convergence. -/
theorem tendsto_skorokhodD01_of_supAbsFunctional_sub {u : ℕ → SkorokhodD01} {x : SkorokhodD01}
    (h : Tendsto (fun n ↦ supAbsFunctional (u n - x)) atTop (𝓝 0)) : Tendsto u atTop (𝓝 x) :=
  tendsto_iff_dist_tendsto_zero.mpr <|
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ dist_nonneg)
      fun n ↦ dist_le_sup_abs _ _ (supAbsFunctional_nonneg _) fun t ↦ by
        simpa using abs_apply_le_supAbsFunctional (u n - x) t

/-- Cylindrical Borel measurability criterion for maps into `SkorokhodSpace ℝ`. -/
theorem measurable_skorokhodSpace_of_eval {Ω : Type*} [MeasurableSpace Ω]
    {Φ : Ω → SkorokhodSpace ℝ} (hΦ : ∀ t : ℝ≥0, Measurable (fun ω ↦ Φ ω t)) : Measurable Φ := by
  rw [measurable_iff_comap_le]
  conv_lhs =>
    rw [show SkorokhodSpace.instMeasurableSpace = SkorokhodSpace.cylindricalMeasurableSpace from
      SkorokhodSpace.instMeasurableSpace_eq_cylindricalMeasurableSpace,
      SkorokhodSpace.cylindricalMeasurableSpace_def]
  rw [MeasurableSpace.comap_iSup]
  exact iSup_le fun t ↦ by rw [MeasurableSpace.comap_comp, ← measurable_iff_comap_le]; exact hΦ t

@[simp] lemma skorokhodSpace_sum_apply {ι : Type*} (s : Finset ι) (f : ι → SkorokhodSpace ℝ)
    (t : ℝ≥0) : (∑ i ∈ s, f i) t = ∑ i ∈ s, f i t := by
  classical induction s using Finset.induction_on <;> simp [*]

private lemma skorokhodSpace_supNormAt_mono {E : Type*} [SeminormedAddCommGroup E] {T₁ T₂ : ℝ≥0}
    (hT : T₁ ≤ T₂) (x : SkorokhodSpace E) : x.supNormAt T₁ ≤ x.supNormAt T₂ :=
  SkorokhodSpace.supNormAt_le fun _ ht ↦ SkorokhodSpace.norm_le_supNormAt (ht.trans hT) x

/-- Compact-uniform convergence across all horizons $T$ implies $J_1$-convergence. -/
theorem tendsto_skorokhodSpace_of_supNormAt_sub {E : Type*} [SeminormedAddCommGroup E]
    {u : ℕ → SkorokhodSpace E} {x : SkorokhodSpace E}
    (h : ∀ T : ℝ≥0, Tendsto (fun n ↦ SkorokhodSpace.supNormAt T (u n - x)) atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 x) :=
  SkorokhodSpace.tendsto_of_uniformOn_Iic fun T ε hε ↦
    ((h T).eventually (gt_mem_nhds hε)).mono fun _ hn _ ht ↦ by
      rw [dist_eq_norm, ← SkorokhodSpace.sub_apply]
      exact (SkorokhodSpace.norm_le_supNormAt ht _).trans_lt hn

/-- The uniform norm of `x.toSkorokhodD01 T hT` on $[0, 1]$ equals `x.supNormAt T`. -/
@[simp] theorem supAbsFunctional_toSkorokhodD01 (T : ℝ≥0) (hT : 0 < T)
    (x : SkorokhodSpace ℝ) : supAbsFunctional (x.toSkorokhodD01 T hT) = x.supNormAt T := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := hT
  refine le_antisymm (supAbsFunctional_le fun u ↦ ?_) (SkorokhodSpace.supNormAt_le fun t ht ↦ ?_)
  · rw [SkorokhodSpace.toSkorokhodD01_apply, ← Real.norm_eq_abs]
    exact SkorokhodSpace.norm_le_supNormAt
      (Real.toNNReal_le_iff_le_coe.mpr (mul_le_of_le_one_left T.2 u.2.2)) x
  · let u : I := ⟨(t : ℝ) / (T : ℝ), div_nonneg t.2 T.2, (div_le_one hT_pos).mpr ht⟩
    have htu : Real.toNNReal (u.1 * (T : ℝ)) = t := by ext; simp [u, div_mul_cancel₀ _ hT_pos.ne']
    simpa [SkorokhodSpace.toSkorokhodD01_apply, htu, Real.norm_eq_abs] using
      abs_apply_le_supAbsFunctional (x.toSkorokhodD01 T hT) u

@[simp] lemma toSkorokhodD01_add (T : ℝ≥0) (hT : 0 < T) (x y : SkorokhodSpace ℝ) :
    (x + y).toSkorokhodD01 T hT = x.toSkorokhodD01 T hT + y.toSkorokhodD01 T hT := by ext; simp

@[simp] lemma toSkorokhodD01_sub (T : ℝ≥0) (hT : 0 < T) (x y : SkorokhodSpace ℝ) :
    (x - y).toSkorokhodD01 T hT = x.toSkorokhodD01 T hT - y.toSkorokhodD01 T hT := by ext; simp

end Bridges

/-! ### 2. Expectation Path and Empirical Mean on `SkorokhodD01` -/

section UnitIntervalMean

variable {Ω : Type*}

/-- Sample empirical mean $\bar X_n(\omega) = n^{-1} \bullet \sum_{k < n} X_k(\omega)$ in
`SkorokhodD01`. -/
@[expose] noncomputable def empiricalMeanD01 (X : ℕ → Ω → SkorokhodD01) (n : ℕ) (ω : Ω) :
    SkorokhodD01 :=
  (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, X k ω

private lemma empiricalMeanD01_def (X : ℕ → Ω → SkorokhodD01) (n : ℕ) (ω : Ω) :
    empiricalMeanD01 X n ω = (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, X k ω := rfl

@[simp, grind =] theorem empiricalMeanD01_apply (X : ℕ → Ω → SkorokhodD01) (n : ℕ) (ω : Ω) (t : I) :
    empiricalMeanD01 X n ω t = (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, X k ω t := by
  simp [empiricalMeanD01_def]

@[simp] theorem empiricalMeanD01_zero (X : ℕ → Ω → SkorokhodD01) (ω : Ω) :
    empiricalMeanD01 X 0 ω = 0 := by simp [empiricalMeanD01_def]

section Measurable

variable [MeasurableSpace Ω] {μ : Measure Ω}

private lemma integrable_eval_d01 {X : Ω → SkorokhodD01} (hX : AEMeasurable X μ)
    (hint : Integrable (fun ω ↦ supAbsFunctional (X ω)) μ) (t : I) :
    Integrable (fun ω ↦ X ω t) μ :=
  hint.mono' ((SkorokhodD01.measurable_eval t).comp_aemeasurable hX).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ abs_apply_le_supAbsFunctional (X ω) t)

private lemma integrable_leftLim_d01 {X : Ω → SkorokhodD01} (hX : AEMeasurable X μ)
    (hint : Integrable (fun ω ↦ supAbsFunctional (X ω)) μ) (t : I) :
    Integrable (fun ω ↦ (X ω).leftLim t) μ :=
  hint.mono' ((measurable_skorokhodD01_leftLim t).comp_aemeasurable hX).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦
      SkorokhodD01.abs_leftLim_le_of_forall (abs_apply_le_supAbsFunctional (X ω)) t)

private lemma tendsto_integral_eval_d01 {l : Filter I} [l.IsCountablyGenerated]
    {X : Ω → SkorokhodD01} (hX : AEMeasurable X μ)
    (hint : Integrable (fun ω ↦ supAbsFunctional (X ω)) μ) {g : Ω → ℝ}
    (hlim : ∀ ω, Tendsto (X ω) l (𝓝 (g ω))) :
    Tendsto (fun s : I ↦ ∫ ω, X ω s ∂μ) l (𝓝 (∫ ω, g ω ∂μ)) :=
  tendsto_integral_filter_of_dominated_convergence (F := fun s ω ↦ X ω s)
    (fun ω ↦ supAbsFunctional (X ω))
    (Eventually.of_forall fun s ↦
      ((SkorokhodD01.measurable_eval s).comp_aemeasurable hX).aestronglyMeasurable)
    (Eventually.of_forall fun s ↦
      Eventually.of_forall fun ω ↦ abs_apply_le_supAbsFunctional (X ω) s)
    hint (Eventually.of_forall hlim)

/-- Dominated convergence preserves the càdlàg property on $[0, 1]$. -/
lemma isCadlagOnIcc_integral {X : Ω → SkorokhodD01} (hX : AEMeasurable X μ)
    (hint : Integrable (fun ω ↦ supAbsFunctional (X ω)) μ) :
    IsCadlagOnIcc (fun t : I ↦ ∫ ω, X ω t ∂μ) :=
  ⟨fun _ ht ↦ tendsto_integral_eval_d01 hX hint fun ω ↦ (X ω).isCadlag.tendsto_nhdsGT ht,
    fun t ht ↦ ⟨∫ ω, (X ω).leftLim t ∂μ,
      tendsto_integral_eval_d01 hX hint fun ω ↦ (X ω).tendsto_nhdsLT_leftLim ht⟩⟩

/-- Pointwise expectation path $t \mapsto \int_\Omega X(\omega)(t)\,d\mu(\omega)$ in
`SkorokhodD01`, totalized to `0` when $X$ is not $\mu$-a.e. measurable or `supAbsFunctional ∘ X`
is not integrable. -/
noncomputable def meanD01 (X : Ω → SkorokhodD01) (μ : Measure Ω) : SkorokhodD01 := by
  classical exact if h : AEMeasurable X μ ∧ Integrable (fun ω ↦ supAbsFunctional (X ω)) μ then
    ⟨fun t ↦ ∫ ω, X ω t ∂μ, isCadlagOnIcc_integral h.1 h.2⟩ else 0

private lemma meanD01_def (X : Ω → SkorokhodD01) (μ : Measure Ω) :
    meanD01 X μ = (by
      classical exact if h : AEMeasurable X μ ∧ Integrable (fun ω ↦ supAbsFunctional (X ω)) μ then
        ⟨fun t ↦ ∫ ω, X ω t ∂μ, isCadlagOnIcc_integral h.1 h.2⟩ else 0) := rfl

@[simp, grind =] theorem meanD01_apply {X : Ω → SkorokhodD01} (hX : AEMeasurable X μ)
    (hint : Integrable (fun ω ↦ supAbsFunctional (X ω)) μ) (t : I) :
    meanD01 X μ t = ∫ ω, X ω t ∂μ := by
  have h : AEMeasurable X μ ∧ Integrable (fun ω ↦ supAbsFunctional (X ω)) μ := ⟨hX, hint⟩
  simp [meanD01_def, h]

/-- Totalization of `meanD01 X μ` to `0` when `supAbsFunctional ∘ X` is not $\mu$-integrable. -/
theorem meanD01_of_not_integrable {X : Ω → SkorokhodD01}
    (h : ¬ Integrable (fun ω ↦ supAbsFunctional (X ω)) μ) : meanD01 X μ = 0 := by
  simp [meanD01_def, h]

/-- Left limits commute with `meanD01`: `(meanD01 X μ).leftLim t = ∫ ω, (X ω).leftLim t ∂μ`. -/
theorem leftLim_meanD01 {X : Ω → SkorokhodD01} (hX : AEMeasurable X μ)
    (hint : Integrable (fun ω ↦ supAbsFunctional (X ω)) μ) (t : I) :
    (meanD01 X μ).leftLim t = ∫ ω, (X ω).leftLim t ∂μ := by
  rcases eq_or_lt_of_le (unitInterval.nonneg' (t := t)) with ht0 | ht
  · rw [← ht0]; simp [meanD01_apply hX hint]
  · exact (meanD01 X μ).leftLim_eq_of_tendsto_nhdsLT ht <|
      (tendsto_integral_eval_d01 hX hint fun ω ↦ (X ω).tendsto_nhdsLT_leftLim ht).congr
        fun s ↦ (meanD01_apply hX hint s).symm

/-- Borel measurability of `empiricalMeanD01 X n` when `X k` is measurable for all $k < n$. -/
theorem measurable_empiricalMeanD01 {X : ℕ → Ω → SkorokhodD01} {n : ℕ}
    (hX : ∀ k < n, Measurable (X k)) : Measurable (empiricalMeanD01 X n) :=
  SkorokhodD01.measurable_of_eval fun u ↦ by
    simp_rw [empiricalMeanD01_apply]
    exact measurable_const.mul <| Finset.measurable_sum (Finset.range n) fun k hk ↦
      (SkorokhodD01.measurable_eval u).comp (hX k (Finset.mem_range.mp hk))

/-- Almost-everywhere measurability of `empiricalMeanD01 X n`. -/
theorem aemeasurable_empiricalMeanD01 {X : ℕ → Ω → SkorokhodD01} {n : ℕ}
    (hX : ∀ k < n, AEMeasurable (X k) μ) : AEMeasurable (empiricalMeanD01 X n) μ := by
  have havg : Measurable (fun v : Fin n → SkorokhodD01 ↦
      empiricalMeanD01 (fun k w ↦ if hk : k < n then w ⟨k, hk⟩ else 0) n v) :=
    measurable_empiricalMeanD01 fun k hk ↦ by simpa [hk] using measurable_pi_apply (⟨k, hk⟩ : Fin n)
  refine (havg.comp_aemeasurable (aemeasurable_pi_iff.mpr fun i ↦ hX i.1 i.2)).congr
    (Eventually.of_forall fun _ ↦ by
      ext u; simp only [Function.comp_apply, empiricalMeanD01_apply]
      congr 1; exact Finset.sum_congr rfl fun _ hk ↦ by simp [Finset.mem_range.mp hk])

end Measurable
end UnitIntervalMean

/-! ### 3. Ranga Rao's Uniform & $J_1$ SLLN and Converse on `SkorokhodD01` -/

section RangaRaoD01

/-- Rational right-oscillation functional $\sup_{q \in \mathbb{Q} \cap (t, b)} |f(q) - f(t)|$ on
`SkorokhodD01`. -/
noncomputable def rightOscD01 (t b : I) (f : SkorokhodD01) : ℝ :=
  ⨆ q : {q : ℚ // (t : ℝ) < (q : ℝ) ∧ (q : ℝ) < (b : ℝ)},
    |f ⟨q.1, t.2.1.trans q.2.1.le, q.2.2.le.trans b.2.2⟩ - f t|

/-- The rational right-oscillation functional `rightOscD01 t b` is Borel measurable. -/
lemma measurable_rightOscD01 (t b : I) : Measurable (rightOscD01 t b) :=
  .iSup fun q ↦ continuous_abs.measurable.comp
    ((SkorokhodD01.measurable_eval ⟨q.1, t.2.1.trans q.2.1.le, q.2.2.le.trans b.2.2⟩).sub
      (SkorokhodD01.measurable_eval t))

private lemma bddAbove_rightOscD01 (t b : I) (f : SkorokhodD01) :
    BddAbove (Set.range fun q : {q : ℚ // (t : ℝ) < (q : ℝ) ∧ (q : ℝ) < (b : ℝ)} ↦
      |f ⟨q.1, t.2.1.trans q.2.1.le, q.2.2.le.trans b.2.2⟩ - f t|) :=
  ⟨2 * supAbsFunctional f, by
    rintro _ ⟨q, rfl⟩
    have h1 := abs_apply_le_supAbsFunctional f ⟨q.1, t.2.1.trans q.2.1.le, q.2.2.le.trans b.2.2⟩
    linarith [abs_sub (f ⟨q.1, t.2.1.trans q.2.1.le, q.2.2.le.trans b.2.2⟩) (f t),
      abs_apply_le_supAbsFunctional f t]⟩

/-- For $t < b$, `rightOscD01 t b f` is nonnegative. -/
lemma rightOscD01_nonneg {t b : I} (htb : t < b) (f : SkorokhodD01) :
    0 ≤ rightOscD01 t b f := by
  rcases exists_rat_btwn (show (t : ℝ) < (b : ℝ) from htb) with ⟨q, hq1, hq2⟩
  exact (abs_nonneg _).trans (le_ciSup (bddAbove_rightOscD01 t b f) ⟨q, hq1, hq2⟩)

/-- For $t < b$, `rightOscD01 t b f` is bounded by $2 \|f\|_\infty$. -/
lemma rightOscD01_le {t b : I} (htb : t < b) (f : SkorokhodD01) :
    rightOscD01 t b f ≤ 2 * supAbsFunctional f := by
  rcases exists_rat_btwn (show (t : ℝ) < (b : ℝ) from htb) with ⟨q, hq1, hq2⟩
  have : Nonempty {q : ℚ // (t : ℝ) < (q : ℝ) ∧ (q : ℝ) < (b : ℝ)} := ⟨⟨q, hq1, hq2⟩⟩
  refine ciSup_le fun r ↦ ?_
  have h1 := abs_apply_le_supAbsFunctional f ⟨r.1, t.2.1.trans r.2.1.le, r.2.2.le.trans b.2.2⟩
  linarith [abs_sub (f ⟨r.1, t.2.1.trans r.2.1.le, r.2.2.le.trans b.2.2⟩) (f t),
    abs_apply_le_supAbsFunctional f t]

/-- Right-continuity bounds $|f(u) - f(t)|$ by `rightOscD01 t b f` for $t \le u < b$. -/
lemma abs_sub_le_rightOscD01 {t b u : I} (htu : t ≤ u) (hub : u < b) (f : SkorokhodD01) :
    |f u - f t| ≤ rightOscD01 t b f := by
  refine le_of_forall_pos_lt_add fun η hη ↦ ?_
  have hu1 : u < 1 := lt_of_lt_of_le hub (unitInterval.le_one' (t := b))
  rcases Metric.tendsto_nhdsWithin_nhds.mp (f.isCadlag.tendsto_nhdsGT hu1) η hη with ⟨δ, hδ, hδf⟩
  rcases exists_rat_btwn (lt_min (show (u : ℝ) < (b : ℝ) from hub) (lt_add_of_pos_right _ hδ)) with
    ⟨q, huq, hqmin⟩
  have hqb : (q : ℝ) < (b : ℝ) := hqmin.trans_le (min_le_left _ _)
  have hqδ : (q : ℝ) < (u : ℝ) + δ := hqmin.trans_le (min_le_right _ _)
  let v : I := ⟨q, u.2.1.trans huq.le, hqb.le.trans b.2.2⟩
  have hdv : dist v u < δ := by
    rw [Subtype.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr huq)]; linarith
  have hfv : |f v - f u| < η := by simpa [Real.dist_eq] using hδf huq hdv
  have hle : |f v - f t| ≤ rightOscD01 t b f :=
    le_ciSup (bddAbove_rightOscD01 t b f) ⟨q, (Subtype.coe_le_coe.mpr htu).trans_lt huq, hqb⟩
  linarith [abs_sub_le (f u) (f v) (f t), abs_sub_comm (f u) (f v)]

/-- Time reversal bounds $|f(u) - f(t-)|$ by the right oscillation of `f.timeReversal` for
$a < u < t$. -/
lemma abs_sub_leftLim_le_rightOscD01_timeReversal {a t u : I} (hau : a < u) (hut : u < t)
    (f : SkorokhodD01) :
    |f u - f.leftLim t| ≤
      rightOscD01 (unitInterval.symm t) (unitInterval.symm a) f.timeReversal := by
  let s : I := unitInterval.symm u
  have hu1 : u < 1 := lt_of_lt_of_le hut (unitInterval.le_one' (t := t))
  have hs0 : 0 < s := by simpa [s] using unitInterval.strictAnti_symm hu1
  have hts : unitInterval.symm t < s := unitInterval.strictAnti_symm hut
  have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs0⟩
  have hrec : f u = f.timeReversal.leftLim s := by
    rw [f.leftLim_timeReversal hs0, unitInterval.symm_symm]
  have ht_rev : f.leftLim t = f.timeReversal (unitInterval.symm t) := by
    simp [SkorokhodD01.timeReversal_apply]
  rw [hrec, ht_rev]
  refine le_of_tendsto ((f.timeReversal.tendsto_nhdsLT_leftLim hs0).sub tendsto_const_nhds).abs ?_
  filter_upwards [Ioo_mem_nhdsLT hts] with v hv
  exact abs_sub_le_rightOscD01 hv.1.le (hv.2.trans (unitInterval.strictAnti_symm hau))
    f.timeReversal

/-- For $t < 1$, `rightOscD01 t b f` vanishes as $b \downarrow t$. -/
lemma tendsto_rightOscD01_nhdsGT {t : I} (ht : t < 1) (f : SkorokhodD01) :
    Tendsto (fun b : I ↦ rightOscD01 t b f) (𝓝[>] t) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  rcases Metric.tendsto_nhdsWithin_nhds.mp (f.isCadlag.tendsto_nhdsGT ht) (ε / 2) (half_pos hε) with
    ⟨δ, hδ, hδf⟩
  refine ⟨δ, hδ, fun b htb hdb ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (rightOscD01_nonneg htb f)]
  rcases exists_rat_btwn (show (t : ℝ) < (b : ℝ) from htb) with ⟨q₀, hq₀1, hq₀2⟩
  have : Nonempty {q : ℚ // (t : ℝ) < (q : ℝ) ∧ (q : ℝ) < (b : ℝ)} := ⟨⟨q₀, hq₀1, hq₀2⟩⟩
  refine (ciSup_le fun q ↦ ?_).trans_lt (half_lt_self hε)
  let v : I := ⟨q.1, t.2.1.trans q.2.1.le, q.2.2.le.trans b.2.2⟩
  have hbt : (b : ℝ) - (t : ℝ) < δ := by
    rwa [Subtype.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr htb)] at hdb
  have hdv : dist v t < δ := by
    rw [Subtype.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr q.2.1)]; linarith [q.2.2]
  exact (by simpa [Real.dist_eq] using hδf q.2.1 hdv : |f v - f t| < ε / 2).le

private lemma ae_tendsto_avg_comp_d01 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : ℕ → Ω → SkorokhodD01} (hindep : Pairwise fun i j ↦ IndepFun (Y i) (Y j) μ)
    (hident : ∀ k, IdentDistrib (Y k) (Y 0) μ μ)
    (hint : Integrable (fun ω ↦ supAbsFunctional (Y 0 ω)) μ)
    {φ : SkorokhodD01 → ℝ} (hφ : Measurable φ) {C : ℝ}
    (hbound : ∀ f, |φ f| ≤ C * supAbsFunctional f) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, φ (Y k ω)) / (n : ℝ))
      atTop (𝓝 (∫ ω, φ (Y 0 ω) ∂μ)) :=
  strong_law_ae_real (fun k ω ↦ φ (Y k ω))
    ((hint.const_mul C).mono'
      (hφ.comp_aemeasurable (hident 0).aemeasurable_fst).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ hbound (Y 0 ω)))
    (fun _ _ hij ↦ (hindep hij).comp hφ hφ) (fun k ↦ (hident k).comp hφ)

private lemma abs_avg_le_of_osc {n : ℕ} (hn : 0 < n) (x c d : ℕ → ℝ)
    (hd : ∀ k, |x k - c k| ≤ d k) :
    |(n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, x k| ≤
      |(∑ k ∈ Finset.range n, c k) / (n : ℝ)| + (∑ k ∈ Finset.range n, d k) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsum : ∑ k ∈ Finset.range n, x k =
      (∑ k ∈ Finset.range n, c k) + ∑ k ∈ Finset.range n, (x k - c k) := by
    rw [← Finset.sum_add_distrib]; congr 1; ext k; ring
  rw [← div_eq_inv_mul, hsum, add_div]
  have h2 : |(∑ k ∈ Finset.range n, (x k - c k)) / (n : ℝ)| ≤
      (∑ k ∈ Finset.range n, d k) / (n : ℝ) := by
    rw [abs_div, abs_of_pos hn_pos]
    exact div_le_div_of_nonneg_right
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ hd k)) hn_pos.le
  linarith [abs_add_le ((∑ k ∈ Finset.range n, c k) / (n : ℝ))
    ((∑ k ∈ Finset.range n, (x k - c k)) / (n : ℝ))]

private lemma ofReal_le_one_add_tsum_indicator_Ici (z : ℝ) :
    ENNReal.ofReal z ≤
      1 + ∑' n : ℕ, (Set.Ici ((n + 1 : ℕ) : ℝ)).indicator (fun _ ↦ (1 : ℝ≥0∞)) z := by
  rcases le_or_gt z 0 with hz | hz
  · simp [ENNReal.ofReal_of_nonpos hz]
  · let k : ℕ := ⌊z⌋₊
    have hofReal : ENNReal.ofReal z ≤ 1 + (k : ℝ≥0∞) :=
      (ENNReal.ofReal_le_ofReal (Nat.lt_floor_add_one z).le).trans_eq <| by
        rw [ENNReal.ofReal_add (Nat.cast_nonneg k) zero_le_one, ENNReal.ofReal_natCast,
          ENNReal.ofReal_one, add_comm]
    refine hofReal.trans (add_le_add le_rfl ?_)
    have hmem : ∀ n ∈ Finset.range k, ((n + 1 : ℕ) : ℝ) ≤ z := fun n hn ↦
      (by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hn) :
        ((n + 1 : ℕ) : ℝ) ≤ (k : ℝ)).trans (Nat.floor_le hz.le)
    have hsum : (k : ℝ≥0∞) =
        ∑ n ∈ Finset.range k, (Set.Ici ((n + 1 : ℕ) : ℝ)).indicator (fun _ ↦ (1 : ℝ≥0∞)) z := by
      rw [Finset.sum_congr rfl fun n hn ↦ Set.indicator_of_mem (hmem n hn) _, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, mul_one]
    exact hsum ▸ sum_le_tsum (Finset.range k)

/-- By dominated convergence, for any $t < 1$ and $\eta > 0$ there exists $b > t$ with
$\int \mathrm{rightOscD01}\ t\ b\ (Z(\omega))\,d\mu(\omega) < \eta$. -/
lemma exists_rightOscD01_integral_lt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z : Ω → SkorokhodD01} (hZ : AEMeasurable Z μ)
    (hint : Integrable (fun ω ↦ supAbsFunctional (Z ω)) μ) {t : I} (ht : t < 1) {η : ℝ}
    (hη : 0 < η) : ∃ b : I, t < b ∧ ∫ ω, rightOscD01 t b (Z ω) ∂μ < η := by
  have : (𝓝[>] t).NeBot := nhdsGT_neBot_of_exists_gt ⟨1, ht⟩
  have hconv : Tendsto (fun b : I ↦ ∫ ω, rightOscD01 t b (Z ω) ∂μ) (𝓝[>] t) (𝓝 0) := by
    simpa using tendsto_integral_filter_of_dominated_convergence
      (F := fun b ω ↦ rightOscD01 t b (Z ω)) (fun ω ↦ 2 * supAbsFunctional (Z ω))
      (Eventually.of_forall fun b ↦
        ((measurable_rightOscD01 t b).comp_aemeasurable hZ).aestronglyMeasurable)
      (Filter.eventually_of_mem self_mem_nhdsWithin fun b htb ↦ Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (rightOscD01_nonneg htb (Z ω))]
        exact rightOscD01_le htb (Z ω))
      (hint.const_mul 2) (Eventually.of_forall fun ω ↦ tendsto_rightOscD01_nhdsGT ht (Z ω))
  exact Filter.nonempty_of_mem
    (Filter.inter_mem self_mem_nhdsWithin (hconv.eventually (gt_mem_nhds hη)))

private lemma isOpen_imp_mem {P : Prop} {s : Set I} (hs : IsOpen s) :
    IsOpen {u : I | P → u ∈ s} := by
  by_cases h : P
  · convert hs using 1; ext; simp [h]
  · convert isOpen_univ (X := I) using 1; ext; simp [h]

private lemma ae_eventually_supAbsFunctional_empiricalMeanD01_lt {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Y : ℕ → Ω → SkorokhodD01}
    (hindep : Pairwise fun i j ↦ IndepFun (Y i) (Y j) μ)
    (hident : ∀ k, IdentDistrib (Y k) (Y 0) μ μ)
    (hint : Integrable (fun ω ↦ supAbsFunctional (Y 0 ω)) μ)
    (hmean_eval : ∀ t : I, ∫ ω, Y 0 ω t ∂μ = 0)
    (hmean_left : ∀ t : I, ∫ ω, (Y 0 ω).leftLim t ∂μ = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, supAbsFunctional (empiricalMeanD01 Y n ω) < ε := by
  classical
  have hY0 : AEMeasurable (Y 0) μ := (hident 0).aemeasurable_fst
  have hY0_rev : AEMeasurable (fun ω ↦ (Y 0 ω).timeReversal) μ :=
    measurable_timeReversal.comp_aemeasurable hY0
  have hmeas_sup := continuous_supAbsFunctional.measurable
  have hint_rev : Integrable (fun ω ↦ supAbsFunctional (Y 0 ω).timeReversal) μ :=
    hint.mono' (hmeas_sup.comp_aemeasurable hY0_rev).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (supAbsFunctional_nonneg _)]
        exact supAbsFunctional_timeReversal_le (Y 0 ω))
  have hexL : ∀ t : I, ∃ a : I, 0 < t → a < t ∧ ∫ ω,
      rightOscD01 (unitInterval.symm t) (unitInterval.symm a) (Y 0 ω).timeReversal ∂μ < ε / 4 :=
    fun t ↦ if ht0 : 0 < t then
      let ⟨b', htb', hib'⟩ := exists_rightOscD01_integral_lt hY0_rev hint_rev
        (t := unitInterval.symm t) (by simpa using unitInterval.strictAnti_symm ht0)
        (η := ε / 4) (by positivity)
      ⟨unitInterval.symm b', fun _ ↦
        ⟨by simpa using unitInterval.strictAnti_symm htb', by simpa using hib'⟩⟩
    else ⟨0, fun h ↦ (ht0 h).elim⟩
  have hexR : ∀ t : I, ∃ b : I, t < 1 → t < b ∧ ∫ ω, rightOscD01 t b (Y 0 ω) ∂μ < ε / 4 := fun t ↦
    if ht1 : t < 1 then
      let ⟨b, htb, hib⟩ := exists_rightOscD01_integral_lt hY0 hint ht1 (by positivity)
      ⟨b, fun _ ↦ ⟨htb, hib⟩⟩
    else ⟨1, fun h ↦ (ht1 h).elim⟩
  choose aOf haOf using hexL; choose bOf hbOf using hexR
  let UOf : I → Set I := fun t ↦ {u : I | (0 < t → aOf t < u) ∧ (t < 1 → u < bOf t)}
  have hU_open : ∀ t : I, IsOpen (UOf t) := fun t ↦
    (isOpen_imp_mem (isOpen_Ioi (a := aOf t))).inter (isOpen_imp_mem (isOpen_Iio (a := bOf t)))
  rcases isCompact_univ.elim_finite_subcover UOf hU_open
      (fun u _ ↦ mem_iUnion.mpr ⟨u, fun h ↦ (haOf u h).1, fun h ↦ (hbOf u h).1⟩) with ⟨F, hF_cover⟩
  have hae_pt : ∀ t : I, ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop,
      |(∑ k ∈ Finset.range n, Y k ω t) / (n : ℝ)| < ε / 4 ∧
      |(∑ k ∈ Finset.range n, (Y k ω).leftLim t) / (n : ℝ)| < ε / 4 ∧
      (0 < t → (∑ k ∈ Finset.range n,
        rightOscD01 (unitInterval.symm t) (unitInterval.symm (aOf t))
          (Y k ω).timeReversal) / (n : ℝ) < ε / 2) ∧
      (t < 1 → (∑ k ∈ Finset.range n, rightOscD01 t (bOf t) (Y k ω)) / (n : ℝ) < ε / 2) := by
    intro t
    have h1 := ae_tendsto_avg_comp_d01 hindep hident hint (SkorokhodD01.measurable_eval t)
      (C := 1) (fun f ↦ by simpa using abs_apply_le_supAbsFunctional f t)
    have h2 := ae_tendsto_avg_comp_d01 hindep hident hint (measurable_skorokhodD01_leftLim t)
      (C := 1) (fun f ↦ by
        simpa using SkorokhodD01.abs_leftLim_le_of_forall (abs_apply_le_supAbsFunctional f) t)
    have h3 : ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, 0 < t → (∑ k ∈ Finset.range n,
        rightOscD01 (unitInterval.symm t) (unitInterval.symm (aOf t))
          (Y k ω).timeReversal) / (n : ℝ) < ε / 2 := by
      by_cases ht0 : 0 < t
      · have hsymm := unitInterval.strictAnti_symm (haOf t ht0).1
        refine (ae_tendsto_avg_comp_d01 hindep hident hint
          ((measurable_rightOscD01 _ _).comp measurable_timeReversal) (C := 2) (fun f ↦ by
            dsimp only [Function.comp_apply]
            rw [abs_of_nonneg (rightOscD01_nonneg hsymm f.timeReversal)]
            exact (rightOscD01_le hsymm f.timeReversal).trans
              (mul_le_mul_of_nonneg_left (supAbsFunctional_timeReversal_le f) zero_le_two))).mono
          fun _ hω ↦ (hω.eventually (gt_mem_nhds ((haOf t ht0).2.trans (by linarith)))).mono
            fun _ hn _ ↦ hn
      · exact Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ h ↦ (ht0 h).elim
    have h4 : ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop,
        t < 1 → (∑ k ∈ Finset.range n, rightOscD01 t (bOf t) (Y k ω)) / (n : ℝ) < ε / 2 := by
      by_cases ht1 : t < 1
      · refine (ae_tendsto_avg_comp_d01 hindep hident hint (measurable_rightOscD01 t (bOf t))
          (C := 2) (fun f ↦ by
            rw [abs_of_nonneg (rightOscD01_nonneg (hbOf t ht1).1 f)]
            exact rightOscD01_le (hbOf t ht1).1 f)).mono fun _ hω ↦
          (hω.eventually (gt_mem_nhds ((hbOf t ht1).2.trans (by linarith)))).mono fun _ hn _ ↦ hn
      · exact Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ h ↦ (ht1 h).elim
    filter_upwards [h1, h2, h3, h4] with ω hω1 hω2 hω3 hω4
    rw [hmean_eval t] at hω1; rw [hmean_left t] at hω2
    filter_upwards [hω1.eventually (Metric.ball_mem_nhds 0 (by positivity : 0 < ε / 4)),
      hω2.eventually (Metric.ball_mem_nhds 0 (by positivity : 0 < ε / 4)), hω3, hω4] with _ hn1 hn2
      hn3 hn4
    exact ⟨by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hn1,
      by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hn2, hn3, hn4⟩
  filter_upwards [(ae_ball_iff F.countable_toSet).mpr fun t _ ↦ hae_pt t] with ω hω
  filter_upwards [eventually_gt_atTop 0, (Filter.eventually_all_finset F).mpr hω] with n hn hFn
  refine (supAbsFunctional_le fun u ↦ ?_).trans_lt (by linarith : 3 * (ε / 4) < ε)
  rcases mem_iUnion₂.mp (hF_cover (mem_univ u)) with ⟨t, htF, huU⟩
  rcases hFn t htF with ⟨hpt, hlt_lim, hleft, hright⟩
  rw [empiricalMeanD01_apply]
  rcases lt_or_ge u t with hut | htu
  · have ht0 : 0 < t := lt_of_le_of_lt (unitInterval.nonneg' (t := u)) hut
    linarith [abs_avg_le_of_osc hn (fun k ↦ Y k ω u) (fun k ↦ (Y k ω).leftLim t) _
      (fun k ↦ abs_sub_leftLim_le_rightOscD01_timeReversal (huU.1 ht0) hut (Y k ω)), hleft ht0]
  · rcases eq_or_lt_of_le htu with rfl | htu_lt
    · rw [← div_eq_inv_mul]; linarith
    · have ht1 : t < 1 := lt_of_lt_of_le htu_lt (unitInterval.le_one' (t := u))
      linarith [abs_avg_le_of_osc hn (fun k ↦ Y k ω u) (fun k ↦ Y k ω t) _
        (fun k ↦ abs_sub_le_rightOscD01 htu (huU.2 ht1) (Y k ω)), hright ht1]

section ProbabilisticD01

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

section SLLND01

variable {X : ℕ → Ω → SkorokhodD01}
  (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
  (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ)
  (hint : Integrable (fun ω ↦ supAbsFunctional (X 0 ω)) μ)

include hindep hident hint in
/-- **Ranga Rao's Uniform Strong Law of Large Numbers on $\mathcal{D}[0, 1]$**: under pairwise
independence, identical distribution, and integrable uniform norm, `empiricalMeanD01 X n ω`
converges uniformly on $[0, 1]$ to `meanD01 (X 0) μ` almost surely. -/
theorem ae_tendsto_supAbsFunctional_empiricalMeanD01_sub :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ supAbsFunctional (empiricalMeanD01 X n ω - meanD01 (X 0) μ))
      atTop (𝓝 0) := by
  let m₀ : SkorokhodD01 := meanD01 (X 0) μ
  have hX0 : AEMeasurable (X 0) μ := (hident 0).aemeasurable_fst
  have hsub : Measurable (fun f : SkorokhodD01 ↦ f - m₀) :=
    SkorokhodD01.measurable_of_eval fun u ↦ (SkorokhodD01.measurable_eval u).sub measurable_const
  let Y : ℕ → Ω → SkorokhodD01 := fun k ω ↦ X k ω - m₀
  have hindepY : Pairwise fun i j ↦ IndepFun (Y i) (Y j) μ :=
    fun _ _ hij ↦ (hindep hij).comp hsub hsub
  have hidentY : ∀ k, IdentDistrib (Y k) (Y 0) μ μ := fun k ↦ (hident k).comp hsub
  have hintY : Integrable (fun ω ↦ supAbsFunctional (Y 0 ω)) μ :=
    (hint.add (integrable_const (supAbsFunctional m₀))).mono'
      (continuous_supAbsFunctional.measurable.comp_aemeasurable
        (hidentY 0).aemeasurable_fst).aestronglyMeasurable
      (Eventually.of_forall fun _ ↦ by
        rw [Real.norm_of_nonneg (supAbsFunctional_nonneg _)]; exact supAbsFunctional_sub_le _ _)
  have hmean_eval : ∀ t : I, ∫ ω, Y 0 ω t ∂μ = 0 := fun t ↦ by
    change ∫ ω, (X 0 ω t - m₀ t) ∂μ = 0
    rw [integral_sub (integrable_eval_d01 hX0 hint t) (integrable_const _)]
    simp [m₀, meanD01_apply hX0 hint t]
  have hmean_left : ∀ t : I, ∫ ω, (Y 0 ω).leftLim t ∂μ = 0 := fun t ↦ by
    have heq : (fun ω ↦ (Y 0 ω).leftLim t) = fun ω ↦ (X 0 ω).leftLim t - m₀.leftLim t := by
      ext ω; exact SkorokhodD01.leftLim_sub (X 0 ω) m₀ t
    rw [heq, integral_sub (integrable_leftLim_d01 hX0 hint t) (integrable_const _)]
    simp [m₀, leftLim_meanD01 hX0 hint t]
  filter_upwards [ae_all_iff.mpr fun m : ℕ ↦ ae_eventually_supAbsFunctional_empiricalMeanD01_lt
    hindepY hidentY hintY hmean_eval hmean_left (by positivity : 0 < 1 / ((m : ℝ) + 1))] with ω hω
  rw [Metric.tendsto_atTop]; intro ε hε
  rcases exists_nat_one_div_lt hε with ⟨m, hm⟩
  rcases eventually_atTop.mp (hω m) with ⟨N, hN⟩
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  have hn0 : n ≠ 0 := Nat.pos_iff_ne_zero.mp ((le_max_right N 1).trans hn)
  have heq : empiricalMeanD01 X n ω - m₀ = empiricalMeanD01 Y n ω := by
    ext u; simp only [SkorokhodD01.sub_apply, empiricalMeanD01_apply, Y, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub]
    rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn0), one_mul]
  rw [heq, Real.dist_eq, sub_zero, abs_of_nonneg (supAbsFunctional_nonneg _)]
  exact (hN n ((le_max_left N 1).trans hn)).trans hm

include hindep hident hint in
/-- **Ranga Rao's $J_1$ Strong Law of Large Numbers on $\mathcal{D}[0, 1]$**. -/
theorem ae_tendsto_empiricalMeanD01 :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ empiricalMeanD01 X n ω) atTop (𝓝 (meanD01 (X 0) μ)) :=
  (ae_tendsto_supAbsFunctional_empiricalMeanD01_sub hindep hident hint).mono
    fun _ ↦ tendsto_skorokhodD01_of_supAbsFunctional_sub

include hindep hident hint in
/-- **Convergence in Probability (`TendstoInMeasure`) of `empiricalMeanD01`**. -/
theorem tendstoInMeasure_empiricalMeanD01 :
    TendstoInMeasure μ (empiricalMeanD01 X) atTop (fun _ ↦ meanD01 (X 0) μ) :=
  tendstoInMeasure_of_tendsto_ae
    (fun _ ↦ (aemeasurable_empiricalMeanD01
      fun k _ ↦ (hident k).aemeasurable_fst).aestronglyMeasurable)
    (ae_tendsto_empiricalMeanD01 hindep hident hint)

include hindep hident hint in
/-- **Convergence in Distribution (`TendstoInDistribution`) of `empiricalMeanD01`**. -/
theorem tendstoInDistribution_empiricalMeanD01 :
    TendstoInDistribution (empiricalMeanD01 X) atTop (fun _ ↦ meanD01 (X 0) μ) (fun _ ↦ μ) μ :=
  (tendstoInMeasure_empiricalMeanD01 hindep hident hint).tendstoInDistribution
    fun _ ↦ aemeasurable_empiricalMeanD01 fun k _ ↦ (hident k).aemeasurable_fst

end SLLND01

/-- **Converse Necessity of Integrable Uniform Norm for Ranga Rao's Uniform SLLN**: under mutual
independence (`iIndepFun X μ`) and identical distribution, almost-sure uniform convergence of
`empiricalMeanD01 X` to any $m \in \mathcal{D}[0, 1]$ implies
`Integrable (fun ω ↦ supAbsFunctional (X 0 ω)) μ`. -/
theorem integrable_supAbsFunctional_of_ae_tendsto_empiricalMeanD01 {X : ℕ → Ω → SkorokhodD01}
    (hindep : iIndepFun X μ) (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ)
    (hconv : ∃ m : SkorokhodD01, ∀ᵐ ω ∂μ,
      Tendsto (fun n ↦ supAbsFunctional (empiricalMeanD01 X n ω - m)) atTop (𝓝 0)) :
    Integrable (fun ω ↦ supAbsFunctional (X 0 ω)) μ := by
  rcases hconv with ⟨m, hm⟩
  have hdiv_zero : ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ ↦ supAbsFunctional (X n ω) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    filter_upwards [hm] with ω hω
    have hupper := ((hω.comp (tendsto_add_atTop_nat 1)).add hω).add
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)) :
        Tendsto (fun n : ℕ ↦ supAbsFunctional m / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0))
    rw [add_zero, add_zero] at hupper
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun _ ↦ div_nonneg (supAbsFunctional_nonneg _) (by positivity)) fun n ↦ ?_
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hnsmul : ∀ k : ℕ, (k : ℝ) • empiricalMeanD01 X k ω = ∑ j ∈ Finset.range k, X j ω :=
      fun k ↦ by
        rcases Nat.eq_zero_or_pos k with rfl | hk; · simp
        rw [empiricalMeanD01_def, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hk.ne'),
          one_smul]
    have hdiff : X n ω - m = ((n + 1 : ℕ) : ℝ) • (empiricalMeanD01 X (n + 1) ω - m) -
        (n : ℝ) • (empiricalMeanD01 X n ω - m) := by
      rw [smul_sub, smul_sub, hnsmul (n + 1), hnsmul n, Finset.sum_range_succ]
      ext u; simp only [SkorokhodD01.sub_apply, SkorokhodD01.add_apply, SkorokhodD01.smul_apply,
        smul_eq_mul, Nat.cast_add, Nat.cast_one]; ring
    have hstep1 : supAbsFunctional (X n ω) ≤ supAbsFunctional (X n ω - m) + supAbsFunctional m := by
      simpa [sub_add_cancel] using supAbsFunctional_add_le (X n ω - m) m
    have hstep2 : supAbsFunctional (X n ω - m) ≤
        ((n + 1 : ℕ) : ℝ) * supAbsFunctional (empiricalMeanD01 X (n + 1) ω - m) +
          (n : ℝ) * supAbsFunctional (empiricalMeanD01 X n ω - m) := by
      rw [hdiff]; refine (supAbsFunctional_sub_le _ _).trans ?_
      rw [supAbsFunctional_smul, supAbsFunctional_smul, abs_of_pos hn1_pos,
        abs_of_nonneg (Nat.cast_nonneg n)]
    have hstep3 : supAbsFunctional (X n ω - m) / ((n + 1 : ℕ) : ℝ) ≤
        supAbsFunctional (empiricalMeanD01 X (n + 1) ω - m) +
          supAbsFunctional (empiricalMeanD01 X n ω - m) := by
      rw [div_le_iff₀ hn1_pos, add_mul]
      linarith [mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ n : (n : ℝ) ≤ ↑(n + 1))
        (supAbsFunctional_nonneg (empiricalMeanD01 X n ω - m))]
    have hstep4 := div_le_div_of_nonneg_right hstep1 hn1_pos.le
    rw [add_div] at hstep4; dsimp only [Function.comp_apply]; linarith
  have hidZ_raw : ∀ n, IdentDistrib (fun ω ↦ supAbsFunctional (X n ω))
      (fun ω ↦ supAbsFunctional (X 0 ω)) μ μ :=
    fun n ↦ (hident n).comp continuous_supAbsFunctional.measurable
  let Z : ℕ → Ω → ℝ := fun n ↦ (hidZ_raw n).aemeasurable_fst.mk (fun ω ↦ supAbsFunctional (X n ω))
  have hZ_ae : ∀ n, (fun ω ↦ supAbsFunctional (X n ω)) =ᵐ[μ] Z n :=
    fun n ↦ (hidZ_raw n).aemeasurable_fst.ae_eq_mk
  have hZ_meas : ∀ n, Measurable (Z n) := fun n ↦ (hidZ_raw n).aemeasurable_fst.measurable_mk
  have hindepZ : iIndepFun Z μ :=
    (hindep.comp (fun _ ↦ supAbsFunctional) (fun _ ↦ continuous_supAbsFunctional.measurable)).congr
      hZ_ae
  have hidZ : ∀ n, IdentDistrib (Z n) (Z 0) μ μ := fun n ↦
    ((hidZ_raw n).aemeasurable_fst.identDistrib_mk.symm.trans (hidZ_raw n)).trans
      (hidZ_raw 0).aemeasurable_fst.identDistrib_mk
  let s : ℕ → Set Ω := fun n ↦ Z n ⁻¹' Set.Ici ((n + 1 : ℕ) : ℝ)
  have hsm : ∀ n, MeasurableSet (s n) := fun n ↦ hZ_meas n measurableSet_Ici
  have hindep_s : iIndepSet s μ := (iIndepSet_iff_meas_biInter hsm).2 fun S ↦
    hindepZ.meas_biInter fun i _ ↦ ⟨Set.Ici ((i + 1 : ℕ) : ℝ), measurableSet_Ici, rfl⟩
  have hae_not_limsup : ∀ᵐ ω ∂μ, ω ∉ limsup s atTop := by
    filter_upwards [hdiv_zero, ae_all_iff.mpr hZ_ae] with ω hω hωZ hmem
    exact (mem_limsup_iff_frequently_mem.mp hmem) <|
      (hω.eventually (gt_mem_nhds zero_lt_one)).mono fun n hn ↦ by
        rw [hωZ n, div_lt_one (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))] at hn
        exact not_le.mpr hn
  have hlim0 : μ (limsup s atTop) = 0 := by simpa using ae_iff.mp hae_not_limsup
  have htsum_Z0 : (∑' n : ℕ, μ (Z 0 ⁻¹' Set.Ici ((n + 1 : ℕ) : ℝ))) ≠ ∞ := by
    rw [← tsum_congr fun n ↦ (hidZ n).measure_mem_eq measurableSet_Ici]
    exact fun htop ↦ zero_ne_one (hlim0.symm.trans (measure_limsup_eq_one hsm hindep_s htop))
  let indZ : ℕ → Ω → ℝ≥0∞ :=
    fun n ω ↦ (Z 0 ⁻¹' Set.Ici ((n + 1 : ℕ) : ℝ)).indicator (1 : Ω → ℝ≥0∞) ω
  have hlint_lt : ∫⁻ ω, ENNReal.ofReal (Z 0 ω) ∂μ < ∞ := by
    calc ∫⁻ ω, ENNReal.ofReal (Z 0 ω) ∂μ
        ≤ ∫⁻ ω, ((1 : ℝ≥0∞) + ∑' n : ℕ, indZ n ω) ∂μ := lintegral_mono fun ω ↦
          ofReal_le_one_add_tsum_indicator_Ici (Z 0 ω)
      _ = (∫⁻ _ω, (1 : ℝ≥0∞) ∂μ) + ∑' n : ℕ, ∫⁻ ω, indZ n ω ∂μ := by
          rw [lintegral_add_left measurable_const, lintegral_tsum (f := indZ) fun n ↦
            (measurable_const.indicator (hZ_meas 0 measurableSet_Ici)).aemeasurable]
      _ = 1 + ∑' n : ℕ, μ (Z 0 ⁻¹' Set.Ici ((n + 1 : ℕ) : ℝ)) := by
          simp only [lintegral_const, measure_univ, one_mul, indZ]
          congr 1; exact tsum_congr fun n ↦ lintegral_indicator_one (hZ_meas 0 measurableSet_Ici)
      _ < ∞ := ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, htsum_Z0.lt_top⟩
  have hZ0_nonneg : 0 ≤ᵐ[μ] Z 0 :=
    (hZ_ae 0).mono fun ω hω ↦ hω ▸ supAbsFunctional_nonneg (X 0 ω)
  have hintZ0 : Integrable (Z 0) μ :=
    ⟨(hZ_meas 0).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hZ0_nonneg).mpr hlint_lt⟩
  exact hintZ0.congr (hZ_ae 0).symm

/-- **Exact Characterization of Ranga Rao's Uniform SLLN for i.i.d. Paths in
$\mathcal{D}[0, 1]$**. -/
theorem exists_ae_tendsto_supAbsFunctional_empiricalMeanD01_iff {X : ℕ → Ω → SkorokhodD01}
    (hindep : iIndepFun X μ) (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ) :
    (∃ m : SkorokhodD01, ∀ᵐ ω ∂μ,
      Tendsto (fun n ↦ supAbsFunctional (empiricalMeanD01 X n ω - m)) atTop (𝓝 0)) ↔
    Integrable (fun ω ↦ supAbsFunctional (X 0 ω)) μ :=
  ⟨integrable_supAbsFunctional_of_ae_tendsto_empiricalMeanD01 hindep hident,
    fun hint ↦ ⟨meanD01 (X 0) μ, ae_tendsto_supAbsFunctional_empiricalMeanD01_sub
      (fun _ _ hij ↦ hindep.indepFun hij) hident hint⟩⟩

end ProbabilisticD01
end RangaRaoD01

/-! ### 4. Half-Line `SkorokhodSpace ℝ` and Product $D^2$ Ranga Rao SLLN -/

section HalfLineAndD2

section Defs

variable {Ω : Type*}

/-- Sample empirical mean path $\bar X_n(\omega) = n^{-1} \bullet \sum_{k < n} X_k(\omega)$ in
`SkorokhodSpace ℝ`. -/
@[expose] noncomputable def empiricalMeanPath (X : ℕ → Ω → SkorokhodSpace ℝ) (n : ℕ) (ω : Ω) :
    SkorokhodSpace ℝ := (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, X k ω

private lemma empiricalMeanPath_def (X : ℕ → Ω → SkorokhodSpace ℝ) (n : ℕ) (ω : Ω) :
    empiricalMeanPath X n ω = (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, X k ω := rfl

@[simp, grind =] theorem empiricalMeanPath_apply (X : ℕ → Ω → SkorokhodSpace ℝ) (n : ℕ) (ω : Ω)
    (t : ℝ≥0) : empiricalMeanPath X n ω t = (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, X k ω t := by
  simp [empiricalMeanPath_def]

@[simp] theorem empiricalMeanPath_zero (X : ℕ → Ω → SkorokhodSpace ℝ) (ω : Ω) :
    empiricalMeanPath X 0 ω = 0 := by simp [empiricalMeanPath_def]

@[simp] theorem toSkorokhodD01_empiricalMeanPath (X : ℕ → Ω → SkorokhodSpace ℝ) (n : ℕ) (ω : Ω)
    (T : ℝ≥0) (hT : 0 < T) :
    (empiricalMeanPath X n ω).toSkorokhodD01 T hT =
      empiricalMeanD01 (fun k ω' ↦ (X k ω').toSkorokhodD01 T hT) n ω := by
  ext u; simp [SkorokhodSpace.toSkorokhodD01_apply]

end Defs

section Measurable

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private lemma tendsto_integral_eval_halfLine {l : Filter ℝ≥0} [l.IsCountablyGenerated]
    {X : Ω → SkorokhodSpace ℝ} (hX : AEMeasurable X μ) (T : ℝ≥0)
    (hT : ∀ᶠ s in l, s ≤ T) (hintT : Integrable (fun ω ↦ SkorokhodSpace.supNormAt T (X ω)) μ)
    {g : Ω → ℝ} (hlim : ∀ ω, Tendsto (X ω) l (𝓝 (g ω))) :
    Tendsto (fun s : ℝ≥0 ↦ ∫ ω, X ω s ∂μ) l (𝓝 (∫ ω, g ω ∂μ)) :=
  tendsto_integral_filter_of_dominated_convergence (F := fun s ω ↦ X ω s)
    (fun ω ↦ SkorokhodSpace.supNormAt T (X ω))
    (Eventually.of_forall fun s ↦
      ((SkorokhodSpace.measurable_eval s).comp_aemeasurable hX).aestronglyMeasurable)
    (hT.mono fun _ hs ↦ Eventually.of_forall fun ω ↦ SkorokhodSpace.norm_le_supNormAt hs (X ω))
    hintT (Eventually.of_forall hlim)

/-- Dominated convergence preserves the càdlàg property on $\mathbb{R}_{\ge 0}$. -/
lemma isCadlag_integral_halfLine {X : Ω → SkorokhodSpace ℝ} (hX : AEMeasurable X μ)
    (hint : ∀ T : ℝ≥0, Integrable (fun ω ↦ SkorokhodSpace.supNormAt T (X ω)) μ) :
    IsCadlag (fun t : ℝ≥0 ↦ ∫ ω, X ω t ∂μ) where
  isRightContinuous t := tendsto_integral_eval_halfLine hX (t + 1)
    (Filter.eventually_of_mem (Ioo_mem_nhdsGT (lt_add_one t)) fun _ hs ↦ hs.2.le) (hint (t + 1))
    fun ω ↦ (X ω).isRightContinuous t
  tendsto_nhdsLT t := by
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht
    · exact ⟨0, by rw [show Iio (0 : ℝ≥0) = ∅ by ext s; simp, nhdsWithin_empty]; exact tendsto_bot⟩
    · exact ⟨∫ ω, (X ω).leftLim t ∂μ, tendsto_integral_eval_halfLine hX t
        (Filter.eventually_of_mem self_mem_nhdsWithin fun _ ↦ le_of_lt) (hint t)
        fun ω ↦ (X ω).tendsto_nhdsLT_leftLim ht⟩

/-- Pointwise expectation path $t \mapsto \int_\Omega X(\omega)(t)\,d\mu(\omega)$ in
`SkorokhodSpace ℝ`, totalized to `0` when $X$ is not $\mu$-a.e. measurable or some compact horizon
`supNormAt T ∘ X` is not integrable. -/
noncomputable def meanPath (X : Ω → SkorokhodSpace ℝ) (μ : Measure Ω) : SkorokhodSpace ℝ := by
  classical exact if h : AEMeasurable X μ ∧
      ∀ T : ℝ≥0, Integrable (fun ω ↦ SkorokhodSpace.supNormAt T (X ω)) μ then
    ⟨fun t ↦ ∫ ω, X ω t ∂μ, isCadlag_integral_halfLine h.1 h.2⟩ else 0

private lemma meanPath_def (X : Ω → SkorokhodSpace ℝ) (μ : Measure Ω) :
    meanPath X μ = (by
      classical exact if h : AEMeasurable X μ ∧
          ∀ T : ℝ≥0, Integrable (fun ω ↦ SkorokhodSpace.supNormAt T (X ω)) μ then
        ⟨fun t ↦ ∫ ω, X ω t ∂μ, isCadlag_integral_halfLine h.1 h.2⟩ else 0) := rfl

@[simp, grind =] theorem meanPath_apply {X : Ω → SkorokhodSpace ℝ} (hX : AEMeasurable X μ)
    (hint : ∀ T : ℝ≥0, Integrable (fun ω ↦ SkorokhodSpace.supNormAt T (X ω)) μ) (t : ℝ≥0) :
    meanPath X μ t = ∫ ω, X ω t ∂μ := by
  have h : AEMeasurable X μ ∧
      ∀ T : ℝ≥0, Integrable (fun ω ↦ SkorokhodSpace.supNormAt T (X ω)) μ := ⟨hX, hint⟩
  simp [meanPath_def, h]

/-- Totalization of `meanPath X μ` to `0` when compact-horizon supremum integrability fails. -/
theorem meanPath_of_not_integrable {X : Ω → SkorokhodSpace ℝ}
    (h : ¬ ∀ T : ℝ≥0, Integrable (fun ω ↦ SkorokhodSpace.supNormAt T (X ω)) μ) :
    meanPath X μ = 0 := by simp [meanPath_def, h]

/-- Left limits commute with `meanPath`: `(meanPath X μ).leftLim t = ∫ ω, (X ω).leftLim t ∂μ`. -/
theorem leftLim_meanPath {X : Ω → SkorokhodSpace ℝ} (hX : AEMeasurable X μ)
    (hint : ∀ T : ℝ≥0, Integrable (fun ω ↦ SkorokhodSpace.supNormAt T (X ω)) μ) (t : ℝ≥0) :
    (meanPath X μ).leftLim t = ∫ ω, (X ω).leftLim t ∂μ := by
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht
  · simp [meanPath_apply hX hint]
  · exact (meanPath X μ).leftLim_eq_of_tendsto_nhdsLT ht <|
      (tendsto_integral_eval_halfLine hX t
        (Filter.eventually_of_mem self_mem_nhdsWithin fun _ ↦ le_of_lt) (hint t)
        fun ω ↦ (X ω).tendsto_nhdsLT_leftLim ht).congr fun s ↦ (meanPath_apply hX hint s).symm

/-- Finite-horizon restriction commutes with `meanPath` and `meanD01`. -/
@[simp] theorem toSkorokhodD01_meanPath {X : Ω → SkorokhodSpace ℝ} (hX : AEMeasurable X μ)
    (hint : ∀ S : ℝ≥0, Integrable (fun ω ↦ SkorokhodSpace.supNormAt S (X ω)) μ)
    (T : ℝ≥0) (hT : 0 < T) :
    (meanPath X μ).toSkorokhodD01 T hT = meanD01 (fun ω ↦ (X ω).toSkorokhodD01 T hT) μ := by
  have hXT : AEMeasurable (fun ω ↦ (X ω).toSkorokhodD01 T hT) μ :=
    (SkorokhodSpace.measurable_toSkorokhodD01 T hT).comp_aemeasurable hX
  have hintT : Integrable (fun ω ↦ supAbsFunctional ((X ω).toSkorokhodD01 T hT)) μ := by
    simpa only [supAbsFunctional_toSkorokhodD01] using hint T
  ext u
  rw [SkorokhodSpace.toSkorokhodD01_apply, meanPath_apply hX hint, meanD01_apply hXT hintT]; rfl

/-- Borel measurability of `empiricalMeanPath X n` when `X k` is measurable for all $k < n$. -/
theorem measurable_empiricalMeanPath {X : ℕ → Ω → SkorokhodSpace ℝ} {n : ℕ}
    (hX : ∀ k < n, Measurable (X k)) : Measurable (empiricalMeanPath X n) :=
  measurable_skorokhodSpace_of_eval fun t ↦ by
    simp_rw [empiricalMeanPath_apply]
    exact measurable_const.mul <| Finset.measurable_sum (Finset.range n) fun k hk ↦
      (SkorokhodSpace.measurable_eval t).comp (hX k (Finset.mem_range.mp hk))

/-- Almost-everywhere measurability of `empiricalMeanPath X n`. -/
theorem aemeasurable_empiricalMeanPath {X : ℕ → Ω → SkorokhodSpace ℝ} {n : ℕ}
    (hX : ∀ k < n, AEMeasurable (X k) μ) : AEMeasurable (empiricalMeanPath X n) μ := by
  have havg : Measurable (fun v : Fin n → SkorokhodSpace ℝ ↦
      empiricalMeanPath (fun k w ↦ if hk : k < n then w ⟨k, hk⟩ else 0) n v) :=
    measurable_empiricalMeanPath fun k hk ↦ by
      simpa [hk] using measurable_pi_apply (⟨k, hk⟩ : Fin n)
  refine (havg.comp_aemeasurable (aemeasurable_pi_iff.mpr fun i ↦ hX i.1 i.2)).congr
    (Eventually.of_forall fun _ ↦ by
      ext t; simp only [Function.comp_apply, empiricalMeanPath_apply]
      congr 1; exact Finset.sum_congr rfl fun _ hk ↦ by simp [Finset.mem_range.mp hk])

/-- Compact-horizon a.e. boundedness on a finite measure space implies integrability of
`SkorokhodSpace.supNormAt T (X ·)`. -/
lemma integrable_supNormAt_of_ae_le [IsFiniteMeasure μ] {X : Ω → SkorokhodSpace ℝ}
    (hX : Measurable X)
    (hbdd : ∀ T : ℝ≥0, ∃ C : ℝ, ∀ᵐ ω ∂μ, SkorokhodSpace.supNormAt T (X ω) ≤ C) (T : ℝ≥0) :
    Integrable (fun ω ↦ SkorokhodSpace.supNormAt T (X ω)) μ := by
  rcases hbdd T with ⟨C, hC⟩
  exact Integrable.of_mem_Icc 0 C ((SkorokhodSpace.measurable_supNormAt T).comp hX).aemeasurable
    (hC.mono fun ω hω ↦ ⟨SkorokhodSpace.supNormAt_nonneg T (X ω), hω⟩)

end Measurable

section ProbabilisticHalfLine

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma mem_nhds_of_supNormAt_sub_lt {E : Type*} [SeminormedAddCommGroup E]
    {x : SkorokhodSpace E} {U : Set (SkorokhodSpace E)} (hU : U ∈ 𝓝 x) :
    ∃ T : ℝ≥0, ∃ ε : ℝ, 0 < ε ∧ ∀ y, SkorokhodSpace.supNormAt T (y - x) < ε / 2 → y ∈ U := by
  rcases (SkorokhodSpace.nhds_hasBasis x).mem_iff.mp hU with ⟨⟨T, ε⟩, hε, hbasis⟩
  refine ⟨T, ε, hε, fun y hsup ↦ hbasis ⟨OrderIso.refl ℝ≥0,
    SkorokhodSpace.skorokhodCostAt_lt_iff.mpr ⟨by simpa using hε, ?_⟩⟩⟩
  refine (SkorokhodSpace.distSupAt_le (c := ε / 2) fun t ht ↦ ?_).trans_lt (half_lt_self hε)
  change dist (x t) (y t) ≤ ε / 2
  rw [dist_comm, dist_eq_norm, ← SkorokhodSpace.sub_apply]
  exact (SkorokhodSpace.norm_le_supNormAt ht _).trans hsup.le

section SLLNHalfLine

variable {X : ℕ → Ω → SkorokhodSpace ℝ}
  (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
  (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ)
  (hint : ∀ T : ℝ≥0, Integrable (fun ω ↦ SkorokhodSpace.supNormAt T (X 0 ω)) μ)

include hindep hident hint in
/-- **Ranga Rao's Compact-Uniform Strong Law of Large Numbers on $D([0, \infty), \mathbb{R})$**:
almost surely `supNormAt T (empiricalMeanPath X n ω - meanPath (X 0) μ) → 0` for all $T \ge 0$. -/
theorem ae_tendsto_supNormAt_empiricalMeanPath_sub :
    ∀ᵐ ω ∂μ, ∀ T : ℝ≥0, Tendsto
      (fun n ↦ SkorokhodSpace.supNormAt T (empiricalMeanPath X n ω - meanPath (X 0) μ))
      atTop (𝓝 0) := by
  have hX0 : AEMeasurable (X 0) μ := (hident 0).aemeasurable_fst
  have haeM : ∀ M : ℕ, ∀ᵐ ω ∂μ, Tendsto (fun n ↦
      SkorokhodSpace.supNormAt ((M : ℝ≥0) + 1) (empiricalMeanPath X n ω - meanPath (X 0) μ))
      atTop (𝓝 0) := fun M ↦ by
    let TM : ℝ≥0 := (M : ℝ≥0) + 1
    have hTM : 0 < TM := by positivity
    let hmeas_res := SkorokhodSpace.measurable_toSkorokhodD01 TM hTM
    refine (ae_tendsto_supAbsFunctional_empiricalMeanD01_sub
      (X := fun k ω ↦ (X k ω).toSkorokhodD01 TM hTM)
      (fun _ _ hij ↦ (hindep hij).comp hmeas_res hmeas_res) (fun k ↦ (hident k).comp hmeas_res)
      (by simpa only [supAbsFunctional_toSkorokhodD01] using hint TM)).mono
      fun ω hω ↦ hω.congr fun n ↦ ?_
    rw [← toSkorokhodD01_empiricalMeanPath X n ω TM hTM,
      ← toSkorokhodD01_meanPath hX0 hint TM hTM, ← toSkorokhodD01_sub,
      supAbsFunctional_toSkorokhodD01]
  filter_upwards [ae_all_iff.mpr haeM] with ω hω T
  rcases exists_nat_ge T with ⟨M, hTM⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hω M)
    (fun _ ↦ SkorokhodSpace.supNormAt_nonneg T _)
    fun _ ↦ skorokhodSpace_supNormAt_mono (hTM.trans le_self_add) _

include hindep hident hint in
/-- **Ranga Rao's $J_1$ Strong Law of Large Numbers on $D([0, \infty), \mathbb{R})$**. -/
theorem ae_tendsto_empiricalMeanPath :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ empiricalMeanPath X n ω) atTop (𝓝 (meanPath (X 0) μ)) :=
  (ae_tendsto_supNormAt_empiricalMeanPath_sub hindep hident hint).mono
    fun _ ↦ tendsto_skorokhodSpace_of_supNormAt_sub

include hindep hident hint in
/-- **Compact-Uniform Convergence in Probability of `empiricalMeanPath`** on `SkorokhodSpace ℝ`. -/
theorem tendsto_measureReal_supNormAt_empiricalMeanPath_sub (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ μ.real
      {ω | ε ≤ SkorokhodSpace.supNormAt T (empiricalMeanPath X n ω - meanPath (X 0) μ)})
      atTop (𝓝 0) := by
  let m₀ : SkorokhodSpace ℝ := meanPath (X 0) μ
  have hsub : Measurable (fun x : SkorokhodSpace ℝ ↦ x - m₀) :=
    measurable_skorokhodSpace_of_eval fun t ↦
      (SkorokhodSpace.measurable_eval t).sub measurable_const
  have hinm := tendstoInMeasure_of_tendsto_ae
    (fun _ ↦ (((SkorokhodSpace.measurable_supNormAt T).comp hsub).comp_aemeasurable
      (aemeasurable_empiricalMeanPath fun k _ ↦ (hident k).aemeasurable_fst)).aestronglyMeasurable)
    ((ae_tendsto_supNormAt_empiricalMeanPath_sub hindep hident hint).mono fun _ hω ↦ hω T)
  simpa [Function.comp_def, Measure.real, Real.dist_eq,
    abs_of_nonneg (SkorokhodSpace.supNormAt_nonneg T _)] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (tendstoInMeasure_iff_dist.mp hinm ε hε)

include hindep hident hint in
/-- **Neighborhood Convergence in Probability of `empiricalMeanPath`** in `SkorokhodSpace ℝ`. -/
theorem tendsto_measureReal_notMem_nhds_empiricalMeanPath {U : Set (SkorokhodSpace ℝ)}
    (hU : U ∈ 𝓝 (meanPath (X 0) μ)) :
    Tendsto (fun n ↦ μ.real {ω | empiricalMeanPath X n ω ∉ U}) atTop (𝓝 0) := by
  rcases mem_nhds_of_supNormAt_sub_lt hU with ⟨T, ε, hε, hsub⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_measureReal_supNormAt_empiricalMeanPath_sub hindep hident hint T (half_pos hε))
    (fun _ ↦ measureReal_nonneg) fun _ ↦
    measureReal_mono fun _ hnot ↦ le_of_not_gt fun hlt ↦ hnot (hsub _ hlt)

include hindep hident hint in
/-- **Convergence in Distribution (`TendstoInDistribution`) of `empiricalMeanPath`**. -/
theorem tendstoInDistribution_empiricalMeanPath :
    TendstoInDistribution (empiricalMeanPath X) atTop (fun _ ↦ meanPath (X 0) μ) (fun _ ↦ μ) μ :=
  tendstoInDistribution_of_ae_tendsto
    (fun _ ↦ aemeasurable_empiricalMeanPath fun k _ ↦ (hident k).aemeasurable_fst)
    aemeasurable_const (ae_tendsto_empiricalMeanPath hindep hident hint)

end SLLNHalfLine

/-- Convenience $J_1$ SLLN on `SkorokhodSpace ℝ` under compact-horizon a.e. bounds. -/
theorem ae_tendsto_empiricalMeanPath_of_ae_le {X : ℕ → Ω → SkorokhodSpace ℝ}
    (hX0 : Measurable (X 0)) (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ)
    (hbdd : ∀ T : ℝ≥0, ∃ C : ℝ, ∀ᵐ ω ∂μ, SkorokhodSpace.supNormAt T (X 0 ω) ≤ C) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ empiricalMeanPath X n ω) atTop (𝓝 (meanPath (X 0) μ)) :=
  ae_tendsto_empiricalMeanPath hindep hident (integrable_supNormAt_of_ae_le hX0 hbdd)

section ProductD2

variable {X Y : ℕ → Ω → SkorokhodSpace ℝ}
  (hindepX : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
  (hidentX : ∀ k, IdentDistrib (X k) (X 0) μ μ)
  (hintX : ∀ T : ℝ≥0, Integrable (fun ω ↦ SkorokhodSpace.supNormAt T (X 0 ω)) μ)
  (hindepY : Pairwise fun i j ↦ IndepFun (Y i) (Y j) μ)
  (hidentY : ∀ k, IdentDistrib (Y k) (Y 0) μ μ)
  (hintY : ∀ T : ℝ≥0, Integrable (fun ω ↦ SkorokhodSpace.supNormAt T (Y 0 ω)) μ)

private lemma supNormAt_pair_sub_le (T : ℝ≥0) (x₁ x₂ y₁ y₂ : SkorokhodSpace ℝ) :
    SkorokhodSpace.supNormAt T (x₁.pair y₁ - x₂.pair y₂) ≤
      max (SkorokhodSpace.supNormAt T (x₁ - x₂)) (SkorokhodSpace.supNormAt T (y₁ - y₂)) :=
  SkorokhodSpace.supNormAt_le fun t ht ↦ by
    rw [SkorokhodSpace.sub_apply, SkorokhodSpace.pair_apply, SkorokhodSpace.pair_apply,
      Prod.norm_def]
    exact max_le_max
      (by simpa [SkorokhodSpace.sub_apply] using SkorokhodSpace.norm_le_supNormAt ht (x₁ - x₂))
      (by simpa [SkorokhodSpace.sub_apply] using SkorokhodSpace.norm_le_supNormAt ht (y₁ - y₂))

include hindepX hidentX hintX hindepY hidentY hintY in
/-- **Joint $D([0, \infty), \mathbb{R}^2)$ Almost-Sure Ranga Rao SLLN via
`SkorokhodSpace.pair`**. -/
theorem ae_tendsto_empiricalMeanPath_pair :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ (empiricalMeanPath X n ω).pair (empiricalMeanPath Y n ω))
      atTop (𝓝 ((meanPath (X 0) μ).pair (meanPath (Y 0) μ))) := by
  filter_upwards [ae_tendsto_supNormAt_empiricalMeanPath_sub hindepX hidentX hintX,
    ae_tendsto_supNormAt_empiricalMeanPath_sub hindepY hidentY hintY] with ω hx hy
  exact tendsto_skorokhodSpace_of_supNormAt_sub fun T ↦
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using (hx T).max (hy T))
      (fun _ ↦ SkorokhodSpace.supNormAt_nonneg T _) fun _ ↦ supNormAt_pair_sub_le T _ _ _ _

include hindepX hidentX hintX hindepY hidentY hintY in
/-- **Joint $D([0, \infty), \mathbb{R}^2)$ Neighborhood Convergence in Probability via
`SkorokhodSpace.pair`**. -/
theorem tendsto_measureReal_notMem_nhds_empiricalMeanPath_pair
    {U : Set (SkorokhodSpace (ℝ × ℝ))}
    (hU : U ∈ 𝓝 ((meanPath (X 0) μ).pair (meanPath (Y 0) μ))) :
    Tendsto (fun n ↦ μ.real {ω | (empiricalMeanPath X n ω).pair (empiricalMeanPath Y n ω) ∉ U})
      atTop (𝓝 0) := by
  rcases mem_nhds_of_supNormAt_sub_lt hU with ⟨T, ε, hε, hsub⟩
  have h1 := tendsto_measureReal_supNormAt_empiricalMeanPath_sub
    hindepX hidentX hintX T (half_pos hε)
  have h2 := tendsto_measureReal_supNormAt_empiricalMeanPath_sub
    hindepY hidentY hintY T (half_pos hε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using h1.add h2) (fun _ ↦ measureReal_nonneg) fun n ↦
    (measureReal_mono ?_).trans (measureReal_union_le _ _)
  exact fun ω hnot ↦
    if hx : ε / 2 ≤ SkorokhodSpace.supNormAt T (empiricalMeanPath X n ω - meanPath (X 0) μ) then
      Or.inl hx
    else Or.inr (show ε / 2 ≤ _ from le_of_not_gt fun hy ↦ hnot (hsub _
      ((supNormAt_pair_sub_le T _ _ _ _).trans_lt (max_lt (not_le.mp hx) hy))))

include hindepX hidentX hintX hindepY hidentY hintY in
/-- **Product $D^2$ Almost-Sure Ranga Rao SLLN** in `SkorokhodSpace ℝ × SkorokhodSpace ℝ`. -/
theorem ae_tendsto_empiricalMeanPath_prod :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ (empiricalMeanPath X n ω, empiricalMeanPath Y n ω))
      atTop (𝓝 (meanPath (X 0) μ, meanPath (Y 0) μ)) := by
  filter_upwards [ae_tendsto_empiricalMeanPath hindepX hidentX hintX,
    ae_tendsto_empiricalMeanPath hindepY hidentY hintY] with _ hx hy using hx.prodMk_nhds hy

include hindepX hidentX hintX hindepY hidentY hintY in
/-- **Product $D^2$ Neighborhood Convergence in Probability** in
`SkorokhodSpace ℝ × SkorokhodSpace ℝ`. -/
theorem tendsto_measureReal_notMem_nhds_empiricalMeanPath_prod
    {U : Set (SkorokhodSpace ℝ × SkorokhodSpace ℝ)}
    (hU : U ∈ 𝓝 (meanPath (X 0) μ, meanPath (Y 0) μ)) :
    Tendsto (fun n ↦ μ.real {ω | (empiricalMeanPath X n ω, empiricalMeanPath Y n ω) ∉ U})
      atTop (𝓝 0) := by
  let unpair : SkorokhodSpace (ℝ × ℝ) → SkorokhodSpace ℝ × SkorokhodSpace ℝ :=
    fun z ↦ (z.map Prod.fst continuous_fst, z.map Prod.snd continuous_snd)
  have hcont : Continuous unpair :=
    (SkorokhodSpace.continuous_map Prod.fst continuous_fst).prodMk
      (SkorokhodSpace.continuous_map Prod.snd continuous_snd)
  have hpair : ∀ a b : SkorokhodSpace ℝ, unpair (a.pair b) = (a, b) := fun _ _ ↦ by ext <;> rfl
  exact tendsto_measureReal_notMem_nhds_empiricalMeanPath_pair hindepX hidentX hintX
    hindepY hidentY hintY (hcont.continuousAt.preimage_mem_nhds (by rwa [hpair]))

end ProductD2
end ProbabilisticHalfLine
end HalfLineAndD2

/-! ### 5. Non-Degenerate Jump+Drift Witness and Heavy-Tailed Sharpness Counterexample -/

section Witnesses

private noncomputable def jumpHalfD01 : SkorokhodD01 :=
  ⟨fun u : I ↦ if (1 / 2 : ℝ) ≤ u.1 then (1 : ℝ) else 0, isCadlagOnIcc_indicator_Ici_half⟩

private noncomputable def jumpDriftBasePath : SkorokhodSpace ℝ :=
  SkorokhodSpace.ofContinuous ⟨fun t : ℝ≥0 ↦ (t : ℝ), NNReal.continuous_coe⟩ +
    jumpHalfD01.toSkorokhodSpace 1 zero_lt_one

/-- **Non-Degenerate Jump-Plus-Drift Witness for Ranga Rao's SLLN**: on
$(\mathbb{N} \to \mathbb{R}, \bigotimes_{\mathbb{N}} \mathrm{Exp}(1))$, the i.i.d. random paths
$X_k(\omega) = \omega_k \bullet g_0$ (for `g₀ = jumpDriftBasePath`) are genuinely non-degenerate,
have both positive continuous drift and a fixed-time jump discontinuity at $t = 1/2$, and satisfy
Ranga Rao's uniform and $J_1$ SLLNs on both `SkorokhodSpace ℝ` and `SkorokhodD01`. -/
theorem exists_nondegenerate_jump_drift_rangaRao :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℕ → Ω → SkorokhodSpace ℝ),
      (∀ k, Measurable (X k)) ∧ iIndepFun X P ∧ (∀ k, IdentDistrib (X k) (X 0) P P) ∧
      (∀ T : ℝ≥0, Integrable (fun ω ↦ SkorokhodSpace.supNormAt T (X 0 ω)) P) ∧
      (¬ ∃ g : SkorokhodSpace ℝ, X 0 =ᵐ[P] fun _ ↦ g) ∧
      meanPath (X 0) P (1 / 4) = 1 / 4 ∧
      ¬ Continuous (meanPath (X 0) P) ∧
      ¬ Continuous (meanD01 (fun ω ↦ (X 0 ω).toSkorokhodD01 1 zero_lt_one) P) ∧
      (∀ᵐ ω ∂P, ∀ T : ℝ≥0, Tendsto
        (fun n ↦ SkorokhodSpace.supNormAt T (empiricalMeanPath X n ω - meanPath (X 0) P))
        atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n ↦ empiricalMeanPath X n ω) atTop (𝓝 (meanPath (X 0) P))) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n ↦ supAbsFunctional
        (empiricalMeanD01 (fun k ω' ↦ (X k ω').toSkorokhodD01 1 zero_lt_one) n ω -
          meanD01 (fun ω' ↦ (X 0 ω').toSkorokhodD01 1 zero_lt_one) P)) atTop (𝓝 0)) := by
  let Q : Measure ℝ := expMeasure 1
  have _ : IsProbabilityMeasure Q := isProbabilityMeasure_expMeasure zero_lt_one
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ Q
  let φ : ℝ → SkorokhodSpace ℝ := fun a ↦ a • jumpDriftBasePath
  have hφ_meas : Measurable φ :=
    measurable_skorokhodSpace_of_eval fun _ ↦ measurable_id.mul measurable_const
  let X : ℕ → (ℕ → ℝ) → SkorokhodSpace ℝ := fun k ω ↦ φ (ω k)
  have hX_meas : ∀ k, Measurable (X k) := fun k ↦ hφ_meas.comp (measurable_pi_apply k)
  have hindepX : iIndepFun X P :=
    (TauCeti.Probability.iIndepFun_eval_infinitePi _).comp (fun _ ↦ φ) (fun _ ↦ hφ_meas)
  have hidentX : ∀ k, IdentDistrib (X k) (X 0) P P :=
    fun k ↦ (Q.identDistrib_eval_infinitePi k 0).comp hφ_meas
  have hmp0 : MeasurePreserving (fun ω : ℕ → ℝ ↦ ω 0) P Q :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Q) 0
  have hint0 : Integrable (fun ω : ℕ → ℝ ↦ ω 0) P :=
    (hmp0.integrable_comp measurable_id.aestronglyMeasurable).mpr
      ((TauCeti.Probability.memLp_id_expMeasure zero_lt_one).integrable one_le_two)
  have hmean0 : ∫ ω : ℕ → ℝ, ω 0 ∂P = 1 := by
    have h1 := integral_map (measurable_pi_apply 0).aemeasurable
      measurable_id.aestronglyMeasurable (μ := P)
    rw [hmp0.map_eq] at h1
    simpa [Q] using h1.symm.trans (TauCeti.Probability.integral_id_expMeasure zero_lt_one)
  have hint_sup : ∀ T : ℝ≥0, Integrable (fun ω ↦ SkorokhodSpace.supNormAt T (X 0 ω)) P :=
    fun T ↦ (hint0.norm.mul_const (SkorokhodSpace.supNormAt T jumpDriftBasePath)).mono'
      ((SkorokhodSpace.measurable_supNormAt T).comp (hX_meas 0)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (SkorokhodSpace.supNormAt_nonneg T _)]
        refine SkorokhodSpace.supNormAt_le fun t ht ↦ ?_
        change ‖ω 0 * jumpDriftBasePath t‖ ≤ ‖ω 0‖ * SkorokhodSpace.supNormAt T jumpDriftBasePath
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (SkorokhodSpace.norm_le_supNormAt ht _) (norm_nonneg _))
  have hmean_eq : meanPath (X 0) P = jumpDriftBasePath := by
    ext t; rw [meanPath_apply (hX_meas 0).aemeasurable hint_sup]
    change ∫ ω : ℕ → ℝ, ω 0 * jumpDriftBasePath t ∂P = jumpDriftBasePath t
    rw [integral_mul_const, hmean0, one_mul]
  have hbase1 : jumpDriftBasePath 1 = 2 := by
    simp [jumpDriftBasePath, SkorokhodD01.toSkorokhodSpace_apply, jumpHalfD01, Set.projIcc]
    norm_num
  have hnonconst : ¬ ∃ g : SkorokhodSpace ℝ, X 0 =ᵐ[P] fun _ ↦ g := by
    rintro ⟨g, hg⟩
    have heval : (fun ω : ℕ → ℝ ↦ ω 0) =ᵐ[P] fun _ ↦ g 1 / 2 := hg.mono fun ω hω ↦ by
      have h1 := congrArg (fun p : SkorokhodSpace ℝ ↦ p 1) hω
      change ω 0 * jumpDriftBasePath 1 = g 1 at h1
      dsimp only; rw [hbase1] at h1; linarith
    have hdirac : Q = Measure.dirac (g 1 / 2) := by
      rw [← hmp0.map_eq, Measure.map_congr heval, Measure.map_const, measure_univ, one_smul]
    have h1 : (expMeasure 1) {g 1 / 2} = 1 := by change Q {g 1 / 2} = 1; rw [hdirac]; simp
    exact one_ne_zero (h1.symm.trans (measure_singleton _))
  have hres_eq : jumpDriftBasePath.toSkorokhodD01 1 zero_lt_one =
      SkorokhodD01.ofContinuous ⟨fun u : I ↦ u.1, continuous_subtype_val⟩ + jumpHalfD01 := by
    rw [jumpDriftBasePath, toSkorokhodD01_add,
      SkorokhodSpace.toSkorokhodD01_toSkorokhodSpace]
    congr 1; ext u; simp [SkorokhodSpace.toSkorokhodD01_apply, Real.coe_toNNReal _ u.2.1]
  have hnot_cont_D01 : ¬ Continuous (meanD01 (fun ω ↦ (X 0 ω).toSkorokhodD01 1 zero_lt_one) P) := by
    rw [← toSkorokhodD01_meanPath (hX_meas 0).aemeasurable hint_sup 1 zero_lt_one, hmean_eq,
      hres_eq]
    intro hcont
    have hcont_jump : Continuous jumpHalfD01 :=
      (hcont.sub (continuous_subtype_val : Continuous fun u : I ↦ u.1)).congr fun _ ↦ by simp
    let u0 : I := ⟨1 / 2, by norm_num, by norm_num⟩
    have hlim := jumpHalfD01.leftLim_eq_apply_of_continuousAt (hcont_jump.continuousAt (x := u0))
    have hlhs : jumpHalfD01.leftLim u0 = 0 := by
      refine jumpHalfD01.leftLim_eq_of_tendsto_nhdsLT
        (by rw [← Subtype.coe_lt_coe]; norm_num [u0]) (tendsto_const_nhds.congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with v hv
      have hv_lt : v.1 < 1 / 2 := hv
      exact (ite_eq_right_iff.mpr fun hle ↦ (not_le.mpr hv_lt hle).elim).symm
    have hrhs : jumpHalfD01 u0 = 1 := by
      change (if (1 / 2 : ℝ) ≤ 1 / 2 then _ else _) = _; norm_num
    linarith
  have hnot_cont_path : ¬ Continuous (meanPath (X 0) P) := by
    rw [hmean_eq]; intro hcont; apply hnot_cont_D01
    rw [← toSkorokhodD01_meanPath (hX_meas 0).aemeasurable hint_sup 1 zero_lt_one, hmean_eq]
    change Continuous (fun u : I ↦ jumpDriftBasePath (Real.toNNReal (u.1 * (1 : ℝ))))
    exact hcont.comp (continuous_real_toNNReal.comp (continuous_subtype_val.mul continuous_const))
  have hpairX : Pairwise fun i j ↦ IndepFun (X i) (X j) P := fun _ _ hij ↦ hindepX.indepFun hij
  have hmeas_res := SkorokhodSpace.measurable_toSkorokhodD01 1 zero_lt_one
  refine ⟨ℕ → ℝ, inferInstance, P, inferInstance, X, hX_meas, hindepX, hidentX, hint_sup,
    hnonconst, ?_, hnot_cont_path, hnot_cont_D01,
    ae_tendsto_supNormAt_empiricalMeanPath_sub hpairX hidentX hint_sup,
    ae_tendsto_empiricalMeanPath hpairX hidentX hint_sup,
    ae_tendsto_supAbsFunctional_empiricalMeanD01_sub
      (fun _ _ hij ↦ (hpairX hij).comp hmeas_res hmeas_res) (fun k ↦ (hidentX k).comp hmeas_res)
      (by simpa only [supAbsFunctional_toSkorokhodD01] using hint_sup 1)⟩
  rw [hmean_eq]
  simp [jumpDriftBasePath, SkorokhodD01.toSkorokhodSpace_apply, jumpHalfD01, Set.projIcc]; norm_num

/-- **Heavy-Tailed Sharpness Counterexample Refuting Ranga Rao's SLLN**: on
$(\mathbb{N} \to \mathbb{R}, \bigotimes_{\mathbb{N}} \mathrm{Pareto}(1, 1))$, the i.i.d. paths
$X_k(\omega) := \mathrm{const}(\omega_k) \in \mathcal{D}[0, 1]$ have non-integrable uniform norm
and satisfy that almost surely `empiricalMeanD01 X n ω` has no limit in `SkorokhodD01`. -/
theorem exists_heavy_tailed_not_tendsto_empiricalMeanD01 :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℕ → Ω → SkorokhodD01),
      (∀ k, Measurable (X k)) ∧ iIndepFun X P ∧ (∀ k, IdentDistrib (X k) (X 0) P P) ∧
      ¬ Integrable (fun ω ↦ supAbsFunctional (X 0 ω)) P ∧
      (∀ m : SkorokhodD01, ¬ (∀ᵐ ω ∂P,
        Tendsto (fun n ↦ supAbsFunctional (empiricalMeanD01 X n ω - m)) atTop (𝓝 0))) ∧
      (∀ᵐ ω ∂P, ∀ m : SkorokhodD01, ¬ Tendsto (fun n ↦ empiricalMeanD01 X n ω) atTop (𝓝 m)) := by
  let Q : Measure ℝ := paretoMeasure 1 1
  have _ : IsProbabilityMeasure Q := isProbabilityMeasure_paretoMeasure zero_lt_one zero_lt_one
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ Q
  have hconst_meas : Measurable SkorokhodD01.const :=
    SkorokhodD01.measurable_of_eval fun _ ↦ measurable_id
  let X : ℕ → (ℕ → ℝ) → SkorokhodD01 := fun k ω ↦ SkorokhodD01.const (ω k)
  have hX_meas : ∀ k, Measurable (X k) := fun k ↦ hconst_meas.comp (measurable_pi_apply k)
  have hindep_coord : iIndepFun (fun k (ω : ℕ → ℝ) ↦ ω k) P :=
    TauCeti.Probability.iIndepFun_eval_infinitePi _
  have hindepX : iIndepFun X P :=
    hindep_coord.comp (fun _ ↦ SkorokhodD01.const) (fun _ ↦ hconst_meas)
  have hident_coord : ∀ k, IdentDistrib (fun ω : ℕ → ℝ ↦ ω k) (fun ω : ℕ → ℝ ↦ ω 0) P P :=
    fun k ↦ Q.identDistrib_eval_infinitePi k 0
  have hidentX : ∀ k, IdentDistrib (X k) (X 0) P P := fun k ↦ (hident_coord k).comp hconst_meas
  have hmp0 : MeasurePreserving (fun ω : ℕ → ℝ ↦ ω 0) P Q :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Q) 0
  have hpos0 : 0 ≤ᵐ[P] fun ω : ℕ → ℝ ↦ ω 0 :=
    (hmp0.quasiMeasurePreserving.ae (TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 1)).mono
      fun _ h ↦ zero_le_one.trans h
  have hnot_int0 : ¬ Integrable (fun ω : ℕ → ℝ ↦ ω 0) P := fun hint ↦
    TauCeti.Probability.not_integrable_id_paretoMeasure zero_lt_one zero_lt_one le_rfl
      ((hmp0.integrable_comp measurable_id.aestronglyMeasurable).mp hint)
  have hnot_int_sup : ¬ Integrable (fun ω ↦ supAbsFunctional (X 0 ω)) P := fun hint ↦
    hnot_int0 (hint.congr (hpos0.mono fun ω hω ↦ by simp [X, abs_of_nonneg hω]))
  have hlint_top : ∫⁻ ω : ℕ → ℝ, ENNReal.ofReal (ω 0) ∂P = ⊤ := by
    by_contra hne
    exact hnot_int0 ⟨(measurable_pi_apply 0).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hpos0).mpr (lt_top_iff_ne_top.mpr hne)⟩
  have hneg : ∫⁻ ω : ℕ → ℝ, ENNReal.ofReal (-(ω 0)) ∂P ≠ ⊤ := by
    rw [lintegral_eq_zero_of_ae_eq_zero
      (hpos0.mono fun _ hω ↦ ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hω))]
    exact ENNReal.zero_ne_top
  have hdiv := TauCeti.Probability.strong_law_ae_real_of_lintegral_eq_top
    (fun k (ω : ℕ → ℝ) ↦ ω k) (fun _ _ hij ↦ hindep_coord.indepFun hij) hident_coord
    hneg hlint_top
  refine ⟨ℕ → ℝ, inferInstance, P, inferInstance, X, hX_meas, hindepX, hidentX, hnot_int_sup,
    fun m hm ↦ hnot_int_sup
      (integrable_supAbsFunctional_of_ae_tendsto_empiricalMeanD01 hindepX hidentX ⟨m, hm⟩),
    hdiv.mono fun _ hω m hm ↦ not_tendsto_nhds_of_tendsto_atTop hω (m 1) ?_⟩
  simpa [X, Function.comp_def, div_eq_inv_mul] using
    continuous_eval_one.continuousAt.tendsto.comp hm

end Witnesses
end PaperLib.FunctionalLimit
