module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import TauCeti.Probability.Distributions.Gumbel.Basic

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Order.Filter.Curry
import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Log-Shifted Scaled Gumbel Mixture Laws and Helly–Prokhorov–Laplace Convergence

Given a positive slope `c > 0` and a Borel probability measure `μ` on `ℝ` concentrated on
`Set.Ioi 0`, the **log-shifted scaled Gumbel mixture law**
`ProbabilityTheory.shiftedScaledGumbelLaw c μ` is the distribution of `(W + Real.log X) / c` where
`W` has the standard Gumbel law `TauCeti.Probability.gumbelMeasure 0 1` and `X` has law `μ`
independently of `W`. Its cumulative distribution function is the Laplace transform of `μ`
evaluated at `Real.exp (-c * z)`:
`cdf (shiftedScaledGumbelLaw c μ) z = ∫ x, Real.exp (-x * Real.exp (-c * z)) ∂μ`.

This module develops:
1. **Mixture law construction and `HasLaw` transport**: totalized definition
   `ProbabilityTheory.shiftedScaledGumbelLaw`, probability-measure normalization for `0 < c`, and
   `ProbabilityTheory.hasLaw_shiftedScaledGumbelLaw` for independent pairs `(W, X)`.
2. **Exact Laplace-transform CDF formula**: `ProbabilityTheory.cdf_shiftedScaledGumbelLaw` for any
   probability measure `μ` concentrated on `(0, ∞)`, plus specialization to Dirac point masses
   `Measure.dirac x₀` (`x₀ > 0`), recovering scaled Gumbel laws.
3. **Helly–Prokhorov–Laplace limit theorem along arbitrary filters**:
   `ProbabilityTheory.exists_shiftedScaledGumbelLaw_tendsto_of_tight_laplace` proves that if a
   tight family of real random variables `{Z_i}` along a `[NeBot]` filter `l` has sublevel
   probabilities `(P i).real {ω | Z i ω ≤ z}` asymptotically approximated along an iterated filter
   `m.curry l` (`[m.NeBot]`) by Laplace transforms `∫ ω, Real.exp (-X k ω * Real.exp (-c * z)) ∂Q k`
   of nonnegative random variables `X_k ≥ 0`, then compactifying `[0, ∞)` into `ℝ≥0∞` yields a
   limiting Borel probability measure `μ_⋆` concentrated on `Set.Ioi 0` (no atoms at `0` or `∞`)
   such that `(P i).real {ω | Z i ω ≤ z} → cdf (shiftedScaledGumbelLaw c μ_⋆) z` for all `z : ℝ`.

## Main declarations

* `ProbabilityTheory.shiftedScaledGumbelLaw`: pushforward of `(gumbelMeasure 0 1).prod μ` under
  `p ↦ (p.1 + Real.log p.2) / c` for `0 < c` (`0` for `c ≤ 0`).
* `ProbabilityTheory.isProbabilityMeasure_shiftedScaledGumbelLaw`,
  `ProbabilityTheory.hasLaw_shiftedScaledGumbelLaw`: normalization and random-variable law.
* `ProbabilityTheory.cdf_shiftedScaledGumbelLaw`,
  `ProbabilityTheory.cdf_shiftedScaledGumbelLaw_dirac`: Laplace-transform CDF identity and Dirac
  specialization.
* `ProbabilityTheory.exists_shiftedScaledGumbelLaw_tendsto_of_tight_laplace`: Helly–Prokhorov–
  Laplace limit theorem for tight families approximated by nonnegative random Laplace transforms.
-/

public section

noncomputable section

open BoundedContinuousFunction Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Log-Shifted Scaled Gumbel Mixture Law and Laplace CDF -/

section MixtureLaw

/-- Log-shifted scaled Gumbel mixture law on `ℝ` with slope parameter `c` and mixing measure `μ`:
for `0 < c`, the pushforward of `(TauCeti.Probability.gumbelMeasure 0 1).prod μ` under
`p ↦ (p.1 + Real.log p.2) / c`; for `c ≤ 0`, the zero measure. -/
def shiftedScaledGumbelLaw (c : ℝ) (μ : Measure ℝ) : Measure ℝ :=
  if 0 < c then
    ((TauCeti.Probability.gumbelMeasure 0 1).prod μ).map (fun p : ℝ × ℝ ↦ (p.1 + Real.log p.2) / c)
  else 0

/-- Definitional unfolding of `ProbabilityTheory.shiftedScaledGumbelLaw`. -/
theorem shiftedScaledGumbelLaw_def (c : ℝ) (μ : Measure ℝ) :
    shiftedScaledGumbelLaw c μ =
      if 0 < c then
        ((TauCeti.Probability.gumbelMeasure 0 1).prod μ).map
          (fun p : ℝ × ℝ ↦ (p.1 + Real.log p.2) / c)
      else 0 := by
  rfl

/-- Positive-slope unfolding of `shiftedScaledGumbelLaw`. -/
theorem shiftedScaledGumbelLaw_of_pos {c : ℝ} (hc : 0 < c) (μ : Measure ℝ) :
    shiftedScaledGumbelLaw c μ =
      ((TauCeti.Probability.gumbelMeasure 0 1).prod μ).map
        (fun p : ℝ × ℝ ↦ (p.1 + Real.log p.2) / c) := by
  rw [shiftedScaledGumbelLaw_def, ite_eq_left hc]

/-- Nonpositive-slope totalization of `shiftedScaledGumbelLaw`. -/
@[simp]
theorem shiftedScaledGumbelLaw_of_nonpos {c : ℝ} (hc : c ≤ 0) (μ : Measure ℝ) :
    shiftedScaledGumbelLaw c μ = 0 := by
  rw [shiftedScaledGumbelLaw_def, ite_eq_right (not_lt.mpr hc)]

/-- For `0 < c` and a probability measure `μ` on `ℝ`, `shiftedScaledGumbelLaw c μ` is a probability
measure. -/
theorem isProbabilityMeasure_shiftedScaledGumbelLaw {c : ℝ} (hc : 0 < c) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (shiftedScaledGumbelLaw c μ) := by
  rw [shiftedScaledGumbelLaw_of_pos hc]
  have : IsProbabilityMeasure (TauCeti.Probability.gumbelMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_gumbelMeasure one_pos 0
  have hmeas : Measurable (fun p : ℝ × ℝ ↦ (p.1 + Real.log p.2) / c) :=
    (measurable_fst.add (Real.measurable_log.comp measurable_snd)).div_const c
  exact (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance

/-- Random-variable representation: if `W` has standard Gumbel law `gumbelMeasure 0 1`, `X` has law
`μ`, and `W` and `X` are independent under `P`, then `(W + Real.log X) / c` has law
`shiftedScaledGumbelLaw c μ` for `0 < c`. -/
theorem hasLaw_shiftedScaledGumbelLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {c : ℝ} (hc : 0 < c) {W X : Ω → ℝ} {μ : Measure ℝ}
    (hW : HasLaw W (TauCeti.Probability.gumbelMeasure 0 1) P) (hX : HasLaw X μ P)
    (hWX : IndepFun W X P) :
    HasLaw (fun ω ↦ (W ω + Real.log (X ω)) / c) (shiftedScaledGumbelLaw c μ) P := by
  rw [shiftedScaledGumbelLaw_of_pos hc]
  have hmeas : Measurable (fun p : ℝ × ℝ ↦ (p.1 + Real.log p.2) / c) :=
    (measurable_fst.add (Real.measurable_log.comp measurable_snd)).div_const c
  exact (hasLaw_map hmeas.aemeasurable).fun_comp (hWX.hasLaw_prod hW hX)

/-- **Laplace-transform CDF formula**: for `0 < c` and any probability measure `μ` concentrated on
`Set.Ioi 0` (`μ (Set.Ioi 0)ᶜ = 0`), the cumulative distribution function of
`shiftedScaledGumbelLaw c μ` at `z : ℝ` equals `∫ x, Real.exp (-x * Real.exp (-c * z)) ∂μ`. -/
theorem cdf_shiftedScaledGumbelLaw {c : ℝ} (hc : 0 < c) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : μ (Set.Ioi 0)ᶜ = 0) (z : ℝ) :
    cdf (shiftedScaledGumbelLaw c μ) z = ∫ x, Real.exp (-x * Real.exp (-c * z)) ∂μ := by
  have hg₀ : IsProbabilityMeasure (TauCeti.Probability.gumbelMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_gumbelMeasure one_pos 0
  have hprob : IsProbabilityMeasure (shiftedScaledGumbelLaw c μ) :=
    isProbabilityMeasure_shiftedScaledGumbelLaw hc μ
  have hφ : Measurable (fun p : ℝ × ℝ ↦ (p.1 + Real.log p.2) / c) :=
    (measurable_fst.add (Real.measurable_log.comp measurable_snd)).div_const c
  have hmeas_set : MeasurableSet {p : ℝ × ℝ | (p.1 + Real.log p.2) / c ≤ z} :=
    measurableSet_le hφ measurable_const
  have hmass : shiftedScaledGumbelLaw c μ (Set.Iic z) =
      ∫⁻ x, (TauCeti.Probability.gumbelMeasure 0 1) {w : ℝ | (w + Real.log x) / c ≤ z} ∂μ := by
    rw [shiftedScaledGumbelLaw_of_pos hc, Measure.map_apply hφ measurableSet_Iic]
    exact Measure.prod_apply_symm (μ := TauCeti.Probability.gumbelMeasure 0 1) (ν := μ) hmeas_set
  have hae_pos : ∀ᵐ x ∂μ, 0 < x := ae_iff.mpr hμ
  have hslice : ∀ᵐ x ∂μ,
      (TauCeti.Probability.gumbelMeasure 0 1) {w : ℝ | (w + Real.log x) / c ≤ z} =
        ENNReal.ofReal (Real.exp (-x * Real.exp (-c * z))) := by
    refine hae_pos.mono fun x hx ↦ ?_
    have hset : {w : ℝ | (w + Real.log x) / c ≤ z} = Set.Iic (c * z - Real.log x) := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_Iic, div_le_iff₀ hc]
      constructor <;> intro hw <;> linarith
    rw [hset, TauCeti.Probability.gumbelMeasure_Iic one_pos 0 (c * z - Real.log x)]
    congr 2
    have hexp : -((c * z - Real.log x - 0) / 1) = Real.log x + (-c * z) := by ring
    rw [hexp, Real.exp_add, Real.exp_log hx]
    ring
  have hint : Integrable (fun x : ℝ ↦ Real.exp (-x * Real.exp (-c * z))) μ := by
    refine (integrable_const (1 : ℝ)).mono' ?_ ?_
    · exact (Real.continuous_exp.comp
        (continuous_id.neg.mul continuous_const)).aestronglyMeasurable
    · refine hae_pos.mono fun x hx ↦ ?_
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx.le) (Real.exp_pos _).le)
  have hlin : shiftedScaledGumbelLaw c μ (Set.Iic z) =
      ENNReal.ofReal (∫ x, Real.exp (-x * Real.exp (-c * z)) ∂μ) := by
    rw [hmass, lintegral_congr_ae hslice,
      ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun _ ↦
        Real.exp_nonneg _)]
  have hnn_int : 0 ≤ ∫ x, Real.exp (-x * Real.exp (-c * z)) ∂μ :=
    integral_nonneg fun _ ↦ Real.exp_nonneg _
  rw [cdf_eq_real, measureReal_def, hlin, ENNReal.toReal_ofReal hnn_int]

/-- Concrete witness for a positive point mass `μ = Measure.dirac x₀` (`0 < x₀`, `0 < c`):
`cdf (shiftedScaledGumbelLaw c (Measure.dirac x₀)) z = Real.exp (-x₀ * Real.exp (-c * z))`,
which agrees with `cdf (gumbelMeasure (Real.log x₀ / c) (1 / c)) z`. -/
theorem cdf_shiftedScaledGumbelLaw_dirac {c x₀ : ℝ} (hc : 0 < c) (hx₀ : 0 < x₀) (z : ℝ) :
    cdf (shiftedScaledGumbelLaw c (Measure.dirac x₀)) z =
      Real.exp (-x₀ * Real.exp (-c * z)) ∧
      cdf (shiftedScaledGumbelLaw c (Measure.dirac x₀)) z =
        cdf (TauCeti.Probability.gumbelMeasure (Real.log x₀ / c) (1 / c)) z := by
  have hsupp : (Measure.dirac x₀) (Set.Ioi (0 : ℝ))ᶜ = 0 := by
    rw [Measure.dirac_apply' _ measurableSet_Ioi.compl]
    simp [hx₀]
  have hcdf := cdf_shiftedScaledGumbelLaw hc hsupp z
  rw [integral_dirac] at hcdf
  refine ⟨hcdf, hcdf.trans ?_⟩
  rw [TauCeti.Probability.cdf_gumbelMeasure_eq (one_div_pos.mpr hc)]
  congr 1
  have hrew : -((z - Real.log x₀ / c) / (1 / c)) = Real.log x₀ + (-c * z) := by
    field_simp [hc.ne']
    ring
  rw [hrew, Real.exp_add, Real.exp_log hx₀]
  ring

end MixtureLaw

/-! ### 2. Helly–Prokhorov–Laplace Limit Theorem via Compactification on `ℝ≥0∞` -/

section HellyProkhorovLaplace

/-- If `l` and `m` are `NeBot` filters, then the curried filter `l.curry m` is `NeBot`. -/
theorem curry_neBot_of_neBot {α β : Type*} {l : Filter α} {m : Filter β}
    [hl : l.NeBot] [hm : m.NeBot] : (l.curry m).NeBot := by
  refine ⟨fun hbot ↦ ?_⟩
  have hemp : (∅ : Set (α × β)) ∈ l.curry m := hbot ▸ Filter.mem_bot
  rw [Filter.mem_curry_iff] at hemp
  obtain ⟨a, ha⟩ := hl.nonempty_of_mem hemp
  obtain ⟨b, hb⟩ := hm.nonempty_of_mem ha
  exact hb

/-- Auxiliary bounded continuous Laplace test function on `ℝ≥0∞` for rate `lam > 0`:
`x ↦ 0` at `⊤` and `x ↦ Real.exp (-x.toReal * lam)` on `[0, ∞)`. -/
private def ennrealLaplaceFun (lam : ℝ) (x : ℝ≥0∞) : ℝ :=
  if x = ⊤ then 0 else Real.exp (-x.toReal * lam)

private lemma ennrealLaplaceFun_nonneg (lam : ℝ) (x : ℝ≥0∞) :
    0 ≤ ennrealLaplaceFun lam x := by
  unfold ennrealLaplaceFun
  split_ifs
  · exact le_rfl
  · exact Real.exp_nonneg _

private lemma ennrealLaplaceFun_le_one {lam : ℝ} (hlam : 0 < lam) (x : ℝ≥0∞) :
    ennrealLaplaceFun lam x ≤ 1 := by
  unfold ennrealLaplaceFun
  split_ifs
  · exact zero_le_one
  · exact Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ENNReal.toReal_nonneg) hlam.le)

private lemma continuous_ennrealLaplaceFun {lam : ℝ} (hlam : 0 < lam) :
    Continuous (ennrealLaplaceFun lam) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  by_cases hx : x = ⊤
  · subst hx
    rw [ContinuousAt, ennrealLaplaceFun, ite_eq_left rfl, Metric.tendsto_nhds]
    intro ε hε
    let η : ℝ := min (ε / 2) (1 / 2)
    have hη_pos : 0 < η := lt_min (half_pos hε) (by norm_num)
    let B : ℝ := max 0 (-Real.log η / lam)
    have hB_nn : 0 ≤ B := le_max_left _ _
    have hmem : Set.Ioi (ENNReal.ofReal B) ∈ 𝓝 (⊤ : ℝ≥0∞) :=
      isOpen_Ioi.mem_nhds ENNReal.ofReal_lt_top
    filter_upwards [hmem] with y hy
    unfold ennrealLaplaceFun
    split_ifs with hy_top
    · simpa using hε
    · rw [Real.dist_eq, sub_zero, abs_of_pos (Real.exp_pos _)]
      have hBy : B < y.toReal := (ENNReal.ofReal_lt_iff_lt_toReal hB_nn hy_top).mp hy
      have hlog_lt : -Real.log η < y.toReal * lam := by
        have hle : -Real.log η / lam ≤ B := le_max_right _ _
        have hlt : -Real.log η / lam < y.toReal := hle.trans_lt hBy
        have hmul := (div_lt_iff₀ hlam).mp hlt
        linarith
      have hexp_lt : Real.exp (-y.toReal * lam) < η := by
        rw [← Real.exp_log hη_pos]
        exact Real.exp_lt_exp.mpr (by linarith)
      exact hexp_lt.trans_le ((min_le_left _ _).trans (half_le_self hε.le))
  · have heq : ennrealLaplaceFun lam =ᶠ[𝓝 x] fun y : ℝ≥0∞ ↦ Real.exp (-y.toReal * lam) := by
      filter_upwards [isOpen_Iio.mem_nhds (lt_top_iff_ne_top.mpr hx)] with y hy
      exact ite_eq_right (Set.mem_Iio.mp hy).ne
    have hcont : ContinuousAt (fun y : ℝ≥0∞ ↦ Real.exp (-y.toReal * lam)) x :=
      Real.continuous_exp.continuousAt.comp
        ((ENNReal.continuousAt_toReal hx).neg.mul continuousAt_const)
    exact hcont.congr heq.symm

private def ennrealLaplaceBCF {lam : ℝ} (hlam : 0 < lam) : ℝ≥0∞ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (ennrealLaplaceFun lam)
    (continuous_ennrealLaplaceFun hlam) 1 fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (ennrealLaplaceFun_nonneg lam x)]
      exact ennrealLaplaceFun_le_one hlam x

@[simp]
private lemma ennrealLaplaceBCF_apply {lam : ℝ} (hlam : 0 < lam) (x : ℝ≥0∞) :
    ennrealLaplaceBCF hlam x = ennrealLaplaceFun lam x :=
  rfl

/-- **Helly–Prokhorov–Laplace limit theorem**: let `{Z i}` (`i : ι`) be real random variables on
probability spaces `(Ω i, P i)` that are tight along a `[NeBot]` filter `l : Filter ι`, and let
`{X k}` (`k : κ`) be a.e.-nonnegative real random variables on probability spaces `(Ω' k, Q k)`
indexed along a `[NeBot]` filter `m : Filter κ`. Suppose `0 < c` and for every `z : ℝ` and `δ > 0`,
eventually for `k` in `m` and eventually for `i` in `l`,
`|(P i).real {ω | Z i ω ≤ z} - ∫ ω', Real.exp (-X k ω' * Real.exp (-c * z)) ∂(Q k)| ≤ δ`.
Then there exists a Borel probability measure `μ_⋆ : Measure ℝ` with `μ_⋆ (Set.Ioi 0)ᶜ = 0` such
that `(P i).real {ω | Z i ω ≤ z}` converges along `l` to `cdf (shiftedScaledGumbelLaw c μ_⋆) z`
(equivalently, `∫ x, Real.exp (-x * Real.exp (-c * z)) ∂μ_⋆`) for every `z : ℝ`. -/
theorem exists_shiftedScaledGumbelLaw_tendsto_of_tight_laplace
    {ι κ : Type*} {l : Filter ι} {m : Filter κ} [hl : l.NeBot] [hm : m.NeBot]
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (P i)] {Z : ∀ i, Ω i → ℝ}
    (hZ : ∀ i, AEMeasurable (Z i) (P i))
    (htight : ∀ η : ℝ, 0 < η → ∃ M : ℝ, 0 < M ∧ ∀ᶠ i in l, (P i).real {ω | M < |Z i ω|} ≤ η)
    {Ω' : κ → Type*} [∀ k, MeasurableSpace (Ω' k)] {Q : ∀ k, Measure (Ω' k)}
    [∀ k, IsProbabilityMeasure (Q k)] {X : ∀ k, Ω' k → ℝ}
    (hX_meas : ∀ k, AEMeasurable (X k) (Q k))
    (hX_nn : ∀ k, ∀ᵐ ω ∂(Q k), 0 ≤ X k ω)
    {c : ℝ} (hc : 0 < c)
    (hlap : ∀ z : ℝ, ∀ δ : ℝ, 0 < δ → ∀ᶠ k in m, ∀ᶠ i in l,
      |(P i).real {ω | Z i ω ≤ z} -
        ∫ ω', Real.exp (-X k ω' * Real.exp (-c * z)) ∂(Q k)| ≤ δ) :
    ∃ μ_star : Measure ℝ, IsProbabilityMeasure μ_star ∧ μ_star (Set.Ioi 0)ᶜ = 0 ∧
      ∀ z : ℝ, Tendsto (fun i ↦ (P i).real {ω | Z i ω ≤ z}) l
        (𝓝 (cdf (shiftedScaledGumbelLaw c μ_star) z)) := by
  let ν : κ → ProbabilityMeasure ℝ≥0∞ := fun k ↦
    ⟨(Q k).map (fun ω ↦ ENNReal.ofReal (X k ω)),
      (Measure.isProbabilityMeasure_map_iff
        (ENNReal.measurable_ofReal.comp_aemeasurable (hX_meas k))).mpr inferInstance⟩
  let u : Ultrafilter κ := Ultrafilter.of m
  have hu_le : (u : Filter κ) ≤ m := Ultrafilter.of_le m
  obtain ⟨ν_inf, -, hν_lim⟩ : ∃ ν_inf ∈ (Set.univ : Set (ProbabilityMeasure ℝ≥0∞)),
      Tendsto ν (u : Filter κ) (𝓝 ν_inf) := by
    simpa [Tendsto, ← Ultrafilter.coe_map] using
      isCompact_univ.ultrafilter_le_nhds' (u.map ν) (Filter.univ_mem)
  have hlap_u : ∀ z : ℝ, Tendsto
      (fun k ↦ ∫ ω', Real.exp (-X k ω' * Real.exp (-c * z)) ∂(Q k))
      (u : Filter κ)
      (𝓝 (∫ x, ennrealLaplaceBCF (Real.exp_pos (-c * z)) x ∂(ν_inf : Measure ℝ≥0∞))) := by
    intro z
    have htest := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hν_lim)
      (ennrealLaplaceBCF (Real.exp_pos (-c * z)))
    refine htest.congr fun k ↦ ?_
    change ∫ x, ennrealLaplaceBCF (Real.exp_pos (-c * z)) x
        ∂((Q k).map (fun ω ↦ ENNReal.ofReal (X k ω))) =
      ∫ ω', Real.exp (-X k ω' * Real.exp (-c * z)) ∂(Q k)
    have hf_meas : AEMeasurable (fun ω ↦ ENNReal.ofReal (X k ω)) (Q k) :=
      ENNReal.measurable_ofReal.comp_aemeasurable (hX_meas k)
    rw [integral_map hf_meas
      (ennrealLaplaceBCF (Real.exp_pos (-c * z))).continuous.aestronglyMeasurable]
    refine integral_congr_ae ((hX_nn k).mono fun ω hω ↦ ?_)
    simp [ennrealLaplaceBCF_apply, ennrealLaplaceFun, ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hω]
  have hZ_lim : ∀ z : ℝ, Tendsto (fun i ↦ (P i).real {ω | Z i ω ≤ z}) l
      (𝓝 (∫ x, ennrealLaplaceBCF (Real.exp_pos (-c * z)) x ∂(ν_inf : Measure ℝ≥0∞))) := by
    intro z
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h1 : {k : κ | ∀ᶠ i in l,
        |(P i).real {ω | Z i ω ≤ z} -
          ∫ ω', Real.exp (-X k ω' * Real.exp (-c * z)) ∂(Q k)| ≤ ε / 3} ∈ (u : Filter κ) :=
      hu_le (hlap z (ε / 3) (by positivity))
    have h2 : {k : κ | dist (∫ ω', Real.exp (-X k ω' * Real.exp (-c * z)) ∂(Q k))
        (∫ x, ennrealLaplaceBCF (Real.exp_pos (-c * z)) x ∂(ν_inf : Measure ℝ≥0∞)) < ε / 3} ∈
        (u : Filter κ) :=
      (Metric.tendsto_nhds.mp (hlap_u z)) (ε / 3) (by positivity)
    obtain ⟨k₀, hk1, hk2⟩ := u.neBot.nonempty_of_mem (Filter.inter_mem h1 h2)
    rw [Set.mem_ofPred_eq, Real.dist_eq] at hk2
    refine hk1.mono fun i hi ↦ ?_
    rw [Real.dist_eq]
    linarith [abs_sub_le ((P i).real {ω | Z i ω ≤ z})
      (∫ ω', Real.exp (-X k₀ ω' * Real.exp (-c * z)) ∂(Q k₀))
      (∫ x, ennrealLaplaceBCF (Real.exp_pos (-c * z)) x ∂(ν_inf : Measure ℝ≥0∞))]
  -- Rule out atom at `⊤` via right-tail tightness
  have hno_top : (ν_inf : Measure ℝ≥0∞) {⊤} = 0 := by
    have hreal_zero : (ν_inf : Measure ℝ≥0∞).real {⊤} = 0 := by
      refine le_antisymm (le_of_forall_pos_le_add fun η hη ↦ ?_) measureReal_nonneg
      rw [zero_add]
      obtain ⟨M, _hM_pos, hM⟩ := htight η hη
      have hev : ∀ᶠ i in l, 1 - η ≤ (P i).real {ω | Z i ω ≤ M} := by
        refine hM.mono fun i hi ↦ ?_
        have hnull : NullMeasurableSet {ω | Z i ω ≤ M} (P i) :=
          (hZ i).nullMeasurable measurableSet_Iic
        have hcompl : {ω | Z i ω ≤ M}ᶜ ⊆ {ω | M < |Z i ω|} := fun ω hω ↦ by
          simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω ⊢
          exact hω.trans_le (le_abs_self _)
        have hle_c : (P i).real {ω | Z i ω ≤ M}ᶜ ≤ η :=
          (measureReal_mono hcompl).trans hi
        have hsum : (P i).real {ω | Z i ω ≤ M}ᶜ = 1 - (P i).real {ω | Z i ω ≤ M} := by
          rw [measureReal_compl₀ hnull, probReal_univ]
        linarith
      have hlim_ge : 1 - η ≤
          ∫ x, ennrealLaplaceBCF (Real.exp_pos (-c * M)) x ∂(ν_inf : Measure ℝ≥0∞) :=
        ge_of_tendsto (hZ_lim M) hev
      have hind_le : ∀ x : ℝ≥0∞,
          ennrealLaplaceBCF (Real.exp_pos (-c * M)) x ≤
            Set.indicator ({⊤}ᶜ : Set ℝ≥0∞) (fun _ ↦ (1 : ℝ)) x := by
        intro x
        by_cases hx : x = ⊤
        · subst hx
          simp [ennrealLaplaceBCF_apply, ennrealLaplaceFun]
        · have hmem : x ∈ ({⊤}ᶜ : Set ℝ≥0∞) := hx
          rw [Set.indicator_of_mem hmem, ennrealLaplaceBCF_apply]
          exact ennrealLaplaceFun_le_one (Real.exp_pos (-c * M)) x
      have hint_le : ∫ x, ennrealLaplaceBCF (Real.exp_pos (-c * M)) x ∂(ν_inf : Measure ℝ≥0∞) ≤
          (ν_inf : Measure ℝ≥0∞).real ({⊤}ᶜ : Set ℝ≥0∞) := by
        calc ∫ x, ennrealLaplaceBCF (Real.exp_pos (-c * M)) x ∂(ν_inf : Measure ℝ≥0∞)
            ≤ ∫ x, Set.indicator ({⊤}ᶜ : Set ℝ≥0∞) (fun _ ↦ (1 : ℝ)) x
                ∂(ν_inf : Measure ℝ≥0∞) :=
              integral_mono ((ennrealLaplaceBCF _).integrable _)
                ((integrable_const (1 : ℝ)).indicator (measurableSet_singleton ⊤).compl) hind_le
          _ = (ν_inf : Measure ℝ≥0∞).real ({⊤}ᶜ : Set ℝ≥0∞) := by
              rw [integral_indicator_const _ (measurableSet_singleton ⊤).compl,
                smul_eq_mul, mul_one]
      have hcompl_top : (ν_inf : Measure ℝ≥0∞).real ({⊤}ᶜ : Set ℝ≥0∞) =
          1 - (ν_inf : Measure ℝ≥0∞).real {⊤} := by
        rw [measureReal_compl (measurableSet_singleton ⊤), probReal_univ]
      linarith
    exact (measureReal_eq_zero_iff (s := {⊤})).mp hreal_zero
  -- Rule out atom at `0` via left-tail tightness
  have hno_zero : (ν_inf : Measure ℝ≥0∞) {0} = 0 := by
    have hreal_zero : (ν_inf : Measure ℝ≥0∞).real {0} = 0 := by
      refine le_antisymm (le_of_forall_pos_le_add fun η hη ↦ ?_) measureReal_nonneg
      rw [zero_add]
      obtain ⟨M, _hM_pos, hM⟩ := htight η hη
      let z₀ : ℝ := -(M + 1)
      have hev : ∀ᶠ i in l, (P i).real {ω | Z i ω ≤ z₀} ≤ η := by
        refine hM.mono fun i hi ↦ ?_
        have hsub : {ω | Z i ω ≤ z₀} ⊆ {ω | M < |Z i ω|} := fun ω hω ↦ by
          simp only [Set.mem_ofPred_eq, z₀] at hω ⊢
          have hneg : M + 1 ≤ -Z i ω := by linarith
          exact (by linarith : M < M + 1).trans_le (hneg.trans (neg_le_abs _))
        exact (measureReal_mono hsub).trans hi
      have hlim_le : ∫ x, ennrealLaplaceBCF (Real.exp_pos (-c * z₀)) x
          ∂(ν_inf : Measure ℝ≥0∞) ≤ η :=
        le_of_tendsto (hZ_lim z₀) hev
      have hind_ge : ∀ x : ℝ≥0∞,
          Set.indicator ({0} : Set ℝ≥0∞) (fun _ ↦ (1 : ℝ)) x ≤
            ennrealLaplaceBCF (Real.exp_pos (-c * z₀)) x := by
        intro x
        by_cases hx : x = 0
        · subst hx
          simp [ennrealLaplaceBCF_apply, ennrealLaplaceFun]
        · have hmem : x ∉ ({0} : Set ℝ≥0∞) := hx
          rw [Set.indicator_of_notMem hmem, ennrealLaplaceBCF_apply]
          exact ennrealLaplaceFun_nonneg _ x
      have hint_ge : (ν_inf : Measure ℝ≥0∞).real ({0} : Set ℝ≥0∞) ≤
          ∫ x, ennrealLaplaceBCF (Real.exp_pos (-c * z₀)) x ∂(ν_inf : Measure ℝ≥0∞) := by
        calc (ν_inf : Measure ℝ≥0∞).real ({0} : Set ℝ≥0∞)
            = ∫ x, Set.indicator ({0} : Set ℝ≥0∞) (fun _ ↦ (1 : ℝ)) x
                ∂(ν_inf : Measure ℝ≥0∞) := by
              rw [integral_indicator_const _ (measurableSet_singleton 0), smul_eq_mul, mul_one]
          _ ≤ ∫ x, ennrealLaplaceBCF (Real.exp_pos (-c * z₀)) x ∂(ν_inf : Measure ℝ≥0∞) :=
              integral_mono ((integrable_const (1 : ℝ)).indicator (measurableSet_singleton 0))
                ((ennrealLaplaceBCF _).integrable _) hind_ge
      linarith
    exact (measureReal_eq_zero_iff (s := {0})).mp hreal_zero
  -- Push forward `ν_inf` to `ℝ` via `ENNReal.toReal`
  let μ_star : Measure ℝ := (ν_inf : Measure ℝ≥0∞).map ENNReal.toReal
  have hprob_star : IsProbabilityMeasure μ_star :=
    (Measure.isProbabilityMeasure_map_iff ENNReal.measurable_toReal.aemeasurable).mpr inferInstance
  have hsupp_star : μ_star (Set.Ioi 0)ᶜ = 0 := by
    rw [Measure.map_apply ENNReal.measurable_toReal measurableSet_Ioi.compl]
    have hpre : ENNReal.toReal ⁻¹' (Set.Ioi (0 : ℝ))ᶜ ⊆ ({0} ∪ {⊤} : Set ℝ≥0∞) := by
      intro x hx
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_Ioi, not_lt] at hx
      by_cases hx0 : x = 0
      · exact Or.inl hx0
      · by_cases hxt : x = ⊤
        · exact Or.inr hxt
        · exfalso
          exact (ENNReal.toReal_pos hx0 hxt).not_ge hx
    exact measure_mono_null hpre (measure_union_null hno_zero hno_top)
  refine ⟨μ_star, hprob_star, hsupp_star, fun z ↦ ?_⟩
  rw [cdf_shiftedScaledGumbelLaw hc hsupp_star z]
  have heq_int : ∫ x, Real.exp (-x * Real.exp (-c * z)) ∂μ_star =
      ∫ y, ennrealLaplaceBCF (Real.exp_pos (-c * z)) y ∂(ν_inf : Measure ℝ≥0∞) := by
    dsimp [μ_star]
    have hcont_f : Continuous (fun x : ℝ ↦ Real.exp (-x * Real.exp (-c * z))) :=
      Real.continuous_exp.comp (continuous_id.neg.mul continuous_const)
    rw [integral_map ENNReal.measurable_toReal.aemeasurable hcont_f.aestronglyMeasurable]
    have hae_ne_top : ∀ᵐ y ∂(ν_inf : Measure ℝ≥0∞), y ≠ ⊤ := by
      rw [ae_iff]
      simpa using hno_top
    refine integral_congr_ae (hae_ne_top.mono fun y hy ↦ ?_)
    dsimp only
    rw [ennrealLaplaceFun, ite_eq_right hy]
  rw [heq_int]
  exact hZ_lim z

/-- Concrete witness for `exists_shiftedScaledGumbelLaw_tendsto_of_tight_laplace`: a constant
standard Gumbel sequence `Z_n = W` (`c = 1`) paired with deterministic `X_k = 1` satisfies all
tightness and Laplace approximation hypotheses and recovers the standard Gumbel CDF. -/
theorem exists_shiftedScaledGumbelLaw_const_witness :
    ∃ μ_star : Measure ℝ, IsProbabilityMeasure μ_star ∧ μ_star (Set.Ioi 0)ᶜ = 0 ∧
      ∀ z : ℝ, cdf (shiftedScaledGumbelLaw 1 μ_star) z = Real.exp (-Real.exp (-z)) := by
  let g₀ : Measure ℝ := TauCeti.Probability.gumbelMeasure 0 1
  have hg₀ : IsProbabilityMeasure g₀ :=
    TauCeti.Probability.isProbabilityMeasure_gumbelMeasure one_pos 0
  have htight : ∀ η : ℝ, 0 < η → ∃ M : ℝ, 0 < M ∧
      ∀ᶠ _ : ℕ in atTop, g₀.real {ω : ℝ | M < |ω|} ≤ η := by
    intro η hη
    have hlim_top : Tendsto (cdf g₀) atTop (𝓝 1) := tendsto_cdf_atTop g₀
    have hlim_bot : Tendsto (cdf g₀) atBot (𝓝 0) := tendsto_cdf_atBot g₀
    obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.mp
      ((Metric.tendsto_nhds.mp hlim_top) (η / 2) (half_pos hη))
    obtain ⟨M₂, hM₂⟩ := Filter.eventually_atBot.mp
      ((Metric.tendsto_nhds.mp hlim_bot) (η / 2) (half_pos hη))
    let M : ℝ := max 1 (max M₁ (-M₂ + 1))
    refine ⟨M, lt_of_lt_of_le zero_lt_one (le_max_left _ _), Filter.Eventually.of_forall fun _ ↦ ?_⟩
    have hsub : {ω : ℝ | M < |ω|} ⊆ Set.Ioi M ∪ Set.Iic (-M) := fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq, lt_abs] at hω
      rcases hω with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Set.mem_Iic.mpr (by linarith))
    have h1 : g₀.real (Set.Ioi M) ≤ η / 2 := by
      have hM_ge : M₁ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
      have hd := hM₁ M hM_ge
      rw [Real.dist_eq, abs_sub_lt_iff] at hd
      have hcompl : g₀.real (Set.Ioi M) = 1 - cdf g₀ M := by
        rw [cdf_eq_real, ← Set.compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ]
      linarith
    have h2 : g₀.real (Set.Iic (-M)) ≤ η / 2 := by
      have hM_le : -M ≤ M₂ := by
        have : -M₂ + 1 ≤ M := (le_max_right _ _).trans (le_max_right _ _)
        linarith
      have hd := hM₂ (-M) hM_le
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (cdf_nonneg g₀ _)] at hd
      rw [← cdf_eq_real]
      exact hd.le
    calc g₀.real {ω : ℝ | M < |ω|}
        ≤ g₀.real (Set.Ioi M ∪ Set.Iic (-M)) := measureReal_mono hsub
      _ ≤ g₀.real (Set.Ioi M) + g₀.real (Set.Iic (-M)) := measureReal_union_le _ _
      _ ≤ η := by linarith
  have hlap : ∀ z : ℝ, ∀ δ : ℝ, 0 < δ → ∀ᶠ _ : ℕ in atTop, ∀ᶠ _ : ℕ in atTop,
      |g₀.real {ω : ℝ | ω ≤ z} -
        ∫ _ : Unit, Real.exp (-(1 : ℝ) * Real.exp (-1 * z)) ∂(Measure.dirac ())| ≤ δ := by
    intro z δ hδ
    refine Filter.Eventually.of_forall fun _ ↦ Filter.Eventually.of_forall fun _ ↦ ?_
    have hcdf : g₀.real {ω : ℝ | ω ≤ z} = Real.exp (-Real.exp (-z)) := by
      change g₀.real (Set.Iic z) = _
      rw [← cdf_eq_real]
      simpa [g₀] using TauCeti.Probability.cdf_gumbelMeasure_eq one_pos 0 z
    rw [hcdf, integral_dirac]
    simpa using hδ.le
  obtain ⟨μ_star, hprob, hsupp, hconv⟩ :=
    exists_shiftedScaledGumbelLaw_tendsto_of_tight_laplace
      (l := (atTop : Filter ℕ)) (m := (atTop : Filter ℕ))
      (P := fun _ ↦ g₀) (Z := fun _ ω ↦ ω) (fun _ ↦ aemeasurable_id) htight
      (Q := fun _ ↦ Measure.dirac ()) (X := fun _ _ ↦ (1 : ℝ))
      (fun _ ↦ aemeasurable_const) (fun _ ↦ Filter.Eventually.of_forall fun _ ↦ zero_le_one)
      one_pos hlap
  refine ⟨μ_star, hprob, hsupp, fun z ↦ ?_⟩
  have hcdf : g₀.real {ω : ℝ | ω ≤ z} = Real.exp (-Real.exp (-z)) := by
    change g₀.real (Set.Iic z) = _
    rw [← cdf_eq_real]
    simpa [g₀] using TauCeti.Probability.cdf_gumbelMeasure_eq one_pos 0 z
  have hconst : Tendsto (fun _ : ℕ ↦ g₀.real {ω : ℝ | ω ≤ z}) atTop
      (𝓝 (Real.exp (-Real.exp (-z)))) := by
    rw [hcdf]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique (hconv z) hconst

end HellyProkhorovLaplace

end ProbabilityTheory
