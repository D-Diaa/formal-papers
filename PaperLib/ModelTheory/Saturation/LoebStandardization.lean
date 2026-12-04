module

public import PaperLib.ModelTheory.Saturation.SIntegrability
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Order.Filter.FilterProduct

/-!
# Loeb-Type Radon–Nikodym Standardization and Sub-Sigma-Algebra Criteria

Building on `PaperLib.Ultrafilter.internalSetIntegral`, `PaperLib.MeasureTheory.internalCondExp`,
and `PaperLib.Ultrafilter.IsSIntegrable`, this module formalizes Loeb-type standard-part measures,
Radon–Nikodym standardization of S-integrable families over finite measure spaces, bounded
multiplier standardization formulas, and sub-$\sigma$-algebra conditional expectation and
measurability criteria:

- Countable additivity of $\mathrm{st}([\int_{A_n} X_i\,d\nu]_{\mathcal{U}})$ over pairwise
  disjoint measurable sequences (`Ultrafilter.hasSum_st_internalSetIntegral_iUnion`), defining the
  finite measure `Ultrafilter.standardPartMeasure` ($\mu_X \ll \nu$) and the Radon–Nikodym
  standardization `Ultrafilter.standardizeRN` ($Y = d\mu_X / d\nu$).
- Measurability, nonnegativity, $\nu$-integrability, standard-part and infinitesimal proximity
  identities (`Ultrafilter.st_internalSetIntegral_eq_setIntegral_standardizeRN`,
  `Ultrafilter.infinitesimallyClose_internalSetIntegral_standardizeRN`), almost-everywhere
  uniqueness, and bounded-multiplier expectation identities
  (`Ultrafilter.st_internalSetIntegral_mul_eq`,
  `Ultrafilter.infinitesimallyClose_internalSetIntegral_mul_standardizeRN`).
- Self-adjointness of conditional expectation against $[0, 1]$-clamped conditional indicators,
  standardization of `PaperLib.MeasureTheory.internalCondExp`, almost-everywhere agreement with
  $\nu[Y \mid m_B]$, and genuine $m_B$-measurability of `Ultrafilter.standardizeRN` when $m_B$ is
  $\nu$-null-complete (`Ultrafilter.measurable_standardizeRN_of_null_complete`).

## Main declarations

- `Ultrafilter.standardPartMeasure`, `Ultrafilter.standardizeRN`: the Loeb-type standard-part
  measure $\mu_X$ and Radon–Nikodym standardization $Y = d\mu_X / d\nu$.
- `Ultrafilter.hasSum_st_internalSetIntegral_iUnion`,
  `Ultrafilter.isFiniteMeasure_standardPartMeasure`,
  `Ultrafilter.absolutelyContinuous_standardPartMeasure`,
  `Ultrafilter.st_internalSetIntegral_eq_setIntegral_standardizeRN`,
  `Ultrafilter.infinitesimallyClose_internalSetIntegral_standardizeRN`,
  `Ultrafilter.ae_eq_standardizeRN_of_forall_infinitesimallyClose`,
  `Ultrafilter.st_internalSetIntegral_mul_eq`,
  `Ultrafilter.infinitesimallyClose_internalSetIntegral_mul_standardizeRN`: countable additivity,
  properties of $\mu_X$ and $Y$, almost-everywhere uniqueness, and bounded-multiplier formulas.
- `Ultrafilter.setIntegral_condExp_eq_integral_clampedIndicator_mul`,
  `Ultrafilter.st_internalSetIntegral_internalCondExp_eq`,
  `Ultrafilter.infinitesimallyClose_internalSetIntegral_internalCondExp_standardizeRN`,
  `Ultrafilter.standardizeRN_ae_eq_condExp`, `Ultrafilter.exists_measurable_ae_eq_standardizeRN`,
  `Ultrafilter.measurable_standardizeRN_of_null_complete`: sub-$\sigma$-algebra conditional
  expectation standardization and measurability criteria.
-/

@[expose] public section

section LoebRadonNikodymDensity

open Filter Function MeasureTheory
open PaperLib.Ultrafilter PaperLib.MeasureTheory
open scoped ENNReal Topology

namespace Ultrafilter

/- Explicit universe variables `u` and `v` decouple the index type `I` from the sample space `α`. -/
universe u v

variable {I : Type u} (U : Ultrafilter I) {α : Type v} [MeasurableSpace α] (ν : Measure α)
variable [IsFiniteMeasure ν] {X : I → α → ℝ}

/-- Countable additivity of $\mathrm{st}([\int_{A_n} X_i\,d\nu]_{\mathcal{U}})$ over pairwise
disjoint measurable sets for an internally measurable, nonnegative, S-integrable family $X$. -/
theorem hasSum_st_internalSetIntegral_iUnion (hX_meas : ∀ᶠ i in (U : Filter I), Measurable (X i))
    (hX_nn : ∀ᶠ i in (U : Filter I), ∀ ω, 0 ≤ X i ω) (hX_sint : IsSIntegrable U ν X)
    {f : ℕ → Set α} (hf_meas : ∀ n, MeasurableSet (f n)) (hf_disj : Pairwise (Disjoint on f)) :
    HasSum (fun n ↦ U.st (internalSetIntegral U ν X (fun _ ↦ f n)))
      (U.st (internalSetIntegral U ν X (fun _ ↦ ⋃ n, f n))) := by
  have hX_int := hX_sint.eventually_integrable hX_meas
  let a : Set α → ℝ := fun s ↦ U.st (internalSetIntegral U ν X (fun _ ↦ s))
  have ha_ns : ∀ s : Set α, internalSetIntegral U ν X (fun _ ↦ s) ∈ U.nearstandard ℝ :=
    fun s ↦ hX_sint.mem_nearstandard_internalSetIntegral hX_meas (fun _ ↦ s)
  have ha_nn : ∀ s : Set α, 0 ≤ a s :=
    fun s ↦ st_nonneg U (internalSetIntegral_nonneg U ν hX_nn _) (ha_ns s)
  have ha_add : ∀ {s t : Set α}, Disjoint s t → MeasurableSet t → a (s ∪ t) = a s + a t :=
    fun {s t} hd ht ↦ by
      dsimp only [a]
      rw [internalSetIntegral_union U ν hX_int (Eventually.of_forall fun _ ↦ hd)
        (Eventually.of_forall fun _ ↦ ht), st_add U (ha_ns s) (ha_ns t)]
  have h_fin : ∀ N : ℕ, a (⋃ n ∈ Finset.range N, f n) = ∑ n ∈ Finset.range N, a (f n) := fun N ↦ by
    induction N with
    | zero => dsimp only [a]; simp
    | succ N ih =>
      have hu : (⋃ n ∈ Finset.range (N + 1), f n) = (⋃ n ∈ Finset.range N, f n) ∪ f N := by
        ext x
        simp only [Set.mem_iUnion, Set.mem_union, Finset.mem_range, Nat.lt_succ_iff_lt_or_eq]
        exact ⟨fun ⟨n, hn, hxn⟩ ↦ hn.elim (fun h ↦ .inl ⟨n, h, hxn⟩) (fun h ↦ .inr (h ▸ hxn)),
          fun h ↦ h.elim (fun ⟨n, hn, hxn⟩ ↦ ⟨n, .inl hn, hxn⟩) (fun hxn ↦ ⟨N, .inr rfl, hxn⟩)⟩
      have hd : Disjoint (⋃ n ∈ Finset.range N, f n) (f N) := Set.disjoint_iUnion_left.mpr fun n ↦
        Set.disjoint_iUnion_left.mpr fun hn ↦ hf_disj (ne_of_lt (Finset.mem_range.mp hn))
      rw [hu, ha_add hd (hf_meas N), ih, Finset.sum_range_succ]
  let R : ℕ → Set α := fun N ↦ ⋃ n, ⋃ (_ : N ≤ n), f n
  have hR_meas : ∀ N, MeasurableSet (R N) :=
    fun N ↦ MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦ hf_meas n
  have h_split : ∀ N : ℕ, a (⋃ n, f n) = (∑ n ∈ Finset.range N, a (f n)) + a (R N) := fun N ↦ by
    have hu : (⋃ n, f n) = (⋃ n ∈ Finset.range N, f n) ∪ R N := by
      ext
      simp only [Set.mem_iUnion, Set.mem_union, Finset.mem_range, R]
      exact ⟨fun ⟨n, hxn⟩ ↦ (lt_or_ge n N).elim (fun h ↦ .inl ⟨n, h, hxn⟩) fun h ↦ .inr ⟨n, h, hxn⟩,
        fun h ↦ h.elim (fun ⟨n, _, hxn⟩ ↦ ⟨n, hxn⟩) fun ⟨n, _, hxn⟩ ↦ ⟨n, hxn⟩⟩
    have hd : Disjoint (⋃ n ∈ Finset.range N, f n) (R N) := Set.disjoint_left.mpr fun _ hx1 hx2 ↦ by
      simp only [Set.mem_iUnion, Finset.mem_range, R] at hx1 hx2
      rcases hx1 with ⟨m, hm, hxm⟩
      rcases hx2 with ⟨n, hn, hxn⟩
      exact Set.disjoint_left.mp (hf_disj (by omega)) hxm hxn
    rw [hu, ha_add hd (hR_meas N), h_fin N]
  have hR_inter : (⋂ N, R N) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
    simp only [Set.mem_iInter, Set.mem_iUnion, R] at hx
    obtain ⟨n₀, _, hxn₀⟩ := hx 0
    obtain ⟨n₁, _, hxn₁⟩ := hx (n₀ + 1)
    exact Set.disjoint_left.mp (hf_disj (by omega)) hxn₀ hxn₁
  have hν_tendsto : Tendsto (fun N ↦ ν.real (R N)) atTop (𝓝 0) := by
    have ht := tendsto_measure_iInter_atTop (fun N ↦ (hR_meas N).nullMeasurableSet)
      (fun N₁ N₂ hle x hx ↦ by
        simp only [Set.mem_iUnion, R] at hx ⊢
        obtain ⟨n, hn, hxn⟩ := hx
        exact ⟨n, hle.trans hn, hxn⟩)
      ⟨0, measure_ne_top ν _⟩
    rw [hR_inter, measure_empty] at ht
    exact ENNReal.toReal_zero ▸ (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp ht
  have haR_tendsto : Tendsto (fun N ↦ a (R N)) atTop (𝓝 0) := Metric.tendsto_atTop.mpr fun ε hε ↦ by
    obtain ⟨k, hk⟩ := (isSIntegrable_iff_internalSetIntegral_lt U hX_nn hX_int).mp
      hX_sint (ε / 2) (half_pos hε)
    let K : ℝ := max k 0
    have hK_nn : 0 ≤ K := le_max_right k 0
    have haR_bound : ∀ N : ℕ, a (R N) ≤ K * ν.real (R N) + ε / 2 := fun N ↦
      st_le_of_le_const U (internalSetIntegral_def U ν X _ ▸ Germ.coe_le.mpr
        ((((hX_meas.and hX_nn).and hX_int).and (Germ.coe_lt.mp hk)).mono
          fun i ⟨⟨⟨hm, hnn⟩, hint⟩, hki⟩ ↦ by
            dsimp only at hki ⊢
            have h1 := setIntegral_le_mul_measureReal_add_tail ν hm hnn hint hK_nn (R N)
            have h2 : ∫ ω in {ω | K ≤ X i ω}, X i ω ∂ν ≤ ∫ ω in {ω | k ≤ X i ω}, X i ω ∂ν :=
              setIntegral_mono_set hint.integrableOn (ae_of_all _ hnn)
                (ae_of_all _ fun _ hω ↦ (le_max_left k 0).trans hω)
            linarith)) (ha_ns (R N))
    obtain ⟨N₀, hN₀⟩ :=
      (Metric.tendsto_atTop.mp (by simpa using hν_tendsto.const_mul K)) (ε / 2) (half_pos hε)
    refine ⟨N₀, fun N hN ↦ ?_⟩
    have hd := hN₀ N hN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hK_nn measureReal_nonneg)] at hd
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (ha_nn (R N))]
    linarith [haR_bound N]
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ ha_nn (f n)) _).mpr ?_
  rw [show (fun N ↦ ∑ n ∈ Finset.range N, a (f n)) = fun N ↦ a (⋃ n, f n) - a (R N) from
    funext fun N ↦ by linarith [h_split N]]
  simpa [a] using tendsto_const_nhds (x := a (⋃ n, f n)).sub haR_tendsto

/-- The Loeb-type standard-part measure $\mu_X$ on $(\alpha, m_\alpha)$ sending each measurable set
$A \subseteq \alpha$ to $\mathrm{ofReal}(\mathrm{st}([\int_A X_i\,d\nu]_{\mathcal{U}}))$. -/
noncomputable def standardPartMeasure (hX_meas : ∀ᶠ i in (U : Filter I), Measurable (X i))
    (hX_nn : ∀ᶠ i in (U : Filter I), ∀ ω, 0 ≤ X i ω) (hX_sint : IsSIntegrable U ν X) : Measure α :=
  Measure.ofMeasurable (fun s _ ↦ ENNReal.ofReal (U.st (internalSetIntegral U ν X (fun _ ↦ s))))
    (by rw [internalSetIntegral_empty, st_zero, ENNReal.ofReal_zero]) fun _ hf_meas hf_disj ↦ by
      have hsum := hasSum_st_internalSetIntegral_iUnion U ν hX_meas hX_nn hX_sint hf_meas hf_disj
      rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
        (fun _ ↦ st_nonneg U (internalSetIntegral_nonneg U ν hX_nn _)
          (hX_sint.mem_nearstandard_internalSetIntegral hX_meas _)) hsum.summable]

/-- Definitional equality for `Ultrafilter.standardPartMeasure`. -/
lemma standardPartMeasure_def (hX_meas : ∀ᶠ i in (U : Filter I), Measurable (X i))
    (hX_nn : ∀ᶠ i in (U : Filter I), ∀ ω, 0 ≤ X i ω) (hX_sint : IsSIntegrable U ν X) :
    U.standardPartMeasure ν hX_meas hX_nn hX_sint = Measure.ofMeasurable
      (fun s _ ↦ ENNReal.ofReal (U.st (internalSetIntegral U ν X (fun _ ↦ s))))
      (by rw [internalSetIntegral_empty, st_zero, ENNReal.ofReal_zero]) fun _ hf_meas hf_disj ↦ by
        have hsum := hasSum_st_internalSetIntegral_iUnion U ν hX_meas hX_nn hX_sint hf_meas hf_disj
        rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
          (fun _ ↦ st_nonneg U (internalSetIntegral_nonneg U ν hX_nn _)
            (hX_sint.mem_nearstandard_internalSetIntegral hX_meas _)) hsum.summable] := rfl

/-- Evaluation of `Ultrafilter.standardPartMeasure` on any measurable set $A \subseteq \alpha$. -/
@[simp, grind =] theorem standardPartMeasure_apply
    (hX_meas : ∀ᶠ i in (U : Filter I), Measurable (X i))
    (hX_nn : ∀ᶠ i in (U : Filter I), ∀ ω, 0 ≤ X i ω) (hX_sint : IsSIntegrable U ν X)
    {A : Set α} (hA : MeasurableSet A) :
    U.standardPartMeasure ν hX_meas hX_nn hX_sint A =
      ENNReal.ofReal (U.st (internalSetIntegral U ν X (fun _ ↦ A))) :=
  Measure.ofMeasurable_apply A hA

/-- Real-valued evaluation of `Ultrafilter.standardPartMeasure` on any measurable set
$A \subseteq \alpha$. -/
@[simp, grind =] theorem standardPartMeasure_real_apply
    (hX_meas : ∀ᶠ i in (U : Filter I), Measurable (X i))
    (hX_nn : ∀ᶠ i in (U : Filter I), ∀ ω, 0 ≤ X i ω) (hX_sint : IsSIntegrable U ν X)
    {A : Set α} (hA : MeasurableSet A) :
    (U.standardPartMeasure ν hX_meas hX_nn hX_sint).real A =
      U.st (internalSetIntegral U ν X (fun _ ↦ A)) := by
  rw [measureReal_def, standardPartMeasure_apply U ν hX_meas hX_nn hX_sint hA,
    ENNReal.toReal_ofReal]
  exact st_nonneg U (internalSetIntegral_nonneg U ν hX_nn _)
    (hX_sint.mem_nearstandard_internalSetIntegral hX_meas _)

/-- `Ultrafilter.standardPartMeasure` is a finite measure on $\alpha$. -/
theorem isFiniteMeasure_standardPartMeasure (hX_meas : ∀ᶠ i in (U : Filter I), Measurable (X i))
    (hX_nn : ∀ᶠ i in (U : Filter I), ∀ ω, 0 ≤ X i ω) (hX_sint : IsSIntegrable U ν X) :
    IsFiniteMeasure (U.standardPartMeasure ν hX_meas hX_nn hX_sint) :=
  ⟨by rw [standardPartMeasure_apply U ν hX_meas hX_nn hX_sint .univ]; exact ENNReal.ofReal_lt_top⟩

/-- `Ultrafilter.standardPartMeasure` is absolutely continuous with respect to $\nu$. -/
theorem absolutelyContinuous_standardPartMeasure
    (hX_meas : ∀ᶠ i in (U : Filter I), Measurable (X i))
    (hX_nn : ∀ᶠ i in (U : Filter I), ∀ ω, 0 ≤ X i ω) (hX_sint : IsSIntegrable U ν X) :
    U.standardPartMeasure ν hX_meas hX_nn hX_sint ≪ ν :=
  Measure.AbsolutelyContinuous.mk fun N hN hnull ↦ by
    rw [standardPartMeasure_apply U ν hX_meas hX_nn hX_sint hN,
      internalSetIntegral_of_measure_zero U ν X hnull, st_zero, ENNReal.ofReal_zero]

/-- The Radon–Nikodym standardization $Y = d\mu_X / d\nu : \alpha \to \mathbb{R}$ of $X$ with
respect to $\nu$ along $\mathcal{U}$. -/
noncomputable def standardizeRN (hX_meas : ∀ᶠ i in (U : Filter I), Measurable (X i))
    (hX_nn : ∀ᶠ i in (U : Filter I), ∀ ω, 0 ≤ X i ω) (hX_sint : IsSIntegrable U ν X) : α → ℝ :=
  fun ω ↦ ((U.standardPartMeasure ν hX_meas hX_nn hX_sint).rnDeriv ν ω).toReal

/-- Definitional equality for `Ultrafilter.standardizeRN`. -/
lemma standardizeRN_def (hX_meas : ∀ᶠ i in (U : Filter I), Measurable (X i))
    (hX_nn : ∀ᶠ i in (U : Filter I), ∀ ω, 0 ≤ X i ω) (hX_sint : IsSIntegrable U ν X) :
    U.standardizeRN ν hX_meas hX_nn hX_sint =
      fun ω ↦ ((U.standardPartMeasure ν hX_meas hX_nn hX_sint).rnDeriv ν ω).toReal := rfl

/-- Pointwise evaluation of `Ultrafilter.standardizeRN`. -/
@[simp, grind =] lemma standardizeRN_apply (hX_meas : ∀ᶠ i in (U : Filter I), Measurable (X i))
    (hX_nn : ∀ᶠ i in (U : Filter I), ∀ ω, 0 ≤ X i ω) (hX_sint : IsSIntegrable U ν X) (ω : α) :
    U.standardizeRN ν hX_meas hX_nn hX_sint ω =
      ((U.standardPartMeasure ν hX_meas hX_nn hX_sint).rnDeriv ν ω).toReal := rfl

/-- `Ultrafilter.standardizeRN` is genuinely $m_\alpha$-measurable on $\alpha$. -/
theorem measurable_standardizeRN (hX_meas : ∀ᶠ i in (U : Filter I), Measurable (X i))
    (hX_nn : ∀ᶠ i in (U : Filter I), ∀ ω, 0 ≤ X i ω) (hX_sint : IsSIntegrable U ν X) :
    Measurable (U.standardizeRN ν hX_meas hX_nn hX_sint) :=
  ((U.standardPartMeasure ν hX_meas hX_nn hX_sint).measurable_rnDeriv ν).ennreal_toReal

/-- `Ultrafilter.standardizeRN` is nonnegative everywhere on $\alpha$. -/
theorem standardizeRN_nonneg (hX_meas : ∀ᶠ i in (U : Filter I), Measurable (X i))
    (hX_nn : ∀ᶠ i in (U : Filter I), ∀ ω, 0 ≤ X i ω) (hX_sint : IsSIntegrable U ν X) (ω : α) :
    0 ≤ U.standardizeRN ν hX_meas hX_nn hX_sint ω :=
  ENNReal.toReal_nonneg

/-- `Ultrafilter.standardizeRN` is Bochner $\nu$-integrable. -/
theorem integrable_standardizeRN (hX_meas : ∀ᶠ i in (U : Filter I), Measurable (X i))
    (hX_nn : ∀ᶠ i in (U : Filter I), ∀ ω, 0 ≤ X i ω) (hX_sint : IsSIntegrable U ν X) :
    Integrable (U.standardizeRN ν hX_meas hX_nn hX_sint) ν :=
  have := isFiniteMeasure_standardPartMeasure U ν hX_meas hX_nn hX_sint
  integrableOn_univ.mp (Measure.integrableOn_toReal_rnDeriv (measure_ne_top _ Set.univ))

/-- Fundamental standardization identity: $\mathrm{st}([\int_A X_i\,d\nu]_{\mathcal{U}}) =
\int_A Y\,d\nu$ for every measurable set $A \subseteq \alpha$. -/
theorem st_internalSetIntegral_eq_setIntegral_standardizeRN
    (hX_meas : ∀ᶠ i in (U : Filter I), Measurable (X i))
    (hX_nn : ∀ᶠ i in (U : Filter I), ∀ ω, 0 ≤ X i ω) (hX_sint : IsSIntegrable U ν X)
    {A : Set α} (hA : MeasurableSet A) :
    U.st (internalSetIntegral U ν X (fun _ ↦ A)) =
      ∫ ω in A, U.standardizeRN ν hX_meas hX_nn hX_sint ω ∂ν := by
  have := isFiniteMeasure_standardPartMeasure U ν hX_meas hX_nn hX_sint
  rw [← standardPartMeasure_real_apply U ν hX_meas hX_nn hX_sint hA,
    ← Measure.setIntegral_toReal_rnDeriv
      (absolutelyContinuous_standardPartMeasure U ν hX_meas hX_nn hX_sint) A]
  rfl

/-- Infinitesimal standardization identity: $[\int_A X_i\,d\nu]_{\mathcal{U}} \approx
{}^*(\int_A Y\,d\nu)$ for every measurable set $A \subseteq \alpha$. -/
theorem infinitesimallyClose_internalSetIntegral_standardizeRN
    (hX_meas : ∀ᶠ i in (U : Filter I), Measurable (X i))
    (hX_nn : ∀ᶠ i in (U : Filter I), ∀ ω, 0 ≤ X i ω) (hX_sint : IsSIntegrable U ν X)
    {A : Set α} (hA : MeasurableSet A) :
    U.InfinitesimallyClose (internalSetIntegral U ν X (fun _ ↦ A))
      ((∫ ω in A, U.standardizeRN ν hX_meas hX_nn hX_sint ω ∂ν : ℝ) : Germ (U : Filter I) ℝ) :=
  st_internalSetIntegral_eq_setIntegral_standardizeRN U ν hX_meas hX_nn hX_sint hA ▸
    (infinitesimallyClose_st_iff U).mpr (hX_sint.mem_nearstandard_internalSetIntegral hX_meas _)

/-- Almost-everywhere uniqueness of `Ultrafilter.standardizeRN`: any $\nu$-integrable function $Y'$
matching the internal set-expectations of $X$ up to infinitesimals over all measurable sets agrees
$\nu$-almost everywhere with `Ultrafilter.standardizeRN`. -/
theorem ae_eq_standardizeRN_of_forall_infinitesimallyClose
    (hX_meas : ∀ᶠ i in (U : Filter I), Measurable (X i))
    (hX_nn : ∀ᶠ i in (U : Filter I), ∀ ω, 0 ≤ X i ω) (hX_sint : IsSIntegrable U ν X)
    {Y : α → ℝ} (hY : Integrable Y ν)
    (hclose : ∀ A : Set α, MeasurableSet A → U.InfinitesimallyClose
      (internalSetIntegral U ν X (fun _ ↦ A)) ((∫ ω in A, Y ω ∂ν : ℝ) : Germ (U : Filter I) ℝ)) :
    Y =ᵐ[ν] U.standardizeRN ν hX_meas hX_nn hX_sint :=
  Integrable.ae_eq_of_forall_setIntegral_eq Y _ hY
    (integrable_standardizeRN U ν hX_meas hX_nn hX_sint) fun A hA _ ↦ by
      have hst := (infinitesimallyClose_iff_st_eq U
        (hX_sint.mem_nearstandard_internalSetIntegral hX_meas _)
        (const_mem_nearstandard U _)).mp (hclose A hA)
      rw [st_const] at hst
      rw [← hst, st_internalSetIntegral_eq_setIntegral_standardizeRN U ν hX_meas hX_nn hX_sint hA]

omit [IsFiniteMeasure ν] in
/-- Nearstandardness of internal Bochner set-expectations weighted by a bounded function $Z$. -/
theorem mem_nearstandard_internalSetIntegral_mul
    (hX_meas : ∀ᶠ i in (U : Filter I), Measurable (X i)) (hX_sint : IsSIntegrable U ν X)
    {Z : α → ℝ} {M : ℝ} (hZ_bdd : ∀ ω, |Z ω| ≤ M) (S : I → Set α) :
    internalSetIntegral U ν (fun i ω ↦ Z ω * X i ω) S ∈ U.nearstandard ℝ := by
  have hX_int := hX_sint.eventually_integrable hX_meas
  have h_abs_meas : ∀ᶠ i in (U : Filter I), Measurable (fun ω ↦ |X i ω|) :=
    hX_meas.mono fun _ hm ↦ continuous_abs.measurable.comp hm
  have h_abs_sint : IsSIntegrable U ν (fun i ω ↦ |X i ω|) := hX_sint.abs
  obtain ⟨C, _, hC⟩ := h_abs_sint.exists_abs_internalSetIntegral_le h_abs_meas
  have h_univ := Germ.coe_le.mp (by
    have h := hC (fun _ ↦ Set.univ)
    rwa [internalSetIntegral_def, Germ.abs_def, Germ.map_coe] at h)
  apply mem_nearstandard_real_of_abs_le U (C := max M 0 * C)
  rw [internalSetIntegral_def, Germ.abs_def, Germ.map_coe]
  refine Germ.coe_le.mpr ((hX_int.and h_univ).mono fun i ⟨hint, hi⟩ ↦ ?_)
  dsimp only [Function.comp_apply] at hi ⊢
  have h1 : |∫ ω in S i, Z ω * X i ω ∂ν| ≤ ∫ ω in S i, |Z ω * X i ω| ∂ν :=
    abs_integral_le_integral_abs
  have h2 : ∫ ω in S i, |Z ω * X i ω| ∂ν ≤ max M 0 * ∫ ω in S i, |X i ω| ∂ν := by
    rw [← integral_const_mul]
    by_cases hZx : IntegrableOn (fun ω ↦ |Z ω * X i ω|) (S i) ν
    · exact integral_mono hZx (hint.abs.const_mul _).integrableOn fun ω ↦
        abs_mul (Z ω) (X i ω) ▸
          mul_le_mul_of_nonneg_right ((hZ_bdd ω).trans (le_max_left M 0)) (abs_nonneg _)
    · rw [integral_undef hZx]
      exact setIntegral_nonneg_of_ae
        (ae_of_all _ fun _ ↦ mul_nonneg (le_max_right M 0) (abs_nonneg _))
  have h3 : ∫ ω in S i, |X i ω| ∂ν ≤ C :=
    (setIntegral_mono_set hint.abs.integrableOn (ae_of_all _ fun _ ↦ abs_nonneg _)
      (ae_of_all _ fun _ _ ↦ Set.mem_univ _)).trans ((le_abs_self _).trans hi)
  have hM_nn : 0 ≤ max M 0 := le_max_right M 0
  nlinarith

/-- Standard part of internal set-expectations weighted by a $[0, 1]$-valued measurable multiplier
$\psi : \alpha \to \mathbb{R}$. -/
theorem st_internalSetIntegral_unit_mul_eq (hX_meas : ∀ᶠ i in (U : Filter I), Measurable (X i))
    (hX_nn : ∀ᶠ i in (U : Filter I), ∀ ω, 0 ≤ X i ω) (hX_sint : IsSIntegrable U ν X)
    {ψ : α → ℝ} (hψ_meas : Measurable ψ) (hψ0 : ∀ ω, 0 ≤ ψ ω) (hψ1 : ∀ ω, ψ ω ≤ 1)
    {A : Set α} (hA : MeasurableSet A) :
    U.st (internalSetIntegral U ν (fun i ω ↦ ψ ω * X i ω) (fun _ ↦ A)) =
      ∫ ω in A, ψ ω * U.standardizeRN ν hX_meas hX_nn hX_sint ω ∂ν := by
  let Y := U.standardizeRN ν hX_meas hX_nn hX_sint
  have hY_int := integrable_standardizeRN U ν hX_meas hX_nn hX_sint
  have hX_int := hX_sint.eventually_integrable hX_meas
  obtain ⟨C, _, hC_bound⟩ := hX_sint.exists_abs_internalSetIntegral_le hX_meas
  have h_l1_bound : ∀ᶠ i in (U : Filter I), ∫ ω, |X i ω| ∂ν ≤ C := by
    have hX_univ := Germ.coe_le.mp (by
      have h := hC_bound fun _ ↦ .univ
      rwa [internalSetIntegral_def, Germ.abs_def, Germ.map_coe] at h)
    refine (hX_nn.and hX_univ).mono fun i ⟨hnn, huniv⟩ ↦ ?_
    dsimp only [comp_apply] at huniv
    have h2 : ∫ ω, |X i ω| ∂ν = ∫ ω in Set.univ, X i ω ∂ν :=
      Measure.restrict_univ.symm ▸ integral_congr_ae (ae_of_all ν fun ω ↦ abs_of_nonneg (hnn ω))
    linarith [le_abs_self (∫ ω in Set.univ, X i ω ∂ν)]
  let φ : α → ℝ := A.indicator ψ
  have hφ_meas : Measurable φ := hψ_meas.indicator hA
  have hφ_bounds : ∀ ω, 0 ≤ φ ω ∧ φ ω ≤ 1 := fun ω ↦ ⟨Set.indicator_nonneg (fun z _ ↦ hψ0 z) ω, by
    by_cases hω : ω ∈ A <;> [exact (Set.indicator_of_mem hω ψ).trans_le (hψ1 ω); simp [φ, hω]]⟩
  apply eq_of_forall_dist_le
  intro ε hε
  let M_const : ℝ := C + ∫ ω, |Y ω| ∂ν + 1
  have hM_pos : 0 < M_const := by
    have hC_nn : 0 ≤ C := by
      obtain ⟨i, hi⟩ := h_l1_bound.exists
      exact (integral_nonneg fun ω ↦ abs_nonneg (X i ω)).trans hi
    linarith [integral_nonneg (μ := ν) fun ω ↦ abs_nonneg (Y ω)]
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (M_const / ε)
  have hN_pos : 0 < N := Nat.cast_pos.mp ((div_pos hM_pos hε).trans hN_gt)
  have hN_real_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  let E : ℕ → Set α := fun j ↦ {ω | (j : ℝ) / N ≤ φ ω}
  have hE_meas : ∀ j, MeasurableSet (E j) := fun _ ↦ measurableSet_le measurable_const hφ_meas
  let sN : α → ℝ :=
    fun ω ↦ (1 / (N : ℝ)) * ∑ j ∈ Finset.Icc 1 N, (E j).indicator (fun _ ↦ (1 : ℝ)) ω
  have hsN_meas : Measurable sN :=
    measurable_const.mul (Finset.measurable_sum _ fun j _ ↦ measurable_const.indicator (hE_meas j))
  have hsN_diff : ∀ ω, |φ ω - sN ω| ≤ 1 / (N : ℝ) := fun ω ↦ by
    obtain ⟨h0, h1⟩ := hφ_bounds ω
    let k : ℕ := ⌊(N : ℝ) * φ ω⌋₊
    have hk_le_N : k ≤ N := Nat.floor_le_of_le (by nlinarith)
    have hsum_eq : (∑ j ∈ Finset.Icc 1 N, (E j).indicator (fun _ ↦ (1 : ℝ)) ω) = (k : ℝ) := by
      have hcond_eq : ∀ j ∈ Finset.Icc 1 N,
          (E j).indicator (fun _ ↦ (1 : ℝ)) ω = if j ≤ k then 1 else 0 := fun j _ ↦ by
        have hmem_iff : ω ∈ E j ↔ j ≤ k := by
          change (j : ℝ) / (N : ℝ) ≤ φ ω ↔ j ≤ k
          rw [div_le_iff₀ hN_real_pos, mul_comm, Nat.le_floor_iff (mul_nonneg hN_real_pos.le h0)]
        split_ifs with hjk <;> [exact Set.indicator_of_mem (hmem_iff.mpr hjk) _;
          exact Set.indicator_of_notMem (mt hmem_iff.mp hjk) _]
      have hfilt : (Finset.Icc 1 N).filter (· ≤ k) = Finset.Icc 1 k := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_Icc]
        omega
      rw [Finset.sum_congr rfl hcond_eq, Finset.sum_boole, hfilt, Nat.card_Icc]
      exact congrArg Nat.cast (by omega : k + 1 - 1 = k)
    have hsN_val : sN ω = (k : ℝ) / (N : ℝ) := by dsimp only [sN]; rw [hsum_eq, one_div_mul_eq_div]
    have hle1 : (k : ℝ) / (N : ℝ) ≤ φ ω :=
      (div_le_iff₀ hN_real_pos).mpr (by linarith [Nat.floor_le (mul_nonneg hN_real_pos.le h0)])
    have hlt2 : φ ω < (k : ℝ) / (N : ℝ) + 1 / (N : ℝ) := by
      rw [← add_div, lt_div_iff₀ hN_real_pos]
      linarith [Nat.lt_floor_add_one ((N : ℝ) * φ ω)]
    rw [hsN_val, abs_of_nonneg (sub_nonneg.mpr hle1)]
    linarith
  have hsN_int_eq : ∀ g : α → ℝ, Integrable g ν → ∫ ω, sN ω * g ω ∂ν =
      (1 / (N : ℝ)) * ∑ j ∈ Finset.Icc 1 N, ∫ ω in E j, g ω ∂ν := fun g hg ↦ by
    rw [show (fun ω ↦ sN ω * g ω) = fun ω ↦ (1 / (N : ℝ)) *
        ∑ j ∈ Finset.Icc 1 N, (E j).indicator g ω by
      ext ω
      dsimp only [sN]
      rw [mul_assoc, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by by_cases hω : ω ∈ E j <;> simp [hω],
      integral_const_mul, integral_finsetSum _ fun j _ ↦ hg.indicator (hE_meas j)]
    exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ integral_indicator (hE_meas j))
  have h_approx_err : ∀ g : α → ℝ, Integrable g ν → |∫ ω in A, ψ ω * g ω ∂ν -
      ∫ ω, sN ω * g ω ∂ν| ≤ (1 / (N : ℝ)) * ∫ ω, |g ω| ∂ν := fun g hg ↦ by
    have hφg_int : Integrable (fun ω ↦ φ ω * g ω) ν :=
      hg.abs.mono' (hφ_meas.aestronglyMeasurable.mul hg.1) (ae_of_all ν fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ_bounds ω).1]
        exact mul_le_of_le_one_left (abs_nonneg _) (hφ_bounds ω).2)
    have hsNg_int : Integrable (fun ω ↦ sN ω * g ω) ν :=
      (hg.abs.const_mul 2).mono' (hsN_meas.aestronglyMeasurable.mul hg.1) (ae_of_all ν fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        have hd := hsN_diff ω
        have h01 := hφ_bounds ω
        have hN1 : 1 / (N : ℝ) ≤ 1 := div_le_one_of_le₀ (Nat.one_le_cast.mpr hN_pos) hN_real_pos.le
        exact mul_le_mul_of_nonneg_right
          (abs_le.mpr ⟨by linarith [(abs_le.mp hd).2], by linarith [(abs_le.mp hd).1]⟩)
          (abs_nonneg _))
    rw [show ∫ ω in A, ψ ω * g ω ∂ν = ∫ ω, φ ω * g ω ∂ν by
      rw [← integral_indicator hA]; congr 1; ext ω; by_cases hω : ω ∈ A <;> simp [φ, hω],
      ← integral_sub hφg_int hsNg_int]
    exact abs_integral_le_integral_abs.trans ((integral_mono (hφg_int.sub hsNg_int).abs
      (hg.abs.const_mul _) fun ω ↦ by
        rw [Pi.sub_apply, ← sub_mul, abs_mul]
        exact mul_le_mul_of_nonneg_right (hsN_diff ω) (abs_nonneg _)).trans_eq
      (integral_const_mul _ _))
  let I_W := internalSetIntegral U ν (fun i ω ↦ ψ ω * X i ω) (fun _ ↦ A)
  let S_W : Germ (U : Filter I) ℝ := fun i ↦ ∫ ω, sN ω * X i ω ∂ν
  have hI_W_ns : I_W ∈ U.nearstandard ℝ :=
    mem_nearstandard_internalSetIntegral_mul U ν hX_meas hX_sint
      (fun ω ↦ by rw [abs_of_nonneg (hψ0 ω)]; exact hψ1 ω) _
  have h_coe_sum : ∀ (s : Finset ℕ) (F : ℕ → I → ℝ),
      (∑ j ∈ s, (F j : Germ (U : Filter I) ℝ)) =
        ((fun i ↦ ∑ j ∈ s, F j i) : Germ (U : Filter I) ℝ) := by
    classical
    exact fun s F ↦ Finset.induction_on s rfl fun _ _ h ih ↦ by
      rw [Finset.sum_insert h, ih, ← Germ.coe_add]
      congr 1
      funext i
      exact (Finset.sum_insert (f := fun j ↦ F j i) h).symm
  have hS_W_eq : S_W = ((1 / (N : ℝ) : ℝ) : Germ (U : Filter I) ℝ) *
      ∑ j ∈ Finset.Icc 1 N, internalSetIntegral U ν X (fun _ ↦ E j) := by
    simp only [internalSetIntegral_def, h_coe_sum]
    exact Germ.coe_eq.mpr (hX_int.mono fun _ ↦ hsN_int_eq _)
  have h_sum_ns : ∀ s : Finset ℕ,
      (∑ j ∈ s, internalSetIntegral U ν X (fun _ ↦ E j)) ∈ U.nearstandard ℝ ∧
      U.st (∑ j ∈ s, internalSetIntegral U ν X (fun _ ↦ E j)) =
        ∑ j ∈ s, U.st (internalSetIntegral U ν X (fun _ ↦ E j)) := by
    classical
    refine fun s ↦ Finset.induction_on s
      ⟨by rw [Finset.sum_empty]; exact (U.nearstandardSubgroup ℝ).zero_mem, by simp⟩
      fun j s hj ih ↦ ?_
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    have hj_ns := hX_sint.mem_nearstandard_internalSetIntegral hX_meas (fun _ ↦ E j)
    exact ⟨(U.nearstandardSubgroup ℝ).add_mem hj_ns ih.1,
      (st_add U hj_ns ih.1).trans (congrArg (U.st _ + ·) ih.2)⟩
  have hS_W_ns : S_W ∈ U.nearstandard ℝ :=
    hS_W_eq ▸ mul_mem_nearstandard_real U (const_mem_nearstandard U _) (h_sum_ns _).1
  have hS_W_st : U.st S_W = ∫ ω, sN ω * Y ω ∂ν := by
    rw [hS_W_eq, st_mul_real U (const_mem_nearstandard U _) (h_sum_ns _).1,
      st_const, (h_sum_ns _).2, hsN_int_eq _ hY_int]
    exact congrArg _ (Finset.sum_congr rfl fun j _ ↦
      st_internalSetIntegral_eq_setIntegral_standardizeRN U ν hX_meas hX_nn hX_sint (hE_meas j))
  have h_diff_W : |I_W - S_W| ≤ (((1 / (N : ℝ)) * C : ℝ) : Germ (U : Filter I) ℝ) := by
    dsimp only [I_W, S_W]
    rw [internalSetIntegral_def, ← Germ.coe_sub, Germ.abs_def, Germ.map_coe]
    refine Germ.coe_le.mpr ((hX_int.and h_l1_bound).mono fun i ⟨hint, hi⟩ ↦ ?_)
    dsimp only [Function.comp_apply, Pi.sub_apply]
    exact (h_approx_err _ hint).trans (mul_le_mul_of_nonneg_left hi (by positivity))
  have hst1 := st_sub U hI_W_ns hS_W_ns ▸ abs_st_le_of_abs_le U h_diff_W
  have hst2 := hS_W_st ▸ h_approx_err _ hY_int
  have htri := abs_sub_comm (∫ ω in A, ψ ω * Y ω ∂ν) (U.st S_W) ▸
    abs_sub_le (U.st I_W) (U.st S_W) (∫ ω in A, ψ ω * Y ω ∂ν)
  have hlt_eps : M_const / (N : ℝ) < ε :=
    (div_lt_iff₀ hN_real_pos).mpr (((div_lt_iff₀ hε).mp hN_gt).trans_eq (mul_comm _ _))
  have hle_M : (1 / (N : ℝ)) * C + (1 / (N : ℝ)) * ∫ ω, |Y ω| ∂ν ≤ M_const / (N : ℝ) := by
    dsimp only [M_const]
    rw [← mul_add, one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right (by linarith) hN_real_pos.le
  rw [Real.dist_eq]
  linarith

/-- Standard part of internal set-expectations weighted by any bounded measurable function
$Z : \alpha \to \mathbb{R}$. -/
theorem st_internalSetIntegral_mul_eq (hX_meas : ∀ᶠ i in (U : Filter I), Measurable (X i))
    (hX_nn : ∀ᶠ i in (U : Filter I), ∀ ω, 0 ≤ X i ω) (hX_sint : IsSIntegrable U ν X)
    {Z : α → ℝ} (hZ_meas : Measurable Z) {M : ℝ} (hZ_bdd : ∀ ω, |Z ω| ≤ M)
    {A : Set α} (hA : MeasurableSet A) :
    U.st (internalSetIntegral U ν (fun i ω ↦ Z ω * X i ω) (fun _ ↦ A)) =
      ∫ ω in A, Z ω * U.standardizeRN ν hX_meas hX_nn hX_sint ω ∂ν := by
  let Y := U.standardizeRN ν hX_meas hX_nn hX_sint
  have hY_int := integrable_standardizeRN U ν hX_meas hX_nn hX_sint
  have hX_int := hX_sint.eventually_integrable hX_meas
  let B : ℝ := max M 0 + 1
  have hB_pos : 0 < B := by positivity
  let ψ : α → ℝ := fun ω ↦ (Z ω + B) / (2 * B)
  have hψ_meas : Measurable ψ := (hZ_meas.add measurable_const).div_const (2 * B)
  have hZ_B : ∀ ω, -B ≤ Z ω ∧ Z ω ≤ B := fun ω ↦
    ⟨by linarith [(abs_le.mp (hZ_bdd ω)).1, le_max_left M 0],
      by linarith [(abs_le.mp (hZ_bdd ω)).2, le_max_left M 0]⟩
  have hψ0 : ∀ ω, 0 ≤ ψ ω := fun ω ↦ div_nonneg (by linarith [(hZ_B ω).1]) (by positivity)
  have hψ1 : ∀ ω, ψ ω ≤ 1 := fun ω ↦ (div_le_one (by positivity)).mpr (by linarith [(hZ_B ω).2])
  have hZ_decomp : ∀ ω (v : ℝ), Z ω * v = (2 * B) * (ψ ω * v) - B * v := fun ω v ↦ by
    dsimp only [ψ]
    field_simp [hB_pos.ne']
    ring
  have h_lin : ∀ g : α → ℝ, Integrable g ν → ∫ ω in A, Z ω * g ω ∂ν =
      (2 * B) * ∫ ω in A, ψ ω * g ω ∂ν - B * ∫ ω in A, g ω ∂ν := fun g hg ↦ by
    have hψg : IntegrableOn (fun ω ↦ ψ ω * g ω) A ν :=
      hg.abs.integrableOn.mono' (hψ_meas.aestronglyMeasurable.mul hg.integrableOn.1)
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hψ0 ω)]
          exact mul_le_of_le_one_left (abs_nonneg _) (hψ1 ω))
    rw [show (fun ω ↦ Z ω * g ω) = fun ω ↦ (2 * B) * (ψ ω * g ω) - B * g ω from
      funext fun ω ↦ hZ_decomp ω (g ω), integral_sub (hψg.const_mul _)
      (hg.integrableOn.const_mul _), integral_const_mul, integral_const_mul]
  have hgerm_eq : internalSetIntegral U ν (fun i ω ↦ Z ω * X i ω) (fun _ ↦ A) =
      ((2 * B : ℝ) : Germ (U : Filter I) ℝ) *
        internalSetIntegral U ν (fun i ω ↦ ψ ω * X i ω) (fun _ ↦ A) -
      (B : Germ (U : Filter I) ℝ) * internalSetIntegral U ν X (fun _ ↦ A) :=
    Germ.coe_eq.mpr (hX_int.mono fun i hint ↦ h_lin (X i) hint)
  have hψ_ns := mem_nearstandard_internalSetIntegral_mul U ν hX_meas hX_sint
    (fun ω ↦ by rw [abs_of_nonneg (hψ0 ω)]; exact hψ1 ω) (fun _ ↦ A)
  have hX_ns := hX_sint.mem_nearstandard_internalSetIntegral hX_meas (fun _ ↦ A)
  rw [hgerm_eq, st_sub U (mul_mem_nearstandard_real U (const_mem_nearstandard U (2 * B)) hψ_ns)
      (mul_mem_nearstandard_real U (const_mem_nearstandard U B) hX_ns),
    st_mul_real U (const_mem_nearstandard U (2 * B)) hψ_ns,
    st_mul_real U (const_mem_nearstandard U B) hX_ns, st_const, st_const,
    st_internalSetIntegral_unit_mul_eq U ν hX_meas hX_nn hX_sint hψ_meas hψ0 hψ1 hA,
    st_internalSetIntegral_eq_setIntegral_standardizeRN U ν hX_meas hX_nn hX_sint hA,
    ← h_lin Y hY_int]

/-- Infinitesimal standardization identity weighted by any bounded measurable function
$Z : \alpha \to \mathbb{R}$. -/
theorem infinitesimallyClose_internalSetIntegral_mul_standardizeRN
    (hX_meas : ∀ᶠ i in (U : Filter I), Measurable (X i))
    (hX_nn : ∀ᶠ i in (U : Filter I), ∀ ω, 0 ≤ X i ω) (hX_sint : IsSIntegrable U ν X)
    {Z : α → ℝ} (hZ_meas : Measurable Z) {M : ℝ} (hZ_bdd : ∀ ω, |Z ω| ≤ M)
    {A : Set α} (hA : MeasurableSet A) :
    U.InfinitesimallyClose (internalSetIntegral U ν (fun i ω ↦ Z ω * X i ω) (fun _ ↦ A))
      ((∫ ω in A, Z ω * U.standardizeRN ν hX_meas hX_nn hX_sint ω ∂ν : ℝ) :
        Germ (U : Filter I) ℝ) :=
  st_internalSetIntegral_mul_eq U ν hX_meas hX_nn hX_sint hZ_meas hZ_bdd hA ▸
    (infinitesimallyClose_st_iff U).mpr
      (mem_nearstandard_internalSetIntegral_mul U ν hX_meas hX_sint hZ_bdd _)

end Ultrafilter

end LoebRadonNikodymDensity

section SubSigmaAlgebraStandardization

open Filter MeasureTheory
open PaperLib.Ultrafilter PaperLib.MeasureTheory
open scoped ENNReal Topology

namespace Ultrafilter

/- Explicit universe variables `u` and `v` decouple the index type `I` from the sample space `α`. -/
universe u v

variable {I : Type u} (U : Ultrafilter I) {α : Type v} {mB : MeasurableSpace α}
  [mα : MeasurableSpace α]

/-- Self-adjointness of conditional expectation against $[0, 1]$-clamped conditional indicators over
any $m_\alpha$-measurable set $A \subseteq \alpha$. -/
theorem setIntegral_condExp_eq_integral_clampedIndicator_mul (hmB : mB ≤ mα) (ν : Measure α)
    [IsFiniteMeasure ν] {f : α → ℝ} (hf : Integrable f ν) {A : Set α} (hA : MeasurableSet A) :
    ∫ ω in A, ν[f | mB] ω ∂ν =
      ∫ ω, max 0 (min 1 (ν[A.indicator (fun _ ↦ (1 : ℝ)) | mB] ω)) * f ω ∂ν := by
  let indA : α → ℝ := A.indicator (fun _ ↦ (1 : ℝ))
  have hindA_int : Integrable indA ν := (integrable_const (1 : ℝ)).indicator hA
  have hφ_nn : 0 ≤ᵐ[ν] ν[indA | mB] :=
    condExp_nonneg (ae_of_all ν fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
  have hφ_le1 : ∀ᵐ ω ∂ν, ν[indA | mB] ω ≤ 1 := condExp_le_nonneg_const zero_le_one
    (ae_of_all ν fun ω ↦ by by_cases hω : ω ∈ A <;> simp [indA, hω])
  let φ : α → ℝ := fun ω ↦ max 0 (min 1 (ν[indA | mB] ω))
  have hclamp_ae : φ =ᵐ[ν] ν[indA | mB] := by
    filter_upwards [hφ_nn, hφ_le1] with ω (h0 : (0 : ℝ) ≤ _) h1
    exact (max_eq_right ((min_eq_right h1).symm ▸ h0)).trans (min_eq_right h1)
  have hφ_measB : Measurable[mB] φ :=
    measurable_const.max (measurable_const.min stronglyMeasurable_condExp.measurable)
  have hφf_int : Integrable (φ * f) ν :=
    hf.abs.mono' ((hφ_measB.mono hmB le_rfl).aestronglyMeasurable.mul hf.1) (ae_of_all ν fun ω ↦ by
      rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_left _ _)]
      exact mul_le_of_le_one_left (abs_nonneg _) (max_le zero_le_one (min_le_left _ _)))
  have hind_mul : indA * ν[f | mB] = A.indicator (ν[f | mB]) := by
    ext ω; by_cases hω : ω ∈ A <;> simp [indA, hω]
  calc ∫ ω in A, ν[f | mB] ω ∂ν
    _ = ∫ ω, (indA * ν[f | mB]) ω ∂ν := by rw [hind_mul, integral_indicator hA]
    _ = ∫ ω, ν[indA * ν[f | mB] | mB] ω ∂ν := (integral_condExp hmB).symm
    _ = ∫ ω, (ν[indA | mB] * ν[f | mB]) ω ∂ν := integral_congr_ae <|
        condExp_mul_of_stronglyMeasurable_right (m := mB) stronglyMeasurable_condExp
          (hind_mul.symm ▸ integrable_condExp.indicator hA) hindA_int
    _ = ∫ ω, (φ * ν[f | mB]) ω ∂ν :=
        integral_congr_ae (by filter_upwards [hclamp_ae] with ω hω; simp [hω])
    _ = ∫ ω, ν[φ * f | mB] ω ∂ν := integral_congr_ae
        (condExp_mul_of_stronglyMeasurable_left hφ_measB.stronglyMeasurable hφf_int hf).symm
    _ = ∫ ω, φ ω * f ω ∂ν := integral_condExp hmB

/-- Nearstandardness of internal Bochner set-expectations of
`PaperLib.MeasureTheory.internalCondExp` for S-integrable families over a general measure $\nu$. -/
theorem mem_nearstandard_internalSetIntegral_internalCondExp (ν : Measure α)
    {X : I → α → ℝ} (hX_meas : ∀ᶠ i in (U : Filter I), Measurable (X i))
    (hX_sint : IsSIntegrable U ν X) (S : I → Set α) :
    internalSetIntegral U ν (PaperLib.MeasureTheory.internalCondExp mB ν X) S ∈
      U.nearstandard ℝ := by
  have h_abs_meas : ∀ᶠ i in (U : Filter I), Measurable (fun ω ↦ |X i ω|) :=
    hX_meas.mono fun _ hm ↦ continuous_abs.measurable.comp hm
  have h_abs_sint : IsSIntegrable U ν (fun i ω ↦ |X i ω|) := hX_sint.abs
  obtain ⟨C, -, hC⟩ := h_abs_sint.exists_abs_internalSetIntegral_le h_abs_meas
  have h_univ := Germ.coe_le.mp (by
    have h := hC (fun _ ↦ Set.univ)
    rwa [internalSetIntegral_def, Germ.abs_def, Germ.map_coe] at h)
  apply mem_nearstandard_real_of_abs_le U (C := C)
  rw [internalSetIntegral_def, Germ.abs_def, Germ.map_coe]
  refine Germ.coe_le.mpr (h_univ.mono fun i hi ↦ ?_)
  dsimp only [Function.comp_apply, PaperLib.MeasureTheory.internalCondExp_apply] at hi ⊢
  rw [Measure.restrict_univ] at hi
  linarith [abs_integral_le_integral_abs (μ := ν.restrict (S i)) (f := ν[X i | mB]),
    setIntegral_le_integral integrable_condExp.abs
      (ae_of_all ν fun ω ↦ abs_nonneg (ν[X i | mB] ω)) (s := S i),
    integral_abs_condExp_le (μ := ν) (m := mB) (X i), le_abs_self (∫ ω, |X i ω| ∂ν)]

/-- Standard part of internal Bochner set-expectations of `PaperLib.MeasureTheory.internalCondExp`
over any $m_\alpha$-measurable set $A \subseteq \alpha$. -/
theorem st_internalSetIntegral_internalCondExp_eq (hmB : mB ≤ mα) (ν : Measure α)
    [IsFiniteMeasure ν] {X : I → α → ℝ} (hX_meas : ∀ᶠ i in (U : Filter I), Measurable (X i))
    (hX_nn : ∀ᶠ i in (U : Filter I), ∀ ω, 0 ≤ X i ω) (hX_sint : IsSIntegrable U ν X)
    {A : Set α} (hA : MeasurableSet A) :
    U.st (internalSetIntegral U ν (PaperLib.MeasureTheory.internalCondExp mB ν X) (fun _ ↦ A)) =
      ∫ ω in A, ν[U.standardizeRN ν hX_meas hX_nn hX_sint | mB] ω ∂ν := by
  let φ : α → ℝ := fun ω ↦ max 0 (min 1 (ν[A.indicator (fun _ ↦ (1 : ℝ)) | mB] ω))
  have hφ_measα : Measurable φ := (measurable_const.max
    (measurable_const.min stronglyMeasurable_condExp.measurable)).mono hmB le_rfl
  have hgerm_eq : internalSetIntegral U ν (PaperLib.MeasureTheory.internalCondExp mB ν X)
        (fun _ ↦ A) =
      internalSetIntegral U ν (fun i ω ↦ φ ω * X i ω) (fun _ ↦ Set.univ) := by
    simp only [internalSetIntegral_def, Measure.restrict_univ]
    exact Germ.coe_eq.mpr
      ((hX_sint.eventually_integrable hX_meas).mono fun _ hi ↦
        setIntegral_condExp_eq_integral_clampedIndicator_mul hmB ν hi hA)
  rw [hgerm_eq, st_internalSetIntegral_unit_mul_eq U ν hX_meas hX_nn hX_sint hφ_measα
      (fun _ ↦ le_max_left _ _) (fun _ ↦ max_le zero_le_one (min_le_left _ _)) MeasurableSet.univ,
    Measure.restrict_univ, ← setIntegral_condExp_eq_integral_clampedIndicator_mul hmB ν
      (integrable_standardizeRN U ν hX_meas hX_nn hX_sint) hA]

/-- Infinitesimal conditional-expectation standardization identity over any $m_\alpha$-measurable
set $A \subseteq \alpha$. -/
theorem infinitesimallyClose_internalSetIntegral_internalCondExp_standardizeRN
    (hmB : mB ≤ mα) (ν : Measure α) [IsFiniteMeasure ν] {X : I → α → ℝ}
    (hX_meas : ∀ᶠ i in (U : Filter I), Measurable (X i))
    (hX_nn : ∀ᶠ i in (U : Filter I), ∀ ω, 0 ≤ X i ω) (hX_sint : IsSIntegrable U ν X)
    {A : Set α} (hA : MeasurableSet A) :
    U.InfinitesimallyClose
      (internalSetIntegral U ν (PaperLib.MeasureTheory.internalCondExp mB ν X) (fun _ ↦ A))
      ((∫ ω in A, ν[U.standardizeRN ν hX_meas hX_nn hX_sint | mB] ω ∂ν : ℝ) :
        Germ (U : Filter I) ℝ) :=
  st_internalSetIntegral_internalCondExp_eq U hmB ν hX_meas hX_nn hX_sint hA ▸
    (infinitesimallyClose_st_iff U).mpr
      (mem_nearstandard_internalSetIntegral_internalCondExp U ν hX_meas hX_sint _)

/-- Sub-$\sigma$-algebra almost-everywhere criterion: if the internal set-expectations of $X$ and
$\nu[X \mid m_B]$ are infinitesimally close over all $m_\alpha$-measurable sets, then
`Ultrafilter.standardizeRN` agrees $\nu$-almost everywhere with its $m_B$-conditional
expectation. -/
theorem standardizeRN_ae_eq_condExp (hmB : mB ≤ mα) (ν : Measure α) [IsFiniteMeasure ν]
    {X : I → α → ℝ} (hX_meas : ∀ᶠ i in (U : Filter I), Measurable (X i))
    (hX_nn : ∀ᶠ i in (U : Filter I), ∀ ω, 0 ≤ X i ω) (hX_sint : IsSIntegrable U ν X)
    (hcond : ∀ A : Set α, MeasurableSet A → U.InfinitesimallyClose
      (internalSetIntegral U ν X (fun _ ↦ A))
      (internalSetIntegral U ν (PaperLib.MeasureTheory.internalCondExp mB ν X) (fun _ ↦ A))) :
    U.standardizeRN ν hX_meas hX_nn hX_sint =ᵐ[ν] ν[U.standardizeRN ν hX_meas hX_nn hX_sint | mB] :=
  Integrable.ae_eq_of_forall_setIntegral_eq _ _
    (integrable_standardizeRN U ν hX_meas hX_nn hX_sint) integrable_condExp fun A hA _ ↦ by
      rw [← st_internalSetIntegral_eq_setIntegral_standardizeRN U ν hX_meas hX_nn hX_sint hA,
        (infinitesimallyClose_iff_st_eq U (hX_sint.mem_nearstandard_internalSetIntegral hX_meas _)
          (mem_nearstandard_internalSetIntegral_internalCondExp U ν hX_meas hX_sint _)).mp
          (hcond A hA), st_internalSetIntegral_internalCondExp_eq U hmB ν hX_meas hX_nn hX_sint hA]

/-- Existence of a genuinely $m_B$-measurable function agreeing $\nu$-almost everywhere with
`Ultrafilter.standardizeRN` when internal set-expectations of $X$ and $\nu[X \mid m_B]$ are
infinitesimally close. -/
theorem exists_measurable_ae_eq_standardizeRN (hmB : mB ≤ mα) (ν : Measure α) [IsFiniteMeasure ν]
    {X : I → α → ℝ} (hX_meas : ∀ᶠ i in (U : Filter I), Measurable (X i))
    (hX_nn : ∀ᶠ i in (U : Filter I), ∀ ω, 0 ≤ X i ω) (hX_sint : IsSIntegrable U ν X)
    (hcond : ∀ A : Set α, MeasurableSet A → U.InfinitesimallyClose
      (internalSetIntegral U ν X (fun _ ↦ A))
      (internalSetIntegral U ν (PaperLib.MeasureTheory.internalCondExp mB ν X) (fun _ ↦ A))) :
    ∃ Z : α → ℝ, Measurable[mB] Z ∧ U.standardizeRN ν hX_meas hX_nn hX_sint =ᵐ[ν] Z :=
  ⟨ν[U.standardizeRN ν hX_meas hX_nn hX_sint | mB], stronglyMeasurable_condExp.measurable,
    standardizeRN_ae_eq_condExp U hmB ν hX_meas hX_nn hX_sint hcond⟩

/-- Literal $m_B$-measurability of `Ultrafilter.standardizeRN` when $m_B$ contains every
$m_\alpha$-measurable $\nu$-null set and internal set-expectations of $X$ and $\nu[X \mid m_B]$ are
infinitesimally close. -/
theorem measurable_standardizeRN_of_null_complete (hmB : mB ≤ mα) (ν : Measure α)
    [IsFiniteMeasure ν] {X : I → α → ℝ} (hX_meas : ∀ᶠ i in (U : Filter I), Measurable (X i))
    (hX_nn : ∀ᶠ i in (U : Filter I), ∀ ω, 0 ≤ X i ω) (hX_sint : IsSIntegrable U ν X)
    (hcond : ∀ A : Set α, MeasurableSet A → U.InfinitesimallyClose
      (internalSetIntegral U ν X (fun _ ↦ A))
      (internalSetIntegral U ν (PaperLib.MeasureTheory.internalCondExp mB ν X) (fun _ ↦ A)))
    (hcomplete : ∀ N : Set α, MeasurableSet N → ν N = 0 → MeasurableSet[mB] N) :
    Measurable[mB] (U.standardizeRN ν hX_meas hX_nn hX_sint) := by
  let Y : α → ℝ := U.standardizeRN ν hX_meas hX_nn hX_sint
  let Z : α → ℝ := ν[Y | mB]
  have hY_measα : Measurable Y := measurable_standardizeRN U ν hX_meas hX_nn hX_sint
  have hZ_measB : Measurable[mB] Z := stronglyMeasurable_condExp.measurable
  have hD_null : ν {ω | Y ω ≠ Z ω} = 0 :=
    standardizeRN_ae_eq_condExp U hmB ν hX_meas hX_nn hX_sint hcond
  have hD_measα : MeasurableSet {ω | Y ω ≠ Z ω} :=
    (measurableSet_eq_fun hY_measα (hZ_measB.mono hmB le_rfl)).compl
  intro (E : Set ℝ) hE
  have hdecomp : Y ⁻¹' E = ((Z ⁻¹' E) \ {ω | Y ω ≠ Z ω}) ∪ ((Y ⁻¹' E) ∩ {ω | Y ω ≠ Z ω}) := by
    ext ω; by_cases hω : Y ω = Z ω <;> simp [Set.mem_preimage, hω]
  rw [hdecomp]
  exact ((hZ_measB hE).diff (hcomplete _ hD_measα hD_null)).union
    (hcomplete _ ((hY_measα hE).inter hD_measα) (measure_mono_null Set.inter_subset_right hD_null))

end Ultrafilter

end SubSigmaAlgebraStandardization
