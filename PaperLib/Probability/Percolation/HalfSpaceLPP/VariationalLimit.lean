module

public import PaperLib.Probability.FunctionalLimit.Modulus
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

import Mathlib.Topology.Algebra.Module.Cardinality
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf

/-!
# Variational Supremum Convergence, Domain Localization, and Slow Decorrelation

This module develops general weak-convergence and tightness transfer tools on compact-interval path
spaces `C(Set.Icc a b, ℝ)` and real-valued random variables across varying probability spaces:

1. **Penalized supremum functional on `C(Set.Icc a b, ℝ)`**: for a bounded penalty
   `g : Set.Icc a b → ℝ`, `penalizedSup g f = ⨆ u, (f u - g u)` is `1`-Lipschitz and continuous in
   the uniform topology, Lipschitz in `g` under the supremum norm, and preserves
   `TendstoInDistribution` under simultaneous path convergence and uniform penalty convergence.
2. **Variational domain-truncation / localization**: if real random variables `Z_N` are bracketed
   almost surely between truncated approximations `Z_N^{(κ)}` and remainder thresholds `R_N^{(κ)}`
   whose upper tails vanish uniformly as `κ → ∞`, and `Z_N^{(κ)} →ᵈ Z^{(κ)}` with pointwise CDF
   convergence of `Z^{(κ)}` to `Z`, then `Z_N →ᵈ Z` (specialized also to
   `Z_N = max Z_N^{(κ)} R_N^{(κ)}`).
3. **Slow decorrelation, vector Slutsky, and modulus-of-continuity comparison**:
   - Ben Arous–Corwin slow decorrelation: if `X_N ≤ Y_N + Z_N` eventually almost surely, both `X_N`
     and `Y_N` converge in distribution to `W`, and `Z_N → 0` in probability, then `Y_N - X_N → 0`
     in probability (without requiring `W` to be atomless).
   - Coordinatewise vector Slutsky transfer on finite products `ι → ℝ`.
   - One- and two-parameter modulus-of-continuity comparison lemmas and an eventual-to-global
     tightness bridge on `C(Set.Icc a b, ℝ)`.

## Main declarations

* `PaperLib.ProbabilityTheory.penalizedSup`, `PaperLib.ProbabilityTheory.penalizedSup_def`,
  `PaperLib.ProbabilityTheory.penalizedSup_const`,
  `PaperLib.ProbabilityTheory.sub_le_penalizedSup`,
  `PaperLib.ProbabilityTheory.penalizedSup_le_iff`,
  `PaperLib.ProbabilityTheory.abs_penalizedSup_sub_le_dist`,
  `PaperLib.ProbabilityTheory.lipschitzWith_one_penalizedSup`,
  `PaperLib.ProbabilityTheory.continuous_penalizedSup`,
  `PaperLib.ProbabilityTheory.abs_penalizedSup_sub_penalizedSup_le`,
  `PaperLib.ProbabilityTheory.abs_penalizedSup_sub_penalizedSup_le_of_le`,
  `PaperLib.ProbabilityTheory.tendstoInDistribution_penalizedSup`.
* `PaperLib.ProbabilityTheory.tendstoInDistribution_of_truncation`,
  `PaperLib.ProbabilityTheory.tendstoInDistribution_of_max_truncation`.
* `PaperLib.ProbabilityTheory.tendsto_prob_sub_zero_of_le_add_tendstoInDistribution`,
  `PaperLib.ProbabilityTheory.tendstoInDistribution_pi_of_sub_tendsto_prob_zero`.
* `PaperLib.ProbabilityTheory.modulus_tightness_of_le_add_param`,
  `PaperLib.ProbabilityTheory.modulus_tightness_of_le_add`,
  `PaperLib.ProbabilityTheory.isTightMeasureSet_continuousMap_Icc_of_eventually_modulus`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

private lemma measureReal_mono_ae_union {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {A B C : Set Ω} (h : ∀ᵐ ω ∂μ, ω ∈ A → ω ∈ B ∨ ω ∈ C) :
    μ.real A ≤ μ.real B + μ.real C := by
  have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ B, measure_ne_top μ C⟩)
    ((measure_mono_ae (show A ≤ᵐ[μ] B ∪ C from h)).trans (measure_union_le B C))
  rwa [ENNReal.toReal_add (measure_ne_top μ B) (measure_ne_top μ C)] at hto

/-! ### Penalized supremum functional on `C(Set.Icc a b, ℝ)` -/

section PenalizedSup

variable {a b : ℝ}

/-- Penalized supremum functional `f ↦ ⨆ u ∈ [a, b], (f u - g u)` on `C(Set.Icc a b, ℝ)`. -/
noncomputable def penalizedSup (g : Set.Icc a b → ℝ) (f : C(Set.Icc a b, ℝ)) : ℝ :=
  ⨆ u : Set.Icc a b, (f u - g u)

/-- Definitional expansion of `PaperLib.ProbabilityTheory.penalizedSup`. -/
theorem penalizedSup_def (g : Set.Icc a b → ℝ) (f : C(Set.Icc a b, ℝ)) :
    penalizedSup g f = ⨆ u : Set.Icc a b, (f u - g u) := by rfl

private lemma bddAbove_range_sub_of_bounded {g : Set.Icc a b → ℝ}
    (hg : ∃ M, ∀ u, |g u| ≤ M) (f : C(Set.Icc a b, ℝ)) :
    BddAbove (Set.range fun u : Set.Icc a b ↦ f u - g u) := by
  obtain ⟨M, hM⟩ := hg; obtain ⟨C, hC⟩ := (isCompact_range f.continuous).bddAbove
  exact ⟨C + M, by rintro _ ⟨u, rfl⟩; linarith [hC (Set.mem_range_self u), (abs_le.mp (hM u)).1]⟩

/-- Evaluating `f u - g u` at any point `u ∈ [a, b]` is bounded above by `penalizedSup g f` when
`g` is bounded. -/
theorem sub_le_penalizedSup {g : Set.Icc a b → ℝ}
    (hg : ∃ M, ∀ u, |g u| ≤ M) (f : C(Set.Icc a b, ℝ)) (u : Set.Icc a b) :
    f u - g u ≤ penalizedSup g f := le_ciSup (bddAbove_range_sub_of_bounded hg f) u

/-- On a nonempty compact interval `[a, b]` with bounded penalty `g`, `penalizedSup g f ≤ c` holds
iff `f u - g u ≤ c` for all `u ∈ [a, b]`. -/
theorem penalizedSup_le_iff (hab : a ≤ b) {g : Set.Icc a b → ℝ}
    (hg : ∃ M, ∀ u, |g u| ≤ M) (f : C(Set.Icc a b, ℝ)) (c : ℝ) :
    penalizedSup g f ≤ c ↔ ∀ u : Set.Icc a b, f u - g u ≤ c := by
  have : Nonempty (Set.Icc a b) := ⟨⟨a, Set.left_mem_Icc.mpr hab⟩⟩
  exact ⟨fun h u ↦ (sub_le_penalizedSup hg f u).trans h, fun h ↦ ciSup_le h⟩

/-- On a nonempty compact interval `[a, b]`, the penalized supremum of a constant function `d` with
constant penalty `c` equals `d - c`. -/
@[simp]
theorem penalizedSup_const (hab : a ≤ b) (c d : ℝ) :
    penalizedSup (fun _ : Set.Icc a b ↦ c) (ContinuousMap.const (Set.Icc a b) d) = d - c := by
  have : Nonempty (Set.Icc a b) := ⟨⟨a, Set.left_mem_Icc.mpr hab⟩⟩
  rw [penalizedSup_def]; exact ciSup_const (ι := Set.Icc a b) (a := d - c)

private lemma penalizedSup_le_add_dist (hab : a ≤ b) {g : Set.Icc a b → ℝ}
    (hg : ∃ M, ∀ u, |g u| ≤ M) (f₁ f₂ : C(Set.Icc a b, ℝ)) :
    penalizedSup g f₁ ≤ penalizedSup g f₂ + dist f₁ f₂ := by
  rw [penalizedSup_le_iff hab hg]; intro u
  have hdist : |f₁ u - f₂ u| ≤ dist f₁ f₂ := by
    simpa only [Real.dist_eq] using ContinuousMap.dist_apply_le_dist (f := f₁) (g := f₂) u
  linarith [(abs_le.mp hdist).2, sub_le_penalizedSup hg f₂ u]

/-- On a nonempty compact interval `[a, b]` with bounded penalty `g`, `penalizedSup g` is
`1`-Lipschitz in the uniform metric: `|penalizedSup g f₁ - penalizedSup g f₂| ≤ dist f₁ f₂`. -/
theorem abs_penalizedSup_sub_le_dist (hab : a ≤ b) {g : Set.Icc a b → ℝ}
    (hg : ∃ M, ∀ u, |g u| ≤ M) (f₁ f₂ : C(Set.Icc a b, ℝ)) :
    |penalizedSup g f₁ - penalizedSup g f₂| ≤ dist f₁ f₂ :=
  abs_sub_le_iff.mpr ⟨by linarith [penalizedSup_le_add_dist hab hg f₁ f₂],
    by linarith [dist_comm f₂ f₁ ▸ penalizedSup_le_add_dist hab hg f₂ f₁]⟩

/-- For `a ≤ b` and bounded `g : Set.Icc a b → ℝ`, `penalizedSup g` is `1`-Lipschitz on
`C(Set.Icc a b, ℝ)`. -/
theorem lipschitzWith_one_penalizedSup (hab : a ≤ b) {g : Set.Icc a b → ℝ}
    (hg : ∃ M, ∀ u, |g u| ≤ M) : LipschitzWith 1 (penalizedSup g) :=
  LipschitzWith.of_dist_le_mul fun f₁ f₂ ↦ by
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
      abs_penalizedSup_sub_le_dist hab hg f₁ f₂

/-- For `a ≤ b` and bounded `g : Set.Icc a b → ℝ`, `penalizedSup g : C(Set.Icc a b, ℝ) → ℝ` is
continuous. -/
@[continuity, fun_prop]
theorem continuous_penalizedSup (hab : a ≤ b) {g : Set.Icc a b → ℝ}
    (hg : ∃ M, ∀ u, |g u| ≤ M) :
    Continuous (penalizedSup g) :=
  (lipschitzWith_one_penalizedSup hab hg).continuous

private lemma penalizedSup_le_add_iSup_abs (hab : a ≤ b) {g₁ g₂ : Set.Icc a b → ℝ}
    (hg₁ : ∃ M, ∀ u, |g₁ u| ≤ M) (hg₂ : ∃ M, ∀ u, |g₂ u| ≤ M) (f : C(Set.Icc a b, ℝ)) :
    penalizedSup g₁ f ≤ penalizedSup g₂ f + ⨆ u : Set.Icc a b, |g₁ u - g₂ u| := by
  obtain ⟨M₁, hM₁⟩ := hg₁
  obtain ⟨M₂, hM₂⟩ := hg₂
  have hbdd : BddAbove (Set.range fun u : Set.Icc a b ↦ |g₁ u - g₂ u|) :=
    ⟨M₁ + M₂, by rintro _ ⟨u, rfl⟩; exact (abs_sub _ _).trans (add_le_add (hM₁ u) (hM₂ u))⟩
  rw [penalizedSup_le_iff hab ⟨M₁, hM₁⟩]
  intro u
  have h2 : g₂ u - g₁ u ≤ |g₁ u - g₂ u| := abs_sub_comm (g₂ u) (g₁ u) ▸ le_abs_self (g₂ u - g₁ u)
  linarith [sub_le_penalizedSup ⟨M₂, hM₂⟩ f u, le_ciSup hbdd u]

/-- On a nonempty compact interval `[a, b]`, changing a bounded penalty from `g₁` to `g₂` perturbs
`penalizedSup` by at most `⨆ u, |g₁ u - g₂ u|`. -/
theorem abs_penalizedSup_sub_penalizedSup_le (hab : a ≤ b) {g₁ g₂ : Set.Icc a b → ℝ}
    (hg₁ : ∃ M, ∀ u, |g₁ u| ≤ M) (hg₂ : ∃ M, ∀ u, |g₂ u| ≤ M) (f : C(Set.Icc a b, ℝ)) :
    |penalizedSup g₁ f - penalizedSup g₂ f| ≤ ⨆ u : Set.Icc a b, |g₁ u - g₂ u| := by
  rw [abs_sub_le_iff]
  refine ⟨by linarith [penalizedSup_le_add_iSup_abs hab hg₁ hg₂ f], ?_⟩
  have hcomm : (⨆ u : Set.Icc a b, |g₂ u - g₁ u|) = ⨆ u : Set.Icc a b, |g₁ u - g₂ u| := by
    congr 1; ext u; exact abs_sub_comm (g₂ u) (g₁ u)
  linarith [hcomm ▸ penalizedSup_le_add_iSup_abs hab hg₂ hg₁ f]

/-- Pointwise-bound form of `abs_penalizedSup_sub_penalizedSup_le`: if `|g₁ u - g₂ u| ≤ ε` for all
`u ∈ [a, b]`, then `|penalizedSup g₁ f - penalizedSup g₂ f| ≤ ε`. -/
theorem abs_penalizedSup_sub_penalizedSup_le_of_le (hab : a ≤ b) {g₁ g₂ : Set.Icc a b → ℝ}
    (hg₁ : ∃ M, ∀ u, |g₁ u| ≤ M) (hg₂ : ∃ M, ∀ u, |g₂ u| ≤ M) {ε : ℝ}
    (hε : ∀ u : Set.Icc a b, |g₁ u - g₂ u| ≤ ε) (f : C(Set.Icc a b, ℝ)) :
    |penalizedSup g₁ f - penalizedSup g₂ f| ≤ ε := by
  have : Nonempty (Set.Icc a b) := ⟨⟨a, Set.left_mem_Icc.mpr hab⟩⟩
  exact (abs_penalizedSup_sub_penalizedSup_le hab hg₁ hg₂ f).trans (ciSup_le hε)

end PenalizedSup

/-! ### Weak convergence of penalized suprema and variational localization -/

section VaryingSpaces

variable {ι Ω' : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {μ : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
  [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ'] {l : Filter ι}

private lemma tendstoInDistribution_of_dist_prob_zero {E : Type*} [l.IsCountablyGenerated]
    [PseudoMetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {X Y : (i : ι) → Ω i → E} {Z : Ω' → E}
    (hXZ : TendstoInDistribution X l Z μ μ') (hY : ∀ i, AEMeasurable (Y i) (μ i))
    (hdist : ∀ ε > 0, Tendsto (fun i ↦ (μ i).real {ω | ε ≤ dist (Y i ω) (X i ω)}) l (𝓝 0)) :
    TendstoInDistribution Y l Z μ μ' := by
  by_cases hE : IsEmpty E
  · exact absurd (by rw [← measure_univ (μ := μ'), Set.eq_empty_of_forall_notMem
      (s := (Set.univ : Set Ω')) fun ω' _ ↦ hE.false (Z ω'), measure_empty] : (1 : ℝ≥0∞) = 0)
      one_ne_zero
  obtain ⟨x₀⟩ := not_isEmpty_iff.mp hE
  have hX := hXZ.forall_aemeasurable
  refine ⟨hY, hXZ.aemeasurable_limit, tendsto_iff_forall_lipschitz_integral_tendsto.mpr ?_⟩
  rintro F ⟨M, hF_bdd⟩ ⟨L, hF_lip⟩
  rcases eq_zero_or_pos L with rfl | hL
  · obtain ⟨c, hc⟩ : ∃ c, ∀ x, F x = c :=
      ⟨F x₀, fun x ↦ dist_le_zero.mp (by simpa using hF_lip.dist_le_mul x x₀)⟩
    simp_rw [ProbabilityMeasure.coe_mk, funext hc, integral_const, probReal_univ, one_smul]
    exact tendsto_const_nhds
  have hL_pos : 0 < (L : ℝ) := NNReal.coe_pos.mpr hL
  have hXZ_int : Tendsto (fun i ↦ ∫ x, F x ∂((μ i).map (X i))) l
      (𝓝 (∫ x, F x ∂(μ'.map Z))) := by
    simpa only [ProbabilityMeasure.coe_mk] using
      (tendsto_iff_forall_lipschitz_integral_tendsto.mp hXZ.tendsto) F ⟨M, hF_bdd⟩ ⟨L, hF_lip⟩
  rw [Metric.tendsto_nhds]; intro ε hε
  let δ : ℝ := ε / (2 * (L : ℝ))
  have h_le (i : ι) : |∫ x, F x ∂((μ i).map (Y i)) - ∫ x, F x ∂(μ'.map Z)| ≤
      ε / 2 + M * (μ i).real {ω | δ ≤ dist (Y i ω) (X i ω)} +
        |∫ x, F x ∂((μ i).map (X i)) - ∫ x, F x ∂(μ'.map Z)| := by
    refine (abs_sub_le _ (∫ x, F x ∂((μ i).map (X i))) _).trans (add_le_add ?_ le_rfl)
    have h_int {W : Ω i → E} (hW : AEMeasurable W (μ i)) : Integrable (fun ω ↦ F (W ω)) (μ i) :=
      Integrable.of_bound (hF_lip.continuous.measurable.comp_aemeasurable hW).aestronglyMeasurable
        (‖F x₀‖ + M) (ae_of_all _ fun ω ↦ by
          simp only [Real.norm_eq_abs]
          linarith [Real.dist_eq (F (W ω)) (F x₀) ▸ hF_bdd (W ω) x₀,
            abs_sub_abs_le_abs_sub (F (W ω)) (F x₀)])
    have h_diff := ((h_int (hY i)).sub (h_int (hX i))).norm
    have hS : NullMeasurableSet {ω | dist (Y i ω) (X i ω) < δ} (μ i) :=
      nullMeasurableSet_lt (continuous_dist.measurable.comp_aemeasurable ((hY i).prodMk (hX i)))
        aemeasurable_const
    rw [integral_map (hY i) hF_lip.continuous.aestronglyMeasurable,
      integral_map (hX i) hF_lip.continuous.aestronglyMeasurable,
      ← integral_sub (h_int (hY i)) (h_int (hX i)), ← Real.norm_eq_abs]
    calc
      ‖∫ ω, F (Y i ω) - F (X i ω) ∂(μ i)‖ ≤ ∫ ω, |F (Y i ω) - F (X i ω)| ∂(μ i) := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun ω ↦ F (Y i ω) - F (X i ω))
      _ = (∫ ω in {ω | dist (Y i ω) (X i ω) < δ}, |F (Y i ω) - F (X i ω)| ∂(μ i)) +
            ∫ ω in {ω | δ ≤ dist (Y i ω) (X i ω)}, |F (Y i ω) - F (X i ω)| ∂(μ i) := by
        rw [show {ω | δ ≤ dist (Y i ω) (X i ω)} = {ω | dist (Y i ω) (X i ω) < δ}ᶜ by
          ext ω; simp [not_lt]]
        exact (integral_add_compl₀ hS h_diff).symm
      _ ≤ (∫ _ in {ω | dist (Y i ω) (X i ω) < δ}, (ε / 2) ∂(μ i)) +
            ∫ _ in {ω | δ ≤ dist (Y i ω) (X i ω)}, M ∂(μ i) :=
        add_le_add (setIntegral_mono_on₀ h_diff.integrableOn integrableOn_const hS fun ω hω ↦
            (Real.dist_eq _ _ ▸ hF_lip.dist_le_mul (Y i ω) (X i ω)).trans
              ((mul_le_mul_of_nonneg_left (le_of_lt hω) hL_pos.le).trans_eq
                (by dsimp [δ]; field_simp [hL_pos.ne'])))
          (setIntegral_mono h_diff.integrableOn integrableOn_const fun ω ↦ by
            simpa only [Real.dist_eq] using hF_bdd (Y i ω) (X i ω))
      _ ≤ ε / 2 + M * (μ i).real {ω | δ ≤ dist (Y i ω) (X i ω)} := by
        simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply, Set.univ_inter,
          smul_eq_mul]
        nlinarith [measureReal_le_one (μ := μ i) (s := {ω | dist (Y i ω) (X i ω) < δ})]
  have h_rem : Tendsto (fun i ↦ M * (μ i).real {ω | δ ≤ dist (Y i ω) (X i ω)} +
      |∫ x, F x ∂((μ i).map (X i)) - ∫ x, F x ∂(μ'.map Z)|) l (𝓝 0) := by
    simpa using ((hdist δ (by positivity)).const_mul M).add
      (tendsto_iff_norm_sub_tendsto_zero.mp hXZ_int)
  filter_upwards [h_rem.eventually (gt_mem_nhds (half_pos hε))] with i hi
  simp only [ProbabilityMeasure.coe_mk, Real.dist_eq]; linarith [h_le i]

/-- **Weak convergence of penalized suprema**: if random paths `X i : Ω i → C(Set.Icc a b, ℝ)`
converge in distribution along a countably generated filter `l` to `X' : Ω' → C(Set.Icc a b, ℝ)`,
each penalty `gN i` and the limit penalty `g` are bounded on `[a, b]`, and `gN i → g` uniformly on
`[a, b]`, then `penalizedSup (gN i) (X i ω)` converges in distribution to
`penalizedSup g (X' ω')`. -/
theorem tendstoInDistribution_penalizedSup [l.IsCountablyGenerated] {a b : ℝ} (hab : a ≤ b)
    {X : (i : ι) → Ω i → C(Set.Icc a b, ℝ)} {X' : Ω' → C(Set.Icc a b, ℝ)}
    {gN : ι → Set.Icc a b → ℝ} {g : Set.Icc a b → ℝ}
    (hX : TendstoInDistribution X l X' μ μ')
    (hg : ∃ M, ∀ u, |g u| ≤ M) (hgN : ∀ i, ∃ M, ∀ u, |gN i u| ≤ M)
    (hgunif : ∀ ε > 0, ∀ᶠ i in l, ∀ u : Set.Icc a b, |gN i u - g u| ≤ ε) :
    TendstoInDistribution (fun i ω ↦ penalizedSup (gN i) (X i ω)) l
      (fun ω' ↦ penalizedSup g (X' ω')) μ μ' := by
  have hbase : TendstoInDistribution (fun i ↦ penalizedSup g ∘ X i) l (penalizedSup g ∘ X') μ μ' :=
    hX.continuous_comp (g := penalizedSup g) (continuous_penalizedSup hab hg)
  refine tendstoInDistribution_of_dist_prob_zero hbase
    (fun i ↦ (continuous_penalizedSup hab (hgN i)).measurable.comp_aemeasurable
      (hX.forall_aemeasurable i)) fun ε hε ↦ tendsto_const_nhds.congr' ?_
  filter_upwards [hgunif (ε / 2) (half_pos hε)] with i hi
  have hempty : {ω | ε ≤ dist (penalizedSup (gN i) (X i ω)) (penalizedSup g (X i ω))} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le, Real.dist_eq]
    exact (abs_penalizedSup_sub_penalizedSup_le_of_le hab (hgN i) hg hi (X i ω)).trans_lt
      (half_lt_self hε)
  simp [hempty]

/-- **Variational domain-truncation / localization theorem**: if real random variables `Z i` on
varying probability spaces `(Ω i, μ i)` are eventually almost surely bracketed between truncated
approximations `Ztrunc κ i` and remainder thresholds `R κ i` whose upper tails vanish uniformly as
`κ → ∞`, each `Ztrunc κ` converges in distribution to `Zlim κ`, and the CDFs of `Zlim κ` converge
pointwise to the CDF of `Z'`, then `Z i` converges in distribution to `Z'` along `l`. -/
theorem tendstoInDistribution_of_truncation [l.IsCountablyGenerated]
    {Z : (i : ι) → Ω i → ℝ} {Z' : Ω' → ℝ}
    {Ztrunc : ℕ → (i : ι) → Ω i → ℝ} {R : ℕ → (i : ι) → Ω i → ℝ} {Zlim : ℕ → Ω' → ℝ}
    (hZ : ∀ i, AEMeasurable (Z i) (μ i)) (hZ' : AEMeasurable Z' μ')
    (hbracket : ∀ κ, ∀ᶠ i in l, ∀ᵐ ω ∂μ i,
      Ztrunc κ i ω ≤ Z i ω ∧ (∀ s : ℝ, Ztrunc κ i ω ≤ s → R κ i ω ≤ s → Z i ω ≤ s))
    (hR : ∀ s : ℝ, ∀ ε > 0, ∃ κ₀, ∀ κ ≥ κ₀, ∀ᶠ i in l, (μ i).real {ω | s < R κ i ω} ≤ ε)
    (hconv : ∀ κ, TendstoInDistribution (Ztrunc κ) l (Zlim κ) μ μ')
    (hlim : ∀ s : ℝ, Tendsto (fun κ ↦ μ'.real {ω | Zlim κ ω ≤ s}) atTop
      (𝓝 (μ'.real {ω | Z' ω ≤ s}))) :
    TendstoInDistribution Z l Z' μ μ' := by
  let D : Set ℝ := (⋃ κ : ℕ, {s : ℝ | ¬ ContinuousAt (cdf (μ'.map (Zlim κ))) s})ᶜ
  have hD_dense : Dense D := Set.Countable.dense_compl ℝ <|
    Set.countable_iUnion fun κ ↦ (cdf (μ'.map (Zlim κ))).mono.countable_not_continuousAt
  refine TendstoInDistribution.of_tendsto_cdf_of_dense hZ hZ' hD_dense fun s hsD ↦ ?_
  have hcont (κ : ℕ) : ContinuousAt (cdf (μ'.map (Zlim κ))) s :=
    by_contra fun hnot ↦ hsD (Set.mem_iUnion.mpr ⟨κ, hnot⟩)
  rw [Metric.tendsto_nhds]; intro ε hε
  have hlim_cdf : Tendsto (fun κ ↦ cdf (μ'.map (Zlim κ)) s) atTop (𝓝 (cdf (μ'.map Z') s)) := by
    have heq1 : (fun κ ↦ cdf (μ'.map (Zlim κ)) s) = fun κ ↦ μ'.real {ω | Zlim κ ω ≤ s} :=
      funext fun κ ↦ Measure.cdf_map μ' (Zlim κ) (hconv κ).aemeasurable_limit s
    rw [heq1, Measure.cdf_map μ' Z' hZ' s]; exact hlim s
  obtain ⟨κ₁, hκ₁⟩ :=
    eventually_atTop.mp ((Metric.tendsto_nhds.mp hlim_cdf) (ε / 3) (by positivity))
  obtain ⟨κ₂, hκ₂⟩ := hR s (ε / 3) (by positivity)
  let κ : ℕ := max κ₁ κ₂
  have hκ_lim : |cdf (μ'.map (Zlim κ)) s - cdf (μ'.map Z') s| < ε / 3 := by
    simpa only [Real.dist_eq] using hκ₁ κ (le_max_left κ₁ κ₂)
  have hκ_conv : ∀ᶠ i in l,
      |cdf ((μ i).map (Ztrunc κ i)) s - cdf (μ'.map (Zlim κ)) s| < ε / 3 := by
    simpa only [Real.dist_eq] using
      (Metric.tendsto_nhds.mp ((hconv κ).tendsto_cdf_of_continuousAt (hcont κ)))
        (ε / 3) (by positivity)
  filter_upwards [hbracket κ, hκ₂ κ (le_max_right κ₁ κ₂), hκ_conv] with i hbr hRi hci
  have hFZ := Measure.cdf_map (μ i) (Z i) (hZ i) s
  have hFZt := Measure.cdf_map (μ i) (Ztrunc κ i) ((hconv κ).forall_aemeasurable i) s
  have hupper : cdf ((μ i).map (Z i)) s ≤ cdf ((μ i).map (Ztrunc κ i)) s := by
    rw [hFZ, hFZt, measureReal_def, measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top (μ i) _)
      (measure_mono_ae (hbr.mono fun ω hω (hZle : Z i ω ≤ s) ↦ hω.1.trans hZle))
  have hlower : cdf ((μ i).map (Ztrunc κ i)) s ≤
      cdf ((μ i).map (Z i)) s + (μ i).real {ω | s < R κ i ω} := by
    rw [hFZ, hFZt]
    refine measureReal_mono_ae_union (hbr.mono fun ω hω (htle : Ztrunc κ i ω ≤ s) ↦ ?_)
    by_cases hRs : R κ i ω ≤ s
    · exact Or.inl (hω.2 s htle hRs)
    · exact Or.inr (lt_of_not_ge hRs)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [(abs_lt.mp hci).1, (abs_lt.mp hci).2,
    (abs_lt.mp hκ_lim).1, (abs_lt.mp hκ_lim).2]

/-- Specialization of `tendstoInDistribution_of_truncation` to the canonical decomposition
`Z i ω = max (Ztrunc κ i ω) (R κ i ω)` and `Z' ω' = max (Zlim κ ω') (Rlim κ ω')` with vanishing
remainder tails. -/
theorem tendstoInDistribution_of_max_truncation [l.IsCountablyGenerated]
    {Z : (i : ι) → Ω i → ℝ} {Z' : Ω' → ℝ}
    {Ztrunc : ℕ → (i : ι) → Ω i → ℝ} {R : ℕ → (i : ι) → Ω i → ℝ}
    {Zlim : ℕ → Ω' → ℝ} {Rlim : ℕ → Ω' → ℝ}
    (hZ : ∀ i, AEMeasurable (Z i) (μ i)) (hZ' : AEMeasurable Z' μ')
    (hmax : ∀ κ, ∀ᶠ i in l, ∀ᵐ ω ∂μ i, Z i ω = max (Ztrunc κ i ω) (R κ i ω))
    (hmax' : ∀ κ, ∀ᵐ ω' ∂μ', Z' ω' = max (Zlim κ ω') (Rlim κ ω'))
    (hR : ∀ s : ℝ, ∀ ε > 0, ∃ κ₀, ∀ κ ≥ κ₀, ∀ᶠ i in l, (μ i).real {ω | s < R κ i ω} ≤ ε)
    (hR' : ∀ s : ℝ, Tendsto (fun κ ↦ μ'.real {ω' | s < Rlim κ ω'}) atTop (𝓝 0))
    (hconv : ∀ κ, TendstoInDistribution (Ztrunc κ) l (Zlim κ) μ μ') :
    TendstoInDistribution Z l Z' μ μ' := by
  refine tendstoInDistribution_of_truncation hZ hZ'
    (fun κ ↦ (hmax κ).mono fun i hi ↦ hi.mono fun ω hω ↦
      ⟨hω ▸ le_max_left _ _, fun s h1 h2 ↦ hω ▸ max_le h1 h2⟩) hR hconv fun s ↦ ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun _ ↦ μ'.real {ω | Z' ω ≤ s})
    (h := fun κ ↦ μ'.real {ω | Z' ω ≤ s} + μ'.real {ω' | s < Rlim κ ω'})
    tendsto_const_nhds (by simpa only [add_zero] using (hR' s).const_add _)
    (fun κ ↦ by
      rw [measureReal_def, measureReal_def]
      refine ENNReal.toReal_mono (measure_ne_top μ' _)
        (measure_mono_ae ((hmax' κ).mono fun ω hω (hle : Z' ω ≤ s) ↦ ?_))
      exact show Zlim κ ω ≤ s from (le_max_left _ _).trans (hω ▸ hle))
    (fun κ ↦ measureReal_mono_ae_union ((hmax' κ).mono fun ω hω (hle : Zlim κ ω ≤ s) ↦ by
      by_cases hRs : Rlim κ ω ≤ s
      · exact Or.inl (show Z' ω ≤ s from hω ▸ max_le hle hRs)
      · exact Or.inr (lt_of_not_ge hRs)))

/-! ### Slow decorrelation and vector Slutsky -/

private lemma exists_grid_continuousAt_cdf (ν : Measure ℝ)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ (m : ℕ) (x : Fin (m + 1) → ℝ),
      (∀ k, ContinuousAt (cdf ν) (x k)) ∧ cdf ν (x 0) < δ ∧ 1 - cdf ν (x (Fin.last m)) < δ ∧
      (∀ k : Fin m, x k.succ - x k.castSucc < ε) := by
  have hC : Dense {t : ℝ | ContinuousAt (cdf ν) t} := by
    simpa only [Set.compl_ofPred, not_not] using
      (cdf ν).mono.countable_not_continuousAt.dense_compl ℝ
  obtain ⟨A, hA⟩ := eventually_atBot.mp ((tendsto_cdf_atBot ν).eventually (gt_mem_nhds hδ))
  obtain ⟨B', hB'⟩ := eventually_atTop.mp
    ((tendsto_cdf_atTop ν).eventually (lt_mem_nhds (by linarith : 1 - δ < 1)))
  let B : ℝ := max (A + 1) B'
  have hAB : A < B := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hFB : 1 - cdf ν B < δ := by
    linarith [(monotone_cdf ν) (le_max_right (A + 1) B'), hB' B' le_rfl]
  let stepMax : ℝ := min (ε / 2) 1
  have hstepMax_pos : 0 < stepMax := lt_min (half_pos hε) zero_lt_one
  obtain ⟨m, hm⟩ := exists_nat_gt ((B - A + 2) / stepMax)
  have hm_pos : 0 < m := by
    by_contra hm0
    have hpos : 0 < (B - A + 2) / stepMax := by positivity
    rw [Nat.eq_zero_of_not_pos hm0, Nat.cast_zero] at hm; linarith
  let h : ℝ := (B - A + 2) / (m : ℝ)
  have hh_pos : 0 < h := by positivity
  have hh_lt : h < stepMax := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hm_pos)]; linarith [(div_lt_iff₀ hstepMax_pos).mp hm]
  have hpick (k : Fin (m + 1)) : ∃ t : ℝ,
      t ∈ Set.Ioo (A - 1 + (k : ℝ) * h) (A - 1 + (k : ℝ) * h + h / 2) ∧
        ContinuousAt (cdf ν) t :=
    hC.inter_open_nonempty _ isOpen_Ioo (Set.nonempty_Ioo.mpr (by linarith))
  choose x hxI hxC using hpick
  refine ⟨m, x, hxC, ?_, ?_, fun k ↦ ?_⟩
  · have hx0 : x 0 ≤ A := by
      have h0 := (hxI 0).2
      simp only [Fin.val_zero, Nat.cast_zero, zero_mul, add_zero] at h0
      linarith [hh_lt.trans_le (min_le_right _ _)]
    exact ((monotone_cdf ν) hx0).trans_lt (hA A le_rfl)
  · have hxm : B ≤ x (Fin.last m) := by
      have hm1 := (hxI (Fin.last m)).1
      have hmh : (m : ℝ) * h = B - A + 2 := by
        dsimp only [h]; field_simp [(Nat.cast_pos.mpr hm_pos).ne']
      simp only [Fin.val_last] at hm1; linarith
    linarith [(monotone_cdf ν) hxm]
  · have hk1 := (hxI k.castSucc).1; have hks2 := (hxI k.succ).2
    simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one] at hk1 hks2
    linarith [hh_lt.trans_le (min_le_left _ _)]

private lemma measureReal_sdiff_eq_sub_of_ae_subset {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} [IsProbabilityMeasure P] {A B : Set Ω₀}
    (hA : NullMeasurableSet A P) (hB : NullMeasurableSet B P) (hBA : ∀ᵐ ω ∂P, ω ∈ B → ω ∈ A) :
    P.real (A \ B) = P.real A - P.real B := by
  have hAe : A ∩ B =ᵐ[P] B := hBA.mono fun _ hω ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨hω h, h⟩⟩
  have hunion : P A = P (A \ B) + P (A ∩ B) := by
    rw [← measure_union₀ (hA.inter hB) disjoint_sdiff_inter.aedisjoint, Set.sdiff_union_inter]
  rw [measure_congr hAe] at hunion
  have hreal : P.real A = P.real (A \ B) + P.real B := by
    rw [measureReal_def, hunion,
      ENNReal.toReal_add (measure_ne_top P (A \ B)) (measure_ne_top P B)]; rfl
  linarith

private lemma tendsto_prob_sub_zero_of_ae_le {X Y : (i : ι) → Ω i → ℝ} {W : Ω' → ℝ}
    (hle : ∀ᶠ i in l, ∀ᵐ ω ∂μ i, X i ω ≤ Y i ω)
    (hX : TendstoInDistribution X l W μ μ') (hY : TendstoInDistribution Y l W μ μ') :
    ∀ ε > 0, Tendsto (fun i ↦ (μ i).real {ω | ε ≤ Y i ω - X i ω}) l (𝓝 0) := by
  intro ε hε
  rw [Metric.tendsto_nhds]; intro δ hδ
  obtain ⟨m, x, hxC, hx0, hxm, hstep⟩ :=
    exists_grid_continuousAt_cdf (μ'.map W) hε (by positivity : (0 : ℝ) < δ / 4)
  have hX_cdf (k : Fin (m + 1)) := hX.tendsto_cdf_of_continuousAt (hxC k)
  have hY_cdf (k : Fin (m + 1)) := hY.tendsto_cdf_of_continuousAt (hxC k)
  let upper (i : ι) : ℝ :=
    cdf ((μ i).map (X i)) (x 0) + (1 - cdf ((μ i).map (X i)) (x (Fin.last m))) +
      ∑ k : Fin m, (cdf ((μ i).map (X i)) (x k.succ) - cdf ((μ i).map (Y i)) (x k.succ))
  have hupper_tendsto :
      Tendsto upper l (𝓝 (cdf (μ'.map W) (x 0) + (1 - cdf (μ'.map W) (x (Fin.last m))) + 0)) := by
    refine ((hX_cdf 0).add (tendsto_const_nhds.sub (hX_cdf (Fin.last m)))).add ?_
    simpa only [sub_self, Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ fun (k : Fin m) _ ↦ (hX_cdf k.succ).sub (hY_cdf k.succ)
  filter_upwards [hle, hupper_tendsto.eventually (gt_mem_nhds (by linarith : _ < δ))] with i hi hup
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hsub : {ω | ε ≤ Y i ω - X i ω} ⊆
      ({ω | X i ω ≤ x 0} ∪ {ω | x (Fin.last m) < X i ω}) ∪
        ⋃ k : Fin m, ({ω | X i ω ≤ x k.succ} \ {ω | Y i ω ≤ x k.succ}) := by
    intro ω hω
    by_cases h0 : X i ω ≤ x 0
    · exact Or.inl (Or.inl h0)
    by_cases hm' : x (Fin.last m) < X i ω
    · exact Or.inl (Or.inr hm')
    refine Or.inr (Set.mem_iUnion.mpr ?_)
    have hex : ∃ n : ℕ, ∃ hn : n < m + 1, X i ω ≤ x ⟨n, hn⟩ :=
      ⟨m, Nat.lt_succ_self m, le_of_not_gt hm'⟩
    classical
    let j := Nat.find hex
    obtain ⟨hj_lt, hj_le⟩ := Nat.find_spec hex
    have hj_pos : 0 < j := by
      by_contra hj0
      exact h0 ((Fin.ext (Nat.eq_zero_of_not_pos hj0) : (⟨j, hj_lt⟩ : Fin (m + 1)) = 0) ▸ hj_le)
    let k : Fin m := ⟨j - 1, by omega⟩
    have hk_succ : k.succ = ⟨j, hj_lt⟩ := by ext; simp [k]; omega
    have hk_gt : x k.castSucc < X i ω := by
      by_contra hnot
      exact Nat.find_min hex (show j - 1 < j by omega) ⟨by omega, le_of_not_gt hnot⟩
    refine ⟨k, hk_succ ▸ hj_le, ?_⟩
    simp only [Set.mem_ofPred_eq, not_le]
    have hYX : ε ≤ Y i ω - X i ω := hω
    linarith [hstep k]
  have hmeas_bound : (μ i).real {ω | ε ≤ Y i ω - X i ω} ≤ upper i := by
    have h1 := (measureReal_mono (μ := μ i) hsub).trans (measureReal_union_le _ _)
    have h2 := measureReal_union_le (μ := μ i) {ω | X i ω ≤ x 0} {ω | x (Fin.last m) < X i ω}
    have h3 := measureReal_iUnion_fintype_le (μ := μ i)
      (fun k : Fin m ↦ {ω | X i ω ≤ x k.succ} \ {ω | Y i ω ≤ x k.succ})
    have hX0 := (Measure.cdf_map (μ i) (X i) (hX.forall_aemeasurable i) (x 0)).symm
    have hXm : (μ i).real {ω | x (Fin.last m) < X i ω} =
        1 - cdf ((μ i).map (X i)) (x (Fin.last m)) := by
      change (μ i).real (X i ⁻¹' Ioi (x (Fin.last m))) = _
      rw [← map_measureReal_apply_of_aemeasurable (hX.forall_aemeasurable i) measurableSet_Ioi,
        Measure.measureReal_Ioi_eq_one_sub_cdf]
    have hdiff (k : Fin m) :
        (μ i).real ({ω | X i ω ≤ x k.succ} \ {ω | Y i ω ≤ x k.succ}) =
          cdf ((μ i).map (X i)) (x k.succ) - cdf ((μ i).map (Y i)) (x k.succ) := by
      change (μ i).real (X i ⁻¹' Iic (x k.succ) \ Y i ⁻¹' Iic (x k.succ)) = _
      rw [measureReal_sdiff_eq_sub_of_ae_subset
          ((hX.forall_aemeasurable i).nullMeasurable measurableSet_Iic)
          ((hY.forall_aemeasurable i).nullMeasurable measurableSet_Iic)
          (hi.mono fun ω hω hYle ↦ hω.trans hYle),
        Measure.cdf_map (μ i) (X i) (hX.forall_aemeasurable i) (x k.succ),
        Measure.cdf_map (μ i) (Y i) (hY.forall_aemeasurable i) (x k.succ)]
    simp only [hdiff] at h3; change (μ i).real {ω | X i ω ≤ x 0} = _ at hX0; rw [hX0, hXm] at h2
    linarith
  exact hmeas_bound.trans_lt hup

/-- **Ben Arous–Corwin slow decorrelation lemma**: if `X i ≤ Y i + Z i` eventually almost surely,
both `X i` and `Y i` converge in distribution along a countably generated filter `l` to the same
real random variable `W`, and `Z i → 0` in probability, then `Y i - X i → 0` in probability. -/
theorem tendsto_prob_sub_zero_of_le_add_tendstoInDistribution [l.IsCountablyGenerated]
    {X Y Z : (i : ι) → Ω i → ℝ} {W : Ω' → ℝ} (hZ : ∀ i, AEMeasurable (Z i) (μ i))
    (hle : ∀ᶠ i in l, ∀ᵐ ω ∂μ i, X i ω ≤ Y i ω + Z i ω)
    (hX : TendstoInDistribution X l W μ μ') (hY : TendstoInDistribution Y l W μ μ')
    (hZ0 : ∀ ε > 0, Tendsto (fun i ↦ (μ i).real {ω | ε ≤ |Z i ω|}) l (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun i ↦ (μ i).real {ω | ε ≤ |Y i ω - X i ω|}) l (𝓝 0) := by
  let Y' : (i : ι) → Ω i → ℝ := fun i ω ↦ Y i ω + Z i ω
  have hY' : TendstoInDistribution Y' l W μ μ' := by
    refine tendstoInDistribution_of_dist_prob_zero hY
      (fun i ↦ (hY.forall_aemeasurable i).add (hZ i)) fun ε hε ↦ (hZ0 ε hε).congr fun i ↦ ?_
    congr 1; ext ω; simp [Y']
  have hpos := tendsto_prob_sub_zero_of_ae_le hle hX hY'
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [add_zero] using (hpos (ε / 2) (half_pos hε)).add (hZ0 (ε / 2) (half_pos hε)))
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hle] with i hi
  refine measureReal_mono_ae_union (hi.mono fun ω hω (habs : ε ≤ |Y i ω - X i ω|) ↦ ?_)
  have hle_add : |Y i ω - X i ω| ≤ (Y' i ω - X i ω) + |Z i ω| := by
    have hdiff : Y i ω - X i ω = (Y' i ω - X i ω) - Z i ω := by dsimp [Y']; ring
    rw [hdiff]; exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (sub_nonneg.mpr hω)])
  by_cases h1 : ε / 2 ≤ Y' i ω - X i ω
  · exact Or.inl h1
  · exact Or.inr (show ε / 2 ≤ |Z i ω| by linarith)

/-- **Coordinatewise vector Slutsky theorem** on finite products `κ → ℝ`: if `X i` converges in
distribution along a countably generated filter `l` to `X'`, each `Y i` is a.e. measurable, and
every coordinate difference `Y i ω j - X i ω j` tends to `0` in probability, then `Y i` converges
in distribution to `X'`. -/
theorem tendstoInDistribution_pi_of_sub_tendsto_prob_zero {κ : Type*} [Finite κ]
    [l.IsCountablyGenerated] {X Y : (i : ι) → Ω i → (κ → ℝ)} {X' : Ω' → (κ → ℝ)}
    (hX : TendstoInDistribution X l X' μ μ') (hY : ∀ i, AEMeasurable (Y i) (μ i))
    (hsub : ∀ j : κ, ∀ ε > 0, Tendsto (fun i ↦ (μ i).real {ω | ε ≤ |Y i ω j - X i ω j|}) l (𝓝 0)) :
    TendstoInDistribution Y l X' μ μ' := by
  have : Fintype κ := Fintype.ofFinite κ
  refine tendstoInDistribution_of_dist_prob_zero hX hY fun ε hε ↦ ?_
  have hsum : Tendsto (fun i ↦ ∑ j : κ, (μ i).real {ω | ε ≤ |Y i ω j - X i ω j|}) l (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ fun j _ ↦ hsub j ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ measureReal_nonneg) fun i ↦ ?_
  have hinc : {ω | ε ≤ dist (Y i ω) (X i ω)} ⊆ ⋃ j : κ, {ω | ε ≤ |Y i ω j - X i ω j|} := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hnot
    exact not_lt.mpr hω <| (dist_pi_lt_iff hε).mpr fun j ↦ by simpa only [Real.dist_eq] using hnot j
  exact (measureReal_mono hinc).trans (measureReal_iUnion_fintype_le _)

end VaryingSpaces

/-! ### Modulus-of-continuity comparison and eventual tightness bridge -/

section ModulusComparison

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {μ : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)] {l : Filter ι}

/-- **Two-parameter modulus-of-continuity comparison lemma**: if `mod i δ ≤ mod' b i δ + D b i`
eventually almost surely for each parameter `b : β`, each `mod' b` satisfies the eventual
modulus-of-continuity tightness criterion, and for every `η > 0, ε > 0` some parameter `b` makes
the tail `(μ i).real {ω | η ≤ D b i ω} ≤ ε` eventually, then `mod` satisfies the eventual modulus
tightness criterion. -/
theorem modulus_tightness_of_le_add_param {β : Type*}
    {mod : (i : ι) → ℝ → Ω i → ℝ} {mod' : β → (i : ι) → ℝ → Ω i → ℝ} {D : β → (i : ι) → Ω i → ℝ}
    (hdom : ∀ b : β, ∀ δ > 0, ∀ᶠ i in l, ∀ᵐ ω ∂μ i, mod i δ ω ≤ mod' b i δ ω + D b i ω)
    (hmod' : ∀ b : β, ∀ η > 0, ∀ ε > 0, ∃ δ > 0,
      ∀ᶠ i in l, (μ i).real {ω | η ≤ mod' b i δ ω} ≤ ε)
    (hD : ∀ η > 0, ∀ ε > 0, ∃ b : β, ∀ᶠ i in l, (μ i).real {ω | η ≤ D b i ω} ≤ ε) :
    ∀ η > 0, ∀ ε > 0, ∃ δ > 0, ∀ᶠ i in l, (μ i).real {ω | η ≤ mod i δ ω} ≤ ε := by
  intro η hη ε hε
  obtain ⟨b, hb⟩ := hD (η / 2) (half_pos hη) (ε / 2) (half_pos hε)
  obtain ⟨δ, hδ, hδ'⟩ := hmod' b (η / 2) (half_pos hη) (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hdom b δ hδ, hδ', hb] with i hdom_i hmod_i hD_i
  have hle : (μ i).real {ω | η ≤ mod i δ ω} ≤
      (μ i).real {ω | η / 2 ≤ mod' b i δ ω} + (μ i).real {ω | η / 2 ≤ D b i ω} :=
    measureReal_mono_ae_union (hdom_i.mono fun ω hω (hηle : η ≤ mod i δ ω) ↦ by
      by_cases h1 : η / 2 ≤ mod' b i δ ω
      · exact Or.inl h1
      · exact Or.inr (show η / 2 ≤ D b i ω by linarith))
  linarith

/-- **One-parameter modulus-of-continuity comparison lemma**: if `mod i δ ≤ mod' i δ + D i`
eventually almost surely, `mod'` satisfies the eventual modulus tightness criterion, and
`D i` has vanishing upper tails in probability, then `mod` satisfies the eventual modulus tightness
criterion. -/
theorem modulus_tightness_of_le_add {mod mod' : (i : ι) → ℝ → Ω i → ℝ} {D : (i : ι) → Ω i → ℝ}
    (hdom : ∀ δ > 0, ∀ᶠ i in l, ∀ᵐ ω ∂μ i, mod i δ ω ≤ mod' i δ ω + D i ω)
    (hmod' : ∀ η > 0, ∀ ε > 0, ∃ δ > 0, ∀ᶠ i in l, (μ i).real {ω | η ≤ mod' i δ ω} ≤ ε)
    (hD : ∀ η > 0, Tendsto (fun i ↦ (μ i).real {ω | η ≤ D i ω}) l (𝓝 0)) :
    ∀ η > 0, ∀ ε > 0, ∃ δ > 0, ∀ᶠ i in l, (μ i).real {ω | η ≤ mod i δ ω} ≤ ε :=
  modulus_tightness_of_le_add_param (β := Unit) (mod' := fun _ ↦ mod') (D := fun _ ↦ D)
    (fun _ ↦ hdom) (fun _ ↦ hmod')
    fun η hη ε hε ↦ ⟨(), ((hD η hη).eventually (gt_mem_nhds (a := ε) hε)).mono fun _ h ↦ h.le⟩

end ModulusComparison

/-- **Eventual-to-global tightness bridge on `C(Set.Icc a b, ℝ)`**: for a sequence of a.e.
measurable continuous paths `X n : Ω n → C(Set.Icc a b, ℝ)` on probability spaces `(Ω n, μ n)`,
tightness of the left-endpoint laws together with the eventual modulus-of-continuity tail condition
implies tightness of the full sequence of path laws on `C(Set.Icc a b, ℝ)`. -/
theorem isTightMeasureSet_continuousMap_Icc_of_eventually_modulus {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {μ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {a b : ℝ} (hab : a ≤ b) {X : (n : ℕ) → Ω n → C(Set.Icc a b, ℝ)}
    (hX : ∀ n, AEMeasurable (X n) (μ n))
    (hleft : IsTightMeasureSet (Set.range fun n ↦
      (μ n).map (fun ω ↦ X n ω ⟨a, Set.left_mem_Icc.mpr hab⟩)))
    (hmod : ∀ η > 0, ∀ ε > 0, ∃ δ > 0,
      ∀ᶠ n in atTop, (μ n).real {ω | η ≤ (X n ω).modulusOfContinuity δ} ≤ ε) :
    IsTightMeasureSet (Set.range fun n ↦ (μ n).map (X n)) := by
  rw [isTightMeasureSet_continuousMap_Icc_iff_eval_left_and_modulus hab]
  refine ⟨?_, fun η hη ε hε ↦ ?_⟩
  · convert hleft using 1
    ext P; simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
    refine exists_congr fun n ↦ ?_
    rw [AEMeasurable.map_map_of_aemeasurable
      (continuous_eval_const ⟨a, Set.left_mem_Icc.mpr hab⟩).measurable.aemeasurable (hX n)]; rfl
  · by_cases htop : ε = ⊤
    · exact ⟨1, zero_lt_one, fun _ _ ↦ htop ▸ le_top⟩
    obtain ⟨δ₀, hδ₀, hN⟩ := hmod η hη ε.toReal (ENNReal.toReal_pos hε.ne' htop)
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hN
    have hfin (n : Fin N₀) : ∃ k : ℕ,
        (μ n).map (X n) {γ | η ≤ γ.modulusOfContinuity (1 / ((k : ℝ) + 1))} ≤ ε := by
      let A (k : ℕ) : Set C(Set.Icc a b, ℝ) := {γ | η ≤ γ.modulusOfContinuity (1 / ((k : ℝ) + 1))}
      have hA_anti : Antitone A := fun k₁ k₂ hk γ hγ ↦ hγ.trans <| γ.modulusOfContinuity_mono <|
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
      have hA_empty : ⋂ k : ℕ, A k = ∅ := by
        ext γ; simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
        obtain ⟨k, hk⟩ := ((γ.tendsto_modulusOfContinuity_zero.comp
          tendsto_one_div_add_atTop_nhds_zero_nat).eventually (gt_mem_nhds hη)).exists
        exact ⟨k, not_le.mpr hk⟩
      have ht := tendsto_measure_iInter_atTop (μ := (μ n).map (X n))
        (fun k ↦ (measurableSet_le measurable_const
          (ContinuousMap.measurable_modulusOfContinuity _)).nullMeasurableSet)
        hA_anti ⟨0, measure_ne_top _ _⟩
      rw [hA_empty, measure_empty] at ht
      exact (ht.eventually (gt_mem_nhds hε)).exists.imp fun _ hk ↦ hk.le
    choose k_fin hk_fin using hfin
    let s : Finset ℝ := insert δ₀ (Finset.univ.image fun n : Fin N₀ ↦ 1 / ((k_fin n : ℝ) + 1))
    let δ : ℝ := s.min' (Finset.insert_nonempty _ _)
    have hδ_pos : 0 < δ := (Finset.lt_min'_iff s _).mpr fun r hr ↦ by
      rcases Finset.mem_insert.mp hr with rfl | hr'
      · exact hδ₀
      · rcases Finset.mem_image.mp hr' with ⟨n, -, rfl⟩; positivity
    have hmono {r : ℝ} (hδr : δ ≤ r) :
        {γ : C(Set.Icc a b, ℝ) | η ≤ γ.modulusOfContinuity δ} ⊆
          {γ | η ≤ γ.modulusOfContinuity r} :=
      fun γ hγ ↦ hγ.trans (γ.modulusOfContinuity_mono hδr)
    refine ⟨δ, hδ_pos, ?_⟩
    rintro _ ⟨n, rfl⟩
    by_cases hn : n < N₀
    · exact (measure_mono <| hmono <| Finset.min'_le s _ <| Finset.mem_insert_of_mem <|
        Finset.mem_image_of_mem _ (Finset.mem_univ _)).trans (hk_fin ⟨n, hn⟩)
    · have hmeas := measurableSet_le (f := fun _ : C(Set.Icc a b, ℝ) ↦ η) measurable_const
        (ContinuousMap.measurable_modulusOfContinuity δ₀)
      refine (measure_mono <| hmono <| Finset.min'_le s _ (Finset.mem_insert_self _ _)).trans ?_
      exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) htop).mp <| by
        rw [Measure.map_apply_of_aemeasurable (hX n) hmeas]
        exact hN₀ n (Nat.le_of_not_lt hn)

end PaperLib.ProbabilityTheory
