module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Metric Weak-Convergence Approximation and Extended Continuous Mapping

This module establishes two general metric-space transfer principles for weak convergence of Borel
probability measures and convergence in distribution (`MeasureTheory.TendstoInDistribution`):

1. **Billingsley–Wichura double-array approximation criterion**: given metric-space-valued random
   variables `X n` and approximating arrays `Xa n l` on `(Ω n, P n)`, row limits `Y l` on
   `(Ω' l, P' l)`, and a target limit `S` on `(Ω'', P'')`, if `Xa n l →ᵈ Y l` as `n → ∞` for each
   `l`, `Y l →ᵈ S` as `l → ∞`, and for every `δ > 0` the asymptotic outer-measure discrepancy
   `limsup_{n → ∞} (P n).real {ω | δ ≤ dist (X n ω) (Xa n l ω)}` tends to `0` as `l → ∞`, then
   `X n →ᵈ S` as `n → ∞`. Because closed thickenings `Metric.cthickening δ F` are defined via
   `Metric.infEDist` (`infEDist x ∅ = ⊤`) and probability outer measures satisfy monotonicity and
   subadditivity on arbitrary subsets, the criterion holds on arbitrary (not necessarily separable)
   Borel metric spaces without requiring product-space measurability of `dist (X n ·) (Xa n l ·)`.
2. **Rubin–Billingsley extended continuous mapping theorem**: if `X n →ᵈ Z` between Borel metric
   spaces and measurable maps `gSeq n : E → F` converge continuously to a measurable map
   `g : E → F` on a measurable set `C ⊆ E` of full limit law `(P'.map Z) Cᶜ = 0`—meaning
   `gSeq n (u n) → g x` whenever `x ∈ C` and `u n → x`—then `gSeq n ∘ X n →ᵈ g ∘ Z`, together with
   its global specialization on `Set.univ` (where measurability of `g` follows automatically from
   pointwise convergence of `gSeq n`) and corresponding `MeasureTheory.ProbabilityMeasure`
   pushforward theorems.
3. **Non-vacuity and hypothesis-sharpness witnesses on `ℝ`**: concrete non-atomic Gaussian
   realizations verifying that all hypotheses of both transfer theorems are simultaneously
   inhabited in regimes beyond single-sequence Slutsky or fixed-map continuous mapping, alongside
   counterexamples showing that neither the vanishing double-limit tail condition nor continuous
   (as opposed to pointwise) convergence of `gSeq n` can be omitted.

## Main declarations

* `PaperLib.Set.inter_iInter_closure_iUnion_preimage_subset`: topological preimage limit inclusion
  for continuously convergent sequences of maps into closed sets.
* `PaperLib.MeasureTheory.tendstoInDistribution_of_approx_tendsto`,
  `PaperLib.MeasureTheory.tendstoInDistribution_of_approx_tendsto'`: Billingsley–Wichura
  metric-space approximation criterion for `MeasureTheory.TendstoInDistribution` in `Measure.real`
  and `ℝ≥0∞` outer-measure forms.
* `PaperLib.MeasureTheory.ProbabilityMeasure.tendsto_map_of_continuous_converges`,
  `PaperLib.MeasureTheory.ProbabilityMeasure.tendsto_map_of_continuous_converges_univ`: extended
  continuous mapping theorems for `MeasureTheory.ProbabilityMeasure`.
* `PaperLib.MeasureTheory.TendstoInDistribution.comp_of_continuous_converges`,
  `PaperLib.MeasureTheory.TendstoInDistribution.comp_of_continuous_converges_univ`: extended
  continuous mapping theorems for `MeasureTheory.TendstoInDistribution`.
* `PaperLib.MeasureTheory.exists_not_tendstoInDistribution_of_approx_without_tail`,
  `PaperLib.MeasureTheory.exists_not_tendstoInDistribution_comp_of_pointwise_tendsto`: non-atomic
  Gaussian hypothesis-sharpness counterexamples on `ℝ`.
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### Topological preimage inclusion for continuously convergent map sequences -/

namespace PaperLib.Set

section ContinuousConvergencePreimage

/-- If `K ⊆ F` is closed and `gSeq : ℕ → E → F` converges continuously to `g : E → F` at every point
of `C ⊆ E` (meaning `gSeq n (u n) → g x` along every sequence `u n → x` with `x ∈ C`), then every
point of `C` belonging to `closure (⋃ k ≥ m, gSeq k ⁻¹' K)` for all `m : ℕ` maps into `K` under
`g`. -/
theorem inter_iInter_closure_iUnion_preimage_subset
    {E F : Type*} [MetricSpace E] [TopologicalSpace F]
    {gSeq : ℕ → E → F} {g : E → F} {C : Set E} {K : Set F} (hK : IsClosed K)
    (hconv : ∀ x ∈ C, ∀ u : ℕ → E,
      Tendsto u atTop (𝓝 x) → Tendsto (fun n ↦ gSeq n (u n)) atTop (𝓝 (g x))) :
    (⋂ m : ℕ, closure (⋃ k ≥ m, gSeq k ⁻¹' K)) ∩ C ⊆ g ⁻¹' K := by
  rintro x ⟨hx_inter, hxC⟩
  classical
  have hex : ∀ m j : ℕ,
      ∃ p : ℕ × E, m ≤ p.1 ∧ gSeq p.1 p.2 ∈ K ∧ dist p.2 x < (1 : ℝ) / ((j : ℝ) + 1) := by
    intro m j
    have hx_cl : x ∈ closure (⋃ k ≥ m, gSeq k ⁻¹' K) := mem_iInter.mp hx_inter m
    obtain ⟨y, hy_mem, hy_dist⟩ :=
      Metric.mem_closure_iff.mp hx_cl ((1 : ℝ) / ((j : ℝ) + 1)) (by positivity)
    obtain ⟨k, hk_ge, hky⟩ := mem_iUnion₂.mp hy_mem
    exact ⟨(k, y), hk_ge, hky, by rwa [dist_comm]⟩
  let seq : ℕ → ℕ × E := fun j ↦
    Nat.rec (hex 0 0).choose (fun j prev ↦ (hex (prev.1 + 1) (j + 1)).choose) j
  have hseq_step (j : ℕ) : (seq j).1 < (seq (j + 1)).1 :=
    (hex ((seq j).1 + 1) (j + 1)).choose_spec.1
  have hφ : StrictMono (fun j ↦ (seq j).1) := strictMono_nat_of_lt_succ hseq_step
  have hseq_mem (j : ℕ) : gSeq (seq j).1 (seq j).2 ∈ K := by
    cases j with
    | zero => exact (hex 0 0).choose_spec.2.1
    | succ j => exact (hex ((seq j).1 + 1) (j + 1)).choose_spec.2.1
  have hseq_dist (j : ℕ) : dist (seq j).2 x < (1 : ℝ) / ((j : ℝ) + 1) := by
    cases j with
    | zero => exact (hex 0 0).choose_spec.2.2
    | succ j => exact (hex ((seq j).1 + 1) (j + 1)).choose_spec.2.2
  let u : ℕ → E := fun n ↦ if h : ∃ j : ℕ, (seq j).1 = n then (seq h.choose).2 else x
  have hu_apply (j : ℕ) : u (seq j).1 = (seq j).2 := by
    have hex_j : ∃ i : ℕ, (seq i).1 = (seq j).1 := ⟨j, rfl⟩
    simp only [u, dite_eq_left hex_j]
    exact congrArg (fun i ↦ (seq i).2) (hφ.injective hex_j.choose_spec)
  have hu_tendsto : Tendsto u atTop (𝓝 x) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hinv : Tendsto (fun j : ℕ ↦ (1 : ℝ) / ((j : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨J, hJ⟩ := eventually_atTop.mp (hinv.eventually (gt_mem_nhds hε))
    refine ⟨(seq J).1, fun n hn ↦ ?_⟩
    dsimp only [u]
    split_ifs with h
    · have hJ_le : J ≤ h.choose := hφ.le_iff_le.mp (h.choose_spec.symm ▸ hn)
      exact (hseq_dist h.choose).trans (hJ h.choose hJ_le)
    · simpa using hε
  have hg_subseq : Tendsto (fun j ↦ gSeq (seq j).1 (seq j).2) atTop (𝓝 (g x)) := by
    have hcomp := (hconv x hxC u hu_tendsto).comp hφ.tendsto_atTop
    exact hcomp.congr fun j ↦ congrArg (gSeq (seq j).1) (hu_apply j)
  exact hK.mem_of_tendsto hg_subseq (.of_forall hseq_mem)

end ContinuousConvergencePreimage

end PaperLib.Set

/-! ### Billingsley–Wichura metric weak-convergence approximation criterion -/

namespace PaperLib.MeasureTheory

section ApproxTendsto

private lemma preimage_subset_preimage_cthickening_union_dist_ge
    {Ω E : Type*} [MetricSpace E] (X Y : Ω → E) (F : Set E) (δ : ℝ) :
    X ⁻¹' F ⊆ Y ⁻¹' Metric.cthickening δ F ∪ {ω | δ ≤ dist (X ω) (Y ω)} := by
  intro ω hω
  rcases lt_or_ge (dist (X ω) (Y ω)) δ with hlt | hge
  · refine Or.inl (Metric.mem_cthickening_of_dist_le (Y ω) (X ω) δ F hω ?_)
    rw [dist_comm]
    exact hlt.le
  · exact Or.inr hge

private lemma limsup_measureReal_closed_le_of_tendsto
    {E ι : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {L : Filter ι} [L.NeBot] {μs : ι → ProbabilityMeasure E} {μ : ProbabilityMeasure E}
    (hlim : Tendsto μs L (𝓝 μ)) {K : Set E} (hK : IsClosed K) :
    L.limsup (fun i ↦ (μs i : Measure E).real K) ≤ (μ : Measure E).real K := by
  have h_enn := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim hK
  have h_eq : L.limsup (fun i ↦ (μs i : Measure E).real K) =
      (L.limsup (fun i ↦ (μs i : Measure E) K)).toReal :=
    ENNReal.limsup_toReal_eq (b := 1) ENNReal.one_ne_top (.of_forall fun _ ↦ prob_le_one)
  rw [h_eq, Measure.real]
  exact ENNReal.toReal_mono (measure_ne_top (μ : Measure E) K) h_enn

/-- **Billingsley–Wichura metric-space approximation criterion** for convergence in distribution
(`Measure.real` tail form): if `Xa n l →ᵈ Y l` as `n → ∞` for each `l : ℕ`, `Y l →ᵈ S` as `l → ∞`,
and `limsup_{n → ∞} (P n).real {ω | δ ≤ dist (X n ω) (Xa n l ω)} → 0` as `l → ∞` for every `δ > 0`,
then `X n →ᵈ S` as `n → ∞`. -/
theorem tendstoInDistribution_of_approx_tendsto
    {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : ℕ → Type*} [∀ l, MeasurableSpace (Ω' l)]
    {P' : (l : ℕ) → Measure (Ω' l)} [∀ l, IsProbabilityMeasure (P' l)]
    {Ω'' : Type*} [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {X : (n : ℕ) → Ω n → E} {Xa : (n : ℕ) → ℕ → Ω n → E}
    {Y : (l : ℕ) → Ω' l → E} {S : Ω'' → E}
    (hX : ∀ n, AEMeasurable (X n) (P n))
    (hXa : ∀ n l, AEMeasurable (Xa n l) (P n))
    (h_row : ∀ l : ℕ, TendstoInDistribution (fun n ↦ Xa n l) atTop (Y l) P (P' l))
    (h_col : TendstoInDistribution Y atTop S P' P'')
    (h_tail : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun l ↦ Filter.limsup (fun n ↦ (P n).real {ω | δ ≤ dist (X n ω) (Xa n l ω)}) atTop)
        atTop (𝓝 0)) :
    TendstoInDistribution X atTop S P P'' where
  forall_aemeasurable := hX
  aemeasurable_limit := h_col.aemeasurable_limit
  tendsto := by
    let μX : ℕ → ProbabilityMeasure E := fun n ↦ ⟨(P n).map (X n), inferInstance⟩
    let μS : ProbabilityMeasure E := ⟨P''.map S, inferInstance⟩
    refine tendsto_of_forall_isClosed_limsup_real_le' (μs := μX) (μ := μS) fun F hF ↦ ?_
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hcthick_enn :
        Tendsto (fun δ : ℝ ↦ (μS : Measure E) (Metric.cthickening δ F))
          (𝓝 0) (𝓝 ((μS : Measure E) F)) :=
      tendsto_measure_cthickening_of_isClosed ⟨1, zero_lt_one, measure_ne_top _ _⟩ hF
    have hcthick_real :
        Tendsto (fun δ : ℝ ↦ (μS : Measure E).real (Metric.cthickening δ F))
          (𝓝 0) (𝓝 ((μS : Measure E).real F)) :=
      (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hcthick_enn
    have hroom_S : (μS : Measure E).real F < (μS : Measure E).real F + ε / 2 := by linarith
    obtain ⟨r, hr_pos, hr_sub⟩ :=
      Metric.mem_nhds_iff.mp (hcthick_real.eventually (gt_mem_nhds hroom_S))
    let δ : ℝ := r / 2
    have hδ_pos : 0 < δ := half_pos hr_pos
    have hδ_mem : δ ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
      exact half_lt_self hr_pos
    have hFδ_le : (μS : Measure E).real (Metric.cthickening δ F) ≤
        (μS : Measure E).real F + ε / 2 := (hr_sub hδ_mem).le
    let Fδ : Set E := Metric.cthickening δ F
    have hFδ_closed : IsClosed Fδ := Metric.isClosed_cthickening
    have hcol_limsup :
        Filter.limsup (fun l ↦ ((P' l).map (Y l)).real Fδ) atTop ≤ (μS : Measure E).real Fδ :=
      limsup_measureReal_closed_le_of_tendsto h_col.tendsto hFδ_closed
    have hcol_lt :
        Filter.limsup (fun l ↦ ((P' l).map (Y l)).real Fδ) atTop <
          (μS : Measure E).real Fδ + ε / 4 := by linarith
    have hev_col : ∀ᶠ l in atTop,
        ((P' l).map (Y l)).real Fδ < (μS : Measure E).real Fδ + ε / 4 :=
      eventually_lt_of_limsup_lt hcol_lt
        ⟨1, eventually_map.mpr (.of_forall fun _ ↦ ge_iff_le.mpr measureReal_le_one)⟩
    have hev_tail : ∀ᶠ l in atTop,
        Filter.limsup (fun n ↦ (P n).real {ω | δ ≤ dist (X n ω) (Xa n l ω)}) atTop < ε / 4 :=
      (h_tail δ hδ_pos).eventually (gt_mem_nhds (by positivity))
    obtain ⟨l, hl_col, hl_tail⟩ := (hev_col.and hev_tail).exists
    have hpt (n : ℕ) : (μX n : Measure E).real F ≤
        ((P n).map (Xa n l)).real Fδ + (P n).real {ω | δ ≤ dist (X n ω) (Xa n l ω)} := by
      have hmapX : (μX n : Measure E).real F = (P n).real (X n ⁻¹' F) := by
        simp only [μX, ProbabilityMeasure.coe_mk, Measure.real,
          Measure.map_apply_of_aemeasurable (hX n) hF.measurableSet]
      have hmapXa : ((P n).map (Xa n l)).real Fδ = (P n).real (Xa n l ⁻¹' Fδ) := by
        simp only [Measure.real,
          Measure.map_apply_of_aemeasurable (hXa n l) hFδ_closed.measurableSet]
      rw [hmapX, hmapXa]
      exact (measureReal_mono
        (preimage_subset_preimage_cthickening_union_dist_ge (X n) (Xa n l) F δ)).trans
        (measureReal_union_le _ _)
    have hbdd_X_ge : IsCoboundedUnder (· ≤ ·) atTop (fun n ↦ (μX n : Measure E).real F) :=
      isCoboundedUnder_le_of_le atTop (x := 0) fun _ ↦ measureReal_nonneg
    have hbdd_Xa_ge : IsBoundedUnder (· ≥ ·) atTop (fun n ↦ ((P n).map (Xa n l)).real Fδ) :=
      isBoundedUnder_of_eventually_ge (a := 0) (.of_forall fun _ ↦ measureReal_nonneg)
    have hbdd_Xa_le : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ ((P n).map (Xa n l)).real Fδ) :=
      isBoundedUnder_of_eventually_le (a := 1) (.of_forall fun _ ↦ measureReal_le_one)
    have hbdd_tail_cobdd :
        IsCoboundedUnder (· ≤ ·) atTop (fun n ↦ (P n).real {ω | δ ≤ dist (X n ω) (Xa n l ω)}) :=
      isCoboundedUnder_le_of_le atTop (x := 0) fun _ ↦ measureReal_nonneg
    have hbdd_tail_le :
        IsBoundedUnder (· ≤ ·) atTop (fun n ↦ (P n).real {ω | δ ≤ dist (X n ω) (Xa n l ω)}) :=
      isBoundedUnder_of_eventually_le (a := 1) (.of_forall fun _ ↦ measureReal_le_one)
    have hbdd_sum_le : IsBoundedUnder (· ≤ ·) atTop
        (fun n ↦ ((P n).map (Xa n l)).real Fδ + (P n).real {ω | δ ≤ dist (X n ω) (Xa n l ω)}) :=
      isBoundedUnder_of_eventually_le (a := 2) (.of_forall fun n ↦ by
        linarith [measureReal_le_one (μ := (P n).map (Xa n l)) (s := Fδ),
          measureReal_le_one (μ := P n) (s := {ω | δ ≤ dist (X n ω) (Xa n l ω)})])
    have hrow_limsup :
        Filter.limsup (fun n ↦ ((P n).map (Xa n l)).real Fδ) atTop ≤
          ((P' l).map (Y l)).real Fδ :=
      limsup_measureReal_closed_le_of_tendsto (h_row l).tendsto hFδ_closed
    have hlimsup_step :
        Filter.limsup (fun n ↦ (μX n : Measure E).real F) atTop ≤
          Filter.limsup (fun n ↦ ((P n).map (Xa n l)).real Fδ) atTop +
            Filter.limsup (fun n ↦ (P n).real {ω | δ ≤ dist (X n ω) (Xa n l ω)}) atTop := by
      refine (Filter.limsup_le_limsup (.of_forall hpt) hbdd_X_ge hbdd_sum_le).trans ?_
      exact limsup_add_le hbdd_Xa_ge hbdd_Xa_le hbdd_tail_cobdd hbdd_tail_le
    linarith

/-- **Billingsley–Wichura metric-space approximation criterion** for convergence in distribution
(`ℝ≥0∞` outer-measure tail form): counterpart of
`PaperLib.MeasureTheory.tendstoInDistribution_of_approx_tendsto` expressed via `ℝ≥0∞`-valued outer
measures `(P n) {ω | δ ≤ dist (X n ω) (Xa n l ω)}`. -/
theorem tendstoInDistribution_of_approx_tendsto'
    {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : ℕ → Type*} [∀ l, MeasurableSpace (Ω' l)]
    {P' : (l : ℕ) → Measure (Ω' l)} [∀ l, IsProbabilityMeasure (P' l)]
    {Ω'' : Type*} [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {X : (n : ℕ) → Ω n → E} {Xa : (n : ℕ) → ℕ → Ω n → E}
    {Y : (l : ℕ) → Ω' l → E} {S : Ω'' → E}
    (hX : ∀ n, AEMeasurable (X n) (P n))
    (hXa : ∀ n l, AEMeasurable (Xa n l) (P n))
    (h_row : ∀ l : ℕ, TendstoInDistribution (fun n ↦ Xa n l) atTop (Y l) P (P' l))
    (h_col : TendstoInDistribution Y atTop S P' P'')
    (h_tail : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun l ↦ Filter.limsup (fun n ↦ (P n) {ω | δ ≤ dist (X n ω) (Xa n l ω)}) atTop)
        atTop (𝓝 0)) :
    TendstoInDistribution X atTop S P P'' := by
  refine tendstoInDistribution_of_approx_tendsto hX hXa h_row h_col fun δ hδ ↦ ?_
  have hreal (l : ℕ) :
      Filter.limsup (fun n ↦ (P n).real {ω | δ ≤ dist (X n ω) (Xa n l ω)}) atTop =
        (Filter.limsup (fun n ↦ (P n) {ω | δ ≤ dist (X n ω) (Xa n l ω)}) atTop).toReal :=
    ENNReal.limsup_toReal_eq (b := 1) ENNReal.one_ne_top (.of_forall fun _ ↦ prob_le_one)
  simp_rw [hreal]
  simpa only [Function.comp_def, ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (h_tail δ hδ)

end ApproxTendsto

end PaperLib.MeasureTheory

/-! ### Rubin–Billingsley extended continuous mapping theorem -/

namespace PaperLib.MeasureTheory.ProbabilityMeasure

section ExtendedContinuousMapping

/-- **Extended continuous mapping theorem** for `MeasureTheory.ProbabilityMeasure`: if Borel
probability measures `μs n` on a metric space `E` converge weakly to `μ`, measurable maps
`gSeq n : E → F` into a Borel metric space `F` converge continuously to a measurable map `g : E → F`
at every point of a measurable set `C ⊆ E` with `(μ : Measure E) Cᶜ = 0`, then `(μs n).map (gSeq n)`
converges weakly to `μ.map g`. -/
theorem tendsto_map_of_continuous_converges
    {E F : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [MetricSpace F] [MeasurableSpace F] [BorelSpace F]
    {μs : ℕ → ProbabilityMeasure E} {μ : ProbabilityMeasure E}
    {gSeq : ℕ → E → F} {g : E → F} {C : Set E}
    (hlim : Tendsto μs atTop (𝓝 μ)) (hgSeq : ∀ n, Measurable (gSeq n)) (hg : Measurable g)
    (hC_meas : MeasurableSet C) (hC_null : (μ : Measure E) Cᶜ = 0)
    (hconv : ∀ x ∈ C, ∀ u : ℕ → E,
      Tendsto u atTop (𝓝 x) → Tendsto (fun n ↦ gSeq n (u n)) atTop (𝓝 (g x))) :
    Tendsto (fun n ↦ (μs n).map (gSeq n)) atTop (𝓝 (μ.map g)) := by
  refine tendsto_of_forall_isClosed_limsup_le' fun K hK ↦ ?_
  let T : ℕ → Set E := fun m ↦ closure (⋃ k ≥ m, gSeq k ⁻¹' K)
  have hT_anti : Antitone T := fun m₁ m₂ hm ↦
    closure_mono fun x hx ↦ by
      obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion₂.mpr ⟨k, hm.trans hk, hxk⟩
  have h_le_m (m : ℕ) :
      Filter.limsup (fun n ↦ (((μs n).map (gSeq n) : ProbabilityMeasure F) :
        Measure F) K) atTop ≤ (μ : Measure E) (T m) := by
    have hev : ∀ᶠ n in atTop,
        (((μs n).map (gSeq n) : ProbabilityMeasure F) : Measure F) K ≤
          (μs n : Measure E) (T m) := by
      filter_upwards [eventually_ge_atTop m] with n hn
      rw [(μs n).map_apply' (hgSeq n).aemeasurable hK.measurableSet]
      exact measure_mono fun x hx ↦ subset_closure (mem_iUnion₂.mpr ⟨n, hn, hx⟩)
    exact (Filter.limsup_le_limsup hev).trans
      (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim isClosed_closure)
  have hT_lim : Tendsto (fun m ↦ (μ : Measure E) (T m)) atTop (𝓝 ((μ : Measure E) (⋂ m, T m))) :=
    tendsto_measure_iInter_atTop (fun _ ↦ isClosed_closure.nullMeasurableSet) hT_anti
      ⟨0, measure_ne_top (μ : Measure E) (T 0)⟩
  calc
    Filter.limsup (fun n ↦ (((μs n).map (gSeq n) : ProbabilityMeasure F) :
        Measure F) K) atTop
        ≤ (μ : Measure E) (⋂ m, T m) := ge_of_tendsto' hT_lim h_le_m
    _ = (μ : Measure E) ((⋂ m, T m) ∩ C) + (μ : Measure E) ((⋂ m, T m) \ C) :=
      (measure_inter_add_sdiff (⋂ m, T m) hC_meas).symm
    _ ≤ (μ : Measure E) (g ⁻¹' K) + (μ : Measure E) Cᶜ :=
      add_le_add
        (measure_mono (PaperLib.Set.inter_iInter_closure_iUnion_preimage_subset hK hconv))
        (measure_mono fun _ hx ↦ hx.2)
    _ = (μ : Measure E) (g ⁻¹' K) := by rw [hC_null, add_zero]
    _ = ((μ.map g : ProbabilityMeasure F) : Measure F) K :=
      (μ.map_apply' hg.aemeasurable hK.measurableSet).symm

/-- Global specialization of
`PaperLib.MeasureTheory.ProbabilityMeasure.tendsto_map_of_continuous_converges` when `gSeq n`
converges continuously to `g` everywhere on `E`; measurability of `g` is deduced automatically from
pointwise convergence of `gSeq n`. -/
theorem tendsto_map_of_continuous_converges_univ
    {E F : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [MetricSpace F] [MeasurableSpace F] [BorelSpace F]
    {μs : ℕ → ProbabilityMeasure E} {μ : ProbabilityMeasure E}
    {gSeq : ℕ → E → F} {g : E → F}
    (hlim : Tendsto μs atTop (𝓝 μ)) (hgSeq : ∀ n, Measurable (gSeq n))
    (hconv : ∀ x : E, ∀ u : ℕ → E,
      Tendsto u atTop (𝓝 x) → Tendsto (fun n ↦ gSeq n (u n)) atTop (𝓝 (g x))) :
    Tendsto (fun n ↦ (μs n).map (gSeq n)) atTop (𝓝 (μ.map g)) :=
  tendsto_map_of_continuous_converges hlim hgSeq
    (measurable_of_tendsto_metrizable hgSeq
      (tendsto_pi_nhds.mpr fun x ↦ hconv x (fun _ ↦ x) tendsto_const_nhds))
    MeasurableSet.univ (by simp) (fun x _ u hu ↦ hconv x u hu)

end ExtendedContinuousMapping

end PaperLib.MeasureTheory.ProbabilityMeasure

namespace PaperLib.MeasureTheory.TendstoInDistribution

section ExtendedContinuousMapping

/-- **Extended continuous mapping theorem** for `MeasureTheory.TendstoInDistribution`: if `X n`
converges in distribution to `Z` between Borel metric spaces `E` and `F`, `gSeq n : E → F` and
`g : E → F` are measurable, `C ⊆ E` is measurable with `(P'.map Z) Cᶜ = 0`, and `gSeq n (u n) → g x`
for every `x ∈ C` and sequence `u n → x`, then `fun n ω ↦ gSeq n (X n ω)` converges in distribution
to `g ∘ Z`. -/
theorem comp_of_continuous_converges
    {E F : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [MetricSpace F] [MeasurableSpace F] [BorelSpace F]
    {Ω₁ : ℕ → Type*} [∀ n, MeasurableSpace (Ω₁ n)]
    {P : (n : ℕ) → Measure (Ω₁ n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : (n : ℕ) → Ω₁ n → E} {Z : Ω' → E} {gSeq : ℕ → E → F} {g : E → F} {C : Set E}
    (hX : TendstoInDistribution X atTop Z P P')
    (hgSeq : ∀ n, Measurable (gSeq n)) (hg : Measurable g)
    (hC_meas : MeasurableSet C) (hC_null : (P'.map Z) Cᶜ = 0)
    (hconv : ∀ x ∈ C, ∀ u : ℕ → E,
      Tendsto u atTop (𝓝 x) → Tendsto (fun n ↦ gSeq n (u n)) atTop (𝓝 (g x))) :
    TendstoInDistribution (fun n ω ↦ gSeq n (X n ω)) atTop (g ∘ Z) P P' where
  forall_aemeasurable n := (hgSeq n).comp_aemeasurable (hX.forall_aemeasurable n)
  aemeasurable_limit := hg.comp_aemeasurable hX.aemeasurable_limit
  tendsto := by
    let μn (n : ℕ) : ProbabilityMeasure E := ⟨(P n).map (X n), inferInstance⟩
    let μZ : ProbabilityMeasure E := ⟨P'.map Z, inferInstance⟩
    let νn (n : ℕ) : ProbabilityMeasure F := ⟨(P n).map (fun ω ↦ gSeq n (X n ω)), inferInstance⟩
    let νZ : ProbabilityMeasure F := ⟨P'.map (g ∘ Z), inferInstance⟩
    have htend : Tendsto μn atTop (𝓝 μZ) := hX.tendsto
    have hmap := PaperLib.MeasureTheory.ProbabilityMeasure.tendsto_map_of_continuous_converges
      htend hgSeq hg hC_meas hC_null hconv
    have hlim_eq : μZ.map g = νZ :=
      ProbabilityMeasure.toMeasure_injective <| by
        rw [ProbabilityMeasure.toMeasure_map]
        exact AEMeasurable.map_map_of_aemeasurable hg.aemeasurable hX.aemeasurable_limit
    change Tendsto νn atTop (𝓝 νZ)
    rw [← hlim_eq]
    refine hmap.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
    rw [ProbabilityMeasure.toMeasure_map]
    exact AEMeasurable.map_map_of_aemeasurable
      (hgSeq n).aemeasurable (hX.forall_aemeasurable n)

/-- Global specialization of
`PaperLib.MeasureTheory.TendstoInDistribution.comp_of_continuous_converges` when continuous
convergence `gSeq n (u n) → g x` holds at every `x : E` (`C = Set.univ`); measurability of `g` is
deduced automatically from `hgSeq` and pointwise convergence. -/
theorem comp_of_continuous_converges_univ
    {E F : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [MetricSpace F] [MeasurableSpace F] [BorelSpace F]
    {Ω₁ : ℕ → Type*} [∀ n, MeasurableSpace (Ω₁ n)]
    {P : (n : ℕ) → Measure (Ω₁ n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : (n : ℕ) → Ω₁ n → E} {Z : Ω' → E} {gSeq : ℕ → E → F} {g : E → F}
    (hX : TendstoInDistribution X atTop Z P P')
    (hgSeq : ∀ n, Measurable (gSeq n))
    (hconv : ∀ x : E, ∀ u : ℕ → E,
      Tendsto u atTop (𝓝 x) → Tendsto (fun n ↦ gSeq n (u n)) atTop (𝓝 (g x))) :
    TendstoInDistribution (fun n ω ↦ gSeq n (X n ω)) atTop (g ∘ Z) P P' :=
  comp_of_continuous_converges hX hgSeq
    (measurable_of_tendsto_metrizable hgSeq
      (tendsto_pi_nhds.mpr fun x ↦ hconv x (fun _ ↦ x) tendsto_const_nhds))
    MeasurableSet.univ (by simp) (fun x _ u hu ↦ hconv x u hu)

end ExtendedContinuousMapping

end PaperLib.MeasureTheory.TendstoInDistribution

/-! ### Non-vacuity and hypothesis-sharpness witnesses on `ℝ` -/

namespace PaperLib.MeasureTheory

section Witnesses

private lemma gaussianReal_std_singleton_zero (x : ℝ) :
    ProbabilityTheory.gaussianReal 0 1 ({x} : Set ℝ) = 0 := by
  have : NullSingletonClass (ProbabilityTheory.gaussianReal 0 1) :=
    ProbabilityTheory.nullSingletonClass_gaussianReal one_ne_zero
  exact measure_singleton x

private lemma gaussianReal_std_map_add_const_ne_id {c : ℝ} (hc : 0 < c) :
    (ProbabilityTheory.gaussianReal 0 1).map (fun ω : ℝ ↦ ω + c) ≠
      (ProbabilityTheory.gaussianReal 0 1).map id := by
  let γ : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
  intro heq
  have hval := congrArg (fun ν : Measure ℝ ↦ ν (Ici (0 : ℝ))) heq
  have hmeas : Measurable (fun ω : ℝ ↦ ω + c) := by fun_prop
  rw [Measure.map_apply hmeas measurableSet_Ici, Measure.map_id] at hval
  have hpre : (fun ω : ℝ ↦ ω + c) ⁻¹' Ici (0 : ℝ) = Ici (-c) := by
    ext ω
    simp only [mem_preimage, mem_Ici]
    constructor <;> intro h <;> linarith
  rw [hpre] at hval
  have hunion : Ici (-c) = Ico (-c) 0 ∪ Ici 0 :=
    (Ico_union_Ici_eq_Ici (neg_nonpos.mpr hc.le)).symm
  have hdisj : Disjoint (Ico (-c) 0) (Ici 0) :=
    disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₁.2.not_ge hx₂
  rw [hunion, measure_union hdisj measurableSet_Ici] at hval
  have hzero : γ (Ico (-c) 0) = 0 := by
    have hval' : γ (Ici 0) + γ (Ico (-c) 0) = γ (Ici 0) + 0 := by
      rw [add_comm, hval, add_zero]
    exact (ENNReal.add_right_inj (measure_ne_top γ _)).mp hval'
  have hvol : volume (Ico (-c) 0) = 0 :=
    ProbabilityTheory.gaussianReal_absolutelyContinuous' 0 one_ne_zero hzero
  rw [Real.volume_Ico, sub_neg_eq_add, zero_add, ENNReal.ofReal_eq_zero] at hvol
  linarith

/-- Non-vacuity and non-tautology witness on `ℝ` for
`PaperLib.MeasureTheory.tendstoInDistribution_of_approx_tendsto`: under a non-atomic Borel
probability measure `P` (`∀ x, P {x} = 0`), shifted Gaussian random variables `X n`, double-indexed
approximations `Xa n l`, row limits `Y l`, and limit `S` have pairwise distinct laws from `S`, fail
single-row convergence in probability (`dist (X n ω) (Xa n l ω)` stays bounded away from `0` as
`n → ∞` for each fixed `l`), yet satisfy all hypotheses of
`tendstoInDistribution_of_approx_tendsto` and converge in distribution `X n →ᵈ S`. -/
private theorem exists_approx_tendstoInDistribution_witness :
    ∃ (P : Measure ℝ) (_ : IsProbabilityMeasure P)
      (X : ℕ → ℝ → ℝ) (Xa : ℕ → ℕ → ℝ → ℝ) (Y : ℕ → ℝ → ℝ) (S : ℝ → ℝ),
      (∀ x : ℝ, P {x} = 0) ∧
      (∀ n : ℕ, P.map (X n) ≠ P.map S) ∧
      (∀ l : ℕ, P.map (Y l) ≠ P.map S) ∧
      (∀ l : ℕ, ¬ Tendsto
        (fun n ↦ P.real {ω | (1 / ((l : ℝ) + 1)) ≤ dist (X n ω) (Xa n l ω)}) atTop (𝓝 0)) ∧
      (∀ l : ℕ, TendstoInDistribution (fun n ↦ Xa n l) atTop (Y l) (fun _ ↦ P) P) ∧
      TendstoInDistribution Y atTop S (fun _ ↦ P) P ∧
      (∀ δ : ℝ, 0 < δ → Tendsto
        (fun l ↦ Filter.limsup (fun n ↦ P.real {ω | δ ≤ dist (X n ω) (Xa n l ω)}) atTop)
        atTop (𝓝 0)) ∧
      TendstoInDistribution X atTop S (fun _ ↦ P) P := by
  let P : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
  let X (n : ℕ) (ω : ℝ) : ℝ := ω + 1 / ((n : ℝ) + 1)
  let Xa (n l : ℕ) (ω : ℝ) : ℝ := ω + 1 / ((n : ℝ) + 1) + 1 / ((l : ℝ) + 1)
  let Y (l : ℕ) (ω : ℝ) : ℝ := ω + 1 / ((l : ℝ) + 1)
  let S : ℝ → ℝ := id
  have hX_meas (n : ℕ) : Measurable (X n) := by fun_prop
  have hXa_meas (n l : ℕ) : Measurable (Xa n l) := by fun_prop
  have hY_meas (l : ℕ) : Measurable (Y l) := by fun_prop
  have h_row (l : ℕ) : TendstoInDistribution (fun n ↦ Xa n l) atTop (Y l) (fun _ ↦ P) P := by
    refine tendstoInDistribution_of_ae_tendsto (fun n ↦ (hXa_meas n l).aemeasurable)
      (hY_meas l).aemeasurable <| .of_forall fun ω ↦ ?_
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [Xa, Y, add_zero] using
      ((tendsto_const_nhds (x := ω)).add hinv).add (tendsto_const_nhds (x := 1 / ((l : ℝ) + 1)))
  have h_col : TendstoInDistribution Y atTop S (fun _ ↦ P) P := by
    refine tendstoInDistribution_of_ae_tendsto (fun l ↦ (hY_meas l).aemeasurable)
      measurable_id.aemeasurable <| .of_forall fun ω ↦ ?_
    have hinv : Tendsto (fun l : ℕ ↦ (1 : ℝ) / ((l : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [Y, S, id_eq, add_zero] using (tendsto_const_nhds (x := ω)).add hinv
  have hdist_eq (n l : ℕ) (ω : ℝ) : dist (X n ω) (Xa n l ω) = 1 / ((l : ℝ) + 1) := by
    rw [Real.dist_eq]
    have hsub : X n ω - Xa n l ω = -(1 / ((l : ℝ) + 1)) := by dsimp [X, Xa]; ring
    rw [hsub, abs_neg, abs_of_pos (by positivity)]
  have h_not_row_prob (l : ℕ) :
      ¬ Tendsto (fun n ↦ P.real {ω | (1 / ((l : ℝ) + 1)) ≤ dist (X n ω) (Xa n l ω)})
          atTop (𝓝 0) := by
    have h_univ (n : ℕ) :
        {ω : ℝ | (1 / ((l : ℝ) + 1)) ≤ dist (X n ω) (Xa n l ω)} = univ := by
      ext ω
      simp [hdist_eq]
    simp only [h_univ, probReal_univ]
    intro hc
    exact zero_ne_one (tendsto_nhds_unique hc tendsto_const_nhds)
  have h_tail (δ : ℝ) (hδ : 0 < δ) :
      Tendsto (fun l ↦ Filter.limsup (fun n ↦ P.real {ω | δ ≤ dist (X n ω) (Xa n l ω)}) atTop)
        atTop (𝓝 0) := by
    have hinv : Tendsto (fun l : ℕ ↦ (1 : ℝ) / ((l : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hinv.eventually (gt_mem_nhds hδ)] with l hl
    have hemp (n : ℕ) : {ω : ℝ | δ ≤ dist (X n ω) (Xa n l ω)} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le, hdist_eq]
      exact hl
    simp [hemp]
  have h_conv : TendstoInDistribution X atTop S (fun _ ↦ P) P :=
    tendstoInDistribution_of_approx_tendsto (fun n ↦ (hX_meas n).aemeasurable)
      (fun n l ↦ (hXa_meas n l).aemeasurable) h_row h_col h_tail
  exact ⟨P, inferInstance, X, Xa, Y, S, gaussianReal_std_singleton_zero,
    fun n ↦ gaussianReal_std_map_add_const_ne_id (by positivity),
    fun l ↦ gaussianReal_std_map_add_const_ne_id (by positivity),
    h_not_row_prob, h_row, h_col, h_tail, h_conv⟩

/-- Sharpness of the vanishing double-limit tail hypothesis in
`PaperLib.MeasureTheory.tendstoInDistribution_of_approx_tendsto`: on `(ℝ, P)` with `P` non-atomic,
there exist `X`, `Xa`, `Y`, and `S` satisfying `AEMeasurable`, row convergence `Xa n l →ᵈ Y l`, and
column convergence `Y l →ᵈ S`, while `X n` fails to converge in distribution to `S` when `h_tail`
is omitted. -/
theorem exists_not_tendstoInDistribution_of_approx_without_tail :
    ∃ (P : Measure ℝ) (_ : IsProbabilityMeasure P)
      (X : ℕ → ℝ → ℝ) (Xa : ℕ → ℕ → ℝ → ℝ) (Y : ℕ → ℝ → ℝ) (S : ℝ → ℝ),
      (∀ x : ℝ, P {x} = 0) ∧
      (∀ n : ℕ, AEMeasurable (X n) P) ∧
      (∀ n l : ℕ, AEMeasurable (Xa n l) P) ∧
      (∀ l : ℕ, TendstoInDistribution (fun n ↦ Xa n l) atTop (Y l) (fun _ ↦ P) P) ∧
      TendstoInDistribution Y atTop S (fun _ ↦ P) P ∧
      ¬ TendstoInDistribution X atTop S (fun _ ↦ P) P := by
  let P : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
  let X : ℕ → ℝ → ℝ := fun _ ω ↦ ω + 2
  let Xa (n l : ℕ) (ω : ℝ) : ℝ := ω + 1 / ((n : ℝ) + 1) + 1 / ((l : ℝ) + 1)
  let Y (l : ℕ) (ω : ℝ) : ℝ := ω + 1 / ((l : ℝ) + 1)
  let S : ℝ → ℝ := id
  have hX_meas : Measurable (fun ω : ℝ ↦ ω + 2) := by fun_prop
  have hXa_meas (n l : ℕ) : Measurable (Xa n l) := by fun_prop
  have hY_meas (l : ℕ) : Measurable (Y l) := by fun_prop
  have h_row (l : ℕ) : TendstoInDistribution (fun n ↦ Xa n l) atTop (Y l) (fun _ ↦ P) P := by
    refine tendstoInDistribution_of_ae_tendsto (fun n ↦ (hXa_meas n l).aemeasurable)
      (hY_meas l).aemeasurable <| .of_forall fun ω ↦ ?_
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [Xa, Y, add_zero] using
      ((tendsto_const_nhds (x := ω)).add hinv).add (tendsto_const_nhds (x := 1 / ((l : ℝ) + 1)))
  have h_col : TendstoInDistribution Y atTop S (fun _ ↦ P) P := by
    refine tendstoInDistribution_of_ae_tendsto (fun l ↦ (hY_meas l).aemeasurable)
      measurable_id.aemeasurable <| .of_forall fun ω ↦ ?_
    have hinv : Tendsto (fun l : ℕ ↦ (1 : ℝ) / ((l : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [Y, S, id_eq, add_zero] using (tendsto_const_nhds (x := ω)).add hinv
  have h_not : ¬ TendstoInDistribution X atTop S (fun _ ↦ P) P := by
    intro hXS
    have hconst : TendstoInDistribution X atTop (fun ω : ℝ ↦ ω + 2) (fun _ ↦ P) P :=
      tendstoInDistribution_const hX_meas.aemeasurable
    have heq : P.map (fun ω : ℝ ↦ ω + 2) = P.map S :=
      tendstoInDistribution_unique X hconst hXS
    exact gaussianReal_std_map_add_const_ne_id zero_lt_two heq
  exact ⟨P, inferInstance, X, Xa, Y, S, gaussianReal_std_singleton_zero,
    fun _ ↦ hX_meas.aemeasurable, fun n l ↦ (hXa_meas n l).aemeasurable, h_row, h_col, h_not⟩

/-- Non-vacuity and non-tautology witness on `ℝ` for
`PaperLib.MeasureTheory.TendstoInDistribution.comp_of_continuous_converges`: under a non-atomic
Borel probability measure `P`, shifted random variables `X n` converge in distribution to `Z`,
every `gSeq n` and `g` is discontinuous and distinct (`gSeq n ≠ g`), continuous convergence holds
on the proper measurable complement `C = {0}ᶜ ≠ Set.univ` of null complement `(P.map Z) Cᶜ = 0`
while failing at `0`, and `fun n ω ↦ gSeq n (X n ω)` converges in distribution to `g ∘ Z`. -/
private theorem exists_comp_of_continuous_converges_witness :
    ∃ (P : Measure ℝ) (_ : IsProbabilityMeasure P)
      (X : ℕ → ℝ → ℝ) (Z : ℝ → ℝ) (gSeq : ℕ → ℝ → ℝ) (g : ℝ → ℝ) (C : Set ℝ),
      (∀ x : ℝ, P {x} = 0) ∧
      C ≠ Set.univ ∧
      (∀ n : ℕ, ¬ Continuous (gSeq n)) ∧
      ¬ Continuous g ∧
      (∀ n : ℕ, gSeq n ≠ g) ∧
      MeasurableSet C ∧
      (P.map Z) Cᶜ = 0 ∧
      TendstoInDistribution X atTop Z (fun _ ↦ P) P ∧
      (∀ x ∈ C, ∀ u : ℕ → ℝ,
        Tendsto u atTop (𝓝 x) → Tendsto (fun n ↦ gSeq n (u n)) atTop (𝓝 (g x))) ∧
      TendstoInDistribution (fun n ω ↦ gSeq n (X n ω)) atTop (g ∘ Z) (fun _ ↦ P) P := by
  let P : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
  let X (n : ℕ) (ω : ℝ) : ℝ := ω + 1 / ((n : ℝ) + 1)
  let Z : ℝ → ℝ := id
  let g : ℝ → ℝ := Set.indicator (Ici (0 : ℝ)) (1 : ℝ → ℝ)
  let gSeq (n : ℕ) (x : ℝ) : ℝ := g (x + 1 / ((n : ℝ) + 1))
  let C : Set ℝ := ({0} : Set ℝ)ᶜ
  have hg_meas : Measurable g := measurable_const.indicator measurableSet_Ici
  have hgSeq_meas (n : ℕ) : Measurable (gSeq n) :=
    hg_meas.comp (measurable_id.add measurable_const)
  have hX_meas (n : ℕ) : Measurable (X n) := by fun_prop
  have hXZ : TendstoInDistribution X atTop Z (fun _ ↦ P) P := by
    refine tendstoInDistribution_of_ae_tendsto (fun n ↦ (hX_meas n).aemeasurable)
      measurable_id.aemeasurable <| .of_forall fun ω ↦ ?_
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [X, Z, id_eq, add_zero] using (tendsto_const_nhds (x := ω)).add hinv
  have hg_not_cont : ¬ Continuous g := by
    intro hcont
    have hneg : Tendsto (fun k : ℕ ↦ -((1 : ℝ) / ((k : ℝ) + 1))) atTop (𝓝 0) := by
      simpa only [neg_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
    have hlim1 : Tendsto (fun k : ℕ ↦ g (-((1 : ℝ) / ((k : ℝ) + 1)))) atTop (𝓝 1) := by
      have hg0 : g 0 = 1 := by simp [g]
      simpa only [Function.comp_def, hg0] using (hcont.tendsto 0).comp hneg
    have hlim0 : Tendsto (fun k : ℕ ↦ g (-((1 : ℝ) / ((k : ℝ) + 1)))) atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' <| .of_forall fun k ↦ ?_
      have hk : -((1 : ℝ) / ((k : ℝ) + 1)) < 0 := neg_neg_of_pos (by positivity)
      exact (indicator_of_notMem (not_le.mpr hk) (1 : ℝ → ℝ)).symm
    exact zero_ne_one (tendsto_nhds_unique hlim0 hlim1)
  have hgSeq_not_cont (n : ℕ) : ¬ Continuous (gSeq n) := by
    intro hcont
    have hg_eq : g = fun y : ℝ ↦ gSeq n (y - 1 / ((n : ℝ) + 1)) := by
      ext y
      simp [gSeq]
    rw [hg_eq] at hg_not_cont
    exact hg_not_cont (hcont.comp (continuous_id.sub continuous_const))
  have hgSeq_ne_g (n : ℕ) : gSeq n ≠ g := by
    intro heq
    have hval := congrFun heq (-(1 / (2 * ((n : ℝ) + 1))))
    have hpos : 0 ≤ -(1 / (2 * ((n : ℝ) + 1))) + 1 / ((n : ℝ) + 1) := by
      have hsub : -(1 / (2 * ((n : ℝ) + 1))) + 1 / ((n : ℝ) + 1) =
          1 / (2 * ((n : ℝ) + 1)) := by
        field_simp
        ring
      rw [hsub]
      positivity
    have hneg : -(1 / (2 * ((n : ℝ) + 1))) < 0 := neg_neg_of_pos (by positivity)
    have hlhs : gSeq n (-(1 / (2 * ((n : ℝ) + 1)))) = 1 := by
      dsimp only [gSeq, g]
      exact indicator_of_mem (mem_Ici.mpr hpos) (1 : ℝ → ℝ)
    have hrhs : g (-(1 / (2 * ((n : ℝ) + 1)))) = 0 := by
      dsimp only [g]
      exact indicator_of_notMem (not_le.mpr hneg) (1 : ℝ → ℝ)
    rw [hlhs, hrhs] at hval
    exact one_ne_zero hval
  have hC_ne : C ≠ Set.univ := by
    intro heq
    have h0 : (0 : ℝ) ∈ C := heq ▸ mem_univ 0
    exact h0 (mem_singleton 0)
  have hC_meas : MeasurableSet C := (measurableSet_singleton (0 : ℝ)).compl
  have hC_null : (P.map Z) Cᶜ = 0 := by
    rw [Measure.map_id, compl_compl]
    exact gaussianReal_std_singleton_zero 0
  have hconv : ∀ x ∈ C, ∀ u : ℕ → ℝ,
      Tendsto u atTop (𝓝 x) → Tendsto (fun n ↦ gSeq n (u n)) atTop (𝓝 (g x)) := by
    intro x hx u hu
    have hx_ne : x ≠ 0 := by simpa [C] using hx
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hsum : Tendsto (fun n ↦ u n + 1 / ((n : ℝ) + 1)) atTop (𝓝 x) := by
      simpa only [add_zero] using hu.add hinv
    rcases hx_ne.lt_or_gt with hx_neg | hx_pos
    · have hg_x : g x = 0 := indicator_of_notMem (not_le.mpr hx_neg) (1 : ℝ → ℝ)
      rw [hg_x]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hsum.eventually (gt_mem_nhds hx_neg)] with n hn
      exact (indicator_of_notMem (not_le.mpr hn) (1 : ℝ → ℝ)).symm
    · have hg_x : g x = 1 := indicator_of_mem (mem_Ici.mpr hx_pos.le) (1 : ℝ → ℝ)
      rw [hg_x]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hsum.eventually (lt_mem_nhds hx_pos)] with n hn
      exact (indicator_of_mem (mem_Ici.mpr hn.le) (1 : ℝ → ℝ)).symm
  have h_comp : TendstoInDistribution (fun n ω ↦ gSeq n (X n ω)) atTop (g ∘ Z) (fun _ ↦ P) P :=
    TendstoInDistribution.comp_of_continuous_converges hXZ hgSeq_meas hg_meas
      hC_meas hC_null hconv
  exact ⟨P, inferInstance, X, Z, gSeq, g, C, gaussianReal_std_singleton_zero,
    hC_ne, hgSeq_not_cont, hg_not_cont, hgSeq_ne_g, hC_meas, hC_null, hXZ, hconv, h_comp⟩

/-- Sharpness of continuous convergence (`hconv`) in
`PaperLib.MeasureTheory.TendstoInDistribution.comp_of_continuous_converges` and
`PaperLib.MeasureTheory.TendstoInDistribution.comp_of_continuous_converges_univ`: under a
non-atomic Borel probability measure `P` on `ℝ`, there exist random variables `X n →ᵈ Z` and
globally continuous maps `gSeq n : ℝ → ℝ` and `g : ℝ → ℝ` such that `gSeq n x → g x` pointwise for
every `x : ℝ`, yet `fun n ω ↦ gSeq n (X n ω)` fails to converge in distribution to `g ∘ Z`. -/
theorem exists_not_tendstoInDistribution_comp_of_pointwise_tendsto :
    ∃ (P : Measure ℝ) (_ : IsProbabilityMeasure P)
      (X : ℕ → ℝ → ℝ) (Z : ℝ → ℝ) (gSeq : ℕ → ℝ → ℝ) (g : ℝ → ℝ),
      (∀ x : ℝ, P {x} = 0) ∧
      (∀ n : ℕ, Continuous (gSeq n)) ∧
      Continuous g ∧
      TendstoInDistribution X atTop Z (fun _ ↦ P) P ∧
      (∀ x : ℝ, Tendsto (fun n ↦ gSeq n x) atTop (𝓝 (g x))) ∧
      ¬ TendstoInDistribution (fun n ω ↦ gSeq n (X n ω)) atTop (g ∘ Z) (fun _ ↦ P) P := by
  let P : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
  let X (n : ℕ) (ω : ℝ) : ℝ := |ω| / ((n : ℝ) + 1)
  let Z : ℝ → ℝ := fun _ ↦ 0
  let gSeq (n : ℕ) (x : ℝ) : ℝ := max 0 (1 - |((n : ℝ) + 1) * x - 1|)
  let g : ℝ → ℝ := fun _ ↦ 0
  have hX_meas (n : ℕ) : Measurable (X n) := by fun_prop
  have hgSeq_cont (n : ℕ) : Continuous (gSeq n) := by fun_prop
  have hXZ : TendstoInDistribution X atTop Z (fun _ ↦ P) P := by
    refine tendstoInDistribution_of_ae_tendsto (fun n ↦ (hX_meas n).aemeasurable)
      measurable_const.aemeasurable <| .of_forall fun ω ↦ ?_
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have heq (n : ℕ) : X n ω = |ω| * ((1 : ℝ) / ((n : ℝ) + 1)) := by
      dsimp [X]
      ring
    simp_rw [heq]
    simpa only [Z, mul_zero] using (tendsto_const_nhds (x := |ω|)).mul hinv
  have hpt (x : ℝ) : Tendsto (fun n ↦ gSeq n x) atTop (𝓝 (g x)) := by
    rcases le_or_gt x 0 with hx_le | hx_pos
    · refine tendsto_const_nhds.congr' <| .of_forall fun n ↦ ?_
      have hmul : ((n : ℝ) + 1) * x ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hx_le
      have habs : 1 ≤ |((n : ℝ) + 1) * x - 1| := by
        rw [abs_of_neg (by linarith)]
        linarith
      exact (max_eq_left (by linarith)).symm
    · have hlin : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1) * x)) atTop atTop :=
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const hx_pos
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hlin.eventually_ge_atTop 2] with n hn
      have habs : 1 ≤ |((n : ℝ) + 1) * x - 1| := by
        rw [abs_of_nonneg (by linarith)]
        linarith
      exact (max_eq_left (by linarith)).symm
  have h_not : ¬ TendstoInDistribution (fun n ω ↦ gSeq n (X n ω)) atTop (g ∘ Z) (fun _ ↦ P) P := by
    intro hcomp
    let W : ℝ → ℝ := fun ω ↦ max 0 (1 - |(|ω| - 1)|)
    have hW_meas : Measurable W := by fun_prop
    have hcomp_eq : (fun n ω ↦ gSeq n (X n ω)) = fun _ : ℕ ↦ W := by
      ext n ω
      dsimp only [gSeq, X, W]
      have hmul : ((n : ℝ) + 1) * (|ω| / ((n : ℝ) + 1)) = |ω| :=
        mul_div_cancel₀ |ω| (by positivity)
      rw [hmul]
    have hW_tendsto :
        TendstoInDistribution (fun n ω ↦ gSeq n (X n ω)) atTop W (fun _ ↦ P) P := by
      rw [hcomp_eq]
      exact tendstoInDistribution_const hW_meas.aemeasurable
    have hmap_eq : P.map W = P.map (g ∘ Z) :=
      tendstoInDistribution_unique (fun n ω ↦ gSeq n (X n ω)) hW_tendsto hcomp
    have hval := congrArg (fun ν : Measure ℝ ↦ ν (Ici (1 / 2 : ℝ))) hmap_eq
    have hgZ_meas : Measurable (g ∘ Z) := measurable_const
    rw [Measure.map_apply hW_meas measurableSet_Ici,
      Measure.map_apply hgZ_meas measurableSet_Ici] at hval
    have hrhs : ((g ∘ Z) ⁻¹' Ici (1 / 2 : ℝ)) = ∅ := by
      ext ω
      simp [g, Z]
    rw [hrhs, measure_empty] at hval
    have hsub : Ico (1 / 2 : ℝ) (3 / 2 : ℝ) ⊆ W ⁻¹' Ici (1 / 2 : ℝ) := by
      intro ω hω
      rcases hω with ⟨hω₁, hω₂⟩
      simp only [W, mem_preimage, mem_Ici]
      have hω_abs : |ω| = ω := abs_of_pos (by linarith)
      rw [hω_abs]
      have habs : |ω - 1| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hhalf : (1 / 2 : ℝ) ≤ 1 - |ω - 1| := by linarith
      exact hhalf.trans (le_max_right 0 (1 - |ω - 1|))
    have hzero : P (Ico (1 / 2 : ℝ) (3 / 2 : ℝ)) = 0 :=
      nonpos_iff_eq_zero.mp (hval ▸ measure_mono hsub)
    have hvol : volume (Ico (1 / 2 : ℝ) (3 / 2 : ℝ)) = 0 :=
      ProbabilityTheory.gaussianReal_absolutelyContinuous' 0 one_ne_zero hzero
    rw [Real.volume_Ico, ENNReal.ofReal_eq_zero] at hvol
    linarith
  exact ⟨P, inferInstance, X, Z, gSeq, g, gaussianReal_std_singleton_zero,
    hgSeq_cont, continuous_const, hXZ, hpt, h_not⟩

end Witnesses

end PaperLib.MeasureTheory
