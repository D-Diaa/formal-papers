module

public import PaperLib.Analysis.NormaloidOperator.StrongDirectIntegral
public import PaperLib.Analysis.UnboundedOperator.FormResolventDiff

import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.InnerProductSpace.Coercive
import TauCeti.Analysis.Normed.Operator.Resolvent.NeumannSeries
import TauCeti.Analysis.Normed.Operator.Resolvent.Unbounded

/-!
# Direct Integrals of Unbounded Closed-Form Operators

Bridge between strongly measurable bounded operator direct integrals
(`ContinuousLinearMap.strongDecomposableOp`) and unbounded closed-form operators
(`MagneticSchrodinger.formOperator`, `MagneticSchrodinger.formResolventSub`):
1. Separability-free essential bounds (`norm_strongDecomposableOp_le_of_ae_norm_le`),
   continuous-fiber norm formulas (`norm_strongDecomposableOp_eq_iSup_of_strongContinuousOn`,
   `norm_strongDecomposableOp_eq_iSup_of_continuousOn`), and norm/strong convergence & `HasSum`.
2. Unitary conjugation `ContinuousLinearMap.unitaryConjStrongDecomposableOp`, norm formulas,
   full `*`-algebraic calculus, `adjoint`, and `IsSelfAdjoint` characterization.
3. Local Neumann series of `formResolventSub` and polygonal continuation on
   `{ζ : ℂ | ζ.im ≠ 0 ∨ ζ.re < c₀}`.
4. **Direct-Integral Closed-Form Operator Theorem**: `directIntegralForm`, Hermiticity, lower
   bounds, coercivity, self-adjointness, resolvent conjugation, forward/converse domain and
   action intertwining, plus a `[0, 1]` multiplication-potential witness.
-/

public section
noncomputable section
open MeasureTheory Filter Topology
open ContinuousLinearMap (DirectIntegral)
open scoped InnerProductSpace ComplexConjugate ENNReal NNReal LinearPMap

/-! ### Part 1: Separability-Free Bounds, Continuous-Fiber Norms, and Series Closure -/

namespace ContinuousLinearMap
section ContinuousFiberNorm
variable {Λ H : Type*} [MeasurableSpace Λ] {μ : Measure Λ}
  [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Separability-free essential-supremum upper bound on `‖strongDecomposableOp μ T hT‖`. -/
theorem norm_strongDecomposableOp_le_of_ae_norm_le {T : Λ → H →L[ℂ] H}
    (hT : IsStronglyMeasurableOpField μ T) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ᵐ ω ∂μ, ‖T ω‖ ≤ C) : ‖strongDecomposableOp μ T hT‖ ≤ C := by
  refine opNorm_le_bound _ hC fun f ↦ ?_
  have hae : (fun ω ↦ (strongDecomposableOp μ T hT f) ω) =ᵐ[μ]
      fun ω ↦ ((hT.memLp_apply f).toLp (fun ω ↦ T ω (f ω))) ω := by
    filter_upwards [strongDecomposableOp_apply_ae T hT f, (hT.memLp_apply f).coeFn_toLp]
      with ω h1 h2; rw [h1, h2]
  rw [Lp.ext hae]; exact norm_toLp_apply_le_of_ae_norm_le (hT.memLp_apply f) hC hbound

/-- On a topological support set `s`, strong continuity of `T` gives `BddAbove` on `s`. -/
theorem bddAbove_norm_range_of_strongContinuousOn [TopologicalSpace Λ] {s : Set Λ}
    (hsupp : ∀ ω ∈ s, ∀ U ∈ 𝓝 ω, 0 < μ (s ∩ U)) {T : Λ → H →L[ℂ] H}
    (hT : IsStronglyMeasurableOpField μ T) (hcont : ∀ x : H, ContinuousOn (fun ω ↦ T ω x) s) :
    BddAbove (Set.range fun ω : s ↦ ‖T ω.1‖) := by
  obtain ⟨C, hC⟩ := hT.2; refine ⟨max C 0, ?_⟩; rintro _ ⟨⟨ω₀, hω₀⟩, rfl⟩
  refine opNorm_le_bound _ (le_max_right C 0) fun x ↦ ?_; by_contra! hlt
  obtain ⟨U, hU, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp <|
    ((continuous_norm.comp_continuousOn (hcont x)).continuousWithinAt hω₀).preimage_mem_nhdsWithin
      (Ioi_mem_nhds hlt)
  refine (hsupp ω₀ hω₀ U hU).ne' (measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hC))
  have hxlt : max C 0 * ‖x‖ < ‖T ω x‖ := hsub ⟨hω.2, hω.1⟩
  have hnorm_gt : max C 0 < ‖T ω‖ := by
    by_contra hle; linarith [((T ω).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (not_lt.mp hle) (norm_nonneg _))]
  exact not_le.mpr ((le_max_left C 0).trans_lt hnorm_gt)

/-- **Continuous-fiber norm formula (strong continuity)** without `[SeparableSpace H]`. -/
theorem norm_strongDecomposableOp_eq_iSup_of_strongContinuousOn [TopologicalSpace Λ] [SigmaFinite μ]
    {s : Set Λ} (hs_ne : s.Nonempty) (hs_ae : ∀ᵐ ω ∂μ, ω ∈ s)
    (hsupp : ∀ ω ∈ s, ∀ U ∈ 𝓝 ω, 0 < μ (s ∩ U)) {T : Λ → H →L[ℂ] H}
    (hT : IsStronglyMeasurableOpField μ T) (hcont : ∀ x : H, ContinuousOn (fun ω ↦ T ω x) s)
    (hbdd : BddAbove (Set.range fun ω : s ↦ ‖T ω.1‖)) :
    ‖strongDecomposableOp μ T hT‖ = ⨆ ω : s, ‖T ω.1‖ := by
  have : Nonempty s := hs_ne.to_subtype
  have hM_nn : 0 ≤ ⨆ ω : s, ‖T ω.1‖ :=
    let ⟨ω₀, hω₀⟩ := hs_ne; (norm_nonneg _).trans (le_ciSup hbdd ⟨ω₀, hω₀⟩)
  refine le_antisymm (norm_strongDecomposableOp_le_of_ae_norm_le hT hM_nn <|
      hs_ae.mono fun ω hω ↦ le_ciSup hbdd ⟨ω, hω⟩) (ciSup_le fun ⟨ω₀, hω₀⟩ ↦ ?_)
  set N := ‖strongDecomposableOp μ T hT‖; refine opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  by_contra! hlt; dsimp only at hlt
  have hx_pos : 0 < ‖x‖ := by
    by_contra h0; rw [norm_eq_zero.mp (le_antisymm (not_lt.mp h0) (norm_nonneg x)),
      map_zero, norm_zero, mul_zero] at hlt; exact lt_irrefl 0 hlt
  set r := (N * ‖x‖ + ‖T ω₀ x‖) / 2
  have hr_gt : N * ‖x‖ < r := by dsimp only [r]; linarith
  have hr_lt : r < ‖T ω₀ x‖ := by dsimp only [r]; linarith
  have hr_pos : 0 < r := (mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans_lt hr_gt
  obtain ⟨U, hU, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp <|
    ((continuous_norm.comp_continuousOn (hcont x)).continuousWithinAt hω₀).preimage_mem_nhdsWithin
      (Ioi_mem_nhds hr_lt)
  set g := (hT.1 x).mk (fun ω ↦ T ω x); have hgg := (hT.1 x).ae_eq_mk; set E := {ω | r < ‖g ω‖}
  have hE_meas : MeasurableSet E :=
    measurableSet_lt measurable_const (hT.1 x).stronglyMeasurable_mk.norm.measurable
  have hE_pos : 0 < μ E := by
    have hcov : s ∩ U ⊆ E ∪ {ω | T ω x ≠ g ω} := fun ω hω ↦ by
      by_cases heq : T ω x = g ω
      · exact Or.inl (by change r < ‖g ω‖; rw [← heq]; exact hsub ⟨hω.2, hω.1⟩)
      · exact Or.inr heq
    have hle := (measure_mono hcov).trans (measure_union_le (μ := μ) E {ω | T ω x ≠ g ω})
    rw [ae_iff.mp hgg, add_zero] at hle; exact (hsupp ω₀ hω₀ U hU).trans_le hle
  obtain ⟨n, hn⟩ := lt_iSup_iff.mp (by rw [Measure.iSup_restrict_spanningSets]; exact hE_pos :
    0 < ⨆ i : ℕ, μ.restrict (spanningSets μ i) E)
  rw [Measure.restrict_apply hE_meas] at hn
  set F := E ∩ spanningSets μ n
  have hFm : MeasurableSet F := hE_meas.inter (measurableSet_spanningSets μ n)
  have hFlt : μ F < ⊤ :=
    (measure_mono Set.inter_subset_right).trans_lt (measure_spanningSets_lt_top μ n)
  set f := indicatorConstLp 2 hFm hFlt.ne x
  have hf_pos : 0 < ‖f‖ := by
    rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top]
    exact mul_pos hx_pos (Real.rpow_pos_of_pos (ENNReal.toReal_pos hn.ne' hFlt.ne) _)
  set c := r / ‖x‖; have hc_pos : 0 < c := div_pos hr_pos hx_pos
  have hle_ae : ∀ᵐ ω ∂μ, ‖c • f ω‖ ≤ ‖(strongDecomposableOp μ T hT f) ω‖ := by
    filter_upwards [strongDecomposableOp_apply_ae T hT f,
      indicatorConstLp_coeFn (p := 2) (hs := hFm) (hμs := hFlt.ne) (c := x), hgg]
      with ω hTf hfω hgω
    rw [hTf, hfω]; by_cases hm : ω ∈ F
    · simp only [Set.indicator_of_mem hm, norm_smul, Real.norm_of_nonneg hc_pos.le, c]
      rw [div_mul_cancel₀ _ hx_pos.ne', hgω]; exact (hm.1).le
    · simp [Set.indicator_of_notMem hm]
  have hnorm_ge : c * ‖f‖ ≤ ‖strongDecomposableOp μ T hT f‖ := by
    have h1 := eLpNorm_mono_ae (p := 2) ((Lp.aestronglyMeasurable f).const_smul c) hle_ae
    rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hc_pos.le] at h1
    have h3 := ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc_pos.le] at h3; simpa [Lp.norm_def] using h3
  have hc_le_N : c ≤ N :=
    le_of_mul_le_mul_right (hnorm_ge.trans (le_opNorm (strongDecomposableOp μ T hT) f)) hf_pos
  linarith [(lt_div_iff₀ hx_pos).mpr hr_gt]

/-- **Continuous-fiber norm formula (operator-norm continuity)** corollary. -/
theorem norm_strongDecomposableOp_eq_iSup_of_continuousOn [TopologicalSpace Λ] [SigmaFinite μ]
    {s : Set Λ} (hs_ne : s.Nonempty) (hs_ae : ∀ᵐ ω ∂μ, ω ∈ s)
    (hsupp : ∀ ω ∈ s, ∀ U ∈ 𝓝 ω, 0 < μ (s ∩ U)) {T : Λ → H →L[ℂ] H}
    (hT : IsStronglyMeasurableOpField μ T) (hcont : ContinuousOn T s) :
    ‖strongDecomposableOp μ T hT‖ = ⨆ ω : s, ‖T ω.1‖ :=
  have hstrong : ∀ x : H, ContinuousOn (fun ω ↦ T ω x) s := fun x ↦
    (ContinuousLinearMap.apply ℂ H x).continuous.comp_continuousOn hcont
  norm_strongDecomposableOp_eq_iSup_of_strongContinuousOn hs_ne hs_ae hsupp hT hstrong
    (bddAbove_norm_range_of_strongContinuousOn hsupp hT hstrong)
end ContinuousFiberNorm

section SeriesAndLimits
variable {Λ H : Type*} [MeasurableSpace Λ] {μ : Measure Λ}
  [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Closure of `IsStronglyMeasurableOpField` under a.e. pointwise strong limits. -/
theorem IsStronglyMeasurableOpField.of_tendsto_ae {T : ℕ → Λ → H →L[ℂ] H}
    (hT : ∀ n : ℕ, IsStronglyMeasurableOpField μ (T n)) {T₀ : Λ → H →L[ℂ] H}
    (hbound : ∃ C : ℝ, ∀ᵐ ω ∂μ, ‖T₀ ω‖ ≤ C)
    (htend : ∀ x : H, ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ T n ω x) atTop (𝓝 (T₀ ω x))) :
    IsStronglyMeasurableOpField μ T₀ :=
  ⟨fun x ↦ aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hT n).1 x) (htend x), hbound⟩

private lemma isStronglyMeasurableOpField_finset_sum {F : ℕ → Λ → H →L[ℂ] H}
    (hF : ∀ n : ℕ, IsStronglyMeasurableOpField μ (F n)) (N : ℕ) :
    IsStronglyMeasurableOpField μ (fun ω ↦ ∑ n ∈ Finset.range N, F n ω) := by
  induction N with
  | zero => simpa using isStronglyMeasurableOpField_zero (μ := μ) (H := H)
  | succ N ih => simpa [Finset.sum_range_succ] using ih.add (hF N)

/-- Closure of `IsStronglyMeasurableOpField` under a.e. norm-majorized `HasSum` series. -/
theorem IsStronglyMeasurableOpField.of_hasSum {F : ℕ → Λ → H →L[ℂ] H}
    (hF : ∀ n : ℕ, IsStronglyMeasurableOpField μ (F n)) {T : Λ → H →L[ℂ] H} {c : ℕ → ℝ}
    (hc : Summable c) (hF_bd : ∀ n : ℕ, ∀ᵐ ω ∂μ, ‖F n ω‖ ≤ c n)
    (hsum : ∀ᵐ ω ∂μ, HasSum (fun n : ℕ ↦ F n ω) (T ω)) : IsStronglyMeasurableOpField μ T := by
  by_cases hμ : μ = 0
  · subst hμ; exact ⟨fun _ ↦ aestronglyMeasurable_zero_measure _, ⟨0, by simp⟩⟩
  · have : (ae μ).NeBot := ae_neBot.mpr hμ
    have hc_nn : ∀ n, 0 ≤ c n := fun n ↦ let ⟨_, hω⟩ := (hF_bd n).exists; (norm_nonneg _).trans hω
    have hbound : ∃ C : ℝ, ∀ᵐ ω ∂μ, ‖T ω‖ ≤ C := by
      refine ⟨∑' n, c n, ?_⟩; filter_upwards [hsum, ae_all_iff.mpr hF_bd] with ω hω hbd
      exact le_of_tendsto hω.tendsto_sum_nat.norm <| Eventually.of_forall fun N ↦
        (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun n _ ↦ hbd n).trans <|
          hc.sum_le_tsum (Finset.range N) fun n _ ↦ hc_nn n
    refine IsStronglyMeasurableOpField.of_tendsto_ae (isStronglyMeasurableOpField_finset_sum hF)
      hbound fun x ↦ ?_
    filter_upwards [hsum] with ω hω
    simpa [ContinuousLinearMap.apply_apply, Function.comp_def, sum_apply] using
      ((ContinuousLinearMap.apply ℂ H x).continuous.tendsto (T ω)).comp hω.tendsto_sum_nat

/-- Operator-norm convergence of `strongDecomposableOp` from uniform essential convergence. -/
theorem tendsto_strongDecomposableOp_of_ae_norm_tendsto {α : Type*} {l : Filter α}
    {T : α → Λ → H →L[ℂ] H} {T₀ : Λ → H →L[ℂ] H}
    (hT : ∀ i : α, IsStronglyMeasurableOpField μ (T i)) (hT₀ : IsStronglyMeasurableOpField μ T₀)
    (htend : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ᵐ ω ∂μ, ‖T i ω - T₀ ω‖ ≤ ε) :
    Tendsto (fun i ↦ strongDecomposableOp μ (T i) (hT i)) l
      (𝓝 (strongDecomposableOp μ T₀ hT₀)) := by
  rw [Metric.tendsto_nhds]; intro ε hε; filter_upwards [htend (ε / 2) (half_pos hε)] with i hi
  rw [dist_eq_norm, strongDecomposableOp_sub]
  exact (norm_strongDecomposableOp_le_of_ae_norm_le ((hT i).sub hT₀)
    (half_pos hε).le hi).trans_lt (half_lt_self hε)

/-- Operator-norm convergence of `strongDecomposableOp` from scalar essential bound `c i → 0`. -/
theorem tendsto_strongDecomposableOp_of_ae_norm_le {α : Type*} {l : Filter α}
    {T : α → Λ → H →L[ℂ] H} {T₀ : Λ → H →L[ℂ] H}
    (hT : ∀ i : α, IsStronglyMeasurableOpField μ (T i)) (hT₀ : IsStronglyMeasurableOpField μ T₀)
    {c : α → ℝ} (hc : Tendsto c l (𝓝 0))
    (hbound : ∀ᶠ i in l, ∀ᵐ ω ∂μ, ‖T i ω - T₀ ω‖ ≤ c i) :
    Tendsto (fun i ↦ strongDecomposableOp μ (T i) (hT i)) l
      (𝓝 (strongDecomposableOp μ T₀ hT₀)) := by
  refine tendsto_strongDecomposableOp_of_ae_norm_tendsto hT hT₀ fun ε hε ↦ ?_
  filter_upwards [hbound, Metric.tendsto_nhds.mp hc ε hε] with i hi hci
  rw [Real.dist_eq, sub_zero] at hci
  exact hi.mono fun _ hω ↦ hω.trans ((le_abs_self _).trans hci.le)

/-- Operator-norm `HasSum` for `strongDecomposableOp` from an a.e. norm-majorized series. -/
theorem hasSum_strongDecomposableOp_of_ae_norm_le {F : ℕ → Λ → H →L[ℂ] H}
    (hF : ∀ n : ℕ, IsStronglyMeasurableOpField μ (F n)) {T : Λ → H →L[ℂ] H}
    (hT : IsStronglyMeasurableOpField μ T) {c : ℕ → ℝ} (hc : Summable c)
    (hF_bd : ∀ n : ℕ, ∀ᵐ ω ∂μ, ‖F n ω‖ ≤ c n)
    (hsum : ∀ᵐ ω ∂μ, HasSum (fun n : ℕ ↦ F n ω) (T ω)) :
    HasSum (fun n : ℕ ↦ strongDecomposableOp μ (F n) (hF n)) (strongDecomposableOp μ T hT) := by
  by_cases hμ : μ = 0
  · subst hμ; have h0 : ∀ (A : Λ → H →L[ℂ] H) (hA : IsStronglyMeasurableOpField (0 : Measure Λ) A),
        strongDecomposableOp (0 : Measure Λ) A hA = 0 := fun A hA ↦
      norm_le_zero_iff.mp (norm_strongDecomposableOp_le_of_ae_norm_le hA le_rfl (by simp))
    simp [h0]
  · have : (ae μ).NeBot := ae_neBot.mpr hμ
    have hc_nn : ∀ n, 0 ≤ c n := fun n ↦ let ⟨_, hω⟩ := (hF_bd n).exists; (norm_nonneg _).trans hω
    rw [hasSum_iff_tendsto_nat_of_summable_norm (hc.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      fun n ↦ norm_strongDecomposableOp_le_of_ae_norm_le (hF n) (hc_nn n) (hF_bd n))]
    let S : ℕ → Λ → H →L[ℂ] H := fun N ω ↦ ∑ n ∈ Finset.range N, F n ω
    have hS := isStronglyMeasurableOpField_finset_sum hF
    have hS_eq : ∀ N, (∑ n ∈ Finset.range N, strongDecomposableOp μ (F n) (hF n)) =
        strongDecomposableOp μ (S N) (hS N) := fun N ↦ by
      induction N with
      | zero => rw [Finset.sum_range_zero, ← strongDecomposableOp_zero (μ := μ) (H := H)]
                exact strongDecomposableOp_congr_ae _ _ (.of_forall fun _ ↦ rfl)
      | succ N ih => rw [Finset.sum_range_succ, ih, strongDecomposableOp_add]
                     exact strongDecomposableOp_congr_ae _ _
                       (.of_forall fun ω ↦ by simp [S, Finset.sum_range_succ])
    simp_rw [hS_eq]
    have htail_lim : Tendsto (fun N ↦ (∑' n, c n) - ∑ n ∈ Finset.range N, c n) atTop (𝓝 0) := by
      simpa only [sub_self] using
        (tendsto_const_nhds (x := ∑' n, c n)).sub hc.hasSum.tendsto_sum_nat
    refine tendsto_strongDecomposableOp_of_ae_norm_le hS hT htail_lim
      (Eventually.of_forall fun N ↦ ?_)
    filter_upwards [hsum, ae_all_iff.mpr hF_bd] with ω hω hbd
    have hdiff : HasSum (fun n ↦ F (n + N) ω) (T ω - S N ω) := by
      simpa [S] using (hasSum_nat_add_iff' N).mpr hω
    have htc : HasSum (fun n ↦ c (n + N)) ((∑' n, c n) - ∑ n ∈ Finset.range N, c n) := by
      simpa using (hasSum_nat_add_iff' N).mpr hc.hasSum
    rw [norm_sub_rev]; refine le_of_tendsto hdiff.tendsto_sum_nat.norm (Eventually.of_forall fun K ↦
      (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun n _ ↦ hbd (n + N)).trans <|
        (htc.summable.sum_le_tsum (Finset.range K) (fun n _ ↦ hc_nn (n + N))).trans_eq htc.tsum_eq)
end SeriesAndLimits

/-! ### Part 2: Unitary Conjugation of Strongly Measurable Decomposable Operators -/

section UnitaryConjStrongDecomposable
variable {Λ H_tot H_fib : Type*} [MeasurableSpace Λ] {μ : Measure Λ}
  [NormedAddCommGroup H_tot] [NormedSpace ℂ H_tot] [NormedAddCommGroup H_fib] [NormedSpace ℂ H_fib]

/-- Unitary conjugation `(U.symm : _) ∘L strongDecomposableOp μ T hT ∘L (U : _)`. -/
@[expose] def unitaryConjStrongDecomposableOp (U : H_tot ≃ₗᵢ[ℂ] DirectIntegral μ H_fib)
    (T : Λ → H_fib →L[ℂ] H_fib) (hT : IsStronglyMeasurableOpField μ T) : H_tot →L[ℂ] H_tot :=
  (U.symm : DirectIntegral μ H_fib →L[ℂ] H_tot) ∘L strongDecomposableOp μ T hT ∘L
    (U : H_tot →L[ℂ] DirectIntegral μ H_fib)

theorem unitaryConjStrongDecomposableOp_def (U : H_tot ≃ₗᵢ[ℂ] DirectIntegral μ H_fib)
    (T : Λ → H_fib →L[ℂ] H_fib) (hT : IsStronglyMeasurableOpField μ T) :
    unitaryConjStrongDecomposableOp U T hT = (U.symm : DirectIntegral μ H_fib →L[ℂ] H_tot) ∘L
      strongDecomposableOp μ T hT ∘L (U : H_tot →L[ℂ] DirectIntegral μ H_fib) := rfl
@[simp, grind =] theorem unitaryConjStrongDecomposableOp_apply
    (U : H_tot ≃ₗᵢ[ℂ] DirectIntegral μ H_fib) (T : Λ → H_fib →L[ℂ] H_fib)
    (hT : IsStronglyMeasurableOpField μ T) (x : H_tot) :
    unitaryConjStrongDecomposableOp U T hT x = U.symm (strongDecomposableOp μ T hT (U x)) := rfl
theorem apply_unitaryConjStrongDecomposableOp_ae (U : H_tot ≃ₗᵢ[ℂ] DirectIntegral μ H_fib)
    (T : Λ → H_fib →L[ℂ] H_fib) (hT : IsStronglyMeasurableOpField μ T) (x : H_tot) :
    ∀ᵐ ω ∂μ, (U (unitaryConjStrongDecomposableOp U T hT x)) ω = T ω ((U x) ω) := by
  rw [unitaryConjStrongDecomposableOp_apply, U.apply_symm_apply]
  exact strongDecomposableOp_apply_ae T hT (U x)
theorem unitaryConjStrongDecomposableOp_congr_ae (U : H_tot ≃ₗᵢ[ℂ] DirectIntegral μ H_fib)
    {S T : Λ → H_fib →L[ℂ] H_fib} (hS : IsStronglyMeasurableOpField μ S)
    (hT : IsStronglyMeasurableOpField μ T) (h : S =ᵐ[μ] T) :
    unitaryConjStrongDecomposableOp U S hS = unitaryConjStrongDecomposableOp U T hT := by
  rw [unitaryConjStrongDecomposableOp_def, unitaryConjStrongDecomposableOp_def,
    strongDecomposableOp_congr_ae hS hT h]
theorem norm_unitaryConjStrongDecomposableOp_eq (U : H_tot ≃ₗᵢ[ℂ] DirectIntegral μ H_fib)
    (T : Λ → H_fib →L[ℂ] H_fib) (hT : IsStronglyMeasurableOpField μ T) :
    ‖unitaryConjStrongDecomposableOp U T hT‖ = ‖strongDecomposableOp μ T hT‖ :=
  norm_linearIsometryEquiv_conj U (strongDecomposableOp μ T hT)
theorem norm_unitaryConjStrongDecomposableOp_le_of_ae_norm_le
    (U : H_tot ≃ₗᵢ[ℂ] DirectIntegral μ H_fib) {T : Λ → H_fib →L[ℂ] H_fib}
    (hT : IsStronglyMeasurableOpField μ T) {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ᵐ ω ∂μ, ‖T ω‖ ≤ C) :
    ‖unitaryConjStrongDecomposableOp U T hT‖ ≤ C :=
  (norm_unitaryConjStrongDecomposableOp_eq U T hT).symm ▸
    norm_strongDecomposableOp_le_of_ae_norm_le hT hC hbound
theorem norm_unitaryConjStrongDecomposableOp_eq_iSup_of_strongContinuousOn
    [TopologicalSpace Λ] [SigmaFinite μ] (U : H_tot ≃ₗᵢ[ℂ] DirectIntegral μ H_fib)
    {s : Set Λ} (hs_ne : s.Nonempty) (hs_ae : ∀ᵐ ω ∂μ, ω ∈ s)
    (hsupp : ∀ ω ∈ s, ∀ U_nb ∈ 𝓝 ω, 0 < μ (s ∩ U_nb)) {T : Λ → H_fib →L[ℂ] H_fib}
    (hT : IsStronglyMeasurableOpField μ T) (hcont : ∀ x : H_fib, ContinuousOn (fun ω ↦ T ω x) s)
    (hbdd : BddAbove (Set.range fun ω : s ↦ ‖T ω.1‖)) :
    ‖unitaryConjStrongDecomposableOp U T hT‖ = ⨆ ω : s, ‖T ω.1‖ :=
  (norm_unitaryConjStrongDecomposableOp_eq U T hT).symm ▸
    norm_strongDecomposableOp_eq_iSup_of_strongContinuousOn hs_ne hs_ae hsupp hT hcont hbdd
theorem norm_unitaryConjStrongDecomposableOp_eq_iSup_of_continuousOn
    [TopologicalSpace Λ] [SigmaFinite μ] (U : H_tot ≃ₗᵢ[ℂ] DirectIntegral μ H_fib)
    {s : Set Λ} (hs_ne : s.Nonempty) (hs_ae : ∀ᵐ ω ∂μ, ω ∈ s)
    (hsupp : ∀ ω ∈ s, ∀ U_nb ∈ 𝓝 ω, 0 < μ (s ∩ U_nb)) {T : Λ → H_fib →L[ℂ] H_fib}
    (hT : IsStronglyMeasurableOpField μ T) (hcont : ContinuousOn T s) :
    ‖unitaryConjStrongDecomposableOp U T hT‖ = ⨆ ω : s, ‖T ω.1‖ :=
  (norm_unitaryConjStrongDecomposableOp_eq U T hT).symm ▸
    norm_strongDecomposableOp_eq_iSup_of_continuousOn hs_ne hs_ae hsupp hT hcont
@[simp] theorem unitaryConjStrongDecomposableOp_zero (U : H_tot ≃ₗᵢ[ℂ] DirectIntegral μ H_fib) :
    unitaryConjStrongDecomposableOp U (0 : Λ → H_fib →L[ℂ] H_fib)
      isStronglyMeasurableOpField_zero = 0 := by ext x; simp [strongDecomposableOp_zero]
@[simp] theorem unitaryConjStrongDecomposableOp_one (U : H_tot ≃ₗᵢ[ℂ] DirectIntegral μ H_fib) :
    unitaryConjStrongDecomposableOp U (fun _ : Λ ↦ (1 : H_fib →L[ℂ] H_fib))
      isStronglyMeasurableOpField_one = 1 := by ext x; simp [strongDecomposableOp_one]
theorem unitaryConjStrongDecomposableOp_add (U : H_tot ≃ₗᵢ[ℂ] DirectIntegral μ H_fib)
    {S T : Λ → H_fib →L[ℂ] H_fib} (hS : IsStronglyMeasurableOpField μ S)
    (hT : IsStronglyMeasurableOpField μ T) :
    unitaryConjStrongDecomposableOp U S hS + unitaryConjStrongDecomposableOp U T hT =
      unitaryConjStrongDecomposableOp U (fun ω ↦ S ω + T ω) (hS.add hT) :=
  ContinuousLinearMap.ext fun x ↦ by
    rw [_root_.add_apply, unitaryConjStrongDecomposableOp_apply,
      unitaryConjStrongDecomposableOp_apply, unitaryConjStrongDecomposableOp_apply,
      ← map_add, ← _root_.add_apply, strongDecomposableOp_add]
theorem unitaryConjStrongDecomposableOp_sub (U : H_tot ≃ₗᵢ[ℂ] DirectIntegral μ H_fib)
    {S T : Λ → H_fib →L[ℂ] H_fib} (hS : IsStronglyMeasurableOpField μ S)
    (hT : IsStronglyMeasurableOpField μ T) :
    unitaryConjStrongDecomposableOp U S hS - unitaryConjStrongDecomposableOp U T hT =
      unitaryConjStrongDecomposableOp U (fun ω ↦ S ω - T ω) (hS.sub hT) :=
  ContinuousLinearMap.ext fun x ↦ by
    rw [_root_.sub_apply, unitaryConjStrongDecomposableOp_apply,
      unitaryConjStrongDecomposableOp_apply, unitaryConjStrongDecomposableOp_apply,
      ← map_sub, ← _root_.sub_apply, strongDecomposableOp_sub]
theorem unitaryConjStrongDecomposableOp_smul (U : H_tot ≃ₗᵢ[ℂ] DirectIntegral μ H_fib)
    (c : ℂ) {T : Λ → H_fib →L[ℂ] H_fib} (hT : IsStronglyMeasurableOpField μ T) :
    c • unitaryConjStrongDecomposableOp U T hT =
      unitaryConjStrongDecomposableOp U (fun ω ↦ c • T ω) (hT.smul c) :=
  ContinuousLinearMap.ext fun x ↦ by
    rw [_root_.smul_apply, unitaryConjStrongDecomposableOp_apply,
      unitaryConjStrongDecomposableOp_apply, ← map_smul, ← _root_.smul_apply,
      strongDecomposableOp_smul]
theorem unitaryConjStrongDecomposableOp_mul (U : H_tot ≃ₗᵢ[ℂ] DirectIntegral μ H_fib)
    {T S : Λ → H_fib →L[ℂ] H_fib} (hT : IsStronglyMeasurableOpField μ T)
    (hS : IsStronglyMeasurableOpField μ S) :
    unitaryConjStrongDecomposableOp U T hT * unitaryConjStrongDecomposableOp U S hS =
      unitaryConjStrongDecomposableOp U (fun ω ↦ T ω * S ω) (hT.mul hS) :=
  ContinuousLinearMap.ext fun x ↦ by
    rw [_root_.mul_apply_eq_comp, unitaryConjStrongDecomposableOp_apply,
      unitaryConjStrongDecomposableOp_apply, unitaryConjStrongDecomposableOp_apply,
      U.apply_symm_apply, ← _root_.mul_apply_eq_comp, strongDecomposableOp_mul]
theorem unitaryConjStrongDecomposableOp_pow (U : H_tot ≃ₗᵢ[ℂ] DirectIntegral μ H_fib)
    {T : Λ → H_fib →L[ℂ] H_fib} (hT : IsStronglyMeasurableOpField μ T) (n : ℕ) :
    (unitaryConjStrongDecomposableOp U T hT) ^ n =
      unitaryConjStrongDecomposableOp U (fun ω ↦ (T ω) ^ n) (hT.pow n) := by
  induction n with
  | zero => rw [pow_zero, ← unitaryConjStrongDecomposableOp_one U]
            exact unitaryConjStrongDecomposableOp_congr_ae U _ _ (.of_forall fun _ ↦ by simp)
  | succ n ih => rw [pow_succ, ih, unitaryConjStrongDecomposableOp_mul]
                 exact unitaryConjStrongDecomposableOp_congr_ae U _ _
                   (.of_forall fun _ ↦ by simp [pow_succ])
/-- Operator-norm `HasSum` for unitarily conjugated strong decomposable operators. -/
theorem hasSum_unitaryConjStrongDecomposableOp_of_ae_norm_le
    (U : H_tot ≃ₗᵢ[ℂ] DirectIntegral μ H_fib) {F : ℕ → Λ → H_fib →L[ℂ] H_fib}
    (hF : ∀ n : ℕ, IsStronglyMeasurableOpField μ (F n)) {T : Λ → H_fib →L[ℂ] H_fib}
    (hT : IsStronglyMeasurableOpField μ T) {c : ℕ → ℝ} (hc : Summable c)
    (hF_bd : ∀ n : ℕ, ∀ᵐ ω ∂μ, ‖F n ω‖ ≤ c n)
    (hsum : ∀ᵐ ω ∂μ, HasSum (fun n : ℕ ↦ F n ω) (T ω)) :
    HasSum (fun n : ℕ ↦ unitaryConjStrongDecomposableOp U (F n) (hF n))
      (unitaryConjStrongDecomposableOp U T hT) := by
  let conjCLM : (DirectIntegral μ H_fib →L[ℂ] DirectIntegral μ H_fib) →L[ℂ] (H_tot →L[ℂ] H_tot) :=
    LinearMap.mkContinuous
      { toFun := fun A ↦ (U.symm : DirectIntegral μ H_fib →L[ℂ] H_tot) ∘L A ∘L
          (U : H_tot →L[ℂ] DirectIntegral μ H_fib)
        map_add' := fun _ _ ↦ by ext x; simp
        map_smul' := fun _ _ ↦ by ext x; simp }
      1 fun A ↦ by rw [one_mul]; exact (norm_linearIsometryEquiv_conj U A).le
  exact (hasSum_strongDecomposableOp_of_ae_norm_le hF hT hc hF_bd hsum).map conjCLM
    conjCLM.continuous
end UnitaryConjStrongDecomposable

section UnitaryConjAdjoint
variable {Λ H_tot H_fib : Type*} [MeasurableSpace Λ] {μ : Measure Λ}
  [NormedAddCommGroup H_tot] [InnerProductSpace ℂ H_tot] [CompleteSpace H_tot]
  [NormedAddCommGroup H_fib] [InnerProductSpace ℂ H_fib] [CompleteSpace H_fib]
  [TopologicalSpace.SeparableSpace H_fib]
private lemma adjoint_linearIsometryEquiv_coe {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] (U : E ≃ₗᵢ[ℂ] F) : (U : E →L[ℂ] F).adjoint = (U.symm : F →L[ℂ] E) := by
  ext y; refine ext_inner_left ℂ fun x ↦ ?_; rw [ContinuousLinearMap.adjoint_inner_right]
  change ⟪U x, y⟫_ℂ = ⟪x, U.symm y⟫_ℂ; rw [← U.inner_map_map x (U.symm y), U.apply_symm_apply]
/-- Adjoint of `unitaryConjStrongDecomposableOp` is unitary conjugation of fiber adjoints. -/
theorem adjoint_unitaryConjStrongDecomposableOp (U : H_tot ≃ₗᵢ[ℂ] DirectIntegral μ H_fib)
    (T : Λ → H_fib →L[ℂ] H_fib) (hT : IsStronglyMeasurableOpField μ T) :
    (unitaryConjStrongDecomposableOp U T hT).adjoint =
      unitaryConjStrongDecomposableOp U (fun ω ↦ (T ω).adjoint) hT.adjoint := by
  rw [unitaryConjStrongDecomposableOp_def, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_comp, adjoint_linearIsometryEquiv_coe U,
    adjoint_linearIsometryEquiv_coe U.symm, LinearIsometryEquiv.symm_symm,
    adjoint_strongDecomposableOp, ContinuousLinearMap.comp_assoc]; rfl
/-- A unitarily conjugated strong decomposable operator is self-adjoint iff its fibers are a.e. -/
theorem isSelfAdjoint_unitaryConjStrongDecomposableOp_iff [SigmaFinite μ]
    (U : H_tot ≃ₗᵢ[ℂ] DirectIntegral μ H_fib) (T : Λ → H_fib →L[ℂ] H_fib)
    (hT : IsStronglyMeasurableOpField μ T) :
    IsSelfAdjoint (unitaryConjStrongDecomposableOp U T hT) ↔ ∀ᵐ ω ∂μ, IsSelfAdjoint (T ω) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', adjoint_unitaryConjStrongDecomposableOp]; constructor
  · intro h
    have hD : strongDecomposableOp μ (fun ω ↦ (T ω).adjoint) hT.adjoint =
        strongDecomposableOp μ T hT := ContinuousLinearMap.ext fun f ↦ by
      have h1 := congrArg (fun M : H_tot →L[ℂ] H_tot ↦ U (M (U.symm f))) h
      simpa only [unitaryConjStrongDecomposableOp_apply, U.apply_symm_apply] using h1
    rw [strongDecomposableOp_eq_iff] at hD
    exact hD.mono fun _ hω ↦ ContinuousLinearMap.isSelfAdjoint_iff'.mpr hω
  · intro h; exact unitaryConjStrongDecomposableOp_congr_ae U _ _
      (h.mono fun _ hω ↦ ContinuousLinearMap.isSelfAdjoint_iff'.mp hω)
end UnitaryConjAdjoint
end ContinuousLinearMap
/-! ### Part 3: Semibounded Resolvent Continuation and Form Neumann Expansions -/
private lemma neg_resolvent_pow_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (u v : ℂ) (R : E →L[ℂ] E) (n : ℕ) :
    (u - v) ^ n • (-R) ^ (n + 1) = -((v - u) ^ n • R ^ (n + 1)) := by
  rw [← neg_one_smul ℂ R, smul_pow, smul_smul, ← neg_smul]; refine congrArg (· • R ^ (n + 1)) ?_
  rw [pow_succ, ← mul_assoc, ← mul_pow, show (u - v) * (-1 : ℂ) = v - u by ring, mul_neg_one]

namespace LinearPMap
section SemiboundedContinuation
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
/-- Every `ζ` with `ζ.im ≠ 0 ∨ ζ.re < c₀` lies in `A.resolventSet` for `A.HasLowerBound c₀`. -/
theorem HasLowerBound.mem_resolventSet_of_im_ne_zero_or_lt {A : H →ₗ.[ℂ] H} {c₀ : ℝ}
    (hA_sa : IsSelfAdjoint A) (hA_lb : A.HasLowerBound c₀) {ζ : ℂ}
    (hζ : ζ.im ≠ 0 ∨ ζ.re < c₀) : ζ ∈ A.resolventSet := by
  rcases hζ with him | hre
  · exact hA_sa.mem_resolventSet_of_im_ne_zero him
  · refine hA_sa.mem_resolventSet_of_norm_le (sub_pos.mpr hre) fun x ↦ ?_
    exact (by rw [norm_sub_rev]; simpa using hA_lb.mul_norm_le_norm_sub_smul ζ.re x :
      (c₀ - ζ.re) * ‖(x : H)‖ ≤ ‖((ζ.re : ℝ) : ℂ) • (x : H) - A x‖).trans
      (hA_sa.isFormalAdjoint.norm_re_smul_sub_le_norm_smul_sub ζ x)
/-- Uniform resolvent norm bound on `{ζ : ℂ | ζ.im ≠ 0 ∨ ζ.re < c₀}` for `A.HasLowerBound c₀`. -/
theorem HasLowerBound.norm_resolvent_le_of_im_ne_zero_or_lt {A : H →ₗ.[ℂ] H} {c₀ : ℝ}
    (hA_sa : IsSelfAdjoint A) (hA_lb : A.HasLowerBound c₀) {ζ : ℂ}
    (hζ : ζ.im ≠ 0 ∨ ζ.re < c₀) : ‖A.resolvent ζ‖ ≤ (max |ζ.im| (c₀ - ζ.re))⁻¹ := by
  rcases le_total |ζ.im| (c₀ - ζ.re) with hle | hle
  · rw [max_eq_right hle]
    have hre : ζ.re < c₀ := by
      by_contra hnot; exact hζ.elim (fun h ↦ h (abs_nonpos_iff.mp (hle.trans (by linarith)))) hnot
    refine hA_sa.norm_resolvent_le_of_norm_le (sub_pos.mpr hre) fun x ↦ ?_
    exact (by rw [norm_sub_rev]; simpa using hA_lb.mul_norm_le_norm_sub_smul ζ.re x :
      (c₀ - ζ.re) * ‖(x : H)‖ ≤ ‖((ζ.re : ℝ) : ℂ) • (x : H) - A x‖).trans
      (hA_sa.isFormalAdjoint.norm_re_smul_sub_le_norm_smul_sub ζ x)
  · rw [max_eq_left hle]
    have him : ζ.im ≠ 0 := by
      by_contra him0; rw [him0, abs_zero] at hle
      exact hζ.elim (fun h ↦ h him0) (fun h ↦ by linarith)
    exact hA_sa.norm_resolvent_le him
/-- **Segment continuation of unitarily conjugated resolvents** inside
`{ζ : ℂ | ζ.im ≠ 0 ∨ ζ.re < c₀}`. -/
theorem HasLowerBound.directIntegral_resolvent_segment
    {Λ H_tot H_fib : Type*} [MeasurableSpace Λ] {μ : Measure Λ}
    [NormedAddCommGroup H_tot] [InnerProductSpace ℂ H_tot] [CompleteSpace H_tot]
    [NormedAddCommGroup H_fib] [InnerProductSpace ℂ H_fib] [CompleteSpace H_fib]
    (U : H_tot ≃ₗᵢ[ℂ] DirectIntegral μ H_fib)
    {A_tot : H_tot →ₗ.[ℂ] H_tot} {A_fib : Λ → H_fib →ₗ.[ℂ] H_fib} {c₀ : ℝ}
    (hA_tot_sa : IsSelfAdjoint A_tot) (hA_tot_lb : A_tot.HasLowerBound c₀)
    (hA_fib_sa : ∀ ω, IsSelfAdjoint (A_fib ω)) (hA_fib_lb : ∀ ω, (A_fib ω).HasLowerBound c₀)
    {ζ₀ ζ₁ : ℂ} (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (((1 - t : ℝ) : ℂ) * ζ₀ + (t : ℂ) * ζ₁).im ≠ 0 ∨
        (((1 - t : ℝ) : ℂ) * ζ₀ + (t : ℂ) * ζ₁).re < c₀)
    (h₀ : ∃ hsm : ContinuousLinearMap.IsStronglyMeasurableOpField μ
        (fun ω ↦ -((A_fib ω).resolvent ζ₀)),
      -(A_tot.resolvent ζ₀) = ContinuousLinearMap.unitaryConjStrongDecomposableOp U
        (fun ω ↦ -((A_fib ω).resolvent ζ₀)) hsm) :
    ∃ hsm : ContinuousLinearMap.IsStronglyMeasurableOpField μ
        (fun ω ↦ -((A_fib ω).resolvent ζ₁)),
      -(A_tot.resolvent ζ₁) = ContinuousLinearMap.unitaryConjStrongDecomposableOp U
        (fun ω ↦ -((A_fib ω).resolvent ζ₁)) hsm := by
  let γ : ℝ → ℂ := fun t ↦ ((1 - t : ℝ) : ℂ) * ζ₀ + (t : ℂ) * ζ₁
  obtain ⟨t_min, ht_mem, ht_min⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr zero_le_one)
    ((Complex.continuous_im.abs.max (continuous_const.sub Complex.continuous_re)).comp
      (((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul
        continuous_const).add ((Complex.continuous_ofReal.comp continuous_id).mul
          continuous_const))).continuousOn
  set δ := max |(γ t_min).im| (c₀ - (γ t_min).re)
  have hδ_pos : 0 < δ := (hseg t_min ht_mem).elim
    (fun h ↦ (abs_pos.mpr h).trans_le (le_max_left _ _))
    (fun h ↦ (sub_pos.mpr h).trans_le (le_max_right _ _))
  have hbd_tot : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      γ t ∈ A_tot.resolventSet ∧ ‖A_tot.resolvent (γ t)‖ ≤ δ⁻¹ := fun t ht ↦
    ⟨hA_tot_lb.mem_resolventSet_of_im_ne_zero_or_lt hA_tot_sa (hseg t ht),
      (hA_tot_lb.norm_resolvent_le_of_im_ne_zero_or_lt hA_tot_sa (hseg t ht)).trans
        (inv_anti₀ hδ_pos (ht_min ht))⟩
  have hbd_fib : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ ω : Λ,
      γ t ∈ (A_fib ω).resolventSet ∧ ‖(A_fib ω).resolvent (γ t)‖ ≤ δ⁻¹ := fun t ht ω ↦
    ⟨(hA_fib_lb ω).mem_resolventSet_of_im_ne_zero_or_lt (hA_fib_sa ω) (hseg t ht),
      ((hA_fib_lb ω).norm_resolvent_le_of_im_ne_zero_or_lt (hA_fib_sa ω) (hseg t ht)).trans
        (inv_anti₀ hδ_pos (ht_min ht))⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (‖ζ₁ - ζ₀‖ * δ⁻¹)
  let M := N + 1; have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  let z : ℕ → ℂ := fun k ↦ γ ((k : ℝ) / (M : ℝ))
  have hz_mem : ∀ k ≤ M, (k : ℝ) / (M : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun k hk ↦
    ⟨div_nonneg (Nat.cast_nonneg k) hM_pos.le, (div_le_one hM_pos).mpr (Nat.cast_le.mpr hk)⟩
  set r := (‖ζ₁ - ζ₀‖ / (M : ℝ)) * δ⁻¹; have hr_nn : 0 ≤ r := by positivity
  have hr_lt : r < 1 := ((div_lt_one hM_pos).mpr (hN.trans (by simp [M]))).trans_eq' (by ring)
  have hstep : ∀ k : ℕ, ‖z (k + 1) - z k‖ = ‖ζ₁ - ζ₀‖ / (M : ℝ) := fun k ↦ by
    rw [show z (k + 1) - z k = ((((M : ℝ)⁻¹ : ℝ) : ℂ)) * (ζ₁ - ζ₀) by simp [z, γ]; ring,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hM_pos.le), inv_mul_eq_div]
  have hclaim : ∀ k ≤ M, ∃ hsm : ContinuousLinearMap.IsStronglyMeasurableOpField μ
        (fun ω ↦ -((A_fib ω).resolvent (z k))),
      -(A_tot.resolvent (z k)) = ContinuousLinearMap.unitaryConjStrongDecomposableOp U
        (fun ω ↦ -((A_fib ω).resolvent (z k))) hsm := by
    intro k; induction k with
    | zero => intro _; simpa [z, γ] using h₀
    | succ k ih =>
      intro hk; obtain ⟨hsm_k, heq_k⟩ := ih (Nat.le_of_succ_le hk)
      set v := z k; set u := z (k + 1); have hv := hz_mem k (Nat.le_of_succ_le hk)
      have huv : ‖u - v‖ = ‖ζ₁ - ζ₀‖ / (M : ℝ) := hstep k
      have htot_sm : ‖u - v‖ * ‖A_tot.resolvent v‖ < 1 :=
        (mul_le_mul_of_nonneg_left (hbd_tot _ hv).2 (norm_nonneg _)).trans_lt
          (by simpa [huv] using hr_lt)
      have hfib_sm : ∀ ω, ‖u - v‖ * ‖(A_fib ω).resolvent v‖ < 1 := fun ω ↦
        (mul_le_mul_of_nonneg_left (hbd_fib _ hv ω).2 (norm_nonneg _)).trans_lt
          (by simpa [huv] using hr_lt)
      let F : ℕ → Λ → H_fib →L[ℂ] H_fib := fun n ω ↦
        (u - v) ^ n • (-((A_fib ω).resolvent v)) ^ (n + 1)
      have hF := fun n ↦ (hsm_k.pow (n + 1)).smul ((u - v) ^ n)
      have hF_bd : ∀ n, ∀ᵐ ω ∂μ, ‖F n ω‖ ≤ r ^ n * δ⁻¹ := fun n ↦ .of_forall fun ω ↦ by
        simp only [F, norm_smul, norm_pow]
        calc ‖u - v‖ ^ n * ‖(-((A_fib ω).resolvent v)) ^ (n + 1)‖
            ≤ ‖u - v‖ ^ n * ‖-((A_fib ω).resolvent v)‖ ^ (n + 1) := by
              gcongr; exact norm_pow_le' _ (Nat.succ_pos n)
          _ ≤ ‖u - v‖ ^ n * (δ⁻¹) ^ (n + 1) := by gcongr; rw [norm_neg]; exact (hbd_fib _ hv ω).2
          _ = r ^ n * δ⁻¹ := by rw [huv, pow_succ, mul_pow]; ring
      have hF_sum : ∀ᵐ ω ∂μ, HasSum (fun n ↦ F n ω) (-((A_fib ω).resolvent u)) := .of_forall fun ω ↦
        (LinearPMap.hasSum_resolvent (hbd_fib _ hv ω).1 (hfib_sm ω)).neg.congr_fun fun n ↦
          neg_resolvent_pow_smul u v ((A_fib ω).resolvent v) n
      have hsumm := (summable_geometric_of_lt_one hr_nn hr_lt).mul_right δ⁻¹
      have hsm_u := ContinuousLinearMap.IsStronglyMeasurableOpField.of_hasSum hF hsumm hF_bd hF_sum
      have hsum_U : HasSum (fun n ↦ (u - v) ^ n • (-(A_tot.resolvent v)) ^ (n + 1))
          (ContinuousLinearMap.unitaryConjStrongDecomposableOp U
            (fun ω ↦ -((A_fib ω).resolvent u)) hsm_u) :=
        (ContinuousLinearMap.hasSum_unitaryConjStrongDecomposableOp_of_ae_norm_le
          U hF hsm_u hsumm hF_bd hF_sum).congr_fun fun n ↦ by
          rw [heq_k, ContinuousLinearMap.unitaryConjStrongDecomposableOp_pow,
            ContinuousLinearMap.unitaryConjStrongDecomposableOp_smul]
      exact ⟨hsm_u, ((LinearPMap.hasSum_resolvent (hbd_tot _ hv).1 htot_sm).neg.congr_fun fun n ↦
        neg_resolvent_pow_smul u v (A_tot.resolvent v) n).unique hsum_U⟩
  simpa only [show z M = ζ₁ by simp [z, γ]] using hclaim M le_rfl

private lemma seg_to_real_lt_mem (c₀ : ℝ) {ζ : ℂ} (hζ : ζ.im ≠ 0 ∨ ζ.re < c₀)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (((1 - t : ℝ) : ℂ) * ζ + (t : ℂ) * ((c₀ - 1 : ℝ) : ℂ)).im ≠ 0 ∨
      (((1 - t : ℝ) : ℂ) * ζ + (t : ℂ) * ((c₀ - 1 : ℝ) : ℂ)).re < c₀ := by
  by_cases ht1 : t = 1
  · right; subst ht1; simp
  · have ht_lt : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht.2 ht1)
    rcases hζ with him | hre
    · left; simpa using mul_ne_zero ht_lt.ne' him
    · right; have h : (((1 - t : ℝ) : ℂ) * ζ + (t : ℂ) * ((c₀ - 1 : ℝ) : ℂ)).re =
          (1 - t) * ζ.re + t * (c₀ - 1) := by simp
      rw [h]; nlinarith [ht.1, ht.2]

/-- **Global continuation on `{ζ : ℂ | ζ.im ≠ 0 ∨ ζ.re < c₀}`**. -/
theorem HasLowerBound.directIntegral_resolvent_continuation
    {Λ H_tot H_fib : Type*} [MeasurableSpace Λ] {μ : Measure Λ}
    [NormedAddCommGroup H_tot] [InnerProductSpace ℂ H_tot] [CompleteSpace H_tot]
    [NormedAddCommGroup H_fib] [InnerProductSpace ℂ H_fib] [CompleteSpace H_fib]
    (U : H_tot ≃ₗᵢ[ℂ] DirectIntegral μ H_fib)
    {A_tot : H_tot →ₗ.[ℂ] H_tot} {A_fib : Λ → H_fib →ₗ.[ℂ] H_fib} {c₀ : ℝ}
    (hA_tot_sa : IsSelfAdjoint A_tot) (hA_tot_lb : A_tot.HasLowerBound c₀)
    (hA_fib_sa : ∀ ω, IsSelfAdjoint (A_fib ω)) (hA_fib_lb : ∀ ω, (A_fib ω).HasLowerBound c₀)
    {ζ₀ ζ₁ : ℂ} (hζ₀ : ζ₀.im ≠ 0 ∨ ζ₀.re < c₀) (hζ₁ : ζ₁.im ≠ 0 ∨ ζ₁.re < c₀)
    (h₀ : ∃ hsm : ContinuousLinearMap.IsStronglyMeasurableOpField μ
        (fun ω ↦ -((A_fib ω).resolvent ζ₀)),
      -(A_tot.resolvent ζ₀) = ContinuousLinearMap.unitaryConjStrongDecomposableOp U
        (fun ω ↦ -((A_fib ω).resolvent ζ₀)) hsm) :
    ∃ hsm : ContinuousLinearMap.IsStronglyMeasurableOpField μ
        (fun ω ↦ -((A_fib ω).resolvent ζ₁)),
      -(A_tot.resolvent ζ₁) = ContinuousLinearMap.unitaryConjStrongDecomposableOp U
        (fun ω ↦ -((A_fib ω).resolvent ζ₁)) hsm := by
  have hstar := HasLowerBound.directIntegral_resolvent_segment U hA_tot_sa hA_tot_lb
    hA_fib_sa hA_fib_lb (fun t ht ↦ seg_to_real_lt_mem c₀ hζ₀ ht) h₀
  refine HasLowerBound.directIntegral_resolvent_segment U hA_tot_sa hA_tot_lb
    hA_fib_sa hA_fib_lb (fun t ht ↦ ?_) hstar
  have heq : ((1 - t : ℝ) : ℂ) * ((c₀ - 1 : ℝ) : ℂ) + (t : ℂ) * ζ₁ =
      ((1 - (1 - t) : ℝ) : ℂ) * ζ₁ + ((1 - t : ℝ) : ℂ) * ((c₀ - 1 : ℝ) : ℂ) := by push_cast; ring
  rw [heq]; exact seg_to_real_lt_mem c₀ hζ₁ ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
end SemiboundedContinuation
end LinearPMap

namespace MagneticSchrodinger
section NeumannFormResolvent
variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ι : V →L[ℂ] H} {q : V →L⋆[ℂ] V →L[ℂ] ℂ}
  {hι_inj : Function.Injective ι} {hι_dense : DenseRange ι}
/-- Local Neumann-ball membership in `(formOperator ι q).resolventSet` around `ζ₀`. -/
theorem mem_resolventSet_formOperator_of_norm_mul_lt_one {ζ₀ ζ : ℂ}
    (hζ₀ : ζ₀ ∈ (formOperator ι q hι_inj hι_dense).resolventSet)
    (hζ : ‖ζ - ζ₀‖ * ‖formResolventSub ι q hι_inj hι_dense ζ₀‖ < 1) :
    ζ ∈ (formOperator ι q hι_inj hι_dense).resolventSet := by
  rw [norm_formResolventSub_eq] at hζ
  exact TauCeti.LinearPMap.mem_resolventSet_of_norm_mul_lt_one hζ₀ hζ
/-- **Local Neumann inverse formula for `formResolventSub`**. -/
theorem formResolventSub_eq_mul_inverse_one_sub {ζ₀ ζ : ℂ}
    (hζ₀ : ζ₀ ∈ (formOperator ι q hι_inj hι_dense).resolventSet)
    (hζ : ‖ζ - ζ₀‖ * ‖formResolventSub ι q hι_inj hι_dense ζ₀‖ < 1) :
    formResolventSub ι q hι_inj hι_dense ζ = formResolventSub ι q hι_inj hι_dense ζ₀ *
      Ring.inverse (1 - (ζ - ζ₀) • formResolventSub ι q hι_inj hι_dense ζ₀) := by
  have hres := TauCeti.LinearPMap.resolvent_eq_mul_inverse_one_sub hζ₀
    (by simpa only [norm_formResolventSub_eq] using hζ)
  have hinner : 1 - (ζ₀ - ζ) • (formOperator ι q hι_inj hι_dense).resolvent ζ₀ =
      1 - (ζ - ζ₀) • formResolventSub ι q hι_inj hι_dense ζ₀ := by
    rw [formResolventSub_def, smul_neg, sub_neg_eq_add, ← neg_sub ζ₀ ζ, neg_smul, sub_eq_add_neg]
  rw [formResolventSub_def, hres, hinner, ← neg_mul]; rfl
/-- **Local Neumann series (`HasSum`) for `formResolventSub`**. -/
theorem hasSum_formResolventSub {ζ₀ ζ : ℂ}
    (hζ₀ : ζ₀ ∈ (formOperator ι q hι_inj hι_dense).resolventSet)
    (hζ : ‖ζ - ζ₀‖ * ‖formResolventSub ι q hι_inj hι_dense ζ₀‖ < 1) :
    HasSum (fun n : ℕ ↦ (ζ - ζ₀) ^ n • (formResolventSub ι q hι_inj hι_dense ζ₀) ^ (n + 1))
      (formResolventSub ι q hι_inj hι_dense ζ) := by
  set R₀ := formResolventSub ι q hι_inj hι_dense ζ₀
  rw [formResolventSub_eq_mul_inverse_one_sub hζ₀ hζ]
  simpa only [smul_pow, mul_smul_comm, ← pow_succ'] using
    (hasSum_geom_series_inverse ((ζ - ζ₀) • R₀) (by rwa [norm_smul])).mul_left R₀
/-- **Local Neumann series (`tsum`) for `formResolventSub`**. -/
theorem formResolventSub_eq_tsum {ζ₀ ζ : ℂ}
    (hζ₀ : ζ₀ ∈ (formOperator ι q hι_inj hι_dense).resolventSet)
    (hζ : ‖ζ - ζ₀‖ * ‖formResolventSub ι q hι_inj hι_dense ζ₀‖ < 1) :
    formResolventSub ι q hι_inj hι_dense ζ =
      ∑' n : ℕ, (ζ - ζ₀) ^ n • (formResolventSub ι q hι_inj hι_dense ζ₀) ^ (n + 1) :=
  (hasSum_formResolventSub hζ₀ hζ).tsum_eq.symm
end NeumannFormResolvent

/-! ### Part 4: Direct-Integral Closed-Form Operator Theorem -/
section DirectIntegralFormConstruction
variable {Λ V_tot V_fib : Type*} [MeasurableSpace Λ] {μ : Measure Λ}
  [NormedAddCommGroup V_tot] [InnerProductSpace ℂ V_tot]
  [NormedAddCommGroup V_fib] [InnerProductSpace ℂ V_fib]

private lemma aestronglyMeasurable_form_apply {q_fib : Λ → V_fib →L⋆[ℂ] V_fib →L[ℂ] ℂ}
    (hq_meas : ∀ x y : V_fib, AEStronglyMeasurable (fun ω ↦ q_fib ω x y) μ)
    {M : ℝ} (hq_bd : ∀ (ω : Λ) (x y : V_fib), ‖q_fib ω x y‖ ≤ M * ‖x‖ * ‖y‖)
    {f g : Λ → V_fib} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    AEStronglyMeasurable (fun ω ↦ q_fib ω (f ω) (g ω)) μ := by
  set f' := hf.mk f; set g' := hg.mk g
  have hf'_sm := hf.stronglyMeasurable_mk; have hg'_sm := hg.stronglyMeasurable_mk
  let approx : ℕ → Λ → ℂ := fun n ω ↦ q_fib ω (hf'_sm.approx n ω) (hg'_sm.approx n ω)
  have happrox_meas : ∀ n : ℕ, AEStronglyMeasurable (approx n) μ := fun n ↦ by
    let s := hf'_sm.approx n; let t := hg'_sm.approx n
    have hsplit : approx n = ∑ x ∈ s.range, ∑ y ∈ t.range,
        (s ⁻¹' {x} ∩ t ⁻¹' {y}).indicator (fun ω ↦ q_fib ω x y) := by
      ext ω; simp only [approx, Finset.sum_apply]
      rw [Finset.sum_eq_single (s ω) (fun x _ hx ↦ Finset.sum_eq_zero fun y _ ↦
            Set.indicator_of_notMem (by simp [hx.symm] : ω ∉ s ⁻¹' {x} ∩ t ⁻¹' {y}) _)
          (fun hs ↦ absurd (SimpleFunc.mem_range_self s ω) hs),
        Finset.sum_eq_single (t ω) (fun y _ hy ↦ Set.indicator_of_notMem
            (by simp [hy.symm] : ω ∉ s ⁻¹' {s ω} ∩ t ⁻¹' {y}) _)
          (fun ht ↦ absurd (SimpleFunc.mem_range_self t ω) ht),
        Set.indicator_of_mem (by simp : ω ∈ s ⁻¹' {s ω} ∩ t ⁻¹' {t ω})]
    rw [hsplit]; exact Finset.aestronglyMeasurable_sum _ fun x _ ↦ Finset.aestronglyMeasurable_sum _
      fun y _ ↦ (hq_meas x y).indicator ((s.measurableSet_fiber x).inter (t.measurableSet_fiber y))
  refine aestronglyMeasurable_of_tendsto_ae atTop happrox_meas ?_
  filter_upwards [hf.ae_eq_mk, hg.ae_eq_mk] with ω h1 h2
  rw [h1, h2, tendsto_iff_norm_sub_tendsto_zero]
  have ht1 := hf'_sm.tendsto_approx ω; have ht2 := hg'_sm.tendsto_approx ω
  have hlim : Tendsto (fun n ↦ max M 0 * ‖hf'_sm.approx n ω - f' ω‖ * ‖hg'_sm.approx n ω‖ +
      max M 0 * ‖f' ω‖ * ‖hg'_sm.approx n ω - g' ω‖) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds.mul (tendsto_iff_norm_sub_tendsto_zero.mp ht1)).mul
      ht2.norm).add (tendsto_const_nhds.mul (tendsto_iff_norm_sub_tendsto_zero.mp ht2))
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hlim
  have hdiff : approx n ω - q_fib ω (f' ω) (g' ω) = q_fib ω (hf'_sm.approx n ω - f' ω)
      (hg'_sm.approx n ω) + q_fib ω (f' ω) (hg'_sm.approx n ω - g' ω) := by
    simp only [approx, map_sub, sub_apply]; abel
  rw [hdiff]; refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;>
    exact (hq_bd ω _ _).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_left M 0) (norm_nonneg _)) (norm_nonneg _))

omit [InnerProductSpace ℂ V_fib] in
private lemma integrable_norm_mul_of_memLp_two {f g : Λ → V_fib}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun ω ↦ ‖f ω‖ * ‖g ω‖) μ ∧
      ∫ ω, ‖f ω‖ * ‖g ω‖ ∂μ ≤ (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal := by
  let nf := hf.norm.toLp (fun ω ↦ ‖f ω‖); let ng := hg.norm.toLp (fun ω ↦ ‖g ω‖)
  have hae : (fun ω ↦ ⟪nf ω, ng ω⟫_ℝ) =ᵐ[μ] fun ω ↦ ‖f ω‖ * ‖g ω‖ := by
    filter_upwards [hf.norm.coeFn_toLp, hg.norm.coeFn_toLp] with ω h1 h2
    rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
  refine ⟨(L2.integrable_inner nf ng).congr hae, ?_⟩
  rw [show ∫ ω, ‖f ω‖ * ‖g ω‖ ∂μ = ⟪nf, ng⟫_ℝ by
    rw [L2.inner_def]; exact integral_congr_ae hae.symm]
  have hcs := (Real.le_norm_self ⟪nf, ng⟫_ℝ).trans (norm_inner_le_norm nf ng)
  rwa [Lp.norm_toLp _ hf.norm, eLpNorm_norm _ hf.aestronglyMeasurable, Lp.norm_toLp _ hg.norm,
    eLpNorm_norm _ hg.aestronglyMeasurable] at hcs

private lemma integrable_directIntegralForm_apply {q_fib : Λ → V_fib →L⋆[ℂ] V_fib →L[ℂ] ℂ}
    (hq_meas : ∀ x y : V_fib, AEStronglyMeasurable (fun ω ↦ q_fib ω x y) μ)
    {M : ℝ} (hq_bd : ∀ (ω : Λ) (x y : V_fib), ‖q_fib ω x y‖ ≤ M * ‖x‖ * ‖y‖)
    (f g : DirectIntegral μ V_fib) : Integrable (fun ω ↦ q_fib ω (f ω) (g ω)) μ :=
  ((integrable_norm_mul_of_memLp_two (Lp.memLp f) (Lp.memLp g)).1.const_mul (max M 0)).mono'
    (aestronglyMeasurable_form_apply hq_meas hq_bd (Lp.aestronglyMeasurable f)
      (Lp.aestronglyMeasurable g)) (.of_forall fun ω ↦ (hq_bd ω _ _).trans <|
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left M 0) (norm_nonneg _))
          (norm_nonneg _)).trans_eq (by ring))

private lemma norm_integral_directIntegralForm_le {q_fib : Λ → V_fib →L⋆[ℂ] V_fib →L[ℂ] ℂ}
    {M : ℝ} (hq_bd : ∀ (ω : Λ) (x y : V_fib), ‖q_fib ω x y‖ ≤ M * ‖x‖ * ‖y‖)
    (f g : DirectIntegral μ V_fib) : ‖∫ ω, q_fib ω (f ω) (g ω) ∂μ‖ ≤ max M 0 * ‖f‖ * ‖g‖ := by
  obtain ⟨hint, hcs⟩ := integrable_norm_mul_of_memLp_two (Lp.memLp f) (Lp.memLp g)
  calc ‖∫ ω, q_fib ω (f ω) (g ω) ∂μ‖ ≤ ∫ ω, ‖q_fib ω (f ω) (g ω)‖ ∂μ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ ω, max M 0 * (‖f ω‖ * ‖g ω‖) ∂μ := integral_mono_of_nonneg
        (.of_forall fun _ ↦ norm_nonneg _) (hint.const_mul (max M 0)) (.of_forall fun ω ↦
          (hq_bd ω _ _).trans <| (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (le_max_left M 0) (norm_nonneg _)) (norm_nonneg _)).trans_eq (by ring))
    _ = max M 0 * ∫ ω, ‖f ω‖ * ‖g ω‖ ∂μ := integral_const_mul _ _
    _ ≤ max M 0 * (‖f‖ * ‖g‖) := by
        rw [Lp.norm_def, Lp.norm_def]; exact mul_le_mul_of_nonneg_left hcs (le_max_right M 0)
    _ = max M 0 * ‖f‖ * ‖g‖ := by ring

/-- Bounded integrated sesquilinear form on `V_tot` induced by `U_V` and `q_fib`. -/
def directIntegralForm
    (U_V : V_tot ≃L[ℂ] DirectIntegral μ V_fib) (q_fib : Λ → V_fib →L⋆[ℂ] V_fib →L[ℂ] ℂ)
    (hq_meas : ∀ x y : V_fib, AEStronglyMeasurable (fun ω ↦ q_fib ω x y) μ)
    (hq_bd : ∃ M : ℝ, ∀ (ω : Λ) (x y : V_fib), ‖q_fib ω x y‖ ≤ M * ‖x‖ * ‖y‖) :
    V_tot →L⋆[ℂ] V_tot →L[ℂ] ℂ :=
  let M := hq_bd.choose; have hM := hq_bd.choose_spec
  let UVc : V_tot →L[ℂ] DirectIntegral μ V_fib := U_V
  let row (u : V_tot) : V_tot →L[ℂ] ℂ := LinearMap.mkContinuous
    { toFun := fun v ↦ ∫ ω, q_fib ω ((U_V u) ω) ((U_V v) ω) ∂μ
      map_add' := fun v₁ v₂ ↦ by
        have hae : (fun ω ↦ q_fib ω ((U_V u) ω) ((U_V (v₁ + v₂)) ω)) =ᵐ[μ] fun ω ↦
            q_fib ω ((U_V u) ω) ((U_V v₁) ω) + q_fib ω ((U_V u) ω) ((U_V v₂) ω) := by
          filter_upwards [Lp.coeFn_add (U_V v₁) (U_V v₂)] with ω hω
          rw [U_V.map_add, hω, Pi.add_apply, map_add]
        rw [integral_congr_ae hae, integral_add (integrable_directIntegralForm_apply hq_meas hM
          (U_V u) (U_V v₁)) (integrable_directIntegralForm_apply hq_meas hM (U_V u) (U_V v₂))]
      map_smul' := fun c v ↦ by
        have hae : (fun ω ↦ q_fib ω ((U_V u) ω) ((U_V (c • v)) ω)) =ᵐ[μ]
            fun ω ↦ c • q_fib ω ((U_V u) ω) ((U_V v) ω) := by
          filter_upwards [Lp.coeFn_smul c (U_V v)] with ω hω
          rw [U_V.map_smul, hω, Pi.smul_apply, map_smul, smul_eq_mul]
        rw [integral_congr_ae hae, integral_smul, RingHom.id_apply] }
    (max M 0 * ‖UVc‖ ^ 2 * ‖u‖) fun v ↦ (norm_integral_directIntegralForm_le hM _ _).trans <| by
      calc max M 0 * ‖U_V u‖ * ‖U_V v‖ ≤ max M 0 * (‖UVc‖ * ‖u‖) * (‖UVc‖ * ‖v‖) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (UVc.le_opNorm u) (le_max_right M 0))
              (UVc.le_opNorm v) (norm_nonneg _) (by positivity)
        _ = max M 0 * ‖UVc‖ ^ 2 * ‖u‖ * ‖v‖ := by ring
  LinearMap.mkContinuous
    { toFun := row
      map_add' := fun u₁ u₂ ↦ ContinuousLinearMap.ext fun v ↦ by
        have hae : (fun ω ↦ q_fib ω ((U_V (u₁ + u₂)) ω) ((U_V v) ω)) =ᵐ[μ] fun ω ↦
            q_fib ω ((U_V u₁) ω) ((U_V v) ω) + q_fib ω ((U_V u₂) ω) ((U_V v) ω) := by
          filter_upwards [Lp.coeFn_add (U_V u₁) (U_V u₂)] with ω hω
          rw [U_V.map_add, hω, Pi.add_apply, map_add, add_apply]
        change ∫ ω, q_fib ω ((U_V (u₁ + u₂)) ω) ((U_V v) ω) ∂μ =
          (∫ ω, q_fib ω ((U_V u₁) ω) ((U_V v) ω) ∂μ) +
            ∫ ω, q_fib ω ((U_V u₂) ω) ((U_V v) ω) ∂μ
        rw [integral_congr_ae hae, integral_add (integrable_directIntegralForm_apply hq_meas hM
          (U_V u₁) (U_V v)) (integrable_directIntegralForm_apply hq_meas hM (U_V u₂) (U_V v))]
      map_smul' := fun c u ↦ ContinuousLinearMap.ext fun v ↦ by
        have hae : (fun ω ↦ q_fib ω ((U_V (c • u)) ω) ((U_V v) ω)) =ᵐ[μ]
            fun ω ↦ conj c • q_fib ω ((U_V u) ω) ((U_V v) ω) := by
          filter_upwards [Lp.coeFn_smul c (U_V u)] with ω hω
          rw [U_V.map_smul, hω, Pi.smul_apply, map_smulₛₗ, smul_apply, smul_eq_mul]
        change ∫ ω, q_fib ω ((U_V (c • u)) ω) ((U_V v) ω) ∂μ =
          conj c * ∫ ω, q_fib ω ((U_V u) ω) ((U_V v) ω) ∂μ
        rw [integral_congr_ae hae, integral_smul, smul_eq_mul] }
    (max M 0 * ‖UVc‖ ^ 2) fun u ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦
      (ContinuousLinearMap.le_opNorm (row u) v).trans <| (mul_le_mul_of_nonneg_right
        (LinearMap.mkContinuous_norm_le _ (by positivity) _) (norm_nonneg v)).trans_eq (by ring)

theorem directIntegralForm_def
    (U_V : V_tot ≃L[ℂ] DirectIntegral μ V_fib) (q_fib : Λ → V_fib →L⋆[ℂ] V_fib →L[ℂ] ℂ)
    (hq_meas : ∀ x y : V_fib, AEStronglyMeasurable (fun ω ↦ q_fib ω x y) μ)
    (hq_bd : ∃ M : ℝ, ∀ (ω : Λ) (x y : V_fib), ‖q_fib ω x y‖ ≤ M * ‖x‖ * ‖y‖) (u v : V_tot) :
    directIntegralForm U_V q_fib hq_meas hq_bd u v =
      ∫ ω, q_fib ω ((U_V u) ω) ((U_V v) ω) ∂μ := by
  dsimp only [directIntegralForm]; rw [LinearMap.mkContinuous_apply]
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [LinearMap.mkContinuous_apply]; rfl

@[simp, grind =] theorem directIntegralForm_apply
    (U_V : V_tot ≃L[ℂ] DirectIntegral μ V_fib) (q_fib : Λ → V_fib →L⋆[ℂ] V_fib →L[ℂ] ℂ)
    (hq_meas : ∀ x y : V_fib, AEStronglyMeasurable (fun ω ↦ q_fib ω x y) μ)
    (hq_bd : ∃ M : ℝ, ∀ (ω : Λ) (x y : V_fib), ‖q_fib ω x y‖ ≤ M * ‖x‖ * ‖y‖) (u v : V_tot) :
    directIntegralForm U_V q_fib hq_meas hq_bd u v =
      ∫ ω, q_fib ω ((U_V u) ω) ((U_V v) ω) ∂μ :=
  directIntegralForm_def U_V q_fib hq_meas hq_bd u v
end DirectIntegralFormConstruction

section DirectIntegralFormTheorem
variable {Λ V_tot H_tot V_fib H_fib : Type*} [MeasurableSpace Λ] {μ : Measure Λ}
  [NormedAddCommGroup V_tot] [InnerProductSpace ℂ V_tot]
  [NormedAddCommGroup H_tot] [InnerProductSpace ℂ H_tot]
  [NormedAddCommGroup V_fib] [InnerProductSpace ℂ V_fib]
  [NormedAddCommGroup H_fib] [InnerProductSpace ℂ H_fib]

private lemma norm_sq_eq_integral_norm_sq_lp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (f : DirectIntegral μ E) : ‖f‖ ^ 2 = ∫ ω, ‖f ω‖ ^ 2 ∂μ := by
  rw [show ‖f‖ ^ 2 = RCLike.re ⟪f, f⟫_ℂ from InnerProductSpace.norm_sq_eq_re_inner f,
    L2.inner_def, RCLike.re_to_complex, ← Complex.reCLM_apply,
    ← Complex.reCLM.integral_comp_comm (L2.integrable_inner f f)]
  exact integral_congr_ae (.of_forall fun ω ↦ by
    dsimp only; rw [Complex.reCLM_apply, ← RCLike.re_to_complex]
    exact (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) _).symm)

/-- Hermiticity of an integrated form `q_tot`. -/
theorem hermitian_of_integral_form (U_V : V_tot ≃L[ℂ] DirectIntegral μ V_fib)
    {q_tot : V_tot →L⋆[ℂ] V_tot →L[ℂ] ℂ} {q_fib : Λ → V_fib →L⋆[ℂ] V_fib →L[ℂ] ℂ}
    (hq_fib_herm : ∀ (ω : Λ) (x y : V_fib), conj (q_fib ω x y) = q_fib ω y x)
    (hq_fib_meas : ∀ x y : V_fib, AEStronglyMeasurable (fun ω ↦ q_fib ω x y) μ)
    (hq_fib_bd : ∃ M : ℝ, ∀ (ω : Λ) (x y : V_fib), ‖q_fib ω x y‖ ≤ M * ‖x‖ * ‖y‖)
    (hq_tot : ∀ u v : V_tot, q_tot u v = ∫ ω, q_fib ω ((U_V u) ω) ((U_V v) ω) ∂μ)
    (u v : V_tot) : conj (q_tot u v) = q_tot v u := by
  obtain ⟨M, hM⟩ := hq_fib_bd; let conjCLM : ℂ →L[ℝ] ℂ := Complex.conjCLE
  rw [hq_tot u v, hq_tot v u, show conj (∫ ω, q_fib ω ((U_V u) ω) ((U_V v) ω) ∂μ) =
      conjCLM (∫ ω, q_fib ω ((U_V u) ω) ((U_V v) ω) ∂μ) from rfl, ← conjCLM.integral_comp_comm
      (integrable_directIntegralForm_apply hq_fib_meas hM (U_V u) (U_V v))]
  exact integral_congr_ae (.of_forall fun ω ↦ hq_fib_herm ω _ _)

/-- Semiboundedness (`c₀` lower bound) of an integrated form `q_tot`. -/
theorem lowerBound_of_integral_form {ι_tot : V_tot →L[ℂ] H_tot} {ι_fib : V_fib →L[ℂ] H_fib}
    (U_H : H_tot ≃ₗᵢ[ℂ] DirectIntegral μ H_fib) (U_V : V_tot ≃L[ℂ] DirectIntegral μ V_fib)
    (hcompat : ∀ u : V_tot, ∀ᵐ ω ∂μ, (U_H (ι_tot u)) ω = ι_fib ((U_V u) ω))
    {q_tot : V_tot →L⋆[ℂ] V_tot →L[ℂ] ℂ} {q_fib : Λ → V_fib →L⋆[ℂ] V_fib →L[ℂ] ℂ}
    (hq_fib_meas : ∀ x y : V_fib, AEStronglyMeasurable (fun ω ↦ q_fib ω x y) μ)
    (hq_fib_bd : ∃ M : ℝ, ∀ (ω : Λ) (x y : V_fib), ‖q_fib ω x y‖ ≤ M * ‖x‖ * ‖y‖)
    {c₀ : ℝ} (hq_fib_lb : ∀ (ω : Λ) (x : V_fib), c₀ * ‖ι_fib x‖ ^ 2 ≤ (q_fib ω x x).re)
    (hq_tot : ∀ u v : V_tot, q_tot u v = ∫ ω, q_fib ω ((U_V u) ω) ((U_V v) ω) ∂μ)
    (u : V_tot) : c₀ * ‖ι_tot u‖ ^ 2 ≤ (q_tot u u).re := by
  obtain ⟨M, hM⟩ := hq_fib_bd
  have hint_q := integrable_directIntegralForm_apply hq_fib_meas hM (U_V u) (U_V u)
  rw [hq_tot u u, ← U_H.norm_map (ι_tot u), norm_sq_eq_integral_norm_sq_lp, ← integral_const_mul,
    ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_q]
  refine integral_mono_ae ((Lp.memLp (U_H (ι_tot u))).norm.integrable_sq.const_mul c₀)
    (Complex.reCLM.integrable_comp hint_q) ?_
  filter_upwards [hcompat u] with ω hω; rw [Complex.reCLM_apply, hω]; exact hq_fib_lb ω ((U_V u) ω)

/-- Uniform `κ`-shifted coercivity transfers from `q_fib` to the integrated form `q_tot`. -/
theorem isSesqCoercive_shiftedForm_of_integral_form
    {ι_tot : V_tot →L[ℂ] H_tot} {ι_fib : V_fib →L[ℂ] H_fib}
    (U_H : H_tot ≃ₗᵢ[ℂ] DirectIntegral μ H_fib) (U_V : V_tot ≃L[ℂ] DirectIntegral μ V_fib)
    (hcompat : ∀ u : V_tot, ∀ᵐ ω ∂μ, (U_H (ι_tot u)) ω = ι_fib ((U_V u) ω))
    {q_tot : V_tot →L⋆[ℂ] V_tot →L[ℂ] ℂ} {q_fib : Λ → V_fib →L⋆[ℂ] V_fib →L[ℂ] ℂ}
    (hq_fib_meas : ∀ x y : V_fib, AEStronglyMeasurable (fun ω ↦ q_fib ω x y) μ)
    (hq_fib_bd : ∃ M : ℝ, ∀ (ω : Λ) (x y : V_fib), ‖q_fib ω x y‖ ≤ M * ‖x‖ * ‖y‖)
    {κ : ℝ} (hq_fib_coer : ∃ α > 0, ∀ (ω : Λ) (x : V_fib),
      α * ‖x‖ ^ 2 ≤ (shiftedForm ι_fib (q_fib ω) κ x x).re)
    (hq_tot : ∀ u v : V_tot, q_tot u v = ∫ ω, q_fib ω ((U_V u) ω) ((U_V v) ω) ∂μ) :
    (shiftedForm ι_tot q_tot κ).IsSesqCoercive := by
  obtain ⟨M, hM⟩ := hq_fib_bd; obtain ⟨α, hα, hcoer⟩ := hq_fib_coer
  set MV := ‖(U_V.symm : DirectIntegral μ V_fib →L[ℂ] V_tot)‖ + 1
  have hMV_pos : 0 < MV := by positivity
  refine ⟨α / MV ^ 2, div_pos hα (sq_pos_of_pos hMV_pos), fun u ↦ ?_⟩
  have h1 : ‖u‖ ≤ MV * ‖U_V u‖ := (show ‖u‖ = ‖U_V.symm (U_V u)‖ by rw [U_V.symm_apply_apply]) ▸
    ((U_V.symm : DirectIntegral μ V_fib →L[ℂ] V_tot).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  have hu_le : ‖u‖ ^ 2 ≤ MV ^ 2 * ‖U_V u‖ ^ 2 := by nlinarith [norm_nonneg u, norm_nonneg (U_V u)]
  have hint_q := integrable_directIntegralForm_apply hq_fib_meas hM (U_V u) (U_V u)
  have hint_H := (Lp.memLp (U_H (ι_tot u))).norm.integrable_sq.const_mul κ
  have hshift_eq : RCLike.re (shiftedForm ι_tot q_tot κ u u) =
      ∫ ω, ((q_fib ω ((U_V u) ω) ((U_V u) ω)).re + κ * ‖(U_H (ι_tot u)) ω‖ ^ 2) ∂μ := by
    rw [RCLike.re_to_complex, shiftedForm_apply, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, show (⟪ι_tot u, ι_tot u⟫_ℂ).re = ‖ι_tot u‖ ^ 2 from
        (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) _).symm, hq_tot u u,
      ← U_H.norm_map (ι_tot u), norm_sq_eq_integral_norm_sq_lp, ← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm hint_q, ← integral_const_mul,
      ← integral_add (Complex.reCLM.integrable_comp hint_q) hint_H]; rfl
  have hle_int : α * ‖U_V u‖ ^ 2 ≤ RCLike.re (shiftedForm ι_tot q_tot κ u u) := by
    rw [hshift_eq, norm_sq_eq_integral_norm_sq_lp, ← integral_const_mul]
    refine integral_mono_ae ((Lp.memLp (U_V u)).norm.integrable_sq.const_mul α)
      ((Complex.reCLM.integrable_comp hint_q).add hint_H) ?_
    filter_upwards [hcompat u] with ω hω; have h0 := hcoer ω ((U_V u) ω)
    rw [shiftedForm_apply, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, show (⟪ι_fib ((U_V u) ω), ι_fib ((U_V u) ω)⟫_ℂ).re =
        ‖ι_fib ((U_V u) ω)‖ ^ 2 from
        (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) _).symm] at h0
    simpa only [hω] using h0
  exact (mul_le_mul_of_nonneg_left hu_le (div_nonneg hα.le (sq_nonneg MV))).trans_eq
    (by field_simp) |>.trans hle_int

/-- Self-adjointness of `formOperator ι_tot q_tot` for an integrated form `q_tot`. -/
theorem isSelfAdjoint_formOperator_of_integral_form [CompleteSpace V_tot] [CompleteSpace H_tot]
    {ι_tot : V_tot →L[ℂ] H_tot} {ι_fib : V_fib →L[ℂ] H_fib}
    (hι_tot_inj : Function.Injective ι_tot) (hι_tot_dense : DenseRange ι_tot)
    (U_H : H_tot ≃ₗᵢ[ℂ] DirectIntegral μ H_fib) (U_V : V_tot ≃L[ℂ] DirectIntegral μ V_fib)
    (hcompat : ∀ u : V_tot, ∀ᵐ ω ∂μ, (U_H (ι_tot u)) ω = ι_fib ((U_V u) ω))
    {q_tot : V_tot →L⋆[ℂ] V_tot →L[ℂ] ℂ} {q_fib : Λ → V_fib →L⋆[ℂ] V_fib →L[ℂ] ℂ}
    (hq_fib_herm : ∀ (ω : Λ) (x y : V_fib), conj (q_fib ω x y) = q_fib ω y x)
    (hq_fib_meas : ∀ x y : V_fib, AEStronglyMeasurable (fun ω ↦ q_fib ω x y) μ)
    (hq_fib_bd : ∃ M : ℝ, ∀ (ω : Λ) (x y : V_fib), ‖q_fib ω x y‖ ≤ M * ‖x‖ * ‖y‖)
    {κ : ℝ} (hq_fib_coer : ∃ α > 0, ∀ (ω : Λ) (x : V_fib),
      α * ‖x‖ ^ 2 ≤ (shiftedForm ι_fib (q_fib ω) κ x x).re)
    (hq_tot : ∀ u v : V_tot, q_tot u v = ∫ ω, q_fib ω ((U_V u) ω) ((U_V v) ω) ∂μ) :
    IsSelfAdjoint (formOperator ι_tot q_tot hι_tot_inj hι_tot_dense) :=
  isSelfAdjoint_formOperator_of_semibounded hι_tot_inj hι_tot_dense
    (hermitian_of_integral_form U_V hq_fib_herm hq_fib_meas hq_fib_bd hq_tot)
    (isSesqCoercive_shiftedForm_of_integral_form U_H U_V hcompat hq_fib_meas hq_fib_bd
      hq_fib_coer hq_tot)

private lemma countable_of_pairwise_dist_ge_aux {ι X : Type*} [PseudoMetricSpace X]
    [TopologicalSpace.SeparableSpace X] {f : ι → X} {r : ℝ} (hr : 0 < r)
    (hsep : Pairwise fun i j ↦ r ≤ dist (f i) (f j)) : Countable ι := by
  have hdisj : Pairwise (Function.onFun Disjoint fun i ↦ Metric.ball (f i) (r / 2)) := by
    intro i j hij; rw [Function.onFun, Set.disjoint_left]; intro x hxi hxj
    have htri := dist_triangle (f i) x (f j); rw [dist_comm x (f j)] at htri
    linarith [hsep hij, show dist (f i) x < r / 2 by simpa [dist_comm] using Metric.mem_ball.mp hxi,
      show dist (f j) x < r / 2 by simpa [dist_comm] using Metric.mem_ball.mp hxj]
  exact hdisj.countable_of_isOpen_disjoint (fun _ ↦ Metric.isOpen_ball)
    (fun i ↦ ⟨f i, Metric.mem_ball_self (by positivity)⟩)

section SeparableFormResolvent
variable [CompleteSpace V_fib]

/-- Strong measurability of the Riesz operator field of weakly measurable bounded forms. -/
theorem isStronglyMeasurableOpField_continuousLinearMapOfBilin
    [TopologicalSpace.SeparableSpace V_fib] {B : Λ → V_fib →L⋆[ℂ] V_fib →L[ℂ] ℂ}
    (hB_meas : ∀ u v : V_fib, AEStronglyMeasurable (fun ω ↦ B ω u v) μ)
    (hB_bd : ∃ M : ℝ, ∀ (ω : Λ) (u v : V_fib), ‖B ω u v‖ ≤ M * ‖u‖ * ‖v‖) :
    ContinuousLinearMap.IsStronglyMeasurableOpField μ
      (fun ω ↦ InnerProductSpace.continuousLinearMapOfBilin (B ω)) := by
  obtain ⟨M, hM⟩ := hB_bd; refine ⟨fun x ↦ ?_, ⟨max M 0, .of_forall fun ω ↦ ?_⟩⟩
  · obtain ⟨w, b, _⟩ := exists_hilbertBasis ℂ V_fib
    have hcount : Countable w := countable_of_pairwise_dist_ge_aux
        (f := fun i : w ↦ b i) (r := 1) zero_lt_one fun i j hij ↦ by
      have horth : ⟪b i, -b j⟫_ℂ = 0 := by rw [inner_neg_right, b.orthonormal.2 hij, neg_zero]
      have hsum := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (b i) (-b j) horth
      rw [← sub_eq_add_neg, norm_neg, b.orthonormal.1 i, b.orthonormal.1 j] at hsum
      change 1 ≤ dist (b i) (b j); rw [dist_eq_norm]; nlinarith [norm_nonneg (b i - b j)]
    rcases isEmpty_or_nonempty w with hemp | hne
    · simp_rw [show ∀ ω, InnerProductSpace.continuousLinearMapOfBilin (B ω) x = 0 from fun ω ↦
        (b.hasSum_repr (InnerProductSpace.continuousLinearMapOfBilin (B ω) x)).unique hasSum_empty]
      exact aestronglyMeasurable_const
    · obtain ⟨e, he⟩ := exists_surjective_nat w; classical
      let F : ℕ → Λ → V_fib := fun N ω ↦
        ∑ i ∈ (Finset.range N).image e, conj (B ω x (b i)) • b i
      have hF_meas : ∀ N, AEStronglyMeasurable (F N) μ := fun N ↦ by
        rw [show F N = ∑ i ∈ (Finset.range N).image e, fun ω ↦ conj (B ω x (b i)) • b i from
          funext fun ω ↦ by simp [F]]
        exact Finset.aestronglyMeasurable_sum _ fun i _ ↦
          (Complex.continuous_conj.comp_aestronglyMeasurable
            (hB_meas x (b i))).smul aestronglyMeasurable_const
      refine aestronglyMeasurable_of_tendsto_ae atTop hF_meas (.of_forall fun ω ↦ ?_)
      have hrepr : HasSum (fun i : w ↦ conj (B ω x (b i)) • b i)
          (InnerProductSpace.continuousLinearMapOfBilin (B ω) x) :=
        (b.hasSum_repr _).congr_fun fun i ↦ congrArg (· • b i) <| by
          rw [b.repr_apply_apply, ← inner_conj_symm,
            InnerProductSpace.continuousLinearMapOfBilin_apply]
      refine hrepr.comp (tendsto_atTop_atTop.mpr fun s ↦ ?_)
      choose idx hidx using he
      exact ⟨s.sup (fun i ↦ idx i + 1), fun N hN i hi ↦ Finset.mem_image.mpr ⟨idx i,
        Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self _)
          ((Finset.le_sup (f := fun j ↦ idx j + 1) hi).trans hN)), hidx i⟩⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ (le_max_right M 0) fun x ↦ ?_
    set y := InnerProductSpace.continuousLinearMapOfBilin (B ω) x
    by_cases hy : y = 0
    · rw [hy, norm_zero]; exact mul_nonneg (le_max_right M 0) (norm_nonneg x)
    · have h1 : ‖y‖ ^ 2 ≤ max M 0 * ‖x‖ * ‖y‖ := by
        rw [show (‖y‖ ^ 2 : ℝ) = ‖⟪y, y⟫_ℂ‖ by
            rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm],
          show y = InnerProductSpace.continuousLinearMapOfBilin (B ω) x from rfl,
          InnerProductSpace.continuousLinearMapOfBilin_apply]
        exact (hM ω x y).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left M 0) (norm_nonneg _)) (norm_nonneg _))
      exact le_of_mul_le_mul_right (by nlinarith) (norm_pos_iff.mpr hy)

variable [CompleteSpace H_fib]
private lemma riesz_inv_fiber_aux [TopologicalSpace.SeparableSpace V_fib]
    {ι_fib : V_fib →L[ℂ] H_fib} {q_fib : Λ → V_fib →L⋆[ℂ] V_fib →L[ℂ] ℂ}
    (hq_fib_herm : ∀ (ω : Λ) (x y : V_fib), conj (q_fib ω x y) = q_fib ω y x)
    (hq_fib_meas : ∀ x y : V_fib, AEStronglyMeasurable (fun ω ↦ q_fib ω x y) μ)
    (hq_fib_bd : ∃ M : ℝ, ∀ (ω : Λ) (x y : V_fib), ‖q_fib ω x y‖ ≤ M * ‖x‖ * ‖y‖)
    {κ : ℝ} (hq_fib_coer : ∃ α > 0, ∀ (ω : Λ) (x : V_fib),
      α * ‖x‖ ^ 2 ≤ (shiftedForm ι_fib (q_fib ω) κ x x).re) :
    ∃ T_inv : Λ → V_fib →L[ℂ] V_fib, ContinuousLinearMap.IsStronglyMeasurableOpField μ T_inv ∧
      ∀ (ω : Λ) (F : H_fib) (hcoer : (shiftedForm ι_fib (q_fib ω) κ).IsSesqCoercive),
        formInvV ι_fib (shiftedForm ι_fib (q_fib ω) κ) (shiftedForm_herm (hq_fib_herm ω) κ) hcoer F
          = T_inv ω (ι_fib.adjoint F) := by
  obtain ⟨M, hM⟩ := hq_fib_bd; obtain ⟨α, hα, hcoer⟩ := hq_fib_coer
  let B : Λ → V_fib →L⋆[ℂ] V_fib →L[ℂ] ℂ := fun ω ↦ shiftedForm ι_fib (q_fib ω) κ
  set M₀ := max M 0 + |κ| * ‖ι_fib‖ ^ 2
  have hB_bd : ∀ ω u v, ‖B ω u v‖ ≤ M₀ * ‖u‖ * ‖v‖ := fun ω u v ↦ by
    calc ‖B ω u v‖ ≤ ‖q_fib ω u v‖ + ‖(κ : ℂ) * ⟪ι_fib u, ι_fib v⟫_ℂ‖ := norm_add_le _ _
      _ ≤ max M 0 * ‖u‖ * ‖v‖ + |κ| * ((‖ι_fib‖ * ‖u‖) * (‖ι_fib‖ * ‖v‖)) := add_le_add
          ((hM ω u v).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (le_max_left M 0) (norm_nonneg _)) (norm_nonneg _))) (by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left
              ((norm_inner_le_norm _ _).trans (mul_le_mul (ι_fib.le_opNorm u)
                (ι_fib.le_opNorm v) (norm_nonneg _) (by positivity))) (abs_nonneg κ))
      _ = M₀ * ‖u‖ * ‖v‖ := by simp only [M₀]; ring
  let S := fun ω ↦ InnerProductSpace.continuousLinearMapOfBilin (B ω)
  have hS_meas := isStronglyMeasurableOpField_continuousLinearMapOfBilin
    (fun u v ↦ (hq_fib_meas u v).add aestronglyMeasurable_const) ⟨M₀, hB_bd⟩
  have hS_sym : ∀ ω u v, ⟪S ω u, v⟫_ℂ = ⟪u, S ω v⟫_ℂ := fun ω u v ↦ by
    rw [InnerProductSpace.continuousLinearMapOfBilin_apply, ← shiftedForm_herm (hq_fib_herm ω) κ,
      ← InnerProductSpace.continuousLinearMapOfBilin_apply (B ω) v u, inner_conj_symm]
  set M₁ := max M₀ α; set c := (M₁ + 1)⁻¹; set r := 1 - c * α
  have hc_pos : 0 < c := by positivity
  have hcM : c * M₁ < 1 := by dsimp only [c]; rw [inv_mul_lt_iff₀ (by positivity)]; linarith
  have hr_nn : 0 ≤ r := by linarith [mul_le_mul_of_nonneg_left (le_max_right M₀ α) hc_pos.le]
  have hr_lt : r < 1 := by nlinarith [mul_pos hc_pos hα]
  let A : Λ → V_fib →L[ℂ] V_fib := fun ω ↦ 1 - (c : ℂ) • S ω
  have hA_meas := ContinuousLinearMap.isStronglyMeasurableOpField_one.sub (hS_meas.smul (c : ℂ))
  have hA_sym : ∀ ω u v, ⟪A ω u, v⟫_ℂ = ⟪u, A ω v⟫_ℂ := fun ω u v ↦ by
    change ⟪u - (c : ℂ) • S ω u, v⟫_ℂ = ⟪u, v - (c : ℂ) • S ω v⟫_ℂ
    rw [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      hS_sym ω u v]
  have hA_norm : ∀ ω, ‖A ω‖ ≤ r := fun ω ↦ ContinuousLinearMap.opNorm_le_bound _ hr_nn fun u ↦ by
    let d := ContinuousLinearMap.toSesqForm (A ω)
    have hd_herm : ∀ a b, conj (d a b) = d b a := fun a b ↦ by
      change conj ⟪a, A ω b⟫_ℂ = ⟪b, A ω a⟫_ℂ; rw [inner_conj_symm, hA_sym ω b a]
    have hd_diag : ∀ v, |(d v v).re| ≤ r * ‖v‖ ^ 2 := fun v ↦ by
      have hre : (d v v).re = ‖v‖ ^ 2 - c * (B ω v v).re := by
        change (⟪v, v - (c : ℂ) • S ω v⟫_ℂ).re = _
        rw [inner_sub_right, inner_smul_right, Complex.sub_re, show (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 from
            (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) v).symm, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, ← hS_sym ω v v,
          InnerProductSpace.continuousLinearMapOfBilin_apply]
      have hB_up : (B ω v v).re ≤ M₁ * ‖v‖ ^ 2 := (Complex.re_le_norm _).trans <|
        (hB_bd ω v v).trans_eq (by ring) |>.trans (mul_le_mul_of_nonneg_right
          (le_max_left M₀ α) (sq_nonneg _))
      rw [hre, abs_le]; constructor <;> nlinarith [hcoer ω v, sq_nonneg ‖v‖]
    by_cases hu0 : A ω u = 0
    · rw [hu0, norm_zero]; exact mul_nonneg hr_nn (norm_nonneg u)
    · have hpol := norm_apply_le_of_hermitian_abs_re_le hd_herm hr_nn hd_diag u (A ω u)
      have hsq : ‖A ω u‖ ^ 2 = ‖d u (A ω u)‖ := by
        change ‖A ω u‖ ^ 2 = ‖⟪u, A ω (A ω u)⟫_ℂ‖
        rw [← hA_sym ω u (A ω u), inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
          abs_norm]
      rw [← hsq] at hpol; exact le_of_mul_le_mul_right (by nlinarith) (norm_pos_iff.mpr hu0)
  let T_inv : Λ → V_fib →L[ℂ] V_fib := fun ω ↦ (c : ℂ) • Ring.inverse (1 - A ω)
  refine ⟨T_inv, ContinuousLinearMap.IsStronglyMeasurableOpField.of_hasSum
      (fun n ↦ (hA_meas.pow n).smul (c : ℂ)) ((summable_geometric_of_lt_one hr_nn hr_lt).mul_left c)
      (fun n ↦ .of_forall fun ω ↦ by
        simp only [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
        cases n with
        | zero => rw [pow_zero, pow_zero, mul_one]; exact mul_le_of_le_one_right hc_pos.le
                    ContinuousLinearMap.norm_id_le
        | succ m => exact mul_le_mul_of_nonneg_left ((norm_pow_le' (A ω) (Nat.succ_pos m)).trans
                      (pow_le_pow_left₀ (norm_nonneg _) (hA_norm ω) (m + 1))) hc_pos.le)
      (.of_forall fun ω ↦
        (hasSum_geom_series_inverse (A ω) ((hA_norm ω).trans_lt hr_lt)).const_smul (c : ℂ)),
    fun ω F hcoer_ω ↦ ?_⟩
  have hmul : T_inv ω * S ω = 1 := by
    rw [show T_inv ω * S ω = Ring.inverse (1 - A ω) * (1 - A ω) by
      simp only [T_inv, smul_mul_assoc, A]; simp]
    exact Ring.inverse_mul_cancel _ (isUnit_one_sub_of_norm_lt_one ((hA_norm ω).trans_lt hr_lt))
  set x := formInvV ι_fib (B ω) (shiftedForm_herm (hq_fib_herm ω) κ) hcoer_ω F
  have hSx : S ω x = ι_fib.adjoint F := ext_inner_left ℂ fun v ↦ by
    rw [ContinuousLinearMap.adjoint_inner_right, ← hS_sym ω v x,
      InnerProductSpace.continuousLinearMapOfBilin_apply]
    exact apply_formInvV (shiftedForm_herm (hq_fib_herm ω) κ) hcoer_ω F v
  exact (by simpa only [_root_.mul_apply_eq_comp, ContinuousLinearMap.comp_apply,
    _root_.one_apply_eq_self] using congrArg (fun L : V_fib →L[ℂ] V_fib ↦ L x) hmul :
    T_inv ω (S ω x) = x).symm.trans (congrArg (T_inv ω) hSx)

/-- At `ζ = -(κ : ℂ)`, the fiber resolvent field is `IsStronglyMeasurableOpField`. -/
theorem isStronglyMeasurableOpField_formResolventSub_neg_kappa
    [TopologicalSpace.SeparableSpace V_fib]
    {ι_fib : V_fib →L[ℂ] H_fib} (hι_fib_inj : Function.Injective ι_fib)
    (hι_fib_dense : DenseRange ι_fib) {q_fib : Λ → V_fib →L⋆[ℂ] V_fib →L[ℂ] ℂ}
    (hq_fib_herm : ∀ ω x y, conj (q_fib ω x y) = q_fib ω y x)
    (hq_fib_meas : ∀ x y, AEStronglyMeasurable (fun ω ↦ q_fib ω x y) μ)
    (hq_fib_bd : ∃ M : ℝ, ∀ ω x y, ‖q_fib ω x y‖ ≤ M * ‖x‖ * ‖y‖) {c₀ κ : ℝ} (hκ : -κ < c₀)
    (hq_fib_lb : ∀ ω x, c₀ * ‖ι_fib x‖ ^ 2 ≤ (q_fib ω x x).re)
    (hq_fib_coer : ∃ α > 0, ∀ ω x, α * ‖x‖ ^ 2 ≤ (shiftedForm ι_fib (q_fib ω) κ x x).re) :
    ContinuousLinearMap.IsStronglyMeasurableOpField μ
      (fun ω ↦ formResolventSub ι_fib (q_fib ω) hι_fib_inj hι_fib_dense (-(κ : ℂ))) := by
  obtain ⟨α, hα, hcoer⟩ := hq_fib_coer
  obtain ⟨T_inv, hT_inv_meas, hT_inv_eq⟩ := riesz_inv_fiber_aux hq_fib_herm hq_fib_meas
    hq_fib_bd ⟨α, hα, hcoer⟩
  refine ⟨fun F ↦ ?_, ⟨(c₀ + κ)⁻¹, .of_forall fun ω ↦ ?_⟩⟩
  · rw [show (fun ω ↦ formResolventSub ι_fib (q_fib ω) hι_fib_inj hι_fib_dense (-(κ : ℂ)) F) =
      fun ω ↦ ι_fib (T_inv ω (ι_fib.adjoint F)) from funext fun ω ↦ by
        have hc : (shiftedForm ι_fib (q_fib ω) κ).IsSesqCoercive := ⟨α, hα, hcoer ω⟩
        rw [formResolventSub_neg_ofReal (hq_fib_herm ω) hc, formInv_apply, hT_inv_eq ω F hc]]
    exact ι_fib.continuous.comp_aestronglyMeasurable (hT_inv_meas.1 (ι_fib.adjoint F))
  · have hbd := (formOperator_hasLowerBound hι_fib_inj hι_fib_dense
      (hq_fib_lb ω)).norm_resolvent_le_of_im_ne_zero_or_lt
      (isSelfAdjoint_formOperator_of_semibounded hι_fib_inj hι_fib_dense
        (hq_fib_herm ω) ⟨α, hα, hcoer ω⟩) (ζ := -(κ : ℂ))
      (Or.inr (by rw [Complex.neg_re, Complex.ofReal_re]; exact hκ))
    rw [norm_formResolventSub_eq]
    rwa [Complex.neg_im, Complex.ofReal_im, neg_zero, abs_zero, Complex.neg_re, Complex.ofReal_re,
      sub_neg_eq_add, max_eq_right (by linarith : 0 ≤ c₀ + κ)] at hbd

variable [CompleteSpace V_tot]

/-- **Direct-Integral Form Resolvent Identity at `ζ = -(κ : ℂ)`**. -/
theorem formResolventSub_neg_kappa_eq_unitaryConjStrongDecomposableOp
    [TopologicalSpace.SeparableSpace V_fib] {ι_tot : V_tot →L[ℂ] H_tot} {ι_fib : V_fib →L[ℂ] H_fib}
    (hι_tot_inj : Function.Injective ι_tot) (hι_tot_dense : DenseRange ι_tot)
    (hι_fib_inj : Function.Injective ι_fib) (hι_fib_dense : DenseRange ι_fib)
    (U_H : H_tot ≃ₗᵢ[ℂ] DirectIntegral μ H_fib) (U_V : V_tot ≃L[ℂ] DirectIntegral μ V_fib)
    (hcompat : ∀ u : V_tot, ∀ᵐ ω ∂μ, (U_H (ι_tot u)) ω = ι_fib ((U_V u) ω))
    {q_tot : V_tot →L⋆[ℂ] V_tot →L[ℂ] ℂ} {q_fib : Λ → V_fib →L⋆[ℂ] V_fib →L[ℂ] ℂ}
    (hq_fib_herm : ∀ ω x y, conj (q_fib ω x y) = q_fib ω y x)
    (hq_fib_meas : ∀ x y, AEStronglyMeasurable (fun ω ↦ q_fib ω x y) μ)
    (hq_fib_bd : ∃ M : ℝ, ∀ ω x y, ‖q_fib ω x y‖ ≤ M * ‖x‖ * ‖y‖)
    {κ : ℝ} (hq_fib_coer : ∃ α > 0, ∀ ω x, α * ‖x‖ ^ 2 ≤ (shiftedForm ι_fib (q_fib ω) κ x x).re)
    (hq_tot : ∀ u v : V_tot, q_tot u v = ∫ ω, q_fib ω ((U_V u) ω) ((U_V v) ω) ∂μ)
    (hsm : ContinuousLinearMap.IsStronglyMeasurableOpField μ
      (fun ω ↦ formResolventSub ι_fib (q_fib ω) hι_fib_inj hι_fib_dense (-(κ : ℂ)))) :
    formResolventSub ι_tot q_tot hι_tot_inj hι_tot_dense (-(κ : ℂ)) =
      ContinuousLinearMap.unitaryConjStrongDecomposableOp U_H
        (fun ω ↦ formResolventSub ι_fib (q_fib ω) hι_fib_inj hι_fib_dense (-(κ : ℂ))) hsm := by
  obtain ⟨M, hM⟩ := hq_fib_bd; obtain ⟨α, hα, hcoer⟩ := hq_fib_coer
  obtain ⟨T_inv, hT_inv_meas, hT_inv_eq⟩ := riesz_inv_fiber_aux hq_fib_herm hq_fib_meas
    ⟨M, hM⟩ ⟨α, hα, hcoer⟩
  have htot_herm := hermitian_of_integral_form U_V hq_fib_herm hq_fib_meas ⟨M, hM⟩ hq_tot
  have htot_coer := isSesqCoercive_shiftedForm_of_integral_form U_H U_V hcompat hq_fib_meas
    ⟨M, hM⟩ ⟨α, hα, hcoer⟩ hq_tot
  ext F
  have hcoer_fib : ∀ ω, (shiftedForm ι_fib (q_fib ω) κ).IsSesqCoercive := fun ω ↦ ⟨α, hα, hcoer ω⟩
  let y_fib := fun ω ↦ formInvV ι_fib (shiftedForm ι_fib (q_fib ω) κ)
    (shiftedForm_herm (hq_fib_herm ω) κ) (hcoer_fib ω) ((U_H F) ω)
  have hy_meas : AEStronglyMeasurable y_fib μ :=
    (show y_fib = fun ω ↦ T_inv ω (ι_fib.adjoint ((U_H F) ω)) from
      funext fun ω ↦ hT_inv_eq ω ((U_H F) ω) (hcoer_fib ω)) ▸
      hT_inv_meas.aestronglyMeasurable_apply
        (ι_fib.adjoint.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (U_H F)))
  have hy_memLp : MemLp y_fib 2 μ := (Lp.memLp (U_H F)).of_le_mul (c := α⁻¹ * ‖ι_fib‖) hy_meas
    (.of_forall fun ω ↦ ((formInvV ι_fib _ _ (hcoer_fib ω)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (norm_formInvV_le _ (hcoer_fib ω) hα (hcoer ω))
        (norm_nonneg _)))
  let u := U_V.symm (hy_memLp.toLp y_fib)
  have hUu : (U_V u) =ᵐ[μ] y_fib := by rw [U_V.apply_symm_apply]; exact hy_memLp.coeFn_toLp
  have hιu_eq : ι_tot u = ContinuousLinearMap.unitaryConjStrongDecomposableOp U_H
      (fun ω ↦ formResolventSub ι_fib (q_fib ω) hι_fib_inj hι_fib_dense (-(κ : ℂ))) hsm F := by
    refine U_H.injective (Lp.ext ?_)
    filter_upwards [hcompat u, hUu, ContinuousLinearMap.apply_unitaryConjStrongDecomposableOp_ae
      U_H (fun ω ↦ formResolventSub ι_fib (q_fib ω) hι_fib_inj hι_fib_dense (-(κ : ℂ))) hsm F]
      with ω hcω huω hUω
    rw [hcω, huω, hUω, formResolventSub_neg_ofReal (hq_fib_herm ω) (hcoer_fib ω), formInv_apply]
  have hvar : ∀ v : V_tot, shiftedForm ι_tot q_tot κ u v =
      (ContinuousLinearMap.toSesqForm ι_tot F) v := fun v ↦ by
    have h1 : q_tot v u = ∫ ω, q_fib ω ((U_V v) ω) (y_fib ω) ∂μ :=
      (hq_tot v u).trans (integral_congr_ae (hUu.mono fun ω hω ↦ by dsimp only; rw [hω]))
    have h2 : ⟪ι_tot v, ι_tot u⟫_ℂ = ∫ ω, ⟪ι_fib ((U_V v) ω), ι_fib (y_fib ω)⟫_ℂ ∂μ := by
      rw [← U_H.inner_map_map (ι_tot v) (ι_tot u), L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [hcompat v, hcompat u, hUu] with ω hv hu hy; rw [hv, hu, hy]
    have hint_q := (integrable_directIntegralForm_apply hq_fib_meas hM (U_V v) (U_V u)).congr
      (hUu.mono fun ω hω ↦ congrArg (q_fib ω ((U_V v) ω)) hω)
    have hint_in : Integrable (fun ω ↦ (κ : ℂ) * ⟪ι_fib ((U_V v) ω), ι_fib (y_fib ω)⟫_ℂ) μ := by
      refine ((L2.integrable_inner (U_H (ι_tot v)) (U_H (ι_tot u))).const_mul (κ : ℂ)).congr ?_
      filter_upwards [hcompat v, hcompat u, hUu] with ω hv hu hy; rw [hv, hu, hy]
    have hpw : ∀ ω, q_fib ω ((U_V v) ω) (y_fib ω) +
        (κ : ℂ) * ⟪ι_fib ((U_V v) ω), ι_fib (y_fib ω)⟫_ℂ = ⟪ι_fib ((U_V v) ω), (U_H F) ω⟫_ℂ :=
      fun ω ↦ apply_formInvV (shiftedForm_herm (hq_fib_herm ω) κ) (hcoer_fib ω) _ _
    have hvar_r : shiftedForm ι_tot q_tot κ v u = ⟪ι_tot v, F⟫_ℂ := by
      rw [shiftedForm_apply, h1, h2, ← integral_const_mul, ← integral_add hint_q hint_in,
        integral_congr_ae (.of_forall hpw), ← U_H.inner_map_map (ι_tot v) F, L2.inner_def]
      exact integral_congr_ae ((hcompat v).mono fun ω hv ↦ by dsimp only; rw [hv])
    rw [← shiftedForm_herm htot_herm κ v u, hvar_r, inner_conj_symm]
    simp [ContinuousLinearMap.toSesqForm_apply_coe]
  rw [formResolventSub_neg_ofReal htot_herm htot_coer, formInv_apply, formInvV_def]
  dsimp only [ContinuousLinearMap.comp_apply]; rw [← htot_coer.eq_solutionOfFunctional hvar, hιu_eq]

variable [CompleteSpace H_tot]
section IntegratedFormResolvent
variable [hsep : TopologicalSpace.SeparableSpace V_fib]
  {ι_tot : V_tot →L[ℂ] H_tot} {ι_fib : V_fib →L[ℂ] H_fib}
  (hι_tot_inj : Function.Injective ι_tot) (hι_tot_dense : DenseRange ι_tot)
  (hι_fib_inj : Function.Injective ι_fib) (hι_fib_dense : DenseRange ι_fib)
  (U_H : H_tot ≃ₗᵢ[ℂ] DirectIntegral μ H_fib) (U_V : V_tot ≃L[ℂ] DirectIntegral μ V_fib)
  (hcompat : ∀ u : V_tot, ∀ᵐ ω ∂μ, (U_H (ι_tot u)) ω = ι_fib ((U_V u) ω))
  {q_tot : V_tot →L⋆[ℂ] V_tot →L[ℂ] ℂ} {q_fib : Λ → V_fib →L⋆[ℂ] V_fib →L[ℂ] ℂ}
  (hq_fib_herm : ∀ ω x y, conj (q_fib ω x y) = q_fib ω y x)
  (hq_fib_meas : ∀ x y, AEStronglyMeasurable (fun ω ↦ q_fib ω x y) μ)
  (hq_fib_bd : ∃ M : ℝ, ∀ ω x y, ‖q_fib ω x y‖ ≤ M * ‖x‖ * ‖y‖) {c₀ κ : ℝ} (hκ : -κ < c₀)
  (hq_fib_lb : ∀ ω x, c₀ * ‖ι_fib x‖ ^ 2 ≤ (q_fib ω x x).re)
  (hq_fib_coer : ∃ α > 0, ∀ ω x, α * ‖x‖ ^ 2 ≤ (shiftedForm ι_fib (q_fib ω) κ x x).re)
  (hq_tot : ∀ u v : V_tot, q_tot u v = ∫ ω, q_fib ω ((U_V u) ω) ((U_V v) ω) ∂μ)
include hsep hι_tot_inj hι_tot_dense hι_fib_inj hι_fib_dense U_H U_V hcompat hq_fib_herm
  hq_fib_meas hq_fib_bd hκ hq_fib_lb hq_fib_coer hq_tot

private lemma directIntegral_formOperator_package :
    (∀ {ζ : ℂ}, ζ.im ≠ 0 ∨ ζ.re < c₀ →
      ∃ hsm : ContinuousLinearMap.IsStronglyMeasurableOpField μ
          (fun ω ↦ formResolventSub ι_fib (q_fib ω) hι_fib_inj hι_fib_dense ζ),
        formResolventSub ι_tot q_tot hι_tot_inj hι_tot_dense ζ =
          ContinuousLinearMap.unitaryConjStrongDecomposableOp U_H
            (fun ω ↦ formResolventSub ι_fib (q_fib ω) hι_fib_inj hι_fib_dense ζ) hsm) ∧
    (∀ u f : H_tot,
      (∃ hu : u ∈ (formOperator ι_tot q_tot hι_tot_inj hι_tot_dense).domain,
        formOperator ι_tot q_tot hι_tot_inj hι_tot_dense ⟨u, hu⟩ = f) ↔
        ∀ᵐ ω ∂μ, ∃ hω : (U_H u) ω ∈
            (formOperator ι_fib (q_fib ω) hι_fib_inj hι_fib_dense).domain,
          formOperator ι_fib (q_fib ω) hι_fib_inj hι_fib_dense ⟨(U_H u) ω, hω⟩ = (U_H f) ω) := by
  obtain ⟨α, hα, hcoer⟩ := hq_fib_coer
  have hsa_tot := isSelfAdjoint_formOperator_of_integral_form hι_tot_inj hι_tot_dense U_H U_V
    hcompat hq_fib_herm hq_fib_meas hq_fib_bd ⟨α, hα, hcoer⟩ hq_tot
  have hlb_tot := formOperator_hasLowerBound hι_tot_inj hι_tot_dense
    (lowerBound_of_integral_form U_H U_V hcompat hq_fib_meas hq_fib_bd hq_fib_lb hq_tot)
  have hsa_fib := fun ω ↦ isSelfAdjoint_formOperator_of_semibounded hι_fib_inj hι_fib_dense
    (hq_fib_herm ω) ⟨α, hα, hcoer ω⟩
  have hlb_fib := fun ω ↦ formOperator_hasLowerBound hι_fib_inj hι_fib_dense (hq_fib_lb ω)
  have hsm₀ := isStronglyMeasurableOpField_formResolventSub_neg_kappa hι_fib_inj hι_fib_dense
    hq_fib_herm hq_fib_meas hq_fib_bd hκ hq_fib_lb ⟨α, hα, hcoer⟩
  have heq₀ := formResolventSub_neg_kappa_eq_unitaryConjStrongDecomposableOp hι_tot_inj hι_tot_dense
    hι_fib_inj hι_fib_dense U_H U_V hcompat hq_fib_herm hq_fib_meas hq_fib_bd ⟨α, hα, hcoer⟩
    hq_tot hsm₀
  have hκ' : (-(κ : ℂ)).im ≠ 0 ∨ (-(κ : ℂ)).re < c₀ :=
    Or.inr (by rw [Complex.neg_re, Complex.ofReal_re]; exact hκ)
  have hζ_tot := hlb_tot.mem_resolventSet_of_im_ne_zero_or_lt hsa_tot hκ'
  have hζ_fib := fun ω ↦ (hlb_fib ω).mem_resolventSet_of_im_ne_zero_or_lt (hsa_fib ω) hκ'
  refine ⟨fun {_} hζ ↦ LinearPMap.HasLowerBound.directIntegral_resolvent_continuation U_H hsa_tot
      hlb_tot hsa_fib hlb_fib hκ' hζ ⟨hsm₀, by simpa only [formResolventSub_def] using heq₀⟩,
    fun u f ↦ ?_⟩
  set g := f - (-(κ : ℂ)) • u
  have hUg_ae : (U_H g) =ᵐ[μ] fun ω ↦ (U_H f) ω - (-(κ : ℂ)) • (U_H u) ω := by
    filter_upwards [Lp.coeFn_sub (U_H f) (U_H ((-(κ : ℂ)) • u)),
      Lp.coeFn_smul (-(κ : ℂ)) (U_H u)] with ω hsub hsmul
    rw [← U_H.map_sub] at hsub; rw [← U_H.map_smul] at hsmul
    rw [hsub, Pi.sub_apply, hsmul, Pi.smul_apply]
  constructor
  · rintro ⟨hu, rfl⟩
    have hu_eq : u = ContinuousLinearMap.unitaryConjStrongDecomposableOp U_H (fun ω ↦
        formResolventSub ι_fib (q_fib ω) hι_fib_inj hι_fib_dense (-(κ : ℂ))) hsm₀ g :=
      heq₀ ▸ (formResolventSub_apply_sub_smul hζ_tot ⟨u, hu⟩).symm
    filter_upwards [hu_eq ▸ ContinuousLinearMap.apply_unitaryConjStrongDecomposableOp_ae U_H
      (fun ω ↦ formResolventSub ι_fib (q_fib ω) hι_fib_inj hι_fib_dense (-(κ : ℂ))) hsm₀ g,
      hUg_ae] with ω hω hFω
    have hmem := hω ▸ formResolventSub_mem_domain (hζ_fib ω) ((U_H g) ω)
    have hsub : (⟨(U_H u) ω, hmem⟩ :
        (formOperator ι_fib (q_fib ω) hι_fib_inj hι_fib_dense).domain) =
        ⟨_, formResolventSub_mem_domain (hζ_fib ω) ((U_H g) ω)⟩ := Subtype.ext hω
    exact ⟨hmem, by rw [hsub, apply_formResolventSub (hζ_fib ω) ((U_H g) ω), ← hω, hFω]; abel⟩
  · intro hae
    have hu_eq : formResolventSub ι_tot q_tot hι_tot_inj hι_tot_dense (-(κ : ℂ)) g = u := by
      rw [heq₀]; refine U_H.injective ?_
      rw [ContinuousLinearMap.unitaryConjStrongDecomposableOp_apply, U_H.apply_symm_apply]
      refine Lp.ext ?_
      filter_upwards [ContinuousLinearMap.strongDecomposableOp_apply_ae (fun ω ↦
          formResolventSub ι_fib (q_fib ω) hι_fib_inj hι_fib_dense (-(κ : ℂ))) hsm₀ (U_H g),
        hae, hUg_ae] with ω h1 ⟨hω, h2⟩ h3
      rw [h1, h3, ← h2]; exact formResolventSub_apply_sub_smul (hζ_fib ω) ⟨(U_H u) ω, hω⟩
    have hsub : (⟨u, hu_eq ▸ formResolventSub_mem_domain hζ_tot g⟩ :
        (formOperator ι_tot q_tot hι_tot_inj hι_tot_dense).domain) =
        ⟨_, formResolventSub_mem_domain hζ_tot g⟩ := Subtype.ext hu_eq.symm
    exact ⟨hu_eq ▸ formResolventSub_mem_domain hζ_tot g, by
      rw [hsub, apply_formResolventSub hζ_tot g, hu_eq]; simp [g]⟩

/-- Strong operator measurability of fiber form resolvents on `{ζ : ℂ | ζ.im ≠ 0 ∨ ζ.re < c₀}`. -/
theorem isStronglyMeasurableOpField_formResolventSub_of_integral_form
    {ζ : ℂ} (hζ : ζ.im ≠ 0 ∨ ζ.re < c₀) :
    ContinuousLinearMap.IsStronglyMeasurableOpField μ
      (fun ω ↦ formResolventSub ι_fib (q_fib ω) hι_fib_inj hι_fib_dense ζ) :=
  ((directIntegral_formOperator_package hι_tot_inj hι_tot_dense hι_fib_inj hι_fib_dense
    U_H U_V hcompat hq_fib_herm hq_fib_meas hq_fib_bd hκ hq_fib_lb hq_fib_coer hq_tot).1 hζ).1

/-- **Direct-Integral Form Resolvent Unitary-Conjugation Theorem** on
`{ζ : ℂ | ζ.im ≠ 0 ∨ ζ.re < c₀}`. -/
theorem formResolventSub_eq_unitaryConjStrongDecomposableOp_of_integral_form
    {ζ : ℂ} (hζ : ζ.im ≠ 0 ∨ ζ.re < c₀)
    (hsm : ContinuousLinearMap.IsStronglyMeasurableOpField μ
      (fun ω ↦ formResolventSub ι_fib (q_fib ω) hι_fib_inj hι_fib_dense ζ)) :
    formResolventSub ι_tot q_tot hι_tot_inj hι_tot_dense ζ =
      ContinuousLinearMap.unitaryConjStrongDecomposableOp U_H
        (fun ω ↦ formResolventSub ι_fib (q_fib ω) hι_fib_inj hι_fib_dense ζ) hsm :=
  ((directIntegral_formOperator_package hι_tot_inj hι_tot_dense hι_fib_inj hι_fib_dense U_H U_V
    hcompat hq_fib_herm hq_fib_meas hq_fib_bd hκ hq_fib_lb hq_fib_coer hq_tot).1 hζ).2.trans
    (ContinuousLinearMap.unitaryConjStrongDecomposableOp_congr_ae U_H _ _ (.of_forall fun _ ↦ rfl))

/-- **Full domain and action equivalence** for direct-integral form operators. -/
theorem mem_domain_and_apply_formOperator_iff_of_integral_form (u f : H_tot) :
    (∃ hu : u ∈ (formOperator ι_tot q_tot hι_tot_inj hι_tot_dense).domain,
      formOperator ι_tot q_tot hι_tot_inj hι_tot_dense ⟨u, hu⟩ = f) ↔
      ∀ᵐ ω ∂μ, ∃ hω : (U_H u) ω ∈
          (formOperator ι_fib (q_fib ω) hι_fib_inj hι_fib_dense).domain,
        formOperator ι_fib (q_fib ω) hι_fib_inj hι_fib_dense ⟨(U_H u) ω, hω⟩ = (U_H f) ω :=
  (directIntegral_formOperator_package hι_tot_inj hι_tot_dense hι_fib_inj hι_fib_dense
    U_H U_V hcompat hq_fib_herm hq_fib_meas hq_fib_bd hκ hq_fib_lb hq_fib_coer hq_tot).2 u f

/-- **Forward domain and action intertwining** for direct-integral form operators. -/
theorem ae_mem_domain_and_apply_formOperator_of_integral_form
    (u : (formOperator ι_tot q_tot hι_tot_inj hι_tot_dense).domain) :
    ∀ᵐ ω ∂μ, (U_H (u : H_tot)) ω ∈
        (formOperator ι_fib (q_fib ω) hι_fib_inj hι_fib_dense).domain ∧
      ∀ hω : (U_H (u : H_tot)) ω ∈
          (formOperator ι_fib (q_fib ω) hι_fib_inj hι_fib_dense).domain,
        (U_H (formOperator ι_tot q_tot hι_tot_inj hι_tot_dense u)) ω =
          formOperator ι_fib (q_fib ω) hι_fib_inj hι_fib_dense ⟨(U_H (u : H_tot)) ω, hω⟩ :=
  ((mem_domain_and_apply_formOperator_iff_of_integral_form hι_tot_inj hι_tot_dense hι_fib_inj
    hι_fib_dense U_H U_V hcompat hq_fib_herm hq_fib_meas hq_fib_bd hκ hq_fib_lb hq_fib_coer
    hq_tot u (formOperator ι_tot q_tot hι_tot_inj hι_tot_dense u)).mp ⟨u.2, rfl⟩).mono
    fun _ ⟨hω, heq⟩ ↦ ⟨hω, fun _ ↦ heq.symm⟩

/-- **Converse domain membership from `L²` fiber action**. -/
theorem mem_domain_formOperator_of_ae_mem_memLp_of_integral_form
    (u : H_tot) {f_fib : Λ → H_fib} (hf_L2 : MemLp f_fib 2 μ)
    (hae : ∀ᵐ ω ∂μ, ∃ hω : (U_H u) ω ∈
        (formOperator ι_fib (q_fib ω) hι_fib_inj hι_fib_dense).domain,
      formOperator ι_fib (q_fib ω) hι_fib_inj hι_fib_dense ⟨(U_H u) ω, hω⟩ = f_fib ω) :
    ∃ hu : u ∈ (formOperator ι_tot q_tot hι_tot_inj hι_tot_dense).domain,
      (U_H (formOperator ι_tot q_tot hι_tot_inj hι_tot_dense ⟨u, hu⟩)) =ᵐ[μ] f_fib := by
  set f : H_tot := U_H.symm (hf_L2.toLp f_fib)
  have hUf : (U_H f) =ᵐ[μ] f_fib := by
    rw [show U_H f = hf_L2.toLp f_fib from U_H.apply_symm_apply _]; exact hf_L2.coeFn_toLp
  obtain ⟨hu, htot⟩ := (mem_domain_and_apply_formOperator_iff_of_integral_form hι_tot_inj
    hι_tot_dense hι_fib_inj hι_fib_dense U_H U_V hcompat hq_fib_herm hq_fib_meas hq_fib_bd hκ
    hq_fib_lb hq_fib_coer hq_tot u f).mpr
    (hae.mp (hUf.mono fun ω h1 ⟨hω, heq⟩ ↦ ⟨hω, heq.trans h1.symm⟩))
  exact ⟨hu, htot ▸ hUf⟩
end IntegratedFormResolvent
end SeparableFormResolvent
end DirectIntegralFormTheorem

/-! ### Part 5: Concrete Non-Vacuity Witness on `[0, 1]` -/

section Witness
private def witnessPotential (ω : ℝ) : ℝ := 1 + max 0 (min ω 1)
private lemma witnessPotential_eq_on_Icc {ω : ℝ} (hω : ω ∈ Set.Icc (0 : ℝ) 1) :
    witnessPotential ω = 1 + ω := by simp [witnessPotential, min_eq_left hω.2, max_eq_right hω.1]
private lemma one_le_witnessPotential (ω : ℝ) : 1 ≤ witnessPotential ω := by
  simp only [witnessPotential, le_add_iff_nonneg_right, le_max_iff, le_refl, true_or]
private lemma witnessPotential_le_two (ω : ℝ) : witnessPotential ω ≤ 2 := by
  linarith [max_le zero_le_one (min_le_right ω 1),
    show witnessPotential ω = 1 + max 0 (min ω 1) from rfl]
private lemma witness_support_Icc : ∀ ω ∈ Set.Icc (0 : ℝ) 1, ∀ U ∈ 𝓝 ω,
    0 < (volume.restrict (Set.Icc (0 : ℝ) 1)) (Set.Icc (0 : ℝ) 1 ∩ U) := by
  intro ω hω U hU; obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
  set δ := min r (1 / 2); have hδ : 0 < δ := lt_min hr (by norm_num)
  have hmeas : ∀ a b : ℝ, a < b → Set.Ioo a b ⊆ Set.Icc (0 : ℝ) 1 ∩ U →
      0 < (volume.restrict (Set.Icc (0 : ℝ) 1)) (Set.Icc (0 : ℝ) 1 ∩ U) := fun a b hab hsub ↦
    (by rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr fun y hy ↦
        (hsub hy).1, Real.volume_Ioo]; simp [hab] :
      0 < (volume.restrict (Set.Icc (0 : ℝ) 1)) (Set.Ioo a b)).trans_le (measure_mono hsub)
  by_cases hhalf : ω ≤ 1 / 2
  · refine hmeas ω (ω + δ) (by linarith) fun y hy ↦ ⟨⟨?_, ?_⟩, hball ?_⟩
    · linarith [hω.1, hy.1]
    · linarith [hhalf, hy.2, min_le_right r (1 / 2)]
    · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hy.1, hy.2, min_le_left r (1 / 2)]
  · push Not at hhalf
    refine hmeas (ω - δ) ω (by linarith) fun y hy ↦ ⟨⟨?_, ?_⟩, hball ?_⟩
    · linarith [hhalf, hy.1, min_le_right r (1 / 2)]
    · linarith [hω.2, hy.2]
    · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hy.1, hy.2, min_le_left r (1 / 2)]
private lemma witness_iSup_eq {ζ : ℂ} {c : ℝ}
    (hbd : ∀ ω ∈ Set.Icc (0 : ℝ) 1, ‖((1 + (ω : ℂ) - ζ)⁻¹ : ℂ)‖ ≤ c)
    (h0 : ‖((1 + ((0 : ℝ) : ℂ) - ζ)⁻¹ : ℂ)‖ = c) :
    (⨆ ω : Set.Icc (0 : ℝ) 1, ‖((1 + (ω.1 : ℂ) - ζ)⁻¹ : ℂ)‖) = c :=
  le_antisymm (ciSup_le fun ⟨ω, hω⟩ ↦ hbd ω hω) <|
    h0 ▸ le_ciSup ⟨c, Set.forall_mem_range.mpr fun ω : Set.Icc (0 : ℝ) 1 ↦ hbd ω.1 ω.2⟩
      ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩

/-- **Concrete Non-Vacuity Witness on `[0, 1]`**: multiplication potential `1 + ω` on `[0, 1]`. -/
theorem exists_directIntegral_formOperator_witness :
    ∃ (q_fib : ℝ → ℂ →L⋆[ℂ] ℂ →L[ℂ] ℂ)
      (q_tot : DirectIntegral (volume.restrict (Set.Icc (0 : ℝ) 1)) ℂ →L⋆[ℂ]
        DirectIntegral (volume.restrict (Set.Icc (0 : ℝ) 1)) ℂ →L[ℂ] ℂ),
      let μ := volume.restrict (Set.Icc (0 : ℝ) 1)
      let ι := ContinuousLinearMap.id ℂ (DirectIntegral μ ℂ)
      let hι_inj : Function.Injective ι := Function.injective_id
      let hι_dense : DenseRange ι := Function.Surjective.denseRange Function.surjective_id
      (∀ ω ∈ Set.Icc (0 : ℝ) 1, ∀ x y : ℂ, q_fib ω x y = (1 + (ω : ℂ)) * conj x * y) ∧
      (∀ u v : DirectIntegral μ ℂ, q_tot u v = ∫ ω, q_fib ω (u ω) (v ω) ∂μ) ∧
      IsSelfAdjoint (formOperator ι q_tot hι_inj hι_dense) ∧
      (formOperator ι q_tot hι_inj hι_dense).HasLowerBound 1 ∧
      (∀ ζ : ℂ, ζ.im ≠ 0 ∨ ζ.re < 1 →
        ζ ∈ (formOperator ι q_tot hι_inj hι_dense).resolventSet ∧
        (∀ f : DirectIntegral μ ℂ, ∀ᵐ ω ∂μ, ω ∈ Set.Icc (0 : ℝ) 1 ∧
          (formResolventSub ι q_tot hι_inj hι_dense ζ f) ω = (1 + (ω : ℂ) - ζ)⁻¹ * f ω) ∧
        ‖formResolventSub ι q_tot hι_inj hι_dense ζ‖ =
          ⨆ ω : Set.Icc (0 : ℝ) 1, ‖(1 + (ω.1 : ℂ) - ζ)⁻¹‖) ∧
      ‖formResolventSub ι q_tot hι_inj hι_dense 0‖ = 1 ∧
      ‖formResolventSub ι q_tot hι_inj hι_dense (-(1 : ℂ))‖ = (2 : ℝ)⁻¹ ∧
      ‖formResolventSub ι q_tot hι_inj hι_dense Complex.I‖ = (Real.sqrt 2)⁻¹ := by
  let μ := volume.restrict (Set.Icc (0 : ℝ) 1)
  let ι := ContinuousLinearMap.id ℂ (DirectIntegral μ ℂ); let ι_fib := ContinuousLinearMap.id ℂ ℂ
  have hι_inj : Function.Injective ι := Function.injective_id
  have hι_dense : DenseRange ι := Function.Surjective.denseRange Function.surjective_id
  have hι_fib_inj : Function.Injective ι_fib := Function.injective_id
  have hι_fib_dense : DenseRange ι_fib := Function.Surjective.denseRange Function.surjective_id
  let q_fib : ℝ → ℂ →L⋆[ℂ] ℂ →L[ℂ] ℂ := fun ω ↦
    ContinuousLinearMap.toSesqForm ((witnessPotential ω : ℂ) • (1 : ℂ →L[ℂ] ℂ))
  have hq_apply : ∀ ω x y, q_fib ω x y = (witnessPotential ω : ℂ) * conj x * y := fun ω x y ↦ by
    change ⟪x, ((witnessPotential ω : ℂ) • (1 : ℂ →L[ℂ] ℂ)) y⟫_ℂ = _; simp [mul_comm, mul_assoc]
  have hq_herm : ∀ ω x y, conj (q_fib ω x y) = q_fib ω y x := fun ω x y ↦ by
    simp only [hq_apply, map_mul, Complex.conj_ofReal, starRingEnd_self_apply]; ring
  have hcont_V : Continuous witnessPotential :=
    continuous_const.add (continuous_const.max (continuous_id.min continuous_const))
  have hq_meas : ∀ x y, AEStronglyMeasurable (fun ω ↦ q_fib ω x y) μ := fun x y ↦ by
    simp_rw [hq_apply]; exact (((Complex.continuous_ofReal.comp hcont_V).mul
      continuous_const).mul continuous_const).aestronglyMeasurable
  have hq_bd : ∀ ω x y, ‖q_fib ω x y‖ ≤ 2 * ‖x‖ * ‖y‖ := fun ω x y ↦ by
    rw [hq_apply, norm_mul, norm_mul, Complex.norm_real, Complex.norm_conj,
      Real.norm_of_nonneg (zero_le_one.trans (one_le_witnessPotential ω))]
    gcongr; exact witnessPotential_le_two ω
  have hq_lb : ∀ ω x, 1 * ‖ι_fib x‖ ^ 2 ≤ (q_fib ω x x).re := fun ω x ↦ by
    rw [hq_apply, ContinuousLinearMap.id_apply, mul_assoc, Complex.conj_mul', ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, Complex.ofReal_re, one_mul]
    exact le_mul_of_one_le_left (sq_nonneg ‖x‖) (one_le_witnessPotential ω)
  have hq_coer : ∀ ω x, 1 * ‖x‖ ^ 2 ≤ (shiftedForm ι_fib (q_fib ω) 0 x x).re :=
    fun ω x ↦ by rw [shiftedForm_zero]; exact hq_lb ω x
  let U_H := LinearIsometryEquiv.refl ℂ (DirectIntegral μ ℂ)
  let U_V := ContinuousLinearEquiv.refl ℂ (DirectIntegral μ ℂ)
  let q_tot := directIntegralForm U_V q_fib hq_meas ⟨2, hq_bd⟩
  have hcompat : ∀ u, ∀ᵐ ω ∂μ, (U_H (ι u)) ω = ι_fib ((U_V u) ω) := fun _ ↦ .of_forall fun _ ↦ rfl
  have hq_tot_eq := directIntegralForm_apply U_V q_fib hq_meas ⟨2, hq_bd⟩
  have hsa_tot := isSelfAdjoint_formOperator_of_integral_form hι_inj hι_dense U_H U_V hcompat
    hq_herm hq_meas ⟨2, hq_bd⟩ ⟨1, one_pos, hq_coer⟩ hq_tot_eq
  have hlb_tot := formOperator_hasLowerBound hι_inj hι_dense
    (lowerBound_of_integral_form U_H U_V hcompat hq_meas ⟨2, hq_bd⟩ hq_lb hq_tot_eq)
  have hne_all : ∀ ω {ζ : ℂ}, ζ.im ≠ 0 ∨ ζ.re < 1 → (witnessPotential ω : ℂ) - ζ ≠ 0 :=
      fun ω ζ hζ h0 ↦ by
    have hre := congrArg Complex.re h0; have him := congrArg Complex.im h0
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.zero_re, Complex.sub_im,
      Complex.ofReal_im, zero_sub, Complex.zero_im, neg_eq_zero] at hre him
    exact hζ.elim (fun h ↦ h him) (fun h ↦ by linarith [one_le_witnessPotential ω])
  have hfib_res : ∀ ω {ζ : ℂ}, ζ.im ≠ 0 ∨ ζ.re < 1 →
      formResolventSub ι_fib (q_fib ω) hι_fib_inj hι_fib_dense ζ =
        ((witnessPotential ω : ℂ) - ζ)⁻¹ • (1 : ℂ →L[ℂ] ℂ) := fun ω ζ hζ ↦ by
    have hζ_ω := (formOperator_hasLowerBound hι_fib_inj hι_fib_dense
      (hq_lb ω)).mem_resolventSet_of_im_ne_zero_or_lt (isSelfAdjoint_formOperator_of_semibounded
      hι_fib_inj hι_fib_dense (hq_herm ω) ⟨1, one_pos, hq_coer ω⟩) hζ
    refine ContinuousLinearMap.ext fun F ↦ ?_
    have hform : ∀ v : ℂ, q_fib ω v (((witnessPotential ω : ℂ) - ζ)⁻¹ * F) =
        ⟪ι_fib v, F + ζ • (((witnessPotential ω : ℂ) - ζ)⁻¹ * F)⟫_ℂ := fun v ↦ by
      rw [hq_apply, ContinuousLinearMap.id_apply, RCLike.inner_apply, smul_eq_mul]
      have h1 : (witnessPotential ω : ℂ) * (((witnessPotential ω : ℂ) - ζ)⁻¹ * F) =
          F + ζ * (((witnessPotential ω : ℂ) - ζ)⁻¹ * F) := by field_simp [hne_all ω hζ]; ring
      linear_combination conj v * h1
    have hx : ((witnessPotential ω : ℂ) - ζ)⁻¹ * F ∈
        (formOperator ι_fib (q_fib ω) hι_fib_inj hι_fib_dense).domain := ⟨_, rfl, _, hform⟩
    simpa [smul_eq_mul, add_sub_cancel_right, formOperator_apply_eq hι_fib_inj hι_fib_dense
      ⟨_, hx⟩ rfl hform] using formResolventSub_apply_sub_smul hζ_ω ⟨_, hx⟩
  have hs_ne : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
  have hs_ae : ∀ᵐ ω ∂μ, ω ∈ Set.Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
  have hmain : ∀ ζ : ℂ, ζ.im ≠ 0 ∨ ζ.re < 1 →
      ζ ∈ (formOperator ι q_tot hι_inj hι_dense).resolventSet ∧
      (∀ f : DirectIntegral μ ℂ, ∀ᵐ ω ∂μ, ω ∈ Set.Icc (0 : ℝ) 1 ∧
        (formResolventSub ι q_tot hι_inj hι_dense ζ f) ω = (1 + (ω : ℂ) - ζ)⁻¹ * f ω) ∧
      ‖formResolventSub ι q_tot hι_inj hι_dense ζ‖ =
        ⨆ ω : Set.Icc (0 : ℝ) 1, ‖(1 + (ω.1 : ℂ) - ζ)⁻¹‖ := fun ζ hζ ↦ by
    have hsm := isStronglyMeasurableOpField_formResolventSub_of_integral_form hι_inj hι_dense
      hι_fib_inj hι_fib_dense U_H U_V hcompat hq_herm hq_meas ⟨2, hq_bd⟩
      (by norm_num : -(0 : ℝ) < 1) hq_lb ⟨1, one_pos, hq_coer⟩ hq_tot_eq hζ
    have hconj := formResolventSub_eq_unitaryConjStrongDecomposableOp_of_integral_form hι_inj
      hι_dense hι_fib_inj hι_fib_dense U_H U_V hcompat hq_herm hq_meas ⟨2, hq_bd⟩
      (by norm_num : -(0 : ℝ) < 1) hq_lb ⟨1, one_pos, hq_coer⟩ hq_tot_eq hζ hsm
    refine ⟨hlb_tot.mem_resolventSet_of_im_ne_zero_or_lt hsa_tot hζ, fun f ↦ ?_, ?_⟩
    · filter_upwards [hs_ae, ContinuousLinearMap.apply_unitaryConjStrongDecomposableOp_ae U_H
          (fun ω ↦ formResolventSub ι_fib (q_fib ω) hι_fib_inj hι_fib_dense ζ) hsm f] with
        ω hω hUω
      refine ⟨hω, ?_⟩; rw [hconj]
      change (U_H (ContinuousLinearMap.unitaryConjStrongDecomposableOp U_H _ hsm f)) ω = _
      rw [hUω, hfib_res ω hζ, smul_apply, one_apply_eq_self, witnessPotential_eq_on_Icc hω,
        smul_eq_mul]; push_cast; rfl
    · rw [hconj, ContinuousLinearMap.norm_unitaryConjStrongDecomposableOp_eq_iSup_of_continuousOn
        U_H hs_ne hs_ae witness_support_Icc hsm (ContinuousOn.congr (Continuous.continuousOn
          (((Complex.continuous_ofReal.comp hcont_V).sub continuous_const).inv₀
            (fun ω ↦ hne_all ω hζ) |>.smul continuous_const)) fun ω _ ↦ hfib_res ω hζ)]
      exact iSup_congr fun ⟨ω, hω⟩ ↦ by
        rw [hfib_res ω hζ, witnessPotential_eq_on_Icc hω, norm_smul, norm_one, mul_one]; push_cast
        rfl
  refine ⟨q_fib, q_tot, ?_, hq_tot_eq, hsa_tot, hlb_tot, hmain, ?_, ?_, ?_⟩
  · intro ω hω x y; rw [hq_apply, witnessPotential_eq_on_Icc hω]; push_cast; rfl
  · rw [(hmain 0 (Or.inr zero_lt_one)).2.2]; refine witness_iSup_eq (fun ω hω ↦ ?_) (by norm_num)
    rw [sub_zero, norm_inv, show (1 : ℂ) + (ω : ℂ) = ((1 + ω : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by linarith [hω.1])]
    exact inv_le_one_of_one_le₀ (by linarith [hω.1])
  · rw [(hmain (-(1 : ℂ)) (Or.inr (by norm_num))).2.2]
    refine witness_iSup_eq (fun ω hω ↦ ?_) (by norm_num)
    rw [sub_neg_eq_add, norm_inv, show (1 : ℂ) + (ω : ℂ) + 1 = ((2 + ω : ℝ) : ℂ) by
      push_cast; ring, Complex.norm_real, Real.norm_of_nonneg (by linarith [hω.1])]
    exact inv_anti₀ two_pos (by linarith [hω.1])
  · rw [(hmain Complex.I (Or.inl (by simp))).2.2]; refine witness_iSup_eq (fun ω hω ↦ ?_)
      (by rw [norm_inv, Complex.norm_eq_sqrt_sq_add_sq]; simp; norm_num)
    rw [norm_inv, inv_le_inv₀ (norm_pos_iff.mpr fun h0 ↦ by
        simpa using congrArg Complex.im h0) (Real.sqrt_pos.mpr two_pos),
      Complex.norm_eq_sqrt_sq_add_sq]
    exact Real.sqrt_le_sqrt (by
      simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.I_re,
        sub_zero, Complex.sub_im, Complex.add_im, Complex.one_im, Complex.ofReal_im, add_zero,
        Complex.I_im, zero_sub, even_two, Even.neg_pow, one_pow]; nlinarith [hω.1])
end Witness
end MagneticSchrodinger
end
