/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Analysis.BoundedVariation.Compactness
public import TauCeti.Analysis.BoundedVariation.Space

import Mathlib.MeasureTheory.Function.UnifTight
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Topology.Compactness.SigmaCompact

/-!
# Global $L^1(\Omega)$ Compactness for Uniformly Bounded Families of Bounded Variation

On an open set $\Omega$ of finite Haar measure $\mu(\Omega) < \infty$ in a finite-dimensional real
inner product space $E$ (in particular on any bounded Lipschitz domain), any sequence $\{u_n\}$
uniformly bounded in $L^\infty(\Omega)$ and uniformly bounded in total variation on $\Omega$ admits
a subsequence converging globally in $L^1(\Omega)$ to a function $v \in BV(\Omega)$. Moreover,
pointwise a.e. bounds $u_n \in [a, b]$, integrability bounds $\int_\Omega u_n \le c$, and binary
indicator conditions $u_n \in \{0, 1\}$ pass to the limit $v$.

## Main declarations

* `MeasureTheory.exists_subseq_tendsto_setLIntegral_enorm_sub_of_norm_le`: global $L^1(\Omega)$
  compactness for uniformly bounded BV sequences on finite-measure open sets.
* `MeasureTheory.exists_subseq_tendsto_L1_of_bv_norm_le`: $L^1(\Omega)$ subsequence extraction in
  `TauCeti.BV μ Ω` preserving a.e. interval bounds, binary indicator values, and integral bounds.
* `MeasureTheory.isCompact_bv_Icc_totalVariationOn_le` and
  `MeasureTheory.isCompact_bv_binary_totalVariationOn_le`: compactness in
  `Lp ℝ 1 (μ.restrict Ω)` of bounded-variation sublevel sets for relaxed densities
  $\chi \in [0, 1]$ and binary designs $\chi \in \{0, 1\}$.
-/

public section

noncomputable section

namespace MeasureTheory

open Filter Metric Set TauCeti TopologicalSpace
open scoped ENNReal NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [μ.IsAddHaarMeasure] in
private lemma ae_mem_closed_of_tendsto_setLIntegral {u : ℕ → E → ℝ} {v : E → ℝ} {s : Set E}
    (hu_meas : ∀ n, AEStronglyMeasurable (u n) (μ.restrict s))
    (hv_meas : AEStronglyMeasurable v (μ.restrict s))
    (hconv : Tendsto (fun n ↦ ∫⁻ x in s, ‖u n x - v x‖ₑ ∂μ) atTop (𝓝 0))
    {C : Set ℝ} (hC : IsClosed C) (huC : ∀ n, ∀ᵐ x ∂μ.restrict s, u n x ∈ C) :
    ∀ᵐ x ∂μ.restrict s, v x ∈ C := by
  have htin : TendstoInMeasure (μ.restrict s) u atTop v := by
    refine tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero ?_
    simpa only [eLpNorm_one_eq_lintegral_eNorm ((hu_meas _).sub hv_meas), Pi.sub_apply] using hconv
  obtain ⟨φ, -, hφ⟩ := htin.exists_seq_tendsto_ae
  have huC_all : ∀ᵐ x ∂μ.restrict s, ∀ k, u (φ k) x ∈ C := ae_all_iff.2 fun k ↦ huC (φ k)
  filter_upwards [hφ, huC_all] with x hx hmem
  exact hC.mem_of_tendsto hx (Eventually.of_forall hmem)

/-- **Global $L^1(\Omega)$ compactness for uniformly bounded BV sequences.** Let
$\Omega \subseteq E$ be an open set with $\mu(\Omega) < \infty$. If a sequence $\{u_n\}$ satisfies
$\|u_n(x)\| \le M$ $\mu$-a.e. on $\Omega$ and $|Du_n|(\Omega) \le B$ for all $n$, then a
subsequence converges in $L^1(\Omega)$ to a function $v$ satisfying `MemBV μ Ω v`,
$|Dv|(\Omega) \le B$, and $\|v(x)\| \le M$ $\mu$-a.e. on $\Omega$. -/
theorem exists_subseq_tendsto_setLIntegral_enorm_sub_of_norm_le
    (hΩ_fin : μ Ω < ∞) {u : ℕ → E → ℝ} {M : ℝ} {B : ℝ≥0}
    (hmeas : ∀ n, AEStronglyMeasurable (u n) (μ.restrict Ω))
    (hbound : ∀ n, ∀ᵐ x ∂μ.restrict Ω, ‖u n x‖ ≤ M)
    (hvar : ∀ n, totalVariationOn μ Ω (u n) ≤ B) :
    ∃ v : E → ℝ, MemBV μ Ω v ∧ totalVariationOn μ Ω v ≤ B ∧
      (∀ᵐ x ∂μ.restrict Ω, ‖v x‖ ≤ M) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun j ↦ ∫⁻ x in Ω, ‖u (φ j) x - v x‖ₑ ∂μ) atTop (𝓝 0) := by
  have : IsFiniteMeasure (μ.restrict Ω) := ⟨by simpa using hΩ_fin⟩
  let M0 : ℝ≥0 := (ENNReal.ofReal M * μ Ω).toNNReal + B
  have hbdd : ∀ K, IsCompact K → K ⊆ Ω → ∃ U : Opens E, K ⊆ (U : Set E) ∧ U ≤ Ω ∧ ∃ C : ℝ≥0,
      ∀ n, ∫⁻ x in U, ‖u n x‖ₑ ∂μ ≤ C ∧ totalVariationOn μ U (u n) ≤ C := by
    intro K _ hKΩ
    refine ⟨Ω, hKΩ, le_rfl, M0, fun n ↦ ⟨?_, ?_⟩⟩
    · have h1 : ∫⁻ x in Ω, ‖u n x‖ₑ ∂μ ≤ ∫⁻ _ in Ω, ENNReal.ofReal M ∂μ :=
        lintegral_mono_ae ((hbound n).mono fun x hx ↦ by
          simpa only [Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs] using ENNReal.ofReal_le_ofReal hx)
      have h2 : ∫⁻ _ in Ω, ENNReal.ofReal M ∂μ = ENNReal.ofReal M * μ Ω := by
        rw [setLIntegral_const, mul_comm]
      have hne : ENNReal.ofReal M * μ Ω ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hΩ_fin.ne
      refine h1.trans (h2.le.trans ?_)
      rw [← ENNReal.coe_toNNReal hne]
      exact ENNReal.coe_le_coe.2 le_self_add
    · exact (hvar n).trans (ENNReal.coe_le_coe.2 le_add_self)
  obtain ⟨v, hv_loc, φ, hφ, hloc⟩ :=
    exists_subseq_tendsto_setLIntegral_enorm_sub_of_totalVariationOn_le hmeas hbdd
  have : LocallyCompactSpace Ω := Ω.isOpen.locallyCompactSpace
  let K : ℕ → Set E := fun m ↦ ((↑) : Ω → E) '' compactCovering Ω m
  have hKc : ∀ m, IsCompact (K m) := fun m ↦
    (isCompact_compactCovering Ω m).image continuous_subtype_val
  have hKΩ : ∀ m, K m ⊆ Ω := fun m ↦ Subtype.coe_image_subset _ _
  have hKmono : Monotone K := fun m n hmn ↦ image_mono (compactCovering_subset Ω hmn)
  have hKiUnion : ⋃ m, K m = (Ω : Set E) := by
    rw [← image_iUnion, iUnion_compactCovering, image_univ, Subtype.range_coe]
  have hv_bound_K (m : ℕ) : ∀ᵐ x ∂μ.restrict (K m), ‖v x‖ ≤ M := by
    have hIcc : ∀ᵐ x ∂μ.restrict (K m), v x ∈ Icc (-M) M := by
      refine ae_mem_closed_of_tendsto_setLIntegral
        (fun j ↦ (hmeas (φ j)).mono_measure (Measure.restrict_mono (hKΩ m) le_rfl))
        (hv_loc.integrableOn_compact_subset (hKΩ m) (hKc m)).aestronglyMeasurable
        (hloc (K m) (hKc m) (hKΩ m)) isClosed_Icc fun j ↦ ?_
      exact (ae_restrict_of_ae_restrict_of_subset (hKΩ m) (hbound (φ j))).mono fun x hx ↦
        abs_le.1 (by simpa only [Real.norm_eq_abs] using hx)
    exact hIcc.mono fun x hx ↦ by
      rw [Real.norm_eq_abs]
      exact abs_le.2 ⟨hx.1, hx.2⟩
  have hv_bound : ∀ᵐ x ∂μ.restrict Ω, ‖v x‖ ≤ M := by
    rw [← hKiUnion]
    exact (ae_restrict_iUnion_iff K _).2 hv_bound_K
  have hv_int : IntegrableOn v Ω μ := by
    refine Integrable.of_bound hv_loc.aestronglyMeasurable M ?_
    filter_upwards [hv_bound] with x hx
    exact hx
  have htail : Tendsto (fun m ↦ μ (Ω \ K m)) atTop (𝓝 0) := by
    have hinter : ⋂ m, ((Ω : Set E) \ K m) = ∅ := by
      ext x
      simp only [mem_iInter, Set.mem_sdiff, mem_empty_iff_false, iff_false]
      intro h
      have hxΩ : x ∈ (Ω : Set E) := (h 0).1
      rw [← hKiUnion, mem_iUnion] at hxΩ
      obtain ⟨m, hm⟩ := hxΩ
      exact (h m).2 hm
    have hanti : Antitone (fun m ↦ (Ω : Set E) \ K m) := fun m n hmn ↦
      sdiff_subset_sdiff_right (hKmono hmn)
    have hfin : ∃ m, μ ((Ω : Set E) \ K m) ≠ ⊤ :=
      ⟨0, ne_top_of_le_ne_top hΩ_fin.ne (measure_mono sdiff_subset)⟩
    have ht := tendsto_measure_iInter_atTop
      (fun m ↦ (Ω.isOpen.measurableSet.diff (hKc m).measurableSet).nullMeasurableSet) hanti hfin
    simpa only [Function.comp_def, hinter, measure_empty] using ht
  have hglobal : Tendsto (fun j ↦ ∫⁻ x in Ω, ‖u (φ j) x - v x‖ₑ ∂μ) atTop (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    by_cases hε_top : ε = ⊤
    · subst hε_top; exact Eventually.of_forall fun _ ↦ le_top
    have hε2 : (0 : ℝ≥0∞) < ε / 2 := ENNReal.div_pos hε.ne' ENNReal.ofNat_ne_top
    have h2M_ne_top : (2 : ℝ≥0∞) * ENNReal.ofReal M ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top
    obtain ⟨m, hm⟩ : ∃ m : ℕ, (2 : ℝ≥0∞) * ENNReal.ofReal M * μ ((Ω : Set E) \ K m) ≤ ε / 2 := by
      have hlim := ENNReal.Tendsto.const_mul htail (a := 2 * ENNReal.ofReal M) (Or.inr h2M_ne_top)
      rw [mul_zero] at hlim
      exact ((hlim.eventually (gt_mem_nhds hε2)).mono fun _ h ↦ h.le).exists
    have hloc_ev : ∀ᶠ j in atTop, ∫⁻ x in K m, ‖u (φ j) x - v x‖ₑ ∂μ ≤ ε / 2 :=
      (ENNReal.tendsto_nhds_zero.1 (hloc (K m) (hKc m) (hKΩ m))) _ hε2
    filter_upwards [hloc_ev] with j hj
    have hsplit : ∫⁻ x in Ω, ‖u (φ j) x - v x‖ₑ ∂μ =
        (∫⁻ x in K m, ‖u (φ j) x - v x‖ₑ ∂μ) +
          ∫⁻ x in (Ω : Set E) \ K m, ‖u (φ j) x - v x‖ₑ ∂μ := by
      have hunion : K m ∪ ((Ω : Set E) \ K m) = Ω := union_sdiff_cancel (hKΩ m)
      have hmeas_diff : MeasurableSet ((Ω : Set E) \ K m) :=
        Ω.isOpen.measurableSet.diff (hKc m).measurableSet
      calc ∫⁻ x in Ω, ‖u (φ j) x - v x‖ₑ ∂μ
          = ∫⁻ x in K m ∪ ((Ω : Set E) \ K m), ‖u (φ j) x - v x‖ₑ ∂μ := by rw [hunion]
        _ = (∫⁻ x in K m, ‖u (φ j) x - v x‖ₑ ∂μ) +
              ∫⁻ x in (Ω : Set E) \ K m, ‖u (φ j) x - v x‖ₑ ∂μ :=
            lintegral_union hmeas_diff disjoint_sdiff_self_right
    have hdiff_le : ∫⁻ x in (Ω : Set E) \ K m, ‖u (φ j) x - v x‖ₑ ∂μ ≤
        (2 : ℝ≥0∞) * ENNReal.ofReal M * μ ((Ω : Set E) \ K m) := by
      have hae : ∀ᵐ x ∂μ.restrict ((Ω : Set E) \ K m),
          ‖u (φ j) x - v x‖ₑ ≤ 2 * ENNReal.ofReal M := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset sdiff_subset (hbound (φ j)),
          ae_restrict_of_ae_restrict_of_subset sdiff_subset hv_bound] with x hx1 hx2
        calc ‖u (φ j) x - v x‖ₑ ≤ ‖u (φ j) x‖ₑ + ‖v x‖ₑ := eNorm_sub_le
          _ ≤ ENNReal.ofReal M + ENNReal.ofReal M := by
              rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
              exact add_le_add (ENNReal.ofReal_le_ofReal (by simpa [Real.norm_eq_abs] using hx1))
                (ENNReal.ofReal_le_ofReal (by simpa [Real.norm_eq_abs] using hx2))
          _ = 2 * ENNReal.ofReal M := (two_mul _).symm
      calc ∫⁻ x in (Ω : Set E) \ K m, ‖u (φ j) x - v x‖ₑ ∂μ
          ≤ ∫⁻ _ in (Ω : Set E) \ K m, 2 * ENNReal.ofReal M ∂μ := lintegral_mono_ae hae
        _ = 2 * ENNReal.ofReal M * μ ((Ω : Set E) \ K m) := by
            rw [setLIntegral_const, mul_comm]
    calc ∫⁻ x in Ω, ‖u (φ j) x - v x‖ₑ ∂μ
        = (∫⁻ x in K m, ‖u (φ j) x - v x‖ₑ ∂μ) +
            ∫⁻ x in (Ω : Set E) \ K m, ‖u (φ j) x - v x‖ₑ ∂μ := hsplit
      _ ≤ ε / 2 + ε / 2 := add_le_add hj (hdiff_le.trans hm)
      _ = ε := ENNReal.add_halves ε
  have hv_var : totalVariationOn μ Ω v ≤ B := by
    refine (totalVariationOn_le_liminf (l := atTop) (Eventually.of_forall fun j ↦
      IntegrableOn.locallyIntegrableOn (Integrable.of_bound (hmeas (φ j)) M (hbound (φ j))))
      hv_int.locallyIntegrableOn fun K' _ hK'Ω ↦ ?_).trans
      (liminf_le_of_frequently_le' (Frequently.of_forall fun j ↦ hvar (φ j)))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hglobal
      (fun _ ↦ zero_le) fun j ↦ lintegral_mono_set hK'Ω
  have hv_mem : MemBV μ Ω v := memBV_iff.2 ⟨hv_int, hv_var.trans_lt ENNReal.coe_lt_top⟩
  exact ⟨v, hv_mem, hv_var, hv_bound, φ, hφ, hglobal⟩

/-- **Global $L^1(\Omega)$ compactness in `TauCeti.BV μ Ω` with order and integral closure.**
Given a sequence `u : ℕ → BV μ Ω` on a finite-measure open set `Ω` satisfying `u n x ∈ [a, b]` a.e.
and `totalVariationOn μ Ω (u n) ≤ B`, a subsequence converges in `L¹(Ω)` to a limit `v : BV μ Ω`
satisfying `v x ∈ [a, b]` a.e. and `totalVariationOn μ Ω v ≤ B`. -/
theorem exists_subseq_tendsto_L1_of_bv_norm_le
    (hΩ_fin : μ Ω < ∞) {u : ℕ → BV μ Ω} {a b : ℝ} {B : ℝ≥0}
    (hu_mem : ∀ n, ∀ᵐ x ∂μ.restrict Ω, u n x ∈ Icc a b)
    (hvar : ∀ n, totalVariationOn μ Ω (u n) ≤ B) :
    ∃ v : BV μ Ω, totalVariationOn μ Ω v ≤ B ∧
      (∀ᵐ x ∂μ.restrict Ω, v x ∈ Icc a b) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun j ↦ (u (φ j)).toL1) atTop (𝓝 v.toL1) := by
  let M : ℝ := max |a| |b|
  have hbound : ∀ n, ∀ᵐ x ∂μ.restrict Ω, ‖(u n : E → ℝ) x‖ ≤ M := fun n ↦
    (hu_mem n).mono fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_le]
      dsimp only [M]
      exact ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, hx.1],
        by linarith [le_abs_self b, le_max_right |a| |b|, hx.2]⟩
  obtain ⟨v₀, hv₀_mem, hv₀_var, -, φ, hφ, hlim⟩ :=
    exists_subseq_tendsto_setLIntegral_enorm_sub_of_norm_le hΩ_fin
      (fun n ↦ (u n).integrableOn.aestronglyMeasurable) hbound hvar
  let v : BV μ Ω := BV.ofFunction v₀ hv₀_mem
  have hv_ae : (v : E → ℝ) =ᵐ[μ.restrict Ω] v₀ := BV.coeFn_ofFunction v₀ hv₀_mem
  have hlim' : Tendsto (fun j ↦ ∫⁻ x in Ω, ‖(u (φ j) : E → ℝ) x - (v : E → ℝ) x‖ₑ ∂μ)
      atTop (𝓝 0) := by
    refine hlim.congr fun j ↦ lintegral_congr_ae ?_
    filter_upwards [hv_ae] with x hx
    rw [hx]
  have hL1 : Tendsto (fun j ↦ (u (φ j)).toL1) atTop (𝓝 v.toL1) := by
    rw [tendsto_iff_edist_tendsto_0]
    refine hlim'.congr fun j ↦ ?_
    rw [L1.edist_def]
    refine (lintegral_congr_ae (Eventually.of_forall fun x ↦ ?_)).symm
    exact eDist_eq_eNorm_sub ((u (φ j) : E → ℝ) x) ((v : E → ℝ) x)
  have hv_Icc : ∀ᵐ x ∂μ.restrict Ω, (v : E → ℝ) x ∈ Icc a b :=
    ae_mem_closed_of_tendsto_setLIntegral
      (fun j ↦ (u (φ j)).integrableOn.aestronglyMeasurable)
      v.integrableOn.aestronglyMeasurable hlim' isClosed_Icc fun j ↦ hu_mem (φ j)
  refine ⟨v, ?_, hv_Icc, φ, hφ, hL1⟩
  rwa [BV.totalVariationOn_ofFunction]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [μ.IsAddHaarMeasure] in
private lemma tendsto_setIntegral_of_tendsto_L1 {s : Set E}
    {f : ℕ → Lp ℝ 1 (μ.restrict s)} {u : Lp ℝ 1 (μ.restrict s)}
    (hu : Tendsto f atTop (𝓝 u)) :
    Tendsto (fun n ↦ ∫ x in s, f n x ∂μ) atTop (𝓝 (∫ x in s, u x ∂μ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(Metric.tendsto_nhds.1 hu) ε hε] with n hn
  rw [Real.dist_eq, ← integral_sub (L1.integrable_coeFn (f n)) (L1.integrable_coeFn u),
    ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm (fun x ↦ f n x - u x)).trans_lt ?_
  have hsub : ∫ x in s, ‖f n x - u x‖ ∂μ = ‖f n - u‖ := by
    rw [L1.norm_eq_integral_norm (f n - u)]
    exact integral_congr_ae ((Lp.coeFn_sub (f n) u).mono fun x hx ↦ congrArg norm hx.symm)
  rw [hsub]
  simpa only [dist_eq_norm] using hn

/-- **Compactness in `L¹(Ω)` of BV sublevel sets for relaxed densities**
`{f ∈ L¹(Ω) : a ≤ f ≤ b a.e., ∫_Ω f ≤ c, |Df|(Ω) ≤ B}`. -/
theorem isCompact_bv_Icc_totalVariationOn_le (hΩ_fin : μ Ω < ∞) (a b c : ℝ) (B : ℝ≥0) :
    IsCompact {f : Lp ℝ 1 (μ.restrict Ω) |
      (∀ᵐ x ∂μ.restrict Ω, f x ∈ Icc a b) ∧
      ∫ x in Ω, f x ∂μ ≤ c ∧
      totalVariationOn μ Ω f ≤ B} := by
  refine isCompact_iff_isSeqCompact.2 fun f hf ↦ ?_
  by_cases hab : a ≤ b
  · have hmem (n : ℕ) : MemBV μ Ω (f n) :=
      memBV_iff.2 ⟨L1.integrable_coeFn (f n), (hf n).2.2.trans_lt ENNReal.coe_lt_top⟩
    let u : ℕ → BV μ Ω := fun n ↦ BV.ofFunction (f n) (hmem n)
    have hu_ae (n : ℕ) : (u n : E → ℝ) =ᵐ[μ.restrict Ω] f n := BV.coeFn_ofFunction _ _
    have hu_Icc (n : ℕ) : ∀ᵐ x ∂μ.restrict Ω, (u n : E → ℝ) x ∈ Icc a b := by
      filter_upwards [hu_ae n, (hf n).1] with x hx1 hx2; rwa [hx1]
    have hu_var (n : ℕ) : totalVariationOn μ Ω (u n) ≤ B := by
      rw [BV.totalVariationOn_ofFunction]; exact (hf n).2.2
    obtain ⟨v, hv_var, hv_Icc, φ, hφ, hlim⟩ :=
      exists_subseq_tendsto_L1_of_bv_norm_le hΩ_fin hu_Icc hu_var
    have hL1_eq (n : ℕ) : (u n).toL1 = f n := Lp.ext (hu_ae n)
    have hlim_f : Tendsto (fun j ↦ f (φ j)) atTop (𝓝 v.toL1) := by
      simpa only [hL1_eq] using hlim
    have hint_lim : Tendsto (fun j ↦ ∫ x in Ω, f (φ j) x ∂μ) atTop
        (𝓝 (∫ x in Ω, (v.toL1 : E → ℝ) x ∂μ)) :=
      tendsto_setIntegral_of_tendsto_L1 hlim_f
    have hv_int_le : ∫ x in Ω, (v.toL1 : E → ℝ) x ∂μ ≤ c :=
      le_of_tendsto hint_lim (Eventually.of_forall fun j ↦ (hf (φ j)).2.1)
    exact ⟨v.toL1, ⟨hv_Icc, hv_int_le, hv_var⟩, φ, hφ, hlim_f⟩
  · by_cases hμ0 : μ.restrict Ω = 0
    · have hzero (g : Lp ℝ 1 (μ.restrict Ω)) : g = 0 :=
        Lp.ext (ae_iff.2 (le_antisymm ((measure_mono (subset_univ _)).trans_eq
          (by rw [hμ0]; rfl)) zero_le))
      refine ⟨f 0, hf 0, id, strictMono_id, ?_⟩
      simpa only [Function.comp_def, hzero (f _), hzero (f 0)] using
        tendsto_const_nhds (x := (0 : Lp ℝ 1 (μ.restrict Ω)))
    · have : (ae (μ.restrict Ω)).NeBot := ae_neBot.mpr hμ0
      obtain ⟨x, hx⟩ := (hf 0).1.exists
      exact absurd (hx.1.trans hx.2) hab

/-- **Compactness in `L¹(Ω)` of BV sublevel sets for binary densities**
`{f ∈ L¹(Ω) : f ∈ {0, 1} a.e., ∫_Ω f ≤ c, |Df|(Ω) ≤ B}`. -/
theorem isCompact_bv_binary_totalVariationOn_le (hΩ_fin : μ Ω < ∞) (c : ℝ) (B : ℝ≥0) :
    IsCompact {f : Lp ℝ 1 (μ.restrict Ω) |
      (∀ᵐ x ∂μ.restrict Ω, f x = 0 ∨ f x = 1) ∧
      ∫ x in Ω, f x ∂μ ≤ c ∧
      totalVariationOn μ Ω f ≤ B} := by
  have hsub : {f : Lp ℝ 1 (μ.restrict Ω) |
      (∀ᵐ x ∂μ.restrict Ω, f x = 0 ∨ f x = 1) ∧
      ∫ x in Ω, f x ∂μ ≤ c ∧ totalVariationOn μ Ω f ≤ B} ⊆
    {f : Lp ℝ 1 (μ.restrict Ω) |
      (∀ᵐ x ∂μ.restrict Ω, f x ∈ Icc (0 : ℝ) 1) ∧
      ∫ x in Ω, f x ∂μ ≤ c ∧ totalVariationOn μ Ω f ≤ B} := fun f hf ↦
    ⟨hf.1.mono fun x hx ↦ hx.elim (fun h ↦ by simp [h]) (fun h ↦ by simp [h]), hf.2⟩
  refine (isCompact_bv_Icc_totalVariationOn_le hΩ_fin 0 1 c B).of_isClosed_subset ?_ hsub
  rw [← isSeqClosed_iff_isClosed]
  intro f u hf hu
  have hu_ae : ∀ᵐ x ∂μ.restrict Ω, (u : E → ℝ) x = 0 ∨ (u : E → ℝ) x = 1 := by
    refine ae_mem_closed_of_tendsto_setLIntegral
      (fun n ↦ (L1.integrable_coeFn (f n)).aestronglyMeasurable)
      (L1.integrable_coeFn u).aestronglyMeasurable ?_
      (isClosed_singleton.union isClosed_singleton) fun n ↦ (hf n).1
    rw [tendsto_iff_edist_tendsto_0] at hu
    refine hu.congr fun n ↦ ?_
    rw [L1.edist_def]
    exact lintegral_congr_ae (Eventually.of_forall fun x ↦ eDist_eq_eNorm_sub (f n x) (u x))
  have hint_lim : Tendsto (fun n ↦ ∫ x in Ω, f n x ∂μ) atTop (𝓝 (∫ x in Ω, u x ∂μ)) :=
    tendsto_setIntegral_of_tendsto_L1 hu
  exact ⟨hu_ae, le_of_tendsto hint_lim (Eventually.of_forall fun n ↦ (hf n).2.1),
    totalVariationOn_le_of_tendsto_L1 hu (Frequently.of_forall fun n ↦ (hf n).2.2)⟩

/-! ### Non-vacuity and sharpness witnesses -/

/-- Positive and negative witnesses on the open unit interval `(0, 1) ⊆ ℝ`: the constant-`0`
indicator lies in the compact binary BV sublevel set for `B = 0`, whereas the binary sublevel set
at `c = 1/2` excludes the constant function `1`. -/
theorem exists_isCompact_bv_Icc_witnesses :
    let Ω : Opens ℝ := ⟨Ioo 0 1, isOpen_Ioo⟩
    IsCompact {f : Lp ℝ 1 (volume.restrict Ω) |
      (∀ᵐ x ∂volume.restrict Ω, f x = 0 ∨ f x = 1) ∧
      ∫ x in Ω, f x ≤ (1 : ℝ) ∧ totalVariationOn volume Ω f ≤ (0 : ℝ≥0)} ∧
    (0 : Lp ℝ 1 (volume.restrict Ω)) ∈ {f : Lp ℝ 1 (volume.restrict Ω) |
      (∀ᵐ x ∂volume.restrict Ω, f x = 0 ∨ f x = 1) ∧
      ∫ x in Ω, f x ≤ (1 : ℝ) ∧ totalVariationOn volume Ω f ≤ (0 : ℝ≥0)} ∧
    ∃ c₁ : Lp ℝ 1 (volume.restrict Ω), (∀ᵐ x ∂volume.restrict Ω, c₁ x = 1) ∧
      c₁ ∉ {f : Lp ℝ 1 (volume.restrict Ω) |
        (∀ᵐ x ∂volume.restrict Ω, f x = 0 ∨ f x = 1) ∧
        ∫ x in Ω, f x ≤ (1 / 2 : ℝ) ∧ totalVariationOn volume Ω f ≤ (0 : ℝ≥0)} := by
  intro Ω
  have hΩ_fin : volume (Ω : Set ℝ) < ∞ := by simp [Ω]
  have hfin : IsFiniteMeasure (volume.restrict (Ω : Set ℝ)) := ⟨by simp [Ω]⟩
  refine ⟨isCompact_bv_binary_totalVariationOn_le hΩ_fin 1 0, ⟨?_, ?_, ?_⟩,
    ⟨Lp.const 1 (volume.restrict (Ω : Set ℝ)) (1 : ℝ),
      Lp.coeFn_const 1 (volume.restrict (Ω : Set ℝ)) (1 : ℝ), fun hmem ↦ ?_⟩⟩
  · filter_upwards [Lp.coeFn_zero ℝ 1 (volume.restrict (Ω : Set ℝ))] with x hx
    left; exact hx
  · have h0 : ∫ x in (Ω : Set ℝ), (0 : Lp ℝ 1 (volume.restrict (Ω : Set ℝ))) x = 0 := by
      refine (integral_congr_ae (Lp.coeFn_zero ℝ 1 (volume.restrict (Ω : Set ℝ)))).trans ?_
      simp
    linarith
  · rw [totalVariationOn_congr_ae (Lp.coeFn_zero ℝ 1 (volume.restrict (Ω : Set ℝ))),
      totalVariationOn_zero]
    exact zero_le
  · have h1 : ∫ x in (Ω : Set ℝ),
        (Lp.const 1 (volume.restrict (Ω : Set ℝ)) (1 : ℝ)) x = 1 := by
      refine (integral_congr_ae (Lp.coeFn_const 1 (volume.restrict (Ω : Set ℝ)) (1 : ℝ))).trans ?_
      simp [Ω]
    linarith [hmem.2.1]

end MeasureTheory
