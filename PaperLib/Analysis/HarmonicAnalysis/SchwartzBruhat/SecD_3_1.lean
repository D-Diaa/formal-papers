/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_3_1.Completeness
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_3_1.LpEmbedding
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_3_1.LpStripBounds
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_3_1.Space
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_3_1.StripCauchy

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Topology.Order.Monotone

/-!
# Schwartz-Bergman Spaces on Vertical Strips

This module assembles the theory of Schwartz-Bergman spaces `Complex.SchwartzBergmanSpace I` on
open vertical strips `Complex.verticalStripSet I = {s : ℂ | s.re ∈ I}`:

1. **Higher-derivative stability on strictly contained vertical substrips**: if `ϕ` is holomorphic
   on `verticalStripSet I` and `s ↦ s ^ N * ϕ s` is bounded on `verticalStripSet J` for every
   strictly contained nonempty bounded open interval `J` with `closure J ⊆ I`, then every iterated
   complex derivative `iteratedDeriv k ϕ` satisfies the same condition.
2. **Closed-range `L^p` and vertical-slice Schwartz embeddings**: for any open interval `I ⊆ ℝ`,
   any bracketing sequence `a : ℕ → ℝ` in `I`, and any `1 ≤ p < ∞`, the continuous linear map
   `lpEmbed I p hp_top ha.mem : SchwartzBergmanSpace I →L[ℂ] (ℕ × ℕ → Lp ℂ p volume)` is a uniform
   embedding with closed (and sequentially closed) range, inducing a topological `ℂ`-linear
   equivalence onto its closed range. The same holds for the countable and all-lines vertical-slice
   Schwartz embeddings into `ℕ → 𝓢(ℝ, ℂ)` and `I → 𝓢(ℝ, ℂ)`.
3. **Separable Fréchet structure and topology independence**: for every open interval `I ⊆ ℝ`,
   `SchwartzBergmanSpace I` is a separable, second-countable, completely metrizable `ℂ`-Fréchet
   space whose topology is independent of both the choice of bracketing sequence `a` and the
   exponent `1 ≤ p < ∞`, and agrees with componentwise `L^p` and Schwartz convergence along
   vertical lines.
4. **Nested-strip restriction and analytic continuation uniqueness**: continuous linear restriction
   maps `restrictCLM` for `S₁ ⊆ S₂`, injective whenever `S₁` is nonempty open and `S₂` is open and
   preconnected.
5. **Half-plane and bounded-interval specializations and non-vacuity**: positive rational
   bracketing sequences on `(0, ∞)`, explicit Gaussian non-vacuity witnesses on `(0, ∞)` and
   `(-1, 1)`, and a negative witness showing the constant function `1` fails uniform strip decay.

## Main declarations

* `Complex.bdd_pow_mul_iteratedDeriv_of_openInterval`,
  `Complex.bdd_pow_mul_iteratedDeriv_of_bdd_openInterval`: derivative stability on strictly
  contained open intervals inside open (and bounded open) strips.
* `Complex.exists_pos_rational_bracketingSeq`: positive rational bracketing sequence for any
  nonempty open subset of `(0, ∞)`.
* `Complex.isPreconnected_verticalStripSet`: preconnectedness of vertical strips over preconnected
  real sets.
* `Complex.CompactSubinterval.mono`, `Complex.SchwartzBergmanSpace.restrictCLM`,
  `Complex.SchwartzBergmanSpace.restrictCLM_injective`: continuous linear restriction between
  nested strips and identity-theorem injectivity.
* `Complex.SchwartzBergmanSpace.isClosed_range_lpEmbed`,
  `Complex.SchwartzBergmanSpace.isSeqClosed_range_lpEmbed`,
  `Complex.SchwartzBergmanSpace.exists_limit_of_tendsto_lpEmbed`,
  `Complex.SchwartzBergmanSpace.isClosed_lpEmbed_range`,
  `Complex.SchwartzBergmanSpace.lpEmbedRangeEquiv`: closed range and topological isomorphism of the
  product `L^p` embedding `A_{a_•}`.
* `Complex.SchwartzBergmanSpace.isClosed_range_seqVerticalSliceCLM`,
  `Complex.SchwartzBergmanSpace.isClosed_range_allLinesVerticalSliceCLM`,
  `Complex.SchwartzBergmanSpace.tendsto_iff_seqVerticalSlice_schwartz`: closed range and
  convergence characterization for vertical-slice Schwartz embeddings.
* `Complex.SchwartzBergmanSpace.isFrechetSpace_Ioi_zero`,
  `Complex.SchwartzBergmanSpace.separableSpace_Ioi_zero`,
  `Complex.SchwartzBergmanSpace.isClosed_range_lpEmbed_Ioi_zero`,
  `Complex.SchwartzBergmanSpace.nonvacuity_Ioi_zero`,
  `Complex.SchwartzBergmanSpace.nonvacuity_Ioo`,
  `Complex.SchwartzBergmanSpace.not_isUniformlySchwartzOnStrip_const_one`: half-plane and
  bounded-interval specializations and concrete non-vacuity/sharpness witnesses.

All declarations in this module and its submodules are proved under standard Lean axioms.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Real SchwartzMap

namespace Complex

/-! ### Higher-derivative stability on strictly contained open intervals -/

private lemma subset_Icc_sInf_sSup_of_bdd {J : Set ℝ} (hJ_ne : J.Nonempty)
    (hJ_ord : J.OrdConnected) (hJ_bdd : Bornology.IsBounded J) :
    J ⊆ Icc (sInf J) (sSup J) ∧ Icc (sInf J) (sSup J) ⊆ closure J := by
  have hbelow : BddBelow J := hJ_bdd.bddBelow
  have habove : BddAbove J := hJ_bdd.bddAbove
  refine ⟨fun x hx ↦ ⟨csInf_le hbelow hx, le_csSup habove hx⟩, fun x hx ↦ ?_⟩
  rcases eq_or_lt_of_le hx.1 with rfl | hlt_lo
  · exact csInf_mem_closure hJ_ne hbelow
  · rcases eq_or_lt_of_le hx.2 with rfl | hlt_hi
    · exact csSup_mem_closure hJ_ne habove
    · obtain ⟨a, haJ, hax⟩ := exists_lt_of_csInf_lt hJ_ne hlt_lo
      obtain ⟨b, hbJ, hxb⟩ := exists_lt_of_lt_csSup hJ_ne hlt_hi
      exact subset_closure (hJ_ord.out haJ hbJ ⟨hax.le, hxb.le⟩)

/-- **Higher-derivative stability on strictly contained bounded open intervals**: if `I ⊆ ℝ` is
open, `ϕ` is holomorphic on `verticalStripSet I`, and `s ↦ s ^ N * ϕ s` is bounded on
`verticalStripSet J` for every nonempty bounded open interval `J` with `closure J ⊆ I`, then for
every `k : ℕ`, `s ↦ s ^ N * iteratedDeriv k ϕ s` satisfies the same condition. -/
theorem bdd_pow_mul_iteratedDeriv_of_openInterval {I : Set ℝ} (hI : IsOpen I) (N : ℕ)
    {ϕ : ℂ → ℂ} (hϕ : DifferentiableOn ℂ ϕ (verticalStripSet I))
    (hbdd : ∀ J : Set ℝ, IsOpen J → J.Nonempty → J.OrdConnected → Bornology.IsBounded J →
      closure J ⊆ I → ∃ M : ℝ, ∀ s ∈ verticalStripSet J, ‖s ^ N * ϕ s‖ ≤ M)
    (k : ℕ) {J : Set ℝ} (hJ_ne : J.Nonempty) (hJ_ord : J.OrdConnected)
    (hJ_bdd : Bornology.IsBounded J) (hJ_cl : closure J ⊆ I) :
    ∃ M : ℝ, ∀ s ∈ verticalStripSet J, ‖s ^ N * iteratedDeriv k ϕ s‖ ≤ M := by
  have hbdd_Icc : ∀ c d : ℝ, Icc c d ⊆ I →
      ∃ M : ℝ, ∀ s ∈ verticalStripSet (Icc c d), ‖s ^ N * ϕ s‖ ≤ M := by
    intro c d hsub
    by_cases hcd : c ≤ d
    · obtain ⟨δ, hδ_pos, hδ_sub⟩ := isCompact_Icc.exists_thickening_subset_open hI hsub
      set ε : ℝ := δ / 2 with hε_eq
      have hε_pos : 0 < ε := half_pos hδ_pos
      have hlt : c - ε < d + ε := by linarith
      have hexp : Icc (c - ε) (d + ε) ⊆ I := by
        intro x hx
        apply hδ_sub
        rw [Metric.mem_thickening_iff]
        by_cases hx1 : x < c
        · refine ⟨c, left_mem_Icc.mpr hcd, ?_⟩
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hx1)]
          linarith [hx.1, hε_eq]
        · by_cases hx2 : d < x
          · refine ⟨d, right_mem_Icc.mpr hcd, ?_⟩
            rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx2)]
            linarith [hx.2, hε_eq]
          · exact ⟨x, ⟨not_lt.mp hx1, not_lt.mp hx2⟩, by simp [hδ_pos]⟩
      have hcl' : closure (Ioo (c - ε) (d + ε)) ⊆ I := by
        rw [closure_Ioo hlt.ne]
        exact hexp
      obtain ⟨M, hM⟩ := hbdd (Ioo (c - ε) (d + ε)) isOpen_Ioo (nonempty_Ioo.mpr hlt)
        ordConnected_Ioo (Metric.isBounded_Ioo (c - ε) (d + ε)) hcl'
      exact ⟨M, fun s hs ↦ hM s ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
    · exact ⟨0, fun s hs ↦ absurd (hs.1.trans hs.2) hcd⟩
  obtain ⟨hJ_sub, hIcc_cl⟩ := subset_Icc_sInf_sSup_of_bdd hJ_ne hJ_ord hJ_bdd
  obtain ⟨M, hM⟩ := bdd_pow_mul_iteratedDeriv_of_bdd_pow_mul hI N hϕ hbdd_Icc k
    (hIcc_cl.trans hJ_cl)
  exact ⟨M, fun s hs ↦ hM s (verticalStripSet_mono hJ_sub hs)⟩

/-- **Bounded-open-interval derivative stability**: if `I ⊆ ℝ` is a bounded open set, `ϕ` is
holomorphic on `verticalStripSet I`, and `s ↦ s ^ N * ϕ s` is bounded on `verticalStripSet J` for
every nonempty open interval `J` with `closure J ⊆ I`, then for every `k : ℕ`,
`s ↦ s ^ N * iteratedDeriv k ϕ s` satisfies the same condition. -/
theorem bdd_pow_mul_iteratedDeriv_of_bdd_openInterval {I : Set ℝ} (hI : IsOpen I)
    (hI_bdd : Bornology.IsBounded I) (N : ℕ) {ϕ : ℂ → ℂ}
    (hϕ : DifferentiableOn ℂ ϕ (verticalStripSet I))
    (hbdd : ∀ J : Set ℝ, IsOpen J → J.Nonempty → J.OrdConnected → closure J ⊆ I →
      ∃ M : ℝ, ∀ s ∈ verticalStripSet J, ‖s ^ N * ϕ s‖ ≤ M)
    (k : ℕ) {J : Set ℝ} (hJ_ne : J.Nonempty) (hJ_ord : J.OrdConnected)
    (hJ_cl : closure J ⊆ I) :
    ∃ M : ℝ, ∀ s ∈ verticalStripSet J, ‖s ^ N * iteratedDeriv k ϕ s‖ ≤ M :=
  bdd_pow_mul_iteratedDeriv_of_openInterval hI N hϕ
    (fun J' hJ'_open hJ'_ne hJ'_ord _ hJ'_cl ↦ hbdd J' hJ'_open hJ'_ne hJ'_ord hJ'_cl)
    k hJ_ne hJ_ord (hI_bdd.subset (subset_closure.trans hJ_cl)) hJ_cl

/-! ### Positive rational bracketing sequences and connectedness of vertical strips -/

/-- Every nonempty open subset `S ⊆ (0, ∞)` admits a bracketing sequence consisting of positive
rational numbers. -/
theorem exists_pos_rational_bracketingSeq {S : Set ℝ} (hS : IsOpen S) (hne : S.Nonempty)
    (hpos : S ⊆ Ioi (0 : ℝ)) :
    ∃ a : ℕ → ℝ, IsBracketingSeq S a ∧ ∀ m, ∃ q : ℚ, 0 < q ∧ a m = q := by
  obtain ⟨a, ha, hrat⟩ := exists_rational_bracketingSeq hS hne
  refine ⟨a, ha, fun m ↦ ?_⟩
  obtain ⟨q, hq⟩ := hrat m
  have hpos_m : 0 < a m := hpos (ha.mem m)
  rw [hq] at hpos_m
  exact ⟨q, Rat.cast_pos.mp hpos_m, hq⟩

/-- The vertical strip over a preconnected subset of `ℝ` is preconnected in `ℂ`. -/
theorem isPreconnected_verticalStripSet {S : Set ℝ} (hS : IsPreconnected S) :
    IsPreconnected (verticalStripSet S) := by
  have heq : verticalStripSet S = Complex.equivRealProdCLM.symm '' (S ×ˢ (Set.univ : Set ℝ)) := by
    ext s
    constructor
    · intro hs
      refine ⟨(s.re, s.im), ⟨hs, trivial⟩, ?_⟩
      exact Complex.equivRealProdCLM.symm_apply_apply s
    · rintro ⟨⟨x, y⟩, ⟨hx, _⟩, rfl⟩
      simpa [mem_verticalStripSet_iff] using hx
  rw [heq]
  exact (hS.prod isPreconnected_univ).image _ Complex.equivRealProdCLM.symm.continuous.continuousOn

/-! ### Restriction maps between nested strips -/

namespace CompactSubinterval

/-- View a compact subinterval of `S₁` as a compact subinterval of any superset `S₂ ⊇ S₁`. -/
def mono {S₁ S₂ : Set ℝ} (hsub : S₁ ⊆ S₂) (J : CompactSubinterval S₁) :
    CompactSubinterval S₂ where
  lower := J.lower
  upper := J.upper
  le := J.le
  subset := J.subset.trans hsub

@[simp, grind =]
theorem mono_lower {S₁ S₂ : Set ℝ} (hsub : S₁ ⊆ S₂) (J : CompactSubinterval S₁) :
    (J.mono hsub).lower = J.lower := rfl

@[simp, grind =]
theorem mono_upper {S₁ S₂ : Set ℝ} (hsub : S₁ ⊆ S₂) (J : CompactSubinterval S₁) :
    (J.mono hsub).upper = J.upper := rfl

end CompactSubinterval

namespace SchwartzBergmanSpace

/-- Continuous `ℂ`-linear restriction map `SchwartzBergmanSpace S₂ →L[ℂ] SchwartzBergmanSpace S₁`
for nested subsets `S₁ ⊆ S₂` of `ℝ`. -/
def restrictCLM {S₁ S₂ : Set ℝ} (hsub : S₁ ⊆ S₂) :
    SchwartzBergmanSpace S₂ →L[ℂ] SchwartzBergmanSpace S₁ :=
  let L : SchwartzBergmanSpace S₂ →ₗ[ℂ] SchwartzBergmanSpace S₁ :=
    { toFun := fun ϕ ↦
        mkOfDifferentiableOn ϕ
          (ϕ.differentiableOn.mono (verticalStripSet_mono hsub))
          (fun _ _ hcd hIcc N ↦ ϕ.decay hcd (hIcc.trans hsub) N)
      map_add' := fun ϕ ψ ↦ ext_on_strip fun z hz ↦ by
        simp only [mkOfDifferentiableOn_apply_of_mem _ _ hz, add_apply]
      map_smul' := fun c ϕ ↦ ext_on_strip fun z hz ↦ by
        simp only [mkOfDifferentiableOn_apply_of_mem _ _ hz, RingHom.id_apply, smul_apply] }
  { toLinearMap := L
    cont := by
      refine WithSeminorms.continuous_of_isBounded (withSeminorms_stripSupSeminorm S₂)
        (withSeminorms_stripSupSeminorm S₁) L ?_
      rintro ⟨J, N⟩
      refine ⟨{(J.mono hsub, N)}, 1, Seminorm.le_def.mpr fun ϕ ↦ ?_⟩
      simp only [Seminorm.comp_apply, one_smul, Finset.sup_singleton]
      refine stripSupSeminorm_le (L ϕ) J N fun s hs ↦ ?_
      have hs₁ : s ∈ verticalStripSet S₁ := verticalStripSet_mono J.subset hs
      change ‖s ^ N * mkOfDifferentiableOn ϕ
        (ϕ.differentiableOn.mono (verticalStripSet_mono hsub))
        (fun _ _ hcd hIcc N ↦ ϕ.decay hcd (hIcc.trans hsub) N) s‖ ≤ _
      rw [mkOfDifferentiableOn_apply_of_mem
        (ϕ.differentiableOn.mono (verticalStripSet_mono hsub))
        (fun _ _ hcd hIcc N ↦ ϕ.decay hcd (hIcc.trans hsub) N) hs₁]
      exact norm_pow_mul_le_stripSupSeminorm ϕ (J.mono hsub) N hs }

@[simp, grind =]
theorem restrictCLM_apply_of_mem {S₁ S₂ : Set ℝ} (hsub : S₁ ⊆ S₂)
    (ϕ : SchwartzBergmanSpace S₂) {z : ℂ} (hz : z ∈ verticalStripSet S₁) :
    restrictCLM hsub ϕ z = ϕ z :=
  mkOfDifferentiableOn_apply_of_mem
    (ϕ.differentiableOn.mono (verticalStripSet_mono hsub))
    (fun _ _ hcd hIcc N ↦ ϕ.decay hcd (hIcc.trans hsub) N) hz

@[simp, grind =]
theorem restrictCLM_id (S : Set ℝ) :
    restrictCLM (subset_refl S) = ContinuousLinearMap.id ℂ (SchwartzBergmanSpace S) := by
  ext ϕ z
  by_cases hz : z.re ∈ S
  · exact restrictCLM_apply_of_mem (subset_refl S) ϕ hz
  · rw [(restrictCLM (subset_refl S) ϕ).map_zero_of_notMem hz,
      ContinuousLinearMap.id_apply, ϕ.map_zero_of_notMem hz]

/-- Composition of restriction maps on nested strips `S₁ ⊆ S₂ ⊆ S₃`. -/
theorem restrictCLM_comp {S₁ S₂ S₃ : Set ℝ} (h₁₂ : S₁ ⊆ S₂) (h₂₃ : S₂ ⊆ S₃) :
    (restrictCLM h₁₂).comp (restrictCLM h₂₃) = restrictCLM (h₁₂.trans h₂₃) := by
  ext ϕ z
  by_cases hz : z.re ∈ S₁
  · simp only [ContinuousLinearMap.comp_apply, restrictCLM_apply_of_mem h₁₂ _ hz,
      restrictCLM_apply_of_mem h₂₃ _ (h₁₂ hz), restrictCLM_apply_of_mem (h₁₂.trans h₂₃) _ hz]
  · rw [ContinuousLinearMap.comp_apply,
      (restrictCLM h₁₂ (restrictCLM h₂₃ ϕ)).map_zero_of_notMem hz,
      (restrictCLM (h₁₂.trans h₂₃) ϕ).map_zero_of_notMem hz]

@[simp]
theorem restrictCLM_apply_of_notMem {S₁ S₂ : Set ℝ} (hsub : S₁ ⊆ S₂)
    (ϕ : SchwartzBergmanSpace S₂) {z : ℂ} (hz : z.re ∉ S₁) :
    restrictCLM hsub ϕ z = 0 :=
  (restrictCLM hsub ϕ).map_zero_of_notMem hz

/-- **Analytic continuation uniqueness on connected vertical strips**: if `S₁ ⊆ S₂` is nonempty
and open and `S₂` is open and preconnected, then `restrictCLM` is injective. -/
theorem restrictCLM_injective {S₁ S₂ : Set ℝ} (hS₁ : IsOpen S₁) (hS₁_ne : S₁.Nonempty)
    (hS₂ : IsOpen S₂) (hS₂_conn : IsPreconnected S₂) (hsub : S₁ ⊆ S₂) :
    Function.Injective (restrictCLM hsub) := by
  intro ϕ ψ hEq
  obtain ⟨x₀, hx₀⟩ := hS₁_ne
  set z₀ : ℂ := (x₀ : ℂ)
  have hz₀₁ : z₀ ∈ verticalStripSet S₁ := by simpa [z₀] using hx₀
  have hz₀₂ : z₀ ∈ verticalStripSet S₂ := verticalStripSet_mono hsub hz₀₁
  have hϕ_ana : AnalyticOnNhd ℂ ϕ (verticalStripSet S₂) :=
    ϕ.differentiableOn.analyticOnNhd (isOpen_verticalStripSet hS₂)
  have hψ_ana : AnalyticOnNhd ℂ ψ (verticalStripSet S₂) :=
    ψ.differentiableOn.analyticOnNhd (isOpen_verticalStripSet hS₂)
  have hev : (ϕ : ℂ → ℂ) =ᶠ[𝓝 z₀] (ψ : ℂ → ℂ) := by
    filter_upwards [(isOpen_verticalStripSet hS₁).mem_nhds hz₀₁] with z hz
    have hpt := congrArg (fun f : SchwartzBergmanSpace S₁ ↦ f z) hEq
    simpa only [restrictCLM_apply_of_mem hsub _ hz] using hpt
  exact ext_on_strip (hϕ_ana.eqOn_of_preconnected_of_eventuallyEq hψ_ana
    (isPreconnected_verticalStripSet hS₂_conn) hz₀₂ hev)

/-! ### Closed range and topological isomorphism of `L^p` and Schwartz embeddings -/

/-- For any open interval `I ⊆ ℝ`, any bracketing sequence `a`, and any `1 ≤ p < ∞`, the range of
the product `L^p` embedding `lpEmbed I p hp_top ha.mem` is closed in
`ℕ × ℕ → Lp ℂ p (volume : Measure ℝ)`. -/
theorem isClosed_range_lpEmbed {I : Set ℝ} (hI : IsOpen I) (hord : I.OrdConnected)
    {a : ℕ → ℝ} (ha : IsBracketingSeq I a) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    IsClosed (Set.range (lpEmbed I p hp_top ha.mem)) := by
  have : CompleteSpace (SchwartzBergmanSpace I) := completeSpace hI
  exact (isUniformInducing_lpEmbed hI hord ha hp_top).isComplete_range.isClosed

/-- For any open interval `I ⊆ ℝ`, any bracketing sequence `a`, and any `1 ≤ p < ∞`, the range of
`lpEmbed I p hp_top ha.mem` is sequentially closed in `ℕ × ℕ → Lp ℂ p (volume : Measure ℝ)`. -/
theorem isSeqClosed_range_lpEmbed {I : Set ℝ} (hI : IsOpen I) (hord : I.OrdConnected)
    {a : ℕ → ℝ} (ha : IsBracketingSeq I a) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    IsSeqClosed (Set.range (lpEmbed I p hp_top ha.mem)) :=
  (isClosed_range_lpEmbed hI hord ha hp_top).isSeqClosed

/-- If the `lpEmbed` images of a filter in `SchwartzBergmanSpace I` converge in
`ℕ × ℕ → Lp ℂ p (volume : Measure ℝ)`, then the limit lies in the range of `lpEmbed` and the
filter converges to the unique preimage in `SchwartzBergmanSpace I`. -/
theorem exists_limit_of_tendsto_lpEmbed {I : Set ℝ} (hI : IsOpen I) (hord : I.OrdConnected)
    {a : ℕ → ℝ} (ha : IsBracketingSeq I a) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {ι : Type*} {f : ι → SchwartzBergmanSpace I} {l : Filter ι} [l.NeBot]
    {g : ℕ × ℕ → Lp ℂ p (volume : Measure ℝ)}
    (hg : Tendsto (fun i ↦ lpEmbed I p hp_top ha.mem (f i)) l (𝓝 g)) :
    ∃ ψ : SchwartzBergmanSpace I,
      lpEmbed I p hp_top ha.mem ψ = g ∧ Tendsto f l (𝓝 ψ) := by
  have hg_mem : g ∈ Set.range (lpEmbed I p hp_top ha.mem) :=
    (isClosed_range_lpEmbed hI hord ha hp_top).mem_of_tendsto hg
      (Filter.Eventually.of_forall fun i ↦ Set.mem_range_self (f i))
  obtain ⟨ψ, hψ⟩ := hg_mem
  refine ⟨ψ, hψ, ?_⟩
  rw [(isInducing_lpEmbed hI hord ha hp_top).tendsto_nhds_iff]
  exact hψ.symm ▸ hg

/-- As a `ℂ`-submodule of `ℕ × ℕ → Lp ℂ p (volume : Measure ℝ)`, the range of
`lpEmbed I p hp_top ha.mem` is closed. -/
theorem isClosed_lpEmbed_range {I : Set ℝ} (hI : IsOpen I) (hord : I.OrdConnected)
    {a : ℕ → ℝ} (ha : IsBracketingSeq I a) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    IsClosed (LinearMap.range (lpEmbed I p hp_top ha.mem).toLinearMap :
      Set (ℕ × ℕ → Lp ℂ p (volume : Measure ℝ))) :=
  isClosed_range_lpEmbed hI hord ha hp_top

/-- Topological `ℂ`-linear equivalence between `SchwartzBergmanSpace I` and the closed range of
`lpEmbed I p hp_top ha.mem` inside `ℕ × ℕ → Lp ℂ p (volume : Measure ℝ)`. -/
def lpEmbedRangeEquiv {I : Set ℝ} (hI : IsOpen I) (hord : I.OrdConnected)
    {a : ℕ → ℝ} (ha : IsBracketingSeq I a) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    SchwartzBergmanSpace I ≃L[ℂ] LinearMap.range (lpEmbed I p hp_top ha.mem).toLinearMap :=
  let f := lpEmbed I p hp_top ha.mem
  let e : SchwartzBergmanSpace I ≃ₗ[ℂ] LinearMap.range f.toLinearMap :=
    LinearEquiv.ofInjective f.toLinearMap (lpEmbed_injective hI hord ha hp_top)
  { toLinearEquiv := e
    continuous_toFun := f.continuous.codRestrict fun ϕ ↦ LinearMap.mem_range_self _ ϕ
    continuous_invFun := by
      refine (isInducing_lpEmbed hI hord ha hp_top).continuous_iff.mpr ?_
      have hcomp : (f ∘ e.invFun) = Subtype.val := by
        funext y
        exact congrArg Subtype.val (e.apply_symm_apply y)
      change Continuous (f ∘ e.invFun)
      rw [hcomp]
      exact continuous_subtype_val }

@[simp, grind =]
theorem lpEmbedRangeEquiv_apply {I : Set ℝ} (hI : IsOpen I) (hord : I.OrdConnected)
    {a : ℕ → ℝ} (ha : IsBracketingSeq I a) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (ϕ : SchwartzBergmanSpace I) :
    ((lpEmbedRangeEquiv hI hord ha hp_top ϕ : LinearMap.range
        (lpEmbed I p hp_top ha.mem).toLinearMap) : ℕ × ℕ → Lp ℂ p (volume : Measure ℝ)) =
      lpEmbed I p hp_top ha.mem ϕ := rfl

@[simp, grind =]
theorem lpEmbedRangeEquiv_symm_apply_lpEmbed {I : Set ℝ} (hI : IsOpen I) (hord : I.OrdConnected)
    {a : ℕ → ℝ} (ha : IsBracketingSeq I a) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (ϕ : SchwartzBergmanSpace I) :
    (lpEmbedRangeEquiv hI hord ha hp_top).symm
        ⟨lpEmbed I p hp_top ha.mem ϕ, LinearMap.mem_range_self _ ϕ⟩ = ϕ :=
  (lpEmbedRangeEquiv hI hord ha hp_top).symm_apply_apply ϕ

/-- For any open interval `I ⊆ ℝ` and bracketing sequence `a`, the range of the countable
vertical-slice Schwartz embedding `seqVerticalSliceCLM hI ha.mem` is closed in `ℕ → 𝓢(ℝ, ℂ)`. -/
theorem isClosed_range_seqVerticalSliceCLM {I : Set ℝ} (hI : IsOpen I) (hord : I.OrdConnected)
    {a : ℕ → ℝ} (ha : IsBracketingSeq I a) :
    IsClosed (Set.range (seqVerticalSliceCLM hI ha.mem)) := by
  have : CompleteSpace (SchwartzBergmanSpace I) := completeSpace hI
  exact (isUniformEmbedding_seqVerticalSliceCLM hI hord ha
    ).isUniformInducing.isComplete_range.isClosed

/-- For any open interval `I ⊆ ℝ`, the range of the all-lines vertical-slice Schwartz embedding
`allLinesVerticalSliceCLM hI` is closed in `I → 𝓢(ℝ, ℂ)`. -/
theorem isClosed_range_allLinesVerticalSliceCLM {I : Set ℝ} (hI : IsOpen I)
    (hord : I.OrdConnected) :
    IsClosed (Set.range (allLinesVerticalSliceCLM hI)) := by
  have : CompleteSpace (SchwartzBergmanSpace I) := completeSpace hI
  exact (isUniformEmbedding_allLinesVerticalSliceCLM hI hord
    ).isUniformInducing.isComplete_range.isClosed

/-- Convergence in `SchwartzBergmanSpace I` is equivalent to componentwise convergence of vertical
slices in `𝓢(ℝ, ℂ)` along any bracketing sequence `a`. -/
theorem tendsto_iff_seqVerticalSlice_schwartz {I : Set ℝ} (hI : IsOpen I) (hord : I.OrdConnected)
    {a : ℕ → ℝ} (ha : IsBracketingSeq I a)
    {ι : Type*} {f : ι → SchwartzBergmanSpace I} {l : Filter ι} {ψ : SchwartzBergmanSpace I} :
    Tendsto f l (𝓝 ψ) ↔
      ∀ m : ℕ, Tendsto (fun i ↦ verticalSliceCLM hI (ha.mem m) (f i)) l
        (𝓝 (verticalSliceCLM hI (ha.mem m) ψ)) := by
  rw [(isUniformEmbedding_seqVerticalSliceCLM hI hord ha).isEmbedding.isInducing.tendsto_nhds_iff,
    tendsto_pi_nhds]
  simp only [Function.comp_def, seqVerticalSliceCLM_apply]

/-! ### Half-plane and bounded-interval specializations and non-vacuity witnesses -/

/-- The Schwartz-Bergman space on the open right half-plane `verticalStripSet (Ioi 0)` is a
`ℂ`-Fréchet space. -/
theorem isFrechetSpace_Ioi_zero : IsFrechetSpace ℂ (SchwartzBergmanSpace (Ioi (0 : ℝ))) :=
  isFrechetSpace isOpen_Ioi

/-- The Schwartz-Bergman space on the open right half-plane `verticalStripSet (Ioi 0)` is
separable. -/
theorem separableSpace_Ioi_zero :
    TopologicalSpace.SeparableSpace (SchwartzBergmanSpace (Ioi (0 : ℝ))) :=
  separableSpace isOpen_Ioi ordConnected_Ioi

/-- On the open right half-plane `Ioi (0 : ℝ)`, the product `L^p` embedding along any bracketing
sequence `a` has closed range in `ℕ × ℕ → Lp ℂ p (volume : Measure ℝ)` for every `1 ≤ p < ∞`. -/
theorem isClosed_range_lpEmbed_Ioi_zero {a : ℕ → ℝ} (ha : IsBracketingSeq (Ioi (0 : ℝ)) a)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    IsClosed (Set.range (lpEmbed (Ioi (0 : ℝ)) p hp_top ha.mem)) :=
  isClosed_range_lpEmbed isOpen_Ioi ordConnected_Ioi ha hp_top

/-- For any bounded open interval `(a, b)`, `SchwartzBergmanSpace (Ioo a b)` is a separable
`ℂ`-Fréchet space. -/
theorem isFrechetSpace_and_separable_Ioo (a b : ℝ) :
    IsFrechetSpace ℂ (SchwartzBergmanSpace (Ioo a b)) ∧
      TopologicalSpace.SeparableSpace (SchwartzBergmanSpace (Ioo a b)) :=
  ⟨isFrechetSpace isOpen_Ioo, separableSpace isOpen_Ioo ordConnected_Ioo⟩

/-- Joint intended-domain non-vacuity witness on the open right half-plane `Ioi (0 : ℝ)` at
`p = 2`: `SchwartzBergmanSpace (Ioi 0)` is a nontrivial separable `ℂ`-Fréchet space admitting a
positive rational bracketing sequence `a` whose `L^2` product embedding has closed range and sends
the Gaussian `s ↦ exp(s^2)` to a nonzero point. -/
theorem nonvacuity_Ioi_zero :
    ∃ (a : ℕ → ℝ) (ha : IsBracketingSeq (Ioi (0 : ℝ)) a),
      (∀ m, ∃ q : ℚ, 0 < q ∧ a m = q) ∧
      IsFrechetSpace ℂ (SchwartzBergmanSpace (Ioi (0 : ℝ))) ∧
      TopologicalSpace.SeparableSpace (SchwartzBergmanSpace (Ioi (0 : ℝ))) ∧
      IsClosed (Set.range (lpEmbed (Ioi (0 : ℝ)) 2 (by norm_num) ha.mem)) ∧
      gaussian (Ioi (0 : ℝ)) ≠ 0 ∧
      lpEmbed (Ioi (0 : ℝ)) 2 (by norm_num) ha.mem (gaussian (Ioi (0 : ℝ))) ≠ 0 := by
  have hne : (Ioi (0 : ℝ)).Nonempty := ⟨1, zero_lt_one⟩
  obtain ⟨a, ha, hpos_rat⟩ := exists_pos_rational_bracketingSeq isOpen_Ioi hne Subset.rfl
  have h2_ge : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have h2_top : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  have hg_ne : gaussian (Ioi (0 : ℝ)) ≠ 0 := gaussian_ne_zero hne
  have hinj := lpEmbed_injective isOpen_Ioi ordConnected_Ioi ha h2_top
  refine ⟨a, ha, hpos_rat, isFrechetSpace_Ioi_zero, separableSpace_Ioi_zero,
    isClosed_range_lpEmbed_Ioi_zero ha h2_top, hg_ne, ?_⟩
  intro hzero
  exact hg_ne (hinj (hzero.trans (map_zero _).symm))

/-- Joint intended-domain non-vacuity witness on the bounded open interval `(-1, 1)` at `p = 2`. -/
theorem nonvacuity_Ioo :
    ∃ (a : ℕ → ℝ) (ha : IsBracketingSeq (Ioo (-1 : ℝ) 1) a),
      (∀ m, ∃ q : ℚ, a m = q) ∧
      IsFrechetSpace ℂ (SchwartzBergmanSpace (Ioo (-1 : ℝ) 1)) ∧
      TopologicalSpace.SeparableSpace (SchwartzBergmanSpace (Ioo (-1 : ℝ) 1)) ∧
      IsClosed (Set.range (lpEmbed (Ioo (-1 : ℝ) 1) 2 (by norm_num) ha.mem)) ∧
      gaussian (Ioo (-1 : ℝ) 1) ≠ 0 ∧
      lpEmbed (Ioo (-1 : ℝ) 1) 2 (by norm_num) ha.mem (gaussian (Ioo (-1 : ℝ) 1)) ≠ 0 := by
  have hne : (Ioo (-1 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩
  obtain ⟨a, ha, hrat⟩ := exists_rational_bracketingSeq isOpen_Ioo hne
  have h2_ge : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have h2_top : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  have hg_ne : gaussian (Ioo (-1 : ℝ) 1) ≠ 0 := gaussian_ne_zero hne
  have hinj := lpEmbed_injective isOpen_Ioo ordConnected_Ioo ha h2_top
  refine ⟨a, ha, hrat, isFrechetSpace isOpen_Ioo, separableSpace isOpen_Ioo ordConnected_Ioo,
    isClosed_range_lpEmbed isOpen_Ioo ordConnected_Ioo ha h2_top, hg_ne, ?_⟩
  intro hzero
  exact hg_ne (hinj (hzero.trans (map_zero _).symm))

/-- Negative witness: on any nonempty set `S ⊆ ℝ`, the constant holomorphic function `1` fails
`IsUniformlySchwartzOnStrip S`. -/
theorem not_isUniformlySchwartzOnStrip_const_one {S : Set ℝ} (hS : S.Nonempty) :
    ¬ IsUniformlySchwartzOnStrip S (fun _ : ℂ ↦ (1 : ℂ)) := by
  rintro ⟨_, hbdd⟩
  exact not_exists_bound_pow_mul_one hS fun c d hcd hsub N ↦ by
    simpa only [iteratedDeriv_zero] using hbdd hcd hsub N 0

end SchwartzBergmanSpace

end Complex
