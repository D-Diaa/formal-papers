module

public import PaperLib.Probability.EmpiricalProcess.Bracketing

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Metrizable.Basic
import TauCeti.Probability.Independence.InfinitePi

/-!
# Uniform Law of Large Numbers for Dominated Continuous Random Integrands

Shapiro's Uniform Law of Large Numbers (ULLN) for random integrands `F : E → Ξ → ℝ` on a
compact subset `K` of a pseudometric space `E` that are `P`-almost surely continuous on `K`
and `P`-almost surely dominated by a single `L¹(P)` envelope `G`:

1. **Expectation continuity (`ProbabilityTheory.continuousOn_integral_of_dominated_continuous`)**:
   `x ↦ ∫ a, F x a ∂P` is continuous on `K` by dominated convergence.
2. **Finite bracketing entropy
   (`ProbabilityTheory.bracketingNumber_image_lt_top_of_continuous_dominated`)**:
   modifying `F` on a measurable `P`-null set to restore everywhere continuity and domination on
   `K`, countable-dense pointwise suprema and infima over shrinking balls form `L¹(P)` brackets
   whose expected width tends to `0` by dominated convergence; compactness of `K` yields a finite
   `ε`-bracketing cover for every `ε > 0`.
3. **Uniform SLLN (`ProbabilityTheory.isGlivenkoCantelliAlong_of_continuous_dominated`,
   `ProbabilityTheory.ae_tendsto_iSup_empirical_sub_integral_of_continuous_dominated`)**:
   almost-sure uniform convergence of sample averages to expectations on `K` along any pairwise
   independent sequence with common law `P`, and on the canonical product space `P^{⊗ℕ}`.
4. **Witnesses (`ProbabilityTheory.exists_nontrivial_continuousUniformLaw_witness`,
   `ProbabilityTheory.exists_continuousUniformLaw_non_dominated_witness`)**:
   positive nontrivial oscillation witness on `[0, 1]` and non-dominated failure witness.

## Main declarations

* `ProbabilityTheory.integrable_of_dominated_continuous`,
  `ProbabilityTheory.continuousOn_integral_of_dominated_continuous`.
* `ProbabilityTheory.bracketingNumber_image_lt_top_of_continuous_dominated`,
  `ProbabilityTheory.isGlivenkoCantelliAlong_of_continuous_dominated`,
  `ProbabilityTheory.isGlivenkoCantelli_of_continuous_dominated`,
  `ProbabilityTheory.ae_tendsto_iSup_empirical_sub_integral_of_continuous_dominated`,
  `ProbabilityTheory.ae_tendsto_iSup_empirical_sub_integral_infinitePi_of_continuous_dominated`.
* `ProbabilityTheory.exists_nontrivial_continuousUniformLaw_witness`,
  `ProbabilityTheory.exists_continuousUniformLaw_non_dominated_witness`.

## Statement notes

None.
-/

public section
noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

section Continuity

variable {E Ξ : Type*} [PseudoMetricSpace E] [MeasurableSpace Ξ]

omit [PseudoMetricSpace E] in
/-- Pointwise `P`-integrability on `K` under `P`-a.e. domination by `G ∈ L¹(P)`. -/
theorem integrable_of_dominated_continuous {P : Measure Ξ} {K : Set E}
    {F : E → Ξ → ℝ} {G : Ξ → ℝ} (hG_int : Integrable G P)
    (hmeas : ∀ x ∈ K, AEMeasurable (fun a ↦ F x a) P)
    (hdom : ∀ᵐ a ∂P, ∀ x ∈ K, |F x a| ≤ G a) :
    ∀ x ∈ K, Integrable (fun a ↦ F x a) P := fun x hx ↦
  hG_int.mono' (hmeas x hx).aestronglyMeasurable
    (hdom.mono fun a ha ↦ by simpa only [Real.norm_eq_abs] using ha x hx)

/-- Continuity of the expectation `x ↦ ∫ a, F x a ∂P` on `K` under `P`-a.e. continuity on `K`
and `P`-a.e. domination by `G ∈ L¹(P)`. -/
theorem continuousOn_integral_of_dominated_continuous {P : Measure Ξ} {K : Set E}
    {F : E → Ξ → ℝ} {G : Ξ → ℝ} (hG_int : Integrable G P)
    (hcont : ∀ᵐ a ∂P, ContinuousOn (fun x ↦ F x a) K)
    (hmeas : ∀ x ∈ K, AEMeasurable (fun a ↦ F x a) P)
    (hdom : ∀ᵐ a ∂P, ∀ x ∈ K, |F x a| ≤ G a) :
    ContinuousOn (fun x ↦ ∫ a, F x a ∂P) K := by
  refine continuousOn_of_dominated (bound := fun a ↦ max (G a) 0)
    (fun x hx ↦ (hmeas x hx).aestronglyMeasurable) (fun x hx ↦ ?_) hG_int.pos_part hcont
  filter_upwards [hdom] with a ha
  simpa only [Real.norm_eq_abs] using (ha x hx).trans (le_max_left _ _)

end Continuity

section UniformLaw

variable {E Ξ : Type*} [PseudoMetricSpace E] [MeasurableSpace Ξ]

omit [PseudoMetricSpace E] in
private lemma ae_measurable_sup_of_countable {P : Measure Ξ} {D : Set E} (hD : D.Countable)
    {F : E → Ξ → ℝ} {G : Ξ → ℝ} (hF_meas : ∀ x ∈ D, AEMeasurable (fun a ↦ F x a) P)
    (hdom : ∀ x ∈ D, ∀ a, |F x a| ≤ G a) (hne : D.Nonempty) :
    AEMeasurable (fun a ↦ sSup ((fun x : E ↦ F x a) '' D)) P := by
  have : Countable D := hD.to_subtype
  let U : Ξ → ℝ := fun a ↦ (⨆ x : D, (F x.1 a : EReal)).toReal
  have hU_meas : AEMeasurable U P :=
    (AEMeasurable.iSup fun x : D ↦
      measurable_coe_real_ereal.comp_aemeasurable (hF_meas x.1 x.2)).ereal_toReal
  refine hU_meas.congr (Eventually.of_forall fun a ↦ ?_)
  have hle_G : ∀ x : D, (F x.1 a : EReal) ≤ (G a : EReal) :=
    fun x ↦ EReal.coe_le_coe_iff.2 (le_trans (le_abs_self _) (hdom x.1 x.2 a))
  have hge_negG : ∀ x : D, ((-G a : ℝ) : EReal) ≤ (F x.1 a : EReal) := fun x ↦ by
    refine EReal.coe_le_coe_iff.2 ?_
    linarith [abs_le.1 (hdom x.1 x.2 a)]
  have hbdd : BddAbove ((fun x : E ↦ F x a) '' D) :=
    ⟨G a, fun _ ⟨x, hx, hfx⟩ ↦ hfx ▸ le_trans (le_abs_self _) (hdom x hx a)⟩
  have himg_ne : ((fun x : E ↦ F x a) '' D).Nonempty := hne.image _
  have hU_le : (⨆ x : D, (F x.1 a : EReal)) ≤ (G a : EReal) := iSup_le hle_G
  obtain ⟨x₀, hx₀D⟩ := hne
  have hU_ge : ((-G a : ℝ) : EReal) ≤ ⨆ x : D, (F x.1 a : EReal) :=
    (hge_negG ⟨x₀, hx₀D⟩).trans (le_iSup (fun x : D ↦ (F x.1 a : EReal)) ⟨x₀, hx₀D⟩)
  have hU_ne_top : (⨆ x : D, (F x.1 a : EReal)) ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top (G a)) hU_le
  have hU_ne_bot : (⨆ x : D, (F x.1 a : EReal)) ≠ ⊥ :=
    ne_bot_of_le_ne_bot (EReal.coe_ne_bot (-G a)) hU_ge
  have hU_coe : (U a : EReal) = ⨆ x : D, (F x.1 a : EReal) :=
    EReal.coe_toReal hU_ne_top hU_ne_bot
  refine le_antisymm ?_ ?_
  · rw [← EReal.coe_le_coe_iff, hU_coe]
    exact iSup_le fun x ↦ EReal.coe_le_coe_iff.2 (le_csSup hbdd ⟨x.1, x.2, rfl⟩)
  · refine csSup_le himg_ne ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [← EReal.coe_le_coe_iff, hU_coe]
    exact le_iSup (fun y : D ↦ (F y.1 a : EReal)) ⟨x, hx⟩

omit [PseudoMetricSpace E] in
private lemma ae_measurable_inf_of_countable {P : Measure Ξ} {D : Set E} (hD : D.Countable)
    {F : E → Ξ → ℝ} {G : Ξ → ℝ} (hF_meas : ∀ x ∈ D, AEMeasurable (fun a ↦ F x a) P)
    (hdom : ∀ x ∈ D, ∀ a, |F x a| ≤ G a) (hne : D.Nonempty) :
    AEMeasurable (fun a ↦ sInf ((fun x : E ↦ F x a) '' D)) P := by
  have hneg := ae_measurable_sup_of_countable hD
    (F := fun x a ↦ -F x a) (G := G)
    (fun x hx ↦ (hF_meas x hx).neg) (fun x hx a ↦ by simpa only [abs_neg] using hdom x hx a) hne
  refine hneg.neg.congr (Eventually.of_forall fun a ↦ ?_)
  rw [Pi.neg_apply]
  have hbdd₁ : BddBelow ((fun x : E ↦ F x a) '' D) :=
    ⟨-G a, fun _ ⟨x, hx, hfx⟩ ↦ hfx ▸ (abs_le.1 (hdom x hx a)).1⟩
  have hbdd₂ : BddAbove ((fun x : E ↦ -F x a) '' D) :=
    ⟨G a, fun _ ⟨x, hx, hfx⟩ ↦ hfx ▸ (abs_le.1 (by simpa using hdom x hx a)).2⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf (hne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact neg_le.2 (le_csSup hbdd₂ ⟨x, hx, rfl⟩)
  · refine le_neg.2 (csSup_le (hne.image _) ?_)
    rintro _ ⟨x, hx, rfl⟩
    exact neg_le_neg (csInf_le hbdd₁ ⟨x, hx, rfl⟩)

/-- Finite $L^1(P)$-bracketing entropy for `{(a ↦ F x a) | x ∈ K}` when `K` is compact in a
pseudometric space and `F` is everywhere continuous on `K` and everywhere dominated by
`G ∈ L¹(P)`. -/
theorem bracketingNumber_image_lt_top_of_continuous_dominated {P : Measure Ξ} {K : Set E}
    (hK : IsCompact K) {F : E → Ξ → ℝ} {G : Ξ → ℝ} (hG_int : Integrable G P)
    (hcont : ∀ a : Ξ, ContinuousOn (fun x ↦ F x a) K)
    (hmeas : ∀ x ∈ K, AEMeasurable (fun a ↦ F x a) P)
    (hdom : ∀ x ∈ K, ∀ a : Ξ, |F x a| ≤ G a) {ε : ℝ} (hε : 0 < ε) :
    bracketingNumber P ε ((fun x a ↦ F x a) '' K) < ⊤ := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp [bracketingNumber_empty]
  obtain ⟨D, hDK, hD_count, hKD⟩ := hK.exists_countable_dense_subset
  let u : E → ℝ → Ξ → ℝ := fun z r a ↦ sSup ((fun x : E ↦ F x a) '' (D ∩ Metric.ball z r))
  let l : E → ℝ → Ξ → ℝ := fun z r a ↦ sInf ((fun x : E ↦ F x a) '' (D ∩ Metric.ball z r))
  have hD_ball_ne : ∀ z ∈ K, ∀ r > 0, (D ∩ Metric.ball z r).Nonempty := fun z hz r hr ↦ by
    have hz_cl : z ∈ closure D := hKD hz
    obtain ⟨w, hwD, hwB⟩ := Metric.mem_closure_iff.1 hz_cl r hr
    exact ⟨w, hwD, by simpa only [Metric.mem_ball, dist_comm] using hwB⟩
  have hD_ball_sub : ∀ z r, D ∩ Metric.ball z r ⊆ K :=
    fun z r ↦ inter_subset_left.trans hDK
  have hdomD : ∀ z r, ∀ x ∈ D ∩ Metric.ball z r, ∀ a, |F x a| ≤ G a :=
    fun z r x hx a ↦ hdom x (hD_ball_sub z r hx) a
  have hmeasD : ∀ z r, ∀ x ∈ D ∩ Metric.ball z r, AEMeasurable (fun a ↦ F x a) P :=
    fun z r x hx ↦ hmeas x (hD_ball_sub z r hx)
  have hu_meas : ∀ z ∈ K, ∀ r > 0, AEMeasurable (u z r) P := fun z hz r hr ↦
    ae_measurable_sup_of_countable (hD_count.mono inter_subset_left)
      (hmeasD z r) (hdomD z r) (hD_ball_ne z hz r hr)
  have hl_meas : ∀ z ∈ K, ∀ r > 0, AEMeasurable (l z r) P := fun z hz r hr ↦
    ae_measurable_inf_of_countable (hD_count.mono inter_subset_left)
      (hmeasD z r) (hdomD z r) (hD_ball_ne z hz r hr)
  have hG_nonneg : ∀ a : Ξ, 0 ≤ G a := fun a ↦ by
    obtain ⟨x₀, hx₀⟩ := hKne
    exact (abs_nonneg _).trans (hdom x₀ hx₀ a)
  have hu_dom : ∀ z ∈ K, ∀ r > 0, ∀ a, |u z r a| ≤ G a := fun z hz r hr a ↦ by
    have hne_img : ((fun x : E ↦ F x a) '' (D ∩ Metric.ball z r)).Nonempty :=
      (hD_ball_ne z hz r hr).image _
    have hbdd_above : BddAbove ((fun x : E ↦ F x a) '' (D ∩ Metric.ball z r)) :=
      ⟨G a, fun _ ⟨x, hx, hfx⟩ ↦ hfx ▸ (abs_le.1 (hdomD z r x hx a)).2⟩
    have hbdd_below : BddBelow ((fun x : E ↦ F x a) '' (D ∩ Metric.ball z r)) :=
      ⟨-G a, fun _ ⟨x, hx, hfx⟩ ↦ hfx ▸ (abs_le.1 (hdomD z r x hx a)).1⟩
    refine abs_le.2 ⟨?_, ?_⟩
    · obtain ⟨w, hw⟩ := hD_ball_ne z hz r hr
      exact (abs_le.1 (hdomD z r w hw a)).1.trans (le_csSup hbdd_above ⟨w, hw, rfl⟩)
    · exact csSup_le hne_img fun _ ⟨x, hx, hfx⟩ ↦ hfx ▸ (abs_le.1 (hdomD z r x hx a)).2
  have hl_dom : ∀ z ∈ K, ∀ r > 0, ∀ a, |l z r a| ≤ G a := fun z hz r hr a ↦ by
    have hne_img : ((fun x : E ↦ F x a) '' (D ∩ Metric.ball z r)).Nonempty :=
      (hD_ball_ne z hz r hr).image _
    have hbdd_below : BddBelow ((fun x : E ↦ F x a) '' (D ∩ Metric.ball z r)) :=
      ⟨-G a, fun _ ⟨x, hx, hfx⟩ ↦ hfx ▸ (abs_le.1 (hdomD z r x hx a)).1⟩
    refine abs_le.2 ⟨?_, ?_⟩
    · exact le_csInf hne_img fun _ ⟨x, hx, hfx⟩ ↦ hfx ▸ (abs_le.1 (hdomD z r x hx a)).1
    · obtain ⟨w, hw⟩ := hD_ball_ne z hz r hr
      exact (csInf_le hbdd_below ⟨w, hw, rfl⟩).trans (abs_le.1 (hdomD z r w hw a)).2
  have hu_int : ∀ z ∈ K, ∀ r > 0, Integrable (u z r) P := fun z hz r hr ↦
    hG_int.mono' (hu_meas z hz r hr).aestronglyMeasurable
      (Eventually.of_forall fun a ↦ by simpa only [Real.norm_eq_abs] using hu_dom z hz r hr a)
  have hl_int : ∀ z ∈ K, ∀ r > 0, Integrable (l z r) P := fun z hz r hr ↦
    hG_int.mono' (hl_meas z hz r hr).aestronglyMeasurable
      (Eventually.of_forall fun a ↦ by simpa only [Real.norm_eq_abs] using hl_dom z hz r hr a)
  have hl_le_F_le_u : ∀ z ∈ K, ∀ r > 0, ∀ x ∈ K ∩ Metric.ball z r, ∀ a,
      l z r a ≤ F x a ∧ F x a ≤ u z r a := fun z hz r hr x ⟨hxK, hxB⟩ a ↦ by
    have hF_le : ∀ η > 0, F x a ≤ u z r a + η := fun η hη ↦ by
      have hcont_x := (Metric.continuousWithinAt_iff.1 ((hcont a) x hxK)) η hη
      obtain ⟨δ, hδ, hδ_prop⟩ := hcont_x
      let ρ : ℝ := min δ (r - dist x z)
      have hρ : 0 < ρ := lt_min hδ (sub_pos.2 (Metric.mem_ball.1 hxB))
      obtain ⟨w, hwD, hw_dist⟩ := Metric.mem_closure_iff.1 (hKD hxK) ρ hρ
      have hwB : w ∈ Metric.ball z r := by
        rw [Metric.mem_ball]
        have hw_x : dist w x < ρ := by simpa only [dist_comm] using hw_dist
        have htri : dist w z ≤ dist w x + dist x z := dist_triangle w x z
        linarith [hw_x, min_le_right δ (r - dist x z)]
      have hFx_le : F x a ≤ F w a + η := by
        have hlt := hδ_prop (hDK hwD) (by
          rw [dist_comm]
          exact hw_dist.trans_le (min_le_left _ _))
        rw [Real.dist_eq] at hlt
        linarith [(abs_lt.1 hlt).1]
      have hbdd : BddAbove ((fun y : E ↦ F y a) '' (D ∩ Metric.ball z r)) :=
        ⟨G a, fun _ ⟨y, hy, hfy⟩ ↦ hfy ▸ (abs_le.1 (hdomD z r y hy a)).2⟩
      exact hFx_le.trans (add_le_add_left (le_csSup hbdd ⟨w, ⟨hwD, hwB⟩, rfl⟩) η)
    have hl_le : ∀ η > 0, l z r a - η ≤ F x a := fun η hη ↦ by
      have hcont_x := (Metric.continuousWithinAt_iff.1 ((hcont a) x hxK)) η hη
      obtain ⟨δ, hδ, hδ_prop⟩ := hcont_x
      let ρ : ℝ := min δ (r - dist x z)
      have hρ : 0 < ρ := lt_min hδ (sub_pos.2 (Metric.mem_ball.1 hxB))
      obtain ⟨w, hwD, hw_dist⟩ := Metric.mem_closure_iff.1 (hKD hxK) ρ hρ
      have hwB : w ∈ Metric.ball z r := by
        rw [Metric.mem_ball]
        have hw_x : dist w x < ρ := by simpa only [dist_comm] using hw_dist
        have htri : dist w z ≤ dist w x + dist x z := dist_triangle w x z
        linarith [hw_x, min_le_right δ (r - dist x z)]
      have hFw_le : F w a - η ≤ F x a := by
        have hlt := hδ_prop (hDK hwD) (by
          rw [dist_comm]
          exact hw_dist.trans_le (min_le_left _ _))
        rw [Real.dist_eq] at hlt
        linarith [(abs_lt.1 hlt).2]
      have hbdd : BddBelow ((fun y : E ↦ F y a) '' (D ∩ Metric.ball z r)) :=
        ⟨-G a, fun _ ⟨y, hy, hfy⟩ ↦ hfy ▸ (abs_le.1 (hdomD z r y hy a)).1⟩
      exact (sub_le_sub_right (csInf_le hbdd ⟨w, ⟨hwD, hwB⟩, rfl⟩) η).trans hFw_le
    refine ⟨le_of_forall_pos_le_add fun η hη ↦ ?_, le_of_forall_pos_le_add fun η hη ↦ hF_le η hη⟩
    linarith [hl_le η hη]
  have hradius : ∀ z ∈ K, ∃ k : ℕ, ∫ a, (u z ((k : ℝ) + 1)⁻¹ a - l z ((k : ℝ) + 1)⁻¹ a) ∂P ≤ ε := by
    intro z hz
    let rad : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
    have hrad_pos : ∀ k : ℕ, 0 < rad k := fun k ↦ by dsimp [rad]; positivity
    have hwidth_tendsto : ∀ a : Ξ,
        Tendsto (fun k : ℕ ↦ u z (rad k) a - l z (rad k) a) atTop (𝓝 0) := fun a ↦ by
      rw [Metric.tendsto_atTop]
      intro η hη
      obtain ⟨δ, hδ, hδ_prop⟩ := (Metric.continuousWithinAt_iff.1 ((hcont a) z hz)) (η / 3)
        (by positivity)
      obtain ⟨N, hN⟩ := exists_nat_gt δ⁻¹
      refine ⟨N, fun k hk ↦ ?_⟩
      have hrad_lt : rad k < δ := by
        dsimp [rad]
        rw [inv_lt_comm₀ (by positivity) hδ]
        have hNk : (N : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hk.trans (Nat.le_succ k)
        exact hN.trans_le hNk
      have hne_img : ((fun x : E ↦ F x a) '' (D ∩ Metric.ball z (rad k))).Nonempty :=
        (hD_ball_ne z hz (rad k) (hrad_pos k)).image _
      have hu_le : u z (rad k) a ≤ F z a + η / 3 := by
        refine csSup_le hne_img fun _ ⟨x, hx, hfx⟩ ↦ ?_
        rw [← hfx]
        have hlt := hδ_prop (hDK hx.1) ((Metric.mem_ball.1 hx.2).trans hrad_lt)
        rw [Real.dist_eq] at hlt
        linarith [(abs_lt.1 hlt).2]
      have hl_ge : F z a - η / 3 ≤ l z (rad k) a := by
        refine le_csInf hne_img fun _ ⟨x, hx, hfx⟩ ↦ ?_
        rw [← hfx]
        have hlt := hδ_prop (hDK hx.1) ((Metric.mem_ball.1 hx.2).trans hrad_lt)
        rw [Real.dist_eq] at hlt
        linarith [(abs_lt.1 hlt).1]
      have hnonneg : 0 ≤ u z (rad k) a - l z (rad k) a := by
        obtain ⟨x, hx⟩ := hD_ball_ne z hz (rad k) (hrad_pos k)
        have h1 : l z (rad k) a ≤ F x a := csInf_le
          ⟨-G a, fun _ ⟨y, hy, hfy⟩ ↦ hfy ▸ (abs_le.1 (hdomD z (rad k) y hy a)).1⟩ ⟨x, hx, rfl⟩
        have h2 : F x a ≤ u z (rad k) a := le_csSup
          ⟨G a, fun _ ⟨y, hy, hfy⟩ ↦ hfy ▸ (abs_le.1 (hdomD z (rad k) y hy a)).2⟩ ⟨x, hx, rfl⟩
        linarith
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
      linarith
    have hint_lim : Tendsto (fun k : ℕ ↦ ∫ a, (u z (rad k) a - l z (rad k) a) ∂P) atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ∫ _ : Ξ, (0 : ℝ) ∂P := by simp
      rw [h0]
      refine tendsto_integral_of_dominated_convergence (bound := fun a ↦ 2 * G a)
        (fun k ↦ (hu_int z hz (rad k) (hrad_pos k)).sub
          (hl_int z hz (rad k) (hrad_pos k)) |>.aestronglyMeasurable)
        (hG_int.const_mul 2) (fun k ↦ Eventually.of_forall fun a ↦ ?_)
        (Eventually.of_forall hwidth_tendsto)
      rw [Real.norm_eq_abs]
      calc |u z (rad k) a - l z (rad k) a|
          ≤ |u z (rad k) a| + |l z (rad k) a| := abs_sub _ _
        _ ≤ G a + G a := add_le_add (hu_dom z hz (rad k) (hrad_pos k) a)
            (hl_dom z hz (rad k) (hrad_pos k) a)
        _ = 2 * G a := by ring
    obtain ⟨k, hk⟩ := eventually_atTop.1 (hint_lim.eventually (Iic_mem_nhds hε))
    exact ⟨k, hk k le_rfl⟩
  let k_of : E → ℕ := fun z ↦ if hz : z ∈ K then (hradius z hz).choose else 0
  have hk_of : ∀ z ∈ K, ∫ a, (u z ((k_of z : ℝ) + 1)⁻¹ a - l z ((k_of z : ℝ) + 1)⁻¹ a) ∂P ≤ ε :=
    fun z hz ↦ by
      simp only [k_of, hz, ↓reduceDIte]
      exact (hradius z hz).choose_spec
  have hcov_open : K ⊆ ⋃ z ∈ K, Metric.ball z ((k_of z : ℝ) + 1)⁻¹ :=
    fun z hz ↦ mem_biUnion hz (Metric.mem_ball_self (by positivity))
  obtain ⟨S, hSK, hS_fin, hS_cov⟩ :=
    hK.elim_finite_subcover_image (fun z _ ↦ Metric.isOpen_ball) hcov_open
  let B : Finset ((Ξ → ℝ) × (Ξ → ℝ)) :=
    hS_fin.toFinset.image fun z ↦ (l z ((k_of z : ℝ) + 1)⁻¹, u z ((k_of z : ℝ) + 1)⁻¹)
  refine bracketingNumber_lt_top_iff.2 ⟨B, ?_⟩
  refine ⟨?_, ?_⟩
  · intro p hp
    rcases Finset.mem_image.1 hp with ⟨z, hzS, rfl⟩
    have hzK : z ∈ K := hSK (hS_fin.mem_toFinset.1 hzS)
    have hr_pos : 0 < ((k_of z : ℝ) + 1)⁻¹ := by positivity
    refine ⟨hl_int z hzK _ hr_pos, hu_int z hzK _ hr_pos, fun a ↦ ?_, hk_of z hzK⟩
    obtain ⟨w, hw⟩ := hD_ball_ne z hzK _ hr_pos
    have h1 : l z _ a ≤ F w a := csInf_le
      ⟨-G a, fun _ ⟨y, hy, hfy⟩ ↦ hfy ▸ (abs_le.1 (hdomD z _ y hy a)).1⟩ ⟨w, hw, rfl⟩
    have h2 : F w a ≤ u z _ a := le_csSup
      ⟨G a, fun _ ⟨y, hy, hfy⟩ ↦ hfy ▸ (abs_le.1 (hdomD z _ y hy a)).2⟩ ⟨w, hw, rfl⟩
    exact h1.trans h2
  · rintro _ ⟨x, hxK, rfl⟩
    obtain ⟨z, hzS, hz_ball⟩ := mem_iUnion₂.1 (hS_cov hxK)
    have hzK : z ∈ K := hSK hzS
    have hr_pos : 0 < ((k_of z : ℝ) + 1)⁻¹ := by positivity
    refine ⟨(l z ((k_of z : ℝ) + 1)⁻¹, u z ((k_of z : ℝ) + 1)⁻¹),
      Finset.mem_image_of_mem _ (hS_fin.mem_toFinset.2 hzS), fun a ↦ ?_⟩
    exact hl_le_F_le_u z hzK _ hr_pos x ⟨hxK, hz_ball⟩ a

private lemma exists_clean_measurable_modification {P : Measure Ξ} {K : Set E}
    {F : E → Ξ → ℝ} {G : Ξ → ℝ} (hcont : ∀ᵐ a ∂P, ContinuousOn (fun x ↦ F x a) K)
    (hdom : ∀ᵐ a ∂P, ∀ x ∈ K, |F x a| ≤ G a) :
    ∃ S : Set Ξ, MeasurableSet S ∧ P Sᶜ = 0 ∧
      (∀ a ∈ S, ContinuousOn (fun x ↦ F x a) K ∧ ∀ x ∈ K, |F x a| ≤ G a) := by
  obtain ⟨N₁, hN₁_sub, hN₁_meas, hN₁_null⟩ := exists_measurable_superset_of_null (ae_iff.1 hcont)
  obtain ⟨N₂, hN₂_sub, hN₂_meas, hN₂_null⟩ := exists_measurable_superset_of_null (ae_iff.1 hdom)
  refine ⟨(N₁ ∪ N₂)ᶜ, (hN₁_meas.union hN₂_meas).compl, ?_, fun a ha ↦ ?_⟩
  · rw [compl_compl]
    exact measure_union_null hN₁_null hN₂_null
  · have ha₁ : a ∉ N₁ := fun h ↦ ha (Or.inl h)
    have ha₂ : a ∉ N₂ := fun h ↦ ha (Or.inr h)
    refine ⟨?_, ?_⟩
    · by_contra hc
      exact ha₁ (hN₁_sub hc)
    · by_contra hd
      exact ha₂ (hN₂_sub hd)

/-- **Shapiro's Uniform Law of Large Numbers for continuous dominated integrands**:
along any pairwise independent sequence `X : ℕ → Ω → Ξ` with common law `P`, `{(a ↦ F x a) | x ∈ K}`
is Glivenko–Cantelli over a compact set `K ⊆ E` whenever `F (·, a)` is `P`-a.s. continuous on `K`,
`F x` is `P`-a.e. measurable for every `x ∈ K`, and `|F x a| ≤ G a` holds `P`-a.s. uniformly
in `x ∈ K` for some `G ∈ L¹(P)`. -/
theorem isGlivenkoCantelliAlong_of_continuous_dominated {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ξ} {K : Set E} (hK : IsCompact K)
    {F : E → Ξ → ℝ} {G : Ξ → ℝ} (hG_int : Integrable G P)
    (hcont : ∀ᵐ a ∂P, ContinuousOn (fun x ↦ F x a) K)
    (hmeas : ∀ x ∈ K, AEMeasurable (fun a ↦ F x a) P)
    (hdom : ∀ᵐ a ∂P, ∀ x ∈ K, |F x a| ≤ G a)
    {μ : Measure Ω} {X : ℕ → Ω → Ξ} (hX : ∀ n, Measurable (X n))
    (hmap : ∀ n, μ.map (X n) = P) (hindep : Pairwise fun i j ↦ X i ⟂ᵢ[μ] X j) :
    IsGlivenkoCantelliAlong P ((fun x a ↦ F x a) '' K) μ X := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp
  obtain ⟨S, hS_meas, hS_null, hS_prop⟩ := exists_clean_measurable_modification hcont hdom
  let F' : E → Ξ → ℝ := fun x a ↦ if a ∈ S then F x a else 0
  let G' : Ξ → ℝ := fun a ↦ max (G a) 0
  have hG'_int : Integrable G' P := hG_int.pos_part
  have hcont' : ∀ a : Ξ, ContinuousOn (fun x ↦ F' x a) K := fun a ↦ by
    by_cases ha : a ∈ S
    · simp only [F', ha, ↓reduceIte]; exact (hS_prop a ha).1
    · simp only [F', ha, ↓reduceIte]; exact continuousOn_const
  have hmeas' : ∀ x ∈ K, AEMeasurable (fun a ↦ F' x a) P := fun x hx ↦ by
    refine (hmeas x hx).congr ?_
    filter_upwards [ae_iff.2 hS_null] with a ha
    have haS : a ∈ S := by simpa only [mem_compl_iff, not_not] using ha
    simp [F', haS]
  have hdom' : ∀ x ∈ K, ∀ a : Ξ, |F' x a| ≤ G' a := fun x hx a ↦ by
    by_cases ha : a ∈ S
    · simp only [F', ha, ↓reduceIte]
      exact ((hS_prop a ha).2 x hx).trans (le_max_left _ _)
    · simp only [F', ha, ↓reduceIte, abs_zero]
      exact le_max_right _ _
  have hgc' : IsGlivenkoCantelliAlong P ((fun x a ↦ F' x a) '' K) μ X := by
    refine isGlivenkoCantelliAlong_of_bracketingNumber_lt_top ?_ ?_ hX hmap hindep
    · rintro _ ⟨x, hx, rfl⟩; exact hmeas' x hx
    · exact fun ε hε ↦ bracketingNumber_image_lt_top_of_continuous_dominated hK hG'_int
        hcont' hmeas' hdom' hε
  have hint_eq : ∀ x ∈ K, ∫ a, F x a ∂P = ∫ a, F' x a ∂P := fun x _ ↦ by
    refine integral_congr_ae ?_
    filter_upwards [ae_iff.2 hS_null] with a ha
    have haS : a ∈ S := by simpa only [mem_compl_iff, not_not] using ha
    simp [F', haS]
  have hgood_sample : ∀ k : ℕ, ∀ᵐ ω ∂μ, X k ω ∈ S := fun k ↦ by
    rw [ae_iff]
    have hpre : {ω | ¬ X k ω ∈ S} = X k ⁻¹' Sᶜ := rfl
    rw [hpre, ← Measure.map_apply (hX k) hS_meas.compl, hmap k, hS_null]
  rw [isGlivenkoCantelliAlong_iff] at hgc' ⊢
  filter_upwards [hgc', ae_all_iff.2 hgood_sample] with ω hω_gc hω_S
  refine hω_gc.congr fun n ↦ ?_
  let sample : Fin (n + 1) → Ξ := fun k ↦ X k ω
  have hdiscr_eq : ∀ x ∈ K,
      empiricalExpectation sample (F x) - ∫ a, F x a ∂P =
      empiricalExpectation sample (F' x) - ∫ a, F' x a ∂P := fun x hx ↦ by
    have hemp : empiricalExpectation sample (F x) = empiricalExpectation sample (F' x) := by
      simp only [empiricalExpectation_def]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [F', sample, hω_S k.1]
    rw [hemp, hint_eq x hx]
  have hset_eq : (fun f : Ξ → ℝ ↦ |empiricalExpectation sample f - ∫ a, f a ∂P|) ''
      ((fun x a ↦ F' x a) '' K) =
      (fun f : Ξ → ℝ ↦ |empiricalExpectation sample f - ∫ a, f a ∂P|) ''
      ((fun x a ↦ F x a) '' K) := by
    ext y; simp only [mem_image, exists_exists_and_eq_and]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, by rw [hdiscr_eq x hx]⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, by rw [← hdiscr_eq x hx]⟩
  change empiricalSupDiscrepancy P ((fun x a ↦ F' x a) '' K) sample =
    empiricalSupDiscrepancy P ((fun x a ↦ F x a) '' K) sample
  rw [empiricalSupDiscrepancy_def, hset_eq, ← empiricalSupDiscrepancy_def]

/-- Product-space Uniform Law of Large Numbers on `P^{⊗ℕ}` for dominated continuous
random integrands over a compact set `K ⊆ E`. -/
theorem isGlivenkoCantelli_of_continuous_dominated {P : Measure Ξ} [IsProbabilityMeasure P]
    {K : Set E} (hK : IsCompact K) {F : E → Ξ → ℝ} {G : Ξ → ℝ} (hG_int : Integrable G P)
    (hcont : ∀ᵐ a ∂P, ContinuousOn (fun x ↦ F x a) K)
    (hmeas : ∀ x ∈ K, AEMeasurable (fun a ↦ F x a) P)
    (hdom : ∀ᵐ a ∂P, ∀ x ∈ K, |F x a| ≤ G a) :
    IsGlivenkoCantelli P ((fun x a ↦ F x a) '' K) :=
  isGlivenkoCantelliAlong_of_continuous_dominated hK hG_int hcont hmeas hdom
    (fun n ↦ measurable_pi_apply n)
    (fun n ↦ (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ P) n).map_eq)
    (fun _ _ hij ↦ (TauCeti.Probability.iIndepFun_eval_infinitePi _).indepFun hij)

/-- Explicit uniform-supremum convergence of sample averages to expectations on a nonempty compact
set `K ⊆ E` along any pairwise independent sequence `X : ℕ → Ω → Ξ` with common law `P`. -/
theorem ae_tendsto_iSup_empirical_sub_integral_of_continuous_dominated {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ξ} {K : Set E} (hK : IsCompact K) (hKne : K.Nonempty)
    {F : E → Ξ → ℝ} {G : Ξ → ℝ} (hG_int : Integrable G P)
    (hcont : ∀ᵐ a ∂P, ContinuousOn (fun x ↦ F x a) K)
    (hmeas : ∀ x ∈ K, AEMeasurable (fun a ↦ F x a) P)
    (hdom : ∀ᵐ a ∂P, ∀ x ∈ K, |F x a| ≤ G a)
    {μ : Measure Ω} {X : ℕ → Ω → Ξ} (hX : ∀ n, Measurable (X n))
    (hmap : ∀ n, μ.map (X n) = P) (hindep : Pairwise fun i j ↦ X i ⟂ᵢ[μ] X j) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun n : ℕ ↦
        sSup ((fun x : E ↦
          |((n + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), F x (X k ω) -
            ∫ a, F x a ∂P|) '' K))
      atTop (𝓝 0) := by
  classical
  obtain ⟨S, hS_meas, hS_null, hS_prop⟩ := exists_clean_measurable_modification hcont hdom
  let F' : E → Ξ → ℝ := fun x a ↦ if a ∈ S then F x a else 0
  let G' : Ξ → ℝ := fun a ↦ max (G a) 0
  have hG'_int : Integrable G' P := hG_int.pos_part
  have hcont' : ∀ a : Ξ, ContinuousOn (fun x ↦ F' x a) K := fun a ↦ by
    by_cases ha : a ∈ S
    · simp only [F', ha, ↓reduceIte]; exact (hS_prop a ha).1
    · simp only [F', ha, ↓reduceIte]; exact continuousOn_const
  have hmeas' : ∀ x ∈ K, AEMeasurable (fun a ↦ F' x a) P := fun x hx ↦ by
    refine (hmeas x hx).congr ?_
    filter_upwards [ae_iff.2 hS_null] with a ha
    have haS : a ∈ S := by simpa only [mem_compl_iff, not_not] using ha
    simp [F', haS]
  have hdom' : ∀ x ∈ K, ∀ a : Ξ, |F' x a| ≤ G' a := fun x hx a ↦ by
    by_cases ha : a ∈ S
    · simp only [F', ha, ↓reduceIte]
      exact ((hS_prop a ha).2 x hx).trans (le_max_left _ _)
    · simp only [F', ha, ↓reduceIte, abs_zero]
      exact le_max_right _ _
  have hbr := bracketingNumber_image_lt_top_of_continuous_dominated hK hG'_int hcont' hmeas' hdom'
    zero_lt_one
  obtain ⟨B, hB⟩ := bracketingNumber_lt_top_iff.1 hbr
  have hgc' := isGlivenkoCantelliAlong_of_continuous_dominated hK hG_int hcont hmeas hdom hX hmap
    hindep
  have hint_eq : ∀ x ∈ K, ∫ a, F x a ∂P = ∫ a, F' x a ∂P := fun x _ ↦ by
    refine integral_congr_ae ?_
    filter_upwards [ae_iff.2 hS_null] with a ha
    have haS : a ∈ S := by simpa only [mem_compl_iff, not_not] using ha
    simp [F', haS]
  have hgood_sample : ∀ k : ℕ, ∀ᵐ ω ∂μ, X k ω ∈ S := fun k ↦ by
    rw [ae_iff]
    have hpre : {ω | ¬ X k ω ∈ S} = X k ⁻¹' Sᶜ := rfl
    rw [hpre, ← Measure.map_apply (hX k) hS_meas.compl, hmap k, hS_null]
  rw [isGlivenkoCantelliAlong_iff] at hgc'
  filter_upwards [hgc', ae_all_iff.2 hgood_sample] with ω hω_gc hω_S
  refine hω_gc.congr fun n ↦ ?_
  let sample : Fin (n + 1) → Ξ := fun k ↦ X k ω
  let g : E → ℝ := fun x ↦
    |((n + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), F x (X k ω) - ∫ a, F x a ∂P|
  have hg_eq : ∀ x ∈ K, g x = |empiricalExpectation sample (F' x) - ∫ a, F' x a ∂P| :=
    fun x hx ↦ by
      have hemp :
          ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), F x (X k ω) =
            empiricalExpectation sample (F' x) := by
        simp only [empiricalExpectation_def, sample, Fintype.card_fin,
          Fin.sum_univ_eq_sum_range (fun k ↦ F' x (X k ω))]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp [F', hω_S k]
      rw [show g x = |((n + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), F x (X k ω) -
        ∫ a, F x a ∂P| from rfl, hemp, hint_eq x hx]
  have hbdd_emp :
      BddAbove ((fun f ↦ |empiricalExpectation sample f - ∫ a, f a ∂P|) ''
        ((fun x a ↦ F' x a) '' K)) :=
    bddAbove_empiricalSupDiscrepancy_of_isBracketingCover hB
      (by rintro _ ⟨x, hx, rfl⟩; exact hmeas' x hx) sample
  have hdiscr_eq :
      empiricalSupDiscrepancy P ((fun x a ↦ F x a) '' K) sample =
        empiricalSupDiscrepancy P ((fun x a ↦ F' x a) '' K) sample := by
    have hset_eq : (fun f : Ξ → ℝ ↦ |empiricalExpectation sample f - ∫ a, f a ∂P|) ''
        ((fun x a ↦ F x a) '' K) =
        (fun f : Ξ → ℝ ↦ |empiricalExpectation sample f - ∫ a, f a ∂P|) ''
        ((fun x a ↦ F' x a) '' K) := by
      ext y; simp only [mem_image, exists_exists_and_eq_and]
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨x, hx, ?_⟩
        have hemp : empiricalExpectation sample (F x) = empiricalExpectation sample (F' x) := by
          simp only [empiricalExpectation_def]; congr 1
          exact Finset.sum_congr rfl fun k _ ↦ by simp [F', sample, hω_S k.1]
        rw [hemp, hint_eq x hx]
      · rintro ⟨x, hx, rfl⟩
        refine ⟨x, hx, ?_⟩
        have hemp : empiricalExpectation sample (F x) = empiricalExpectation sample (F' x) := by
          simp only [empiricalExpectation_def]; congr 1
          exact Finset.sum_congr rfl fun k _ ↦ by simp [F', sample, hω_S k.1]
        rw [← hemp, ← hint_eq x hx]
    rw [empiricalSupDiscrepancy_def, hset_eq, ← empiricalSupDiscrepancy_def]
  have hbdd_g : BddAbove (g '' K) := by
    refine hbdd_emp.mono ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨F' x, ⟨x, hx, rfl⟩, (hg_eq x hx).symm⟩
  rw [hdiscr_eq, empiricalSupDiscrepancy_def]
  refine le_antisymm ?_ ?_
  · refine csSup_le ((hKne.image _).image _) ?_
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    change |empiricalExpectation sample (F' x) - ∫ a, F' x a ∂P| ≤ sSup (g '' K)
    rw [← hg_eq x hx]
    exact le_csSup hbdd_g ⟨x, hx, rfl⟩
  · refine csSup_le (hKne.image g) ?_
    rintro _ ⟨x, hx, rfl⟩
    change g x ≤
      sSup ((fun f ↦ |empiricalExpectation sample f - ∫ a, f a ∂P|) '' ((fun x a ↦ F' x a) '' K))
    rw [hg_eq x hx]
    exact le_csSup hbdd_emp ⟨F' x, ⟨x, hx, rfl⟩, rfl⟩

/-- Product-space explicit uniform-supremum convergence on `P^{⊗ℕ}` for continuous
dominated random integrands over a nonempty compact set `K ⊆ E`. -/
theorem ae_tendsto_iSup_empirical_sub_integral_infinitePi_of_continuous_dominated
    {P : Measure Ξ} [IsProbabilityMeasure P] {K : Set E} (hK : IsCompact K) (hKne : K.Nonempty)
    {F : E → Ξ → ℝ} {G : Ξ → ℝ} (hG_int : Integrable G P)
    (hcont : ∀ᵐ a ∂P, ContinuousOn (fun x ↦ F x a) K)
    (hmeas : ∀ x ∈ K, AEMeasurable (fun a ↦ F x a) P)
    (hdom : ∀ᵐ a ∂P, ∀ x ∈ K, |F x a| ≤ G a) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ P), Tendsto
      (fun n : ℕ ↦
        sSup ((fun x : E ↦
          |((n + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), F x (ω k) -
            ∫ a, F x a ∂P|) '' K))
      atTop (𝓝 0) :=
  ae_tendsto_iSup_empirical_sub_integral_of_continuous_dominated hK hKne hG_int hcont hmeas hdom
    (fun n ↦ measurable_pi_apply n)
    (fun n ↦ (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ P) n).map_eq)
    (fun _ _ hij ↦ (TauCeti.Probability.iIndepFun_eval_infinitePi _).indepFun hij)

end UniformLaw

section Witnesses

/-- Positive `[Nontrivial]` non-convex witness on `[0, 1]`: `F x a = a * Real.sin (x * a)` under
`P = (1/2) δ_{-1} + (1/2) δ_1` is non-convex in `x`, continuous, and uniformly dominated by
`G a = |a| ∈ L¹(P)`, so its bracketing numbers are finite and it satisfies the continuous ULLN
on `P^{⊗ℕ}`. -/
theorem exists_nontrivial_continuousUniformLaw_witness :
    let P : Measure ℝ := (1 / 2 : ENNReal) • Measure.dirac (-1) +
      (1 / 2 : ENNReal) • Measure.dirac 1
    let F : ℝ → ℝ → ℝ := fun x a ↦ a * Real.sin (x * a)
    let K : Set ℝ := Set.Icc 0 1
    IsProbabilityMeasure P ∧
      (∀ ε > 0, bracketingNumber P ε ((fun x a ↦ F x a) '' K) < ⊤) ∧
      IsGlivenkoCantelli P ((fun x a ↦ F x a) '' K) ∧
      ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ P), Tendsto
        (fun n : ℕ ↦ sSup ((fun x : ℝ ↦
          |((n + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), F x (ω k) -
            ∫ a, F x a ∂P|) '' K)) atTop (𝓝 0) := by
  intro P F K
  have hP_prob : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    simp only [P, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one, one_div]
    exact ENNReal.inv_two_add_inv_two
  let G : ℝ → ℝ := fun a ↦ |a|
  have hG_int : Integrable G P := by
    refine Integrable.add_measure ?_ ?_
    · exact (integrable_dirac eNorm_lt_top).smul_measure (by norm_num)
    · exact (integrable_dirac eNorm_lt_top).smul_measure (by norm_num)
  have hcont : ∀ a : ℝ, ContinuousOn (fun x ↦ F x a) K := fun a ↦
    (continuous_const.mul
      (Real.continuous_sin.comp (continuous_id.mul continuous_const))).continuousOn
  have hmeas : ∀ x ∈ K, AEMeasurable (fun a ↦ F x a) P := fun x _ ↦
    (continuous_id.mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id))).measurable.aemeasurable
  have hdom : ∀ x ∈ K, ∀ a : ℝ, |F x a| ≤ G a := fun x _ a ↦ by
    simp only [F, G, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg a) (Real.abs_sin_le_one _)
  have hKne : K.Nonempty := ⟨0, by simp [K]⟩
  refine ⟨hP_prob,
    fun ε hε ↦ bracketingNumber_image_lt_top_of_continuous_dominated isCompact_Icc hG_int
      hcont hmeas hdom hε,
    isGlivenkoCantelli_of_continuous_dominated isCompact_Icc hG_int
      (Eventually.of_forall hcont) hmeas (Eventually.of_forall fun a x hx ↦ hdom x hx a),
    ae_tendsto_iSup_empirical_sub_integral_infinitePi_of_continuous_dominated isCompact_Icc hKne
      hG_int (Eventually.of_forall hcont) hmeas (Eventually.of_forall fun a x hx ↦ hdom x hx a)⟩

/-- Sharpness witness showing integrable domination cannot be omitted: `F x n = (1 + x) * (n + 1)`
under the normalized `1 / (n + 1)^2` law `P` on `ℕ` is continuous on `[0, 1]` for every `n`, yet
`F 0` fails `P`-integrability. -/
theorem exists_continuousUniformLaw_non_dominated_witness :
    let w : ℕ → ENNReal := fun n ↦ ENNReal.ofReal (((n : ℝ) + 1) ^ 2)⁻¹
    let Z : ENNReal := ∑' n : ℕ, w n
    let P : Measure ℕ := Measure.sum fun n : ℕ ↦ (w n / Z) • Measure.dirac n
    let F : ℝ → ℕ → ℝ := fun x n ↦ (1 + x) * ((n : ℝ) + 1)
    IsProbabilityMeasure P ∧
      (∀ n : ℕ, ContinuousOn (fun x ↦ F x n) (Set.Icc 0 1)) ∧
      ¬ Integrable (fun n : ℕ ↦ F 0 n) P := by
  intro w Z P F
  have hw_summable : Summable (fun n : ℕ ↦ (((n : ℝ) + 1) ^ 2)⁻¹) := by
    have h := (Real.summable_nat_rpow_inv.2 (by norm_num : (1 : ℝ) < 2)).comp_injective
      Nat.succ_injective
    exact h.congr fun n ↦ by simp [Nat.cast_succ]
  have hZ_ne_top : Z ≠ ⊤ := by
    dsimp [Z, w]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hw_summable]
    exact ENNReal.ofReal_ne_top
  have hZ_pos : 0 < Z := lt_of_lt_of_le (by simp [w]) (le_tsum w 0)
  have hP_prob : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, measure_univ, smul_eq_mul, mul_one, div_eq_mul_inv,
      ENNReal.tsum_mul_right]
    exact ENNReal.mul_inv_cancel hZ_pos.ne' hZ_ne_top
  refine ⟨hP_prob, fun n ↦
    ((continuous_const.add continuous_id).mul continuous_const).continuousOn, fun hint ↦ ?_⟩
  have hint_norm := hint.2
  rw [HasFiniteIntegral] at hint_norm
  have hlt : ∫⁻ n : ℕ, ‖F 0 n‖ₑ ∂P = ⊤ := by
    rw [lintegral_sum_measure]
    have hterm : ∀ n : ℕ, ∫⁻ m : ℕ, ‖F 0 m‖ₑ ∂((w n / Z) • Measure.dirac n) =
        ENNReal.ofReal (((n : ℝ) + 1)⁻¹) / Z := fun n ↦ by
      have hn : 0 < (n : ℝ) + 1 := by positivity
      rw [lintegral_smul_measure, lintegral_dirac]
      simp only [F, add_zero, one_mul, smul_eq_mul, Real.eNorm_eq_ofReal_abs, abs_of_pos hn, w]
      rw [div_eq_mul_inv, mul_right_comm, ← ENNReal.ofReal_mul (by positivity), ← div_eq_mul_inv]
      congr 2
      field_simp [hn.ne']
    simp_rw [hterm, div_eq_mul_inv, ENNReal.tsum_mul_right]
    have hnot : ¬ Summable (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) := by
      intro hsum
      have hnat : Summable (fun n : ℕ ↦ (n : ℝ)⁻¹) := by
        rw [← summable_nat_add_iff 1]
        simpa [Nat.cast_add, Nat.cast_one] using hsum
      exact Real.not_summable_natCast_inv hnat
    have hsum_top : ∑' n : ℕ, ENNReal.ofReal (((n : ℝ) + 1)⁻¹) = ⊤ := by
      by_contra hne
      have hbd : ∀ s : Finset ℕ, ∑ n ∈ s, ((n : ℝ) + 1)⁻¹ ≤
          (∑' n : ℕ, ENNReal.ofReal (((n : ℝ) + 1)⁻¹)).toReal := fun s ↦ by
        have hto : ENNReal.ofReal (∑ n ∈ s, ((n : ℝ) + 1)⁻¹) ≤
            ∑' n : ℕ, ENNReal.ofReal (((n : ℝ) + 1)⁻¹) := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun n _ ↦ by positivity)]
          exact sum_le_tsum s
        exact (ENNReal.ofReal_le_iff_le_toReal hne).1 hto
      exact hnot (summable_of_sum_range_le (fun _ ↦ by positivity) fun N ↦ hbd (Finset.range N))
    rw [hsum_top]
    exact ENNReal.top_mul (ENNReal.inv_ne_zero.2 hZ_ne_top)
  exact hint_norm.ne hlt

end Witnesses

end ProbabilityTheory
