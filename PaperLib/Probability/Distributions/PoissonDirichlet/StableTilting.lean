module

public import PaperLib.Probability.Distributions.PoissonDirichlet.LevyTail
public import PaperLib.Probability.Distributions.PoissonDirichlet.PitmanYorSubordination
public import PaperLib.Probability.Distributions.PoissonDirichlet.PoissonKingman
public import Mathlib.Probability.Distributions.Exponential
public import TauCeti.Probability.Distributions.Gamma.Basic

import PaperLib.Probability.Distributions.PoissonDirichlet.Defs
import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Analysis.SpecialFunctions.Exp.Negative
import TauCeti.Probability.PointProcess.Poisson.Laplace
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization

/-!
# Polynomial-Tilted $\alpha$-Stable Law, Total-Mass Independence, and Stable Limit

Exponential tilting of the $\alpha$-stable Poisson random measure into the generalized gamma
Poisson random measure, yielding Pitman and Yor's (1997) joint total-mass independence and the
$\theta \to 0^+$ limit for $\mathrm{PK}_{\theta/\alpha}(L_{\mathrm{gg},\alpha})$:

1. **Ranked-atom normalization and exponential tilting**: `rankedAtoms`, `massOf`, and
   `atomWeights`, together with scale invariance `atomWeights (η.map (s * ·)) = atomWeights η`
   and exact Radon–Nikodym tilting between generalized gamma and $\alpha$-stable point processes.
2. **Joint total-mass and weight independence**: under `(gammaMeasure (θ / α) 1).prod P_E`, the
   total jump sum `∑' k, L⁻¹(Γ_{k+1}/T)` and normalized weights `pkGammaWeight L` are
   independent with joint law `(gammaMeasure θ 1).prod (pkGammaLaw (θ / α) L)`.
3. **Weak convergence as $\theta \to 0^+$**: for every bounded measurable test function
   `Φ : (ℕ → ℝ) → ℝ`, `∫ w, Φ w ∂pkGammaLaw (θ / α) (genGammaLevyTail α)` converges to
   `∫ w, Φ w ∂poissonKingmanLaw (alphaStableLevyTail α)` as `θ → 0+`.

## Main declarations

- `PaperLib.ProbabilityTheory.hasLaw_tsum_prod_pkGammaWeight_genGammaLevyTail`
- `PaperLib.ProbabilityTheory.tendsto_integral_pkGammaLaw_genGammaLevyTail_zero`
-/

public section
noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace PaperLib.ProbabilityTheory

section TiltingAndLimit

private lemma isProbabilityMeasure_expOne : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
  isProbabilityMeasure_gammaMeasure one_pos one_pos

private lemma measurable_tsum_nonneg {α : Type*} [MeasurableSpace α] {f : ℕ → α → ℝ}
    (hf : ∀ n, Measurable (f n)) (hf0 : ∀ n x, 0 ≤ f n x) :
    Measurable fun x ↦ ∑' n, f n x := by
  have heq : (fun x ↦ ∑' n, f n x) = fun x ↦ (∑' n : ℕ, ENNReal.ofReal (f n x)).toReal := by
    ext x
    by_cases hs : Summable fun n ↦ f n x
    · rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ hf0 n x) hs,
        ENNReal.toReal_ofReal (tsum_nonneg fun n ↦ hf0 n x)]
    · rw [tsum_eq_zero_of_not_summable hs]
      have htop : (∑' n : ℕ, ENNReal.ofReal (f n x)) = ∞ := by
        by_contra hnt
        have hst := ENNReal.summable_toReal hnt
        simp only [ENNReal.toReal_ofReal (hf0 _ _)] at hst; exact hs hst
      simp [htop]
  rw [heq]
  exact ENNReal.measurable_toReal.comp <| Measurable.tsum fun n ↦
    ENNReal.measurable_ofReal.comp (hf n)

private lemma ae_good_pkGamma {r : ℝ} {L : ℝ → ℝ} (hr : 0 < r) (hL : IsLevyTail L)
    (hsum : Summable fun n : ℕ ↦ levyTailInv L ((n : ℝ) + 1)) :
    ∀ᵐ p ∂((gammaMeasure r 1).prod (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1)),
      0 < p.1 ∧ (∀ k, 0 < p.2 k) ∧
        Summable fun k : ℕ ↦ levyTailInv L (expArrival p.2 k / p.1) := by
  let _ : ∀ _ : ℕ, IsProbabilityMeasure (expMeasure (1 : ℝ)) := fun _ ↦ isProbabilityMeasure_expOne
  let _ : IsProbabilityMeasure (gammaMeasure r 1) := isProbabilityMeasure_gammaMeasure hr one_pos
  have h1 := Measure.quasiMeasurePreserving_fst (ν := Measure.infinitePi fun _ : ℕ ↦ expMeasure 1)
    |>.ae (ae_pos_gammaMeasure r 1)
  have h2 := Measure.quasiMeasurePreserving_snd (μ := gammaMeasure r 1)
    |>.ae (ae_pos_expArrival.and ae_tendsto_expArrival_div_atTop)
  filter_upwards [h1, h2] with p hp1 ⟨hp2, hdiv⟩
  exact ⟨hp1, hp2, hL.summable_levyTailInv_div_of_summable_nat hsum hp1 hdiv⟩

private def jumpPointProcess (L : ℝ → ℝ) (t : ℝ) (e : ℕ → ℝ) : Measure ℝ :=
  Measure.sum fun k : ℕ ↦ Measure.dirac (levyTailInv L (expArrival e k / t))

private def jumpTotal (L : ℝ → ℝ) (t : ℝ) (e : ℕ → ℝ) : ℝ :=
  ∑' k : ℕ, levyTailInv L (expArrival e k / t)

private lemma measurable_jumpPointProcess {L : ℝ → ℝ} (hL : IsLevyTail L) (t : ℝ) :
    Measurable (jumpPointProcess L t) := by
  refine Measure.measurable_measure.mpr fun s hs ↦ ?_
  have hev (e : ℕ → ℝ) : jumpPointProcess L t e s =
      ∑' k : ℕ, s.indicator 1 (levyTailInv L (expArrival e k / t)) := by
    rw [jumpPointProcess, Measure.sum_apply _ hs]
    exact tsum_congr fun k ↦ Measure.dirac_apply' _ hs
  simp_rw [hev]
  exact Measurable.tsum fun k ↦ (measurable_const.indicator hs).comp
    (hL.measurable_levyTailInv.comp ((measurable_expArrival k).div measurable_const))

private lemma measurable_jumpTotal {L : ℝ → ℝ} (hL : IsLevyTail L) :
    Measurable fun p : ℝ × (ℕ → ℝ) ↦ jumpTotal L p.1 p.2 :=
  measurable_tsum_nonneg
    (fun k ↦ hL.measurable_levyTailInv.comp
      ((measurable_expArrival k |>.comp measurable_snd).div measurable_fst))
    (fun _ _ ↦ hL.levyTailInv_nonneg _)

private lemma isPoissonRandomMeasure_jumpPointProcess {L : ℝ → ℝ} (hL : IsLevyTail L)
    {t : ℝ} (ht : 0 < t) :
    IsPoissonRandomMeasure (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1)
      (jumpPointProcess L t) (ENNReal.ofReal t • levyTailMeasure L) := by
  let ψ : ℝ → ℝ := fun y ↦ levyTailInv L (y / t)
  have hψ : Measurable ψ := hL.measurable_levyTailInv.comp (measurable_id.div measurable_const)
  have hmap := isPoissonRandomMeasure_expArrival.map hψ
  have hmeas_eq : (fun e : ℕ → ℝ ↦
        (Measure.sum fun n : ℕ ↦ Measure.dirac (expArrival e n)).map ψ) =
      jumpPointProcess L t := by
    ext e s hs
    rw [Measure.map_apply hψ hs, Measure.sum_apply _ (hψ hs), jumpPointProcess,
      Measure.sum_apply _ hs]
    exact tsum_congr fun n ↦ by rw [Measure.dirac_apply' _ (hψ hs), Measure.dirac_apply' _ hs]; rfl
  have hdiv_map : ((volume : Measure ℝ).restrict (Ioi 0)).map (fun y : ℝ ↦ y / t) =
      ENNReal.ofReal t • (volume : Measure ℝ).restrict (Ioi 0) := by
    have heq_mul : (fun y : ℝ ↦ y / t) = (t⁻¹ * ·) := funext fun y ↦ by rw [div_eq_inv_mul]
    rw [heq_mul]
    ext s hs
    have hpre : (t⁻¹ * ·) ⁻¹' s ∩ Ioi (0 : ℝ) = (t⁻¹ * ·) ⁻¹' (s ∩ Ioi 0) := by
      ext y; simp only [mem_inter_iff, mem_preimage, mem_Ioi]
      exact ⟨fun ⟨hys, hy⟩ ↦ ⟨hys, mul_pos (inv_pos.mpr ht) hy⟩,
        fun ⟨hys, hy⟩ ↦ ⟨hys, pos_of_mul_pos_right hy (inv_nonneg.mpr ht.le)⟩⟩
    rw [Measure.map_apply (measurable_const_mul t⁻¹) hs, Measure.restrict_apply' measurableSet_Ioi,
      hpre, ← Measure.map_apply (measurable_const_mul t⁻¹) (hs.inter measurableSet_Ioi),
      Real.map_volume_mul_left (inv_ne_zero ht.ne'), smul_apply, smul_eq_mul, smul_apply,
      smul_eq_mul, Measure.restrict_apply' measurableSet_Ioi, inv_inv, abs_of_pos ht]
  have hint_eq : ((volume : Measure ℝ).restrict (Ioi 0)).map ψ =
      ENNReal.ofReal t • levyTailMeasure L := by
    have hm_div : Measurable fun y : ℝ ↦ y / t := by fun_prop
    have hcomp : ψ = levyTailInv L ∘ fun y : ℝ ↦ y / t := rfl
    rw [hcomp, ← Measure.map_map hL.measurable_levyTailInv hm_div,
      hdiv_map, Measure.map_smul, levyTailMeasure_def]
    exact hL.measurable_levyTailInv.aemeasurable
  rwa [hmeas_eq, hint_eq] at hmap

private lemma laplaceFunctional_jumpPointProcess {L : ℝ → ℝ} (hL : IsLevyTail L)
    {t : ℝ} (ht : 0 < t) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1).laplaceFunctional (jumpPointProcess L t) f =
      (ENNReal.expNeg (ENNReal.ofReal t *
        ∫⁻ u, 1 - (ENNReal.expNeg (f u) : ℝ≥0∞) ∂levyTailMeasure L) : ℝ≥0∞) := by
  rw [(isPoissonRandomMeasure_jumpPointProcess hL ht).laplaceFunctional_eq_expNeg hf,
    lintegral_smul_measure, smul_eq_mul]

private def rankedAtoms (η : Measure ℝ) (n : ℕ) : ℝ :=
  sSup (insert 0 {a : ℝ | (n + 1 : ℝ≥0∞) ≤ η (Ici a)})

private lemma measurable_rankedAtoms (n : ℕ) :
    Measurable fun η : Measure ℝ ↦ rankedAtoms η n := by
  refine measurable_of_Ioi fun r ↦ ?_
  let S (η : Measure ℝ) : Set ℝ := {a : ℝ | (n + 1 : ℝ≥0∞) ≤ η (Ici a)}
  have hrat_mem (η : Measure ℝ) {a : ℝ} (ha : a ∈ S η) (hra : r < a) :
      ∃ q' : ℚ, r < (q' : ℝ) ∧ (q' : ℝ) ∈ S η := by
    obtain ⟨q', hq1, hq2⟩ := exists_rat_btwn hra
    exact ⟨q', hq1, ha.trans (measure_mono (Ici_subset_Ici.mpr hq2.le))⟩
  have hbdd_iff (η : Measure ℝ) :
      BddAbove (insert (0 : ℝ) (S η)) ↔ ∃ N : ℕ, η (Ici (N : ℝ)) < (n + 1 : ℝ≥0∞) := by
    constructor
    · rintro ⟨M, hM⟩
      obtain ⟨N, hN⟩ := exists_nat_gt M
      refine ⟨N, lt_of_not_ge fun hge ↦ ?_⟩
      linarith [hM (Or.inr hge : (N : ℝ) ∈ insert (0 : ℝ) (S η))]
    · rintro ⟨N, hN⟩
      refine ⟨max 0 (N : ℝ), fun a ha ↦ ?_⟩
      rcases ha with rfl | ha
      · exact le_max_left _ _
      · by_contra! hgt
        exact not_lt_of_ge
          (ha.trans (measure_mono (Ici_subset_Ici.mpr ((le_max_right _ _).trans hgt.le)))) hN
  have heq_set : {η : Measure ℝ | r < rankedAtoms η n} =
      if r < 0 then univ else
        (⋃ N : ℕ, {η : Measure ℝ | η (Ici (N : ℝ)) < (n + 1 : ℝ≥0∞)}) ∩
          (⋃ q' : ℚ, ⋃ (_ : r < (q' : ℝ)),
            {η : Measure ℝ | (n + 1 : ℝ≥0∞) ≤ η (Ici (q' : ℝ))}) := by
    split_ifs with hr0
    · ext η; simp only [mem_ofPred_eq, mem_univ, iff_true, rankedAtoms]
      by_cases hbdd : BddAbove (insert (0 : ℝ) (S η))
      · exact hr0.trans_le (le_csSup hbdd (mem_insert 0 _))
      · rw [Real.sSup_of_not_bddAbove hbdd]; exact hr0
    · push Not at hr0
      ext η
      simp only [mem_ofPred_eq, mem_inter_iff, mem_iUnion, rankedAtoms]
      constructor
      · intro hlt
        have hbdd : BddAbove (insert (0 : ℝ) (S η)) := by
          by_contra hnb
          rw [Real.sSup_of_not_bddAbove hnb] at hlt
          linarith
        refine ⟨(hbdd_iff η).mp hbdd, ?_⟩
        obtain ⟨a, ha, hra⟩ := (lt_csSup_iff hbdd (insert_nonempty 0 _)).mp hlt
        rcases ha with rfl | ha
        · linarith
        · simpa [S] using hrat_mem η ha hra
      · rintro ⟨hbdd_ex, q', hq1, hq2⟩
        exact lt_csSup_of_lt ((hbdd_iff η).mpr hbdd_ex) (Or.inr hq2) hq1
  change MeasurableSet {η : Measure ℝ | r < rankedAtoms η n}
  rw [heq_set]
  split_ifs
  · exact MeasurableSet.univ
  · exact (MeasurableSet.iUnion fun N ↦
        measurableSet_lt (Measure.measurable_coe measurableSet_Ici) measurable_const).inter
      (MeasurableSet.iUnion fun q' ↦ MeasurableSet.iUnion fun _ ↦
        measurableSet_le measurable_const (Measure.measurable_coe measurableSet_Ici))

private lemma sum_dirac_Ici_of_strictAnti {a : ℕ → ℝ} (ha_pos : ∀ k, 0 < a k)
    (ha_lim : Tendsto a atTop (𝓝 0)) {r : ℝ} (hr : 0 < r) :
    (Measure.sum fun k : ℕ ↦ Measure.dirac (a k)) (Ici r) =
      ((Finset.filter (fun k ↦ r ≤ a k)
        (Finset.range (Classical.choose (Metric.tendsto_atTop.mp ha_lim r hr)))).card : ℝ≥0∞) := by
  let N := Classical.choose (Metric.tendsto_atTop.mp ha_lim r hr)
  have hN : ∀ k ≥ N, dist (a k) 0 < r :=
    Classical.choose_spec (Metric.tendsto_atTop.mp ha_lim r hr)
  rw [Measure.sum_apply _ measurableSet_Ici]
  have hterm (k : ℕ) : Measure.dirac (a k) (Ici r) =
      if r ≤ a k then (1 : ℝ≥0∞) else 0 := by
    rw [Measure.dirac_apply' _ measurableSet_Ici]
    by_cases h : r ≤ a k <;> simp [h]
  simp_rw [hterm]
  rw [tsum_eq_sum (s := Finset.range N) fun k hk ↦ ?_]
  · rw [Finset.sum_boole, Finset.card_filter]
  · have hge : N ≤ k := not_lt.mp (Finset.mem_range.not.mp hk)
    have hlt := hN k hge
    rw [Real.dist_eq, sub_zero, abs_of_pos (ha_pos k)] at hlt
    simp [not_le.mpr hlt]

private lemma rankedAtoms_sum_dirac {a : ℕ → ℝ} (ha_pos : ∀ k, 0 < a k)
    (ha_anti : StrictAnti a) (ha_lim : Tendsto a atTop (𝓝 0)) (n : ℕ) :
    rankedAtoms (Measure.sum fun k : ℕ ↦ Measure.dirac (a k)) n = a n := by
  let η := Measure.sum fun k : ℕ ↦ Measure.dirac (a k)
  let S : Set ℝ := {r : ℝ | (n + 1 : ℝ≥0∞) ≤ η (Ici r)}
  have h_le_of_mem {r : ℝ} (hr : r ∈ S) : r ≤ a n := by
    by_contra! hgt
    have hr_pos : 0 < r := (ha_pos n).trans hgt
    change (n + 1 : ℝ≥0∞) ≤ η (Ici r) at hr
    rw [show η (Ici r) = _ from sum_dirac_Ici_of_strictAnti ha_pos ha_lim hr_pos] at hr
    let N := Classical.choose (Metric.tendsto_atTop.mp ha_lim r hr_pos)
    let F := Finset.filter (fun k ↦ r ≤ a k) (Finset.range N)
    have hcard : n + 1 ≤ F.card := by exact_mod_cast hr
    have hsub : F ⊆ Finset.range n := by
      intro k hk
      have hkr : r ≤ a k := (Finset.mem_filter.mp hk).2
      rw [Finset.mem_range]; by_contra! hge
      linarith [ha_anti.antitone hge]
    have hle_card := Finset.card_le_card hsub
    rw [Finset.card_range] at hle_card
    omega
  have hmem_self : a n ∈ S := by
    have hpos := ha_pos n
    change (n + 1 : ℝ≥0∞) ≤ η (Ici (a n))
    rw [sum_dirac_Ici_of_strictAnti ha_pos ha_lim hpos]
    let N := Classical.choose (Metric.tendsto_atTop.mp ha_lim (a n) hpos)
    have hN := Classical.choose_spec (Metric.tendsto_atTop.mp ha_lim (a n) hpos)
    let F := Finset.filter (fun k ↦ a n ≤ a k) (Finset.range N)
    have hsub : Finset.range (n + 1) ⊆ F := by
      intro k hk
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ha_anti.antitone hkn⟩
      by_contra! hge
      have hlt := hN k hge
      rw [Real.dist_eq, sub_zero, abs_of_pos (ha_pos k)] at hlt
      linarith [ha_anti.antitone hkn]
    have hle := Finset.card_le_card hsub
    rw [Finset.card_range] at hle
    exact_mod_cast hle
  have hbdd : BddAbove (insert (0 : ℝ) S) :=
    ⟨a n, fun r hr ↦ hr.elim (fun h ↦ h ▸ (ha_pos n).le) h_le_of_mem⟩
  exact le_antisymm
    (csSup_le (insert_nonempty 0 S) fun r hr ↦ hr.elim (fun h ↦ h ▸ (ha_pos n).le) h_le_of_mem)
    (le_csSup hbdd (Or.inr hmem_self))

private lemma rankedAtoms_map_mul {s : ℝ} (hs : 0 < s) (η : Measure ℝ) (n : ℕ) :
    rankedAtoms (η.map (s * ·)) n = s * rankedAtoms η n := by
  let S : Set ℝ := {b : ℝ | (n + 1 : ℝ≥0∞) ≤ η (Ici b)}
  let S' : Set ℝ := {a : ℝ | (n + 1 : ℝ≥0∞) ≤ (η.map (s * ·)) (Ici a)}
  have hmem_iff (a : ℝ) : a ∈ S' ↔ a / s ∈ S := by
    change (n + 1 : ℝ≥0∞) ≤ (η.map (s * ·)) (Ici a) ↔ (n + 1 : ℝ≥0∞) ≤ η (Ici (a / s))
    rw [Measure.map_apply (measurable_const_mul s) measurableSet_Ici]
    have hpre : (s * ·) ⁻¹' Ici a = Ici (a / s) := by
      ext b; simp [mem_preimage, mem_Ici, div_le_iff₀' hs]
    rw [hpre]
  have himg : ∀ b ∈ insert (0 : ℝ) S, s * b ∈ insert (0 : ℝ) S' := by
    rintro b (rfl | hb)
    · simp
    · right; rwa [hmem_iff, mul_div_cancel_left₀ _ hs.ne']
  have hpre_mem : ∀ a ∈ insert (0 : ℝ) S', a / s ∈ insert (0 : ℝ) S := by
    rintro a (rfl | ha)
    · simp [zero_div]
    · right; exact (hmem_iff a).mp ha
  by_cases hbdd : BddAbove (insert (0 : ℝ) S)
  · have hbdd' : BddAbove (insert (0 : ℝ) S') := by
      obtain ⟨M, hM⟩ := hbdd
      refine ⟨s * M, fun a ha ↦ ?_⟩
      have hdiv := hM (hpre_mem a ha)
      rw [div_le_iff₀' hs] at hdiv
      exact hdiv
    refine le_antisymm ?_ ?_
    · refine csSup_le (insert_nonempty 0 S') fun a ha ↦ ?_
      have hle := le_csSup hbdd (hpre_mem a ha)
      rwa [div_le_iff₀' hs] at hle
    · rw [← le_div_iff₀' hs]
      refine csSup_le (insert_nonempty 0 S) fun b hb ↦ ?_
      rw [le_div_iff₀' hs]
      exact le_csSup hbdd' (himg b hb)
  · have hnb' : ¬ BddAbove (insert (0 : ℝ) S') := by
      rintro ⟨M', hM'⟩
      refine hbdd ⟨M' / s, fun b hb ↦ ?_⟩
      rw [le_div_iff₀' hs]
      exact hM' (himg b hb)
    simp only [rankedAtoms]
    change sSup (insert 0 S') = s * sSup (insert 0 S)
    rw [Real.sSup_of_not_bddAbove hnb', Real.sSup_of_not_bddAbove hbdd, mul_zero]

private def massOf (η : Measure ℝ) : ℝ :=
  (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal u ∂η).toReal

private lemma measurable_massOf : Measurable massOf := by
  have heq : massOf = fun η : Measure ℝ ↦
      (∫⁻ u, (Ioi (0 : ℝ)).indicator ENNReal.ofReal u ∂η).toReal := by
    ext η; rw [massOf, ← lintegral_indicator measurableSet_Ioi]
  rw [heq]
  exact ENNReal.measurable_toReal.comp
    (Measure.measurable_lintegral (ENNReal.measurable_ofReal.indicator measurableSet_Ioi))

private lemma massOf_sum_dirac {a : ℕ → ℝ} (ha_pos : ∀ k, 0 < a k) (hsum : Summable a) :
    massOf (Measure.sum fun k : ℕ ↦ Measure.dirac (a k)) = ∑' k, a k := by
  rw [massOf, ← lintegral_indicator measurableSet_Ioi, lintegral_sum_measure]
  have hterm (k : ℕ) :
      ∫⁻ u, (Ioi (0 : ℝ)).indicator ENNReal.ofReal u ∂Measure.dirac (a k) =
        ENNReal.ofReal (a k) := by
    rw [lintegral_dirac' _ (ENNReal.measurable_ofReal.indicator measurableSet_Ioi),
      indicator_of_mem (mem_Ioi.mpr (ha_pos k))]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ (ha_pos k).le) hsum,
    ENNReal.toReal_ofReal (tsum_nonneg fun k ↦ (ha_pos k).le)]

private lemma massOf_map_mul {s : ℝ} (hs : 0 < s) (η : Measure ℝ) :
    massOf (η.map (s * ·)) = s * massOf η := by
  have hind (b : ℝ) :
      (Ioi (0 : ℝ)).indicator ENNReal.ofReal (s * b) =
        ENNReal.ofReal s * (Ioi (0 : ℝ)).indicator ENNReal.ofReal b := by
    by_cases hb : 0 < b
    · have hsb : 0 < s * b := mul_pos hs hb
      rw [indicator_of_mem (mem_Ioi.mpr hsb), indicator_of_mem (mem_Ioi.mpr hb),
        ENNReal.ofReal_mul hs.le]
    · have hsb : ¬ (0 < s * b) := fun h ↦ hb (pos_of_mul_pos_right h hs.le)
      rw [indicator_of_notMem (by simpa using hsb), indicator_of_notMem (by simpa using hb),
        mul_zero]
  rw [massOf, massOf, ← lintegral_indicator measurableSet_Ioi,
    ← lintegral_indicator measurableSet_Ioi,
    lintegral_map (ENNReal.measurable_ofReal.indicator measurableSet_Ioi) (measurable_const_mul s)]
  simp_rw [hind]
  rw [lintegral_const_mul _ (ENNReal.measurable_ofReal.indicator measurableSet_Ioi),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hs.le]

private def atomWeights (η : Measure ℝ) (m : ℕ) : ℝ :=
  rankedAtoms η m / massOf η

private lemma measurable_atomWeights_pi : Measurable atomWeights :=
  measurable_pi_iff.mpr fun m ↦ (measurable_rankedAtoms m).div measurable_massOf

private lemma atomWeights_map_mul {s : ℝ} (hs : 0 < s) (η : Measure ℝ) :
    atomWeights (η.map (s * ·)) = atomWeights η := by
  ext m
  simp only [atomWeights, rankedAtoms_map_mul hs, massOf_map_mul hs]
  exact mul_div_mul_left _ _ hs.ne'

private lemma measurable_measureMap {g : ℝ → ℝ} (hg : Measurable g) :
    Measurable fun η : Measure ℝ ↦ η.map g := by
  refine Measure.measurable_measure.mpr fun s hs ↦ ?_
  simp_rw [Measure.map_apply hg hs]
  exact Measure.measurable_coe (hg hs)

private lemma map_jumpPointProcess_genGamma_eq_withDensity {α t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) :
    let P_E := Measure.infinitePi fun _ : ℕ ↦ expMeasure (1 : ℝ)
    let c₀ := (Real.Gamma (1 - α))⁻¹
    P_E.map (jumpPointProcess (genGammaLevyTail α) t) =
      (P_E.map (jumpPointProcess (alphaStableLevyTail α) (c₀ * t))).withDensity
        fun η ↦ ENNReal.ofReal (Real.exp t * Real.exp (-massOf η)) := by
  intro P_E c₀
  let _ : ∀ _ : ℕ, IsProbabilityMeasure (expMeasure (1 : ℝ)) := fun _ ↦ isProbabilityMeasure_expOne
  let L := genGammaLevyTail α
  let L_st := alphaStableLevyTail α
  have hL := isLevyTail_genGammaLevyTail hα0 hα1
  have hL_st := isLevyTail_alphaStableLevyTail hα0 hα1
  have hΓ : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hc₀ : 0 < c₀ := inv_pos.mpr hΓ
  have hct : 0 < c₀ * t := mul_pos hc₀ ht
  let ρ : Measure ℝ → ℝ≥0∞ := fun η ↦ ENNReal.ofReal (Real.exp t * Real.exp (-massOf η))
  have hρ_meas : Measurable ρ :=
    ENNReal.measurable_ofReal.comp
      (measurable_const.mul (Real.continuous_exp.measurable.comp measurable_massOf.neg))
  let ν : Measure (Measure ℝ) := (P_E.map (jumpPointProcess L_st (c₀ * t))).withDensity ρ
  have hprm_gg := isPoissonRandomMeasure_jumpPointProcess hL ht
  have hprm_ν : IsPoissonRandomMeasure ν id (ENNReal.ofReal t • levyTailMeasure L) := by
    refine isPoissonRandomMeasure_of_laplaceFunctional measurable_id fun f hf ↦ ?_
    rw [Measure.laplaceFunctional_def]
    have hfun_meas : Measurable fun η : Measure ℝ ↦ (ENNReal.expNeg (∫⁻ x, f x ∂η) : ℝ≥0∞) :=
      measurable_coe_nnreal_ennreal.comp
        (ENNReal.measurable_expNeg.comp (Measure.measurable_lintegral hf))
    dsimp only [ν]
    simp only [id_eq]
    have hm_mul : Measurable fun η : Measure ℝ ↦ ρ η * (ENNReal.expNeg (∫⁻ x, f x ∂η) : ℝ≥0∞) :=
      hρ_meas.mul hfun_meas
    rw [lintegral_withDensity_eq_lintegral_mul _ hρ_meas hfun_meas]
    dsimp only [Pi.mul_apply]
    rw [lintegral_map hm_mul (measurable_jumpPointProcess hL_st (c₀ * t))]
    let indPos : ℝ → ℝ≥0∞ := (Ioi (0 : ℝ)).indicator ENNReal.ofReal
    have hind_meas : Measurable indPos := ENNReal.measurable_ofReal.indicator measurableSet_Ioi
    let g : ℝ → ℝ≥0∞ := fun x ↦ indPos x + f x
    have hg_meas : Measurable g := hind_meas.add hf
    have hae_sum : ∀ᵐ e ∂P_E,
        Summable fun k : ℕ ↦ levyTailInv L_st (expArrival e k / (c₀ * t)) := by
      filter_upwards [ae_tendsto_expArrival_div_atTop] with e hdiv
      exact hL_st.summable_levyTailInv_div_of_summable_nat
        (summable_levyTailInv_alphaStableLevyTail hα0 hα1) hct hdiv
    have hae_eq :
        (fun e : ℕ → ℝ ↦
          ρ (jumpPointProcess L_st (c₀ * t) e) *
            (ENNReal.expNeg (∫⁻ x, f x ∂jumpPointProcess L_st (c₀ * t) e) : ℝ≥0∞)) =ᵐ[P_E]
        fun e : ℕ → ℝ ↦
          ENNReal.ofReal (Real.exp t) *
            (ENNReal.expNeg (∫⁻ x, g x ∂jumpPointProcess L_st (c₀ * t) e) : ℝ≥0∞) := by
      filter_upwards [ae_pos_expArrival, hae_sum] with e he_pos he_sum
      let a : ℕ → ℝ := fun k ↦ levyTailInv L_st (expArrival e k / (c₀ * t))
      have ha_pos (k : ℕ) : 0 < a k := hL_st.levyTailInv_pos (div_pos (expArrival_pos he_pos k) hct)
      have hmass_eq : massOf (jumpPointProcess L_st (c₀ * t) e) = ∑' k, a k :=
        massOf_sum_dirac ha_pos he_sum
      have hint_ind :
          ∫⁻ x, indPos x ∂jumpPointProcess L_st (c₀ * t) e = ENNReal.ofReal (∑' k, a k) := by
        rw [jumpPointProcess, lintegral_sum_measure]
        have hterm (k : ℕ) : ∫⁻ x, indPos x ∂Measure.dirac (a k) = ENNReal.ofReal (a k) := by
          rw [lintegral_dirac' _ hind_meas]
          exact indicator_of_mem (mem_Ioi.mpr (ha_pos k)) ENNReal.ofReal
        rw [tsum_congr hterm]
        exact (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ (ha_pos k).le) he_sum).symm
      have hexp_mass :
          ENNReal.ofReal (Real.exp (-massOf (jumpPointProcess L_st (c₀ * t) e))) =
            (ENNReal.expNeg (∫⁻ x, indPos x ∂jumpPointProcess L_st (c₀ * t) e) : ℝ≥0∞) := by
        have hsnn : 0 ≤ ∑' k, a k := tsum_nonneg fun k ↦ (ha_pos k).le
        rw [hmass_eq, hint_ind, ENNReal.ofReal_eq_coe_nnreal hsnn, ENNReal.expNeg_coe,
          ENNReal.ofReal_eq_coe_nnreal (Real.exp_nonneg _)]
        congr 1; ext; simp [Real.coe_toNNReal _ (Real.exp_nonneg _)]
      dsimp only [ρ]
      rw [ENNReal.ofReal_mul (Real.exp_pos t).le, mul_assoc, hexp_mass, ← ENNReal.coe_mul,
        ← ENNReal.expNeg_add, ← lintegral_add_left hind_meas]
    have hm_exp_g : Measurable fun e : ℕ → ℝ ↦
        (ENNReal.expNeg (∫⁻ x, g x ∂jumpPointProcess L_st (c₀ * t) e) : ℝ≥0∞) :=
      measurable_coe_nnreal_ennreal.comp
        (ENNReal.measurable_expNeg.comp ((Measure.measurable_lintegral hg_meas).comp
          (measurable_jumpPointProcess hL_st (c₀ * t))))
    rw [lintegral_congr_ae hae_eq, lintegral_const_mul _ hm_exp_g]
    have hlap_st := laplaceFunctional_jumpPointProcess hL_st hct hg_meas
    rw [Measure.laplaceFunctional_def] at hlap_st
    rw [hlap_st]
    have hdecomp :
        ∫⁻ u, 1 - (ENNReal.expNeg (g u) : ℝ≥0∞) ∂levyTailMeasure L_st =
          ENNReal.ofReal (Real.Gamma (1 - α)) +
            ∫⁻ u, ENNReal.ofReal (if 0 < u then Real.exp (-u) else 0) *
                (1 - (ENNReal.expNeg (f u) : ℝ≥0∞)) ∂levyTailMeasure L_st := by
      have hcompl : levyTailMeasure L_st (Ioi (0 : ℝ))ᶜ = 0 := by
        rw [compl_Ioi]; exact hL_st.levyTailMeasure_Iic_zero
      have hsub_ae :
          (fun u : ℝ ↦ 1 - (ENNReal.expNeg (g u) : ℝ≥0∞)) =ᵐ[levyTailMeasure L_st]
            fun u : ℝ ↦
              ENNReal.ofReal (1 - Real.exp (-1 * u)) +
                ENNReal.ofReal (if 0 < u then Real.exp (-u) else 0) *
                  (1 - (ENNReal.expNeg (f u) : ℝ≥0∞)) := by
        filter_upwards [mem_ae_iff.mpr hcompl] with u (hu : 0 < u)
        have hind_u : indPos u = ENNReal.ofReal u :=
          indicator_of_mem (mem_Ioi.mpr hu) ENNReal.ofReal
        have hexp_u :
            (ENNReal.expNeg (ENNReal.ofReal u) : ℝ≥0∞) = ENNReal.ofReal (Real.exp (-u)) := by
          rw [ENNReal.ofReal_eq_coe_nnreal hu.le, ENNReal.expNeg_coe,
            ENNReal.ofReal_eq_coe_nnreal (Real.exp_nonneg _)]
          congr 1; ext; simp [Real.coe_toNNReal _ (Real.exp_nonneg _)]
        have h1_u : (1 : ℝ≥0∞) - ENNReal.ofReal (Real.exp (-u)) =
            ENNReal.ofReal (1 - Real.exp (-1 * u)) := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (Real.exp_nonneg _), neg_one_mul]
        dsimp only [g]
        rw [hind_u, ENNReal.expNeg_add, ENNReal.coe_mul, hexp_u, ite_eq_left hu, ← h1_u]
        let a : ℝ≥0 := ENNReal.expNeg (f u)
        let b : ℝ≥0 := ⟨Real.exp (-u), Real.exp_nonneg _⟩
        have ha1 : a ≤ 1 := ENNReal.expNeg_le_one (f u)
        have hb1 : b ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have hba1 : b * a ≤ 1 :=
          (mul_le_mul_of_nonneg_right hb1 a.2).trans ((one_mul a).le.trans ha1)
        have hid : (1 : ℝ≥0) - b * a = (1 - b) + b * (1 - a) := by
          ext
          rw [NNReal.coe_add, NNReal.coe_sub hba1, NNReal.coe_sub hb1, NNReal.coe_mul,
            NNReal.coe_mul, NNReal.coe_sub ha1, NNReal.coe_one]
          ring
        have hcoe_b : ENNReal.ofReal (Real.exp (-u)) = (b : ℝ≥0∞) :=
          ENNReal.ofReal_eq_coe_nnreal (Real.exp_nonneg _)
        rw [hcoe_b]
        simpa only [ENNReal.coe_add, ENNReal.coe_sub, ENNReal.coe_mul, ENNReal.coe_one] using
          congrArg (ENNReal.ofNNReal ·) hid
      have hterm1 : Measurable fun u : ℝ ↦ ENNReal.ofReal (1 - Real.exp (-1 * u)) :=
        ENNReal.measurable_ofReal.comp
          (measurable_const.sub (Real.continuous_exp.measurable.comp
            (measurable_const.mul measurable_id)))
      rw [lintegral_congr_ae hsub_ae, lintegral_add_left hterm1]
      congr 1
      simpa using lintegral_one_sub_exp_alphaStableLevyTail hα0 hα1 zero_le_one
    have hltm_rel :
        (ENNReal.ofReal (c₀ * t) *
          ∫⁻ u, ENNReal.ofReal (if 0 < u then Real.exp (-u) else 0) *
            (1 - (ENNReal.expNeg (f u) : ℝ≥0∞)) ∂levyTailMeasure L_st) =
          ∫⁻ x, 1 - (ENNReal.expNeg (f x) : ℝ≥0∞) ∂(ENNReal.ofReal t • levyTailMeasure L) := by
      let w_den : ℝ → ℝ≥0∞ := fun u ↦ ENNReal.ofReal (c₀ * if 0 < u then Real.exp (-u) else 0)
      have hm_w : Measurable w_den := ENNReal.measurable_ofReal.comp
        (measurable_const.mul (Measurable.ite measurableSet_Ioi
          (Real.continuous_exp.measurable.comp measurable_neg) measurable_const))
      have hm_st_den : Measurable fun u : ℝ ↦
          ENNReal.ofReal (if 0 < u then α * u ^ (-α - 1) else 0) :=
        ENNReal.measurable_ofReal.comp (Measurable.ite measurableSet_Ioi (by fun_prop)
          measurable_const)
      have hden_eq : (levyTailMeasure L_st).withDensity w_den = levyTailMeasure L := by
        rw [levyTailMeasure_alphaStableLevyTail hα0 hα1, levyTailMeasure_genGammaLevyTail hα0 hα1,
          ← withDensity_mul _ hm_st_den hm_w]
        refine congrArg (volume.withDensity ·) (funext fun u ↦ ?_)
        dsimp only [Pi.mul_apply, w_den]
        by_cases hu : 0 < u
        · rw [ite_eq_left hu, ite_eq_left hu, ite_eq_left hu, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; dsimp [c₀]; ring_nf
        · simp [hu]
      have hmul_c0 (u : ℝ) :
          ENNReal.ofReal c₀ * ENNReal.ofReal (if 0 < u then Real.exp (-u) else 0) = w_den u :=
        (ENNReal.ofReal_mul hc₀.le).symm
      let h_f : ℝ → ℝ≥0∞ := fun u ↦ 1 - (ENNReal.expNeg (f u) : ℝ≥0∞)
      have hm_hf : Measurable h_f := measurable_const.sub
        (measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp hf))
      have hm_prod : Measurable fun u : ℝ ↦
          ENNReal.ofReal (if 0 < u then Real.exp (-u) else 0) * h_f u :=
        (ENNReal.measurable_ofReal.comp (Measurable.ite measurableSet_Ioi
          (Real.continuous_exp.measurable.comp measurable_neg) measurable_const)).mul hm_hf
      rw [lintegral_smul_measure, smul_eq_mul, ← hden_eq,
        lintegral_withDensity_eq_lintegral_mul _ hm_w hm_hf]
      dsimp only [Pi.mul_apply, h_f]
      rw [ENNReal.ofReal_mul hc₀.le, mul_comm (ENNReal.ofReal c₀) (ENNReal.ofReal t),
        mul_assoc (ENNReal.ofReal t)]
      congr 1
      rw [← lintegral_const_mul _ hm_prod]
      refine lintegral_congr fun u ↦ ?_
      rw [← mul_assoc, hmul_c0 u]
    rw [hdecomp, mul_add, ← ENNReal.ofReal_mul (mul_pos hc₀ ht).le,
      show c₀ * t * Real.Gamma (1 - α) = t by dsimp [c₀]; field_simp [hΓ.ne'],
      hltm_rel, ENNReal.expNeg_add, ENNReal.coe_mul, ← mul_assoc]
    have hcancel :
        ENNReal.ofReal (Real.exp t) * (ENNReal.expNeg (ENNReal.ofReal t) : ℝ≥0∞) = 1 := by
      rw [ENNReal.ofReal_eq_coe_nnreal ht.le, ENNReal.expNeg_coe,
        ENNReal.ofReal_eq_coe_nnreal (Real.exp_nonneg _), ← ENNReal.coe_mul, ← ENNReal.coe_one,
        ENNReal.coe_inj]
      ext
      simp [Real.coe_toNNReal _ (Real.exp_nonneg _), ← Real.exp_add]
    rw [hcancel, one_mul]
  simpa only [Measure.map_id] using hprm_gg.map_eq hprm_ν

private lemma map_jumpPointProcess_alphaStable_eq_map {α s : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hs : 0 < s) :
    let P_E := Measure.infinitePi fun _ : ℕ ↦ expMeasure (1 : ℝ)
    P_E.map (jumpPointProcess (alphaStableLevyTail α) s) =
      (P_E.map (jumpPointProcess (alphaStableLevyTail α) 1)).map
        (fun η : Measure ℝ ↦ η.map (s ^ (1 / α) * ·)) := by
  intro P_E
  let _ : ∀ _ : ℕ, IsProbabilityMeasure (expMeasure (1 : ℝ)) := fun _ ↦ isProbabilityMeasure_expOne
  let L_st := alphaStableLevyTail α
  have hL_st := isLevyTail_alphaStableLevyTail hα0 hα1
  have hm_map : Measurable fun η : Measure ℝ ↦ η.map (s ^ (1 / α) * ·) :=
    measurable_measureMap (measurable_const_mul _)
  rw [Measure.map_map hm_map (measurable_jumpPointProcess hL_st 1)]
  refine Measure.map_congr ?_
  filter_upwards [ae_pos_expArrival] with e he
  ext A hA
  rw [Function.comp_apply, Measure.map_apply (measurable_const_mul _) hA,
    jumpPointProcess, jumpPointProcess,
    Measure.sum_apply _ hA, Measure.sum_apply _ (measurable_const_mul _ hA)]
  refine tsum_congr fun k ↦ ?_
  have hk := expArrival_pos he k
  have hterm : s ^ (1 / α) * levyTailInv L_st (expArrival e k / 1) =
      levyTailInv L_st (expArrival e k / s) := by
    rw [div_one, levyTailInv_alphaStableLevyTail hα0 hα1 hk,
      levyTailInv_alphaStableLevyTail hα0 hα1 (div_pos hk hs),
      Real.div_rpow hk.le hs.le, div_eq_mul_inv (expArrival e k ^ (-1 / α)),
      ← Real.rpow_neg hs.le, neg_div, neg_neg, mul_comm]
  rw [Measure.dirac_apply' _ hA, Measure.dirac_apply' _ (measurable_const_mul _ hA), ← hterm]
  rfl

private lemma lintegral_prod_jumpTotal_pkGammaWeight_genGamma {α θ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hθ : 0 < θ)
    {F : ℝ → ℝ≥0∞} (hF : Measurable F) {G : (ℕ → ℝ) → ℝ≥0∞} (hG : Measurable G) :
    let P_T := gammaMeasure (θ / α) 1
    let P_E := Measure.infinitePi fun _ : ℕ ↦ expMeasure (1 : ℝ)
    let L := genGammaLevyTail α
    let μ₀ := P_E.map (jumpPointProcess (alphaStableLevyTail α) 1)
    let c₀ := (Real.Gamma (1 - α))⁻¹
    ∫⁻ p, F (jumpTotal L p.1 p.2) * G (pkGammaWeight L p) ∂(P_T.prod P_E) =
      ENNReal.ofReal (α * c₀ ^ (-θ / α) / Real.Gamma (θ / α)) *
        (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u ^ (θ - 1) * Real.exp (-u)) * F u) *
        (∫⁻ η, ENNReal.ofReal ((massOf η) ^ (-θ)) * G (atomWeights η) ∂μ₀) := by
  intro P_T P_E L μ₀ c₀
  let r := θ / α
  have hr : 0 < r := div_pos hθ hα0
  let _ : ∀ _ : ℕ, IsProbabilityMeasure (expMeasure (1 : ℝ)) := fun _ ↦ isProbabilityMeasure_expOne
  let _ : IsProbabilityMeasure P_T := isProbabilityMeasure_gammaMeasure hr one_pos
  have hL := isLevyTail_genGammaLevyTail hα0 hα1
  have hL_st := isLevyTail_alphaStableLevyTail hα0 hα1
  have hΓα : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hΓr : 0 < Real.Gamma r := Real.Gamma_pos_of_pos hr
  have hc₀ : 0 < c₀ := inv_pos.mpr hΓα
  have hae_good := ae_good_pkGamma hr hL (summable_levyTailInv_genGammaLevyTail hα0 hα1)
  have hae_lhs :
      (fun p : ℝ × (ℕ → ℝ) ↦ F (jumpTotal L p.1 p.2) * G (pkGammaWeight L p)) =ᵐ[P_T.prod P_E]
        fun p ↦ F (massOf (jumpPointProcess L p.1 p.2)) *
          G (atomWeights (jumpPointProcess L p.1 p.2)) := by
    filter_upwards [hae_good] with p ⟨hp1, hp2, hsum⟩
    let a : ℕ → ℝ := fun k ↦ levyTailInv L (expArrival p.2 k / p.1)
    have ha_pos (k : ℕ) : 0 < a k := hL.levyTailInv_pos (div_pos (expArrival_pos hp2 k) hp1)
    have ha_anti : StrictAnti a := fun m n hmn ↦
      hL.strictAntiOn_levyTailInv (div_pos (expArrival_pos hp2 m) hp1)
        (div_pos (expArrival_pos hp2 n) hp1)
        (div_lt_div_of_pos_right (strictMono_expArrival hp2 hmn) hp1)
    have ha_lim : Tendsto a atTop (𝓝 0) := hsum.tendsto_atTop_zero
    have hm_eq : massOf (jumpPointProcess L p.1 p.2) = jumpTotal L p.1 p.2 :=
      massOf_sum_dirac ha_pos hsum
    have hw_eq : atomWeights (jumpPointProcess L p.1 p.2) = pkGammaWeight L p := by
      ext m
      rw [atomWeights]
      change rankedAtoms (Measure.sum fun k ↦ Measure.dirac (a k)) m /
          massOf (jumpPointProcess L p.1 p.2) = pkGammaWeight L p m
      rw [rankedAtoms_sum_dirac ha_pos ha_anti ha_lim m, hm_eq, pkGammaWeight_apply]
      rfl
    rw [hm_eq, hw_eq]
  rw [lintegral_congr_ae hae_lhs]
  have hm_prod_fg : Measurable fun p : ℝ × (ℕ → ℝ) ↦
      F (massOf (jumpPointProcess L p.1 p.2)) * G (atomWeights (jumpPointProcess L p.1 p.2)) := by
    have hm_jpp : Measurable fun p : ℝ × (ℕ → ℝ) ↦ jumpPointProcess L p.1 p.2 := by
      refine Measure.measurable_measure.mpr fun s hs ↦ ?_
      have hev (p : ℝ × (ℕ → ℝ)) : jumpPointProcess L p.1 p.2 s =
          ∑' k : ℕ, s.indicator 1 (levyTailInv L (expArrival p.2 k / p.1)) := by
        rw [jumpPointProcess, Measure.sum_apply _ hs]
        exact tsum_congr fun k ↦ Measure.dirac_apply' _ hs
      simp_rw [hev]
      exact Measurable.tsum fun k ↦ (measurable_const.indicator hs).comp
        (hL.measurable_levyTailInv.comp ((measurable_expArrival k |>.comp measurable_snd).div
          measurable_fst))
    exact (hF.comp (measurable_massOf.comp hm_jpp)).mul
      (hG.comp (measurable_atomWeights_pi.comp hm_jpp))
  rw [lintegral_prod _ hm_prod_fg.aemeasurable]
  have hm_FGη : Measurable fun η : Measure ℝ ↦ F (massOf η) * G (atomWeights η) :=
    (hF.comp measurable_massOf).mul (hG.comp measurable_atomWeights_pi)
  have ht_step (t : ℝ) (ht : 0 < t) :
      (∫⁻ e, F (massOf (jumpPointProcess L t e)) * G (atomWeights (jumpPointProcess L t e)) ∂P_E) =
        ∫⁻ η, ENNReal.ofReal (Real.exp t * Real.exp (-((c₀ * t) ^ (1 / α) * massOf η))) *
          F ((c₀ * t) ^ (1 / α) * massOf η) * G (atomWeights η) ∂μ₀ := by
    have hden := map_jumpPointProcess_genGamma_eq_withDensity hα0 hα1 ht
    have hst := map_jumpPointProcess_alphaStable_eq_map hα0 hα1 (mul_pos hc₀ ht)
    dsimp only at hden hst
    let ρ : Measure ℝ → ℝ≥0∞ := fun η ↦ ENNReal.ofReal (Real.exp t * Real.exp (-massOf η))
    have hm_ρ : Measurable ρ :=
      ENNReal.measurable_ofReal.comp
        (measurable_const.mul (Real.continuous_exp.measurable.comp measurable_massOf.neg))
    have hm_mul : Measurable fun η : Measure ℝ ↦ ρ η * (F (massOf η) * G (atomWeights η)) :=
      hm_ρ.mul hm_FGη
    rw [← lintegral_map hm_FGη (measurable_jumpPointProcess hL t), hden]
    change (∫⁻ a, F (massOf a) * G (atomWeights a)
        ∂((P_E.map (jumpPointProcess (alphaStableLevyTail α) (c₀ * t))).withDensity ρ)) = _
    rw [lintegral_withDensity_eq_lintegral_mul _ hm_ρ hm_FGη]
    dsimp only [Pi.mul_apply]
    rw [hst, lintegral_map hm_mul (measurable_measureMap (measurable_const_mul _))]
    refine lintegral_congr fun η ↦ ?_
    have hs_pos : 0 < (c₀ * t) ^ (1 / α) := Real.rpow_pos_of_pos (mul_pos hc₀ ht) _
    dsimp only [Function.comp_apply, Pi.mul_apply, ρ]
    rw [massOf_map_mul hs_pos, atomWeights_map_mul hs_pos, mul_assoc]
  have hm_inner : Measurable fun t : ℝ ↦
      ∫⁻ e, F (massOf (jumpPointProcess L t e)) * G (atomWeights (jumpPointProcess L t e)) ∂P_E :=
    Measurable.lintegral_prod_right' (ν := P_E) hm_prod_fg
  have hm_gpdf : Measurable (gammaPDF r 1) := by
    have heq : gammaPDF r 1 = fun x : ℝ ↦
        ENNReal.ofReal (if 0 ≤ x then (1 : ℝ) ^ r / Real.Gamma r * x ^ (r - 1) *
          Real.exp (-(1 * x)) else 0) := funext (gammaPDF_eq r 1)
    rw [heq]
    exact ENNReal.measurable_ofReal.comp
      (Measurable.ite measurableSet_Ici (by fun_prop) measurable_const)
  dsimp only [P_T]
  rw [gammaMeasure_eq_withDensity_restrict_Ioi,
    lintegral_withDensity_eq_lintegral_mul _ hm_gpdf hm_inner]
  have hae_gam :
      (fun t : ℝ ↦ (gammaPDF r 1 * fun t ↦
        ∫⁻ e, F (massOf (jumpPointProcess L t e)) *
          G (atomWeights (jumpPointProcess L t e)) ∂P_E) t)
        =ᵐ[volume.restrict (Ioi (0 : ℝ))]
        fun t : ℝ ↦
          ∫⁻ η, ENNReal.ofReal ((Real.Gamma r)⁻¹ * t ^ (r - 1) *
            Real.exp (-((c₀ * t) ^ (1 / α) * massOf η))) *
              F ((c₀ * t) ^ (1 / α) * massOf η) * G (atomWeights η) ∂μ₀ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    dsimp only [Pi.mul_apply]
    rw [gammaPDF_eq, ite_eq_left ht.le, Real.one_rpow, one_div, ht_step t ht,
      ← lintegral_const_mul _]
    · refine lintegral_congr fun η ↦ ?_
      rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      refine congrArg (fun x ↦ ENNReal.ofReal x * F ((c₀ * t) ^ (1 / α) * massOf η) *
        G (atomWeights η)) ?_
      calc (Real.Gamma r)⁻¹ * t ^ (r - 1) * Real.exp (-(1 * t)) *
            (Real.exp t * Real.exp (-((c₀ * t) ^ (1 / α) * massOf η)))
          = (Real.Gamma r)⁻¹ * t ^ (r - 1) * (Real.exp (-t) * Real.exp t) *
              Real.exp (-((c₀ * t) ^ (1 / α) * massOf η)) := by rw [one_mul]; ring
        _ = (Real.Gamma r)⁻¹ * t ^ (r - 1) * Real.exp (-((c₀ * t) ^ (1 / α) * massOf η)) := by
            rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    · refine (((ENNReal.measurable_ofReal.comp (measurable_const.mul
          (Real.continuous_exp.measurable.comp ?_))).mul ?_).mul ?_)
      · exact (measurable_const.mul measurable_massOf).neg
      · exact hF.comp (measurable_const.mul measurable_massOf)
      · exact hG.comp measurable_atomWeights_pi
  rw [lintegral_congr_ae hae_gam]
  let H₀ : ℝ → Measure ℝ → ℝ≥0∞ := fun t η ↦
    ENNReal.ofReal ((Real.Gamma r)⁻¹ * t ^ (r - 1) *
      Real.exp (-((c₀ * t) ^ (1 / α) * massOf η))) *
      F ((c₀ * t) ^ (1 / α) * massOf η)
  let H_kern : ℝ → Measure ℝ → ℝ≥0∞ := fun t η ↦ H₀ t η * G (atomWeights η)
  have hm_arg : Measurable fun q : ℝ × Measure ℝ ↦ (c₀ * q.1) ^ (1 / α) * massOf q.2 :=
    ((measurable_const.mul measurable_fst).pow_const _).mul (measurable_massOf.comp measurable_snd)
  have hm_H₀ : Measurable (uncurry H₀) := by
    have hm_fac : Measurable fun q : ℝ × Measure ℝ ↦
        (Real.Gamma r)⁻¹ * q.1 ^ (r - 1) * Real.exp (-((c₀ * q.1) ^ (1 / α) * massOf q.2)) :=
      (measurable_const.mul (measurable_fst.pow_const _)).mul
        (Real.continuous_exp.measurable.comp hm_arg.neg)
    exact (ENNReal.measurable_ofReal.comp hm_fac).mul (hF.comp hm_arg)
  have hm_H : Measurable (uncurry H_kern) :=
    hm_H₀.mul (hG.comp (measurable_atomWeights_pi.comp measurable_snd))
  rw [lintegral_lintegral_swap (μ := volume.restrict (Ioi (0 : ℝ))) (ν := μ₀) hm_H.aemeasurable]
  have hae_μ₀_pos : ∀ᵐ η ∂μ₀, 0 < massOf η := by
    have hset : {η : Measure ℝ | ¬ 0 < massOf η} = {η | massOf η ≤ 0} := by
      ext η; exact not_lt
    rw [ae_iff, hset]
    dsimp only [μ₀]
    rw [Measure.map_apply (measurable_jumpPointProcess hL_st 1)
      (measurableSet_le measurable_massOf measurable_const)]
    refine measure_mono_null (fun e he ↦ ?_) (ae_iff.mp
      (ae_pos_expArrival.and ae_tendsto_expArrival_div_atTop))
    rintro ⟨he_pos, he_div⟩
    have he_sum : Summable fun k : ℕ ↦ levyTailInv (alphaStableLevyTail α) (expArrival e k / 1) :=
      hL_st.summable_levyTailInv_div_of_summable_nat
        (summable_levyTailInv_alphaStableLevyTail hα0 hα1) one_pos he_div
    have ha_pos (k : ℕ) : 0 < levyTailInv (alphaStableLevyTail α) (expArrival e k / 1) :=
      hL_st.levyTailInv_pos (div_pos (expArrival_pos he_pos k) one_pos)
    have hmass_pos : 0 < massOf (jumpPointProcess (alphaStableLevyTail α) 1 e) := by
      dsimp only [jumpPointProcess]
      rw [massOf_sum_dirac ha_pos he_sum]
      exact he_sum.tsum_pos (fun k ↦ (ha_pos k).le) 0 (ha_pos 0)
    exact not_lt_of_ge (he : massOf (jumpPointProcess (alphaStableLevyTail α) 1 e) ≤ 0) hmass_pos
  have hae_eval :
      (fun η : Measure ℝ ↦ ∫⁻ t in Ioi (0 : ℝ), H_kern t η) =ᵐ[μ₀]
        fun η : Measure ℝ ↦
          (ENNReal.ofReal (α * c₀ ^ (-θ / α) / Real.Gamma r) *
            ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u ^ (θ - 1) * Real.exp (-u)) * F u) *
            (ENNReal.ofReal ((massOf η) ^ (-θ)) * G (atomWeights η)) := by
    filter_upwards [hae_μ₀_pos] with η hM
    let M := massOf η
    let φ : ℝ → ℝ := fun t ↦ (c₀ * t) ^ (1 / α) * M
    let φ' : ℝ → ℝ := fun t ↦ M * c₀ * (1 / α) * (c₀ * t) ^ (1 / α - 1)
    have hφ_deriv (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) : HasDerivWithinAt φ (φ' t) (Ioi 0) t := by
      have hct_pos : 0 < c₀ * t := mul_pos hc₀ ht
      have hlin_c : HasDerivAt (fun x : ℝ ↦ c₀ * x) c₀ t := by
        simpa using (hasDerivAt_id t).const_mul c₀
      have h1 : HasDerivAt (fun x : ℝ ↦ (c₀ * x) ^ (1 / α))
          ((1 / α) * (c₀ * t) ^ (1 / α - 1) * c₀) t := by
        convert hlin_c.rpow_const (Or.inl hct_pos.ne') using 1; ring
      convert (h1.mul_const M).hasDerivWithinAt (s := Ioi (0 : ℝ)) using 1; ring
    have hφ_inj : InjOn φ (Ioi (0 : ℝ)) := by
      intro t₁ ht₁ t₂ ht₂ heq
      have h1 : (c₀ * t₁) ^ (1 / α) = (c₀ * t₂) ^ (1 / α) := mul_right_cancel₀ hM.ne' heq
      have h2 := congrArg (fun x : ℝ ↦ x ^ α) h1
      rw [← Real.rpow_mul (mul_pos hc₀ ht₁).le, ← Real.rpow_mul (mul_pos hc₀ ht₂).le,
        one_div_mul_cancel hα0.ne', Real.rpow_one, Real.rpow_one] at h2
      exact mul_left_cancel₀ hc₀.ne' h2
    have hφ_img : φ '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
      ext u
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact mul_pos (Real.rpow_pos_of_pos (mul_pos hc₀ ht) _) hM
      · intro hu
        refine ⟨c₀⁻¹ * (u / M) ^ α,
          mul_pos (inv_pos.mpr hc₀) (Real.rpow_pos_of_pos (div_pos hu hM) _), ?_⟩
        dsimp only [φ]
        rw [mul_inv_cancel_left₀ hc₀.ne', ← Real.rpow_mul (div_pos hu hM).le,
          mul_one_div_cancel hα0.ne', Real.rpow_one, div_mul_cancel₀ _ hM.ne']
    let K_M : ℝ := (α * c₀ ^ (-θ / α) / Real.Gamma r) * M ^ (-θ)
    let g_u : ℝ → ℝ≥0∞ := fun u ↦
      ENNReal.ofReal K_M * (ENNReal.ofReal (u ^ (θ - 1) * Real.exp (-u)) * F u)
    have hjac := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hφ_deriv hφ_inj g_u
    rw [hφ_img] at hjac
    have hmatch : (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal |φ' t| * g_u (φ t)) =
        ∫⁻ t in Ioi (0 : ℝ), H₀ t η := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      have ht_pos : 0 < t := ht
      have hct_pos : 0 < c₀ * t := mul_pos hc₀ ht_pos
      have hφ'_pos : 0 < φ' t := by dsimp [φ']; positivity
      have hu_pos : 0 < φ t := mul_pos (Real.rpow_pos_of_pos hct_pos _) hM
      have halg : |φ' t| * (K_M * ((φ t) ^ (θ - 1) * Real.exp (-(φ t)))) =
          (Real.Gamma r)⁻¹ * t ^ (r - 1) * Real.exp (-(φ t)) := by
        rw [abs_of_pos hφ'_pos]
        have hu_pow : (φ t) ^ (θ - 1) = (φ t) ^ θ * (φ t)⁻¹ := by
          rw [sub_eq_add_neg, Real.rpow_add hu_pos, Real.rpow_neg hu_pos.le, Real.rpow_one]
        have hφ_theta : (φ t) ^ θ = c₀ ^ (θ / α) * t ^ r * M ^ θ := by
          dsimp only [φ]
          rw [Real.mul_rpow (Real.rpow_nonneg hct_pos.le _) hM.le,
            ← Real.rpow_mul hct_pos.le, Real.mul_rpow hc₀.le ht_pos.le]
          congr 1; congr 1 <;> rw [one_div_mul_eq_div]
        have hM_cancel : M ^ (-θ) * M ^ θ = 1 := by
          rw [← Real.rpow_add hM, neg_add_cancel, Real.rpow_zero]
        have hc_cancel : c₀ ^ (-θ / α) * c₀ ^ (θ / α) = 1 := by
          rw [← Real.rpow_add hc₀, show -θ / α + θ / α = 0 by ring, Real.rpow_zero]
        have hφ'_u : φ' t * (φ t)⁻¹ = (1 / α) * t⁻¹ := by
          dsimp only [φ', φ]
          have hpow1 : (c₀ * t) ^ (1 / α - 1) * ((c₀ * t) ^ (1 / α))⁻¹ = (c₀ * t)⁻¹ := by
            rw [← Real.rpow_neg hct_pos.le, ← Real.rpow_add hct_pos,
              show 1 / α - 1 + -(1 / α) = -1 by ring, Real.rpow_neg_one]
          calc (M * c₀ * (1 / α) * (c₀ * t) ^ (1 / α - 1)) * ((c₀ * t) ^ (1 / α) * M)⁻¹
              = (M * M⁻¹) * (c₀ * (1 / α)) *
                  ((c₀ * t) ^ (1 / α - 1) * ((c₀ * t) ^ (1 / α))⁻¹) := by
                    rw [mul_inv_rev]; ring
            _ = 1 * (c₀ * (1 / α)) * (c₀ * t)⁻¹ := by
                rw [mul_inv_cancel₀ hM.ne', hpow1]
            _ = (1 / α) * t⁻¹ := by rw [mul_inv]; field_simp [hc₀.ne', ht_pos.ne']
        have htr : t⁻¹ * t ^ r = t ^ (r - 1) := by
          rw [← Real.rpow_neg_one t, ← Real.rpow_add ht_pos]; congr 1; ring
        calc φ' t * (K_M * ((φ t) ^ (θ - 1) * Real.exp (-(φ t))))
            = (φ' t * (φ t)⁻¹) * (α / Real.Gamma r) * (c₀ ^ (-θ / α) * c₀ ^ (θ / α)) *
                (M ^ (-θ) * M ^ θ) * t ^ r * Real.exp (-(φ t)) := by
                  dsimp only [K_M]; rw [hu_pow, hφ_theta]; ring
          _ = ((1 / α) * t⁻¹) * (α / Real.Gamma r) * 1 * 1 * t ^ r * Real.exp (-(φ t)) := by
                rw [hφ'_u, hc_cancel, hM_cancel]
          _ = (Real.Gamma r)⁻¹ * (t⁻¹ * t ^ r) * Real.exp (-(φ t)) := by
                field_simp [hα0.ne', hΓr.ne']
          _ = (Real.Gamma r)⁻¹ * t ^ (r - 1) * Real.exp (-(φ t)) := by rw [htr]
      dsimp only [g_u, H₀]
      rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _),
        ← ENNReal.ofReal_mul (by positivity), mul_assoc |φ' t| K_M, halg]
    have hg_u_eq : (∫⁻ u in Ioi (0 : ℝ), g_u u) =
        ENNReal.ofReal K_M *
          ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u ^ (θ - 1) * Real.exp (-u)) * F u := by
      dsimp only [g_u]
      refine lintegral_const_mul _ ((ENNReal.measurable_ofReal.comp ?_).mul hF)
      exact (measurable_id.pow_const _).mul (Real.continuous_exp.measurable.comp measurable_neg)
    have hH_kern : ∫⁻ t in Ioi (0 : ℝ), H_kern t η =
        (∫⁻ t in Ioi (0 : ℝ), H₀ t η) * G (atomWeights η) :=
      lintegral_mul_const _ (hm_H₀.comp (measurable_id.prodMk measurable_const))
    rw [hH_kern, ← hmatch, ← hjac, hg_u_eq]
    dsimp only [K_M]
    rw [ENNReal.ofReal_mul (by positivity)]
    ring
  rw [lintegral_congr_ae hae_eval]
  have hm_eta :
      Measurable fun η : Measure ℝ ↦ ENNReal.ofReal ((massOf η) ^ (-θ)) * G (atomWeights η) :=
    (ENNReal.measurable_ofReal.comp (measurable_massOf.pow_const _)).mul
      (hG.comp measurable_atomWeights_pi)
  rw [lintegral_const_mul _ hm_eta]

private lemma lintegral_Ioi_rpow_mul_exp_neg {θ : ℝ} (hθ : 0 < θ) :
    ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u ^ (θ - 1) * Real.exp (-u)) =
      ENNReal.ofReal (Real.Gamma θ) := by
  have hint : IntegrableOn (fun u : ℝ ↦ u ^ (θ - 1) * Real.exp (-u)) (Ioi 0) :=
    IntegrableOn.congr_fun
      (integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ)) (s := θ - 1) (b := 1)
        (by linarith) one_pos one_pos)
      (fun u _ ↦ by rw [Real.rpow_one, neg_one_mul]) measurableSet_Ioi
  have hval : ∫ u in Ioi (0 : ℝ), u ^ (θ - 1) * Real.exp (-u) = Real.Gamma θ := by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi hθ one_pos
    simpa [one_div, Real.Gamma_eq_integral hθ] using h
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_iff' measurableSet_Ioi).mpr <| ae_of_all _ fun u (hu : 0 < u) ↦
      mul_nonneg (Real.rpow_nonneg hu.le _) (Real.exp_nonneg _)), hval]

/-- **Joint total-mass and weight independence under `pkGammaLaw (θ / α) (genGammaLevyTail α)`.**
For every `0 < α < 1` and `0 < θ`, the total jump sum `∑' k, L⁻¹(Γ_{k+1}/T)` and normalized
weights `pkGammaWeight (genGammaLevyTail α)` are independent, with joint law
`(gammaMeasure θ 1).prod (pkGammaLaw (θ / α) (genGammaLevyTail α))`. -/
theorem hasLaw_tsum_prod_pkGammaWeight_genGammaLevyTail {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hθ : 0 < θ) :
    HasLaw
      (fun p : ℝ × (ℕ → ℝ) ↦
        (∑' k : ℕ, levyTailInv (genGammaLevyTail α) (expArrival p.2 k / p.1),
          pkGammaWeight (genGammaLevyTail α) p))
      ((gammaMeasure θ 1).prod (pkGammaLaw (θ / α) (genGammaLevyTail α)))
      ((gammaMeasure (θ / α) 1).prod (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1)) := by
  let _ : ∀ _ : ℕ, IsProbabilityMeasure (expMeasure (1 : ℝ)) := fun _ ↦ isProbabilityMeasure_expOne
  let r := θ / α
  have hr : 0 < r := div_pos hθ hα0
  let _ : IsProbabilityMeasure (gammaMeasure r 1) := isProbabilityMeasure_gammaMeasure hr one_pos
  let _ : IsProbabilityMeasure (gammaMeasure θ 1) := isProbabilityMeasure_gammaMeasure hθ one_pos
  let P_T := gammaMeasure r 1
  let P_E := Measure.infinitePi fun _ : ℕ ↦ expMeasure (1 : ℝ)
  let P := P_T.prod P_E
  let L := genGammaLevyTail α
  have hL := isLevyTail_genGammaLevyTail hα0 hα1
  let _ : IsProbabilityMeasure (pkGammaLaw r L) := isProbabilityMeasure_pkGammaLaw hr hL
  let Φ : ℝ × (ℕ → ℝ) → ℝ × (ℕ → ℝ) := fun p ↦ (jumpTotal L p.1 p.2, pkGammaWeight L p)
  have hm_Φ : Measurable Φ := (measurable_jumpTotal hL).prodMk (measurable_pkGammaWeight_pi hL)
  refine ⟨hm_Φ.aemeasurable, ?_⟩
  refine (Measure.ext_prod fun {A B} hA hB ↦ ?_).symm
  change ((gammaMeasure θ 1).prod (pkGammaLaw r L)) (A ×ˢ B) = (P.map Φ) (A ×ˢ B)
  let fA : ℝ → ℝ≥0∞ := A.indicator fun _ ↦ 1
  let fB : (ℕ → ℝ) → ℝ≥0∞ := B.indicator fun _ ↦ 1
  have hmA : Measurable fA := measurable_const.indicator hA
  have hmB : Measurable fB := measurable_const.indicator hB
  rw [Measure.map_apply hm_Φ (hA.prod hB), ← lintegral_indicator_one (hm_Φ (hA.prod hB))]
  have hind : (fun a : ℝ × (ℕ → ℝ) ↦ (Φ ⁻¹' (A ×ˢ B)).indicator (1 : (ℝ × (ℕ → ℝ)) → ℝ≥0∞) a) =
      fun p ↦ fA (jumpTotal L p.1 p.2) * fB (pkGammaWeight L p) := by
    ext p
    dsimp only [fA, fB]
    by_cases hpA : jumpTotal L p.1 p.2 ∈ A <;> by_cases hpB : pkGammaWeight L p ∈ B <;>
      simp [Φ, hpA, hpB]
  simp_rw [congrFun hind]
  have hfact := lintegral_prod_jumpTotal_pkGammaWeight_genGamma hα0 hα1 hθ hmA hmB
  have hmarg1 := lintegral_prod_jumpTotal_pkGammaWeight_genGamma hα0 hα1 hθ
    hmA (G := fun _ ↦ 1) measurable_const
  have hmarg2 := lintegral_prod_jumpTotal_pkGammaWeight_genGamma hα0 hα1 hθ
    (F := fun _ ↦ 1) measurable_const hmB
  have h11 := lintegral_prod_jumpTotal_pkGammaWeight_genGamma hα0 hα1 hθ
    (F := fun _ ↦ 1) measurable_const (G := fun _ ↦ 1) measurable_const
  simp only [mul_one, lintegral_const, measure_univ] at h11
  have hlhs_A : ∫⁻ p, fA (jumpTotal L p.1 p.2) ∂P = gammaMeasure θ 1 A := by
    have hlaw : HasLaw (fun p : ℝ × (ℕ → ℝ) ↦ jumpTotal L p.1 p.2) (gammaMeasure θ 1) P :=
      hasLaw_tsum_genGammaLevyTail_pkGamma hα0 hα1 hθ
    have hm_tot : Measurable fun p : ℝ × (ℕ → ℝ) ↦ jumpTotal L p.1 p.2 := measurable_jumpTotal hL
    have hA_eq : A.indicator (1 : ℝ → ℝ≥0∞) = fA := rfl
    rw [← lintegral_indicator_one hA, hA_eq, ← hlaw.map_eq, lintegral_map hmA hm_tot]
  have hlhs_B : ∫⁻ p, fB (pkGammaWeight L p) ∂P = pkGammaLaw r L B := by
    rw [pkGammaLaw_def, Measure.map_apply (measurable_pkGammaWeight_pi hL) hB,
      ← lintegral_indicator_one ((measurable_pkGammaWeight_pi hL) hB)]
    rfl
  simp only [mul_one, one_mul] at hmarg1 hmarg2
  rw [Measure.prod_prod, hfact, ← hlhs_A, ← hlhs_B, hmarg1, hmarg2]
  have hswap (a₁ b₁ a₂ b₂ c : ℝ≥0∞) (hc1 : c * a₁ * b₁ = 1) :
      (c * a₂ * b₁) * (c * a₁ * b₂) = c * a₂ * b₂ := by
    calc (c * a₂ * b₁) * (c * a₁ * b₂) = (c * a₁ * b₁) * (c * a₂ * b₂) := by ring
      _ = 1 * (c * a₂ * b₂) := by rw [hc1]
      _ = c * a₂ * b₂ := one_mul _
  exact hswap _ _ _ _ _ h11.symm

/-- **Weak $\theta \to 0^+$ convergence of `pkGammaLaw (θ / α) (genGammaLevyTail α)` to
`poissonKingmanLaw (alphaStableLevyTail α)`.** For `0 < α < 1` and every bounded measurable
test function `Φ : (ℕ → ℝ) → ℝ`,
`∫ w, Φ w ∂pkGammaLaw (θ / α) (genGammaLevyTail α)` converges to
`∫ w, Φ w ∂poissonKingmanLaw (alphaStableLevyTail α)` as `θ → 0+`. -/
theorem tendsto_integral_pkGammaLaw_genGammaLevyTail_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {Φ : (ℕ → ℝ) → ℝ} (hΦ_meas : Measurable Φ) (hΦ_bd : ∃ C : ℝ, ∀ w, |Φ w| ≤ C) :
    Tendsto (fun θ : ℝ ↦ ∫ w, Φ w ∂pkGammaLaw (θ / α) (genGammaLevyTail α))
      (𝓝[>] 0) (𝓝 (∫ w, Φ w ∂poissonKingmanLaw (alphaStableLevyTail α))) := by
  let _ : ∀ _ : ℕ, IsProbabilityMeasure (expMeasure (1 : ℝ)) := fun _ ↦ isProbabilityMeasure_expOne
  let P_E := Measure.infinitePi fun _ : ℕ ↦ expMeasure (1 : ℝ)
  let L := genGammaLevyTail α
  let L_st := alphaStableLevyTail α
  have hL := isLevyTail_genGammaLevyTail hα0 hα1
  have hL_st := isLevyTail_alphaStableLevyTail hα0 hα1
  let μ₀ := P_E.map (jumpPointProcess L_st 1)
  have hμ₀_prob : IsProbabilityMeasure μ₀ :=
    ⟨by rw [Measure.map_apply (measurable_jumpPointProcess hL_st 1) MeasurableSet.univ,
      preimage_univ, measure_univ]⟩
  let c₀ : ℝ := (Real.Gamma (1 - α))⁻¹
  have hc₀ : 0 < c₀ := inv_pos.mpr (Real.Gamma_pos_of_pos (by linarith))
  have hweight_map : μ₀.map atomWeights = poissonKingmanLaw L_st := by
    rw [Measure.map_map measurable_atomWeights_pi (measurable_jumpPointProcess hL_st 1),
      poissonKingmanLaw_def]
    refine Measure.map_congr ?_
    filter_upwards [ae_pos_expArrival, ae_tendsto_expArrival_div_atTop] with e he_pos he_div
    have he_sum : Summable fun k : ℕ ↦ levyTailInv L_st (expArrival e k / 1) :=
      hL_st.summable_levyTailInv_div_of_summable_nat
        (summable_levyTailInv_alphaStableLevyTail hα0 hα1) one_pos he_div
    have ha_pos (k : ℕ) : 0 < levyTailInv L_st (expArrival e k / 1) :=
      hL_st.levyTailInv_pos (div_pos (expArrival_pos he_pos k) one_pos)
    have ha_anti : StrictAnti fun k ↦ levyTailInv L_st (expArrival e k / 1) := fun m n hmn ↦
      hL_st.strictAntiOn_levyTailInv (div_pos (expArrival_pos he_pos m) one_pos)
        (div_pos (expArrival_pos he_pos n) one_pos)
        (div_lt_div_of_pos_right (strictMono_expArrival he_pos hmn) one_pos)
    ext m
    rw [Function.comp_apply, atomWeights]
    change rankedAtoms
        (Measure.sum fun k ↦ Measure.dirac (levyTailInv L_st (expArrival e k / 1))) m /
        massOf (jumpPointProcess L_st 1 e) = poissonKingmanWeight L_st e m
    have hmass_dirac : massOf (jumpPointProcess L_st 1 e) =
        ∑' k : ℕ, levyTailInv L_st (expArrival e k / 1) :=
      massOf_sum_dirac ha_pos he_sum
    rw [rankedAtoms_sum_dirac ha_pos ha_anti he_sum.tendsto_atTop_zero m, hmass_dirac,
      poissonKingmanWeight_def]
    simp only [div_one]
  let κ : ℝ → ℝ := fun θ ↦ c₀ ^ (-θ / α) * (Real.Gamma (θ + 1) / Real.Gamma (θ / α + 1))
  have hκ_eq {θ : ℝ} (hθ : 0 < θ) :
      α * c₀ ^ (-θ / α) / Real.Gamma (θ / α) * Real.Gamma θ = κ θ := by
    have hθa : θ / α ≠ 0 := (div_pos hθ hα0).ne'
    have hG1 : Real.Gamma (θ + 1) = θ * Real.Gamma θ := Real.Gamma_add_one hθ.ne'
    have hG2 : Real.Gamma (θ / α + 1) = (θ / α) * Real.Gamma (θ / α) := Real.Gamma_add_one hθa
    dsimp only [κ]
    rw [hG1, hG2]
    field_simp [hθ.ne', hα0.ne', (Real.Gamma_pos_of_pos (div_pos hθ hα0)).ne']
  have hint_eq {θ : ℝ} (hθ : 0 < θ) {ψ : (ℕ → ℝ) → ℝ} (hψ_meas : Measurable ψ)
      (hψ_nn : ∀ w, 0 ≤ ψ w) (hψ_bd : ∃ C, ∀ w, ψ w ≤ C) :
      ∫ w, ψ w ∂pkGammaLaw (θ / α) L =
        κ θ * ∫ η, (massOf η) ^ (-θ) * ψ (atomWeights η) ∂μ₀ := by
    have hr : 0 < θ / α := div_pos hθ hα0
    let _ : IsProbabilityMeasure (gammaMeasure (θ / α) 1) :=
      isProbabilityMeasure_gammaMeasure hr one_pos
    let _ : IsProbabilityMeasure (pkGammaLaw (θ / α) L) := isProbabilityMeasure_pkGammaLaw hr hL
    obtain ⟨C, hC⟩ := hψ_bd
    have hint_lhs : Integrable ψ (pkGammaLaw (θ / α) L) :=
      Integrable.of_bound hψ_meas.aestronglyMeasurable (max C 0) (ae_of_all _ fun w ↦ by
        rw [Real.norm_of_nonneg (hψ_nn w)]; exact (hC w).trans (le_max_left C 0))
    have hlin : ∫⁻ p, ENNReal.ofReal (ψ (pkGammaWeight L p))
          ∂((gammaMeasure (θ / α) 1).prod P_E) =
        ENNReal.ofReal (κ θ) *
          ∫⁻ η, ENNReal.ofReal ((massOf η) ^ (-θ) * ψ (atomWeights η)) ∂μ₀ := by
      have h0 := lintegral_prod_jumpTotal_pkGammaWeight_genGamma hα0 hα1 hθ
        (F := fun _ ↦ 1) measurable_const (G := fun w ↦ ENNReal.ofReal (ψ w))
        (ENNReal.measurable_ofReal.comp hψ_meas)
      simp only [one_mul, mul_one] at h0
      rw [lintegral_Ioi_rpow_mul_exp_neg hθ,
        ← ENNReal.ofReal_mul (by positivity), hκ_eq hθ] at h0
      rw [h0]
      congr 1
      refine lintegral_congr fun η ↦ ?_
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by
        rw [massOf]; exact ENNReal.toReal_nonneg) _)]
    have hpk_lin : ∫⁻ w, ENNReal.ofReal (ψ w) ∂pkGammaLaw (θ / α) L =
        ENNReal.ofReal (κ θ) *
          ∫⁻ η, ENNReal.ofReal ((massOf η) ^ (-θ) * ψ (atomWeights η)) ∂μ₀ := by
      rw [pkGammaLaw_def]
      change ∫⁻ w, ENNReal.ofReal (ψ w) ∂(((gammaMeasure (θ / α) 1).prod P_E).map
        (pkGammaWeight L)) = _
      have hm_w : Measurable (pkGammaWeight L) := measurable_pkGammaWeight_pi hL
      have hm_f : Measurable fun w : ℕ → ℝ ↦ ENNReal.ofReal (ψ w) :=
        ENNReal.measurable_ofReal.comp hψ_meas
      rw [lintegral_map hm_f hm_w]
      exact hlin
    have hmass_1 : ∫⁻ η, ENNReal.ofReal ((massOf η) ^ (-θ)) ∂μ₀ = ENNReal.ofReal (κ θ)⁻¹ := by
      have h1 := lintegral_prod_jumpTotal_pkGammaWeight_genGamma hα0 hα1 hθ
        (F := fun _ ↦ 1) measurable_const (G := fun _ ↦ 1) measurable_const
      simp only [mul_one, lintegral_const, measure_univ] at h1
      rw [lintegral_Ioi_rpow_mul_exp_neg hθ, ← ENNReal.ofReal_mul (by positivity), hκ_eq hθ] at h1
      have hκ_pos : 0 < κ θ := by
        dsimp only [κ]
        exact mul_pos (Real.rpow_pos_of_pos hc₀ _)
          (div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by positivity)))
      have hmul := congrArg (ENNReal.ofReal (κ θ)⁻¹ * ·) h1.symm
      rw [mul_one, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hκ_pos.le),
        inv_mul_cancel₀ hκ_pos.ne', ENNReal.ofReal_one, one_mul] at hmul
      exact hmul
    have hint_rhs : Integrable (fun η : Measure ℝ ↦ (massOf η) ^ (-θ) * ψ (atomWeights η)) μ₀ := by
      have hmeas_r : Measurable fun η : Measure ℝ ↦ (massOf η) ^ (-θ) * ψ (atomWeights η) :=
        (measurable_massOf.pow_const _).mul (hψ_meas.comp measurable_atomWeights_pi)
      refine ⟨hmeas_r.aestronglyMeasurable, ?_⟩
      change (∫⁻ η : Measure ℝ, ‖(massOf η) ^ (-θ) * ψ (atomWeights η)‖ₑ ∂μ₀) < ∞
      refine lt_of_le_of_lt (lintegral_mono
        (g := fun η : Measure ℝ ↦ ENNReal.ofReal (max C 0) * ENNReal.ofReal ((massOf η) ^ (-θ)))
        fun η ↦ ?_) ?_
      · have hnn_M : 0 ≤ (massOf η) ^ (-θ) := Real.rpow_nonneg ENNReal.toReal_nonneg _
        have hnn : 0 ≤ (massOf η) ^ (-θ) * ψ (atomWeights η) := mul_nonneg hnn_M (hψ_nn _)
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hnn]
        calc ENNReal.ofReal ((massOf η) ^ (-θ) * ψ (atomWeights η))
            ≤ ENNReal.ofReal (max C 0 * (massOf η) ^ (-θ)) :=
              ENNReal.ofReal_le_ofReal (by
                rw [mul_comm]
                exact mul_le_mul_of_nonneg_right ((hC _).trans (le_max_left C 0)) hnn_M)
          _ = ENNReal.ofReal (max C 0) * ENNReal.ofReal ((massOf η) ^ (-θ)) :=
              ENNReal.ofReal_mul (le_max_right C 0)
      · have hm_pow : Measurable fun η : Measure ℝ ↦ ENNReal.ofReal ((massOf η) ^ (-θ)) :=
          ENNReal.measurable_ofReal.comp (measurable_massOf.pow_const _)
        rw [lintegral_const_mul _ hm_pow, hmass_1]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    have hκ_pos : 0 < κ θ := by
      dsimp only [κ]
      exact mul_pos (Real.rpow_pos_of_pos hc₀ _)
        (div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by positivity)))
    have hof_l := ofReal_integral_eq_lintegral_ofReal hint_lhs (ae_of_all _ hψ_nn)
    have hof_r := ofReal_integral_eq_lintegral_ofReal hint_rhs (ae_of_all _ fun η ↦
      mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) (hψ_nn _))
    rw [← hof_l, ← hof_r, ← ENNReal.ofReal_mul hκ_pos.le] at hpk_lin
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hψ_nn)
      (mul_nonneg hκ_pos.le (integral_nonneg fun η ↦
        mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) (hψ_nn _)))).mp hpk_lin
  obtain ⟨C, hC⟩ := hΦ_bd
  have hC0 : 0 ≤ C := (abs_nonneg (Φ 0)).trans (hC 0)
  let ψ : (ℕ → ℝ) → ℝ := fun w ↦ Φ w + C
  have hψ_meas : Measurable ψ := hΦ_meas.add measurable_const
  have hψ_nn (w : ℕ → ℝ) : 0 ≤ ψ w := by linarith [(abs_le.mp (hC w)).1]
  have hψ_bd : ∃ M : ℝ, ∀ w, ψ w ≤ M := ⟨2 * C, fun w ↦ by linarith [(abs_le.mp (hC w)).2]⟩
  have hdom_1 : Integrable (fun η : Measure ℝ ↦ (massOf η) ^ (-1 : ℝ)) μ₀ := by
    let _ : IsProbabilityMeasure (gammaMeasure (1 / α) 1) :=
      isProbabilityMeasure_gammaMeasure (div_pos one_pos hα0) one_pos
    have h1 := lintegral_prod_jumpTotal_pkGammaWeight_genGamma hα0 hα1 one_pos
      (F := fun _ ↦ 1) measurable_const (G := fun _ ↦ 1) measurable_const
    simp only [mul_one, lintegral_const] at h1
    have huniv : ((gammaMeasure (1 / α) 1).prod P_E) Set.univ = 1 := measure_univ
    rw [huniv, lintegral_Ioi_rpow_mul_exp_neg one_pos, ← ENNReal.ofReal_mul (by positivity),
      hκ_eq one_pos] at h1
    have hκ1_pos : 0 < κ 1 := by
      dsimp only [κ]
      exact mul_pos (Real.rpow_pos_of_pos hc₀ _)
        (div_pos (Real.Gamma_pos_of_pos (by norm_num)) (Real.Gamma_pos_of_pos (by positivity)))
    have hfin : ∫⁻ η, ENNReal.ofReal ((massOf η) ^ (-1 : ℝ)) ∂μ₀ < ∞ := by
      have hmul := congrArg (ENNReal.ofReal (κ 1)⁻¹ * ·) h1.symm
      rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hκ1_pos.le),
        inv_mul_cancel₀ hκ1_pos.ne', ENNReal.ofReal_one, one_mul, mul_one] at hmul
      change ∫⁻ η, ENNReal.ofReal ((massOf η) ^ (-1 : ℝ)) ∂μ₀ = ENNReal.ofReal (κ 1)⁻¹ * 1 at hmul
      rw [hmul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.one_lt_top
    refine ⟨(measurable_massOf.pow_const (-1 : ℝ)).aestronglyMeasurable, ?_⟩
    change (∫⁻ η : Measure ℝ, ‖(massOf η) ^ (-1 : ℝ)‖ₑ ∂μ₀) < ∞
    have hnn_pow (η : Measure ℝ) : 0 ≤ (massOf η) ^ (-1 : ℝ) :=
      Real.rpow_nonneg (by rw [massOf]; exact ENNReal.toReal_nonneg) _
    simpa only [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hnn_pow _)] using hfin
  have hae_pos_M : ∀ᵐ η ∂μ₀, 0 < massOf η := by
    have hset : {η : Measure ℝ | ¬ 0 < massOf η} = {η | massOf η ≤ 0} := by
      ext η; exact not_lt
    rw [ae_iff, hset]
    dsimp only [μ₀]
    rw [Measure.map_apply (measurable_jumpPointProcess hL_st 1)
      (measurableSet_le measurable_massOf measurable_const)]
    refine measure_mono_null (fun e he ↦ ?_) (ae_iff.mp
      (ae_pos_expArrival.and ae_tendsto_expArrival_div_atTop))
    rintro ⟨he_pos, he_div⟩
    have he_sum : Summable fun k : ℕ ↦ levyTailInv L_st (expArrival e k / 1) :=
      hL_st.summable_levyTailInv_div_of_summable_nat
        (summable_levyTailInv_alphaStableLevyTail hα0 hα1) one_pos he_div
    have ha_pos (k : ℕ) : 0 < levyTailInv L_st (expArrival e k / 1) :=
      hL_st.levyTailInv_pos (div_pos (expArrival_pos he_pos k) one_pos)
    have hmass_pos : 0 < massOf (jumpPointProcess L_st 1 e) := by
      dsimp only [jumpPointProcess]
      rw [massOf_sum_dirac ha_pos he_sum]
      exact he_sum.tsum_pos (fun k ↦ (ha_pos k).le) 0 (ha_pos 0)
    exact not_lt_of_ge (he : massOf (jumpPointProcess L_st 1 e) ≤ 0) hmass_pos
  have hlim_κ : Tendsto κ (𝓝[>] 0) (𝓝 1) := by
    have h1 : Tendsto (fun θ : ℝ ↦ c₀ ^ (-θ / α)) (𝓝 0) (𝓝 (c₀ ^ (0 : ℝ))) := by
      simpa using (continuous_const.rpow (continuous_neg.div_const α)
        fun _ ↦ Or.inl hc₀.ne').tendsto 0
    have h2 : Tendsto (fun θ : ℝ ↦ Real.Gamma (θ + 1)) (𝓝 0) (𝓝 (Real.Gamma 1)) := by
      have hdiff : ContinuousAt Real.Gamma ((0 : ℝ) + 1) := by
        simpa using (Real.differentiableAt_Gamma fun m ↦ by
          linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt
      have hc : ContinuousAt (fun θ : ℝ ↦ θ + 1) 0 := continuousAt_id.add continuousAt_const
      simpa only [Function.comp_def, zero_add] using (hdiff.comp (x := (0 : ℝ)) hc).tendsto
    have h3 : Tendsto (fun θ : ℝ ↦ Real.Gamma (θ / α + 1)) (𝓝 0) (𝓝 (Real.Gamma 1)) := by
      have hdiff : ContinuousAt Real.Gamma ((0 : ℝ) / α + 1) := by
        simpa using (Real.differentiableAt_Gamma fun m ↦ by
          linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt
      have hc : ContinuousAt (fun θ : ℝ ↦ θ / α + 1) 0 :=
        (continuousAt_id.div_const α).add continuousAt_const
      simpa only [Function.comp_def, zero_div, zero_add] using
        (hdiff.comp (x := (0 : ℝ)) hc).tendsto
    have hlim0 : Tendsto κ (𝓝 0) (𝓝 1) := by
      simpa [κ, Real.rpow_zero, Real.Gamma_one] using
        (h1.mul (h2.div h3 (by rw [Real.Gamma_one]; exact one_ne_zero)))
    exact hlim0.mono_left nhdsWithin_le_nhds
  let bound : Measure ℝ → ℝ := fun η ↦ (2 * C) * (1 + (massOf η) ^ (-1 : ℝ))
  have hbound_int : Integrable bound μ₀ :=
    ((integrable_const (1 : ℝ)).add hdom_1).const_mul (2 * C)
  have hlim_int :
      Tendsto (fun θ : ℝ ↦ ∫ η, (massOf η) ^ (-θ) * ψ (atomWeights η) ∂μ₀)
        (𝓝[>] 0) (𝓝 (∫ η, ψ (atomWeights η) ∂μ₀)) := by
    refine tendsto_integral_filter_of_dominated_convergence bound
      (Eventually.of_forall fun θ ↦
        ((measurable_massOf.pow_const (-θ)).mul
          (hψ_meas.comp measurable_atomWeights_pi)).aestronglyMeasurable)
      ?_ hbound_int ?_
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds one_pos)]
        with θ (hθ_pos : 0 < θ) (hθ_lt : θ < 1)
      filter_upwards [hae_pos_M] with η hM
      have hnn_M : 0 ≤ (massOf η) ^ (-θ) := Real.rpow_nonneg hM.le _
      have hnn : 0 ≤ (massOf η) ^ (-θ) * ψ (atomWeights η) := mul_nonneg hnn_M (hψ_nn _)
      rw [Real.norm_of_nonneg hnn]
      have hM_le : (massOf η) ^ (-θ) ≤ 1 + (massOf η) ^ (-1 : ℝ) := by
        rcases le_or_gt 1 (massOf η) with hge1 | hlt1
        · have h1 : (massOf η) ^ (-θ) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos hge1 (neg_nonpos.mpr hθ_pos.le)
          linarith [Real.rpow_nonneg hM.le (-1 : ℝ)]
        · have h1 : (massOf η) ^ (-θ) ≤ (massOf η) ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hM hlt1.le (by linarith)
          linarith
      calc (massOf η) ^ (-θ) * ψ (atomWeights η)
          ≤ (massOf η) ^ (-θ) * (2 * C) :=
            mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (hC (atomWeights η))).2]) hnn_M
        _ ≤ (1 + (massOf η) ^ (-1 : ℝ)) * (2 * C) :=
            mul_le_mul_of_nonneg_right hM_le (by linarith)
        _ = bound η := by dsimp only [bound]; ring
    · filter_upwards [hae_pos_M] with η hM
      have hpow : Tendsto (fun θ : ℝ ↦ (massOf η) ^ (-θ)) (𝓝 0) (𝓝 ((massOf η) ^ (0 : ℝ))) := by
        simpa using (continuous_const.rpow continuous_neg fun _ ↦ Or.inl hM.ne').tendsto 0
      simpa [Real.rpow_zero] using
        (hpow.mono_left nhdsWithin_le_nhds).mul_const (ψ (atomWeights η))
  have hlim_ψ :
      Tendsto (fun θ : ℝ ↦ ∫ w, ψ w ∂pkGammaLaw (θ / α) L)
        (𝓝[>] 0) (𝓝 (∫ η, ψ (atomWeights η) ∂μ₀)) := by
    have hprod := hlim_κ.mul hlim_int
    rw [one_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with θ (hθ : 0 < θ)
    exact (hint_eq hθ hψ_meas hψ_nn hψ_bd).symm
  have hlim_sub :
      Tendsto (fun θ : ℝ ↦ (∫ w, ψ w ∂pkGammaLaw (θ / α) L) - C)
        (𝓝[>] 0) (𝓝 ((∫ η, ψ (atomWeights η) ∂μ₀) - C)) :=
    hlim_ψ.sub_const C
  have hrhs : (∫ η, ψ (atomWeights η) ∂μ₀) - C = ∫ w, Φ w ∂poissonKingmanLaw L_st := by
    have hint_Φ : Integrable Φ (poissonKingmanLaw L_st) :=
      let _ := isProbabilityMeasure_poissonKingmanLaw hL_st
      Integrable.of_bound hΦ_meas.aestronglyMeasurable C (ae_of_all _ hC)
    have hint_Φη : Integrable (fun η : Measure ℝ ↦ Φ (atomWeights η)) μ₀ := by
      rw [← hweight_map] at hint_Φ
      exact (integrable_map_measure hint_Φ.aestronglyMeasurable
        measurable_atomWeights_pi.aemeasurable).mp hint_Φ
    have heq_int : ∫ η, ψ (atomWeights η) ∂μ₀ = (∫ η, Φ (atomWeights η) ∂μ₀) + C := by
      dsimp only [ψ]
      rw [integral_add hint_Φη (integrable_const C), integral_const, probReal_univ, one_smul]
    rw [heq_int, add_sub_cancel_right, ← integral_map measurable_atomWeights_pi.aemeasurable
      hΦ_meas.aestronglyMeasurable, hweight_map]
  rw [hrhs] at hlim_sub
  refine hlim_sub.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with θ (hθ : 0 < θ)
  let _ : IsProbabilityMeasure (pkGammaLaw (θ / α) L) :=
    isProbabilityMeasure_pkGammaLaw (div_pos hθ hα0) hL
  have hint_Φ : Integrable Φ (pkGammaLaw (θ / α) L) :=
    Integrable.of_bound hΦ_meas.aestronglyMeasurable C (ae_of_all _ hC)
  dsimp only [ψ]
  rw [integral_add hint_Φ (integrable_const C), integral_const, probReal_univ, one_smul,
    add_sub_cancel_right]

end TiltingAndLimit

end PaperLib.ProbabilityTheory
