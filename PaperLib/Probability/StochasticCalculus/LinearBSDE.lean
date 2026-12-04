module

public import PaperLib.Probability.StochasticCalculus.ItoProcess
public import PaperLib.Probability.StochasticCalculus.MartingaleRepresentation

import PaperLib.Probability.FunctionalLimit.Donsker
import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization

/-!
# Backward Stochastic Differential Equations and BSDE–Itô Duality

Scalar real-valued `L²` Brownian backward stochastic differential equations (BSDEs) on raw
filtrations over a finite horizon `[0, T]`, Pardoux–Peng existence and uniqueness under the natural
(or null-augmented natural) Brownian filtration, conditional-expectation representation, and the
adjoint BSDE–Itô duality identity.

## Main declarations

* `ProbabilityTheory.IsLipschitzBSDEDriver`, `isLipschitzBSDEDriver_def`,
  `isLipschitzBSDEDriver_iff`
* `ProbabilityTheory.linearBSDEDriver`, `linearBSDEDriver_def`, `linearBSDEDriver_apply`,
  `isLipschitzBSDEDriver_linearBSDEDriver`
* `ProbabilityTheory.IsBrownianBSDESolution`, `isBrownianBSDESolution_def`,
  `isBrownianBSDESolution_iff`, `IsBrownianBSDESolution.isBrownianItoProcess_stopped`,
  `IsBrownianBSDESolution.unique`, `IsBrownianBSDESolution.condExp_ae_eq`,
  `IsBrownianBSDESolution.condExp_ae_eq_of_indep`,
  `IsBrownianBSDESolution.integral_mul_itoProcess_eq`,
  `IsBrownianBSDESolution.integral_itoProcess_drift_diffusion_eq`
* `TauCeti.Probability.IsFilteredPreBrownianReal.exists_isBrownianBSDESolution`,
  `brownianBSDESolution`, `brownianBSDEControl`, `brownianBSDESolution_def`,
  `brownianBSDEControl_def`, `isStronglyPredictable_brownianBSDESolution`,
  `brownianBSDEControl_eq_zero_of_gt`, `isBrownianBSDESolution_brownianBSDESolution`
* `ProbabilityTheory.exists_nontrivial_isBrownianBSDESolution`,
  `ProbabilityTheory.exists_nontrivial_not_isBrownianBSDESolution`
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology InnerProductSpace

section PrivateHelpers

private lemma timeMeasure_eq_restrict_nnvolume (t : ℝ≥0) :
    timeMeasure t = nnvolume.restrict (Set.Ioc 0 t) := by
  rw [timeMeasure_def, nnvolume_def]

private lemma ae_timeMeasure_le (t : ℝ≥0) : ∀ᵐ u ∂(timeMeasure t), u ≤ t := by
  rw [timeMeasure_def]; exact (ae_restrict_mem measurableSet_Ioc).mono fun _ hu ↦ hu.2

private lemma ae_prod_timeMeasure_le {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (t : ℝ≥0) : ∀ᵐ p ∂((timeMeasure t).prod P), p.1 ≤ t :=
  Measure.quasiMeasurePreserving_fst.ae (ae_timeMeasure_le t)

private lemma ae_prod_of_indist {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X Y : ℝ≥0 → Ω → ℝ} (hind : X ≡ᵐ[P] Y) (t : ℝ≥0) :
    Function.uncurry X =ᵐ[(timeMeasure t).prod P] Function.uncurry Y :=
  (Measure.quasiMeasurePreserving_snd.ae hind).mono fun ⟨u, _⟩ h ↦ h u

private lemma timeMeasure_sub_eq_setIntegral {s t : ℝ≥0} (hst : s ≤ t) {f : ℝ≥0 → ℝ}
    (hf : IntegrableOn f (Set.Ioc 0 t) nnvolume) :
    (∫ u, f u ∂(timeMeasure t)) - ∫ u, f u ∂(timeMeasure s) =
      ∫ u in Set.Ioc s t, f u ∂(timeMeasure t) := by
  have hsub : Set.Ioc s t ⊆ Set.Ioc 0 t := Set.Ioc_subset_Ioc zero_le le_rfl
  rw [timeMeasure_eq_restrict_nnvolume t, timeMeasure_eq_restrict_nnvolume s,
    Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr hsub,
    ← Ioc_union_Ioc_eq_Ioc zero_le hst,
    setIntegral_union
      (disjoint_left.mpr fun _ (h1 : _ ∈ Ioc 0 s) (h2 : _ ∈ Ioc s t) ↦ h1.2.not_gt h2.1)
      measurableSet_Ioc (hf.mono_set (Ioc_subset_Ioc_right hst)) (hf.mono_set hsub),
    add_sub_cancel_left]

private lemma integral_timeMeasure_eq_min_of_gt_zero {T : ℝ≥0} {f : ℝ≥0 → ℝ}
    (hf0 : ∀ s, T < s → f s = 0) (t : ℝ≥0) :
    ∫ s, f s ∂(timeMeasure t) = ∫ s, f s ∂(timeMeasure (min t T)) := by
  rcases le_total t T with htT | hTt
  · rw [min_eq_left htT]
  · rw [min_eq_right hTt, timeMeasure_eq_restrict_nnvolume t, timeMeasure_eq_restrict_nnvolume T]
    have hcongr : Set.EqOn f 0 (Set.Ioc T t) := fun s hs ↦ hf0 s hs.1
    by_cases hint : IntegrableOn f (Set.Ioc 0 T) nnvolume
    · rw [← Ioc_union_Ioc_eq_Ioc zero_le hTt, setIntegral_union
        (disjoint_left.mpr fun _ (h1 : _ ∈ Ioc 0 T) (h2 : _ ∈ Ioc T t) ↦ h1.2.not_gt h2.1)
        measurableSet_Ioc hint
        ((integrableOn_zero (μ := nnvolume)).congr_fun hcongr.symm measurableSet_Ioc),
        setIntegral_congr_fun measurableSet_Ioc hcongr]; simp
    · rw [integral_undef (fun (hi : IntegrableOn f (Set.Ioc 0 t) nnvolume) ↦
        hint (hi.mono_set (Ioc_subset_Ioc_right hTt))), integral_undef hint]

private lemma brownianIntegrable_of_memLp_timeMeasure_of_gt_zero {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [SFinite P] {T : ℝ≥0}
    {g : ℝ≥0 → Ω → ℝ} (hg_pred : IsStronglyPredictable ℱ g) (hg0 : ∀ t ω, T < t → g t ω = 0)
    (hg_lp : MemLp (Function.uncurry g) 2 ((timeMeasure T).prod P)) :
    BrownianIntegrable ℱ P g := by
  refine ⟨hg_pred, fun S ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
  have haesm (S' : ℝ≥0) : AEStronglyMeasurable (Function.uncurry g) ((timeMeasure S').prod P) :=
    (hg_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable
  refine lt_of_le_of_lt ?_ hg_lp.eLpNorm_lt_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top (haesm S),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top (haesm T)]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  have hsub_meas : ((timeMeasure S).prod P).restrict (Iic T ×ˢ Set.univ) ≤
      (timeMeasure T).prod P := by
    rw [← Measure.prod_restrict]; refine Measure.prod_mono ?_ Measure.restrict_le_self
    rw [timeMeasure_def, timeMeasure_def, Measure.restrict_restrict measurableSet_Iic]
    exact Measure.restrict_mono (s := Iic T ∩ Ioc 0 S) (s' := Ioc 0 T)
      (fun _ ht ↦ ⟨ht.2.1, ht.1⟩) le_rfl
  refine (setLIntegral_eq_of_support_subset fun q hq ↦ ?_).symm.trans_le
    (lintegral_mono' hsub_meas le_rfl)
  rw [Set.mem_prod]; refine ⟨?_, trivial⟩
  by_contra hnot; apply Function.mem_support.mp hq
  rw [Function.uncurry_apply_pair, hg0 q.1 q.2 (lt_of_not_ge hnot), eNorm_zero,
    ENNReal.zero_rpow_of_pos (by norm_num)]

private lemma isStronglyPredictable_ite_comp_of_lipschitz {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {F : ℝ≥0 → Ω → ℝ → ℝ → ℝ}
    (hF_pred : ∀ y z : ℝ, IsStronglyPredictable ℱ (fun t ω ↦ F t ω y z)) {L : ℝ} (hL0 : 0 ≤ L)
    (hF_lip : ∀ t ≤ T, ∀ ω y₁ y₂ z₁ z₂,
      |F t ω y₁ z₁ - F t ω y₂ z₂| ≤ L * (|y₁ - y₂| + |z₁ - z₂|))
    {Y Z : ℝ≥0 → Ω → ℝ} (hY : IsStronglyPredictable ℱ Y) (hZ : IsStronglyPredictable ℱ Z) :
    IsStronglyPredictable ℱ (fun t ω ↦ if t ≤ T then F t ω (Y t ω) (Z t ω) else 0) := by
  classical
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  let q (n : ℕ) (x : ℝ) : ℝ := (⌊x * (2 : ℝ) ^ n⌋ : ℝ) / (2 : ℝ) ^ n
  let approx (n : ℕ) (p : ℝ≥0 × Ω) : ℝ :=
    if p.1 ≤ T then F p.1 p.2 (q n (Y p.1 p.2)) (q n (Z p.1 p.2)) else 0
  have h_approx_meas (n : ℕ) : StronglyMeasurable (approx n) := by
    refine Measurable.stronglyMeasurable fun U hU ↦ ?_
    let S_gt : Set (ℝ≥0 × Ω) := {p | ¬ p.1 ≤ T}
    have hS_gt : MeasurableSet S_gt := (ℱ.measurable_fst_predictable measurableSet_Iic).compl
    let E (jk : ℤ × ℤ) : Set (ℝ≥0 × Ω) := {p | p.1 ≤ T} ∩
      ({p | (jk.1 : ℝ) ≤ Y p.1 p.2 * (2 : ℝ) ^ n} ∩
        {p | Y p.1 p.2 * (2 : ℝ) ^ n < (jk.1 : ℝ) + 1}) ∩
      ({p | (jk.2 : ℝ) ≤ Z p.1 p.2 * (2 : ℝ) ^ n} ∩
        {p | Z p.1 p.2 * (2 : ℝ) ^ n < (jk.2 : ℝ) + 1})
    have hE_meas (jk : ℤ × ℤ) : MeasurableSet (E jk) :=
      ((ℱ.measurable_fst_predictable measurableSet_Iic).inter
        ((measurableSet_le measurable_const (hY.measurable.mul_const _)).inter
          (measurableSet_lt (hY.measurable.mul_const _) measurable_const))).inter
        ((measurableSet_le measurable_const (hZ.measurable.mul_const _)).inter
          (measurableSet_lt (hZ.measurable.mul_const _) measurable_const))
    have hpre : approx n ⁻¹' U = (S_gt ∩ if (0 : ℝ) ∈ U then Set.univ else ∅) ∪
        ⋃ jk : ℤ × ℤ, E jk ∩ (fun p : ℝ≥0 × Ω ↦
          F p.1 p.2 ((jk.1 : ℝ) / (2 : ℝ) ^ n) ((jk.2 : ℝ) / (2 : ℝ) ^ n)) ⁻¹' U := by
      ext p; by_cases hp : p.1 ≤ T
      · have hp_not : p ∉ S_gt := fun h ↦ h hp
        simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_iUnion,
          approx, hp, ↓reduceIte, hp_not, false_and, false_or]
        refine ⟨fun hmem ↦ ⟨(⌊Y p.1 p.2 * (2 : ℝ) ^ n⌋, ⌊Z p.1 p.2 * (2 : ℝ) ^ n⌋), ?_, hmem⟩, ?_⟩
        · dsimp only [E]
          exact ⟨⟨hp, Int.floor_le (Y p.1 p.2 * (2 : ℝ) ^ n),
            Int.lt_floor_add_one (Y p.1 p.2 * (2 : ℝ) ^ n)⟩,
            Int.floor_le (Z p.1 p.2 * (2 : ℝ) ^ n), Int.lt_floor_add_one (Z p.1 p.2 * (2 : ℝ) ^ n)⟩
        · rintro ⟨⟨j, k⟩, ⟨⟨_, hj1, hj2⟩, hk1, hk2⟩, hmem⟩
          have hj : ⌊Y p.1 p.2 * (2 : ℝ) ^ n⌋ = j := Int.floor_eq_iff.mpr ⟨hj1, hj2⟩
          have hk : ⌊Z p.1 p.2 * (2 : ℝ) ^ n⌋ = k := Int.floor_eq_iff.mpr ⟨hk1, hk2⟩
          simpa only [q, hj, hk] using hmem
      · have hp_in : p ∈ S_gt := hp
        have hempty (jk : ℤ × ℤ) : p ∉ E jk := fun h ↦ hp h.1.1
        simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_iUnion,
          approx, hp, ↓reduceIte, hp_in, true_and, hempty, false_and]
        by_cases h0 : (0 : ℝ) ∈ U <;> simp [h0]
    rw [hpre]
    exact (hS_gt.inter (by by_cases h0 : (0 : ℝ) ∈ U <;> simp [h0])).union
      (MeasurableSet.iUnion fun jk ↦ (hE_meas jk).inter
        ((hF_pred ((jk.1 : ℝ) / (2 : ℝ) ^ n) ((jk.2 : ℝ) / (2 : ℝ) ^ n)).measurable hU))
  refine stronglyMeasurable_of_tendsto atTop h_approx_meas (tendsto_pi_nhds.mpr fun p ↦ ?_)
  dsimp only [Function.uncurry, approx]; by_cases hp : p.1 ≤ T
  · simp only [hp, ↓reduceIte]
    have hq_sub (x : ℝ) (n : ℕ) : |q n x - x| ≤ (1 / 2 : ℝ) ^ n := by
      have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have h1 := Int.floor_le (x * (2 : ℝ) ^ n); have h2 := Int.lt_floor_add_one (x * (2 : ℝ) ^ n)
      rw [show (1 / 2 : ℝ) ^ n = 1 / (2 : ℝ) ^ n by rw [one_div_pow], abs_le]; dsimp only [q]
      have hmul : x = x * (2 : ℝ) ^ n / (2 : ℝ) ^ n := (mul_div_cancel_right₀ x hpos.ne').symm
      exact ⟨by nth_rw 2 [hmul]; rw [← sub_div, ← neg_div, div_le_div_iff_of_pos_right hpos]
                linarith,
        by nth_rw 2 [hmul]; rw [← sub_div, div_le_div_iff_of_pos_right hpos]; linarith⟩
    have htend0 : Tendsto (fun n : ℕ ↦ L * (2 * (1 / 2 : ℝ) ^ n)) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul 2).const_mul L
    rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [(tendsto_order.mp htend0).2 ε hε] with n hn
    rw [Real.dist_eq]
    exact (hF_lip p.1 hp p.2 _ _ _ _).trans_lt ((mul_le_mul_of_nonneg_left
      (by linarith [hq_sub (Y p.1 p.2) n, hq_sub (Z p.1 p.2) n]) hL0).trans_lt hn)
  · simp [hp]

private lemma memLp_uncurry_of_sSup {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [SFinite P]
    {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ} {t : ℝ≥0} (hX_ad : StronglyAdapted ℱ X)
    (hX_c : ∀ᵐ ω ∂P, Continuous (fun r ↦ X r ω))
    (hX_sup : MemLp (fun ω ↦ sSup ((fun r ↦ |X r ω|) '' Set.Icc 0 t)) 2 P) :
    MemLp (Function.uncurry X) 2 ((timeMeasure t).prod P) := by
  obtain ⟨Xpred, hXpred, hind⟩ := hX_ad.exists_isStronglyPredictable_indist_of_ae_isLeftContinuous
    (hX_c.mono fun _ hω ↦ hω.isLeftContinuous)
  refine (hX_sup.comp_snd (timeMeasure t)).mono
    ((hXpred.mono ℱ.predictable_le_prod).aestronglyMeasurable.congr (ae_prod_of_indist hind t)) ?_
  filter_upwards [ae_prod_timeMeasure_le P t, Measure.quasiMeasurePreserving_snd.ae hX_c]
    with ⟨u, ω⟩ hut hcω
  have hle : |X u ω| ≤ sSup ((fun r ↦ |X r ω|) '' Set.Icc 0 t) :=
    le_csSup (isCompact_Icc.image hcω.abs).bddAbove ⟨u, ⟨zero_le, hut⟩, rfl⟩
  change ‖X u ω‖ ≤ ‖sSup ((fun r ↦ |X r ω|) '' Set.Icc 0 t)‖
  rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ((abs_nonneg _).trans hle)]

private lemma memLp_uncurry_of_itoProcess {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {hW : IsFilteredPreBrownianReal ℱ W P}
    {X₀ : Ω → ℝ} {b σ X : ℝ≥0 → Ω → ℝ}
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hX : IsBrownianItoProcess hW X₀ b σ X)
    (t : ℝ≥0) : MemLp (Function.uncurry X) 2 ((timeMeasure t).prod P) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  exact memLp_uncurry_of_sSup hX.stronglyAdapted hX.ae_continuous (hX.memLp_sSup_abs_Icc hc t)

private lemma integrable_exp_mul_of_integrable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {T : ℝ≥0} {φ : ℝ≥0 × Ω → ℝ} (β : ℝ)
    (hφ : Integrable φ ((timeMeasure T).prod P)) :
    Integrable (fun p : ℝ≥0 × Ω ↦ Real.exp (β * (p.1 : ℝ)) * φ p) ((timeMeasure T).prod P) := by
  refine hφ.bdd_mul (((Continuous.measurable (by fun_prop : Continuous fun s : ℝ≥0 ↦
      Real.exp (β * (s : ℝ)))).comp measurable_fst).aestronglyMeasurable)
    (c := Real.exp (|β| * (T : ℝ))) ?_
  filter_upwards [ae_prod_timeMeasure_le P T] with p hpT
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (le_abs_self β) p.1.coe_nonneg).trans
    (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hpT) (abs_nonneg β)))

private lemma integral_exp_weighted_ito_energy_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {hW : IsFilteredPreBrownianReal ℱ W P} {T : ℝ≥0} {ΔY₀ : Ω → ℝ} {Δg Δσ ΔY : ℝ≥0 → Ω → ℝ}
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hΔ : IsBrownianItoProcess hW ΔY₀ (fun s ω ↦ -Δg s ω) Δσ ΔY) (hΔT : ΔY T =ᵐ[P] 0) (β : ℝ) :
    ∫ p, Real.exp (β * (p.1 : ℝ)) * (β * (ΔY p.1 p.2) ^ 2 + (Δσ p.1 p.2) ^ 2)
        ∂((timeMeasure T).prod P) ≤
      ∫ p, Real.exp (β * (p.1 : ℝ)) * (2 * ΔY p.1 p.2 * Δg p.1 p.2)
        ∂((timeMeasure T).prod P) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let μ := (timeMeasure T).prod P
  have hΔY_lp := memLp_uncurry_of_itoProcess hc hΔ T
  have hΔg_lp : MemLp (Function.uncurry Δg) 2 μ := by
    simpa only [Function.uncurry, neg_neg] using
      (hΔ.brownianIntegrable_drift.const_mul (-1)).memLp_timeMeasure T |>.ae_eq
        (.of_forall fun p ↦ by simp)
  have hΔσ_lp := hΔ.brownianIntegrable_diffusion.memLp_timeMeasure T
  have h1_int : Integrable (fun p : ℝ≥0 × Ω ↦
      Real.exp (β * (p.1 : ℝ)) * (β * (ΔY p.1 p.2) ^ 2 + (Δσ p.1 p.2) ^ 2)) μ :=
    integrable_exp_mul_of_integrable β ((hΔY_lp.integrable_sq.const_mul β).add hΔσ_lp.integrable_sq)
  have h2_int : Integrable (fun p : ℝ≥0 × Ω ↦
      Real.exp (β * (p.1 : ℝ)) * (2 * ΔY p.1 p.2 * Δg p.1 p.2)) μ :=
    integrable_exp_mul_of_integrable β ((hΔY_lp.integrable_mul hΔg_lp).const_mul 2 |>.congr
      (.of_forall fun _ ↦ by dsimp only [Function.uncurry, Pi.mul_apply]; ring))
  have hf : ∀ s ∈ Set.Icc (0 : ℝ) T,
      HasDerivWithinAt (fun x ↦ Real.exp (β * x)) (β * Real.exp (β * s)) (Set.Icc (0 : ℝ) T) s :=
    fun s _ ↦ by
      simpa only [mul_one, mul_comm (Real.exp _)] using
        (((hasDerivAt_id' s).const_mul β).exp).hasDerivWithinAt
  have hdet := hΔ.integral_mul_det_eq hc hΔ T hf (by fun_prop)
  have hT0 : ∫ ω, ΔY T ω * ΔY T ω ∂P = 0 := by
    rw [integral_congr_ae (g := fun _ ↦ (0 : ℝ))
      (hΔT.mono fun ω hω ↦ by have h0 : ΔY T ω = 0 := hω; simp [h0]), integral_zero]
  have h0_nonneg : 0 ≤ Real.exp (β * 0) * ∫ ω, ΔY₀ ω * ΔY₀ ω ∂P :=
    mul_nonneg (Real.exp_pos _).le (integral_nonneg fun ω ↦ mul_self_nonneg (ΔY₀ ω))
  rw [hT0, mul_zero, zero_sub] at hdet
  have hYY_int : Integrable (fun p : ℝ≥0 × Ω ↦
      β * Real.exp (β * (p.1 : ℝ)) * (ΔY p.1 p.2 * ΔY p.1 p.2)) μ :=
    (integrable_exp_mul_of_integrable β (hΔY_lp.integrable_sq.const_mul β)).congr
      (.of_forall fun _ ↦ by dsimp only [Function.uncurry]; ring)
  have hrest_int : Integrable (fun p : ℝ≥0 × Ω ↦ Real.exp (β * (p.1 : ℝ)) *
      (ΔY p.1 p.2 * -Δg p.1 p.2 + -Δg p.1 p.2 * ΔY p.1 p.2 + Δσ p.1 p.2 * Δσ p.1 p.2)) μ :=
    integrable_exp_mul_of_integrable β
      (((hΔY_lp.integrable_mul hΔg_lp).neg.add (hΔg_lp.integrable_mul hΔY_lp).neg).add
        hΔσ_lp.integrable_sq |>.congr (.of_forall fun _ ↦ by
          dsimp only [Function.uncurry, Pi.add_apply, Pi.mul_apply, Pi.neg_apply]; ring))
  have hrhs_eq : ∫ p, (Real.exp (β * (p.1 : ℝ)) * (β * (ΔY p.1 p.2) ^ 2 + (Δσ p.1 p.2) ^ 2) -
      Real.exp (β * (p.1 : ℝ)) * (2 * ΔY p.1 p.2 * Δg p.1 p.2)) ∂μ =
      ∫ s in Set.Ioc (0 : ℝ) T,
        (β * Real.exp (β * s) * ∫ ω, ΔY s.toNNReal ω * ΔY s.toNNReal ω ∂P +
          Real.exp (β * s) * ∫ ω, (ΔY s.toNNReal ω * -Δg s.toNNReal ω +
            -Δg s.toNNReal ω * ΔY s.toNNReal ω + Δσ s.toNNReal ω * Δσ s.toNNReal ω) ∂P) := by
    have hpt : (fun p : ℝ≥0 × Ω ↦
        Real.exp (β * (p.1 : ℝ)) * (β * (ΔY p.1 p.2) ^ 2 + (Δσ p.1 p.2) ^ 2) -
          Real.exp (β * (p.1 : ℝ)) * (2 * ΔY p.1 p.2 * Δg p.1 p.2)) =
        fun p ↦ β * Real.exp (β * (p.1 : ℝ)) * (ΔY p.1 p.2 * ΔY p.1 p.2) +
          Real.exp (β * (p.1 : ℝ)) * (ΔY p.1 p.2 * -Δg p.1 p.2 +
            -Δg p.1 p.2 * ΔY p.1 p.2 + Δσ p.1 p.2 * Δσ p.1 p.2) := by ext p; ring
    have hL1 := hYY_int.integral_prod_left; have hL2 := hrest_int.integral_prod_left
    simp_rw [integral_const_mul] at hL1 hL2
    rw [hpt, integral_add hYY_int hrest_int, integral_prod _ hYY_int, integral_prod _ hrest_int]
    simp_rw [integral_const_mul]
    rw [← integral_add hL1 hL2, integral_timeMeasure_eq_setIntegral]
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by rw [Real.coe_toNNReal s hs.1.le]
  have hsub_le : (∫ p, Real.exp (β * (p.1 : ℝ)) * (β * (ΔY p.1 p.2) ^ 2 + (Δσ p.1 p.2) ^ 2) ∂μ) -
      ∫ p, Real.exp (β * (p.1 : ℝ)) * (2 * ΔY p.1 p.2 * Δg p.1 p.2) ∂μ ≤ 0 := by
    rw [← integral_sub h1_int h2_int, hrhs_eq, ← hdet]; linarith
  linarith

end PrivateHelpers

namespace ProbabilityTheory

/-! ### BSDE Driver and Solution Predicates -/

section BSDEDefs

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- `IsLipschitzBSDEDriver ℱ P T F` states that `F : ℝ≥0 → Ω → ℝ → ℝ → ℝ` is a standard
`L²`-Lipschitz BSDE driver on `[0, T]`: for each `(y, z) ∈ ℝ²`, `(t, ω) ↦ F t ω y z` is strongly
`ℱ`-predictable, `(t, ω) ↦ F t ω 0 0` belongs to `L²((timeMeasure T).prod P)`, and `F` is
uniformly Lipschitz in `(y, z)` on `[0, T] × Ω`. -/
def IsLipschitzBSDEDriver (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0)
    (F : ℝ≥0 → Ω → ℝ → ℝ → ℝ) : Prop :=
  (∀ y z : ℝ, IsStronglyPredictable ℱ (fun t ω ↦ F t ω y z)) ∧
    MemLp (Function.uncurry (fun t ω ↦ F t ω 0 0)) 2 ((timeMeasure T).prod P) ∧
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t ≤ T, ∀ ω y₁ y₂ z₁ z₂,
      |F t ω y₁ z₁ - F t ω y₂ z₂| ≤ L * (|y₁ - y₂| + |z₁ - z₂|)

/-- Definitional unfolding lemma for `IsLipschitzBSDEDriver`. -/
theorem isLipschitzBSDEDriver_def (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0)
    (F : ℝ≥0 → Ω → ℝ → ℝ → ℝ) : IsLipschitzBSDEDriver ℱ P T F =
      ((∀ y z : ℝ, IsStronglyPredictable ℱ (fun t ω ↦ F t ω y z)) ∧
        MemLp (Function.uncurry (fun t ω ↦ F t ω 0 0)) 2 ((timeMeasure T).prod P) ∧
        ∃ L : ℝ, 0 ≤ L ∧ ∀ t ≤ T, ∀ ω y₁ y₂ z₁ z₂,
          |F t ω y₁ z₁ - F t ω y₂ z₂| ≤ L * (|y₁ - y₂| + |z₁ - z₂|)) := by rfl

/-- Definitional `↔` characterization of `IsLipschitzBSDEDriver`. -/
@[simp, grind =]
theorem isLipschitzBSDEDriver_iff {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
    {F : ℝ≥0 → Ω → ℝ → ℝ → ℝ} : IsLipschitzBSDEDriver ℱ P T F ↔
      (∀ y z : ℝ, IsStronglyPredictable ℱ (fun t ω ↦ F t ω y z)) ∧
        MemLp (Function.uncurry (fun t ω ↦ F t ω 0 0)) 2 ((timeMeasure T).prod P) ∧
        ∃ L : ℝ, 0 ≤ L ∧ ∀ t ≤ T, ∀ ω y₁ y₂ z₁ z₂,
          |F t ω y₁ z₁ - F t ω y₂ z₂| ≤ L * (|y₁ - y₂| + |z₁ - z₂|) := by rfl

/-- Extract fixed-state strong predictability from `IsLipschitzBSDEDriver`. -/
theorem IsLipschitzBSDEDriver.isStronglyPredictable_eval {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {T : ℝ≥0} {F : ℝ≥0 → Ω → ℝ → ℝ → ℝ} (h : IsLipschitzBSDEDriver ℱ P T F) (y z : ℝ) :
    IsStronglyPredictable ℱ (fun t ω ↦ F t ω y z) := h.1 y z

/-- Extract `L²((timeMeasure T).prod P)` integrability at `(0, 0)` from `IsLipschitzBSDEDriver`. -/
theorem IsLipschitzBSDEDriver.memLp_zero {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
    {F : ℝ≥0 → Ω → ℝ → ℝ → ℝ} (h : IsLipschitzBSDEDriver ℱ P T F) :
    MemLp (Function.uncurry (fun t ω ↦ F t ω 0 0)) 2 ((timeMeasure T).prod P) := h.2.1

/-- Extract the uniform `(y, z)`-Lipschitz bound on `[0, T]` from `IsLipschitzBSDEDriver`. -/
theorem IsLipschitzBSDEDriver.exists_lipschitz {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
    {F : ℝ≥0 → Ω → ℝ → ℝ → ℝ} (h : IsLipschitzBSDEDriver ℱ P T F) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t ≤ T, ∀ ω y₁ y₂ z₁ z₂,
      |F t ω y₁ z₁ - F t ω y₂ z₂| ≤ L * (|y₁ - y₂| + |z₁ - z₂|) := h.2.2

/-- Substituting strongly predictable processes `(Y, Z)` into an `IsLipschitzBSDEDriver` truncated
at `T` yields a strongly predictable process. -/
theorem IsLipschitzBSDEDriver.isStronglyPredictable_ite_le {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {T : ℝ≥0} {F : ℝ≥0 → Ω → ℝ → ℝ → ℝ} (hF : IsLipschitzBSDEDriver ℱ P T F)
    {Y Z : ℝ≥0 → Ω → ℝ} (hY : IsStronglyPredictable ℱ Y) (hZ : IsStronglyPredictable ℱ Z) :
    IsStronglyPredictable ℱ (fun t ω ↦ if t ≤ T then F t ω (Y t ω) (Z t ω) else 0) := by
  obtain ⟨L, hL0, hLip⟩ := hF.exists_lipschitz
  exact isStronglyPredictable_ite_comp_of_lipschitz hF.isStronglyPredictable_eval hL0 hLip hY hZ

/-- Substituting strongly predictable `L²((timeMeasure T).prod P)` processes `(Y, Z)` into an
`IsLipschitzBSDEDriver` truncated at `T` yields a `BrownianIntegrable` process. -/
theorem IsLipschitzBSDEDriver.brownianIntegrable_ite_le {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [SFinite P] {T : ℝ≥0} {F : ℝ≥0 → Ω → ℝ → ℝ → ℝ} (hF : IsLipschitzBSDEDriver ℱ P T F)
    {Y Z : ℝ≥0 → Ω → ℝ} (hY : IsStronglyPredictable ℱ Y) (hZ : IsStronglyPredictable ℱ Z)
    (hY_lp : MemLp (Function.uncurry Y) 2 ((timeMeasure T).prod P))
    (hZ_lp : MemLp (Function.uncurry Z) 2 ((timeMeasure T).prod P)) :
    BrownianIntegrable ℱ P (fun t ω ↦ if t ≤ T then F t ω (Y t ω) (Z t ω) else 0) := by
  obtain ⟨L, _, hLip⟩ := hF.exists_lipschitz
  have hg_pred := hF.isStronglyPredictable_ite_le hY hZ
  refine brownianIntegrable_of_memLp_timeMeasure_of_gt_zero hg_pred
    (fun _ _ ht ↦ ite_eq_right (not_le_of_gt ht)) ?_
  let μ := (timeMeasure T).prod P
  have hF0 : MemLp (fun p : ℝ≥0 × Ω ↦ |F p.1 p.2 0 0|) 2 μ := by
    simpa only [Real.norm_eq_abs, Function.uncurry] using hF.memLp_zero.norm
  have hYa : MemLp (fun p : ℝ≥0 × Ω ↦ |Y p.1 p.2|) 2 μ := by
    simpa only [Real.norm_eq_abs, Function.uncurry] using hY_lp.norm
  have hZa : MemLp (fun p : ℝ≥0 × Ω ↦ |Z p.1 p.2|) 2 μ := by
    simpa only [Real.norm_eq_abs, Function.uncurry] using hZ_lp.norm
  refine (hF0.add ((hYa.add hZa).const_mul L)).mono
    (hg_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable ?_
  filter_upwards [ae_prod_timeMeasure_le P T] with p hpT
  have hle : |F p.1 p.2 (Y p.1 p.2) (Z p.1 p.2)| ≤
      |F p.1 p.2 0 0| + L * (|Y p.1 p.2| + |Z p.1 p.2|) := by
    have hdiff := hLip p.1 hpT p.2 (Y p.1 p.2) 0 (Z p.1 p.2) 0
    simp only [sub_zero] at hdiff
    linarith [abs_sub_abs_le_abs_sub (F p.1 p.2 (Y p.1 p.2) (Z p.1 p.2)) (F p.1 p.2 0 0)]
  change ‖if p.1 ≤ T then F p.1 p.2 (Y p.1 p.2) (Z p.1 p.2) else 0‖ ≤
    ‖|F p.1 p.2 0 0| + L * (|Y p.1 p.2| + |Z p.1 p.2|)‖
  rwa [ite_eq_left hpT, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg ((abs_nonneg _).trans hle)]

/-- Affine-linear BSDE driver `F(t, ω, y, z) = A_t(ω) y + B_t(ω) z + C_t(ω)`. -/
def linearBSDEDriver {Ω : Type*} (A B C : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) (y z : ℝ) : ℝ :=
  A t ω * y + B t ω * z + C t ω

/-- Definitional unfolding lemma for `linearBSDEDriver`. -/
theorem linearBSDEDriver_def {Ω : Type*} (A B C : ℝ≥0 → Ω → ℝ) :
    linearBSDEDriver A B C = fun t ω y z ↦ A t ω * y + B t ω * z + C t ω := by rfl

/-- Pointwise evaluation of `linearBSDEDriver`. -/
@[simp, grind =]
theorem linearBSDEDriver_apply {Ω : Type*} (A B C : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) (y z : ℝ) :
    linearBSDEDriver A B C t ω y z = A t ω * y + B t ω * z + C t ω := by rfl

/-- If `A, B, C` are strongly predictable, `A` and `B` are uniformly bounded on `[0, T] × Ω`, and
`C` belongs to `L²((timeMeasure T).prod P)`, then `linearBSDEDriver A B C` satisfies
`IsLipschitzBSDEDriver ℱ P T`. -/
theorem isLipschitzBSDEDriver_linearBSDEDriver {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
    {A B C : ℝ≥0 → Ω → ℝ} (hA : IsStronglyPredictable ℱ A) (hB : IsStronglyPredictable ℱ B)
    (hC : IsStronglyPredictable ℱ C)
    (hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≤ T, ∀ ω, |A t ω| ≤ M ∧ |B t ω| ≤ M)
    (hC_lp : MemLp (Function.uncurry C) 2 ((timeMeasure T).prod P)) :
    IsLipschitzBSDEDriver ℱ P T (linearBSDEDriver A B C) := by
  refine ⟨fun y z ↦ ?_, by simpa [linearBSDEDriver_apply] using hC_lp, ?_⟩
  · rw [show (fun t ω ↦ linearBSDEDriver A B C t ω y z) =
      fun t ω ↦ (y * A t ω + z * B t ω) + C t ω by ext t ω; simp [linearBSDEDriver_apply]; ring]
    exact ((hA.const_mul y).add (hB.const_mul z)).add hC
  · obtain ⟨M, hM0, hAB⟩ := hbdd
    refine ⟨M, hM0, fun t ht ω y₁ y₂ z₁ z₂ ↦ ?_⟩
    obtain ⟨hAt, hBt⟩ := hAB t ht ω
    rw [show linearBSDEDriver A B C t ω y₁ z₁ - linearBSDEDriver A B C t ω y₂ z₂ =
      A t ω * (y₁ - y₂) + B t ω * (z₁ - z₂) by simp only [linearBSDEDriver_apply]; ring]
    calc |A t ω * (y₁ - y₂) + B t ω * (z₁ - z₂)|
        ≤ |A t ω| * |y₁ - y₂| + |B t ω| * |z₁ - z₂| := by
          simpa only [abs_mul] using abs_add_le (A t ω * (y₁ - y₂)) (B t ω * (z₁ - z₂))
      _ ≤ M * |y₁ - y₂| + M * |z₁ - z₂| :=
          add_le_add (mul_le_mul_of_nonneg_right hAt (abs_nonneg _))
            (mul_le_mul_of_nonneg_right hBt (abs_nonneg _))
      _ = M * (|y₁ - y₂| + |z₁ - z₂|) := by ring

/-- `IsBrownianBSDESolution hW T ξ F Y Z` characterizes `(Y, Z)` as an `L²` adapted continuous
solution pair on `[0, T]` to the backward stochastic differential equation
`Y_t = ξ + ∫_t^T F(s, Y_s, Z_s) ds - ∫_t^T Z_s dW_s` (`P`-a.s. for every `t ≤ T`). -/
def IsBrownianBSDESolution {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (T : ℝ≥0) (ξ : Ω → ℝ)
    (F : ℝ≥0 → Ω → ℝ → ℝ → ℝ) (Y Z : ℝ≥0 → Ω → ℝ) : Prop :=
  StronglyAdapted ℱ Y ∧ (∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω)) ∧
    MemLp (fun ω ↦ sSup ((fun s ↦ |Y s ω|) '' Set.Icc 0 T)) 2 P ∧ BrownianIntegrable ℱ P Z ∧
    BrownianIntegrable ℱ P (fun t ω ↦ if t ≤ T then F t ω (Y t ω) (Z t ω) else 0) ∧
    ∀ t ≤ T, Y t =ᵐ[P] fun ω ↦ ξ ω +
      (∫ s in Set.Ioc t T, F s ω (Y s ω) (Z s ω) ∂(timeMeasure T)) -
      (hW.itoIntegral Z T ω - hW.itoIntegral Z t ω)

/-- Definitional unfolding lemma for `IsBrownianBSDESolution`. -/
theorem isBrownianBSDESolution_def {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (T : ℝ≥0) (ξ : Ω → ℝ)
    (F : ℝ≥0 → Ω → ℝ → ℝ → ℝ) (Y Z : ℝ≥0 → Ω → ℝ) :
    IsBrownianBSDESolution hW T ξ F Y Z =
      (StronglyAdapted ℱ Y ∧ (∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω)) ∧
        MemLp (fun ω ↦ sSup ((fun s ↦ |Y s ω|) '' Set.Icc 0 T)) 2 P ∧ BrownianIntegrable ℱ P Z ∧
        BrownianIntegrable ℱ P (fun t ω ↦ if t ≤ T then F t ω (Y t ω) (Z t ω) else 0) ∧
        ∀ t ≤ T, Y t =ᵐ[P] fun ω ↦ ξ ω +
          (∫ s in Set.Ioc t T, F s ω (Y s ω) (Z s ω) ∂(timeMeasure T)) -
          (hW.itoIntegral Z T ω - hW.itoIntegral Z t ω)) := by rfl

/-- Definitional `↔` characterization of `IsBrownianBSDESolution`. -/
@[simp, grind =]
theorem isBrownianBSDESolution_iff {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {hW : IsFilteredPreBrownianReal ℱ W P} {T : ℝ≥0} {ξ : Ω → ℝ}
    {F : ℝ≥0 → Ω → ℝ → ℝ → ℝ} {Y Z : ℝ≥0 → Ω → ℝ} :
    IsBrownianBSDESolution hW T ξ F Y Z ↔
      StronglyAdapted ℱ Y ∧ (∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω)) ∧
        MemLp (fun ω ↦ sSup ((fun s ↦ |Y s ω|) '' Set.Icc 0 T)) 2 P ∧ BrownianIntegrable ℱ P Z ∧
        BrownianIntegrable ℱ P (fun t ω ↦ if t ≤ T then F t ω (Y t ω) (Z t ω) else 0) ∧
        ∀ t ≤ T, Y t =ᵐ[P] fun ω ↦ ξ ω +
          (∫ s in Set.Ioc t T, F s ω (Y s ω) (Z s ω) ∂(timeMeasure T)) -
          (hW.itoIntegral Z T ω - hW.itoIntegral Z t ω) := by rfl

end BSDEDefs

namespace IsBrownianBSDESolution

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {hW : IsFilteredPreBrownianReal ℱ W P} {T : ℝ≥0} {ξ : Ω → ℝ}
  {F : ℝ≥0 → Ω → ℝ → ℝ → ℝ} {Y Z : ℝ≥0 → Ω → ℝ}

/-- Extract strong `ℱ`-adaptedness of `Y` from `IsBrownianBSDESolution`. -/
theorem stronglyAdapted (h : IsBrownianBSDESolution hW T ξ F Y Z) : StronglyAdapted ℱ Y := h.1

/-- Extract almost-sure path continuity of `Y` from `IsBrownianBSDESolution`. -/
theorem ae_continuous (h : IsBrownianBSDESolution hW T ξ F Y Z) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω) := h.2.1

/-- Extract running-maximum `L²(P)` integrability of `Y` on `[0, T]` from
`IsBrownianBSDESolution`. -/
theorem memLp_sSup_abs_Icc (h : IsBrownianBSDESolution hW T ξ F Y Z) :
    MemLp (fun ω ↦ sSup ((fun s ↦ |Y s ω|) '' Set.Icc 0 T)) 2 P := h.2.2.1

/-- Extract `BrownianIntegrable` for the control process `Z` from `IsBrownianBSDESolution`. -/
theorem brownianIntegrable_control (h : IsBrownianBSDESolution hW T ξ F Y Z) :
    BrownianIntegrable ℱ P Z := h.2.2.2.1

/-- Extract `BrownianIntegrable` for the evaluated driver truncated at `T` from
`IsBrownianBSDESolution`. -/
theorem brownianIntegrable_driver (h : IsBrownianBSDESolution hW T ξ F Y Z) :
    BrownianIntegrable ℱ P (fun t ω ↦ if t ≤ T then F t ω (Y t ω) (Z t ω) else 0) := h.2.2.2.2.1

/-- Extract the backward integral equation at time `t ≤ T` from `IsBrownianBSDESolution`. -/
theorem ae_eq (h : IsBrownianBSDESolution hW T ξ F Y Z) {t : ℝ≥0} (ht : t ≤ T) :
    Y t =ᵐ[P] fun ω ↦ ξ ω +
      (∫ s in Set.Ioc t T, F s ω (Y s ω) (Z s ω) ∂(timeMeasure T)) -
      (hW.itoIntegral Z T ω - hW.itoIntegral Z t ω) := h.2.2.2.2.2 t ht

/-- At the terminal horizon `T`, `Y T =ᵐ[P] ξ`. -/
theorem ae_eq_terminal (h : IsBrownianBSDESolution hW T ξ F Y Z) : Y T =ᵐ[P] ξ :=
  (h.ae_eq le_rfl).mono fun _ hω ↦ by simpa using hω

/-- For every `t ≤ T`, the marginal `Y t` belongs to `L²(P)`. -/
theorem memLp_eval (h : IsBrownianBSDESolution hW T ξ F Y Z) {t : ℝ≥0} (ht : t ≤ T) :
    MemLp (Y t) 2 P := by
  refine h.memLp_sSup_abs_Icc.mono ((h.stronglyAdapted t).mono (ℱ.le t)).aestronglyMeasurable ?_
  filter_upwards [h.ae_continuous] with ω hcω
  have hle : |Y t ω| ≤ sSup ((fun s ↦ |Y s ω|) '' Set.Icc 0 T) :=
    le_csSup (isCompact_Icc.image hcω.abs).bddAbove ⟨t, ⟨zero_le, ht⟩, rfl⟩
  change ‖Y t ω‖ ≤ ‖sSup ((fun s ↦ |Y s ω|) '' Set.Icc 0 T)‖
  rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ((abs_nonneg _).trans hle)]

/-- The terminal condition `ξ` of an `IsBrownianBSDESolution` belongs to `L²(P)`. -/
theorem memLp_terminal (h : IsBrownianBSDESolution hW T ξ F Y Z) : MemLp ξ 2 P :=
  (h.memLp_eval le_rfl).ae_eq h.ae_eq_terminal

/-- The state process `Y` of an `IsBrownianBSDESolution` belongs to `L²((timeMeasure T).prod P)`. -/
theorem memLp_uncurry_timeMeasure (h : IsBrownianBSDESolution hW T ξ F Y Z) :
    MemLp (Function.uncurry Y) 2 ((timeMeasure T).prod P) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  exact memLp_uncurry_of_sSup h.stronglyAdapted h.ae_continuous h.memLp_sSup_abs_Icc

/-- **Forward Itô process bridge**: stopping the state process `Y` of an `IsBrownianBSDESolution`
at `T` yields an `L²` Brownian Itô process with initial value `Y 0`, drift
`-1_{[0, T]} F(·, Y, Z)`, and diffusion `1_{[0, T]} Z`. -/
theorem isBrownianItoProcess_stopped (h : IsBrownianBSDESolution hW T ξ F Y Z) :
    IsBrownianItoProcess hW (Y 0) (fun s ω ↦ -if s ≤ T then F s ω (Y s ω) (Z s ω) else 0)
      (fun s ω ↦ if s ≤ T then Z s ω else 0) (fun t ω ↦ Y (min t T) ω) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let g : ℝ≥0 → Ω → ℝ := fun s ω ↦ if s ≤ T then F s ω (Y s ω) (Z s ω) else 0
  let σT : ℝ≥0 → Ω → ℝ := fun s ω ↦ if s ≤ T then Z s ω else 0
  have hg := h.brownianIntegrable_driver
  have hb : BrownianIntegrable ℱ P (fun s ω ↦ -g s ω) := by
    simpa only [neg_one_mul] using hg.const_mul (-1)
  refine isBrownianItoProcess_iff.mpr ⟨h.stronglyAdapted 0, h.memLp_eval zero_le, hb,
    h.brownianIntegrable_control.ite_le_const T,
    fun t ↦ (h.stronglyAdapted (min t T)).mono (ℱ.mono (min_le_left t T)),
    h.ae_continuous.mono fun _ hcω ↦ hcω.comp (continuous_id.min continuous_const), fun t ↦ ?_⟩
  let u : ℝ≥0 := min t T; have huT : u ≤ T := min_le_right t T
  have hI_ae : (fun ω ↦ hW.itoIntegral Z u ω - hW.itoIntegral Z 0 ω) =ᵐ[P] hW.itoIntegral σT t := by
    by_cases hc : ∀ᵐ ω ∂P, Continuous (fun s ↦ W s ω)
    · filter_upwards [hW.itoIntegral_zero_ae_eq hc h.brownianIntegrable_control,
        (hW.itoIntegral_indicator_Iic_indist hc h.brownianIntegrable_control T).ae_eq_eval t]
        with ω h0 hstop
      have h0' : hW.itoIntegral Z 0 ω = 0 := h0
      have hstop' : hW.itoIntegral σT t ω = hW.itoIntegral Z u ω := hstop; linarith
    · have hZ0 : hW.itoIntegral Z = 0 := by rw [hW.itoIntegral_def, dite_eq_right fun h' ↦ hc h'.1]
      have hσ0 : hW.itoIntegral σT = 0 := by rw [hW.itoIntegral_def, dite_eq_right fun h' ↦ hc h'.1]
      exact .of_forall fun ω ↦ by simp [hZ0, hσ0]
  filter_upwards [h.ae_eq huT, h.ae_eq (zero_le : (0 : ℝ≥0) ≤ T),
    hg.locallyBrownianIntegrable.ae_integrableOn, hI_ae] with ω hYu hY0 hint hIω
  have h0T : ∫ s in Set.Ioc 0 T, F s ω (Y s ω) (Z s ω) ∂(timeMeasure T) =
      ∫ s, g s ω ∂(timeMeasure T) := by
    rw [setIntegral_congr_fun measurableSet_Ioc (fun s hs ↦ (ite_eq_left (c := s ≤ T) hs.2).symm),
      timeMeasure_restrict T T, min_self]
  have huT_int : ∫ s in Set.Ioc u T, F s ω (Y s ω) (Z s ω) ∂(timeMeasure T) =
      (∫ s, g s ω ∂(timeMeasure T)) - ∫ s, g s ω ∂(timeMeasure u) := by
    rw [setIntegral_congr_fun measurableSet_Ioc (fun s hs ↦ (ite_eq_left (c := s ≤ T) hs.2).symm),
      ← timeMeasure_sub_eq_setIntegral huT (hint T)]
  have hbt : ∫ s, -g s ω ∂(timeMeasure t) = -∫ s, g s ω ∂(timeMeasure u) := by
    rw [integral_neg, integral_timeMeasure_eq_min_of_gt_zero
      (fun s hs ↦ ite_eq_right (not_le_of_gt hs)) t]
  change Y u ω = Y 0 ω + (∫ s, -g s ω ∂(timeMeasure t)) + hW.itoIntegral σT t ω
  have hIω' : hW.itoIntegral Z u ω - hW.itoIntegral Z 0 ω = hW.itoIntegral σT t ω := hIω
  rw [hYu, hY0, h0T, huT_int, hbt, ← hIω']; ring

/-- **Uniqueness of `L²` Brownian BSDE solutions on `[0, T]`** under a Lipschitz driver bound. -/
theorem unique_of_lipschitz {Y₁ Z₁ Y₂ Z₂ : ℝ≥0 → Ω → ℝ}
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hLip : ∃ L : ℝ, 0 ≤ L ∧ ∀ t ≤ T, ∀ ω y₁ y₂ z₁ z₂,
      |F t ω y₁ z₁ - F t ω y₂ z₂| ≤ L * (|y₁ - y₂| + |z₁ - z₂|))
    (h₁ : IsBrownianBSDESolution hW T ξ F Y₁ Z₁) (h₂ : IsBrownianBSDESolution hW T ξ F Y₂ Z₂) :
    (∀ᵐ ω ∂P, ∀ t ≤ T, Y₁ t ω = Y₂ t ω) ∧
      Function.uncurry Z₁ =ᵐ[(timeMeasure T).prod P] Function.uncurry Z₂ := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨L, hL0, hF_lip⟩ := hLip
  let μ := (timeMeasure T).prod P
  let g₁ : ℝ≥0 → Ω → ℝ := fun s ω ↦ if s ≤ T then F s ω (Y₁ s ω) (Z₁ s ω) else 0
  let g₂ : ℝ≥0 → Ω → ℝ := fun s ω ↦ if s ≤ T then F s ω (Y₂ s ω) (Z₂ s ω) else 0
  let Δg := g₁ - g₂
  let Δσ := (fun s ω ↦ if s ≤ T then Z₁ s ω else 0) - fun s ω ↦ if s ≤ T then Z₂ s ω else 0
  let ΔY := (fun t ω ↦ Y₁ (min t T) ω) - fun t ω ↦ Y₂ (min t T) ω
  have hΔ_ito : IsBrownianItoProcess hW (Y₁ 0 - Y₂ 0) (fun s ω ↦ -Δg s ω) Δσ ΔY := by
    rw [show (fun s ω ↦ -Δg s ω) = (fun s ω ↦ -g₁ s ω) - fun s ω ↦ -g₂ s ω by
      ext s ω; simp [Δg]; ring]
    exact h₁.isBrownianItoProcess_stopped.sub hc h₂.isBrownianItoProcess_stopped
  have hΔT : ΔY T =ᵐ[P] 0 := by
    filter_upwards [h₁.ae_eq_terminal, h₂.ae_eq_terminal] with ω h1 h2; simp [ΔY, h1, h2]
  let β : ℝ := 4 * L ^ 2 + 2 * L + 1; have hβ_pos : 0 ≤ β := by positivity
  have henergy := integral_exp_weighted_ito_energy_le hc hΔ_ito hΔT β
  have hΔY_lp := memLp_uncurry_of_itoProcess hc hΔ_ito T
  have hΔg_lp := (h₁.brownianIntegrable_driver.sub h₂.brownianIntegrable_driver).memLp_timeMeasure T
  have hΔσ_lp := hΔ_ito.brownianIntegrable_diffusion.memLp_timeMeasure T
  have hlhs_int : Integrable (fun p : ℝ≥0 × Ω ↦
      Real.exp (β * (p.1 : ℝ)) * (β * (ΔY p.1 p.2) ^ 2 + (Δσ p.1 p.2) ^ 2)) μ :=
    integrable_exp_mul_of_integrable β ((hΔY_lp.integrable_sq.const_mul β).add hΔσ_lp.integrable_sq)
  have hrhs_int : Integrable (fun p : ℝ≥0 × Ω ↦
      Real.exp (β * (p.1 : ℝ)) * (2 * ΔY p.1 p.2 * Δg p.1 p.2)) μ :=
    integrable_exp_mul_of_integrable β ((hΔY_lp.integrable_mul hΔg_lp).const_mul 2 |>.congr
      (.of_forall fun _ ↦ by dsimp only [Function.uncurry, Pi.mul_apply]; ring))
  have hrem_int : Integrable (fun p : ℝ≥0 × Ω ↦
      (ΔY p.1 p.2) ^ 2 + (1 / 2 : ℝ) * (Δσ p.1 p.2) ^ 2) μ :=
    hΔY_lp.integrable_sq.add (hΔσ_lp.integrable_sq.const_mul (1 / 2))
  have hpt_bound : ∀ᵐ p ∂μ, (ΔY p.1 p.2) ^ 2 + (1 / 2 : ℝ) * (Δσ p.1 p.2) ^ 2 ≤
      Real.exp (β * (p.1 : ℝ)) * (β * (ΔY p.1 p.2) ^ 2 + (Δσ p.1 p.2) ^ 2) -
        Real.exp (β * (p.1 : ℝ)) * (2 * ΔY p.1 p.2 * Δg p.1 p.2) := by
    filter_upwards [ae_prod_timeMeasure_le P T] with ⟨s, ω⟩ hsT
    have hY_eq : ΔY s ω = Y₁ s ω - Y₂ s ω := by simp [ΔY, min_eq_left hsT]
    have hσ_eq : Δσ s ω = Z₁ s ω - Z₂ s ω := by simp [Δσ, hsT]
    have hg_le : |Δg s ω| ≤ L * (|ΔY s ω| + |Δσ s ω|) := by
      simpa only [Δg, g₁, g₂, Pi.sub_apply, ite_eq_left hsT, hY_eq, hσ_eq] using
        hF_lip s hsT ω (Y₁ s ω) (Y₂ s ω) (Z₁ s ω) (Z₂ s ω)
    have hprod_le : 2 * ΔY s ω * Δg s ω ≤
        (4 * L ^ 2 + 2 * L) * (ΔY s ω) ^ 2 + (1 / 2 : ℝ) * (Δσ s ω) ^ 2 := by
      have habs : 2 * ΔY s ω * Δg s ω ≤ 2 * |ΔY s ω| * |Δg s ω| := by
        have := le_abs_self (ΔY s ω * Δg s ω); rw [abs_mul] at this; linarith
      have hmul := mul_le_mul_of_nonneg_left hg_le (by positivity : 0 ≤ 2 * |ΔY s ω|)
      have hsq : 0 ≤ (2 * L * |ΔY s ω| - (1 / 2 : ℝ) * |Δσ s ω|) ^ 2 := sq_nonneg _
      nlinarith [sq_abs (ΔY s ω), sq_abs (Δσ s ω), abs_nonneg (ΔY s ω), abs_nonneg (Δσ s ω)]
    have hdiff_ge : (ΔY s ω) ^ 2 + (1 / 2 : ℝ) * (Δσ s ω) ^ 2 ≤
        (β * (ΔY s ω) ^ 2 + (Δσ s ω) ^ 2) - 2 * ΔY s ω * Δg s ω := by dsimp only [β]; linarith
    calc (ΔY s ω) ^ 2 + (1 / 2 : ℝ) * (Δσ s ω) ^ 2
        ≤ Real.exp (β * (s : ℝ)) * ((ΔY s ω) ^ 2 + (1 / 2 : ℝ) * (Δσ s ω) ^ 2) :=
          le_mul_of_one_le_left (by positivity) (Real.one_le_exp (mul_nonneg hβ_pos s.coe_nonneg))
      _ ≤ Real.exp (β * (s : ℝ)) * ((β * (ΔY s ω) ^ 2 + (Δσ s ω) ^ 2) - 2 * ΔY s ω * Δg s ω) :=
          mul_le_mul_of_nonneg_left hdiff_ge (Real.exp_pos _).le
      _ = _ := by ring
  have hint_le_zero : ∫ p, ((ΔY p.1 p.2) ^ 2 + (1 / 2 : ℝ) * (Δσ p.1 p.2) ^ 2) ∂μ ≤ 0 := by
    have hmono := integral_mono_ae hrem_int (hlhs_int.sub hrhs_int) hpt_bound
    rw [integral_sub' hlhs_int hrhs_int] at hmono; linarith
  have hae_zero : (fun p : ℝ≥0 × Ω ↦ (ΔY p.1 p.2) ^ 2 + (1 / 2 : ℝ) * (Δσ p.1 p.2) ^ 2) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ by positivity) hrem_int).mp
      (le_antisymm hint_le_zero (integral_nonneg fun _ ↦ by positivity))
  have hYZ_ae : (∀ᵐ p ∂μ, Y₁ p.1 p.2 = Y₂ p.1 p.2) ∧
      Function.uncurry Z₁ =ᵐ[μ] Function.uncurry Z₂ := by
    refine ⟨?_, ?_⟩
    · filter_upwards [hae_zero, ae_prod_timeMeasure_le P T] with ⟨s, ω⟩ hz hsT
      have hz' : (ΔY s ω) ^ 2 + (1 / 2 : ℝ) * (Δσ s ω) ^ 2 = 0 := hz
      have h0 : (ΔY s ω) ^ 2 = 0 := by nlinarith [sq_nonneg (ΔY s ω), sq_nonneg (Δσ s ω)]
      have hsub := sq_eq_zero_iff.mp h0
      simp only [ΔY, Pi.sub_apply, min_eq_left hsT] at hsub; change Y₁ s ω = Y₂ s ω; linarith
    · filter_upwards [hae_zero, ae_prod_timeMeasure_le P T] with ⟨s, ω⟩ hz hsT
      have hz' : (ΔY s ω) ^ 2 + (1 / 2 : ℝ) * (Δσ s ω) ^ 2 = 0 := hz
      have h0 : (Δσ s ω) ^ 2 = 0 := by nlinarith [sq_nonneg (ΔY s ω), sq_nonneg (Δσ s ω)]
      have hsub := sq_eq_zero_iff.mp h0
      simp only [Δσ, Pi.sub_apply, ite_eq_left hsT] at hsub; change Z₁ s ω = Z₂ s ω; linarith
  refine ⟨?_, hYZ_ae.2⟩
  have hΔg_ae : Function.uncurry Δg =ᵐ[μ] 0 := by
    filter_upwards [hYZ_ae.1, hYZ_ae.2, ae_prod_timeMeasure_le P T] with ⟨s, ω⟩ hYeq hZeq hsT
    have hZeq' : Z₁ s ω = Z₂ s ω := hZeq
    change g₁ s ω - g₂ s ω = 0; simp [g₁, g₂, hsT, hYeq, hZeq']
  have hΔg_sec : ∀ᵐ ω ∂P, (fun s ↦ Δg s ω) =ᵐ[timeMeasure T] 0 :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hΔg_ae)
  have hI_eq (r : ℝ≥0) (hr : r ≤ T) : hW.itoIntegral Z₁ r =ᵐ[P] hW.itoIntegral Z₂ r := by
    have hle_m : (timeMeasure r).prod P ≤ μ := Measure.prod_mono (by
      rw [timeMeasure_def, timeMeasure_def]
      exact Measure.restrict_mono_set _ (Ioc_subset_Ioc_right hr)) le_rfl
    have hZ_r : Function.uncurry (Z₁ - Z₂) =ᵐ[(timeMeasure r).prod P] 0 :=
      (hYZ_ae.2.filter_mono (ae_mono hle_m)).mono fun ⟨s, ω⟩ h ↦ sub_eq_zero.mpr h
    have hnorm0 : eLpNorm (hW.itoIntegral (Z₁ - Z₂) r) 2 P = 0 := by
      rw [hW.eLpNorm_itoIntegral_eq hc
          (h₁.brownianIntegrable_control.sub h₂.brownianIntegrable_control) r,
        eLpNorm_congr_ae hZ_r, eLpNorm_zero]
    filter_upwards [(eLpNorm_eq_zero_iff two_ne_zero).mp hnorm0,
      (hW.itoIntegral_sub_indist hc h₁.brownianIntegrable_control
        h₂.brownianIntegrable_control).ae_eq_eval r] with ω h0 hsub
    have hsub' : hW.itoIntegral (Z₁ - Z₂) r ω =
        hW.itoIntegral Z₁ r ω - hW.itoIntegral Z₂ r ω := hsub
    have h0' : hW.itoIntegral (Z₁ - Z₂) r ω = 0 := h0; linarith
  have hind_stop : (fun t ω ↦ Y₁ (min t T) ω) ≡ᵐ[P] fun t ω ↦ Y₂ (min t T) ω := by
    refine (indist_iff_forall_ae_eq h₁.isBrownianItoProcess_stopped.ae_continuous
      h₂.isBrownianItoProcess_stopped.ae_continuous).mpr fun t ↦ ?_
    let u := min t T; have huT : u ≤ T := min_le_right t T
    filter_upwards [h₁.ae_eq huT, h₂.ae_eq huT, hΔg_sec, hI_eq T le_rfl, hI_eq u huT]
      with ω h1 h2 hg0 hIT hIu
    have hint_eq : ∫ s in Set.Ioc u T, F s ω (Y₁ s ω) (Z₁ s ω) ∂(timeMeasure T) =
        ∫ s in Set.Ioc u T, F s ω (Y₂ s ω) (Z₂ s ω) ∂(timeMeasure T) :=
      setIntegral_congr_ae measurableSet_Ioc (hg0.mono fun s hs0 hs_mem ↦ by
        have hs0' : g₁ s ω - g₂ s ω = 0 := hs0
        simp only [g₁, g₂, ite_eq_left hs_mem.2] at hs0'; linarith)
    change Y₁ u ω = Y₂ u ω; rw [h1, h2, hint_eq, hIT, hIu]
  filter_upwards [hind_stop] with ω hω t ht; simpa [min_eq_left ht] using hω t

/-- **Pardoux–Peng Uniqueness**: any two `IsBrownianBSDESolution` pairs for an
`IsLipschitzBSDEDriver` on `[0, T]` have `P`-indistinguishable state trajectories on `[0, T]` and
`((timeMeasure T).prod P)`-a.e. equal control processes. -/
theorem unique {Y₁ Z₁ Y₂ Z₂ : ℝ≥0 → Ω → ℝ}
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hF : IsLipschitzBSDEDriver ℱ P T F)
    (h₁ : IsBrownianBSDESolution hW T ξ F Y₁ Z₁) (h₂ : IsBrownianBSDESolution hW T ξ F Y₂ Z₂) :
    (∀ᵐ ω ∂P, ∀ t ≤ T, Y₁ t ω = Y₂ t ω) ∧
      Function.uncurry Z₁ =ᵐ[(timeMeasure T).prod P] Function.uncurry Z₂ :=
  unique_of_lipschitz hc hF.exists_lipschitz h₁ h₂

/-! ### Conditional-Expectation Representation and BSDE–Itô Duality -/

/-- **Conditional-expectation representation of `Y_t`**: for every `t ≤ T`,
`Y_t =ᵐ[P] P[ξ + ∫_t^T F(s, Y_s, Z_s) ds | ℱ_t]`. -/
theorem condExp_ae_eq (h : IsBrownianBSDESolution hW T ξ F Y Z) {t : ℝ≥0} (ht : t ≤ T) :
    Y t =ᵐ[P] fun ω ↦
      P[fun ω' ↦ ξ ω' + ∫ s in Set.Ioc t T, F s ω' (Y s ω') (Z s ω') ∂(timeMeasure T) | ℱ t] ω := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let g : ℝ≥0 → Ω → ℝ := fun s ω ↦ if s ≤ T then F s ω (Y s ω) (Z s ω) else 0
  let Γ : Ω → ℝ := fun ω ↦ ξ ω + ∫ s in Set.Ioc t T, F s ω (Y s ω) (Z s ω) ∂(timeMeasure T)
  let ΔM : Ω → ℝ := fun ω ↦ hW.itoIntegral Z T ω - hW.itoIntegral Z t ω
  have hYt_int : Integrable (Y t) P := (h.memLp_eval ht).integrable one_le_two
  have hF_int :
      Integrable (fun ω ↦ ∫ s in Set.Ioc t T, F s ω (Y s ω) (Z s ω) ∂(timeMeasure T)) P := by
    have hg_ioc : Integrable (fun p : ℝ≥0 × Ω ↦
        (Set.Ioc t T).indicator (fun s ↦ g s p.2) p.1) ((timeMeasure T).prod P) :=
      (((h.brownianIntegrable_driver.memLp_timeMeasure T).integrable one_le_two).indicator
        ((measurableSet_Ioc (a := t) (b := T)).prod MeasurableSet.univ)).congr
        (.of_forall fun ⟨s, ω⟩ ↦ by
          by_cases hs : s ∈ Set.Ioc t T <;> simp [hs, g, Function.uncurry])
    refine hg_ioc.integral_prod_right.congr (.of_forall fun ω ↦ ?_)
    dsimp only; rw [integral_indicator measurableSet_Ioc]
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ite_eq_left (c := s ≤ T) hs.2
  have hΓ_int : Integrable Γ P := (h.memLp_terminal.integrable one_le_two).add hF_int
  have hΔM_ce : Integrable ΔM P ∧ P[ΔM | ℱ t] =ᵐ[P] 0 := by
    by_cases hc : ∀ᵐ ω ∂P, Continuous (fun s ↦ W s ω)
    · have hM := hW.martingale_itoIntegral hc h.brownianIntegrable_control
      refine ⟨(hM.integrable T).sub (hM.integrable t), ?_⟩
      filter_upwards [MeasureTheory.condExp_sub (hM.integrable T) (hM.integrable t) (ℱ t),
        hM.condExp_ae_eq ht] with ω hsub hce
      rw [condExp_of_stronglyMeasurable (ℱ.le t) (hM.stronglyAdapted t) (hM.integrable t)] at hsub
      change P[hW.itoIntegral Z T - hW.itoIntegral Z t | ℱ t] ω = 0
      rw [hsub, Pi.sub_apply, hce, sub_self]
    · have hZ0 : hW.itoIntegral Z = 0 := by rw [hW.itoIntegral_def, dite_eq_right fun h' ↦ hc h'.1]
      rw [show ΔM = 0 by ext ω; simp [ΔM, hZ0]]
      exact ⟨integrable_zero _ _ _, by rw [condExp_zero]⟩
  filter_upwards [condExp_congr_ae (m := ℱ t) (h.ae_eq ht),
    MeasureTheory.condExp_sub hΓ_int hΔM_ce.1 (ℱ t), hΔM_ce.2] with ω h1 h2 h3
  have hYt_ce := congrFun (condExp_of_stronglyMeasurable (ℱ.le t) (h.stronglyAdapted t) hYt_int) ω
  rw [← hYt_ce, h1]; change P[Γ - ΔM | ℱ t] ω = P[Γ | ℱ t] ω
  rw [h2, Pi.sub_apply, h3, Pi.zero_apply, sub_zero]

/-- **Conditional-expectation formula for a state-independent driver**: if `F(s, ω, y, z) = C_s(ω)`
for `s ≤ T`, then `Y_t =ᵐ[P] P[ξ + ∫_t^T C_s ds | ℱ_t]` for all `t ≤ T`. -/
theorem condExp_ae_eq_of_indep (h : IsBrownianBSDESolution hW T ξ F Y Z) {C : ℝ≥0 → Ω → ℝ}
    (hF_eq : ∀ s ≤ T, ∀ ω y z, F s ω y z = C s ω) {t : ℝ≥0} (ht : t ≤ T) :
    Y t =ᵐ[P] fun ω ↦
      P[fun ω' ↦ ξ ω' + ∫ s in Set.Ioc t T, C s ω' ∂(timeMeasure T) | ℱ t] ω :=
  (h.condExp_ae_eq ht).trans (condExp_congr_ae (.of_forall fun ω ↦ by
    dsimp only; congr 1
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ hF_eq s hs.2 ω (Y s ω) (Z s ω)))

/-- **Adjoint BSDE–Itô duality identity**: for any `L²` Brownian BSDE solution `(Y, Z)` on `[0, T]`
and any `L²` Brownian Itô process `X` with initial value `X₀`, drift `b`, and diffusion `σ`,
`E[ξ X_T] - E[Y_0 X₀] = ∫_{(0, T] × Ω} (Y_s b_s - F(s, Y_s, Z_s) X_s + Z_s σ_s) d(ds × dP)`. -/
theorem integral_mul_itoProcess_eq {X₀ : Ω → ℝ} {b σ X : ℝ≥0 → Ω → ℝ}
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hBSDE : IsBrownianBSDESolution hW T ξ F Y Z)
    (hX : IsBrownianItoProcess hW X₀ b σ X) :
    ∫ ω, ξ ω * X T ω ∂P - ∫ ω, Y 0 ω * X₀ ω ∂P =
      ∫ p, (Y p.1 p.2 * b p.1 p.2 - F p.1 p.2 (Y p.1 p.2) (Z p.1 p.2) * X p.1 p.2 +
        Z p.1 p.2 * σ p.1 p.2) ∂((timeMeasure T).prod P) := by
  have hibp := hBSDE.isBrownianItoProcess_stopped.integral_mul_eq hc hX T
  have hterm : ∫ ω, Y (min T T) ω * X T ω ∂P = ∫ ω, ξ ω * X T ω ∂P := by
    rw [min_self]
    exact integral_congr_ae (hBSDE.ae_eq_terminal.mono fun ω hω ↦ by dsimp only at hω ⊢; rw [hω])
  have hrhs : ∫ p, (Y (min p.1 T) p.2 * b p.1 p.2 +
        (-if p.1 ≤ T then F p.1 p.2 (Y p.1 p.2) (Z p.1 p.2) else 0) * X p.1 p.2 +
        (if p.1 ≤ T then Z p.1 p.2 else 0) * σ p.1 p.2) ∂((timeMeasure T).prod P) =
      ∫ p, (Y p.1 p.2 * b p.1 p.2 - F p.1 p.2 (Y p.1 p.2) (Z p.1 p.2) * X p.1 p.2 +
        Z p.1 p.2 * σ p.1 p.2) ∂((timeMeasure T).prod P) :=
    integral_congr_ae ((ae_prod_timeMeasure_le P T).mono fun ⟨s, ω⟩ hsT ↦ by
      dsimp only; rw [min_eq_left hsT, ite_eq_left hsT, ite_eq_left hsT]; ring)
  rw [hterm, hrhs] at hibp; linarith

/-- **Zero-boundary BSDE–Itô duality identity**: when `ξ =ᵐ[P] 0` and `X₀ =ᵐ[P] 0`,
`∫_{(0, T] × Ω} (Y_s b_s + Z_s σ_s) = ∫_{(0, T] × Ω} F(s, Y_s, Z_s) X_s`. -/
theorem integral_itoProcess_drift_diffusion_eq {X₀ : Ω → ℝ} {b σ X : ℝ≥0 → Ω → ℝ}
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hBSDE : IsBrownianBSDESolution hW T ξ F Y Z)
    (hX : IsBrownianItoProcess hW X₀ b σ X) (hξ : ξ =ᵐ[P] 0) (hX₀ : X₀ =ᵐ[P] 0) :
    ∫ p, (Y p.1 p.2 * b p.1 p.2 + Z p.1 p.2 * σ p.1 p.2) ∂((timeMeasure T).prod P) =
      ∫ p, F p.1 p.2 (Y p.1 p.2) (Z p.1 p.2) * X p.1 p.2 ∂((timeMeasure T).prod P) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure; let μ := (timeMeasure T).prod P
  have hduality := hBSDE.integral_mul_itoProcess_eq hc hX
  have hT0 : ∫ ω, ξ ω * X T ω ∂P = 0 := by
    rw [integral_congr_ae (g := fun _ ↦ (0 : ℝ))
      (hξ.mono fun ω hω ↦ by have h0 : ξ ω = 0 := hω; simp [h0]), integral_zero]
  have h00 : ∫ ω, Y 0 ω * X₀ ω ∂P = 0 := by
    rw [integral_congr_ae (g := fun _ ↦ (0 : ℝ))
      (hX₀.mono fun ω hω ↦ by have h0 : X₀ ω = 0 := hω; simp [h0]), integral_zero]
  have hYb_Zσ_int :
      Integrable (fun p : ℝ≥0 × Ω ↦ Y p.1 p.2 * b p.1 p.2 + Z p.1 p.2 * σ p.1 p.2) μ :=
    (hBSDE.memLp_uncurry_timeMeasure.integrable_mul
      (hX.brownianIntegrable_drift.memLp_timeMeasure T)).add
      ((hBSDE.brownianIntegrable_control.memLp_timeMeasure T).integrable_mul
        (hX.brownianIntegrable_diffusion.memLp_timeMeasure T))
  have hFX_int : Integrable (fun p : ℝ≥0 × Ω ↦ F p.1 p.2 (Y p.1 p.2) (Z p.1 p.2) * X p.1 p.2) μ :=
    ((hBSDE.brownianIntegrable_driver.memLp_timeMeasure T).integrable_mul
      (memLp_uncurry_of_itoProcess hc hX T)).congr
      ((ae_prod_timeMeasure_le P T).mono fun ⟨s, ω⟩ hsT ↦ by simp [Function.uncurry, hsT])
  rw [hT0, h00, sub_zero, show (fun p : ℝ≥0 × Ω ↦ Y p.1 p.2 * b p.1 p.2 -
        F p.1 p.2 (Y p.1 p.2) (Z p.1 p.2) * X p.1 p.2 + Z p.1 p.2 * σ p.1 p.2) =
      fun p ↦ (Y p.1 p.2 * b p.1 p.2 + Z p.1 p.2 * σ p.1 p.2) -
        F p.1 p.2 (Y p.1 p.2) (Z p.1 p.2) * X p.1 p.2 by ext p; ring,
    integral_sub hYb_Zσ_int hFX_int] at hduality
  linarith

end IsBrownianBSDESolution

end ProbabilityTheory

/-! ### Pardoux–Peng Existence and Canonical Solution API -/

namespace TauCeti.Probability.IsFilteredPreBrownianReal

section BSDEExistence

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}

private lemma norm_Lp_sq_eq_integral_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (x : Lp ℝ 2 μ) {w : α → ℝ} (hx : (x : α → ℝ) =ᵐ[μ] w) :
    ‖x‖ ^ 2 = ∫ p, (w p) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (hx.mono fun p hp ↦ ?_)
  dsimp only
  rw [RCLike.inner_apply, conj_trivial, hp, sq]

private lemma exists_predictable_ae_eq_of_tendsto_Lp
    {T : ℝ≥0} {u : ℕ → ℝ≥0 → Ω → ℝ} (hu_pred : ∀ k, IsStronglyPredictable ℱ (u k))
    {uLp : ℕ → Lp ℝ 2 ((timeMeasure T).prod P)}
    (huLp_ae : ∀ k, (uLp k : ℝ≥0 × Ω → ℝ) =ᵐ[(timeMeasure T).prod P] Function.uncurry (u k))
    {g : Lp ℝ 2 ((timeMeasure T).prod P)} (hg_tend : Tendsto uLp atTop (𝓝 g)) :
    ∃ uLim : ℝ≥0 → Ω → ℝ, IsStronglyPredictable ℱ uLim ∧
      MemLp (Function.uncurry uLim) 2 ((timeMeasure T).prod P) ∧
      Tendsto (fun k ↦ eLpNorm (Function.uncurry (u k) - Function.uncurry uLim) 2
        ((timeMeasure T).prod P)) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ∫ p, (u k p.1 p.2 - uLim p.1 p.2) ^ 2 ∂((timeMeasure T).prod P))
        atTop (𝓝 0) := by
  let μ : Measure (ℝ≥0 × Ω) := (timeMeasure T).prod P
  have hg_eLp : Tendsto (fun k ↦ eLpNorm (Function.uncurry (u k) - (g : ℝ≥0 × Ω → ℝ)) 2 μ)
      atTop (𝓝 0) := by
    refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' uLp g).mp hg_tend).congr fun k ↦
      eLpNorm_congr_ae ?_
    filter_upwards [huLp_ae k] with q hq
    change (uLp k : ℝ≥0 × Ω → ℝ) q - g q = u k q.1 q.2 - g q
    rw [hq]; rfl
  obtain ⟨φ, _, hφ_ae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (OfNat.ofNat_ne_zero 2) hg_eLp).exists_seq_tendsto_ae
  let uLim : ℝ≥0 → Ω → ℝ := fun t ω ↦
    if t ≤ T then (Filter.limsup (fun j ↦ (u (φ j) t ω : EReal)) atTop).toReal else 0
  have huLim_pred : IsStronglyPredictable ℱ uLim := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    have hmeas_seq (j : ℕ) : Measurable (fun q : ℝ≥0 × Ω ↦ (u (φ j) q.1 q.2 : EReal)) :=
      continuous_coe_real_ereal.measurable.comp (hu_pred (φ j)).measurable
    have hmeas_lim : Measurable
        (fun q : ℝ≥0 × Ω ↦ (Filter.limsup (fun j ↦ (u (φ j) q.1 q.2 : EReal)) atTop).toReal) :=
      (Measurable.limsup hmeas_seq).ereal_toReal
    exact (Measurable.ite (ℱ.measurable_fst_predictable measurableSet_Iic)
      hmeas_lim measurable_const).stronglyMeasurable
  have huLim_ae : Function.uncurry uLim =ᵐ[μ] (g : ℝ≥0 × Ω → ℝ) := by
    filter_upwards [hφ_ae, ae_prod_timeMeasure_le P T] with q hlim hqle
    change (if q.1 ≤ T then (Filter.limsup (fun j ↦ (u (φ j) q.1 q.2 : EReal)) atTop).toReal
      else 0) = g q
    have hlim_e : Tendsto (fun j ↦ (u (φ j) q.1 q.2 : EReal)) atTop (𝓝 (g q : EReal)) :=
      (continuous_coe_real_ereal.tendsto (g q)).comp hlim
    rw [ite_eq_left hqle, hlim_e.limsup_eq, EReal.toReal_coe]
  have huLim_lp : MemLp (Function.uncurry uLim) 2 μ := (Lp.memLp g).ae_eq huLim_ae.symm
  have htend_eLp : Tendsto (fun k ↦ eLpNorm (Function.uncurry (u k) - Function.uncurry uLim) 2 μ)
      atTop (𝓝 0) :=
    hg_eLp.congr fun k ↦ eLpNorm_congr_ae (huLim_ae.mono fun q hq ↦ by
      have hq' : uLim q.1 q.2 = g q := hq
      change u k q.1 q.2 - g q = u k q.1 q.2 - uLim q.1 q.2
      rw [hq'])
  have htend_sq : Tendsto (fun k ↦ ∫ p, (u k p.1 p.2 - uLim p.1 p.2) ^ 2 ∂μ) atTop (𝓝 0) := by
    have hnorm0 : Tendsto (fun k ↦ ‖uLp k - g‖ ^ 2) atTop (𝓝 0) := by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hg_tend).pow 2
    refine hnorm0.congr fun k ↦ norm_Lp_sq_eq_integral_sq (uLp k - g) ?_
    filter_upwards [Lp.coeFn_sub (uLp k) g, huLp_ae k, huLim_ae] with q hsub h1 h2
    simp only [Pi.sub_apply] at hsub
    have h1' : (uLp k : ℝ≥0 × Ω → ℝ) q = u k q.1 q.2 := h1
    have h2' : uLim q.1 q.2 = g q := h2
    rw [hsub, h1', h2']
  exact ⟨uLim, huLim_pred, huLim_lp, htend_eLp, htend_sq⟩

private def bsdePicardState (hW : IsFilteredPreBrownianReal ℱ W P) (T : ℝ≥0) (ξ : Ω → ℝ)
    (g : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ :=
  let Ξ : Ω → ℝ := fun ω ↦ ξ ω + ∫ s, g s ω ∂(timeMeasure T)
  hW.itoProcess (fun _ ↦ ∫ ω', Ξ ω' ∂P) (fun s ω ↦ -g s ω) (hW.martingaleReprIntegrand T Ξ)

private def bsdePicardControl (hW : IsFilteredPreBrownianReal ℱ W P) (T : ℝ≥0) (ξ : Ω → ℝ)
    (g : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ :=
  hW.martingaleReprIntegrand T (fun ω ↦ ξ ω + ∫ s, g s ω ∂(timeMeasure T))

private lemma bsdePicard_props (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hmeas : ∀ t, StronglyMeasurable (W t)) {T : ℝ≥0}
    (hnat : ℱ T ≤ (Filtration.natural W hmeas).nullAugment P T)
    {ξ : Ω → ℝ} (hξ_meas : StronglyMeasurable[ℱ T] ξ) (hξ_lp : MemLp ξ 2 P)
    {g : ℝ≥0 → Ω → ℝ} (hg : BrownianIntegrable ℱ P g) :
    let Y := bsdePicardState hW T ξ g
    let Z := bsdePicardControl hW T ξ g
    IsStronglyPredictable ℱ Y ∧
      BrownianIntegrable ℱ P Z ∧
      (∀ t ω, T < t → Z t ω = 0) ∧
      IsBrownianItoProcess hW (fun _ ↦ ∫ ω', (ξ ω' + ∫ s, g s ω' ∂(timeMeasure T)) ∂P)
        (fun s ω ↦ -g s ω) Z Y ∧
      (Y T =ᵐ[P] ξ) ∧
      ∀ t ≤ T, Y t =ᵐ[P] fun ω ↦ ξ ω +
        (∫ s in Set.Ioc t T, g s ω ∂(timeMeasure T)) -
        (hW.itoIntegral Z T ω - hW.itoIntegral Z t ω) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  intro Y Z
  let Ξ : Ω → ℝ := fun ω ↦ ξ ω + ∫ s, g s ω ∂(timeMeasure T)
  have hZ_bi : BrownianIntegrable ℱ P Z := hW.brownianIntegrable_martingaleReprIntegrand T Ξ
  have hZ0 : ∀ t ω, T < t → Z t ω = 0 :=
    fun t ω ht ↦ hW.martingaleReprIntegrand_eq_zero_of_gt T Ξ ht ω
  have hneg_g : BrownianIntegrable ℱ P (fun s ω ↦ -g s ω) := by
    simpa only [neg_one_mul] using hg.const_mul (-1)
  have hY_ito : IsBrownianItoProcess hW (fun _ ↦ ∫ ω', Ξ ω' ∂P) (fun s ω ↦ -g s ω) Z Y :=
    hW.isBrownianItoProcess_itoProcess hc stronglyMeasurable_const (memLp_const _) hneg_g hZ_bi
  have hY_pred : IsStronglyPredictable ℱ Y := by
    have heq : Y = fun t ω ↦ ((∫ ω', Ξ ω' ∂P) + ∫ s in Ioc 0 t, -g s ω ∂nnvolume) +
        hW.itoIntegral Z t ω := by
      ext t ω
      dsimp only [Y, Z, bsdePicardState, bsdePicardControl]
      rw [itoProcess_apply, timeMeasure_eq_restrict_nnvolume t]
    rw [heq]
    exact (stronglyMeasurable_const.add
      (isStronglyPredictable_integral_Ioc hneg_g.isStronglyPredictable)).add
      (hW.isStronglyPredictable_itoIntegral hc hZ_bi)
  have hA_meas : StronglyMeasurable[ℱ T] (fun ω ↦ ∫ s, g s ω ∂(timeMeasure T)) := by
    simp_rw [timeMeasure_eq_restrict_nnvolume T]
    exact (isStronglyPredictable_integral_Ioc hg.isStronglyPredictable).stronglyAdapted T
  have h0_bi : BrownianIntegrable ℱ P (0 : ℝ≥0 → Ω → ℝ) :=
    ⟨stronglyMeasurable_const, fun _ ↦ memLp_const 0⟩
  have hA_lp : MemLp (fun ω ↦ ∫ s, g s ω ∂(timeMeasure T)) 2 P := by
    refine ((hW.isBrownianItoProcess_itoProcess hc stronglyMeasurable_zero MemLp.zero hg h0_bi)
      |>.memLp hc T).ae_eq ?_
    filter_upwards [(hW.itoIntegral_zero_indist hc).ae_eq_eval T] with ω hI0
    have hI0' : hW.itoIntegral 0 T ω = 0 := hI0
    simp [itoProcess_apply, hI0']
  have hΞ_repr := hW.martingaleReprIntegrand_ae_eq hc hmeas hnat (ξ := Ξ)
    (hξ_meas.add hA_meas) (hξ_lp.add hA_lp)
  have hYT : Y T =ᵐ[P] ξ := by
    filter_upwards [hΞ_repr] with ω hω
    dsimp only [Y, Z, bsdePicardState, bsdePicardControl, Ξ] at hω ⊢
    rw [itoProcess_apply, integral_neg]
    linarith
  refine ⟨hY_pred, hZ_bi, hZ0, hY_ito, hYT, fun t ht ↦ ?_⟩
  filter_upwards [hΞ_repr, hg.locallyBrownianIntegrable.ae_integrableOn] with ω hω hint
  dsimp only [Y, Z, bsdePicardState, bsdePicardControl, Ξ] at hω ⊢
  rw [itoProcess_apply, integral_neg, ← timeMeasure_sub_eq_setIntegral ht (hint T)]
  linarith

private lemma bsdePicard_contraction (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hmeas : ∀ t, StronglyMeasurable (W t)) {T : ℝ≥0}
    (hnat : ℱ T ≤ (Filtration.natural W hmeas).nullAugment P T)
    {ξ : Ω → ℝ} (hξ_meas : StronglyMeasurable[ℱ T] ξ) (hξ_lp : MemLp ξ 2 P)
    {F : ℝ≥0 → Ω → ℝ → ℝ → ℝ} (hF : IsLipschitzBSDEDriver ℱ P T F)
    {L : ℝ}
    (hF_lip : ∀ t ≤ T, ∀ ω y₁ y₂ z₁ z₂,
      |F t ω y₁ z₁ - F t ω y₂ z₂| ≤ L * (|y₁ - y₂| + |z₁ - z₂|))
    {y₁ z₁ y₂ z₂ : ℝ≥0 → Ω → ℝ}
    (hy₁ : IsStronglyPredictable ℱ y₁) (hz₁ : IsStronglyPredictable ℱ z₁)
    (hy₁_lp : MemLp (Function.uncurry y₁) 2 ((timeMeasure T).prod P))
    (hz₁_lp : MemLp (Function.uncurry z₁) 2 ((timeMeasure T).prod P))
    (hy₂ : IsStronglyPredictable ℱ y₂) (hz₂ : IsStronglyPredictable ℱ z₂)
    (hy₂_lp : MemLp (Function.uncurry y₂) 2 ((timeMeasure T).prod P))
    (hz₂_lp : MemLp (Function.uncurry z₂) 2 ((timeMeasure T).prod P)) :
    let g₁ := fun s ω ↦ if s ≤ T then F s ω (y₁ s ω) (z₁ s ω) else 0
    let g₂ := fun s ω ↦ if s ≤ T then F s ω (y₂ s ω) (z₂ s ω) else 0
    let Y₁ := bsdePicardState hW T ξ g₁; let Z₁ := bsdePicardControl hW T ξ g₁
    let Y₂ := bsdePicardState hW T ξ g₂; let Z₂ := bsdePicardControl hW T ξ g₂
    let β := 8 * L ^ 2 + 1
    ∫ p, Real.exp (β * (p.1 : ℝ)) *
        ((Y₁ p.1 p.2 - Y₂ p.1 p.2) ^ 2 + (Z₁ p.1 p.2 - Z₂ p.1 p.2) ^ 2)
        ∂((timeMeasure T).prod P) ≤
      (1 / 4 : ℝ) * ∫ p, Real.exp (β * (p.1 : ℝ)) *
        ((y₁ p.1 p.2 - y₂ p.1 p.2) ^ 2 + (z₁ p.1 p.2 - z₂ p.1 p.2) ^ 2)
        ∂((timeMeasure T).prod P) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  intro g₁ g₂ Y₁ Z₁ Y₂ Z₂ β
  let μ := (timeMeasure T).prod P
  have hg₁_bi := hF.brownianIntegrable_ite_le hy₁ hz₁ hy₁_lp hz₁_lp
  have hg₂_bi := hF.brownianIntegrable_ite_le hy₂ hz₂ hy₂_lp hz₂_lp
  obtain ⟨_, hZ₁_bi, _, hY₁_ito, hY₁T, _⟩ := bsdePicard_props hW hc hmeas hnat hξ_meas hξ_lp hg₁_bi
  obtain ⟨_, hZ₂_bi, _, hY₂_ito, hY₂T, _⟩ := bsdePicard_props hW hc hmeas hnat hξ_meas hξ_lp hg₂_bi
  let Δg := g₁ - g₂; let ΔZ := Z₁ - Z₂; let ΔY := Y₁ - Y₂
  have hΔ_ito := hY₁_ito.sub hc hY₂_ito
  have hdrift : ((fun s ω ↦ -g₁ s ω) - fun s ω ↦ -g₂ s ω) = fun s ω ↦ -Δg s ω := by
    ext s ω; simp [Δg]; ring
  rw [hdrift] at hΔ_ito
  have hΔT : ΔY T =ᵐ[P] 0 := by
    filter_upwards [hY₁T, hY₂T] with ω h1 h2
    have h1' : Y₁ T ω = ξ ω := h1
    have h2' : Y₂ T ω = ξ ω := h2
    simp [ΔY, h1', h2']
  have henergy := integral_exp_weighted_ito_energy_le hc hΔ_ito hΔT β
  have hΔY_lp := memLp_uncurry_of_itoProcess hc hΔ_ito T
  have hΔg_lp := (hg₁_bi.sub hg₂_bi).memLp_timeMeasure T
  have hΔZ_lp := (hZ₁_bi.sub hZ₂_bi).memLp_timeMeasure T
  have hΔy_lp : MemLp (Function.uncurry (y₁ - y₂)) 2 μ := hy₁_lp.sub hy₂_lp
  have hΔz_lp : MemLp (Function.uncurry (z₁ - z₂)) 2 μ := hz₁_lp.sub hz₂_lp
  have hlhs_int : Integrable (fun p : ℝ≥0 × Ω ↦
      Real.exp (β * (p.1 : ℝ)) * (β * (ΔY p.1 p.2) ^ 2 + (ΔZ p.1 p.2) ^ 2)) μ :=
    integrable_exp_mul_of_integrable β
      ((hΔY_lp.integrable_sq.const_mul β).add hΔZ_lp.integrable_sq)
  have hrhs_int : Integrable (fun p : ℝ≥0 × Ω ↦
      Real.exp (β * (p.1 : ℝ)) * (2 * ΔY p.1 p.2 * Δg p.1 p.2)) μ :=
    integrable_exp_mul_of_integrable β
      ((hΔY_lp.integrable_mul hΔg_lp).const_mul 2 |>.congr (.of_forall fun _ ↦ by
        dsimp only [Function.uncurry, Pi.mul_apply]; ring))
  have hout_int : Integrable (fun p : ℝ≥0 × Ω ↦
      Real.exp (β * (p.1 : ℝ)) * ((Y₁ p.1 p.2 - Y₂ p.1 p.2) ^ 2 + (Z₁ p.1 p.2 - Z₂ p.1 p.2) ^ 2))
      μ :=
    integrable_exp_mul_of_integrable β (hΔY_lp.integrable_sq.add hΔZ_lp.integrable_sq)
  have hin_int : Integrable (fun p : ℝ≥0 × Ω ↦
      Real.exp (β * (p.1 : ℝ)) * ((y₁ p.1 p.2 - y₂ p.1 p.2) ^ 2 + (z₁ p.1 p.2 - z₂ p.1 p.2) ^ 2))
      μ :=
    integrable_exp_mul_of_integrable β (hΔy_lp.integrable_sq.add hΔz_lp.integrable_sq)
  have hpt : ∀ᵐ p ∂μ,
      Real.exp (β * (p.1 : ℝ)) * ((Y₁ p.1 p.2 - Y₂ p.1 p.2) ^ 2 + (Z₁ p.1 p.2 - Z₂ p.1 p.2) ^ 2) -
        (1 / 4 : ℝ) * (Real.exp (β * (p.1 : ℝ)) *
          ((y₁ p.1 p.2 - y₂ p.1 p.2) ^ 2 + (z₁ p.1 p.2 - z₂ p.1 p.2) ^ 2)) ≤
        Real.exp (β * (p.1 : ℝ)) * (β * (ΔY p.1 p.2) ^ 2 + (ΔZ p.1 p.2) ^ 2) -
          Real.exp (β * (p.1 : ℝ)) * (2 * ΔY p.1 p.2 * Δg p.1 p.2) := by
    filter_upwards [ae_prod_timeMeasure_le P T] with ⟨s, ω⟩ hsT
    have hg_le : |Δg s ω| ≤ L * (|y₁ s ω - y₂ s ω| + |z₁ s ω - z₂ s ω|) := by
      simpa only [Δg, g₁, g₂, Pi.sub_apply, ite_eq_left hsT] using
        hF_lip s hsT ω (y₁ s ω) (y₂ s ω) (z₁ s ω) (z₂ s ω)
    have hyoung : 2 * ΔY s ω * Δg s ω ≤
        8 * L ^ 2 * (ΔY s ω) ^ 2 +
          (1 / 4 : ℝ) * ((y₁ s ω - y₂ s ω) ^ 2 + (z₁ s ω - z₂ s ω) ^ 2) := by
      have habs : 2 * ΔY s ω * Δg s ω ≤ 2 * |ΔY s ω| * |Δg s ω| := by
        have := le_abs_self (ΔY s ω * Δg s ω); rw [abs_mul] at this; linarith
      have hmul : 2 * |ΔY s ω| * |Δg s ω| ≤
          2 * |ΔY s ω| * (L * (|y₁ s ω - y₂ s ω| + |z₁ s ω - z₂ s ω|)) :=
        mul_le_mul_of_nonneg_left hg_le (by positivity)
      have hsq1 : 0 ≤ (2 * L * |ΔY s ω| - (1 / 2 : ℝ) * |y₁ s ω - y₂ s ω|) ^ 2 := sq_nonneg _
      have hsq2 : 0 ≤ (2 * L * |ΔY s ω| - (1 / 2 : ℝ) * |z₁ s ω - z₂ s ω|) ^ 2 := sq_nonneg _
      nlinarith [sq_abs (ΔY s ω), sq_abs (y₁ s ω - y₂ s ω), sq_abs (z₁ s ω - z₂ s ω)]
    have hinner : ((ΔY s ω) ^ 2 + (ΔZ s ω) ^ 2) -
        (1 / 4 : ℝ) * ((y₁ s ω - y₂ s ω) ^ 2 + (z₁ s ω - z₂ s ω) ^ 2) ≤
        (β * (ΔY s ω) ^ 2 + (ΔZ s ω) ^ 2) - 2 * ΔY s ω * Δg s ω := by
      dsimp only [β]; linarith
    calc Real.exp (β * (s : ℝ)) * ((Y₁ s ω - Y₂ s ω) ^ 2 + (Z₁ s ω - Z₂ s ω) ^ 2) -
          (1 / 4 : ℝ) * (Real.exp (β * (s : ℝ)) *
            ((y₁ s ω - y₂ s ω) ^ 2 + (z₁ s ω - z₂ s ω) ^ 2))
        = Real.exp (β * (s : ℝ)) * (((ΔY s ω) ^ 2 + (ΔZ s ω) ^ 2) -
            (1 / 4 : ℝ) * ((y₁ s ω - y₂ s ω) ^ 2 + (z₁ s ω - z₂ s ω) ^ 2)) := by
          simp only [ΔY, ΔZ, Pi.sub_apply]; ring
      _ ≤ Real.exp (β * (s : ℝ)) *
            ((β * (ΔY s ω) ^ 2 + (ΔZ s ω) ^ 2) - 2 * ΔY s ω * Δg s ω) :=
          mul_le_mul_of_nonneg_left hinner (Real.exp_pos _).le
      _ = _ := by ring
  have hmono := integral_mono_ae (hout_int.sub (hin_int.const_mul (1 / 4)))
    (hlhs_int.sub hrhs_int) hpt
  rw [integral_sub' hout_int (hin_int.const_mul (1 / 4)), integral_const_mul,
    integral_sub' hlhs_int hrhs_int] at hmono
  linarith

private lemma integral_sq_le_weighted_energy {T : ℝ≥0} {β : ℝ} (hβ : 0 ≤ β)
    {u₁ u₂ v₁ v₂ : ℝ≥0 → Ω → ℝ}
    (hu₁ : MemLp (Function.uncurry u₁) 2 ((timeMeasure T).prod P))
    (hu₂ : MemLp (Function.uncurry u₂) 2 ((timeMeasure T).prod P))
    (hv₁ : MemLp (Function.uncurry v₁) 2 ((timeMeasure T).prod P))
    (hv₂ : MemLp (Function.uncurry v₂) 2 ((timeMeasure T).prod P)) :
    ∫ p, (u₁ p.1 p.2 - u₂ p.1 p.2) ^ 2 ∂((timeMeasure T).prod P) ≤
      ∫ p, Real.exp (β * (p.1 : ℝ)) *
        ((u₁ p.1 p.2 - u₂ p.1 p.2) ^ 2 + (v₁ p.1 p.2 - v₂ p.1 p.2) ^ 2)
        ∂((timeMeasure T).prod P) := by
  refine integral_mono_ae ((hu₁.sub hu₂).integrable_sq)
    (integrable_exp_mul_of_integrable β
      (((hu₁.sub hu₂).integrable_sq).add ((hv₁.sub hv₂).integrable_sq))) ?_
  filter_upwards [ae_prod_timeMeasure_le P T] with p _
  have hsum_nn : 0 ≤ (u₁ p.1 p.2 - u₂ p.1 p.2) ^ 2 + (v₁ p.1 p.2 - v₂ p.1 p.2) ^ 2 := by positivity
  have h1 := le_mul_of_one_le_left hsum_nn (Real.one_le_exp (mul_nonneg hβ p.1.coe_nonneg))
  nlinarith [sq_nonneg (v₁ p.1 p.2 - v₂ p.1 p.2)]

private lemma dist_toLp_le_of_sq_le {T : ℝ≥0} {u₁ u₂ : ℝ≥0 → Ω → ℝ}
    (hu₁ : MemLp (Function.uncurry u₁) 2 ((timeMeasure T).prod P))
    (hu₂ : MemLp (Function.uncurry u₂) 2 ((timeMeasure T).prod P)) {B : ℝ} (hB : 0 ≤ B)
    (hsq : ∫ p, (u₂ p.1 p.2 - u₁ p.1 p.2) ^ 2 ∂((timeMeasure T).prod P) ≤ B ^ 2) :
    let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩
    dist (hu₁.toLp (Function.uncurry u₁)) (hu₂.toLp (Function.uncurry u₂)) ≤ B := by
  intro _
  let x := hu₁.toLp (Function.uncurry u₁) - hu₂.toLp (Function.uncurry u₂)
  have hae : (x : ℝ≥0 × Ω → ℝ) =ᵐ[(timeMeasure T).prod P] fun p ↦ u₁ p.1 p.2 - u₂ p.1 p.2 := by
    filter_upwards [Lp.coeFn_sub (hu₁.toLp (Function.uncurry u₁)) (hu₂.toLp (Function.uncurry u₂)),
      hu₁.coeFn_toLp, hu₂.coeFn_toLp] with p hs h1 h2
    simp only [Pi.sub_apply] at hs; rw [hs, h1, h2]; rfl
  have hnorm_sq : ‖x‖ ^ 2 ≤ B ^ 2 := by
    rw [norm_Lp_sq_eq_integral_sq x hae,
      show (fun p : ℝ≥0 × Ω ↦ (u₁ p.1 p.2 - u₂ p.1 p.2) ^ 2) =
        fun p ↦ (u₂ p.1 p.2 - u₁ p.1 p.2) ^ 2 by ext p; ring]
    exact hsq
  rw [dist_eq_norm]
  nlinarith [norm_nonneg x]

/-- **Pardoux–Peng Existence**: under `ℱ T ≤ (Filtration.natural W hmeas).nullAugment P T`, every
`ℱ T`-strongly measurable `ξ ∈ L²(P)` and `IsLipschitzBSDEDriver ℱ P T F` admits a strongly
predictable solution pair `(Y, Z)` of `IsBrownianBSDESolution hW T ξ F Y Z` with `Z` vanishing
after `T`. -/
theorem exists_isBrownianBSDESolution (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hmeas : ∀ t, StronglyMeasurable (W t)) {T : ℝ≥0}
    (hnat : ℱ T ≤ (Filtration.natural W hmeas).nullAugment P T)
    {ξ : Ω → ℝ} (hξ_meas : StronglyMeasurable[ℱ T] ξ) (hξ_lp : MemLp ξ 2 P)
    {F : ℝ≥0 → Ω → ℝ → ℝ → ℝ} (hF : IsLipschitzBSDEDriver ℱ P T F) :
    ∃ Y Z : ℝ≥0 → Ω → ℝ, IsStronglyPredictable ℱ Y ∧ (∀ t ω, T < t → Z t ω = 0) ∧
      IsBrownianBSDESolution hW T ξ F Y Z := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩
  obtain ⟨L, hL0, hF_lip⟩ := hF.exists_lipschitz
  let μ := (timeMeasure T).prod P
  let β : ℝ := 8 * L ^ 2 + 1
  have hβ_pos : 0 ≤ β := by positivity
  let step (yz : (ℝ≥0 → Ω → ℝ) × (ℝ≥0 → Ω → ℝ)) : (ℝ≥0 → Ω → ℝ) × (ℝ≥0 → Ω → ℝ) :=
    let g := fun s ω ↦ if s ≤ T then F s ω (yz.1 s ω) (yz.2 s ω) else 0
    (bsdePicardState hW T ξ g, bsdePicardControl hW T ξ g)
  let YZ : ℕ → (ℝ≥0 → Ω → ℝ) × (ℝ≥0 → Ω → ℝ) := fun k ↦ Nat.iterate step k (0, 0)
  have hYZ_step (k : ℕ) : YZ (k + 1) = step (YZ k) := Function.iterate_succ_apply' step k (0, 0)
  have hYZ_reg : ∀ k : ℕ, IsStronglyPredictable ℱ (YZ k).1 ∧ IsStronglyPredictable ℱ (YZ k).2 ∧
      MemLp (Function.uncurry (YZ k).1) 2 μ ∧ MemLp (Function.uncurry (YZ k).2) 2 μ := by
    intro k
    induction k with
    | zero => exact ⟨stronglyMeasurable_const, stronglyMeasurable_const, MemLp.zero, MemLp.zero⟩
    | succ k ih =>
      rw [hYZ_step k]
      have hg_bi := hF.brownianIntegrable_ite_le ih.1 ih.2.1 ih.2.2.1 ih.2.2.2
      obtain ⟨hYp, hZ_bi, _, hY_ito, _, _⟩ := bsdePicard_props hW hc hmeas hnat hξ_meas hξ_lp hg_bi
      exact ⟨hYp, hZ_bi.isStronglyPredictable,
        memLp_uncurry_of_itoProcess hc hY_ito T, hZ_bi.memLp_timeMeasure T⟩
  let Ediff (a b : (ℝ≥0 → Ω → ℝ) × (ℝ≥0 → Ω → ℝ)) : ℝ :=
    ∫ p, Real.exp (β * (p.1 : ℝ)) *
      ((a.1 p.1 p.2 - b.1 p.1 p.2) ^ 2 + (a.2 p.1 p.2 - b.2 p.1 p.2) ^ 2) ∂μ
  let C₀ : ℝ := Ediff (YZ 1) (YZ 0)
  have hC₀_nn : 0 ≤ C₀ := integral_nonneg fun _ ↦ mul_nonneg (Real.exp_pos _).le (by positivity)
  have hE_geom : ∀ k : ℕ, Ediff (YZ (k + 1)) (YZ k) ≤ C₀ * (1 / 4 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => simp [C₀]
    | succ k ih =>
      have hstep1 : YZ (k + 2) = step (YZ (k + 1)) := hYZ_step (k + 1)
      rw [hstep1, pow_succ, ← mul_assoc, mul_comm _ (1 / 4 : ℝ)]
      nth_rw 2 [hYZ_step k]
      exact (bsdePicard_contraction hW hc hmeas hnat hξ_meas hξ_lp hF hF_lip
        (hYZ_reg (k + 1)).1 (hYZ_reg (k + 1)).2.1
        (hYZ_reg (k + 1)).2.2.1 (hYZ_reg (k + 1)).2.2.2
        (hYZ_reg k).1 (hYZ_reg k).2.1
        (hYZ_reg k).2.2.1 (hYZ_reg k).2.2.2).trans
        (mul_le_mul_of_nonneg_left ih (by norm_num))
  have hB_sq (k : ℕ) : C₀ * (1 / 4 : ℝ) ^ k = (Real.sqrt C₀ * (1 / 2 : ℝ) ^ k) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hC₀_nn, ← pow_mul, mul_comm k 2, pow_mul]; norm_num
  obtain ⟨y_lim, hy_tend⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (1 / 2) (Real.sqrt C₀) (by norm_num) fun k ↦
      dist_toLp_le_of_sq_le (hYZ_reg k).2.2.1 (hYZ_reg (k + 1)).2.2.1 (by positivity)
        (hB_sq k ▸ (integral_sq_le_weighted_energy hβ_pos
          (hYZ_reg (k + 1)).2.2.1 (hYZ_reg k).2.2.1
          (hYZ_reg (k + 1)).2.2.2 (hYZ_reg k).2.2.2).trans (hE_geom k)))
  obtain ⟨z_lim, hz_tend⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (1 / 2) (Real.sqrt C₀) (by norm_num) fun k ↦
      dist_toLp_le_of_sq_le (hYZ_reg k).2.2.2 (hYZ_reg (k + 1)).2.2.2 (by positivity)
        (hB_sq k ▸ (by
          have hz_le : ∫ p, ((YZ (k + 1)).2 p.1 p.2 - (YZ k).2 p.1 p.2) ^ 2 ∂μ ≤
              Ediff (YZ (k + 1)) (YZ k) := by
            simpa only [add_comm] using integral_sq_le_weighted_energy hβ_pos
              (hYZ_reg (k + 1)).2.2.2 (hYZ_reg k).2.2.2
              (hYZ_reg (k + 1)).2.2.1 (hYZ_reg k).2.2.1
          exact hz_le.trans (hE_geom k))))
  obtain ⟨yInf, hyInf_pred, hyInf_lp, hyInf_eLp, hyInf_sq⟩ :=
    exists_predictable_ae_eq_of_tendsto_Lp (fun k ↦ (hYZ_reg k).1)
      (fun k ↦ (hYZ_reg k).2.2.1.coeFn_toLp) hy_tend
  obtain ⟨zInf, hzInf_pred, hzInf_lp, hzInf_eLp, hzInf_sq⟩ :=
    exists_predictable_ae_eq_of_tendsto_Lp (fun k ↦ (hYZ_reg k).2.1)
      (fun k ↦ (hYZ_reg k).2.2.2.coeFn_toLp) hz_tend
  let gInf : ℝ≥0 → Ω → ℝ := fun s ω ↦ if s ≤ T then F s ω (yInf s ω) (zInf s ω) else 0
  let Y := bsdePicardState hW T ξ gInf; let Z := bsdePicardControl hW T ξ gInf
  have hgInf_bi : BrownianIntegrable ℱ P gInf :=
    hF.brownianIntegrable_ite_le hyInf_pred hzInf_pred hyInf_lp hzInf_lp
  obtain ⟨hY_pred, hZ_bi, hZ0, hY_ito, _, hY_eq_gInf⟩ :=
    bsdePicard_props hW hc hmeas hnat hξ_meas hξ_lp (g := gInf) hgInf_bi
  have hY_lp := memLp_uncurry_of_itoProcess hc hY_ito T
  have hZ_lp := hZ_bi.memLp_timeMeasure T
  have hE_to_zero : Tendsto (fun k ↦ Ediff (YZ (k + 1)) (Y, Z)) atTop (𝓝 0) := by
    have hrhs0 : Tendsto (fun k ↦ (1 / 4 : ℝ) * (Real.exp (β * (T : ℝ)) *
        ((∫ p, ((YZ k).1 p.1 p.2 - yInf p.1 p.2) ^ 2 ∂μ) +
          ∫ p, ((YZ k).2 p.1 p.2 - zInf p.1 p.2) ^ 2 ∂μ))) atTop (𝓝 0) := by
      simpa using Filter.Tendsto.const_mul (1 / 4 : ℝ)
        (Filter.Tendsto.const_mul (Real.exp (β * (T : ℝ))) (hyInf_sq.add hzInf_sq))
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦
        mul_nonneg (Real.exp_pos _).le (by positivity)) (fun k ↦ ?_) hrhs0
    rw [hYZ_step k]
    refine (bsdePicard_contraction hW hc hmeas hnat hξ_meas hξ_lp hF hF_lip
      (hYZ_reg k).1 (hYZ_reg k).2.1 (hYZ_reg k).2.2.1 (hYZ_reg k).2.2.2
      hyInf_pred hzInf_pred hyInf_lp hzInf_lp).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    have h1_sq : Integrable (fun p : ℝ≥0 × Ω ↦ ((YZ k).1 p.1 p.2 - yInf p.1 p.2) ^ 2) μ :=
      ((hYZ_reg k).2.2.1.sub hyInf_lp).integrable_sq
    have h2_sq : Integrable (fun p : ℝ≥0 × Ω ↦ ((YZ k).2 p.1 p.2 - zInf p.1 p.2) ^ 2) μ :=
      ((hYZ_reg k).2.2.2.sub hzInf_lp).integrable_sq
    have h_in_int : Integrable (fun p : ℝ≥0 × Ω ↦ Real.exp (β * (p.1 : ℝ)) *
        (((YZ k).1 p.1 p.2 - yInf p.1 p.2) ^ 2 + ((YZ k).2 p.1 p.2 - zInf p.1 p.2) ^ 2)) μ :=
      integrable_exp_mul_of_integrable β (h1_sq.add h2_sq)
    rw [← integral_add h1_sq h2_sq, ← integral_const_mul]
    refine integral_mono_ae h_in_int ((h1_sq.add h2_sq).const_mul _) ?_
    filter_upwards [ae_prod_timeMeasure_le P T] with p hpT
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hpT) hβ_pos))
      (by positivity)
  have hY_sq0 : Tendsto (fun k ↦ ∫ p, ((YZ (k + 1)).1 p.1 p.2 - Y p.1 p.2) ^ 2 ∂μ) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (fun k ↦ integral_sq_le_weighted_energy hβ_pos
        (hYZ_reg (k + 1)).2.2.1 hY_lp (hYZ_reg (k + 1)).2.2.2 hZ_lp) hE_to_zero
  have hZ_sq0 : Tendsto (fun k ↦ ∫ p, ((YZ (k + 1)).2 p.1 p.2 - Z p.1 p.2) ^ 2 ∂μ) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (fun (k : ℕ) ↦ by
        dsimp only [Ediff, Y, Z]
        simpa only [add_comm] using integral_sq_le_weighted_energy hβ_pos
          (hYZ_reg (k + 1)).2.2.2 hZ_lp (hYZ_reg (k + 1)).2.2.1 hY_lp) hE_to_zero
  have hY_ae := ae_eq_of_tendsto_eLpNorm_two (fun k ↦ (hYZ_reg (k + 1)).2.2.1) hY_lp hyInf_lp
    (tendsto_eLpNorm_two_zero_of_tendsto_integral_sq
      (fun k ↦ (hYZ_reg (k + 1)).2.2.1.sub hY_lp) hY_sq0) (hyInf_eLp.comp (tendsto_add_atTop_nat 1))
  have hZ_ae := ae_eq_of_tendsto_eLpNorm_two (fun k ↦ (hYZ_reg (k + 1)).2.2.2) hZ_lp hzInf_lp
    (tendsto_eLpNorm_two_zero_of_tendsto_integral_sq
      (fun k ↦ (hYZ_reg (k + 1)).2.2.2.sub hZ_lp) hZ_sq0) (hzInf_eLp.comp (tendsto_add_atTop_nat 1))
  have hg_ae : (fun p : ℝ≥0 × Ω ↦ gInf p.1 p.2 - F p.1 p.2 (Y p.1 p.2) (Z p.1 p.2)) =ᵐ[μ] 0 := by
    filter_upwards [hY_ae, hZ_ae, ae_prod_timeMeasure_le P T] with ⟨s, ω⟩ hy hz hsT
    have hy' : Y s ω = yInf s ω := hy; have hz' : Z s ω = zInf s ω := hz
    simp [gInf, hsT, hy', hz']
  have hg_sec := Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hg_ae)
  refine ⟨Y, Z, hY_pred, hZ0, isBrownianBSDESolution_iff.mpr ⟨hY_ito.stronglyAdapted,
    hY_ito.ae_continuous, hY_ito.memLp_sSup_abs_Icc hc T, hZ_bi,
    hF.brownianIntegrable_ite_le hY_pred hZ_bi.isStronglyPredictable hY_lp hZ_lp, fun t ht ↦ ?_⟩⟩
  filter_upwards [hY_eq_gInf t ht, hg_sec] with ω hYt hgω
  have hYt' : Y t ω = ξ ω + (∫ s in Set.Ioc t T, gInf s ω ∂(timeMeasure T)) -
      (hW.itoIntegral Z T ω - hW.itoIntegral Z t ω) := hYt
  have hint_eq : ∫ s in Set.Ioc t T, gInf s ω ∂(timeMeasure T) =
      ∫ s in Set.Ioc t T, F s ω (Y s ω) (Z s ω) ∂(timeMeasure T) :=
    setIntegral_congr_ae measurableSet_Ioc (hgω.mono fun s hs0 _ ↦ sub_eq_zero.mp hs0)
  rw [hYt', hint_eq]

/-- Canonical state process `Y` solving the Brownian BSDE on `[0, T]` with terminal condition `ξ`
and driver `F` (returns a strongly predictable solution when one exists with control vanishing
after `T`, and `0` otherwise). -/
noncomputable def brownianBSDESolution (hW : IsFilteredPreBrownianReal ℱ W P)
    (T : ℝ≥0) (ξ : Ω → ℝ) (F : ℝ≥0 → Ω → ℝ → ℝ → ℝ) : ℝ≥0 → Ω → ℝ := by
  classical
  exact if h : ∃ p : (ℝ≥0 → Ω → ℝ) × (ℝ≥0 → Ω → ℝ), IsStronglyPredictable ℱ p.1 ∧
      (∀ t ω, T < t → p.2 t ω = 0) ∧ IsBrownianBSDESolution hW T ξ F p.1 p.2 then h.choose.1
  else 0

/-- Canonical control process `Z` solving the Brownian BSDE on `[0, T]` with terminal condition `ξ`
and driver `F` (returns a control vanishing after `T` paired with `brownianBSDESolution` when such a
solution pair exists, and `0` otherwise). -/
noncomputable def brownianBSDEControl (hW : IsFilteredPreBrownianReal ℱ W P)
    (T : ℝ≥0) (ξ : Ω → ℝ) (F : ℝ≥0 → Ω → ℝ → ℝ → ℝ) : ℝ≥0 → Ω → ℝ := by
  classical
  exact if h : ∃ p : (ℝ≥0 → Ω → ℝ) × (ℝ≥0 → Ω → ℝ), IsStronglyPredictable ℱ p.1 ∧
      (∀ t ω, T < t → p.2 t ω = 0) ∧ IsBrownianBSDESolution hW T ξ F p.1 p.2 then h.choose.2
  else 0

/-- Definitional unfolding lemma for `brownianBSDESolution`. -/
theorem brownianBSDESolution_def (hW : IsFilteredPreBrownianReal ℱ W P)
    (T : ℝ≥0) (ξ : Ω → ℝ) (F : ℝ≥0 → Ω → ℝ → ℝ → ℝ) :
    hW.brownianBSDESolution T ξ F = by
      classical
      exact if h : ∃ p : (ℝ≥0 → Ω → ℝ) × (ℝ≥0 → Ω → ℝ), IsStronglyPredictable ℱ p.1 ∧
          (∀ t ω, T < t → p.2 t ω = 0) ∧ IsBrownianBSDESolution hW T ξ F p.1 p.2 then h.choose.1
      else 0 := by rfl

/-- Definitional unfolding lemma for `brownianBSDEControl`. -/
theorem brownianBSDEControl_def (hW : IsFilteredPreBrownianReal ℱ W P)
    (T : ℝ≥0) (ξ : Ω → ℝ) (F : ℝ≥0 → Ω → ℝ → ℝ → ℝ) :
    hW.brownianBSDEControl T ξ F = by
      classical
      exact if h : ∃ p : (ℝ≥0 → Ω → ℝ) × (ℝ≥0 → Ω → ℝ), IsStronglyPredictable ℱ p.1 ∧
          (∀ t ω, T < t → p.2 t ω = 0) ∧ IsBrownianBSDESolution hW T ξ F p.1 p.2 then h.choose.2
      else 0 := by rfl

/-- `hW.brownianBSDESolution T ξ F` is always strongly `ℱ`-predictable. -/
theorem isStronglyPredictable_brownianBSDESolution (hW : IsFilteredPreBrownianReal ℱ W P)
    (T : ℝ≥0) (ξ : Ω → ℝ) (F : ℝ≥0 → Ω → ℝ → ℝ → ℝ) :
    IsStronglyPredictable ℱ (hW.brownianBSDESolution T ξ F) := by
  classical
  rw [brownianBSDESolution_def]; split_ifs with h
  · exact h.choose_spec.1
  · exact stronglyMeasurable_const

/-- `hW.brownianBSDEControl T ξ F` vanishes identically strictly after the horizon `T`. -/
theorem brownianBSDEControl_eq_zero_of_gt (hW : IsFilteredPreBrownianReal ℱ W P)
    (T : ℝ≥0) (ξ : Ω → ℝ) (F : ℝ≥0 → Ω → ℝ → ℝ → ℝ) {t : ℝ≥0} (ht : T < t) (ω : Ω) :
    hW.brownianBSDEControl T ξ F t ω = 0 := by
  classical
  rw [brownianBSDEControl_def]; split_ifs with h
  · exact h.choose_spec.2.1 t ω ht
  · rfl

/-- `(hW.brownianBSDESolution T ξ F, hW.brownianBSDEControl T ξ F)` satisfies
`IsBrownianBSDESolution hW T ξ F` under Pardoux–Peng hypotheses. -/
theorem isBrownianBSDESolution_brownianBSDESolution (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hmeas : ∀ t, StronglyMeasurable (W t)) {T : ℝ≥0}
    (hnat : ℱ T ≤ (Filtration.natural W hmeas).nullAugment P T)
    {ξ : Ω → ℝ} (hξ_meas : StronglyMeasurable[ℱ T] ξ) (hξ_lp : MemLp ξ 2 P)
    {F : ℝ≥0 → Ω → ℝ → ℝ → ℝ} (hF : IsLipschitzBSDEDriver ℱ P T F) :
    IsBrownianBSDESolution hW T ξ F
      (hW.brownianBSDESolution T ξ F) (hW.brownianBSDEControl T ξ F) := by
  classical
  obtain ⟨Y, Z, hYp, hZ0, hsol⟩ := hW.exists_isBrownianBSDESolution hc hmeas hnat hξ_meas hξ_lp hF
  have hex : ∃ p : (ℝ≥0 → Ω → ℝ) × (ℝ≥0 → Ω → ℝ), IsStronglyPredictable ℱ p.1 ∧
      (∀ t ω, T < t → p.2 t ω = 0) ∧ IsBrownianBSDESolution hW T ξ F p.1 p.2 :=
    ⟨(Y, Z), hYp, hZ0, hsol⟩
  rw [brownianBSDESolution_def, brownianBSDEControl_def, dite_eq_left hex, dite_eq_left hex]
  exact hex.choose_spec.2.2

end BSDEExistence

end TauCeti.Probability.IsFilteredPreBrownianReal

/-! ### Nontriviality and Non-Vacuity Witnesses -/

namespace ProbabilityTheory

/-- Concrete nontrivial positive witness on Wiener space (`T = 1`, `ξ = W 1`, affine driver
`F(t, ω, y, z) = 1`): `(Y, Z)` solves `IsBrownianBSDESolution` with `Y 0 = 1` almost surely and
`Z = 1` on `(0, 1] × Ω`, and satisfies exact BSDE–Itô duality against `X = W`
(`E[W 1 ^ 2] - E[Y 0 * 0] = ∫_{(0, 1] × Ω} (0 - 1 * W_s + 1 * 1) = 1`). -/
theorem exists_nontrivial_isBrownianBSDESolution :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ)
      (hW : IsFilteredPreBrownianReal ℱ W P) (ξ : Ω → ℝ) (F : ℝ≥0 → Ω → ℝ → ℝ → ℝ)
      (Y Z : ℝ≥0 → Ω → ℝ),
      Nontrivial Ω ∧ IsLipschitzBSDEDriver ℱ P 1 F ∧ IsBrownianBSDESolution hW 1 ξ F Y Z ∧
        (Y 0 =ᵐ[P] fun _ ↦ 1) ∧
        (Function.uncurry Z =ᵐ[(timeMeasure 1).prod P] fun _ ↦ 1) ∧
        ∫ ω, ξ ω * W 1 ω ∂P - ∫ ω, Y 0 ω * 0 ∂P = 1 := by
  let Ω := ℕ → C(unitInterval, ℝ); let P : Measure Ω := stdWienerInfinitePi
  let W : ℝ≥0 → Ω → ℝ := gluedWienerProcess
  have hm : ∀ t, StronglyMeasurable (W t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  let ℱ := Filtration.natural W hm
  have hW := isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hm
  have hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω) := .of_forall continuous_gluedWienerProcess
  have h1_bi : BrownianIntegrable ℱ P (1 : ℝ≥0 → Ω → ℝ) :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 1⟩
  have h0_bi : BrownianIntegrable ℱ P (0 : ℝ≥0 → Ω → ℝ) :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, MemLp.zero⟩
  have hF : IsLipschitzBSDEDriver ℱ P 1 (linearBSDEDriver 0 0 1) :=
    isLipschitzBSDEDriver_linearBSDEDriver stronglyMeasurable_const stronglyMeasurable_const
      stronglyMeasurable_const ⟨0, le_rfl, fun _ _ _ ↦ by simp⟩ (memLp_const 1)
  have hW_ito : IsBrownianItoProcess hW 0 0 1 W := by
    refine isBrownianItoProcess_iff.mpr ⟨stronglyMeasurable_zero, MemLp.zero, h0_bi, h1_bi,
      Filtration.stronglyAdapted_natural hm, hc, fun t ↦ ?_⟩
    filter_upwards [(hW.itoIntegral_one_indist hc).ae_eq_eval t] with ω hω
    simpa [gluedWienerProcess_zero] using hω.symm
  let Y := hW.brownianBSDESolution 1 (W 1) (linearBSDEDriver 0 0 1)
  let Z := hW.brownianBSDEControl 1 (W 1) (linearBSDEDriver 0 0 1)
  have hsol := hW.isBrownianBSDESolution_brownianBSDESolution hc hm (ℱ.le_nullAugment P 1)
    (hW_ito.stronglyAdapted 1) (hW_ito.memLp hc 1) hF
  let Yref : ℝ≥0 → Ω → ℝ := fun t ω ↦ (1 - (min t 1 : ℝ)) + W t ω
  have hneg1_bi : BrownianIntegrable ℱ P (fun s (_ : Ω) ↦ if s ≤ (1 : ℝ≥0) then (-1 : ℝ) else 0) :=
    by simpa only [Pi.one_apply, mul_one] using (h1_bi.const_mul (-1)).ite_le_const 1
  have hYref_ito :
      IsBrownianItoProcess hW (fun _ ↦ 1) (fun s _ ↦ if s ≤ 1 then -1 else 0) 1 Yref := by
    refine isBrownianItoProcess_iff.mpr ⟨stronglyMeasurable_const, memLp_const 1, hneg1_bi, h1_bi,
      fun t ↦ stronglyMeasurable_const.add (hW_ito.stronglyAdapted t),
      hc.mono fun _ hcω ↦ by fun_prop, fun t ↦ ?_⟩
    filter_upwards [(hW.itoIntegral_one_indist hc).ae_eq_eval t] with ω hI1
    have hint : ∫ s, (if s ≤ (1 : ℝ≥0) then (-1 : ℝ) else 0) ∂(timeMeasure t) = -(min t 1 : ℝ) := by
      rw [integral_timeMeasure_eq_min_of_gt_zero (T := 1)
          (fun s hs ↦ ite_eq_right (not_le_of_gt hs)) t,
        integral_congr_ae ((ae_timeMeasure_le (min t 1)).mono fun s hs ↦
          ite_eq_left (hs.trans (min_le_right t 1))),
        integral_const, smul_eq_mul, Measure.real_def, timeMeasure_univ, ENNReal.coe_toReal]
      simp [NNReal.coe_min]
    change (1 - (min t 1 : ℝ)) + W t ω =
      1 + (∫ s, (if s ≤ (1 : ℝ≥0) then (-1 : ℝ) else 0) ∂(timeMeasure t)) + hW.itoIntegral 1 t ω
    have hI1' : hW.itoIntegral 1 t ω = W t ω := by
      simpa only [gluedWienerProcess_zero, sub_zero] using hI1
    rw [hint, hI1']; ring
  have href : IsBrownianBSDESolution hW 1 (W 1) (linearBSDEDriver 0 0 1) Yref 1 := by
    refine isBrownianBSDESolution_iff.mpr ⟨hYref_ito.stronglyAdapted, hYref_ito.ae_continuous,
      hYref_ito.memLp_sSup_abs_Icc hc 1, h1_bi,
      by simpa [linearBSDEDriver_apply] using h1_bi.ite_le_const 1, fun t ht ↦ ?_⟩
    filter_upwards [(hW.itoIntegral_one_indist hc).ae_eq_eval 1,
      (hW.itoIntegral_one_indist hc).ae_eq_eval t] with ω hI1 hIt
    have hint : ∫ s in Set.Ioc t 1, (1 : ℝ) ∂(timeMeasure 1) = 1 - (t : ℝ) := by
      rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, timeMeasure_def,
        Measure.restrict_apply measurableSet_Ioc, Set.Ioc_inter_Ioc, max_eq_left zero_le,
        min_self, ← nnvolume_def, nnvolume_Ioc, ENNReal.coe_toReal, NNReal.coe_sub ht,
        NNReal.coe_one]
    have hI1' : hW.itoIntegral 1 1 ω = W 1 ω := by
      simpa only [gluedWienerProcess_zero, sub_zero] using hI1
    have hIt' : hW.itoIntegral 1 t ω = W t ω := by
      simpa only [gluedWienerProcess_zero, sub_zero] using hIt
    have hmin : min (t : ℝ) 1 = (t : ℝ) := min_eq_left (by exact_mod_cast ht)
    dsimp only [Yref]
    simp only [linearBSDEDriver_apply, Pi.zero_apply, Pi.one_apply, zero_mul, add_zero, zero_add]
    rw [hmin, hint, hI1', hIt']; ring
  obtain ⟨hY_eq, hZ_eq⟩ := hsol.unique hc hF href
  refine ⟨Ω, inferInstance, P, inferInstance, ℱ, W, hW, W 1, linearBSDEDriver 0 0 1, Y, Z,
    ⟨0, fun _ ↦ ContinuousMap.const unitInterval 1,
      fun h ↦ zero_ne_one (congrArg (fun f : Ω ↦ f 0 0) h)⟩, hF, hsol, ?_, hZ_eq, ?_⟩
  · filter_upwards [hY_eq] with ω hω
    have h0 := hω 0 zero_le; dsimp only [Yref, W] at h0; simpa [gluedWienerProcess_zero] using h0
  · have hduality := href.integral_mul_itoProcess_eq hc hW_ito
    rw [show ∫ ω, Y 0 ω * 0 ∂P = ∫ ω, Yref 0 ω * (0 : Ω → ℝ) ω ∂P by simp, hduality]
    have hW_int : Integrable (fun p : ℝ≥0 × Ω ↦ W p.1 p.2) ((timeMeasure 1).prod P) :=
      (memLp_uncurry_of_itoProcess hc hW_ito 1).integrable one_le_two
    have hW0_int : ∫ p, W p.1 p.2 ∂((timeMeasure 1).prod P) = 0 := by
      rw [integral_prod _ hW_int]
      have hsec (s : ℝ≥0) : ∫ ω, W s ω ∂P = 0 := by
        rw [← integral_congr_ae (((hW.itoIntegral_one_indist hc).ae_eq_eval s).mono fun ω hω ↦ by
          simpa [gluedWienerProcess_zero] using hω)]
        exact hW.integral_itoIntegral_eq_zero hc h1_bi s
      simp [hsec]
    have hμ_univ : ((timeMeasure 1).prod P) Set.univ = 1 := by
      rw [← Set.univ_prod_univ, Measure.prod_prod, timeMeasure_univ, measure_univ, mul_one]; simp
    have hone_int : ∫ _ : ℝ≥0 × Ω, (1 : ℝ) ∂((timeMeasure 1).prod P) = 1 := by
      rw [integral_const, smul_eq_mul, mul_one, Measure.real_def, hμ_univ]; simp
    have hsub : (fun p : ℝ≥0 × Ω ↦ Yref p.1 p.2 * (0 : ℝ≥0 → Ω → ℝ) p.1 p.2 -
        (linearBSDEDriver 0 0 1) p.1 p.2 (Yref p.1 p.2) ((1 : ℝ≥0 → Ω → ℝ) p.1 p.2) * W p.1 p.2 +
          (1 : ℝ≥0 → Ω → ℝ) p.1 p.2 * (1 : ℝ≥0 → Ω → ℝ) p.1 p.2) = fun p ↦ (1 : ℝ) - W p.1 p.2 := by
      ext p; simp [linearBSDEDriver_apply]; ring
    rw [hsub, integral_sub (integrable_const 1) hW_int, hone_int, hW0_int, sub_zero]

/-- Concrete nontrivial negative witness on Wiener space (`T = 1`, `ξ = W 1`, `F = 0`):
`(Y, Z) = (0, 0)` fails `IsBrownianBSDESolution` because `0 ≠ᵐ[P] W 1` (`E[(W 1)²] = 1 ≠ 0`). -/
theorem exists_nontrivial_not_isBrownianBSDESolution :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ)
      (hW : IsFilteredPreBrownianReal ℱ W P) (ξ : Ω → ℝ) (F : ℝ≥0 → Ω → ℝ → ℝ → ℝ)
      (Y Z : ℝ≥0 → Ω → ℝ),
      Nontrivial Ω ∧ IsLipschitzBSDEDriver ℱ P 1 F ∧ ¬ IsBrownianBSDESolution hW 1 ξ F Y Z := by
  let Ω := ℕ → C(unitInterval, ℝ); let P : Measure Ω := stdWienerInfinitePi
  let W : ℝ≥0 → Ω → ℝ := gluedWienerProcess
  have hm : ∀ t, StronglyMeasurable (W t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  let ℱ := Filtration.natural W hm
  have hW := isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hm
  have hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω) := .of_forall continuous_gluedWienerProcess
  have h1_bi : BrownianIntegrable ℱ P (1 : ℝ≥0 → Ω → ℝ) :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 1⟩
  have hF : IsLipschitzBSDEDriver ℱ P 1 (fun _ _ _ _ ↦ 0) :=
    ⟨fun _ _ ↦ stronglyMeasurable_const, MemLp.zero, ⟨0, le_rfl, fun _ _ _ _ _ _ _ ↦ by simp⟩⟩
  refine ⟨Ω, inferInstance, P, inferInstance, ℱ, W, hW, W 1, fun _ _ _ _ ↦ 0, 0, 0,
    ⟨0, fun _ ↦ ContinuousMap.const unitInterval 1,
      fun h ↦ zero_ne_one (congrArg (fun f : Ω ↦ f 0 0) h)⟩, hF, fun hsol ↦ ?_⟩
  have hI1 : hW.itoIntegral 1 1 =ᵐ[P] W 1 :=
    ((hW.itoIntegral_one_indist hc).ae_eq_eval 1).mono fun ω hω ↦ by
      simpa [gluedWienerProcess_zero] using hω
  have hμ_univ : ((timeMeasure 1).prod P) Set.univ = 1 := by
    rw [← Set.univ_prod_univ, Measure.prod_prod, timeMeasure_univ, measure_univ, mul_one]; simp
  have hμ_ne : (timeMeasure 1).prod P ≠ 0 := fun h0 ↦ by simp [h0] at hμ_univ
  have heLp_eq : eLpNorm (W 1) 2 P = eLpNorm (Function.uncurry (1 : ℝ≥0 → Ω → ℝ)) 2
      ((timeMeasure 1).prod P) := by
    rw [← hW.eLpNorm_itoIntegral_eq hc h1_bi 1]; exact eLpNorm_congr_ae hI1.symm
  have heLp0 : eLpNorm (W 1) 2 P = 0 := by
    rw [eLpNorm_congr_ae hsol.ae_eq_terminal.symm]; simp
  have heLp1 : eLpNorm (Function.uncurry (1 : ℝ≥0 → Ω → ℝ)) 2 ((timeMeasure 1).prod P) = 1 := by
    rw [show Function.uncurry (1 : ℝ≥0 → Ω → ℝ) = fun _ ↦ (1 : ℝ) from rfl,
      eLpNorm_const (1 : ℝ) two_ne_zero hμ_ne, hμ_univ]; simp
  rw [heLp0, heLp1] at heLp_eq; exact zero_ne_one heLp_eq

end ProbabilityTheory

end
end
