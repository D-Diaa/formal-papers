module

public import PaperLib.Probability.StochasticCalculus.IndepGirsanov.MeasureChange

import PaperLib.Probability.FunctionalLimit.BrownianGluing
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticIntegration.Elementary
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Finance.SimpleStrategy.Approximation

/-!
# Girsanov Itô-Integral Drift-Shift Formulas and Unbounded-Novikov Witness

This module proves absolute-continuity invariance of `TauCeti.LocallyBrownianIntegrable`, the 1D
and multidimensional Girsanov drift-shift formulas for `localItoIntegral` and
`multiLocalItoIntegral` under `Q ≪ P`, and a domain-authentic `[Nontrivial]` unbounded-Novikov
multidimensional Girsanov witness on `piGluedWienerMeasure (Fin 2)`.

## Main declarations

* `TauCeti.LocallyBrownianIntegrable.mono_ac`.
* `ProbabilityTheory.localItoIntegral_girsanovDrift_ae_eq`,
  `ProbabilityTheory.localItoIntegral_girsanovDrift_indist`,
  `ProbabilityTheory.multiLocalItoIntegral_girsanovDrift_ae_eq`,
  `ProbabilityTheory.multiLocalItoIntegral_girsanovDrift_indist`.
* `ProbabilityTheory.exists_indepNovikov_girsanov_witness`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology

/-! ### Absolute-continuity invariance and Girsanov Itô-integral drift-shift lemmas -/

namespace TauCeti.LocallyBrownianIntegrable

/-- Absolute continuity of measures preserves `LocallyBrownianIntegrable`. -/
theorem mono_ac {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P Q : Measure Ω} {K : ℝ≥0 → Ω → ℝ} (hK : LocallyBrownianIntegrable ℱ P K)
    (hQP : Q ≪ P) : LocallyBrownianIntegrable ℱ Q K :=
  ⟨hK.isStronglyPredictable, hQP hK.ae_memLp⟩

end TauCeti.LocallyBrownianIntegrable

namespace ProbabilityTheory

private lemma simpleGains_girsanovDrift_eq {Ω : Type*} {τ : ℕ → ℝ≥0} {n : ℕ}
    {a : ℕ → Ω → ℝ} {W H : ℝ≥0 → Ω → ℝ} {T t : ℝ≥0} {ω : Ω}
    (hτ : MonotoneOn τ (Set.Iic n))
    (hH : IntegrableOn (fun s ↦ H s ω) (Ioc 0 T) nnvolume) :
    simpleGains τ n a (girsanovDrift W H T) t ω =
      simpleGains τ n a W t ω -
        ∫ s in Ioc 0 (min t T), simpleHolding τ n a s ω * H s ω ∂nnvolume := by
  let Ht (s : ℝ≥0) : ℝ := if s ≤ T then H s ω else 0
  have hHt_int (u : ℝ≥0) : IntegrableOn Ht (Ioc 0 u) nnvolume := by
    rw [← Ioc_union_Ioc_eq_Ioc (zero_le (a := min u T)) (min_le_left u T)]
    refine IntegrableOn.union
      ((hH.mono_set (Ioc_subset_Ioc_right (min_le_right u T))).congr_fun
        (fun s hs ↦ by dsimp only [Ht]; exact (ite_eq_left (hs.2.trans (min_le_right u T))).symm)
        measurableSet_Ioc)
      ((integrableOn_zero (μ := nnvolume) (s := Ioc (min u T) u)).congr_fun
        (fun s hs ↦ by
          have hnot : ¬ s ≤ T := fun hle ↦ hs.1.not_ge (le_min hs.2 hle)
          dsimp only [Ht]; exact (ite_eq_right hnot).symm) measurableSet_Ioc)
  have hIeq (u : ℝ≥0) :
      ∫ s in Ioc 0 (min u T), H s ω ∂nnvolume = ∫ s in Ioc 0 u, Ht s ∂nnvolume := by
    rw [← Ioc_union_Ioc_eq_Ioc (zero_le (a := min u T)) (min_le_left u T),
      setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        ((hH.mono_set (Ioc_subset_Ioc_right (min_le_right u T))).congr_fun
          (fun s hs ↦ by dsimp only [Ht]; exact (ite_eq_left (hs.2.trans (min_le_right u T))).symm)
          measurableSet_Ioc)
        ((integrableOn_zero (μ := nnvolume) (s := Ioc (min u T) u)).congr_fun
          (fun s hs ↦ by
            have hnot : ¬ s ≤ T := fun hle ↦ hs.1.not_ge (le_min hs.2 hle)
            dsimp only [Ht]; exact (ite_eq_right hnot).symm) measurableSet_Ioc)]
    have h1 : ∫ s in Ioc 0 (min u T), Ht s ∂nnvolume =
        ∫ s in Ioc 0 (min u T), H s ω ∂nnvolume :=
      setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
        dsimp only [Ht]; exact ite_eq_left (hs.2.trans (min_le_right u T))
    have h2 : ∫ s in Ioc (min u T) u, Ht s ∂nnvolume = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
        have hnot : ¬ s ≤ T := fun hle ↦ hs.1.not_ge (le_min hs.2 hle)
        dsimp only [Ht]; exact ite_eq_right hnot
    rw [h1, h2, add_zero]
  have hsub : simpleGains τ n a (girsanovDrift W H T) t ω =
      simpleGains τ n a W t ω -
        simpleGains τ n a (fun u _ ↦ ∫ s in Ioc 0 u, Ht s ∂nnvolume) t ω := by
    simp only [simpleGains_def, girsanovDrift_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hIeq, hIeq]; ring
  have hgain : simpleGains τ n a (fun u _ ↦ ∫ s in Ioc 0 u, Ht s ∂nnvolume) t ω =
      ∫ s in Ioc 0 t, simpleHolding τ n a s ω * Ht s ∂nnvolume := by
    have hpiece (j : ℕ) (hj : j < n) :
        ∫ s in Ioc 0 (min (τ (j + 1)) t), Ht s ∂nnvolume -
          ∫ s in Ioc 0 (min (τ j) t), Ht s ∂nnvolume =
          ∫ s in Ioc 0 t, (Ioc (τ j) (τ (j + 1))).indicator Ht s ∂nnvolume := by
      have hτj : τ j ≤ τ (j + 1) := hτ hj.le hj (Nat.le_succ j)
      have hmin : min (τ j) t ≤ min (τ (j + 1)) t := min_le_min_right t hτj
      have hsub1 : ∫ s in Ioc 0 (min (τ (j + 1)) t), Ht s ∂nnvolume =
          ∫ s in Ioc 0 (min (τ j) t), Ht s ∂nnvolume +
            ∫ s in Ioc (min (τ j) t) (min (τ (j + 1)) t), Ht s ∂nnvolume := by
        rw [← Ioc_union_Ioc_eq_Ioc (zero_le (a := min (τ j) t)) hmin,
          setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
            ((hHt_int t).mono_set (Ioc_subset_Ioc_right (min_le_right _ _)))
            ((hHt_int t).mono_set (Ioc_subset_Ioc (zero_le : (0 : ℝ≥0) ≤ _) (min_le_right _ _)))]
      have hset : Ioc 0 t ∩ Ioc (τ j) (τ (j + 1)) = Ioc (min (τ j) t) (min (τ (j + 1)) t) := by
        rw [Set.Ioc_inter_Ioc, max_eq_right (zero_le : (0 : ℝ≥0) ≤ _), min_comm t (τ (j + 1))]
        rcases le_total (τ j) t with h | h
        · rw [min_eq_left h]
        · rw [min_eq_right h, min_eq_right (h.trans hτj), Set.Ioc_self,
            Set.Ioc_eq_empty h.not_gt]
      rw [hsub1, add_sub_cancel_left, setIntegral_indicator measurableSet_Ioc, hset]
    have hholding (s : ℝ≥0) :
        simpleHolding τ n a s ω * Ht s =
          ∑ j ∈ Finset.range n, (Ioc (τ j) (τ (j + 1))).indicator (fun u ↦ a j ω * Ht u) s := by
      rw [simpleHolding_def, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hs : s ∈ Ioc (τ j) (τ (j + 1)) <;> simp [hs]
    rw [simpleGains_def]
    calc ∑ j ∈ Finset.range n, a j ω *
            (∫ s in Ioc 0 (min (τ (j + 1)) t), Ht s ∂nnvolume -
              ∫ s in Ioc 0 (min (τ j) t), Ht s ∂nnvolume)
        = ∑ j ∈ Finset.range n, ∫ s in Ioc 0 t,
              (Ioc (τ j) (τ (j + 1))).indicator (fun u ↦ a j ω * Ht u) s ∂nnvolume := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [hpiece j (Finset.mem_range.mp hj), ← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
          by_cases hs : s ∈ Ioc (τ j) (τ (j + 1)) <;> simp [hs]
      _ = ∫ s in Ioc 0 t,
            ∑ j ∈ Finset.range n,
              (Ioc (τ j) (τ (j + 1))).indicator (fun u ↦ a j ω * Ht u) s ∂nnvolume :=
          (integral_finsetSum (Finset.range n) fun j _ ↦
            ((hHt_int t).const_mul (a j ω)).indicator measurableSet_Ioc).symm
      _ = ∫ s in Ioc 0 t, simpleHolding τ n a s ω * Ht s ∂nnvolume := by
          simp_rw [hholding]
  have hcut : ∫ s in Ioc 0 t, simpleHolding τ n a s ω * Ht s ∂nnvolume =
      ∫ s in Ioc 0 (min t T), simpleHolding τ n a s ω * H s ω ∂nnvolume := by
    have hst : IntegrableOn (fun s ↦ simpleHolding τ n a s ω * Ht s) (Ioc 0 t) nnvolume := by
      have heq : (fun s ↦ simpleHolding τ n a s ω * Ht s) =
          fun s ↦ ∑ j ∈ Finset.range n,
            (Ioc (τ j) (τ (j + 1))).indicator (fun u ↦ a j ω * Ht u) s := by
        ext s; rw [simpleHolding_def, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hs : s ∈ Ioc (τ j) (τ (j + 1)) <;> simp [hs]
      rw [heq]
      exact integrable_finsetSum (Finset.range n) fun j _ ↦
        ((hHt_int t).const_mul (a j ω)).indicator measurableSet_Ioc
    rw [← Ioc_union_Ioc_eq_Ioc (zero_le (a := min t T)) (min_le_left t T),
      setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hst.mono_set (Ioc_subset_Ioc_right (min_le_left t T)))
        (hst.mono_set (Ioc_subset_Ioc_left (zero_le (a := min t T))))]
    have h1 : ∫ s in Ioc 0 (min t T), simpleHolding τ n a s ω * Ht s ∂nnvolume =
        ∫ s in Ioc 0 (min t T), simpleHolding τ n a s ω * H s ω ∂nnvolume :=
      setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
        dsimp only [Ht]; rw [ite_eq_left (hs.2.trans (min_le_right t T))]
    have h2 : ∫ s in Ioc (min t T) t, simpleHolding τ n a s ω * Ht s ∂nnvolume = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
        have hnot : ¬ s ≤ T := fun hle ↦ hs.1.not_ge (le_min hs.2 hle)
        dsimp only [Ht]; rw [ite_eq_right hnot, mul_zero]
    rw [h1, h2, add_zero]
  rw [hsub, hgain, hcut]

private lemma itoIntegral_girsanovDrift_ae_eq_of_brownianIntegrable {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P Q : Measure Ω} [IsProbabilityMeasure Q] {ℱ : Filtration ℝ≥0 mΩ}
    {W H G : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : LocallyBrownianIntegrable ℱ P H)
    {T : ℝ≥0} (hQP : Q ≪ P)
    (hWH : IsFilteredPreBrownianReal ℱ (girsanovDrift W H T) Q)
    (hGP : BrownianIntegrable ℱ P G) (hGQ : BrownianIntegrable ℱ Q G) (t : ℝ≥0) :
    hWH.itoIntegral G t =ᵐ[Q]
      fun ω ↦ hW.itoIntegral G t ω - ∫ s in Ioc 0 (min t T), G s ω * H s ω ∂nnvolume := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hc_Q : ∀ᵐ ω ∂Q, Continuous (fun t ↦ girsanovDrift W H T t ω) :=
    hQP (ae_continuous_girsanovDrift hc hH T)
  have hH_Q : LocallyBrownianIntegrable ℱ Q H := hH.mono_ac hQP
  have hG_PQ : MemLp (Function.uncurry G) 2 ((timeMeasure t).prod (P + Q)) := by
    rw [Measure.prod_add]; exact (hGP.memLp_timeMeasure t).add_measure (hGQ.memLp_timeMeasure t)
  have hex (m : ℕ) :=
    ℱ.exists_simpleHolding_eLpNorm_sub_lt_timeMeasure (P + Q) t hGP.isStronglyPredictable hG_PQ
      (ENNReal.ofReal_pos.mpr (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1)))
  choose n τ a C hτ0 hτ_strict ha_sm ha_bdd herr using hex
  let Sm (m : ℕ) : ℝ≥0 → Ω → ℝ := simpleHolding (τ m) (n m) (a m)
  have hSm_bi_P (m : ℕ) : BrownianIntegrable ℱ P (Sm m) :=
    brownianIntegrable_simpleHolding (ha_sm m) fun j hj ↦
      MemLp.of_bound ((ha_sm m j hj).mono (ℱ.le _)).aestronglyMeasurable (C m)
        (.of_forall fun ω ↦ ha_bdd m j hj ω)
  have hSm_bi_Q (m : ℕ) : BrownianIntegrable ℱ Q (Sm m) :=
    brownianIntegrable_simpleHolding (ha_sm m) fun j hj ↦
      MemLp.of_bound ((ha_sm m j hj).mono (ℱ.le _)).aestronglyMeasurable (C m)
        (.of_forall fun ω ↦ ha_bdd m j hj ω)
  have herr_P (m : ℕ) : eLpNorm (Function.uncurry (Sm m) - Function.uncurry G) 2
      ((timeMeasure t).prod P) < ENNReal.ofReal (1 / ((m : ℝ) + 1)) :=
    (eLpNorm_mono_measure (fun p : ℝ≥0 × Ω ↦ Sm m p.1 p.2 - G p.1 p.2)
      (Measure.prod_mono le_rfl (Measure.le_add_right le_rfl))).trans_lt (herr m)
  have herr_Q (m : ℕ) : eLpNorm (Function.uncurry (Sm m) - Function.uncurry G) 2
      ((timeMeasure t).prod Q) < ENNReal.ofReal (1 / ((m : ℝ) + 1)) :=
    (eLpNorm_mono_measure (fun p : ℝ≥0 × Ω ↦ Sm m p.1 p.2 - G p.1 p.2)
      (Measure.prod_mono le_rfl (Measure.le_add_left le_rfl))).trans_lt (herr m)
  have hzero : Tendsto (fun m : ℕ ↦ ENNReal.ofReal (1 / ((m : ℝ) + 1))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
  have hL2_P : Tendsto (fun m ↦ eLpNorm (Function.uncurry (Sm m) - Function.uncurry G) 2
      ((timeMeasure t).prod P)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero (fun _ ↦ bot_le)
      fun m ↦ (herr_P m).le
  have hL2_Q : Tendsto (fun m ↦ eLpNorm (Function.uncurry (Sm m) - Function.uncurry G) 2
      ((timeMeasure t).prod Q)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero (fun _ ↦ bot_le)
      fun m ↦ (herr_Q m).le
  have hI_P : TendstoInMeasure P (fun m ↦ simpleGains (τ m) (n m) (a m) W t) atTop
      (hW.itoIntegral G t) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm (OfNat.ofNat_ne_zero 2) (hL2_P.congr fun m ↦ ?_)
    change eLpNorm (Function.uncurry (Sm m - G)) 2 ((timeMeasure t).prod P) = _
    rw [← hW.eLpNorm_itoIntegral_eq hc ((hSm_bi_P m).sub hGP) t]
    refine eLpNorm_congr_ae ?_
    filter_upwards [(hW.itoIntegral_simpleHolding_indist hc (hτ_strict m).monotoneOn (ha_sm m)
        (fun j hj ↦ MemLp.of_bound ((ha_sm m j hj).mono (ℱ.le _)).aestronglyMeasurable (C m)
          (.of_forall fun ω ↦ ha_bdd m j hj ω))).ae_eq_eval t,
      (hW.itoIntegral_sub_indist hc (hSm_bi_P m) hGP).ae_eq_eval t] with ω h1 h2
    simp only [Pi.sub_apply, Sm, ← h1, h2]
  obtain ⟨φ₀, hφ₀, hP_ae⟩ := hI_P.exists_seq_tendsto_ae
  have hI_Q : TendstoInMeasure Q (fun k ↦ simpleGains (τ (φ₀ k)) (n (φ₀ k)) (a (φ₀ k))
      (girsanovDrift W H T) t) atTop (hWH.itoIntegral G t) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm (OfNat.ofNat_ne_zero 2)
      ((hL2_Q.comp hφ₀.tendsto_atTop).congr fun k ↦ ?_)
    change eLpNorm (Function.uncurry (Sm (φ₀ k) - G)) 2 ((timeMeasure t).prod Q) = _
    rw [← hWH.eLpNorm_itoIntegral_eq hc_Q ((hSm_bi_Q (φ₀ k)).sub hGQ) t]
    refine eLpNorm_congr_ae ?_
    filter_upwards [(hWH.itoIntegral_simpleHolding_indist hc_Q (hτ_strict (φ₀ k)).monotoneOn
        (ha_sm (φ₀ k)) (fun j hj ↦ MemLp.of_bound
          ((ha_sm (φ₀ k) j hj).mono (ℱ.le _)).aestronglyMeasurable (C (φ₀ k))
          (.of_forall fun ω ↦ ha_bdd (φ₀ k) j hj ω))).ae_eq_eval t,
      (hWH.itoIntegral_sub_indist hc_Q (hSm_bi_Q (φ₀ k)) hGQ).ae_eq_eval t] with ω h1 h2
    simp only [Pi.sub_apply, Sm, ← h1, h2]
  obtain ⟨φ₁, hφ₁, hQ_ae⟩ := hI_Q.exists_seq_tendsto_ae
  have hQ_meas : TendstoInMeasure Q (fun k ω ↦ itoQuadVar (Sm (φ₀ (φ₁ k)) - G) t ω) atTop
      (fun _ ↦ 0) := by
    have h0_memLp : MemLp (Function.uncurry (0 : ℝ≥0 → Ω → ℝ)) 2 ((timeMeasure t).prod Q) :=
      memLp_const 0
    have h0_qv : (fun ω ↦ itoQuadVar (0 : ℝ≥0 → Ω → ℝ) t ω) = fun _ ↦ 0 := by
      ext ω; simp [itoQuadVar_apply]
    rw [← h0_qv]
    refine tendstoInMeasure_itoQuadVar_of_tendsto_eLpNorm
      (fun k ↦ ((hSm_bi_Q (φ₀ (φ₁ k))).sub hGQ).memLp_timeMeasure t) h0_memLp ?_
    refine (hL2_Q.comp (hφ₀.comp hφ₁).tendsto_atTop).congr fun k ↦ ?_
    exact eLpNorm_congr_ae (.of_forall fun p ↦ by simp [Function.uncurry])
  obtain ⟨φ₂, hφ₂, hQV_ae⟩ := hQ_meas.exists_seq_tendsto_ae
  let ψ : ℕ → ℕ := φ₀ ∘ φ₁ ∘ φ₂
  have h1_loc : LocallyBrownianIntegrable ℱ Q (1 : ℝ≥0 → Ω → ℝ) :=
    ⟨stronglyMeasurable_const, .of_forall fun _ S ↦ by
      rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]; exact memLp_const 1⟩
  have hP_Q_0 : ∀ᵐ ω ∂Q, Tendsto (fun k ↦ simpleGains (τ (φ₀ k)) (n (φ₀ k)) (a (φ₀ k)) W t ω)
      atTop (𝓝 (hW.itoIntegral G t ω)) := hQP hP_ae
  have hP_Q_ae : ∀ᵐ ω ∂Q, Tendsto (fun j ↦ simpleGains (τ (ψ j)) (n (ψ j)) (a (ψ j)) W t ω)
      atTop (𝓝 (hW.itoIntegral G t ω)) :=
    hP_Q_0.mono fun ω hω ↦ hω.comp (hφ₁.comp hφ₂).tendsto_atTop
  have hQ_sub_ae : ∀ᵐ ω ∂Q, Tendsto (fun j ↦ simpleGains (τ (ψ j)) (n (ψ j)) (a (ψ j))
      (girsanovDrift W H T) t ω) atTop (𝓝 (hWH.itoIntegral G t ω)) :=
    hQ_ae.mono fun ω hω ↦ hω.comp hφ₂.tendsto_atTop
  filter_upwards [hP_Q_ae, hQ_sub_ae, hQV_ae,
    hH_Q.ae_integrableOn_mul h1_loc, hH_Q.ae_integrableOn_sq,
    hGQ.locallyBrownianIntegrable.ae_integrableOn_mul hH_Q,
    ae_all_iff.mpr fun j ↦ (hSm_bi_Q (ψ j)).locallyBrownianIntegrable.ae_integrableOn_mul hH_Q,
    ae_all_iff.mpr fun j ↦
      ((hSm_bi_Q (ψ j)).sub hGQ).locallyBrownianIntegrable.ae_integrableOn_sq]
    with ω hPt hQt hQVt hH1 hHsq hGH hSmH hDiffSq
  have hHT_int : IntegrableOn (fun s ↦ H s ω) (Ioc 0 T) nnvolume := by
    simpa only [Pi.one_apply, mul_one] using hH1 T
  have hsg_eq (j : ℕ) :
      simpleGains (τ (ψ j)) (n (ψ j)) (a (ψ j)) (girsanovDrift W H T) t ω =
        simpleGains (τ (ψ j)) (n (ψ j)) (a (ψ j)) W t ω -
          ∫ s in Ioc 0 (min t T), Sm (ψ j) s ω * H s ω ∂nnvolume :=
    simpleGains_girsanovDrift_eq (hτ_strict (ψ j)).monotoneOn hHT_int
  have hD_tend : Tendsto (fun j ↦ ∫ s in Ioc 0 (min t T), Sm (ψ j) s ω * H s ω ∂nnvolume)
      atTop (𝓝 (∫ s in Ioc 0 (min t T), G s ω * H s ω ∂nnvolume)) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    let ε : ℝ := δ / (2 * (itoQuadVar H t ω + 1))
    have hqv_nn : 0 ≤ itoQuadVar H t ω := by
      rw [itoQuadVar_apply]; exact integral_nonneg fun _ ↦ sq_nonneg _
    have hε : 0 < ε := by positivity
    have hε_bound : ε * itoQuadVar H t ω < δ / 2 := by
      dsimp only [ε]
      rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp hQVt) (ε * (δ / 2)) (mul_pos hε (half_pos hδ))
    refine ⟨J, fun j hj ↦ ?_⟩
    have hq_lt : itoQuadVar (Sm (ψ j) - G) t ω < ε * (δ / 2) := by
      have h1 := hJ j hj
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by
        rw [itoQuadVar_apply]; exact integral_nonneg fun _ ↦ sq_nonneg _)] at h1
      exact h1
    have hSm_sub : IntegrableOn (fun s ↦ Sm (ψ j) s ω * H s ω) (Ioc 0 (min t T)) nnvolume :=
      (hSmH j t).mono_set (Ioc_subset_Ioc_right (min_le_left t T))
    have hG_sub : IntegrableOn (fun s ↦ G s ω * H s ω) (Ioc 0 (min t T)) nnvolume :=
      (hGH t).mono_set (Ioc_subset_Ioc_right (min_le_left t T))
    have hpt (x y : ℝ) : |x * y| ≤ ε⁻¹ * x ^ 2 + ε * y ^ 2 := by
      by_cases hxy : |x| ≤ ε * |y|
      · calc |x * y| = |x| * |y| := abs_mul x y
          _ ≤ (ε * |y|) * |y| := mul_le_mul_of_nonneg_right hxy (abs_nonneg _)
          _ = ε * y ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
          _ ≤ ε⁻¹ * x ^ 2 + ε * y ^ 2 := le_add_of_nonneg_left (by positivity)
      · push Not at hxy
        have hyx : |y| ≤ ε⁻¹ * |x| := by
          rw [inv_mul_eq_div, le_div_iff₀ hε, mul_comm]; exact hxy.le
        calc |x * y| = |x| * |y| := abs_mul x y
          _ ≤ |x| * (ε⁻¹ * |x|) := mul_le_mul_of_nonneg_left hyx (abs_nonneg _)
          _ = ε⁻¹ * x ^ 2 := by rw [mul_left_comm, ← sq, sq_abs]
          _ ≤ ε⁻¹ * x ^ 2 + ε * y ^ 2 := le_add_of_nonneg_right (by positivity)
    have hdom_t : IntegrableOn
        (fun s ↦ ε⁻¹ * (Sm (ψ j) s ω - G s ω) ^ 2 + ε * (H s ω) ^ 2) (Ioc 0 t) nnvolume :=
      ((hDiffSq j t).const_mul ε⁻¹).add ((hHsq t).const_mul ε)
    calc dist (∫ s in Ioc 0 (min t T), Sm (ψ j) s ω * H s ω ∂nnvolume)
            (∫ s in Ioc 0 (min t T), G s ω * H s ω ∂nnvolume)
        = ‖∫ s in Ioc 0 (min t T), (Sm (ψ j) s ω - G s ω) * H s ω ∂nnvolume‖ := by
          rw [Real.dist_eq, ← Real.norm_eq_abs, ← integral_sub hSm_sub hG_sub]
          congr 1; refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_; ring
      _ ≤ ∫ s in Ioc 0 (min t T), ‖(Sm (ψ j) s ω - G s ω) * H s ω‖ ∂nnvolume :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ s in Ioc 0 (min t T),
            (ε⁻¹ * (Sm (ψ j) s ω - G s ω) ^ 2 + ε * (H s ω) ^ 2) ∂nnvolume :=
          setIntegral_mono_on ((hSm_sub.sub hG_sub).norm.congr
            (.of_forall fun s ↦ by simp [sub_mul]))
            (hdom_t.mono_set (Ioc_subset_Ioc_right (min_le_left t T)))
            measurableSet_Ioc fun s _ ↦ by rw [Real.norm_eq_abs]; exact hpt _ _
      _ ≤ ∫ s in Ioc 0 t, (ε⁻¹ * (Sm (ψ j) s ω - G s ω) ^ 2 + ε * (H s ω) ^ 2) ∂nnvolume :=
          setIntegral_mono_set hdom_t (.of_forall fun _ ↦ by positivity)
            (.of_forall fun _ hr ↦ Ioc_subset_Ioc_right (min_le_left t T) hr)
      _ = ε⁻¹ * itoQuadVar (Sm (ψ j) - G) t ω + ε * itoQuadVar H t ω := by
          change ∫ s in Ioc 0 t, (ε⁻¹ * (Sm (ψ j) - G) s ω ^ 2 + ε * H s ω ^ 2) ∂nnvolume = _
          rw [integral_add ((hDiffSq j t).const_mul ε⁻¹) ((hHsq t).const_mul ε),
            integral_const_mul, integral_const_mul, itoQuadVar_apply, itoQuadVar_apply]
      _ < δ / 2 + δ / 2 := by
          refine add_lt_add ?_ hε_bound
          rw [inv_mul_eq_div, div_lt_iff₀ hε, mul_comm (δ / 2) ε]
          exact hq_lt
      _ = δ := add_halves δ
  exact tendsto_nhds_unique hQt ((hPt.sub hD_tend).congr fun j ↦ (hsg_eq j).symm)

/-- **1D Girsanov drift-shift formula for `localItoIntegral`**: whenever `W` is `(ℱ, P)`-Brownian
with `P`-a.s. continuous paths, `H` is locally Brownian-integrable under `P`, `Q ≪ P` is a
probability measure making `W^H := girsanovDrift W H T` an `(ℱ, Q)`-pre-Brownian motion, and
`K ∈ LocallyBrownianIntegrable ℱ P`, then for every `t : ℝ≥0`,
`hWH.localItoIntegral K t =ᵐ[Q] fun ω ↦ hW.localItoIntegral K t ω -
  ∫ s in Ioc 0 (min t T), K s ω * H s ω ∂nnvolume`. -/
theorem localItoIntegral_girsanovDrift_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P Q : Measure Ω} [IsProbabilityMeasure Q] {ℱ : Filtration ℝ≥0 mΩ}
    {W H K : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : LocallyBrownianIntegrable ℱ P H)
    {T : ℝ≥0} (hQP : Q ≪ P)
    (hWH : IsFilteredPreBrownianReal ℱ (girsanovDrift W H T) Q)
    (hK : LocallyBrownianIntegrable ℱ P K) (t : ℝ≥0) :
    hWH.localItoIntegral K t =ᵐ[Q]
      fun ω ↦ hW.localItoIntegral K t ω - ∫ s in Ioc 0 (min t T), K s ω * H s ω ∂nnvolume := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hc_Q : ∀ᵐ ω ∂Q, Continuous (fun t ↦ girsanovDrift W H T t ω) :=
    hQP (ae_continuous_girsanovDrift hc hH T)
  have hK_Q : LocallyBrownianIntegrable ℱ Q K := hK.mono_ac hQP
  obtain ⟨τ, hτ_loc, _, _, hτ_qv⟩ := exists_isLocalizingSequence_itoQuadVar_le hK
  let Kn (n : ℕ) (s : ℝ≥0) (ω : Ω) : ℝ := if (s : WithTop ℝ≥0) ≤ τ n ω then K s ω else 0
  have hKn_P (n : ℕ) : BrownianIntegrable ℱ P (Kn n) :=
    (brownianIntegrable_and_clamp_tendsto_of_itoQuadVar_le (hK.ite_le (hτ_loc.isStoppingTime n))
      fun u ↦ (hτ_qv n).mono fun ω hω ↦ hω u).1
  have hKn_Q (n : ℕ) : BrownianIntegrable ℱ Q (Kn n) :=
    (brownianIntegrable_and_clamp_tendsto_of_itoQuadVar_le (hK_Q.ite_le (hτ_loc.isStoppingTime n))
      fun u ↦ hQP ((hτ_qv n).mono fun ω hω ↦ hω u)).1
  filter_upwards [hQP hτ_loc.tendsto_top,
    ae_all_iff.mpr fun n ↦ hQP ((hW.stoppedProcess_localItoIntegral_eq_itoIntegral_indist hc hK
      (hτ_loc.isStoppingTime n) (hKn_P n)).ae_eq_eval t),
    ae_all_iff.mpr fun n ↦ (hWH.stoppedProcess_localItoIntegral_eq_itoIntegral_indist hc_Q hK_Q
      (hτ_loc.isStoppingTime n) (hKn_Q n)).ae_eq_eval t,
    ae_all_iff.mpr fun n ↦ itoIntegral_girsanovDrift_ae_eq_of_brownianIntegrable hW hc hH hQP hWH
      (hKn_P n) (hKn_Q n) t] with ω htop hP_stop hQ_stop h_bi
  obtain ⟨n, hn⟩ := (htop.eventually (eventually_gt_nhds (WithTop.coe_lt_top t))).exists
  have hQ_eq := hQ_stop n
  have hP_eq := hP_stop n
  rw [stoppedProcess_eq_of_le hn.le] at hQ_eq hP_eq
  have hD_eq : ∫ s in Ioc 0 (min t T), Kn n s ω * H s ω ∂nnvolume =
      ∫ s in Ioc 0 (min t T), K s ω * H s ω ∂nnvolume := by
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hs_le : (s : WithTop ℝ≥0) ≤ τ n ω :=
      (WithTop.coe_le_coe.mpr (hs.2.trans (min_le_left t T))).trans hn.le
    dsimp only [Kn]; rw [ite_eq_left hs_le]
  rw [hQ_eq, h_bi n, ← hP_eq, hD_eq]

/-- **1D Girsanov drift-shift formula (`Q`-indistinguishable version)** for `localItoIntegral`. -/
theorem localItoIntegral_girsanovDrift_indist {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P Q : Measure Ω} [IsProbabilityMeasure Q] {ℱ : Filtration ℝ≥0 mΩ}
    {W H K : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : LocallyBrownianIntegrable ℱ P H)
    {T : ℝ≥0} (hQP : Q ≪ P)
    (hWH : IsFilteredPreBrownianReal ℱ (girsanovDrift W H T) Q)
    (hK : LocallyBrownianIntegrable ℱ P K) :
    hWH.localItoIntegral K ≡ᵐ[Q]
      fun t ω ↦ hW.localItoIntegral K t ω - ∫ s in Ioc 0 (min t T), K s ω * H s ω ∂nnvolume := by
  have hc_Q : ∀ᵐ ω ∂Q, Continuous (fun t ↦ girsanovDrift W H T t ω) :=
    hQP (ae_continuous_girsanovDrift hc hH T)
  have hK_Q : LocallyBrownianIntegrable ℱ Q K := hK.mono_ac hQP
  have hH_Q : LocallyBrownianIntegrable ℱ Q H := hH.mono_ac hQP
  refine (indist_iff_forall_ae_eq (hWH.ae_continuous_localItoIntegral hc_Q hK_Q) ?_).mpr
    (localItoIntegral_girsanovDrift_ae_eq hW hc hH hQP hWH hK)
  filter_upwards [hQP (hW.ae_continuous_localItoIntegral hc hK),
    ae_continuous_itoCovariation hK_Q hH_Q] with ω hLω hCovω
  have hIeq (t : ℝ≥0) : ∫ s in Ioc 0 (min t T), K s ω * H s ω ∂nnvolume =
      itoCovariation K H (min t T) ω := by simp [itoCovariation_apply]
  change Continuous (fun t ↦ hW.localItoIntegral K t ω -
    ∫ s in Ioc 0 (min t T), K s ω * H s ω ∂nnvolume)
  simp_rw [hIeq]
  exact hLω.sub (hCovω.comp (continuous_id.min continuous_const))

/-- **Multidimensional Girsanov drift-shift formula for `multiLocalItoIntegral`**: whenever `B` is
an `(ℱ, P)`-filtered independent pre-Brownian motion with `P`-a.s. continuous coordinates, `H` is
coordinatewise locally Brownian-integrable under `P`, `Q ≪ P` is a probability measure making
`B^H := fun i ↦ girsanovDrift (B i) (H i) T` an `(ℱ, Q)`-filtered independent pre-Brownian motion,
and `K` is coordinatewise locally Brownian-integrable under `P`, then for every `t : ℝ≥0`,
`multiLocalItoIntegral hBH K t =ᵐ[Q] fun ω ↦ multiLocalItoIntegral hB K t ω -
  ∑ i : ι, ∫ s in Ioc 0 (min t T), K i s ω * H i s ω ∂nnvolume`. -/
theorem multiLocalItoIntegral_girsanovDrift_ae_eq {ι Ω : Type*} [Fintype ι]
    {mΩ : MeasurableSpace Ω} {P Q : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B H K : ι → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hH : ∀ i, LocallyBrownianIntegrable ℱ P (H i)) {T : ℝ≥0} (hQP : Q ≪ P)
    (hBH : IsFilteredIndepPreBrownian ℱ (fun i ↦ girsanovDrift (B i) (H i) T) Q)
    (hK : ∀ i, LocallyBrownianIntegrable ℱ P (K i)) (t : ℝ≥0) :
    multiLocalItoIntegral hBH K t =ᵐ[Q] fun ω ↦ multiLocalItoIntegral hB K t ω -
      ∑ i : ι, ∫ s in Ioc 0 (min t T), K i s ω * H i s ω ∂nnvolume := by
  have := hBH.isProbabilityMeasure
  filter_upwards [ae_all_iff.mpr fun i ↦ localItoIntegral_girsanovDrift_ae_eq
      (hB.coord_isFilteredPreBrownianReal i) (hc i) (hH i) hQP
      (hBH.coord_isFilteredPreBrownianReal i) (hK i) t] with ω hω
  simp only [multiLocalItoIntegral_apply, hω, Finset.sum_sub_distrib]

/-- **Multidimensional Girsanov drift-shift formula (`Q`-indistinguishable version)** for
`multiLocalItoIntegral`. -/
theorem multiLocalItoIntegral_girsanovDrift_indist {ι Ω : Type*} [Fintype ι]
    {mΩ : MeasurableSpace Ω} {P Q : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B H K : ι → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hH : ∀ i, LocallyBrownianIntegrable ℱ P (H i)) {T : ℝ≥0} (hQP : Q ≪ P)
    (hBH : IsFilteredIndepPreBrownian ℱ (fun i ↦ girsanovDrift (B i) (H i) T) Q)
    (hK : ∀ i, LocallyBrownianIntegrable ℱ P (K i)) :
    multiLocalItoIntegral hBH K ≡ᵐ[Q] fun t ω ↦ multiLocalItoIntegral hB K t ω -
      ∑ i : ι, ∫ s in Ioc 0 (min t T), K i s ω * H i s ω ∂nnvolume := by
  have := hBH.isProbabilityMeasure
  filter_upwards [ae_all_iff.mpr fun i ↦ localItoIntegral_girsanovDrift_indist
      (hB.coord_isFilteredPreBrownianReal i) (hc i) (hH i) hQP
      (hBH.coord_isFilteredPreBrownianReal i) (hK i)] with ω hω t
  simp only [multiLocalItoIntegral_apply]
  rw [Finset.sum_congr rfl fun i _ ↦ hω i t, Finset.sum_sub_distrib]

end ProbabilityTheory

/-! ### Domain-authentic `[Nontrivial]` unbounded-Novikov Girsanov witness -/

namespace ProbabilityTheory

private lemma integrable_exp_quarter_sq_gaussianReal :
    Integrable (fun x : ℝ ↦ Real.exp ((1 / 4) * x ^ 2)) (gaussianReal 0 1) := by
  have hpdf : Integrable (fun x : ℝ ↦ Real.exp ((1 / 4) * x ^ 2) * gaussianPDFReal 0 1 x)
      volume := by
    refine ((integrable_inv_one_add_sq.comp_mul_left' (show (1 / 2 : ℝ) ≠ 0 by norm_num))
      |>.const_mul ((Real.sqrt (2 * Real.pi))⁻¹)).mono' ?_ (.of_forall fun x ↦ ?_)
    · exact ((Real.continuous_exp.comp
          (continuous_const.mul (continuous_pow 2))).aestronglyMeasurable
        |>.mul (measurable_gaussianPDFReal 0 1).aestronglyMeasurable)
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le
        (gaussianPDFReal_nonneg _ _ _))]
      rw [gaussianPDFReal_def]
      simp only [NNReal.coe_one, sub_zero, mul_one]
      have hle : Real.exp ((1 / 4) * x ^ 2) * Real.exp (-x ^ 2 / 2) ≤
          (1 + ((1 / 2 : ℝ) * x) ^ 2)⁻¹ := by
        rw [← Real.exp_add, show (1 / 4) * x ^ 2 + -x ^ 2 / 2 =
          -(((1 / 2 : ℝ) * x) ^ 2) by ring, Real.exp_neg]
        exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (((1 / 2 : ℝ) * x) ^ 2)])
      calc Real.exp ((1 / 4) * x ^ 2) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2))
          = (Real.sqrt (2 * Real.pi))⁻¹ *
              (Real.exp ((1 / 4) * x ^ 2) * Real.exp (-x ^ 2 / 2)) := by ring
        _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (1 + ((1 / 2 : ℝ) * x) ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_left hle (by positivity)
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integrable_withDensity_iff (measurable_gaussianPDF 0 1) (.of_forall fun _ ↦ gaussianPDF_lt_top)]
  refine hpdf.congr (.of_forall fun x ↦ ?_)
  simp only [gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 x)]

/-- **Domain-authentic `[Nontrivial]` unbounded-Novikov witness**: on the canonical `2`-dimensional
glued Wiener space `Ω := Fin 2 → ℕ → C(unitInterval, ℝ)` with `P := piGluedWienerMeasure (Fin 2)`
and `B := piGluedWienerProcess (Fin 2)`, there exist:
1. an unbounded locally Brownian-integrable predictable drift `H` on `[0, 2]` satisfying
   multidimensional Novikov's criterion `Integrable (exp ((1 / 2) * multiItoQuadVar H 2)) P`,
   whose tilted measure `Q := girsanovMeasure P (indepStochasticExp hB H) 2` makes
   `W^H i := girsanovDrift (B i) (H i) 2` an `IsFilteredIndepPreBrownian` and `IsIndepBrownian`,
   while `W^H 0` is not `P`-pre-Brownian and `B 0` is not `Q`-pre-Brownian; and
2. an adapted `BrownianIntegrable` integrand `H_bad` violating Novikov's exponential integrability
   at horizon `2`. -/
theorem exists_indepNovikov_girsanov_witness :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (mΩ : MeasurableSpace Ω) (P : Measure Ω)
      (ℱ : Filtration ℝ≥0 mΩ) (B : Fin 2 → ℝ≥0 → Ω → ℝ)
      (hB : IsFilteredIndepPreBrownian ℱ B P)
      (H H_bad : Fin 2 → ℝ≥0 → Ω → ℝ),
      (∀ i, LocallyBrownianIntegrable ℱ P (H i)) ∧
      (∀ K : ℝ, ∃ i, ∃ s ∈ Ioc 0 (2 : ℝ≥0), ∃ ω, K < |H i s ω|) ∧
      Integrable (fun ω ↦ Real.exp ((1 / 2) * multiItoQuadVar H 2 ω)) P ∧
      ∫ ω, indepStochasticExp hB H 2 ω ∂P = 1 ∧
      Martingale (fun t ↦ indepStochasticExp hB H (min t 2)) ℱ P ∧
      (let Q := girsanovMeasure P (indepStochasticExp hB H) 2;
        IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
        IsFilteredIndepPreBrownian ℱ (fun i ↦ girsanovDrift (B i) (H i) 2) Q ∧
        IsIndepBrownian (fun i ↦ girsanovDrift (B i) (H i) 2) Q ∧
        ¬ IsPreBrownianReal (girsanovDrift (B 0) (H 0) 2) P ∧
        ¬ IsPreBrownianReal (B 0) Q) ∧
      (∀ i, BrownianIntegrable ℱ P (H_bad i)) ∧
      ¬ Integrable (fun ω ↦ Real.exp ((1 / 2) * multiItoQuadVar H_bad 2 ω)) P := by
  let Ω := Fin 2 → ℕ → C(unitInterval, ℝ)
  have hnt : Nontrivial Ω := inferInstance
  let P : Measure Ω := piGluedWienerMeasure (Fin 2)
  let B : Fin 2 → ℝ≥0 → Ω → ℝ := piGluedWienerProcess (Fin 2)
  let ℱ := Filtration.natural (fun t ω (i : Fin 2) ↦ B i t ω) fun t ↦
    (Measurable.of_eval fun i ↦
      (measurable_gluedWienerProcess t).comp (measurable_pi_apply i)).stronglyMeasurable
  have hB : IsFilteredIndepPreBrownian ℱ B P :=
    isFilteredIndepPreBrownian_piGluedWienerProcess (Fin 2)
  have hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω) :=
    (isIndepBrownian_piGluedWienerProcess (Fin 2)).ae_continuous
  have := hB.isProbabilityMeasure
  let τ₀ : ℕ → ℝ≥0 := fun j ↦ if j = 0 then 1 else 2
  have hτ₀ : MonotoneOn τ₀ (Set.Iic 1) := by
    intro a ha b hb hab
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with rfl | rfl <;>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl <;> simp_all [τ₀]
  let aGood (i : Fin 2) (_ : ℕ) (ω : Ω) : ℝ :=
    if i = 0 then (1 / 2 : ℝ) * B 0 1 ω + 1 else -(1 / 2 : ℝ) * B 1 1 ω - 1
  let H (i : Fin 2) : ℝ≥0 → Ω → ℝ := simpleHolding τ₀ 1 (aGood i)
  have haGood_sm (i : Fin 2) (j : ℕ) (hj : j < 1) :
      StronglyMeasurable[ℱ (τ₀ j)] (aGood i j) := by
    obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
    change StronglyMeasurable[ℱ 1] (fun ω ↦ if i = 0 then (1 / 2 : ℝ) * B 0 1 ω + 1 else
      -(1 / 2 : ℝ) * B 1 1 ω - 1)
    by_cases hi : i = 0
    · simp only [hi, ↓reduceIte]
      exact ((Measurable.stronglyMeasurable ((hB.coord_isFilteredPreBrownianReal 0).adapted 1))
        |>.const_mul _).add stronglyMeasurable_const
    · simp only [hi, ↓reduceIte]
      exact ((Measurable.stronglyMeasurable ((hB.coord_isFilteredPreBrownianReal 1).adapted 1))
        |>.const_mul _).sub stronglyMeasurable_const
  have haGood_L2 (i : Fin 2) (j : ℕ) (hj : j < 1) : MemLp (aGood i j) 2 P := by
    obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
    have hmem (k : Fin 2) : MemLp (B k 1) 2 P :=
      ((hB.coord_isFilteredPreBrownianReal k).hasLaw_eval 1).memLp (memLp_id_gaussianReal 2)
    by_cases hi : i = 0
    · simp only [aGood, hi, ↓reduceIte]
      change MemLp ((fun ω ↦ (1 / 2 : ℝ) * B 0 1 ω) + fun _ ↦ (1 : ℝ)) 2 P
      exact ((hmem 0).const_mul (1 / 2 : ℝ)).add (memLp_const 1)
    · simp only [aGood, hi, ↓reduceIte]
      change MemLp ((fun ω ↦ -(1 / 2 : ℝ) * B 1 1 ω) - fun _ ↦ (1 : ℝ)) 2 P
      exact ((hmem 1).const_mul (-(1 / 2 : ℝ))).sub (memLp_const 1)
  have hH_bi (i : Fin 2) : BrownianIntegrable ℱ P (H i) :=
    brownianIntegrable_simpleHolding (haGood_sm i) (haGood_L2 i)
  have hH_loc (i : Fin 2) : LocallyBrownianIntegrable ℱ P (H i) :=
    (hH_bi i).locallyBrownianIntegrable
  have hH_unbdd : ∀ K : ℝ, ∃ i, ∃ s ∈ Ioc 0 (2 : ℝ≥0), ∃ ω, K < |H i s ω| := by
    intro K
    let f : C(unitInterval, ℝ) := ⟨fun u ↦ (2 * (|K| + 2)) * (u : ℝ), by fun_prop⟩
    let ω₀ : Ω := fun _ _ ↦ f
    have hB1 : B 0 1 ω₀ = 2 * (|K| + 2) := by
      rw [show B 0 1 ω₀ = gluedWienerProcess 1 (ω₀ 0) from rfl,
        show (1 : ℝ≥0) = ((1 : ℕ) : ℝ≥0) from Nat.cast_one.symm, gluedWienerProcess_natCast 1]
      simp [ω₀, f]
    have h32 : (3 / 2 : ℝ≥0) ∈ Ioc (τ₀ 0) (τ₀ 1) :=
      ⟨by dsimp [τ₀]; exact_mod_cast (by norm_num : (1 : ℝ) < 3 / 2),
       by dsimp [τ₀]; exact_mod_cast (by norm_num : (3 / 2 : ℝ) ≤ 2)⟩
    refine ⟨0, 3 / 2, ⟨by exact_mod_cast (by norm_num : (0 : ℝ) < 3 / 2),
      by exact_mod_cast (by norm_num : (3 / 2 : ℝ) ≤ 2)⟩, ω₀, ?_⟩
    change K < |simpleHolding τ₀ 1 (aGood 0) (3 / 2) ω₀|
    rw [simpleHolding_of_mem_Ioc hτ₀ zero_lt_one h32 ω₀]
    dsimp only [aGood]; rw [ite_eq_left rfl, hB1]
    have hpos : 0 ≤ |K| + 3 := by positivity
    rw [show (1 / 2 : ℝ) * (2 * (|K| + 2)) + 1 = |K| + 3 by ring, abs_of_nonneg hpos]
    linarith [le_abs_self K]
  have hH_qv (i : Fin 2) (ω : Ω) : itoQuadVar (H i) 2 ω = (aGood i 0 ω) ^ 2 := by
    rw [itoQuadVar_apply, nnvolume_def, setIntegral_sq_simpleHolding hτ₀]
    simp [τ₀]; norm_num
  have hNov : Integrable (fun ω ↦ Real.exp ((1 / 2) * multiItoQuadVar H 2 ω)) P := by
    have hB_law (i : Fin 2) : HasLaw (B i 1) (gaussianReal 0 1) P := by
      simpa using (hB.coord_isFilteredPreBrownianReal i).hasLaw_eval 1
    have hind01 : IndepFun (B 0 1) (B 1 1) P :=
      ((isIndepPreBrownian_piGluedWienerProcess (Fin 2)).iIndepFun_eval 1).indepFun
        (by decide : (0 : Fin 2) ≠ 1)
    have hfac_int (i : Fin 2) :
        Integrable (fun ω ↦ Real.exp ((1 / 4) * (B i 1 ω) ^ 2)) P :=
      (integrable_map_measure
        (Real.continuous_exp.comp
          (continuous_const.mul (continuous_pow 2))).aestronglyMeasurable
        (hB_law i).aemeasurable).mp
        ((hB_law i).map_eq ▸ integrable_exp_quarter_sq_gaussianReal)
    have hind_exp : IndepFun (fun ω ↦ Real.exp ((1 / 4) * (B 0 1 ω) ^ 2))
        (fun ω ↦ Real.exp ((1 / 4) * (B 1 1 ω) ^ 2)) P :=
      hind01.comp (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))).measurable
        (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))).measurable
    have hdom : Integrable (fun ω ↦ Real.exp 2 *
        (Real.exp ((1 / 4) * (B 0 1 ω) ^ 2) * Real.exp ((1 / 4) * (B 1 1 ω) ^ 2))) P :=
      (hind_exp.integrable_mul (hfac_int 0) (hfac_int 1)).const_mul (Real.exp 2)
    have haesm : AEStronglyMeasurable (fun ω ↦ Real.exp ((1 / 2) * multiItoQuadVar H 2 ω)) P :=
      (Real.continuous_exp.comp_stronglyMeasurable ((((isStronglyPredictable_multiItoQuadVar
        fun i ↦ (hH_loc i).isStronglyPredictable).stronglyAdapted 2).mono
          (ℱ.le 2)).const_mul _)).aestronglyMeasurable
    refine hdom.mono' haesm (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le, multiItoQuadVar_apply,
      Fin.sum_univ_two, hH_qv 0 ω, hH_qv 1 ω]
    have h1 : (1 / 2 : ℝ) * (aGood 0 0 ω ^ 2 + aGood 1 0 ω ^ 2) ≤
        2 + (1 / 4) * (B 0 1 ω) ^ 2 + (1 / 4) * (B 1 1 ω) ^ 2 := by
      dsimp only [aGood]
      simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
      nlinarith [sq_nonneg ((1 / 2 : ℝ) * B 0 1 ω - 1), sq_nonneg ((1 / 2 : ℝ) * B 1 1 ω - 1)]
    calc Real.exp ((1 / 2) * (aGood 0 0 ω ^ 2 + aGood 1 0 ω ^ 2))
        ≤ Real.exp (2 + (1 / 4) * (B 0 1 ω) ^ 2 + (1 / 4) * (B 1 1 ω) ^ 2) :=
          Real.exp_le_exp.mpr h1
      _ = Real.exp 2 * (Real.exp ((1 / 4) * (B 0 1 ω) ^ 2) *
            Real.exp ((1 / 4) * (B 1 1 ω) ^ 2)) := by rw [Real.exp_add, Real.exp_add, mul_assoc]
  have hZ1 := hB.integral_indepStochasticExp_eq_one_of_novikov hc hH_loc hNov
  have hZmart := hB.martingale_indepStochasticExp_min_of_novikov hc hH_loc hNov
  have ⟨hQ_prob, hQP, hPQ, hW_Q⟩ :=
    hB.isFilteredIndepPreBrownian_girsanovDrift_of_novikov hc hH_loc hNov
  have hW_indepQ := hB.isIndepBrownian_girsanovDrift_of_novikov hc hH_loc hNov
  let Q := girsanovMeasure P (indepStochasticExp hB H) 2
  have hdrift0_eval (ω : Ω) :
      ∫ s in Ioc 0 (2 : ℝ≥0), H 0 s ω ∂nnvolume = (1 / 2 : ℝ) * B 0 1 ω + 1 := by
    have hmem : ∀ s ∈ Ioc (1 : ℝ≥0) (2 : ℝ≥0), H 0 s ω = aGood 0 0 ω := fun s hs ↦
      simpleHolding_of_mem_Ioc hτ₀ zero_lt_one hs ω
    have hzero : ∀ s ∈ Ioc 0 (1 : ℝ≥0), H 0 s ω = 0 := fun s hs ↦ by
      dsimp only [H]; rw [simpleHolding_def, Finset.sum_range_one]
      exact indicator_of_notMem (fun (h : s ∈ Ioc (τ₀ 0) (τ₀ 1)) ↦
        not_lt_of_ge hs.2 (by simpa [τ₀] using h.1)) _
    have hint : IntegrableOn (fun s ↦ H 0 s ω) (Ioc 0 2) nnvolume :=
      IntegrableOn.of_bound (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top)
        (((hH_bi 0).isStronglyPredictable.mono ℱ.predictable_le_prod).measurable.comp
          (measurable_id.prodMk measurable_const)).aestronglyMeasurable |aGood 0 0 ω|
        (.of_forall fun s ↦ by
          by_cases hs : s ∈ Ioc (1 : ℝ≥0) 2
          · rw [Real.norm_eq_abs, hmem s hs]
          · dsimp only [H]; rw [simpleHolding_def, Finset.sum_range_one,
              indicator_of_notMem (by simpa [τ₀] using hs), Real.norm_eq_abs, abs_zero]
            exact abs_nonneg _)
    rw [← Ioc_union_Ioc_eq_Ioc (show (0 : ℝ≥0) ≤ 1 by norm_num) (show (1 : ℝ≥0) ≤ 2 by norm_num),
      setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hint.mono_set (Ioc_subset_Ioc_right (by norm_num)))
        (hint.mono_set (Ioc_subset_Ioc_left (by norm_num))),
      setIntegral_eq_zero_of_forall_eq_zero hzero, zero_add,
      setIntegral_congr_fun measurableSet_Ioc hmem, setIntegral_const, smul_eq_mul,
      Measure.real_def, nnvolume_Ioc, ENNReal.coe_toReal]
    norm_num [aGood]
  have hnot_WH_P : ¬ IsPreBrownianReal (girsanovDrift (B 0) (H 0) 2) P := by
    intro hPB
    have h0_int : ∫ ω, B 0 2 ω ∂P = 0 :=
      (hB.coord_isFilteredPreBrownianReal 0).hasLaw_eval 2 |>.integral_eq.trans (by simp)
    have h1_int : ∫ ω, B 0 1 ω ∂P = 0 :=
      (hB.coord_isFilteredPreBrownianReal 0).hasLaw_eval 1 |>.integral_eq.trans (by simp)
    have hW_int : ∫ ω, girsanovDrift (B 0) (H 0) 2 2 ω ∂P = 0 :=
      (hPB.hasLaw_eval 2).integral_eq.trans (by simp)
    have heq : ∫ ω, girsanovDrift (B 0) (H 0) 2 2 ω ∂P = -1 := by
      have hb2 : Integrable (B 0 2) P := (hB.coord_isFilteredPreBrownianReal 0).integrable_eval 2
      have hb1 : Integrable (B 0 1) P := (hB.coord_isFilteredPreBrownianReal 0).integrable_eval 1
      have hint1 : Integrable (fun ω ↦ (1 / 2 : ℝ) * B 0 1 ω + (1 : ℝ)) P :=
        (hb1.const_mul (1 / 2 : ℝ)).add (integrable_const (1 : ℝ))
      calc ∫ ω, girsanovDrift (B 0) (H 0) 2 2 ω ∂P
          = ∫ ω, (B 0 2 ω - ((1 / 2 : ℝ) * B 0 1 ω + (1 : ℝ))) ∂P := by
            simp_rw [girsanovDrift_apply, min_self, hdrift0_eval]
        _ = ∫ ω, B 0 2 ω ∂P - ∫ ω, ((1 / 2 : ℝ) * B 0 1 ω + (1 : ℝ)) ∂P :=
            integral_sub hb2 hint1
        _ = 0 - ((∫ ω, (1 / 2 : ℝ) * B 0 1 ω ∂P) + ∫ _ : Ω, (1 : ℝ) ∂P) := by
            rw [h0_int, integral_add (hb1.const_mul (1 / 2 : ℝ)) (integrable_const (1 : ℝ))]
        _ = -1 := by rw [integral_const_mul, h1_int, integral_const, probReal_univ]; norm_num
    linarith
  have hnot_B_Q : ¬ IsPreBrownianReal (B 0) Q := by
    intro hBQ
    have hdrift1 (ω : Ω) : girsanovDrift (B 0) (H 0) 2 1 ω = B 0 1 ω := by
      have hzero : ∀ s ∈ Ioc 0 (1 : ℝ≥0), H 0 s ω = 0 := fun s hs ↦ by
        dsimp only [H]; rw [simpleHolding_def, Finset.sum_range_one]
        exact indicator_of_notMem (fun (h : s ∈ Ioc (τ₀ 0) (τ₀ 1)) ↦
          not_lt_of_ge hs.2 (by simpa [τ₀] using h.1)) _
      rw [girsanovDrift_apply, min_eq_left (by norm_num : (1 : ℝ≥0) ≤ 2),
        setIntegral_eq_zero_of_forall_eq_zero hzero, sub_zero]
    have hB2_Q : ∫ ω, B 0 2 ω ∂Q = 0 := (hBQ.hasLaw_eval 2).integral_eq.trans (by simp)
    have hB1_Q : ∫ ω, B 0 1 ω ∂Q = 0 := (hBQ.hasLaw_eval 1).integral_eq.trans (by simp)
    have hW2_Q : ∫ ω, girsanovDrift (B 0) (H 0) 2 2 ω ∂Q = 0 :=
      (hW_Q.coord_isFilteredPreBrownianReal 0).hasLaw_eval 2 |>.integral_eq.trans (by simp)
    have hb2_intQ : Integrable (B 0 2) Q := hBQ.integrable_eval 2
    have hW2_intQ : Integrable (girsanovDrift (B 0) (H 0) 2 2) Q :=
      (hW_Q.coord_isFilteredPreBrownianReal 0).integrable_eval 2
    have hb1_intQ : Integrable (B 0 1) Q := hBQ.integrable_eval 1
    have heq : ∫ ω, B 0 2 ω ∂Q = 1 := by
      have hrew (ω : Ω) :
          B 0 2 ω = girsanovDrift (B 0) (H 0) 2 2 ω + ((1 / 2 : ℝ) * B 0 1 ω + (1 : ℝ)) := by
        rw [girsanovDrift_apply, min_self, hdrift0_eval]; ring
      have hint1Q : Integrable (fun ω ↦ (1 / 2 : ℝ) * B 0 1 ω + (1 : ℝ)) Q :=
        (hb1_intQ.const_mul (1 / 2 : ℝ)).add (integrable_const (1 : ℝ))
      calc ∫ ω, B 0 2 ω ∂Q
          = ∫ ω, (girsanovDrift (B 0) (H 0) 2 2 ω +
              ((1 / 2 : ℝ) * B 0 1 ω + (1 : ℝ))) ∂Q := integral_congr_ae (.of_forall hrew)
        _ = ∫ ω, girsanovDrift (B 0) (H 0) 2 2 ω ∂Q +
              ∫ ω, ((1 / 2 : ℝ) * B 0 1 ω + (1 : ℝ)) ∂Q :=
            integral_add hW2_intQ hint1Q
        _ = 0 + ((∫ ω, (1 / 2 : ℝ) * B 0 1 ω ∂Q) + ∫ _ : Ω, (1 : ℝ) ∂Q) := by
            rw [hW2_Q, integral_add (hb1_intQ.const_mul (1 / 2 : ℝ)) (integrable_const (1 : ℝ))]
        _ = 1 := by rw [integral_const_mul, hB1_Q, integral_const, probReal_univ]; norm_num
    linarith
  let aBad (i : Fin 2) (_ : ℕ) (ω : Ω) : ℝ := if i = 0 then B 0 1 ω else 0
  let H_bad (i : Fin 2) : ℝ≥0 → Ω → ℝ := simpleHolding τ₀ 1 (aBad i)
  have haBad_sm (i : Fin 2) (j : ℕ) (hj : j < 1) : StronglyMeasurable[ℱ (τ₀ j)] (aBad i j) := by
    obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
    change StronglyMeasurable[ℱ 1] (fun ω ↦ if i = 0 then B 0 1 ω else 0)
    by_cases hi : i = 0
    · simp only [hi, ↓reduceIte]
      exact Measurable.stronglyMeasurable ((hB.coord_isFilteredPreBrownianReal 0).adapted 1)
    · simp only [hi, ↓reduceIte]; exact stronglyMeasurable_const
  have haBad_L2 (i : Fin 2) (j : ℕ) (hj : j < 1) : MemLp (aBad i j) 2 P := by
    obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
    by_cases hi : i = 0
    · simp only [aBad, hi, ↓reduceIte]
      exact ((hB.coord_isFilteredPreBrownianReal 0).hasLaw_eval 1).memLp (memLp_id_gaussianReal 2)
    · simp [aBad, hi]
  have hHbad_bi (i : Fin 2) : BrownianIntegrable ℱ P (H_bad i) :=
    brownianIntegrable_simpleHolding (haBad_sm i) (haBad_L2 i)
  have hnot_nov : ¬ Integrable (fun ω ↦ Real.exp ((1 / 2) * multiItoQuadVar H_bad 2 ω)) P := by
    intro hint
    have hqv_bad (ω : Ω) : multiItoQuadVar H_bad 2 ω = (B 0 1 ω) ^ 2 := by
      rw [multiItoQuadVar_apply, Fin.sum_univ_two, itoQuadVar_apply, itoQuadVar_apply,
        nnvolume_def, setIntegral_sq_simpleHolding hτ₀, setIntegral_sq_simpleHolding hτ₀]
      simp [τ₀, aBad]; norm_num
    have hint_g : Integrable (fun x : ℝ ↦ Real.exp ((1 / 2) * x ^ 2)) (gaussianReal 0 1) := by
      have hlaw : HasLaw (B 0 1) (gaussianReal 0 1) P := by
        simpa using (hB.coord_isFilteredPreBrownianReal 0).hasLaw_eval 1
      have hint' : Integrable ((fun x : ℝ ↦ Real.exp ((1 / 2) * x ^ 2)) ∘ B 0 1) P :=
        hint.congr (.of_forall fun ω ↦ by dsimp only [Function.comp_def]; rw [hqv_bad])
      rw [← hlaw.map_eq]
      exact (integrable_map_measure
        (Real.continuous_exp.comp
          (continuous_const.mul (continuous_pow 2))).aestronglyMeasurable
        hlaw.aemeasurable).mpr hint'
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero] at hint_g
    have hint_vol : Integrable (fun _ : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹) volume := by
      refine ((integrable_withDensity_iff (measurable_gaussianPDF 0 1)
        (.of_forall fun _ ↦ gaussianPDF_lt_top)).mp hint_g).congr (.of_forall fun x ↦ ?_)
      simp only [gaussianPDF_def, gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
      rw [ENNReal.toReal_ofReal (by positivity), mul_comm, mul_assoc, ← Real.exp_add,
        show -x ^ 2 / (2 : ℝ) + 1 / 2 * x ^ 2 = 0 by ring, Real.exp_zero, mul_one]
    rcases (integrable_const_iff (μ := (volume : Measure ℝ))).mp hint_vol with hc0 | hvol
    · exact (inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne') hc0
    · exact lt_irrefl ∞ (Real.volume_univ ▸ hvol.measure_univ_lt_top)
  exact ⟨Ω, hnt, inferInstance, P, ℱ, B, hB, H, H_bad, hH_loc, hH_unbdd, hNov, hZ1, hZmart,
    ⟨hQ_prob, hQP, hPQ, hW_Q, hW_indepQ, hnot_WH_P, hnot_B_Q⟩, hHbad_bi, hnot_nov⟩

end ProbabilityTheory
