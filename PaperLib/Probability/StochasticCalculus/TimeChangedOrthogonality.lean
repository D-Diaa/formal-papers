module

public import PaperLib.Probability.StochasticCalculus.TimeChangedMeasure
public import PaperLib.Probability.StochasticCalculus.TimeChangedMoments

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Orthogonal Increments of Time-Changed Lévy Martingale Random Measures

Establishes martingale-difference and orthogonal-increment identities for a time-changed Lévy
martingale random measure `μ` on space-time rectangles `(s, t] × ℝ` against bounded
`𝒢_s`-measurable test random variables:

1. `ProbabilityTheory.IsTimeChangedLevyMeasure.integral_mul_Ioc_eq_zero`:
   `𝔼[η · μ(Δ)] = 0` for `Δ ⊆ (s, t] × ℝ` and bounded `𝒢_s`-measurable `η`.
2. `ProbabilityTheory.IsTimeChangedLevyMeasure.integral_mul_disjoint_Ioc_eq_zero`:
   `𝔼[η · μ(Δ₁) · μ(Δ₂)] = 0` for disjoint `Δ₁, Δ₂ ⊆ (s, t] × ℝ` and bounded
   `𝒢_s`-measurable `η`.

## Main declarations

* `ProbabilityTheory.IsTimeChangedLevyMeasure.setIntegral_sup_eq_zero_of_cylinder`
* `ProbabilityTheory.IsTimeChangedLevyMeasure.integral_future_eq_of_cylinder`
* `ProbabilityTheory.IsTimeChangedLevyMeasure.integral_mul_Ioc_eq_zero`
* `ProbabilityTheory.IsTimeChangedLevyMeasure.integral_mul_disjoint_Ioc_eq_zero`
-/

@[expose] public section

noncomputable section

open Complex Filter Function MeasurableSpace MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal InnerProductSpace NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

namespace IsTimeChangedLevyMeasure

section MomentsAndOrthogonality

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {T : ℝ} {lamB lamH : ℝ → Ω → ℝ} {ν : Measure ℝ} [SigmaFinite ν]
  {μ : Set (ℝ × ℝ) → Ω → ℝ} (hμ : IsTimeChangedLevyMeasure P T lamB lamH ν μ)
  (hlamB : Measurable (Function.uncurry lamB)) (hlamH : Measurable (Function.uncurry lamH))

omit [SigmaFinite ν] in
private lemma integral_mul_eq_zero_of_setIntegral_eq_zero {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {X : Ω → ℝ} (hX : Integrable X P) {η : Ω → ℝ} (hη_meas : Measurable[m] η)
    (hη_bdd : ∃ C : ℝ, ∀ ω, |η ω| ≤ C)
    (hset : ∀ F : Set Ω, MeasurableSet[m] F → ∫ ω in F, X ω ∂P = 0) :
    ∫ ω, η ω * X ω ∂P = 0 := by
  rcases hη_bdd with ⟨C, hC⟩
  let M : ℕ := ⌈|C|⌉₊ + 1
  have hM_gt : ∀ ω, |η ω| < (M : ℝ) := fun ω ↦ by
    have h1 : |C| ≤ (⌈|C|⌉₊ : ℝ) := Nat.le_ceil |C|
    have h2 : (⌈|C|⌉₊ : ℝ) < (M : ℝ) := by dsimp [M]; push_cast; linarith
    exact lt_of_le_of_lt ((hC ω).trans (le_abs_self C)) (lt_of_le_of_lt h1 h2)
  have happrox (n : ℕ) : |∫ ω, η ω * X ω ∂P| ≤ (1 / ((n + 1 : ℕ) : ℝ)) * ∫ ω, ‖X ω‖ ∂P := by
    let N : ℕ := n + 1
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    let K : ℕ := 2 * M * N
    let a : Fin K → ℝ := fun j ↦ -(M : ℝ) + (j : ℝ) / (N : ℝ)
    let F : Fin K → Set Ω := fun j ↦ η ⁻¹' Ico (a j) (a j + 1 / (N : ℝ))
    have hF_meas : ∀ j, MeasurableSet[m] (F j) := fun j ↦ hη_meas measurableSet_Ico
    have hF_disj : Pairwise (Disjoint on F) := by
      intro i j hij
      change Disjoint (F i) (F j)
      rw [Set.disjoint_left]
      intro ω hωi hωj
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hi1 : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        have hle : a i + 1 / (N : ℝ) ≤ a j := by
          dsimp [a]
          have : ((i : ℝ) + 1) / (N : ℝ) ≤ (j : ℝ) / (N : ℝ) :=
            div_le_div_of_nonneg_right hi1 hN_pos.le
          rw [add_div] at this; linarith
        exact not_lt_of_ge (hle.trans hωj.1) hωi.2
      · have hj1 : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        have hle : a j + 1 / (N : ℝ) ≤ a i := by
          dsimp [a]
          have : ((j : ℝ) + 1) / (N : ℝ) ≤ (i : ℝ) / (N : ℝ) :=
            div_le_div_of_nonneg_right hj1 hN_pos.le
          rw [add_div] at this; linarith
        exact not_lt_of_ge (hle.trans hωi.1) hωj.2
    have hF_cover : ∀ ω, ∃! j : Fin K, ω ∈ F j := by
      intro ω
      have hlo : -(M : ℝ) < η ω := (abs_lt.mp (hM_gt ω)).1
      have hhi : η ω < (M : ℝ) := (abs_lt.mp (hM_gt ω)).2
      have hnonneg : 0 ≤ (η ω + (M : ℝ)) * (N : ℝ) := mul_nonneg (by linarith) hN_pos.le
      let idx : ℕ := ⌊(η ω + (M : ℝ)) * (N : ℝ)⌋₊
      have hidx_lt : idx < K := by
        rw [Nat.floor_lt hnonneg]
        dsimp [K]; push_cast
        have : η ω + (M : ℝ) < (2 : ℝ) * (M : ℝ) := by linarith
        nlinarith
      have hmem0 : ω ∈ F ⟨idx, hidx_lt⟩ := by
        refine ⟨?_, ?_⟩
        · dsimp [a]
          have hdiv : (idx : ℝ) / (N : ℝ) ≤ η ω + (M : ℝ) :=
            (div_le_iff₀ hN_pos).mpr (Nat.floor_le hnonneg)
          linarith
        · dsimp [a]
          have hdiv : η ω + (M : ℝ) < ((idx : ℝ) + 1) / (N : ℝ) :=
            (lt_div_iff₀ hN_pos).mpr (Nat.lt_floor_add_one _)
          have hsplit : ((idx : ℝ) + 1) / (N : ℝ) = (idx : ℝ) / (N : ℝ) + 1 / (N : ℝ) :=
            add_div _ _ _
          linarith
      refine ⟨⟨idx, hidx_lt⟩, hmem0, fun j hj ↦ ?_⟩
      by_contra hne
      exact Set.disjoint_left.mp (hF_disj hne) hj hmem0
    let ηn : Ω → ℝ := fun ω ↦ ∑ j : Fin K, a j * (F j).indicator (1 : Ω → ℝ) ω
    have hηn_diff : ∀ ω, |η ω - ηn ω| ≤ 1 / (N : ℝ) := by
      intro ω
      rcases hF_cover ω with ⟨j₀, hj₀, huniq⟩
      have hsum : ηn ω = a j₀ := by
        dsimp [ηn]
        rw [Finset.sum_eq_single j₀]
        · simp [hj₀]
        · intro j _ hjne
          have hnot : ω ∉ F j := fun hmem ↦ hjne (huniq j hmem)
          simp [hnot]
        · intro hmem; exact absurd (Finset.mem_univ j₀) hmem
      rw [hsum, abs_le]
      have h1N : (0 : ℝ) ≤ 1 / (N : ℝ) := one_div_nonneg.mpr hN_pos.le
      exact ⟨by linarith [hj₀.1], by linarith [hj₀.2]⟩
    have hint_each (j : Fin K) :
        Integrable (fun ω ↦ a j * ((F j).indicator (1 : Ω → ℝ) ω * X ω)) P :=
      ((hX.indicator (hm _ (hF_meas j))).congr (Filter.Eventually.of_forall fun ω ↦ by
        by_cases hω : ω ∈ F j <;> simp [hω])).const_mul (a j)
    have hrew_prod : (fun ω ↦ ηn ω * X ω) =
        fun ω ↦ ∑ j : Fin K, a j * ((F j).indicator (1 : Ω → ℝ) ω * X ω) := by
      ext ω; dsimp [ηn]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hint_sum_aux (s : Finset (Fin K)) :
        Integrable (fun ω ↦ ∑ j ∈ s, a j * ((F j).indicator (1 : Ω → ℝ) ω * X ω)) P ∧
          ∫ ω, ∑ j ∈ s, a j * ((F j).indicator (1 : Ω → ℝ) ω * X ω) ∂P =
            ∑ j ∈ s, ∫ ω, a j * ((F j).indicator (1 : Ω → ℝ) ω * X ω) ∂P := by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert b s hb ih =>
        have hstep : (fun ω ↦ ∑ j ∈ insert b s, a j * ((F j).indicator (1 : Ω → ℝ) ω * X ω)) =
            fun ω ↦ a b * ((F b).indicator (1 : Ω → ℝ) ω * X ω) +
              ∑ j ∈ s, a j * ((F j).indicator (1 : Ω → ℝ) ω * X ω) := by
          ext ω; exact Finset.sum_insert hb
        rw [hstep]
        exact ⟨(hint_each b).add ih.1,
          by rw [integral_add (hint_each b) ih.1, Finset.sum_insert hb, ih.2]⟩
    have hint_ηnX : Integrable (fun ω ↦ ηn ω * X ω) P := by
      rw [hrew_prod]; exact (hint_sum_aux Finset.univ).1
    have hint_ηX : Integrable (fun ω ↦ η ω * X ω) P :=
      hX.bdd_mul (hη_meas.mono hm le_rfl).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hC ω)
    have hint_zero : ∫ ω, ηn ω * X ω ∂P = 0 := by
      rw [hrew_prod, (hint_sum_aux Finset.univ).2]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [integral_const_mul]
      have hset_j : ∫ ω, (F j).indicator (1 : Ω → ℝ) ω * X ω ∂P = ∫ ω in F j, X ω ∂P := by
        rw [← integral_indicator (hm _ (hF_meas j))]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
        by_cases hω : ω ∈ F j <;> simp [hω]
      rw [hset_j, hset (F j) (hF_meas j), mul_zero]
    have hsub_int : ∫ ω, η ω * X ω ∂P = ∫ ω, (η ω - ηn ω) * X ω ∂P := by
      have hrew : (fun ω ↦ (η ω - ηn ω) * X ω) = fun ω ↦ η ω * X ω - ηn ω * X ω := by
        ext ω; ring
      rw [hrew, integral_sub hint_ηX hint_ηnX, hint_zero, sub_zero]
    rw [hsub_int]
    refine abs_integral_le_integral_abs.trans ?_
    refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω ↦ abs_nonneg _)
      (hX.norm.const_mul (1 / ((n + 1 : ℕ) : ℝ)))
      (Filter.Eventually.of_forall fun ω ↦ ?_)).trans_eq ?_
    · dsimp only
      rw [abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hηn_diff ω) (abs_nonneg _)
    · exact integral_const_mul _ _
  have hlim : Tendsto (fun n : ℕ ↦ (1 / ((n + 1 : ℕ) : ℝ)) * ∫ ω, ‖X ω‖ ∂P) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
      push_cast; exact tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using h1.mul_const (∫ ω, ‖X ω‖ ∂P)
  exact abs_nonpos_iff.mp (le_of_tendsto_of_tendsto' tendsto_const_nhds hlim happrox)

include hμ in
omit [IsProbabilityMeasure P] [SigmaFinite ν] in
private lemma ae_sum_finset_of_pairwiseDisjoint {ι : Type*} (J : Finset ι)
    (C : ι → Set (ℝ × ℝ)) (hC_meas : ∀ i ∈ J, MeasurableSet (C i))
    (hC_fin : ∀ i ∈ J, timeChangeProdMeasure P T lamB lamH ν (univ ×ˢ C i) < ⊤)
    (hC_disj : (J : Set ι).PairwiseDisjoint C) :
    μ (⋃ i ∈ J, C i) =ᵐ[P] fun ω ↦ ∑ i ∈ J, μ (C i) ω := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty, Finset.sum_empty]
    have h0 : μ ∅ =ᵐ[P] fun ω ↦ μ ∅ ω + μ ∅ ω := by
      simpa only [Set.empty_union] using
        hμ.ae_add_of_disjoint MeasurableSet.empty MeasurableSet.empty (Set.disjoint_empty ∅)
          (by simp) (by simp)
    exact h0.mono fun ω hω ↦ by linarith
  | @insert a s ha ih =>
    have hdisj_as : Disjoint (C a) (⋃ i ∈ s, C i) := by
      rw [Set.disjoint_iUnion₂_right]
      exact fun i hi ↦ hC_disj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi)
        (ne_of_mem_of_not_mem hi ha).symm
    have hmeas_s : MeasurableSet (⋃ i ∈ s, C i) :=
      Finset.measurableSet_biUnion s fun i hi ↦ hC_meas i (Finset.mem_insert_of_mem hi)
    have hfin_s : timeChangeProdMeasure P T lamB lamH ν (univ ×ˢ ⋃ i ∈ s, C i) < ⊤ := by
      have hunion : ((univ : Set Ω) ×ˢ ⋃ i ∈ s, C i) = ⋃ i ∈ s, ((univ : Set Ω) ×ˢ C i) := by
        ext p; simp
      rw [hunion]
      exact lt_of_le_of_lt (measure_biUnion_finset_le _ _)
        (ENNReal.sum_lt_top.mpr fun i hi ↦ hC_fin i (Finset.mem_insert_of_mem hi))
    have hadd := hμ.ae_add_of_disjoint (hC_meas a (Finset.mem_insert_self a s)) hmeas_s hdisj_as
      (hC_fin a (Finset.mem_insert_self a s)) hfin_s
    have hih := ih (fun i hi ↦ hC_meas i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hC_fin i (Finset.mem_insert_of_mem hi))
      (hC_disj.subset (Finset.coe_subset.mpr (Finset.subset_insert a s)))
    have hunion_eq : (⋃ i ∈ insert a s, C i) = C a ∪ ⋃ i ∈ s, C i := by ext tz; simp
    rw [hunion_eq]
    simp only [Finset.sum_insert ha]
    filter_upwards [hadd, hih] with ω h1 h2
    linarith

include hμ in
omit [IsProbabilityMeasure P] [SigmaFinite ν] hlamB hlamH in
/-- `π`-`λ` extension from cylinder intersections `(⋂ j, μ(Bⱼ)⁻¹(Sⱼ)) ∩ G` (`Bⱼ ⊆ [0, min r T] × ℝ`,
`G ∈ ℱ^Λ`) to `rawRandomMeasureFiltration mΩ T μ r ⊔ timeChangeSigmaAlgebra mΩ T lamB lamH ν`. -/
theorem setIntegral_sup_eq_zero_of_cylinder
    (hfin : IsFiniteMeasure (timeChangeProdMeasure P T lamB lamH ν))
    {r : ℝ} {Y : Ω → ℝ} (hY : Integrable Y P)
    (hcyl : ∀ (d : ℕ) (B : Fin d → Set (ℝ × ℝ)),
      (∀ j, MeasurableSet (B j)) → (∀ j, B j ⊆ Icc 0 (min r T) ×ˢ univ) →
      ∀ (S : Fin d → Set ℝ), (∀ j, MeasurableSet (S j)) →
      ∀ (G : Set Ω), MeasurableSet[timeChangeSigmaAlgebra mΩ T lamB lamH ν] G →
      ∫ ω in (⋂ j : Fin d, (μ (B j)) ⁻¹' (S j)) ∩ G, Y ω ∂P = 0)
    {F : Set Ω}
    (hF : MeasurableSet[rawRandomMeasureFiltration mΩ T μ r ⊔
      timeChangeSigmaAlgebra mΩ T lamB lamH ν] F) :
    ∫ ω in F, Y ω ∂P = 0 := by
  have := hfin
  let 𝒞 : Set (Set Ω) := {s : Set Ω | ∃ (d : ℕ) (B : Fin d → Set (ℝ × ℝ))
    (S : Fin d → Set ℝ) (G : Set Ω),
    (∀ j, MeasurableSet (B j)) ∧ (∀ j, B j ⊆ Icc 0 (min r T) ×ˢ univ) ∧
    (∀ j, MeasurableSet (S j)) ∧ MeasurableSet[timeChangeSigmaAlgebra mΩ T lamB lamH ν] G ∧
    s = (⋂ j : Fin d, (μ (B j)) ⁻¹' (S j)) ∩ G}
  have h𝒞_pi : IsPiSystem 𝒞 := by
    rintro _ ⟨d₁, B₁, S₁, G₁, hBm₁, hBs₁, hSm₁, hGm₁, rfl⟩
      _ ⟨d₂, B₂, S₂, G₂, hBm₂, hBs₂, hSm₂, hGm₂, rfl⟩ _
    refine ⟨d₁ + d₂, Fin.append B₁ B₂, Fin.append S₁ S₂, G₁ ∩ G₂,
      fun j ↦ Fin.addCases (fun i ↦ by simp [hBm₁]) (fun i ↦ by simp [hBm₂]) j,
      fun j ↦ Fin.addCases (fun i ↦ by simp [hBs₁]) (fun i ↦ by simp [hBs₂]) j,
      fun j ↦ Fin.addCases (fun i ↦ by simp [hSm₁]) (fun i ↦ by simp [hSm₂]) j,
      hGm₁.inter hGm₂, ?_⟩
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage]
    constructor
    · rintro ⟨⟨h1, g1⟩, ⟨h2, g2⟩⟩
      exact ⟨fun j ↦ Fin.addCases (fun i ↦ by simpa using h1 i)
        (fun i ↦ by simpa using h2 i) j, g1, g2⟩
    · rintro ⟨h, g1, g2⟩
      exact ⟨⟨fun i ↦ by simpa using h (Fin.castAdd d₂ i), g1⟩,
        ⟨fun i ↦ by simpa using h (Fin.natAdd d₁ i), g2⟩⟩
  have hgen : rawRandomMeasureFiltration mΩ T μ r ⊔
      timeChangeSigmaAlgebra mΩ T lamB lamH ν = MeasurableSpace.generateFrom 𝒞 := by
    refine le_antisymm (sup_le ?_ ?_) (MeasurableSpace.generateFrom_le ?_)
    · rw [rawRandomMeasureFiltration_apply]
      refine inf_le_of_right_le (iSup₂_le fun B hBm ↦ iSup_le fun hBs ↦ ?_)
      intro E ⟨S, hSm, hEq⟩
      refine MeasurableSpace.measurableSet_generateFrom ⟨1, fun _ ↦ B, fun _ ↦ S, univ,
        fun _ ↦ hBm, fun _ ↦ hBs, fun _ ↦ hSm, MeasurableSet.univ, ?_⟩
      ext ω; simp [← hEq]
    · intro G hG
      refine MeasurableSpace.measurableSet_generateFrom ⟨0, Fin.elim0, Fin.elim0, G,
        fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, hG, by simp⟩
    · rintro _ ⟨d, B, S, G, hBm, hBs, hSm, hGm, rfl⟩
      refine MeasurableSet.inter ?_
        ((le_sup_right : timeChangeSigmaAlgebra mΩ T lamB lamH ν ≤ _) G hGm)
      refine MeasurableSet.iInter fun j ↦
        (le_sup_left : rawRandomMeasureFiltration mΩ T μ r ≤ _) _ ?_
      have hfinB : timeChangeProdMeasure P T lamB lamH ν (univ ×ˢ B j) < ⊤ :=
        lt_of_le_of_lt (measure_mono (Set.prod_mono Subset.rfl (hBs j)))
          (lt_of_le_of_lt (measure_mono (subset_univ _)) (measure_lt_top _ _))
      have hsub_r : B j ⊆ Icc 0 r ×ˢ univ :=
        (hBs j).trans (Set.prod_mono (Icc_subset_Icc_right (min_le_left r T)) Subset.rfl)
      exact (hμ.measurable_of_subset_Icc (hBm j) hsub_r hfinB) (hSm j)
  have huniv0 : ∫ ω, Y ω ∂P = 0 := by
    simpa using hcyl 0 Fin.elim0 (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i)
      Fin.elim0 (fun i ↦ Fin.elim0 i) univ MeasurableSet.univ
  have hle_amb := sup_le ((rawRandomMeasureFiltration mΩ T μ).le r)
    (timeChangeSigmaAlgebra_le mΩ T lamB lamH ν)
  refine MeasurableSpace.induction_on_inter
    (m := rawRandomMeasureFiltration mΩ T μ r ⊔ timeChangeSigmaAlgebra mΩ T lamB lamH ν)
    (C := fun F _ ↦ ∫ ω in F, Y ω ∂P = 0)
    hgen h𝒞_pi (by simp)
    (by rintro _ ⟨d, B, S, G, hBm, hBs, hSm, hGm, rfl⟩; exact hcyl d B hBm hBs S hSm G hGm)
    (fun E hE hE0 ↦ by have hsplit := integral_add_compl (hle_amb E hE) hY; linarith)
    (fun f hf_disj hf_meas hf_ind ↦ by
      rw [integral_iUnion (fun i ↦ hle_amb (f i) (hf_meas i)) hf_disj hY.integrableOn]
      simp [hf_ind]) F hF

include hμ hlamB hlamH in
/-- Cylinder-set conditional disintegration for bounded Borel functionals
`f(μ(Δ₁), ..., μ(Δₘ))` of future disjoint increments `Δₖ ⊆ (r, t] × ℝ` over past cylinder events
`(⋂ j, μ(Bⱼ)⁻¹(Sⱼ)) ∩ G`. -/
theorem integral_future_eq_of_cylinder
    (hfin : IsFiniteMeasure (timeChangeProdMeasure P T lamB lamH ν))
    {r t : ℝ} (_hrt : r < t) {m : ℕ} (Δ : Fin m → Set (ℝ × ℝ))
    (hΔm : ∀ k, MeasurableSet (Δ k)) (hΔs : ∀ k, Δ k ⊆ Ioc r t ×ˢ univ)
    (hΔ_disj : Pairwise (Disjoint on Δ))
    (f : (Fin m → ℝ) → ℝ) (hf_meas : Measurable f)
    (hf_bdd : ∃ C : ℝ, ∀ u : Fin m → ℝ, |f u| ≤ C)
    {d : ℕ} (B : Fin d → Set (ℝ × ℝ))
    (hBm : ∀ j, MeasurableSet (B j)) (hBs : ∀ j, B j ⊆ Icc 0 (min r T) ×ˢ univ)
    (S : Fin d → Set ℝ) (hSm : ∀ j, MeasurableSet (S j))
    {G : Set Ω} (hGm : MeasurableSet[timeChangeSigmaAlgebra mΩ T lamB lamH ν] G) :
    ∃ H : Ω → ℝ, AEStronglyMeasurable H P ∧
      (∀ ω, |H ω| ≤ |∫ u : Fin m → ℝ, f u ∂
        (Measure.pi fun k ↦ condLawKernel T lamB lamH ν (Δ k) ω)|) ∧
      ∫ ω in (⋂ j : Fin d, (μ (B j)) ⁻¹' (S j)) ∩ G, f (fun k ↦ μ (Δ k) ω) ∂P =
        ∫ ω in G, H ω ∂P := by
  classical
  have := hfin
  have hℱΛ := timeChangeSigmaAlgebra_le mΩ T lamB lamH ν
  have hfin_set (E : Set (ℝ × ℝ)) : timeChangeProdMeasure P T lamB lamH ν (univ ×ˢ E) < ⊤ :=
    lt_of_le_of_lt (measure_mono (subset_univ _)) (measure_lt_top _ _)
  let C : (Fin d → Bool) → Set (ℝ × ℝ) := fun ε ↦
    (Icc 0 (min r T) ×ˢ univ) ∩ ⋂ j : Fin d, if ε j then B j else (B j)ᶜ
  have hCm : ∀ ε, MeasurableSet (C ε) := fun ε ↦
    (measurableSet_Icc.prod MeasurableSet.univ).inter
      (MeasurableSet.iInter fun j ↦ by cases ε j <;> simp [hBm j])
  have hCs : ∀ ε, C ε ⊆ Icc 0 (min r T) ×ˢ univ := fun _ ↦ Set.inter_subset_left
  have hC_disj : Pairwise (Disjoint on C) := by
    intro ε₁ ε₂ hne
    change Disjoint (C ε₁) (C ε₂)
    rw [Set.disjoint_left]
    intro tz h1 h2
    have hex : ∃ j, ε₁ j ≠ ε₂ j := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    rcases hex with ⟨j, hj⟩
    have h1j := Set.mem_iInter.mp h1.2 j
    have h2j := Set.mem_iInter.mp h2.2 j
    cases hε₁ : ε₁ j <;> cases hε₂ : ε₂ j
    · exact hj (hε₁.trans hε₂.symm)
    · simp only [hε₁, hε₂, Bool.false_eq_true, ↓reduceIte, Set.mem_compl_iff] at h1j h2j
      exact h1j h2j
    · simp only [hε₁, hε₂, Bool.false_eq_true, ↓reduceIte, Set.mem_compl_iff] at h1j h2j
      exact h2j h1j
    · exact hj (hε₁.trans hε₂.symm)
  have hB_union : ∀ j : Fin d,
      B j = ⋃ ε ∈ Finset.univ.filter (fun ε : Fin d → Bool ↦ ε j = true), C ε := by
    intro j; ext tz
    simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop]
    constructor
    · intro htz
      refine ⟨fun i ↦ decide (tz ∈ B i), by simp [htz], (hBs j htz), Set.mem_iInter.mpr fun i ↦ ?_⟩
      by_cases hi : tz ∈ B i <;> simp [hi]
    · rintro ⟨ε, hεj, htz⟩
      simpa [hεj] using Set.mem_iInter.mp htz.2 j
  have hB_sum : ∀ j : Fin d, μ (B j) =ᵐ[P]
      fun ω ↦ ∑ ε ∈ Finset.univ.filter (fun ε : Fin d → Bool ↦ ε j = true), μ (C ε) ω := by
    intro j
    have hadd := ae_sum_finset_of_pairwiseDisjoint hμ
      (Finset.univ.filter (fun ε : Fin d → Bool ↦ ε j = true)) C
      (fun ε _ ↦ hCm ε) (fun ε _ ↦ hfin_set (C ε)) (hC_disj.set_pairwise _)
    rwa [← hB_union j] at hadd
  let eBool : (Fin d → Bool) ≃ Fin (Fintype.card (Fin d → Bool)) := Fintype.equivFin _
  let M : ℕ := Fintype.card (Fin d → Bool)
  let W : Set (Fin M → ℝ) := {w : Fin M → ℝ | ∀ j : Fin d,
    (∑ ε ∈ Finset.univ.filter (fun ε : Fin d → Bool ↦ ε j = true), w (eBool ε)) ∈ S j}
  have hWm : MeasurableSet W := by
    dsimp [W]; rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j ↦
      (Finset.measurable_sum _ fun ε _ ↦ measurable_pi_apply (eBool ε)) (hSm j)
  let E : Set Ω := ⋂ j : Fin d, (μ (B j)) ⁻¹' (S j)
  let E' : Set Ω := ⋂ j : Fin d,
    ((measurable_apply hμ (hBm j) (hfin_set (B j))).mk (μ (B j))) ⁻¹' (S j)
  have hE'm : MeasurableSet E' := MeasurableSet.iInter fun j ↦
    (measurable_apply hμ (hBm j) (hfin_set (B j))).measurable_mk (hSm j)
  have hEE'_ae : E =ᵐ[P] E' := by
    refine (ae_all_iff.mpr fun j ↦ (measurable_apply hμ (hBm j) (hfin_set (B j))).ae_eq_mk).mono
      fun ω hω ↦ ?_
    simp only [E, E', Set.mem_iInter, Set.mem_preimage]
    exact forall_congr' fun j ↦ by rw [hω j]
  have hE0_ae : E.indicator (1 : Ω → ℝ) =ᵐ[P]
      fun ω ↦ W.indicator (1 : (Fin M → ℝ) → ℝ) (fun i : Fin M ↦ μ (C (eBool.symm i)) ω) := by
    refine (ae_all_iff.mpr hB_sum).mono fun ω hω ↦ ?_
    have hiff : ω ∈ E ↔ (fun i : Fin M ↦ μ (C (eBool.symm i)) ω) ∈ W := by
      simp only [E, W, Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq]
      exact forall_congr' fun j ↦ by simp [hω j]
    by_cases hmem : ω ∈ E
    · simp [hmem, hiff.mp hmem]
    · have hmem' : (fun i : Fin M ↦ μ (C (eBool.symm i)) ω) ∉ W := fun h ↦ hmem (hiff.mpr h)
      simp [hmem, hmem']
  have hE_ae : E'.indicator (1 : Ω → ℝ) =ᵐ[P]
      fun ω ↦ W.indicator (1 : (Fin M → ℝ) → ℝ) (fun i : Fin M ↦ μ (C (eBool.symm i)) ω) := by
    filter_upwards [hEE'_ae, hE0_ae] with ω h1 h2
    have hind : E'.indicator (1 : Ω → ℝ) ω = E.indicator (1 : Ω → ℝ) ω := by
      by_cases hω : ω ∈ E <;> simp_all
    exact hind.trans h2
  let κall : Fin (m + M) → Ω → Measure ℝ :=
    Fin.append (fun k ↦ condLawKernel T lamB lamH ν (Δ k))
      (fun i ↦ condLawKernel T lamB lamH ν (C (eBool.symm i)))
  let Δall : Fin (m + M) → Set (ℝ × ℝ) := Fin.append Δ (fun i ↦ C (eBool.symm i))
  have hΔall_m : ∀ idx, MeasurableSet (Δall idx) :=
    Fin.addCases (fun k ↦ by simpa [Δall] using hΔm k)
      (fun i ↦ by simpa [Δall] using hCm (eBool.symm i))
  have hΔall_disj : Pairwise (Disjoint on Δall) := by
    intro idx₁ idx₂ hne
    induction idx₁ using Fin.addCases with
    | left k₁ =>
      induction idx₂ using Fin.addCases with
      | left k₂ =>
        change Disjoint (Δall (Fin.castAdd M k₁)) (Δall (Fin.castAdd M k₂))
        simpa [Δall] using hΔ_disj (fun h ↦ hne (congrArg (Fin.castAdd M) h))
      | right i₂ =>
        change Disjoint (Δall (Fin.castAdd M k₁)) (Δall (Fin.natAdd m i₂))
        rw [Set.disjoint_left]; intro tz h1 h2
        simp only [Δall, Fin.append_left, Fin.append_right] at h1 h2
        linarith [(hΔs k₁ h1).1.1, (hCs (eBool.symm i₂) h2).1.2, min_le_left r T]
    | right i₁ =>
      induction idx₂ using Fin.addCases with
      | left k₂ =>
        change Disjoint (Δall (Fin.natAdd m i₁)) (Δall (Fin.castAdd M k₂))
        rw [Set.disjoint_left]; intro tz h1 h2
        simp only [Δall, Fin.append_left, Fin.append_right] at h1 h2
        linarith [(hCs (eBool.symm i₁) h1).1.2, (hΔs k₂ h2).1.1, min_le_left r T]
      | right i₂ =>
        change Disjoint (Δall (Fin.natAdd m i₁)) (Δall (Fin.natAdd m i₂))
        simp only [Δall, Fin.append_right]
        exact hC_disj (eBool.symm.injective.ne fun h ↦ hne (congrArg (Fin.natAdd m) h))
  let Δ' : Fin m → Set (ℝ × ℝ) := fun k ↦ Δ k ∩ (Icc 0 T ×ˢ univ)
  let X' : Fin (m + M) → Ω → ℝ :=
    Fin.append (fun k ↦ μ (Δ' k)) (fun i ↦ μ (C (eBool.symm i)))
  have hX'_meas : ∀ idx, Measurable (X' idx) :=
    Fin.addCases
      (fun k ↦ by
        simp only [X', Fin.append_left]
        exact (hμ.measurable_of_subset_Icc
          ((hΔm k).inter (measurableSet_Icc.prod MeasurableSet.univ))
          Set.inter_subset_right (hfin_set _)).mono ((rawRandomMeasureFiltration mΩ T μ).le T)
          le_rfl)
      (fun i ↦ by
        simp only [X', Fin.append_right]
        have hsub : C (eBool.symm i) ⊆ Icc 0 r ×ˢ univ :=
          (hCs (eBool.symm i)).trans
            (Set.prod_mono (Icc_subset_Icc_right (min_le_left r T)) Subset.rfl)
        exact (hμ.measurable_of_subset_Icc (hCm (eBool.symm i)) hsub (hfin_set _)).mono
          ((rawRandomMeasureFiltration mΩ T μ).le r) le_rfl)
  have hΔ'_ae : ∀ k, μ (Δ k) =ᵐ[P] μ (Δ' k) := fun k ↦
    hμ.ae_eq_restrict_horizon (hΔm k) (hfin_set (Δ k))
  let Ψ : (Fin (m + M) → ℝ) → ℝ := fun v ↦
    f (fun k : Fin m ↦ v (Fin.castAdd M k)) *
      W.indicator (1 : (Fin M → ℝ) → ℝ) (fun i : Fin M ↦ v (Fin.natAdd m i))
  rcases hf_bdd with ⟨Cf, hCf⟩
  have hΨ_meas : Measurable Ψ :=
    (hf_meas.comp (Measurable.of_eval fun k ↦ measurable_pi_apply _)).mul
      ((measurable_indicator_const_iff 1).mpr hWm |>.comp
        (Measurable.of_eval fun i ↦ measurable_pi_apply _))
  have hΨ_bdd : ∃ C : ℝ, ∀ v, |Ψ v| ≤ C := by
    refine ⟨|Cf|, fun v ↦ ?_⟩
    dsimp [Ψ]; rw [abs_mul]
    have hW1 : |W.indicator (1 : (Fin M → ℝ) → ℝ) (fun i ↦ v (Fin.natAdd m i))| ≤ 1 := by
      by_cases hw : (fun i ↦ v (Fin.natAdd m i)) ∈ W <;> simp [hw]
    exact (mul_le_mul_of_nonneg_left hW1 (abs_nonneg _)).trans
      (by simpa using (hCf _).trans (le_abs_self Cf))
  have hchar' : ∀ (F₀ : Set Ω), MeasurableSet[timeChangeSigmaAlgebra mΩ T lamB lamH ν] F₀ →
      ∀ (u : Fin (m + M) → ℝ),
        ∫ ω in F₀, Complex.exp (Complex.I * ∑ idx, (u idx : ℂ) * (X' idx ω : ℂ)) ∂P =
          ∫ ω in F₀, ∏ idx, charFun (κall idx ω) (u idx) ∂P := by
    intro F₀ hF₀ u
    have hcond := hμ.condCharFun_eq Δall hΔall_m (fun idx ↦ hfin_set (Δall idx)) hΔall_disj u
    have hae_X : (fun ω ↦ Complex.exp (Complex.I * ∑ idx, (u idx : ℂ) * (X' idx ω : ℂ))) =ᵐ[P]
        fun ω ↦ Complex.exp (Complex.I * ∑ idx, (u idx : ℂ) * (μ (Δall idx) ω : ℂ)) := by
      refine (ae_all_iff.mpr hΔ'_ae).mono fun ω hω ↦ ?_
      dsimp only; congr 2
      refine Finset.sum_congr rfl fun idx _ ↦ Fin.addCases
        (fun k ↦ by simp [X', Δall, hω k]) (fun i ↦ by simp [X', Δall]) idx
    rw [setIntegral_congr_ae (hℱΛ F₀ hF₀) (hae_X.mono fun ω hω _ ↦ hω),
      ← setIntegral_condExp hℱΛ (Integrable.of_bound
        (by
          have hm_all : ∀ idx, AEStronglyMeasurable (μ (Δall idx)) P := fun idx ↦
            measurable_apply hμ (hΔall_m idx) (hfin_set (Δall idx))
          fun_prop) 1 (Filter.Eventually.of_forall fun ω ↦ by
            have : Complex.I * ∑ idx, (u idx : ℂ) * (μ (Δall idx) ω : ℂ) =
                ((∑ idx, u idx * μ (Δall idx) ω : ℝ) : ℂ) * Complex.I := by push_cast; ring
            rw [this, Complex.norm_exp_ofReal_mul_I])) hF₀]
    refine setIntegral_congr_ae (hℱΛ F₀ hF₀) (hcond.mono fun ω hω _ ↦ ?_)
    dsimp only at hω; rw [hω, Complex.exp_sum]
    refine Finset.prod_congr rfl fun idx _ ↦ Fin.addCases
      (fun k ↦ by simp [κall, Δall, charFun_condLawKernel])
      (fun i ↦ by simp [κall, Δall, charFun_condLawKernel]) idx
  have hκ_prob : ∀ idx ω, IsProbabilityMeasure (κall idx ω) := fun idx ω ↦
    Fin.addCases
      (fun k ↦ by simpa [κall] using isProbabilityMeasure_condLawKernel T lamB lamH ν (Δ k) ω)
      (fun i ↦ by
        simpa [κall] using
          isProbabilityMeasure_condLawKernel T lamB lamH ν (C (eBool.symm i)) ω) idx
  rcases integral_eq_of_condCharFun (timeChangeSigmaAlgebra mΩ T lamB lamH ν) hℱΛ
    X' hX'_meas κall
    (Fin.addCases
      (fun k ↦ by simpa [κall] using measurable_condLawKernel hlamB hlamH (hΔm k))
      (fun i ↦ by simpa [κall] using measurable_condLawKernel hlamB hlamH (hCm (eBool.symm i))))
    hκ_prob hchar' hGm Ψ hΨ_meas hΨ_bdd with ⟨H, hH_meas, hH_eq, hgen_eq⟩
  have hLHS : ∫ ω in E ∩ G, f (fun k ↦ μ (Δ k) ω) ∂P = ∫ ω in G, Ψ (fun idx ↦ X' idx ω) ∂P := by
    rw [setIntegral_congr_set (hEE'_ae.inter .rfl), Set.inter_comm E' G,
      ← setIntegral_indicator hE'm]
    refine setIntegral_congr_ae (hℱΛ G hGm) ?_
    filter_upwards [hE_ae, ae_all_iff.mpr hΔ'_ae] with ω hEω hkω _
    by_cases hωE : ω ∈ E'
    · rw [Set.indicator_of_mem hωE] at hEω
      simp only [Set.indicator_of_mem hωE, Ψ, X', Fin.append_left, Fin.append_right, ← hEω,
        Pi.one_apply, mul_one]
      congr 1; ext k; exact hkω k
    · rw [Set.indicator_of_notMem hωE] at hEω
      simp [Set.indicator_of_notMem hωE, Ψ, X', Fin.append_right, ← hEω]
  refine ⟨H, hH_meas, fun ω ↦ ?_, hLHS.trans hgen_eq⟩
  rw [hH_eq ω]
  have : ∀ idx, IsProbabilityMeasure (κall idx ω) := fun idx ↦ hκ_prob idx ω
  let p : Fin (m + M) → Prop := fun idx ↦ idx.1 < m
  let eL : Fin m ≃ {idx : Fin (m + M) // p idx} :=
    { toFun := fun k ↦ ⟨Fin.castAdd M k, k.2⟩
      invFun := fun idx ↦ ⟨idx.1.1, idx.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ Subtype.ext (Fin.ext rfl) }
  let eR : Fin M ≃ {idx : Fin (m + M) // ¬ p idx} :=
    { toFun := fun i ↦ ⟨Fin.natAdd m i, Nat.not_lt.mpr (Nat.le_add_right m i.1)⟩
      invFun := fun idx ↦
        ⟨idx.1.1 - m, Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp idx.2) idx.1.2⟩
      left_inv := fun i ↦ Fin.ext (Nat.add_sub_cancel_left m i.1)
      right_inv := fun idx ↦ Subtype.ext (Fin.ext (Nat.add_sub_of_le (Nat.not_lt.mp idx.2))) }
  have hκL : (fun idx : {idx : Fin (m + M) // p idx} ↦
      condLawKernel T lamB lamH ν (Δ (eL.symm idx)) ω) =
      fun idx : {idx : Fin (m + M) // p idx} ↦ κall idx.1 ω := by
    ext idx; rw [show idx.1 = Fin.castAdd M (eL.symm idx) from Fin.ext rfl]; simp [κall]
  have hκR : (fun idx : {idx : Fin (m + M) // ¬ p idx} ↦
      condLawKernel T lamB lamH ν (C (eBool.symm (eR.symm idx))) ω) =
      fun idx : {idx : Fin (m + M) // ¬ p idx} ↦ κall idx.1 ω := by
    ext idx
    rw [show idx.1 = Fin.natAdd m (eR.symm idx) from
      Fin.ext (Nat.add_sub_of_le (Nat.not_lt.mp idx.2)).symm]
    simp [κall]
  have mp := MeasureTheory.measurePreserving_piEquivPiSubtypeProd
    (fun idx : Fin (m + M) ↦ κall idx ω) p
  have mpL := MeasureTheory.measurePreserving_piCongrLeft
    (fun k : Fin m ↦ condLawKernel T lamB lamH ν (Δ k) ω) eL.symm
  have mpR := MeasureTheory.measurePreserving_piCongrLeft
    (fun i : Fin M ↦ condLawKernel T lamB lamH ν (C (eBool.symm i)) ω) eR.symm
  rw [hκL] at mpL; rw [hκR] at mpR
  have hL_eq : ∫ x : {idx : Fin (m + M) // p idx} → ℝ, f (fun k ↦ x (eL k)) ∂
      (Measure.pi fun idx ↦ κall idx.1 ω) =
      ∫ u : Fin m → ℝ, f u ∂(Measure.pi fun k ↦ condLawKernel T lamB lamH ν (Δ k) ω) := by
    have h1 := (mpL.integral_comp' f).symm
    have hfun : (fun x : {idx : Fin (m + M) // p idx} → ℝ ↦
        f (MeasurableEquiv.piCongrLeft (fun k ↦ ℝ) eL.symm x)) =
        fun x ↦ f (fun k ↦ x (eL k)) := rfl
    rw [hfun] at h1; exact h1.symm
  have hR_eq : ∫ x : {idx : Fin (m + M) // ¬ p idx} → ℝ,
      W.indicator (1 : (Fin M → ℝ) → ℝ) (fun i ↦ x (eR i)) ∂
      (Measure.pi fun idx ↦ κall idx.1 ω) =
      ∫ w : Fin M → ℝ, W.indicator (1 : (Fin M → ℝ) → ℝ) w ∂
      (Measure.pi fun i ↦ condLawKernel T lamB lamH ν (C (eBool.symm i)) ω) := by
    have h1 := (mpR.integral_comp' (W.indicator (1 : (Fin M → ℝ) → ℝ))).symm
    have hfun : (fun x : {idx : Fin (m + M) // ¬ p idx} → ℝ ↦
        W.indicator (1 : (Fin M → ℝ) → ℝ)
          (MeasurableEquiv.piCongrLeft (fun i ↦ ℝ) eR.symm x)) =
        fun x ↦ W.indicator (1 : (Fin M → ℝ) → ℝ) (fun i ↦ x (eR i)) := by
      ext x; congr 1; ext i
      simp only [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply,
        Equiv.symm_symm, eqRec_eq_cast, cast_eq]
    rw [hfun] at h1; exact h1.symm
  have hmp_eq : (∫ v : Fin (m + M) → ℝ, Ψ v ∂(Measure.pi fun k ↦ κall k ω)) =
      ∫ z : ({idx : Fin (m + M) // p idx} → ℝ) × ({idx : Fin (m + M) // ¬ p idx} → ℝ),
        f (fun k ↦ z.1 (eL k)) *
          W.indicator (1 : (Fin M → ℝ) → ℝ) (fun i ↦ z.2 (eR i)) ∂
        ((Measure.pi fun i ↦ κall i.1 ω).prod (Measure.pi fun i ↦ κall i.1 ω)) := by
    have h1 := (mp.integral_comp' (fun z ↦ f (fun k ↦ z.1 (eL k)) *
      W.indicator (1 : (Fin M → ℝ) → ℝ) (fun i ↦ z.2 (eR i)))).symm
    have hfun : (fun x : Fin (m + M) → ℝ ↦
        (f fun k ↦ ((MeasurableEquiv.piEquivPiSubtypeProd (fun idx ↦ ℝ) p) x).1 (eL k)) *
          W.indicator (1 : (Fin M → ℝ) → ℝ) fun i ↦
            ((MeasurableEquiv.piEquivPiSubtypeProd (fun idx ↦ ℝ) p) x).2 (eR i)) = Ψ := rfl
    rw [hfun] at h1; convert h1.symm using 2
  rw [hmp_eq,
    integral_prod_mul (fun z1 : {idx : Fin (m + M) // p idx} → ℝ ↦ f (fun k ↦ z1 (eL k)))
      (fun z2 : {idx : Fin (m + M) // ¬ p idx} → ℝ ↦
        W.indicator (1 : (Fin M → ℝ) → ℝ) (fun i ↦ z2 (eR i))),
    hL_eq, hR_eq, abs_mul]
  have hW_le : |∫ w : Fin M → ℝ, W.indicator (1 : (Fin M → ℝ) → ℝ) w ∂
      (Measure.pi fun i ↦ condLawKernel T lamB lamH ν (C (eBool.symm i)) ω)| ≤ 1 := by
    rw [integral_indicator_one hWm, abs_of_nonneg measureReal_nonneg]
    simp
  exact mul_le_of_le_one_right (abs_nonneg _) hW_le

include hμ hlamB hlamH in
private lemma setIntegral_future_prod_eq_zero_of_gt
    (hfin : IsFiniteMeasure (timeChangeProdMeasure P T lamB lamH ν))
    {s r t : ℝ} (hsr : s < r) (hrt : r < t)
    {m : ℕ} (hm : 1 ≤ m) (Δ : Fin m → Set (ℝ × ℝ))
    (hΔm : ∀ k, MeasurableSet (Δ k)) (hΔs : ∀ k, Δ k ⊆ Ioc r t ×ˢ univ)
    (hΔ_disj : Pairwise (Disjoint on Δ))
    (hint_prod : Integrable (fun ω ↦ ∏ k : Fin m, μ (Δ k) ω) P)
    {F : Set Ω} (hF : MeasurableSet[initiallyEnlargedMeasureFiltration mΩ T lamB lamH ν μ s] F) :
    ∫ ω in F, ∏ k : Fin m, μ (Δ k) ω ∂P = 0 := by
  have hfin_set (E : Set (ℝ × ℝ)) : timeChangeProdMeasure P T lamB lamH ν (univ ×ˢ E) < ⊤ :=
    lt_of_le_of_lt (measure_mono (subset_univ _)) (measure_lt_top _ _)
  have hF_sup : MeasurableSet[rawRandomMeasureFiltration mΩ T μ r ⊔
      timeChangeSigmaAlgebra mΩ T lamB lamH ν] F := by
    rw [initiallyEnlargedMeasureFiltration_def, Filtration.rightContJoin₂_apply,
      Filtration.rightCont_eq] at hF
    exact (iInf₂_le r hsr : _ ≤ (rawRandomMeasureFiltration mΩ T μ).join₂
      (timeChangeConstFiltration mΩ T lamB lamH ν) r) F hF
  refine setIntegral_sup_eq_zero_of_cylinder hμ hfin hint_prod
    (fun d B hBm hBs S hSm G hGm ↦ ?_) hF_sup
  let trunc (N : ℕ) (x : ℝ) : ℝ := max (-(N : ℝ)) (min (N : ℝ) x)
  have htrunc_meas (N : ℕ) : Measurable (trunc N) :=
    measurable_const.max (measurable_const.min measurable_id)
  have htrunc_abs_le (N : ℕ) (y : ℝ) : |trunc N y| ≤ |y| := by
    dsimp [trunc]
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    rcases le_total 0 y with h0 | h0
    · rw [abs_of_nonneg (le_max_of_le_right (le_min hN0 h0)), abs_of_nonneg h0]
      exact max_le (by linarith) (min_le_right _ _)
    · rw [min_eq_right (by linarith), abs_of_nonpos h0, abs_le]
      exact ⟨by linarith [le_max_left (-(N : ℝ)) y, le_max_right (-(N : ℝ)) y],
        max_le (by linarith) (by linarith)⟩
  have htrunc_le_quad (N : ℕ) (y : ℝ) : |trunc N y| ≤ y ^ 2 + 1 := by
    have := htrunc_abs_le N y; nlinarith [sq_nonneg (|y| - 1), sq_abs y]
  have htrunc_tendsto (y : ℝ) : Tendsto (fun N : ℕ ↦ trunc N y) atTop (𝓝 y) := by
    refine tendsto_atTop_of_eventually_const (i₀ := ⌈|y|⌉₊ + 1) fun N hN ↦ ?_
    have hle : |y| ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_of_succ_le hN)
    have hab := abs_le.mp hle
    dsimp [trunc]; rw [min_eq_right hab.2, max_eq_right hab.1]
  have hinner_bdd (Δ₀ : Set (ℝ × ℝ)) (ω : Ω) (N : ℕ) :
      |∫ y : ℝ, trunc N y ∂(condLawKernel T lamB lamH ν Δ₀ ω)| ≤
        (timeChangeKernelB T lamB ω Δ₀).toReal + (timeChangeKernelH T lamH ν ω Δ₀).toReal + 1 := by
    refine abs_integral_le_integral_abs.trans ?_
    have hint_y2 := integrable_sq_condLawKernel (T := T) (lamB := lamB) (lamH := lamH) (ν := ν) Δ₀ ω
    have hsum_int : ∫ y : ℝ, (y ^ 2 + 1) ∂(condLawKernel T lamB lamH ν Δ₀ ω) =
        (timeChangeKernelB T lamB ω Δ₀).toReal + (timeChangeKernelH T lamH ν ω Δ₀).toReal + 1 := by
      rw [integral_add hint_y2 (integrable_const 1), integral_sq_condLawKernel,
        integral_const, probReal_univ, one_smul]
    exact (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
      (hint_y2.add (integrable_const 1)) (Filter.Eventually.of_forall (htrunc_le_quad N))).trans_eq
      hsum_int
  have hinner_lim (Δ₀ : Set (ℝ × ℝ)) (ω : Ω) :
      Tendsto (fun N : ℕ ↦ ∫ y : ℝ, trunc N y ∂(condLawKernel T lamB lamH ν Δ₀ ω)) atTop (𝓝 0) := by
    rw [← integral_id_condLawKernel (T := T) (lamB := lamB) (lamH := lamH) (ν := ν) Δ₀ ω]
    have hint_y2 := integrable_sq_condLawKernel (T := T) (lamB := lamB) (lamH := lamH) (ν := ν) Δ₀ ω
    exact tendsto_integral_of_dominated_convergence (fun y : ℝ ↦ y ^ 2 + 1)
      (fun N ↦ (htrunc_meas N).aestronglyMeasurable) (hint_y2.add (integrable_const 1))
      (fun N ↦ Filter.Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs]; exact htrunc_le_quad N y)
      (Filter.Eventually.of_forall htrunc_tendsto)
  let E : Set Ω := ⋂ j : Fin d, (μ (B j)) ⁻¹' (S j)
  let E' : Set Ω := ⋂ j : Fin d,
    ((measurable_apply hμ (hBm j) (hfin_set (B j))).mk (μ (B j))) ⁻¹' (S j)
  have hE'm : MeasurableSet E' := MeasurableSet.iInter fun j ↦
    (measurable_apply hμ (hBm j) (hfin_set (B j))).measurable_mk (hSm j)
  have hEE'_ae : E =ᵐ[P] E' := by
    refine (ae_all_iff.mpr fun j ↦ (measurable_apply hμ (hBm j) (hfin_set (B j))).ae_eq_mk).mono
      fun ω hω ↦ ?_
    simp only [E, E', Set.mem_iInter, Set.mem_preimage]
    exact forall_congr' fun j ↦ by rw [hω j]
  rw [setIntegral_congr_set (hEE'_ae.inter .rfl)]
  let Φ : Ω → ℝ := fun ω ↦ ∑ k : Fin m,
    ((timeChangeKernelB T lamB ω (Δ k)).toReal + (timeChangeKernelH T lamH ν ω (Δ k)).toReal)
  have hΦ_meas : Measurable[timeChangeSigmaAlgebra mΩ T lamB lamH ν] Φ :=
    Finset.measurable_sum Finset.univ fun k _ ↦
      (measurable_timeChangeKernelB_toReal (ν := ν) hlamB hlamH (hΔm k)).add
        (measurable_timeChangeKernelH_toReal (ν := ν) hlamB hlamH (hΔm k))
  let GK (K : ℕ) : Set Ω := G ∩ {ω | Φ ω ≤ (K : ℝ)}
  have hGK_meas (K : ℕ) : MeasurableSet[timeChangeSigmaAlgebra mΩ T lamB lamH ν] (GK K) :=
    hGm.inter (hΦ_meas measurableSet_Iic)
  let k₀ : Fin m := ⟨0, hm⟩
  have hGK_zero (K : ℕ) : ∫ ω in E' ∩ GK K, ∏ k : Fin m, μ (Δ k) ω ∂P = 0 := by
    have hLHS : Tendsto (fun N : ℕ ↦ ∫ ω in E' ∩ GK K, ∏ k : Fin m, trunc N (μ (Δ k) ω) ∂P)
        atTop (𝓝 (∫ ω in E' ∩ GK K, ∏ k : Fin m, μ (Δ k) ω ∂P)) := by
      refine tendsto_integral_of_dominated_convergence (fun ω ↦ ‖∏ k : Fin m, μ (Δ k) ω‖)
        (fun N ↦ ?_) hint_prod.norm.integrableOn
        (fun N ↦ Filter.Eventually.of_forall fun ω ↦ ?_)
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      · convert (Finset.aemeasurable_prod Finset.univ fun k _ ↦
          (htrunc_meas N).comp_aemeasurable
            (measurable_apply hμ (hΔm k) (hfin_set (Δ k))).aemeasurable
          ).aestronglyMeasurable.restrict
        simp [Finset.prod_apply]
      · rw [Real.norm_eq_abs, Real.norm_eq_abs, Finset.abs_prod, Finset.abs_prod]
        suffices ∀ s : Finset (Fin m), ∏ k ∈ s, |trunc N (μ (Δ k) ω)| ≤ ∏ k ∈ s, |μ (Δ k) ω| from
          this Finset.univ
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          simp only [Finset.prod_insert ha]
          exact mul_le_mul (htrunc_abs_le N _) ih
            (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (abs_nonneg _)
      · suffices ∀ s : Finset (Fin m),
            Tendsto (fun N : ℕ ↦ ∏ k ∈ s, trunc N (μ (Δ k) ω)) atTop
              (𝓝 (∏ k ∈ s, μ (Δ k) ω)) from this Finset.univ
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          simp only [Finset.prod_insert ha]
          exact (htrunc_tendsto (μ (Δ a) ω)).mul ih
    have hcylN (N : ℕ) := integral_future_eq_of_cylinder hμ hlamB hlamH hfin hrt Δ hΔm hΔs
      hΔ_disj (fun u : Fin m → ℝ ↦ ∏ k : Fin m, trunc N (u k))
      (Finset.measurable_prod Finset.univ fun k _ ↦
        (htrunc_meas N).comp (measurable_pi_apply k))
      ⟨((N : ℝ)) ^ m, fun u ↦ by
        rw [Finset.abs_prod]
        have hb (k : Fin m) : |trunc N (u k)| ≤ (N : ℝ) := by
          rw [abs_le]
          exact ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) N])
            (min_le_left _ _)⟩
        calc ∏ k : Fin m, |trunc N (u k)| ≤ ∏ _ : Fin m, (N : ℝ) := by gcongr; exact hb _
          _ = (N : ℝ) ^ m := by simp⟩
      (d := d) B hBm hBs S hSm (hGK_meas K)
    choose HN hHN_meas hHN_le hHN_eq using hcylN
    have hterm_any (ω : Ω) (k : Fin m) (N : ℕ) :
        |∫ y : ℝ, trunc N y ∂(condLawKernel T lamB lamH ν (Δ k) ω)| ≤ Φ ω + 1 := by
      have hk_le : (timeChangeKernelB T lamB ω (Δ k)).toReal +
          (timeChangeKernelH T lamH ν ω (Δ k)).toReal ≤ Φ ω :=
        Finset.single_le_sum
          (f := fun j : Fin m ↦ (timeChangeKernelB T lamB ω (Δ j)).toReal +
            (timeChangeKernelH T lamH ν ω (Δ j)).toReal)
          (fun j _ ↦ by positivity) (Finset.mem_univ k)
      exact (hinner_bdd (Δ k) ω N).trans (add_le_add_left hk_le 1)
    have hRHS : Tendsto (fun N : ℕ ↦ ∫ ω in GK K, HN N ω ∂P) atTop (𝓝 0) := by
      rw [show (0 : ℝ) = ∫ _ in GK K, (0 : ℝ) ∂P by simp]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ ((K : ℝ) + 1) ^ m)
        (fun N ↦ (hHN_meas N).restrict) (integrable_const _).integrableOn
        (fun N ↦ ?_) (Filter.Eventually.of_forall fun ω ↦ ?_)
      · rw [ae_restrict_iff' (timeChangeSigmaAlgebra_le mΩ T lamB lamH ν _ (hGK_meas K))]
        refine Filter.Eventually.of_forall fun ω hω ↦ ?_
        rw [Real.norm_eq_abs]
        have h1 := hHN_le N ω
        rw [MeasureTheory.integral_fintype_prod_eq_prod
          (μ := fun k ↦ condLawKernel T lamB lamH ν (Δ k) ω) (fun _ y ↦ trunc N y),
          Finset.abs_prod] at h1
        calc |HN N ω| ≤ ∏ k : Fin m, |∫ y : ℝ, trunc N y ∂(condLawKernel T lamB lamH ν (Δ k) ω)| :=
      h1
          _ ≤ ∏ _ : Fin m, ((K : ℝ) + 1) := by
              gcongr; exact (hterm_any ω _ N).trans (add_le_add_left hω.2 1)
          _ = ((K : ℝ) + 1) ^ m := by simp
      · refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
        have hdom_lim : Tendsto (fun N : ℕ ↦
            ‖∫ y : ℝ, trunc N y ∂(condLawKernel T lamB lamH ν (Δ k₀) ω)‖ *
              (Φ ω + 1) ^ (m - 1)) atTop (𝓝 0) := by
          simpa [zero_mul] using
            ((tendsto_zero_iff_norm_tendsto_zero.mp (hinner_lim (Δ k₀) ω)).mul_const
              ((Φ ω + 1) ^ (m - 1)))
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdom_lim
          (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
        rw [Real.norm_eq_abs, Real.norm_eq_abs]
        have h1 := hHN_le N ω
        rw [MeasureTheory.integral_fintype_prod_eq_prod
          (μ := fun k ↦ condLawKernel T lamB lamH ν (Δ k) ω) (fun _ y ↦ trunc N y),
          Finset.abs_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀)] at h1
        have herase : ∏ k ∈ Finset.univ.erase k₀,
            |∫ y : ℝ, trunc N y ∂(condLawKernel T lamB lamH ν (Δ k) ω)| ≤
            (Φ ω + 1) ^ (m - 1) := by
          calc ∏ k ∈ Finset.univ.erase k₀,
                |∫ y : ℝ, trunc N y ∂(condLawKernel T lamB lamH ν (Δ k) ω)|
              ≤ ∏ _ ∈ Finset.univ.erase k₀, (Φ ω + 1) := by gcongr; exact hterm_any ω _ N
            _ = (Φ ω + 1) ^ (m - 1) := by
                rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ k₀),
                  Finset.card_fin]
        exact h1.trans (mul_le_mul_of_nonneg_left herase (abs_nonneg _))
    have hLHS' : Tendsto (fun N : ℕ ↦ ∫ ω in E ∩ GK K, ∏ k : Fin m, trunc N (μ (Δ k) ω) ∂P)
        atTop (𝓝 (∫ ω in E' ∩ GK K, ∏ k : Fin m, μ (Δ k) ω ∂P)) := by
      have hcongr (N : ℕ) : ∫ ω in E ∩ GK K, ∏ k : Fin m, trunc N (μ (Δ k) ω) ∂P =
          ∫ ω in E' ∩ GK K, ∏ k : Fin m, trunc N (μ (Δ k) ω) ∂P :=
        setIntegral_congr_set (hEE'_ae.inter .rfl)
      simp_rw [hcongr]
      exact hLHS
    dsimp [E] at hLHS'
    simp_rw [hHN_eq] at hLHS'
    exact tendsto_nhds_unique hLHS' hRHS
  have hGK_lim : Tendsto (fun K : ℕ ↦ ∫ ω in E' ∩ GK K, ∏ k : Fin m, μ (Δ k) ω ∂P) atTop
      (𝓝 (∫ ω in E' ∩ G, ∏ k : Fin m, μ (Δ k) ω ∂P)) := by
    have hrew (K : ℕ) : ∫ ω in E' ∩ GK K, ∏ k : Fin m, μ (Δ k) ω ∂P =
        ∫ ω in E' ∩ G, (GK K).indicator (fun ω ↦ ∏ k : Fin m, μ (Δ k) ω) ω ∂P := by
      have hsub : E' ∩ GK K = (E' ∩ G) ∩ GK K := by ext ω; simp [GK]; tauto
      rw [hsub,
        ← setIntegral_indicator ((timeChangeSigmaAlgebra_le mΩ T lamB lamH ν) _ (hGK_meas K))]
    simp_rw [hrew]
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ ‖∏ k : Fin m, μ (Δ k) ω‖)
      (fun K ↦ (hint_prod.aestronglyMeasurable.indicator
        ((timeChangeSigmaAlgebra_le mΩ T lamB lamH ν) _ (hGK_meas K))).restrict)
      hint_prod.norm.integrableOn
      (fun K ↦ Filter.Eventually.of_forall fun ω ↦ by
        by_cases hω : ω ∈ GK K <;> simp [hω, Finset.prod_nonneg])
      (?_)
    rw [ae_restrict_iff' (hE'm.inter (timeChangeSigmaAlgebra_le mΩ T lamB lamH ν _ hGm))]
    refine Filter.Eventually.of_forall fun ω hωEG ↦ ?_
    refine tendsto_atTop_of_eventually_const (i₀ := ⌈|Φ ω|⌉₊ + 1) fun K hK ↦ ?_
    have hle : Φ ω ≤ (K : ℝ) := (le_abs_self _).trans
      ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_of_succ_le hK))
    have hmem : ω ∈ GK K := ⟨hωEG.2, hle⟩
    exact Set.indicator_of_mem hmem _
  simp_rw [hGK_zero] at hGK_lim
  exact (tendsto_nhds_unique tendsto_const_nhds hGK_lim).symm

omit [IsProbabilityMeasure P] [SigmaFinite ν] in
private lemma abs_integral_mul_le_sqrt_mul_sqrt {f g : Ω → ℝ}
    (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    |∫ ω, f ω * g ω ∂P| ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂P) * Real.sqrt (∫ ω, g ω ^ 2 ∂P) := by
  have hcs := abs_real_inner_le_norm (hf.toLp f) (hg.toLp g)
  rw [L2.inner_def] at hcs
  have hrew : (∫ ω, inner ℝ ((hf.toLp f) ω) ((hg.toLp g) ω) ∂P) = ∫ ω, f ω * g ω ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with ω h1 h2
    rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
  have hnorm_sq (h : Ω → ℝ) (hh : MemLp h 2 P) : ‖hh.toLp h‖ ^ 2 = ∫ ω, h ω ^ 2 ∂P := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hh.coeFn_toLp] with ω hω
    rw [hω, RCLike.inner_apply, conj_trivial, sq]
  have hn1 : ‖hf.toLp f‖ = Real.sqrt (∫ ω, f ω ^ 2 ∂P) :=
    (Real.sqrt_sq (norm_nonneg _)).symm.trans (congrArg Real.sqrt (hnorm_sq f hf))
  have hn2 : ‖hg.toLp g‖ = Real.sqrt (∫ ω, g ω ^ 2 ∂P) :=
    (Real.sqrt_sq (norm_nonneg _)).symm.trans (congrArg Real.sqrt (hnorm_sq g hg))
  rwa [hrew, hn1, hn2] at hcs

omit [IsProbabilityMeasure P] [SigmaFinite ν] in
private lemma tendsto_timeChangeProdMeasure_Ioc_zero
    (hfin : IsFiniteMeasure (timeChangeProdMeasure P T lamB lamH ν))
    {s t : ℝ} (hst : s < t) {Δ₀ : Set (ℝ × ℝ)} (hΔ₀ : MeasurableSet Δ₀) :
    Tendsto (fun n : ℕ ↦ (timeChangeProdMeasure P T lamB lamH ν
      (univ ×ˢ (Δ₀ ∩ (Ioc s (s + (t - s) / ((n + 2 : ℕ) : ℝ)) ×ˢ univ)))).toReal)
      atTop (𝓝 0) := by
  let r : ℕ → ℝ := fun n ↦ s + (t - s) / ((n + 2 : ℕ) : ℝ)
  have hlim_r : Tendsto r atTop (𝓝 s) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
    have h0 : Tendsto (fun n : ℕ ↦ (t - s) / ((n + 2 : ℕ) : ℝ)) atTop (𝓝 0) := by
      have h2 := h1.const_mul (t - s)
      rw [mul_zero] at h2
      convert h2 using 2 with n
      push_cast; ring
    simpa [r] using tendsto_const_nhds.add h0
  have hinter : (⋂ n : ℕ, ((univ : Set Ω) ×ˢ (Δ₀ ∩ (Ioc s (r n) ×ˢ univ)))) = ∅ := by
    ext ⟨ω, u, z⟩
    simp only [Set.mem_iInter, Set.mem_prod, Set.mem_univ, Set.mem_inter_iff, Set.mem_Ioc,
      true_and, and_true, Set.mem_empty_iff_false, iff_false, not_forall]
    by_cases hsu : s < u
    · rcases (hlim_r.eventually (gt_mem_nhds hsu)).exists with ⟨n, hn⟩
      exact ⟨n, fun h ↦ not_lt_of_ge h.2.2 hn⟩
    · exact ⟨0, fun h ↦ hsu h.2.1⟩
  have hanti : Antitone (fun n : ℕ ↦ (univ : Set Ω) ×ˢ (Δ₀ ∩ (Ioc s (r n) ×ˢ univ))) := by
    intro m n hmn
    refine Set.prod_mono Subset.rfl (Set.inter_subset_inter_right _
      (Set.prod_mono (Ioc_subset_Ioc_right ?_) Subset.rfl))
    dsimp [r]; gcongr
  have hfin0 : timeChangeProdMeasure P T lamB lamH ν
      (univ ×ˢ (Δ₀ ∩ (Ioc s (r 0) ×ˢ univ))) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono (Set.subset_univ _)) (measure_lt_top _ _)).ne
  have ht := tendsto_measure_iInter_atTop
    (fun n ↦ (MeasurableSet.univ.prod
      (hΔ₀.inter (measurableSet_Ioc.prod MeasurableSet.univ))).nullMeasurableSet)
    hanti ⟨0, hfin0⟩
  rw [hinter, measure_empty] at ht
  have ht' : Tendsto (fun n : ℕ ↦
      (timeChangeProdMeasure P T lamB lamH ν
        (univ ×ˢ (Δ₀ ∩ (Ioc s (r n) ×ˢ univ)))).toReal) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  simpa [r] using ht'

/-- Martingale-difference orthogonality: for `s < t`, measurable `A`, and bounded
`𝒢_s`-measurable `η`, `𝔼[η · μ((s, t] × A)] = 0`. -/
theorem integral_mul_Ioc_eq_zero
    (hμ : IsTimeChangedLevyMeasure P T lamB lamH ν μ)
    (hlamB : Measurable (Function.uncurry lamB)) (hlamH : Measurable (Function.uncurry lamH))
    (hfin : IsFiniteMeasure (timeChangeProdMeasure P T lamB lamH ν))
    {s t : ℝ} (hst : s < t) {A : Set ℝ} (hA : MeasurableSet A)
    {η : Ω → ℝ}
    (hη_meas : Measurable[initiallyEnlargedMeasureFiltration mΩ T lamB lamH ν μ s] η)
    (hη_bdd : ∃ C : ℝ, ∀ ω, |η ω| ≤ C) :
    ∫ ω, η ω * μ (Ioc s t ×ˢ A) ω ∂P = 0 := by
  have hfin_set (E : Set (ℝ × ℝ)) : timeChangeProdMeasure P T lamB lamH ν (univ ×ˢ E) < ⊤ :=
    lt_of_le_of_lt (measure_mono (subset_univ _)) (measure_lt_top _ _)
  let Δ : Set (ℝ × ℝ) := Ioc s t ×ˢ A
  have hΔ : MeasurableSet Δ := measurableSet_Ioc.prod hA
  refine integral_mul_eq_zero_of_setIntegral_eq_zero
    ((initiallyEnlargedMeasureFiltration mΩ T lamB lamH ν μ).le s)
    ((memLp_two hμ hlamB hlamH hΔ (hfin_set Δ)).integrable one_le_two)
    hη_meas hη_bdd fun F hF ↦ ?_
  have hFm : MeasurableSet F :=
    (initiallyEnlargedMeasureFiltration mΩ T lamB lamH ν μ).le s F hF
  let r : ℕ → ℝ := fun n ↦ s + (t - s) / ((n + 2 : ℕ) : ℝ)
  have hsr (n : ℕ) : s < r n := lt_add_of_pos_right s (by positivity)
  have hrt (n : ℕ) : r n < t := by
    dsimp [r]
    have h2 : (1 : ℝ) < ((n + 2 : ℕ) : ℝ) := by norm_cast; omega
    have : (t - s) / ((n + 2 : ℕ) : ℝ) < t - s := div_lt_self (sub_pos.mpr hst) h2
    linarith
  let Δ₁ : ℕ → Set (ℝ × ℝ) := fun n ↦ Ioc s (r n) ×ˢ A
  let Δ₂ : ℕ → Set (ℝ × ℝ) := fun n ↦ Ioc (r n) t ×ˢ A
  have hΔ₁m (n : ℕ) : MeasurableSet (Δ₁ n) := measurableSet_Ioc.prod hA
  have hΔ₂m (n : ℕ) : MeasurableSet (Δ₂ n) := measurableSet_Ioc.prod hA
  have hunion (n : ℕ) : Δ = Δ₁ n ∪ Δ₂ n := by
    ext ⟨u, z⟩
    simp only [Δ, Δ₁, Δ₂, Set.mem_prod, Set.mem_Ioc, Set.mem_union]
    constructor
    · rintro ⟨⟨hsu, hut⟩, hz⟩
      by_cases hur : u ≤ r n
      · exact Or.inl ⟨⟨hsu, hur⟩, hz⟩
      · exact Or.inr ⟨⟨lt_of_not_ge hur, hut⟩, hz⟩
    · rintro (⟨⟨hsu, hur⟩, hz⟩ | ⟨⟨hru, hut⟩, hz⟩)
      · exact ⟨⟨hsu, hur.trans (hrt n).le⟩, hz⟩
      · exact ⟨⟨(hsr n).trans hru, hut⟩, hz⟩
  have hdisj (n : ℕ) : Disjoint (Δ₁ n) (Δ₂ n) := by
    rw [Set.disjoint_left]; intro ⟨u, z⟩ h1 h2; exact not_lt_of_ge h1.1.2 h2.1.1
  have hgt (n : ℕ) : ∫ ω in F, μ (Δ₂ n) ω ∂P = 0 := by
    have h1 := setIntegral_future_prod_eq_zero_of_gt hμ hlamB hlamH hfin (hsr n) (hrt n)
      le_rfl (fun _ : Fin 1 ↦ Δ₂ n) (fun _ ↦ hΔ₂m n)
      (fun _ ↦ Set.prod_mono Subset.rfl (Set.subset_univ A))
      (fun i j h ↦ absurd (Subsingleton.elim i j) h)
      (by simpa using (memLp_two hμ hlamB hlamH (hΔ₂m n) (hfin_set _)).integrable one_le_two) hF
    simpa using h1
  have hsplit (n : ℕ) : ∫ ω in F, μ Δ ω ∂P = ∫ ω in F, μ (Δ₁ n) ω ∂P := by
    have hadd := hμ.ae_add_of_disjoint (hΔ₁m n) (hΔ₂m n) (hdisj n)
      (hfin_set (Δ₁ n)) (hfin_set (Δ₂ n))
    rw [hunion n, setIntegral_congr_ae hFm (hadd.mono fun ω hω _ ↦ hω),
      integral_add
        ((memLp_two hμ hlamB hlamH (hΔ₁m n) (hfin_set _)).integrable one_le_two).integrableOn
        ((memLp_two hμ hlamB hlamH (hΔ₂m n) (hfin_set _)).integrable one_le_two).integrableOn,
      hgt n, add_zero]
  have hmeas_tendsto :
      Tendsto (fun n : ℕ ↦ (timeChangeProdMeasure P T lamB lamH ν (univ ×ˢ Δ₁ n)).toReal)
        atTop (𝓝 0) := by
    have hrew' (n : ℕ) : Δ₁ n = (univ ×ˢ A) ∩ (Ioc s (r n) ×ˢ univ) := by
      ext ⟨u, z⟩
      simp only [Δ₁, Set.mem_prod, Set.mem_univ, Set.mem_inter_iff, true_and]
      tauto
    simp_rw [hrew']
    exact tendsto_timeChangeProdMeasure_Ioc_zero hfin hst (MeasurableSet.univ.prod hA)
  have hbound (n : ℕ) : |∫ ω in F, μ Δ ω ∂P| ≤
      Real.sqrt ((timeChangeProdMeasure P T lamB lamH ν (univ ×ˢ Δ₁ n)).toReal) := by
    rw [hsplit n]
    have hmem1 := memLp_two hμ hlamB hlamH (hΔ₁m n) (hfin_set (Δ₁ n))
    have hcs := abs_integral_le_integral_abs (f := μ (Δ₁ n)) (μ := P.restrict F)
    have hle_univ : ∫ ω in F, |μ (Δ₁ n) ω| ∂P ≤ ∫ ω, |μ (Δ₁ n) ω| ∂P :=
      setIntegral_le_integral (hmem1.integrable one_le_two).norm
        (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
    have hL2 : ∫ ω, |μ (Δ₁ n) ω| ∂P ≤ Real.sqrt (∫ ω, (μ (Δ₁ n) ω) ^ 2 ∂P) := by
      have h1 := abs_integral_mul_le_sqrt_mul_sqrt hmem1.norm (memLp_const (1 : ℝ))
      rw [abs_of_nonneg (integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) zero_le_one)] at h1
      simpa [sq_abs] using h1
    rw [integral_sq_eq hμ hlamB hlamH (hΔ₁m n) (hfin_set (Δ₁ n))] at hL2
    exact hcs.trans (hle_univ.trans hL2)
  have hlim0 :
      Tendsto
        (fun n : ℕ ↦ Real.sqrt ((timeChangeProdMeasure P T lamB lamH ν (univ ×ˢ Δ₁ n)).toReal))
        atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hmeas_tendsto
  exact abs_nonpos_iff.mp (le_of_tendsto_of_tendsto' tendsto_const_nhds hlim0 hbound)

/-- Orthogonal increments on disjoint space-time cells in `(s, t] × ℝ` against bounded
`𝒢_s`-measurable test random variables: `𝔼[η · μ(Δ₁) · μ(Δ₂)] = 0`. -/
theorem integral_mul_disjoint_Ioc_eq_zero
    (hμ : IsTimeChangedLevyMeasure P T lamB lamH ν μ)
    (hlamB : Measurable (Function.uncurry lamB)) (hlamH : Measurable (Function.uncurry lamH))
    (hfin : IsFiniteMeasure (timeChangeProdMeasure P T lamB lamH ν))
    {s t : ℝ} (hst : s < t) {Δ₁ Δ₂ : Set (ℝ × ℝ)}
    (hΔ₁ : MeasurableSet Δ₁) (hΔ₂ : MeasurableSet Δ₂)
    (hsub₁ : Δ₁ ⊆ Ioc s t ×ˢ univ) (hsub₂ : Δ₂ ⊆ Ioc s t ×ˢ univ)
    (hdisj : Disjoint Δ₁ Δ₂)
    {η : Ω → ℝ}
    (hη_meas : Measurable[initiallyEnlargedMeasureFiltration mΩ T lamB lamH ν μ s] η)
    (hη_bdd : ∃ C : ℝ, ∀ ω, |η ω| ≤ C) :
    ∫ ω, η ω * (μ Δ₁ ω * μ Δ₂ ω) ∂P = 0 := by
  have hfin_set (E : Set (ℝ × ℝ)) : timeChangeProdMeasure P T lamB lamH ν (univ ×ˢ E) < ⊤ :=
    lt_of_le_of_lt (measure_mono (subset_univ _)) (measure_lt_top _ _)
  have hint_prod : Integrable (fun ω ↦ μ Δ₁ ω * μ Δ₂ ω) P :=
    (memLp_two hμ hlamB hlamH hΔ₁ (hfin_set Δ₁)).integrable_mul
      (memLp_two hμ hlamB hlamH hΔ₂ (hfin_set Δ₂))
  refine integral_mul_eq_zero_of_setIntegral_eq_zero
    ((initiallyEnlargedMeasureFiltration mΩ T lamB lamH ν μ).le s)
    hint_prod hη_meas hη_bdd fun F hF ↦ ?_
  have hFm : MeasurableSet F :=
    (initiallyEnlargedMeasureFiltration mΩ T lamB lamH ν μ).le s F hF
  let r : ℕ → ℝ := fun n ↦ s + (t - s) / ((n + 2 : ℕ) : ℝ)
  have hsr (n : ℕ) : s < r n := lt_add_of_pos_right s (by positivity)
  have hrt (n : ℕ) : r n < t := by
    dsimp [r]
    have h2 : (1 : ℝ) < ((n + 2 : ℕ) : ℝ) := by norm_cast; omega
    have : (t - s) / ((n + 2 : ℕ) : ℝ) < t - s := div_lt_self (sub_pos.mpr hst) h2
    linarith
  let A₁ (n : ℕ) : Set (ℝ × ℝ) := Δ₁ ∩ (Ioc s (r n) ×ˢ univ)
  let B₁ (n : ℕ) : Set (ℝ × ℝ) := Δ₁ ∩ (Ioc (r n) t ×ˢ univ)
  let A₂ (n : ℕ) : Set (ℝ × ℝ) := Δ₂ ∩ (Ioc s (r n) ×ˢ univ)
  let B₂ (n : ℕ) : Set (ℝ × ℝ) := Δ₂ ∩ (Ioc (r n) t ×ˢ univ)
  have hA₁m (n : ℕ) : MeasurableSet (A₁ n) := hΔ₁.inter (measurableSet_Ioc.prod MeasurableSet.univ)
  have hB₁m (n : ℕ) : MeasurableSet (B₁ n) := hΔ₁.inter (measurableSet_Ioc.prod MeasurableSet.univ)
  have hA₂m (n : ℕ) : MeasurableSet (A₂ n) := hΔ₂.inter (measurableSet_Ioc.prod MeasurableSet.univ)
  have hB₂m (n : ℕ) : MeasurableSet (B₂ n) := hΔ₂.inter (measurableSet_Ioc.prod MeasurableSet.univ)
  have hunion₁ (n : ℕ) : Δ₁ = A₁ n ∪ B₁ n := by
    ext ⟨u, z⟩
    simp only [A₁, B₁, Set.mem_inter_iff, Set.mem_prod, Set.mem_Ioc, Set.mem_univ, and_true,
      Set.mem_union]
    exact ⟨fun h ↦ if hur : u ≤ r n then Or.inl ⟨h, (hsub₁ h).1.1, hur⟩
      else Or.inr ⟨h, lt_of_not_ge hur, (hsub₁ h).1.2⟩,
      fun h ↦ h.elim And.left And.left⟩
  have hunion₂ (n : ℕ) : Δ₂ = A₂ n ∪ B₂ n := by
    ext ⟨u, z⟩
    simp only [A₂, B₂, Set.mem_inter_iff, Set.mem_prod, Set.mem_Ioc, Set.mem_univ, and_true,
      Set.mem_union]
    exact ⟨fun h ↦ if hur : u ≤ r n then Or.inl ⟨h, (hsub₂ h).1.1, hur⟩
      else Or.inr ⟨h, lt_of_not_ge hur, (hsub₂ h).1.2⟩,
      fun h ↦ h.elim And.left And.left⟩
  have hdisj₁ (n : ℕ) : Disjoint (A₁ n) (B₁ n) := by
    rw [Set.disjoint_left]; intro ⟨u, z⟩ h1 h2; exact not_lt_of_ge h1.2.1.2 h2.2.1.1
  have hdisj₂ (n : ℕ) : Disjoint (A₂ n) (B₂ n) := by
    rw [Set.disjoint_left]; intro ⟨u, z⟩ h1 h2; exact not_lt_of_ge h1.2.1.2 h2.2.1.1
  have hBB0 (n : ℕ) : ∫ ω in F, μ (B₁ n) ω * μ (B₂ n) ω ∂P = 0 := by
    have hint_BB' : Integrable (fun ω ↦ ∏ k : Fin 2, μ (![B₁ n, B₂ n] k) ω) P := by
      have hmul := (memLp_two hμ hlamB hlamH (hB₁m n) (hfin_set _)).integrable_mul
        (memLp_two hμ hlamB hlamH (hB₂m n) (hfin_set _))
      change Integrable (fun ω ↦ μ (B₁ n) ω * μ (B₂ n) ω) P at hmul
      simpa [Fin.prod_univ_two] using hmul
    have h1 := setIntegral_future_prod_eq_zero_of_gt hμ hlamB hlamH hfin (hsr n) (hrt n)
      (by omega : 1 ≤ 2) ![B₁ n, B₂ n]
      (fun k ↦ by fin_cases k <;> simp [hB₁m n, hB₂m n])
      (fun k ↦ by fin_cases k <;> exact Set.inter_subset_right)
      (fun i j hij ↦ by
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · exact hdisj.mono Set.inter_subset_left Set.inter_subset_left
        · exact (hdisj.mono Set.inter_subset_left Set.inter_subset_left).symm
        · exact absurd rfl hij)
      hint_BB' hF
    simpa [Fin.prod_univ_two] using h1
  have hsplit (n : ℕ) : ∫ ω in F, μ Δ₁ ω * μ Δ₂ ω ∂P =
      ∫ ω in F, μ (A₁ n) ω * μ (A₂ n) ω ∂P +
      ∫ ω in F, μ (A₁ n) ω * μ (B₂ n) ω ∂P +
      ∫ ω in F, μ (B₁ n) ω * μ (A₂ n) ω ∂P := by
    have hadd₁ := hμ.ae_add_of_disjoint (hA₁m n) (hB₁m n) (hdisj₁ n)
      (hfin_set (A₁ n)) (hfin_set (B₁ n))
    have hadd₂ := hμ.ae_add_of_disjoint (hA₂m n) (hB₂m n) (hdisj₂ n)
      (hfin_set (A₂ n)) (hfin_set (B₂ n))
    have hAA := ((memLp_two hμ hlamB hlamH (hA₁m n) (hfin_set _)).integrable_mul
      (memLp_two hμ hlamB hlamH (hA₂m n) (hfin_set _))).integrableOn (s := F)
    have hAB := ((memLp_two hμ hlamB hlamH (hA₁m n) (hfin_set _)).integrable_mul
      (memLp_two hμ hlamB hlamH (hB₂m n) (hfin_set _))).integrableOn (s := F)
    have hBA := ((memLp_two hμ hlamB hlamH (hB₁m n) (hfin_set _)).integrable_mul
      (memLp_two hμ hlamB hlamH (hA₂m n) (hfin_set _))).integrableOn (s := F)
    have hBB := ((memLp_two hμ hlamB hlamH (hB₁m n) (hfin_set _)).integrable_mul
      (memLp_two hμ hlamB hlamH (hB₂m n) (hfin_set _))).integrableOn (s := F)
    rw [hunion₁ n, hunion₂ n]
    have hcongr : ∫ ω in F, μ (A₁ n ∪ B₁ n) ω * μ (A₂ n ∪ B₂ n) ω ∂P =
        ∫ ω in F, ((μ (A₁ n) ω * μ (A₂ n) ω + μ (A₁ n) ω * μ (B₂ n) ω) +
          (μ (B₁ n) ω * μ (A₂ n) ω + μ (B₁ n) ω * μ (B₂ n) ω)) ∂P := by
      refine setIntegral_congr_ae hFm ?_
      filter_upwards [hadd₁, hadd₂] with ω h1 h2 _
      rw [h1, h2]; ring
    rw [hcongr,
      integral_add (f := fun ω ↦ μ (A₁ n) ω * μ (A₂ n) ω + μ (A₁ n) ω * μ (B₂ n) ω)
        (g := fun ω ↦ μ (B₁ n) ω * μ (A₂ n) ω + μ (B₁ n) ω * μ (B₂ n) ω)
        (hAA.add hAB) (hBA.add hBB),
      integral_add (f := fun ω ↦ μ (A₁ n) ω * μ (A₂ n) ω)
        (g := fun ω ↦ μ (A₁ n) ω * μ (B₂ n) ω) hAA hAB,
      integral_add (f := fun ω ↦ μ (B₁ n) ω * μ (A₂ n) ω)
        (g := fun ω ↦ μ (B₁ n) ω * μ (B₂ n) ω) hBA hBB,
      hBB0 n, add_zero]
  have hcs_term (E₁ E₂ : Set (ℝ × ℝ)) (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂) :
      |∫ ω in F, μ E₁ ω * μ E₂ ω ∂P| ≤
        Real.sqrt ((timeChangeProdMeasure P T lamB lamH ν (univ ×ˢ E₁)).toReal) *
          Real.sqrt ((timeChangeProdMeasure P T lamB lamH ν (univ ×ˢ E₂)).toReal) := by
    have hm1 := memLp_two hμ hlamB hlamH hE₁ (hfin_set E₁)
    have hm2 := memLp_two hμ hlamB hlamH hE₂ (hfin_set E₂)
    have h1 : |∫ ω in F, μ E₁ ω * μ E₂ ω ∂P| ≤ ∫ ω, |μ E₁ ω| * |μ E₂ ω| ∂P := by
      refine abs_integral_le_integral_abs.trans ?_
      have hrew : (fun ω ↦ |μ E₁ ω * μ E₂ ω|) = fun ω ↦ |μ E₁ ω| * |μ E₂ ω| := by
        ext ω; exact abs_mul _ _
      rw [hrew]
      exact setIntegral_le_integral (hm1.norm.integrable_mul hm2.norm)
        (Filter.Eventually.of_forall fun _ ↦ by positivity)
    have h2 := abs_integral_mul_le_sqrt_mul_sqrt hm1.norm hm2.norm
    rw [abs_of_nonneg (integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))] at h2
    simp only [Real.norm_eq_abs, sq_abs] at h2
    rw [integral_sq_eq hμ hlamB hlamH hE₁ (hfin_set E₁),
      integral_sq_eq hμ hlamB hlamH hE₂ (hfin_set E₂)] at h2
    exact h1.trans h2
  have hle_sum (n : ℕ) : |∫ ω in F, μ Δ₁ ω * μ Δ₂ ω ∂P| ≤
      Real.sqrt ((timeChangeProdMeasure P T lamB lamH ν (univ ×ˢ A₁ n)).toReal) *
        Real.sqrt ((timeChangeProdMeasure P T lamB lamH ν (univ ×ˢ A₂ n)).toReal) +
      Real.sqrt ((timeChangeProdMeasure P T lamB lamH ν (univ ×ˢ A₁ n)).toReal) *
        Real.sqrt ((timeChangeProdMeasure P T lamB lamH ν (univ ×ˢ B₂ n)).toReal) +
      Real.sqrt ((timeChangeProdMeasure P T lamB lamH ν (univ ×ˢ B₁ n)).toReal) *
        Real.sqrt ((timeChangeProdMeasure P T lamB lamH ν (univ ×ˢ A₂ n)).toReal) := by
    rw [hsplit n]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      (hcs_term _ _ (hA₁m n) (hA₂m n)) (hcs_term _ _ (hA₁m n) (hB₂m n))))
      (hcs_term _ _ (hB₁m n) (hA₂m n)))
  have hlim_zero : Tendsto (fun n : ℕ ↦
      Real.sqrt ((timeChangeProdMeasure P T lamB lamH ν (univ ×ˢ A₁ n)).toReal) *
        Real.sqrt ((timeChangeProdMeasure P T lamB lamH ν (univ ×ˢ A₂ n)).toReal) +
      Real.sqrt ((timeChangeProdMeasure P T lamB lamH ν (univ ×ˢ A₁ n)).toReal) *
        Real.sqrt ((timeChangeProdMeasure P T lamB lamH ν (univ ×ˢ B₂ n)).toReal) +
      Real.sqrt ((timeChangeProdMeasure P T lamB lamH ν (univ ×ˢ B₁ n)).toReal) *
        Real.sqrt ((timeChangeProdMeasure P T lamB lamH ν (univ ×ˢ A₂ n)).toReal))
      atTop (𝓝 0) := by
    have hA1 : Tendsto (fun n : ℕ ↦
        Real.sqrt ((timeChangeProdMeasure P T lamB lamH ν (univ ×ˢ A₁ n)).toReal)) atTop (𝓝 0) := by
      simpa [Function.comp_def, A₁, r] using
        (Real.continuous_sqrt.tendsto 0).comp (tendsto_timeChangeProdMeasure_Ioc_zero hfin hst hΔ₁)
    have hA2 : Tendsto (fun n : ℕ ↦
        Real.sqrt ((timeChangeProdMeasure P T lamB lamH ν (univ ×ˢ A₂ n)).toReal)) atTop (𝓝 0) := by
      simpa [Function.comp_def, A₂, r] using
        (Real.continuous_sqrt.tendsto 0).comp (tendsto_timeChangeProdMeasure_Ioc_zero hfin hst hΔ₂)
    have hB_le (Δ₀ : Set (ℝ × ℝ)) (n : ℕ) :
        Real.sqrt ((timeChangeProdMeasure P T lamB lamH ν
          (univ ×ˢ (Δ₀ ∩ (Ioc (r n) t ×ˢ univ)))).toReal) ≤
          Real.sqrt ((timeChangeProdMeasure P T lamB lamH ν (univ ×ˢ Δ₀)).toReal) :=
      Real.sqrt_le_sqrt (ENNReal.toReal_mono (hfin_set Δ₀).ne
        (measure_mono (Set.prod_mono Subset.rfl Set.inter_subset_left)))
    have h1 := hA1.mul hA2; rw [mul_zero] at h1
    have h2_dom : Tendsto (fun n : ℕ ↦
        Real.sqrt ((timeChangeProdMeasure P T lamB lamH ν (univ ×ˢ A₁ n)).toReal) *
          Real.sqrt ((timeChangeProdMeasure P T lamB lamH ν (univ ×ˢ Δ₂)).toReal)) atTop (𝓝 0) := by
      simpa [zero_mul] using
        hA1.mul_const (Real.sqrt ((timeChangeProdMeasure P T lamB lamH ν (univ ×ˢ Δ₂)).toReal))
    have h2 := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2_dom
      (fun _ ↦ by positivity)
      (fun n ↦ mul_le_mul_of_nonneg_left (hB_le Δ₂ n) (Real.sqrt_nonneg _))
    have h3_dom : Tendsto (fun n : ℕ ↦
        Real.sqrt ((timeChangeProdMeasure P T lamB lamH ν (univ ×ˢ Δ₁)).toReal) *
          Real.sqrt ((timeChangeProdMeasure P T lamB lamH ν (univ ×ˢ A₂ n)).toReal))
        atTop (𝓝 0) := by
      simpa [mul_zero] using
        hA2.const_mul (Real.sqrt ((timeChangeProdMeasure P T lamB lamH ν (univ ×ˢ Δ₁)).toReal))
    have h3 := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3_dom
      (fun _ ↦ by positivity)
      (fun n ↦ mul_le_mul_of_nonneg_right (hB_le Δ₁ n) (Real.sqrt_nonneg _))
    simpa using (h1.add h2).add h3
  exact abs_nonpos_iff.mp (le_of_tendsto_of_tendsto' tendsto_const_nhds hlim_zero hle_sum)

end MomentsAndOrthogonality

end IsTimeChangedLevyMeasure

end ProbabilityTheory

