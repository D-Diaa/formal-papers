module

public import PaperLib.Probability.SpinGlassConformalKPZ.RPCOverlap
public import PaperLib.Probability.SpinGlassConformalKPZ.RPCCascade

import TauCeti.MeasureTheory.Measure.FiniteMeasure.Ext

/-!
# Existence of Infinite Ruelle Probability Cascade Overlap Laws

Proves existence `exists_isRPCOverlap_props` of an infinite Ruelle Probability Cascade (RPC)
overlap-array law governed by any Parisi measure `ζ : ParisiMeasure`.
-/

@[expose] public section

open BoundedContinuousFunction Filter Finset MeasureTheory Set
open scoped Topology ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

section RPCExistence

private lemma ite_true_eq {α : Sort*} {P : Prop} [Decidable P] (h : P) (a b : α) :
    (if P then a else b) = a :=
  ite_eq_left_of_eq_true _ _ (eq_true h)

private lemma ite_false_eq {α : Sort*} {P : Prop} [Decidable P] (h : ¬ P) (a b : α) :
    (if P then a else b) = b :=
  ite_eq_right_of_eq_false _ _ (eq_false h)

private lemma unifGrid_mem_Icc (k : ℕ) (r : Fin (k + 1)) :
    unifGrid k r ∈ Set.Icc (-1 : ℝ) 1 := by
  by_cases hk0 : k = 0
  · subst hk0; simp [unifGrid_def]
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have h0 : 0 ≤ unifGrid k r := by
      simp only [unifGrid_def, hk0, ↓reduceIte]; positivity
    have h1 : unifGrid k r ≤ 1 := by
      simpa only [unifGrid_last hk1] using monotone_unifGrid k (Fin.le_last r)
    exact ⟨by linarith, h1⟩

private def depthEvent (n k : ℕ) (d : Fin n → Fin n → Fin (k + 1)) : Set OverlapArray :=
  {Q | ∀ i j : Fin n, overlapCoord i j Q = unifGrid k (d i j)}

private noncomputable def matOfDepth (n k : ℕ) (d : Fin n → Fin n → Fin (k + 1)) :
    Fin n × Fin n → Set.Icc (-1 : ℝ) 1 :=
  fun ij ↦ ⟨unifGrid k (d ij.1 ij.2), unifGrid_mem_Icc k (d ij.1 ij.2)⟩

private lemma isClosed_depthEvent (n k : ℕ) (d : Fin n → Fin n → Fin (k + 1)) :
    IsClosed (depthEvent n k d) := by
  have heq : depthEvent n k d =
      ⋂ i : Fin n, ⋂ j : Fin n, (overlapCoord i j) ⁻¹' {unifGrid k (d i j)} := by
    ext Q; simp [depthEvent]
  exact heq ▸ isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
    isClosed_singleton.preimage (continuous_overlapCoord i j)

private lemma pairwiseDisjoint_depthEvent (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    Pairwise (fun d₁ d₂ : Fin n → Fin n → Fin (k + 1) ↦
      Disjoint (depthEvent n k d₁) (depthEvent n k d₂)) := by
  have hk0 : k ≠ 0 := by omega
  have hinj : Function.Injective (unifGrid k) := by
    intro a b hab
    have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    simp only [unifGrid_def, hk0, ↓reduceIte] at hab
    exact Fin.ext (by exact_mod_cast (div_left_inj₀ hkpos.ne').mp hab)
  intro d₁ d₂ hne
  rw [Set.disjoint_left]
  intro Q h1 h2
  apply hne
  ext i j
  exact congrArg Fin.val (hinj ((h1 i j).symm.trans (h2 i j)))

private lemma grid_subset_iUnion_depthEvent (n k : ℕ) :
    {Q : OverlapArray | ∀ i j : ℕ, overlapCoord i j Q ∈ Set.range (unifGrid k)} ⊆
      ⋃ d : Fin n → Fin n → Fin (k + 1), depthEvent n k d := by
  intro Q hQ
  choose d hd using fun i j : Fin n ↦ hQ i j
  exact Set.mem_iUnion.mpr ⟨d, fun i j ↦ (hd i j).symm⟩

private lemma integral_eq_sum_depthEvent {k : ℕ} (hk : 1 ≤ k)
    {ν : ProbabilityMeasure OverlapArray}
    (hG : (ν : Measure OverlapArray)
      {Q | ∀ i j : ℕ, overlapCoord i j Q ∈ Set.range (unifGrid k)} = 1)
    {n : ℕ} {g : OverlapArray → ℝ} (hg_meas : Measurable g)
    {C : ℝ} (hg_bnd : ∀ Q, |g Q| ≤ C)
    (c : (Fin n → Fin n → Fin (k + 1)) → ℝ)
    (hconst : ∀ d : Fin n → Fin n → Fin (k + 1),
      ∀ Q ∈ depthEvent n k d, g Q = c d) :
    (∫ Q, g Q ∂(ν : Measure OverlapArray)) =
      ∑ d : Fin n → Fin n → Fin (k + 1),
        c d * (ν : Measure OverlapArray).real (depthEvent n k d) := by
  let μ := (ν : Measure OverlapArray)
  let U : Set OverlapArray := ⋃ d : Fin n → Fin n → Fin (k + 1), depthEvent n k d
  have hU_one : μ U = 1 :=
    le_antisymm prob_le_one (hG.symm.le.trans (measure_mono (grid_subset_iUnion_depthEvent n k)))
  have hU_ae : ∀ᵐ Q ∂μ, Q ∈ U :=
    (mem_ae_iff_prob_eq_one (MeasurableSet.iUnion fun d ↦
      (isClosed_depthEvent n k d).measurableSet)).mpr hU_one
  have hdisj := pairwiseDisjoint_depthEvent n hk
  let S : OverlapArray → ℝ := fun Q ↦
    ∑ d : Fin n → Fin n → Fin (k + 1), (depthEvent n k d).indicator (fun _ ↦ c d) Q
  have hae_eq : g =ᵐ[μ] S := by
    filter_upwards [hU_ae] with Q hQ
    obtain ⟨d₀, hd₀⟩ := Set.mem_iUnion.mp hQ
    dsimp only [S]
    rw [Finset.sum_eq_single d₀]
    · rw [Set.indicator_of_mem hd₀, hconst d₀ Q hd₀]
    · intro d _ hne
      have hnot : Q ∉ depthEvent n k d := fun hd ↦
        Set.disjoint_left.mp (hdisj hne) hd hd₀
      rw [Set.indicator_of_notMem hnot]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ d₀))
  have hint_ind (d : Fin n → Fin n → Fin (k + 1)) :
      Integrable ((depthEvent n k d).indicator (fun _ ↦ c d)) μ :=
    (integrable_const (c d)).indicator (isClosed_depthEvent n k d).measurableSet
  have hint_g : Integrable g μ :=
    Integrable.of_bound hg_meas.aestronglyMeasurable C (.of_forall fun Q ↦ by
      rw [Real.norm_eq_abs]; exact hg_bnd Q)
  rw [integral_congr_ae hae_eq, integral_finsetSum _ fun d _ ↦ hint_ind d]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [integral_indicator (isClosed_depthEvent n k d).measurableSet, setIntegral_const,
    smul_eq_mul, mul_comm, measureReal_def]

private lemma discrete_crp_overlap_law_cdf {k : ℕ} (hk : 1 ≤ k) {m : Fin k → ℝ}
    (hm : StrictRuelleWeights m)
    {ν : ProbabilityMeasure OverlapArray}
    (hG : (ν : Measure OverlapArray)
      {Q | ∀ i j : ℕ, overlapCoord i j Q ∈ Set.range (unifGrid k)} = 1)
    (hcrp : ∀ {r : ℕ}, 1 ≤ r → ∀ d : Fin r → Fin r → Fin (k + 1),
      (ν : Measure OverlapArray).real
        {Q | ∀ i j : Fin r, overlapCoord i j Q = unifGrid k (d i j)} =
        crpProb k m Finset.univ d)
    (r : Fin k) :
    (ν : Measure OverlapArray).real
        {Q | overlapCoord 0 1 Q < ((r : ℕ) + 1 : ℝ) / k} = m r := by
  let μ := (ν : Measure OverlapArray)
  have hm_nn : ∀ i : Fin k, 0 ≤ m i ∧ m i ≤ 1 :=
    fun i ↦ ⟨(hm.1 i).1.le, (hm.1 i).2.le⟩
  let A : Set OverlapArray := {Q | overlapCoord 0 1 Q < ((r : ℕ) + 1 : ℝ) / k}
  have hA_meas : MeasurableSet A :=
    (isOpen_lt (continuous_overlapCoord 0 1) continuous_const).measurableSet
  let f : OverlapArray → ℝ := A.indicator (fun _ ↦ 1)
  have hf_meas : Measurable f := measurable_const.indicator hA_meas
  have hf_bnd : ∀ Q, |f Q| ≤ 1 := fun Q ↦ by
    dsimp only [f, Set.indicator]
    split_ifs <;> norm_num
  let c : (Fin 2 → Fin 2 → Fin (k + 1)) → ℝ :=
    fun d ↦ if (d 0 1 : ℕ) < (r : ℕ) + 1 then 1 else 0
  have hconst : ∀ d : Fin 2 → Fin 2 → Fin (k + 1), ∀ Q ∈ depthEvent 2 k d, f Q = c d := by
    intro d Q hQ
    have hk0 : k ≠ 0 := by omega
    have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hq01 : overlapCoord 0 1 Q = unifGrid k (d 0 1) := hQ 0 1
    have heq_lt :
        (overlapCoord 0 1 Q < ((r : ℕ) + 1 : ℝ) / k) ↔ (d 0 1 : ℕ) < (r : ℕ) + 1 := by
      rw [hq01, unifGrid_def]
      simp only [hk0, ↓reduceIte]
      rw [div_lt_div_iff_of_pos_right hkpos]
      exact_mod_cast Iff.rfl
    dsimp only [f, c]
    by_cases hlt : (d 0 1 : ℕ) < (r : ℕ) + 1
    · rw [Set.indicator_of_mem (heq_lt.mpr hlt), ite_true_eq hlt]
    · rw [Set.indicator_of_notMem (fun h ↦ hlt (heq_lt.mp h)), ite_false_eq hlt]
  have hint := integral_eq_sum_depthEvent hk hG hf_meas hf_bnd c hconst
  rw [show ∫ Q, f Q ∂μ = μ.real A by
    rw [integral_indicator hA_meas, setIntegral_const, smul_eq_mul, mul_one, measureReal_def]]
    at hint
  rw [hint]
  have hsum : (∑ d : Fin 2 → Fin 2 → Fin (k + 1), c d * μ.real (depthEvent 2 k d)) =
      ∑ d : Fin 2 → Fin 2 → Fin (k + 1),
        if (d 0 1 : ℕ) < (r : ℕ) + 1 then crpProb k m Finset.univ d else 0 := by
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have hcrp2 := hcrp (r := 2) (by omega) d
    change μ.real (depthEvent 2 k d) = crpProb k m Finset.univ d at hcrp2
    dsimp only [c]; split_ifs
    · rw [one_mul, hcrp2]
    · rw [zero_mul]
  rw [hsum]
  exact crpProb_pair_lt hk hm_nn hm.2.monotone r

private lemma crpProb_insert_eq_at_all {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) {m : Fin k → ℝ}
    (hm : ∀ r, 0 ≤ m r ∧ m r ≤ 1) (hm_mono : Monotone m)
    (d₀ : Fin n → Fin n → Fin (k + 1)) (s : Fin (k + 1)) :
    (∑ d : Fin (n + 1) → Fin (n + 1) → Fin (k + 1),
      if (∀ i j : Fin n, d i.castSucc j.castSucc = d₀ i j) ∧
          d ⟨0, by omega⟩ (Fin.last n) = s then
        crpProb k m Finset.univ d else 0) =
    (1 / (n : ℝ)) * crpProb k m Finset.univ d₀ *
      ((∑ d₂ : Fin 2 → Fin 2 → Fin (k + 1),
          if d₂ 0 1 = s then crpProb k m Finset.univ d₂ else 0) +
        ∑ j : Fin n,
          if j = ⟨0, hn⟩ then 0 else if d₀ ⟨0, hn⟩ j = s then (1 : ℝ) else 0) := by
  by_cases hd₀ : IsUltrametricOn Finset.univ d₀
  · exact crpProb_insert_eq_at hk hn hm hm_mono d₀ hd₀ s
  · have hprob0 : crpProb k m Finset.univ d₀ = 0 := crpProb_of_not_ultrametric m hd₀
    rw [hprob0, mul_zero, zero_mul]
    refine Finset.sum_eq_zero fun d _ ↦ ?_
    by_cases hmatch : (∀ i j : Fin n, d i.castSucc j.castSucc = d₀ i j) ∧
        d ⟨0, by omega⟩ (Fin.last n) = s
    · have hnot : ¬ IsUltrametricOn Finset.univ d := by
        intro hultra
        apply hd₀
        refine ⟨fun u _ v _ ↦ ?_, fun u _ ↦ ?_, fun u _ w _ v _ ↦ ?_⟩
        · rw [← hmatch.1 u v, ← hmatch.1 v u]
          exact hultra.1 _ (Finset.mem_univ _) _ (Finset.mem_univ _)
        · rw [← hmatch.1 u u]
          exact hultra.2.1 _ (Finset.mem_univ _)
        · rw [← hmatch.1 u v, ← hmatch.1 u w, ← hmatch.1 w v]
          exact hultra.2.2 _ (Finset.mem_univ _) _ (Finset.mem_univ _) _ (Finset.mem_univ _)
      rw [ite_true_eq hmatch, crpProb_of_not_ultrametric m hnot]
    · rw [ite_false_eq hmatch]

private lemma discrete_crp_overlap_law_gg {k : ℕ} (hk : 1 ≤ k) {m : Fin k → ℝ}
    (hm : StrictRuelleWeights m)
    {ν : ProbabilityMeasure OverlapArray}
    (hG : (ν : Measure OverlapArray)
      {Q | ∀ i j : ℕ, overlapCoord i j Q ∈ Set.range (unifGrid k)} = 1)
    (hcrp : ∀ {r : ℕ}, 1 ≤ r → ∀ d : Fin r → Fin r → Fin (k + 1),
      (ν : Measure OverlapArray).real
        {Q | ∀ i j : Fin r, overlapCoord i j Q = unifGrid k (d i j)} =
        crpProb k m Finset.univ d) :
    SatisfiesGhirlandaGuerra ν := by
  have hm_nn : ∀ i : Fin k, 0 ≤ m i ∧ m i ≤ 1 :=
    fun i ↦ ⟨(hm.1 i).1.le, (hm.1 i).2.le⟩
  rw [satisfiesGhirlandaGuerra_iff_continuous]
  intro n hn Ψ f
  have hn1 : 1 ≤ n := by omega
  let coord0l (d₀ : Fin n → Fin n → Fin (k + 1)) (ℓ : ℕ) : Fin (k + 1) :=
    d₀ ⟨0, hn1⟩ ⟨ℓ % n, Nat.mod_lt ℓ hn1⟩
  have hΨQ : Continuous (fun Q : OverlapArray ↦ Ψ (overlapPrincipal n Q)) :=
    Ψ.continuous.comp (continuous_pi fun ij ↦ by
      simpa only [overlapPrincipal_apply] using continuous_apply ((ij.1 : ℕ), (ij.2 : ℕ)))
  let CΨ : ℝ := ‖Ψ‖
  let Cf : ℝ := ‖f‖
  have hbnd_Ψ (Q : OverlapArray) : |Ψ (overlapPrincipal n Q)| ≤ CΨ :=
    ContinuousMap.norm_coe_le_norm Ψ _
  have hbnd_f (ℓ : ℕ) (Q : OverlapArray) : |f (Q (0, ℓ))| ≤ Cf :=
    ContinuousMap.norm_coe_le_norm f _
  have hbnd_prod (ℓ : ℕ) (Q : OverlapArray) :
      |Ψ (overlapPrincipal n Q) * f (Q (0, ℓ))| ≤ CΨ * Cf := by
    rw [abs_mul]; exact mul_le_mul (hbnd_Ψ Q) (hbnd_f ℓ Q) (abs_nonneg _) (norm_nonneg _)
  have hint1 :
      (∫ Q, Ψ (overlapPrincipal n Q) * f (Q (0, n)) ∂(ν : Measure OverlapArray)) =
      ∑ d : Fin (n + 1) → Fin (n + 1) → Fin (k + 1),
        (Ψ (matOfDepth n k (fun i j ↦ d i.castSucc j.castSucc)) *
          f ⟨unifGrid k (d ⟨0, by omega⟩ (Fin.last n)), unifGrid_mem_Icc _ _⟩) *
        crpProb k m Finset.univ d := by
    have hconst : ∀ d : Fin (n + 1) → Fin (n + 1) → Fin (k + 1),
        ∀ Q ∈ depthEvent (n + 1) k d,
        Ψ (overlapPrincipal n Q) * f (Q (0, n)) =
        Ψ (matOfDepth n k (fun i j ↦ d i.castSucc j.castSucc)) *
          f ⟨unifGrid k (d ⟨0, by omega⟩ (Fin.last n)), unifGrid_mem_Icc _ _⟩ := by
      intro d Q hQ
      have hprin :
          overlapPrincipal n Q = matOfDepth n k (fun i j ↦ d i.castSucc j.castSucc) := by
        ext ⟨i, j⟩
        simpa [overlapPrincipal_apply, matOfDepth, overlapCoord_apply] using
          hQ i.castSucc j.castSucc
      have h0n : Q (0, n) =
          ⟨unifGrid k (d ⟨0, by omega⟩ (Fin.last n)), unifGrid_mem_Icc _ _⟩ :=
        Subtype.ext (by
          simpa [overlapCoord_apply] using hQ ⟨0, by omega⟩ (Fin.last n))
      rw [hprin, h0n]
    rw [integral_eq_sum_depthEvent (g := fun Q ↦ Ψ (overlapPrincipal n Q) * f (Q (0, n)))
      hk hG (hΨQ.mul (f.continuous.comp (continuous_apply (0, n)))).measurable
      (hbnd_prod n) _ hconst]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have hd := hcrp (r := n + 1) (by omega) d
    change (ν : Measure OverlapArray).real (depthEvent (n + 1) k d) =
      crpProb k m Finset.univ d at hd
    rw [hd]
  have hint_psi : (∫ Q, Ψ (overlapPrincipal n Q) ∂(ν : Measure OverlapArray)) =
      ∑ d₀ : Fin n → Fin n → Fin (k + 1),
        Ψ (matOfDepth n k d₀) * crpProb k m Finset.univ d₀ := by
    have hconst : ∀ d₀ : Fin n → Fin n → Fin (k + 1), ∀ Q ∈ depthEvent n k d₀,
        Ψ (overlapPrincipal n Q) = Ψ (matOfDepth n k d₀) := by
      intro d₀ Q hQ
      have hprin : overlapPrincipal n Q = matOfDepth n k d₀ := by
        ext ⟨i, j⟩
        simpa [overlapPrincipal_apply, matOfDepth, overlapCoord_apply] using hQ i j
      rw [hprin]
    rw [integral_eq_sum_depthEvent (g := fun Q ↦ Ψ (overlapPrincipal n Q))
      hk hG hΨQ.measurable hbnd_Ψ _ hconst]
    refine Finset.sum_congr rfl fun d₀ _ ↦ ?_
    have hd₀ := hcrp hn1 d₀
    change (ν : Measure OverlapArray).real (depthEvent n k d₀) =
      crpProb k m Finset.univ d₀ at hd₀
    rw [hd₀]
  have hint_f : (∫ Q, f (Q (0, 1)) ∂(ν : Measure OverlapArray)) =
      ∑ d₂ : Fin 2 → Fin 2 → Fin (k + 1),
        f ⟨unifGrid k (d₂ 0 1), unifGrid_mem_Icc _ _⟩ * crpProb k m Finset.univ d₂ := by
    have hconst : ∀ d₂ : Fin 2 → Fin 2 → Fin (k + 1), ∀ Q ∈ depthEvent 2 k d₂,
        f (Q (0, 1)) = f ⟨unifGrid k (d₂ 0 1), unifGrid_mem_Icc _ _⟩ := by
      intro d₂ Q hQ
      have h01 : Q (0, 1) = ⟨unifGrid k (d₂ 0 1), unifGrid_mem_Icc _ _⟩ :=
        Subtype.ext (by simpa [overlapCoord_apply] using hQ 0 1)
      rw [h01]
    rw [integral_eq_sum_depthEvent (g := fun Q ↦ f (Q (0, 1))) hk hG
      (f.continuous.comp (continuous_apply (0, 1))).measurable (hbnd_f 1) _ hconst]
    refine Finset.sum_congr rfl fun d₂ _ ↦ ?_
    have hd₂ := hcrp (r := 2) (by omega) d₂
    change (ν : Measure OverlapArray).real (depthEvent 2 k d₂) =
      crpProb k m Finset.univ d₂ at hd₂
    rw [hd₂]
  have hint_ell (ℓ : ℕ) (hℓ : ℓ ∈ Finset.Ico 1 n) :
      (∫ Q, Ψ (overlapPrincipal n Q) * f (Q (0, ℓ)) ∂(ν : Measure OverlapArray)) =
      ∑ d₀ : Fin n → Fin n → Fin (k + 1),
        (Ψ (matOfDepth n k d₀) *
          f ⟨unifGrid k (coord0l d₀ ℓ), unifGrid_mem_Icc _ _⟩) *
        crpProb k m Finset.univ d₀ := by
    have hℓ_lt : ℓ < n := (Finset.mem_Ico.mp hℓ).2
    have hconst : ∀ d₀ : Fin n → Fin n → Fin (k + 1), ∀ Q ∈ depthEvent n k d₀,
        Ψ (overlapPrincipal n Q) * f (Q (0, ℓ)) =
        Ψ (matOfDepth n k d₀) *
          f ⟨unifGrid k (coord0l d₀ ℓ), unifGrid_mem_Icc _ _⟩ := by
      intro d₀ Q hQ
      have hprin : overlapPrincipal n Q = matOfDepth n k d₀ := by
        ext ⟨i, j⟩
        simpa [overlapPrincipal_apply, matOfDepth, overlapCoord_apply] using hQ i j
      have h0l : Q (0, ℓ) =
          ⟨unifGrid k (coord0l d₀ ℓ), unifGrid_mem_Icc _ _⟩ := by
        apply Subtype.ext
        dsimp only [coord0l]
        have hidx : (⟨ℓ % n, Nat.mod_lt ℓ hn1⟩ : Fin n) = ⟨ℓ, hℓ_lt⟩ :=
          Fin.ext (Nat.mod_eq_of_lt hℓ_lt)
        rw [hidx]
        simpa [overlapCoord_apply] using hQ ⟨0, hn1⟩ ⟨ℓ, hℓ_lt⟩
      rw [hprin, h0l]
    rw [integral_eq_sum_depthEvent (g := fun Q ↦ Ψ (overlapPrincipal n Q) * f (Q (0, ℓ)))
      hk hG (hΨQ.mul (f.continuous.comp (continuous_apply (0, ℓ)))).measurable
      (hbnd_prod ℓ) _ hconst]
    refine Finset.sum_congr rfl fun d₀ _ ↦ ?_
    have hd₀ := hcrp hn1 d₀
    change (ν : Measure OverlapArray).real (depthEvent n k d₀) =
      crpProb k m Finset.univ d₀ at hd₀
    rw [hd₀]
  have hgroup :
      (∑ d : Fin (n + 1) → Fin (n + 1) → Fin (k + 1),
        (Ψ (matOfDepth n k (fun i j ↦ d i.castSucc j.castSucc)) *
          f ⟨unifGrid k (d ⟨0, by omega⟩ (Fin.last n)), unifGrid_mem_Icc _ _⟩) *
        crpProb k m Finset.univ d) =
      ∑ d₀ : Fin n → Fin n → Fin (k + 1),
        Ψ (matOfDepth n k d₀) *
          ∑ s : Fin (k + 1), f ⟨unifGrid k s, unifGrid_mem_Icc _ _⟩ *
            (∑ d : Fin (n + 1) → Fin (n + 1) → Fin (k + 1),
              if (∀ i j : Fin n, d i.castSucc j.castSucc = d₀ i j) ∧
                  d ⟨0, by omega⟩ (Fin.last n) = s then
                crpProb k m Finset.univ d else 0) := by
    have hswap : ∀ d : Fin (n + 1) → Fin (n + 1) → Fin (k + 1),
        (Ψ (matOfDepth n k (fun i j ↦ d i.castSucc j.castSucc)) *
          f ⟨unifGrid k (d ⟨0, by omega⟩ (Fin.last n)), unifGrid_mem_Icc _ _⟩) *
        crpProb k m Finset.univ d =
        ∑ d₀ : Fin n → Fin n → Fin (k + 1), ∑ s : Fin (k + 1),
          Ψ (matOfDepth n k d₀) * (f ⟨unifGrid k s, unifGrid_mem_Icc _ _⟩ *
            (if (∀ i j : Fin n, d i.castSucc j.castSucc = d₀ i j) ∧
                d ⟨0, by omega⟩ (Fin.last n) = s then
              crpProb k m Finset.univ d else 0)) := by
      intro d
      rw [Finset.sum_eq_single (fun i j ↦ d i.castSucc j.castSucc)]
      · rw [Finset.sum_eq_single (d ⟨0, by omega⟩ (Fin.last n))]
        · simp [mul_assoc]
        · intro s _ hs
          rw [ite_false_eq (fun h ↦ hs h.2.symm), mul_zero, mul_zero]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
      · intro d₀ _ hd₀
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        rw [ite_false_eq (fun h ↦ hd₀ (funext fun i ↦ funext fun j ↦ (h.1 i j).symm)),
          mul_zero, mul_zero]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    simp_rw [hswap]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₀ _ ↦ ?_
    simp_rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← Finset.mul_sum]
  have hplug :
      (∑ d₀ : Fin n → Fin n → Fin (k + 1),
        Ψ (matOfDepth n k d₀) *
          ∑ s : Fin (k + 1), f ⟨unifGrid k s, unifGrid_mem_Icc _ _⟩ *
            (∑ d : Fin (n + 1) → Fin (n + 1) → Fin (k + 1),
              if (∀ i j : Fin n, d i.castSucc j.castSucc = d₀ i j) ∧
                  d ⟨0, by omega⟩ (Fin.last n) = s then
                crpProb k m Finset.univ d else 0)) =
      (1 / (n : ℝ)) *
        (∑ d₀ : Fin n → Fin n → Fin (k + 1),
          Ψ (matOfDepth n k d₀) * crpProb k m Finset.univ d₀) *
        (∑ d₂ : Fin 2 → Fin 2 → Fin (k + 1),
          f ⟨unifGrid k (d₂ 0 1), unifGrid_mem_Icc _ _⟩ * crpProb k m Finset.univ d₂) +
      (1 / (n : ℝ)) * ∑ ℓ ∈ Finset.Ico 1 n,
        ∑ d₀ : Fin n → Fin n → Fin (k + 1),
          (Ψ (matOfDepth n k d₀) *
            f ⟨unifGrid k (coord0l d₀ ℓ), unifGrid_mem_Icc _ _⟩) *
          crpProb k m Finset.univ d₀ := by
    have hinner (d₀ : Fin n → Fin n → Fin (k + 1)) :
        (∑ s : Fin (k + 1), f ⟨unifGrid k s, unifGrid_mem_Icc _ _⟩ *
          (∑ d : Fin (n + 1) → Fin (n + 1) → Fin (k + 1),
            if (∀ i j : Fin n, d i.castSucc j.castSucc = d₀ i j) ∧
                d ⟨0, by omega⟩ (Fin.last n) = s then
              crpProb k m Finset.univ d else 0)) =
        (1 / (n : ℝ)) * crpProb k m Finset.univ d₀ *
          ((∑ d₂ : Fin 2 → Fin 2 → Fin (k + 1),
              f ⟨unifGrid k (d₂ 0 1), unifGrid_mem_Icc _ _⟩ * crpProb k m Finset.univ d₂) +
            ∑ j : Fin n,
              if j = ⟨0, hn1⟩ then 0
              else f ⟨unifGrid k (d₀ ⟨0, hn1⟩ j), unifGrid_mem_Icc _ _⟩) := by
      simp_rw [crpProb_insert_eq_at_all hk hn1 hm_nn hm.2.monotone d₀, mul_add]
      rw [Finset.sum_add_distrib]
      have hterm1 :
          (∑ s : Fin (k + 1),
            f ⟨unifGrid k s, unifGrid_mem_Icc _ _⟩ *
              ((1 / (n : ℝ)) * crpProb k m Finset.univ d₀ *
                ∑ d₂ : Fin 2 → Fin 2 → Fin (k + 1),
                  if d₂ 0 1 = s then crpProb k m Finset.univ d₂ else 0)) =
          (1 / (n : ℝ)) * crpProb k m Finset.univ d₀ *
            ∑ d₂ : Fin 2 → Fin 2 → Fin (k + 1),
              f ⟨unifGrid k (d₂ 0 1), unifGrid_mem_Icc _ _⟩ *
                crpProb k m Finset.univ d₂ := by
        have hswap1 : ∀ s : Fin (k + 1),
            f ⟨unifGrid k s, unifGrid_mem_Icc _ _⟩ *
              ((1 / (n : ℝ)) * crpProb k m Finset.univ d₀ *
                ∑ d₂ : Fin 2 → Fin 2 → Fin (k + 1),
                  if d₂ 0 1 = s then crpProb k m Finset.univ d₂ else 0) =
            (1 / (n : ℝ)) * crpProb k m Finset.univ d₀ *
              ∑ d₂ : Fin 2 → Fin 2 → Fin (k + 1),
                if d₂ 0 1 = s then
                  f ⟨unifGrid k (d₂ 0 1), unifGrid_mem_Icc _ _⟩ * crpProb k m Finset.univ d₂
                else 0 := fun s ↦ by
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d₂ _ ↦ ?_
          split_ifs with h <;> simp [h, mul_comm, mul_left_comm, mul_assoc]
        simp_rw [hswap1]
        rw [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d₂ _ ↦ ?_
        rw [Finset.sum_eq_single (d₂ 0 1)]
        · simp
        · intro s _ hs; simp [hs.symm]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
      have hterm2 :
          (∑ s : Fin (k + 1),
            f ⟨unifGrid k s, unifGrid_mem_Icc _ _⟩ *
              ((1 / (n : ℝ)) * crpProb k m Finset.univ d₀ *
                ∑ j : Fin n,
                  if j = ⟨0, hn1⟩ then 0
                  else if d₀ ⟨0, hn1⟩ j = s then (1 : ℝ) else 0)) =
          (1 / (n : ℝ)) * crpProb k m Finset.univ d₀ *
            ∑ j : Fin n,
              if j = ⟨0, hn1⟩ then 0
              else f ⟨unifGrid k (d₀ ⟨0, hn1⟩ j), unifGrid_mem_Icc _ _⟩ := by
        have hswap2 : ∀ s : Fin (k + 1),
            f ⟨unifGrid k s, unifGrid_mem_Icc _ _⟩ *
              ((1 / (n : ℝ)) * crpProb k m Finset.univ d₀ *
                ∑ j : Fin n,
                  if j = ⟨0, hn1⟩ then 0
                  else if d₀ ⟨0, hn1⟩ j = s then (1 : ℝ) else 0) =
            (1 / (n : ℝ)) * crpProb k m Finset.univ d₀ *
              ∑ j : Fin n,
                if j = ⟨0, hn1⟩ then 0
                else if d₀ ⟨0, hn1⟩ j = s then
                  f ⟨unifGrid k s, unifGrid_mem_Icc _ _⟩ else 0 :=
          fun s ↦ by
            simp only [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            split_ifs <;> ring
        simp_rw [hswap2]
        rw [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : j = ⟨0, hn1⟩
        · simp [hj]
        · simp only [hj, ↓reduceIte]
          rw [Finset.sum_eq_single (d₀ ⟨0, hn1⟩ j)]
          · simp
          · intro s _ hs; simp [hs.symm]
          · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
      rw [hterm1, hterm2]
    have hlhs :
        (∑ d₀ : Fin n → Fin n → Fin (k + 1),
          Ψ (matOfDepth n k d₀) *
            ∑ s : Fin (k + 1), f ⟨unifGrid k s, unifGrid_mem_Icc _ _⟩ *
              (∑ d : Fin (n + 1) → Fin (n + 1) → Fin (k + 1),
                if (∀ i j : Fin n, d i.castSucc j.castSucc = d₀ i j) ∧
                    d ⟨0, by omega⟩ (Fin.last n) = s then
                  crpProb k m Finset.univ d else 0)) =
        (1 / (n : ℝ)) *
          (∑ d₀ : Fin n → Fin n → Fin (k + 1),
            Ψ (matOfDepth n k d₀) * crpProb k m Finset.univ d₀) *
          (∑ d₂ : Fin 2 → Fin 2 → Fin (k + 1),
            f ⟨unifGrid k (d₂ 0 1), unifGrid_mem_Icc _ _⟩ * crpProb k m Finset.univ d₂) +
        (1 / (n : ℝ)) *
          ∑ d₀ : Fin n → Fin n → Fin (k + 1),
            Ψ (matOfDepth n k d₀) * crpProb k m Finset.univ d₀ *
              ∑ j : Fin n,
                if j = ⟨0, hn1⟩ then 0
                else f ⟨unifGrid k (d₀ ⟨0, hn1⟩ j), unifGrid_mem_Icc _ _⟩ := by
      simp_rw [hinner, mul_add, Finset.sum_add_distrib]
      congr 1
      · rw [show (∑ d₀ : Fin n → Fin n → Fin (k + 1),
              Ψ (matOfDepth n k d₀) * ((1 / (n : ℝ)) * crpProb k m Finset.univ d₀ *
                ∑ d₂ : Fin 2 → Fin 2 → Fin (k + 1),
                  f ⟨unifGrid k (d₂ 0 1), unifGrid_mem_Icc _ _⟩ *
                    crpProb k m Finset.univ d₂)) =
            ∑ d₀ : Fin n → Fin n → Fin (k + 1),
              ((1 / (n : ℝ)) * (Ψ (matOfDepth n k d₀) * crpProb k m Finset.univ d₀)) *
                ∑ d₂ : Fin 2 → Fin 2 → Fin (k + 1),
                  f ⟨unifGrid k (d₂ 0 1), unifGrid_mem_Icc _ _⟩ *
                    crpProb k m Finset.univ d₂ from
            Finset.sum_congr rfl fun d₀ _ ↦ by ring, ← Finset.sum_mul, ← Finset.mul_sum]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d₀ _ ↦ by ring
    rw [hlhs]
    congr 1
    congr 1
    let eIco : Finset.Ico 1 n ≃ ↥((Finset.univ : Finset (Fin n)).erase ⟨0, hn1⟩) :=
      { toFun := fun ℓ ↦ ⟨⟨ℓ.1, (Finset.mem_Ico.mp ℓ.2).2⟩, Finset.mem_erase.mpr
          ⟨fun h ↦ by
            have := congrArg Fin.val h
            have h1 := (Finset.mem_Ico.mp ℓ.2).1
            dsimp at this; omega, Finset.mem_univ _⟩⟩
        invFun := fun j ↦ ⟨j.1.1, Finset.mem_Ico.mpr ⟨by
          rcases Nat.eq_zero_or_pos j.1.1 with hz | hp
          · exfalso; exact (Finset.mem_erase.mp j.2).1 (Fin.ext hz)
          · exact hp, j.1.2⟩⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
    have hj_sum (d₀ : Fin n → Fin n → Fin (k + 1)) :
        (Ψ (matOfDepth n k d₀) * crpProb k m Finset.univ d₀ *
          ∑ j : Fin n,
            if j = ⟨0, hn1⟩ then 0
            else f ⟨unifGrid k (d₀ ⟨0, hn1⟩ j), unifGrid_mem_Icc _ _⟩) =
        ∑ ℓ ∈ Finset.Ico 1 n,
          (Ψ (matOfDepth n k d₀) *
            f ⟨unifGrid k (coord0l d₀ ℓ), unifGrid_mem_Icc _ _⟩) *
            crpProb k m Finset.univ d₀ := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, hn1⟩ : Fin n))]
      simp only [↓reduceIte, zero_add, Finset.mul_sum]
      rw [← Finset.sum_coe_sort ((Finset.univ : Finset (Fin n)).erase ⟨0, hn1⟩),
        ← Finset.sum_coe_sort (Finset.Ico 1 n)]
      symm
      refine Fintype.sum_equiv eIco _ _ fun ℓ ↦ ?_
      have hℓ_ne : (eIco ℓ).1 ≠ ⟨0, hn1⟩ := (Finset.mem_erase.mp (eIco ℓ).2).1
      rw [ite_false_eq hℓ_ne]
      have hcoord : coord0l d₀ ℓ.1 = d₀ ⟨0, hn1⟩ (eIco ℓ).1 := by
        dsimp only [coord0l, eIco]
        have hlt : ℓ.1 < n := (Finset.mem_Ico.mp ℓ.2).2
        simp [Nat.mod_eq_of_lt hlt]
      rw [hcoord]
      ring
    simp_rw [hj_sum]
    exact Finset.sum_comm
  rw [ghirlandaGuerraDefect_def, hint1, hint_psi, hint_f]
  have hsum_ell :
      (∑ ℓ ∈ Finset.Ico 1 n,
        ∫ Q, Ψ (overlapPrincipal n Q) * f (Q (0, ℓ)) ∂(ν : Measure OverlapArray)) =
      ∑ ℓ ∈ Finset.Ico 1 n, ∑ d₀ : Fin n → Fin n → Fin (k + 1),
        (Ψ (matOfDepth n k d₀) *
          f ⟨unifGrid k (coord0l d₀ ℓ), unifGrid_mem_Icc _ _⟩) *
        crpProb k m Finset.univ d₀ :=
    Finset.sum_congr rfl fun ℓ hℓ ↦ hint_ell ℓ hℓ
  rw [hsum_ell, hgroup, hplug]
  ring

private noncomputable def approxWeights (ζ : ParisiMeasure) (k : ℕ) (_hk : 1 ≤ k) :
    Fin k → ℝ :=
  fun r ↦
    ((k : ℝ) / ((k : ℝ) + 2)) *
      (ζ : Measure (Set.Icc (0 : ℝ) 1)).real
        {q : Set.Icc (0 : ℝ) 1 | (q : ℝ) < ((r : ℕ) + 1 : ℝ) / k} +
      ((r : ℕ) + 1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 2))

private lemma strictRuelleWeights_approxWeights (ζ : ParisiMeasure) {k : ℕ} (hk : 1 ≤ k) :
    StrictRuelleWeights (approxWeights ζ k hk) := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  refine ⟨fun r ↦ ?_, fun r₁ r₂ hr ↦ ?_⟩
  · dsimp only [approxWeights]
    have hnn : 0 ≤ (ζ : Measure (Set.Icc (0 : ℝ) 1)).real
        {q : Set.Icc (0 : ℝ) 1 | (q : ℝ) < ((r : ℕ) + 1 : ℝ) / k} := measureReal_nonneg
    have hle : (ζ : Measure (Set.Icc (0 : ℝ) 1)).real
        {q : Set.Icc (0 : ℝ) 1 | (q : ℝ) < ((r : ℕ) + 1 : ℝ) / k} ≤ 1 :=
      measureReal_le_one
    have hrk : ((r : ℕ) + 1 : ℝ) ≤ k := by exact_mod_cast r.isLt
    have hlo : 0 < ((r : ℕ) + 1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 2)) := by positivity
    have hmul_nn : 0 ≤ ((k : ℝ) / ((k : ℝ) + 2)) *
        (ζ : Measure (Set.Icc (0 : ℝ) 1)).real
          {q : Set.Icc (0 : ℝ) 1 | (q : ℝ) < ((r : ℕ) + 1 : ℝ) / k} :=
      mul_nonneg (by positivity) hnn
    have hhi : ((k : ℝ) / ((k : ℝ) + 2)) * 1 +
        (k : ℝ) / ((k : ℝ) * ((k : ℝ) + 2)) < 1 := by
      have h1 : (k : ℝ) / ((k : ℝ) * ((k : ℝ) + 2)) = 1 / ((k : ℝ) + 2) := by
        field_simp [hkpos.ne']
      rw [mul_one, h1]
      rw [← add_div, div_lt_one (by positivity)]
      linarith
    refine ⟨by linarith, lt_of_le_of_lt ?_ hhi⟩
    exact add_le_add (mul_le_mul_of_nonneg_left hle (by positivity))
      (div_le_div_of_nonneg_right hrk (by positivity))
  · dsimp only [approxWeights]
    have hsub : {q : Set.Icc (0 : ℝ) 1 | (q : ℝ) < ((r₁ : ℕ) + 1 : ℝ) / k} ⊆
        {q : Set.Icc (0 : ℝ) 1 | (q : ℝ) < ((r₂ : ℕ) + 1 : ℝ) / k} := fun q hq ↦ by
      refine lt_of_lt_of_le (Set.mem_ofPred.mp hq) ?_
      exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hr.le) hkpos.le
    have hmono : (ζ : Measure (Set.Icc (0 : ℝ) 1)).real
        {q : Set.Icc (0 : ℝ) 1 | (q : ℝ) < ((r₁ : ℕ) + 1 : ℝ) / k} ≤
        (ζ : Measure (Set.Icc (0 : ℝ) 1)).real
          {q : Set.Icc (0 : ℝ) 1 | (q : ℝ) < ((r₂ : ℕ) + 1 : ℝ) / k} :=
      measureReal_mono hsub
    have hlt_r : ((r₁ : ℕ) + 1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 2)) <
        ((r₂ : ℕ) + 1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 2)) :=
      div_lt_div_of_pos_right (by exact_mod_cast Nat.succ_lt_succ hr) (by positivity)
    exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hmono (by positivity)) hlt_r

private lemma abs_approxWeights_sub_le (ζ : ParisiMeasure) {k : ℕ} (hk : 1 ≤ k) (r : Fin k) :
    |approxWeights ζ k hk r -
      (ζ : Measure (Set.Icc (0 : ℝ) 1)).real
        {q : Set.Icc (0 : ℝ) 1 | (q : ℝ) < ((r : ℕ) + 1 : ℝ) / k}| ≤
      2 / ((k : ℝ) + 2) := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let F := (ζ : Measure (Set.Icc (0 : ℝ) 1)).real
    {q : Set.Icc (0 : ℝ) 1 | (q : ℝ) < ((r : ℕ) + 1 : ℝ) / k}
  have hF0 : 0 ≤ F := measureReal_nonneg
  have hF1 : F ≤ 1 := measureReal_le_one
  have hrk0 : 0 ≤ ((r : ℕ) + 1 : ℝ) / k := by positivity
  have hrk1 : ((r : ℕ) + 1 : ℝ) / k ≤ 1 := by
    rw [div_le_one hkpos]; exact_mod_cast r.isLt
  have heq : approxWeights ζ k hk r - F =
      (((-2 : ℝ) * F + ((r : ℕ) + 1 : ℝ) / k)) / ((k : ℝ) + 2) := by
    dsimp only [approxWeights, F]
    field_simp [hkpos.ne', (by positivity : (0 : ℝ) < (k : ℝ) + 2).ne']
    ring
  rw [heq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 2)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [abs_le]
  constructor <;> linarith

private lemma abs_pow_sub_pow_le {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (m : ℕ) :
    |a ^ m - b ^ m| ≤ (m : ℝ) * |a - b| := by
  induction m with
  | zero => simp
  | succ m ih =>
    have ha_pow : a ^ m ≤ 1 := pow_le_one₀ ha0 ha1
    have hb_pow : b ^ m ≤ 1 := pow_le_one₀ hb0 hb1
    have heq : a ^ (m + 1) - b ^ (m + 1) = a * (a ^ m - b ^ m) + (a - b) * b ^ m := by ring
    rw [heq]
    calc |a * (a ^ m - b ^ m) + (a - b) * b ^ m|
        ≤ |a * (a ^ m - b ^ m)| + |(a - b) * b ^ m| := abs_add_le _ _
      _ = |a| * |a ^ m - b ^ m| + |a - b| * |b ^ m| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * ((m : ℝ) * |a - b|) + |a - b| * 1 := by
          gcongr
          · rw [abs_of_nonneg ha0]; exact ha1
          · rw [abs_of_nonneg (pow_nonneg hb0 _)]; exact hb_pow
      _ = ((m + 1 : ℕ) : ℝ) * |a - b| := by push_cast; ring

private lemma stepApprox_pow_close {k : ℕ} (hk : 1 ≤ k) (m : ℕ) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |x ^ m -
      (1 - ∑ r : Fin k,
        ((((r : ℕ) + 1 : ℝ) / k) ^ m - (((r : ℕ) : ℝ) / k) ^ m) *
          (if x < ((r : ℕ) + 1 : ℝ) / k then 1 else 0))| ≤
      (m : ℝ) / k := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  by_cases hx_one : x = 1
  · subst hx_one
    have hzero : (∑ r : Fin k,
        ((((r : ℕ) + 1 : ℝ) / k) ^ m - (((r : ℕ) : ℝ) / k) ^ m) *
          (if (1 : ℝ) < ((r : ℕ) + 1 : ℝ) / k then 1 else 0)) = 0 := by
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      have hle : ((r : ℕ) + 1 : ℝ) / k ≤ 1 := by
        rw [div_le_one hkpos]; exact_mod_cast r.isLt
      simp [not_lt.mpr hle]
    rw [hzero, sub_zero, one_pow, sub_self, abs_zero]
    positivity
  · have hx_lt : x < 1 := lt_of_le_of_ne hx1 hx_one
    let s : ℕ := Nat.floor (x * k)
    have hs_le : (s : ℝ) ≤ x * k := Nat.floor_le (mul_nonneg hx0 hkpos.le)
    have hlt_succ : x * k < (s : ℝ) + 1 := Nat.lt_floor_add_one (x * k)
    have hs_lt_k : s < k := by
      have : (s : ℝ) < k := lt_of_le_of_lt hs_le ((mul_lt_iff_lt_one_left hkpos).mpr hx_lt)
      exact_mod_cast this
    have hlt_iff (r : Fin k) : x < ((r : ℕ) + 1 : ℝ) / k ↔ s ≤ r.1 := by
      rw [lt_div_iff₀ hkpos]
      constructor
      · intro h
        have hlt_r : (s : ℝ) < (r : ℕ) + 1 := lt_of_le_of_lt hs_le h
        have hnat : s < r.1 + 1 := by exact_mod_cast hlt_r
        omega
      · intro h
        have hle_r : (s : ℝ) + 1 ≤ (r : ℕ) + 1 := by exact_mod_cast Nat.succ_le_succ h
        exact lt_of_lt_of_le hlt_succ hle_r
    let a : ℕ → ℝ := fun j ↦ ((j : ℝ) / k) ^ m
    have hsum_eq :
        (∑ r : Fin k, (a (r.1 + 1) - a r.1) * (if x < ((r : ℕ) + 1 : ℝ) / k then 1 else 0)) =
        ∑ r ∈ Finset.Ico s k, (a (r + 1) - a r) := by
      simp_rw [mul_ite, mul_one, mul_zero]
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun r _ ↦ r.1) (fun r hr ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
        (fun r hr ↦ ?_) (fun _ _ ↦ rfl)
      · exact Finset.mem_Ico.mpr ⟨(hlt_iff r).mp (Finset.mem_filter.mp hr).2, r.isLt⟩
      · exact ⟨⟨r, (Finset.mem_Ico.mp hr).2⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (hlt_iff ⟨r, (Finset.mem_Ico.mp hr).2⟩).mpr
            (Finset.mem_Ico.mp hr).1⟩, rfl⟩
    have htel : ∑ r ∈ Finset.Ico s k, (a (r + 1) - a r) = a k - a s :=
      Finset.sum_Ico_sub a hs_lt_k.le
    have hak : a k = 1 := by
      dsimp only [a]; rw [div_self hkpos.ne', one_pow]
    have hcast :
        (∑ r : Fin k,
          ((((r : ℕ) + 1 : ℝ) / k) ^ m - (((r : ℕ) : ℝ) / k) ^ m) *
            (if x < ((r : ℕ) + 1 : ℝ) / k then 1 else 0)) =
        ∑ r : Fin k, (a (r.1 + 1) - a r.1) *
          (if x < ((r : ℕ) + 1 : ℝ) / k then 1 else 0) := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      dsimp only [a]; push_cast; rfl
    have hval :
        (1 - ∑ r : Fin k,
          ((((r : ℕ) + 1 : ℝ) / k) ^ m - (((r : ℕ) : ℝ) / k) ^ m) *
            (if x < ((r : ℕ) + 1 : ℝ) / k then 1 else 0)) = ((s : ℝ) / k) ^ m := by
      rw [hcast, hsum_eq, htel, hak]
      dsimp only [a]; ring
    rw [hval]
    have hs0 : 0 ≤ (s : ℝ) / k := by positivity
    have hs1 : (s : ℝ) / k ≤ 1 := by
      rw [div_le_one hkpos]; exact_mod_cast hs_lt_k.le
    have hdist : |x - (s : ℝ) / k| ≤ 1 / k := by
      have hx_ge : (s : ℝ) / k ≤ x := (div_le_iff₀ hkpos).mpr hs_le
      have hx_lt' : x < (s : ℝ) / k + 1 / k := by
        rw [← add_div, lt_div_iff₀ hkpos]; exact hlt_succ
      rw [abs_of_nonneg (sub_nonneg.mpr hx_ge)]
      linarith
    calc |x ^ m - ((s : ℝ) / k) ^ m|
        ≤ (m : ℝ) * |x - (s : ℝ) / k| := abs_pow_sub_pow_le hx0 hx1 hs0 hs1 m
      _ ≤ (m : ℝ) * (1 / k) := mul_le_mul_of_nonneg_left hdist (by positivity)
      _ = (m : ℝ) / k := by ring

/-- Every Parisi measure `ζ : ParisiMeasure` governs at least one infinite Ruelle Probability
Cascade (RPC) overlap-array law `νStar`. -/
theorem exists_isRPCOverlap_props (ζ : ParisiMeasure) :
    ∃ νStar : ProbabilityMeasure OverlapArray,
      IsReplicaOverlapLaw νStar ∧
      (νStar : Measure OverlapArray) unitPsdOverlapCone = 1 ∧
      HasUltrametricSupport νStar ∧
      SatisfiesGhirlandaGuerra νStar ∧
      (∀ᵐ Q ∂(νStar : Measure OverlapArray), 0 ≤ overlapCoord 0 1 Q) ∧
      (νStar : Measure OverlapArray).map (overlapCoord 0 1) =
        (ζ : Measure (Set.Icc (0 : ℝ) 1)).map (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) := by
  have hseq : ∀ n : ℕ, ∃ ν : ProbabilityMeasure OverlapArray,
      IsReplicaOverlapLaw ν ∧
      (ν : Measure OverlapArray) unitPsdOverlapCone = 1 ∧
      HasUltrametricSupport ν ∧
      SatisfiesGhirlandaGuerra ν ∧
      (ν : Measure OverlapArray) {Q | 0 ≤ overlapCoord 0 1 Q} = 1 ∧
      ∀ r : Fin (n + 1),
        (ν : Measure OverlapArray).real
          {Q | overlapCoord 0 1 Q < ((r : ℕ) + 1 : ℝ) / (n + 1)} =
          approxWeights ζ (n + 1) (Nat.zero_lt_succ n) r := fun n ↦ by
    have hk : 1 ≤ n + 1 := Nat.zero_lt_succ n
    have hm := strictRuelleWeights_approxWeights ζ hk
    obtain ⟨ν, hrep, hunit, hultra, hG, hpos, hcrp⟩ :=
      exists_discrete_crp_overlap_law hk hm
    have hgg := discrete_crp_overlap_law_gg hk hm hG hcrp
    have hcdf := fun r ↦ discrete_crp_overlap_law_cdf hk hm hG hcrp r
    refine ⟨ν, hrep, hunit, hultra, hgg, hpos, fun r ↦ ?_⟩
    simpa only [Nat.cast_add, Nat.cast_one] using hcdf r
  choose μs hprops using hseq
  obtain ⟨νStar, φ, hφ_strict, hlim⟩ :=
    exists_subseq_tendsto_probabilityMeasure_overlapArray μs
  have hrep : IsReplicaOverlapLaw νStar :=
    isReplicaOverlapLaw_of_tendsto hlim fun t ↦ (hprops (φ t)).1
  have hunit : (νStar : Measure OverlapArray) unitPsdOverlapCone = 1 :=
    unitPsdOverlapCone_measure_eq_one_of_tendsto hlim fun t ↦ (hprops (φ t)).2.1
  have hultra : HasUltrametricSupport νStar :=
    hasUltrametricSupport_of_tendsto hlim fun t ↦ (hprops (φ t)).2.2.1
  have hgg : SatisfiesGhirlandaGuerra νStar :=
    satisfiesGhirlandaGuerra_of_tendsto hlim fun t ↦ (hprops (φ t)).2.2.2.1
  have hpos_closed : IsClosed ({Q : OverlapArray | 0 ≤ overlapCoord 0 1 Q}) :=
    isClosed_le continuous_const (continuous_overlapCoord 0 1)
  have hpos_one : (νStar : Measure OverlapArray) {Q | 0 ≤ overlapCoord 0 1 Q} = 1 :=
    measure_closed_eq_one_of_tendsto_overlapArray hlim hpos_closed
      fun t ↦ (hprops (φ t)).2.2.2.2.1
  have hpos_ae : ∀ᵐ Q ∂(νStar : Measure OverlapArray), 0 ≤ overlapCoord 0 1 Q :=
    (mem_ae_iff_prob_eq_one hpos_closed.measurableSet).mpr hpos_one
  have hunit_ae_one : ∀ᵐ Q ∂(νStar : Measure OverlapArray), overlapCoord 0 1 Q ≤ 1 :=
    .of_forall fun Q ↦ by rw [overlapCoord_apply]; exact (Q (0, 1)).2.2
  let clamp01 : OverlapArray → Set.Icc (0 : ℝ) 1 :=
    fun Q ↦ ⟨max 0 (min 1 (overlapCoord 0 1 Q)),
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩
  have hclamp_cont : Continuous clamp01 :=
    Continuous.subtype_mk
      (continuous_const.max (continuous_const.min (continuous_overlapCoord 0 1))) _
  let ζStar : ParisiMeasure :=
    ⟨(νStar : Measure OverlapArray).map clamp01,
      ⟨by rw [Measure.map_apply hclamp_cont.measurable MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩⟩
  have hmom_eq (m : ℕ) :
      ∫ q : Set.Icc (0 : ℝ) 1, (q : ℝ) ^ m ∂(ζStar : Measure (Set.Icc (0 : ℝ) 1)) =
      ∫ q : Set.Icc (0 : ℝ) 1, (q : ℝ) ^ m ∂(ζ : Measure (Set.Icc (0 : ℝ) 1)) := by
    have hLHS_eq :
        (∫ q : Set.Icc (0 : ℝ) 1, (q : ℝ) ^ m ∂(ζStar : Measure (Set.Icc (0 : ℝ) 1))) =
        ∫ Q, (overlapCoord 0 1 Q) ^ m ∂(νStar : Measure OverlapArray) := by
      dsimp only [ζStar]
      rw [ProbabilityMeasure.coe_mk, integral_map hclamp_cont.measurable.aemeasurable
        (by fun_prop : AEStronglyMeasurable (fun q : Set.Icc (0 : ℝ) 1 ↦ (q : ℝ) ^ m) _)]
      refine integral_congr_ae ?_
      filter_upwards [hpos_ae, hunit_ae_one] with Q h0 h1
      dsimp only [clamp01]
      rw [min_eq_right h1, max_eq_right h0]
    let fm : OverlapArray →ᵇ ℝ :=
      mkOfCompact ⟨fun Q ↦ (overlapCoord 0 1 Q) ^ m, (continuous_overlapCoord 0 1).pow m⟩
    have hlim_m :
        Tendsto (fun t ↦ ∫ Q, (overlapCoord 0 1 Q) ^ m ∂(μs (φ t) : Measure OverlapArray))
          atTop (𝓝 (∫ Q, (overlapCoord 0 1 Q) ^ m ∂(νStar : Measure OverlapArray))) := by
      simpa only [Function.comp_apply, fm, mkOfCompact_apply, ContinuousMap.coe_mk] using
        (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim) fm
    have hdiff_lim :
        Tendsto (fun n : ℕ ↦
          |(∫ Q, (overlapCoord 0 1 Q) ^ m ∂(μs n : Measure OverlapArray)) -
            ∫ q : Set.Icc (0 : ℝ) 1, (q : ℝ) ^ m ∂(ζ : Measure (Set.Icc (0 : ℝ) 1))|)
          atTop (𝓝 0) := by
      have hbound (n : ℕ) :
          |(∫ Q, (overlapCoord 0 1 Q) ^ m ∂(μs n : Measure OverlapArray)) -
            ∫ q : Set.Icc (0 : ℝ) 1, (q : ℝ) ^ m ∂(ζ : Measure (Set.Icc (0 : ℝ) 1))| ≤
          2 * ((m : ℝ) / ((n : ℝ) + 1)) + 2 / ((n : ℝ) + 3) := by
        let k := n + 1
        have hk : 1 ≤ k := Nat.succ_pos n
        let g : ℝ → ℝ := fun x ↦ 1 - ∑ r : Fin k,
          ((((r : ℕ) + 1 : ℝ) / k) ^ m - (((r : ℕ) : ℝ) / k) ^ m) *
            (if x < ((r : ℕ) + 1 : ℝ) / k then 1 else 0)
        have hg_meas : Measurable g := by
          refine measurable_const.sub (Finset.measurable_sum Finset.univ fun r _ ↦ ?_)
          exact measurable_const.mul
            (Measurable.ite (measurableSet_Iio) measurable_const measurable_const)
        have hstep_bnd : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → |g x| ≤ 1 := fun x hx0 hx1 ↦ by
          have h1 := stepApprox_pow_close hk m hx0 hx1
          have hx_le : |x ^ m| ≤ 1 := by
            rw [abs_of_nonneg (pow_nonneg hx0 _)]; exact pow_le_one₀ hx0 hx1
          have hsum_nn : 0 ≤ ∑ r : Fin k,
              ((((r : ℕ) + 1 : ℝ) / k) ^ m - (((r : ℕ) : ℝ) / k) ^ m) *
                (if x < ((r : ℕ) + 1 : ℝ) / k then 1 else 0) :=
            Finset.sum_nonneg fun r _ ↦ mul_nonneg (sub_nonneg.mpr
              (pow_le_pow_left₀ (by positivity)
                (div_le_div_of_nonneg_right (by linarith) (by positivity)) _))
              (by split_ifs <;> norm_num)
          have hsum_le : (∑ r : Fin k,
              ((((r : ℕ) + 1 : ℝ) / k) ^ m - (((r : ℕ) : ℝ) / k) ^ m) *
                (if x < ((r : ℕ) + 1 : ℝ) / k then 1 else 0)) ≤ 1 := by
            calc _ ≤ ∑ r : Fin k,
                  ((((r : ℕ) + 1 : ℝ) / k) ^ m - (((r : ℕ) : ℝ) / k) ^ m) * 1 := by
                  refine Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left
                    (by split_ifs <;> norm_num) (sub_nonneg.mpr
                      (pow_le_pow_left₀ (by positivity)
                        (div_le_div_of_nonneg_right (by linarith) (by positivity)) _))
              _ = ∑ r ∈ Finset.range k,
                    ((((r : ℝ) + 1) / k) ^ m - ((r : ℝ) / k) ^ m) := by
                  simp_rw [mul_one]
                  exact Fin.sum_univ_eq_sum_range
                    (fun j : ℕ ↦ (((j : ℝ) + 1) / k) ^ m - ((j : ℝ) / k) ^ m) k
              _ = ∑ r ∈ Finset.range k,
                    ((((r + 1 : ℕ) : ℝ) / k) ^ m - ((r : ℝ) / k) ^ m) :=
                  Finset.sum_congr rfl fun r _ ↦ by push_cast; rfl
              _ = ((k : ℝ) / k) ^ m - ((0 : ℕ) / k : ℝ) ^ m :=
                  Finset.sum_range_sub (fun j ↦ ((j : ℝ) / k) ^ m) k
              _ ≤ 1 := by
                  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
                  rw [div_self hkpos.ne', one_pow]
                  simp only [Nat.cast_zero, zero_div]
                  have h0m : (0 : ℝ) ≤ (0 : ℝ) ^ m := pow_nonneg le_rfl m
                  linarith
          dsimp only [g]; rw [abs_le]; constructor <;> linarith
        have hpos_n := (mem_ae_iff_prob_eq_one hpos_closed.measurableSet).mpr
          (hprops n).2.2.2.2.1
        have hInt1 : Integrable (fun Q ↦ (overlapCoord 0 1 Q) ^ m)
            (μs n : Measure OverlapArray) :=
          fm.integrable _
        have hInt_g1 : Integrable (fun Q ↦ g (overlapCoord 0 1 Q))
            (μs n : Measure OverlapArray) := by
          refine Integrable.of_bound
            (hg_meas.comp (measurable_overlapCoord 0 1)).aestronglyMeasurable 1 ?_
          filter_upwards [hpos_n] with Q hQ0
          rw [Real.norm_eq_abs]
          exact hstep_bnd _ hQ0 (by rw [overlapCoord_apply]; exact (Q (0, 1)).2.2)
        have hdiff1 : |∫ Q, (overlapCoord 0 1 Q) ^ m ∂(μs n : Measure OverlapArray) -
            ∫ Q, g (overlapCoord 0 1 Q) ∂(μs n : Measure OverlapArray)| ≤ (m : ℝ) / k := by
          rw [← integral_sub hInt1 hInt_g1]
          refine (abs_integral_le_integral_abs).trans ?_
          have hle_ae : (fun Q ↦ |(overlapCoord 0 1 Q) ^ m - g (overlapCoord 0 1 Q)|) ≤ᵐ[
              (μs n : Measure OverlapArray)] fun _ ↦ (m : ℝ) / k := by
            filter_upwards [hpos_n] with Q hQ0
            exact stepApprox_pow_close hk m hQ0 (by rw [overlapCoord_apply]; exact (Q (0, 1)).2.2)
          exact (integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _)
            (integrable_const _) hle_ae).trans_eq (by simp)
        have hInt2 : Integrable (fun q : Set.Icc (0 : ℝ) 1 ↦ (q : ℝ) ^ m)
            (ζ : Measure (Set.Icc (0 : ℝ) 1)) :=
          (continuous_subtype_val.pow m).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hInt_g2 : Integrable (fun q : Set.Icc (0 : ℝ) 1 ↦ g (q : ℝ))
            (ζ : Measure (Set.Icc (0 : ℝ) 1)) := by
          refine Integrable.of_bound
            (hg_meas.comp continuous_subtype_val.measurable).aestronglyMeasurable 1
            (.of_forall fun q ↦ by rw [Real.norm_eq_abs]; exact hstep_bnd _ q.2.1 q.2.2)
        have hdiff2 :
            |∫ q : Set.Icc (0 : ℝ) 1, (q : ℝ) ^ m ∂(ζ : Measure (Set.Icc (0 : ℝ) 1)) -
              ∫ q : Set.Icc (0 : ℝ) 1, g (q : ℝ)
                ∂(ζ : Measure (Set.Icc (0 : ℝ) 1))| ≤ (m : ℝ) / k := by
          rw [← integral_sub hInt2 hInt_g2]
          refine (abs_integral_le_integral_abs).trans ?_
          have hle_ae : ∀ q : Set.Icc (0 : ℝ) 1,
              |(q : ℝ) ^ m - g (q : ℝ)| ≤ (m : ℝ) / k :=
            fun q ↦ stepApprox_pow_close hk m q.2.1 q.2.2
          exact (integral_mono (hInt2.sub hInt_g2).abs (integrable_const _) hle_ae).trans_eq
            (by simp)
        have h_eval1 :
            (∫ Q, g (overlapCoord 0 1 Q) ∂(μs n : Measure OverlapArray)) =
            1 - ∑ r : Fin k,
              ((((r : ℕ) + 1 : ℝ) / k) ^ m - (((r : ℕ) : ℝ) / k) ^ m) *
                approxWeights ζ k hk r := by
          have hint_r (r : Fin k) : Integrable (fun Q : OverlapArray ↦
              ((((r : ℕ) + 1 : ℝ) / k) ^ m - (((r : ℕ) : ℝ) / k) ^ m) *
                (if overlapCoord 0 1 Q < ((r : ℕ) + 1 : ℝ) / k then 1 else 0))
              (μs n : Measure OverlapArray) :=
            (Integrable.of_bound
              (Measurable.ite
                ((isOpen_lt (continuous_overlapCoord 0 1) continuous_const).measurableSet)
                measurable_const measurable_const).aestronglyMeasurable 1
              (.of_forall fun _ ↦ by split_ifs <;> simp)).const_mul _
          dsimp only [g]
          rw [integral_sub (integrable_const 1) (integrable_finsetSum _ fun r _ ↦ hint_r r),
            integral_const, probReal_univ, smul_eq_mul, one_mul,
            integral_finsetSum _ fun r _ ↦ hint_r r]
          congr 1
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [integral_const_mul, ← (hprops n).2.2.2.2.2 r]
          congr 1
          have hA : MeasurableSet
              {Q : OverlapArray | overlapCoord 0 1 Q < ((r : ℕ) + 1 : ℝ) / k} :=
            (isOpen_lt (continuous_overlapCoord 0 1) continuous_const).measurableSet
          have hind : (fun Q : OverlapArray ↦
              if overlapCoord 0 1 Q < ((r : ℕ) + 1 : ℝ) / k then (1 : ℝ) else 0) =
              ({Q : OverlapArray | overlapCoord 0 1 Q < ((r : ℕ) + 1 : ℝ) / k}).indicator
                (fun _ ↦ 1) := by
            ext Q; simp [Set.indicator]
          rw [hind, integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one,
            measureReal_def]
          push_cast [k]; rfl
        have h_eval2 :
            (∫ q : Set.Icc (0 : ℝ) 1, g (q : ℝ) ∂(ζ : Measure (Set.Icc (0 : ℝ) 1))) =
            1 - ∑ r : Fin k,
              ((((r : ℕ) + 1 : ℝ) / k) ^ m - (((r : ℕ) : ℝ) / k) ^ m) *
                (ζ : Measure (Set.Icc (0 : ℝ) 1)).real
                  {q : Set.Icc (0 : ℝ) 1 | (q : ℝ) < ((r : ℕ) + 1 : ℝ) / k} := by
          have hint_r (r : Fin k) : Integrable (fun q : Set.Icc (0 : ℝ) 1 ↦
              ((((r : ℕ) + 1 : ℝ) / k) ^ m - (((r : ℕ) : ℝ) / k) ^ m) *
                (if (q : ℝ) < ((r : ℕ) + 1 : ℝ) / k then 1 else 0))
              (ζ : Measure (Set.Icc (0 : ℝ) 1)) :=
            (Integrable.of_bound
              (Measurable.ite ((isOpen_lt continuous_subtype_val continuous_const).measurableSet)
                measurable_const measurable_const).aestronglyMeasurable 1
              (.of_forall fun _ ↦ by split_ifs <;> simp)).const_mul _
          dsimp only [g]
          rw [integral_sub (integrable_const 1) (integrable_finsetSum _ fun r _ ↦ hint_r r),
            integral_const, probReal_univ, smul_eq_mul, one_mul,
            integral_finsetSum _ fun r _ ↦ hint_r r]
          congr 1
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [integral_const_mul]
          congr 1
          have hA : MeasurableSet
              {q : Set.Icc (0 : ℝ) 1 | (q : ℝ) < ((r : ℕ) + 1 : ℝ) / k} :=
            (isOpen_lt continuous_subtype_val continuous_const).measurableSet
          have hind : (fun q : Set.Icc (0 : ℝ) 1 ↦
              if (q : ℝ) < ((r : ℕ) + 1 : ℝ) / k then (1 : ℝ) else 0) =
              ({q : Set.Icc (0 : ℝ) 1 | (q : ℝ) < ((r : ℕ) + 1 : ℝ) / k}).indicator
                (fun _ ↦ 1) := by
            ext q; simp [Set.indicator]
          rw [hind, integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one,
            measureReal_def]
        have hdiff_g :
            |∫ Q, g (overlapCoord 0 1 Q) ∂(μs n : Measure OverlapArray) -
              ∫ q : Set.Icc (0 : ℝ) 1, g (q : ℝ) ∂(ζ : Measure (Set.Icc (0 : ℝ) 1))| ≤
              2 / ((n : ℝ) + 3) := by
          rw [h_eval1, h_eval2,
            show ∀ a b : ℝ, (1 - a) - (1 - b) = -(a - b) from fun _ _ ↦ by ring,
            abs_neg, ← Finset.sum_sub_distrib]
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          have hterm (r : Fin k) :
              |((((r : ℕ) + 1 : ℝ) / k) ^ m - (((r : ℕ) : ℝ) / k) ^ m) *
                  approxWeights ζ k hk r -
                ((((r : ℕ) + 1 : ℝ) / k) ^ m - (((r : ℕ) : ℝ) / k) ^ m) *
                  (ζ : Measure (Set.Icc (0 : ℝ) 1)).real
                    {q : Set.Icc (0 : ℝ) 1 | (q : ℝ) < ((r : ℕ) + 1 : ℝ) / k}| ≤
              ((((r : ℕ) + 1 : ℝ) / k) ^ m - (((r : ℕ) : ℝ) / k) ^ m) *
                (2 / ((n : ℝ) + 3)) := by
            rw [← mul_sub, abs_mul]
            have hcoeff_nn : 0 ≤ (((r : ℕ) + 1 : ℝ) / k) ^ m - (((r : ℕ) : ℝ) / k) ^ m :=
              sub_nonneg.mpr (pow_le_pow_left₀ (by positivity)
                (div_le_div_of_nonneg_right (by linarith) (by positivity)) _)
            rw [abs_of_nonneg hcoeff_nn]
            have hab := abs_approxWeights_sub_le ζ hk r
            rw [show (k : ℝ) + 2 = (n : ℝ) + 3 by push_cast [k]; ring] at hab
            exact mul_le_mul_of_nonneg_left hab hcoeff_nn
          refine (Finset.sum_le_sum fun r _ ↦ hterm r).trans ?_
          rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range
            (fun j : ℕ ↦ (((j : ℝ) + 1) / k) ^ m - ((j : ℝ) / k) ^ m),
            show (∑ j ∈ Finset.range k, ((((j : ℝ) + 1) / k) ^ m - ((j : ℝ) / k) ^ m)) =
              ∑ j ∈ Finset.range k, ((((j + 1 : ℕ) : ℝ) / k) ^ m - ((j : ℝ) / k) ^ m) from
              Finset.sum_congr rfl fun j _ ↦ by push_cast; rfl,
            Finset.sum_range_sub (fun j ↦ ((j : ℝ) / k) ^ m) k]
          have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
          rw [div_self hkpos.ne', one_pow]
          simp only [Nat.cast_zero, zero_div]
          have h0m_nn : (0 : ℝ) ≤ (0 : ℝ) ^ m := pow_nonneg le_rfl m
          have h0m : 1 - (0 : ℝ) ^ m ≤ 1 := by linarith
          exact mul_le_of_le_one_left (by positivity) h0m
        calc |∫ Q, (overlapCoord 0 1 Q) ^ m ∂(μs n : Measure OverlapArray) -
              ∫ q : Set.Icc (0 : ℝ) 1, (q : ℝ) ^ m ∂(ζ : Measure (Set.Icc (0 : ℝ) 1))|
            ≤ |∫ Q, (overlapCoord 0 1 Q) ^ m ∂(μs n : Measure OverlapArray) -
                ∫ Q, g (overlapCoord 0 1 Q) ∂(μs n : Measure OverlapArray)| +
              |∫ Q, g (overlapCoord 0 1 Q) ∂(μs n : Measure OverlapArray) -
                ∫ q : Set.Icc (0 : ℝ) 1, g (q : ℝ) ∂(ζ : Measure (Set.Icc (0 : ℝ) 1))| +
              |∫ q : Set.Icc (0 : ℝ) 1, g (q : ℝ) ∂(ζ : Measure (Set.Icc (0 : ℝ) 1)) -
                ∫ q : Set.Icc (0 : ℝ) 1, (q : ℝ) ^ m
                  ∂(ζ : Measure (Set.Icc (0 : ℝ) 1))| := by
              have htri1 := abs_sub_le
                (∫ Q, (overlapCoord 0 1 Q) ^ m ∂(μs n : Measure OverlapArray))
                (∫ Q, g (overlapCoord 0 1 Q) ∂(μs n : Measure OverlapArray))
                (∫ q : Set.Icc (0 : ℝ) 1, (q : ℝ) ^ m ∂(ζ : Measure (Set.Icc (0 : ℝ) 1)))
              have htri2 := abs_sub_le
                (∫ Q, g (overlapCoord 0 1 Q) ∂(μs n : Measure OverlapArray))
                (∫ q : Set.Icc (0 : ℝ) 1, g (q : ℝ) ∂(ζ : Measure (Set.Icc (0 : ℝ) 1)))
                (∫ q : Set.Icc (0 : ℝ) 1, (q : ℝ) ^ m ∂(ζ : Measure (Set.Icc (0 : ℝ) 1)))
              linarith
          _ ≤ (m : ℝ) / k + 2 / ((n : ℝ) + 3) + (m : ℝ) / k := by
              rw [abs_sub_comm (∫ q : Set.Icc (0 : ℝ) 1, g (q : ℝ) ∂_)]
              exact add_le_add (add_le_add hdiff1 hdiff_g) hdiff2
          _ = 2 * ((m : ℝ) / ((n : ℝ) + 1)) + 2 / ((n : ℝ) + 3) := by
              push_cast [k]; ring
      have h0 : Tendsto (fun n : ℕ ↦ 2 * ((m : ℝ) / ((n : ℝ) + 1)) + 2 / ((n : ℝ) + 3))
          atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
        have h2 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 3)) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
        simpa using ((tendsto_const_nhds.div_atTop h1).const_mul 2).add
          (tendsto_const_nhds.div_atTop h2)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
        (fun n ↦ abs_nonneg _) hbound
    have hdiff_sub : Tendsto (fun t ↦
        |∫ Q, (overlapCoord 0 1 Q) ^ m ∂(μs (φ t) : Measure OverlapArray) -
          ∫ q : Set.Icc (0 : ℝ) 1, (q : ℝ) ^ m ∂(ζ : Measure (Set.Icc (0 : ℝ) 1))|)
        atTop (𝓝 0) := hdiff_lim.comp hφ_strict.tendsto_atTop
    have hsub_zero : Tendsto (fun t ↦
        (∫ Q, (overlapCoord 0 1 Q) ^ m ∂(μs (φ t) : Measure OverlapArray)) -
          ∫ q : Set.Icc (0 : ℝ) 1, (q : ℝ) ^ m ∂(ζ : Measure (Set.Icc (0 : ℝ) 1)))
        atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using hdiff_sub)
    have hconst_lim := hlim_m.sub hsub_zero
    simp only [sub_sub_cancel, sub_zero] at hconst_lim
    rw [hLHS_eq]
    exact tendsto_nhds_unique hconst_lim tendsto_const_nhds
  have hζ_eq : ζStar = ζ := by
    apply ProbabilityMeasure.toMeasure_injective
    let id01 : Set.Icc (0 : ℝ) 1 →ᵇ ℝ :=
      mkOfCompact ⟨Subtype.val, continuous_subtype_val⟩
    let S : Submonoid (Set.Icc (0 : ℝ) 1 →ᵇ ℝ) := Submonoid.closure {id01}
    refine TauCeti.MeasureTheory.ext_of_forall_mem_submonoid_integral_eq_of_polish
      (S := S) (fun x y hne ↦ ⟨id01, Submonoid.subset_closure rfl, fun heq ↦
        hne (Subtype.ext heq)⟩) (fun g hg ↦ ?_)
    have hmem : ∀ g ∈ S, ∃ m : ℕ, ∀ q : Set.Icc (0 : ℝ) 1, g q = (q : ℝ) ^ m := by
      intro g hg
      induction hg using Submonoid.closure_induction with
      | mem _ hx =>
        rcases Set.mem_singleton_iff.mp hx with rfl
        exact ⟨1, fun q ↦ by simp [id01]⟩
      | one => exact ⟨0, fun q ↦ by simp⟩
      | mul _ _ _ _ ih₁ ih₂ =>
        obtain ⟨m₁, hm₁⟩ := ih₁
        obtain ⟨m₂, hm₂⟩ := ih₂
        exact ⟨m₁ + m₂, fun q ↦ by simp [hm₁ q, hm₂ q, pow_add]⟩
    obtain ⟨m, hm⟩ := hmem g hg
    simp_rw [hm]
    exact hmom_eq m
  have hmarg : (νStar : Measure OverlapArray).map (overlapCoord 0 1) =
      (ζ : Measure (Set.Icc (0 : ℝ) 1)).map (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) := by
    have hmap : (νStar : Measure OverlapArray).map (overlapCoord 0 1) =
        ((νStar : Measure OverlapArray).map clamp01).map Subtype.val := by
      rw [Measure.map_map continuous_subtype_val.measurable hclamp_cont.measurable]
      refine Measure.map_congr ?_
      filter_upwards [hpos_ae, hunit_ae_one] with Q h0 h1
      dsimp only [Function.comp_apply, clamp01]
      rw [min_eq_right h1, max_eq_right h0]
    rw [hmap]
    change (ζStar : Measure (Set.Icc (0 : ℝ) 1)).map Subtype.val =
      (ζ : Measure (Set.Icc (0 : ℝ) 1)).map Subtype.val
    rw [hζ_eq]
  exact ⟨νStar, hrep, hunit, hultra, hgg, hpos_ae, hmarg⟩

end RPCExistence

end ProbabilityTheory
