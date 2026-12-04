module

public import PaperLib.Probability.SpinGlassConformalKPZ.RuellePolyEval
public import PaperLib.Probability.SpinGlassConformalKPZ.UltrametricArray

import PaperLib.Probability.SpinGlassConformalKPZ.OverlapCloning
import PaperLib.Probability.SpinGlassConformalKPZ.RuelleCRPApprox
import TauCeti.MeasureTheory.Measure.FiniteMeasure.Ext

/-!
# Existence and Uniqueness of Ruelle Probability Cascade Overlap Laws

Proves uniqueness `eq_of_isRPCOverlap_props` and existence `exists_isRPCOverlap_props` for
infinite Ruelle Probability Cascade (RPC) overlap-array laws governed by an arbitrary Parisi
measure `ζ : ParisiMeasure`.
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped Topology ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

section RPCUniqueness

private lemma abs_prod_sub_prod_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, |a i| ≤ 1) (hb : ∀ i ∈ s, |b i| ≤ 1) :
    |(∏ i ∈ s, a i) - (∏ i ∈ s, b i)| ≤ ∑ i ∈ s, |a i - b i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.sum_insert hx]
    have ha_s : ∀ i ∈ s, |a i| ≤ 1 := fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
    have hb_s : ∀ i ∈ s, |b i| ≤ 1 := fun i hi ↦ hb i (Finset.mem_insert_of_mem hi)
    have hpb : |∏ i ∈ s, b i| ≤ 1 := by
      rw [Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) hb_s
    have hax : |a x| ≤ 1 := ha x (Finset.mem_insert_self x s)
    calc |a x * ∏ i ∈ s, a i - b x * ∏ i ∈ s, b i|
        = |a x * ((∏ i ∈ s, a i) - (∏ i ∈ s, b i)) + (a x - b x) * ∏ i ∈ s, b i| := by
          ring_nf
      _ ≤ |a x * ((∏ i ∈ s, a i) - (∏ i ∈ s, b i))| + |(a x - b x) * ∏ i ∈ s, b i| :=
          abs_add_le _ _
      _ = |a x| * |(∏ i ∈ s, a i) - (∏ i ∈ s, b i)| + |a x - b x| * |∏ i ∈ s, b i| := by
          rw [abs_mul, abs_mul]
      _ ≤ 1 * (∑ i ∈ s, |a i - b i|) + |a x - b x| * 1 := by
          gcongr
          exact ih ha_s hb_s
      _ = |a x - b x| + ∑ i ∈ s, |a i - b i| := by ring

private lemma map_overlapCoord_eq_real {μ₁ μ₂ : ProbabilityMeasure OverlapArray}
    (hmap : (μ₁ : Measure OverlapArray).map (overlapCoord 0 1) =
      (μ₂ : Measure OverlapArray).map (overlapCoord 0 1))
    {s : Set ℝ} (hs : MeasurableSet s) :
    (μ₁ : Measure OverlapArray).real {Q | overlapCoord 0 1 Q ∈ s} =
      (μ₂ : Measure OverlapArray).real {Q | overlapCoord 0 1 Q ∈ s} := by
  have h1 := congrArg (fun m : Measure ℝ ↦ m.real s) hmap
  simp only [measureReal_def] at h1 ⊢
  rwa [Measure.map_apply (measurable_overlapCoord 0 1) hs,
    Measure.map_apply (measurable_overlapCoord 0 1) hs] at h1

private lemma arrayCrpWeights_eq_of_props {ζ : ParisiMeasure}
    {μ₁ μ₂ : ProbabilityMeasure OverlapArray}
    (hpos₁ : ∀ᵐ Q ∂(μ₁ : Measure OverlapArray), 0 ≤ overlapCoord 0 1 Q)
    (hpos₂ : ∀ᵐ Q ∂(μ₂ : Measure OverlapArray), 0 ≤ overlapCoord 0 1 Q)
    (hmarg₁ : (μ₁ : Measure OverlapArray).map (overlapCoord 0 1) =
      (ζ : Measure (Set.Icc (0 : ℝ) 1)).map (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ))
    (hmarg₂ : (μ₂ : Measure OverlapArray).map (overlapCoord 0 1) =
      (ζ : Measure (Set.Icc (0 : ℝ) 1)).map (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ))
    (k : ℕ) : arrayCrpWeights k μ₁ = arrayCrpWeights k μ₂ := by
  by_cases hk : k = 0
  · subst hk; ext r; exact Fin.elim0 r
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
    ext r
    have heq (μ : ProbabilityMeasure OverlapArray)
        (hpos : ∀ᵐ Q ∂(μ : Measure OverlapArray), 0 ≤ overlapCoord 0 1 Q) :
        arrayCrpWeights k μ r =
          (μ : Measure OverlapArray).real
            {Q | overlapCoord 0 1 Q < ((r : ℕ) + 1 : ℝ) / k} := by
      rw [arrayCrpWeights_def, measureReal_def, measureReal_def]
      congr 1
      refine measure_congr ?_
      filter_upwards [hpos] with Q hQ
      exact quantDepth_le_iff hk1 hQ r
    rw [heq μ₁ hpos₁, heq μ₂ hpos₂]
    exact map_overlapCoord_eq_real (hmarg₁.trans hmarg₂.symm) measurableSet_Iio

/-- Two infinite overlap-array probability measures satisfying the RPC overlap-law axioms for the
same governing Parisi measure `ζ` are equal. -/
theorem eq_of_isRPCOverlap_props {ζ : ParisiMeasure}
    {ν₁ ν₂ : ProbabilityMeasure OverlapArray}
    (hrep₁ : IsReplicaOverlapLaw ν₁)
    (hunit₁ : (ν₁ : Measure OverlapArray) unitPsdOverlapCone = 1)
    (hgg₁ : SatisfiesGhirlandaGuerra ν₁)
    (hpos₁ : ∀ᵐ Q ∂(ν₁ : Measure OverlapArray), 0 ≤ overlapCoord 0 1 Q)
    (hmarg₁ : (ν₁ : Measure OverlapArray).map (overlapCoord 0 1) =
      (ζ : Measure (Set.Icc (0 : ℝ) 1)).map (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ))
    (hrep₂ : IsReplicaOverlapLaw ν₂)
    (hunit₂ : (ν₂ : Measure OverlapArray) unitPsdOverlapCone = 1)
    (hgg₂ : SatisfiesGhirlandaGuerra ν₂)
    (hpos₂ : ∀ᵐ Q ∂(ν₂ : Measure OverlapArray), 0 ≤ overlapCoord 0 1 Q)
    (hmarg₂ : (ν₂ : Measure OverlapArray).map (overlapCoord 0 1) =
      (ζ : Measure (Set.Icc (0 : ℝ) 1)).map (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ)) :
    ν₁ = ν₂ := by
  have hmom : ∀ (m : ℕ) (idx : Fin m → ℕ × ℕ),
      ∫ Q, (∏ j : Fin m, overlapCoord (idx j).1 (idx j).2 Q)
        ∂(ν₁ : Measure OverlapArray) =
      ∫ Q, (∏ j : Fin m, overlapCoord (idx j).1 (idx j).2 Q)
        ∂(ν₂ : Measure OverlapArray) := by
    intro m idx
    let n : ℕ := (Finset.univ.sup fun j : Fin m ↦ max (idx j).1 (idx j).2) + 1
    have hn1 : 1 ≤ n := Nat.le_add_left 1 _
    have hlt1 (j : Fin m) : (idx j).1 < n := Nat.lt_succ_of_le <|
      (le_max_left _ _).trans (Finset.le_sup (f := fun i : Fin m ↦ max (idx i).1 (idx i).2)
        (Finset.mem_univ j))
    have hlt2 (j : Fin m) : (idx j).2 < n := Nat.lt_succ_of_le <|
      (le_max_right _ _).trans (Finset.le_sup (f := fun i : Fin m ↦ max (idx i).1 (idx i).2)
        (Finset.mem_univ j))
    let qint (k : ℕ) (ν : ProbabilityMeasure OverlapArray) : ℝ :=
      ∫ Q, (∏ j : Fin m, unifGrid k (arrayDepth k Q (idx j).1 (idx j).2))
        ∂(ν : Measure OverlapArray)
    have hq_eq (k : ℕ) : qint k ν₁ = qint k ν₂ := by
      let ev (d : Fin n → Fin n → Fin (k + 1)) : Set OverlapArray :=
        ⋂ i : Fin n, ⋂ j : Fin n, {Q | arrayDepth k Q (i : ℕ) (j : ℕ) = d i j}
      let f (Q : OverlapArray) : ℝ :=
        ∏ j : Fin m, unifGrid k (arrayDepth k Q (idx j).1 (idx j).2)
      let g (d : Fin n → Fin n → Fin (k + 1)) : ℝ :=
        ∏ j : Fin m, unifGrid k (d ⟨(idx j).1, hlt1 j⟩ ⟨(idx j).2, hlt2 j⟩)
      have hev_meas (d : Fin n → Fin n → Fin (k + 1)) : MeasurableSet (ev d) :=
        MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
          (measurable_arrayDepth k (i : ℕ) (j : ℕ)) (MeasurableSet.singleton _)
      have hdisj : Pairwise (fun d₁ d₂ ↦ Disjoint (ev d₁) (ev d₂)) := by
        intro d₁ d₂ hne
        rw [Set.disjoint_left]
        intro Q h1 h2
        apply hne
        ext i j
        simp only [ev, Set.mem_iInter, Set.mem_ofPred_eq] at h1 h2
        exact congrArg Fin.val ((h1 i j).symm.trans (h2 i j))
      have huniv : (⋃ d : Fin n → Fin n → Fin (k + 1), ev d) = Set.univ := by
        refine Set.eq_univ_of_forall fun Q ↦ Set.mem_iUnion.mpr ?_
        exact ⟨fun i j ↦ arrayDepth k Q (i : ℕ) (j : ℕ), by simp [ev]⟩
      have hgrid_abs (r : Fin (k + 1)) : |unifGrid k r| ≤ 1 := by
        by_cases hk0 : k = 0
        · simp [unifGrid_def, hk0]
        · have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
          simp only [unifGrid_def, hk0, ↓reduceIte]
          rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hkpos.le), div_le_one hkpos]
          exact_mod_cast (Nat.lt_succ_iff.mp r.isLt)
      have hev_sum (ν : ProbabilityMeasure OverlapArray) :
          qint k ν = ∑ d : Fin n → Fin n → Fin (k + 1),
            (ν : Measure OverlapArray).real (ev d) * g d := by
        have hint : Integrable f (ν : Measure OverlapArray) := by
          have hm : Measurable f :=
            Finset.measurable_prod Finset.univ fun j _ ↦
              (Measurable.of_discrete (f := unifGrid k)).comp
                (measurable_arrayDepth k (idx j).1 (idx j).2)
          refine Integrable.of_bound hm.aestronglyMeasurable 1 (.of_forall fun Q ↦ ?_)
          rw [Real.norm_eq_abs, Finset.abs_prod]
          exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ hgrid_abs _
        have hpart : (∫ Q, f Q ∂(ν : Measure OverlapArray)) =
            ∑ d : Fin n → Fin n → Fin (k + 1),
              ∫ Q in ev d, f Q ∂(ν : Measure OverlapArray) := by
          rw [← integral_iUnion_fintype hev_meas hdisj (fun _ ↦ hint.integrableOn),
            huniv, setIntegral_univ]
        rw [show qint k ν = ∫ Q, f Q ∂(ν : Measure OverlapArray) from rfl, hpart]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        have hconst : Set.EqOn f (fun _ ↦ g d) (ev d) := fun Q hQ ↦ by
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          simp only [ev, Set.mem_iInter, Set.mem_ofPred_eq] at hQ
          exact congrArg (unifGrid k) (hQ ⟨(idx j).1, hlt1 j⟩ ⟨(idx j).2, hlt2 j⟩)
        rw [setIntegral_congr_fun (hev_meas d) hconst, setIntegral_const, smul_eq_mul]
      have hev_eq (d : Fin n → Fin n → Fin (k + 1)) :
          ev d = {Q | ∀ i j : Fin n, arrayDepth k Q (i : ℕ) (j : ℕ) = d i j} := by
        ext Q; simp [ev]
      rw [hev_sum ν₁, hev_sum ν₂]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [hev_eq d, measureReal_arrayDepth_fin_eq_crpProb k hrep₁ hunit₁ hgg₁ hn1 d,
        measureReal_arrayDepth_fin_eq_crpProb k hrep₂ hunit₂ hgg₂ hn1 d,
        arrayCrpWeights_eq_of_props hpos₁ hpos₂ hmarg₁ hmarg₂ k]
    have hlim (ν : ProbabilityMeasure OverlapArray)
        (hrep : IsReplicaOverlapLaw ν) (hunit : (ν : Measure OverlapArray) unitPsdOverlapCone = 1)
        (hgg : SatisfiesGhirlandaGuerra ν) :
        Tendsto (fun k ↦ qint k ν) atTop
          (𝓝 (∫ Q, (∏ j : Fin m, overlapCoord (idx j).1 (idx j).2 Q)
            ∂(ν : Measure OverlapArray))) := by
      have hae_nn := ae_nonneg_overlapCoord_all hrep hunit hgg
      have hbound : ∀ᶠ k in atTop,
          |qint k ν - ∫ Q, (∏ j : Fin m, overlapCoord (idx j).1 (idx j).2 Q)
            ∂(ν : Measure OverlapArray)| ≤ (m : ℝ) / (k : ℝ) := by
        rw [eventually_atTop]
        refine ⟨1, fun k hk1 ↦ ?_⟩
        have hgrid_abs (r : Fin (k + 1)) : |unifGrid k r| ≤ 1 := by
          have hk0 : k ≠ 0 := by omega
          have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
          simp only [unifGrid_def, hk0, ↓reduceIte]
          rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hkpos.le), div_le_one hkpos]
          exact_mod_cast (Nat.lt_succ_iff.mp r.isLt)
        have hf_int : Integrable
            (fun Q ↦ ∏ j : Fin m, unifGrid k (arrayDepth k Q (idx j).1 (idx j).2))
            (ν : Measure OverlapArray) := by
          have hm : Measurable fun Q ↦
              ∏ j : Fin m, unifGrid k (arrayDepth k Q (idx j).1 (idx j).2) :=
            Finset.measurable_prod Finset.univ fun j _ ↦
              (Measurable.of_discrete (f := unifGrid k)).comp
                (measurable_arrayDepth k (idx j).1 (idx j).2)
          refine Integrable.of_bound hm.aestronglyMeasurable 1 (.of_forall fun Q ↦ ?_)
          rw [Real.norm_eq_abs, Finset.abs_prod]
          exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ hgrid_abs _
        have hg_int : Integrable (fun Q ↦ ∏ j : Fin m, overlapCoord (idx j).1 (idx j).2 Q)
            (ν : Measure OverlapArray) := by
          have hm : Measurable fun Q ↦ ∏ j : Fin m, overlapCoord (idx j).1 (idx j).2 Q :=
            Finset.measurable_prod Finset.univ fun j _ ↦
              measurable_overlapCoord (idx j).1 (idx j).2
          refine Integrable.of_bound hm.aestronglyMeasurable 1 (.of_forall fun Q ↦ ?_)
          rw [Real.norm_eq_abs, Finset.abs_prod]
          exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ by
            rw [overlapCoord_apply]
            exact abs_le.mpr (Q ((idx j).1, (idx j).2)).2
        rw [show qint k ν = ∫ Q, (∏ j : Fin m, unifGrid k (arrayDepth k Q (idx j).1 (idx j).2))
            ∂(ν : Measure OverlapArray) from rfl, ← integral_sub hf_int hg_int]
        calc |∫ Q, ((∏ j : Fin m, unifGrid k (arrayDepth k Q (idx j).1 (idx j).2)) -
                (∏ j : Fin m, overlapCoord (idx j).1 (idx j).2 Q))
                ∂(ν : Measure OverlapArray)|
            ≤ ∫ Q, |(∏ j : Fin m, unifGrid k (arrayDepth k Q (idx j).1 (idx j).2)) -
                (∏ j : Fin m, overlapCoord (idx j).1 (idx j).2 Q)|
                ∂(ν : Measure OverlapArray) := abs_integral_le_integral_abs
          _ ≤ ∫ _, (m : ℝ) / (k : ℝ) ∂(ν : Measure OverlapArray) := by
              refine integral_mono_ae (hf_int.sub hg_int).abs (integrable_const _) ?_
              filter_upwards [hae_nn] with Q hQ
              have hprod :
                  |(∏ j : Fin m, unifGrid k (arrayDepth k Q (idx j).1 (idx j).2)) -
                    (∏ j : Fin m, overlapCoord (idx j).1 (idx j).2 Q)| ≤
                  ∑ j : Fin m, |unifGrid k (arrayDepth k Q (idx j).1 (idx j).2) -
                    overlapCoord (idx j).1 (idx j).2 Q| := by
                refine abs_prod_sub_prod_le Finset.univ _ _ (fun j _ ↦ hgrid_abs _)
                  fun j _ ↦ ?_
                rw [overlapCoord_apply]
                exact abs_le.mpr (Q ((idx j).1, (idx j).2)).2
              have hterm : ∑ j : Fin m, |unifGrid k (arrayDepth k Q (idx j).1 (idx j).2) -
                    overlapCoord (idx j).1 (idx j).2 Q| ≤
                  ∑ _ : Fin m, (1 : ℝ) / (k : ℝ) := by
                refine Finset.sum_le_sum fun j _ ↦ ?_
                rw [abs_sub_comm]
                have hle1 : overlapCoord (idx j).1 (idx j).2 Q ≤ 1 := by
                  rw [overlapCoord_apply]; exact (Q ((idx j).1, (idx j).2)).2.2
                exact abs_sub_unifGrid_quantDepth_le hk1 (hQ (idx j).1 (idx j).2) hle1
              calc |(∏ j : Fin m, unifGrid k (arrayDepth k Q (idx j).1 (idx j).2)) -
                      (∏ j : Fin m, overlapCoord (idx j).1 (idx j).2 Q)|
                  ≤ ∑ _ : Fin m, (1 : ℝ) / (k : ℝ) := hprod.trans hterm
                _ = (m : ℝ) / (k : ℝ) := by simp [div_eq_mul_inv]
          _ = (m : ℝ) / (k : ℝ) := by simp
      refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
      have h0 : Tendsto (fun k : ℕ ↦ (m : ℝ) / (k : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp h0 ε hε
      obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hbound
      refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
      have h1 := hN₂ k (le_trans (le_max_right _ _) hk)
      have h2 := hN₁ k (le_trans (le_max_left _ _) hk)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
      exact lt_of_le_of_lt h1 h2
    exact tendsto_nhds_unique (hlim ν₁ hrep₁ hunit₁ hgg₁)
      ((hlim ν₂ hrep₂ hunit₂ hgg₂).congr fun k ↦ (hq_eq k).symm)
  have ht :=
    ((tfae_tendsto_probabilityMeasure_overlapArray (fun _ : ℕ ↦ ν₁) ν₂).out 3 1).mp
      fun m idx ↦ by simpa only [hmom m idx] using tendsto_const_nhds
  exact tendsto_nhds_unique tendsto_const_nhds ht

end RPCUniqueness

section RPCEmbeddingAndFiniteK

private instance instMeasurableSpaceRuelleLeaf (k : ℕ) (B : Fin k → ℕ) :
    MeasurableSpace (RuelleLeaf k B) := ⊤

private instance instMeasurableSingletonClassRuelleLeaf (k : ℕ) (B : Fin k → ℕ) :
    MeasurableSingletonClass (RuelleLeaf k B) := ⟨fun _ ↦ trivial⟩

private lemma measurableSet_ruelleWeightGood_aux :
    ∀ {k : ℕ} (B : Fin k → ℕ),
      MeasurableSet {ωW : RuelleWeightState k B | RuelleWeightGood ωW}
  | 0, _ => by simp [RuelleWeightGood]
  | _ + 1, B => by
    have heq : {ωW : RuelleWeightState (_ + 1) B | RuelleWeightGood ωW} =
        ⋂ i : Fin (B 0),
          ((fun ωW : RuelleWeightState (_ + 1) B ↦ (ωW i).1) ⁻¹' Set.Ioo 0 1) ∩
          ((fun ωW : RuelleWeightState (_ + 1) B ↦ (ωW i).2) ⁻¹'
            {ωW' | RuelleWeightGood ωW'}) := by
      ext ωW
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage]
      rfl
    rw [heq]
    exact MeasurableSet.iInter fun i ↦
      (measurableSet_Ioo.preimage (measurable_fst.comp (measurable_pi_apply i))).inter
        ((measurableSet_ruelleWeightGood_aux (B ∘ Fin.succ)).preimage
          (measurable_snd.comp (measurable_pi_apply i)))

/-- Node set of a depth-`k` branching tree with branching vector `B : Fin k → ℕ`. -/
def RPCNode : (k : ℕ) → (Fin k → ℕ) → Type
  | 0, _ => Empty
  | k + 1, B => Fin (B 0) ⊕ (Fin (B 0) × RPCNode k (B ∘ Fin.succ))

instance instFintypeRPCNode : ∀ (k : ℕ) (B : Fin k → ℕ), Fintype (RPCNode k B)
  | 0, _ => inferInstanceAs (Fintype Empty)
  | k + 1, B =>
    let _ : Fintype (RPCNode k (B ∘ Fin.succ)) := instFintypeRPCNode k (B ∘ Fin.succ)
    inferInstanceAs (Fintype (Fin (B 0) ⊕ (Fin (B 0) × RPCNode k (B ∘ Fin.succ))))

instance instDecidableEqRPCNode : ∀ (k : ℕ) (B : Fin k → ℕ), DecidableEq (RPCNode k B)
  | 0, _ => inferInstanceAs (DecidableEq Empty)
  | k + 1, B =>
    let _ := instDecidableEqRPCNode k (B ∘ Fin.succ)
    inferInstanceAs (DecidableEq (Fin (B 0) ⊕ (Fin (B 0) × RPCNode k (B ∘ Fin.succ))))

private lemma ruelleLeaf_nonempty :
    ∀ {k : ℕ} {B : Fin k → ℕ}, PosBranching B → Nonempty (RuelleLeaf k B)
  | 0, _, _ => ⟨()⟩
  | _ + 1, B, hB =>
    have h0 : Nonempty (Fin (B 0)) := ⟨⟨0, hB 0⟩⟩
    have hsub := ruelleLeaf_nonempty (posBranching_succ hB)
    ⟨(Classical.choice h0, Classical.choice hsub)⟩

/-- Top-level node constructor in `RPCNode (k + 1) B`. -/
def ruelleInl {k : ℕ} {B : Fin (k + 1) → ℕ} (i : Fin (B 0)) : RPCNode (k + 1) B :=
  Sum.inl i

/-- Child-subtree node constructor in `RPCNode (k + 1) B`. -/
def ruelleInr {k : ℕ} {B : Fin (k + 1) → ℕ} (i : Fin (B 0))
    (u : RPCNode k (B ∘ Fin.succ)) : RPCNode (k + 1) B :=
  Sum.inr (i, u)

lemma ruelleInl_ne_ruelleInr {k : ℕ} {B : Fin (k + 1) → ℕ} (i j : Fin (B 0))
    (u : RPCNode k (B ∘ Fin.succ)) : ruelleInl i ≠ ruelleInr j u := by
  intro h; cases h

lemma ruelleInl_inj {k : ℕ} {B : Fin (k + 1) → ℕ} {i j : Fin (B 0)}
    (h : ruelleInl (B := B) i = ruelleInl j) : i = j :=
  Sum.inl.inj h

@[simp]
lemma ruelleInl_inj_iff {k : ℕ} {B : Fin (k + 1) → ℕ} {i j : Fin (B 0)} :
    ruelleInl (B := B) i = ruelleInl j ↔ i = j :=
  Sum.inl.inj_iff

lemma ruelleInr_inj {k : ℕ} {B : Fin (k + 1) → ℕ} {i j : Fin (B 0)}
    {u v : RPCNode k (B ∘ Fin.succ)}
    (h : ruelleInr (B := B) i u = ruelleInr j v) : i = j ∧ u = v :=
  Prod.ext_iff.mp (Sum.inr.inj h)

@[simp]
lemma ruelleInr_inj_iff {k : ℕ} {B : Fin (k + 1) → ℕ} {i j : Fin (B 0)}
    {u v : RPCNode k (B ∘ Fin.succ)} :
    ruelleInr (B := B) i u = ruelleInr j v ↔ i = j ∧ u = v :=
  ⟨ruelleInr_inj, fun ⟨hi, hu⟩ ↦ by subst hi; subst hu; rfl⟩

/-- Ancestor nodes along a leaf `α : RuelleLeaf k B`. -/
def ruelleAncestors :
    ∀ {k : ℕ} {B : Fin k → ℕ}, RuelleLeaf k B → Finset (RPCNode k B)
  | 0, _, _ => ∅
  | k + 1, B, α =>
    let liftEmb : RPCNode k (B ∘ Fin.succ) ↪ RPCNode (k + 1) B :=
      ⟨fun u ↦ ruelleInr α.1 u, fun _ _ h ↦ (ruelleInr_inj h).2⟩
    insert (ruelleInl α.1) ((ruelleAncestors α.2).map liftEmb)

@[simp]
lemma ruelleAncestors_zero {B : Fin 0 → ℕ} (α : RuelleLeaf 0 B) :
    ruelleAncestors α = ∅ := rfl

private lemma mem_ruelleAncestors_succ {k : ℕ} {B : Fin (k + 1) → ℕ}
    (α : RuelleLeaf (k + 1) B) (x : RPCNode (k + 1) B) :
    x ∈ ruelleAncestors α ↔
      x = ruelleInl α.1 ∨ ∃ u ∈ ruelleAncestors α.2, x = ruelleInr α.1 u := by
  dsimp only [ruelleAncestors]
  rw [Finset.mem_insert, Finset.mem_map]
  constructor
  · rintro (rfl | ⟨u, hu, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨u, hu, rfl⟩
  · rintro (rfl | ⟨u, hu, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨u, hu, rfl⟩

private lemma card_inter_ruelleAncestors :
    ∀ {k : ℕ} {B : Fin k → ℕ} (α β : RuelleLeaf k B),
      (ruelleAncestors α ∩ ruelleAncestors β).card = (meetDepth α β : ℕ)
  | 0, _, _, _ => by
      rw [ruelleAncestors_zero, ruelleAncestors_zero, Finset.inter_empty, Finset.card_empty]; rfl
  | k + 1, B, α, β => by
    let liftEmb (i : Fin (B 0)) : RPCNode k (B ∘ Fin.succ) ↪ RPCNode (k + 1) B :=
      ⟨fun u ↦ ruelleInr i u, fun _ _ h ↦ (ruelleInr_inj h).2⟩
    by_cases h1 : α.1 = β.1
    · have hinter :
          ruelleAncestors α ∩ ruelleAncestors β =
            insert (ruelleInl α.1)
              ((ruelleAncestors α.2 ∩ ruelleAncestors β.2).map (liftEmb α.1)) := by
        ext x
        rw [Finset.mem_inter, mem_ruelleAncestors_succ, mem_ruelleAncestors_succ,
          Finset.mem_insert, Finset.mem_map]
        constructor
        · rintro ⟨rfl | ⟨u, hu, rfl⟩, hxβ⟩
          · exact Or.inl rfl
          · rcases hxβ with h | ⟨v, hv, hv_eq⟩
            · exact absurd h (ruelleInl_ne_ruelleInr _ _ _).symm
            · rcases ruelleInr_inj hv_eq with ⟨_, rfl⟩
              exact Or.inr ⟨u, Finset.mem_inter.mpr ⟨hu, hv⟩, rfl⟩
        · rintro (rfl | ⟨u, hu, rfl⟩)
          · exact ⟨Or.inl rfl, Or.inl (by simp [h1])⟩
          · rcases Finset.mem_inter.mp hu with ⟨huα, huβ⟩
            exact ⟨Or.inr ⟨u, huα, rfl⟩,
              Or.inr ⟨u, huβ, by simp [h1]; dsimp only [liftEmb]; rfl⟩⟩
      have hnotin : ruelleInl α.1 ∉
          (ruelleAncestors α.2 ∩ ruelleAncestors β.2).map (liftEmb α.1) := by
        rw [Finset.mem_map]
        rintro ⟨u, _, h⟩
        exact ruelleInl_ne_ruelleInr _ _ _ h.symm
      have hcard_ins :
          (insert (ruelleInl α.1)
            ((ruelleAncestors α.2 ∩ ruelleAncestors β.2).map (liftEmb α.1))).card =
          1 + (ruelleAncestors α.2 ∩ ruelleAncestors β.2).card := by
        rw [Finset.card_insert_of_notMem hnotin, Finset.card_map]
        ring
      rw [hinter, hcard_ins, card_inter_ruelleAncestors α.2 β.2]
      have hmd : meetDepth α β = (meetDepth α.2 β.2).succ := by
        change (if α.1 = β.1 then (meetDepth α.2 β.2).succ else 0) = _
        split_ifs; rfl
      rw [hmd, Fin.val_succ]
      ring
    · have hinter : ruelleAncestors α ∩ ruelleAncestors β = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        rintro x hx
        rw [Finset.mem_inter, mem_ruelleAncestors_succ, mem_ruelleAncestors_succ] at hx
        rcases hx.1 with rfl | ⟨u, _, rfl⟩ <;> rcases hx.2 with h | ⟨v, _, h⟩
        · exact h1 (ruelleInl_inj h)
        · exact ruelleInl_ne_ruelleInr _ _ _ h
        · exact ruelleInl_ne_ruelleInr _ _ _ h.symm
        · exact h1 (ruelleInr_inj h).1
      rw [hinter, Finset.card_empty]
      have hmd : meetDepth α β = 0 := by
        change (if α.1 = β.1 then (meetDepth α.2 β.2).succ else 0) = _
        split_ifs; rfl
      rw [hmd, Fin.val_zero]

private lemma card_ruelleAncestors {k : ℕ} {B : Fin k → ℕ} (α : RuelleLeaf k B) :
    (ruelleAncestors α).card = k := by
  have h := card_inter_ruelleAncestors α α
  rw [Finset.inter_self, meetDepth_self, Fin.val_last] at h
  exact h

/-- Euclidean embedding of Ruelle leaves into the closed unit ball of
`EuclideanSpace ℝ (RPCNode k B)`. -/
noncomputable def ruelleLeafVec {k : ℕ} (hk : 1 ≤ k) {B : Fin k → ℕ} (α : RuelleLeaf k B) :
    Metric.closedBall (0 : EuclideanSpace ℝ (RPCNode k B)) 1 :=
  ⟨WithLp.toLp 2 fun u ↦ if u ∈ ruelleAncestors α then Real.sqrt ((k : ℝ)⁻¹) else 0, by
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    have hsq (u : RPCNode k B) :
        ‖(if u ∈ ruelleAncestors α then Real.sqrt ((k : ℝ)⁻¹) else 0)‖ ^ 2 =
          if u ∈ ruelleAncestors α then (k : ℝ)⁻¹ else 0 := by
      split_ifs with hu
      · rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
      · simp
    simp_rw [hsq, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
      card_ruelleAncestors α]
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [mul_inv_cancel₀ hk0, Real.sqrt_one]⟩

private lemma inner_ruelleLeafVec {k : ℕ} (hk : 1 ≤ k) {B : Fin k → ℕ}
    (α β : RuelleLeaf k B) :
    ⟪(ruelleLeafVec hk α : EuclideanSpace ℝ (RPCNode k B)),
      (ruelleLeafVec hk β : EuclideanSpace ℝ (RPCNode k B))⟫ =
      unifGrid k (meetDepth α β) := by
  rw [PiLp.inner_apply]
  have hterm (u : RPCNode k B) :
      ⟪(ruelleLeafVec hk α : EuclideanSpace ℝ (RPCNode k B)) u,
        (ruelleLeafVec hk β : EuclideanSpace ℝ (RPCNode k B)) u⟫ =
        if u ∈ ruelleAncestors α ∩ ruelleAncestors β then (k : ℝ)⁻¹ else 0 := by
    simp only [ruelleLeafVec, RCLike.inner_apply, conj_trivial, Finset.mem_inter]
    by_cases hα : u ∈ ruelleAncestors α <;> by_cases hβ : u ∈ ruelleAncestors β
    · simp only [hα, hβ, and_self, ↓reduceIte]
      exact Real.mul_self_sqrt (by positivity)
    · simp [hα, hβ]
    · simp [hα, hβ]
    · simp [hα, hβ]
  calc
    ∑ u : RPCNode k B,
        ⟪(ruelleLeafVec hk α : EuclideanSpace ℝ (RPCNode k B)) u,
          (ruelleLeafVec hk β : EuclideanSpace ℝ (RPCNode k B)) u⟫
      = ∑ u : RPCNode k B,
          if u ∈ ruelleAncestors α ∩ ruelleAncestors β then (k : ℝ)⁻¹ else 0 :=
        Finset.sum_congr rfl fun u _ ↦ hterm u
    _ = ((ruelleAncestors α ∩ ruelleAncestors β).card : ℝ) * (k : ℝ)⁻¹ := by
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    _ = unifGrid k (meetDepth α β) := by
        have hk0 : k ≠ 0 := by omega
        rw [card_inter_ruelleAncestors α β, unifGrid_def, div_eq_mul_inv]
        simp only [hk0, ↓reduceIte]

private lemma norm_ruelleLeafVec {k : ℕ} (hk : 1 ≤ k) {B : Fin k → ℕ}
    (α : RuelleLeaf k B) :
    ‖(ruelleLeafVec hk α : EuclideanSpace ℝ (RPCNode k B))‖ = 1 := by
  have h1 : ‖(ruelleLeafVec hk α : EuclideanSpace ℝ (RPCNode k B))‖ ^ 2 = 1 := by
    have hk0 : k ≠ 0 := by omega
    rw [← real_inner_self_eq_norm_sq, inner_ruelleLeafVec hk α α, meetDepth_self, unifGrid_def]
    simp only [hk0, ↓reduceIte, Fin.val_last]
    exact div_self (Nat.cast_ne_zero.mpr hk0)
  nlinarith [norm_nonneg (ruelleLeafVec hk α : EuclideanSpace ℝ (RPCNode k B))]

private lemma unifGrid_strictMono {k : ℕ} (hk : 1 ≤ k) : StrictMono (unifGrid k) := by
  intro a b hab
  have hk0 : k ≠ 0 := by omega
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  simp only [unifGrid_def, hk0, ↓reduceIte]
  exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hab) hkpos

private lemma unifGrid_injective {k : ℕ} (hk : 1 ≤ k) : Function.Injective (unifGrid k) :=
  (unifGrid_strictMono hk).injective

private lemma unifGrid_nonneg (k : ℕ) (r : Fin (k + 1)) : 0 ≤ unifGrid k r := by
  by_cases hk0 : k = 0
  · simp [unifGrid_def, hk0]
  · simp only [unifGrid_def, hk0, ↓reduceIte]; positivity

private noncomputable def ruelleLeafWeightPMF {k : ℕ} (m : Fin k → ℝ) {B : Fin k → ℕ}
    (hB : PosBranching B) (ωW : RuelleWeightState k B) : PMF (RuelleLeaf k B) := by
  classical
  let _ : Nonempty (RuelleLeaf k B) := ruelleLeaf_nonempty hB
  let w : RuelleLeaf k B → ℝ := fun α ↦
    if RuelleWeightGood ωW then leafWeight m B ωW α / ruelleTotalZ m B ωW
    else (Fintype.card (RuelleLeaf k B) : ℝ)⁻¹
  refine PMF.ofFintype (fun α ↦ ENNReal.ofReal (w α)) ?_
  have hw_nn : ∀ α, 0 ≤ w α := fun α ↦ by
    dsimp only [w]
    split_ifs with hg
    · exact div_nonneg (leafWeight_pos_of_good m B hB hg α).le
        (ruelleTotalZ_pos_of_good m B hB hg).le
    · positivity
  have hw_sum : ∑ α : RuelleLeaf k B, w α = 1 := by
    dsimp only [w]
    split_ifs with hg
    · rw [← Finset.sum_div,
        show ∑ α : RuelleLeaf k B, leafWeight m B ωW α = ruelleTotalZ m B ωW from rfl,
        div_self (ruelleTotalZ_pos_of_good m B hB hg).ne']
    · have hcard : (Fintype.card (RuelleLeaf k B) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      simp [Finset.sum_const, nsmul_eq_mul]
  rw [← ENNReal.ofReal_sum_of_nonneg fun α _ ↦ hw_nn α, hw_sum, ENNReal.ofReal_one]

private noncomputable def ruelleLeafGibbsFn {k : ℕ} (hk : 1 ≤ k) (m : Fin k → ℝ)
    {B : Fin k → ℕ} (hB : PosBranching B) (ωW : RuelleWeightState k B) :
    ProbabilityMeasure (Metric.closedBall (0 : EuclideanSpace ℝ (RPCNode k B)) 1) :=
  ⟨(ruelleLeafWeightPMF m hB ωW).toMeasure.map (ruelleLeafVec hk), ⟨by
    rw [Measure.map_apply (Measurable.of_discrete (f := ruelleLeafVec hk)) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩⟩

private lemma measurable_ruelleLeafGibbsFn {k : ℕ} (hk : 1 ≤ k) (m : Fin k → ℝ)
    {B : Fin k → ℕ} (hB : PosBranching B) :
    Measurable (ruelleLeafGibbsFn hk m hB) := by
  classical
  refine Measurable.subtype_mk (Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_)
  have hw_meas (α : RuelleLeaf k B) :
      Measurable (fun ωW : RuelleWeightState k B ↦
        if RuelleWeightGood ωW then leafWeight m B ωW α / ruelleTotalZ m B ωW
        else (Fintype.card (RuelleLeaf k B) : ℝ)⁻¹) :=
    Measurable.ite (measurableSet_ruelleWeightGood_aux B)
      ((measurable_leafWeight m B α).div (measurable_ruelleTotalZ m B)) measurable_const
  have heval : (fun ωW ↦ ((ruelleLeafGibbsFn hk m hB ωW : ProbabilityMeasure _) :
        Measure (Metric.closedBall (0 : EuclideanSpace ℝ (RPCNode k B)) 1)) s) =
      fun ωW ↦ ∑ α : RuelleLeaf k B,
        if ruelleLeafVec hk α ∈ s then
          ENNReal.ofReal (if RuelleWeightGood ωW then leafWeight m B ωW α / ruelleTotalZ m B ωW
            else (Fintype.card (RuelleLeaf k B) : ℝ)⁻¹)
        else 0 := by
    ext ωW
    simp only [ruelleLeafGibbsFn, ProbabilityMeasure.coe_mk,
      Measure.map_apply (Measurable.of_discrete (f := ruelleLeafVec hk)) hs,
      PMF.toMeasure_apply_fintype, Set.indicator, Set.mem_preimage]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    by_cases hmem : ruelleLeafVec hk α ∈ s
    · by_cases hg : RuelleWeightGood ωW
      · simp [hmem, ruelleLeafWeightPMF, hg]
      · simp [hmem, ruelleLeafWeightPMF, hg]
    · simp [hmem]
  change Measurable fun ωW ↦ ((ruelleLeafGibbsFn hk m hB ωW : ProbabilityMeasure _) :
    Measure (Metric.closedBall (0 : EuclideanSpace ℝ (RPCNode k B)) 1)) s
  rw [heval]
  exact Finset.measurable_sum Finset.univ fun α _ ↦ by
    by_cases hmem : ruelleLeafVec hk α ∈ s
    · simp only [hmem, ↓reduceIte]; exact ENNReal.measurable_ofReal.comp (hw_meas α)
    · simp only [hmem, ↓reduceIte]; exact measurable_const

private noncomputable def ruelleLeafGibbsOverlapLaw {k : ℕ} (hk : 1 ≤ k) (m : Fin k → ℝ)
    {B : Fin k → ℕ} (hB : PosBranching B) : ProbabilityMeasure OverlapArray :=
  gibbsOverlapLaw (ruelleWeightMeasure k B) (ruelleLeafGibbsFn hk m hB)
    (measurable_ruelleLeafGibbsFn hk m hB)

private lemma measure_pi_map_fintype {ι S α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace α]
    (p : PMF S) (f : S → α) (A : Set (ι → α)) (hA : MeasurableSet A) :
    (Measure.pi fun _ : ι ↦ p.toMeasure.map f) A =
      ∑ αs : ι → S, A.indicator (fun _ ↦ ∏ i : ι, p (αs i)) (fun i ↦ f (αs i)) := by
  classical
  have hpi : (Measure.pi fun _ : ι ↦ p.toMeasure.map f) =
      (Measure.pi fun _ : ι ↦ p.toMeasure).map (fun (αs : ι → S) i ↦ f (αs i)) := by
    symm
    refine Measure.pi_map_pi fun _ ↦ (Measurable.of_discrete (f := f)).aemeasurable
  rw [hpi, Measure.map_apply
    (Measurable.of_discrete (f := fun αs : ι → S ↦ fun i ↦ f (αs i))) hA]
  let E : (ι → S) → Set (ι → S) :=
    fun αs ↦ if (fun i ↦ f (αs i)) ∈ A then {αs} else ∅
  have huniv :
      ((fun αs : ι → S ↦ fun i ↦ f (αs i)) ⁻¹' A) = ⋃ αs : ι → S, E αs := by
    ext αs; simp [E]
  have hdisj : Pairwise fun αs₁ αs₂ ↦ Disjoint (E αs₁) (E αs₂) := by
    intro αs₁ αs₂ hne
    dsimp only [E]
    by_cases h1 : (fun i ↦ f (αs₁ i)) ∈ A <;>
      by_cases h2 : (fun i ↦ f (αs₂ i)) ∈ A <;>
      simp [h1, h2, hne]
  have hmeasE (αs : ι → S) : MeasurableSet (E αs) := by
    dsimp only [E]
    by_cases h : (fun i ↦ f (αs i)) ∈ A <;> simp [h]
  rw [huniv, measure_iUnion hdisj hmeasE, tsum_fintype]
  refine Finset.sum_congr rfl fun αs _ ↦ ?_
  dsimp only [E]
  by_cases hmem : (fun i ↦ f (αs i)) ∈ A
  · simp only [hmem, ↓reduceIte, Set.indicator_of_mem]
    rw [← Set.univ_pi_singleton αs, Measure.pi_pi]
    simp [PMF.toMeasure_apply_fintype]
  · simp [hmem]

private lemma ruelleLeafGibbsOverlapLaw_props {k : ℕ} (hk : 1 ≤ k) (m : Fin k → ℝ)
    {B : Fin k → ℕ} (hB : PosBranching B) :
    let μ := ruelleLeafGibbsOverlapLaw hk m hB
    IsReplicaOverlapLaw μ ∧
      (μ : Measure OverlapArray) unitPsdOverlapCone = 1 ∧
      HasUltrametricSupport μ ∧
      (μ : Measure OverlapArray)
        {Q | ∀ i j : ℕ, overlapCoord i j Q ∈ Set.range (unifGrid k)} = 1 ∧
      (μ : Measure OverlapArray) {Q | 0 ≤ overlapCoord 0 1 Q} = 1 := by
  let H := EuclideanSpace ℝ (RPCNode k B)
  let μ := ruelleLeafGibbsOverlapLaw hk m hB
  have hrep : IsReplicaOverlapLaw μ :=
    isReplicaOverlapLaw_gibbsOverlapLaw _ _ _
  have hsphere : ∀ᵐ ωW ∂ruelleWeightMeasure k B,
      ((ruelleLeafGibbsFn hk m hB ωW : ProbabilityMeasure _) :
        Measure (Metric.closedBall (0 : H) 1)) {u | ‖(u : H)‖ = 1} = 1 := by
    refine .of_forall fun ωW ↦ ?_
    have hclosed : IsClosed ({u : Metric.closedBall (0 : H) 1 | ‖(u : H)‖ = 1}) :=
      isClosed_eq (continuous_norm.comp continuous_subtype_val) continuous_const
    rw [ruelleLeafGibbsFn, ProbabilityMeasure.coe_mk,
      Measure.map_apply (Measurable.of_discrete (f := ruelleLeafVec hk)) hclosed.measurableSet]
    have hpre :
        ruelleLeafVec hk ⁻¹' {u : Metric.closedBall (0 : H) 1 | ‖(u : H)‖ = 1} =
          Set.univ :=
      Set.eq_univ_of_forall fun α ↦ norm_ruelleLeafVec hk α
    rw [hpre, measure_univ]
  have hunit : (μ : Measure OverlapArray) unitPsdOverlapCone = 1 :=
    gibbsOverlapLaw_unitPsdOverlapCone_eq_one _ _ _ hsphere
  let R : Set (Metric.closedBall (0 : H) 1) := Set.range (ruelleLeafVec hk)
  have hR_closed : IsClosed R := (Set.finite_range _).isClosed
  have hR_one (ωW : RuelleWeightState k B) :
      ((ruelleLeafGibbsFn hk m hB ωW : ProbabilityMeasure _) :
        Measure (Metric.closedBall (0 : H) 1)) R = 1 := by
    rw [ruelleLeafGibbsFn, ProbabilityMeasure.coe_mk,
      Measure.map_apply (Measurable.of_discrete (f := ruelleLeafVec hk)) hR_closed.measurableSet,
      Set.preimage_range, measure_univ]
  let R_inf : Set (ℕ → Metric.closedBall (0 : H) 1) := {v | ∀ ℓ : ℕ, v ℓ ∈ R}
  have hRinf_meas : MeasurableSet R_inf := by
    have heq : R_inf =
        ⋂ ℓ : ℕ, (fun v : ℕ → Metric.closedBall (0 : H) 1 ↦ v ℓ) ⁻¹' R := by
      ext v; simp [R_inf]
    exact heq ▸ MeasurableSet.iInter fun ℓ ↦
      hR_closed.measurableSet.preimage (measurable_pi_apply ℓ)
  have hRinf_one :
      (gibbsReplicaInfiniteLaw (ruelleWeightMeasure k B) (ruelleLeafGibbsFn hk m hB)
        (measurable_ruelleLeafGibbsFn hk m hB) :
        Measure (ℕ → Metric.closedBall (0 : H) 1)) R_inf = 1 := by
    rw [gibbsReplicaInfiniteLaw_toMeasure_apply _ _ _ hRinf_meas]
    have hae (ωW : RuelleWeightState k B) : Measure.infinitePi
        (fun _ : ℕ ↦ ((ruelleLeafGibbsFn hk m hB ωW : ProbabilityMeasure _) :
          Measure (Metric.closedBall (0 : H) 1))) R_inf = 1 := by
      rw [← mem_ae_iff_prob_eq_one hRinf_meas, mem_ae_iff]
      have hcompl : R_infᶜ =
          ⋃ ℓ : ℕ, (fun v : ℕ → Metric.closedBall (0 : H) 1 ↦ v ℓ) ⁻¹' Rᶜ := by
        ext v; simp [R_inf]
      rw [hcompl]; refine measure_iUnion_null_iff.mpr fun ℓ ↦ ?_
      rw [← Measure.map_apply (measurable_pi_apply ℓ) hR_closed.measurableSet.compl,
        Measure.infinitePi_map_eval _ ℓ]
      exact mem_ae_iff.mp ((mem_ae_iff_prob_eq_one hR_closed.measurableSet).mpr (hR_one ωW))
    simp_rw [hae]
    rw [lintegral_const, measure_univ, mul_one]
  let G_set : Set OverlapArray := {Q | ∀ i j : ℕ, overlapCoord i j Q ∈ Set.range (unifGrid k)}
  have hG_closed : IsClosed G_set := by
    have heq : G_set = ⋂ i : ℕ, ⋂ j : ℕ,
        (overlapCoord i j) ⁻¹' Set.range (unifGrid k) := by
      ext Q; simp [G_set]
    exact heq ▸ isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      (Set.finite_range _).isClosed.preimage (continuous_overlapCoord i j)
  have hsub_G : R_inf ⊆ hilbertOverlapMap ⁻¹' G_set := fun v hv i j ↦ by
    obtain ⟨α, hα⟩ := hv i
    obtain ⟨β, hβ⟩ := hv j
    refine ⟨meetDepth α β, ?_⟩
    rw [overlapCoord_apply, hilbertOverlapMap_coe_apply, ← hα, ← hβ, inner_ruelleLeafVec]
  have hG_one : (μ : Measure OverlapArray) G_set = 1 := by
    dsimp only [μ, ruelleLeafGibbsOverlapLaw]
    rw [gibbsOverlapLaw_toMeasure,
      Measure.map_apply measurable_hilbertOverlapMap hG_closed.measurableSet]
    exact le_antisymm prob_le_one (hRinf_one.symm.le.trans (measure_mono hsub_G))
  have hsub_U : R_inf ⊆ hilbertOverlapMap ⁻¹' ultrametricSet012 := fun v hv ↦ by
    obtain ⟨α₀, hα₀⟩ := hv 0
    obtain ⟨α₁, hα₁⟩ := hv 1
    obtain ⟨α₂, hα₂⟩ := hv 2
    rw [Set.mem_preimage, mem_ultrametricSet012_iff, ← Subtype.coe_le_coe]
    have hmin_eq : ((min (hilbertOverlapMap v (0, 2)) (hilbertOverlapMap v (1, 2)) :
        Set.Icc (-1 : ℝ) 1) : ℝ) =
        min (overlapCoord 0 2 (hilbertOverlapMap v)) (overlapCoord 1 2 (hilbertOverlapMap v)) := by
      simp only [min_def, overlapCoord_apply, Subtype.coe_le_coe]
      split_ifs <;> rfl
    rw [hmin_eq, ← overlapCoord_apply 0 1]
    simp only [overlapCoord_apply, hilbertOverlapMap_coe_apply, ← hα₀, ← hα₁, ← hα₂]
    rw [inner_ruelleLeafVec hk α₀ α₂, inner_ruelleLeafVec hk α₁ α₂,
      inner_ruelleLeafVec hk α₀ α₁, ← (unifGrid_strictMono hk).monotone.map_min,
      meetDepth_symm α₁ α₂]
    exact (unifGrid_strictMono hk).monotone (min_meetDepth_le α₀ α₂ α₁)
  have hU_one : HasUltrametricSupport μ := by
    rw [hasUltrametricSupport_iff]
    dsimp only [μ, ruelleLeafGibbsOverlapLaw]
    rw [gibbsOverlapLaw_toMeasure,
      Measure.map_apply measurable_hilbertOverlapMap isClosed_ultrametricSet012.measurableSet]
    exact le_antisymm prob_le_one (hRinf_one.symm.le.trans (measure_mono hsub_U))
  have hsub_pos :
      R_inf ⊆ hilbertOverlapMap ⁻¹' {Q | 0 ≤ overlapCoord 0 1 Q} := fun v hv ↦ by
    obtain ⟨α₀, hα₀⟩ := hv 0
    obtain ⟨α₁, hα₁⟩ := hv 1
    rw [Set.mem_preimage, Set.mem_ofPred_eq, overlapCoord_apply, hilbertOverlapMap_coe_apply,
      ← hα₀, ← hα₁, inner_ruelleLeafVec]
    exact unifGrid_nonneg k _
  have hpos_closed : IsClosed ({Q : OverlapArray | 0 ≤ overlapCoord 0 1 Q}) :=
    isClosed_le continuous_const (continuous_overlapCoord 0 1)
  have hpos_one : (μ : Measure OverlapArray) {Q | 0 ≤ overlapCoord 0 1 Q} = 1 := by
    dsimp only [μ, ruelleLeafGibbsOverlapLaw]
    rw [gibbsOverlapLaw_toMeasure,
      Measure.map_apply measurable_hilbertOverlapMap hpos_closed.measurableSet]
    exact le_antisymm prob_le_one (hRinf_one.symm.le.trans (measure_mono hsub_pos))
  exact ⟨hrep, hunit, hU_one, hG_one, hpos_one⟩

private lemma ruelleLeafGibbsOverlapLaw_real_depth {k : ℕ} (hk : 1 ≤ k) (m : Fin k → ℝ)
    {B : Fin k → ℕ} (hB : PosBranching B) {r : ℕ} (d : Fin r → Fin r → Fin (k + 1)) :
    (ruelleLeafGibbsOverlapLaw hk m hB : Measure OverlapArray).real
        {Q | ∀ i j : Fin r, overlapCoord i j Q = unifGrid k (d i j)} =
      ∫ ωW : RuelleWeightState k B,
        leafBlockWeight m B ωW Finset.univ d / (ruelleTotalZ m B ωW) ^ r
          ∂ruelleWeightMeasure k B := by
  let H := EuclideanSpace ℝ (RPCNode k B)
  let E : Set OverlapArray := {Q | ∀ i j : Fin r, overlapCoord i j Q = unifGrid k (d i j)}
  have hE_closed : IsClosed E := by
    have heq : E = ⋂ i : Fin r, ⋂ j : Fin r,
        (overlapCoord i j) ⁻¹' {unifGrid k (d i j)} := by
      ext Q; simp [E]
    exact heq ▸ isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_singleton.preimage (continuous_overlapCoord i j)
  let proj : (ℕ → Metric.closedBall (0 : H) 1) → (Fin r → Metric.closedBall (0 : H) 1) :=
    fun v i ↦ v i
  have hproj_meas : Measurable proj := Measurable.of_eval fun i ↦ measurable_pi_apply (i : ℕ)
  let F : Set (Fin r → Metric.closedBall (0 : H) 1) :=
    {y | ∀ i j : Fin r, ⟪(y i : H), (y j : H)⟫ = unifGrid k (d i j)}
  have hF_closed : IsClosed F := by
    have heq : F = ⋂ i : Fin r, ⋂ j : Fin r,
        (fun y : Fin r → Metric.closedBall (0 : H) 1 ↦ ⟪(y i : H), (y j : H)⟫) ⁻¹'
          {unifGrid k (d i j)} := by
      ext y; simp [F]
    refine heq ▸ isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_singleton.preimage ?_
    exact (continuous_subtype_val.comp (continuous_apply i)).inner
      (continuous_subtype_val.comp (continuous_apply j))
  have hpre_E : hilbertOverlapMap ⁻¹' E = proj ⁻¹' F := by
    ext v
    simp [E, F, proj, overlapCoord_apply, hilbertOverlapMap_coe_apply]
  have hmeas_E : (ruelleLeafGibbsOverlapLaw hk m hB : Measure OverlapArray) E =
      ∫⁻ ωW : RuelleWeightState k B,
        (Measure.pi fun _ : Fin r ↦
          ((ruelleLeafGibbsFn hk m hB ωW : ProbabilityMeasure _) :
            Measure (Metric.closedBall (0 : H) 1))) F
        ∂ruelleWeightMeasure k B := by
    rw [ruelleLeafGibbsOverlapLaw, gibbsOverlapLaw_toMeasure,
      Measure.map_apply measurable_hilbertOverlapMap hE_closed.measurableSet,
      gibbsReplicaInfiniteLaw_toMeasure_apply _ _ _
        (hE_closed.measurableSet.preimage measurable_hilbertOverlapMap),
      hpre_E]
    refine lintegral_congr fun ωW ↦ ?_
    rw [← Measure.map_apply hproj_meas hF_closed.measurableSet,
      TauCeti.MeasureTheory.map_prefixProj_infinitePi_const]
  have hF_eval (ωW : RuelleWeightState k B) (hg : RuelleWeightGood ωW) :
      (Measure.pi fun _ : Fin r ↦
        ((ruelleLeafGibbsFn hk m hB ωW : ProbabilityMeasure _) :
          Measure (Metric.closedBall (0 : H) 1))) F =
      ENNReal.ofReal (leafBlockWeight m B ωW Finset.univ d / (ruelleTotalZ m B ωW) ^ r) := by
    classical
    have hpi := measure_pi_map_fintype (ruelleLeafWeightPMF m hB ωW) (ruelleLeafVec hk) F
      hF_closed.measurableSet
    change (Measure.pi fun _ : Fin r ↦ (ruelleLeafWeightPMF m hB ωW).toMeasure.map
      (ruelleLeafVec hk)) F = _
    rw [hpi]
    have hcond (αs : Fin r → RuelleLeaf k B) :
        ((fun i ↦ ruelleLeafVec hk (αs i)) ∈ F) ↔
          (∀ i j : Fin r, meetDepth (αs i) (αs j) = d i j) := by
      simp only [F, Set.mem_ofPred_eq]
      constructor
      · intro h i j
        exact unifGrid_injective hk ((inner_ruelleLeafVec hk (αs i) (αs j)).symm.trans (h i j))
      · intro h i j
        rw [inner_ruelleLeafVec]
        exact congrArg (unifGrid k) (h i j)
    have hZ_pos : 0 < ruelleTotalZ m B ωW := ruelleTotalZ_pos_of_good m B hB hg
    have hprod (αs : Fin r → RuelleLeaf k B) :
        (∏ i : Fin r, (ruelleLeafWeightPMF m hB ωW) (αs i)) =
          ENNReal.ofReal ((∏ i : Fin r, leafWeight m B ωW (αs i)) /
            (ruelleTotalZ m B ωW) ^ r) := by
      have hterm (i : Fin r) : (ruelleLeafWeightPMF m hB ωW) (αs i) =
          ENNReal.ofReal (leafWeight m B ωW (αs i) / ruelleTotalZ m B ωW) := by
        dsimp only [ruelleLeafWeightPMF]
        simp [hg]
      simp_rw [hterm]
      rw [← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ div_nonneg
          (leafWeight_pos_of_good m B hB hg (αs i)).le hZ_pos.le]
      congr 1
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hterm_eq (αs : Fin r → RuelleLeaf k B) :
        F.indicator (fun _ ↦ ∏ i : Fin r, (ruelleLeafWeightPMF m hB ωW) (αs i))
            (fun i ↦ ruelleLeafVec hk (αs i)) =
          ENNReal.ofReal (if ∀ i j : Fin r, meetDepth (αs i) (αs j) = d i j then
            (∏ i : Fin r, leafWeight m B ωW (αs i)) / (ruelleTotalZ m B ωW) ^ r else 0) := by
      by_cases h : (fun i ↦ ruelleLeafVec hk (αs i)) ∈ F
      · have h' := (hcond αs).mp h
        rw [Set.indicator_of_mem h, hprod]
        congr 1
        by_cases hc : ∀ i j : Fin r, meetDepth (αs i) (αs j) = d i j
        · exact (ite_eq_left_iff.mpr fun hn ↦ (hn hc).elim).symm
        · exact absurd h' hc
      · have h' : ¬ ∀ i j : Fin r, meetDepth (αs i) (αs j) = d i j :=
          fun hc ↦ h ((hcond αs).mpr hc)
        rw [Set.indicator_of_notMem h, ← ENNReal.ofReal_zero]
        congr 1
        by_cases hc : ∀ i j : Fin r, meetDepth (αs i) (αs j) = d i j
        · exact absurd hc h'
        · exact (ite_eq_right_iff.mpr fun htrue ↦ (hc htrue).elim).symm
    simp_rw [hterm_eq]
    rw [← ENNReal.ofReal_sum_of_nonneg fun αs _ ↦ by
      split_ifs
      · exact div_nonneg (Finset.prod_nonneg fun u _ ↦
          (leafWeight_pos_of_good m B hB hg (αs u)).le) (pow_nonneg hZ_pos.le _)
      · exact le_rfl]
    congr 1
    rw [show leafBlockWeight m B ωW Finset.univ d =
        ∑ αs : ↥(Finset.univ : Finset (Fin r)) → RuelleLeaf k B,
          (if ∀ u v, meetDepth (αs u) (αs v) = d u.1 v.1 then
            ∏ u, leafWeight m B ωW (αs u) else 0) from rfl,
      Finset.sum_div]
    let eSet : ↥(Finset.univ : Finset (Fin r)) ≃ Fin r :=
      ⟨fun u ↦ u.1, fun i ↦ ⟨i, Finset.mem_univ i⟩,
        fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
    let eFin :
        (Fin r → RuelleLeaf k B) ≃ (↥(Finset.univ : Finset (Fin r)) → RuelleLeaf k B) :=
      ⟨fun αs u ↦ αs u.1, fun αs i ↦ αs ⟨i, Finset.mem_univ i⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    refine Fintype.sum_equiv eFin _ _ fun αs ↦ ?_
    rw [ite_div, zero_div]
    by_cases h1 : ∀ i j : Fin r, meetDepth (αs i) (αs j) = d i j
    · have h2 : ∀ u v : ↥(Finset.univ : Finset (Fin r)),
          meetDepth (eFin αs u) (eFin αs v) = d u.1 v.1 := fun u v ↦ h1 u.1 v.1
      rw [ite_eq_left_iff.mpr (fun hn ↦ (hn h1).elim),
        ite_eq_left_iff.mpr (fun hn ↦ (hn h2).elim)]
      congr 1
      exact (Fintype.prod_equiv eSet
        (fun u ↦ leafWeight m B ωW (αs u.1)) (fun i ↦ leafWeight m B ωW (αs i))
        fun _ ↦ rfl).symm
    · have h2 : ¬ ∀ u v : ↥(Finset.univ : Finset (Fin r)),
          meetDepth (eFin αs u) (eFin αs v) = d u.1 v.1 :=
        fun hc ↦ h1 fun i j ↦ hc ⟨i, Finset.mem_univ i⟩ ⟨j, Finset.mem_univ j⟩
      rw [ite_eq_right_iff.mpr (fun ht ↦ (h1 ht).elim),
        ite_eq_right_iff.mpr (fun ht ↦ (h2 ht).elim)]
  have hF_ae : ∀ᵐ ωW ∂ruelleWeightMeasure k B,
      (Measure.pi fun _ : Fin r ↦
        ((ruelleLeafGibbsFn hk m hB ωW : ProbabilityMeasure _) :
          Measure (Metric.closedBall (0 : H) 1))) F =
        ENNReal.ofReal (leafBlockWeight m B ωW Finset.univ d / (ruelleTotalZ m B ωW) ^ r) :=
    (ae_ruelleWeightGood B).mono hF_eval
  have hint : Integrable (fun ωW : RuelleWeightState k B ↦
      leafBlockWeight m B ωW Finset.univ d / (ruelleTotalZ m B ωW) ^ r)
      (ruelleWeightMeasure k B) := by
    have hm : Measurable (fun ωW : RuelleWeightState k B ↦
        leafBlockWeight m B ωW Finset.univ d / (ruelleTotalZ m B ωW) ^ r) :=
      (measurable_leafBlockWeight m B Finset.univ d).div
        ((measurable_ruelleTotalZ m B).pow_const r)
    refine Integrable.of_bound hm.aestronglyMeasurable 1 ?_
    filter_upwards [ae_ruelleWeightGood B] with ωW hg
    have hZ_pos : 0 < ruelleTotalZ m B ωW := ruelleTotalZ_pos_of_good m B hB hg
    have hnn := leafBlockWeight_nonneg_of_good m B hB hg Finset.univ d
    have hle := leafBlockWeight_le_totalZ_pow_of_good m B hB hg Finset.univ d
    rw [Finset.card_univ, Fintype.card_fin] at hle
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hnn (pow_nonneg hZ_pos.le _))]
    exact (div_le_one (pow_pos hZ_pos r)).mpr hle
  have hnn_ae : 0 ≤ᵐ[ruelleWeightMeasure k B] fun ωW : RuelleWeightState k B ↦
      leafBlockWeight m B ωW Finset.univ d / (ruelleTotalZ m B ωW) ^ r :=
    (ae_ruelleWeightGood B).mono fun ωW hg ↦ div_nonneg
      (leafBlockWeight_nonneg_of_good m B hB hg Finset.univ d)
      (pow_nonneg (ruelleTotalZ_pos_of_good m B hB hg).le _)
  rw [measureReal_def, hmeas_E, lintegral_congr_ae hF_ae,
    ← ofReal_integral_eq_lintegral_ofReal hint hnn_ae, ENNReal.toReal_ofReal]
  exact integral_nonneg_of_ae hnn_ae

lemma exists_discrete_crp_overlap_law {k : ℕ} (hk : 1 ≤ k) {m : Fin k → ℝ}
    (hm : StrictRuelleWeights m) :
    ∃ ν : ProbabilityMeasure OverlapArray,
      IsReplicaOverlapLaw ν ∧
      (ν : Measure OverlapArray) unitPsdOverlapCone = 1 ∧
      HasUltrametricSupport ν ∧
      (ν : Measure OverlapArray)
        {Q | ∀ i j : ℕ, overlapCoord i j Q ∈ Set.range (unifGrid k)} = 1 ∧
      (ν : Measure OverlapArray) {Q | 0 ≤ overlapCoord 0 1 Q} = 1 ∧
      ∀ {r : ℕ}, 1 ≤ r → ∀ d : Fin r → Fin r → Fin (k + 1),
        (ν : Measure OverlapArray).real
            {Q | ∀ i j : Fin r, overlapCoord i j Q = unifGrid k (d i j)} =
          crpProb k m Finset.univ d := by
  have hm_nn : ∀ r : Fin k, 0 ≤ m r ∧ m r ≤ 1 :=
    fun r ↦ ⟨(hm.1 r).1.le, (hm.1 r).2.le⟩
  have hB_seq : ∀ D : ℕ, ∃ B : Fin k → ℕ, PosBranching B ∧
      ∀ r ∈ Finset.Ico 1 (D + 2), ∀ d : Fin r → Fin r → Fin (k + 1),
        |(∫ ωW : RuelleWeightState k B,
            leafBlockWeight m B ωW Finset.univ d / (ruelleTotalZ m B ωW) ^ r
              ∂ruelleWeightMeasure k B) -
          crpProb k m Finset.univ d| < 1 / ((D : ℝ) + 1) := fun D ↦ by
    obtain ⟨B, hB, _, hcrp⟩ := exists_posBranching_ruelle_parisi_and_crp_approx_upto 0 0 hm
      (monotone_const (α := Fin (k + 1))) le_rfl (D + 1)
      (by positivity : (0 : ℝ) < 1 / ((D : ℝ) + 1))
    exact ⟨B, hB, hcrp⟩
  choose B hB happrox using hB_seq
  let μs : ℕ → ProbabilityMeasure OverlapArray :=
    fun D ↦ ruelleLeafGibbsOverlapLaw hk m (hB D)
  obtain ⟨ν, φ, hφ_strict, hlim⟩ := exists_subseq_tendsto_probabilityMeasure_overlapArray μs
  have hprops := fun D ↦ ruelleLeafGibbsOverlapLaw_props hk m (hB D)
  have hrep : IsReplicaOverlapLaw ν :=
    isReplicaOverlapLaw_of_tendsto hlim fun t ↦ (hprops (φ t)).1
  have hunit : (ν : Measure OverlapArray) unitPsdOverlapCone = 1 :=
    unitPsdOverlapCone_measure_eq_one_of_tendsto hlim fun t ↦ (hprops (φ t)).2.1
  have hultra : HasUltrametricSupport ν :=
    hasUltrametricSupport_of_tendsto hlim fun t ↦ (hprops (φ t)).2.2.1
  have hG_closed : IsClosed
      ({Q : OverlapArray | ∀ i j : ℕ, overlapCoord i j Q ∈ Set.range (unifGrid k)}) := by
    have heq : {Q : OverlapArray | ∀ i j : ℕ, overlapCoord i j Q ∈ Set.range (unifGrid k)} =
        ⋂ i : ℕ, ⋂ j : ℕ, (overlapCoord i j) ⁻¹' Set.range (unifGrid k) := by
      ext Q; simp
    exact heq ▸ isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      (Set.finite_range _).isClosed.preimage (continuous_overlapCoord i j)
  have hG_one : (ν : Measure OverlapArray)
      {Q | ∀ i j : ℕ, overlapCoord i j Q ∈ Set.range (unifGrid k)} = 1 :=
    measure_closed_eq_one_of_tendsto_overlapArray hlim hG_closed fun t ↦ (hprops (φ t)).2.2.2.1
  have hpos_closed : IsClosed ({Q : OverlapArray | 0 ≤ overlapCoord 0 1 Q}) :=
    isClosed_le continuous_const (continuous_overlapCoord 0 1)
  have hpos_one : (ν : Measure OverlapArray) {Q | 0 ≤ overlapCoord 0 1 Q} = 1 :=
    measure_closed_eq_one_of_tendsto_overlapArray hlim hpos_closed fun t ↦ (hprops (φ t)).2.2.2.2
  have hcrp_exact : ∀ {r : ℕ}, 1 ≤ r → ∀ d : Fin r → Fin r → Fin (k + 1),
      (ν : Measure OverlapArray).real
          {Q | ∀ i j : Fin r, overlapCoord i j Q = unifGrid k (d i j)} =
        crpProb k m Finset.univ d := by
    intro r hr
    let E (d : Fin r → Fin r → Fin (k + 1)) : Set OverlapArray :=
      {Q | ∀ i j : Fin r, overlapCoord i j Q = unifGrid k (d i j)}
    have hE_closed (d : Fin r → Fin r → Fin (k + 1)) : IsClosed (E d) := by
      have heq : E d = ⋂ i : Fin r, ⋂ j : Fin r,
          (overlapCoord i j) ⁻¹' {unifGrid k (d i j)} := by
        ext Q; simp [E]
      exact heq ▸ isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
        isClosed_singleton.preimage (continuous_overlapCoord i j)
    have hE_le (d : Fin r → Fin r → Fin (k + 1)) :
        crpProb k m Finset.univ d ≤ (ν : Measure OverlapArray).real (E d) := by
      have ht_lim : Tendsto (fun t ↦ (μs (φ t) : Measure OverlapArray).real (E d))
          atTop (𝓝 (crpProb k m Finset.univ d)) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp
          (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
            Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0)) ε hε
        refine ⟨max N₁ r, fun t ht ↦ ?_⟩
        have hN_le : N₁ ≤ t := le_trans (le_max_left _ _) ht
        have hr_le : r ≤ t := le_trans (le_max_right _ _) ht
        have hφt : t ≤ φ t := hφ_strict.id_le t
        have hmem : r ∈ Finset.Ico 1 (φ t + 2) := Finset.mem_Ico.mpr ⟨hr, by omega⟩
        have hap := happrox (φ t) r hmem d
        rw [← ruelleLeafGibbsOverlapLaw_real_depth hk m (hB (φ t)) d] at hap
        have hN_bd := hN₁ (φ t + 1) (by omega)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN_bd
        rw [Real.dist_eq]
        exact lt_of_lt_of_le hap (by push_cast at hN_bd ⊢; exact hN_bd.le)
      have hport := limsup_measure_closed_le_of_tendsto_overlapArray hlim (hE_closed d)
      have hlim_enn : Tendsto (fun t ↦ (μs (φ t) : Measure OverlapArray) (E d))
          atTop (𝓝 (ENNReal.ofReal (crpProb k m Finset.univ d))) := by
        have hof : Tendsto (fun t ↦ ENNReal.ofReal
            ((μs (φ t) : Measure OverlapArray).real (E d))) atTop
            (𝓝 (ENNReal.ofReal (crpProb k m Finset.univ d))) :=
          ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht_lim
        exact hof.congr fun t ↦ by
          simp [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      have htop :
          ENNReal.ofReal (crpProb k m Finset.univ d) ≤ (ν : Measure OverlapArray) (E d) := by
        change limsup (fun t ↦ (μs (φ t) : Measure OverlapArray) (E d)) atTop ≤
          (ν : Measure OverlapArray) (E d) at hport
        rwa [hlim_enn.limsup_eq] at hport
      exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp htop
    have hdisj : Pairwise (fun d₁ d₂ ↦ Disjoint (E d₁) (E d₂)) := by
      intro d₁ d₂ hne
      rw [Set.disjoint_left]
      intro Q h1 h2
      apply hne
      ext i j
      exact congrArg Fin.val (unifGrid_injective hk ((h1 i j).symm.trans (h2 i j)))
    have hsum_le :
        ∑ d : Fin r → Fin r → Fin (k + 1), (ν : Measure OverlapArray).real (E d) ≤ 1 := by
      calc ∑ d : Fin r → Fin r → Fin (k + 1), (ν : Measure OverlapArray).real (E d)
          = (ν : Measure OverlapArray).real (⋃ d : Fin r → Fin r → Fin (k + 1), E d) := by
            symm
            exact measureReal_iUnion_fintype hdisj (fun d ↦ (hE_closed d).measurableSet)
        _ ≤ 1 := measureReal_le_one
    have hcrp1 := crpProb_sum_univ_eq_one (n := r) hm_nn hm.2.monotone
    have hle_sum : ∑ d : Fin r → Fin r → Fin (k + 1), crpProb k m Finset.univ d ≤
        ∑ d : Fin r → Fin r → Fin (k + 1), (ν : Measure OverlapArray).real (E d) :=
      Finset.sum_le_sum fun d _ ↦ hE_le d
    have hsum_eq : ∑ d : Fin r → Fin r → Fin (k + 1), crpProb k m Finset.univ d =
        ∑ d : Fin r → Fin r → Fin (k + 1), (ν : Measure OverlapArray).real (E d) :=
      le_antisymm hle_sum (by linarith)
    have hall := (Finset.sum_eq_sum_iff_of_le (fun d _ ↦ hE_le d)).mp hsum_eq
    intro d
    exact (hall d (Finset.mem_univ d)).symm
  exact ⟨ν, hrep, hunit, hultra, hG_one, hpos_one, fun hr d ↦ hcrp_exact hr d⟩

end RPCEmbeddingAndFiniteK

end ProbabilityTheory
