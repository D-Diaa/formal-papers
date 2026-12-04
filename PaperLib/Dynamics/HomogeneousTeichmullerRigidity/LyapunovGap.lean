module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.NatExtDrift
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Strict Subadditive Lyapunov Gap via Prokhorov Lifting

This module proves the strict subadditive gap `θ_U < Λ_k`
(`subadditiveConstant_comp_sub_proj1_lt`) between the top Lyapunov exponent `Λ_k` of the induced
symplectic cocycle on `wedgeFund g k hkg` (`1 ≤ k ≤ g`) and the complementary subadditive
exponent `θ_U` on `ker P_fwd`.

Using the Polish natural extension topology, continuous cutoffs, and measurable maximizing kernel
directions from `NatExtDrift`, we form tight empirical probability measures on
`RvNatExt π γ₀ × Proj1 (wedgeFund g k hkg)`, extract a Prokhorov cluster point `m` projecting
to `rvNatExtMeasure` that is invariant under the projective skew-product `F̃` and supported in
`ker P_fwd`, verify `θ_U ≤ ∫ φ₁ ∂m`, and apply
`integral_neg_of_ae_tendsto_atBot_birkhoffSum` to `φ₁ - φ_back ∘ fst` to conclude
`θ_U < Λ_k`. -/

@[expose] public section

universe u

open scoped InnerProductSpace BigOperators ENNReal NNReal BoundedContinuousFunction Matrix
open MeasureTheory Filter Topology ContinuousLinearMap InnerProductSpace Set Function

namespace Dynamics

section ProkhorovLift

private lemma integral_comp_mp {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {f : X → Y} (hf : MeasurePreserving f μ ν)
    {g : Y → ℝ} (hg : AEStronglyMeasurable g ν) :
    ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  rw [← integral_map hf.measurable.aemeasurable (by rwa [hf.map_eq]), hf.map_eq]

private lemma continuous_clm_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Continuous fun pq : (E →L[ℝ] E) × (E →L[ℝ] E) ↦ pq.1 ∘L pq.2 := by
  have heq :
      (fun pq : (E →L[ℝ] E) × (E →L[ℝ] E) ↦ pq.1 ∘L pq.2) = fun pq ↦ pq.1 * pq.2 :=
    funext fun pq ↦ (ContinuousLinearMap.mul_def pq.1 pq.2).symm
  rw [heq]
  exact continuous_mul

private lemma measurable_proj1_comp_norm {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {P Q : X → Proj1 E} (hP : Measurable P) (hQ : Measurable Q) :
    Measurable fun x ↦ ‖(P x).1 ∘L (Q x).1‖ := by
  let b := stdOrthonormalBasis ℝ E
  have hformula : ∀ R S : Proj1 E,
      ‖R.1 ∘L S.1‖ =
        Real.sqrt (∑ i, ∑ j, ⟪b j, S.1 (b i)⟫_ℝ * ⟪b i, R.1 (b j)⟫_ℝ) := by
    intro R S
    rcases R.2 with ⟨u, hu, hR⟩
    rcases S.2 with ⟨v, hv, hS⟩
    have hnorm : ‖R.1 ∘L S.1‖ = |⟪u, v⟫_ℝ| := by
      rw [hR, hS, rankOne_comp_rankOne, norm_smul, Real.norm_eq_abs, norm_rankOne,
        hu, hv, mul_one, mul_one]
    have hsum :
        (∑ i, ∑ j, ⟪b j, S.1 (b i)⟫_ℝ * ⟪b i, R.1 (b j)⟫_ℝ) = ⟪u, v⟫_ℝ ^ 2 := by
      have hterm : ∀ i j, ⟪b j, S.1 (b i)⟫_ℝ * ⟪b i, R.1 (b j)⟫_ℝ =
          (⟪v, b i⟫_ℝ * ⟪b i, u⟫_ℝ) * (⟪u, b j⟫_ℝ * ⟪b j, v⟫_ℝ) := fun i j ↦ by
        rw [hR, hS, rankOne_apply, rankOne_apply,
          real_inner_smul_right, real_inner_smul_right]
        ring
      simp_rw [hterm, ← Finset.mul_sum, b.sum_inner_mul_inner, ← Finset.sum_mul,
        b.sum_inner_mul_inner, real_inner_comm v u, sq]
    rw [hnorm, hsum, Real.sqrt_sq_eq_abs]
  simp_rw [hformula]
  refine Measurable.sqrt
    (Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦ ?_)
  have h1 : Continuous fun S : Proj1 E ↦ ⟪b j, S.1 (b i)⟫_ℝ :=
    continuous_const.inner ((ContinuousLinearMap.apply ℝ E (b i)).continuous.comp
      continuous_subtype_val)
  have h2 : Continuous fun R : Proj1 E ↦ ⟪b i, R.1 (b j)⟫_ℝ :=
    continuous_const.inner ((ContinuousLinearMap.apply ℝ E (b j)).continuous.comp
      continuous_subtype_val)
  exact (h1.measurable.comp hQ).mul (h2.measurable.comp hP)

private lemma proj1_comp_projAct_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {M : E →L[ℝ] E} (hM : Function.Injective M)
    (hM_adj : Function.Injective M.adjoint) {P P' Q : Proj1 E}
    (hP : P = projAct M.adjoint hM_adj P') (hPQ : P.1 ∘L Q.1 = 0) :
    P'.1 ∘L (projAct M hM Q).1 = 0 := by
  have hQ_sub : (ContinuousLinearMap.id ℝ E - P.1) ∘L Q.1 = Q.1 := by
    rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.id_comp, hPQ, sub_zero]
  have hsub := sub_proj1_comp_of_adjoint_projAct hM_adj P'
  rw [← hP] at hsub
  have hP'MQ : P'.1 ∘L (M ∘L Q.1) = 0 := by
    calc P'.1 ∘L (M ∘L Q.1)
        = P'.1 ∘L (M ∘L ((ContinuousLinearMap.id ℝ E - P.1) ∘L Q.1)) := by rw [hQ_sub]
      _ = P'.1 ∘L ((M ∘L (ContinuousLinearMap.id ℝ E - P.1)) ∘L Q.1) := by
            rw [ContinuousLinearMap.comp_assoc]
      _ = P'.1 ∘L (((ContinuousLinearMap.id ℝ E - P'.1) ∘L M ∘L
            (ContinuousLinearMap.id ℝ E - P.1)) ∘L Q.1) := by
            conv_lhs => rw [hsub]
      _ = (P'.1 ∘L (ContinuousLinearMap.id ℝ E - P'.1)) ∘L
            ((M ∘L (ContinuousLinearMap.id ℝ E - P.1)) ∘L Q.1) := by
            simp only [ContinuousLinearMap.comp_assoc]
      _ = 0 := by
            rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id, proj1_idem, sub_self,
              ContinuousLinearMap.zero_comp]
  rw [projAct_val, ContinuousLinearMap.comp_smul, ← ContinuousLinearMap.comp_assoc,
    ← ContinuousLinearMap.comp_assoc, hP'MQ, ContinuousLinearMap.zero_comp, smul_zero]

private lemma tendsto_atBot_log_norm_ratio_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {A : ℕ → E →L[ℝ] E} (hA_inj : ∀ n, Function.Injective (A n))
    (hA_ge1 : ∀ n, 1 ≤ ‖A n‖) {P_f Q P_b : Proj1 E}
    (hker : P_f.1 ∘L Q.1 = 0) (htrans : P_b.1 ∘L P_f.1 ≠ 0)
    (hsub0 : Tendsto (fun n ↦
      ‖A n ∘L (ContinuousLinearMap.id ℝ E - P_f.1)‖ / ‖A n‖) atTop (𝓝 0))
    (hvec : ∀ v : E, Tendsto (fun n ↦ ‖A n v‖ / ‖A n‖) atTop (𝓝 ‖P_f.1 v‖)) :
    Tendsto (fun n ↦
      Real.log ‖A n ∘L Q.1‖ - Real.log ‖A n ∘L P_b.1‖) atTop atBot := by
  have hQ_sub : (ContinuousLinearMap.id ℝ E - P_f.1) ∘L Q.1 = Q.1 := by
    rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.id_comp, hker, sub_zero]
  have hQ_ratio0 : Tendsto (fun n ↦ ‖A n ∘L Q.1‖ / ‖A n‖) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsub0
      (fun n ↦ div_nonneg (norm_nonneg _) (norm_nonneg _)) (fun n ↦ ?_)
    refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
    calc ‖A n ∘L Q.1‖
        = ‖A n ∘L ((ContinuousLinearMap.id ℝ E - P_f.1) ∘L Q.1)‖ := by rw [hQ_sub]
      _ = ‖(A n ∘L (ContinuousLinearMap.id ℝ E - P_f.1)) ∘L Q.1‖ := by
            rw [ContinuousLinearMap.comp_assoc]
      _ ≤ ‖A n ∘L (ContinuousLinearMap.id ℝ E - P_f.1)‖ * ‖Q.1‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
      _ = ‖A n ∘L (ContinuousLinearMap.id ℝ E - P_f.1)‖ := by rw [proj1_norm_val, mul_one]
  have hQ_pos : ∀ n, 0 < ‖A n ∘L Q.1‖ / ‖A n‖ := fun n ↦
    div_pos (norm_comp_proj1_pos (hA_inj n) Q) (lt_of_lt_of_le one_pos (hA_ge1 n))
  have hlog_Q : Tendsto (fun n ↦ Real.log (‖A n ∘L Q.1‖ / ‖A n‖)) atTop atBot :=
    Real.tendsto_log_nhdsGT_zero.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hQ_ratio0
        (Eventually.of_forall hQ_pos))
  rcases P_b.2 with ⟨u, hu, hPb⟩
  have hPf_u_pos : 0 < ‖P_f.1 u‖ := by
    have hcomm : P_f.1 ∘L P_b.1 ≠ 0 := (proj1_comp_ne_zero_comm P_b P_f).mp htrans
    rw [← norm_comp_proj1_of_unit P_f.1 hu hPb]
    exact norm_pos_iff.mpr hcomm
  have hlog_Pb : Tendsto (fun n ↦ Real.log (‖A n ∘L P_b.1‖ / ‖A n‖))
      atTop (𝓝 (Real.log ‖P_f.1 u‖)) := by
    have hnorm : ∀ n, ‖A n ∘L P_b.1‖ = ‖A n u‖ :=
      fun n ↦ norm_comp_proj1_of_unit (A n) hu hPb
    simp_rw [hnorm]
    exact (Real.continuousAt_log hPf_u_pos.ne').tendsto.comp (hvec u)
  have hdiff : Tendsto (fun n ↦
      Real.log (‖A n ∘L Q.1‖ / ‖A n‖) - Real.log (‖A n ∘L P_b.1‖ / ‖A n‖))
      atTop atBot := by
    simpa only [sub_eq_add_neg] using hlog_Q.atBot_add hlog_Pb.neg
  refine hdiff.congr fun n ↦ ?_
  have hApos : 0 < ‖A n‖ := lt_of_lt_of_le one_pos (hA_ge1 n)
  rw [Real.log_div (norm_comp_proj1_pos (hA_inj n) Q).ne' hApos.ne',
    Real.log_div (norm_comp_proj1_pos (hA_inj n) P_b).ne' hApos.ne']
  ring

private lemma integrable_finset_sum_measure {X ι : Type*} [MeasurableSpace X]
    {s : Finset ι} {μ : ι → Measure X} {f : X → ℝ}
    (hf : ∀ i ∈ s, Integrable f (μ i)) : Integrable f (∑ i ∈ s, μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [integrable_zero_measure]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add_measure
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_measure {X ι : Type*} [MeasurableSpace X]
    {s : Finset ι} {μ : ι → Measure X} {f : X → ℝ}
    (hf : ∀ i ∈ s, Integrable f (μ i)) :
    ∫ x, f x ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫ x, f x ∂(μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      integral_add_measure (hf a (Finset.mem_insert_self a t))
        (integrable_finset_sum_measure fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma mem_closed_of_clusterPt {X : Type*} [TopologicalSpace X] {f : ℕ → X} {a : X}
    (hclust : ClusterPt a (Filter.map f atTop)) {C : Set X} (hC : IsClosed C)
    (hev : ∀ᶠ n in atTop, f n ∈ C) : a ∈ C :=
  isClosed_iff_clusterPt.mp hC a (hclust.mono (Filter.le_principal_iff.mpr hev))

private lemma continuousOn_biUnion_rvCylOpen {𝒜 : Type u} [Fintype 𝒜] [Nonempty 𝒜]
    {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜)
    {γ₀ : List Bool} (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β)
    {S : Finset (FirstReturnWord π γ₀)} {f : RvNatExt π γ₀ × Y → Z}
    (hf : ∀ η : FirstReturnWord π γ₀,
      ContinuousOn f {p : RvNatExt π γ₀ × Y | p.1 0 ∈ rvCylOpen π γ₀ η}) :
    ContinuousOn f
      {p : RvNatExt π γ₀ × Y | p.1 0 ∈ ⋃ η ∈ S, rvCylOpen π γ₀ η} := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_iff_continuousAt.mpr fun ⟨p, hp⟩ ↦ ?_
  obtain ⟨η, -, hpη⟩ := Set.mem_iUnion₂.mp hp
  have hO : IsOpen {q : RvNatExt π γ₀ × Y | q.1 0 ∈ rvCylOpen π γ₀ η} :=
    (isOpen_rvCylOpen hπ hm hγ₀_pos η).preimage ((continuous_apply 0).comp continuous_fst)
  exact ((hf η).continuousAt (hO.mem_nhds hpη)).comp continuous_subtype_val.continuousAt

private lemma measurePreserving_of_cesaro_clusterPt {𝒜 : Type u} [Fintype 𝒜] [Nonempty 𝒜]
    {Y : Type*} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜)
    {γ₀ : List Bool} (hγ₀_loop : fvPathPerm γ₀ π = π)
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) (hunb : IsUnbordered γ₀)
    {T : RvNatExt π γ₀ × Y → RvNatExt π γ₀ × Y} (hT_meas : Measurable T)
    (hT_contOn : ∀ η : FirstReturnWord π γ₀,
      ContinuousOn T {p : RvNatExt π γ₀ × Y | p.1 0 ∈ rvCylOpen π γ₀ η})
    {μseq : ℕ → Measure (RvNatExt π γ₀ × Y)}
    (hμseq_prob : ∀ n, IsProbabilityMeasure (μseq n))
    {mSeq : ℕ → ProbabilityMeasure (RvNatExt π γ₀ × Y)}
    (hmSeq_eq : ∀ n, (mSeq n : Measure (RvNatExt π γ₀ × Y)) =
      (((n + 1 : ℕ) : ℝ≥0∞))⁻¹ • ∑ j ∈ Finset.range (n + 1), (μseq n).map (T^[j]))
    (hmp_p0_seq : ∀ n, MeasurePreserving (fun p : RvNatExt π γ₀ × Y ↦ p.1 0)
      (mSeq n : Measure _) (rvInvMeasureCyl π γ₀))
    {m : ProbabilityMeasure (RvNatExt π γ₀ × Y)}
    (hm_clust : ClusterPt m (Filter.map mSeq atTop))
    (hmp_p0_m : MeasurePreserving (fun p : RvNatExt π γ₀ × Y ↦ p.1 0)
      (m : Measure _) (rvInvMeasureCyl π γ₀)) :
    MeasurePreserving T (m : Measure (RvNatExt π γ₀ × Y)) (m : Measure _) := by
  let νc := rvInvMeasureCyl π γ₀
  have _ : IsProbabilityMeasure νc := isProbabilityMeasure_rvInvMeasureCyl hπ hm hγ₀_pos hunb
  have _ : IsProbabilityMeasure ((m : Measure _).map T) :=
    ⟨by rw [Measure.map_apply hT_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  refine ⟨hT_meas, ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_⟩
  rw [integral_map hT_meas.aemeasurable f.continuous.aestronglyMeasurable]
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  rw [Real.dist_eq]
  let Mf : ℝ := ‖f‖ + 1
  have hMf_pos : 0 < Mf := by positivity
  obtain ⟨S, W, χ, hW_closed, hWU, hχ_cont, hχ_bd, hχ0, hχ_int⟩ :=
    exists_cutoff_rvCylCompact hπ hm hγ₀_loop hγ₀_pos hunb (Φ := fun _ ↦ (1 : ℝ))
      (fun _ ↦ zero_le_one) (integrable_const 1) (ε := ε / (8 * Mf)) (by positivity)
  have hU_open : IsOpen (⋃ η ∈ S, rvCylOpen π γ₀ η) :=
    isOpen_biUnion fun η _ ↦ isOpen_rvCylOpen hπ hm hγ₀_pos η
  have hT_on_U := continuousOn_biUnion_rvCylOpen hπ hm hγ₀_pos (S := S) hT_contOn
  have hg1_cont : Continuous fun p : RvNatExt π γ₀ × Y ↦ χ (p.1 0) * f (T p) :=
    continuous_cutoff_mul hU_open hW_closed hWU hχ_cont hχ0
      (f.continuous.comp_continuousOn hT_on_U)
  have hg2_cont : Continuous fun p : RvNatExt π γ₀ × Y ↦ χ (p.1 0) * f p :=
    (hχ_cont.comp ((continuous_apply 0).comp continuous_fst)).mul f.continuous
  let g_diff : (RvNatExt π γ₀ × Y) →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfBound ⟨fun p ↦ χ (p.1 0) * f (T p) - χ (p.1 0) * f p,
      hg1_cont.sub hg2_cont⟩ (4 * ‖f‖) fun p q ↦ by
      rw [Real.dist_eq]
      have hbd : ∀ r : RvNatExt π γ₀ × Y,
          |χ (r.1 0) * f (T r) - χ (r.1 0) * f r| ≤ 2 * ‖f‖ := by
        intro r
        calc |χ (r.1 0) * f (T r) - χ (r.1 0) * f r|
            ≤ |χ (r.1 0) * f (T r)| + |χ (r.1 0) * f r| := abs_sub _ _
          _ = χ (r.1 0) * |f (T r)| + χ (r.1 0) * |f r| := by
                rw [abs_mul, abs_mul, abs_of_nonneg (hχ_bd _).1]
          _ ≤ 1 * ‖f‖ + 1 * ‖f‖ :=
                add_le_add
                  (mul_le_mul (hχ_bd _).2 (f.norm_coe_le_norm _) (abs_nonneg _) zero_le_one)
                  (mul_le_mul (hχ_bd _).2 (f.norm_coe_le_norm _) (abs_nonneg _) zero_le_one)
          _ = 2 * ‖f‖ := by ring
      calc |(χ (p.1 0) * f (T p) - χ (p.1 0) * f p) -
            (χ (q.1 0) * f (T q) - χ (q.1 0) * f q)|
          ≤ |χ (p.1 0) * f (T p) - χ (p.1 0) * f p| +
            |χ (q.1 0) * f (T q) - χ (q.1 0) * f q| := abs_sub _ _
        _ ≤ 2 * ‖f‖ + 2 * ‖f‖ := add_le_add (hbd p) (hbd q)
        _ = 4 * ‖f‖ := by ring
  have herr_κ : ∀ (κ : Measure (RvNatExt π γ₀ × Y)), IsProbabilityMeasure κ →
      MeasurePreserving (fun p : RvNatExt π γ₀ × Y ↦ p.1 0) κ νc →
      |(∫ p, f (T p) ∂κ - ∫ p, f p ∂κ) - ∫ p, g_diff p ∂κ| ≤ ε / 4 := by
    intro κ _ hmpκ
    have hf1 : Integrable (fun p ↦ f (T p)) κ :=
      Integrable.of_bound (f.continuous.measurable.comp hT_meas).aestronglyMeasurable ‖f‖
        (Eventually.of_forall fun p ↦ f.norm_coe_le_norm _)
    have hf2 : Integrable (fun p ↦ f p) κ := f.integrable κ
    have hg_int : Integrable (fun p ↦ g_diff p) κ := g_diff.integrable κ
    have h12 : Integrable (fun p ↦ f (T p) - f p) κ := hf1.sub hf2
    have heq_sub : (∫ p, f (T p) ∂κ - ∫ p, f p ∂κ) - ∫ p, g_diff p ∂κ =
        ∫ p, ((1 - χ (p.1 0)) * (f (T p) - f p)) ∂κ := by
      rw [← integral_sub hf1 hf2, ← integral_sub h12 hg_int]
      refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
      change (f (T p) - f p) - (χ (p.1 0) * f (T p) - χ (p.1 0) * f p) = _
      ring
    rw [heq_sub]
    have h1χ_int :
        Integrable (fun p : RvNatExt π γ₀ × Y ↦ (2 * ‖f‖) * (1 - χ (p.1 0))) κ := by
      have hbase : Integrable (fun y : RvCylCompact π γ₀ ↦ 1 - χ y) νc :=
        Integrable.of_bound (continuous_const.sub hχ_cont).aestronglyMeasurable 1
          (Eventually.of_forall fun y ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hχ_bd y).2)]
            linarith [(hχ_bd y).1])
      have hbase' : Integrable (fun p : RvNatExt π γ₀ × Y ↦ 1 - χ (p.1 0)) κ :=
        memLp_one_iff_integrable.mp
          ((memLp_one_iff_integrable.mpr hbase).comp_measurePreserving hmpκ)
      exact hbase'.const_mul (2 * ‖f‖)
    calc |∫ p, (1 - χ (p.1 0)) * (f (T p) - f p) ∂κ|
        ≤ ∫ p, |(1 - χ (p.1 0)) * (f (T p) - f p)| ∂κ := abs_integral_le_integral_abs
      _ ≤ ∫ p, (2 * ‖f‖) * (1 - χ (p.1 0)) ∂κ := by
            refine integral_mono
              (((hf1.sub hf2).sub hg_int).congr (Eventually.of_forall fun p ↦ by
                change (f (T p) - f p) - (χ (p.1 0) * f (T p) - χ (p.1 0) * f p) = _
                ring)).abs h1χ_int fun p ↦ ?_
            rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hχ_bd _).2)]
            have hdiff : |f (T p) - f p| ≤ 2 * ‖f‖ := by
              calc |f (T p) - f p| ≤ |f (T p)| + |f p| := abs_sub _ _
                _ ≤ ‖f‖ + ‖f‖ := add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _)
                _ = 2 * ‖f‖ := by ring
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_right hdiff (sub_nonneg.mpr (hχ_bd _).2)
      _ = (2 * ‖f‖) * ∫ y, (1 - χ y) * 1 ∂νc := by
            rw [integral_const_mul]
            congr 1
            simp_rw [mul_one]
            exact integral_comp_mp hmpκ (continuous_const.sub hχ_cont).aestronglyMeasurable
      _ ≤ (2 * ‖f‖) * (ε / (8 * Mf)) :=
            mul_le_mul_of_nonneg_left hχ_int.le (by positivity)
      _ ≤ ε / 4 := by
            have hle2 : 2 * ‖f‖ ≤ 2 * Mf := by dsimp only [Mf]; linarith
            calc (2 * ‖f‖) * (ε / (8 * Mf))
                ≤ (2 * Mf) * (ε / (8 * Mf)) :=
                    mul_le_mul_of_nonneg_right hle2 (by positivity)
              _ = ε / 4 := by field_simp [hMf_pos.ne']; ring
  have hseq_tele : ∀ n : ℕ,
      |∫ p, f (T p) ∂(mSeq n) - ∫ p, f p ∂(mSeq n)| ≤
        (2 * ‖f‖) / ((n + 1 : ℕ) : ℝ) := by
    intro n
    have _ : IsProbabilityMeasure (μseq n) := hμseq_prob n
    have h_int_j : ∀ (h : RvNatExt π γ₀ × Y → ℝ),
        Measurable h → (∀ p, ‖h p‖ ≤ ‖f‖) →
        ∫ p, h p ∂(mSeq n) = (((n + 1 : ℕ) : ℝ))⁻¹ *
          ∑ j ∈ Finset.range (n + 1), ∫ p, h (T^[j] p) ∂(μseq n) := by
      intro h hh_meas hh_bd
      rw [hmSeq_eq n, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        smul_eq_mul]
      congr 1
      rw [integral_finset_sum_measure fun j _ ↦
        Integrable.of_bound hh_meas.aestronglyMeasurable ‖f‖ (Eventually.of_forall hh_bd)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      exact integral_map (hT_meas.iterate j).aemeasurable hh_meas.aestronglyMeasurable
    have h1 := h_int_j (fun p ↦ f (T p)) (f.continuous.measurable.comp hT_meas)
      (fun p ↦ f.norm_coe_le_norm _)
    have h2 := h_int_j (fun p ↦ f p) f.continuous.measurable (fun p ↦ f.norm_coe_le_norm _)
    rw [h1, h2, ← mul_sub, ← Finset.sum_sub_distrib]
    have hsum : ∑ j ∈ Finset.range (n + 1),
          (∫ p, f (T (T^[j] p)) ∂(μseq n) - ∫ p, f (T^[j] p) ∂(μseq n)) =
        ∫ p, f (T^[n + 1] p) ∂(μseq n) - ∫ p, f p ∂(μseq n) := by
      have hrew : ∀ j,
          ∫ p, f (T (T^[j] p)) ∂(μseq n) = ∫ p, f (T^[j + 1] p) ∂(μseq n) := fun j ↦ by
        simp_rw [← Function.iterate_succ_apply']
      simp_rw [hrew]
      simpa using Finset.sum_range_sub (fun j ↦ ∫ p, f (T^[j] p) ∂(μseq n)) (n + 1)
    rw [hsum, abs_mul, abs_of_nonneg (by positivity), div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc |∫ p, f (T^[n + 1] p) ∂(μseq n) - ∫ p, f p ∂(μseq n)|
        ≤ |∫ p, f (T^[n + 1] p) ∂(μseq n)| + |∫ p, f p ∂(μseq n)| := abs_sub _ _
      _ ≤ ‖f‖ + ‖f‖ := add_le_add
          (calc |∫ p, f (T^[n + 1] p) ∂(μseq n)|
              ≤ ∫ p, ‖f (T^[n + 1] p)‖ ∂(μseq n) := abs_integral_le_integral_abs
            _ ≤ ∫ _p, ‖f‖ ∂(μseq n) := integral_mono
                  (Integrable.of_bound
                    (f.continuous.measurable.comp (hT_meas.iterate _)).aestronglyMeasurable
                    ‖f‖ (Eventually.of_forall fun p ↦ f.norm_coe_le_norm _)).norm
                  (integrable_const _) (fun p ↦ f.norm_coe_le_norm _)
            _ = ‖f‖ := by simp)
          (calc |∫ p, f p ∂(μseq n)|
              ≤ ∫ p, ‖f p‖ ∂(μseq n) := abs_integral_le_integral_abs
            _ ≤ ∫ _p, ‖f‖ ∂(μseq n) := integral_mono (f.integrable _).norm
                  (integrable_const _) (fun p ↦ f.norm_coe_le_norm _)
            _ = ‖f‖ := by simp)
      _ = 2 * ‖f‖ := by ring
  have hev_gd : ∀ᶠ n in atTop,
      ∫ p, g_diff p ∂(mSeq n : Measure _) ∈ Set.Icc (-(ε / 2)) (ε / 2) := by
    have htend0 :
        Tendsto (fun n : ℕ ↦ (2 * ‖f‖) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv, mul_zero] using (tendsto_const_nhds (x := 2 * ‖f‖)).mul
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
    have hev_small : ∀ᶠ n : ℕ in atTop, (2 * ‖f‖) / ((n + 1 : ℕ) : ℝ) < ε / 4 :=
      (tendsto_order.mp htend0).2 (ε / 4) (by positivity)
    filter_upwards [hev_small] with n hn
    have h1 :
        |∫ p, f (T p) ∂(mSeq n : Measure _) - ∫ p, f p ∂(mSeq n : Measure _)| ≤ ε / 4 :=
      (hseq_tele n).trans hn.le
    have h2 := herr_κ (mSeq n : Measure _) (mSeq n).prop (hmp_p0_seq n)
    have h3 : |∫ p, g_diff p ∂(mSeq n : Measure _)| ≤ ε / 2 := by
      have htri := abs_sub_le (∫ p, g_diff p ∂(mSeq n : Measure _))
        (∫ p, f (T p) ∂(mSeq n : Measure _) - ∫ p, f p ∂(mSeq n : Measure _)) 0
      rw [sub_zero, sub_zero, abs_sub_comm (∫ p, g_diff p ∂(mSeq n : Measure _))] at htri
      linarith
    exact abs_le.mp h3
  have hcont_gd : Continuous fun κ : ProbabilityMeasure (RvNatExt π γ₀ × Y) ↦
      ∫ p, g_diff p ∂(κ : Measure _) :=
    ProbabilityMeasure.continuous_integral_boundedContinuousFunction g_diff
  have hm_gd : ∫ p, g_diff p ∂(m : Measure _) ∈ Set.Icc (-(ε / 2)) (ε / 2) :=
    mem_closed_of_clusterPt (hm_clust.map hcont_gd.continuousAt tendsto_map) isClosed_Icc hev_gd
  have hm_gd_abs : |∫ p, g_diff p ∂(m : Measure _)| ≤ ε / 2 := abs_le.mpr hm_gd
  have hm_err := herr_κ (m : Measure _) inferInstance hmp_p0_m
  have htri := abs_sub_le
    (∫ p, f (T p) ∂(m : Measure _) - ∫ p, f p ∂(m : Measure _))
    (∫ p, g_diff p ∂(m : Measure _)) 0
  simp only [sub_zero] at htri
  linarith

private lemma ae_ker_of_clusterPt {𝒜 : Type u} [Fintype 𝒜] [Nonempty 𝒜]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜)
    {γ₀ : List Bool} (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β)
    (hunb : IsUnbordered γ₀)
    {P_fwd : (𝒜 → ℝ) → Proj1 E} (hPfwd_meas : Measurable P_fwd)
    {mSeq : ℕ → ProbabilityMeasure (RvNatExt π γ₀ × Proj1 E)}
    (hmp_p0_seq : ∀ n, MeasurePreserving (fun p : RvNatExt π γ₀ × Proj1 E ↦ p.1 0)
      (mSeq n : Measure _) (rvInvMeasureCyl π γ₀))
    (hker_seq_zero : ∀ n,
      ∫ p, ‖(P_fwd (p.1 0).1).1 ∘L p.2.1‖
        ∂(mSeq n : Measure (RvNatExt π γ₀ × Proj1 E)) = 0)
    {m : ProbabilityMeasure (RvNatExt π γ₀ × Proj1 E)}
    (hm_clust : ClusterPt m (Filter.map mSeq atTop))
    (hmp_p0_m : MeasurePreserving (fun p : RvNatExt π γ₀ × Proj1 E ↦ p.1 0)
      (m : Measure _) (rvInvMeasureCyl π γ₀)) :
    ∀ᵐ p ∂(m : Measure (RvNatExt π γ₀ × Proj1 E)),
      (P_fwd (p.1 0).1).1 ∘L p.2.1 = 0 := by
  let νc := rvInvMeasureCyl π γ₀
  have _ : IsProbabilityMeasure νc := isProbabilityMeasure_rvInvMeasureCyl hπ hm hγ₀_pos hunb
  have _ : CompactSpace (RvCylCompact π γ₀) :=
    isCompact_iff_compactSpace.mp (isCompact_closure_rvSimplexCyl hπ hm hγ₀_pos)
  let kerNorm : RvNatExt π γ₀ × Proj1 E → ℝ :=
    fun p ↦ ‖(P_fwd (p.1 0).1).1 ∘L p.2.1‖
  have hkerNorm_meas : Measurable kerNorm :=
    measurable_proj1_comp_norm
      (hPfwd_meas.comp (measurable_subtype_coe.comp
        ((measurable_pi_apply (a := (0 : ℕ))).comp measurable_fst)))
      measurable_snd
  have hkerNorm_le1 : ∀ p : RvNatExt π γ₀ × Proj1 E, ‖kerNorm p‖ ≤ 1 := fun p ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    calc ‖(P_fwd (p.1 0).1).1 ∘L p.2.1‖
        ≤ ‖(P_fwd (p.1 0).1).1‖ * ‖p.2.1‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ = 1 := by rw [proj1_norm_val, proj1_norm_val, mul_one]
  have hker_int_m : Integrable kerNorm (m : Measure (RvNatExt π γ₀ × Proj1 E)) :=
    Integrable.of_bound hkerNorm_meas.aestronglyMeasurable 1 (Eventually.of_forall hkerNorm_le1)
  have hker_zero_m : ∫ p, kerNorm p ∂(m : Measure _) = 0 := by
    refine le_antisymm ?_ (integral_nonneg fun _ ↦ norm_nonneg _)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    have hPfwd_cyl_int : Integrable (fun y : RvCylCompact π γ₀ ↦ (P_fwd y.1).1) νc :=
      Integrable.of_bound
        (continuous_subtype_val.measurable.comp (hPfwd_meas.comp
          measurable_subtype_coe)).aestronglyMeasurable
        1 (Eventually.of_forall fun y ↦ by rw [proj1_norm_val])
    obtain ⟨H, -, hH_err, hH_cont, -⟩ :=
      hPfwd_cyl_int.exists_hasCompactSupport_integral_sub_le (half_pos hε)
    obtain ⟨MH, -, hMH⟩ :
        ∃ M : ℝ, 0 ≤ M ∧ ∀ y : RvCylCompact π γ₀, ‖H y‖ ≤ M := by
      obtain ⟨M, hM⟩ :=
        (isCompact_univ.image hH_cont.norm).isBounded.subset_closedBall (0 : ℝ)
      refine ⟨max 0 M, le_max_left _ _, fun y ↦ ?_⟩
      have hmem : ‖H y‖ ∈ Metric.closedBall (0 : ℝ) M := hM ⟨y, Set.mem_univ y, rfl⟩
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hmem
      exact le_trans hmem (le_max_right _ _)
    have hhH_cont :
        Continuous fun p : RvNatExt π γ₀ × Proj1 E ↦ ‖H (p.1 0) ∘L p.2.1‖ :=
      (continuous_clm_comp.comp
        ((hH_cont.comp ((continuous_apply 0).comp continuous_fst)).prodMk
          (continuous_subtype_val.comp continuous_snd))).norm
    let hH_bcf : (RvNatExt π γ₀ × Proj1 E) →ᵇ ℝ :=
      BoundedContinuousFunction.mkOfBound ⟨fun p ↦ ‖H (p.1 0) ∘L p.2.1‖, hhH_cont⟩
        (2 * MH) fun p q ↦ by
          rw [Real.dist_eq]
          have hle_MH : ∀ r : RvNatExt π γ₀ × Proj1 E,
              ‖H (r.1 0) ∘L r.2.1‖ ≤ MH := fun r ↦ by
            calc ‖H (r.1 0) ∘L r.2.1‖ ≤ ‖H (r.1 0)‖ * ‖r.2.1‖ :=
                  ContinuousLinearMap.opNorm_comp_le _ _
              _ = ‖H (r.1 0)‖ := by rw [proj1_norm_val, mul_one]
              _ ≤ MH := hMH (r.1 0)
          calc |‖H (p.1 0) ∘L p.2.1‖ - ‖H (q.1 0) ∘L q.2.1‖|
              ≤ |‖H (p.1 0) ∘L p.2.1‖| + |‖H (q.1 0) ∘L q.2.1‖| := abs_sub _ _
            _ = ‖H (p.1 0) ∘L p.2.1‖ + ‖H (q.1 0) ∘L q.2.1‖ := by
                  rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
            _ ≤ MH + MH := add_le_add (hle_MH p) (hle_MH q)
            _ = 2 * MH := by ring
    have hdiff_κ : ∀ (κ : Measure (RvNatExt π γ₀ × Proj1 E)), IsProbabilityMeasure κ →
        MeasurePreserving (fun p : RvNatExt π γ₀ × Proj1 E ↦ p.1 0) κ νc →
        |∫ p, kerNorm p ∂κ - ∫ p, hH_bcf p ∂κ| ≤ ε / 2 := by
      intro κ _ hmpκ
      have hker_int_κ : Integrable kerNorm κ :=
        Integrable.of_bound hkerNorm_meas.aestronglyMeasurable 1
          (Eventually.of_forall hkerNorm_le1)
      have hhH_int_κ : Integrable (fun p ↦ hH_bcf p) κ := hH_bcf.integrable κ
      have hnorm_sub_int :
          Integrable (fun y : RvCylCompact π γ₀ ↦ ‖(P_fwd y.1).1 - H y‖) νc :=
        (hPfwd_cyl_int.sub (hH_cont.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))).norm
      have hnorm_sub_κ : Integrable (fun p : RvNatExt π γ₀ × Proj1 E ↦
          ‖(P_fwd (p.1 0).1).1 - H (p.1 0)‖) κ :=
        memLp_one_iff_integrable.mp
          ((memLp_one_iff_integrable.mpr hnorm_sub_int).comp_measurePreserving hmpκ)
      calc |∫ p, kerNorm p ∂κ - ∫ p, hH_bcf p ∂κ|
          = |∫ p, (kerNorm p - hH_bcf p) ∂κ| := by rw [← integral_sub hker_int_κ hhH_int_κ]
        _ ≤ ∫ p, |kerNorm p - hH_bcf p| ∂κ := abs_integral_le_integral_abs
        _ ≤ ∫ p, ‖(P_fwd (p.1 0).1).1 - H (p.1 0)‖ ∂κ := by
              refine integral_mono (hker_int_κ.sub hhH_int_κ).abs hnorm_sub_κ fun p ↦ ?_
              calc |‖(P_fwd (p.1 0).1).1 ∘L p.2.1‖ - ‖H (p.1 0) ∘L p.2.1‖|
                  ≤ ‖(P_fwd (p.1 0).1).1 ∘L p.2.1 - H (p.1 0) ∘L p.2.1‖ :=
                    abs_norm_sub_norm_le _ _
                _ = ‖((P_fwd (p.1 0).1).1 - H (p.1 0)) ∘L p.2.1‖ := by
                    rw [ContinuousLinearMap.sub_comp]
                _ ≤ ‖(P_fwd (p.1 0).1).1 - H (p.1 0)‖ * ‖p.2.1‖ :=
                    ContinuousLinearMap.opNorm_comp_le _ _
                _ = ‖(P_fwd (p.1 0).1).1 - H (p.1 0)‖ := by rw [proj1_norm_val, mul_one]
        _ = ∫ y, ‖(P_fwd y.1).1 - H y‖ ∂νc :=
              integral_comp_mp hmpκ hnorm_sub_int.aestronglyMeasurable
        _ ≤ ε / 2 := hH_err
    have hev_hH :
        ∀ᶠ n in atTop, ∫ p, hH_bcf p ∂(mSeq n : Measure _) ∈ Set.Iic (ε / 2) := by
      refine Eventually.of_forall fun n ↦ ?_
      have h1 := hdiff_κ (mSeq n : Measure _) (mSeq n).prop (hmp_p0_seq n)
      rw [hker_seq_zero n, zero_sub, abs_neg] at h1
      exact (le_abs_self _).trans h1
    have hcont_hH : Continuous fun κ : ProbabilityMeasure (RvNatExt π γ₀ × Proj1 E) ↦
        ∫ p, hH_bcf p ∂(κ : Measure _) :=
      ProbabilityMeasure.continuous_integral_boundedContinuousFunction hH_bcf
    have hm_hH : ∫ p, hH_bcf p ∂(m : Measure _) ≤ ε / 2 :=
      mem_closed_of_clusterPt (hm_clust.map hcont_hH.continuousAt tendsto_map) isClosed_Iic hev_hH
    have hdiff_m := hdiff_κ (m : Measure _) inferInstance hmp_p0_m
    have hle_m := (le_abs_self _).trans hdiff_m
    linarith
  have hae0 := (integral_eq_zero_iff_of_nonneg (fun _ ↦ norm_nonneg _) hker_int_m).mp hker_zero_m
  filter_upwards [hae0] with p hp
  exact norm_eq_zero.mp hp

private lemma lb_integral_of_clusterPt {𝒜 : Type u} [Fintype 𝒜] [Nonempty 𝒜]
    {Y : Type*} [TopologicalSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜)
    {γ₀ : List Bool} (hγ₀_loop : fvPathPerm γ₀ π = π)
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) (hunb : IsUnbordered γ₀)
    {φ : RvNatExt π γ₀ × Y → ℝ} {Φ : RvCylCompact π γ₀ → ℝ}
    {bd : FirstReturnWord π γ₀ → ℝ} (hbd_nn : ∀ η, 0 ≤ bd η)
    (hΦ_nn : ∀ y, 0 ≤ Φ y) (hΦ_int : Integrable Φ (rvInvMeasureCyl π γ₀))
    (hΦ_bd : ∀ η (y : RvCylCompact π γ₀), y ∈ rvCylOpen π γ₀ η → Φ y ≤ bd η)
    (hφ_meas : Measurable φ) (hφ_le : ∀ p, |φ p| ≤ Φ (p.1 0))
    (hφ_contOn : ∀ η : FirstReturnWord π γ₀,
      ContinuousOn φ {p : RvNatExt π γ₀ × Y | p.1 0 ∈ rvCylOpen π γ₀ η})
    {mSeq : ℕ → ProbabilityMeasure (RvNatExt π γ₀ × Y)}
    (hmp_p0_seq : ∀ n, MeasurePreserving (fun p : RvNatExt π γ₀ × Y ↦ p.1 0)
      (mSeq n : Measure _) (rvInvMeasureCyl π γ₀))
    {m : ProbabilityMeasure (RvNatExt π γ₀ × Y)}
    (hm_clust : ClusterPt m (Filter.map mSeq atTop))
    (hmp_p0_m : MeasurePreserving (fun p : RvNatExt π γ₀ × Y ↦ p.1 0)
      (m : Measure _) (rvInvMeasureCyl π γ₀))
    {θ c : ℝ}
    (hseq_lb : ∀ n : ℕ,
      θ - c / ((n + 1 : ℕ) : ℝ) ≤ ∫ p, φ p ∂(mSeq n : Measure _)) :
    θ ≤ ∫ p, φ p ∂(m : Measure _) := by
  let νc := rvInvMeasureCyl π γ₀
  have _ : IsProbabilityMeasure νc := isProbabilityMeasure_rvInvMeasureCyl hπ hm hγ₀_pos hunb
  have hφ_int_of_p0 : ∀ (κ : Measure (RvNatExt π γ₀ × Y)),
      MeasurePreserving (fun p : RvNatExt π γ₀ × Y ↦ p.1 0) κ νc → Integrable φ κ := by
    intro κ hmpκ
    have hΦ_κ : Integrable (fun p : RvNatExt π γ₀ × Y ↦ Φ (p.1 0)) κ :=
      memLp_one_iff_integrable.mp
        ((memLp_one_iff_integrable.mpr hΦ_int).comp_measurePreserving hmpκ)
    refine Integrable.mono' hΦ_κ hφ_meas.aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs]; exact hφ_le p
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨S, W, χ, hW_closed, hWU, hχ_cont, hχ_bd, hχ0, hχ_int⟩ :=
    exists_cutoff_rvCylCompact hπ hm hγ₀_loop hγ₀_pos hunb hΦ_nn hΦ_int (ε := ε / 3)
      (by positivity)
  have hU_open : IsOpen (⋃ η ∈ S, rvCylOpen π γ₀ η) :=
    isOpen_biUnion fun η _ ↦ isOpen_rvCylOpen hπ hm hγ₀_pos η
  have hφ_on_U := continuousOn_biUnion_rvCylOpen hπ hm hγ₀_pos (S := S) hφ_contOn
  have hχφ_cont : Continuous fun p : RvNatExt π γ₀ × Y ↦ χ (p.1 0) * φ p :=
    continuous_cutoff_mul hU_open hW_closed hWU hχ_cont hχ0 hφ_on_U
  let MS : ℝ := ∑ η ∈ S, bd η
  have hχφ_le_MS : ∀ p : RvNatExt π γ₀ × Y, |χ (p.1 0) * φ p| ≤ MS := fun p ↦ by
    by_cases hpW : p.1 0 ∈ W
    · obtain ⟨η, hηS, hpη⟩ := Set.mem_iUnion₂.mp (hWU hpW)
      calc |χ (p.1 0) * φ p|
          = χ (p.1 0) * |φ p| := by rw [abs_mul, abs_of_nonneg (hχ_bd _).1]
        _ ≤ 1 * Φ (p.1 0) :=
              mul_le_mul (hχ_bd _).2 (hφ_le p) (abs_nonneg _) zero_le_one
        _ ≤ bd η := by rw [one_mul]; exact hΦ_bd η (p.1 0) hpη
        _ ≤ MS := Finset.single_le_sum (fun η' _ ↦ hbd_nn η') hηS
    · rw [hχ0 (p.1 0) hpW, zero_mul, abs_zero]
      exact Finset.sum_nonneg fun η _ ↦ hbd_nn η
  let hχ_bcf : (RvNatExt π γ₀ × Y) →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfBound ⟨fun p ↦ χ (p.1 0) * φ p, hχφ_cont⟩ (2 * MS)
      fun p q ↦ by
        rw [Real.dist_eq]
        calc |χ (p.1 0) * φ p - χ (q.1 0) * φ q|
            ≤ |χ (p.1 0) * φ p| + |χ (q.1 0) * φ q| := abs_sub _ _
          _ ≤ MS + MS := add_le_add (hχφ_le_MS p) (hχφ_le_MS q)
          _ = 2 * MS := by ring
  have hdiff_φ : ∀ (κ : Measure (RvNatExt π γ₀ × Y)), IsProbabilityMeasure κ →
      MeasurePreserving (fun p : RvNatExt π γ₀ × Y ↦ p.1 0) κ νc →
      |∫ p, φ p ∂κ - ∫ p, hχ_bcf p ∂κ| ≤ ε / 3 := by
    intro κ _ hmpκ
    have hφ_int_κ : Integrable φ κ := hφ_int_of_p0 κ hmpκ
    have hh_int_κ : Integrable (fun p ↦ hχ_bcf p) κ := hχ_bcf.integrable κ
    have hcut_int_νc : Integrable (fun y : RvCylCompact π γ₀ ↦ (1 - χ y) * Φ y) νc := by
      refine Integrable.mono' hΦ_int
        ((continuous_const.sub hχ_cont).aestronglyMeasurable.mul
          hΦ_int.aestronglyMeasurable) (Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr (hχ_bd y).2) (hΦ_nn y))]
      exact mul_le_of_le_one_left (hΦ_nn y) (by linarith [(hχ_bd y).1])
    have hcut_int_κ :
        Integrable (fun p : RvNatExt π γ₀ × Y ↦ (1 - χ (p.1 0)) * Φ (p.1 0)) κ :=
      memLp_one_iff_integrable.mp
        ((memLp_one_iff_integrable.mpr hcut_int_νc).comp_measurePreserving hmpκ)
    calc |∫ p, φ p ∂κ - ∫ p, hχ_bcf p ∂κ|
        = |∫ p, (φ p - χ (p.1 0) * φ p) ∂κ| := by
            rw [← integral_sub hφ_int_κ hh_int_κ]; rfl
      _ ≤ ∫ p, |φ p - χ (p.1 0) * φ p| ∂κ := abs_integral_le_integral_abs
      _ ≤ ∫ p, (1 - χ (p.1 0)) * Φ (p.1 0) ∂κ := by
            refine integral_mono (hφ_int_κ.sub hh_int_κ).abs hcut_int_κ fun p ↦ ?_
            have hfac : φ p - χ (p.1 0) * φ p = (1 - χ (p.1 0)) * φ p := by ring
            rw [hfac, abs_mul, abs_of_nonneg (sub_nonneg.mpr (hχ_bd _).2)]
            exact mul_le_mul_of_nonneg_left (hφ_le p) (sub_nonneg.mpr (hχ_bd _).2)
      _ = ∫ y, (1 - χ y) * Φ y ∂νc :=
            integral_comp_mp hmpκ hcut_int_νc.aestronglyMeasurable
      _ ≤ ε / 3 := hχ_int.le
  have hev_hχ : ∀ᶠ n in atTop,
      ∫ p, hχ_bcf p ∂(mSeq n : Measure _) ∈ Set.Ici (θ - 2 * ε / 3) := by
    have htend0 : Tendsto (fun n : ℕ ↦ c / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv, mul_zero] using (tendsto_const_nhds (x := c)).mul
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
    have hev_small : ∀ᶠ n : ℕ in atTop, c / ((n + 1 : ℕ) : ℝ) < ε / 3 :=
      (tendsto_order.mp htend0).2 (ε / 3) (by positivity)
    filter_upwards [hev_small] with n hn
    have h1 := hseq_lb n
    have h2 := (le_abs_self _).trans (hdiff_φ (mSeq n : Measure _) (mSeq n).prop (hmp_p0_seq n))
    change θ - 2 * ε / 3 ≤ ∫ p, hχ_bcf p ∂(mSeq n : Measure _)
    linarith
  have hcont_hχ : Continuous fun κ : ProbabilityMeasure (RvNatExt π γ₀ × Y) ↦
      ∫ p, hχ_bcf p ∂(κ : Measure _) :=
    ProbabilityMeasure.continuous_integral_boundedContinuousFunction hχ_bcf
  have hm_hχ : θ - 2 * ε / 3 ≤ ∫ p, hχ_bcf p ∂(m : Measure _) :=
    mem_closed_of_clusterPt (hm_clust.map hcont_hχ.continuousAt tendsto_map) isClosed_Ici hev_hχ
  have hdiff_m := hdiff_φ (m : Measure _) inferInstance hmp_p0_m
  have hle_m := (neg_le_abs _).trans hdiff_m
  linarith

private noncomputable def rvSkewMap {𝒜 : Type u} [Fintype 𝒜] [Nonempty 𝒜]
    {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜)
    {g k : ℕ} (hkg : k ≤ g)
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ))
    (he : ∀ u v, stdSympForm g (e u) (e v) = ietSymplecticForm π u v)
    {γ₀ : List Bool} (hγ₀_loop : fvPathPerm γ₀ π = π) (hunb : IsUnbordered γ₀) :
    RvNatExt π γ₀ × Proj1 (wedgeFund g k hkg) →
      RvNatExt π γ₀ × Proj1 (wedgeFund g k hkg) := fun p ↦
  (rvNatExtShift hπ hm hγ₀_loop hunb p.1,
    projAct (rvWordWedgeOp hπ hm hkg e he (rvInducedFRWord hγ₀_loop hunb (p.1 0).1))
      (rvWordWedgeOp_injective hπ hm hkg e he _) p.2)

private noncomputable def rvSkewObs {𝒜 : Type u} [Fintype 𝒜] [Nonempty 𝒜]
    {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜)
    {g k : ℕ} (hkg : k ≤ g)
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ))
    (he : ∀ u v, stdSympForm g (e u) (e v) = ietSymplecticForm π u v)
    {γ₀ : List Bool} (hγ₀_loop : fvPathPerm γ₀ π = π) (hunb : IsUnbordered γ₀) :
    RvNatExt π γ₀ × Proj1 (wedgeFund g k hkg) → ℝ := fun p ↦
  Real.log
    ‖rvWordWedgeOp hπ hm hkg e he (rvInducedFRWord hγ₀_loop hunb (p.1 0).1) ∘L p.2.1‖

private lemma rvSkewMap_iterate_fst {𝒜 : Type u} [Fintype 𝒜] [Nonempty 𝒜]
    {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜)
    {g k : ℕ} (hkg : k ≤ g)
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ))
    (he : ∀ u v, stdSympForm g (e u) (e v) = ietSymplecticForm π u v)
    {γ₀ : List Bool} (hγ₀_loop : fvPathPerm γ₀ π = π) (hunb : IsUnbordered γ₀)
    (j : ℕ) (p : RvNatExt π γ₀ × Proj1 (wedgeFund g k hkg)) :
    ((rvSkewMap hπ hm hkg e he hγ₀_loop hunb)^[j] p).1 =
      (rvNatExtShift hπ hm hγ₀_loop hunb)^[j] p.1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    rfl

private lemma rvSkew_meas_cont {𝒜 : Type u} [Fintype 𝒜] [Nonempty 𝒜]
    {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜)
    {g k : ℕ} (hkg : k ≤ g)
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ))
    (he : ∀ u v, stdSympForm g (e u) (e v) = ietSymplecticForm π u v)
    {γ₀ : List Bool} (hγ₀_loop : fvPathPerm γ₀ π = π) (hunb : IsUnbordered γ₀) :
    Measurable (rvSkewMap hπ hm hkg e he hγ₀_loop hunb) ∧
      Measurable (rvSkewObs hπ hm hkg e he hγ₀_loop hunb) ∧
      (∀ η : FirstReturnWord π γ₀,
        ContinuousOn (rvSkewMap hπ hm hkg e he hγ₀_loop hunb)
          {p : RvNatExt π γ₀ × Proj1 (wedgeFund g k hkg) |
            p.1 0 ∈ rvCylOpen π γ₀ η}) ∧
      (∀ η : FirstReturnWord π γ₀,
        ContinuousOn (rvSkewObs hπ hm hkg e he hγ₀_loop hunb)
          {p : RvNatExt π γ₀ × Proj1 (wedgeFund g k hkg) |
            p.1 0 ∈ rvCylOpen π γ₀ η}) := by
  let E := wedgeFund g k hkg
  have hidx : ∀ η : FirstReturnWord π γ₀,
      MeasurableSet ((fun p : RvNatExt π γ₀ × Proj1 E ↦
        rvInducedFRWord hγ₀_loop hunb (p.1 0).1) ⁻¹' {η}) := by
    intro η
    have heq : (fun p : RvNatExt π γ₀ × Proj1 E ↦
          rvInducedFRWord hγ₀_loop hunb (p.1 0).1) ⁻¹' {η} =
        (fun p : RvNatExt π γ₀ × Proj1 E ↦ (p.1 0).1) ⁻¹'
          (rvInducedWord π γ₀ ⁻¹' {η.1}) := by
      ext p; simp [Subtype.ext_iff]
    rw [heq]
    exact (measurable_subtype_coe.comp ((measurable_pi_apply 0).comp measurable_fst))
      (measurableSet_preimage_rvInducedWord hπ hm hunb.1 {η.1})
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine Measurable.prodMk
      ((measurable_rvNatExtShift hπ hm hγ₀_loop hunb).comp measurable_fst) ?_
    exact measurable_of_countable_idx hidx measurable_snd fun η ↦
      (continuous_projAct (rvWordWedgeOp hπ hm hkg e he η)
        (rvWordWedgeOp_injective hπ hm hkg e he η)).measurable
  · refine measurable_of_countable_idx (γ := ℝ) hidx measurable_snd
      (F := fun η Q ↦ Real.log ‖rvWordWedgeOp hπ hm hkg e he η ∘L Q.1‖) fun η ↦ ?_
    have hc : Continuous fun Q : Proj1 E ↦ ‖rvWordWedgeOp hπ hm hkg e he η ∘L Q.1‖ :=
      ((compL ℝ E E E (rvWordWedgeOp hπ hm hkg e he η)).continuous.comp
        continuous_subtype_val).norm
    exact Real.measurable_log.comp hc.measurable
  · intro η
    refine ContinuousOn.prodMk
      ((continuousOn_rvNatExtShift_cyl hπ hm hγ₀_loop hunb η).comp continuous_fst.continuousOn
        (fun _ hp ↦ hp)) ?_
    refine ((continuous_projAct (rvWordWedgeOp hπ hm hkg e he η)
      (rvWordWedgeOp_injective hπ hm hkg e he η)).comp continuous_snd).continuousOn.congr ?_
    intro p hp
    have hFR : rvInducedFRWord hγ₀_loop hunb (p.1 0).1 = η :=
      Subtype.ext (rvInducedWord_of_mem hπ hm hunb.1 η.2 hp)
    dsimp only [rvSkewMap]
    simp_rw [hFR]
    rfl
  · intro η
    have hc : Continuous fun p : RvNatExt π γ₀ × Proj1 E ↦
        Real.log ‖rvWordWedgeOp hπ hm hkg e he η ∘L p.2.1‖ := by
      have hnorm : Continuous fun p : RvNatExt π γ₀ × Proj1 E ↦
          ‖rvWordWedgeOp hπ hm hkg e he η ∘L p.2.1‖ :=
        ((compL ℝ E E E (rvWordWedgeOp hπ hm hkg e he η)).continuous.comp
          (continuous_subtype_val.comp continuous_snd)).norm
      exact hnorm.log fun p ↦
        (norm_comp_proj1_pos (rvWordWedgeOp_injective hπ hm hkg e he η) p.2).ne'
    refine hc.continuousOn.congr fun p hp ↦ ?_
    have hFR : rvInducedFRWord hγ₀_loop hunb (p.1 0).1 = η :=
      Subtype.ext (rvInducedWord_of_mem hπ hm hunb.1 η.2 hp)
    dsimp only [rvSkewObs]
    simp_rw [hFR]

private lemma ae_rvSkew_orbit {𝒜 : Type u} [Fintype 𝒜] [Nonempty 𝒜]
    {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜)
    {g k : ℕ} (hkg : k ≤ g)
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ))
    (he : ∀ u v, stdSympForm g (e u) (e v) = ietSymplecticForm π u v)
    {γ₀ : List Bool} (hγ₀_loop : fvPathPerm γ₀ π = π)
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) (hunb : IsUnbordered γ₀) :
    ∀ᵐ x ∂(rvNatExtMeasure hπ hm hγ₀_pos hunb),
      ∀ (Q : Proj1 (wedgeFund g k hkg)) (n : ℕ),
        ((rvSkewMap hπ hm hkg e he hγ₀_loop hunb)^[n] (x, Q)).2 =
          projAct (rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb n (x 0).1)
            (rvInducedWedgeOp_injective hπ hm hkg e he hγ₀_loop hunb n (x 0).1) Q ∧
        birkhoffSum (rvSkewMap hπ hm hkg e he hγ₀_loop hunb)
          (rvSkewObs hπ hm hkg e he hγ₀_loop hunb) n (x, Q) =
          Real.log ‖rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb n (x 0).1 ∘L Q.1‖ := by
  let Ftilde := rvSkewMap hπ hm hkg e he hγ₀_loop hunb
  let φ₁ := rvSkewObs hπ hm hkg e he hγ₀_loop hunb
  filter_upwards [ae_rvNatExtShift_iterate_proj0_val hπ hm hγ₀_loop hγ₀_pos hunb] with x hx
  intro Q n
  induction n with
  | zero =>
    constructor
    · change Q = projAct (rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb 0 (x 0).1) _ Q
      simp_rw [rvInducedWedgeOp_zero]
      exact (congrFun (projAct_id Function.injective_id) Q).symm
    · rw [birkhoffSum_zero_apply, rvInducedWedgeOp_zero, ContinuousLinearMap.id_comp,
        proj1_norm_val, Real.log_one]
  | succ n ih =>
    rcases ih with ⟨ih2, ihs⟩
    have hx0n : ((Ftilde^[n] (x, Q)).1 0).1 = (rvInducedMap π γ₀)^[n] (x 0).1 := by
      rw [rvSkewMap_iterate_fst]; exact hx n
    let An := rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb n (x 0).1
    let B1 := rvWordWedgeOp hπ hm hkg e he
      (rvInducedFRWord hγ₀_loop hunb ((rvInducedMap π γ₀)^[n] (x 0).1))
    have hAn_inj : Function.Injective An :=
      rvInducedWedgeOp_injective hπ hm hkg e he hγ₀_loop hunb n (x 0).1
    have hB1_inj : Function.Injective B1 := rvWordWedgeOp_injective hπ hm hkg e he _
    have hcomp_op :
        B1 ∘L An = rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb (n + 1) (x 0).1 := by
      rw [rvInducedWedgeOp_add hπ hm hkg e he hγ₀_loop hunb n 1 (x 0).1, rvInducedWedgeOp_one]
    constructor
    · rw [Function.iterate_succ_apply']
      change projAct (rvWordWedgeOp hπ hm hkg e he
          (rvInducedFRWord hγ₀_loop hunb ((Ftilde^[n] (x, Q)).1 0).1))
          (rvWordWedgeOp_injective hπ hm hkg e he _)
          (Ftilde^[n] (x, Q)).2 = _
      rw [ih2]
      simp_rw [hx0n]
      rw [← projAct_comp B1 An hB1_inj hAn_inj Q]
      simp_rw [hcomp_op]
    · rw [birkhoffSum_succ_apply, ihs]
      change Real.log ‖An ∘L Q.1‖ +
          Real.log ‖rvWordWedgeOp hπ hm hkg e he
            (rvInducedFRWord hγ₀_loop hunb ((Ftilde^[n] (x, Q)).1 0).1) ∘L
            (Ftilde^[n] (x, Q)).2.1‖ = _
      rw [ih2]
      simp_rw [hx0n]
      have hpos1 : 0 < ‖An ∘L Q.1‖ := norm_comp_proj1_pos hAn_inj Q
      have hpos2 : 0 < ‖B1 ∘L (projAct An hAn_inj Q).1‖ := norm_comp_proj1_pos hB1_inj _
      rw [← Real.log_mul hpos1.ne' hpos2.ne', mul_comm, ← norm_comp_projAct_mul B1 An hAn_inj Q,
        hcomp_op]

private lemma ae_rvSkew_ker_inv {𝒜 : Type u} [Fintype 𝒜] [Nonempty 𝒜]
    {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜)
    {g k : ℕ} (hkg : k ≤ g)
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ))
    (he : ∀ u v, stdSympForm g (e u) (e v) = ietSymplecticForm π u v)
    {γ₀ : List Bool} (hγ₀_loop : fvPathPerm γ₀ π = π)
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) (hunb : IsUnbordered γ₀)
    {P_fwd : (𝒜 → ℝ) → Proj1 (wedgeFund g k hkg)}
    (hPfwd_eqv : ∀ᵐ y ∂(rvInvMeasure π γ₀),
      P_fwd y = projAct (rvWordWedgeOpAdj hπ hm hkg e he (rvInducedFRWord hγ₀_loop hunb y))
        (rvWordWedgeOpAdj_injective hπ hm hkg e he _) (P_fwd (rvInducedMap π γ₀ y))) :
    ∀ᵐ x ∂(rvNatExtMeasure hπ hm hγ₀_pos hunb),
      ∀ (Q : Proj1 (wedgeFund g k hkg)),
        (P_fwd (x 0).1).1 ∘L Q.1 = 0 →
        ∀ j : ℕ,
          (P_fwd (((rvSkewMap hπ hm hkg e he hγ₀_loop hunb)^[j] (x, Q)).1 0).1).1 ∘L
            ((rvSkewMap hπ hm hkg e he hγ₀_loop hunb)^[j] (x, Q)).2.1 = 0 := by
  let Ftilde := rvSkewMap hπ hm hkg e he hγ₀_loop hunb
  have hmpF := measurePreserving_rvInducedMap_rvInvMeasure hπ hm hγ₀_pos hunb
  have hmp0_val := measurePreserving_rvNatExt_proj0_val hπ hm hγ₀_pos hunb
  have hae_eqv_iter : ∀ᵐ y ∂(rvInvMeasure π γ₀), ∀ j : ℕ,
      P_fwd ((rvInducedMap π γ₀)^[j] y) =
        projAct (rvWordWedgeOpAdj hπ hm hkg e he
            (rvInducedFRWord hγ₀_loop hunb ((rvInducedMap π γ₀)^[j] y)))
          (rvWordWedgeOpAdj_injective hπ hm hkg e he _)
          (P_fwd ((rvInducedMap π γ₀)^[j + 1] y)) := by
    filter_upwards [ae_iterate_of_mp hmpF hPfwd_eqv] with y hy j
    simpa only [Function.iterate_succ_apply'] using hy j
  filter_upwards [ae_rvNatExtShift_iterate_proj0_val hπ hm hγ₀_loop hγ₀_pos hunb,
    hmp0_val.quasiMeasurePreserving.ae hae_eqv_iter] with x hx heqv
  intro Q hQ0 j
  induction j with
  | zero => simpa using hQ0
  | succ j ih =>
    have hfst_j : ((Ftilde^[j] (x, Q)).1 0).1 = (rvInducedMap π γ₀)^[j] (x 0).1 := by
      rw [rvSkewMap_iterate_fst]; exact hx j
    have hfst_j1 : ((Ftilde^[j + 1] (x, Q)).1 0).1 = (rvInducedMap π γ₀)^[j + 1] (x 0).1 := by
      rw [rvSkewMap_iterate_fst]; exact hx (j + 1)
    rw [hfst_j] at ih
    rw [hfst_j1]
    rw [Function.iterate_succ_apply' Ftilde]
    change (P_fwd ((rvInducedMap π γ₀)^[j + 1] (x 0).1)).1 ∘L
      (projAct (rvWordWedgeOp hπ hm hkg e he
        (rvInducedFRWord hγ₀_loop hunb ((Ftilde^[j] (x, Q)).1 0).1))
        (rvWordWedgeOp_injective hπ hm hkg e he _)
        (Ftilde^[j] (x, Q)).2).1 = 0
    simp_rw [hfst_j]
    let ηj := rvInducedFRWord hγ₀_loop hunb ((rvInducedMap π γ₀)^[j] (x 0).1)
    let Mj := rvWordWedgeOp hπ hm hkg e he ηj
    have hadj : Mj.adjoint = rvWordWedgeOpAdj hπ hm hkg e he ηj :=
      (rvWordWedgeOpAdj_def hπ hm hkg e he ηj).symm
    have hMj_adj_inj : Function.Injective Mj.adjoint := by
      rw [hadj]; exact rvWordWedgeOpAdj_injective hπ hm hkg e he ηj
    have hPeq : P_fwd ((rvInducedMap π γ₀)^[j] (x 0).1) =
        projAct Mj.adjoint hMj_adj_inj (P_fwd ((rvInducedMap π γ₀)^[j + 1] (x 0).1)) := by
      have h0 := heqv j
      apply Subtype.ext
      rw [h0, projAct_val, projAct_val]
      simp_rw [hadj]
      rfl
    exact proj1_comp_projAct_eq_zero (rvWordWedgeOp_injective hπ hm hkg e he ηj)
      hMj_adj_inj hPeq ih

/-- **Strict Subadditive Lyapunov Gap**: for every `1 ≤ k ≤ g` and measurable forward projective
limit `P_fwd` satisfying the conclusions of `exists_rvFwdProjLimit`, the complementary subadditive
exponent on `ker P_fwd` is strictly less than the top Lyapunov exponent `Λ_k`. -/
theorem subadditiveConstant_comp_sub_proj1_lt {𝒜 : Type u} [Fintype 𝒜] [Nonempty 𝒜]
    {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜)
    {g k : ℕ} (hk1 : 1 ≤ k) (hkg : k ≤ g)
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ))
    (he : ∀ u v, stdSympForm g (e u) (e v) = ietSymplecticForm π u v)
    {γ₀ : List Bool} (hγ₀_loop : fvPathPerm γ₀ π = π)
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) (hunb : IsUnbordered γ₀)
    {P_fwd : (𝒜 → ℝ) → Proj1 (wedgeFund g k hkg)} (hPfwd_meas : Measurable P_fwd)
    (hPfwd_eqv : ∀ᵐ y ∂(rvInvMeasure π γ₀),
      P_fwd y = projAct (rvWordWedgeOpAdj hπ hm hkg e he (rvInducedFRWord hγ₀_loop hunb y))
        (rvWordWedgeOpAdj_injective hπ hm hkg e he _) (P_fwd (rvInducedMap π γ₀ y)))
    (hPfwd_sub : ∀ᵐ y ∂(rvInvMeasure π γ₀), Tendsto (fun n ↦
      ‖rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb n y ∘L
        (ContinuousLinearMap.id ℝ (wedgeFund g k hkg) - (P_fwd y).1)‖ /
        ‖rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb n y‖) atTop (𝓝 0))
    (hPfwd_vec : ∀ᵐ y ∂(rvInvMeasure π γ₀), ∀ v : wedgeFund g k hkg,
      Tendsto (fun n ↦
        ‖rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb n y v‖ /
          ‖rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb n y‖)
        atTop (𝓝 ‖(P_fwd y).1 v‖)) :
    subadditiveConstant
        (fun n y ↦ Real.log ‖rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb n y ∘L
          (ContinuousLinearMap.id ℝ (wedgeFund g k hkg) - (P_fwd y).1)‖)
        (rvInvMeasure π γ₀) <
      subadditiveConstant
        (fun n y ↦ Real.log ‖rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb n y‖)
        (rvInvMeasure π γ₀) := by
  classical
  let E := wedgeFund g k hkg
  let Ω := RvNatExt π γ₀
  let ν₀ := rvInvMeasure π γ₀
  let νc := rvInvMeasureCyl π γ₀
  let νh := rvNatExtMeasure hπ hm hγ₀_pos hunb
  let Fh := rvNatExtShift hπ hm hγ₀_loop hunb
  let Ftilde := rvSkewMap hπ hm hkg e he hγ₀_loop hunb
  let φ₁ := rvSkewObs hπ hm hkg e he hγ₀_loop hunb
  have _ : IsProbabilityMeasure ν₀ := isProbabilityMeasure_rvInvMeasure hπ hm hγ₀_pos hunb
  have _ : IsProbabilityMeasure νc := isProbabilityMeasure_rvInvMeasureCyl hπ hm hγ₀_pos hunb
  have _ : IsProbabilityMeasure νh := isProbabilityMeasure_rvNatExtMeasure hπ hm hγ₀_pos hunb
  have hmpS := measurePreserving_rvNatExtShift hπ hm hγ₀_loop hγ₀_pos hunb
  have hmp0 := measurePreserving_rvNatExt_proj0 hπ hm hγ₀_pos hunb
  have hmp0_val := measurePreserving_rvNatExt_proj0_val hπ hm hγ₀_pos hunb
  have hmp_cyl :
      MeasurePreserving (Subtype.val : RvCylCompact π γ₀ → 𝒜 → ℝ) νc ν₀ :=
    ⟨measurable_subtype_coe, map_val_rvInvMeasureCyl hπ hm hγ₀_pos hunb⟩
  obtain ⟨hFtilde_meas, hφ₁_meas, hFtilde_contOn, hφ₁_contOn⟩ :=
    rvSkew_meas_cont hπ hm hkg e he hγ₀_loop hunb
  have hae_orbit := ae_rvSkew_orbit hπ hm hkg e he hγ₀_loop hγ₀_pos hunb
  have hae_ker_inv := ae_rvSkew_ker_inv hπ hm hkg e he hγ₀_loop hγ₀_pos hunb hPfwd_eqv
  -- 1. Dominating function `Φ`
  let Φ₀ : (𝒜 → ℝ) → ℝ := fun y ↦
    (k : ℝ) * Real.log
      ‖(euclidOp g (rvInducedMatSp hπ hm e hγ₀_loop hunb 1 y)).toContinuousLinearMap‖
  let Φ : RvCylCompact π γ₀ → ℝ := fun y ↦ Φ₀ y.1
  have hΦ₀_int : Integrable Φ₀ ν₀ :=
    (integrable_log_norm_rvInducedMatSp_rvInvMeasure hπ hm (le_trans hk1 hkg) e he hγ₀_loop
      hγ₀_pos hunb).const_mul (k : ℝ)
  have hΦ_int : Integrable Φ νc :=
    memLp_one_iff_integrable.mp
      ((memLp_one_iff_integrable.mpr hΦ₀_int).comp_measurePreserving hmp_cyl)
  have hΦ_nn : ∀ y : RvCylCompact π γ₀, 0 ≤ Φ y := fun y ↦
    mul_nonneg (Nat.cast_nonneg k) (Real.log_nonneg (by
      rw [LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero]
      exact one_le_singularValues_of_lt_half
        (isSympMat_rvInducedMatSp hπ hm e he hγ₀_loop hunb 1 y.1)
        (i := ⟨0, by omega⟩) (by dsimp; omega)))
  have hφ₁_le : ∀ p : Ω × Proj1 E, |φ₁ p| ≤ Φ (p.1 0) := fun p ↦ by
    dsimp only [φ₁, rvSkewObs, Φ, Φ₀]
    have h1 := abs_log_norm_comp_proj1_le hk1 hkg
      (isSympMat_rvInducedMatSp hπ hm e he hγ₀_loop hunb 1 (p.1 0).1) p.2
    have hrew : wedgeFundCLM hkg (rvInducedMatSp hπ hm e hγ₀_loop hunb 1 (p.1 0).1)
        (isSympMat_rvInducedMatSp hπ hm e he hγ₀_loop hunb 1 (p.1 0).1) =
        rvWordWedgeOp hπ hm hkg e he (rvInducedFRWord hγ₀_loop hunb (p.1 0).1) := by
      rw [← rvInducedWedgeOp_def, rvInducedWedgeOp_one]
    rwa [hrew] at h1
  -- 2. Empirical probability measures `mSeq n`
  have hQ_ex : ∀ n : ℕ, ∃ Q : (𝒜 → ℝ) → Proj1 E, Measurable Q ∧
      (∀ y, (P_fwd y).1 ∘L (Q y).1 = 0) ∧
      (∀ y, Real.log ‖rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb (n + 1) y ∘L
            (ContinuousLinearMap.id ℝ E - (P_fwd y).1)‖ - Real.log 2 ≤
          Real.log
            ‖rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb (n + 1) y ∘L (Q y).1‖) :=
    fun n ↦ exists_measurable_ker_dir hπ hm hk1 hkg e he hγ₀_loop hunb hPfwd_meas (n + 1)
  choose Qseq hQseq_meas hQseq_ker hQseq_lb using hQ_ex
  let liftSeq : ℕ → Ω → Ω × Proj1 E := fun n x ↦ (x, Qseq n (x 0).1)
  have hlift_meas : ∀ n, Measurable (liftSeq n) := fun n ↦
    Measurable.prodMk measurable_id
      ((hQseq_meas n).comp (measurable_subtype_coe.comp (measurable_pi_apply 0)))
  let μseq : ℕ → Measure (Ω × Proj1 E) := fun n ↦ νh.map (liftSeq n)
  have hμseq_prob : ∀ n, IsProbabilityMeasure (μseq n) := fun n ↦
    ⟨by rw [Measure.map_apply (hlift_meas n) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  let mMeas : ℕ → Measure (Ω × Proj1 E) := fun n ↦
    (((n + 1 : ℕ) : ℝ≥0∞))⁻¹ •
      ∑ j ∈ Finset.range (n + 1), (μseq n).map (Ftilde^[j])
  have hmMeas_prob : ∀ n, IsProbabilityMeasure (mMeas n) := fun n ↦ by
    refine ⟨?_⟩
    dsimp only [mMeas]
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    have hsum_univ : (∑ j ∈ Finset.range (n + 1), (μseq n).map (Ftilde^[j])) Set.univ =
        ∑ j ∈ Finset.range (n + 1), ((μseq n).map (Ftilde^[j])) Set.univ := by simp
    rw [hsum_univ]
    have hterm : ∀ j ∈ Finset.range (n + 1),
        ((μseq n).map (Ftilde^[j])) Set.univ = 1 := fun j _ ↦ by
      have _ : IsProbabilityMeasure (μseq n) := hμseq_prob n
      rw [Measure.map_apply (hFtilde_meas.iterate j) MeasurableSet.univ, Set.preimage_univ,
        measure_univ]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    exact ENNReal.inv_mul_cancel (by positivity) (ENNReal.natCast_ne_top _)
  let mSeq : ℕ → ProbabilityMeasure (Ω × Proj1 E) := fun n ↦ ⟨mMeas n, hmMeas_prob n⟩
  have hmSeq_fst : ∀ n, (mMeas n).map Prod.fst = νh := fun n ↦ by
    dsimp only [mMeas]
    rw [Measure.map_smul _ measurable_fst.aemeasurable,
      Measure.map_finset_sum measurable_fst.aemeasurable]
    have hterm : ∀ j ∈ Finset.range (n + 1),
        ((μseq n).map (Ftilde^[j])).map Prod.fst = νh := by
      intro j _
      rw [Measure.map_map measurable_fst (hFtilde_meas.iterate j),
        Measure.map_map (measurable_fst.comp (hFtilde_meas.iterate j)) (hlift_meas n)]
      have hcomp : (Prod.fst ∘ Ftilde^[j]) ∘ liftSeq n = Fh^[j] :=
        funext fun x ↦ rvSkewMap_iterate_fst hπ hm hkg e he hγ₀_loop hunb j (liftSeq n x)
      rw [hcomp]
      exact (hmpS.iterate j).map_eq
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range,
      ← Nat.cast_smul_eq_nsmul ℝ≥0∞, smul_smul,
      ENNReal.inv_mul_cancel (by positivity) (ENNReal.natCast_ne_top _), one_smul]
  -- 3. Tightness and Prokhorov weak cluster point `m`
  have htight :
      IsTightMeasureSet {((κ : ProbabilityMeasure (Ω × Proj1 E)) : Measure (Ω × Proj1 E)) |
        κ ∈ Set.range mSeq} := by
    refine IsTightMeasureSet.prodMk ?_ IsTightMeasureSet.of_compactSpace
    refine (isTightMeasureSet_singleton (μ := νh)).subset ?_
    rintro _ ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, rfl⟩
    exact Set.mem_singleton_iff.mpr (hmSeq_fst n)
  have hcomp_cl : IsCompact (closure (Set.range mSeq)) :=
    isCompact_closure_of_isTightMeasureSet htight
  have hle_cl : Filter.map mSeq atTop ≤ 𝓟 (closure (Set.range mSeq)) :=
    Filter.tendsto_principal.mpr (Eventually.of_forall fun n ↦ subset_closure ⟨n, rfl⟩)
  obtain ⟨m, -, hm_clust⟩ := hcomp_cl.exists_clusterPt hle_cl
  -- 4. First marginal of `m` is `νh`
  have hm_fst : (m : Measure (Ω × Proj1 E)).map Prod.fst = νh := by
    let νhP : ProbabilityMeasure Ω := ⟨νh, inferInstance⟩
    have hcl_fst : ClusterPt (m.map Prod.fst)
        (Filter.map (fun n ↦ (mSeq n).map Prod.fst) atTop) :=
      hm_clust.map (ProbabilityMeasure.continuous_map continuous_fst).continuousAt tendsto_map
    have hev_eq : ∀ᶠ n in atTop,
        (mSeq n).map Prod.fst ∈ ({νhP} : Set (ProbabilityMeasure Ω)) :=
      Eventually.of_forall fun n ↦ Set.mem_singleton_iff.mpr
        (ProbabilityMeasure.toMeasure_injective (by
          change ((mSeq n).map Prod.fst : Measure Ω) = νh
          rw [ProbabilityMeasure.toMeasure_map]
          exact hmSeq_fst n))
    have hm_eq : m.map Prod.fst = νhP :=
      Set.mem_singleton_iff.mp (mem_closed_of_clusterPt hcl_fst isClosed_singleton hev_eq)
    have hval := congrArg (fun κ : ProbabilityMeasure Ω ↦ (κ : Measure Ω)) hm_eq
    rw [ProbabilityMeasure.toMeasure_map] at hval
    exact hval
  have hmp_fst_m : MeasurePreserving Prod.fst (m : Measure (Ω × Proj1 E)) νh :=
    ⟨measurable_fst, hm_fst⟩
  have hmp_p0_m : MeasurePreserving (fun p : Ω × Proj1 E ↦ p.1 0) (m : Measure _) νc :=
    hmp0.comp hmp_fst_m
  have hmp_p0_seq : ∀ n,
      MeasurePreserving (fun p : Ω × Proj1 E ↦ p.1 0) (mSeq n : Measure _) νc :=
    fun n ↦ hmp0.comp ⟨measurable_fst, hmSeq_fst n⟩
  -- 5. `Ftilde`-invariance of `m`
  have hm_inv : MeasurePreserving Ftilde (m : Measure (Ω × Proj1 E)) (m : Measure _) :=
    measurePreserving_of_cesaro_clusterPt hπ hm hγ₀_loop hγ₀_pos hunb hFtilde_meas
      hFtilde_contOn hμseq_prob (fun _ ↦ rfl) hmp_p0_seq hm_clust hmp_p0_m
  -- 6. Support in `ker P_fwd`
  have hker_seq_zero : ∀ n : ℕ,
      ∫ p, ‖(P_fwd (p.1 0).1).1 ∘L p.2.1‖
        ∂(mSeq n : Measure (Ω × Proj1 E)) = 0 := fun n ↦ by
    have _ : IsProbabilityMeasure (μseq n) := hμseq_prob n
    let kerNorm : Ω × Proj1 E → ℝ := fun p ↦ ‖(P_fwd (p.1 0).1).1 ∘L p.2.1‖
    have hkn_meas : Measurable kerNorm :=
      measurable_proj1_comp_norm
        (hPfwd_meas.comp (measurable_subtype_coe.comp
          ((measurable_pi_apply (a := (0 : ℕ))).comp measurable_fst)))
        measurable_snd
    have hkn_le1 : ∀ p : Ω × Proj1 E, ‖kerNorm p‖ ≤ 1 := fun p ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      calc ‖(P_fwd (p.1 0).1).1 ∘L p.2.1‖
          ≤ ‖(P_fwd (p.1 0).1).1‖ * ‖p.2.1‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ = 1 := by rw [proj1_norm_val, proj1_norm_val, mul_one]
    change ∫ p, kerNorm p ∂(mMeas n) = 0
    dsimp only [mMeas]
    rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul,
      integral_finset_sum_measure fun j _ ↦
        Integrable.of_bound hkn_meas.aestronglyMeasurable 1 (Eventually.of_forall hkn_le1)]
    have hterm : ∀ j ∈ Finset.range (n + 1),
        ∫ p, kerNorm p ∂((μseq n).map (Ftilde^[j])) = 0 := fun j _ ↦ by
      rw [integral_map (hFtilde_meas.iterate j).aemeasurable hkn_meas.aestronglyMeasurable]
      dsimp only [μseq]
      rw [integral_map (hlift_meas n).aemeasurable
        (f := fun p ↦ kerNorm (Ftilde^[j] p))
        (hkn_meas.comp (hFtilde_meas.iterate j)).aestronglyMeasurable]
      have hae0 : (fun x : Ω ↦ kerNorm (Ftilde^[j] (liftSeq n x))) =ᵐ[νh] 0 := by
        filter_upwards [hae_ker_inv] with x hx
        dsimp only [kerNorm, liftSeq, Pi.zero_apply]
        rw [hx (Qseq n (x 0).1) (hQseq_ker n (x 0).1) j, norm_zero]
      rw [integral_congr_ae hae0]; simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_const_zero, mul_zero]
  have hae_ker_m : ∀ᵐ p ∂(m : Measure (Ω × Proj1 E)), (P_fwd (p.1 0).1).1 ∘L p.2.1 = 0 :=
    ae_ker_of_clusterPt hπ hm hγ₀_pos hunb hPfwd_meas hmp_p0_seq hker_seq_zero hm_clust hmp_p0_m
  -- 7. Lower bound `θ_U ≤ ∫ p, φ₁ p ∂m`
  let Ucoc : ℕ → (𝒜 → ℝ) → ℝ := fun n y ↦
    Real.log ‖rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb n y ∘L
      (ContinuousLinearMap.id ℝ E - (P_fwd y).1)‖
  let θ_U : ℝ := subadditiveConstant Ucoc ν₀
  have hU_bdd := bddBelow_log_norm_comp_sub_proj1 hπ hm hk1 hkg e he hγ₀_loop hγ₀_pos hunb
    hPfwd_meas hPfwd_eqv
  have hU_int : ∀ n : ℕ, 1 ≤ n → Integrable (Ucoc n) ν₀ :=
    (isSubadditiveCocycle_log_norm_comp_sub_proj1 hπ hm hk1 hkg e he hγ₀_loop hγ₀_pos hunb
      hPfwd_meas hPfwd_eqv).1
  have hφ₁_int_of_p0 : ∀ (κ : Measure (Ω × Proj1 E)),
      MeasurePreserving (fun p : Ω × Proj1 E ↦ p.1 0) κ νc → Integrable φ₁ κ := by
    intro κ hmpκ
    have hΦ_κ : Integrable (fun p : Ω × Proj1 E ↦ Φ (p.1 0)) κ :=
      memLp_one_iff_integrable.mp
        ((memLp_one_iff_integrable.mpr hΦ_int).comp_measurePreserving hmpκ)
    refine Integrable.mono' hΦ_κ hφ₁_meas.aestronglyMeasurable
      (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs]; exact hφ₁_le p
  have hφ₁_int_m : Integrable φ₁ (m : Measure (Ω × Proj1 E)) := hφ₁_int_of_p0 _ hmp_p0_m
  have hseq_lb : ∀ n : ℕ,
      θ_U - Real.log 2 / ((n + 1 : ℕ) : ℝ) ≤ ∫ p, φ₁ p ∂(mSeq n : Measure _) := by
    intro n
    have _ : IsProbabilityMeasure (μseq n) := hμseq_prob n
    have hmp_j : ∀ j : ℕ, MeasurePreserving (fun p : Ω × Proj1 E ↦ p.1 0)
        ((μseq n).map (Ftilde^[j])) νc := fun j ↦ by
      have hmeas0 : Measurable fun p : Ω × Proj1 E ↦ p.1 0 :=
        (measurable_pi_apply 0).comp measurable_fst
      refine ⟨hmeas0, ?_⟩
      dsimp only [μseq]
      rw [Measure.map_map hmeas0 (hFtilde_meas.iterate j),
        Measure.map_map (hmeas0.comp (hFtilde_meas.iterate j)) (hlift_meas n)]
      have hcomp : ((fun p : Ω × Proj1 E ↦ p.1 0) ∘ Ftilde^[j]) ∘ liftSeq n =
          (fun x : Ω ↦ x 0) ∘ Fh^[j] := funext fun x ↦ by
        simp only [Function.comp_apply]
        rw [rvSkewMap_iterate_fst]
      rw [hcomp, ← Measure.map_map (measurable_pi_apply 0) (hmpS.measurable.iterate j),
        (hmpS.iterate j).map_eq, hmp0.map_eq]
    have hint_j : ∀ j : ℕ,
        Integrable (fun x : Ω ↦ φ₁ (Ftilde^[j] (liftSeq n x))) νh := fun j ↦ by
      have h1 : Integrable φ₁ ((μseq n).map (Ftilde^[j])) := hφ₁_int_of_p0 _ (hmp_j j)
      have h2 : Integrable (fun p : Ω × Proj1 E ↦ φ₁ (Ftilde^[j] p)) (μseq n) :=
        (integrable_map_measure h1.aestronglyMeasurable
          (hFtilde_meas.iterate j).aemeasurable).mp h1
      exact (integrable_map_measure h2.aestronglyMeasurable (hlift_meas n).aemeasurable).mp h2
    have hmean_eq : ∫ p, φ₁ p ∂(mSeq n : Measure _) = (((n + 1 : ℕ) : ℝ))⁻¹ *
        ∫ x, birkhoffSum Ftilde φ₁ (n + 1) (liftSeq n x) ∂νh := by
      change ∫ p, φ₁ p ∂(mMeas n) = _
      dsimp only [mMeas]
      rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
      congr 1
      rw [integral_finset_sum_measure fun j _ ↦ hφ₁_int_of_p0 _ (hmp_j j)]
      have hterm : ∀ j ∈ Finset.range (n + 1),
          ∫ p, φ₁ p ∂((μseq n).map (Ftilde^[j])) =
            ∫ x, φ₁ (Ftilde^[j] (liftSeq n x)) ∂νh := fun j _ ↦ by
        rw [integral_map (hFtilde_meas.iterate j).aemeasurable hφ₁_meas.aestronglyMeasurable]
        dsimp only [μseq]
        rw [integral_map (hlift_meas n).aemeasurable
          (f := fun p ↦ φ₁ (Ftilde^[j] p))
          (hφ₁_meas.comp (hFtilde_meas.iterate j)).aestronglyMeasurable]
      rw [Finset.sum_congr rfl hterm, ← integral_finsetSum _ (fun j _ ↦ hint_j j)]
      rfl
    have hU_νh_base : Integrable (fun x : Ω ↦ Ucoc (n + 1) (x 0).1) νh :=
      memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr
        (hU_int (n + 1) (Nat.succ_pos n))).comp_measurePreserving hmp0_val)
    have hU_νh : Integrable (fun x : Ω ↦ Ucoc (n + 1) (x 0).1 - Real.log 2) νh :=
      hU_νh_base.sub (integrable_const _)
    have hsum_int :
        Integrable (fun x : Ω ↦ birkhoffSum Ftilde φ₁ (n + 1) (liftSeq n x)) νh :=
      integrable_finsetSum _ fun j _ ↦ hint_j j
    have hae_le : ∀ᵐ x ∂νh, Ucoc (n + 1) (x 0).1 - Real.log 2 ≤
        birkhoffSum Ftilde φ₁ (n + 1) (liftSeq n x) := by
      filter_upwards [hae_orbit] with x hx
      rw [(hx (Qseq n (x 0).1) (n + 1)).2]
      exact hQseq_lb n (x 0).1
    have hint_le : ∫ y, Ucoc (n + 1) y ∂ν₀ - Real.log 2 ≤
        ∫ x, birkhoffSum Ftilde φ₁ (n + 1) (liftSeq n x) ∂νh := by
      calc ∫ y, Ucoc (n + 1) y ∂ν₀ - Real.log 2
          = ∫ x, (Ucoc (n + 1) (x 0).1 - Real.log 2) ∂νh := by
              rw [integral_sub hU_νh_base (integrable_const _), integral_const, probReal_univ,
                one_smul,
                integral_comp_mp hmp0_val
                  (hU_int (n + 1) (Nat.succ_pos n)).aestronglyMeasurable]
        _ ≤ ∫ x, birkhoffSum Ftilde φ₁ (n + 1) (liftSeq n x) ∂νh :=
              integral_mono_ae hU_νh hsum_int hae_le
    have hsub_le : θ_U ≤ (∫ y, Ucoc (n + 1) y ∂ν₀) / ((n + 1 : ℕ) : ℝ) :=
      subadditiveConstant_le_integral_div hU_bdd (Nat.succ_pos n)
    rw [hmean_eq]
    have hdiv_le : ((∫ y, Ucoc (n + 1) y ∂ν₀) - Real.log 2) / ((n + 1 : ℕ) : ℝ) ≤
        (((n + 1 : ℕ) : ℝ))⁻¹ *
          ∫ x, birkhoffSum Ftilde φ₁ (n + 1) (liftSeq n x) ∂νh := by
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left hint_le (by positivity)
    rw [sub_div] at hdiv_le
    linarith
  have hθ_le_m : θ_U ≤ ∫ p, φ₁ p ∂(m : Measure _) :=
    lb_integral_of_clusterPt hπ hm hγ₀_loop hγ₀_pos hunb
      (bd := fun η ↦ (k : ℝ) *
        Real.log ‖(euclidOp g (rvWordMatSp hπ hm e η)).toContinuousLinearMap‖)
      (fun η ↦ mul_nonneg (Nat.cast_nonneg k) (Real.log_nonneg (by
        rw [LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero]
        exact one_le_singularValues_of_lt_half
          (isSympMat_rvLoopMatSp hπ hm e he η.2.2.1) (i := ⟨0, by omega⟩) (by dsimp; omega))))
      hΦ_nn hΦ_int
      (fun η y hy ↦ by
        have hFR : rvInducedFRWord hγ₀_loop hunb y.1 = η :=
          Subtype.ext (rvInducedWord_of_mem hπ hm hunb.1 η.2 hy)
        dsimp only [Φ, Φ₀]
        rw [rvInducedMatSp_one, hFR])
      hφ₁_meas hφ₁_le hφ₁_contOn hmp_p0_seq hm_clust hmp_p0_m hseq_lb
  -- 8. Compare with `P_back` via `integral_neg_of_ae_tendsto_atBot_birkhoffSum`
  obtain ⟨P_back, -, -, hae_trans, hφb_int, hae_birkhoff_back, hΛ_eq⟩ :=
    exists_rvBackProjLimit hπ hm hk1 hkg e he hγ₀_loop hγ₀_pos hunb hPfwd_meas hPfwd_vec
  let φ_back : Ω → ℝ := fun x ↦
    Real.log ‖rvWordWedgeOp hπ hm hkg e he (rvInducedFRWord hγ₀_loop hunb (x 0).1) ∘L
      (P_back x).1‖
  let ψ : Ω × Proj1 E → ℝ := fun p ↦ φ₁ p - φ_back p.1
  have hφb_m : Integrable (fun p : Ω × Proj1 E ↦ φ_back p.1) (m : Measure (Ω × Proj1 E)) :=
    memLp_one_iff_integrable.mp
      ((memLp_one_iff_integrable.mpr hφb_int).comp_measurePreserving hmp_fst_m)
  have hψ_int : Integrable ψ (m : Measure (Ω × Proj1 E)) := hφ₁_int_m.sub hφb_m
  have hmp0v_m : MeasurePreserving (fun p : Ω × Proj1 E ↦ (p.1 0).1) (m : Measure _) ν₀ :=
    hmp0_val.comp hmp_fst_m
  have hψ_bot : ∀ᵐ p ∂(m : Measure (Ω × Proj1 E)),
      Tendsto (fun n ↦ birkhoffSum Ftilde ψ n p) atTop atBot := by
    filter_upwards [hae_ker_m,
      hmp_fst_m.quasiMeasurePreserving.ae hae_orbit,
      hmp_fst_m.quasiMeasurePreserving.ae hae_trans,
      hmp_fst_m.quasiMeasurePreserving.ae hae_birkhoff_back,
      hmp0v_m.quasiMeasurePreserving.ae hPfwd_sub,
      hmp0v_m.quasiMeasurePreserving.ae hPfwd_vec] with p hker horb htrans hback hsub hvec
    have hsum_eq : ∀ n, birkhoffSum Ftilde ψ n p =
        Real.log ‖rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb n (p.1 0).1 ∘L p.2.1‖ -
          Real.log ‖rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb n (p.1 0).1 ∘L
            (P_back p.1).1‖ := fun n ↦ by
      have hsub_sum : birkhoffSum Ftilde ψ n p =
          birkhoffSum Ftilde φ₁ n p - birkhoffSum Ftilde (fun q ↦ φ_back q.1) n p := by
        simp only [birkhoffSum, ψ, Finset.sum_sub_distrib]
      rw [hsub_sum, (horb p.2 n).2]
      have hback_eq : birkhoffSum Ftilde (fun q : Ω × Proj1 E ↦ φ_back q.1) n p =
          birkhoffSum Fh φ_back n p.1 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [Ftilde, Fh]
        rw [rvSkewMap_iterate_fst]
      rw [hback_eq, hback n]
    simp_rw [hsum_eq]
    exact tendsto_atBot_log_norm_ratio_sub
      (A := fun n ↦ rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb n (p.1 0).1)
      (fun n ↦ rvInducedWedgeOp_injective hπ hm hkg e he hγ₀_loop hunb n (p.1 0).1)
      (fun n ↦ by
        rw [rvInducedWedgeOp_def]
        exact one_le_norm_wedgeFundCLM hk1 hkg
          (isSympMat_rvInducedMatSp hπ hm e he hγ₀_loop hunb n (p.1 0).1))
      hker htrans hsub hvec
  have hψ_neg : ∫ p, ψ p ∂m < 0 :=
    integral_neg_of_ae_tendsto_atBot_birkhoffSum hm_inv hψ_int hψ_bot
  have hψ_eval : ∫ p, ψ p ∂m = ∫ p, φ₁ p ∂m - ∫ x, φ_back x ∂νh := by
    rw [integral_sub hφ₁_int_m hφb_m, integral_comp_mp hmp_fst_m hφb_int.aestronglyMeasurable]
  have hφ₁_lt : ∫ p, φ₁ p ∂m <
      subadditiveConstant
        (fun n y ↦
          Real.log ‖rvInducedWedgeOp hπ hm hkg e he hγ₀_loop hunb n y‖) ν₀ := by
    linarith [hψ_neg, hψ_eval, hΛ_eq]
  exact lt_of_le_of_lt hθ_le_m hφ₁_lt

end ProkhorovLift

end Dynamics
