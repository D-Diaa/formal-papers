module

public import PaperLib.Probability.SingularSPDE.MicroscopicLimit.WholeLineLimit
public import PaperLib.Probability.SingularSPDE.MicroscopicLimit.NarrowGrowth

import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Compact
import PaperLib.Probability.SingularSPDE.WholeLineSHE.MartingaleProblem
import PaperLib.Probability.SingularSPDE.WholeLineSHE.WholeLineMartingale

/-!
# Full-Sequence Convergence and Dembo–Tsai Scaling-Limit Assembly

Upgrades subsequential weak convergence of patched space-time interpolants on
$C([0, T], C(\mathbb{R}))$ and $C((0, T], C(\mathbb{R}))$ to full-sequence tightness and weak
convergence in Skorokhod spaces via martingale-problem law uniqueness, assembling
`demboTsai_microscopic_she_convergence_proof`.
-/

@[expose] public section

open Filter MeasureTheory Set Real
open scoped NNReal ENNReal Topology ProbabilityTheory ContDiff BoundedContinuousFunction

open PaperLib.ProbabilityTheory.MicroscopicLimit

namespace ProbabilityTheory.MicroscopicLimit

section TightnessAndPushforward

private lemma equicontinuous_of_isCompact_contMap {X : Type*} [MetricSpace X] [CompactSpace X]
    (K : Set C(X, ℝ)) (hK : IsCompact K) {η : ℝ} (hη : 0 < η) :
    ∃ δ > (0 : ℝ), ∀ g ∈ K, ∀ x y : X, dist x y ≤ δ → |g x - g y| ≤ η := by
  obtain ⟨t, ht_fin, ht_cov⟩ :=
    Metric.totallyBounded_iff.mp hK.totallyBounded (η / 3) (by positivity)
  let S : Finset C(X, ℝ) := ht_fin.toFinset
  have hS_cov : ∀ g ∈ K, ∃ h ∈ S, dist g h < η / 3 := fun g hg ↦ by
    obtain ⟨h, hh, hdist⟩ := mem_iUnion₂.mp (ht_cov hg)
    exact ⟨h, ht_fin.mem_toFinset.mpr hh, hdist⟩
  have huc : ∀ h : C(X, ℝ), ∃ δh > (0 : ℝ),
      ∀ x y : X, dist x y < δh → |h x - h y| < η / 3 := fun h ↦ by
    simpa only [Real.dist_eq] using
      Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous h.continuous)
        (η / 3) (by positivity)
  let δfn : C(X, ℝ) → ℝ := fun h ↦ (huc h).choose / 2
  have hδfn_pos : ∀ h : C(X, ℝ), 0 < δfn h := fun h ↦ half_pos (huc h).choose_spec.1
  let δ : ℝ := if hS : S.Nonempty then S.inf' hS δfn else 1
  have hδ_pos : 0 < δ := by
    by_cases hS : S.Nonempty
    · dsimp only [δ]; simp only [hS, ↓reduceDIte]
      exact (Finset.lt_inf'_iff hS).mpr fun h _ ↦ hδfn_pos h
    · dsimp only [δ]; simp only [hS, ↓reduceDIte]; exact zero_lt_one
  refine ⟨δ, hδ_pos, fun g hg x y hxy ↦ ?_⟩
  obtain ⟨h, hhS, hgh⟩ := hS_cov g hg
  have hS_ne : S.Nonempty := ⟨h, hhS⟩
  have hδ_le : δ ≤ δfn h := by
    change (if hS : S.Nonempty then S.inf' hS δfn else 1) ≤ δfn h
    simp only [hS_ne, ↓reduceDIte]
    exact Finset.inf'_le _ hhS
  have hlt : dist x y < (huc h).choose :=
    (hxy.trans hδ_le).trans_lt (half_lt_self (huc h).choose_spec.1)
  have hh_osc : |h x - h y| < η / 3 := (huc h).choose_spec.2 x y hlt
  have h1 : |g x - h x| ≤ dist g h := by
    simpa [Real.dist_eq] using (ContinuousMap.dist_apply_le_dist x : dist (g x) (h x) ≤ dist g h)
  have h2 : |h y - g y| ≤ dist g h := by
    rw [abs_sub_comm]
    simpa [Real.dist_eq] using (ContinuousMap.dist_apply_le_dist y : dist (g y) (h y) ≤ dist g h)
  calc |g x - g y|
      ≤ |g x - h x| + |h x - g y| := abs_sub_le _ _ _
    _ ≤ |g x - h x| + (|h x - h y| + |h y - g y|) :=
        add_le_add le_rfl (abs_sub_le _ _ _)
    _ ≤ dist g h + (η / 3 + dist g h) := by linarith
    _ ≤ η := by linarith

private lemma exists_isIntervalSparsePartition_mesh_le {a b r : ℝ} (hab : a ≤ b) (hr : 0 < r) :
    ∃ (δ : ℝ) (m : ℕ) (p : Fin (m + 1) → ℝ),
      0 < δ ∧ IsIntervalSparsePartition a b δ m p ∧
        ∀ (i : Fin m) (s u : Icc a b),
          s.1 ∈ Ico (p i.castSucc) (p i.succ) → u.1 ∈ Ico (p i.castSucc) (p i.succ) →
          |s.1 - u.1| ≤ r := by
  by_cases hba : b - a ≤ r
  · refine ⟨1, 1, ![a, b], zero_lt_one, isIntervalSparsePartition_one hab 1, fun i s u hs hu ↦ ?_⟩
    fin_cases i
    change a ≤ s.1 ∧ s.1 < b at hs
    change a ≤ u.1 ∧ u.1 < b at hu
    rw [abs_le]; constructor <;> linarith [hs.1, hs.2, hu.1, hu.2, hba]
  · have hr_lt : r < b - a := lt_of_not_ge hba
    let m : ℕ := Nat.ceil ((b - a) / r)
    have hm_gt1 : 1 < m := Nat.lt_ceil.mpr (by simpa using (one_lt_div hr).mpr hr_lt)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hm_gt1
    let h : ℝ := (b - a) / (m : ℝ)
    have hh_pos : 0 < h := div_pos (sub_pos.mpr (by linarith)) hm_pos
    have hh_le : h ≤ r := by
      dsimp only [h]
      rw [div_le_iff₀ hm_pos]
      have hceil : (b - a) / r ≤ (m : ℝ) := Nat.le_ceil _
      exact (div_le_iff₀ hr).mp hceil |>.trans_eq (mul_comm _ _)
    let δ : ℝ := h / 2
    let p : Fin (m + 1) → ℝ := fun i ↦ a + (i : ℝ) * h
    have hp_step : ∀ i : Fin m, p i.succ - p i.castSucc = h := fun i ↦ by
      dsimp only [p, Fin.val_succ, Fin.val_castSucc]
      push_cast; ring
    have hp_strict : StrictMono p := fun i j hij ↦ by
      dsimp only [p]
      have hij' : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
      linarith [mul_lt_mul_of_pos_right hij' hh_pos]
    refine ⟨δ, m, p, half_pos hh_pos, ?_, fun i s u hs hu ↦ ?_⟩
    · refine ⟨by simp [p], ?_, fun i ↦ ?_, fun _ ↦ hp_strict, fun i _ ↦ ?_⟩
      · dsimp only [p, Fin.val_last, h]
        field_simp [hm_pos.ne']; ring
      · linarith [hp_step i]
      · rw [hp_step i]; exact half_lt_self hh_pos
    · rw [mem_Ico] at hs hu
      have hlen : p i.succ - p i.castSucc ≤ r := (hp_step i).le.trans hh_le
      rw [abs_le]; constructor <;> linarith [hs.1, hs.2, hu.1, hu.2]

private lemma isLineSkorokhodTightSeqOn_ofContinuous_of_isTightMeasureSet
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {a b : ℝ} (hab : a ≤ b)
    (P : ∀ N : ℕ, Measure (Ω N)) [∀ N, IsProbabilityMeasure (P N)]
    (F : ∀ N : ℕ, Ω N → C(Icc a b, C(ℝ, ℝ)))
    (hF_am : ∀ N, AEMeasurable (F N) (P N))
    (h_tight : IsTightMeasureSet {x | ∃ N : ℕ, (P N).map (F N) = x}) :
    IsLineSkorokhodTightSeqOn a b P
      (fun N om ↦ LineSkorokhodSpace.ofContinuous a b (F N om)) := by
  let curryH : C(Icc a b × ℝ, ℝ) ≃ₜ C(Icc a b, C(ℝ, ℝ)) :=
    @Homeomorph.curry (Icc a b) ℝ ℝ _ _ _ _ inferInstance
  let boxMap (R : ℝ) (f : C(Icc a b, C(ℝ, ℝ))) : C(Icc a b × Icc (-R) R, ℝ) :=
    (curryH.symm f).comp
      ⟨fun p ↦ (p.1, p.2.1), continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)⟩
  have hboxMap_cont : ∀ R : ℝ, Continuous (boxMap R) := fun R ↦
    (ContinuousMap.continuous_precomp
      ⟨fun p : Icc a b × Icc (-R) R ↦ (p.1, p.2.1),
        continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)⟩).comp
      curryH.symm.continuous
  have hboxMap_apply : ∀ R f t x, boxMap R f (t, x) = f t x.1 := fun _ _ _ _ ↦ rfl
  have hprob_compl : ∀ (Kset : Set C(Icc a b, C(ℝ, ℝ))) {ε : ℝ},
      0 < ε → IsCompact Kset →
      (∀ N, (P N).map (F N) Ksetᶜ ≤ ENNReal.ofReal (ε / 2)) →
      ∀ N, (P N).real (F N ⁻¹' Ksetᶜ) < ε := fun Kset {ε} hε hK_comp hK_bd N ↦ by
    have hmeas_c : MeasurableSet Ksetᶜ := hK_comp.isClosed.isOpen_compl.measurableSet
    have heq : P N (F N ⁻¹' Ksetᶜ) = ((P N).map (F N)) Ksetᶜ :=
      (Measure.map_apply_of_aemeasurable (hF_am N) hmeas_c).symm
    rw [Measure.real_def, heq]
    have hle : (((P N).map (F N)) Ksetᶜ).toReal ≤ ε / 2 :=
      ENNReal.toReal_le_of_le_ofReal (half_pos hε).le (hK_bd N)
    linarith
  refine ⟨fun K hK ε hε ↦ ?_, fun K hK η hη ε hε ↦ ?_, fun η hη ε hε ↦ ?_⟩
  · obtain ⟨Kset, hK_comp, hK_bd⟩ :=
      isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp h_tight
        (ENNReal.ofReal (ε / 2)) (by positivity)
    have hK_bd' : ∀ N, (P N).map (F N) Ksetᶜ ≤ ENNReal.ofReal (ε / 2) := fun N ↦
      hK_bd _ ⟨N, rfl⟩
    have himg : IsCompact (boxMap K '' Kset) := hK_comp.image (hboxMap_cont K)
    obtain ⟨M₀, hM₀⟩ :=
      (Metric.isBounded_iff_subset_closedBall (0 : C(Icc a b × Icc (-K) K, ℝ))).mp himg.isBounded
    refine ⟨max M₀ 0, le_max_right _ _, Eventually.of_forall fun N ↦ ?_⟩
    refine (measureReal_mono (fun om hom ↦ ?_) (measure_ne_top _ _)).trans_lt
      (hprob_compl Kset hε hK_comp hK_bd' N)
    by_contra hmem
    rw [mem_preimage, mem_compl_iff, not_not] at hmem
    rcases hom with ⟨t, x, hx, hgt⟩
    let x' : Icc (-K) K := ⟨x, abs_le.mp hx⟩
    have hdist : dist (boxMap K (F N om)) 0 ≤ M₀ := by
      simpa [Metric.mem_closedBall] using hM₀ (mem_image_of_mem _ hmem)
    have hdist_pt : dist (boxMap K (F N om) (t, x'))
        ((0 : C(Icc a b × Icc (-K) K, ℝ)) (t, x')) ≤ dist (boxMap K (F N om)) 0 :=
      ContinuousMap.dist_apply_le_dist (t, x')
    have hpt : |F N om t x| ≤ M₀ := by
      simpa [Real.dist_eq, hboxMap_apply] using hdist_pt.trans hdist
    exact not_lt.mpr (hpt.trans (le_max_left _ _)) hgt
  · obtain ⟨Kset, hK_comp, hK_bd⟩ :=
      isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp h_tight
        (ENNReal.ofReal (ε / 2)) (by positivity)
    have hK_bd' : ∀ N, (P N).map (F N) Ksetᶜ ≤ ENNReal.ofReal (ε / 2) := fun N ↦
      hK_bd _ ⟨N, rfl⟩
    have himg : IsCompact (boxMap K '' Kset) := hK_comp.image (hboxMap_cont K)
    obtain ⟨δ, hδ_pos, hδ_eq⟩ := equicontinuous_of_isCompact_contMap (boxMap K '' Kset) himg hη
    refine ⟨δ, hδ_pos, Eventually.of_forall fun N ↦ ?_⟩
    refine (measureReal_mono (fun om hom ↦ ?_) (measure_ne_top _ _)).trans_lt
      (hprob_compl Kset hε hK_comp hK_bd' N)
    by_contra hmem
    rw [mem_preimage, mem_compl_iff, not_not] at hmem
    rcases hom with ⟨t, x, y, hx, hy, hxy, hgt⟩
    let x' : Icc (-K) K := ⟨x, abs_le.mp hx⟩
    let y' : Icc (-K) K := ⟨y, abs_le.mp hy⟩
    have hdp : dist (t, x') (t, y') ≤ δ := by
      rw [Prod.dist_eq, dist_self, max_eq_right (dist_nonneg)]
      simpa [Subtype.dist_eq, Real.dist_eq] using hxy
    have hosc := hδ_eq _ (mem_image_of_mem _ hmem) (t, x') (t, y') hdp
    rw [hboxMap_apply, hboxMap_apply] at hosc
    exact not_lt.mpr hosc hgt
  · obtain ⟨Kset, hK_comp, hK_bd⟩ :=
      isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp h_tight
        (ENNReal.ofReal (ε / 2)) (by positivity)
    have hK_bd' : ∀ N, (P N).map (F N) Ksetᶜ ≤ ENNReal.ofReal (ε / 2) := fun N ↦
      hK_bd _ ⟨N, rfl⟩
    obtain ⟨k₀, hk₀⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < η / 3)
      (by norm_num : (2⁻¹ : ℝ) < 1)
    have hk₀' : (2⁻¹ : ℝ) ^ (k₀ + 1) < η / 3 :=
      (pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ k₀)).trans_lt hk₀
    let R : ℝ := (k₀ : ℝ) + 1
    have himg : IsCompact (boxMap R '' Kset) := hK_comp.image (hboxMap_cont R)
    obtain ⟨r, hr_pos, hr_eq⟩ := equicontinuous_of_isCompact_contMap (boxMap R '' Kset) himg
      (by positivity : 0 < η / 3)
    obtain ⟨δ, m, p, hδ_pos, hp_part, hp_mesh⟩ :=
      exists_isIntervalSparsePartition_mesh_le hab hr_pos
    refine ⟨δ, hδ_pos, Eventually.of_forall fun N ↦ ?_⟩
    refine (measureReal_mono (fun om hom ↦ ?_) (measure_ne_top _ _)).trans_lt
      (hprob_compl Kset hε hK_comp hK_bd' N)
    by_contra hmem
    rw [mem_preimage, mem_compl_iff, not_not] at hmem
    refine hom ⟨m, p, hp_part, fun i s u hs hu ↦ ?_⟩
    have hsu : |s.1 - u.1| ≤ r := hp_mesh i s u hs hu
    have hbox : lineCompactBoxSup R (F N om s) (F N om u) ≤ η / 3 := by
      refine (lineCompactBoxSup_le_iff (by positivity : 0 ≤ R)).mpr fun x hx ↦ ?_
      let x' : Icc (-R) R := ⟨x, hx⟩
      have hdp : dist (s, x') (u, x') ≤ r := by
        rw [Prod.dist_eq, dist_self, max_eq_left (dist_nonneg)]
        simpa [Subtype.dist_eq, Real.dist_eq] using hsu
      have hosc := hr_eq _ (mem_image_of_mem _ hmem) (s, x') (u, x') hdp
      simpa [hboxMap_apply] using hosc
    have hco := lineCompactOpenDist_le_boxSup_add_pow k₀ (F N om s) (F N om u)
    change lineCompactOpenDist (F N om s) (F N om u) ≤ η
    linarith

private lemma tendstoInLawSeq_map_of_tendsto_probMeas {M₁ M₂ : Type*} {Ω : ℕ → Type*}
    {mΩ : ∀ N, MeasurableSpace (Ω N)}
    [TopologicalSpace M₁] [MeasurableSpace M₁] [BorelSpace M₁]
    [TopologicalSpace M₂] [MeasurableSpace M₂] [BorelSpace M₂]
    {P : ∀ N : ℕ, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {X : ∀ N : ℕ, Ω N → M₁} (hX : ∀ N, AEMeasurable (X N) (P N))
    {μN : ℕ → ProbabilityMeasure M₁} (hμN : ∀ N, (μN N : Measure M₁) = (P N).map (X N))
    {ν : ProbabilityMeasure M₁} (hlim : Tendsto μN atTop (𝓝 ν))
    (g : C(M₁, M₂)) {ν₂ : ProbabilityMeasure M₂}
    (hν₂ : (ν₂ : Measure M₂) = (ν : Measure M₁).map g) :
    TendstoInLawSeq P (fun N om ↦ g (X N om)) ν₂ := by
  rw [tendstoInLawSeq_iff]
  refine ⟨fun N ↦ g.continuous.measurable.comp_aemeasurable (hX N), fun f ↦ ?_⟩
  have hbc := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim)
    (f.compContinuous g)
  have heqN : ∀ N : ℕ, ∫ om, f (g (X N om)) ∂P N =
      ∫ x, f.compContinuous g x ∂(μN N : Measure M₁) := fun N ↦ by
    rw [hμN N, integral_map (hX N) (f.compContinuous g).continuous.aestronglyMeasurable]
    rfl
  have heqν : ∫ y, f y ∂(ν₂ : Measure M₂) = ∫ x, f.compContinuous g x ∂(ν : Measure M₁) := by
    rw [hν₂, integral_map g.continuous.measurable.aemeasurable f.continuous.aestronglyMeasurable]
    rfl
  simpa only [heqN, heqν] using hbc

private lemma isTightMeasureSet_map_of_isTightMeasureSet {M₁ M₂ : Type*}
    [TopologicalSpace M₁] [MeasurableSpace M₁] [BorelSpace M₁]
    [TopologicalSpace M₂] [MeasurableSpace M₂] [T2Space M₂] [BorelSpace M₂]
    {μN : ℕ → Measure M₁} {g : M₁ → M₂} (hg_cont : Continuous g)
    (h_tight : IsTightMeasureSet {x | ∃ N : ℕ, μN N = x}) :
    IsTightMeasureSet {x | ∃ N : ℕ, (μN N).map g = x} := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨K, hK_comp, hK_bd⟩ :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp h_tight ε hε
  refine ⟨g '' K, hK_comp.image hg_cont, ?_⟩
  rintro _ ⟨N, rfl⟩
  have hmeas_c : MeasurableSet (g '' K)ᶜ :=
    (hK_comp.image hg_cont).isClosed.isOpen_compl.measurableSet
  rw [Measure.map_apply hg_cont.measurable hmeas_c]
  refine (measure_mono fun x hx ↦ ?_).trans (hK_bd _ ⟨N, rfl⟩)
  intro hxK
  exact hx (mem_image_of_mem g hxK)

end TightnessAndPushforward

section FullConvergenceProof

/-- Full constructive proof of `ProbabilityTheory.demboTsai_microscopic_she_convergence`. -/
theorem demboTsai_microscopic_she_convergence_proof.{u} (α lam T : ℝ)
    (hα : 0 < α) (hT : 0 < T) :
    (∀ {Ω : ℕ → Type u} [mΩ : ∀ N, MeasurableSpace (Ω N)]
      (P : ∀ N : ℕ, Measure (Ω N)) [∀ N, IsProbabilityMeasure (P N)]
      (ℱ : ∀ N : ℕ, Filtration ℝ (mΩ N))
      (Z D : ∀ N : ℕ, ℝ → ℤ → Ω N → ℝ) (E : ∀ N : ℕ, ℝ → ℤ → ℤ → Ω N → ℝ)
      (z₀ : C(ℝ, ℝ)) (YPath : ∀ N : ℕ, Ω N → LineSkorokhodSpace 0 T),
      HasSubexpGrowth z₀ → HasMicroscopicHeatSemimartingale α lam T P ℱ Z D E →
      HasMicroscopicErrorVanishingOn 0 T P D E → HasMicroscopicMomentBoundsOn 0 T P Z →
      HasMicroscopicNearStationaryInit P Z z₀ → HasMicroscopicPathRealizationOn 0 T P Z YPath →
      IsLineSkorokhodTightSeqOn 0 T P YPath ∧
        ∃ (Ω' : Type) (mΩ' : MeasurableSpace Ω') (μ' : Measure Ω') (ℱ' : Filtration ℝ mΩ')
          (Zcont : Ω' → C(Icc (0 : ℝ) T, C(ℝ, ℝ)))
          (ν : ProbabilityMeasure (LineSkorokhodSpace 0 T)),
          IsWholeLineSheMartingaleSolution μ' ℱ' T α lam z₀ Zcont ∧
            (ν : Measure (LineSkorokhodSpace 0 T)) =
              μ'.map (LineSkorokhodSpace.ofContinuous 0 T ∘ Zcont) ∧
            TendstoInLawSeq P YPath ν) ∧
    (∀ {Ω : ℕ → Type u} [mΩ : ∀ N, MeasurableSpace (Ω N)]
      (P : ∀ N : ℕ, Measure (Ω N)) [∀ N, IsProbabilityMeasure (P N)]
      (ℱ : ∀ N : ℕ, Filtration ℝ (mΩ N))
      (Z D : ∀ N : ℕ, ℝ → ℤ → Ω N → ℝ) (E : ∀ N : ℕ, ℝ → ℤ → ℤ → Ω N → ℝ)
      (YPath : ∀ N : ℕ, Ω N → LinePosSkorokhodSpace T),
      HasMicroscopicHeatSemimartingale α lam T P ℱ Z D E →
      (∀ ε ∈ Ioo (0 : ℝ) T, HasMicroscopicErrorVanishingOn ε T P D E) →
      HasMicroscopicNarrowWedgeMomentBounds T P Z →
      HasMicroscopicNarrowWedgeInit P Z → HasMicroscopicPosPathRealization T P Z YPath →
      (∀ (ε : ℝ) (hε : 0 < ε), ε < T →
        IsLineSkorokhodTightSeqOn ε T P (fun N om ↦ (YPath N om).restrictIcc hε)) ∧
        ∃ (Ω' : Type) (mΩ' : MeasurableSpace Ω') (μ' : Measure Ω') (ℱ' : Filtration ℝ mΩ')
          (Zcont : Ω' → C(Ioc (0 : ℝ) T, C(ℝ, ℝ)))
          (ν : ProbabilityMeasure (LinePosSkorokhodSpace T))
          (νSub : ∀ ε : ℝ, 0 < ε → ε < T → ProbabilityMeasure (LineSkorokhodSpace ε T)),
          IsNarrowWedgeSheMartingaleSolution μ' ℱ' T α lam Zcont ∧
            (ν : Measure (LinePosSkorokhodSpace T)) =
              μ'.map (LinePosSkorokhodSpace.ofContinuous T ∘ Zcont) ∧
            TendstoInLawSeq P YPath ν ∧
            ∀ (ε : ℝ) (hε : 0 < ε) (hεT : ε < T),
              (νSub ε hε hεT : Measure (LineSkorokhodSpace ε T)) =
                μ'.map ((LineSkorokhodSpace.ofContinuous ε T ∘ restrictPosToIcc hε) ∘ Zcont) ∧
              TendstoInLawSeq P (fun N om ↦ (YPath N om).restrictIcc hε) (νSub ε hε hεT)) := by
  refine ⟨?_, ?_⟩
  · intro Ω mΩ P hP ℱ Z D E z₀ YPath hz₀ hSemi hErr hMom hInit hPath
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (aemeasurable_semimartingale_point hSemi)
    let Zc := patchedNearTimeInterp T Z N₀
    have hZc_am : ∀ N, AEMeasurable (Zc N) (P N) :=
      aemeasurable_patchedNearTimeInterp hT hN₀
    let μN : ℕ → ProbabilityMeasure C(Icc (0 : ℝ) T, C(ℝ, ℝ)) := fun N ↦
      ⟨(P N).map (Zc N), (Measure.isProbabilityMeasure_map_iff (hZc_am N)).mpr inferInstance⟩
    have htight : IsTightMeasureSet
        {x | ∃ N : ℕ, (μN N : Measure C(Icc (0 : ℝ) T, C(ℝ, ℝ))) = x} :=
      isTight_patchedNearTimeInterp hα hT hSemi hMom hInit hN₀
    obtain ⟨ν₀, φ₀, hφ₀, hlim₀⟩ := exists_subseq_tendsto_of_isTightMeasureSet μN htight
    have hsol₀ : IsWholeLineSheMartingaleSolution (ν₀ : Measure C(Icc (0 : ℝ) T, C(ℝ, ℝ)))
        (coordNearFiltration T) T α lam z₀ id :=
      isWholeLineSheMartingaleSolution_of_tendsto_patchedNearTimeInterp
        hα hT hSemi hErr hMom hInit hN₀ (fun _ ↦ rfl) hφ₀ hlim₀
    have hfull : Tendsto μN atTop (𝓝 ν₀) := by
      refine tendsto_of_isTightMeasureSet_unique_subseq μN htight fun ψ ν' hψ hlim' ↦ ?_
      have hsol' : IsWholeLineSheMartingaleSolution (ν' : Measure C(Icc (0 : ℝ) T, C(ℝ, ℝ)))
          (coordNearFiltration T) T α lam z₀ id :=
        isWholeLineSheMartingaleSolution_of_tendsto_patchedNearTimeInterp
          hα hT hSemi hErr hMom hInit hN₀ (fun _ ↦ rfl) hψ hlim'
      refine ProbabilityMeasure.toMeasure_injective ?_
      have huniq := wholeLineSheMartingale_law_unique hα hT hz₀ hsol' hsol₀
      simpa only [Measure.map_id] using huniq
    let gSk : C(C(Icc (0 : ℝ) T, C(ℝ, ℝ)), LineSkorokhodSpace 0 T) :=
      ⟨LineSkorokhodSpace.ofContinuous 0 T, LineSkorokhodSpace.continuous_ofContinuous 0 T⟩
    let ZcSk : ∀ N : ℕ, Ω N → LineSkorokhodSpace 0 T := fun N om ↦ gSk (Zc N om)
    have hZcSk_am : ∀ N, AEMeasurable (ZcSk N) (P N) := fun N ↦
      (LineSkorokhodSpace.measurable_ofContinuous 0 T).comp_aemeasurable (hZc_am N)
    have hZcSk_tight : IsLineSkorokhodTightSeqOn 0 T P ZcSk :=
      isLineSkorokhodTightSeqOn_ofContinuous_of_isTightMeasureSet hT.le P Zc hZc_am htight
    let ν : ProbabilityMeasure (LineSkorokhodSpace 0 T) :=
      ⟨(ν₀ : Measure C(Icc (0 : ℝ) T, C(ℝ, ℝ))).map gSk,
        (Measure.isProbabilityMeasure_map_iff
          (LineSkorokhodSpace.measurable_ofContinuous 0 T).aemeasurable).mpr inferInstance⟩
    have hZcSk_lim : TendstoInLawSeq P ZcSk ν :=
      tendstoInLawSeq_map_of_tendsto_probMeas hZc_am (fun _ ↦ rfl) hfull gSk rfl
    obtain ⟨κ₁₆, hκ₁₆, C₁₆, hC₁₆, hMom32⟩ := hMom 16 (by omega)
    have hMom32' : ∀ᶠ N in atTop, ∀ s ∈ Icc (0 : ℝ) T, ∀ x : ℤ,
        Integrable (fun om ↦ |Z N ((N : ℝ) ^ 2 * s) x om| ^ 32) (P N) ∧
        ∫ om, |Z N ((N : ℝ) ^ 2 * s) x om| ^ 32 ∂P N ≤
          C₁₆ * Real.exp (32 * κ₁₆ * |(x : ℝ)| / (N : ℝ)) := by
      filter_upwards [hMom32] with N hN s hs x
      simpa only [show (2 * 16 : ℕ) = 32 by norm_num,
        show (2 : ℝ) * (16 : ℕ) = 32 by norm_num] using hN s hs x
    have hbox : ∀ K δ : ℝ, 0 < K → 0 < δ →
        Tendsto (fun N : ℕ ↦ (P N).real {om | ∃ (t : Icc (0 : ℝ) T) (x : ℝ), |x| ≤ K ∧
          δ < |YPath N om t x - ZcSk N om t x|}) atTop (𝓝 0) := fun K δ hK hδ ↦ by
      have hbox0 := tendsto_probReal_piecewiseTimeInterp_box hT le_rfl hT le_rfl hSemi
        hPath.eq_interp hκ₁₆ hC₁₆ hMom32' hK hδ
      have hbox1 : Tendsto (fun N : ℕ ↦ (P N).real {om | ∃ (t : Icc (0 : ℝ) T) (x : ℝ),
          |x| ≤ K ∧ δ < |Zc N om t x - YPath N om t x|}) atTop (𝓝 0) := by
        refine hbox0.congr' ?_
        filter_upwards [eventually_ge_atTop N₀] with N hN
        congr 2; ext om; simp only [Zc, patchedNearTimeInterp_of_le Z hN om]
      refine hbox1.congr fun N ↦ ?_
      congr 2; ext om; simp only [ZcSk, gSk, ContinuousMap.coe_mk,
        LineSkorokhodSpace.ofContinuous_apply, abs_sub_comm]
    obtain ⟨hY_tight, hY_lim⟩ := skorokhod_interval_tight_and_tendsto_of_compact_box P
      hPath.aemeasurable hZcSk_tight hZcSk_lim hbox
    refine ⟨hY_tight, C(Icc (0 : ℝ) T, C(ℝ, ℝ)), inferInstance,
      (ν₀ : Measure C(Icc (0 : ℝ) T, C(ℝ, ℝ))), coordNearFiltration T, id, ν,
      hsol₀, rfl, hY_lim⟩
  · intro Ω mΩ P hP ℱ Z D E YPath hSemi hErr hMom hInit hPath
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (aemeasurable_semimartingale_point hSemi)
    let Zc := patchedNarrowTimeInterp hT Z N₀
    have hZc_am : ∀ N, AEMeasurable (Zc N) (P N) :=
      aemeasurable_patchedNarrowTimeInterp hT hN₀
    have hpol : PolishSpace C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) := polishSpace_narrowWedgeCont hT
    let μN : ℕ → ProbabilityMeasure C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) := fun N ↦
      ⟨(P N).map (Zc N), (Measure.isProbabilityMeasure_map_iff (hZc_am N)).mpr inferInstance⟩
    have htight : IsTightMeasureSet
        {x | ∃ N : ℕ, (μN N : Measure C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) = x} :=
      isTight_patchedNarrowTimeInterp hα hT hSemi hMom hN₀
    obtain ⟨ν₀, φ₀, hφ₀, hlim₀⟩ := exists_subseq_tendsto_of_isTightMeasureSet μN htight
    have hsol₀ : IsNarrowWedgeSheMartingaleSolution (ν₀ : Measure C(Ioc (0 : ℝ) T, C(ℝ, ℝ)))
        (coordPosFiltration T) T α lam id :=
      isNarrowWedgeSheMartingaleSolution_of_tendsto_patchedNarrowTimeInterp
        hα hT hSemi hErr hMom hInit hN₀ (fun _ ↦ rfl) hφ₀ hlim₀
    have hfull : Tendsto μN atTop (𝓝 ν₀) := by
      refine tendsto_of_isTightMeasureSet_unique_subseq μN htight fun ψ ν' hψ hlim' ↦ ?_
      have hsol' : IsNarrowWedgeSheMartingaleSolution (ν' : Measure C(Ioc (0 : ℝ) T, C(ℝ, ℝ)))
          (coordPosFiltration T) T α lam id :=
        isNarrowWedgeSheMartingaleSolution_of_tendsto_patchedNarrowTimeInterp
          hα hT hSemi hErr hMom hInit hN₀ (fun _ ↦ rfl) hψ hlim'
      refine ProbabilityMeasure.toMeasure_injective ?_
      have huniq := narrowWedgeSheMartingale_law_unique hα hT hsol' hsol₀
      simpa only [Measure.map_id] using huniq
    let gPos : C(C(Ioc (0 : ℝ) T, C(ℝ, ℝ)), LinePosSkorokhodSpace T) :=
      ⟨LinePosSkorokhodSpace.ofContinuous T, LinePosSkorokhodSpace.continuous_ofContinuous T⟩
    let ZcPos : ∀ N : ℕ, Ω N → LinePosSkorokhodSpace T := fun N om ↦ gPos (Zc N om)
    have hZcPos_am : ∀ N, AEMeasurable (ZcPos N) (P N) := fun N ↦
      (LinePosSkorokhodSpace.measurable_ofContinuous T).comp_aemeasurable (hZc_am N)
    let ν : ProbabilityMeasure (LinePosSkorokhodSpace T) :=
      ⟨(ν₀ : Measure C(Ioc (0 : ℝ) T, C(ℝ, ℝ))).map gPos,
        (Measure.isProbabilityMeasure_map_iff
          (LinePosSkorokhodSpace.measurable_ofContinuous T).aemeasurable).mpr inferInstance⟩
    have hZcPos_lim : TendstoInLawSeq P ZcPos ν :=
      tendstoInLawSeq_map_of_tendsto_probMeas hZc_am (fun _ ↦ rfl) hfull gPos rfl
    let νSub : ∀ ε : ℝ, 0 < ε → ε < T → ProbabilityMeasure (LineSkorokhodSpace ε T) :=
      fun ε hε _ ↦
        ⟨(ν₀ : Measure C(Ioc (0 : ℝ) T, C(ℝ, ℝ))).map
            (LineSkorokhodSpace.ofContinuous ε T ∘ restrictPosToIcc hε),
          (Measure.isProbabilityMeasure_map_iff
            ((LineSkorokhodSpace.measurable_ofContinuous ε T).comp
              (measurable_restrictPosToIcc hε)).aemeasurable).mpr inferInstance⟩
    have hZc_sub_tight : ∀ (ε : ℝ) (hε : 0 < ε), ε < T →
        IsLineSkorokhodTightSeqOn ε T P (fun N om ↦ (ZcPos N om).restrictIcc hε) :=
      fun ε hε hεT ↦ by
        let resε : C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) → C(Icc ε T, C(ℝ, ℝ)) := restrictPosToIcc hε
        have hresε_cont : Continuous resε := ContinuousMap.continuous_precomp _
        have hresε_tight : IsTightMeasureSet
            {x | ∃ N : ℕ, (P N).map (resε ∘ Zc N) = x} := by
          have heq : {x | ∃ N : ℕ, (P N).map (resε ∘ Zc N) = x} =
              {x | ∃ N : ℕ, ((μN N : Measure C(Ioc (0 : ℝ) T, C(ℝ, ℝ))).map resε) = x} := by
            ext x; simp only [Set.mem_ofPred_eq, μN, ProbabilityMeasure.coe_mk]
            exact exists_congr fun N ↦ by
              rw [AEMeasurable.map_map_of_aemeasurable hresε_cont.measurable.aemeasurable
                (hZc_am N)]
          rw [heq]
          exact isTightMeasureSet_map_of_isTightMeasureSet hresε_cont htight
        exact isLineSkorokhodTightSeqOn_ofContinuous_of_isTightMeasureSet hεT.le P
          (fun N om ↦ resε (Zc N om))
          (fun N ↦ hresε_cont.measurable.comp_aemeasurable (hZc_am N)) hresε_tight
    have hZc_sub_lim : ∀ (ε : ℝ) (hε : 0 < ε) (hεT : ε < T),
        TendstoInLawSeq P (fun N om ↦ (ZcPos N om).restrictIcc hε) (νSub ε hε hεT) :=
      fun ε hε _ ↦ by
        let gSub : C(C(Ioc (0 : ℝ) T, C(ℝ, ℝ)), LineSkorokhodSpace ε T) :=
          ⟨LineSkorokhodSpace.ofContinuous ε T ∘ restrictPosToIcc hε,
            (LineSkorokhodSpace.continuous_ofContinuous ε T).comp
              (ContinuousMap.continuous_precomp _)⟩
        have hcomp : (fun N om ↦ (ZcPos N om).restrictIcc hε) = fun N om ↦ gSub (Zc N om) := by
          funext N om; ext t; rfl
        rw [hcomp]
        exact tendstoInLawSeq_map_of_tendsto_probMeas hZc_am (fun _ ↦ rfl) hfull gSub rfl
    have hbox : ∀ (ε : ℝ) (hε : 0 < ε), ε < T → ∀ (K δ : ℝ), 0 < K → 0 < δ →
        Tendsto (fun N : ℕ ↦ (P N).real {om | ∃ (t : Icc ε T) (x : ℝ), |x| ≤ K ∧
          δ < |(YPath N om).restrictIcc hε t x - (ZcPos N om).restrictIcc hε t x|})
          atTop (𝓝 0) := fun ε hε hεT K δ hK hδ ↦ by
      have hbox0 := tendsto_probReal_piecewiseTimeInterpPos_box hT hSemi hMom hPath.eq_interp
        hε hεT hK hδ
      have hbox1 : Tendsto (fun N : ℕ ↦ (P N).real {om | ∃ (t : Icc ε T) (x : ℝ), |x| ≤ K ∧
          δ < |Zc N om ⟨t.1, hε.trans_le t.2.1, t.2.2⟩ x -
            (YPath N om).restrictIcc hε t x|}) atTop (𝓝 0) := by
        refine hbox0.congr' ?_
        filter_upwards [eventually_ge_atTop N₀] with N hN
        congr 2; ext om; simp only [Zc, patchedNarrowTimeInterp_of_le hT Z hN om]
      refine hbox1.congr fun N ↦ ?_
      congr 2; ext om; simp only [ZcPos, gPos, ContinuousMap.coe_mk,
        LinePosSkorokhodSpace.restrictIcc_apply, LinePosSkorokhodSpace.ofContinuous_apply,
        abs_sub_comm]
    obtain ⟨hY_sub, hY_lim⟩ := pos_skorokhod_tight_and_tendsto_of_compact_box P hT
      hPath.aemeasurable hPath.aemeasurable_restrict hZc_sub_tight hZcPos_lim hZc_sub_lim hbox
    refine ⟨fun ε hε hεT ↦ (hY_sub ε hε hεT).1,
      C(Ioc (0 : ℝ) T, C(ℝ, ℝ)), inferInstance,
      (ν₀ : Measure C(Ioc (0 : ℝ) T, C(ℝ, ℝ))), coordPosFiltration T, id, ν, νSub,
      hsol₀, rfl, hY_lim, fun ε hε hεT ↦ ⟨rfl, (hY_sub ε hε hεT).2⟩⟩

end FullConvergenceProof

/-- `DiscreteHeat.latticeBox 0` is the singleton `{0}`. -/
@[simp] lemma latticeBox_zero : DiscreteHeat.latticeBox 0 = {0} := by
  ext x; simp [DiscreteHeat.mem_latticeBox]

end ProbabilityTheory.MicroscopicLimit
