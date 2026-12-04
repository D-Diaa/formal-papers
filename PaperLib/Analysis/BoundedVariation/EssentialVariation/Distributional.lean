module

public import PaperLib.Analysis.BoundedVariation.EssentialVariation.Basic
public import TauCeti.Analysis.BoundedVariation.Space

import TauCeti.Analysis.BoundedVariation.OneDimensional.Comparison
import TauCeti.Analysis.BoundedVariation.Real
import TauCeti.Analysis.BoundedVariation.Truncation
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Distributional Equivalence of Essential Variation on Open Intervals

This module proves the Ambrosio–Fusco–Pallara three-way equivalence on arbitrary open intervals
`(a, b) ⊆ ℝ` identifying distributional total variation (`TauCeti.totalVariationOn`), extended
essential variation (`eEssVariationOn`), and pointwise variation along the approximate-continuity
set (`eVariationOn · (approxContSet · (Set.Ioo a b))`), together with right-continuous optimal
representatives, the essential-variation and approximate-continuity characterizations of
`TauCeti.MemBV`, and the Dirichlet rational-indicator separation witness.

## Main declarations

* `TauCeti.totalVariationOn_Ioo_eq_eEssVariationOn`,
  `TauCeti.totalVariationOn_Ioo_eq_eVariationOn_approxContSet`,
  `eEssVariationOn_Ioo_eq_eVariationOn_approxContSet`: the Ambrosio–Fusco–Pallara three-way
  variation identity for locally integrable functions on `(a, b)`.
* `TauCeti.exists_ae_eq_rightContinuous_eVariationOn_Ioo`: existence of right-continuous optimal
  representatives on `(a, b)`.
* `TauCeti.memBV_Ioo_iff_eEssVariationOn`,
  `TauCeti.memBV_Ioo_iff_boundedVariationOn_approxContSet`, `TauCeti.memBV_Ioo_ratIndicator`:
  characterizations of `TauCeti.MemBV` on open intervals and the Dirichlet rational-indicator
  witness separating distributional `BV` from pointwise `BoundedVariationOn`.
-/

public section

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

/-! ### Ambrosio–Fusco–Pallara equivalence on open intervals -/

section OpenIntervalEquivalenceHelpers

private lemma tendsto_average_norm_sub_of_norm_le {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {U : Set ℝ} {x M : ℝ} (hU : IsOpen U) (hx : x ∈ U)
    (hf : LocallyIntegrableOn f U volume) (hbdd : ∀ z ∈ U, ‖f z‖ ≤ M)
    (hac : IsApproxContinuousAt f x) :
    Tendsto (fun r : ℝ ↦ ⨍ z in Metric.closedBall x r, ‖f z - f x‖) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨δ, hδ, hballU⟩ := Metric.isOpen_iff.mp hU x hx
  rw [Metric.tendsto_nhds]
  intro ε hε
  set C := max M 0 + ‖f x‖ + 1
  have hC_pos : 0 < C := by positivity
  have hac_real : Tendsto (fun r : ℝ ↦
      (volume ({z : ℝ | f z ∉ Metric.ball (f x) (ε / 2)} ∩ Metric.closedBall x r) /
        volume (Metric.closedBall x r)).toReal) (𝓝[>] 0) (𝓝 0) :=
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      ((hasApproxTendstoAt_iff.mp (isApproxContinuousAt_iff.mp hac)) _
        (Metric.ball_mem_nhds _ (half_pos hε)))
  have hev := (Metric.tendsto_nhds.mp hac_real) (ε / (2 * C)) (div_pos hε (by positivity))
  filter_upwards [Ioo_mem_nhdsGT hδ, hev] with r ⟨hr_pos, hrδ⟩ hr_dens
  rw [Real.dist_eq, sub_zero]
  set B := Metric.closedBall x r
  set A := {z : ℝ | f z ∉ Metric.ball (f x) (ε / 2)} ∩ B
  have hB_sub : B ⊆ U := (Metric.closedBall_subset_ball hrδ).trans hballU
  have hB_pos : 0 < volume B := Metric.measure_closedBall_pos volume x hr_pos
  have hB_lt_top : volume B < ⊤ := by rw [Real.volume_closedBall]; exact ENNReal.ofReal_lt_top
  have hB_real_pos : 0 < volume.real B := ENNReal.toReal_pos hB_pos.ne' hB_lt_top.ne
  have hf_intB : IntegrableOn (fun z ↦ ‖f z - f x‖) B volume :=
    ((hf.integrableOn_compact_subset hB_sub (isCompact_closedBall x r)).sub
      (integrableOn_const hB_lt_top.ne)).norm
  rw [abs_of_nonneg (average_nonneg_of_ae (Eventually.of_forall fun _ ↦ norm_nonneg _)),
    MeasureTheory.setAverage_eq, smul_eq_mul]
  let T := toMeasurable volume A
  have hAT_sub : A ⊆ T := subset_toMeasurable volume A
  have hTB_vol : volume (T ∩ B) = volume A :=
    le_antisymm ((measure_mono inter_subset_left).trans_eq (measure_toMeasurable A))
      (measure_mono (subset_inter hAT_sub inter_subset_right))
  have hbound_pt :
      ∀ z ∈ B, ‖f z - f x‖ ≤ ε / 2 + C * (T ∩ B).indicator (fun _ : ℝ ↦ (1 : ℝ)) z := by
    intro z hzB
    by_cases hzA : z ∈ A
    · have hzTB : z ∈ T ∩ B := ⟨hAT_sub hzA, hzB⟩
      simp only [hzTB, indicator_of_mem, mul_one]
      linarith [(hbdd z (hB_sub hzB)).trans (le_max_left M 0), norm_sub_le (f z) (f x)]
    · have hz_in : f z ∈ Metric.ball (f x) (ε / 2) := by
        by_contra hnot; exact hzA ⟨hnot, hzB⟩
      rw [Metric.mem_ball, dist_eq_norm] at hz_in
      have hind_nn : 0 ≤ (T ∩ B).indicator (fun _ : ℝ ↦ (1 : ℝ)) z :=
        indicator_nonneg (fun _ _ ↦ zero_le_one) z
      linarith [mul_nonneg hC_pos.le hind_nn]
  have hTB_lt_top : volume (T ∩ B) < ⊤ := (measure_mono inter_subset_right).trans_lt hB_lt_top
  have hTB_meas : MeasurableSet (T ∩ B) :=
    (measurableSet_toMeasurable volume A).inter Metric.isClosed_closedBall.measurableSet
  have hint_ind : IntegrableOn (fun z ↦ C * (T ∩ B).indicator (fun _ : ℝ ↦ (1 : ℝ)) z) B volume :=
    (((integrableOn_const hTB_lt_top.ne).integrable_indicator hTB_meas).const_mul C).integrableOn
  have hint_le : (∫ z in B, ‖f z - f x‖) ≤ (ε / 2) * volume.real B + C * volume.real A := by
    calc
      (∫ z in B, ‖f z - f x‖)
          ≤ ∫ z in B, (ε / 2 + C * (T ∩ B).indicator (fun _ : ℝ ↦ (1 : ℝ)) z) :=
            setIntegral_mono_on hf_intB ((integrableOn_const hB_lt_top.ne).add hint_ind)
              Metric.isClosed_closedBall.measurableSet hbound_pt
      _ = (∫ _ in B, ε / 2) + ∫ z in B, C * (T ∩ B).indicator (fun _ : ℝ ↦ (1 : ℝ)) z :=
            integral_add (integrableOn_const hB_lt_top.ne) hint_ind
      _ = (ε / 2) * volume.real B + C * volume.real A := by
            rw [setIntegral_const, smul_eq_mul, mul_comm (volume.real B) (ε / 2),
              integral_const_mul, setIntegral_indicator hTB_meas,
              inter_eq_right.mpr inter_subset_right, setIntegral_const, smul_eq_mul, mul_one,
              Measure.real, Measure.real, Measure.real, hTB_vol]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at hr_dens
  have hB_toReal_ne : (volume B).toReal ≠ 0 := by simpa [Measure.real] using hB_real_pos.ne'
  calc
    (volume.real B)⁻¹ * ∫ z in B, ‖f z - f x‖
        ≤ (volume.real B)⁻¹ * ((ε / 2) * volume.real B + C * volume.real A) :=
          mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hB_real_pos.le)
    _ = ε / 2 + C * (volume A / volume B).toReal := by
          rw [ENNReal.toReal_div, Measure.real, Measure.real]; field_simp [hB_toReal_ne]
    _ < ε / 2 + C * (ε / (2 * C)) := by gcongr
    _ = ε := by field_simp [hC_pos.ne']; ring

private lemma eVariationOn_approxContSet_Ioo_le_totalVariationOn {a b : ℝ} {u : ℝ → ℝ}
    (hu : LocallyIntegrableOn u (Set.Ioo a b) volume) :
    eVariationOn u (approxContSet u (Set.Ioo a b)) ≤
      TauCeti.totalVariationOn volume ⟨Set.Ioo a b, isOpen_Ioo⟩ u := by
  rw [eVariationOn]
  refine iSup_le fun ⟨m, p, hp_mono, hp_mem⟩ ↦ ?_
  let x : Fin (m + 1) → ℝ := fun i ↦ p i
  have hx : Monotone x := fun i j hij ↦ hp_mono hij
  have hIcc_sub : Set.Icc (x 0) (x (Fin.last m)) ⊆ Set.Ioo a b :=
    ordConnected_Ioo.out (mem_approxContSet.mp (hp_mem 0)).1 (mem_approxContSet.mp (hp_mem m)).1
  let L : ℝ := (∑ i : Fin (m + 1), |u (x i)|) + 1
  have hL_pos : 0 < L :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) zero_lt_one
  have hu_lt_L : ∀ i : Fin (m + 1), -L < u (x i) ∧ u (x i) < L := fun i ↦ by
    have habs : |u (x i)| ≤ ∑ j : Fin (m + 1), |u (x j)| :=
      Finset.single_le_sum (f := fun j : Fin (m + 1) ↦ |u (x j)|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
    obtain ⟨hl, hr⟩ := abs_le.mp habs
    exact ⟨by dsimp [L]; linarith, by dsimp [L]; linarith⟩
  let uL : ℝ → ℝ := fun z ↦ max (-L) (min (u z) L)
  have huL_loc : LocallyIntegrableOn uL (Set.Ioo a b) volume := by
    simpa only [Pi.sup_def, Pi.inf_def] using
      (locallyIntegrableOn_const (-L)).sup (hu.inf (locallyIntegrableOn_const L))
  have huL_bdd : ∀ z ∈ Set.Ioo a b, ‖uL z‖ ≤ L := fun z _ ↦ by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have huL_eq : ∀ i : Fin (m + 1), uL (x i) = u (x i) := fun i ↦ by
    dsimp [uL]; rw [min_eq_left (hu_lt_L i).2.le, max_eq_right (hu_lt_L i).1.le]
  have hcl_cont : Continuous (fun t : ℝ ↦ max (-L) (min t L)) :=
    continuous_const.max (continuous_id.min continuous_const)
  have hleb : ∀ i : Fin (m + 1),
      Tendsto (fun r ↦ ⨍ y in Metric.closedBall (x i) r, ‖uL y - u (x i)‖) (𝓝[>] 0) (𝓝 0) :=
    fun i ↦ by
      rw [← huL_eq i]
      exact tendsto_average_norm_sub_of_norm_le isOpen_Ioo (mem_approxContSet.mp (hp_mem i)).1
        huL_loc huL_bdd (isApproxContinuousAt_iff.mpr
          (hcl_cont.continuousAt.comp_hasApproxTendstoAt
            (isApproxContinuousAt_iff.mp (mem_approxContSet.mp (hp_mem i)).2)))
  have hstep := TauCeti.Real.ofReal_sum_abs_sub_le_totalVariationOn
    (Ω := ⟨Set.Ioo a b, isOpen_Ioo⟩) huL_loc hx hIcc_sub hleb
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _)] at hstep
  simp only [x, Fin.val_succ, Fin.val_castSucc] at hstep
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ ENNReal.ofReal |u (p (i + 1)) - u (p i)|) m] at hstep
  simp_rw [← Real.dist_eq, ← edist_dist] at hstep
  exact hstep.trans (TauCeti.totalVariationOn_max_min_const_le
    (Ω := ⟨Set.Ioo a b, isOpen_Ioo⟩) hu (-L) L)

private lemma eVariationOn_le_of_mapClusterPt_within {f g : ℝ → ℝ} {s t : Set ℝ}
    (hg : ∀ x ∈ t, MapClusterPt (g x) (𝓝[s] x) f) :
    eVariationOn g t ≤ eVariationOn f s := by
  rw [eVariationOn.eVariationOn_eq_strictMonoOn]
  refine iSup_le fun ⟨n, u, u_mono, u_mem⟩ ↦ le_of_forall_lt fun c hc ↦ ?_
  have hcont : Continuous (fun v : ℕ → ℝ ↦ ∑ i ∈ Finset.range n, edist (v (i + 1)) (v i)) := by
    fun_prop
  have hopen_val : ∀ᶠ b : ℕ → ℝ in 𝓝 (fun i ↦ g (u i)),
      c < ∑ i ∈ Finset.range n, edist (b (i + 1)) (b i) :=
    (tendsto_order.1 (hcont.continuousAt (x := fun i ↦ g (u i))).tendsto).1 c hc
  rw [nhds_pi] at hopen_val
  obtain ⟨I, _, V, V_mem, hV⟩ := mem_pi.1 hopen_val
  have hopen_ord : ∀ᶠ b : ℕ → ℝ in 𝓝 u,
      ∀ p ∈ ((Finset.Iic n) ×ˢ (Finset.Iic n)).filter (fun p ↦ p.1 < p.2), b p.1 < b p.2 := by
    rw [Filter.eventually_all_finset]
    intro p hp
    exact IsOpen.mem_nhds (isOpen_lt (by fun_prop) (by fun_prop)) (by grind [StrictMonoOn])
  rw [nhds_pi] at hopen_ord
  obtain ⟨J, _, U, U_mem, hU⟩ := mem_pi.1 hopen_ord
  have hex : ∀ i ∈ Set.Iic n, ∃ x, (f x ∈ V i ∧ x ∈ U i) ∧ x ∈ s := fun i hi ↦
    ((((mapClusterPt_iff_frequently.1 (hg (u i) (u_mem i hi)) (V i) (V_mem i))).and_eventually
      (mem_nhdsWithin_of_mem_nhds (U_mem i))).and_eventually self_mem_nhdsWithin).exists
  choose! v hv hvs using hex
  have hc_lt : c < ∑ i ∈ Finset.range n, edist (f (v (i + 1))) (f (v i)) := by
    let f' : ℕ → ℝ := fun i ↦ if i ∈ Set.Iic n then f (v i) else g (u i)
    have hsum_eq : (∑ i ∈ Finset.range n, edist (f (v (i + 1))) (f (v i))) =
        ∑ i ∈ Finset.range n, edist (f' (i + 1)) (f' i) :=
      Finset.sum_congr rfl fun i hi ↦ by grind
    rw [hsum_eq]
    refine hV fun i _ ↦ ?_
    have hg_mem : g (u i) ∈ V i := mem_of_mem_nhds (V_mem i)
    grind
  refine hc_lt.trans_le ?_
  have hv_mono : StrictMonoOn v (Set.Iic n) := by
    let w : ℕ → ℝ := fun i ↦ if i ∈ Set.Iic n then v i else u i
    have hwJ : w ∈ J.pi U := by
      have huU : ∀ i, u i ∈ U i := fun i ↦ mem_of_mem_nhds (U_mem i)
      grind
    have hw_ord := hU hwJ
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Iic, and_imp,
      Prod.forall] at hw_ord
    grind [StrictMonoOn]
  exact eVariationOn.sum_le_of_monotoneOn_Iic hv_mono.monotoneOn hvs

private noncomputable def extBV (v : ℝ → ℝ) (s : Set ℝ) (a b x : ℝ) : ℝ :=
  by classical exact
    if x ∈ s then v x
    else if x < b then limUnder (𝓝[s ∩ Set.Ioi (max x a)] (max x a)) v
    else limUnder (𝓝[s ∩ Set.Iio b] b) v

private lemma extBV_of_mem {v : ℝ → ℝ} {s : Set ℝ} {a b x : ℝ} (hx : x ∈ s) :
    extBV v s a b x = v x := by classical simp [extBV, hx]

private lemma extBV_clamp_eq {v : ℝ → ℝ} {s : Set ℝ} {a b : ℝ}
    (hab : a < b) (hs_sub : s ⊆ Set.Ioo a b) (x : ℝ) :
    extBV v s a b (min (max x a) b) = extBV v s a b x := by
  classical
  rcases le_or_gt x a with hxa | hax
  · have hcl : min (max x a) b = a := by rw [max_eq_right hxa, min_eq_left hab.le]
    have hx_not : x ∉ s := fun h ↦ hxa.not_gt (hs_sub h).1
    have ha_not : a ∉ s := fun h ↦ (hs_sub h).1.ne rfl
    rw [hcl]; simp [extBV, hx_not, ha_not, hxa.trans_lt hab, hab, max_eq_right hxa]
  · rcases lt_or_ge x b with hxb | hbx
    · rw [max_eq_left hax.le, min_eq_left hxb.le]
    · have hcl : min (max x a) b = b := by
        rw [max_eq_left (hab.trans_le hbx).le, min_eq_right hbx]
      have hx_not : x ∉ s := fun h ↦ hbx.not_gt (hs_sub h).2
      have hb_not : b ∉ s := fun h ↦ (hs_sub h).2.ne rfl
      rw [hcl]; simp [extBV, hx_not, hb_not, hbx.not_gt]

private lemma eVariationOn_extBV_univ_le {v : ℝ → ℝ} {s : Set ℝ} {a b : ℝ}
    (hab : a < b) (hs_sub : s ⊆ Set.Ioo a b)
    (hs_dense : ∀ c d, a ≤ c → c < d → d ≤ b → (s ∩ Set.Ioo c d).Nonempty)
    (hv : BoundedVariationOn v s) :
    eVariationOn (extBV v s a b) Set.univ ≤ eVariationOn v s := by
  let F := extBV v s a b
  let φ : ℝ → ℝ := fun x ↦ min (max x a) b
  have hcomp : F ∘ φ = F := funext (extBV_clamp_eq hab hs_sub)
  have hφ_mono : Monotone φ := fun x y hxy ↦ min_le_min_right b (max_le_max_right a hxy)
  have hφ_maps : Set.MapsTo φ Set.univ (Set.Icc a b) := fun x _ ↦
    ⟨le_min (le_max_right x a) hab.le, min_le_right _ _⟩
  have huniv_le : eVariationOn F Set.univ ≤ eVariationOn F (Set.Icc a b) := by
    calc
      eVariationOn F Set.univ = eVariationOn (F ∘ φ) Set.univ := by rw [hcomp]
      _ ≤ eVariationOn F (Set.Icc a b) :=
        eVariationOn.comp_le_of_monotoneOn F φ (hφ_mono.monotoneOn _) hφ_maps
  refine huniv_le.trans (eVariationOn_le_of_mapClusterPt_within fun x hx ↦ ?_)
  classical
  by_cases hxs : x ∈ s
  · dsimp only [F]
    rw [extBV_of_mem hxs]
    exact ClusterPt.mono (ClusterPt.of_le_nhds (pure_le_nhds (v x)))
      (by simpa using Filter.map_mono (pure_le_nhdsWithin hxs))
  · rcases hx.2.lt_or_eq with hxb | hxb_eq
    · have hne : NeBot (𝓝[s ∩ Set.Ioi x] x) := by
        rw [nhdsWithin_neBot]
        intro U hU
        obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
        obtain ⟨y, hys, hy_Ioo⟩ := hs_dense x (min (x + r) b) hx.1
          (lt_min (lt_add_of_pos_right x hr) hxb) (min_le_right _ _)
        refine ⟨y, hball ?_, hys, hy_Ioo.1⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hy_Ioo.1)]
        linarith [hy_Ioo.2, min_le_left (x + r) b]
      obtain ⟨L, hL⟩ := hv.exists_tendsto_right x
      have hFx : F x = L := by
        dsimp [F, extBV]; simp only [hxs, hxb, ↓reduceIte, max_eq_left hx.1]
        exact hL.limUnder_eq
      rw [hFx]; exact hL.mapClusterPt.mono (nhdsWithin_mono x inter_subset_left)
    · rw [hxb_eq] at hxs ⊢
      have hne : NeBot (𝓝[s ∩ Set.Iio b] b) := by
        rw [nhdsWithin_neBot]
        intro U hU
        obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
        obtain ⟨y, hys, hy_Ioo⟩ := hs_dense (max (b - r) a) b (le_max_right _ _)
          (max_lt (sub_lt_self b hr) hab) le_rfl
        refine ⟨y, hball ?_, hys, hy_Ioo.2⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hy_Ioo.2)]
        linarith [hy_Ioo.1, le_max_left (b - r) a]
      obtain ⟨L, hL⟩ := hv.exists_tendsto_left b
      have hFb : F b = L := by
        dsimp [F, extBV]; simp only [hxs, lt_irrefl b, ↓reduceIte]
        exact hL.limUnder_eq
      rw [hFb]; exact hL.mapClusterPt.mono (nhdsWithin_mono b inter_subset_left)

private lemma totalVariationOn_Ioo_empty_of_le {a b : ℝ} (hba : b ≤ a) (u : ℝ → ℝ) :
    TauCeti.totalVariationOn volume ⟨Set.Ioo a b, isOpen_Ioo⟩ u = 0 := by
  have hae : u =ᵐ[volume.restrict (⟨Set.Ioo a b, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ)] 0 := by
    change u =ᵐ[volume.restrict (Set.Ioo a b)] 0
    simp [EventuallyEq, Set.Ioo_eq_empty_of_le hba]
  rw [TauCeti.totalVariationOn_congr_ae hae, TauCeti.totalVariationOn_zero]

private lemma totalVariationOn_Ioo_le_eEssVariationOn (a b : ℝ) (u : ℝ → ℝ) :
    TauCeti.totalVariationOn volume ⟨Set.Ioo a b, isOpen_Ioo⟩ u ≤
      eEssVariationOn u (Set.Ioo a b) := by
  rcases le_or_gt b a with hba | hab
  · rw [totalVariationOn_Ioo_empty_of_le hba]; exact zero_le
  · rw [eEssVariationOn_def]
    refine le_iInf₂ fun h hh ↦ ?_
    by_cases hbv : BoundedVariationOn h (Set.Ioo a b)
    · let F := extBV h (Set.Ioo a b) a b
      have hdense : ∀ c d, a ≤ c → c < d → d ≤ b →
          (Set.Ioo a b ∩ Set.Ioo c d).Nonempty := fun c d hac hcd hdb ↦ by
        refine ⟨(c + d) / 2, ⟨?_, ?_⟩, ⟨by linarith, by linarith⟩⟩ <;> linarith
      have hF_bv : BoundedVariationOn F Set.univ :=
        ne_top_of_le_ne_top hbv (eVariationOn_extBV_univ_le hab Subset.rfl hdense hbv)
      have hF_eqOn : Set.EqOn F h (Set.Ioo a b) := fun x hx ↦ extBV_of_mem hx
      have hF_h : h =ᵐ[volume.restrict (Set.Ioo a b)] F := by
        filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with _ hx using (hF_eqOn hx).symm
      calc
        TauCeti.totalVariationOn volume ⟨Set.Ioo a b, isOpen_Ioo⟩ u
            = TauCeti.totalVariationOn volume ⟨Set.Ioo a b, isOpen_Ioo⟩ F :=
              TauCeti.totalVariationOn_congr_ae (hh.symm.trans hF_h)
        _ ≤ hF_bv.vectorMeasure.variation (Set.Ioo a b) :=
              hF_bv.totalVariationOn_le_variation_vectorMeasure ⟨Set.Ioo a b, isOpen_Ioo⟩
        _ ≤ eVariationOn F (Set.Ioo a b) := hF_bv.variation_vectorMeasure_Ioo_le
        _ = eVariationOn h (Set.Ioo a b) := eVariationOn.congr hF_eqOn
    · rw [BoundedVariationOn, not_not] at hbv; rw [hbv]; exact le_top

private lemma exists_rightContinuous_rep_of_boundedVariationOn_approxContSet {a b : ℝ} {u : ℝ → ℝ}
    (hab : a < b) (hu : LocallyIntegrableOn u (Set.Ioo a b) volume)
    (hbv : BoundedVariationOn u (approxContSet u (Set.Ioo a b))) :
    ∃ g : ℝ → ℝ, g =ᵐ[volume.restrict (Set.Ioo a b)] u ∧
      (∀ x ∈ Set.Ioo a b, ContinuousWithinAt g (Set.Ici x) x) ∧
      eVariationOn g (Set.Ioo a b) =
        TauCeti.totalVariationOn volume ⟨Set.Ioo a b, isOpen_Ioo⟩ u ∧
      eVariationOn g (Set.Ioo a b) ≤ eVariationOn u (approxContSet u (Set.Ioo a b)) := by
  let s := approxContSet u (Set.Ioo a b)
  have hnull : volume (Set.Ioo a b \ s) = 0 :=
    hu.aestronglyMeasurable.aemeasurable.measure_diff_approxContSet_of_isOpen isOpen_Ioo
  have hs_dense : ∀ c d, a ≤ c → c < d → d ≤ b → (s ∩ Set.Ioo c d).Nonempty :=
    fun c d hac hcd hdb ↦ by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hsub : Set.Ioo c d ⊆ Set.Ioo a b \ s := fun z hz ↦
        ⟨⟨hac.trans_lt hz.1, hz.2.trans_le hdb⟩, fun hzs ↦ by
          have hmem : z ∈ s ∩ Set.Ioo c d := ⟨hzs, hz⟩; rw [hemp] at hmem; exact hmem⟩
      have hpos : 0 < volume (Set.Ioo c d) :=
        isOpen_Ioo.measure_pos volume ⟨(c + d) / 2, by linarith, by linarith⟩
      exact hpos.ne' (measure_mono_null hsub hnull)
  let F := extBV u s a b
  have hF_le : eVariationOn F Set.univ ≤ eVariationOn u s :=
    eVariationOn_extBV_univ_le hab (approxContSet_subset u (Set.Ioo a b)) hs_dense hbv
  have hF_bv : BoundedVariationOn F Set.univ := ne_top_of_le_ne_top hbv hF_le
  have hF_ae : F =ᵐ[volume.restrict (Set.Ioo a b)] u := by
    have hae_s : ∀ᵐ x ∂volume.restrict (Set.Ioo a b), x ∈ s := by
      rw [ae_restrict_iff' isOpen_Ioo.measurableSet, ae_iff]
      have hsub_s : {x : ℝ | ¬ (x ∈ Set.Ioo a b → x ∈ s)} ⊆ Set.Ioo a b \ s := by
        intro x hx; push Not at hx; exact hx
      exact measure_mono_null hsub_s hnull
    filter_upwards [hae_s] with _ hx using extBV_of_mem hx
  have hright_ae : F.rightLim =ᵐ[volume] F := by
    have hcont : ∀ᵐ x ∂volume, ContinuousAt F x := by
      rw [ae_iff]; exact hF_bv.countable_not_continuousAt.measure_zero volume
    filter_upwards [hcont] with _ hx using hx.continuousWithinAt.rightLim_eq
  have hg_ae : F.rightLim =ᵐ[volume.restrict (Set.Ioo a b)] u :=
    EventuallyEq.trans (ae_restrict_of_ae hright_ae) hF_ae
  refine ⟨F.rightLim, hg_ae, fun x _ ↦ hF_bv.continuousWithinAt_rightLim, ?_, ?_⟩
  · symm
    calc
      TauCeti.totalVariationOn volume ⟨Set.Ioo a b, isOpen_Ioo⟩ u
          = TauCeti.totalVariationOn volume ⟨Set.Ioo a b, isOpen_Ioo⟩ F :=
            TauCeti.totalVariationOn_congr_ae hF_ae.symm
      _ = eVariationOn F.rightLim (Set.Ioo a b) :=
            hF_bv.totalVariationOn_Ioo_eq_eVariationOn_rightLim a b
  · exact (eVariationOn.eVariationOn_rightLim_le isOpen_Ioo).trans
      ((eVariationOn.mono F (Set.subset_univ _)).trans hF_le)

end OpenIntervalEquivalenceHelpers

namespace TauCeti

/-- **Ambrosio–Fusco–Pallara equivalence on open intervals** (essential variation form): for every
`a b : ℝ` (including `b ≤ a`) and every locally integrable function `u` on `Set.Ioo a b`, the
distributional total variation `TauCeti.totalVariationOn volume ⟨Set.Ioo a b, isOpen_Ioo⟩ u` equals
the extended essential variation `eEssVariationOn u (Set.Ioo a b)`. -/
theorem totalVariationOn_Ioo_eq_eEssVariationOn {a b : ℝ} {u : ℝ → ℝ}
    (hu : LocallyIntegrableOn u (Set.Ioo a b) volume) :
    totalVariationOn volume ⟨Set.Ioo a b, isOpen_Ioo⟩ u = eEssVariationOn u (Set.Ioo a b) := by
  refine le_antisymm (totalVariationOn_Ioo_le_eEssVariationOn a b u) ?_
  rcases le_or_gt b a with hba | hab
  · simp [Set.Ioo_eq_empty_of_le hba]
  · by_cases hbv : BoundedVariationOn u (approxContSet u (Set.Ioo a b))
    · obtain ⟨g, hg_ae, -, -, hg_le⟩ :=
        exists_rightContinuous_rep_of_boundedVariationOn_approxContSet hab hu hbv
      exact (eEssVariationOn_le_of_ae_eq hg_ae).trans
        (hg_le.trans (eVariationOn_approxContSet_Ioo_le_totalVariationOn hu))
    · rw [BoundedVariationOn, not_not] at hbv
      have htop : totalVariationOn volume ⟨Set.Ioo a b, isOpen_Ioo⟩ u = ⊤ :=
        top_unique (hbv ▸ eVariationOn_approxContSet_Ioo_le_totalVariationOn hu)
      exact htop.symm ▸ le_top

/-- **Ambrosio–Fusco–Pallara equivalence on open intervals** (approximate-continuity form): for
every `a b : ℝ` (including `b ≤ a`) and every locally integrable function `u` on `Set.Ioo a b`,
the distributional total variation `TauCeti.totalVariationOn volume ⟨Set.Ioo a b, isOpen_Ioo⟩ u`
equals the pointwise variation `eVariationOn u (approxContSet u (Set.Ioo a b))` along the
approximate-continuity set. -/
theorem totalVariationOn_Ioo_eq_eVariationOn_approxContSet {a b : ℝ} {u : ℝ → ℝ}
    (hu : LocallyIntegrableOn u (Set.Ioo a b) volume) :
    totalVariationOn volume ⟨Set.Ioo a b, isOpen_Ioo⟩ u =
      eVariationOn u (approxContSet u (Set.Ioo a b)) := by
  refine le_antisymm ?_ (eVariationOn_approxContSet_Ioo_le_totalVariationOn hu)
  rcases le_or_gt b a with hba | hab
  · rw [totalVariationOn_Ioo_empty_of_le hba]; exact zero_le
  · by_cases hbv : BoundedVariationOn u (approxContSet u (Set.Ioo a b))
    · obtain ⟨g, -, -, hg_eq, hg_le⟩ :=
        exists_rightContinuous_rep_of_boundedVariationOn_approxContSet hab hu hbv
      exact hg_eq ▸ hg_le
    · rw [BoundedVariationOn, not_not] at hbv; rw [hbv]; exact le_top

/-- **Existence of right-continuous optimal representatives on open intervals**: if `a < b`, `u` is
locally integrable on `(a, b)`, and `TauCeti.totalVariationOn volume ⟨Set.Ioo a b, isOpen_Ioo⟩ u`
is finite, then there exists `g : ℝ → ℝ` agreeing with `u` almost everywhere on `(a, b)`,
right-continuous at every `x ∈ (a, b)`, and attaining
`eVariationOn g (Set.Ioo a b) = TauCeti.totalVariationOn volume ⟨Set.Ioo a b, isOpen_Ioo⟩ u`. -/
theorem exists_ae_eq_rightContinuous_eVariationOn_Ioo {a b : ℝ} {u : ℝ → ℝ}
    (hab : a < b) (hu : LocallyIntegrableOn u (Set.Ioo a b) volume)
    (hfin : totalVariationOn volume ⟨Set.Ioo a b, isOpen_Ioo⟩ u < ⊤) :
    ∃ g : ℝ → ℝ, g =ᵐ[volume.restrict (Set.Ioo a b)] u ∧
      (∀ x ∈ Set.Ioo a b, ContinuousWithinAt g (Set.Ici x) x) ∧
      eVariationOn g (Set.Ioo a b) = totalVariationOn volume ⟨Set.Ioo a b, isOpen_Ioo⟩ u := by
  have hbv : BoundedVariationOn u (approxContSet u (Set.Ioo a b)) :=
    ((eVariationOn_approxContSet_Ioo_le_totalVariationOn hu).trans_lt hfin).ne
  obtain ⟨g, hg_ae, hg_rc, hg_eq, -⟩ :=
    exists_rightContinuous_rep_of_boundedVariationOn_approxContSet hab hu hbv
  exact ⟨g, hg_ae, hg_rc, hg_eq⟩

/-- **Essential-variation characterization of `TauCeti.MemBV` on open intervals**: for every
`a b : ℝ` and `u : ℝ → ℝ`, `u` belongs to `TauCeti.MemBV volume ⟨Set.Ioo a b, isOpen_Ioo⟩` if and
only if `u` is integrable on `Set.Ioo a b` and `eEssVariationOn u (Set.Ioo a b) < ⊤`. -/
theorem memBV_Ioo_iff_eEssVariationOn {a b : ℝ} {u : ℝ → ℝ} :
    MemBV volume ⟨Set.Ioo a b, isOpen_Ioo⟩ u ↔
      IntegrableOn u (Set.Ioo a b) volume ∧ eEssVariationOn u (Set.Ioo a b) < ⊤ := by
  rw [memBV_iff]
  exact ⟨fun ⟨hint, hvar⟩ ↦ ⟨hint,
      totalVariationOn_Ioo_eq_eEssVariationOn hint.locallyIntegrableOn ▸ hvar⟩,
    fun ⟨hint, hess⟩ ↦ ⟨hint,
      (totalVariationOn_Ioo_eq_eEssVariationOn hint.locallyIntegrableOn).symm ▸ hess⟩⟩

/-- **Approximate-continuity characterization of `TauCeti.MemBV` on open intervals**: for every
`a b : ℝ` and `u : ℝ → ℝ`, `u` belongs to `TauCeti.MemBV volume ⟨Set.Ioo a b, isOpen_Ioo⟩` if and
only if `u` is integrable on `Set.Ioo a b` and has bounded pointwise variation along
`approxContSet u (Set.Ioo a b)`. -/
theorem memBV_Ioo_iff_boundedVariationOn_approxContSet {a b : ℝ} {u : ℝ → ℝ} :
    MemBV volume ⟨Set.Ioo a b, isOpen_Ioo⟩ u ↔
      IntegrableOn u (Set.Ioo a b) volume ∧
        BoundedVariationOn u (approxContSet u (Set.Ioo a b)) := by
  rw [memBV_iff, BoundedVariationOn, ← lt_top_iff_ne_top]
  exact ⟨fun ⟨hint, hvar⟩ ↦ ⟨hint,
      totalVariationOn_Ioo_eq_eVariationOn_approxContSet hint.locallyIntegrableOn ▸ hvar⟩,
    fun ⟨hint, hac⟩ ↦ ⟨hint,
      (totalVariationOn_Ioo_eq_eVariationOn_approxContSet hint.locallyIntegrableOn).symm ▸ hac⟩⟩

/-- Non-vacuity and separation witness on `(0, 1)`: the Dirichlet rational-indicator function
belongs to `TauCeti.MemBV volume ⟨Set.Ioo 0 1, isOpen_Ioo⟩` despite having infinite pointwise
variation on `(0, 1)`. -/
theorem memBV_Ioo_ratIndicator :
    MemBV volume ⟨Set.Ioo 0 1, isOpen_Ioo⟩ ratIndicator ∧
      ¬ BoundedVariationOn ratIndicator (Set.Ioo 0 1) := by
  refine ⟨memBV_Ioo_iff_eEssVariationOn.mpr ⟨?_, ?_⟩, not_boundedVariationOn_ratIndicator_Ioo⟩
  · have hnull : volume (Set.range ((↑) : ℚ → ℝ)) = 0 :=
      (Set.countable_range ((↑) : ℚ → ℝ)).measure_zero volume
    have hae : (0 : ℝ → ℝ) =ᵐ[volume] ratIndicator := by
      filter_upwards [compl_mem_ae_iff.mpr hnull] with _ hx
      exact (ratIndicator_of_notMem_range hx).symm
    exact integrableOn_zero.congr_fun_ae (ae_restrict_of_ae hae)
  · simp

end TauCeti

/-- For every `a b : ℝ` and locally integrable `u` on `Set.Ioo a b`, extended essential variation
on `Set.Ioo a b` equals pointwise variation along `approxContSet u (Set.Ioo a b)`. -/
theorem eEssVariationOn_Ioo_eq_eVariationOn_approxContSet {a b : ℝ} {u : ℝ → ℝ}
    (hu : LocallyIntegrableOn u (Set.Ioo a b) volume) :
    eEssVariationOn u (Set.Ioo a b) = eVariationOn u (approxContSet u (Set.Ioo a b)) :=
  (TauCeti.totalVariationOn_Ioo_eq_eEssVariationOn hu).symm.trans
    (TauCeti.totalVariationOn_Ioo_eq_eVariationOn_approxContSet hu)

end
