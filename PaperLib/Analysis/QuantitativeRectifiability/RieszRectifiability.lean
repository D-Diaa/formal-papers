module

public import PaperLib.Analysis.QuantitativeRectifiability.RieszCoronaPacking

/-!
# Uniform Rectifiability from Codimension-One Vector Riesz Bounds

This module completes the proof of the David–Semmes codimension-one Riesz converse theorem
(`MeasureTheory.davidSemmes_ur_of_riesz_proof`):

1. `exists_unitBall_lipschitz_cover_of_rieszBound`: combines the uniform Corona packing theorem
   (`PaperLib.Analysis.QuantitativeRectifiability.sum_measure_finCubesBelow_le`) with finite-depth
   Corona-to-BPLI gluing (`exists_lipschitz_cover_of_layeredCorona`) to construct a single Lipschitz
   map covering a uniform fraction of `E ∩ B(0, 1)` whenever `0 ∈ E` and `ediam E ≥ 2`.
2. `isADRegularSetWith_rescale` and `rieszBound_rescale`: prove exact translation-dilation
   invariance of `(n, C)`-Ahlfors–David regularity and the off-set vector Riesz gradient
   square-function bound with constant `C_Riesz`.
3. `davidSemmes_ur_of_riesz_proof`: rescales every ball `B(x, r)` (`x ∈ E`, `0 < r ≤ ediam E`)
   by `a = r / 2`, applies the unit-ball BPLI theorem, and pulls back the Lipschitz parametrization.
-/

public section

open Set Filter Metric MeasureTheory Measure TopologicalSpace
open PaperLib.Analysis.QuantitativeRectifiability
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace MeasureTheory

section RieszRectifiability

private lemma finset_sum_iSup_le_of_monotone {ι : Type*} (s : Finset ι)
    (f : ι → ℕ → ℝ≥0∞) (hf : ∀ i ∈ s, Monotone (f i)) :
    ∑ i ∈ s, ⨆ N : ℕ, f i N ≤ ⨆ N : ℕ, ∑ i ∈ s, f i N := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 : (⨆ N, f a N) + ∑ i ∈ s, ⨆ N, f i N ≤ (⨆ N, f a N) + ⨆ N, ∑ i ∈ s, f i N :=
      add_le_add_right (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) _
    refine h1.trans ?_
    rw [ENNReal.iSup_add]
    refine iSup_le fun N₁ ↦ ?_
    rw [ENNReal.add_iSup]
    refine iSup_le fun N₂ ↦ ?_
    refine le_iSup_of_le (max N₁ N₂) ?_
    rw [Finset.sum_insert ha]
    exact add_le_add (hf a (Finset.mem_insert_self _ _) (le_max_left N₁ N₂))
      (Finset.sum_le_sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi) (le_max_right N₁ N₂))

private lemma ennreal_le_of_mul_le_mul_left {c a b : ℝ≥0∞}
    (hc0 : c ≠ 0) (hctop : c ≠ ⊤) (h : c * a ≤ c * b) : a ≤ b := by
  calc a = c⁻¹ * (c * a) := by rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hctop, one_mul]
    _ ≤ c⁻¹ * (c * b) := by gcongr
    _ = b := by rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hctop, one_mul]

/-- Unit-ball BPLI covering bound from the off-set vector Riesz square-function bound:
for normalized `(n, C)`-ADR sets with `0 ∈ E` and `ediam E ≥ 2`, there exist universal constants
`θ > 0` and `M > 0` and an `M`-Lipschitz map `g : ℝ^n → ℝ^{n+1}` with
`μH[n] (E ∩ B(0, 1) ∩ g(B(0, 1))) ≥ θ`. -/
theorem exists_unitBall_lipschitz_cover_of_rieszBound {n : ℕ} (hn : 1 ≤ n)
    {C C_Riesz : ℝ} (hC : 0 < C) (hC_Riesz : 0 < C_Riesz) :
    ∃ (θ : ℝ) (M : ℝ≥0), 0 < θ ∧ 0 < (M : ℝ) ∧
      ∀ ⦃E : Set (EuclideanSpace ℝ (Fin (n + 1)))⦄, IsADRegularSetWith n C E →
        (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ E →
        ENNReal.ofReal 2 ≤ Metric.ediam E →
        (∀ ⦃f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ⦄, MemLp f 2 (μH[n].restrict E) →
          ∫⁻ x in Eᶜ,
              ENNReal.ofReal (Metric.infDist x E *
                ‖fderiv ℝ (vectorRieszLayerPotential n E f) x‖ ^ 2) ∂volume ≤
            ENNReal.ofReal C_Riesz * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[n]) →
        ∃ g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)),
          LipschitzWith M g ∧
          ENNReal.ofReal θ ≤ μH[n] (E ∩ Metric.ball 0 1 ∩ g '' Metric.ball 0 1) := by
  obtain ⟨P⟩ := exists_coronaParams hn hC
  let C_pack : ℝ := coronaPackConst P C_Riesz
  have hC_pack_pos : 0 < C_pack := coronaPackConst_pos P hC hC_Riesz
  let μ_low : ℝ := C⁻¹ * ((1 / 3 : ℝ) * tenScale P.kInit) ^ n
  have hμ_low_pos : 0 < μ_low := by have := tenScale_pos P.kInit; positivity
  let K_depth : ℕ := Nat.ceil (2 * C_pack / μ_low) + 1
  have hK_pos : 0 < K_depth := Nat.succ_pos _
  let N_branch : ℕ := (21 ^ (n + 1)) ^ (P.KEsc + 1)
  let M_real : ℝ := coronaLipConst n N_branch K_depth
  have hM_pos : 0 < M_real := coronaLipConst_pos n N_branch K_depth
  refine ⟨μ_low / 2, Real.toNNReal M_real, half_pos hμ_low_pos,
    by rwa [Real.coe_toNNReal M_real hM_pos.le], ?_⟩
  intro E hE h0E hdiam hRiesz
  set K : Set (EuclideanSpace ℝ (Fin (n + 1))) := E ∩ Metric.closedBall 0 4
  have hKcl : IsClosed K := hE.isClosed.inter Metric.isClosed_closedBall
  have hKcomp : IsCompact K :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 4).of_isClosed_subset hKcl
      inter_subset_right
  have h0K : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ K :=
    ⟨h0E, Metric.mem_closedBall_self (by norm_num)⟩
  have hKE : K ⊆ E := inter_subset_left
  let H : NetHierarchy K := buildNetHierarchy hKcomp ⟨0, h0K⟩
  obtain ⟨R₀, hR₀, hR₀_cut⟩ := exists_good_cutoff_radius hn hE h0E hdiam P.kInit
  -- Pick the root cube `q₀ ∈ H.net P.kInit` containing `0`
  have h0_ex : ∃ q₀ ∈ H.net P.kInit, (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ H.cube P.kInit q₀ := by
    have h0U : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ ⋃ x ∈ H.net P.kInit, H.cube P.kInit x := by
      rw [H.biUnion_cube_eq hKcl P.kInit]; exact h0K
    rw [mem_iUnion₂] at h0U
    obtain ⟨q₀, hq₀, h0_in⟩ := h0U
    exact ⟨q₀, hq₀, h0_in⟩
  obtain ⟨q₀, hq₀, h0_in⟩ := h0_ex
  have hq₀_norm : ‖q₀‖ ≤ (10 / 9 : ℝ) * tenScale P.kInit := by
    have hd := Metric.mem_closedBall.mp (H.cube_subset_closedBall P.kInit q₀ h0_in)
    simpa only [dist_zero_left] using hd
  have hq₀_le3 : ‖q₀‖ ≤ 3 := by linarith [P.hk_init_20, tenScale_pos P.kInit]
  have hq₀_sub : H.cube P.kInit q₀ ⊆ E ∩ Metric.ball 0 1 := by
    intro z hz
    refine ⟨(H.cube_subset_K hKcl P.kInit q₀ hz).1, Metric.mem_ball.mpr ?_⟩
    have hd1 : dist z q₀ ≤ (10 / 9 : ℝ) * tenScale P.kInit :=
      Metric.mem_closedBall.mp (H.cube_subset_closedBall P.kInit q₀ hz)
    have hd2 :
        dist q₀ (0 : EuclideanSpace ℝ (Fin (n + 1))) ≤ (10 / 9 : ℝ) * tenScale P.kInit := by
      simpa only [dist_zero_right] using hq₀_norm
    have htri := dist_triangle z q₀ 0
    linarith [P.hk_init_20, tenScale_pos P.kInit]
  have hq₀_meas : ENNReal.ofReal μ_low ≤ μH[n] (H.cube P.kInit q₀) :=
    (H.hausdorffMeasure_cube_bounds hE rfl hdiam P.kInit hq₀ hq₀_le3).1
  -- Apply finite-depth Corona-to-BPLI gluing to the restricted Corona layers `L_root`
  set L := P.coronaLayer hn hC_Riesz H hKE hE hdiam hRiesz R₀
  let L_root : ℕ → Set (ℕ × EuclideanSpace ℝ (Fin (n + 1))) :=
    fun j ↦ {p ∈ L j | H.cube p.1 p.2 ⊆ H.cube P.kInit q₀}
  have hroot := P.coronaLayer_root_isStep hn hC_Riesz H rfl hE hdiam hRiesz hR₀ hq₀ h0_in
  have hgluing := exists_lipschitz_cover_of_layeredCorona hn hKcl hKE P.hε₂_pos.le
    (by linarith [P.hε₂_eq, P.hε_slab_α, P.hε_slab_pos])
    (by linarith [P.hα_31100, P.hα_pos])
    N_branch K_depth (fun i : Fin (K_depth + 1) ↦ L_root i.1)
    (fun j _ p hp ↦ hroot.2 j p hp) K_depth le_rfl (P.kInit, q₀)
    (show (P.kInit, q₀) ∈ L_root (K_depth - K_depth) by rw [Nat.sub_self]; exact hroot.1)
  obtain ⟨g, hg_lip, _, hg_cov⟩ := hgluing
  set U_bot : Set (EuclideanSpace ℝ (Fin (n + 1))) := ⋃ p ∈ L_root K_depth, H.cube p.1 p.2
  -- Show `μH[n] U_bot ≤ ENNReal.ofReal (μ_low / 2)` from uniform Corona packing
  have hsp := P.coronaLayer_spec hn hC_Riesz H rfl hE hdiam hRiesz hR₀
  let A : ℕ → Set (EuclideanSpace ℝ (Fin (n + 1))) := fun j ↦ ⋃ p ∈ L j, H.cube p.1 p.2
  have hA_anti : ∀ j : ℕ, A (j + 1) ⊆ A j := by
    intro j z hz
    rw [mem_iUnion₂] at hz
    obtain ⟨c, hcL, hzc⟩ := hz
    have hcL' : c ∈ ⋃ p ∈ L j, P.stepChildren hn hC_Riesz H hKE hE hdiam hRiesz R₀ p := hcL
    rw [mem_iUnion₂] at hcL'
    obtain ⟨p, hpL, hc_ch⟩ := hcL'
    have hp_sp := (hsp j).1 p hpL
    have hcs := (P.stepChildren_spec hn hC_Riesz H hKcl hKE hE hdiam hRiesz R₀
      (by omega) hp_sp.2.1).1 c hc_ch
    exact mem_biUnion hpL (hcs.2.2.1 hzc)
  have hA_le : ∀ j : ℕ, j ≤ K_depth → A K_depth ⊆ A j := by
    intro j hj
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hj
    rw [hd]
    clear hj hd
    induction d with
    | zero => exact Subset.rfl
    | succ k ih => exact (hA_anti (j + k)).trans ih
  let A_fin : ℕ → ℕ → Set (EuclideanSpace ℝ (Fin (n + 1))) := fun j N ↦
    ⋃ p ∈ P.activeFin hn hC_Riesz H hKE hE hdiam hRiesz R₀ N j, H.cube p.1 p.2
  have hA_fin_mono : ∀ j : ℕ, Monotone (A_fin j) := by
    intro j N₁ N₂ hle z hz
    rw [mem_iUnion₂] at hz
    obtain ⟨p, hp, hzp⟩ := hz
    have hpm := (P.mem_activeFin_iff hn hC_Riesz H rfl hE hdiam hRiesz hR₀ N₁ j p).mp hp
    exact mem_biUnion
      ((P.mem_activeFin_iff hn hC_Riesz H rfl hE hdiam hRiesz hR₀ N₂ j p).mpr
        ⟨lt_of_lt_of_le hpm.1 hle, hpm.2⟩) hzp
  have hA_eq_iUnion : ∀ j : ℕ, A j = ⋃ N : ℕ, A_fin j N := by
    intro j
    ext z
    simp only [A, A_fin, mem_iUnion]
    constructor
    · rintro ⟨p, hp, hzp⟩
      exact ⟨p.1 + 1, p,
        (P.mem_activeFin_iff hn hC_Riesz H rfl hE hdiam hRiesz hR₀ (p.1 + 1) j p).mpr
          ⟨Nat.lt_succ_self p.1, hp⟩, hzp⟩
    · rintro ⟨N, p, hp, hzp⟩
      exact ⟨p, ((P.mem_activeFin_iff hn hC_Riesz H rfl hE hdiam hRiesz hR₀ N j p).mp hp).2, hzp⟩
  have hsum_A_fin_le : ∀ N : ℕ,
      ∑ j ∈ Finset.range K_depth, μH[n] (A_fin j N) ≤ ENNReal.ofReal C_pack := by
    intro N
    have hterm : ∀ j ∈ Finset.range K_depth,
        μH[n] (A_fin j N) =
          ∑ p ∈ P.activeFin hn hC_Riesz H hKE hE hdiam hRiesz R₀ N j, μH[n] (H.cube p.1 p.2) := by
      intro j _
      have hpw : (↑(P.activeFin hn hC_Riesz H hKE hE hdiam hRiesz R₀ N j) :
          Set (ℕ × EuclideanSpace ℝ (Fin (n + 1)))).PairwiseDisjoint fun p ↦ H.cube p.1 p.2 :=
        fun p₁ h1 p₂ h2 hne ↦ (hsp j).2
          ((P.mem_activeFin_iff hn hC_Riesz H rfl hE hdiam hRiesz hR₀ N j p₁).mp h1).2
          ((P.mem_activeFin_iff hn hC_Riesz H rfl hE hdiam hRiesz hR₀ N j p₂).mp h2).2 hne
      exact measure_biUnion_finset hpw fun p _ ↦ H.measurableSet_cube p.1 p.2
    have hdisj : Set.PairwiseDisjoint (↑(Finset.range K_depth) : Set ℕ)
        (P.activeFin hn hC_Riesz H hKE hE hdiam hRiesz R₀ N) := by
      intro j₁ _ j₂ _ hne
      refine Finset.disjoint_left.mpr fun p h1 h2 ↦ ?_
      exact Set.disjoint_left.mp
        (P.coronaLayer_disjoint hn hC_Riesz H rfl hE hdiam hRiesz hR₀ hne)
        ((P.mem_activeFin_iff hn hC_Riesz H rfl hE hdiam hRiesz hR₀ N j₁ p).mp h1).2
        ((P.mem_activeFin_iff hn hC_Riesz H rfl hE hdiam hRiesz hR₀ N j₂ p).mp h2).2
    have hbi_sub : (Finset.range K_depth).biUnion
        (P.activeFin hn hC_Riesz H hKE hE hdiam hRiesz R₀ N) ⊆
        P.finCubesBelow hn hC_Riesz H hKE hE hdiam hRiesz R₀ N := by
      intro p hp
      obtain ⟨j, _, hpj⟩ := Finset.mem_biUnion.mp hp
      exact (Finset.mem_filter.mp hpj).1
    calc ∑ j ∈ Finset.range K_depth, μH[n] (A_fin j N)
        = ∑ j ∈ Finset.range K_depth,
            ∑ p ∈ P.activeFin hn hC_Riesz H hKE hE hdiam hRiesz R₀ N j, μH[n] (H.cube p.1 p.2) :=
          Finset.sum_congr rfl hterm
      _ = ∑ p ∈ (Finset.range K_depth).biUnion
            (P.activeFin hn hC_Riesz H hKE hE hdiam hRiesz R₀ N), μH[n] (H.cube p.1 p.2) :=
          (Finset.sum_biUnion hdisj).symm
      _ ≤ ∑ p ∈ P.finCubesBelow hn hC_Riesz H hKE hE hdiam hRiesz R₀ N, μH[n] (H.cube p.1 p.2) :=
          Finset.sum_le_sum_of_subset hbi_sub
      _ ≤ ENNReal.ofReal C_pack :=
          sum_measure_finCubesBelow_le P hn hC_Riesz H rfl hE h0E hdiam hRiesz hR₀ hR₀_cut N
  have hsum_A_le : ∑ j ∈ Finset.range K_depth, μH[n] (A j) ≤ ENNReal.ofReal C_pack := by
    have hmeas_eq : ∀ j ∈ Finset.range K_depth, μH[n] (A j) = ⨆ N : ℕ, μH[n] (A_fin j N) := by
      intro j _
      rw [hA_eq_iUnion j]
      exact (hA_fin_mono j).measure_iUnion
    rw [Finset.sum_congr rfl hmeas_eq]
    refine (finset_sum_iSup_le_of_monotone (Finset.range K_depth)
      (fun j N ↦ μH[n] (A_fin j N))
      (fun j _ N₁ N₂ hle ↦ measure_mono (hA_fin_mono j hle))).trans ?_
    exact iSup_le hsum_A_fin_le
  have hAK_le : μH[n] (A K_depth) ≤ ENNReal.ofReal (μ_low / 2) := by
    have hmul_le : (K_depth : ℝ≥0∞) * μH[n] (A K_depth) ≤
        (K_depth : ℝ≥0∞) * ENNReal.ofReal (μ_low / 2) := by
      calc (K_depth : ℝ≥0∞) * μH[n] (A K_depth)
          = ∑ _j ∈ Finset.range K_depth, μH[n] (A K_depth) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ j ∈ Finset.range K_depth, μH[n] (A j) :=
              Finset.sum_le_sum fun j hj ↦ measure_mono (hA_le j (Finset.mem_range.mp hj).le)
        _ ≤ ENNReal.ofReal C_pack := hsum_A_le
        _ ≤ ENNReal.ofReal ((K_depth : ℝ) * (μ_low / 2)) := by
              refine ENNReal.ofReal_le_ofReal ?_
              have hceil : 2 * C_pack / μ_low ≤ (K_depth : ℝ) := by
                have h1 : 2 * C_pack / μ_low ≤ (Nat.ceil (2 * C_pack / μ_low) : ℝ) :=
                  Nat.le_ceil _
                have h2 : (K_depth : ℝ) = (Nat.ceil (2 * C_pack / μ_low) : ℝ) + 1 := by
                  simp [K_depth]
                linarith
              have hmul_real : 2 * C_pack ≤ (K_depth : ℝ) * μ_low :=
                (div_le_iff₀ hμ_low_pos).mp hceil
              linarith
        _ = (K_depth : ℝ≥0∞) * ENNReal.ofReal (μ_low / 2) := by
              rw [ENNReal.ofReal_mul (Nat.cast_nonneg K_depth), ENNReal.ofReal_natCast]
    exact ennreal_le_of_mul_le_mul_left (Nat.cast_ne_zero.mpr hK_pos.ne')
      (ENNReal.natCast_ne_top K_depth) hmul_le
  have hU_bot_le : μH[n] U_bot ≤ ENNReal.ofReal (μ_low / 2) :=
    (measure_mono (iUnion₂_subset fun p hp ↦
      subset_biUnion_of_mem (u := fun q ↦ H.cube q.1 q.2) hp.1)).trans hAK_le
  -- Conclude `ENNReal.ofReal (μ_low / 2) ≤ μH[n] (E ∩ ball 0 1 ∩ g '' ball 0 1)`
  refine ⟨g, hg_lip, ?_⟩
  have hdiff_sub : H.cube P.kInit q₀ \ U_bot ⊆ E ∩ Metric.ball 0 1 ∩ g '' Metric.ball 0 1 := by
    intro z hz
    have hz1 : z ∈ E ∩ Metric.ball 0 1 := hq₀_sub hz.1
    have hsc_le : tenScale P.kInit ≤ 1 := by
      simpa [dyadicScale_zero] using dyadicScale_antitone (Nat.zero_le P.kInit)
    have hball_sub : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (tenScale P.kInit) ⊆
        Metric.ball 0 1 := Metric.ball_subset_ball hsc_le
    exact ⟨hz1, image_mono hball_sub (hg_cov hz)⟩
  have hdiff_meas : ENNReal.ofReal (μ_low / 2) ≤ μH[n] (H.cube P.kInit q₀ \ U_bot) := by
    have hcov_q₀ : H.cube P.kInit q₀ ⊆ (H.cube P.kInit q₀ \ U_bot) ∪ U_bot := fun z hz ↦
      by by_cases h : z ∈ U_bot <;> simp [hz, h]
    have hadd : ENNReal.ofReal (μ_low / 2) + ENNReal.ofReal (μ_low / 2) ≤
        μH[n] (H.cube P.kInit q₀ \ U_bot) + ENNReal.ofReal (μ_low / 2) := by
      calc ENNReal.ofReal (μ_low / 2) + ENNReal.ofReal (μ_low / 2)
          = ENNReal.ofReal μ_low := by
              rw [← ENNReal.ofReal_add (half_pos hμ_low_pos).le (half_pos hμ_low_pos).le,
                add_halves]
        _ ≤ μH[n] (H.cube P.kInit q₀) := hq₀_meas
        _ ≤ μH[n] ((H.cube P.kInit q₀ \ U_bot) ∪ U_bot) := measure_mono hcov_q₀
        _ ≤ μH[n] (H.cube P.kInit q₀ \ U_bot) + μH[n] U_bot := measure_union_le _ _
        _ ≤ μH[n] (H.cube P.kInit q₀ \ U_bot) + ENNReal.ofReal (μ_low / 2) :=
              add_le_add_right hU_bot_le _
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hadd
  exact hdiff_meas.trans (measure_mono hdiff_sub)

private lemma hausdorffMeasure_affine_image {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin (n + 1)))
    {a : ℝ} (ha : 0 < a) (S : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    μH[n] ((fun w ↦ x₀ + a • w) '' S) = ENNReal.ofReal (a ^ n) * μH[n] S := by
  have himg : (fun w ↦ x₀ + a • w) '' S =
      (IsometryEquiv.addLeft x₀) '' ((fun w ↦ a • w) '' S) := by
    ext y; simp [image_image]
  rw [himg, (IsometryEquiv.addLeft x₀).hausdorffMeasure_image]
  have hsm : μH[(n : ℝ)] ((fun w ↦ a • w) '' S) = (‖a‖₊ ^ (n : ℝ)) • μH[(n : ℝ)] S :=
    hausdorffMeasure_smul₀ (by positivity : (0 : ℝ) ≤ n) ha.ne' S
  rw [hsm, ENNReal.smul_def, smul_eq_mul, ENNReal.coe_rpow_of_nonneg _ (by positivity)]
  congr 1
  rw [show (‖a‖₊ : ℝ≥0∞) = ENNReal.ofReal a from Real.eNorm_eq_ofReal ha.le,
    ENNReal.rpow_natCast, ENNReal.ofReal_pow ha.le]

private lemma ediam_affine_image {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin (n + 1)))
    {a : ℝ} (ha : 0 < a) (S : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    Metric.ediam ((fun w ↦ x₀ + a • w) '' S) = ENNReal.ofReal a * Metric.ediam S := by
  have hed : ∀ u v : EuclideanSpace ℝ (Fin (n + 1)),
      edist (x₀ + a • u) (x₀ + a • v) = ENNReal.ofReal a * edist u v := fun u v ↦ by
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm,
      show (x₀ + a • u) - (x₀ + a • v) = a • (u - v) by rw [smul_sub]; abel,
      norm_smul, Real.norm_of_nonneg ha.le, ENNReal.ofReal_mul ha.le]
  refine le_antisymm ?_ ?_
  · refine Metric.ediam_le_iff.mpr ?_
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    rw [hed u v]
    exact mul_le_mul_right (Metric.edist_le_ediam_of_mem hu hv) _
  · have hle : Metric.ediam S ≤ ENNReal.ofReal a⁻¹ * Metric.ediam ((fun w ↦ x₀ + a • w) '' S) := by
      refine Metric.ediam_le_iff.mpr fun u hu v hv ↦ ?_
      have h1 : edist (x₀ + a • u) (x₀ + a • v) ≤ Metric.ediam ((fun w ↦ x₀ + a • w) '' S) :=
        Metric.edist_le_ediam_of_mem ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
      rw [hed u v] at h1
      have h2 := mul_le_mul_right h1 (ENNReal.ofReal a⁻¹)
      rwa [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr ha.le), inv_mul_cancel₀ ha.ne',
        ENNReal.ofReal_one, one_mul] at h2
    have h3 := mul_le_mul_right hle (ENNReal.ofReal a)
    rwa [← mul_assoc, ← ENNReal.ofReal_mul ha.le, mul_inv_cancel₀ ha.ne',
      ENNReal.ofReal_one, one_mul] at h3

/-- Translation-dilation invariance of `(n, C)`-Ahlfors–David regularity. -/
lemma isADRegularSetWith_rescale {n : ℕ} {C : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : IsADRegularSetWith n C E)
    {x₀ : EuclideanSpace ℝ (Fin (n + 1))} (hx₀ : x₀ ∈ E) {a : ℝ} (ha : 0 < a) :
    let E' := (fun y ↦ a⁻¹ • (y - x₀)) '' E
    IsADRegularSetWith n C E' ∧ (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ E' ∧
      Metric.ediam E = ENNReal.ofReal a * Metric.ediam E' := by
  intro E'
  let T : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) := fun w ↦ x₀ + a • w
  have hTE' : T '' E' = E := by
    ext y; simp only [T, E', mem_image]
    constructor
    · rintro ⟨w, ⟨z, hz, rfl⟩, rfl⟩
      simpa [smul_smul, mul_inv_cancel₀ ha.ne'] using hz
    · intro hy
      exact ⟨a⁻¹ • (y - x₀), ⟨y, hy, rfl⟩, by simp [smul_smul, mul_inv_cancel₀ ha.ne']⟩
  have hpre : T ⁻¹' E = E' := by
    ext w; simp only [T, E', mem_preimage, mem_image]
    constructor
    · intro hw; exact ⟨x₀ + a • w, hw, by simp [smul_smul, inv_mul_cancel₀ ha.ne']⟩
    · rintro ⟨y, hy, hwy⟩
      have : x₀ + a • w = y := by
        rw [← hwy, smul_smul, mul_inv_cancel₀ ha.ne', one_smul, add_sub_cancel]
      rwa [this]
  have h0E' : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ E' :=
    ⟨x₀, hx₀, by simp⟩
  have hdiam_eq : Metric.ediam E = ENNReal.ofReal a * Metric.ediam E' := by
    rw [← hTE', ediam_affine_image x₀ ha E']
  have hcl : IsClosed E' := by
    rw [← hpre]
    exact hE.isClosed.preimage (continuous_const.add (continuous_id.const_smul a))
  have hne0 : μH[n] E' ≠ 0 := by
    intro h0
    have hE0 := hausdorffMeasure_affine_image (n := n) x₀ ha E'
    rw [hTE', h0, mul_zero] at hE0
    exact hE.hausdorffMeasure_ne_zero hE0
  have hball_eq : ∀ (z : EuclideanSpace ℝ (Fin (n + 1))) (r' : ℝ),
      T '' (E' ∩ Metric.ball z r') = E ∩ Metric.ball (T z) (a * r') := by
    intro z r'
    ext y; simp only [T, mem_image, mem_inter_iff, Metric.mem_ball, dist_eq_norm]
    constructor
    · rintro ⟨w, ⟨hwE', hwB⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [← hTE']; exact ⟨w, hwE', rfl⟩
      · rw [show x₀ + a • w - (x₀ + a • z) = a • (w - z) by rw [smul_sub]; abel,
          norm_smul, Real.norm_of_nonneg ha.le]
        exact mul_lt_mul_of_pos_left hwB ha
    · rintro ⟨hyE, hyB⟩
      refine ⟨a⁻¹ • (y - x₀), ⟨⟨y, hyE, rfl⟩, ?_⟩,
        by simp [smul_smul, mul_inv_cancel₀ ha.ne']⟩
      have hsub : a⁻¹ • (y - x₀) - z = a⁻¹ • (y - (x₀ + a • z)) := by
        simp only [smul_sub, smul_add, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
        abel
      rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
      calc a⁻¹ * ‖y - (x₀ + a • z)‖ < a⁻¹ * (a * r') :=
            mul_lt_mul_of_pos_left hyB (inv_pos.mpr ha)
        _ = r' := by field_simp [ha.ne']
  have hC : 0 < C := hE.pos_constant
  have han_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (a ^ n) := ENNReal.ofReal_pos.mpr (pow_pos ha n)
  refine ⟨⟨hcl, hne0, hC, ?_, ?_⟩, h0E', hdiam_eq⟩
  · intro z hz r' hr' hr'_diam
    have hTzE : T z ∈ E := by rw [← hTE']; exact ⟨z, hz, rfl⟩
    have har'_diam : ENNReal.ofReal (a * r') ≤ Metric.ediam E := by
      rw [hdiam_eq, ENNReal.ofReal_mul ha.le]
      exact mul_le_mul_right hr'_diam _
    have hlo := hE.lower_bound hTzE (mul_pos ha hr') har'_diam
    rw [← hball_eq z r', hausdorffMeasure_affine_image (n := n) x₀ ha] at hlo
    have hmul : ENNReal.ofReal (a ^ n) * ENNReal.ofReal (C⁻¹ * r' ^ n) ≤
        ENNReal.ofReal (a ^ n) * μH[n] (E' ∩ Metric.ball z r') := by
      refine (le_of_eq ?_).trans hlo
      rw [← ENNReal.ofReal_mul (pow_nonneg ha.le n)]
      congr 1; rw [mul_pow]; ring
    exact ennreal_le_of_mul_le_mul_left han_pos.ne' ENNReal.ofReal_ne_top hmul
  · intro z hz r' hr' hr'_diam
    have hTzE : T z ∈ E := by rw [← hTE']; exact ⟨z, hz, rfl⟩
    have har'_diam : ENNReal.ofReal (a * r') ≤ Metric.ediam E := by
      rw [hdiam_eq, ENNReal.ofReal_mul ha.le]
      exact mul_le_mul_right hr'_diam _
    have hup := hE.upper_bound hTzE (mul_pos ha hr') har'_diam
    rw [← hball_eq z r', hausdorffMeasure_affine_image (n := n) x₀ ha] at hup
    have hmul : ENNReal.ofReal (a ^ n) * μH[n] (E' ∩ Metric.ball z r') ≤
        ENNReal.ofReal (a ^ n) * ENNReal.ofReal (C * r' ^ n) := by
      refine hup.trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_mul (pow_nonneg ha.le n)]
      congr 1; rw [mul_pow]; ring
    exact ennreal_le_of_mul_le_mul_left han_pos.ne' ENNReal.ofReal_ne_top hmul

/-- Exact translation-dilation invariance of the off-set vector Riesz gradient square-function
bound with the identical constant `C_Riesz`. -/
lemma rieszBound_rescale {n : ℕ} {C C_Riesz : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : IsADRegularSetWith n C E)
    (x₀ : EuclideanSpace ℝ (Fin (n + 1))) {a : ℝ} (ha : 0 < a)
    (hRiesz : ∀ ⦃f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ⦄, MemLp f 2 (μH[n].restrict E) →
      ∫⁻ x in Eᶜ,
          ENNReal.ofReal (Metric.infDist x E *
            ‖fderiv ℝ (vectorRieszLayerPotential n E f) x‖ ^ 2) ∂volume ≤
        ENNReal.ofReal C_Riesz * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[n]) :
    let E' := (fun y ↦ a⁻¹ • (y - x₀)) '' E
    ∀ ⦃f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ⦄, MemLp f 2 (μH[n].restrict E') →
      ∫⁻ x in E'ᶜ,
          ENNReal.ofReal (Metric.infDist x E' *
            ‖fderiv ℝ (vectorRieszLayerPotential n E' f) x‖ ^ 2) ∂volume ≤
        ENNReal.ofReal C_Riesz * ∫⁻ y in E', ENNReal.ofReal (f y ^ 2) ∂μH[n] := by
  intro E' f hf
  let T : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) := fun w ↦ x₀ + a • w
  let Tinv : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun y ↦ a⁻¹ • (y - x₀)
  let me : EuclideanSpace ℝ (Fin (n + 1)) ≃ᵐ EuclideanSpace ℝ (Fin (n + 1)) :=
    { toFun := Tinv
      invFun := T
      left_inv := fun y ↦ by simp [T, Tinv, smul_smul, mul_inv_cancel₀ ha.ne']
      right_inv := fun w ↦ by simp [T, Tinv, smul_smul, inv_mul_cancel₀ ha.ne']
      measurable_toFun := (measurable_id.sub measurable_const).const_smul a⁻¹
      measurable_invFun := measurable_const.add (measurable_id.const_smul a) }
  let f₀ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := f ∘ Tinv
  -- Step 1: `MemLp f₀ 2 (μH[n].restrict E)`
  have hmeas_E' : μH[n].restrict E' =
      ENNReal.ofReal (a ^ (-(n : ℝ))) • (μH[n].restrict E).map Tinv :=
    (rescaleMeasure_hausdorffMeasure_restrict x₀ ha E).symm
  have hc_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (a ^ (-(n : ℝ))) :=
    ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos ha _)
  have hf_map : MemLp f 2 ((μH[n].restrict E).map Tinv) := by
    have hsm := (hmeas_E' ▸ hf).smul_measure (c := (ENNReal.ofReal (a ^ (-(n : ℝ))))⁻¹)
      (ENNReal.inv_ne_top.mpr hc_pos.ne')
    rwa [smul_smul, ENNReal.inv_mul_cancel hc_pos.ne' ENNReal.ofReal_ne_top, one_smul] at hsm
  have hf₀ : MemLp f₀ 2 (μH[n].restrict E) :=
    (memLp_map_measure_iff hf_map.aestronglyMeasurable me.measurable.aemeasurable).mp hf_map
  -- Step 2: `vectorRieszLayerPotential n E' f = (vectorRieszLayerPotential n E f₀) ∘ T`
  have hpot_eq : vectorRieszLayerPotential n E' f =
      (vectorRieszLayerPotential n E f₀) ∘ T := by
    funext z
    dsimp only [Function.comp_apply]
    calc vectorRieszLayerPotential n E' f z
        = ∫ w, f w • rieszLayerKernel n (z - w) ∂(rescaleMeasure n x₀ a (μH[n].restrict E)) := by
            rw [vectorRieszLayerPotential_apply, rescaleMeasure_hausdorffMeasure_restrict x₀ ha E]
      _ = a ^ (-(n : ℝ)) • ∫ y, f (Tinv y) • rieszLayerKernel n (z - Tinv y)
            ∂(μH[n].restrict E) := integral_rescaleMeasure x₀ ha _ _
      _ = ∫ y, a ^ (-(n : ℝ)) • (f₀ y • rieszLayerKernel n (a⁻¹ • (T z - y)))
            ∂(μH[n].restrict E) := by
            rw [← integral_smul]
            congr 1; funext y
            have harg : z - Tinv y = a⁻¹ • (T z - y) := by
              simp only [T, Tinv, smul_sub, smul_add, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
              abel
            rw [harg]; rfl
      _ = ∫ y in E, f₀ y • rieszLayerKernel n (T z - y) ∂μH[n] := by
            congr 1; funext y
            rw [rieszLayerKernel_smul (inv_pos.mpr ha), smul_smul, smul_smul]
            congr 1
            have hpow : a ^ (-(n : ℝ)) * (a⁻¹) ^ (-(n : ℝ)) = 1 := by
              rw [Real.inv_rpow ha.le, Real.rpow_neg ha.le, inv_inv,
                inv_mul_cancel₀ (Real.rpow_pos_of_pos ha _).ne']
            calc a ^ (-(n : ℝ)) * f₀ y * (a⁻¹) ^ (-(n : ℝ))
                = (a ^ (-(n : ℝ)) * (a⁻¹) ^ (-(n : ℝ))) * f₀ y := by ring
              _ = f₀ y := by rw [hpow, one_mul]
  -- Step 3: derivative scaling `‖fderiv ℝ (R_{E'} f) z‖ = a * ‖fderiv ℝ (R_E f₀) (T z)‖`
  have hfderiv_scale : ∀ z : EuclideanSpace ℝ (Fin (n + 1)),
      ‖fderiv ℝ (vectorRieszLayerPotential n E' f) z‖ =
        a * ‖fderiv ℝ (vectorRieszLayerPotential n E f₀) (T z)‖ := by
    intro z
    rw [hpot_eq]
    have hT_deriv : HasFDerivAt T
        (a • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n + 1)))) z := by
      have h1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin (n + 1)) ↦ x₀ + a • w)
          ((0 : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) +
            a • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n + 1)))) z :=
        (hasFDerivAt_const x₀ z).add ((hasFDerivAt_id z).const_smul a)
      rwa [zero_add] at h1
    have hTinv_deriv : HasFDerivAt Tinv
        (a⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n + 1)))) (T z) := by
      have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ a⁻¹ • (y - x₀))
          (a⁻¹ • (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n + 1))) -
            (0 : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))))) (T z) :=
        ((hasFDerivAt_id (T z)).sub (hasFDerivAt_const x₀ (T z))).const_smul a⁻¹
      rwa [sub_zero] at h1
    by_cases hd : DifferentiableAt ℝ (vectorRieszLayerPotential n E f₀) (T z)
    · have hcomp := hd.hasFDerivAt.comp z hT_deriv
      rw [hcomp.fderiv, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id,
        norm_smul, Real.norm_of_nonneg ha.le]
    · have hnd : ¬ DifferentiableAt ℝ ((vectorRieszLayerPotential n E f₀) ∘ T) z := by
        intro hdiff
        have htz : Tinv (T z) = z := by simp [T, Tinv, smul_smul, inv_mul_cancel₀ ha.ne']
        have hdiff' : DifferentiableAt ℝ ((vectorRieszLayerPotential n E f₀) ∘ T) (Tinv (T z)) := by
          rwa [htz]
        have hcomp := hdiff'.comp (T z) hTinv_deriv.differentiableAt
        have heq : ((vectorRieszLayerPotential n E f₀) ∘ T) ∘ Tinv =
            vectorRieszLayerPotential n E f₀ := by
          funext y; simp [T, Tinv, smul_smul, mul_inv_cancel₀ ha.ne']
        rw [heq] at hcomp
        exact hd hcomp
      rw [fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hnd,
        norm_zero, mul_zero]
  -- Step 4: `infDist` scaling `Metric.infDist (T z) E = a * Metric.infDist z E'`
  have hinf_scale : ∀ z : EuclideanSpace ℝ (Fin (n + 1)),
      Metric.infDist (T z) E = a * Metric.infDist z E' := by
    intro z
    have hEne : E.Nonempty := hE.nonempty
    have hE'ne : E'.Nonempty := hEne.image Tinv
    have hdist_eq : ∀ y : EuclideanSpace ℝ (Fin (n + 1)),
        dist (T z) y = a * dist z (Tinv y) := fun y ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      have hsub : T z - y = a • (z - Tinv y) := by
        simp only [T, Tinv, smul_sub, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
        abel
      rw [hsub, norm_smul, Real.norm_of_nonneg ha.le]
    refine le_antisymm ?_ ?_
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨u, huE', hu_lt⟩ := (Metric.infDist_lt_iff hE'ne).mp
        (lt_add_of_pos_right (Metric.infDist z E') (div_pos hε ha))
      obtain ⟨y, hyE, rfl⟩ := huE'
      calc Metric.infDist (T z) E ≤ dist (T z) y := Metric.infDist_le_dist_of_mem hyE
        _ = a * dist z (Tinv y) := hdist_eq y
        _ ≤ a * (Metric.infDist z E' + ε / a) := mul_le_mul_of_nonneg_left hu_lt.le ha.le
        _ = a * Metric.infDist z E' + ε := by field_simp [ha.ne']
    · rw [← le_div_iff₀' ha]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨y, hyE, hy_lt⟩ := (Metric.infDist_lt_iff hEne).mp
        (lt_add_of_pos_right (Metric.infDist (T z) E) (mul_pos ha hε))
      calc Metric.infDist z E' ≤ dist z (Tinv y) := Metric.infDist_le_dist_of_mem ⟨y, hyE, rfl⟩
        _ = dist (T z) y / a := by rw [hdist_eq y]; field_simp [ha.ne']
        _ ≤ (Metric.infDist (T z) E + a * ε) / a := div_le_div_of_nonneg_right hy_lt.le ha.le
        _ = Metric.infDist (T z) E / a + ε := by field_simp [ha.ne']
  -- Step 5: Change of variables on Lebesgue `volume` and `μH[n]`
  have hmap_vol : Measure.map T volume =
      ENNReal.ofReal (a ^ (-((n : ℝ) + 1))) •
        (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) := by
    have hsmul : Measure.map (fun w : EuclideanSpace ℝ (Fin (n + 1)) ↦ a • w) volume =
        ENNReal.ofReal |(a ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))⁻¹| •
          (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) :=
      Measure.map_addHaar_smul volume ha.ne'
    have hcomp : T = (fun z ↦ x₀ + z) ∘ (fun w ↦ a • w) := rfl
    rw [hcomp, ← Measure.map_map (measurable_const_add x₀) (measurable_const_smul a),
      hsmul, Measure.map_smul, map_add_left_eq_self]
    · congr 2
      rw [finrank_euclideanSpace_fin, abs_of_pos (inv_pos.mpr (pow_pos ha _)),
        ← Real.rpow_natCast, ← Real.rpow_neg ha.le]
      push_cast; rfl
    · exact (measurable_const_add x₀).aemeasurable
  have hpre_compl : T ⁻¹' Eᶜ = E'ᶜ := by
    ext w; simp only [mem_preimage, mem_compl_iff, T, E', mem_image]
    constructor
    · rintro h ⟨y, hy, hwy⟩
      apply h
      have : x₀ + a • w = y := by
        rw [← hwy, smul_smul, mul_inv_cancel₀ ha.ne', one_smul, add_sub_cancel]
      rwa [this]
    · intro h hTw
      exact h ⟨x₀ + a • w, hTw, by simp [smul_smul, inv_mul_cancel₀ ha.ne']⟩
  have hE'cl : IsClosed E' := by
    have hpreE : T ⁻¹' E = E' := by
      rw [← compl_inj_iff, ← Set.preimage_compl]; exact hpre_compl
    rw [← hpreE]
    exact hE.isClosed.preimage (continuous_const.add (continuous_id.const_smul a))
  have hlhs_eq : ∫⁻ x in E'ᶜ,
        ENNReal.ofReal (Metric.infDist x E' *
          ‖fderiv ℝ (vectorRieszLayerPotential n E' f) x‖ ^ 2) ∂volume =
      ENNReal.ofReal (a ^ (-(n : ℝ))) *
        ∫⁻ x in Eᶜ,
          ENNReal.ofReal (Metric.infDist x E *
            ‖fderiv ℝ (vectorRieszLayerPotential n E f₀) x‖ ^ 2) ∂volume := by
    have hmap_int := (me.symm.measurableEmbedding.lintegral_map (μ := volume)
      (Eᶜ.indicator fun x ↦ ENNReal.ofReal (Metric.infDist x E *
        ‖fderiv ℝ (vectorRieszLayerPotential n E f₀) x‖ ^ 2))).symm
    change ∫⁻ z, Eᶜ.indicator _ (T z) ∂volume =
      ∫⁻ x, Eᶜ.indicator _ x ∂(Measure.map T volume) at hmap_int
    rw [hmap_vol, lintegral_smul_measure, smul_eq_mul,
      lintegral_indicator hE.isClosed.isOpen_compl.measurableSet] at hmap_int
    have hmul := congr_arg (ENNReal.ofReal a * ·) hmap_int
    rw [← mul_assoc, ← ENNReal.ofReal_mul ha.le,
      show a * a ^ (-((n : ℝ) + 1)) = a ^ (-(n : ℝ)) by
        conv_lhs => arg 1; rw [← Real.rpow_one a]
        rw [← Real.rpow_add ha]; congr 1; ring] at hmul
    rw [← hmul, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_indicator hE'cl.isOpen_compl.measurableSet]
    refine lintegral_congr fun z ↦ ?_
    have hmem_iff : T z ∈ Eᶜ ↔ z ∈ E'ᶜ := by rw [← mem_preimage, hpre_compl]
    by_cases hz : z ∈ E'ᶜ
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (hmem_iff.mpr hz),
        ← ENNReal.ofReal_mul ha.le]
      congr 1
      rw [hinf_scale z, hfderiv_scale z]; ring
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem (mt hmem_iff.mp hz), mul_zero]
  have hrhs_eq : ∫⁻ y in E', ENNReal.ofReal (f y ^ 2) ∂μH[n] =
      ENNReal.ofReal (a ^ (-(n : ℝ))) * ∫⁻ y in E, ENNReal.ofReal (f₀ y ^ 2) ∂μH[n] := by
    rw [hmeas_E', lintegral_smul_measure, smul_eq_mul]
    congr 1
    exact lintegral_map_equiv (fun y ↦ ENNReal.ofReal (f y ^ 2)) me
  rw [hlhs_eq, hrhs_eq, mul_left_comm]
  exact mul_le_mul_right (hRiesz hf₀) _

/-- Pure-proof under standard Lean axioms of the David–Semmes codimension-one Riesz
layer-potential converse theorem. -/
theorem davidSemmes_ur_of_riesz_proof {n : ℕ} (hn : 1 ≤ n)
    {C C_Riesz : ℝ} (hC : 0 < C) (hC_Riesz : 0 < C_Riesz) :
    ∃ (θ' : ℝ) (M' : ℝ≥0), 0 < θ' ∧ 0 < (M' : ℝ) ∧
      ∀ ⦃E : Set (EuclideanSpace ℝ (Fin (n + 1)))⦄, IsADRegularSetWith n C E →
        (∀ ⦃f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ⦄, MemLp f 2 (μH[n].restrict E) →
          ∫⁻ x in Eᶜ,
              ENNReal.ofReal (Metric.infDist x E *
                ‖fderiv ℝ (vectorRieszLayerPotential n E f) x‖ ^ 2) ∂volume ≤
            ENNReal.ofReal C_Riesz * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[n]) →
        IsUniformlyRectifiableSetWith n C θ' M' E := by
  obtain ⟨θ_u, M_u, hθ_u, hM_u, hunit⟩ :=
    exists_unitBall_lipschitz_cover_of_rieszBound hn hC hC_Riesz
  refine ⟨θ_u / (2 : ℝ) ^ n, M_u, by positivity, hM_u, fun E hE hRiesz ↦ ?_⟩
  refine ⟨hE, by positivity, hM_u, fun x hx r hr hr_diam ↦ ?_⟩
  let a : ℝ := r / 2
  have ha : 0 < a := half_pos hr
  obtain ⟨hE', h0E', hdiam_eq⟩ := isADRegularSetWith_rescale hE hx ha
  have hdiam' : ENNReal.ofReal 2 ≤ Metric.ediam ((fun y ↦ a⁻¹ • (y - x)) '' E) := by
    have h1 : ENNReal.ofReal a * ENNReal.ofReal 2 ≤
        ENNReal.ofReal a * Metric.ediam ((fun y ↦ a⁻¹ • (y - x)) '' E) := by
      rw [← hdiam_eq, ← ENNReal.ofReal_mul ha.le, show a * 2 = r by dsimp only [a]; ring]
      exact hr_diam
    exact ennreal_le_of_mul_le_mul_left (ENNReal.ofReal_pos.mpr ha).ne' ENNReal.ofReal_ne_top h1
  have hRiesz' := rieszBound_rescale hE x ha hRiesz
  obtain ⟨g_u, hg_lip, hg_meas⟩ := hunit hE' h0E' hdiam' hRiesz'
  let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun u ↦ x + a • g_u (a⁻¹ • u)
  have hg_lip' : LipschitzWith M_u g := by
    refine LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_
    have h1 : dist (g u₁) (g u₂) = a * dist (g_u (a⁻¹ • u₁)) (g_u (a⁻¹ • u₂)) := by
      simp only [g, dist_eq_norm]
      rw [show x + a • g_u (a⁻¹ • u₁) - (x + a • g_u (a⁻¹ • u₂)) =
        a • (g_u (a⁻¹ • u₁) - g_u (a⁻¹ • u₂)) by rw [smul_sub]; abel,
        norm_smul, Real.norm_of_nonneg ha.le]
    have h2 : dist (g_u (a⁻¹ • u₁)) (g_u (a⁻¹ • u₂)) ≤ M_u * dist (a⁻¹ • u₁) (a⁻¹ • u₂) :=
      hg_lip.dist_le_mul _ _
    have h3 : dist (a⁻¹ • u₁) (a⁻¹ • u₂) = a⁻¹ * dist u₁ u₂ := by
      rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
    calc dist (g u₁) (g u₂)
        = a * dist (g_u (a⁻¹ • u₁)) (g_u (a⁻¹ • u₂)) := h1
      _ ≤ a * (M_u * (a⁻¹ * dist u₁ u₂)) := by rw [← h3]; exact mul_le_mul_of_nonneg_left h2 ha.le
      _ = M_u * dist u₁ u₂ := by field_simp [ha.ne']
  refine ⟨g, hg_lip'.lipschitzOnWith, ?_⟩
  have himg_sub : (fun w ↦ x + a • w) ''
      (((fun y ↦ a⁻¹ • (y - x)) '' E) ∩ Metric.ball 0 1 ∩ g_u '' Metric.ball 0 1) ⊆
      E ∩ Metric.ball x r ∩ g '' Metric.ball 0 r := by
    rintro _ ⟨w, ⟨⟨⟨y, hyE, rfl⟩, hwB⟩, ⟨v, hvB, hgv⟩⟩, rfl⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simpa [smul_smul, mul_inv_cancel₀ ha.ne'] using hyE
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ha.le]
      have hlt : ‖a⁻¹ • (y - x)‖ < 1 := by simpa [dist_zero_right] using Metric.mem_ball.mp hwB
      calc a * ‖a⁻¹ • (y - x)‖ < a * 1 := mul_lt_mul_of_pos_left hlt ha
        _ < r := by dsimp only [a]; linarith
    · refine ⟨a • v, ?_, ?_⟩
      · rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ha.le]
        have hlt : ‖v‖ < 1 := by simpa [dist_zero_right] using Metric.mem_ball.mp hvB
        calc a * ‖v‖ < a * 1 := mul_lt_mul_of_pos_left hlt ha
          _ < r := by dsimp only [a]; linarith
      · simp only [g, smul_smul, inv_mul_cancel₀ ha.ne', one_smul, hgv]
  calc ENNReal.ofReal (θ_u / (2 : ℝ) ^ n * r ^ n)
      = ENNReal.ofReal (a ^ n * θ_u) := by
          congr 1; dsimp only [a]; rw [div_pow]; ring
    _ = ENNReal.ofReal (a ^ n) * ENNReal.ofReal θ_u := ENNReal.ofReal_mul (pow_nonneg ha.le n)
    _ ≤ ENNReal.ofReal (a ^ n) *
          μH[n] (((fun y ↦ a⁻¹ • (y - x)) '' E) ∩ Metric.ball 0 1 ∩ g_u '' Metric.ball 0 1) :=
        mul_le_mul_right hg_meas _
    _ = μH[n] ((fun w ↦ x + a • w) ''
          (((fun y ↦ a⁻¹ • (y - x)) '' E) ∩ Metric.ball 0 1 ∩ g_u '' Metric.ball 0 1)) :=
        (hausdorffMeasure_affine_image (n := n) x ha _).symm
    _ ≤ μH[n] (E ∩ Metric.ball x r ∩ g '' Metric.ball 0 r) := measure_mono himg_sub

end RieszRectifiability

end MeasureTheory
