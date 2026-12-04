/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.QuantitativeRectifiability.CoronaPotential

/-!
# Non-Flat Packing, Uniform Total Corona Packing, and Ball-Scale Rescaling

This module establishes the drop-interval construction for `coronaPot`, proves the bounded-overlap
packing inequalities for `stopNFCubes` and `finNonFlat`, solves the coupled `(SF, SN)` linear
system via `coupled_linear_system_add_le` to obtain a uniform packing bound `coronaPackConst` for
`finCubesBelow N`, and lifts these estimates to arbitrary balls `B(x₀, R)` by translation-dilation
rescaling (`rescaleCenterSet`, `scaleJumpAmpAtRadius`). All results are proved under standard Lean
axioms.

## References

* G. David and S. Semmes, *Analysis of and on Uniformly Rectifiable Sets*, Mathematical Surveys
  and Monographs, vol. 38, American Mathematical Society, Providence, RI, 1993.
* F. Nazarov, X. Tolsa, and A. Volberg, *On the uniform rectifiability of AD-regular measures with
  bounded Riesz transform operator: the case of codimension 1*, Acta Math. 213 (2014), 237–321.
-/

open MeasureTheory Measure Filter Topology Set Metric
open scoped NNReal ENNReal RealInnerProductSpace

namespace PaperLib.Analysis.QuantitativeRectifiability

public section

variable {n : ℕ}

section CoronaPacking

variable {C C_Riesz : ℝ} (P : CoronaParams n C)

/-- Algebraic bound for a coupled `2 × 2` linear inequality system with spectral radius `< 1`. -/
lemma coupled_linear_system_add_le {S₁ S₂ a b c d A₁ A₂ : ℝ}
    (hb : 0 ≤ b) (hc : 0 ≤ c) (ha : a < 1) (hd : d < 1) (hdet : b * c < (1 - a) * (1 - d))
    (h₁ : S₁ ≤ a * S₁ + b * S₂ + A₁) (h₂ : S₂ ≤ c * S₁ + d * S₂ + A₂) :
    S₁ + S₂ ≤ ((1 - d + c) * A₁ + (1 - a + b) * A₂) / ((1 - a) * (1 - d) - b * c) := by
  rw [le_div_iff₀ (sub_pos.mpr hdet)]
  have h1 : 0 ≤ (1 - d + c) * (a * S₁ + b * S₂ + A₁ - S₁) := mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ (1 - a + b) * (c * S₁ + d * S₂ + A₂ - S₂) := mul_nonneg (by linarith) (by linarith)
  have hid : (1 - d + c) * (a * S₁ + b * S₂ + A₁ - S₁) +
      (1 - a + b) * (c * S₁ + d * S₂ + A₂ - S₂) =
      ((1 - d + c) * A₁ + (1 - a + b) * A₂) - (S₁ + S₂) * ((1 - a) * (1 - d) - b * c) := by ring
  linarith

private lemma exists_stop_along_ancUp {K E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {H : NetHierarchy K} {k₀ : ℕ} {x₀ ν₀ : EuclideanSpace ℝ (Fin (n + 1))} {ε₂ α : ℝ}
    (T : FlatTree (E := E) H k₀ x₀ ν₀ ε₂ α) {k_hi : ℕ} {a : EuclideanSpace ℝ (Fin (n + 1))}
    (hk : k₀ < k_hi) (ha : a ∈ H.net k_hi) (hanc : H.ancUp k₀ k_hi a = x₀)
    (hnot : ¬ T.mem k_hi a) : ∃ s, k₀ < s ∧ s ≤ k_hi ∧ T.IsStop s (H.ancUp s k_hi a) := by
  classical
  let S := (Finset.Ioc k₀ k_hi).filter fun s ↦ ¬ T.mem s (H.ancUp s k_hi a)
  have hhi : k_hi ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hk, le_rfl⟩, by
    rwa [H.ancUp_self]⟩
  set s := S.min' ⟨k_hi, hhi⟩
  obtain ⟨hs_ioc, hs_not⟩ := Finset.mem_filter.mp (Finset.min'_mem S ⟨k_hi, hhi⟩)
  obtain ⟨hs_gt, hs_le⟩ := Finset.mem_Ioc.mp hs_ioc
  refine ⟨s, hs_gt, hs_le, hs_gt, H.ancUp_mem_net hs_le ha, hs_not, ?_⟩
  rw [H.ancUp_trans (Nat.sub_le s 1) hs_le]
  rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hs_gt) with heq | hlt
  · rw [← heq, hanc]; exact T.root_mem
  · by_contra hpar_not
    have := Finset.min'_le S (s - 1) (Finset.mem_filter.mpr
      ⟨Finset.mem_Ioc.mpr ⟨hlt, (Nat.sub_le s 1).trans hs_le⟩, hpar_not⟩); omega

private lemma sum_max_sub_le (a : ℕ → ℝ) (m : ℕ) {U : ℝ} (h0 : a 0 ≤ U) (hm : 0 ≤ a m) :
    ∑ j ∈ Finset.range m, max 0 (a j - a (j + 1)) ≤
      U + ∑ j ∈ Finset.range m, max 0 (a (j + 1) - a j) := by
  have hid : (∑ j ∈ Finset.range m, max 0 (a j - a (j + 1))) -
      (∑ j ∈ Finset.range m, max 0 (a (j + 1) - a j)) = a 0 - a m := by
    clear hm; induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      rcases le_total (a k) (a (k + 1)) with h | h <;>
        [rw [max_eq_left (sub_nonpos.mpr h), max_eq_right (sub_nonneg.mpr h)];
         rw [max_eq_right (sub_nonneg.mpr h), max_eq_left (sub_nonpos.mpr h)]] <;> linarith
  linarith

private lemma sub_le_sum_Ico_max (a : ℕ → ℝ) {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) :
    a j₁ - a j₂ ≤ ∑ j ∈ Finset.Ico j₁ j₂, max 0 (a j - a (j + 1)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h; clear h; induction d with
  | zero => simp
  | succ k ih =>
    rw [show j₁ + (k + 1) = (j₁ + k) + 1 by omega, Finset.sum_Ico_succ_top (by omega)]
    linarith [le_max_right (0 : ℝ) (a (j₁ + k) - a (j₁ + k + 1))]

section StopNFDef

variable (hn : 1 ≤ n) (hC_Riesz : 0 < C_Riesz)
  {K E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (H : NetHierarchy K)
  (hKE : K ⊆ E) (hE : IsADRegularSetWith n C E) (hdiam : ENNReal.ofReal 2 ≤ Metric.ediam E)
  (hRiesz : ∀ ⦃f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ⦄, MemLp f 2 (μH[n].restrict E) →
    ∫⁻ x in Eᶜ, ENNReal.ofReal (Metric.infDist x E *
      ‖fderiv ℝ (vectorRieszLayerPotential n E f) x‖ ^ 2) ∂volume ≤
      ENNReal.ofReal C_Riesz * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[n])

/-- Non-flat stopping children of flat-good cubes below scale `N`. -/
@[expose] noncomputable def stopNFCubes (R₀ : ℝ) (N : ℕ) :
    Finset (ℕ × EuclideanSpace ℝ (Fin (n + 1))) := by
  classical
  exact (P.finNonFlat hn hC_Riesz H hKE hE hdiam hRiesz R₀ N).filter fun q ↦
    ∃ p ∈ P.finFlat hn hC_Riesz H hKE hE hdiam hRiesz R₀ N,
      q ∈ P.stepChildren hn hC_Riesz H hKE hE hdiam hRiesz R₀ p

lemma mem_stopNFCubes_iff (R₀ : ℝ) (N : ℕ) (q : ℕ × EuclideanSpace ℝ (Fin (n + 1))) :
    q ∈ stopNFCubes P hn hC_Riesz H hKE hE hdiam hRiesz R₀ N ↔
      q ∈ P.finNonFlat hn hC_Riesz H hKE hE hdiam hRiesz R₀ N ∧
        ∃ p ∈ P.finFlat hn hC_Riesz H hKE hE hdiam hRiesz R₀ N,
          q ∈ P.stepChildren hn hC_Riesz H hKE hE hdiam hRiesz R₀ p := by
  classical
  simp [stopNFCubes]

end StopNFDef

section FixedSet

variable (hn : 1 ≤ n) (hC_Riesz : 0 < C_Riesz)
  {K E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (H : NetHierarchy K)
  (hK : K = E ∩ Metric.closedBall 0 4) (hE : IsADRegularSetWith n C E)
  (hdiam : ENNReal.ofReal 2 ≤ Metric.ediam E)
  (hRiesz : ∀ ⦃f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ⦄, MemLp f 2 (μH[n].restrict E) →
    ∫⁻ x in Eᶜ, ENNReal.ofReal (Metric.infDist x E *
      ‖fderiv ℝ (vectorRieszLayerPotential n E f) x‖ ^ 2) ∂volume ≤
      ENNReal.ofReal C_Riesz * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[n])

/-- Drop-interval construction along `coronaPot` for a point `z ∈ E ∩ ball 0 R₀` experiencing a
`c₀ - 5 δ_err` scale-jump drop between scales `k'` and `k' + m₀` (`P.kInit ≤ k' < N`). -/
lemma stop_nf_drop_interval {R₀ : ℝ} (hR₀ : R₀ ∈ Set.Icc (2 : ℝ) (5 / 2)) (N k' : ℕ)
    (hk'_ge : P.kInit ≤ k') (hk'_lt : k' < N)
    {z : EuclideanSpace ℝ (Fin (n + 1))} (hzE : z ∈ E) (hzB : z ∈ Metric.ball 0 R₀)
    (hdrop : P.c₀ - 5 * P.δErr ≤
      scaleJumpAmp n E P.ρ₁ P.U₀ k' z - scaleJumpAmp n E P.ρ₁ P.U₀ (k' + P.m₀) z) :
    ∃ j₁ j_end : ℕ, j₁ < j_end ∧ j_end < N + 2 * P.m₀ ∧
      P.c₀ / 2 ≤
        P.coronaPot hn hC_Riesz H (by rw [hK]; exact inter_subset_left) hE hdiam hRiesz
          R₀ (N + 2 * P.m₀) j₁ z -
        P.coronaPot hn hC_Riesz H (by rw [hK]; exact inter_subset_left) hE hdiam hRiesz
          R₀ (N + 2 * P.m₀) j_end z ∧
      ∀ j ∈ Finset.Ico j₁ j_end,
        ∃ r ∈ P.activeFin hn hC_Riesz H (by rw [hK]; exact inter_subset_left) hE hdiam hRiesz
            R₀ (N + 2 * P.m₀) (j + 1),
          z ∈ H.cube r.1 r.2 ∧ k' ∈ Finset.Ico (r.1 - 2 * P.m₀) r.1 := by
  classical
  have hKE : K ⊆ E := by rw [hK]; exact inter_subset_left
  set Hlim : ℕ := N + 2 * P.m₀
  set Ψ := P.coronaPot hn hC_Riesz H hKE hE hdiam hRiesz R₀ Hlim
  have hKcl : IsClosed K := by rw [hK]; exact hE.isClosed.inter Metric.isClosed_closedBall
  have hsp := P.coronaLayer_spec hn hC_Riesz H hK hE hdiam hRiesz hR₀
  have hact_iff := P.mem_activeFin_iff hn hC_Riesz H hK hE hdiam hRiesz hR₀ Hlim
  have hm₀_ge2 : 2 ≤ P.m₀ := by have := P.hK_esc_ge; have := P.hm₀_ge; omega
  have hzK : z ∈ K := by
    rw [hK]; exact ⟨hzE, Metric.mem_closedBall.mpr (by linarith [Metric.mem_ball.mp hzB, hR₀.2])⟩
  have h0_ex : ∃ p ∈ P.activeFin hn hC_Riesz H hKE hE hdiam hRiesz R₀ Hlim 0,
      z ∈ H.cube p.1 p.2 ∧ p.1 ≤ k' := by
    obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.mp ((H.biUnion_cube_eq hKcl P.kInit).symm ▸ hzK)
    exact ⟨(P.kInit, x), (hact_iff 0 _).mpr ⟨by omega, ⟨rfl, hx, ⟨z, hzx, hzB⟩⟩⟩, hzx, hk'_ge⟩
  obtain ⟨a_m, ha_m_net, hza_m⟩ :=
    mem_iUnion₂.mp ((H.biUnion_cube_eq hKcl (k' + P.m₀)).symm ▸ hzK)
  have hanc_eq : ∀ {k : ℕ} {x : EuclideanSpace ℝ (Fin (n + 1))},
      k ≤ k' + P.m₀ → x ∈ H.net k → z ∈ H.cube k x → H.ancUp k (k' + P.m₀) a_m = x := by
    intro k x hk hx hzx; by_contra hne
    exact Set.disjoint_left.mp (H.pairwiseDisjoint_cube k (H.ancUp_mem_net hk ha_m_net) hx hne)
      (H.cube_subset_ancUp hk ha_m_net hza_m) hzx
  have hmkAct : ∀ {j p q}, p ∈ P.activeFin hn hC_Riesz H hKE hE hdiam hRiesz R₀ Hlim j →
      q ∈ P.stepChildren hn hC_Riesz H hKE hE hdiam hRiesz R₀ p → q.1 < Hlim →
      q ∈ P.activeFin hn hC_Riesz H hKE hE hdiam hRiesz R₀ Hlim (j + 1) :=
    fun hp hq hlt ↦ (hact_iff _ _).mpr ⟨hlt, mem_biUnion ((hact_iff _ _).mp hp).2 hq⟩
  have hdist_le : ∀ {k : ℕ} {x : EuclideanSpace ℝ (Fin (n + 1))},
      z ∈ H.cube k x → dist z x ≤ 14 * tenScale k := fun {k} {_} hz ↦ by
    linarith [Metric.mem_closedBall.mp (H.cube_subset_closedBall _ _ hz), tenScale_pos k]
  let S₁ := (Finset.range Hlim).filter fun j ↦
    ∃ r ∈ P.activeFin hn hC_Riesz H hKE hE hdiam hRiesz R₀ Hlim j, z ∈ H.cube r.1 r.2 ∧ r.1 ≤ k'
  have h0S₁ : 0 ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h0_ex⟩
  set j₁ := S₁.max' ⟨0, h0S₁⟩
  have hj₁_lt : j₁ < Hlim := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem S₁ _)).1
  obtain ⟨r₁, hr₁_act, hzr₁, hr₁_le⟩ := (Finset.mem_filter.mp (Finset.max'_mem S₁ ⟨0, h0S₁⟩)).2
  have hr₁_sp := (hsp j₁).1 r₁ ((hact_iff j₁ r₁).mp hr₁_act).2
  have hr₁_ge : P.kInit ≤ r₁.1 := by omega
  have hj₁_max : ∀ j < Hlim, j₁ < j →
      ∀ r ∈ P.activeFin hn hC_Riesz H hKE hE hdiam hRiesz R₀ Hlim j,
        z ∈ H.cube r.1 r.2 → k' < r.1 := fun j hj hjgt r hr hzr ↦ by
    by_contra hle; push Not at hle
    exact not_lt_of_ge (Finset.le_max' S₁ j
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, ⟨r, hr, hzr, hle⟩⟩)) hjgt
  have hstep1 : scaleJumpAmp n E P.ρ₁ P.U₀ k' z - (2 * P.δV + 5 * P.δErr + P.δMono) ≤ Ψ j₁ z ∧
      ∃ c₁ ∈ P.activeFin hn hC_Riesz H hKE hE hdiam hRiesz R₀ Hlim (j₁ + 1),
        z ∈ H.cube c₁.1 c₁.2 ∧ c₁.1 ≤ k' + P.m₀ := by
    have hΨ₁ : Ψ j₁ z = _ :=
      P.coronaPot_eq_of_mem hn hC_Riesz H hK hE hdiam hRiesz hR₀ Hlim j₁ hr₁_act hzr₁
    by_cases hfg : P.IsFlatGood E R₀ r₁.1 r₁.2
    · set T₁ := P.buildFlatTree hn hC_Riesz H hKE hE hdiam hRiesz hr₁_ge hr₁_sp.2.1 hfg
      have hza_k := H.cube_subset_ancUp (Nat.le_add_right k' P.m₀) ha_m_net hza_m
      have hnot_am : ¬ T₁.mem (k' + P.m₀) a_m := fun hmem_am ↦ by
        have h1 := P.flatTree_node_amp_close hn hC_Riesz H hKE hE hdiam hRiesz hr₁_ge hr₁_sp.2.1
          hfg (T₁.ancestor_closed _ a_m k' hmem_am hr₁_le (Nat.le_add_right _ _))
          hzE (hdist_le hza_k)
        have h2 := P.flatTree_node_amp_close hn hC_Riesz H hKE hE hdiam hRiesz hr₁_ge hr₁_sp.2.1
          hfg hmem_am hzE (hdist_le hza_m)
        linarith [h1.2, h2.1, P.hδ_V_c₀, P.hδ_err_c₀, P.hc₀_pos]
      obtain ⟨s, _, hs_le, hs_st⟩ := exists_stop_along_ancUp T₁ (by omega) ha_m_net
        (hanc_eq (by omega) hr₁_sp.2.1 hzr₁) hnot_am
      have hc₁_act := hmkAct hr₁_act (q := (s, H.ancUp s (k' + P.m₀) a_m)) (by
        rw [P.stepChildren_of_flatGood hn hC_Riesz H hKE hE hdiam hRiesz hr₁_ge hr₁_sp.2.1 hfg]
        exact hs_st) (by omega)
      have hzc₁ := H.cube_subset_ancUp hs_le ha_m_net hza_m
      have hs_gt_k' := hj₁_max (j₁ + 1) (by omega) (Nat.lt_succ_self j₁) _ hc₁_act hzc₁
      have hmem_k' : T₁.mem k' (H.ancUp k' (k' + P.m₀) a_m) := by
        have hpar := hs_st.2.2.2; rw [H.ancUp_trans (Nat.sub_le s 1) hs_le] at hpar
        have hcl := T₁.ancestor_closed (s - 1) _ k' hpar hr₁_le (Nat.le_sub_one_of_lt hs_gt_k')
        rwa [H.ancUp_trans (Nat.le_sub_one_of_lt hs_gt_k') ((Nat.sub_le s 1).trans hs_le)] at hcl
      have hnd := P.flatTree_node_amp_close hn hC_Riesz H hKE hE hdiam hRiesz hr₁_ge hr₁_sp.2.1
        hfg hmem_k' hzE (hdist_le hza_k)
      have hrt := P.flatTree_root_amp_close hn hC_Riesz hE hdiam hRiesz hr₁_ge
        (hKE (H.subset r₁.1 hr₁_sp.2.1)) hfg hzE (hdist_le hzr₁)
      exact ⟨by rw [hΨ₁]; linarith [hnd.2, hrt.1, P.hδ_mono_pos], _, hc₁_act, hzc₁, hs_le⟩
    · by_cases hnf : P.IsNonFlat E R₀ r₁.1 r₁.2
      · have hF_sp := escapeFinset_spec H (fun k'' y ↦ P.IsFlatGood E R₀ k'' y ∨
          P.IsBad E R₀ k'' y) (P.KEsc + 1) r₁.1 r₁.2 hr₁_sp.2.1
        obtain ⟨c₁, hc₁F, hzc₁⟩ := mem_iUnion₂.mp (hF_sp.2.1 ▸ hzr₁)
        have hc₁_sp := hF_sp.1 c₁ hc₁F
        have hc₁_act := hmkAct hr₁_act (by
          rw [P.stepChildren_of_nonFlat hn hC_Riesz H hKE hE hdiam hRiesz hr₁_ge hr₁_sp.2.1 hnf]
          exact Finset.mem_coe.mpr hc₁F) (by have := P.hm₀_ge; omega)
        refine ⟨?_, c₁, hc₁_act, hzc₁, by have := P.hm₀_ge; omega⟩
        rw [hΨ₁]; rcases eq_or_lt_of_le hr₁_le with heq | hlt
        · rw [heq]; linarith [P.hδ_V_pos, P.hδ_err_pos, P.hδ_mono_pos]
        · have := hj₁_max (j₁ + 1) (by omega) (Nat.lt_succ_self j₁) c₁ hc₁_act hzc₁
          have hmono := P.scaleJumpAmp_mono_step hn hC_Riesz hE hdiam hRiesz hr₁_ge
            (hKE (H.subset r₁.1 hr₁_sp.2.1)) ((P.not_isBad_iff E R₀ r₁.1 r₁.2).mp hnf.1).2
            ⟨hzE, Metric.mem_closedBall.mpr (le_of_lt (Metric.mem_ball.mp
              (H.cube_subset_ball r₁.1 r₁.2 hzr₁)))⟩
            (m := k' - r₁.1) (Finset.mem_Icc.mpr ⟨by omega, by have := P.hm₀_ge; omega⟩)
          rw [Nat.add_sub_cancel' hlt.le] at hmono; linarith [P.hδ_V_pos, P.hδ_err_pos]
      · have hbad : P.IsBad E R₀ r₁.1 r₁.2 := by by_contra hnb; exact hnf ⟨hnb, hfg⟩
        obtain ⟨y, hy_ch, hzy⟩ :=
          mem_iUnion₂.mp (by rwa [H.cube_eq_biUnion_children r₁.1 hr₁_sp.2.1] at hzr₁)
        have hc₁_act := hmkAct hr₁_act (q := (r₁.1 + 1, y)) (by
          rw [P.stepChildren_of_bad hn hC_Riesz H hKE hE hdiam hRiesz hr₁_ge hr₁_sp.2.1 hbad]
          exact ⟨rfl, hy_ch, ⟨z, hzy, hzB⟩⟩) (by omega)
        have := hj₁_max (j₁ + 1) (by omega) (Nat.lt_succ_self j₁) _ hc₁_act hzy
        exact ⟨by rw [hΨ₁, show r₁.1 = k' by omega];
                    linarith [P.hδ_V_pos, P.hδ_err_pos, P.hδ_mono_pos], _, hc₁_act, hzy, by omega⟩
  let S₂ := (Finset.range Hlim).filter fun j ↦
    ∃ s ∈ P.activeFin hn hC_Riesz H hKE hE hdiam hRiesz R₀ Hlim j,
      z ∈ H.cube s.1 s.2 ∧ s.1 ≤ k' + P.m₀
  have hj₁1_S₂ : j₁ + 1 ∈ S₂ := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hstep1.2⟩
  set j₂ := S₂.max' ⟨j₁ + 1, hj₁1_S₂⟩
  have hj₁_lt_j₂ : j₁ < j₂ := Nat.lt_of_succ_le (Finset.le_max' S₂ (j₁ + 1) hj₁1_S₂)
  obtain ⟨s₂, hs₂_act, hzs₂, hs₂_le⟩ :=
    (Finset.mem_filter.mp (Finset.max'_mem S₂ ⟨j₁ + 1, hj₁1_S₂⟩)).2
  have hs₂_sp := (hsp j₂).1 s₂ ((hact_iff j₂ s₂).mp hs₂_act).2
  have hs₂_ge : P.kInit ≤ s₂.1 := by omega
  have hj₂_lt : j₂ + 1 < Hlim := by omega
  have hj₂_max : ∀ j < Hlim, j₂ < j →
      ∀ s ∈ P.activeFin hn hC_Riesz H hKE hE hdiam hRiesz R₀ Hlim j,
        z ∈ H.cube s.1 s.2 → k' + P.m₀ < s.1 := fun j hj hjgt s hs hzs ↦ by
    by_contra hle; push Not at hle
    exact not_lt_of_ge (Finset.le_max' S₂ j
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, ⟨s, hs, hzs, hle⟩⟩)) hjgt
  have hstep2 : ∃ j_end : ℕ, j₁ < j_end ∧ j_end < Hlim ∧
      Ψ j_end z ≤ scaleJumpAmp n E P.ρ₁ P.U₀ (k' + P.m₀) z + (2 * P.δV + 5 * P.δErr + P.δMono) ∧
      ∃ r_end ∈ P.activeFin hn hC_Riesz H hKE hE hdiam hRiesz R₀ Hlim j_end,
        z ∈ H.cube r_end.1 r_end.2 ∧ r_end.1 ≤ k' + 2 * P.m₀ := by
    have hΨ₂ : Ψ j₂ z = _ :=
      P.coronaPot_eq_of_mem hn hC_Riesz H hK hE hdiam hRiesz hR₀ Hlim j₂ hs₂_act hzs₂
    rcases eq_or_lt_of_le hs₂_le with heq | hs₂_lt
    · exact ⟨j₂, hj₁_lt_j₂, by omega,
        by rw [hΨ₂, heq]; linarith [P.hδ_V_pos, P.hδ_err_pos, P.hδ_mono_pos],
        s₂, hs₂_act, hzs₂, by omega⟩
    · by_cases hfg : P.IsFlatGood E R₀ s₂.1 s₂.2
      · set T₂ := P.buildFlatTree hn hC_Riesz H hKE hE hdiam hRiesz hs₂_ge hs₂_sp.2.1 hfg
        have hmem_am : T₂.mem (k' + P.m₀) a_m := by
          by_contra hnot_am
          obtain ⟨s, _, hs_le, hs_st⟩ := exists_stop_along_ancUp T₂ hs₂_lt ha_m_net
            (hanc_eq hs₂_lt.le hs₂_sp.2.1 hzs₂) hnot_am
          have hc₂_act := hmkAct hs₂_act (q := (s, H.ancUp s (k' + P.m₀) a_m)) (by
            rw [P.stepChildren_of_flatGood hn hC_Riesz H hKE hE hdiam hRiesz hs₂_ge hs₂_sp.2.1 hfg]
            exact hs_st) (by omega)
          have := hj₂_max (j₂ + 1) hj₂_lt (Nat.lt_succ_self j₂) _ hc₂_act
            (H.cube_subset_ancUp hs_le ha_m_net hza_m); omega
        have hnd := P.flatTree_node_amp_close hn hC_Riesz H hKE hE hdiam hRiesz hs₂_ge hs₂_sp.2.1
          hfg hmem_am hzE (hdist_le hza_m)
        have hrt := P.flatTree_root_amp_close hn hC_Riesz hE hdiam hRiesz hs₂_ge
          (hKE (H.subset s₂.1 hs₂_sp.2.1)) hfg hzE (hdist_le hzs₂)
        exact ⟨j₂, hj₁_lt_j₂, by omega,
          by rw [hΨ₂]; linarith [hnd.1, hrt.2, P.hδ_mono_pos], s₂, hs₂_act, hzs₂, by omega⟩
      · by_cases hnf : P.IsNonFlat E R₀ s₂.1 s₂.2
        · have hF_sp := escapeFinset_spec H (fun k'' y ↦ P.IsFlatGood E R₀ k'' y ∨
            P.IsBad E R₀ k'' y) (P.KEsc + 1) s₂.1 s₂.2 hs₂_sp.2.1
          obtain ⟨c₂, hc₂F, hzc₂⟩ := mem_iUnion₂.mp (hF_sp.2.1 ▸ hzs₂)
          have hc₂_sp := hF_sp.1 c₂ hc₂F
          have hc₂_le : c₂.1 ≤ k' + 2 * P.m₀ - 1 := by have := P.hm₀_ge; omega
          have hc₂_act := hmkAct hs₂_act (by
            rw [P.stepChildren_of_nonFlat hn hC_Riesz H hKE hE hdiam hRiesz hs₂_ge hs₂_sp.2.1 hnf]
            exact Finset.mem_coe.mpr hc₂F) (by omega)
          have hc₂_gt := hj₂_max (j₂ + 1) hj₂_lt (Nat.lt_succ_self j₂) c₂ hc₂_act hzc₂
          set a := H.ancUp (k' + P.m₀) c₂.1 c₂.2
          have hmono := P.scaleJumpAmp_mono_step hn hC_Riesz hE hdiam hRiesz (by omega)
            (hKE (H.subset (k' + P.m₀) (H.ancUp_mem_net hc₂_gt.le hc₂_sp.2.2.1)))
            ((P.not_isBad_iff E R₀ (k' + P.m₀) a).mp fun hb ↦
              hc₂_sp.2.2.2.2.2.2.1 (k' + P.m₀) hs₂_lt hc₂_gt (Or.inr hb)).2
            ⟨hzE, Metric.mem_closedBall.mpr (le_of_lt (Metric.mem_ball.mp (H.cube_subset_ball
              (k' + P.m₀) a (H.cube_subset_ancUp hc₂_gt.le hc₂_sp.2.2.1 hzc₂))))⟩
            (m := c₂.1 - (k' + P.m₀))
            (Finset.mem_Icc.mpr ⟨by omega, by have := P.hK_esc_ge; omega⟩)
          rw [show (k' + P.m₀) + (c₂.1 - (k' + P.m₀)) = c₂.1 by omega] at hmono
          have hΨc : Ψ (j₂ + 1) z = _ := P.coronaPot_eq_of_mem hn hC_Riesz H hK hE hdiam hRiesz
            hR₀ Hlim (j₂ + 1) hc₂_act hzc₂
          exact ⟨j₂ + 1, by omega, hj₂_lt,
            by rw [hΨc]; linarith [P.hδ_V_pos, P.hδ_err_pos], c₂, hc₂_act, hzc₂, by omega⟩
        · obtain ⟨y, hy_ch, hzy⟩ :=
            mem_iUnion₂.mp (by rwa [H.cube_eq_biUnion_children s₂.1 hs₂_sp.2.1] at hzs₂)
          have := hj₂_max (j₂ + 1) hj₂_lt (Nat.lt_succ_self j₂) (s₂.1 + 1, y)
            (hmkAct hs₂_act (by
              rw [P.stepChildren_of_bad hn hC_Riesz H hKE hE hdiam hRiesz hs₂_ge hs₂_sp.2.1
                (by by_contra hnb; exact hnf ⟨hnb, hfg⟩)]
              exact ⟨rfl, hy_ch, ⟨z, hzy, hzB⟩⟩) (by omega)) hzy
          omega
  obtain ⟨j_end, hj_lt, hj_end_lt, hΨ_end, r_end, hr_end_act, hzr_end, hr_end_le⟩ := hstep2
  refine ⟨j₁, j_end, hj_lt, hj_end_lt,
    by linarith [hstep1.1, hΨ_end, hdrop, P.hδ_V_c₀, P.hδ_err_c₀, P.hδ_mono_c₀, P.hc₀_pos],
    fun j hj ↦ ?_⟩
  obtain ⟨hj_ge, hj_lt_end⟩ := Finset.mem_Ico.mp hj
  obtain ⟨r, hr_act, hzr, hr_le, _⟩ := P.activeFin_ancestor hn hC_Riesz H hK hE hdiam hRiesz hR₀
    Hlim hr_end_act hzr_end (j + 1) hj_lt_end
  have hk'_lt_r := hj₁_max (j + 1) (by omega) (by omega) r hr_act hzr
  exact ⟨r, hr_act, hzr, Finset.mem_Ico.mpr ⟨by omega, hk'_lt_r⟩⟩

/-- Sharp bounded-overlap packing inequality for `stopNFCubes`: the non-flat children of
flat-good cubes below scale `N`. -/
lemma sum_measure_stopNF_le {R₀ : ℝ} (hR₀ : R₀ ∈ Set.Icc (2 : ℝ) (5 / 2)) (N : ℕ) :
    ∑ q ∈ stopNFCubes P hn hC_Riesz H (by rw [hK]; exact inter_subset_left) hE hdiam hRiesz
        R₀ N, μH[n] (H.cube q.1 q.2) ≤
      ENNReal.ofReal (P.KOv * P.U₀) * μH[n] (E ∩ Metric.closedBall 0 3) +
      ENNReal.ofReal (P.KOv * (2 * P.δV + 5 * P.δErr + P.δMono)) *
        (∑ p ∈ P.finFlat hn hC_Riesz H (by rw [hK]; exact inter_subset_left) hE hdiam hRiesz
          R₀ (N + 2 * P.m₀), μH[n] (H.cube p.1 p.2)) +
      ENNReal.ofReal (P.KOv * P.δMono) *
        (∑ p ∈ P.finNonFlat hn hC_Riesz H (by rw [hK]; exact inter_subset_left) hE hdiam hRiesz
          R₀ (N + 2 * P.m₀), μH[n] (H.cube p.1 p.2)) +
      ENNReal.ofReal (P.KOv * P.U₀) *
        (∑ p ∈ P.finBad hn hC_Riesz H (by rw [hK]; exact inter_subset_left) hE hdiam hRiesz
          R₀ (N + 2 * P.m₀), μH[n] (H.cube p.1 p.2)) := by
  have hKE : K ⊆ E := by rw [hK]; exact inter_subset_left
  classical
  set Hlim : ℕ := N + 2 * P.m₀
  set StopNF := stopNFCubes P hn hC_Riesz H hKE hE hdiam hRiesz R₀ N
  have hsp := P.coronaLayer_spec hn hC_Riesz H hK hE hdiam hRiesz hR₀
  have hmb_N := P.mem_finCubesBelow_iff hn hC_Riesz H hK hE hdiam hRiesz hR₀ N
  have hact_iff := P.mem_activeFin_iff hn hC_Riesz H hK hE hdiam hRiesz hR₀ Hlim
  set Ψ := P.coronaPot hn hC_Riesz H hKE hE hdiam hRiesz R₀ Hlim
  have hex_bad : ∀ q : ℕ × EuclideanSpace ℝ (Fin (n + 1)),
      ∃ x_bad : EuclideanSpace ℝ (Fin (n + 1)), q ∈ StopNF →
        x_bad ∈ E ∧ dist x_bad q.2 ≤ 14 * tenScale q.1 ∧
        (∀ z ∈ E ∩ Metric.ball x_bad ((P.ε₂ / 6) * tenScale q.1),
          z ∈ Metric.ball 0 R₀ ∧ P.c₀ - 5 * P.δErr ≤
            scaleJumpAmp n E P.ρ₁ P.U₀ q.1 z - scaleJumpAmp n E P.ρ₁ P.U₀ (q.1 + P.m₀) z) ∧
        μH[n] (H.cube q.1 q.2) ≤
          ENNReal.ofReal P.CRatio * μH[n] (E ∩ Metric.ball x_bad ((P.ε₂ / 6) * tenScale q.1)) := by
    intro q; by_cases hq : q ∈ StopNF
    · obtain ⟨hq_nf, p, hp_ff, hq_ch⟩ :=
        (mem_stopNFCubes_iff P hn hC_Riesz H hKE hE hdiam hRiesz R₀ N q).mp hq
      obtain ⟨_, j_p, hpL⟩ := (hmb_N p).mp
        ((P.mem_finFlat_iff hn hC_Riesz H hKE hE hdiam hRiesz R₀ N p).mp hp_ff).1
      have hp_sp := (hsp j_p).1 p hpL
      have hp_fg := ((P.mem_finFlat_iff hn hC_Riesz H hKE hE hdiam hRiesz R₀ N p).mp hp_ff).2
      rw [P.stepChildren_of_flatGood hn hC_Riesz H hKE hE hdiam hRiesz (by omega) hp_sp.2.1
        hp_fg] at hq_ch
      obtain ⟨x_bad, h1, h2, h3, h4⟩ := P.stop_nf_dropBall hn hC_Riesz H hK hE hdiam hRiesz
        (by omega) hp_sp.2.1 hp_fg hq_ch
        ((P.mem_finNonFlat_iff hn hC_Riesz H hKE hE hdiam hRiesz R₀ N q).mp hq_nf).2
      exact ⟨x_bad, fun _ ↦ ⟨h1, h2, h3, h4⟩⟩
    · exact ⟨0, fun habs ↦ (hq habs).elim⟩
  choose x_bad hx_bad using hex_bad
  let B_bad : ℕ × EuclideanSpace ℝ (Fin (n + 1)) → Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    fun q ↦ Metric.ball (x_bad q) ((P.ε₂ / 6) * tenScale q.1)
  let down : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → ℝ≥0∞ :=
    fun j z ↦ ENNReal.ofReal (max 0 (Ψ j z - Ψ (j + 1) z))
  let up : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → ℝ≥0∞ :=
    fun j z ↦ ENNReal.ofReal (max 0 (Ψ (j + 1) z - Ψ j z))
  have hpt : ∀ z ∈ E ∩ Metric.closedBall 0 3,
      ENNReal.ofReal (P.c₀ / 2) * ∑ q ∈ StopNF, (B_bad q).indicator (fun _ ↦ (1 : ℝ≥0∞)) z ≤
        ENNReal.ofReal (2 * (P.m₀ : ℝ) * (33 : ℝ) ^ (n + 1)) *
          ∑ j ∈ Finset.range Hlim, down j z := fun z ⟨hzE, _⟩ ↦ by
    let hit : ℕ × EuclideanSpace ℝ (Fin (n + 1)) → ℕ → Prop := fun q j ↦
      z ∈ B_bad q ∧ ∃ r ∈ P.activeFin hn hC_Riesz H hKE hE hdiam hRiesz R₀ Hlim (j + 1),
        z ∈ H.cube r.1 r.2 ∧ q.1 ∈ Finset.Ico (r.1 - 2 * P.m₀) r.1
    have hq_le : ∀ q ∈ StopNF,
        ENNReal.ofReal (P.c₀ / 2) * (B_bad q).indicator (fun _ ↦ (1 : ℝ≥0∞)) z ≤
          ∑ j ∈ Finset.range Hlim, (if hit q j then (1 : ℝ≥0∞) else 0) * down j z := fun q hq ↦ by
      by_cases hzB : z ∈ B_bad q
      · rw [Set.indicator_of_mem hzB, mul_one]
        obtain ⟨hq_lt, jq, hqL⟩ := (hmb_N q).mp
          ((P.mem_finNonFlat_iff hn hC_Riesz H hKE hE hdiam hRiesz R₀ N q).mp
            (Finset.mem_filter.mp hq).1).1
        have hq_sp := (hsp jq).1 q hqL
        obtain ⟨hzR₀, hdrop⟩ := (hx_bad q hq).2.2.1 z ⟨hzE, hzB⟩
        obtain ⟨j₁, j_end, hj_lt, hj_end_lt, hΨ_drop, hcov⟩ := stop_nf_drop_interval P hn hC_Riesz
          H hK hE hdiam hRiesz hR₀ N q.1 (by omega) hq_lt hzE hzR₀ hdrop
        calc ENNReal.ofReal (P.c₀ / 2)
            ≤ ENNReal.ofReal (∑ j ∈ Finset.Ico j₁ j_end, max 0 (Ψ j z - Ψ (j + 1) z)) :=
              ENNReal.ofReal_le_ofReal (hΨ_drop.trans
                (sub_le_sum_Ico_max (fun j ↦ Ψ j z) hj_lt.le))
          _ = ∑ j ∈ Finset.Ico j₁ j_end, down j z :=
              ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ le_max_left _ _
          _ = ∑ j ∈ Finset.Ico j₁ j_end, (if hit q j then (1 : ℝ≥0∞) else 0) * down j z :=
              Finset.sum_congr rfl fun j hj ↦ by
                have hhit : hit q j := ⟨hzB, hcov j hj⟩; simp only [hhit, ite_true, one_mul]
          _ ≤ ∑ j ∈ Finset.range Hlim, (if hit q j then (1 : ℝ≥0∞) else 0) * down j z :=
              Finset.sum_le_sum_of_subset fun j hj ↦
                Finset.mem_range.mpr ((Finset.mem_Ico.mp hj).2.trans hj_end_lt)
      · rw [Set.indicator_of_notMem hzB, mul_zero]; exact zero_le
    have hov : ∀ j ∈ Finset.range Hlim,
        (∑ q ∈ StopNF, if hit q j then (1 : ℝ≥0∞) else 0) ≤
          ENNReal.ofReal (2 * (P.m₀ : ℝ) * (33 : ℝ) ^ (n + 1)) := fun j _ ↦ by
      by_cases hzU : z ∈ P.activeUnion hn hC_Riesz H hKE hE hdiam hRiesz R₀ Hlim (j + 1)
      · obtain ⟨r₀, hr₀_act, hzr₀⟩ := (P.mem_activeUnion ..).mp hzU
        let I := Finset.Ico (r₀.1 - 2 * P.m₀) r₀.1
        let fiber : ℕ → Finset (ℕ × EuclideanSpace ℝ (Fin (n + 1))) :=
          fun k ↦ StopNF.filter fun q ↦ q.1 = k
        have hfib_disj : (↑I : Set ℕ).PairwiseDisjoint fiber := fun k₁ _ k₂ _ hne ↦
          Finset.disjoint_left.mpr fun q h1 h2 ↦
            hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        have hsub : StopNF.filter (fun q ↦ hit q j) ⊆ I.biUnion fiber := fun q hq ↦ by
          obtain ⟨hqS, _, r, hr_act, hzr, hqI⟩ := Finset.mem_filter.mp hq
          have hreq : r = r₀ := by
            by_contra hne
            exact Set.disjoint_left.mp ((hsp (j + 1)).2 ((hact_iff (j + 1) r).mp hr_act).2
              ((hact_iff (j + 1) r₀).mp hr₀_act).2 hne) hzr hzr₀
          rw [hreq] at hqI
          exact Finset.mem_biUnion.mpr ⟨q.1, hqI, Finset.mem_filter.mpr ⟨hqS, rfl⟩⟩
        have hfib_le : ∀ k ∈ I, ∑ q ∈ fiber k, (if hit q j then (1 : ℝ≥0∞) else 0) ≤
            ENNReal.ofReal ((33 : ℝ) ^ (n + 1)) := fun k _ ↦ by
          let Sk : Finset (EuclideanSpace ℝ (Fin (n + 1))) := (fiber k).image Prod.snd
          have hSk_sub : Sk ⊆ H.net k := fun x hx ↦ by
            obtain ⟨q, hqf, rfl⟩ := Finset.mem_image.mp hx
            obtain ⟨hqS, hqk⟩ := Finset.mem_filter.mp hqf
            obtain ⟨_, jq, hqL⟩ := (hmb_N q).mp
              ((P.mem_finNonFlat_iff hn hC_Riesz H hKE hE hdiam hRiesz R₀ N q).mp
                (Finset.mem_filter.mp hqS).1).1
            exact hqk ▸ ((hsp jq).1 q hqL).2.1
          have hε₂_le : P.ε₂ ≤ 1 := by
            have := P.hε_slab_bound.trans (min_le_left _ _); linarith [P.hε₂_eq]
          refine le_trans ?_ (sum_indicator_dropBall_le H k Sk hSk_sub (fun x ↦ x_bad (k, x))
            (fun x hx ↦ by
              obtain ⟨q, hqf, rfl⟩ := Finset.mem_image.mp hx
              obtain ⟨hqS, hqk⟩ := Finset.mem_filter.mp hqf
              rw [show (k, q.2) = q from Prod.ext hqk.symm rfl]; exact hqk ▸ (hx_bad q hqS).2.1)
            (by nlinarith [tenScale_pos k, P.hε₂_pos]) z)
          rw [Finset.sum_image (fun a ha b hb hab ↦ Prod.ext
            ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) hab)]
          refine Finset.sum_le_sum fun q hqf ↦ ?_
          have hqk : q.1 = k := (Finset.mem_filter.mp hqf).2
          have hpair : (k, q.2) = q := Prod.ext hqk.symm rfl
          by_cases hh : hit q j
          · have hzBq : z ∈ Metric.ball (x_bad (k, q.2)) (tenScale k) := Metric.mem_ball.mpr (by
              rw [hpair]
              exact lt_of_lt_of_le (Metric.mem_ball.mp hh.1)
                (by rw [hqk]; nlinarith [tenScale_pos k, P.hε₂_pos, hε₂_le]))
            simp [hh, hzBq]
          · simp [hh]
        have hI_card : (I.card : ℝ) ≤ 2 * (P.m₀ : ℝ) := by
          exact_mod_cast (show I.card ≤ 2 * P.m₀ by rw [Nat.card_Ico]; omega)
        refine ((Finset.sum_filter _ _).symm.trans_le ((Finset.sum_congr rfl fun q hq ↦ by
          simp [(Finset.mem_filter.mp hq).2]).trans_le (Finset.sum_le_sum_of_subset hsub))).trans
            ((Finset.sum_biUnion hfib_disj).trans_le ((Finset.sum_le_sum hfib_le).trans ?_))
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (by gcongr)
      · rw [Finset.sum_eq_zero fun q _ ↦ by
          have hnh : ¬ hit q j := fun ⟨_, r, hr_act, hzr, _⟩ ↦ hzU (mem_biUnion hr_act hzr)
          simp [hnh]]; exact zero_le
    refine ((Finset.mul_sum _ _ _).trans_le (Finset.sum_le_sum hq_le)).trans ?_
    rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul]
    exact (Finset.sum_le_sum fun j hj ↦ mul_le_mul_left (hov j hj) _).trans_eq
      (Finset.mul_sum _ _ _).symm
  have hdown_m : ∀ j, Measurable (down j) := fun j ↦ ENNReal.measurable_ofReal.comp
    (measurable_const.max ((P.measurable_coronaPot hn hC_Riesz H hKE hE hdiam hRiesz R₀ Hlim j).sub
      (P.measurable_coronaPot hn hC_Riesz H hKE hE hdiam hRiesz R₀ Hlim (j + 1))))
  have hup_m : ∀ j, Measurable (up j) := fun j ↦ ENNReal.measurable_ofReal.comp
    (measurable_const.max
      ((P.measurable_coronaPot hn hC_Riesz H hKE hE hdiam hRiesz R₀ Hlim (j + 1)).sub
        (P.measurable_coronaPot hn hC_Riesz H hKE hE hdiam hRiesz R₀ Hlim j)))
  have htel : ∀ z, ∑ j ∈ Finset.range Hlim, down j z ≤
      ENNReal.ofReal P.U₀ + ∑ j ∈ Finset.range Hlim, up j z := fun z ↦ by
    have h0 := (P.coronaPot_bounds hn hC_Riesz H hK hE hdiam hRiesz hR₀ Hlim 0 z).2
    have hm := (P.coronaPot_bounds hn hC_Riesz H hK hE hdiam hRiesz hR₀ Hlim Hlim z).1
    dsimp only [down, up]
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ le_max_left _ _,
      ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ le_max_left _ _,
      ← ENNReal.ofReal_add (by linarith [P.hU₀_ge]) (Finset.sum_nonneg fun _ _ ↦ le_max_left _ _)]
    exact ENNReal.ofReal_le_ofReal (sum_max_sub_le (fun j ↦ Ψ j z) Hlim h0 hm)
  have hint_lhs : ∫⁻ z in E ∩ Metric.closedBall 0 3,
      ENNReal.ofReal (P.c₀ / 2) * ∑ q ∈ StopNF, (B_bad q).indicator (fun _ ↦ (1 : ℝ≥0∞)) z
        ∂μH[n] = ENNReal.ofReal (P.c₀ / 2) * ∑ q ∈ StopNF, μH[n] (E ∩ B_bad q) := by
    rw [lintegral_const_mul _ (Finset.measurable_sum _ fun _ _ ↦
        measurable_const.indicator Metric.isOpen_ball.measurableSet),
      lintegral_finsetSum _ fun _ _ ↦ measurable_const.indicator Metric.isOpen_ball.measurableSet]
    refine congrArg _ (Finset.sum_congr rfl fun q hq ↦ ?_)
    rw [lintegral_indicator_const Metric.isOpen_ball.measurableSet, one_mul,
      Measure.restrict_apply Metric.isOpen_ball.measurableSet]
    congr 1; ext z; refine ⟨fun ⟨hb, he, _⟩ ↦ ⟨he, hb⟩, fun ⟨he, hb⟩ ↦
      ⟨hb, he, Metric.mem_closedBall.mpr
        (by linarith [Metric.mem_ball.mp ((hx_bad q hq).2.2.1 z ⟨he, hb⟩).1, hR₀.2])⟩⟩
  have hCR_nn : 0 ≤ P.CRatio := by rw [P.hC_ratio_eq]; have := P.hε₂_pos; positivity
  have h2c_nn : 0 ≤ 2 / P.c₀ := by have := P.hc₀_pos; positivity
  have h_ko : ENNReal.ofReal (P.CRatio * (2 / P.c₀)) *
      ENNReal.ofReal (2 * (P.m₀ : ℝ) * (33 : ℝ) ^ (n + 1)) = ENNReal.ofReal P.KOv := by
    rw [← ENNReal.ofReal_mul (mul_nonneg hCR_nn h2c_nn), P.hK_ov_eq]; congr 1; ring
  have hB_le : ENNReal.ofReal (P.c₀ / 2) * ∑ q ∈ StopNF, μH[n] (E ∩ B_bad q) ≤
      ENNReal.ofReal (2 * (P.m₀ : ℝ) * (33 : ℝ) ^ (n + 1)) *
        (ENNReal.ofReal P.U₀ * μH[n] (E ∩ Metric.closedBall 0 3) +
          ∑ j ∈ Finset.range Hlim, ∫⁻ z in E ∩ Metric.closedBall 0 3, up j z ∂μH[n]) := by
    rw [← hint_lhs]
    refine (setLIntegral_mono' (hE.isClosed.measurableSet.inter
      Metric.isClosed_closedBall.measurableSet) hpt).trans ?_
    rw [lintegral_const_mul _ (Finset.measurable_sum _ fun j _ ↦ hdown_m j),
      ← lintegral_finsetSum _ fun j _ ↦ hup_m j, ← setLIntegral_const,
      ← lintegral_add_left measurable_const]
    exact mul_le_mul_right (lintegral_mono htel) _
  refine ((Finset.sum_le_sum fun q hq ↦ (hx_bad q hq).2.2.2).trans_eq (by
    rw [← Finset.mul_sum, ← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg hCR_nn h2c_nn)]
    congr 2; field_simp [P.hc₀_pos.ne'])).trans (((mul_le_mul_right hB_le _).trans_eq
      (by rw [← mul_assoc, h_ko])).trans ((mul_le_mul_right (add_le_add_right
        (P.coronaPot_upward_sum_le hn hC_Riesz H hK hE hdiam hRiesz hR₀ Hlim) _) _).trans_eq ?_))
  simp only [mul_add, ← mul_assoc, ← ENNReal.ofReal_mul P.hK_ov_pos.le]
  rw [← add_assoc, ← add_assoc]

/-- Parameterized bounded-overlap packing inequality for `stopNFCubes` with arbitrary upper bounds
`cF` and `cN` on the flat and non-flat overlap coefficients. -/
lemma sum_measure_stopNF_le_of_le {R₀ : ℝ} (hR₀ : R₀ ∈ Set.Icc (2 : ℝ) (5 / 2)) (N : ℕ)
    {cF cN : ℝ} (hcF : P.KOv * (2 * P.δV + 5 * P.δErr + P.δMono) ≤ cF)
    (hcN : P.KOv * P.δMono ≤ cN) :
    ∑ q ∈ stopNFCubes P hn hC_Riesz H (by rw [hK]; exact inter_subset_left) hE hdiam hRiesz
        R₀ N, μH[n] (H.cube q.1 q.2) ≤
      ENNReal.ofReal (P.KOv * P.U₀) * μH[n] (E ∩ Metric.closedBall 0 3) +
      ENNReal.ofReal cF *
        (∑ p ∈ P.finFlat hn hC_Riesz H (by rw [hK]; exact inter_subset_left) hE hdiam hRiesz
          R₀ (N + 2 * P.m₀), μH[n] (H.cube p.1 p.2)) +
      ENNReal.ofReal cN *
        (∑ p ∈ P.finNonFlat hn hC_Riesz H (by rw [hK]; exact inter_subset_left) hE hdiam hRiesz
          R₀ (N + 2 * P.m₀), μH[n] (H.cube p.1 p.2)) +
      ENNReal.ofReal (P.KOv * P.U₀) *
        (∑ p ∈ P.finBad hn hC_Riesz H (by rw [hK]; exact inter_subset_left) hE hdiam hRiesz
          R₀ (N + 2 * P.m₀), μH[n] (H.cube p.1 p.2)) :=
  (sum_measure_stopNF_le P hn hC_Riesz H hK hE hdiam hRiesz hR₀ N).trans
    (add_le_add (add_le_add (add_le_add le_rfl
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal hcF) _))
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal hcN) _)) le_rfl)

/-- Scale-shift bound: cubes in `finCubesBelow (N + M)` with scale `≥ N` have total measure at
most `M * μH[n] (E ∩ closedBall 0 3)` because cubes at each fixed scale are pairwise disjoint. -/
private lemma sum_measure_finCubesBelow_Ico_le {R₀ : ℝ} (hR₀ : R₀ ∈ Set.Icc (2 : ℝ) (5 / 2))
    (N M : ℕ) :
    ∑ p ∈ (P.finCubesBelow hn hC_Riesz H (by rw [hK]; exact inter_subset_left) hE hdiam hRiesz
        R₀ (N + M)).filter (fun p ↦ N ≤ p.1), μH[n] (H.cube p.1 p.2) ≤
      ENNReal.ofReal (M : ℝ) * μH[n] (E ∩ Metric.closedBall 0 3) := by
  have hKE : K ⊆ E := by rw [hK]; exact inter_subset_left
  have hsp := P.coronaLayer_spec hn hC_Riesz H hK hE hdiam hRiesz hR₀
  have hmb := P.mem_finCubesBelow_iff hn hC_Riesz H hK hE hdiam hRiesz hR₀ (N + M)
  set S := (P.finCubesBelow hn hC_Riesz H hKE hE hdiam hRiesz R₀ (N + M)).filter fun p ↦ N ≤ p.1
  let F : ℕ → Finset (ℕ × EuclideanSpace ℝ (Fin (n + 1))) := fun k ↦ S.filter fun p ↦ p.1 = k
  have hF_disj : (↑(Finset.Ico N (N + M)) : Set ℕ).PairwiseDisjoint F := fun k₁ _ k₂ _ hne ↦
    Finset.disjoint_left.mpr fun p h1 h2 ↦
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hsub : S ⊆ (Finset.Ico N (N + M)).biUnion F := fun p hp ↦ Finset.mem_biUnion.mpr
    ⟨p.1, Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hp).2,
      ((hmb p).mp (Finset.mem_filter.mp hp).1).1⟩, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
  have hfib : ∀ k ∈ Finset.Ico N (N + M),
      ∑ p ∈ F k, μH[n] (H.cube p.1 p.2) ≤ μH[n] (E ∩ Metric.closedBall 0 3) := fun k _ ↦ by
    rw [← measure_biUnion_finset (fun p₁ h1 p₂ h2 hne ↦ by
        have hk1 : p₁.1 = k := (Finset.mem_filter.mp h1).2
        have hk2 : p₂.1 = k := (Finset.mem_filter.mp h2).2
        obtain ⟨_, j₁, hp₁L⟩ := (hmb p₁).mp (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1
        obtain ⟨_, j₂, hp₂L⟩ := (hmb p₂).mp (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1
        simpa only [Function.onFun, hk1, hk2] using H.pairwiseDisjoint_cube k
          (hk1 ▸ ((hsp j₁).1 p₁ hp₁L).2.1) (hk2 ▸ ((hsp j₂).1 p₂ hp₂L).2.1)
          (fun h ↦ hne (Prod.ext (hk1.trans hk2.symm) h)))
      fun p _ ↦ H.measurableSet_cube p.1 p.2]
    refine measure_mono (iUnion₂_subset fun p hp ↦ ?_)
    obtain ⟨_, j, hpL⟩ := (hmb p).mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
    exact ((hsp j).1 p hpL).2.2.2.2
  refine ((Finset.sum_le_sum_of_subset hsub).trans_eq (Finset.sum_biUnion hF_disj)).trans
    ((Finset.sum_le_sum hfib).trans_eq ?_)
  rw [Finset.sum_const, Nat.card_Ico, show N + M - N = M by omega, nsmul_eq_mul,
    ENNReal.ofReal_natCast]

/-- Sharp non-flat packing inequality (`SN(N)`): every non-flat cube below scale `N`
comes from layer `0`, a non-flat stopping cube of a flat-good parent (`stopNFCubes`), an
`escapeFinset` child of a non-flat parent (bounded by `1 / 8`), or a child of a bad parent. -/
theorem sum_measure_finNonFlat_le {R₀ : ℝ} (hR₀ : R₀ ∈ Set.Icc (2 : ℝ) (5 / 2)) (N : ℕ) :
    ∑ p ∈ P.finNonFlat hn hC_Riesz H (by rw [hK]; exact inter_subset_left) hE hdiam hRiesz R₀ N,
        μH[n] (H.cube p.1 p.2) ≤
      ENNReal.ofReal (1 + P.KOv * P.U₀ + 2 * (P.m₀ : ℝ) *
          (P.KOv * (2 * P.δV + 5 * P.δErr + P.δMono) + P.KOv * P.δMono)) *
        μH[n] (E ∩ Metric.closedBall 0 3) +
      ENNReal.ofReal (P.KOv * (2 * P.δV + 5 * P.δErr + P.δMono)) *
        ∑ p ∈ P.finFlat hn hC_Riesz H (by rw [hK]; exact inter_subset_left) hE hdiam hRiesz R₀ N,
          μH[n] (H.cube p.1 p.2) +
      ENNReal.ofReal (1 / 8 + P.KOv * P.δMono) *
        ∑ p ∈ P.finNonFlat hn hC_Riesz H (by rw [hK]; exact inter_subset_left) hE hdiam hRiesz
          R₀ N, μH[n] (H.cube p.1 p.2) +
      ∑ p ∈ P.finBad hn hC_Riesz H (by rw [hK]; exact inter_subset_left) hE hdiam hRiesz R₀ N,
        μH[n] (H.cube p.1 p.2) +
      ENNReal.ofReal (P.KOv * P.U₀) *
        ∑ p ∈ P.finBad hn hC_Riesz H (by rw [hK]; exact inter_subset_left) hE hdiam hRiesz
          R₀ (N + 2 * P.m₀), μH[n] (H.cube p.1 p.2) := by
  set cF : ℝ := P.KOv * (2 * P.δV + 5 * P.δErr + P.δMono)
  set cN : ℝ := P.KOv * P.δMono
  have hKE : K ⊆ E := by rw [hK]; exact inter_subset_left
  set FF := P.finFlat hn hC_Riesz H hKE hE hdiam hRiesz R₀ N
  set SN_F := P.finNonFlat hn hC_Riesz H hKE hE hdiam hRiesz R₀ N
  set FN := SN_F
  set FB := P.finBad hn hC_Riesz H hKE hE hdiam hRiesz R₀ N
  set SF := ∑ p ∈ FF, μH[n] (H.cube p.1 p.2)
  set SN := ∑ p ∈ FN, μH[n] (H.cube p.1 p.2)
  set SB := ∑ p ∈ FB, μH[n] (H.cube p.1 p.2)
  set SB_H := ∑ p ∈ P.finBad hn hC_Riesz H hKE hE hdiam hRiesz R₀ (N + 2 * P.m₀),
    μH[n] (H.cube p.1 p.2)
  classical
  have hKcl : IsClosed K := by rw [hK]; exact hE.isClosed.inter Metric.isClosed_closedBall
  have hsp := P.coronaLayer_spec hn hC_Riesz H hK hE hdiam hRiesz hR₀
  have hmb := P.mem_finCubesBelow_iff hn hC_Riesz H hK hE hdiam hRiesz hR₀ N
  have hmb_H := P.mem_finCubesBelow_iff hn hC_Riesz H hK hE hdiam hRiesz hR₀ (N + 2 * P.m₀)
  let N0 := FN.filter fun p ↦ p ∈ P.coronaLayer hn hC_Riesz H hKE hE hdiam hRiesz R₀ 0
  let StopNF := stopNFCubes P hn hC_Riesz H hKE hE hdiam hRiesz R₀ N
  let chOf : ℕ × EuclideanSpace ℝ (Fin (n + 1)) → Finset (ℕ × EuclideanSpace ℝ (Fin (n + 1))) :=
    fun p ↦ FN.filter fun q ↦ q ∈ P.stepChildren hn hC_Riesz H hKE hE hdiam hRiesz R₀ p
  have hcF_nn : 0 ≤ cF := mul_nonneg P.hK_ov_pos.le (by
    have := P.hδ_V_pos; have := P.hδ_err_pos; have := P.hδ_mono_pos; positivity)
  have hcN_nn : 0 ≤ cN := mul_nonneg P.hK_ov_pos.le P.hδ_mono_pos.le
  have hch_disj : ∀ {S : Finset (ℕ × EuclideanSpace ℝ (Fin (n + 1)))},
      S ⊆ P.finCubesBelow hn hC_Riesz H hKE hE hdiam hRiesz R₀ N →
      (↑S : Set (ℕ × EuclideanSpace ℝ (Fin (n + 1)))).PairwiseDisjoint chOf := by
    intro S hS p₁ hp1 p₂ hp2 hne; refine Finset.disjoint_left.mpr fun q hq1 hq2 ↦ hne ?_
    obtain ⟨_, j₁, hp₁L⟩ := (hmb p₁).mp (hS (Finset.mem_coe.mp hp1))
    obtain ⟨_, j₂, hp₂L⟩ := (hmb p₂).mp (hS (Finset.mem_coe.mp hp2))
    have hj_eq : j₁ = j₂ := by
      by_contra hjne
      exact Set.disjoint_left.mp (P.coronaLayer_disjoint hn hC_Riesz H hK hE hdiam hRiesz hR₀
        (Nat.succ_ne_succ_iff.mpr hjne)) (mem_biUnion hp₁L (Finset.mem_filter.mp hq1).2)
        (mem_biUnion hp₂L (Finset.mem_filter.mp hq2).2)
    subst hj_eq
    have hp₁_sp := (hsp j₁).1 p₁ hp₁L; have hp₂_sp := (hsp j₁).1 p₂ hp₂L
    have hcs1 := (P.stepChildren_spec hn hC_Riesz H hKcl hKE hE hdiam hRiesz R₀
      (by omega) hp₁_sp.2.1).1 q (Finset.mem_filter.mp hq1).2
    have hcs2 := (P.stepChildren_spec hn hC_Riesz H hKcl hKE hE hdiam hRiesz R₀
      (by omega) hp₂_sp.2.1).1 q (Finset.mem_filter.mp hq2).2
    by_contra hpne; obtain ⟨z, hz⟩ := hcs1.2.2.2
    exact Set.disjoint_left.mp ((hsp j₁).2 hp₁L hp₂L hpne) (hcs1.2.2.1 hz.1) (hcs2.2.2.1 hz.1)
  have hcov : FN ⊆ N0 ∪ (StopNF ∪ (FN.biUnion chOf ∪ FB.biUnion chOf)) := fun q hq ↦ by
    obtain ⟨hq1, j, hqj⟩ := (hmb q).mp (Finset.mem_filter.mp hq).1
    cases j with
    | zero => exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq, hqj⟩)
    | succ j =>
      obtain ⟨p, hpL, hq_ch⟩ := mem_iUnion₂.mp hqj
      have hp_sp := (hsp j).1 p hpL
      have hcs := (P.stepChildren_spec hn hC_Riesz H hKcl hKE hE hdiam hRiesz R₀
        (by omega) hp_sp.2.1).1 q hq_ch
      have hp_below := (hmb p).mpr ⟨hcs.1.trans hq1, j, hpL⟩
      by_cases hfg : P.IsFlatGood E R₀ p.1 p.2
      · exact Finset.mem_union_right _ (Finset.mem_union_left _
          ((mem_stopNFCubes_iff P hn hC_Riesz H hKE hE hdiam hRiesz R₀ N q).mpr ⟨hq, p,
            (P.mem_finFlat_iff hn hC_Riesz H hKE hE hdiam hRiesz R₀ N p).mpr ⟨hp_below, hfg⟩,
            hq_ch⟩))
      · by_cases hbd : P.IsBad E R₀ p.1 p.2
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨p, (P.mem_finBad_iff hn hC_Riesz H hKE hE hdiam hRiesz R₀ N
              p).mpr ⟨hp_below, hbd⟩, Finset.mem_filter.mpr ⟨hq, hq_ch⟩⟩)))
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_biUnion.mpr ⟨p, (P.mem_finNonFlat_iff hn hC_Riesz H hKE hE hdiam hRiesz R₀ N
              p).mpr ⟨hp_below, hbd, hfg⟩, Finset.mem_filter.mpr ⟨hq, hq_ch⟩⟩)))
  have hN0_le : ∑ p ∈ N0, μH[n] (H.cube p.1 p.2) ≤ μH[n] (E ∩ Metric.closedBall 0 3) := by
    rw [← measure_biUnion_finset (fun p₁ h1 p₂ h2 hne ↦
        (hsp 0).2 (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2 hne)
      fun p _ ↦ H.measurableSet_cube p.1 p.2]
    exact measure_mono (iUnion₂_subset fun p hp ↦
      ((hsp 0).1 p (Finset.mem_filter.mp hp).2).2.2.2.2)
  have hshift :=
    sum_measure_finCubesBelow_Ico_le P hn hC_Riesz H hK hE hdiam hRiesz hR₀ N (2 * P.m₀)
  have hshift_sub : ∀ (A B : Finset (ℕ × EuclideanSpace ℝ (Fin (n + 1)))),
      (∀ p ∈ A, p ∈ P.finCubesBelow hn hC_Riesz H hKE hE hdiam hRiesz R₀ (N + 2 * P.m₀) ∧
        (p.1 < N → p ∈ B)) →
      ∑ p ∈ A, μH[n] (H.cube p.1 p.2) ≤ (∑ p ∈ B, μH[n] (H.cube p.1 p.2)) +
        ENNReal.ofReal ((2 * P.m₀ : ℕ) : ℝ) * μH[n] (E ∩ Metric.closedBall 0 3) := fun A B hAB ↦
    (Finset.sum_le_sum_of_subset fun p hp ↦ by
      by_cases hlt : p.1 < N
      · exact Finset.mem_union_left _ ((hAB p hp).2 hlt)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨(hAB p hp).1, Nat.le_of_not_lt hlt⟩)
      ).trans ((le_self_add.trans_eq Finset.sum_union_inter).trans (add_le_add_right hshift _))
  have hSF_shift := hshift_sub _ FF fun p hp ↦ by
    have hp_p := (P.mem_finFlat_iff hn hC_Riesz H hKE hE hdiam hRiesz R₀ (N + 2 * P.m₀) p).mp hp
    refine ⟨hp_p.1, fun hlt ↦ ?_⟩; obtain ⟨_, j, hpL⟩ := (hmb_H p).mp hp_p.1
    exact (P.mem_finFlat_iff hn hC_Riesz H hKE hE hdiam hRiesz R₀ N p).mpr
      ⟨(hmb p).mpr ⟨hlt, j, hpL⟩, hp_p.2⟩
  have hSN_shift := hshift_sub _ FN fun p hp ↦ by
    have hp_p := (P.mem_finNonFlat_iff hn hC_Riesz H hKE hE hdiam hRiesz R₀ (N + 2 * P.m₀) p).mp hp
    refine ⟨hp_p.1, fun hlt ↦ ?_⟩; obtain ⟨_, j, hpL⟩ := (hmb_H p).mp hp_p.1
    exact (P.mem_finNonFlat_iff hn hC_Riesz H hKE hE hdiam hRiesz R₀ N p).mpr
      ⟨(hmb p).mpr ⟨hlt, j, hpL⟩, hp_p.2⟩
  have hU₀ : 0 ≤ P.U₀ := by linarith [P.hU₀_ge]
  have hStopNF_le : ∑ q ∈ StopNF, μH[n] (H.cube q.1 q.2) ≤
      ENNReal.ofReal (P.KOv * P.U₀ + 2 * (P.m₀ : ℝ) * (cF + cN)) *
        μH[n] (E ∩ Metric.closedBall 0 3) +
      ENNReal.ofReal cF * SF + ENNReal.ofReal cN * SN + ENNReal.ofReal (P.KOv * P.U₀) * SB_H := by
    refine ((sum_measure_stopNF_le_of_le P hn hC_Riesz H hK hE hdiam hRiesz hR₀ N
        le_rfl le_rfl).trans
      (add_le_add (add_le_add (add_le_add le_rfl (mul_le_mul_right hSF_shift _))
        (mul_le_mul_right hSN_shift _)) le_rfl)).trans_eq ?_
    have h2m : ((2 * P.m₀ : ℕ) : ℝ) = 2 * (P.m₀ : ℝ) := by push_cast; ring
    rw [mul_add (ENNReal.ofReal cF), mul_add (ENNReal.ofReal cN), h2m,
      ← mul_assoc (ENNReal.ofReal cF), ← mul_assoc (ENNReal.ofReal cN),
      ← ENNReal.ofReal_mul hcF_nn, ← ENNReal.ofReal_mul hcN_nn,
      show ∀ a b c d e f : ℝ≥0∞, a + (b + c) + (d + e) + f = (a + c + e) + b + d + f from
        fun _ _ _ _ _ _ ↦ by ring,
      ← add_mul, ← add_mul, ← ENNReal.ofReal_add (mul_nonneg P.hK_ov_pos.le hU₀) (by positivity),
      ← ENNReal.ofReal_add (by have := mul_nonneg P.hK_ov_pos.le hU₀; positivity) (by positivity),
      show P.KOv * P.U₀ + cF * (2 * (P.m₀ : ℝ)) + cN * (2 * (P.m₀ : ℝ)) =
        P.KOv * P.U₀ + 2 * (P.m₀ : ℝ) * (cF + cN) by ring]
  have hFN_sum : ∑ p ∈ FN, ∑ q ∈ chOf p, μH[n] (H.cube q.1 q.2) ≤
      ENNReal.ofReal (1 / 8 : ℝ) * SN := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun p hp ↦ ?_
    have hp_pair := (P.mem_finNonFlat_iff hn hC_Riesz H hKE hE hdiam hRiesz R₀ N p).mp hp
    obtain ⟨_, jp, hpL⟩ := (hmb p).mp hp_pair.1
    have hp_sp := (hsp jp).1 p hpL
    have hcs := P.stepChildren_spec hn hC_Riesz H hKcl hKE hE hdiam hRiesz R₀ (by omega) hp_sp.2.1
    rw [← measure_biUnion_finset (fun q₁ h1 q₂ h2 hne ↦
        hcs.2 (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2 hne)
      fun q _ ↦ H.measurableSet_cube q.1 q.2]
    refine (measure_mono (iUnion₂_subset fun q hq ↦ ?_)).trans
      (P.measure_escape_nonFlat_le hn hC_Riesz H hK hE hdiam hRiesz (by omega) hp_sp.2.1
        hp_sp.2.2.1 hp_pair.2)
    have hq_ch := (Finset.mem_filter.mp hq).2
    rw [P.stepChildren_of_nonFlat hn hC_Riesz H hKE hE hdiam hRiesz (by omega) hp_sp.2.1
      hp_pair.2] at hq_ch
    refine subset_biUnion_of_mem (u := fun (r : ℕ × EuclideanSpace ℝ (Fin (n + 1))) ↦
      H.cube r.1 r.2) ?_
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hq_ch, decide_eq_true
      ((P.mem_finNonFlat_iff hn hC_Riesz H hKE hE hdiam hRiesz R₀ N q).mp
        (Finset.mem_filter.mp hq).1).2⟩)
  have hFB_sum : ∑ p ∈ FB, ∑ q ∈ chOf p, μH[n] (H.cube q.1 q.2) ≤ SB :=
    Finset.sum_le_sum fun p hp ↦ by
      obtain ⟨_, jp, hpL⟩ := (hmb p).mp (Finset.mem_filter.mp hp).1
      have hp_sp := (hsp jp).1 p hpL
      have hcs := P.stepChildren_spec hn hC_Riesz H hKcl hKE hE hdiam hRiesz R₀
        (by omega) hp_sp.2.1
      rw [← measure_biUnion_finset (fun q₁ h1 q₂ h2 hne ↦
          hcs.2 (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2 hne)
        fun q _ ↦ H.measurableSet_cube q.1 q.2]
      exact measure_mono (iUnion₂_subset fun q hq ↦ (hcs.1 q (Finset.mem_filter.mp hq).2).2.2.1)
  refine ((Finset.sum_le_sum_of_subset hcov).trans ((le_self_add.trans_eq
    Finset.sum_union_inter).trans (add_le_add_right ((le_self_add.trans_eq
      Finset.sum_union_inter).trans (add_le_add_right
        (le_self_add.trans_eq Finset.sum_union_inter) _)) _))).trans ?_
  rw [Finset.sum_biUnion (hch_disj fun p hp ↦
      ((P.mem_finNonFlat_iff hn hC_Riesz H hKE hE hdiam hRiesz R₀ N p).mp hp).1),
    Finset.sum_biUnion (hch_disj fun p hp ↦
      ((P.mem_finBad_iff hn hC_Riesz H hKE hE hdiam hRiesz R₀ N p).mp hp).1)]
  refine (add_le_add hN0_le (add_le_add hStopNF_le (add_le_add hFN_sum hFB_sum))).trans_eq ?_
  have h1 : μH[n] (E ∩ Metric.closedBall 0 3) + ENNReal.ofReal (P.KOv * P.U₀ + 2 * (P.m₀ : ℝ) *
      (cF + cN)) * μH[n] (E ∩ Metric.closedBall 0 3) = ENNReal.ofReal (1 + P.KOv * P.U₀ +
      2 * (P.m₀ : ℝ) * (cF + cN)) * μH[n] (E ∩ Metric.closedBall 0 3) := by
    conv_lhs => arg 1; rw [← one_mul (μH[n] _), ← ENNReal.ofReal_one]
    rw [← add_mul, ← ENNReal.ofReal_add zero_le_one
      (by have := mul_nonneg P.hK_ov_pos.le hU₀; positivity)]; congr 2; ring
  rw [show ∀ a b c d e f g : ℝ≥0∞, a + ((b + c + d + e) + (f + g)) =
      (a + b) + c + (f + d) + g + e from fun _ _ _ _ _ _ _ ↦ by ring, h1,
    show ENNReal.ofReal (1 / 8 : ℝ) * SN + ENNReal.ofReal cN * SN =
      ENNReal.ofReal (1 / 8 + cN) * SN by
      rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) hcN_nn]]

end FixedSet

/-- Universal Corona cube packing constant depending only on `(n, C, C_Riesz, P)`, derived from
`coupled_linear_system_add_le` with `a = 1 / 16`, `b = 1`,
`c = P.KOv * (2 * P.δV + 5 * P.δErr + P.δMono)`, and `d = 1 / 8 + P.KOv * P.δMono`. -/
@[expose] noncomputable def coronaPackConst {n : ℕ} {C : ℝ} (P : CoronaParams n C)
    (C_Riesz : ℝ) : ℝ :=
  let M_B3 : ℝ := ((5 : ℝ) ^ (n + 1) * (2 : ℝ) ^ n * C) * (4 : ℝ) ^ n
  let M_car : ℝ :=
    (2 * C_Riesz * ((5 : ℝ) ^ (n + 1) * (2 : ℝ) ^ n * C * (4 : ℝ) ^ n) +
      2 * (((n : ℝ) + 2) * (4 / 3 : ℝ) ^ (n + 1) *
        (2 * (2 : ℝ) ^ n * ((5 : ℝ) ^ (n + 1) * (2 : ℝ) ^ n * C) / 4)) ^ 2 *
        (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)).toReal) * (25 : ℝ) ^ n
  let M_B : ℝ :=
    wideShellPackConst n C C_Riesz P.ηSmall P.LBig P.MBig + 100 * tenScale P.kInit * M_B3
  let a : ℝ := 1 / 16
  let b : ℝ := 1
  let c : ℝ := P.KOv * (2 * P.δV + 5 * P.δErr + P.δMono)
  let d : ℝ := 1 / 8 + P.KOv * P.δMono
  let A_F : ℝ :=
    M_B3 + (P.C₂St / P.δV ^ 2) * (((P.MShell : ℝ) + 3) * (41 : ℝ) ^ (n + 1)) * M_car + M_B
  let A_N : ℝ :=
    (1 + P.KOv * P.U₀ + 2 * (P.m₀ : ℝ) * (c + P.KOv * P.δMono)) * M_B3 +
      (1 + P.KOv * P.U₀) * M_B
  ((1 - d + c) * A_F + (1 - a + b) * A_N) / ((1 - a) * (1 - d) - b * c) + M_B

lemma coronaPackConst_pos {n : ℕ} {C : ℝ} (P : CoronaParams n C) (hC : 0 < C)
    {C_Riesz : ℝ} (hC_Riesz : 0 < C_Riesz) : 0 < coronaPackConst P C_Riesz := by
  dsimp only [coronaPackConst]
  have hU₀ : 0 ≤ P.U₀ := by linarith [P.hU₀_ge]
  have hws := wideShellPackConst_nonneg (n := n) hC hC_Riesz P.hη_pos P.LBig P.MBig
  have hKov := P.hK_ov_pos; have hC₂ := P.hC₂_st_pos; have hδV := P.hδ_V_pos
  have hδE := P.hδ_err_pos; have hδM := P.hδ_mono_pos; have hsc := tenScale_pos P.kInit
  have hvol : 0 ≤ (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)).toReal :=
    ENNReal.toReal_nonneg
  have hc_nn : 0 ≤ P.KOv * (2 * P.δV + 5 * P.δErr + P.δMono) := by positivity
  have hc_le : P.KOv * (2 * P.δV + 5 * P.δErr + P.δMono) ≤ 1 / 50 := by
    nlinarith [P.hδ_V_ov, P.hδ_err_ov, P.hδ_mono_ov]
  refine add_pos_of_nonneg_of_pos (div_nonneg (add_nonneg
    (mul_nonneg (by linarith [P.hδ_mono_ov]) (by positivity))
    (mul_nonneg (by norm_num) (by positivity))) (by nlinarith [P.hδ_mono_ov])) (by positivity)

/-- Uniform Corona packing theorem: for every `N : ℕ`, the total `μH[n]`-measure of all Corona
cubes below scale `N` is bounded by `ENNReal.ofReal (coronaPackConst P C_Riesz)`, uniformly in
`N` and `E`. -/
theorem sum_measure_finCubesBelow_le (hn : 1 ≤ n) (hC_Riesz : 0 < C_Riesz)
    {K E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (H : NetHierarchy K)
    (hK : K = E ∩ Metric.closedBall 0 4) (hE : IsADRegularSetWith n C E)
    (h0E : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ E) (hdiam : ENNReal.ofReal 2 ≤ Metric.ediam E)
    (hRiesz : ∀ ⦃f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ⦄, MemLp f 2 (μH[n].restrict E) →
      ∫⁻ x in Eᶜ, ENNReal.ofReal (Metric.infDist x E *
        ‖fderiv ℝ (vectorRieszLayerPotential n E f) x‖ ^ 2) ∂volume ≤
        ENNReal.ofReal C_Riesz * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[n])
    {R₀ : ℝ} (hR₀ : R₀ ∈ Set.Icc (2 : ℝ) (5 / 2))
    (hR₀_cut : ∑' m : ℕ, μH[n] {z ∈ E ∩ Metric.closedBall 0 3 |
        |‖z‖ - R₀| ≤ 22 * tenScale (P.kInit + m)} ≤
      ENNReal.ofReal (100 * tenScale P.kInit) * μH[n] (E ∩ Metric.closedBall 0 3))
    (N : ℕ) :
    ∑ p ∈ P.finCubesBelow hn hC_Riesz H (by rw [hK]; exact inter_subset_left) hE hdiam hRiesz
        R₀ N, μH[n] (H.cube p.1 p.2) ≤
      ENNReal.ofReal (coronaPackConst P C_Riesz) := by
  classical
  have hKE : K ⊆ E := by rw [hK]; exact inter_subset_left
  have hC := hE.pos_constant; have hU₀ : 0 ≤ P.U₀ := by linarith [P.hU₀_ge]
  have hsp := P.coronaLayer_spec hn hC_Riesz H hK hE hdiam hRiesz hR₀
  have hmb := P.mem_finCubesBelow_iff hn hC_Riesz H hK hE hdiam hRiesz hR₀ N
  set M_B3 : ℝ := ((5 : ℝ) ^ (n + 1) * (2 : ℝ) ^ n * C) * (4 : ℝ) ^ n
  set M_car : ℝ := (2 * C_Riesz * ((5 : ℝ) ^ (n + 1) * (2 : ℝ) ^ n * C * (4 : ℝ) ^ n) +
    2 * (((n : ℝ) + 2) * (4 / 3 : ℝ) ^ (n + 1) * (2 * (2 : ℝ) ^ n * ((5 : ℝ) ^ (n + 1) *
      (2 : ℝ) ^ n * C) / 4)) ^ 2 *
      (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)).toReal) * (25 : ℝ) ^ n
  set M_B : ℝ :=
    wideShellPackConst n C C_Riesz P.ηSmall P.LBig P.MBig + 100 * tenScale P.kInit * M_B3
  set cF : ℝ := P.KOv * (2 * P.δV + 5 * P.δErr + P.δMono); set cN : ℝ := P.KOv * P.δMono
  set A_F : ℝ := M_B3 + (P.C₂St / P.δV ^ 2) *
    (((P.MShell : ℝ) + 3) * (41 : ℝ) ^ (n + 1)) * M_car + M_B
  set A_N : ℝ := (1 + P.KOv * P.U₀ + 2 * (P.m₀ : ℝ) * (cF + cN)) * M_B3 +
    (1 + P.KOv * P.U₀) * M_B
  have hvol : 0 ≤ (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)).toReal :=
    ENNReal.toReal_nonneg
  have hws := wideShellPackConst_nonneg (n := n) hC hC_Riesz P.hη_pos P.LBig P.MBig
  have hsc := tenScale_pos P.kInit; have hKov := P.hK_ov_pos; have hδV := P.hδ_V_pos
  have hδE := P.hδ_err_pos; have hδM := P.hδ_mono_pos; have hC₂ := P.hC₂_st_pos
  have hcF_nn : 0 ≤ cF := by positivity
  have hcN_nn : 0 ≤ cN := mul_nonneg hKov.le hδM.le
  have hμB₃_le : μH[n] (E ∩ Metric.closedBall 0 3) ≤ ENNReal.ofReal M_B3 := by
    rw [show μH[n] (E ∩ Metric.closedBall 0 3) = (μH[n].restrict E) (E ∩ Metric.closedBall 0 3) by
      rw [Measure.restrict_apply (hE.isClosed.measurableSet.inter
        Metric.isClosed_closedBall.measurableSet), inter_eq_left.mpr inter_subset_left]]
    exact (measure_mono (show E ∩ Metric.closedBall 0 3 ⊆ Metric.ball 0 4 from fun z hz ↦
      Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hz.2) (by norm_num)))).trans
      ((hE.hasUpperGrowth_restrict hn).2 0 4 (by norm_num))
  have hcar_le : ∫⁻ w in Metric.ball 0 25 ∩ Eᶜ, ENNReal.ofReal (Metric.infDist w E *
        ‖rieszFieldGrad n (μH[n].restrict E) w‖ ^ 2) ∂volume ≤ ENNReal.ofReal M_car :=
    (carleson_rieszFieldGrad_of_rieszBound hn hC_Riesz hE hRiesz h0E
      (by norm_num : (0 : ℝ) < 25)).trans_eq (ENNReal.ofReal_mul (by positivity)).symm
  have hbad_le : ∀ M : ℕ,
      ∑ p ∈ P.finBad hn hC_Riesz H hKE hE hdiam hRiesz R₀ M, μH[n] (H.cube p.1 p.2) ≤
        ENNReal.ofReal M_B := fun M ↦
    ((P.sum_measure_finBad_le hn hC_Riesz H hK hE h0E hdiam hRiesz hR₀ hR₀_cut M).trans
      (add_le_add le_rfl (mul_le_mul_right hμB₃_le (ENNReal.ofReal
        (100 * tenScale P.kInit))))).trans_eq
      (by rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add hws (by positivity)])
  set SF := ∑ p ∈ P.finFlat hn hC_Riesz H hKE hE hdiam hRiesz R₀ N, μH[n] (H.cube p.1 p.2)
  set SN := ∑ p ∈ P.finNonFlat hn hC_Riesz H hKE hE hdiam hRiesz R₀ N, μH[n] (H.cube p.1 p.2)
  set SB := ∑ p ∈ P.finBad hn hC_Riesz H hKE hE hdiam hRiesz R₀ N, μH[n] (H.cube p.1 p.2)
  have hfin_all : ∀ s ⊆ P.finCubesBelow hn hC_Riesz H hKE hE hdiam hRiesz R₀ N,
      (∑ p ∈ s, μH[n] (H.cube p.1 p.2)) ≠ ⊤ := fun s hs ↦
    ne_of_lt (ENNReal.sum_lt_top.mpr fun p hp ↦ by
      obtain ⟨_, j, hpL⟩ := (hmb p).mp (hs hp)
      exact (measure_mono ((hsp j).1 p hpL).2.2.2.2).trans_lt
        (hμB₃_le.trans_lt ENNReal.ofReal_lt_top))
  have hSF_ne := hfin_all _ fun _ hp ↦ ((P.mem_finFlat_iff ..).mp hp).1
  have hSN_ne := hfin_all _ fun _ hp ↦ ((P.mem_finNonFlat_iff ..).mp hp).1
  have hSB_ne := hfin_all _ fun _ hp ↦ ((P.mem_finBad_iff ..).mp hp).1
  have hSF_enn : SF ≤ ENNReal.ofReal (1 / 16 : ℝ) * SF + SN + ENNReal.ofReal A_F := by
    refine ((P.sum_measure_finFlat_le hn hC_Riesz H hK hE h0E hdiam hRiesz hR₀ N).trans
      (add_le_add (add_le_add (add_le_add (add_le_add hμB₃_le le_rfl)
        (mul_le_mul_right hcar_le _)) le_rfl) (hbad_le N))).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← show ENNReal.ofReal M_B3 + ENNReal.ofReal
        ((P.C₂St / P.δV ^ 2) * (((P.MShell : ℝ) + 3) * (41 : ℝ) ^ (n + 1)) * M_car) +
        ENNReal.ofReal M_B = ENNReal.ofReal A_F by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]]; ring
  have hSN_enn : SN ≤ ENNReal.ofReal cF * SF +
      ENNReal.ofReal (1 / 8 + cN) * SN + ENNReal.ofReal A_N := by
    refine ((sum_measure_finNonFlat_le P hn hC_Riesz H hK hE hdiam hRiesz hR₀ N).trans
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_right hμB₃_le _) le_rfl)
        le_rfl) (hbad_le N)) (mul_le_mul_right (hbad_le (N + 2 * P.m₀)) _))).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (mul_nonneg hKov.le hU₀),
      ← show ENNReal.ofReal ((1 + P.KOv * P.U₀ + 2 * (P.m₀ : ℝ) * (cF + cN)) * M_B3) +
          ENNReal.ofReal M_B + ENNReal.ofReal (P.KOv * P.U₀ * M_B) = ENNReal.ofReal A_N by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring]; ring
  have hsf_real : SF.toReal ≤ (1 / 16 : ℝ) * SF.toReal + 1 * SN.toReal + A_F := by
    have hle := ENNReal.toReal_mono (by finiteness) hSF_enn
    rw [ENNReal.toReal_add (by finiteness) ENNReal.ofReal_ne_top,
      ENNReal.toReal_add (by finiteness) hSN_ne, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by positivity)] at hle; linarith
  have hsn_real : SN.toReal ≤ cF * SF.toReal + (1 / 8 + cN) * SN.toReal + A_N := by
    have hle := ENNReal.toReal_mono (by finiteness) hSN_enn
    rwa [ENNReal.toReal_add (by finiteness) ENNReal.ofReal_ne_top,
      ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hcF_nn, ENNReal.toReal_ofReal (by linarith),
      ENNReal.toReal_ofReal (by positivity)] at hle
  have hsb_real : SB.toReal ≤ M_B := by
    simpa [ENNReal.toReal_ofReal (by positivity : 0 ≤ M_B)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (hbad_le N)
  have hcF_le : cF ≤ 1 / 50 := by dsimp [cF]; nlinarith [P.hδ_V_ov, P.hδ_err_ov, P.hδ_mono_ov]
  have hsum_fn := coupled_linear_system_add_le zero_le_one hcF_nn (by norm_num)
    (by linarith [P.hδ_mono_ov]) (by nlinarith [P.hδ_mono_ov]) hsf_real hsn_real
  have hpart : P.finCubesBelow hn hC_Riesz H hKE hE hdiam hRiesz R₀ N ⊆
      P.finFlat hn hC_Riesz H hKE hE hdiam hRiesz R₀ N ∪
      (P.finNonFlat hn hC_Riesz H hKE hE hdiam hRiesz R₀ N ∪
       P.finBad hn hC_Riesz H hKE hE hdiam hRiesz R₀ N) := fun p hp ↦ by
    by_cases hfg : P.IsFlatGood E R₀ p.1 p.2
    · exact Finset.mem_union_left _ ((P.mem_finFlat_iff ..).mpr ⟨hp, hfg⟩)
    · by_cases hbd : P.IsBad E R₀ p.1 p.2
      · exact Finset.mem_union_right _
          (Finset.mem_union_right _ ((P.mem_finBad_iff ..).mpr ⟨hp, hbd⟩))
      · exact Finset.mem_union_right _
          (Finset.mem_union_left _ ((P.mem_finNonFlat_iff ..).mpr ⟨hp, hbd, hfg⟩))
  refine ((Finset.sum_le_sum_of_subset hpart).trans ((le_self_add.trans_eq
    Finset.sum_union_inter).trans (add_le_add_right
      (le_self_add.trans_eq Finset.sum_union_inter) _))).trans ?_
  rw [show SF + (SN + SB) = ENNReal.ofReal (SF.toReal + SN.toReal + SB.toReal) by
    rw [← add_assoc, ENNReal.ofReal_add (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      ENNReal.toReal_nonneg, ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hSF_ne, ENNReal.ofReal_toReal hSN_ne, ENNReal.ofReal_toReal hSB_ne]]
  exact ENNReal.ofReal_le_ofReal
    (by dsimp only [coronaPackConst]; exact add_le_add hsum_fn hsb_real)

end CoronaPacking

section BallScaleRescaling

/-- Rescaled and centered image `(fun y ↦ R⁻¹ • (y - x₀)) '' E` mapping `B(x₀, R)` to `B(0, 1)`. -/
@[expose] noncomputable def rescaleCenterSet {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin (n + 1))) (R : ℝ)
    (E : Set (EuclideanSpace ℝ (Fin (n + 1)))) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  (fun y ↦ R⁻¹ • (y - x₀)) '' E

lemma mem_rescaleCenterSet_iff {n : ℕ} {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    (hR : R ≠ 0) {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {w : EuclideanSpace ℝ (Fin (n + 1))} :
    w ∈ rescaleCenterSet x₀ R E ↔ x₀ + R • w ∈ E :=
  ⟨fun ⟨_, hyE, h⟩ ↦ by simpa [← h, smul_smul, mul_inv_cancel₀ hR] using hyE,
   fun hw ↦ ⟨x₀ + R • w, hw, by simp [smul_smul, inv_mul_cancel₀ hR]⟩⟩

lemma zero_mem_rescaleCenterSet {n : ℕ} {x₀ : EuclideanSpace ℝ (Fin (n + 1))} (R : ℝ)
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hx₀ : x₀ ∈ E) :
    (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ rescaleCenterSet x₀ R E :=
  ⟨x₀, hx₀, by simp⟩

private lemma ennreal_le_of_mul_le_mul_left' {c a b : ℝ≥0∞}
    (hc0 : c ≠ 0) (hctop : c ≠ ⊤) (h : c * a ≤ c * b) : a ≤ b := by
  calc a = c⁻¹ * (c * a) := by rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hctop, one_mul]
    _ ≤ c⁻¹ * (c * b) := by gcongr
    _ = b := by rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hctop, one_mul]

private lemma hausdorffMeasure_affine_image' {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin (n + 1)))
    {R : ℝ} (hR : 0 < R) (S : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    μH[n] ((fun w ↦ x₀ + R • w) '' S) = ENNReal.ofReal (R ^ n) * μH[n] S := by
  rw [show (fun w ↦ x₀ + R • w) '' S = (IsometryEquiv.addLeft x₀) '' ((fun w ↦ R • w) '' S) by
      ext y; simp [image_image],
    (IsometryEquiv.addLeft x₀).hausdorffMeasure_image,
    show μH[(n : ℝ)] ((fun w ↦ R • w) '' S) = (‖R‖₊ ^ (n : ℝ)) • μH[(n : ℝ)] S from
      hausdorffMeasure_smul₀ (by positivity : (0 : ℝ) ≤ n) hR.ne' S,
    ENNReal.smul_def, smul_eq_mul, ENNReal.coe_rpow_of_nonneg _ (by positivity),
    show (‖R‖₊ : ℝ≥0∞) = ENNReal.ofReal R from Real.eNorm_eq_ofReal hR.le,
    ENNReal.rpow_natCast, ENNReal.ofReal_pow hR.le]

private lemma affine_image_rescaleCenterSet {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin (n + 1)))
    {R : ℝ} (hR : R ≠ 0) (E : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    (fun w ↦ x₀ + R • w) '' rescaleCenterSet x₀ R E = E := by
  ext y; exact ⟨fun ⟨_, hw, h⟩ ↦ h ▸ (mem_rescaleCenterSet_iff hR).mp hw,
    fun hy ↦ ⟨R⁻¹ • (y - x₀), ⟨y, hy, rfl⟩, by simp [smul_smul, mul_inv_cancel₀ hR]⟩⟩

private lemma ediam_rescaleCenterSet {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin (n + 1)))
    {R : ℝ} (hR : 0 < R) (E : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    Metric.ediam E = ENNReal.ofReal R * Metric.ediam (rescaleCenterSet x₀ R E) := by
  have hed : ∀ u v : EuclideanSpace ℝ (Fin (n + 1)),
      edist (x₀ + R • u) (x₀ + R • v) = ENNReal.ofReal R * edist u v := fun u v ↦ by
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm,
      show (x₀ + R • u) - (x₀ + R • v) = R • (u - v) by rw [smul_sub]; abel,
      norm_smul, Real.norm_of_nonneg hR.le, ENNReal.ofReal_mul hR.le]
  refine le_antisymm ?_ ?_
  · conv_lhs => rw [← affine_image_rescaleCenterSet x₀ hR.ne' E]
    refine Metric.ediam_le_iff.mpr ?_; rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    rw [hed u v]; exact mul_le_mul_right (Metric.edist_le_ediam_of_mem hu hv) (ENNReal.ofReal R)
  · have h3 := mul_le_mul_right (Metric.ediam_le_iff.mpr fun u hu v hv ↦ by
      have h1 : edist (x₀ + R • u) (x₀ + R • v) ≤ Metric.ediam E := Metric.edist_le_ediam_of_mem
        ((mem_rescaleCenterSet_iff hR.ne').mp hu) ((mem_rescaleCenterSet_iff hR.ne').mp hv)
      rw [hed u v] at h1
      have h2 := mul_le_mul_right h1 (ENNReal.ofReal R⁻¹)
      rwa [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hR.le), inv_mul_cancel₀ hR.ne',
        ENNReal.ofReal_one, one_mul] at h2) (ENNReal.ofReal R)
    rwa [← mul_assoc, ← ENNReal.ofReal_mul hR.le, mul_inv_cancel₀ hR.ne',
      ENNReal.ofReal_one, one_mul] at h3

lemma ediam_rescaleCenterSet_ge {n : ℕ} {x₀ : EuclideanSpace ℝ (Fin (n + 1))}
    {R : ℝ} (hR : 0 < R) {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hdiam : ENNReal.ofReal (2 * R) ≤ Metric.ediam E) :
    ENNReal.ofReal 2 ≤ Metric.ediam (rescaleCenterSet x₀ R E) :=
  ennreal_le_of_mul_le_mul_left' (ENNReal.ofReal_pos.mpr hR).ne' ENNReal.ofReal_ne_top <| by
    rw [← ediam_rescaleCenterSet x₀ hR E, ← ENNReal.ofReal_mul hR.le, mul_comm R 2]; exact hdiam

/-- Translation-dilation invariance of `(n, C)`-ADR sets under `rescaleCenterSet x₀ R E`. -/
lemma isADRegularSetWith_rescaleCenterSet {n : ℕ} {C : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : IsADRegularSetWith n C E)
    (x₀ : EuclideanSpace ℝ (Fin (n + 1))) {R : ℝ} (hR : 0 < R) :
    IsADRegularSetWith n C (rescaleCenterSet x₀ R E) := by
  set E' := rescaleCenterSet x₀ R E
  have hpre : (fun w ↦ x₀ + R • w) ⁻¹' E = E' := by
    ext w; exact (mem_rescaleCenterSet_iff hR.ne').symm
  have hdiam_eq := ediam_rescaleCenterSet x₀ hR E
  have hmeas_ball : ∀ z r', μH[n] (E' ∩ Metric.ball z r') = ENNReal.ofReal (R ^ (-(n : ℝ))) *
      μH[n] (E ∩ Metric.ball (x₀ + R • z) (R * r')) := fun z r' ↦ by
    dsimp only [E', rescaleCenterSet]
    rw [inter_comm, ← Measure.restrict_apply Metric.isOpen_ball.measurableSet,
      ← rescaleMeasure_hausdorffMeasure_restrict x₀ hR E, rescaleMeasure_ball x₀ hR,
      Measure.restrict_apply Metric.isOpen_ball.measurableSet, inter_comm]
  have hinv_eq : ∀ A r' : ℝ, R ^ (-(n : ℝ)) * (A * (R * r') ^ n) = A * r' ^ n := fun A r' ↦ by
    rw [mul_pow, ← Real.rpow_natCast R n]
    have h1 : R ^ (-(n : ℝ)) * R ^ (n : ℝ) = 1 := by
      rw [← Real.rpow_add hR, neg_add_cancel, Real.rpow_zero]
    linear_combination A * r' ^ n * h1
  refine ⟨hpre ▸ hE.isClosed.preimage (continuous_const.add (continuous_id.const_smul R)),
    fun h0 ↦ hE.hausdorffMeasure_ne_zero (by
      have := hausdorffMeasure_affine_image' (n := n) x₀ hR E'
      rwa [affine_image_rescaleCenterSet x₀ hR.ne' E, h0, mul_zero] at this),
    hE.pos_constant, ?_, ?_⟩
  · intro z hz r' hr' hr'_diam
    have har'_diam : ENNReal.ofReal (R * r') ≤ Metric.ediam E := by
      rw [hdiam_eq, ENNReal.ofReal_mul hR.le]
      exact mul_le_mul_right hr'_diam (ENNReal.ofReal R)
    have hlo := mul_le_mul_right (hE.lower_bound ((mem_rescaleCenterSet_iff hR.ne').mp hz)
      (mul_pos hR hr') har'_diam) (ENNReal.ofReal (R ^ (-(n : ℝ))))
    rwa [← hmeas_ball z r', ← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _), hinv_eq C⁻¹ r'] at hlo
  · intro z hz r' hr' hr'_diam
    have har'_diam : ENNReal.ofReal (R * r') ≤ Metric.ediam E := by
      rw [hdiam_eq, ENNReal.ofReal_mul hR.le]
      exact mul_le_mul_right hr'_diam (ENNReal.ofReal R)
    have hup := mul_le_mul_right (hE.upper_bound ((mem_rescaleCenterSet_iff hR.ne').mp hz)
      (mul_pos hR hr') har'_diam) (ENNReal.ofReal (R ^ (-(n : ℝ))))
    rwa [← hmeas_ball z r', ← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _), hinv_eq C r'] at hup

private lemma infDist_affine_eq {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hE : E.Nonempty) (x₀ : EuclideanSpace ℝ (Fin (n + 1))) {R : ℝ} (hR : 0 < R)
    (q : EuclideanSpace ℝ (Fin (n + 1))) :
    Metric.infDist (x₀ + R • q) E = R * Metric.infDist q (rescaleCenterSet x₀ R E) := by
  set E' := rescaleCenterSet x₀ R E
  have hdist : ∀ y, dist (x₀ + R • q) y = R * dist q (R⁻¹ • (y - x₀)) := fun y ↦ by
    rw [dist_eq_norm, dist_eq_norm, show (x₀ + R • q) - y = R • (q - R⁻¹ • (y - x₀)) by
        simp only [smul_sub, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]; abel,
      norm_smul, Real.norm_of_nonneg hR.le]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) ((le_div_iff₀' hR).mp
      (le_of_forall_pos_le_add fun ε hε ↦ ?_))
  · obtain ⟨_, ⟨y, hyE, rfl⟩, hu⟩ := (Metric.infDist_lt_iff (hE.image _)).mp
      (lt_add_of_pos_right (Metric.infDist q E') (div_pos hε hR))
    calc Metric.infDist (x₀ + R • q) E ≤ dist (x₀ + R • q) y := Metric.infDist_le_dist_of_mem hyE
      _ = R * dist q (R⁻¹ • (y - x₀)) := hdist y
      _ ≤ R * (Metric.infDist q E' + ε / R) := mul_le_mul_of_nonneg_left hu.le hR.le
      _ = R * Metric.infDist q E' + ε := by field_simp [hR.ne']
  · obtain ⟨y, hyE, hy⟩ := (Metric.infDist_lt_iff hE).mp
      (lt_add_of_pos_right (Metric.infDist (x₀ + R • q) E) (mul_pos hR hε))
    calc Metric.infDist q E' ≤ dist q (R⁻¹ • (y - x₀)) :=
          Metric.infDist_le_dist_of_mem ⟨y, hyE, rfl⟩
      _ = dist (x₀ + R • q) y / R := by rw [hdist y]; field_simp [hR.ne']
      _ ≤ (Metric.infDist (x₀ + R • q) E + R * ε) / R := div_le_div_of_nonneg_right hy.le hR.le
      _ = Metric.infDist (x₀ + R • q) E / R + ε := by field_simp [hR.ne']

/-- Translation-dilation invariance of the off-set vector Riesz square-function bound under
`rescaleCenterSet x₀ R E` via `rescaleMeasure`. -/
lemma rieszBound_rescaleCenterSet {n : ℕ} {C C_Riesz : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : IsADRegularSetWith n C E)
    (x₀ : EuclideanSpace ℝ (Fin (n + 1))) {R : ℝ} (hR : 0 < R)
    (hRiesz : ∀ ⦃f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ⦄, MemLp f 2 (μH[n].restrict E) →
      ∫⁻ x in Eᶜ, ENNReal.ofReal (Metric.infDist x E *
        ‖fderiv ℝ (vectorRieszLayerPotential n E f) x‖ ^ 2) ∂volume ≤
        ENNReal.ofReal C_Riesz * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[n]) :
    ∀ ⦃f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ⦄,
      MemLp f 2 (μH[n].restrict (rescaleCenterSet x₀ R E)) →
      ∫⁻ x in (rescaleCenterSet x₀ R E)ᶜ,
          ENNReal.ofReal (Metric.infDist x (rescaleCenterSet x₀ R E) *
            ‖fderiv ℝ (vectorRieszLayerPotential n (rescaleCenterSet x₀ R E) f) x‖ ^ 2) ∂volume ≤
        ENNReal.ofReal C_Riesz *
          ∫⁻ y in rescaleCenterSet x₀ R E, ENNReal.ofReal (f y ^ 2) ∂μH[n] := by
  intro f hf; set E' := rescaleCenterSet x₀ R E
  let T : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) := fun w ↦ x₀ + R • w
  let Tinv : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun y ↦ R⁻¹ • (y - x₀)
  let me : EuclideanSpace ℝ (Fin (n + 1)) ≃ᵐ EuclideanSpace ℝ (Fin (n + 1)) :=
    { toFun := Tinv, invFun := T
      left_inv := fun y ↦ by simp [T, Tinv, smul_smul, mul_inv_cancel₀ hR.ne']
      right_inv := fun w ↦ by simp [T, Tinv, smul_smul, inv_mul_cancel₀ hR.ne']
      measurable_toFun := (measurable_id.sub measurable_const).const_smul R⁻¹
      measurable_invFun := measurable_const.add (measurable_id.const_smul R) }
  let f₀ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := f ∘ Tinv
  have hmeas_E' : μH[n].restrict E' =
      ENNReal.ofReal (R ^ (-(n : ℝ))) • (μH[n].restrict E).map Tinv := by
    dsimp only [E', rescaleCenterSet]; exact (rescaleMeasure_hausdorffMeasure_restrict x₀ hR E).symm
  have hf₀ : MemLp f₀ 2 (μH[n].restrict E) := by
    have hc_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (R ^ (-(n : ℝ))) :=
      ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hR _)
    have hsm := (hmeas_E' ▸ hf).smul_measure (c := (ENNReal.ofReal (R ^ (-(n : ℝ))))⁻¹)
      (ENNReal.inv_ne_top.mpr hc_pos.ne')
    rw [smul_smul, ENNReal.inv_mul_cancel hc_pos.ne' ENNReal.ofReal_ne_top, one_smul] at hsm
    exact (memLp_map_measure_iff hsm.aestronglyMeasurable me.measurable.aemeasurable).mp hsm
  have hpot_eq : vectorRieszLayerPotential n E' f = (vectorRieszLayerPotential n E f₀) ∘ T := by
    funext z; dsimp only [Function.comp_apply, E', rescaleCenterSet]
    rw [vectorRieszLayerPotential_apply, ← rescaleMeasure_hausdorffMeasure_restrict x₀ hR E,
      integral_rescaleMeasure x₀ hR, ← integral_smul]
    congr 1; funext y
    rw [show z - R⁻¹ • (y - x₀) = R⁻¹ • (T z - y) by
        simp only [T, smul_sub, smul_add, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]; abel,
      rieszLayerKernel_smul (inv_pos.mpr hR), smul_smul, smul_smul]
    congr 1
    have hpow : R ^ (-(n : ℝ)) * (R⁻¹) ^ (-(n : ℝ)) = 1 := by
      rw [Real.inv_rpow hR.le, Real.rpow_neg hR.le, inv_inv,
        inv_mul_cancel₀ (Real.rpow_pos_of_pos hR _).ne']
    change R ^ (-(n : ℝ)) * f₀ y * (R⁻¹) ^ (-(n : ℝ)) = f₀ y; linear_combination f₀ y * hpow
  have hfderiv_scale : ∀ z, ‖fderiv ℝ (vectorRieszLayerPotential n E' f) z‖ =
      R * ‖fderiv ℝ (vectorRieszLayerPotential n E f₀) (T z)‖ := fun z ↦ by
    rw [hpot_eq]
    have hT_deriv : HasFDerivAt T
        (R • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n + 1)))) z := by
      have h1 := (hasFDerivAt_const x₀ z).add ((hasFDerivAt_id (𝕜 := ℝ) z).const_smul R)
      rwa [zero_add] at h1
    have hTinv_deriv : HasFDerivAt Tinv
        (R⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n + 1)))) (T z) := by
      have h1 := ((hasFDerivAt_id (𝕜 := ℝ) (T z)).sub (hasFDerivAt_const x₀ (T z))).const_smul R⁻¹
      rwa [sub_zero] at h1
    by_cases hd : DifferentiableAt ℝ (vectorRieszLayerPotential n E f₀) (T z)
    · rw [(hd.hasFDerivAt.comp z hT_deriv).fderiv, ContinuousLinearMap.comp_smul,
        ContinuousLinearMap.comp_id, norm_smul, Real.norm_of_nonneg hR.le]
    · have hnd : ¬ DifferentiableAt ℝ ((vectorRieszLayerPotential n E f₀) ∘ T) z := fun hd' ↦ by
        have htz : Tinv (T z) = z := by simp [T, Tinv, smul_smul, inv_mul_cancel₀ hR.ne']
        exact hd ((show ((vectorRieszLayerPotential n E f₀) ∘ T) ∘ Tinv =
          vectorRieszLayerPotential n E f₀ from funext fun y ↦ by
            simp [T, Tinv, smul_smul, mul_inv_cancel₀ hR.ne']) ▸
          ((by rwa [htz] : DifferentiableAt ℝ ((vectorRieszLayerPotential n E f₀) ∘ T)
            (Tinv (T z))).comp (T z) hTinv_deriv.differentiableAt))
      rw [fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hnd,
        norm_zero, mul_zero]
  have hmap_vol : Measure.map T volume = ENNReal.ofReal (R ^ (-((n : ℝ) + 1))) •
      (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) := by
    rw [show T = (fun z ↦ x₀ + z) ∘ (fun w ↦ R • w) from rfl,
      ← Measure.map_map (measurable_const_add x₀) (measurable_const_smul R),
      Measure.map_addHaar_smul volume hR.ne', Measure.map_smul, map_add_left_eq_self]
    · congr 2; rw [finrank_euclideanSpace_fin, abs_of_pos (inv_pos.mpr (pow_pos hR _)),
        ← Real.rpow_natCast, ← Real.rpow_neg hR.le]; push_cast; rfl
    · exact (measurable_const_add x₀).aemeasurable
  have hlhs_eq : ∫⁻ x in E'ᶜ, ENNReal.ofReal (Metric.infDist x E' *
        ‖fderiv ℝ (vectorRieszLayerPotential n E' f) x‖ ^ 2) ∂volume =
      ENNReal.ofReal (R ^ (-(n : ℝ))) * ∫⁻ x in Eᶜ, ENNReal.ofReal (Metric.infDist x E *
        ‖fderiv ℝ (vectorRieszLayerPotential n E f₀) x‖ ^ 2) ∂volume := by
    have hmap_int := (me.symm.measurableEmbedding.lintegral_map (μ := volume)
      (Eᶜ.indicator fun x ↦ ENNReal.ofReal (Metric.infDist x E *
        ‖fderiv ℝ (vectorRieszLayerPotential n E f₀) x‖ ^ 2))).symm
    change ∫⁻ z, Eᶜ.indicator _ (T z) ∂volume =
      ∫⁻ x, Eᶜ.indicator _ x ∂(Measure.map T volume) at hmap_int
    rw [hmap_vol, lintegral_smul_measure, smul_eq_mul,
      lintegral_indicator hE.isClosed.isOpen_compl.measurableSet] at hmap_int
    have hmul := congr_arg (ENNReal.ofReal R * ·) hmap_int
    rw [← mul_assoc, ← ENNReal.ofReal_mul hR.le, show R * R ^ (-((n : ℝ) + 1)) = R ^ (-(n : ℝ)) by
      conv_lhs => arg 1; rw [← Real.rpow_one R]
      rw [← Real.rpow_add hR]; congr 1; ring] at hmul
    rw [← hmul, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator
      (isADRegularSetWith_rescaleCenterSet hE x₀ hR).isClosed.isOpen_compl.measurableSet]
    refine lintegral_congr fun z ↦ ?_
    have hmem_iff : T z ∈ Eᶜ ↔ z ∈ E'ᶜ := not_congr (mem_rescaleCenterSet_iff hR.ne').symm
    by_cases hz : z ∈ E'ᶜ
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (hmem_iff.mpr hz),
        ← ENNReal.ofReal_mul hR.le]
      congr 1; rw [infDist_affine_eq hE.nonempty x₀ hR z, hfderiv_scale z]; ring
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem (mt hmem_iff.mp hz), mul_zero]
  rw [hlhs_eq, show ∫⁻ y in E', ENNReal.ofReal (f y ^ 2) ∂μH[n] =
    ENNReal.ofReal (R ^ (-(n : ℝ))) * ∫⁻ y in E, ENNReal.ofReal (f₀ y ^ 2) ∂μH[n] by
      rw [hmeas_E', lintegral_smul_measure, smul_eq_mul]
      exact congrArg _ (lintegral_map_equiv (fun y ↦ ENNReal.ofReal (f y ^ 2)) me),
    mul_left_comm]; exact mul_le_mul_right (hRiesz hf₀) _

/-- Scale-`R` Riesz jump amplitude `Φ_k^{(R)}(z)` centered at `z` with outer radius
`2 * 10^{-k} * R` and cutoff distance `ρ₁ * 10^{-k} * R`. -/
@[expose] noncomputable def scaleJumpAmpAtRadius (n : ℕ)
    (E : Set (EuclideanSpace ℝ (Fin (n + 1)))) (R ρ₁ U₀ : ℝ) (k : ℕ)
    (z : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  sSup ({0} ∪ {t : ℝ | ∃ p₁ ∈ Metric.closedBall z (2 * tenScale k * R),
    ρ₁ * tenScale k * R ≤ Metric.infDist p₁ E ∧
    ∃ p₂ ∈ Metric.closedBall z (2 * tenScale k * R),
    ρ₁ * tenScale k * R ≤ Metric.infDist p₂ E ∧
    t = min U₀ ‖rieszDiff n (μH[n].restrict E) p₁ p₂‖})

private lemma scaleJumpAmpAtRadius_bddAbove {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {R ρ₁ U₀ : ℝ} (hU₀ : 0 ≤ U₀) (k : ℕ) (z : EuclideanSpace ℝ (Fin (n + 1))) :
    BddAbove ({0} ∪ {t : ℝ | ∃ p₁ ∈ Metric.closedBall z (2 * tenScale k * R),
      ρ₁ * tenScale k * R ≤ Metric.infDist p₁ E ∧
      ∃ p₂ ∈ Metric.closedBall z (2 * tenScale k * R),
      ρ₁ * tenScale k * R ≤ Metric.infDist p₂ E ∧
      t = min U₀ ‖rieszDiff n (μH[n].restrict E) p₁ p₂‖}) :=
  ⟨U₀, fun _ ht ↦ ht.elim (fun h ↦ h ▸ hU₀) fun ⟨_, _, _, _, _, _, h⟩ ↦ h ▸ min_le_left _ _⟩

private lemma le_scaleJumpAmpAtRadius {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {R ρ₁ U₀ : ℝ} (hU₀ : 0 ≤ U₀) {k : ℕ} {z p₁ p₂ : EuclideanSpace ℝ (Fin (n + 1))}
    (hp₁B : p₁ ∈ Metric.closedBall z (2 * tenScale k * R))
    (hp₁i : ρ₁ * tenScale k * R ≤ Metric.infDist p₁ E)
    (hp₂B : p₂ ∈ Metric.closedBall z (2 * tenScale k * R))
    (hp₂i : ρ₁ * tenScale k * R ≤ Metric.infDist p₂ E) :
    min U₀ ‖rieszDiff n (μH[n].restrict E) p₁ p₂‖ ≤ scaleJumpAmpAtRadius n E R ρ₁ U₀ k z :=
  le_csSup (scaleJumpAmpAtRadius_bddAbove hU₀ k z) (Or.inr ⟨p₁, hp₁B, hp₁i, p₂, hp₂B, hp₂i, rfl⟩)

private lemma scaleJumpAmpAtRadius_le {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {R ρ₁ U₀ M : ℝ} (hM : 0 ≤ M) {k : ℕ} {z : EuclideanSpace ℝ (Fin (n + 1))}
    (h : ∀ p₁ ∈ Metric.closedBall z (2 * tenScale k * R),
      ρ₁ * tenScale k * R ≤ Metric.infDist p₁ E →
      ∀ p₂ ∈ Metric.closedBall z (2 * tenScale k * R),
        ρ₁ * tenScale k * R ≤ Metric.infDist p₂ E →
        min U₀ ‖rieszDiff n (μH[n].restrict E) p₁ p₂‖ ≤ M) :
    scaleJumpAmpAtRadius n E R ρ₁ U₀ k z ≤ M :=
  csSup_le ⟨0, Or.inl rfl⟩ fun _ ht ↦ by
    rcases ht with rfl | ⟨p₁, hp₁B, hp₁i, p₂, hp₂B, hp₂i, rfl⟩
    · exact hM
    · exact h p₁ hp₁B hp₁i p₂ hp₂B hp₂i

@[simp] lemma scaleJumpAmpAtRadius_one (n : ℕ) (E : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (ρ₁ : ℝ) {U₀ : ℝ} (hU₀ : 0 ≤ U₀) (k : ℕ) (z : EuclideanSpace ℝ (Fin (n + 1))) :
    scaleJumpAmpAtRadius n E 1 ρ₁ U₀ k z = scaleJumpAmp n E ρ₁ U₀ k z :=
  le_antisymm
    (scaleJumpAmpAtRadius_le (scaleJumpAmp_nonneg E hU₀ k z) fun _ hp₁B hp₁i _ hp₂B hp₂i ↦
      le_scaleJumpAmp hU₀ (by simpa using hp₁B) (by simpa using hp₁i)
        (by simpa using hp₂B) (by simpa using hp₂i))
    (scaleJumpAmp_le (le_csSup (scaleJumpAmpAtRadius_bddAbove hU₀ k z) (Or.inl rfl))
      fun _ hp₁B hp₁i _ hp₂B hp₂i ↦ le_scaleJumpAmpAtRadius hU₀ (by simpa using hp₁B)
        (by simpa using hp₁i) (by simpa using hp₂B) (by simpa using hp₂i))

lemma scaleJumpAmp_rescaleCenterSet {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hE : E.Nonempty) (x₀ : EuclideanSpace ℝ (Fin (n + 1))) {R : ℝ} (hR : 0 < R)
    (ρ₁ : ℝ) {U₀ : ℝ} (hU₀ : 0 ≤ U₀) (k : ℕ) (w : EuclideanSpace ℝ (Fin (n + 1))) :
    scaleJumpAmp n (rescaleCenterSet x₀ R E) ρ₁ U₀ k w =
      scaleJumpAmpAtRadius n E R ρ₁ U₀ k (x₀ + R • w) := by
  let T : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) := fun y ↦ x₀ + R • y
  let Tinv : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun y ↦ R⁻¹ • (y - x₀)
  have hT_inv : ∀ y, T (Tinv y) = y := fun y ↦ by simp [T, Tinv, smul_smul, mul_inv_cancel₀ hR.ne']
  have hdist : ∀ a b, dist (T a) (T b) = R * dist a b := fun a b ↦ by
    rw [dist_eq_norm, dist_eq_norm, show T a - T b = R • (a - b) by simp only [T, smul_sub]; abel,
      norm_smul, Real.norm_of_nonneg hR.le]
  have hdiff : ∀ q₁ q₂, rieszDiff n (μH[n].restrict (rescaleCenterSet x₀ R E)) q₁ q₂ =
      rieszDiff n (μH[n].restrict E) (T q₁) (T q₂) := fun q₁ q₂ ↦ by
    dsimp only [rescaleCenterSet]; rw [← rescaleMeasure_hausdorffMeasure_restrict x₀ hR E]
    exact rieszDiff_rescaleMeasure x₀ hR (μH[n].restrict E) q₁ q₂
  refine le_antisymm
    (scaleJumpAmp_le (le_csSup (scaleJumpAmpAtRadius_bddAbove hU₀ k (T w)) (Or.inl rfl))
      fun q₁ hq₁B hq₁i q₂ hq₂B hq₂i ↦ ?_)
    (scaleJumpAmpAtRadius_le (scaleJumpAmp_nonneg _ hU₀ k w) fun p₁ hp₁B hp₁i p₂ hp₂B hp₂i ↦ ?_)
  · rw [hdiff]; exact le_scaleJumpAmpAtRadius hU₀
      (Metric.mem_closedBall.mpr (by rw [hdist]; nlinarith [Metric.mem_closedBall.mp hq₁B]))
      (by rw [infDist_affine_eq hE x₀ hR]; nlinarith)
      (Metric.mem_closedBall.mpr (by rw [hdist]; nlinarith [Metric.mem_closedBall.mp hq₂B]))
      (by rw [infDist_affine_eq hE x₀ hR]; nlinarith)
  · rw [← hT_inv p₁, ← hT_inv p₂, ← hdiff]
    refine le_scaleJumpAmp hU₀ (Metric.mem_closedBall.mpr ?_) ?_ (Metric.mem_closedBall.mpr ?_) ?_
    · have := hdist (Tinv p₁) w; rw [hT_inv] at this; nlinarith [Metric.mem_closedBall.mp hp₁B]
    · have := infDist_affine_eq hE x₀ hR (Tinv p₁)
      change Metric.infDist (T (Tinv p₁)) E = _ at this; rw [hT_inv] at this; nlinarith
    · have := hdist (Tinv p₂) w; rw [hT_inv] at this; nlinarith [Metric.mem_closedBall.mp hp₂B]
    · have := infDist_affine_eq hE x₀ hR (Tinv p₂)
      change Metric.infDist (T (Tinv p₂)) E = _ at this; rw [hT_inv] at this; nlinarith

private lemma affine_image_rescaleCenterSet_closedBall3 {n : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin (n + 1))) {R : ℝ} (hR : 0 < R)
    (E : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    (fun w ↦ x₀ + R • w) '' (rescaleCenterSet x₀ R E ∩ Metric.closedBall 0 3) =
      E ∩ Metric.closedBall x₀ (3 * R) := by
  ext y; simp only [mem_image, mem_inter_iff, Metric.mem_closedBall, dist_eq_norm]
  refine ⟨fun ⟨w, ⟨hwE', hwB⟩, hw⟩ ↦ hw ▸ ⟨(mem_rescaleCenterSet_iff hR.ne').mp hwE', ?_⟩,
    fun ⟨hyE, hyB⟩ ↦ ⟨R⁻¹ • (y - x₀), ⟨⟨y, hyE, rfl⟩, ?_⟩,
      by simp [smul_smul, mul_inv_cancel₀ hR.ne']⟩⟩
  · rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hR.le]
    nlinarith [show ‖w‖ ≤ 3 by simpa [sub_zero] using hwB]
  · rw [sub_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), inv_mul_le_iff₀ hR]
    linarith

section BallFixed

variable {C C_Riesz : ℝ} (P : CoronaParams n C) (hn : 1 ≤ n) (hC_Riesz : 0 < C_Riesz)
  {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : IsADRegularSetWith n C E)
  (x₀ : EuclideanSpace ℝ (Fin (n + 1))) {R : ℝ} (hR : 0 < R)
  (hdiam : ENNReal.ofReal (2 * R) ≤ Metric.ediam E)
  (hRiesz : ∀ ⦃f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ⦄, MemLp f 2 (μH[n].restrict E) →
    ∫⁻ x in Eᶜ, ENNReal.ofReal (Metric.infDist x E *
      ‖fderiv ℝ (vectorRieszLayerPotential n E f) x‖ ^ 2) ∂volume ≤
      ENNReal.ofReal C_Riesz * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[n])

/-- Translation- and scale-invariant drop-interval construction for `B(x₀, R)`. -/
lemma stop_nf_drop_interval_ball {R₀ : ℝ} (hR₀ : R₀ ∈ Set.Icc (2 * R) ((5 / 2 : ℝ) * R))
    (H : NetHierarchy (rescaleCenterSet x₀ R E ∩ Metric.closedBall 0 4))
    (N k' : ℕ) (hk'_ge : P.kInit ≤ k') (hk'_lt : k' < N)
    {z : EuclideanSpace ℝ (Fin (n + 1))} (hzE : z ∈ E) (hzB : z ∈ Metric.ball x₀ R₀)
    (hdrop : P.c₀ - 5 * P.δErr ≤
      scaleJumpAmpAtRadius n E R P.ρ₁ P.U₀ k' z -
        scaleJumpAmpAtRadius n E R P.ρ₁ P.U₀ (k' + P.m₀) z) :
    ∃ j₁ j_end : ℕ, j₁ < j_end ∧ j_end < N + 2 * P.m₀ ∧
      P.c₀ / 2 ≤
        P.coronaPot hn hC_Riesz H inter_subset_left
            (isADRegularSetWith_rescaleCenterSet hE x₀ hR) (ediam_rescaleCenterSet_ge hR hdiam)
            (rieszBound_rescaleCenterSet hE x₀ hR hRiesz) (R₀ / R) (N + 2 * P.m₀) j₁
            (R⁻¹ • (z - x₀)) -
          P.coronaPot hn hC_Riesz H inter_subset_left
            (isADRegularSetWith_rescaleCenterSet hE x₀ hR) (ediam_rescaleCenterSet_ge hR hdiam)
            (rieszBound_rescaleCenterSet hE x₀ hR hRiesz) (R₀ / R) (N + 2 * P.m₀) j_end
            (R⁻¹ • (z - x₀)) ∧
      ∀ j ∈ Finset.Ico j₁ j_end,
        ∃ r ∈ P.activeFin hn hC_Riesz H inter_subset_left
            (isADRegularSetWith_rescaleCenterSet hE x₀ hR) (ediam_rescaleCenterSet_ge hR hdiam)
            (rieszBound_rescaleCenterSet hE x₀ hR hRiesz) (R₀ / R) (N + 2 * P.m₀) (j + 1),
          z ∈ (fun w ↦ x₀ + R • w) '' H.cube r.1 r.2 ∧
          k' ∈ Finset.Ico (r.1 - 2 * P.m₀) r.1 := by
  set w : EuclideanSpace ℝ (Fin (n + 1)) := R⁻¹ • (z - x₀)
  have hw_eq : x₀ + R • w = z := by simp [w, smul_smul, mul_inv_cancel₀ hR.ne']
  have hwB' : w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (R₀ / R) := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le),
      inv_mul_lt_iff₀ hR, mul_div_cancel₀ _ hR.ne']
    simpa [dist_eq_norm, mul_comm R⁻¹ _] using Metric.mem_ball.mp hzB
  have hU₀ : 0 ≤ P.U₀ := by linarith [P.hU₀_ge]
  obtain ⟨j₁, j_end, hj₁, hj_end, hΨ, hcov⟩ := stop_nf_drop_interval P hn hC_Riesz H rfl
    (isADRegularSetWith_rescaleCenterSet hE x₀ hR) (ediam_rescaleCenterSet_ge hR hdiam)
    (rieszBound_rescaleCenterSet hE x₀ hR hRiesz)
    ⟨(le_div_iff₀ hR).mpr (by linarith [hR₀.1]), (div_le_iff₀ hR).mpr (by linarith [hR₀.2])⟩
    N k' hk'_ge hk'_lt ⟨z, hzE, rfl⟩ hwB' (by
      rwa [scaleJumpAmp_rescaleCenterSet hE.nonempty x₀ hR _ hU₀,
        scaleJumpAmp_rescaleCenterSet hE.nonempty x₀ hR _ hU₀, hw_eq])
  exact ⟨j₁, j_end, hj₁, hj_end, hΨ, fun j hj ↦
    let ⟨r, hr, hwr, hk'r⟩ := hcov j hj; ⟨r, hr, ⟨w, hwr, hw_eq⟩, hk'r⟩⟩

/-- Translation- and scale-invariant `stopNFCubes` bounded-overlap packing inequality on
`B(x₀, R)`. -/
lemma sum_measure_stopNF_le_ball {R₀ : ℝ} (hR₀ : R₀ ∈ Set.Icc (2 * R) ((5 / 2 : ℝ) * R))
    (H : NetHierarchy (rescaleCenterSet x₀ R E ∩ Metric.closedBall 0 4)) (N : ℕ) {cF cN : ℝ}
    (hcF : P.KOv * (2 * P.δV + 5 * P.δErr + P.δMono) ≤ cF) (hcN : P.KOv * P.δMono ≤ cN) :
    ∑ q ∈ stopNFCubes P hn hC_Riesz H inter_subset_left
        (isADRegularSetWith_rescaleCenterSet hE x₀ hR) (ediam_rescaleCenterSet_ge hR hdiam)
        (rieszBound_rescaleCenterSet hE x₀ hR hRiesz) (R₀ / R) N,
        μH[n] ((fun w ↦ x₀ + R • w) '' H.cube q.1 q.2) ≤
      ENNReal.ofReal (P.KOv * P.U₀) * μH[n] (E ∩ Metric.closedBall x₀ (3 * R)) +
      ENNReal.ofReal cF *
        (∑ p ∈ P.finFlat hn hC_Riesz H inter_subset_left
            (isADRegularSetWith_rescaleCenterSet hE x₀ hR) (ediam_rescaleCenterSet_ge hR hdiam)
            (rieszBound_rescaleCenterSet hE x₀ hR hRiesz) (R₀ / R) (N + 2 * P.m₀),
          μH[n] ((fun w ↦ x₀ + R • w) '' H.cube p.1 p.2)) +
      ENNReal.ofReal cN *
        (∑ p ∈ P.finNonFlat hn hC_Riesz H inter_subset_left
            (isADRegularSetWith_rescaleCenterSet hE x₀ hR) (ediam_rescaleCenterSet_ge hR hdiam)
            (rieszBound_rescaleCenterSet hE x₀ hR hRiesz) (R₀ / R) (N + 2 * P.m₀),
          μH[n] ((fun w ↦ x₀ + R • w) '' H.cube p.1 p.2)) +
      ENNReal.ofReal (P.KOv * P.U₀) *
        (∑ p ∈ P.finBad hn hC_Riesz H inter_subset_left
            (isADRegularSetWith_rescaleCenterSet hE x₀ hR) (ediam_rescaleCenterSet_ge hR hdiam)
            (rieszBound_rescaleCenterSet hE x₀ hR hRiesz) (R₀ / R) (N + 2 * P.m₀),
          μH[n] ((fun w ↦ x₀ + R • w) '' H.cube p.1 p.2)) := by
  have hR₀' : R₀ / R ∈ Set.Icc (2 : ℝ) (5 / 2) :=
    ⟨(le_div_iff₀ hR).mpr (by linarith [hR₀.1]), (div_le_iff₀ hR).mpr (by linarith [hR₀.2])⟩
  have hpush : ∀ (c : ℝ≥0∞) (S : Finset (ℕ × EuclideanSpace ℝ (Fin (n + 1)))),
      ENNReal.ofReal (R ^ n) * (c * ∑ p ∈ S, μH[n] (H.cube p.1 p.2)) =
        c * ∑ p ∈ S, μH[n] ((fun w ↦ x₀ + R • w) '' H.cube p.1 p.2) := fun c S ↦ by
    rw [mul_left_comm, Finset.mul_sum]; simp only [← hausdorffMeasure_affine_image' (n := n) x₀ hR]
  have hsc := mul_le_mul_right (sum_measure_stopNF_le_of_le P hn hC_Riesz H rfl
    (isADRegularSetWith_rescaleCenterSet hE x₀ hR) (ediam_rescaleCenterSet_ge hR hdiam)
    (rieszBound_rescaleCenterSet hE x₀ hR hRiesz) hR₀' N hcF hcN) (ENNReal.ofReal (R ^ n))
  rw [Finset.mul_sum] at hsc; simp only [mul_add, hpush] at hsc
  simpa only [← hausdorffMeasure_affine_image' (n := n) x₀ hR,
    mul_left_comm (ENNReal.ofReal (R ^ n)), affine_image_rescaleCenterSet_closedBall3 x₀ hR E]
    using hsc

end BallFixed

/-- Translation- and scale-invariant uniform Corona packing theorem on `B(x₀, R)`. -/
theorem sum_measure_finCubesBelow_le_ball {C C_Riesz : ℝ} (P : CoronaParams n C)
    (hn : 1 ≤ n) (hC_Riesz : 0 < C_Riesz)
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : IsADRegularSetWith n C E)
    {x₀ : EuclideanSpace ℝ (Fin (n + 1))} (hx₀ : x₀ ∈ E) {R : ℝ} (hR : 0 < R)
    (hdiam : ENNReal.ofReal (2 * R) ≤ Metric.ediam E)
    (hRiesz : ∀ ⦃f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ⦄, MemLp f 2 (μH[n].restrict E) →
      ∫⁻ x in Eᶜ, ENNReal.ofReal (Metric.infDist x E *
        ‖fderiv ℝ (vectorRieszLayerPotential n E f) x‖ ^ 2) ∂volume ≤
        ENNReal.ofReal C_Riesz * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[n])
    {R₀ : ℝ} (hR₀ : R₀ ∈ Set.Icc (2 * R) ((5 / 2 : ℝ) * R))
    (hR₀_cut : ∑' m : ℕ, μH[n] {z ∈ E ∩ Metric.closedBall x₀ (3 * R) |
        |dist z x₀ - R₀| ≤ 22 * tenScale (P.kInit + m) * R} ≤
      ENNReal.ofReal (100 * tenScale P.kInit) * μH[n] (E ∩ Metric.closedBall x₀ (3 * R)))
    (H : NetHierarchy (rescaleCenterSet x₀ R E ∩ Metric.closedBall 0 4)) (N : ℕ) :
    ∑ p ∈ P.finCubesBelow hn hC_Riesz H inter_subset_left
        (isADRegularSetWith_rescaleCenterSet hE x₀ hR) (ediam_rescaleCenterSet_ge hR hdiam)
        (rieszBound_rescaleCenterSet hE x₀ hR hRiesz) (R₀ / R) N,
        μH[n] ((fun w ↦ x₀ + R • w) '' H.cube p.1 p.2) ≤
      ENNReal.ofReal (coronaPackConst P C_Riesz * R ^ n) := by
  let E' := rescaleCenterSet x₀ R E
  have hcut' : ∑' m : ℕ, μH[n] {w ∈ E' ∩ Metric.closedBall 0 3 |
        |‖w‖ - R₀ / R| ≤ 22 * tenScale (P.kInit + m)} ≤
      ENNReal.ofReal (100 * tenScale P.kInit) * μH[n] (E' ∩ Metric.closedBall 0 3) := by
    refine ennreal_le_of_mul_le_mul_left' (ENNReal.ofReal_pos.mpr (pow_pos hR n)).ne'
      ENNReal.ofReal_ne_top ?_
    rw [← ENNReal.tsum_mul_left]
    simp_rw [show ∀ m : ℕ, ENNReal.ofReal (R ^ n) * μH[n] {w ∈ E' ∩ Metric.closedBall 0 3 |
          |‖w‖ - R₀ / R| ≤ 22 * tenScale (P.kInit + m)} =
        μH[n] {z ∈ E ∩ Metric.closedBall x₀ (3 * R) |
          |dist z x₀ - R₀| ≤ 22 * tenScale (P.kInit + m) * R} from fun m ↦ by
      rw [← hausdorffMeasure_affine_image' (n := n) x₀ hR]; congr 1; ext z
      simp only [mem_image, mem_ofPred_eq, mem_inter_iff, Metric.mem_closedBall, dist_eq_norm]
      refine ⟨fun ⟨w, ⟨⟨hwE', hw3⟩, hw_slab⟩, hw⟩ ↦ ?_, fun ⟨⟨hzE, hz3⟩, hz_slab⟩ ↦ ?_⟩
      · subst hw; have hzw : ‖(x₀ + R • w) - x₀‖ = R * ‖w‖ := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hR.le]
        refine ⟨⟨(mem_rescaleCenterSet_iff hR.ne').mp hwE', by
          rw [hzw]; nlinarith [show ‖w‖ ≤ 3 by simpa [sub_zero] using hw3]⟩, ?_⟩
        rw [hzw, show R * ‖w‖ - R₀ = R * (‖w‖ - R₀ / R) by field_simp [hR.ne'], abs_mul,
          abs_of_pos hR]; nlinarith
      · refine ⟨R⁻¹ • (z - x₀), ⟨⟨⟨z, hzE, rfl⟩, ?_⟩, ?_⟩,
          by simp [smul_smul, mul_inv_cancel₀ hR.ne']⟩
        · rw [sub_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), inv_mul_le_iff₀ hR]
          linarith
        · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le),
            show R⁻¹ * ‖z - x₀‖ - R₀ / R = R⁻¹ * (‖z - x₀‖ - R₀) by ring, abs_mul,
            abs_of_pos (inv_pos.mpr hR), inv_mul_le_iff₀ hR]; linarith]
    refine hR₀_cut.trans_eq ?_
    rw [← affine_image_rescaleCenterSet_closedBall3 x₀ hR E,
      hausdorffMeasure_affine_image' (n := n) x₀ hR, mul_left_comm]
  have hsc := mul_le_mul_right (sum_measure_finCubesBelow_le P hn hC_Riesz H rfl
    (isADRegularSetWith_rescaleCenterSet hE x₀ hR) (zero_mem_rescaleCenterSet R hx₀)
    (ediam_rescaleCenterSet_ge hR hdiam) (rieszBound_rescaleCenterSet hE x₀ hR hRiesz)
    ⟨(le_div_iff₀ hR).mpr (by linarith [hR₀.1]), (div_le_iff₀ hR).mpr (by linarith [hR₀.2])⟩
    hcut' N) (ENNReal.ofReal (R ^ n))
  rw [Finset.mul_sum] at hsc; simp_rw [← hausdorffMeasure_affine_image' (n := n) x₀ hR] at hsc
  exact hsc.trans_eq (by rw [← ENNReal.ofReal_mul (pow_nonneg hR.le n), mul_comm (R ^ n)])

end BallScaleRescaling

end

end PaperLib.Analysis.QuantitativeRectifiability
