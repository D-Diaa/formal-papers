module

public import PaperLib.Dynamics.YoungTower.RenewalMixing

import PaperLib.Dynamics.YoungTower.HyperbolicTower
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Spectral-Gap Contraction and Exponential Decay of Correlations on Gibbs–Markov Towers

Proves exponential decay of correlations under standard Lean axioms for countable full-branch
Gibbs–Markov Young towers with aperiodic piece-constant roofs and exponential return-time tails
(Young 1998, Theorem 2; Korepanov–Kosloff–Melbourne 2019, Corollary 2.9), together with its
specialization to base full-branch Gibbs–Markov maps, by combining Frobenius cone `L^1`
cancellation with the block Lasota–Yorke inequality from `RenewalMixing`.

## Main declarations

- `Dynamics.IsFullBranchGibbsMarkov.exponential_decay_of_correlations_tower`
- `Dynamics.IsFullBranchGibbsMarkov.exponential_decay_of_correlations_base`
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

open PaperLib.Dynamics

namespace Dynamics

namespace IsFullBranchGibbsMarkov

open PaperLib.Dynamics.IsFullBranchGibbsMarkov

variable {Q J : Type*} [MetricSpace Q] [CompleteSpace Q] [MeasurableSpace Q] [BorelSpace Q]
  [Countable J] [Nonempty J]
  {fbar : Q → Q} {m νbar : Measure Q} {P : J → Set Q} {β₁ : ℝ}

private lemma exists_pow_le_of_lt_one {α ε : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hε : 0 < ε) :
    ∃ n : ℕ, α ^ n ≤ ε := by
  rcases Filter.eventually_atTop.mp
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hα0 hα1).eventually (gt_mem_nhds hε)) with ⟨n, hn⟩
  exact ⟨n, (hn n le_rfl).le⟩

/-! ### Section 3: Strict `L^1` Cone Contraction via Frobenius Coupling -/

private lemma exists_word_of_iterate_mem_biUnion {Q J : Type*} {fbar : Q → Q} {P : J → Set Q}
    {F : Finset J} :
    ∀ {m : ℕ} {x : Q}, (∀ i < m, fbar^[i] x ∈ ⋃ j ∈ F, P j) →
      ∃ w : List J, w.length = m ∧ (∀ j ∈ w, j ∈ F) ∧ x ∈ wordPiece fbar P w
  | 0, x, _ => ⟨[], rfl, fun _ h ↦ False.elim (List.not_mem_nil h), Set.mem_univ x⟩
  | m + 1, x, hx => by
    rcases Set.mem_iUnion₂.mp (hx 0 (Nat.zero_lt_succ m)) with ⟨j₀, hj₀, hxj₀⟩
    obtain ⟨w', hw'len, hw'F, hfw'⟩ := exists_word_of_iterate_mem_biUnion (F := F) (m := m)
      (x := fbar x) fun i hi ↦ by
        simpa [Function.iterate_succ_apply] using hx (i + 1) (Nat.succ_lt_succ hi)
    exact ⟨j₀ :: w', by simp [hw'len],
      fun j hj ↦ (List.mem_cons.mp hj).elim (fun h ↦ h ▸ hj₀) (hw'F j),
      ⟨hxj₀, hfw'⟩⟩

private lemma normWordWeight_ge_pow_of_subset (h : IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {γ₀ : ℝ} (hγ₀_pos : 0 < γ₀) (hγ₀_le1 : γ₀ ≤ 1) {F : Finset J}
    (hF_lb : ∀ j ∈ F, ∀ z : Q, γ₀ ≤ h.normWeight j z) :
    ∀ {v : List J} {K : ℕ}, (∀ j ∈ v, j ∈ F) → v.length ≤ K → ∀ y : Q,
      γ₀ ^ K ≤ h.normWordWeight v y := by
  have hind : ∀ (v : List J), (∀ j ∈ v, j ∈ F) → ∀ y : Q,
      γ₀ ^ v.length ≤ h.normWordWeight v y := by
    intro v; induction v with
    | nil => intro _ y; simp
    | cons a v ih =>
      intro hv y
      rw [List.length_cons, pow_succ', h.normWordWeight_cons]
      exact mul_le_mul (hF_lb a (hv a List.mem_cons_self) _)
        (ih (fun j hj ↦ hv j (List.mem_cons_of_mem a hj)) y)
        (pow_nonneg hγ₀_pos.le _) (h.normWeight_pos a _).le
  intro v K hv hlen y
  exact (pow_le_pow_of_le_one hγ₀_pos.le hγ₀_le1 hlen).trans (hind v hv y)

private lemma exists_good_cone_set (h : IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} (hRm : Measurable Rbar) (hR : ∀ y, 1 ≤ Rbar y)
    (hInt : Integrable (fun y ↦ (Rbar y : ℝ)) νbar)
    {θ₀ Mcone δB : ℝ} (hθ₀ : 0 < θ₀) (hMcone : 0 < Mcone)
    (hint_2θ₀ : Integrable (fun p : YoungTower Rbar ↦ Real.exp (2 * θ₀ * (p.level : ℝ)))
      (YoungTower.measure νbar Rbar))
    (hδB : 0 < δB) (F_gcd : Finset J) (hFgcd_ne : F_gcd.Nonempty) :
    ∃ (H_lvl m_cyl : ℕ) (F_base : Finset J) (S_good : Set (YoungTower Rbar)),
      1 ≤ m_cyl ∧ F_base.Nonempty ∧ F_gcd ⊆ F_base ∧ MeasurableSet S_good ∧
      Real.exp (θ₀ * (H_lvl : ℝ)) * δB⁻¹ * Mcone * β₁ ^ m_cyl ≤ 1 / 8 ∧
      (∀ p ∈ S_good, p.level < H_lvl ∧
        ∃ w : List J, w.length = m_cyl ∧ (∀ j ∈ w, j ∈ F_base) ∧
          p.baseProj ∈ wordPiece fbar P w) ∧
      (∀ {φ : YoungTower Rbar → ℝ} {A B : ℝ}, HasWeightedBounds θ₀ φ A B →
        A ≤ Mcone * ∫ p, |φ p| ∂(YoungTower.measure νbar Rbar) →
        ∫ p in S_goodᶜ, |φ p| ∂(YoungTower.measure νbar Rbar) ≤
          (1 / 8 : ℝ) * ∫ p, |φ p| ∂(YoungTower.measure νbar Rbar)) := by
  classical
  have : IsProbabilityMeasure νbar := h.isProbabilityMeasure_inv
  let μΔ := YoungTower.measure νbar Rbar
  have : IsProbabilityMeasure μΔ := YoungTower.isProbabilityMeasure_measure hRm hR hInt
  set I_exp2 : ℝ := ∫ p, Real.exp (2 * θ₀ * (p.level : ℝ)) ∂μΔ
  have hI_exp2_pos : 0 < I_exp2 :=
    lt_of_lt_of_le zero_lt_one <| (by simp : (1 : ℝ) = ∫ _p, (1 : ℝ) ∂μΔ).trans_le
      (integral_mono (integrable_const 1) hint_2θ₀ fun p ↦ Real.one_le_exp (by positivity))
  obtain ⟨H_lvl0, hH_lvl0⟩ := exists_pow_le_of_lt_one (Real.exp_pos (-θ₀)).le
    (Real.exp_lt_one_iff.mpr (by linarith)) (show 0 < 1 / (16 * Mcone * I_exp2) by positivity)
  set H_lvl : ℕ := H_lvl0 + 1
  set L_flat : ℝ := Real.exp (θ₀ * (H_lvl : ℝ)) * δB⁻¹ * Mcone
  obtain ⟨m_cyl0, hm_cyl0⟩ := exists_pow_le_of_lt_one h.beta_pos.le h.beta_lt_one
    (show 0 < 1 / (8 * (L_flat + 1)) by positivity)
  set m_cyl : ℕ := m_cyl0 + 1
  have hm_cyl_flat : L_flat * β₁ ^ m_cyl ≤ 1 / 8 := calc
    L_flat * β₁ ^ m_cyl ≤ (L_flat + 1) * β₁ ^ m_cyl0 :=
      mul_le_mul (by linarith)
        (pow_le_pow_of_le_one h.beta_pos.le h.beta_lt_one.le (Nat.le_succ _))
        (pow_nonneg h.beta_pos.le _) (by positivity)
    _ ≤ (L_flat + 1) * (1 / (8 * (L_flat + 1))) :=
        mul_le_mul_of_nonneg_left hm_cyl0 (by positivity)
    _ = 1 / 8 := by field_simp [show (L_flat + 1 : ℝ) ≠ 0 by positivity]
  set ε_F : ℝ := 1 / (16 * Mcone * Real.exp (θ₀ * (H_lvl : ℝ)) * (H_lvl : ℝ) * (m_cyl : ℝ))
  have hε_F_pos : 0 < ε_F := by positivity
  have hhasSum_P : HasSum (fun j : J ↦ νbar.real (P j)) 1 := by
    have hlin : (∑' j : J, νbar (P j)) = 1 := by
      rw [← measure_iUnion h.pairwise_disjoint h.measurableSet_piece, h.iUnion_piece, measure_univ]
    have hsum_r : Summable (fun j : J ↦ νbar.real (P j)) :=
      ENNReal.summable_toReal (by rw [hlin]; exact ENNReal.one_ne_top)
    have htsum_r : (∑' j : J, νbar.real (P j)) = 1 := by
      have hto := congrArg ENNReal.toReal hlin
      rwa [ENNReal.tsum_toReal_eq fun j ↦ measure_ne_top νbar _, ENNReal.toReal_one] at hto
    exact htsum_r ▸ hsum_r.hasSum
  obtain ⟨F₀, hF₀⟩ := Filter.eventually_atTop.mp
    ((tendsto_order.mp hhasSum_P).1 (1 - ε_F) (by linarith))
  let F_base : Finset J := F₀ ∪ F_gcd
  have hU_meas : MeasurableSet (⋃ j ∈ F_base, P j) :=
    F_base.measurableSet_biUnion fun j _ ↦ h.measurableSet_piece j
  have hF_compl : νbar.real (⋃ j ∈ F_base, P j)ᶜ ≤ ε_F := by
    have hsum_eq : νbar.real (⋃ j ∈ F_base, P j) = ∑ j ∈ F_base, νbar.real (P j) := by
      rw [measureReal_def, measure_biUnion_finset
        (fun i _ j _ hij ↦ h.pairwise_disjoint hij) fun j _ ↦ h.measurableSet_piece j,
        ENNReal.toReal_sum fun j _ ↦ measure_ne_top νbar _]
      rfl
    have hgt : 1 - ε_F < νbar.real (⋃ j ∈ F_base, P j) :=
      hsum_eq ▸ hF₀ F_base Finset.subset_union_left
    have hsum_c := measureReal_add_measureReal_compl (μ := νbar) hU_meas
    rw [probReal_univ] at hsum_c; linarith
  let S_good : Set (YoungTower Rbar) :=
    { p | p.level < H_lvl } ∩
      ⋂ i ∈ Finset.range m_cyl,
        YoungTower.baseProj ⁻¹' (fbar^[i] ⁻¹' (⋃ j ∈ F_base, P j))
  have hS_meas : MeasurableSet S_good :=
    (measurableSet_lt YoungTower.measurable_level measurable_const).inter
      ((Finset.range m_cyl).measurableSet_biInter fun i _ ↦
        YoungTower.measurable_baseProj ((h.measurable_f.iterate i) hU_meas))
  have hbad_meas : μΔ.real ({ p : YoungTower Rbar | p.level < H_lvl } ∩
      (⋂ i ∈ Finset.range m_cyl,
        YoungTower.baseProj ⁻¹' (fbar^[i] ⁻¹' (⋃ j ∈ F_base, P j)))ᶜ) ≤
      (H_lvl : ℝ) * (m_cyl : ℝ) * ε_F := by
    let B_bad : Set Q := ⋃ i ∈ Finset.range m_cyl, fbar^[i] ⁻¹' (⋃ j ∈ F_base, P j)ᶜ
    have hB_meas : MeasurableSet B_bad :=
      (Finset.range m_cyl).measurableSet_biUnion fun i _ ↦
        (h.measurable_f.iterate i) hU_meas.compl
    have hB_le : νbar.real B_bad ≤ (m_cyl : ℝ) * ε_F := by
      have h1 : νbar B_bad ≤ ∑ i ∈ Finset.range m_cyl, νbar (fbar^[i] ⁻¹' (⋃ j ∈ F_base, P j)ᶜ) :=
        measure_biUnion_finset_le _ _
      have h2 : ∀ i : ℕ, νbar (fbar^[i] ⁻¹' (⋃ j ∈ F_base, P j)ᶜ) = νbar (⋃ j ∈ F_base, P j)ᶜ :=
        fun i ↦ (h.measurePreserving_inv.iterate i).measure_preimage
          hU_meas.compl.nullMeasurableSet
      simp_rw [h2] at h1
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
      have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
        (measure_ne_top _ _)) h1
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ← measureReal_def] at hto
      exact (measureReal_def _ _ ▸ hto).trans (mul_le_mul_of_nonneg_left hF_compl
        (Nat.cast_nonneg _))
    let T_bad : Set (YoungTower Rbar) := { p | p.level < H_lvl ∧ p.baseProj ∈ B_bad }
    have hT_meas : MeasurableSet T_bad :=
      (measurableSet_lt YoungTower.measurable_level measurable_const).inter
        (YoungTower.measurable_baseProj hB_meas)
    have hsub_T : ({ p : YoungTower Rbar | p.level < H_lvl } ∩
        (⋂ i ∈ Finset.range m_cyl,
          YoungTower.baseProj ⁻¹' (fbar^[i] ⁻¹' (⋃ j ∈ F_base, P j)))ᶜ) ⊆ T_bad := by
      rintro p ⟨hlv, hnot⟩
      refine ⟨hlv, ?_⟩
      simp only [Set.mem_compl_iff, Set.mem_iInter, Finset.mem_range, Set.mem_preimage] at hnot
      rcases Classical.not_forall.mp hnot with ⟨i, hi_not⟩
      rcases Classical.not_imp.mp hi_not with ⟨hi_lt, hp_not⟩
      exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr hi_lt, hp_not⟩
    have hZR_ge1 : (1 : ℝ≥0∞) ≤ ∫⁻ y, (Rbar y : ℝ≥0∞) ∂νbar :=
      (by simp : (1 : ℝ≥0∞) = ∫⁻ _y, (1 : ℝ≥0∞) ∂νbar).trans_le
        (lintegral_mono fun y ↦ by exact_mod_cast hR y)
    have hraw_le : μΔ T_bad ≤ (H_lvl : ℝ≥0∞) * νbar B_bad := by
      dsimp only [μΔ]
      rw [YoungTower.measure_def, smul_apply, smul_eq_mul,
        YoungTower.rawMeasure_apply hRm hT_meas]
      have hinv_le1 : (∫⁻ y, (Rbar y : ℝ≥0∞) ∂νbar)⁻¹ ≤ 1 :=
        (ENNReal.inv_le_inv.mpr hZR_ge1).trans_eq inv_one
      have htsum_eq : (∑' k : ℕ, νbar { x : Q | ∃ hk : k < Rbar x,
          (⟨x, k, hk⟩ : YoungTower Rbar) ∈ T_bad }) =
          ∑ k ∈ Finset.range H_lvl, νbar { x : Q | ∃ hk : k < Rbar x,
            (⟨x, k, hk⟩ : YoungTower Rbar) ∈ T_bad } :=
        tsum_eq_sum fun k hk ↦ by
          have hk_ge : H_lvl ≤ k := by simpa [Finset.mem_range] using hk
          refine (congrArg νbar (Set.ext fun x ↦ ?_)).trans measure_empty
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, T_bad, not_exists]
          intro _ hbad; exact absurd hbad.1 (by omega)
      calc (∫⁻ y, (Rbar y : ℝ≥0∞) ∂νbar)⁻¹ * ∑' k : ℕ, _
          ≤ 1 * ∑ k ∈ Finset.range H_lvl, νbar B_bad := by
            rw [htsum_eq]
            exact mul_le_mul hinv_le1
              (Finset.sum_le_sum fun k _ ↦ measure_mono fun x ⟨_, _, hxB⟩ ↦ hxB)
              zero_le zero_le_one
        _ = (H_lvl : ℝ≥0∞) * νbar B_bad := by simp [nsmul_eq_mul]
    have hto := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (measure_ne_top _ _))
      ((measure_mono hsub_T).trans hraw_le)
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ← measureReal_def] at hto
    exact (measureReal_def _ _ ▸ hto).trans
      ((mul_le_mul_of_nonneg_left hB_le (Nat.cast_nonneg _)).trans_eq (by ring))
  refine ⟨H_lvl, m_cyl, F_base, S_good, Nat.succ_le_succ (Nat.zero_le _),
    hFgcd_ne.mono Finset.subset_union_right, Finset.subset_union_right, hS_meas, hm_cyl_flat,
    fun p ⟨hlv, hmem⟩ ↦ ⟨hlv, exists_word_of_iterate_mem_biUnion fun i hi ↦ by
      simpa using Set.mem_iInter₂.mp hmem i (Finset.mem_range.mpr hi)⟩,
    fun {φ A B} hφ hA_le ↦ ?_⟩
  set I₁ : ℝ := ∫ p, |φ p| ∂μΔ
  have hI₁_nn : 0 ≤ I₁ := integral_nonneg fun _ ↦ abs_nonneg _
  let S_hi : Set (YoungTower Rbar) := { p | H_lvl ≤ p.level }
  let S_mid : Set (YoungTower Rbar) := { p | p.level < H_lvl } ∩
    (⋂ i ∈ Finset.range m_cyl, YoungTower.baseProj ⁻¹' (fbar^[i] ⁻¹' (⋃ j ∈ F_base, P j)))ᶜ
  have hhi_m : MeasurableSet S_hi := measurableSet_le measurable_const YoungTower.measurable_level
  have hmid_m : MeasurableSet S_mid :=
    (measurableSet_lt YoungTower.measurable_level measurable_const).inter
      ((Finset.range m_cyl).measurableSet_biInter fun i _ ↦
        YoungTower.measurable_baseProj ((h.measurable_f.iterate i) hU_meas)).compl
  have hcompl_sub : S_goodᶜ ⊆ S_hi ∪ S_mid := fun p hp ↦ by
    by_cases hlv : p.level < H_lvl
    · exact Or.inr ⟨hlv, fun hall ↦ hp ⟨hlv, hall⟩⟩
    · exact Or.inl (not_lt.mp hlv)
  have hint_abs := hφ.abs.integrable hRm hθ₀.le hint_2θ₀
  have hsplit_int : ∫ p in S_goodᶜ, |φ p| ∂μΔ ≤
      ∫ p in S_hi, |φ p| ∂μΔ + ∫ p in S_mid, |φ p| ∂μΔ := by
    rw [← integral_indicator hS_meas.compl, ← integral_indicator hhi_m,
      ← integral_indicator hmid_m,
      ← integral_add (hint_abs.indicator hhi_m) (hint_abs.indicator hmid_m)]
    refine integral_mono (hint_abs.indicator hS_meas.compl)
      ((hint_abs.indicator hhi_m).add (hint_abs.indicator hmid_m)) fun p ↦ ?_
    by_cases hp : p ∈ S_goodᶜ
    · rcases hcompl_sub hp with h1 | h2
      · dsimp only [Pi.add_apply]; simp only [Set.indicator_of_mem hp, Set.indicator_of_mem h1]
        exact le_add_of_nonneg_right (Set.indicator_apply_nonneg fun _ ↦ abs_nonneg _)
      · dsimp only [Pi.add_apply]; simp only [Set.indicator_of_mem hp, Set.indicator_of_mem h2]
        exact le_add_of_nonneg_left (Set.indicator_apply_nonneg fun _ ↦ abs_nonneg _)
    · dsimp only [Pi.add_apply]; simp only [Set.indicator_of_notMem hp]
      exact add_nonneg (Set.indicator_apply_nonneg fun _ ↦ abs_nonneg _)
        (Set.indicator_apply_nonneg fun _ ↦ abs_nonneg _)
  have hhi_bound : ∫ p in S_hi, |φ p| ∂μΔ ≤ (1 / 16 : ℝ) * I₁ := by
    have hpt : ∀ p ∈ S_hi, |φ p| ≤
        (A * (Real.exp (-θ₀)) ^ H_lvl0) * Real.exp (2 * θ₀ * (p.level : ℝ)) := fun p hp ↦ by
      have hp0 : H_lvl0 ≤ p.level := le_trans (Nat.le_succ _) hp
      have hexp : Real.exp (θ₀ * (p.level : ℝ)) ≤
          (Real.exp (-θ₀)) ^ H_lvl0 * Real.exp (2 * θ₀ * (p.level : ℝ)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hle : (H_lvl0 : ℝ) ≤ (p.level : ℝ) := by exact_mod_cast hp0
        nlinarith
      exact (hφ.2.2.1 p).trans
        ((mul_le_mul_of_nonneg_left hexp hφ.1).trans_eq (by ring))
    have h1 := setIntegral_mono_on hint_abs.integrableOn
      (hint_2θ₀.const_mul (A * (Real.exp (-θ₀)) ^ H_lvl0)).integrableOn hhi_m hpt
    have h2 : ∫ p in S_hi, (A * (Real.exp (-θ₀)) ^ H_lvl0) *
        Real.exp (2 * θ₀ * (p.level : ℝ)) ∂μΔ ≤
        (A * (Real.exp (-θ₀)) ^ H_lvl0) * I_exp2 := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (setIntegral_le_integral hint_2θ₀ (ae_of_all _ fun _ ↦ (Real.exp_pos _).le))
        (mul_nonneg hφ.1 (pow_nonneg (Real.exp_pos _).le _))
    have h3 : (A * (Real.exp (-θ₀)) ^ H_lvl0) * I_exp2 ≤ (1 / 16 : ℝ) * I₁ := calc
      (A * (Real.exp (-θ₀)) ^ H_lvl0) * I_exp2
        ≤ ((Mcone * I₁) * (1 / (16 * Mcone * I_exp2))) * I_exp2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hA_le hH_lvl0 (pow_nonneg (Real.exp_pos _).le _)
              (mul_nonneg hMcone.le hI₁_nn)) hI_exp2_pos.le
      _ = (1 / 16 : ℝ) * I₁ := by field_simp [hMcone.ne', hI_exp2_pos.ne']
    exact h1.trans (h2.trans h3)
  have hmid_bound : ∫ p in S_mid, |φ p| ∂μΔ ≤ (1 / 16 : ℝ) * I₁ := by
    have hpt : ∀ p ∈ S_mid, |φ p| ≤ A * Real.exp (θ₀ * (H_lvl : ℝ)) := fun p hp ↦
      (hφ.2.2.1 p).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (by exact_mod_cast hp.1.le) hθ₀.le)) hφ.1)
    have h1 := setIntegral_mono_on hint_abs.integrableOn
      (integrableOn_const (hs := measure_ne_top _ _)) hmid_m hpt
    rw [setIntegral_const, smul_eq_mul] at h1
    have h2 : μΔ.real S_mid * (A * Real.exp (θ₀ * (H_lvl : ℝ))) ≤ (1 / 16 : ℝ) * I₁ := calc
      μΔ.real S_mid * (A * Real.exp (θ₀ * (H_lvl : ℝ)))
        ≤ ((H_lvl : ℝ) * (m_cyl : ℝ) * ε_F) * ((Mcone * I₁) * Real.exp (θ₀ * (H_lvl : ℝ))) :=
          mul_le_mul hbad_meas
            (mul_le_mul_of_nonneg_right hA_le (Real.exp_pos _).le)
            (mul_nonneg hφ.1 (Real.exp_pos _).le) (by positivity)
      _ = (1 / 16 : ℝ) * I₁ := by
            dsimp only [ε_F]
            have hH_ne : (H_lvl : ℝ) ≠ 0 := by positivity
            have hm_ne : (m_cyl : ℝ) ≠ 0 := by positivity
            field_simp [hMcone.ne', (Real.exp_pos (θ₀ * (H_lvl : ℝ))).ne', hH_ne, hm_ne]
    exact h1.trans h2
  linarith

private lemma exists_cone_l1_contraction (h : IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} (hRm : Measurable Rbar) (hR : ∀ y, 1 ≤ Rbar y)
    (hInt : Integrable (fun y ↦ (Rbar y : ℝ)) νbar)
    {Rj : J → ℕ} (hRj1 : ∀ j, 1 ≤ Rj j) (hgcd : ∀ d : ℕ, (∀ j, d ∣ Rj j) → d = 1)
    (hRj_eq : ∀ j, ∀ y ∈ P j, Rbar y = Rj j)
    {θ₀ M₁ : ℝ} (hθ₀ : 0 < θ₀) (hM₁ : 1 ≤ M₁) (hβM₁ : β₁ * M₁ < 1)
    (hM₁_bound : ∀ y : Q,
      Summable (fun j : J ↦ h.normWeight j y * Real.exp (θ₀ * ((Rj j - 1 : ℕ) : ℝ))) ∧
        (∑' j : J, h.normWeight j y * Real.exp (θ₀ * ((Rj j - 1 : ℕ) : ℝ))) ≤ M₁)
    (hint_2θ₀ : Integrable (fun p : YoungTower Rbar ↦ Real.exp (2 * θ₀ * (p.level : ℝ)))
      (YoungTower.measure νbar Rbar))
    {δB Mcone : ℝ} (hδB : 0 < δB) (hMcone : 0 < Mcone) {N : ℕ} (hN : 1 ≤ N) :
    ∃ (m₁ : ℕ) (c₀ : ℝ), 1 ≤ m₁ ∧ 0 < c₀ ∧ c₀ ≤ 1 / 2 ∧
      ∀ {φ : YoungTower Rbar → ℝ} {A B : ℝ},
        HasWeightedBounds θ₀ φ A B →
        ∫ p, φ p ∂(YoungTower.measure νbar Rbar) = 0 →
        A + δB * B ≤ Mcone * ∫ p, |φ p| ∂(YoungTower.measure νbar Rbar) →
        ∫ p, |(towerTransferOp h hRj1 hRj_eq)^[m₁ * N] φ p| ∂(YoungTower.measure νbar Rbar) ≤
          (1 - c₀) * ∫ p, |φ p| ∂(YoungTower.measure νbar Rbar) := by
  classical
  have : IsProbabilityMeasure νbar := h.isProbabilityMeasure_inv
  have : Nonempty Q := h.nonempty_space
  let μΔ := YoungTower.measure νbar Rbar
  have : IsProbabilityMeasure μΔ := YoungTower.isProbabilityMeasure_measure hRm hR hInt
  obtain ⟨F_gcd, N₀, hFgcd_ne, hFgcd_th⟩ := exists_finset_threshold_of_gcd_one hRj1 hgcd
  obtain ⟨H_lvl, m_cyl, F_base, S_good, hm_cyl1, hF_ne, hFgcd_sub, hS_meas, hm_cyl_flat,
      hS_mem, hS_compl_int⟩ :=
    h.exists_good_cone_set hRm hR hInt hθ₀ hMcone hint_2θ₀ hδB F_gcd hFgcd_ne
  set R_max : ℕ := F_base.sup Rj + 1
  set m₁ : ℕ := m_cyl * R_max + N₀ + 1
  set M_step : ℕ := m₁ * N
  have hM_ge : m_cyl * R_max + N₀ ≤ M_step :=
    (by omega : m_cyl * R_max + N₀ ≤ m₁).trans
      ((Nat.mul_one m₁).symm.trans_le (Nat.mul_le_mul_left m₁ hN))
  obtain ⟨cW, hcW_pos, hcW_bounds⟩ := h.normWordWeight_bounds
  have hp_pos : ∀ j : J, 0 < cW * νbar.real (P j) := fun j ↦ by
    rcases ‹Nonempty Q› with ⟨y₀⟩
    have hb := (hcW_bounds [j] y₀).2
    rw [h.normWordWeight_cons, h.wordBranch_nil, h.normWordWeight_nil, mul_one, wordPiece_cons,
      wordPiece_nil, Set.preimage_univ, Set.inter_univ] at hb
    have hpos : 0 < cW⁻¹ * νbar.real (P j) := (h.normWeight_pos j y₀).trans_le hb
    have hν_pos : 0 < νbar.real (P j) := by
      by_contra hle; have h0 : νbar.real (P j) ≤ 0 := not_lt.mp hle
      have : cW⁻¹ * νbar.real (P j) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hcW_pos.le) h0
      linarith
    exact mul_pos hcW_pos hν_pos
  set γ₀ : ℝ := min 1 (F_base.inf' hF_ne fun j ↦ cW * νbar.real (P j))
  have hγ₀_pos : 0 < γ₀ :=
    lt_min zero_lt_one ((Finset.lt_inf'_iff hF_ne).mpr fun j _ ↦ hp_pos j)
  have hF_lb : ∀ j ∈ F_base, ∀ z : Q, γ₀ ≤ h.normWeight j z := fun j hj z ↦ by
    have hb := (hcW_bounds [j] z).1
    rw [h.normWordWeight_cons, h.wordBranch_nil, h.normWordWeight_nil, mul_one, wordPiece_cons,
      wordPiece_nil, Set.preimage_univ, Set.inter_univ] at hb
    exact ((min_le_right _ _).trans (Finset.inf'_le _ hj)).trans hb
  set γ_min : ℝ := γ₀ ^ (m_cyl + M_step)
  have hγ_min_pos : 0 < γ_min := pow_pos hγ₀_pos _
  set ZR : ℝ := ∫ y, (Rbar y : ℝ) ∂νbar
  have hZR_pos : 0 < ZR :=
    lt_of_lt_of_le zero_lt_one <| (by simp : (1 : ℝ) = ∫ _y, (1 : ℝ) ∂νbar).trans_le
      (integral_mono (integrable_const 1) hInt fun y ↦ by exact_mod_cast hR y)
  set c₀ : ℝ := min (1 / 2) (ZR⁻¹ * (γ_min / 4))
  refine ⟨m₁, c₀, by omega, lt_min (by norm_num) (by positivity), min_le_left _ _,
    fun {φ A B} hφ hmean hcone ↦ ?_⟩
  set I₁ : ℝ := ∫ p, |φ p| ∂μΔ
  have hI₁_nn : 0 ≤ I₁ := integral_nonneg fun _ ↦ abs_nonneg _
  rcases eq_or_lt_of_le hI₁_nn with hI₁0 | hI₁_pos
  · have hl1 := (h.integral_towerTransferOp_iterate_mul hRm hR hRj1 hRj_eq hθ₀ hM₁ hβM₁
      hM₁_bound hint_2θ₀ hφ M_step).2
    have hnn := integral_nonneg (μ := YoungTower.measure νbar Rbar)
      fun p ↦ abs_nonneg ((towerTransferOp h hRj1 hRj_eq)^[M_step] φ p)
    have hI0_symm : ∫ p, |φ p| ∂(YoungTower.measure νbar Rbar) = 0 := hI₁0.symm
    have hI1_zero : I₁ = 0 := hI₁0.symm
    rw [hI1_zero, mul_zero]
    rw [hI0_symm] at hl1
    dsimp only [M_step] at hl1 hnn
    linarith
  · -- Extract positive peak in `S_good` for any `ψ` with `HasWeightedBounds θ₀ ψ A B`,
    -- `∫ ψ dμΔ = 0`, `∫ |ψ| dμΔ = I₁`
    have hex_peak : ∀ {ψ : YoungTower Rbar → ℝ}, HasWeightedBounds θ₀ ψ A B →
        ∫ p, ψ p ∂μΔ = 0 → ∫ p, |ψ p| ∂μΔ = I₁ →
        ∀ y : Q, (γ_min / 8) * I₁ ≤
          (towerTransferOp h hRj1 hRj_eq)^[M_step] (fun q ↦ max (ψ q) 0)
            (YoungTower.baseIncl hR y) := fun {ψ} hψ hψ_mean hψ_I₁ y ↦ by
      let ψp : YoungTower Rbar → ℝ := fun q ↦ max (ψ q) 0
      have hψp_wb : HasWeightedBounds θ₀ ψp A B := hψ.max_zero
      have hψp_int : ∫ p, ψp p ∂μΔ = (1 / 2 : ℝ) * I₁ := by
        have hsum_id : ∀ p, 2 * ψp p = ψ p + |ψ p| := fun p ↦ by
          dsimp only [ψp]; rcases le_total 0 (ψ p) with hp | hp
          · rw [max_eq_left hp, abs_of_nonneg hp]; ring
          · rw [max_eq_right hp, abs_of_nonpos hp]; ring
        have hint2 : ∫ p, (2 * ψp p) ∂μΔ = ∫ p, (ψ p + |ψ p|) ∂μΔ :=
          integral_congr_ae (ae_of_all _ hsum_id)
        rw [integral_const_mul, integral_add (hψ.integrable hRm hθ₀.le hint_2θ₀)
          (hψ.abs.integrable hRm hθ₀.le hint_2θ₀), hψ_mean, hψ_I₁, zero_add] at hint2
        linarith
      have hcompl_le : ∫ p in S_goodᶜ, ψp p ∂μΔ ≤ (1 / 8 : ℝ) * I₁ := by
        have h1 : ∫ p in S_goodᶜ, ψp p ∂μΔ ≤ ∫ p in S_goodᶜ, |ψ p| ∂μΔ :=
          setIntegral_mono_on (hψp_wb.integrable hRm hθ₀.le hint_2θ₀).integrableOn
            (hψ.abs.integrable hRm hθ₀.le hint_2θ₀).integrableOn hS_meas.compl
            fun p _ ↦ by dsimp only [ψp]; exact max_le (le_abs_self _) (abs_nonneg _)
        have hA_le : A ≤ Mcone * ∫ p, |ψ p| ∂μΔ := by
          rw [hψ_I₁]; linarith [mul_nonneg hδB.le hψ.2.1]
        exact h1.trans ((hS_compl_int hψ hA_le).trans_eq (by rw [hψ_I₁]))
      have hgood_ge : (3 / 8 : ℝ) * I₁ ≤ ∫ p in S_good, ψp p ∂μΔ := by
        have htot := integral_add_compl hS_meas (hψp_wb.integrable hRm hθ₀.le hint_2θ₀)
        linarith
      have hex_p₀ : ∃ p₀ ∈ S_good, (1 / 4 : ℝ) * I₁ ≤ ψp p₀ := by
        by_contra hnot
        have hall : ∀ p ∈ S_good, ψp p ≤ (1 / 4 : ℝ) * I₁ := fun p hp ↦
          le_of_not_ge fun hge ↦ hnot ⟨p, hp, hge⟩
        have hle := setIntegral_mono_on (hψp_wb.integrable hRm hθ₀.le hint_2θ₀).integrableOn
          (integrableOn_const (hs := measure_ne_top _ _)) hS_meas hall
        rw [setIntegral_const, smul_eq_mul] at hle
        have hprob : μΔ.real S_good ≤ 1 := measureReal_le_one
        nlinarith
      rcases hex_p₀ with ⟨p₀, hp₀_good, hp₀_val⟩
      obtain ⟨hℓ₀_lt, w, hw_len, hw_F, hx₀_mem⟩ := hS_mem p₀ hp₀_good
      cases w with
      | nil => simp at hw_len; omega
      | cons j₀ w' =>
        have hj₀_F : j₀ ∈ F_base := hw_F j₀ List.mem_cons_self
        have hℓ₀_Rj : p₀.level < Rj j₀ := by
          have := p₀.level_lt; rwa [hRj_eq j₀ _ hx₀_mem.1] at this
        have hw_sum_le : ((j₀ :: w').map Rj).sum ≤ m_cyl * R_max := by
          have hall_le : ∀ r ∈ (j₀ :: w').map Rj, r ≤ R_max := by
            intro r hr; rcases List.mem_map.mp hr with ⟨j, hjw, rfl⟩
            exact (Finset.le_sup (hw_F j hjw)).trans (Nat.le_succ _)
          calc ((j₀ :: w').map Rj).sum ≤ ((j₀ :: w').map Rj).length * R_max :=
                List.sum_le_length_nsmul _ _ hall_le
            _ = m_cyl * R_max := by rw [List.length_map, hw_len]
        have hrem_ge : N₀ ≤ M_step - (((j₀ :: w').map Rj).sum - p₀.level) := by omega
        obtain ⟨u, hu_F, hu_sum⟩ := hFgcd_th _ hrem_ge
        have hM_id : ((j₀ :: w').map Rj).sum + (u.map Rj).sum - p₀.level = M_step := by
          have h1 : p₀.level < ((j₀ :: w').map Rj).sum := by
            simp only [List.map_cons, List.sum_cons]; omega
          omega
        have hul_le : u.length ≤ M_step := by
          have hu_le_sum : ∀ v : List J, v.length ≤ (v.map Rj).sum := fun v ↦ by
            induction v with
            | nil => simp
            | cons a v ih =>
              simp only [List.length_cons, List.map_cons, List.sum_cons]
              have := hRj1 a; omega
          have := hu_le_sum u; omega
        set z_u := h.wordBranch ((j₀ :: w') ++ u) y
        have hz_mem : z_u ∈ wordPiece fbar P (j₀ :: w') := by
          have hm := h.wordBranch_mem ((j₀ :: w') ++ u) y
          rw [wordPiece_append] at hm; exact hm.1
        have hdist_z : dist z_u p₀.baseProj ≤ β₁ ^ m_cyl := by
          rw [← hw_len]
          exact h.dist_le_of_mem_wordPiece hz_mem hx₀_mem
        have hB_le : B ≤ δB⁻¹ * Mcone * I₁ := by
          have h1 : B ≤ (Mcone * I₁) / δB := (le_div_iff₀' hδB).mpr (by linarith [hψ.1])
          exact h1.trans_eq (by ring)
        have hlip_z : |ψp ⟨z_u, p₀.level, by rwa [hRj_eq j₀ _ hz_mem.1]⟩ - ψp p₀| ≤
            (1 / 8 : ℝ) * I₁ := by
          have hl1 := hψp_wb.2.2.2 ⟨z_u, p₀.level, by rwa [hRj_eq j₀ _ hz_mem.1]⟩ p₀ rfl
          dsimp only [YoungTower.level_mk, YoungTower.baseProj_mk] at hl1
          have hexp_le : Real.exp (θ₀ * (p₀.level : ℝ)) ≤ Real.exp (θ₀ * (H_lvl : ℝ)) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast hℓ₀_lt.le) hθ₀.le)
          calc |ψp ⟨z_u, p₀.level, _⟩ - ψp p₀|
              ≤ B * Real.exp (θ₀ * (p₀.level : ℝ)) * dist z_u p₀.baseProj := hl1
            _ ≤ (δB⁻¹ * Mcone * I₁) * Real.exp (θ₀ * (H_lvl : ℝ)) * β₁ ^ m_cyl :=
                mul_le_mul (mul_le_mul hB_le hexp_le (Real.exp_pos _).le (by positivity))
                  hdist_z dist_nonneg (by positivity)
            _ = (Real.exp (θ₀ * (H_lvl : ℝ)) * δB⁻¹ * Mcone * β₁ ^ m_cyl) * I₁ := by ring
            _ ≤ (1 / 8 : ℝ) * I₁ := mul_le_mul_of_nonneg_right hm_cyl_flat hI₁_pos.le
        have hψp_z_ge : (1 / 8 : ℝ) * I₁ ≤
            ψp ⟨z_u, p₀.level, by rwa [hRj_eq j₀ _ hz_mem.1]⟩ := by
          linarith [(abs_le.mp hlip_z).1]
        have hw_lb := h.word_lower_bound_towerTransferOp hR hRj1 hRj_eq hθ₀ hM₁ hβM₁ hM₁_bound
          hψp_wb (fun _ ↦ le_max_right _ _) j₀ w' u hℓ₀_Rj y
        dsimp only at hw_lb
        rw [hM_id] at hw_lb
        have hnw_ge : γ_min ≤ h.normWordWeight ((j₀ :: w') ++ u) y :=
          h.normWordWeight_ge_pow_of_subset hγ₀_pos (min_le_left _ _) hF_lb
            (fun j hj ↦ (List.mem_append.mp hj).elim (hw_F j)
              fun hju ↦ hFgcd_sub (hu_F j hju))
            (by rw [List.length_append, hw_len]; omega) y
        calc (γ_min / 8) * I₁ = γ_min * ((1 / 8 : ℝ) * I₁) := by ring
          _ ≤ h.normWordWeight ((j₀ :: w') ++ u) y *
                ψp ⟨z_u, p₀.level, by rwa [hRj_eq j₀ _ hz_mem.1]⟩ :=
              mul_le_mul hnw_ge hψp_z_ge (by positivity) (h.normWordWeight_pos _ _).le
          _ ≤ (towerTransferOp h hRj1 hRj_eq)^[M_step] ψp (YoungTower.baseIncl hR y) := hw_lb
    -- Apply `hex_peak` to both `φ` and `-φ` to get two-sided cancellation at `(y, 0)`!
    let P_op := towerTransferOp h hRj1 hRj_eq
    let φp : YoungTower Rbar → ℝ := fun q ↦ max (φ q) 0
    let φm : YoungTower Rbar → ℝ := fun q ↦ max (-φ q) 0
    have hlin_iter : ∀ k : ℕ,
        (∀ p, P_op^[k] φ p = P_op^[k] φp p - P_op^[k] φm p) ∧
          (∀ p, P_op^[k] (fun q ↦ |φ q|) p = P_op^[k] φp p + P_op^[k] φm p) := by
      have hsum_θ₀ := fun y ↦ (hM₁_bound y).1
      intro k; induction k with
      | zero =>
        refine ⟨fun p ↦ ?_, fun p ↦ ?_⟩
        · dsimp only [Function.iterate_zero_apply, φp, φm]
          rcases le_total 0 (φ p) with hp | hp
          · rw [max_eq_left hp, max_eq_right (by linarith), sub_zero]
          · rw [max_eq_right hp, max_eq_left (by linarith), zero_sub, neg_neg]
        · dsimp only [Function.iterate_zero_apply, φp, φm]
          rcases le_total 0 (φ p) with hp | hp
          · rw [max_eq_left hp, max_eq_right (by linarith), add_zero, abs_of_nonneg hp]
          · rw [max_eq_right hp, max_eq_left (by linarith), zero_add, abs_of_nonpos hp]
      | succ k ih =>
        have hw_p := (h.hasWeightedBounds_iterate hRj1 hRj_eq hθ₀ hM₁ hβM₁ hM₁_bound
          hφ.max_zero k).2
        have hw_m := (h.hasWeightedBounds_iterate hRj1 hRj_eq hθ₀ hM₁ hβM₁ hM₁_bound
          hφ.neg.max_zero k).2
        refine ⟨fun p ↦ ?_, fun p ↦ ?_⟩
        · rw [Function.iterate_succ_apply', show P_op^[k] φ = fun q ↦ P_op^[k] φp q - P_op^[k] φm q
            from funext ih.1]
          dsimp only [P_op]
          rw [towerTransferOp_sub h hRj1 hRj_eq hsum_θ₀ hw_p.2.2.1 hw_m.2.2.1 p,
            ← Function.iterate_succ_apply' (towerTransferOp h hRj1 hRj_eq) k,
            ← Function.iterate_succ_apply' (towerTransferOp h hRj1 hRj_eq) k]
        · rw [Function.iterate_succ_apply', show P_op^[k] (fun q ↦ |φ q|) =
            fun q ↦ P_op^[k] φp q + P_op^[k] φm q from funext ih.2]
          dsimp only [P_op]
          rw [towerTransferOp_add h hRj1 hRj_eq hsum_θ₀ hw_p.2.2.1 hw_m.2.2.1 p,
            ← Function.iterate_succ_apply' (towerTransferOp h hRj1 hRj_eq) k,
            ← Function.iterate_succ_apply' (towerTransferOp h hRj1 hRj_eq) k]
    have hgap_pt : ∀ p : YoungTower Rbar,
        P_op^[M_step] (fun q ↦ |φ q|) p - |P_op^[M_step] φ p| ≥
          if p.level = 0 then (γ_min / 4) * I₁ else 0 := fun p ↦ by
      rw [(hlin_iter M_step).1 p, (hlin_iter M_step).2 p]
      have ha0 : 0 ≤ P_op^[M_step] φp p :=
        towerTransferOp_iterate_nonneg h hRj1 hRj_eq M_step (fun _ ↦ le_max_right _ _) p
      have hb0 : 0 ≤ P_op^[M_step] φm p :=
        towerTransferOp_iterate_nonneg h hRj1 hRj_eq M_step (fun _ ↦ le_max_right _ _) p
      split_ifs with hp0
      · have hp_eq : p = YoungTower.baseIncl hR p.baseProj := YoungTower.ext rfl hp0
        rw [hp_eq]
        have hpeak_p := hex_peak hφ hmean rfl p.baseProj
        have hpeak_m := hex_peak hφ.neg (by dsimp only [μΔ]; rw [integral_neg, hmean, neg_zero])
          (by simp [I₁]) p.baseProj
        rcases le_total (P_op^[M_step] φm (YoungTower.baseIncl hR p.baseProj))
            (P_op^[M_step] φp (YoungTower.baseIncl hR p.baseProj)) with hle | hle
        · rw [abs_of_nonneg (sub_nonneg.mpr hle)]; linarith
        · rw [abs_of_nonpos (sub_nonpos.mpr hle)]; linarith
      · exact sub_nonneg.mpr ((abs_sub _ _).trans (by rw [abs_of_nonneg ha0, abs_of_nonneg hb0]))
    have hw_M := (h.hasWeightedBounds_iterate hRj1 hRj_eq hθ₀ hM₁ hβM₁ hM₁_bound hφ M_step).2
    have hw_abs_M := (h.hasWeightedBounds_iterate hRj1 hRj_eq hθ₀ hM₁ hβM₁ hM₁_bound
      hφ.abs M_step).2
    let ind0 : YoungTower Rbar → ℝ :=
      ({ p : YoungTower Rbar | p.level = 0 }).indicator (fun _ ↦ (γ_min / 4) * I₁)
    have hind0_m : MeasurableSet { p : YoungTower Rbar | p.level = 0 } :=
      YoungTower.measurable_level (measurableSet_singleton 0)
    have hind0_int : Integrable ind0 μΔ := (integrable_const _).indicator hind0_m
    have hgap_ind : ∀ p, ind0 p ≤ P_op^[M_step] (fun q ↦ |φ q|) p - |P_op^[M_step] φ p| :=
      fun p ↦ by
        have hg := hgap_pt p
        dsimp only [ind0]
        by_cases hp0 : p.level = 0
        · rw [Set.indicator_of_mem (show p ∈ { q : YoungTower Rbar | q.level = 0 } from hp0)]
          simpa only [hp0, ↓reduceIte] using hg
        · rw [Set.indicator_of_notMem (show p ∉ { q : YoungTower Rbar | q.level = 0 } from hp0)]
          simpa only [hp0, ↓reduceIte] using hg
    have hint_gap := integral_mono (μ := μΔ) (f := ind0)
      (g := fun p ↦ P_op^[M_step] (fun q ↦ |φ q|) p - |P_op^[M_step] φ p|) hind0_int
      ((hw_abs_M.integrable hRm hθ₀.le hint_2θ₀).sub (hw_M.abs.integrable hRm hθ₀.le hint_2θ₀))
      hgap_ind
    rw [integral_indicator hind0_m, setIntegral_const, smul_eq_mul,
      integral_sub (hw_abs_M.integrable hRm hθ₀.le hint_2θ₀)
        (hw_M.abs.integrable hRm hθ₀.le hint_2θ₀)] at hint_gap
    have hmeas0 : μΔ.real { p : YoungTower Rbar | p.level = 0 } = ZR⁻¹ := by
      have hm0 := YoungTower.measure_baseSet (μX := νbar) hRm hR
      have hto := congrArg ENNReal.toReal hm0
      have hZR_lin : (∫⁻ x, (Rbar x : ℝ≥0∞) ∂νbar).toReal = ZR := by
        have heq : ∫⁻ x, (Rbar x : ℝ≥0∞) ∂νbar = ENNReal.ofReal ZR := by
          rw [ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun _ ↦ Nat.cast_nonneg _)]
          simp [ENNReal.ofReal_natCast]
        rw [heq, ENNReal.toReal_ofReal hZR_pos.le]
      rw [← measureReal_def, ENNReal.toReal_inv, hZR_lin] at hto
      simpa [μΔ, YoungTower.baseSet_def] using hto
    have h1_abs : ∫ p, P_op^[M_step] (fun q ↦ |φ q|) p ∂μΔ = I₁ := by
      have hd := (h.integral_towerTransferOp_iterate_mul hRm hR hRj1 hRj_eq hθ₀ hM₁ hβM₁
        hM₁_bound hint_2θ₀ hφ.abs M_step).1 (ψ := fun _ ↦ 1) (Bψ := 1)
        measurable_const (fun _ ↦ by simp)
      simpa [I₁] using hd
    rw [hmeas0, h1_abs] at hint_gap
    have hc₀_le : c₀ * I₁ ≤ ZR⁻¹ * ((γ_min / 4) * I₁) := by
      calc c₀ * I₁ ≤ (ZR⁻¹ * (γ_min / 4)) * I₁ :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hI₁_pos.le
        _ = ZR⁻¹ * ((γ_min / 4) * I₁) := by ring
    dsimp only [M_step, P_op, μΔ] at hint_gap
    linarith

/-! ### Section 4: Unified Lyapunov Contraction and Correlation Decay Theorems -/

/-- **Exponential Decay of Correlations on Gibbs–Markov Young Towers** (Young 1998, *Ann. of
Math.* 147, Theorem 2; Korepanov, Kosloff, and Melbourne 2019, *Proc. Roy. Soc. Edinburgh Sect. A*
149, Corollary 2.9), proved under standard Lean axioms. -/
theorem exponential_decay_of_correlations_tower
    (hgm : IsFullBranchGibbsMarkov fbar m νbar P β₁)
    {Rbar : Q → ℕ} (hRm : Measurable Rbar) (hR : ∀ y, 1 ≤ Rbar y)
    (hInt : Integrable (fun y ↦ (Rbar y : ℝ)) νbar)
    (hconst : ∃ Rj : J → ℕ, (∀ j, 1 ≤ Rj j) ∧
      (∀ d : ℕ, (∀ j, d ∣ Rj j) → d = 1) ∧
      (∀ j, ∀ y ∈ P j, Rbar y = Rj j))
    {C₂ β₂ : ℝ} (_hC₂ : 0 < C₂) (hβ₂_pos : 0 < β₂) (hβ₂_lt : β₂ < 1)
    (htail : ∀ j : ℕ,
      (YoungTower.measure νbar Rbar).real { p | j < Rbar p.baseProj } ≤ C₂ * β₂ ^ j) :
    ∃ C₃ > 0, ∃ β₃ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (φ ψ : YoungTower Rbar → ℝ),
        IsTowerBounded φ → IsTowerSymbolicLip φ →
        Measurable ψ → IsTowerBounded ψ →
        ∀ j : ℕ,
          |∫ p, φ p * ψ ((YoungTower.map fbar hR)^[j] p) ∂(YoungTower.measure νbar Rbar) -
            (∫ p, φ p ∂(YoungTower.measure νbar Rbar)) *
              (∫ p, ψ p ∂(YoungTower.measure νbar Rbar))| ≤
            C₃ * towerSymbolicNorm φ * towerSupNorm ψ * β₃ ^ j := by
  have : IsProbabilityMeasure νbar := hgm.isProbabilityMeasure_inv
  let μΔ := YoungTower.measure νbar Rbar
  have : IsProbabilityMeasure μΔ := YoungTower.isProbabilityMeasure_measure hRm hR hInt
  rcases hconst with ⟨Rj, hRj1, hgcd, hRj_eq⟩
  obtain ⟨θ₀, M₁, M₂, hθ₀, hM₁, hM₁_le, hβM₁_le, _, _, hint_2θ₀, hM₁_bound, hM₂_bound⟩ :=
    exists_good_theta hgm hRm hR hInt hRj1 hRj_eq hβ₂_pos hβ₂_lt htail
      (show β₁ < (1 + β₁) / 2 by linarith [hgm.beta_lt_one])
  have hβM₁ : β₁ * M₁ < 1 := hβM₁_le.trans_lt (by linarith [hgm.beta_lt_one])
  obtain ⟨δB, CL, N, hδB_pos, hδB_le1, hCL_pos, hN1, hLY⟩ :=
    hgm.exists_lasota_yorke_block hRm hR hInt hRj1 hRj_eq hθ₀ hM₁ hM₁_le hβM₁
      hM₁_bound hM₂_bound hint_2θ₀
  set Mcone : ℝ := 8 * CL
  obtain ⟨m₁, c₀, hm₁1, hc₀_pos, hc₀_le, hCone⟩ :=
    hgm.exists_cone_l1_contraction hRm hR hInt hRj1 hgcd hRj_eq hθ₀ hM₁ hβM₁
      hM₁_bound hint_2θ₀ hδB_pos (by positivity : 0 < Mcone) hN1
  set M_step : ℕ := m₁ * N
  have hM_step_pos : 1 ≤ M_step := Nat.mul_le_mul hm₁1 hN1
  set η₀ : ℝ := c₀ / (8 * CL + 1)
  have hη₀_pos : 0 < η₀ := div_pos hc₀_pos (by positivity)
  set ρM : ℝ := max (1 - (3 / 4 : ℝ) * c₀) (max (7 / 8 : ℝ) (1 - η₀ * CL))
  have hρM_pos : 0 < ρM := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 7 / 8)
    ((le_max_left _ _).trans (le_max_right _ _))
  have hρM_lt1 : ρM < 1 :=
    max_lt (by linarith) (max_lt (by norm_num) (by linarith [mul_pos hη₀_pos hCL_pos]))
  let P_op := towerTransferOp hgm hRj1 hRj_eq
  -- Unified Lyapunov step over `M_step`
  have hLyap_step : ∀ {g : YoungTower Rbar → ℝ} {A B : ℝ},
      HasWeightedBounds θ₀ g A B → ∫ p, g p ∂μΔ = 0 →
      ∃ A' B' : ℝ,
        HasWeightedBounds θ₀ (P_op^[M_step] g) A' B' ∧
          ∫ p, P_op^[M_step] g p ∂μΔ = 0 ∧
          η₀ * (A' + δB * B') + ∫ p, |P_op^[M_step] g p| ∂μΔ ≤
            ρM * (η₀ * (A + δB * B) + ∫ p, |g p| ∂μΔ) := fun {g A B} hg hg_mean ↦ by
    obtain ⟨A', B', hwb', hly'⟩ := hLY hg m₁ hm₁1
    have hmean' : ∫ p, P_op^[M_step] g p ∂μΔ = 0 := by
      have hd := (hgm.integral_towerTransferOp_iterate_mul hRm hR hRj1 hRj_eq hθ₀ hM₁ hβM₁
        hM₁_bound hint_2θ₀ hg M_step).1 (ψ := fun _ ↦ 1) (Bψ := 1)
        measurable_const (fun _ ↦ by simp)
      simp only [mul_one] at hd
      exact hd.trans hg_mean
    dsimp only [μΔ]
    set Ig : ℝ := ∫ p, |g p| ∂(YoungTower.measure νbar Rbar)
    have hIg_nn : 0 ≤ Ig := integral_nonneg fun _ ↦ abs_nonneg _
    have hS0 : 0 ≤ A + δB * B := add_nonneg hg.1 (mul_nonneg hδB_pos.le hg.2.1)
    refine ⟨A', B', hwb', hmean', ?_⟩
    by_cases hcase : A + δB * B ≤ Mcone * Ig
    · have hl1_c := hCone hg hg_mean hcase
      have h2η : η₀ * (2 * CL * Ig) ≤ (c₀ / 4) * Ig := by
        have hcoef : η₀ * (2 * CL) ≤ c₀ / 4 := by
          dsimp only [η₀]
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
          nlinarith [hc₀_pos.le, hCL_pos.le]
        exact (mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right hcoef hIg_nn)
      have h1_le_ρ : 1 - (3 / 4 : ℝ) * c₀ ≤ ρM := le_max_left _ _
      have hhalf_le : (1 / 2 : ℝ) ≤ 1 - (3 / 4 : ℝ) * c₀ := by linarith
      have hstep_a : η₀ * (A' + δB * B') ≤ (1 / 2 : ℝ) * (η₀ * (A + δB * B)) + (c₀ / 4) * Ig := by
        have hm := mul_le_mul_of_nonneg_left hly' hη₀_pos.le
        linarith
      have hstep_b : (1 / 2 : ℝ) * (η₀ * (A + δB * B)) + (1 - (3 / 4 : ℝ) * c₀) * Ig ≤
          ρM * (η₀ * (A + δB * B) + Ig) := by
        rw [mul_add ρM]
        exact add_le_add
          (mul_le_mul_of_nonneg_right (hhalf_le.trans h1_le_ρ) (mul_nonneg hη₀_pos.le hS0))
          (mul_le_mul_of_nonneg_right h1_le_ρ hIg_nn)
      dsimp only [M_step, P_op, μΔ] at hl1_c ⊢
      linarith
    · have hgt : Mcone * Ig < A + δB * B := not_le.mp hcase
      have hl1_nc := (hgm.integral_towerTransferOp_iterate_mul hRm hR hRj1 hRj_eq hθ₀ hM₁ hβM₁
        hM₁_bound hint_2θ₀ hg M_step).2
      have h78_le : (7 / 8 : ℝ) ≤ ρM := (le_max_left _ _).trans (le_max_right _ _)
      have h1η_le : 1 - η₀ * CL ≤ ρM := (le_max_right _ _).trans (le_max_right _ _)
      dsimp only [Mcone] at hgt
      have hCL_lt : 2 * CL * Ig ≤ (1 / 4 : ℝ) * (A + δB * B) := by linarith
      have hstep_a : η₀ * (A' + δB * B') ≤ (3 / 4 : ℝ) * (η₀ * (A + δB * B)) := by
        have hm := mul_le_mul_of_nonneg_left hly' hη₀_pos.le
        have hm2 := mul_le_mul_of_nonneg_left hCL_lt hη₀_pos.le
        linarith
      have hstep_b : (3 / 4 : ℝ) * (η₀ * (A + δB * B)) + Ig ≤
          (7 / 8 : ℝ) * (η₀ * (A + δB * B)) + (1 - η₀ * CL) * Ig := by
        have hm := mul_le_mul_of_nonneg_left (show 8 * CL * Ig ≤ A + δB * B by linarith) hη₀_pos.le
        linarith
      have hstep_c : (7 / 8 : ℝ) * (η₀ * (A + δB * B)) + (1 - η₀ * CL) * Ig ≤
          ρM * (η₀ * (A + δB * B) + Ig) := by
        rw [mul_add ρM]
        exact add_le_add (mul_le_mul_of_nonneg_right h78_le (mul_nonneg hη₀_pos.le hS0))
          (mul_le_mul_of_nonneg_right h1η_le hIg_nn)
      dsimp only [P_op, μΔ] at hl1_nc ⊢
      linarith
  -- Define geometric rate `β₃ := ρM ^ (1 / M_step)` and prefactor `C₃`
  set β₃ : ℝ := ρM ^ ((1 : ℝ) / (M_step : ℝ))
  have hβ₃_pos : 0 < β₃ := Real.rpow_pos_of_pos hρM_pos _
  have hβ₃_lt1 : β₃ < 1 :=
    Real.rpow_lt_one hρM_pos.le hρM_lt1 (div_pos zero_lt_one (by exact_mod_cast hM_step_pos))
  set C₃ : ℝ := (2 * η₀ + 2 + 1) / (β₃ ^ M_step)
  refine ⟨C₃, div_pos (by positivity) (pow_pos hβ₃_pos M_step), β₃, ⟨hβ₃_pos, hβ₃_lt1⟩,
    fun φ ψ hφb hφl hψm hψb j ↦ ?_⟩
  set c_φ : ℝ := ∫ p, φ p ∂μΔ
  let φ₀ : YoungTower Rbar → ℝ := fun p ↦ φ p - c_φ
  have hφ_meas : Measurable φ := by
    have hwb_raw : HasWeightedBounds θ₀ φ (towerSupNorm φ) (towerLipConst φ) :=
      ⟨towerSupNorm_nonneg φ, towerLipConst_nonneg φ,
        fun p ↦ (abs_le_towerSupNorm hφb p).trans
          (le_mul_of_one_le_right (towerSupNorm_nonneg φ) (Real.one_le_exp (by positivity))),
        fun p q hpq ↦ by
          have hl := abs_sub_le_towerLipConst hφl p q
          rw [towerSymbolicDist_eq_dist_of_le_one hgm.dist_le_one,
            ite_eq_left_iff.mpr fun hne ↦ False.elim (hne hpq)] at hl
          exact hl.trans (mul_le_mul_of_nonneg_right
            (le_mul_of_one_le_right (towerLipConst_nonneg φ) (Real.one_le_exp (by positivity)))
            dist_nonneg)⟩
    exact hwb_raw.measurable hRm
  have hφ_int : Integrable φ μΔ := by
    rcases hφb with ⟨B, _, hB⟩
    exact Integrable.of_bound hφ_meas.aestronglyMeasurable B
      (ae_of_all _ fun p ↦ by simpa [Real.norm_eq_abs] using hB p)
  have hc_le : |c_φ| ≤ towerSupNorm φ := by
    refine (norm_integral_le_integral_norm φ).trans ?_
    simpa [Real.norm_eq_abs] using integral_mono hφ_int.norm (integrable_const (towerSupNorm φ))
      fun p ↦ by simpa [Real.norm_eq_abs] using abs_le_towerSupNorm hφb p
  have hφ₀_wb : HasWeightedBounds θ₀ φ₀ (2 * towerSupNorm φ) (towerLipConst φ) :=
    ⟨mul_nonneg zero_le_two (towerSupNorm_nonneg φ), towerLipConst_nonneg φ,
      fun p ↦ by
        have h1 : |φ p - c_φ| ≤ |φ p| + |c_φ| := abs_sub _ _
        have h2 := abs_le_towerSupNorm hφb p
        exact (by linarith : |φ p - c_φ| ≤ 2 * towerSupNorm φ).trans
          (le_mul_of_one_le_right (mul_nonneg zero_le_two (towerSupNorm_nonneg φ))
            (Real.one_le_exp (by positivity))),
      fun p q hpq ↦ by
        dsimp only [φ₀]
        rw [show (φ p - c_φ) - (φ q - c_φ) = φ p - φ q by ring]
        have hl := abs_sub_le_towerLipConst hφl p q
        rw [towerSymbolicDist_eq_dist_of_le_one hgm.dist_le_one,
            ite_eq_left_iff.mpr fun hne ↦ False.elim (hne hpq)] at hl
        exact hl.trans (mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_right (towerLipConst_nonneg φ) (Real.one_le_exp (by positivity)))
          dist_nonneg)⟩
  have hφ₀_mean : ∫ p, φ₀ p ∂μΔ = 0 := by
    dsimp only [φ₀]
    rw [integral_sub hφ_int (integrable_const c_φ), integral_const, probReal_univ, one_smul,
      sub_self]
  -- Iterate `hLyap_step` `q := j / M_step` times
  have hiter_q : ∀ q : ℕ, ∃ Aq Bq : ℝ,
      HasWeightedBounds θ₀ (P_op^[q * M_step] φ₀) Aq Bq ∧
        ∫ p, P_op^[q * M_step] φ₀ p ∂μΔ = 0 ∧
        η₀ * (Aq + δB * Bq) + ∫ p, |P_op^[q * M_step] φ₀ p| ∂μΔ ≤
          ρM ^ q * (η₀ * (2 * towerSupNorm φ + δB * towerLipConst φ) + ∫ p, |φ₀ p| ∂μΔ) := by
    intro q; induction q with
    | zero => refine ⟨2 * towerSupNorm φ, towerLipConst φ,
        by simpa using hφ₀_wb, by simpa using hφ₀_mean, by simp⟩
    | succ q ih =>
      obtain ⟨Aq, Bq, hwq, hmq, hleq⟩ := ih
      obtain ⟨A', B', hw', hm', hle'⟩ := hLyap_step hwq hmq
      rw [show (q + 1) * M_step = M_step + q * M_step by ring, Function.iterate_add_apply]
      refine ⟨A', B', hw', hm', hle'.trans ?_⟩
      rw [pow_succ']
      exact (mul_le_mul_of_nonneg_left hleq hρM_pos.le).trans_eq (mul_assoc _ _ _).symm
  let q : ℕ := j / M_step
  let r : ℕ := j % M_step
  obtain ⟨Aq, Bq, hwq, _, hleq⟩ := hiter_q q
  have hj_eq : j = r + q * M_step := by
    have := Nat.div_add_mod j M_step; dsimp only [q, r]; linarith
  have hl1_j : ∫ p, |P_op^[j] φ₀ p| ∂μΔ ≤
      C₃ * towerSymbolicNorm φ * β₃ ^ j := by
    rw [hj_eq, Function.iterate_add_apply]
    have hl1_r := (hgm.integral_towerTransferOp_iterate_mul hRm hR hRj1 hRj_eq hθ₀ hM₁ hβM₁
      hM₁_bound hint_2θ₀ hwq r).2
    have hI₀_le : ∫ p, |φ₀ p| ∂μΔ ≤ 2 * towerSupNorm φ := by
      have hle := integral_mono (hφ₀_wb.abs.integrable hRm hθ₀.le hint_2θ₀)
        (integrable_const (2 * towerSupNorm φ)) fun p ↦ by
          have h1 : |φ p - c_φ| ≤ |φ p| + |c_φ| := abs_sub _ _
          linarith [abs_le_towerSupNorm hφb p]
      simpa using hle
    have hinit_le : η₀ * (2 * towerSupNorm φ + δB * towerLipConst φ) + ∫ p, |φ₀ p| ∂μΔ ≤
        (2 * η₀ + 2 + 1) * towerSymbolicNorm φ := by
      rw [towerSymbolicNorm_def]
      have hδB_lip : δB * towerLipConst φ ≤ towerLipConst φ :=
        mul_le_of_le_one_left (towerLipConst_nonneg φ) hδB_le1
      have h1 : η₀ * (2 * towerSupNorm φ + δB * towerLipConst φ) ≤
          2 * η₀ * towerSupNorm φ + η₀ * towerLipConst φ := by
        have := mul_le_mul_of_nonneg_left hδB_lip hη₀_pos.le; linarith
      nlinarith [towerSupNorm_nonneg φ, towerLipConst_nonneg φ, hη₀_pos.le]
    have hρ_pow : ρM ^ q ≤ β₃ ^ j / β₃ ^ M_step := by
      have hρ_eq : ρM = β₃ ^ M_step := by
        dsimp only [β₃]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hρM_pos.le,
          one_div_mul_cancel (by positivity : (M_step : ℝ) ≠ 0), Real.rpow_one]
      rw [hρ_eq, ← pow_mul, le_div_iff₀ (pow_pos hβ₃_pos M_step), ← pow_add]
      refine pow_le_pow_of_le_one hβ₃_pos.le hβ₃_lt1.le ?_
      have hr_lt : r < M_step := Nat.mod_lt j hM_step_pos
      have hcomm : q * M_step = M_step * q := Nat.mul_comm q M_step
      linarith
    have hAq_nn : 0 ≤ η₀ * (Aq + δB * Bq) := by have := hwq.1; have := hwq.2.1; positivity
    calc ∫ p, |P_op^[r] (P_op^[q * M_step] φ₀) p| ∂μΔ
        ≤ ∫ p, |P_op^[q * M_step] φ₀ p| ∂μΔ := hl1_r
      _ ≤ ρM ^ q * ((2 * η₀ + 2 + 1) * towerSymbolicNorm φ) :=
          (by linarith : ∫ p, |P_op^[q * M_step] φ₀ p| ∂μΔ ≤ _).trans
            (mul_le_mul_of_nonneg_left hinit_le (pow_nonneg hρM_pos.le q))
      _ ≤ (β₃ ^ j / β₃ ^ M_step) * ((2 * η₀ + 2 + 1) * towerSymbolicNorm φ) :=
          mul_le_mul_of_nonneg_right hρ_pow
            (mul_nonneg (by positivity) (towerSymbolicNorm_nonneg φ))
      _ = C₃ * towerSymbolicNorm φ * β₃ ^ (r + q * M_step) := by
          rw [← hj_eq]; dsimp only [C₃]; ring
  -- Conclude correlation bound by duality!
  let Fbar := YoungTower.map fbar hR
  have hFm : Measurable Fbar := YoungTower.measurable_map hgm.measurable_f hRm hR
  have hψ_int : Integrable ψ μΔ := by
    rcases hψb with ⟨B, _, hB⟩
    exact Integrable.of_bound hψm.aestronglyMeasurable B
      (ae_of_all _ fun p ↦ by simpa [Real.norm_eq_abs] using hB p)
  have hmp_F : MeasurePreserving (Fbar^[j]) μΔ μΔ :=
    (YoungTower.measurePreserving_map hgm.measurePreserving_inv hRm hR).iterate j
  have hcov_eq : ∫ p, φ p * ψ (Fbar^[j] p) ∂μΔ - c_φ * ∫ p, ψ p ∂μΔ =
      ∫ p, P_op^[j] φ₀ p * ψ p ∂μΔ := by
    have hd := (hgm.integral_towerTransferOp_iterate_mul hRm hR hRj1 hRj_eq hθ₀ hM₁ hβM₁
      hM₁_bound hint_2θ₀ hφ₀_wb j).1 hψm (fun p ↦ abs_le_towerSupNorm hψb p)
    rw [hd]
    have hsub_fn : (fun p ↦ φ₀ p * ψ (Fbar^[j] p)) =
        fun p ↦ φ p * ψ (Fbar^[j] p) - c_φ * ψ (Fbar^[j] p) :=
      funext fun p ↦ sub_mul _ _ _
    have hint_prod1 : Integrable (fun p ↦ φ p * ψ (Fbar^[j] p)) μΔ :=
      Integrable.mono' (hφ_int.norm.mul_const (towerSupNorm ψ))
        (hφ_meas.mul (hψm.comp (hFm.iterate j))).aestronglyMeasurable
        (ae_of_all _ fun p ↦ by
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (abs_le_towerSupNorm hψb _) (abs_nonneg _))
    have hint_comp_ψ : Integrable (fun p ↦ ψ (Fbar^[j] p)) μΔ :=
      hmp_F.integrable_comp_of_integrable hψ_int
    rw [hsub_fn, integral_sub hint_prod1 (hint_comp_ψ.const_mul c_φ), integral_const_mul]
    congr 2
    exact (congrArg (fun ν₀ ↦ ∫ y, ψ y ∂ν₀) hmp_F.map_eq.symm).trans
      (integral_map hmp_F.measurable.aemeasurable
        (hmp_F.map_eq.symm ▸ hψ_int.aestronglyMeasurable))
  rw [hcov_eq]
  have hwb_j := (hgm.hasWeightedBounds_iterate hRj1 hRj_eq hθ₀ hM₁ hβM₁ hM₁_bound hφ₀_wb j).2
  have hint_Pj_ψ : Integrable (fun p ↦ P_op^[j] φ₀ p * ψ p) μΔ :=
    Integrable.mono' ((hwb_j.abs.integrable hRm hθ₀.le hint_2θ₀).mul_const (towerSupNorm ψ))
      ((hwb_j.measurable hRm).mul hψm).aestronglyMeasurable
      (ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_le_towerSupNorm hψb p) (abs_nonneg _))
  calc |∫ p, P_op^[j] φ₀ p * ψ p ∂μΔ|
      ≤ ∫ p, |P_op^[j] φ₀ p * ψ p| ∂μΔ := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun p ↦ P_op^[j] φ₀ p * ψ p)
    _ ≤ ∫ p, |P_op^[j] φ₀ p| * towerSupNorm ψ ∂μΔ :=
        integral_mono hint_Pj_ψ.abs
          ((hwb_j.abs.integrable hRm hθ₀.le hint_2θ₀).mul_const (towerSupNorm ψ))
          fun p ↦ by
            dsimp only; rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (abs_le_towerSupNorm hψb p) (abs_nonneg _)
    _ = (∫ p, |P_op^[j] φ₀ p| ∂μΔ) * towerSupNorm ψ := integral_mul_const _ _
    _ ≤ (C₃ * towerSymbolicNorm φ * β₃ ^ j) * towerSupNorm ψ :=
        mul_le_mul_of_nonneg_right hl1_j (towerSupNorm_nonneg ψ)
    _ = C₃ * towerSymbolicNorm φ * towerSupNorm ψ * β₃ ^ j := by ring

omit [MetricSpace Q] [CompleteSpace Q] [BorelSpace Q] in
private lemma measure_unitRoof_eq_map_aux (νbar : Measure Q) [IsProbabilityMeasure νbar] :
    YoungTower.measure νbar (fun _ : Q ↦ 1) =
      νbar.map (YoungTower.baseIncl (R := fun _ : Q ↦ 1) (fun _ ↦ le_rfl)) := by
  let R1 : Q → ℕ := fun _ ↦ 1
  have hRm : Measurable R1 := measurable_const
  have hR1 : ∀ y : Q, 1 ≤ R1 y := fun _ ↦ le_rfl
  ext S hS
  rw [YoungTower.measure_def, smul_apply, smul_eq_mul,
    show (∫⁻ _y : Q, ((1 : ℕ) : ℝ≥0∞) ∂νbar) = 1 by simp, inv_one, one_mul,
    YoungTower.rawMeasure_apply hRm hS, Measure.map_apply (YoungTower.measurable_baseIncl hR1) hS,
    tsum_eq_single 0]
  · refine congrArg νbar (Set.ext fun y ↦ ?_)
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    exact ⟨fun ⟨_, hy⟩ ↦ hy, fun hy ↦ ⟨Nat.zero_lt_one, hy⟩⟩
  · intro k hk
    have h_empty : { y : Q | ∃ h : k < R1 y, ⟨y, k, h⟩ ∈ S } = ∅ := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, R1]
      rintro ⟨h, _⟩; omega
    rw [h_empty, measure_empty]

private lemma map_unitRoof_iterate_aux {Q : Type*} (fbar : Q → Q) (j : ℕ) (y : Q) :
    (YoungTower.map fbar (R := fun _ : Q ↦ 1) (fun _ ↦ le_rfl))^[j]
      (YoungTower.baseIncl (R := fun _ : Q ↦ 1) (fun _ ↦ le_rfl) y) =
      YoungTower.baseIncl (R := fun _ : Q ↦ 1) (fun _ ↦ le_rfl) (fbar^[j] y) := by
  induction j generalizing y with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      YoungTower.map_of_not_lt fbar (fun _ ↦ le_rfl) (by simp)]
    rw [YoungTower.baseProj_baseIncl, ih]

/-- **Base full-branch Gibbs–Markov exponential correlation decay** under standard Lean axioms. -/
theorem exponential_decay_of_correlations_base
    (hgm : IsFullBranchGibbsMarkov fbar m νbar P β₁) :
    ∃ C₃ > 0, ∃ β₃ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (φ ψ : Q → ℝ) (Bφ Lφ Bψ : ℝ),
        0 ≤ Bφ → 0 ≤ Lφ → 0 ≤ Bψ →
        (∀ x, |φ x| ≤ Bφ) → (∀ x y, |φ x - φ y| ≤ Lφ * dist x y) →
        Measurable ψ → (∀ x, |ψ x| ≤ Bψ) →
        ∀ j : ℕ,
          |∫ y, φ y * ψ (fbar^[j] y) ∂νbar -
            (∫ y, φ y ∂νbar) * (∫ y, ψ y ∂νbar)| ≤
            C₃ * (Bφ + Lφ) * Bψ * β₃ ^ j := by
  have : IsProbabilityMeasure νbar := hgm.isProbabilityMeasure_inv
  let R1 : Q → ℕ := fun _ ↦ 1
  have hRm : Measurable R1 := measurable_const
  have hR1 : ∀ y : Q, 1 ≤ R1 y := fun _ ↦ le_rfl
  have hInt : Integrable (fun y : Q ↦ (R1 y : ℝ)) νbar := by simp [R1]
  have hconst : ∃ Rj : J → ℕ, (∀ j, 1 ≤ Rj j) ∧
      (∀ d : ℕ, (∀ j, d ∣ Rj j) → d = 1) ∧ (∀ j, ∀ y ∈ P j, R1 y = Rj j) := by
    refine ⟨fun _ ↦ 1, fun _ ↦ le_rfl, fun d hd ↦ ?_, fun _ _ _ ↦ rfl⟩
    rcases ‹Nonempty J› with ⟨j₀⟩
    exact Nat.dvd_one.mp (hd j₀)
  have : IsProbabilityMeasure (YoungTower.measure νbar R1) :=
    YoungTower.isProbabilityMeasure_measure hRm hR1 hInt
  have htail : ∀ j : ℕ,
      (YoungTower.measure νbar R1).real { p | j < R1 p.baseProj } ≤
        (1 : ℝ) * (1 / 2 : ℝ) ^ j := fun j ↦ by
    rcases j with _ | j
    · simp only [pow_zero, mul_one]; exact measureReal_le_one
    · have hemp : { p : YoungTower R1 | j + 1 < R1 p.baseProj } = ∅ := by
        ext p; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, R1]; omega
      rw [hemp, measureReal_empty]; positivity
  obtain ⟨C₃, hC₃, β₃, hβ₃, hdec⟩ :=
    hgm.exponential_decay_of_correlations_tower hRm hR1 hInt hconst
      zero_lt_one (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) htail
  refine ⟨C₃, hC₃, β₃, hβ₃, fun φ ψ Bφ Lφ Bψ hBφ hLφ hBψ hφ_bdd hφ_lip hψ_meas hψ_bdd j ↦ ?_⟩
  let φΔ : YoungTower R1 → ℝ := fun p ↦ φ p.baseProj
  let ψΔ : YoungTower R1 → ℝ := fun p ↦ ψ p.baseProj
  have hφΔ_bdd : IsTowerBounded φΔ := ⟨Bφ, hBφ, fun p ↦ hφ_bdd p.baseProj⟩
  have hψΔ_bdd : IsTowerBounded ψΔ := ⟨Bψ, hBψ, fun p ↦ hψ_bdd p.baseProj⟩
  have hψΔ_meas : Measurable ψΔ := hψ_meas.comp YoungTower.measurable_baseProj
  have hφΔ_lip_le : ∀ p q : YoungTower R1, |φΔ p - φΔ q| ≤ Lφ * towerSymbolicDist R1 p q :=
    fun p q ↦ by
      have hpl : p.level = 0 := by have := p.level_lt; simp [R1] at this; omega
      have hql : q.level = 0 := by have := q.level_lt; simp [R1] at this; omega
      rw [towerSymbolicDist_eq_dist_of_le_one hgm.dist_le_one, hpl, hql,
        ite_eq_left_iff.mpr fun hne ↦ False.elim (hne rfl)]
      exact hφ_lip p.baseProj q.baseProj
  have hφΔ_lip : IsTowerSymbolicLip φΔ := ⟨Lφ, hLφ, hφΔ_lip_le⟩
  have hφ_meas : Measurable φ :=
    Metric.continuous_iff.mpr (fun a ε hε ↦ ⟨ε / (Lφ + 1), div_pos hε (by positivity),
      fun b hb ↦ by
        rw [Real.dist_eq]
        calc |φ b - φ a| ≤ Lφ * dist b a := hφ_lip b a
          _ ≤ (Lφ + 1) * dist b a := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
          _ < (Lφ + 1) * (ε / (Lφ + 1)) := mul_lt_mul_of_pos_left hb (by positivity)
          _ = ε := mul_div_cancel₀ ε (by positivity)⟩) |>.measurable
  have hφΔ_meas : Measurable φΔ := hφ_meas.comp YoungTower.measurable_baseProj
  have hμ_eq : YoungTower.measure νbar R1 = νbar.map (YoungTower.baseIncl hR1) :=
    measure_unitRoof_eq_map_aux νbar
  have hbase_aem : AEMeasurable (YoungTower.baseIncl hR1) νbar :=
    (YoungTower.measurable_baseIncl hR1).aemeasurable
  have hint_φ : ∫ p, φΔ p ∂(YoungTower.measure νbar R1) = ∫ y, φ y ∂νbar := by
    rw [hμ_eq, integral_map hbase_aem hφΔ_meas.aestronglyMeasurable]; rfl
  have hint_ψ : ∫ p, ψΔ p ∂(YoungTower.measure νbar R1) = ∫ y, ψ y ∂νbar := by
    rw [hμ_eq, integral_map hbase_aem hψΔ_meas.aestronglyMeasurable]; rfl
  have hprod_meas : Measurable
      (fun p : YoungTower R1 ↦ φΔ p * ψΔ ((YoungTower.map fbar hR1)^[j] p)) :=
    hφΔ_meas.mul (hψΔ_meas.comp ((YoungTower.measurable_map hgm.measurable_f hRm hR1).iterate j))
  have hint_prod :
      ∫ p, φΔ p * ψΔ ((YoungTower.map fbar hR1)^[j] p) ∂(YoungTower.measure νbar R1) =
        ∫ y, φ y * ψ (fbar^[j] y) ∂νbar := by
    rw [hμ_eq, integral_map hbase_aem hprod_meas.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only [φΔ, ψΔ]
    rw [map_unitRoof_iterate_aux fbar j y]; rfl
  rw [← hint_prod, ← hint_φ, ← hint_ψ]
  refine (hdec φΔ ψΔ hφΔ_bdd hφΔ_lip hψΔ_meas hψΔ_bdd j).trans ?_
  have hnorm1 : towerSymbolicNorm φΔ ≤ Bφ + Lφ :=
    towerSymbolicNorm_le hBφ (fun p ↦ hφ_bdd p.baseProj) hLφ hφΔ_lip_le
  have hnorm2 : towerSupNorm ψΔ ≤ Bψ := towerSupNorm_le hBψ fun p ↦ hψ_bdd p.baseProj
  have hpow0 : 0 ≤ β₃ ^ j := pow_nonneg hβ₃.1.le j
  calc C₃ * towerSymbolicNorm φΔ * towerSupNorm ψΔ * β₃ ^ j
      ≤ C₃ * (Bφ + Lφ) * Bψ * β₃ ^ j :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul_of_nonneg_left hnorm1 hC₃.le) hnorm2
            (towerSupNorm_nonneg ψΔ) (mul_nonneg hC₃.le (add_nonneg hBφ hLφ))) hpow0

end IsFullBranchGibbsMarkov

end Dynamics

end
