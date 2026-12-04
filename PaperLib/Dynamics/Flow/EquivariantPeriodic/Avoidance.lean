module

public import PaperLib.Dynamics.Flow.EquivariantPeriodic.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.Sard.LowDimension

/-!
# Equivariant Periodic Solutions: Measure-Zero Avoidance and Polygonal Perturbation

This module constructs perturbed $H$-equivariant polygonal loops in the regular locus
$\mathrm{Fix}(K) \setminus L_K$ for $\dim \mathrm{Fix}(K) \ge 3$ whose edges avoid all
non-adjacent $\Gamma$-translates and have no $180^\circ$ reversals, formalized under standard
Lean axioms.

## Main declarations

* `PaperLib.Dynamics.isOpen_regW`, `PaperLib.Dynamics.subtypeVal_image_connectedComponentIn_regW`:
  openness and connected-component correspondence for the regular locus in $\mathrm{Fix}(K)$.
* `PaperLib.Dynamics.exists_perturbed_polygonal_loop`: constructs an $N$-segment ($N \ge 3$)
  polygonal arc from $p_0$ to $\rho(h_0)(p_0)$ inside the connected component of $p_0$ in
  $\mathrm{Fix}(K) \setminus L_K$ with no $180^\circ$ turns and full non-adjacent $\Gamma$-translate
  avoidance.
-/

public section

namespace PaperLib.Dynamics

section CurveAvoidanceHelpers

/-- The regular locus `{w : fixedSubspace ρ K | w.1 ∉ singularSet ρ K}` is open in
`fixedSubspace ρ K`. -/
lemma isOpen_regW {Γ V : Type*} [Group Γ] [Finite Γ]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (ρ : Representation ℝ Γ V) (K : Subgroup Γ) :
    IsOpen {w : fixedSubspace ρ K | w.1 ∉ singularSet ρ K} := by
  classical
  let _ : Fintype Γ := Fintype.ofFinite Γ
  have hcompl : ({w : fixedSubspace ρ K | w.1 ∉ singularSet ρ K})ᶜ =
      ⋃ γ ∈ Finset.univ.filter (· ∉ K), {w : fixedSubspace ρ K | ρ γ w.1 = w.1} := by
    ext w; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not, Set.mem_iUnion,
      Finset.mem_filter, Finset.mem_univ, true_and, exists_prop, mem_singularSet_iff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨(mem_fixedSubspace_iff ρ K w.1).mp w.2, h⟩⟩
  rw [← isClosed_compl_iff, hcompl]
  exact isClosed_biUnion_finset fun γ _ ↦
    isClosed_eq ((ρ γ).continuous_of_finiteDimensional.comp continuous_subtype_val)
      continuous_subtype_val

/-- The subtype embedding maps the connected component of `⟨x₀, hx₀.1⟩` in the regular locus of
`fixedSubspace ρ K` onto the connected component of `x₀` in
`fixedSubspaceSet ρ K \ singularSet ρ K`. -/
lemma subtypeVal_image_connectedComponentIn_regW {Γ V : Type*} [Group Γ]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {ρ : Representation ℝ Γ V} {K : Subgroup Γ}
    {x₀ : V} (hx₀ : x₀ ∈ fixedSubspaceSet ρ K \ singularSet ρ K) :
    Subtype.val '' connectedComponentIn {w : fixedSubspace ρ K | w.1 ∉ singularSet ρ K}
        ⟨x₀, hx₀.1⟩ = connectedComponentIn (fixedSubspaceSet ρ K \ singularSet ρ K) x₀ := by
  let regW : Set (fixedSubspace ρ K) := {w | w.1 ∉ singularSet ρ K}
  let regV : Set V := fixedSubspaceSet ρ K \ singularSet ρ K
  let p₀ : fixedSubspace ρ K := ⟨x₀, hx₀.1⟩
  have himg_reg : Subtype.val '' regW = regV := by
    ext y; exact ⟨fun ⟨w, hw, h⟩ ↦ h ▸ ⟨w.2, hw⟩, fun ⟨hy1, hy2⟩ ↦ ⟨⟨y, hy1⟩, hy2, rfl⟩⟩
  refine Set.Subset.antisymm ?_ fun y hy ↦ ?_
  · have hsub := continuous_subtype_val.continuousOn.image_connectedComponentIn_subset
      (show p₀ ∈ regW from hx₀.2)
    rwa [himg_reg] at hsub
  · have hyV : y ∈ regV := connectedComponentIn_subset regV x₀ hy
    let f : fixedSubspace ρ K → V := Subtype.val
    have himg_eq : f '' (f ⁻¹' connectedComponentIn regV x₀) = connectedComponentIn regV x₀ :=
      Set.image_preimage_eq_iff.mpr fun z hz ↦
        ⟨⟨z, (connectedComponentIn_subset regV x₀ hz).1⟩, rfl⟩
    have hpre : IsPreconnected (f ⁻¹' connectedComponentIn regV x₀) :=
      (Topology.IsInducing.subtypeVal (Y := V)).isPreconnected_image.mp (by
        change IsPreconnected (f '' (f ⁻¹' connectedComponentIn regV x₀))
        rw [himg_eq]; exact isPreconnected_connectedComponentIn)
    exact ⟨⟨y, hyV.1⟩, hpre.subset_connectedComponentIn
      (show p₀ ∈ f ⁻¹' connectedComponentIn regV x₀ from mem_connectedComponentIn hx₀)
      (fun _ hw ↦ (connectedComponentIn_subset regV x₀ hw).2) hy, rfl⟩

private lemma isometry_inner_map_map {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {f : V →ₗ[ℝ] V} (hf : Isometry f) (x y : V) :
    inner ℝ (f x) (f y) = inner ℝ x y := by
  have hn : ∀ v : V, ‖f v‖ = ‖v‖ := fun v ↦ by
    have := hf.dist_eq v 0; simpa [dist_zero_right, map_zero] using this
  have h1 := norm_add_sq_real (f x) (f y)
  have h2 := norm_add_sq_real x y
  rw [← map_add, hn (x + y), hn x, hn y] at h1; linarith

private lemma polygonal_chain_in_CW {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {C : Set W} (hC_open : IsOpen C) (hC_pre : IsPreconnected C) {p₀ p₁ : W}
    (hp₀ : p₀ ∈ C) (hp₁ : p₁ ∈ C) :
    ∃ (N : ℕ) (q : Fin (N + 1) → W), 3 ≤ N ∧ q 0 = p₀ ∧ q ⟨N, Nat.lt_succ_self N⟩ = p₁ ∧
      ∀ i : Fin N, segment ℝ (q i.castSucc) (q i.succ) ⊆ C := by
  let S : Set W := {w ∈ C | ∃ (N : ℕ) (q : Fin (N + 1) → W),
    1 ≤ N ∧ q 0 = p₀ ∧ q ⟨N, Nat.lt_succ_self N⟩ = w ∧
      ∀ i : Fin N, segment ℝ (q i.castSucc) (q i.succ) ⊆ C}
  have hp₀_S : p₀ ∈ S := ⟨hp₀, 1, fun _ ↦ p₀, le_rfl, rfl, rfl, fun _ ↦ by
    rw [segment_same]; exact Set.singleton_subset_iff.mpr hp₀⟩
  have hsnoc_seg : ∀ {N : ℕ} (q : Fin (N + 1) → W) (y : W), 1 ≤ N →
      q ⟨N, Nat.lt_succ_self N⟩ = y → ∀ (a : W),
      (∀ i : Fin N, segment ℝ (q i.castSucc) (q i.succ) ⊆ C) →
      segment ℝ y a ⊆ C → ∀ i : Fin (N + 1),
        segment ℝ ((Fin.snoc q a : Fin (N + 2) → W) i.castSucc)
          ((Fin.snoc q a : Fin (N + 2) → W) i.succ) ⊆ C := by
    intro N q y hN hqN a hq_seg hseg i
    by_cases hi : i.1 < N
    · have hi1 : (Fin.snoc q a : Fin (N + 2) → W) i.castSucc =
          q (⟨i.1, hi⟩ : Fin N).castSucc := by rw [Fin.snoc_castSucc]; rfl
      have hi2 : (Fin.snoc q a : Fin (N + 2) → W) i.succ = q (⟨i.1, hi⟩ : Fin N).succ := by
        have h : i.succ = (⟨i.1 + 1, by omega⟩ : Fin (N + 1)).castSucc := rfl
        rw [h, Fin.snoc_castSucc]; exact congrArg q (Fin.ext rfl)
      rw [hi1, hi2]; exact hq_seg ⟨i.1, hi⟩
    · have hi_eq : i.1 = N := by omega
      have hcast : i.castSucc = (⟨N, Nat.lt_succ_self N⟩ : Fin (N + 1)).castSucc :=
        Fin.ext (by simp [hi_eq])
      have hsucc : i.succ = Fin.last (N + 1) := Fin.ext (by simp [hi_eq])
      rw [hcast, Fin.snoc_castSucc, hqN, hsucc, Fin.snoc_last]; exact hseg
  have hS_open : IsOpen S := by
    rw [Metric.isOpen_iff]; rintro w ⟨hwC, N, q, hN, hq0, hqN, hq_seg⟩
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hC_open w hwC
    refine ⟨r, hr_pos, fun y hy ↦ ⟨hr_sub hy, N + 1, Fin.snoc q y, by omega, ?_, ?_, ?_⟩⟩
    · have : (0 : Fin (N + 2)) = (0 : Fin (N + 1)).castSucc := rfl
      rw [this, Fin.snoc_castSucc, hq0]
    · rw [show (⟨N + 1, Nat.lt_succ_self (N + 1)⟩ : Fin (N + 2)) = Fin.last (N + 1) from rfl,
        Fin.snoc_last]
    · exact hsnoc_seg q w hN hqN y hq_seg
        (((convex_ball w r).segment_subset (Metric.mem_ball_self hr_pos) hy).trans hr_sub)
  have hCS_open : IsOpen (C \ S) := by
    rw [Metric.isOpen_iff]; rintro w ⟨hwC, hwS⟩
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hC_open w hwC
    refine ⟨r, hr_pos, fun y hy ↦ ⟨hr_sub hy, fun ⟨_, N, q, hN, hq0, hqN, hq_seg⟩ ↦ hwS ?_⟩⟩
    refine ⟨hwC, N + 1, Fin.snoc q w, by omega, ?_, ?_, ?_⟩
    · have : (0 : Fin (N + 2)) = (0 : Fin (N + 1)).castSucc := rfl
      rw [this, Fin.snoc_castSucc, hq0]
    · rw [show (⟨N + 1, Nat.lt_succ_self (N + 1)⟩ : Fin (N + 2)) = Fin.last (N + 1) from rfl,
        Fin.snoc_last]
    · exact hsnoc_seg q y hN hqN w hq_seg
        (((convex_ball w r).segment_subset hy (Metric.mem_ball_self hr_pos)).trans hr_sub)
  have hp₁_S : p₁ ∈ S := by
    by_contra hp₁_not
    have hcov := hC_pre S (C \ S) hS_open hCS_open (fun x hx ↦
      (em (x ∈ S)).elim Or.inl fun h ↦ Or.inr ⟨hx, h⟩)
    obtain ⟨x, _, hxS, _, hxnot⟩ := hcov ⟨p₀, hp₀, hp₀_S⟩ ⟨p₁, hp₁, hp₁, hp₁_not⟩
    exact hxnot hxS
  obtain ⟨_, N, q, hN1, hq0, hqN, hq_seg⟩ := hp₁_S
  have hsub2 : ∀ {M : ℕ} (r : Fin (M + 1) → W), 1 ≤ M → r 0 = p₀ →
      r ⟨M, Nat.lt_succ_self M⟩ = p₁ →
      (∀ i : Fin M, segment ℝ (r i.castSucc) (r i.succ) ⊆ C) →
      ∃ r' : Fin (M + 2) → W, r' 0 = p₀ ∧ r' ⟨M + 1, Nat.lt_succ_self _⟩ = p₁ ∧
        ∀ i : Fin (M + 1), segment ℝ (r' i.castSucc) (r' i.succ) ⊆ C := by
    intro M r hM hr0 hrM hr_seg
    let mid : W := (1 / 2 : ℝ) • r 0 + (1 / 2 : ℝ) • r 1
    let r' : Fin (M + 2) → W := fun k ↦
      if k.1 = 0 then r 0 else if k.1 = 1 then mid else r ⟨k.1 - 1, by omega⟩
    have hval : ∀ k : Fin (M + 2), 2 ≤ k.1 → r' k = r ⟨k.1 - 1, by omega⟩ := fun k hk ↦ by
      dsimp only [r']; simp only [show k.1 ≠ 0 by omega, ↓reduceIte, show k.1 ≠ 1 by omega]
    have h0seg : segment ℝ (r 0) (r 1) ⊆ C := by
      have h0 := hr_seg ⟨0, by omega⟩
      have h1 : r (⟨0, by omega⟩ : Fin M).castSucc = r 0 := rfl
      have h2 : r (⟨0, by omega⟩ : Fin M).succ = r 1 :=
        congrArg r (Fin.ext (Nat.mod_eq_of_lt (by omega)).symm)
      rwa [h1, h2] at h0
    have hmid : mid ∈ segment ℝ (r 0) (r 1) :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
    refine ⟨r', ?_, ?_, fun i ↦ ?_⟩
    · dsimp only [r']; simp [hr0]
    · rw [hval ⟨M + 1, Nat.lt_succ_self (M + 1)⟩ (by simp; omega)]; exact hrM
    · by_cases hi0 : i.1 = 0
      · have h1 : r' i.castSucc = r 0 := by
          dsimp only [r']; simp only [Fin.val_castSucc, hi0, ↓reduceIte]
        have h2 : r' i.succ = mid := by
          dsimp only [r']; simp only [Fin.val_succ, hi0, zero_add, one_ne_zero, ↓reduceIte]
        rw [h1, h2]
        exact ((convex_segment (r 0) (r 1)).segment_subset
          (left_mem_segment ℝ (r 0) (r 1)) hmid).trans h0seg
      · by_cases hi1 : i.1 = 1
        · have h1 : r' i.castSucc = mid := by
            dsimp only [r']; simp only [Fin.val_castSucc, hi1, one_ne_zero, ↓reduceIte]
          have h2 : r' i.succ = r 1 := by
            rw [hval i.succ (by simp [hi1])]
            refine congrArg r (Fin.ext ?_)
            simp only [Fin.val_succ, hi1, add_tsub_cancel_right, Fin.coe_ofNat_eq_mod]
            exact (Nat.mod_eq_of_lt (by omega)).symm
          rw [h1, h2]
          exact ((convex_segment (r 0) (r 1)).segment_subset
            hmid (right_mem_segment ℝ (r 0) (r 1))).trans h0seg
        · have h1 : r' i.castSucc = r (⟨i.1 - 1, by omega⟩ : Fin M).castSucc :=
            hval i.castSucc (by simp; omega)
          have h2 : r' i.succ = r (⟨i.1 - 1, by omega⟩ : Fin M).succ := by
            rw [hval i.succ (by simp; omega)]
            exact congrArg r (Fin.ext (by simp; omega))
          rw [h1, h2]; exact hr_seg ⟨i.1 - 1, by omega⟩
  rcases Nat.lt_trichotomy N 2 with hN_eq1 | rfl | hN_ge3
  · have hN1' : N = 1 := by omega
    subst hN1'
    obtain ⟨q1, hq1_0, hq1_N, hq1_seg⟩ := hsub2 q (by omega) hq0 hqN hq_seg
    obtain ⟨q2, hq2_0, hq2_N, hq2_seg⟩ := hsub2 q1 (by omega) hq1_0 hq1_N hq1_seg
    exact ⟨3, q2, le_rfl, hq2_0, hq2_N, hq2_seg⟩
  · obtain ⟨q2, hq2_0, hq2_N, hq2_seg⟩ := hsub2 q (by omega) hq0 hqN hq_seg
    exact ⟨3, q2, le_rfl, hq2_0, hq2_N, hq2_seg⟩
  · exact ⟨N, q, hN_ge3, hq0, hqN, hq_seg⟩

private lemma exists_radius_segment_subset_open {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {C : Set W} (hC : IsOpen C) {a b : W} (hab : segment ℝ a b ⊆ C) :
    ∃ r > 0, ∀ a' ∈ Metric.ball a r, ∀ b' ∈ Metric.ball b r, segment ℝ a' b' ⊆ C := by
  have hcomp : IsCompact (segment ℝ a b) := by
    rw [segment_eq_image']
    exact isCompact_Icc.image (continuous_const.add (continuous_id.smul continuous_const))
  by_cases hCc : Cᶜ.Nonempty
  · obtain ⟨x, hx_seg, hx_min⟩ := hcomp.exists_isMinOn ⟨a, left_mem_segment ℝ a b⟩
      (Metric.continuous_infDist_pt Cᶜ).continuousOn
    let d : ℝ := Metric.infDist x Cᶜ
    have hd_pos : 0 < d := (hC.isClosed_compl.notMem_iff_infDist_pos hCc).mp fun h ↦ h (hab hx_seg)
    refine ⟨d / 2, half_pos hd_pos, fun a' ha' b' hb' z hz ↦ ?_⟩
    rcases hz with ⟨s, t, hs0, ht0, hst, rfl⟩
    let w : W := s • a + t • b
    have hw_d : d ≤ Metric.infDist w Cᶜ := hx_min ⟨s, t, hs0, ht0, hst, rfl⟩
    have hzw : dist (s • a' + t • b') w < d / 2 := by
      rw [dist_eq_norm, show s • a' + t • b' - w = s • (a' - a) + t • (b' - b) by dsimp [w]; module]
      by_cases hs_eq : s = 0
      · subst hs_eq; have ht1 : t = 1 := by linarith
        subst ht1; simpa [dist_eq_norm] using hb'
      · by_cases ht_eq : t = 0
        · subst ht_eq; have hs1 : s = 1 := by linarith
          subst hs1; simpa [dist_eq_norm] using ha'
        · have ha_n : ‖a' - a‖ < d / 2 := dist_eq_norm a' a ▸ Metric.mem_ball.mp ha'
          have hb_n : ‖b' - b‖ < d / 2 := dist_eq_norm b' b ▸ Metric.mem_ball.mp hb'
          have h1 : ‖s • (a' - a)‖ < s * (d / 2) := by
            rw [norm_smul, Real.norm_of_nonneg hs0]
            exact mul_lt_mul_of_pos_left ha_n (lt_of_le_of_ne hs0 (Ne.symm hs_eq))
          have h2 : ‖t • (b' - b)‖ < t * (d / 2) := by
            rw [norm_smul, Real.norm_of_nonneg ht0]
            exact mul_lt_mul_of_pos_left hb_n (lt_of_le_of_ne ht0 (Ne.symm ht_eq))
          calc ‖s • (a' - a) + t • (b' - b)‖
              ≤ ‖s • (a' - a)‖ + ‖t • (b' - b)‖ := norm_add_le _ _
            _ < s * (d / 2) + t * (d / 2) := add_lt_add h1 h2
            _ = d / 2 := by rw [← add_mul, hst, one_mul]
    by_contra hz_not
    have hzC : s • a' + t • b' ∈ Cᶜ := hz_not
    have htri := Metric.infDist_le_infDist_add_dist (s := Cᶜ) (x := w) (y := s • a' + t • b')
    rw [Metric.infDist_zero_of_mem hzC, zero_add, dist_comm w (s • a' + t • b')] at htri
    linarith
  · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hCc
    exact ⟨1, one_pos, fun _ _ _ _ z _ ↦ hCc.symm ▸ Set.mem_univ z⟩

private lemma addHaar_affineSpan_finset_eq_zero {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
    (ν : MeasureTheory.Measure W) [MeasureTheory.Measure.IsAddHaarMeasure ν]
    (hd3 : 3 ≤ Module.finrank ℝ W) (S : Finset W) (hS : S.card ≤ 3) :
    ν (affineSpan ℝ (S : Set W) : Set W) = 0 := by
  classical
  by_cases hne : S.Nonempty
  · obtain ⟨p, hp⟩ := hne
    have hdir_le : (affineSpan ℝ (S : Set W)).direction ≤
        Submodule.span ℝ ((fun q ↦ q -ᵥ p) '' (S : Set W)) := by
      rw [direction_affineSpan, vectorSpan_eq_span_vsub_set_right ℝ (Finset.mem_coe.mpr hp),
        Submodule.span_le]
      rintro _ ⟨q, hq, rfl⟩; exact Submodule.subset_span ⟨q, hq, rfl⟩
    have hfin_dir : Module.finrank ℝ (affineSpan ℝ (S : Set W)).direction ≤ 2 := by
      refine (Submodule.finrank_mono hdir_le).trans ?_
      have hsub : ((fun q ↦ q -ᵥ p) '' (S : Set W)) ⊆
          (((S.erase p).image (fun q ↦ q -ᵥ p) : Finset W) : Set W) ∪ {(0 : W)} := by
        rintro _ ⟨q, hq, rfl⟩
        by_cases hqp : q = p
        · right; simp [hqp]
        · left
          exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨q, Finset.mem_erase.mpr ⟨hqp, hq⟩, rfl⟩)
      refine (Submodule.finrank_mono (Submodule.span_mono hsub)).trans ?_
      rw [Submodule.span_union, Submodule.span_singleton_eq_bot.mpr rfl, sup_bot_eq]
      refine (finrank_span_finset_le_card _).trans (Finset.card_image_le.trans ?_)
      have hcard_er : (S.erase p).card = S.card - 1 := Finset.card_erase_of_mem hp
      omega
    have hne_top : (affineSpan ℝ (S : Set W)) ≠ ⊤ := fun htop ↦ by
      have h1 : (affineSpan ℝ (S : Set W)).direction = ⊤ := by simp [htop]
      rw [h1, finrank_top] at hfin_dir; omega
    exact MeasureTheory.Measure.addHaar_affineSubspace ν _ hne_top
  · rw [Finset.not_nonempty_iff_eq_empty] at hne; subst hne; simp

private lemma mem_affineSpan_of_segment_eq {Γ V : Type*} [Group Γ] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {ρ : Representation ℝ Γ V} {K : Subgroup Γ}
    (a w b c : fixedSubspace ρ K) (g : Γ) {s t : ℝ} (hs0 : s ≠ 0)
    (heq : (1 - s) • a.1 + s • w.1 = ρ g ((1 - t) • b.1 + t • c.1)) :
    w ∈ affineSpan ℝ ({a, (fixedSubspace ρ K).orthogonalProjectionOnto (ρ g b.1),
      (fixedSubspace ρ K).orthogonalProjectionOnto (ρ g c.1)} : Set (fixedSubspace ρ K)) := by
  classical
  let W := fixedSubspace ρ K; let π := W.orthogonalProjectionOnto
  have hπ_self : ∀ u : W, π u.1 = u := fun u ↦
    Subtype.ext ((W.coe_orthogonalProjectionOnto_apply u.1).symm ▸
      W.starProjection_eq_self_iff.mpr u.2)
  have heqW : (1 - s) • a + s • w = (1 - t) • π (ρ g b.1) + t • π (ρ g c.1) := by
    have h1 : π ((1 - s) • a.1 + s • w.1) = π (ρ g ((1 - t) • b.1 + t • c.1)) := congrArg π heq
    rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul, map_add, map_smul, map_smul,
      hπ_self a, hπ_self w] at h1
    exact h1
  have hw_eq : w = (1 - s⁻¹) • a + (s⁻¹ * (1 - t)) • π (ρ g b.1) +
      (s⁻¹ * t) • π (ρ g c.1) := by
    have h1 : s • w = -(1 - s) • a + (1 - t) • π (ρ g b.1) + t • π (ρ g c.1) := by
      have h0 : s • w = ((1 - s) • a + s • w) - (1 - s) • a := by module
      rw [h0, heqW]; module
    have h2 := congrArg (s⁻¹ • ·) h1
    simp only [smul_smul, inv_mul_cancel₀ hs0, one_smul, smul_add] at h2
    have hs1 : s⁻¹ * -(1 - s) = 1 - s⁻¹ := by field_simp; ring
    rw [h2]; simp only [hs1]
  rw [hw_eq]
  let S : Set W := {a, π (ρ g b.1), π (ρ g c.1)}
  have haS : a ∈ S := by simp [S]
  have hbS : π (ρ g b.1) ∈ S := by simp [S]
  have hcS : π (ρ g c.1) ∈ S := by simp [S]
  have hw_vadd : (1 - s⁻¹) • a + (s⁻¹ * (1 - t)) • π (ρ g b.1) + (s⁻¹ * t) • π (ρ g c.1) =
      ((s⁻¹ * (1 - t)) • (π (ρ g b.1) -ᵥ a) + (s⁻¹ * t) • (π (ρ g c.1) -ᵥ a)) +ᵥ a := by
    simp only [vsub_eq_sub, vadd_eq_add]; module
  rw [hw_vadd]
  refine AffineSubspace.vadd_mem_of_mem_direction ?_ (subset_affineSpan ℝ S haS)
  rw [direction_affineSpan]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ hbS haS))
    (Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ hcS haS))

private lemma addHaar_badSet_eq_zero {Γ V : Type*} [Group Γ]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ρ : Representation ℝ Γ V} (hisom : ∀ γ : Γ, Isometry (ρ γ))
    {K : Subgroup Γ} (hd3 : 3 ≤ Module.finrank ℝ (fixedSubspace ρ K))
    {x₀ : V} (hx₀ : x₀ ∈ fixedSubspaceSet ρ K \ singularSet ρ K)
    [MeasurableSpace (fixedSubspace ρ K)] [BorelSpace (fixedSubspace ρ K)]
    (ν : MeasureTheory.Measure (fixedSubspace ρ K))
    [MeasureTheory.Measure.IsAddHaarMeasure ν]
    (a b : fixedSubspace ρ K)
    (haC : a ∈ connectedComponentIn {w : fixedSubspace ρ K | w.1 ∉ singularSet ρ K} ⟨x₀, hx₀.1⟩)
    (hbC : b ∈ connectedComponentIn {w : fixedSubspace ρ K | w.1 ∉ singularSet ρ K} ⟨x₀, hx₀.1⟩)
    {g : Γ} (hgK : g ∉ K) (hab : a.1 ≠ ρ g b.1) :
    ν {w : fixedSubspace ρ K |
        w ∈ connectedComponentIn {w : fixedSubspace ρ K | w.1 ∉ singularSet ρ K} ⟨x₀, hx₀.1⟩ ∧
        ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1,
          (1 - s) • a.1 + s • w.1 = ρ g ((1 - t) • b.1 + t • w.1)} = 0 := by
  let W := fixedSubspace ρ K; let regW : Set W := {w | w.1 ∉ singularSet ρ K}
  let p₀ : W := ⟨x₀, hx₀.1⟩; let C_W : Set W := connectedComponentIn regW p₀
  let π := W.orthogonalProjectionOnto
  have _ : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  let L_V : ℝ × ℝ → (V →L[ℝ] V) := fun p ↦
    p.1 • ContinuousLinearMap.id ℝ V - p.2 • (ρ g).toContinuousLinearMap
  let Φ : ℝ × ℝ → W := fun p ↦
    π (Ring.inverse (L_V p) ((1 - p.2) • ρ g b.1 - (1 - p.1) • a.1))
  let S_off : Set (ℝ × ℝ) := {p | p.1 ∈ Set.Icc 0 1 ∧ p.2 ∈ Set.Icc 0 1 ∧ p.1 ≠ p.2}
  have hL_inj : ∀ p ∈ S_off, Function.Injective (L_V p) := fun p hp u v huv ↦ by
    have h0 : L_V p (u - v) = 0 := by rw [map_sub, huv, sub_self]
    have heq : p.1 • (u - v) = p.2 • ρ g (u - v) := by
      have : L_V p (u - v) = p.1 • (u - v) - p.2 • ρ g (u - v) := rfl
      exact sub_eq_zero.mp (this ▸ h0)
    have hn : p.1 * ‖u - v‖ = p.2 * ‖u - v‖ := by
      have h1 := congrArg norm heq
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hp.1.1, Real.norm_of_nonneg hp.2.1.1] at h1
      have hρ : ‖ρ g (u - v)‖ = ‖u - v‖ := by
        simpa [dist_zero_right, map_zero] using (hisom g).dist_eq (u - v) 0
      rwa [hρ] at h1
    by_contra hne
    exact hp.2.2 (mul_right_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)) hn)
  have hL_diff : Differentiable ℝ L_V :=
    (differentiable_fst.smul_const (ContinuousLinearMap.id ℝ V)).sub
      (differentiable_snd.smul_const (ρ g).toContinuousLinearMap)
  have hΦ_diff : DifferentiableOn ℝ Φ S_off := fun p hp ↦ by
    have hinj : Function.Injective (L_V p).toLinearMap := hL_inj p hp
    have hbij : Function.Bijective (L_V p).toLinearMap :=
      ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    let e : V ≃L[ℝ] V :=
      (LinearEquiv.ofBijective (L_V p).toLinearMap hbij).toContinuousLinearEquiv
    let u : (V →L[ℝ] V)ˣ :=
      { val := L_V p, inv := (e.symm : V →L[ℝ] V),
        val_inv := ContinuousLinearMap.ext fun x ↦ e.apply_symm_apply x,
        inv_val := ContinuousLinearMap.ext fun x ↦ e.symm_apply_apply x }
    have hinv_diff : DifferentiableAt ℝ (fun q ↦ Ring.inverse (L_V q)) p :=
      DifferentiableAt.comp (f := L_V) (g := Ring.inverse) p
        (hasFDerivAt_ringInverse (𝕜 := ℝ) u).differentiableAt (hL_diff p)
    have hrhs_diff : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦
        (1 - q.2) • ρ g b.1 - (1 - q.1) • a.1) p :=
      (((differentiableAt_const (1 : ℝ)).sub differentiableAt_snd).smul
        (differentiableAt_const _)).sub
        (((differentiableAt_const (1 : ℝ)).sub differentiableAt_fst).smul
          (differentiableAt_const _))
    exact (π.differentiableAt.comp p (hinv_diff.clm_apply hrhs_diff)).differentiableWithinAt
  have hν_off : ν (Φ '' S_off) = 0 :=
    hΦ_diff.addHaar_image_eq_zero_of_finrank_lt_finrank ν
      (by rw [Module.finrank_prod, Module.finrank_self ℝ]; exact lt_of_lt_of_le (by omega) hd3)
  let T : W →ₗ[ℝ] V := (LinearMap.id - ρ g) ∘ₗ W.subtype
  have hT_apply : ∀ z : W, T z = z.1 - ρ g z.1 := fun _ ↦ rfl
  let S_on_sub : Submodule ℝ W := (ℝ ∙ (ρ g b.1 - a.1)).comap T
  let S_on : Set W := (S_on_sub : Set W)
  let S_on_pos : Set W := {w | w ∈ C_W ∧ ∃ c : ℝ, 0 ≤ c ∧ T w = c • (ρ g b.1 - a.1)}
  have hν_on : ν S_on_pos = 0 := by
    have hd3W : 3 ≤ Module.finrank ℝ W := hd3
    rcases Nat.lt_trichotomy (Module.finrank ℝ (LinearMap.range T)) 1 with h0 | h1 | h2
    · exfalso; have hT0 : T = 0 := by
        rw [← LinearMap.range_eq_bot]; exact Submodule.finrank_eq_zero.mp (by omega)
      have hp0_eq : T p₀ = 0 := by simp [hT0]
      have hfix : ρ g x₀ = x₀ := (sub_eq_zero.mp (hT_apply p₀ ▸ hp0_eq)).symm
      exact hx₀.2 ((mem_singularSet_iff ρ K x₀).mpr
        ⟨(mem_fixedSubspaceSet_iff ρ K x₀).mp hx₀.1, g, hgK, hfix⟩)
    · let H_g : Submodule ℝ W := LinearMap.ker T
      have hker_dim : Module.finrank ℝ H_g = Module.finrank ℝ W - 1 := by
        have hrk := LinearMap.finrank_range_add_finrank_ker T
        change Module.finrank ℝ (LinearMap.range T) + Module.finrank ℝ H_g =
          Module.finrank ℝ W at hrk
        omega
      have hbot : H_gᗮ ≠ ⊥ := fun h ↦ by
        have hsum := Submodule.finrank_add_finrank_orthogonal H_g
        rw [hker_dim, h, finrank_bot, add_zero] at hsum; omega
      obtain ⟨e₀, he₀_mem, he₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      let e : W := (‖e₀‖⁻¹) • e₀
      have he_mem : e ∈ H_gᗮ := Submodule.smul_mem _ _ he₀_mem
      have he_norm : ‖e‖ = 1 := by
        dsimp only [e]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr he₀_ne)]
      have hker_eq : H_g = LinearMap.ker (innerSL ℝ e).toLinearMap := by
        have hrk := LinearMap.finrank_range_add_finrank_ker (innerSL ℝ e).toLinearMap
        have htop : LinearMap.range (innerSL ℝ e).toLinearMap = ⊤ := by
          rw [Submodule.eq_top_iff']; intro c; refine ⟨c • e, ?_⟩
          change inner ℝ e (c • e) = c
          rw [inner_smul_right, real_inner_self_eq_norm_sq, he_norm, one_pow, mul_one]
        have hker_f : Module.finrank ℝ (LinearMap.ker (innerSL ℝ e).toLinearMap) =
            Module.finrank ℝ W - 1 := by
          rw [htop, finrank_top, Module.finrank_self ℝ] at hrk; omega
        refine Submodule.eq_of_le_of_finrank_eq (fun z hz ↦ ?_) (by rw [hker_dim, hker_f])
        change inner ℝ e z = 0; rw [real_inner_comm]; exact he_mem z hz
      let ℓ := innerSL ℝ e
      have hker_out : ∀ z ∈ (LinearMap.ker ℓ.toLinearMap : Set W), z ∉ regW := by
        intro z hz hz_reg
        have hzT : z ∈ H_g := hker_eq ▸ hz
        have hfix : ρ g z.1 = z.1 := (sub_eq_zero.mp (hT_apply z ▸ hzT)).symm
        exact hz_reg ((mem_singularSet_iff ρ K z.1).mpr
          ⟨(mem_fixedSubspaceSet_iff ρ K z.1).mp z.2, g, hgK, hfix⟩)
      have hreg_sub : regW ⊆ (LinearMap.ker ℓ.toLinearMap : Set W)ᶜ :=
        fun z hz h ↦ hker_out z h hz
      have hp₀_reg : p₀ ∈ regW := hx₀.2
      have hC_sub : C_W ⊆ connectedComponentIn (LinearMap.ker ℓ.toLinearMap : Set W)ᶜ p₀ :=
        isPreconnected_connectedComponentIn.subset_connectedComponentIn
          (mem_connectedComponentIn hp₀_reg)
          fun _ hw ↦ hreg_sub (connectedComponentIn_subset regW p₀ hw)
      have hC_sign : (∀ z ∈ C_W, 0 < inner ℝ e z) ∨ (∀ z ∈ C_W, inner ℝ e z < 0) := by
        rcases connectedComponentIn_compl_ker_eq_pos_or_neg ℓ (hreg_sub hp₀_reg) with hpos | hneg
        · exact Or.inl fun z hz ↦ by have := hC_sub hz; rwa [hpos] at this
        · exact Or.inr fun z hz ↦ by have := hC_sub hz; rwa [hneg] at this
      have hS_empty : S_on_pos = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]; rintro w ⟨hwC, c, hc0_le, hc⟩
        let α := inner ℝ e a; let β := inner ℝ e b; let ζ := inner ℝ e w
        let a₀ := a - α • e; let b₀ := b - β • e; let w₀ := w - ζ • e
        have hmem_Hg : ∀ z : W, z - inner ℝ e z • e ∈ H_g := fun z ↦ by
          rw [hker_eq]; change inner ℝ e (z - inner ℝ e z • e) = 0
          rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, he_norm,
            one_pow, mul_one, sub_self]
        have ha_fix : ρ g a₀.1 = a₀.1 :=
          (sub_eq_zero.mp (hT_apply a₀ ▸ show T a₀ = 0 from hmem_Hg a)).symm
        have hb_fix : ρ g b₀.1 = b₀.1 :=
          (sub_eq_zero.mp (hT_apply b₀ ▸ show T b₀ = 0 from hmem_Hg b)).symm
        have hw_fix : ρ g w₀.1 = w₀.1 :=
          (sub_eq_zero.mp (hT_apply w₀ ▸ show T w₀ = 0 from hmem_Hg w)).symm
        have hc0 : c ≠ 0 := fun hcz ↦ by
          subst hcz; rw [zero_smul] at hc
          exact hker_out w (hker_eq ▸ hc) (connectedComponentIn_subset regW p₀ hwC)
        have hc_pos : 0 < c := lt_of_le_of_ne hc0_le hc0.symm
        have hTw : T w = ζ • (e.1 - ρ g e.1) := by
          have hw_dec : w = w₀ + ζ • e := by dsimp [w₀]; abel
          rw [hT_apply]; calc w.1 - ρ g w.1
              = (w₀.1 + ζ • e.1) - ρ g (w₀.1 + ζ • e.1) := by simp [hw_dec]
            _ = ζ • (e.1 - ρ g e.1) := by rw [map_add, map_smul, hw_fix]; module
        have hrhs : ρ g b.1 - a.1 = (b₀.1 - a₀.1) + β • ρ g e.1 - α • e.1 := by
          have ha_dec : a = a₀ + α • e := by dsimp [a₀]; abel
          have hb_dec : b = b₀ + β • e := by dsimp [b₀]; abel
          calc ρ g b.1 - a.1
              = ρ g (b₀.1 + β • e.1) - (a₀.1 + α • e.1) := by simp [ha_dec, hb_dec]
            _ = (b₀.1 - a₀.1) + β • ρ g e.1 - α • e.1 := by
              rw [map_add, map_smul, hb_fix]; module
        have hbal : ζ • (e.1 - ρ g e.1) = c • ((b₀.1 - a₀.1) + β • ρ g e.1 - α • e.1) := by
          rw [← hTw, hc, hrhs]
        have hinner_ba_e : inner ℝ (b₀.1 - a₀.1) e.1 = 0 := by
          have h1 : inner ℝ (b₀ - a₀) e = 0 :=
            he_mem _ (Submodule.sub_mem _ (hmem_Hg b) (hmem_Hg a))
          simpa [Submodule.coe_inner] using h1
        have hinner_ba_ge : inner ℝ (b₀.1 - a₀.1) (ρ g e.1) = 0 := by
          have hfix_ba : ρ g (b₀.1 - a₀.1) = b₀.1 - a₀.1 := by
            rw [map_sub, hb_fix, ha_fix]
          calc inner ℝ (b₀.1 - a₀.1) (ρ g e.1)
              = inner ℝ (ρ g (b₀.1 - a₀.1)) (ρ g e.1) := by rw [hfix_ba]
            _ = inner ℝ (b₀.1 - a₀.1) e.1 := isometry_inner_map_map (hisom g) _ _
            _ = 0 := hinner_ba_e
        have hba_zero : b₀ = a₀ := by
          have h1 := congrArg (inner ℝ (b₀.1 - a₀.1)) hbal
          rw [inner_smul_right, inner_sub_right, hinner_ba_e, hinner_ba_ge, sub_zero, mul_zero,
            inner_smul_right, inner_sub_right, inner_add_right, real_inner_self_eq_norm_sq,
            inner_smul_right, hinner_ba_ge, mul_zero, add_zero, inner_smul_right, hinner_ba_e,
            mul_zero, sub_zero] at h1
          have hn0 : ‖b₀.1 - a₀.1‖ ^ 2 = 0 := (mul_eq_zero.mp h1.symm).resolve_left hc0
          exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hn0)))
        rw [hba_zero, sub_self, zero_add] at hbal
        have he_eq : (ζ + c * α) • e.1 = (ζ + c * β) • ρ g e.1 := by
          have h0 : (ζ + c * α) • e.1 - (ζ + c * β) • ρ g e.1 = 0 := by
            calc (ζ + c * α) • e.1 - (ζ + c * β) • ρ g e.1
                = ζ • (e.1 - ρ g e.1) - c • (β • ρ g e.1 - α • e.1) := by module
              _ = 0 := by rw [hbal, sub_self]
          exact sub_eq_zero.mp h0
        have he1 : ‖e.1‖ = 1 := he_norm
        have hge1 : ‖ρ g e.1‖ = 1 := by
          have := (hisom g).dist_eq e.1 0; simpa [dist_zero_right, map_zero, he1] using this
        have habs : |ζ + c * α| = |ζ + c * β| := by
          have h1 := congrArg norm he_eq
          simpa [norm_smul, he1, hge1] using h1
        have he_not_fix : ρ g e.1 ≠ e.1 := fun hfix ↦ by
          have he_ker : e ∈ H_g := show T e = 0 from (hT_apply e).trans (sub_eq_zero.mpr hfix.symm)
          rw [hker_eq] at he_ker
          have h0 : inner ℝ e e = 0 := he_ker
          rw [real_inner_self_eq_norm_sq, he_norm] at h0; norm_num at h0
        have hsign_eq : ζ + c * α = ζ + c * β ∧ ζ + c * α ≠ 0 := by
          rcases hC_sign with hpos | hneg
          · have ha_pos : 0 < α := hpos a haC
            have hb_pos : 0 < β := hpos b hbC
            have hw_pos : 0 < ζ := hpos w hwC
            have h1 : 0 < ζ + c * α := by positivity
            have h2 : 0 < ζ + c * β := by positivity
            rw [abs_of_pos h1, abs_of_pos h2] at habs
            exact ⟨habs, h1.ne'⟩
          · have ha_neg : α < 0 := hneg a haC
            have hb_neg : β < 0 := hneg b hbC
            have hw_neg : ζ < 0 := hneg w hwC
            have h1 : ζ + c * α < 0 := by nlinarith
            have h2 : ζ + c * β < 0 := by nlinarith
            rw [abs_of_neg h1, abs_of_neg h2] at habs
            exact ⟨by linarith, h1.ne⟩
        have he_eq' : (ζ + c * α) • e.1 = (ζ + c * α) • ρ g e.1 := by
          rw [← hsign_eq.1] at he_eq; exact he_eq
        exact he_not_fix (smul_right_injective V hsign_eq.2 he_eq').symm
      rw [hS_empty, MeasureTheory.measure_empty]
    · have hS_lt : Module.finrank ℝ S_on_sub < Module.finrank ℝ W := by
        let T_sub := T.domRestrict S_on_sub
        have hrk := LinearMap.finrank_range_add_finrank_ker T_sub
        change Module.finrank ℝ (LinearMap.range T_sub) +
          Module.finrank ℝ (LinearMap.ker T_sub) = Module.finrank ℝ S_on_sub at hrk
        have hr_le : Module.finrank ℝ (LinearMap.range T_sub) ≤ 1 := by
          refine (Submodule.finrank_mono ?_).trans
            ((finrank_span_le_card ({ρ g b.1 - a.1} : Set V)).trans (by simp))
          intro x hx; rcases hx with ⟨⟨w, hw⟩, rfl⟩; exact hw
        let incl : LinearMap.ker T_sub →ₗ[ℝ] LinearMap.ker T :=
          { toFun := fun u ↦ ⟨u.1.1, LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp u.2)⟩
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        have hk_le : Module.finrank ℝ (LinearMap.ker T_sub) ≤
            Module.finrank ℝ (LinearMap.ker T) :=
          LinearMap.finrank_le_finrank_of_injective (f := incl)
            fun u v huv ↦ Subtype.ext (Subtype.ext (congrArg (fun x : LinearMap.ker T ↦ x.1) huv))
        have hrkT := LinearMap.finrank_range_add_finrank_ker T
        change Module.finrank ℝ (LinearMap.range T) + Module.finrank ℝ (LinearMap.ker T) =
          Module.finrank ℝ W at hrkT
        omega
      have hν_sub : ν S_on = 0 := MeasureTheory.Measure.addHaar_submodule ν S_on_sub
        fun htop ↦ by rw [htop, finrank_top] at hS_lt; exact lt_irrefl _ hS_lt
      exact MeasureTheory.measure_mono_null (fun w ⟨_, c, _, hc⟩ ↦
        show T w ∈ ℝ ∙ (ρ g b.1 - a.1) from Submodule.mem_span_singleton.mpr ⟨c, hc.symm⟩) hν_sub
  refine MeasureTheory.measure_mono_null (fun w ⟨hwC, s, hs, t, ht, heq⟩ ↦ ?_)
    (MeasureTheory.measure_union_null hν_off hν_on)
  by_cases hst : s = t
  · subst hst; right
    by_cases hs0 : s = 0
    · subst hs0; exfalso; apply hab; simpa using heq
    · have hs_pos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
      refine ⟨hwC, (1 - s) / s, div_nonneg (sub_nonneg.mpr hs.2) hs_pos.le, ?_⟩
      have heq' : s • (w.1 - ρ g w.1) = (1 - s) • (ρ g b.1 - a.1) := by
        have h0 : s • (w.1 - ρ g w.1) - (1 - s) • (ρ g b.1 - a.1) =
            ((1 - s) • a.1 + s • w.1) - ρ g ((1 - s) • b.1 + s • w.1) := by
          rw [map_add, map_smul, map_smul]; module
        rw [heq, sub_self] at h0; exact sub_eq_zero.mp h0
      have hdiv := congrArg (s⁻¹ • ·) heq'
      simp only [smul_smul, inv_mul_cancel₀ hs0, one_smul] at hdiv
      rw [hT_apply, hdiv, div_eq_mul_inv, mul_comm (1 - s) s⁻¹]
  · left; refine ⟨(s, t), ⟨hs, ht, hst⟩, ?_⟩
    have hinj : Function.Injective (L_V (s, t)).toLinearMap := hL_inj (s, t) ⟨hs, ht, hst⟩
    have hbij : Function.Bijective (L_V (s, t)).toLinearMap :=
      ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    let e : V ≃L[ℝ] V :=
      (LinearEquiv.ofBijective (L_V (s, t)).toLinearMap hbij).toContinuousLinearEquiv
    have he_inv : Ring.inverse (L_V (s, t)) = (e.symm : V →L[ℝ] V) := by
      let u : (V →L[ℝ] V)ˣ :=
        { val := L_V (s, t), inv := (e.symm : V →L[ℝ] V),
          val_inv := ContinuousLinearMap.ext fun x ↦ e.apply_symm_apply x,
          inv_val := ContinuousLinearMap.ext fun x ↦ e.symm_apply_apply x }
      exact Ring.inverse_unit u
    have hL_app : L_V (s, t) w.1 = s • w.1 - t • ρ g w.1 := rfl
    have hLw : L_V (s, t) w.1 = (1 - t) • ρ g b.1 - (1 - s) • a.1 := by
      have h0 : (s • w.1 - t • ρ g w.1) - ((1 - t) • ρ g b.1 - (1 - s) • a.1) =
          ((1 - s) • a.1 + s • w.1) - ρ g ((1 - t) • b.1 + t • w.1) := by
        rw [map_add, map_smul, map_smul]; module
      rw [heq, sub_self] at h0; exact hL_app.trans (sub_eq_zero.mp h0)
    have hw1 : Ring.inverse (L_V (s, t)) ((1 - t) • ρ g b.1 - (1 - s) • a.1) = w.1 := by
      rw [he_inv, ← hLw]; exact e.symm_apply_apply w.1
    dsimp only [Φ]; rw [hw1]
    exact Subtype.ext ((W.coe_orthogonalProjectionOnto_apply w.1).symm ▸
      W.starProjection_eq_self_iff.mpr w.2)

/-- Existence of a perturbed polygonal arc from `⟨x₀, hx₀.1⟩` to `⟨ρ h₀ x₀, _⟩` inside the regular
connected component in `fixedSubspace ρ K` (`finrank ≥ 3`) with no `180°` turns and full
non-adjacent `Γ`-translate avoidance. -/
lemma exists_perturbed_polygonal_loop {Γ V : Type*} [Group Γ] [Finite Γ]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ρ : Representation ℝ Γ V} (hisom : ∀ γ : Γ, Isometry (ρ γ))
    {K : Subgroup Γ} (hd3 : 3 ≤ Module.finrank ℝ (fixedSubspace ρ K))
    {h₀ : Γ} {x₀ : V} (hx₀ : x₀ ∈ fixedSubspaceSet ρ K \ singularSet ρ K)
    (hp₁_mem : ρ h₀ x₀ ∈ connectedComponentIn (fixedSubspaceSet ρ K \ singularSet ρ K) x₀) :
    ∃ (N : ℕ) (_ : 3 ≤ N) (q' : Fin (N + 1) → fixedSubspace ρ K),
      q' 0 = ⟨x₀, hx₀.1⟩ ∧ (q' ⟨N, Nat.lt_succ_self N⟩).1 = ρ h₀ x₀ ∧
      (∀ i : Fin N, q' i.castSucc ≠ q' i.succ) ∧
      (∀ i : Fin N, segment ℝ (q' i.castSucc) (q' i.succ) ⊆
        connectedComponentIn {w : fixedSubspace ρ K | w.1 ∉ singularSet ρ K} ⟨x₀, hx₀.1⟩) ∧
      (∀ i : Fin (N - 1), q' ⟨i.1 + 2, by omega⟩ ∉ affineSpan ℝ
        ({q' ⟨i.1, by omega⟩, q' ⟨i.1 + 1, by omega⟩} : Set (fixedSubspace ρ K))) ∧
      (q' ⟨N - 1, by omega⟩ ∉ affineSpan ℝ
        (insert (q' ⟨N, Nat.lt_succ_self N⟩)
          (Set.singleton ((fixedSubspace ρ K).orthogonalProjectionOnto
            (ρ h₀ (q' ⟨1, by omega⟩).1))))) ∧
      (∀ i r : Fin N, ∀ g : Γ,
        ∀ x ∈ segment ℝ (q' i.castSucc) (q' i.succ),
        ∀ y ∈ segment ℝ (q' r.castSucc) (q' r.succ),
        x.1 = ρ g y.1 →
          (i = r ∧ g ∈ K ∧ x = y) ∨
          (i.1 = r.1 + 1 ∧ g ∈ K ∧ x = q' i.castSucc ∧ y = q' i.castSucc) ∨
          (r.1 = i.1 + 1 ∧ g ∈ K ∧ x = q' r.castSucc ∧ y = q' r.castSucc) ∨
          (i.1 = N - 1 ∧ r.1 = 0 ∧ h₀⁻¹ * g ∈ K ∧
            x = q' ⟨N, Nat.lt_succ_self N⟩ ∧ y = q' 0) ∨
          (i.1 = 0 ∧ r.1 = N - 1 ∧ g * h₀ ∈ K ∧
            x = q' 0 ∧ y = q' ⟨N, Nat.lt_succ_self N⟩)) := by
  classical
  let _ : Fintype Γ := Fintype.ofFinite Γ
  let W := fixedSubspace ρ K; let regW : Set W := {w | w.1 ∉ singularSet ρ K}
  let p₀ : W := ⟨x₀, hx₀.1⟩; let C_W : Set W := connectedComponentIn regW p₀
  have hC_open : IsOpen C_W := (isOpen_regW ρ K).connectedComponentIn
  have hp₁_W : ∃ p₁ ∈ C_W, p₁.1 = ρ h₀ x₀ := by
    have hmem := hp₁_mem; rw [← subtypeVal_image_connectedComponentIn_regW hx₀] at hmem
    obtain ⟨p₁, hp₁, hp₁_eq⟩ := hmem; exact ⟨p₁, hp₁, hp₁_eq⟩
  obtain ⟨p₁, hp₁_C, hp₁_eq⟩ := hp₁_W
  have hp₀_C : p₀ ∈ C_W := mem_connectedComponentIn hx₀.2
  obtain ⟨N, q, hN3, hq0, hqN, hq_seg⟩ :=
    polygonal_chain_in_CW hC_open isPreconnected_connectedComponentIn hp₀_C hp₁_C
  choose r_seg hr_pos hr_seg using fun i : Fin N ↦
    exists_radius_segment_subset_open hC_open (hq_seg i)
  choose r_ball hrb_pos hrb_sub using fun i : Fin (N + 1) ↦
    Metric.isOpen_iff.mp hC_open (q i) (by
      rcases eq_or_ne i 0 with rfl | hi0
      · exact hq0 ▸ hp₀_C
      · have hi1 : i.1 ≠ 0 := Fin.val_ne_of_ne hi0
        let j : Fin N := ⟨i.1 - 1, by omega⟩
        have hmem : q i ∈ segment ℝ (q j.castSucc) (q j.succ) := by
          have : i = j.succ := Fin.ext (by simp [j]; omega)
          rw [this]; exact right_mem_segment ℝ _ _
        exact hq_seg j hmem)
  have _ : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  let R_seg : ℝ := Finset.univ.inf' Finset.univ_nonempty r_seg
  let R_ball : ℝ := Finset.univ.inf' Finset.univ_nonempty r_ball
  let ε : ℝ := min R_seg R_ball
  have hε_pos : 0 < ε := lt_min
    ((Finset.lt_inf'_iff _).mpr fun i _ ↦ hr_pos i)
    ((Finset.lt_inf'_iff _).mpr fun i _ ↦ hrb_pos i)
  have hε_ball : ∀ i : Fin (N + 1), Metric.ball (q i) ε ⊆ C_W := fun i ↦
    (Metric.ball_subset_ball
      ((min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ i)))).trans (hrb_sub i)
  have hε_seg : ∀ i : Fin N, ∀ a ∈ Metric.ball (q i.castSucc) ε,
      ∀ b ∈ Metric.ball (q i.succ) ε, segment ℝ a b ⊆ C_W := fun i a ha b hb ↦
    hr_seg i a (Metric.ball_subset_ball
        (min_le_left _ _ |>.trans (Finset.inf'_le _ (Finset.mem_univ i))) ha)
      b (Metric.ball_subset_ball
        (min_le_left _ _ |>.trans (Finset.inf'_le _ (Finset.mem_univ i))) hb)
  let _ : MeasurableSpace W := borel W; have _ : BorelSpace W := ⟨rfl⟩
  let ν : MeasureTheory.Measure W := MeasureTheory.Measure.addHaar
  let π := W.orthogonalProjectionOnto
  let GoodPrefix (k : ℕ) (hk : k ≤ N - 1) (f : Fin (k + 1) → W) : Prop :=
    f 0 = p₀ ∧
    (∀ j : Fin (k + 1), f j ∈ Metric.ball (q ⟨j.1, by omega⟩) ε) ∧
    (∀ j : Fin (k + 1), 1 ≤ j.1 → ∀ g : Γ, (f j).1 ≠ ρ g p₀.1) ∧
    (∀ j : Fin (k + 1), ∀ r : Fin k, r.1 + 1 < j.1 → ∀ g : Γ,
      (f j).1 ∉ ρ g '' (Subtype.val '' segment ℝ (f r.castSucc) (f r.succ))) ∧
    (∀ j : Fin (k + 1), 2 ≤ j.1 → f j ∉ affineSpan ℝ
      ({f ⟨j.1 - 2, by omega⟩, f ⟨j.1 - 1, by omega⟩} : Set W)) ∧
    (∀ j : Fin k, ∀ x ∈ segment ℝ (f j.castSucc) (f j.succ), ∀ g : Γ,
      x.1 = ρ g p₀.1 → j.1 = 0 ∧ g ∈ K ∧ x = p₀) ∧
    (∀ j : Fin k, ∀ g : Γ, g ∉ K → Disjoint
      (ρ g '' (Subtype.val '' segment ℝ (f j.castSucc) (f j.succ)))
      (Subtype.val '' segment ℝ (f j.castSucc) (f j.succ))) ∧
    (∀ j r : Fin k, r.1 < j.1 → ∀ g : Γ,
      ∀ x ∈ segment ℝ (f j.castSucc) (f j.succ),
      ∀ y ∈ segment ℝ (f r.castSucc) (f r.succ),
      x.1 = ρ g y.1 → r.1 + 1 = j.1 ∧ g ∈ K ∧ x = f j.castSucc ∧ y = f j.castSucc)
  have hprefix_C : ∀ {k : ℕ} (hk : k ≤ N - 1) (f : Fin (k + 1) → W), GoodPrefix k hk f →
      ∀ j : Fin (k + 1), f j ∈ C_W := fun hk _ hf j ↦ hε_ball _ (hf.2.1 j)
  have hprefix_segC : ∀ {k : ℕ} (hk : k ≤ N - 1) (f : Fin (k + 1) → W), GoodPrefix k hk f →
      ∀ j : Fin k, segment ℝ (f j.castSucc) (f j.succ) ⊆ C_W := fun hk _ hf j ↦
    hε_seg ⟨j.1, by omega⟩ _ (hf.2.1 j.castSucc) _ (hf.2.1 j.succ)
  have hnot_sing_C : ∀ w ∈ C_W, ∀ g : Γ, g ∉ K → w.1 ≠ ρ g w.1 := fun w hw g hg h ↦
    (connectedComponentIn_subset regW p₀ hw)
      ((mem_singularSet_iff ρ K w.1).mpr ⟨(mem_fixedSubspace_iff ρ K w.1).mp w.2, g, hg, h.symm⟩)
  have hpick : ∀ {k : ℕ} (hk : k + 1 ≤ N - 1) (f : Fin (k + 1) → W) (hf : GoodPrefix k (by omega) f)
      (B : Set W) (hB : ν B = 0),
      ∃ w ∈ Metric.ball (q ⟨k + 1, by omega⟩) ε, w ∉ B ∧
        GoodPrefix (k + 1) hk (Fin.snoc (α := fun _ ↦ W) f w) := by
    intro k hk f hf B hB
    let fk : W := f ⟨k, Nat.lt_succ_self k⟩
    have hfk_C : fk ∈ C_W := hprefix_C (by omega) f hf _
    let B₁ : Set W := ⋃ g : Γ, (affineSpan ℝ ({π (ρ g p₀.1)} : Set W) : Set W)
    let B₂ : Set W := ⋃ r : Fin k, ⋃ g : Γ, (affineSpan ℝ
      ({π (ρ g (f r.castSucc).1), π (ρ g (f r.succ).1)} : Set W) : Set W)
    let B₃ : Set W := ⋃ r : Fin k, ⋃ g : Γ, (affineSpan ℝ
      ({fk, π (ρ g (f r.castSucc).1), π (ρ g (f r.succ).1)} : Set W) : Set W)
    let B₄ : Set W := ⋃ g : Γ, (affineSpan ℝ ({fk, π (ρ g p₀.1)} : Set W) : Set W)
    let B₅ : Set W := ⋃ g ∈ ({g : Γ | g ∉ K} : Set Γ), {w ∈ C_W |
      ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1,
        (1 - s) • fk.1 + s • w.1 = ρ g ((1 - t) • fk.1 + t • w.1)}
    have hνB₁ : ν B₁ = 0 := MeasureTheory.measure_iUnion_null fun g ↦ by
      simpa using addHaar_affineSpan_finset_eq_zero ν hd3 {π (ρ g p₀.1)} (by simp)
    have hνB₂ : ν B₂ = 0 := MeasureTheory.measure_iUnion_null fun r ↦
      MeasureTheory.measure_iUnion_null fun g ↦ by
        simpa using addHaar_affineSpan_finset_eq_zero ν hd3
          {π (ρ g (f r.castSucc).1), π (ρ g (f r.succ).1)}
          (Finset.card_le_two.trans (by omega))
    have hνB₃ : ν B₃ = 0 := MeasureTheory.measure_iUnion_null fun r ↦
      MeasureTheory.measure_iUnion_null fun g ↦ by
        simpa using addHaar_affineSpan_finset_eq_zero ν hd3
          {fk, π (ρ g (f r.castSucc).1), π (ρ g (f r.succ).1)}
          ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two))
    have hνB₄ : ν B₄ = 0 := MeasureTheory.measure_iUnion_null fun g ↦ by
      simpa using addHaar_affineSpan_finset_eq_zero ν hd3 {fk, π (ρ g p₀.1)}
        (Finset.card_le_two.trans (by omega))
    have hνB₅ : ν B₅ = 0 := MeasureTheory.measure_iUnion_null fun g ↦
      MeasureTheory.measure_iUnion_null fun hg ↦
        addHaar_badSet_eq_zero hisom hd3 hx₀ ν fk fk hfk_C hfk_C hg
          (hnot_sing_C fk hfk_C g hg)
    let Ball : Set W := Metric.ball (q ⟨k + 1, by omega⟩) ε
    let Bad : Set W := B ∪ B₁ ∪ B₂ ∪ B₃ ∪ B₄ ∪ B₅
    have hBad : ν Bad = 0 := by
      simp only [Bad]
      exact MeasureTheory.measure_union_null (MeasureTheory.measure_union_null
        (MeasureTheory.measure_union_null (MeasureTheory.measure_union_null
          (MeasureTheory.measure_union_null hB hνB₁) hνB₂) hνB₃) hνB₄) hνB₅
    have hnonempty : (Ball \ Bad).Nonempty := by
      by_contra hempty; rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
      have h0 : ν Ball = 0 := MeasureTheory.measure_mono_null hempty hBad
      exact (Metric.isOpen_ball.measure_pos ν (Metric.nonempty_ball.mpr hε_pos)).ne' h0
    obtain ⟨w, hw_ball, hw_not⟩ := hnonempty
    have hw_C : w ∈ C_W := hε_ball _ hw_ball
    have hwB : w ∉ B := fun h ↦ hw_not (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))
    have hwB₁ : w ∉ B₁ := fun h ↦ hw_not (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
    have hwB₂ : w ∉ B₂ := fun h ↦ hw_not (Or.inl (Or.inl (Or.inl (Or.inr h))))
    have hwB₃ : w ∉ B₃ := fun h ↦ hw_not (Or.inl (Or.inl (Or.inr h)))
    have hwB₄ : w ∉ B₄ := fun h ↦ hw_not (Or.inl (Or.inr h))
    have hwB₅ : w ∉ B₅ := fun h ↦ hw_not (Or.inr h)
    have hπ_self : ∀ u : W, π u.1 = u := fun u ↦
      Subtype.ext ((W.coe_orthogonalProjectionOnto_apply u.1).symm ▸
        W.starProjection_eq_self_iff.mpr u.2)
    have hf'_lt : ∀ (j : Fin (k + 2)) (hj : j.1 < k + 1),
        Fin.snoc (α := fun _ ↦ W) f w j = f ⟨j.1, hj⟩ := fun j hj ↦ by
      have hjeq : j = (⟨j.1, hj⟩ : Fin (k + 1)).castSucc := rfl
      conv_lhs => rw [hjeq]
      exact Fin.snoc_castSucc (α := fun _ ↦ W) w f ⟨j.1, hj⟩
    have hf'_last : Fin.snoc (α := fun _ ↦ W) f w ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ = w :=
      Fin.snoc_last (α := fun _ ↦ W) w f
    have hf'_cast : ∀ r : Fin (k + 1), Fin.snoc (α := fun _ ↦ W) f w r.castSucc = f r :=
      fun r ↦ Fin.snoc_castSucc (α := fun _ ↦ W) w f r
    refine ⟨w, hw_ball, hwB, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h0 : (0 : Fin (k + 2)) = (0 : Fin (k + 1)).castSucc := rfl
      rw [h0, hf'_cast]; exact hf.1
    · intro j; by_cases hj : j.1 < k + 1
      · rw [hf'_lt j hj]; exact hf.2.1 ⟨j.1, hj⟩
      · have hj_val : j.1 = k + 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp j.isLt) (not_lt.mp hj)
        have hj_eq : j = ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := Fin.ext hj_val
        subst hj_eq; rw [hf'_last]; exact hw_ball
    · intro j hj1 g; by_cases hj : j.1 < k + 1
      · rw [hf'_lt j hj]; exact hf.2.2.1 ⟨j.1, hj⟩ hj1 g
      · have hj_val : j.1 = k + 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp j.isLt) (not_lt.mp hj)
        have hj_eq : j = ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := Fin.ext hj_val
        subst hj_eq; rw [hf'_last]; intro heq; apply hwB₁
        refine Set.mem_iUnion.mpr ⟨g, ?_⟩
        have hw_eq : w = π (ρ g p₀.1) := by rw [← heq, hπ_self]
        rw [hw_eq]; exact subset_affineSpan ℝ _ (Set.mem_singleton _)
    · intro j r hr g; by_cases hj : j.1 < k + 1
      · rw [hf'_lt j hj]
        have hrk : r.1 < k := by omega
        have hr_c : r.castSucc.1 < k + 1 := by simp; omega
        have hr_s : r.succ.1 < k + 1 := by simp; omega
        have h1 : Fin.snoc (α := fun _ ↦ W) f w r.castSucc = f (⟨r.1, hrk⟩ : Fin k).castSucc :=
          hf'_lt r.castSucc hr_c
        have h2 : Fin.snoc (α := fun _ ↦ W) f w r.succ = f (⟨r.1, hrk⟩ : Fin k).succ :=
          hf'_lt r.succ hr_s
        rw [h1, h2]; exact hf.2.2.2.1 ⟨j.1, hj⟩ ⟨r.1, hrk⟩ hr g
      · have hj_val : j.1 = k + 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp j.isLt) (not_lt.mp hj)
        have hj_eq : j = ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := Fin.ext hj_val
        subst hj_eq; rw [hf'_last]
        rintro ⟨_, ⟨y, hy, rfl⟩, hyw⟩
        have hrk : r.1 < k := by simp at hr; omega
        have hr_c : r.castSucc.1 < k + 1 := by simp; omega
        have hr_s : r.succ.1 < k + 1 := by simp; omega
        have h1 : Fin.snoc (α := fun _ ↦ W) f w r.castSucc = f (⟨r.1, hrk⟩ : Fin k).castSucc :=
          hf'_lt r.castSucc hr_c
        have h2 : Fin.snoc (α := fun _ ↦ W) f w r.succ = f (⟨r.1, hrk⟩ : Fin k).succ :=
          hf'_lt r.succ hr_s
        rw [h1, h2] at hy
        rw [segment_eq_image] at hy
        rcases hy with ⟨t, ht, rfl⟩
        apply hwB₂; refine Set.mem_iUnion.mpr ⟨⟨r.1, hrk⟩, Set.mem_iUnion.mpr ⟨g, ?_⟩⟩
        have hπ_eq : w = (1 - t) • π (ρ g (f (⟨r.1, hrk⟩ : Fin k).castSucc).1) +
            t • π (ρ g (f (⟨r.1, hrk⟩ : Fin k).succ).1) := by
          have hcongr := congrArg π hyw.symm
          simpa [hπ_self, map_add, map_smul] using hcongr
        have haS : π (ρ g (f (⟨r.1, hrk⟩ : Fin k).castSucc).1) ∈
            ({π (ρ g (f (⟨r.1, hrk⟩ : Fin k).castSucc).1),
              π (ρ g (f (⟨r.1, hrk⟩ : Fin k).succ).1)} : Set W) := by simp
        have hbS : π (ρ g (f (⟨r.1, hrk⟩ : Fin k).succ).1) ∈
            ({π (ρ g (f (⟨r.1, hrk⟩ : Fin k).castSucc).1),
              π (ρ g (f (⟨r.1, hrk⟩ : Fin k).succ).1)} : Set W) := by simp
        rw [hπ_eq]
        exact (affineSpan ℝ _).convex.segment_subset
          (subset_affineSpan ℝ _ haS) (subset_affineSpan ℝ _ hbS)
          (by rw [segment_eq_image]; exact ⟨t, ht, rfl⟩)
    · intro j hj2; by_cases hj : j.1 < k + 1
      · have hj_2 : (⟨j.1 - 2, by have := j.isLt; omega⟩ : Fin (k + 2)).1 < k + 1 := by
          change j.1 - 2 < k + 1; omega
        have hj_1 : (⟨j.1 - 1, by have := j.isLt; omega⟩ : Fin (k + 2)).1 < k + 1 := by
          change j.1 - 1 < k + 1; omega
        rw [hf'_lt j hj, hf'_lt ⟨j.1 - 2, by have := j.isLt; omega⟩ hj_2,
          hf'_lt ⟨j.1 - 1, by have := j.isLt; omega⟩ hj_1]
        have hnc := hf.2.2.2.2.1 ⟨j.1, hj⟩ hj2
        change f ⟨j.1, hj⟩ ∉ affineSpan ℝ
          ({f ⟨j.1 - 2, by omega⟩, f ⟨j.1 - 1, by omega⟩} : Set W) at hnc
        exact hnc
      · have hj_val : j.1 = k + 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp j.isLt) (not_lt.mp hj)
        have hj_eq : j = ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := Fin.ext hj_val
        subst hj_eq; rw [hf'_last]
        have hk1 : 1 ≤ k := by simp at hj2; omega
        let r0 : Fin k := ⟨k - 1, by omega⟩
        have hk2_lt : (⟨k + 1 - 2, by omega⟩ : Fin (k + 2)).1 < k + 1 := by
          change k + 1 - 2 < k + 1; omega
        have hk1_lt : (⟨k + 1 - 1, by omega⟩ : Fin (k + 2)).1 < k + 1 := by
          change k + 1 - 1 < k + 1; omega
        have h1 : Fin.snoc (α := fun _ ↦ W) f w ⟨(k + 1) - 2, by omega⟩ = f r0.castSucc := by
          rw [hf'_lt _ hk2_lt]; exact congrArg f (Fin.ext (by simp [r0]))
        have h2 : Fin.snoc (α := fun _ ↦ W) f w ⟨(k + 1) - 1, by omega⟩ = fk := by
          rw [hf'_lt _ hk1_lt]; exact congrArg f (Fin.ext (by simp))
        have h3 : f r0.succ = fk := congrArg f (Fin.ext (by simp [r0]; omega))
        rw [h1, h2]; intro hw_mem; apply hwB₃
        refine Set.mem_iUnion.mpr ⟨r0, Set.mem_iUnion.mpr ⟨(1 : Γ), ?_⟩⟩
        have hset : ({f r0.castSucc, fk} : Set W) ⊆
            {fk, π (ρ 1 (f r0.castSucc).1), π (ρ 1 (f r0.succ).1)} := by
          intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
          rcases hz with rfl | rfl
          · right; left; simp [hπ_self]
          · left; rfl
        exact affineSpan_mono ℝ hset hw_mem
    · intro j x hx g hxg; by_cases hj : j.1 < k
      · have hj_c : j.castSucc.1 < k + 1 := by simp; omega
        have hj_s : j.succ.1 < k + 1 := by simp; omega
        have h1 : Fin.snoc (α := fun _ ↦ W) f w j.castSucc = f (⟨j.1, hj⟩ : Fin k).castSucc :=
          hf'_lt j.castSucc hj_c
        have h2 : Fin.snoc (α := fun _ ↦ W) f w j.succ = f (⟨j.1, hj⟩ : Fin k).succ :=
          hf'_lt j.succ hj_s
        rw [h1, h2] at hx
        obtain ⟨hj0, hgK, hx0⟩ := hf.2.2.2.2.2.1 ⟨j.1, hj⟩ x hx g hxg
        exact ⟨hj0, hgK, hx0⟩
      · have hj_val : j.1 = k := Nat.le_antisymm (Nat.lt_succ_iff.mp j.isLt) (not_lt.mp hj)
        have hj_eq : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hj_val
        subst hj_eq
        have h1 : Fin.snoc (α := fun _ ↦ W) f w (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).castSucc =
            fk := hf'_cast _
        have h2 : Fin.snoc (α := fun _ ↦ W) f w (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).succ =
            w := by
          have : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).succ =
              ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := Fin.ext (by simp)
          rw [this, hf'_last]
        rw [h1, h2] at hx
        rw [segment_eq_image'] at hx
        rcases hx with ⟨s, hs, rfl⟩
        by_cases hs0 : s = 0
        · subst hs0; simp only [zero_smul, add_zero] at hxg ⊢
          by_cases hk0 : k = 0
          · subst hk0
            have hfk0 : fk = p₀ := by dsimp [fk]; exact hf.1
            rw [hfk0] at hxg ⊢
            have hgK : g ∈ K := by
              by_contra hg_not
              exact hx₀.2 ((mem_singularSet_iff ρ K x₀).mpr
                ⟨(mem_fixedSubspaceSet_iff ρ K x₀).mp hx₀.1, g, hg_not, hxg.symm⟩)
            exact ⟨rfl, hgK, rfl⟩
          · exact absurd hxg (hf.2.2.1 ⟨k, Nat.lt_succ_self k⟩ (by omega) g)
        · exfalso; apply hwB₄; refine Set.mem_iUnion.mpr ⟨g, ?_⟩
          have heq : (1 - s) • fk.1 + s • w.1 = ρ g ((1 - (0 : ℝ)) • p₀.1 + (0 : ℝ) • p₀.1) := by
            simp only [sub_zero, one_smul, zero_smul, add_zero]
            have hxs : (1 - s) • fk.1 + s • w.1 = fk.1 + s • (w.1 - fk.1) := by module
            rw [hxs]; exact hxg
          have hmem := mem_affineSpan_of_segment_eq fk w p₀ p₀ g hs0 heq
          have hset : ({fk, π (ρ g p₀.1), π (ρ g p₀.1)} : Set W) = {fk, π (ρ g p₀.1)} := by
            ext z; simp
          rwa [hset] at hmem
    · intro j g hg; by_cases hj : j.1 < k
      · have hj_c : j.castSucc.1 < k + 1 := by simp; omega
        have hj_s : j.succ.1 < k + 1 := by simp; omega
        have h1 : Fin.snoc (α := fun _ ↦ W) f w j.castSucc = f (⟨j.1, hj⟩ : Fin k).castSucc :=
          hf'_lt j.castSucc hj_c
        have h2 : Fin.snoc (α := fun _ ↦ W) f w j.succ = f (⟨j.1, hj⟩ : Fin k).succ :=
          hf'_lt j.succ hj_s
        rw [h1, h2]; exact hf.2.2.2.2.2.2.1 ⟨j.1, hj⟩ g hg
      · have hj_val : j.1 = k := Nat.le_antisymm (Nat.lt_succ_iff.mp j.isLt) (not_lt.mp hj)
        have hj_eq : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hj_val
        subst hj_eq
        have h1 : Fin.snoc (α := fun _ ↦ W) f w (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).castSucc =
            fk := hf'_cast _
        have h2 : Fin.snoc (α := fun _ ↦ W) f w (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).succ =
            w := by
          have : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).succ =
              ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := Fin.ext (by simp)
          rw [this, hf'_last]
        rw [h1, h2, Set.disjoint_left]
        rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩ ⟨x, hx, hxy⟩
        rw [segment_eq_image'] at hx hy
        rcases hx with ⟨s, hs, rfl⟩; rcases hy with ⟨t, ht, rfl⟩
        apply hwB₅; refine Set.mem_iUnion₂.mpr ⟨g, hg, hw_C, s, hs, t, ht, ?_⟩
        have hxy' : ((fun θ ↦ fk + θ • (w - fk)) s).1 =
            ρ g ((fun θ ↦ fk + θ • (w - fk)) t).1 := hxy
        dsimp only at hxy'
        rw [show (1 - s) • fk.1 + s • w.1 = (fk + s • (w - fk)).1 by
          simp only [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_sub]; module,
          show (1 - t) • fk.1 + t • w.1 = (fk + t • (w - fk)).1 by
          simp only [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_sub]; module]
        exact hxy'
    · intro j r hr g x hx y hy hxy
      have hrk : r.1 < k := by omega
      have hr_c : r.castSucc.1 < k + 1 := by simp; omega
      have hr_s : r.succ.1 < k + 1 := by simp; omega
      have hr1 : Fin.snoc (α := fun _ ↦ W) f w r.castSucc = f (⟨r.1, hrk⟩ : Fin k).castSucc :=
        hf'_lt r.castSucc hr_c
      have hr2 : Fin.snoc (α := fun _ ↦ W) f w r.succ = f (⟨r.1, hrk⟩ : Fin k).succ :=
        hf'_lt r.succ hr_s
      rw [hr1, hr2] at hy
      by_cases hj : j.1 < k
      · have hj_c : j.castSucc.1 < k + 1 := by simp; omega
        have hj_s : j.succ.1 < k + 1 := by simp; omega
        have hj1 : Fin.snoc (α := fun _ ↦ W) f w j.castSucc = f (⟨j.1, hj⟩ : Fin k).castSucc :=
          hf'_lt j.castSucc hj_c
        have hj2 : Fin.snoc (α := fun _ ↦ W) f w j.succ = f (⟨j.1, hj⟩ : Fin k).succ :=
          hf'_lt j.succ hj_s
        rw [hj1, hj2] at hx
        obtain ⟨heq1, heq2, heq3, heq4⟩ :=
          hf.2.2.2.2.2.2.2 ⟨j.1, hj⟩ ⟨r.1, hrk⟩ hr g x hx y hy hxy
        exact ⟨heq1, heq2, hj1 ▸ heq3, hj1 ▸ heq4⟩
      · have hj_val : j.1 = k := Nat.le_antisymm (Nat.lt_succ_iff.mp j.isLt) (not_lt.mp hj)
        have hj_eq : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hj_val
        subst hj_eq
        have hj1 : Fin.snoc (α := fun _ ↦ W) f w (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).castSucc =
            fk := hf'_cast _
        have hj2 : Fin.snoc (α := fun _ ↦ W) f w (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).succ =
            w := by
          have : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).succ =
              ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := Fin.ext (by simp)
          rw [this, hf'_last]
        rw [hj1, hj2] at hx
        rw [segment_eq_image'] at hx
        rcases hx with ⟨s, hs, rfl⟩
        by_cases hs0 : s = 0
        · subst hs0; simp only [zero_smul, add_zero] at hxy ⊢
          by_cases hr_lt : r.1 + 1 < k
          · exfalso
            exact hf.2.2.2.1 ⟨k, Nat.lt_succ_self k⟩ ⟨r.1, hrk⟩ hr_lt g ⟨_, ⟨y, hy, rfl⟩, hxy.symm⟩
          · have hr_eq : r.1 + 1 = k := by omega
            have hfk_mem : fk ∈ segment ℝ (f (⟨r.1, hrk⟩ : Fin k).castSucc)
                (f (⟨r.1, hrk⟩ : Fin k).succ) := by
              have : (⟨r.1, hrk⟩ : Fin k).succ = ⟨k, Nat.lt_succ_self k⟩ :=
                Fin.ext (by simp [hr_eq])
              rw [this]; exact right_mem_segment ℝ _ _
            have hgK : g ∈ K := by
              by_contra hg_not
              exact Set.disjoint_left.mp (hf.2.2.2.2.2.2.1 ⟨r.1, hrk⟩ g hg_not)
                ⟨y.1, ⟨y, hy, rfl⟩, hxy.symm⟩ ⟨fk, hfk_mem, rfl⟩
            have hy_eq : y = fk := Subtype.ext (by
              have hfix : ρ g y.1 = y.1 := (mem_fixedSubspace_iff ρ K y.1).mp y.2 g hgK
              rw [hxy, hfix])
            exact ⟨hr_eq, hgK, hj1.symm, hy_eq.trans hj1.symm⟩
        · exfalso; rw [segment_eq_image'] at hy
          rcases hy with ⟨t, _, rfl⟩
          apply hwB₃; refine Set.mem_iUnion.mpr ⟨⟨r.1, hrk⟩, Set.mem_iUnion.mpr ⟨g, ?_⟩⟩
          have hx1 : (1 - s) • fk.1 + s • w.1 = fk.1 + s • (w.1 - fk.1) := by module
          have hy1 : (1 - t) • (f (⟨r.1, hrk⟩ : Fin k).castSucc).1 +
              t • (f (⟨r.1, hrk⟩ : Fin k).succ).1 =
              (f (⟨r.1, hrk⟩ : Fin k).castSucc).1 +
                t • ((f (⟨r.1, hrk⟩ : Fin k).succ).1 - (f (⟨r.1, hrk⟩ : Fin k).castSucc).1) := by
            module
          have heq : (1 - s) • fk.1 + s • w.1 =
              ρ g ((1 - t) • (f (⟨r.1, hrk⟩ : Fin k).castSucc).1 +
                t • (f (⟨r.1, hrk⟩ : Fin k).succ).1) := by
            rw [hx1, hy1]; exact hxy
          exact mem_affineSpan_of_segment_eq fk w _ _ g hs0 heq
  have hrec : ∀ k : ℕ, (hk : k ≤ N - 2) → ∃ f : Fin (k + 1) → W, GoodPrefix k (by omega) f := by
    intro k; induction k with
    | zero =>
      intro _; refine ⟨fun _ ↦ p₀, rfl, fun j ↦ ?_, fun _ h _ ↦ absurd h (by omega),
        fun _ r ↦ Fin.elim0 r, fun _ h ↦ absurd h (by omega), fun r ↦ Fin.elim0 r,
        fun r ↦ Fin.elim0 r, fun r ↦ Fin.elim0 r⟩
      have hj0 : j.1 = 0 := by omega
      have hq_0 : q ⟨j.1, by omega⟩ = p₀ := by rw [← hq0]; exact congrArg q (Fin.ext hj0)
      rw [hq_0]; exact Metric.mem_ball_self hε_pos
    | succ k ih =>
      intro hk''; obtain ⟨f, hf⟩ := ih (Nat.le_of_succ_le hk'')
      have hk' : k + 1 ≤ N - 1 := Nat.le_trans hk'' (Nat.sub_le_sub_left (by omega) N)
      obtain ⟨w, _, _, hf'⟩ := hpick (k := k) hk' f hf ∅ MeasureTheory.measure_empty
      exact ⟨Fin.snoc (α := fun _ ↦ W) f w, hf'⟩
  obtain ⟨f_pre, hf_pre⟩ := hrec (N - 2) le_rfl
  let fN2 : W := f_pre ⟨N - 2, Nat.lt_succ_self (N - 2)⟩
  have hfN2_C : fN2 ∈ C_W := hprefix_C (by omega) f_pre hf_pre _
  let B₆ : Set W := ⋃ r : Fin (N - 2), ⋃ g : Γ, (affineSpan ℝ
    ({p₁, π (ρ g (f_pre r.castSucc).1), π (ρ g (f_pre r.succ).1)} : Set W) : Set W)
  let B₇ : Set W := (affineSpan ℝ ({fN2, p₁} : Set W) : Set W)
  let B₈ : Set W := ⋃ g ∈ ({g : Γ | g ∉ K} : Set Γ), {w ∈ C_W |
    ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1,
      (1 - s) • p₁.1 + s • w.1 = ρ g ((1 - t) • fN2.1 + t • w.1)}
  let B₉ : Set W := ⋃ g ∈ ({g : Γ | g ∉ K} : Set Γ), {w ∈ C_W |
    ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1,
      (1 - s) • p₁.1 + s • w.1 = ρ g ((1 - t) • p₁.1 + t • w.1)}
  let B_last : Set W := B₆ ∪ B₇ ∪ B₈ ∪ B₉
  have hνB₆ : ν B₆ = 0 := MeasureTheory.measure_iUnion_null fun r ↦
    MeasureTheory.measure_iUnion_null fun g ↦ by
      simpa using addHaar_affineSpan_finset_eq_zero ν hd3
        {p₁, π (ρ g (f_pre r.castSucc).1), π (ρ g (f_pre r.succ).1)}
        ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two))
  have hνB₇ : ν B₇ = 0 := by
    simpa using addHaar_affineSpan_finset_eq_zero ν hd3 {fN2, p₁}
      (Finset.card_le_two.trans (by omega))
  have hp₁_ne_fN2 : ∀ g : Γ, p₁.1 ≠ ρ g fN2.1 := fun g heq ↦ by
    have h1 : fN2.1 = ρ (g⁻¹ * h₀) p₀.1 := by
      have h2 := congrArg (ρ g⁻¹) heq
      rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self, hp₁_eq,
        ← mul_apply_eq_comp, ← map_mul] at h2
      exact h2.symm
    exact hf_pre.2.2.1 ⟨N - 2, Nat.lt_succ_self (N - 2)⟩ (by simp; omega) (g⁻¹ * h₀) h1
  have hνB₈ : ν B₈ = 0 := MeasureTheory.measure_iUnion_null fun g ↦
    MeasureTheory.measure_iUnion_null fun hg ↦
      addHaar_badSet_eq_zero hisom hd3 hx₀ ν p₁ fN2 hp₁_C hfN2_C hg (hp₁_ne_fN2 g)
  have hνB₉ : ν B₉ = 0 := MeasureTheory.measure_iUnion_null fun g ↦
    MeasureTheory.measure_iUnion_null fun hg ↦
      addHaar_badSet_eq_zero hisom hd3 hx₀ ν p₁ p₁ hp₁_C hp₁_C hg (hnot_sing_C p₁ hp₁_C g hg)
  have hνB_last : ν B_last = 0 :=
    MeasureTheory.measure_union_null (MeasureTheory.measure_union_null
      (MeasureTheory.measure_union_null hνB₆ hνB₇) hνB₈) hνB₉
  obtain ⟨w, hw_ball, hw_not, hf_mid⟩ :=
    hpick (k := N - 2) (by omega) f_pre hf_pre B_last hνB_last
  have hw_C : w ∈ C_W := hε_ball _ hw_ball
  have hwB₆ : w ∉ B₆ := fun h ↦ hw_not (Or.inl (Or.inl (Or.inl h)))
  have hwB₇ : w ∉ B₇ := fun h ↦ hw_not (Or.inl (Or.inl (Or.inr h)))
  have hwB₈ : w ∉ B₈ := fun h ↦ hw_not (Or.inl (Or.inr h))
  have hwB₉ : w ∉ B₉ := fun h ↦ hw_not (Or.inr h)
  let f_mid : Fin (N - 2 + 1 + 1) → W := Fin.snoc (α := fun _ ↦ W) f_pre w
  have hf_mid_eq : ∀ (j : Fin (N - 2 + 1 + 1)) (hj : j.1 < N - 1),
      f_mid j = f_pre ⟨j.1, by omega⟩ := fun j hj ↦ by
    have hjeq : j = (⟨j.1, by omega⟩ : Fin (N - 2 + 1)).castSucc := rfl
    conv_lhs => rw [hjeq]
    exact Fin.snoc_castSucc (α := fun _ ↦ W) w f_pre ⟨j.1, by omega⟩
  have hf_mid_last : f_mid ⟨N - 1, by omega⟩ = w := by
    have hjeq : (⟨N - 1, by omega⟩ : Fin (N - 2 + 1 + 1)) = Fin.last (N - 2 + 1) :=
      Fin.ext (by simp; omega)
    conv_lhs => rw [hjeq]
    exact Fin.snoc_last (α := fun _ ↦ W) w f_pre
  let fN : Fin N → W := fun j ↦ f_mid ⟨j.1, by omega⟩
  let q' : Fin (N + 1) → W := Fin.snoc (α := fun _ ↦ W) fN p₁
  have hq'_lt : ∀ (j : Fin (N + 1)) (hj : j.1 < N), q' j = fN ⟨j.1, hj⟩ := fun j hj ↦ by
    have hjeq : j = (⟨j.1, hj⟩ : Fin N).castSucc := rfl
    conv_lhs => rw [hjeq]
    exact Fin.snoc_castSucc (α := fun _ ↦ W) p₁ fN ⟨j.1, hj⟩
  have hq'_last : q' ⟨N, Nat.lt_succ_self N⟩ = p₁ :=
    Fin.snoc_last (α := fun _ ↦ W) p₁ fN
  have hq'_cast : ∀ r : Fin N, q' r.castSucc = f_mid ⟨r.1, by omega⟩ := fun r ↦
    Fin.snoc_castSucc (α := fun _ ↦ W) p₁ fN r
  have hπ_self : ∀ u : W, π u.1 = u := fun u ↦
    Subtype.ext ((W.coe_orthogonalProjectionOnto_apply u.1).symm ▸
      W.starProjection_eq_self_iff.mpr u.2)
  refine ⟨N, hN3, q', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h0 : (0 : Fin (N + 1)) = (⟨0, by omega⟩ : Fin N).castSucc := rfl
    rw [h0, hq'_cast]; exact hf_mid.1
  · rw [hq'_last, hp₁_eq]
  · intro i heq
    by_cases hi0 : i.1 = 0
    · have h1 : q' i.castSucc = p₀ := by
        have : i.castSucc = (0 : Fin (N + 1)) := Fin.ext (by simp [hi0])
        rw [this, show (0 : Fin (N + 1)) = (⟨0, by omega⟩ : Fin N).castSucc from rfl,
          hq'_cast]; exact hf_mid.1
      have h2 : q' i.succ = f_mid ⟨1, by omega⟩ := by
        have hlt : i.succ.1 < N := by simp [hi0]; omega
        rw [hq'_lt i.succ hlt]; exact congrArg f_mid (Fin.ext (by simp [hi0]))
      rw [h1, h2] at heq
      exact hf_mid.2.2.1 ⟨1, by omega⟩ (by simp) 1 (by
        have h := congrArg Subtype.val heq.symm; simpa using h)
    · by_cases hi : i.1 < N - 1
      · have h1 : q' i.castSucc = f_mid ⟨i.1, by omega⟩ := hq'_cast i
        have h2 : q' i.succ = f_mid ⟨i.1 + 1, by omega⟩ := by
          have hlt : i.succ.1 < N := by simp; omega
          rw [hq'_lt i.succ hlt]; exact congrArg f_mid (Fin.ext (by simp))
        rw [h1, h2] at heq
        have hnc := hf_mid.2.2.2.2.1 ⟨i.1 + 1, by omega⟩ (by simp; omega)
        change f_mid ⟨i.1 + 1, by omega⟩ ∉ affineSpan ℝ
          ({f_mid ⟨(i.1 + 1) - 2, by omega⟩, f_mid ⟨(i.1 + 1) - 1, by omega⟩} : Set W) at hnc
        have hfb : f_mid ⟨(i.1 + 1) - 1, by omega⟩ = f_mid ⟨i.1, by omega⟩ :=
          congrArg f_mid (Fin.ext (by simp))
        apply hnc; rw [← heq, hfb]; exact subset_affineSpan ℝ _ (by simp)
      · have hi_eq : i.1 = N - 1 := by omega
        have h1 : q' i.castSucc = w := by
          rw [hq'_cast i]
          have : (⟨i.1, by omega⟩ : Fin (N - 2 + 1 + 1)) = ⟨N - 1, by omega⟩ :=
            Fin.ext (by simp [hi_eq])
          rw [this, hf_mid_last]
        have h2 : q' i.succ = p₁ := by
          have : i.succ = ⟨N, Nat.lt_succ_self N⟩ := Fin.ext (by simp [hi_eq]; omega)
          rw [this, hq'_last]
        rw [h1, h2] at heq; apply hwB₇; rw [heq]; exact subset_affineSpan ℝ _ (by simp)
  · intro i; by_cases hi : i.1 < N - 1
    · have hi' : i.1 < N - 2 + 1 := by omega
      have h1 : q' i.castSucc = f_mid (⟨i.1, hi'⟩ : Fin (N - 2 + 1)).castSucc := hq'_cast i
      have h2 : q' i.succ = f_mid (⟨i.1, hi'⟩ : Fin (N - 2 + 1)).succ := by
        have hlt : i.succ.1 < N := by simp; omega
        rw [hq'_lt i.succ hlt]; exact congrArg f_mid (Fin.ext (by simp))
      rw [h1, h2]
      exact hprefix_segC (by omega) f_mid hf_mid ⟨i.1, hi'⟩
    · have hi_eq : i.1 = N - 1 := by omega
      have h1 : q' i.castSucc = w := by
        rw [hq'_cast i]
        have : (⟨i.1, by omega⟩ : Fin (N - 2 + 1 + 1)) = ⟨N - 1, by omega⟩ :=
          Fin.ext (by simp [hi_eq])
        rw [this, hf_mid_last]
      have h2 : q' i.succ = p₁ := by
        have : i.succ = ⟨N, Nat.lt_succ_self N⟩ := Fin.ext (by simp [hi_eq]; omega)
        rw [this, hq'_last]
      rw [h1, h2]
      refine hε_seg ⟨N - 1, by omega⟩ w ?_ p₁ ?_
      · have hqeq : q (⟨N - 1, by omega⟩ : Fin N).castSucc = q ⟨N - 2 + 1, by omega⟩ :=
          congrArg q (Fin.ext (by simp; omega))
        rw [hqeq]; exact hw_ball
      · have : q (⟨N - 1, by omega⟩ : Fin N).succ = p₁ := by
          rw [← hqN]; exact congrArg q (Fin.ext (by simp; omega))
        rw [this]; exact Metric.mem_ball_self hε_pos
  · intro i; by_cases hi : i.1 + 2 < N
    · have h0lt : (⟨i.1, by omega⟩ : Fin (N + 1)).1 < N := by simp; omega
      have h1lt : (⟨i.1 + 1, by omega⟩ : Fin (N + 1)).1 < N := by simp; omega
      have h2lt : (⟨i.1 + 2, by omega⟩ : Fin (N + 1)).1 < N := by simp; omega
      have h1 : q' ⟨i.1, by omega⟩ = f_mid ⟨i.1, by omega⟩ := hq'_lt _ h0lt
      have h2 : q' ⟨i.1 + 1, by omega⟩ = f_mid ⟨i.1 + 1, by omega⟩ := hq'_lt _ h1lt
      have h3 : q' ⟨i.1 + 2, by omega⟩ = f_mid ⟨i.1 + 2, by omega⟩ := hq'_lt _ h2lt
      rw [h1, h2, h3]
      have hnc := hf_mid.2.2.2.2.1 ⟨i.1 + 2, by omega⟩ (by simp)
      change f_mid ⟨i.1 + 2, by omega⟩ ∉ affineSpan ℝ
        ({f_mid ⟨(i.1 + 2) - 2, by omega⟩, f_mid ⟨(i.1 + 2) - 1, by omega⟩} : Set W) at hnc
      have hfa : f_mid ⟨(i.1 + 2) - 2, by omega⟩ = f_mid ⟨i.1, by omega⟩ :=
        congrArg f_mid (Fin.ext (by simp))
      have hfb : f_mid ⟨(i.1 + 2) - 1, by omega⟩ = f_mid ⟨i.1 + 1, by omega⟩ :=
        congrArg f_mid (Fin.ext (by simp))
      rwa [hfa, hfb] at hnc
    · have hi_eq : i.1 = N - 2 := by omega
      have h0lt : (⟨i.1, by omega⟩ : Fin (N + 1)).1 < N := by simp; omega
      have h1lt : (⟨i.1 + 1, by omega⟩ : Fin (N + 1)).1 < N := by simp; omega
      have h1 : q' ⟨i.1, by omega⟩ = fN2 := by
        rw [hq'_lt _ h0lt]; dsimp [fN]
        have hlt_sub : (⟨i.1, by omega⟩ : Fin N).1 < N - 1 := by simp [hi_eq]; omega
        rw [hf_mid_eq _ hlt_sub]; exact congrArg f_pre (Fin.ext (by simp [hi_eq]))
      have h2 : q' ⟨i.1 + 1, by omega⟩ = w := by
        rw [hq'_lt _ h1lt]; dsimp [fN]
        have : (⟨i.1 + 1, by omega⟩ : Fin (N - 2 + 1 + 1)) = ⟨N - 1, by omega⟩ :=
          Fin.ext (by simp [hi_eq]; omega)
        rw [this, hf_mid_last]
      have h3 : q' ⟨i.1 + 2, by omega⟩ = p₁ := by
        have : (⟨i.1 + 2, by omega⟩ : Fin (N + 1)) = ⟨N, Nat.lt_succ_self N⟩ :=
          Fin.ext (by simp [hi_eq]; omega)
        rw [this, hq'_last]
      rw [h1, h2, h3]; intro hp₁_span; apply hwB₇
      have hne : fN2 ≠ p₁ := fun heq ↦ hp₁_ne_fN2 1 (by simp [heq])
      have hdir : p₁ -ᵥ fN2 ∈ Submodule.span ℝ ((fun q ↦ q -ᵥ fN2) '' ({fN2, w} : Set W)) := by
        rw [← vectorSpan_eq_span_vsub_set_right ℝ (Set.mem_insert fN2 {w}), ← direction_affineSpan]
        exact AffineSubspace.vsub_mem_direction hp₁_span (subset_affineSpan ℝ _ (by simp))
      have hsub : (fun q ↦ q -ᵥ fN2) '' ({fN2, w} : Set W) ⊆ ({0, w -ᵥ fN2} : Set W) := by
        rintro _ ⟨z, hz, rfl⟩; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
        rcases hz with rfl | rfl <;> [exact Or.inl (vsub_self _); exact Or.inr rfl]
      have hspan := Submodule.span_mono hsub hdir
      rw [Submodule.span_insert_zero, Submodule.mem_span_singleton] at hspan
      obtain ⟨c, hc⟩ := hspan
      have hc0 : c ≠ 0 := fun hc0 ↦ hne (by
        rw [hc0, zero_smul, vsub_eq_sub] at hc; exact (sub_eq_zero.mp hc.symm).symm)
      have hw_mem : w -ᵥ fN2 ∈ (affineSpan ℝ ({fN2, p₁} : Set W)).direction := by
        rw [direction_affineSpan, vectorSpan_eq_span_vsub_set_right ℝ (Set.mem_insert fN2 {p₁})]
        have h1 : w -ᵥ fN2 = c⁻¹ • (p₁ -ᵥ fN2) := by
          rw [← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
        rw [h1]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨p₁, by simp, rfl⟩)
      change w ∈ (affineSpan ℝ ({fN2, p₁} : Set W) : Set W)
      have hp_mem : fN2 ∈ affineSpan ℝ ({fN2, p₁} : Set W) :=
        subset_affineSpan ℝ ({fN2, p₁} : Set W) (Set.mem_insert _ _)
      simpa [vsub_vadd] using AffineSubspace.vadd_mem_of_mem_direction hw_mem hp_mem
  · have hN1_lt : (⟨N - 1, by omega⟩ : Fin (N + 1)).1 < N := by simp; omega
    have h1lt : (⟨1, by omega⟩ : Fin (N + 1)).1 < N := by simp; omega
    have h1 : q' ⟨N - 1, by omega⟩ = w := by
      rw [hq'_lt _ hN1_lt]; dsimp [fN]
      have : (⟨N - 1, by omega⟩ : Fin (N - 2 + 1 + 1)) = ⟨N - 1, by omega⟩ := rfl
      rw [this, hf_mid_last]
    have h2 : q' ⟨N, Nat.lt_succ_self N⟩ = p₁ := hq'_last
    have h3 : q' ⟨1, by omega⟩ = f_pre (⟨0, by omega⟩ : Fin (N - 2)).succ := by
      rw [hq'_lt _ h1lt]; dsimp [fN]
      rw [hf_mid_eq _ (by simp; omega)]; exact congrArg f_pre (Fin.ext (by simp))
    rw [h1, h2, h3]; intro hw_mem; apply hwB₆
    refine Set.mem_iUnion.mpr ⟨⟨0, by omega⟩, Set.mem_iUnion.mpr ⟨h₀, ?_⟩⟩
    have hset : insert p₁ (Set.singleton (π (ρ h₀ (f_pre (⟨0, by omega⟩ : Fin (N - 2)).succ).1))) ⊆
        {p₁, π (ρ h₀ (f_pre (⟨0, by omega⟩ : Fin (N - 2)).castSucc).1),
          π (ρ h₀ (f_pre (⟨0, by omega⟩ : Fin (N - 2)).succ).1)} := by
      intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
      rcases hz with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr (Or.inr rfl)]
    exact affineSpan_mono ℝ hset hw_mem
  · have hlast_seg : ∀ (i r : Fin N), i.1 = N - 1 → r.1 < N - 1 → ∀ (g : Γ),
        ∀ x ∈ segment ℝ (q' i.castSucc) (q' i.succ),
        ∀ y ∈ segment ℝ (q' r.castSucc) (q' r.succ),
        x.1 = ρ g y.1 →
          (i.1 = r.1 + 1 ∧ g ∈ K ∧ x = q' i.castSucc ∧ y = q' i.castSucc) ∨
          (i.1 = N - 1 ∧ r.1 = 0 ∧ h₀⁻¹ * g ∈ K ∧
            x = q' ⟨N, Nat.lt_succ_self N⟩ ∧ y = q' 0) := by
      intro i r hi hr g x hx y hy hxy
      have hi1 : q' i.castSucc = w := by
        rw [hq'_cast i]
        have : (⟨i.1, by omega⟩ : Fin (N - 2 + 1 + 1)) = ⟨N - 1, by omega⟩ :=
          Fin.ext (by simp [hi])
        rw [this, hf_mid_last]
      have hi2 : q' i.succ = p₁ := by
        have : i.succ = ⟨N, Nat.lt_succ_self N⟩ := Fin.ext (by simp [hi]; omega)
        rw [this, hq'_last]
      rw [hi1, hi2, segment_symm] at hx
      rw [segment_eq_image'] at hx
      rcases hx with ⟨s, hs, rfl⟩
      by_cases hs0 : s = 0
      · subst hs0; simp only [zero_smul, add_zero] at hxy ⊢
        have hr' : r.1 < N - 2 + 1 := by omega
        have hr1 : q' r.castSucc = f_mid (⟨r.1, hr'⟩ : Fin (N - 2 + 1)).castSucc := hq'_cast r
        have hr2 : q' r.succ = f_mid (⟨r.1, hr'⟩ : Fin (N - 2 + 1)).succ := by
          have hr_succ : r.succ.1 < N := by simp; omega
          rw [hq'_lt r.succ hr_succ]; exact congrArg f_mid (Fin.ext (by simp))
        rw [hr1, hr2] at hy
        have hy_p0 : y.1 = ρ (g⁻¹ * h₀) p₀.1 := by
          have h2 := congrArg (ρ g⁻¹) hxy
          rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self, hp₁_eq,
            ← mul_apply_eq_comp, ← map_mul] at h2
          exact h2.symm
        obtain ⟨hr0, hgK, hyp0⟩ := hf_mid.2.2.2.2.2.1 ⟨r.1, hr'⟩ y hy (g⁻¹ * h₀) hy_p0
        have hgK' : h₀⁻¹ * g ∈ K := by
          have := K.inv_mem hgK
          simpa [mul_inv_rev] using this
        have hq0' : q' 0 = p₀ := by
          have h0 : (0 : Fin (N + 1)) = (⟨0, by omega⟩ : Fin N).castSucc := rfl
          rw [h0, hq'_cast]; exact hf_mid.1
        exact Or.inr ⟨hi, hr0, hgK', hq'_last.symm, hyp0.trans hq0'.symm⟩
      · by_cases hr2 : r.1 < N - 2
        · exfalso
          have hr_succ : r.succ.1 < N := by simp; omega
          have hr_a : q' r.castSucc = f_pre (⟨r.1, hr2⟩ : Fin (N - 2)).castSucc := by
            rw [hq'_cast r]; exact hf_mid_eq _ (by simp; omega)
          have hr_b : q' r.succ = f_pre (⟨r.1, hr2⟩ : Fin (N - 2)).succ := by
            rw [hq'_lt r.succ hr_succ]; dsimp [fN]; exact hf_mid_eq _ (by simp; omega)
          rw [hr_a, hr_b, segment_eq_image'] at hy
          rcases hy with ⟨t, _, rfl⟩
          apply hwB₆; refine Set.mem_iUnion.mpr ⟨⟨r.1, hr2⟩, Set.mem_iUnion.mpr ⟨g, ?_⟩⟩
          have hx1 : (1 - s) • p₁.1 + s • w.1 = p₁.1 + s • (w.1 - p₁.1) := by module
          have hy1 : (1 - t) • (f_pre (⟨r.1, hr2⟩ : Fin (N - 2)).castSucc).1 +
              t • (f_pre (⟨r.1, hr2⟩ : Fin (N - 2)).succ).1 =
              (f_pre (⟨r.1, hr2⟩ : Fin (N - 2)).castSucc).1 +
                t • ((f_pre (⟨r.1, hr2⟩ : Fin (N - 2)).succ).1 -
                  (f_pre (⟨r.1, hr2⟩ : Fin (N - 2)).castSucc).1) := by module
          have heq : (1 - s) • p₁.1 + s • w.1 =
              ρ g ((1 - t) • (f_pre (⟨r.1, hr2⟩ : Fin (N - 2)).castSucc).1 +
                t • (f_pre (⟨r.1, hr2⟩ : Fin (N - 2)).succ).1) := by
            rw [hx1, hy1]; exact hxy
          exact mem_affineSpan_of_segment_eq p₁ w _ _ g hs0 heq
        · have hr_eq : r.1 = N - 2 := by omega
          have hr_succ : r.succ.1 < N := by simp; omega
          have hr_a : q' r.castSucc = fN2 := by
            rw [hq'_cast r]
            rw [hf_mid_eq _ (by simp; omega)]
            exact congrArg f_pre (Fin.ext (by simp [hr_eq]))
          have hr_b : q' r.succ = w := by
            rw [hq'_lt r.succ hr_succ]; dsimp [fN]
            have hr_succ_eq : (⟨r.succ.1, by omega⟩ : Fin (N - 2 + 1 + 1)) =
                ⟨N - 1, by omega⟩ := Fin.ext (by simp [hr_eq]; omega)
            change f_mid ⟨r.succ.1, by omega⟩ = w
            rw [hr_succ_eq, hf_mid_last]
          rw [hr_a, hr_b, segment_eq_image'] at hy
          rcases hy with ⟨t, ht, rfl⟩
          by_cases hgK : g ∈ K
          · have hfix : ρ g ((fN2 + t • (w - fN2)).1) = (fN2 + t • (w - fN2)).1 :=
              (mem_fixedSubspace_iff ρ K _).mp (fN2 + t • (w - fN2)).2 g hgK
            rw [hfix] at hxy
            have hW : p₁ + s • (w - p₁) = fN2 + t • (w - fN2) := Subtype.ext hxy
            by_cases hst : s = t
            · subst hst
              have h1s : (1 - s) • (p₁ - fN2) = 0 := by
                have h0 : (p₁ + s • (w - p₁)) - (fN2 + s • (w - fN2)) = (1 - s) • (p₁ - fN2) := by
                  module
                rw [hW, sub_self] at h0; exact h0.symm
              have hne : p₁ - fN2 ≠ 0 := sub_ne_zero.mpr fun heq ↦ hp₁_ne_fN2 1 (by simp [heq])
              have hs1 : s = 1 := by
                have := (smul_eq_zero.mp h1s).resolve_right hne; linarith
              subst hs1
              exact Or.inl ⟨by omega, hgK, by simpa using hi1.symm, by simpa using hi1.symm⟩
            · exfalso; apply hwB₇
              have hdir : w -ᵥ fN2 ∈ (affineSpan ℝ ({fN2, p₁} : Set W)).direction := by
                rw [direction_affineSpan,
                  vectorSpan_eq_span_vsub_set_right ℝ (Set.mem_insert fN2 {p₁})]
                have hst0 : s - t ≠ 0 := sub_ne_zero.mpr hst
                have h0 : (s - t) • (w - fN2) = (1 - s) • (fN2 - p₁) := by
                  have hsub : (p₁ + s • (w - p₁)) - (fN2 + t • (w - fN2)) =
                      (s - t) • (w - fN2) - (1 - s) • (fN2 - p₁) := by module
                  rw [hW, sub_self] at hsub; exact sub_eq_zero.mp hsub.symm
                have h1 : w -ᵥ fN2 = ((s - t)⁻¹ * (1 - s)) • (fN2 -ᵥ p₁) := by
                  have h2 := congrArg ((s - t)⁻¹ • ·) h0
                  simp only [smul_smul, inv_mul_cancel₀ hst0, one_smul] at h2
                  simpa [vsub_eq_sub] using h2
                rw [h1]
                have hmem_span :
                    fN2 -ᵥ p₁ ∈ Submodule.span ℝ ((fun q ↦ q -ᵥ fN2) '' {fN2, p₁}) := by
                  have hneg : fN2 -ᵥ p₁ = -(p₁ -ᵥ fN2) := by simp [vsub_eq_sub]
                  rw [hneg]
                  exact Submodule.neg_mem _ (Submodule.subset_span ⟨p₁, by simp, rfl⟩)
                exact Submodule.smul_mem _ _ hmem_span
              change w ∈ (affineSpan ℝ ({fN2, p₁} : Set W) : Set W)
              have hp_mem : fN2 ∈ affineSpan ℝ ({fN2, p₁} : Set W) :=
                subset_affineSpan ℝ ({fN2, p₁} : Set W) (Set.mem_insert _ _)
              simpa [vsub_vadd] using AffineSubspace.vadd_mem_of_mem_direction hdir hp_mem
          · exfalso; apply hwB₈
            refine Set.mem_iUnion₂.mpr ⟨g, hgK, hw_C, s, hs, t, ht, ?_⟩
            have hx1 : (1 - s) • p₁.1 + s • w.1 = p₁.1 + s • (w.1 - p₁.1) := by module
            have hy1 : (1 - t) • fN2.1 + t • w.1 = fN2.1 + t • (w.1 - fN2.1) := by module
            rw [hx1, hy1]; exact hxy
    intro i r g x hx y hy hxy
    by_cases hi : i.1 < N - 1 <;> by_cases hr : r.1 < N - 1
    · have hi' : i.1 < N - 2 + 1 := by omega
      have hr' : r.1 < N - 2 + 1 := by omega
      have hisucc : i.succ.1 < N := by simp; omega
      have hrsucc : r.succ.1 < N := by simp; omega
      have hi1 : q' i.castSucc = f_mid (⟨i.1, hi'⟩ : Fin (N - 2 + 1)).castSucc := hq'_cast i
      have hi2 : q' i.succ = f_mid (⟨i.1, hi'⟩ : Fin (N - 2 + 1)).succ := by
        rw [hq'_lt i.succ hisucc]; exact congrArg f_mid (Fin.ext (by simp))
      have hr1 : q' r.castSucc = f_mid (⟨r.1, hr'⟩ : Fin (N - 2 + 1)).castSucc := hq'_cast r
      have hr2 : q' r.succ = f_mid (⟨r.1, hr'⟩ : Fin (N - 2 + 1)).succ := by
        rw [hq'_lt r.succ hrsucc]; exact congrArg f_mid (Fin.ext (by simp))
      rw [hi1, hi2] at hx; rw [hr1, hr2] at hy
      rcases lt_trichotomy i.1 r.1 with hir | hir | hir
      · have hyx : y.1 = ρ g⁻¹ x.1 := by
          have h1 := congrArg (ρ g⁻¹) hxy
          rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self] at h1
          exact h1.symm
        obtain ⟨hri, hgK, hy1, hx1⟩ :=
          hf_mid.2.2.2.2.2.2.2 ⟨r.1, hr'⟩ ⟨i.1, hi'⟩ hir g⁻¹ y hy x hx hyx
        exact Or.inr (Or.inr (Or.inl ⟨hri.symm, K.inv_mem_iff.mp hgK,
          hx1.trans hr1.symm, hy1.trans hr1.symm⟩))
      · have hir_fin : i = r := Fin.ext hir
        subst hir_fin
        by_cases hgK : g ∈ K
        · have hfix : ρ g y.1 = y.1 := (mem_fixedSubspace_iff ρ K y.1).mp y.2 g hgK
          exact Or.inl ⟨rfl, hgK, Subtype.ext (hxy.trans hfix)⟩
        · exfalso
          exact Set.disjoint_left.mp (hf_mid.2.2.2.2.2.2.1 ⟨i.1, hi'⟩ g hgK)
            ⟨y.1, ⟨y, hy, rfl⟩, hxy.symm⟩ ⟨x, hx, rfl⟩
      · obtain ⟨hri, hgK, hx1, hy1⟩ :=
          hf_mid.2.2.2.2.2.2.2 ⟨i.1, hi'⟩ ⟨r.1, hr'⟩ hir g x hx y hy hxy
        exact Or.inr (Or.inl ⟨hri.symm, hgK, hx1.trans hi1.symm, hy1.trans hi1.symm⟩)
    · have hyx : y.1 = ρ g⁻¹ x.1 := by
        have h1 := congrArg (ρ g⁻¹) hxy
        rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self] at h1
        exact h1.symm
      rcases hlast_seg r i (by omega) hi g⁻¹ y hy x hx hyx with
        ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩
      · exact Or.inr (Or.inr (Or.inl ⟨h1, K.inv_mem_iff.mp h2, h4, h3⟩))
      · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨h2, h1, ?_, h5, h4⟩)))
        have := K.inv_mem h3
        simpa [mul_inv_rev] using this
    · rcases hlast_seg i r (by omega) hr g x hx y hy hxy with
        ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩
      · exact Or.inr (Or.inl ⟨h1, h2, h3, h4⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, h4, h5⟩)))
    · have hi_eq : i.1 = N - 1 := by omega
      have hr_eq : r.1 = N - 1 := by omega
      have hir_fin : i = r := Fin.ext (hi_eq.trans hr_eq.symm)
      subst hir_fin
      by_cases hgK : g ∈ K
      · have hfix : ρ g y.1 = y.1 := (mem_fixedSubspace_iff ρ K y.1).mp y.2 g hgK
        exact Or.inl ⟨rfl, hgK, Subtype.ext (hxy.trans hfix)⟩
      · exfalso
        have hi1 : q' i.castSucc = w := by
          rw [hq'_cast i]
          have : (⟨i.1, by omega⟩ : Fin (N - 2 + 1 + 1)) = ⟨N - 1, by omega⟩ :=
            Fin.ext (by simp [hi_eq])
          rw [this, hf_mid_last]
        have hi2 : q' i.succ = p₁ := by
          have : i.succ = ⟨N, Nat.lt_succ_self N⟩ := Fin.ext (by simp [hi_eq]; omega)
          rw [this, hq'_last]
        rw [hi1, hi2, segment_symm] at hx hy
        rw [segment_eq_image'] at hx hy
        rcases hx with ⟨s, hs, rfl⟩; rcases hy with ⟨t, ht, rfl⟩
        apply hwB₉; refine Set.mem_iUnion₂.mpr ⟨g, hgK, hw_C, s, hs, t, ht, ?_⟩
        have hx1 : (1 - s) • p₁.1 + s • w.1 = p₁.1 + s • (w.1 - p₁.1) := by module
        have hy1 : (1 - t) • p₁.1 + t • w.1 = p₁.1 + t • (w.1 - p₁.1) := by module
        rw [hx1, hy1]; exact hxy

end CurveAvoidanceHelpers

end PaperLib.Dynamics


