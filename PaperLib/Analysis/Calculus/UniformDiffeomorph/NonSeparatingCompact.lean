/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Data.Rat.Encodable
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# Fat Nowhere-Dense Compact Subsets with Path-Connected Complement

This module proves that in dimension `n ≥ 2`, any finite-measure measurable subset `E` of a
connected open set `Ω ⊆ EuclideanSpace ℝ (Fin n)` admits a compact subset `K ⊆ E` with
arbitrarily small complementary measure `volume (E \ K) < ENNReal.ofReal ε` whose complement
`Ω \ K` remains path-connected (and hence connected), together with sharpness counterexamples for
both `n ≥ 2` and `volume E ≠ ⊤`.

## Main declarations

* `EuclideanSpace.exists_isCompact_measure_sdiff_lt_isPathConnected`:
  for `2 ≤ n`, connected open `Ω`, measurable `E ⊆ Ω` with `volume E ≠ ⊤`, and `0 < ε`,
  there exists compact `K ⊆ E` with `volume (E \ K) < ENNReal.ofReal ε` and
  `IsPathConnected (Ω \ K)`.
* `EuclideanSpace.exists_isCompact_measure_sdiff_lt_isConnected`: connectedness corollary.
* `EuclideanSpace.not_exists_isCompact_measure_sdiff_lt_univ`: sharpness witness for
  `volume E ≠ ⊤`.
* `Real.not_isConnected_Ioo_sdiff_of_isCompact_nonempty`,
  `EuclideanSpace.not_exists_isCompact_measure_sdiff_lt_isConnected_dim_one`:
  dimension-`1` sharpness counterexamples.
-/

@[expose] public section

noncomputable section

open Filter Function Metric Set Topology

section FatCantor

open MeasureTheory
open scoped ENNReal

private lemma euclideanSpace_volume_box {n : ℕ} {s : Fin n → Set ℝ}
    (hs : ∀ i, MeasurableSet (s i)) :
    volume {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ s i} = ∏ i : Fin n, volume (s i) := by
  let e := PiLp.homeomorph 2 (fun _ : Fin n ↦ ℝ)
  have heq : {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ s i} = e ⁻¹' (Set.univ.pi s) := by
    ext x
    exact ⟨fun h i _ ↦ h i, fun h i ↦ h i (mem_univ i)⟩
  have hmeas : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ s i} := by
    rw [heq]
    exact (MeasurableSet.univ_pi hs).preimage e.continuous.measurable
  rw [← (PiLp.volume_preserving_toLp (Fin n)).measure_preimage hmeas.nullMeasurableSet]
  have hpre : (@WithLp.toLp 2 (Fin n → ℝ)) ⁻¹'
      {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ s i} = Set.univ.pi s := by
    ext f; simp
  rw [hpre, volume_pi_pi]

private lemma exists_compact_nowhereDense_Ioo_volume_sdiff_lt {a b δ : ℝ} (hab : a < b)
    (hδ : 0 < δ) :
    ∃ F : Set ℝ, F ⊆ Ioo a b ∧ IsCompact F ∧ Dense Fᶜ ∧
      volume (Icc a b \ F) < ENNReal.ofReal δ := by
  let q : ℕ → ℝ := fun m ↦ ((Encodable.decode (α := ℚ) m).getD 0 : ℝ)
  have hq_dense : DenseRange q := by
    refine Rat.denseRange_cast.mono ?_
    rintro _ ⟨r, rfl⟩
    obtain ⟨m, hm⟩ := @Encodable.surjective_decode_getD ℚ _ 0 r
    exact ⟨m, by simp [q, hm]⟩
  let η : ℝ := min ((b - a) / 4) (δ / 8)
  have hη_pos : 0 < η := lt_min (by linarith) (by linarith)
  have hη_ab : a + η < b - η := by
    have : η ≤ (b - a) / 4 := min_le_left _ _
    linarith
  let r : ℕ → ℝ := fun m ↦ (δ / 8) * (2⁻¹ : ℝ) ^ (m + 1)
  have hr_pos : ∀ m : ℕ, 0 < r m := fun m ↦ by positivity
  let U : Set ℝ := ⋃ m : ℕ, Ioo (q m - r m) (q m + r m)
  have hU_open : IsOpen U := isOpen_iUnion fun _ ↦ isOpen_Ioo
  let F : Set ℝ := Icc (a + η) (b - η) \ U
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact ⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩
  · exact isCompact_Icc.diff hU_open
  · intro x
    rw [mem_closure_iff_nhds]
    intro V hV
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV
    obtain ⟨m, hm⟩ := hq_dense.exists_mem_open (isOpen_ball (x := x) (ε := ε))
      ⟨x, mem_ball_self hε⟩
    refine ⟨q m, hball hm, ?_⟩
    simp only [mem_compl_iff, F, Set.mem_sdiff, not_and, not_not]
    intro _
    exact mem_iUnion.mpr ⟨m, sub_lt_self _ (hr_pos m), lt_add_of_pos_right _ (hr_pos m)⟩
  · have hsub : Icc a b \ F ⊆ (Ico a (a + η) ∪ Ioc (b - η) b) ∪ U := by
      intro x hx
      rcases hx with ⟨⟨hax, hxb⟩, hxF⟩
      by_cases hxU : x ∈ U
      · exact Or.inr hxU
      · refine Or.inl ?_
        by_cases h1 : x < a + η
        · exact Or.inl ⟨hax, h1⟩
        · have h1' : a + η ≤ x := le_of_not_gt h1
          by_cases h2 : b - η < x
          · exact Or.inr ⟨h2, hxb⟩
          · exact False.elim (hxF ⟨⟨h1', le_of_not_gt h2⟩, hxU⟩)
    have hU_vol : volume U ≤ ENNReal.ofReal (δ / 4) := by
      calc
        volume U ≤ ∑' m : ℕ, volume (Ioo (q m - r m) (q m + r m)) := measure_iUnion_le _
        _ = ∑' m : ℕ, ENNReal.ofReal (δ / 8) * (2⁻¹ : ℝ≥0∞) ^ m := by
          refine tsum_congr fun m ↦ ?_
          rw [Real.volume_Ioo]
          have heq : (q m + r m) - (q m - r m) = (δ / 8) * (2⁻¹ : ℝ) ^ m := by
            simp only [r, pow_succ']; ring
          rw [heq, ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_pow (by norm_num),
            ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
        _ = ENNReal.ofReal (δ / 8) * ∑' m : ℕ, (2⁻¹ : ℝ≥0∞) ^ m :=
            ENNReal.tsum_mul_left
        _ = ENNReal.ofReal (δ / 8) * 2 := by rw [ENNReal.tsum_geometric_two]
        _ = ENNReal.ofReal (δ / 4) := by
          rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by linarith)]
          ring_nf
    have h_end_vol : volume (Ico a (a + η) ∪ Ioc (b - η) b) ≤ ENNReal.ofReal (δ / 4) := by
      refine (measure_union_le _ _).trans ?_
      rw [Real.volume_Ico, Real.volume_Ioc]
      simp only [add_sub_cancel_left, sub_sub_cancel]
      have hη_le : ENNReal.ofReal η ≤ ENNReal.ofReal (δ / 8) :=
        ENNReal.ofReal_le_ofReal (min_le_right _ _)
      calc
        ENNReal.ofReal η + ENNReal.ofReal η
          ≤ ENNReal.ofReal (δ / 8) + ENNReal.ofReal (δ / 8) := add_le_add hη_le hη_le
        _ = ENNReal.ofReal (δ / 4) := by
          rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
          ring_nf
    have hlt : ENNReal.ofReal (δ / 4) + ENNReal.ofReal (δ / 4) < ENNReal.ofReal δ := by
      rw [← ENNReal.ofReal_add (by linarith) (by linarith), ENNReal.ofReal_lt_ofReal_iff hδ]
      linarith
    exact (measure_mono hsub).trans_lt ((measure_union_le _ _).trans_lt
      ((add_le_add h_end_vol hU_vol).trans_lt hlt))

private lemma isPathConnected_box_sdiff_product {n : ℕ} (hn : 2 ≤ n) {a b : Fin n → ℝ}
    (hab : ∀ i, a i < b i) {F : Fin n → Set ℝ}
    (hF_dense : ∀ i, Dense (F i)ᶜ) :
    IsPathConnected ({x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Icc (a i) (b i)} \
      {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ F i}) := by
  let P : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ i, x i ∈ Icc (a i) (b i)}
  let C : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ i, x i ∈ F i}
  have hu : ∀ i : Fin n, ∃ u ∈ Ioo (a i) (b i), u ∉ F i := fun i ↦ by
    obtain ⟨u, hu_notF, hu_mem⟩ := (hF_dense i).exists_mem_open
      (isOpen_Ioo (a := a i) (b := b i))
      ⟨(a i + b i) / 2, by linarith [hab i], by linarith [hab i]⟩
    exact ⟨u, hu_mem, hu_notF⟩
  choose u hu_mem hu_notF using hu
  let p₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 u
  have hp₀_mem : p₀ ∈ P \ C := by
    refine ⟨fun i ↦ Ioo_subset_Icc_self (hu_mem i), fun hC ↦ ?_⟩
    exact hu_notF ⟨0, by omega⟩ (hC ⟨0, by omega⟩)
  refine ⟨p₀, hp₀_mem, fun {x} hx ↦ ?_⟩
  have hP_conv : Convex ℝ P := fun y hy z hz s t hs ht hst i ↦
    convex_Icc (a i) (b i) (hy i) (hz i) hs ht hst
  have hx_notC : ∃ j : Fin n, x j ∉ F j := by
    by_contra h
    push Not at h
    exact hx.2 h
  obtain ⟨j, hj⟩ := hx_notC
  have hk : ∃ k : Fin n, k ≠ j := by
    by_cases hj0 : j = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, fun h ↦ by simp [hj0, Fin.ext_iff] at h⟩
    · exact ⟨⟨0, by omega⟩, Ne.symm hj0⟩
  obtain ⟨k, hkj⟩ := hk
  let x' : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Function.update x k (u k))
  have hx'_P : x' ∈ P := fun i ↦ by
    by_cases hik : i = k
    · subst hik; simpa [x'] using Ioo_subset_Icc_self (hu_mem i)
    · simpa [x', hik] using hx.1 i
  have hseg1 : segment ℝ x x' ⊆ P \ C := by
    rintro z ⟨s, t, hs, ht, hst, rfl⟩
    refine ⟨hP_conv hx.1 hx'_P hs ht hst, fun hC ↦ hj ?_⟩
    have hzk : (s • x + t • x') j = x j := by
      have hx'j : x' j = x j := by simp [x', hkj.symm]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hx'j]
      calc s * x j + t * x j = (s + t) * x j := by ring
        _ = x j := by rw [hst, one_mul]
    exact hzk ▸ hC j
  have hseg2 : segment ℝ x' p₀ ⊆ P \ C := by
    rintro z ⟨s, t, hs, ht, hst, rfl⟩
    refine ⟨hP_conv hx'_P hp₀_mem.1 hs ht hst, fun hC ↦ hu_notF k ?_⟩
    have hzk : (s • x' + t • p₀) k = u k := by
      have hx'k : x' k = u k := by simp [x']
      have hp₀k : p₀ k = u k := rfl
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hx'k, hp₀k]
      calc s * u k + t * u k = (s + t) * u k := by ring
        _ = u k := by rw [hst, one_mul]
    exact hzk ▸ hC k
  exact (JoinedIn.of_segment_subset (segment_symm ℝ x' p₀ ▸ hseg2)).trans
    (JoinedIn.of_segment_subset (segment_symm ℝ x x' ▸ hseg1))

private lemma continuousOn_zigZag_Icc {q₀ : ℝ} {x₀ : ℕ → ℝ} {f : ℕ → ℝ → ℝ}
    (hx₀ : ∀ m : ℕ, dist (x₀ m) q₀ < 1 / ((m : ℝ) + 1))
    (hf_cont : ∀ m : ℕ, Continuous (f m))
    (hf_end : ∀ m : ℕ, f m (1 / ((m : ℝ) + 2)) = x₀ (m + 1))
    (hf_top : ∀ m : ℕ, f m (1 / ((m : ℝ) + 1)) = x₀ m)
    (hf_conv : ∀ m : ℕ, ∀ t : ℝ, ∃ α ∈ Icc (0 : ℝ) 1,
      f m t = (1 - α) * x₀ (m + 1) + α * x₀ m) :
    ContinuousOn (fun t : ℝ ↦
      if t ≤ 0 then q₀ else if 1 ≤ t then x₀ 0 else f (Nat.floor (1 / t) - 1) t)
      (Icc 0 1) := by
  let g : ℝ → ℝ := fun t ↦
    if t ≤ 0 then q₀ else if 1 ≤ t then x₀ 0 else f (Nat.floor (1 / t) - 1) t
  let segEnd : ℕ → ℝ := fun m ↦ (1 : ℝ) / ((m : ℝ) + 2)
  let segTop : ℕ → ℝ := fun m ↦ (1 : ℝ) / ((m : ℝ) + 1)
  have hfloor : ∀ m : ℕ, ∀ {t : ℝ}, segEnd m < t → t < segTop m →
      Nat.floor (1 / t) - 1 = m := by
    intro m t ht1 ht2
    have ht_pos : 0 < t := lt_trans (by positivity) ht1
    have hm1 : (m : ℝ) + 1 < 1 / t := (lt_one_div ht_pos (by positivity)).mp
      (by simpa [segTop] using ht2)
    have hm2 : 1 / t < (m : ℝ) + 2 := by
      rw [div_lt_iff₀ ht_pos]
      have h' : (1 : ℝ) = ((m : ℝ) + 2) * segEnd m := by dsimp [segEnd]; field_simp
      linarith [mul_lt_mul_of_pos_left ht1 (by positivity : (0 : ℝ) < (m : ℝ) + 2)]
    have hfl : Nat.floor (1 / t) = m + 1 := by
      rw [Nat.floor_eq_iff (by positivity)]
      exact ⟨by push_cast; linarith, by push_cast; linarith⟩
    omega
  have hfloor_end : ∀ m : ℕ, Nat.floor (1 / segEnd m) - 1 = m + 1 := fun m ↦ by
    have heq : 1 / segEnd m = ((m + 2 : ℕ) : ℝ) := by
      dsimp [segEnd]; push_cast; field_simp
    rw [heq, Nat.floor_natCast]; omega
  have hg_eq : ∀ m : ℕ, ∀ t ∈ Icc (segEnd m) (segTop m), g t = f m t := by
    intro m t ⟨ht1, ht2⟩
    have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht1
    change (if t ≤ 0 then q₀ else
      if 1 ≤ t then x₀ 0 else f (Nat.floor (1 / t) - 1) t) = f m t
    rw [ite_eq_right_iff.mpr (fun h ↦ (ht_pos.not_ge h).elim)]
    by_cases ht_one : 1 ≤ t
    · have hm0 : m = 0 := by
        by_contra hne
        have : segTop m < 1 := (div_lt_one (by positivity)).mpr
          (by exact_mod_cast (by omega : 1 < m + 1))
        linarith
      subst hm0
      have ht_eq : t = 1 := le_antisymm (by simpa [segTop] using ht2) ht_one
      subst ht_eq
      rw [ite_eq_left_iff.mpr (fun h ↦ (h le_rfl).elim)]
      simpa [segTop] using (hf_top 0).symm
    · rw [ite_eq_right_iff.mpr (fun h ↦ (ht_one h).elim)]
      rcases eq_or_lt_of_le ht1 with rfl | ht1'
      · rw [hfloor_end m]
        dsimp [segEnd]
        rw [hf_end m,
          show (1 : ℝ) / ((m : ℝ) + 2) = 1 / (((m + 1 : ℕ) : ℝ) + 1) by push_cast; ring,
          hf_top (m + 1)]
      · rcases eq_or_lt_of_le ht2 with rfl | ht2'
        · have hm0 : 0 < m := by
            by_contra h0
            have hm_eq : m = 0 := Nat.eq_zero_of_not_pos h0
            subst hm_eq
            exact ht_one (by simp [segTop])
          have heq : segTop m = segEnd (m - 1) := by
            dsimp [segTop, segEnd]
            have : (m : ℝ) + 1 = ((m - 1 : ℕ) : ℝ) + 2 := by zify [hm0]; ring
            rw [this]
          rw [heq, hfloor_end (m - 1), Nat.sub_add_cancel hm0, ← heq]
        · rw [hfloor m ht1' ht2']
  intro t ⟨ht0, ht1⟩
  rcases eq_or_lt_of_le ht0 with rfl | ht0'
  · change Tendsto g (𝓝[Icc 0 1] 0) (𝓝 (g 0))
    rw [show g 0 = q₀ by simp [g], Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
    refine ⟨segTop M, by positivity, fun s hs hsd ↦ ?_⟩
    rcases eq_or_lt_of_le hs.1 with rfl | hs0'
    · simpa [g] using hε
    · have hs_lt : s < segTop M := by simpa [Real.dist_eq, abs_of_pos hs0'] using hsd
      have hs_lt_one : s < 1 := hs_lt.trans_le
        (div_le_one_of_le₀ (by linarith) (by positivity))
      let m : ℕ := Nat.floor (1 / s) - 1
      have hm_ge : M ≤ m := by
        have h1s : (M : ℝ) + 1 < 1 / s := (lt_one_div hs0' (by positivity)).mp
          (by simpa [segTop] using hs_lt)
        have hfl : M + 1 ≤ Nat.floor (1 / s) := Nat.le_floor (by push_cast; linarith)
        omega
      have hs_mem : s ∈ Icc (segEnd m) (segTop m) := by
        have h11 : (1 : ℝ) < 1 / s := (one_lt_one_div hs0') hs_lt_one
        have hfl1 : 1 ≤ Nat.floor (1 / s) := Nat.le_floor (by push_cast; linarith)
        have hm1 : Nat.floor (1 / s) = m + 1 := by omega
        have hlo : (m : ℝ) + 1 ≤ 1 / s := by
          have := Nat.floor_le (by positivity : 0 ≤ 1 / s)
          rw [hm1] at this; push_cast at this; linarith
        have hhi : 1 / s < (m : ℝ) + 2 := by
          have := Nat.lt_floor_add_one (1 / s)
          rw [hm1] at this; push_cast at this; linarith
        exact ⟨by dsimp [segEnd]; rw [one_div_le (by positivity) hs0']; exact hhi.le,
          by dsimp [segTop]; rw [le_one_div hs0' (by positivity)]; exact hlo⟩
      rw [hg_eq m s hs_mem]
      obtain ⟨α, ⟨hα0, hα1⟩, hf_eq⟩ := hf_conv m s
      have hm_le : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 / ((M : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm_ge 1)
      have hm1_le : (1 : ℝ) / (((m + 1 : ℕ) : ℝ) + 1) ≤ 1 / ((M : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast (by omega : M + 1 ≤ m + 1 + 1))
      have hball : f m s ∈ ball q₀ (1 / ((M : ℝ) + 1)) := by
        rw [hf_eq]
        exact (convex_ball q₀ (1 / ((M : ℝ) + 1)))
          (ball_subset_ball hm1_le (mem_ball.mpr (hx₀ (m + 1))))
          (ball_subset_ball hm_le (mem_ball.mpr (hx₀ m)))
          (sub_nonneg.mpr hα1) hα0 (by ring)
      exact (mem_ball.mp hball).trans hM
  · by_cases ht1_eq : t = 1
    · subst ht1_eq
      have hcont0 : ContinuousOn g (Icc (segEnd 0) (segTop 0)) :=
        (hf_cont 0).continuousOn.congr (fun s hs ↦ hg_eq 0 s hs)
      have hnhd : Icc (segEnd 0) (segTop 0) ∈ 𝓝[Icc (0 : ℝ) 1] (1 : ℝ) := by
        rw [mem_nhdsWithin]
        refine ⟨Ioi (segEnd 0), isOpen_Ioi, by dsimp [segEnd]; norm_num, fun s ⟨hs1, hs2⟩ ↦
          ⟨le_of_lt hs1, by simpa [segTop] using hs2.2⟩⟩
      exact (hcont0 1 (by dsimp [segEnd, segTop]; norm_num)).mono_of_mem_nhdsWithin hnhd
    · have ht1_lt : t < 1 := lt_of_le_of_ne ht1 ht1_eq
      let m : ℕ := Nat.floor (1 / t) - 1
      have h11 : (1 : ℝ) < 1 / t := (one_lt_one_div ht0') ht1_lt
      have hfl1 : 1 ≤ Nat.floor (1 / t) := Nat.le_floor (by push_cast; linarith)
      have hm1 : Nat.floor (1 / t) = m + 1 := by omega
      have hlo : (m : ℝ) + 1 ≤ 1 / t := by
        have := Nat.floor_le (by positivity : 0 ≤ 1 / t)
        rw [hm1] at this; push_cast at this; linarith
      have hhi : 1 / t < (m : ℝ) + 2 := by
        have := Nat.lt_floor_add_one (1 / t)
        rw [hm1] at this; push_cast at this; linarith
      by_cases hteq : t = segTop m
      · have hm_pos : 0 < m := by
          by_contra h0
          have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
          rw [hm0] at hteq
          exact ht1_lt.ne (by simpa [segTop] using hteq)
        have hcont_l : ContinuousOn g (Icc (segEnd m) (segTop m)) :=
          (hf_cont m).continuousOn.congr fun s hs ↦ hg_eq m s hs
        have hcont_r : ContinuousOn g (Icc (segEnd (m - 1)) (segTop (m - 1))) :=
          (hf_cont (m - 1)).continuousOn.congr fun s hs ↦ hg_eq (m - 1) s hs
        have heq_join : segTop m = segEnd (m - 1) := by
          dsimp [segTop, segEnd]
          have : (m : ℝ) + 1 = ((m - 1 : ℕ) : ℝ) + 2 := by zify [hm_pos]; ring
          rw [this]
        have hcont_u : ContinuousOn g (Icc (segEnd m) (segTop m) ∪
            Icc (segEnd (m - 1)) (segTop (m - 1))) :=
          hcont_l.union_of_isClosed hcont_r isClosed_Icc isClosed_Icc
        have hmem_nhd : Icc (segEnd m) (segTop m) ∪ Icc (segEnd (m - 1)) (segTop (m - 1)) ∈
            𝓝 t := by
          have hsub_u : Ioo (segEnd m) (segTop (m - 1)) ⊆
              Icc (segEnd m) (segTop m) ∪ Icc (segEnd (m - 1)) (segTop (m - 1)) := by
            intro s ⟨hs1, hs2⟩
            by_cases hsm : s ≤ segTop m
            · exact Or.inl ⟨hs1.le, hsm⟩
            · exact Or.inr ⟨heq_join ▸ (le_of_not_ge hsm), hs2.le⟩
          have ht_in : t ∈ Ioo (segEnd m) (segTop (m - 1)) := by
            rw [hteq]
            refine ⟨?_, ?_⟩ <;> dsimp [segEnd, segTop]
            · exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
            · exact one_div_lt_one_div_of_lt (by positivity)
                (by exact_mod_cast (by omega : m - 1 + 1 < m + 1))
          exact mem_nhds_iff.mpr ⟨_, hsub_u, isOpen_Ioo, ht_in⟩
        exact (hcont_u.continuousAt hmem_nhd).continuousWithinAt
      · have ht_gt : segEnd m < t := by
          dsimp [segEnd]
          rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 2)]
          rw [div_lt_iff₀ ht0'] at hhi
          linarith
        have ht_lt : t < segTop m := lt_of_le_of_ne
          (by dsimp [segTop]; rw [le_one_div ht0' (by positivity)]; exact hlo) hteq
        have hcont_m : ContinuousOn g (Icc (segEnd m) (segTop m)) :=
          (hf_cont m).continuousOn.congr fun s hs ↦ hg_eq m s hs
        have hnhd : Icc (segEnd m) (segTop m) ∈ 𝓝 t :=
          mem_nhds_iff.mpr ⟨Ioo (segEnd m) (segTop m), Ioo_subset_Icc_self, isOpen_Ioo,
            ⟨ht_gt, ht_lt⟩⟩
        exact (hcont_m.continuousAt hnhd).continuousWithinAt

private lemma exists_path_to_box_sdiff_product {n : ℕ} (hn : 2 ≤ n) {a b : Fin n → ℝ}
    {F : Fin n → Set ℝ} (hF_sub : ∀ i, F i ⊆ Ioo (a i) (b i))
    (hF_dense : ∀ i, Dense (F i)ᶜ)
    {q : EuclideanSpace ℝ (Fin n)} (hq : ∀ i, q i ∈ F i) :
    ∃ p ∈ {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Icc (a i) (b i)} \
        {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ F i},
      ∃ γ : Path q p, ∀ t : unitInterval, (t : ℝ) ≠ 0 →
        γ t ∈ {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Icc (a i) (b i)} \
          {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ F i} := by
  let P : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ i, x i ∈ Icc (a i) (b i)}
  let C : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ i, x i ∈ F i}
  let j₀ : Fin n := ⟨0, by omega⟩
  let j₁ : Fin n := ⟨1, by omega⟩
  have hj01 : j₀ ≠ j₁ := by simp [j₀, j₁, Fin.ext_iff]
  have hy_ex : ∀ m : ℕ,
      ∃ y ∈ Ioo (a j₀) (b j₀) ∩ ball (q j₀) (1 / ((m : ℝ) + 1)), y ∉ F j₀ := by
    intro m
    obtain ⟨y, hy_notF, hy_mem⟩ := (hF_dense j₀).exists_mem_open
      ((isOpen_Ioo (a := a j₀) (b := b j₀)).inter
        (isOpen_ball (x := q j₀) (ε := 1 / ((m : ℝ) + 1))))
      ⟨q j₀, hF_sub j₀ (hq j₀), mem_ball_self (by positivity)⟩
    exact ⟨y, hy_mem, hy_notF⟩
  choose y hy_mem hy_notF using hy_ex
  have hz_ex : ∀ m : ℕ,
      ∃ z ∈ Ioo (a j₁) (b j₁) ∩ ball (q j₁) (1 / ((m : ℝ) + 1)), z ∉ F j₁ := by
    intro m
    obtain ⟨z, hz_notF, hz_mem⟩ := (hF_dense j₁).exists_mem_open
      ((isOpen_Ioo (a := a j₁) (b := b j₁)).inter
        (isOpen_ball (x := q j₁) (ε := 1 / ((m : ℝ) + 1))))
      ⟨q j₁, hF_sub j₁ (hq j₁), mem_ball_self (by positivity)⟩
    exact ⟨z, hz_mem, hz_notF⟩
  choose z hz_mem hz_notF using hz_ex
  let segEnd : ℕ → ℝ := fun m ↦ (1 : ℝ) / ((m : ℝ) + 2)
  let segTop : ℕ → ℝ := fun m ↦ (1 : ℝ) / ((m : ℝ) + 1)
  let segMid : ℕ → ℝ := fun m ↦ (segEnd m + segTop m) / 2
  have hseg_lt : ∀ m : ℕ, segEnd m < segMid m ∧ segMid m < segTop m := fun m ↦ by
    have hm : segEnd m < segTop m := one_div_lt_one_div_of_lt (by positivity) (by linarith)
    exact ⟨by dsimp [segMid]; linarith, by dsimp [segMid]; linarith⟩
  let piece₀ : ℕ → ℝ → ℝ := fun m t ↦
    y (m + 1) + ((max (segEnd m) (min t (segMid m)) - segEnd m) / (segMid m - segEnd m)) *
      (y m - y (m + 1))
  let piece₁ : ℕ → ℝ → ℝ := fun m t ↦
    z (m + 1) + ((max (segMid m) (min t (segTop m)) - segMid m) / (segTop m - segMid m)) *
      (z m - z (m + 1))
  let g₀ : ℝ → ℝ := fun t ↦
    if t ≤ 0 then q j₀ else if 1 ≤ t then y 0 else piece₀ (Nat.floor (1 / t) - 1) t
  let g₁ : ℝ → ℝ := fun t ↦
    if t ≤ 0 then q j₁ else if 1 ≤ t then z 0 else piece₁ (Nat.floor (1 / t) - 1) t
  have hg₀_cont : ContinuousOn g₀ (Icc 0 1) := by
    refine continuousOn_zigZag_Icc (fun m ↦ mem_ball.mp (hy_mem m).2)
      (fun m ↦ by fun_prop) (fun m ↦ ?_) (fun m ↦ ?_) (fun m t ↦ ?_)
    · have h1 := (hseg_lt m).1
      change piece₀ m (segEnd m) = y (m + 1)
      dsimp [piece₀]; rw [min_eq_left h1.le, max_self]; simp
    · have h1 := (hseg_lt m).1
      have h2 := (hseg_lt m).2
      change piece₀ m (segTop m) = y m
      dsimp [piece₀]
      rw [min_eq_right h2.le, max_eq_right h1.le, div_self (sub_ne_zero.mpr h1.ne')]
      ring
    · have h1 := (hseg_lt m).1
      let α := (max (segEnd m) (min t (segMid m)) - segEnd m) / (segMid m - segEnd m)
      exact ⟨α, ⟨div_nonneg (sub_nonneg.mpr (le_max_left _ _)) (sub_nonneg.mpr h1.le),
        (div_le_one (sub_pos.mpr h1)).mpr (sub_le_sub_right (max_le h1.le (min_le_right _ _)) _)⟩,
        by dsimp [piece₀, α]; ring⟩
  have hg₁_cont : ContinuousOn g₁ (Icc 0 1) := by
    refine continuousOn_zigZag_Icc (fun m ↦ mem_ball.mp (hz_mem m).2)
      (fun m ↦ by fun_prop) (fun m ↦ ?_) (fun m ↦ ?_) (fun m t ↦ ?_)
    · have h1 := (hseg_lt m).1
      have h2 := (hseg_lt m).2
      change piece₁ m (segEnd m) = z (m + 1)
      dsimp [piece₁]
      rw [min_eq_left (h1.le.trans h2.le), max_eq_left h1.le]
      simp
    · have h2 := (hseg_lt m).2
      change piece₁ m (segTop m) = z m
      dsimp [piece₁]
      rw [min_eq_right le_rfl, max_eq_right h2.le, div_self (sub_ne_zero.mpr h2.ne')]
      ring
    · have h2 := (hseg_lt m).2
      let α := (max (segMid m) (min t (segTop m)) - segMid m) / (segTop m - segMid m)
      exact ⟨α, ⟨div_nonneg (sub_nonneg.mpr (le_max_left _ _)) (sub_nonneg.mpr h2.le),
        (div_le_one (sub_pos.mpr h2)).mpr (sub_le_sub_right (max_le h2.le (min_le_right _ _)) _)⟩,
        by dsimp [piece₁, α]; ring⟩
  let γfun : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦
    WithLp.toLp 2 (Function.update (Function.update q j₀ (g₀ t)) j₁ (g₁ t))
  have hγ_cont : Continuous (fun t : unitInterval ↦ γfun t.1) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
    by_cases hi1 : i = j₁
    · subst hi1
      have hc : Continuous (fun t : unitInterval ↦ g₁ t.1) :=
        hg₁_cont.comp_continuous continuous_subtype_val (fun t ↦ t.2)
      simpa [γfun] using hc
    · by_cases hi0 : i = j₀
      · subst hi0
        have hc : Continuous (fun t : unitInterval ↦ g₀ t.1) :=
          hg₀_cont.comp_continuous continuous_subtype_val (fun t ↦ t.2)
        simpa [γfun, hi1] using hc
      · simpa [γfun, hi1, hi0] using continuous_const
  let p : EuclideanSpace ℝ (Fin n) := γfun 1
  have hp_mem : p ∈ P \ C := by
    have hg₀_1 : g₀ 1 = y 0 := by simp [g₀]
    have hg₁_1 : g₁ 1 = z 0 := by simp [g₁]
    refine ⟨fun i ↦ ?_, fun hC ↦ hy_notF 0 ?_⟩
    · by_cases hi1 : i = j₁
      · subst hi1; simpa [p, γfun, hg₁_1] using Ioo_subset_Icc_self (hz_mem 0).1
      · by_cases hi0 : i = j₀
        · subst hi0; simpa [p, γfun, hi1, hg₀_1] using Ioo_subset_Icc_self (hy_mem 0).1
        · simpa [p, γfun, hi1, hi0] using Ioo_subset_Icc_self (hF_sub i (hq i))
    · have hpj0 : p j₀ = y 0 := by simp [p, γfun, hj01, hg₀_1]
      exact hpj0 ▸ hC j₀
  have hγ_0 : γfun 0 = q := by
    ext i
    have hg₀_0 : g₀ 0 = q j₀ := by simp [g₀]
    have hg₁_0 : g₁ 0 = q j₁ := by simp [g₁]
    by_cases hi1 : i = j₁
    · subst hi1; simp [γfun, hg₁_0]
    · by_cases hi0 : i = j₀
      · subst hi0; simp [γfun, hi1, hg₀_0]
      · simp [γfun, hi1, hi0]
  let γ : Path q p :=
    { toFun := fun t ↦ γfun t.1
      continuous_toFun := hγ_cont
      source' := by simpa using hγ_0
      target' := rfl }
  refine ⟨p, hp_mem, γ, fun t ht0 ↦ ?_⟩
  have ht_pos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
  have ht_le : (t : ℝ) ≤ 1 := t.2.2
  by_cases ht_one : (t : ℝ) = 1
  · have : γ t = p := by change γfun t.1 = γfun 1; rw [ht_one]
    rw [this]; exact hp_mem
  · have ht_lt1 : (t : ℝ) < 1 := lt_of_le_of_ne ht_le ht_one
    let m : ℕ := Nat.floor (1 / (t : ℝ)) - 1
    have h11 : (1 : ℝ) < 1 / (t : ℝ) := (one_lt_one_div ht_pos) ht_lt1
    have hfl1 : 1 ≤ Nat.floor (1 / (t : ℝ)) := Nat.le_floor (by push_cast; linarith)
    have hm1 : Nat.floor (1 / (t : ℝ)) = m + 1 := by omega
    have hg₀_t : g₀ (t : ℝ) = piece₀ m (t : ℝ) := by
      dsimp [g₀]
      rw [ite_eq_right_iff.mpr (fun h ↦ (ht_pos.not_ge h).elim),
        ite_eq_right_iff.mpr (fun h ↦ (ht_lt1.not_ge h).elim)]
    have hg₁_t : g₁ (t : ℝ) = piece₁ m (t : ℝ) := by
      dsimp [g₁]
      rw [ite_eq_right_iff.mpr (fun h ↦ (ht_pos.not_ge h).elim),
        ite_eq_right_iff.mpr (fun h ↦ (ht_lt1.not_ge h).elim)]
    have hpiece₀_Ioo : piece₀ m (t : ℝ) ∈ Ioo (a j₀) (b j₀) := by
      have h1 := (hseg_lt m).1
      let α := (max (segEnd m) (min (t : ℝ) (segMid m)) - segEnd m) / (segMid m - segEnd m)
      have hα0 : 0 ≤ α := div_nonneg (sub_nonneg.mpr (le_max_left _ _)) (sub_nonneg.mpr h1.le)
      have hα1 : α ≤ 1 := (div_le_one (sub_pos.mpr h1)).mpr
        (sub_le_sub_right (max_le h1.le (min_le_right _ _)) _)
      rw [show piece₀ m (t : ℝ) = (1 - α) * y (m + 1) + α * y m by dsimp [piece₀, α]; ring]
      exact convex_Ioo (a j₀) (b j₀) (hy_mem (m + 1)).1 (hy_mem m).1
        (sub_nonneg.mpr hα1) hα0 (by ring)
    have hpiece₁_Ioo : piece₁ m (t : ℝ) ∈ Ioo (a j₁) (b j₁) := by
      have h2 := (hseg_lt m).2
      let α := (max (segMid m) (min (t : ℝ) (segTop m)) - segMid m) / (segTop m - segMid m)
      have hα0 : 0 ≤ α := div_nonneg (sub_nonneg.mpr (le_max_left _ _)) (sub_nonneg.mpr h2.le)
      have hα1 : α ≤ 1 := (div_le_one (sub_pos.mpr h2)).mpr
        (sub_le_sub_right (max_le h2.le (min_le_right _ _)) _)
      rw [show piece₁ m (t : ℝ) = (1 - α) * z (m + 1) + α * z m by dsimp [piece₁, α]; ring]
      exact convex_Ioo (a j₁) (b j₁) (hz_mem (m + 1)).1 (hz_mem m).1
        (sub_nonneg.mpr hα1) hα0 (by ring)
    refine ⟨fun i ↦ ?_, fun hC ↦ ?_⟩
    · change (γfun t.1) i ∈ Icc (a i) (b i)
      by_cases hi1 : i = j₁
      · subst hi1; simpa [γfun, hg₁_t] using Ioo_subset_Icc_self hpiece₁_Ioo
      · by_cases hi0 : i = j₀
        · subst hi0; simpa [γfun, hi1, hg₀_t] using Ioo_subset_Icc_self hpiece₀_Ioo
        · simpa [γfun, hi1, hi0] using Ioo_subset_Icc_self (hF_sub i (hq i))
    · by_cases hmid : segMid m ≤ (t : ℝ)
      · have h1 := (hseg_lt m).1
        have hp_ym : piece₀ m (t : ℝ) = y m := by
          dsimp [piece₀]
          rw [min_eq_right hmid, max_eq_right h1.le, div_self (sub_ne_zero.mpr h1.ne')]
          ring
        have hγj0 : γ t j₀ = y m := by
          change (γfun t.1) j₀ = y m
          simp [γfun, hj01, hg₀_t, hp_ym]
        exact hy_notF m (hγj0 ▸ hC j₀)
      · have h2 := (hseg_lt m).2
        have hp_zm : piece₁ m (t : ℝ) = z (m + 1) := by
          dsimp [piece₁]
          rw [min_eq_left ((le_of_not_ge hmid).trans h2.le), max_eq_left (le_of_not_ge hmid)]
          simp
        have hγj1 : γ t j₁ = z (m + 1) := by
          change (γfun t.1) j₁ = z (m + 1)
          simp [γfun, hg₁_t, hp_zm]
        exact hz_notF (m + 1) (hγj1 ▸ hC j₁)

private lemma isPathConnected_sdiff_of_isClosed_reroute {E : Type*} [NormedAddCommGroup E]
    {U P C : Set E} (hU : IsPathConnected U) (hP_sub : P ⊆ U)
    (hP_closed : IsClosed P) (hC_sub : C ⊆ interior P) (hPC : IsPathConnected (P \ C)) :
    IsPathConnected (U \ C) := by
  obtain ⟨z₀, hz₀⟩ := hPC.nonempty
  refine ⟨z₀, ⟨hP_sub hz₀.1, hz₀.2⟩, fun {x} hx ↦ ?_⟩
  let γ := (hU.joinedIn x hx.1 z₀ (hP_sub hz₀.1)).somePath
  have hγ : ∀ t : unitInterval, γ t ∈ U :=
    (hU.joinedIn x hx.1 z₀ (hP_sub hz₀.1)).somePath_mem
  let T : Set ℝ := Subtype.val '' (γ ⁻¹' P)
  by_cases hT_empty : T = ∅
  · refine JoinedIn.symm ⟨γ, fun t ↦ ⟨hγ t, fun htC ↦ ?_⟩⟩
    have htP : γ t ∈ P := interior_subset (hC_sub htC)
    have htT : (t : ℝ) ∈ T := ⟨t, htP, rfl⟩
    rw [hT_empty] at htT
    exact htT
  · have hT_ne : T.Nonempty := nonempty_iff_ne_empty.mpr hT_empty
    have hT_comp : IsCompact T :=
      (hP_closed.preimage γ.continuous).isCompact.image continuous_subtype_val
    obtain ⟨t₁I, ht₁_I_P, ht₁_eq⟩ := hT_comp.isClosed.csInf_mem hT_ne hT_comp.bddBelow
    have ht₁_notC : γ t₁I ∉ C := by
      intro hC
      by_cases ht₁_zero : (t₁I : ℝ) = 0
      · have h0 : γ t₁I = x := by
          have : t₁I = 0 := Subtype.ext ht₁_zero
          rw [this, γ.source]
        exact hx.2 (h0 ▸ hC)
      · have ht₁_pos : 0 < (t₁I : ℝ) := lt_of_le_of_ne t₁I.2.1 (Ne.symm ht₁_zero)
        have hnhd : γ ⁻¹' interior P ∈ 𝓝 t₁I :=
          (isOpen_interior.preimage γ.continuous).mem_nhds (hC_sub hC)
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp hnhd
        let s : ℝ := max 0 ((t₁I : ℝ) - min ((t₁I : ℝ) / 2) (δ / 2))
        have hs0 : 0 ≤ s := le_max_left _ _
        have hs_lt : s < (t₁I : ℝ) :=
          max_lt ht₁_pos (by linarith [lt_min (half_pos ht₁_pos) (half_pos hδ_pos)])
        have hs1 : s ≤ 1 := hs_lt.le.trans t₁I.2.2
        have hs_dist : dist (⟨s, ⟨hs0, hs1⟩⟩ : unitInterval) t₁I < δ := by
          change |s - (t₁I : ℝ)| < δ
          have hsub : (t₁I : ℝ) - s ≤ δ / 2 := by
            have : (t₁I : ℝ) - min ((t₁I : ℝ) / 2) (δ / 2) ≤ s := le_max_right _ _
            linarith [min_le_right ((t₁I : ℝ) / 2) (δ / 2)]
          rw [abs_of_neg (sub_neg.mpr hs_lt), neg_sub]
          linarith
        have hs_P : γ ⟨s, ⟨hs0, hs1⟩⟩ ∈ P := interior_subset (hδ hs_dist)
        have hs_T : s ∈ T := ⟨⟨s, ⟨hs0, hs1⟩⟩, hs_P, rfl⟩
        exact hs_lt.not_ge (ht₁_eq ▸ csInf_le hT_comp.bddBelow hs_T)
    have ht₁_PC : γ t₁I ∈ P \ C := ⟨ht₁_I_P, ht₁_notC⟩
    have hjoin1 : JoinedIn (U \ C) x (γ t₁I) := by
      by_cases ht₁_zero : (t₁I : ℝ) = 0
      · have h0 : x = γ t₁I := by
          have : t₁I = 0 := Subtype.ext ht₁_zero
          rw [this, γ.source]
        exact h0 ▸ JoinedIn.refl hx
      · have ht₁_pos : 0 < (t₁I : ℝ) := lt_of_le_of_ne t₁I.2.1 (Ne.symm ht₁_zero)
        let γ₁ : Path x (γ t₁I) :=
          { toFun := fun s ↦ γ ⟨s.1 * t₁I.1,
              ⟨mul_nonneg s.2.1 t₁I.2.1, by nlinarith [s.2.1, s.2.2, t₁I.2.1, t₁I.2.2]⟩⟩
            continuous_toFun := γ.continuous.comp
              (Continuous.subtype_mk (continuous_subtype_val.mul continuous_const) _)
            source' := by
              have h0 : (⟨(0 : unitInterval).1 * t₁I.1,
                  ⟨mul_nonneg (0 : unitInterval).2.1 t₁I.2.1,
                    by nlinarith [(0 : unitInterval).2.1, (0 : unitInterval).2.2,
                      t₁I.2.1, t₁I.2.2]⟩⟩ : unitInterval) = 0 := by
                ext; simp
              rw [h0, γ.source]
            target' := by
              have h1 : (⟨(1 : unitInterval).1 * t₁I.1,
                  ⟨mul_nonneg (1 : unitInterval).2.1 t₁I.2.1,
                    by nlinarith [(1 : unitInterval).2.1, (1 : unitInterval).2.2,
                      t₁I.2.1, t₁I.2.2]⟩⟩ : unitInterval) = t₁I := by
                ext; simp
              rw [h1] }
        refine ⟨γ₁, fun s ↦ ?_⟩
        by_cases hs1 : (s : ℝ) = 1
        · have hs_eq : (⟨s.1 * t₁I.1,
              ⟨mul_nonneg s.2.1 t₁I.2.1,
                by nlinarith [s.2.1, s.2.2, t₁I.2.1, t₁I.2.2]⟩⟩ : unitInterval) =
              t₁I := by
            ext; simp [hs1]
          change γ _ ∈ U \ C
          rw [hs_eq]
          exact ⟨hP_sub ht₁_PC.1, ht₁_PC.2⟩
        · have hs_lt1 : (s : ℝ) < 1 := lt_of_le_of_ne s.2.2 hs1
          have hlt : s.1 * t₁I.1 < t₁I.1 := mul_lt_of_lt_one_left ht₁_pos hs_lt1
          refine ⟨hγ _, fun hC ↦ hlt.not_ge ?_⟩
          have hP' : γ ⟨s.1 * t₁I.1, ⟨mul_nonneg s.2.1 t₁I.2.1,
              by nlinarith [s.2.1, s.2.2, t₁I.2.1, t₁I.2.2]⟩⟩ ∈ P :=
            interior_subset (hC_sub hC)
          have hmemT : s.1 * t₁I.1 ∈ T := ⟨_, hP', rfl⟩
          have hle := csInf_le hT_comp.bddBelow hmemT
          rw [← ht₁_eq] at hle
          exact hle
    have hjoin2 : JoinedIn (U \ C) (γ t₁I) z₀ :=
      (hPC.joinedIn _ ht₁_PC _ hz₀).mono (sdiff_subset_sdiff_left hP_sub)
    exact (hjoin1.trans hjoin2).symm

private lemma isPathConnected_sdiff_biUnion {E ι : Type*} [NormedAddCommGroup E]
    {U : Set E} (hU : IsPathConnected U)
    (P C : ι → Set E) (S : Finset ι)
    (hP_sub : ∀ i ∈ S, P i ⊆ U) (hP_closed : ∀ i ∈ S, IsClosed (P i))
    (hC_sub : ∀ i ∈ S, C i ⊆ interior (P i))
    (hPC : ∀ i ∈ S, IsPathConnected (P i \ C i))
    (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (P i) (P j)) :
    IsPathConnected (U \ ⋃ i ∈ S, C i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hU
  | @insert a s has ih =>
    have hPa_sub : P a ⊆ U \ ⋃ i ∈ s, C i := by
      refine subset_sdiff.mpr ⟨hP_sub a (Finset.mem_insert_self a s), ?_⟩
      rw [disjoint_iUnion₂_right]
      intro i his
      have hne : a ≠ i := fun h ↦ has (h ▸ his)
      have hd := hdisj a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem his) hne
      exact hd.mono_right ((hC_sub i (Finset.mem_insert_of_mem his)).trans interior_subset)
    have ih_s := ih
      (fun i hi ↦ hP_sub i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hP_closed i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hC_sub i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hPC i (Finset.mem_insert_of_mem hi))
      (fun i hi j hj ↦ hdisj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))
    have hstep := isPathConnected_sdiff_of_isClosed_reroute ih_s hPa_sub
      (hP_closed a (Finset.mem_insert_self a s)) (hC_sub a (Finset.mem_insert_self a s))
      (hPC a (Finset.mem_insert_self a s))
    have heq : (U \ ⋃ i ∈ s, C i) \ C a = U \ ⋃ i ∈ insert a s, C i := by
      ext x
      simp only [Set.mem_sdiff, mem_iUnion, exists_prop, Finset.mem_insert]
      constructor
      · rintro ⟨⟨hxU, hnot⟩, hCa⟩
        refine ⟨hxU, ?_⟩
        rintro ⟨i, rfl | his, hCi⟩
        · exact hCa hCi
        · exact hnot ⟨i, his, hCi⟩
      · rintro ⟨hxU, hnot⟩
        exact ⟨⟨hxU, fun ⟨i, his, hCi⟩ ↦ hnot ⟨i, Or.inr his, hCi⟩⟩,
          fun hCa ↦ hnot ⟨a, Or.inl rfl, hCa⟩⟩
    exact heq ▸ hstep

end FatCantor

namespace EuclideanSpace

open MeasureTheory
open scoped ENNReal

/-- **Fat nowhere-dense compact subsets with path-connected complement**: in dimension `n ≥ 2`,
for any connected open set `Ω ⊆ EuclideanSpace ℝ (Fin n)`, any finite-measure measurable subset
`E ⊆ Ω`, and any `ε > 0`, there exists a compact subset `K ⊆ E` with
`volume (E \ K) < ENNReal.ofReal ε` such that `Ω \ K` is path-connected. -/
theorem exists_isCompact_measure_sdiff_lt_isPathConnected {n : ℕ} (hn : 2 ≤ n)
    {Ω E : Set (EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    (hE_sub : E ⊆ Ω) (hE_meas : MeasurableSet E) (hE_fin : volume E ≠ ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K ⊆ E, IsCompact K ∧ volume (E \ K) < ENNReal.ofReal ε ∧
      IsPathConnected (Ω \ K) := by
  classical
  have hΩ_pc : IsPathConnected Ω := hΩ_open.isConnected_iff_isPathConnected.mp hΩ_conn
  obtain ⟨K₁, hK₁_sub, hK₁_comp, hK₁_vol⟩ := hE_meas.exists_isCompact_sdiff_lt hE_fin
    (ENNReal.ofReal_pos.mpr (half_pos hε)).ne'
  by_cases hK₁_empty : K₁ = ∅
  · subst hK₁_empty
    refine ⟨∅, empty_subset _, isCompact_empty, ?_, by simpa using hΩ_pc⟩
    exact hK₁_vol.trans (ENNReal.ofReal_lt_ofReal_iff hε |>.mpr (half_lt_self hε))
  have hK₁_ne : K₁.Nonempty := nonempty_iff_ne_empty.mpr hK₁_empty
  obtain ⟨r, hr_pos, hr_thick⟩ := hK₁_comp.exists_thickening_subset_open hΩ_open
    (hK₁_sub.trans hE_sub)
  let s : ℝ := r / (2 * (Real.sqrt n + 1))
  have hs_pos : 0 < s := by positivity
  have hs_diam : Real.sqrt n * s < r := by
    have hlt : Real.sqrt n < 2 * (Real.sqrt n + 1) := by linarith [Real.sqrt_nonneg n]
    calc
      Real.sqrt n * s = r * (Real.sqrt n / (2 * (Real.sqrt n + 1))) := by dsimp [s]; ring
      _ < r * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr hlt) hr_pos
      _ = r := mul_one r
  let gridCube : (Fin n → ℤ) → Set (EuclideanSpace ℝ (Fin n)) := fun a ↦
    {x | ∀ i, x i ∈ Icc ((a i : ℝ) * s) (((a i : ℝ) + 1) * s)}
  obtain ⟨R, hR_pos, hR_ball⟩ :=
    hK₁_comp.isBounded.subset_closedBall_lt (0 : ℝ) (0 : EuclideanSpace ℝ (Fin n))
  let M₁ : ℤ := Int.floor (-R / s) - 1
  let M₂ : ℤ := Int.floor (R / s) + 1
  let allBoxes : Finset (Fin n → ℤ) := Fintype.piFinset fun _ : Fin n ↦ Finset.Icc M₁ M₂
  let S : Finset (Fin n → ℤ) := allBoxes.filter fun a ↦ (K₁ ∩ gridCube a).Nonempty
  have hK₁_cov : K₁ ⊆ ⋃ a ∈ S, gridCube a := by
    intro x hx
    let a : Fin n → ℤ := fun i ↦ Int.floor (x i / s)
    have hxa : x ∈ gridCube a := fun i ↦ by
      have h1 : (a i : ℝ) ≤ x i / s := Int.floor_le _
      have h2 : x i / s < (a i : ℝ) + 1 := Int.lt_floor_add_one _
      exact ⟨(le_div_iff₀ hs_pos).mp h1, ((div_lt_iff₀ hs_pos).mp h2).le⟩
    have ha_mem : a ∈ allBoxes := by
      rw [Fintype.mem_piFinset]
      intro i
      have hxi : |x i| ≤ R := by
        have h1 : ‖x i‖ ≤ ‖x‖ := PiLp.norm_apply_le x i
        have h2 : ‖x‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hR_ball hx
        simpa [Real.norm_eq_abs] using h1.trans h2
      rw [abs_le] at hxi
      rw [Finset.mem_Icc]
      exact ⟨le_trans (sub_le_self _ zero_le_one)
          (Int.floor_mono (div_le_div_of_nonneg_right hxi.1 hs_pos.le)),
        (Int.floor_mono (div_le_div_of_nonneg_right hxi.2 hs_pos.le)).trans
          (le_add_of_nonneg_right zero_le_one)⟩
    exact mem_iUnion₂.mpr ⟨a, Finset.mem_filter.mpr ⟨ha_mem, ⟨x, hx, hxa⟩⟩, hxa⟩
  have hgrid_sub_Ω : ∀ a ∈ S, gridCube a ⊆ Ω := by
    intro a ha x hx
    obtain ⟨z, hzK, hza⟩ := (Finset.mem_filter.mp ha).2
    have hdist : dist x z < r := by
      have hsq : ‖x - z‖ ^ 2 ≤ n * s ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        calc
          ∑ i : Fin n, ‖(x - z) i‖ ^ 2 = ∑ i : Fin n, (x i - z i) ^ 2 := by simp
          _ ≤ ∑ _i : Fin n, s ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            have habs : |x i - z i| ≤ s := abs_le.mpr
              ⟨by linarith [(hx i).1, (hza i).2], by linarith [(hx i).2, (hza i).1]⟩
            nlinarith [abs_nonneg (x i - z i), sq_abs (x i - z i)]
          _ = n * s ^ 2 := by simp
      have hle : ‖x - z‖ ≤ Real.sqrt n * s := by
        calc
          ‖x - z‖ = Real.sqrt (‖x - z‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
          _ ≤ Real.sqrt (n * s ^ 2) := Real.sqrt_le_sqrt hsq
          _ = Real.sqrt n * s := by rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq hs_pos.le]
      rw [dist_eq_norm]
      exact hle.trans_lt hs_diam
    exact hr_thick (Metric.mem_thickening_iff.mpr ⟨z, hzK, hdist⟩)
  let N : ℕ := S.card
  have hcont_shrk : ContinuousAt (fun t : ℝ ↦ (N : ℝ) * (s ^ n - (s - 2 * t) ^ n)) 0 := by
    fun_prop
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ :=
    Metric.continuousAt_iff.mp hcont_shrk (ε / 4) (by positivity)
  let δ : ℝ := min (s / 4) (δ₀ / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_lt : 2 * δ < s := by
    have : δ ≤ s / 4 := min_le_left _ _
    linarith
  let lo : (Fin n → ℤ) → Fin n → ℝ := fun a i ↦ (a i : ℝ) * s + δ
  let hi : (Fin n → ℤ) → Fin n → ℝ := fun a i ↦ ((a i : ℝ) + 1) * s - δ
  have hlohi : ∀ a i, lo a i < hi a i := fun a i ↦ by dsimp [lo, hi]; linarith
  let P : (Fin n → ℤ) → Set (EuclideanSpace ℝ (Fin n)) := fun a ↦
    {x | ∀ i, x i ∈ Icc (lo a i) (hi a i)}
  have hP_sub_grid : ∀ a, P a ⊆ gridCube a := fun a x hx i ↦
    ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩
  have hP_closed : ∀ a, IsClosed (P a) := fun a ↦ by
    have heq : P a = ⋂ i : Fin n,
        (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) ⁻¹' Icc (lo a i) (hi a i) := by
      ext x; simp [P]
    rw [heq]
    exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ i)
  have hP_disj : ∀ a b : Fin n → ℤ, a ≠ b → Disjoint (P a) (P b) := by
    intro a b hab
    rw [Set.disjoint_left]
    intro x hxa hxb
    have hne : ∃ i, a i ≠ b i := by
      by_contra h; push Not at h; exact hab (funext h)
    obtain ⟨i, hi_ne⟩ := hne
    rcases lt_or_gt_of_ne hi_ne with hlt | hgt
    · have hle : (a i : ℝ) + 1 ≤ (b i : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
      have h1 : x i ≤ ((a i : ℝ) + 1) * s - δ := (hxa i).2
      have h2 : (b i : ℝ) * s + δ ≤ x i := (hxb i).1
      nlinarith
    · have hle : (b i : ℝ) + 1 ≤ (a i : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
      have h1 : x i ≤ ((b i : ℝ) + 1) * s - δ := (hxb i).2
      have h2 : (a i : ℝ) * s + δ ≤ x i := (hxa i).1
      nlinarith
  have hvol_shrk : volume (⋃ a ∈ S, gridCube a \ P a) < ENNReal.ofReal (ε / 4) := by
    have h_each : ∀ a : Fin n → ℤ,
        volume (gridCube a \ P a) = ENNReal.ofReal (s ^ n - (s - 2 * δ) ^ n) := fun a ↦ by
      rw [measure_sdiff (hP_sub_grid a) (hP_closed a).measurableSet.nullMeasurableSet]
      · have hgv : volume (gridCube a) = ENNReal.ofReal (s ^ n) := by
          rw [euclideanSpace_volume_box (fun _ ↦ measurableSet_Icc)]
          have hw : ∀ i : Fin n, ((a i : ℝ) + 1) * s - (a i : ℝ) * s = s := fun _ ↦ by ring
          simp [Real.volume_Icc, hw, ENNReal.ofReal_pow hs_pos.le]
        have hpv : volume (P a) = ENNReal.ofReal ((s - 2 * δ) ^ n) := by
          rw [euclideanSpace_volume_box (fun _ ↦ measurableSet_Icc)]
          have hwidth : ∀ i : Fin n, hi a i - lo a i = s - 2 * δ := fun i ↦ by
            dsimp [lo, hi]; ring
          simp [Real.volume_Icc, hwidth, ENNReal.ofReal_pow (by linarith : 0 ≤ s - 2 * δ)]
        rw [hgv, hpv, ← ENNReal.ofReal_sub _ (by positivity)]
      · rw [euclideanSpace_volume_box (fun _ ↦ measurableSet_Icc)]
        exact ENNReal.prod_lt_top
          (fun i _ ↦ by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top) |>.ne
    have hδ_dist : dist δ 0 < δ₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ₀_pos)
    have hlt_real : (N : ℝ) * (s ^ n - (s - 2 * δ) ^ n) < ε / 4 := by
      have hsub := hδ₀ hδ_dist
      simp only [mul_zero, sub_zero, Real.dist_eq] at hsub
      have hnn : 0 ≤ (N : ℝ) * (s ^ n - (s - 2 * δ) ^ n) := by
        refine mul_nonneg (Nat.cast_nonneg N) (sub_nonneg.mpr ?_)
        exact pow_le_pow_left₀ (by linarith) (by linarith) n
      simpa [abs_of_nonneg hnn] using hsub
    calc
      volume (⋃ a ∈ S, gridCube a \ P a) ≤ ∑ a ∈ S, volume (gridCube a \ P a) :=
        measure_biUnion_finset_le S _
      _ = (N : ℝ≥0∞) * ENNReal.ofReal (s ^ n - (s - 2 * δ) ^ n) := by
        simp_rw [h_each]
        rw [Finset.sum_const, nsmul_eq_mul]
      _ = ENNReal.ofReal ((N : ℝ) * (s ^ n - (s - 2 * δ) ^ n)) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast]
      _ < ENNReal.ofReal (ε / 4) := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hlt_real
  let η_F : ℝ := ε / (8 * ((N : ℝ) + 1) * ((n : ℝ) + 1) * (s ^ (n - 1) + 1))
  have hηF_pos : 0 < η_F := by positivity
  have hF_ex : ∀ a : Fin n → ℤ, ∀ i : Fin n, ∃ F : Set ℝ,
      F ⊆ Ioo (lo a i) (hi a i) ∧ IsCompact F ∧ Dense Fᶜ ∧
      volume (Icc (lo a i) (hi a i) \ F) < ENNReal.ofReal η_F :=
    fun a i ↦ exists_compact_nowhereDense_Ioo_volume_sdiff_lt (hlohi a i) hηF_pos
  choose F hF_sub hF_comp hF_dense hF_vol using hF_ex
  let C : (Fin n → ℤ) → Set (EuclideanSpace ℝ (Fin n)) := fun a ↦
    {x | ∀ i, x i ∈ F a i}
  have hC_sub_int : ∀ a, C a ⊆ interior (P a) := fun a ↦ by
    have hsub : C a ⊆ {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Ioo (lo a i) (hi a i)} :=
      fun x hx i ↦ hF_sub a i (hx i)
    refine hsub.trans (interior_maximal (fun x hx i ↦ Ioo_subset_Icc_self (hx i)) ?_)
    have heq : {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Ioo (lo a i) (hi a i)} =
        ⋂ i : Fin n,
          (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) ⁻¹' Ioo (lo a i) (hi a i) := by
      ext x; simp
    rw [heq]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ i)
  have hC_comp : ∀ a, IsCompact (C a) := fun a ↦ by
    let e := PiLp.homeomorph 2 (fun _ : Fin n ↦ ℝ)
    have hpre : C a = e ⁻¹' (Set.univ.pi (F a)) := by
      ext x
      exact ⟨fun h i _ ↦ h i, fun h i ↦ h i (mem_univ i)⟩
    rw [hpre]
    exact e.isCompact_preimage.mpr (isCompact_univ_pi fun i ↦ hF_comp a i)
  have hvol_cantor : volume (⋃ a ∈ S, P a \ C a) < ENNReal.ofReal (ε / 4) := by
    have h_each : ∀ a : Fin n → ℤ, volume (P a \ C a) ≤
        (n : ℝ≥0∞) * ENNReal.ofReal (η_F * s ^ (n - 1)) := fun a ↦ by
      have hsub : P a \ C a ⊆ ⋃ j : Fin n, {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈
          if i = j then Icc (lo a j) (hi a j) \ F a j else Icc (lo a i) (hi a i)} := by
        intro x ⟨hxP, hxC⟩
        have hnot : ∃ j, x j ∉ F a j := by
          by_contra h; push Not at h; exact hxC h
        obtain ⟨j, hj⟩ := hnot
        refine mem_iUnion.mpr ⟨j, fun i ↦ ?_⟩
        split_ifs with hij
        · subst hij; exact ⟨hxP i, hj⟩
        · exact hxP i
      calc
        volume (P a \ C a) ≤
            ∑ j : Fin n, volume {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈
              if i = j then Icc (lo a j) (hi a j) \ F a j else Icc (lo a i) (hi a i)} :=
          (measure_mono hsub).trans (measure_iUnion_fintype_le volume _)
        _ ≤ ∑ _j : Fin n, ENNReal.ofReal (η_F * s ^ (n - 1)) :=
            Finset.sum_le_sum fun j _ ↦ by
          rw [euclideanSpace_volume_box (fun i ↦ by
            split_ifs
            · exact measurableSet_Icc.diff (hF_comp a j).measurableSet
            · exact measurableSet_Icc)]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
          simp only [↓reduceIte]
          have hprod : ∏ i ∈ Finset.univ.erase j,
              volume (if i = j then Icc (lo a j) (hi a j) \ F a j else Icc (lo a i) (hi a i)) ≤
              ENNReal.ofReal (s ^ (n - 1)) := by
            calc
              ∏ i ∈ Finset.univ.erase j,
                  volume (if i = j then Icc (lo a j) (hi a j) \ F a j else Icc (lo a i) (hi a i))
                ≤ ∏ _i ∈ Finset.univ.erase j, ENNReal.ofReal s :=
                  Finset.prod_le_prod fun i hi ↦ by
                    have hij : i ≠ j := (Finset.mem_erase.mp hi).1
                    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij), Real.volume_Icc]
                    exact ENNReal.ofReal_le_ofReal (by dsimp [lo, hi]; linarith)
              _ = ENNReal.ofReal (s ^ (n - 1)) := by
                  rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j),
                    Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow hs_pos.le]
          rw [ENNReal.ofReal_mul hηF_pos.le]
          exact mul_le_mul' (hF_vol a j).le hprod
        _ = (n : ℝ≥0∞) * ENNReal.ofReal (η_F * s ^ (n - 1)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc
      volume (⋃ a ∈ S, P a \ C a) ≤ ∑ a ∈ S, volume (P a \ C a) :=
        measure_biUnion_finset_le S _
      _ ≤ ∑ _a ∈ S, (n : ℝ≥0∞) * ENNReal.ofReal (η_F * s ^ (n - 1)) :=
        Finset.sum_le_sum fun a _ ↦ h_each a
      _ = ENNReal.ofReal ((N : ℝ) * (n : ℝ) * (η_F * s ^ (n - 1))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        change (N : ℝ≥0∞) * ((n : ℝ≥0∞) * ENNReal.ofReal (η_F * s ^ (n - 1))) = _
        rw [← ENNReal.ofReal_natCast (n := N), ← ENNReal.ofReal_natCast (n := n),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
      _ < ENNReal.ofReal (ε / 4) := by
        rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
        have h1 : (N : ℝ) < (N : ℝ) + 1 := lt_add_one _
        have h2 : (n : ℝ) < (n : ℝ) + 1 := lt_add_one _
        have h3 : s ^ (n - 1) < s ^ (n - 1) + 1 := lt_add_one _
        calc
          (N : ℝ) * (n : ℝ) * (η_F * s ^ (n - 1))
            ≤ ((N : ℝ) + 1) * ((n : ℝ) + 1) *
              ((ε / (8 * ((N : ℝ) + 1) * ((n : ℝ) + 1) * (s ^ (n - 1) + 1))) *
                (s ^ (n - 1) + 1)) := by gcongr
          _ = ε / 8 := by
            have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
            have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
            have hs1 : s ^ (n - 1) + 1 ≠ 0 := by positivity
            field_simp [hN1, hn1, hs1]
          _ < ε / 4 := by linarith
  let U_C : Set (EuclideanSpace ℝ (Fin n)) := ⋃ a ∈ S, C a
  have hUC_comp : IsCompact U_C := S.isCompact_biUnion fun a _ ↦ hC_comp a
  let K : Set (EuclideanSpace ℝ (Fin n)) := K₁ ∩ U_C
  have hK_sub : K ⊆ E := inter_subset_left.trans hK₁_sub
  have hK_comp : IsCompact K := hK₁_comp.inter_right hUC_comp.isClosed
  have hK_vol : volume (E \ K) < ENNReal.ofReal ε := by
    have hsub : E \ K ⊆
        (E \ K₁) ∪ ((⋃ a ∈ S, gridCube a \ P a) ∪ (⋃ a ∈ S, P a \ C a)) := by
      intro x ⟨hxE, hxK⟩
      by_cases hxK₁ : x ∈ K₁
      · right
        have hxUC : x ∉ U_C := fun h ↦ hxK ⟨hxK₁, h⟩
        obtain ⟨a, haS, hxa⟩ := mem_iUnion₂.mp (hK₁_cov hxK₁)
        by_cases hxPa : x ∈ P a
        · exact Or.inr (mem_iUnion₂.mpr
            ⟨a, haS, hxPa, fun hCa ↦ hxUC (mem_iUnion₂.mpr ⟨a, haS, hCa⟩)⟩)
        · exact Or.inl (mem_iUnion₂.mpr ⟨a, haS, hxa, hxPa⟩)
      · exact Or.inl ⟨hxE, hxK₁⟩
    calc
      volume (E \ K) ≤ volume (E \ K₁) +
          (volume (⋃ a ∈ S, gridCube a \ P a) + volume (⋃ a ∈ S, P a \ C a)) :=
        (measure_mono hsub).trans
          ((measure_union_le _ _).trans (add_le_add_right (measure_union_le _ _) _))
      _ < ENNReal.ofReal (ε / 2) + (ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4)) :=
        ENNReal.add_lt_add hK₁_vol (ENNReal.add_lt_add hvol_shrk hvol_cantor)
      _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring
  have hΩ_sdiff_UC : IsPathConnected (Ω \ U_C) :=
    isPathConnected_sdiff_biUnion hΩ_pc P C S
      (fun a ha ↦ (hP_sub_grid a).trans (hgrid_sub_Ω a ha))
      (fun a _ ↦ hP_closed a)
      (fun a _ ↦ hC_sub_int a)
      (fun a _ ↦ isPathConnected_box_sdiff_product hn (hlohi a) (hF_dense a))
      (fun a _ b _ hab ↦ hP_disj a b hab)
  refine ⟨K, hK_sub, hK_comp, hK_vol, ?_⟩
  obtain ⟨p₀, hp₀⟩ := hΩ_sdiff_UC.nonempty
  have hsub_compl : Ω \ U_C ⊆ Ω \ K := sdiff_subset_sdiff_right inter_subset_right
  refine ⟨p₀, hsub_compl hp₀, fun {q} hq ↦ ?_⟩
  by_cases hq_UC : q ∈ U_C
  · obtain ⟨a, haS, hqa⟩ := mem_iUnion₂.mp hq_UC
    obtain ⟨p, hp_PC, γ, hγ⟩ :=
      exists_path_to_box_sdiff_product hn (hF_sub a) (hF_dense a) hqa
    have hp_mem : p ∈ Ω \ U_C := by
      refine ⟨hgrid_sub_Ω a haS (hP_sub_grid a hp_PC.1), ?_⟩
      rw [mem_iUnion₂]; rintro ⟨b, hbS, hpb⟩
      by_cases hab : a = b
      · subst hab; exact hp_PC.2 hpb
      · exact (hP_disj a b hab).le_bot ⟨hp_PC.1, interior_subset (hC_sub_int b hpb)⟩
    have hjoin_qp : JoinedIn (Ω \ K) q p := by
      refine ⟨γ, fun t ↦ ?_⟩
      by_cases ht0 : (t : ℝ) = 0
      · have h0 : γ t = q := by
          have : t = 0 := Subtype.ext ht0
          rw [this, γ.source]
        rw [h0]; exact hq
      · have hgt := hγ t ht0
        refine hsub_compl ⟨hgrid_sub_Ω a haS (hP_sub_grid a hgt.1), ?_⟩
        rw [mem_iUnion₂]; rintro ⟨b, hbS, htb⟩
        by_cases hab : a = b
        · subst hab; exact hgt.2 htb
        · exact (hP_disj a b hab).le_bot ⟨hgt.1, interior_subset (hC_sub_int b htb)⟩
    exact ((hΩ_sdiff_UC.joinedIn p₀ hp₀ p hp_mem).mono hsub_compl).trans hjoin_qp.symm
  · exact (hΩ_sdiff_UC.joinedIn p₀ hp₀ q ⟨hq.1, hq_UC⟩).mono hsub_compl

/-- Connectedness corollary of
`EuclideanSpace.exists_isCompact_measure_sdiff_lt_isPathConnected`. -/
theorem exists_isCompact_measure_sdiff_lt_isConnected {n : ℕ} (hn : 2 ≤ n)
    {Ω E : Set (EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    (hE_sub : E ⊆ Ω) (hE_meas : MeasurableSet E) (hE_fin : volume E ≠ ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K ⊆ E, IsCompact K ∧ volume (E \ K) < ENNReal.ofReal ε ∧ IsConnected (Ω \ K) := by
  obtain ⟨K, hKE, hKc, hvol, hpc⟩ :=
    exists_isCompact_measure_sdiff_lt_isPathConnected hn hΩ_open hΩ_conn hE_sub hE_meas hE_fin hε
  exact ⟨K, hKE, hKc, hvol, hpc.isConnected⟩

/-- Sharpness witness for the finite-measure hypothesis `volume E ≠ ⊤`: on `ℝ^n` (`1 ≤ n`),
no compact subset `K` can satisfy `volume (univ \ K) < ENNReal.ofReal ε`. -/
theorem not_exists_isCompact_measure_sdiff_lt_univ {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} :
    ¬ ∃ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K ∧
        volume ((univ : Set (EuclideanSpace ℝ (Fin n))) \ K) < ENNReal.ofReal ε := by
  rintro ⟨K, hKc, hlt⟩
  have hK_fin : volume K < ⊤ := hKc.measure_lt_top
  have huniv_top : volume (univ : Set (EuclideanSpace ℝ (Fin n))) = ⊤ := by
    rw [eq_top_iff]
    refine le_of_forall_lt fun c hc ↦ ?_
    obtain ⟨M, hM⟩ := exists_nat_gt c.toReal
    have hM1 : (1 : ℝ) ≤ (M + 1 : ℕ) := by norm_cast; omega
    let B : Set (EuclideanSpace ℝ (Fin n)) :=
      {x | ∀ i : Fin n, x i ∈ Icc (0 : ℝ) ((M + 1 : ℕ) : ℝ)}
    have hB_vol : volume B = ENNReal.ofReal (((M + 1 : ℕ) : ℝ) ^ n) := by
      rw [euclideanSpace_volume_box (fun _ ↦ measurableSet_Icc)]
      simp only [Nat.cast_add, Nat.cast_one, Real.volume_Icc, sub_zero, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
      rw [← ENNReal.ofReal_pow (by positivity)]
    have hc_lt : c < volume B := by
      rw [hB_vol]
      calc
        c = ENNReal.ofReal c.toReal := (ENNReal.ofReal_toReal hc.ne).symm
        _ < ENNReal.ofReal ((M + 1 : ℕ) : ℝ) := by
          rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
          push_cast
          linarith
        _ ≤ ENNReal.ofReal (((M + 1 : ℕ) : ℝ) ^ n) := by
          rw [ENNReal.ofReal_le_ofReal_iff (by positivity)]
          exact le_self_pow₀ hM1 (by omega)
    exact hc_lt.trans_le (measure_mono (subset_univ B))
  have hdiff : volume ((univ : Set (EuclideanSpace ℝ (Fin n))) \ K) = ⊤ := by
    rw [measure_sdiff (subset_univ _) hKc.nullMeasurableSet hK_fin.ne, huniv_top]
    simp [hK_fin.ne]
  rw [hdiff] at hlt
  simp at hlt

end EuclideanSpace

/-- Dimension-`1` sharpness counterexample: any nonempty compact subset `K ⊆ (0, 1)` disconnects
`(0, 1)`. -/
theorem Real.not_isConnected_Ioo_sdiff_of_isCompact_nonempty {K : Set ℝ}
    (hK_sub : K ⊆ Ioo (0 : ℝ) 1) (hKc : IsCompact K) (hKne : K.Nonempty) :
    ¬ IsConnected (Ioo (0 : ℝ) 1 \ K) := by
  intro hconn
  let c₁ : ℝ := sInf K
  let c₂ : ℝ := sSup K
  have hc₁_mem : c₁ ∈ K := hKc.isClosed.csInf_mem hKne hKc.bddBelow
  have hc₂_mem : c₂ ∈ K := hKc.isClosed.csSup_mem hKne hKc.bddAbove
  have hc₁_Ioo : c₁ ∈ Ioo (0 : ℝ) 1 := hK_sub hc₁_mem
  have hc₂_Ioo : c₂ ∈ Ioo (0 : ℝ) 1 := hK_sub hc₂_mem
  have hc₁₂ : c₁ ≤ c₂ := csInf_le_csSup hKne hKc.bddBelow hKc.bddAbove
  have hsub : Ioo (0 : ℝ) 1 \ K ⊆ Iio c₁ ∪ Ioi c₁ := fun x ⟨_, hxK⟩ ↦ by
    rcases lt_trichotomy x c₁ with h | rfl | h
    · exact Or.inl h
    · exact (hxK hc₁_mem).elim
    · exact Or.inr h
  have h1_mem : c₁ / 2 ∈ Ioo (0 : ℝ) 1 \ K := by
    refine ⟨⟨by linarith [hc₁_Ioo.1], by linarith [hc₁_Ioo.2]⟩, fun hmem ↦ ?_⟩
    exact (by linarith [hc₁_Ioo.1] : c₁ / 2 < c₁).not_ge (csInf_le hKc.bddBelow hmem)
  have h2_mem : (c₂ + 1) / 2 ∈ Ioo (0 : ℝ) 1 \ K := by
    refine ⟨⟨by linarith [hc₁_Ioo.1, hc₁₂], by linarith [hc₂_Ioo.2]⟩, ?_⟩
    intro hmem
    exact (by linarith [hc₂_Ioo.2] : c₂ < (c₂ + 1) / 2).not_ge (le_csSup hKc.bddAbove hmem)
  have hdisj : Ioo (0 : ℝ) 1 \ K ∩ (Iio c₁ ∩ Ioi c₁) = ∅ := by
    ext x
    simp only [mem_inter_iff, mem_Iio, mem_Ioi, mem_empty_iff_false, iff_false, not_and]
    intro _ h1 h2; linarith
  rcases isPreconnected_iff_subset_of_disjoint.mp hconn.isPreconnected (Iio c₁) (Ioi c₁)
      isOpen_Iio isOpen_Ioi hsub hdisj with hL | hR
  · exact (by linarith [hc₁₂, hc₂_Ioo.2] : ¬ (c₂ + 1) / 2 < c₁) (hL h2_mem)
  · exact (by linarith [hc₁_Ioo.1] : ¬ c₁ < c₁ / 2) (hR h1_mem)

/-- Failure of `EuclideanSpace.exists_isCompact_measure_sdiff_lt_isConnected` in dimension `n = 1`:
on the connected open interval `Ω = {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Ioo 0 1}` with
`E = Ω` and `ε = 1 / 2`, no compact subset `K ⊆ E` satisfies both
`volume (E \ K) < ENNReal.ofReal (1 / 2)` and `IsConnected (Ω \ K)`. -/
theorem EuclideanSpace.not_exists_isCompact_measure_sdiff_lt_isConnected_dim_one :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Ioo (0 : ℝ) 1}
    IsOpen Ω ∧ IsConnected Ω ∧ MeasureTheory.volume Ω ≠ ⊤ ∧
      ¬ ∃ K ⊆ Ω, IsCompact K ∧ MeasureTheory.volume (Ω \ K) < ENNReal.ofReal (1 / 2) ∧
        IsConnected (Ω \ K) := by
  classical
  open scoped ENNReal in
  intro Ω
  let e : EuclideanSpace ℝ (Fin 1) ≃ₜ ℝ :=
    (PiLp.homeomorph 2 (fun _ : Fin 1 ↦ ℝ)).trans (Homeomorph.funUnique (Fin 1) ℝ)
  have hΩ_pre : Ω = e ⁻¹' Ioo (0 : ℝ) 1 := by
    ext x; rfl
  have hΩ_open : IsOpen Ω := hΩ_pre ▸ isOpen_Ioo.preimage e.continuous
  have hΩ_conn : IsConnected Ω := by
    have hΩ_img : Ω = e.symm '' Ioo (0 : ℝ) 1 := by
      ext x
      simp only [Ω, mem_ofPred_eq, mem_image]
      constructor
      · intro hx
        exact ⟨e x, hx, e.symm_apply_apply x⟩
      · rintro ⟨y, hy, rfl⟩
        exact hy
    rw [hΩ_img]
    exact (isConnected_Ioo zero_lt_one).image _ e.symm.continuous.continuousOn
  have hΩ_vol : MeasureTheory.volume Ω = 1 := by
    rw [← (PiLp.volume_preserving_toLp (Fin 1)).measure_preimage
      hΩ_open.measurableSet.nullMeasurableSet]
    have hpre : (@WithLp.toLp 2 (Fin 1 → ℝ)) ⁻¹' Ω =
        Set.univ.pi (fun _ : Fin 1 ↦ Ioo (0 : ℝ) 1) := by
      ext f; simp [Ω, Fin.forall_fin_one]
    rw [hpre, MeasureTheory.volume_pi_pi]
    simp [Real.volume_Ioo]
  refine ⟨hΩ_open, hΩ_conn, by rw [hΩ_vol]; simp, ?_⟩
  rintro ⟨K, hK_sub, hKc, hvol, hconn⟩
  have hKne : K.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, sdiff_empty, hΩ_vol] at hvol
    have hle : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 / 2) := hvol.le
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
    linarith
  let K₁ : Set ℝ := e '' K
  have hK₁_sub : K₁ ⊆ Ioo (0 : ℝ) 1 := by
    rintro _ ⟨x, hx, rfl⟩
    exact hK_sub hx
  have hK₁_comp : IsCompact K₁ := hKc.image e.continuous
  have hK₁_ne : K₁.Nonempty := hKne.image e
  have he_diff : Ioo (0 : ℝ) 1 \ K₁ = e '' (Ω \ K) := by
    ext y
    constructor
    · rintro ⟨hy, hyK⟩
      refine ⟨e.symm y, ⟨?_, fun hxK ↦ hyK ⟨e.symm y, hxK, e.apply_symm_apply y⟩⟩,
        e.apply_symm_apply y⟩
      exact hy
    · rintro ⟨x, ⟨hxΩ, hxK⟩, rfl⟩
      exact ⟨hxΩ, fun ⟨z, hzK, hzx⟩ ↦ hxK (e.injective hzx ▸ hzK)⟩
  have hconn₁ : IsConnected (Ioo (0 : ℝ) 1 \ K₁) := by
    rw [he_diff]
    exact hconn.image e e.continuous.continuousOn
  exact Real.not_isConnected_Ioo_sdiff_of_isCompact_nonempty hK₁_sub hK₁_comp hK₁_ne hconn₁

end
