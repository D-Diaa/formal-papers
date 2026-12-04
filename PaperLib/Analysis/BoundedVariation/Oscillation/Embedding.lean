module

public import PaperLib.Analysis.BoundedVariation.Oscillation.Basic
public import PaperLib.Analysis.BoundedVariation.PVariation.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.Holder

import PaperLib.Analysis.BoundedVariation.PVariation.Calculus
import PaperLib.Analysis.BoundedVariation.PVariation.Regulated

/-!
# Quantitative Wiener $(1/\alpha)$-Variation and Hölder Embeddings into $H^{\alpha, 1}$

Multi-scale integrated essential oscillation bounds and quantitative embeddings of Wiener
$(1/\alpha)$-variation (`0 < α ≤ 1`), classical bounded variation (`α = 1`), and $\alpha$-Hölder
maps on measurable subsets of compact intervals (including `[a, b]` and `[a, b)`) into Keller's
oscillation space $H^{\alpha, 1}_{\varepsilon_0}(s, \mathrm{volume})$ for arbitrary normed additive
commutative groups.

## Main declarations

- `HasFinitePVariationOn.eIntegratedEssOsc_le`, `HasFinitePVariationOn.eOscHolderSeminorm_le`,
  `HasFinitePVariationOn.oscHolderSeminorm_le`: multi-scale integrated oscillation and Keller
  seminorm bounds from $(1/\alpha)$-variation on measurable subsets of `[a, b]`.
- `HasFinitePVariationOn.memOscHolder`, `HasFinitePVariationOn.memOscHolder_Icc`,
  `HasFinitePVariationOn.memOscHolder_Ico`, `HasFinitePVariationOn.oscHolderSeminorm_Icc_le`,
  `HasFinitePVariationOn.oscHolderSeminorm_Icc_le_of_sub_le_one`,
  `HasFinitePVariationOn.oscHolderSeminorm_Icc_zero_one_le`,
  `HasFinitePVariationOn.oscHolderSeminorm_one_Icc_le`: quantitative $(1/\alpha)$-variation
  embeddings and scale-invariant seminorm bounds on compact and half-open intervals.
- `BoundedVariationOn.memOscHolder_one_Icc`, `BoundedVariationOn.oscHolderSeminorm_one_Icc_le`:
  classical bounded-variation specialization at `α = 1`.
- `HolderOnWith.memOscHolder_Icc`, `HolderOnWith.oscHolderSeminorm_Icc_le`: quantitative
  embedding of `(C, r)`-Hölder maps (`0 < r ≤ 1`) into $H^{r, 1}_{\varepsilon_0}([a, b],
  \mathrm{volume})$.
-/

public section

open Filter Set
open scoped ENNReal NNReal Topology

/-! ### Quantitative $(1/\alpha)$-variation and Hölder embeddings -/

section PVariationEmbedding
open MeasureTheory

private lemma rpow_le_linear_of_sub_one {β A u : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hA : 0 < A)
    (hu : 0 ≤ u) : u ^ β ≤ (1 - β) * A ^ β + β * A ^ (β - 1) * u := by
  rcases eq_or_lt_of_le hβ0 with rfl | hβ_pos; · simp
  rcases eq_or_lt_of_le hβ1 with rfl | hβ_lt; · simp
  have hgm := Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr hβ1) hβ0 hA.le hu (by ring)
  have hmul := mul_le_mul_of_nonneg_left hgm (Real.rpow_pos_of_pos hA (β - 1)).le
  have h1 : A ^ (β - 1) * (A ^ (1 - β) * u ^ β) = u ^ β := by
    rw [← mul_assoc, ← Real.rpow_add hA, sub_add_sub_cancel, sub_self, Real.rpow_zero, one_mul]
  have hA1 : A ^ (β - 1) * A = A ^ β := by rw [← Real.rpow_add_one hA.ne' (β - 1), sub_add_cancel]
  calc u ^ β = A ^ (β - 1) * (A ^ (1 - β) * u ^ β) := h1.symm
    _ ≤ A ^ (β - 1) * ((1 - β) * A + β * u) := hmul
    _ = (1 - β) * (A ^ (β - 1) * A) + β * A ^ (β - 1) * u := by ring
    _ = (1 - β) * A ^ β + β * A ^ (β - 1) * u := by rw [hA1]

private lemma ePVariationOn_sum_le_of_pairwise_le {E : Type*} [PseudoEMetricSpace E] {p : ℝ}
    (f : ℝ → E) {s : Set ℝ} (N : ℕ) (T : ℕ → Set ℝ) (hTs : ∀ k < N, T k ⊆ s)
    (hord : ∀ k₁ k₂, k₁ < k₂ → k₂ < N → ∀ y₁ ∈ T k₁, ∀ y₂ ∈ T k₂, y₁ ≤ y₂) :
    (∑ k ∈ Finset.range N, ePVariationOn p f (T k)) ≤ ePVariationOn p f s := by
  suffices hind : ∀ m ≤ N,
      (∑ k ∈ Finset.range m, ePVariationOn p f (T k)) ≤ ePVariationOn p f (⋃ k < m, T k) from
    (hind N le_rfl).trans (ePVariationOn.mono f (iUnion₂_subset hTs))
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hsep : ∀ x ∈ ⋃ k < m, T k, ∀ y ∈ T m, x ≤ y := fun x hx y hy ↦ by
      obtain ⟨k, hk_mem⟩ := mem_iUnion.mp hx; obtain ⟨hk_lt, hxk⟩ := mem_iUnion.mp hk_mem
      exact hord k m hk_lt hm x hxk y hy
    have hih : (∑ k ∈ Finset.range m, ePVariationOn p f (T k)) + ePVariationOn p f (T m) ≤
        ePVariationOn p f (⋃ k < m, T k) + ePVariationOn p f (T m) := by
      gcongr; exact ih (Nat.le_of_succ_le hm)
    refine hih.trans ((ePVariationOn.add_le_union f hsep).trans ?_)
    refine ePVariationOn.mono f fun x hx ↦ ?_
    rcases hx with hx | hx
    · obtain ⟨k, hk_mem⟩ := mem_iUnion.mp hx; obtain ⟨hk_lt, hxk⟩ := mem_iUnion.mp hk_mem
      exact mem_iUnion₂.mpr ⟨k, Nat.lt_succ_of_lt hk_lt, hxk⟩
    · exact mem_iUnion₂.mpr ⟨m, Nat.lt_succ_self m, hx⟩

private lemma setLIntegral_Ico_add_right_eq (g : ℝ → ℝ≥0∞) (c L : ℝ) :
    (∫⁻ x in Ico c (c + L), g x) = ∫⁻ t in Ico 0 L, g (c + t) := by
  rw [← lintegral_indicator measurableSet_Ico, ← lintegral_indicator measurableSet_Ico,
    ← lintegral_add_left_eq_self (fun x ↦ (Ico c (c + L)).indicator g x) c]
  congr 1 with t
  by_cases ht : t ∈ Ico 0 L
  · simp [ht, show c + t ∈ Ico c (c + L) from ⟨by linarith [ht.1], by linarith [ht.2]⟩]
  · simp [ht, show c + t ∉ Ico c (c + L) from fun h ↦ ht ⟨by linarith [h.1], by linarith [h.2]⟩]

private lemma setLIntegral_eq_lintegral_sum_indicator {a b L : ℝ} (hL : 0 < L) {s : Set ℝ}
    (hsub : s ⊆ Icc a b) (hs : MeasurableSet s) (g : ℝ → ℝ≥0∞)
    (hg_meas : ∀ k < Nat.floor ((b - a) / L) + 1,
      Measurable fun t ↦ s.indicator g (a + L * (k : ℝ) + t)) :
    (∫⁻ x in s, g x) = ∫⁻ t in Ico 0 L,
      ∑ k ∈ Finset.range (Nat.floor ((b - a) / L) + 1),
        s.indicator g (a + L * (k : ℝ) + t) := by
  let N : ℕ := Nat.floor ((b - a) / L) + 1
  have hba_lt : b - a < L * (N : ℝ) := by
    have hN_gt : (b - a) / L < (N : ℝ) := by
      dsimp [N]; exact_mod_cast Nat.lt_floor_add_one ((b - a) / L)
    linarith [(div_lt_iff₀ hL).mp hN_gt]
  let I : ℕ → Set ℝ := fun k ↦ Ico (a + L * (k : ℝ)) (a + L * ((k : ℝ) + 1))
  have hI_disj : (↑(Finset.range N) : Set ℕ).PairwiseDisjoint I := fun i _ j _ hij ↦ by
    rw [Function.onFun, Set.disjoint_iff]; rintro x ⟨hxi, hxj⟩
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hle : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      linarith [hxi.2, hxj.1, show a + L * ((i : ℝ) + 1) ≤ a + L * (j : ℝ) by nlinarith]
    · have hle : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      linarith [hxj.2, hxi.1, show a + L * ((j : ℝ) + 1) ≤ a + L * (i : ℝ) by nlinarith]
  have hs_cov : s ⊆ ⋃ k ∈ Finset.range N, I k := fun x hx ↦ by
    have hx_icc := hsub hx
    let k := Nat.floor ((x - a) / L)
    have hk_le : (k : ℝ) ≤ (x - a) / L := Nat.floor_le (div_nonneg (by linarith [hx_icc.1]) hL.le)
    have hkN : k < N := by
      by_contra hge
      have hNk : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast not_lt.mp hge
      linarith [(le_div_iff₀ hL).mp (hNk.trans hk_le), hx_icc.2]
    exact mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr hkN, by linarith [(le_div_iff₀ hL).mp hk_le],
      by linarith [(div_lt_iff₀ hL).mp (Nat.lt_floor_add_one ((x - a) / L))]⟩
  calc ∫⁻ x in s, g x = ∫⁻ x in ⋃ k ∈ Finset.range N, I k, s.indicator g x := by
        rw [← lintegral_indicator hs g,
          ← lintegral_indicator (Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_Ico),
          Set.indicator_indicator, inter_eq_right.mpr hs_cov]
    _ = ∑ k ∈ Finset.range N, ∫⁻ t in Ico 0 L, s.indicator g (a + L * (k : ℝ) + t) :=
        (lintegral_biUnion_finset hI_disj (fun _ _ ↦ measurableSet_Ico) _).trans
          (Finset.sum_congr rfl fun k _ ↦ by
            dsimp [I]
            rw [show a + L * ((k : ℝ) + 1) = (a + L * (k : ℝ)) + L by ring,
              setLIntegral_Ico_add_right_eq])
    _ = ∫⁻ t in Ico 0 L, ∑ k ∈ Finset.range N, s.indicator g (a + L * (k : ℝ) + t) :=
        (lintegral_finsetSum' _ fun k hk ↦ (hg_meas k (Finset.mem_range.mp hk)).aemeasurable).symm

/-- **Multi-scale integrated oscillation bound from $(1/\alpha)$-variation.** For `0 < α ≤ 1`,
`0 < ε`, a Lebesgue measurable subset `s ⊆ Set.Icc a b`, and any extended pseudometric space `E`,
if `f : ℝ → E` has finite `(1 / α)`-variation on `s`, then
`eIntegratedEssOsc f s ε volume ≤ ENNReal.ofReal ((2 * ε) ^ α * (volume.real s) ^ (1 - α) *
pVariationSeminorm (1 / α) f s)`. -/
theorem HasFinitePVariationOn.eIntegratedEssOsc_le {E : Type*} [PseudoEMetricSpace E] {α : ℝ}
    {a b : ℝ} {s : Set ℝ} {ε : ℝ} {f : ℝ → E} (hf : HasFinitePVariationOn (1 / α) f s)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hsub : s ⊆ Icc a b) (hs : MeasurableSet s) (hε : 0 < ε) :
    eIntegratedEssOsc f s ε volume ≤
      ENNReal.ofReal ((2 * ε) ^ α * (volume.real s) ^ (1 - α) *
        pVariationSeminorm (1 / α) f s) := by
  have hp_pos : 0 < 1 / α := one_div_pos.mpr hα0
  have h2ε : 0 < 2 * ε := by positivity
  by_cases hvol0 : volume s = 0
  · simp [eIntegratedEssOsc_def, Measure.restrict_eq_zero.mpr hvol0]
  have hvol_top : volume s ≠ ⊤ := ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono hsub)
  have hvol_pos : 0 < volume.real s := ENNReal.toReal_pos hvol0 hvol_top
  let N : ℕ := Nat.floor ((b - a) / (2 * ε)) + 1
  have hdecomp := fun (g : ℝ → ℝ≥0∞) hg ↦ setLIntegral_eq_lintegral_sum_indicator h2ε hsub hs g hg
  let osc : ℝ → ℝ≥0∞ := fun x ↦ localEssOsc f s ε x volume
  let V := pVariationSeminorm (1 / α) f s
  have hV0 : 0 ≤ V := pVariationSeminorm_nonneg (1 / α) f s
  let c : ℝ → ℝ := fun t ↦ ∑ k ∈ Finset.range N,
    s.indicator (fun _ ↦ (1 : ℝ)) (a + 2 * ε * (k : ℝ) + t)
  have hc0 : ∀ t, 0 ≤ c t := fun _ ↦ Finset.sum_nonneg fun _ _ ↦
    Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hpt_sum : ∀ t : ℝ, (∑ k ∈ Finset.range N, s.indicator osc (a + 2 * ε * (k : ℝ) + t)) ≤
      ENNReal.ofReal (c t ^ (1 - α) * V) := fun t ↦ by
    classical
    let xk : ℕ → ℝ := fun k ↦ a + 2 * ε * (k : ℝ) + t
    let F : Finset ℕ := (Finset.range N).filter fun k ↦ xk k ∈ s
    let T : ℕ → Set ℝ := fun k ↦ if xk k ∈ s then Metric.ball (xk k) ε ∩ s else ∅
    let v : ℕ → ℝ := fun k ↦ (ePVariationOn (1 / α) f (T k)).toReal
    have hv0 : ∀ k ∈ F, 0 ≤ v k := fun _ _ ↦ ENNReal.toReal_nonneg
    have hTs : ∀ k < N, T k ⊆ s := fun k _ ↦ by
      dsimp [T]; split_ifs <;> [exact inter_subset_right; exact empty_subset s]
    have hosc_k : ∀ k ∈ F, osc (xk k) ≤ ENNReal.ofReal (v k ^ α) := fun k hk ↦ by
      have hk_pair := Finset.mem_filter.mp hk
      have hTk : T k = Metric.ball (xk k) ε ∩ s := by simp [T, hk_pair.2]
      have hfT : HasFinitePVariationOn (1 / α) f (T k) :=
        hf.mono (hTs k (Finset.mem_range.mp hk_pair.1))
      refine localEssOsc_le_of_forall_edist_le hs fun y₁ hy₁ y₂ hy₂ ↦ ?_
      rw [← hTk] at hy₁ hy₂
      have hpow := ENNReal.rpow_le_rpow
        (edist_rpow_le_ePVariationOn (p := 1 / α) (f := f) hy₁ hy₂) hα0.le
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hα0.ne', ENNReal.rpow_one,
        ← ENNReal.ofReal_toReal (hasFinitePVariationOn_iff.mp hfT),
        ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hα0.le] at hpow
      exact hpow
    have hsum_F : (∑ k ∈ Finset.range N, s.indicator osc (xk k)) = ∑ k ∈ F, osc (xk k) := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hks : xk k ∈ s <;> simp [hks]
    have hcard_c : (F.card : ℝ) = c t := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; by_cases hks : xk k ∈ s <;> simp [xk, hks]
    have hord : ∀ k₁ k₂, k₁ < k₂ → k₂ < N → ∀ y₁ ∈ T k₁, ∀ y₂ ∈ T k₂, y₁ ≤ y₂ := by
      intro k₁ k₂ hk12 _ y₁ hy₁ y₂ hy₂; dsimp [T] at hy₁ hy₂
      split_ifs at hy₁; swap; · simp at hy₁
      split_ifs at hy₂; swap; · simp at hy₂
      have hb1 := hy₁.1; have hb2 := hy₂.1
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hb1 hb2
      have hk_le : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk12
      linarith [hb1.2, hb2.1, show xk k₁ + ε ≤ xk k₂ - ε by dsimp [xk]; nlinarith]
    have hv_sum_le : (∑ k ∈ F, v k) ≤ (ePVariationOn (1 / α) f s).toReal := by
      rw [← ENNReal.toReal_sum fun k hk ↦ hasFinitePVariationOn_iff.mp
        (hf.mono (hTs k (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)))]
      exact ENNReal.toReal_mono (hasFinitePVariationOn_iff.mp hf)
        ((Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans
          (ePVariationOn_sum_le_of_pairwise_le f N T hTs hord))
    have hv_rpow_le : (∑ k ∈ F, v k) ^ α ≤ V := by
      rw [← pVariationSeminorm_rpow hp_pos f s] at hv_sum_le
      exact (Real.rpow_le_rpow (Finset.sum_nonneg hv0) hv_sum_le hα0.le).trans_eq
        (by rw [← Real.rpow_mul hV0, one_div_mul_cancel hα0.ne', Real.rpow_one])
    have hsum_rpow : (∑ k ∈ F, v k ^ α) ≤ (F.card : ℝ) ^ (1 - α) * (∑ k ∈ F, v k) ^ α := by
      have hp1 : 1 ≤ 1 / α := (one_le_div hα0).mpr hα1
      have hmi := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (s := F) (f := fun k ↦ v k ^ α)
        hp1 fun k hk ↦ Real.rpow_nonneg (hv0 k hk) α
      have hrpow_id : ∀ k ∈ F, (v k ^ α) ^ (1 / α) = v k := fun k hk ↦ by
        rw [← Real.rpow_mul (hv0 k hk), mul_one_div_cancel hα0.ne', Real.rpow_one]
      rw [Finset.sum_congr rfl hrpow_id] at hmi
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (Finset.sum_nonneg fun k hk ↦
        Real.rpow_nonneg (hv0 k hk) α) _) hmi hα0.le
      rw [← Real.rpow_mul (Finset.sum_nonneg fun k hk ↦ Real.rpow_nonneg (hv0 k hk) α),
        one_div_mul_cancel hα0.ne', Real.rpow_one,
        Real.mul_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          (Finset.sum_nonneg hv0),
        ← Real.rpow_mul (Nat.cast_nonneg _), show (1 / α - 1) * α = 1 - α by field_simp] at hpow
      exact hpow
    calc ∑ k ∈ Finset.range N, s.indicator osc (xk k)
        ≤ ENNReal.ofReal (∑ k ∈ F, v k ^ α) :=
          (hsum_F.trans_le (Finset.sum_le_sum hosc_k)).trans_eq
            (ENNReal.ofReal_sum_of_nonneg fun k hk ↦ Real.rpow_nonneg (hv0 k hk) α).symm
      _ ≤ ENNReal.ofReal (c t ^ (1 - α) * V) := by
          rw [← hcard_c]
          exact ENNReal.ofReal_le_ofReal (hsum_rpow.trans
            (mul_le_mul_of_nonneg_left hv_rpow_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)))
  let A := volume.real s / (2 * ε)
  have hA : 0 < A := div_pos hvol_pos h2ε
  have ha1_nonneg : 0 ≤ α * A ^ (1 - α) * V := by positivity
  have ha2_nonneg : 0 ≤ (1 - α) * A ^ (-α) * V :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hα1) (Real.rpow_nonneg hA.le _)) hV0
  have hlin : ∀ t : ℝ, ENNReal.ofReal (c t ^ (1 - α) * V) ≤
      ENNReal.ofReal (α * A ^ (1 - α) * V) + ENNReal.ofReal ((1 - α) * A ^ (-α) * V) *
        ∑ k ∈ Finset.range N, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (a + 2 * ε * (k : ℝ) + t) := by
    intro t
    have h1 := rpow_le_linear_of_sub_one (sub_nonneg.mpr hα1) (by linarith) hA (hc0 t)
    rw [sub_sub_cancel, show 1 - α - 1 = -α by ring] at h1
    have hc_enn : ENNReal.ofReal (c t) = ∑ k ∈ Finset.range N,
        s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (a + 2 * ε * (k : ℝ) + t) := by
      dsimp [c]
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hks : a + 2 * ε * (k : ℝ) + t ∈ s <;> simp [hks]
    have hmul : c t ^ (1 - α) * V ≤ (α * A ^ (1 - α) * V) + ((1 - α) * A ^ (-α) * V) * c t := by
      linarith [mul_le_mul_of_nonneg_right h1 hV0]
    exact (ENNReal.ofReal_le_ofReal hmul).trans_eq (by
      rw [ENNReal.ofReal_add ha1_nonneg (mul_nonneg ha2_nonneg (hc0 t)),
        ENNReal.ofReal_mul ha2_nonneg, hc_enn])
  have halg : (α * A ^ (1 - α) * V) * (2 * ε) + ((1 - α) * A ^ (-α) * V) * volume.real s =
      (2 * ε) ^ α * (volume.real s) ^ (1 - α) * V := by
    have hterm1 : A ^ (1 - α) * (2 * ε) = (2 * ε) ^ α * (volume.real s) ^ (1 - α) := by
      dsimp [A]
      rw [Real.div_rpow hvol_pos.le h2ε.le, div_eq_mul_inv, ← Real.rpow_neg h2ε.le, mul_assoc,
        ← Real.rpow_add_one h2ε.ne' (-(1 - α)), show -(1 - α) + 1 = α by ring, mul_comm]
    have hterm2 : A ^ (-α) * volume.real s = (2 * ε) ^ α * (volume.real s) ^ (1 - α) := by
      dsimp [A]
      rw [Real.div_rpow hvol_pos.le h2ε.le (-α), div_eq_mul_inv, ← Real.rpow_neg h2ε.le, neg_neg,
        mul_right_comm, ← Real.rpow_add_one hvol_pos.ne' (-α), show -α + 1 = 1 - α by ring,
        mul_comm]
    calc (α * A ^ (1 - α) * V) * (2 * ε) + ((1 - α) * A ^ (-α) * V) * volume.real s
        = α * (A ^ (1 - α) * (2 * ε)) * V + (1 - α) * (A ^ (-α) * volume.real s) * V := by ring
      _ = (2 * ε) ^ α * (volume.real s) ^ (1 - α) * V := by rw [hterm1, hterm2]; ring
  rw [eIntegratedEssOsc_def, hdecomp osc fun _ _ ↦
    ((measurable_localEssOsc f s ε volume).indicator hs).comp (measurable_const_add _)]
  calc ∫⁻ t in Ico 0 (2 * ε), ∑ k ∈ Finset.range N, s.indicator osc (a + 2 * ε * (k : ℝ) + t)
      ≤ ENNReal.ofReal (α * A ^ (1 - α) * V) * ENNReal.ofReal (2 * ε) +
          ENNReal.ofReal ((1 - α) * A ^ (-α) * V) * ENNReal.ofReal (volume.real s) := by
        refine (lintegral_mono fun t ↦ (hpt_sum t).trans (hlin t)).trans_eq ?_
        rw [lintegral_add_left measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          setLIntegral_const, Real.volume_Ico, sub_zero,
          ← hdecomp (fun _ ↦ (1 : ℝ≥0∞)) fun _ _ ↦
            (measurable_const.indicator hs).comp (measurable_const_add _),
          setLIntegral_const, one_mul, Measure.real, ENNReal.ofReal_toReal hvol_top]
    _ = ENNReal.ofReal ((2 * ε) ^ α * (volume.real s) ^ (1 - α) * V) := by
        rw [← ENNReal.ofReal_mul ha1_nonneg, ← ENNReal.ofReal_mul ha2_nonneg,
          ← ENNReal.ofReal_add (mul_nonneg ha1_nonneg h2ε.le)
            (mul_nonneg ha2_nonneg hvol_pos.le), halg]

/-- Extended Keller seminorm bound for maps of finite $(1/\alpha)$-variation (`0 < α ≤ 1`) on a
measurable subset `s ⊆ Set.Icc a b`. -/
theorem HasFinitePVariationOn.eOscHolderSeminorm_le {E : Type*} [PseudoEMetricSpace E]
    {α : ℝ} (ε₀ : ℝ) {a b : ℝ} {s : Set ℝ} {f : ℝ → E}
    (hf : HasFinitePVariationOn (1 / α) f s) (hα0 : 0 < α) (hα1 : α ≤ 1) (hsub : s ⊆ Icc a b)
    (hs : MeasurableSet s) :
    eOscHolderSeminorm α ε₀ f s volume ≤
      ENNReal.ofReal (2 ^ α * (volume.real s) ^ (1 - α) * pVariationSeminorm (1 / α) f s) := by
  rw [eOscHolderSeminorm_def]
  refine iSup₂_le fun ε hε ↦ ?_
  have hε0 : 0 < ε := hε.1
  have hstep : ENNReal.ofReal (ε ^ (-α)) * eIntegratedEssOsc f s ε volume ≤
      ENNReal.ofReal (ε ^ (-α)) * ENNReal.ofReal
        ((2 * ε) ^ α * (volume.real s) ^ (1 - α) * pVariationSeminorm (1 / α) f s) := by
    gcongr; exact hf.eIntegratedEssOsc_le hα0 hα1 hsub hs hε0
  refine hstep.trans_eq ?_
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hε0.le _)]; congr 1
  rw [Real.mul_rpow zero_le_two hε0.le]
  have hcancel : ε ^ (-α) * ε ^ α = 1 := by rw [← Real.rpow_add hε0, neg_add_cancel, Real.rpow_zero]
  calc ε ^ (-α) * (2 ^ α * ε ^ α * (volume.real s) ^ (1 - α) * pVariationSeminorm (1 / α) f s)
      = 2 ^ α * (ε ^ (-α) * ε ^ α) * (volume.real s) ^ (1 - α) *
          pVariationSeminorm (1 / α) f s := by ring
    _ = 2 ^ α * (volume.real s) ^ (1 - α) * pVariationSeminorm (1 / α) f s := by
        rw [hcancel, mul_one]

/-- Real Keller seminorm bound for maps of finite $(1/\alpha)$-variation (`0 < α ≤ 1`) on a
measurable subset `s ⊆ Set.Icc a b`. -/
theorem HasFinitePVariationOn.oscHolderSeminorm_le {E : Type*} [PseudoEMetricSpace E]
    {α : ℝ} (ε₀ : ℝ) {a b : ℝ} {s : Set ℝ} {f : ℝ → E}
    (hf : HasFinitePVariationOn (1 / α) f s) (hα0 : 0 < α) (hα1 : α ≤ 1) (hsub : s ⊆ Icc a b)
    (hs : MeasurableSet s) :
    oscHolderSeminorm α ε₀ f s volume ≤
      2 ^ α * (volume.real s) ^ (1 - α) * pVariationSeminorm (1 / α) f s := by
  have hrhs0 : 0 ≤ 2 ^ α * (volume.real s) ^ (1 - α) * pVariationSeminorm (1 / α) f s :=
    mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg ENNReal.toReal_nonneg _))
      (pVariationSeminorm_nonneg _ _ _)
  have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (hf.eOscHolderSeminorm_le ε₀ hα0 hα1 hsub hs)
  rwa [ENNReal.toReal_ofReal hrhs0, ← oscHolderSeminorm_def] at htr

/-- Membership in $H^{\alpha, 1}_{\varepsilon_0}(s, \mathrm{volume})$ for integrable maps of finite
$(1/\alpha)$-variation (`0 < α ≤ 1`) on a measurable subset `s ⊆ Set.Icc a b`. -/
theorem HasFinitePVariationOn.memOscHolder {F : Type*} [NormedAddCommGroup F] {α : ℝ} (ε₀ : ℝ)
    {a b : ℝ} {s : Set ℝ} {f : ℝ → F} (hf : HasFinitePVariationOn (1 / α) f s) (hα0 : 0 < α)
    (hα1 : α ≤ 1) (hsub : s ⊆ Icc a b) (hs : MeasurableSet s)
    (hf_int : IntegrableOn f s volume) : MemOscHolder α ε₀ f s volume :=
  memOscHolder_iff.mpr ⟨hf_int, ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (hf.eOscHolderSeminorm_le ε₀ hα0 hα1 hsub hs)⟩

/-- **Quantitative $(1/\alpha)$-variation embedding into $H^{\alpha, 1}_{\varepsilon_0}$ on
`[a, b]`.** For any normed additive commutative group `F` (without separability assumptions),
`0 < α ≤ 1`, and any `ε₀, a, b : ℝ`, every map `f : ℝ → F` of finite `(1 / α)`-variation on
`Set.Icc a b` satisfies `MemOscHolder α ε₀ f (Set.Icc a b) volume`. -/
theorem HasFinitePVariationOn.memOscHolder_Icc {F : Type*} [NormedAddCommGroup F] {α ε₀ a b : ℝ}
    {f : ℝ → F} (hf : HasFinitePVariationOn (1 / α) f (Icc a b)) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    MemOscHolder α ε₀ f (Icc a b) volume :=
  hf.memOscHolder ε₀ hα0 hα1 Subset.rfl measurableSet_Icc
    (hf.integrableOn_Icc (one_div_pos.mpr hα0) Subset.rfl)

/-- Half-open interval counterpart of `HasFinitePVariationOn.memOscHolder_Icc` on `Set.Ico a b`
for any normed additive commutative group `F`. -/
theorem HasFinitePVariationOn.memOscHolder_Ico {F : Type*} [NormedAddCommGroup F] {α ε₀ a b : ℝ}
    {f : ℝ → F} (hf : HasFinitePVariationOn (1 / α) f (Ico a b)) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    MemOscHolder α ε₀ f (Ico a b) volume :=
  hf.memOscHolder ε₀ hα0 hα1 Ico_subset_Icc_self measurableSet_Ico
    (hf.integrableOn_Ico (one_div_pos.mpr hα0) Subset.rfl)

/-- **Scale-invariant Keller seminorm bound on `[a, b]`.** For `a ≤ b`, `0 < α ≤ 1`, and any
`ε₀ : ℝ`, every map `f : ℝ → E` of finite `(1 / α)`-variation on `Set.Icc a b` satisfies
`oscHolderSeminorm α ε₀ f (Set.Icc a b) volume ≤
2 ^ α * (b - a) ^ (1 - α) * pVariationSeminorm (1 / α) f (Set.Icc a b)`. -/
theorem HasFinitePVariationOn.oscHolderSeminorm_Icc_le {E : Type*} [PseudoEMetricSpace E]
    {α ε₀ a b : ℝ} {f : ℝ → E} (hf : HasFinitePVariationOn (1 / α) f (Icc a b)) (hab : a ≤ b)
    (hα0 : 0 < α) (hα1 : α ≤ 1) :
    oscHolderSeminorm α ε₀ f (Icc a b) volume ≤
      2 ^ α * (b - a) ^ (1 - α) * pVariationSeminorm (1 / α) f (Icc a b) := by
  have hvol : volume.real (Icc a b) = b - a := by
    rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  simpa only [hvol] using hf.oscHolderSeminorm_le ε₀ hα0 hα1 Subset.rfl measurableSet_Icc

/-- Unit-length specialization (`a ≤ b`, `b - a ≤ 1`) of
`HasFinitePVariationOn.oscHolderSeminorm_Icc_le`. -/
theorem HasFinitePVariationOn.oscHolderSeminorm_Icc_le_of_sub_le_one {E : Type*}
    [PseudoEMetricSpace E] {α ε₀ a b : ℝ} {f : ℝ → E}
    (hf : HasFinitePVariationOn (1 / α) f (Icc a b)) (hab : a ≤ b) (hab1 : b - a ≤ 1)
    (hα0 : 0 < α) (hα1 : α ≤ 1) :
    oscHolderSeminorm α ε₀ f (Icc a b) volume ≤
      2 ^ α * pVariationSeminorm (1 / α) f (Icc a b) := by
  have hpow : (b - a) ^ (1 - α) ≤ 1 :=
    Real.rpow_le_one (sub_nonneg.mpr hab) hab1 (sub_nonneg.mpr hα1)
  refine (hf.oscHolderSeminorm_Icc_le hab hα0 hα1).trans ?_
  calc 2 ^ α * (b - a) ^ (1 - α) * pVariationSeminorm (1 / α) f (Icc a b)
      ≤ 2 ^ α * 1 * pVariationSeminorm (1 / α) f (Icc a b) := by
        gcongr; exact pVariationSeminorm_nonneg _ _ _
    _ = 2 ^ α * pVariationSeminorm (1 / α) f (Icc a b) := by ring

/-- Specialization of `HasFinitePVariationOn.oscHolderSeminorm_Icc_le` to `Set.Icc 0 1`. -/
theorem HasFinitePVariationOn.oscHolderSeminorm_Icc_zero_one_le {E : Type*}
    [PseudoEMetricSpace E] {α ε₀ : ℝ} {f : ℝ → E}
    (hf : HasFinitePVariationOn (1 / α) f (Icc 0 1)) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    oscHolderSeminorm α ε₀ f (Icc 0 1) volume ≤
      2 ^ α * pVariationSeminorm (1 / α) f (Icc 0 1) :=
  hf.oscHolderSeminorm_Icc_le_of_sub_le_one zero_le_one (by norm_num) hα0 hα1

/-- Endpoint specialization at `α = 1` on any interval `Set.Icc a b`:
`oscHolderSeminorm 1 ε₀ f (Set.Icc a b) volume ≤ 2 * pVariationSeminorm 1 f (Set.Icc a b)`. -/
theorem HasFinitePVariationOn.oscHolderSeminorm_one_Icc_le {E : Type*} [PseudoEMetricSpace E]
    {ε₀ a b : ℝ} {f : ℝ → E} (hf : HasFinitePVariationOn 1 f (Icc a b)) :
    oscHolderSeminorm 1 ε₀ f (Icc a b) volume ≤ 2 * pVariationSeminorm 1 f (Icc a b) := by
  have hf' : HasFinitePVariationOn (1 / (1 : ℝ)) f (Icc a b) := by simpa using hf
  simpa using hf'.oscHolderSeminorm_le ε₀ zero_lt_one le_rfl Subset.rfl measurableSet_Icc

/-- Classical `BoundedVariationOn` embedding into $H^{1, 1}_{\varepsilon_0}([a, b],
\mathrm{volume})$ for any normed additive commutative group `F`. -/
theorem BoundedVariationOn.memOscHolder_one_Icc {F : Type*} [NormedAddCommGroup F] {ε₀ a b : ℝ}
    {f : ℝ → F} (hf : BoundedVariationOn f (Icc a b)) :
    MemOscHolder 1 ε₀ f (Icc a b) volume := by
  have hf1 : HasFinitePVariationOn (1 / (1 : ℝ)) f (Icc a b) := by
    rw [div_one, hasFinitePVariationOn_one_iff]; exact hf
  exact hf1.memOscHolder_Icc zero_lt_one le_rfl

/-- Classical `BoundedVariationOn` seminorm bound `oscHolderSeminorm 1 ε₀ f (Set.Icc a b) volume ≤
2 * (eVariationOn f (Set.Icc a b)).toReal`. -/
theorem BoundedVariationOn.oscHolderSeminorm_one_Icc_le {E : Type*} [PseudoEMetricSpace E]
    {ε₀ a b : ℝ} {f : ℝ → E} (hf : BoundedVariationOn f (Icc a b)) :
    oscHolderSeminorm 1 ε₀ f (Icc a b) volume ≤ 2 * (eVariationOn f (Icc a b)).toReal := by
  rw [← pVariationSeminorm_one]
  exact ((hasFinitePVariationOn_one_iff f (Icc a b)).mpr hf).oscHolderSeminorm_one_Icc_le

/-- **Hölder-to-$H^{r, 1}_{\varepsilon_0}$ embedding on `[a, b]`.** For any normed additive
commutative group `F`, `0 < r ≤ 1`, and any `ε₀, a, b : ℝ`, every `(C, r)`-Hölder map on
`Set.Icc a b` belongs to $H^{r, 1}_{\varepsilon_0}([a, b], \mathrm{volume})$. -/
theorem HolderOnWith.memOscHolder_Icc {F : Type*} [NormedAddCommGroup F] {C r : ℝ≥0}
    {ε₀ a b : ℝ} {f : ℝ → F} (hf : HolderOnWith C r f (Icc a b)) (hr0 : 0 < r) (hr1 : r ≤ 1) :
    MemOscHolder (r : ℝ) ε₀ f (Icc a b) volume :=
  (hf.hasFinitePVariationOn_Icc hr0).memOscHolder_Icc (NNReal.coe_pos.mpr hr0)
    (NNReal.coe_le_coe.mpr hr1)

/-- Quantitative Keller seminorm bound for `(C, r)`-Hölder maps (`0 < r ≤ 1`, `a ≤ b`):
`oscHolderSeminorm (r : ℝ) ε₀ f (Set.Icc a b) volume ≤ 2 ^ (r : ℝ) * C * (b - a)`. -/
theorem HolderOnWith.oscHolderSeminorm_Icc_le {E : Type*} [PseudoEMetricSpace E] {C r : ℝ≥0}
    {ε₀ a b : ℝ} {f : ℝ → E} (hf : HolderOnWith C r f (Icc a b)) (hab : a ≤ b) (hr0 : 0 < r)
    (hr1 : r ≤ 1) :
    oscHolderSeminorm (r : ℝ) ε₀ f (Icc a b) volume ≤ 2 ^ (r : ℝ) * (C : ℝ) * (b - a) := by
  have hr_pos : 0 < (r : ℝ) := NNReal.coe_pos.mpr hr0
  have hr_le : (r : ℝ) ≤ 1 := NNReal.coe_le_coe.mpr hr1
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · refine ((hf.hasFinitePVariationOn_Icc hr0).oscHolderSeminorm_Icc_le le_rfl hr_pos hr_le).trans
      ?_
    have hpv := hf.pVariationSeminorm_Icc_le hr0 le_rfl
    rw [sub_self, Real.zero_rpow hr_pos.ne', mul_zero] at hpv
    rw [le_antisymm hpv (pVariationSeminorm_nonneg _ _ _)]
    simp
  · have hba_pos : 0 < b - a := sub_pos.mpr hab_lt
    calc oscHolderSeminorm (r : ℝ) ε₀ f (Icc a b) volume
        ≤ 2 ^ (r : ℝ) * (b - a) ^ (1 - (r : ℝ)) *
            pVariationSeminorm (1 / (r : ℝ)) f (Icc a b) :=
          (hf.hasFinitePVariationOn_Icc hr0).oscHolderSeminorm_Icc_le hab hr_pos hr_le
      _ ≤ 2 ^ (r : ℝ) * (b - a) ^ (1 - (r : ℝ)) * ((C : ℝ) * (b - a) ^ (r : ℝ)) := by
          gcongr; exact hf.pVariationSeminorm_Icc_le hr0 hab
      _ = 2 ^ (r : ℝ) * (C : ℝ) * ((b - a) ^ (1 - (r : ℝ)) * (b - a) ^ (r : ℝ)) := by ring
      _ = 2 ^ (r : ℝ) * (C : ℝ) * (b - a) := by
          rw [← Real.rpow_add hba_pos, sub_add_cancel, Real.rpow_one]
end PVariationEmbedding
