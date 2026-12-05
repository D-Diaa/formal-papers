module

public import PaperLib.Analysis.DiscreteBMO.MaximalWeak
import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# Strong-Type `ℓ^p` Comparisons and Unconditional Bounds for Discrete Maximal Operators

Strong-type `ℓ^p` comparisons between `M'`/`M` and `M_d` via Cavalieri's layer-cake formula, and
unconditional weak-type `(1, 1)` and strong-type `ℓ^p` (`1 < p`) boundedness for centered,
uncentered, and dyadic discrete maximal operators on `ℤ`.

## Main declarations

* Strong-type `ℓ^p` comparisons:
  `MeasureTheory.tsum_rpow_discreteUncenteredMaximalENorm_le_dyadic`,
  `MeasureTheory.tsum_rpow_discreteCenteredPosMaximalENorm_le_dyadic`,
  `MeasureTheory.lp_norm_discreteCenteredPosMaximal_le_dyadic`,
  `MeasureTheory.lp_norm_discreteUncenteredMaximal_le_dyadic`.
* Unconditional weak-type `(1, 1)` and `ℓ^p` (`1 < p`) boundedness:
  `MeasureTheory.discreteCenteredPosMaximal_weak_one_one`,
  `MeasureTheory.discreteUncenteredMaximal_weak_one_one`,
  `MeasureTheory.discreteCenteredPosMaximal_lp_bound`,
  `MeasureTheory.discreteUncenteredMaximal_lp_bound`,
  `MeasureTheory.discreteDyadicMaximal_lp_bound`,
  `MeasureTheory.discreteDyadicMaximalPos_lp_bound`.
-/

@[expose] public section

open Finset Filter Set
open scoped BigOperators ENNReal

namespace MeasureTheory

private lemma lt_top_of_tsum_rpow_lt_top {F : ℤ → ℝ≥0∞} {p : ℝ} (hp : 0 < p)
    (hF : ∑' m : ℤ, F m ^ p < ⊤) (m : ℤ) : F m < ⊤ := by
  by_contra htop; rw [not_lt, top_le_iff] at htop
  exact (not_le_of_gt hF) (calc (⊤ : ℝ≥0∞) = F m ^ p := by rw [htop, ENNReal.top_rpow_of_pos hp]
    _ ≤ ∑' k : ℤ, F k ^ p := le_tsum (f := fun k ↦ F k ^ p) m)

private lemma memℓp_toReal_of_tsum_rpow_lt_top {F : ℤ → ℝ≥0∞} {p : ℝ} (hp : 0 < p)
    (hF : ∑' m : ℤ, F m ^ p < ⊤) : Memℓp (fun m ↦ (F m).toReal) (ENNReal.ofReal p) := by
  have hfin := lt_top_of_tsum_rpow_lt_top hp hF
  have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  refine memℓp_gen' (C := (∑' m : ℤ, F m ^ p).toReal) fun s ↦ ?_
  have hsum : ENNReal.ofReal (∑ m ∈ s, ‖(F m).toReal‖ ^ (ENNReal.ofReal p).toReal) =
      ∑ m ∈ s, F m ^ p := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg, htoReal,
      ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp.le,
      ENNReal.ofReal_toReal (hfin m).ne]
  exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
    (by rw [hsum, ENNReal.ofReal_toReal hF.ne]; exact sum_le_tsum s)

private lemma ofReal_tsum_toReal_rpow_eq {F : ℤ → ℝ≥0∞} {p : ℝ} (hp : 0 < p)
    (hfin : ∀ m, F m < ⊤) (hmem : Memℓp (fun m ↦ (F m).toReal) (ENNReal.ofReal p)) :
    ENNReal.ofReal (∑' m : ℤ, |(F m).toReal| ^ p) = ∑' m : ℤ, F m ^ p := by
  have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  have hs : Summable fun m : ℤ ↦ |(F m).toReal| ^ p := by
    simpa only [Real.norm_eq_abs, htoReal] using hmem.summable (by rw [htoReal]; exact hp)
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hs]
  refine tsum_congr fun m ↦ ?_
  rw [abs_of_nonneg ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp.le, ENNReal.ofReal_toReal (hfin m).ne]

/-! ### 6. Strong-Type `ℓ^p` Comparisons via the Layer-Cake Formula -/

/-- Strong-type `ℓ^p` comparison between `M` and `M_d^{(1)}` in `ℝ≥0∞` for `p > 0`. -/
theorem tsum_rpow_discreteUncenteredMaximalENorm_le_dyadic {p : ℝ} (hp : 0 < p) (a : ℤ → ℝ) :
    ∑' m : ℤ, discreteUncenteredMaximalENorm a m ^ p ≤
      ENNReal.ofReal (3 * 4 ^ p) * ∑' m : ℤ, discreteDyadicMaximalPosENorm a m ^ p := by
  let g : ℝ → ℝ≥0∞ := fun t ↦
    Measure.count {m : ℤ | ENNReal.ofReal t < discreteUncenteredMaximalENorm a m}
  have hST : ∀ s : ℝ, s ∈ Set.Ioi (0 : ℝ) ↔ 4 * s ∈ Set.Ioi (0 : ℝ) := fun s ↦ by
    simp only [Set.mem_Ioi]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hsub := TauCeti.setLIntegral_comp_mul_left_mul_rpow g (c := 4) (by norm_num)
    measurableSet_Ioi hST Set.Ioi_subset_Ici_self (p - 1)
  have h4inv : ENNReal.ofReal (4 ^ p) * ENNReal.ofReal ((4 : ℝ) ^ (-(p - 1 + 1))) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by norm_num),
      show p + -(p - 1 + 1) = 0 by ring, Real.rpow_zero, ENNReal.ofReal_one]
  have hmono : ∫⁻ s in Set.Ioi (0 : ℝ), g (4 * s) * ENNReal.ofReal (s ^ (p - 1)) ≤
      ENNReal.ofReal 3 * ∫⁻ s in Set.Ioi (0 : ℝ),
        Measure.count {m : ℤ | ENNReal.ofReal s < discreteDyadicMaximalPosENorm a m} *
          ENNReal.ofReal (s ^ (p - 1)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioi fun s _ ↦ ?_
    rw [ENNReal.ofReal_ofNat, ← mul_assoc]
    exact mul_le_mul' (count_lt_discreteUncenteredMaximalENorm_le a s) le_rfl
  rw [← lintegral_count, TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul Measure.count
    (measurable_of_countable _).aemeasurable hp, ← lintegral_count,
    TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul Measure.count
    (measurable_of_countable _).aemeasurable hp]
  calc ENNReal.ofReal p * ∫⁻ t in Set.Ioi (0 : ℝ), g t * ENNReal.ofReal (t ^ (p - 1))
      = ENNReal.ofReal p * (ENNReal.ofReal (4 ^ p) *
          ∫⁻ s in Set.Ioi (0 : ℝ), g (4 * s) * ENNReal.ofReal (s ^ (p - 1))) := by
        rw [hsub, ← mul_assoc, mul_assoc (ENNReal.ofReal p),
          ← mul_assoc (ENNReal.ofReal (4 ^ p)), h4inv, one_mul]
    _ ≤ ENNReal.ofReal (3 * 4 ^ p) * (ENNReal.ofReal p *
          ∫⁻ s in Set.Ioi (0 : ℝ),
            Measure.count {m : ℤ | ENNReal.ofReal s < discreteDyadicMaximalPosENorm a m} *
              ENNReal.ofReal (s ^ (p - 1))) := by
        rw [ENNReal.ofReal_mul zero_le_three]
        calc _ ≤ ENNReal.ofReal p * (ENNReal.ofReal (4 ^ p) * (ENNReal.ofReal 3 * _)) :=
              mul_le_mul' le_rfl (mul_le_mul' le_rfl hmono)
          _ = _ := by ring

theorem tsum_rpow_discreteUncenteredMaximalENorm_le_discreteDyadicMaximalENorm
    {p : ℝ} (hp : 0 < p) (a : ℤ → ℝ) :
    ∑' m : ℤ, discreteUncenteredMaximalENorm a m ^ p ≤
      ENNReal.ofReal (3 * 4 ^ p) * ∑' m : ℤ, discreteDyadicMaximalENorm a m ^ p :=
  (tsum_rpow_discreteUncenteredMaximalENorm_le_dyadic hp a).trans (mul_le_mul' le_rfl
    (tsum_le_tsum fun m ↦ ENNReal.rpow_le_rpow
      (discreteDyadicMaximalPosENorm_le_discreteDyadicMaximalENorm a m) hp.le))

/-- Strong-type `ℓ^p` comparison between `M'` and `M_d^{(1)}` in `ℝ≥0∞` for `p > 0`. -/
theorem tsum_rpow_discreteCenteredPosMaximalENorm_le_dyadic {p : ℝ} (hp : 0 < p) (a : ℤ → ℝ) :
    ∑' m : ℤ, discreteCenteredPosMaximalENorm a m ^ p ≤
      ENNReal.ofReal (3 * 4 ^ p) * ∑' m : ℤ, discreteDyadicMaximalPosENorm a m ^ p :=
  (tsum_le_tsum fun m ↦ ENNReal.rpow_le_rpow
    (discreteCenteredPosMaximalENorm_le_discreteUncenteredMaximalENorm a m) hp.le).trans
    (tsum_rpow_discreteUncenteredMaximalENorm_le_dyadic hp a)

theorem tsum_rpow_discreteCenteredPosMaximalENorm_le_discreteDyadicMaximalENorm
    {p : ℝ} (hp : 0 < p) (a : ℤ → ℝ) :
    ∑' m : ℤ, discreteCenteredPosMaximalENorm a m ^ p ≤
      ENNReal.ofReal (3 * 4 ^ p) * ∑' m : ℤ, discreteDyadicMaximalENorm a m ^ p :=
  (tsum_rpow_discreteCenteredPosMaximalENorm_le_dyadic hp a).trans (mul_le_mul' le_rfl
    (tsum_le_tsum fun m ↦ ENNReal.rpow_le_rpow
      (discreteDyadicMaximalPosENorm_le_discreteDyadicMaximalENorm a m) hp.le))

/-- Equivalence of `ℓ^p` finiteness for `M_d^{(1)}`, `M'`, and `M` (`p > 0`). -/
theorem tsum_rpow_discreteMaximal_lt_top_iff {p : ℝ} (hp : 0 < p) (a : ℤ → ℝ) :
    (∑' m : ℤ, discreteDyadicMaximalPosENorm a m ^ p < ⊤ ↔
      ∑' m : ℤ, discreteCenteredPosMaximalENorm a m ^ p < ⊤) ∧
      (∑' m : ℤ, discreteCenteredPosMaximalENorm a m ^ p < ⊤ ↔
        ∑' m : ℤ, discreteUncenteredMaximalENorm a m ^ p < ⊤) := by
  have h1 : ∑' m, discreteDyadicMaximalPosENorm a m ^ p ≤
      ∑' m, discreteUncenteredMaximalENorm a m ^ p := tsum_le_tsum fun m ↦
    ENNReal.rpow_le_rpow (discreteDyadicMaximalPosENorm_le_discreteUncenteredMaximalENorm a m) hp.le
  have h2 : ∑' m, discreteCenteredPosMaximalENorm a m ^ p ≤
      ∑' m, discreteUncenteredMaximalENorm a m ^ p := tsum_le_tsum fun m ↦ ENNReal.rpow_le_rpow
    (discreteCenteredPosMaximalENorm_le_discreteUncenteredMaximalENorm a m) hp.le
  have h3 : ∑' m, discreteUncenteredMaximalENorm a m ^ p ≤
      ENNReal.ofReal (3 ^ p) * ∑' m, discreteCenteredPosMaximalENorm a m ^ p := by
    rw [← ENNReal.tsum_mul_left]; refine tsum_le_tsum fun m ↦ ?_
    rw [← ENNReal.ofReal_rpow_of_nonneg zero_le_three hp.le,
      ← ENNReal.mul_rpow_of_nonneg _ _ hp.le, ENNReal.ofReal_ofNat]
    exact ENNReal.rpow_le_rpow
      (discreteUncenteredMaximalENorm_le_three_mul_discreteCenteredPosMaximalENorm a m) hp.le
  have hU_M' : ∑' m, discreteUncenteredMaximalENorm a m ^ p < ⊤ ↔
      ∑' m, discreteCenteredPosMaximalENorm a m ^ p < ⊤ :=
    ⟨fun h ↦ h2.trans_lt h, fun h ↦ h3.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h)⟩
  refine ⟨⟨fun h ↦ (tsum_rpow_discreteCenteredPosMaximalENorm_le_dyadic hp a).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h), fun h ↦ h1.trans_lt (hU_M'.mpr h)⟩, hU_M'.symm⟩

theorem memℓp_discreteUncenteredMaximal_of_dyadic {p : ℝ} (hp : 0 < p) {a : ℤ → ℝ}
    (ha : ∑' m : ℤ, discreteDyadicMaximalPosENorm a m ^ p < ⊤) :
    Memℓp (discreteUncenteredMaximal a) (ENNReal.ofReal p) :=
  memℓp_toReal_of_tsum_rpow_lt_top hp
    ((tsum_rpow_discreteUncenteredMaximalENorm_le_dyadic hp a).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ha))

theorem memℓp_discreteCenteredPosMaximal_of_dyadic {p : ℝ} (hp : 0 < p) {a : ℤ → ℝ}
    (ha : ∑' m : ℤ, discreteDyadicMaximalPosENorm a m ^ p < ⊤) :
    Memℓp (discreteCenteredPosMaximal a) (ENNReal.ofReal p) :=
  memℓp_toReal_of_tsum_rpow_lt_top hp
    ((tsum_rpow_discreteCenteredPosMaximalENorm_le_dyadic hp a).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ha))

theorem memℓp_discreteCenteredPosMaximal_of_memℓp_dyadic {p : ℝ} (hp : 0 < p) {a : ℤ → ℝ}
    (hfin : ∀ m, discreteDyadicMaximalPosENorm a m < ⊤)
    (ha : Memℓp (discreteDyadicMaximalPos a) (ENNReal.ofReal p)) :
    Memℓp (discreteCenteredPosMaximal a) (ENNReal.ofReal p) :=
  memℓp_discreteCenteredPosMaximal_of_dyadic hp
    (by rw [← ofReal_tsum_toReal_rpow_eq hp hfin ha]; exact ENNReal.ofReal_lt_top)

private lemma lp_norm_le_three_four_of_tsum_rpow_le {p : ℝ} (hp : 0 < p)
    {F G : ℤ → ℝ≥0∞} (hG_top : ∑' m : ℤ, G m ^ p < ⊤)
    (hFG : ∑' m : ℤ, F m ^ p ≤ ENNReal.ofReal (3 * 4 ^ p) * ∑' m : ℤ, G m ^ p)
    (hf : Memℓp (fun m ↦ (F m).toReal) (ENNReal.ofReal p))
    (hg : Memℓp (fun m ↦ (G m).toReal) (ENNReal.ofReal p)) :
    ‖(⟨fun m ↦ (F m).toReal, hf⟩ : lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal p))‖ ≤
      (3 : ℝ) ^ (1 / p) * 4 *
        ‖(⟨fun m ↦ (G m).toReal, hg⟩ : lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal p))‖ := by
  have hF_fin := lt_top_of_tsum_rpow_lt_top hp
    (hFG.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hG_top))
  have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  have hp_pos : 0 < (ENNReal.ofReal p).toReal := by rw [htoReal]; exact hp
  rw [lp.norm_eq_tsum_rpow hp_pos, lp.norm_eq_tsum_rpow hp_pos]
  simp only [Real.norm_eq_abs, htoReal]
  have hC : (0 : ℝ) ≤ 3 * 4 ^ p := by positivity
  have hreal_tsum : ∑' m : ℤ, |(F m).toReal| ^ p ≤ (3 * 4 ^ p) * ∑' m : ℤ, |(G m).toReal| ^ p := by
    rw [← ofReal_tsum_toReal_rpow_eq hp hF_fin hf,
      ← ofReal_tsum_toReal_rpow_eq hp (lt_top_of_tsum_rpow_lt_top hp hG_top) hg,
      ← ENNReal.ofReal_mul hC] at hFG
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC (tsum_nonneg fun _ ↦ by positivity))).mp hFG
  have hpow := (Real.rpow_le_rpow (tsum_nonneg fun _ ↦ by positivity) hreal_tsum
    (one_div_nonneg.mpr hp.le)).trans_eq (Real.mul_rpow hC (tsum_nonneg fun _ ↦ by positivity))
  have hconst : (3 * (4 : ℝ) ^ p) ^ (1 / p) = (3 : ℝ) ^ (1 / p) * 4 := by
    rw [Real.mul_rpow zero_le_three (by positivity), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4),
      mul_one_div_cancel hp.ne', Real.rpow_one]
  rwa [hconst] at hpow

/-- Strong-type `ℓ^p` norm comparison `‖M' a‖_{ℓ^p} ≤ 3^{1/p} · 4 · ‖M_d^{(1)} a‖_{ℓ^p}` (`1 < p`).
-/
theorem lp_norm_discreteCenteredPosMaximal_le_dyadic {p : ℝ} (hp : 1 < p) {a : ℤ → ℝ}
    (ha : ∑' m : ℤ, discreteDyadicMaximalPosENorm a m ^ p < ⊤) :
    ‖(⟨discreteCenteredPosMaximal a,
        memℓp_discreteCenteredPosMaximal_of_dyadic (zero_lt_one.trans hp) ha⟩ :
        lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal p))‖ ≤
      (3 : ℝ) ^ (1 / p) * 4 *
        ‖(⟨discreteDyadicMaximalPos a,
            memℓp_discreteDyadicMaximalPos_of_tsum_rpow (zero_lt_one.trans hp) ha⟩ :
            lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal p))‖ :=
  lp_norm_le_three_four_of_tsum_rpow_le (zero_lt_one.trans hp) ha
    (tsum_rpow_discreteCenteredPosMaximalENorm_le_dyadic (zero_lt_one.trans hp) a)
    (memℓp_discreteCenteredPosMaximal_of_dyadic (zero_lt_one.trans hp) ha)
    (memℓp_discreteDyadicMaximalPos_of_tsum_rpow (zero_lt_one.trans hp) ha)

/-- Strong-type `ℓ^p` norm comparison `‖M a‖_{ℓ^p} ≤ 3^{1/p} · 4 · ‖M_d^{(1)} a‖_{ℓ^p}` (`1 < p`).
-/
theorem lp_norm_discreteUncenteredMaximal_le_dyadic {p : ℝ} (hp : 1 < p) {a : ℤ → ℝ}
    (ha : ∑' m : ℤ, discreteDyadicMaximalPosENorm a m ^ p < ⊤) :
    ‖(⟨discreteUncenteredMaximal a,
        memℓp_discreteUncenteredMaximal_of_dyadic (zero_lt_one.trans hp) ha⟩ :
        lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal p))‖ ≤
      (3 : ℝ) ^ (1 / p) * 4 *
        ‖(⟨discreteDyadicMaximalPos a,
            memℓp_discreteDyadicMaximalPos_of_tsum_rpow (zero_lt_one.trans hp) ha⟩ :
            lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal p))‖ :=
  lp_norm_le_three_four_of_tsum_rpow_le (zero_lt_one.trans hp) ha
    (tsum_rpow_discreteUncenteredMaximalENorm_le_dyadic (zero_lt_one.trans hp) a)
    (memℓp_discreteUncenteredMaximal_of_dyadic (zero_lt_one.trans hp) ha)
    (memℓp_discreteDyadicMaximalPos_of_tsum_rpow (zero_lt_one.trans hp) ha)

/-! ### 7. Unconditional Weak-Type `(1, 1)` and `ℓ^p` Boundedness -/

/-- Unconditional weak-type `(1, 1)` inequality for `discreteCenteredPosMaximalENorm` (`3`). -/
theorem discreteCenteredPosMaximal_weak_one_one (a : ℤ → ℝ) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal t *
        Measure.count {m : ℤ | ENNReal.ofReal t < discreteCenteredPosMaximalENorm a m} ≤
      ENNReal.ofReal 3 * ∑' k : ℤ, ENNReal.ofReal |a k| := by
  have hsub : {m : ℤ | ENNReal.ofReal t < discreteCenteredPosMaximalENorm a m} ⊆
      {m : ℤ | ENNReal.ofReal t < discreteMaximalENorm a m} := fun m hm ↦
    hm.trans_le (discreteCenteredPosMaximalENorm_le_discreteMaximalENorm a m)
  exact (mul_le_mul' le_rfl (measure_mono hsub)).trans (discreteMaximal_weak_one_one a ht)

private lemma exists_discreteInterval_vitali (F : Finset ℤ) (u v : ℤ → ℤ)
    (huv : ∀ m ∈ F, u m ≤ v m) :
    ∃ G ⊆ F, (G : Set ℤ).PairwiseDisjoint (fun m ↦ Finset.Icc (u m) (v m)) ∧
      ∀ k ∈ F, ∃ m ∈ G, Finset.Icc (u k) (v k) ⊆
        Finset.Icc (u m - (Finset.Icc (u m) (v m)).card)
          (v m + (Finset.Icc (u m) (v m)).card) := by
  classical
  induction hn : F.card using Nat.strong_induction_on generalizing F with
  | ind n ih =>
    by_cases hne : F.Nonempty
    · obtain ⟨m₀, hm₀F, hm₀max⟩ :=
        Finset.exists_max_image F (fun m ↦ (Finset.Icc (u m) (v m)).card) hne
      let F' := F.filter fun k ↦ Disjoint (Finset.Icc (u k) (v k)) (Finset.Icc (u m₀) (v m₀))
      have hF'sub : F' ⊆ F := Finset.filter_subset _ F
      have hm₀not : m₀ ∉ F' := by
        simp only [F', Finset.mem_filter, not_and]; intro _ hd
        exact Finset.disjoint_left.mp hd (Finset.left_mem_Icc.mpr (huv m₀ hm₀F))
          (Finset.left_mem_Icc.mpr (huv m₀ hm₀F))
      obtain ⟨G', hG'F', hG'disj, hG'cov⟩ := ih F'.card (hn ▸ Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨hF'sub, fun h ↦ hm₀not (h ▸ hm₀F)⟩))
        F' (fun m hm ↦ huv m (hF'sub hm)) rfl
      refine ⟨insert m₀ G', Finset.insert_subset hm₀F (hG'F'.trans hF'sub), by
        rw [Finset.coe_insert]; exact hG'disj.insert fun k hk _ ↦
          (Finset.mem_filter.mp (hG'F' hk)).2.symm, fun k hkF ↦ ?_⟩
      by_cases hdisj : Disjoint (Finset.Icc (u k) (v k)) (Finset.Icc (u m₀) (v m₀))
      · obtain ⟨m, hmG', hmcov⟩ := hG'cov k (Finset.mem_filter.mpr ⟨hkF, hdisj⟩)
        exact ⟨m, Finset.mem_insert_of_mem hmG', hmcov⟩
      · refine ⟨m₀, Finset.mem_insert_self m₀ G', fun x hx ↦ ?_⟩
        obtain ⟨y, hyk, hym₀⟩ := Finset.not_disjoint_iff.mp hdisj
        have hcard_k : ((Finset.Icc (u k) (v k)).card : ℤ) = v k + 1 - u k := by
          rw [Int.card_Icc, Int.toNat_of_nonneg (by linarith [huv k hkF])]
        have hle_int : v k + 1 - u k ≤ ((Finset.Icc (u m₀) (v m₀)).card : ℤ) := by
          rw [← hcard_k]; exact_mod_cast hm₀max k hkF
        rw [Finset.mem_Icc] at hx hyk hym₀ ⊢; omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hne; subst hne
      exact ⟨∅, subset_rfl, by simp, fun _ hk ↦ by simp at hk⟩

/-- Sharp unconditional weak-type `(1, 1)` inequality for `discreteUncenteredMaximalENorm` (`3`). -/
theorem discreteUncenteredMaximal_weak_one_one (a : ℤ → ℝ) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal t *
        Measure.count {m : ℤ | ENNReal.ofReal t < discreteUncenteredMaximalENorm a m} ≤
      ENNReal.ofReal 3 * ∑' k : ℤ, ENNReal.ofReal |a k| := by
  classical
  set E : Set ℤ := {m | ENNReal.ofReal t < discreteUncenteredMaximalENorm a m}
  have hfin : ∀ F : Finset ℤ, (∀ m ∈ F, m ∈ E) → ENNReal.ofReal t * (F.card : ℝ≥0∞) ≤
      ENNReal.ofReal 3 * ∑' k : ℤ, ENNReal.ofReal |a k| := fun F hFE ↦ by
    have hex : ∀ m : ℤ, ∃ p : ℤ × ℤ, m ∈ F → p.1 ≤ p.2 ∧ m ∈ Finset.Icc p.1 p.2 ∧
        t * ((Finset.Icc p.1 p.2).card : ℝ) ≤ ∑ k ∈ Finset.Icc p.1 p.2, |a k| := fun m ↦ by
      by_cases hm : m ∈ F
      · obtain ⟨J, hJ, hmJ, hlt⟩ :=
          (ofReal_lt_discreteUncenteredMaximalENorm_iff ht.le).mp (hFE m hm)
        rcases isDiscreteInterval_iff.mp hJ with ⟨u, v, huv, rfl⟩
        rw [discreteFracAvg_zero_alpha a hJ.nonempty,
          lt_div_iff₀ (Nat.cast_pos.mpr hJ.card_pos)] at hlt
        exact ⟨(u, v), fun _ ↦ ⟨huv, hmJ, hlt.le⟩⟩
      · exact ⟨(0, 0), fun h ↦ absurd h hm⟩
    choose uv huv using hex
    obtain ⟨G, hGF, hGdisj, hGcov⟩ := exists_discreteInterval_vitali F
      (fun m ↦ (uv m).1) (fun m ↦ (uv m).2) fun m hm ↦ (huv m hm).1
    let dil : ℤ → Finset ℤ := fun m ↦ Finset.Icc ((uv m).1 - (Finset.Icc (uv m).1 (uv m).2).card)
      ((uv m).2 + (Finset.Icc (uv m).1 (uv m).2).card)
    have hFsub : F ⊆ G.biUnion dil := fun k hkF ↦ by
      obtain ⟨m, hmG, hmcov⟩ := hGcov k hkF
      exact Finset.mem_biUnion.mpr ⟨m, hmG, hmcov (huv k hkF).2.1⟩
    have hdil : ∀ m ∈ G, (dil m).card = 3 * (Finset.Icc (uv m).1 (uv m).2).card := fun m hmG ↦ by
      have h1 := (huv m (hGF hmG)).1
      have hL : ((Finset.Icc (uv m).1 (uv m).2).card : ℤ) = (uv m).2 + 1 - (uv m).1 := by
        rw [Int.card_Icc, Int.toNat_of_nonneg (by omega)]
      dsimp only [dil]; rw [Int.card_Icc]; omega
    have hcardR : (F.card : ℝ) ≤ 3 * ∑ m ∈ G, ((Finset.Icc (uv m).1 (uv m).2).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hFsub).trans ((Finset.card_biUnion_le).trans
        (by rw [Finset.sum_congr rfl hdil, Finset.mul_sum]))
    have hreal : t * (F.card : ℝ) ≤
        3 * ∑ k ∈ G.biUnion (fun m ↦ Finset.Icc (uv m).1 (uv m).2), |a k| := calc
      t * (F.card : ℝ) ≤ 3 * ∑ m ∈ G, t * ((Finset.Icc (uv m).1 (uv m).2).card : ℝ) := by
          rw [← Finset.mul_sum, mul_left_comm]; exact mul_le_mul_of_nonneg_left hcardR ht.le
      _ ≤ 3 * ∑ k ∈ G.biUnion (fun m ↦ Finset.Icc (uv m).1 (uv m).2), |a k| := by
          rw [Finset.sum_biUnion hGdisj]
          exact mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun m hmG ↦ (huv m (hGF hmG)).2.2) (by norm_num)
    have hof := ENNReal.ofReal_le_ofReal hreal
    rw [ENNReal.ofReal_mul ht.le, ENNReal.ofReal_natCast, ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _)] at hof
    exact hof.trans (mul_le_mul' le_rfl (sum_le_tsum _))
  have hmeas : Measure.count E = ⨆ s : Finset ℤ, ((s.filter fun m ↦ m ∈ E).card : ℝ≥0∞) := by
    rw [← lintegral_indicator_one MeasurableSet.of_discrete, lintegral_count, tsum_eq_iSup_sum]
    exact iSup_congr fun s ↦ by simp [Set.indicator_apply, Finset.sum_boole]
  rw [hmeas, ENNReal.mul_iSup]
  exact iSup_le fun s ↦ hfin (s.filter fun m ↦ m ∈ E) fun m hm ↦ (Finset.mem_filter.mp hm).2

private lemma lp_bound_of_le {F G : (ℤ → ℝ) → ℤ → ℝ≥0∞} {p C : ℝ} (hp0 : 0 < p)
    (hFG : ∀ a m, F a m ≤ G a m)
    (hG : ∀ a : ℤ → ℝ, (∑' m : ℤ, G a m ^ p) ^ (1 / p) ≤
      ENNReal.ofReal C * (∑' k : ℤ, ENNReal.ofReal |a k| ^ p) ^ (1 / p)) (a : ℤ → ℝ) :
    (∑' m : ℤ, F a m ^ p) ^ (1 / p) ≤
      ENNReal.ofReal C * (∑' k : ℤ, ENNReal.ofReal |a k| ^ p) ^ (1 / p) :=
  (ENNReal.rpow_le_rpow (tsum_le_tsum fun m ↦ ENNReal.rpow_le_rpow (hFG a m) hp0.le)
    (one_div_nonneg.mpr hp0.le)).trans (hG a)

/-- Unconditional strong-type `(p, p)` boundedness for `discreteCenteredPosMaximalENorm` (`1 < p`).
-/
theorem discreteCenteredPosMaximal_lp_bound {p : ℝ} (hp : 1 < p) :
    ∃ C > 0, ∀ a : ℤ → ℝ,
      (∑' m : ℤ, discreteCenteredPosMaximalENorm a m ^ p) ^ (1 / p) ≤
        ENNReal.ofReal C * (∑' k : ℤ, ENNReal.ofReal |a k| ^ p) ^ (1 / p) :=
  let ⟨C, hC, hbound⟩ := discreteMaximal_lp_bound hp
  ⟨C, hC, lp_bound_of_le (zero_lt_one.trans hp)
    discreteCenteredPosMaximalENorm_le_discreteMaximalENorm hbound⟩

/-- Unconditional strong-type `(p, p)` boundedness for `discreteUncenteredMaximalENorm` (`1 < p`).
-/
theorem discreteUncenteredMaximal_lp_bound {p : ℝ} (hp : 1 < p) :
    ∃ C > 0, ∀ a : ℤ → ℝ,
      (∑' m : ℤ, discreteUncenteredMaximalENorm a m ^ p) ^ (1 / p) ≤
        ENNReal.ofReal C * (∑' k : ℤ, ENNReal.ofReal |a k| ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  obtain ⟨C, hC, hbound⟩ := discreteMaximal_lp_bound hp
  refine ⟨3 * C, by positivity, fun a ↦ ?_⟩
  have hle_tsum : ∑' m : ℤ, discreteUncenteredMaximalENorm a m ^ p ≤
      ENNReal.ofReal (3 ^ p) * ∑' m : ℤ, discreteMaximalENorm a m ^ p := by
    rw [← ENNReal.tsum_mul_left]; refine tsum_le_tsum fun m ↦ ?_
    rw [← ENNReal.ofReal_rpow_of_nonneg zero_le_three hp0.le,
      ← ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.ofReal_ofNat]
    exact ENNReal.rpow_le_rpow
      ((discreteUncenteredMaximalENorm_le_three_mul_discreteCenteredPosMaximalENorm a m).trans
        (mul_le_mul' le_rfl (discreteCenteredPosMaximalENorm_le_discreteMaximalENorm a m))) hp0.le
  have hrpow := (ENNReal.rpow_le_rpow hle_tsum (one_div_nonneg.mpr hp0.le)).trans_eq (by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp0.le),
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg zero_le_three p) (one_div_nonneg.mpr hp0.le),
      ← Real.rpow_mul zero_le_three, mul_one_div_cancel hp0.ne', Real.rpow_one])
  calc (∑' m : ℤ, discreteUncenteredMaximalENorm a m ^ p) ^ (1 / p)
      ≤ ENNReal.ofReal 3 * (∑' m : ℤ, discreteMaximalENorm a m ^ p) ^ (1 / p) := hrpow
    _ ≤ ENNReal.ofReal 3 * (ENNReal.ofReal C * (∑' k : ℤ, ENNReal.ofReal |a k| ^ p) ^ (1 / p)) :=
        mul_le_mul' le_rfl (hbound a)
    _ = ENNReal.ofReal (3 * C) * (∑' k : ℤ, ENNReal.ofReal |a k| ^ p) ^ (1 / p) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul zero_le_three]

/-- Unconditional strong-type `(p, p)` boundedness for `discreteDyadicMaximalENorm` (`1 < p`). -/
theorem discreteDyadicMaximal_lp_bound {p : ℝ} (hp : 1 < p) :
    ∃ C > 0, ∀ a : ℤ → ℝ,
      (∑' m : ℤ, discreteDyadicMaximalENorm a m ^ p) ^ (1 / p) ≤
        ENNReal.ofReal C * (∑' k : ℤ, ENNReal.ofReal |a k| ^ p) ^ (1 / p) :=
  let ⟨C, hC, hbound⟩ := discreteUncenteredMaximal_lp_bound hp
  ⟨C, hC, lp_bound_of_le (zero_lt_one.trans hp)
    discreteDyadicMaximalENorm_le_discreteUncenteredMaximalENorm hbound⟩

/-- Unconditional strong-type `(p, p)` boundedness for `discreteDyadicMaximalPosENorm` (`1 < p`).
-/
theorem discreteDyadicMaximalPos_lp_bound {p : ℝ} (hp : 1 < p) :
    ∃ C > 0, ∀ a : ℤ → ℝ,
      (∑' m : ℤ, discreteDyadicMaximalPosENorm a m ^ p) ^ (1 / p) ≤
        ENNReal.ofReal C * (∑' k : ℤ, ENNReal.ofReal |a k| ^ p) ^ (1 / p) :=
  let ⟨C, hC, hbound⟩ := discreteDyadicMaximal_lp_bound hp
  ⟨C, hC, lp_bound_of_le (zero_lt_one.trans hp)
    discreteDyadicMaximalPosENorm_le_discreteDyadicMaximalENorm hbound⟩

private lemma tsum_rpow_discreteUncenteredMaximalENorm_lt_top {p : ℝ} (hp : 1 < p) {a : ℤ → ℝ}
    (ha : Memℓp a (ENNReal.ofReal p)) : ∑' m : ℤ, discreteUncenteredMaximalENorm a m ^ p < ⊤ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  have hs : Summable fun k : ℤ ↦ |a k| ^ p := by
    simpa only [Real.norm_eq_abs, htoReal] using ha.summable (by rw [htoReal]; exact hp0)
  have ha_top : ∑' k : ℤ, ENNReal.ofReal |a k| ^ p < ⊤ := by
    rw [show (∑' k : ℤ, ENNReal.ofReal |a k| ^ p) = ENNReal.ofReal (∑' k : ℤ, |a k| ^ p) by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hs]
      exact tsum_congr fun k ↦ ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
    exact ENNReal.ofReal_lt_top
  obtain ⟨_, _, hbound⟩ := discreteUncenteredMaximal_lp_bound hp
  have hrpow := (hbound a).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp0.le) ha_top.ne))
  by_contra htop; rw [not_lt, top_le_iff] at htop
  rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp0)] at hrpow; exact lt_irrefl ⊤ hrpow

/-- Membership of `M a`, `M' a`, `M_d^{(0)} a`, and `M_d^{(1)} a` in `ℓ^p(ℤ)` (`1 < p`). -/
theorem memℓp_discreteUncenteredMaximal {p : ℝ} (hp : 1 < p) {a : ℤ → ℝ}
    (ha : Memℓp a (ENNReal.ofReal p)) : Memℓp (discreteUncenteredMaximal a) (ENNReal.ofReal p) :=
  memℓp_toReal_of_tsum_rpow_lt_top (zero_lt_one.trans hp)
    (tsum_rpow_discreteUncenteredMaximalENorm_lt_top hp ha)

theorem memℓp_discreteCenteredPosMaximal {p : ℝ} (hp : 1 < p) {a : ℤ → ℝ}
    (ha : Memℓp a (ENNReal.ofReal p)) : Memℓp (discreteCenteredPosMaximal a) (ENNReal.ofReal p) :=
  (memℓp_discreteUncenteredMaximal hp ha).mono fun m ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (discreteCenteredPosMaximal_nonneg a m)]
    exact discreteCenteredPosMaximal_le_discreteUncenteredMaximal a m

theorem memℓp_discreteDyadicMaximal {p : ℝ} (hp : 1 < p) {a : ℤ → ℝ}
    (ha : Memℓp a (ENNReal.ofReal p)) : Memℓp (discreteDyadicMaximal a) (ENNReal.ofReal p) :=
  (memℓp_discreteUncenteredMaximal hp ha).mono fun m ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (discreteDyadicMaximal_nonneg a m)]
    exact discreteDyadicMaximal_le_discreteUncenteredMaximal (lt_top_of_tsum_rpow_lt_top
      (zero_lt_one.trans hp) (tsum_rpow_discreteUncenteredMaximalENorm_lt_top hp ha) m)

theorem memℓp_discreteDyadicMaximalPos {p : ℝ} (hp : 1 < p) {a : ℤ → ℝ}
    (ha : Memℓp a (ENNReal.ofReal p)) : Memℓp (discreteDyadicMaximalPos a) (ENNReal.ofReal p) :=
  (memℓp_discreteDyadicMaximal hp ha).mono fun m ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (discreteDyadicMaximalPos_nonneg a m)]
    exact discreteDyadicMaximalPos_le_discreteDyadicMaximal a m

end MeasureTheory
