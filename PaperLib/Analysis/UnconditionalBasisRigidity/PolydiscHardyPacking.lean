module

public import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscHardyExpansion

/-!
# Dyadic Rectangle Packing and $\ell^r$-Domination

This module establishes two core geometric properties of the normalized polydisc wavelet
basis `polyWavBasisK` of `PolydiscHardy p d` (`0 < p ≤ 1`, `1 ≤ d`):

1. **$d$-dimensional dyadic rectangle packing** (`sum_polyWavScaleLen_rpow_le`): for every `q > 1`
   and finite `S : Finset (PolyWavIdx d)`,
   `∑ e ∈ S, (polyWavScaleLen e : ℝ) ^ (-q)` is bounded by
   `polyPackConst q d * (cubeMeasure d (⋃ e ∈ S, polyWavBox e)).toReal ^ q`.
2. **$\ell^r$-domination for all `r > p`** (`exists_sum_norm_rpow_le_polyWavBasisK`,
   `exists_sum_norm_le_polyWavBasisK`): for every `r > p` (in particular `r = (p + 1) / 2` and
   `r = 1`), the normalized wavelet basis `polyWavBasisK` satisfies uniform $\ell^r$-domination over
   every `𝕜 ∈ {ℝ, ℂ}`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real
open PolydiscHardyCore PolydiscHardyWavelet PolydiscHardyLower PolydiscHardyUpper
  PolydiscHardyBasis PolydiscHardyExpansion

namespace PolydiscHardyPacking

/-! ### Section 1: Elementary Convexity, Dyadic Bucketing, and Rectangle Packing -/

section DyadicPacking

/-- Superadditivity of `x ↦ x ^ q` on nonnegative finite sums for `1 ≤ q`. -/
theorem sum_rpow_le_rpow_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i)
    {q : ℝ} (hq : 1 ≤ q) :
    ∑ i ∈ s, f i ^ q ≤ (∑ i ∈ s, f i) ^ q := by
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  set S : ℝ := ∑ i ∈ s, f i
  have hS0 : 0 ≤ S := Finset.sum_nonneg hf
  rcases hS0.eq_or_lt with hSz | hSpos
  · have hzero : ∀ i ∈ s, f i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hf).mp hSz.symm
    rw [← hSz, Real.zero_rpow hq0.ne']
    exact (Finset.sum_eq_zero fun i hi ↦ by rw [hzero i hi, Real.zero_rpow hq0.ne']).le
  · have hdiv : ∀ i ∈ s, (f i / S) ^ q ≤ f i / S := fun i hi ↦ by
      have h0 : 0 ≤ f i / S := div_nonneg (hf i hi) hSpos.le
      have h1 : f i / S ≤ 1 := (div_le_one hSpos).mpr (Finset.single_le_sum hf hi)
      exact Real.rpow_le_self_of_le_one h0 h1 hq
    have hsum : ∑ i ∈ s, (f i / S) ^ q ≤ 1 := by
      calc
        ∑ i ∈ s, (f i / S) ^ q ≤ ∑ i ∈ s, f i / S := Finset.sum_le_sum hdiv
        _ = (∑ i ∈ s, f i) / S := (Finset.sum_div s f S).symm
        _ = 1 := div_self hSpos.ne'
    have hmul : ∑ i ∈ s, f i ^ q = S ^ q * ∑ i ∈ s, (f i / S) ^ q := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Real.div_rpow (hf i hi) hSpos.le, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hSpos q).ne']
    rw [hmul]
    exact (mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg hSpos.le q)).trans_eq (mul_one _)

/-- Dyadic integer logarithm `⌊log x / log 2⌋` for positive reals `x`. -/
noncomputable def dyadicLog (x : ℝ) : ℤ :=
  Int.floor (Real.log x / Real.log 2)

theorem zpow_dyadicLog_le {x : ℝ} (hx : 0 < x) : (2 : ℝ) ^ dyadicLog x ≤ x := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1 : (dyadicLog x : ℝ) ≤ Real.log x / Real.log 2 := Int.floor_le _
  have h2 : (dyadicLog x : ℝ) * Real.log 2 ≤ Real.log x := (le_div_iff₀ hlog2).mp h1
  calc
    (2 : ℝ) ^ dyadicLog x = (2 : ℝ) ^ (dyadicLog x : ℝ) := (Real.rpow_intCast 2 _).symm
    _ = Real.exp (Real.log 2 * (dyadicLog x : ℝ)) := Real.rpow_def_of_pos zero_lt_two _
    _ ≤ Real.exp (Real.log x) := Real.exp_le_exp.mpr (by linarith)
    _ = x := Real.exp_log hx

theorem lt_zpow_dyadicLog_add_one {x : ℝ} (hx : 0 < x) : x < (2 : ℝ) ^ (dyadicLog x + 1) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1 : Real.log x / Real.log 2 < (dyadicLog x : ℝ) + 1 := Int.lt_floor_add_one _
  have h2 : Real.log x < ((dyadicLog x + 1 : ℤ) : ℝ) * Real.log 2 := by
    push_cast; exact (div_lt_iff₀ hlog2).mp h1
  calc
    x = Real.exp (Real.log x) := (Real.exp_log hx).symm
    _ < Real.exp (Real.log 2 * ((dyadicLog x + 1 : ℤ) : ℝ)) := Real.exp_lt_exp.mpr (by linarith)
    _ = (2 : ℝ) ^ ((dyadicLog x + 1 : ℤ) : ℝ) := (Real.rpow_def_of_pos zero_lt_two _).symm
    _ = (2 : ℝ) ^ (dyadicLog x + 1) := Real.rpow_intCast 2 _

/-- Geometric bound on any finite set of integer powers `2 ^ (k * a)` bounded above by `B`. -/
theorem sum_two_rpow_int_mul_le (M : Finset ℤ) {a : ℝ} (ha : 0 < a) {B : ℝ} (hB : 0 ≤ B)
    (hM : ∀ k ∈ M, (2 : ℝ) ^ ((k : ℝ) * a) ≤ B) :
    ∑ k ∈ M, (2 : ℝ) ^ ((k : ℝ) * a) ≤ (1 - (2 : ℝ) ^ (-a))⁻¹ * B := by
  classical
  have hq0 : 0 ≤ (2 : ℝ) ^ (-a) := Real.rpow_nonneg zero_le_two _
  have hq1 : (2 : ℝ) ^ (-a) < 1 :=
    (Real.rpow_lt_rpow_left_iff one_lt_two).mpr (neg_lt_zero.mpr ha) |>.trans_eq (Real.rpow_zero 2)
  rcases M.eq_empty_or_nonempty with rfl | hne
  · rw [Finset.sum_empty]; exact mul_nonneg (inv_nonneg.mpr (sub_pos.mpr hq1).le) hB
  · set kmax : ℤ := M.max' hne
    have hkmax_mem : kmax ∈ M := Finset.max'_mem M hne
    have hkmax_le : (2 : ℝ) ^ ((kmax : ℝ) * a) ≤ B := hM kmax hkmax_mem
    have hfactor : ∀ k ∈ M,
        (2 : ℝ) ^ ((k : ℝ) * a) =
          (2 : ℝ) ^ ((kmax : ℝ) * a) * ((2 : ℝ) ^ (-a)) ^ (kmax - k).toNat := fun k hk ↦ by
      have hle : k ≤ kmax := Finset.le_max' M k hk
      have hcast : ((kmax - k).toNat : ℝ) = (kmax : ℝ) - (k : ℝ) := by
        have h1 : ((kmax - k).toNat : ℤ) = kmax - k := Int.toNat_of_nonneg (sub_nonneg.mpr hle)
        exact_mod_cast h1
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-a)), ← Real.rpow_mul zero_le_two,
        ← Real.rpow_add zero_lt_two, hcast]
      congr 1; ring
    have hinj : Set.InjOn (fun k : ℤ ↦ (kmax - k).toNat) (M : Set ℤ) := by
      intro k₁ hk₁ k₂ hk₂ heq
      have h1 : kmax - k₁ = ((kmax - k₁).toNat : ℤ) :=
        (Int.toNat_of_nonneg (sub_nonneg.mpr (Finset.le_max' M k₁ hk₁))).symm
      have h2 : kmax - k₂ = ((kmax - k₂).toNat : ℤ) :=
        (Int.toNat_of_nonneg (sub_nonneg.mpr (Finset.le_max' M k₂ hk₂))).symm
      have heq' : ((kmax - k₁).toNat : ℤ) = ((kmax - k₂).toNat : ℤ) :=
        congrArg Nat.cast heq
      omega
    have hsum_geom : ∑ k ∈ M, ((2 : ℝ) ^ (-a)) ^ (kmax - k).toNat ≤ (1 - (2 : ℝ) ^ (-a))⁻¹ := by
      rw [← Finset.sum_image hinj]
      exact ((hasSum_geometric_of_lt_one hq0 hq1).summable.sum_le_tsum _
        fun _ _ ↦ pow_nonneg hq0 _).trans_eq (hasSum_geometric_of_lt_one hq0 hq1).tsum_eq
    calc
      ∑ k ∈ M, (2 : ℝ) ^ ((k : ℝ) * a)
          = (2 : ℝ) ^ ((kmax : ℝ) * a) * ∑ k ∈ M, ((2 : ℝ) ^ (-a)) ^ (kmax - k).toNat := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl hfactor
      _ ≤ B * (1 - (2 : ℝ) ^ (-a))⁻¹ :=
            mul_le_mul hkmax_le hsum_geom (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hq0 _) hB
      _ = (1 - (2 : ℝ) ^ (-a))⁻¹ * B := mul_comm _ _

/-- Two distinct 1D wavelets at the same scale have disjoint dyadic intervals. -/
theorem disjoint_wavInterval_of_same_scale {e₁ e₂ : WavIdx} (hs : e₁.1.1 = e₂.1.1) (hne : e₁ ≠ e₂) :
    Disjoint (wavInterval e₁) (wavInterval e₂) := by
  have hk_ne : e₁.1.2 ≠ e₂.1.2 := fun hk ↦ hne (Subtype.ext (Prod.ext hs hk))
  have hL : (0 : ℝ) < (scaleLen e₁.1.1 : ℝ) := Nat.cast_pos.mpr (scaleLen_pos _)
  rw [wavInterval_def, wavInterval_def, ← hs]
  rcases lt_or_gt_of_ne hk_ne with hlt | hgt
  · refine Set.disjoint_left.mpr fun t ht1 ht2 ↦ ?_
    have hle : ((e₁.1.2 : ℝ) + 1) / (scaleLen e₁.1.1 : ℝ) ≤ (e₂.1.2 : ℝ) / (scaleLen e₁.1.1 : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast (by omega : e₁.1.2 + 1 ≤ e₂.1.2)) hL.le
    linarith [ht1.2, ht2.1]
  · refine Set.disjoint_left.mpr fun t ht1 ht2 ↦ ?_
    have hle : ((e₂.1.2 : ℝ) + 1) / (scaleLen e₁.1.1 : ℝ) ≤ (e₁.1.2 : ℝ) / (scaleLen e₁.1.1 : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast (by omega : e₂.1.2 + 1 ≤ e₁.1.2)) hL.le
    linarith [ht1.1, ht2.2]

/-- 1D dyadic interval packing lemma: for `q > 1` and any finite `S : Finset WavIdx`,
`∑ e ∈ S, (scaleLen e.1.1 : ℝ) ^ (-q) ≤ (2 / (1 - 2 ^ (1 - q))) * μ(U) ^ q`. -/
theorem sum_wavScaleLen_rpow_le {q : ℝ} (hq : 1 < q) (S : Finset WavIdx) :
    ∑ e ∈ S, (scaleLen e.1.1 : ℝ) ^ (-q) ≤
      (2 / (1 - (2 : ℝ) ^ (1 - q))) *
        ((unitIntervalMeasure (⋃ e ∈ S, wavInterval e)).toReal) ^ q := by
  classical
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have h1q : (2 : ℝ) ^ (1 - q) < 1 :=
    (Real.rpow_lt_rpow_left_iff one_lt_two).mpr (by linarith) |>.trans_eq (Real.rpow_zero 2)
  have hdenom_pos : 0 < 1 - (2 : ℝ) ^ (1 - q) := sub_pos.mpr h1q
  set U : Set ℝ := ⋃ e ∈ S, wavInterval e
  set μU : ℝ := (unitIntervalMeasure U).toReal
  have hU_meas : MeasurableSet U :=
    Finset.measurableSet_biUnion S fun e _ ↦ measurableSet_wavInterval e
  have hU_sub : U ⊆ Set.Ico (0 : ℝ) 1 :=
    Set.iUnion₂_subset fun e _ ↦ wavInterval_subset_Ico e
  have hμU_nn : 0 ≤ μU := ENNReal.toReal_nonneg
  have hμU_ne : unitIntervalMeasure U ≠ ⊤ := measure_ne_top _ _
  have hI_meas : ∀ e : WavIdx,
      unitIntervalMeasure (wavInterval e) = ENNReal.ofReal (1 / (scaleLen e.1.1 : ℝ)) := fun e ↦ by
    change (volume.restrict (Set.Ico (0 : ℝ) 1)) (wavInterval e) = _
    rw [Measure.restrict_apply (measurableSet_wavInterval e),
      Set.inter_eq_left.mpr (wavInterval_subset_Ico e), volume_wavInterval]
  -- Bound for each fixed scale j: #(S_j) / L_j ≤ μU, and if S_j nonempty then 1 / L_j ≤ μU
  have hscale_bd : ∀ j : ℕ,
      ((S.filter fun e ↦ e.1.1 = j).card : ℝ) * (scaleLen j : ℝ)⁻¹ ≤ μU := fun j ↦ by
    let Sj : Finset WavIdx := S.filter fun e ↦ e.1.1 = j
    have hdisj : (Sj : Set WavIdx).PairwiseDisjoint wavInterval := fun e₁ he₁ e₂ he₂ hne ↦
      disjoint_wavInterval_of_same_scale
        ((Finset.mem_filter.mp he₁).2.trans (Finset.mem_filter.mp he₂).2.symm) hne
    have hsub : (⋃ e ∈ Sj, wavInterval e) ⊆ U :=
      Set.biUnion_subset_biUnion_left (Finset.filter_subset _ S)
    have hsum_meas : unitIntervalMeasure (⋃ e ∈ Sj, wavInterval e) =
        ∑ e ∈ Sj, unitIntervalMeasure (wavInterval e) :=
      measure_biUnion_finset hdisj fun e _ ↦ measurableSet_wavInterval e
    have hle_enn : ∑ e ∈ Sj, ENNReal.ofReal ((scaleLen j : ℝ)⁻¹) ≤ unitIntervalMeasure U := by
      calc
        ∑ e ∈ Sj, ENNReal.ofReal ((scaleLen j : ℝ)⁻¹)
            = ∑ e ∈ Sj, unitIntervalMeasure (wavInterval e) := by
              refine Finset.sum_congr rfl fun e he ↦ ?_
              rw [hI_meas e, (Finset.mem_filter.mp he).2, one_div]
        _ = unitIntervalMeasure (⋃ e ∈ Sj, wavInterval e) := hsum_meas.symm
        _ ≤ unitIntervalMeasure U := measure_mono hsub
    have h1 := ENNReal.toReal_mono hμU_ne hle_enn
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.toReal_ofReal (by positivity)] at h1
    exact h1
  have hscale_rpow : ∀ j : ℕ,
      (∑ e ∈ S.filter (fun e ↦ e.1.1 = j), (scaleLen e.1.1 : ℝ) ^ (-q)) ≤
        μU * (scaleLen j : ℝ) ^ (-(q - 1)) := fun j ↦ by
    have hsum_eq : (∑ e ∈ S.filter (fun e ↦ e.1.1 = j), (scaleLen e.1.1 : ℝ) ^ (-q)) =
        ((S.filter fun e ↦ e.1.1 = j).card : ℝ) * (scaleLen j : ℝ) ^ (-q) := by
      rw [Finset.sum_congr rfl fun e he ↦ by rw [(Finset.mem_filter.mp he).2],
        Finset.sum_const, nsmul_eq_mul]
    rw [hsum_eq]
    have hLpos : (0 : ℝ) < (scaleLen j : ℝ) := Nat.cast_pos.mpr (scaleLen_pos j)
    have hsplit : (scaleLen j : ℝ) ^ (-q) = (scaleLen j : ℝ)⁻¹ * (scaleLen j : ℝ) ^ (-(q - 1)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hLpos]; congr 1; ring
    rw [hsplit, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hscale_bd j) (Real.rpow_nonneg hLpos.le _)
  -- Split S into j = 0 and j ≥ 1
  let S0 : Finset WavIdx := S.filter fun e ↦ e.1.1 = 0
  let Spos : Finset WavIdx := S.filter fun e ↦ e.1.1 ≠ 0
  have hsplit_sum : ∑ e ∈ S, (scaleLen e.1.1 : ℝ) ^ (-q) =
      (∑ e ∈ S0, (scaleLen e.1.1 : ℝ) ^ (-q)) + ∑ e ∈ Spos, (scaleLen e.1.1 : ℝ) ^ (-q) :=
    (Finset.sum_filter_add_sum_filter_not S (fun e ↦ e.1.1 = 0) _).symm
  -- Bound S0
  have hS0_le : ∑ e ∈ S0, (scaleLen e.1.1 : ℝ) ^ (-q) ≤ μU ^ q := by
    rcases S0.eq_empty_or_nonempty with h0 | hne0
    · rw [h0, Finset.sum_empty]; exact Real.rpow_nonneg hμU_nn q
    · have h1_le : (1 : ℝ) ≤ (S0.card : ℝ) := by exact_mod_cast Finset.one_le_card.mpr hne0
      have hL0_le : (scaleLen 0 : ℝ)⁻¹ ≤ μU := by
        calc
          (scaleLen 0 : ℝ)⁻¹ = 1 * (scaleLen 0 : ℝ)⁻¹ := (one_mul _).symm
          _ ≤ (S0.card : ℝ) * (scaleLen 0 : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_right h1_le (by positivity)
          _ ≤ μU := hscale_bd 0
      have hL0_pos : (0 : ℝ) < (scaleLen 0 : ℝ) := Nat.cast_pos.mpr (scaleLen_pos 0)
      calc
        ∑ e ∈ S0, (scaleLen e.1.1 : ℝ) ^ (-q) ≤ μU * (scaleLen 0 : ℝ) ^ (-(q - 1)) :=
          hscale_rpow 0
        _ = μU * ((scaleLen 0 : ℝ)⁻¹) ^ (q - 1) := by
          rw [Real.inv_rpow hL0_pos.le, ← Real.rpow_neg hL0_pos.le]
        _ ≤ μU * μU ^ (q - 1) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hL0_le hq1.le) hμU_nn
        _ = μU ^ q := by
          rcases hμU_nn.eq_or_lt with hμ0 | hμpos
          · rw [← hμ0, zero_mul, Real.zero_rpow hq0.ne']
          · rw [← Real.rpow_one_add' hμU_nn (by linarith)]; congr 1; ring
  -- Bound Spos
  have hSpos_le : ∑ e ∈ Spos, (scaleLen e.1.1 : ℝ) ^ (-q) ≤ (1 - (2 : ℝ) ^ (1 - q))⁻¹ * μU ^ q := by
    let J : Finset ℕ := Spos.image fun e ↦ e.1.1
    rcases J.eq_empty_or_nonempty with hJ0 | hJne
    · have hSp0 : Spos = ∅ := Finset.image_eq_empty.mp hJ0
      rw [hSp0, Finset.sum_empty]
      exact mul_nonneg (inv_nonneg.mpr hdenom_pos.le) (Real.rpow_nonneg hμU_nn q)
    · set j0 : ℕ := J.min' hJne
      have hj0_mem : j0 ∈ J := Finset.min'_mem J hJne
      rcases Finset.mem_image.mp hj0_mem with ⟨e0, he0_Spos, he0_eq⟩
      have hj0_ne : j0 ≠ 0 := by rw [← he0_eq]; exact (Finset.mem_filter.mp he0_Spos).2
      have hcard_j0 : 1 ≤ (S.filter fun e ↦ e.1.1 = j0).card :=
        Finset.one_le_card.mpr
          ⟨e0, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he0_Spos).1, he0_eq⟩⟩
      have hLj0_le : (scaleLen j0 : ℝ)⁻¹ ≤ μU := by
        calc
          (scaleLen j0 : ℝ)⁻¹ = 1 * (scaleLen j0 : ℝ)⁻¹ := (one_mul _).symm
          _ ≤ ((S.filter fun e ↦ e.1.1 = j0).card : ℝ) * (scaleLen j0 : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_j0) (by positivity)
          _ ≤ μU := hscale_bd j0
      have hLj0_pos : (0 : ℝ) < (scaleLen j0 : ℝ) := Nat.cast_pos.mpr (scaleLen_pos j0)
      have hfiber : ∑ e ∈ Spos, (scaleLen e.1.1 : ℝ) ^ (-q) =
          ∑ j ∈ J, ∑ e ∈ S.filter (fun e ↦ e.1.1 = j), (scaleLen e.1.1 : ℝ) ^ (-q) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun e : WavIdx ↦ e.1.1)
          (fun e he ↦ Finset.mem_image_of_mem (fun x : WavIdx ↦ x.1.1) he)]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        congr 1; ext e
        simp only [Spos, Finset.mem_filter]
        rcases Finset.mem_image.mp hj with ⟨e', he', rfl⟩
        have hjne : e'.1.1 ≠ 0 := (Finset.mem_filter.mp he').2
        exact ⟨fun ⟨⟨heS, _⟩, hej⟩ ↦ ⟨heS, hej⟩, fun ⟨heS, hej⟩ ↦ ⟨⟨heS, hej ▸ hjne⟩, hej⟩⟩
      have hscale_ratio : ∀ j ∈ J,
          (scaleLen j : ℝ) ^ (-(q - 1)) =
            (scaleLen j0 : ℝ) ^ (-(q - 1)) * ((2 : ℝ) ^ (1 - q)) ^ (j - j0) := fun j hj ↦ by
        have hle : j0 ≤ j := Finset.min'_le J j hj
        rcases Finset.mem_image.mp hj with ⟨ej, hej, rfl⟩
        have hj_ne : ej.1.1 ≠ 0 := (Finset.mem_filter.mp hej).2
        have hLj : scaleLen ej.1.1 = 2 ^ (ej.1.1 + 1) := by
          obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hj_ne
          rw [hk, scaleLen_succ]
        have hLj0 : scaleLen j0 = 2 ^ (j0 + 1) := by
          obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hj0_ne
          rw [hk, scaleLen_succ]
        have hnat : scaleLen ej.1.1 = scaleLen j0 * 2 ^ (ej.1.1 - j0) := by
          rw [hLj, hLj0, ← pow_add]; congr 1; omega
        have hreal : (scaleLen ej.1.1 : ℝ) = (scaleLen j0 : ℝ) * (2 : ℝ) ^ (ej.1.1 - j0) := by
          exact_mod_cast hnat
        rw [hreal, Real.mul_rpow hLj0_pos.le (by positivity),
          ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul zero_le_two,
          ← Real.rpow_natCast ((2 : ℝ) ^ (1 - q)), ← Real.rpow_mul zero_le_two]
        congr 2; ring
      have hgeom : ∑ j ∈ J, ((2 : ℝ) ^ (1 - q)) ^ (j - j0) ≤ (1 - (2 : ℝ) ^ (1 - q))⁻¹ := by
        have hinj : Set.InjOn (fun j : ℕ ↦ j - j0) (J : Set ℕ) := by
          intro a ha b hb heq
          have ha' : j0 ≤ a := Finset.min'_le J a ha
          have hb' : j0 ≤ b := Finset.min'_le J b hb
          have heq' : a - j0 = b - j0 := heq
          omega
        rw [← Finset.sum_image hinj]
        have h2nn : 0 ≤ (2 : ℝ) ^ (1 - q) := Real.rpow_nonneg zero_le_two _
        exact ((hasSum_geometric_of_lt_one h2nn h1q).summable.sum_le_tsum _
          fun _ _ ↦ pow_nonneg h2nn _).trans_eq (hasSum_geometric_of_lt_one h2nn h1q).tsum_eq
      calc
        ∑ e ∈ Spos, (scaleLen e.1.1 : ℝ) ^ (-q)
            = ∑ j ∈ J, ∑ e ∈ S.filter (fun e ↦ e.1.1 = j), (scaleLen e.1.1 : ℝ) ^ (-q) := hfiber
        _ ≤ ∑ j ∈ J, μU * (scaleLen j : ℝ) ^ (-(q - 1)) :=
            Finset.sum_le_sum fun j _ ↦ hscale_rpow j
        _ = μU * (scaleLen j0 : ℝ) ^ (-(q - 1)) * ∑ j ∈ J, ((2 : ℝ) ^ (1 - q)) ^ (j - j0) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j hj ↦ by rw [hscale_ratio j hj]; ring
        _ ≤ μU * μU ^ (q - 1) * (1 - (2 : ℝ) ^ (1 - q))⁻¹ := by
            refine mul_le_mul ?_ hgeom (Finset.sum_nonneg fun _ _ ↦ by positivity)
              (mul_nonneg hμU_nn (Real.rpow_nonneg hμU_nn _))
            refine mul_le_mul_of_nonneg_left ?_ hμU_nn
            rw [show (scaleLen j0 : ℝ) ^ (-(q - 1)) = ((scaleLen j0 : ℝ)⁻¹) ^ (q - 1) by
              rw [Real.inv_rpow hLj0_pos.le, ← Real.rpow_neg hLj0_pos.le]]
            exact Real.rpow_le_rpow (by positivity) hLj0_le hq1.le
        _ = (1 - (2 : ℝ) ^ (1 - q))⁻¹ * μU ^ q := by
            rcases hμU_nn.eq_or_lt with hμ0 | hμpos
            · rw [← hμ0, zero_mul, zero_mul, Real.zero_rpow hq0.ne', mul_zero]
            · rw [← Real.rpow_one_add' hμU_nn (by linarith), show 1 + (q - 1) = q by ring,
                mul_comm]
  have h1_le_inv : (1 : ℝ) ≤ (1 - (2 : ℝ) ^ (1 - q))⁻¹ := by
    rw [one_le_inv₀ hdenom_pos]; linarith [Real.rpow_pos_of_pos zero_lt_two (1 - q)]
  calc
    ∑ e ∈ S, (scaleLen e.1.1 : ℝ) ^ (-q)
        ≤ μU ^ q + (1 - (2 : ℝ) ^ (1 - q))⁻¹ * μU ^ q := by
          rw [hsplit_sum]; exact add_le_add hS0_le hSpos_le
    _ ≤ (1 - (2 : ℝ) ^ (1 - q))⁻¹ * μU ^ q + (1 - (2 : ℝ) ^ (1 - q))⁻¹ * μU ^ q :=
          add_le_add ((one_mul _).symm.le.trans
            (mul_le_mul_of_nonneg_right h1_le_inv (Real.rpow_nonneg hμU_nn q))) le_rfl
    _ = (2 / (1 - (2 : ℝ) ^ (1 - q))) * μU ^ q := by ring

/-- Explicit $d$-dimensional dyadic rectangle packing constant. -/
noncomputable def polyPackConst (q : ℝ) : ℕ → ℝ
  | 0 => 1
  | d + 1 => (4 : ℝ) ^ q * (2 / (1 - (2 : ℝ) ^ (1 - q))) * polyPackConst q d

theorem polyPackConst_pos {q : ℝ} (hq : 1 < q) (d : ℕ) : 0 < polyPackConst q d := by
  induction d with
  | zero => exact zero_lt_one
  | succ d ih =>
    unfold polyPackConst
    have h1q : (2 : ℝ) ^ (1 - q) < 1 :=
      (Real.rpow_lt_rpow_left_iff one_lt_two).mpr (by linarith) |>.trans_eq (Real.rpow_zero 2)
    have hdenom : 0 < 1 - (2 : ℝ) ^ (1 - q) := sub_pos.mpr h1q
    positivity

/-- **$d$-dimensional dyadic rectangle packing lemma**: for every `q > 1`, `d : ℕ`, and finite
`S : Finset (PolyWavIdx d)`, `∑ e ∈ S, (polyWavScaleLen e : ℝ) ^ (-q)` is bounded by
`polyPackConst q d * (cubeMeasure d (⋃ e ∈ S, polyWavBox e)).toReal ^ q`. -/
theorem sum_polyWavScaleLen_rpow_le {q : ℝ} (hq : 1 < q) (d : ℕ) (S : Finset (PolyWavIdx d)) :
    ∑ e ∈ S, (polyWavScaleLen e : ℝ) ^ (-q) ≤
      polyPackConst q d * ((cubeMeasure d (⋃ e ∈ S, polyWavBox e)).toReal) ^ q := by
  classical
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  induction d with
  | zero =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · rw [Finset.sum_empty]; exact mul_nonneg (polyPackConst_pos hq 0).le (by positivity)
    · have hsub : Subsingleton (PolyWavIdx 0) := inferInstance
      have hS_univ : S = {Fin.elim0} := by
        ext e; simp only [Finset.mem_singleton]
        constructor
        · intro _; exact Subsingleton.elim _ _
        · rintro rfl; rcases hne with ⟨e', he'⟩; rwa [Subsingleton.elim e' Fin.elim0] at he'
      subst hS_univ
      have hbox : polyWavBox (Fin.elim0 : PolyWavIdx 0) = Set.univ := by
        rw [polyWavBox_def]; ext x; simp
      simp [polyPackConst, polyWavScaleLen_def, hbox]
  | succ d ih =>
    set C₁ : ℝ := 2 / (1 - (2 : ℝ) ^ (1 - q))
    have h1q : (2 : ℝ) ^ (1 - q) < 1 :=
      (Real.rpow_lt_rpow_left_iff one_lt_two).mpr (by linarith) |>.trans_eq (Real.rpow_zero 2)
    have hC₁_pos : 0 < C₁ := div_pos zero_lt_two (sub_pos.mpr h1q)
    set U : Set (Fin (d + 1) → ℝ) := ⋃ e ∈ S, polyWavBox e
    have hU_meas : MeasurableSet U :=
      Finset.measurableSet_biUnion S fun e _ ↦ measurableSet_polyWavBox e
    set μU : ℝ := (cubeMeasure (d + 1) U).toReal
    have hμU_nn : 0 ≤ μU := ENNReal.toReal_nonneg
    -- Slice function h(t') = ∫ t₀ in Ico 0 1, U.indicator 1 (Fin.cons t₀ t')
    let h : (Fin d → ℝ) → ℝ := fun t' ↦
      ∫ t₀ in Set.Ico (0 : ℝ) 1, U.indicator (fun _ ↦ (1 : ℝ)) (Fin.cons t₀ t')
    have hU_int : Integrable (U.indicator (fun _ ↦ (1 : ℝ))) (cubeMeasure (d + 1)) :=
      (integrable_const (1 : ℝ)).indicator hU_meas
    have h_int_eq : ∫ t', h t' ∂(cubeMeasure d) = μU := by
      have h1 := integral_cubeMeasure_succ hU_int
      have h2 : ∫ t, U.indicator (fun _ ↦ (1 : ℝ)) t ∂(cubeMeasure (d + 1)) = μU := by
        rw [integral_indicator_const _ hU_meas, smul_eq_mul, mul_one, Measure.real]
      have hpi : Integrable (fun q : ℝ × (Fin d → ℝ) ↦
          U.indicator (fun _ ↦ (1 : ℝ)) (Fin.cons q.1 q.2))
          (unitIntervalMeasure.prod (cubeMeasure d)) := by
        have hcomp : Measurable (fun q : ℝ × (Fin d → ℝ) ↦
            Fin.cons (α := fun _ ↦ ℝ) q.1 q.2) :=
          measurable_pi_iff.mpr fun i ↦ Fin.cases measurable_fst
            (fun j ↦ (measurable_pi_apply j).comp measurable_snd) i
        refine Integrable.mono' (integrable_const (1 : ℝ))
          ((measurable_const.indicator hU_meas).comp hcomp).aestronglyMeasurable
          (Eventually.of_forall fun q ↦ ?_)
        by_cases hq' : Fin.cons q.1 q.2 ∈ U
        · simp [hq']
        · simp [hq']
      have hswap := integral_integral_swap
        (f := fun t₀ t' ↦ U.indicator (fun _ ↦ (1 : ℝ)) (Fin.cons t₀ t')) hpi
      change (∫ y, ∫ x, U.indicator (fun _ ↦ (1 : ℝ)) (Fin.cons x y) ∂unitIntervalMeasure
        ∂(cubeMeasure d)) = μU
      rw [← hswap]
      exact h1.symm.trans h2
    have h_int : Integrable h (cubeMeasure d) := by
      have hpi : Integrable (fun q : ℝ × (Fin d → ℝ) ↦
          U.indicator (fun _ ↦ (1 : ℝ)) (Fin.cons q.1 q.2))
          (unitIntervalMeasure.prod (cubeMeasure d)) := by
        have hcomp : Measurable (fun q : ℝ × (Fin d → ℝ) ↦
            Fin.cons (α := fun _ ↦ ℝ) q.1 q.2) :=
          measurable_pi_iff.mpr fun i ↦ Fin.cases measurable_fst
            (fun j ↦ (measurable_pi_apply j).comp measurable_snd) i
        refine Integrable.mono' (integrable_const (1 : ℝ))
          ((measurable_const.indicator hU_meas).comp hcomp).aestronglyMeasurable
          (Eventually.of_forall fun q ↦ ?_)
        by_cases hq' : Fin.cons q.1 q.2 ∈ U
        · simp [hq']
        · simp [hq']
      exact hpi.integral_prod_right
    have h_nn : ∀ t', 0 ≤ h t' := fun t' ↦
      integral_nonneg fun t₀ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
    -- Decompose S by tail e' ∈ S'
    let S' : Finset (PolyWavIdx d) := S.image Fin.tail
    let slice : PolyWavIdx d → Finset WavIdx := fun e' ↦
      (S.filter fun e ↦ Fin.tail e = e').image (fun e ↦ e 0)
    let A : PolyWavIdx d → ℝ := fun e' ↦ ∑ e₀ ∈ slice e', (scaleLen e₀.1.1 : ℝ) ^ (-q)
    let b : PolyWavIdx d → ℝ := fun e' ↦ (A e') ^ (1 / q)
    have hA_pos : ∀ e' ∈ S', 0 < A e' := fun e' he' ↦ by
      rcases Finset.mem_image.mp he' with ⟨e, heS, rfl⟩
      have h0mem : e 0 ∈ slice (Fin.tail e) :=
        Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heS, rfl⟩, rfl⟩
      exact lt_of_lt_of_le (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (scaleLen_pos _)) _)
        (Finset.single_le_sum (f := fun e₀ : WavIdx ↦ (scaleLen e₀.1.1 : ℝ) ^ (-q))
          (fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _) h0mem)
    have hb_pos : ∀ e' ∈ S', 0 < b e' := fun e' he' ↦ Real.rpow_pos_of_pos (hA_pos e' he') _
    have hsum_decomp : ∑ e ∈ S, (polyWavScaleLen e : ℝ) ^ (-q) =
        ∑ e' ∈ S', b e' ^ q * (polyWavScaleLen e' : ℝ) ^ (-q) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := Fin.tail)
        (fun e he ↦ Finset.mem_image_of_mem _ he)]
      refine Finset.sum_congr rfl fun e' he' ↦ ?_
      have hb_pow : b e' ^ q = A e' := by
        dsimp only [b]
        rw [← Real.rpow_mul (hA_pos e' he').le, one_div_mul_cancel hq0.ne', Real.rpow_one]
      rw [hb_pow]
      have hinj : Set.InjOn (fun e : PolyWavIdx (d + 1) ↦ e 0)
          ((S.filter fun e ↦ Fin.tail e = e') : Set (PolyWavIdx (d + 1))) := by
        intro e₁ h₁ e₂ h₂ h0
        have ht1 : Fin.tail e₁ = e' := (Finset.mem_filter.mp h₁).2
        have ht2 : Fin.tail e₂ = e' := (Finset.mem_filter.mp h₂).2
        funext i; refine Fin.cases h0 (fun j ↦ ?_) i
        exact congrFun (ht1.trans ht2.symm) j
      have hsum_A : A e' = ∑ e ∈ S.filter (fun e ↦ Fin.tail e = e'),
          (scaleLen (e 0).1.1 : ℝ) ^ (-q) := Finset.sum_image hinj
      rw [hsum_A, Finset.sum_mul]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have htail : Fin.tail e = e' := (Finset.mem_filter.mp he).2
      have hprod : (polyWavScaleLen e : ℝ) =
          (scaleLen (e 0).1.1 : ℝ) * (polyWavScaleLen e' : ℝ) := by
        rw [polyWavScaleLen_def, polyWavScaleLen_def, Fin.prod_univ_succ, Nat.cast_mul, ← htail]
        rfl
      rw [hprod, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    -- Pointwise slice bound: for t' ∈ polyWavBox e', b e' ≤ C₁ ^ (1/q) * h t'
    have hb_le_h : ∀ e' ∈ S', ∀ t' ∈ polyWavBox e', b e' ≤ C₁ ^ (1 / q) * h t' := by
      intro e' he' t' ht'
      set W : Set ℝ := ⋃ e₀ ∈ slice e', wavInterval e₀
      have hW_meas : MeasurableSet W :=
        Finset.measurableSet_biUnion (slice e') fun e₀ _ ↦ measurableSet_wavInterval e₀
      have hW_le_h : (unitIntervalMeasure W).toReal ≤ h t' := by
        have hW_int : (unitIntervalMeasure W).toReal =
            ∫ t₀ in Set.Ico (0 : ℝ) 1, W.indicator (fun _ ↦ (1 : ℝ)) t₀ := by
          rw [integral_indicator_const _ hW_meas, smul_eq_mul, mul_one, Measure.real]
          rfl
        rw [hW_int]
        refine integral_mono ((integrable_const (1 : ℝ)).indicator hW_meas) ?_ fun t₀ ↦ ?_
        · have hmeas_slice : MeasurableSet {t₀ : ℝ | Fin.cons t₀ t' ∈ U} :=
            hU_meas.preimage (measurable_pi_iff.mpr fun i ↦
              Fin.cases measurable_id (fun _ ↦ measurable_const) i)
          have heq_ind : (fun t₀ : ℝ ↦ U.indicator (fun _ ↦ (1 : ℝ)) (Fin.cons t₀ t')) =
              {t₀ : ℝ | Fin.cons t₀ t' ∈ U}.indicator (fun _ ↦ (1 : ℝ)) := by
            funext t₀; by_cases ht₀ : Fin.cons t₀ t' ∈ U <;> simp [ht₀]
          rw [heq_ind]
          exact (integrable_const (1 : ℝ)).indicator hmeas_slice
        · by_cases ht₀ : t₀ ∈ W
          · simp only [Set.indicator_of_mem ht₀]
            have hmemU : Fin.cons t₀ t' ∈ U := by
              rcases Set.mem_iUnion₂.mp ht₀ with ⟨e₀, he₀, ht₀_I⟩
              rcases Finset.mem_image.mp he₀ with ⟨e, he_filt, rfl⟩
              rcases Finset.mem_filter.mp he_filt with ⟨heS, htail⟩
              refine Set.mem_iUnion₂.mpr ⟨e, heS, ?_⟩
              have he_cons : e = Fin.cons (α := fun _ ↦ WavIdx) (e 0) e' := by
                funext i; refine Fin.cases rfl (fun j ↦ ?_) i
                exact congrFun htail j
              rw [he_cons, polyWavBox_cons]
              exact ⟨ht₀_I, ht'⟩
            simp [hmemU]
          · simp only [Set.indicator_of_notMem ht₀]
            exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
      have hA_le : A e' ≤ C₁ * (h t') ^ q := by
        calc
          A e' ≤ C₁ * ((unitIntervalMeasure W).toReal) ^ q := sum_wavScaleLen_rpow_le hq (slice e')
          _ ≤ C₁ * (h t') ^ q :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ENNReal.toReal_nonneg hW_le_h hq0.le)
              hC₁_pos.le
      calc
        b e' = (A e') ^ (1 / q) := rfl
        _ ≤ (C₁ * (h t') ^ q) ^ (1 / q) :=
          Real.rpow_le_rpow (hA_pos e' he').le hA_le (by positivity)
        _ = C₁ ^ (1 / q) * h t' := by
          rw [Real.mul_rpow hC₁_pos.le (Real.rpow_nonneg (h_nn t') q),
            ← Real.rpow_mul (h_nn t'), mul_one_div_cancel hq0.ne', Real.rpow_one]
    -- Dyadic bucketing of S' by m(e') = dyadicLog (b e')
    let M : Finset ℤ := S'.image fun e' ↦ dyadicLog (b e')
    let S'k : ℤ → Finset (PolyWavIdx d) := fun k ↦ S'.filter fun e' ↦ dyadicLog (b e') = k
    let Vk : ℤ → Set (Fin d → ℝ) := fun k ↦ ⋃ e' ∈ S'k k, polyWavBox e'
    have hVk_meas : ∀ k, MeasurableSet (Vk k) := fun k ↦
      Finset.measurableSet_biUnion (S'k k) fun e' _ ↦ measurableSet_polyWavBox e'
    -- Step A: apply IH to each bucket S'k k and use superadditivity of x^q
    have hbucket_sum : ∑ e' ∈ S', b e' ^ q * (polyWavScaleLen e' : ℝ) ^ (-q) ≤
        (2 : ℝ) ^ q * polyPackConst q d *
          (∑ k ∈ M, (2 : ℝ) ^ k * (cubeMeasure d (Vk k)).toReal) ^ q := by
      have hfib : ∑ e' ∈ S', b e' ^ q * (polyWavScaleLen e' : ℝ) ^ (-q) =
          ∑ k ∈ M, ∑ e' ∈ S'k k, b e' ^ q * (polyWavScaleLen e' : ℝ) ^ (-q) :=
        (Finset.sum_fiberwise_of_maps_to (g := fun e' ↦ dyadicLog (b e'))
          (fun e' he' ↦ Finset.mem_image_of_mem (fun x ↦ dyadicLog (b x)) he') _).symm
      have hterm : ∀ k ∈ M, ∑ e' ∈ S'k k, b e' ^ q * (polyWavScaleLen e' : ℝ) ^ (-q) ≤
          (2 : ℝ) ^ q * polyPackConst q d * ((2 : ℝ) ^ k * (cubeMeasure d (Vk k)).toReal) ^ q := by
        intro k _
        have h1 : ∑ e' ∈ S'k k, b e' ^ q * (polyWavScaleLen e' : ℝ) ^ (-q) ≤
            ((2 : ℝ) ^ (k + 1)) ^ q * ∑ e' ∈ S'k k, (polyWavScaleLen e' : ℝ) ^ (-q) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun e' he' ↦ ?_
          rcases Finset.mem_filter.mp he' with ⟨he'S', hm⟩
          have hlt : b e' < (2 : ℝ) ^ (k + 1) := hm ▸ lt_zpow_dyadicLog_add_one (hb_pos e' he'S')
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (hb_pos e' he'S').le hlt.le hq0.le)
            (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        have h2 : ∑ e' ∈ S'k k, (polyWavScaleLen e' : ℝ) ^ (-q) ≤
            polyPackConst q d * ((cubeMeasure d (Vk k)).toReal) ^ q := ih (S'k k)
        have h2k : ((2 : ℝ) ^ (k + 1)) ^ q = (2 : ℝ) ^ q * ((2 : ℝ) ^ k) ^ q := by
          rw [zpow_add_one₀ two_ne_zero, mul_comm ((2 : ℝ) ^ k),
            Real.mul_rpow zero_le_two (by positivity)]
        calc
          ∑ e' ∈ S'k k, b e' ^ q * (polyWavScaleLen e' : ℝ) ^ (-q)
              ≤ ((2 : ℝ) ^ (k + 1)) ^ q *
                  (polyPackConst q d * ((cubeMeasure d (Vk k)).toReal) ^ q) :=
                h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
          _ = (2 : ℝ) ^ q * polyPackConst q d *
                (((2 : ℝ) ^ k) ^ q * ((cubeMeasure d (Vk k)).toReal) ^ q) := by
                rw [h2k]; ring
          _ = (2 : ℝ) ^ q * polyPackConst q d *
                ((2 : ℝ) ^ k * (cubeMeasure d (Vk k)).toReal) ^ q := by
                rw [Real.mul_rpow (by positivity) ENNReal.toReal_nonneg]
      calc
        ∑ e' ∈ S', b e' ^ q * (polyWavScaleLen e' : ℝ) ^ (-q)
            = ∑ k ∈ M, ∑ e' ∈ S'k k, b e' ^ q * (polyWavScaleLen e' : ℝ) ^ (-q) := hfib
        _ ≤ ∑ k ∈ M, (2 : ℝ) ^ q * polyPackConst q d *
              ((2 : ℝ) ^ k * (cubeMeasure d (Vk k)).toReal) ^ q := Finset.sum_le_sum hterm
        _ = (2 : ℝ) ^ q * polyPackConst q d *
              ∑ k ∈ M, ((2 : ℝ) ^ k * (cubeMeasure d (Vk k)).toReal) ^ q :=
              (Finset.mul_sum _ _ _).symm
        _ ≤ (2 : ℝ) ^ q * polyPackConst q d *
              (∑ k ∈ M, (2 : ℝ) ^ k * (cubeMeasure d (Vk k)).toReal) ^ q :=
              mul_le_mul_of_nonneg_left
                (sum_rpow_le_rpow_sum M _ (fun k _ ↦ mul_nonneg (by positivity)
                  ENNReal.toReal_nonneg) hq.le)
                (mul_nonneg (Real.rpow_nonneg zero_le_two q) (polyPackConst_pos hq d).le)
    -- Step B: bound ∑_{k ∈ M} 2^k * μ(Vk) ≤ 2 * C₁^(1/q) * μU
    have hlin_sum : ∑ k ∈ M, (2 : ℝ) ^ k * (cubeMeasure d (Vk k)).toReal ≤
        2 * C₁ ^ (1 / q) * μU := by
      have hrewrite : ∑ k ∈ M, (2 : ℝ) ^ k * (cubeMeasure d (Vk k)).toReal =
          ∫ t', (∑ k ∈ M, (Vk k).indicator (fun _ ↦ (2 : ℝ) ^ k) t') ∂(cubeMeasure d) := by
        rw [integral_finsetSum M fun k _ ↦ (integrable_const ((2 : ℝ) ^ k)).indicator (hVk_meas k)]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [integral_indicator_const _ (hVk_meas k), smul_eq_mul, mul_comm, Measure.real]
      rw [hrewrite, ← h_int_eq, ← integral_const_mul]
      refine integral_mono (integrable_finsetSum M fun k _ ↦
        (integrable_const ((2 : ℝ) ^ k)).indicator (hVk_meas k)) (h_int.const_mul _) fun t' ↦ ?_
      let Mt : Finset ℤ := M.filter fun k ↦ t' ∈ Vk k
      have hpt_eq : ∑ k ∈ M, (Vk k).indicator (fun _ ↦ (2 : ℝ) ^ k) t' =
          ∑ k ∈ Mt, (2 : ℝ) ^ ((k : ℝ) * (1 : ℝ)) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases ht'k : t' ∈ Vk k
        · rw [Set.indicator_of_mem ht'k, ite_eq_left ht'k, mul_one, Real.rpow_intCast]
        · rw [Set.indicator_of_notMem ht'k, ite_eq_right ht'k]
      rw [hpt_eq]
      have hMt_bd : ∀ k ∈ Mt, (2 : ℝ) ^ ((k : ℝ) * (1 : ℝ)) ≤ C₁ ^ (1 / q) * h t' := fun k hk ↦ by
        rw [mul_one, Real.rpow_intCast]
        have ht'V : t' ∈ Vk k := (Finset.mem_filter.mp hk).2
        rcases Set.mem_iUnion₂.mp ht'V with ⟨e', he'k, ht'box⟩
        rcases Finset.mem_filter.mp he'k with ⟨he'S', hlog⟩
        have h2k : (2 : ℝ) ^ k ≤ b e' := hlog ▸ zpow_dyadicLog_le (hb_pos e' he'S')
        exact h2k.trans (hb_le_h e' he'S' t' ht'box)
      have hgeom := sum_two_rpow_int_mul_le Mt zero_lt_one
        (mul_nonneg (Real.rpow_nonneg hC₁_pos.le _) (h_nn t')) hMt_bd
      have htwo : (1 - (2 : ℝ) ^ (-(1 : ℝ)))⁻¹ = 2 := by
        rw [Real.rpow_neg_one]; norm_num
      rw [htwo] at hgeom
      linarith
    -- Combine Steps A and B
    calc
      ∑ e ∈ S, (polyWavScaleLen e : ℝ) ^ (-q)
          = ∑ e' ∈ S', b e' ^ q * (polyWavScaleLen e' : ℝ) ^ (-q) := hsum_decomp
      _ ≤ (2 : ℝ) ^ q * polyPackConst q d *
            (∑ k ∈ M, (2 : ℝ) ^ k * (cubeMeasure d (Vk k)).toReal) ^ q := hbucket_sum
      _ ≤ (2 : ℝ) ^ q * polyPackConst q d * (2 * C₁ ^ (1 / q) * μU) ^ q :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow
                (Finset.sum_nonneg fun k _ ↦ mul_nonneg (by positivity) ENNReal.toReal_nonneg)
                hlin_sum hq0.le)
              (mul_nonneg (Real.rpow_nonneg zero_le_two q) (polyPackConst_pos hq d).le)
      _ = polyPackConst q (d + 1) * μU ^ q := by
            have hpack : polyPackConst q (d + 1) =
                (4 : ℝ) ^ q * (2 / (1 - (2 : ℝ) ^ (1 - q))) * polyPackConst q d := rfl
            rw [hpack,
              Real.mul_rpow (mul_nonneg zero_le_two (Real.rpow_nonneg hC₁_pos.le _)) hμU_nn,
              Real.mul_rpow zero_le_two (Real.rpow_nonneg hC₁_pos.le _),
              ← Real.rpow_mul hC₁_pos.le, one_div_mul_cancel hq0.ne', Real.rpow_one,
              show (4 : ℝ) ^ q = (2 : ℝ) ^ q * (2 : ℝ) ^ q by
                rw [← Real.mul_rpow zero_le_two zero_le_two]; norm_num]
            dsimp only [C₁]; ring

end DyadicPacking

/-! ### Section 2: $\ell^r$-Domination for Every `r > p` -/

section LrDomination

/-- Uniform $\ell^r$-domination of `polyWavBasisComplex` for every `0 < p ≤ 1`, `r > p`, `1 ≤ d`. -/
theorem exists_sum_norm_rpow_le_polyWavBasisComplex {p r : ℝ} (d : ℕ) [Fact (0 < p)]
    (hp1 : p ≤ 1) (hd : 1 ≤ d) (hr : p < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (σ : Finset ℕ) (a : ℕ → ℂ),
      (∑ n ∈ σ, ‖a n‖ ^ r) ^ (1 / r) ≤
        C * ‖∑ n ∈ σ, a n • polyWavBasisComplex p d hd n‖ := by
  classical
  have hp0 : 0 < p := Fact.out
  have hr0 : 0 < r := hp0.trans hr
  set q : ℝ := r / p
  have hq : 1 < q := (one_lt_div hp0).mpr hr
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  obtain ⟨A, _, hA_pos, _, hAB⟩ := exists_polyWavSqFun_equiv (p := p) d hp1
  obtain ⟨_, c₂, _, hc₂_pos, hnorm_eq⟩ := exists_norm_polyWavVec_equiv (p := p) d hp1
  have h2p : (2 : ℝ) ^ (-p) < 1 :=
    (Real.rpow_lt_rpow_left_iff one_lt_two).mpr (neg_lt_zero.mpr hp0) |>.trans_eq (Real.rpow_zero 2)
  have hgeom_pos : 0 < (1 - (2 : ℝ) ^ (-p))⁻¹ := inv_pos.mpr (sub_pos.mpr h2p)
  set C_rpow : ℝ :=
    (2 : ℝ) ^ r * polyPackConst q d * (c₂ ^ p * (1 - (2 : ℝ) ^ (-p))⁻¹ * A⁻¹) ^ q
  have hCr_pos : 0 < C_rpow := by
    dsimp [C_rpow]
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos zero_lt_two r) (polyPackConst_pos hq d))
      (Real.rpow_pos_of_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos hc₂_pos p) hgeom_pos)
        (inv_pos.mpr hA_pos)) q)
  refine ⟨C_rpow ^ (1 / r), Real.rpow_pos_of_pos hCr_pos _, fun σ a ↦ ?_⟩
  let eOf : ℕ → PolyWavIdx d := (polyWavIdxEquivNat d hd).symm
  let S : Finset (PolyWavIdx d) := σ.image eOf
  let a' : PolyWavIdx d → ℂ := fun e ↦ a (polyWavIdxEquivNat d hd e)
  let c : PolyWavIdx d → ℂ := fun e ↦ ((‖polyWavVec p d e‖ : ℂ))⁻¹ * a' e
  have hsum_vec : (∑ n ∈ σ, a n • polyWavBasisComplex p d hd n) =
      ∑ e ∈ S, c e • polyWavVec p d e := by
    dsimp only [S]
    rw [Finset.sum_image fun x _ y _ h ↦ (polyWavIdxEquivNat d hd).symm.injective h]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [polyWavBasisComplex_apply hd n, smul_smul]
    dsimp only [c, a', eOf]
    rw [Equiv.apply_symm_apply, mul_comm]
  have hsum_coeff : ∑ n ∈ σ, ‖a n‖ ^ r = ∑ e ∈ S, ‖a' e‖ ^ r := by
    dsimp only [S]
    rw [Finset.sum_image fun x _ y _ h ↦ (polyWavIdxEquivNat d hd).symm.injective h]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    dsimp only [a', eOf]; rw [Equiv.apply_symm_apply]
  have hbound_rpow : ∑ e ∈ S, ‖a' e‖ ^ r ≤ C_rpow * ‖∑ e ∈ S, c e • polyWavVec p d e‖ ^ r := by
    let Spos : Finset (PolyWavIdx d) := S.filter fun e ↦ a' e ≠ 0
    have hsum_pos : ∑ e ∈ S, ‖a' e‖ ^ r = ∑ e ∈ Spos, ‖a' e‖ ^ r := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      by_cases ha : a' e ≠ 0
      · rw [ite_eq_left ha]
      · rw [ite_eq_right ha, not_not.mp ha, norm_zero, Real.zero_rpow hr0.ne']
    let w : PolyWavIdx d → ℝ := fun e ↦ ‖a' e‖ * (polyWavScaleLen e : ℝ) ^ (1 / p)
    have hw_pos : ∀ e ∈ Spos, 0 < w e := fun e he ↦
      mul_pos (norm_pos_iff.mpr (Finset.mem_filter.mp he).2)
        (Real.rpow_pos_of_pos (polyWavScaleLen_cast_pos e) _)
    -- Pointwise lower bound on square function for `e ∈ Spos` and `t ∈ polyWavBox e`
    have hsq_ge : ∀ e ∈ Spos, ∀ t ∈ polyWavBox e,
        c₂⁻¹ * w e ≤ polyWavSqFun S c t := fun e he t ht ↦ by
      have heS : e ∈ S := (Finset.mem_filter.mp he).1
      have hterm_le : (polyWavScaleLen e : ℝ) * ‖c e‖ ^ 2 ≤ polyWavSqFunSq S c t := by
        rw [polyWavSqFunSq_def]
        have h1 := Finset.single_le_sum
          (f := fun e' ↦ (polyWavBox e').indicator
            (fun _ ↦ (polyWavScaleLen e' : ℝ) * ‖c e'‖ ^ 2) t)
          (fun e' _ ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) t) heS
        simpa only [Set.indicator_of_mem ht] using h1
      have hnorm_pos : 0 < ‖polyWavVec p d e‖ := norm_polyWavVec_pos hp1 e
      have hce : ‖c e‖ = ‖a' e‖ / ‖polyWavVec p d e‖ := by
        dsimp only [c]
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hnorm_pos.le,
          div_eq_inv_mul]
      have hsqrt_le : Real.sqrt (polyWavScaleLen e : ℝ) * ‖c e‖ ≤ polyWavSqFun S c t := by
        rw [polyWavSqFun_def]
        calc
          Real.sqrt (polyWavScaleLen e : ℝ) * ‖c e‖
              = Real.sqrt ((polyWavScaleLen e : ℝ) * ‖c e‖ ^ 2) := by
                rw [Real.sqrt_mul (polyWavScaleLen_cast_pos e).le, Real.sqrt_sq (norm_nonneg _)]
          _ ≤ Real.sqrt (polyWavSqFunSq S c t) := Real.sqrt_le_sqrt hterm_le
      have hratio : c₂⁻¹ * w e ≤ Real.sqrt (polyWavScaleLen e : ℝ) * ‖c e‖ := by
        rw [hce, Real.sqrt_eq_rpow]
        have hup : ‖polyWavVec p d e‖ ≤ c₂ * (polyWavScaleLen e : ℝ) ^ (1 / 2 - 1 / p) :=
          (hnorm_eq e).2
        have hinv : (c₂ * (polyWavScaleLen e : ℝ) ^ (1 / 2 - 1 / p))⁻¹ ≤ ‖polyWavVec p d e‖⁻¹ :=
          inv_anti₀ hnorm_pos hup
        calc
          c₂⁻¹ * w e = (polyWavScaleLen e : ℝ) ^ (1 / 2 : ℝ) *
              (‖a' e‖ * (c₂ * (polyWavScaleLen e : ℝ) ^ (1 / 2 - 1 / p))⁻¹) := by
                dsimp only [w]
                rw [mul_inv, ← Real.rpow_neg (polyWavScaleLen_cast_pos e).le]
                have hexp : (polyWavScaleLen e : ℝ) ^ (1 / 2 : ℝ) *
                    (polyWavScaleLen e : ℝ) ^ (-(1 / 2 - 1 / p)) =
                    (polyWavScaleLen e : ℝ) ^ (1 / p) := by
                  rw [← Real.rpow_add (polyWavScaleLen_cast_pos e)]; congr 1; ring
                calc
                  c₂⁻¹ * (‖a' e‖ * (polyWavScaleLen e : ℝ) ^ (1 / p))
                      = c₂⁻¹ * (‖a' e‖ * ((polyWavScaleLen e : ℝ) ^ (1 / 2 : ℝ) *
                          (polyWavScaleLen e : ℝ) ^ (-(1 / 2 - 1 / p)))) := by rw [hexp]
                  _ = _ := by ring
          _ ≤ (polyWavScaleLen e : ℝ) ^ (1 / 2 : ℝ) * (‖a' e‖ * ‖polyWavVec p d e‖⁻¹) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hinv (norm_nonneg _))
                  (Real.rpow_nonneg (polyWavScaleLen_cast_pos e).le _)
          _ = (polyWavScaleLen e : ℝ) ^ (1 / 2 : ℝ) * (‖a' e‖ / ‖polyWavVec p d e‖) := by
                rw [← div_eq_mul_inv]
      exact hratio.trans hsqrt_le
    -- Bucket Spos by dyadicLog (w e)
    let M : Finset ℤ := Spos.image fun e ↦ dyadicLog (w e)
    let Sk : ℤ → Finset (PolyWavIdx d) := fun k ↦ Spos.filter fun e ↦ dyadicLog (w e) = k
    let Uk : ℤ → Set (Fin d → ℝ) := fun k ↦ ⋃ e ∈ Sk k, polyWavBox e
    have hUk_meas : ∀ k, MeasurableSet (Uk k) := fun k ↦
      Finset.measurableSet_biUnion (Sk k) fun e _ ↦ measurableSet_polyWavBox e
    have hbucket : ∑ e ∈ Spos, ‖a' e‖ ^ r ≤
        (2 : ℝ) ^ r * polyPackConst q d *
          (∑ k ∈ M, (2 : ℝ) ^ ((k : ℝ) * p) * (cubeMeasure d (Uk k)).toReal) ^ q := by
      have hfib : ∑ e ∈ Spos, ‖a' e‖ ^ r = ∑ k ∈ M, ∑ e ∈ Sk k, ‖a' e‖ ^ r :=
        (Finset.sum_fiberwise_of_maps_to (g := fun e ↦ dyadicLog (w e))
          (fun e he ↦ Finset.mem_image_of_mem (fun x ↦ dyadicLog (w x)) he) _).symm
      have hterm : ∀ k ∈ M, ∑ e ∈ Sk k, ‖a' e‖ ^ r ≤
          (2 : ℝ) ^ r * polyPackConst q d *
            ((2 : ℝ) ^ ((k : ℝ) * p) * (cubeMeasure d (Uk k)).toReal) ^ q := fun k _ ↦ by
        have h1 : ∑ e ∈ Sk k, ‖a' e‖ ^ r ≤
            ((2 : ℝ) ^ (k + 1)) ^ r * ∑ e ∈ Sk k, (polyWavScaleLen e : ℝ) ^ (-q) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun e he ↦ ?_
          rcases Finset.mem_filter.mp he with ⟨heSpos, hm⟩
          have hlt : w e < (2 : ℝ) ^ (k + 1) := hm ▸ lt_zpow_dyadicLog_add_one (hw_pos e heSpos)
          have ha_eq : ‖a' e‖ = w e * (polyWavScaleLen e : ℝ) ^ (-(1 / p)) := by
            dsimp only [w]
            rw [mul_assoc, ← Real.rpow_add (polyWavScaleLen_cast_pos e), add_neg_cancel,
              Real.rpow_zero, mul_one]
          rw [ha_eq, Real.mul_rpow (hw_pos e heSpos).le
            (Real.rpow_nonneg (polyWavScaleLen_cast_pos e).le _),
            ← Real.rpow_mul (polyWavScaleLen_cast_pos e).le,
            show -(1 / p) * r = -q by dsimp [q]; field_simp [hp0.ne']]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (hw_pos e heSpos).le hlt.le hr0.le)
            (Real.rpow_nonneg (polyWavScaleLen_cast_pos e).le _)
        have h2 := sum_polyWavScaleLen_rpow_le hq d (Sk k)
        have h2k : ((2 : ℝ) ^ (k + 1)) ^ r = (2 : ℝ) ^ r * ((2 : ℝ) ^ ((k : ℝ) * p)) ^ q := by
          rw [zpow_add_one₀ two_ne_zero, mul_comm ((2 : ℝ) ^ k),
            Real.mul_rpow zero_le_two (by positivity), ← Real.rpow_intCast (2 : ℝ) k,
            ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two]
          congr 2; dsimp [q]; field_simp [hp0.ne']
        calc
          ∑ e ∈ Sk k, ‖a' e‖ ^ r
              ≤ ((2 : ℝ) ^ (k + 1)) ^ r *
                  (polyPackConst q d * ((cubeMeasure d (Uk k)).toReal) ^ q) :=
                h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
          _ = (2 : ℝ) ^ r * polyPackConst q d *
                (((2 : ℝ) ^ ((k : ℝ) * p)) ^ q * ((cubeMeasure d (Uk k)).toReal) ^ q) := by
                rw [h2k]; ring
          _ = (2 : ℝ) ^ r * polyPackConst q d *
                ((2 : ℝ) ^ ((k : ℝ) * p) * (cubeMeasure d (Uk k)).toReal) ^ q := by
                rw [Real.mul_rpow (by positivity) ENNReal.toReal_nonneg]
      calc
        ∑ e ∈ Spos, ‖a' e‖ ^ r = ∑ k ∈ M, ∑ e ∈ Sk k, ‖a' e‖ ^ r := hfib
        _ ≤ ∑ k ∈ M, (2 : ℝ) ^ r * polyPackConst q d *
              ((2 : ℝ) ^ ((k : ℝ) * p) * (cubeMeasure d (Uk k)).toReal) ^ q :=
              Finset.sum_le_sum hterm
        _ = (2 : ℝ) ^ r * polyPackConst q d *
              ∑ k ∈ M, ((2 : ℝ) ^ ((k : ℝ) * p) * (cubeMeasure d (Uk k)).toReal) ^ q :=
              (Finset.mul_sum _ _ _).symm
        _ ≤ (2 : ℝ) ^ r * polyPackConst q d *
              (∑ k ∈ M, (2 : ℝ) ^ ((k : ℝ) * p) * (cubeMeasure d (Uk k)).toReal) ^ q :=
              mul_le_mul_of_nonneg_left
                (sum_rpow_le_rpow_sum M _ (fun k _ ↦ mul_nonneg (by positivity)
                  ENNReal.toReal_nonneg) hq.le)
                (mul_nonneg (Real.rpow_nonneg zero_le_two r) (polyPackConst_pos hq d).le)
    -- Bound the weighted measure sum by the square-function integral
    have hmeas_sum : ∑ k ∈ M, (2 : ℝ) ^ ((k : ℝ) * p) * (cubeMeasure d (Uk k)).toReal ≤
        c₂ ^ p * (1 - (2 : ℝ) ^ (-p))⁻¹ * A⁻¹ * ‖∑ e ∈ S, c e • polyWavVec p d e‖ ^ p := by
      have hrew : ∑ k ∈ M, (2 : ℝ) ^ ((k : ℝ) * p) * (cubeMeasure d (Uk k)).toReal =
          ∫ t, (∑ k ∈ M, (Uk k).indicator (fun _ ↦ (2 : ℝ) ^ ((k : ℝ) * p)) t)
            ∂(cubeMeasure d) := by
        rw [integral_finsetSum M fun k _ ↦
          (integrable_const ((2 : ℝ) ^ ((k : ℝ) * p))).indicator (hUk_meas k)]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [integral_indicator_const _ (hUk_meas k), smul_eq_mul, mul_comm, Measure.real]
      have hint_le : ∫ t, (∑ k ∈ M, (Uk k).indicator (fun _ ↦ (2 : ℝ) ^ ((k : ℝ) * p)) t)
            ∂(cubeMeasure d) ≤
          c₂ ^ p * (1 - (2 : ℝ) ^ (-p))⁻¹ * ∫ t, polyWavSqFun S c t ^ p ∂(cubeMeasure d) := by
        rw [← integral_const_mul]
        refine integral_mono
          (integrable_finsetSum M fun k _ ↦
            (integrable_const ((2 : ℝ) ^ ((k : ℝ) * p))).indicator (hUk_meas k))
          ((integrable_polyWavSqFun_rpow S c hp0).const_mul _) fun t ↦ ?_
        let Mt : Finset ℤ := M.filter fun k ↦ t ∈ Uk k
        have hpt_eq : ∑ k ∈ M, (Uk k).indicator (fun _ ↦ (2 : ℝ) ^ ((k : ℝ) * p)) t =
            ∑ k ∈ Mt, (2 : ℝ) ^ ((k : ℝ) * p) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases htk : t ∈ Uk k
          · rw [Set.indicator_of_mem htk, ite_eq_left htk]
          · rw [Set.indicator_of_notMem htk, ite_eq_right htk]
        rw [hpt_eq]
        have hMt_bd : ∀ k ∈ Mt, (2 : ℝ) ^ ((k : ℝ) * p) ≤ c₂ ^ p * polyWavSqFun S c t ^ p := by
          intro k hk
          rcases Set.mem_iUnion₂.mp (Finset.mem_filter.mp hk).2 with ⟨e, hek, htbox⟩
          rcases Finset.mem_filter.mp hek with ⟨heSpos, hlog⟩
          have h2k : (2 : ℝ) ^ k ≤ w e := hlog ▸ zpow_dyadicLog_le (hw_pos e heSpos)
          have hle : (2 : ℝ) ^ k ≤ c₂ * polyWavSqFun S c t := by
            have h1 := mul_le_mul_of_nonneg_left (hsq_ge e heSpos t htbox) hc₂_pos.le
            rw [← mul_assoc, mul_inv_cancel₀ hc₂_pos.ne', one_mul] at h1
            exact h2k.trans h1
          calc
            (2 : ℝ) ^ ((k : ℝ) * p) = ((2 : ℝ) ^ k) ^ p := by
              rw [← Real.rpow_intCast (2 : ℝ) k, ← Real.rpow_mul zero_le_two]
            _ ≤ (c₂ * polyWavSqFun S c t) ^ p :=
              Real.rpow_le_rpow (by positivity) hle hp0.le
            _ = c₂ ^ p * polyWavSqFun S c t ^ p :=
              Real.mul_rpow hc₂_pos.le (polyWavSqFun_nonneg S c t)
        have hgeom := sum_two_rpow_int_mul_le Mt hp0
          (mul_nonneg (Real.rpow_nonneg hc₂_pos.le p)
            (Real.rpow_nonneg (polyWavSqFun_nonneg S c t) p)) hMt_bd
        linarith
      have hsq_norm : ∫ t, polyWavSqFun S c t ^ p ∂(cubeMeasure d) ≤
          A⁻¹ * ‖∑ e ∈ S, c e • polyWavVec p d e‖ ^ p := by
        rw [le_inv_mul_iff₀ hA_pos]; exact (hAB S c).1
      rw [hrew]
      calc
        ∫ t, (∑ k ∈ M, (Uk k).indicator (fun _ ↦ (2 : ℝ) ^ ((k : ℝ) * p)) t) ∂(cubeMeasure d)
            ≤ c₂ ^ p * (1 - (2 : ℝ) ^ (-p))⁻¹ *
                (A⁻¹ * ‖∑ e ∈ S, c e • polyWavVec p d e‖ ^ p) :=
              hint_le.trans (mul_le_mul_of_nonneg_left hsq_norm (by positivity))
        _ = c₂ ^ p * (1 - (2 : ℝ) ^ (-p))⁻¹ * A⁻¹ * ‖∑ e ∈ S, c e • polyWavVec p d e‖ ^ p := by
              ring
    rw [hsum_pos]
    calc
      ∑ e ∈ Spos, ‖a' e‖ ^ r
          ≤ (2 : ℝ) ^ r * polyPackConst q d *
              (c₂ ^ p * (1 - (2 : ℝ) ^ (-p))⁻¹ * A⁻¹ *
                ‖∑ e ∈ S, c e • polyWavVec p d e‖ ^ p) ^ q :=
            hbucket.trans (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow
                (Finset.sum_nonneg fun k _ ↦ mul_nonneg (by positivity) ENNReal.toReal_nonneg)
                hmeas_sum hq0.le)
              (mul_nonneg (Real.rpow_nonneg zero_le_two r) (polyPackConst_pos hq d).le))
      _ = C_rpow * ‖∑ e ∈ S, c e • polyWavVec p d e‖ ^ r := by
            dsimp only [C_rpow]
            rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (PolydiscHardy.norm_nonneg _) p),
              ← Real.rpow_mul (PolydiscHardy.norm_nonneg _),
              show p * q = r by dsimp [q]; field_simp [hp0.ne']]
            ring
  rw [hsum_coeff, hsum_vec]
  calc
    (∑ e ∈ S, ‖a' e‖ ^ r) ^ (1 / r)
        ≤ (C_rpow * ‖∑ e ∈ S, c e • polyWavVec p d e‖ ^ r) ^ (1 / r) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) r)
            hbound_rpow (by positivity)
    _ = C_rpow ^ (1 / r) * ‖∑ e ∈ S, c e • polyWavVec p d e‖ := by
          rw [Real.mul_rpow hCr_pos.le (Real.rpow_nonneg (PolydiscHardy.norm_nonneg _) r),
            ← Real.rpow_mul (PolydiscHardy.norm_nonneg _), mul_one_div_cancel hr0.ne',
            Real.rpow_one]

/-- Uniform $\ell^r$-domination of `polyWavBasisK` over every `𝕜 ∈ {ℝ, ℂ}` for all `0 < p ≤ 1`,
`r > p`, and `1 ≤ d`. -/
theorem exists_sum_norm_rpow_le_polyWavBasisK (𝕜 : Type) [RCLike 𝕜] {p r : ℝ} (d : ℕ)
    [Fact (0 < p)] (hp1 : p ≤ 1) (hd : 1 ≤ d) (hr : p < r)
    [NormedAlgebra 𝕜 ℂ] [Module 𝕜 (PolydiscHardy p d)] [IsScalarTower 𝕜 ℂ (PolydiscHardy p d)] :
    ∃ C : ℝ, 0 < C ∧ ∀ (σ : Finset ℕ) (a : ℕ → 𝕜),
      (∑ n ∈ σ, ‖a n‖ ^ r) ^ (1 / r) ≤
        C * ‖∑ n ∈ σ, a n • polyWavBasisK 𝕜 p d hd n‖ := by
  classical
  have hp0 : 0 < p := Fact.out
  have hr0 : 0 < r := hp0.trans hr
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_sum_norm_rpow_le_polyWavBasisComplex (p := p) (r := r) d hp1 hd hr
  by_cases hI : (RCLike.I : 𝕜) = 0
  · refine ⟨2 ^ (1 / r) * C, mul_pos (Real.rpow_pos_of_pos zero_lt_two _) hC_pos, fun σ a ↦ ?_⟩
    have hsmul_K : ∀ (c : 𝕜) (f : PolydiscHardy p d), c • f = ((RCLike.re c : ℝ) : ℂ) • f := by
      intro c f
      have hc : c = (RCLike.re c : 𝕜) := by
        have h := RCLike.re_add_im c; rw [hI, mul_zero, add_zero] at h; exact h.symm
      calc
        c • f = (RCLike.re c : 𝕜) • f := by conv_lhs => rw [hc]
        _ = (algebraMap 𝕜 ℂ (RCLike.re c : 𝕜)) • f := (algebraMap_smul ℂ _ f).symm
        _ = ((RCLike.re c : ℝ) : ℂ) • f := by rw [algebraMap_rclike_ofReal_eq 𝕜]
    have hnorm_K : ∀ c : 𝕜, ‖c‖ = |RCLike.re c| := fun c ↦ by
      have hc : c = (RCLike.re c : 𝕜) := by
        have h := RCLike.re_add_im c; rw [hI, mul_zero, add_zero] at h; exact h.symm
      conv_lhs => rw [hc]
      rw [RCLike.norm_ofReal]
    let τ : Finset ℕ := σ.image (· / 2)
    let b : ℕ → ℂ := fun k ↦
      ((if 2 * k ∈ σ then RCLike.re (a (2 * k)) else 0 : ℝ) : ℂ) +
        ((if 2 * k + 1 ∈ σ then RCLike.re (a (2 * k + 1)) else 0 : ℝ) : ℂ) * Complex.I
    have hsum_eq : (∑ n ∈ σ, a n • polyWavBasisK 𝕜 p d hd n) =
        ∑ k ∈ τ, b k • polyWavBasisComplex p d hd k := by
      rw [polyWavBasisK_of_I_eq_zero 𝕜 hd hI]
      have hfib : (∑ n ∈ σ, a n • NormedSpace.quasiRealBasis (polyWavBasisComplex p d hd) n) =
          ∑ k ∈ τ, ∑ n ∈ σ.filter (fun n ↦ n / 2 = k),
            a n • NormedSpace.quasiRealBasis (polyWavBasisComplex p d hd) n :=
        (Finset.sum_fiberwise_of_maps_to (g := (· / 2))
          (fun n hn ↦ Finset.mem_image_of_mem (· / 2) hn) _).symm
      rw [hfib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hfilt : σ.filter (fun n ↦ n / 2 = k) =
          (if 2 * k ∈ σ then {2 * k} else ∅) ∪ (if 2 * k + 1 ∈ σ then {2 * k + 1} else ∅) := by
        ext n
        simp only [Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨hn, hdiv⟩
          rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
          · have hm : m = k := by omega
            subst hm; left; simp [hn]
          · have hm : m = k := by omega
            subst hm; right; simp [hn]
        · rintro (h | h)
          · by_cases h2k : 2 * k ∈ σ
            · rw [ite_eq_left h2k, Finset.mem_singleton] at h; subst h; exact ⟨h2k, by omega⟩
            · rw [ite_eq_right h2k] at h; exact absurd h (Finset.notMem_empty _)
          · by_cases h2k1 : 2 * k + 1 ∈ σ
            · rw [ite_eq_left h2k1, Finset.mem_singleton] at h; subst h; exact ⟨h2k1, by omega⟩
            · rw [ite_eq_right h2k1] at h; exact absurd h (Finset.notMem_empty _)
      have hdisj : Disjoint (if 2 * k ∈ σ then ({2 * k} : Finset ℕ) else ∅)
          (if 2 * k + 1 ∈ σ then {2 * k + 1} else ∅) := by
        split_ifs <;> simp
      rw [hfilt, Finset.sum_union hdisj]
      dsimp only [b]
      rw [add_smul, mul_comm _ Complex.I, ← smul_smul]
      congr 1
      · by_cases h2k : 2 * k ∈ σ
        · rw [ite_eq_left h2k, ite_eq_left h2k, Finset.sum_singleton,
            NormedSpace.quasiRealBasis_even, hsmul_K]
        · rw [ite_eq_right h2k, ite_eq_right h2k, Finset.sum_empty, Complex.ofReal_zero, zero_smul]
      · by_cases h2k1 : 2 * k + 1 ∈ σ
        · rw [ite_eq_left h2k1, ite_eq_left h2k1, Finset.sum_singleton,
            NormedSpace.quasiRealBasis_odd, hsmul_K, smul_smul, mul_comm, ← smul_smul]
        · rw [ite_eq_right h2k1, ite_eq_right h2k1, Finset.sum_empty, Complex.ofReal_zero,
            zero_smul, smul_zero]
    have hcoeff_le : ∑ n ∈ σ, ‖a n‖ ^ r ≤ 2 * ∑ k ∈ τ, ‖b k‖ ^ r := by
      have hfib : ∑ n ∈ σ, ‖a n‖ ^ r =
          ∑ k ∈ τ, ∑ n ∈ σ.filter (fun n ↦ n / 2 = k), ‖a n‖ ^ r :=
        (Finset.sum_fiberwise_of_maps_to (g := (· / 2))
          (fun n hn ↦ Finset.mem_image_of_mem (· / 2) hn) _).symm
      rw [hfib, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hsub : σ.filter (fun n ↦ n / 2 = k) ⊆ {2 * k, 2 * k + 1} := fun n hn ↦ by
        have hdiv : n / 2 = k := (Finset.mem_filter.mp hn).2
        simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      have hbk_re : |if 2 * k ∈ σ then RCLike.re (a (2 * k)) else 0| ≤ ‖b k‖ := by
        simpa only [b, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, zero_mul, sub_zero, add_zero] using
          Complex.abs_re_le_norm (b k)
      have hbk_im : |if 2 * k + 1 ∈ σ then RCLike.re (a (2 * k + 1)) else 0| ≤ ‖b k‖ := by
        simpa only [b, Complex.add_im, Complex.ofReal_im, Complex.ofReal_re, Complex.mul_im,
          Complex.I_im, mul_one, Complex.I_re, mul_zero, zero_mul, add_zero, zero_add] using
          Complex.abs_im_le_norm (b k)
      calc
        ∑ n ∈ σ.filter (fun n ↦ n / 2 = k), ‖a n‖ ^ r
            ≤ ∑ n ∈ σ.filter (fun n ↦ n / 2 = k), ‖b k‖ ^ r := by
              refine Finset.sum_le_sum fun n hn ↦ ?_
              have hnσ : n ∈ σ := (Finset.mem_filter.mp hn).1
              have hdiv : n / 2 = k := (Finset.mem_filter.mp hn).2
              refine Real.rpow_le_rpow (norm_nonneg _) ?_ hr0.le
              rw [hnorm_K]
              rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
              · have hm : m = k := by omega
                subst hm; rwa [ite_eq_left hnσ] at hbk_re
              · have hm : m = k := by omega
                subst hm; rwa [ite_eq_left hnσ] at hbk_im
        _ = ((σ.filter fun n ↦ n / 2 = k).card : ℝ) * ‖b k‖ ^ r := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 2 * ‖b k‖ ^ r := by
              have hcard : (σ.filter fun n ↦ n / 2 = k).card ≤ 2 :=
                (Finset.card_le_card hsub).trans Finset.card_le_two
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
                (Real.rpow_nonneg (norm_nonneg _) r)
    rw [hsum_eq]
    calc
      (∑ n ∈ σ, ‖a n‖ ^ r) ^ (1 / r)
          ≤ (2 * ∑ k ∈ τ, ‖b k‖ ^ r) ^ (1 / r) :=
            Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) r)
              hcoeff_le (by positivity)
      _ = 2 ^ (1 / r) * (∑ k ∈ τ, ‖b k‖ ^ r) ^ (1 / r) :=
            Real.mul_rpow zero_le_two
              (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) r)
      _ ≤ 2 ^ (1 / r) * (C * ‖∑ k ∈ τ, b k • polyWavBasisComplex p d hd k‖) :=
            mul_le_mul_of_nonneg_left (hC τ b) (Real.rpow_nonneg zero_le_two _)
      _ = 2 ^ (1 / r) * C * ‖∑ k ∈ τ, b k • polyWavBasisComplex p d hd k‖ := by ring
  · refine ⟨C, hC_pos, fun σ a ↦ ?_⟩
    rw [polyWavBasisK_of_I_ne_zero 𝕜 hd hI]
    have hsmul_C : ∀ (c : 𝕜) (f : PolydiscHardy p d), c • f = (algebraMap 𝕜 ℂ c) • f :=
      fun c f ↦ (algebraMap_smul ℂ c f).symm
    have hnorm_eq : ∀ n, ‖a n‖ = ‖algebraMap 𝕜 ℂ (a n)‖ :=
      fun n ↦ (norm_algebraMap_rclike_complex 𝕜 (a n)).symm
    simp_rw [hsmul_C, hnorm_eq]
    exact hC σ (fun n ↦ algebraMap 𝕜 ℂ (a n))

/-- Uniform $\ell^1$-domination of `polyWavBasisK` for `0 < p < 1` and `1 ≤ d`. -/
theorem exists_sum_norm_le_polyWavBasisK (𝕜 : Type) [RCLike 𝕜] {p : ℝ} (d : ℕ) [Fact (0 < p)]
    (hp1 : p < 1) (hd : 1 ≤ d)
    [NormedAlgebra 𝕜 ℂ] [Module 𝕜 (PolydiscHardy p d)] [IsScalarTower 𝕜 ℂ (PolydiscHardy p d)] :
    ∃ C : ℝ, 0 < C ∧ ∀ (σ : Finset ℕ) (a : ℕ → 𝕜),
      ∑ n ∈ σ, ‖a n‖ ≤ C * ‖∑ n ∈ σ, a n • polyWavBasisK 𝕜 p d hd n‖ := by
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_sum_norm_rpow_le_polyWavBasisK 𝕜 (p := p) (r := 1) d hp1.le hd hp1
  refine ⟨C, hC_pos, fun σ a ↦ ?_⟩
  simpa only [Real.rpow_one, div_one] using hC σ a

end LrDomination


end PolydiscHardyPacking
