module

public import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscComplete
public import PaperLib.Analysis.UnconditionalBasisRigidity.QuasiNormed

/-!
# Polydisc Wavelet Unconditional Basis for `PolydiscHardy p d`

Constructs the biorthogonal dual functionals `polydiscWaveletDual p d hp1 R`, establishes the
`ℝ≥0∞` Lebesgue-integral tail convergence of `dyadicSquarePow`, proves the wavelet analysis
bound on all of `PolydiscHardy p d` (`0 < p < 1`), and establishes that any enumeration of
`(polydiscWavelet p d hp1, polydiscWaveletDual p d hp1)` is a complex quasi-normed unconditional
basis (`NormedSpace.IsQuasiUnconditionalBasis`) of `PolydiscHardy p d`.
-/

open scoped Topology ENNReal
open MeasureTheory Set Filter Finset

noncomputable section

public section

namespace PolydiscHardy

open PolydiscWavelet WaveletDecay

/-! ### Section 1: `ℝ≥0∞` `lintegral` representation and tail convergence -/

private def unitCubeMeasure (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi fun _ : Fin d ↦ volume.restrict (Set.Ico (0 : ℝ) 1)

private def unitCube (d : ℕ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun _ : Fin d ↦ Set.Ico (0 : ℝ) 1

private def intervalSet (I : DyadicInterval) : Set ℝ :=
  Set.Ico ((I.pos.1 : ℝ) / (2 : ℝ) ^ I.level)
    (((I.pos.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ I.level)

private def rectSet {d : ℕ} (R : DyadicRect d) : Set (Fin d → ℝ) :=
  Set.univ.pi fun i ↦ intervalSet (R i)

private def gridCell {d : ℕ} (L : ℕ) (x : Fin d → Fin (2 ^ L)) : Set (Fin d → ℝ) :=
  Set.univ.pi fun i ↦
    Set.Ico (((x i).1 : ℝ) / (2 : ℝ) ^ L) ((((x i).1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ L)

private def dyadicTerm {d : ℕ} (p : ℝ) (w : DyadicRect d → ℝ) (R : DyadicRect d) :
    (Fin d → ℝ) → ℝ≥0∞ :=
  (rectSet R).indicator fun _ ↦ ENNReal.ofReal ((w R) ^ 2 * R.vol ^ (-(2 / p)))

private lemma measurableSet_intervalSet (I : DyadicInterval) : MeasurableSet (intervalSet I) :=
  measurableSet_Ico

private lemma measurableSet_rectSet {d : ℕ} (R : DyadicRect d) : MeasurableSet (rectSet R) :=
  MeasurableSet.univ_pi fun i ↦ measurableSet_intervalSet (R i)

private lemma measurableSet_gridCell {d : ℕ} (L : ℕ) (x : Fin d → Fin (2 ^ L)) :
    MeasurableSet (gridCell L x) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico

private lemma measurableSet_unitCube (d : ℕ) : MeasurableSet (unitCube d) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico

private lemma measurable_dyadicTerm {d : ℕ} (p : ℝ) (w : DyadicRect d → ℝ)
    (R : DyadicRect d) : Measurable (dyadicTerm p w R) :=
  measurable_const.indicator (measurableSet_rectSet R)

private lemma mem_intervalSet_iff_memGrid {I : DyadicInterval} {L : ℕ} (hL : I.level ≤ L)
    {x : Fin (2 ^ L)} {t : ℝ}
    (ht : t ∈ Set.Ico ((x.1 : ℝ) / (2 : ℝ) ^ L) (((x.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ L)) :
    t ∈ intervalSet I ↔ I.memGrid x := by
  set m : ℕ := L - I.level
  have hpow : (2 : ℝ) ^ L = (2 : ℝ) ^ I.level * (2 : ℝ) ^ m := by
    rw [← pow_add, Nat.add_sub_of_le hL]
  have h2L : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
  have h2I : (0 : ℝ) < (2 : ℝ) ^ I.level := by positivity
  have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  set q : ℕ := x.1 / 2 ^ m with hq_def
  have hq_le : q * 2 ^ m ≤ x.1 := Nat.div_mul_le_self x.1 (2 ^ m)
  have hlt_q1 : x.1 < (q + 1) * 2 ^ m := by
    rw [Nat.add_mul, one_mul]
    have hmod : x.1 % 2 ^ m < 2 ^ m := Nat.mod_lt _ (by positivity)
    have hdiv := Nat.div_add_mod x.1 (2 ^ m)
    rw [mul_comm, ← hq_def] at hdiv
    omega
  have hle_t : (q : ℝ) / (2 : ℝ) ^ I.level ≤ t := by
    refine le_trans ?_ ht.1
    rw [hpow, div_le_div_iff₀ h2I (mul_pos h2I h2m)]
    have hq_cast : (q : ℝ) * (2 : ℝ) ^ m ≤ (x.1 : ℝ) := by exact_mod_cast hq_le
    nlinarith
  have ht_lt : t < ((q + 1 : ℕ) : ℝ) / (2 : ℝ) ^ I.level := by
    refine lt_of_lt_of_le ht.2 ?_
    rw [hpow, div_le_div_iff₀ (mul_pos h2I h2m) h2I]
    have hq1_cast : ((x.1 + 1 : ℕ) : ℝ) ≤ ((q + 1 : ℕ) : ℝ) * (2 : ℝ) ^ m := by
      exact_mod_cast Nat.succ_le_of_lt hlt_q1
    nlinarith
  simp only [intervalSet, Set.mem_Ico]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨hL, ?_⟩
    have hlt1 : (I.pos.1 : ℝ) < ((q + 1 : ℕ) : ℝ) :=
      (div_lt_div_iff_of_pos_right h2I).mp (h1.trans_lt ht_lt)
    have hlt2 : (q : ℝ) < ((I.pos.1 + 1 : ℕ) : ℝ) :=
      (div_lt_div_iff_of_pos_right h2I).mp (hle_t.trans_lt h2)
    have hnat1 : I.pos.1 < q + 1 := by exact_mod_cast hlt1
    have hnat2 : q < I.pos.1 + 1 := by exact_mod_cast hlt2
    change q = I.pos.1
    omega
  · rintro ⟨_, hq⟩
    change q = I.pos.1 at hq
    rw [← hq]
    exact ⟨hle_t, ht_lt⟩

private lemma mem_rectSet_iff_memGrid {d : ℕ} {R : DyadicRect d} {L : ℕ}
    (hL : ∀ i, (R i).level ≤ L) {x : Fin d → Fin (2 ^ L)} {y : Fin d → ℝ}
    (hy : y ∈ gridCell L x) :
    y ∈ rectSet R ↔ R.memGrid x := by
  simp only [rectSet, Set.mem_univ_pi]
  exact forall_congr' fun i ↦ mem_intervalSet_iff_memGrid (hL i) (hy i (Set.mem_univ i))

private lemma unitCubeMeasure_gridCell {d : ℕ} (L : ℕ) (x : Fin d → Fin (2 ^ L)) :
    unitCubeMeasure d (gridCell L x) = ENNReal.ofReal (((2 : ℝ) ^ (L * d))⁻¹) := by
  have h1 : ∀ i : Fin d,
      (volume.restrict (Set.Ico (0 : ℝ) 1))
        (Set.Ico (((x i).1 : ℝ) / (2 : ℝ) ^ L) ((((x i).1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ L)) =
        ENNReal.ofReal (((2 : ℝ) ^ L)⁻¹) := fun i ↦ by
    have hsub :
        Set.Ico (((x i).1 : ℝ) / (2 : ℝ) ^ L) ((((x i).1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ L) ⊆
          Set.Ico (0 : ℝ) 1 := by
      intro t ht
      refine ⟨le_trans (by positivity) ht.1, lt_of_lt_of_le ht.2 ?_⟩
      rw [div_le_one (by positivity : (0 : ℝ) < (2 : ℝ) ^ L)]
      exact_mod_cast Nat.succ_le_of_lt (x i).2
    rw [Measure.restrict_apply measurableSet_Ico, Set.inter_eq_left.mpr hsub, Real.volume_Ico]
    congr 1
    push_cast
    field_simp [(by positivity : (2 : ℝ) ^ L ≠ 0)]
    ring
  rw [unitCubeMeasure, gridCell, Measure.pi_pi]
  simp_rw [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (by positivity), inv_pow, ← pow_mul]

private lemma unitCubeMeasure_compl_unitCube (d : ℕ) :
    unitCubeMeasure d (unitCube d)ᶜ = 0 := by
  have huniv : unitCubeMeasure d Set.univ = 1 := by
    have hset : (Set.univ : Set (Fin d → ℝ)) =
        Set.univ.pi fun _ : Fin d ↦ (Set.univ : Set ℝ) := by
      ext y; simp
    rw [hset, unitCubeMeasure, Measure.pi_pi]
    refine Finset.prod_eq_one fun _ _ ↦ ?_
    rw [Measure.restrict_apply_univ, Real.volume_Ico]
    norm_num
  have hcube : unitCubeMeasure d (unitCube d) = 1 := by
    rw [unitCubeMeasure, unitCube, Measure.pi_pi]
    refine Finset.prod_eq_one fun _ _ ↦ ?_
    rw [Measure.restrict_apply measurableSet_Ico, Set.inter_self, Real.volume_Ico]
    norm_num
  rw [measure_compl (measurableSet_unitCube d) (by rw [hcube]; exact ENNReal.one_ne_top),
    huniv, hcube, tsub_self]

private lemma iUnion_gridCell_eq_unitCube {d : ℕ} (L : ℕ) :
    (⋃ x ∈ (Finset.univ : Finset (Fin d → Fin (2 ^ L))), gridCell L x) = unitCube d := by
  ext y
  simp only [Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and, gridCell, unitCube,
    Set.mem_univ_pi, Set.mem_Ico]
  constructor
  · rintro ⟨x, hx⟩ i
    refine ⟨le_trans (by positivity) (hx i).1, lt_of_lt_of_le (hx i).2 ?_⟩
    rw [div_le_one (by positivity : (0 : ℝ) < (2 : ℝ) ^ L)]
    exact_mod_cast Nat.succ_le_of_lt (x i).2
  · intro hy
    have h2L : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
    refine ⟨fun i ↦ ⟨⌊y i * (2 : ℝ) ^ L⌋₊, ?_⟩, fun i ↦ ?_⟩
    · rw [Nat.floor_lt (mul_nonneg (hy i).1 h2L.le)]
      exact_mod_cast (mul_lt_iff_lt_one_left h2L).mpr (hy i).2
    · constructor
      · rw [div_le_iff₀ h2L]
        exact Nat.floor_le (mul_nonneg (hy i).1 h2L.le)
      · rw [lt_div_iff₀ h2L]
        push_cast
        exact Nat.lt_floor_add_one (y i * (2 : ℝ) ^ L)

private lemma pairwiseDisjoint_gridCell {d : ℕ} (L : ℕ) :
    Set.PairwiseDisjoint
      ((Finset.univ : Finset (Fin d → Fin (2 ^ L))) : Set (Fin d → Fin (2 ^ L)))
      (gridCell L) := by
  intro x₁ _ x₂ _ hne
  rw [Function.onFun, Set.disjoint_left]
  intro y hy₁ hy₂
  apply hne
  ext i
  have h2L : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
  have h1 : ((x₁ i).1 : ℝ) < (((x₂ i).1 + 1 : ℕ) : ℝ) :=
    (div_lt_div_iff_of_pos_right h2L).mp ((hy₁ i (Set.mem_univ i)).1.trans_lt
      (hy₂ i (Set.mem_univ i)).2)
  have h2 : ((x₂ i).1 : ℝ) < (((x₁ i).1 + 1 : ℕ) : ℝ) :=
    (div_lt_div_iff_of_pos_right h2L).mp ((hy₂ i (Set.mem_univ i)).1.trans_lt
      (hy₁ i (Set.mem_univ i)).2)
  have hnat1 : (x₁ i).1 < (x₂ i).1 + 1 := by exact_mod_cast h1
  have hnat2 : (x₂ i).1 < (x₁ i).1 + 1 := by exact_mod_cast h2
  omega

private lemma lintegral_dyadicSquarePow {d : ℕ} {p : ℝ} (hp : 0 < p) (F : Finset (DyadicRect d))
    (w : DyadicRect d → ℝ) :
    (∫⁻ y, (∑ R ∈ F, dyadicTerm p w R y) ^ (p / 2) ∂(unitCubeMeasure d)) =
      ENNReal.ofReal (dyadicSquarePow p F w) := by
  set L : ℕ := DyadicRect.maxLevel F
  have hFL : ∀ R ∈ F, ∀ i : Fin d, (R i).level ≤ L := fun R hR i ↦
    DyadicRect.level_le_maxLevel hR i
  have hcompl : ∫⁻ y in (unitCube d)ᶜ, (∑ R ∈ F, dyadicTerm p w R y) ^ (p / 2)
      ∂(unitCubeMeasure d) = 0 :=
    setLIntegral_measure_zero _ _ (unitCubeMeasure_compl_unitCube d)
  rw [← lintegral_add_compl _ (measurableSet_unitCube d), hcompl, add_zero,
    ← iUnion_gridCell_eq_unitCube L,
    lintegral_biUnion_finset (pairwiseDisjoint_gridCell L) (fun x _ ↦ measurableSet_gridCell L x)]
  have hcell : ∀ x : Fin d → Fin (2 ^ L),
      (∫⁻ y in gridCell L x,
          (∑ R ∈ F, dyadicTerm p w R y) ^ (p / 2) ∂(unitCubeMeasure d)) =
        ENNReal.ofReal ((dyadicSqAt p F w L x) ^ (p / 2)) *
          ENNReal.ofReal (((2 : ℝ) ^ (L * d))⁻¹) := fun x ↦ by
    have hconst : Set.EqOn (fun y ↦ (∑ R ∈ F, dyadicTerm p w R y) ^ (p / 2))
        (fun _ ↦ ENNReal.ofReal ((dyadicSqAt p F w L x) ^ (p / 2))) (gridCell L x) := by
      intro y hy
      dsimp only
      have hsum_eq : ∑ R ∈ F, dyadicTerm p w R y = ENNReal.ofReal (dyadicSqAt p F w L x) := by
        classical
        rw [dyadicSqAt_def, ENNReal.ofReal_sum_of_nonneg]
        · refine Finset.sum_congr rfl fun R hR ↦ ?_
          rw [dyadicTerm, Set.indicator_apply, mem_rectSet_iff_memGrid (hFL R hR) hy]
          split_ifs <;> simp
        · intro R _
          split_ifs
          · exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg R.vol_nonneg _)
          · exact le_rfl
      rw [hsum_eq, ← ENNReal.ofReal_rpow_of_nonneg (dyadicSqAt_nonneg p F w L x) (half_pos hp).le]
    rw [setLIntegral_congr_fun (measurableSet_gridCell L x) hconst,
      setLIntegral_const, unitCubeMeasure_gridCell L x]
  simp_rw [hcell, ← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg
    (fun x _ ↦ Real.rpow_nonneg (dyadicSqAt_nonneg p F w L x) _),
    ← ENNReal.ofReal_mul (Finset.sum_nonneg fun x _ ↦
      Real.rpow_nonneg (dyadicSqAt_nonneg p F w L x) _)]
  rw [dyadicSquarePow_eq_gridAvg p F w le_rfl, dyadicGridAvg_def, mul_comm]

/-- **Tail convergence for bounded dyadic square functions**: if `dyadicSquarePow p F w ≤ M` for
every finite set `F : Finset (DyadicRect d)`, then along any enumeration `e : DyadicRect d ≃ ℕ`,
the tail `dyadicSquarePow p G w` over finite sets `G` disjoint from `(range N).image e.symm`
converges uniformly to `0` as `N → ∞`. -/
theorem exists_disjoint_dyadicSquarePow_lt {d : ℕ} {p : ℝ} (hp : 0 < p)
    (e : DyadicRect d ≃ ℕ) {w : DyadicRect d → ℝ} {M : ℝ}
    (hM : ∀ F : Finset (DyadicRect d), dyadicSquarePow p F w ≤ M) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ G : Finset (DyadicRect d), Disjoint G ((Finset.range N).image e.symm) →
      dyadicSquarePow p G w < δ := by
  let F : ℕ → Finset (DyadicRect d) := fun n ↦ (Finset.range n).image e.symm
  let S : ℕ → (Fin d → ℝ) → ℝ≥0∞ := fun n y ↦ ∑ R ∈ F n, dyadicTerm p w R y
  let Stot : (Fin d → ℝ) → ℝ≥0∞ := fun y ↦ ⨆ n : ℕ, S n y
  have hS_meas : ∀ n : ℕ, Measurable (S n) := fun n ↦
    Finset.measurable_sum (F n) fun R _ ↦ measurable_dyadicTerm p w R
  have hS_mono : ∀ y, Monotone (fun n ↦ S n y) := fun y m n hmn ↦
    Finset.sum_le_sum_of_subset (Finset.image_subset_image (Finset.range_mono hmn))
  have hStot_meas : Measurable Stot := Measurable.iSup hS_meas
  have hSp_mono : Monotone (fun n y ↦ (S n y) ^ (p / 2)) := fun m n hmn y ↦
    ENNReal.rpow_le_rpow (hS_mono y hmn) (half_pos hp).le
  have hStot_pow : ∀ y, (Stot y) ^ (p / 2) = ⨆ n : ℕ, (S n y) ^ (p / 2) := fun y ↦ by
    have h1 : Tendsto (fun n ↦ (S n y) ^ (p / 2)) atTop (𝓝 ((Stot y) ^ (p / 2))) :=
      (tendsto_atTop_iSup (hS_mono y)).ennrpow_const (p / 2)
    have h2 : Tendsto (fun n ↦ (S n y) ^ (p / 2)) atTop (𝓝 (⨆ n : ℕ, (S n y) ^ (p / 2))) :=
      tendsto_atTop_iSup fun m n hmn ↦ ENNReal.rpow_le_rpow (hS_mono y hmn) (half_pos hp).le
    exact tendsto_nhds_unique h1 h2
  have hStot_fin : (∫⁻ y, (Stot y) ^ (p / 2) ∂(unitCubeMeasure d)) ≠ ∞ := by
    have hle : ∫⁻ y, (Stot y) ^ (p / 2) ∂(unitCubeMeasure d) ≤ ENNReal.ofReal M := by
      have hrew : (fun y ↦ (Stot y) ^ (p / 2)) = fun y ↦ ⨆ n : ℕ, (S n y) ^ (p / 2) :=
        funext hStot_pow
      rw [hrew, lintegral_iSup (fun n ↦ (hS_meas n).pow_const _) hSp_mono]
      refine iSup_le fun n ↦ ?_
      rw [lintegral_dyadicSquarePow hp (F n) w]
      exact ENNReal.ofReal_le_ofReal (hM (F n))
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have hStot_ae_lt_top : ∀ᵐ y ∂(unitCubeMeasure d), Stot y < ∞ := by
    have h1 := ae_lt_top (hStot_meas.pow_const (p / 2)) hStot_fin
    filter_upwards [h1] with y hy
    exact (ENNReal.rpow_lt_top_iff_of_pos (half_pos hp)).mp hy
  have htail_tend :
      Tendsto (fun n ↦ ∫⁻ y, (Stot y - S n y) ^ (p / 2) ∂(unitCubeMeasure d))
        atTop (𝓝 0) := by
    have h0 : (∫⁻ _y, (0 : ℝ≥0∞) ∂(unitCubeMeasure d)) = 0 := lintegral_zero
    rw [← h0]
    refine tendsto_lintegral_filter_of_dominated_convergence
      (fun y ↦ (Stot y) ^ (p / 2)) ?_ ?_ hStot_fin ?_
    · exact Eventually.of_forall fun n ↦ (hStot_meas.sub (hS_meas n)).pow_const _
    · exact Eventually.of_forall fun n ↦ Eventually.of_forall fun y ↦
        ENNReal.rpow_le_rpow tsub_le_self (half_pos hp).le
    · filter_upwards [hStot_ae_lt_top] with y hy
      have hsub : Tendsto (fun n ↦ Stot y - S n y) atTop (𝓝 (Stot y - Stot y)) :=
        ENNReal.Tendsto.sub tendsto_const_nhds (tendsto_atTop_iSup (hS_mono y)) (Or.inl hy.ne)
      rw [tsub_self] at hsub
      simpa [ENNReal.zero_rpow_of_pos (half_pos hp)] using hsub.ennrpow_const (p / 2)
  have hmem : Set.Iio (ENNReal.ofReal δ) ∈ 𝓝 (0 : ℝ≥0∞) :=
    Iio_mem_nhds (ENNReal.ofReal_pos.mpr hδ)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htail_tend.eventually hmem)
  refine ⟨N, fun G hdisj ↦ ?_⟩
  let m : ℕ := max N ((G.image e).sup id + 1)
  have hNm : N ≤ m := le_max_left _ _
  have hG_sub : G ⊆ F m := by
    intro R hR
    rw [Finset.mem_image]
    refine ⟨e R, Finset.mem_range.mpr ?_, e.symm_apply_apply R⟩
    have hle : e R ≤ (G.image e).sup id :=
      Finset.le_sup (f := id) (Finset.mem_image_of_mem e hR)
    exact lt_of_le_of_lt hle (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))
  have hFN_sub : F N ⊆ F m := Finset.image_subset_image (Finset.range_mono hNm)
  have hpt : ∀ y : Fin d → ℝ,
      ∑ R ∈ G, dyadicTerm p w R y ≤ Stot y - S N y := fun y ↦ by
    have hSN_ne : S N y ≠ ∞ := by
      classical
      refine (ENNReal.sum_lt_top.mpr fun R _ ↦ ?_).ne
      rw [dyadicTerm, Set.indicator_apply]
      split_ifs
      · exact ENNReal.ofReal_lt_top
      · exact ENNReal.zero_lt_top
    have hcancel : AddLECancellable (S N y) := fun a b h ↦
      (ENNReal.add_le_add_iff_left hSN_ne).mp h
    refine hcancel.le_tsub_of_add_le_right ?_
    have hsum_add : ∑ R ∈ G, dyadicTerm p w R y + S N y =
        ∑ R ∈ G ∪ F N, dyadicTerm p w R y :=
      (Finset.sum_union hdisj).symm
    rw [hsum_add]
    exact (Finset.sum_le_sum_of_subset (Finset.union_subset hG_sub hFN_sub)).trans
      (le_iSup (fun n ↦ S n y) m)
  have hlt_enn : ENNReal.ofReal (dyadicSquarePow p G w) < ENNReal.ofReal δ := by
    rw [← lintegral_dyadicSquarePow hp G w]
    exact (lintegral_mono fun y ↦ ENNReal.rpow_le_rpow (hpt y) (half_pos hp).le).trans_lt
      (hN N le_rfl)
  exact (ENNReal.ofReal_lt_ofReal_iff hδ).mp hlt_enn

/-! ### Section 2: Biorthogonal dual functionals, analysis bound, and unconditional basis -/

private lemma waveletCoeff_eq_zero_of_gt_succ {N n : ℕ} {I : DyadicInterval}
    (hI : n + 1 < I.level) : waveletCoeff N I n = 0 := by
  have hbl : blockOf n ≤ n := blockOf_le_self n
  have hI2 : 2 ≤ I.level := by omega
  set j : ℕ := I.level - 1
  have hj_succ : j + 1 = I.level := by omega
  have hn_lt : n < blockStart j :=
    lt_of_lt_of_le (lt_blockStart_succ_of_blockOf n) (blockStart_mono (by omega))
  have hfold : foldRadius I.level ≤ 2 ^ j := by
    have h := foldRadius_add_succ_le j
    rw [hj_succ] at h
    omega
  have hbs : blockStart I.level = blockStart j + 2 ^ j := by
    rw [← hj_succ, blockStart_succ]
  exact waveletCoeff_eq_zero_of_lt (by omega)

/-- Biorthogonal continuous linear dual functional associated to the polydisc wavelet
`polydiscWavelet p d hp1 R` (`0 < p < 1`). -/
noncomputable def polydiscWaveletDual (p : ℝ) (d : ℕ) [Fact (0 < p)] (hp1 : p < 1)
    (R : DyadicRect d) : PolydiscHardy p d →L[ℂ] ℂ :=
  ((R.vol ^ (1 / p - 1 / 2) : ℝ) : ℂ) •
    ∑ α ∈ Fintype.piFinset (fun i : Fin d ↦ Finset.range (waveletSupportEnd (R i).level)),
      ((∏ i : Fin d, waveletCoeff (HardySynthesis.waveletOrder p) (R i) (α i) : ℝ) : ℂ) •
        taylorCoeff p d (by linarith) α

theorem polydiscWaveletDual_apply (p : ℝ) (d : ℕ) [Fact (0 < p)] (hp1 : p < 1)
    (R : DyadicRect d) (f : PolydiscHardy p d) :
    polydiscWaveletDual p d hp1 R f =
      ((R.vol ^ (1 / p - 1 / 2) : ℝ) : ℂ) *
        ∑ α ∈ Fintype.piFinset
            (fun i : Fin d ↦ Finset.range (waveletSupportEnd (R i).level)),
          ((∏ i : Fin d, waveletCoeff (HardySynthesis.waveletOrder p) (R i) (α i) : ℝ) : ℂ) *
            taylorCoeff p d (by linarith) α f := by
  rw [polydiscWaveletDual, _root_.smul_apply, smul_eq_mul]
  congr 1
  rw [FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [_root_.smul_apply, smul_eq_mul]

/-- Taylor coefficients of `polydiscWavelet p d hp1 R`. -/
theorem taylorCoeff_polydiscWavelet (p : ℝ) (d : ℕ) [Fact (0 < p)] (hp1 : p < 1)
    (R : DyadicRect d) (α : Fin d → ℕ) :
    taylorCoeff p d (by linarith) α (polydiscWavelet p d hp1 R) =
      ((R.vol ^ (1 / 2 - 1 / p) : ℝ) : ℂ) *
        ((∏ i : Fin d,
          waveletCoeff (HardySynthesis.waveletOrder p) (R i) (α i) : ℝ) : ℂ) := by
  set N : ℕ := HardySynthesis.waveletOrder p
  let M : Fin d → ℕ := fun i ↦ waveletSupportEnd (R i).level
  let B : Finset (Fin d → ℕ) := Fintype.piFinset fun i ↦ Finset.range (M i)
  have hdiff_mon : ∀ β : Fin d → ℕ,
      Differentiable ℂ fun z : Fin d → ℂ ↦ ∏ i : Fin d, z i ^ β i := fun β z ↦
    (HasFDerivAt.finsetProd (u := Finset.univ) fun i _ ↦
      ((differentiable_apply i).pow (β i) z).hasFDerivAt).differentiableAt
  have hexp : ofEntire p d (by linarith) (tensorWaveletPoly N R)
        (differentiable_tensorWaveletPoly N R) =
      ∑ β ∈ B, ((∏ i : Fin d, waveletCoeff N (R i) (β i) : ℝ) : ℂ) •
        ofEntire p d (by linarith) (fun z ↦ ∏ i : Fin d, z i ^ β i) (hdiff_mon β) := by
    ext z hz
    rw [ofEntire_apply_of_mem _ _ _ _ _ hz, tensorWaveletPoly_def]
    have hsum_apply : ∀ (s : Finset (Fin d → ℕ)) (g : (Fin d → ℕ) → PolydiscHardy p d),
        (∑ β ∈ s, g β) z = ∑ β ∈ s, g β z := by
      intro s g
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert β s hβ ih => simp [Finset.sum_insert hβ, ih]
    rw [hsum_apply]
    have h1d : ∀ i : Fin d, waveletPoly N (R i) (z i) =
        ∑ n ∈ Finset.range (M i), (waveletCoeff N (R i) n : ℂ) * z i ^ n := fun i ↦
      waveletPoly_eq_sum_of_le N (R i) le_rfl (z i)
    simp_rw [h1d]
    rw [Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [smul_apply, ofEntire_apply_of_mem _ _ _ _ _ hz,
      Finset.prod_mul_distrib, Complex.ofReal_prod]
  rw [polydiscWavelet_def, map_smul, hexp, map_sum, smul_eq_mul]
  congr 1
  simp_rw [map_smul, taylorCoeff_ofEntire_monomial, smul_eq_mul]
  by_cases hα : α ∈ B
  · rw [Finset.sum_eq_single α]
    · simp
    · intro β _ hβα; rw [ite_eq_right (Ne.symm hβα), mul_zero]
    · intro hnot; exact False.elim (hnot hα)
  · rw [Finset.sum_eq_zero]
    · have hex : ∃ i : Fin d, M i ≤ α i := by
        by_contra hall
        push Not at hall
        exact hα (Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr (hall i))
      obtain ⟨i, hi⟩ := hex
      symm
      rw [Complex.ofReal_eq_zero]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (waveletCoeff_eq_zero_of_ge hi)
    · intro β hβ
      have hne : α ≠ β := fun h ↦ hα (h ▸ hβ)
      rw [ite_eq_right hne, mul_zero]

/-- Exact biorthogonality of `(polydiscWavelet p d hp1, polydiscWaveletDual p d hp1)`. -/
theorem polydiscWaveletDual_polydiscWavelet (p : ℝ) (d : ℕ) [Fact (0 < p)] (hp1 : p < 1)
    (R Q : DyadicRect d) :
    polydiscWaveletDual p d hp1 R (polydiscWavelet p d hp1 Q) = if R = Q then 1 else 0 := by
  set N : ℕ := HardySynthesis.waveletOrder p
  let MR : Fin d → ℕ := fun i ↦ waveletSupportEnd (R i).level
  let M : Fin d → ℕ := fun i ↦ waveletSupportEnd (max (R i).level (Q i).level)
  rw [polydiscWaveletDual_apply]
  simp_rw [taylorCoeff_polydiscWavelet]
  have hpull :
      ∑ α ∈ Fintype.piFinset (fun i : Fin d ↦ Finset.range (MR i)),
        ((∏ i : Fin d, waveletCoeff N (R i) (α i) : ℝ) : ℂ) *
          (((Q.vol ^ (1 / 2 - 1 / p) : ℝ) : ℂ) *
            ((∏ i : Fin d, waveletCoeff N (Q i) (α i) : ℝ) : ℂ)) =
      ((Q.vol ^ (1 / 2 - 1 / p) : ℝ) : ℂ) *
        ∑ α ∈ Fintype.piFinset (fun i : Fin d ↦ Finset.range (MR i)),
          ∏ i : Fin d,
            ((waveletCoeff N (R i) (α i) * waveletCoeff N (Q i) (α i) : ℝ) : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [← mul_assoc, mul_comm _ ((Q.vol ^ (1 / 2 - 1 / p) : ℝ) : ℂ), mul_assoc,
      ← Complex.ofReal_mul, ← Finset.prod_mul_distrib, Complex.ofReal_prod]
  rw [hpull, ← mul_assoc]
  have hsub :
      Fintype.piFinset (fun i : Fin d ↦ Finset.range (MR i)) ⊆
        Fintype.piFinset (fun i : Fin d ↦ Finset.range (M i)) := by
    intro α hα
    refine Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr ?_
    exact lt_of_lt_of_le (Finset.mem_range.mp (Fintype.mem_piFinset.mp hα i))
      (waveletSupportEnd_mono (le_max_left _ _))
  have henlarge :
      ∑ α ∈ Fintype.piFinset (fun i : Fin d ↦ Finset.range (MR i)),
        ∏ i : Fin d, ((waveletCoeff N (R i) (α i) * waveletCoeff N (Q i) (α i) : ℝ) : ℂ) =
      ∑ α ∈ Fintype.piFinset (fun i : Fin d ↦ Finset.range (M i)),
        ∏ i : Fin d,
          ((waveletCoeff N (R i) (α i) * waveletCoeff N (Q i) (α i) : ℝ) : ℂ) := by
    refine Finset.sum_subset hsub fun α _ hnot ↦ ?_
    have hex : ∃ i : Fin d, MR i ≤ α i := by
      by_contra hall
      push Not at hall
      exact hnot (Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr (hall i))
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by
      rw [waveletCoeff_eq_zero_of_ge hi, zero_mul, Complex.ofReal_zero])
  rw [henlarge, ← Finset.prod_univ_sum
    (f := fun i n ↦ ((waveletCoeff N (R i) n * waveletCoeff N (Q i) n : ℝ) : ℂ))]
  have h1d : ∀ i : Fin d,
      ∑ n ∈ Finset.range (M i),
        ((waveletCoeff N (R i) n * waveletCoeff N (Q i) n : ℝ) : ℂ) =
        if R i = Q i then 1 else 0 := fun i ↦ by
    rw [← Complex.ofReal_sum, waveletCoeff_orthonormal N (R i) (Q i) le_rfl]
    split_ifs <;> simp
  simp_rw [h1d]
  by_cases hRQ : R = Q
  · subst hRQ
    simp only [↓reduceIte, Finset.prod_const_one, mul_one]
    rw [← Complex.ofReal_mul, ← Real.rpow_add R.vol_pos]
    have hzero : 1 / p - 1 / 2 + (1 / 2 - 1 / p) = 0 := by ring
    rw [hzero, Real.rpow_zero, Complex.ofReal_one]
  · rw [ite_eq_right hRQ]
    have hex : ∃ i : Fin d, R i ≠ Q i := by
      by_contra hall; push Not at hall; exact hRQ (funext hall)
    obtain ⟨i, hi⟩ := hex
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi), mul_zero]

/-- Reproducing property of Taylor coefficients on sufficiently large wavelet partial sums. -/
theorem taylorCoeff_sum_polydiscWavelet_eq (p : ℝ) (d : ℕ) [Fact (0 < p)] (hp1 : p < 1)
    (α : Fin d → ℕ) {F : Finset (DyadicRect d)}
    (hF : Fintype.piFinset (fun i : Fin d ↦ dyadicIntervalsUpTo (α i + 1)) ⊆ F)
    (f : PolydiscHardy p d) :
    taylorCoeff p d (by linarith) α
        (∑ R ∈ F, polydiscWaveletDual p d hp1 R f • polydiscWavelet p d hp1 R) =
      taylorCoeff p d (by linarith) α f := by
  set N : ℕ := HardySynthesis.waveletOrder p
  let Sα : Finset (DyadicRect d) :=
    Fintype.piFinset fun i : Fin d ↦ dyadicIntervalsUpTo (α i + 1)
  let B : Finset (Fin d → ℕ) :=
    Fintype.piFinset fun i : Fin d ↦ Finset.range (waveletSupportEnd (α i + 1))
  rw [map_sum]
  simp_rw [map_smul, smul_eq_mul, taylorCoeff_polydiscWavelet]
  have hred :
      ∑ R ∈ F, polydiscWaveletDual p d hp1 R f *
        (((R.vol ^ (1 / 2 - 1 / p) : ℝ) : ℂ) *
          ((∏ i, waveletCoeff N (R i) (α i) : ℝ) : ℂ)) =
      ∑ R ∈ Sα, polydiscWaveletDual p d hp1 R f *
        (((R.vol ^ (1 / 2 - 1 / p) : ℝ) : ℂ) *
          ((∏ i, waveletCoeff N (R i) (α i) : ℝ) : ℂ)) := by
    symm
    refine Finset.sum_subset hF fun R _ hnot ↦ ?_
    have hex : ∃ i : Fin d, α i + 1 < (R i).level := by
      by_contra hall
      push Not at hall
      exact hnot (Fintype.mem_piFinset.mpr fun i ↦ mem_dyadicIntervalsUpTo_iff.mpr (hall i))
    obtain ⟨i, hi⟩ := hex
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (waveletCoeff_eq_zero_of_gt_succ hi),
      Complex.ofReal_zero, mul_zero, mul_zero]
  rw [hred]
  have hterm : ∀ R ∈ Sα,
      polydiscWaveletDual p d hp1 R f *
        (((R.vol ^ (1 / 2 - 1 / p) : ℝ) : ℂ) *
          ((∏ i, waveletCoeff N (R i) (α i) : ℝ) : ℂ)) =
      ∑ β ∈ B, taylorCoeff p d (by linarith) β f *
        ∏ i : Fin d,
          ((waveletCoeff N (R i) (α i) * waveletCoeff N (R i) (β i) : ℝ) : ℂ) := by
    intro R hR
    rw [polydiscWaveletDual_apply]
    have hvol :
        ((R.vol ^ (1 / p - 1 / 2) : ℝ) : ℂ) * ((R.vol ^ (1 / 2 - 1 / p) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.rpow_add R.vol_pos]
      have hzero : 1 / p - 1 / 2 + (1 / 2 - 1 / p) = 0 := by ring
      rw [hzero, Real.rpow_zero, Complex.ofReal_one]
    have hsub :
        Fintype.piFinset
            (fun i : Fin d ↦ Finset.range (waveletSupportEnd (R i).level)) ⊆ B := by
      intro β hβ
      refine Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr ?_
      have hRi : (R i).level ≤ α i + 1 :=
        mem_dyadicIntervalsUpTo_iff.mp (Fintype.mem_piFinset.mp hR i)
      exact lt_of_lt_of_le (Finset.mem_range.mp (Fintype.mem_piFinset.mp hβ i))
        (waveletSupportEnd_mono hRi)
    have henlarge :
        ∑ β ∈ Fintype.piFinset
            (fun i : Fin d ↦ Finset.range (waveletSupportEnd (R i).level)),
          ((∏ i, waveletCoeff N (R i) (β i) : ℝ) : ℂ) * taylorCoeff p d (by linarith) β f =
        ∑ β ∈ B,
          ((∏ i, waveletCoeff N (R i) (β i) : ℝ) : ℂ) *
            taylorCoeff p d (by linarith) β f := by
      refine Finset.sum_subset hsub fun β _ hnot ↦ ?_
      have hex : ∃ i : Fin d, waveletSupportEnd (R i).level ≤ β i := by
        by_contra hall
        push Not at hall
        exact hnot (Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr (hall i))
      obtain ⟨i, hi⟩ := hex
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (waveletCoeff_eq_zero_of_ge hi),
        Complex.ofReal_zero, zero_mul]
    rw [henlarge]
    calc
      ((R.vol ^ (1 / p - 1 / 2) : ℝ) : ℂ) *
          (∑ β ∈ B, ((∏ i, waveletCoeff N (R i) (β i) : ℝ) : ℂ) *
            taylorCoeff p d (by linarith) β f) *
          (((R.vol ^ (1 / 2 - 1 / p) : ℝ) : ℂ) *
            ((∏ i, waveletCoeff N (R i) (α i) : ℝ) : ℂ))
        = (((R.vol ^ (1 / p - 1 / 2) : ℝ) : ℂ) * ((R.vol ^ (1 / 2 - 1 / p) : ℝ) : ℂ)) *
            ((∑ β ∈ B, ((∏ i, waveletCoeff N (R i) (β i) : ℝ) : ℂ) *
              taylorCoeff p d (by linarith) β f) *
              ((∏ i, waveletCoeff N (R i) (α i) : ℝ) : ℂ)) := by ring
      _ = (∑ β ∈ B, ((∏ i, waveletCoeff N (R i) (β i) : ℝ) : ℂ) *
            taylorCoeff p d (by linarith) β f) *
            ((∏ i, waveletCoeff N (R i) (α i) : ℝ) : ℂ) := by rw [hvol, one_mul]
      _ = ∑ β ∈ B, taylorCoeff p d (by linarith) β f *
            ∏ i : Fin d,
              ((waveletCoeff N (R i) (α i) * waveletCoeff N (R i) (β i) : ℝ) : ℂ) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun β _ ↦ ?_
          rw [← Complex.ofReal_prod, Finset.prod_mul_distrib, Complex.ofReal_mul]
          ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  have hinner : ∀ β ∈ B,
      ∑ R ∈ Sα, taylorCoeff p d (by linarith) β f *
        ∏ i : Fin d, ((waveletCoeff N (R i) (α i) * waveletCoeff N (R i) (β i) : ℝ) : ℂ) =
      if α = β then taylorCoeff p d (by linarith) β f else 0 := fun β _ ↦ by
    rw [← Finset.mul_sum]
    dsimp only [Sα]
    rw [← Finset.prod_univ_sum
      (f := fun i I ↦ ((waveletCoeff N I (α i) * waveletCoeff N I (β i) : ℝ) : ℂ))]
    have h1d : ∀ i : Fin d,
        ∑ I ∈ dyadicIntervalsUpTo (α i + 1),
          ((waveletCoeff N I (α i) * waveletCoeff N I (β i) : ℝ) : ℂ) =
          if α i = β i then 1 else 0 := fun i ↦ by
      rw [← Complex.ofReal_sum,
        waveletCoeff_complete N (by have := blockOf_le_self (α i); omega)]
      split_ifs <;> simp
    simp_rw [h1d]
    by_cases hαβ : α = β
    · subst hαβ; simp
    · rw [ite_eq_right hαβ]
      have hex : ∃ i : Fin d, α i ≠ β i := by
        by_contra hall; push Not at hall; exact hαβ (funext hall)
      obtain ⟨i, hi⟩ := hex
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi), mul_zero]
  rw [Finset.sum_congr rfl hinner]
  have hαB : α ∈ B := by
    refine Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr ?_
    have h1 : α i < blockStart (blockOf (α i) + 1) := lt_blockStart_succ_of_blockOf (α i)
    have h2 : blockStart (blockOf (α i) + 1) ≤ blockStart (α i + 1 + 1) :=
      blockStart_mono (by have := blockOf_le_self (α i); omega)
    exact lt_of_lt_of_le h1 (h2.trans (blockStart_succ_le_waveletSupportEnd (α i + 1)))
  rw [Finset.sum_eq_single α]
  · simp
  · intro β _ hβα; exact ite_eq_right (Ne.symm hβα)
  · intro hnot; exact False.elim (hnot hαB)

/-- Finite wavelet expansion of a dilated Taylor polynomial. -/
private lemma ofEntire_taylorPoly_dilate_eq_sum_wavelet {p : ℝ} {d : ℕ} [Fact (0 < p)]
    (hp1 : p < 1) (f : PolydiscHardy p d) {ρ s : ℝ} (M : ℕ) :
    let g : PolydiscHardy p d :=
      ofEntire p d (by linarith) (fun z ↦ taylorPoly s M f (fun i ↦ (ρ : ℂ) * z i))
        ((differentiable_taylorPoly s M f).comp
          (differentiable_pi.mpr fun i ↦ (differentiable_const _).mul (differentiable_apply i)))
    let G : Finset (DyadicRect d) :=
      Fintype.piFinset fun _ : Fin d ↦ dyadicIntervalsUpTo (M + 1)
    g = ∑ R ∈ G, polydiscWaveletDual p d hp1 R g • polydiscWavelet p d hp1 R := by
  intro g G
  set N : ℕ := HardySynthesis.waveletOrder p
  let A : Finset (Fin d → ℕ) := Fintype.piFinset fun _ : Fin d ↦ Finset.range M
  let a : DyadicRect d → ℂ := fun R ↦
    ((R.vol ^ (1 / p - 1 / 2) : ℝ) : ℂ) *
      ∑ β ∈ A, taylorCoeffFun s β f * ((ρ : ℂ) ^ ∑ i : Fin d, β i) *
        ((∏ i : Fin d, waveletCoeff N (R i) (β i) : ℝ) : ℂ)
  have hg_eq : g = ∑ R ∈ G, a R • polydiscWavelet p d hp1 R := by
    ext z hz
    rw [ofEntire_apply_of_mem _ _ _ _ _ hz, taylorPoly_def]
    have hsum_apply : ∀ (sF : Finset (DyadicRect d)) (h : DyadicRect d → PolydiscHardy p d),
        (∑ R ∈ sF, h R) z = ∑ R ∈ sF, h R z := by
      intro sF h
      classical
      induction sF using Finset.induction_on with
      | empty => simp
      | insert R sF hR ih => simp [Finset.sum_insert hR, ih]
    rw [hsum_apply]
    have hmon : ∀ β ∈ A,
        taylorCoeffFun s β f * (∏ i : Fin d, ((ρ : ℂ) * z i) ^ β i) =
          ∑ R ∈ G, taylorCoeffFun s β f * ((ρ : ℂ) ^ ∑ i : Fin d, β i) *
            ((∏ i : Fin d, waveletCoeff N (R i) (β i) : ℝ) : ℂ) *
            tensorWaveletPoly N R z := fun β hβ ↦ by
      have hρz : (∏ i : Fin d, ((ρ : ℂ) * z i) ^ β i) =
          ((ρ : ℂ) ^ ∑ i : Fin d, β i) * ∏ i : Fin d, z i ^ β i := by
        simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      have h1d : ∀ i : Fin d, z i ^ β i =
          ∑ I ∈ dyadicIntervalsUpTo (M + 1),
            (waveletCoeff N I (β i) : ℂ) * waveletPoly N I (z i) := fun i ↦ by
        rw [monomial_eq_sum_waveletPoly N (β i) (z i)]
        have hsub : dyadicIntervalsUpTo (β i + 1) ⊆ dyadicIntervalsUpTo (M + 1) := by
          intro I hI
          have hβi : β i < M := Finset.mem_range.mp (Fintype.mem_piFinset.mp hβ i)
          exact mem_dyadicIntervalsUpTo_iff.mpr
            ((mem_dyadicIntervalsUpTo_iff.mp hI).trans (by omega))
        refine Finset.sum_subset hsub fun I _ hnot ↦ ?_
        have hgt : β i + 1 < I.level := by
          by_contra hle; exact hnot (mem_dyadicIntervalsUpTo_iff.mpr (by omega))
        rw [waveletCoeff_eq_zero_of_gt_succ hgt, Complex.ofReal_zero, zero_mul]
      rw [hρz]
      simp_rw [h1d]
      rw [Finset.prod_univ_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun R _ ↦ ?_
      rw [tensorWaveletPoly_def, Finset.prod_mul_distrib, Complex.ofReal_prod]
      ring
    rw [Finset.sum_congr rfl hmon, Finset.sum_comm]
    refine Finset.sum_congr rfl fun R _ ↦ ?_
    rw [smul_apply, polydiscWavelet_apply_of_mem p d hp1 R hz]
    have hvol :
        ((R.vol ^ (1 / p - 1 / 2) : ℝ) : ℂ) * ((R.vol ^ (1 / 2 - 1 / p) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.rpow_add R.vol_pos]
      have hzero : 1 / p - 1 / 2 + (1 / 2 - 1 / p) = 0 := by ring
      rw [hzero, Real.rpow_zero, Complex.ofReal_one]
    rw [← Finset.sum_mul]
    dsimp only [a]
    calc
      (∑ β ∈ A, taylorCoeffFun s β f * ((ρ : ℂ) ^ ∑ i : Fin d, β i) *
          ((∏ i : Fin d, waveletCoeff N (R i) (β i) : ℝ) : ℂ)) * tensorWaveletPoly N R z
        = 1 * ((∑ β ∈ A, taylorCoeffFun s β f * ((ρ : ℂ) ^ ∑ i : Fin d, β i) *
            ((∏ i : Fin d, waveletCoeff N (R i) (β i) : ℝ) : ℂ)) *
            tensorWaveletPoly N R z) := (one_mul _).symm
      _ = (((R.vol ^ (1 / p - 1 / 2) : ℝ) : ℂ) * ((R.vol ^ (1 / 2 - 1 / p) : ℝ) : ℂ)) *
            ((∑ β ∈ A, taylorCoeffFun s β f * ((ρ : ℂ) ^ ∑ i : Fin d, β i) *
              ((∏ i : Fin d, waveletCoeff N (R i) (β i) : ℝ) : ℂ)) *
              tensorWaveletPoly N R z) := by rw [hvol]
      _ = _ := by ring
  have ha : ∀ R ∈ G, polydiscWaveletDual p d hp1 R g = a R := fun R hR ↦ by
    rw [hg_eq, map_sum]
    simp_rw [map_smul, smul_eq_mul, polydiscWaveletDual_polydiscWavelet]
    rw [Finset.sum_eq_single R]
    · simp
    · intro Q _ hQR; rw [ite_eq_right (Ne.symm hQR), mul_zero]
    · intro hnot; exact False.elim (hnot hR)
  exact hg_eq.trans (Finset.sum_congr rfl fun R hR ↦ by rw [ha R hR])

private lemma tendsto_dyadicSquarePow {d : ℕ} {p : ℝ} (hp : 0 < p) (F : Finset (DyadicRect d))
    {wseq : ℕ → DyadicRect d → ℝ} {wlim : DyadicRect d → ℝ}
    (hw : ∀ R ∈ F, Tendsto (fun k ↦ wseq k R) atTop (𝓝 (wlim R))) :
    Tendsto (fun k ↦ dyadicSquarePow p F (wseq k)) atTop (𝓝 (dyadicSquarePow p F wlim)) := by
  simp_rw [dyadicSquarePow_eq_gridAvg p F _ le_rfl, dyadicGridAvg_def, dyadicSqAt_def]
  refine (tendsto_finsetSum _ fun x _ ↦ ?_).const_mul _
  refine (tendsto_finsetSum F fun R hR ↦ ?_).rpow_const (Or.inr (half_pos hp).le)
  by_cases hmem : R.memGrid x
  · simp only [hmem, ↓reduceIte]
    exact ((hw R hR).pow 2).mul_const _
  · simp only [hmem, ↓reduceIte]
    exact tendsto_const_nhds

/-- **Wavelet analysis bound on all of `PolydiscHardy p d`** (`0 < p < 1`): for the lower constant
`c_p > 0` from `exists_polydiscWavelet_dyadicSquarePow_equiv`, every `f : PolydiscHardy p d` and
every finite set `F : Finset (DyadicRect d)` satisfy
`c_p * dyadicSquarePow p F (fun R ↦ ‖polydiscWaveletDual p d hp1 R f‖) ≤ ‖f‖ ^ p`. -/
theorem exists_polydiscWaveletDual_analysis_bound (p : ℝ) (d : ℕ) [Fact (0 < p)] (hp1 : p < 1) :
    ∃ (c_p C_p : ℝ), 0 < c_p ∧ 0 < C_p ∧
      (∀ (F : Finset (DyadicRect d)) (a : DyadicRect d → ℂ),
        c_p * dyadicSquarePow p F (fun R ↦ ‖a R‖) ≤
          ‖∑ R ∈ F, a R • polydiscWavelet p d hp1 R‖ ^ p ∧
        ‖∑ R ∈ F, a R • polydiscWavelet p d hp1 R‖ ^ p ≤
          C_p * dyadicSquarePow p F (fun R ↦ ‖a R‖)) ∧
      (∀ (f : PolydiscHardy p d) (F : Finset (DyadicRect d)),
        c_p * dyadicSquarePow p F
          (fun R ↦ ‖polydiscWaveletDual p d hp1 R f‖) ≤ ‖f‖ ^ p) := by
  have hp : 0 < p := Fact.out
  obtain ⟨c_p, C_p, hcp, hCp, hequiv⟩ := exists_polydiscWavelet_dyadicSquarePow_equiv p d hp1
  refine ⟨c_p, C_p, hcp, hCp, hequiv, fun f F ↦ ?_⟩
  have hdil_bnd : ∀ {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1),
      c_p * dyadicSquarePow p F
          (fun R ↦ ‖polydiscWaveletDual p d hp1 R (dilate f ⟨hρ0.le, hρ1⟩)‖) ≤
        ‖f‖ ^ p := by
    intro ρ hρ0 hρ1
    set s : ℝ := (ρ + 1) / 2 with hs_def
    have hρs : ρ < s := by linarith [hs_def]
    have hs1 : s < 1 := by linarith [hs_def]
    let g : ℕ → PolydiscHardy p d := fun M ↦
      ofEntire p d (by linarith) (fun z ↦ taylorPoly s M f (fun i ↦ (ρ : ℂ) * z i))
        ((differentiable_taylorPoly s M f).comp
          (differentiable_pi.mpr fun i ↦ (differentiable_const _).mul (differentiable_apply i)))
    have hg_norm : Tendsto (fun M ↦ ‖g M - dilate f ⟨hρ0.le, hρ1⟩‖) atTop (𝓝 0) :=
      tendsto_ofEntire_taylorPoly_dilate (by linarith) f hρ0.le hρs hs1
    have hg_tend : Tendsto g atTop (𝓝 (dilate f ⟨hρ0.le, hρ1⟩)) := by
      refine (nhds_hasBasis (dilate f ⟨hρ0.le, hρ1⟩)).tendsto_right_iff.mpr fun ε hε ↦ ?_
      filter_upwards [hg_norm.eventually (Iio_mem_nhds hε)] with M hM
      rwa [norm_sub_rev]
    have hlhs_tend :
        Tendsto
          (fun M ↦ c_p * dyadicSquarePow p F
            (fun R ↦ ‖polydiscWaveletDual p d hp1 R (g M)‖))
          atTop
          (𝓝 (c_p * dyadicSquarePow p F
            (fun R ↦ ‖polydiscWaveletDual p d hp1 R (dilate f ⟨hρ0.le, hρ1⟩)‖))) :=
      (tendsto_dyadicSquarePow hp F fun R _ ↦
        (((polydiscWaveletDual p d hp1 R).continuous.tendsto _).comp hg_tend).norm).const_mul c_p
    have hrhs_tend :
        Tendsto (fun M ↦ ‖g M - dilate f ⟨hρ0.le, hρ1⟩‖ ^ p + ‖f‖ ^ p)
          atTop (𝓝 (‖f‖ ^ p)) := by
      simpa [Real.zero_rpow hp.ne', zero_add] using
        (hg_norm.rpow_const (Or.inr hp.le)).add tendsto_const_nhds
    refine le_of_tendsto_of_tendsto hlhs_tend hrhs_tend ?_
    filter_upwards [eventually_ge_atTop (DyadicRect.maxLevel F)] with M hM
    let G : Finset (DyadicRect d) := Fintype.piFinset fun _ : Fin d ↦ dyadicIntervalsUpTo (M + 1)
    have hFG : F ⊆ G := by
      intro R hR
      refine Fintype.mem_piFinset.mpr fun i ↦ mem_dyadicIntervalsUpTo_iff.mpr ?_
      exact (DyadicRect.level_le_maxLevel hR i).trans (hM.trans (Nat.le_succ M))
    have hg_sum := ofEntire_taylorPoly_dilate_eq_sum_wavelet hp1 f (ρ := ρ) (s := s) M
    have hlow := (hequiv G (fun R ↦ polydiscWaveletDual p d hp1 R (g M))).1
    rw [← hg_sum] at hlow
    have hmono : dyadicSquarePow p F (fun R ↦ ‖polydiscWaveletDual p d hp1 R (g M)‖) ≤
        dyadicSquarePow p G (fun R ↦ ‖polydiscWaveletDual p d hp1 R (g M)‖) :=
      dyadicSquarePow_mono_subset hp hFG _
    have htri : ‖g M‖ ^ p ≤
        ‖g M - dilate f ⟨hρ0.le, hρ1⟩‖ ^ p + ‖dilate f ⟨hρ0.le, hρ1⟩‖ ^ p := by
      have hsplit : g M =
          (g M - dilate f ⟨hρ0.le, hρ1⟩) + dilate f ⟨hρ0.le, hρ1⟩ := by abel
      calc
        ‖g M‖ ^ p =
            ‖(g M - dilate f ⟨hρ0.le, hρ1⟩) + dilate f ⟨hρ0.le, hρ1⟩‖ ^ p := by
          rw [← hsplit]
        _ ≤ ‖g M - dilate f ⟨hρ0.le, hρ1⟩‖ ^ p +
              ‖dilate f ⟨hρ0.le, hρ1⟩‖ ^ p :=
          norm_add_rpow_le hp1.le _ _
    have hdil : ‖dilate f ⟨hρ0.le, hρ1⟩‖ ^ p ≤ ‖f‖ ^ p :=
      Real.rpow_le_rpow (norm_nonneg _) (norm_dilate_le f ⟨hρ0.le, hρ1⟩) hp.le
    calc
      c_p * dyadicSquarePow p F (fun R ↦ ‖polydiscWaveletDual p d hp1 R (g M)‖)
        ≤ c_p * dyadicSquarePow p G (fun R ↦ ‖polydiscWaveletDual p d hp1 R (g M)‖) :=
          mul_le_mul_of_nonneg_left hmono hcp.le
      _ ≤ ‖g M‖ ^ p := hlow
      _ ≤ ‖g M - dilate f ⟨hρ0.le, hρ1⟩‖ ^ p + ‖f‖ ^ p := by linarith
  let ρseq : ℕ → ℝ := fun k ↦ 1 - ((k + 2 : ℕ) : ℝ)⁻¹
  have hρ0 : ∀ k : ℕ, 0 < ρseq k := fun k ↦ by
    dsimp only [ρseq]
    have hge : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 k
    have hinv : ((k + 2 : ℕ) : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ zero_lt_two hge
    linarith
  have hρ1 : ∀ k : ℕ, ρseq k < 1 := fun k ↦ by
    dsimp only [ρseq]
    have hpos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ)⁻¹ := by positivity
    linarith
  have hρ_tend : Tendsto ρseq atTop (𝓝 1) := by
    have hinv : Tendsto (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) := by
      have hnat : Tendsto (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
      exact tendsto_inv_atTop_zero.comp hnat
    simpa only [sub_zero] using tendsto_const_nhds.sub hinv
  have hdual_tend : ∀ R : DyadicRect d,
      Tendsto (fun k ↦ ‖polydiscWaveletDual p d hp1 R (dilate f ⟨(hρ0 k).le, hρ1 k⟩)‖)
        atTop (𝓝 ‖polydiscWaveletDual p d hp1 R f‖) := fun R ↦ by
    refine Tendsto.norm ?_
    simp_rw [polydiscWaveletDual_apply]
    refine tendsto_const_nhds.mul (tendsto_finsetSum _ fun α _ ↦ tendsto_const_nhds.mul ?_)
    have heq : (fun k ↦ taylorCoeff p d (by linarith) α (dilate f ⟨(hρ0 k).le, hρ1 k⟩)) =
        fun k ↦ ((ρseq k : ℂ) ^ ∑ i : Fin d, α i) * taylorCoeff p d (by linarith) α f :=
      funext fun k ↦ taylorCoeff_dilate (by linarith) α f (hρ0 k) (hρ1 k)
    rw [heq]
    have hc_tend : Tendsto (fun k ↦ ((ρseq k : ℂ) ^ ∑ i : Fin d, α i)) atTop (𝓝 1) := by
      simpa only [Function.comp_apply, Complex.ofReal_one, one_pow] using
        (Complex.continuous_ofReal.tendsto 1 |>.comp hρ_tend).pow (∑ i : Fin d, α i)
    simpa only [one_mul] using hc_tend.mul tendsto_const_nhds
  have hlhs_tend :
      Tendsto (fun k ↦ c_p * dyadicSquarePow p F
          (fun R ↦ ‖polydiscWaveletDual p d hp1 R (dilate f ⟨(hρ0 k).le, hρ1 k⟩)‖))
        atTop
        (𝓝 (c_p * dyadicSquarePow p F (fun R ↦ ‖polydiscWaveletDual p d hp1 R f‖))) :=
    (tendsto_dyadicSquarePow hp F fun R _ ↦ hdual_tend R).const_mul c_p
  exact le_of_tendsto hlhs_tend (Eventually.of_forall fun k ↦ hdil_bnd (hρ0 k) (hρ1 k))

private lemma dyadicSquarePow_mono_weight {d : ℕ} {p : ℝ} (hp : 0 < p)
    (F : Finset (DyadicRect d)) {w₁ w₂ : DyadicRect d → ℝ}
    (h0 : ∀ R ∈ F, 0 ≤ w₁ R) (hle : ∀ R ∈ F, w₁ R ≤ w₂ R) :
    dyadicSquarePow p F w₁ ≤ dyadicSquarePow p F w₂ := by
  rw [dyadicSquarePow_eq_gridAvg p F w₁ le_rfl, dyadicSquarePow_eq_gridAvg p F w₂ le_rfl]
  refine dyadicGridAvg_mono _ fun x ↦
    Real.rpow_le_rpow (dyadicSqAt_nonneg _ _ _ _ _) ?_ (half_pos hp).le
  rw [dyadicSqAt_def, dyadicSqAt_def]
  refine Finset.sum_le_sum fun R hR ↦ ?_
  split_ifs
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (h0 R hR) (hle R hR) 2)
      (Real.rpow_nonneg R.vol_nonneg _)
  · exact le_rfl

/-- Unconditional wavelet series expansion in `PolydiscHardy p d` (`0 < p < 1`). -/
theorem hasSum_polydiscWavelet (p : ℝ) (d : ℕ) [Fact (0 < p)] (hp1 : p < 1)
    (e : DyadicRect d ≃ ℕ) (f : PolydiscHardy p d) :
    HasSum (fun n ↦ polydiscWaveletDual p d hp1 (e.symm n) f •
      polydiscWavelet p d hp1 (e.symm n)) f := by
  have hp : 0 < p := Fact.out
  obtain ⟨c_p, C_p, hcp, hCp, hequiv, hana⟩ :=
    exists_polydiscWaveletDual_analysis_bound p d hp1
  let u : ℕ → PolydiscHardy p d := fun n ↦ polydiscWavelet p d hp1 (e.symm n)
  let eu : ℕ → (PolydiscHardy p d →L[ℂ] ℂ) :=
    fun n ↦ polydiscWaveletDual p d hp1 (e.symm n)
  let w : DyadicRect d → ℝ := fun R ↦ ‖polydiscWaveletDual p d hp1 R f‖
  have hM : ∀ F : Finset (DyadicRect d),
      dyadicSquarePow p F w ≤ c_p⁻¹ * ‖f‖ ^ p := fun F ↦ by
    have h1 := mul_le_mul_of_nonneg_left (hana f F) (inv_nonneg.mpr hcp.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hcp.ne', one_mul] at h1
  let S : ℕ → PolydiscHardy p d := fun n ↦ ∑ k ∈ Finset.range n, eu k f • u k
  have hS_cauchy : CauchySeq S := by
    rw [cauchySeq_iff]
    intro t ht
    obtain ⟨ε, hε, hsub⟩ := (uniformity_hasBasis (p := p) (d := d)).mem_iff.mp ht
    obtain ⟨N, hN⟩ := exists_disjoint_dyadicSquarePow_lt hp e hM
      (div_pos (Real.rpow_pos_of_pos hε p) hCp)
    refine ⟨N, fun m hm n hn ↦ hsub ?_⟩
    change ‖S m - S n‖ < ε
    have hstep : ∀ {a b : ℕ}, N ≤ a → a ≤ b →
        ‖S b - S a‖ < ε := fun {a b} ha hab ↦ by
      have hdiff : S b - S a =
          ∑ R ∈ (Finset.range b \ Finset.range a).image e.symm,
            polydiscWaveletDual p d hp1 R f • polydiscWavelet p d hp1 R := by
        rw [Finset.sum_image (fun _ _ _ _ h ↦ e.symm.injective h)]
        dsimp only [S, eu, u]
        rw [← Finset.sum_sdiff (Finset.range_mono hab), add_sub_cancel_right]
      have hdisj : Disjoint ((Finset.range b \ Finset.range a).image e.symm)
          ((Finset.range N).image e.symm) := by
        rw [Finset.disjoint_left]
        intro R hR1 hR2
        obtain ⟨k₁, hk₁, rfl⟩ := Finset.mem_image.mp hR1
        obtain ⟨k₂, hk₂, heq⟩ := Finset.mem_image.mp hR2
        have hkk : k₂ = k₁ := e.symm.injective heq
        subst hkk
        rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hk₁
        rw [Finset.mem_range] at hk₂
        omega
      have hrp : ‖S b - S a‖ ^ p < ε ^ p := by
        rw [hdiff]
        calc
          ‖∑ R ∈ (Finset.range b \ Finset.range a).image e.symm,
              polydiscWaveletDual p d hp1 R f • polydiscWavelet p d hp1 R‖ ^ p
            ≤ C_p * dyadicSquarePow p ((Finset.range b \ Finset.range a).image e.symm) w :=
              (hequiv _ _).2
          _ < C_p * (ε ^ p / C_p) := mul_lt_mul_of_pos_left (hN _ hdisj) hCp
          _ = ε ^ p := mul_div_cancel₀ _ hCp.ne'
      calc
        ‖S b - S a‖ = (‖S b - S a‖ ^ p) ^ (1 / p) := (norm_rpow_inv_rpow _).symm
        _ < (ε ^ p) ^ (1 / p) :=
            Real.rpow_lt_rpow (Real.rpow_nonneg (norm_nonneg _) p) hrp (by positivity)
        _ = ε := by
            rw [← Real.rpow_mul hε.le, mul_one_div_cancel hp.ne', Real.rpow_one]
    rcases le_total m n with hmn | hnm
    · rw [norm_sub_rev]; exact hstep hm hmn
    · exact hstep hn hnm
  have : CompleteSpace (PolydiscHardy p d) := completeSpace_polydiscHardy (by linarith)
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hS_cauchy
  have hgf : g = f := by
    have hsub_zero : g - f = 0 := by
      refine eq_zero_of_taylorCoeff_eq_zero (by linarith) fun α ↦ ?_
      rw [map_sub, sub_eq_zero]
      have ht_tend : Tendsto (fun n ↦ taylorCoeff p d (by linarith) α (S n)) atTop
          (𝓝 (taylorCoeff p d (by linarith) α g)) :=
        ((taylorCoeff p d (by linarith) α).continuous.tendsto g).comp hg
      let Sα : Finset (DyadicRect d) :=
        Fintype.piFinset fun i : Fin d ↦ dyadicIntervalsUpTo (α i + 1)
      let Nα : ℕ := (Sα.image e).sup id + 1
      have hconst : ∀ᶠ n in atTop,
          taylorCoeff p d (by linarith) α (S n) = taylorCoeff p d (by linarith) α f := by
        filter_upwards [eventually_ge_atTop Nα] with n hn
        have hSn : S n = ∑ R ∈ (Finset.range n).image e.symm,
            polydiscWaveletDual p d hp1 R f • polydiscWavelet p d hp1 R := by
          rw [Finset.sum_image (fun _ _ _ _ h ↦ e.symm.injective h)]
        rw [hSn]
        refine taylorCoeff_sum_polydiscWavelet_eq p d hp1 α ?_ f
        intro R hR
        rw [Finset.mem_image]
        refine ⟨e R, Finset.mem_range.mpr ?_, e.symm_apply_apply R⟩
        have hle : e R ≤ (Sα.image e).sup id :=
          Finset.le_sup (f := id) (Finset.mem_image_of_mem e hR)
        exact lt_of_le_of_lt hle (lt_of_lt_of_le (Nat.lt_succ_self _) hn)
      exact tendsto_nhds_unique ht_tend (tendsto_const_nhds.congr' (hconst.mono fun _ h ↦ h.symm))
    exact sub_eq_zero.mp hsub_zero
  subst hgf
  rw [HasSum, SummationFilter.unconditional_filter]
  refine (nhds_hasBasis g).tendsto_right_iff.mpr fun ε hε ↦ ?_
  have hεp2 : 0 < (ε ^ p / 2) ^ (1 / p) :=
    Real.rpow_pos_of_pos (half_pos (Real.rpow_pos_of_pos hε p)) _
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    (((nhds_hasBasis g).tendsto_right_iff.mp hg) _ hεp2)
  obtain ⟨N₂, hN₂⟩ := exists_disjoint_dyadicSquarePow_lt hp e hM
    (div_pos (half_pos (Real.rpow_pos_of_pos hε p)) hCp)
  set N : ℕ := max N₁ N₂
  refine Filter.eventually_atTop.mpr ⟨Finset.range N, fun s hs ↦ ?_⟩
  change ‖g - ∑ k ∈ s, eu k g • u k‖ < ε
  rw [norm_sub_rev]
  have hsplit : (∑ k ∈ s, eu k g • u k) - g =
      ((∑ k ∈ s, eu k g • u k) - S N) + (S N - g) := by abel
  have htail_eq : (∑ k ∈ s, eu k g • u k) - S N =
      ∑ R ∈ (s \ Finset.range N).image e.symm,
        polydiscWaveletDual p d hp1 R g • polydiscWavelet p d hp1 R := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ e.symm.injective h)]
    dsimp only [S, eu, u]
    rw [← Finset.sum_sdiff hs, add_sub_cancel_right]
  have hdisj : Disjoint ((s \ Finset.range N).image e.symm) ((Finset.range N₂).image e.symm) := by
    rw [Finset.disjoint_left]
    intro R hR1 hR2
    obtain ⟨k₁, hk₁, rfl⟩ := Finset.mem_image.mp hR1
    obtain ⟨k₂, hk₂, heq⟩ := Finset.mem_image.mp hR2
    have hkk : k₂ = k₁ := e.symm.injective heq
    subst hkk
    rw [Finset.mem_sdiff, Finset.mem_range] at hk₁
    rw [Finset.mem_range] at hk₂
    have : N₂ ≤ N := le_max_right N₁ N₂
    omega
  have hpart1 : ‖(∑ k ∈ s, eu k g • u k) - S N‖ ^ p < ε ^ p / 2 := by
    rw [htail_eq]
    calc
      ‖∑ R ∈ (s \ Finset.range N).image e.symm,
          polydiscWaveletDual p d hp1 R g • polydiscWavelet p d hp1 R‖ ^ p
        ≤ C_p * dyadicSquarePow p ((s \ Finset.range N).image e.symm) w := (hequiv _ _).2
      _ < C_p * (ε ^ p / 2 / C_p) := mul_lt_mul_of_pos_left (hN₂ _ hdisj) hCp
      _ = ε ^ p / 2 := mul_div_cancel₀ _ hCp.ne'
  have hpart2 : ‖S N - g‖ ^ p < ε ^ p / 2 := by
    have hN1' : ‖S N - g‖ < (ε ^ p / 2) ^ (1 / p) := by
      rw [norm_sub_rev]
      exact hN₁ N (le_max_left N₁ N₂)
    calc
      ‖S N - g‖ ^ p < ((ε ^ p / 2) ^ (1 / p)) ^ p :=
          Real.rpow_lt_rpow (norm_nonneg _) hN1' hp
      _ = ε ^ p / 2 := by
          rw [← Real.rpow_mul (half_pos (Real.rpow_pos_of_pos hε p)).le,
            one_div_mul_cancel hp.ne', Real.rpow_one]
  have hrp : ‖(∑ k ∈ s, eu k g • u k) - g‖ ^ p < ε ^ p := by
    calc
      ‖(∑ k ∈ s, eu k g • u k) - g‖ ^ p
        = ‖((∑ k ∈ s, eu k g • u k) - S N) + (S N - g)‖ ^ p := by rw [← hsplit]
      _ ≤ ‖(∑ k ∈ s, eu k g • u k) - S N‖ ^ p + ‖S N - g‖ ^ p :=
          norm_add_rpow_le hp1.le _ _
      _ < ε ^ p / 2 + ε ^ p / 2 := add_lt_add hpart1 hpart2
      _ = ε ^ p := add_halves _
  calc
    ‖(∑ k ∈ s, eu k g • u k) - g‖
      = (‖(∑ k ∈ s, eu k g • u k) - g‖ ^ p) ^ (1 / p) :=
          (norm_rpow_inv_rpow _).symm
    _ < (ε ^ p) ^ (1 / p) :=
      Real.rpow_lt_rpow (Real.rpow_nonneg (norm_nonneg _) p) hrp (by positivity)
    _ = ε := by rw [← Real.rpow_mul hε.le, mul_one_div_cancel hp.ne', Real.rpow_one]

/-- **Main Pillar A theorem (polydisc wavelet unconditional basis)**: for every `0 < p < 1`,
dimension `d : ℕ`, and enumeration `e : DyadicRect d ≃ ℕ`, the polydisc wavelet family
`(polydiscWavelet p d hp1 ∘ e.symm, polydiscWaveletDual p d hp1 ∘ e.symm)` is a complex
quasi-normed unconditional basis of `PolydiscHardy p d`. -/
theorem isQuasiUnconditionalBasis_polydiscWavelet (p : ℝ) (d : ℕ) [Fact (0 < p)] (hp1 : p < 1)
    (e : DyadicRect d ≃ ℕ) :
    NormedSpace.IsQuasiUnconditionalBasis
      (fun n ↦ polydiscWavelet p d hp1 (e.symm n))
      (fun n ↦ polydiscWaveletDual p d hp1 (e.symm n)) := by
  have hp : 0 < p := Fact.out
  obtain ⟨c_p, C_p, hcp, hCp, hequiv, hana⟩ :=
    exists_polydiscWaveletDual_analysis_bound p d hp1
  rw [NormedSpace.isQuasiUnconditionalBasis_iff]
  refine ⟨fun i j ↦ ?_, fun f ↦ hasSum_polydiscWavelet p d hp1 e f,
    max 1 ((C_p * c_p⁻¹) ^ (1 / p)), le_max_left _ _, fun f σ β hβ ↦ ?_⟩
  · rw [polydiscWaveletDual_polydiscWavelet]
    by_cases h : i = j
    · subst h; simp
    · have hne : e.symm i ≠ e.symm j := fun heq ↦ h (e.symm.injective heq)
      rw [ite_eq_right hne, ite_eq_right h]
  · let F : Finset (DyadicRect d) := σ.image e.symm
    have hsum_eq :
        ∑ i ∈ σ, (β i * polydiscWaveletDual p d hp1 (e.symm i) f) •
            polydiscWavelet p d hp1 (e.symm i) =
        ∑ R ∈ F, (β (e R) * polydiscWaveletDual p d hp1 R f) •
            polydiscWavelet p d hp1 R := by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ e.symm.injective h)]
      exact Finset.sum_congr rfl fun i _ ↦ by simp
    rw [hsum_eq]
    have hrp :
        ‖∑ R ∈ F, (β (e R) * polydiscWaveletDual p d hp1 R f) •
            polydiscWavelet p d hp1 R‖ ^ p ≤
          (C_p * c_p⁻¹) * ‖f‖ ^ p := by
      have hmono :
          dyadicSquarePow p F (fun R ↦ ‖β (e R) * polydiscWaveletDual p d hp1 R f‖) ≤
            dyadicSquarePow p F (fun R ↦ ‖polydiscWaveletDual p d hp1 R f‖) := by
        refine dyadicSquarePow_mono_weight hp F (fun _ _ ↦ _root_.norm_nonneg _) fun R hR ↦ ?_
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hR
        rw [e.apply_symm_apply, norm_mul]
        exact (mul_le_mul_of_nonneg_right (hβ i hi) (_root_.norm_nonneg _)).trans_eq (one_mul _)
      have hana' : dyadicSquarePow p F (fun R ↦ ‖polydiscWaveletDual p d hp1 R f‖) ≤
          c_p⁻¹ * ‖f‖ ^ p := by
        have h1 := mul_le_mul_of_nonneg_left (hana f F) (inv_nonneg.mpr hcp.le)
        rwa [← mul_assoc, inv_mul_cancel₀ hcp.ne', one_mul] at h1
      calc
        ‖∑ R ∈ F, (β (e R) * polydiscWaveletDual p d hp1 R f) •
            polydiscWavelet p d hp1 R‖ ^ p
          ≤ C_p * dyadicSquarePow p F
              (fun R ↦ ‖β (e R) * polydiscWaveletDual p d hp1 R f‖) :=
            (hequiv F _).2
        _ ≤ C_p * dyadicSquarePow p F (fun R ↦ ‖polydiscWaveletDual p d hp1 R f‖) :=
            mul_le_mul_of_nonneg_left hmono hCp.le
        _ ≤ C_p * (c_p⁻¹ * ‖f‖ ^ p) := mul_le_mul_of_nonneg_left hana' hCp.le
        _ = (C_p * c_p⁻¹) * ‖f‖ ^ p := by ring
    have hnorm :
        ‖∑ R ∈ F, (β (e R) * polydiscWaveletDual p d hp1 R f) •
            polydiscWavelet p d hp1 R‖ ≤
          (C_p * c_p⁻¹) ^ (1 / p) * ‖f‖ := by
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) p) hrp
        (by positivity : 0 ≤ 1 / p)
      rw [norm_rpow_inv_rpow, Real.mul_rpow (by positivity) (Real.rpow_nonneg (norm_nonneg _) p),
        norm_rpow_inv_rpow] at h1
      exact h1
    exact hnorm.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

end PolydiscHardy

end
