module

public import PaperLib.Analysis.HarmonicAnalysis.CarlesonHardyInterop.CarlesonTentBox
public import TauCeti.MeasureTheory.Function.BoundedMeanOscillation

import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Integral.JohnNirenberg

/-!
# Dyadic Martingale Oscillation Measures Induced by $\mathrm{BMO}$ Functions

This module defines the dyadic parent/child/descendant hierarchy on `ι → ℤ` and the discrete
dyadic martingale oscillation measure `Analysis.CarlesonHardyInterop.bmoOscillationMeasure`
associated to functions `b : (ι → ℝ) → E` on `ι → ℝ`, and proves via John–Nirenberg exponential
integrability and Pythagorean orthogonality that `b ∈ BMO(ι → ℝ)` induces a dyadic cube Carleson
measure (`Analysis.CarlesonHardyInterop.isDyadicCubeCarlesonWith_bmoOscillationMeasure`).

## Main declarations

* `Analysis.CarlesonHardyInterop.dyadicParent`,
  `Analysis.CarlesonHardyInterop.dyadicChildren`,
  `Analysis.CarlesonHardyInterop.dyadicDescendants`: coordinatewise dyadic cube hierarchy.
* `Analysis.CarlesonHardyInterop.bmoOscillationMeasure`: discrete Carleson oscillation measure
  supported on `(dyadicCubeCenter k m, 2 ^ k)`.
* `Analysis.CarlesonHardyInterop.bmoOscillationMeasure_upperHalfSpace`: vanishing of
  `bmoOscillationMeasure b` on `Set.univ ×ˢ Set.Iic 0`.
* `Analysis.CarlesonHardyInterop.isDyadicCubeCarlesonWith_bmoOscillationMeasure`: dyadic cube
  Carleson bound with explicit dimensional constant `C_dyad(ι) * ‖b‖_{BMO} ^ 2`.
-/

public section

open Filter Finset MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace Analysis.CarlesonHardyInterop

section DyadicHierarchy

variable {ι : Type*}

/-- Coordinatewise dyadic parent index `fun i ↦ m i / 2` mapping level-`k` cubes to level-`k + 1`
cubes. -/
@[expose] def dyadicParent (m : ι → ℤ) : ι → ℤ := fun i ↦ m i / 2

/-- Definitional unfolding of `Analysis.CarlesonHardyInterop.dyadicParent`. -/
theorem dyadicParent_def (m : ι → ℤ) : dyadicParent m = fun i ↦ m i / 2 := rfl

/-- Evaluation of `dyadicParent` at coordinate `i`. -/
@[simp, grind =]
theorem dyadicParent_apply (m : ι → ℤ) (i : ι) : dyadicParent m i = m i / 2 := rfl

/-- Every level-`k` dyadic cube is contained in its level-`(k + 1)` parent cube. -/
theorem dyadicCube_subset_dyadicParent (k : ℤ) (m : ι → ℤ) :
    TauCeti.dyadicCube k m ⊆ TauCeti.dyadicCube (k + 1) (dyadicParent m) := fun x hx ↦ by
  rw [TauCeti.mem_dyadicCube] at hx ⊢
  rw [TauCeti.dyadicIndex_add_one, hx]; rfl

/-- The `Finset` of `2 ^ Fintype.card ι` dyadic children indices `m'` with `dyadicParent m' = m`.
-/
@[expose] noncomputable def dyadicChildren [Finite ι] (m : ι → ℤ) : Finset (ι → ℤ) :=
  let := Fintype.ofFinite ι
  let := Classical.decEq ι
  Fintype.piFinset fun i ↦ ({2 * m i, 2 * m i + 1} : Finset ℤ)

/-- Membership in `dyadicChildren m` characterizes having dyadic parent `m`. -/
@[simp]
theorem mem_dyadicChildren_iff [Finite ι] {m m' : ι → ℤ} :
    m' ∈ dyadicChildren m ↔ dyadicParent m' = m := by
  let := Fintype.ofFinite ι
  let := Classical.decEq ι
  change m' ∈ Fintype.piFinset (fun i ↦ ({2 * m i, 2 * m i + 1} : Finset ℤ)) ↔ dyadicParent m' = m
  rw [Fintype.mem_piFinset]
  simp only [Finset.mem_insert, Finset.mem_singleton, funext_iff, dyadicParent_apply]
  exact forall_congr' fun i ↦ by omega

/-- Distinct parents have disjoint child finsets. -/
theorem disjoint_dyadicChildren [Finite ι] {m₁ m₂ : ι → ℤ} (h : m₁ ≠ m₂) :
    Disjoint (dyadicChildren m₁) (dyadicChildren m₂) :=
  Finset.disjoint_left.2 fun _ hm₁ hm₂ ↦
    h ((mem_dyadicChildren_iff.1 hm₁).symm.trans (mem_dyadicChildren_iff.1 hm₂))

/-- Partition of a level-`k` dyadic cube into its `2 ^ Fintype.card ι` level-`(k - 1)` children.
-/
theorem biUnion_dyadicCube_dyadicChildren [Finite ι] (k : ℤ) (m : ι → ℤ) :
    (⋃ m' ∈ dyadicChildren m, TauCeti.dyadicCube (k - 1) m') = TauCeti.dyadicCube k m := by
  ext x
  simp only [Set.mem_iUnion, exists_prop, mem_dyadicChildren_iff, TauCeti.mem_dyadicCube]
  constructor
  · rintro ⟨m', rfl, rfl⟩
    have h := TauCeti.dyadicIndex_add_one (k - 1) x
    rw [sub_add_cancel] at h
    simpa [dyadicParent_def] using h
  · intro hx
    refine ⟨TauCeti.dyadicIndex (k - 1) x, ?_, rfl⟩
    have h := TauCeti.dyadicIndex_add_one (k - 1) x
    rw [sub_add_cancel, hx] at h
    ext i
    rw [dyadicParent_apply]
    exact (congrFun h i).symm

/-- Recursive `Finset` of depth-`d` dyadic descendants of `m`. -/
@[expose] noncomputable def dyadicDescendants [Finite ι] : ℕ → (ι → ℤ) → Finset (ι → ℤ)
  | 0, m => {m}
  | d + 1, m =>
    let := Classical.decEq (ι → ℤ)
    (dyadicDescendants d m).biUnion dyadicChildren

/-- Depth-`0` dyadic descendants of `m` form the singleton `{m}`. -/
@[simp]
theorem dyadicDescendants_zero [Finite ι] (m : ι → ℤ) : dyadicDescendants 0 m = {m} := rfl

/-- Depth-`(d + 1)` dyadic descendants are the union of children of depth-`d` descendants. -/
@[simp]
theorem dyadicDescendants_succ [Finite ι] [DecidableEq (ι → ℤ)] (d : ℕ) (m : ι → ℤ) :
    dyadicDescendants (d + 1) m = (dyadicDescendants d m).biUnion dyadicChildren := by
  ext x
  simp [dyadicDescendants]

/-- Inclusion `dyadicCube (k - d) m' ⊆ dyadicCube k m` holds iff `m' ∈ dyadicDescendants d m`. -/
theorem mem_dyadicDescendants_iff_dyadicCube_subset [Finite ι]
    (d : ℕ) (k : ℤ) (m m' : ι → ℤ) :
    m' ∈ dyadicDescendants d m ↔ TauCeti.dyadicCube (k - d) m' ⊆ TauCeti.dyadicCube k m := by
  classical
  induction d generalizing m' with
  | zero =>
    simp only [dyadicDescendants_zero, Finset.mem_singleton, Nat.cast_zero, sub_zero]
    constructor
    · rintro rfl; exact Subset.rfl
    · intro hsub
      by_contra hne
      exact (TauCeti.dyadicCube_nonempty k m').ne_empty
        ((TauCeti.disjoint_dyadicCube.2 hne).eq_bot_of_le hsub)
  | succ d ih =>
    simp only [dyadicDescendants_succ, Finset.mem_biUnion, mem_dyadicChildren_iff,
      Nat.cast_add, Nat.cast_one, sub_add_eq_sub_sub]
    constructor
    · rintro ⟨m₀, hm₀, hpar⟩
      exact (dyadicCube_subset_dyadicParent (k - d - 1) m').trans
        (by simpa [sub_add_cancel, hpar] using (ih m₀).1 hm₀)
    · intro hsub
      refine ⟨dyadicParent m', (ih (dyadicParent m')).2 ?_, rfl⟩
      have hpar : TauCeti.dyadicCube (k - d - 1) m' ⊆
          TauCeti.dyadicCube (k - d) (dyadicParent m') := by
        simpa [sub_add_cancel] using dyadicCube_subset_dyadicParent (k - d - 1) m'
      rcases TauCeti.dyadicCube_subset_or_disjoint (by omega : k - d ≤ k)
          (dyadicParent m') m with hle | hdisj
      · exact hle
      · exfalso
        exact (TauCeti.dyadicCube_nonempty (k - d - 1) m').ne_empty
          ((hdisj.mono hpar hsub).eq_bot_of_le Subset.rfl)

end DyadicHierarchy

section OscillationMeasure

variable {ι E : Type*} [Fintype ι]

/-- The discrete dyadic martingale oscillation measure associated to `b : (ι → ℝ) → E` on
`(ι → ℝ) × ℝ`: a sum of Dirac masses at `(dyadicCubeCenter k m, 2 ^ k)` weighted by
`‖b_{Q(k, m)} - b_{Q(k+1, parent m)}‖² * volume.real Q(k, m)`. -/
@[expose] noncomputable def bmoOscillationMeasure [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : (ι → ℝ) → E) : Measure ((ι → ℝ) × ℝ) :=
  Measure.sum fun p : ℤ × (ι → ℤ) ↦
    ENNReal.ofReal
      (‖(⨍ x in TauCeti.dyadicCube p.1 p.2, b x) -
        ⨍ x in TauCeti.dyadicCube (p.1 + 1) (dyadicParent p.2), b x‖ ^ 2 *
        (volume : Measure (ι → ℝ)).real (TauCeti.dyadicCube p.1 p.2)) •
      Measure.dirac (dyadicCubeCenter p.1 p.2, (2 : ℝ) ^ p.1)

/-- Definitional unfolding of `Analysis.CarlesonHardyInterop.bmoOscillationMeasure`. -/
theorem bmoOscillationMeasure_def [NormedAddCommGroup E] [NormedSpace ℝ E] (b : (ι → ℝ) → E) :
    bmoOscillationMeasure b = Measure.sum (fun p : ℤ × (ι → ℤ) ↦
      ENNReal.ofReal
        (‖(⨍ x in TauCeti.dyadicCube p.1 p.2, b x) -
          ⨍ x in TauCeti.dyadicCube (p.1 + 1) (dyadicParent p.2), b x‖ ^ 2 *
          (volume : Measure (ι → ℝ)).real (TauCeti.dyadicCube p.1 p.2)) •
        Measure.dirac (dyadicCubeCenter p.1 p.2, (2 : ℝ) ^ p.1)) :=
  rfl

/-- `bmoOscillationMeasure b` vanishes on the lower half-space `Set.univ ×ˢ Set.Iic 0`. -/
theorem bmoOscillationMeasure_upperHalfSpace [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : (ι → ℝ) → E) :
    bmoOscillationMeasure b (Set.univ ×ˢ Set.Iic 0) = 0 := by
  rw [bmoOscillationMeasure_def, Measure.sum_apply _ (MeasurableSet.univ.prod measurableSet_Iic)]
  rw [tsum_eq_zero_iff]
  intro p
  have hnot : (dyadicCubeCenter p.1 p.2, (2 : ℝ) ^ p.1) ∉ Set.univ ×ˢ Set.Iic (0 : ℝ) := by
    simp only [Set.mem_prod, Set.mem_univ, Set.mem_Iic, true_and, not_le]; positivity
  simp [Measure.dirac_apply' _ (MeasurableSet.univ.prod measurableSet_Iic), hnot]

private lemma bmo_dyadicCube_laverage_le [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {b : (ι → ℝ) → E}
    (hb : LocallyIntegrable b (volume : Measure (ι → ℝ))) (q : ℤ × (ι → ℤ)) :
    ⨍⁻ x in TauCeti.dyadicCube q.1 q.2,
        ‖b x - ⨍ y in TauCeti.dyadicCube q.1 q.2, b y‖ₑ ∂volume ≤
      2 ^ (Fintype.card ι + 1) * TauCeti.bmoSeminorm b (volume : Measure (ι → ℝ)) := by
  let Q := TauCeti.dyadicCube q.1 q.2
  let c := dyadicCubeCenter q.1 q.2
  let R : ℝ := (2 : ℝ) ^ q.1
  have hR_pos : 0 < R := zpow_pos two_pos q.1
  have hQ_int : IntegrableOn b Q volume :=
    (hb.integrableOn_isCompact (isCompact_closedBall _ _)).mono_set
      (TauCeti.dyadicCube_subset_closedBall q.1 q.2)
  have hQ_sub : Q ⊆ Metric.ball c R := fun x hx ↦
    lt_of_le_of_lt (TauCeti.dyadicCube_subset_closedBall q.1 q.2 hx) (half_lt_self hR_pos)
  have hB_vol : (volume : Measure (ι → ℝ)) (Metric.ball c R) =
      2 ^ Fintype.card ι * (volume : Measure (ι → ℝ)) Q := by
    rw [MeasureTheory.volume_pi, MeasureTheory.Measure.pi_ball (fun _ ↦ volume) c hR_pos]
    simp only [Real.volume_ball, Finset.prod_const, Finset.card_univ,
      ← ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ 2 * R), mul_pow,
      ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 ^ Fintype.card ι),
      ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
    rw [← MeasureTheory.volume_pi]
    dsimp only [Q, R]
    rw [TauCeti.volume_dyadicCube, ENNReal.ofReal_pow (zpow_pos two_pos q.1).le]
  have hB_ne_top : (volume : Measure (ι → ℝ)) (Metric.ball c R) ≠ ⊤ := by
    rw [hB_vol]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
      (TauCeti.volume_dyadicCube_ne_top q.1 q.2)
  calc ⨍⁻ x in Q, ‖b x - ⨍ y in Q, b y‖ₑ ∂volume
    _ ≤ 2 * ⨍⁻ x in Q, ‖b x - ⨍ y in Metric.ball c R, b y‖ₑ ∂volume :=
      TauCeti.setLAverage_enorm_sub_setAverage_le hQ_int _
    _ ≤ 2 * ((volume : Measure (ι → ℝ)) (Metric.ball c R) / (volume : Measure (ι → ℝ)) Q *
          ⨍⁻ x in Metric.ball c R, ‖b x - ⨍ y in Metric.ball c R, b y‖ₑ ∂volume) := by
      gcongr; exact TauCeti.setLAverage_le_div_mul_setLAverage_of_subset hQ_sub hB_ne_top
    _ = 2 ^ (Fintype.card ι + 1) *
          ⨍⁻ x in Metric.ball c R, ‖b x - ⨍ y in Metric.ball c R, b y‖ₑ ∂volume := by
      rw [hB_vol, ENNReal.mul_div_cancel_right (TauCeti.volume_dyadicCube_pos q.1 q.2).ne'
        (TauCeti.volume_dyadicCube_ne_top q.1 q.2), ← mul_assoc, mul_comm (2 : ℝ≥0∞), pow_succ]
    _ ≤ 2 ^ (Fintype.card ι + 1) * TauCeti.bmoSeminorm b (volume : Measure (ι → ℝ)) := by
      gcongr; exact TauCeti.setLAverage_enorm_sub_setAverage_le_bmoSeminorm b volume c R

private lemma bmo_dyadicCube_L2_oscillation [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {b : (ι → ℝ) → E}
    (hb : TauCeti.MemBMO b (volume : Measure (ι → ℝ))) (k : ℤ) (m : ι → ℤ) :
    IntegrableOn b (TauCeti.dyadicCube k m) volume ∧
      IntegrableOn (fun x ↦ ‖b x - ⨍ y in TauCeti.dyadicCube k m, b y‖ ^ 2)
        (TauCeti.dyadicCube k m) volume ∧
      ∫ x in TauCeti.dyadicCube k m, ‖b x - ⨍ y in TauCeti.dyadicCube k m, b y‖ ^ 2 ≤
        (14 * (2 : ℝ) ^ (4 * Fintype.card ι + 4) / (Real.log (3 / 2)) ^ 2) *
          (TauCeti.bmoSeminorm b volume).toReal ^ 2 *
          (volume : Measure (ι → ℝ)).real (TauCeti.dyadicCube k m) := by
  let Q := TauCeti.dyadicCube k m
  have hbQ : IntegrableOn b Q volume :=
    (hb.locallyIntegrable.integrableOn_isCompact (isCompact_closedBall _ _)).mono_set
      (TauCeti.dyadicCube_subset_closedBall k m)
  refine ⟨hbQ, ?_⟩
  rcases eq_or_ne (TauCeti.bmoSeminorm b (volume : Measure (ι → ℝ))) 0 with hzero | hpos
  · obtain ⟨b₀, hb₀⟩ := (TauCeti.bmoSeminorm_eq_zero_iff hb.locallyIntegrable).1 hzero
    have hQ0 : (volume : Measure (ι → ℝ)) Q ≠ 0 := (TauCeti.volume_dyadicCube_pos k m).ne'
    have hQtop : (volume : Measure (ι → ℝ)) Q ≠ ∞ := TauCeti.volume_dyadicCube_ne_top k m
    have hQ_real_ne : (volume : Measure (ι → ℝ)).real Q ≠ 0 :=
      (ENNReal.toReal_pos hQ0 hQtop).ne'
    have havg : (⨍ y in Q, b y ∂volume) = b₀ := by
      have hae : b =ᵐ[volume.restrict Q] fun _ ↦ b₀ := ae_restrict_of_ae hb₀
      rw [setAverage_eq, integral_congr_ae hae, setIntegral_const, smul_smul,
        inv_mul_cancel₀ hQ_real_ne, one_smul]
    have hdiff0 : (fun x ↦ ‖b x - ⨍ y in Q, b y‖ ^ 2) =ᵐ[volume.restrict Q] 0 := by
      filter_upwards [ae_restrict_of_ae hb₀] with x hx
      simp [havg, hx]
    have hint2 : IntegrableOn (fun x ↦ ‖b x - ⨍ y in Q, b y‖ ^ 2) Q volume :=
      (integrableOn_zero (μ := (volume : Measure (ι → ℝ))) (s := Q)).congr_fun_ae hdiff0.symm
    refine ⟨hint2, ?_⟩
    rw [integral_congr_ae hdiff0]
    simp only [Pi.zero_apply, integral_zero]
    positivity
  · set n : ℕ := Fintype.card ι
    set B_bmo : ℝ := (TauCeti.bmoSeminorm b (volume : Measure (ι → ℝ))).toReal
    have hB_pos : 0 < B_bmo := ENNReal.toReal_pos hpos hb.bmoSeminorm_ne_top
    let M : ℝ≥0 := (2 ^ (n + 1) * B_bmo).toNNReal
    have hM_val : (M : ℝ) = 2 ^ (n + 1) * B_bmo := Real.coe_toNNReal _ (by positivity)
    have hM_pos : 0 < (M : ℝ) := by rw [hM_val]; positivity
    have hM_eq : (M : ℝ≥0∞) = 2 ^ (n + 1) * TauCeti.bmoSeminorm b (volume : Measure (ι → ℝ)) := by
      rw [← ENNReal.ofReal_coe_nnreal, hM_val, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat,
        ENNReal.ofReal_toReal hb.bmoSeminorm_ne_top]
    let σ : ℝ := Real.log (3 / 2) / (2 ^ (n + 1) * M)
    have hlog_pos : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
    have hσ_pos : 0 < σ := div_pos hlog_pos (by positivity)
    have hσ_eq : σ * (2 ^ (n + 1) * (M : ℝ)) = Real.log (3 / 2) := div_mul_cancel₀ _ (by positivity)
    have hρ : Real.exp (σ * (2 ^ (n + 1) * (M : ℝ))) < 2 := by
      rw [hσ_eq, Real.exp_log (by norm_num)]; norm_num
    have hJN := TauCeti.setLIntegral_exp_mul_norm_sub_setAverage_le (q₀ := (k, m)) hbQ
      (fun q _ ↦ (bmo_dyadicCube_laverage_le hb.locallyIntegrable q).trans_eq hM_eq.symm) hρ
    rw [hσ_eq, Real.exp_log (by norm_num)] at hJN
    have h7 : 1 + 2 * (3 / 2 : ℝ) / (2 - 3 / 2) = 7 := by norm_num
    rw [h7] at hJN
    have hpt_sq : ∀ x, ‖‖b x - ⨍ y in Q, b y‖ ^ 2‖ₑ ≤
        ENNReal.ofReal (2 / σ ^ 2) *
          ENNReal.ofReal (Real.exp (σ * ‖b x - ⨍ y in Q, b y‖)) := fun x ↦ by
      have hre : ‖b x - ⨍ y in Q, b y‖ ^ 2 ≤
          (2 / σ ^ 2) * Real.exp (σ * ‖b x - ⨍ y in Q, b y‖) := by
        have hexp := Real.pow_div_factorial_le_exp (σ * ‖b x - ⨍ y in Q, b y‖) (by positivity) 2
        rw [Nat.factorial_two, Nat.cast_ofNat, mul_pow, div_le_iff₀ (by positivity)] at hexp
        rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hσ_pos 2), mul_comm _ (σ ^ 2)]
        linarith [hexp]
      rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal hre
    have hlint_sq : ∫⁻ x in Q, ‖‖b x - ⨍ y in Q, b y‖ ^ 2‖ₑ ≤
        ENNReal.ofReal (14 / σ ^ 2) * (volume : Measure (ι → ℝ)) Q := by
      calc ∫⁻ x in Q, ‖‖b x - ⨍ y in Q, b y‖ ^ 2‖ₑ
        _ ≤ ∫⁻ x in Q, ENNReal.ofReal (2 / σ ^ 2) *
              ENNReal.ofReal (Real.exp (σ * ‖b x - ⨍ y in Q, b y‖)) := lintegral_mono hpt_sq
        _ = ENNReal.ofReal (2 / σ ^ 2) *
              ∫⁻ x in Q, ENNReal.ofReal (Real.exp (σ * ‖b x - ⨍ y in Q, b y‖)) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (2 / σ ^ 2) * (ENNReal.ofReal 7 * (volume : Measure (ι → ℝ)) Q) := by
          gcongr
        _ = ENNReal.ofReal (14 / σ ^ 2) * (volume : Measure (ι → ℝ)) Q := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]; congr 2; ring
    have hmeas_sq : AEStronglyMeasurable (fun x ↦ ‖b x - ⨍ y in Q, b y‖ ^ 2)
        ((volume : Measure (ι → ℝ)).restrict Q) :=
      ((hb.locallyIntegrable.aestronglyMeasurable.sub
        aestronglyMeasurable_const).restrict.norm.pow 2)
    have hint2 : IntegrableOn (fun x ↦ ‖b x - ⨍ y in Q, b y‖ ^ 2) Q volume :=
      ⟨hmeas_sq, hlint_sq.trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (TauCeti.volume_dyadicCube_ne_top k m).lt_top)⟩
    refine ⟨hint2, ?_⟩
    have hofReal_int : ENNReal.ofReal (∫ x in Q, ‖b x - ⨍ y in Q, b y‖ ^ 2) ≤
        ENNReal.ofReal ((14 / σ ^ 2) * (volume : Measure (ι → ℝ)).real Q) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint2 (.of_forall fun _ ↦ sq_nonneg _),
        ENNReal.ofReal_mul (by positivity), MeasureTheory.measureReal_def,
        ENNReal.ofReal_toReal (TauCeti.volume_dyadicCube_ne_top k m)]
      simpa only [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)] using hlint_sq
    refine ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hofReal_int).trans_eq ?_
    congr 1; dsimp [σ]
    rw [hM_val, div_pow, div_div_eq_mul_div]
    have hpow2 : (2 : ℝ) ^ (n + 1) * ((2 : ℝ) ^ (n + 1) * B_bmo) =
        (2 : ℝ) ^ (2 * n + 2) * B_bmo := by
      rw [← mul_assoc, ← pow_add]; congr 2; omega
    rw [hpow2, mul_pow, ← pow_mul, show (2 * n + 2) * 2 = 4 * n + 4 by ring]
    ring

private lemma sum_dyadicDescendants_oscillation_sq_eq [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {b : (ι → ℝ) → E}
    (hb : TauCeti.MemBMO b (volume : Measure (ι → ℝ))) (k : ℤ) (m : ι → ℤ) (D : ℕ) :
    (∑ d ∈ Finset.range D, ∑ m' ∈ dyadicDescendants (d + 1) m,
        ‖(⨍ x in TauCeti.dyadicCube (k - (d + 1 : ℕ)) m', b x) -
          ⨍ x in TauCeti.dyadicCube (k - (d : ℕ)) (dyadicParent m'), b x‖ ^ 2 *
          (volume : Measure (ι → ℝ)).real (TauCeti.dyadicCube (k - (d + 1 : ℕ)) m')) +
      ∑ m' ∈ dyadicDescendants D m,
        ∫ x in TauCeti.dyadicCube (k - (D : ℕ)) m',
          ‖b x - ⨍ y in TauCeti.dyadicCube (k - (D : ℕ)) m', b y‖ ^ 2 =
      ∫ x in TauCeti.dyadicCube k m, ‖b x - ⨍ y in TauCeti.dyadicCube k m, b y‖ ^ 2 := by
  induction D with
  | zero => simp
  | succ D ih =>
    have hsplit : ∀ m₀ ∈ dyadicDescendants D m,
        (∫ x in TauCeti.dyadicCube (k - (D : ℕ)) m₀,
          ‖b x - ⨍ y in TauCeti.dyadicCube (k - (D : ℕ)) m₀, b y‖ ^ 2) =
        (∑ m' ∈ dyadicChildren m₀,
          ∫ x in TauCeti.dyadicCube (k - (D + 1 : ℕ)) m',
            ‖b x - ⨍ y in TauCeti.dyadicCube (k - (D + 1 : ℕ)) m', b y‖ ^ 2) +
        ∑ m' ∈ dyadicChildren m₀,
          ‖(⨍ x in TauCeti.dyadicCube (k - (D + 1 : ℕ)) m', b x) -
            ⨍ x in TauCeti.dyadicCube (k - (D : ℕ)) (dyadicParent m'), b x‖ ^ 2 *
            (volume : Measure (ι → ℝ)).real (TauCeti.dyadicCube (k - (D + 1 : ℕ)) m') := by
      intro m₀ _
      let c₀ : E := ⨍ y in TauCeti.dyadicCube (k - (D : ℕ)) m₀, b y
      have hbi := biUnion_dyadicCube_dyadicChildren (k - (D : ℕ)) m₀
      have hk_sub : (k - (D : ℕ)) - 1 = k - (D + 1 : ℕ) := by omega
      rw [hk_sub] at hbi
      have hint_par := (bmo_dyadicCube_L2_oscillation hb (k - D) m₀).2.1
      have hchild_int : ∀ m' ∈ dyadicChildren m₀,
          IntegrableOn (fun x ↦ ‖b x - c₀‖ ^ 2) (TauCeti.dyadicCube (k - (D + 1 : ℕ)) m')
            volume := fun m' hm' ↦ hint_par.mono_set (by
        have hpar : dyadicParent m' = m₀ := mem_dyadicChildren_iff.1 hm'
        rw [show k - (D : ℕ) = k - (D + 1 : ℕ) + 1 by omega, ← hpar]
        exact dyadicCube_subset_dyadicParent (k - (D + 1 : ℕ)) m')
      have hsum_int : ∫ x in TauCeti.dyadicCube (k - (D : ℕ)) m₀, ‖b x - c₀‖ ^ 2 =
          ∑ m' ∈ dyadicChildren m₀,
            ∫ x in TauCeti.dyadicCube (k - (D + 1 : ℕ)) m', ‖b x - c₀‖ ^ 2 := by
        rw [← hbi]
        exact integral_biUnion_finset (dyadicChildren m₀)
          (fun m' _ ↦ TauCeti.measurableSet_dyadicCube _ m')
          (fun m₁ _ m₂ _ hne ↦ TauCeti.disjoint_dyadicCube.2 hne) hchild_int
      rw [hsum_int, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m' hm' ↦ ?_
      have hpar : dyadicParent m' = m₀ := mem_dyadicChildren_iff.1 hm'
      have hb_m' := (bmo_dyadicCube_L2_oscillation hb (k - (D + 1 : ℕ)) m').1
      have hpyth := TauCeti.setIntegral_norm_sub_sq_eq_setIntegral_norm_sub_setAverage_sq_add
        (TauCeti.volume_dyadicCube_ne_top (k - (D + 1 : ℕ)) m') hb_m' (hchild_int m' hm')
      rw [hpyth, hpar, mul_comm ((volume : Measure (ι → ℝ)).real _)]
    have hpw : (dyadicDescendants D m : Set (ι → ℤ)).PairwiseDisjoint dyadicChildren :=
      fun m₁ _ m₂ _ hne ↦ disjoint_dyadicChildren hne
    have hsum1 : ∑ m₀ ∈ dyadicDescendants D m, ∑ m' ∈ dyadicChildren m₀,
        ∫ x in TauCeti.dyadicCube (k - (D + 1 : ℕ)) m',
          ‖b x - ⨍ y in TauCeti.dyadicCube (k - (D + 1 : ℕ)) m', b y‖ ^ 2 =
        ∑ m' ∈ dyadicDescendants (D + 1) m,
          ∫ x in TauCeti.dyadicCube (k - (D + 1 : ℕ)) m',
            ‖b x - ⨍ y in TauCeti.dyadicCube (k - (D + 1 : ℕ)) m', b y‖ ^ 2 := by
      rw [dyadicDescendants_succ]; convert (Finset.sum_biUnion hpw).symm
    have hsum2 : ∑ m₀ ∈ dyadicDescendants D m, ∑ m' ∈ dyadicChildren m₀,
        ‖(⨍ x in TauCeti.dyadicCube (k - (D + 1 : ℕ)) m', b x) -
          ⨍ x in TauCeti.dyadicCube (k - (D : ℕ)) (dyadicParent m'), b x‖ ^ 2 *
          (volume : Measure (ι → ℝ)).real (TauCeti.dyadicCube (k - (D + 1 : ℕ)) m') =
        ∑ m' ∈ dyadicDescendants (D + 1) m,
          ‖(⨍ x in TauCeti.dyadicCube (k - (D + 1 : ℕ)) m', b x) -
            ⨍ x in TauCeti.dyadicCube (k - (D : ℕ)) (dyadicParent m'), b x‖ ^ 2 *
            (volume : Measure (ι → ℝ)).real (TauCeti.dyadicCube (k - (D + 1 : ℕ)) m') := by
      rw [dyadicDescendants_succ]; convert (Finset.sum_biUnion hpw).symm
    rw [Finset.sum_range_succ, add_assoc]
    calc _ = (∑ d ∈ Finset.range D, ∑ m' ∈ dyadicDescendants (d + 1) m,
            ‖(⨍ x in TauCeti.dyadicCube (k - (d + 1 : ℕ)) m', b x) -
              ⨍ x in TauCeti.dyadicCube (k - (d : ℕ)) (dyadicParent m'), b x‖ ^ 2 *
              (volume : Measure (ι → ℝ)).real (TauCeti.dyadicCube (k - (d + 1 : ℕ)) m')) +
          ((∑ m₀ ∈ dyadicDescendants D m, ∑ m' ∈ dyadicChildren m₀,
              ∫ x in TauCeti.dyadicCube (k - (D + 1 : ℕ)) m',
                ‖b x - ⨍ y in TauCeti.dyadicCube (k - (D + 1 : ℕ)) m', b y‖ ^ 2) +
            (∑ m₀ ∈ dyadicDescendants D m, ∑ m' ∈ dyadicChildren m₀,
              ‖(⨍ x in TauCeti.dyadicCube (k - (D + 1 : ℕ)) m', b x) -
                ⨍ x in TauCeti.dyadicCube (k - (D : ℕ)) (dyadicParent m'), b x‖ ^ 2 *
                (volume : Measure (ι → ℝ)).real (TauCeti.dyadicCube (k - (D + 1 : ℕ)) m'))) := by
          rw [hsum1, hsum2]; ring
      _ = (∑ d ∈ Finset.range D, ∑ m' ∈ dyadicDescendants (d + 1) m,
            ‖(⨍ x in TauCeti.dyadicCube (k - (d + 1 : ℕ)) m', b x) -
              ⨍ x in TauCeti.dyadicCube (k - (d : ℕ)) (dyadicParent m'), b x‖ ^ 2 *
              (volume : Measure (ι → ℝ)).real (TauCeti.dyadicCube (k - (d + 1 : ℕ)) m')) +
          ∑ m₀ ∈ dyadicDescendants D m,
            ∫ x in TauCeti.dyadicCube (k - (D : ℕ)) m₀,
              ‖b x - ⨍ y in TauCeti.dyadicCube (k - (D : ℕ)) m₀, b y‖ ^ 2 := by
          rw [← Finset.sum_add_distrib]
          congr 1; exact Finset.sum_congr rfl fun m₀ hm₀ ↦ (hsplit m₀ hm₀).symm
      _ = _ := ih

/-- Every `BMO` function on `ι → ℝ` induces a dyadic cube Carleson oscillation measure
`bmoOscillationMeasure b` with constant `C_dyad(ι) * (bmoSeminorm b volume).toNNReal ^ 2`. -/
theorem isDyadicCubeCarlesonWith_bmoOscillationMeasure [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {b : (ι → ℝ) → E}
    (hb : TauCeti.MemBMO b (volume : Measure (ι → ℝ))) :
    IsDyadicCubeCarlesonWith
      (((14 * (2 : ℝ) ^ (4 * Fintype.card ι + 4) / (Real.log (3 / 2)) ^ 2 +
          (2 : ℝ) ^ (4 * Fintype.card ι + 2)).toNNReal + 1) *
        (TauCeti.bmoSeminorm b volume).toNNReal ^ 2)
      (bmoOscillationMeasure b) := by
  set n : ℕ := Fintype.card ι
  let C_JN_dim : ℝ := 14 * (2 : ℝ) ^ (4 * n + 4) / (Real.log (3 / 2)) ^ 2
  let C_top_dim : ℝ := (2 : ℝ) ^ (4 * n + 2)
  let C_dyad : ℝ≥0 := (C_JN_dim + C_top_dim).toNNReal + 1
  have hC_nn : 0 ≤ C_JN_dim + C_top_dim := by
    have hlog : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
    dsimp [C_JN_dim, C_top_dim]; positivity
  refine ⟨bmoOscillationMeasure_upperHalfSpace b, fun k m ↦ ?_⟩
  let w : ℤ × (ι → ℤ) → ℝ≥0∞ := fun p ↦ ENNReal.ofReal
    (‖(⨍ x in TauCeti.dyadicCube p.1 p.2, b x) -
      ⨍ x in TauCeti.dyadicCube (p.1 + 1) (dyadicParent p.2), b x‖ ^ 2 *
      (volume : Measure (ι → ℝ)).real (TauCeti.dyadicCube p.1 p.2))
  let term : ℤ × (ι → ℤ) → ℝ≥0∞ := fun p ↦
    w p * (DyadicCarlesonBox k m).indicator (fun _ ↦ 1) (dyadicCubeCenter p.1 p.2, (2 : ℝ) ^ p.1)
  have hbox_eval : bmoOscillationMeasure b (DyadicCarlesonBox k m) = ∑' p, term p := by
    rw [bmoOscillationMeasure_def, Measure.sum_apply _ (measurableSet_dyadicCarlesonBox k m)]
    refine tsum_congr fun p ↦ ?_
    dsimp only [term, w]
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_dyadicCarlesonBox k m)]
    rfl
  have hmem_box : ∀ (j : ℤ) (m' : ι → ℤ),
      (dyadicCubeCenter j m', (2 : ℝ) ^ j) ∈ DyadicCarlesonBox k m ↔
        j ≤ k ∧ m' ∈ dyadicDescendants (k - j).toNat m := fun j m' ↦ by
    rw [mem_dyadicCarlesonBox_iff]
    constructor
    · rintro ⟨hmem, _, hpow⟩
      have hjk : j ≤ k := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 hpow
      refine ⟨hjk, (mem_dyadicDescendants_iff_dyadicCube_subset (k - j).toNat k m m').2 ?_⟩
      have hkd : k - ((k - j).toNat : ℤ) = j := by omega
      rw [hkd]
      rcases TauCeti.dyadicCube_subset_or_disjoint hjk m' m with hsub | hdisj
      · exact hsub
      · exfalso
        exact Set.disjoint_left.1 hdisj (TauCeti.centre_mem_dyadicCube j m') hmem
    · rintro ⟨hjk, hm'⟩
      have hkd : k - ((k - j).toNat : ℤ) = j := by omega
      have hsub := (mem_dyadicDescendants_iff_dyadicCube_subset (k - j).toNat k m m').1 hm'
      rw [hkd] at hsub
      exact ⟨hsub (TauCeti.centre_mem_dyadicCube j m'), zpow_pos two_pos j,
        (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).2 hjk⟩
  let g : ℕ → ℝ≥0∞ := fun d ↦ ∑ m' ∈ dyadicDescendants d m, w (k - (d : ℕ), m')
  have htsum_eq : ∑' p, term p = ∑' d : ℕ, g d := by
    rw [tsum_prod' (f := term)]
    have hsplit_j : ∑' j : ℤ, ∑' m' : ι → ℤ, term (j, m') =
        ∑' d : ℤ, if 0 ≤ d then ∑' m' : ι → ℤ, term (k - d, m') else 0 := by
      let e : ℤ ≃ ℤ := Equiv.subLeft k
      rw [← e.tsum_eq fun j ↦ ∑' m' : ι → ℤ, term (j, m')]
      refine tsum_congr fun d ↦ ?_
      change (∑' m' : ι → ℤ, term (k - d, m')) = _
      split_ifs with hd
      · rfl
      · rw [tsum_eq_zero_iff]
        intro m'
        have hnot : (dyadicCubeCenter (k - d) m', (2 : ℝ) ^ (k - d)) ∉ DyadicCarlesonBox k m := by
          intro hm; have := (hmem_box (k - d) m').1 hm |>.1; omega
        simp [term, hnot]
    rw [hsplit_j]
    have hnat : (∑' d : ℤ, if 0 ≤ d then ∑' m' : ι → ℤ, term (k - d, m') else 0) =
        ∑' d : ℕ, ∑' m' : ι → ℤ, term (k - (d : ℤ), m') := by
      refine tsum_eq_tsum_of_ne_zero_bij (fun d ↦ (d.1 : ℤ))
        (fun a b h ↦ Subtype.ext (Nat.cast_inj.1 h)) ?_ ?_
      · intro d hd
        simp only [Function.mem_support, ne_eq] at hd
        have hd_nn : 0 ≤ d := by
          by_contra hneg
          simp [show ¬ (0 ≤ d) from hneg] at hd
        lift d to ℕ using hd_nn
        simp only [Int.natCast_nonneg, ↓reduceIte] at hd
        exact ⟨⟨d, hd⟩, rfl⟩
      · intro d; simp
    rw [hnat]
    refine tsum_congr fun d ↦ ?_
    have hfin : ∑' m' : ι → ℤ, term (k - (d : ℤ), m') =
        ∑ m' ∈ dyadicDescendants d m, term (k - (d : ℤ), m') :=
      tsum_eq_sum fun m' hm' ↦ by
        have hnot : (dyadicCubeCenter (k - (d : ℤ)) m', (2 : ℝ) ^ (k - (d : ℤ))) ∉
            DyadicCarlesonBox k m := fun h ↦ by
          have := (hmem_box (k - (d : ℤ)) m').1 h |>.2
          rw [show (k - (k - (d : ℤ))).toNat = d by omega] at this
          exact hm' this
        simp [term, hnot]
    rw [hfin]
    refine Finset.sum_congr rfl fun m' hm' ↦ ?_
    have hin : (dyadicCubeCenter (k - (d : ℤ)) m', (2 : ℝ) ^ (k - (d : ℤ))) ∈
        DyadicCarlesonBox k m := (hmem_box (k - (d : ℤ)) m').2 ⟨by omega, by simpa using hm'⟩
    simp [term, hin]
  have htop_bd : w (k, m) ≤
      ENNReal.ofReal (C_top_dim * (TauCeti.bmoSeminorm b volume).toReal ^ 2 *
        (volume : Measure (ι → ℝ)).real (TauCeti.dyadicCube k m)) := by
    have hpar_int : IntegrableOn b (TauCeti.dyadicCube (k + 1) (dyadicParent m)) volume :=
      (hb.locallyIntegrable.integrableOn_isCompact (isCompact_closedBall _ _)).mono_set
        (TauCeti.dyadicCube_subset_closedBall (k + 1) (dyadicParent m))
    have hnorm := TauCeti.norm_setAverage_sub_le_of_subset (dyadicCube_subset_dyadicParent k m)
      (TauCeti.volume_dyadicCube_pos k m).ne' (TauCeti.volume_dyadicCube_ne_top _ _) hpar_int
      (⨍ y in TauCeti.dyadicCube (k + 1) (dyadicParent m), b y)
    have hvol_ratio : (volume : Measure (ι →
      ℝ)).real (TauCeti.dyadicCube (k + 1) (dyadicParent m)) /
        (volume : Measure (ι → ℝ)).real (TauCeti.dyadicCube k m) = 2 ^ n := by
      rw [Measure.real, Measure.real, TauCeti.volume_dyadicCube_add_one k m (dyadicParent m),
        ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
        mul_div_cancel_right₀ _ (ENNReal.toReal_pos (TauCeti.volume_dyadicCube_pos k m).ne'
          (TauCeti.volume_dyadicCube_ne_top k m)).ne']
    have havg_par : ⨍ x in TauCeti.dyadicCube (k + 1) (dyadicParent m),
        ‖b x - ⨍ y in TauCeti.dyadicCube (k + 1) (dyadicParent m), b y‖ ≤
        (2 : ℝ) ^ (n + 1) * (TauCeti.bmoSeminorm b volume).toReal := by
      have hl := bmo_dyadicCube_laverage_le hb.locallyIntegrable (k + 1, dyadicParent m)
      dsimp only at hl
      have hpar_sub : IntegrableOn
          (fun x ↦ b x - ⨍ y in TauCeti.dyadicCube (k + 1) (dyadicParent m), b y)
          (TauCeti.dyadicCube (k + 1) (dyadicParent m)) volume :=
        hpar_int.sub (integrableOn_const (TauCeti.volume_dyadicCube_ne_top (k +
          1) (dyadicParent m)))
      rw [TauCeti.setLAverage_enorm_eq_ofReal_setAverage_norm hpar_sub] at hl
      have hrhs : (2 : ℝ≥0∞) ^ (n + 1) * TauCeti.bmoSeminorm b (volume : Measure (ι → ℝ)) =
          ENNReal.ofReal ((2 : ℝ) ^ (n + 1) * (TauCeti.bmoSeminorm b volume).toReal) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow zero_le_two,
          ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal hb.bmoSeminorm_ne_top]
      rw [hrhs] at hl
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hl
    have hdiff_le : ‖(⨍ x in TauCeti.dyadicCube k m, b x) -
        ⨍ x in TauCeti.dyadicCube (k + 1) (dyadicParent m), b x‖ ≤
        (2 : ℝ) ^ (2 * n + 1) * (TauCeti.bmoSeminorm b volume).toReal := by
      calc ‖(⨍ x in TauCeti.dyadicCube k m, b x) -
              ⨍ x in TauCeti.dyadicCube (k + 1) (dyadicParent m), b x‖
        _ ≤ (2 : ℝ) ^ n * ⨍ x in TauCeti.dyadicCube (k + 1) (dyadicParent m),
              ‖b x - ⨍ y in TauCeti.dyadicCube (k + 1) (dyadicParent m), b y‖ := by
          simpa [hvol_ratio] using hnorm
        _ ≤ (2 : ℝ) ^ n * ((2 : ℝ) ^ (n + 1) * (TauCeti.bmoSeminorm b volume).toReal) := by gcongr
        _ = (2 : ℝ) ^ (2 * n + 1) * (TauCeti.bmoSeminorm b volume).toReal := by
          rw [← mul_assoc, ← pow_add]; congr 2; omega
    refine ENNReal.ofReal_le_ofReal ?_
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hdiff_le 2
    rw [mul_pow, ← pow_mul, show (2 * n + 1) * 2 = 4 * n + 2 by ring] at hsq
    exact mul_le_mul_of_nonneg_right hsq ENNReal.toReal_nonneg
  have hfin_bd : ∀ N : ℕ, ∑ d ∈ Finset.range N, g d ≤
      ENNReal.ofReal ((C_JN_dim + C_top_dim) * (TauCeti.bmoSeminorm b volume).toReal ^ 2 *
        (volume : Measure (ι → ℝ)).real (TauCeti.dyadicCube k m)) := fun N ↦ by
    cases N with
    | zero => simp
    | succ D =>
      rw [Finset.sum_range_succ']
      have hg0 : g 0 = w (k, m) := by simp [g]
      have hdesc : ∑ d ∈ Finset.range D, g (d + 1) ≤
          ENNReal.ofReal (C_JN_dim * (TauCeti.bmoSeminorm b volume).toReal ^ 2 *
            (volume : Measure (ι → ℝ)).real (TauCeti.dyadicCube k m)) := by
        have hpy := sum_dyadicDescendants_oscillation_sq_eq hb k m D
        have hrem_nn : 0 ≤ ∑ m' ∈ dyadicDescendants D m,
            ∫ x in TauCeti.dyadicCube (k - (D : ℕ)) m',
              ‖b x - ⨍ y in TauCeti.dyadicCube (k - (D : ℕ)) m', b y‖ ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
        have hle_dim := ((le_add_of_nonneg_right hrem_nn).trans_eq hpy).trans
          (bmo_dyadicCube_L2_oscillation hb k m).2.2
        have hsum_real : ∑ d ∈ Finset.range D, g (d + 1) = ENNReal.ofReal
            (∑ d ∈ Finset.range D, ∑ m' ∈ dyadicDescendants (d + 1) m,
              ‖(⨍ x in TauCeti.dyadicCube (k - (d + 1 : ℕ)) m', b x) -
                ⨍ x in TauCeti.dyadicCube (k - (d : ℕ)) (dyadicParent m'), b x‖ ^ 2 *
                (volume : Measure (ι → ℝ)).real (TauCeti.dyadicCube (k - (d + 1 : ℕ)) m')) := by
          simp only [g, w]
          rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
            mul_nonneg (sq_nonneg _) MeasureTheory.measureReal_nonneg)]
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦
            mul_nonneg (sq_nonneg _) MeasureTheory.measureReal_nonneg)]
          refine Finset.sum_congr rfl fun m' _ ↦ ?_
          congr 4; push_cast; ring_nf
        rw [hsum_real]
        exact ENNReal.ofReal_le_ofReal hle_dim
      rw [add_comm, hg0]
      refine (add_le_add htop_bd hdesc).trans_eq ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; ring
  calc bmoOscillationMeasure b (DyadicCarlesonBox k m)
    _ = ∑' d : ℕ, g d := hbox_eval.trans htsum_eq
    _ = ⨆ N : ℕ, ∑ d ∈ Finset.range N, g d := ENNReal.tsum_eq_iSup_nat
    _ ≤ ENNReal.ofReal ((C_JN_dim + C_top_dim) * (TauCeti.bmoSeminorm b volume).toReal ^ 2 *
          (volume : Measure (ι → ℝ)).real (TauCeti.dyadicCube k m)) := iSup_le hfin_bd
    _ ≤ (C_dyad * (TauCeti.bmoSeminorm b volume).toNNReal ^ 2 : ℝ≥0) *
          (volume : Measure (ι → ℝ)) (TauCeti.dyadicCube k m) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        MeasureTheory.measureReal_def,
        ENNReal.ofReal_toReal (TauCeti.volume_dyadicCube_ne_top k m),
        ENNReal.coe_mul, ENNReal.coe_pow]
      gcongr
      · refine (ENNReal.ofReal_le_ofReal ?_).trans_eq ENNReal.ofReal_coe_nnreal
        simp [C_dyad, Real.coe_toNNReal _ hC_nn]
      · rw [ENNReal.coe_toNNReal hb.bmoSeminorm_ne_top,
          ← ENNReal.ofReal_toReal hb.bmoSeminorm_ne_top,
          ENNReal.ofReal_pow ENNReal.toReal_nonneg]
        simp

end OscillationMeasure

end Analysis.CarlesonHardyInterop
