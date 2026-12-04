module

public import PaperLib.Combinatorics.PlanarUnitDistanceDensity.Basic

import PaperLib.Meta.Megatheorem

/-!
# The Ambrus–Csiszárik–Matolcsi–Varga–Zsámboki Upper Bound

Registers the planar unit-distance upper-density bound of Ambrus, Csiszárik, Matolcsi, Varga, and
Zsámboki (`Math. Program.` 2023, `doi:10.1007/s10107-023-02012-9`; `arXiv:2207.14179`) as a
canonical `PaperLib` megatheorem pillar, derives the `m₁ < 1 / 4` corollaries, and provides
unmarked base cases and hypothesis-sharpness witnesses (under standard Lean axioms):

1. **Base cases (under standard Lean axioms)**: `0 ≤ m1BallReal ≤ 2 / 7` (from Moser's spindle),
   `upperDensityBallReal A ≤ 2 / 7` for measurable unit-distance-free planar sets, and
   `upperDensityBallReal A = 0` for any bounded planar set `A`
   (in particular `Metric.ball c (1 / 2)`).
2. **Sharpness counterexamples (standard axioms)**:
   - Dropping `IsUnitDistFree`: `Set.univ : Set (EuclideanSpace ℝ (Fin 2))` is null-measurable
     and has `upperDensityBallReal Set.univ = 1 > 247 / 1000`.
   - Dimension sharpness (`Fin 1` vs `Fin 2`): on `EuclideanSpace ℝ (Fin 1)`, the periodic
     unit-interval union `periodicUnitFreeOneD` is measurable, avoids unit distances, and has
     1D ball upper density `1 / 2 > 247 / 1000`.
3. **Canonical ACMVZ megatheorem and corollaries**:
   `acmvz_planarUnitDistanceFree_upperDensity_le` (`upperDensityBallReal A ≤ 247 / 1000`),
   `m1BallReal_le_acmvz`, `m1BallNat_le_acmvz`, and `m1BallReal_lt_quarter` (`m1BallReal < 1 / 4`).

## Main declarations

- `EuclideanGeometry.m1BallReal_nonneg_and_le_two_sevenths`,
  `EuclideanGeometry.upperDensityBallReal_le_two_sevenths`,
  `EuclideanGeometry.upperDensityBallReal_eq_zero_of_isBounded`,
  `EuclideanGeometry.upperDensityBallReal_ball_half_witness`
- `EuclideanGeometry.upperDensityBallReal_univ`,
  `EuclideanGeometry.acmvz_sharpness_drop_isUnitDistFree`
- `EuclideanGeometry.periodicUnitFreeOneD`,
  `EuclideanGeometry.measurableSet_periodicUnitFreeOneD`,
  `EuclideanGeometry.periodicUnitFreeOneD_unitDistFree`,
  `EuclideanGeometry.periodicUnitFreeOneD_upperDensity_eq_half`,
  `EuclideanGeometry.acmvz_sharpness_dim_one`
- `EuclideanGeometry.acmvz_planarUnitDistanceFree_upperDensity_le` (`megatheorem`),
  `EuclideanGeometry.m1BallReal_le_acmvz`, `EuclideanGeometry.m1BallNat_le_acmvz`,
  `EuclideanGeometry.m1BallReal_lt_quarter`, `EuclideanGeometry.m1BallNat_lt_quarter`

-
  (`\label{subsec:pudd-acmvz}`):
  - `\label{thm:pudd-acmvz}` (Ambrus, Csiszárik, Matolcsi, Varga, and Zsámboki, *The density of
    planar sets avoiding unit distances*, Math. Program., 2023,
    `doi:10.1007/s10107-023-02012-9`, `arXiv:2207.14179`):
    `acmvz_planarUnitDistanceFree_upperDensity_le`, `m1BallReal_le_acmvz`, `m1BallNat_le_acmvz`,
    `m1BallReal_lt_quarter`, `m1BallNat_lt_quarter`.
  - `\label{prop:pudd-acmvz-sharpness}`: `m1BallReal_nonneg_and_le_two_sevenths`,
    `upperDensityBallReal_le_two_sevenths`, `upperDensityBallReal_eq_zero_of_isBounded`,
    `upperDensityBallReal_ball_half_witness`, `acmvz_sharpness_drop_isUnitDistFree`,
    `acmvz_sharpness_dim_one`.
-/

@[expose] public section

open MeasureTheory

namespace EuclideanGeometry

/-! ### Under standard Lean axioms positive base cases -/

section StandardAxiomBaseCases

/-- Moser-spindle bounds (under standard Lean axioms) on `m1BallReal`: `0 ≤ m1BallReal` and
`m1BallReal ≤ 2 / 7`. -/
theorem m1BallReal_nonneg_and_le_two_sevenths : 0 ≤ m1BallReal ∧ m1BallReal ≤ 2 / 7 :=
  ⟨m1BallReal_nonneg, m1BallReal_le_two_sevenths⟩

/-- Under standard Lean axioms Moser-spindle density bound: every Lebesgue null-measurable
  unit-distance-free
subset `A ⊆ ℝ²` satisfies `upperDensityBallReal A ≤ 2 / 7`. -/
theorem upperDensityBallReal_le_two_sevenths {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : NullMeasurableSet A volume) (hAfree : IsUnitDistFree A) :
    upperDensityBallReal A ≤ 2 / 7 := by
  have hle : upperDensityBallReal A ≤ m1BallReal := by
    rw [m1BallReal_def]
    exact le_csSup ⟨1, by rintro d ⟨B, _, _, rfl⟩; exact upperDensityBallReal_le_one B⟩
      ⟨A, hA, hAfree, rfl⟩
  exact hle.trans m1BallReal_le_two_sevenths

/-- Every bounded planar set `A ⊆ ℝ²` has zero open-ball upper density
(`upperDensityBallReal A = 0`), proved solely from standard axioms. -/
theorem upperDensityBallReal_eq_zero_of_isBounded {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : Bornology.IsBounded A) : upperDensityBallReal A = 0 := by
  rw [upperDensityBallReal_def]
  obtain ⟨R, hR⟩ := hA.subset_ball (0 : EuclideanSpace ℝ (Fin 2))
  let C : ℝ := (volume (planarBall R)).toReal
  have hbound : ∀ᶠ r : ℝ in Filter.atTop,
      0 ≤ (volume (A ∩ planarBall r)).toReal / (volume (planarBall r)).toReal ∧
      (volume (A ∩ planarBall r)).toReal / (volume (planarBall r)).toReal ≤
        C / (Real.pi * r ^ 2) := by
    filter_upwards [Filter.eventually_gt_atTop 0] with r hr
    have hvol_pos : 0 < (volume (planarBall r)).toReal := by
      rw [volume_planarBall_toReal hr.le]; positivity
    refine ⟨div_nonneg ENNReal.toReal_nonneg hvol_pos.le, ?_⟩
    have hsub : A ∩ planarBall r ⊆ planarBall R := by
      intro x hx
      rw [mem_planarBall_iff]
      have hxR := Metric.mem_ball.mp (hR hx.1)
      simpa [dist_zero_right] using hxR
    have hnum : (volume (A ∩ planarBall r)).toReal ≤ C :=
      ENNReal.toReal_mono (volume_planarBall_ne_top R) (measure_mono hsub)
    rw [← volume_planarBall_toReal hr.le]
    exact div_le_div_of_nonneg_right hnum hvol_pos.le
  have htend_up : Filter.Tendsto (fun r : ℝ ↦ C / (Real.pi * r ^ 2)) Filter.atTop (nhds 0) := by
    have hden : Filter.Tendsto (fun r : ℝ ↦ Real.pi * r ^ 2) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop Real.pi_pos (Filter.tendsto_pow_atTop (by norm_num))
    exact tendsto_const_nhds.div_atTop hden
  have htend : Filter.Tendsto
      (fun r : ℝ ↦ (volume (A ∩ planarBall r)).toReal / (volume (planarBall r)).toReal)
      Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_up
      (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)
  exact htend.limsup_eq

/-- Positive base case (standard axioms): any open disc `Metric.ball c (1 / 2)` in `ℝ²` is
null-measurable, unit-distance-free, has `upperDensityBallReal (Metric.ball c (1 / 2)) = 0`, and
satisfies the ACMVZ bound `≤ 247 / 1000`. -/
theorem upperDensityBallReal_ball_half_witness (c : EuclideanSpace ℝ (Fin 2)) :
    NullMeasurableSet (Metric.ball c (1 / 2)) volume ∧
      IsUnitDistFree (Metric.ball c (1 / 2)) ∧
      upperDensityBallReal (Metric.ball c (1 / 2)) = 0 ∧
      upperDensityBallReal (Metric.ball c (1 / 2)) ≤ (247 : ℝ) / 1000 := by
  have hzero : upperDensityBallReal (Metric.ball c (1 / 2)) = 0 :=
    upperDensityBallReal_eq_zero_of_isBounded Metric.isBounded_ball
  refine ⟨Metric.isOpen_ball.nullMeasurableSet, isUnitDistFree_ball_half c, hzero, ?_⟩
  rw [hzero]
  norm_num

end StandardAxiomBaseCases

/-! ### Sharpness counterexamples (under standard Lean axioms) -/

section StandardAxiomSharpness

/-- The whole plane `Set.univ : Set (EuclideanSpace ℝ (Fin 2))` has open-ball upper density `1`. -/
theorem upperDensityBallReal_univ : upperDensityBallReal Set.univ = 1 := by
  rw [upperDensityBallReal_def]
  have htend : Filter.Tendsto
      (fun r : ℝ ↦ (volume (Set.univ ∩ planarBall r)).toReal / (volume (planarBall r)).toReal)
      Filter.atTop (nhds 1) := by
    refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [Filter.eventually_gt_atTop 0] with r hr
    have hvol_pos : (volume (planarBall r)).toReal ≠ 0 := by
      rw [volume_planarBall_toReal hr.le]; positivity
    simp [hvol_pos]
  exact htend.limsup_eq

/-- Hypothesis-sharpness witness (dropping `IsUnitDistFree`): `Set.univ` in `ℝ²` is
null-measurable yet violates the ACMVZ bound `≤ 247 / 1000`, having upper density `1`. -/
theorem acmvz_sharpness_drop_isUnitDistFree :
    NullMeasurableSet (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) volume ∧
      (247 : ℝ) / 1000 < upperDensityBallReal Set.univ := by
  refine ⟨nullMeasurableSet_univ, ?_⟩
  rw [upperDensityBallReal_univ]
  norm_num

/-- Periodic unit-distance-free subset `⋃ k : ℤ, [2k, 2k + 1)` of `EuclideanSpace ℝ (Fin 1)`. -/
def periodicUnitFreeOneD : Set (EuclideanSpace ℝ (Fin 1)) :=
  ⋃ k : ℤ, {x : EuclideanSpace ℝ (Fin 1) | (2 * k : ℝ) ≤ x 0 ∧ x 0 < 2 * k + 1}

/-- Definitional expansion of `EuclideanGeometry.periodicUnitFreeOneD`. -/
theorem periodicUnitFreeOneD_def : periodicUnitFreeOneD =
    ⋃ k : ℤ, {x : EuclideanSpace ℝ (Fin 1) | (2 * k : ℝ) ≤ x 0 ∧ x 0 < 2 * k + 1} := rfl

@[simp, grind =] theorem mem_periodicUnitFreeOneD_iff {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ periodicUnitFreeOneD ↔ ∃ k : ℤ, 2 * (k : ℝ) ≤ x 0 ∧ x 0 < 2 * (k : ℝ) + 1 := by
  simp only [periodicUnitFreeOneD_def, Set.mem_iUnion, Set.mem_ofPred_eq]

/-- `periodicUnitFreeOneD` is Borel measurable in `EuclideanSpace ℝ (Fin 1)`. -/
theorem measurableSet_periodicUnitFreeOneD : MeasurableSet periodicUnitFreeOneD := by
  rw [periodicUnitFreeOneD_def]
  refine MeasurableSet.iUnion fun k ↦ ?_
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable
  have hset : {x : EuclideanSpace ℝ (Fin 1) | (2 * k : ℝ) ≤ x 0 ∧ x 0 < 2 * k + 1} =
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) ⁻¹' Set.Ico ((2 * k : ℤ) : ℝ) (2 * k + 1) := by
    ext x
    simp [Set.mem_Ico]
  rw [hset]
  exact hmeas measurableSet_Ico

/-- `periodicUnitFreeOneD` avoids unit distances in `EuclideanSpace ℝ (Fin 1)`. -/
theorem periodicUnitFreeOneD_unitDistFree :
    ∀ x ∈ periodicUnitFreeOneD, ∀ y ∈ periodicUnitFreeOneD, dist x y ≠ 1 := by
  intro x hx y hy hxy
  rw [mem_periodicUnitFreeOneD_iff] at hx hy
  obtain ⟨k, hkx1, hkx2⟩ := hx
  obtain ⟨m, hmy1, hmy2⟩ := hy
  have hdist : dist x y = |x 0 - y 0| := by
    rw [PiLp.dist_eq_of_L2]
    simp [Real.dist_eq, Real.sqrt_sq_eq_abs]
  rw [hdist] at hxy
  rcases lt_trichotomy k m with hkm | rfl | hmk
  · have hkm1 : (k : ℝ) + 1 ≤ m := by exact_mod_cast Int.add_one_le_iff.mpr hkm
    have hlt : 1 < y 0 - x 0 := by linarith
    rw [abs_of_neg (by linarith : x 0 - y 0 < 0)] at hxy
    linarith
  · have hlt : |x 0 - y 0| < 1 := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
    linarith
  · have hmk1 : (m : ℝ) + 1 ≤ k := by exact_mod_cast Int.add_one_le_iff.mpr hmk
    have hlt : 1 < x 0 - y 0 := by linarith
    rw [abs_of_pos (by linarith : 0 < x 0 - y 0)] at hxy
    linarith

private lemma volume_preimage_coord0 {S : Set ℝ} (hS : MeasurableSet S) :
    volume {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ S} = volume S := by
  let f : EuclideanSpace ℝ (Fin 1) → ℝ :=
    (MeasurableEquiv.funUnique (Fin 1) ℝ) ∘ (@WithLp.ofLp 2 (Fin 1 → ℝ))
  have hf : MeasurePreserving f volume volume :=
    (volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_ofLp (Fin 1))
  have hpre : f ⁻¹' S = {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ S} := by
    ext x
    simp [f]
  rw [← hpre]
  exact hf.measure_preimage hS.nullMeasurableSet

private lemma norm_euclidean_fin_one (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  rw [PiLp.norm_eq_of_L2]
  simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

private lemma volume_ball_oneD (r : ℝ) :
    volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) r) = ENNReal.ofReal (2 * r) := by
  have hset : Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) r =
      {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Ioo (-r) r} := by
    ext x
    simp only [Metric.mem_ball, dist_zero_right, norm_euclidean_fin_one, abs_lt,
      Set.mem_ofPred_eq, Set.mem_Ioo]
  rw [hset, volume_preimage_coord0 measurableSet_Ioo, Real.volume_Ioo, sub_neg_eq_add, two_mul]

private lemma volume_periodic_inter_ball_bounds {r : ℝ} (hr : 0 < r) :
    r - 2 ≤ (volume (periodicUnitFreeOneD ∩
        Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) r)).toReal ∧
      (volume (periodicUnitFreeOneD ∩
        Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) r)).toReal ≤ r + 2 := by
  let A₁ : Set ℝ := ⋃ k : ℤ, Set.Ico (2 * (k : ℝ)) (2 * (k : ℝ) + 1)
  have hA₁m : MeasurableSet A₁ := MeasurableSet.iUnion fun _ ↦ measurableSet_Ico
  have hset : periodicUnitFreeOneD ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) r =
      {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ A₁ ∩ Set.Ioo (-r) r} := by
    ext x
    simp only [Set.mem_inter_iff, mem_periodicUnitFreeOneD_iff, Metric.mem_ball, dist_zero_right,
      norm_euclidean_fin_one, abs_lt, Set.mem_ofPred_eq, A₁, Set.mem_iUnion, Set.mem_Ico,
      Set.mem_Ioo]
  rw [hset, volume_preimage_coord0 (hA₁m.inter measurableSet_Ioo)]
  let m : ℕ := Nat.floor (r / 2)
  have hm_le : 2 * (m : ℝ) ≤ r := by
    have h := Nat.floor_le (by positivity : 0 ≤ r / 2)
    linarith
  have hr_lt : r < 2 * (m : ℝ) + 2 := by
    have h := Nat.lt_floor_add_one (r / 2)
    linarith
  let S₁ : Finset ℤ := Finset.Ico (-(m : ℤ)) (m : ℤ)
  have hS₁_card : S₁.card = 2 * m := by
    simp only [S₁, Int.card_Ico, sub_neg_eq_add]
    omega
  have hsub_low : (⋃ k ∈ S₁, Set.Ioo (2 * (k : ℝ)) (2 * (k : ℝ) + 1)) ⊆ A₁ ∩ Set.Ioo (-r) r := by
    intro x hx
    rcases Set.mem_iUnion.mp hx with ⟨k, hk⟩
    rcases Set.mem_iUnion.mp hk with ⟨hkmem, hkx1, hkx2⟩
    rw [Finset.mem_Ico] at hkmem
    have hk1' : -(m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkmem.1
    have hk2' : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hkmem.2
    refine ⟨Set.mem_iUnion.mpr ⟨k, hkx1.le, hkx2⟩, ?_, ?_⟩ <;> linarith
  have hdisj : Set.PairwiseDisjoint (S₁ : Set ℤ)
      (fun k ↦ Set.Ioo (2 * (k : ℝ)) (2 * (k : ℝ) + 1)) := by
    intro k _ l _ hkl
    rw [Function.onFun, Set.disjoint_left]
    intro x hxk hxl
    rcases lt_or_gt_of_ne hkl with hlt | hgt
    · have h1 : (k : ℝ) + 1 ≤ l := by exact_mod_cast Int.add_one_le_iff.mpr hlt
      linarith [hxk.2, hxl.1]
    · have h1 : (l : ℝ) + 1 ≤ k := by exact_mod_cast Int.add_one_le_iff.mpr hgt
      linarith [hxk.1, hxl.2]
  have hvol_low_enn : ENNReal.ofReal (2 * (m : ℝ)) ≤ volume (A₁ ∩ Set.Ioo (-r) r) := by
    have hbi : volume (⋃ k ∈ S₁, Set.Ioo (2 * (k : ℝ)) (2 * (k : ℝ) + 1)) =
        ∑ _k ∈ S₁, (1 : ENNReal) := by
      rw [measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_Ioo)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Real.volume_Ioo]
      norm_num
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, hS₁_card] at hbi
    calc ENNReal.ofReal (2 * (m : ℝ)) = ((2 * m : ℕ) : ENNReal) := by
          rw [Nat.cast_mul, Nat.cast_ofNat, ENNReal.ofReal_mul (by norm_num),
            ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
      _ = volume (⋃ k ∈ S₁, Set.Ioo (2 * (k : ℝ)) (2 * (k : ℝ) + 1)) := hbi.symm
      _ ≤ volume (A₁ ∩ Set.Ioo (-r) r) := measure_mono hsub_low
  let S₂ : Finset ℤ := Finset.Ico (-((m + 1 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ)
  have hS₂_card : S₂.card = 2 * (m + 1) := by
    simp only [S₂, Int.card_Ico, sub_neg_eq_add]
    omega
  have hsub_up : A₁ ∩ Set.Ioo (-r) r ⊆ ⋃ k ∈ S₂, Set.Ico (2 * (k : ℝ)) (2 * (k : ℝ) + 1) := by
    rintro x ⟨hxA, hxr1, hxr2⟩
    rcases Set.mem_iUnion.mp hxA with ⟨k, hkx1, hkx2⟩
    have hlow : -((m + 1 : ℕ) : ℤ) ≤ k := by
      by_contra! hlt
      have hk_le : k + 1 ≤ -((m + 1 : ℕ) : ℤ) := Int.add_one_le_iff.mpr hlt
      have h1 : (k : ℝ) + 1 ≤ -((m + 1 : ℕ) : ℝ) := by exact_mod_cast hk_le
      push_cast at h1
      linarith
    have hup : k < ((m + 1 : ℕ) : ℤ) := by
      have h1 : (2 * (k : ℝ)) < 2 * ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
      have h2 : (k : ℝ) < ((m + 1 : ℕ) : ℝ) := by linarith
      exact_mod_cast h2
    exact Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨Finset.mem_Ico.mpr ⟨hlow, hup⟩, hkx1, hkx2⟩⟩
  have hvol_up_enn : volume (A₁ ∩ Set.Ioo (-r) r) ≤ ENNReal.ofReal (2 * (m : ℝ) + 2) := by
    have hsum : ∑ k ∈ S₂, volume (Set.Ico (2 * (k : ℝ)) (2 * (k : ℝ) + 1)) =
        ((2 * (m + 1) : ℕ) : ENNReal) := by
      calc ∑ k ∈ S₂, volume (Set.Ico (2 * (k : ℝ)) (2 * (k : ℝ) + 1))
          = ∑ _k ∈ S₂, (1 : ENNReal) := Finset.sum_congr rfl fun k _ ↦ by
              rw [Real.volume_Ico]; norm_num
        _ = ((2 * (m + 1) : ℕ) : ENNReal) := by simp [hS₂_card]
    calc volume (A₁ ∩ Set.Ioo (-r) r)
        ≤ volume (⋃ k ∈ S₂, Set.Ico (2 * (k : ℝ)) (2 * (k : ℝ) + 1)) := measure_mono hsub_up
      _ ≤ ∑ k ∈ S₂, volume (Set.Ico (2 * (k : ℝ)) (2 * (k : ℝ) + 1)) :=
          measure_biUnion_finset_le S₂ _
      _ = ((2 * (m + 1) : ℕ) : ENNReal) := hsum
      _ = ENNReal.ofReal (2 * (m : ℝ) + 2) := by
          rw [← ENNReal.ofReal_natCast, Nat.cast_mul, Nat.cast_add]; push_cast; ring_nf
  have hlow_real : 2 * (m : ℝ) ≤ (volume (A₁ ∩ Set.Ioo (-r) r)).toReal := by
    have hfin : volume (A₁ ∩ Set.Ioo (-r) r) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hvol_up_enn
    simpa [ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * (m : ℝ))] using
      ENNReal.toReal_mono hfin hvol_low_enn
  have hup_real : (volume (A₁ ∩ Set.Ioo (-r) r)).toReal ≤ 2 * (m : ℝ) + 2 := by
    simpa [ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * (m : ℝ) + 2)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_up_enn
  exact ⟨by linarith, by linarith⟩

/-- The 1D open-ball upper density of `periodicUnitFreeOneD` in `EuclideanSpace ℝ (Fin 1)` equals
`1 / 2`. -/
theorem periodicUnitFreeOneD_upperDensity_eq_half :
    Filter.limsup (fun r : ℝ ↦
      (volume (periodicUnitFreeOneD ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) r)).toReal /
        (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) r)).toReal) Filter.atTop = 1 / 2 := by
  have hbound : ∀ᶠ r : ℝ in Filter.atTop,
      1 / 2 - 1 / r ≤
        (volume (periodicUnitFreeOneD ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) r)).toReal /
          (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) r)).toReal ∧
      (volume (periodicUnitFreeOneD ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) r)).toReal /
        (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) r)).toReal ≤ 1 / 2 + 1 / r := by
    filter_upwards [Filter.eventually_gt_atTop 0] with r hr
    have ⟨hlow, hup⟩ := volume_periodic_inter_ball_bounds hr
    have hball : (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) r)).toReal = 2 * r := by
      rw [volume_ball_oneD r, ENNReal.toReal_ofReal (by positivity)]
    rw [hball]
    have h2r : 0 < 2 * r := by positivity
    constructor
    · rw [show 1 / 2 - 1 / r = (r - 2) / (2 * r) by field_simp]
      exact div_le_div_of_nonneg_right hlow h2r.le
    · rw [show 1 / 2 + 1 / r = (r + 2) / (2 * r) by field_simp]
      exact div_le_div_of_nonneg_right hup h2r.le
  have htend_inv : Filter.Tendsto (fun r : ℝ ↦ 1 / r) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Filter.tendsto_id
  have htend_low : Filter.Tendsto (fun r : ℝ ↦ 1 / 2 - 1 / r) Filter.atTop (nhds (1 / 2)) := by
    simpa using tendsto_const_nhds.sub htend_inv
  have htend_up : Filter.Tendsto (fun r : ℝ ↦ 1 / 2 + 1 / r) Filter.atTop (nhds (1 / 2)) := by
    simpa using tendsto_const_nhds.add htend_inv
  have htend : Filter.Tendsto (fun r : ℝ ↦
      (volume (periodicUnitFreeOneD ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) r)).toReal /
        (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) r)).toReal)
      Filter.atTop (nhds (1 / 2)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' htend_low htend_up
      (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)
  exact htend.limsup_eq

/-- Dimension-sharpness witness (`Fin 1` vs `Fin 2`): `periodicUnitFreeOneD` in
`EuclideanSpace ℝ (Fin 1)` is Borel measurable and unit-distance-free, yet has 1D ball upper
density strictly greater than `247 / 1000`. -/
theorem acmvz_sharpness_dim_one :
    MeasurableSet periodicUnitFreeOneD ∧
      (∀ x ∈ periodicUnitFreeOneD, ∀ y ∈ periodicUnitFreeOneD, dist x y ≠ 1) ∧
      (247 : ℝ) / 1000 < Filter.limsup (fun r : ℝ ↦
        (volume (periodicUnitFreeOneD ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) r)).toReal /
          (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) r)).toReal) Filter.atTop := by
  refine ⟨measurableSet_periodicUnitFreeOneD, periodicUnitFreeOneD_unitDistFree, ?_⟩
  rw [periodicUnitFreeOneD_upperDensity_eq_half]
  norm_num

end StandardAxiomSharpness

/-! ### Canonical ACMVZ megatheorem and corollaries -/

section ACMVZ

/-- **Ambrus–Csiszárik–Matolcsi–Varga–Zsámboki upper bound** (`Math. Program.` 2023,
`doi:10.1007/s10107-023-02012-9`; `arXiv:2207.14179`): every Lebesgue null-measurable
unit-distance-free subset `A ⊆ EuclideanSpace ℝ (Fin 2)` has real-radius open-ball upper density
at most `247 / 1000`. -/
megatheorem acmvz_planarUnitDistanceFree_upperDensity_le
    (A : Set (EuclideanSpace ℝ (Fin 2))) (hA : NullMeasurableSet A volume)
    (hAfree : IsUnitDistFree A) :
    upperDensityBallReal A ≤ (247 : ℝ) / 1000

/-- ACMVZ upper bound on the real-radius ball supremum `m1BallReal`: `m1BallReal ≤ 247 / 1000`. -/
@[megatheorem_corollary]
theorem m1BallReal_le_acmvz : m1BallReal ≤ (247 : ℝ) / 1000 := by
  rw [m1BallReal_def]
  refine csSup_le
    ⟨0, ∅, nullMeasurableSet_empty, isUnitDistFree_empty, upperDensityBallReal_empty⟩ ?_
  rintro _ ⟨A, hA, hAfree, rfl⟩
  exact acmvz_planarUnitDistanceFree_upperDensity_le A hA hAfree

/-- ACMVZ upper bound on the integer-radius ball supremum `m1BallNat`: `m1BallNat ≤ 247 / 1000`. -/
@[megatheorem_corollary]
theorem m1BallNat_le_acmvz : m1BallNat ≤ (247 : ℝ) / 1000 :=
  m1BallNat_le_m1BallReal.trans m1BallReal_le_acmvz

/-- Negative resolution of Erdős's `1 / 4` density question (`m1BallReal < 1 / 4`) via the ACMVZ
bound `m1BallReal ≤ 247 / 1000`. -/
@[megatheorem_corollary]
theorem m1BallReal_lt_quarter : m1BallReal < 1 / 4 :=
  m1BallReal_le_acmvz.trans_lt (by norm_num)

/-- Negative resolution of Erdős's `1 / 4` density question for integer-radius balls
(`m1BallNat < 1 / 4`). -/
@[megatheorem_corollary]
theorem m1BallNat_lt_quarter : m1BallNat < 1 / 4 :=
  m1BallNat_le_acmvz.trans_lt (by norm_num)

end ACMVZ

end EuclideanGeometry
