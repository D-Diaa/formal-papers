module

public import PaperLib.NumericalAnalysis.QuasiMonteCarlo.ScrambledNet.VitaliVariation
public import PaperLib.NumericalAnalysis.QuasiMonteCarlo.ScrambledNet.WalshParseval

import Mathlib.Analysis.BoxIntegral.Partition.Measure
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv

/-!
# Prepartitions, Shift Boxes, Unit-Cube Marginals, and Hardy–Krause Variation

This module develops prepartition Vitali inequalities, `b`-adic shift subboxes, coordinate-subset
marginals on `[0, 1]^s` (`QMC.unitCubeMarginal`), preservation of continuity, `L^p` norms, Walsh
shell energies, and distributional mixed weak derivatives under marginalization, together with the
Hardy–Krause generalized Vitali variation (`QMC.eHardyKrauseVitaliVar`,
`QMC.hardyKrauseVitaliVarSq`).

## Main declarations

- `QMC.isPartition_disjUnion_compl`, `QMC.ofReal_vitaliPartitionSum_le_generalizedVitaliVar`,
  `QMC.vitaliPartitionSumSq_le_generalizedVitaliVarReal_sq_of_prepartition`: prepartition extensions
  to full partitions of `QMC.unitBox s`.
- `QMC.alternatingSum_swap_min_max`, `QMC.abs_alternatingSum_eq_min_max`: endpoint-order invariance
  for alternating box sums.
- `QMC.bAdicShiftPoint`, `QMC.bAdicBetweenBox`, `QMC.bAdicBetweenPrepartition`: `b`-adic shift
  boxes between distinct fine subcells inside each coarse cell, with volume bounds and disjoint
  prepartitions.
- `QMC.coordSplitEquiv`, `QMC.mergeCoords`, `QMC.mergeCoordsEquiv`,
  `QMC.measurePreserving_mergeCoordsEquiv_unitCube`: measure-preserving splitting of `Fin s` along
  a coordinate subset `u : Finset (Fin s)`.
- `QMC.unitCubeMarginal`, `QMC.continuousOn_unitCubeMarginal`, `QMC.eLpNorm_unitCubeMarginal_le`,
  `QMC.walshShellEnergy_eq_unitCubeMarginal`, `QMC.hasWeakMixedDerivOn_unitCubeMarginal`:
  unit-cube marginals, their `L^p` and weak-derivative stability, and exact identification with
  Walsh shell energies on lower-dimensional faces.
- `QMC.eHardyKrauseVitaliVar`, `QMC.hardyKrauseVitaliVarSq`,
  `QMC.hardyKrauseVitaliVarSq_le_sum_eLpNorm`, `QMC.kink2D_hardyKrauseVitaliVar_witness`:
  Hardy–Krause generalized Vitali variation, mixed weak derivative `L^p` bounds, and a non-vacuous
  strict-positivity witness on `MixedWeakDeriv.kink2D`.
-/

@[expose] public section

open scoped BigOperators ENNReal BoxIntegral Distributions Topology
open MeasureTheory Set Filter MixedWeakDeriv
open PaperLib.MeasureTheory

namespace QMC

/-! ### Prepartition extension to partitions of `unitBox` -/

/-- Extending any prepartition `π` of `QMC.unitBox s` by its complement `π.compl` yields a full
partition of `QMC.unitBox s`. -/
theorem isPartition_disjUnion_compl {s : ℕ} (π : BoxIntegral.Prepartition (unitBox s)) :
    (π.disjUnion π.compl (π.iUnion_compl.symm ▸ disjoint_sdiff_self_right)).IsPartition :=
  BoxIntegral.Prepartition.isPartitionDisjUnionOfEqDiff π.iUnion_compl

/-- Every prepartition Vitali sum is bounded in `ℝ≥0∞` by `QMC.generalizedVitaliVar α f`. -/
theorem ofReal_vitaliPartitionSum_le_generalizedVitaliVar {s : ℕ} (α : ℝ)
    (f : (Fin s → ℝ) → ℝ) (π : BoxIntegral.Prepartition (unitBox s)) :
    ENNReal.ofReal (vitaliPartitionSum α f π) ≤ generalizedVitaliVar α f := by
  classical
  let πfull := π.disjUnion π.compl (π.iUnion_compl.symm ▸ disjoint_sdiff_self_right)
  have hsub : π.boxes ⊆ πfull.boxes := Finset.subset_union_left
  have hsq : vitaliPartitionSumSq α f π ≤ vitaliPartitionSumSq α f πfull := by
    rw [vitaliPartitionSumSq_def, vitaliPartitionSumSq_def]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub
      fun _ _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  have hle : vitaliPartitionSum α f π ≤ vitaliPartitionSum α f πfull := by
    rw [vitaliPartitionSum_def, vitaliPartitionSum_def]; exact Real.sqrt_le_sqrt hsq
  exact (ENNReal.ofReal_le_ofReal hle).trans
    (le_generalizedVitaliVar α f (isPartition_disjUnion_compl π))

/-- When `QMC.generalizedVitaliVar α f` is finite, every prepartition Vitali sum is bounded above
by `QMC.generalizedVitaliVarReal α f`. -/
theorem vitaliPartitionSum_le_generalizedVitaliVarReal_of_prepartition {s : ℕ} (α : ℝ)
    (f : (Fin s → ℝ) → ℝ) (hf : generalizedVitaliVar α f ≠ ∞)
    (π : BoxIntegral.Prepartition (unitBox s)) :
    vitaliPartitionSum α f π ≤ generalizedVitaliVarReal α f := by
  have h := ENNReal.toReal_mono hf (ofReal_vitaliPartitionSum_le_generalizedVitaliVar α f π)
  rwa [ENNReal.toReal_ofReal (vitaliPartitionSum_nonneg α f π)] at h

/-- When `QMC.generalizedVitaliVar α f` is finite, every squared prepartition Vitali sum is bounded
above by `QMC.generalizedVitaliVarReal α f ^ 2`. -/
theorem vitaliPartitionSumSq_le_generalizedVitaliVarReal_sq_of_prepartition {s : ℕ} (α : ℝ)
    (f : (Fin s → ℝ) → ℝ) (hf : generalizedVitaliVar α f ≠ ∞)
    (π : BoxIntegral.Prepartition (unitBox s)) :
    vitaliPartitionSumSq α f π ≤ generalizedVitaliVarReal α f ^ 2 := by
  have h := vitaliPartitionSum_le_generalizedVitaliVarReal_of_prepartition α f hf π
  rw [← vitaliPartitionSum_sq α f π]
  exact pow_le_pow_left₀ (vitaliPartitionSum_nonneg α f π) h 2

/-! ### Endpoint-order invariance for alternating box sums -/

/-- Reordering coordinates where `q j < p j` scales `alternatingSum f p q` by `-1` per
flipped coordinate. -/
theorem alternatingSum_swap_min_max {s : ℕ} (f : (Fin s → ℝ) → ℝ) (p q : Fin s → ℝ) :
    alternatingSum f p q =
      (-1 : ℝ) ^ (Finset.univ.filter fun j ↦ q j < p j).card *
        alternatingSum f (fun j ↦ min (p j) (q j)) (fun j ↦ max (p j) (q j)) := by
  classical
  let T : Finset (Fin s) := Finset.univ.filter fun j ↦ q j < p j
  let lo : Fin s → ℝ := fun j ↦ min (p j) (q j)
  let hi : Fin s → ℝ := fun j ↦ max (p j) (q j)
  rw [alternatingSum_real_eq, alternatingSum_real_eq, Finset.mul_sum]
  refine Finset.sum_nbij' (fun u ↦ symmDiff u T) (fun v ↦ symmDiff v T)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
    (fun u _ ↦ symmDiff_symmDiff_cancel_right T u)
    (fun v _ ↦ symmDiff_symmDiff_cancel_right T v) fun u _ ↦ ?_
  have hcorner : boxCorner p q u = boxCorner lo hi (symmDiff u T) := by
    ext j
    simp only [boxCorner_apply, lo, hi, T, Finset.mem_symmDiff, Finset.mem_filter,
      Finset.mem_univ, true_and]
    by_cases hqp : q j < p j
    · have hle : q j ≤ p j := hqp.le
      by_cases hju : j ∈ u <;> simp [hqp, hju, hle]
    · have hle : p j ≤ q j := not_lt.1 hqp
      by_cases hju : j ∈ u <;> simp [hqp, hju, hle]
  have hcard : (symmDiff u T).card + 2 * (u ∩ T).card = u.card + T.card := by
    have h1 := Finset.card_sdiff_add_card_inter u T
    have h2 := Finset.card_sdiff_add_card_inter T u
    have hsd : symmDiff u T = u \ T ∪ T \ u := rfl
    have hdisj : Disjoint (u \ T) (T \ u) := disjoint_sdiff_sdiff
    rw [hsd, Finset.card_union_of_disjoint hdisj, Finset.inter_comm T u] at *
    omega
  have hsign : (-1 : ℝ) ^ u.card = (-1 : ℝ) ^ T.card * (-1 : ℝ) ^ (symmDiff u T).card := by
    have heven : (-1 : ℝ) ^ ((symmDiff u T).card + 2 * (u ∩ T).card) =
        (-1 : ℝ) ^ (symmDiff u T).card := by
      rw [pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
    have h1 := congrArg ((-1 : ℝ) ^ ·) hcard
    rw [heven, pow_add] at h1
    have hsq : (-1 : ℝ) ^ T.card * (-1 : ℝ) ^ T.card = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    rw [h1, mul_left_comm, hsq, mul_one]
  rw [hcorner, hsign]; ring

/-- Absolute value of `alternatingSum f p q` is invariant under replacing `(p, q)` by
`(fun j ↦ min (p j) (q j), fun j ↦ max (p j) (q j))`. -/
theorem abs_alternatingSum_eq_min_max {s : ℕ} (f : (Fin s → ℝ) → ℝ) (p q : Fin s → ℝ) :
    |alternatingSum f p q| =
      |alternatingSum f (fun j ↦ min (p j) (q j)) (fun j ↦ max (p j) (q j))| := by
  rw [alternatingSum_swap_min_max, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

/-! ### `b`-adic shift boxes and disjoint prepartitions -/

/-- Shifted evaluation point `((c j * b + r j) + y j) / b ^ (m j)` inside a fine `b`-adic
subcell. -/
noncomputable def bAdicShiftPoint (b : ℕ) {d : ℕ} (m c r : Fin d → ℕ) (y : Fin d → ℝ) :
    Fin d → ℝ :=
  fun j ↦ ((c j * b + r j : ℝ) + y j) / (b : ℝ) ^ (m j)

lemma bAdicShiftPoint_def (b : ℕ) {d : ℕ} (m c r : Fin d → ℕ) (y : Fin d → ℝ) (j : Fin d) :
    bAdicShiftPoint b m c r y j = ((c j * b + r j : ℝ) + y j) / (b : ℝ) ^ (m j) := rfl

/-- Axis-parallel box spanned by the two shifted `b`-adic points `bAdicShiftPoint b m c r y` and
`bAdicShiftPoint b m c r' y` when `∀ j, r j ≠ r' j`. -/
noncomputable def bAdicBetweenBox {b d : ℕ} (hb : 0 < b) (m c r r' : Fin d → ℕ)
    (hrr' : ∀ j, r j ≠ r' j) (y : Fin d → ℝ) : BoxIntegral.Box (Fin d) where
  lower j := min (bAdicShiftPoint b m c r y j) (bAdicShiftPoint b m c r' y j)
  upper j := max (bAdicShiftPoint b m c r y j) (bAdicShiftPoint b m c r' y j)
  lower_lt_upper j := min_lt_max.2 <| by
    have hbp : (b : ℝ) ^ (m j) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hb.ne')
    intro h
    have hnum := (div_left_inj₀ hbp).1 h
    have hr : (r j : ℝ) = (r' j : ℝ) := by linarith
    exact hrr' j (Nat.cast_injective hr)

lemma bAdicBetweenBox_lower {b d : ℕ} (hb : 0 < b) (m c r r' : Fin d → ℕ)
    (hrr' : ∀ j, r j ≠ r' j) (y : Fin d → ℝ) (j : Fin d) :
    (bAdicBetweenBox hb m c r r' hrr' y).lower j =
      min (bAdicShiftPoint b m c r y j) (bAdicShiftPoint b m c r' y j) := rfl

lemma bAdicBetweenBox_upper {b d : ℕ} (hb : 0 < b) (m c r r' : Fin d → ℕ)
    (hrr' : ∀ j, r j ≠ r' j) (y : Fin d → ℝ) (j : Fin d) :
    (bAdicBetweenBox hb m c r r' hrr' y).upper j =
      max (bAdicShiftPoint b m c r y j) (bAdicShiftPoint b m c r' y j) := rfl

/-- Injectivity of `c ↦ bAdicBetweenBox hb m c r r' hrr' y`. -/
lemma bAdicBetweenBox_inj {b d : ℕ} (hb : 0 < b) (m r r' : Fin d → ℕ)
    (hrr' : ∀ j, r j ≠ r' j) (y : Fin d → ℝ) :
    Function.Injective (fun c ↦ bAdicBetweenBox hb m c r r' hrr' y) := by
  intro c₁ c₂ h
  ext j
  have hlow := congrFun (congrArg BoxIntegral.Box.lower h) j
  simp only [bAdicBetweenBox_lower, bAdicShiftPoint_def] at hlow
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hbp : (b : ℝ) ^ (m j) ≠ 0 := by positivity
  have hbp_nn : (0 : ℝ) ≤ (b : ℝ) ^ (m j) := by positivity
  have hmul :
      min (((c₁ j : ℝ) * b + r j) + y j) (((c₁ j : ℝ) * b + r' j) + y j) =
        min (((c₂ j : ℝ) * b + r j) + y j) (((c₂ j : ℝ) * b + r' j) + y j) := by
    rcases le_total (r j : ℝ) (r' j : ℝ) with hrr | hrr
    · have h1 : ((c₁ j : ℝ) * b + r j + y j) / (b : ℝ) ^ (m j) ≤
          ((c₁ j : ℝ) * b + r' j + y j) / (b : ℝ) ^ (m j) :=
        div_le_div_of_nonneg_right (by linarith) hbp_nn
      have h2 : ((c₂ j : ℝ) * b + r j + y j) / (b : ℝ) ^ (m j) ≤
          ((c₂ j : ℝ) * b + r' j + y j) / (b : ℝ) ^ (m j) :=
        div_le_div_of_nonneg_right (by linarith) hbp_nn
      rw [min_eq_left h1, min_eq_left h2] at hlow
      have hnum := (div_left_inj₀ hbp).1 hlow
      rw [min_eq_left (by linarith), min_eq_left (by linarith)]
      exact hnum
    · have h1 : ((c₁ j : ℝ) * b + r' j + y j) / (b : ℝ) ^ (m j) ≤
          ((c₁ j : ℝ) * b + r j + y j) / (b : ℝ) ^ (m j) :=
        div_le_div_of_nonneg_right (by linarith) hbp_nn
      have h2 : ((c₂ j : ℝ) * b + r' j + y j) / (b : ℝ) ^ (m j) ≤
          ((c₂ j : ℝ) * b + r j + y j) / (b : ℝ) ^ (m j) :=
        div_le_div_of_nonneg_right (by linarith) hbp_nn
      rw [min_eq_right h1, min_eq_right h2] at hlow
      have hnum := (div_left_inj₀ hbp).1 hlow
      rw [min_eq_right (by linarith), min_eq_right (by linarith)]
      exact hnum
  rcases le_total (r j : ℝ) (r' j : ℝ) with hrr | hrr
  · rw [min_eq_left (by linarith), min_eq_left (by linarith)] at hmul
    exact Nat.cast_injective (by nlinarith : (c₁ j : ℝ) = (c₂ j : ℝ))
  · rw [min_eq_right (by linarith), min_eq_right (by linarith)] at hmul
    exact Nat.cast_injective (by nlinarith : (c₁ j : ℝ) = (c₂ j : ℝ))

private lemma bAdicShiftPoint_mem_coarse {b d : ℕ} (hb : 0 < b) {m c r : Fin d → ℕ}
    (hm : ∀ j, 0 < m j) (hr : ∀ j, r j < b) {y : Fin d → ℝ} (hy : y ∈ unitCube d) (j : Fin d) :
    (c j : ℝ) / (b : ℝ) ^ (m j - 1) ≤ bAdicShiftPoint b m c r y j ∧
      bAdicShiftPoint b m c r y j ≤ ((c j + 1 : ℕ) : ℝ) / (b : ℝ) ^ (m j - 1) := by
  have hyj : 0 ≤ y j ∧ y j ≤ 1 := by
    simpa [unitCube_def, Set.mem_pi] using hy j (Set.mem_univ j)
  have hbpos : (0 : ℝ) < b := by exact_mod_cast hb
  have hpow : (b : ℝ) ^ (m j) = (b : ℝ) ^ (m j - 1) * b := by
    rw [← pow_succ, Nat.sub_add_cancel (hm j)]
  have hbm : (0 : ℝ) < (b : ℝ) ^ (m j) := by positivity
  have hbm1 : (0 : ℝ) ≤ (b : ℝ) ^ (m j - 1) := by positivity
  have hr1 : (r j : ℝ) + y j ≤ b := by
    have : (r j + 1 : ℕ) ≤ b := hr j
    have : (r j : ℝ) + 1 ≤ b := by exact_mod_cast this
    linarith [hyj.2]
  have hnonneg : 0 ≤ (r j : ℝ) + y j := add_nonneg (Nat.cast_nonneg _) hyj.1
  rw [bAdicShiftPoint_def]
  constructor
  · rw [div_le_div_iff₀ (by positivity) hbm, hpow]
    nlinarith [mul_nonneg hbm1 hnonneg]
  · rw [div_le_div_iff₀ hbm (by positivity), hpow]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hr1 hbm1]

/-- Every `bAdicBetweenBox` inside a coarse cell `c j < b ^ (m j - 1)` lies in `unitBox d`. -/
theorem bAdicBetweenBox_le_unitBox {b d : ℕ} (hb : 0 < b) {m c r r' : Fin d → ℕ}
    (hm : ∀ j, 0 < m j) (hc : ∀ j, c j < b ^ (m j - 1)) (hr : ∀ j, r j < b)
    (hr' : ∀ j, r' j < b) (hrr' : ∀ j, r j ≠ r' j) {y : Fin d → ℝ} (hy : y ∈ unitCube d) :
    bAdicBetweenBox hb m c r r' hrr' y ≤ unitBox d := by
  rw [BoxIntegral.Box.le_iff_Icc, boxIcc_unitBox, unitCube_def]
  intro x hx j _
  have hlo1 := (bAdicShiftPoint_mem_coarse (c := c) hb hm hr hy j).1
  have hlo2 := (bAdicShiftPoint_mem_coarse (c := c) hb hm hr' hy j).1
  have hhi1 := (bAdicShiftPoint_mem_coarse (c := c) hb hm hr hy j).2
  have hhi2 := (bAdicShiftPoint_mem_coarse (c := c) hb hm hr' hy j).2
  have hcx1 : (bAdicBetweenBox hb m c r r' hrr' y).lower j ≤ x j := hx.1 j
  have hcx2 : x j ≤ (bAdicBetweenBox hb m c r r' hrr' y).upper j := hx.2 j
  simp only [bAdicBetweenBox_lower, bAdicBetweenBox_upper] at hcx1 hcx2
  have h0 : 0 ≤ (c j : ℝ) / (b : ℝ) ^ (m j - 1) := by positivity
  have h1 : ((c j + 1 : ℕ) : ℝ) / (b : ℝ) ^ (m j - 1) ≤ 1 := by
    have hbp : (0 : ℝ) < (b : ℝ) ^ (m j - 1) := by exact_mod_cast pow_pos hb _
    rw [div_le_one hbp]
    exact_mod_cast hc j
  exact ⟨h0.trans ((le_min hlo1 hlo2).trans hcx1), hcx2.trans ((max_le hhi1 hhi2).trans h1)⟩

/-- Boxes `bAdicBetweenBox` corresponding to distinct coarse cells `c₁ ≠ c₂` are disjoint. -/
theorem bAdicBetweenBox_disjoint {b d : ℕ} (hb : 0 < b) {m c₁ c₂ r r' : Fin d → ℕ}
    (hm : ∀ j, 0 < m j) (hr : ∀ j, r j < b) (hr' : ∀ j, r' j < b) (hrr' : ∀ j, r j ≠ r' j)
    {y : Fin d → ℝ} (hy : y ∈ unitCube d) (hcc' : c₁ ≠ c₂) :
    Disjoint (bAdicBetweenBox hb m c₁ r r' hrr' y : Set (Fin d → ℝ))
      (bAdicBetweenBox hb m c₂ r r' hrr' y : Set (Fin d → ℝ)) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have hex : ∃ j : Fin d, c₁ j ≠ c₂ j := by
    by_contra hall; push Not at hall; exact hcc' (funext hall)
  rcases hex with ⟨j, hj⟩
  have h1 := hx₁ j; have h2 := hx₂ j
  simp only [bAdicBetweenBox_lower, bAdicBetweenBox_upper] at h1 h2
  rcases lt_or_gt_of_ne hj with hlt | hlt
  · have hhi₁ : max (bAdicShiftPoint b m c₁ r y j) (bAdicShiftPoint b m c₁ r' y j) ≤
        ((c₁ j + 1 : ℕ) : ℝ) / (b : ℝ) ^ (m j - 1) :=
      max_le (bAdicShiftPoint_mem_coarse (c := c₁) hb hm hr hy j).2
        (bAdicShiftPoint_mem_coarse (c := c₁) hb hm hr' hy j).2
    have hlo₂ : (c₂ j : ℝ) / (b : ℝ) ^ (m j - 1) ≤
        min (bAdicShiftPoint b m c₂ r y j) (bAdicShiftPoint b m c₂ r' y j) :=
      le_min (bAdicShiftPoint_mem_coarse (c := c₂) hb hm hr hy j).1
        (bAdicShiftPoint_mem_coarse (c := c₂) hb hm hr' hy j).1
    have hbp : (0 : ℝ) < (b : ℝ) ^ (m j - 1) := by exact_mod_cast pow_pos hb _
    have hle : ((c₁ j + 1 : ℕ) : ℝ) / (b : ℝ) ^ (m j - 1) ≤
        (c₂ j : ℝ) / (b : ℝ) ^ (m j - 1) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hlt) hbp.le
    linarith [h1.2, hhi₁, hle, hlo₂, h2.1]
  · have hhi₂ : max (bAdicShiftPoint b m c₂ r y j) (bAdicShiftPoint b m c₂ r' y j) ≤
        ((c₂ j + 1 : ℕ) : ℝ) / (b : ℝ) ^ (m j - 1) :=
      max_le (bAdicShiftPoint_mem_coarse (c := c₂) hb hm hr hy j).2
        (bAdicShiftPoint_mem_coarse (c := c₂) hb hm hr' hy j).2
    have hlo₁ : (c₁ j : ℝ) / (b : ℝ) ^ (m j - 1) ≤
        min (bAdicShiftPoint b m c₁ r y j) (bAdicShiftPoint b m c₁ r' y j) :=
      le_min (bAdicShiftPoint_mem_coarse (c := c₁) hb hm hr hy j).1
        (bAdicShiftPoint_mem_coarse (c := c₁) hb hm hr' hy j).1
    have hbp : (0 : ℝ) < (b : ℝ) ^ (m j - 1) := by exact_mod_cast pow_pos hb _
    have hle : ((c₂ j + 1 : ℕ) : ℝ) / (b : ℝ) ^ (m j - 1) ≤
        (c₁ j : ℝ) / (b : ℝ) ^ (m j - 1) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hlt) hbp.le
    linarith [h2.2, hhi₂, hle, hlo₁, h1.1]

/-- Lower bound on the Lebesgue volume of `bAdicBetweenBox`: `((b : ℝ) ^ (∑ j, m j))⁻¹ ≤ μ(J)`. -/
theorem volume_real_bAdicBetweenBox_ge {b d : ℕ} (hb : 0 < b) (m c r r' : Fin d → ℕ)
    (hrr' : ∀ j, r j ≠ r' j) (y : Fin d → ℝ) :
    ((b : ℝ) ^ (∑ j : Fin d, m j))⁻¹ ≤
      volume.real (BoxIntegral.Box.Icc (bAdicBetweenBox hb m c r r' hrr' y)) := by
  let J := bAdicBetweenBox hb m c r r' hrr' y
  rw [← closedBoxPi_eq_boxIcc,
    volume_real_closedBoxPi (fun j ↦ (J.lower_lt_upper j).le),
    ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_inv_distrib]
  refine Finset.prod_le_prod₀ (fun j _ ↦ by positivity) fun j _ ↦ ?_
  have hbp : (0 : ℝ) < (b : ℝ) ^ (m j) := by exact_mod_cast pow_pos hb _
  have hgap : (1 : ℝ) ≤ |(r j : ℝ) - (r' j : ℝ)| := by
    rcases lt_or_gt_of_ne (hrr' j) with h | h
    · rw [abs_of_neg (sub_neg.2 (by exact_mod_cast h)), neg_sub]
      have : (r j : ℝ) + 1 ≤ r' j := by exact_mod_cast h
      linarith
    · rw [abs_of_pos (sub_pos.2 (by exact_mod_cast h))]
      have : (r' j : ℝ) + 1 ≤ r j := by exact_mod_cast h
      linarith
  have hlen : J.upper j - J.lower j = |(r j : ℝ) - (r' j : ℝ)| / (b : ℝ) ^ (m j) := by
    change max (bAdicShiftPoint b m c r y j) (bAdicShiftPoint b m c r' y j) -
        min (bAdicShiftPoint b m c r y j) (bAdicShiftPoint b m c r' y j) = _
    rw [max_sub_min_eq_abs, bAdicShiftPoint_def, bAdicShiftPoint_def, ← sub_div, abs_div,
      abs_of_pos hbp, abs_sub_comm]
    congr 2; ring
  rw [hlen, inv_eq_one_div]
  exact div_le_div_of_nonneg_right hgap hbp.le

/-- Upper bound on the Lebesgue volume of `bAdicBetweenBox`:
`μ(J) ≤ ((b : ℝ) - 1) ^ d / (b : ℝ) ^ (∑ j, m j)`. -/
theorem volume_real_bAdicBetweenBox_le {b d : ℕ} (hb : 0 < b) (m c r r' : Fin d → ℕ)
    (hr : ∀ j, r j < b) (hr' : ∀ j, r' j < b) (hrr' : ∀ j, r j ≠ r' j) (y : Fin d → ℝ) :
    volume.real (BoxIntegral.Box.Icc (bAdicBetweenBox hb m c r r' hrr' y)) ≤
      ((b : ℝ) - 1) ^ d / (b : ℝ) ^ (∑ j : Fin d, m j) := by
  let J := bAdicBetweenBox hb m c r r' hrr' y
  have hprod_num : ((b : ℝ) - 1) ^ d = ∏ _ : Fin d, ((b : ℝ) - 1) := by simp
  rw [← closedBoxPi_eq_boxIcc,
    volume_real_closedBoxPi (fun j ↦ (J.lower_lt_upper j).le),
    hprod_num, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_div_distrib]
  refine Finset.prod_le_prod₀ (fun j _ ↦ sub_nonneg.2 (J.lower_lt_upper j).le) fun j _ ↦ ?_
  have hbp : (0 : ℝ) < (b : ℝ) ^ (m j) := by exact_mod_cast pow_pos hb _
  have hlen : J.upper j - J.lower j = |(r j : ℝ) - (r' j : ℝ)| / (b : ℝ) ^ (m j) := by
    change max (bAdicShiftPoint b m c r y j) (bAdicShiftPoint b m c r' y j) -
        min (bAdicShiftPoint b m c r y j) (bAdicShiftPoint b m c r' y j) = _
    rw [max_sub_min_eq_abs, bAdicShiftPoint_def, bAdicShiftPoint_def, ← sub_div, abs_div,
      abs_of_pos hbp, abs_sub_comm]
    congr 2; ring
  have hr1 : (r j : ℝ) ≤ (b : ℝ) - 1 := by
    have : (r j + 1 : ℕ) ≤ b := hr j
    linarith [show (r j : ℝ) + 1 ≤ b from by exact_mod_cast this]
  have hr'1 : (r' j : ℝ) ≤ (b : ℝ) - 1 := by
    have : (r' j + 1 : ℕ) ≤ b := hr' j
    linarith [show (r' j : ℝ) + 1 ≤ b from by exact_mod_cast this]
  have hgap : |(r j : ℝ) - (r' j : ℝ)| ≤ (b : ℝ) - 1 := by
    rw [abs_le]
    constructor <;> linarith [show (0 : ℝ) ≤ r j from Nat.cast_nonneg _,
      show (0 : ℝ) ≤ r' j from Nat.cast_nonneg _]
  rw [hlen]
  exact div_le_div_of_nonneg_right hgap hbp.le

/-- Equivalence between `|alternatingSum|` on shifted `b`-adic endpoints and on the ordered
box `bAdicBetweenBox`. -/
theorem abs_alternatingSum_bAdicShift_eq {b d : ℕ} (hb : 0 < b) (f : (Fin d → ℝ) → ℝ)
    (m c r r' : Fin d → ℕ) (hrr' : ∀ j, r j ≠ r' j) (y : Fin d → ℝ) :
    |alternatingSum f (bAdicShiftPoint b m c r y) (bAdicShiftPoint b m c r' y)| =
      |(bAdicBetweenBox hb m c r r' hrr' y).alternatingSum f| := by
  rw [BoxIntegral.Box.alternatingSum_def]
  exact abs_alternatingSum_eq_min_max f _ _

/-- Prepartition of `unitBox d` formed by `bAdicBetweenBox` over all coarse cells
`c ∈ Fintype.piFinset (fun j ↦ Finset.range (b ^ (m j - 1)))`. -/
noncomputable def bAdicBetweenPrepartition {b d : ℕ} (hb : 0 < b) {m r r' : Fin d → ℕ}
    (hm : ∀ j, 0 < m j) (hr : ∀ j, r j < b) (hr' : ∀ j, r' j < b) (hrr' : ∀ j, r j ≠ r' j)
    {y : Fin d → ℝ} (hy : y ∈ unitCube d) : BoxIntegral.Prepartition (unitBox d) where
  boxes := (Fintype.piFinset fun j : Fin d ↦ Finset.range (b ^ (m j - 1))).map
    ⟨fun c ↦ bAdicBetweenBox hb m c r r' hrr' y, bAdicBetweenBox_inj hb m r r' hrr' y⟩
  le_of_mem' J hJ := by
    rcases Finset.mem_map.1 hJ with ⟨c, hc, rfl⟩
    exact bAdicBetweenBox_le_unitBox hb hm
      (fun j ↦ Finset.mem_range.1 ((Fintype.mem_piFinset.1 hc) j)) hr hr' hrr' hy
  pairwiseDisjoint J₁ hJ₁ J₂ hJ₂ hne := by
    rcases Finset.mem_map.1 (Finset.mem_coe.1 hJ₁) with ⟨c₁, _, rfl⟩
    rcases Finset.mem_map.1 (Finset.mem_coe.1 hJ₂) with ⟨c₂, _, rfl⟩
    have hne_c : c₁ ≠ c₂ := fun h ↦ hne (congrArg (fun c ↦ bAdicBetweenBox hb m c r r' hrr' y) h)
    exact bAdicBetweenBox_disjoint hb hm hr hr' hrr' hy hne_c

lemma bAdicBetweenPrepartition_boxes {b d : ℕ} (hb : 0 < b) {m r r' : Fin d → ℕ}
    (hm : ∀ j, 0 < m j) (hr : ∀ j, r j < b) (hr' : ∀ j, r' j < b) (hrr' : ∀ j, r j ≠ r' j)
    {y : Fin d → ℝ} (hy : y ∈ unitCube d) :
    (bAdicBetweenPrepartition hb hm hr hr' hrr' hy).boxes =
      (Fintype.piFinset fun j : Fin d ↦ Finset.range (b ^ (m j - 1))).map
        ⟨fun c ↦ bAdicBetweenBox hb m c r r' hrr' y, bAdicBetweenBox_inj hb m r r' hrr' y⟩ := rfl

/-! ### Coordinate splitting and unit-cube marginals -/

/-- Equivalence splitting `Fin s` into the coordinates in `u` and those in `uᶜ`, preserving the
natural coordinate order inside each block. -/
def coordSplitEquiv {s : ℕ} (u : Finset (Fin s)) : Fin u.card ⊕ Fin uᶜ.card ≃ Fin s where
  toFun := Sum.elim (fun i ↦ (u.orderIsoOfFin rfl i).1) (fun j ↦ (uᶜ.orderIsoOfFin rfl j).1)
  invFun k :=
    if hk : k ∈ u then Sum.inl ((u.orderIsoOfFin rfl).symm ⟨k, hk⟩)
    else Sum.inr ((uᶜ.orderIsoOfFin rfl).symm ⟨k, Finset.mem_compl.2 hk⟩)
  left_inv x := by
    cases x with
    | inl i =>
      dsimp only [Sum.elim]
      split_ifs with h
      · exact congrArg Sum.inl ((u.orderIsoOfFin rfl).symm_apply_apply i)
      · exact absurd (u.orderIsoOfFin rfl i).2 h
    | inr j =>
      dsimp only [Sum.elim]
      split_ifs with h
      · exact absurd h (Finset.mem_compl.1 (uᶜ.orderIsoOfFin rfl j).2)
      · exact congrArg Sum.inr ((uᶜ.orderIsoOfFin rfl).symm_apply_apply j)
  right_inv k := by
    dsimp only
    split_ifs with hk
    · exact congrArg Subtype.val ((u.orderIsoOfFin rfl).apply_symm_apply ⟨k, hk⟩)
    · exact congrArg Subtype.val
        ((uᶜ.orderIsoOfFin rfl).apply_symm_apply ⟨k, Finset.mem_compl.2 hk⟩)

@[simp, grind =]
lemma coordSplitEquiv_inl {s : ℕ} (u : Finset (Fin s)) (i : Fin u.card) :
    coordSplitEquiv u (Sum.inl i) = (u.orderIsoOfFin rfl i).1 := rfl

@[simp, grind =]
lemma coordSplitEquiv_inr {s : ℕ} (u : Finset (Fin s)) (j : Fin uᶜ.card) :
    coordSplitEquiv u (Sum.inr j) = (uᶜ.orderIsoOfFin rfl j).1 := rfl

lemma coordSplitEquiv_inl_mem {s : ℕ} (u : Finset (Fin s)) (i : Fin u.card) :
    coordSplitEquiv u (Sum.inl i) ∈ u :=
  (u.orderIsoOfFin rfl i).2

lemma coordSplitEquiv_inr_notMem {s : ℕ} (u : Finset (Fin s)) (j : Fin uᶜ.card) :
    coordSplitEquiv u (Sum.inr j) ∉ u :=
  Finset.mem_compl.1 (uᶜ.orderIsoOfFin rfl j).2

lemma mem_iff_exists_coordSplitEquiv_inl {s : ℕ} (u : Finset (Fin s)) {k : Fin s} :
    k ∈ u ↔ ∃ i : Fin u.card, coordSplitEquiv u (Sum.inl i) = k :=
  ⟨fun hk ↦ ⟨(u.orderIsoOfFin rfl).symm ⟨k, hk⟩,
      congrArg Subtype.val ((u.orderIsoOfFin rfl).apply_symm_apply ⟨k, hk⟩)⟩,
   fun ⟨i, hi⟩ ↦ hi ▸ coordSplitEquiv_inl_mem u i⟩

/-- Merge coordinate vectors `y : Fin u.card → ℝ` and `z : Fin uᶜ.card → ℝ` into `Fin s → ℝ`. -/
def mergeCoords {s : ℕ} (u : Finset (Fin s)) (y : Fin u.card → ℝ) (z : Fin uᶜ.card → ℝ) :
    Fin s → ℝ :=
  fun k ↦ Sum.elim y z ((coordSplitEquiv u).symm k)

lemma mergeCoords_def {s : ℕ} (u : Finset (Fin s)) (y : Fin u.card → ℝ)
    (z : Fin uᶜ.card → ℝ) (k : Fin s) :
    mergeCoords u y z k = Sum.elim y z ((coordSplitEquiv u).symm k) := rfl

lemma mergeCoords_inl {s : ℕ} (u : Finset (Fin s)) (y : Fin u.card → ℝ)
    (z : Fin uᶜ.card → ℝ) (i : Fin u.card) :
    mergeCoords u y z (coordSplitEquiv u (Sum.inl i)) = y i := by
  rw [mergeCoords_def, Equiv.symm_apply_apply, Sum.elim_inl]

lemma mergeCoords_inr {s : ℕ} (u : Finset (Fin s)) (y : Fin u.card → ℝ)
    (z : Fin uᶜ.card → ℝ) (j : Fin uᶜ.card) :
    mergeCoords u y z (coordSplitEquiv u (Sum.inr j)) = z j := by
  rw [mergeCoords_def, Equiv.symm_apply_apply, Sum.elim_inr]

/-- Measurable equivalence splitting `(Fin u.card → ℝ) × (Fin uᶜ.card → ℝ) ≃ᵐ (Fin s → ℝ)`. -/
def mergeCoordsEquiv {s : ℕ} (u : Finset (Fin s)) :
    (Fin u.card → ℝ) × (Fin uᶜ.card → ℝ) ≃ᵐ (Fin s → ℝ) :=
  ((MeasurableEquiv.sumPiEquivProdPi (fun _ ↦ ℝ)).symm).trans
    (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (coordSplitEquiv u))

@[simp, grind =]
lemma mergeCoordsEquiv_apply {s : ℕ} (u : Finset (Fin s))
    (p : (Fin u.card → ℝ) × (Fin uᶜ.card → ℝ)) :
    mergeCoordsEquiv u p = mergeCoords u p.1 p.2 := by
  ext k
  obtain ⟨x, rfl⟩ := (coordSplitEquiv u).surjective k
  change Equiv.piCongrLeft (fun _ ↦ ℝ) (coordSplitEquiv u)
      ((Equiv.sumPiEquivProdPi (fun _ ↦ ℝ)).symm p) (coordSplitEquiv u x) = _
  cases x with
  | inl i =>
    change Equiv.piCongrLeft (fun _ ↦ ℝ) (coordSplitEquiv u)
        ((Equiv.sumPiEquivProdPi (fun _ ↦ ℝ)).symm (p.1, p.2))
        (coordSplitEquiv u (Sum.inl i)) = _
    rw [Equiv.piCongrLeft_sumInl, mergeCoords_inl]
  | inr j =>
    change Equiv.piCongrLeft (fun _ ↦ ℝ) (coordSplitEquiv u)
        ((Equiv.sumPiEquivProdPi (fun _ ↦ ℝ)).symm (p.1, p.2))
        (coordSplitEquiv u (Sum.inr j)) = _
    rw [Equiv.piCongrLeft_sumInr, mergeCoords_inr]

@[simp, grind =]
lemma mergeCoordsEquiv_symm_fst {s : ℕ} (u : Finset (Fin s)) (x : Fin s → ℝ) (i : Fin u.card) :
    ((mergeCoordsEquiv u).symm x).1 i = x (coordSplitEquiv u (Sum.inl i)) := by
  have hx := congrFun ((mergeCoordsEquiv u).apply_symm_apply x) (coordSplitEquiv u (Sum.inl i))
  rw [mergeCoordsEquiv_apply, mergeCoords_inl] at hx
  exact hx.symm

@[simp, grind =]
lemma mergeCoordsEquiv_symm_snd {s : ℕ} (u : Finset (Fin s)) (x : Fin s → ℝ) (j : Fin uᶜ.card) :
    ((mergeCoordsEquiv u).symm x).2 j = x (coordSplitEquiv u (Sum.inr j)) := by
  have hx := congrFun ((mergeCoordsEquiv u).apply_symm_apply x) (coordSplitEquiv u (Sum.inr j))
  rw [mergeCoordsEquiv_apply, mergeCoords_inr] at hx
  exact hx.symm

lemma mergeCoords_mem_unitCube_iff {s : ℕ} (u : Finset (Fin s)) {y : Fin u.card → ℝ}
    {z : Fin uᶜ.card → ℝ} :
    mergeCoords u y z ∈ unitCube s ↔ y ∈ unitCube u.card ∧ z ∈ unitCube uᶜ.card := by
  simp only [unitCube_def, Set.mem_pi, Set.mem_univ, true_implies]
  constructor
  · intro h
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · simpa only [mergeCoords_inl] using h (coordSplitEquiv u (Sum.inl i))
    · simpa only [mergeCoords_inr] using h (coordSplitEquiv u (Sum.inr j))
  · rintro ⟨hy, hz⟩ k
    rw [mergeCoords_def]
    cases (coordSplitEquiv u).symm k with
    | inl i => exact hy i
    | inr j => exact hz j

lemma mergeCoordsEquiv_preimage_unitCube {s : ℕ} (u : Finset (Fin s)) :
    (mergeCoordsEquiv u) ⁻¹' (unitCube s) = unitCube u.card ×ˢ unitCube uᶜ.card := by
  ext ⟨y, z⟩
  simp [mergeCoords_mem_unitCube_iff]

/-- `mergeCoordsEquiv u` preserves Lebesgue measure on Euclidean product space. -/
theorem measurePreserving_mergeCoordsEquiv {s : ℕ} (u : Finset (Fin s)) :
    MeasurePreserving (mergeCoordsEquiv u) volume volume :=
  (volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) (coordSplitEquiv u)).comp
    (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ ↦ ℝ))

/-- `mergeCoordsEquiv u` preserves the Lebesgue measure restricted to `[0, 1]^s`. -/
theorem measurePreserving_mergeCoordsEquiv_unitCube {s : ℕ} (u : Finset (Fin s)) :
    MeasurePreserving (mergeCoordsEquiv u)
      (((volume : Measure (Fin u.card → ℝ)).restrict (unitCube u.card)).prod
        ((volume : Measure (Fin uᶜ.card → ℝ)).restrict (unitCube uᶜ.card)))
      ((volume : Measure (Fin s → ℝ)).restrict (unitCube s)) := by
  have hmp := measurePreserving_mergeCoordsEquiv u
  have hs : MeasurableSet (unitCube s) := by
    rw [unitCube_def]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  refine ⟨(mergeCoordsEquiv u).measurable, Measure.ext fun A hA ↦ ?_⟩
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod, ← mergeCoordsEquiv_preimage_unitCube u,
    Measure.map_apply (mergeCoordsEquiv u).measurable hA,
    Measure.restrict_apply ((mergeCoordsEquiv u).measurable hA),
    Measure.restrict_apply hA, ← Set.preimage_inter]
  exact hmp.measure_preimage (hA.inter hs).nullMeasurableSet

/-- On a frequency `k` supported inside `u`, `walshMulti b k (mergeCoords u y z)` factors purely
through `y : Fin u.card → ℝ`. -/
lemma walshMulti_mergeCoords_of_subset {b s : ℕ} {u : Finset (Fin s)} {k : Fin s → ℕ}
    (hk : ∀ j ∉ u, k j = 0) (y : Fin u.card → ℝ) (z : Fin uᶜ.card → ℝ) :
    walshMulti b k (mergeCoords u y z) =
      walshMulti b (fun i ↦ k (coordSplitEquiv u (Sum.inl i))) y := by
  rw [walshMulti_def, walshMulti_def]
  have hprod :
      ∏ j : Fin s, walsh b (k j) (mergeCoords u y z j) =
        ∏ x : Fin u.card ⊕ Fin uᶜ.card,
          walsh b (k (coordSplitEquiv u x)) (mergeCoords u y z (coordSplitEquiv u x)) :=
    (Fintype.prod_equiv (coordSplitEquiv u) _ _ fun _ ↦ rfl).symm
  rw [hprod, Fintype.prod_sum_type]
  have hright :
      ∏ j : Fin uᶜ.card,
        walsh b (k (coordSplitEquiv u (Sum.inr j)))
          (mergeCoords u y z (coordSplitEquiv u (Sum.inr j))) = 1 :=
    Finset.prod_eq_one fun j _ ↦ by
      rw [hk _ (coordSplitEquiv_inr_notMem u j), walsh_zero]
  simp only [mergeCoords_inl, hright, mul_one]

/-! ### Unit-cube marginals, Walsh shells, weak derivatives, and `L^p` bounds -/

/-- Coordinate-subset marginal `y ↦ ∫_{z ∈ [0, 1]^{|uᶜ|}} f(mergeCoords u y z) dz` of `f` on
`[0, 1]^s`. -/
noncomputable def unitCubeMarginal {s : ℕ} (u : Finset (Fin s)) (f : (Fin s → ℝ) → ℝ)
    (y : Fin u.card → ℝ) : ℝ :=
  ∫ z in unitCube uᶜ.card, f (mergeCoords u y z)

lemma unitCubeMarginal_def {s : ℕ} (u : Finset (Fin s)) (f : (Fin s → ℝ) → ℝ)
    (y : Fin u.card → ℝ) :
    unitCubeMarginal u f y = ∫ z in unitCube uᶜ.card, f (mergeCoords u y z) := rfl

lemma unitCubeMarginal_univ_eq {s : ℕ} (f : (Fin s → ℝ) → ℝ)
    (y : Fin (Finset.univ : Finset (Fin s)).card → ℝ) :
    unitCubeMarginal (Finset.univ : Finset (Fin s)) f y = f (mergeCoords Finset.univ y 0) := by
  have he : IsEmpty (Fin (Finset.univ : Finset (Fin s))ᶜ.card) := by
    rw [Finset.compl_univ, Finset.card_empty]; infer_instance
  have hsub : ∀ z : Fin (Finset.univ : Finset (Fin s))ᶜ.card → ℝ, z = 0 := fun z ↦
    funext fun j ↦ he.elim j
  have hvol : (volume : Measure (Fin (Finset.univ : Finset (Fin s))ᶜ.card → ℝ))
      (unitCube (Finset.univ : Finset (Fin s))ᶜ.card) = 1 := by
    rw [unitCube_def, volume_pi_pi]; simp
  rw [unitCubeMarginal_def]
  simp_rw [funext fun z ↦ congrArg (fun w ↦ f (mergeCoords Finset.univ y w)) (hsub z)]
  rw [setIntegral_const, smul_eq_mul, measureReal_def, hvol, ENNReal.toReal_one, one_mul]

private lemma continuous_mergeCoords {s : ℕ} (u : Finset (Fin s)) :
    Continuous (fun p : (Fin u.card → ℝ) × (Fin uᶜ.card → ℝ) ↦ mergeCoords u p.1 p.2) :=
  continuous_pi fun k ↦ by
    dsimp only [mergeCoords]
    cases (coordSplitEquiv u).symm k with
    | inl i => exact (continuous_apply i).comp continuous_fst
    | inr j => exact (continuous_apply j).comp continuous_snd

/-- Marginalization preserves continuity on `[0, 1]`. -/
theorem continuousOn_unitCubeMarginal {s : ℕ} (u : Finset (Fin s)) {f : (Fin s → ℝ) → ℝ}
    (hf : ContinuousOn f (unitCube s)) :
    ContinuousOn (unitCubeMarginal u f) (unitCube u.card) := by
  have hc_s : IsCompact (unitCube s) := by
    rw [unitCube_def]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hc_compl : IsCompact (unitCube uᶜ.card) := by
    rw [unitCube_def]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hmeas_compl : MeasurableSet (unitCube uᶜ.card) := hc_compl.measurableSet
  have hvol_compl : (volume : Measure (Fin uᶜ.card → ℝ)) (unitCube uᶜ.card) = 1 := by
    rw [unitCube_def, volume_pi_pi]; simp
  have : IsFiniteMeasure ((volume : Measure (Fin uᶜ.card → ℝ)).restrict (unitCube uᶜ.card)) :=
    ⟨by rw [Measure.restrict_apply_univ, hvol_compl]; simp⟩
  obtain ⟨C, hC⟩ := hc_s.exists_bound_of_continuousOn hf
  have hcont_merge := continuous_mergeCoords u
  intro y₀ hy₀
  refine tendsto_integral_filter_of_norm_le_const ?_ ⟨C, ?_⟩ ?_
  · refine eventually_of_mem self_mem_nhdsWithin fun y hy ↦ ?_
    have hcy : ContinuousOn (fun z ↦ f (mergeCoords u y z)) (unitCube uᶜ.card) :=
      hf.comp (hcont_merge.comp (Continuous.prodMk_right y)).continuousOn
        fun z hz ↦ (mergeCoords_mem_unitCube_iff u).2 ⟨hy, hz⟩
    exact hcy.aestronglyMeasurable hmeas_compl
  · refine eventually_of_mem self_mem_nhdsWithin fun y hy ↦ ?_
    filter_upwards [ae_restrict_mem hmeas_compl] with z hz
    exact hC _ ((mergeCoords_mem_unitCube_iff u).2 ⟨hy, hz⟩)
  · filter_upwards [ae_restrict_mem hmeas_compl] with z hz
    have hcont_y : ContinuousOn (fun y ↦ f (mergeCoords u y z)) (unitCube u.card) :=
      hf.comp (hcont_merge.comp (Continuous.prodMk_left z)).continuousOn
        fun y hy ↦ (mergeCoords_mem_unitCube_iff u).2 ⟨hy, hz⟩
    exact hcont_y y₀ hy₀

/-- Marginalization preserves integrability on the unit cube. -/
theorem integrableOn_unitCubeMarginal {s : ℕ} (u : Finset (Fin s)) {f : (Fin s → ℝ) → ℝ}
    (hf : IntegrableOn f (unitCube s) volume) :
    IntegrableOn (unitCubeMarginal u f) (unitCube u.card) volume := by
  have hmp := measurePreserving_mergeCoordsEquiv_unitCube u
  have hf' : Integrable (fun p : (Fin u.card → ℝ) × (Fin uᶜ.card → ℝ) ↦
      f (mergeCoords u p.1 p.2))
      (((volume : Measure (Fin u.card → ℝ)).restrict (unitCube u.card)).prod
        ((volume : Measure (Fin uᶜ.card → ℝ)).restrict (unitCube uᶜ.card))) := by
    have hcomp := (hmp.integrable_comp_emb (mergeCoordsEquiv u).measurableEmbedding).2 hf
    exact hcomp.congr (Eventually.of_forall fun p ↦ by simp)
  exact hf'.integral_prod_left

/-- Total integral of `unitCubeMarginal u f` over `[0, 1]^{|u|}` equals `∫_{[0, 1]^s} f`. -/
theorem integral_unitCubeMarginal {s : ℕ} (u : Finset (Fin s)) {f : (Fin s → ℝ) → ℝ}
    (hf : IntegrableOn f (unitCube s) volume) :
    ∫ y in unitCube u.card, unitCubeMarginal u f y = ∫ x in unitCube s, f x := by
  have hmp := measurePreserving_mergeCoordsEquiv_unitCube u
  have hf' : Integrable (fun p : (Fin u.card → ℝ) × (Fin uᶜ.card → ℝ) ↦
      f (mergeCoords u p.1 p.2))
      (((volume : Measure (Fin u.card → ℝ)).restrict (unitCube u.card)).prod
        ((volume : Measure (Fin uᶜ.card → ℝ)).restrict (unitCube uᶜ.card))) := by
    have hcomp := (hmp.integrable_comp_emb (mergeCoordsEquiv u).measurableEmbedding).2 hf
    exact hcomp.congr (Eventually.of_forall fun p ↦ by simp)
  have hprod : ∫ y in unitCube u.card, unitCubeMarginal u f y =
      ∫ q : (Fin u.card → ℝ) × (Fin uᶜ.card → ℝ), f (mergeCoords u q.1 q.2) ∂
        (((volume : Measure (Fin u.card → ℝ)).restrict (unitCube u.card)).prod
          ((volume : Measure (Fin uᶜ.card → ℝ)).restrict (unitCube uᶜ.card))) := by
    simpa only [unitCubeMarginal_def] using (integral_prod
      (fun p : (Fin u.card → ℝ) × (Fin uᶜ.card → ℝ) ↦ f (mergeCoords u p.1 p.2)) hf').symm
  rw [hprod]
  simpa [Function.comp_def] using hmp.integral_comp' f

/-- `L^p` norm contraction under marginalization (`1 ≤ p ≤ ∞`):
`eLpNorm (unitCubeMarginal u g) p (volume.restrict (unitCube u.card)) ≤
  eLpNorm g p (volume.restrict (unitCube s))`. -/
theorem eLpNorm_unitCubeMarginal_le {s : ℕ} (u : Finset (Fin s)) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (g : (Fin s → ℝ) → ℝ) :
    eLpNorm (unitCubeMarginal u g) p
        ((volume : Measure (Fin u.card → ℝ)).restrict (unitCube u.card)) ≤
      eLpNorm g p ((volume : Measure (Fin s → ℝ)).restrict (unitCube s)) := by
  let ν := (volume : Measure (Fin s → ℝ)).restrict (unitCube s)
  let ν₁ := (volume : Measure (Fin u.card → ℝ)).restrict (unitCube u.card)
  let ν₂ := (volume : Measure (Fin uᶜ.card → ℝ)).restrict (unitCube uᶜ.card)
  have hprob₂ : IsProbabilityMeasure ν₂ :=
    ⟨by rw [Measure.restrict_apply_univ, unitCube_def, volume_pi_pi]; simp⟩
  have hprob₁ : IsProbabilityMeasure ν₁ :=
    ⟨by rw [Measure.restrict_apply_univ, unitCube_def, volume_pi_pi]; simp⟩
  by_cases hg : AEStronglyMeasurable g ν
  · have hmp := measurePreserving_mergeCoordsEquiv_unitCube u
    have hg_prod : AEStronglyMeasurable (fun q : (Fin u.card → ℝ) × (Fin uᶜ.card → ℝ) ↦
        g (mergeCoords u q.1 q.2)) (ν₁.prod ν₂) := by
      simpa [Function.comp_def] using
        hg.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving
    have hmarg_meas : AEStronglyMeasurable (unitCubeMarginal u g) ν₁ :=
      hg_prod.integral_prod_right'
    by_cases hp_top : p = ∞
    · subst hp_top
      rw [eLpNorm_exponent_top hmarg_meas, eLpNorm_exponent_top hg]
      refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
      have hbd : ∀ᵐ q ∂(ν₁.prod ν₂),
          ‖g (mergeCoords u q.1 q.2)‖ₑ ≤ eLpNormEssSup g ν := by
        simpa [Function.comp_def] using
          hmp.quasiMeasurePreserving.ae (eNorm_ae_le_eLpNormEssSup g ν)
      filter_upwards [Measure.ae_ae_of_ae_prod hbd] with y hy
      calc ‖unitCubeMarginal u g y‖ₑ
          ≤ ∫⁻ z, ‖g (mergeCoords u y z)‖ₑ ∂ν₂ := eNorm_integral_le_lintegral_eNorm _
        _ ≤ ∫⁻ _, eLpNormEssSup g ν ∂ν₂ := lintegral_mono_ae hy
        _ = eLpNormEssSup g ν := by simp [measure_univ]
    · have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
      have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
      have h1le : (1 : ℝ≥0∞) ≤ p := hp
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hmarg_meas,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hg]
      refine ENNReal.rpow_le_rpow ?_ (div_nonneg zero_le_one hp_pos.le)
      have hpt : ∀ᵐ y ∂ν₁,
          ‖unitCubeMarginal u g y‖ₑ ^ p.toReal ≤
            ∫⁻ z, ‖g (mergeCoords u y z)‖ₑ ^ p.toReal ∂ν₂ := by
        filter_upwards [hg_prod.prodMk_left] with y hy
        have hcomp := eLpNorm_le_eLpNorm_of_exponent_le (μ := ν₂)
          (f := fun z ↦ g (mergeCoords u y z)) h1le
        rw [eLpNorm_one_eq_lintegral_eNorm hy, eLpNorm_eq_eLpNorm' hp0 hp_top hy,
          eLpNorm'_eq_lintegral_eNorm] at hcomp
        have hpow := ENNReal.rpow_le_rpow
          ((eNorm_integral_le_lintegral_eNorm _).trans hcomp) hp_pos.le
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one] at hpow
        exact hpow
      calc ∫⁻ y, ‖unitCubeMarginal u g y‖ₑ ^ p.toReal ∂ν₁
          ≤ ∫⁻ y, ∫⁻ z, ‖g (mergeCoords u y z)‖ₑ ^ p.toReal ∂ν₂ ∂ν₁ := lintegral_mono_ae hpt
        _ = ∫⁻ q, ‖g (mergeCoords u q.1 q.2)‖ₑ ^ p.toReal ∂(ν₁.prod ν₂) := by
            rw [lintegral_prod]
            exact hg_prod.eNorm.pow_const _
        _ = ∫⁻ x, ‖g x‖ₑ ^ p.toReal ∂ν := by
            simpa [Function.comp_def] using
              hmp.lintegral_comp' (hg.eNorm.pow_const p.toReal)
  · rw [eLpNorm_of_not_aestronglyMeasurable hg]
    exact le_top

/-- Marginalization preserves `MemLp` on the unit cube for every `1 ≤ p ≤ ∞`. -/
theorem memLp_unitCubeMarginal {s : ℕ} (u : Finset (Fin s)) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {g : (Fin s → ℝ) → ℝ} (hg : MemLp g p ((volume : Measure (Fin s → ℝ)).restrict (unitCube s))) :
    MemLp (unitCubeMarginal u g) p
      ((volume : Measure (Fin u.card → ℝ)).restrict (unitCube u.card)) :=
  (eLpNorm_unitCubeMarginal_le u hp g).trans_lt hg.eLpNorm_lt_top

/-- For a Walsh frequency `k` supported on `u`, `walshCoeffMulti b k f` equals the lower-dimensional
Walsh coefficient of `unitCubeMarginal u f`. -/
theorem walshCoeffMulti_eq_walshCoeffMulti_unitCubeMarginal {b s : ℕ} (u : Finset (Fin s))
    {k : Fin s → ℕ} (hk : ∀ j ∉ u, k j = 0) {f : (Fin s → ℝ) → ℝ}
    (hf : IntegrableOn f (unitCube s) volume) :
    walshCoeffMulti b k f =
      walshCoeffMulti b (fun i ↦ k (coordSplitEquiv u (Sum.inl i))) (unitCubeMarginal u f) := by
  let ν := (volume : Measure (Fin s → ℝ)).restrict (unitCube s)
  let ν₁ := (volume : Measure (Fin u.card → ℝ)).restrict (unitCube u.card)
  let ν₂ := (volume : Measure (Fin uᶜ.card → ℝ)).restrict (unitCube uᶜ.card)
  let kᵤ : Fin u.card → ℕ := fun i ↦ k (coordSplitEquiv u (Sum.inl i))
  have hmp := measurePreserving_mergeCoordsEquiv_unitCube u
  have hint_c : Integrable (fun x : Fin s → ℝ ↦ (f x : ℂ) * star (walshMulti b k x)) ν :=
    Integrable.mono' hf.norm
      ((Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable).mul
        (continuous_star.measurable.comp (measurable_walshMulti b k)).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [norm_mul, Complex.norm_real, norm_star, norm_walshMulti, mul_one, Real.norm_eq_abs])
  have hint_prod : Integrable (fun q : (Fin u.card → ℝ) × (Fin uᶜ.card → ℝ) ↦
      (f (mergeCoords u q.1 q.2) : ℂ) * star (walshMulti b kᵤ q.1)) (ν₁.prod ν₂) := by
    have hcomp := (hmp.integrable_comp_emb (mergeCoordsEquiv u).measurableEmbedding).2 hint_c
    refine hcomp.congr (Eventually.of_forall fun ⟨y, z⟩ ↦ ?_)
    simp only [Function.comp_apply, mergeCoordsEquiv_apply,
      walshMulti_mergeCoords_of_subset hk y z, kᵤ]
  have hf_prod : Integrable (fun q : (Fin u.card → ℝ) × (Fin uᶜ.card → ℝ) ↦
      f (mergeCoords u q.1 q.2)) (ν₁.prod ν₂) := by
    have hcomp := (hmp.integrable_comp_emb (mergeCoordsEquiv u).measurableEmbedding).2 hf
    exact hcomp.congr (Eventually.of_forall fun ⟨y, z⟩ ↦ by simp)
  calc walshCoeffMulti b k f
      = ∫ q : (Fin u.card → ℝ) × (Fin uᶜ.card → ℝ),
          (f (mergeCoords u q.1 q.2) : ℂ) * star (walshMulti b kᵤ q.1) ∂(ν₁.prod ν₂) := by
        rw [walshCoeffMulti_def, ← hmp.integral_comp']
        refine integral_congr_ae (Eventually.of_forall fun ⟨y, z⟩ ↦ ?_)
        simp only [mergeCoordsEquiv_apply, walshMulti_mergeCoords_of_subset hk y z, kᵤ]
    _ = ∫ y in unitCube u.card, ∫ z in unitCube uᶜ.card,
          (f (mergeCoords u y z) : ℂ) * star (walshMulti b kᵤ y) := integral_prod _ hint_prod
    _ = ∫ y in unitCube u.card, ((unitCubeMarginal u f y : ℝ) : ℂ) * star (walshMulti b kᵤ y) := by
        refine setIntegral_congr_ae (by rw [unitCube_def]; exact MeasurableSet.univ_pi fun _ ↦
          measurableSet_Icc) (Eventually.of_forall fun y _ ↦ ?_)
        rw [integral_mul_const, unitCubeMarginal_def, integral_complex_ofReal]
    _ = walshCoeffMulti b kᵤ (unitCubeMarginal u f) := (walshCoeffMulti_def b kᵤ _).symm

/-- Shell energy identity on coordinate subsets: for `ℓ : Fin s → ℕ` supported on
`u := Finset.univ.filter (fun j ↦ ℓ j ≠ 0)`, `walshShellEnergy b ℓ f` equals the full-support
shell energy of `unitCubeMarginal u f`. -/
theorem walshShellEnergy_eq_unitCubeMarginal {b s : ℕ} (hb : 1 < b) (ℓ : Fin s → ℕ)
    {f : (Fin s → ℝ) → ℝ} (hf : IntegrableOn f (unitCube s) volume) :
    let u := Finset.univ.filter fun j : Fin s ↦ ℓ j ≠ 0
    walshShellEnergy b ℓ f =
      walshShellEnergy b (fun i : Fin u.card ↦ ℓ (coordSplitEquiv u (Sum.inl i)))
        (unitCubeMarginal u f) := by
  intro u
  let ℓᵤ : Fin u.card → ℕ := fun i ↦ ℓ (coordSplitEquiv u (Sum.inl i))
  let toSub : (Fin s → ℕ) → (Fin u.card → ℕ) := fun k i ↦ k (coordSplitEquiv u (Sum.inl i))
  let fromSub : (Fin u.card → ℕ) → (Fin s → ℕ) := fun kᵤ j ↦
    Sum.elim kᵤ (fun _ ↦ 0) ((coordSplitEquiv u).symm j)
  rw [walshShellEnergy_def, walshShellEnergy_def]
  refine Finset.sum_nbij' toSub fromSub ?_ ?_ ?_ ?_ ?_
  · intro k hk
    rw [mem_walshShell hb] at hk ⊢
    intro i; exact hk _
  · intro kᵤ hkᵤ
    rw [mem_walshShell hb] at hkᵤ ⊢
    intro j
    rcases hx : (coordSplitEquiv u).symm j with i | j'
    · have hj : coordSplitEquiv u (Sum.inl i) = j := by rw [← hx, Equiv.apply_symm_apply]
      dsimp only [fromSub]; rw [hx, Sum.elim_inl, ← hj]; exact hkᵤ i
    · have hj : coordSplitEquiv u (Sum.inr j') = j := by rw [← hx, Equiv.apply_symm_apply]
      have hnot : j ∉ u := hj ▸ coordSplitEquiv_inr_notMem u j'
      have hℓ0 : ℓ j = 0 := by simpa [u] using hnot
      dsimp only [fromSub]; rw [hx, Sum.elim_inr, hℓ0, digitLen_zero]
  · intro k hk
    rw [mem_walshShell hb] at hk
    ext j
    rcases hx : (coordSplitEquiv u).symm j with i | j'
    · have hj : coordSplitEquiv u (Sum.inl i) = j := by rw [← hx, Equiv.apply_symm_apply]
      dsimp only [fromSub, toSub]
      rw [hx, Sum.elim_inl, hj]
    · have hj : coordSplitEquiv u (Sum.inr j') = j := by rw [← hx, Equiv.apply_symm_apply]
      have hnot : j ∉ u := hj ▸ coordSplitEquiv_inr_notMem u j'
      have hℓ0 : ℓ j = 0 := by simpa [u] using hnot
      have hlen0 : digitLen b (k j) = 0 := (hk j).trans hℓ0
      have hk0 : k j = 0 := by
        by_contra hne
        rw [digitLen_def, ite_eq_right_of_eq_false _ _ (eq_false hne)] at hlen0
        omega
      simp [fromSub, hx, hk0]
  · intro kᵤ _
    ext i
    dsimp only [toSub, fromSub]
    rw [Equiv.symm_apply_apply, Sum.elim_inl]
  · intro k hk
    rw [mem_walshShell hb] at hk
    have hsupp : ∀ j ∉ u, k j = 0 := fun j hj ↦ by
      have hℓ0 : ℓ j = 0 := by simpa [u] using hj
      have hlen0 : digitLen b (k j) = 0 := (hk j).trans hℓ0
      by_contra hne
      rw [digitLen_def, ite_eq_right_of_eq_false _ _ (eq_false hne)] at hlen0
      omega
    rw [walshCoeffMulti_eq_walshCoeffMulti_unitCubeMarginal u hsupp hf]

private noncomputable def projSubsetCLM {s : ℕ} (u : Finset (Fin s)) :
    (Fin s → ℝ) →L[ℝ] (Fin u.card → ℝ) where
  toFun x i := x (coordSplitEquiv u (Sum.inl i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun _ ↦ continuous_apply _

private noncomputable def projComplCLM {s : ℕ} (u : Finset (Fin s)) :
    (Fin s → ℝ) →L[ℝ] (Fin uᶜ.card → ℝ) where
  toFun x j := x (coordSplitEquiv u (Sum.inr j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun _ ↦ continuous_apply _

private lemma mergeCoords_proj {s : ℕ} (u : Finset (Fin s)) (x : Fin s → ℝ) :
    mergeCoords u (projSubsetCLM u x) (projComplCLM u x) = x := by
  ext k
  dsimp only [mergeCoords]
  rcases hk : (coordSplitEquiv u).symm k with i | j
  · have hEq : k = coordSplitEquiv u (Sum.inl i) := by rw [← hk, Equiv.apply_symm_apply]
    rw [Sum.elim_inl, hEq]; rfl
  · have hEq : k = coordSplitEquiv u (Sum.inr j) := by rw [← hk, Equiv.apply_symm_apply]
    rw [Sum.elim_inr, hEq]; rfl

private lemma projSubsetCLM_mergeCoords {s : ℕ} (u : Finset (Fin s)) (y : Fin u.card → ℝ)
    (z : Fin uᶜ.card → ℝ) :
    projSubsetCLM u (mergeCoords u y z) = y := by
  ext i
  exact mergeCoords_inl u y z i

private noncomputable def tensorTestFunction {s : ℕ} (u : Finset (Fin s))
    (ψ : 𝓓(⟨openBoxPi (0 : Fin u.card → ℝ) 1, isOpen_openBoxPi 0 1⟩, ℝ))
    (χ : 𝓓(⟨openBoxPi (0 : Fin uᶜ.card → ℝ) 1, isOpen_openBoxPi 0 1⟩, ℝ)) :
    𝓓(⟨openBoxPi (0 : Fin s → ℝ) 1, isOpen_openBoxPi 0 1⟩, ℝ) where
  toFun x := (ψ : (Fin u.card → ℝ) → ℝ) (projSubsetCLM u x) *
    (χ : (Fin uᶜ.card → ℝ) → ℝ) (projComplCLM u x)
  contDiff' := (ψ.contDiff.comp (projSubsetCLM u).contDiff).mul
    (χ.contDiff.comp (projComplCLM u).contDiff)
  hasCompactSupport' := by
    let K : Set (Fin s → ℝ) := (fun p : (Fin u.card → ℝ) × (Fin uᶜ.card → ℝ) ↦
        mergeCoords u p.1 p.2) '' (tsupport (ψ : (Fin u.card → ℝ) → ℝ) ×ˢ
        tsupport (χ : (Fin uᶜ.card → ℝ) → ℝ))
    have hKc : IsCompact K :=
      (ψ.hasCompactSupport.isCompact.prod χ.hasCompactSupport.isCompact).image
        (continuous_mergeCoords u)
    refine HasCompactSupport.of_support_subset_isCompact hKc fun x hx ↦ ?_
    rw [Function.mem_support] at hx
    exact ⟨(projSubsetCLM u x, projComplCLM u x),
      ⟨subset_tsupport _ (Function.mem_support.2 fun h0 ↦ hx (by simp [h0])),
       subset_tsupport _ (Function.mem_support.2 fun h0 ↦ hx (by simp [h0]))⟩,
      mergeCoords_proj u x⟩
  tsupport_subset' := by
    let K : Set (Fin s → ℝ) := (fun p : (Fin u.card → ℝ) × (Fin uᶜ.card → ℝ) ↦
        mergeCoords u p.1 p.2) '' (tsupport (ψ : (Fin u.card → ℝ) → ℝ) ×ˢ
        tsupport (χ : (Fin uᶜ.card → ℝ) → ℝ))
    have hKclosed : IsClosed K :=
      ((ψ.hasCompactSupport.isCompact.prod χ.hasCompactSupport.isCompact).image
        (continuous_mergeCoords u)).isClosed
    refine (closure_minimal (fun x hx ↦ ?_) hKclosed).trans fun x hx ↦ ?_
    · rw [Function.mem_support] at hx
      exact ⟨(projSubsetCLM u x, projComplCLM u x),
        ⟨subset_tsupport _ (Function.mem_support.2 fun h0 ↦ hx (by simp [h0])),
         subset_tsupport _ (Function.mem_support.2 fun h0 ↦ hx (by simp [h0]))⟩,
        mergeCoords_proj u x⟩
    · rcases hx with ⟨⟨y, z⟩, ⟨hy, hz⟩, rfl⟩
      change mergeCoords u y z ∈ openBoxPi (0 : Fin s → ℝ) 1
      rw [mem_openBoxPi]
      intro k
      dsimp only [mergeCoords]
      cases (coordSplitEquiv u).symm k with
      | inl i => exact mem_openBoxPi.1 (ψ.tsupport_subset hy) i
      | inr j => exact mem_openBoxPi.1 (χ.tsupport_subset hz) j

private lemma mixedPartialTestCLM_tensorTestFunction {s : ℕ} (u : Finset (Fin s))
    (ψ : 𝓓(⟨openBoxPi (0 : Fin u.card → ℝ) 1, isOpen_openBoxPi 0 1⟩, ℝ))
    (χ : 𝓓(⟨openBoxPi (0 : Fin uᶜ.card → ℝ) 1, isOpen_openBoxPi 0 1⟩, ℝ)) :
    let emb : Fin u.card ↪ Fin s :=
      ⟨fun i ↦ coordSplitEquiv u (Sum.inl i),
        fun _ _ h ↦ Sum.inl.inj ((coordSplitEquiv u).injective h)⟩
    ∀ S : Finset (Fin u.card),
      ((mixedPartialTestCLM (S.map emb) (tensorTestFunction u ψ χ) :
          𝓓(⟨openBoxPi (0 : Fin s → ℝ) 1, isOpen_openBoxPi 0 1⟩, ℝ)) :
            (Fin s → ℝ) → ℝ) =
        fun x ↦ ((mixedPartialTestCLM S ψ :
            𝓓(⟨openBoxPi (0 : Fin u.card → ℝ) 1, isOpen_openBoxPi 0 1⟩, ℝ)) :
              (Fin u.card → ℝ) → ℝ) (projSubsetCLM u x) *
          (χ : (Fin uᶜ.card → ℝ) → ℝ) (projComplCLM u x) := by
  intro emb S
  classical
  induction S using Finset.induction_on generalizing ψ with
  | empty => ext x; rfl
  | insert i S hi ih =>
    have hnot : emb i ∉ S.map emb := by simpa using hi
    rw [Finset.map_insert, mixedPartialTestCLM_insert hnot,
      mixedPartialTestCLM_insert hi, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, TestFunction.coe_lineDerivCLM, ih]
    ext x
    let ψS := mixedPartialTestCLM S ψ
    have hpath_y : ∀ t : ℝ,
        projSubsetCLM u (x + t • Pi.single (emb i) (1 : ℝ)) =
          projSubsetCLM u x + t • Pi.single i (1 : ℝ) := fun t ↦ by
      ext i'
      dsimp only [projSubsetCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [Pi.single_apply, Pi.single_apply]
      by_cases hii' : i' = i
      · subst hii'
        have heq : coordSplitEquiv u (Sum.inl i') = emb i' := rfl
        rw [ite_eq_left_iff.2 fun h ↦ absurd heq h, ite_eq_left_iff.2 fun h ↦ absurd rfl h]
      · have hne : coordSplitEquiv u (Sum.inl i') ≠ emb i :=
          fun h ↦ hii' (emb.injective h)
        rw [ite_eq_right_iff.2 fun h ↦ absurd h hne, ite_eq_right_iff.2 fun h ↦ absurd h hii',
          mul_zero]
    have hpath_z : ∀ t : ℝ,
        projComplCLM u (x + t • Pi.single (emb i) (1 : ℝ)) = projComplCLM u x := fun t ↦ by
      ext j
      dsimp only [projComplCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [Pi.single_apply]
      have hne : coordSplitEquiv u (Sum.inr j) ≠ emb i := by
        intro h; exact absurd ((coordSplitEquiv u).injective h) (by simp)
      rw [ite_eq_right_iff.2 fun h ↦ absurd h hne, mul_zero, add_zero]
    have hderiv_ψS :
        HasDerivAt (fun t : ℝ ↦ (ψS : (Fin u.card → ℝ) → ℝ)
            (projSubsetCLM u x + t • Pi.single i (1 : ℝ)))
          (lineDeriv ℝ (ψS : (Fin u.card → ℝ) → ℝ) (projSubsetCLM u x) (Pi.single i (1 : ℝ))) 0 :=
      (ψS.contDiff.differentiable (by simp) (projSubsetCLM u x)).lineDifferentiableAt.hasLineDerivAt
    have hderiv_lhs :
        HasDerivAt (fun t : ℝ ↦
            (ψS : (Fin u.card → ℝ) → ℝ) (projSubsetCLM u (x + t • Pi.single (emb i) (1 : ℝ))) *
              (χ : (Fin uᶜ.card → ℝ) → ℝ) (projComplCLM u (x + t • Pi.single (emb i) (1 : ℝ))))
          (lineDeriv ℝ (ψS : (Fin u.card → ℝ) → ℝ) (projSubsetCLM u x) (Pi.single i (1 : ℝ)) *
            (χ : (Fin uᶜ.card → ℝ) → ℝ) (projComplCLM u x)) 0 := by
      simp_rw [hpath_y, hpath_z]
      exact hderiv_ψS.mul_const _
    have hderiv_orig :
        HasLineDerivAt ℝ
          (fun w : Fin s → ℝ ↦ (ψS : (Fin u.card → ℝ) → ℝ) (projSubsetCLM u w) *
            (χ : (Fin uᶜ.card → ℝ) → ℝ) (projComplCLM u w))
          (lineDeriv ℝ (fun w : Fin s → ℝ ↦ (ψS : (Fin u.card → ℝ) → ℝ) (projSubsetCLM u w) *
              (χ : (Fin uᶜ.card → ℝ) → ℝ) (projComplCLM u w))
            x (Pi.single (emb i) (1 : ℝ)))
          x (Pi.single (emb i) (1 : ℝ)) :=
      (((ψS.contDiff.comp (projSubsetCLM u).contDiff).mul
        (χ.contDiff.comp (projComplCLM u).contDiff)).differentiable (by simp)
          x).lineDifferentiableAt.hasLineDerivAt
    rw [TestFunction.coe_lineDerivCLM]
    exact hderiv_orig.unique hderiv_lhs

private lemma testFunction_eq_zero_of_notMem_unitCube {d : ℕ}
    (ϑ : 𝓓(⟨openBoxPi (0 : Fin d → ℝ) 1, isOpen_openBoxPi 0 1⟩, ℝ))
    {y : Fin d → ℝ} (hy : y ∉ unitCube d) :
    (ϑ : (Fin d → ℝ) → ℝ) y = 0 := by
  refine image_eq_zero_of_notMem_tsupport fun hm ↦ hy ?_
  have hcl : y ∈ closedBoxPi (0 : Fin d → ℝ) 1 :=
    openBoxPi_subset_closedBoxPi 0 1 (ϑ.tsupport_subset hm)
  rw [unitCube_def, Set.mem_pi]
  rw [closedBoxPi_def, Set.mem_pi] at hcl
  exact fun i hi ↦ hcl i hi

private lemma testFunction_abs_bound {d : ℕ}
    (ϑ : 𝓓(⟨openBoxPi (0 : Fin d → ℝ) 1, isOpen_openBoxPi 0 1⟩, ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : Fin d → ℝ, |(ϑ : (Fin d → ℝ) → ℝ) y| ≤ C := by
  have hc : IsCompact (unitCube d) := by
    rw [unitCube_def]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn ϑ.continuous.continuousOn
  have h0 : (0 : Fin d → ℝ) ∈ unitCube d := by
    rw [unitCube_def, Set.mem_pi]; intro _ _; simp
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 h0)
  refine ⟨C, hC0, fun y ↦ ?_⟩
  by_cases hy : y ∈ unitCube d
  · simpa [Real.norm_eq_abs] using hC y hy
  · simp [testFunction_eq_zero_of_notMem_unitCube ϑ hy, hC0]

private lemma setIntegral_proj_mul_eq_integral {s : ℕ} (u : Finset (Fin s))
    (ϑ : 𝓓(⟨openBoxPi (0 : Fin u.card → ℝ) 1, isOpen_openBoxPi 0 1⟩, ℝ))
    (χ : 𝓓(⟨openBoxPi (0 : Fin uᶜ.card → ℝ) 1, isOpen_openBoxPi 0 1⟩, ℝ))
    (h : (Fin s → ℝ) → ℝ) :
    ∫ x in unitCube s, ϑ (projSubsetCLM u x) * χ (projComplCLM u x) * h x =
      ∫ x, (ϑ (projSubsetCLM u x) * χ (projComplCLM u x)) • h x := by
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
  have hnot : ¬ (projSubsetCLM u x ∈ unitCube u.card ∧ projComplCLM u x ∈ unitCube uᶜ.card) :=
    fun hmem ↦ hx ((mergeCoords_proj u x ▸ (mergeCoords_mem_unitCube_iff u).2 hmem))
  rcases not_and_or.1 hnot with hy | hz
  · simp [testFunction_eq_zero_of_notMem_unitCube ϑ hy]
  · simp [testFunction_eq_zero_of_notMem_unitCube χ hz]

private lemma integral_proj_mul_eq_marginal {s : ℕ} (u : Finset (Fin s))
    (ϑ : 𝓓(⟨openBoxPi (0 : Fin u.card → ℝ) 1, isOpen_openBoxPi 0 1⟩, ℝ))
    {h : (Fin s → ℝ) → ℝ} (hh : IntegrableOn h (unitCube s) volume) :
    ∫ x in unitCube s, ϑ (projSubsetCLM u x) * h x =
      ∫ y, (ϑ : (Fin u.card → ℝ) → ℝ) y • unitCubeMarginal u h y := by
  let ν := (volume : Measure (Fin s → ℝ)).restrict (unitCube s)
  let ν₁ := (volume : Measure (Fin u.card → ℝ)).restrict (unitCube u.card)
  let ν₂ := (volume : Measure (Fin uᶜ.card → ℝ)).restrict (unitCube uᶜ.card)
  obtain ⟨C, _, hC⟩ := testFunction_abs_bound ϑ
  have hint_x : Integrable (fun x : Fin s → ℝ ↦ ϑ (projSubsetCLM u x) * h x) ν :=
    hh.bdd_mul ((ϑ.continuous.comp (projSubsetCLM u).continuous).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hC (projSubsetCLM u x))
  have hmp := measurePreserving_mergeCoordsEquiv_unitCube u
  have hint_prod : Integrable (fun q : (Fin u.card → ℝ) × (Fin uᶜ.card → ℝ) ↦
      ϑ q.1 * h (mergeCoords u q.1 q.2)) (ν₁.prod ν₂) :=
    ((hmp.integrable_comp_emb (mergeCoordsEquiv u).measurableEmbedding).2 hint_x).congr
      (Eventually.of_forall fun ⟨y, z⟩ ↦ by simp [projSubsetCLM_mergeCoords])
  have h1 : ∫ x in unitCube s, ϑ (projSubsetCLM u x) * h x =
      ∫ y in unitCube u.card, (ϑ : (Fin u.card → ℝ) → ℝ) y * unitCubeMarginal u h y := by
    calc ∫ x in unitCube s, ϑ (projSubsetCLM u x) * h x
        = ∫ q : (Fin u.card → ℝ) × (Fin uᶜ.card → ℝ),
            ϑ q.1 * h (mergeCoords u q.1 q.2) ∂(ν₁.prod ν₂) := by
          rw [← hmp.integral_comp']
          exact integral_congr_ae (Eventually.of_forall fun ⟨y, z⟩ ↦ by
            simp [projSubsetCLM_mergeCoords])
      _ = ∫ y in unitCube u.card, ∫ z in unitCube uᶜ.card, ϑ y * h (mergeCoords u y z) :=
          integral_prod _ hint_prod
      _ = ∫ y in unitCube u.card, (ϑ : (Fin u.card → ℝ) → ℝ) y * unitCubeMarginal u h y := by
          refine setIntegral_congr_ae (by rw [unitCube_def]; exact MeasurableSet.univ_pi fun _ ↦
            measurableSet_Icc) (Eventually.of_forall fun y _ ↦ ?_)
          rw [integral_const_mul, unitCubeMarginal_def]
  rw [h1]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
    simp [testFunction_eq_zero_of_notMem_unitCube ϑ hy]

/-- Distributional weak mixed derivatives commute with coordinate-subset marginalization: if `f, g`
are integrable on `[0, 1]^s` and `g = ∂^u f` weakly on `(0, 1)^s`, then `unitCubeMarginal u g` is
the full-order weak mixed derivative `∂^{1:|u|} (unitCubeMarginal u f)` on `(0, 1)^{|u|}`. -/
theorem hasWeakMixedDerivOn_unitCubeMarginal {s : ℕ} (u : Finset (Fin s))
    {f g : (Fin s → ℝ) → ℝ} (hf_int : IntegrableOn f (unitCube s) volume)
    (hg_int : IntegrableOn g (unitCube s) volume)
    (hweak : HasWeakMixedDerivOn volume
      ⟨openBoxPi 0 1, isOpen_openBoxPi 0 1⟩ f g u) :
    HasWeakMixedDerivOn volume
      ⟨openBoxPi (0 : Fin u.card → ℝ) 1, isOpen_openBoxPi 0 1⟩
      (unitCubeMarginal u f) (unitCubeMarginal u g) Finset.univ := by
  have hloc_f : LocallyIntegrableOn (unitCubeMarginal u f)
      (openBoxPi (0 : Fin u.card → ℝ) 1) volume :=
    (integrableOn_unitCubeMarginal u hf_int).mono_set
      (openBoxPi_subset_closedBoxPi 0 1) |>.locallyIntegrableOn
  have hloc_g : LocallyIntegrableOn (unitCubeMarginal u g)
      (openBoxPi (0 : Fin u.card → ℝ) 1) volume :=
    (integrableOn_unitCubeMarginal u hg_int).mono_set
      (openBoxPi_subset_closedBoxPi 0 1) |>.locallyIntegrableOn
  refine ⟨inferInstance, hloc_f, hloc_g, fun φ ↦ ?_⟩
  let δ : ℕ → ℝ := fun n ↦ (1 / 5 : ℝ) / (n + 1)
  have hδ_pos : ∀ n, 0 < δ n := fun n ↦ div_pos (by norm_num) (by positivity)
  have hδ_tendsto : Tendsto δ atTop (𝓝 0) := by
    have hden : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop := by
      simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using
        (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
    exact tendsto_const_nhds.div_atTop hden
  have hδ_within : Tendsto δ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hδ_tendsto
      (Eventually.of_forall hδ_pos)
  let χ : ℕ → 𝓓(⟨openBoxPi (0 : Fin uᶜ.card → ℝ) 1, isOpen_openBoxPi 0 1⟩, ℝ) :=
    fun n ↦ boxCutoffTestFunction 0 1 (δ n) (hδ_pos n)
  let emb : Fin u.card ↪ Fin s :=
    ⟨fun i ↦ coordSplitEquiv u (Sum.inl i),
      fun _ _ h ↦ Sum.inl.inj ((coordSplitEquiv u).injective h)⟩
  have hmap_univ : (Finset.univ : Finset (Fin u.card)).map emb = u := by
    ext k
    simp [emb, mem_iff_exists_coordSplitEquiv_inl]
  let ψφ := mixedPartialTestCLM (Finset.univ : Finset (Fin u.card)) φ
  obtain ⟨C₁, _, hbound_ψφ⟩ := testFunction_abs_bound ψφ
  obtain ⟨C₂, _, hbound_φ⟩ := testFunction_abs_bound φ
  have hχ_nonneg : ∀ n z, 0 ≤ (χ n : (Fin uᶜ.card → ℝ) → ℝ) z := fun n z ↦ by
    change 0 ≤ ∏ j, boxCutoff1D 0 1 (δ n) (z j)
    exact Finset.prod_nonneg fun _ _ ↦ boxCutoff1D_nonneg _ _ _ _
  have hχ_le_one : ∀ n z, (χ n : (Fin uᶜ.card → ℝ) → ℝ) z ≤ 1 := fun n z ↦ by
    change (∏ j, boxCutoff1D 0 1 (δ n) (z j)) ≤ 1
    exact Finset.prod_le_one₀ (fun _ _ ↦ boxCutoff1D_nonneg _ _ _ _)
      fun _ _ ↦ boxCutoff1D_le_one _ _ _ _
  have hmeas_s : MeasurableSet (unitCube s) := by
    rw [unitCube_def]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hae_open : ∀ᵐ x ∂(volume.restrict (unitCube s)),
      x ∈ openBoxPi (0 : Fin s → ℝ) 1 := by
    refine (ae_restrict_iff' hmeas_s).2 ?_
    filter_upwards [openBoxPi_ae_eq_closedBoxPi (0 : Fin s → ℝ) 1] with x hx hmem
    exact hx.2 hmem
  have hχ_tendsto : ∀ᵐ x ∂(volume.restrict (unitCube s)),
      Tendsto (fun n ↦ (χ n : (Fin uᶜ.card → ℝ) → ℝ) (projComplCLM u x)) atTop (𝓝 1) := by
    filter_upwards [hae_open] with x hx
    have hprod : Tendsto (fun n ↦ ∏ j : Fin uᶜ.card,
        boxCutoff1D 0 1 (δ n) (projComplCLM u x j)) atTop
        (𝓝 (∏ _ : Fin uᶜ.card, (1 : ℝ))) :=
      tendsto_finsetProd _ fun j _ ↦ by
        have hj : projComplCLM u x j ∈ Set.Ioo (0 : ℝ) 1 :=
          mem_openBoxPi.1 hx (coordSplitEquiv u (Sum.inr j))
        exact (tendsto_boxCutoff1D hj).comp hδ_within
    simpa [χ, boxCutoffTestFunction_apply] using hprod
  have heq_n : ∀ n : ℕ,
      ∫ x in unitCube s, ψφ (projSubsetCLM u x) * (χ n) (projComplCLM u x) * f x =
        (-1 : ℝ) ^ u.card *
          ∫ x in unitCube s, φ (projSubsetCLM u x) * (χ n) (projComplCLM u x) * g x := by
    intro n
    let Φ := tensorTestFunction u φ (χ n)
    have hweak_n := hweak.integral_eq Φ
    have hderiv_Φ := mixedPartialTestCLM_tensorTestFunction u φ (χ n) Finset.univ
    rw [hmap_univ] at hderiv_Φ
    have hderiv_congr :
        (fun x ↦ ((mixedPartialTestCLM u Φ :
            𝓓(⟨openBoxPi (0 : Fin s → ℝ) 1, isOpen_openBoxPi 0 1⟩, ℝ)) :
              (Fin s → ℝ) → ℝ) x • f x) =
          fun x ↦ (ψφ (projSubsetCLM u x) * (χ n) (projComplCLM u x)) • f x := by
      ext x
      rw [congrFun hderiv_Φ x]
    have hlhs := setIntegral_proj_mul_eq_integral u ψφ (χ n) f
    have hrhs := setIntegral_proj_mul_eq_integral u φ (χ n) g
    rw [hlhs, hrhs, ← hderiv_congr, hweak_n]
    rfl
  have hLHS_lim :
      Tendsto (fun n ↦
          ∫ x in unitCube s, ψφ (projSubsetCLM u x) * (χ n) (projComplCLM u x) * f x)
        atTop (𝓝 (∫ x in unitCube s, ψφ (projSubsetCLM u x) * f x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ C₁ * |f x|) ?_
      (hf_int.norm.const_mul C₁) ?_ ?_
    · intro n
      have hcont : Continuous (fun x ↦ ψφ (projSubsetCLM u x) * (χ n) (projComplCLM u x)) :=
        (ψφ.continuous.comp (projSubsetCLM u).continuous).mul
          ((χ n).continuous.comp (projComplCLM u).continuous)
      exact hcont.aestronglyMeasurable.mul hf_int.aestronglyMeasurable
    · intro n
      refine Eventually.of_forall fun x ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      calc |ψφ (projSubsetCLM u x)| * |(χ n) (projComplCLM u x)|
          ≤ C₁ * 1 := mul_le_mul (hbound_ψφ _) (by
            rw [abs_of_nonneg (hχ_nonneg n _)]; exact hχ_le_one n _)
            (abs_nonneg _) ((abs_nonneg _).trans (hbound_ψφ 0))
        _ = C₁ := mul_one C₁
    · filter_upwards [hχ_tendsto] with x hx
      simpa using ((tendsto_const_nhds.mul hx).mul_const (f x))
  have hRHS_lim :
      Tendsto (fun n ↦ (-1 : ℝ) ^ u.card *
          ∫ x in unitCube s, φ (projSubsetCLM u x) * (χ n) (projComplCLM u x) * g x)
        atTop (𝓝 ((-1 : ℝ) ^ u.card * ∫ x in unitCube s, φ (projSubsetCLM u x) * g x)) := by
    refine tendsto_const_nhds.mul ?_
    refine tendsto_integral_of_dominated_convergence (fun x ↦ C₂ * |g x|) ?_
      (hg_int.norm.const_mul C₂) ?_ ?_
    · intro n
      have hcont : Continuous (fun x ↦ φ (projSubsetCLM u x) * (χ n) (projComplCLM u x)) :=
        (φ.continuous.comp (projSubsetCLM u).continuous).mul
          ((χ n).continuous.comp (projComplCLM u).continuous)
      exact hcont.aestronglyMeasurable.mul hg_int.aestronglyMeasurable
    · intro n
      refine Eventually.of_forall fun x ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      calc |φ (projSubsetCLM u x)| * |(χ n) (projComplCLM u x)|
          ≤ C₂ * 1 := mul_le_mul (hbound_φ _) (by
            rw [abs_of_nonneg (hχ_nonneg n _)]; exact hχ_le_one n _)
            (abs_nonneg _) ((abs_nonneg _).trans (hbound_φ 0))
        _ = C₂ := mul_one C₂
    · filter_upwards [hχ_tendsto] with x hx
      simpa using ((tendsto_const_nhds.mul hx).mul_const (g x))
  have hlim_eq :
      ∫ x in unitCube s, ψφ (projSubsetCLM u x) * f x =
        (-1 : ℝ) ^ u.card * ∫ x in unitCube s, φ (projSubsetCLM u x) * g x :=
    tendsto_nhds_unique hLHS_lim (hRHS_lim.congr fun n ↦ (heq_n n).symm)
  rw [integral_proj_mul_eq_marginal u ψφ hf_int,
    integral_proj_mul_eq_marginal u φ hg_int] at hlim_eq
  simpa only [Finset.card_univ, Fintype.card_fin, smul_eq_mul] using hlim_eq

private noncomputable def mapBox {d₁ d₂ : ℕ} (e : Fin d₁ ≃ Fin d₂) (J : BoxIntegral.Box (Fin d₁)) :
    BoxIntegral.Box (Fin d₂) where
  lower j := J.lower (e.symm j)
  upper j := J.upper (e.symm j)
  lower_lt_upper j := J.lower_lt_upper (e.symm j)

private lemma volume_real_mapBox {d₁ d₂ : ℕ} (e : Fin d₁ ≃ Fin d₂) (J : BoxIntegral.Box (Fin d₁)) :
    volume.real (BoxIntegral.Box.Icc (mapBox e J)) = volume.real (BoxIntegral.Box.Icc J) := by
  rw [← closedBoxPi_eq_boxIcc,
    volume_real_closedBoxPi (fun j ↦ ((mapBox e J).lower_lt_upper j).le),
    ← closedBoxPi_eq_boxIcc,
    volume_real_closedBoxPi (fun i ↦ (J.lower_lt_upper i).le)]
  exact (Fintype.prod_equiv e _ _ fun i ↦ by simp [mapBox]).symm

private lemma alternatingSum_mapBox {d₁ d₂ : ℕ} (e : Fin d₁ ≃ Fin d₂) (J : BoxIntegral.Box (Fin d₁))
    (f : (Fin d₂ → ℝ) → ℝ) :
    (mapBox e J).alternatingSum f = J.alternatingSum (fun y ↦ f (y ∘ e.symm)) := by
  rw [BoxIntegral.Box.alternatingSum_def, BoxIntegral.Box.alternatingSum_def,
    alternatingSum_real_eq, alternatingSum_real_eq]
  refine (Finset.sum_nbij' (fun u ↦ u.map e.toEmbedding) (fun v ↦ v.map e.symm.toEmbedding)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
    (fun u _ ↦ by ext i; simp) (fun v _ ↦ by ext j; simp) fun u _ ↦ ?_).symm
  rw [Finset.card_map]; congr 2; ext j
  simp only [boxCorner_apply, Finset.mem_map, Equiv.toEmbedding_apply, Function.comp_apply]
  have hiff : (∃ a ∈ u, e a = j) ↔ e.symm j ∈ u :=
    ⟨fun ⟨a, ha, h⟩ ↦ h ▸ by simpa using ha, fun h ↦ ⟨e.symm j, h, e.apply_symm_apply j⟩⟩
  simp only [hiff]; split_ifs <;> simp [mapBox]

private lemma mapBox_inj {d₁ d₂ : ℕ} (e : Fin d₁ ≃ Fin d₂) : Function.Injective (mapBox e) := by
  intro ⟨l₁, u₁, h₁⟩ ⟨l₂, u₂, h₂⟩ h
  simp only [BoxIntegral.Box.mk.injEq]
  refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩
  · simpa [mapBox] using congrFun (congrArg BoxIntegral.Box.lower h) (e i)
  · simpa [mapBox] using congrFun (congrArg BoxIntegral.Box.upper h) (e i)

private noncomputable def mapPartition {d₁ d₂ : ℕ} (e : Fin d₁ ≃ Fin d₂)
    (π : BoxIntegral.Prepartition (unitBox d₁)) (hπ : π.IsPartition) :
    { π' : BoxIntegral.Prepartition (unitBox d₂) //
      π'.IsPartition ∧ π'.boxes = π.boxes.map ⟨mapBox e, mapBox_inj e⟩ } := by
  let π' : BoxIntegral.Prepartition (unitBox d₂) :=
    { boxes := π.boxes.map ⟨mapBox e, mapBox_inj e⟩
      le_of_mem' J' hJ' x hx j := by
        rcases Finset.mem_map.1 hJ' with ⟨J, hJ, rfl⟩
        have hx' : (x ∘ e) ∈ (J : Set (Fin d₁ → ℝ)) := fun i ↦ by
          simpa [mapBox] using hx (e i)
        have hmem : x (e (e.symm j)) ∈ Set.Ioc ((unitBox d₂).lower j) ((unitBox d₂).upper j) := by
          simpa [unitBox_lower, unitBox_upper] using π.le_of_mem hJ hx' (e.symm j)
        rwa [Equiv.apply_symm_apply] at hmem
      pairwiseDisjoint J₁' hJ₁' J₂' hJ₂' hne := by
        rcases Finset.mem_map.1 (Finset.mem_coe.1 hJ₁') with ⟨J₁, h1, rfl⟩
        rcases Finset.mem_map.1 (Finset.mem_coe.1 hJ₂') with ⟨J₂, h2, rfl⟩
        dsimp only [Function.onFun, Function.Embedding.coeFn_mk]; rw [Set.disjoint_left]
        intro x hx₁ hx₂
        exact Set.disjoint_left.1 (π.pairwiseDisjoint h1 h2 fun h ↦ hne (congrArg (mapBox e) h))
          (fun i ↦ by simpa [mapBox] using hx₁ (e i)) (fun i ↦ by simpa [mapBox] using hx₂ (e i)) }
  refine ⟨π', ?_, rfl⟩
  rw [BoxIntegral.Prepartition.isPartition_iff_iUnion_eq]
  refine Set.Subset.antisymm (BoxIntegral.Prepartition.iUnion_subset _) fun x hx ↦ ?_
  have hx' : (x ∘ e) ∈ (unitBox d₁ : Set (Fin d₁ → ℝ)) := fun i ↦ hx (e i)
  rw [← hπ.iUnion_eq, BoxIntegral.Prepartition.mem_iUnion] at hx'
  rcases hx' with ⟨J, hJ, hxJ⟩
  exact (BoxIntegral.Prepartition.mem_iUnion _).2
    ⟨mapBox e J, Finset.mem_map.2 ⟨J, hJ, rfl⟩, fun j ↦ by simpa [mapBox] using hxJ (e.symm j)⟩

private lemma generalizedVitaliVar_le_comp_equiv {d₁ d₂ : ℕ} (e : Fin d₁ ≃ Fin d₂)
    (α : ℝ) (f : (Fin d₂ → ℝ) → ℝ) :
    generalizedVitaliVar α (fun y ↦ f (y ∘ e.symm)) ≤ generalizedVitaliVar α f := by
  refine iSup_le fun ⟨π, hπ⟩ ↦ ?_
  obtain ⟨π', hπ', hboxes⟩ := mapPartition e π hπ
  have hsum : vitaliPartitionSum α (fun y ↦ f (y ∘ e.symm)) π = vitaliPartitionSum α f π' := by
    rw [vitaliPartitionSum_def, vitaliPartitionSum_def, vitaliPartitionSumSq_def,
      vitaliPartitionSumSq_def, hboxes, Finset.sum_map]
    congr 1; refine Finset.sum_congr rfl fun J _ ↦ ?_
    simp only [Function.Embedding.coeFn_mk, volume_real_mapBox, alternatingSum_mapBox]
  rw [hsum]; exact le_generalizedVitaliVar α f hπ'

private def coordSplitUnivEquiv (s : ℕ) :
    Fin (Finset.univ : Finset (Fin s)).card ≃ Fin s where
  toFun i := coordSplitEquiv Finset.univ (Sum.inl i)
  invFun k := ((Finset.univ : Finset (Fin s)).orderIsoOfFin rfl).symm ⟨k, Finset.mem_univ k⟩
  left_inv i := ((Finset.univ : Finset (Fin s)).orderIsoOfFin rfl).symm_apply_apply i
  right_inv k := congrArg Subtype.val
    (((Finset.univ : Finset (Fin s)).orderIsoOfFin rfl).apply_symm_apply ⟨k, Finset.mem_univ k⟩)

private lemma unitCubeMarginal_univ_eq_comp {s : ℕ} (f : (Fin s → ℝ) → ℝ) :
    unitCubeMarginal (Finset.univ : Finset (Fin s)) f =
      fun y ↦ f (y ∘ (coordSplitUnivEquiv s).symm) := by
  ext y; rw [unitCubeMarginal_univ_eq]; congr 1; ext k; rw [mergeCoords_def]
  rcases h : (coordSplitEquiv (Finset.univ : Finset (Fin s))).symm k with i | j
  · have hk : k = coordSplitUnivEquiv s i := by
      change k = coordSplitEquiv Finset.univ (Sum.inl i); rw [← h, Equiv.apply_symm_apply]
    rw [Sum.elim_inl, Function.comp_apply, hk, Equiv.symm_apply_apply]
  · exact absurd (coordSplitEquiv_inr_notMem (Finset.univ : Finset (Fin s)) j) (by simp)

/-- Marginalizing over all coordinates `Finset.univ` preserves `QMC.generalizedVitaliVar`. -/
theorem generalizedVitaliVar_unitCubeMarginal_univ {s : ℕ} (α : ℝ) (f : (Fin s → ℝ) → ℝ) :
    generalizedVitaliVar α (unitCubeMarginal Finset.univ f) = generalizedVitaliVar α f := by
  rw [unitCubeMarginal_univ_eq_comp]
  refine le_antisymm (generalizedVitaliVar_le_comp_equiv (coordSplitUnivEquiv s) α f) ?_
  have hcomp : f = fun y ↦ (fun z ↦ f (z ∘ (coordSplitUnivEquiv s).symm))
      (y ∘ ((coordSplitUnivEquiv s).symm).symm) := by
    ext y; congr 1; ext k
    exact congrArg y (Equiv.symm_apply_apply (coordSplitUnivEquiv s).symm k).symm
  exact le_of_eq_of_le (congrArg (generalizedVitaliVar α) hcomp)
    (generalizedVitaliVar_le_comp_equiv (coordSplitUnivEquiv s).symm α
      (fun z ↦ f (z ∘ (coordSplitUnivEquiv s).symm)))

/-- Real-valued version of `QMC.generalizedVitaliVar_unitCubeMarginal_univ`. -/
theorem generalizedVitaliVarReal_unitCubeMarginal_univ {s : ℕ} (α : ℝ) (f : (Fin s → ℝ) → ℝ) :
    generalizedVitaliVarReal α (unitCubeMarginal Finset.univ f) = generalizedVitaliVarReal α f := by
  rw [generalizedVitaliVarReal_def, generalizedVitaliVarReal_def,
    generalizedVitaliVar_unitCubeMarginal_univ]

/-- Combined marginalization + Sobolev bound for `QMC.generalizedVitaliVar α (unitCubeMarginal u f)`
for `1 / 2 ≤ α ≤ 1`. -/
theorem generalizedVitaliVar_unitCubeMarginal_le_eLpNorm {s : ℕ} (u : Finset (Fin s)) {α : ℝ}
    (hα_lo : 1 / 2 ≤ α) (hα_hi : α ≤ 1) {f g : (Fin s → ℝ) → ℝ}
    (hf : ContinuousOn f (unitCube s)) (hg_int : IntegrableOn g (unitCube s) volume)
    (hweak : HasWeakMixedDerivOn volume
      ⟨BoxIntegral.Box.Ioo (unitBox s), (unitBox s).isOpen_Ioo⟩ f g u) :
    generalizedVitaliVar α (unitCubeMarginal u f) ≤
      eLpNorm g (ENNReal.ofReal (2 / (3 - 2 * α))) (volume.restrict (unitCube s)) := by
  have hf_int : IntegrableOn f (unitCube s) volume :=
    hf.integrableOn_compact (by rw [unitCube_def]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hweak' : HasWeakMixedDerivOn volume
      ⟨openBoxPi 0 1, isOpen_openBoxPi 0 1⟩ f g u := by
    simpa only [boxIoo_unitBox] using hweak
  have hm_weak : HasWeakMixedDerivOn volume
      ⟨BoxIntegral.Box.Ioo (unitBox u.card), (unitBox u.card).isOpen_Ioo⟩
      (unitCubeMarginal u f) (unitCubeMarginal u g) Finset.univ := by
    simpa only [boxIoo_unitBox] using hasWeakMixedDerivOn_unitCubeMarginal u hf_int hg_int hweak'
  have hge1 : (1 : ℝ) ≤ 2 / (3 - 2 * α) := (le_div_iff₀ (by linarith)).2 (by linarith)
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 / (3 - 2 * α)) := by
    simpa using ENNReal.ofReal_le_ofReal hge1
  exact (generalizedVitaliVar_le_eLpNorm hα_lo hα_hi
    (continuousOn_unitCubeMarginal u hf) hm_weak).trans (eLpNorm_unitCubeMarginal_le u hp1 g)

/-- Extended Hardy–Krause generalized Vitali `α`-variation on `[0, 1]^s`. -/
noncomputable def eHardyKrauseVitaliVar {s : ℕ} (α : ℝ) (f : (Fin s → ℝ) → ℝ) : ℝ≥0∞ :=
  (∑ u ∈ (Finset.univ : Finset (Finset (Fin s))).filter Finset.Nonempty,
    generalizedVitaliVar α (unitCubeMarginal u f) ^ 2) ^ (1 / 2 : ℝ)

/-- Real-valued squared Hardy–Krause generalized Vitali `α`-variation
`∑_{∅ ≠ u ⊆ 1:s} V_α(f_u)^2`. -/
noncomputable def hardyKrauseVitaliVarSq {s : ℕ} (α : ℝ) (f : (Fin s → ℝ) → ℝ) : ℝ :=
  ∑ u ∈ (Finset.univ : Finset (Finset (Fin s))).filter Finset.Nonempty,
    generalizedVitaliVarReal α (unitCubeMarginal u f) ^ 2

@[simp, grind =]
lemma hardyKrauseVitaliVarSq_def {s : ℕ} (α : ℝ) (f : (Fin s → ℝ) → ℝ) :
    hardyKrauseVitaliVarSq α f =
      ∑ u ∈ (Finset.univ : Finset (Finset (Fin s))).filter Finset.Nonempty,
        generalizedVitaliVarReal α (unitCubeMarginal u f) ^ 2 := rfl

lemma hardyKrauseVitaliVarSq_nonneg {s : ℕ} (α : ℝ) (f : (Fin s → ℝ) → ℝ) :
    0 ≤ hardyKrauseVitaliVarSq α f := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

lemma eHardyKrauseVitaliVar_ne_top_iff {s : ℕ} (α : ℝ) (f : (Fin s → ℝ) → ℝ) :
    eHardyKrauseVitaliVar α f ≠ ∞ ↔
      ∀ u : Finset (Fin s), u.Nonempty → generalizedVitaliVar α (unitCubeMarginal u f) ≠ ∞ := by
  let S := ∑ u ∈ (Finset.univ : Finset (Finset (Fin s))).filter Finset.Nonempty,
    generalizedVitaliVar α (unitCubeMarginal u f) ^ 2
  have hS_eq : eHardyKrauseVitaliVar α f = S ^ (1 / 2 : ℝ) := rfl
  have hS_iff : S ≠ ∞ ↔
      ∀ u : Finset (Fin s), u.Nonempty → generalizedVitaliVar α (unitCubeMarginal u f) ≠ ∞ := by
    rw [ne_eq, ENNReal.sum_eq_top]; push Not; refine ⟨fun h u hu ↦ ?_, fun h u hu ↦ ?_⟩
    · by_contra htop
      exact h u (Finset.mem_filter.2 ⟨Finset.mem_univ u, hu⟩) (by simp [htop])
    · exact ENNReal.pow_ne_top (h u (Finset.mem_filter.1 hu).2)
  rw [hS_eq, ← hS_iff]
  exact ⟨fun h htop ↦ by rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at h; exact h rfl,
    fun h ↦ ENNReal.rpow_ne_top_of_nonneg (by norm_num) h⟩

lemma generalizedVitaliVarReal_unitCubeMarginal_sq_le_hardyKrauseVitaliVarSq {s : ℕ} (α : ℝ)
    (f : (Fin s → ℝ) → ℝ) {u : Finset (Fin s)} (hu : u.Nonempty) :
    generalizedVitaliVarReal α (unitCubeMarginal u f) ^ 2 ≤ hardyKrauseVitaliVarSq α f := by
  rw [hardyKrauseVitaliVarSq_def]
  exact Finset.single_le_sum (f := fun v ↦ generalizedVitaliVarReal α (unitCubeMarginal v f) ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_filter.2 ⟨Finset.mem_univ u, hu⟩)

lemma generalizedVitaliVarReal_sq_le_hardyKrauseVitaliVarSq {s : ℕ} (hs : 0 < s) (α : ℝ)
    (f : (Fin s → ℝ) → ℝ) :
    generalizedVitaliVarReal α f ^ 2 ≤ hardyKrauseVitaliVarSq α f := by
  rw [← generalizedVitaliVarReal_unitCubeMarginal_univ α f]
  exact generalizedVitaliVarReal_unitCubeMarginal_sq_le_hardyKrauseVitaliVarSq α f
    (Finset.univ_nonempty_iff.2 ⟨⟨0, hs⟩⟩)

/-- Mixed-derivative `L^p` bound for `hardyKrauseVitaliVarSq` (`1 / 2 ≤ α ≤ 1`). -/
theorem hardyKrauseVitaliVarSq_le_sum_eLpNorm {s : ℕ} {α : ℝ} (hα_lo : 1 / 2 ≤ α) (hα_hi : α ≤ 1)
    {f : (Fin s → ℝ) → ℝ} (hf : ContinuousOn f (unitCube s))
    {g : Finset (Fin s) → (Fin s → ℝ) → ℝ}
    (hweak : ∀ u : Finset (Fin s), u.Nonempty →
      HasWeakMixedDerivOn volume
        ⟨BoxIntegral.Box.Ioo (unitBox s), (unitBox s).isOpen_Ioo⟩ f (g u) u)
    (hg_mem : ∀ u : Finset (Fin s), u.Nonempty →
      MemLp (g u) (ENNReal.ofReal (2 / (3 - 2 * α))) (volume.restrict (unitCube s))) :
    eHardyKrauseVitaliVar α f ≠ ∞ ∧
      hardyKrauseVitaliVarSq α f ≤
        ∑ u ∈ (Finset.univ : Finset (Finset (Fin s))).filter Finset.Nonempty,
          (eLpNorm (g u) (ENNReal.ofReal (2 / (3 - 2 * α)))
            (volume.restrict (unitCube s))).toReal ^ 2 := by
  have hge1 : (1 : ℝ) ≤ 2 / (3 - 2 * α) := (le_div_iff₀ (by linarith)).2 (by linarith)
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 / (3 - 2 * α)) := by
    simpa using ENNReal.ofReal_le_ofReal hge1
  have hfin_u : ∀ u : Finset (Fin s), u.Nonempty →
      generalizedVitaliVar α (unitCubeMarginal u f) ≤
        eLpNorm (g u) (ENNReal.ofReal (2 / (3 - 2 * α))) (volume.restrict (unitCube s)) := by
    intro u hu
    have : Fact (volume (unitCube s) < ∞) := by
      rw [← boxIcc_unitBox]; exact ⟨BoxIntegral.Box.measure_Icc_lt_top (unitBox s) volume⟩
    exact generalizedVitaliVar_unitCubeMarginal_le_eLpNorm u hα_lo hα_hi hf
      ((hg_mem u hu).integrable hp1) (hweak u hu)
  have hne : eHardyKrauseVitaliVar α f ≠ ∞ :=
    (eHardyKrauseVitaliVar_ne_top_iff α f).2 fun u hu ↦
      ((hfin_u u hu).trans_lt (hg_mem u hu).eLpNorm_lt_top).ne
  refine ⟨hne, Finset.sum_le_sum fun u hu ↦ ?_⟩
  have hu' := (Finset.mem_filter.1 hu).2
  have htoReal : generalizedVitaliVarReal α (unitCubeMarginal u f) ≤
      (eLpNorm (g u) (ENNReal.ofReal (2 / (3 - 2 * α)))
        (volume.restrict (unitCube s))).toReal :=
    ENNReal.toReal_mono (hg_mem u hu').eLpNorm_lt_top.ne (hfin_u u hu')
  exact pow_le_pow_left₀ (generalizedVitaliVarReal_nonneg α _) htoReal 2

/-- Non-vacuous Hardy–Krause variation witness on `kink2D` for `α ∈ [1 / 2, 1]`. -/
theorem kink2D_hardyKrauseVitaliVar_witness {α : ℝ} (hα_lo : 1 / 2 ≤ α) (hα_hi : α ≤ 1) :
    eHardyKrauseVitaliVar α kink2D ≠ ∞ ∧
      1 / 16 ≤ hardyKrauseVitaliVarSq α kink2D := by
  have hk_cont : ContinuousOn kink2D (unitCube 2) := by
    rw [show kink2D = fun x : Fin 2 → ℝ ↦ |x 0 - 1 / 4| * |x 1 - 1 / 4| from
      funext fun x ↦ by simp [kink2D_def, kink1D_def]]
    exact Continuous.continuousOn (by fun_prop)
  let g : Finset (Fin 2) → (Fin 2 → ℝ) → ℝ := fun u x ↦
    ∏ j : Fin 2, if j ∈ u then kinkDeriv1D (x j) else kink1D (x j)
  have hweak : ∀ u : Finset (Fin 2), u.Nonempty → HasWeakMixedDerivOn volume
      ⟨BoxIntegral.Box.Ioo (unitBox 2), (unitBox 2).isOpen_Ioo⟩ kink2D (g u) u := by
    intro u _
    have hk_loc : LocallyIntegrableOn kink1D (Set.Ioo 0 1) volume := by
      rw [funext kink1D_def]
      exact (Continuous.continuousOn (by fun_prop)).locallyIntegrableOn measurableSet_Ioo
    have hprod := hasWeakMixedDerivOn_pi_prod (a := (0 : Fin 2 → ℝ)) (b := 1)
      (u := fun _ ↦ kink1D) (u' := fun _ ↦ kinkDeriv1D) (S := u)
      (fun _ ↦ by simpa using hk_loc) (fun _ _ ↦ by simpa using hasWeakLineDerivOn_kink1D)
    simpa only [boxIoo_unitBox] using
      hprod.congr_ae (Filter.Eventually.of_forall fun x ↦ by
        simp [kink2D_def, Fin.prod_univ_two])
  have hg_mem : ∀ u : Finset (Fin 2), u.Nonempty →
      MemLp (g u) (ENNReal.ofReal (2 / (3 - 2 * α))) (volume.restrict (unitCube 2)) := by
    intro u _
    have hm1D : Measurable kinkDeriv1D := by
      rw [funext kinkDeriv1D_def]
      exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
        measurable_const measurable_const
    have hk1D : Measurable kink1D := by rw [funext kink1D_def]; fun_prop
    have hmeas : AEStronglyMeasurable (g u) (volume.restrict (unitCube 2)) :=
      (Finset.measurable_prod Finset.univ fun j _ ↦ by
        split_ifs <;> [exact hm1D.comp (measurable_pi_apply j);
          exact hk1D.comp (measurable_pi_apply j)]).aestronglyMeasurable
    have : Fact (volume (unitCube 2) < ∞) := by
      rw [← boxIcc_unitBox]; exact ⟨BoxIntegral.Box.measure_Icc_lt_top (unitBox 2) volume⟩
    refine MemLp.of_bound hmeas 1 (ae_restrict_of_forall_mem
      (by rw [unitCube_def]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun x hx ↦ ?_)
    rw [unitCube_def, Set.mem_pi] at hx
    rw [Real.norm_eq_abs, show g u x = ∏ j : Fin 2,
      if j ∈ u then kinkDeriv1D (x j) else kink1D (x j) from rfl,
      Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ by
      split_ifs
      · rw [kinkDeriv1D_def]; split_ifs <;> norm_num
      · have hj := hx j (Set.mem_univ j)
        rw [kink1D_def, abs_abs, abs_le]; constructor <;> linarith [hj.1, hj.2]
  exact ⟨(hardyKrauseVitaliVarSq_le_sum_eLpNorm hα_lo hα_hi hk_cont hweak hg_mem).1,
    le_trans (by have hq := quarter_le_generalizedVitaliVarReal_kink2D hα_lo hα_hi; nlinarith)
      (generalizedVitaliVarReal_sq_le_hardyKrauseVitaliVarSq (by decide) α _)⟩

end QMC
