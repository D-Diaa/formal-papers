module

public import PaperLib.NumericalAnalysis.QuasiMonteCarlo.DigitalNet
public import Mathlib.LinearAlgebra.Matrix.Permutation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Matrix.PEquiv
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Composite-Base One-Hot Digital Nets, Ring Rank, and Digit Equivalences

This module extends `PaperLib.NumericalAnalysis.QuasiMonteCarlo.DigitalNet` with:

1. Bridges between `QMC.IsTMSNet` / `QMC.minQualityParam` / `QMC.halfOpenUnitCube` and
   `PaperLib.MeasureTheory.unitCube`, interval point-count bounds for total resolution `≤ m - t`,
   normalized volume characterizations, and injective coordinate projections.
2. Finite-digit bijections `QMC.digitsFinEquiv : Fin (b ^ m) ≃ (Fin m → Fin b)` and extended
   `b`-adic cell and coordinate characterizations for `QMC.digitalNetCoord` and
   `QMC.digitalNetPoint`, including permutation-matrix bijectivity, coordinatewise surjectivity,
   and digitwise additive closure.
3. Stacked generator matrices `QMC.stackedGeneratorRows`, binary one-hot matrices
   `QMC.IsOneHotMatrix`, modulo-`b` ring-rank fullness `QMC.IsRingRankFull`, and the distinct-row
   prefix criterion `QMC.HasDistinctRowPrefix` / `QMC.distinctRowCriterion` giving the exact
   quality formula `minQualityParam b m s (digitalNetPoint b m s C) = m - distinctRowCriterion C`
   for one-hot digital nets in arbitrary integer bases `b > 1` (prime or composite).

All results are proved under standard Lean axioms.

## Main declarations

- `QMC.halfOpenUnitCube_eq_unitCube`, `QMC.IsTMSNet.pointCount_elemInterval_le`,
  `QMC.isTMSNet_comp_proj`, `QMC.minQualityParam_le_iff`: unit-cube and projection API for
  `IsTMSNet` and `minQualityParam`.
- `QMC.digitsFinEquiv`, `QMC.mem_Ico_div_pow_digitalNetCoord_iff`,
  `QMC.digitalNetCoord_eq_div_pow_iff`, `QMC.bijective_mulVec_permMatrix`,
  `QMC.existsUnique_digitalNetPoint_proj_eq_div_pow`, `QMC.range_proj_digitalNetPoint_eq`,
  `QMC.isTMSNet_proj_one`, `QMC.exists_digitalNetPoint_digitwise_add`: digit equivalences and
  coordinate regularity of digital nets.
- `QMC.stackedGeneratorRows`, `QMC.IsOneHotMatrix`, `QMC.IsRingRankFull`,
  `QMC.isRingRankFull_of_oneHot_iff`, `QMC.HasDistinctRowPrefix`, `QMC.distinctRowCriterion`,
  `QMC.linearIndepParam_le_distinctRowCriterion`,
  `QMC.isLinearIndepRows_iff_hasDistinctRowPrefix_of_oneHot`,
  `QMC.isTMSNet_oneHot_composite_iff`, `QMC.minQualityParam_oneHot_composite_eq`: composite-base
  one-hot ring-rank criterion and optimal quality formula.

## Formalization notes

None.
-/

public section

open scoped BigOperators Matrix
open MeasureTheory Set
open PaperLib.MeasureTheory

namespace QMC

/-! ### 1. Bridges for Elementary Intervals, `(t, m, s)`-Nets, and Projections -/

/-- `QMC.halfOpenUnitCube s` coincides definitionally with `PaperLib.MeasureTheory.unitCube s`. -/
theorem halfOpenUnitCube_eq_unitCube (s : ℕ) :
    halfOpenUnitCube s = PaperLib.MeasureTheory.unitCube s := by
  rw [halfOpenUnitCube_def, PaperLib.MeasureTheory.unitCube_def]

/-- The zero-order elementary interval `elemInterval b s 0 0` equals `halfOpenUnitCube s`. -/
theorem elemInterval_zero_zero (b s : ℕ) :
    elemInterval b s (0 : Fin s → ℕ) (0 : Fin s → ℕ) = halfOpenUnitCube s := by
  ext x
  simp [halfOpenUnitCube_def, Set.mem_Ico]

/-- Every point of a `(t, m, s)`-net lies in `PaperLib.MeasureTheory.unitCube s`. -/
lemma IsTMSNet.mem_unitCube {b t m s : ℕ} {P : Fin (b ^ m) → Fin s → ℝ}
    (h : IsTMSNet b t m s P) (k : Fin (b ^ m)) : P k ∈ PaperLib.MeasureTheory.unitCube s := by
  rw [← halfOpenUnitCube_eq_unitCube s]
  exact h.mem_halfOpenUnitCube k

/-- Point-count formula `b ^ (m - ∑ j, d j)` for any elementary interval of total order
`∑ j, d j ≤ m - t` in a `(t, m, s)`-net with `1 < b`. -/
theorem IsTMSNet.pointCount_elemInterval_le {b t m s : ℕ} (hb : 1 < b)
    {P : Fin (b ^ m) → Fin s → ℝ} (h : IsTMSNet b t m s P) {a d : Fin s → ℕ}
    (ha : ∀ j, a j < b ^ d j) (hd : ∑ j, d j ≤ m - t) :
    NumberTheory.Discrepancy.pointCount P (elemInterval b s a d) = b ^ (m - ∑ j, d j) := by
  have ht : t ≤ m - ∑ j, d j := by have := h.le; omega
  have hnet := h.mono hb ht (Nat.sub_le m _)
  exact hnet.pointCount_elemInterval ha (by omega)

/-- Exact equivalence between normalized point count and Lebesgue volume on elementary intervals of
order `≤ m` when `0 < b`. -/
theorem pointCount_div_pow_eq_volume_real_iff {b m s : ℕ} (hb : 0 < b)
    {P : Fin (b ^ m) → Fin s → ℝ} {a d : Fin s → ℕ} (hd : ∑ j, d j ≤ m) :
    (NumberTheory.Discrepancy.pointCount P (elemInterval b s a d) : ℝ) / ((b ^ m : ℕ) : ℝ) =
        MeasureTheory.volume.real (elemInterval b s a d) ↔
      NumberTheory.Discrepancy.pointCount P (elemInterval b s a d) = b ^ (m - ∑ j, d j) := by
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hbm_pos : (0 : ℝ) < (b ^ m : ℕ) := by positivity
  rw [volume_real_elemInterval hb a d, div_eq_div_iff hbm_pos.ne' (by positivity), one_mul]
  have hpow :
      (b : ℝ) ^ (∑ j, d j) * ((b ^ (m - ∑ j, d j) : ℕ) : ℝ) = ((b ^ m : ℕ) : ℝ) := by
    push_cast
    rw [← pow_add, Nat.add_sub_of_le hd]
  constructor
  · intro h
    apply Nat.cast_injective (R := ℝ)
    apply mul_left_cancel₀ (by positivity : (b : ℝ) ^ (∑ j, d j) ≠ 0)
    calc
      (b : ℝ) ^ (∑ j, d j) *
          (NumberTheory.Discrepancy.pointCount P (elemInterval b s a d) : ℝ) =
        (NumberTheory.Discrepancy.pointCount P (elemInterval b s a d) : ℝ) *
          (b : ℝ) ^ (∑ j, d j) := mul_comm _ _
      _ = ((b ^ m : ℕ) : ℝ) := h
      _ = (b : ℝ) ^ (∑ j, d j) * ((b ^ (m - ∑ j, d j) : ℕ) : ℝ) := hpow.symm
  · intro h
    rw [h, mul_comm, hpow]

/-- Normalized volume-proportion characterization of `IsTMSNet` when `0 < b`. -/
theorem isTMSNet_iff_norm_vol {b t m s : ℕ} (hb : 0 < b) {P : Fin (b ^ m) → Fin s → ℝ} :
    IsTMSNet b t m s P ↔
      1 ≤ s ∧ t ≤ m ∧ (∀ k, P k ∈ halfOpenUnitCube s) ∧
        ∀ a d : Fin s → ℕ, (∀ j, a j < b ^ d j) → ∑ j, d j = m - t →
          (NumberTheory.Discrepancy.pointCount P (elemInterval b s a d) : ℝ) /
              ((b ^ m : ℕ) : ℝ) =
            MeasureTheory.volume.real (elemInterval b s a d) := by
  rw [isTMSNet_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun ht ↦ and_congr_right fun _ ↦
    forall₄_congr fun a d _ hd ↦ ?_
  have hsub : ∑ j, d j ≤ m := hd.symm ▸ Nat.sub_le m t
  rw [pointCount_div_pow_eq_volume_real_iff hb hsub, hd, Nat.sub_sub_self ht]

/-- Projection along any injective coordinate map `ι : Fin s' → Fin s` (`1 ≤ s'`) preserves the
`(t, m, s)`-net property. -/
theorem isTMSNet_comp_proj {b t m s s' : ℕ} (hs' : 1 ≤ s') {P : Fin (b ^ m) → Fin s → ℝ}
    (hP : IsTMSNet b t m s P) {ι : Fin s' → Fin s} (hι : Function.Injective ι) :
    IsTMSNet b t m s' (fun k j' ↦ P k (ι j')) := by
  classical
  refine (isTMSNet_iff _ _ _ _ _).mpr ⟨hs', hP.le, fun k ↦ ?_, fun a' d' ha' hd' ↦ ?_⟩
  · rw [halfOpenUnitCube_def, Set.mem_pi]
    intro j' _
    have hk := hP.mem_halfOpenUnitCube k
    rw [halfOpenUnitCube_def, Set.mem_pi] at hk
    exact hk (ι j') (Set.mem_univ _)
  · let a : Fin s → ℕ := fun j ↦ if h : ∃ j', ι j' = j then a' (Classical.choose h) else 0
    let d : Fin s → ℕ := fun j ↦ if h : ∃ j', ι j' = j then d' (Classical.choose h) else 0
    have ha_ι : ∀ j', a (ι j') = a' j' := fun j' ↦ by
      have hex : ∃ x, ι x = ι j' := ⟨j', rfl⟩
      simp only [a, hex, ↓reduceDIte]
      rw [hι (Classical.choose_spec hex)]
    have hd_ι : ∀ j', d (ι j') = d' j' := fun j' ↦ by
      have hex : ∃ x, ι x = ι j' := ⟨j', rfl⟩
      simp only [d, hex, ↓reduceDIte]
      rw [hι (Classical.choose_spec hex)]
    have ha : ∀ j, a j < b ^ d j := fun j ↦ by
      by_cases hj : ∃ j', ι j' = j
      · obtain ⟨j', rfl⟩ := hj
        rw [ha_ι, hd_ι]
        exact ha' j'
      · simp [a, d, hj]
    have hd : ∑ j : Fin s, d j = m - t := by
      have hsplit :
          ∑ j : Fin s, d j =
            ∑ j ∈ Finset.univ with j ∈ Finset.univ.image ι, d j +
              ∑ j ∈ Finset.univ with j ∉ Finset.univ.image ι, d j :=
        (Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun j ↦ j ∈ Finset.univ.image ι) d).symm
      have hzero : ∑ j ∈ Finset.univ with j ∉ Finset.univ.image ι, d j = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [Finset.mem_filter, Finset.mem_image] at hj
        have hno : ¬ ∃ j', ι j' = j := fun ⟨j', hj'⟩ ↦ hj.2 ⟨j', Finset.mem_univ _, hj'⟩
        simp [d, hno]
      have himg :
          ∑ j ∈ Finset.univ with j ∈ Finset.univ.image ι, d j =
            ∑ j ∈ Finset.univ.image ι, d j := by
        congr 1
        ext j
        simp
      rw [hsplit, hzero, add_zero, himg, Finset.sum_image (fun x _ y _ hxy ↦ hι hxy)]
      have hsum' : ∑ j' : Fin s', d (ι j') = ∑ j' : Fin s', d' j' :=
        Finset.sum_congr rfl fun j' _ ↦ hd_ι j'
      rw [hsum', hd']
    have hcnt :
        NumberTheory.Discrepancy.pointCount (fun k j' ↦ P k (ι j')) (elemInterval b s' a' d') =
          NumberTheory.Discrepancy.pointCount P (elemInterval b s a d) := by
      rw [NumberTheory.Discrepancy.pointCount_eq_card_filter,
        NumberTheory.Discrepancy.pointCount_eq_card_filter]
      congr 1
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_elemInterval]
      constructor
      · intro hk j
        by_cases hj : ∃ j', ι j' = j
        · obtain ⟨j', rfl⟩ := hj
          rw [ha_ι, hd_ι]
          exact hk j'
        · have hpk := hP.mem_halfOpenUnitCube k
          rw [halfOpenUnitCube_def, Set.mem_pi] at hpk
          simpa [a, d, hj] using hpk j (Set.mem_univ _)
      · intro hk j'
        simpa [ha_ι, hd_ι] using hk (ι j')
    rw [hcnt, hP.pointCount_elemInterval ha hd]

/-- Monotonicity of `minQualityParam` under injective coordinate projection when `1 ≤ s'`,
`1 ≤ s`, and `P` lies in `[0, 1)^s`. -/
theorem minQualityParam_comp_proj_le {b m s s' : ℕ} (hs' : 1 ≤ s') (hs : 1 ≤ s)
    {P : Fin (b ^ m) → Fin s → ℝ} (hP : ∀ k, P k ∈ halfOpenUnitCube s)
    {ι : Fin s' → Fin s} (hι : Function.Injective ι) :
    minQualityParam b m s' (fun k j' ↦ P k (ι j')) ≤ minQualityParam b m s P :=
  minQualityParam_le (isTMSNet_comp_proj hs' (isTMSNet_minQualityParam hs hP) hι)

/-- Upper bound `minQualityParam b m s P ≤ m` for any configuration in `[0, 1)^s` (`1 ≤ s`). -/
lemma minQualityParam_le_self {b m s : ℕ} (hs : 1 ≤ s) {P : Fin (b ^ m) → Fin s → ℝ}
    (hP : ∀ k, P k ∈ halfOpenUnitCube s) : minQualityParam b m s P ≤ m :=
  minQualityParam_le (isTMSNet_self hs hP)

/-- Characterization `minQualityParam b m s P ≤ t ↔ IsTMSNet b t m s P` for `1 < b`, `1 ≤ s`,
`P` in `[0, 1)^s`, and `t ≤ m`. -/
theorem minQualityParam_le_iff {b t m s : ℕ} (hb : 1 < b) (hs : 1 ≤ s)
    {P : Fin (b ^ m) → Fin s → ℝ} (hP : ∀ k, P k ∈ halfOpenUnitCube s) (ht : t ≤ m) :
    minQualityParam b m s P ≤ t ↔ IsTMSNet b t m s P :=
  ⟨fun hle ↦ (isTMSNet_minQualityParam hs hP).mono hb hle ht, minQualityParam_le⟩

/-- Exact characterization of `minQualityParam` as the minimal valid quality parameter. -/
theorem minQualityParam_eq_of_isTMSNet {b t m s : ℕ} {P : Fin (b ^ m) → Fin s → ℝ}
    (h : IsTMSNet b t m s P) (hmin : ∀ t' < t, ¬ IsTMSNet b t' m s P) :
    minQualityParam b m s P = t := by
  refine le_antisymm (minQualityParam_le h) ?_
  by_contra hlt
  push Not at hlt
  exact hmin _ hlt (isTMSNet_minQualityParam h.one_le_dim h.mem_halfOpenUnitCube)

/-! ### 2. `Fin b` Digits and Extended Digital Net API -/

private lemma sum_fin_eq_sum_range {M : Type*} [AddCommMonoid M] (m : ℕ) (f : ℕ → M) :
    (∑ k : Fin m, f k.val) = ∑ k ∈ Finset.range m, f k := by
  refine Finset.sum_nbij Fin.val (fun k _ ↦ Finset.mem_range.mpr k.isLt)
    (fun _ _ _ _ h ↦ Fin.ext h) ?_ (fun _ _ ↦ rfl)
  intro k hk
  exact ⟨⟨k, Finset.mem_range.mp (by simpa using hk)⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩

/-- Every `Fin m`-tuple of base-`b` digits reconstructs a natural number `< b ^ m`. -/
theorem sum_fin_mul_pow_lt {b m : ℕ} (hb : 1 < b) (v : Fin m → Fin b) :
    ∑ k : Fin m, (v k).val * b ^ k.val < b ^ m := by
  let g : ℕ → ℕ := fun k ↦ if hk : k < m then (v ⟨k, hk⟩).val else 0
  have hsum : ∑ k : Fin m, (v k).val * b ^ k.val = ∑ k ∈ Finset.range m, g k * b ^ k := by
    have h1 : ∀ k : Fin m, (v k).val * b ^ k.val = g k.val * b ^ k.val := fun k ↦ by
      simp [g, k.isLt]
    simp_rw [h1]
    exact sum_fin_eq_sum_range m (fun k ↦ g k * b ^ k)
  rw [hsum]
  exact sum_lt_pow_of_digits_lt (by omega) fun k hk ↦ by
    simp only [g, hk, ↓reduceDIte]
    exact (v ⟨k, hk⟩).isLt

private lemma sum_digit_fin_eq {b m : ℕ} (hb : 1 < b) (i : Fin (b ^ m)) :
    ∑ k : Fin m, digit b i.val k.val * b ^ k.val = i.val := by
  rw [sum_fin_eq_sum_range m (fun k ↦ digit b i.val k * b ^ k)]
  exact sum_digit_mul_pow hb i.isLt

private lemma digit_sum_fin_eq {b m : ℕ} (hb : 0 < b) (v : Fin m → Fin b) (k : Fin m) :
    digit b (∑ j : Fin m, (v j).val * b ^ j.val) k.val = (v k).val := by
  let g : ℕ → ℕ := fun j ↦ if hj : j < m then (v ⟨j, hj⟩).val else 0
  have hsum : ∑ j : Fin m, (v j).val * b ^ j.val = ∑ j ∈ Finset.range m, g j * b ^ j := by
    have h1 : ∀ j : Fin m, (v j).val * b ^ j.val = g j.val * b ^ j.val := fun j ↦ by
      simp [g, j.isLt]
    simp_rw [h1]
    exact sum_fin_eq_sum_range m (fun j ↦ g j * b ^ j)
  rw [hsum, digit_sum_mul_pow hb
    (fun j hj ↦ by simp only [g, hj, ↓reduceDIte]; exact (v _).isLt) k.isLt]
  simp [g, k.isLt]

/-- Base-`b` digit equivalence `Fin (b ^ m) ≃ (Fin m → Fin b)` for `1 < b`. -/
def digitsFinEquiv (b m : ℕ) (hb : 1 < b) : Fin (b ^ m) ≃ (Fin m → Fin b) where
  toFun i k := ⟨digit b i.val k.val, digit_lt (by omega) i.val k.val⟩
  invFun v := ⟨∑ k : Fin m, (v k).val * b ^ k.val, sum_fin_mul_pow_lt hb v⟩
  left_inv i := Fin.ext (sum_digit_fin_eq hb i)
  right_inv v := funext fun k ↦ Fin.ext (digit_sum_fin_eq (by omega) v k)

/-- Definitional unfolding of `digitsFinEquiv`. -/
theorem digitsFinEquiv_def (b m : ℕ) (hb : 1 < b) :
    (digitsFinEquiv b m hb : Fin (b ^ m) → Fin m → Fin b) =
      fun i k ↦ ⟨digit b i.val k.val, digit_lt (by omega) i.val k.val⟩ := by rfl

/-- Evaluation of `digitsFinEquiv`. -/
@[simp, grind =]
theorem digitsFinEquiv_apply (b m : ℕ) (hb : 1 < b) (i : Fin (b ^ m)) (k : Fin m) :
    digitsFinEquiv b m hb i k = ⟨digit b i.val k.val, digit_lt (by omega) i.val k.val⟩ := by rfl

/-- Natural-number value of `(digitsFinEquiv b m hb).symm v`. -/
@[simp, grind =]
theorem val_digitsFinEquiv_symm_apply (b m : ℕ) (hb : 1 < b) (v : Fin m → Fin b) :
    ((digitsFinEquiv b m hb).symm v).val = ∑ k : Fin m, (v k).val * b ^ k.val := by rfl

/-- Zero index maps to the zero digit vector under `digitVecEquiv`. -/
theorem digitVecEquiv_zero (b m : ℕ) (hb : 1 < b) :
    digitVecEquiv b m hb ⟨0, Nat.pow_pos (by omega)⟩ = 0 := by
  simp [digitVecEquiv_apply]

/-- Reconstructing a natural number via `(digitVecEquiv b m hb).symm v` recovers `v` under
`digitVec b m`. -/
theorem digitVec_digitVecEquiv_symm {b m : ℕ} (hb : 1 < b) (v : Fin m → ZMod b) :
    digitVec b m ((digitVecEquiv b m hb).symm v).1 = v := by
  have heq := (digitVecEquiv b m hb).apply_symm_apply v
  rwa [digitVecEquiv_apply] at heq

/-- Formula for `digitalNetCoord` at an index reconstructed from `(digitVecEquiv b m hb).symm v`. -/
theorem digitalNetCoord_digitVecEquiv_symm {b m : ℕ} (hb : 1 < b)
    (C : Matrix (Fin m) (Fin m) (ZMod b)) (v : Fin m → ZMod b) :
    digitalNetCoord b m C ((digitVecEquiv b m hb).symm v).1 =
      ∑ i : Fin m, (((C.mulVec v) i).val : ℝ) / (b : ℝ) ^ (i.1 + 1) := by
  rw [digitalNetCoord_def, digitVec_digitVecEquiv_symm hb v]

/-- Digitwise additive closure of `digitalNetCoord` modulo `b`. -/
theorem realDigit_digitalNetCoord_add {b m : ℕ} (hb : 1 < b)
    (C : Matrix (Fin m) (Fin m) (ZMod b)) (v₁ v₂ : Fin m → ZMod b) (r : ℕ) :
    realDigit b (digitalNetCoord b m C ((digitVecEquiv b m hb).symm (v₁ + v₂)).1) r =
      (realDigit b (digitalNetCoord b m C ((digitVecEquiv b m hb).symm v₁).1) r +
        realDigit b (digitalNetCoord b m C ((digitVecEquiv b m hb).symm v₂).1) r) % b := by
  have : NeZero b := ⟨by omega⟩
  rw [realDigit_digitalNetCoord hb, realDigit_digitalNetCoord hb, realDigit_digitalNetCoord hb]
  rw [digitVec_digitVecEquiv_symm hb, digitVec_digitVecEquiv_symm hb,
    digitVec_digitVecEquiv_symm hb]
  by_cases hr : r < m
  · simp [hr, Matrix.mulVec_add, Pi.add_apply, ZMod.val_add]
  · simp [hr]

/-- Exact characterization of when `digitalNetCoord b m C i` lies in the `b`-adic cell
`[a / b^k, (a + 1) / b^k)` for `k ≤ m` and `a < b ^ k`. -/
theorem mem_Ico_div_pow_digitalNetCoord_iff {b m k a : ℕ} (hb : 1 < b) (hk : k ≤ m)
    (ha : a < b ^ k) (C : Matrix (Fin m) (Fin m) (ZMod b)) (i : ℕ) :
    digitalNetCoord b m C i ∈ Set.Ico ((a : ℝ) / (b : ℝ) ^ k) (((a : ℝ) + 1) / (b : ℝ) ^ k) ↔
      ∀ r : Fin k, (C *ᵥ digitVec b m i) ⟨r.val, Nat.lt_of_lt_of_le r.isLt hk⟩ =
        (digit b a (k - 1 - r.val) : ZMod b) := by
  have : NeZero b := ⟨by omega⟩
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  constructor
  · rintro ⟨hx1, hx2⟩ r
    have hx2' : digitalNetCoord b m C i < ((a + 1 : ℕ) : ℝ) / (b : ℝ) ^ k := by
      push_cast; exact hx2
    have hdig := realDigit_of_mem_cell hb r.isLt hx1 hx2'
    rw [realDigit_digitalNetCoord hb, dite_eq_left (Nat.lt_of_lt_of_le r.isLt hk)] at hdig
    rw [← ZMod.natCast_zmod_val ((C *ᵥ digitVec b m i) ⟨r.val, Nat.lt_of_lt_of_le r.isLt hk⟩),
      hdig]
  · intro hcoord
    let ξ : ℕ → ℕ := fun r ↦
      if hr : r < m then ((C *ᵥ digitVec b m i) ⟨r, hr⟩).val else 0
    have heq_range :
        digitalNetCoord b m C i = ∑ r ∈ Finset.range m, (ξ r : ℝ) / (b : ℝ) ^ (r + 1) := by
      rw [digitalNetCoord_def, ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun r _ ↦ by simp [ξ, r.2]
    have hsplit : Finset.range m = Finset.range k ∪ Finset.Ico k m := by
      ext r
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      omega
    have hdisj : Disjoint (Finset.range k) (Finset.Ico k m) :=
      Finset.disjoint_left.2 fun r hr1 hr2 ↦ by
        simp only [Finset.mem_range, Finset.mem_Ico] at hr1 hr2
        omega
    have hx_split :
        digitalNetCoord b m C i =
          (∑ r ∈ Finset.range k, (ξ r : ℝ) / (b : ℝ) ^ (r + 1)) +
            ∑ r ∈ Finset.Ico k m, (ξ r : ℝ) / (b : ℝ) ^ (r + 1) := by
      rw [heq_range, hsplit, Finset.sum_union hdisj]
    have hhead :
        ∑ r ∈ Finset.range k, (ξ r : ℝ) / (b : ℝ) ^ (r + 1) = (a : ℝ) / (b : ℝ) ^ k := by
      have hterm : ∀ r ∈ Finset.range k,
          (ξ r : ℝ) / (b : ℝ) ^ (r + 1) =
            ((digit b a (k - 1 - r) * b ^ (k - 1 - r) : ℕ) : ℝ) / (b : ℝ) ^ k := by
        intro r hr
        rw [Finset.mem_range] at hr
        have hrm : r < m := Nat.lt_of_lt_of_le hr hk
        have hξr : ξ r = digit b a (k - 1 - r) := by
          simp only [ξ, hrm, ↓reduceDIte]
          rw [hcoord ⟨r, hr⟩, ZMod.val_natCast, Nat.mod_eq_of_lt (digit_lt (by omega) a _)]
        rw [hξr, Nat.cast_mul, Nat.cast_pow, div_eq_div_iff (by positivity) (by positivity)]
        have hpow : (b : ℝ) ^ k = (b : ℝ) ^ (k - 1 - r) * (b : ℝ) ^ (r + 1) := by
          rw [← pow_add]
          congr 1
          omega
        rw [hpow]
        ring
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, ← Nat.cast_sum]
      congr 1
      have hrev :
          ∑ r ∈ Finset.range k, digit b a (k - 1 - r) * b ^ (k - 1 - r) =
            ∑ s ∈ Finset.range k, digit b a s * b ^ s := by
        refine Finset.sum_nbij (fun r ↦ k - 1 - r)
          (fun r hr ↦ by simp only [Finset.mem_range] at hr ⊢; omega)
          (fun r₁ hr₁ r₂ hr₂ hEq ↦ by
            simp only [Finset.mem_coe, Finset.mem_range] at hr₁ hr₂
            dsimp at hEq
            omega)
          (fun s hs ↦ by
            simp only [Finset.mem_coe, Finset.mem_range] at hs
            exact ⟨k - 1 - s, by simp only [Finset.mem_coe, Finset.mem_range]; omega,
              by dsimp; omega⟩)
          (fun _ _ ↦ rfl)
      rw [hrev, sum_digit_mul_pow hb ha]
    have htail_nonneg : 0 ≤ ∑ r ∈ Finset.Ico k m, (ξ r : ℝ) / (b : ℝ) ^ (r + 1) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    have htail_lt : ∑ r ∈ Finset.Ico k m, (ξ r : ℝ) / (b : ℝ) ^ (r + 1) < 1 / (b : ℝ) ^ k := by
      have htail_eq :
          ∑ r ∈ Finset.Ico k m, (ξ r : ℝ) / (b : ℝ) ^ (r + 1) =
            (1 / (b : ℝ) ^ k) *
              ∑ t ∈ Finset.range (m - k), (ξ (k + t) : ℝ) / (b : ℝ) ^ (t + 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_nbij (fun r ↦ r - k)
          (fun r hr ↦ by simp only [Finset.mem_Ico, Finset.mem_range] at hr ⊢; omega)
          (fun r₁ hr₁ r₂ hr₂ hEq ↦ by
            simp only [Finset.mem_coe, Finset.mem_Ico] at hr₁ hr₂
            dsimp at hEq
            omega)
          (fun t ht ↦ by
            simp only [Finset.mem_coe, Finset.mem_range] at ht
            exact ⟨k + t, by simp only [Finset.mem_coe, Finset.mem_Ico]; omega, by dsimp; omega⟩)
          (fun r hr ↦ by
            rw [Finset.mem_Ico] at hr
            have hidx1 : k + (r - k) = r := by omega
            have hidx2 : r + 1 = k + (r - k + 1) := by omega
            rw [hidx1, hidx2, pow_add]
            field_simp)
      rw [htail_eq]
      have hico := sum_b_adic_mem_Ico hb (fun t ↦ ξ (k + t)) (M := m - k) fun t ht ↦ by
        have hkm : k + t < m := by omega
        simp only [ξ, hkm, ↓reduceDIte]
        exact ZMod.val_lt _
      calc
        (1 / (b : ℝ) ^ k) *
            ∑ t ∈ Finset.range (m - k), (ξ (k + t) : ℝ) / (b : ℝ) ^ (t + 1) <
          (1 / (b : ℝ) ^ k) * 1 := mul_lt_mul_of_pos_left hico.2 (by positivity)
        _ = 1 / (b : ℝ) ^ k := mul_one _
    rw [hx_split, hhead]
    refine ⟨by linarith, ?_⟩
    have hadd : (a : ℝ) / (b : ℝ) ^ k + 1 / (b : ℝ) ^ k = ((a : ℝ) + 1) / (b : ℝ) ^ k := by ring
    linarith

/-- Exact characterization of when `digitalNetCoord b m C i` equals a `b`-adic rational
`k / b ^ m`. -/
theorem digitalNetCoord_eq_div_pow_iff {b m k : ℕ} (hb : 1 < b) (hk : k < b ^ m)
    (C : Matrix (Fin m) (Fin m) (ZMod b)) (i : ℕ) :
    digitalNetCoord b m C i = (k : ℝ) / (b : ℝ) ^ m ↔
      ∀ r : Fin m, (C *ᵥ digitVec b m i) r = (digit b k (m - 1 - r.val) : ZMod b) := by
  have : NeZero b := ⟨by omega⟩
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  constructor
  · intro heq r
    have hx_mem :
        digitalNetCoord b m C i ∈
          Set.Ico ((k : ℝ) / (b : ℝ) ^ m) (((k : ℝ) + 1) / (b : ℝ) ^ m) := by
      rw [heq]
      refine ⟨le_rfl, ?_⟩
      gcongr
      linarith
    exact (mem_Ico_div_pow_digitalNetCoord_iff hb le_rfl hk C i).mp hx_mem r
  · intro hcoord
    rw [digitalNetCoord_def]
    have hterm : ∀ r : Fin m,
        (((C *ᵥ digitVec b m i) r).val : ℝ) / (b : ℝ) ^ (r.val + 1) =
          ((digit b k (m - 1 - r.val) * b ^ (m - 1 - r.val) : ℕ) : ℝ) / (b : ℝ) ^ m := by
      intro r
      rw [hcoord r, ZMod.val_natCast, Nat.mod_eq_of_lt (digit_lt (by omega) k _),
        Nat.cast_mul, Nat.cast_pow, div_eq_div_iff (by positivity) (by positivity)]
      have hpow : (b : ℝ) ^ m = (b : ℝ) ^ (m - 1 - r.val) * (b : ℝ) ^ (r.val + 1) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hpow]
      ring
    simp_rw [hterm, ← Finset.sum_div, ← Nat.cast_sum]
    congr 1
    rw [sum_fin_eq_sum_range m (fun r ↦ digit b k (m - 1 - r) * b ^ (m - 1 - r))]
    have hrev :
        ∑ r ∈ Finset.range m, digit b k (m - 1 - r) * b ^ (m - 1 - r) =
          ∑ s ∈ Finset.range m, digit b k s * b ^ s := by
      refine Finset.sum_nbij (fun r ↦ m - 1 - r)
        (fun r hr ↦ by simp only [Finset.mem_range] at hr ⊢; omega)
        (fun r₁ hr₁ r₂ hr₂ hEq ↦ by
          simp only [Finset.mem_coe, Finset.mem_range] at hr₁ hr₂
          dsimp at hEq
          omega)
        (fun s hs ↦ by
          simp only [Finset.mem_coe, Finset.mem_range] at hs
          exact ⟨m - 1 - s, by simp only [Finset.mem_coe, Finset.mem_range]; omega,
            by dsimp; omega⟩)
        (fun _ _ ↦ rfl)
    rw [hrev, sum_digit_mul_pow hb hk]

/-- Zero index produces the origin `0` in `digitalNetPoint`. -/
theorem digitalNetPoint_zero {b m s : ℕ} (hb : 0 < b)
    (C : Fin s → Matrix (Fin m) (Fin m) (ZMod b)) :
    digitalNetPoint b m s C ⟨0, Nat.pow_pos hb⟩ = 0 := by
  ext j
  simp [digitalNetPoint_apply]

/-- Every digital net point lies in `PaperLib.MeasureTheory.unitCube s`. -/
theorem digitalNetPoint_mem_unitCube {b m s : ℕ}
    (C : Fin s → Matrix (Fin m) (Fin m) (ZMod b)) (k : Fin (b ^ m)) :
    digitalNetPoint b m s C k ∈ PaperLib.MeasureTheory.unitCube s := by
  rw [← halfOpenUnitCube_eq_unitCube s]
  exact digitalNetPoint_mem_halfOpenUnitCube C k

/-- Multiplication by any permutation matrix is bijective on `Fin m → R` for any semiring `R`. -/
theorem bijective_mulVec_permMatrix {R : Type*} [Semiring R] {m : ℕ}
    (σ : Equiv.Perm (Fin m)) :
    Function.Bijective (σ.permMatrix R).mulVec := by
  have hmul : ∀ (v : Fin m → R) (i : Fin m), (σ.permMatrix R).mulVec v i = v (σ i) := by
    intro v i
    simp [Matrix.mulVec, dotProduct, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
      Equiv.toPEquiv_apply]
  refine ⟨fun u v huv ↦ funext fun i ↦ ?_, fun v ↦ ⟨v ∘ σ.symm, funext fun i ↦ ?_⟩⟩
  · have h := congrFun huv (σ.symm i)
    rw [hmul, hmul, σ.apply_symm_apply] at h
    exact h
  · rw [hmul, Function.comp_apply, σ.symm_apply_apply]

/-- If `(C j).mulVec` is bijective, the `j`-th coordinate projection of `digitalNetPoint b m s C`
attains every `k / b ^ m` (`k < b ^ m`) at a unique point index `i : Fin (b ^ m)`. -/
theorem existsUnique_digitalNetPoint_proj_eq_div_pow {b m s : ℕ} (hb : 1 < b)
    {C : Fin s → Matrix (Fin m) (Fin m) (ZMod b)} (j : Fin s)
    (hCj : Function.Bijective (C j).mulVec) {k : ℕ} (hk : k < b ^ m) :
    ∃! i : Fin (b ^ m), digitalNetPoint b m s C i j = (k : ℝ) / (b : ℝ) ^ m := by
  let target : Fin m → ZMod b := fun r ↦ (digit b k (m - 1 - r.val) : ZMod b)
  obtain ⟨v, hv⟩ := hCj.2 target
  refine ⟨(digitVecEquiv b m hb).symm v, ?_, ?_⟩
  · dsimp only
    rw [digitalNetPoint_apply, digitalNetCoord_eq_div_pow_iff hb hk,
      digitVec_digitVecEquiv_symm hb v]
    exact fun r ↦ congrFun hv r
  · intro i hi
    rw [digitalNetPoint_apply, digitalNetCoord_eq_div_pow_iff hb hk] at hi
    have heq : C j *ᵥ digitVec b m i.1 = C j *ᵥ v := by
      rw [hv]
      exact funext hi
    have hdig : digitVecEquiv b m hb i = v := by
      rw [digitVecEquiv_apply]
      exact hCj.1 heq
    rw [← hdig, (digitVecEquiv b m hb).symm_apply_apply]

/-- Covering statement: if `(C j).mulVec` is bijective, the `j`-th coordinate projection of
`digitalNetPoint b m s C` covers every `k / b ^ m` for `k < b ^ m`. -/
theorem exists_digitalNetPoint_proj_eq_div_pow {b m s : ℕ} (hb : 1 < b)
    {C : Fin s → Matrix (Fin m) (Fin m) (ZMod b)} (j : Fin s)
    (hCj : Function.Bijective (C j).mulVec) {k : ℕ} (hk : k < b ^ m) :
    ∃ i : Fin (b ^ m), digitalNetPoint b m s C i j = (k : ℝ) / (b : ℝ) ^ m :=
  (existsUnique_digitalNetPoint_proj_eq_div_pow hb j hCj hk).exists

/-- Exact range of a bijective coordinate projection of `digitalNetPoint b m s C`. -/
theorem range_proj_digitalNetPoint_eq {b m s : ℕ} (hb : 1 < b)
    {C : Fin s → Matrix (Fin m) (Fin m) (ZMod b)} (j : Fin s)
    (hCj : Function.Bijective (C j).mulVec) :
    Set.range (fun i ↦ digitalNetPoint b m s C i j) =
      {x : ℝ | ∃ k < b ^ m, x = (k : ℝ) / (b : ℝ) ^ m} := by
  have : NeZero b := ⟨by omega⟩
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    let v : Fin m → ZMod b := (C j) *ᵥ digitVec b m i.1
    let k := ((digitVecEquiv b m hb).symm (fun r ↦ v ⟨m - 1 - r.val, by omega⟩)).val
    refine ⟨k, ((digitVecEquiv b m hb).symm _).isLt, ?_⟩
    dsimp only
    rw [digitalNetPoint_apply, digitalNetCoord_eq_div_pow_iff hb
      ((digitVecEquiv b m hb).symm _).isLt]
    intro r
    have hidx : m - 1 - r.val < m := by omega
    have hdig := digit_sum_fin_eq (by omega : 0 < b)
      (fun t : Fin m ↦ ⟨(v ⟨m - 1 - t.val, by omega⟩).val, ZMod.val_lt _⟩)
      ⟨m - 1 - r.val, hidx⟩
    have hval : k = ∑ t : Fin m, (v ⟨m - 1 - t.val, by omega⟩).val * b ^ t.val :=
      digitVecEquiv_symm_apply b m hb _
    change v r = (digit b k (m - 1 - r.val) : ZMod b)
    rw [hval]
    have hsum_eq :
        ∑ t : Fin m, (v ⟨m - 1 - t.val, by omega⟩).val * b ^ t.val =
          ∑ t : Fin m,
            (⟨(v ⟨m - 1 - t.val, by omega⟩).val, ZMod.val_lt _⟩ : Fin b).val * b ^ t.val :=
      rfl
    rw [hsum_eq, hdig]
    have hsub : m - 1 - (m - 1 - r.val) = r.val := by omega
    have hfin : (⟨m - 1 - (m - 1 - r.val), by omega⟩ : Fin m) = r := Fin.ext hsub
    rw [hfin]
    exact (ZMod.natCast_zmod_val (v r)).symm
  · rintro ⟨k, hk, rfl⟩
    exact exists_digitalNetPoint_proj_eq_div_pow hb j hCj hk

/-- Every bijective coordinate projection of a digital net forms a `(0, m, 1)`-net. -/
theorem isTMSNet_proj_one {b m s : ℕ} (hb : 1 < b)
    {C : Fin s → Matrix (Fin m) (Fin m) (ZMod b)} (j : Fin s)
    (hCj : Function.Bijective (C j).mulVec) :
    IsTMSNet b 0 m 1 (fun i _ ↦ digitalNetPoint b m s C i j) := by
  have : NeZero b := ⟨by omega⟩
  refine (isTMSNet_iff _ _ _ _ _).mpr ⟨le_rfl, Nat.zero_le m, fun i ↦ ?_, fun a d ha hd ↦ ?_⟩
  · rw [halfOpenUnitCube_def, Set.mem_pi]
    intro _ _
    exact digitalNetCoord_mem_Ico hb (C j) i.1
  · rw [Nat.sub_zero, Fin.sum_univ_one] at hd
    set d0 := d 0
    set a0 := a 0
    have ha0 : a0 < b ^ d0 := ha 0
    classical
    rw [NumberTheory.Discrepancy.pointCount_eq_card_filter]
    have heq :
        (Finset.univ.filter fun i : Fin (b ^ m) ↦
            (fun _ : Fin 1 ↦ digitalNetPoint b m s C i j) ∈ elemInterval b 1 a d) =
      Finset.univ.filter fun i : Fin (b ^ m) ↦
        digitalNetCoord b m (C j) i.1 ∈
          Set.Ico ((a0 : ℝ) / (b : ℝ) ^ d0) (((a0 : ℝ) + 1) / (b : ℝ) ^ d0) := by
      ext i
      simp [mem_elemInterval, d0, a0]
    rw [heq]
    have hbij :
        (Finset.univ.filter fun i : Fin (b ^ m) ↦
            digitalNetCoord b m (C j) i.1 ∈
              Set.Ico ((a0 : ℝ) / (b : ℝ) ^ d0) (((a0 : ℝ) + 1) / (b : ℝ) ^ d0)).card =
          (Finset.univ.filter fun v : Fin m → ZMod b ↦
            ∀ r : Fin d0, v ⟨r.val, Nat.lt_of_lt_of_le r.isLt hd.le⟩ =
              (digit b a0 (d0 - 1 - r.val) : ZMod b)).card := by
      let e : Fin (b ^ m) ≃ (Fin m → ZMod b) :=
        (digitVecEquiv b m hb).trans (Equiv.ofBijective (C j).mulVec hCj)
      refine Finset.card_nbij e
        (fun i hi ↦ by
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          have hhi := (mem_Ico_div_pow_digitalNetCoord_iff hb hd.le ha0 (C j) i.1).mp hi
          simpa [e] using hhi)
        (fun _ _ _ _ hEq ↦ e.injective hEq)
        (fun v hv ↦ by
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hv
          refine ⟨e.symm v, ?_, e.apply_symm_apply v⟩
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
          have hmul : (C j) *ᵥ digitVec b m (e.symm v).1 = v := by
            have he := e.apply_symm_apply v
            dsimp only [e, Equiv.trans_apply, Equiv.ofBijective_apply, digitVecEquiv_apply] at he
            exact he
          exact (mem_Ico_div_pow_digitalNetCoord_iff hb hd.le ha0 (C j) (e.symm v).1).mpr
            fun r ↦ by rw [hmul]; exact hv r)
    rw [hbij]
    let eSol :
        {v : Fin m → ZMod b //
            ∀ r : Fin d0, v ⟨r.val, Nat.lt_of_lt_of_le r.isLt hd.le⟩ =
              (digit b a0 (d0 - 1 - r.val) : ZMod b)} ≃
          ({t : Fin m // d0 ≤ t.val} → ZMod b) :=
      { toFun := fun v t ↦ v.1 t.1
        invFun := fun g ↦
          ⟨fun t ↦ if ht : t.val < d0 then (digit b a0 (d0 - 1 - t.val) : ZMod b)
            else g ⟨t, Nat.not_lt.mp ht⟩, fun r ↦ by simp [r.isLt]⟩
        left_inv := fun v ↦ Subtype.ext (funext fun t ↦ by
          by_cases ht : t.val < d0
          · simp only [ht, ↓reduceDIte]
            exact (v.2 ⟨t.val, ht⟩).symm
          · simp [ht])
        right_inv := fun g ↦ funext fun t ↦ by
          have hnot : ¬ t.1.val < d0 := Nat.not_lt.mpr t.2
          simp [hnot] }
    rw [← Fintype.card_subtype, Fintype.card_congr eSol, Fintype.card_fun, ZMod.card]
    have hcompl := Fintype.card_subtype_compl (fun t : Fin m ↦ t.val < d0)
    have hlt_eq : Fintype.card {t : Fin m // t.val < d0} = d0 := by
      let eLt : {t : Fin m // t.val < d0} ≃ Fin d0 :=
        { toFun := fun t ↦ ⟨t.1.val, t.2⟩
          invFun := fun r ↦ ⟨⟨r.val, Nat.lt_of_lt_of_le r.isLt hd.le⟩, r.isLt⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [Fintype.card_congr eLt, Fintype.card_fin]
    rw [Fintype.card_fin, hlt_eq] at hcompl
    have heq_pred :
        Fintype.card {t : Fin m // d0 ≤ t.val} = Fintype.card {t : Fin m // ¬ t.val < d0} :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun t ↦ Nat.not_lt.symm)
    rw [heq_pred]
    have hzero : m - d0 = 0 := by omega
    rw [hcompl, hzero]

/-- Digitwise additive closure of digital nets in base `b > 1`. -/
theorem exists_digitalNetPoint_digitwise_add {b m s : ℕ} (hb : 1 < b)
    (C : Fin s → Matrix (Fin m) (Fin m) (ZMod b)) (i₁ i₂ : Fin (b ^ m)) :
    ∃ i₃ : Fin (b ^ m), ∀ j r,
      realDigit b (digitalNetPoint b m s C i₃ j) r =
        (realDigit b (digitalNetPoint b m s C i₁ j) r +
          realDigit b (digitalNetPoint b m s C i₂ j) r) % b := by
  let v₁ := digitVecEquiv b m hb i₁
  let v₂ := digitVecEquiv b m hb i₂
  refine ⟨(digitVecEquiv b m hb).symm (v₁ + v₂), fun j r ↦ ?_⟩
  have h1 : (digitVecEquiv b m hb).symm v₁ = i₁ := (digitVecEquiv b m hb).symm_apply_apply i₁
  have h2 : (digitVecEquiv b m hb).symm v₂ = i₂ := (digitVecEquiv b m hb).symm_apply_apply i₂
  simpa [digitalNetPoint_apply, h1, h2] using realDigit_digitalNetCoord_add hb (C j) v₁ v₂ r

/-- Concrete `(0, m, 1)`-net witness for a single permutation generator matrix in any
base `b > 1`. -/
theorem digitalNetPoint_permMatrix_zero_net {b m : ℕ} (hb : 1 < b) (σ : Equiv.Perm (Fin m)) :
    IsTMSNet b 0 m 1 (digitalNetPoint b m 1 (fun _ : Fin 1 ↦ σ.permMatrix (ZMod b))) :=
  isTMSNet_proj_one hb (C := fun _ : Fin 1 ↦ σ.permMatrix (ZMod b)) (0 : Fin 1)
    (bijective_mulVec_permMatrix σ)

/-! ### 3. Stacked Generator Matrices, One-Hot Rank, and Composite-Base Quality -/

/-- Matrix formed by stacking the first `r j` rows of each generator matrix `C j`. -/
def stackedGeneratorRows {m s : ℕ} {R : Type*} [Zero R]
    (C : Fin s → Matrix (Fin m) (Fin m) R) (r : Fin s → ℕ) :
    Matrix ((j : Fin s) × Fin (r j)) (Fin m) R :=
  Matrix.of fun p c ↦ if hk : p.2.val < m then C p.1 ⟨p.2.val, hk⟩ c else 0

/-- Definitional unfolding of `stackedGeneratorRows`. -/
theorem stackedGeneratorRows_def {m s : ℕ} {R : Type*} [Zero R]
    (C : Fin s → Matrix (Fin m) (Fin m) R) (r : Fin s → ℕ) :
    stackedGeneratorRows C r =
      Matrix.of fun p c ↦ if hk : p.2.val < m then C p.1 ⟨p.2.val, hk⟩ c else 0 := by rfl

/-- Entrywise evaluation of `stackedGeneratorRows`. -/
@[simp, grind =]
theorem stackedGeneratorRows_apply {m s : ℕ} {R : Type*} [Zero R]
    (C : Fin s → Matrix (Fin m) (Fin m) R) (r : Fin s → ℕ)
    (p : (j : Fin s) × Fin (r j)) (c : Fin m) :
    stackedGeneratorRows C r p c =
      if hk : p.2.val < m then C p.1 ⟨p.2.val, hk⟩ c else 0 := by rfl

/-- Evaluation of `stackedGeneratorRows` when the row index is strictly less than `m`. -/
theorem stackedGeneratorRows_apply_of_lt {m s : ℕ} {R : Type*} [Zero R]
    (C : Fin s → Matrix (Fin m) (Fin m) R) {r : Fin s → ℕ}
    {p : (j : Fin s) × Fin (r j)} (hp : p.2.val < m) (c : Fin m) :
    stackedGeneratorRows C r p c = C p.1 ⟨p.2.val, hp⟩ c := by
  simp [hp]

/-- Action of `stackedGeneratorRows C r` on a vector `h : Fin m → R` when `∀ j, r j ≤ m`. -/
theorem stackedGeneratorRows_mulVec_apply {m s : ℕ} {R : Type*} [Semiring R]
    (C : Fin s → Matrix (Fin m) (Fin m) R) {r : Fin s → ℕ} (hr : ∀ j, r j ≤ m)
    (h : Fin m → R) (p : (j : Fin s) × Fin (r j)) :
    (stackedGeneratorRows C r *ᵥ h) p =
      (C p.1 *ᵥ h) ⟨p.2.val, Nat.lt_of_lt_of_le p.2.isLt (hr p.1)⟩ := by
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [stackedGeneratorRows_apply_of_lt C (Nat.lt_of_lt_of_le p.2.isLt (hr p.1))]

/-- A matrix `A : Matrix (Fin k) (Fin m) R` is one-hot if every row equals a standard basis
vector `Pi.single c 1` for some column index `c : Fin m`. -/
def IsOneHotMatrix {R : Type*} [Zero R] [One R] {k m : ℕ} (A : Matrix (Fin k) (Fin m) R) : Prop :=
  ∀ i : Fin k, ∃ c : Fin m, A i = Pi.single c 1

/-- Definitional unfolding of `IsOneHotMatrix`. -/
theorem isOneHotMatrix_def {R : Type*} [Zero R] [One R] {k m : ℕ}
    (A : Matrix (Fin k) (Fin m) R) :
    IsOneHotMatrix A = (∀ i : Fin k, ∃ c : Fin m, A i = Pi.single c 1) := by rfl

/-- Every permutation matrix is one-hot. -/
theorem isOneHotMatrix_permMatrix {R : Type*} [Zero R] [One R] {m : ℕ}
    (σ : Equiv.Perm (Fin m)) : IsOneHotMatrix (σ.permMatrix R) := fun i ↦ by
  refine ⟨σ i, ?_⟩
  simp [Equiv.Perm.permMatrix]

/-- Selecting a subset of rows preserves the one-hot property. -/
theorem isOneHotMatrix_submatrix_rows {R : Type*} [Zero R] [One R] {k k' m : ℕ}
    {A : Matrix (Fin k) (Fin m) R} (hA : IsOneHotMatrix A) (f : Fin k' → Fin k) :
    IsOneHotMatrix (A.submatrix f id) := fun i' ↦ by
  obtain ⟨c, hc⟩ := hA (f i')
  refine ⟨c, ?_⟩
  ext c'
  simpa [Matrix.submatrix_apply] using congrFun hc c'

/-- Ring-rank fullness over `ZMod b`: `k ≤ m` and every right-hand side `f : Fin k → ZMod b` has
exactly `b ^ (m - k)` solutions to `A *ᵥ h = f`. -/
def IsRingRankFull {b k m : ℕ} [NeZero b] (A : Matrix (Fin k) (Fin m) (ZMod b)) : Prop :=
  k ≤ m ∧ ∀ f : Fin k → ZMod b,
    (Finset.univ.filter fun h : Fin m → ZMod b ↦ A *ᵥ h = f).card = b ^ (m - k)

/-- Definitional unfolding of `IsRingRankFull`. -/
theorem isRingRankFull_def {b k m : ℕ} [NeZero b] (A : Matrix (Fin k) (Fin m) (ZMod b)) :
    IsRingRankFull A = (k ≤ m ∧ ∀ f : Fin k → ZMod b,
      (Finset.univ.filter fun h : Fin m → ZMod b ↦ A *ᵥ h = f).card = b ^ (m - k)) := by rfl

private lemma one_ne_zero_zmod {b : ℕ} (hb : 1 < b) : (1 : ZMod b) ≠ 0 := by
  have hval : ((1 : ZMod b)).val = 1 := by
    have h1 : (1 : ZMod b) = ((1 : ℕ) : ZMod b) := Nat.cast_one.symm
    rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt hb]
  intro h
  have := congrArg ZMod.val h
  rw [hval, ZMod.val_zero] at this
  omega

/-- Over `ZMod b` (`1 < b`), a one-hot matrix with column selector `col` has full ring rank if
and only if `col` is injective. -/
theorem isRingRankFull_of_oneHot_col_iff {b k m : ℕ} [NeZero b] (hb : 1 < b)
    {A : Matrix (Fin k) (Fin m) (ZMod b)} {col : Fin k → Fin m}
    (hcol : ∀ i, A i = Pi.single (col i) 1) :
    IsRingRankFull A ↔ Function.Injective col := by
  have hmul : ∀ (h : Fin m → ZMod b) (i : Fin k), (A *ᵥ h) i = h (col i) := fun h i ↦ by
    simp [Matrix.mulVec, dotProduct, hcol i, Pi.single_apply]
  constructor
  · intro hfull i₁ i₂ hEq
    by_contra hne
    let f : Fin k → ZMod b := Pi.single i₁ 1
    have hcard := hfull.2 f
    have hemp : (Finset.univ.filter fun h : Fin m → ZMod b ↦ A *ᵥ h = f) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro h _ hh
      have h1 : h (col i₁) = f i₁ := by rw [← hmul h i₁, hh]
      have h2 : h (col i₂) = f i₂ := by rw [← hmul h i₂, hh]
      rw [hEq] at h1
      have hf1 : f i₁ = 1 := Pi.single_eq_same i₁ 1
      have hf2 : f i₂ = 0 := Pi.single_eq_of_ne (Ne.symm hne) 1
      exact one_ne_zero_zmod hb (hf1.symm.trans (h1.symm.trans (h2.trans hf2)))
    rw [hemp, Finset.card_empty] at hcard
    have hpos : 0 < b ^ (m - k) := Nat.pow_pos (by omega)
    omega
  · intro hinj
    have hkm : k ≤ m := by simpa using Fintype.card_le_of_injective col hinj
    refine ⟨hkm, fun f ↦ ?_⟩
    classical
    let eCol : Fin k ≃ Set.range col := Equiv.ofInjective col hinj
    have heCol_symm : ∀ (i : Fin k) (hi : col i ∈ Set.range col), eCol.symm ⟨col i, hi⟩ = i :=
      fun i _ ↦ eCol.symm_apply_apply i
    let eSol : {h : Fin m → ZMod b // A *ᵥ h = f} ≃
        ({c : Fin m // c ∉ Set.range col} → ZMod b) :=
      { toFun := fun h c ↦ h.1 c.1
        invFun := fun g ↦
          ⟨fun c ↦ if hc : c ∈ Set.range col then f (eCol.symm ⟨c, hc⟩) else g ⟨c, hc⟩, by
            ext i
            rw [hmul]
            have hi : col i ∈ Set.range col := ⟨i, rfl⟩
            rw [dite_eq_left hi, heCol_symm i hi]⟩
        left_inv := fun h ↦ Subtype.ext (funext fun c ↦ by
          by_cases hc : c ∈ Set.range col
          · simp only [hc, ↓reduceDIte]
            obtain ⟨i, rfl⟩ := hc
            rw [heCol_symm i ⟨i, rfl⟩, ← hmul h.1 i, h.2]
          · simp [hc])
        right_inv := fun g ↦ funext fun c ↦ by simp [c.2] }
    rw [← Fintype.card_subtype, Fintype.card_congr eSol, Fintype.card_fun, ZMod.card]
    congr 1
    have hcard_range : Fintype.card (Set.range col) = k := by
      rw [← Fintype.card_congr eCol, Fintype.card_fin]
    have hcompl := Fintype.card_subtype_compl (fun c : Fin m ↦ c ∈ Set.range col)
    rw [Fintype.card_fin] at hcompl
    change Fintype.card {c : Fin m // c ∉ Set.range col} = m - Fintype.card (Set.range col)
      at hcompl
    rw [hcompl, hcard_range]

/-- Over `ZMod b` (`1 < b`), a one-hot matrix has full ring rank iff its rows are pairwise
distinct. -/
theorem isRingRankFull_of_oneHot_iff {b k m : ℕ} [NeZero b] (hb : 1 < b)
    {A : Matrix (Fin k) (Fin m) (ZMod b)} (hA : IsOneHotMatrix A) :
    IsRingRankFull A ↔ Function.Injective A.row := by
  choose col hcol using hA
  have hinj_iff : Function.Injective col ↔ Function.Injective A.row := by
    refine ⟨fun hcol_inj i₁ i₂ hEq ↦ hcol_inj ?_, fun hrow i₁ i₂ hEq ↦ hrow ?_⟩
    · have hsingle :
          (Pi.single (col i₁) (1 : ZMod b) : Fin m → ZMod b) = Pi.single (col i₂) 1 := by
        rw [← hcol i₁, ← hcol i₂]
        exact hEq
      by_contra hne
      have hval := congrFun hsingle (col i₁)
      rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at hval
      exact one_ne_zero_zmod hb hval
    · change A i₁ = A i₂
      rw [hcol i₁, hcol i₂, hEq]
  exact (isRingRankFull_of_oneHot_col_iff hb hcol).trans hinj_iff

/-- Distinct-row prefix criterion `HasDistinctRowPrefix C ρ`: `ρ ≤ m` and every choice of prefix
row counts `r : Fin s → ℕ` summing to `ρ` (with `r j ≤ m`) has pairwise distinct rows in
`stackedGeneratorRows C r`. -/
def HasDistinctRowPrefix {m s : ℕ} {R : Type*} [Zero R]
    (C : Fin s → Matrix (Fin m) (Fin m) R) (ρ : ℕ) : Prop :=
  ρ ≤ m ∧ ∀ r : Fin s → ℕ, (∀ j, r j ≤ m) → ∑ j, r j = ρ →
    Function.Injective (stackedGeneratorRows C r).row

/-- Definitional unfolding of `HasDistinctRowPrefix`. -/
theorem hasDistinctRowPrefix_def {m s : ℕ} {R : Type*} [Zero R]
    (C : Fin s → Matrix (Fin m) (Fin m) R) (ρ : ℕ) :
    HasDistinctRowPrefix C ρ =
      (ρ ≤ m ∧ ∀ r : Fin s → ℕ, (∀ j, r j ≤ m) → ∑ j, r j = ρ →
        Function.Injective (stackedGeneratorRows C r).row) := by rfl

/-- `HasDistinctRowPrefix C 0` holds unconditionally. -/
theorem hasDistinctRowPrefix_zero {m s : ℕ} {R : Type*} [Zero R]
    (C : Fin s → Matrix (Fin m) (Fin m) R) : HasDistinctRowPrefix C 0 := by
  refine ⟨Nat.zero_le m, fun r _ hsum p₁ _ _ ↦ ?_⟩
  have hp0 : r p₁.1 = 0 := by
    have := Finset.single_le_sum (f := r) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p₁.1)
    omega
  exact False.elim (Nat.not_lt_zero p₁.2.val (hp0 ▸ p₁.2.isLt))

private lemma exists_extend_rowCounts {s m ρ : ℕ} (hs : 1 ≤ s) (hρ : ρ ≤ m)
    {k : Fin s → ℕ} (hsum : ∑ j, k j ≤ ρ) :
    ∃ r : Fin s → ℕ, (∀ j, k j ≤ r j) ∧ (∀ j, r j ≤ m) ∧ ∑ j, r j = ρ := by
  let j₀ : Fin s := ⟨0, hs⟩
  refine ⟨Function.update k j₀ (k j₀ + (ρ - ∑ j, k j)), ?_, ?_, ?_⟩
  · intro j
    by_cases hj : j = j₀
    · subst hj; simp
    · simp [Function.update_of_ne hj]
  · intro j
    by_cases hj : j = j₀
    · subst hj
      simp only [Function.update_self]
      have hle := Finset.single_le_sum (f := k) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j₀)
      omega
    · simp only [Function.update_of_ne hj]
      exact (Finset.single_le_sum (f := k) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans
        (hsum.trans hρ)
  · rw [Finset.sum_update_of_mem (Finset.mem_univ j₀), Finset.sdiff_singleton_eq_erase]
    have hsplit := Finset.add_sum_erase Finset.univ k (Finset.mem_univ j₀)
    omega

/-- Downward monotonicity of `HasDistinctRowPrefix` when `1 ≤ s`. -/
theorem hasDistinctRowPrefix_of_le {m s ρ' ρ : ℕ} {R : Type*} [Zero R] (hs : 1 ≤ s)
    {C : Fin s → Matrix (Fin m) (Fin m) R} (hρ : ρ' ≤ ρ)
    (h : HasDistinctRowPrefix C ρ) : HasDistinctRowPrefix C ρ' := by
  refine ⟨hρ.trans h.1, fun k hk hsum ↦ ?_⟩
  obtain ⟨r, hkr, hr_le, hr_sum⟩ := exists_extend_rowCounts hs h.1 (hsum.trans_le hρ)
  have hinj_r := h.2 r hr_le hr_sum
  let f : ((j : Fin s) × Fin (k j)) → ((j : Fin s) × Fin (r j)) :=
    fun ⟨j, c⟩ ↦ ⟨j, Fin.castLE (hkr j) c⟩
  have hf_inj : Function.Injective f := by
    rintro ⟨j₁, c₁⟩ ⟨j₂, c₂⟩ hEq
    have hj : j₁ = j₂ := (Sigma.ext_iff.mp hEq).1
    subst hj
    have hc := (Sigma.ext_iff.mp hEq).2
    dsimp only [f] at hc
    have hcast : Fin.castLE (hkr j₁) c₁ = Fin.castLE (hkr j₁) c₂ := eq_of_heq hc
    have hc' : c₁ = c₂ := Fin.castLE_injective (hkr j₁) hcast
    subst hc'
    rfl
  have hrow_eq : (stackedGeneratorRows C k).row = (stackedGeneratorRows C r).row ∘ f := by
    ext p t
    simp [f, stackedGeneratorRows_apply]
  rw [hrow_eq]
  exact hinj_r.comp hf_inj

/-- Maximal `ρ ≤ m` satisfying `HasDistinctRowPrefix C ρ`. -/
noncomputable def distinctRowCriterion {m s : ℕ} {R : Type*} [Zero R]
    (C : Fin s → Matrix (Fin m) (Fin m) R) : ℕ :=
  sSup {ρ : ℕ | HasDistinctRowPrefix C ρ}

/-- Definitional unfolding of `distinctRowCriterion`. -/
theorem distinctRowCriterion_def {m s : ℕ} {R : Type*} [Zero R]
    (C : Fin s → Matrix (Fin m) (Fin m) R) :
    distinctRowCriterion C = sSup {ρ : ℕ | HasDistinctRowPrefix C ρ} := by rfl

/-- `distinctRowCriterion C ≤ m`. -/
theorem distinctRowCriterion_le {m s : ℕ} {R : Type*} [Zero R]
    (C : Fin s → Matrix (Fin m) (Fin m) R) : distinctRowCriterion C ≤ m := by
  rw [distinctRowCriterion_def]
  exact csSup_le (s := {ρ : ℕ | HasDistinctRowPrefix C ρ})
    ⟨0, hasDistinctRowPrefix_zero C⟩ fun ρ hρ ↦ hρ.1

/-- `distinctRowCriterion C` itself satisfies `HasDistinctRowPrefix`. -/
theorem hasDistinctRowPrefix_distinctRowCriterion {m s : ℕ} {R : Type*} [Zero R]
    (C : Fin s → Matrix (Fin m) (Fin m) R) :
    HasDistinctRowPrefix C (distinctRowCriterion C) := by
  rw [distinctRowCriterion_def]
  exact Nat.sSup_mem (s := {ρ : ℕ | HasDistinctRowPrefix C ρ})
    ⟨0, hasDistinctRowPrefix_zero C⟩ ⟨m, fun _ hρ ↦ hρ.1⟩

/-- Any `ρ` satisfying `HasDistinctRowPrefix C ρ` is at most `distinctRowCriterion C`. -/
theorem le_distinctRowCriterion_of_hasDistinctRowPrefix {m s ρ : ℕ} {R : Type*} [Zero R]
    {C : Fin s → Matrix (Fin m) (Fin m) R} (h : HasDistinctRowPrefix C ρ) :
    ρ ≤ distinctRowCriterion C := by
  rw [distinctRowCriterion_def]
  exact le_csSup (s := {ρ : ℕ | HasDistinctRowPrefix C ρ}) ⟨m, fun _ hρ ↦ hρ.1⟩ h

/-- For `1 ≤ s`, `HasDistinctRowPrefix C ρ` holds if and only if `ρ ≤ distinctRowCriterion C`. -/
theorem hasDistinctRowPrefix_iff_le_distinctRowCriterion {m s : ℕ} {R : Type*} [Zero R]
    (hs : 1 ≤ s) (C : Fin s → Matrix (Fin m) (Fin m) R) (ρ : ℕ) :
    HasDistinctRowPrefix C ρ ↔ ρ ≤ distinctRowCriterion C :=
  ⟨le_distinctRowCriterion_of_hasDistinctRowPrefix,
    fun hle ↦ hasDistinctRowPrefix_of_le hs hle (hasDistinctRowPrefix_distinctRowCriterion C)⟩

private lemma isLinearIndepRows_imp_hasDistinctRowPrefix_of_le {m s ρ : ℕ} {R : Type*}
    [Semiring R] [Nontrivial R] {C : Fin s → Matrix (Fin m) (Fin m) R} (hρ : ρ ≤ m)
    (h : IsLinearIndepRows C ρ) : HasDistinctRowPrefix C ρ := by
  refine ⟨hρ, fun r hr hsum p₁ p₂ hrow ↦ ?_⟩
  obtain ⟨hdv, hli⟩ := h r hsum
  have hrow' :
      (fun c : Fin m ↦ C p₁.1 ⟨p₁.2.1, Nat.lt_of_lt_of_le p₁.2.2 (hdv p₁.1)⟩ c) =
        (fun c : Fin m ↦ C p₂.1 ⟨p₂.2.1, Nat.lt_of_lt_of_le p₂.2.2 (hdv p₂.1)⟩ c) := by
    ext c
    have hc := congrFun hrow c
    simp only [Matrix.row_apply] at hc
    rwa [stackedGeneratorRows_apply_of_lt C (Nat.lt_of_lt_of_le p₁.2.2 (hr p₁.1)),
      stackedGeneratorRows_apply_of_lt C (Nat.lt_of_lt_of_le p₂.2.2 (hr p₂.1))] at hc
  exact hli.injective hrow'

/-- Linear independence of prefix rows implies pairwise row distinctness when `1 ≤ s` over any
nontrivial semiring `R`. -/
theorem IsLinearIndepRows.hasDistinctRowPrefix {m s ρ : ℕ} {R : Type*} [Semiring R] [Nontrivial R]
    (hs : 1 ≤ s) {C : Fin s → Matrix (Fin m) (Fin m) R} (h : IsLinearIndepRows C ρ) :
    HasDistinctRowPrefix C ρ :=
  isLinearIndepRows_imp_hasDistinctRowPrefix_of_le (h.le_dim hs) h

/-- For any generating matrix family over a nontrivial semiring `R`,
`linearIndepParam C ≤ distinctRowCriterion C`. -/
theorem linearIndepParam_le_distinctRowCriterion {m s : ℕ} {R : Type*} [Semiring R] [Nontrivial R]
    (C : Fin s → Matrix (Fin m) (Fin m) R) :
    linearIndepParam C ≤ distinctRowCriterion C := by
  have hne : {d : ℕ | d ≤ m ∧ IsLinearIndepRows C d}.Nonempty :=
    ⟨0, Nat.zero_le m, isLinearIndepRows_zero C⟩
  have hbdd : BddAbove {d : ℕ | d ≤ m ∧ IsLinearIndepRows C d} := ⟨m, fun _ h ↦ h.1⟩
  have hmem := Nat.sSup_mem hne hbdd
  rw [← linearIndepParam_def C] at hmem
  exact le_distinctRowCriterion_of_hasDistinctRowPrefix
    (isLinearIndepRows_imp_hasDistinctRowPrefix_of_le hmem.1 hmem.2)

private lemma isOneHotMatrix_stackedReindex {m s : ℕ} {R : Type*} [Zero R] [One R]
    {C : Fin s → Matrix (Fin m) (Fin m) R} (hC : ∀ j, IsOneHotMatrix (C j))
    {r : Fin s → ℕ} (hr : ∀ j, r j ≤ m) (e : ((j : Fin s) × Fin (r j)) ≃ Fin (∑ j, r j)) :
    IsOneHotMatrix ((stackedGeneratorRows C r).submatrix e.symm id) := by
  intro i
  set p := e.symm i
  obtain ⟨c, hc⟩ := hC p.1 ⟨p.2.val, Nat.lt_of_lt_of_le p.2.isLt (hr p.1)⟩
  refine ⟨c, ?_⟩
  ext c'
  simp only [Matrix.submatrix_apply, id_eq]
  rw [stackedGeneratorRows_apply_of_lt C (Nat.lt_of_lt_of_le p.2.isLt (hr p.1))]
  exact congrFun hc c'

/-- Over a prime field `ZMod b` (`1 ≤ s`), `IsLinearIndepRows` and `HasDistinctRowPrefix` coincide
for binary one-hot generator matrices. -/
theorem isLinearIndepRows_iff_hasDistinctRowPrefix_of_oneHot {b m s ρ : ℕ} [Fact b.Prime]
    (hs : 1 ≤ s) {C : Fin s → Matrix (Fin m) (Fin m) (ZMod b)}
    (hC : ∀ j, IsOneHotMatrix (C j)) :
    IsLinearIndepRows C ρ ↔ HasDistinctRowPrefix C ρ := by
  refine ⟨fun h ↦ h.hasDistinctRowPrefix hs, fun hdist ↦ ?_⟩
  intro r hsum
  have hr : ∀ j, r j ≤ m := fun j ↦
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans
      (hsum.symm ▸ hdist.1)
  refine ⟨hr, ?_⟩
  have hinj := hdist.2 r hr hsum
  let e : ((j : Fin s) × Fin (r j)) ≃ Fin (∑ j, r j) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma])
  let A : Matrix (Fin (∑ j, r j)) (Fin m) (ZMod b) :=
    (stackedGeneratorRows C r).submatrix e.symm id
  have hA_oneHot : IsOneHotMatrix A := isOneHotMatrix_stackedReindex hC hr e
  choose col hcol using hA_oneHot
  have hinj_col : Function.Injective col := by
    intro i₁ i₂ hEq
    have hA_row : A.row i₁ = A.row i₂ := by
      change A i₁ = A i₂
      rw [hcol i₁, hcol i₂, hEq]
    exact e.symm.injective (hinj hA_row)
  have hli_A : LinearIndependent (ZMod b) A.row := by
    have hfun : A.row = (fun c : Fin m ↦ Pi.single c (1 : ZMod b)) ∘ col := by
      ext i c
      exact congrFun (hcol i) c
    rw [hfun]
    exact (Pi.linearIndependent_single_one (Fin m) (ZMod b)).comp col hinj_col
  have hrow_eq :
      (fun p : (j : Fin s) × Fin (r j) ↦
          fun c : Fin m ↦ C p.1 ⟨p.2.1, Nat.lt_of_lt_of_le p.2.2 (hr p.1)⟩ c) =
        A.row ∘ e := by
    ext p c
    simp only [Function.comp_apply, A, Matrix.row_apply, Matrix.submatrix_apply, id_eq,
      e.symm_apply_apply]
    exact (stackedGeneratorRows_apply_of_lt C (Nat.lt_of_lt_of_le p.2.2 (hr p.1)) c).symm
  rw [hrow_eq]
  exact hli_A.comp e e.injective

/-- Over a prime field `ZMod b`, `linearIndepParam C = distinctRowCriterion C` for one-hot
generator matrices. -/
theorem linearIndepParam_eq_distinctRowCriterion_of_oneHot {b m s : ℕ} [Fact b.Prime]
    {C : Fin s → Matrix (Fin m) (Fin m) (ZMod b)} (hC : ∀ j, IsOneHotMatrix (C j)) :
    linearIndepParam C = distinctRowCriterion C := by
  by_cases hs : 1 ≤ s
  · have hset : {d : ℕ | d ≤ m ∧ IsLinearIndepRows C d} = {ρ : ℕ | HasDistinctRowPrefix C ρ} := by
      ext ρ
      simp only [Set.mem_ofPred_eq, isLinearIndepRows_iff_hasDistinctRowPrefix_of_oneHot hs hC]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩
    rw [linearIndepParam_def, distinctRowCriterion_def, hset]
  · have hs0 : s = 0 := by omega
    subst hs0
    have hset1 : {d : ℕ | d ≤ m ∧ IsLinearIndepRows C d} = {d : ℕ | d ≤ m} := by
      ext d
      simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
      intro _ dv hsum
      have : d = 0 := by simpa using hsum.symm
      subst this
      exact ⟨fun j ↦ Fin.elim0 j, linearIndependent_empty_type⟩
    have hset2 : {ρ : ℕ | HasDistinctRowPrefix C ρ} = {ρ : ℕ | ρ ≤ m} := by
      ext ρ
      simp only [Set.mem_ofPred_eq, hasDistinctRowPrefix_def, and_iff_left_iff_imp]
      intro _ r _ hsum
      have : ρ = 0 := by simpa using hsum.symm
      subst this
      exact fun p ↦ Fin.elim0 p.1
    rw [linearIndepParam_def, distinctRowCriterion_def, hset1, hset2]

private noncomputable def elemIntervalRhs {b s : ℕ} (a d : Fin s → ℕ) :
    ((j : Fin s) × Fin (d j)) → ZMod b :=
  fun p ↦ (digit b (a p.1) (d p.1 - 1 - p.2.val) : ZMod b)

private lemma pointCount_digitalNetPoint_eq_card_filter {b m s : ℕ} [NeZero b] (hb : 1 < b)
    (C : Fin s → Matrix (Fin m) (Fin m) (ZMod b)) {a d : Fin s → ℕ}
    (ha : ∀ j, a j < b ^ d j) (hd : ∀ j, d j ≤ m) :
    NumberTheory.Discrepancy.pointCount (digitalNetPoint b m s C) (elemInterval b s a d) =
      (Finset.univ.filter fun v : Fin m → ZMod b ↦
        stackedGeneratorRows C d *ᵥ v = elemIntervalRhs a d).card := by
  classical
  rw [NumberTheory.Discrepancy.pointCount_eq_card_filter]
  refine Finset.card_nbij (fun i ↦ digitVecEquiv b m hb i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rw [mem_elemInterval] at hi
    ext p
    have hip := hi p.1
    rw [digitalNetPoint_apply] at hip
    rw [digitVecEquiv_apply, stackedGeneratorRows_mulVec_apply C hd]
    exact (mem_Ico_div_pow_digitalNetCoord_iff hb (hd p.1) (ha p.1) (C p.1) i.1).mp hip p.2
  · intro i₁ _ i₂ _ hEq
    exact (digitVecEquiv b m hb).injective hEq
  · intro v hv
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    refine ⟨(digitVecEquiv b m hb).symm v, ?_, (digitVecEquiv b m hb).apply_symm_apply v⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, mem_elemInterval,
      digitalNetPoint_apply]
    intro j
    refine (mem_Ico_div_pow_digitalNetCoord_iff hb (hd j) (ha j) (C j) _).mpr fun r ↦ ?_
    rw [digitVec_digitVecEquiv_symm hb v]
    have hrow := congrFun hv ⟨j, r⟩
    rwa [stackedGeneratorRows_mulVec_apply C hd] at hrow

private lemma exists_nat_of_elemIntervalRhs {b s : ℕ} (hb : 1 < b) (d : Fin s → ℕ)
    (f : ((j : Fin s) × Fin (d j)) → ZMod b) :
    ∃ a : Fin s → ℕ, (∀ j, a j < b ^ d j) ∧ elemIntervalRhs a d = f := by
  have : NeZero b := ⟨by omega⟩
  let a : Fin s → ℕ := fun j ↦
    ∑ t ∈ Finset.range (d j),
      (if ht : t < d j then (f ⟨j, ⟨d j - 1 - t, by omega⟩⟩).val else 0) * b ^ t
  refine ⟨a, fun j ↦ sum_lt_pow_of_digits_lt (by omega) fun t ht ↦ by
    simp only [ht, ↓reduceDIte]; exact ZMod.val_lt _, ?_⟩
  ext ⟨j, r⟩
  simp only [elemIntervalRhs]
  have hidx : d j - 1 - r.val < d j := by omega
  have hdig := digit_sum_mul_pow (by omega : 0 < b) (m := d j)
    (g := fun t ↦ if ht : t < d j then (f ⟨j, ⟨d j - 1 - t, by omega⟩⟩).val else 0)
    (fun t ht ↦ by simp only [ht, ↓reduceDIte]; exact ZMod.val_lt _) hidx
  change (digit b (a j) (d j - 1 - r.val) : ZMod b) = f ⟨j, r⟩
  rw [hdig, dite_eq_left hidx]
  have hsub : d j - 1 - (d j - 1 - r.val) = r.val := by omega
  have hfin : (⟨d j - 1 - (d j - 1 - r.val), by omega⟩ : Fin (d j)) = r := Fin.ext hsub
  rw [hfin, ZMod.natCast_zmod_val]

/-- Composite-base one-hot theorem: for ANY integer base `b > 1` (prime or composite), `1 ≤ s`,
and binary one-hot generator matrices `C`, `digitalNetPoint b m s C` is an
`(m - distinctRowCriterion C, m, s)`-net. -/
theorem isTMSNet_oneHot_composite {b m s : ℕ} (hb : 1 < b) (hs : 1 ≤ s)
    {C : Fin s → Matrix (Fin m) (Fin m) (ZMod b)} (hC : ∀ j, IsOneHotMatrix (C j)) :
    IsTMSNet b (m - distinctRowCriterion C) m s (digitalNetPoint b m s C) := by
  have : NeZero b := ⟨by omega⟩
  refine (isTMSNet_iff _ _ _ _ _).mpr
    ⟨hs, Nat.sub_le m _, digitalNetPoint_mem_halfOpenUnitCube C, fun a d ha hd ↦ ?_⟩
  have hsub : m - (m - distinctRowCriterion C) = distinctRowCriterion C :=
    Nat.sub_sub_self (distinctRowCriterion_le C)
  rw [hsub] at hd
  have hd_le : ∀ j, d j ≤ m := fun j ↦
    (Finset.single_le_sum (f := d) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans
      (hd.le.trans (distinctRowCriterion_le C))
  have hdist := hasDistinctRowPrefix_distinctRowCriterion C
  have hinj_row : Function.Injective (stackedGeneratorRows C d).row :=
    hdist.2 d hd_le hd
  let e : ((j : Fin s) × Fin (d j)) ≃ Fin (∑ j, d j) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma])
  let A : Matrix (Fin (∑ j, d j)) (Fin m) (ZMod b) :=
    (stackedGeneratorRows C d).submatrix e.symm id
  have hA_oneHot : IsOneHotMatrix A := isOneHotMatrix_stackedReindex hC hd_le e
  have hinj_A : Function.Injective A.row := by
    have hrow : A.row = (stackedGeneratorRows C d).row ∘ e.symm := rfl
    rw [hrow]
    exact hinj_row.comp e.symm.injective
  have hfull : IsRingRankFull A := (isRingRankFull_of_oneHot_iff hb hA_oneHot).mpr hinj_A
  rw [pointCount_digitalNetPoint_eq_card_filter hb C ha hd_le]
  have hfilter_eq :
      (Finset.univ.filter fun v : Fin m → ZMod b ↦
          stackedGeneratorRows C d *ᵥ v = elemIntervalRhs a d) =
        Finset.univ.filter fun v : Fin m → ZMod b ↦
          A *ᵥ v = elemIntervalRhs a d ∘ e.symm := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hv
      ext i
      simpa [A, Matrix.mulVec, dotProduct, Matrix.submatrix_apply] using congrFun hv (e.symm i)
    · intro hv
      ext p
      have := congrFun hv (e p)
      simpa [A, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, e.symm_apply_apply] using this
  rw [hfilter_eq, hfull.2 (elemIntervalRhs a d ∘ e.symm), hd]

/-- Complete characterization of `(t, m, s)`-nets for binary one-hot generator matrices in
arbitrary base `b > 1` (`1 ≤ s`). -/
theorem isTMSNet_oneHot_composite_iff {b t m s : ℕ} (hb : 1 < b) (hs : 1 ≤ s)
    {C : Fin s → Matrix (Fin m) (Fin m) (ZMod b)} (hC : ∀ j, IsOneHotMatrix (C j)) :
    IsTMSNet b t m s (digitalNetPoint b m s C) ↔ m - distinctRowCriterion C ≤ t ∧ t ≤ m := by
  have : NeZero b := ⟨by omega⟩
  constructor
  · intro hnet
    refine ⟨?_, hnet.le⟩
    suffices hdist : HasDistinctRowPrefix C (m - t) by
      have hle := le_distinctRowCriterion_of_hasDistinctRowPrefix hdist
      omega
    refine ⟨Nat.sub_le m t, fun d hd hsum p₁ p₂ hrow ↦ ?_⟩
    by_contra hne
    let f : ((j : Fin s) × Fin (d j)) → ZMod b := fun p ↦ if p = p₁ then 1 else 0
    obtain ⟨a, ha, ha_rhs⟩ := exists_nat_of_elemIntervalRhs hb d f
    have hcnt := hnet.pointCount_elemInterval ha hsum
    rw [pointCount_digitalNetPoint_eq_card_filter hb C ha hd, ha_rhs] at hcnt
    have hpos : 0 < (Finset.univ.filter fun v : Fin m → ZMod b ↦
        stackedGeneratorRows C d *ᵥ v = f).card := by
      rw [hcnt]
      exact Nat.pow_pos (by omega)
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_filter] at hv
    have h1 : (stackedGeneratorRows C d *ᵥ v) p₁ = 1 := by rw [hv.2]; simp [f]
    have h2 : (stackedGeneratorRows C d *ᵥ v) p₂ = 0 := by rw [hv.2]; simp [f, Ne.symm hne]
    have hsame : (stackedGeneratorRows C d *ᵥ v) p₁ = (stackedGeneratorRows C d *ᵥ v) p₂ := by
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have := congrFun hrow c
      change stackedGeneratorRows C d p₁ c = stackedGeneratorRows C d p₂ c at this
      rw [this]
    exact one_ne_zero_zmod hb (h1.symm.trans (hsame.trans h2))
  · rintro ⟨ht_ge, ht_le⟩
    exact (isTMSNet_oneHot_composite hb hs hC).mono hb ht_ge ht_le

/-- Exact optimal quality formula `minQualityParam = m - distinctRowCriterion C` for one-hot
digital nets in any base `b > 1` (`1 ≤ s`). -/
theorem minQualityParam_oneHot_composite_eq {b m s : ℕ} (hb : 1 < b) (hs : 1 ≤ s)
    {C : Fin s → Matrix (Fin m) (Fin m) (ZMod b)} (hC : ∀ j, IsOneHotMatrix (C j)) :
    minQualityParam b m s (digitalNetPoint b m s C) = m - distinctRowCriterion C := by
  refine minQualityParam_eq_of_isTMSNet (isTMSNet_oneHot_composite hb hs hC) fun t' ht' hnet ↦ ?_
  have hle := ((isTMSNet_oneHot_composite_iff hb hs hC).mp hnet).1
  omega

/-! ### 4. Composite-Base Witnesses over `ZMod 6` -/

/-- Canonical 2D one-hot generator matrices over the composite ring `ZMod 6`: the `2 × 2`
identity matrix and anti-diagonal matrix. -/
def compositeZMod6OneHotMatrices : Fin 2 → Matrix (Fin 2) (Fin 2) (ZMod 6)
  | ⟨0, _⟩ => Matrix.of fun i r ↦ if i = r then 1 else 0
  | ⟨1, _⟩ => Matrix.of fun i r ↦ if i.1 + r.1 = 1 then 1 else 0

/-- Definitional unfolding of `compositeZMod6OneHotMatrices`. -/
theorem compositeZMod6OneHotMatrices_def :
    compositeZMod6OneHotMatrices = fun j ↦ match j with
      | ⟨0, _⟩ => Matrix.of fun i r ↦ if i = r then 1 else 0
      | ⟨1, _⟩ => Matrix.of fun i r ↦ if i.1 + r.1 = 1 then 1 else 0 := by rfl

private lemma one_ne_zero_zmod6 : (1 : ZMod 6) ≠ 0 := by decide

/-- Composite-base positive witness: over `ZMod 6`, `compositeZMod6OneHotMatrices` is one-hot,
has `distinctRowCriterion = 2`, and generates a strict `(0, 2, 2)`-net in base `6`. -/
theorem compositeZMod6_strictWitness :
    (∀ j, IsOneHotMatrix (compositeZMod6OneHotMatrices j)) ∧
      distinctRowCriterion compositeZMod6OneHotMatrices = 2 ∧
      IsStrictTMSNet 6 0 2 2 (digitalNetPoint 6 2 2 compositeZMod6OneHotMatrices) := by
  have hOH : ∀ j, IsOneHotMatrix (compositeZMod6OneHotMatrices j) := by
    intro j i
    fin_cases j <;> fin_cases i
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
  have hdist : HasDistinctRowPrefix compositeZMod6OneHotMatrices 2 := by
    refine ⟨le_rfl, fun r hr hsum p₁ p₂ hrow ↦ ?_⟩
    rcases p₁ with ⟨j₁, ⟨a, ha⟩⟩
    rcases p₂ with ⟨j₂, ⟨b, hb⟩⟩
    have h0 : r 0 ≤ 2 := hr 0
    have h1 : r 1 ≤ 2 := hr 1
    rw [Fin.sum_univ_two] at hsum
    have hev : ∀ c : Fin 2,
        stackedGeneratorRows compositeZMod6OneHotMatrices r ⟨j₁, ⟨a, ha⟩⟩ c =
          stackedGeneratorRows compositeZMod6OneHotMatrices r ⟨j₂, ⟨b, hb⟩⟩ c :=
      fun c ↦ congrFun hrow c
    have hj1 : j₁ = 0 ∨ j₁ = 1 := by fin_cases j₁ <;> [exact Or.inl rfl; exact Or.inr rfl]
    have hj2 : j₂ = 0 ∨ j₂ = 1 := by fin_cases j₂ <;> [exact Or.inl rfl; exact Or.inr rfl]
    rcases hj1 with rfl | rfl <;> rcases hj2 with rfl | rfl
    · have ha' : a = 0 ∨ a = 1 := by omega
      have hb' : b = 0 ∨ b = 1 := by omega
      rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
      · rfl
      · have hbad : (1 : ZMod 6) = 0 := by
          simpa [stackedGeneratorRows_apply, compositeZMod6OneHotMatrices] using hev 0
        exact False.elim (one_ne_zero_zmod6 hbad)
      · have hbad : (1 : ZMod 6) = 0 := by
          simpa [stackedGeneratorRows_apply, compositeZMod6OneHotMatrices] using (hev 0).symm
        exact False.elim (one_ne_zero_zmod6 hbad)
      · rfl
    · have ha' : a = 0 ∨ a = 1 := by omega
      have hb' : b = 0 ∨ b = 1 := by omega
      rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
      · have hbad : (1 : ZMod 6) = 0 := by
          simpa [stackedGeneratorRows_apply, compositeZMod6OneHotMatrices] using hev 0
        exact False.elim (one_ne_zero_zmod6 hbad)
      · omega
      · omega
      · have hbad : (1 : ZMod 6) = 0 := by
          simpa [stackedGeneratorRows_apply, compositeZMod6OneHotMatrices] using (hev 0).symm
        exact False.elim (one_ne_zero_zmod6 hbad)
    · have ha' : a = 0 ∨ a = 1 := by omega
      have hb' : b = 0 ∨ b = 1 := by omega
      rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
      · have hbad : (1 : ZMod 6) = 0 := by
          simpa [stackedGeneratorRows_apply, compositeZMod6OneHotMatrices] using (hev 0).symm
        exact False.elim (one_ne_zero_zmod6 hbad)
      · omega
      · omega
      · have hbad : (1 : ZMod 6) = 0 := by
          simpa [stackedGeneratorRows_apply, compositeZMod6OneHotMatrices] using hev 0
        exact False.elim (one_ne_zero_zmod6 hbad)
    · have ha' : a = 0 ∨ a = 1 := by omega
      have hb' : b = 0 ∨ b = 1 := by omega
      rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
      · rfl
      · have hbad : (1 : ZMod 6) = 0 := by
          simpa [stackedGeneratorRows_apply, compositeZMod6OneHotMatrices] using hev 1
        exact False.elim (one_ne_zero_zmod6 hbad)
      · have hbad : (1 : ZMod 6) = 0 := by
          simpa [stackedGeneratorRows_apply, compositeZMod6OneHotMatrices] using (hev 1).symm
        exact False.elim (one_ne_zero_zmod6 hbad)
      · rfl
  have hcrit : distinctRowCriterion compositeZMod6OneHotMatrices = 2 :=
    le_antisymm (distinctRowCriterion_le _) (le_distinctRowCriterion_of_hasDistinctRowPrefix hdist)
  have hmin : minQualityParam 6 2 2 (digitalNetPoint 6 2 2 compositeZMod6OneHotMatrices) = 0 := by
    rw [minQualityParam_oneHot_composite_eq (by decide) (by decide) hOH, hcrit]
  exact ⟨hOH, hcrit, (isStrictTMSNet_iff_minQualityParam_eq (by decide) (by decide)
    (digitalNetPoint_mem_halfOpenUnitCube _)).2 hmin⟩

/-- Composite-base strict `t = 1` witness: pairing two copies of the `2 × 2` identity over
`ZMod 6` yields `distinctRowCriterion = 1`, `IsStrictTMSNet 6 1 2 2`, and fails
`IsTMSNet 6 0 2 2`. -/
theorem compositeZMod6_identical_strictWitness :
    distinctRowCriterion (fun _ : Fin 2 ↦ (1 : Matrix (Fin 2) (Fin 2) (ZMod 6))) = 1 ∧
      IsStrictTMSNet 6 1 2 2
        (digitalNetPoint 6 2 2 (fun _ : Fin 2 ↦ (1 : Matrix (Fin 2) (Fin 2) (ZMod 6)))) ∧
      ¬ IsTMSNet 6 0 2 2
        (digitalNetPoint 6 2 2 (fun _ : Fin 2 ↦ (1 : Matrix (Fin 2) (Fin 2) (ZMod 6)))) := by
  let C : Fin 2 → Matrix (Fin 2) (Fin 2) (ZMod 6) := fun _ ↦ 1
  have hOH : ∀ j, IsOneHotMatrix (C j) := fun _ i ↦ by
    refine ⟨i, ?_⟩
    ext c
    simp [C, Matrix.one_apply, Pi.single_apply, eq_comm]
  have hnot2 : ¬ HasDistinctRowPrefix C 2 := by
    intro h2
    let r : Fin 2 → ℕ := ![1, 1]
    have hr : ∀ j, r j ≤ 2 := fun j ↦ by fin_cases j <;> decide
    have hsum : ∑ j, r j = 2 := by decide
    have hinj := h2.2 r hr hsum
    have hrow : (stackedGeneratorRows C r).row ⟨0, ⟨0, by decide⟩⟩ =
        (stackedGeneratorRows C r).row ⟨1, ⟨0, by decide⟩⟩ := by
      ext c
      simp [C, r, stackedGeneratorRows_apply]
    have heq := hinj hrow
    have hj := (Sigma.ext_iff.mp heq).1
    exact absurd hj (by decide)
  have h1 : HasDistinctRowPrefix C 1 := by
    refine ⟨by decide, fun r hr hsum p₁ p₂ hrow ↦ ?_⟩
    rcases p₁ with ⟨j₁, ⟨a, ha⟩⟩
    rcases p₂ with ⟨j₂, ⟨b, hb⟩⟩
    rw [Fin.sum_univ_two] at hsum
    have hj1 : j₁ = 0 ∨ j₁ = 1 := by fin_cases j₁ <;> [exact Or.inl rfl; exact Or.inr rfl]
    have hj2 : j₂ = 0 ∨ j₂ = 1 := by fin_cases j₂ <;> [exact Or.inl rfl; exact Or.inr rfl]
    rcases hj1 with rfl | rfl <;> rcases hj2 with rfl | rfl
    · have ha0 : a = 0 := by omega
      have hb0 : b = 0 := by omega
      subst ha0; subst hb0; rfl
    · omega
    · omega
    · have ha0 : a = 0 := by omega
      have hb0 : b = 0 := by omega
      subst ha0; subst hb0; rfl
  have hle1 : distinctRowCriterion C ≤ 1 := by
    by_contra hgt
    have hge2 : 2 ≤ distinctRowCriterion C := by omega
    exact hnot2 (hasDistinctRowPrefix_of_le (by decide) hge2
      (hasDistinctRowPrefix_distinctRowCriterion C))
  have hcrit : distinctRowCriterion C = 1 :=
    le_antisymm hle1 (le_distinctRowCriterion_of_hasDistinctRowPrefix h1)
  have hmin : minQualityParam 6 2 2 (digitalNetPoint 6 2 2 C) = 1 := by
    rw [minQualityParam_oneHot_composite_eq (by decide) (by decide) hOH, hcrit]
  have hstrict : IsStrictTMSNet 6 1 2 2 (digitalNetPoint 6 2 2 C) :=
    (isStrictTMSNet_iff_minQualityParam_eq (by decide) (by decide)
      (digitalNetPoint_mem_halfOpenUnitCube C)).2 hmin
  exact ⟨hcrit, hstrict, hstrict.2 (by decide)⟩

end QMC
