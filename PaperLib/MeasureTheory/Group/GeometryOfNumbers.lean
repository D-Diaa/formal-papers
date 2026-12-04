/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Convex.Body
public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Order.Group.PiLex
import Mathlib.Analysis.Convex.Measure

/-!
# Multi-Point Blichfeldt Principle and Minkowski–van der Corput Theorems

This module extends Mathlib's single-pair Blichfeldt principle and Minkowski convex body theorem
(`Mathlib.MeasureTheory.Group.GeometryOfNumbers`) to multi-point overlap and multi-pair lattice
point existence theorems (Cassels, *An Introduction to the Geometry of Numbers*, Ch. III,
Theorem II; van der Corput, 1936):

1. **General multi-point Blichfeldt principle**: for a countable additive group `L` acting
   measurably and measure-preservingly on `(E, μ)` with fundamental domain `F`, if `μ F * m < μ s`
   for a `μ`-null-measurable set `s`, then there exists a finite set `T : Finset L` of cardinality
   `m + 1` whose translates `z +ᵥ s` (`z ∈ T`) all share a common point. In particular, when
   `L : AddSubgroup E`, all differences `(z₁ - z₂ : E)` for `z₁, z₂ ∈ T` lie in `s - s`.
2. **Strict-inequality van der Corput convex body theorem**: on a finite-dimensional real normed
   space `E` with an additive Haar measure `μ` and a countable subgroup `L : AddSubgroup E` having
   fundamental domain `F`, any convex symmetric set `s ⊆ E` with
   `μ F * 2 ^ finrank ℝ E * m < μ s` admits a `Finset L` of cardinality `m + 1` whose pairwise
   differences all lie in `s`.
3. **Sharp non-strict Minkowski–van der Corput theorems for `ℤ^η`**: combining the strict
   multi-point theorem with lexicographic ordering on `Fin |η| → ℤ` and a compactness–pigeonhole
   dilation argument yields `m` antipodally disjoint nonzero integer vectors `S : Finset (η → ℤ)`
   (`S.card = m`, `0 ∉ S`, `Disjoint S (S.image Neg.neg)`) inside any compact convex symmetric set
   `s` of volume at least `m * 2 ^ |η|`, in both `η → ℝ` and `EuclideanSpace ℝ η`, together with
   exact guarded `Set.ncard` lower bounds (`2 * m` nonzero integer vectors and `2 * m + 1` integer
   vectors) and recovery of TauCeti's single-vector theorem at `m = 1`.
4. **Sharpness witnesses**: concrete counterexamples on `Fin n → ℝ` and `Fin 1 → ℝ` proving that
   neither the compactness hypothesis nor the volume threshold `m * 2 ^ |η|` can be relaxed.

## Main declarations

- `MeasureTheory.exists_finset_mem_lattice_common_vadd`,
  `MeasureTheory.exists_finset_mem_addSubgroup_add_mem`:
  multi-point Blichfeldt overlap principle for an additive group action and for an `AddSubgroup`
  with a fundamental domain.
- `MeasureTheory.exists_finset_mem_lattice_sub_mem_of_measure_mul_two_pow_mul_lt_measure`:
  strict-inequality van der Corput theorem on a finite-dimensional real normed space.
- `MeasureTheory.exists_finset_antipodal_int_vec_mem_of_mul_two_pow_lt_volume`:
  strict-inequality Minkowski–van der Corput theorem producing `m` antipodally disjoint nonzero
  integer vectors in `η → ℝ`.
- `MeasureTheory.exists_finset_antipodal_int_vec_mem_of_mul_two_pow_le_volume`:
  sharp non-strict Minkowski–van der Corput theorem for compact convex symmetric sets in `η → ℝ`.
- `MeasureTheory.le_ncard_ne_zero_int_vec_mem_of_mul_two_pow_le_volume`,
  `MeasureTheory.le_ncard_int_vec_mem_of_mul_two_pow_le_volume`:
  total nonzero and total integer lattice point lower bounds in `η → ℝ`.
- `MeasureTheory.exists_ne_zero_int_vec_mem_of_two_pow_le_volume_of_multipoint`:
  recovery of TauCeti's single-vector Minkowski theorem as the `m = 1` specialization.
- `MeasureTheory.exists_finset_antipodal_int_vec_mem_of_mul_two_pow_lt_volume_euclidean`,
  `MeasureTheory.exists_finset_antipodal_int_vec_mem_of_mul_two_pow_le_volume_euclidean`,
  `MeasureTheory.le_ncard_ne_zero_int_vec_mem_of_mul_two_pow_le_volume_euclidean`,
  `MeasureTheory.le_ncard_int_vec_mem_of_mul_two_pow_le_volume_euclidean`,
  `MeasureTheory.exists_ne_zero_int_vec_mem_of_two_pow_le_volume_euclidean`:
  Euclidean space (`EuclideanSpace ℝ η`) counterparts via
  `PiLp.volume_preserving_toLp`.
- `MeasureTheory.openUnitCube_convex_symm_volume_no_ne_zero_int_vec`,
  `MeasureTheory.closedInterval_half_lt_mul_two_volume_ncard_lt`,
  `MeasureTheory.closedCube_euclidean_antipodal_int_vec_witness`:
  sharpness witnesses for compactness and for the volume threshold `m * 2 ^ |η|`, plus a concrete
  active non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`.
-/

public section

open ENNReal Filter Module MeasureTheory MeasureTheory.Measure Set
open scoped Pointwise Topology

namespace MeasureTheory

/-! ### 1. General Multi-Point Blichfeldt and van der Corput Theorems -/

section GeneralBlichfeldt

variable {E L : Type*} [MeasurableSpace E] {μ : Measure E} {F s : Set E}

/-- **Multi-point Blichfeldt principle**. Let `L` be a countable additive group acting measurably
and measure-preservingly on `(E, μ)` with fundamental domain `F`. If `s` is `μ`-null-measurable
and `μ F * m < μ s`, then there exist a point `x : E` and a finite subset `T : Finset L` of
cardinality `m + 1` such that `x ∈ z +ᵥ s` for every `z ∈ T` (equivalently `(-z) +ᵥ x ∈ s` for
every `z ∈ T`). -/
theorem exists_finset_mem_lattice_common_vadd [AddGroup L] [Countable L] [AddAction L E]
    [MeasurableConstVAdd L E] [VAddInvariantMeasure L E μ]
    (fund : IsAddFundamentalDomain L F μ) (hs : NullMeasurableSet s μ) {m : ℕ}
    (h : μ F * m < μ s) :
    ∃ x : E, ∃ T : Finset L, T.card = m + 1 ∧ ∀ z ∈ T, x ∈ z +ᵥ s := by
  classical
  -- If every `x ∈ F` belonged to at most `m` translates `z +ᵥ s`, then the indicator sum
  -- `∑' z : L, (z +ᵥ s).indicator 1 x` would be bounded by `m` on `F`, forcing `μ s ≤ μ F * m`.
  by_contra h_none
  push Not at h_none
  have h_le : ∀ x : E, (∑' z : L, (z +ᵥ s).indicator (1 : E → ℝ≥0∞) x) ≤ (m : ℝ≥0∞) := by
    intro x
    rw [tsum_eq_iSup_sum]
    refine iSup_le fun T ↦ ?_
    have hcard : (T.filter (fun z : L ↦ x ∈ z +ᵥ s)).card ≤ m := by
      by_contra hgt
      push Not at hgt
      obtain ⟨T', hT'sub, hT'card⟩ :=
        Finset.exists_subset_card_eq (Nat.succ_le_of_lt hgt)
      obtain ⟨z, hz, hzx⟩ := h_none x T' hT'card
      exact hzx (Finset.mem_filter.mp (hT'sub hz)).2
    calc
      ∑ z ∈ T, (z +ᵥ s).indicator (1 : E → ℝ≥0∞) x
          = ∑ z ∈ T.filter (fun z : L ↦ x ∈ z +ᵥ s), (1 : ℝ≥0∞) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun z _ ↦ ?_
            by_cases hx : x ∈ z +ᵥ s <;> simp [hx]
      _ = ((T.filter (fun z : L ↦ x ∈ z +ᵥ s)).card : ℝ≥0∞) := by simp
      _ ≤ (m : ℝ≥0∞) := Nat.cast_le.mpr hcard
  have h_meas_ind : ∀ z : L, AEMeasurable ((z +ᵥ s).indicator (1 : E → ℝ≥0∞)) (μ.restrict F) :=
    fun z ↦ aemeasurable_const.indicator₀
      ((hs.vadd z).mono_ac Measure.restrict_le_self.absolutelyContinuous)
  have h_le_vol : μ s ≤ μ F * m := by
    calc
      μ s = ∑' z : L, μ ((z +ᵥ s) ∩ F) := fund.measure_eq_tsum s
      _ = ∑' z : L, ∫⁻ x in F, (z +ᵥ s).indicator (1 : E → ℝ≥0∞) x ∂μ := by
          refine tsum_congr fun z ↦ ?_
          rw [lintegral_indicator₀
              ((hs.vadd z).mono_ac Measure.restrict_le_self.absolutelyContinuous),
            Measure.restrict_restrict₀
              ((hs.vadd z).mono_ac Measure.restrict_le_self.absolutelyContinuous)]
          exact (setLIntegral_one _).symm
      _ = ∫⁻ x in F, (∑' z : L, (z +ᵥ s).indicator (1 : E → ℝ≥0∞) x) ∂μ :=
          (lintegral_tsum h_meas_ind).symm
      _ ≤ ∫⁻ _ in F, (m : ℝ≥0∞) ∂μ := lintegral_mono h_le
      _ = (m : ℝ≥0∞) * μ F := setLIntegral_const F (m : ℝ≥0∞)
      _ = μ F * m := mul_comm _ _
  exact not_lt_of_ge h_le_vol h

/-- **Additive subgroup form of the multi-point Blichfeldt principle**. Under the hypotheses of
`exists_finset_mem_lattice_common_vadd` for a countable subgroup `L : AddSubgroup E`, if
`μ F * m < μ s`, then there exist `x : E` and `T : Finset L` of cardinality `m + 1` such that
`(z : E) + x ∈ s` for every `z ∈ T`, and consequently `(z₁ : E) - (z₂ : E) ∈ s - s` for all
`z₁, z₂ ∈ T`. -/
theorem exists_finset_mem_addSubgroup_add_mem [AddCommGroup E] [MeasurableConstVAdd E E]
    [VAddInvariantMeasure E E μ] {L : AddSubgroup E} [Countable L]
    (fund : IsAddFundamentalDomain L F μ) (hs : NullMeasurableSet s μ) {m : ℕ}
    (h : μ F * m < μ s) :
    ∃ x : E, ∃ T : Finset L, T.card = m + 1 ∧ ∀ z ∈ T, (z : E) + x ∈ s := by
  classical
  have : MeasurableConstVAdd L E :=
    ⟨fun z ↦ measurable_const_vadd (z : E)⟩
  have : VAddInvariantMeasure L E μ :=
    ⟨fun z _ ht ↦ (measurePreserving_vadd (z : E) μ).measure_preimage ht.nullMeasurableSet⟩
  obtain ⟨x, T, hTcard, hTx⟩ := exists_finset_mem_lattice_common_vadd fund hs h
  refine ⟨x, T.image Neg.neg, ?_, ?_⟩
  · rw [Finset.card_image_of_injective T neg_injective, hTcard]
  · intro w hw
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨y, hy, hyx⟩ := hTx z hz
    have hy' : (-(z : E)) + x = y := by
      have : (z : E) + y = x := hyx
      rw [← this, neg_add_cancel_left]
    simpa [AddSubgroup.coe_neg, hy'] using hy

/-- **Strict-inequality Minkowski–van der Corput theorem for a general lattice**. Let `E` be a
finite-dimensional real normed space with an additive Haar measure `μ`, and let `L : AddSubgroup E`
be a countable subgroup with fundamental domain `F`. If `s ⊆ E` is convex and symmetric about `0`
and satisfies `μ F * 2 ^ finrank ℝ E * m < μ s`, then there exists a finite set `T : Finset L` of
cardinality `m + 1` such that `(z₁ - z₂ : E) ∈ s` for all `z₁, z₂ ∈ T`. -/
theorem exists_finset_mem_lattice_sub_mem_of_measure_mul_two_pow_mul_lt_measure
    [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E]
    [IsAddHaarMeasure μ] {L : AddSubgroup E} [Countable L]
    (fund : IsAddFundamentalDomain L F μ) (h_symm : ∀ x ∈ s, -x ∈ s) (h_conv : Convex ℝ s)
    {m : ℕ} (h : μ F * 2 ^ finrank ℝ E * m < μ s) :
    ∃ T : Finset L, T.card = m + 1 ∧ ∀ z₁ ∈ T, ∀ z₂ ∈ T, ((z₁ - z₂ : L) : E) ∈ s := by
  have h_vol : μ F * m < μ ((2⁻¹ : ℝ) • s) := by
    rw [addHaar_smul_of_nonneg μ (by positivity : 0 ≤ (2 : ℝ)⁻¹) s,
      ← ENNReal.mul_lt_mul_iff_left (pow_ne_zero (finrank ℝ E) (two_ne_zero' _)) (by finiteness),
      ofReal_pow (by positivity : 0 ≤ (2 : ℝ)⁻¹), ofReal_inv_of_pos zero_lt_two]
    have hlhs : μ F * (m : ℝ≥0∞) * 2 ^ finrank ℝ E = μ F * 2 ^ finrank ℝ E * m := by ring
    have hrhs : (ENNReal.ofReal 2)⁻¹ ^ finrank ℝ E * μ s * 2 ^ finrank ℝ E = μ s := by
      calc
        (ENNReal.ofReal 2)⁻¹ ^ finrank ℝ E * μ s * 2 ^ finrank ℝ E
            = ((2 : ℝ≥0∞)⁻¹ * 2) ^ finrank ℝ E * μ s := by
              rw [ENNReal.ofReal_ofNat, mul_pow]; ring
        _ = μ s := by rw [ENNReal.inv_mul_cancel two_ne_zero ofNat_ne_top, one_pow, one_mul]
    rw [hlhs, hrhs]
    exact h
  obtain ⟨x, T, hTcard, hTx⟩ :=
    exists_finset_mem_addSubgroup_add_mem fund ((h_conv.smul _).nullMeasurableSet _) h_vol
  refine ⟨T, hTcard, fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  have h1 : (2 : ℝ) • ((z₁ : E) + x) ∈ s := by
    simpa [Set.mem_inv_smul_set_iff₀ (two_ne_zero' ℝ)] using hTx z₁ hz₁
  have h2 : (2 : ℝ) • ((z₂ : E) + x) ∈ s := by
    simpa [Set.mem_inv_smul_set_iff₀ (two_ne_zero' ℝ)] using hTx z₂ hz₂
  have hdiff : ((z₁ - z₂ : L) : E) =
      (2⁻¹ : ℝ) • ((2 : ℝ) • ((z₁ : E) + x)) + (2⁻¹ : ℝ) • (-((2 : ℝ) • ((z₂ : E) + x))) := by
    rw [smul_neg, smul_smul, smul_smul, inv_mul_cancel₀ (two_ne_zero' ℝ), one_smul, one_smul,
      AddSubgroup.coe_sub]
    abel
  rw [hdiff]
  exact h_conv h1 (h_symm _ h2) (by norm_num) (by norm_num) (by norm_num)

end GeneralBlichfeldt

/-! ### 2. Lexicographic Extraction and Bounded-Box Finiteness Helpers -/

section Helpers

private lemma exists_finset_antipodal_of_finset_diff {η : Type*} [Fintype η] {m : ℕ}
    {s : Set (η → ℝ)} {T : Finset (η → ℤ)} (hTcard : T.card = m + 1)
    (hTdiff : ∀ z₁ ∈ T, ∀ z₂ ∈ T, (fun i ↦ ((z₁ i - z₂ i : ℤ) : ℝ)) ∈ s) :
    ∃ S : Finset (η → ℤ),
      S.card = m ∧ (∀ z ∈ S, z ≠ 0) ∧ Disjoint S (S.image Neg.neg) ∧
        ∀ z ∈ S, (fun i ↦ (z i : ℝ)) ∈ s := by
  classical
  let e : η ≃ Fin (Fintype.card η) := Fintype.equivFin η
  let φ : (η → ℤ) →+ Lex (Fin (Fintype.card η) → ℤ) :=
    { toFun := fun z ↦ toLex (fun j ↦ z (e.symm j))
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have hφ_inj : Function.Injective φ := by
    intro a b hab
    have hfun : (fun j ↦ a (e.symm j)) = (fun j ↦ b (e.symm j)) :=
      congrArg ofLex hab
    funext i
    have := congrFun hfun (e i)
    simpa using this
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  let Tlex : Finset (Lex (Fin (Fintype.card η) → ℤ)) := T.image φ
  have hTlex_ne : Tlex.Nonempty := hTne.image φ
  let mlex := Tlex.min' hTlex_ne
  obtain ⟨z₀, hz₀T, hz₀eq⟩ := Finset.mem_image.mp (Finset.min'_mem Tlex hTlex_ne)
  have hmin : ∀ z ∈ T, φ z₀ ≤ φ z := fun z hz ↦ by
    rw [hz₀eq]
    exact Finset.min'_le Tlex (φ z) (Finset.mem_image_of_mem φ hz)
  let S : Finset (η → ℤ) := (T.erase z₀).image (fun z ↦ z - z₀)
  have hinj_sub : Function.Injective (fun z : η → ℤ ↦ z - z₀) :=
    fun a b hab ↦ by simpa using congrArg (· + z₀) hab
  have hSpos : ∀ w ∈ S, 0 < φ w := by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
    have hzT : z ∈ T := Finset.mem_of_mem_erase hz
    have hzne : z ≠ z₀ := Finset.ne_of_mem_erase hz
    have hlt : φ z₀ < φ z := lt_of_le_of_ne (hmin z hzT) (fun heq ↦ hzne (hφ_inj heq.symm))
    rw [map_sub]
    exact sub_pos.mpr hlt
  refine ⟨S, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj_sub, Finset.card_erase_of_mem hz₀T, hTcard]
    omega
  · intro w hw h0
    have hpos := hSpos w hw
    rw [h0, map_zero] at hpos
    exact lt_irrefl 0 hpos
  · rw [Finset.disjoint_left]
    intro w hw hw_neg
    obtain ⟨u, hu, hu_eq⟩ := Finset.mem_image.mp hw_neg
    have hpos_w : 0 < φ w := hSpos w hw
    have hpos_u : 0 < φ u := hSpos u hu
    have hneg_w : φ w < 0 := by
      rw [← hu_eq, map_neg]
      exact neg_lt_zero.mpr hpos_u
    exact lt_asymm hpos_w hneg_w
  · intro w hw
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
    exact hTdiff z (Finset.mem_of_mem_erase hz) z₀ hz₀T

private lemma finite_int_vec_mem_of_isCompact {η : Type*} [Finite η] {s : Set (η → ℝ)}
    (hs : IsCompact s) :
    {z : η → ℤ | (fun i ↦ (z i : ℝ)) ∈ s}.Finite := by
  classical
  have : Fintype η := Fintype.ofFinite η
  obtain ⟨R, hR⟩ := hs.isBounded.subset_closedBall (0 : η → ℝ)
  let N : ℕ := ⌈max R 0⌉₊ + 1
  let B : Finset (η → ℤ) :=
    Fintype.piFinset fun _ : η ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)
  refine B.finite_toSet.subset fun z hz ↦ ?_
  have hnorm : ‖(fun i ↦ (z i : ℝ))‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR hz
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  intro i
  have hi : |(z i : ℝ)| ≤ R := (norm_le_pi_norm (fun j ↦ (z j : ℝ)) i).trans hnorm
  have hRN : R ≤ (N : ℝ) := by
    have h1 : R ≤ max R 0 := le_max_left R 0
    have h2 : max R 0 ≤ (⌈max R 0⌉₊ : ℝ) := Nat.le_ceil (max R 0)
    have h3 : (⌈max R 0⌉₊ : ℝ) ≤ (N : ℝ) := by
      simp only [N, Nat.cast_add, Nat.cast_one]
      linarith
    linarith
  have habs : |(z i : ℝ)| ≤ (N : ℝ) := hi.trans hRN
  rw [abs_le] at habs
  exact Finset.mem_Icc.mpr ⟨by exact_mod_cast habs.1, by exact_mod_cast habs.2⟩

private lemma finite_int_vec_mem_euclidean_of_isCompact {η : Type*} [Finite η]
    {s : Set (EuclideanSpace ℝ η)} (hs : IsCompact s) :
    {z : η → ℤ | WithLp.toLp 2 (fun i ↦ (z i : ℝ)) ∈ s}.Finite := by
  have : Fintype η := Fintype.ofFinite η
  have hs' : IsCompact ((EuclideanSpace.equiv η ℝ).toHomeomorph '' s) :=
    hs.image (EuclideanSpace.equiv η ℝ).toHomeomorph.continuous
  refine (finite_int_vec_mem_of_isCompact hs').subset fun z hz ↦ ?_
  exact ⟨WithLp.toLp 2 (fun i ↦ (z i : ℝ)), hz, rfl⟩

end Helpers

/-! ### 3. Sharp Minkowski–van der Corput Theorems on `η → ℝ` -/

section PiReal

variable {η : Type*} [Fintype η]

/-- **Strict-inequality Minkowski–van der Corput theorem on `η → ℝ`**. Let `s ⊆ η → ℝ` be convex
and symmetric about the origin. If `(m : ℝ≥0∞) * 2 ^ Fintype.card η < volume s`, then there exists
a finite set `S : Finset (η → ℤ)` of cardinality `m` consisting of nonzero integer vectors,
disjoint from its negation `S.image Neg.neg`, such that every `z ∈ S` lies in `s` (and hence `-z`
also lies in `s`, giving `m` distinct antipodal pairs `±z` of nonzero lattice points in `s`). -/
theorem exists_finset_antipodal_int_vec_mem_of_mul_two_pow_lt_volume {m : ℕ} {s : Set (η → ℝ)}
    (h_symm : ∀ x ∈ s, -x ∈ s) (h_conv : Convex ℝ s)
    (h_vol : (m : ℝ≥0∞) * 2 ^ Fintype.card η < volume s) :
    ∃ S : Finset (η → ℤ),
      S.card = m ∧ (∀ z ∈ S, z ≠ 0) ∧ Disjoint S (S.image Neg.neg) ∧
        ∀ z ∈ S, (fun i ↦ (z i : ℝ)) ∈ s := by
  classical
  let b := Pi.basisFun ℝ η
  let L : AddSubgroup (η → ℝ) := (Submodule.span ℤ (Set.range b)).toAddSubgroup
  have : Countable L :=
    inferInstanceAs (Countable (Submodule.span ℤ (Set.range b)))
  have hfund : IsAddFundamentalDomain L (ZSpan.fundamentalDomain b) volume :=
    ZSpan.isAddFundamentalDomain' b volume
  have hvol' : volume (ZSpan.fundamentalDomain b) * 2 ^ finrank ℝ (η → ℝ) * m < volume s := by
    rw [ZSpan.fundamentalDomain_pi_basisFun, Real.volume_pi_Ico, finrank_fintype_fun_eq_card]
    simpa [mul_comm, mul_left_comm, mul_assoc] using h_vol
  obtain ⟨T, hTcard, hTdiff⟩ :=
    exists_finset_mem_lattice_sub_mem_of_measure_mul_two_pow_mul_lt_measure
      hfund h_symm h_conv hvol'
  -- Pull `T : Finset L` back to `Finset (η → ℤ)` via the coordinate map `v ↦ fun i ↦ ⌊v i⌋`.
  have hmem_int : ∀ v : L, ∃ z : η → ℤ, (v : η → ℝ) = fun i ↦ (z i : ℝ) := by
    intro v
    choose z hz using fun i ↦ by
      simpa [b] using (b.mem_span_iff_repr_mem ℤ (v : η → ℝ)).1 v.2 i
    exact ⟨z, funext fun i ↦ (hz i).symm⟩
  choose coord hcoord using hmem_int
  have hcoord_inj : Function.Injective coord := by
    intro v₁ v₂ h12
    apply Subtype.ext
    rw [hcoord v₁, hcoord v₂, h12]
  refine exists_finset_antipodal_of_finset_diff (T := T.image coord) ?_ ?_
  · rw [Finset.card_image_of_injective T hcoord_inj, hTcard]
  · intro z₁ hz₁ z₂ hz₂
    obtain ⟨v₁, hv₁, rfl⟩ := Finset.mem_image.mp hz₁
    obtain ⟨v₂, hv₂, rfl⟩ := Finset.mem_image.mp hz₂
    have heq : (fun i ↦ ((coord v₁ i - coord v₂ i : ℤ) : ℝ)) = ((v₁ - v₂ : L) : η → ℝ) := by
      funext i
      rw [AddSubgroup.coe_sub, Pi.sub_apply, hcoord v₁, hcoord v₂]
      simp
    rw [heq]
    exact hTdiff v₁ hv₁ v₂ hv₂

/-- **Sharp non-strict Minkowski–van der Corput theorem on `η → ℝ`**. Let `η` be finite and
nonempty, and let `s ⊆ η → ℝ` be compact, convex, and symmetric about the origin. If
`(m : ℝ≥0∞) * 2 ^ Fintype.card η ≤ volume s`, then there exists a finite set `S : Finset (η → ℤ)`
of cardinality `m` consisting of nonzero integer vectors, disjoint from `S.image Neg.neg`, such
that every `z ∈ S` lies in `s` (hence `±z ∈ s` for all `z ∈ S`). -/
theorem exists_finset_antipodal_int_vec_mem_of_mul_two_pow_le_volume [Nonempty η] {m : ℕ}
    {s : Set (η → ℝ)} (h_symm : ∀ x ∈ s, -x ∈ s) (h_conv : Convex ℝ s) (h_cpt : IsCompact s)
    (h_vol : (m : ℝ≥0∞) * 2 ^ Fintype.card η ≤ volume s) :
    ∃ S : Finset (η → ℤ),
      S.card = m ∧ (∀ z ∈ S, z ≠ 0) ∧ Disjoint S (S.image Neg.neg) ∧
        ∀ z ∈ S, (fun i ↦ (z i : ℝ)) ∈ s := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨∅, by simp⟩
  have hcard_pos : 0 < Fintype.card η := Fintype.card_pos
  have hvol_ne_zero : volume s ≠ 0 := by
    intro h0
    rw [h0, nonpos_iff_eq_zero, mul_eq_zero] at h_vol
    rcases h_vol with hm0 | hpow0
    · exact hm.ne' (Nat.cast_eq_zero.mp hm0)
    · exact pow_ne_zero (Fintype.card η) (two_ne_zero' ℝ≥0∞) hpow0
  have hvol_ne_top : volume s ≠ ⊤ := h_cpt.measure_ne_top
  have h0s : (0 : η → ℝ) ∈ s := by
    obtain ⟨x, hx⟩ := nonempty_of_measure_ne_zero hvol_ne_zero
    have hmid : (2⁻¹ : ℝ) • x + (2⁻¹ : ℝ) • (-x) = 0 := by
      rw [smul_neg, add_neg_cancel]
    rw [← hmid]
    exact h_conv hx (h_symm x hx) (by norm_num) (by norm_num) (by norm_num)
  let c : ℕ → ℝ := fun k ↦ 1 + ((k : ℝ) + 1)⁻¹
  have hc_gt_one : ∀ k : ℕ, 1 < c k := fun k ↦ by
    dsimp [c]
    linarith [inv_pos.mpr (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
  have hc_pos : ∀ k : ℕ, 0 < c k := fun k ↦ zero_lt_one.trans (hc_gt_one k)
  have hc_le_two : ∀ k : ℕ, c k ≤ 2 := fun k ↦ by
    dsimp [c]
    have h1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hinv : ((k : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
    linarith
  have hex_k : ∀ k : ℕ, ∃ S : Finset (η → ℤ),
      S.card = m ∧ (∀ z ∈ S, z ≠ 0) ∧ Disjoint S (S.image Neg.neg) ∧
        ∀ z ∈ S, (fun i ↦ (z i : ℝ)) ∈ c k • s := by
    intro k
    have h_symm_k : ∀ x ∈ c k • s, -x ∈ c k • s := by
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨-y, h_symm y hy, smul_neg (c k) y⟩
    have h_vol_k : (m : ℝ≥0∞) * 2 ^ Fintype.card η < volume (c k • s) := by
      refine lt_of_le_of_lt h_vol ?_
      rw [addHaar_smul_of_nonneg volume (hc_pos k).le s, finrank_fintype_fun_eq_card]
      have hpow_gt : (1 : ℝ≥0∞) < ENNReal.ofReal (c k ^ Fintype.card η) := by
        rw [← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff (pow_pos (hc_pos k) _)).mpr
          (one_lt_pow₀ (hc_gt_one k) hcard_pos.ne')
      calc
        volume s = 1 * volume s := (one_mul _).symm
        _ < ENNReal.ofReal (c k ^ Fintype.card η) * volume s :=
          (ENNReal.mul_lt_mul_iff_left hvol_ne_zero hvol_ne_top).mpr hpow_gt
    exact exists_finset_antipodal_int_vec_mem_of_mul_two_pow_lt_volume
      h_symm_k (h_conv.smul (c k)) h_vol_k
  choose S hScard hSnz hSdisj hSmem using hex_k
  -- Every `S k` is a subset of the finite set of integer vectors inside `(2 : ℝ) • s`.
  have hsub_two : ∀ k : ℕ, c k • s ⊆ (2 : ℝ) • s := by
    intro k x hx
    obtain ⟨y, hy, rfl⟩ := hx
    have ht0 : 0 ≤ c k / 2 := div_nonneg (hc_pos k).le (by norm_num)
    have ht1 : c k / 2 ≤ 1 := (div_le_one (by norm_num : (0 : ℝ) < 2)).mpr (hc_le_two k)
    have hy' : (c k / 2) • y ∈ s := by
      have : (c k / 2) • y = (1 - c k / 2) • (0 : η → ℝ) + (c k / 2) • y := by simp
      rw [this]
      exact h_conv h0s hy (by linarith) ht0 (by ring)
    refine ⟨(c k / 2) • y, hy', ?_⟩
    change (2 : ℝ) • ((c k / 2) • y) = c k • y
    rw [smul_smul]
    congr 1
    ring
  have hfin_box : {z : η → ℤ | (fun i ↦ (z i : ℝ)) ∈ (2 : ℝ) • s}.Finite :=
    finite_int_vec_mem_of_isCompact (h_cpt.smul (2 : ℝ))
  let B : Finset (η → ℤ) := hfin_box.toFinset
  have hSsub : ∀ k : ℕ, S k ∈ B.powerset := fun k ↦ by
    rw [Finset.mem_powerset]
    intro z hz
    rw [Set.Finite.mem_toFinset]
    exact hsub_two k (hSmem k z hz)
  -- By pigeonhole, some `S₀ ∈ B.powerset` occurs for infinitely many `k : ℕ`.
  let f : ℕ → {A : Finset (η → ℤ) // A ∈ B.powerset} := fun k ↦ ⟨S k, hSsub k⟩
  obtain ⟨⟨S₀, hS₀B⟩, hinf⟩ := Finite.exists_infinite_fiber f
  have hfreq : ∀ N : ℕ, ∃ k ≥ N, S k = S₀ := by
    intro N
    have hnotfin : ¬ (f ⁻¹' {⟨S₀, hS₀B⟩}).Finite := Set.infinite_coe_iff.mp hinf
    by_contra hbd
    push Not at hbd
    have hsub : f ⁻¹' {⟨S₀, hS₀B⟩} ⊆ Finset.range N := by
      intro k hk
      rw [Finset.mem_coe, Finset.mem_range]
      by_contra hge
      push Not at hge
      exact hbd k hge (congrArg Subtype.val hk)
    exact hnotfin ((Finset.range N).finite_toSet.subset hsub)
  obtain ⟨k₀, -, hk₀⟩ := hfreq 0
  refine ⟨S₀, hk₀ ▸ hScard k₀, hk₀ ▸ hSnz k₀, hk₀ ▸ hSdisj k₀, ?_⟩
  intro z hz
  -- Construct a subsequence `n ↦ next n` with `next n ≥ n` along which `S (next n) = S₀`.
  have hstep : ∀ n : ℕ, ∃ k ≥ n, S k = S₀ := hfreq
  choose next hnext_ge hnext_eq using hstep
  have hmem_sub : ∀ n : ℕ, (c (next n))⁻¹ • (fun i ↦ (z i : ℝ)) ∈ s := by
    intro n
    have hz_n : z ∈ S (next n) := (hnext_eq n).symm ▸ hz
    obtain ⟨y, hy, hy_eq⟩ := hSmem (next n) z hz_n
    have : (c (next n))⁻¹ • (fun i ↦ (z i : ℝ)) = y := by
      rw [← hy_eq, inv_smul_smul₀ (hc_pos (next n)).ne']
    rwa [this]
  have hc_tendsto : Tendsto (fun n : ℕ ↦ c (next n)) atTop (𝓝 (1 : ℝ)) := by
    have h_nat : Tendsto next atTop atTop :=
      tendsto_atTop_mono hnext_ge tendsto_id
    have h_c : Tendsto c atTop (𝓝 (1 : ℝ)) := by
      have h_inv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
      simpa [c] using tendsto_const_nhds.add h_inv
    exact h_c.comp h_nat
  have hvec_tendsto :
      Tendsto (fun n : ℕ ↦ (c (next n))⁻¹ • (fun i ↦ (z i : ℝ))) atTop
        (𝓝 (fun i ↦ (z i : ℝ))) := by
    have hinv_tendsto : Tendsto (fun n : ℕ ↦ (c (next n))⁻¹) atTop (𝓝 (1 : ℝ)) := by
      simpa using hc_tendsto.inv₀ one_ne_zero
    simpa using hinv_tendsto.smul_const (fun i ↦ (z i : ℝ))
  exact h_cpt.isClosed.mem_of_tendsto hvec_tendsto (Eventually.of_forall hmem_sub)

/-- **Total nonzero integer vector count (Minkowski–van der Corput) on `η → ℝ`**. If `s ⊆ η → ℝ`
is compact, convex, and symmetric about `0` with `(m : ℝ≥0∞) * 2 ^ Fintype.card η ≤ volume s`, then
the set of nonzero integer vectors in `s` is finite and has cardinality at least `2 * m`. -/
theorem le_ncard_ne_zero_int_vec_mem_of_mul_two_pow_le_volume [Nonempty η] {m : ℕ}
    {s : Set (η → ℝ)} (h_symm : ∀ x ∈ s, -x ∈ s) (h_conv : Convex ℝ s) (h_cpt : IsCompact s)
    (h_vol : (m : ℝ≥0∞) * 2 ^ Fintype.card η ≤ volume s) :
    2 * m ≤ {z : η → ℤ | z ≠ 0 ∧ (fun i ↦ (z i : ℝ)) ∈ s}.ncard := by
  classical
  obtain ⟨S, hScard, hSnz, hSdisj, hSmem⟩ :=
    exists_finset_antipodal_int_vec_mem_of_mul_two_pow_le_volume h_symm h_conv h_cpt h_vol
  have hfin : {z : η → ℤ | z ≠ 0 ∧ (fun i ↦ (z i : ℝ)) ∈ s}.Finite :=
    (finite_int_vec_mem_of_isCompact h_cpt).subset fun _ hz ↦ hz.2
  have hsub : ((S ∪ S.image Neg.neg : Finset (η → ℤ)) : Set (η → ℤ)) ⊆
      {z : η → ℤ | z ≠ 0 ∧ (fun i ↦ (z i : ℝ)) ∈ s} := by
    intro z hz
    rw [Finset.mem_coe, Finset.mem_union] at hz
    rcases hz with hzS | hzNeg
    · exact ⟨hSnz z hzS, hSmem z hzS⟩
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hzNeg
      refine ⟨neg_ne_zero.mpr (hSnz w hw), ?_⟩
      have hneg : (fun i ↦ ((-w) i : ℝ)) = -(fun i ↦ (w i : ℝ)) := by
        funext i; simp
      rw [hneg]
      exact h_symm _ (hSmem w hw)
  calc
    2 * m = S.card + (S.image Neg.neg).card := by
        rw [Finset.card_image_of_injective S neg_injective, hScard]; omega
    _ = (S ∪ S.image Neg.neg).card := (Finset.card_union_of_disjoint hSdisj).symm
    _ = ((S ∪ S.image Neg.neg : Finset (η → ℤ)) : Set (η → ℤ)).ncard :=
        (Set.ncard_coe_finset _).symm
    _ ≤ {z : η → ℤ | z ≠ 0 ∧ (fun i ↦ (z i : ℝ)) ∈ s}.ncard :=
        Set.ncard_le_ncard hsub hfin

/-- **Total integer vector count (including `0`) on `η → ℝ`**. If `s ⊆ η → ℝ` is compact, convex,
symmetric about `0`, and nonempty with `(m : ℝ≥0∞) * 2 ^ Fintype.card η ≤ volume s`, then the set
of integer vectors in `s` has cardinality at least `2 * m + 1`. -/
theorem le_ncard_int_vec_mem_of_mul_two_pow_le_volume [Nonempty η] {m : ℕ}
    {s : Set (η → ℝ)} (h_symm : ∀ x ∈ s, -x ∈ s) (h_conv : Convex ℝ s) (h_cpt : IsCompact s)
    (h_ne : s.Nonempty) (h_vol : (m : ℝ≥0∞) * 2 ^ Fintype.card η ≤ volume s) :
    2 * m + 1 ≤ {z : η → ℤ | (fun i ↦ (z i : ℝ)) ∈ s}.ncard := by
  have h0s : (0 : η → ℝ) ∈ s := by
    obtain ⟨x, hx⟩ := h_ne
    have hmid : (2⁻¹ : ℝ) • x + (2⁻¹ : ℝ) • (-x) = 0 := by rw [smul_neg, add_neg_cancel]
    rw [← hmid]
    exact h_conv hx (h_symm x hx) (by norm_num) (by norm_num) (by norm_num)
  have hfin : {z : η → ℤ | (fun i ↦ (z i : ℝ)) ∈ s}.Finite :=
    finite_int_vec_mem_of_isCompact h_cpt
  have hfin_nz : {z : η → ℤ | z ≠ 0 ∧ (fun i ↦ (z i : ℝ)) ∈ s}.Finite :=
    hfin.subset fun _ h ↦ h.2
  have heq : {z : η → ℤ | (fun i ↦ (z i : ℝ)) ∈ s} =
      insert (0 : η → ℤ) {z : η → ℤ | z ≠ 0 ∧ (fun i ↦ (z i : ℝ)) ∈ s} := by
    ext z
    by_cases hz : z = 0
    · subst hz
      simpa using (show (fun _ : η ↦ (0 : ℝ)) ∈ s from h0s)
    · simp [hz]
  rw [heq, Set.ncard_insert_of_notMem (by simp) hfin_nz]
  exact Nat.add_le_add_right
    (le_ncard_ne_zero_int_vec_mem_of_mul_two_pow_le_volume h_symm h_conv h_cpt h_vol) 1

/-- **Recovery of TauCeti's single-vector Minkowski theorem** (`m = 1` specialization of
`exists_finset_antipodal_int_vec_mem_of_mul_two_pow_le_volume`). -/
theorem exists_ne_zero_int_vec_mem_of_two_pow_le_volume_of_multipoint [Nonempty η]
    {s : Set (η → ℝ)} (h_symm : ∀ x ∈ s, -x ∈ s) (h_conv : Convex ℝ s) (h_cpt : IsCompact s)
    (h_vol : 2 ^ Fintype.card η ≤ volume s) :
    ∃ z : η → ℤ, z ≠ 0 ∧ (fun i ↦ (z i : ℝ)) ∈ s := by
  have h_vol' : ((1 : ℕ) : ℝ≥0∞) * 2 ^ Fintype.card η ≤ volume s := by simpa using h_vol
  obtain ⟨S, hScard, hSnz, -, hSmem⟩ :=
    exists_finset_antipodal_int_vec_mem_of_mul_two_pow_le_volume h_symm h_conv h_cpt h_vol'
  obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  exact ⟨z, hSnz z hz, hSmem z hz⟩

end PiReal

/-! ### 4. Minkowski–van der Corput Theorems on `EuclideanSpace ℝ η` -/

section Euclidean

variable {η : Type*} [Fintype η]

private lemma volume_preimage_toLp_eq {s : Set (EuclideanSpace ℝ η)}
    (hs : NullMeasurableSet s volume) :
    volume ((MeasurableEquiv.toLp 2 (η → ℝ)) ⁻¹' s) = volume s :=
  (PiLp.volume_preserving_toLp η).measure_preimage hs

/-- **Strict-inequality Minkowski–van der Corput theorem on `EuclideanSpace ℝ η`**. Let
`s ⊆ EuclideanSpace ℝ η` be convex and symmetric about the origin. If
`(m : ℝ≥0∞) * 2 ^ Fintype.card η < volume s`, then there exists `S : Finset (η → ℤ)` of
cardinality `m` consisting of nonzero integer vectors, disjoint from `S.image Neg.neg`, such that
`WithLp.toLp 2 (fun i ↦ (z i : ℝ)) ∈ s` for every `z ∈ S`. -/
theorem exists_finset_antipodal_int_vec_mem_of_mul_two_pow_lt_volume_euclidean {m : ℕ}
    {s : Set (EuclideanSpace ℝ η)} (h_symm : ∀ x ∈ s, -x ∈ s) (h_conv : Convex ℝ s)
    (h_vol : (m : ℝ≥0∞) * 2 ^ Fintype.card η < volume s) :
    ∃ S : Finset (η → ℤ),
      S.card = m ∧ (∀ z ∈ S, z ≠ 0) ∧ Disjoint S (S.image Neg.neg) ∧
        ∀ z ∈ S, WithLp.toLp 2 (fun i ↦ (z i : ℝ)) ∈ s := by
  let e := EuclideanSpace.equiv η ℝ
  let s' : Set (η → ℝ) := e.symm ⁻¹' s
  have h_symm' : ∀ x ∈ s', -x ∈ s' := fun x hx ↦ by
    change e.symm (-x) ∈ s
    rw [map_neg]
    exact h_symm _ hx
  have h_conv' : Convex ℝ s' := h_conv.linear_preimage e.symm.toLinearMap
  have h_vol' : (m : ℝ≥0∞) * 2 ^ Fintype.card η < volume s' := by
    have hs'_eq : s' = (MeasurableEquiv.toLp 2 (η → ℝ)) ⁻¹' s := rfl
    rw [hs'_eq, volume_preimage_toLp_eq (h_conv.nullMeasurableSet volume)]
    exact h_vol
  exact exists_finset_antipodal_int_vec_mem_of_mul_two_pow_lt_volume h_symm' h_conv' h_vol'

/-- **Sharp non-strict Minkowski–van der Corput theorem on `EuclideanSpace ℝ η`**. Let `η` be
finite and nonempty, and let `s ⊆ EuclideanSpace ℝ η` be compact, convex, and symmetric about the
origin. If `(m : ℝ≥0∞) * 2 ^ Fintype.card η ≤ volume s`, then there exists `S : Finset (η → ℤ)` of
cardinality `m` consisting of nonzero integer vectors, disjoint from `S.image Neg.neg`, such that
`WithLp.toLp 2 (fun i ↦ (z i : ℝ)) ∈ s` for every `z ∈ S`. -/
theorem exists_finset_antipodal_int_vec_mem_of_mul_two_pow_le_volume_euclidean [Nonempty η]
    {m : ℕ} {s : Set (EuclideanSpace ℝ η)} (h_symm : ∀ x ∈ s, -x ∈ s) (h_conv : Convex ℝ s)
    (h_cpt : IsCompact s) (h_vol : (m : ℝ≥0∞) * 2 ^ Fintype.card η ≤ volume s) :
    ∃ S : Finset (η → ℤ),
      S.card = m ∧ (∀ z ∈ S, z ≠ 0) ∧ Disjoint S (S.image Neg.neg) ∧
        ∀ z ∈ S, WithLp.toLp 2 (fun i ↦ (z i : ℝ)) ∈ s := by
  let e := EuclideanSpace.equiv η ℝ
  let s' : Set (η → ℝ) := e.symm ⁻¹' s
  have h_symm' : ∀ x ∈ s', -x ∈ s' := fun x hx ↦ by
    change e.symm (-x) ∈ s
    rw [map_neg]
    exact h_symm _ hx
  have h_conv' : Convex ℝ s' := h_conv.linear_preimage e.symm.toLinearMap
  have h_cpt' : IsCompact s' := e.symm.toHomeomorph.isCompact_preimage.mpr h_cpt
  have h_vol' : (m : ℝ≥0∞) * 2 ^ Fintype.card η ≤ volume s' := by
    have hs'_eq : s' = (MeasurableEquiv.toLp 2 (η → ℝ)) ⁻¹' s := rfl
    rw [hs'_eq, volume_preimage_toLp_eq h_cpt.measurableSet.nullMeasurableSet]
    exact h_vol
  exact exists_finset_antipodal_int_vec_mem_of_mul_two_pow_le_volume h_symm' h_conv' h_cpt' h_vol'

/-- **Total nonzero integer vector count on `EuclideanSpace ℝ η`**. If `s ⊆ EuclideanSpace ℝ η` is
compact, convex, and symmetric about `0` with `(m : ℝ≥0∞) * 2 ^ Fintype.card η ≤ volume s`, then
the set of nonzero integer vectors `z : η → ℤ` with `WithLp.toLp 2 (fun i ↦ (z i : ℝ)) ∈ s` has
cardinality at least `2 * m`. -/
theorem le_ncard_ne_zero_int_vec_mem_of_mul_two_pow_le_volume_euclidean [Nonempty η] {m : ℕ}
    {s : Set (EuclideanSpace ℝ η)} (h_symm : ∀ x ∈ s, -x ∈ s) (h_conv : Convex ℝ s)
    (h_cpt : IsCompact s) (h_vol : (m : ℝ≥0∞) * 2 ^ Fintype.card η ≤ volume s) :
    2 * m ≤ {z : η → ℤ | z ≠ 0 ∧ WithLp.toLp 2 (fun i ↦ (z i : ℝ)) ∈ s}.ncard := by
  classical
  obtain ⟨S, hScard, hSnz, hSdisj, hSmem⟩ :=
    exists_finset_antipodal_int_vec_mem_of_mul_two_pow_le_volume_euclidean
      h_symm h_conv h_cpt h_vol
  have hfin : {z : η → ℤ | z ≠ 0 ∧ WithLp.toLp 2 (fun i ↦ (z i : ℝ)) ∈ s}.Finite :=
    (finite_int_vec_mem_euclidean_of_isCompact h_cpt).subset fun _ hz ↦ hz.2
  have hsub : ((S ∪ S.image Neg.neg : Finset (η → ℤ)) : Set (η → ℤ)) ⊆
      {z : η → ℤ | z ≠ 0 ∧ WithLp.toLp 2 (fun i ↦ (z i : ℝ)) ∈ s} := by
    intro z hz
    rw [Finset.mem_coe, Finset.mem_union] at hz
    rcases hz with hzS | hzNeg
    · exact ⟨hSnz z hzS, hSmem z hzS⟩
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hzNeg
      refine ⟨neg_ne_zero.mpr (hSnz w hw), ?_⟩
      have hneg :
          WithLp.toLp 2 (fun i ↦ ((-w) i : ℝ)) = -WithLp.toLp 2 (fun i ↦ (w i : ℝ)) := by
        ext i; simp
      rw [hneg]
      exact h_symm _ (hSmem w hw)
  calc
    2 * m = S.card + (S.image Neg.neg).card := by
        rw [Finset.card_image_of_injective S neg_injective, hScard]; omega
    _ = (S ∪ S.image Neg.neg).card := (Finset.card_union_of_disjoint hSdisj).symm
    _ = ((S ∪ S.image Neg.neg : Finset (η → ℤ)) : Set (η → ℤ)).ncard :=
        (Set.ncard_coe_finset _).symm
    _ ≤ {z : η → ℤ | z ≠ 0 ∧ WithLp.toLp 2 (fun i ↦ (z i : ℝ)) ∈ s}.ncard :=
        Set.ncard_le_ncard hsub hfin

/-- **Total integer vector count (including `0`) on `EuclideanSpace ℝ η`**. If
`s ⊆ EuclideanSpace ℝ η` is compact, convex, symmetric about `0`, and nonempty with
`(m : ℝ≥0∞) * 2 ^ Fintype.card η ≤ volume s`, then the set of integer vectors in `s` has
cardinality at least `2 * m + 1`. -/
theorem le_ncard_int_vec_mem_of_mul_two_pow_le_volume_euclidean [Nonempty η] {m : ℕ}
    {s : Set (EuclideanSpace ℝ η)} (h_symm : ∀ x ∈ s, -x ∈ s) (h_conv : Convex ℝ s)
    (h_cpt : IsCompact s) (h_ne : s.Nonempty)
    (h_vol : (m : ℝ≥0∞) * 2 ^ Fintype.card η ≤ volume s) :
    2 * m + 1 ≤ {z : η → ℤ | WithLp.toLp 2 (fun i ↦ (z i : ℝ)) ∈ s}.ncard := by
  have h0s : (0 : EuclideanSpace ℝ η) ∈ s := by
    obtain ⟨x, hx⟩ := h_ne
    have hmid : (2⁻¹ : ℝ) • x + (2⁻¹ : ℝ) • (-x) = 0 := by rw [smul_neg, add_neg_cancel]
    rw [← hmid]
    exact h_conv hx (h_symm x hx) (by norm_num) (by norm_num) (by norm_num)
  have hfin : {z : η → ℤ | WithLp.toLp 2 (fun i ↦ (z i : ℝ)) ∈ s}.Finite :=
    finite_int_vec_mem_euclidean_of_isCompact h_cpt
  have hfin_nz : {z : η → ℤ | z ≠ 0 ∧ WithLp.toLp 2 (fun i ↦ (z i : ℝ)) ∈ s}.Finite :=
    hfin.subset fun _ h ↦ h.2
  have heq : {z : η → ℤ | WithLp.toLp 2 (fun i ↦ (z i : ℝ)) ∈ s} =
      insert (0 : η → ℤ) {z : η → ℤ | z ≠ 0 ∧ WithLp.toLp 2 (fun i ↦ (z i : ℝ)) ∈ s} := by
    ext z
    by_cases hz : z = 0
    · subst hz
      have hz0 : WithLp.toLp 2 (fun _ : η ↦ (0 : ℝ)) = (0 : EuclideanSpace ℝ η) := by
        ext i; simp
      simpa [hz0] using h0s
    · simp [hz]
  rw [heq, Set.ncard_insert_of_notMem (by simp) hfin_nz]
  exact Nat.add_le_add_right
    (le_ncard_ne_zero_int_vec_mem_of_mul_two_pow_le_volume_euclidean h_symm h_conv h_cpt h_vol) 1

/-- **Single-vector Minkowski convex body theorem on `EuclideanSpace ℝ η`**. A compact convex
symmetric subset `s ⊆ EuclideanSpace ℝ η` (`[Nonempty η]`) of volume at least `2 ^ Fintype.card η`
contains a nonzero integer lattice vector `WithLp.toLp 2 (fun i ↦ (z i : ℝ))`. -/
theorem exists_ne_zero_int_vec_mem_of_two_pow_le_volume_euclidean [Nonempty η]
    {s : Set (EuclideanSpace ℝ η)} (h_symm : ∀ x ∈ s, -x ∈ s) (h_conv : Convex ℝ s)
    (h_cpt : IsCompact s) (h_vol : 2 ^ Fintype.card η ≤ volume s) :
    ∃ z : η → ℤ, z ≠ 0 ∧ WithLp.toLp 2 (fun i ↦ (z i : ℝ)) ∈ s := by
  have h_vol' : ((1 : ℕ) : ℝ≥0∞) * 2 ^ Fintype.card η ≤ volume s := by simpa using h_vol
  obtain ⟨S, hScard, hSnz, -, hSmem⟩ :=
    exists_finset_antipodal_int_vec_mem_of_mul_two_pow_le_volume_euclidean
      h_symm h_conv h_cpt h_vol'
  obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  exact ⟨z, hSnz z hz, hSmem z hz⟩

end Euclidean

/-! ### 5. Hypothesis-Sharpness Witnesses -/

section SharpnessWitnesses

/-- **Sharpness of compactness in the non-strict Minkowski–van der Corput theorem**. For every
`n ≥ 1`, the open cube `(-1, 1)^n ⊆ Fin n → ℝ` is non-compact, convex, symmetric about `0`, and
has volume `1 * 2 ^ n`, yet contains no nonzero integer vector. -/
theorem openUnitCube_convex_symm_volume_no_ne_zero_int_vec {n : ℕ} (hn : 1 ≤ n) :
    let s : Set (Fin n → ℝ) := Set.univ.pi (fun _ : Fin n ↦ Set.Ioo (-1 : ℝ) 1)
    (∀ x ∈ s, -x ∈ s) ∧ Convex ℝ s ∧ ¬ IsCompact s ∧ volume s = (1 : ℝ≥0∞) * 2 ^ n ∧
      ¬ ∃ z : Fin n → ℤ, z ≠ 0 ∧ (fun i ↦ (z i : ℝ)) ∈ s := by
  intro s
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx i _
    have hxi := hx i (Set.mem_univ i)
    simp only [Pi.neg_apply, Set.mem_Ioo] at hxi ⊢
    exact ⟨by linarith [hxi.2], by linarith [hxi.1]⟩
  · exact convex_pi fun _ _ ↦ convex_Ioo (-1 : ℝ) 1
  · intro hcpt
    have hclosed : IsClosed s := hcpt.isClosed
    let u : ℕ → Fin n → ℝ := fun k _ ↦ 1 - ((k : ℝ) + 2)⁻¹
    have hu_mem : ∀ k : ℕ, u k ∈ s := fun k i _ ↦ by
      have hpos : (0 : ℝ) < ((k : ℝ) + 2)⁻¹ := by positivity
      have hlt : ((k : ℝ) + 2)⁻¹ < 1 := by
        rw [inv_lt_one₀ (by positivity)]
        linarith [Nat.cast_nonneg (α := ℝ) k]
      exact ⟨by linarith, by linarith⟩
    have hu_tendsto : Tendsto u atTop (𝓝 (fun _ : Fin n ↦ (1 : ℝ))) := by
      rw [tendsto_pi_nhds]
      intro _
      have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝 (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
      simpa [u] using tendsto_const_nhds.sub hinv
    have h1_mem : (fun _ : Fin n ↦ (1 : ℝ)) ∈ s :=
      hclosed.mem_of_tendsto hu_tendsto (Eventually.of_forall hu_mem)
    have h1_lt : (1 : ℝ) < 1 := (h1_mem ⟨0, hn⟩ (Set.mem_univ _)).2
    exact lt_irrefl 1 h1_lt
  · rw [Real.volume_pi_Ioo]
    have h2 : ENNReal.ofReal ((1 : ℝ) + 1) = 2 := by norm_num
    simp [h2]
  · rintro ⟨z, hzne, hzs⟩
    apply hzne
    funext i
    have hzi : (-1 : ℝ) < (z i : ℝ) ∧ (z i : ℝ) < 1 := hzs i (Set.mem_univ i)
    have hlt1 : z i < 1 := by exact_mod_cast hzi.2
    have hgt1 : (-1 : ℤ) < z i := by exact_mod_cast hzi.1
    change z i = 0
    omega

/-- **Sharpness of the volume threshold `m * 2 ^ |η|`** on `Fin 1 → ℝ`. For every `m ≥ 1`, the
compact convex symmetric interval `s = {x : Fin 1 → ℝ | |x 0| ≤ m - 1 / 2}` has volume
`2 * m - 1 < m * 2 ^ 1` and contains strictly fewer than `2 * m` nonzero integer vectors
(specifically, `2 * (m - 1)` nonzero integer vectors). -/
theorem closedInterval_half_lt_mul_two_volume_ncard_lt {m : ℕ} (hm : 1 ≤ m) :
    let s : Set (Fin 1 → ℝ) := {x : Fin 1 → ℝ | |x 0| ≤ (m : ℝ) - 1 / 2}
    (∀ x ∈ s, -x ∈ s) ∧ Convex ℝ s ∧ IsCompact s ∧
      volume s = ENNReal.ofReal (2 * (m : ℝ) - 1) ∧
      volume s < (m : ℝ≥0∞) * 2 ^ Fintype.card (Fin 1) ∧
      {z : Fin 1 → ℤ | z ≠ 0 ∧ (fun i ↦ (z i : ℝ)) ∈ s}.ncard = 2 * (m - 1) := by
  classical
  intro s
  let r : ℝ := (m : ℝ) - 1 / 2
  have hs_pi : s = Set.univ.pi (fun _ : Fin 1 ↦ Set.Icc (-r) r) := by
    ext x
    simp only [s, Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Icc, abs_le, r]
    constructor
    · intro h i; rw [Subsingleton.elim i 0]; exact h
    · intro h; exact h 0
  have hsymm : ∀ x ∈ s, -x ∈ s := fun x hx ↦ by
    simpa [s, Pi.neg_apply, abs_neg] using hx
  have hconv : Convex ℝ s := by
    rw [hs_pi]
    exact convex_pi fun _ _ ↦ convex_Icc (-r) r
  have hcpt : IsCompact s := by
    rw [hs_pi]
    exact isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hvol : volume s = ENNReal.ofReal (2 * (m : ℝ) - 1) := by
    rw [hs_pi, volume_pi_pi]
    have hdiff : r - -r = 2 * (m : ℝ) - 1 := by simp [r]; ring
    simp [Real.volume_Icc, hdiff]
  have hvol_lt : volume s < (m : ℝ≥0∞) * 2 ^ Fintype.card (Fin 1) := by
    rw [hvol, Fintype.card_fin, pow_one]
    have h2m : (m : ℝ≥0∞) * 2 = ENNReal.ofReal (2 * (m : ℝ)) := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
        ENNReal.ofReal_natCast, mul_comm]
    rw [h2m]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < 2 * (m : ℝ))).mpr (by linarith)
  have hncard : {z : Fin 1 → ℤ | z ≠ 0 ∧ (fun i ↦ (z i : ℝ)) ∈ s}.ncard = 2 * (m - 1) := by
    let A : Finset (Fin 1 → ℤ) :=
      (Finset.Icc (-((m - 1 : ℕ) : ℤ)) ((m - 1 : ℕ) : ℤ) |>.erase 0).image
        (fun k : ℤ ↦ fun _ : Fin 1 ↦ k)
    have hset_eq : {z : Fin 1 → ℤ | z ≠ 0 ∧ (fun i ↦ (z i : ℝ)) ∈ s} = (A : Set (Fin 1 → ℤ)) := by
      ext z
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, A, Finset.mem_image, Finset.mem_erase,
        Finset.mem_Icc, s, abs_le]
      constructor
      · rintro ⟨hzne, hlo, hhi⟩
        refine ⟨z 0, ⟨?_, ?_, ?_⟩, funext fun i ↦ by rw [Subsingleton.elim i 0]⟩
        · intro h0
          exact hzne (funext fun i ↦ by rw [Subsingleton.elim i 0]; exact h0)
        · have h1 : -((m : ℝ) - 1 / 2) ≤ (z 0 : ℝ) := hlo
          have h2 : -((m : ℤ)) < z 0 := by
            have : (-((m : ℤ)) : ℝ) < (z 0 : ℝ) := by push_cast; linarith
            exact_mod_cast this
          omega
        · have h1 : (z 0 : ℝ) ≤ (m : ℝ) - 1 / 2 := hhi
          have h2 : z 0 < (m : ℤ) := by
            have : (z 0 : ℝ) < ((m : ℤ) : ℝ) := by push_cast; linarith
            exact_mod_cast this
          omega
      · rintro ⟨k, ⟨hk0, hklo, hkhi⟩, rfl⟩
        refine ⟨fun h0 ↦ hk0 (congrFun h0 0), ?_, ?_⟩
        · have hklo' : (-((m - 1 : ℕ) : ℤ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hklo
          have hm_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
            simpa using (Nat.cast_sub (R := ℝ) hm)
          simp only [Int.cast_natCast, hm_cast] at hklo'
          linarith
        · have hkhi' : (k : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast hkhi
          have hm_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
            simpa using (Nat.cast_sub (R := ℝ) hm)
          rw [hm_cast] at hkhi'
          linarith
    rw [hset_eq, Set.ncard_coe_finset]
    have hinj : Function.Injective (fun k : ℤ ↦ fun _ : Fin 1 ↦ k) :=
      fun a b h ↦ congrFun h 0
    rw [Finset.card_image_of_injective _ hinj]
    have h0mem : (0 : ℤ) ∈ Finset.Icc (-((m - 1 : ℕ) : ℤ)) ((m - 1 : ℕ) : ℤ) := by
      simp
    rw [Finset.card_erase_of_mem h0mem, Int.card_Icc]
    omega
  exact ⟨hsymm, hconv, hcpt, hvol, hvol_lt, hncard⟩

/-- **Active non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`**. The closed square
`[-1, 1]^2 ⊆ EuclideanSpace ℝ (Fin 2)` is compact, convex, symmetric, and has volume
`4 = 1 * 2^2`, and by `exists_finset_antipodal_int_vec_mem_of_mul_two_pow_le_volume_euclidean`
admits at least `1` antipodal pair of nonzero integer vectors (and at least `2` nonzero integer
vectors in total). -/
theorem closedCube_euclidean_antipodal_int_vec_witness :
    let s : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, x i ∈ Set.Icc (-1 : ℝ) 1}
    (∀ x ∈ s, -x ∈ s) ∧ Convex ℝ s ∧ IsCompact s ∧
      volume s = ((1 : ℕ) : ℝ≥0∞) * 2 ^ Fintype.card (Fin 2) ∧
      ∃ S : Finset (Fin 2 → ℤ),
        S.card = 1 ∧ (∀ z ∈ S, z ≠ 0) ∧ Disjoint S (S.image Neg.neg) ∧
          ∀ z ∈ S, WithLp.toLp 2 (fun i ↦ (z i : ℝ)) ∈ s := by
  intro s
  let e := EuclideanSpace.equiv (Fin 2) ℝ
  have hs_pre : s = e ⁻¹' (Set.univ.pi fun _ : Fin 2 ↦ Set.Icc (-1 : ℝ) 1) := by
    ext x
    simp only [s, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi]
    rfl
  have hsymm : ∀ x ∈ s, -x ∈ s := fun x hx i ↦ by
    have hxi := hx i
    simp only [PiLp.neg_apply, Set.mem_Icc] at hxi ⊢
    exact ⟨by linarith [hxi.2], by linarith [hxi.1]⟩
  have hconv : Convex ℝ s := by
    rw [hs_pre]
    exact (convex_pi fun _ _ ↦ convex_Icc (-1 : ℝ) 1).linear_preimage e.toLinearMap
  have hcpt : IsCompact s := by
    rw [hs_pre]
    exact e.toHomeomorph.isCompact_preimage.mpr (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hvol : volume s = ((1 : ℕ) : ℝ≥0∞) * 2 ^ Fintype.card (Fin 2) := by
    have hs_pre' : s =
        (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹'
          (Set.univ.pi fun _ : Fin 2 ↦ Set.Icc (-1 : ℝ) 1) := hs_pre
    rw [hs_pre',
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).measure_preimage
        (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet,
      volume_pi_pi]
    have h2 : ENNReal.ofReal ((1 : ℝ) + 1) = 2 := by norm_num
    simp [Real.volume_Icc, h2]
  exact ⟨hsymm, hconv, hcpt, hvol,
    exists_finset_antipodal_int_vec_mem_of_mul_two_pow_le_volume_euclidean
      hsymm hconv hcpt hvol.ge⟩

end SharpnessWitnesses

end MeasureTheory
