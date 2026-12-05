module

public import PaperLib.Computability.AlgorithmicRandomness.KraftChaitin
public import PaperLib.Computability.AlgorithmicRandomness.Schnorr
public import PaperLib.Computability.AlgorithmicRandomness.TreeMartingale
public import PaperLib.Computability.AlgorithmicRandomness.Relativized.Basic
public import PaperLib.Computability.AlgorithmicRandomness.Relativized.SGale
public import PaperLib.Computability.AlgorithmicRandomness.Relativized.VanLambalgen
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.LiminfLimsup

import PaperLib.Computability.ComputableAnalysis.LeftComputableReal
import PaperLib.Computability.KolmogorovComplexity.Invariance
import PaperLib.Computability.KolmogorovComplexity.Kraft
import PaperLib.Computability.KolmogorovComplexity.UpperBound
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Computability.Halting
import Mathlib.Order.Filter.AtTopBot.Tendsto
import TauCeti.Computability.Enumeration.Domain
import TauCeti.Computability.RE
import TauCeti.Computability.RecursiveIn
import TauCeti.Computability.SingleOracle.Code
import TauCeti.Computability.SingleOracle.Evaln
import TauCeti.Computability.SingleOracle.Primrec
import TauCeti.Computability.SingleOracle.Relative

/-!
# Relativized and Unrelativized Effective Hausdorff and Packing Dimensions

Effective Hausdorff and packing dimensions on `ℕ → Bool`, built over the $s$-gale and
relativized left-c.e. infrastructure in
`PaperLib.Computability.AlgorithmicRandomness.Relativized.SGale`:

1. **Effective dimensions
   (`PaperLib.Computability.effectiveHausdorffDimIn`,
   `PaperLib.Computability.effectivePackingDimIn`)**:
   Definitions, unrelativized specializations `PaperLib.Computability.effectiveHausdorffDim` and
   `PaperLib.Computability.effectivePackingDim`, basic bounds `0 ≤ dim_H ≤ dim_P ≤ 1`, Turing
   antitonicity,
   and supergale-to-gale invariance (`PaperLib.Computability.effectiveHausdorffDimIn_eq_sInf_gale`,
   `PaperLib.Computability.effectivePackingDimIn_eq_sInf_gale`).
2. **Mayordomo's Kolmogorov complexity characterization**:
   `PaperLib.Computability.effectiveHausdorffDim_eq_liminf_prefixComplexity` and
   `PaperLib.Computability.effectivePackingDim_eq_limsup_prefixComplexity`.
3. **Extremal values and join bounds**:
   Computable ($0$), Martin-Löf random ($1$), non-MLR dimension-$1$, and parity-join bounds.
-/

public section

open scoped ENNReal

open _root_.Computability

namespace PaperLib.Computability

section EffectiveDimensions

/-- Effective Hausdorff dimension of `X : ℕ → Bool` relative to `O : ℕ → Bool`. -/
@[expose] noncomputable def effectiveHausdorffDimIn (O X : ℕ → Bool) : ℝ :=
  sInf {r : ℝ | ∃ q : ℚ, 0 ≤ q ∧ (q : ℝ) = r ∧
    ∃ d : List Bool → ℝ, IsCESSupergaleIn O q d ∧ SucceedsOn d X}

/-- Effective Hausdorff dimension of `X : ℕ → Bool`. -/
@[expose] noncomputable def effectiveHausdorffDim (X : ℕ → Bool) : ℝ :=
  effectiveHausdorffDimIn (fun _ ↦ false) X

/-- Effective packing dimension of `X : ℕ → Bool` relative to `O : ℕ → Bool`. -/
@[expose] noncomputable def effectivePackingDimIn (O X : ℕ → Bool) : ℝ :=
  sInf {r : ℝ | ∃ q : ℚ, 0 ≤ q ∧ (q : ℝ) = r ∧
    ∃ d : List Bool → ℝ, IsCESSupergaleIn O q d ∧ StronglySucceedsOn d X}

/-- Effective packing dimension of `X : ℕ → Bool`. -/
@[expose] noncomputable def effectivePackingDim (X : ℕ → Bool) : ℝ :=
  effectivePackingDimIn (fun _ ↦ false) X

/-- Definitional unfolding of `PaperLib.Computability.effectiveHausdorffDimIn`. -/
lemma effectiveHausdorffDimIn_def (O X : ℕ → Bool) : effectiveHausdorffDimIn O X =
    sInf {r : ℝ | ∃ q : ℚ, 0 ≤ q ∧ (q : ℝ) = r ∧
      ∃ d : List Bool → ℝ, IsCESSupergaleIn O q d ∧ SucceedsOn d X} := rfl

/-- Definitional unfolding of `PaperLib.Computability.effectiveHausdorffDim`. -/
lemma effectiveHausdorffDim_def (X : ℕ → Bool) :
    effectiveHausdorffDim X = effectiveHausdorffDimIn (fun _ ↦ false) X := rfl

/-- Relative to `fun _ ↦ false`, `effectiveHausdorffDimIn` simplifies to `effectiveHausdorffDim`. -/
@[simp, grind =] lemma effectiveHausdorffDimIn_const_false (X : ℕ → Bool) :
    effectiveHausdorffDimIn (fun _ ↦ false) X = effectiveHausdorffDim X := rfl

/-- Definitional unfolding of `PaperLib.Computability.effectivePackingDimIn`. -/
lemma effectivePackingDimIn_def (O X : ℕ → Bool) : effectivePackingDimIn O X =
    sInf {r : ℝ | ∃ q : ℚ, 0 ≤ q ∧ (q : ℝ) = r ∧
      ∃ d : List Bool → ℝ, IsCESSupergaleIn O q d ∧ StronglySucceedsOn d X} := rfl

/-- Definitional unfolding of `PaperLib.Computability.effectivePackingDim`. -/
lemma effectivePackingDim_def (X : ℕ → Bool) :
    effectivePackingDim X = effectivePackingDimIn (fun _ ↦ false) X := rfl

/-- Relative to `fun _ ↦ false`, `effectivePackingDimIn` simplifies to `effectivePackingDim`. -/
@[simp, grind =] lemma effectivePackingDimIn_const_false (X : ℕ → Bool) :
    effectivePackingDimIn (fun _ ↦ false) X = effectivePackingDim X := rfl

private lemma geomSupergale_witness (O X : ℕ → Bool) {k : ℕ} (hk : 1 ≤ k) :
    let q : ℚ := 1 + 1 / (2 * (k : ℚ))
    0 ≤ q ∧ ∃ d : List Bool → ℝ, IsCESSupergaleIn O (q : ℝ) d ∧ StronglySucceedsOn d X := by
  let q : ℚ := 1 + 1 / (2 * (k : ℚ)); let c : ℚ := 1 + 1 / (4 * (k : ℚ))
  let d : List Bool → ℝ := fun σ ↦ ((c ^ σ.length : ℚ) : ℝ)
  have hc_gt1 : (1 : ℝ) < (c : ℝ) := by
    dsimp only [c]; push_cast
    linarith [one_div_pos.mpr (mul_pos (by norm_num : (0 : ℝ) < 4) (Nat.cast_pos.mpr hk))]
  have hstep : ∀ σ, d (σ ++ [false]) + d (σ ++ [true]) ≤ (2 : ℝ) ^ (q : ℝ) * d σ := fun σ ↦ by
    have h2k_ne : 2 * k ≠ 0 := by omega
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have h4k_pos : (0 : ℝ) < 4 * (k : ℝ) + 1 := by positivity
    let x : ℝ := -(1 / (4 * (k : ℝ) + 1))
    have hx_le : (-2 : ℝ) ≤ x := by
      dsimp only [x]
      have hle1 : 1 / (4 * (k : ℝ) + 1) ≤ 1 := (div_le_one h4k_pos).mpr (by linarith)
      linarith
    have hbern := one_add_mul_le_pow hx_le (2 * k)
    have hge_half : (1 / 2 : ℝ) ≤ 1 + ((2 * k : ℕ) : ℝ) * x := by
      have hneg : ((2 * k : ℕ) : ℝ) * -(1 / (4 * (k : ℝ) + 1)) =
          -(2 * (k : ℝ) / (4 * (k : ℝ) + 1)) := by push_cast; ring
      dsimp only [x]; rw [hneg]
      have hsub : 2 * (k : ℝ) / (4 * (k : ℝ) + 1) ≤ 1 / 2 :=
        (div_le_iff₀ h4k_pos).mpr (by linarith [show (1 : ℝ) ≤ k by exact_mod_cast hk])
      linarith
    have hc_eq_inv : (1 : ℝ) + x = (c : ℝ)⁻¹ := by
      dsimp only [c, x]; push_cast; field_simp; ring
    have hc_pow : (c : ℝ) ^ (2 * k) ≤ 2 := by
      have hpos1 : (0 : ℝ) < (1 + x) ^ (2 * k) := by rw [hc_eq_inv, inv_pow]; positivity
      have h1 : 1 ≤ (1 + x) ^ (2 * k) * 2 := by linarith [hge_half.trans hbern]
      have h2 := (inv_le_iff_one_le_mul₀' hpos1).mpr h1
      rwa [hc_eq_inv, inv_pow, inv_inv] at h2
    have hrpow_pow : ((2 : ℝ) ^ (1 / (2 * (k : ℝ)))) ^ (2 * k) = 2 := by
      have hmul : (1 / (2 * (k : ℝ))) * ((2 * k : ℕ) : ℝ) = 1 := by push_cast; field_simp
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, hmul, Real.rpow_one]
    have hc_le_rpow := le_of_pow_le_pow_left₀ h2k_ne (Real.rpow_nonneg zero_le_two _)
      (hrpow_pow ▸ hc_pow)
    have h2c : 2 * (c : ℝ) ≤ (2 : ℝ) ^ (q : ℝ) := by
      have hq_eq : (2 : ℝ) ^ (q : ℝ) = 2 * (2 : ℝ) ^ (1 / (2 * (k : ℝ))) := by
        dsimp only [q]; push_cast; rw [Real.rpow_add two_pos, Real.rpow_one]
      rw [hq_eq]; linarith
    have hd_succ (b : Bool) : d (σ ++ [b]) = (c : ℝ) * d σ := by
      have hlen : (σ ++ [b]).length = σ.length + 1 := List.length_append
      dsimp only [d]; rw [hlen, pow_succ', Rat.cast_mul]
    rw [hd_succ false, hd_succ true]
    calc (c : ℝ) * d σ + (c : ℝ) * d σ = (2 * (c : ℝ)) * d σ := by ring
      _ ≤ (2 : ℝ) ^ (q : ℝ) * d σ := mul_le_mul_of_nonneg_right h2c (by dsimp only [d]; positivity)
  have hd_ce : IsLeftCEIn O d :=
    IsLeftCE.isLeftCEIn O (isLeftCE_ratCast.comp (computable_rat_pow.comp (Computable.const c)
      Primrec.list_length.to_comp))
  exact ⟨by positivity, d, ⟨⟨fun σ ↦ by dsimp only [d]; positivity, hstep⟩, hd_ce⟩,
    by rw [stronglySucceedsOn_iff]; simpa [d] using tendsto_pow_atTop_atTop_of_one_lt hc_gt1⟩

private lemma nonempty_packingDimSetIn (O X : ℕ → Bool) :
    {r : ℝ | ∃ q : ℚ, 0 ≤ q ∧ (q : ℝ) = r ∧
      ∃ d : List Bool → ℝ, IsCESSupergaleIn O q d ∧ StronglySucceedsOn d X}.Nonempty :=
  let ⟨hq0, d, hd, hsucc⟩ := geomSupergale_witness O X le_rfl; ⟨_, _, hq0, rfl, d, hd, hsucc⟩

private lemma nonempty_hausdorffDimSetIn (O X : ℕ → Bool) :
    {r : ℝ | ∃ q : ℚ, 0 ≤ q ∧ (q : ℝ) = r ∧
      ∃ d : List Bool → ℝ, IsCESSupergaleIn O q d ∧ SucceedsOn d X}.Nonempty :=
  let ⟨r, q, hq, hqr, d, hd, hsucc⟩ := nonempty_packingDimSetIn O X
  ⟨r, q, hq, hqr, d, hd, hsucc.succeedsOn⟩

/-- Relativized effective Hausdorff dimension is nonnegative. -/
theorem effectiveHausdorffDimIn_nonneg (O X : ℕ → Bool) : 0 ≤ effectiveHausdorffDimIn O X :=
  le_csInf (nonempty_hausdorffDimSetIn O X)
    (by rintro _ ⟨q, hq, rfl, -⟩; exact Rat.cast_nonneg.mpr hq)

/-- Relativized effective packing dimension is nonnegative. -/
theorem effectivePackingDimIn_nonneg (O X : ℕ → Bool) : 0 ≤ effectivePackingDimIn O X :=
  le_csInf (nonempty_packingDimSetIn O X)
    (by rintro _ ⟨q, hq, rfl, -⟩; exact Rat.cast_nonneg.mpr hq)

/-- Relativized effective Hausdorff dimension is bounded above by effective packing dimension. -/
theorem effectiveHausdorffDimIn_le_packingDimIn (O X : ℕ → Bool) :
    effectiveHausdorffDimIn O X ≤ effectivePackingDimIn O X :=
  csInf_le_csInf ⟨0, by rintro _ ⟨q, hq, rfl, -⟩; exact Rat.cast_nonneg.mpr hq⟩
    (nonempty_packingDimSetIn O X)
    fun r ⟨q, hq, hqr, d, hd, hsucc⟩ ↦ ⟨q, hq, hqr, d, hd, hsucc.succeedsOn⟩

/-- Relativized effective packing dimension is at most `1`. -/
theorem effectivePackingDimIn_le_one (O X : ℕ → Bool) : effectivePackingDimIn O X ≤ 1 := by
  have hle : ∀ k : ℕ, effectivePackingDimIn O X ≤ 1 + 1 / (2 * ((k : ℝ) + 1)) := fun k ↦ by
    obtain ⟨hq0, d, hd, hsucc⟩ := geomSupergale_witness O X (Nat.succ_pos k)
    have hmem : ((1 + 1 / (2 * ((k + 1 : ℕ) : ℚ)) : ℚ) : ℝ) ∈
        {r : ℝ | ∃ q : ℚ, 0 ≤ q ∧ (q : ℝ) = r ∧
          ∃ d : List Bool → ℝ, IsCESSupergaleIn O q d ∧ StronglySucceedsOn d X} :=
      ⟨_, hq0, rfl, d, hd, hsucc⟩
    have hcs := csInf_le ⟨0, by rintro _ ⟨q, hq, rfl, -⟩; exact Rat.cast_nonneg.mpr hq⟩ hmem
    push_cast at hcs; exact hcs
  have htend : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) + 1 / (2 * ((k : ℝ) + 1)))
      Filter.atTop (nhds 1) := by
    have hadd : Filter.Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) Filter.atTop Filter.atTop :=
      (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1)).congr fun k ↦ by simp
    have h1 : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / (2 * ((k : ℝ) + 1))) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) hadd)
    simpa only [add_zero] using tendsto_const_nhds.add h1
  exact le_of_tendsto_of_tendsto tendsto_const_nhds htend (Filter.Eventually.of_forall hle)

/-- Relativized effective Hausdorff dimension is at most `1`. -/
theorem effectiveHausdorffDimIn_le_one (O X : ℕ → Bool) : effectiveHausdorffDimIn O X ≤ 1 :=
  (effectiveHausdorffDimIn_le_packingDimIn O X).trans (effectivePackingDimIn_le_one O X)

/-- Unrelativized effective Hausdorff dimension is nonnegative. -/
theorem effectiveHausdorffDim_nonneg (X : ℕ → Bool) : 0 ≤ effectiveHausdorffDim X :=
  effectiveHausdorffDimIn_nonneg _ X

/-- Unrelativized effective packing dimension is nonnegative. -/
theorem effectivePackingDim_nonneg (X : ℕ → Bool) : 0 ≤ effectivePackingDim X :=
  effectivePackingDimIn_nonneg _ X

/-- Unrelativized effective Hausdorff dimension is at most effective packing dimension. -/
theorem effectiveHausdorffDim_le_packingDim (X : ℕ → Bool) :
    effectiveHausdorffDim X ≤ effectivePackingDim X := effectiveHausdorffDimIn_le_packingDimIn _ X

/-- Unrelativized effective packing dimension is at most `1`. -/
theorem effectivePackingDim_le_one (X : ℕ → Bool) : effectivePackingDim X ≤ 1 :=
  effectivePackingDimIn_le_one _ X

/-- Unrelativized effective Hausdorff dimension is at most `1`. -/
theorem effectiveHausdorffDim_le_one (X : ℕ → Bool) : effectiveHausdorffDim X ≤ 1 :=
  effectiveHausdorffDimIn_le_one _ X

/-- Effective Hausdorff dimension is antitone in the Turing degree of the oracle:
if `seqOracle O₁ ≤ᵀ seqOracle O₂`, then
`effectiveHausdorffDimIn O₂ X ≤ effectiveHausdorffDimIn O₁ X`. -/
theorem effectiveHausdorffDimIn.of_turingReducible {O₁ O₂ : ℕ → Bool}
    (hred : seqOracle O₁ ≤ᵀ seqOracle O₂) (X : ℕ → Bool) :
    effectiveHausdorffDimIn O₂ X ≤ effectiveHausdorffDimIn O₁ X :=
  csInf_le_csInf ⟨0, by rintro _ ⟨q, hq, rfl, -⟩; exact Rat.cast_nonneg.mpr hq⟩
    (nonempty_hausdorffDimSetIn O₁ X)
    fun r ⟨q, hq, hqr, d, hd, hsucc⟩ ↦ ⟨q, hq, hqr, d, hd.of_turingReducible hred, hsucc⟩

/-- Effective packing dimension is antitone in the Turing degree of the oracle:
if `seqOracle O₁ ≤ᵀ seqOracle O₂`, then
`effectivePackingDimIn O₂ X ≤ effectivePackingDimIn O₁ X`. -/
theorem effectivePackingDimIn.of_turingReducible {O₁ O₂ : ℕ → Bool}
    (hred : seqOracle O₁ ≤ᵀ seqOracle O₂) (X : ℕ → Bool) :
    effectivePackingDimIn O₂ X ≤ effectivePackingDimIn O₁ X :=
  csInf_le_csInf ⟨0, by rintro _ ⟨q, hq, rfl, -⟩; exact Rat.cast_nonneg.mpr hq⟩
    (nonempty_packingDimSetIn O₁ X)
    fun r ⟨q, hq, hqr, d, hd, hsucc⟩ ↦ ⟨q, hq, hqr, d, hd.of_turingReducible hred, hsucc⟩

private lemma seqOracle_const_false_le_turing (O : ℕ → Bool) :
    seqOracle (fun _ ↦ false) ≤ᵀ seqOracle O := by
  rw [seqOracle_const_false]
  exact Set.empty_turingReducible (seqOracle O)

/-- Relativization does not increase effective Hausdorff dimension. -/
theorem effectiveHausdorffDimIn_le_effectiveHausdorffDim (O X : ℕ → Bool) :
    effectiveHausdorffDimIn O X ≤ effectiveHausdorffDim X :=
  effectiveHausdorffDimIn.of_turingReducible (seqOracle_const_false_le_turing O) X

/-- Relativization does not increase effective packing dimension. -/
theorem effectivePackingDimIn_le_effectivePackingDim (O X : ℕ → Bool) :
    effectivePackingDimIn O X ≤ effectivePackingDim X :=
  effectivePackingDimIn.of_turingReducible (seqOracle_const_false_le_turing O) X

private lemma sInf_supergale_eq_sInf_gale (O : ℕ → Bool) {P : (List Bool → ℝ) → Prop}
    (hmono : ∀ d d', (∀ σ, d σ ≤ d' σ) → P d → P d')
    (h2 : ∃ d : List Bool → ℝ, IsCESGaleIn O (2 : ℚ) d ∧ P d) :
    sInf {r : ℝ | ∃ q : ℚ, 0 ≤ q ∧ (q : ℝ) = r ∧
      ∃ d : List Bool → ℝ, IsCESSupergaleIn O q d ∧ P d} =
    sInf {r : ℝ | ∃ q : ℚ, 0 ≤ q ∧ (q : ℝ) = r ∧
      ∃ d : List Bool → ℝ, IsCESGaleIn O q d ∧ P d} := by
  let S_sup :=
    {r : ℝ | ∃ q : ℚ, 0 ≤ q ∧ (q : ℝ) = r ∧ ∃ d : List Bool → ℝ, IsCESSupergaleIn O q d ∧ P d}
  let S_gale :=
    {r : ℝ | ∃ q : ℚ, 0 ≤ q ∧ (q : ℝ) = r ∧ ∃ d : List Bool → ℝ, IsCESGaleIn O q d ∧ P d}
  have hbdd : BddBelow S_sup := ⟨0, by rintro _ ⟨q, hq, rfl, -⟩; exact Rat.cast_nonneg.mpr hq⟩
  have hbdd_gale : BddBelow S_gale := ⟨0, by rintro _ ⟨q, hq, rfl, -⟩; exact Rat.cast_nonneg.mpr hq⟩
  have hgale_ne : S_gale.Nonempty := by
    obtain ⟨d, hd, hP⟩ := h2; exact ⟨((2 : ℚ) : ℝ), 2, by norm_num, rfl, d, hd, hP⟩
  have hsup_ne : S_sup.Nonempty := by
    obtain ⟨r, q, hq, hqr, d, hd, hP⟩ := hgale_ne; exact ⟨r, q, hq, hqr, d, hd.isCESSupergaleIn, hP⟩
  refine le_antisymm
    (csInf_le_csInf hbdd hgale_ne
      fun r ⟨q, hq, hqr, d, hd, hP⟩ ↦ ⟨q, hq, hqr, d, hd.isCESSupergaleIn, hP⟩)
    (le_csInf hsup_ne ?_)
  rintro r ⟨q, hq, rfl, d, hd, hP⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨q', hqq', hq'ε⟩ := exists_rat_btwn (lt_add_of_pos_right (q : ℝ) hε)
  have hqq'_lt : q < q' := Rat.cast_lt.mp hqq'
  obtain ⟨d', hd', hdom⟩ := hd.exists_isCESGaleIn_dominating_of_lt hq hqq'_lt
  have hmem : (q' : ℝ) ∈ S_gale :=
    ⟨q', hq.trans hqq'_lt.le, rfl, d', hd', hmono d d' hdom hP⟩
  exact (csInf_le hbdd_gale hmem).trans hq'ε.le

private lemma two_gale_witness (O X : ℕ → Bool) :
    ∃ d : List Bool → ℝ, IsCESGaleIn O (2 : ℚ) d ∧ StronglySucceedsOn d X := by
  let d : List Bool → ℝ := fun σ ↦ (((2 : ℚ) ^ σ.length : ℚ) : ℝ)
  have hgale : IsSGale (2 : ℚ) d := ⟨fun σ ↦ by dsimp only [d]; positivity, fun σ ↦ by
    have hlen (b : Bool) : (σ ++ [b]).length = σ.length + 1 := List.length_append
    dsimp only [d]; rw [hlen false, hlen true]; push_cast
    rw [Real.rpow_ofNat, pow_succ]; ring⟩
  have hce : IsLeftCEIn O d :=
    IsLeftCE.isLeftCEIn O (isLeftCE_ratCast.comp (computable_rat_pow.comp (Computable.const 2)
      Primrec.list_length.to_comp))
  exact ⟨d, ⟨hgale, hce⟩,
    by rw [stronglySucceedsOn_iff]; simpa [d] using tendsto_pow_atTop_atTop_of_one_lt one_lt_two⟩

/-- Replacing $O$-left-c.e. $s$-supergales by $O$-left-c.e. $s$-gales leaves
`PaperLib.Computability.effectiveHausdorffDimIn` unchanged. -/
theorem effectiveHausdorffDimIn_eq_sInf_gale (O X : ℕ → Bool) :
    effectiveHausdorffDimIn O X =
      sInf {r : ℝ | ∃ q : ℚ, 0 ≤ q ∧ (q : ℝ) = r ∧
        ∃ d : List Bool → ℝ, IsCESGaleIn O q d ∧ SucceedsOn d X} :=
  sInf_supergale_eq_sInf_gale O
    (fun _ _ hdom hsucc B ↦ let ⟨n, hn⟩ := hsucc B; ⟨n, hn.trans (hdom _)⟩)
    (let ⟨d, hd, hsucc⟩ := two_gale_witness O X; ⟨d, hd, hsucc.succeedsOn⟩)

/-- Replacing $O$-left-c.e. $s$-supergales by $O$-left-c.e. $s$-gales leaves
`PaperLib.Computability.effectivePackingDimIn` unchanged. -/
theorem effectivePackingDimIn_eq_sInf_gale (O X : ℕ → Bool) :
    effectivePackingDimIn O X =
      sInf {r : ℝ | ∃ q : ℚ, 0 ≤ q ∧ (q : ℝ) = r ∧
        ∃ d : List Bool → ℝ, IsCESGaleIn O q d ∧ StronglySucceedsOn d X} :=
  sInf_supergale_eq_sInf_gale O (fun _ _ hdom hsucc ↦ hsucc.mono hdom) (two_gale_witness O X)

private lemma not_succeedsOn_of_isSSupergale_zero {d : List Bool → ℝ}
    (hd : IsSSupergale 0 d) (X : ℕ → Bool) : ¬ SucceedsOn d X := by
  have hle : ∀ n : ℕ, d (prefixWord X n) ≤ d [] := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [prefixWord_succ]; have hstep := hd.step_le (prefixWord X n)
      rw [Real.rpow_zero, one_mul] at hstep
      cases X n <;> [linarith [hd.nonneg (prefixWord X n ++ [true])];
        linarith [hd.nonneg (prefixWord X n ++ [false])]]
  intro hsucc; obtain ⟨n, hn⟩ := hsucc (d [] + 1); linarith [hle n]

private lemma sInf_supergale_le_iff {O X : ℕ → Bool} {P : (List Bool → ℝ) → Prop}
    (hsucc : ∀ d, P d → SucceedsOn d X)
    (hne : {r : ℝ | ∃ q : ℚ, 0 ≤ q ∧ (q : ℝ) = r ∧
      ∃ d : List Bool → ℝ, IsCESSupergaleIn O q d ∧ P d}.Nonempty) {α : ℝ} :
    sInf {r : ℝ | ∃ q : ℚ, 0 ≤ q ∧ (q : ℝ) = r ∧
        ∃ d : List Bool → ℝ, IsCESSupergaleIn O q d ∧ P d} ≤ α ↔
      ∀ q : ℚ, 0 ≤ q → α < (q : ℝ) → ∃ d : List Bool → ℝ, IsCESSupergaleIn O q d ∧ P d := by
  have hbdd : BddBelow {r : ℝ | ∃ q : ℚ, 0 ≤ q ∧ (q : ℝ) = r ∧
      ∃ d : List Bool → ℝ, IsCESSupergaleIn O q d ∧ P d} :=
    ⟨0, by rintro _ ⟨q, hq, rfl, -⟩; exact Rat.cast_nonneg.mpr hq⟩
  refine ⟨fun hle q hq hαq ↦ ?_, fun H ↦ ?_⟩
  · obtain ⟨r, ⟨q₀, hq₀, rfl, d, hd, hP⟩, hrq⟩ := (csInf_lt_iff hbdd hne).mp (hle.trans_lt hαq)
    exact ⟨d, hd.mono_exp hrq.le, hP⟩
  · rcases lt_or_ge α 0 with hα | hα
    · obtain ⟨d, hd, hP⟩ := H 0 le_rfl (by exact_mod_cast hα : α < ((0 : ℚ) : ℝ))
      have hd0 : IsSSupergale 0 d := by simpa using hd.1
      exact absurd (hsucc d hP) (not_succeedsOn_of_isSSupergale_zero hd0 X)
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨q, hαq, hqε⟩ := exists_rat_btwn (lt_add_of_pos_right α hε)
      have hq0 : 0 ≤ q := Rat.cast_nonneg.mp (hα.trans hαq.le)
      obtain ⟨d, hd, hP⟩ := H q hq0 hαq
      have hmem : (q : ℝ) ∈ {r : ℝ | ∃ q₀ : ℚ, 0 ≤ q₀ ∧ (q₀ : ℝ) = r ∧
          ∃ d : List Bool → ℝ, IsCESSupergaleIn O q₀ d ∧ P d} := ⟨q, hq0, rfl, d, hd, hP⟩
      exact (csInf_le hbdd hmem).trans hqε.le

private lemma effectiveHausdorffDimIn_le_iff {O X : ℕ → Bool} {α : ℝ} :
    effectiveHausdorffDimIn O X ≤ α ↔
      ∀ q : ℚ, 0 ≤ q → α < (q : ℝ) → ∃ d : List Bool → ℝ, IsCESSupergaleIn O q d ∧ SucceedsOn d X :=
  sInf_supergale_le_iff (fun _ h ↦ h) (nonempty_hausdorffDimSetIn O X)

private lemma effectivePackingDimIn_le_iff {O X : ℕ → Bool} {α : ℝ} :
    effectivePackingDimIn O X ≤ α ↔
      ∀ q : ℚ, 0 ≤ q → α < (q : ℝ) →
        ∃ d : List Bool → ℝ, IsCESSupergaleIn O q d ∧ StronglySucceedsOn d X :=
  sInf_supergale_le_iff (fun _ h ↦ h.succeedsOn) (nonempty_packingDimSetIn O X)

end EffectiveDimensions

section MayordomoFormula

private lemma bddBelow_prefixComplexity_div (X : ℕ → Bool) :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
      (fun n : ℕ ↦ (prefixComplexity (prefixWord X n) : ℝ) / (n : ℝ)) :=
  ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun _ ↦
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))⟩

private lemma bddAbove_prefixComplexity_div (X : ℕ → Bool) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun n : ℕ ↦ (prefixComplexity (prefixWord X n) : ℝ) / (n : ℝ)) := by
  obtain ⟨c, hc⟩ := prefixComplexity_le_length_add_two_log
  refine ⟨(c + 3 : ℕ),
    Filter.eventually_map.mpr ((Filter.eventually_gt_atTop 0).mono fun n hn ↦ ?_)⟩
  have h1 := hc (prefixWord X n)
  have hlog : Nat.log2 n ≤ n := Nat.log2_le_self n
  have hnat : prefixComplexity (prefixWord X n) ≤ (c + 3) * n := by
    rw [length_prefixWord] at h1; nlinarith
  have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  change (prefixComplexity (prefixWord X n) : ℝ) / (n : ℝ) ≤ ((c + 3 : ℕ) : ℝ)
  rw [div_le_iff₀ hn_r]; exact_mod_cast hnat

private lemma exists_isCESSupergale_of_rat_lt {r q : ℚ} (hr : 0 < r) (hrq : r < q) :
    ∃ d : List Bool → ℝ, IsCESSupergaleIn (fun _ ↦ false) (q : ℝ) d ∧
      ∀ τ : List Bool, (prefixComplexity τ : ℝ) ≤ (r : ℝ) * (τ.length : ℝ) →
        (2 : ℝ) ^ (((q : ℝ) - (r : ℝ)) * (τ.length : ℝ)) ≤ d τ := by
  let P : List Bool → Prop := fun τ ↦ (prefixComplexity τ : ℝ) ≤ (r : ℝ) * (τ.length : ℝ)
  have hP_re : REPredIn {seqOracle (fun _ ↦ false)} P := by
    let A : ℕ := r.num.natAbs; let B : ℕ := r.den
    have hnum_z : (A : ℤ) = r.num := by have h := Rat.num_pos.mpr hr; dsimp only [A]; omega
    have hA_eq : (A : ℝ) = (r.num : ℝ) := by exact_mod_cast hnum_z
    have hB_pos : (0 : ℝ) < B := Nat.cast_pos.mpr r.den_pos
    have hmap : Computable (fun τ : List Bool ↦ (τ, (A * τ.length) / B)) :=
      Computable.id.pair (Primrec.nat_div.to_comp.comp
        (Primrec.nat_mul.to_comp.comp (Computable.const A) Primrec.list_length.to_comp)
        (Computable.const B))
    refine ((PaperLib.Computability.REPred.rePredIn rePred_prefixComplexity_le).preimage
      hmap.computableIn).of_eq fun τ ↦ ?_
    change prefixComplexity τ ≤ (A * τ.length) / B ↔ P τ
    rw [Nat.le_div_iff_mul_le r.den_pos]
    have hcast : ((prefixComplexity τ * B : ℕ) : ℝ) ≤ ((A * τ.length : ℕ) : ℝ) ↔ P τ := by
      dsimp only [P]; rw [Nat.cast_mul, Nat.cast_mul, hA_eq]
      have hr_eq : (r : ℝ) = (r.num : ℝ) / (B : ℝ) := Rat.cast_def r
      rw [hr_eq, div_mul_eq_mul_div, mul_comm (r.num : ℝ) _, le_div_iff₀ hB_pos]
    exact Nat.cast_le.symm.trans hcast
  classical
  let term (τ σ : List Bool) : ℝ :=
    if P τ ∧ σ <+: τ then (2 : ℝ) ^ ((q : ℝ) * (σ.length : ℝ) - (r : ℝ) * (τ.length : ℝ)) else 0
  have hterm_nonneg (τ σ : List Bool) : 0 ≤ term τ σ := by
    dsimp only [term]; split_ifs <;> positivity
  have hsum_nil : Summable (fun τ : List Bool ↦ term τ []) := by
    refine Summable.of_nonneg_of_le (fun τ ↦ hterm_nonneg τ []) (fun τ ↦ ?_)
      summable_two_inv_pow_prefixComplexity
    dsimp only [term]; split_ifs with h
    · simp only [List.length_nil, CharP.cast_eq_zero, mul_zero, zero_sub]
      have hexp_le : -((r : ℝ) * (τ.length : ℝ)) ≤ -((prefixComplexity τ : ℕ) : ℝ) := by
        linarith [h.1]
      have hpow_le : (2 : ℝ) ^ (-((r : ℝ) * (τ.length : ℝ))) ≤
          (2 : ℝ) ^ (-((prefixComplexity τ : ℕ) : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two hexp_le
      have hpow_eq : (2 : ℝ) ^ (-((prefixComplexity τ : ℕ) : ℝ)) =
          (2 : ℝ)⁻¹ ^ prefixComplexity τ := by
        rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, inv_pow]
      exact hpow_le.trans_eq hpow_eq
    · positivity
  have hsum_apply (σ : List Bool) : Summable (fun τ : List Bool ↦ term τ σ) := by
    refine Summable.of_nonneg_of_le (fun τ ↦ hterm_nonneg τ σ) (fun τ ↦ ?_)
      (hsum_nil.mul_left ((2 : ℝ) ^ ((q : ℝ) * (σ.length : ℝ))))
    dsimp only [term]; split_ifs with h1 h2
    · simp only [List.length_nil, CharP.cast_eq_zero, mul_zero, zero_sub]
      rw [sub_eq_add_neg, Real.rpow_add two_pos]
    · exact absurd ⟨h1.1, List.nil_prefix⟩ h2
    · positivity
    · positivity
  let d : List Bool → ℝ := fun σ ↦ ∑' τ : List Bool, term τ σ
  have hd_super : IsSSupergale (q : ℝ) d := by
    refine ⟨fun σ ↦ tsum_nonneg fun τ ↦ hterm_nonneg τ σ, fun σ ↦ ?_⟩
    dsimp only [d]; rw [← (hsum_apply (σ ++ [false])).tsum_add (hsum_apply (σ ++ [true]))]
    have hstep (τ : List Bool) :
        term τ (σ ++ [false]) + term τ (σ ++ [true]) ≤ (2 : ℝ) ^ (q : ℝ) * term τ σ := by
      by_cases hστ : σ <+: τ
      · rcases hστ with ⟨u, rfl⟩
        have hlen (b : Bool) :
            (2 : ℝ) ^ ((q : ℝ) * (((σ ++ [b]).length : ℕ) : ℝ) -
              (r : ℝ) * (((σ ++ u).length : ℕ) : ℝ)) =
              (2 : ℝ) ^ (q : ℝ) *
                (2 : ℝ) ^ ((q : ℝ) * (σ.length : ℝ) - (r : ℝ) * (((σ ++ u).length : ℕ) : ℝ)) := by
          simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
          rw [show (q : ℝ) * ((σ.length : ℝ) + 1) - (r : ℝ) * ((σ.length : ℝ) + (u.length : ℝ)) =
            (q : ℝ) + ((q : ℝ) * (σ.length : ℝ) -
              (r : ℝ) * ((σ.length : ℝ) + (u.length : ℝ))) by ring,
            Real.rpow_add two_pos]
        by_cases hP : P (σ ++ u)
        · rcases u with _ | ⟨b, v⟩
          · have hf : ¬ (σ ++ [false] <+: σ) := fun h ↦ by have := h.length_le; simp at this
            have ht : ¬ (σ ++ [true] <+: σ) := fun h ↦ by have := h.length_le; simp at this
            simp only [List.append_nil] at hP
            simp only [List.append_nil, term, hf, ht, List.prefix_refl, and_true, and_false,
              ↓reduceIte, add_zero, hP]
            have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (q : ℝ) :=
              Real.one_le_rpow one_le_two (Rat.cast_nonneg.mpr (hr.le.trans hrq.le))
            have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ ((q : ℝ) * (σ.length : ℝ) - (r : ℝ) * (σ.length : ℝ)) :=
              Real.rpow_nonneg zero_le_two _
            nlinarith
          · cases b
            · have hf : σ ++ [false] <+: σ ++ false :: v := ⟨v, by simp⟩
              have ht : ¬ (σ ++ [true] <+: σ ++ false :: v) := fun ⟨w, hw⟩ ↦ by
                rw [List.append_assoc] at hw; have hc := List.append_cancel_left hw; simp at hc
              simp only [term, hP, hf, ht, List.prefix_append, and_true, and_false, ↓reduceIte,
                add_zero, hlen false, le_refl]
            · have ht : σ ++ [true] <+: σ ++ true :: v := ⟨v, by simp⟩
              have hf : ¬ (σ ++ [false] <+: σ ++ true :: v) := fun ⟨w, hw⟩ ↦ by
                rw [List.append_assoc] at hw; have hc := List.append_cancel_left hw; simp at hc
              simp only [term, hP, hf, ht, List.prefix_append, and_true, and_false, ↓reduceIte,
                zero_add, hlen true, le_refl]
        · simp [term, hP]
      · have hf : ¬ (σ ++ [false] <+: τ) := fun h ↦ hστ ((List.prefix_append σ [false]).trans h)
        have ht : ¬ (σ ++ [true] <+: τ) := fun h ↦ hστ ((List.prefix_append σ [true]).trans h)
        simp [term, hστ, hf, ht]
    exact (Summable.tsum_le_tsum hstep ((hsum_apply (σ ++ [false])).add (hsum_apply (σ ++ [true])))
      ((hsum_apply σ).mul_left ((2 : ℝ) ^ (q : ℝ)))).trans_eq tsum_mul_left
  have hd_ce : IsLeftCEIn (fun _ ↦ false) d := by
    let P' : List Bool → List Bool → Prop := fun τ σ ↦ P τ ∧ σ <+: τ
    have hP' : REPredIn {seqOracle (fun _ ↦ false)} (fun p : List Bool × List Bool ↦ P' p.1 p.2) :=
      (hP_re.preimage ComputableIn.fst).and
        (rePredIn_of_computable_bool (fun _ ↦ false)
          ((List.primrecRel_isPrefix (α := Bool)).comp Primrec.snd Primrec.fst).decide.to_comp
          fun _ ↦ by simp)
    let expQ : List Bool → List Bool → ℚ := fun τ σ ↦ q * (σ.length : ℤ) - r * (τ.length : ℤ)
    have hexp : Computable (fun p : List Bool × List Bool ↦ expQ p.1 p.2) :=
      computable_rat_sub.comp
        (computable_rat_mul.comp (Computable.const q)
          (computable_rat_ofNat.comp (Primrec.list_length.to_comp.comp Computable.snd)))
        (computable_rat_mul.comp (Computable.const r)
          (computable_rat_ofNat.comp (Primrec.list_length.to_comp.comp Computable.fst)))
    have hterm_eq (τ σ : List Bool) :
        term τ σ = @ite ℝ (P' τ σ) (Classical.propDecidable (P' τ σ))
          ((2 : ℝ) ^ (expQ τ σ : ℝ) * ((1 : ℚ) : ℝ)) 0 := by
      dsimp only [term, P', expQ]; split_ifs <;> [simp; rfl]
    rw [show d = fun σ ↦ ∑' τ : List Bool,
        @ite ℝ (P' τ σ) (Classical.propDecidable (P' τ σ))
          ((2 : ℝ) ^ (expQ τ σ : ℝ) * ((1 : ℚ) : ℝ)) 0 from
      funext fun σ ↦ tsum_congr fun τ ↦ hterm_eq τ σ]
    exact isLeftCEIn_tsum_two_rpow_mul (P := P') hP' hexp (fun _ ↦ by norm_num)
      (isLeftCEIn_const_rat (fun _ ↦ false) 1) fun σ ↦ (hsum_apply σ).congr fun τ ↦ hterm_eq τ σ
  refine ⟨d, ⟨hd_super, hd_ce⟩, fun τ hP ↦ ?_⟩
  have hself : term τ τ = (2 : ℝ) ^ (((q : ℝ) - (r : ℝ)) * (τ.length : ℝ)) := by
    simp only [term, List.prefix_refl, and_true, sub_mul]
    exact ite_eq_left_iff.mpr fun h ↦ absurd hP h
  exact hself ▸ (hsum_apply τ).le_tsum τ fun σ _ ↦ hterm_nonneg σ τ

/-- Upper bound in Mayordomo's theorem: `effectiveHausdorffDim X` is at most
`Filter.liminf (fun n : ℕ ↦ (prefixComplexity (prefixWord X n) : ℝ) / n) Filter.atTop`. -/
theorem effectiveHausdorffDim_le_liminf_prefixComplexity (X : ℕ → Bool) :
    effectiveHausdorffDim X ≤ Filter.liminf
      (fun n : ℕ ↦ (prefixComplexity (prefixWord X n) : ℝ) / (n : ℝ)) Filter.atTop := by
  rw [effectiveHausdorffDim_def, effectiveHausdorffDimIn_le_iff]; intro q hq hlt
  rcases eq_or_lt_of_le hq with rfl | hq_pos
  · rw [Rat.cast_zero] at hlt
    exact absurd hlt (not_lt.mpr (Filter.le_liminf_of_le
      (bddAbove_prefixComplexity_div X).isCoboundedUnder_ge
      (Filter.Eventually.of_forall
        fun (n : ℕ) ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))))
  · obtain ⟨r, hr_gt, hr_lt⟩ := exists_rat_btwn (max_lt hlt (Rat.cast_pos.mpr hq_pos))
    obtain ⟨d, hd, hdom⟩ := exists_isCESSupergale_of_rat_lt
      (Rat.cast_pos.mp ((le_max_right _ 0).trans_lt hr_gt)) (Rat.cast_lt.mp hr_lt)
    refine ⟨d, hd, fun B ↦ ?_⟩
    have hfreq :=
      Filter.frequently_lt_of_liminf_lt (bddAbove_prefixComplexity_div X).isCoboundedUnder_ge
        ((le_max_left _ 0).trans_lt hr_gt)
    have hq_sub : 0 < (q : ℝ) - (r : ℝ) := sub_pos.mpr hr_lt
    have htend0 : Filter.Tendsto (fun n : ℕ ↦ ((2 : ℝ) ^ ((q : ℝ) - (r : ℝ))) ^ n)
        Filter.atTop Filter.atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (Real.one_lt_rpow one_lt_two hq_sub)
    have htend : Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (((q : ℝ) - (r : ℝ)) * (n : ℝ)))
        Filter.atTop Filter.atTop := htend0.congr fun n ↦ by
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
    obtain ⟨n, hn_lt, hn_B, hn_pos⟩ :=
      (hfreq.and_eventually
        (((Filter.tendsto_atTop.mp htend) B).and (Filter.eventually_gt_atTop 0))).exists
    have hP : (prefixComplexity (prefixWord X n) : ℝ) ≤
        (r : ℝ) * ((prefixWord X n).length : ℝ) := by
      rw [length_prefixWord]; exact ((div_lt_iff₀ (Nat.cast_pos.mpr hn_pos)).mp hn_lt).le
    exact ⟨n, hn_B.trans (by simpa [length_prefixWord] using hdom (prefixWord X n) hP)⟩

/-- Upper bound in Mayordomo's packing dimension theorem: `effectivePackingDim X` is at most
`Filter.limsup (fun n : ℕ ↦ (prefixComplexity (prefixWord X n) : ℝ) / n) Filter.atTop`. -/
theorem effectivePackingDim_le_limsup_prefixComplexity (X : ℕ → Bool) :
    effectivePackingDim X ≤ Filter.limsup
      (fun n : ℕ ↦ (prefixComplexity (prefixWord X n) : ℝ) / (n : ℝ)) Filter.atTop := by
  rw [effectivePackingDim_def, effectivePackingDimIn_le_iff]; intro q hq hlt
  rcases eq_or_lt_of_le hq with rfl | hq_pos
  · rw [Rat.cast_zero] at hlt
    exact absurd hlt (not_lt.mpr (Filter.le_limsup_of_frequently_le
      (Filter.Frequently.of_forall fun (n : ℕ) ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (bddAbove_prefixComplexity_div X)))
  · obtain ⟨r, hr_gt, hr_lt⟩ := exists_rat_btwn (max_lt hlt (Rat.cast_pos.mpr hq_pos))
    obtain ⟨d, hd, hdom⟩ := exists_isCESSupergale_of_rat_lt
      (Rat.cast_pos.mp ((le_max_right _ 0).trans_lt hr_gt)) (Rat.cast_lt.mp hr_lt)
    refine ⟨d, hd, ?_⟩; rw [stronglySucceedsOn_iff]
    have hev_P : ∀ᶠ n in Filter.atTop,
        (prefixComplexity (prefixWord X n) : ℝ) ≤ (r : ℝ) * ((prefixWord X n).length : ℝ) :=
      ((Filter.eventually_lt_of_limsup_lt ((le_max_left _ 0).trans_lt hr_gt)
        (bddAbove_prefixComplexity_div X)).and (Filter.eventually_gt_atTop 0)).mono
        fun n ⟨hn_lt, hn_pos⟩ ↦ by
        rw [length_prefixWord]; exact ((div_lt_iff₀ (Nat.cast_pos.mpr hn_pos)).mp hn_lt).le
    have hq_sub : 0 < (q : ℝ) - (r : ℝ) := sub_pos.mpr hr_lt
    have htend0 : Filter.Tendsto (fun n : ℕ ↦ ((2 : ℝ) ^ ((q : ℝ) - (r : ℝ))) ^ n)
        Filter.atTop Filter.atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (Real.one_lt_rpow one_lt_two hq_sub)
    have htend : Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (((q : ℝ) - (r : ℝ)) * (n : ℝ)))
        Filter.atTop Filter.atTop := htend0.congr fun n ↦ by
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
    exact Filter.tendsto_atTop_mono' Filter.atTop
      (hev_P.mono fun n hn ↦ by simpa [length_prefixWord] using hdom (prefixWord X n) hn) htend

private lemma exists_prefixComplexity_le_of_isCESSupergale {q : ℚ} (hq : 0 ≤ q)
    {d : List Bool → ℝ} (hd : IsCESSupergaleIn (fun _ ↦ false) (q : ℝ) d) (hd0 : d [] < 1) :
    ∃ c : ℕ, ∀ τ : List Bool, (1 : ℝ) < d τ →
      (prefixComplexity τ : ℝ) ≤
        (q : ℝ) * (τ.length : ℝ) + (2 * (bitLen τ.length : ℝ) + (c : ℝ)) := by
  let q_num : ℕ := q.num.natAbs; let q_den : ℕ := q.den
  have hq_eq : (q : ℝ) = (q_num : ℝ) / (q_den : ℝ) := by
    have hnum_z : (q_num : ℤ) = q.num := by
      have h := Rat.num_nonneg.mpr hq; dsimp only [q_num]; omega
    have hnum : (q_num : ℝ) = (q.num : ℝ) := by exact_mod_cast hnum_z
    rw [Rat.cast_def, ← hnum]
  let cLen : ℕ → ℕ := fun L ↦ (q_num * L + q_den - 1) / q_den
  let mLen : List Bool → ℕ := fun τ ↦ cLen τ.length + 2 * bitLen τ.length + 2
  have hcLen_ge (L : ℕ) : (q : ℝ) * (L : ℝ) ≤ (cLen L : ℝ) := by
    have hnat : q_num * L ≤ cLen L * q_den := by
      by_contra hlt; push Not at hlt
      have h1 : (cLen L + 1) * q_den ≤ q_num * L + q_den - 1 := by
        rw [add_mul, one_mul]; exact Nat.le_sub_one_of_lt (Nat.add_lt_add_right hlt q_den)
      exact Nat.not_succ_le_self (cLen L) ((Nat.le_div_iff_mul_le q.den_pos).mpr h1)
    have hr : (q_num : ℝ) * (L : ℝ) ≤ (cLen L : ℝ) * (q_den : ℝ) := by exact_mod_cast hnat
    rw [hq_eq, div_mul_eq_mul_div, div_le_iff₀ (Nat.cast_pos.mpr q.den_pos)]
    exact hr
  have hcLen_le (L : ℕ) : (cLen L : ℝ) ≤ (q : ℝ) * (L : ℝ) + 1 := by
    have hnat : cLen L * q_den ≤ q_num * L + q_den := by
      dsimp only [cLen]; rw [mul_comm]
      exact (Nat.mul_div_le _ _).trans (Nat.sub_le _ 1)
    have hr : (cLen L : ℝ) * (q_den : ℝ) ≤ (q_num : ℝ) * (L : ℝ) + (q_den : ℝ) := by
      exact_mod_cast hnat
    have hq_den_pos : (0 : ℝ) < (q_den : ℝ) := Nat.cast_pos.mpr q.den_pos
    rw [hq_eq, div_mul_eq_mul_div]
    have hmul : ((q_num : ℝ) * (L : ℝ) / (q_den : ℝ) + 1) * (q_den : ℝ) =
        (q_num : ℝ) * (L : ℝ) + (q_den : ℝ) := by field_simp
    nlinarith
  let S : Set (ℕ × List Bool) := {p | (1 : ℝ) < d p.2 ∧ p.1 = mLen p.2}
  have hS : REPred (· ∈ S) := by
    have h1 : REPredIn {seqOracle (fun _ ↦ false)} (fun p : ℕ × List Bool ↦ (1 : ℝ) < d p.2) :=
      ((rePredIn_gt_rat_of_isLeftCEIn hd.2 (Computable.const (1 : ℚ)).computableIn).preimage
        ComputableIn.snd).of_eq fun _ ↦ by simp
    have hm : Primrec mLen :=
      Primrec.nat_add.comp
        (Primrec.nat_add.comp
          (Primrec.nat_div.comp
            (Primrec.nat_sub.comp
              (Primrec.nat_add.comp
                (Primrec.nat_mul.comp (Primrec.const q_num) Primrec.list_length)
                (Primrec.const q_den))
              (Primrec.const 1))
            (Primrec.const q_den))
          (Primrec.nat_mul.comp (Primrec.const 2) (primrec_bitLen.comp Primrec.list_length)))
        (Primrec.const 2)
    have h2 : REPredIn {seqOracle (fun _ ↦ false)} (fun p : ℕ × List Bool ↦ p.1 = mLen p.2) :=
      rePredIn_of_computable_bool (fun _ ↦ false)
        (Primrec.eq.comp Primrec.fst (hm.comp Primrec.snd)).decide.to_comp
        fun _ ↦ by simp
    exact rePredIn_seqOracle_const_false_iff.mp (h1.and h2)
  have hkraft : (∑' p : S, (2 : ℝ≥0∞)⁻¹ ^ p.1.1) ≤ 1 := by
    rw [tsum_eq_iSup_sum]; refine iSup_le fun F ↦ ?_
    let T : Finset (List Bool) := F.image (·.1.2)
    have hsum_eq : ∑ p ∈ F, (2 : ℝ≥0∞)⁻¹ ^ p.1.1 = ∑ τ ∈ T, (2 : ℝ≥0∞)⁻¹ ^ mLen τ := by
      rw [Finset.sum_image fun p _ q' _ h ↦
        Subtype.ext (Prod.ext (p.2.2.trans (h ▸ q'.2.2.symm)) h)]
      exact Finset.sum_congr rfl fun p _ ↦ by rw [p.2.2]
    rw [hsum_eq]
    have hreal : ∑ τ ∈ T, (2 : ℝ)⁻¹ ^ mLen τ ≤ 1 := by
      have hterm : ∀ τ ∈ T, (2 : ℝ)⁻¹ ^ mLen τ ≤
          (2 : ℝ)⁻¹ * (τ.length + 1 : ℝ)⁻¹ ^ 2 * ((2 : ℝ) ^ (-(q : ℝ) * (τ.length : ℝ)) * d τ) :=
        fun τ hτ ↦ by
        obtain ⟨⟨⟨M, τ'⟩, hpS⟩, hpF, rfl⟩ := Finset.mem_image.mp hτ
        dsimp only
        have hbit : (2 : ℝ)⁻¹ ^ (2 * bitLen τ'.length) ≤ (τ'.length + 1 : ℝ)⁻¹ ^ 2 := by
          have hr : ((τ'.length + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ bitLen τ'.length := by
            exact_mod_cast lt_two_pow_bitLen τ'.length
          have hinv : (2 : ℝ)⁻¹ ^ bitLen τ'.length ≤ ((τ'.length : ℝ) + 1)⁻¹ := by
            rw [inv_pow]; exact inv_anti₀ (by positivity) (by simpa using hr)
          rw [mul_comm 2 (bitLen τ'.length), pow_mul]
          exact pow_le_pow_left₀ (by positivity) hinv 2
        have hc : (2 : ℝ)⁻¹ ^ cLen τ'.length ≤ (2 : ℝ) ^ (-(q : ℝ) * (τ'.length : ℝ)) := by
          rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg zero_le_two, neg_mul]
          exact Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg (hcLen_ge τ'.length))
        have hsplit : (2 : ℝ)⁻¹ ^ mLen τ' =
            (2 : ℝ)⁻¹ ^ 2 * (2 : ℝ)⁻¹ ^ (2 * bitLen τ'.length) * (2 : ℝ)⁻¹ ^ cLen τ'.length := by
          dsimp only [mLen]; rw [pow_add, pow_add]; ring
        rw [hsplit]
        calc (2 : ℝ)⁻¹ ^ 2 * (2 : ℝ)⁻¹ ^ (2 * bitLen τ'.length) * (2 : ℝ)⁻¹ ^ cLen τ'.length
            ≤ (2 : ℝ)⁻¹ * (τ'.length + 1 : ℝ)⁻¹ ^ 2 *
                ((2 : ℝ) ^ (-(q : ℝ) * (τ'.length : ℝ)) * 1) := by
              rw [mul_one]
              exact mul_le_mul (mul_le_mul (by norm_num) hbit (by positivity) (by positivity))
                hc (by positivity) (by positivity)
          _ ≤ (2 : ℝ)⁻¹ * (τ'.length + 1 : ℝ)⁻¹ ^ 2 *
                ((2 : ℝ) ^ (-(q : ℝ) * (τ'.length : ℝ)) * d τ') := by
              have hdτ : (1 : ℝ) ≤ d τ' := hpS.1.le; gcongr
      let N := T.sup List.length + 1
      have hdisj : (↑(Finset.range N) : Set ℕ).PairwiseDisjoint stringsOfLength :=
        fun m _ k _ hmk ↦ by
          rw [Function.onFun, Finset.disjoint_left]; intro τ hm hk
          exact hmk ((mem_stringsOfLength.mp hm).symm.trans (mem_stringsOfLength.mp hk))
      calc ∑ τ ∈ T, (2 : ℝ)⁻¹ ^ mLen τ
          ≤ ∑ τ ∈ T, (2 : ℝ)⁻¹ * (τ.length + 1 : ℝ)⁻¹ ^ 2 *
              ((2 : ℝ) ^ (-(q : ℝ) * (τ.length : ℝ)) * d τ) := Finset.sum_le_sum hterm
        _ ≤ ∑ τ ∈ stringsLengthLt N, (2 : ℝ)⁻¹ * (τ.length + 1 : ℝ)⁻¹ ^ 2 *
              ((2 : ℝ) ^ (-(q : ℝ) * (τ.length : ℝ)) * d τ) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun τ hτ ↦ mem_stringsLengthLt.mpr (Nat.lt_succ_of_le (Finset.le_sup hτ)))
              fun τ _ _ ↦ mul_nonneg (by positivity)
                (mul_nonneg (Real.rpow_nonneg zero_le_two _) (hd.1.nonneg τ))
        _ = ∑ L ∈ Finset.range N, (2 : ℝ)⁻¹ * ((L + 1 : ℕ) : ℝ)⁻¹ ^ 2 *
              ∑ τ ∈ stringsOfLength L, (2 : ℝ) ^ (-(q : ℝ) * (L : ℝ)) * d τ := by
            rw [stringsLengthLt_def, Finset.sum_biUnion hdisj]
            refine Finset.sum_congr rfl fun L _ ↦ ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun τ hτ ↦ ?_
            rw [mem_stringsOfLength.mp hτ]; push_cast; rfl
        _ ≤ ∑ L ∈ Finset.range N, (2 : ℝ)⁻¹ * ((L + 1 : ℕ) : ℝ)⁻¹ ^ 2 * d [] :=
            Finset.sum_le_sum fun L _ ↦
              mul_le_mul_of_nonneg_left (hd.1.sum_two_rpow_neg_mul_le L) (by positivity)
        _ ≤ (∑ L ∈ Finset.range N, (2 : ℝ)⁻¹ * ((L + 1 : ℕ) : ℝ)⁻¹ ^ 2) * 1 := by
            rw [← Finset.sum_mul]
            exact mul_le_mul_of_nonneg_left hd0.le (Finset.sum_nonneg fun _ _ ↦ by positivity)
        _ ≤ 1 := by simpa using sum_half_inv_sq_le_one N
    have hcast_sum :
        (∑ τ ∈ T, (2 : ℝ≥0∞)⁻¹ ^ mLen τ) = ENNReal.ofReal (∑ τ ∈ T, (2 : ℝ)⁻¹ ^ mLen τ) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
      exact Finset.sum_congr rfl fun τ _ ↦ by
        rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos zero_lt_two,
          ENNReal.ofReal_ofNat]
    rw [hcast_sum]; exact ENNReal.ofReal_le_one.mpr hreal
  obtain ⟨C, hC⟩ := exists_prefixComplexity_le_of_rePred_kraft hS hkraft
  refine ⟨C + 3, fun τ hτ ↦ ?_⟩
  have h1r : (prefixComplexity τ : ℝ) ≤ (mLen τ : ℝ) + (C : ℝ) := by
    exact_mod_cast hC (mLen τ) τ ⟨hτ, rfl⟩
  have h2 : (mLen τ : ℝ) ≤ (q : ℝ) * (τ.length : ℝ) + 1 + 2 * (bitLen τ.length : ℝ) + 2 := by
    dsimp only [mLen]; push_cast; linarith [hcLen_le τ.length]
  push_cast; linarith

private lemma liminf_div_le_of_frequently_le {u v : ℕ → ℝ} {a : ℝ} (hu0 : ∀ n, 0 ≤ u n)
    (hu_above : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n : ℕ ↦ u n / (n : ℝ)))
    (hu : ∃ᶠ n in Filter.atTop, u n ≤ a * (n : ℝ) + v n)
    (hv : Filter.Tendsto (fun n : ℕ ↦ v n / (n : ℝ)) Filter.atTop (nhds 0)) :
    Filter.liminf (fun n : ℕ ↦ u n / (n : ℝ)) Filter.atTop ≤ a := by
  have hbdd_below : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (fun n : ℕ ↦ u n / (n : ℝ)) :=
    ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun n ↦
      div_nonneg (hu0 n) (Nat.cast_nonneg n))⟩
  refine (Filter.liminf_le_iff' hu_above.isCoboundedUnder_ge hbdd_below).mpr fun y hy ↦ ?_
  have hev : ∀ᶠ n in Filter.atTop, a + v n / (n : ℝ) ≤ y :=
    ((by simpa using tendsto_const_nhds.add hv :
      Filter.Tendsto (fun n : ℕ ↦ a + v n / (n : ℝ)) Filter.atTop (nhds a)).eventually
        (Iio_mem_nhds hy)).mono fun _ h ↦ h.le
  exact (hu.and_eventually (hev.and (Filter.eventually_gt_atTop 0))).mono
    fun n ⟨hn, hvy, hn_pos⟩ ↦ by
      have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
      calc u n / (n : ℝ) ≤ (a * (n : ℝ) + v n) / (n : ℝ) := div_le_div_of_nonneg_right hn hn_r.le
        _ = a + v n / (n : ℝ) := by field_simp
        _ ≤ y := hvy

private lemma limsup_div_le_of_le {u v : ℕ → ℝ} {a : ℝ} (hu0 : ∀ n, 0 ≤ u n)
    (hu : ∀ᶠ n in Filter.atTop, u n ≤ a * (n : ℝ) + v n)
    (hv : Filter.Tendsto (fun n : ℕ ↦ v n / (n : ℝ)) Filter.atTop (nhds 0)) :
    Filter.limsup (fun n : ℕ ↦ u n / (n : ℝ)) Filter.atTop ≤ a := by
  have hle : ∀ᶠ n in Filter.atTop, u n / (n : ℝ) ≤ a + v n / (n : ℝ) := by
    filter_upwards [hu, Filter.eventually_gt_atTop 0] with n hn hn_pos
    have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    calc u n / (n : ℝ) ≤ (a * (n : ℝ) + v n) / (n : ℝ) := div_le_div_of_nonneg_right hn hn_r.le
      _ = a + v n / (n : ℝ) := by field_simp
  have hbdd_below : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (fun n : ℕ ↦ u n / (n : ℝ)) :=
    ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun n ↦
      div_nonneg (hu0 n) (Nat.cast_nonneg n))⟩
  exact (Filter.limsup_le_limsup hle hbdd_below.isCoboundedUnder_le
    (tendsto_const_nhds.add hv).isBoundedUnder_le).trans_eq
    (by simpa using (tendsto_const_nhds.add hv).limsup_eq)

private lemma tendsto_err_div_atTop (c : ℕ) :
    Filter.Tendsto
      (fun n : ℕ ↦ (2 * (bitLen n : ℝ) + (c : ℝ)) / (n : ℝ)) Filter.atTop (nhds 0) := by
  have hup : ∀ᶠ n in Filter.atTop,
      (2 * (bitLen n : ℝ) + (c : ℝ)) / (n : ℝ) ≤
        2 * ((Nat.log2 n : ℝ) / (n : ℝ)) + ((c : ℝ) + 2) / (n : ℝ) := by
    filter_upwards [Filter.eventually_gt_atTop 0] with n hn
    have hbit : (bitLen n : ℝ) ≤ (Nat.log2 n : ℝ) + 1 := by
      exact_mod_cast bitLen_le_log2_add_one n
    have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [div_le_iff₀ hn_r]
    calc (2 * (bitLen n : ℝ) + (c : ℝ)) ≤ 2 * ((Nat.log2 n : ℝ) + 1) + (c : ℝ) := by linarith
      _ = (2 * ((Nat.log2 n : ℝ) / (n : ℝ)) + ((c : ℝ) + 2) / (n : ℝ)) * (n : ℝ) := by
          field_simp; ring
  have hc2 : Filter.Tendsto (fun n : ℕ ↦ ((c : ℝ) + 2) / (n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hhigh : Filter.Tendsto
      (fun n : ℕ ↦ 2 * ((Nat.log2 n : ℝ) / (n : ℝ)) + ((c : ℝ) + 2) / (n : ℝ))
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_nat_log2_div_atTop.const_mul 2).add hc2
  exact tendsto_const_nhds.squeeze' hhigh (Filter.Eventually.of_forall fun n ↦ by positivity) hup

private lemma scaled_supergale_lt_one {q : ℚ} {d : List Bool → ℝ}
    (hd : IsCESSupergaleIn (fun _ ↦ false) (q : ℝ) d) :
    ∃ d₁ : List Bool → ℝ, IsCESSupergaleIn (fun _ ↦ false) (q : ℝ) d₁ ∧ d₁ [] < 1 ∧
      (∀ X, SucceedsOn d X → SucceedsOn d₁ X) ∧
      (∀ X, StronglySucceedsOn d X → StronglySucceedsOn d₁ X) := by
  let k : ℕ := Nat.floor (d []) + 1
  let c : ℚ := 1 / (k : ℚ)
  have hc_pos : 0 < c := one_div_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos _))
  have hc_pos' : (0 : ℝ) < (c : ℝ) := Rat.cast_pos.mpr hc_pos
  let d₁ : List Bool → ℝ := fun σ ↦ (c : ℝ) * d σ
  refine ⟨d₁, ⟨hd.1.smul_of_nonneg hc_pos'.le, hd.2.rat_mul_of_pos hc_pos⟩,
    ?_, fun X hsucc B ↦ ?_, fun X hsucc ↦ hsucc.mono_const_mul hc_pos' fun _ ↦ le_rfl⟩
  · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    have hc_eq : (c : ℝ) = (k : ℝ)⁻¹ := by dsimp only [c]; push_cast; rw [one_div]
    have hk_eq : (k : ℝ) = (Nat.floor (d []) : ℝ) + 1 := by dsimp only [k]; push_cast; rfl
    dsimp only [d₁]; rw [hc_eq, inv_mul_lt_iff₀ hk_pos, mul_one, hk_eq]
    exact Nat.lt_floor_add_one (d [])
  · obtain ⟨n, hn⟩ := hsucc (B / (c : ℝ))
    refine ⟨n, ?_⟩; dsimp only [d₁]
    have hmul : (c : ℝ) * (B / (c : ℝ)) = B := mul_div_cancel₀ B hc_pos'.ne'
    exact hmul.symm.trans_le (mul_le_mul_of_nonneg_left hn hc_pos'.le)

/-- Lower bound in Mayordomo's theorem: `effectiveHausdorffDim X` is at least
`Filter.liminf (fun n : ℕ ↦ (prefixComplexity (prefixWord X n) : ℝ) / n) Filter.atTop`. -/
theorem liminf_prefixComplexity_le_effectiveHausdorffDim (X : ℕ → Bool) :
    Filter.liminf (fun n : ℕ ↦ (prefixComplexity (prefixWord X n) : ℝ) / (n : ℝ)) Filter.atTop ≤
      effectiveHausdorffDim X := by
  rw [effectiveHausdorffDim_def]
  refine le_csInf (nonempty_hausdorffDimSetIn _ X) fun r ⟨q, hq, hqr, d, hd, hsucc⟩ ↦ ?_
  subst hqr
  obtain ⟨d₁, hd₁, hd₁0, hsucc₁, _⟩ := scaled_supergale_lt_one hd
  obtain ⟨c, hc⟩ := exists_prefixComplexity_le_of_isCESSupergale hq hd₁ hd₁0
  have hfreq : ∃ᶠ n in Filter.atTop,
      (prefixComplexity (prefixWord X n) : ℝ) ≤
        (q : ℝ) * (n : ℝ) + (2 * (bitLen n : ℝ) + (c : ℝ)) := by
    rw [Filter.frequently_atTop]; intro N
    let S_sup' := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
      (fun m ↦ d₁ (prefixWord X m))
    let B : ℝ := max 2 (S_sup' + 1)
    obtain ⟨n, hn⟩ := (hsucc₁ X hsucc) B
    have hNn : N ≤ n := by
      by_contra hlt; push Not at hlt
      have hle : d₁ (prefixWord X n) ≤ S_sup' :=
        Finset.le_sup' (fun m ↦ d₁ (prefixWord X m)) (Finset.mem_range.mpr (Nat.lt_succ_of_lt hlt))
      linarith [le_max_right (2 : ℝ) (S_sup' + 1)]
    refine ⟨n, hNn, ?_⟩
    simpa [length_prefixWord] using hc (prefixWord X n)
      ((by norm_num : (1 : ℝ) < 2).trans_le ((le_max_left 2 (S_sup' + 1)).trans hn))
  exact liminf_div_le_of_frequently_le (fun n ↦ by positivity) (bddAbove_prefixComplexity_div X)
    hfreq (tendsto_err_div_atTop c)

/-- Lower bound in Mayordomo's packing dimension theorem: `effectivePackingDim X` is at least
`Filter.limsup (fun n : ℕ ↦ (prefixComplexity (prefixWord X n) : ℝ) / n) Filter.atTop`. -/
theorem limsup_prefixComplexity_le_effectivePackingDim (X : ℕ → Bool) :
    Filter.limsup (fun n : ℕ ↦ (prefixComplexity (prefixWord X n) : ℝ) / (n : ℝ)) Filter.atTop ≤
      effectivePackingDim X := by
  rw [effectivePackingDim_def]
  refine le_csInf (nonempty_packingDimSetIn _ X) fun r ⟨q, hq, hqr, d, hd, hsucc⟩ ↦ ?_
  subst hqr
  obtain ⟨d₁, hd₁, hd₁0, _, hsucc₁⟩ := scaled_supergale_lt_one hd
  obtain ⟨c, hc⟩ := exists_prefixComplexity_le_of_isCESSupergale hq hd₁ hd₁0
  have hev : ∀ᶠ n in Filter.atTop,
      (prefixComplexity (prefixWord X n) : ℝ) ≤
        (q : ℝ) * (n : ℝ) + (2 * (bitLen n : ℝ) + (c : ℝ)) :=
    ((Filter.tendsto_atTop.mp (hsucc₁ X hsucc)) 2).mono fun n hn ↦ by
      simpa [length_prefixWord] using hc (prefixWord X n)
        ((by norm_num : (1 : ℝ) < 2).trans_le hn)
  exact limsup_div_le_of_le (fun n ↦ by positivity) hev (tendsto_err_div_atTop c)

/-- Mayordomo's theorem: the effective Hausdorff dimension of `X : ℕ → Bool` equals
`Filter.liminf (fun n : ℕ ↦ (prefixComplexity (prefixWord X n) : ℝ) / n) Filter.atTop`. -/
theorem effectiveHausdorffDim_eq_liminf_prefixComplexity (X : ℕ → Bool) :
    effectiveHausdorffDim X =
      Filter.liminf (fun n : ℕ ↦ (prefixComplexity (prefixWord X n) : ℝ) / (n : ℝ)) Filter.atTop :=
  le_antisymm (effectiveHausdorffDim_le_liminf_prefixComplexity X)
    (liminf_prefixComplexity_le_effectiveHausdorffDim X)

/-- Mayordomo's packing dimension theorem: the effective packing dimension of `X : ℕ → Bool` equals
`Filter.limsup (fun n : ℕ ↦ (prefixComplexity (prefixWord X n) : ℝ) / n) Filter.atTop`. -/
theorem effectivePackingDim_eq_limsup_prefixComplexity (X : ℕ → Bool) :
    effectivePackingDim X =
      Filter.limsup (fun n : ℕ ↦ (prefixComplexity (prefixWord X n) : ℝ) / (n : ℝ)) Filter.atTop :=
  le_antisymm (effectivePackingDim_le_limsup_prefixComplexity X)
    (limsup_prefixComplexity_le_effectivePackingDim X)

end MayordomoFormula

section ExtremalAndJoinBounds

/-- Every $O$-computable binary sequence has relativized effective packing dimension `0`. -/
theorem ComputableIn.effectivePackingDimIn_eq_zero {O X : ℕ → Bool}
    (hX : ComputableIn {seqOracle O} X) : effectivePackingDimIn O X = 0 := by
  refine le_antisymm
    (effectivePackingDimIn_le_iff.mpr fun q hq hq0 ↦ ?_) (effectivePackingDimIn_nonneg O X)
  have hq_pos : 0 < q := Rat.cast_pos.mp hq0
  let condB : List Bool → Bool := fun σ ↦ decide (σ = prefixWord X σ.length)
  let d : List Bool → ℝ := fun σ ↦
    bif condB σ then (2 : ℝ) ^ ((q : ℝ) * (σ.length : ℝ)) else 0
  have hd_super : IsSSupergale (q : ℝ) d := by
    refine ⟨fun σ ↦ by dsimp only [d]; cases condB σ <;>
      [exact le_rfl; exact Real.rpow_nonneg zero_le_two _], fun σ ↦ ?_⟩
    by_cases h : σ = prefixWord X σ.length
    · have hc0 : condB σ = true := decide_eq_true h
      have hct : condB (σ ++ [X σ.length]) = true := decide_eq_true (by simp [prefixWord_succ, ← h])
      have hcf : condB (σ ++ [!X σ.length]) = false := decide_eq_false (fun heq ↦ by
        simp only [List.length_append, List.length_singleton] at heq
        rw [prefixWord_succ] at heq
        have h2 := List.append_inj_right heq (by simp)
        simp at h2)
      have hlen (b : Bool) : (2 : ℝ) ^ ((q : ℝ) * (((σ ++ [b]).length : ℕ) : ℝ)) =
          (2 : ℝ) ^ (q : ℝ) * (2 : ℝ) ^ ((q : ℝ) * (σ.length : ℝ)) := by
        simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
        rw [mul_add, mul_one, Real.rpow_add two_pos, mul_comm]
      dsimp only [d]; cases hb : X σ.length <;>
        (simp only [hb, Bool.not_false, Bool.not_true] at hct hcf
         rw [hc0, hct, hcf, hlen, hlen]; simp)
    · have hne (b : Bool) : condB (σ ++ [b]) = false := decide_eq_false fun heq ↦ by
        simp only [List.length_append, List.length_singleton, prefixWord_succ] at heq
        exact h (List.append_inj_left' heq (by simp))
      have hc0 : condB σ = false := decide_eq_false h
      dsimp only [d]; simp [hc0, hne false, hne true]
  have hd_ce : IsLeftCEIn O d := by
    let g : ℕ → List Bool → ℚ := fun s σ ↦ bif condB σ then low2PowQ (q * (σ.length : ℚ)) s else 0
    have hpref : ComputableIn {seqOracle O} (fun x : ℕ × List Bool ↦ prefixWord X x.2.length) :=
      (computableIn_prefixWord hX).comp
        (Primrec.list_length.to_comp.comp Computable.snd).computableIn
    have hcond : ComputableIn {seqOracle O} (fun x : ℕ × List Bool ↦ condB x.2) :=
      Primrec.eq.decide.computableIn.comp (Computable.snd.computableIn.pair hpref)
    have hexp : Computable (fun x : ℕ × List Bool ↦ q * (x.2.length : ℚ)) :=
      computable_rat_mul.comp (Computable.const q)
        (computable_rat_ofNat.comp (Primrec.list_length.to_comp.comp Computable.snd))
    have hlow : Computable (fun x : ℕ × List Bool ↦ low2PowQ (q * (x.2.length : ℚ)) x.1) :=
      (computable_low2PowQ.comp (hexp.pair Computable.fst)).of_eq fun ⟨_, _⟩ ↦ rfl
    have hg_comp : ComputableIn₂ {seqOracle O} g :=
      computableIn_cond hcond hlow.computableIn (ComputableIn.const (0 : ℚ))
    refine isLeftCEIn_of_le_tendsto_computableIn_rat g hg_comp (fun s σ ↦ ?_) (fun σ ↦ ?_)
    · dsimp only [g, d]; cases condB σ
      · simp
      · have hle := (low2PowQ_spec (q * (σ.length : ℚ)) s).2.1
        push_cast at hle; exact hle
    · dsimp only [g, d]; cases condB σ
      · simp
      · have ht := (low2PowQ_spec (q * (σ.length : ℚ)) 0).2.2
        push_cast at ht; exact ht
  refine ⟨d, ⟨hd_super, hd_ce⟩, ?_⟩
  rw [stronglySucceedsOn_iff]
  have hval : (fun n : ℕ ↦ d (prefixWord X n)) = fun n : ℕ ↦ (2 : ℝ) ^ ((q : ℝ) * (n : ℝ)) :=
    funext fun n ↦ by simp [d, condB]
  rw [hval]
  simpa [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, mul_comm] using
    tendsto_pow_atTop_atTop_of_one_lt (Real.one_lt_rpow one_lt_two (Rat.cast_pos.mpr hq_pos))

/-- Every $O$-computable binary sequence has relativized effective Hausdorff dimension `0`. -/
theorem ComputableIn.effectiveHausdorffDimIn_eq_zero {O X : ℕ → Bool}
    (hX : ComputableIn {seqOracle O} X) : effectiveHausdorffDimIn O X = 0 :=
  le_antisymm
    ((effectiveHausdorffDimIn_le_packingDimIn O X).trans
      (ComputableIn.effectivePackingDimIn_eq_zero hX).le)
    (effectiveHausdorffDimIn_nonneg O X)

/-- Every computable binary sequence has effective packing dimension `0`. -/
theorem Computable.effectivePackingDim_eq_zero {X : ℕ → Bool} (hX : Computable X) :
    effectivePackingDim X = 0 := ComputableIn.effectivePackingDimIn_eq_zero hX.computableIn

/-- Every computable binary sequence has effective Hausdorff dimension `0`. -/
theorem Computable.effectiveHausdorffDim_eq_zero {X : ℕ → Bool} (hX : Computable X) :
    effectiveHausdorffDim X = 0 := ComputableIn.effectiveHausdorffDimIn_eq_zero hX.computableIn

/-- Every Martin-Löf random binary sequence has effective Hausdorff dimension `1`. -/
theorem IsMartinLofRandom.effectiveHausdorffDim_eq_one {X : ℕ → Bool} (hX : IsMartinLofRandom X) :
    effectiveHausdorffDim X = 1 := by
  refine le_antisymm (effectiveHausdorffDim_le_one X) ?_
  rw [effectiveHausdorffDim_eq_liminf_prefixComplexity]
  have hev : ∀ᶠ n in Filter.atTop,
      (1 : ℝ) ≤ (prefixComplexity (prefixWord X n) : ℝ) / (n : ℝ) := by
    filter_upwards
      [(Filter.tendsto_atTop.mp (tendsto_prefixComplexity_sub_atTop_of_isMartinLofRandom hX)) 0,
       Filter.eventually_gt_atTop 0] with n hn hn_pos
    have hle : (n : ℝ) ≤ (prefixComplexity (prefixWord X n) : ℝ) := by
      exact_mod_cast (by omega : n ≤ prefixComplexity (prefixWord X n))
    exact (one_le_div (Nat.cast_pos.mpr hn_pos)).mpr hle
  exact Filter.le_liminf_of_le (bddAbove_prefixComplexity_div X).isCoboundedUnder_ge hev

/-- Every Martin-Löf random binary sequence has effective packing dimension `1`. -/
theorem IsMartinLofRandom.effectivePackingDim_eq_one {X : ℕ → Bool} (hX : IsMartinLofRandom X) :
    effectivePackingDim X = 1 :=
  le_antisymm (effectivePackingDim_le_one X)
    (IsMartinLofRandom.effectiveHausdorffDim_eq_one hX ▸ effectiveHausdorffDim_le_packingDim X)

private def isPowTwoBool (n : ℕ) : Bool := decide (n = 2 ^ (bitLen n - 1))

private lemma primrec_isPowTwoBool : Primrec isPowTwoBool :=
  (Primrec.eq.comp Primrec.id
    (Primrec.nat_pow.comp (Primrec.const 2)
      (Primrec.nat_sub.comp primrec_bitLen (Primrec.const 1)))).decide

private lemma bitLen_two_pow (m : ℕ) : bitLen (2 ^ m) = m + 1 := by
  induction m with
  | zero => exact (bitLen_succ 0).trans (by rw [bitLen_zero])
  | succ m ih =>
    have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
    have hsucc : 2 ^ (m + 1) = (2 * 2 ^ m - 1) + 1 := by
      set P := 2 ^ m; rw [pow_succ']; omega
    have hdiv : (2 * 2 ^ m - 1 + 1) / 2 = 2 ^ m := by
      set P := 2 ^ m; omega
    rw [hsucc, bitLen_succ, hdiv, ih]

private lemma isPowTwoBool_two_pow (m : ℕ) : isPowTwoBool (2 ^ m) = true := by
  simp [isPowTwoBool, bitLen_two_pow]

private lemma isPowTwoBool_eq_true_iff (n : ℕ) :
    isPowTwoBool n = true ↔ n = 2 ^ (bitLen n - 1) := by
  simp [isPowTwoBool]

private def patchPowTwo (p : List Bool × List Bool) : List Bool :=
  (List.range p.1.length).map
    (fun i ↦ bif isPowTwoBool i then p.2.getD (bitLen i - 1) false else p.1.getD i false)

private lemma primrec_patchPowTwo : Primrec patchPowTwo :=
  Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp Primrec.fst))
    (Primrec.cond (primrec_isPowTwoBool.comp Primrec.snd)
      ((Primrec.list_getD false).comp (Primrec.snd.comp Primrec.fst)
        (Primrec.nat_sub.comp (primrec_bitLen.comp Primrec.snd) (Primrec.const 1)))
      ((Primrec.list_getD false).comp (Primrec.fst.comp Primrec.fst) Primrec.snd)).to₂

/-- Existence of a binary sequence of effective Hausdorff dimension `1` that is not Martin-Löf
random. -/
theorem exists_not_isMartinLofRandom_and_effectiveHausdorffDim_eq_one :
    ∃ X : ℕ → Bool, ¬ IsMartinLofRandom X ∧ effectiveHausdorffDim X = 1 := by
  obtain ⟨R, hR⟩ := exists_isMartinLofRandomIn (fun _ ↦ false)
  have hR_ml : IsMartinLofRandom R := isMartinLofRandomIn_const_false_iff.mp hR
  let X : ℕ → Bool := fun n ↦ if isPowTwoBool n then false else R n
  have hnot : ¬ IsMartinLofRandom X := by
    intro hX
    have hcomp : IsMartinLofRandom (fun m : ℕ ↦ X (2 ^ m)) :=
      IsMartinLofRandom.comp_injective hX
        (Primrec.nat_pow.comp (Primrec.const 2) Primrec.id).to_comp
        (Nat.pow_right_injective (by norm_num : 2 ≤ 2))
    have hconst : (fun m : ℕ ↦ X (2 ^ m)) = fun _ ↦ false :=
      funext fun m ↦ by simp [X, isPowTwoBool_two_pow]
    rw [hconst] at hcomp
    exact not_isMartinLofRandomIn_of_computableIn (O := fun _ ↦ false)
      (Computable.const false).computableIn (isMartinLofRandomIn_const_false_iff.mpr hcomp)
  refine ⟨X, hnot, le_antisymm (effectiveHausdorffDim_le_one X) ?_⟩
  obtain ⟨c₁, hc₁⟩ := prefixComplexity_map₂_le primrec_patchPowTwo
  obtain ⟨c₂, hc₂⟩ := prefixComplexity_le_length_add_two_log
  let powTwoBits (n : ℕ) : List Bool := (List.range (bitLen n)).map (fun m ↦ R (2 ^ m))
  have hpatch (n : ℕ) : patchPowTwo (prefixWord X n, powTwoBits n) = prefixWord R n := by
    refine List.ext_getElem (by simp [patchPowTwo]) fun i hi1 hi2 ↦ ?_
    have hin : i < n := by simpa [patchPowTwo] using hi1
    simp only [patchPowTwo, List.getElem_map, List.getElem_range, getElem_prefixWord]
    by_cases hpow : isPowTwoBool i = true
    · have hi_eq : i = 2 ^ (bitLen i - 1) := (isPowTwoBool_eq_true_iff i).mp hpow
      have hm_lt : bitLen i - 1 < bitLen n := by
        by_contra hge; push Not at hge
        have hle1 : n < 2 ^ bitLen n := lt_two_pow_bitLen n
        have hle2 : 2 ^ bitLen n ≤ 2 ^ (bitLen i - 1) := Nat.pow_le_pow_right two_pos hge
        omega
      simp [hpow, powTwoBits, hm_lt, ← hi_eq]
    · have hf : isPowTwoBool i = false := Bool.eq_false_iff.mpr hpow
      simp [hf, hin, X]
  have hle : ∀ n : ℕ, (prefixComplexity (prefixWord R n) : ℝ) ≤
      (prefixComplexity (prefixWord X n) : ℝ) +
        (3 * (Nat.log2 n : ℝ) + ((c₁ + c₂ + 3 : ℕ) : ℝ)) := fun n ↦ by
    have h1 := hpatch n ▸ hc₁ (prefixWord X n) (powTwoBits n)
    have h2 := hc₂ (powTwoBits n)
    have hlen_bits : (powTwoBits n).length = bitLen n := by simp [powTwoBits]
    rw [hlen_bits] at h2
    have hlog_le : Nat.log2 (bitLen n) ≤ bitLen n := Nat.log2_le_self (bitLen n)
    have hbit_le : bitLen n ≤ Nat.log2 n + 1 := bitLen_le_log2_add_one n
    have hnat : prefixComplexity (prefixWord R n) ≤
        prefixComplexity (prefixWord X n) + 3 * Nat.log2 n + (c₁ + c₂ + 3) := by omega
    have hr : (prefixComplexity (prefixWord R n) : ℝ) ≤
        ((prefixComplexity (prefixWord X n) + 3 * Nat.log2 n + (c₁ + c₂ + 3) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hr ⊢; linarith
  rw [effectiveHausdorffDim_eq_liminf_prefixComplexity]
  refine (Filter.le_liminf_iff' (bddAbove_prefixComplexity_div X).isCoboundedUnder_ge
    (bddBelow_prefixComplexity_div X)).mpr fun y hy ↦ ?_
  have hevR : ∀ᶠ n in Filter.atTop,
      (1 : ℝ) ≤ (prefixComplexity (prefixWord R n) : ℝ) / (n : ℝ) := by
    filter_upwards
      [(Filter.tendsto_atTop.mp (tendsto_prefixComplexity_sub_atTop_of_isMartinLofRandom hR_ml)) 0,
       Filter.eventually_gt_atTop 0] with n hn hn_pos
    have h1 : (n : ℝ) ≤ (prefixComplexity (prefixWord R n) : ℝ) := by
      exact_mod_cast (by omega : n ≤ prefixComplexity (prefixWord R n))
    exact (one_le_div (Nat.cast_pos.mpr hn_pos)).mpr h1
  have herr : Filter.Tendsto
      (fun n : ℕ ↦ (3 * (Nat.log2 n : ℝ) + ((c₁ + c₂ + 3 : ℕ) : ℝ)) / (n : ℝ))
      Filter.atTop (nhds 0) := by
    have heq : (fun n : ℕ ↦ (3 * (Nat.log2 n : ℝ) + ((c₁ + c₂ + 3 : ℕ) : ℝ)) / (n : ℝ)) =
        fun n : ℕ ↦ 3 * ((Nat.log2 n : ℝ) / (n : ℝ)) + ((c₁ + c₂ + 3 : ℕ) : ℝ) / (n : ℝ) :=
      funext fun n ↦ by ring
    have hc_div : Filter.Tendsto (fun n : ℕ ↦ ((c₁ + c₂ + 3 : ℕ) : ℝ) / (n : ℝ))
        Filter.atTop (nhds 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    rw [heq]; simpa using (tendsto_nat_log2_div_atTop.const_mul 3).add hc_div
  have hev_err : ∀ᶠ n in Filter.atTop,
      (3 * (Nat.log2 n : ℝ) + ((c₁ + c₂ + 3 : ℕ) : ℝ)) / (n : ℝ) ≤ 1 - y :=
    herr.eventually (Iic_mem_nhds (sub_pos.mpr hy))
  filter_upwards [hevR, hev_err, Filter.eventually_gt_atTop 0] with n hRn herrn hn_pos
  have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hdiv := div_le_div_of_nonneg_right (hle n) hn_r.le
  rw [add_div] at hdiv; linarith

private def evenSubword (σ : List Bool) : List Bool :=
  (List.range ((σ.length + 1) / 2)).map (fun k ↦ σ.getD (2 * k) false)

private def oddSubword (σ : List Bool) : List Bool :=
  (List.range (σ.length / 2)).map (fun k ↦ σ.getD (2 * k + 1) false)

private def interleaveSubword (p : List Bool × List Bool) : List Bool :=
  (List.range (2 * min p.1.length p.2.length)).map
    (fun i ↦ bif decide (i % 2 = 0) then p.1.getD (i / 2) false else p.2.getD (i / 2) false)

private lemma primrec_evenSubword : Primrec evenSubword :=
  Primrec.list_map (Primrec.list_range.comp (Primrec.nat_div.comp
    (Primrec.nat_add.comp Primrec.list_length (Primrec.const 1)) (Primrec.const 2)))
    ((Primrec.list_getD false).comp Primrec.fst
      (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)).to₂

private lemma primrec_oddSubword : Primrec oddSubword :=
  Primrec.list_map
    (Primrec.list_range.comp (Primrec.nat_div.comp Primrec.list_length (Primrec.const 2)))
    ((Primrec.list_getD false).comp Primrec.fst
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)
        (Primrec.const 1))).to₂

private lemma primrec_interleaveSubword : Primrec interleaveSubword :=
  Primrec.list_map (Primrec.list_range.comp (Primrec.nat_mul.comp (Primrec.const 2)
    (Primrec.nat_min.comp (Primrec.list_length.comp Primrec.fst)
      (Primrec.list_length.comp Primrec.snd))))
    (Primrec.cond
      (PrimrecRel.comp Primrec.eq
        (Primrec₂.comp Primrec.nat_mod Primrec.snd (Primrec.const 2)) (Primrec.const 0)).decide
      ((Primrec.list_getD false).comp (Primrec.fst.comp Primrec.fst)
        (Primrec.nat_div.comp Primrec.snd (Primrec.const 2)))
      ((Primrec.list_getD false).comp (Primrec.snd.comp Primrec.fst)
        (Primrec.nat_div.comp Primrec.snd (Primrec.const 2)))).to₂

private lemma evenSubword_prefixWord_joinSeq (A B : ℕ → Bool) (n : ℕ) :
    evenSubword (prefixWord (joinSeq A B) n) = prefixWord A ((n + 1) / 2) := by
  refine List.ext_getElem (by simp [evenSubword]) fun k hk1 hk2 ↦ ?_
  have hk_lt : k < (n + 1) / 2 := by simpa [evenSubword] using hk1
  have h2k : 2 * k < n := by omega
  simp only [evenSubword, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
    getElem_prefixWord]
  rw [List.getElem?_eq_getElem (by simp [h2k]), Option.getD_some, getElem_prefixWord]
  simp [joinSeq]

private lemma oddSubword_prefixWord_joinSeq (A B : ℕ → Bool) (n : ℕ) :
    oddSubword (prefixWord (joinSeq A B) n) = prefixWord B (n / 2) := by
  refine List.ext_getElem (by simp [oddSubword]) fun k hk1 hk2 ↦ ?_
  have hk_lt : k < n / 2 := by simpa [oddSubword] using hk1
  have h2k1 : 2 * k + 1 < n := by omega
  have hdiv : (2 * k + 1) / 2 = k := by omega
  simp only [oddSubword, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
    getElem_prefixWord]
  rw [List.getElem?_eq_getElem (by simp [h2k1]), Option.getD_some, getElem_prefixWord]
  simp [joinSeq, hdiv]

private lemma interleaveSubword_prefixWord_joinSeq (A B : ℕ → Bool) (m : ℕ) :
    interleaveSubword (prefixWord A m, prefixWord B m) = prefixWord (joinSeq A B) (2 * m) := by
  refine List.ext_getElem (by simp [interleaveSubword]) fun i hi1 hi2 ↦ ?_
  have hi_lt : i < 2 * m := by simpa [interleaveSubword] using hi1
  have hidiv : i / 2 < m := by omega
  simp only [interleaveSubword, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
    getElem_prefixWord]
  rcases Nat.mod_two_eq_zero_or_one i with hm | hm
  · rw [List.getElem?_eq_getElem (l := prefixWord A m) (by simp [hidiv]), Option.getD_some,
      getElem_prefixWord]
    simp [hm, joinSeq]
  · rw [List.getElem?_eq_getElem (l := prefixWord B m) (by simp [hidiv]), Option.getD_some,
      getElem_prefixWord]
    simp [hm, joinSeq]

private lemma prefixComplexity_joinSeq_le :
    ∃ c : ℕ, ∀ (A B : ℕ → Bool) (n : ℕ),
      prefixComplexity (prefixWord (joinSeq A B) n) ≤
        prefixComplexity (prefixWord A (n / 2)) + prefixComplexity (prefixWord B (n / 2)) + c := by
  obtain ⟨c₁, hc₁⟩ := prefixComplexity_map₂_le primrec_interleaveSubword
  obtain ⟨c₂, hc₂⟩ := prefixComplexity_append_le
  refine ⟨c₁ + c₂ + max (prefixComplexity [false]) (prefixComplexity [true]), fun A B n ↦ ?_⟩
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have hm_div : (2 * m) / 2 = m := by omega
    rw [hm_div, ← interleaveSubword_prefixWord_joinSeq A B m]
    exact (hc₁ (prefixWord A m) (prefixWord B m)).trans (by omega)
  · have hm_div : (2 * m + 1) / 2 = m := by omega
    have hpref : prefixWord (joinSeq A B) (2 * m + 1) =
        prefixWord (joinSeq A B) (2 * m) ++ [joinSeq A B (2 * m)] := prefixWord_succ _ _
    have hbit : prefixComplexity [joinSeq A B (2 * m)] ≤
        max (prefixComplexity [false]) (prefixComplexity [true]) := by
      cases joinSeq A B (2 * m) <;> [exact le_max_left _ _; exact le_max_right _ _]
    rw [hm_div, hpref, ← interleaveSubword_prefixWord_joinSeq A B m]
    have h1 := hc₂ (interleaveSubword (prefixWord A m, prefixWord B m)) [joinSeq A B (2 * m)]
    have h2 := hc₁ (prefixWord A m) (prefixWord B m)
    omega

private lemma half_liminf_le_of_wordMap {X Y : ℕ → Bool} {f : List Bool → List Bool}
    (hf : Computable f) {idx : ℕ → ℕ}
    (htend : Filter.Tendsto idx Filter.atTop Filter.atTop)
    (hratio : Filter.Tendsto (fun n : ℕ ↦ (idx n : ℝ) / (n : ℝ)) Filter.atTop (nhds (1 / 2)))
    (hmap : ∀ n, f (prefixWord Y n) = prefixWord X (idx n)) :
    effectiveHausdorffDim X ≤ 2 * effectiveHausdorffDim Y := by
  rw [effectiveHausdorffDim_eq_liminf_prefixComplexity,
    effectiveHausdorffDim_eq_liminf_prefixComplexity]
  obtain ⟨c, hc⟩ := prefixComplexity_map_le hf
  have hbound : ∀ n : ℕ, prefixComplexity (prefixWord X (idx n)) ≤
      prefixComplexity (prefixWord Y n) + c := fun n ↦ by
    simpa [hmap] using hc (prefixWord Y n)
  rw [← mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 1 / 2),
    mul_comm (2 : ℝ) (Filter.liminf _ Filter.atTop),
    mul_comm (Filter.liminf _ Filter.atTop) 2, ← mul_assoc]
  norm_num
  refine (Filter.le_liminf_iff' (bddAbove_prefixComplexity_div Y).isCoboundedUnder_ge
    (bddBelow_prefixComplexity_div Y)).mpr fun y hy ↦ ?_
  rcases lt_or_ge y 0 with hy0 | hy0
  · exact Filter.Eventually.of_forall fun n ↦ hy0.le.trans (by positivity)
  · obtain ⟨z, hyz, hzX⟩ := exists_between (by linarith : 2 * y < Filter.liminf
      (fun n : ℕ ↦ (prefixComplexity (prefixWord X n) : ℝ) / (n : ℝ)) Filter.atTop)
    have hevX : ∀ᶠ m in Filter.atTop, z < (prefixComplexity (prefixWord X m) : ℝ) / (m : ℝ) :=
      Filter.eventually_lt_of_lt_liminf hzX (bddBelow_prefixComplexity_div X)
    have hev1 : ∀ᶠ n in Filter.atTop,
        z < (prefixComplexity (prefixWord X (idx n)) : ℝ) / (idx n : ℝ) :=
      htend.eventually hevX
    have hc_div : Filter.Tendsto (fun n : ℕ ↦ (c : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have htend_ratio : Filter.Tendsto
        (fun n : ℕ ↦ z * ((idx n : ℝ) / (n : ℝ)) - (c : ℝ) / (n : ℝ))
        Filter.atTop (nhds (z / 2)) := by
      rw [div_eq_mul_one_div z 2]
      simpa using (hratio.const_mul z).sub hc_div
    have hev2 : ∀ᶠ n in Filter.atTop,
        y ≤ z * ((idx n : ℝ) / (n : ℝ)) - (c : ℝ) / (n : ℝ) :=
      (htend_ratio.eventually (Ioi_mem_nhds (by linarith))).mono fun _ h ↦ h.le
    filter_upwards [hev1, hev2, htend.eventually (Filter.eventually_gt_atTop 0),
      Filter.eventually_gt_atTop 0] with n hn1 hn2 hidx_pos hn_pos
    have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    have hidx_r : (0 : ℝ) < idx n := Nat.cast_pos.mpr hidx_pos
    have h1 : z * (idx n : ℝ) ≤ (prefixComplexity (prefixWord X (idx n)) : ℝ) :=
      ((lt_div_iff₀ hidx_r).mp hn1).le
    have h2 : (prefixComplexity (prefixWord X (idx n)) : ℝ) ≤
        (prefixComplexity (prefixWord Y n) : ℝ) + (c : ℝ) := by exact_mod_cast hbound n
    calc y ≤ z * ((idx n : ℝ) / (n : ℝ)) - (c : ℝ) / (n : ℝ) := hn2
      _ = (z * (idx n : ℝ) - (c : ℝ)) / (n : ℝ) := by ring
      _ ≤ (prefixComplexity (prefixWord Y n) : ℝ) / (n : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hn_r.le

private lemma tendsto_add_one_div_two_ratio :
    Filter.Tendsto (fun n : ℕ ↦ (((n + 1) / 2 : ℕ) : ℝ) / (n : ℝ)) Filter.atTop (nhds (1 / 2)) := by
  have hup : Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) + 1 / (2 * (n : ℝ)))
      Filter.atTop (nhds (1 / 2)) := by
    have h0 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (2 * (n : ℝ))) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two)
    simpa using tendsto_const_nhds.add h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    ((Filter.eventually_gt_atTop 0).mono fun n hn ↦ ?_)
    ((Filter.eventually_gt_atTop 0).mono fun n hn ↦ ?_)
  · have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have h1 : (n : ℝ) ≤ 2 * (((n + 1) / 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : n ≤ 2 * ((n + 1) / 2))
    rw [le_div_iff₀ hn_r]; linarith
  · have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have h2 : 2 * (((n + 1) / 2 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by
      exact_mod_cast (by omega : 2 * ((n + 1) / 2) ≤ n + 1)
    rw [div_le_iff₀ hn_r]; field_simp; linarith

private lemma tendsto_div_two_ratio :
    Filter.Tendsto (fun n : ℕ ↦ ((n / 2 : ℕ) : ℝ) / (n : ℝ)) Filter.atTop (nhds (1 / 2)) := by
  have hlo : Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) - 1 / (2 * (n : ℝ)))
      Filter.atTop (nhds (1 / 2)) := by
    have h0 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (2 * (n : ℝ))) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two)
    simpa using tendsto_const_nhds.sub h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
    ((Filter.eventually_gt_atTop 0).mono fun n hn ↦ ?_)
    ((Filter.eventually_gt_atTop 0).mono fun n hn ↦ ?_)
  · have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have h1 : (n : ℝ) - 1 ≤ 2 * ((n / 2 : ℕ) : ℝ) := by
      have hnat : n ≤ 2 * (n / 2) + 1 := by omega
      have hr : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hnat
      linarith
    rw [le_div_iff₀ hn_r]; field_simp; linarith
  · have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have h2 : 2 * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * (n / 2) ≤ n)
    rw [div_le_iff₀ hn_r]; linarith

/-- Left factor bound for parity join:
`effectiveHausdorffDim A ≤ 2 * effectiveHausdorffDim (joinSeq A B)`. -/
theorem effectiveHausdorffDim_le_two_mul_effectiveHausdorffDim_joinSeq (A B : ℕ → Bool) :
    effectiveHausdorffDim A ≤ 2 * effectiveHausdorffDim (joinSeq A B) :=
  half_liminf_le_of_wordMap primrec_evenSubword.to_comp
    (Filter.tendsto_atTop_atTop.mpr fun M ↦ ⟨2 * M, fun n hn ↦ by omega⟩)
    tendsto_add_one_div_two_ratio (evenSubword_prefixWord_joinSeq A B)

/-- Right factor bound for parity join:
`effectiveHausdorffDim B ≤ 2 * effectiveHausdorffDim (joinSeq A B)`. -/
theorem effectiveHausdorffDim_right_le_two_mul_effectiveHausdorffDim_joinSeq (A B : ℕ → Bool) :
    effectiveHausdorffDim B ≤ 2 * effectiveHausdorffDim (joinSeq A B) :=
  half_liminf_le_of_wordMap primrec_oddSubword.to_comp
    (Filter.tendsto_atTop_atTop.mpr fun M ↦ ⟨2 * M, fun n hn ↦ by omega⟩)
    tendsto_div_two_ratio (oddSubword_prefixWord_joinSeq A B)

/-- Lower bound on the effective Hausdorff dimension of a parity join from the left factor. -/
theorem effectiveHausdorffDim_joinSeq_ge_half_left (A B : ℕ → Bool) :
    effectiveHausdorffDim A / 2 ≤ effectiveHausdorffDim (joinSeq A B) := by
  linarith [effectiveHausdorffDim_le_two_mul_effectiveHausdorffDim_joinSeq A B]

/-- Lower bound on the effective Hausdorff dimension of a parity join from the right factor. -/
theorem effectiveHausdorffDim_joinSeq_ge_half_right (A B : ℕ → Bool) :
    effectiveHausdorffDim B / 2 ≤ effectiveHausdorffDim (joinSeq A B) := by
  linarith [effectiveHausdorffDim_right_le_two_mul_effectiveHausdorffDim_joinSeq A B]

private lemma liminf_joinSeq_le_of_pair {X Y Z : ℕ → Bool} {c : ℕ}
    (hc : ∀ m : ℕ, prefixComplexity (prefixWord Z (2 * m)) ≤
      prefixComplexity (prefixWord X m) + prefixComplexity (prefixWord Y m) + c) :
    effectiveHausdorffDim Z ≤ (effectiveHausdorffDim X + effectivePackingDim Y) / 2 := by
  rw [effectiveHausdorffDim_eq_liminf_prefixComplexity,
    effectiveHausdorffDim_eq_liminf_prefixComplexity,
    effectivePackingDim_eq_limsup_prefixComplexity]
  refine (Filter.liminf_le_iff' (bddAbove_prefixComplexity_div Z).isCoboundedUnder_ge
    (bddBelow_prefixComplexity_div Z)).mpr fun y hy ↦ ?_
  let dH :=
    Filter.liminf (fun m : ℕ ↦ (prefixComplexity (prefixWord X m) : ℝ) / (m : ℝ)) Filter.atTop
  let dP :=
    Filter.limsup (fun m : ℕ ↦ (prefixComplexity (prefixWord Y m) : ℝ) / (m : ℝ)) Filter.atTop
  have hε : 0 < y - (dH + dP) / 2 := sub_pos.mpr hy
  let δ := (y - (dH + dP) / 2) / 3
  have hδ : 0 < δ := by positivity
  have hfreqX : ∃ᶠ m in Filter.atTop, (prefixComplexity (prefixWord X m) : ℝ) / (m : ℝ) < dH + δ :=
    Filter.frequently_lt_of_liminf_lt (bddAbove_prefixComplexity_div X).isCoboundedUnder_ge
      (lt_add_of_pos_right dH hδ)
  have hevY : ∀ᶠ m in Filter.atTop, (prefixComplexity (prefixWord Y m) : ℝ) / (m : ℝ) < dP + δ :=
    Filter.eventually_lt_of_limsup_lt (lt_add_of_pos_right dP hδ) (bddAbove_prefixComplexity_div Y)
  have hc_div : Filter.Tendsto (fun m : ℕ ↦ (c : ℝ) / (2 * (m : ℝ))) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two)
  have hevC : ∀ᶠ m : ℕ in Filter.atTop, (c : ℝ) / (2 * (m : ℝ)) < δ :=
    hc_div.eventually (Iio_mem_nhds hδ)
  have hfreqM := hfreqX.and_eventually (hevY.and (hevC.and (Filter.eventually_gt_atTop 0)))
  rw [Filter.frequently_atTop] at hfreqM ⊢; intro N
  obtain ⟨m, hmN, hmX, hmY, hmC, hm_pos⟩ := hfreqM N
  refine ⟨2 * m, by omega, ?_⟩
  have hm_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have h1 : (prefixComplexity (prefixWord Z (2 * m)) : ℝ) ≤
      (prefixComplexity (prefixWord X m) : ℝ) +
        (prefixComplexity (prefixWord Y m) : ℝ) + (c : ℝ) := by exact_mod_cast hc m
  have h2 : (prefixComplexity (prefixWord X m) : ℝ) < (dH + δ) * (m : ℝ) :=
    (div_lt_iff₀ hm_r).mp hmX
  have h3 : (prefixComplexity (prefixWord Y m) : ℝ) < (dP + δ) * (m : ℝ) :=
    (div_lt_iff₀ hm_r).mp hmY
  have h4 : (c : ℝ) < δ * (2 * (m : ℝ)) := (div_lt_iff₀ (by positivity)).mp hmC
  have hdiv : (prefixComplexity (prefixWord Z (2 * m)) : ℝ) / ((2 * m : ℕ) : ℝ) < y := by
    push_cast; rw [div_lt_iff₀ (by positivity)]
    have hy_eq : (dH + dP) / 2 + 3 * δ = y := by dsimp only [δ]; ring
    nlinarith
  exact hdiv.le

/-- Mixed upper bound on the effective Hausdorff dimension of a parity join:
`effectiveHausdorffDim (joinSeq A B) ≤ (effectiveHausdorffDim A + effectivePackingDim B) / 2`. -/
theorem effectiveHausdorffDim_joinSeq_le_add_packing_right (A B : ℕ → Bool) :
    effectiveHausdorffDim (joinSeq A B) ≤
      (effectiveHausdorffDim A + effectivePackingDim B) / 2 := by
  obtain ⟨c, hc⟩ := prefixComplexity_joinSeq_le
  exact liminf_joinSeq_le_of_pair fun m ↦ by
    have h := hc A B (2 * m); rwa [show (2 * m) / 2 = m by omega] at h

/-- Mixed upper bound on the effective Hausdorff dimension of a parity join:
`effectiveHausdorffDim (joinSeq A B) ≤ (effectivePackingDim A + effectiveHausdorffDim B) / 2`. -/
theorem effectiveHausdorffDim_joinSeq_le_add_packing_left (A B : ℕ → Bool) :
    effectiveHausdorffDim (joinSeq A B) ≤
      (effectivePackingDim A + effectiveHausdorffDim B) / 2 := by
  obtain ⟨c, hc⟩ := prefixComplexity_joinSeq_le
  rw [add_comm]
  exact liminf_joinSeq_le_of_pair fun m ↦ by
    have h := hc A B (2 * m); rw [show (2 * m) / 2 = m by omega] at h
    rwa [add_comm (prefixComplexity (prefixWord A m)) (prefixComplexity (prefixWord B m))] at h

/-- Upper bound on the effective Hausdorff dimension of a parity join in terms of the two factor
dimensions. -/
theorem effectiveHausdorffDim_joinSeq_le_min (A B : ℕ → Bool) :
    effectiveHausdorffDim (joinSeq A B) ≤
      min ((effectiveHausdorffDim A + 1) / 2) ((1 + effectiveHausdorffDim B) / 2) :=
  le_min
    ((effectiveHausdorffDim_joinSeq_le_add_packing_right A B).trans
      (by linarith [effectivePackingDim_le_one B]))
    ((effectiveHausdorffDim_joinSeq_le_add_packing_left A B).trans
      (by linarith [effectivePackingDim_le_one A]))

/-- Upper bound on the effective packing dimension of a parity join:
`effectivePackingDim (joinSeq A B) ≤ (effectivePackingDim A + effectivePackingDim B) / 2`. -/
theorem effectivePackingDim_joinSeq_le (A B : ℕ → Bool) :
    effectivePackingDim (joinSeq A B) ≤ (effectivePackingDim A + effectivePackingDim B) / 2 := by
  rw [effectivePackingDim_eq_limsup_prefixComplexity,
    effectivePackingDim_eq_limsup_prefixComplexity,
    effectivePackingDim_eq_limsup_prefixComplexity]
  obtain ⟨c, hc⟩ := prefixComplexity_joinSeq_le
  refine (Filter.limsup_le_iff' (bddBelow_prefixComplexity_div (joinSeq A B)).isCoboundedUnder_le
    (bddAbove_prefixComplexity_div (joinSeq A B))).mpr fun y hy ↦ ?_
  let dA :=
    Filter.limsup (fun m : ℕ ↦ (prefixComplexity (prefixWord A m) : ℝ) / (m : ℝ)) Filter.atTop
  let dB :=
    Filter.limsup (fun m : ℕ ↦ (prefixComplexity (prefixWord B m) : ℝ) / (m : ℝ)) Filter.atTop
  let δ := (y - (dA + dB) / 2) / 3
  have hδ : 0 < δ := sub_pos.mpr hy |> fun h ↦ by positivity
  have hevA : ∀ᶠ m in Filter.atTop, (prefixComplexity (prefixWord A m) : ℝ) / (m : ℝ) < dA + δ :=
    Filter.eventually_lt_of_limsup_lt (lt_add_of_pos_right dA hδ) (bddAbove_prefixComplexity_div A)
  have hevB : ∀ᶠ m in Filter.atTop, (prefixComplexity (prefixWord B m) : ℝ) / (m : ℝ) < dB + δ :=
    Filter.eventually_lt_of_limsup_lt (lt_add_of_pos_right dB hδ) (bddAbove_prefixComplexity_div B)
  have htend_half : Filter.Tendsto (fun n : ℕ ↦ n / 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun M ↦ ⟨2 * M, fun n hn ↦ by omega⟩
  have hc_div : Filter.Tendsto (fun n : ℕ ↦ (c : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hevC : ∀ᶠ n : ℕ in Filter.atTop, (c : ℝ) / (n : ℝ) < δ := hc_div.eventually (Iio_mem_nhds hδ)
  filter_upwards [htend_half.eventually (hevA.and hevB), hevC, Filter.eventually_gt_atTop 1]
    with n ⟨hnA, hnB⟩ hnC hn_gt
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < (n / 2 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hm_le : 2 * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * (n / 2) ≤ n)
  have hA0 : 0 ≤ dA + δ := by
    have hnn : 0 ≤ dA := Filter.le_limsup_of_frequently_le
      (Filter.Frequently.of_forall fun m ↦ by positivity) (bddAbove_prefixComplexity_div A)
    linarith
  have hB0 : 0 ≤ dB + δ := by
    have hnn : 0 ≤ dB := Filter.le_limsup_of_frequently_le
      (Filter.Frequently.of_forall fun m ↦ by positivity) (bddAbove_prefixComplexity_div B)
    linarith
  have h1 : (prefixComplexity (prefixWord (joinSeq A B) n) : ℝ) ≤
      (prefixComplexity (prefixWord A (n / 2)) : ℝ) +
        (prefixComplexity (prefixWord B (n / 2)) : ℝ) + (c : ℝ) := by exact_mod_cast hc A B n
  have h2 : (prefixComplexity (prefixWord A (n / 2)) : ℝ) ≤ (dA + δ) * ((n / 2 : ℕ) : ℝ) :=
    ((div_lt_iff₀ hm_pos).mp hnA).le
  have h3 : (prefixComplexity (prefixWord B (n / 2)) : ℝ) ≤ (dB + δ) * ((n / 2 : ℕ) : ℝ) :=
    ((div_lt_iff₀ hm_pos).mp hnB).le
  have h4 : (c : ℝ) < δ * (n : ℝ) := (div_lt_iff₀ hn_pos).mp hnC
  have h5 : (dA + δ) * ((n / 2 : ℕ) : ℝ) + (dB + δ) * ((n / 2 : ℕ) : ℝ) ≤
      ((dA + dB) / 2 + δ) * (n : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hm_le (add_nonneg hA0 hB0)
    linarith
  have hy_eq : (dA + dB) / 2 + 3 * δ = y := by dsimp only [δ]; ring
  rw [div_le_iff₀ hn_pos]; nlinarith

/-- Non-vacuity witness: there exists a binary sequence of effective Hausdorff dimension `0`. -/
theorem exists_effectiveHausdorffDim_eq_zero : ∃ X : ℕ → Bool, effectiveHausdorffDim X = 0 :=
  ⟨fun _ ↦ false, Computable.effectiveHausdorffDim_eq_zero (Computable.const false)⟩

/-- Non-vacuity witness: there exists a binary sequence of effective Hausdorff dimension `1`. -/
theorem exists_effectiveHausdorffDim_eq_one : ∃ X : ℕ → Bool, effectiveHausdorffDim X = 1 :=
  let ⟨X, hX⟩ := exists_isMartinLofRandomIn (fun _ ↦ false)
  ⟨X, IsMartinLofRandom.effectiveHausdorffDim_eq_one (isMartinLofRandomIn_const_false_iff.mp hX)⟩

/-- Oracle-relativization separation witness: there exist `O` and `X` with
`effectiveHausdorffDimIn O X < effectiveHausdorffDim X`. -/
theorem exists_effectiveHausdorffDimIn_lt_effectiveHausdorffDim :
    ∃ O X : ℕ → Bool, effectiveHausdorffDimIn O X < effectiveHausdorffDim X := by
  obtain ⟨X, hX⟩ := exists_isMartinLofRandomIn (fun _ ↦ false)
  refine ⟨X, X, ?_⟩
  rw [ComputableIn.effectiveHausdorffDimIn_eq_zero (computableIn_self X),
    IsMartinLofRandom.effectiveHausdorffDim_eq_one (isMartinLofRandomIn_const_false_iff.mp hX)]
  exact zero_lt_one

end ExtremalAndJoinBounds

end PaperLib.Computability
