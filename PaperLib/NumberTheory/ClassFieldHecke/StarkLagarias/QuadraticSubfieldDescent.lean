module

public import PaperLib.NumberTheory.ClassFieldHecke.BrauerDescent
public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.DiscriminantTower
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import TauCeti.NumberTheory.NumberField.Quadratic.Model

import PaperLib.NumberTheory.ClassFieldHecke.Chebotarev.ArtinBridge
import PaperLib.NumberTheory.ClassFieldHecke.DedekindZeta
import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.HeilbronnStark
import PaperLib.NumberTheory.ClassFieldHecke.HeckeIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Rat.Lemmas
import Mathlib.FieldTheory.IsAlgClosed.Basic
import TauCeti.NumberTheory.Multiquadratic.Degree
import TauCeti.NumberTheory.Multiquadratic.Galois.Group

/-!
# Quadratic Subfield Descent, Discriminant Towers, and Aramata–Brauer Monotonicity

This module formalizes H. M. Stark's quadratic subfield induction, relative-degree
discriminant-tower exponent sharpening, strict Minkowski threshold comparison, Aramata–Brauer
multiplicity monotonicity along subfields, odd-degree Galois non-vanishing, normal-closure
descent for arbitrary non-Galois number fields, and biquadratic sharpness witnesses.

## Mathematical overview

1. **Thresholds and discriminant towers**: for `F ≤ L`, `|d_F| ^ [L : F] ∣ |d_L|`.
   When `[F : ℚ] = 2`, `[L : ℚ]` is even, `|d_F| ^ ([L : ℚ] / 2) ∣ |d_L|`,
   `|d_F| ≤ |d_L| ^ (2 / [L : ℚ])`, and `log |d_F| ≤ (2 / [L : ℚ]) * log |d_L|`. For `[L : ℚ] > 1`,
   `[L : ℚ] < 4 * log |d_L|`, so `[1 - 1 / (4 * log |d_L|), 1) ⊂ (1 - 1 / [L : ℚ], 1)`.
2. **Aramata–Brauer and Stark–Heilbronn descent**: on `(0, 1)`, `meromorphicOrderAt
   (dedekindZetaMulSubOne K) β ≤ meromorphicOrderAt (dedekindZetaMulSubOne L) β` for `K ≤ L`, and
   any simple real zero of `dedekindZetaMulSubOne L` descends to a unique quadratic subfield `F ≤ L`
   satisfying `∀ K, dedekindZetaCont K β = 0 ↔ F ≤ K`.
3. **Odd-degree non-vanishing, Lemma 8, and biquadratic sharpness**: odd-degree Galois fields have
   no quadratic subfields and no simple real zeros in `(0, 1)`. Arbitrary subfields `K ≤ L` inherit
   descent when `ζ_L` has order `≤ 1`, with witnesses over `ℚ`, `ℚ(i)`, `ℚ(ζ₃)`, `ℤ/4ℤ`,
   `ℤ/2ℤ × ℤ/2ℤ`, and `ℚ(√d₁, √d₂)`.

## References

* H. M. Stark, *Some effective cases of the Brauer–Siegel theorem*, Invent. Math. 23 (1974),
  135–152, Lemmas 4, 8 and Theorem 1.
* H. Heilbronn, *On real zeros of Dedekind ζ-functions*, Canad. J. Math. 25 (1973), 870–873.
* R. Brauer, *On the Zeta-functions of algebraic number fields*, Amer. J. Math. 69 (1947), 243–250.
-/

@[expose] public section

open Complex Filter Polynomial Set Topology
open NumberField NumberField.BrauerSiegel NumberField.Hecke
open TauCeti TauCeti.ClassFieldTheory TauCeti.LFunctions TauCeti.Multiquadratic
open scoped BigOperators NumberField

namespace NumberField.StarkLagarias

universe u v

/-! ### Part 1: Thresholds, Quadratic Subfield Carrier, and Discriminant-Tower Bounds -/

/-- Bundled quadratic intermediate field `F` inside a number field `L / ℚ`. -/
@[ext]
structure StarkQuadSubfield (L : Type u) [Field L] [NumberField L] : Type u where
  /-- Underlying intermediate field of `L / ℚ`. -/
  subfield : IntermediateField ℚ L
  /-- Degree condition `[F : ℚ] = 2`. -/
  finrank_eq_two : Module.finrank ℚ subfield = 2

/-- The underlying intermediate field of a `StarkQuadSubfield` has degree `2` over `ℚ`. -/
@[scoped simp]
theorem starkQuad_subfield_finrank {L : Type u} [Field L] [NumberField L]
    (F : StarkQuadSubfield L) : Module.finrank ℚ F.subfield = 2 :=
  F.finrank_eq_two

/-- Simp projection for constructing a `StarkQuadSubfield`. -/
@[simp]
theorem starkQuad_subfield_mk_subfield {L : Type u} [Field L] [NumberField L]
    (E : IntermediateField ℚ L) (hE : Module.finrank ℚ E = 2) :
    (StarkQuadSubfield.mk E hE).subfield = E := rfl

/-- The degree zero-free threshold `1 - 1 / [L : ℚ]` of a number field `L`. -/
noncomputable def starkQuadDegreeThreshold (L : Type u) [Field L] [NumberField L] : ℝ :=
  1 - 1 / (Module.finrank ℚ L : ℝ)

/-- The Stark logarithmic threshold `1 - 1 / (4 * log |d_L|)` of a number field `L`. -/
noncomputable def starkQuadLogThreshold (L : Type u) [Field L] [NumberField L] : ℝ :=
  1 - 1 / (4 * Real.log ((NumberField.discr L).natAbs : ℝ))

/-- Over `ℚ`, the degree threshold `1 - 1 / [ℚ : ℚ]` vanishes. -/
@[simp]
theorem starkQuad_degreeThreshold_rat : starkQuadDegreeThreshold ℚ = 0 := by
  simp [starkQuadDegreeThreshold]

/-- Over `ℚ`, `|d_ℚ| = 1` and `log |d_ℚ| = 0`, so `starkQuadLogThreshold ℚ = 1`. -/
@[simp]
theorem starkQuad_logThreshold_rat : starkQuadLogThreshold ℚ = 1 := by
  simp [starkQuadLogThreshold]

/-- **Relative-degree discriminant-tower power divisibility**: `|d_F| ^ [L : F] ∣ |d_L|` and
`|d_F| ^ [L : F] ≤ |d_L|` for any `F : IntermediateField ℚ L`. -/
theorem starkQuad_discr_pow_dvd {L : Type u} [Field L] [NumberField L]
    (F : IntermediateField ℚ L) :
    ((NumberField.discr F).natAbs) ^ (Module.finrank F L) ∣ (NumberField.discr L).natAbs ∧
      ((NumberField.discr F).natAbs) ^ (Module.finrank F L) ≤ (NumberField.discr L).natAbs := by
  have hdvd := TauCeti.LFunctions.natAbs_discr_pow_dvd_of_intermediateField F L
  exact ⟨hdvd, Nat.le_of_dvd (Int.natAbs_pos.mpr (NumberField.discr_ne_zero L)) hdvd⟩

/-- **Degree parity of a quadratic container**: if `[F : ℚ] = 2`, then `2 ∣ [L : ℚ]`, `[L : ℚ]` is
even, and `[L : F] = [L : ℚ] / 2`. -/
theorem starkQuad_even_finrank_of_subfield {L : Type u} [Field L] [NumberField L]
    (F : IntermediateField ℚ L) (hF : Module.finrank ℚ F = 2) :
    2 ∣ Module.finrank ℚ L ∧ Even (Module.finrank ℚ L) ∧
      Module.finrank F L = Module.finrank ℚ L / 2 := by
  have hmul : 2 * Module.finrank F L = Module.finrank ℚ L :=
    hF ▸ Module.finrank_mul_finrank ℚ F L
  have hdvd : 2 ∣ Module.finrank ℚ L := ⟨Module.finrank F L, hmul.symm⟩
  exact ⟨hdvd, even_iff_two_dvd.mpr hdvd,
    by rw [← hmul, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]⟩

/-- **Half-degree discriminant-power divisibility**: `|d_F| ^ ([L : ℚ] / 2) ∣ |d_L|`. -/
theorem starkQuad_discr_pow_half_dvd {L : Type u} [Field L] [NumberField L]
    (F : IntermediateField ℚ L) (hF : Module.finrank ℚ F = 2) :
    ((NumberField.discr F).natAbs) ^ (Module.finrank ℚ L / 2) ∣ (NumberField.discr L).natAbs ∧
      ((NumberField.discr F).natAbs) ^ (Module.finrank ℚ L / 2) ≤ (NumberField.discr L).natAbs :=
  (starkQuad_even_finrank_of_subfield F hF).2.2 ▸ starkQuad_discr_pow_dvd F

/-- **Quadratic discriminant root bound**: `|d_F| ≤ |d_L| ^ (2 / [L : ℚ])` when `[F : ℚ] = 2`. -/
theorem starkQuad_discr_rpow_le {L : Type u} [Field L] [NumberField L]
    (F : IntermediateField ℚ L) (hF : Module.finrank ℚ F = 2) :
    ((NumberField.discr F).natAbs : ℝ) ≤
      ((NumberField.discr L).natAbs : ℝ) ^ (2 / (Module.finrank ℚ L : ℝ)) := by
  have hpow := (starkQuad_discr_pow_dvd F).2
  have hmul : 2 * Module.finrank F L = Module.finrank ℚ L :=
    hF ▸ Module.finrank_mul_finrank ℚ F L
  have hk_pos : (0 : ℝ) < (Module.finrank F L : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hDF_nn : (0 : ℝ) ≤ ((NumberField.discr F).natAbs : ℝ) := Nat.cast_nonneg _
  have hle_real : ((NumberField.discr F).natAbs : ℝ) ^ (Module.finrank F L : ℝ) ≤
      ((NumberField.discr L).natAbs : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hpow
  have hexp : (Module.finrank F L : ℝ) * (2 / (Module.finrank ℚ L : ℝ)) = 1 := by
    rw [show (Module.finrank ℚ L : ℝ) = 2 * (Module.finrank F L : ℝ) by exact_mod_cast hmul.symm]
    field_simp [hk_pos.ne']
  have hn_pos : (0 : ℝ) < (Module.finrank ℚ L : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  calc ((NumberField.discr F).natAbs : ℝ) = ((NumberField.discr F).natAbs : ℝ) ^ (1 : ℝ) :=
        (Real.rpow_one _).symm
    _ = (((NumberField.discr F).natAbs : ℝ) ^ (Module.finrank F L : ℝ)) ^
          (2 / (Module.finrank ℚ L : ℝ)) := by rw [← Real.rpow_mul hDF_nn, hexp]
    _ ≤ ((NumberField.discr L).natAbs : ℝ) ^ (2 / (Module.finrank ℚ L : ℝ)) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hDF_nn _) hle_real (by positivity)

/-- **Quadratic logarithmic discriminant bound**: `log |d_F| ≤ (2 / [L : ℚ]) * log |d_L|`. -/
theorem starkQuad_log_discr_le {L : Type u} [Field L] [NumberField L]
    (F : IntermediateField ℚ L) (hF : Module.finrank ℚ F = 2) :
    Real.log ((NumberField.discr F).natAbs : ℝ) ≤
      (2 / (Module.finrank ℚ L : ℝ)) * Real.log ((NumberField.discr L).natAbs : ℝ) := by
  have hDF_pos : (0 : ℝ) < ((NumberField.discr F).natAbs : ℝ) :=
    Nat.cast_pos.mpr (Int.natAbs_pos.mpr (NumberField.discr_ne_zero F))
  have hDL_pos : (0 : ℝ) < ((NumberField.discr L).natAbs : ℝ) :=
    Nat.cast_pos.mpr (Int.natAbs_pos.mpr (NumberField.discr_ne_zero L))
  have hlog := Real.log_le_log hDF_pos (starkQuad_discr_rpow_le F hF)
  rwa [Real.log_rpow hDL_pos] at hlog

/-- Bundled discriminant-tower package for any `F : StarkQuadSubfield L`. -/
theorem starkQuad_subfield_discr_bounds {L : Type u} [Field L] [NumberField L]
    (F : StarkQuadSubfield L) :
    Even (Module.finrank ℚ L) ∧
      ((NumberField.discr F.subfield).natAbs) ^ (Module.finrank ℚ L / 2) ∣
        (NumberField.discr L).natAbs ∧
      ((NumberField.discr F.subfield).natAbs : ℝ) ≤
        ((NumberField.discr L).natAbs : ℝ) ^ (2 / (Module.finrank ℚ L : ℝ)) ∧
      Real.log ((NumberField.discr F.subfield).natAbs : ℝ) ≤
        (2 / (Module.finrank ℚ L : ℝ)) * Real.log ((NumberField.discr L).natAbs : ℝ) :=
  ⟨(starkQuad_even_finrank_of_subfield F.subfield F.finrank_eq_two).2.1,
    (starkQuad_discr_pow_half_dvd F.subfield F.finrank_eq_two).1,
    starkQuad_discr_rpow_le F.subfield F.finrank_eq_two,
    starkQuad_log_discr_le F.subfield F.finrank_eq_two⟩

/-! ### Part 2: Strict Minkowski Bridge Between Degree and Logarithmic Thresholds -/

/-- For every number field `L`, `0 ≤ starkQuadDegreeThreshold L < 1`. -/
theorem starkQuad_degreeThreshold_bounds (L : Type u) [Field L] [NumberField L] :
    0 ≤ starkQuadDegreeThreshold L ∧ starkQuadDegreeThreshold L < 1 := by
  rw [starkQuadDegreeThreshold]
  have hn_pos : (0 : ℝ) < (Module.finrank ℚ L : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hn_ge1 : (1 : ℝ) ≤ (Module.finrank ℚ L : ℝ) := Nat.one_le_cast.mpr Module.finrank_pos
  have hdiv_pos : 0 < 1 / (Module.finrank ℚ L : ℝ) := one_div_pos.mpr hn_pos
  have hdiv_le1 : 1 / (Module.finrank ℚ L : ℝ) ≤ 1 := div_le_one_of_le₀ hn_ge1 hn_pos.le
  exact ⟨by linarith, by linarith⟩

/-- **Strict Minkowski discriminant inequality**: `1 < log |d_L|` and `[L : ℚ] < 4 * log |d_L|`
whenever `1 < [L : ℚ]`. -/
theorem starkQuad_finrank_lt_four_mul_log_discr {L : Type u} [Field L] [NumberField L]
    (h : 1 < Module.finrank ℚ L) :
    1 < Real.log ((NumberField.discr L).natAbs : ℝ) ∧
      (Module.finrank ℚ L : ℝ) < 4 * Real.log ((NumberField.discr L).natAbs : ℝ) := by
  set n : ℕ := Module.finrank ℚ L
  have hgt2 : 2 < |NumberField.discr L| := NumberField.abs_discr_gt_two h
  have h3real : (3 : ℝ) ≤ ((NumberField.discr L).natAbs : ℝ) := by
    have hge3 : (3 : ℤ) ≤ ((NumberField.discr L).natAbs : ℤ) := by
      rw [Int.natCast_natAbs]
      omega
    exact_mod_cast hge3
  have hlog_gt1 : 1 < Real.log ((NumberField.discr L).natAbs : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1)
      (lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num)) h3real)
  have hmink : (4 / 9 : ℝ) * (3 * Real.pi / 4) ^ n ≤ ((NumberField.discr L).natAbs : ℝ) := by
    have hm := NumberField.abs_discr_ge h
    rwa [← Int.natCast_natAbs, Int.cast_natCast] at hm
  have hpow_strict : (9 / 4 : ℝ) ^ (n - 1) < ((NumberField.discr L).natAbs : ℝ) := by
    have hbase : (4 / 9 : ℝ) * (9 / 4 : ℝ) ^ n = (9 / 4 : ℝ) ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
      ring
    have hlt_pow : (9 / 4 : ℝ) ^ n < (3 * Real.pi / 4) ^ n :=
      pow_lt_pow_left₀ (by linarith [Real.pi_gt_three]) (by norm_num) (by omega)
    have hmul_lt := mul_lt_mul_of_pos_left hlt_pow (by norm_num : (0 : ℝ) < 4 / 9)
    linarith
  have hlog_pow : ((n - 1 : ℕ) : ℝ) * Real.log (9 / 4 : ℝ) <
      Real.log ((NumberField.discr L).natAbs : ℝ) := by
    have hlt := Real.log_lt_log (by positivity) hpow_strict
    rwa [Real.log_pow] at hlt
  have hlog94_gt : (1 / 2 : ℝ) < Real.log (9 / 4 : ℝ) := by
    rw [← Real.log_exp (1 / 2 : ℝ)]
    refine Real.log_lt_log (Real.exp_pos _) ?_
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
      rw [sq, ← Real.exp_add]
      norm_num
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2 : ℝ)]
  have hn_half : (n : ℝ) / 2 ≤ ((n - 1 : ℕ) : ℝ) := by
    have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have hn2_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n from h)
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hquarter : (n : ℝ) / 4 < ((n - 1 : ℕ) : ℝ) * Real.log (9 / 4 : ℝ) := by
    calc (n : ℝ) / 4 = ((n : ℝ) / 2) * (1 / 2) := by ring
      _ < ((n : ℝ) / 2) * Real.log (9 / 4 : ℝ) :=
          mul_lt_mul_of_pos_left hlog94_gt (by positivity)
      _ ≤ ((n - 1 : ℕ) : ℝ) * Real.log (9 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right hn_half (by linarith)
  exact ⟨hlog_gt1, by linarith⟩

/-- **Threshold inclusion via Minkowski's bound**: whenever `1 < [L : ℚ]`,
`0 < starkQuadDegreeThreshold L < starkQuadLogThreshold L < 1` and
`3 / 4 < starkQuadLogThreshold L`. -/
theorem starkQuad_degreeThreshold_lt_logThreshold {L : Type u} [Field L] [NumberField L]
    (h : 1 < Module.finrank ℚ L) :
    0 < starkQuadDegreeThreshold L ∧ starkQuadDegreeThreshold L < starkQuadLogThreshold L ∧
      3 / 4 < starkQuadLogThreshold L ∧ starkQuadLogThreshold L < 1 := by
  obtain ⟨hlog1, hmink⟩ := starkQuad_finrank_lt_four_mul_log_discr h
  rw [starkQuadDegreeThreshold, starkQuadLogThreshold]
  have hn_gt1 : (1 : ℝ) < (Module.finrank ℚ L : ℝ) := by exact_mod_cast h
  have hn_pos : (0 : ℝ) < (Module.finrank ℚ L : ℝ) := by linarith
  have hinv_lt1 : 1 / (Module.finrank ℚ L : ℝ) < 1 := (div_lt_one hn_pos).mpr hn_gt1
  have hinv_mink := one_div_lt_one_div_of_lt hn_pos hmink
  have hinv_quarter : 1 / (4 * Real.log ((NumberField.discr L).natAbs : ℝ)) < 1 / 4 :=
    one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  have hinv_pos : 0 < 1 / (4 * Real.log ((NumberField.discr L).natAbs : ℝ)) :=
    one_div_pos.mpr (by linarith)
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem one_lt_finrank_and_pos_of_mem_logRegion {L : Type u} [Field L] [NumberField L]
    {β : ℝ} (hβ_lo : starkQuadLogThreshold L ≤ β) (hβ_hi : β < 1) :
    1 < Module.finrank ℚ L ∧ starkQuadDegreeThreshold L < β ∧ 0 < β := by
  have hn_gt1 : 1 < Module.finrank ℚ L := by
    by_contra hle1
    have hn_pos : 0 < Module.finrank ℚ L := Module.finrank_pos
    have hn1 : Module.finrank ℚ L = 1 := by omega
    have hinj : Function.Injective (algebraMap ℚ L) := (algebraMap ℚ L).injective
    have hbij : Function.Bijective (algebraMap ℚ L) := ⟨hinj, by
      change Function.Surjective (Algebra.linearMap ℚ L)
      rw [← LinearMap.range_eq_top]
      exact Submodule.eq_top_of_finrank_eq
        ((LinearMap.finrank_range_of_inj hinj).trans (by rw [Module.finrank_self, hn1]))⟩
    let e : ℚ ≃ₐ[ℚ] L := AlgEquiv.ofBijective (Algebra.ofId ℚ L) hbij
    have hdiscr : NumberField.discr L = 1 := by
      rw [← NumberField.discr_eq_discr_of_algEquiv ℚ e, NumberField.discr_rat]
    rw [starkQuadLogThreshold, hdiscr] at hβ_lo
    norm_num at hβ_lo
    linarith
  obtain ⟨hdeg_pos, hlt, _, _⟩ := starkQuad_degreeThreshold_lt_logThreshold hn_gt1
  exact ⟨hn_gt1, hlt.trans_le hβ_lo, hdeg_pos.trans (hlt.trans_le hβ_lo)⟩

/-! ### Part 3: Analytic Continuation Bridge Between `dedekindZetaCont` and `dedekindZetaC` -/

private theorem dedekindZetaC_eq_dedekindZeta_local (K : Type) [Field K] [NumberField K]
    {s : ℂ} (hs : 1 < s.re) : dedekindZetaC K s = NumberField.dedekindZeta K s := by
  rw [dedekindZetaC_eq_dedekindZetaCont (zero_lt_one.trans hs) (fun h ↦ by simp [h] at hs)]
  exact dedekindZetaCont_eq_dedekindZeta_of_one_lt_re hs

private theorem differentiable_inv_Gammaℝ_local :
    Differentiable ℂ (fun z : ℂ ↦ (Gammaℝ z)⁻¹) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [show (fun z : ℂ ↦ (Gammaℝ z)⁻¹) =
      fun z : ℂ ↦ (Real.pi : ℂ) ^ (z / 2) * (Complex.Gamma (z / 2))⁻¹ from funext fun z ↦ by
    rw [Gammaℝ_def, mul_inv, ← Complex.cpow_neg, neg_div, neg_neg]]
  exact fun z ↦ ((differentiableAt_id.div_const 2).const_cpow (Or.inl hpi)).mul
    (Complex.differentiable_one_div_Gamma.differentiableAt.comp z (differentiableAt_id.div_const 2))

private theorem differentiable_inv_Gammaℂ_local :
    Differentiable ℂ (fun z : ℂ ↦ (Gammaℂ z)⁻¹) := by
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [show (fun z : ℂ ↦ (Gammaℂ z)⁻¹) =
      fun z : ℂ ↦ (2 : ℂ)⁻¹ * (2 * (Real.pi : ℂ)) ^ z * (Complex.Gamma z)⁻¹ from funext fun z ↦ by
    rw [Gammaℂ_def, mul_inv, mul_inv, ← Complex.cpow_neg, neg_neg]]
  exact fun z ↦ (DifferentiableAt.const_mul (differentiableAt_id.const_cpow (Or.inl h2pi)) _).mul
    (Complex.differentiable_one_div_Gamma z)

private theorem exists_analyticAt_zero_archFactor (K : Type) [Field K] [NumberField K] :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H 0 ∧ ∀ {z : ℂ}, z ≠ 0 →
      (Gammaℝ z)⁻¹ ^ NumberField.InfinitePlace.nrRealPlaces K *
        (Gammaℂ z)⁻¹ ^ NumberField.InfinitePlace.nrComplexPlaces K = z * H z := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero hpi
  let qR : ℂ → ℂ := fun z ↦ (2 : ℂ)⁻¹ * (Real.pi : ℂ) ^ (z / 2) * (Complex.Gamma (z / 2 + 1))⁻¹
  let qC : ℂ → ℂ := fun z ↦ (2 : ℂ)⁻¹ * (2 * (Real.pi : ℂ)) ^ z * (Complex.Gamma (z + 1))⁻¹
  have hqR_diff : Differentiable ℂ qR := fun z ↦
    (DifferentiableAt.const_mul
      ((differentiableAt_id.div_const 2).const_cpow (Or.inl hpi)) _).mul
      (Complex.differentiable_one_div_Gamma.differentiableAt.comp z
        ((differentiableAt_id.div_const 2).add_const 1))
  have hqC_diff : Differentiable ℂ qC := fun z ↦
    (DifferentiableAt.const_mul (differentiableAt_id.const_cpow (Or.inl h2pi)) _).mul
      (Complex.differentiable_one_div_Gamma.differentiableAt.comp z
        (differentiableAt_id.add_const 1))
  have hdeg := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K
  have hpos_deg : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hor : 1 ≤ NumberField.InfinitePlace.nrRealPlaces K ∨
      1 ≤ NumberField.InfinitePlace.nrComplexPlaces K := by omega
  rcases hor with hr1 | hr2
  · refine ⟨fun z ↦ qR z * (Gammaℝ z)⁻¹ ^ (NumberField.InfinitePlace.nrRealPlaces K - 1) *
        (Gammaℂ z)⁻¹ ^ NumberField.InfinitePlace.nrComplexPlaces K,
      ((hqR_diff.analyticAt 0).mul ((differentiable_inv_Gammaℝ_local.pow _).analyticAt 0)).mul
        ((differentiable_inv_Gammaℂ_local.pow _).analyticAt 0), fun {z} hz ↦ ?_⟩
    have hqR_mul : (Gammaℝ z)⁻¹ = z * qR z := by
      dsimp only [qR]
      rw [Gammaℝ_def, mul_inv, ← Complex.cpow_neg, neg_div, neg_neg,
        Complex.Gamma_add_one (z / 2) (div_ne_zero hz two_ne_zero), mul_inv]
      field_simp [hz]
    have hpow : (Gammaℝ z)⁻¹ ^ NumberField.InfinitePlace.nrRealPlaces K =
        (Gammaℝ z)⁻¹ ^ (NumberField.InfinitePlace.nrRealPlaces K - 1) * (z * qR z) := by
      rw [show NumberField.InfinitePlace.nrRealPlaces K =
        (NumberField.InfinitePlace.nrRealPlaces K - 1) + 1 by omega, pow_succ]
      exact congrArg _ hqR_mul
    rw [hpow]
    ring
  · refine ⟨fun z ↦ (Gammaℝ z)⁻¹ ^ NumberField.InfinitePlace.nrRealPlaces K *
        (qC z * (Gammaℂ z)⁻¹ ^ (NumberField.InfinitePlace.nrComplexPlaces K - 1)),
      ((differentiable_inv_Gammaℝ_local.pow _).analyticAt 0).mul
        ((hqC_diff.analyticAt 0).mul ((differentiable_inv_Gammaℂ_local.pow _).analyticAt 0)),
      fun {z} hz ↦ ?_⟩
    have hqC_mul : (Gammaℂ z)⁻¹ = z * qC z := by
      dsimp only [qC]
      rw [Gammaℂ_def, mul_inv, mul_inv, ← Complex.cpow_neg, neg_neg,
        Complex.Gamma_add_one z hz, mul_inv]
      field_simp [hz]
    have hpow : (Gammaℂ z)⁻¹ ^ NumberField.InfinitePlace.nrComplexPlaces K =
        (Gammaℂ z)⁻¹ ^ (NumberField.InfinitePlace.nrComplexPlaces K - 1) * (z * qC z) := by
      rw [show NumberField.InfinitePlace.nrComplexPlaces K =
        (NumberField.InfinitePlace.nrComplexPlaces K - 1) + 1 by omega, pow_succ]
      exact congrArg _ hqC_mul
    rw [hpow]
    ring

private theorem analyticOnNhd_dedekindZetaC_compl_one_local (K : Type) [Field K] [NumberField K] :
    AnalyticOnNhd ℂ (dedekindZetaC K) {(1 : ℂ)}ᶜ := by
  intro s hs1
  have hmem_ne1 : s ≠ 1 := hs1
  have hnfon : MeromorphicNFOn (dedekindZetaC K) Set.univ :=
    TauCeti.LFunctions.meromorphicNFOn_dedekindZetaC K
  have hgev : dedekindZetaC K =ᶠ[𝓝[≠] s] dedekindZetaCont K := by
    rw [TauCeti.LFunctions.dedekindZetaC_def]
    exact TauCeti.meromorphicContinuation_eventuallyEq (meromorphic_dedekindZetaCont (K := K))
      (analyticOnNhd_dedekindZetaCont_re_pos_ne_one.mono fun z hz ↦
        ⟨zero_lt_one.trans hz, fun h ↦ by simp [h] at hz⟩)
      (fun z hz ↦ dedekindZetaCont_eq_dedekindZeta_of_one_lt_re hz) s
  have hD0 : (((NumberField.discr K).natAbs : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Nat.cast_pos.mpr (Int.natAbs_pos.mpr (NumberField.discr_ne_zero K))).ne'
  have hD_diff : Differentiable ℂ
      (fun z : ℂ ↦ (((NumberField.discr K).natAbs : ℝ) : ℂ) ^ (-z / 2)) :=
    fun z ↦ (differentiableAt_id.neg.div_const 2).const_cpow (Or.inl hD0)
  by_cases hs0 : s = 0
  · subst hs0
    obtain ⟨H, hH_ana, hH_eq⟩ := exists_analyticAt_zero_archFactor K
    let mΛ : ℂ → ℂ := fun z ↦ z * completedDedekindZeta₀ K z - (2 * zetaKernelConst K : ℂ) +
      z * (2 * zetaKernelConst K : ℂ) / (z - 1)
    have hmΛ_ana : AnalyticAt ℂ mΛ 0 := by
      have hd : DifferentiableOn ℂ mΛ {(1 : ℂ)}ᶜ := fun z hz ↦
        (((differentiableAt_id.mul (differentiable_completedDedekindZeta₀ z)).sub
          (differentiableAt_const _)).add ((differentiableAt_id.mul (differentiableAt_const _)).div
            (differentiableAt_id.sub (differentiableAt_const 1))
            (sub_ne_zero.mpr hz))).differentiableWithinAt
      exact (hd.analyticOnNhd isOpen_ne) 0 zero_ne_one
    let F₀ : ℂ → ℂ := fun z ↦ (((NumberField.discr K).natAbs : ℝ) : ℂ) ^ (-z / 2) * H z * mΛ z
    have hF₀_ana : AnalyticAt ℂ F₀ 0 := ((hD_diff.analyticAt 0).mul hH_ana).mul hmΛ_ana
    have hev0 : dedekindZetaC K =ᶠ[𝓝[≠] 0] F₀ := by
      filter_upwards [hgev, self_mem_nhdsWithin] with z hzc hz0
      have hmΛ_mul : z * completedDedekindZeta K z = mΛ z := by
        dsimp only [mΛ]
        rw [completedDedekindZeta_eq_add_poles, mul_add, mul_sub, mul_div_cancel₀ _ hz0]
        ring
      rw [hzc, dedekindZetaCont_def, mul_assoc
        ((((NumberField.discr K).natAbs : ℝ) : ℂ) ^ (-z / 2)), hH_eq hz0]
      calc (((NumberField.discr K).natAbs : ℝ) : ℂ) ^ (-z / 2) * (z * H z) *
              completedDedekindZeta K z
          = (((NumberField.discr K).natAbs : ℝ) : ℂ) ^ (-z / 2) * H z *
              (z * completedDedekindZeta K z) := by ring
        _ = F₀ z := by rw [hmΛ_mul]
    exact hF₀_ana.congr (((hnfon (Set.mem_univ 0)).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
      hF₀_ana.meromorphicNFAt).mp hev0).symm
  · have hopen : IsOpen ({z : ℂ | z ≠ 0} ∩ {z : ℂ | z ≠ 1}) := isOpen_ne.inter isOpen_ne
    have hcont_ana : AnalyticAt ℂ (dedekindZetaCont K) s := by
      have hd : DifferentiableOn ℂ (dedekindZetaCont K)
          ({z : ℂ | z ≠ 0} ∩ {z : ℂ | z ≠ 1}) := by
        rw [show dedekindZetaCont K = _ from funext (dedekindZetaCont_def (K := K))]
        intro z ⟨hz0, hz1⟩
        have hΛd : DifferentiableAt ℂ (completedDedekindZeta K) z := by
          rw [show completedDedekindZeta K = _ from funext completedDedekindZeta_eq_add_poles]
          exact (((differentiable_completedDedekindZeta₀ z).sub
            ((differentiableAt_const _).div differentiableAt_id hz0)).add
            ((differentiableAt_const _).div
              (differentiableAt_id.sub (differentiableAt_const 1)) (sub_ne_zero.mpr hz1)))
        exact ((((hD_diff z).mul ((differentiable_inv_Gammaℝ_local.pow _) z)).mul
          ((differentiable_inv_Gammaℂ_local.pow _) z)).mul hΛd).differentiableWithinAt
      exact (hd.analyticOnNhd hopen) s ⟨hs0, hmem_ne1⟩
    exact hcont_ana.congr (((hnfon (Set.mem_univ s)).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
      hcont_ana.meromorphicNFAt).mp hgev).symm

private theorem heckeLFunctionC_primitive_eq_heckeL_of_ne_one {K : Type} [Field K] [NumberField K]
    {ψ : PrimitiveRayClassCharacter K} (hψ : ψ ≠ 1) :
    TauCeti.LFunctions.heckeLFunctionC ψ.character = TauCeti.LFunctions.heckeL ψ := by
  rw [TauCeti.LFunctions.heckeLFunctionC_def]
  have han : AnalyticOnNhd ℂ (TauCeti.LFunctions.heckeL ψ) Set.univ :=
    ((TauCeti.LFunctions.differentiable_heckeL_of_ne_one hψ).differentiableOn).analyticOnNhd
      isOpen_univ
  refine TauCeti.meromorphicContinuation_eq han.meromorphicNFOn fun s hs ↦ ?_
  rw [TauCeti.LFunctions.heckeL_eq_heckeLSeries ψ hs, TauCeti.LFunctions.heckeLSeries_def]

private theorem differentiable_heckeLFunctionC_local {K : Type} [Field K] [NumberField K]
    {𝔪 : TauCeti.GlobalNumberFields.Modulus K}
    {χ : TauCeti.GlobalNumberFields.RayClassCharacter 𝔪} (hχ : χ ≠ 1) :
    Differentiable ℂ (TauCeti.LFunctions.heckeLFunctionC χ) := by
  have hψ_ne : PrimitiveRayClassCharacter.of χ ≠ 1 := fun h1 ↦ hχ <| by
    obtain ⟨_, hchar⟩ := PrimitiveRayClassCharacter.of_eq_iff.mp h1
    rw [← hchar, PrimitiveRayClassCharacter.character_one, map_one]
  have hg_diff : Differentiable ℂ fun z ↦
      TauCeti.LFunctions.heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character z *
        (PrimitiveRayClassCharacter.of χ).character.eulerCorrection 𝔪 z := by
    rw [heckeLFunctionC_primitive_eq_heckeL_of_ne_one hψ_ne]
    exact (TauCeti.LFunctions.differentiable_heckeL_of_ne_one hψ_ne).mul
      ((PrimitiveRayClassCharacter.of χ).character.differentiable_eulerCorrection 𝔪)
  rwa [show TauCeti.LFunctions.heckeLFunctionC χ = _ from funext fun s ↦
    (((TauCeti.LFunctions.meromorphicNFOn_heckeLFunctionC χ
        (Set.mem_univ s)).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
      (hg_diff.analyticAt s).meromorphicNFAt).mp
      (TauCeti.LFunctions.heckeLFunctionC_eventuallyEq_primitive χ s)).eq_of_nhds]

private theorem heckeLFunctionC_eq_LSeries_local {K : Type} [Field K] [NumberField K]
    {𝔪 : TauCeti.GlobalNumberFields.Modulus K}
    (χ : TauCeti.GlobalNumberFields.RayClassCharacter 𝔪) {s : ℂ} (hs : 1 < s.re) :
    TauCeti.LFunctions.heckeLFunctionC χ s =
      LSeries (TauCeti.normCoeff K χ.toUnitaryIdealWeight.toIdealArithmeticFunction) s := by
  rw [TauCeti.LFunctions.heckeLFunctionC_eq_primitive χ hs]
  conv_rhs => rw [← PrimitiveRayClassCharacter.induced_character_of χ]
  rw [TauCeti.GlobalNumberFields.RayClassCharacter.LSeries_induced
    (PrimitiveRayClassCharacter.conductor_of_dvd χ) (PrimitiveRayClassCharacter.of χ).character hs]
  congr 1
  by_cases h1 : PrimitiveRayClassCharacter.of χ = 1
  · rw [h1, PrimitiveRayClassCharacter.character_one]
    have heq_zeta :
        TauCeti.LFunctions.heckeLFunctionC
          (1 : TauCeti.GlobalNumberFields.RayClassCharacter
            (TauCeti.GlobalNumberFields.Modulus.one K)) = dedekindZetaC K := by
      rw [TauCeti.LFunctions.heckeLFunctionC_def, TauCeti.LFunctions.dedekindZetaC_def,
        TauCeti.GlobalNumberFields.RayClassCharacter.toUnitaryIdealWeight_one_modulus_one,
        TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_one]
      congr 1
      funext z
      exact (TauCeti.dedekindZeta_eq_LSeries_normCoeff_one K z).symm
    rw [heq_zeta, dedekindZetaC_eq_dedekindZeta_local K hs,
      TauCeti.GlobalNumberFields.RayClassCharacter.toUnitaryIdealWeight_one_modulus_one,
      TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_one,
      TauCeti.dedekindZeta_eq_LSeries_normCoeff_one]
  · rw [heckeLFunctionC_primitive_eq_heckeL_of_ne_one h1,
      TauCeti.LFunctions.heckeL_eq_heckeLSeries _ hs, TauCeti.LFunctions.heckeLSeries_def]

private theorem dedekindZetaCont_eq_dedekindZetaC_of_re_pos (K : Type) [Field K] [NumberField K]
    {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    dedekindZetaCont K s = dedekindZetaC K s :=
  (dedekindZetaC_eq_dedekindZetaCont hs hs1).symm

private theorem analyticOrderAt_dedekindZetaC_ne_top (K : Type) [Field K] [NumberField K]
    {β : ℝ} (hβ1 : β < 1) :
    analyticOrderAt (dedekindZetaC K) (β : ℂ) ≠ ⊤ := by
  have hβne1 : (β : ℂ) ≠ 1 := fun h ↦ hβ1.ne (Complex.ofReal_injective (by simpa using h))
  have h2ne1 : (2 : ℂ) ≠ 1 := by norm_num
  have h2_nz : dedekindZetaC K 2 ≠ 0 := by
    rw [dedekindZetaC_eq_dedekindZeta_local K (by norm_num : (1 : ℝ) < (2 : ℂ).re)]
    exact dedekindZeta_ne_zero_of_one_lt_re (by norm_num : (1 : ℝ) < (2 : ℂ).re)
  have hana := analyticOnNhd_dedekindZetaC_compl_one_local K
  have h2_ord : analyticOrderAt (dedekindZetaC K) 2 ≠ ⊤ := by
    rw [(hana 2 h2ne1).analyticOrderAt_eq_zero.mpr h2_nz]
    exact ENat.zero_ne_top
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    exact Nat.one_lt_ofNat
  have hconn := (Set.Countable.isConnected_compl_of_one_lt_rank hrank
    (Set.countable_singleton (1 : ℂ))).isPreconnected
  exact hana.analyticOrderAt_ne_top_of_isPreconnected hconn h2ne1 hβne1 h2_ord

private theorem meromorphicOrderAt_eq_analyticOrderNatAt_dedekindZetaC
    (K : Type) [Field K] [NumberField K] {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    meromorphicOrderAt (dedekindZetaCont K) (β : ℂ) =
        ((analyticOrderNatAt (dedekindZetaC K) (β : ℂ) : ℕ) : ℤ) ∧
      meromorphicOrderAt (dedekindZetaMulSubOne K) (β : ℂ) =
        ((analyticOrderNatAt (dedekindZetaC K) (β : ℂ) : ℕ) : ℤ) := by
  have hβ_re : 0 < (β : ℂ).re := by simpa using hβ0
  have hβne1 : (β : ℂ) ≠ 1 := fun h ↦ hβ1.ne (Complex.ofReal_injective (by simpa using h))
  have hopen : IsOpen {z : ℂ | 0 < z.re ∧ z ≠ 1} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne
  have hev_cont : dedekindZetaCont K =ᶠ[𝓝 (β : ℂ)] dedekindZetaC K := by
    filter_upwards [hopen.mem_nhds ⟨hβ_re, hβne1⟩] with z hz
    exact dedekindZetaCont_eq_dedekindZetaC_of_re_pos K hz.1 hz.2
  have hanaC : AnalyticAt ℂ (dedekindZetaC K) (β : ℂ) :=
    analyticOnNhd_dedekindZetaC_compl_one_local K (β : ℂ) hβne1
  have hcont_ord : meromorphicOrderAt (dedekindZetaCont K) (β : ℂ) =
      ((analyticOrderNatAt (dedekindZetaC K) (β : ℂ) : ℕ) : ℤ) := by
    rw [meromorphicOrderAt_congr (hev_cont.filter_mono nhdsWithin_le_nhds),
      hanaC.meromorphicOrderAt_eq,
      ← Nat.cast_analyticOrderNatAt (analyticOrderAt_dedekindZetaC_ne_top K hβ1)]
    rfl
  have hev_mul : dedekindZetaMulSubOne K =ᶠ[𝓝 (β : ℂ)]
      ((fun z : ℂ ↦ z - 1) * dedekindZetaCont K) := by
    filter_upwards [hopen.mem_nhds ⟨hβ_re, hβne1⟩] with z hz
    exact dedekindZetaMulSubOne_eq_mul (fun h0 ↦ by simp [h0] at hz) hz.2
  have hmul_ord : meromorphicOrderAt (dedekindZetaMulSubOne K) (β : ℂ) =
      meromorphicOrderAt (dedekindZetaCont K) (β : ℂ) := by
    have hlin : AnalyticAt ℂ (fun z : ℂ ↦ z - 1) (β : ℂ) := analyticAt_id.sub analyticAt_const
    rw [meromorphicOrderAt_congr (hev_mul.filter_mono nhdsWithin_le_nhds),
      meromorphicOrderAt_mul_of_ne_zero hlin (sub_ne_zero.mpr hβne1)]
  exact ⟨hcont_ord, hmul_ord.trans hcont_ord⟩

private theorem meromorphicOrderAt_mulSubOne_eq_cont_and_zero_iff
    (K : Type u) [Field K] [NumberField K] {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    meromorphicOrderAt (dedekindZetaMulSubOne K) (β : ℂ) =
        meromorphicOrderAt (dedekindZetaCont K) (β : ℂ) ∧
      0 ≤ meromorphicOrderAt (dedekindZetaMulSubOne K) (β : ℂ) ∧
      (dedekindZetaCont K (β : ℂ) = 0 ↔
        (1 : WithTop ℤ) ≤ meromorphicOrderAt (dedekindZetaMulSubOne K) (β : ℂ)) := by
  let φ : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let K₀ : IntermediateField ℚ ℂ := φ.fieldRange
  let e : K ≃ₐ[ℚ] K₀ := φ.equivFieldRange
  have : Module.Finite ℚ K₀ := Module.Finite.equiv e.toLinearEquiv
  have : NumberField K₀ := ⟨⟩
  have hβ_re : 0 < (β : ℂ).re := by simpa using hβ0
  have hβne1 : (β : ℂ) ≠ 1 := fun h ↦ hβ1.ne (Complex.ofReal_injective (by simpa using h))
  have hopen : IsOpen {z : ℂ | 0 < z.re ∧ z ≠ 1} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne
  have hev_mul : dedekindZetaMulSubOne K =ᶠ[𝓝 (β : ℂ)] dedekindZetaMulSubOne K₀ := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hβ_re] with z hz
    exact NumberField.BrauerSiegel.dedekindZetaMulSubOne_eq_of_algEquiv e hz
  have hev_cont : dedekindZetaCont K =ᶠ[𝓝 (β : ℂ)] dedekindZetaCont K₀ := by
    filter_upwards [hopen.mem_nhds ⟨hβ_re, hβne1⟩] with z hz
    exact NumberField.BrauerSiegel.dedekindZetaCont_eq_of_algEquiv e hz.1 hz.2
  have hmul_eq := meromorphicOrderAt_congr (hev_mul.filter_mono nhdsWithin_le_nhds)
  have hcont_eq := meromorphicOrderAt_congr (hev_cont.filter_mono nhdsWithin_le_nhds)
  obtain ⟨hc0, hm0⟩ := meromorphicOrderAt_eq_analyticOrderNatAt_dedekindZetaC K₀ hβ0 hβ1
  have hanaC : AnalyticAt ℂ (dedekindZetaC K₀) (β : ℂ) :=
    analyticOnNhd_dedekindZetaC_compl_one_local K₀ (β : ℂ) hβne1
  have hne_top := analyticOrderAt_dedekindZetaC_ne_top K₀ hβ1
  have hval_eq : dedekindZetaCont K (β : ℂ) = dedekindZetaC K₀ (β : ℂ) :=
    (NumberField.BrauerSiegel.dedekindZetaCont_eq_of_algEquiv e hβ_re hβne1).trans
      (dedekindZetaCont_eq_dedekindZetaC_of_re_pos K₀ hβ_re hβne1)
  refine ⟨hmul_eq.trans (hm0.trans (hc0.symm.trans hcont_eq.symm)), ?_, ?_⟩
  · rw [hmul_eq, hm0]
    exact WithTop.coe_le_coe.mpr (Int.natCast_nonneg _)
  · rw [hval_eq, hmul_eq, hm0]
    have hzero_iff : dedekindZetaC K₀ (β : ℂ) = 0 ↔
        analyticOrderNatAt (dedekindZetaC K₀) (β : ℂ) ≠ 0 := by
      rw [← not_iff_not, not_not, analyticOrderNatAt, ENat.toNat_eq_zero,
        or_iff_left hne_top, hanaC.analyticOrderAt_eq_zero]
    rw [hzero_iff]
    change _ ↔ ((1 : ℤ) : WithTop ℤ) ≤
      ((analyticOrderNatAt (dedekindZetaC K₀) (β : ℂ) : ℤ) : WithTop ℤ)
    rw [WithTop.coe_le_coe]
    omega

private theorem simple_zero_dedekindZetaC_of_meromorphicOrderAt_eq_one
    (L₀ : Type) [Field L₀] [NumberField L₀] {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hord : meromorphicOrderAt (dedekindZetaMulSubOne L₀) (β : ℂ) = 1) :
    dedekindZetaC L₀ (β : ℂ) = 0 ∧ deriv (dedekindZetaC L₀) (β : ℂ) ≠ 0 := by
  have hβne1 : (β : ℂ) ≠ 1 := fun h ↦ hβ1.ne (Complex.ofReal_injective (by simpa using h))
  have hana : AnalyticAt ℂ (dedekindZetaC L₀) (β : ℂ) :=
    analyticOnNhd_dedekindZetaC_compl_one_local L₀ (β : ℂ) hβne1
  have hm := (meromorphicOrderAt_eq_analyticOrderNatAt_dedekindZetaC L₀ hβ0 hβ1).2
  rw [hord] at hm
  have hnat1 : analyticOrderNatAt (dedekindZetaC L₀) (β : ℂ) = 1 := by
    have hinj := WithTop.coe_injective hm
    omega
  have ha1 : analyticOrderAt (dedekindZetaC L₀) (β : ℂ) = 1 := by
    rw [← Nat.cast_analyticOrderNatAt (analyticOrderAt_dedekindZetaC_ne_top L₀ hβ1),
      hnat1, Nat.cast_one]
  have hz0 : dedekindZetaC L₀ (β : ℂ) = 0 :=
    apply_eq_zero_of_analyticOrderAt_ne_zero (ha1.symm ▸ one_ne_zero)
  have hd_add : analyticOrderAt (deriv (dedekindZetaC L₀)) (β : ℂ) + 1 = 1 := by
    simpa [hz0, sub_zero, ha1] using hana.analyticOrderAt_deriv_add_one
  have hd0 : analyticOrderAt (deriv (dedekindZetaC L₀)) (β : ℂ) = 0 := by
    simpa using hd_add
  exact ⟨hz0, hana.deriv.analyticOrderAt_eq_zero.mp hd0⟩

/-! ### Part 4: Aramata–Brauer Multiplicity Monotonicity Along Subfields -/

/-- **Aramata–Brauer Theorem (pole-cleared Dedekind zeta form)** for `K ≤ L` and `β ∈ (0, 1)`. -/
theorem starkQuad_aramataBrauer_order_le {L : Type u} [Field L] [NumberField L] [IsGalois ℚ L]
    (K : IntermediateField ℚ L) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    meromorphicOrderAt (dedekindZetaMulSubOne K) (β : ℂ) ≤
      meromorphicOrderAt (dedekindZetaMulSubOne L) (β : ℂ) := by
  let φ : L →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let L₀ : IntermediateField ℚ ℂ := φ.fieldRange
  let e : L ≃ₐ[ℚ] L₀ := φ.equivFieldRange
  have : Module.Finite ℚ L₀ := Module.Finite.equiv e.toLinearEquiv
  have : NumberField L₀ := ⟨⟩
  have : IsGalois ℚ L₀ := IsGalois.of_algEquiv e
  let K₀ : IntermediateField ℚ L₀ := K.map e.toAlgHom
  let eK : K ≃ₐ[ℚ] K₀ := K.equivMap e.toAlgHom
  have hβ_re : 0 < (β : ℂ).re := by simpa using hβ0
  have hevL : dedekindZetaMulSubOne L =ᶠ[𝓝 (β : ℂ)] dedekindZetaMulSubOne L₀ := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hβ_re] with z hz
    exact NumberField.BrauerSiegel.dedekindZetaMulSubOne_eq_of_algEquiv e hz
  have hevK : dedekindZetaMulSubOne K =ᶠ[𝓝 (β : ℂ)] dedekindZetaMulSubOne K₀ := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hβ_re] with z hz
    exact NumberField.BrauerSiegel.dedekindZetaMulSubOne_eq_of_algEquiv eK hz
  rw [meromorphicOrderAt_congr (hevK.filter_mono nhdsWithin_le_nhds),
    meromorphicOrderAt_congr (hevL.filter_mono nhdsWithin_le_nhds),
    (meromorphicOrderAt_eq_analyticOrderNatAt_dedekindZetaC K₀ hβ0 hβ1).2,
    (meromorphicOrderAt_eq_analyticOrderNatAt_dedekindZetaC L₀ hβ0 hβ1).2]
  have hab := TauCeti.LFunctions.aramataBrauer_analyticOrderNatAt_le ℚ L₀
    (fun M _ _ ↦ analyticOnNhd_dedekindZetaC_compl_one_local M)
    (fun M _ _ _ hs ↦ dedekindZetaC_eq_dedekindZeta_local M hs)
    (fun hχ ↦ differentiable_heckeLFunctionC_local hχ)
    (fun χ _ hs ↦ heckeLFunctionC_eq_LSeries_local χ hs)
    hβ0 hβ1 K₀
  exact WithTop.coe_le_coe.mpr (Int.ofNat_le.mpr hab)

/-- **Aramata–Brauer Theorem (continued Dedekind zeta form)**:
`meromorphicOrderAt (dedekindZetaCont K) β ≤ meromorphicOrderAt (dedekindZetaCont L) β` for
`β ∈ (0, 1)`. -/
theorem starkQuad_aramataBrauer_cont_order_le {L : Type u} [Field L] [NumberField L]
    [IsGalois ℚ L] (K : IntermediateField ℚ L) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    meromorphicOrderAt (dedekindZetaCont K) (β : ℂ) ≤
      meromorphicOrderAt (dedekindZetaCont L) (β : ℂ) := by
  rw [← (meromorphicOrderAt_mulSubOne_eq_cont_and_zero_iff K hβ0 hβ1).1,
    ← (meromorphicOrderAt_mulSubOne_eq_cont_and_zero_iff L hβ0 hβ1).1]
  exact starkQuad_aramataBrauer_order_le K hβ0 hβ1

/-- **Aramata–Brauer zero inheritance**: `dedekindZetaCont K β = 0 → dedekindZetaCont L β = 0` for
`K : IntermediateField ℚ L` and `β ∈ (0, 1)`. -/
theorem starkQuad_aramataBrauer_zero_imp {L : Type u} [Field L] [NumberField L] [IsGalois ℚ L]
    (K : IntermediateField ℚ L) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hζK : dedekindZetaCont K (β : ℂ) = 0) : dedekindZetaCont L (β : ℂ) = 0 := by
  have h1 := (meromorphicOrderAt_mulSubOne_eq_cont_and_zero_iff K hβ0 hβ1).2.2.mp hζK
  exact (meromorphicOrderAt_mulSubOne_eq_cont_and_zero_iff L hβ0 hβ1).2.2.mpr
    (h1.trans (starkQuad_aramataBrauer_order_le K hβ0 hβ1))

/-- **Aramata–Brauer zero and order inheritance along `ℚ`-algebra embeddings `K → L`**. -/
theorem starkQuad_aramataBrauer_algebra_zero_imp (K : Type v) (L : Type u)
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois ℚ L]
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    meromorphicOrderAt (dedekindZetaMulSubOne K) (β : ℂ) ≤
        meromorphicOrderAt (dedekindZetaMulSubOne L) (β : ℂ) ∧
      (dedekindZetaCont K (β : ℂ) = 0 → dedekindZetaCont L (β : ℂ) = 0) := by
  let ι : K →ₐ[ℚ] L :=
    { (algebraMap K L) with
      commutes' := fun q ↦ (IsScalarTower.algebraMap_apply ℚ K L q).symm }
  let K' : IntermediateField ℚ L := ι.fieldRange
  let e : K ≃ₐ[ℚ] K' := ι.equivFieldRange
  have hβ_re : 0 < (β : ℂ).re := by simpa using hβ0
  have hβne1 : (β : ℂ) ≠ 1 := fun h ↦ hβ1.ne (Complex.ofReal_injective (by simpa using h))
  have hev : dedekindZetaMulSubOne K =ᶠ[𝓝 (β : ℂ)] dedekindZetaMulSubOne K' := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hβ_re] with z hz
    exact NumberField.BrauerSiegel.dedekindZetaMulSubOne_eq_of_algEquiv e hz
  have hord_eq := meromorphicOrderAt_congr (hev.filter_mono nhdsWithin_le_nhds)
  refine ⟨hord_eq.le.trans (starkQuad_aramataBrauer_order_le K' hβ0 hβ1), fun hζK ↦ ?_⟩
  apply starkQuad_aramataBrauer_zero_imp K' hβ0 hβ1
  rwa [← NumberField.BrauerSiegel.dedekindZetaCont_eq_of_algEquiv e hβ_re hβne1]

/-! ### Part 5: Stark–Heilbronn Quadratic Subfield Descent & Uniqueness -/

private theorem finrank_eq_two_of_le_two_of_zeta_zero {L : Type u} [Field L] [NumberField L]
    (E : IntermediateField ℚ L) (hle2 : Module.finrank ℚ E ≤ 2)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hzE : dedekindZetaCont E (β : ℂ) = 0) :
    Module.finrank ℚ E = 2 := by
  have hpos : 0 < Module.finrank ℚ E := Module.finrank_pos
  by_contra hne2
  have h1 : Module.finrank ℚ E = 1 := by omega
  have hinj : Function.Injective (algebraMap ℚ E) := (algebraMap ℚ E).injective
  have hbij : Function.Bijective (algebraMap ℚ E) := ⟨hinj, by
    change Function.Surjective (Algebra.linearMap ℚ E)
    rw [← LinearMap.range_eq_top]
    exact Submodule.eq_top_of_finrank_eq
      ((LinearMap.finrank_range_of_inj hinj).trans (by rw [Module.finrank_self, h1]))⟩
  let e : ℚ ≃ₐ[ℚ] E := AlgEquiv.ofBijective (Algebra.ofId ℚ E) hbij
  have hβ_re : 0 < (β : ℂ).re := by simpa using hβ0
  have hβne1 : (β : ℂ) ≠ 1 := fun h ↦ hβ1.ne (Complex.ofReal_injective (by simpa using h))
  have hrat0 : dedekindZetaCont ℚ (β : ℂ) = 0 := by
    rw [NumberField.BrauerSiegel.dedekindZetaCont_eq_of_algEquiv e hβ_re hβne1]
    exact hzE
  exact NumberField.BrauerSiegel.dedekindZetaCont_rat_ne_zero_of_Ioo hβ0 hβ1 hrat0

/-- **Stark–Heilbronn quadratic subfield descent across `(0, 1)`**: any simple real zero
`β ∈ (0, 1)` of `dedekindZetaMulSubOne L` in Galois `L / ℚ` descends to a quadratic `F ≤ L`
satisfying `∀ K, dedekindZetaCont K β = 0 ↔ F ≤ K` and `|d_F| ^ ([L : ℚ] / 2) ∣ |d_L|`. -/
theorem starkQuad_exists_subfield_of_simple_zero_Ioo
    (L : Type u) [Field L] [NumberField L] [IsGalois ℚ L] {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hord : meromorphicOrderAt (dedekindZetaMulSubOne L) (β : ℂ) = 1) :
    ∃ F : IntermediateField ℚ L, Module.finrank ℚ F = 2 ∧ dedekindZetaCont F (β : ℂ) = 0 ∧
      Even (Module.finrank ℚ L) ∧
      ((NumberField.discr F).natAbs) ^ (Module.finrank ℚ L / 2) ∣ (NumberField.discr L).natAbs ∧
      Real.log ((NumberField.discr F).natAbs : ℝ) ≤
        (2 / (Module.finrank ℚ L : ℝ)) * Real.log ((NumberField.discr L).natAbs : ℝ) ∧
      (∀ K : IntermediateField ℚ L, dedekindZetaCont K (β : ℂ) = 0 ↔ F ≤ K) := by
  let φ : L →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let L₀ : IntermediateField ℚ ℂ := φ.fieldRange
  let e : L ≃ₐ[ℚ] L₀ := φ.equivFieldRange
  have : Module.Finite ℚ L₀ := Module.Finite.equiv e.toLinearEquiv
  have : NumberField L₀ := ⟨⟩
  have : IsGalois ℚ L₀ := IsGalois.of_algEquiv e
  have hβ_re : 0 < (β : ℂ).re := by simpa using hβ0
  have hβne1 : (β : ℂ) ≠ 1 := fun h ↦ hβ1.ne (Complex.ofReal_injective (by simpa using h))
  have hevL : dedekindZetaMulSubOne L =ᶠ[𝓝 (β : ℂ)] dedekindZetaMulSubOne L₀ := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hβ_re] with z hz
    exact NumberField.BrauerSiegel.dedekindZetaMulSubOne_eq_of_algEquiv e hz
  have hord₀ : meromorphicOrderAt (dedekindZetaMulSubOne L₀) (β : ℂ) = 1 := by
    rwa [← meromorphicOrderAt_congr (hevL.filter_mono nhdsWithin_le_nhds)]
  obtain ⟨hzL₀, hderivL₀⟩ :=
    simple_zero_dedekindZetaC_of_meromorphicOrderAt_eq_one L₀ hβ0 hβ1 hord₀
  obtain ⟨F₀, hdegF₀, hzF₀, hchar₀⟩ :=
    TauCeti.LFunctions.heilbronnStark_quadratic_subfield_descent ℚ L₀
      (fun M _ _ ↦ analyticOnNhd_dedekindZetaC_compl_one_local M)
      (fun M _ _ _ hs ↦ dedekindZetaC_eq_dedekindZeta_local M hs)
      (fun hχ ↦ differentiable_heckeLFunctionC_local hχ)
      (fun χ _ hs ↦ heckeLFunctionC_eq_LSeries_local χ hs)
      hβ0 hβ1 hzL₀ hderivL₀
  let F : IntermediateField ℚ L := F₀.map e.symm.toAlgHom
  let eF : F₀ ≃ₐ[ℚ] F := F₀.equivMap e.symm.toAlgHom
  have hcontF : dedekindZetaCont F (β : ℂ) = 0 := by
    rw [← NumberField.BrauerSiegel.dedekindZetaCont_eq_of_algEquiv eF hβ_re hβne1,
      dedekindZetaCont_eq_dedekindZetaC_of_re_pos F₀ hβ_re hβne1]
    exact hzF₀
  have hfinF : Module.finrank ℚ F = 2 :=
    finrank_eq_two_of_le_two_of_zeta_zero F
      (eF.symm.toLinearEquiv.finrank_eq.trans_le hdegF₀) hβ0 hβ1 hcontF
  have hiff : ∀ K : IntermediateField ℚ L, dedekindZetaCont K (β : ℂ) = 0 ↔ F ≤ K := by
    intro K
    let K₀ : IntermediateField ℚ L₀ := K.map e.toAlgHom
    let eK : K ≃ₐ[ℚ] K₀ := K.equivMap e.toAlgHom
    rw [(NumberField.BrauerSiegel.dedekindZetaCont_eq_of_algEquiv eK hβ_re hβne1).trans
      (dedekindZetaCont_eq_dedekindZetaC_of_re_pos K₀ hβ_re hβne1), hchar₀ K₀]
    refine ⟨fun hle x ⟨y, hyF₀, hy⟩ ↦ ?_, fun hle y hyF₀ ↦ ⟨e.symm y, hle ⟨y, hyF₀, rfl⟩,
      e.apply_symm_apply y⟩⟩
    rcases hle hyF₀ with ⟨z, hzK, hzy⟩
    have hxz : e.symm y = z := by simpa using congrArg e.symm hzy.symm
    rw [← hy]
    change e.symm y ∈ K
    rwa [hxz]
  exact ⟨F, hfinF, hcontF, (starkQuad_even_finrank_of_subfield F hfinF).2.1,
    (starkQuad_discr_pow_half_dvd F hfinF).1, starkQuad_log_discr_le F hfinF, hiff⟩

/-- **Quadratic subfield descent across `(1 - 1 / [L : ℚ], 1)`** with root discriminant bound. -/
theorem starkQuad_exists_subfield_of_simple_zero_degree
    (L : Type u) [Field L] [NumberField L] [IsGalois ℚ L] {β : ℝ}
    (hβ_lo : starkQuadDegreeThreshold L < β) (hβ_hi : β < 1)
    (hord : meromorphicOrderAt (dedekindZetaMulSubOne L) (β : ℂ) = 1) :
    ∃ F : IntermediateField ℚ L, Module.finrank ℚ F = 2 ∧ dedekindZetaCont F (β : ℂ) = 0 ∧
      Even (Module.finrank ℚ L) ∧
      ((NumberField.discr F).natAbs : ℝ) ≤
        ((NumberField.discr L).natAbs : ℝ) ^ (2 / (Module.finrank ℚ L : ℝ)) ∧
      Real.log ((NumberField.discr F).natAbs : ℝ) ≤
        (2 / (Module.finrank ℚ L : ℝ)) * Real.log ((NumberField.discr L).natAbs : ℝ) := by
  obtain ⟨F, hF2, hζF, heven, _, hlog, _⟩ := starkQuad_exists_subfield_of_simple_zero_Ioo L
    ((starkQuad_degreeThreshold_bounds L).1.trans_lt hβ_lo) hβ_hi hord
  exact ⟨F, hF2, hζF, heven, starkQuad_discr_rpow_le F hF2, hlog⟩

/-- **Uniqueness of the quadratic subfield at a simple real zero** `β ∈ (0, 1)`. -/
theorem starkQuad_unique_subfield_of_simple_zero
    {L : Type u} [Field L] [NumberField L] [IsGalois ℚ L] {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hord : meromorphicOrderAt (dedekindZetaMulSubOne L) (β : ℂ) = 1)
    {F₁ F₂ : IntermediateField ℚ L} (hF₁ : Module.finrank ℚ F₁ = 2) (hF₂ : Module.finrank ℚ F₂ = 2)
    (hζ₁ : dedekindZetaCont F₁ (β : ℂ) = 0) (hζ₂ : dedekindZetaCont F₂ (β : ℂ) = 0) : F₁ = F₂ := by
  obtain ⟨F, hF, _, _, _, _, hiff⟩ := starkQuad_exists_subfield_of_simple_zero_Ioo L hβ0 hβ1 hord
  exact (IntermediateField.eq_of_le_of_finrank_eq ((hiff F₁).mp hζ₁) (hF.trans hF₁.symm)).symm.trans
    (IntermediateField.eq_of_le_of_finrank_eq ((hiff F₂).mp hζ₂) (hF.trans hF₂.symm))

/-- **Quadratic subfield descent across `[1 - 1 / (4 * log |d_L|), 1)`**. -/
theorem starkQuad_exists_subfield_of_simple_zero_logRegion
    (L : Type u) [Field L] [NumberField L] [IsGalois ℚ L] {β : ℝ}
    (hβ_lo : starkQuadLogThreshold L ≤ β) (hβ_hi : β < 1)
    (hord : meromorphicOrderAt (dedekindZetaMulSubOne L) (β : ℂ) = 1) :
    ∃ F : IntermediateField ℚ L, Module.finrank ℚ F = 2 ∧ dedekindZetaCont F (β : ℂ) = 0 ∧
      Even (Module.finrank ℚ L) ∧
      ((NumberField.discr F).natAbs) ^ (Module.finrank ℚ L / 2) ∣ (NumberField.discr L).natAbs ∧
      ((NumberField.discr F).natAbs : ℝ) ≤
        ((NumberField.discr L).natAbs : ℝ) ^ (2 / (Module.finrank ℚ L : ℝ)) ∧
      Real.log ((NumberField.discr F).natAbs : ℝ) ≤
        (2 / (Module.finrank ℚ L : ℝ)) * Real.log ((NumberField.discr L).natAbs : ℝ) := by
  obtain ⟨_, _, hβ0⟩ := one_lt_finrank_and_pos_of_mem_logRegion hβ_lo hβ_hi
  obtain ⟨F, hF2, hζF, heven, hdvd, hlog, _⟩ :=
    starkQuad_exists_subfield_of_simple_zero_Ioo L hβ0 hβ_hi hord
  exact ⟨F, hF2, hζF, heven, hdvd, starkQuad_discr_rpow_le F hF2, hlog⟩

/-- Structured `StarkQuadSubfield` witness produced on `[starkQuadLogThreshold L, 1)`. -/
theorem starkQuad_structured_subfield_of_simple_zero_logRegion
    (L : Type u) [Field L] [NumberField L] [IsGalois ℚ L] {β : ℝ}
    (hβ_lo : starkQuadLogThreshold L ≤ β) (hβ_hi : β < 1)
    (hord : meromorphicOrderAt (dedekindZetaMulSubOne L) (β : ℂ) = 1) :
    ∃ F : StarkQuadSubfield L, dedekindZetaCont F.subfield (β : ℂ) = 0 ∧
      ((NumberField.discr F.subfield).natAbs) ^ (Module.finrank ℚ L / 2) ∣
        (NumberField.discr L).natAbs ∧
      Real.log ((NumberField.discr F.subfield).natAbs : ℝ) ≤
        (2 / (Module.finrank ℚ L : ℝ)) * Real.log ((NumberField.discr L).natAbs : ℝ) := by
  obtain ⟨E, hE2, hζE, _, hdvd, _, hlog⟩ :=
    starkQuad_exists_subfield_of_simple_zero_logRegion L hβ_lo hβ_hi hord
  exact ⟨⟨E, hE2⟩, hζE, hdvd, hlog⟩

/-! ### Part 6: Odd-Degree Obstruction & Stark's Lemma 8 for Non-Galois Subfields -/

/-- **Odd-degree subfield obstruction**: if `Odd [L : ℚ]`, `L` has no degree-`2` subfield. -/
theorem starkQuad_no_quadratic_subfield_of_odd_finrank
    {L : Type u} [Field L] [NumberField L] (hodd : Odd (Module.finrank ℚ L))
    (F : IntermediateField ℚ L) : Module.finrank ℚ F ≠ 2 :=
  fun hF2 ↦ (Nat.not_even_iff_odd.mpr hodd) (starkQuad_even_finrank_of_subfield F hF2).2.1

/-- **Quadratic-free Galois non-vanishing**: if Galois `L / ℚ` has no degree-`2` subfield, then
`dedekindZetaMulSubOne L` has no simple real zero in `(0, 1)`. -/
theorem starkQuad_no_simple_zero_of_no_quadratic_subfield
    {L : Type u} [Field L] [NumberField L] [IsGalois ℚ L]
    (hno : ∀ F : IntermediateField ℚ L, Module.finrank ℚ F ≠ 2)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    meromorphicOrderAt (dedekindZetaMulSubOne L) (β : ℂ) ≠ 1 := fun hord ↦
  let ⟨F, hF2, _⟩ := starkQuad_exists_subfield_of_simple_zero_Ioo L hβ0 hβ1 hord
  hno F hF2

/-- **Odd-degree Galois non-vanishing across `(0, 1)` and `(1 - 1 / [L : ℚ], 1)`**. -/
theorem starkQuad_no_simple_zero_of_odd_finrank
    {L : Type u} [Field L] [NumberField L] [IsGalois ℚ L]
    (hodd : Odd (Module.finrank ℚ L)) :
    (∀ β : ℝ, 0 < β → β < 1 → meromorphicOrderAt (dedekindZetaMulSubOne L) (β : ℂ) ≠ 1) ∧
      (∀ β : ℝ, starkQuadDegreeThreshold L < β → β < 1 →
        meromorphicOrderAt (dedekindZetaMulSubOne L) (β : ℂ) ≠ 1) := by
  have h1 : ∀ β : ℝ, 0 < β → β < 1 →
      meromorphicOrderAt (dedekindZetaMulSubOne L) (β : ℂ) ≠ 1 :=
    fun _ hβ0 hβ1 ↦ starkQuad_no_simple_zero_of_no_quadratic_subfield
      (starkQuad_no_quadratic_subfield_of_odd_finrank hodd) hβ0 hβ1
  exact ⟨h1, fun β hlo hhi ↦ h1 β ((starkQuad_degreeThreshold_bounds L).1.trans_lt hlo) hhi⟩

/-- **Odd-degree Galois non-vanishing across `[starkQuadLogThreshold L, 1)`**. -/
theorem starkQuad_no_simple_zero_logRegion_of_odd_finrank
    {L : Type u} [Field L] [NumberField L] [IsGalois ℚ L] (hodd : Odd (Module.finrank ℚ L))
    {β : ℝ} (hβ_lo : starkQuadLogThreshold L ≤ β) (hβ_hi : β < 1) :
    meromorphicOrderAt (dedekindZetaMulSubOne L) (β : ℂ) ≠ 1 := by
  obtain ⟨_, _, hβ0⟩ := one_lt_finrank_and_pos_of_mem_logRegion hβ_lo hβ_hi
  exact (starkQuad_no_simple_zero_of_odd_finrank hodd).1 β hβ0 hβ_hi

/-- **Stark's Lemma 8 for non-Galois intermediate fields `K ≤ L`**. -/
theorem starkQuad_lemma8_intermediateField
    {L : Type u} [Field L] [NumberField L] [IsGalois ℚ L] (K : IntermediateField ℚ L) {β : ℝ}
    (hβ_lo : starkQuadLogThreshold L ≤ β) (hβ_hi : β < 1) (hζK : dedekindZetaCont K (β : ℂ) = 0)
    (hord_le : meromorphicOrderAt (dedekindZetaMulSubOne L) (β : ℂ) ≤ 1) :
    meromorphicOrderAt (dedekindZetaMulSubOne L) (β : ℂ) = 1 ∧
      ∃ F : IntermediateField ℚ L, Module.finrank ℚ F = 2 ∧ F ≤ K ∧
        dedekindZetaCont F (β : ℂ) = 0 ∧
        ((NumberField.discr F).natAbs) ^ (Module.finrank ℚ L / 2) ∣ (NumberField.discr L).natAbs ∧
        Real.log ((NumberField.discr F).natAbs : ℝ) ≤
          (2 / (Module.finrank ℚ L : ℝ)) * Real.log ((NumberField.discr L).natAbs : ℝ) := by
  obtain ⟨_, _, hβ0⟩ := one_lt_finrank_and_pos_of_mem_logRegion hβ_lo hβ_hi
  have h1_le_K := (meromorphicOrderAt_mulSubOne_eq_cont_and_zero_iff K hβ0 hβ_hi).2.2.mp hζK
  have hord1 : meromorphicOrderAt (dedekindZetaMulSubOne L) (β : ℂ) = 1 :=
    le_antisymm hord_le (h1_le_K.trans (starkQuad_aramataBrauer_order_le K hβ0 hβ_hi))
  obtain ⟨F, hF2, hζF, _, hdvd, hlog, hiff⟩ :=
    starkQuad_exists_subfield_of_simple_zero_Ioo L hβ0 hβ_hi hord1
  exact ⟨hord1, F, hF2, (hiff K).mp hζK, hζF, hdvd, hlog⟩

/-- **Stark's Lemma 8 for arbitrary `ℚ`-algebra subfields `K → L` inside a Galois container**. -/
theorem starkQuad_lemma8_galois_container
    (K : Type v) (L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois ℚ L] {β : ℝ} (hβ_lo : starkQuadLogThreshold L ≤ β) (hβ_hi : β < 1)
    (hζK : dedekindZetaCont K (β : ℂ) = 0)
    (hord_le : meromorphicOrderAt (dedekindZetaMulSubOne L) (β : ℂ) ≤ 1) :
    ∃ F : StarkQuadSubfield L, dedekindZetaCont F.subfield (β : ℂ) = 0 ∧
      ((NumberField.discr F.subfield).natAbs) ^ (Module.finrank ℚ L / 2) ≤
        (NumberField.discr L).natAbs ∧
      Real.log ((NumberField.discr F.subfield).natAbs : ℝ) ≤
        (2 / (Module.finrank ℚ L : ℝ)) * Real.log ((NumberField.discr L).natAbs : ℝ) := by
  let ι : K →ₐ[ℚ] L :=
    { (algebraMap K L) with commutes' := fun q ↦ (IsScalarTower.algebraMap_apply ℚ K L q).symm }
  let K' : IntermediateField ℚ L := ι.fieldRange
  let e : K ≃ₐ[ℚ] K' := ι.equivFieldRange
  obtain ⟨_, _, hβ0⟩ := one_lt_finrank_and_pos_of_mem_logRegion hβ_lo hβ_hi
  have hβ_re : 0 < (β : ℂ).re := by simpa using hβ0
  have hβne1 : (β : ℂ) ≠ 1 := fun h ↦ hβ_hi.ne (Complex.ofReal_injective (by simpa using h))
  have hζK' : dedekindZetaCont K' (β : ℂ) = 0 := by
    rwa [← NumberField.BrauerSiegel.dedekindZetaCont_eq_of_algEquiv e hβ_re hβne1]
  obtain ⟨_, F, hF2, _, hζF, hdvd, hlog⟩ :=
    starkQuad_lemma8_intermediateField K' hβ_lo hβ_hi hζK' hord_le
  exact ⟨⟨F, hF2⟩, hζF,
    Nat.le_of_dvd (Int.natAbs_pos.mpr (NumberField.discr_ne_zero L)) hdvd, hlog⟩

/-- **Normal-closure existence with quadratic descent** (`[N : ℚ] ≤ [K : ℚ]!`). -/
theorem starkQuad_lemma8_normalClosure (K : Type u) [Field K] [NumberField K] :
    ∃ (N : Type) (_ : Field N) (_ : NumberField N) (_ : Algebra K N) (_ : IsGalois ℚ N),
      Module.finrank ℚ N ≤ (Module.finrank ℚ K).factorial ∧
      (NumberField.discr N).natAbs ≤ (NumberField.discr K).natAbs ^ Module.finrank ℚ N ∧
      (∀ β : ℝ, starkQuadLogThreshold N ≤ β → β < 1 → dedekindZetaCont K (β : ℂ) = 0 →
        meromorphicOrderAt (dedekindZetaMulSubOne N) (β : ℂ) ≤ 1 →
        ∃ F : StarkQuadSubfield N, dedekindZetaCont F.subfield (β : ℂ) = 0 ∧
          ((NumberField.discr F.subfield).natAbs) ^ (Module.finrank ℚ N / 2) ≤
            (NumberField.discr N).natAbs) := by
  obtain ⟨N, iF, iNF, iAlg, iGal, hdeg, hdiscr⟩ :=
    TauCeti.LFunctions.exists_normalClosure_discr_le K
  refine ⟨N, iF, iNF, iAlg, iGal, hdeg, hdiscr, fun β hβ_lo hβ_hi hζK hord_le ↦ ?_⟩
  obtain ⟨F, hζF, hpow_le, _⟩ := starkQuad_lemma8_galois_container K N hβ_lo hβ_hi hζK hord_le
  exact ⟨F, hζF, hpow_le⟩

/-! ### Part 7: Concrete Witnesses, Group-Parity Dichotomy, & Biquadratic Sharpness -/

/-- **Concrete odd-degree witness over `ℚ`**. -/
theorem starkQuad_rat_witness :
    Odd (Module.finrank ℚ ℚ) ∧ IsEmpty (StarkQuadSubfield ℚ) ∧
      (∀ β : ℝ, 0 < β → β < 1 → dedekindZetaCont ℚ (β : ℂ) ≠ 0) ∧
      (∀ β : ℝ, 0 < β → β < 1 → meromorphicOrderAt (dedekindZetaMulSubOne ℚ) (β : ℂ) ≠ 1) := by
  have hodd : Odd (Module.finrank ℚ ℚ) := Module.finrank_self ℚ ▸ odd_one
  exact ⟨hodd, ⟨fun F ↦ starkQuad_no_quadratic_subfield_of_odd_finrank hodd
      F.subfield F.finrank_eq_two⟩,
    fun _ h0 h1 ↦ NumberField.BrauerSiegel.dedekindZetaCont_rat_ne_zero_of_Ioo h0 h1,
    (starkQuad_no_simple_zero_of_odd_finrank hodd).1⟩

/-- Concrete quadratic subfield producer over `QuadraticAlgebra ℚ ((-(1 : ℕ) : ℤ) : ℚ) 0`. -/
noncomputable def starkQuadGaussianRatSubfield :
    StarkQuadSubfield (QuadraticAlgebra ℚ ((-(1 : ℕ) : ℤ) : ℚ) 0) :=
  ⟨⊤, (IntermediateField.topEquiv.toLinearEquiv.finrank_eq).trans
    (QuadraticAlgebra.finrank_eq_two _ _)⟩

private theorem isGalois_of_finrank_eq_two {L : Type u} [Field L] [Algebra ℚ L]
    (h2 : Module.finrank ℚ L = 2) : IsGalois ℚ L := by
  have : FiniteDimensional ℚ L := FiniteDimensional.of_finrank_pos (by omega)
  have : Algebra.IsQuadraticExtension ℚ L := { finrank_eq_two' := h2 }
  infer_instance

/-- **Concrete Gaussian-rational witness**: `L = QuadraticAlgebra ℚ ((-(1 : ℕ) : ℤ) : ℚ) 0` is
Galois of discriminant `-4` with unique `StarkQuadSubfield` equal to `⊤`. -/
theorem starkQuad_gaussianRat_unique_subfield :
    let L := QuadraticAlgebra ℚ ((-(1 : ℕ) : ℤ) : ℚ) 0
    IsGalois ℚ L ∧ NumberField.discr L = -4 ∧
      (∀ F : StarkQuadSubfield L, F = starkQuadGaussianRatSubfield) ∧
      starkQuadDegreeThreshold L = 1 / 2 ∧
      starkQuadDegreeThreshold L < starkQuadLogThreshold L ∧
      starkQuadLogThreshold L < 1 := by
  intro L
  have hfin2 : Module.finrank ℚ L = 2 := QuadraticAlgebra.finrank_eq_two _ _
  have hdiscr : NumberField.discr L = -4 := by
    have h := QuadraticAlgebra.discr_eq_four_mul_of_mod_four_ne_one
      (d := (-(1 : ℕ) : ℤ)) isUnit_one.neg.squarefree (by decide)
    norm_num at h ⊢
    exact h
  have huniq : ∀ F : StarkQuadSubfield L, F = starkQuadGaussianRatSubfield := fun F ↦
    StarkQuadSubfield.ext (IntermediateField.eq_of_le_of_finrank_eq le_top
      (F.finrank_eq_two.trans starkQuadGaussianRatSubfield.finrank_eq_two.symm))
  have hdeg_half : starkQuadDegreeThreshold L = 1 / 2 := by
    norm_num [starkQuadDegreeThreshold, hfin2]
  obtain ⟨_, hlt, _, hlt1⟩ := starkQuad_degreeThreshold_lt_logThreshold (L := L) (by omega)
  exact ⟨isGalois_of_finrank_eq_two hfin2, hdiscr, huniq, hdeg_half, hlt, hlt1⟩

/-- Concrete Eisenstein-rational subfield producer over `CyclotomicField 3 ℚ`. -/
noncomputable def starkQuadCyclotomicThreeSubfield : StarkQuadSubfield (CyclotomicField 3 ℚ) :=
  ⟨⊤, by
    have : IsCyclotomicExtension {3} ℚ (CyclotomicField 3 ℚ) :=
      CyclotomicField.isCyclotomicExtension 3 ℚ
    rw [IntermediateField.topEquiv.toLinearEquiv.finrank_eq,
      IsCyclotomicExtension.finrank (CyclotomicField 3 ℚ)
        (Polynomial.cyclotomic.irreducible_rat (by decide : 0 < 3))]
    decide⟩

/-- **Concrete Eisenstein-rational witness** over `CyclotomicField 3 ℚ` (`ℚ(ζ₃)`). -/
theorem starkQuad_cyclotomicThree_unique_subfield :
    IsGalois ℚ (CyclotomicField 3 ℚ) ∧
      (∀ F : StarkQuadSubfield (CyclotomicField 3 ℚ), F = starkQuadCyclotomicThreeSubfield) ∧
      starkQuadDegreeThreshold (CyclotomicField 3 ℚ) = 1 / 2 ∧
      starkQuadDegreeThreshold (CyclotomicField 3 ℚ) <
        starkQuadLogThreshold (CyclotomicField 3 ℚ) ∧
      starkQuadLogThreshold (CyclotomicField 3 ℚ) < 1 := by
  have h2 : Module.finrank ℚ (CyclotomicField 3 ℚ) = 2 :=
    IntermediateField.topEquiv.toLinearEquiv.finrank_eq.symm.trans
      starkQuadCyclotomicThreeSubfield.finrank_eq_two
  obtain ⟨_, hlt, _, h1⟩ :=
    starkQuad_degreeThreshold_lt_logThreshold (L := CyclotomicField 3 ℚ) (by omega)
  refine ⟨isGalois_of_finrank_eq_two h2, fun F ↦ StarkQuadSubfield.ext
    (IntermediateField.eq_of_le_of_finrank_eq le_top (F.finrank_eq_two.trans ?_)), ?_, hlt, h1⟩
  · exact starkQuadCyclotomicThreeSubfield.finrank_eq_two.symm
  · norm_num [starkQuadDegreeThreshold, h2]

/-- **Odd-order group obstruction**: no group `G` with `Odd (Nat.card G)` possesses an index-`2`
subgroup. -/
theorem starkQuad_no_index_two_subgroup_of_odd_card {G : Type u} [Group G]
    (hodd : Odd (Nat.card G)) (H : Subgroup G) : H.index ≠ 2 := fun hidx ↦
  (Nat.not_even_iff_odd.mpr hodd) <| even_iff_two_dvd.mpr
    ⟨Nat.card H, (hidx ▸ Subgroup.index_mul_card H).symm⟩

/-- **Cyclic order-`4` uniqueness**: `Multiplicative (ZMod 4)` has a unique index-`2` subgroup. -/
theorem starkQuad_zmod_four_unique_index_two :
    ∃! H : Subgroup (Multiplicative (ZMod 4)), H.index = 2 := by
  let π : Multiplicative (ZMod 4) →* Multiplicative (ZMod 2) :=
    { toFun := fun x ↦ Multiplicative.ofAdd (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)
        (Multiplicative.toAdd x))
      map_one' := rfl
      map_mul' := fun x y ↦ Multiplicative.toAdd.injective
        (map_add (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2))
          (Multiplicative.toAdd x) (Multiplicative.toAdd y)) }
  have hsurj : Function.Surjective π := fun y ↦
    ⟨Multiplicative.ofAdd (Multiplicative.toAdd y).val, Multiplicative.toAdd.injective <| by
      change ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) ((Multiplicative.toAdd y).val : ZMod 4) =
        Multiplicative.toAdd y
      rw [map_natCast, ZMod.natCast_zmod_val]⟩
  have hidx₀ : π.ker.index = 2 := by
    rw [Subgroup.index, Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective π hsurj).toEquiv,
      Nat.card_eq_fintype_card]
    decide
  have hcardG : Nat.card (Multiplicative (ZMod 4)) = 4 := by
    rw [Nat.card_eq_fintype_card]
    decide
  refine ⟨π.ker, hidx₀, fun H hidx ↦ ?_⟩
  have hsq_in_H : ∀ x : Multiplicative (ZMod 4), x ^ 2 ∈ H := fun x ↦ by
    have hq2 : ((x ^ 2 : Multiplicative (ZMod 4)) : Multiplicative (ZMod 4) ⧸ H) = 1 := by
      rw [QuotientGroup.mk_pow, ← hidx]
      exact pow_card_eq_one'
    exact (QuotientGroup.eq_one_iff (x ^ 2)).mp hq2
  have hcases : ∀ a : ZMod 4,
      ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) a = 0 → a = 0 ∨ a = 2 := by decide
  have hle : π.ker ≤ H := by
    intro x hx
    rcases hcases (Multiplicative.toAdd x) (Multiplicative.ofAdd.injective hx) with h0 | h2
    · exact (Multiplicative.toAdd.injective h0).symm ▸ H.one_mem
    · have hx2 : x = Multiplicative.ofAdd (1 : ZMod 4) ^ 2 :=
        Multiplicative.toAdd.injective (h2.trans (by decide))
      exact hx2.symm ▸ hsq_in_H (Multiplicative.ofAdd 1)
  have hmul₀ := Subgroup.index_mul_card π.ker
  have hmulH := Subgroup.index_mul_card H
  rw [hidx₀, hcardG] at hmul₀
  rw [hidx, hcardG] at hmulH
  exact (Subgroup.eq_of_le_of_card_ge hle (by omega)).symm

/-- **Klein four-group multi-subgroup witness**: `Multiplicative (ZMod 2 × ZMod 2)` possesses
three pairwise distinct subgroups of index `2`. -/
theorem starkQuad_klein_four_three_index_two :
    ∃ H₁ H₂ H₃ : Subgroup (Multiplicative (ZMod 2 × ZMod 2)),
      H₁.index = 2 ∧ H₂.index = 2 ∧ H₃.index = 2 ∧ H₁ ≠ H₂ ∧ H₁ ≠ H₃ ∧ H₂ ≠ H₃ := by
  let φ₁ : Multiplicative (ZMod 2 × ZMod 2) →* Multiplicative (ZMod 2) :=
    { toFun := fun x ↦ Multiplicative.ofAdd (Multiplicative.toAdd x).1
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  let φ₂ : Multiplicative (ZMod 2 × ZMod 2) →* Multiplicative (ZMod 2) :=
    { toFun := fun x ↦ Multiplicative.ofAdd (Multiplicative.toAdd x).2
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  let φ₃ : Multiplicative (ZMod 2 × ZMod 2) →* Multiplicative (ZMod 2) :=
    { toFun := fun x ↦
        Multiplicative.ofAdd ((Multiplicative.toAdd x).1 + (Multiplicative.toAdd x).2)
      map_one' := Multiplicative.toAdd.injective (by decide)
      map_mul' := fun x y ↦ Multiplicative.toAdd.injective (by
        change (Multiplicative.toAdd x).1 + (Multiplicative.toAdd y).1 +
            ((Multiplicative.toAdd x).2 + (Multiplicative.toAdd y).2) =
          (Multiplicative.toAdd x).1 + (Multiplicative.toAdd x).2 +
            ((Multiplicative.toAdd y).1 + (Multiplicative.toAdd y).2)
        ring) }
  have hidx_of_surj :
      ∀ φ : Multiplicative (ZMod 2 × ZMod 2) →* Multiplicative (ZMod 2),
        Function.Surjective φ → φ.ker.index = 2 := fun φ hsurj ↦ by
    rw [Subgroup.index, Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hsurj).toEquiv,
      Nat.card_eq_fintype_card]
    decide
  have hs₁ : Function.Surjective φ₁ := fun y ↦
    ⟨Multiplicative.ofAdd (Multiplicative.toAdd y, 0), rfl⟩
  have hs₂ : Function.Surjective φ₂ := fun y ↦
    ⟨Multiplicative.ofAdd (0, Multiplicative.toAdd y), rfl⟩
  have hs₃ : Function.Surjective φ₃ := fun y ↦
    ⟨Multiplicative.ofAdd (Multiplicative.toAdd y, 0),
      Multiplicative.toAdd.injective (add_zero (Multiplicative.toAdd y))⟩
  have he₂_not2 : (Multiplicative.ofAdd (0, 1) : Multiplicative (ZMod 2 × ZMod 2)) ∉ φ₂.ker := by
    decide
  have he₂_not3 : (Multiplicative.ofAdd (0, 1) : Multiplicative (ZMod 2 × ZMod 2)) ∉ φ₃.ker := by
    decide
  have he₁_not3 : (Multiplicative.ofAdd (1, 0) : Multiplicative (ZMod 2 × ZMod 2)) ∉ φ₃.ker := by
    decide
  exact ⟨φ₁.ker, φ₂.ker, φ₃.ker, hidx_of_surj φ₁ hs₁, hidx_of_surj φ₂ hs₂, hidx_of_surj φ₃ hs₃,
    fun h ↦ he₂_not2 (h ▸ (rfl : Multiplicative.ofAdd (0, 1) ∈ φ₁.ker)),
    fun h ↦ he₂_not3 (h ▸ (rfl : Multiplicative.ofAdd (0, 1) ∈ φ₁.ker)),
    fun h ↦ he₁_not3 (h ▸ (rfl : Multiplicative.ofAdd (1, 0) ∈ φ₂.ker))⟩

private theorem not_isSquare_mul_of_squarefree_ne {a b : ℤ}
    (ha : Squarefree a) (hb : Squarefree b) (hne : a ≠ b) : ¬ IsSquare ((a : ℚ) * (b : ℚ)) := by
  rw [← Int.cast_mul, Rat.isSquare_intCast_iff]
  intro hsq
  rcases Int.associated_iff.mp (ha.associated_of_isSquare_mul hb hsq) with rfl | rfl
  · exact hne rfl
  · obtain ⟨r, hr⟩ := hsq
    linarith [mul_self_pos.mpr hb.ne_zero, mul_self_nonneg r, show -b * b = -(b * b) by ring]

private theorem zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  have hlt := ZMod.val_lt x
  exact (show x.val = 0 ∨ x.val = 1 by omega).imp
    (ZMod.val_eq_zero x).mp (fun h ↦ by rw [← ZMod.natCast_zmod_val x, h, Nat.cast_one])

private theorem zmod2_neg_one_pow_add (x y : ZMod 2) :
    (-1 : ℂˣ) ^ (x + y).val = (-1 : ℂˣ) ^ x.val * (-1 : ℂˣ) ^ y.val := by
  have hv0 : (0 : ZMod 2).val = 0 := rfl
  have hv1 : (1 : ZMod 2).val = 1 := rfl
  have h11 : (1 + 1 : ZMod 2) = 0 := rfl
  rcases zmod2_eq_zero_or_one x with rfl | rfl
  · exact (zmod2_eq_zero_or_one y).elim (fun hy ↦ by simp [hy, hv0])
      (fun hy ↦ by simp [hy, hv0, hv1])
  · exact (zmod2_eq_zero_or_one y).elim (fun hy ↦ by simp [hy, hv0, hv1])
      (fun hy ↦ by simp [hy, hv0, hv1, h11])

private theorem dedekindZeta_fixedField_eq_mul_primitiveArtin
    {L : Type} [Field L] [NumberField L] [IsAbelianGalois ℚ L] {χ : Gal(L/ℚ) →* ℂˣ} (hχ : χ ≠ 1)
    (hE2 : Module.finrank ℚ (IntermediateField.fixedField χ.ker) = 2) {z : ℂ} (hz : 1 < z.re) :
    NumberField.dedekindZeta (IntermediateField.fixedField χ.ker) z =
      NumberField.dedekindZeta ℚ z * continuedLFunctionOfWeight
        (primitiveArtinCharacter ℚ L χ).character.toUnitaryIdealWeight z := by
  classical
  open scoped IsMulCommutative in
  let E := IntermediateField.fixedField χ.ker
  let _ : IsAbelianGalois ℚ E := IsAbelianGalois.tower_bot ℚ E L
  let ψ : Gal(E/ℚ) →* ℂˣ := descendToFixedFieldKer χ
  have hψ_ne : ψ ≠ 1 := fun h1 ↦ hχ <| MonoidHom.ext fun σ ↦ Units.ext <| by
    rw [← descendToFixedFieldKer_restrictNormalHom_apply χ σ]
    change (ψ (AlgEquiv.restrictNormalHom E σ) : ℂ) = (1 : ℂˣ)
    simp [h1]
  have hcard_chars : Fintype.card (Gal(E/ℚ) →* ℂˣ) = 2 := by
    let cg : CommGroup Gal(E/ℚ) :=
      { mul_comm := fun a b ↦ (algEquiv_commute_of_isAbelianGalois a b).eq }
    let _ : NeZero (Monoid.exponent Gal(E/ℚ)) := ⟨Monoid.exponent_ne_zero_of_finite⟩
    let _ : HasEnoughRootsOfUnity ℂ (Monoid.exponent Gal(E/ℚ)) :=
      ⟨⟨_, Complex.isPrimitiveRoot_exp _ NeZero.out⟩, rootsOfUnity.isCyclic ℂ _⟩
    rw [← Nat.card_eq_fintype_card,
      @CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity Gal(E/ℚ) ℂ cg inferInstance _ _,
      IsGalois.card_aut_eq_finrank ℚ E, hE2]
  have herase : (Finset.univ : Finset (Gal(E/ℚ) →* ℂˣ)).erase 1 = {ψ} := by
    have hcard_er : ((Finset.univ : Finset (Gal(E/ℚ) →* ℂˣ)).erase 1).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ 1), Finset.card_univ, hcard_chars]
    have hmem : ψ ∈ (Finset.univ : Finset (Gal(E/ℚ) →* ℂˣ)).erase 1 :=
      Finset.mem_erase.mpr ⟨hψ_ne, Finset.mem_univ _⟩
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hmem, fun φ hφ ↦ ?_⟩
    by_contra hne
    have hle := Finset.card_le_card (Finset.insert_subset hφ (Finset.singleton_subset_iff.mpr hmem))
    rw [Finset.card_pair hne, hcard_er] at hle
    omega
  have h1 := dedekindZeta_eq_dedekindZeta_mul_prod_continuedLFunctionOfWeight ℚ E hz
  rwa [herase, Finset.prod_singleton, primitiveArtinCharacter_descendToFixedFieldKer χ] at h1

/-- **Biquadratic three-subfield factorization**: for distinct squarefree `d₁, d₂ ≠ 1`, there is a
Galois biquadratic field `L / ℚ` of degree `4` with three distinct `StarkQuadSubfield L` witnesses
`E₁, E₂, E₃` satisfying `(dedekindZetaMulSubOne ℚ s) ^ 2 * dedekindZetaMulSubOne L s =
∏_{i=1}^3 dedekindZetaMulSubOne E_i s` on `{0 < s.re}`. -/
theorem starkQuad_biquadratic_three_subfields {d₁ d₂ : ℤ}
    (hsf₁ : Squarefree d₁) (hsf₂ : Squarefree d₂)
    (hd₁ : d₁ ≠ 1) (hd₂ : d₂ ≠ 1) (hne : d₁ ≠ d₂) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L),
      Module.finrank ℚ L = 4 ∧
      ∃ E₁ E₂ E₃ : StarkQuadSubfield L, E₁ ≠ E₂ ∧ E₁ ≠ E₃ ∧ E₂ ≠ E₃ ∧
        ∀ s : ℂ, 0 < s.re →
          (dedekindZetaMulSubOne ℚ s) ^ 2 * dedekindZetaMulSubOne L s =
            dedekindZetaMulSubOne E₁.subfield s *
              dedekindZetaMulSubOne E₂.subfield s * dedekindZetaMulSubOne E₃.subfield s := by
  classical
  obtain ⟨α₁, hα₁⟩ := IsAlgClosed.exists_pow_nat_eq (d₁ : ℂ) (by norm_num : 0 < 2)
  obtain ⟨α₂, hα₂⟩ := IsAlgClosed.exists_pow_nat_eq (d₂ : ℂ) (by norm_num : 0 < 2)
  let rad : Fin 2 → ℚ := ![(d₁ : ℚ), (d₂ : ℚ)]
  let root : Fin 2 → ℂ := ![α₁, α₂]
  have hroot : ∀ i : Fin 2, root i ^ 2 = algebraMap ℚ ℂ (rad i) :=
    Fin.forall_fin_two.mpr ⟨by simpa [root, rad] using hα₁, by simpa [root, rad] using hα₂⟩
  have hindep : ∀ S : Finset (Fin 2), S.Nonempty → ¬ IsSquare (∏ i ∈ S, rad i) := by
    intro S ⟨i₀, hi₀⟩
    by_cases h0 : (0 : Fin 2) ∈ S
    · by_cases h1 : (1 : Fin 2) ∈ S
      · have hS : S = {0, 1} := Finset.ext (Fin.forall_fin_two.mpr ⟨by simp [h0], by simp [h1]⟩)
        rw [hS, Finset.prod_pair (by decide)]
        simpa [rad] using not_isSquare_mul_of_squarefree_ne hsf₁ hsf₂ hne
      · have hS : S = {0} := Finset.ext (Fin.forall_fin_two.mpr ⟨by simp [h0], by simp [h1]⟩)
        rw [hS, Finset.prod_singleton]
        simpa [rad] using not_isSquare_mul_of_squarefree_ne hsf₁ squarefree_one hd₁
    · by_cases h1 : (1 : Fin 2) ∈ S
      · have hS : S = {1} := Finset.ext (Fin.forall_fin_two.mpr ⟨by simp [h0], by simp [h1]⟩)
        rw [hS, Finset.prod_singleton]
        simpa [rad] using not_isSquare_mul_of_squarefree_ne hsf₂ squarefree_one hd₂
      · fin_cases i₀
        · exact (h0 hi₀).elim
        · exact (h1 hi₀).elim
  let L : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (Set.range root)
  let _ : FiniteDimensional ℚ L := TauCeti.Multiquadratic.finiteDimensional_adjoin_range hroot
  let _ : NumberField L := { to_finiteDimensional := inferInstance }
  let _ : IsAbelianGalois ℚ L := TauCeti.Multiquadratic.isAbelianGalois hroot
  have hfinL : Module.finrank ℚ L = 4 := by
    simpa using TauCeti.Multiquadratic.finrank_adjoin_range hroot hindep
  let eGal : Gal(L/ℚ) ≃* Multiplicative (Fin 2 → ZMod 2) :=
    TauCeti.Multiquadratic.galoisGroupEquiv hroot hindep
  let σ₀ : Gal(L/ℚ) := eGal.symm (Multiplicative.ofAdd ![1, 0])
  let σ₁ : Gal(L/ℚ) := eGal.symm (Multiplicative.ofAdd ![0, 1])
  have hsign₀ : signPattern root σ₀ = ![1, 0] := by
    have h := eGal.apply_symm_apply (Multiplicative.ofAdd (![1, 0] : Fin 2 → ZMod 2))
    rw [galoisGroupEquiv_apply] at h
    exact Multiplicative.ofAdd.injective h
  have hsign₁ : signPattern root σ₁ = ![0, 1] := by
    have h := eGal.apply_symm_apply (Multiplicative.ofAdd (![0, 1] : Fin 2 → ZMod 2))
    rw [galoisGroupEquiv_apply] at h
    exact Multiplicative.ofAdd.injective h
  let charOfVec : (Fin 2 → ZMod 2) → (Gal(L/ℚ) →* ℂˣ) := fun v ↦
    { toFun := fun σ ↦ (-1 : ℂˣ) ^ (v 0 * signPattern root σ 0 + v 1 * signPattern root σ 1).val
      map_one' := by simp
      map_mul' := fun σ τ ↦ by
        simp only [signPattern_mul hroot, Pi.add_apply, mul_add]
        have hr : v 0 * signPattern root σ 0 + v 0 * signPattern root τ 0 +
            (v 1 * signPattern root σ 1 + v 1 * signPattern root τ 1) =
            (v 0 * signPattern root σ 0 + v 1 * signPattern root σ 1) +
            (v 0 * signPattern root τ 0 + v 1 * signPattern root τ 1) := by ring
        rw [hr, zmod2_neg_one_pow_add] }
  let χ₁ : Gal(L/ℚ) →* ℂˣ := charOfVec ![1, 0]
  let χ₂ : Gal(L/ℚ) →* ℂˣ := charOfVec ![0, 1]
  let χ₃ : Gal(L/ℚ) →* ℂˣ := charOfVec ![1, 1]
  have hχ₁_σ₀ : χ₁ σ₀ = -1 := by simp [χ₁, charOfVec, hsign₀, ZMod.val_one]
  have hχ₁_σ₁ : χ₁ σ₁ = 1 := by simp [χ₁, charOfVec, hsign₁]
  have hχ₂_σ₀ : χ₂ σ₀ = 1 := by simp [χ₂, charOfVec, hsign₀]
  have hχ₂_σ₁ : χ₂ σ₁ = -1 := by simp [χ₂, charOfVec, hsign₁, ZMod.val_one]
  have hχ₃_σ₀ : χ₃ σ₀ = -1 := by simp [χ₃, charOfVec, hsign₀, ZMod.val_one]
  have hχ₃_σ₁ : χ₃ σ₁ = -1 := by simp [χ₃, charOfVec, hsign₁, ZMod.val_one]
  have hneg1_ne1 : (-1 : ℂˣ) ≠ 1 := fun h ↦ by norm_num at h
  have hχ₁_ne1 : χ₁ ≠ 1 := fun h ↦ hneg1_ne1 (by simpa [h] using hχ₁_σ₀.symm)
  have hχ₂_ne1 : χ₂ ≠ 1 := fun h ↦ hneg1_ne1 (by simpa [h] using hχ₂_σ₁.symm)
  have hχ₃_ne1 : χ₃ ≠ 1 := fun h ↦ hneg1_ne1 (by simpa [h] using hχ₃_σ₀.symm)
  have hχ₁₂_ne : χ₁ ≠ χ₂ := fun h ↦ hneg1_ne1 (by rw [← hχ₁_σ₀, h, hχ₂_σ₀])
  have hχ₁₃_ne : χ₁ ≠ χ₃ := fun h ↦ hneg1_ne1 (by rw [← hχ₃_σ₁, ← h, hχ₁_σ₁])
  have hχ₂₃_ne : χ₂ ≠ χ₃ := fun h ↦ hneg1_ne1 (by rw [← hχ₃_σ₀, ← h, hχ₂_σ₀])
  have hcard_chars : Fintype.card (Gal(L/ℚ) →* ℂˣ) = 4 := by
    open scoped IsMulCommutative in
    let cg : CommGroup Gal(L/ℚ) :=
      { mul_comm := fun a b ↦ (algEquiv_commute_of_isAbelianGalois a b).eq }
    let _ : NeZero (Monoid.exponent Gal(L/ℚ)) := ⟨Monoid.exponent_ne_zero_of_finite⟩
    let _ : HasEnoughRootsOfUnity ℂ (Monoid.exponent Gal(L/ℚ)) :=
      ⟨⟨_, Complex.isPrimitiveRoot_exp _ NeZero.out⟩, rootsOfUnity.isCyclic ℂ _⟩
    rw [← Nat.card_eq_fintype_card,
      @CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity Gal(L/ℚ) ℂ cg inferInstance _ _,
      IsGalois.card_aut_eq_finrank ℚ L, hfinL]
  have herase : (Finset.univ : Finset (Gal(L/ℚ) →* ℂˣ)).erase 1 = {χ₁, χ₂, χ₃} := by
    symm
    refine Finset.eq_of_subset_of_card_le (fun χ hχ ↦ ?_) ?_
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hχ
      rcases hχ with rfl | rfl | rfl
      · exact Finset.mem_erase.mpr ⟨hχ₁_ne1, Finset.mem_univ _⟩
      · exact Finset.mem_erase.mpr ⟨hχ₂_ne1, Finset.mem_univ _⟩
      · exact Finset.mem_erase.mpr ⟨hχ₃_ne1, Finset.mem_univ _⟩
    · rw [Finset.card_erase_of_mem (Finset.mem_univ 1), Finset.card_univ, hcard_chars,
        Finset.card_insert_of_notMem (by simp [hχ₁₂_ne, hχ₁₃_ne]),
        Finset.card_insert_of_notMem (by simp [hχ₂₃_ne]), Finset.card_singleton]
  have hv0 : (0 : ZMod 2).val = 0 := rfl
  have hv1 : (1 : ZMod 2).val = 1 := rfl
  have hpm_char : ∀ (v : Fin 2 → ZMod 2) (σ : Gal(L/ℚ)),
      charOfVec v σ = 1 ∨ charOfVec v σ = -1 := by
    intro v σ
    change (-1 : ℂˣ) ^ (v 0 * signPattern root σ 0 + v 1 * signPattern root σ 1).val = 1 ∨
      (-1 : ℂˣ) ^ (v 0 * signPattern root σ 0 + v 1 * signPattern root σ 1).val = -1
    rcases zmod2_eq_zero_or_one (v 0 * signPattern root σ 0 + v 1 * signPattern root σ 1) with
      h | h
    · rw [h]
      exact Or.inl (by simp [hv0])
    · rw [h]
      exact Or.inr (by simp [hv1])
  have hfin_fixed : ∀ {χ : Gal(L/ℚ) →* ℂˣ}, χ ≠ 1 → (∀ σ, χ σ = 1 ∨ χ σ = -1) →
      Module.finrank ℚ (IntermediateField.fixedField χ.ker) = 2 := by
    intro χ hχ_ne hpm
    have hcard_range : Nat.card χ.range = 2 := by
      have hsub : (χ.range : Set ℂˣ) = {1, -1} := by
        ext u
        simp only [SetLike.mem_coe, MonoidHom.mem_range, Set.mem_insert_iff,
          Set.mem_singleton_iff]
        refine ⟨fun ⟨σ, hσ⟩ ↦ hσ ▸ hpm σ, ?_⟩
        rintro (rfl | rfl)
        · exact ⟨1, map_one χ⟩
        · by_contra hno
          apply hχ_ne
          ext σ
          rcases hpm σ with h1 | hm1
          · simp [h1]
          · exact (hno ⟨σ, hm1⟩).elim
      change Nat.card (χ.range : Set ℂˣ) = 2
      rw [Nat.card_coe_set_eq, hsub, Set.ncard_pair hneg1_ne1.symm]
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup χ.ker
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange χ).toEquiv, hcard_range,
      IsGalois.card_aut_eq_finrank ℚ L, hfinL] at hmul
    have hker : Nat.card χ.ker = 2 := by omega
    have htop := Module.finrank_mul_finrank ℚ (IntermediateField.fixedField χ.ker) L
    rw [hfinL, IntermediateField.finrank_fixedField_eq_card, hker] at htop
    omega
  let F₁ : StarkQuadSubfield L :=
    ⟨IntermediateField.fixedField χ₁.ker, hfin_fixed hχ₁_ne1 (hpm_char ![1, 0])⟩
  let F₂ : StarkQuadSubfield L :=
    ⟨IntermediateField.fixedField χ₂.ker, hfin_fixed hχ₂_ne1 (hpm_char ![0, 1])⟩
  let F₃ : StarkQuadSubfield L :=
    ⟨IntermediateField.fixedField χ₃.ker, hfin_fixed hχ₃_ne1 (hpm_char ![1, 1])⟩
  have hne_sub : ∀ {ψ₁ ψ₂ : Gal(L/ℚ) →* ℂˣ} {g : Gal(L/ℚ)}, ψ₁ g = 1 → ψ₂ g = -1 →
      IntermediateField.fixedField ψ₁.ker ≠ IntermediateField.fixedField ψ₂.ker := by
    intro ψ₁ ψ₂ g hg1 hg2 heq
    have hker_eq : ψ₁.ker = ψ₂.ker := by
      rw [← IntermediateField.fixingSubgroup_fixedField ψ₁.ker,
        ← IntermediateField.fixingSubgroup_fixedField ψ₂.ker, heq]
    have hmem2 : g ∈ ψ₂.ker := hker_eq ▸ MonoidHom.mem_ker.mpr hg1
    exact hneg1_ne1 (hg2.symm.trans (MonoidHom.mem_ker.mp hmem2))
  refine ⟨L, inferInstance, inferInstance, inferInstance, hfinL, F₁, F₂, F₃,
    fun h ↦ hne_sub hχ₁_σ₁ hχ₂_σ₁ (congrArg StarkQuadSubfield.subfield h),
    fun h ↦ hne_sub hχ₁_σ₁ hχ₃_σ₁ (congrArg StarkQuadSubfield.subfield h),
    fun h ↦ hne_sub hχ₂_σ₀ hχ₃_σ₀ (congrArg StarkQuadSubfield.subfield h), fun s hs ↦ ?_⟩
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hLHS : AnalyticOnNhd ℂ
      (fun z ↦ (dedekindZetaMulSubOne ℚ z) ^ 2 * dedekindZetaMulSubOne L z)
      {z : ℂ | 0 < z.re} :=
    (((differentiableOn_dedekindZetaMulSubOne (K := ℚ)).pow 2).mul
      (differentiableOn_dedekindZetaMulSubOne (K := L))).analyticOnNhd hopen
  have hRHS : AnalyticOnNhd ℂ
      (fun z ↦ dedekindZetaMulSubOne F₁.subfield z * dedekindZetaMulSubOne F₂.subfield z *
        dedekindZetaMulSubOne F₃.subfield z) {z : ℂ | 0 < z.re} :=
    (((differentiableOn_dedekindZetaMulSubOne (K := F₁.subfield)).mul
      (differentiableOn_dedekindZetaMulSubOne (K := F₂.subfield))).mul
      (differentiableOn_dedekindZetaMulSubOne (K := F₃.subfield))).analyticOnNhd hopen
  have hagree :
      (fun z ↦ (dedekindZetaMulSubOne ℚ z) ^ 2 * dedekindZetaMulSubOne L z) =ᶠ[𝓝 (2 : ℂ)]
        fun z ↦ dedekindZetaMulSubOne F₁.subfield z * dedekindZetaMulSubOne F₂.subfield z *
          dedekindZetaMulSubOne F₃.subfield z := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by norm_num : (2 : ℂ) ∈ {z : ℂ | 1 < z.re})] with z hz
    have hz0 : z ≠ 0 := fun h ↦ by norm_num [h] at hz
    have hz1 : z ≠ 1 := fun h ↦ by norm_num [h] at hz
    have hE₁ := dedekindZeta_fixedField_eq_mul_primitiveArtin hχ₁_ne1 F₁.finrank_eq_two hz
    have hE₂ := dedekindZeta_fixedField_eq_mul_primitiveArtin hχ₂_ne1 F₂.finrank_eq_two hz
    have hE₃ := dedekindZeta_fixedField_eq_mul_primitiveArtin hχ₃_ne1 F₃.finrank_eq_two hz
    dsimp only [F₁, F₂, F₃]
    rw [dedekindZetaMulSubOne_eq_mul (K := ℚ) hz0 hz1,
      dedekindZetaMulSubOne_eq_mul (K := L) hz0 hz1,
      dedekindZetaMulSubOne_eq_mul hz0 hz1, dedekindZetaMulSubOne_eq_mul hz0 hz1,
      dedekindZetaMulSubOne_eq_mul hz0 hz1]
    simp only [dedekindZetaCont_eq_dedekindZeta_of_one_lt_re hz]
    rw [dedekindZeta_eq_dedekindZeta_mul_prod_continuedLFunctionOfWeight ℚ L hz, herase,
      Finset.prod_insert (by simp [hχ₁₂_ne, hχ₁₃_ne]),
      Finset.prod_insert (by simp [hχ₂₃_ne]), Finset.prod_singleton, hE₁, hE₂, hE₃]
    ring
  exact hLHS.eqOn_of_preconnected_of_eventuallyEq hRHS (convex_halfSpace_re_gt 0).isPreconnected
    (by norm_num : (2 : ℂ) ∈ {z : ℂ | 0 < z.re}) hagree hs

/-- **Unconditional biquadratic vanishing-order additivity and non-uniqueness without simplicity**
over `L = ℚ(i, √2)`. -/
theorem starkQuad_biquadratic_order_additivity :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L),
      Module.finrank ℚ L = 4 ∧
      ∃ E₁ E₂ E₃ : StarkQuadSubfield L, E₁ ≠ E₂ ∧ E₁ ≠ E₃ ∧ E₂ ≠ E₃ ∧
        (∀ β : ℝ, 0 < β → β < 1 →
          meromorphicOrderAt (dedekindZetaMulSubOne L) (β : ℂ) =
            meromorphicOrderAt (dedekindZetaMulSubOne E₁.subfield) (β : ℂ) +
              meromorphicOrderAt (dedekindZetaMulSubOne E₂.subfield) (β : ℂ) +
              meromorphicOrderAt (dedekindZetaMulSubOne E₃.subfield) (β : ℂ)) ∧
        (∀ β : ℝ, 0 < β → β < 1 → dedekindZetaCont E₁.subfield (β : ℂ) = 0 →
          dedekindZetaCont E₂.subfield (β : ℂ) = 0 →
          (2 : WithTop ℤ) ≤ meromorphicOrderAt (dedekindZetaMulSubOne L) (β : ℂ)) := by
  obtain ⟨L, iF, iNF, iGal, hfin4, E₁, E₂, E₃, h12, h13, h23, hfac⟩ :=
    starkQuad_biquadratic_three_subfields isUnit_one.neg.squarefree Int.prime_two.squarefree
      (by decide) (by decide) (by decide)
  have hadd : ∀ β : ℝ, 0 < β → β < 1 →
      meromorphicOrderAt (dedekindZetaMulSubOne L) (β : ℂ) =
        meromorphicOrderAt (dedekindZetaMulSubOne E₁.subfield) (β : ℂ) +
          meromorphicOrderAt (dedekindZetaMulSubOne E₂.subfield) (β : ℂ) +
          meromorphicOrderAt (dedekindZetaMulSubOne E₃.subfield) (β : ℂ) := by
    intro β hβ0 hβ1
    have hβ_re : 0 < (β : ℂ).re := by simpa using hβ0
    have hβ0_c : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ0.ne'
    have hβ1_c : (β : ℂ) ≠ 1 := fun h ↦ hβ1.ne (Complex.ofReal_injective (by simpa using h))
    have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hev :
        ((fun z : ℂ ↦ (dedekindZetaMulSubOne ℚ z) ^ 2) * dedekindZetaMulSubOne L) =ᶠ[𝓝 (β : ℂ)]
          ((dedekindZetaMulSubOne E₁.subfield * dedekindZetaMulSubOne E₂.subfield) *
            dedekindZetaMulSubOne E₃.subfield) := by
      filter_upwards [hopen.mem_nhds hβ_re] with z hz
      exact hfac z hz
    have hanaQ : AnalyticAt ℂ (fun z : ℂ ↦ (dedekindZetaMulSubOne ℚ z) ^ 2) (β : ℂ) :=
      ((differentiableOn_dedekindZetaMulSubOne (K := ℚ)).analyticAt (hopen.mem_nhds hβ_re)).pow 2
    have hQ_nz : (dedekindZetaMulSubOne ℚ (β : ℂ)) ^ 2 ≠ 0 := by
      refine pow_ne_zero 2 ?_
      rw [dedekindZetaMulSubOne_eq_mul hβ0_c hβ1_c]
      exact mul_ne_zero (sub_ne_zero.mpr hβ1_c)
        (NumberField.BrauerSiegel.dedekindZetaCont_rat_ne_zero_of_Ioo hβ0 hβ1)
    have hm1 := ((differentiableOn_dedekindZetaMulSubOne (K := E₁.subfield)).analyticAt
      (hopen.mem_nhds hβ_re)).meromorphicAt
    have hm2 := ((differentiableOn_dedekindZetaMulSubOne (K := E₂.subfield)).analyticAt
      (hopen.mem_nhds hβ_re)).meromorphicAt
    have hm3 := ((differentiableOn_dedekindZetaMulSubOne (K := E₃.subfield)).analyticAt
      (hopen.mem_nhds hβ_re)).meromorphicAt
    have hord_eq := meromorphicOrderAt_congr (hev.filter_mono nhdsWithin_le_nhds)
    rwa [meromorphicOrderAt_mul_of_ne_zero hanaQ hQ_nz,
      meromorphicOrderAt_mul (hm1.mul hm2) hm3, meromorphicOrderAt_mul hm1 hm2] at hord_eq
  refine ⟨L, iF, iNF, iGal, hfin4, E₁, E₂, E₃, h12, h13, h23, hadd, fun β hβ0 hβ1 hz1 hz2 ↦ ?_⟩
  have ho1 := (meromorphicOrderAt_mulSubOne_eq_cont_and_zero_iff E₁.subfield hβ0 hβ1).2.2.mp hz1
  have ho2 := (meromorphicOrderAt_mulSubOne_eq_cont_and_zero_iff E₂.subfield hβ0 hβ1).2.2.mp hz2
  have ho3 := (meromorphicOrderAt_mulSubOne_eq_cont_and_zero_iff E₃.subfield hβ0 hβ1).2.1
  rw [hadd β hβ0 hβ1]
  exact add_le_add (add_le_add ho1 ho2) ho3

end NumberField.StarkLagarias
