/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.Valuation.KeyPolynomial.Expansion
public import PaperLib.RingTheory.Valuation.AlgebraicExtension

import Mathlib.Algebra.CharP.Subring

/-!
# Linear Truncations, Rank-at-Most-One Valuations, and Kaplansky Stabilization

This module develops rank-at-most-one additive valuations, residue exponential characteristics,
linear `(X - C b)`-truncations, linear value sets `Ψ₁(ν)`, and Kaplansky–Moraes–Novacoski
stabilization for `ν : AddValuation K[X] (WithTop Γ)` under standard Lean axioms.

## Main definitions

* `PaperLib.AddValuation.IsRankAtMostOne`: Archimedean value-group predicate for additive
  valuations.
* `PaperLib.AddValuation.residueExpChar`, `PaperLib.AddValuation.baseResidueExpChar`: exponential
  characteristic of the residue field of a valuation on `K` or the base restriction `ν.comap C`.
* `PaperLib.AddValuation.linearTruncation`: linear `(X - C b)`-truncation of `ν`.
* `PaperLib.AddValuation.linearValueSet`, `PaperLib.AddValuation.IsLinearValueSetBounded`,
  `PaperLib.AddValuation.HasNoMaxLinearValue`, `PaperLib.AddValuation.strictLinearDeficitSet`:
  the linear value set `Ψ₁(ν)`, its boundedness / no-max predicates, and the strict deficit set.

## Main results

* `PaperLib.AddValuation.isRankAtMostOne_of_archimedean`,
  `PaperLib.AddValuation.zero_le_map_natCast`, `PaperLib.AddValuation.residueExpChar_eq_of_charP`,
  `PaperLib.AddValuation.map_C_natCast_eq_zero_of_lt_baseResidueExpChar`,
  `PaperLib.AddValuation.map_C_natCast_eq_zero_of_baseResidueExpChar_eq_one`
* `PaperLib.AddValuation.linearTruncation_eq_linearExtension`,
  `PaperLib.AddValuation.linearTruncation_eq_inf_taylor`,
  `PaperLib.AddValuation.linearTruncation_le`, `PaperLib.AddValuation.linearTruncation_congr`,
  `PaperLib.AddValuation.linearTruncation_le_of_map_X_sub_C_le`,
  `PaperLib.AddValuation.linearTruncation_eq_of_le`,
  `PaperLib.AddValuation.map_C_taylor_coeff_zero_eq_of_linearTruncation_eq`
* `PaperLib.AddValuation.isLinearValueSetBounded_of_archimedean`,
  `PaperLib.AddValuation.exists_gt_linearTruncation_eq_of_not_isLinearValueSetBounded`,
  `PaperLib.AddValuation.exists_linearTruncation_eq_of_forall_map_C_natCast_eq_zero`,
  `PaperLib.AddValuation.exists_linearTruncation_eq_of_natDegree_lt_baseResidueExpChar`,
  `PaperLib.AddValuation.exists_linearTruncation_eq_of_baseResidueExpChar_eq_one`,
  `PaperLib.AddValuation.exists_gt_linearTruncation_eq_of_isLinearValueSetBounded`,
  `PaperLib.AddValuation.exists_gt_linearTruncation_eq_of_archimedean`,
  `PaperLib.AddValuation.exists_gt_linearTruncation_eq_of_val_ne_top`,
  `PaperLib.AddValuation.exists_gt_linearTruncation_eq_of_isKrull`,
  `PaperLib.AddValuation.baseResidueExpChar_le_natDegree_of_mem_strictLinearDeficitSet`

## References

* S. Mac Lane, *A construction for absolute values in polynomial rings*, Trans. Amer. Math. Soc.
  40 (1936), 363–395, doi:10.1090/s0002-9947-1936-1501879-8.
* I. Kaplansky, *Maximal fields with valuations*, Duke Math. J. 9 (1942), 303–321,
  doi:10.1215/s0012-7094-42-00922-0.
* J. Novacoski, M. Spivakovsky, *Key polynomials and pseudo-convergent sequences*, J. Algebra 495
  (2018), 199–219, doi:10.1016/j.jalgebra.2017.11.006.
* J. Novacoski, *Key polynomials and minimal pairs*, J. Algebra 523 (2019), 1–14,
  doi:10.1016/j.jalgebra.2018.12.022.
* E. Nart, *Key polynomials over valued fields*, Publ. Mat. 64 (2020), 195–232,
  doi:10.5565/publmat6412009.

## Tags

linear truncation, Kaplansky stabilization, rank one valuation, key polynomial, value group
-/

public section

open scoped Polynomial
open Polynomial (C X taylor hasseDeriv)

namespace PaperLib.AddValuation

/-! ### 1. Rank-at-Most-One Valuations and Residue Exponential Characteristic -/

section RankAndChar
section RingRank
variable {R Γ : Type*} [CommRing R] [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-- `v : AddValuation R (WithTop Γ)` has *rank at most one* if `v.valueGroup` is Archimedean. -/
@[expose] def IsRankAtMostOne (v : AddValuation R (WithTop Γ)) : Prop := Archimedean v.valueGroup

theorem isRankAtMostOne_def (v : AddValuation R (WithTop Γ)) :
    IsRankAtMostOne v = Archimedean v.valueGroup := rfl

@[simp, grind =] theorem isRankAtMostOne_iff (v : AddValuation R (WithTop Γ)) :
    IsRankAtMostOne v ↔ Archimedean v.valueGroup := Iff.rfl

/-- If `Γ` is `Archimedean`, then every `v : AddValuation R (WithTop Γ)` has rank at most one. -/
theorem isRankAtMostOne_of_archimedean [Archimedean Γ] (v : AddValuation R (WithTop Γ)) :
    IsRankAtMostOne v :=
  ⟨fun x _ hy ↦ let ⟨n, hn⟩ := Archimedean.arch (x : Γ) (Subtype.coe_lt_coe.mpr hy)
    ⟨n, Subtype.coe_le_coe.mp hn⟩⟩
end RingRank

/-- Nonnegativity of any additive valuation on natural number casts: `0 ≤ v (n : R)`. -/
theorem zero_le_map_natCast {R Γ₀ : Type*} [Ring R] [LinearOrderedAddCommMonoidWithTop Γ₀]
    (v : AddValuation R Γ₀) (n : ℕ) : (0 : Γ₀) ≤ v (n : R) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ]; exact v.map_le_add ih (by rw [v.map_one])

section FieldChar
variable {K Γ : Type*} [Field K] [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-- The exponential characteristic of the residue field `v₀.ResidueField`. -/
@[expose] noncomputable def residueExpChar (v₀ : AddValuation K (WithTop Γ)) : ℕ :=
  ringExpChar v₀.ResidueField

theorem residueExpChar_def (v₀ : AddValuation K (WithTop Γ)) :
    residueExpChar v₀ = ringExpChar v₀.ResidueField := rfl

theorem residueExpChar_pos (v₀ : AddValuation K (WithTop Γ)) : 0 < residueExpChar v₀ := by
  rw [residueExpChar_def, ringExpChar]; exact Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)

theorem residueExpChar_prime_or_eq_one (v₀ : AddValuation K (WithTop Γ)) :
    (residueExpChar v₀).Prime ∨ residueExpChar v₀ = 1 :=
  expChar_is_prime_or_one v₀.ResidueField (ringExpChar v₀.ResidueField)

/-- If `K` has prime characteristic `p`, then `residueExpChar v₀ = p`. -/
theorem residueExpChar_eq_of_charP (v₀ : AddValuation K (WithTop Γ)) {p : ℕ} (hp : p.Prime)
    [CharP K p] : residueExpChar v₀ = p := by
  have : CharP v₀.valuationSubring p := SubsemiringClass.charP_iff.mpr ‹CharP K p›
  have : CharP v₀.ResidueField p := (CharP.charP_iff_prime_eq_zero hp).mpr (by
    rw [← map_natCast (IsLocalRing.residue _), CharP.cast_eq_zero, map_zero])
  have : ExpChar v₀.ResidueField p := ExpChar.prime hp
  exact ringExpChar.eq v₀.ResidueField p

/-- The residue exponential characteristic of the base field valuation `ν.comap C`. -/
@[expose] noncomputable def baseResidueExpChar (ν : AddValuation K[X] (WithTop Γ)) : ℕ :=
  residueExpChar (ν.comap C)

theorem baseResidueExpChar_def (ν : AddValuation K[X] (WithTop Γ)) :
    baseResidueExpChar ν = residueExpChar (ν.comap C) := rfl

theorem baseResidueExpChar_pos (ν : AddValuation K[X] (WithTop Γ)) : 0 < baseResidueExpChar ν :=
  residueExpChar_pos (ν.comap C)

theorem baseResidueExpChar_prime_or_eq_one (ν : AddValuation K[X] (WithTop Γ)) :
    (baseResidueExpChar ν).Prime ∨ baseResidueExpChar ν = 1 :=
  residueExpChar_prime_or_eq_one (ν.comap C)

theorem baseResidueExpChar_eq_of_comap_eq {ν : AddValuation K[X] (WithTop Γ)}
    {v₀ : AddValuation K (WithTop Γ)} (h : ν.comap C = v₀) :
    baseResidueExpChar ν = residueExpChar v₀ := by rw [baseResidueExpChar_def, h]

theorem baseResidueExpChar_eq_of_charP (ν : AddValuation K[X] (WithTop Γ)) {p : ℕ}
    (hp : p.Prime) [CharP K p] : baseResidueExpChar ν = p :=
  residueExpChar_eq_of_charP (ν.comap C) hp

theorem degree_lt_baseResidueExpChar_iff (ν : AddValuation K[X] (WithTop Γ)) (G : K[X]) :
    G.degree < (baseResidueExpChar ν : WithBot ℕ) ↔ G.natDegree < baseResidueExpChar ν := by
  by_cases hG0 : G = 0
  · subst hG0; simp [baseResidueExpChar_pos ν]
  · rw [Polynomial.degree_eq_natDegree hG0, Nat.cast_lt]

private lemma map_C_natCast_eq_zero_of_residue_ne_zero (ν : AddValuation K[X] (WithTop Γ))
    {m : ℕ} (hm : (m : (ν.comap C).ResidueField) ≠ 0) : ν (C (m : K)) = 0 := by
  set v₀ := ν.comap C
  have hmem : (m : K) ∈ v₀.valuationSubring := zero_le_map_natCast v₀ m
  refine (v₀.residue_ne_zero_iff ⟨(m : K), hmem⟩).mp ?_
  rwa [show (⟨(m : K), hmem⟩ : v₀.valuationSubring) = m by ext; simp, map_natCast]

/-- For `0 < m < baseResidueExpChar ν`, the natural cast `C (m : K)` has valuation `0`. -/
theorem map_C_natCast_eq_zero_of_lt_baseResidueExpChar (ν : AddValuation K[X] (WithTop Γ))
    {m : ℕ} (hm0 : 0 < m) (hm : m < baseResidueExpChar ν) : ν (C (m : K)) = 0 := by
  refine map_C_natCast_eq_zero_of_residue_ne_zero ν fun h0 ↦ ?_
  set v₀ := ν.comap C
  rcases residueExpChar_prime_or_eq_one v₀ with hp | hp1
  · have : CharP v₀.ResidueField (residueExpChar v₀) :=
      (expChar_prime_iff _ hp).mp (ringExpChar.expChar _)
    exact absurd (Nat.le_of_dvd hm0 ((CharP.cast_eq_zero_iff v₀.ResidueField _ m).mp h0))
      (not_le_of_gt hm)
  · rw [baseResidueExpChar_def, hp1] at hm; omega

/-- When `baseResidueExpChar ν = 1`, every positive natural cast `C (m : K)` has valuation `0`. -/
theorem map_C_natCast_eq_zero_of_baseResidueExpChar_eq_one (ν : AddValuation K[X] (WithTop Γ))
    (h1 : baseResidueExpChar ν = 1) {m : ℕ} (hm0 : 0 < m) : ν (C (m : K)) = 0 := by
  set v₀ := ν.comap C
  have : ExpChar v₀.ResidueField 1 := h1 ▸ ringExpChar.expChar v₀.ResidueField
  have : CharZero v₀.ResidueField := charZero_of_expChar_one' v₀.ResidueField
  exact map_C_natCast_eq_zero_of_residue_ne_zero ν (Nat.cast_ne_zero.mpr hm0.ne')
end FieldChar
end RankAndChar

/-! ### 2. Linear Truncations $\nu_{X - b}$ and Linear Value Set $\Psi_1$ -/

section WithTopHelpers
variable {Γ : Type*}

private lemma wt_nsmul_lt_nsmul [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    {n : ℕ} (hn : n ≠ 0) {x y : WithTop Γ} (hxy : x < y) : n • x < n • y := by
  obtain ⟨x₀, rfl⟩ := WithTop.ne_top_iff_exists.mp hxy.ne_top
  cases y with
  | top =>
    rw [show n • (⊤ : WithTop Γ) = ⊤ by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, add_nsmul, one_nsmul, add_top],
      ← WithTop.coe_nsmul]
    exact WithTop.coe_lt_top _
  | coe y₀ =>
    rw [← WithTop.coe_nsmul, ← WithTop.coe_nsmul, WithTop.coe_lt_coe]
    exact nsmul_lt_nsmul_right hn (WithTop.coe_lt_coe.mp hxy)

private lemma nsmul_pred_add {M : Type*} [AddMonoid M] (k : ℕ) (hk : 1 ≤ k) (x : M) :
    k • x = (k - 1) • x + x := by
  conv_lhs => rw [show k = (k - 1) + 1 by omega, add_nsmul, one_nsmul]

private lemma wt_add_nsmul_top_lt [AddMonoid Γ] [Preorder Γ] {a x : WithTop Γ}
    (ha : a ≠ ⊤) (hx : x ≠ ⊤) (k : ℕ) : a + k • x < ⊤ := by
  obtain ⟨a₀, rfl⟩ := WithTop.ne_top_iff_exists.mp ha
  obtain ⟨x₀, rfl⟩ := WithTop.ne_top_iff_exists.mp hx
  rw [← WithTop.coe_nsmul, ← WithTop.coe_add]; exact WithTop.coe_lt_top _

private lemma wt_untop_lt [Preorder Γ] {a b : Γ} {x y : WithTop Γ}
    (ha : (a : WithTop Γ) = x) (hb : (b : WithTop Γ) = y) (h : x < y) : a < b :=
  WithTop.coe_lt_coe.mp (ha.trans_lt (h.trans_eq hb.symm))

private lemma wt_untop_le [Preorder Γ] {a b : Γ} {x y : WithTop Γ}
    (ha : (a : WithTop Γ) = x) (hb : (b : WithTop Γ) = y) (h : x ≤ y) : a ≤ b :=
  WithTop.coe_le_coe.mp (ha.trans_le (h.trans_eq hb.symm))
end WithTopHelpers

section LinearTruncation
variable {K Γ : Type*} [Field K] [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-- The linear truncation `ν_{X - b}` of `ν : AddValuation K[X] (WithTop Γ)` at `b : K`. -/
@[expose] noncomputable def linearTruncation (ν : AddValuation K[X] (WithTop Γ)) (b : K) :
    K[X] → WithTop Γ := truncation ν (X - C b)

theorem linearTruncation_def (ν : AddValuation K[X] (WithTop Γ)) (b : K) :
    linearTruncation ν b = truncation ν (X - C b) := rfl

theorem linearTruncation_eq_truncation (ν : AddValuation K[X] (WithTop Γ)) (b : K) (f : K[X]) :
    linearTruncation ν b f = truncation ν (X - C b) f := rfl

/-- Explicit Taylor-coefficient infimum formula for `linearTruncation ν b f`. -/
theorem linearTruncation_apply (ν : AddValuation K[X] (WithTop Γ)) (b : K) (f : K[X]) :
    linearTruncation ν b f = (Finset.range (f.natDegree + 1)).inf (fun i ↦
      ν (C ((f.taylor b).coeff i)) + i • ν (X - C b)) := by
  rw [linearTruncation_def, truncation_def, Polynomial.weightedMin_def,
    show Polynomial.expansionDeg (X - C b) f = f.natDegree by simp [Polynomial.expansionDeg_def]]
  exact Finset.inf_congr rfl fun i _ ↦ by
    rw [Polynomial.expansionCoeff_X_sub_C, Polynomial.taylor_apply]

/-- Alternative Taylor-shift formula for `linearTruncation ν b f` via `f.comp (X + C b)`. -/
theorem linearTruncation_eq_inf_taylor (ν : AddValuation K[X] (WithTop Γ)) (b : K) (f : K[X]) :
    linearTruncation ν b f = (Finset.range (f.natDegree + 1)).inf (fun i ↦
      ν (C ((f.comp (X + C b)).coeff i)) + i • ν (X - C b)) := linearTruncation_apply ν b f

/-- `ν_{X - b}` agrees with `linearExtension (ν.comap C) b (ν (X - C b))`. -/
theorem linearTruncation_eq_linearExtension (ν : AddValuation K[X] (WithTop Γ)) (b : K)
    (f : K[X]) : linearTruncation ν b f = linearExtension (ν.comap C) b (ν (X - C b)) f := by
  rw [linearTruncation_eq_inf_taylor, linearExtension_eq_inf_coeff]; rfl

theorem linearTruncation_le (ν : AddValuation K[X] (WithTop Γ)) (b : K) (f : K[X]) :
    linearTruncation ν b f ≤ ν f := truncation_le ν (Polynomial.monic_X_sub_C b) (by simp) f

@[simp] theorem linearTruncation_zero (ν : AddValuation K[X] (WithTop Γ)) (b : K) :
    linearTruncation ν b 0 = ⊤ := Polynomial.weightedMin_zero ν (X - C b) (ν (X - C b))

@[simp] theorem linearTruncation_C (ν : AddValuation K[X] (WithTop Γ)) (b c : K) :
    linearTruncation ν b (C c) = ν (C c) :=
  Polynomial.weightedMin_C (Polynomial.monic_X_sub_C b) (by simp) ν _ c

theorem linearTruncation_eq_of_natDegree_eq_zero (ν : AddValuation K[X] (WithTop Γ)) (b : K)
    {f : K[X]} (hf : f.natDegree = 0) : linearTruncation ν b f = ν f := by
  rw [Polynomial.eq_C_of_natDegree_eq_zero hf, linearTruncation_C]

@[simp] theorem linearTruncation_self (ν : AddValuation K[X] (WithTop Γ)) (b : K) :
    linearTruncation ν b (X - C b) = ν (X - C b) :=
  truncation_self ν (Polynomial.monic_X_sub_C b) (by simp)

/-- Congruence of `linearTruncation` for valuations agreeing on `K` and at `X - C b`. -/
theorem linearTruncation_congr {ν μ : AddValuation K[X] (WithTop Γ)} {b : K}
    (hC : ∀ c : K, ν (C c) = μ (C c)) (hb : ν (X - C b) = μ (X - C b)) (f : K[X]) :
    linearTruncation ν b f = linearTruncation μ b f := by
  rw [linearTruncation_apply, linearTruncation_apply, hb]
  exact Finset.inf_congr rfl fun i _ ↦ by rw [hC]

theorem linearTruncation_mul (ν : AddValuation K[X] (WithTop Γ)) (b : K) (f g : K[X]) :
    linearTruncation ν b (f * g) = linearTruncation ν b f + linearTruncation ν b g := by
  simp only [linearTruncation_eq_linearExtension, AddValuation.map_mul]

theorem linearTruncation_le_taylor_term (ν : AddValuation K[X] (WithTop Γ)) (b : K)
    (f : K[X]) (i : ℕ) :
    linearTruncation ν b f ≤ ν (C ((f.taylor b).coeff i)) + i • ν (X - C b) := by
  have h := Polynomial.weightedMin_le (Polynomial.monic_X_sub_C b) (by simp) ν (ν (X - C b)) f i
  rwa [Polynomial.expansionCoeff_X_sub_C, ← Polynomial.taylor_apply] at h

/-- If `ν (X - C b) < ν (X - C b')`, then `ν (C (b' - b)) = ν (X - C b)`. -/
theorem map_C_sub_eq_of_map_X_sub_C_lt (ν : AddValuation K[X] (WithTop Γ)) {b b' : K}
    (hlt : ν (X - C b) < ν (X - C b')) : ν (C (b' - b)) = ν (X - C b) := by
  rw [show C (b' - b) = (X - C b) - (X - C b') by rw [Polynomial.C_sub]; ring]
  exact ν.map_sub_eq_of_lt_left hlt

theorem map_C_ne_top (ν : AddValuation K[X] (WithTop Γ)) {c : K} (hc : c ≠ 0) :
    ν (C c) ≠ ⊤ := (ν.comap C).ne_top_iff.mpr hc

private theorem linearExtension_le_linearExtension (v₀ : AddValuation K (WithTop Γ))
    {b b' : K} {γ γ' : WithTop Γ} (hγ : γ ≤ γ') (hdiff : γ ≤ v₀ (b' - b)) (f : K[X]) :
    linearExtension v₀ b γ f ≤ linearExtension v₀ b' γ' f := by
  set η := linearExtension v₀ b' γ'
  have hle_X : γ ≤ η (X - C b) := by
    rw [show X - C b = (X - C b') + C (b' - b) by rw [Polynomial.C_sub]; ring]
    exact (le_min (by simpa [η] using hγ) (by rw [linearExtension_C]; exact hdiff)).trans
      (η.map_add _ _)
  have hrec := Polynomial.sum_range_expansionDeg_succ (Polynomial.monic_X_sub_C b) (by simp) f
  rw [show Polynomial.expansionDeg (X - C b) f = f.natDegree by
    simp [Polynomial.expansionDeg_def]] at hrec
  rw [linearExtension_eq_inf_coeff]; conv_rhs => rw [← hrec]
  refine η.map_le_sum fun j hj ↦ ?_
  rw [η.map_mul, η.map_pow, Polynomial.expansionCoeff_X_sub_C, linearExtension_C]
  exact (Finset.inf_le hj).trans (add_le_add_right (nsmul_le_nsmul_right hle_X j) _)

/-- Monotonicity of linear truncations along increasing `ν (X - C b)`. -/
theorem linearTruncation_le_of_map_X_sub_C_le (ν : AddValuation K[X] (WithTop Γ)) {b b' : K}
    (hle : ν (X - C b) ≤ ν (X - C b')) (f : K[X]) :
    linearTruncation ν b f ≤ linearTruncation ν b' f := by
  have hdiff : ν (X - C b) ≤ ν (C (b' - b)) := by
    rw [show C (b' - b) = (X - C b) - (X - C b') by rw [Polynomial.C_sub]; ring]
    exact (le_min le_rfl hle).trans (ν.map_sub _ _)
  rw [linearTruncation_eq_linearExtension, linearTruncation_eq_linearExtension]
  exact linearExtension_le_linearExtension (ν.comap C) hle hdiff f

/-- Persistence of `linearTruncation ν b f = ν f` for `ν (X - C b) ≤ ν (X - C b')`. -/
theorem linearTruncation_eq_of_le (ν : AddValuation K[X] (WithTop Γ)) {b b' : K} {f : K[X]}
    (hle : ν (X - C b) ≤ ν (X - C b')) (heq : linearTruncation ν b f = ν f) :
    linearTruncation ν b' f = ν f :=
  le_antisymm (linearTruncation_le ν b' f)
    (heq ▸ linearTruncation_le_of_map_X_sub_C_le ν hle f)

/-- If `linearTruncation ν b f = ν f` with `ν f ≠ ⊤` and `ν (X - C b) < ν (X - C b')`, then
the constant Taylor coefficient `f.eval b'` attains `ν (C (f.eval b')) = ν f`. -/
theorem map_C_taylor_coeff_zero_eq_of_linearTruncation_eq
    (ν : AddValuation K[X] (WithTop Γ)) {b b' : K} {f : K[X]}
    (heq : linearTruncation ν b f = ν f) (hf : ν f ≠ ⊤)
    (hlt : ν (X - C b) < ν (X - C b')) : ν (C ((f.taylor b').coeff 0)) = ν f := by
  have heq' := linearTruncation_eq_of_le ν hlt.le heq
  have hle0 : ν f ≤ ν (C ((f.taylor b').coeff 0)) := by
    simpa [zero_smul, add_zero] using
      heq'.symm.trans_le (linearTruncation_le_taylor_term ν b' f 0)
  by_contra hne
  have hgt0 := lt_of_le_of_ne hle0 (Ne.symm hne); set v₀ := ν.comap C
  have hdiff : v₀ (b' - b) = ν (X - C b) := map_C_sub_eq_of_map_X_sub_C_lt ν hlt
  have hds : v₀ (b - b') = ν (X - C b) := by
    rw [show b - b' = -(b' - b) by ring, v₀.map_neg]; exact hdiff
  have hη : linearExtension v₀ b' (ν (X - C b)) f = ν f := by
    have he := (linearTruncation_eq_linearExtension ν b f).symm.trans heq
    exact le_antisymm ((linearExtension_le_linearExtension v₀ le_rfl hds.ge f).trans_eq he)
      (he ▸ linearExtension_le_linearExtension v₀ le_rfl hdiff.ge f)
  have hlt_inf : ν f < linearTruncation ν b' f := by
    rw [linearTruncation_apply, Finset.lt_inf_iff (WithTop.lt_top_iff_ne_top.mpr hf)]
    intro j hj; cases j with
    | zero => simpa using hgt0
    | succ j =>
      have hterm : ν f ≤ ν (C ((f.taylor b').coeff (j + 1))) + (j + 1) • ν (X - C b) := by
        rw [← hη, linearExtension_eq_inf_coeff]; exact Finset.inf_le hj
      by_cases hc : ν (C ((f.taylor b').coeff (j + 1))) = ⊤
      · rw [hc, top_add]; exact WithTop.lt_top_iff_ne_top.mpr hf
      · exact hterm.trans_lt
          (WithTop.add_lt_add_left hc (wt_nsmul_lt_nsmul (Nat.succ_ne_zero j) hlt))
  exact hlt_inf.ne heq'.symm
end LinearTruncation

/-! ### 3. Linear Value Set, Boundedness, No-Max, and Deficit Set -/

section LinearValueSet
variable {K Γ : Type*} [Field K] [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-- The linear value set `Ψ₁(ν) = {ν(X - C b) | b ∈ K}` in `WithTop Γ`. -/
@[expose] noncomputable def linearValueSet (ν : AddValuation K[X] (WithTop Γ)) : Set (WithTop Γ) :=
  Set.range fun b : K ↦ ν (X - C b)

theorem linearValueSet_def (ν : AddValuation K[X] (WithTop Γ)) :
    linearValueSet ν = Set.range fun b : K ↦ ν (X - C b) := rfl

@[grind =] theorem mem_linearValueSet_iff (ν : AddValuation K[X] (WithTop Γ))
    (γ : WithTop Γ) : γ ∈ linearValueSet ν ↔ ∃ b : K, ν (X - C b) = γ := Iff.rfl

/-- `Ψ₁(ν)` is bounded above inside the value group `ν.valueGroup`. -/
@[expose] def IsLinearValueSetBounded (ν : AddValuation K[X] (WithTop Γ)) : Prop :=
  ∃ γ ∈ ν.valueGroup, ∀ b : K, ν (X - C b) ≤ (γ : WithTop Γ)

theorem isLinearValueSetBounded_def (ν : AddValuation K[X] (WithTop Γ)) :
    IsLinearValueSetBounded ν =
      (∃ γ ∈ ν.valueGroup, ∀ b : K, ν (X - C b) ≤ (γ : WithTop Γ)) := rfl

@[grind =] theorem isLinearValueSetBounded_iff (ν : AddValuation K[X] (WithTop Γ)) :
    IsLinearValueSetBounded ν ↔
      ∃ γ ∈ ν.valueGroup, ∀ b : K, ν (X - C b) ≤ (γ : WithTop Γ) := Iff.rfl

theorem map_X_sub_C_ne_top_of_isLinearValueSetBounded {ν : AddValuation K[X] (WithTop Γ)}
    (hbdd : IsLinearValueSetBounded ν) (b : K) : ν (X - C b) ≠ ⊤ := by
  obtain ⟨γ, -, hγ⟩ := hbdd; exact fun h ↦ (WithTop.coe_lt_top γ).not_ge (h ▸ hγ b)

/-- `Ψ₁(ν)` has no largest element. -/
@[expose] def HasNoMaxLinearValue (ν : AddValuation K[X] (WithTop Γ)) : Prop :=
  ∀ b : K, ∃ b' : K, ν (X - C b) < ν (X - C b')

theorem hasNoMaxLinearValue_def (ν : AddValuation K[X] (WithTop Γ)) :
    HasNoMaxLinearValue ν = (∀ b : K, ∃ b' : K, ν (X - C b) < ν (X - C b')) := rfl

@[grind =] theorem hasNoMaxLinearValue_iff (ν : AddValuation K[X] (WithTop Γ)) :
    HasNoMaxLinearValue ν ↔ ∀ b : K, ∃ b' : K, ν (X - C b) < ν (X - C b') := Iff.rfl

theorem map_X_sub_C_ne_top_of_hasNoMaxLinearValue {ν : AddValuation K[X] (WithTop Γ)}
    (hmax : HasNoMaxLinearValue ν) (b : K) : ν (X - C b) ≠ ⊤ :=
  let ⟨_, hb'⟩ := hmax b; hb'.ne_top

/-- Over an `Archimedean` ambient group `Γ`, any upper bound in `Γ` yields an upper bound inside
`ν.valueGroup` whenever `HasNoMaxLinearValue ν`. -/
theorem isLinearValueSetBounded_of_archimedean [Archimedean Γ]
    (ν : AddValuation K[X] (WithTop Γ)) (hmax : HasNoMaxLinearValue ν)
    (hbdd : ∃ β : Γ, ∀ a : K, ν (X - C a) ≤ (β : WithTop Γ)) :
    IsLinearValueSetBounded ν := by
  obtain ⟨β, hβ⟩ := hbdd; obtain ⟨b₁, hb₁⟩ := hmax 0
  have hfin := map_X_sub_C_ne_top_of_hasNoMaxLinearValue hmax
  obtain ⟨γ₀, hγ₀⟩ := WithTop.ne_top_iff_exists.mp (hfin 0)
  obtain ⟨γ₁, hγ₁⟩ := WithTop.ne_top_iff_exists.mp (hfin b₁)
  have h0m := ν.mem_valueGroup_of_eq_coe hγ₀.symm
  have h1m := ν.mem_valueGroup_of_eq_coe hγ₁.symm
  obtain ⟨n, hn⟩ :=
    Archimedean.arch (β - γ₀) (sub_pos.mpr (wt_untop_lt hγ₀ hγ₁ hb₁))
  refine ⟨γ₀ + n • (γ₁ - γ₀),
    ν.valueGroup.add_mem h0m (ν.valueGroup.nsmul_mem (ν.valueGroup.sub_mem h1m h0m) n),
    fun a ↦ (hβ a).trans (WithTop.coe_le_coe.mpr ?_)⟩
  exact (add_sub_cancel γ₀ β).symm ▸ add_le_add_right hn γ₀

/-- Polynomials `G : K[X]` whose linear truncations remain strictly below `ν G`. -/
@[expose] def strictLinearDeficitSet (ν : AddValuation K[X] (WithTop Γ)) : Set K[X] :=
  {G : K[X] | ∀ b : K, linearTruncation ν b G < ν G}

theorem strictLinearDeficitSet_def (ν : AddValuation K[X] (WithTop Γ)) :
    strictLinearDeficitSet ν = {G : K[X] | ∀ b : K, linearTruncation ν b G < ν G} := rfl

@[grind =] theorem mem_strictLinearDeficitSet_iff (ν : AddValuation K[X] (WithTop Γ))
    (G : K[X]) :
    G ∈ strictLinearDeficitSet ν ↔ ∀ b : K, linearTruncation ν b G < ν G := Iff.rfl

/-- Equivalent cofinal characterization of `strictLinearDeficitSet` under `HasNoMaxLinearValue`. -/
theorem mem_strictLinearDeficitSet_iff_cofinal {ν : AddValuation K[X] (WithTop Γ)}
    (hmax : HasNoMaxLinearValue ν) (G : K[X]) :
    G ∈ strictLinearDeficitSet ν ↔
      ∀ b : K, ∃ b' : K, ν (X - C b) < ν (X - C b') ∧ linearTruncation ν b' G < ν G := by
  refine ⟨fun hG b ↦ let ⟨b', hb'⟩ := hmax b; ⟨b', hb', hG b'⟩, fun hG b ↦ ?_⟩
  by_contra hnot; obtain ⟨b', hlt, hltG⟩ := hG b
  exact hltG.ne (linearTruncation_eq_of_le ν hlt.le
    (le_antisymm (linearTruncation_le ν b G) (le_of_not_gt hnot)))
end LinearValueSet

/-! ### 4. Kaplansky–Moraes–Novacoski Linear Stabilization -/

section KaplanskyStabilization
variable {K Γ : Type*} [Field K] [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

private lemma sum_taylor_monomial_eq (b : K) (H : K[X]) :
    ∑ k ∈ Finset.range (H.natDegree + 1), C ((H.taylor b).coeff k) * (X - C b) ^ k = H := by
  have hrec := Polynomial.sum_range_expansionDeg_succ (Polynomial.monic_X_sub_C b) (by simp) H
  rw [show Polynomial.expansionDeg (X - C b) H = H.natDegree by
    simp [Polynomial.expansionDeg_def]] at hrec
  exact (Finset.sum_congr rfl fun k _ ↦ by
    rw [Polynomial.expansionCoeff_X_sub_C, Polynomial.taylor_apply]).trans hrec

private lemma range_succ_eq_insert_Icc (n : ℕ) :
    Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
  ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega

private lemma eval_sub_eval_eq_sum_hasseDeriv (H : K[X]) (b b' : K) :
    H.eval b' - H.eval b =
      ∑ k ∈ Finset.Icc 1 H.natDegree, (hasseDeriv k H).eval b * (b' - b) ^ k := by
  have hrec := congrArg (Polynomial.evalRingHom b') (sum_taylor_monomial_eq b H)
  rw [map_sum, range_succ_eq_insert_Icc, Finset.sum_insert (by simp)] at hrec
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.taylor_coeff,
    Polynomial.hasseDeriv_zero, LinearMap.id_apply, pow_zero, mul_one] at hrec
  exact (eq_sub_of_add_eq' hrec).symm

private lemma deriv_eval_sub_eq_sum_hasseDeriv (H : K[X]) (b b' : K) :
    H.derivative.eval b' - H.derivative.eval b =
      ∑ k ∈ Finset.Icc 2 H.natDegree,
        (k : K) * (hasseDeriv k H).eval b * (b' - b) ^ (k - 1) := by
  have hsub := eval_sub_eval_eq_sum_hasseDeriv H.derivative b b'
  by_cases hn : H.natDegree ≤ 1
  · have := Polynomial.natDegree_derivative_le H
    rw [hsub, Finset.Icc_eq_empty (by omega), Finset.Icc_eq_empty (by omega),
      Finset.sum_empty, Finset.sum_empty]
  · have hpad := Finset.sum_subset
      (Finset.Icc_subset_Icc_right (a := 1) (Polynomial.natDegree_derivative_le H))
      (f := fun j ↦ (hasseDeriv j H.derivative).eval b * (b' - b) ^ j) fun j hj hnot ↦ by
        rw [Polynomial.hasseDeriv_eq_zero_of_lt_natDegree _ _
          (by simp only [Finset.mem_Icc] at hj hnot; omega), Polynomial.eval_zero, zero_mul]
    rw [hsub, hpad]
    refine Finset.sum_bij (fun j _ ↦ j + 1)
      (fun j hj ↦ by simp only [Finset.mem_Icc] at hj ⊢; omega) (fun _ _ _ _ h ↦ by omega)
      (fun k hk ↦ ⟨k - 1, by simp only [Finset.mem_Icc] at hk ⊢; omega,
        by simp only [Finset.mem_Icc] at hk; omega⟩) fun j _ ↦ ?_
    have hcomp : hasseDeriv j H.derivative = ((j + 1).choose j) • hasseDeriv (j + 1) H := by
      simpa only [LinearMap.comp_apply, LinearMap.smul_apply, Polynomial.hasseDeriv_one] using
        congrFun (congrArg DFunLike.coe (Polynomial.hasseDeriv_comp (R := K) j 1)) H
    rw [hcomp, Nat.choose_symm_add, Nat.choose_one_right, Nat.add_sub_cancel,
      ← Polynomial.coe_evalRingHom, map_nsmul, Polynomial.coe_evalRingHom, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one]

private lemma exists_max_linear_val (ν : AddValuation K[X] (WithTop Γ))
    {ι : Type*} (s : Finset ι) (f : ι → K) :
    ∃ b : K, ∀ i ∈ s, ν (X - C (f i)) ≤ ν (X - C b) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun _ hi ↦ absurd hi (Finset.notMem_empty _)⟩
  | insert a t _ ih =>
    obtain ⟨b, hb⟩ := ih
    rcases le_total (ν (X - C (f a))) (ν (X - C b)) with hle | hle
    · exact ⟨b, fun i hi ↦ (Finset.mem_insert.mp hi).elim (fun h ↦ h ▸ hle) (hb i)⟩
    · exact ⟨f a, fun i hi ↦ (Finset.mem_insert.mp hi).elim (fun h ↦ h ▸ le_rfl)
        fun ht ↦ (hb i ht).trans hle⟩

private lemma exists_threshold_affine_strict {ν : AddValuation K[X] (WithTop Γ)}
    (hmax : HasNoMaxLinearValue ν) {j k : ℕ} (hjk : j < k) (αj αk : WithTop Γ) :
    ∃ b₀ : K,
      (∀ b, ν (X - C b₀) < ν (X - C b) →
        αj + j • ν (X - C b) < αk + k • ν (X - C b)) ∨
      (∀ b, ν (X - C b₀) < ν (X - C b) →
        αk + k • ν (X - C b) < αj + j • ν (X - C b)) ∨
      (αj = ⊤ ∧ αk = ⊤) := by
  have hfin := map_X_sub_C_ne_top_of_hasNoMaxLinearValue hmax
  cases αj with
  | top => cases αk with
    | top => exact ⟨0, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
    | coe _ => exact ⟨0, Or.inr (Or.inl fun b _ ↦ by
        rw [top_add]; exact wt_add_nsmul_top_lt WithTop.coe_ne_top (hfin b) k)⟩
  | coe aj => cases αk with
    | top => exact ⟨0, Or.inl fun b _ ↦ by
        rw [top_add]; exact wt_add_nsmul_top_lt WithTop.coe_ne_top (hfin b) j⟩
    | coe ak =>
      by_cases hex : ∃ b₀ : K,
          (aj : WithTop Γ) + j • ν (X - C b₀) ≤ (ak : WithTop Γ) + k • ν (X - C b₀)
      · obtain ⟨b₀, hb₀⟩ := hex; refine ⟨b₀, Or.inl fun b hlt ↦ ?_⟩
        obtain ⟨γ₀, hγ₀⟩ := WithTop.ne_top_iff_exists.mp (hfin b₀)
        obtain ⟨γ, hγ⟩ := WithTop.ne_top_iff_exists.mp (hfin b)
        have hsp : ∀ x : Γ, k • x = j • x + (k - j) • x := fun x ↦ by
          rw [← add_nsmul, Nat.add_sub_of_le hjk.le]
        rw [← hγ₀, ← WithTop.coe_nsmul, ← WithTop.coe_nsmul, ← WithTop.coe_add,
          ← WithTop.coe_add, WithTop.coe_le_coe, hsp γ₀] at hb₀
        rw [← hγ, ← WithTop.coe_nsmul, ← WithTop.coe_nsmul, ← WithTop.coe_add,
          ← WithTop.coe_add, WithTop.coe_lt_coe, hsp γ]
        have hstep : aj - ak ≤ (k - j) • γ₀ := by
          have h := sub_le_sub_right hb₀ (ak + j • γ₀)
          rwa [show aj + j • γ₀ - (ak + j • γ₀) = aj - ak by abel,
            show ak + (j • γ₀ + (k - j) • γ₀) - (ak + j • γ₀) =
              (k - j) • γ₀ by abel] at h
        have hd := add_lt_add_right (hstep.trans_lt
          (nsmul_lt_nsmul_right (Nat.sub_ne_zero_of_lt hjk) (wt_untop_lt hγ₀ hγ hlt)))
          (ak + j • γ)
        rwa [show ak + j • γ + (aj - ak) = aj + j • γ by abel,
          show ak + j • γ + (k - j) • γ = ak + (j • γ + (k - j) • γ) by abel] at hd
      · push Not at hex; exact ⟨0, Or.inr (Or.inl fun b _ ↦ hex b)⟩

private lemma exists_unique_strict_min_affine {ν : AddValuation K[X] (WithTop Γ)}
    (hmax : HasNoMaxLinearValue ν) {n : ℕ} (hn : 1 ≤ n) (α : ℕ → WithTop Γ)
    (hαn : α n ≠ ⊤) :
    ∃ (b₁ : K) (m : ℕ), m ∈ Finset.Icc 1 n ∧ α m ≠ ⊤ ∧
      ∀ b : K, ν (X - C b₁) < ν (X - C b) → ∀ k ∈ Finset.Icc 1 n, k ≠ m →
        α m + m • ν (X - C b) < α k + k • ν (X - C b) := by
  classical
  let pairs := (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter fun p ↦ p.1 < p.2
  choose thresh hthresh using fun (p : ℕ × ℕ) (hp : p ∈ pairs) ↦
    exists_threshold_affine_strict hmax (Finset.mem_filter.mp hp).2 (α p.1) (α p.2)
  obtain ⟨b₁, hb₁⟩ := exists_max_linear_val ν pairs.attach (fun p ↦ thresh p.1 p.2)
  obtain ⟨b_ref, hb_ref⟩ := hmax b₁
  obtain ⟨m, hm_mem, hm_min⟩ := Finset.exists_min_image (Finset.Icc 1 n)
    (fun k ↦ α k + k • ν (X - C b_ref)) ⟨n, Finset.mem_Icc.mpr ⟨hn, le_rfl⟩⟩
  have hαm_ne : α m ≠ ⊤ := fun htop ↦
    (wt_add_nsmul_top_lt hαn (map_X_sub_C_ne_top_of_hasNoMaxLinearValue hmax b_ref) n).not_ge
      (by simpa [htop, top_add] using hm_min n (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩))
  refine ⟨b₁, m, hm_mem, hαm_ne, fun b hb k hk hkm ↦ ?_⟩
  rcases lt_or_gt_of_ne hkm with hlt | hgt
  · have hp : (k, m) ∈ pairs :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hk, hm_mem⟩, hlt⟩
    have hle := hb₁ ⟨(k, m), hp⟩ (Finset.mem_attach _ _)
    rcases hthresh (k, m) hp with h1 | h2 | ⟨_, htop⟩
    · exact absurd (hm_min k hk) (h1 b_ref (hle.trans_lt hb_ref)).not_ge
    · exact h2 b (hle.trans_lt hb)
    · exact absurd htop hαm_ne
  · have hp : (m, k) ∈ pairs :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm_mem, hk⟩, hgt⟩
    have hle := hb₁ ⟨(m, k), hp⟩ (Finset.mem_attach _ _)
    rcases hthresh (m, k) hp with h1 | h2 | ⟨htop, _⟩
    · exact h1 b (hle.trans_lt hb)
    · exact absurd (hm_min k hk) (h2 b_ref (hle.trans_lt hb_ref)).not_ge
    · exact absurd htop hαm_ne

private lemma kaplansky_newton_contradiction {ν : AddValuation K[X] (WithTop Γ)}
    (hrank : IsRankAtMostOne ν) (hbdd : IsLinearValueSetBounded ν)
    (hmax : HasNoMaxLinearValue ν) {H : K[X]} (hd2 : 2 ≤ H.natDegree)
    {b₁ : K} {α : ℕ → WithTop Γ} (hα_def : ∀ k, α k = ν (hasseDeriv k H))
    (hα1_ne : α 1 ≠ ⊤) (hα_top : α H.natDegree ≠ ⊤)
    (hconst : ∀ b : K, ν (X - C b₁) < ν (X - C b) →
      ∀ k ∈ Finset.Icc 1 H.natDegree, ν (C ((hasseDeriv k H).eval b)) = α k)
    (hm_min : ∀ b : K, ν (X - C b₁) < ν (X - C b) →
      ∀ k ∈ Finset.Icc 1 H.natDegree, k ≠ 1 →
        α 1 + 1 • ν (X - C b) < α k + k • ν (X - C b))
    (heval_eq : ∀ b : K, ν (X - C b₁) < ν (X - C b) →
      ν (C (H.eval b)) = α 1 + ν (X - C b)) : False := by
  classical
  have hfin := map_X_sub_C_ne_top_of_hasNoMaxLinearValue hmax
  obtain ⟨b₀, hb₀⟩ := hmax b₁
  obtain ⟨a1, ha1⟩ := WithTop.ne_top_iff_exists.mp hα1_ne
  obtain ⟨γ₀, hγ₀⟩ := WithTop.ne_top_iff_exists.mp (hfin b₀)
  have hγ₀_m := ν.mem_valueGroup_of_eq_coe hγ₀.symm
  let nz := (Finset.Icc 2 H.natDegree).filter fun k ↦ α k ≠ ⊤
  let gap : ℕ → Γ := fun k ↦
    if hk : k ∈ nz then
      (α k).untop (Finset.mem_filter.mp hk).2 + k • γ₀ - (a1 + γ₀)
    else 0
  obtain ⟨km, hkm, hmin_eq⟩ := Finset.exists_min_image nz gap
    ⟨H.natDegree, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd2, le_rfl⟩, hα_top⟩⟩
  set ε : Γ := gap km; have hkf_km : α km ≠ ⊤ := (Finset.mem_filter.mp hkm).2
  have hε_pos : 0 < ε := by
    dsimp only [ε, gap]; rw [dite_eq_left hkm]
    have hki := Finset.mem_Icc.mp (Finset.mem_filter.mp hkm).1
    have hlt := hm_min b₀ hb₀ km (Finset.mem_Icc.mpr ⟨by omega, hki.2⟩) (by omega)
    rw [← ha1, ← hγ₀, ← WithTop.coe_untop (α km) hkf_km, one_smul, ← WithTop.coe_nsmul,
      ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_lt_coe] at hlt
    exact sub_pos.mpr hlt
  have hε_m : ε ∈ ν.valueGroup := by
    dsimp only [ε, gap]; rw [dite_eq_left hkm]
    exact ν.valueGroup.sub_mem (ν.valueGroup.add_mem
      (ν.mem_valueGroup_of_eq_coe ((WithTop.coe_untop (α km) hkf_km).trans (hα_def km)).symm)
      (ν.valueGroup.nsmul_mem hγ₀_m km))
      (ν.valueGroup.add_mem (ν.mem_valueGroup_of_eq_coe (ha1.trans (hα_def 1)).symm) hγ₀_m)
  have hnewton : ∀ b : K, ν (X - C b₀) ≤ ν (X - C b) →
      ∃ b' : K, ν (X - C b) + (ε : WithTop Γ) ≤ ν (X - C b') := by
    intro b hble; have hb₁_lt := hb₀.trans_le hble
    obtain ⟨γb, hγb⟩ := WithTop.ne_top_iff_exists.mp (hfin b)
    have hder_val : ν (C (H.derivative.eval b)) = α 1 := by
      simpa [Polynomial.hasseDeriv_one] using
        hconst b hb₁_lt 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    have hder_ne : H.derivative.eval b ≠ 0 := fun h0 ↦ by
      rw [h0, Polynomial.C_0, ν.map_zero] at hder_val; exact hα1_ne hder_val.symm
    let t : K := -(H.eval b) / H.derivative.eval b
    have ht_val : ν (C t) = ν (X - C b) := by
      have hvm := congrArg (fun x ↦ ν (C x))
        (show H.derivative.eval b * t = -(H.eval b) by dsimp only [t]; field_simp [hder_ne])
      rw [Polynomial.C_mul, Polynomial.C_neg, ν.map_mul, ν.map_neg, hder_val,
        heval_eq b hb₁_lt] at hvm
      obtain ⟨vt, hvt⟩ := WithTop.ne_top_iff_exists.mp (show ν (C t) ≠ ⊤ from fun ht ↦ by
        rw [ht, add_top, ← ha1, ← hγb, ← WithTop.coe_add] at hvm
        exact WithTop.top_ne_coe hvm)
      rw [← ha1, ← hvt, ← hγb, ← WithTop.coe_add, ← WithTop.coe_add,
        WithTop.coe_inj] at hvm
      rw [← hvt, ← hγb, WithTop.coe_inj]; exact add_left_cancel hvm
    have hHb'_ge : ((a1 + γb + ε : Γ) : WithTop Γ) ≤ ν (C (H.eval (b + t))) := by
      have hsp : Finset.Icc 1 H.natDegree = insert 1 (Finset.Icc 2 H.natDegree) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hev := eval_sub_eval_eq_sum_hasseDeriv H b (b + t)
      rw [add_sub_cancel_left, hsp, Finset.sum_insert (by simp),
        Polynomial.hasseDeriv_one, pow_one] at hev
      have hlin0 : H.eval b + H.derivative.eval b * t = 0 := by
        dsimp only [t]; field_simp [hder_ne]; ring
      rw [show H.eval (b + t) =
          ∑ k ∈ Finset.Icc 2 H.natDegree, (hasseDeriv k H).eval b * t ^ k by
        linear_combination hev + hlin0, map_sum C]
      refine ν.map_le_sum fun k hk ↦ ?_
      have hki := Finset.mem_Icc.mp hk
      rw [Polynomial.C_mul, Polynomial.C_pow, ν.map_mul, ν.map_pow, ht_val,
        hconst b hb₁_lt k (Finset.mem_Icc.mpr ⟨by omega, hki.2⟩)]
      by_cases hk_top : α k = ⊤
      · rw [hk_top, top_add]; exact le_top
      · have hknz : k ∈ nz := Finset.mem_filter.mpr ⟨hk, hk_top⟩
        set ak := (α k).untop hk_top
        have hε_le : ε ≤ ak + k • γ₀ - (a1 + γ₀) := by
          simpa [gap, dite_eq_left hknz] using hmin_eq k hknz
        rw [← WithTop.coe_untop (α k) hk_top, ← hγb, ← WithTop.coe_nsmul,
          ← WithTop.coe_add, WithTop.coe_le_coe]
        calc a1 + γb + ε
            ≤ a1 + γb + (ak + k • γ₀ - (a1 + γ₀)) := add_le_add_right hε_le _
          _ = ak + (k - 1) • γ₀ + γb := by rw [nsmul_pred_add k (by omega)]; abel
          _ ≤ ak + (k - 1) • γb + γb := add_le_add_left
              (add_le_add_right (nsmul_le_nsmul_right (wt_untop_le hγ₀ hγb hble) (k - 1)) _) _
          _ = ak + k • γb := by rw [nsmul_pred_add k (by omega)]; abel
    have hb'_ge : ν (X - C b) ≤ ν (X - C (b + t)) := by
      rw [show X - C (b + t) = (X - C b) - C t by rw [Polynomial.C_add]; ring]
      exact (le_min le_rfl ht_val.ge).trans (ν.map_sub _ _)
    rw [heval_eq (b + t) (hb₁_lt.trans_le hb'_ge)] at hHb'_ge
    obtain ⟨γb', hγb'⟩ := WithTop.ne_top_iff_exists.mp (hfin (b + t))
    rw [← ha1, ← hγb', ← WithTop.coe_add, WithTop.coe_le_coe, add_assoc] at hHb'_ge
    exact ⟨b + t, by rw [← hγb, ← hγb', ← WithTop.coe_add, WithTop.coe_le_coe]
                     exact le_of_add_le_add_left hHb'_ge⟩
  obtain ⟨δ, hδ_m, hδ_bdd⟩ := hbdd
  have hiter : ∀ k : ℕ, ∃ b : K,
      ((γ₀ + k • ε : Γ) : WithTop Γ) ≤ ν (X - C b) := fun k ↦ by
    induction k with
    | zero => exact ⟨b₀, by simp [hγ₀]⟩
    | succ k ihk =>
      obtain ⟨b, hb⟩ := ihk
      obtain ⟨b', hb'⟩ := hnewton b ((hγ₀ ▸ WithTop.coe_le_coe.mpr
        (le_add_of_nonneg_right (nsmul_nonneg hε_pos.le k))).trans hb)
      exact ⟨b', le_trans (by rw [succ_nsmul, ← add_assoc, WithTop.coe_add]
                              exact add_le_add_left hb _) hb'⟩
  have : Archimedean ν.valueGroup := hrank
  have hdiff_m : δ - γ₀ + ε ∈ ν.valueGroup :=
    ν.valueGroup.add_mem (ν.valueGroup.sub_mem hδ_m hγ₀_m) hε_m
  obtain ⟨N, hN⟩ := Archimedean.arch (⟨δ - γ₀ + ε, hdiff_m⟩ : ν.valueGroup)
    (Subtype.coe_lt_coe.mp hε_pos : (0 : ν.valueGroup) < ⟨ε, hε_m⟩)
  obtain ⟨bN, hbN⟩ := hiter N
  exact (lt_add_of_pos_right δ hε_pos).not_ge <| calc
    δ + ε = γ₀ + (δ - γ₀ + ε) := by abel
    _ ≤ γ₀ + N • ε := add_le_add_right (Subtype.coe_le_coe.mpr hN) γ₀
    _ ≤ δ := WithTop.coe_le_coe.mp (hbN.trans (hδ_bdd bN))

private theorem kaplansky_stabilization_core {ν : AddValuation K[X] (WithTop Γ)}
    (hrank : IsRankAtMostOne ν) (hbdd : IsLinearValueSetBounded ν)
    (hmax : HasNoMaxLinearValue ν) :
    ∀ n : ℕ, ∀ H : K[X], H.natDegree ≤ n →
      (∀ k : ℕ, 1 ≤ k → k ≤ H.natDegree → ν (C (k : K)) = 0) →
      ∃ b₀ : K, ∀ b : K, ν (X - C b₀) < ν (X - C b) →
        ν (C (H.eval b)) = ν H ∧ linearTruncation ν b H = ν H := by
  classical
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro H hdeg hchar
    by_cases hH0 : H = 0
    · subst hH0; exact ⟨0, fun b _ ↦ by simp⟩
    by_cases hd0 : H.natDegree = 0
    · exact ⟨0, fun b _ ↦ by rw [Polynomial.eq_C_of_natDegree_eq_zero hd0]; simp⟩
    by_cases hd1 : H.natDegree = 1
    · have hlc := Polynomial.leadingCoeff_ne_zero.mpr hH0
      set c := H.leadingCoeff; set a := -(H.coeff 0) / c
      have hH_eq : H = C c * (X - C a) := by
        have hlin := Polynomial.eq_X_add_C_of_degree_le_one
          (by rw [Polynomial.degree_eq_natDegree hH0, hd1]; rfl)
        rw [show H.coeff 1 = c by rw [← hd1]; rfl] at hlin
        rw [show C c * (X - C a) = C c * X + C (c * (-a)) by
          rw [Polynomial.C_mul, Polynomial.C_neg]; ring,
          show c * (-a) = H.coeff 0 by dsimp only [a]; field_simp [hlc]]; exact hlin
      refine ⟨a, fun b hb ↦ ⟨by
        rw [hH_eq, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C, Polynomial.C_mul, ν.map_mul, ν.map_mul,
          map_C_sub_eq_of_map_X_sub_C_lt ν hb], ?_⟩⟩
      rw [hH_eq, linearTruncation_mul ν, linearTruncation_C, ν.map_mul]
      exact congrArg _ (linearTruncation_eq_of_le ν hb.le (linearTruncation_self ν a))
    have hd2 : 2 ≤ H.natDegree := by omega
    have hsub_ih : ∀ k ∈ Finset.Icc 1 H.natDegree, ∃ bk : K, ∀ b : K,
        ν (X - C bk) < ν (X - C b) →
          ν (C ((hasseDeriv k H).eval b)) = ν (hasseDeriv k H) := by
      intro k hk; rcases Finset.mem_Icc.mp hk with ⟨hk1, _⟩
      have hdk := Polynomial.natDegree_hasseDeriv_le H k
      obtain ⟨bk, hbk⟩ := ih (H.natDegree - k) (by omega) (hasseDeriv k H) hdk
        (fun j hj1 hjle ↦ hchar j hj1 (by omega))
      exact ⟨bk, fun b hb ↦ (hbk b hb).1⟩
    choose bk hbk using fun (k : ℕ) (hk : k ∈ Finset.Icc 1 H.natDegree) ↦ hsub_ih k hk
    obtain ⟨b_der, hb_der⟩ := exists_max_linear_val ν (Finset.Icc 1 H.natDegree).attach
      (fun k ↦ bk k.1 k.2)
    let α : ℕ → WithTop Γ := fun k ↦ ν (hasseDeriv k H)
    have hα_top : α H.natDegree ≠ ⊤ := by
      dsimp only [α]; rw [Polynomial.hasseDeriv_natDegree_eq_C]
      exact map_C_ne_top ν (Polynomial.leadingCoeff_ne_zero.mpr hH0)
    obtain ⟨b_aff, m, hm_mem, hαm_ne, hm_min⟩ :=
      exists_unique_strict_min_affine hmax (by omega : 1 ≤ H.natDegree) α hα_top
    obtain ⟨b₁, hb₁⟩ := exists_max_linear_val ν ({0, 1} : Finset ℕ)
      (fun i ↦ if i = 0 then b_der else b_aff)
    have hconst : ∀ b : K, ν (X - C b₁) < ν (X - C b) →
        ∀ k ∈ Finset.Icc 1 H.natDegree, ν (C ((hasseDeriv k H).eval b)) = α k :=
      fun b hb k hk ↦ hbk k hk b ((hb_der ⟨k, hk⟩ (Finset.mem_attach _ _)).trans_lt
        ((by simpa using hb₁ 0 (by simp) : ν (X - C b_der) ≤ ν (X - C b₁)).trans_lt hb))
    have hm_min₁ : ∀ b : K, ν (X - C b₁) < ν (X - C b) →
        ∀ k ∈ Finset.Icc 1 H.natDegree, k ≠ m →
          α m + m • ν (X - C b) < α k + k • ν (X - C b) := fun b hb ↦ hm_min b
      ((by simpa using hb₁ 1 (by simp) : ν (X - C b_aff) ≤ ν (X - C b₁)).trans_lt hb)
    have hm_eq_one : m = 1 := by
      by_contra hm_ne; rcases Finset.mem_Icc.mp hm_mem with ⟨hm1, hmn⟩
      obtain ⟨b, hb⟩ := hmax b₁; obtain ⟨b', hb'⟩ := hmax b
      have hdiff := map_C_sub_eq_of_map_X_sub_C_lt ν hb'
      have hsub_ge : α 1 ≤ ν (C (H.derivative.eval b' - H.derivative.eval b)) := by
        have hdb : ν (C (H.derivative.eval b)) = α 1 := by
          simpa [Polynomial.hasseDeriv_one] using
            hconst b hb 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
        have hdb' : ν (C (H.derivative.eval b')) = α 1 := by
          simpa [Polynomial.hasseDeriv_one] using
            hconst b' (hb.trans hb') 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
        rw [Polynomial.C_sub]; exact (le_min hdb'.ge hdb.ge).trans (ν.map_sub _ _)
      have htm : ν (C ((m : K) * (hasseDeriv m H).eval b * (b' - b) ^ (m - 1))) =
          α m + (m - 1) • ν (X - C b) := by
        rw [Polynomial.C_mul, Polynomial.C_mul, Polynomial.C_pow, ν.map_mul, ν.map_mul,
          ν.map_pow, hchar m hm1 hmn, zero_add, hconst b hb m hm_mem, hdiff]
      have hder_eq : ν (C (H.derivative.eval b' - H.derivative.eval b)) =
          α m + (m - 1) • ν (X - C b) := by
        rw [deriv_eval_sub_eq_sum_hasseDeriv, map_sum C]
        refine (ν.map_sum_eq_of_lt (Finset.mem_Icc.mpr ⟨by omega, hmn⟩)
          fun k hk hkm ↦ ?_).trans htm
        rcases Finset.mem_Icc.mp hk with ⟨hk2, hkn⟩
        have hlt_full := hm_min₁ b hb k (Finset.mem_Icc.mpr ⟨by omega, hkn⟩) hkm
        rw [nsmul_pred_add m (by omega), nsmul_pred_add k (by omega), ← add_assoc,
          ← add_assoc] at hlt_full
        have hk0 : (0 : WithTop Γ) ≤ ν (C (k : K)) := by
          rw [Polynomial.C_eq_natCast]; exact zero_le_map_natCast ν k
        rw [htm, Polynomial.C_mul, Polynomial.C_mul, Polynomial.C_pow, ν.map_mul, ν.map_mul,
          ν.map_pow, hconst b hb k (Finset.mem_Icc.mpr ⟨by omega, hkn⟩), hdiff, add_assoc]
        exact (lt_of_not_ge fun h ↦ hlt_full.not_ge (add_le_add_left h _)).trans_le
          (by simpa using add_le_add_left hk0 (α k + (k - 1) • ν (X - C b)))
      rw [hder_eq] at hsub_ge
      have hge_one : α 1 + 1 • ν (X - C b) ≤ α m + m • ν (X - C b) := by
        rw [one_smul, nsmul_pred_add m (by omega), ← add_assoc]; exact add_le_add_left hsub_ge _
      exact (hm_min₁ b hb 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
        (Ne.symm hm_ne)).not_ge hge_one
    subst hm_eq_one
    have hdiff_eval : ∀ b b' : K, ν (X - C b₁) < ν (X - C b) →
        ν (X - C b) < ν (X - C b') → ν (C (H.eval b' - H.eval b)) = α 1 + ν (X - C b) := by
      intro b b' hb hbb'; have hdiff := map_C_sub_eq_of_map_X_sub_C_lt ν hbb'
      have h1m : 1 ∈ Finset.Icc 1 H.natDegree := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
      have ht1 : ν (C ((hasseDeriv 1 H).eval b * (b' - b) ^ 1)) = α 1 + ν (X - C b) := by
        rw [pow_one, Polynomial.C_mul, ν.map_mul, hconst b hb 1 h1m, hdiff]
      rw [eval_sub_eval_eq_sum_hasseDeriv, map_sum C]
      refine (ν.map_sum_eq_of_lt h1m fun k hk hk1 ↦ ?_).trans ht1
      rw [ht1, Polynomial.C_mul, Polynomial.C_pow, ν.map_mul, ν.map_pow, hconst b hb k hk, hdiff]
      simpa [one_smul] using hm_min₁ b hb k hk hk1
    by_cases hdrop : ∃ b₂ : K,
        ν (X - C b₁) < ν (X - C b₂) ∧ ν (C (H.eval b₂)) < α 1 + ν (X - C b₂)
    · obtain ⟨b₂, hb₂_gt, hb₂_lt⟩ := hdrop; refine ⟨b₂, fun b hb ↦ ?_⟩
      have hb_gt₁ := hb₂_gt.trans hb
      have hval_b : ν (C (H.eval b)) = ν (C (H.eval b₂)) := by
        rw [show H.eval b = H.eval b₂ + (H.eval b - H.eval b₂) by ring, Polynomial.C_add]
        exact ν.map_add_eq_of_lt_left (hb₂_lt.trans_eq (hdiff_eval b₂ b hb₂_gt hb).symm)
      have hlt_terms : ∀ k ∈ Finset.range (H.natDegree + 1), k ≠ 0 →
          ν (C (H.eval b)) < ν (C ((H.taylor b).coeff k)) + k • ν (X - C b) := by
        intro k hk hk0
        have hkm : k ∈ Finset.Icc 1 H.natDegree :=
          Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩
        rw [hval_b, Polynomial.taylor_coeff, hconst b hb_gt₁ k hkm]
        have h1_lt : ν (C (H.eval b₂)) < α 1 + 1 • ν (X - C b) := by
          rw [one_smul]; exact hb₂_lt.trans (WithTop.add_lt_add_left hαm_ne hb)
        rcases eq_or_ne k 1 with rfl | hk1
        · exact h1_lt
        · exact h1_lt.trans (hm_min₁ b hb_gt₁ k hkm hk1)
      have hH_val : ν H = ν (C (H.eval b)) := by
        conv_lhs => rw [← sum_taylor_monomial_eq b H]
        have hsum := ν.map_sum_eq_of_lt (f := fun k ↦ C ((H.taylor b).coeff k) * (X - C b) ^ k)
          (Finset.mem_range.mpr (by omega) : 0 ∈ Finset.range (H.natDegree + 1))
          fun k hk hk0 ↦ by
            simp only [Polynomial.taylor_coeff_zero, pow_zero, mul_one, ν.map_mul, ν.map_pow]
            exact hlt_terms k hk hk0
        simpa [Polynomial.taylor_coeff_zero] using hsum
      refine ⟨hH_val.symm, le_antisymm (linearTruncation_le ν b H) ?_⟩
      rw [linearTruncation_apply, Finset.le_inf_iff]
      intro k hk; rcases eq_or_ne k 0 with rfl | hk0
      · simp [hH_val]
      · rw [hH_val]; exact (hlt_terms k hk hk0).le
    · exfalso; push Not at hdrop
      refine kaplansky_newton_contradiction hrank hbdd hmax hd2 (fun _ ↦ rfl) hαm_ne hα_top
        hconst hm_min₁ (fun b hb ↦ le_antisymm ?_ (hdrop b hb))
      by_contra hgt; push Not at hgt; obtain ⟨b', hb'⟩ := hmax b
      have hval_b' : ν (C (H.eval b')) = α 1 + ν (X - C b) := by
        rw [show H.eval b' = (H.eval b' - H.eval b) + H.eval b by ring, Polynomial.C_add,
          ν.map_add_eq_of_lt_left ((hdiff_eval b b' hb hb').trans_lt hgt), hdiff_eval b b' hb hb']
      exact (WithTop.add_lt_add_left hαm_ne hb').not_ge (hval_b' ▸ hdrop b' (hb.trans hb'))

/-- **Unbounded linear value set stabilization**: if `ν (X - C a) ≠ ⊤` for all `a : K` and
`Ψ₁(ν)` is NOT bounded above inside `ν.valueGroup`, then every polynomial `G : K[X]` with
`ν G ≠ ⊤` stabilizes with no rank or degree restriction. -/
theorem exists_gt_linearTruncation_eq_of_not_isLinearValueSetBounded
    (ν : AddValuation K[X] (WithTop Γ)) (hfin : ∀ a : K, ν (X - C a) ≠ ⊤)
    (hunbdd : ¬ IsLinearValueSetBounded ν) {G : K[X]} (hG_fin : ν G ≠ ⊤) :
    ∃ b : K, ∀ b' : K, ν (X - C b) < ν (X - C b') → ν G = linearTruncation ν b' G := by
  classical
  have hnot_bdd : ∀ β ∈ ν.valueGroup, ∃ a : K, (β : WithTop Γ) < ν (X - C a) := by
    rw [isLinearValueSetBounded_iff] at hunbdd; push Not at hunbdd; exact hunbdd
  by_cases hdeg0 : G.natDegree = 0
  · exact ⟨0, fun b' _ ↦ (linearTruncation_eq_of_natDegree_eq_zero ν b' hdeg0).symm⟩
  obtain ⟨γ₀, hγ₀⟩ := WithTop.ne_top_iff_exists.mp (hfin 0)
  obtain ⟨γG, hγG⟩ := WithTop.ne_top_iff_exists.mp hG_fin
  have hγ₀_m := ν.mem_valueGroup_of_eq_coe hγ₀.symm
  let nz := (Finset.Icc 1 G.natDegree).filter fun i ↦ G.coeff i ≠ 0
  have hcf : ∀ i ∈ nz, ν (C (G.coeff i)) ≠ ⊤ := fun i hi ↦
    map_C_ne_top ν (Finset.mem_filter.mp hi).2
  let lowFun : ℕ → Γ := fun i ↦
    if hi : i ∈ nz then (ν (C (G.coeff i))).untop (hcf i hi) + (i - 1) • γ₀ else 0
  obtain ⟨im, him, hmin_le⟩ := Finset.exists_min_image nz lowFun
    ⟨G.natDegree, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩,
      Polynomial.leadingCoeff_ne_zero.mpr fun h0 ↦ hdeg0 (by simp [h0])⟩⟩
  set M : Γ := lowFun im
  have hM_m : M ∈ ν.valueGroup := by
    dsimp only [M, lowFun]; rw [dite_eq_left him]
    exact ν.valueGroup.add_mem
      (ν.mem_valueGroup_of_eq_coe (WithTop.coe_untop _ (hcf im him)).symm)
      (ν.valueGroup.nsmul_mem hγ₀_m (im - 1))
  let B : Γ := max γ₀ (γG - M)
  have hB_m : B ∈ ν.valueGroup := by
    rcases max_choice γ₀ (γG - M) with h | h <;> rw [show B = _ from h]
    · exact hγ₀_m
    · exact ν.valueGroup.sub_mem (ν.mem_valueGroup_of_eq_coe hγG.symm) hM_m
  obtain ⟨b, hb_gt⟩ := hnot_bdd B hB_m; refine ⟨b, fun b' hbb' ↦ ?_⟩
  obtain ⟨γb', hγb'⟩ := WithTop.ne_top_iff_exists.mp (hfin b')
  have hB_lt : B < γb' := WithTop.coe_lt_coe.mp ((hb_gt.trans hbb').trans_eq hγb'.symm)
  have hγ₀_lt : γ₀ < γb' := (le_max_left _ _).trans_lt hB_lt
  have hdiff : ν (C b') = (γ₀ : WithTop Γ) := by
    simpa [sub_zero, hγ₀] using map_C_sub_eq_of_map_X_sub_C_lt ν (b := 0) (b' := b')
      (by rw [← hγ₀, ← hγb', WithTop.coe_lt_coe]; exact hγ₀_lt)
  have htail_gt : ∀ k ∈ Finset.Icc 1 G.natDegree,
      (γG : WithTop Γ) < ν (C ((G.taylor b').coeff k)) + k • ν (X - C b') := by
    intro k hk; rcases Finset.mem_Icc.mp hk with ⟨hk1, _⟩
    refine lt_of_lt_of_le (WithTop.coe_lt_coe.mpr
      (sub_lt_iff_lt_add'.mp ((le_max_right _ _).trans_lt hB_lt))) ?_
    have htc : (G.taylor b').coeff k =
        ∑ i ∈ Finset.range (G.natDegree + 1), (i.choose k : K) * G.coeff i * b' ^ (i - k) := by
      rw [Polynomial.taylor_coeff, Polynomial.hasseDeriv_apply, Polynomial.sum_def,
        ← Polynomial.coe_evalRingHom, map_sum]
      exact (Finset.sum_subset (fun i hi ↦ Finset.mem_range.mpr
          (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp i hi)))
        fun i _ hnot ↦ by simp [Polynomial.notMem_support_iff.mp hnot]).trans
        (Finset.sum_congr rfl fun i _ ↦ by simp [Polynomial.eval_monomial])
    rw [htc, map_sum C]
    obtain ⟨i₀, hi₀, hmin_g⟩ := Finset.exists_min_image (Finset.range (G.natDegree + 1))
      (fun i ↦ ν (C ((i.choose k : K) * G.coeff i * b' ^ (i - k)))) Finset.nonempty_range_add_one
    refine le_trans ?_ (add_le_add_left (ν.map_le_sum fun j hj ↦ hmin_g j hj) _)
    by_cases hki : k ≤ i₀
    · by_cases hci0 : G.coeff i₀ = 0
      · rw [hci0, mul_zero, zero_mul, Polynomial.C_0, ν.map_zero, top_add]; exact le_top
      · have hi_nz : i₀ ∈ nz := Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr
            ⟨hk1.trans hki, Nat.le_of_lt_succ (Finset.mem_range.mp hi₀)⟩, hci0⟩
        set γci := (ν (C (G.coeff i₀))).untop (hcf i₀ hi_nz)
        have hMi : M ≤ γci + (i₀ - 1) • γ₀ := by
          simpa [lowFun, dite_eq_left hi_nz] using hmin_le i₀ hi_nz
        have hbinom : (0 : WithTop Γ) ≤ ν (C (i₀.choose k : K)) := by
          rw [Polynomial.C_eq_natCast]; exact zero_le_map_natCast ν _
        rw [Polynomial.C_mul, Polynomial.C_mul, Polynomial.C_pow, ν.map_mul, ν.map_mul,
          ν.map_pow, (WithTop.coe_untop _ (hcf i₀ hi_nz)).symm, hdiff, ← hγb',
          ← WithTop.coe_nsmul, ← WithTop.coe_nsmul]
        have hineq : M + γb' ≤ γci + (i₀ - k) • γ₀ + k • γb' := by
          have hi_sp : (i₀ - 1) • γ₀ = (i₀ - k) • γ₀ + (k - 1) • γ₀ := by
            rw [← add_nsmul, show i₀ - k + (k - 1) = i₀ - 1 by omega]
          calc M + γb' ≤ (γci + (i₀ - 1) • γ₀) + γb' := add_le_add_left hMi γb'
            _ = γci + ((i₀ - k) • γ₀ + (k - 1) • γ₀) + γb' := by rw [hi_sp]
            _ ≤ γci + ((i₀ - k) • γ₀ + (k - 1) • γb') + γb' := add_le_add_left
                (add_le_add_right (add_le_add_right (nsmul_le_nsmul_right hγ₀_lt.le _) _) _) _
            _ = γci + (i₀ - k) • γ₀ + k • γb' := by
              rw [nsmul_pred_add k (by omega)]; abel
        refine (WithTop.coe_le_coe.mpr hineq).trans ?_
        calc ((γci + (i₀ - k) • γ₀ + k • γb' : Γ) : WithTop Γ)
            = 0 + (γci : WithTop Γ) + ((i₀ - k) • γ₀ : Γ) + (k • γb' : Γ) := by
                rw [zero_add, WithTop.coe_add, WithTop.coe_add]
          _ ≤ _ := add_le_add_left (add_le_add_left (add_le_add_left hbinom _) _) _
    · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hki)]
  have hG_split : G = C ((G.taylor b').coeff 0) +
      ∑ k ∈ Finset.Icc 1 G.natDegree, C ((G.taylor b').coeff k) * (X - C b') ^ k := by
    conv_lhs => rw [← sum_taylor_monomial_eq b' G]
    rw [range_succ_eq_insert_Icc, Finset.sum_insert (by simp), pow_zero, mul_one]
  have hsum_gt : (γG : WithTop Γ) <
      ν (∑ k ∈ Finset.Icc 1 G.natDegree, C ((G.taylor b').coeff k) * (X - C b') ^ k) :=
    ν.map_lt_sum WithTop.coe_ne_top fun k hk ↦ by
      rw [ν.map_mul, ν.map_pow]; exact htail_gt k hk
  have hc0_eq : ν (C ((G.taylor b').coeff 0)) = (γG : WithTop Γ) := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have heq := ν.map_add_eq_of_lt_left (hlt.trans hsum_gt)
      rw [← hG_split, ← hγG] at heq; exact hlt.ne heq.symm
    · have hlt' : (γG : WithTop Γ) < ν G :=
        hG_split ▸ (lt_min hgt hsum_gt).trans_le (ν.map_add _ _)
      rw [← hγG] at hlt'; exact lt_irrefl _ hlt'
  refine (le_antisymm (linearTruncation_le ν b' G) ?_).symm
  rw [linearTruncation_apply, ← hγG, Finset.le_inf_iff]
  intro k hk; rcases eq_or_ne k 0 with rfl | hk0
  · simpa using hc0_eq.ge
  · exact (htail_gt k (Finset.mem_Icc.mpr
      ⟨by omega, Nat.le_of_lt_succ (Finset.mem_range.mp hk)⟩)).le

/-- **Kaplansky's Lemma 8 / Moraes–Novacoski Stabilization (general natural-cast form)**:
if `ν` has rank at most one, `Ψ₁(ν)` is bounded in `ν.valueGroup` with no maximum, and
`ν (C (k : K)) = 0` for `1 ≤ k ≤ G.natDegree`, then `linearTruncation ν b' G = ν G`
eventually. -/
theorem exists_linearTruncation_eq_of_forall_map_C_natCast_eq_zero
    (ν : AddValuation K[X] (WithTop Γ)) (hrank : IsRankAtMostOne ν)
    (hbdd : IsLinearValueSetBounded ν) (hmax : HasNoMaxLinearValue ν) {G : K[X]}
    (hchar : ∀ k : ℕ, 1 ≤ k → k ≤ G.natDegree → ν (C (k : K)) = 0) :
    ∃ b : K, ∀ b' : K, ν (X - C b) ≤ ν (X - C b') → linearTruncation ν b' G = ν G := by
  obtain ⟨b₀, hb₀⟩ :=
    kaplansky_stabilization_core hrank hbdd hmax G.natDegree G le_rfl hchar
  obtain ⟨b, hb⟩ := hmax b₀; exact ⟨b, fun b' hle ↦ (hb₀ b' (hb.trans_le hle)).2⟩

/-- **Kaplansky–Moraes–Novacoski Stabilization below `baseResidueExpChar`**. -/
theorem exists_linearTruncation_eq_of_natDegree_lt_baseResidueExpChar
    (ν : AddValuation K[X] (WithTop Γ)) (hrank : IsRankAtMostOne ν)
    (hbdd : IsLinearValueSetBounded ν) (hmax : HasNoMaxLinearValue ν) {G : K[X]}
    (hdeg : G.natDegree < baseResidueExpChar ν) :
    ∃ b : K, ∀ b' : K, ν (X - C b) ≤ ν (X - C b') → linearTruncation ν b' G = ν G :=
  exists_linearTruncation_eq_of_forall_map_C_natCast_eq_zero ν hrank hbdd hmax fun _ hk1 hkle ↦
    map_C_natCast_eq_zero_of_lt_baseResidueExpChar ν hk1 (lt_of_le_of_lt hkle hdeg)

/-- **Residue characteristic zero Kaplansky Stabilization**: when `baseResidueExpChar ν = 1`,
every polynomial `G : K[X]` (of arbitrary degree) stabilizes. -/
theorem exists_linearTruncation_eq_of_baseResidueExpChar_eq_one
    (ν : AddValuation K[X] (WithTop Γ)) (hrank : IsRankAtMostOne ν)
    (hbdd : IsLinearValueSetBounded ν) (hmax : HasNoMaxLinearValue ν)
    (h1 : baseResidueExpChar ν = 1) (G : K[X]) :
    ∃ b : K, ∀ b' : K, ν (X - C b) ≤ ν (X - C b') → linearTruncation ν b' G = ν G :=
  exists_linearTruncation_eq_of_forall_map_C_natCast_eq_zero ν hrank hbdd hmax fun _ hk1 _ ↦
    map_C_natCast_eq_zero_of_baseResidueExpChar_eq_one ν h1 hk1

/-- Strict-threshold version of Kaplansky stabilization under `IsLinearValueSetBounded`. -/
theorem exists_gt_linearTruncation_eq_of_isLinearValueSetBounded
    (ν : AddValuation K[X] (WithTop Γ)) (hrank : IsRankAtMostOne ν)
    (hbdd : IsLinearValueSetBounded ν) (hmax : HasNoMaxLinearValue ν) {G : K[X]}
    (hdeg : G.natDegree < baseResidueExpChar ν) :
    ∃ b : K, ∀ b' : K, ν (X - C b) < ν (X - C b') → ν G = linearTruncation ν b' G :=
  let ⟨b, hb⟩ := exists_linearTruncation_eq_of_natDegree_lt_baseResidueExpChar ν
    hrank hbdd hmax hdeg
  ⟨b, fun b' hlt ↦ (hb b' hlt.le).symm⟩

/-- Kaplansky stabilization over an `Archimedean` ambient value group `Γ`. -/
theorem exists_gt_linearTruncation_eq_of_archimedean [Archimedean Γ]
    (ν : AddValuation K[X] (WithTop Γ))
    (hbdd : ∃ β : Γ, ∀ a : K, ν (X - C a) ≤ (β : WithTop Γ))
    (hmax : HasNoMaxLinearValue ν) {G : K[X]} (hdeg : G.natDegree < baseResidueExpChar ν) :
    ∃ b : K, ∀ b' : K, ν (X - C b) < ν (X - C b') → ν G = linearTruncation ν b' G :=
  exists_gt_linearTruncation_eq_of_isLinearValueSetBounded ν
    (isRankAtMostOne_of_archimedean ν) (isLinearValueSetBounded_of_archimedean ν hmax hbdd)
    hmax hdeg

/-- **Kaplansky stabilization for finite-valued polynomials**: no boundedness hypothesis on
`Ψ₁(ν)` is required when `ν G ≠ ⊤`. -/
theorem exists_gt_linearTruncation_eq_of_val_ne_top
    (ν : AddValuation K[X] (WithTop Γ)) (hrank : IsRankAtMostOne ν)
    (hmax : HasNoMaxLinearValue ν) {G : K[X]} (hdeg : G.natDegree < baseResidueExpChar ν)
    (hG_fin : ν G ≠ ⊤) :
    ∃ b : K, ∀ b' : K, ν (X - C b) < ν (X - C b') → ν G = linearTruncation ν b' G := by
  by_cases hbdd : IsLinearValueSetBounded ν
  · exact exists_gt_linearTruncation_eq_of_isLinearValueSetBounded ν hrank hbdd hmax hdeg
  · exact exists_gt_linearTruncation_eq_of_not_isLinearValueSetBounded ν
      (map_X_sub_C_ne_top_of_hasNoMaxLinearValue hmax) hbdd hG_fin

/-- **Kaplansky stabilization for Krull valuations**: no boundedness hypothesis required. -/
theorem exists_gt_linearTruncation_eq_of_isKrull
    (ν : AddValuation K[X] (WithTop Γ)) (hv : ν.IsKrull) (hrank : IsRankAtMostOne ν)
    (hmax : HasNoMaxLinearValue ν) {G : K[X]} (hdeg : G.natDegree < baseResidueExpChar ν) :
    ∃ b : K, ∀ b' : K, ν (X - C b) < ν (X - C b') → ν G = linearTruncation ν b' G := by
  by_cases hG0 : G = 0
  · subst hG0; exact ⟨0, fun b' _ ↦ by simp⟩
  · exact exists_gt_linearTruncation_eq_of_val_ne_top ν hrank hmax hdeg
      ((AddValuation.isKrull_iff_forall_ne_top ν).mp hv G hG0)

/-- Equivalent `strictLinearDeficitSet` formulation of Kaplansky stabilization. -/
theorem baseResidueExpChar_le_natDegree_of_mem_strictLinearDeficitSet
    {ν : AddValuation K[X] (WithTop Γ)} (hrank : IsRankAtMostOne ν)
    (hbdd : IsLinearValueSetBounded ν) (hmax : HasNoMaxLinearValue ν) {G : K[X]}
    (hG : G ∈ strictLinearDeficitSet ν) : baseResidueExpChar ν ≤ G.natDegree := by
  by_contra hlt
  obtain ⟨b, hb⟩ := exists_linearTruncation_eq_of_natDegree_lt_baseResidueExpChar ν
    hrank hbdd hmax (Nat.lt_of_not_ge hlt)
  exact (hG b).ne (hb b le_rfl)
end KaplanskyStabilization

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses
private noncomputable def trivialRatVal (Γ : Type*) [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] : AddValuation ℚ (WithTop Γ) :=
  AddValuation.of (fun q : ℚ ↦ if q = 0 then (⊤ : WithTop Γ) else 0) (by simp) (by simp)
    (fun x y ↦ by by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> by_cases hxy : x + y = 0 <;>
      simp [hx, hy, hxy])
    (fun x y ↦ by by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [hx, hy])

private theorem residueExpChar_trivialRatVal : residueExpChar (trivialRatVal ℤ) = 1 := by
  set v := trivialRatVal ℤ
  have : CharZero v.ResidueField := ⟨fun a b hab ↦ by
    by_contra hne
    have ha : (a : ℚ) ∈ v.valuationSubring := zero_le_map_natCast v a
    have hb : (b : ℚ) ∈ v.valuationSubring := zero_le_map_natCast v b
    have hres : IsLocalRing.residue v.valuationSubring ⟨(a : ℚ), ha⟩ =
        IsLocalRing.residue v.valuationSubring ⟨(b : ℚ), hb⟩ := by
      rw [show (⟨(a : ℚ), ha⟩ : v.valuationSubring) = a by ext; simp,
          show (⟨(b : ℚ), hb⟩ : v.valuationSubring) = b by ext; simp,
          map_natCast, map_natCast, hab]
    have hpos := (v.residue_eq_iff ⟨(a : ℚ), ha⟩ ⟨(b : ℚ), hb⟩).mp hres
    change (0 : WithTop ℤ) <
      (if (a : ℚ) - (b : ℚ) = 0 then (⊤ : WithTop ℤ) else 0) at hpos
    rw [ite_eq_right (sub_ne_zero.mpr (Nat.cast_injective.ne hne))] at hpos
    exact lt_irrefl _ hpos⟩
  exact ringExpChar.eq_one _

/-- Non-vacuity and sharpness witness for `IsRankAtMostOne` and `residueExpChar`:
the trivial valuation on `ℚ` has rank `≤ 1` and `residueExpChar = 1` (inherited by its Gauss
extension to `ℚ[X]`), whereas the iterated `linearExtension` on `(ℚ[X])[X]` valued in
`WithTop (ℤ ×ₗ ℤ)` fails `IsRankAtMostOne`. -/
theorem exists_isRankAtMostOne_and_not_isRankAtMostOne :
    (∃ v₀ : AddValuation ℚ (WithTop ℤ), IsRankAtMostOne v₀ ∧ residueExpChar v₀ = 1 ∧
        baseResidueExpChar (linearExtension v₀ 0 0) = 1) ∧
    (∃ w : AddValuation (ℚ[X])[X] (WithTop (ℤ ×ₗ ℤ)), ¬ IsRankAtMostOne w) := by
  have hcomap : (linearExtension (trivialRatVal ℤ) 0 0).comap C = trivialRatVal ℤ := by
    ext q; exact linearExtension_C (trivialRatVal ℤ) 0 0 q
  refine ⟨⟨trivialRatVal ℤ, isRankAtMostOne_of_archimedean _, residueExpChar_trivialRatVal,
    by rw [baseResidueExpChar_eq_of_comap_eq hcomap, residueExpChar_trivialRatVal]⟩, ?_⟩
  let v₁ : AddValuation ℚ[X] (WithTop (ℤ ×ₗ ℤ)) :=
    linearExtension (trivialRatVal (ℤ ×ₗ ℤ)) 0 (toLex ((0 : ℤ), (1 : ℤ)) : ℤ ×ₗ ℤ)
  let w : AddValuation (ℚ[X])[X] (WithTop (ℤ ×ₗ ℤ)) :=
    linearExtension v₁ 0 (toLex ((1 : ℤ), (0 : ℤ)) : ℤ ×ₗ ℤ)
  refine ⟨w, fun harch ↦ ?_⟩
  have h01 : toLex ((0 : ℤ), (1 : ℤ)) ∈ w.valueGroup := by
    refine w.mem_valueGroup_of_eq_coe (a := C (X : ℚ[X])) ?_
    change linearExtension v₁ 0 _ (C X) = _; rw [linearExtension_C]
    simpa using linearExtension_self (trivialRatVal (ℤ ×ₗ ℤ)) 0
      (toLex ((0 : ℤ), (1 : ℤ)) : ℤ ×ₗ ℤ)
  have h10 : toLex ((1 : ℤ), (0 : ℤ)) ∈ w.valueGroup := w.mem_valueGroup_of_eq_coe (a := X)
    (by simpa using linearExtension_self v₁ 0 (toLex ((1 : ℤ), (0 : ℤ)) : ℤ ×ₗ ℤ))
  have : Archimedean w.valueGroup := harch
  obtain ⟨n, hn⟩ := Archimedean.arch (⟨toLex ((1 : ℤ), (0 : ℤ)), h10⟩ : w.valueGroup)
    (Subtype.coe_lt_coe.mp (Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl, zero_lt_one⟩)) :
      (0 : w.valueGroup) < ⟨toLex ((0 : ℤ), (1 : ℤ)), h01⟩)
  have hfst : ∀ m : ℕ, (ofLex (m • toLex ((0 : ℤ), (1 : ℤ)))).1 = 0 := fun m ↦ by
    induction m with | zero => rfl | succ k _ => simp
  exact (Prod.Lex.lt_iff.mpr (Or.inl (by
    rw [AddSubgroup.coe_nsmul, hfst n]; exact zero_lt_one))).not_ge (Subtype.coe_le_coe.mpr hn)
end Witnesses

end PaperLib.AddValuation
