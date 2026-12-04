/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved. Released under Apache 2.0 license
as described in the file LICENSE. Authors: The PaperLib contributors -/
module

public import PaperLib.NumberTheory.Padics.MoritaProduct
public import Mathlib.NumberTheory.GaussSum
public import Mathlib.NumberTheory.MulChar.Duality
public import TauCeti.NumberTheory.Padics.Complex.RootsOfUnity

import PaperLib.NumberTheory.Padics.GrossKoblitz.Formula
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# The Gross–Koblitz Formula and Complex Davenport–Hasse Product

For any prime $p$ and primitive $p$-th root of unity $\zeta \in \mathbb{C}_p$, this module
constructs the unique Gross–Koblitz element $\pi \in \mathbb{C}_p$ satisfying $\pi^{p-1} = -p$ and
$\|\pi - (\zeta - 1)\| < \|\zeta - 1\|$ (strengthened to $\|\pi - (\zeta - 1)\| \le \|\zeta -
1\|^2$), lifts the $p$-adic Teichmüller character `ZMod.teichmullerChar p` to
`PaperLib.PadicComplex.teichmullerChar p : MulChar (ZMod p) ℂ_[p]`, proves the $n = 2$
Davenport–Hasse Gauss-sum product relation `PaperLib.MulChar.davenportHasse_prod_two`, proves the
Gross–Koblitz formula `PaperLib.PadicComplex.grossKoblitz_gaussSum` under standard Lean axioms via
Dwork's splitting series and Boyarsky's functional, supplies base-case evaluations and
hypothesis-sharpness witnesses, and derives the complex Davenport–Hasse product relation
`PaperLib.MulChar.davenportHasse_prod_complex` via `IsAlgClosed.lift` and Morita's multiplication
formula.

## Main declarations

* `PaperLib.PadicComplex.existsUnique_grossKoblitzPi`, `PaperLib.PadicComplex.grossKoblitzPi`,
  `PaperLib.PadicComplex.grossKoblitzPi_spec`, `PaperLib.PadicComplex.grossKoblitzPi_eq`,
  `PaperLib.PadicComplex.grossKoblitzPi_pow`,
  `PaperLib.PadicComplex.norm_grossKoblitzPi_sub_lt`,
  `PaperLib.PadicComplex.norm_grossKoblitzPi_sub_le`,
  `PaperLib.PadicComplex.norm_grossKoblitzPi_eq`,
  `PaperLib.PadicComplex.norm_grossKoblitzPi_eq_norm_sub_one`,
  `PaperLib.PadicComplex.grossKoblitzPi_ne_zero`: existence, uniqueness, defining power/congruence
  bounds, and norm of the Gross–Koblitz uniformizer $\pi \in \mathbb{C}_p$.
* `PaperLib.PadicComplex.teichmullerChar`, `PaperLib.PadicComplex.teichmullerChar_def`,
  `PaperLib.PadicComplex.teichmullerChar_apply`, `PaperLib.PadicComplex.teichmullerChar_zero`,
  `PaperLib.PadicComplex.isUnit_teichmullerChar`,
  `PaperLib.PadicComplex.teichmullerChar_pow_sub_one`,
  `PaperLib.PadicComplex.teichmullerChar_pow_card_sub_one`,
  `PaperLib.PadicComplex.orderOf_teichmullerChar`,
  `PaperLib.PadicComplex.existsUnique_eq_inv_teichmullerChar_pow`: the $\mathbb{C}_p$-valued
  Teichmüller character lift of order $p - 1$ and unique power characterization.
* `PaperLib.MulChar.davenportHasse_prod_two_of_ne`,
  `PaperLib.MulChar.davenportHasse_prod_two_toFinset`,
  `PaperLib.MulChar.davenportHasse_prod_two`,
  `PaperLib.MulChar.not_davenportHasse_prod_two_of_two`: Davenport–Hasse product formula for
  $n = 2$ and $p = 2$ sharpness witness under standard Lean axioms.
* `PaperLib.PadicComplex.fract_intCast_div_sub_one`,
  `PaperLib.PadicComplex.sub_one_mul_fract_intCast_div`,
  `PaperLib.PadicComplex.fract_natCast_div_sub_one`: bridges relating
  `(a.emod ((p - 1 : ℕ) : ℤ)).toNat` and `Int.fract ((a : ℚ) / (p - 1))`.
* `PaperLib.PadicComplex.grossKoblitz_gaussSum`,
  `PaperLib.PadicComplex.grossKoblitz_gaussSum_nat`,
  `PaperLib.PadicComplex.grossKoblitz_gaussSum_of_lt`: the Gross–Koblitz formula (proved under
  standard Lean axioms) and natural-exponent specializations.
* `PaperLib.PadicComplex.grossKoblitz_gaussSum_zero`,
  `PaperLib.PadicComplex.grossKoblitz_gaussSum_two`,
  `PaperLib.PadicComplex.grossKoblitz_gaussSum_three_one`,
  `PaperLib.PadicComplex.not_grossKoblitz_gaussSum_neg_pi`,
  `PaperLib.PadicComplex.not_grossKoblitz_gaussSum_of_one`: base-case evaluations and
  hypothesis-sharpness counterexamples.
* `PaperLib.MulChar.davenportHasse_prod_padicComplex`,
  `PaperLib.MulChar.davenportHasse_prod_complex_toFinset`,
  `PaperLib.MulChar.davenportHasse_prod_complex`,
  `PaperLib.MulChar.not_davenportHasse_prod_complex_of_not_dvd`: Davenport–Hasse product relation
  in $\mathbb{C}_p$ and $\mathbb{C}$ under standard Lean axioms, plus divisibility sharpness
  witness.
-/

public section

namespace PaperLib.PadicComplex

open _root_.PadicComplex

/-! ### 1. Unique Gross–Koblitz Element `π` in `ℂ_[p]` -/

section GrossKoblitzPi

private lemma norm_sub_one_natCast_eq_one (p : ℕ) [Fact p.Prime] :
    ‖((p - 1 : ℕ) : ℂ_[p])‖ = 1 := by
  have hcast :
      ((p - 1 : ℕ) : ℂ_[p]) =
        algebraMap ℚ_[p] ℂ_[p] (((p - 1 : ℕ) : ℤ_[p]) : ℚ_[p]) := by simp
  rw [hcast, norm_algebraMap' ℂ_[p], PadicInt.norm_coe]
  exact PadicInt.norm_natCast_p_sub_one

private lemma norm_sub_le_max_padic {p : ℕ} [Fact p.Prime] {x y : ℂ_[p]} :
    ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max x (-y)).trans (by rw [norm_neg])

private lemma norm_sub_one_eq_one_of_pow_prime_sub_one {p : ℕ} [Fact p.Prime] {ξ : ℂ_[p]}
    (hξ : ξ ^ (p - 1) = 1) (hξ1 : ξ ≠ 1) : ‖ξ - 1‖ = 1 := by
  have hp : p.Prime := Fact.out
  have hnorm_ξ : ‖ξ‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg ξ) (Nat.sub_ne_zero_of_lt hp.one_lt)).mp
      (by rw [← norm_pow, hξ, norm_one])
  have hle : ‖ξ - 1‖ ≤ 1 := norm_sub_le_max_padic.trans (by simp [hnorm_ξ])
  by_contra hne
  have hlt : ‖ξ - 1‖ < 1 := lt_of_le_of_ne hle hne
  rcases eq_or_ne p 2 with rfl | hp2
  · rw [show (2 - 1 : ℕ) = 1 by rfl, pow_one] at hξ; exact hξ1 hξ
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  let δ : ℂ_[p] := ξ - 1
  have hδ_ne : δ ≠ 0 := sub_ne_zero.mpr hξ1
  have hrange : Finset.range (p - 1 + 1) = insert 0 (insert 1 (Finset.Ico 2 p)) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  have hexp : (δ + 1) ^ (p - 1) =
      1 + ((p - 1 : ℕ) : ℂ_[p]) * δ +
        ∑ k ∈ Finset.Ico 2 p, ((p - 1).choose k : ℂ_[p]) * δ ^ k := by
    rw [add_pow, hrange, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_congr rfl fun k _ ↦ by rw [one_pow, mul_one, mul_comm]]
    simp only [pow_zero, Nat.sub_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one,
      pow_one, Nat.choose_one_right]; ring
  have hsum_zero : δ * (((p - 1 : ℕ) : ℂ_[p]) +
      ∑ k ∈ Finset.Ico 2 p, ((p - 1).choose k : ℂ_[p]) * δ ^ (k - 1)) = 0 := by
    have h1 : (δ + 1) ^ (p - 1) = 1 := (show δ + 1 = ξ by simp [δ]) ▸ hξ
    rw [hexp] at h1
    have hfac : ∑ k ∈ Finset.Ico 2 p, ((p - 1).choose k : ℂ_[p]) * δ ^ k =
        δ * ∑ k ∈ Finset.Ico 2 p, ((p - 1).choose k : ℂ_[p]) * δ ^ (k - 1) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k hk ↦ by
        rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel (by rw [Finset.mem_Ico] at hk; omega)]
    rw [mul_add, ← hfac]; linear_combination h1
  have heq_neg : ((p - 1 : ℕ) : ℂ_[p]) =
      -∑ k ∈ Finset.Ico 2 p, ((p - 1).choose k : ℂ_[p]) * δ ^ (k - 1) :=
    eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hsum_zero).resolve_left hδ_ne)
  refine absurd ((?_ : (1 : ℝ) ≤ ‖δ‖).trans_lt hlt) (lt_irrefl 1)
  rw [← norm_sub_one_natCast_eq_one p, heq_neg, norm_neg]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg δ) fun k hk ↦ ?_
  rw [Finset.mem_Ico] at hk
  refine (norm_mul_le _ _).trans ?_
  rw [norm_pow]
  simpa using mul_le_mul (IsUltrametricDist.norm_natCast_le_one ℂ_[p] _)
    (pow_le_of_le_one (norm_nonneg δ) hlt.le (by omega)) (pow_nonneg (norm_nonneg δ) _)
    zero_le_one

private lemma norm_root_of_pow_eq_neg_p {p : ℕ} [Fact p.Prime] {ζ π : ℂ_[p]}
    (hζ : IsPrimitiveRoot ζ p) (hπ : π ^ (p - 1) = -(p : ℂ_[p])) : ‖π‖ = ‖ζ - 1‖ := by
  have hp : p.Prime := Fact.out
  have hpow_eq : ‖π‖ ^ (p - 1) = ‖ζ - 1‖ ^ (p - 1) := by
    rw [← norm_pow, hπ, norm_neg, hζ.norm_sub_one_pow_prime_sub_one]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (Nat.sub_ne_zero_of_lt hp.one_lt)).mp hpow_eq

private lemma norm_sub_eq_of_pow_eq_neg_p_ne {p : ℕ} [Fact p.Prime] {ζ π₁ π₂ : ℂ_[p]}
    (hζ : IsPrimitiveRoot ζ p) (h₁ : π₁ ^ (p - 1) = -(p : ℂ_[p]))
    (h₂ : π₂ ^ (p - 1) = -(p : ℂ_[p])) (hne : π₁ ≠ π₂) : ‖π₁ - π₂‖ = ‖ζ - 1‖ := by
  have hp : p.Prime := Fact.out
  have hπ₁_ne : π₁ ≠ 0 := fun h0 ↦ by
    have hp0 : -(p : ℂ_[p]) = 0 := by rw [← h₁, h0, zero_pow (Nat.sub_ne_zero_of_lt hp.one_lt)]
    exact Nat.cast_ne_zero.mpr hp.ne_zero (neg_eq_zero.mp hp0)
  let ξ := π₂ / π₁
  have hξ_pow : ξ ^ (p - 1) = 1 := by
    dsimp [ξ]; rw [div_pow, h₂, h₁, div_self (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.ne_zero))]
  have hξ_ne : ξ ≠ 1 := fun h1 ↦ hne ((div_eq_one_iff_eq hπ₁_ne).mp h1).symm
  have hsub : π₁ - π₂ = -π₁ * (ξ - 1) := by dsimp [ξ]; field_simp [hπ₁_ne]; ring
  rw [hsub, norm_mul, norm_neg, norm_root_of_pow_eq_neg_p hζ h₁,
    norm_sub_one_eq_one_of_pow_prime_sub_one hξ_pow hξ_ne, mul_one]

private lemma grossKoblitzPi_unique {p : ℕ} [Fact p.Prime] {ζ π₁ π₂ : ℂ_[p]}
    (hζ : IsPrimitiveRoot ζ p)
    (h₁ : π₁ ^ (p - 1) = -(p : ℂ_[p]) ∧ ‖π₁ - (ζ - 1)‖ < ‖ζ - 1‖)
    (h₂ : π₂ ^ (p - 1) = -(p : ℂ_[p]) ∧ ‖π₂ - (ζ - 1)‖ < ‖ζ - 1‖) : π₁ = π₂ := by
  by_contra hne
  have hdiff_lt : ‖π₁ - π₂‖ < ‖ζ - 1‖ := by
    rw [show π₁ - π₂ = (π₁ - (ζ - 1)) - (π₂ - (ζ - 1)) by ring]
    exact norm_sub_le_max_padic.trans_lt (max_lt h₁.2 h₂.2)
  exact hdiff_lt.ne (norm_sub_eq_of_pow_eq_neg_p_ne hζ h₁.1 h₂.1 hne)

/-- **Existence and uniqueness of the Gross–Koblitz element** `π ∈ ℂ_[p]`: for any prime `p` and
primitive `p`-th root of unity `ζ ∈ ℂ_[p]`, there is a unique `π : ℂ_[p]` satisfying
`π ^ (p - 1) = -(p : ℂ_[p])` and `‖π - (ζ - 1)‖ < ‖ζ - 1‖`. -/
theorem existsUnique_grossKoblitzPi {p : ℕ} [Fact p.Prime] {ζ : ℂ_[p]}
    (hζ : IsPrimitiveRoot ζ p) :
    ∃! π : ℂ_[p], π ^ (p - 1) = -(p : ℂ_[p]) ∧ ‖π - (ζ - 1)‖ < ‖ζ - 1‖ := by
  have hu_pos : 0 < ‖ζ - 1‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (hζ.ne_one (Fact.out : p.Prime).one_lt))
  have hlt : ‖dworkUniformizer hζ - (ζ - 1)‖ < ‖ζ - 1‖ :=
    (norm_dworkUniformizer_sub_le hζ).trans_lt (by
      simpa [sq] using (mul_lt_iff_lt_one_left hu_pos).mpr hζ.norm_sub_one_padicComplex_lt_one)
  exact ⟨dworkUniformizer hζ, ⟨dworkUniformizer_pow_sub_one hζ, hlt⟩,
    fun π' hπ' ↦ grossKoblitzPi_unique hζ hπ' ⟨dworkUniformizer_pow_sub_one hζ, hlt⟩⟩

/-- The canonical Gross–Koblitz element `π ∈ ℂ_[p]` associated to a primitive `p`-th root of unity
`ζ ∈ ℂ_[p]`, uniquely characterized by `π ^ (p - 1) = -p` and `‖π - (ζ - 1)‖ < ‖ζ - 1‖`. -/
noncomputable def grossKoblitzPi {p : ℕ} [Fact p.Prime] {ζ : ℂ_[p]}
    (hζ : IsPrimitiveRoot ζ p) : ℂ_[p] :=
  Classical.choose (existsUnique_grossKoblitzPi hζ).exists

/-- Specification of `PadicComplex.grossKoblitzPi`: `π ^ (p - 1) = -(p : ℂ_[p])` and
`‖π - (ζ - 1)‖ < ‖ζ - 1‖`. -/
theorem grossKoblitzPi_spec {p : ℕ} [Fact p.Prime] {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ p) :
    grossKoblitzPi hζ ^ (p - 1) = -(p : ℂ_[p]) ∧ ‖grossKoblitzPi hζ - (ζ - 1)‖ < ‖ζ - 1‖ :=
  Classical.choose_spec (existsUnique_grossKoblitzPi hζ).exists

/-- Uniqueness characterization of `PadicComplex.grossKoblitzPi`: any `π : ℂ_[p]` satisfying
`π ^ (p - 1) = -(p : ℂ_[p])` and `‖π - (ζ - 1)‖ < ‖ζ - 1‖` equals `grossKoblitzPi hζ`. -/
theorem grossKoblitzPi_eq {p : ℕ} [Fact p.Prime] {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ p)
    {π : ℂ_[p]} (hpow : π ^ (p - 1) = -(p : ℂ_[p])) (hlt : ‖π - (ζ - 1)‖ < ‖ζ - 1‖) :
    π = grossKoblitzPi hζ :=
  grossKoblitzPi_unique hζ ⟨hpow, hlt⟩ (grossKoblitzPi_spec hζ)

/-- Power relation `(grossKoblitzPi hζ) ^ (p - 1) = -(p : ℂ_[p])`. -/
theorem grossKoblitzPi_pow {p : ℕ} [Fact p.Prime] {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ p) :
    grossKoblitzPi hζ ^ (p - 1) = -(p : ℂ_[p]) :=
  (grossKoblitzPi_spec hζ).1

/-- Strict distance bound `‖grossKoblitzPi hζ - (ζ - 1)‖ < ‖ζ - 1‖`. -/
theorem norm_grossKoblitzPi_sub_lt {p : ℕ} [Fact p.Prime] {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ p) :
    ‖grossKoblitzPi hζ - (ζ - 1)‖ < ‖ζ - 1‖ :=
  (grossKoblitzPi_spec hζ).2

/-- Quadratic Gross–Koblitz congruence bound `‖grossKoblitzPi hζ - (ζ - 1)‖ ≤ ‖ζ - 1‖ ^ 2`. -/
theorem norm_grossKoblitzPi_sub_le {p : ℕ} [Fact p.Prime] {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ p) :
    ‖grossKoblitzPi hζ - (ζ - 1)‖ ≤ ‖ζ - 1‖ ^ 2 := by
  have hu_pos : 0 < ‖ζ - 1‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (hζ.ne_one (Fact.out : p.Prime).one_lt))
  have hlt : ‖dworkUniformizer hζ - (ζ - 1)‖ < ‖ζ - 1‖ :=
    (norm_dworkUniformizer_sub_le hζ).trans_lt (by
      simpa [sq] using (mul_lt_iff_lt_one_left hu_pos).mpr hζ.norm_sub_one_padicComplex_lt_one)
  rw [← grossKoblitzPi_eq hζ (dworkUniformizer_pow_sub_one hζ) hlt]
  exact norm_dworkUniformizer_sub_le hζ

private lemma grossKoblitzPi_eq_dworkUniformizer {p : ℕ} [Fact p.Prime] {ζ : ℂ_[p]}
    (hζ : IsPrimitiveRoot ζ p) : grossKoblitzPi hζ = dworkUniformizer hζ :=
  eq_dworkUniformizer_of_isDworkUniformizer hζ
    (isDworkUniformizer_iff.mpr
      ⟨by rw [grossKoblitzPi_pow hζ, neg_add_cancel], norm_grossKoblitzPi_sub_le hζ⟩)

/-- Exact norm of `PadicComplex.grossKoblitzPi hζ` equals `‖ζ - 1‖`. -/
theorem norm_grossKoblitzPi_eq_norm_sub_one {p : ℕ} [Fact p.Prime] {ζ : ℂ_[p]}
    (hζ : IsPrimitiveRoot ζ p) : ‖grossKoblitzPi hζ‖ = ‖ζ - 1‖ :=
  norm_root_of_pow_eq_neg_p hζ (grossKoblitzPi_pow hζ)

/-- Exact norm of `PadicComplex.grossKoblitzPi hζ` is `p ^ (-1 / (p - 1))`. -/
theorem norm_grossKoblitzPi_eq {p : ℕ} [Fact p.Prime] {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ p) :
    ‖grossKoblitzPi hζ‖ = (p : ℝ) ^ (-1 / ((p : ℝ) - 1)) :=
  (norm_grossKoblitzPi_eq_norm_sub_one hζ).trans hζ.norm_sub_one_padicComplex

/-- `PadicComplex.grossKoblitzPi hζ` is nonzero. -/
theorem grossKoblitzPi_ne_zero {p : ℕ} [Fact p.Prime] {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ p) :
    grossKoblitzPi hζ ≠ 0 := by
  rw [← norm_pos_iff, norm_grossKoblitzPi_eq_norm_sub_one]
  exact norm_pos_iff.mpr (sub_ne_zero.mpr (hζ.ne_one (Fact.out : p.Prime).one_lt))

end GrossKoblitzPi

/-! ### 2. The `ℂ_[p]`-Valued Teichmüller Character Lift -/

section TeichmullerChar

/-- The `ℂ_[p]`-valued Teichmüller multiplicative character `MulChar (ZMod p) ℂ_[p]`, obtained by
post-composing `ZMod.teichmullerChar p` with the canonical ring embedding `ℤ_[p] →+* ℂ_[p]`. -/
noncomputable def teichmullerChar (p : ℕ) [Fact p.Prime] : MulChar (ZMod p) ℂ_[p] :=
  (ZMod.teichmullerChar p).ringHomComp ((algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom)

/-- Definitional unfolding of `PadicComplex.teichmullerChar`. -/
theorem teichmullerChar_def (p : ℕ) [Fact p.Prime] :
    teichmullerChar p =
      (ZMod.teichmullerChar p).ringHomComp
        ((algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom) := by
  rfl

/-- Pointwise evaluation of `PadicComplex.teichmullerChar p`. -/
@[simp, grind =]
theorem teichmullerChar_apply (p : ℕ) [Fact p.Prime] (a : ZMod p) :
    teichmullerChar p a = (((ZMod.teichmullerChar p a : ℤ_[p]) : ℚ_[p]) : ℂ_[p]) := by
  rfl

/-- `PadicComplex.teichmullerChar p` vanishes at `0 : ZMod p`. -/
theorem teichmullerChar_zero (p : ℕ) [Fact p.Prime] : teichmullerChar p 0 = 0 :=
  MulChar.map_zero _

/-- For every nonzero `a : ZMod p`, `PadicComplex.teichmullerChar p a` is a unit in `ℂ_[p]`. -/
theorem isUnit_teichmullerChar {p : ℕ} [Fact p.Prime] {a : ZMod p} (ha : a ≠ 0) :
    IsUnit (teichmullerChar p a) := by
  have hne : (ZMod.teichmullerChar p a : ℤ_[p]) ≠ 0 := (ZMod.isUnit_teichmullerChar ha).ne_zero
  rw [teichmullerChar_apply]
  refine isUnit_iff_ne_zero.mpr ?_
  change algebraMap ℚ_[p] ℂ_[p] (ZMod.teichmullerChar p a : ℚ_[p]) ≠ 0
  rw [map_ne_zero_iff _ (algebraMap ℚ_[p] ℂ_[p]).injective]
  exact PadicInt.coe_ne_zero.mpr hne

/-- For every nonzero `a : ZMod p`, `(teichmullerChar p a) ^ (p - 1) = 1` in `ℂ_[p]`. -/
theorem teichmullerChar_pow_sub_one {p : ℕ} [Fact p.Prime] {a : ZMod p} (ha : a ≠ 0) :
    teichmullerChar p a ^ (p - 1) = 1 := by
  rw [teichmullerChar_def, MulChar.ringHomComp_apply, ← map_pow,
    ZMod.teichmullerChar_pow_sub_one ha, map_one]

/-- In `MulChar (ZMod p) ℂ_[p]`, `(teichmullerChar p) ^ (p - 1) = 1`. -/
theorem teichmullerChar_pow_card_sub_one (p : ℕ) [Fact p.Prime] :
    teichmullerChar p ^ (p - 1) = 1 := by
  ext u; rw [MulChar.pow_apply_coe, MulChar.one_apply_coe, teichmullerChar_pow_sub_one u.ne_zero]

/-- `PadicComplex.teichmullerChar p` has exact multiplicative order `p - 1`. -/
theorem orderOf_teichmullerChar (p : ℕ) [Fact p.Prime] :
    orderOf (teichmullerChar p) = p - 1 := by
  rw [teichmullerChar_def]
  have hinj_ring : Function.Injective ((algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom) :=
    fun _ _ h ↦ PadicInt.ext ((algebraMap ℚ_[p] ℂ_[p]).injective h)
  change orderOf (MulChar.ringHomCompHom (R := ZMod p)
    ((algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom) (ZMod.teichmullerChar p)) = p - 1
  rw [orderOf_injective _ (MulChar.injective_ringHomComp hinj_ring) _, ZMod.orderOf_teichmullerChar]

private lemma isPrimitiveRoot_teichmullerChar_gen {p : ℕ} [Fact p.Prime] {g : (ZMod p)ˣ}
    (hg : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g) :
    IsPrimitiveRoot (teichmullerChar p (g : ZMod p)) (p - 1) := by
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨teichmullerChar_pow_sub_one g.ne_zero, fun l hl ↦ ?_⟩
  rw [← orderOf_teichmullerChar p]
  refine orderOf_dvd_of_pow_eq_one ((MulChar.eq_iff hg _ _).mpr ?_)
  rw [MulChar.pow_apply_coe, hl, MulChar.one_apply_coe]

/-- Every multiplicative character `χ : MulChar (ZMod p) ℂ_[p]` equals
`(teichmullerChar p)⁻¹ ^ r` for a unique natural number `r < p - 1`. -/
theorem existsUnique_eq_inv_teichmullerChar_pow {p : ℕ} [Fact p.Prime]
    (χ : MulChar (ZMod p) ℂ_[p]) :
    ∃! r : ℕ, r < p - 1 ∧ χ = (teichmullerChar p)⁻¹ ^ r := by
  have hp : p.Prime := Fact.out
  have : NeZero (p - 1) := ⟨Nat.sub_ne_zero_of_lt hp.one_lt⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hω_inv : IsPrimitiveRoot ((teichmullerChar p)⁻¹ (g : ZMod p)) (p - 1) := by
    rw [MulChar.inv_apply_eq_inv']; exact (isPrimitiveRoot_teichmullerChar_gen hg).inv
  have hpow : χ (g : ZMod p) ^ (p - 1) = 1 := by
    have hcard : (χ ^ Fintype.card (ZMod p)ˣ) (g : ZMod p) = 1 := by
      rw [MulChar.pow_card_eq_one, MulChar.one_apply_coe]
    simpa only [ZMod.card_units_eq_totient, Nat.totient_prime hp, MulChar.pow_apply_coe] using hcard
  obtain ⟨r, hr, hr_eq⟩ := hω_inv.eq_pow_of_pow_eq_one hpow
  have hχ : χ = (teichmullerChar p)⁻¹ ^ r := (MulChar.eq_iff hg _ _).mpr (by
    rw [MulChar.pow_apply_coe, hr_eq])
  refine ⟨r, ⟨hr, hχ⟩, fun r' ⟨hr', hχ'⟩ ↦ ?_⟩
  have hord : orderOf (teichmullerChar p)⁻¹ = p - 1 := by
    rw [orderOf_inv, orderOf_teichmullerChar]
  have hmod : r' ≡ r [MOD p - 1] := by
    rw [← hord, ← pow_eq_pow_iff_modEq]
    exact hχ'.symm.trans hχ
  simpa [Nat.ModEq, Nat.mod_eq_of_lt hr', Nat.mod_eq_of_lt hr] using hmod

end TeichmullerChar

end PaperLib.PadicComplex

/-! ### 3. Davenport–Hasse Formula for `n = 2` (Standard Lean Axioms) -/

namespace PaperLib.MulChar

open _root_.MulChar

section DavenportHasseTwo

private lemma ringHom_gaussSum {R S T : Type*} [CommRing R] [Fintype R] [CommRing S] [CommRing T]
    (f : S →+* T) (χ : MulChar R S) (ψ : AddChar R S) :
    f (gaussSum χ ψ) = gaussSum (χ.ringHomComp f) (f.toMonoidHom.compAddChar ψ) := by
  simp only [gaussSum, map_sum, map_mul, ringHomComp_apply, MonoidHom.coe_compAddChar,
    RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, Function.comp_apply]

private lemma compAddChar_zmodChar {n : ℕ} [NeZero n] {S T : Type*} [CommRing S] [CommRing T]
    (f : S →+* T) {ζ : S} (hζ : ζ ^ n = 1) :
    f.toMonoidHom.compAddChar (AddChar.zmodChar n hζ) =
      AddChar.zmodChar n (show f ζ ^ n = 1 by rw [← map_pow, hζ, map_one]) := by
  ext a
  simp only [MonoidHom.coe_compAddChar, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
    Function.comp_apply, AddChar.zmodChar_apply, map_pow]

private lemma two_ne_zero_zmod {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  have hp : p.Prime := Fact.out
  intro h0
  rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) from by norm_cast, ZMod.natCast_eq_zero_iff] at h0
  exact hp2 ((Nat.dvd_prime Nat.prime_two).mp h0 |>.resolve_left hp.ne_one)

private lemma quadraticChar_ringHomComp_ne_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {F' : Type*} [Field F'] (h2 : (2 : F') ≠ 0) :
    (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom F') ≠ 1 := by
  obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one' (F := ZMod p) (by rwa [ZMod.ringChar_zmod_n])
  intro heq
  have h1 := DFunLike.congr_fun heq (a : ZMod p)
  rw [ringHomComp_apply, ha, map_neg, map_one, one_apply_coe] at h1
  exact h2 (by linear_combination -h1)

private lemma quadraticChar_ringHomComp_sq {p : ℕ} [Fact p.Prime] (F' : Type*) [Field F'] :
    ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom F')) ^ 2 = 1 := by
  ext u
  rw [MulChar.pow_apply_coe, MulChar.one_apply_coe, MulChar.ringHomComp_apply, ← map_pow,
    ← MulChar.pow_apply_coe, (quadraticChar_isQuadratic (ZMod p)).sq_eq_one,
    MulChar.one_apply_coe, map_one]

private lemma two_torsion_toFinset_eq_pair {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {F' : Type*} [Field F'] [DecidableEq (MulChar (ZMod p) F')] (h2 : (2 : F') ≠ 0) :
    let φ : MulChar (ZMod p) F' := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom F')
    (Set.toFinite {χ : MulChar (ZMod p) F' | χ ^ 2 = 1}).toFinset = ({1, φ} : Finset _) := by
  intro φ
  have hφ_ne : φ ≠ 1 := quadraticChar_ringHomComp_ne_one hp2 h2
  have hφ_sq : φ ^ 2 = 1 := quadraticChar_ringHomComp_sq F'
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hφg : φ (g : ZMod p) = -1 := by
    have hgsq : φ (g : ZMod p) ^ 2 = 1 := by rw [← pow_apply_coe, hφ_sq, one_apply_coe]
    refine (sq_eq_one_iff.mp hgsq).resolve_left fun h1 ↦ hφ_ne ?_
    exact (MulChar.eq_iff hg φ 1).mpr (by rw [h1, MulChar.one_apply_coe])
  ext χ
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun hχ ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> [exact one_pow 2; exact hφ_sq]⟩
  have hgsq : χ (g : ZMod p) ^ 2 = 1 := by rw [← pow_apply_coe, hχ, one_apply_coe]
  rcases sq_eq_one_iff.mp hgsq with h1 | h1
  · exact Or.inl ((MulChar.eq_iff hg χ 1).mpr (by rw [h1, MulChar.one_apply_coe]))
  · exact Or.inr ((MulChar.eq_iff hg χ φ).mpr (by rw [h1, hφg]))

private lemma jacobiSum_self_eq_mul_quadraticChar {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {F' : Type*} [Field F'] {ψ : MulChar (ZMod p) F'} (hψ : ψ ≠ 1) :
    jacobiSum ψ ψ =
      ψ ((2 : ZMod p) ^ (-2 : ℤ)) *
        jacobiSum ψ ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom F')) := by
  let φ : MulChar (ZMod p) F' := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom F')
  have h2z : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp2
  have h4z : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = (2 : ZMod p) * 2 by ring]; exact mul_ne_zero h2z h2z
  have hchar : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  let e : ZMod p ≃ ZMod p :=
    { toFun := fun x ↦ 2 * x - 1
      invFun := fun y ↦ (y + 1) * (2 : ZMod p)⁻¹
      left_inv := fun x ↦ by
        dsimp only
        rw [sub_add_cancel, mul_comm 2 x, mul_assoc, mul_inv_cancel₀ h2z, mul_one]
      right_inv := fun y ↦ by
        dsimp only
        rw [show 2 * ((y + 1) * (2 : ZMod p)⁻¹) = (y + 1) * (2 * (2 : ZMod p)⁻¹) by ring,
          mul_inv_cancel₀ h2z, mul_one, add_sub_cancel_right] }
  have hiff (c x : ZMod p) : x * (1 - x) = c ↔ (e x) ^ 2 = 1 - 4 * c := by
    dsimp [e]
    exact ⟨fun h ↦ by linear_combination -4 * h, fun h ↦ sub_eq_zero.mp
      ((mul_eq_zero.mp (by linear_combination -h : 4 * (x * (1 - x) - c) = 0)).resolve_left h4z)⟩
  have hcard_eq (c : ZMod p) :
      ((Finset.univ.filter (fun x : ZMod p ↦ x * (1 - x) = c)).card : F') = φ (1 - 4 * c) + 1 := by
    have hbij : (Finset.univ.filter (fun x : ZMod p ↦ x * (1 - x) = c)).card =
        ({y : ZMod p | y ^ 2 = 1 - 4 * c}.toFinset).card := Finset.card_bij (fun x _ ↦ e x)
      (fun _ hx ↦ Set.mem_toFinset.mpr ((hiff c _).mp (Finset.mem_filter.mp hx).2))
      (fun _ _ _ _ h ↦ e.injective h)
      (fun y hy ↦ ⟨e.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff c _).mpr (by
        simpa only [Equiv.apply_symm_apply] using Set.mem_ofPred_eq.mp (Set.mem_toFinset.mp hy))⟩,
        e.apply_symm_apply y⟩)
    simpa only [φ, Int.cast_natCast, Int.cast_add, Int.cast_one, ringHomComp_apply,
      Int.coe_castRingHom] using congrArg (Int.cast : ℤ → F')
        (by rw [hbij]; exact quadraticChar_card_sqrts hchar (1 - 4 * c) :
          ((Finset.univ.filter (fun x : ZMod p ↦ x * (1 - x) = c)).card : ℤ) =
            quadraticChar (ZMod p) (1 - 4 * c) + 1)
  have hj_fib : jacobiSum ψ ψ =
      ∑ c : ZMod p, (Finset.univ.filter (fun x : ZMod p ↦ x * (1 - x) = c)).card • ψ c := by
    rw [jacobiSum, Finset.sum_congr rfl fun x _ ↦ (map_mul ψ x (1 - x)).symm,
      ← Finset.sum_fiberwise Finset.univ (fun x : ZMod p ↦ x * (1 - x)) (fun x ↦ ψ (x * (1 - x)))]
    exact Finset.sum_congr rfl fun c _ ↦ by
      rw [Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2], Finset.sum_const]
  rw [hj_fib, Finset.sum_congr rfl fun c _ ↦ by rw [nsmul_eq_mul, hcard_eq c],
    show ∑ c : ZMod p, (φ (1 - 4 * c) + 1) * ψ c =
        (∑ c : ZMod p, ψ c * φ (1 - 4 * c)) + ∑ c : ZMod p, ψ c from by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun c _ ↦ by ring,
    MulChar.sum_eq_zero_of_ne_one hψ, add_zero]
  have hreindex :
      ∑ c : ZMod p, ψ c * φ (1 - 4 * c) = ∑ u : ZMod p, ψ ((4 : ZMod p)⁻¹ * u) * φ (1 - u) := by
    rw [← Equiv.sum_comp (Equiv.mulLeft₀ (4 : ZMod p) h4z)
      (fun u : ZMod p ↦ ψ ((4 : ZMod p)⁻¹ * u) * φ (1 - u))]
    exact Finset.sum_congr rfl fun c _ ↦ by
      simp only [Equiv.mulLeft₀_apply, ← mul_assoc, inv_mul_cancel₀ h4z, one_mul]
  rw [hreindex, show (4 : ZMod p)⁻¹ = (2 : ZMod p) ^ (-2 : ℤ) by
    rw [zpow_neg, show (2 : ZMod p) ^ (2 : ℤ) = 4 by norm_num], jacobiSum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ ↦ by rw [map_mul, mul_assoc]

private lemma davenportHasse_prod_two_of_ne_aux {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {F' : Type*} [Field F'] (hF' : (p : F') ≠ 0) (h2 : (2 : F') ≠ 0)
    (ψ : MulChar (ZMod p) F') {ζ : F'} (hζ : IsPrimitiveRoot ζ p) :
    let T := (Set.toFinite {χ : MulChar (ZMod p) F' | χ ^ 2 = 1}).toFinset
    ∏ χ ∈ T, gaussSum (χ * ψ) (AddChar.zmodChar p hζ.pow_eq_one) =
      -gaussSum (ψ ^ 2) (AddChar.zmodChar p hζ.pow_eq_one) * ψ ((2 : ZMod p) ^ (-2 : ℤ)) *
        ∏ χ ∈ T, gaussSum χ (AddChar.zmodChar p hζ.pow_eq_one) := by
  classical
  intro T
  let φ : MulChar (ZMod p) F' := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom F')
  have hφ_ne : φ ≠ 1 := quadraticChar_ringHomComp_ne_one hp2 h2
  have hφ_sq : φ ^ 2 = 1 := quadraticChar_ringHomComp_sq F'
  have hT_eq : T = {1, φ} := two_torsion_toFinset_eq_pair hp2 h2
  let addψ : AddChar (ZMod p) F' := AddChar.zmodChar p hζ.pow_eq_one
  have hadd_prim : addψ.IsPrimitive := AddChar.zmodChar_primitive_of_primitive_root p hζ
  have hadd_ne : addψ ≠ 1 := fun h1 ↦ hadd_prim one_ne_zero (by simp [h1])
  have hg1 : gaussSum (1 : MulChar (ZMod p) F') addψ = -1 := gaussSum_one_left hadd_ne
  rw [hT_eq, Finset.prod_pair hφ_ne.symm, Finset.prod_pair hφ_ne.symm, one_mul, hg1]
  by_cases hψ1 : ψ = 1
  · subst hψ1
    rw [mul_one, one_pow,
      MulChar.one_apply (isUnit_iff_ne_zero.mpr (zpow_ne_zero _ (two_ne_zero_zmod hp2))), hg1]
    ring
  by_cases hψφ : ψ = φ
  · subst hψφ
    have h4z : φ ((2 : ZMod p) ^ (-2 : ℤ)) = 1 := by
      rw [zpow_neg, zpow_ofNat, ← inv_pow, pow_two, map_mul, ← pow_two,
        ← pow_apply' _ two_ne_zero, hφ_sq, MulChar.one_apply (two_ne_zero_zmod hp2).isUnit.inv]
    rw [hφ_sq, show φ * φ = 1 by rw [← pow_two, hφ_sq], hg1, h4z]
    ring
  have hψ2_ne : ψ ^ 2 ≠ 1 := fun hsq ↦ by
    have hmem : ψ ∈ T := (Set.Finite.mem_toFinset _).mpr hsq
    rw [hT_eq, Finset.mem_insert, Finset.mem_singleton] at hmem
    exact hmem.elim hψ1 hψφ
  have hφψ_ne : ψ * φ ≠ 1 := fun hmul ↦ hψφ <| by
    calc ψ = (ψ * φ) * φ := by rw [mul_assoc, ← pow_two, hφ_sq, mul_one]
      _ = φ := by rw [hmul, one_mul]
  have hj1 : gaussSum (ψ ^ 2) addψ * jacobiSum ψ ψ = gaussSum ψ addψ * gaussSum ψ addψ := by
    simpa only [pow_two] using jacobiSum_mul_nontrivial (by simpa [pow_two] using hψ2_ne) addψ
  have hj2 : gaussSum (ψ * φ) addψ * jacobiSum ψ φ = gaussSum ψ addψ * gaussSum φ addψ :=
    jacobiSum_mul_nontrivial hφψ_ne addψ
  refine mul_left_cancel₀ (gaussSum_ne_zero_of_nontrivial (by rwa [ZMod.card]) hψ1 hadd_prim) ?_
  calc gaussSum ψ addψ * (gaussSum ψ addψ * gaussSum (φ * ψ) addψ)
      = (gaussSum ψ addψ * gaussSum ψ addψ) * gaussSum (ψ * φ) addψ := by
          rw [mul_comm φ ψ]; ring
    _ = gaussSum (ψ ^ 2) addψ * ψ ((2 : ZMod p) ^ (-2 : ℤ)) *
          (gaussSum (ψ * φ) addψ * jacobiSum ψ φ) := by
          rw [← hj1, jacobiSum_self_eq_mul_quadraticChar hp2 hψ1]; ring
    _ = gaussSum ψ addψ *
          (-gaussSum (ψ ^ 2) addψ * ψ ((2 : ZMod p) ^ (-2 : ℤ)) * (-1 * gaussSum φ addψ)) := by
          rw [hj2]; ring

/-- **$n = 2$ Davenport–Hasse Gauss-sum product formula** (under standard Lean axioms) over any
field `F'` in which `2 ≠ 0` and `p ≠ 0`, for any odd prime `p`. -/
theorem davenportHasse_prod_two_of_ne {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {F' : Type*} [Field F'] (hF' : (p : F') ≠ 0) (h2 : (2 : F') ≠ 0)
    [Fintype (MulChar (ZMod p) F')]
    [DecidablePred (fun χ : MulChar (ZMod p) F' ↦ χ ^ 2 = 1)]
    (ψ : MulChar (ZMod p) F') {ζ : F'} (hζ : IsPrimitiveRoot ζ p) :
    ∏ χ ∈ Finset.univ.filter (fun χ : MulChar (ZMod p) F' ↦ χ ^ 2 = 1),
        gaussSum (χ * ψ) (AddChar.zmodChar p hζ.pow_eq_one) =
      -gaussSum (ψ ^ 2) (AddChar.zmodChar p hζ.pow_eq_one) * ψ ((2 : ZMod p) ^ (-2 : ℤ)) *
        ∏ χ ∈ Finset.univ.filter (fun χ : MulChar (ZMod p) F' ↦ χ ^ 2 = 1),
          gaussSum χ (AddChar.zmodChar p hζ.pow_eq_one) := by
  have hfilt :
      Finset.univ.filter (fun χ : MulChar (ZMod p) F' ↦ χ ^ 2 = 1) =
        (Set.toFinite {χ : MulChar (ZMod p) F' | χ ^ 2 = 1}).toFinset := by
    ext χ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.Finite.mem_toFinset]; rfl
  rw [hfilt]
  exact davenportHasse_prod_two_of_ne_aux hp2 hF' h2 ψ hζ

/-- **$n = 2$ Davenport–Hasse Gauss-sum product formula (under standard Lean axioms)** over `ℂ`
(`Set.Finite.toFinset` form, requiring no `Fintype` or `DecidablePred` instance on
`MulChar (ZMod p) ℂ`). -/
theorem davenportHasse_prod_two_toFinset {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (ψ : MulChar (ZMod p) ℂ) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) :
    ∏ χ ∈ (Set.toFinite {χ : MulChar (ZMod p) ℂ | χ ^ 2 = 1}).toFinset,
        gaussSum (χ * ψ) (AddChar.zmodChar p hζ.pow_eq_one) =
      -gaussSum (ψ ^ 2) (AddChar.zmodChar p hζ.pow_eq_one) * ψ ((2 : ZMod p) ^ (-2 : ℤ)) *
        ∏ χ ∈ (Set.toFinite {χ : MulChar (ZMod p) ℂ | χ ^ 2 = 1}).toFinset,
          gaussSum χ (AddChar.zmodChar p hζ.pow_eq_one) :=
  davenportHasse_prod_two_of_ne_aux hp2
    (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) (by norm_num) ψ hζ

/-- **$n = 2$ Davenport–Hasse Gauss-sum product formula (under standard Lean axioms)** over `ℂ` for
any odd prime `p`. -/
theorem davenportHasse_prod_two {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    [Fintype (MulChar (ZMod p) ℂ)]
    [DecidablePred (fun χ : MulChar (ZMod p) ℂ ↦ χ ^ 2 = 1)]
    (ψ : MulChar (ZMod p) ℂ) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) :
    ∏ χ ∈ Finset.univ.filter (fun χ : MulChar (ZMod p) ℂ ↦ χ ^ 2 = 1),
        gaussSum (χ * ψ) (AddChar.zmodChar p hζ.pow_eq_one) =
      -gaussSum (ψ ^ 2) (AddChar.zmodChar p hζ.pow_eq_one) * ψ ((2 : ZMod p) ^ (-2 : ℤ)) *
        ∏ χ ∈ Finset.univ.filter (fun χ : MulChar (ZMod p) ℂ ↦ χ ^ 2 = 1),
          gaussSum χ (AddChar.zmodChar p hζ.pow_eq_one) :=
  davenportHasse_prod_two_of_ne hp2
    (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) (by norm_num) ψ hζ

/-- Sharpness of `p ≠ 2` in `MulChar.davenportHasse_prod_two`: at `p = 2` and `ψ = 1`, the LHS
equals `-1` while the RHS vanishes because `(2 : ZMod 2) = 0`. -/
theorem not_davenportHasse_prod_two_of_two :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    ∃ (ψ : MulChar (ZMod 2) ℂ) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 2),
      ∏ χ ∈ (Set.toFinite {χ : MulChar (ZMod 2) ℂ | χ ^ 2 = 1}).toFinset,
          gaussSum (χ * ψ) (AddChar.zmodChar 2 hζ.pow_eq_one) ≠
        -gaussSum (ψ ^ 2) (AddChar.zmodChar 2 hζ.pow_eq_one) * ψ ((2 : ZMod 2) ^ (-2 : ℤ)) *
          ∏ χ ∈ (Set.toFinite {χ : MulChar (ZMod 2) ℂ | χ ^ 2 = 1}).toFinset,
            gaussSum χ (AddChar.zmodChar 2 hζ.pow_eq_one) := by
  classical
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hζ : IsPrimitiveRoot (-1 : ℂ) 2 := IsPrimitiveRoot.neg_one 0 two_ne_zero.symm
  refine ⟨1, -1, hζ, ?_⟩
  have hset : (Set.toFinite {χ : MulChar (ZMod 2) ℂ | χ ^ 2 = 1}).toFinset = {1} := by
    ext χ
    rw [Set.Finite.mem_toFinset, Finset.mem_singleton]
    refine ⟨fun _ ↦ MulChar.ext fun u ↦ ?_, fun h ↦ by rw [Set.mem_ofPred_eq, h, one_pow]⟩
    have hu : u = 1 := Subsingleton.elim u 1
    rw [hu, Units.val_one, MulChar.map_one, MulChar.map_one]
  have hadd_ne : AddChar.zmodChar 2 hζ.pow_eq_one ≠ 1 := fun h1 ↦ by
    have hval := DFunLike.congr_fun h1 1
    simp only [AddChar.zmodChar_apply, _root_.one_apply] at hval
    rw [show (1 : ZMod 2).val = 1 by decide, pow_one] at hval
    norm_num at hval
  have h2pow : (2 : ZMod 2) ^ (-2 : ℤ) = 0 := by rw [show (2 : ZMod 2) = 0 by decide]; simp
  rw [hset, Finset.prod_singleton, one_mul, one_pow, gaussSum_one_left hadd_ne, h2pow,
    MulChar.map_zero, mul_zero, zero_mul]
  norm_num

end DavenportHasseTwo

end PaperLib.MulChar

/-! ### 4. The Gross–Koblitz Formula, Fractional-Part Bridges, and Witnesses -/

namespace PaperLib.PadicComplex

open _root_.PadicComplex

section GrossKoblitzFormula

/-- Bridge (under standard Lean axioms) expressing `Int.fract ((a : ℚ) / (p - 1))` in terms of
`(a.emod ((p - 1 : ℕ) : ℤ)).toNat / (p - 1)`. -/
theorem fract_intCast_div_sub_one {p : ℕ} [Fact p.Prime] (a : ℤ) :
    Int.fract ((a : ℚ) / (p - 1)) =
      ((a.emod ((p - 1 : ℕ) : ℤ)).toNat : ℚ) / (p - 1) := by
  have hp : p.Prime := Fact.out
  have hm_pos : 0 < ((p - 1 : ℕ) : ℤ) := by exact_mod_cast Nat.sub_pos_of_lt hp.one_lt
  have hmod_nonneg : 0 ≤ a.emod ((p - 1 : ℕ) : ℤ) := Int.emod_nonneg a hm_pos.ne'
  have hmod_lt : a.emod ((p - 1 : ℕ) : ℤ) < ((p - 1 : ℕ) : ℤ) := Int.emod_lt_of_pos a hm_pos
  have hp1_rat : ((p : ℚ) - 1) = ((p - 1 : ℕ) : ℚ) := by
    rw [Nat.cast_sub hp.pos, Nat.cast_one]
  have hp1_pos : (0 : ℚ) < p - 1 := by
    rw [hp1_rat]; exact_mod_cast Nat.sub_pos_of_lt hp.one_lt
  have hq : (a : ℚ) / (p - 1) =
      ((a.emod ((p - 1 : ℕ) : ℤ)).toNat : ℚ) / (p - 1) +
        ((a.ediv ((p - 1 : ℕ) : ℤ) : ℤ) : ℚ) := by
    have hcast : (a : ℚ) = ((p - 1 : ℕ) : ℚ) * (a.ediv ((p - 1 : ℕ) : ℤ) : ℚ) +
        ((a.emod ((p - 1 : ℕ) : ℤ)).toNat : ℚ) := by
      have h0 := congrArg (Int.cast : ℤ → ℚ) (Int.mul_ediv_add_emod a ((p - 1 : ℕ) : ℤ)).symm
      push_cast at h0
      rw [← Int.cast_natCast ((a.emod ((p - 1 : ℕ) : ℤ)).toNat), Int.toNat_of_nonneg hmod_nonneg]
      exact h0
    rw [hcast, hp1_rat]
    field_simp [show ((p - 1 : ℕ) : ℚ) ≠ 0 by exact_mod_cast hm_pos.ne']
    ring
  have hr_lt : ((a.emod ((p - 1 : ℕ) : ℤ)).toNat : ℚ) < (p : ℚ) - 1 := by
    rw [hp1_rat]
    exact_mod_cast (Int.toNat_lt hmod_nonneg).mpr hmod_lt
  rw [hq, Int.fract_add_intCast,
    Int.fract_eq_self.mpr ⟨by positivity, (div_lt_one hp1_pos).mpr hr_lt⟩]

/-- Identity (under standard Lean axioms):
`(p - 1) * Int.fract ((a : ℚ) / (p - 1)) = (a.emod (p - 1)).toNat`. -/
theorem sub_one_mul_fract_intCast_div {p : ℕ} [Fact p.Prime] (a : ℤ) :
    ((p : ℚ) - 1) * Int.fract ((a : ℚ) / (p - 1)) =
      ((a.emod ((p - 1 : ℕ) : ℤ)).toNat : ℚ) := by
  have hp : p.Prime := Fact.out
  have hp1_ne : (p : ℚ) - 1 ≠ 0 := by
    rw [← Nat.cast_one (R := ℚ), ← Nat.cast_sub hp.pos]
    exact Nat.cast_ne_zero.mpr (Nat.sub_ne_zero_of_lt hp.one_lt)
  rw [fract_intCast_div_sub_one, mul_div_cancel₀ _ hp1_ne]

/-- Natural-exponent fractional-part formula
`Int.fract ((r : ℚ) / (p - 1)) = (r % (p - 1)) / (p - 1)`. -/
theorem fract_natCast_div_sub_one {p : ℕ} [Fact p.Prime] (r : ℕ) :
    Int.fract ((r : ℚ) / (p - 1)) = ((r % (p - 1) : ℕ) : ℚ) / (p - 1) := by
  have h := fract_intCast_div_sub_one (p := p) (r : ℤ)
  have hmod : (r : ℤ).emod ((p - 1 : ℕ) : ℤ) = ((r % (p - 1) : ℕ) : ℤ) :=
    (Int.natCast_emod r (p - 1)).symm
  rw [Int.cast_natCast, hmod, Int.toNat_natCast] at h
  exact h

/-- **The Gross–Koblitz formula** (Gross–Koblitz 1979; Robert 2001 / 2000 Ch. 7, §7.3): for any
prime `p`, primitive `p`-th root of unity `ζ ∈ ℂ_[p]` with Gross–Koblitz element
`π = PadicComplex.grossKoblitzPi hζ`, and any integer `a : ℤ`,
\[
  g(\omega^{-a}, \psi_\zeta) = -\pi^{(p - 1)\langle a / (p - 1) \rangle}
    \Gamma_p\bigl(\iota_p\langle a / (p - 1) \rangle\bigr).
\]
Reference: B. H. Gross and N. Koblitz, *Gauss sums and the $p$-adic $\Gamma$-function*,
Ann. of Math. (2) 109 (1979), 569–581; A. M. Robert, Amer. Math. Monthly 108 (2001),
258–263. -/
theorem grossKoblitz_gaussSum {p : ℕ} [Fact p.Prime] {ζ : ℂ_[p]}
    (hζ : IsPrimitiveRoot ζ p) (a : ℤ) :
    gaussSum ((PadicComplex.teichmullerChar p)⁻¹ ^ a) (AddChar.zmodChar p hζ.pow_eq_one) =
      -(PadicComplex.grossKoblitzPi hζ) ^ (a.emod ((p - 1 : ℕ) : ℤ)).toNat *
        (((PadicInt.moritaGamma
          (PadicInt.ofRat p (Int.fract ((a : ℚ) / (p - 1)))) : ℤ_[p]) : ℚ_[p]) : ℂ_[p]) := by
  have hω : PadicComplex.teichmullerChar p = PadicComplex.teichmullerMulChar p := by
    ext u
    rw [teichmullerChar_apply, teichmullerMulChar_apply, PadicInt.toPadicComplex_apply]
    congr 2
    have hu : IsUnit (ZMod.teichmullerChar p (u : ZMod p)) :=
      ZMod.isUnit_teichmullerChar u.ne_zero
    have htm : PadicInt.teichmullerUnits p u = hu.unit := by
      refine PadicInt.teichmullerUnits_eq_iff.mpr ⟨?_, ?_⟩
      · apply Units.ext
        rw [Units.val_pow_eq_pow_val, Units.val_one, hu.unit_spec]
        exact ZMod.teichmullerChar_pow_sub_one u.ne_zero
      · rw [hu.unit_spec]
        exact ZMod.toZMod_teichmullerChar (u : ZMod p)
    rw [PadicInt.teichmullerMulChar_coe_unit, htm, IsUnit.unit_spec]
  have hgk := PadicComplex.gaussSum_teichmullerMulChar_inv_pow_eq hζ a
  have hπ : PadicComplex.grossKoblitzPi hζ = PadicComplex.dworkUniformizer hζ :=
    grossKoblitzPi_eq_dworkUniformizer hζ
  have hexp : Nat.floor (((p : ℚ) - 1) * Int.fract ((a : ℚ) / ((p : ℚ) - 1))) =
      (a.emod ((p - 1 : ℕ) : ℤ)).toNat := by
    rw [sub_one_mul_fract_intCast_div, Nat.floor_natCast]
  have hrat :
      PadicInt.GrossKoblitz.ofRat (Int.fract ((a : ℚ) / ((p : ℚ) - 1)))
        (PadicInt.GrossKoblitz.not_dvd_den_fract
          (PadicInt.GrossKoblitz.not_dvd_den_div_prime_sub_one
            (PadicInt.GrossKoblitz.not_dvd_den_intCast a))) =
        PadicInt.ofRat p (Int.fract ((a : ℚ) / (p - 1))) := by
    apply PadicInt.ext
    rw [PadicInt.GrossKoblitz.coe_ofRat, PadicInt.coe_ofRat]
    exact PadicInt.GrossKoblitz.not_dvd_den_fract
      (PadicInt.GrossKoblitz.not_dvd_den_div_prime_sub_one
        (PadicInt.GrossKoblitz.not_dvd_den_intCast a))
  rw [hω, hgk, hπ, hexp, hrat, PadicInt.toPadicComplex_apply]
  rfl

/-- Natural-exponent specialization of `PadicComplex.grossKoblitz_gaussSum`. -/
theorem grossKoblitz_gaussSum_nat {p : ℕ} [Fact p.Prime] {ζ : ℂ_[p]}
    (hζ : IsPrimitiveRoot ζ p) (r : ℕ) :
    gaussSum ((PadicComplex.teichmullerChar p)⁻¹ ^ r) (AddChar.zmodChar p hζ.pow_eq_one) =
      -(PadicComplex.grossKoblitzPi hζ) ^ (r % (p - 1)) *
        (((PadicInt.moritaGamma
          (PadicInt.ofRat p (((r % (p - 1) : ℕ) : ℚ) / (p - 1))) : ℤ_[p]) : ℚ_[p]) : ℂ_[p]) := by
  have h := grossKoblitz_gaussSum hζ (r : ℤ)
  have hmod : (r : ℤ).emod ((p - 1 : ℕ) : ℤ) = ((r % (p - 1) : ℕ) : ℤ) :=
    (Int.natCast_emod r (p - 1)).symm
  change gaussSum ((PadicComplex.teichmullerChar p)⁻¹ ^ (r : ℤ)) _ =
    -(PadicComplex.grossKoblitzPi hζ) ^ ((r : ℤ).emod ((p - 1 : ℕ) : ℤ)).toNat *
      algebraMap ℚ_[p] ℂ_[p] (PadicInt.Coe.ringHom
        (PadicInt.moritaGamma (PadicInt.ofRat p (Int.fract ((r : ℚ) / (p - 1)))))) at h
  rw [zpow_natCast, fract_natCast_div_sub_one, hmod, Int.toNat_natCast] at h
  exact h

/-- Reduced natural-exponent specialization (`r < p - 1`) of
`PadicComplex.grossKoblitz_gaussSum`. -/
theorem grossKoblitz_gaussSum_of_lt {p : ℕ} [Fact p.Prime] {ζ : ℂ_[p]}
    (hζ : IsPrimitiveRoot ζ p) {r : ℕ} (hr : r < p - 1) :
    gaussSum ((PadicComplex.teichmullerChar p)⁻¹ ^ r) (AddChar.zmodChar p hζ.pow_eq_one) =
      -(PadicComplex.grossKoblitzPi hζ) ^ r *
        (((PadicInt.moritaGamma
          (PadicInt.ofRat p ((r : ℚ) / (p - 1))) : ℤ_[p]) : ℚ_[p]) : ℂ_[p]) := by
  have h := grossKoblitz_gaussSum_nat hζ r
  change _ = -(PadicComplex.grossKoblitzPi hζ) ^ (r % (p - 1)) *
    algebraMap ℚ_[p] ℂ_[p] (PadicInt.Coe.ringHom
      (PadicInt.moritaGamma (PadicInt.ofRat p (((r % (p - 1) : ℕ) : ℚ) / (p - 1))))) at h
  rwa [Nat.mod_eq_of_lt hr] at h

end GrossKoblitzFormula

/-! ### 5. Base Cases (under standard Lean axioms) & Hypothesis-Sharpness Witnesses -/

section BaseAndSharpnessWitnesses

private lemma coe_padicInt_one (p : ℕ) [Fact p.Prime] :
    algebraMap ℚ_[p] ℂ_[p] (PadicInt.Coe.ringHom (1 : ℤ_[p])) = 1 := by
  rw [PadicInt.Coe.ringHom_apply, PadicInt.coe_one, map_one]

/-- Base case (under standard Lean axioms) `a = 0` of `PadicComplex.grossKoblitz_gaussSum`:
`gaussSum 1 (AddChar.zmodChar p hζ.pow_eq_one) = -1 = -(π ^ 0) * Γ_p(0)`. -/
theorem grossKoblitz_gaussSum_zero {p : ℕ} [Fact p.Prime] {ζ : ℂ_[p]}
    (hζ : IsPrimitiveRoot ζ p) :
    gaussSum ((PadicComplex.teichmullerChar p)⁻¹ ^ (0 : ℤ)) (AddChar.zmodChar p hζ.pow_eq_one) =
      -(PadicComplex.grossKoblitzPi hζ) ^ ((0 : ℤ).emod ((p - 1 : ℕ) : ℤ)).toNat *
        (((PadicInt.moritaGamma
          (PadicInt.ofRat p (Int.fract ((0 : ℚ) / (p - 1)))) : ℤ_[p]) : ℚ_[p]) : ℂ_[p]) := by
  have hprim := AddChar.zmodChar_primitive_of_primitive_root p hζ
  have hne : AddChar.zmodChar p hζ.pow_eq_one ≠ 1 := fun h1 ↦ hprim one_ne_zero (by simp [h1])
  change gaussSum ((PadicComplex.teichmullerChar p)⁻¹ ^ (0 : ℤ)) _ =
    -(PadicComplex.grossKoblitzPi hζ) ^ ((0 : ℤ).emod ((p - 1 : ℕ) : ℤ)).toNat *
      algebraMap ℚ_[p] ℂ_[p] (PadicInt.Coe.ringHom
        (PadicInt.moritaGamma (PadicInt.ofRat p (Int.fract ((0 : ℚ) / (p - 1))))))
  have h0m : (0 : ℤ).emod ((p - 1 : ℕ) : ℤ) = 0 := Int.zero_emod _
  rw [zpow_zero, gaussSum_one_left hne, h0m, Int.toNat_zero, pow_zero,
    zero_div ((p : ℚ) - 1), Int.fract_zero, PadicInt.ofRat_zero,
    PadicInt.moritaGamma_zero, coe_padicInt_one, mul_one]

/-- Proof (under standard Lean axioms) of `PadicComplex.grossKoblitz_gaussSum` for `p = 2` and
every `a : ℤ`. -/
theorem grossKoblitz_gaussSum_two {ζ : ℂ_[2]} (hζ : IsPrimitiveRoot ζ 2) (a : ℤ) :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    gaussSum ((PadicComplex.teichmullerChar 2)⁻¹ ^ a) (AddChar.zmodChar 2 hζ.pow_eq_one) =
      -(PadicComplex.grossKoblitzPi hζ) ^ (a.emod ((2 - 1 : ℕ) : ℤ)).toNat *
        (((PadicInt.moritaGamma
          (PadicInt.ofRat 2 (Int.fract ((a : ℚ) / (2 - 1)))) : ℤ_[2]) : ℚ_[2]) : ℂ_[2]) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hω1 : PadicComplex.teichmullerChar 2 = 1 := MulChar.ext fun u ↦ by
    have hu : u = 1 := Subsingleton.elim u 1
    rw [hu, Units.val_one, MulChar.map_one, MulChar.map_one]
  have hprim := AddChar.zmodChar_primitive_of_primitive_root 2 hζ
  have hne : AddChar.zmodChar 2 hζ.pow_eq_one ≠ 1 := fun h1 ↦ hprim one_ne_zero (by simp [h1])
  have h1m : a.emod ((2 - 1 : ℕ) : ℤ) = 0 := by
    rw [show ((2 - 1 : ℕ) : ℤ) = 1 by norm_num]; exact Int.emod_one a
  change gaussSum ((PadicComplex.teichmullerChar 2)⁻¹ ^ a) _ =
    -(PadicComplex.grossKoblitzPi hζ) ^ (a.emod ((2 - 1 : ℕ) : ℤ)).toNat *
      algebraMap ℚ_[2] ℂ_[2] (PadicInt.Coe.ringHom
        (PadicInt.moritaGamma (PadicInt.ofRat 2 (Int.fract ((a : ℚ) / (2 - 1))))))
  rw [show ((PadicComplex.teichmullerChar 2)⁻¹ ^ a) = 1 by rw [hω1, inv_one, one_zpow],
    gaussSum_one_left hne, h1m, Int.toNat_zero, pow_zero,
    show (a : ℚ) / (2 - 1) = (a : ℚ) by norm_num, Int.fract_intCast, PadicInt.ofRat_zero,
    PadicInt.moritaGamma_zero, coe_padicInt_one, mul_one]

private lemma gaussSum_three_inv_teichmuller_eq_neg_pi {ζ : ℂ_[3]}
    (hζ : IsPrimitiveRoot ζ 3) :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    gaussSum ((PadicComplex.teichmullerChar 3)⁻¹ ^ (1 : ℤ))
      (AddChar.zmodChar 3 hζ.pow_eq_one) = -grossKoblitzPi hζ := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let ω := PadicComplex.teichmullerChar 3
  have hω1 : ω (1 : ZMod 3) = 1 := MulChar.map_one ω
  have hω2 : ω (2 : ZMod 3) = -1 := by
    have hsq : ω (-1 : ZMod 3) ^ 2 = 1 := teichmullerChar_pow_sub_one (by decide)
    rcases sq_eq_one_iff.mp hsq with h | h
    · exfalso
      have hord : orderOf ω = 1 := Nat.dvd_one.mp (orderOf_dvd_of_pow_eq_one (by
        have hu : ∀ u : (ZMod 3)ˣ, (u : ZMod 3) = 1 ∨ (u : ZMod 3) = -1 := by decide
        ext u
        rcases hu u with hu1 | hu1 <;>
          rw [pow_one, MulChar.one_apply_coe, hu1]
        · exact hω1
        · exact h))
      rw [orderOf_teichmullerChar 3] at hord
      omega
    · rwa [show (2 : ZMod 3) = -1 by decide]
  have hgs : gaussSum (ω⁻¹ ^ (1 : ℤ)) (AddChar.zmodChar 3 hζ.pow_eq_one) = ζ - ζ ^ 2 := by
    rw [zpow_one, gaussSum]
    change ∑ i : Fin 3, ω⁻¹ (i : ZMod 3) * AddChar.zmodChar 3 hζ.pow_eq_one (i : ZMod 3) = ζ - ζ ^ 2
    rw [Fin.sum_univ_three]
    change ω⁻¹ (0 : ZMod 3) * AddChar.zmodChar 3 hζ.pow_eq_one (0 : ZMod 3) +
      ω⁻¹ (1 : ZMod 3) * AddChar.zmodChar 3 hζ.pow_eq_one (1 : ZMod 3) +
      ω⁻¹ (2 : ZMod 3) * AddChar.zmodChar 3 hζ.pow_eq_one (2 : ZMod 3) = ζ - ζ ^ 2
    rw [MulChar.map_zero, show ω⁻¹ (1 : ZMod 3) = 1 by rw [MulChar.inv_apply_eq_inv', hω1, inv_one],
      show ω⁻¹ (2 : ZMod 3) = -1 by rw [MulChar.inv_apply_eq_inv', hω2, inv_neg, inv_one]]
    simp only [AddChar.zmodChar_apply]
    rw [show (1 : ZMod 3).val = 1 by decide, show (2 : ZMod 3).val = 2 by decide, pow_one]
    ring
  set g := gaussSum (ω⁻¹ ^ (1 : ℤ)) (AddChar.zmodChar 3 hζ.pow_eq_one)
  have hcyc : 1 + ζ + ζ ^ 2 = 0 := by
    have h3 : ζ ^ 3 - 1 = 0 := sub_eq_zero.mpr hζ.pow_eq_one
    rw [show ζ ^ 3 - 1 = (ζ - 1) * (1 + ζ + ζ ^ 2) by ring, mul_eq_zero] at h3
    exact h3.resolve_left (sub_ne_zero.mpr (hζ.ne_one (by decide)))
  have hg_sq : (-g) ^ (3 - 1) = -(3 : ℂ_[3]) := by
    rw [show 3 - 1 = 2 by rfl, neg_sq, hgs]
    calc (ζ - ζ ^ 2) ^ 2 = ζ ^ 2 - 2 * ζ ^ 3 + ζ * ζ ^ 3 := by ring
      _ = 1 + ζ + ζ ^ 2 - 3 := by rw [hζ.pow_eq_one]; ring
      _ = -(3 : ℂ_[3]) := by rw [hcyc, zero_sub]
  have hdiff : -g - (ζ - 1) = -((3 : ℕ) : ℂ_[3]) * ζ := by
    rw [hgs]; push_cast; linear_combination hcyc
  have hζ_norm : ‖ζ‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg ζ)
    (by decide : (3 : ℕ) ≠ 0)).mp (by rw [← norm_pow, hζ.pow_eq_one, norm_one])
  have hnorm_lt : ‖-g - (ζ - 1)‖ < ‖ζ - 1‖ := by
    rw [hdiff, norm_mul, norm_neg, PadicComplex.norm_p 3, hζ_norm, mul_one]
    have hsq_norm : ‖ζ - 1‖ ^ 2 = ((3 : ℕ) : ℝ)⁻¹ := by
      have h := hζ.norm_sub_one_pow_prime_sub_one
      rw [show (3 - 1 : ℕ) = 2 by rfl, PadicComplex.norm_p 3] at h; exact h
    rw [← hsq_norm]
    simpa [sq] using (mul_lt_iff_lt_one_left
      (norm_pos_iff.mpr (sub_ne_zero.mpr (hζ.ne_one (by decide))))).mpr
      hζ.norm_sub_one_padicComplex_lt_one
  exact by linear_combination -(grossKoblitzPi_eq hζ hg_sq hnorm_lt)

private lemma moritaGamma_three_half_eq_one :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    PadicInt.moritaGamma (PadicInt.ofRat 3 (1 / 2)) = (1 : ℤ_[3]) := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let x : ℤ_[3] := PadicInt.ofRat 3 (1 / 2)
  have hhalf_add : x + x = 1 := PadicInt.ext <| by
    change ((x : ℚ_[3]) + (x : ℚ_[3])) = 1; rw [PadicInt.coe_ofRat (by norm_num)]; norm_num
  have href := PadicInt.moritaGamma_mul_one_sub (p := 3) (by decide) x
  rw [show (1 : ℤ_[3]) - x = x by linear_combination -hhalf_add, ← sq] at href
  have hdiff : ‖x - (2 : ℤ_[3])‖ ≤ ((3 : ℕ) : ℝ) ^ (-(1 : ℕ) : ℤ) := by
    rw [PadicInt.norm_le_pow_iff_mem_span_pow, pow_one, Ideal.mem_span_singleton]
    refine ⟨PadicInt.ofRat 3 (-1 / 2), PadicInt.ext ?_⟩
    change ((x : ℚ_[3]) - ((2 : ℕ) : ℚ_[3])) =
      ((3 : ℕ) : ℚ_[3]) * (PadicInt.ofRat 3 (-1 / 2) : ℚ_[3])
    rw [PadicInt.coe_ofRat (by norm_num), PadicInt.coe_ofRat (by norm_num)]; norm_num
  have hlip : ‖PadicInt.moritaGamma x - 1‖ ≤ (3 : ℝ)⁻¹ := by
    simpa [PadicInt.moritaGamma_two] using
      (PadicInt.norm_moritaGamma_sub_le (p := 3) (by decide) x 2).trans hdiff
  have hsq1 : PadicInt.moritaGamma x = 1 ∨ PadicInt.moritaGamma x = -1 := by
    rcases neg_one_pow_eq_or ℤ_[3] (PadicInt.moritaReflectionRep x) with he | he
    · rw [he] at href; exact sq_eq_one_iff.mp href
    · exfalso; rw [he] at href
      have hmod := congrArg PadicInt.toZMod href
      have hlt : ‖PadicInt.moritaGamma x - 1‖ ≤ ((3 : ℕ) : ℝ) ^ (-(1 : ℕ) : ℤ) := by
        simpa using hlip
      rw [PadicInt.norm_le_pow_iff_mem_span_pow, pow_one, ← PadicInt.maximalIdeal_eq_span_p,
        ← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, sub_eq_zero] at hlt
      rw [map_pow, hlt, map_one, one_pow, map_neg, map_one] at hmod; revert hmod; decide
  refine hsq1.resolve_right fun h ↦ ?_
  rw [h] at hlip
  have h2u : IsUnit ((2 : ℤ_[3])) := by
    rw [show (2 : ℤ_[3]) = ((2 : ℕ) : ℤ_[3]) by norm_num, ← PadicInt.ofRat_natCast (p := 3) 2]
    exact PadicInt.isUnit_ofRat (by decide) (by decide)
  rw [show ‖(-1 : ℤ_[3]) - 1‖ = 1 by
    rw [show (-1 : ℤ_[3]) - 1 = -(2 : ℤ_[3]) by ring, norm_neg, PadicInt.isUnit_iff.mp h2u]] at hlip
  norm_num at hlip

/-- Verification (under standard Lean axioms) of `PadicComplex.grossKoblitz_gaussSum` at `p = 3` and
`a = 1`. -/
theorem grossKoblitz_gaussSum_three_one {ζ : ℂ_[3]} (hζ : IsPrimitiveRoot ζ 3) :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    gaussSum ((PadicComplex.teichmullerChar 3)⁻¹ ^ (1 : ℤ)) (AddChar.zmodChar 3 hζ.pow_eq_one) =
      -(PadicComplex.grossKoblitzPi hζ) ^ ((1 : ℤ).emod ((3 - 1 : ℕ) : ℤ)).toNat *
        (((PadicInt.moritaGamma
          (PadicInt.ofRat 3 (Int.fract ((1 : ℚ) / (3 - 1)))) : ℤ_[3]) : ℚ_[3]) : ℂ_[3]) := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hmod : ((1 : ℤ).emod ((3 - 1 : ℕ) : ℤ)).toNat = 1 := by decide
  have hfr : Int.fract ((1 : ℚ) / (3 - 1)) = 1 / 2 := by
    rw [show (3 : ℚ) - 1 = 2 by norm_num]; exact Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩
  change gaussSum ((PadicComplex.teichmullerChar 3)⁻¹ ^ (1 : ℤ)) _ =
    -(PadicComplex.grossKoblitzPi hζ) ^ ((1 : ℤ).emod ((3 - 1 : ℕ) : ℤ)).toNat *
      algebraMap ℚ_[3] ℂ_[3] (PadicInt.Coe.ringHom
        (PadicInt.moritaGamma (PadicInt.ofRat 3 (Int.fract ((1 : ℚ) / (3 - 1))))))
  rw [gaussSum_three_inv_teichmuller_eq_neg_pi hζ, hmod, pow_one, hfr,
    moritaGamma_three_half_eq_one, coe_padicInt_one, mul_one]

/-- Sharpness witness (under standard Lean axioms) for the congruence condition
`‖π - (ζ - 1)‖ < ‖ζ - 1‖`:
at `p = 3` and `a = 1`, `-grossKoblitzPi hζ` is another root of `X ^ (p - 1) + p = 0`, yet
replacing `grossKoblitzPi hζ` by `-grossKoblitzPi hζ` falsifies
`PadicComplex.grossKoblitz_gaussSum`. -/
theorem not_grossKoblitz_gaussSum_neg_pi {ζ : ℂ_[3]} (hζ : IsPrimitiveRoot ζ 3) :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    (-grossKoblitzPi hζ) ^ (3 - 1) = -(3 : ℂ_[3]) ∧
      gaussSum ((PadicComplex.teichmullerChar 3)⁻¹ ^ (1 : ℤ))
          (AddChar.zmodChar 3 hζ.pow_eq_one) ≠
        -(-grossKoblitzPi hζ) ^ ((1 : ℤ).emod ((3 - 1 : ℕ) : ℤ)).toNat *
          (((PadicInt.moritaGamma
            (PadicInt.ofRat 3 (Int.fract ((1 : ℚ) / (3 - 1)))) : ℤ_[3]) : ℚ_[3]) : ℂ_[3]) := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine ⟨by rw [show 3 - 1 = 2 by rfl, neg_sq]; exact grossKoblitzPi_pow hζ, fun heq ↦ ?_⟩
  have hmod : ((1 : ℤ).emod ((3 - 1 : ℕ) : ℤ)).toNat = 1 := by decide
  have hfr : Int.fract ((1 : ℚ) / (3 - 1)) = 1 / 2 := by
    rw [show (3 : ℚ) - 1 = 2 by norm_num]; exact Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩
  change _ = -(-grossKoblitzPi hζ) ^ ((1 : ℤ).emod ((3 - 1 : ℕ) : ℤ)).toNat *
    algebraMap ℚ_[3] ℂ_[3] (PadicInt.Coe.ringHom
      (PadicInt.moritaGamma (PadicInt.ofRat 3 (Int.fract ((1 : ℚ) / (3 - 1)))))) at heq
  rw [gaussSum_three_inv_teichmuller_eq_neg_pi hζ, hmod, pow_one, hfr,
    moritaGamma_three_half_eq_one, coe_padicInt_one, mul_one] at heq
  have hpi0 : (2 : ℂ_[3]) * grossKoblitzPi hζ = 0 := by linear_combination -heq
  rcases mul_eq_zero.mp hpi0 with h2 | hpi
  · exact (by norm_num : (2 : ℂ_[3]) ≠ 0) h2
  · exact grossKoblitzPi_ne_zero hζ hpi

/-- Sharpness witness (under standard Lean axioms) for primitivity `IsPrimitiveRoot ζ p` in
`PadicComplex.grossKoblitz_gaussSum`: replacing `ζ` by `1 : ℂ_[p]` (which still satisfies
`1 ^ p = 1`) at `a = 0` yields `gaussSum 1 (zmodChar p _) = p - 1 ≠ -1` for every prime `p`. -/
theorem not_grossKoblitz_gaussSum_of_one (p : ℕ) [Fact p.Prime] (π : ℂ_[p]) :
    gaussSum ((PadicComplex.teichmullerChar p)⁻¹ ^ (0 : ℤ))
        (AddChar.zmodChar p (one_pow p)) ≠
      -π ^ ((0 : ℤ).emod ((p - 1 : ℕ) : ℤ)).toNat *
        (((PadicInt.moritaGamma
          (PadicInt.ofRat p (Int.fract ((0 : ℚ) / (p - 1)))) : ℤ_[p]) : ℚ_[p]) : ℂ_[p]) := by
  have hp : p.Prime := Fact.out
  have hadd1 : AddChar.zmodChar p (one_pow p) = (1 : AddChar (ZMod p) ℂ_[p]) := by
    ext x; simp [AddChar.zmodChar_apply]
  have h0m : (0 : ℤ).emod ((p - 1 : ℕ) : ℤ) = 0 := Int.zero_emod _
  change gaussSum ((PadicComplex.teichmullerChar p)⁻¹ ^ (0 : ℤ)) _ ≠
    -π ^ ((0 : ℤ).emod ((p - 1 : ℕ) : ℤ)).toNat *
      algebraMap ℚ_[p] ℂ_[p] (PadicInt.Coe.ringHom
        (PadicInt.moritaGamma (PadicInt.ofRat p (Int.fract ((0 : ℚ) / (p - 1))))))
  rw [zpow_zero, hadd1, gaussSum_one_one, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    Nat.totient_prime hp, h0m, Int.toNat_zero, pow_zero,
    zero_div ((p : ℚ) - 1), Int.fract_zero, PadicInt.ofRat_zero,
    PadicInt.moritaGamma_zero, coe_padicInt_one, mul_one]
  intro heq
  have hp0 : (p : ℂ_[p]) = 0 := by
    have hsub : ((p - 1 : ℕ) : ℂ_[p]) + 1 = (p : ℂ_[p]) := by
      rw [← Nat.cast_add_one, Nat.sub_add_cancel hp.pos]
    linear_combination -hsub + heq
  exact Nat.cast_ne_zero.mpr hp.ne_zero hp0

end BaseAndSharpnessWitnesses

end PaperLib.PadicComplex

/-! ### 6. Complex Davenport–Hasse Product Formula -/

namespace PaperLib.MulChar

open _root_.MulChar

section DavenportHasseComplex

private lemma prod_range_cycShift_nat {α : Type*} [CommMonoid α] (f : ℕ → α) {t m : ℕ}
    (hm : m ≤ t) :
    ∏ k ∈ Finset.range t, f (if k < m then k + (t - m) else k - m) =
      ∏ h ∈ Finset.range t, f h := by
  refine Finset.prod_bij (fun k _ ↦ if k < m then k + (t - m) else k - m)
    (fun k hk ↦ Finset.mem_range.mpr (by rw [Finset.mem_range] at hk; split_ifs <;> omega))
    (fun k₁ hk₁ k₂ hk₂ heq ↦ by rw [Finset.mem_range] at hk₁ hk₂; split_ifs at heq <;> omega)
    (fun h hh ↦ by
      rw [Finset.mem_range] at hh
      by_cases hlt : h < t - m
      · exact ⟨h + m, Finset.mem_range.mpr (by omega), by simp [show ¬ h + m < m by omega]⟩
      · refine ⟨h - (t - m), Finset.mem_range.mpr (by omega), ?_⟩
        simp only [show h - (t - m) < m by omega, ↓reduceIte]; omega)
    (fun _ _ ↦ rfl)

private lemma sum_range_cycShift_nat (f : ℕ → ℕ) {t m : ℕ} (hm : m ≤ t) :
    ∑ k ∈ Finset.range t, f (if k < m then k + (t - m) else k - m) =
      ∑ h ∈ Finset.range t, f h := by
  simpa using congrArg Multiplicative.toAdd
    (prod_range_cycShift_nat (fun k ↦ Multiplicative.ofAdd (f k)) hm)

private lemma div_sub_one_params {p n : ℕ} [Fact p.Prime] (hn1 : 1 ≤ n) (hn : n ∣ p - 1) :
    let m := (p - 1) / n
    m * n = p - 1 ∧ 0 < m ∧ ¬ p ∣ n := by
  have hp : p.Prime := Fact.out
  have hm_mul : ((p - 1) / n) * n = p - 1 := Nat.div_mul_cancel hn
  have hm_pos : 0 < (p - 1) / n := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, zero_mul] at hm_mul; have := hp.one_lt; omega
  refine ⟨hm_mul, hm_pos, fun hdvd ↦ ?_⟩
  have := Nat.le_of_dvd hn1 hdvd
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hn; omega

private lemma torsion_toFinset_padicComplex_eq_image {p n : ℕ} [Fact p.Prime] (hn1 : 1 ≤ n)
    (hn : n ∣ p - 1) [DecidableEq (MulChar (ZMod p) ℂ_[p])] :
    (Set.toFinite {χ : MulChar (ZMod p) ℂ_[p] | χ ^ n = 1}).toFinset =
      (Finset.range n).image
        (fun h : ℕ ↦ (PadicComplex.teichmullerChar p)⁻¹ ^ (((p - 1) / n) * h)) ∧
      Set.InjOn (fun h : ℕ ↦ (PadicComplex.teichmullerChar p)⁻¹ ^ (((p - 1) / n) * h))
        (Finset.range n) := by
  set m := (p - 1) / n
  obtain ⟨hm_mul, hm_pos, _⟩ := div_sub_one_params hn1 hn
  have hord : orderOf (PadicComplex.teichmullerChar p)⁻¹ = p - 1 := by
    rw [orderOf_inv, PadicComplex.orderOf_teichmullerChar]
  have hpow_p1 : (PadicComplex.teichmullerChar p)⁻¹ ^ (p - 1) = 1 := by
    rw [← hord, pow_orderOf_eq_one]
  refine ⟨?_, ?_⟩
  · ext χ
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_image]
    refine ⟨fun hχ ↦ ?_, ?_⟩
    · obtain ⟨k, ⟨hk, rfl⟩, -⟩ := PadicComplex.existsUnique_eq_inv_teichmullerChar_pow χ
      have hpow1 : (PadicComplex.teichmullerChar p)⁻¹ ^ (k * n) = 1 := by
        simpa [← pow_mul] using hχ
      have hdvd : p - 1 ∣ k * n := hord ▸ orderOf_dvd_of_pow_eq_one hpow1
      rw [← hm_mul] at hdvd hk
      obtain ⟨h, rfl⟩ := Nat.dvd_of_mul_dvd_mul_right hn1 hdvd
      exact ⟨h, Finset.mem_range.mpr (Nat.lt_of_mul_lt_mul_left hk), rfl⟩
    · rintro ⟨h, _, rfl⟩
      rw [← pow_mul, show m * h * n = (m * n) * h by ring, hm_mul, pow_mul, hpow_p1, one_pow]
  · intro h₁ hh₁ h₂ hh₂ heq
    dsimp only at heq
    rw [Finset.mem_coe, Finset.mem_range] at hh₁ hh₂
    wlog hle : h₁ ≤ h₂ generalizing h₁ h₂
    · exact (this hh₂ hh₁ heq.symm (Nat.le_of_not_ge hle)).symm
    have hdiff : (PadicComplex.teichmullerChar p)⁻¹ ^ (m * (h₂ - h₁)) = 1 := by
      have hadd : m * h₂ = m * (h₂ - h₁) + m * h₁ := by
        rw [← mul_add, add_comm, Nat.add_sub_cancel' hle]
      rw [← mul_one ((PadicComplex.teichmullerChar p)⁻¹ ^ (m * (h₂ - h₁))),
        ← inv_mul_cancel ((PadicComplex.teichmullerChar p)⁻¹ ^ (m * h₁)), mul_left_comm,
        ← pow_add, ← hadd, heq, inv_mul_cancel]
    have hdvd : p - 1 ∣ m * (h₂ - h₁) := hord ▸ orderOf_dvd_of_pow_eq_one hdiff
    rw [← hm_mul] at hdvd
    have hsub0 : h₂ - h₁ = 0 :=
      Nat.eq_zero_of_dvd_of_lt (Nat.dvd_of_mul_dvd_mul_left hm_pos hdvd) (by omega)
    omega

private lemma moritaGamma_mul_prod_div_shift {p n r : ℕ} [Fact p.Prime] (hn1 : 1 ≤ n)
    (hn : n ∣ p - 1) (hr : r < p - 1) :
    let m := (p - 1) / n
    let r' := (n * r) % (p - 1)
    (∑ h ∈ Finset.range n, (r + m * h) % (p - 1) = r' + ∑ h ∈ Finset.range n, m * h) ∧
    (∏ h ∈ Finset.range n,
        PadicInt.moritaGamma
          (PadicInt.ofRat p ((((r + m * h) % (p - 1) : ℕ) : ℚ) / (p - 1))) =
      (ZMod.teichmullerChar p (n : ZMod p)) ^ r' *
        PadicInt.moritaGamma (PadicInt.ofRat p ((r' : ℚ) / (p - 1))) *
        ∏ h ∈ Finset.range n,
          PadicInt.moritaGamma (PadicInt.ofRat p (((m * h : ℕ) : ℚ) / (p - 1)))) := by
  have hp : p.Prime := Fact.out
  set m := (p - 1) / n
  obtain ⟨hm_mul, hm_pos, hpn⟩ := div_sub_one_params hn1 hn
  set q := (n * r) / (p - 1)
  set r' := (n * r) % (p - 1)
  have hqn : q < n :=
    Nat.div_lt_of_lt_mul ((Nat.mul_lt_mul_of_pos_left hr hn1).trans_eq (mul_comm n (p - 1)))
  have hr' : r' < p - 1 := Nat.mod_lt _ (Nat.sub_pos_of_lt hp.one_lt)
  have hnr : n * r = q * (p - 1) + r' := (Nat.div_add_mod' (n * r) (p - 1)).symm
  have hdvd_r' : n ∣ r' := by
    have hn_nr : n ∣ n * r := dvd_mul_right n r
    rw [hnr] at hn_nr
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_right hn q)).mp hn_nr
  set s := r' / n
  have hs_mul : n * s = r' := Nat.mul_div_cancel' hdvd_r'
  have hs_lt : s < m := Nat.lt_of_mul_lt_mul_left (by rw [hs_mul, mul_comm n m, hm_mul]; exact hr')
  have hr_decomp : r = q * m + s := Nat.eq_of_mul_eq_mul_left hn1
    (by calc n * r = q * (m * n) + n * s := by rw [hm_mul, hs_mul]; exact hnr
      _ = n * (q * m + s) := by ring)
  have hmod_shift (h : ℕ) (hh : h < n) : (r + m * h) % (p - 1) =
      s + m * (if h < n - q then h + (n - (n - q)) else h - (n - q)) := by
    have hlt_bound : ∀ k < n, s + m * k < p - 1 := fun k hk ↦ by
      calc s + m * k < m + m * k := Nat.add_lt_add_right hs_lt _
        _ = m * (k + 1) := by ring
        _ ≤ m * n := Nat.mul_le_mul_left m (by omega)
        _ = p - 1 := hm_mul
    by_cases hlt : h < n - q
    · simp only [hlt, ↓reduceIte, Nat.sub_sub_self hqn.le]
      rw [show r + m * h = s + m * (h + q) by rw [hr_decomp]; ring,
        Nat.mod_eq_of_lt (hlt_bound _ (by omega))]
    · simp only [hlt, ↓reduceIte]
      have hsum_eq : r + m * h = s + m * (h - (n - q)) + 1 * (p - 1) := by
        rw [one_mul, ← hm_mul, hr_decomp,
          show q * m + s + m * h = s + m * (q + h) by ring,
          show q + h = n + (h - (n - q)) by omega]; ring
      rw [hsum_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hlt_bound _ (by omega))]
  refine ⟨?_, ?_⟩
  · rw [Finset.sum_congr rfl fun h hh ↦ hmod_shift h (Finset.mem_range.mp hh),
      sum_range_cycShift_nat (fun k ↦ s + m * k) (Nat.sub_le n q),
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, hs_mul]
  · have hpmn : ((p : ℚ) - 1) = (m : ℚ) * (n : ℚ) := by
      rw [← Nat.cast_one (R := ℚ), ← Nat.cast_sub hp.pos, ← hm_mul, Nat.cast_mul]
    have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hlhs_g :
        ∏ h ∈ Finset.range n, PadicInt.moritaGamma
            (PadicInt.ofRat p ((((r + m * h) % (p - 1) : ℕ) : ℚ) / (p - 1))) =
          ∏ k ∈ Finset.range n,
            PadicInt.moritaGamma (PadicInt.ofRat p (((r' : ℚ) / (p - 1) + k) / n)) := by
      rw [Finset.prod_congr rfl fun h hh ↦ by rw [hmod_shift h (Finset.mem_range.mp hh)],
        prod_range_cycShift_nat
          (fun k ↦ PadicInt.moritaGamma (PadicInt.ofRat p (((s + m * k : ℕ) : ℚ) / (p - 1))))
          (Nat.sub_le n q)]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      congr 2; rw [Nat.cast_add, Nat.cast_mul, show (r' : ℚ) = (n : ℚ) * (s : ℚ) from by
        exact_mod_cast hs_mul.symm, hpmn]; field_simp [hm_ne, hn_ne]
    have hrhs_g :
        ∏ h ∈ Finset.range n,
            PadicInt.moritaGamma (PadicInt.ofRat p (((m * h : ℕ) : ℚ) / (p - 1))) =
          ∏ h ∈ Finset.Ico 1 n, PadicInt.moritaGamma (PadicInt.ofRat p ((h : ℚ) / n)) := by
      have hrange : Finset.range n = insert 0 (Finset.Ico 1 n) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hrange, Finset.prod_insert (by simp), mul_zero, Nat.cast_zero, zero_div,
        PadicInt.ofRat_zero, PadicInt.moritaGamma_zero, one_mul]
      exact Finset.prod_congr rfl fun h _ ↦ by
        congr 2; rw [Nat.cast_mul, hpmn]; field_simp [hm_ne, hn_ne]
    rw [hlhs_g, hrhs_g]; exact PadicInt.moritaGamma_mul_prod_div hn1 hpn hr'.le

/-- **Davenport–Hasse Gauss-sum product formula in `ℂ_[p]`** (under standard Lean axioms):
for any prime `p`, positive divisor `n ∣ p - 1`, `ψ : MulChar (ZMod p) ℂ_[p]`, and primitive
`p`-th root of unity `ζ ∈ ℂ_[p]`,
`∏_{χ^n = 1} g(χψ, ψ_ζ) = -g(ψ^n, ψ_ζ) ψ(n^{-n}) ∏_{χ^n = 1} g(χ, ψ_ζ)`. -/
theorem davenportHasse_prod_padicComplex {p : ℕ} [Fact p.Prime] {n : ℕ} (hn1 : 1 ≤ n)
    (hn : n ∣ p - 1) (ψ : MulChar (ZMod p) ℂ_[p]) {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ p) :
    ∏ χ ∈ (Set.toFinite {χ : MulChar (ZMod p) ℂ_[p] | χ ^ n = 1}).toFinset,
        gaussSum (χ * ψ) (AddChar.zmodChar p hζ.pow_eq_one) =
      -gaussSum (ψ ^ n) (AddChar.zmodChar p hζ.pow_eq_one) * ψ ((n : ZMod p) ^ (-(n : ℤ))) *
        ∏ χ ∈ (Set.toFinite {χ : MulChar (ZMod p) ℂ_[p] | χ ^ n = 1}).toFinset,
          gaussSum χ (AddChar.zmodChar p hζ.pow_eq_one) := by
  classical
  set m := (p - 1) / n
  obtain ⟨hm_mul, hm_pos, hpn⟩ := div_sub_one_params hn1 hn
  obtain ⟨hT_eq, hT_inj⟩ := torsion_toFinset_padicComplex_eq_image (p := p) hn1 hn
  rw [hT_eq, Finset.prod_image hT_inj, Finset.prod_image hT_inj]
  obtain ⟨r, ⟨hr, rfl⟩, -⟩ := PadicComplex.existsUnique_eq_inv_teichmullerChar_pow ψ
  let ω := PadicComplex.teichmullerChar p
  let π := PadicComplex.grossKoblitzPi hζ
  let ι : ℤ_[p] →+* ℂ_[p] := (algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom
  have hgk_nat (k : ℕ) : gaussSum (ω⁻¹ ^ k) (AddChar.zmodChar p hζ.pow_eq_one) =
      -π ^ (k % (p - 1)) *
        ι (PadicInt.moritaGamma (PadicInt.ofRat p (((k % (p - 1) : ℕ) : ℚ) / (p - 1)))) :=
    PadicComplex.grossKoblitz_gaussSum_nat hζ k
  obtain ⟨hpi_sum, hgamma_prod⟩ := moritaGamma_mul_prod_div_shift hn1 hn hr
  have hchar_n : (ω⁻¹ ^ r) ((n : ZMod p) ^ (-(n : ℤ))) =
      ι ((ZMod.teichmullerChar p (n : ZMod p)) ^ ((n * r) % (p - 1))) := by
    have hnz : (n : ZMod p) ≠ 0 := by rw [ne_eq, ZMod.natCast_eq_zero_iff]; exact hpn
    have hpow_p1 : (n : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hnz
    have hun_eq : (n : ZMod p) ^ (-(n : ℤ)) =
        ((Units.mk0 (n : ZMod p) hnz ^ (-(n : ℤ)) : (ZMod p)ˣ) : ZMod p) := by
      rw [Units.val_zpow_eq_zpow_val]; rfl
    calc (ω⁻¹ ^ r) ((n : ZMod p) ^ (-(n : ℤ)))
        = (ω ((n : ZMod p) ^ (n : ℤ))) ^ r := by
            rw [hun_eq, MulChar.pow_apply_coe, ← hun_eq, MulChar.inv_apply', zpow_neg, inv_inv]
      _ = ω ((n : ZMod p) ^ (n * r)) := by rw [zpow_natCast, ← map_pow, ← pow_mul]
      _ = ω ((n : ZMod p) ^ ((n * r) % (p - 1))) := by
            nth_rw 1 [← Nat.div_add_mod' (n * r) (p - 1), pow_add, pow_mul', hpow_p1, one_pow,
              one_mul]
      _ = ι ((ZMod.teichmullerChar p (n : ZMod p)) ^ ((n * r) % (p - 1))) := by
            rw [map_pow, map_pow]; rfl
  have hlhs_term (h : ℕ) :
      gaussSum ((ω⁻¹ ^ (m * h)) * (ω⁻¹ ^ r)) (AddChar.zmodChar p hζ.pow_eq_one) =
        -π ^ ((r + m * h) % (p - 1)) * ι (PadicInt.moritaGamma
          (PadicInt.ofRat p ((((r + m * h) % (p - 1) : ℕ) : ℚ) / (p - 1)))) := by
    rw [← pow_add, add_comm (m * h) r]; exact hgk_nat (r + m * h)
  have hrhs_pow : gaussSum ((ω⁻¹ ^ r) ^ n) (AddChar.zmodChar p hζ.pow_eq_one) =
      -π ^ ((n * r) % (p - 1)) * ι (PadicInt.moritaGamma
        (PadicInt.ofRat p ((((n * r) % (p - 1) : ℕ) : ℚ) / (p - 1)))) := by
    rw [← pow_mul, mul_comm r n]; exact hgk_nat (n * r)
  have hrhs_base (h : ℕ) (hh : h ∈ Finset.range n) :
      gaussSum (ω⁻¹ ^ (m * h)) (AddChar.zmodChar p hζ.pow_eq_one) = -π ^ (m * h) *
        ι (PadicInt.moritaGamma (PadicInt.ofRat p (((m * h : ℕ) : ℚ) / (p - 1)))) := by
    have hmh : m * h < p - 1 := by
      rw [Finset.mem_range] at hh; calc m * h < m * n := Nat.mul_lt_mul_of_pos_left hh hm_pos
        _ = p - 1 := hm_mul
    simpa [Nat.mod_eq_of_lt hmh] using hgk_nat (m * h)
  rw [Finset.prod_congr rfl (fun h _ ↦ hlhs_term h),
    Finset.prod_congr rfl (fun h hh ↦ hrhs_base h hh),
    hrhs_pow, hchar_n, Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← map_prod ι, ← map_prod ι]
  have hpi_prod (g : ℕ → ℕ) :
      ∏ h ∈ Finset.range n, (-π ^ g h) = (-1 : ℂ_[p]) ^ n * π ^ (∑ h ∈ Finset.range n, g h) := by
    rw [show (fun h ↦ -π ^ g h) = (fun h ↦ (-1 : ℂ_[p]) * π ^ g h) from funext fun _ ↦ by ring,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, Finset.prod_pow_eq_pow_sum]
  rw [hpi_prod (fun h ↦ (r + m * h) % (p - 1)), hpi_prod (fun h ↦ m * h), hgamma_prod,
    map_mul, map_mul, map_pow, hpi_sum, pow_add]
  ring

private lemma isIntegral_of_pow_eq_one {F E : Type*} [Field F] [Field E] [Algebra F E]
    {x : E} {n : ℕ} (hn : 0 < n) (hx : x ^ n = 1) : IsIntegral F x :=
  ⟨Polynomial.X ^ n - 1, Polynomial.monic_X_pow_sub_C _ hn.ne', by simp [hx]⟩

private lemma toIntermediateField_mulChar_bijective {p : ℕ} [Fact p.Prime]
    {ζ η : ℂ} (hη : IsPrimitiveRoot η (p - 1)) :
    let K := IntermediateField.adjoin ℚ ({ζ, η} : Set ℂ)
    Function.Bijective (fun χ : MulChar (ZMod p) K ↦ χ.ringHomComp K.val.toRingHom) := by
  intro K
  have hp : p.Prime := Fact.out
  have : NeZero (p - 1) := ⟨Nat.sub_ne_zero_of_lt hp.one_lt⟩
  refine ⟨MulChar.injective_ringHomComp K.val.injective, fun χ ↦ ?_⟩
  have hχ_mem (a : ZMod p) : χ a ∈ K := by
    by_cases ha : a = 0
    · subst ha; rw [MulChar.map_zero]; exact K.zero_mem
    · have hpow : (χ a) ^ (p - 1) = 1 := by
        have hcard : (χ ^ Fintype.card (ZMod p)ˣ) a = 1 := by
          rw [MulChar.pow_card_eq_one, MulChar.one_apply (isUnit_iff_ne_zero.mpr ha)]
        rw [← MulChar.pow_apply' χ (Nat.sub_ne_zero_of_lt hp.one_lt) a]
        simpa [ZMod.card_units_eq_totient, Nat.totient_prime hp] using hcard
      obtain ⟨k, _, hk⟩ := hη.eq_pow_of_pow_eq_one hpow
      rw [← hk]
      exact K.pow_mem (IntermediateField.subset_adjoin ℚ {ζ, η} (by simp)) k
  exact ⟨{ toFun := fun a ↦ ⟨χ a, hχ_mem a⟩
           map_one' := Subtype.ext χ.map_one
           map_mul' := fun x y ↦ Subtype.ext (χ.map_mul x y)
           map_nonunit' := fun _ ha ↦ Subtype.ext (χ.map_nonunit ha) }, rfl⟩

private lemma ringHomComp_surjective_of_isPrimitiveRoot {p : ℕ} [Fact p.Prime]
    {K F' : Type*} [Field K] [Field F'] (f : K →+* F') {η : K}
    (hη : IsPrimitiveRoot η (p - 1)) :
    Function.Surjective (fun χ : MulChar (ZMod p) K ↦ χ.ringHomComp f) := by
  have hp : p.Prime := Fact.out
  have : NeZero (p - 1) := ⟨Nat.sub_ne_zero_of_lt hp.one_lt⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord_g : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime hp]
  intro χp
  have hpow : χp (g : ZMod p) ^ (p - 1) = 1 := by
    have hcard : (χp ^ Fintype.card (ZMod p)ˣ) (g : ZMod p) = 1 := by
      rw [MulChar.pow_card_eq_one, MulChar.one_apply_coe]
    simpa only [ZMod.card_units_eq_totient, Nat.totient_prime hp, MulChar.pow_apply_coe] using hcard
  obtain ⟨k, _, hk⟩ := (hη.map_of_injective f.injective).eq_pow_of_pow_eq_one hpow
  let uη : Kˣ := (hη.isUnit (Nat.sub_ne_zero_of_lt hp.one_lt)).unit
  have huη_pow : (uη ^ k) ^ orderOf g = 1 := by
    rw [hord_g, pow_right_comm, ← Units.val_eq_one, Units.val_pow_eq_pow_val,
      Units.val_pow_eq_pow_val, IsUnit.unit_spec, hη.pow_eq_one, one_pow]
  let φunit : (ZMod p)ˣ →* Kˣ := monoidHomOfForallMemZpowers hg (orderOf_dvd_of_pow_eq_one huη_pow)
  refine ⟨MulChar.ofUnitHom φunit, (MulChar.eq_iff hg _ _).mpr ?_⟩
  rw [MulChar.ringHomComp_apply, MulChar.ofUnitHom_coe,
    show φunit g = uη ^ k from monoidHomOfForallMemZpowers_apply_gen hg _,
    Units.val_pow_eq_pow_val, IsUnit.unit_spec, map_pow, hk]

private lemma ringHomComp_toFinset_eq_map {p n : ℕ}
    {K F' : Type*} [Field K] [Field F'] (f : K →+* F')
    (hsurj : Function.Surjective (fun χ : MulChar (ZMod p) K ↦ χ.ringHomComp f)) :
    (Set.toFinite {χ : MulChar (ZMod p) F' | χ ^ n = 1}).toFinset =
      (Set.toFinite {χ : MulChar (ZMod p) K | χ ^ n = 1}).toFinset.map
        ⟨fun χ ↦ χ.ringHomComp f, MulChar.injective_ringHomComp f.injective⟩ := by
  ext χ'
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_map,
    Function.Embedding.coeFn_mk]
  refine ⟨fun hχ' ↦ ?_, fun ⟨χ, hχ, hEq⟩ ↦ hEq ▸ by
    rw [MulChar.ringHomComp_pow, hχ, MulChar.ringHomComp_one]⟩
  obtain ⟨χ, rfl⟩ := hsurj χ'
  refine ⟨χ, ?_, rfl⟩
  dsimp only at hχ' ⊢
  rw [MulChar.ringHomComp_pow] at hχ'
  exact (MulChar.ringHomComp_eq_one_iff f.injective).mp hχ'

/-- **Davenport–Hasse Gauss-sum product formula over `ℂ`** (under standard Lean axioms,
`Set.Finite.toFinset` form, requiring no `Fintype` or `DecidablePred` instance on
`MulChar (ZMod p) ℂ`): for any prime `p`, positive divisor `n ∣ p - 1`, `ψ : MulChar (ZMod p) ℂ`,
and primitive `p`-th root of unity `ζ ∈ ℂ`,
`∏_{χ^n = 1} g(χψ, ψ_ζ) = -g(ψ^n, ψ_ζ) ψ(n^{-n}) ∏_{χ^n = 1} g(χ, ψ_ζ)`. -/
theorem davenportHasse_prod_complex_toFinset {p : ℕ} [Fact p.Prime] {n : ℕ} (hn1 : 1 ≤ n)
    (hn : n ∣ p - 1) (ψ : MulChar (ZMod p) ℂ) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) :
    ∏ χ ∈ (Set.toFinite {χ : MulChar (ZMod p) ℂ | χ ^ n = 1}).toFinset,
        gaussSum (χ * ψ) (AddChar.zmodChar p hζ.pow_eq_one) =
      -gaussSum (ψ ^ n) (AddChar.zmodChar p hζ.pow_eq_one) * ψ ((n : ZMod p) ^ (-(n : ℤ))) *
        ∏ χ ∈ (Set.toFinite {χ : MulChar (ZMod p) ℂ | χ ^ n = 1}).toFinset,
          gaussSum χ (AddChar.zmodChar p hζ.pow_eq_one) := by
  have hp : p.Prime := Fact.out
  let η : ℂ := Complex.exp (2 * Real.pi * Complex.I / (p - 1 : ℕ))
  have hη : IsPrimitiveRoot η (p - 1) :=
    Complex.isPrimitiveRoot_exp (p - 1) (Nat.sub_ne_zero_of_lt hp.one_lt)
  let K := IntermediateField.adjoin ℚ ({ζ, η} : Set ℂ)
  let _ : Algebra.IsAlgebraic ℚ K := IntermediateField.isAlgebraic_adjoin_pair
    (isIntegral_of_pow_eq_one hp.pos hζ.pow_eq_one)
    (isIntegral_of_pow_eq_one (Nat.sub_pos_of_lt hp.one_lt) hη.pow_eq_one)
  let φ' : K →+* ℂ_[p] := (IsAlgClosed.lift : K →ₐ[ℚ] ℂ_[p]).toRingHom
  let ζK : K := ⟨ζ, IntermediateField.subset_adjoin ℚ {ζ, η} (by simp)⟩
  let ηK : K := ⟨η, IntermediateField.subset_adjoin ℚ {ζ, η} (by simp)⟩
  have hζK : IsPrimitiveRoot ζK p :=
    IsPrimitiveRoot.of_map_of_injective (by simpa [ζK] using hζ) K.val.injective
  have hηK : IsPrimitiveRoot ηK (p - 1) :=
    IsPrimitiveRoot.of_map_of_injective (by simpa [ηK] using hη) K.val.injective
  have hbijK := toIntermediateField_mulChar_bijective (p := p) (ζ := ζ) hη
  obtain ⟨ψK, rfl⟩ := hbijK.2 ψ
  have hK_eq :
      ∏ χ ∈ (Set.toFinite {χ : MulChar (ZMod p) K | χ ^ n = 1}).toFinset,
          gaussSum (χ * ψK) (AddChar.zmodChar p hζK.pow_eq_one) =
        -gaussSum (ψK ^ n) (AddChar.zmodChar p hζK.pow_eq_one) *
          ψK ((n : ZMod p) ^ (-(n : ℤ))) *
          ∏ χ ∈ (Set.toFinite {χ : MulChar (ZMod p) K | χ ^ n = 1}).toFinset,
            gaussSum χ (AddChar.zmodChar p hζK.pow_eq_one) := by
    apply φ'.injective
    have hT_p := ringHomComp_toFinset_eq_map (n := n) φ'
      (ringHomComp_surjective_of_isPrimitiveRoot φ' hηK)
    have hdh := davenportHasse_prod_padicComplex hn1 hn (ψK.ringHomComp φ')
      (hζK.map_of_injective φ'.injective)
    rw [hT_p, Finset.prod_map, Finset.prod_map] at hdh
    simp only [map_mul, map_neg, map_prod, ringHom_gaussSum, compAddChar_zmodChar,
      ringHomComp_mul, ringHomComp_pow] at hdh ⊢
    simpa [Function.Embedding.coeFn_mk] using hdh
  have h_id_C := congrArg K.val.toRingHom hK_eq
  rw [ringHomComp_toFinset_eq_map (n := n) K.val.toRingHom hbijK.2, Finset.prod_map,
    Finset.prod_map]
  simp only [map_mul, map_neg, map_prod, ringHom_gaussSum, compAddChar_zmodChar,
    ringHomComp_mul, ringHomComp_pow] at h_id_C ⊢
  simpa [ζK, Function.Embedding.coeFn_mk] using h_id_C

/-- **Davenport–Hasse Gauss-sum product formula over `ℂ`** (under standard Lean axioms):
for any prime `p`, positive divisor `n ∣ p - 1`, `ψ : MulChar (ZMod p) ℂ`, and primitive
`p`-th root of unity `ζ ∈ ℂ`,
\[
  \prod_{\chi^n = 1} g(\chi \psi, \psi_\zeta) =
    -g(\psi^n, \psi_\zeta)\,\psi(n^{-n}) \prod_{\chi^n = 1} g(\chi, \psi_\zeta).
\] -/
theorem davenportHasse_prod_complex {p : ℕ} [Fact p.Prime] {n : ℕ} (hn1 : 1 ≤ n)
    (hn : n ∣ p - 1)
    [Fintype (MulChar (ZMod p) ℂ)]
    [DecidablePred (fun χ : MulChar (ZMod p) ℂ ↦ χ ^ n = 1)]
    (ψ : MulChar (ZMod p) ℂ) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) :
    ∏ χ ∈ Finset.univ.filter (fun χ : MulChar (ZMod p) ℂ ↦ χ ^ n = 1),
        gaussSum (χ * ψ) (AddChar.zmodChar p hζ.pow_eq_one) =
      -gaussSum (ψ ^ n) (AddChar.zmodChar p hζ.pow_eq_one) * ψ ((n : ZMod p) ^ (-(n : ℤ))) *
        ∏ χ ∈ Finset.univ.filter (fun χ : MulChar (ZMod p) ℂ ↦ χ ^ n = 1),
          gaussSum χ (AddChar.zmodChar p hζ.pow_eq_one) := by
  have hfilt :
      Finset.univ.filter (fun χ : MulChar (ZMod p) ℂ ↦ χ ^ n = 1) =
        (Set.toFinite {χ : MulChar (ZMod p) ℂ | χ ^ n = 1}).toFinset := by
    ext χ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.Finite.mem_toFinset]; rfl
  rw [hfilt]
  exact davenportHasse_prod_complex_toFinset hn1 hn ψ hζ

/-- Sharpness witness (under standard Lean axioms) for `n ∣ p - 1` in
`MulChar.davenportHasse_prod_complex`:
at `p = 3` and `n = 3` (`¬ 3 ∣ 2`), `(3 : ZMod 3) = 0` forces the RHS at `ψ = 1` to vanish while
the LHS equals `gaussSum 1 _ = -1 ≠ 0`. -/
theorem not_davenportHasse_prod_complex_of_not_dvd :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    ∃ (ψ : MulChar (ZMod 3) ℂ) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 3),
      ∏ χ ∈ (Set.toFinite {χ : MulChar (ZMod 3) ℂ | χ ^ 3 = 1}).toFinset,
          gaussSum (χ * ψ) (AddChar.zmodChar 3 hζ.pow_eq_one) ≠
        -gaussSum (ψ ^ 3) (AddChar.zmodChar 3 hζ.pow_eq_one) * ψ ((3 : ZMod 3) ^ (-(3 : ℤ))) *
          ∏ χ ∈ (Set.toFinite {χ : MulChar (ZMod 3) ℂ | χ ^ 3 = 1}).toFinset,
            gaussSum χ (AddChar.zmodChar 3 hζ.pow_eq_one) := by
  classical
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine ⟨1, Complex.exp (2 * Real.pi * Complex.I / 3),
    Complex.isPrimitiveRoot_exp 3 (by decide), ?_⟩
  have hζ := Complex.isPrimitiveRoot_exp 3 (by decide)
  have hu2 : ∀ u : (ZMod 3)ˣ, u ^ 2 = 1 := by decide
  have hset : (Set.toFinite {χ : MulChar (ZMod 3) ℂ | χ ^ 3 = 1}).toFinset = {1} := by
    ext χ
    rw [Set.Finite.mem_toFinset, Finset.mem_singleton]
    refine ⟨fun hχ ↦ ?_, fun h ↦ by rw [Set.mem_ofPred_eq, h, one_pow]⟩
    have h2 : χ ^ 2 = 1 := MulChar.ext fun u ↦ by
      rw [MulChar.pow_apply_coe, ← map_pow, ← Units.val_pow_eq_pow_val, hu2 u, Units.val_one,
        MulChar.map_one, MulChar.one_apply_coe]
    have h1 : χ = χ ^ 3 * (χ ^ 2)⁻¹ := by rw [pow_succ', mul_inv_cancel_right]
    rw [Set.mem_ofPred_eq] at hχ
    rw [h1, hχ, h2, inv_one, mul_one]
  have hadd_prim := AddChar.zmodChar_primitive_of_primitive_root 3 hζ
  have hadd_ne : AddChar.zmodChar 3 hζ.pow_eq_one ≠ 1 :=
    fun h1 ↦ hadd_prim one_ne_zero (by simp [h1])
  rw [hset, Finset.prod_singleton, one_mul, one_pow, gaussSum_one_left hadd_ne]
  have h3pow : (3 : ZMod 3) ^ (-3 : ℤ) = 0 := by rw [show (3 : ZMod 3) = 0 by decide]; simp
  rw [h3pow, MulChar.map_zero, mul_zero, zero_mul]
  norm_num

end DavenportHasseComplex

end PaperLib.MulChar
