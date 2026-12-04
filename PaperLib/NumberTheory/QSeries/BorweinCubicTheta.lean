module

public import PaperLib.NumberTheory.QSeries.JacobiTripleProduct
public import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries

import PaperLib.NumberTheory.QSeries.MacdonaldA2
import PaperLib.NumberTheory.QSeries.ThetaAsymptotics

/-!
# Borwein's Cubic Theta Function $a(q)$ and the $3$-Dissection of Euler's Cube

This module defines Borwein's cubic theta function
$$a(X) := \sum_{j, k \in \mathbb{Z}} X^{j^2 + j k + k^2} \in R[\![X]\!]$$
genuinely as the generating series of representations by the hexagonal ($A_2$) lattice quadratic
form $j^2 + j k + k^2$ over an arbitrary semiring $R$, and proves the characteristic-free
$3$-dissection identity of Euler's cube $E(X)^3 = \mathrm{pentagonalSeries}\,R^3$ over any
commutative ring $R$:
$$a(X) E(X) = \mathrm{dissect}_{3, 0}\bigl(E(X)^3\bigr)$$
and
$$E(X)^3 = a(X^3) E(X^3) - 3 X E(X^9)^3.$$

The proof derives the integer-coefficient identity by specializing Macdonald's $\mathrm{A}_2^{(1)}$
theta identity (`QSeries.tsum_macdonaldA2_chi`) at $Q = q^3, x = y = q$ for $q \in (0, 1/2)$,
combining it with the $q$-Pochhammer mod-$3$ product splitting and an explicit lattice bijection
between representations of $k$ and $3 k$ by $j^2 + j k + k^2$, and lifting to arbitrary commutative
rings by base change along $\mathbb{Z} \to R$. All proofs use standard Lean axioms only.

## Main declarations

* `PowerSeries.cubicLatticePoints`, `PowerSeries.cubicLatticePoints_def`,
  `PowerSeries.mem_cubicLatticePoints`: the finite set of pairs $(j, k) \in \mathbb{Z}^2$
  satisfying $j^2 + j k + k^2 = n$.
* `PowerSeries.borweinCubicThetaA`, `PowerSeries.borweinCubicThetaA_def`,
  `PowerSeries.coeff_borweinCubicThetaA`, `PowerSeries.constantCoeff_borweinCubicThetaA`,
  `PowerSeries.map_borweinCubicThetaA`, `PowerSeries.isUnit_borweinCubicThetaA`: Borwein's cubic
  theta series $a(X)$ and its basic formal power series API.
* `PowerSeries.hasSum_borweinCubicThetaA`, `PowerSeries.borweinCubicThetaA_eq_tsum`: unconditional
  bilateral lattice summation in `PowerSeries.WithPiTopology`.
* `PowerSeries.borweinCubicThetaA_low_coeffs`: concrete low-degree coefficients
  $[X^0, X^1, X^2, X^3, X^4]\,a(X) = (1, 6, 0, 6, 6)$.
* `PowerSeries.borweinCubicThetaA_mul_pentagonalSeries`: the $3$-dissection identity
  $a(X) E(X) = \mathrm{dissect}_{3, 0}(E(X)^3)$ over any commutative ring $R$.
* `PowerSeries.pentagonalSeries_cube_eq_dissect_three`: the complete $3$-dissection
  $E(X)^3 = a(X^3) E(X^3) - 3 X E(X^9)^3$ over any commutative ring $R$.
-/

public section

namespace PowerSeries

open scoped PowerSeries.WithPiTopology

/-! ### Part 1: Hexagonal Lattice Points and Borwein's Cubic Theta Function $a(X)$ -/

section LatticeAndDef

private lemma hexQuad_nonneg (j k : ℤ) : 0 ≤ j ^ 2 + j * k + k ^ 2 := by
  have h : 4 * (j ^ 2 + j * k + k ^ 2) = (2 * j + k) ^ 2 + 3 * k ^ 2 := by ring
  nlinarith [sq_nonneg (2 * j + k), sq_nonneg k]

private lemma hexQuad_coord_bound {n : ℕ} {x : ℤ} (h : 3 * x ^ 2 ≤ 4 * (n : ℤ)) :
    -(2 * (n : ℤ)) ≤ x ∧ x ≤ 2 * (n : ℤ) := by
  constructor <;> by_contra hlt <;> push Not at hlt
  · have hle : x ≤ -(2 * (n : ℤ)) - 1 := by omega
    have hsq : (2 * (n : ℤ) + 1) ^ 2 ≤ x ^ 2 := by nlinarith
    nlinarith
  · have hge : 2 * (n : ℤ) + 1 ≤ x := by omega
    have hsq : (2 * (n : ℤ) + 1) ^ 2 ≤ x ^ 2 := by nlinarith
    nlinarith

/-- The finite set of integer lattice points $(j, k) \in \mathbb{Z}^2$ satisfying
$j^2 + j k + k^2 = n$. -/
@[expose] def cubicLatticePoints (n : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(2 * (n : ℤ))) (2 * (n : ℤ)) ×ˢ
    Finset.Icc (-(2 * (n : ℤ))) (2 * (n : ℤ))).filter
      fun p ↦ p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 = (n : ℤ)

/-- Explicit unfolding of `PowerSeries.cubicLatticePoints`. -/
theorem cubicLatticePoints_def (n : ℕ) :
    cubicLatticePoints n =
      (Finset.Icc (-(2 * (n : ℤ))) (2 * (n : ℤ)) ×ˢ
        Finset.Icc (-(2 * (n : ℤ))) (2 * (n : ℤ))).filter
          fun p ↦ p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 = (n : ℤ) := rfl

/-- Membership characterization for `PowerSeries.cubicLatticePoints`. -/
@[simp, grind =]
theorem mem_cubicLatticePoints {n : ℕ} {p : ℤ × ℤ} :
    p ∈ cubicLatticePoints n ↔ p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 = (n : ℤ) := by
  rw [cubicLatticePoints_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨⟨?_, ?_⟩, h⟩⟩
  · refine hexQuad_coord_bound ?_
    have h4 : 4 * (p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2) = (2 * p.2 + p.1) ^ 2 + 3 * p.1 ^ 2 := by ring
    nlinarith [sq_nonneg (2 * p.2 + p.1)]
  · refine hexQuad_coord_bound ?_
    have h4 : 4 * (p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2) = (2 * p.1 + p.2) ^ 2 + 3 * p.2 ^ 2 := by ring
    nlinarith [sq_nonneg (2 * p.1 + p.2)]

private lemma cubicLatticePoints_zero_card : (cubicLatticePoints 0).card = 1 := by
  decide

private lemma cubicLatticePoints_one_card : (cubicLatticePoints 1).card = 6 := by
  decide

private lemma cubicLatticePoints_two_card : (cubicLatticePoints 2).card = 0 := by
  decide

private lemma cubicLatticePoints_three_card : (cubicLatticePoints 3).card = 6 := by
  decide

private lemma cubicLatticePoints_four_card : (cubicLatticePoints 4).card = 6 := by
  decide

/-- Borwein's cubic theta function
$a(X) = \sum_{j, k \in \mathbb{Z}} X^{j^2 + j k + k^2} \in R[\![X]\!]$. -/
@[expose] noncomputable def borweinCubicThetaA (R : Type*) [Semiring R] : R⟦X⟧ :=
  mk fun n ↦ ((cubicLatticePoints n).card : R)

/-- Explicit unfolding of `PowerSeries.borweinCubicThetaA`. -/
lemma borweinCubicThetaA_def (R : Type*) [Semiring R] :
    borweinCubicThetaA R = mk fun n ↦ ((cubicLatticePoints n).card : R) := rfl

/-- The $n$-th coefficient of `borweinCubicThetaA R` is the number of integer solutions to
$j^2 + j k + k^2 = n$, cast to `R`. -/
@[simp, grind =]
lemma coeff_borweinCubicThetaA (R : Type*) [Semiring R] (n : ℕ) :
    coeff n (borweinCubicThetaA R) = ((cubicLatticePoints n).card : R) :=
  coeff_mk n _

/-- The constant term of `borweinCubicThetaA R` is $1$. -/
@[simp, grind =]
lemma constantCoeff_borweinCubicThetaA (R : Type*) [Semiring R] :
    constantCoeff (borweinCubicThetaA R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_borweinCubicThetaA, cubicLatticePoints_zero_card,
    Nat.cast_one]

/-- Base change of `borweinCubicThetaA` along any semiring homomorphism. -/
theorem map_borweinCubicThetaA {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) :
    map φ (borweinCubicThetaA R) = borweinCubicThetaA S := by
  ext n
  simp

/-- `borweinCubicThetaA R` is a unit in `R⟦X⟧` over any commutative ring `R`. -/
theorem isUnit_borweinCubicThetaA (R : Type*) [CommRing R] : IsUnit (borweinCubicThetaA R) := by
  rw [isUnit_iff_constantCoeff, constantCoeff_borweinCubicThetaA]
  exact isUnit_one

/-- Unconditional bilateral lattice sum for `borweinCubicThetaA R` in
`PowerSeries.WithPiTopology`. -/
theorem hasSum_borweinCubicThetaA (R : Type*) [Semiring R] [TopologicalSpace R] :
    HasSum (fun p : ℤ × ℤ ↦ (X : R⟦X⟧) ^ (p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2).natAbs)
      (borweinCubicThetaA R) := by
  rw [WithPiTopology.hasSum_iff_hasSum_coeff]
  intro n
  have hsum : ∑ p ∈ cubicLatticePoints n,
      coeff n ((X : R⟦X⟧) ^ (p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2).natAbs) =
      coeff n (borweinCubicThetaA R) := by
    rw [coeff_borweinCubicThetaA]
    calc
      ∑ p ∈ cubicLatticePoints n,
          coeff n ((X : R⟦X⟧) ^ (p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2).natAbs)
        = ∑ _p ∈ cubicLatticePoints n, (1 : R) := by
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          rw [mem_cubicLatticePoints] at hp
          rw [hp, Int.natAbs_natCast, coeff_X_pow_self]
      _ = ((cubicLatticePoints n).card : R) := by simp
  rw [← hsum]
  refine hasSum_sum_of_ne_finset_zero fun p hp ↦ ?_
  rw [coeff_X_pow]
  have hne : n ≠ (p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2).natAbs := by
    intro heq
    apply hp
    rw [mem_cubicLatticePoints]
    have hnn := hexQuad_nonneg p.1 p.2
    have hcast : ((p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2).natAbs : ℤ) =
        p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 := Int.natAbs_of_nonneg hnn
    omega
  simp [hne]

/-- `tsum` representation of `borweinCubicThetaA R` in `PowerSeries.WithPiTopology`. -/
theorem borweinCubicThetaA_eq_tsum (R : Type*) [Semiring R] [TopologicalSpace R] [T2Space R] :
    borweinCubicThetaA R =
      ∑' p : ℤ × ℤ, (X : R⟦X⟧) ^ (p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2).natAbs :=
  (hasSum_borweinCubicThetaA R).tsum_eq.symm

/-- Non-vacuity witness: the first five coefficients of `borweinCubicThetaA R` are
`1, 6, 0, 6, 6`. -/
theorem borweinCubicThetaA_low_coeffs (R : Type*) [Semiring R] :
    coeff 0 (borweinCubicThetaA R) = 1 ∧ coeff 1 (borweinCubicThetaA R) = 6 ∧
      coeff 2 (borweinCubicThetaA R) = 0 ∧ coeff 3 (borweinCubicThetaA R) = 6 ∧
      coeff 4 (borweinCubicThetaA R) = 6 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [coeff_borweinCubicThetaA, cubicLatticePoints_zero_card]; norm_num
  · rw [coeff_borweinCubicThetaA, cubicLatticePoints_one_card]; norm_num
  · rw [coeff_borweinCubicThetaA, cubicLatticePoints_two_card]; norm_num
  · rw [coeff_borweinCubicThetaA, cubicLatticePoints_three_card]; norm_num
  · rw [coeff_borweinCubicThetaA, cubicLatticePoints_four_card]; norm_num

end LatticeAndDef

/-! ### Part 2: Lattice Bijection and Analytic $3$-Dissection via Macdonald $\mathrm{A}_2^{(1)}$ -/

section AnalyticDissection

private def macA2Coeff (n : ℕ) : ℤ :=
  ∑ p ∈ cubicLatticePoints n, QSeries.macdonaldA2Chi (p.1 - p.2)

private lemma cubicLatticePoints_three_mul_mod {k : ℕ} {p : ℤ × ℤ}
    (hp : p ∈ cubicLatticePoints (3 * k)) : (p.1 - p.2) % 3 = 0 := by
  rw [mem_cubicLatticePoints] at hp
  set d : ℤ := p.1 - p.2
  have hd_sq : d ^ 2 = 3 * ((k : ℤ) - p.1 * p.2) := by
    dsimp only [d]
    push_cast at hp
    linarith
  have hmod3 : (d % 3) ^ 2 % 3 = 0 := by
    have h1 : d ^ 2 % 3 = 0 := by omega
    have h2 : d ^ 2 % 3 = (d % 3) ^ 2 % 3 := by
      rw [sq, sq, Int.mul_emod]
    omega
  have hlt := Int.emod_lt_of_pos d (by decide : (0 : ℤ) < 3)
  have hge := Int.emod_nonneg d (by decide : (3 : ℤ) ≠ 0)
  rcases (by omega : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2) with h | h | h
  · exact h
  · rw [h] at hmod3; norm_num at hmod3
  · rw [h] at hmod3; norm_num at hmod3

private lemma card_cubicLatticePoints_three_mul (k : ℕ) :
    (cubicLatticePoints (3 * k)).card = (cubicLatticePoints k).card := by
  symm
  refine Finset.card_nbij (fun q : ℤ × ℤ ↦ (q.1 - q.2, q.1 + 2 * q.2)) ?_ ?_ ?_
  · intro q hq
    rw [Finset.mem_coe, mem_cubicLatticePoints] at hq ⊢
    push_cast
    linarith [show (q.1 - q.2) ^ 2 + (q.1 - q.2) * (q.1 + 2 * q.2) + (q.1 + 2 * q.2) ^ 2 =
      3 * (q.1 ^ 2 + q.1 * q.2 + q.2 ^ 2) by ring]
  · intro q₁ _ q₂ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (by omega) (by omega)
  · intro p hp
    have hp' : p ∈ cubicLatticePoints (3 * k) := hp
    have hmod := cubicLatticePoints_three_mul_mod hp'
    rw [mem_cubicLatticePoints] at hp'
    let v : ℤ := (p.2 - p.1) / 3
    let u : ℤ := p.1 + v
    have h3v : 3 * v = p.2 - p.1 := by omega
    have hquad : 3 * (u ^ 2 + u * v + v ^ 2) = p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 := by
      have hp2 : p.2 = p.1 + 3 * v := by omega
      dsimp only [u]
      rw [hp2]
      ring
    have huv : u ^ 2 + u * v + v ^ 2 = (k : ℤ) := by
      push_cast at hp'
      omega
    refine ⟨(u, v), ?_, ?_⟩
    · rw [Finset.mem_coe, mem_cubicLatticePoints]
      exact huv
    · dsimp only
      exact Prod.ext (by omega) (by omega)

private lemma macA2Coeff_three_mul (k : ℕ) :
    macA2Coeff (3 * k) = ((cubicLatticePoints k).card : ℤ) := by
  unfold macA2Coeff
  calc
    ∑ p ∈ cubicLatticePoints (3 * k), QSeries.macdonaldA2Chi (p.1 - p.2)
      = ∑ _p ∈ cubicLatticePoints (3 * k), (1 : ℤ) := by
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        exact QSeries.macdonaldA2Chi_of_emod_eq_zero (cubicLatticePoints_three_mul_mod hp)
    _ = ((cubicLatticePoints (3 * k)).card : ℤ) := by simp
    _ = ((cubicLatticePoints k).card : ℤ) := by rw [card_cubicLatticePoints_three_mul]

private lemma macdonaldA2Term_real_eq {q : ℝ} (hq0 : q ≠ 0) (p : ℤ × ℤ) :
    QSeries.macdonaldA2Term (q ^ 3) q q p =
      (QSeries.macdonaldA2Chi (p.1 + p.2) : ℝ) * q ^ (p.1 ^ 2 - p.1 * p.2 + p.2 ^ 2).natAbs := by
  by_cases h2 : (p.1 + p.2) % 3 = 2
  · rw [QSeries.macdonaldA2Term_of_emod_eq_two _ _ _ h2,
      QSeries.macdonaldA2Chi_of_emod_eq_two h2, Int.cast_zero, zero_mul]
  · rw [QSeries.macdonaldA2Term_def]
    have h3 := QSeries.three_mul_macdonaldA2Exp h2
    have hnn : 0 ≤ p.1 ^ 2 - p.1 * p.2 + p.2 ^ 2 := by
      have h := hexQuad_nonneg p.1 (-p.2)
      linarith
    have hpow : (q ^ 3) ^ QSeries.macdonaldA2Exp p.1 p.2 * q ^ p.1 * q ^ p.2 =
        q ^ (p.1 ^ 2 - p.1 * p.2 + p.2 ^ 2).natAbs := by
      rw [← zpow_natCast q 3, ← zpow_mul, ← zpow_add₀ hq0, ← zpow_add₀ hq0]
      have hexp : ((3 : ℕ) : ℤ) * QSeries.macdonaldA2Exp p.1 p.2 + p.1 + p.2 =
          ((p.1 ^ 2 - p.1 * p.2 + p.2 ^ 2).natAbs : ℤ) := by
        rw [Int.natAbs_of_nonneg hnn]
        norm_num
        linarith
      rw [hexp, zpow_natCast]
    rw [mul_assoc, mul_assoc, ← mul_assoc ((q ^ 3) ^ _), hpow]

private lemma macdonaldA2_product_real {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (∑' p : ℤ × ℤ, QSeries.macdonaldA2Term (q ^ 3) q q p) *
        TauCeti.qPochhammerInf (q ^ 3) (q ^ 3) =
      TauCeti.qPochhammerInf q q ^ 3 := by
  have hqne : q ≠ 0 := ne_of_gt hq0
  have hqn : ‖q‖ < 1 := by rw [Real.norm_of_nonneg hq0.le]; exact hq1
  have hq3n : ‖q ^ 3‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hqn (by decide)
  rw [QSeries.tsum_macdonaldA2_chi hq3n hqne hqne]
  rw [TauCeti.qTheta_eq_qPochhammerInf_mul hq3n q,
    TauCeti.qTheta_eq_qPochhammerInf_mul hq3n (q * q)]
  have h1 : q ^ 3 * q⁻¹ = q ^ 2 := by field_simp
  have h2 : q * q = q ^ 2 := by ring
  have h3 : q ^ 3 * (q ^ 2)⁻¹ = q := by field_simp
  rw [h1, h2, h3]
  have hsplit := QCalculus.qPochhammerInf_eq_mul_cube q hqn
  rw [show q * q = q ^ 2 by ring, show q * q ^ 2 = q ^ 3 by ring] at hsplit
  rw [hsplit]
  ring

private lemma macdonaldA2_tsum_eq_macA2Coeff {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (∑' p : ℤ × ℤ, QSeries.macdonaldA2Term (q ^ 3) q q p) =
      ∑' n : ℕ, (macA2Coeff n : ℝ) * q ^ n ∧
    Summable fun n : ℕ ↦ ‖(macA2Coeff n : ℝ) * q ^ n‖ := by
  have hqne : q ≠ 0 := ne_of_gt hq0
  have hq3n : ‖q ^ 3‖ < 1 := by
    rw [norm_pow, Real.norm_of_nonneg hq0.le]
    exact pow_lt_one₀ hq0.le hq1 (by decide)
  let e : ℤ × ℤ ≃ ℤ × ℤ := Equiv.prodCongr (Equiv.refl ℤ) (Equiv.neg ℤ)
  let g : ℤ × ℤ → ℝ := fun p ↦
    (QSeries.macdonaldA2Chi (p.1 - p.2) : ℝ) * q ^ (p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2).natAbs
  have hg_eq : ∀ p : ℤ × ℤ, g p = QSeries.macdonaldA2Term (q ^ 3) q q (e p) := fun p ↦ by
    dsimp only [g, e, Equiv.prodCongr_apply, Equiv.refl_apply, Equiv.neg_apply, Prod.map_apply]
    rw [macdonaldA2Term_real_eq hqne]
    change (QSeries.macdonaldA2Chi (p.1 - p.2) : ℝ) * q ^ (p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2).natAbs =
      (QSeries.macdonaldA2Chi (p.1 + -p.2) : ℝ) *
        q ^ (p.1 ^ 2 - p.1 * -p.2 + (-p.2) ^ 2).natAbs
    have h1 : p.1 + -p.2 = p.1 - p.2 := by ring
    have h2 : p.1 ^ 2 - p.1 * -p.2 + (-p.2) ^ 2 = p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 := by ring
    rw [h1, h2]
  have hsum_norm_g : Summable fun p : ℤ × ℤ ↦ ‖g p‖ := by
    have h0 := (QSeries.summable_norm_macdonaldA2Term hq3n hqne hqne).comp_injective e.injective
    exact h0.congr fun p ↦ by simp only [Function.comp_def, hg_eq]
  have hsum_g : Summable g := hsum_norm_g.of_norm
  let f : ℤ × ℤ → ℕ := fun p ↦ (p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2).natAbs
  have hfiber_sum : ∀ n : ℕ,
      (∑' p : { x : ℤ × ℤ // f x = n }, g p.1) = (macA2Coeff n : ℝ) * q ^ n := fun n ↦ by
    let eFiber : { p : ℤ × ℤ // p ∈ cubicLatticePoints n } ≃ { x : ℤ × ℤ // f x = n } :=
      { toFun := fun p ↦ ⟨p.1, by
          have hp := p.2
          rw [mem_cubicLatticePoints] at hp
          dsimp only [f]
          rw [hp, Int.natAbs_natCast]⟩
        invFun := fun x ↦ ⟨x.1, by
          rw [mem_cubicLatticePoints]
          have hx := x.2
          have hnn := hexQuad_nonneg x.1.1 x.1.2
          have hcast := Int.natAbs_of_nonneg hnn
          dsimp only [f] at hx
          omega⟩
        left_inv := fun p ↦ Subtype.ext rfl
        right_inv := fun x ↦ Subtype.ext rfl }
    rw [← eFiber.tsum_eq (fun p ↦ g p.1), tsum_fintype, Finset.univ_eq_attach]
    simp only [eFiber, Equiv.coe_fn_mk]
    rw [Finset.sum_attach (cubicLatticePoints n)]
    simp only [macA2Coeff, Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [mem_cubicLatticePoints] at hp
    simp only [g, hp, Int.natAbs_natCast]
  have hsum_sigma : Summable fun x : Σ n : ℕ, { x : ℤ × ℤ // f x = n } ↦ g x.2.1 :=
    (Equiv.sigmaFiberEquiv f).summable_iff.mpr hsum_g
  have htsum_eq : (∑' p : ℤ × ℤ, QSeries.macdonaldA2Term (q ^ 3) q q p) =
      ∑' n : ℕ, (macA2Coeff n : ℝ) * q ^ n := by
    rw [← e.tsum_eq (QSeries.macdonaldA2Term (q ^ 3) q q)]
    rw [tsum_congr (fun p ↦ (hg_eq p).symm)]
    rw [← (Equiv.sigmaFiberEquiv f).tsum_eq g]
    have hsub : ∀ n : ℕ, Summable fun p : { x : ℤ × ℤ // f x = n } ↦ g p.1 := fun n ↦
      hsum_g.comp_injective Subtype.val_injective
    have hsig := hsum_sigma.tsum_sigma' hsub
    simp only [Equiv.sigmaFiberEquiv_apply]
    exact hsig.trans (tsum_congr hfiber_sum)
  have hsum_norm_sigma : Summable fun x : Σ n : ℕ, { x : ℤ × ℤ // f x = n } ↦ ‖g x.2.1‖ :=
    (Equiv.sigmaFiberEquiv f).summable_iff.mpr hsum_norm_g
  have hnorm_le : ∀ n : ℕ,
      ‖(macA2Coeff n : ℝ) * q ^ n‖ ≤ ∑' p : { x : ℤ × ℤ // f x = n }, ‖g p.1‖ := fun n ↦ by
    rw [← hfiber_sum n]
    have hsub : Summable fun p : { x : ℤ × ℤ // f x = n } ↦ ‖g p.1‖ :=
      hsum_norm_g.comp_injective Subtype.val_injective
    exact norm_tsum_le_tsum_norm hsub
  have hsum_norm : Summable fun n : ℕ ↦ ‖(macA2Coeff n : ℝ) * q ^ n‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm_le hsum_norm_sigma.sigma
  exact ⟨htsum_eq, hsum_norm⟩

private lemma pentagonal_real_tsum {r : ℝ} (hr : ‖r‖ < 1) :
    (∑' n : ℕ, ((coeff n (pentagonalSeries ℤ) : ℤ) : ℝ) * r ^ n) =
      TauCeti.qPochhammerInf r r ∧
    Summable fun n : ℕ ↦ ‖((coeff n (pentagonalSeries ℤ) : ℤ) : ℝ) * r ^ n‖ := by
  have ha_norm : Summable fun n : ℕ ↦
      ‖((coeff n (pentagonalSeries ℤ) : ℤ) : ℝ) * r ^ n‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (summable_geometric_of_lt_one (norm_nonneg r) hr)
    rw [norm_mul, norm_pow]
    have hc : ‖((coeff n (pentagonalSeries ℤ) : ℤ) : ℝ)‖ ≤ 1 := by
      by_cases hn : n ∈ Set.range pentagonal
      · obtain ⟨k, rfl⟩ := hn
        rw [coeff_pentagonalSeries_pentagonal, Int.coe_negOnePow, Int.cast_pow,
          Int.cast_neg, Int.cast_one, norm_pow, norm_neg, norm_one, one_pow]
      · rw [coeff_pentagonalSeries_eq_zero ℤ hn, Int.cast_zero, norm_zero]
        exact zero_le_one
    exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg r) n) hc
  have hsum : (∑' n : ℕ, ((coeff n (pentagonalSeries ℤ) : ℤ) : ℝ) * r ^ n) =
      TauCeti.qPochhammerInf r r := by
    have h0 : ∀ n : ℕ, n ∉ Set.range pentagonal →
        ((coeff n (pentagonalSeries ℤ) : ℤ) : ℝ) * r ^ n = 0 := fun n hn ↦ by
      rw [coeff_pentagonalSeries_eq_zero ℤ hn, Int.cast_zero, zero_mul]
    have hrew := ((pentagonal_injective.hasSum_iff h0).mpr ha_norm.of_norm.hasSum).tsum_eq
    rw [← QCalculus.tsum_pentagonal_eq_qPochhammerInf hr, ← hrew]
    refine tsum_congr fun k ↦ ?_
    dsimp only [Function.comp_def]
    rw [coeff_pentagonalSeries_pentagonal, Int.coe_negOnePow, Int.cast_pow,
      Int.cast_neg, Int.cast_one]
    have hexp : (k * (3 * k - 1) / 2 : ℤ) = (pentagonal k : ℤ) := (natCast_pentagonal k).symm
    have hsign : (-1 : ℝ) ^ k = (-1 : ℝ) ^ k.natAbs := by
      cases k with
      | ofNat n => simp
      | negSucc n =>
        have hna : (Int.negSucc n).natAbs = n + 1 := rfl
        rw [hna, Int.negSucc_eq, zpow_neg, ← Nat.cast_succ, zpow_natCast, ← inv_pow, inv_neg,
          inv_one]
    rw [hsign, hexp, zpow_natCast]
  exact ⟨hsum, ha_norm⟩

private lemma expand_three_pentagonal_real_tsum {q : ℝ} (hq : ‖q‖ < 1) :
    (∑' m : ℕ, ((coeff m (expand 3 (NeZero.ne 3) (pentagonalSeries ℤ)) : ℤ) : ℝ) * q ^ m) =
      TauCeti.qPochhammerInf (q ^ 3) (q ^ 3) ∧
    Summable fun m : ℕ ↦
      ‖((coeff m (expand 3 (NeZero.ne 3) (pentagonalSeries ℤ)) : ℤ) : ℝ) * q ^ m‖ := by
  have hq3 : ‖q ^ 3‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  obtain ⟨hP, hP_norm⟩ := pentagonal_real_tsum hq3
  have hinj : Function.Injective (fun n : ℕ ↦ 3 * n) := fun a b h ↦ by
    dsimp only at h
    omega
  have h0_norm : ∀ m : ℕ, m ∉ Set.range (fun n : ℕ ↦ 3 * n) →
      ‖((coeff m (expand 3 (NeZero.ne 3) (pentagonalSeries ℤ)) : ℤ) : ℝ) * q ^ m‖ = 0 := by
    intro m hm
    have hnd : ¬ (3 ∣ m) := fun ⟨n, hn⟩ ↦ hm ⟨n, hn.symm⟩
    rw [coeff_expand_of_not_dvd 3 (NeZero.ne 3) _ hnd, Int.cast_zero, zero_mul, norm_zero]
  have hsum_norm : Summable fun m : ℕ ↦
      ‖((coeff m (expand 3 (NeZero.ne 3) (pentagonalSeries ℤ)) : ℤ) : ℝ) * q ^ m‖ := by
    rw [← hinj.summable_iff h0_norm]
    refine hP_norm.congr fun n ↦ ?_
    simp only [Function.comp_def, coeff_expand_mul, ← pow_mul]
  have h0 : ∀ m : ℕ, m ∉ Set.range (fun n : ℕ ↦ 3 * n) →
      ((coeff m (expand 3 (NeZero.ne 3) (pentagonalSeries ℤ)) : ℤ) : ℝ) * q ^ m = 0 := by
    intro m hm
    have hnd : ¬ (3 ∣ m) := fun ⟨n, hn⟩ ↦ hm ⟨n, hn.symm⟩
    rw [coeff_expand_of_not_dvd 3 (NeZero.ne 3) _ hnd, Int.cast_zero, zero_mul]
  have hsum : (∑' m : ℕ,
      ((coeff m (expand 3 (NeZero.ne 3) (pentagonalSeries ℤ)) : ℤ) : ℝ) * q ^ m) =
      TauCeti.qPochhammerInf (q ^ 3) (q ^ 3) := by
    rw [← hP, ← ((hinj.hasSum_iff h0).mpr hsum_norm.of_norm.hasSum).tsum_eq]
    refine tsum_congr fun n ↦ ?_
    simp only [Function.comp_def, coeff_expand_mul, ← pow_mul]
  exact ⟨hsum, hsum_norm⟩

private lemma pentagonal_cube_real_tsum {q : ℝ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, ((coeff n (pentagonalSeries ℤ ^ 3) : ℤ) : ℝ) * q ^ n) =
      TauCeti.qPochhammerInf q q ^ 3 ∧
    Summable fun n : ℕ ↦ ‖((coeff n (pentagonalSeries ℤ ^ 3) : ℤ) : ℝ) * q ^ n‖ := by
  obtain ⟨hP, hP_norm⟩ := pentagonal_real_tsum hq
  let a : ℕ → ℝ := fun n ↦ ((coeff n (pentagonalSeries ℤ) : ℤ) : ℝ) * q ^ n
  let b : ℕ → ℝ := fun n ↦ ((coeff n (pentagonalSeries ℤ ^ 2) : ℤ) : ℝ) * q ^ n
  let c : ℕ → ℝ := fun n ↦ ((coeff n (pentagonalSeries ℤ ^ 3) : ℤ) : ℝ) * q ^ n
  have hb_eq : ∀ n : ℕ, b n = ∑ kl ∈ Finset.antidiagonal n, a kl.1 * a kl.2 := fun n ↦ by
    dsimp only [a, b]
    rw [sq, coeff_mul, Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl ↦ ?_
    rw [Finset.mem_antidiagonal] at hkl
    rw [Int.cast_mul, ← hkl, pow_add]; ring
  have hb_norm : Summable fun n : ℕ ↦ ‖b n‖ :=
    (summable_norm_sum_mul_antidiagonal_of_summable_norm hP_norm hP_norm).congr fun n ↦ by
      rw [hb_eq]
  have hP2 : (∑' n : ℕ, b n) = TauCeti.qPochhammerInf q q ^ 2 := by
    rw [sq, ← hP, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hP_norm hP_norm]
    exact tsum_congr hb_eq
  have hc_eq : ∀ n : ℕ, c n = ∑ kl ∈ Finset.antidiagonal n, a kl.1 * b kl.2 := fun n ↦ by
    dsimp only [a, b, c]
    rw [show pentagonalSeries ℤ ^ 3 = pentagonalSeries ℤ * pentagonalSeries ℤ ^ 2 by ring,
      coeff_mul, Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl ↦ ?_
    rw [Finset.mem_antidiagonal] at hkl
    rw [Int.cast_mul, ← hkl, pow_add]; ring
  have hc_norm : Summable fun n : ℕ ↦ ‖c n‖ :=
    (summable_norm_sum_mul_antidiagonal_of_summable_norm hP_norm hb_norm).congr fun n ↦ by
      rw [hc_eq]
  have hP3 : (∑' n : ℕ, c n) = TauCeti.qPochhammerInf q q ^ 3 := by
    rw [show TauCeti.qPochhammerInf q q ^ 3 =
        TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf q q ^ 2 by ring,
      ← hP2, ← hP, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hP_norm hb_norm]
    exact tsum_congr hc_eq
  exact ⟨hP3, hc_norm⟩

private lemma real_power_series_coeff_eq_zero {e : ℕ → ℝ}
    (he : Summable fun n : ℕ ↦ ‖e n * (1 / 4 : ℝ) ^ n‖)
    (hzero : ∀ q : ℝ, 0 < q → q < 1 / 2 → (∑' n : ℕ, e n * q ^ n) = 0) :
    ∀ n : ℕ, e n = 0 := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    have hbound : ∀ q : ℝ, 0 < q → q ≤ 1 / 4 →
        ‖e N‖ ≤ q * ∑' k : ℕ, ‖e (k + (N + 1)) * (1 / 4 : ℝ) ^ k‖ := by
      intro q hq0 hq4
      have hq2 : q < 1 / 2 := by linarith
      have hsum_q_norm : Summable fun n : ℕ ↦ ‖e n * q ^ n‖ := by
        refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) he
        rw [norm_mul, norm_mul, norm_pow, norm_pow, Real.norm_of_nonneg hq0.le,
          Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 4)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq0.le hq4 n) (norm_nonneg _)
      have hsum_q : Summable fun n : ℕ ↦ e n * q ^ n := hsum_q_norm.of_norm
      have hsplit := hsum_q.sum_add_tsum_nat_add (N + 1)
      rw [hzero q hq0 hq2] at hsplit
      have hfin : ∑ m ∈ Finset.range (N + 1), e m * q ^ m = e N * q ^ N := by
        rw [Finset.sum_range_succ]
        have hprev : ∑ m ∈ Finset.range N, e m * q ^ m = 0 :=
          Finset.sum_eq_zero fun m hm ↦ by
            rw [ih m (Finset.mem_range.mp hm), zero_mul]
        rw [hprev, zero_add]
      rw [hfin] at hsplit
      have htail_eq : (∑' k : ℕ, e (k + (N + 1)) * q ^ (k + (N + 1))) =
          q ^ N * (q * ∑' k : ℕ, e (k + (N + 1)) * q ^ k) := by
        rw [← tsum_mul_left, ← tsum_mul_left]
        refine tsum_congr fun k ↦ ?_
        rw [pow_add, pow_succ]
        ring
      rw [htail_eq] at hsplit
      have hqN_ne : q ^ N ≠ 0 := pow_ne_zero N (ne_of_gt hq0)
      have heN : e N = -(q * ∑' k : ℕ, e (k + (N + 1)) * q ^ k) := by
        have hmul : q ^ N * (e N + q * ∑' k : ℕ, e (k + (N + 1)) * q ^ k) = 0 := by
          linarith
        have hadd : e N + q * ∑' k : ℕ, e (k + (N + 1)) * q ^ k = 0 :=
          (mul_eq_zero.mp hmul).resolve_left hqN_ne
        linarith
      have htail_norm_4 : Summable fun k : ℕ ↦ ‖e (k + (N + 1)) * (1 / 4 : ℝ) ^ k‖ := by
        have hshift := he.comp_injective (add_left_injective (N + 1))
        have hscaled := hshift.mul_left ((4 : ℝ) ^ (N + 1))
        refine hscaled.congr fun k ↦ ?_
        dsimp only [Function.comp_def]
        rw [norm_mul, norm_mul, norm_pow, norm_pow,
          Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 4)]
        have hcancel : (4 : ℝ) ^ (N + 1) * ((1 / 4 : ℝ) ^ (N + 1)) = 1 := by
          rw [← mul_pow]; norm_num
        calc
          (4 : ℝ) ^ (N + 1) * (‖e (k + (N + 1))‖ * (1 / 4 : ℝ) ^ (k + (N + 1)))
            = ‖e (k + (N + 1))‖ * (1 / 4 : ℝ) ^ k *
                ((4 : ℝ) ^ (N + 1) * (1 / 4 : ℝ) ^ (N + 1)) := by rw [pow_add]; ring
          _ = ‖e (k + (N + 1))‖ * (1 / 4 : ℝ) ^ k := by rw [hcancel, mul_one]
      have htail_norm_q : Summable fun k : ℕ ↦ ‖e (k + (N + 1)) * q ^ k‖ := by
        refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) htail_norm_4
        rw [norm_mul, norm_mul, norm_pow, norm_pow, Real.norm_of_nonneg hq0.le,
          Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 4)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq0.le hq4 k) (norm_nonneg _)
      calc
        ‖e N‖ = ‖q * ∑' k : ℕ, e (k + (N + 1)) * q ^ k‖ := by rw [heN, norm_neg]
        _ = q * ‖∑' k : ℕ, e (k + (N + 1)) * q ^ k‖ := by
          rw [norm_mul, Real.norm_of_nonneg hq0.le]
        _ ≤ q * ∑' k : ℕ, ‖e (k + (N + 1)) * q ^ k‖ :=
          mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm htail_norm_q) hq0.le
        _ ≤ q * ∑' k : ℕ, ‖e (k + (N + 1)) * (1 / 4 : ℝ) ^ k‖ := by
          refine mul_le_mul_of_nonneg_left ?_ hq0.le
          refine htail_norm_q.tsum_le_tsum (fun k ↦ ?_) htail_norm_4
          rw [norm_mul, norm_mul, norm_pow, norm_pow, Real.norm_of_nonneg hq0.le,
            Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 4)]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq0.le hq4 k) (norm_nonneg _)
    by_contra hne
    have hpos : 0 < ‖e N‖ := norm_pos_iff.mpr hne
    set C : ℝ := ∑' k : ℕ, ‖e (k + (N + 1)) * (1 / 4 : ℝ) ^ k‖
    have hC0 : 0 ≤ C := tsum_nonneg fun _ ↦ norm_nonneg _
    let q : ℝ := min (1 / 4 : ℝ) (‖e N‖ / (2 * (C + 1)))
    have hq0 : 0 < q := lt_min (by positivity) (by positivity)
    have hq4 : q ≤ 1 / 4 := min_le_left _ _
    have hq_le : q ≤ ‖e N‖ / (2 * (C + 1)) := min_le_right _ _
    have hle := hbound q hq0 hq4
    have hstrict : q * C < ‖e N‖ := by
      have h1 : q * C ≤ (‖e N‖ / (2 * (C + 1))) * C := mul_le_mul_of_nonneg_right hq_le hC0
      have h2 : (‖e N‖ / (2 * (C + 1))) * C < ‖e N‖ := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
        nlinarith
      exact lt_of_le_of_lt h1 h2
    linarith

private lemma macA2Coeff_conv_eq_coeff_pentagonal_cube (N : ℕ) :
    (∑ x ∈ Finset.antidiagonal N,
      macA2Coeff x.1 * coeff x.2 (expand 3 (NeZero.ne 3) (pentagonalSeries ℤ))) =
    coeff N (pentagonalSeries ℤ ^ 3) := by
  let e : ℕ → ℝ := fun n ↦
    ((∑ x ∈ Finset.antidiagonal n,
        macA2Coeff x.1 * coeff x.2 (expand 3 (NeZero.ne 3) (pentagonalSeries ℤ)) : ℤ) : ℝ) -
      ((coeff n (pentagonalSeries ℤ ^ 3) : ℤ) : ℝ)
  have hconv_eq : ∀ (q : ℝ) (n : ℕ),
      ((∑ x ∈ Finset.antidiagonal n,
          macA2Coeff x.1 * coeff x.2 (expand 3 (NeZero.ne 3) (pentagonalSeries ℤ)) : ℤ) : ℝ) *
        q ^ n =
      ∑ x ∈ Finset.antidiagonal n,
        ((macA2Coeff x.1 : ℝ) * q ^ x.1) *
          (((coeff x.2 (expand 3 (NeZero.ne 3) (pentagonalSeries ℤ)) : ℤ) : ℝ) * q ^ x.2) := by
    intro q n
    rw [Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [Finset.mem_antidiagonal] at hx
    rw [Int.cast_mul, ← hx, pow_add]; ring
  have he_summable : Summable fun n : ℕ ↦ ‖e n * (1 / 4 : ℝ) ^ n‖ := by
    have h4n : ‖(1 / 4 : ℝ)‖ < 1 := by norm_num
    obtain ⟨_, hA⟩ := macdonaldA2_tsum_eq_macA2Coeff (q := 1 / 4) (by norm_num) (by norm_num)
    obtain ⟨_, hE⟩ := expand_three_pentagonal_real_tsum h4n
    obtain ⟨_, hC⟩ := pentagonal_cube_real_tsum h4n
    have hAE : Summable fun n : ℕ ↦
        ‖((∑ x ∈ Finset.antidiagonal n,
          macA2Coeff x.1 * coeff x.2 (expand 3 (NeZero.ne 3) (pentagonalSeries ℤ)) : ℤ) : ℝ) *
          (1 / 4 : ℝ) ^ n‖ :=
      (summable_norm_sum_mul_antidiagonal_of_summable_norm hA hE).congr fun n ↦ by
        rw [hconv_eq]
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (hAE.add hC)
    dsimp only [e]
    rw [sub_mul]
    exact norm_sub_le _ _
  have he_zero : ∀ q : ℝ, 0 < q → q < 1 / 2 → (∑' n : ℕ, e n * q ^ n) = 0 := by
    intro q hq0 hq2
    have hq1 : q < 1 := by linarith
    have hqn : ‖q‖ < 1 := by rw [Real.norm_of_nonneg hq0.le]; exact hq1
    obtain ⟨hA_eq, hA_norm⟩ := macdonaldA2_tsum_eq_macA2Coeff hq0 hq1
    obtain ⟨hE_eq, hE_norm⟩ := expand_three_pentagonal_real_tsum hqn
    obtain ⟨hC_eq, hC_norm⟩ := pentagonal_cube_real_tsum hqn
    have hAE_norm : Summable fun n : ℕ ↦
        ‖((∑ x ∈ Finset.antidiagonal n,
          macA2Coeff x.1 * coeff x.2 (expand 3 (NeZero.ne 3) (pentagonalSeries ℤ)) : ℤ) : ℝ) *
          q ^ n‖ :=
      (summable_norm_sum_mul_antidiagonal_of_summable_norm hA_norm hE_norm).congr fun n ↦ by
        rw [hconv_eq]
    have hAE_sum : (∑' n : ℕ,
        ((∑ x ∈ Finset.antidiagonal n,
          macA2Coeff x.1 * coeff x.2 (expand 3 (NeZero.ne 3) (pentagonalSeries ℤ)) : ℤ) : ℝ) *
          q ^ n) = TauCeti.qPochhammerInf q q ^ 3 := by
      rw [← macdonaldA2_product_real hq0 hq1, hA_eq, ← hE_eq,
        tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hA_norm hE_norm]
      exact tsum_congr (hconv_eq q)
    have hsub : (∑' n : ℕ, e n * q ^ n) =
        (∑' n : ℕ,
          ((∑ x ∈ Finset.antidiagonal n,
            macA2Coeff x.1 * coeff x.2 (expand 3 (NeZero.ne 3) (pentagonalSeries ℤ)) : ℤ) : ℝ) *
            q ^ n) -
        ∑' n : ℕ, ((coeff n (pentagonalSeries ℤ ^ 3) : ℤ) : ℝ) * q ^ n := by
      simpa only [e, sub_mul] using hAE_norm.of_norm.tsum_sub hC_norm.of_norm
    rw [hsub, hAE_sum, hC_eq, sub_self]
  have hzeroN := real_power_series_coeff_eq_zero he_summable he_zero N
  have hR : ((∑ x ∈ Finset.antidiagonal N,
      macA2Coeff x.1 * coeff x.2 (expand 3 (NeZero.ne 3) (pentagonalSeries ℤ)) : ℤ) : ℝ) =
      ((coeff N (pentagonalSeries ℤ ^ 3) : ℤ) : ℝ) := sub_eq_zero.mp hzeroN
  exact_mod_cast hR

private theorem borweinCubicThetaA_mul_pentagonalSeries_int :
    borweinCubicThetaA ℤ * pentagonalSeries ℤ = dissect 3 0 (pentagonalSeries ℤ ^ 3) := by
  ext k
  rw [coeff_dissect, add_zero, ← macA2Coeff_conv_eq_coeff_pentagonal_cube (3 * k), coeff_mul]
  rw [← Finset.sum_filter_of_ne
    (p := fun x : ℕ × ℕ ↦ 3 ∣ x.2)
    (f := fun x : ℕ × ℕ ↦
      macA2Coeff x.1 * coeff x.2 (expand 3 (NeZero.ne 3) (pentagonalSeries ℤ)))
    fun x _ hne ↦ by
      by_contra hnd
      exact hne (by rw [coeff_expand_of_not_dvd 3 (NeZero.ne 3) _ hnd, mul_zero])]
  refine Finset.sum_nbij (fun y : ℕ × ℕ ↦ (3 * y.1, 3 * y.2)) ?_ ?_ ?_ ?_
  · intro y hy
    rw [Finset.mem_antidiagonal] at hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr (by omega), dvd_mul_right 3 y.2⟩
  · intro y₁ _ y₂ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (by omega) (by omega)
  · intro x hx
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_antidiagonal] at hx
    rcases hx with ⟨hsum, ⟨b, hb⟩⟩
    have ha : 3 ∣ x.1 := ⟨k - b, by omega⟩
    rcases ha with ⟨a, ha⟩
    exact ⟨(a, b), Finset.mem_coe.mpr (Finset.mem_antidiagonal.mpr (by omega)),
      Prod.ext ha.symm hb.symm⟩
  · intro y _
    rw [coeff_borweinCubicThetaA, ← macA2Coeff_three_mul, coeff_expand_mul]

private lemma map_pentagonalSeries' {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    map φ (pentagonalSeries R) = pentagonalSeries S := by
  ext n
  rw [coeff_map]
  by_cases hn : n ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := hn
    rw [coeff_pentagonalSeries_pentagonal, coeff_pentagonalSeries_pentagonal, map_intCast]
  · rw [coeff_pentagonalSeries_eq_zero R hn, coeff_pentagonalSeries_eq_zero S hn, map_zero]

/-- **3-dissection identity of Borwein's cubic theta function**: over any commutative ring `R`,
$a(X) E(X) = \mathrm{dissect}_{3, 0}(E(X)^3)$. -/
theorem borweinCubicThetaA_mul_pentagonalSeries (R : Type*) [CommRing R] :
    borweinCubicThetaA R * pentagonalSeries R = dissect 3 0 (pentagonalSeries R ^ 3) := by
  have h := congrArg (map (Int.castRingHom R)) borweinCubicThetaA_mul_pentagonalSeries_int
  rw [map_mul, map_borweinCubicThetaA, ← dissect_map, map_pow, map_pentagonalSeries'] at h
  exact h

end AnalyticDissection

/-! ### Part 3: Complete $3$-Dissection of Euler's Cube $E(X)^3$ -/

section DissectThree

private lemma tri_mod_three_cases (k : ℕ) :
    (k % 3 = 0 ∧ (k * (k + 1) / 2) % 3 = 0) ∨
    (k % 3 = 1 ∧ k * (k + 1) / 2 = 9 * ((k / 3) * (k / 3 + 1) / 2) + 1) ∨
    (k % 3 = 2 ∧ (k * (k + 1) / 2) % 3 = 0) := by
  have hdiv : 2 * (k * (k + 1) / 2) = k * (k + 1) :=
    Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self k))
  set m := k / 3
  have hm_div : 2 * (m * (m + 1) / 2) = m * (m + 1) :=
    Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self m))
  have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · left
    refine ⟨h0, ?_⟩
    have hk : k = 3 * m := by omega
    have hcalc : k * (k + 1) = 3 * (m * (3 * m + 1)) := by rw [hk]; ring
    have hm2 : 2 ∣ m * (3 * m + 1) := by
      rcases Nat.even_or_odd' m with ⟨t, ht | ht⟩
      · exact ⟨t * (3 * (2 * t) + 1), by rw [ht]; ring⟩
      · exact ⟨(2 * t + 1) * (3 * t + 2), by rw [ht]; ring⟩
    have hm2_div : 2 * (m * (3 * m + 1) / 2) = m * (3 * m + 1) := Nat.mul_div_cancel' hm2
    omega
  · right; left
    refine ⟨h1, ?_⟩
    have hk : k = 3 * m + 1 := by omega
    have hcalc : k * (k + 1) = 9 * (m * (m + 1)) + 2 := by rw [hk]; ring
    omega
  · right; right
    refine ⟨h2, ?_⟩
    have hk : k = 3 * m + 2 := by omega
    have hcalc : k * (k + 1) = 3 * ((3 * m + 2) * (m + 1)) := by rw [hk]; ring
    have hm2 : 2 ∣ (3 * m + 2) * (m + 1) := by
      rcases Nat.even_or_odd' m with ⟨t, ht | ht⟩
      · exact ⟨(3 * t + 1) * (2 * t + 1), by rw [ht]; ring⟩
      · exact ⟨(3 * (2 * t + 1) + 2) * (t + 1), by rw [ht]; ring⟩
    have hm2_div : 2 * ((3 * m + 2) * (m + 1) / 2) = (3 * m + 2) * (m + 1) :=
      Nat.mul_div_cancel' hm2
    omega

private lemma dissect_three_two_jacobiCubeSeries (R : Type*) [CommRing R] :
    dissect 3 2 (jacobiCubeSeries R) = 0 := by
  ext n
  rw [coeff_dissect, map_zero]
  refine coeff_jacobiCubeSeries_eq_zero R fun k hk ↦ ?_
  rcases tri_mod_three_cases k with ⟨_, h0⟩ | ⟨_, h1⟩ | ⟨_, h2⟩ <;> omega

private lemma dissect_three_one_jacobiCubeSeries (R : Type*) [CommRing R] :
    dissect 3 1 (jacobiCubeSeries R) =
      -((3 : ℕ) • expand 3 (NeZero.ne 3) (jacobiCubeSeries R)) := by
  ext n
  rw [coeff_dissect, map_neg, map_nsmul]
  by_cases hn : ∃ m : ℕ, n = 3 * (m * (m + 1) / 2)
  · obtain ⟨m, rfl⟩ := hn
    have htri : 3 * (3 * (m * (m + 1) / 2)) + 1 = (3 * m + 1) * (3 * m + 1 + 1) / 2 := by
      have hm_div : 2 * (m * (m + 1) / 2) = m * (m + 1) :=
        Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self m))
      have hk_div : 2 * ((3 * m + 1) * (3 * m + 1 + 1) / 2) = (3 * m + 1) * (3 * m + 1 + 1) :=
        Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self (3 * m + 1)))
      have hcalc : (3 * m + 1) * (3 * m + 1 + 1) = 9 * (m * (m + 1)) + 2 := by ring
      omega
    rw [htri, coeff_jacobiCubeSeries_tri, coeff_expand_mul, coeff_jacobiCubeSeries_tri]
    have hpow : (-1 : R) ^ (3 * m + 1) = -((-1 : R) ^ m) := by
      rw [pow_succ, pow_mul]
      norm_num
    rw [hpow, nsmul_eq_mul]
    push_cast
    ring
  · have hleft : coeff (3 * n + 1) (jacobiCubeSeries R) = 0 := by
      refine coeff_jacobiCubeSeries_eq_zero R fun k hk ↦ hn ?_
      rcases tri_mod_three_cases k with ⟨_, h0⟩ | ⟨_, h1⟩ | ⟨_, h2⟩
      · omega
      · exact ⟨k / 3, by omega⟩
      · omega
    have hright : coeff n (expand 3 (NeZero.ne 3) (jacobiCubeSeries R)) = 0 := by
      by_cases hdvd : 3 ∣ n
      · obtain ⟨t, rfl⟩ := hdvd
        rw [coeff_expand_mul]
        exact coeff_jacobiCubeSeries_eq_zero R fun m hm ↦ hn ⟨m, by rw [hm]⟩
      · exact coeff_expand_of_not_dvd 3 (NeZero.ne 3) _ hdvd
    rw [hleft, hright, smul_zero, neg_zero]

/-- **Complete $3$-dissection of Euler's cube**: over any commutative ring `R`,
$E(X)^3 = a(X^3) E(X^3) - 3 X E(X^9)^3$. -/
theorem pentagonalSeries_cube_eq_dissect_three (R : Type*) [CommRing R] :
    pentagonalSeries R ^ 3 =
      expand 3 (NeZero.ne 3) (borweinCubicThetaA R * pentagonalSeries R) -
        (3 : ℕ) •
          (X * expand 3 (NeZero.ne 3) (expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 3)) := by
  have hsum := eq_sum_expand_dissect (NeZero.ne 3) (pentagonalSeries R ^ 3)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hsum
  simp only [pow_zero, one_mul, pow_one] at hsum
  rw [← borweinCubicThetaA_mul_pentagonalSeries R,
    pentagonalSeries_cube_eq_jacobiCubeSeries R,
    dissect_three_one_jacobiCubeSeries R,
    dissect_three_two_jacobiCubeSeries R,
    ← pentagonalSeries_cube_eq_jacobiCubeSeries R] at hsum
  rw [map_zero, mul_zero, add_zero, map_neg, map_nsmul, map_pow, mul_neg, mul_smul_comm] at hsum
  rw [hsum, sub_eq_add_neg]

end DissectThree

end PowerSeries
