module

public import PaperLib.KnotTheory.TwoBridge.FareyRecursion
public import PaperLib.KnotTheory.TwoBridge.Group

import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing

/-!
# Two-Bridge Irreducible $\mathrm{SL}_2$ Character Varieties via Farey Recursion

Upper Christoffel matrix products in $\mathrm{SL}_2(S)$ and their identification with the
Euclidean matrix product `Farey.euclidMat`, the four-state Riley–Christoffel automaton linking
`Farey.fareyT0Poly` directly to the Riley polynomial `rileyPolyEval`, Chesebro's characterization
of the irreducible $\mathrm{SL}_2(F)$ character variety of every two-bridge knot group $G(q, p)$
over an algebraically closed field $F$, the defining two-variable polynomial
`twoBridgeIrredPoly q p`, and explicit computations and witnesses for the trefoil $1/3$ and
figure-eight $3/5$ knots.

## Main declarations

- **Upper Christoffel matrix products**: `christoffelStep`, `christoffelPrefix`,
  `christoffelPrefix_one_left`, `christoffelPrefix_eq_euclidMat`.
- **Farey–Riley polynomial bridge**: `fareyT0Poly_aeval_eq_pm_rileyPolyEval_of_sq`,
  `fareyT0Poly_aeval_eq_pm_rileyPolyEval`.
- **Two-bridge irreducible character variety (Chesebro's characterization)**:
  `twoBridgeIrredPoly`, `aeval_twoBridgeIrredPoly`, `mem_twoBridgeIrredCharVariety_iff`,
  `mem_twoBridgeIrredCharVariety_iff_twoBridgeIrredPoly`.
- **Explicit formulas and witnesses**: `twoBridgeIrredPoly_one_three`, `fareyT0Poly_three_fifths`,
  `twoBridgeIrredPoly_three_fifths`, `exists_irred_trefoil_charCoords`,
  `exists_irred_figureEight_charCoords`, `not_mem_twoBridgeIrredCharVariety_two`.
-/

public section

open PaperLib.KnotTheory
open scoped MatrixGroups

namespace KnotTheory

namespace TwoBridge

/-! ### Upper Christoffel Matrix Products and `Farey.euclidMat` -/

section Christoffel

variable {S : Type*} [CommRing S]

private lemma nat_div_eq_iff {a b c : ℕ} (hb : 0 < b) :
    a / b = c ↔ c * b ≤ a ∧ a < (c + 1) * b := by
  have hmod : (a / b) * b + a % b = a := by rw [Nat.mul_comm]; exact Nat.div_add_mod a b
  have hlt : a % b < b := Nat.mod_lt a hb
  have hsucc : (a / b + 1) * b = (a / b) * b + b := by ring
  refine ⟨by rintro rfl; omega, fun ⟨_h1, _h2⟩ ↦ ?_⟩
  by_contra hne; rcases lt_or_gt_of_ne hne with h | h
  · have : (a / b + 1) * b ≤ c * b := Nat.mul_le_mul_right b h; omega
  · have : (c + 1) * b ≤ (a / b) * b := Nat.mul_le_mul_right b h; omega

/-- The $k$-th step matrix of the upper Christoffel word of slope $q/p$: equals $V$ if
$\lceil (k + 1) q / p \rceil = \lceil k q / p \rceil$ and $U V$ otherwise. -/
def christoffelStep (U V : SL(2, S)) (q p k : ℕ) : SL(2, S) :=
  if ((k + 1) * q + p - 1) / p = (k * q + p - 1) / p then V else U * V

lemma christoffelStep_def (U V : SL(2, S)) (q p k : ℕ) :
    christoffelStep U V q p k =
      if ((k + 1) * q + p - 1) / p = (k * q + p - 1) / p then V else U * V := by
  rw [christoffelStep]

/-- Length-$k$ prefix product of the upper Christoffel word of slope $q/p$ in $\mathrm{SL}_2(S)$. -/
def christoffelPrefix (U V : SL(2, S)) (q p : ℕ) : ℕ → SL(2, S)
  | 0 => 1
  | k + 1 => christoffelPrefix U V q p k * christoffelStep U V q p k

@[simp, grind =] lemma christoffelPrefix_zero (U V : SL(2, S)) (q p : ℕ) :
    christoffelPrefix U V q p 0 = 1 := by rw [christoffelPrefix]

@[simp, grind =] lemma christoffelPrefix_succ (U V : SL(2, S)) (q p k : ℕ) :
    christoffelPrefix U V q p (k + 1) =
      christoffelPrefix U V q p k * christoffelStep U V q p k := by rw [christoffelPrefix]

/-- For slope $1/p$ ($p > 0$), the full upper Christoffel product equals $U V^p$. -/
theorem christoffelPrefix_one_left (U V : SL(2, S)) {p : ℕ} (hp : 0 < p) :
    christoffelPrefix U V 1 p p = U * V ^ p := by
  have hceil : ∀ k : ℕ, 1 ≤ k → k ≤ p → (k * 1 + p - 1) / p = 1 := fun k _ _ ↦ by
    rw [nat_div_eq_iff hp]; constructor <;> omega
  have hprefix : ∀ j : ℕ, 1 ≤ j → j ≤ p → christoffelPrefix U V 1 p j = U * V ^ j := by
    intro j hj1 hjp; induction j with
    | zero => omega
    | succ j ih =>
      by_cases hj0 : j = 0
      · subst hj0
        have h0 : (0 * 1 + p - 1) / p = 0 := Nat.div_eq_of_lt (by omega)
        have h1 : (1 * 1 + p - 1) / p = 1 := hceil 1 le_rfl hp
        rw [christoffelPrefix_succ, christoffelPrefix_zero, one_mul, christoffelStep, zero_add,
          h1, h0]; simp
      · have hstep : christoffelStep U V 1 p j = V := by
          rw [christoffelStep, hceil (j + 1) (by omega) hjp, hceil j (by omega) (by omega)]; simp
        rw [christoffelPrefix_succ, ih (by omega) (by omega), hstep, pow_succ, mul_assoc]
  exact hprefix p hp le_rfl

private lemma exists_farey_split {q p : ℕ} (hq2 : 2 ≤ q) (hqp : q < p) (hcop : Nat.Coprime q p) :
    ∃ q₁ p₁ q₂ p₂ : ℕ, q₁ + q₂ = q ∧ p₁ + p₂ = p ∧ 0 < q₁ ∧ 0 < q₂ ∧ 0 < p₁ ∧ 0 < p₂ ∧
      q₁ ≤ p₁ ∧ q₂ ≤ p₂ ∧ Nat.Coprime q₁ p₁ ∧ Nat.Coprime q₂ p₂ ∧
      q₂ * p = p₂ * q + 1 ∧ q * p₁ = q₁ * p + 1 ∧ (q₂ : ℤ) * p₁ - (q₁ : ℤ) * p₂ = 1 := by
  have hp_pos : (0 : ℤ) < p := by omega
  have hbez : (q : ℤ) * Int.gcdA (q : ℤ) (p : ℤ) + (p : ℤ) * Int.gcdB (q : ℤ) (p : ℤ) = 1 := by
    have h := Int.gcd_eq_gcd_ab (q : ℤ) (p : ℤ)
    rw [show Int.gcd (q : ℤ) (p : ℤ) = 1 from by exact_mod_cast hcop.gcd_eq_one] at h; exact h.symm
  set p₂z : ℤ := (-Int.gcdA (q : ℤ) (p : ℤ)) % (p : ℤ)
  have hp₂z_nn : 0 ≤ p₂z := Int.emod_nonneg _ hp_pos.ne'
  have hp₂z_lt : p₂z < p := Int.emod_lt_of_pos _ hp_pos
  have hp₂z_pos : 0 < p₂z := by
    by_contra hle; rcases Int.dvd_of_emod_eq_zero (show p₂z = 0 by omega) with ⟨k, hk⟩
    have : (p : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one ⟨-(q : ℤ) * k + Int.gcdB (q : ℤ) (p : ℤ), by
      linear_combination -hbez - (q : ℤ) * hk⟩
    omega
  set p₂ : ℕ := p₂z.toNat
  have hp₂_cast : (p₂ : ℤ) = p₂z := Int.toNat_of_nonneg hp₂z_nn
  have hdvd : (p : ℤ) ∣ (p₂ : ℤ) * q + 1 := by
    have hmod : (p₂ : ℤ) + (p : ℤ) * ((-Int.gcdA (q : ℤ) (p : ℤ)) / (p : ℤ)) =
        -Int.gcdA (q : ℤ) (p : ℤ) := by
      rw [hp₂_cast]; exact Int.emod_add_mul_ediv (-Int.gcdA (q : ℤ) (p : ℤ)) (p : ℤ)
    exact ⟨Int.gcdB (q : ℤ) (p : ℤ) - (q : ℤ) * ((-Int.gcdA (q : ℤ) (p : ℤ)) / (p : ℤ)), by
      linear_combination -hbez + (q : ℤ) * hmod⟩
  rcases hdvd with ⟨q₂z, hq₂z⟩
  have hq₂z_pos : 0 < q₂z := by nlinarith
  set q₂ : ℕ := q₂z.toNat
  have hq₂_cast : (q₂ : ℤ) = q₂z := Int.toNat_of_nonneg (by omega)
  have hmul₂ : q₂ * p = p₂ * q + 1 := by
    have h : (p₂ : ℤ) * q + 1 = (p : ℤ) * q₂ := by rw [hq₂_cast]; exact hq₂z
    zify; linarith
  have hq₂_lt : q₂ < q := by nlinarith
  set q₁ : ℕ := q - q₂; set p₁ : ℕ := p - p₂
  have hq_sum : q₁ + q₂ = q := Nat.sub_add_cancel hq₂_lt.le
  have hp_sum : p₁ + p₂ = p := Nat.sub_add_cancel (show p₂ ≤ p by omega)
  have hdet : (q₂ : ℤ) * p₁ - (q₁ : ℤ) * p₂ = 1 := by
    have : (q₂ : ℤ) * (p₁ + p₂) = (p₂ : ℤ) * (q₁ + q₂) + 1 := by
      rw [← Nat.cast_add, ← Nat.cast_add, hp_sum, hq_sum]; exact_mod_cast hmul₂
    linarith
  have hmul₁ : q * p₁ = q₁ * p + 1 := by
    zify; rw [← hq_sum, ← hp_sum]; push_cast; linarith
  have hcop_of : ∀ a b c d : ℕ, (c : ℤ) * b - (a : ℤ) * d = 1 → Nat.Coprime a b := fun a b c d h ↦
    Nat.coprime_iff_gcd_eq_one.mpr <| Nat.eq_one_of_dvd_one <| Int.natCast_dvd_natCast.mp <| by
      rw [Nat.cast_one, ← h]; exact dvd_sub
        (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right a b)) _)
        (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left a b)) _)
  exact ⟨q₁, p₁, q₂, p₂, hq_sum, hp_sum, by omega, by nlinarith, by omega, by omega, by nlinarith,
    by nlinarith, hcop_of q₁ p₁ q₂ p₂ hdet,
    (hcop_of p₂ q₂ p₁ q₁ (by linear_combination hdet)).symm, hmul₂, hmul₁, hdet⟩

private lemma ceilDiv_split_left {q p q₂ p₂ k : ℕ} (hp : 0 < p) (hp₂ : 0 < p₂)
    (hp₂p : p₂ < p) (hmul : q₂ * p = p₂ * q + 1) (hk : k ≤ p₂) :
    (k * q + p - 1) / p = (k * q₂ + p₂ - 1) / p₂ := by
  by_cases hk0 : k = 0
  · subst hk0; simp [Nat.div_eq_of_lt (show p - 1 < p by omega),
      Nat.div_eq_of_lt (show p₂ - 1 < p₂ by omega)]
  · set c := (k * q₂ + p₂ - 1) / p₂
    have hc : c * p₂ ≤ k * q₂ + p₂ - 1 ∧ k * q₂ + p₂ - 1 < (c + 1) * p₂ :=
      (nat_div_eq_iff hp₂).mp rfl
    have hsucc₂ : (c + 1) * p₂ = c * p₂ + p₂ := by ring
    have h1 : c * p₂ + 1 ≤ k * q₂ + p₂ := by omega
    have h2 : k * q₂ ≤ c * p₂ := by omega
    have hrel : k * q * p₂ + k = k * q₂ * p := by
      calc k * q * p₂ + k = k * (p₂ * q + 1) := by ring
        _ = k * q₂ * p := by rw [← hmul]; ring
    rw [nat_div_eq_iff hp]
    have hlo : c * p < k * q + p :=
      lt_of_mul_lt_mul_right (by nlinarith : c * p * p₂ < (k * q + p) * p₂) (Nat.zero_le p₂)
    have hhi : k * q ≤ c * p := le_of_lt <| lt_of_mul_lt_mul_right
      (by nlinarith [show 1 ≤ k by omega] : k * q * p₂ < c * p * p₂) (Nat.zero_le p₂)
    have hsucc : (c + 1) * p = c * p + p := by ring
    omega

private lemma ceilDiv_split_right {q p q₁ p₁ q₂ p₂ j : ℕ} (hp : 0 < p) (hp₁ : 0 < p₁)
    (hp₁p : p₁ < p) (hmul₂ : q₂ * p = p₂ * q + 1) (hmul₁ : q * p₁ = q₁ * p + 1) (hj : j ≤ p₁) :
    ((p₂ + j) * q + p - 1) / p = q₂ + (j * q₁ + p₁ - 1) / p₁ := by
  by_cases hj0 : j = 0
  · subst hj0
    rw [add_zero, zero_mul, zero_add, Nat.div_eq_of_lt (show p₁ - 1 < p₁ by omega), add_zero,
      nat_div_eq_iff hp]
    have hsucc : (q₂ + 1) * p = q₂ * p + p := by ring
    omega
  · set c := (j * q₁ + p₁ - 1) / p₁
    have hc : c * p₁ ≤ j * q₁ + p₁ - 1 ∧ j * q₁ + p₁ - 1 < (c + 1) * p₁ :=
      (nat_div_eq_iff hp₁).mp rfl
    have hsucc₁ : (c + 1) * p₁ = c * p₁ + p₁ := by ring
    have h1 : c * p₁ + 1 ≤ j * q₁ + p₁ := by omega
    have h2 : j * q₁ ≤ c * p₁ := by omega
    have hrel1 : j * q * p₁ = j * q₁ * p + j := by
      calc j * q * p₁ = j * (q * p₁) := by ring
        _ = j * q₁ * p + j := by rw [hmul₁]; ring
    have _hrel2 : (p₂ + j) * q + 1 = q₂ * p + j * q := by
      calc (p₂ + j) * q + 1 = (p₂ * q + 1) + j * q := by ring
        _ = q₂ * p + j * q := by rw [hmul₂]
    rw [nat_div_eq_iff hp]
    have hlo : (q₂ + c) * p < (p₂ + j) * q + p := lt_of_mul_lt_mul_right
      (by nlinarith [show 1 ≤ j by omega] : (q₂ + c) * p * p₁ < ((p₂ + j) * q + p) * p₁)
      (Nat.zero_le p₁)
    have hhi : (p₂ + j) * q ≤ (q₂ + c) * p :=
      le_of_mul_le_mul_right (by nlinarith : (p₂ + j) * q * p₁ ≤ (q₂ + c) * p * p₁) hp₁
    have hsucc : (q₂ + c + 1) * p = (q₂ + c) * p + p := by ring
    omega

private lemma christoffelPrefix_eq_euclidMat_aux :
    ∀ n : ℕ, ∀ (U V : SL(2, S)) {q p : ℕ}, q + p = n → 0 < q → q ≤ p → Nat.Coprime q p →
      christoffelPrefix U V q p p = Farey.euclidMat U V q p := by
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro U V q p hsum hq hqp hcop
    by_cases hq1 : q = 1
    · subst hq1; rw [christoffelPrefix_one_left U V (by omega), Farey.euclidMat_one_left]
    · have hq_lt : q < p := by
        by_contra hge; obtain rfl : q = p := by omega
        simp at hcop; omega
      rcases exists_farey_split (by omega) hq_lt hcop with
        ⟨q₁, p₁, q₂, p₂, hq_sum, hp_sum, hq₁, hq₂, hp₁, hp₂, hq₁p₁, hq₂p₂,
         hcop₁, hcop₂, hmul₂, hmul₁, hdet⟩
      have hleft : ∀ k ≤ p₂, christoffelPrefix U V q p k = christoffelPrefix U V q₂ p₂ k := by
        intro k hk; induction k with
        | zero => simp
        | succ k ihk =>
          rw [christoffelPrefix_succ, christoffelPrefix_succ, ihk (by omega)]
          congr 1; rw [christoffelStep, christoffelStep,
            ceilDiv_split_left (by omega) hp₂ (by omega) hmul₂ hk,
            ceilDiv_split_left (by omega) hp₂ (by omega) hmul₂ (by omega)]
      have hright : ∀ j ≤ p₁, christoffelPrefix U V q p (p₂ + j) =
          christoffelPrefix U V q p p₂ * christoffelPrefix U V q₁ p₁ j := by
        intro j hj; induction j with
        | zero => simp
        | succ j ihj =>
          rw [show p₂ + (j + 1) = (p₂ + j) + 1 by omega, christoffelPrefix_succ,
            christoffelPrefix_succ, ihj (by omega), mul_assoc]
          congr 1; rw [christoffelStep, christoffelStep,
            show p₂ + j + 1 = p₂ + (j + 1) by omega,
            ceilDiv_split_right (by omega) hp₁ (by omega) hmul₂ hmul₁ hj,
            ceilDiv_split_right (by omega) hp₁ (by omega) hmul₂ hmul₁ (by omega)]; simp
      have hsplit : christoffelPrefix U V q p p =
          christoffelPrefix U V q₂ p₂ p₂ * christoffelPrefix U V q₁ p₁ p₁ := by
        have hr := hright p₁ le_rfl
        rwa [show p₂ + p₁ = p by omega, hleft p₂ le_rfl] at hr
      rw [hsplit, ih (q₂ + p₂) (by omega) U V rfl hq₂ hq₂p₂ hcop₂,
        ih (q₁ + p₁) (by omega) U V rfl hq₁ hq₁p₁ hcop₁,
        ← Farey.euclidMat_add_of_det_one U V hdet, hq_sum, hp_sum]

/-- For every commutative ring $S$, matrices $U, V \in \mathrm{SL}_2(S)$, and coprime positive
integers $0 < q \le p$, the full upper Christoffel product coincides with `Farey.euclidMat`. -/
theorem christoffelPrefix_eq_euclidMat (U V : SL(2, S)) {q p : ℕ}
    (hq : 0 < q) (hqp : q ≤ p) (hcop : Nat.Coprime q p) :
    christoffelPrefix U V q p p = Farey.euclidMat U V q p :=
  christoffelPrefix_eq_euclidMat_aux (q + p) U V rfl hq hqp hcop

end Christoffel

/-! ### Four-State Riley–Christoffel Automaton -/

section Automaton

variable {F : Type*} [Field F]

private def negOneSL2 : SL(2, F) :=
  ⟨Matrix.of ![![(-1 : F), 0], ![0, -1]], by rw [Matrix.det_fin_two_of]; ring⟩

private lemma coe_negOneSL2 : (negOneSL2 (F := F) : Matrix (Fin 2) (Fin 2) F) = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [negOneSL2]

private lemma negOneSL2_sq : (negOneSL2 (F := F)) * negOneSL2 = 1 := by
  ext i j; simp [Matrix.SpecialLinearGroup.coe_mul, coe_negOneSL2]

private lemma negOneSL2_inv : (negOneSL2 (F := F))⁻¹ = negOneSL2 :=
  inv_eq_of_mul_eq_one_left negOneSL2_sq

private lemma negOneSL2_mul_comm (M : SL(2, F)) : negOneSL2 * M = M * negOneSL2 := by
  ext i j; simp [Matrix.SpecialLinearGroup.coe_mul, coe_negOneSL2]

private lemma coe_negOneSL2_mul (M : SL(2, F)) :
    ((negOneSL2 * M : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) = -(M : Matrix (Fin 2) (Fin 2) F) := by
  simp [Matrix.SpecialLinearGroup.coe_mul, coe_negOneSL2]

private lemma sign_mul_closed {s₁ s₂ : SL(2, F)}
    (h₁ : s₁ = 1 ∨ s₁ = negOneSL2) (h₂ : s₂ = 1 ∨ s₂ = negOneSL2) :
    s₁ * s₂ = 1 ∨ s₁ * s₂ = negOneSL2 := by
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> simp [negOneSL2_sq]

private lemma sign_mul_comm {s : SL(2, F)} (hs : s = 1 ∨ s = negOneSL2) (M : SL(2, F)) :
    s * M = M * s := by
  rcases hs with rfl | rfl
  · simp
  · exact negOneSL2_mul_comm M

private lemma coe_add_coe_inv (M : SL(2, F)) :
    (M : Matrix (Fin 2) (Fin 2) F) + ((M⁻¹ : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) =
      (M : Matrix (Fin 2) (Fin 2) F).trace • (1 : Matrix (Fin 2) (Fin 2) F) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.trace_fin_two,
      add_comm]

private lemma trace_inv_sl2 (M : SL(2, F)) :
    ((M⁻¹ : SL(2, F)) : Matrix (Fin 2) (Fin 2) F).trace = (M : Matrix (Fin 2) (Fin 2) F).trace := by
  simp [Matrix.trace_fin_two, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, add_comm]

private lemma trace_rileyH_mul_rileyG (m : Fˣ) (u : F) :
    ((Riley.rileyH m u * Riley.rileyG m : SL(2, F)) : Matrix (Fin 2) (Fin 2) F).trace =
      2 + u + ((m : F) - (↑m⁻¹ : F)) ^ 2 := by
  simp only [Matrix.SpecialLinearGroup.coe_mul, Riley.coe_rileyH, Riley.coe_rileyG,
    Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination 2 * Units.mul_inv m

private lemma det_one_sub_sl2 (M : SL(2, F)) :
    ((1 : Matrix (Fin 2) (Fin 2) F) - (M : Matrix (Fin 2) (Fin 2) F)).det =
      2 - (M : Matrix (Fin 2) (Fin 2) F).trace := by
  have hdet : (M : Matrix (Fin 2) (Fin 2) F) 0 0 * (M : Matrix (Fin 2) (Fin 2) F) 1 1 -
      (M : Matrix (Fin 2) (Fin 2) F) 0 1 * (M : Matrix (Fin 2) (Fin 2) F) 1 0 = 1 := by
    have h := M.2; rwa [Matrix.det_fin_two] at h
  rw [Matrix.det_fin_two, Matrix.trace_fin_two]
  simp only [Matrix.sub_apply, Matrix.one_apply, ↓reduceIte, Fin.isValue, zero_ne_one, one_ne_zero]
  linear_combination hdet

private lemma one_sub_mul_one_sub_inv (M : SL(2, F)) :
    ((1 : Matrix (Fin 2) (Fin 2) F) - (M : Matrix (Fin 2) (Fin 2) F)) *
      (1 - ((M⁻¹ : SL(2, F)) : Matrix (Fin 2) (Fin 2) F)) =
      (2 - (M : Matrix (Fin 2) (Fin 2) F).trace) • (1 : Matrix (Fin 2) (Fin 2) F) := by
  have hmul : (M : Matrix (Fin 2) (Fin 2) F) * ((M⁻¹ : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) = 1 :=
    by rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
  calc (1 - (M : Matrix (Fin 2) (Fin 2) F)) * (1 - ((M⁻¹ : SL(2, F)) : Matrix (Fin 2) (Fin 2) F))
      = 1 + (M : Matrix (Fin 2) (Fin 2) F) * ((M⁻¹ : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) -
          ((M : Matrix (Fin 2) (Fin 2) F) + ((M⁻¹ : SL(2, F)) : Matrix (Fin 2) (Fin 2) F)) := by
        noncomm_ring
    _ = (2 - (M : Matrix (Fin 2) (Fin 2) F).trace) • (1 : Matrix (Fin 2) (Fin 2) F) := by
        rw [hmul, coe_add_coe_inv, sub_smul, two_smul]

private lemma one_sub_sq_sl2 (M : SL(2, F)) :
    ((1 : Matrix (Fin 2) (Fin 2) F) - (M : Matrix (Fin 2) (Fin 2) F)) *
      (1 - (M : Matrix (Fin 2) (Fin 2) F)) =
      ((M : Matrix (Fin 2) (Fin 2) F).trace - 2) • (M : Matrix (Fin 2) (Fin 2) F) := by
  have h1 := congr_arg (fun N ↦ N * (M : Matrix (Fin 2) (Fin 2) F)) (one_sub_mul_one_sub_inv M)
  have hmul : ((M⁻¹ : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) * (M : Matrix (Fin 2) (Fin 2) F) = 1 :=
    by rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
  have hrhs : (1 - ((M⁻¹ : SL(2, F)) : Matrix (Fin 2) (Fin 2) F)) * (M : Matrix (Fin 2) (Fin 2) F) =
      (M : Matrix (Fin 2) (Fin 2) F) - 1 := by rw [Matrix.sub_mul, Matrix.one_mul, hmul]
  rw [Matrix.mul_assoc, hrhs, Matrix.smul_mul, Matrix.one_mul] at h1
  calc (1 - (M : Matrix (Fin 2) (Fin 2) F)) * (1 - (M : Matrix (Fin 2) (Fin 2) F))
      = -((1 - (M : Matrix (Fin 2) (Fin 2) F)) * ((M : Matrix (Fin 2) (Fin 2) F) - 1)) := by
        noncomm_ring
    _ = ((M : Matrix (Fin 2) (Fin 2) F).trace - 2) • (M : Matrix (Fin 2) (Fin 2) F) := by
        rw [h1, ← neg_smul, neg_sub]

private lemma sl2_sandwich_one_sub {P Q : SL(2, F)}
    (htr : (P : Matrix (Fin 2) (Fin 2) F).trace = (Q : Matrix (Fin 2) (Fin 2) F).trace) :
    (P : Matrix (Fin 2) (Fin 2) F) *
        (1 - (((P⁻¹ * Q⁻¹ : SL(2, F)) : Matrix (Fin 2) (Fin 2) F))) *
        (P : Matrix (Fin 2) (Fin 2) F) =
      -(1 - ((Q * P : SL(2, F)) : Matrix (Fin 2) (Fin 2) F)) := by
  set Pm : Matrix (Fin 2) (Fin 2) F := (P : Matrix (Fin 2) (Fin 2) F)
  set Pi : Matrix (Fin 2) (Fin 2) F := ((P⁻¹ : SL(2, F)) : Matrix (Fin 2) (Fin 2) F)
  set Qm : Matrix (Fin 2) (Fin 2) F := (Q : Matrix (Fin 2) (Fin 2) F)
  set Qi : Matrix (Fin 2) (Fin 2) F := ((Q⁻¹ : SL(2, F)) : Matrix (Fin 2) (Fin 2) F)
  have hPPi : Pm * Pi = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
  have hPiP : Pi * Pm = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
  have hdiff : Pm - Qi = Qm - Pi := by
    have hsum : Pm + Pi = Qm + Qi := by rw [coe_add_coe_inv, coe_add_coe_inv, htr]
    calc Pm - Qi = (Pm + Pi) - Pi - Qi := by abel
      _ = Qm - Pi := by rw [hsum]; abel
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
  calc Pm * (1 - Pi * Qi) * Pm = (Pm - (Pm * Pi) * Qi) * Pm := by noncomm_ring
    _ = (Qm - Pi) * Pm := by rw [hPPi, Matrix.one_mul, hdiff]
    _ = -(1 - Qm * Pm) := by rw [Matrix.sub_mul, hPiP]; abel

private def auxV (m : Fˣ) (u w : F) (hw : w ^ 2 = -u - ((m : F) - (↑m⁻¹ : F)) ^ 2)
    (hw0 : w ≠ 0) : SL(2, F) :=
  ⟨w⁻¹ • (1 - ((Riley.rileyH m u * Riley.rileyG m : SL(2, F)) : Matrix (Fin 2) (Fin 2) F)), by
    rw [Matrix.det_smul, Fintype.card_fin, det_one_sub_sl2, trace_rileyH_mul_rileyG,
      show 2 - (2 + u + ((m : F) - (↑m⁻¹ : F)) ^ 2) = w ^ 2 by linear_combination -hw,
      inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hw0)]⟩

private def auxJ0 (u z : F) (hz : z ^ 2 = u) (hz0 : z ≠ 0) : SL(2, F) :=
  ⟨z⁻¹ • J u, by
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_fin_two, J_apply_00, J_apply_11,
      J_apply_01, J_apply_10]
    simp only [mul_zero, one_mul, zero_sub, neg_neg, ← hz, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero 2 hz0)]⟩

private lemma auxV_sq (m : Fˣ) (u w : F) (hw : w ^ 2 = -u - ((m : F) - (↑m⁻¹ : F)) ^ 2)
    (hw0 : w ≠ 0) :
    auxV m u w hw hw0 * auxV m u w hw hw0 = negOneSL2 * (Riley.rileyH m u * Riley.rileyG m) := by
  apply Subtype.ext; rw [Matrix.SpecialLinearGroup.coe_mul, coe_negOneSL2_mul]
  change (w⁻¹ • (1 - ((Riley.rileyH m u * Riley.rileyG m : SL(2, F)) : Matrix (Fin 2) (Fin 2) F))) *
    (w⁻¹ • (1 - ((Riley.rileyH m u * Riley.rileyG m : SL(2, F)) : Matrix (Fin 2) (Fin 2) F))) = _
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, one_sub_sq_sl2, trace_rileyH_mul_rileyG,
    show 2 + u + ((m : F) - (↑m⁻¹ : F)) ^ 2 - 2 = -(w ^ 2) by linear_combination hw,
    smul_smul, show w⁻¹ * w⁻¹ * -(w ^ 2) = -1 by field_simp [hw0]]; simp

private lemma coe_auxV_inv (m : Fˣ) (u w : F) (hw : w ^ 2 = -u - ((m : F) - (↑m⁻¹ : F)) ^ 2)
    (hw0 : w ≠ 0) :
    (((auxV m u w hw hw0)⁻¹ : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) =
      w⁻¹ • (1 - (((Riley.rileyG m)⁻¹ * (Riley.rileyH m u)⁻¹ : SL(2, F)) :
        Matrix (Fin 2) (Fin 2) F)) := by
  set M := Riley.rileyH m u * Riley.rileyG m; set V := auxV m u w hw hw0
  have hmul : (V : Matrix (Fin 2) (Fin 2) F) *
      (w⁻¹ • (1 - ((M⁻¹ : SL(2, F)) : Matrix (Fin 2) (Fin 2) F))) = 1 := by
    change (w⁻¹ • (1 - (M : Matrix (Fin 2) (Fin 2) F))) *
      (w⁻¹ • (1 - ((M⁻¹ : SL(2, F)) : Matrix (Fin 2) (Fin 2) F))) = 1
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, one_sub_mul_one_sub_inv,
      trace_rileyH_mul_rileyG,
      show 2 - (2 + u + ((m : F) - (↑m⁻¹ : F)) ^ 2) = w ^ 2 by linear_combination -hw,
      smul_smul, show w⁻¹ * w⁻¹ * w ^ 2 = 1 by field_simp [hw0], one_smul]
  have hL : ((V⁻¹ : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) * (V : Matrix (Fin 2) (Fin 2) F) = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
  calc ((V⁻¹ : SL(2, F)) : Matrix (Fin 2) (Fin 2) F)
      = _ * ((V : Matrix (Fin 2) (Fin 2) F) *
          (w⁻¹ • (1 - ((M⁻¹ : SL(2, F)) : Matrix (Fin 2) (Fin 2) F)))) := by
        rw [hmul, Matrix.mul_one]
    _ = w⁻¹ • (1 - (((Riley.rileyG m)⁻¹ * (Riley.rileyH m u)⁻¹ : SL(2, F)) :
          Matrix (Fin 2) (Fin 2) F)) := by
        rw [← Matrix.mul_assoc, hL, Matrix.one_mul, show M⁻¹ = _ from mul_inv_rev _ _]

private lemma auxJ0_sq (u z : F) (hz : z ^ 2 = u) (hz0 : z ≠ 0) :
    auxJ0 u z hz hz0 * auxJ0 u z hz hz0 = negOneSL2 := by
  ext i j; rw [Matrix.SpecialLinearGroup.coe_mul, coe_negOneSL2]
  change ((z⁻¹ • J u) * (z⁻¹ • J u)) i j = _
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, ← hz] <;> field_simp [hz0]

private lemma auxJ0_conj {u z : F} {hz : z ^ 2 = u} {hz0 : z ≠ 0} {M N : SL(2, F)}
    (h : J u * (M : Matrix (Fin 2) (Fin 2) F) = (N : Matrix (Fin 2) (Fin 2) F) * J u) :
    auxJ0 u z hz hz0 * M = N * auxJ0 u z hz hz0 := by
  apply Subtype.ext; simp only [Matrix.SpecialLinearGroup.coe_mul]
  change z⁻¹ • J u * (M : Matrix (Fin 2) (Fin 2) F) = (N : Matrix (Fin 2) (Fin 2) F) * (z⁻¹ • J u)
  rw [Matrix.smul_mul, Matrix.mul_smul, h]

private lemma auxJ0_mul_auxV (m : Fˣ) (u w z : F) (hw : w ^ 2 = -u - ((m : F) - (↑m⁻¹ : F)) ^ 2)
    (hz : z ^ 2 = u) (hw0 : w ≠ 0) (hz0 : z ≠ 0) :
    auxJ0 u z hz hz0 * auxV m u w hw hw0 = (auxV m u w hw hw0)⁻¹ * auxJ0 u z hz hz0 := by
  have h1 : auxJ0 u z hz hz0 * (Riley.rileyH m u * Riley.rileyG m) =
      ((Riley.rileyG m)⁻¹ * (Riley.rileyH m u)⁻¹) * auxJ0 u z hz hz0 := by
    rw [← mul_assoc, auxJ0_conj (J_mul_rileyH m u), mul_assoc, auxJ0_conj (J_mul_rileyG m u),
      ← mul_assoc]
  have h1m : (auxJ0 u z hz hz0 : Matrix (Fin 2) (Fin 2) F) *
      ((Riley.rileyH m u * Riley.rileyG m : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) =
      (((Riley.rileyG m)⁻¹ * (Riley.rileyH m u)⁻¹ : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) *
        (auxJ0 u z hz hz0 : Matrix (Fin 2) (Fin 2) F) := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, ← Matrix.SpecialLinearGroup.coe_mul, h1]
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, coe_auxV_inv]
  change (auxJ0 u z hz hz0 : Matrix (Fin 2) (Fin 2) F) *
      (w⁻¹ • (1 - ((Riley.rileyH m u * Riley.rileyG m : SL(2, F)) : Matrix (Fin 2) (Fin 2) F))) = _
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    Matrix.one_mul, h1m]

private lemma automaton_traces (m : Fˣ) (u w z : F)
    (hw : w ^ 2 = -u - ((m : F) - (↑m⁻¹ : F)) ^ 2) (hz : z ^ 2 = u)
    (hw0 : w ≠ 0) (hz0 : z ≠ 0) :
    let V := auxV m u w hw hw0; let Z := negOneSL2 * Riley.rileyG m * auxJ0 u z hz hz0
    let X0 := Z * V; let Y0 := V⁻¹
    (X0 : Matrix (Fin 2) (Fin 2) F).trace = 0 ∧ (Y0 : Matrix (Fin 2) (Fin 2) F).trace = w ∧
      ((X0 * Y0 : SL(2, F)) : Matrix (Fin 2) (Fin 2) F).trace = z := by
  intro V Z X0 Y0
  have htrV : (V : Matrix (Fin 2) (Fin 2) F).trace = w := by
    change (w⁻¹ • (1 - ((Riley.rileyH m u * Riley.rileyG m : SL(2, F)) :
      Matrix (Fin 2) (Fin 2) F))).trace = w
    rw [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat,
      trace_rileyH_mul_rileyG, smul_eq_mul,
      show (2 : F) - (2 + u + ((m : F) - (↑m⁻¹ : F)) ^ 2) = w ^ 2 by linear_combination -hw]
    field_simp [hw0]
  have htrZ : (Z : Matrix (Fin 2) (Fin 2) F).trace = z := by
    rw [show Z = negOneSL2 * (Riley.rileyG m * auxJ0 u z hz hz0) by simp [Z, mul_assoc],
      coe_negOneSL2_mul, Matrix.trace_neg, Matrix.SpecialLinearGroup.coe_mul]
    change -((Riley.rileyG m : Matrix (Fin 2) (Fin 2) F) * (z⁻¹ • J u)).trace = z
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.trace_fin_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Riley.coe_rileyG, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, J_apply_00, J_apply_01, J_apply_10, J_apply_11]
    rw [show (m : F) * 0 + 1 * -u + (0 * 1 + (↑m⁻¹ : F) * 0) = -(z ^ 2) by rw [← hz]; ring]
    field_simp [hz0]
  have htrX0 : (X0 : Matrix (Fin 2) (Fin 2) F).trace = 0 := by
    rw [show X0 = negOneSL2 * (Riley.rileyG m * auxJ0 u z hz hz0 * V) by simp [X0, Z, mul_assoc],
      coe_negOneSL2_mul, Matrix.trace_neg, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_mul]
    change -((Riley.rileyG m : Matrix (Fin 2) (Fin 2) F) * (z⁻¹ • J u) *
      (w⁻¹ • (1 - ((Riley.rileyH m u * Riley.rileyG m : SL(2, F)) :
        Matrix (Fin 2) (Fin 2) F)))).trace = 0
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      Matrix.trace_fin_two]
    suffices h0 : (((Riley.rileyG m : Matrix (Fin 2) (Fin 2) F) * J u *
        (1 - ((Riley.rileyH m u * Riley.rileyG m : SL(2, F)) : Matrix (Fin 2) (Fin 2) F))) 0 0 +
      ((Riley.rileyG m : Matrix (Fin 2) (Fin 2) F) * J u *
        (1 - ((Riley.rileyH m u * Riley.rileyG m : SL(2, F)) : Matrix (Fin 2) (Fin 2) F))) 1 1) =
        0 by rw [h0]; ring
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.sub_apply, Matrix.one_apply,
      Matrix.mul_apply, Fin.sum_univ_two, Riley.coe_rileyG, Riley.coe_rileyH, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, J_apply_00, J_apply_01, J_apply_10, J_apply_11,
      Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]
    linear_combination u * Units.mul_inv m
  exact ⟨htrX0, (trace_inv_sl2 V).trans htrV, by rw [show X0 * Y0 = Z by simp [X0, Y0]]; exact htrZ⟩

private def automatonState (m : Fˣ) (u w z : F) (hw : w ^ 2 = -u - ((m : F) - (↑m⁻¹ : F)) ^ 2)
    (hz : z ^ 2 = u) (hw0 : w ≠ 0) (hz0 : z ≠ 0) : Bool → Bool → SL(2, F)
  | false, false => 1
  | true, true => auxJ0 u z hz hz0
  | false, true => (Riley.rileyH m u)⁻¹ * auxJ0 u z hz hz0 * (auxV m u w hw hw0)⁻¹
  | true, false => Riley.rileyG m * (auxV m u w hw hw0)⁻¹

private lemma automaton_step (m : Fˣ) (u w z : F)
    (hw : w ^ 2 = -u - ((m : F) - (↑m⁻¹ : F)) ^ 2) (hz : z ^ 2 = u)
    (hw0 : w ≠ 0) (hz0 : z ≠ 0) (b c d : Bool) :
    let V := auxV m u w hw hw0; let Z := negOneSL2 * Riley.rileyG m * auxJ0 u z hz hz0
    let Y0 := V⁻¹; let R := automatonState m u w z hw hz hw0 hz0
    let L : SL(2, F) :=
      (if !b then Riley.rileyG m else Riley.rileyH m u) ^ (if xor c d then (1 : ℤ) else -1)
    ∃ s : SL(2, F), (s = 1 ∨ s = negOneSL2) ∧
      R b c * (if d then Z else Y0) = s * L * R (!b) (xor c d) := by
  intro V Z Y0 R L
  set A := Riley.rileyG m; set B := Riley.rileyH m u; set J0 := auxJ0 u z hz hz0
  have hJ0_sq : J0 * J0 = negOneSL2 := auxJ0_sq u z hz hz0
  have hJ0_A : J0 * A = B⁻¹ * J0 := auxJ0_conj (J_mul_rileyG m u)
  have hJ0_Ai : J0 * A⁻¹ = B * J0 := auxJ0_conj (J_mul_rileyG_inv m u)
  have hJ0_Bi : J0 * B⁻¹ = A * J0 := auxJ0_conj (J_mul_rileyH_inv m u)
  have hJ0_Y0 : J0 * Y0 = V * J0 := by
    have h : V * (J0 * V) * V⁻¹ = V * (V⁻¹ * J0) * V⁻¹ :=
      congr_arg (fun M ↦ V * M * V⁻¹) (auxJ0_mul_auxV m u w z hw hz hw0 hz0)
    exact (show V * J0 = J0 * V⁻¹ by simpa [mul_assoc] using h).symm
  have hJ0_Z : J0 * Z = B⁻¹ := by
    calc J0 * Z = (J0 * negOneSL2) * A * J0 := by change J0 * (negOneSL2 * A * J0) = _; group
      _ = negOneSL2 * (J0 * A) * J0 := by rw [← negOneSL2_mul_comm]; group
      _ = negOneSL2 * B⁻¹ * (J0 * J0) := by rw [hJ0_A]; group
      _ = B⁻¹ * (negOneSL2 * negOneSL2) := by rw [hJ0_sq, negOneSL2_mul_comm]; group
      _ = B⁻¹ := by rw [negOneSL2_sq, mul_one]
  have hY0_sq : Y0 * Y0 = negOneSL2 * (A⁻¹ * B⁻¹) := by
    have hinv := congr_arg Inv.inv (auxV_sq m u w hw hw0)
    rwa [mul_inv_rev, mul_inv_rev, mul_inv_rev, negOneSL2_inv, ← negOneSL2_mul_comm] at hinv
  have htrAB : (A : Matrix (Fin 2) (Fin 2) F).trace = (B : Matrix (Fin 2) (Fin 2) F).trace := by
    simp [A, B, Matrix.trace_fin_two]
  have hBinvV : B⁻¹ * V * B⁻¹ = negOneSL2 * Y0 := by
    have hsw := sl2_sandwich_one_sub (P := B⁻¹) (Q := A⁻¹) (by
      rw [trace_inv_sl2, trace_inv_sl2, htrAB])
    rw [inv_inv, inv_inv] at hsw; apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, coe_negOneSL2_mul,
      coe_auxV_inv]
    change ((B⁻¹ : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) *
        (w⁻¹ • (1 - ((B * A : SL(2, F)) : Matrix (Fin 2) (Fin 2) F))) *
        ((B⁻¹ : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) =
      -(w⁻¹ • (1 - ((A⁻¹ * B⁻¹ : SL(2, F)) : Matrix (Fin 2) (Fin 2) F)))
    rw [Matrix.mul_smul, Matrix.smul_mul, hsw, smul_neg]
  have hAY0A : A * Y0 * A = negOneSL2 * V := by
    have hsw := sl2_sandwich_one_sub (P := A) (Q := B) htrAB; apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, coe_negOneSL2_mul,
      coe_auxV_inv]
    change (A : Matrix (Fin 2) (Fin 2) F) *
        (w⁻¹ • (1 - ((A⁻¹ * B⁻¹ : SL(2, F)) : Matrix (Fin 2) (Fin 2) F))) *
        (A : Matrix (Fin 2) (Fin 2) F) =
      -(w⁻¹ • (1 - ((B * A : SL(2, F)) : Matrix (Fin 2) (Fin 2) F)))
    rw [Matrix.mul_smul, Matrix.smul_mul, hsw, smul_neg]
  cases b <;> cases c <;> cases d
  · refine ⟨1, Or.inl rfl, ?_⟩
    change (1 : SL(2, F)) * Y0 = 1 * A ^ (-1 : ℤ) * (A * Y0); rw [zpow_neg_one]; group
  · refine ⟨negOneSL2, Or.inr rfl, ?_⟩
    change (1 : SL(2, F)) * Z = negOneSL2 * A ^ (1 : ℤ) * J0; rw [zpow_one, one_mul]
  · refine ⟨negOneSL2, Or.inr rfl, ?_⟩
    change B⁻¹ * J0 * Y0 * Y0 = negOneSL2 * A ^ (1 : ℤ) * J0; rw [zpow_one]
    calc B⁻¹ * J0 * Y0 * Y0
        = (B⁻¹ * J0 * negOneSL2) * A⁻¹ * B⁻¹ := by rw [mul_assoc (B⁻¹ * J0), hY0_sq]; group
      _ = negOneSL2 * B⁻¹ * (J0 * A⁻¹) * B⁻¹ := by rw [← negOneSL2_mul_comm]; group
      _ = negOneSL2 * (B⁻¹ * B) * (J0 * B⁻¹) := by rw [hJ0_Ai]; group
      _ = negOneSL2 * A * J0 := by rw [inv_mul_cancel, mul_one, hJ0_Bi]; group
  · refine ⟨negOneSL2, Or.inr rfl, ?_⟩
    change B⁻¹ * J0 * Y0 * Z = negOneSL2 * A ^ (-1 : ℤ) * (A * Y0); rw [zpow_neg_one]
    calc B⁻¹ * J0 * Y0 * Z = B⁻¹ * (V * J0) * Z := by rw [mul_assoc B⁻¹, hJ0_Y0]
      _ = B⁻¹ * V * B⁻¹ := by rw [← mul_assoc B⁻¹ V J0, mul_assoc (B⁻¹ * V), hJ0_Z]
      _ = negOneSL2 * A⁻¹ * (A * Y0) := by rw [hBinvV]; group
  · refine ⟨negOneSL2, Or.inr rfl, ?_⟩
    change A * Y0 * Y0 = negOneSL2 * B ^ (-1 : ℤ) * 1; rw [zpow_neg_one, mul_one]
    calc A * Y0 * Y0 = (A * negOneSL2) * A⁻¹ * B⁻¹ := by rw [mul_assoc, hY0_sq]; group
      _ = negOneSL2 * B⁻¹ := by rw [← negOneSL2_mul_comm]; group
  · refine ⟨1, Or.inl rfl, ?_⟩
    change A * Y0 * Z = 1 * B ^ (1 : ℤ) * (B⁻¹ * J0 * Y0); rw [zpow_one, one_mul]
    calc A * Y0 * Z = (A * Y0 * negOneSL2) * A * J0 := by
          change A * Y0 * (negOneSL2 * A * J0) = _; group
      _ = negOneSL2 * (A * Y0 * A) * J0 := by rw [← negOneSL2_mul_comm]; group
      _ = negOneSL2 * (negOneSL2 * V) * J0 := by rw [hAY0A]
      _ = B * (B⁻¹ * J0 * Y0) := by rw [← mul_assoc, negOneSL2_sq, one_mul, ← hJ0_Y0]; group
  · refine ⟨1, Or.inl rfl, ?_⟩
    change J0 * Y0 = 1 * B ^ (1 : ℤ) * (B⁻¹ * J0 * Y0); rw [zpow_one]; group
  · refine ⟨1, Or.inl rfl, ?_⟩
    change J0 * Z = 1 * B ^ (-1 : ℤ) * 1; rw [zpow_neg_one, one_mul, mul_one]; exact hJ0_Z

private lemma ceilDiv_eq_div_add_one {q p i : ℕ} (hcop : Nat.Coprime q p)
    (hi1 : 1 ≤ i) (hip : i < p) : (i * q + p - 1) / p = (i * q) / p + 1 := by
  have hr_pos : 0 < (i * q) % p := Nat.pos_of_ne_zero fun h0 ↦
    Nat.not_lt.mpr (Nat.le_of_dvd (by omega)
      (hcop.symm.dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero h0))) hip
  have hr_lt : (i * q) % p < p := Nat.mod_lt _ (by omega)
  have hmod : i * q = ((i * q) / p) * p + (i * q) % p := by
    rw [Nat.mul_comm ((i * q) / p) p]; exact (Nat.div_add_mod (i * q) p).symm
  have h1 : ((i * q) / p + 1) * p = ((i * q) / p) * p + p := by ring
  have h2 : ((i * q) / p + 1 + 1) * p = ((i * q) / p) * p + 2 * p := by ring
  rw [nat_div_eq_iff (by omega)]; omega

private lemma ceilDiv_step_le_one {q p k : ℕ} (hp : 0 < p) (hqp : q < p) :
    ((k + 1) * q + p - 1) / p = (k * q + p - 1) / p ∨
      ((k + 1) * q + p - 1) / p = (k * q + p - 1) / p + 1 := by
  set y₀ := (k * q + p - 1) / p
  have hy₀ : y₀ * p ≤ k * q + p - 1 ∧ k * q + p - 1 < (y₀ + 1) * p := (nat_div_eq_iff hp).mp rfl
  have hmul : (k + 1) * q = k * q + q := by ring
  by_cases hlt : (k + 1) * q + p - 1 < (y₀ + 1) * p
  · left; rw [nat_div_eq_iff hp]; omega
  · right; rw [nat_div_eq_iff hp]
    have hsucc : (y₀ + 1 + 1) * p = (y₀ + 1) * p + p := by ring
    omega

private lemma christoffelPrefix_eq_pm_schubert {q p : ℕ} (hq : Odd q) (hp : Odd p)
    (hcop : Nat.Coprime q p) (hq0 : 0 < q) (hqp : q < p) (m : Fˣ) (u w z : F)
    (hw : w ^ 2 = -u - ((m : F) - (↑m⁻¹ : F)) ^ 2) (hz : z ^ 2 = u)
    (hw0 : w ≠ 0) (hz0 : z ≠ 0) :
    let V := auxV m u w hw hw0; let Z := negOneSL2 * Riley.rileyG m * auxJ0 u z hz hz0
    let X0 := Z * V; let Y0 := V⁻¹
    let W := FreeGroup.lift ![Riley.rileyG m, Riley.rileyH m u] (schubertWord q p)
    ∃ s : SL(2, F), (s = 1 ∨ s = negOneSL2) ∧
      christoffelPrefix X0 Y0 q p p = s * (W * Riley.rileyG m * auxJ0 u z hz hz0) := by
  intro V Z X0 Y0 W
  set φ : FreeGroup (Fin 2) →* SL(2, F) := FreeGroup.lift ![Riley.rileyG m, Riley.rileyH m u]
  set R := automatonState m u w z hw hz hw0 hz0
  have hXY : X0 * Y0 = Z := by simp [X0, Y0]
  have hp_pos : 0 < p := by omega
  have hodd_succ : ∀ n : ℕ, (!decide (Odd n)) = decide (Odd (n + 1)) := fun n ↦ by
    by_cases ho : Odd n
    · simp [ho, show ¬ Odd (n + 1) from by rcases ho with ⟨r, hr⟩; intro ⟨t, ht⟩; omega]
    · simp [ho, show Odd (n + 1) from by
        rcases Nat.not_odd_iff_even.mp ho with ⟨r, hr⟩; exact ⟨r, by omega⟩]
  have hprefix : ∀ k ≤ p - 1, ∃ s : SL(2, F), (s = 1 ∨ s = negOneSL2) ∧
      christoffelPrefix X0 Y0 q p k =
        s * (((List.range' 1 k).map (fun i ↦ φ (schubertLetter q p i))).prod *
          R (decide (Odd k)) (decide (Odd ((k * q + p - 1) / p)))) := by
    intro k hk; induction k with
    | zero => exact ⟨1, Or.inl rfl, by
        simp [R, automatonState, Nat.div_eq_of_lt (show p - 1 < p by omega)]⟩
    | succ k ih =>
      rcases ih (by omega) with ⟨s₁, hs₁, hih⟩
      set yk := (k * q + p - 1) / p; set yk1 := ((k + 1) * q + p - 1) / p
      set d : Bool := decide (yk1 ≠ yk)
      have hstep_eq : christoffelStep X0 Y0 q p k = if d then Z else Y0 := by
        rw [christoffelStep, hXY]; dsimp [d, yk, yk1]
        by_cases h : ((k + 1) * q + p - 1) / p = (k * q + p - 1) / p <;> simp [h]
      have hodd_k : (!decide (Odd k)) = decide (Odd (k + 1)) := hodd_succ k
      have hxor : xor (decide (Odd yk)) d = decide (Odd yk1) := by
        rcases ceilDiv_step_le_one (k := k) hp_pos hqp with heq | hsucc
        · rw [show d = false by simp [d, yk, yk1, heq], Bool.xor_false]; simp [yk, yk1, heq]
        · rw [show d = true by simp [d, yk, yk1, hsucc], Bool.xor_true,
            show yk1 = yk + 1 from hsucc, hodd_succ yk]
      have hletter : (if !decide (Odd k) then Riley.rileyG m else Riley.rileyH m u) ^
          (if xor (decide (Odd yk)) d then (1 : ℤ) else -1) = φ (schubertLetter q p (k + 1)) := by
        rw [hodd_k, hxor, schubertLetter_def, map_zpow, schubertExp_def]
        have hyk1 : yk1 = ((k + 1) * q) / p + 1 := ceilDiv_eq_div_add_one hcop (by omega) (by omega)
        have hpar : Odd yk1 ↔ Even (((k + 1) * q) / p) := by
          rw [hyk1]; exact ⟨fun ⟨r, hr⟩ ↦ ⟨r, by omega⟩, fun ⟨r, hr⟩ ↦ ⟨r, by omega⟩⟩
        by_cases he : Even (((k + 1) * q) / p)
        · by_cases ho : Odd (k + 1) <;> simp [ho, hpar.mpr he, he.neg_one_pow, φ]
        · have hd := Nat.not_even_iff_odd.mp he
          by_cases ho : Odd (k + 1) <;>
            simp [ho, show ¬ Odd yk1 from fun h ↦ he (hpar.mp h), hd.neg_one_pow, φ]
      rcases automaton_step m u w z hw hz hw0 hz0 (decide (Odd k)) (decide (Odd yk)) d with
        ⟨s₂, hs₂, htrans⟩
      refine ⟨s₁ * s₂, sign_mul_closed hs₁ hs₂, ?_⟩
      set P := ((List.range' 1 k).map (fun i ↦ φ (schubertLetter q p i))).prod
      have hrange : ((List.range' 1 (k + 1)).map (fun i ↦ φ (schubertLetter q p i))).prod =
          P * φ (schubertLetter q p (k + 1)) := by
        rw [List.range'_concat, List.map_append, List.prod_append]; simp [P, add_comm 1 k]
      rw [christoffelPrefix_succ, hih, hstep_eq, mul_assoc s₁, mul_assoc, htrans, hletter, hodd_k,
        hxor, hrange]
      have hcomm := sign_mul_comm hs₂ P
      set Q := φ (schubertLetter q p (k + 1)); set R1 := R (decide (Odd (k + 1))) (decide (Odd yk1))
      calc s₁ * (P * (s₂ * Q * R1)) = s₁ * ((P * s₂) * (Q * R1)) := by group
        _ = s₁ * s₂ * (P * Q * R1) := by rw [← hcomm]; group
  rcases hprefix (p - 1) le_rfl with ⟨s₁, hs₁, hlast⟩
  have hW : ((List.range' 1 (p - 1)).map (fun i ↦ φ (schubertLetter q p i))).prod = W := by
    change _ = φ (schubertWord q p); rw [schubertWord_def, map_list_prod, List.map_map]; rfl
  have hodd_pm1 : ¬ Odd (p - 1) := by rcases hp with ⟨r, rfl⟩; intro ⟨t, ht⟩; omega
  have hpq : p * q = q * p := Nat.mul_comm p q
  have hqsucc : (q + 1) * p = q * p + p := by ring
  have hy_pm1 : ((p - 1) * q + p - 1) / p = q := by
    rw [nat_div_eq_iff hp_pos]
    have hmul : (p - 1) * q + q = p * q := by cases p with | zero => omega | succ p' => simp; ring
    omega
  have hy_p : (p * q + p - 1) / p = q := by rw [nat_div_eq_iff hp_pos]; omega
  have hstep_last : christoffelStep X0 Y0 q p (p - 1) = Y0 := by
    rw [christoffelStep, Nat.sub_add_cancel hp_pos, hy_p, hy_pm1]; simp
  rcases automaton_step m u w z hw hz hw0 hz0 false true false with ⟨s₂, hs₂, htrans⟩
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.xor_false, zpow_one] at htrans
  have hlast_step : christoffelPrefix X0 Y0 q p p =
      christoffelPrefix X0 Y0 q p (p - 1) * christoffelStep X0 Y0 q p (p - 1) := by
    conv_lhs => arg 5; rw [← Nat.sub_add_cancel hp_pos]
    exact christoffelPrefix_succ X0 Y0 q p (p - 1)
  refine ⟨s₁ * s₂, sign_mul_closed hs₁ hs₂, ?_⟩
  rw [hlast_step, hlast, hW, decide_eq_false hodd_pm1, hy_pm1, decide_eq_true hq, hstep_last,
    mul_assoc s₁, mul_assoc, htrans]
  have hcomm := sign_mul_comm hs₂ W
  change s₁ * (W * (s₂ * Riley.rileyG m * auxJ0 u z hz hz0)) = _
  calc s₁ * (W * (s₂ * Riley.rileyG m * auxJ0 u z hz hz0))
      = s₁ * ((W * s₂) * (Riley.rileyG m * auxJ0 u z hz hz0)) := by group
    _ = s₁ * s₂ * (W * Riley.rileyG m * auxJ0 u z hz hz0) := by rw [← hcomm]; group

private lemma rat_num_den_of_coprime {q p : ℕ} (hp : 0 < p) (hcop : Nat.Coprime q p) :
    ((q : ℚ) / p).num = q ∧ ((q : ℚ) / p).den = p := by
  set r : ℚ := (q : ℚ) / p
  have hnum_nn : 0 ≤ r.num :=
    Rat.num_nonneg.mpr (div_nonneg (Nat.cast_nonneg q) (Nat.cast_nonneg p))
  have hmul_q : (r.num : ℚ) * p = q * r.den := by
    calc (r.num : ℚ) * p = (r * p) * r.den := by rw [← Rat.mul_den_eq_num r]; ring
      _ = q * r.den := by rw [div_mul_cancel₀ (q : ℚ) (Nat.cast_ne_zero.mpr hp.ne')]
  have hmul : r.num.natAbs * p = q * r.den := by
    have hz : r.num * p = q * r.den := by exact_mod_cast hmul_q
    zify; rw [abs_of_nonneg hnum_nn]; exact hz
  have hden : r.den = p := Nat.dvd_antisymm
    (r.reduced.symm.dvd_of_dvd_mul_left ⟨q, by linarith⟩)
    (hcop.symm.dvd_of_dvd_mul_left ⟨r.num.natAbs, by linarith⟩)
  have hnum_abs : r.num.natAbs = q := Nat.eq_of_mul_eq_mul_right hp (by rwa [hden] at hmul)
  exact ⟨by omega, hden⟩

private lemma aeval_comp {R : Type*} [CommRing R] (f : Fin 2 → MvPolynomial (Fin 2) ℤ)
    (g : Fin 2 → R) (P : MvPolynomial (Fin 2) ℤ) :
    MvPolynomial.aeval g (MvPolynomial.aeval f P) =
      MvPolynomial.aeval (fun i ↦ MvPolynomial.aeval g (f i)) P :=
  congr_fun (congr_arg DFunLike.coe (show (MvPolynomial.aeval g).comp (MvPolynomial.aeval f) =
    MvPolynomial.aeval (fun i ↦ MvPolynomial.aeval g (f i)) from
      MvPolynomial.algHom_ext fun i ↦ by simp)) P

/-- Over any field $F$ containing square roots $w, z$ of $2 + (2 - u) - (m + m^{-1})^2$ and $u$
respectively ($w, z \ne 0$), the reduced Farey trace polynomial $T^0_{q/p}$ evaluated at
$(w^2, z^2)$ agrees up to sign with the Riley polynomial $\phi_{q, p}(m, u)$. -/
theorem fareyT0Poly_aeval_eq_pm_rileyPolyEval_of_sq {q p : ℕ} (hq : Odd q) (hp : Odd p)
    (hcop : Nat.Coprime q p) (hq0 : 0 < q) (hqp : q < p) (m : Fˣ) (u w z : F)
    (hw : w ^ 2 = 2 + (2 - u) - ((m : F) + (↑m⁻¹ : F)) ^ 2) (hz : z ^ 2 = u)
    (hw0 : w ≠ 0) (hz0 : z ≠ 0) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      MvPolynomial.aeval ![2 + (2 - u) - ((m : F) + (↑m⁻¹ : F)) ^ 2, u]
          (Farey.fareyT0Poly (((q : ℚ) / p : ℚ) : WithTop ℚ)) =
        (ε : F) * rileyPolyEval q p m u := by
  have hw' : w ^ 2 = -u - ((m : F) - (↑m⁻¹ : F)) ^ 2 := by
    linear_combination hw - 4 * Units.mul_inv m
  let V := auxV m u w hw' hw0; let Z := negOneSL2 * Riley.rileyG m * auxJ0 u z hz hz0
  let X0 := Z * V; let Y0 := V⁻¹
  have htr := automaton_traces m u w z hw' hz hw0 hz0
  set α : WithTop ℚ := (((q : ℚ) / p : ℚ) : WithTop ℚ)
  have hnd := rat_num_den_of_coprime (by omega : 0 < p) hcop
  have htrace_eq : Farey.sl2FareyTrace X0 Y0 = Farey.fareyEval 0 w z :=
    (Farey.isFareyRecursive_sl2FareyTrace X0 Y0).eq_of_values
      (Farey.isFareyRecursive_fareyEval 0 w z)
      ((Farey.sl2FareyTrace_top X0 Y0).trans (htr.1.trans (Farey.fareyEval_top 0 w z).symm))
      ((Farey.sl2FareyTrace_zero X0 Y0).trans (htr.2.1.trans (Farey.fareyEval_zero 0 w z).symm))
      ((Farey.sl2FareyTrace_one X0 Y0).trans (htr.2.2.trans (Farey.fareyEval_one 0 w z).symm))
  have hT_eq : MvPolynomial.aeval ![w, z] (Farey.fareyT α) =
      (Farey.euclidMat X0 Y0 q p : Matrix (Fin 2) (Fin 2) F).trace := by
    rw [Farey.aeval_fareyT_eq_fareyEval, ← htrace_eq, Farey.sl2FareyTrace_def]
    simp [α, hnd.1, hnd.2]
  have hfac : Farey.fareyFactor α = MvPolynomial.X 1 := by
    rw [Farey.fareyFactor_def, slopeNum_coe, slopeDen_coe, hnd.1, hnd.2]
    have hnq : ¬ Even (q : ℤ) := by rcases hq with ⟨k, rfl⟩; intro ⟨r, hr⟩; omega
    simp [hnq, Nat.not_even_iff_odd.mpr hp]
  have hcomp : MvPolynomial.aeval ![w, z] (Farey.fareyT0 α) =
      MvPolynomial.aeval ![w ^ 2, z ^ 2] (Farey.fareyT0Poly α) := by
    rw [Farey.fareyT0_def, aeval_comp]; congr 2; ext i; fin_cases i <;> simp
  have hlhs : MvPolynomial.aeval ![w, z] (Farey.fareyT α) =
      z * MvPolynomial.aeval ![w ^ 2, z ^ 2] (Farey.fareyT0Poly α) := by
    rw [Farey.fareyT_eq_fareyFactor_mul_fareyT0, map_mul, hfac, hcomp]; simp
  have harg : (![2 + (2 - u) - ((m : F) + (↑m⁻¹ : F)) ^ 2, u] : Fin 2 → F) = ![w ^ 2, z ^ 2] := by
    rw [hw, hz]
  rcases christoffelPrefix_eq_pm_schubert hq hp hcop hq0 hqp m u w z hw' hz hw0 hz0 with
    ⟨s, hs, hcp⟩
  have htr_prod :
      ((FreeGroup.lift ![Riley.rileyG m, Riley.rileyH m u] (schubertWord q p) *
          Riley.rileyG m * auxJ0 u z hz hz0 : SL(2, F)) : Matrix (Fin 2) (Fin 2) F).trace =
        -z * rileyPolyEval q p m u := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm]
    change ((z⁻¹ • J u) *
      ((FreeGroup.lift ![Riley.rileyG m, Riley.rileyH m u] (schubertWord q p) *
        Riley.rileyG m : SL(2, F)) : Matrix (Fin 2) (Fin 2) F)).trace = _
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      trace_J_mul_schubertWord_mul_rileyG hq hp hcop m u, ← hz]; field_simp [hz0]
  rw [← christoffelPrefix_eq_euclidMat X0 Y0 hq0 hqp.le hcop, hcp] at hT_eq
  rcases hs with rfl | rfl
  · refine ⟨-1, Or.inr rfl, mul_left_cancel₀ hz0 ?_⟩
    rw [harg, ← hlhs, hT_eq, one_mul, htr_prod]; simp
  · refine ⟨1, Or.inl rfl, mul_left_cancel₀ hz0 ?_⟩
    rw [harg, ← hlhs, hT_eq, coe_negOneSL2_mul, Matrix.trace_neg, htr_prod]; simp

end Automaton

/-! ### Chesebro's Characterization of Two-Bridge Irreducible Character Varieties -/

section CharacterVariety

/-- Defining two-variable polynomial $\Psi_{q, p}(x, y) \in \mathbb{Z}[x, y]$ of the irreducible
$\mathrm{SL}_2$ character variety of `TwoBridgeGroup q p`, obtained from `Farey.fareyT0Poly` by
substituting $w^2 = 2 + y - x^2$ and $z^2 = 2 - y$. -/
noncomputable def twoBridgeIrredPoly (q p : ℕ) : MvPolynomial (Fin 2) ℤ :=
  MvPolynomial.aeval ![2 + MvPolynomial.X 1 - MvPolynomial.X 0 ^ 2, 2 - MvPolynomial.X 1]
    (Farey.fareyT0Poly (((q : ℚ) / p : ℚ) : WithTop ℚ))

lemma twoBridgeIrredPoly_def (q p : ℕ) :
    twoBridgeIrredPoly q p =
      MvPolynomial.aeval ![2 + MvPolynomial.X 1 - MvPolynomial.X 0 ^ 2, 2 - MvPolynomial.X 1]
        (Farey.fareyT0Poly (((q : ℚ) / p : ℚ) : WithTop ℚ)) := by rw [twoBridgeIrredPoly]

/-- Evaluation of `twoBridgeIrredPoly q p` at $(x, y)$ in any commutative ring equals evaluation of
`Farey.fareyT0Poly (q / p)` at $(2 + y - x^2, 2 - y)$. -/
@[simp, grind =] theorem aeval_twoBridgeIrredPoly {R : Type*} [CommRing R] (q p : ℕ) (x y : R) :
    MvPolynomial.aeval ![x, y] (twoBridgeIrredPoly q p) =
      MvPolynomial.aeval ![2 + y - x ^ 2, 2 - y]
        (Farey.fareyT0Poly (((q : ℚ) / p : ℚ) : WithTop ℚ)) := by
  rw [twoBridgeIrredPoly_def, aeval_comp]; congr 2; ext i; fin_cases i <;> simp

private lemma exists_root_quad {F : Type*} [Field F] [IsAlgClosed F] (b c : F) :
    ∃ r : F, r ^ 2 + b * r + c = 0 := by
  let f : Polynomial F := Polynomial.X ^ 2 + (Polynomial.C b * Polynomial.X + Polynomial.C c)
  have hlt : (Polynomial.C b * Polynomial.X + Polynomial.C c : Polynomial F).degree <
      (Polynomial.X ^ 2 : Polynomial F).degree := by
    rw [Polynomial.degree_X_pow]
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_
      (lt_of_le_of_lt Polynomial.degree_C_le (by norm_num)))
    exact lt_of_le_of_lt ((Polynomial.degree_mul_le _ _).trans
      (add_le_add Polynomial.degree_C_le (by rw [Polynomial.degree_X]))) (by norm_num)
  have hdeg : f.degree ≠ 0 := by
    rw [Polynomial.degree_add_eq_left_of_degree_lt hlt, Polynomial.degree_X_pow]; norm_num
  rcases IsAlgClosed.exists_root f hdeg with ⟨r, hr⟩
  simp only [Polynomial.IsRoot.def, f, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at hr
  exact ⟨r, by linear_combination hr⟩

private lemma exists_sq_eq {F : Type*} [Field F] [IsAlgClosed F] (a : F) : ∃ r : F, r ^ 2 = a := by
  rcases exists_root_quad (0 : F) (-a) with ⟨r, hr⟩; exact ⟨r, by linear_combination hr⟩

private lemma exists_unit_sum_inv {F : Type*} [Field F] [IsAlgClosed F] (x : F) :
    ∃ m : Fˣ, (m : F) + (↑m⁻¹ : F) = x := by
  rcases exists_root_quad (-x) (1 : F) with ⟨r, hr⟩
  have hr0 : r ≠ 0 := fun h0 ↦ by rw [h0] at hr; norm_num at hr
  refine ⟨Units.mk0 r hr0, mul_right_cancel₀ hr0 ?_⟩
  simp only [Units.val_mk0, Units.val_inv_eq_inv_val, add_mul, inv_mul_cancel₀ hr0]
  linear_combination hr

/-- Over an algebraically closed field $F$, for odd coprime $0 < q < p$ and Riley parameters
$(m, u)$ on the irreducible locus $u \ne 0$ and $2 + (2 - u) - (m + m^{-1})^2 \ne 0$, the reduced
Farey trace polynomial $T^0_{q/p}$ evaluated at $(2 + (2 - u) - (m + m^{-1})^2, u)$ agrees up to
sign with `rileyPolyEval q p m u`. -/
theorem fareyT0Poly_aeval_eq_pm_rileyPolyEval {F : Type*} [Field F] [IsAlgClosed F]
    {q p : ℕ} (hq : Odd q) (hp : Odd p) (hcop : Nat.Coprime q p) (hq0 : 0 < q) (hqp : q < p)
    (m : Fˣ) (u : F) (hu : u ≠ 0) (hw : 2 + (2 - u) - ((m : F) + (↑m⁻¹ : F)) ^ 2 ≠ 0) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      MvPolynomial.aeval ![2 + (2 - u) - ((m : F) + (↑m⁻¹ : F)) ^ 2, u]
          (Farey.fareyT0Poly (((q : ℚ) / p : ℚ) : WithTop ℚ)) =
        (ε : F) * rileyPolyEval q p m u := by
  rcases exists_sq_eq (2 + (2 - u) - ((m : F) + (↑m⁻¹ : F)) ^ 2) with ⟨w, hww⟩
  rcases exists_sq_eq u with ⟨z, hzz⟩
  exact fareyT0Poly_aeval_eq_pm_rileyPolyEval_of_sq hq hp hcop hq0 hqp m u w z hww hzz
    (fun h0 ↦ hw (by rw [← hww, h0]; simp)) (fun h0 ↦ hu (by rw [← hzz, h0]; simp))

/-- Chesebro's characterization of the irreducible $\mathrm{SL}_2(F)$ character variety of a
two-bridge knot group: over an algebraically closed field $F$, for odd coprime $0 < q < p$, a pair
$(x, y) \in F^2$ arises as `twoBridgeCharCoords ρ` of an irreducible representation
$\rho : G(q, p) \to \mathrm{SL}_2(F)$ if and only if $(y - 2)(2 + y - x^2) \ne 0$ and
$T^0_{q/p}(2 + y - x^2, 2 - y) = 0$. -/
theorem mem_twoBridgeIrredCharVariety_iff {F : Type*} [Field F] [IsAlgClosed F]
    {q p : ℕ} (hq : Odd q) (hp : Odd p) (hcop : Nat.Coprime q p) (hq0 : 0 < q) (hqp : q < p)
    (x y : F) :
    (∃ ρ : TwoBridgeGroup q p →* SL(2, F),
        ¬ Riley.IsReducibleSL2Rep ρ ∧ twoBridgeCharCoords ρ = (x, y)) ↔
      (y - 2) * (2 + y - x ^ 2) ≠ 0 ∧
        MvPolynomial.aeval ![2 + y - x ^ 2, 2 - y]
          (Farey.fareyT0Poly (((q : ℚ) / p : ℚ) : WithTop ℚ)) = 0 := by
  constructor
  · rintro ⟨ρ, hirr, hxy⟩
    rcases exists_conj_riley_of_not_isReducible ρ hirr with ⟨P, m, u, hA, hB, hcoords, hne⟩
    rw [hxy] at hcoords; rcases Prod.mk.inj hcoords with ⟨rfl, rfl⟩
    refine ⟨hne, ?_⟩
    have hu0 : u ≠ 0 := fun h0 ↦ hne (by simp [h0])
    have hw0 : 2 + (2 - u) - ((m : F) + (↑m⁻¹ : F)) ^ 2 ≠ 0 := right_ne_zero_of_mul hne
    let ρ' : TwoBridgeGroup q p →* SL(2, F) := (MulAut.conj P).toMonoidHom.comp ρ
    have hrel : FreeGroup.lift ![Riley.rileyG m, Riley.rileyH m u] (schubertWord q p) *
        Riley.rileyG m =
        Riley.rileyH m u *
          FreeGroup.lift ![Riley.rileyG m, Riley.rileyH m u] (schubertWord q p) := by
      have h := congr_arg ρ' (rel_eq q p)
      rwa [map_mul, map_mul, map_mk, show ρ' (genA q p) = Riley.rileyG m from hA,
        show ρ' (genB q p) = Riley.rileyH m u from hB] at h
    have hφ : rileyPolyEval q p m u = 0 := (riley_rel_iff hq hp hcop m u).mp hrel
    rcases fareyT0Poly_aeval_eq_pm_rileyPolyEval hq hp hcop hq0 hqp m u hu0 hw0 with ⟨ε, _, heq⟩
    rw [show (2 : F) - (2 - u) = u by ring, heq, hφ, mul_zero]
  · rintro ⟨hne, hpoly⟩
    rcases exists_unit_sum_inv x with ⟨m, hm⟩
    set u : F := 2 - y
    have hu0 : u ≠ 0 := fun h0 ↦ hne (by rw [show y - 2 = -u by ring, h0, neg_zero, zero_mul])
    have hw0 : 2 + (2 - u) - ((m : F) + (↑m⁻¹ : F)) ^ 2 ≠ 0 := by
      rw [hm, show (2 : F) - u = y by ring]; exact right_ne_zero_of_mul hne
    rcases fareyT0Poly_aeval_eq_pm_rileyPolyEval hq hp hcop hq0 hqp m u hu0 hw0 with ⟨ε, hε, heq⟩
    have hpoly' : MvPolynomial.aeval ![2 + (2 - u) - ((m : F) + (↑m⁻¹ : F)) ^ 2, u]
        (Farey.fareyT0Poly (((q : ℚ) / p : ℚ) : WithTop ℚ)) = 0 := by
      rw [hm, show (2 : F) - u = y by ring]; exact hpoly
    have hε_ne : (ε : F) ≠ 0 := by rcases hε with rfl | rfl <;> simp
    have hφ : rileyPolyEval q p m u = 0 :=
      (mul_eq_zero.mp (heq.symm.trans hpoly')).resolve_left hε_ne
    let ρ : TwoBridgeGroup q p →* SL(2, F) := rileyRep hq hp hcop m u hφ
    refine ⟨ρ, ?_, ?_⟩
    · rw [isReducibleSL2Rep_twoBridgeGroup_iff, rileyRep_genA, rileyRep_genB,
        Riley.isReducibleSL2Family_rileyPair_iff]
      rintro (h0 | hred)
      · exact hu0 h0
      · exact hw0 (by linear_combination -hred - 4 * Units.mul_inv m)
    · have hc := twoBridgeCharCoords_riley ρ m u (rileyRep_genA _ _ _ _ _ _)
        (rileyRep_genB _ _ _ _ _ _)
      exact Prod.ext (by rw [twoBridgeCharCoords_fst, hc.1, hm])
        (by rw [twoBridgeCharCoords_snd, hc.2.2.1]; ring)

/-- Equivalent form of `mem_twoBridgeIrredCharVariety_iff` in terms of `twoBridgeIrredPoly q p`. -/
theorem mem_twoBridgeIrredCharVariety_iff_twoBridgeIrredPoly {F : Type*} [Field F] [IsAlgClosed F]
    {q p : ℕ} (hq : Odd q) (hp : Odd p) (hcop : Nat.Coprime q p) (hq0 : 0 < q) (hqp : q < p)
    (x y : F) :
    (∃ ρ : TwoBridgeGroup q p →* SL(2, F),
        ¬ Riley.IsReducibleSL2Rep ρ ∧ twoBridgeCharCoords ρ = (x, y)) ↔
      (y - 2) * (2 + y - x ^ 2) ≠ 0 ∧
        MvPolynomial.aeval ![x, y] (twoBridgeIrredPoly q p) = 0 := by
  rw [aeval_twoBridgeIrredPoly]; exact mem_twoBridgeIrredCharVariety_iff hq hp hcop hq0 hqp x y

/-! ### Explicit Polynomials and Witnesses for Trefoil ($1/3$) and Figure-Eight ($3/5$) -/

/-- For the trefoil $(q, p) = (1, 3)$, `twoBridgeIrredPoly 1 3 = -(X 0 ^ 2 - X 1 - 1)`. -/
theorem twoBridgeIrredPoly_one_three :
    twoBridgeIrredPoly 1 3 = -(MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 - 1) := by
  rw [twoBridgeIrredPoly_def, show (((1 : ℕ) : ℚ) / (3 : ℕ) : ℚ) = (1 / 3 : ℚ) by norm_num,
    Farey.fareyT0Poly_one_third, map_sub, MvPolynomial.aeval_X, map_one]
  simp only [Matrix.cons_val_zero]; ring

/-- Reduced Farey trace polynomial on the figure-eight slope $3/5$:
$T^0_{3/5}(u, v) = u v - u - 1$. -/
theorem fareyT0Poly_three_fifths :
    Farey.fareyT0Poly ((3 / 5 : ℚ) : WithTop ℚ) =
      MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 0 - 1 := by
  have hs : ∀ (a b : ℤ) (r : ℚ), b ≠ 0 → (a : ℚ) / b = r → homogeneousSlope a b = (r : WithTop ℚ) :=
    fun a b r hb hr ↦ by rw [homogeneousSlope_of_ne_zero hb, hr]
  have h12 : Farey.fareyT ((1 / 2 : ℚ) : WithTop ℚ) = MvPolynomial.X 0 * MvPolynomial.X 1 := by
    have h := Farey.isFareyRecursive_fareyT (0, 1) (1, 0) (by decide)
    rw [hs _ _ (1 / 2) (by decide) (by norm_num)] at h
    simpa [Farey.fareyT_top, Farey.fareyT_zero, Farey.fareyT_one] using h
  have h23 : Farey.fareyT ((2 / 3 : ℚ) : WithTop ℚ) =
      MvPolynomial.X 0 * (MvPolynomial.X 1 ^ 2 - 1) := by
    have h := Farey.isFareyRecursive_fareyT (1, 1) (0, 1) (by decide)
    rw [hs (0 + 2 * 1) (1 + 2 * 1) (2 / 3) (by decide) (by norm_num),
      hs (0 + 1) (1 + 1) (1 / 2) (by decide) (by norm_num),
      show homogeneousSlope 0 1 = 0 by simp, show homogeneousSlope 1 1 = 1 by simp,
      Farey.fareyT_zero, Farey.fareyT_one, h12] at h; rw [h]; ring
  have h35 : Farey.fareyT ((3 / 5 : ℚ) : WithTop ℚ) =
      MvPolynomial.X 1 * (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 2 - 1) :=
    by
      have h := Farey.isFareyRecursive_fareyT (1, 2) (1, 1) (by decide)
      rw [hs (1 + 2 * 1) (1 + 2 * 2) (3 / 5) (by decide) (by norm_num),
        hs (1 + 1) (1 + 2) (2 / 3) (by decide) (by norm_num),
        hs 1 2 (1 / 2) (by decide) (by norm_num), show homogeneousSlope 1 1 = 1 by simp,
        Farey.fareyT_one, h12, h23] at h; rw [h]; ring
  have hfac : Farey.fareyFactor ((3 / 5 : ℚ) : WithTop ℚ) = MvPolynomial.X 1 := by
    rw [Farey.fareyFactor_def, slopeNum_coe, slopeDen_coe,
      show (3 / 5 : ℚ).num = 3 by norm_num, show (3 / 5 : ℚ).den = 5 by norm_num]
    simp [show ¬ Even (3 : ℤ) by decide, show ¬ Even (5 : ℕ) by decide]
  exact (Farey.exists_fareyT0Poly ((3 / 5 : ℚ) : WithTop ℚ)).unique
    (Farey.fareyT_eq_fareyFactor_mul_fareyT0 _)
    (by rw [h35, hfac]; simp [map_sub, map_mul, map_one])

/-- For the figure-eight knot $(q, p) = (3, 5)$,
`twoBridgeIrredPoly 3 5 = (X 1 - 1) * X 0 ^ 2 - X 1 ^ 2 - X 1 + 1`. -/
theorem twoBridgeIrredPoly_three_fifths :
    twoBridgeIrredPoly 3 5 =
      (MvPolynomial.X 1 - 1) * MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2 -
        MvPolynomial.X 1 + 1 := by
  rw [twoBridgeIrredPoly_def, show (((3 : ℕ) : ℚ) / (5 : ℕ) : ℚ) = (3 / 5 : ℚ) by norm_num,
    fareyT0Poly_three_fifths, map_sub, map_sub, map_mul, map_one,
    MvPolynomial.aeval_X, MvPolynomial.aeval_X]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Positive witness for the trefoil $G(1, 3)$: over any algebraically closed field $F$, $(2, 3)$
lies in the irreducible $\mathrm{SL}_2(F)$ character variety. -/
theorem exists_irred_trefoil_charCoords {F : Type*} [Field F] [IsAlgClosed F] :
    ∃ ρ : TwoBridgeGroup 1 3 →* SL(2, F),
      ¬ Riley.IsReducibleSL2Rep ρ ∧ twoBridgeCharCoords ρ = (2, 3) := by
  rw [mem_twoBridgeIrredCharVariety_iff_twoBridgeIrredPoly odd_one (by decide) (by decide)
    zero_lt_one (by decide), twoBridgeIrredPoly_one_three]
  refine ⟨by norm_num, ?_⟩
  simp only [map_neg, map_sub, map_pow, map_one, MvPolynomial.aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one]; norm_num

/-- Positive witness for the figure-eight knot $G(3, 5)$: over any algebraically closed field $F$,
there exists a parabolic irreducible $\mathrm{SL}_2(F)$-representation with character coordinates
$(2, y)$ satisfying $y^2 - 3 y + 3 = 0$. -/
theorem exists_irred_figureEight_charCoords {F : Type*} [Field F] [IsAlgClosed F] :
    ∃ (y : F) (ρ : TwoBridgeGroup 3 5 →* SL(2, F)),
      y ^ 2 - 3 * y + 3 = 0 ∧ ¬ Riley.IsReducibleSL2Rep ρ ∧ twoBridgeCharCoords ρ = (2, y) := by
  rcases exists_root_quad (-3 : F) (3 : F) with ⟨y, hy⟩
  have hy' : y ^ 2 - 3 * y + 3 = 0 := by linear_combination hy
  have hex : ∃ ρ : TwoBridgeGroup 3 5 →* SL(2, F),
      ¬ Riley.IsReducibleSL2Rep ρ ∧ twoBridgeCharCoords ρ = (2, y) := by
    rw [mem_twoBridgeIrredCharVariety_iff_twoBridgeIrredPoly (by decide) (by decide) (by decide)
      (by decide) (by decide), twoBridgeIrredPoly_three_fifths]
    refine ⟨fun h0 ↦ ?_, ?_⟩
    · have hy2 : y - 2 = 0 := by
        rcases mul_eq_zero.mp h0 with h | h; exacts [h, by linear_combination h]
      exact one_ne_zero (by linear_combination hy' - (y - 1) * hy2 : (1 : F) = 0)
    · simp only [map_add, map_sub, map_mul, map_pow, map_one, MvPolynomial.aeval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one]; linear_combination -hy'
  rcases hex with ⟨ρ, hirr, hcoords⟩; exact ⟨y, ρ, hy', hirr, hcoords⟩

/-- Negative witness: over any algebraically closed field $F$, no irreducible representation of
`TwoBridgeGroup q p` has second character coordinate $y = 2$. -/
theorem not_mem_twoBridgeIrredCharVariety_two {F : Type*} [Field F] [IsAlgClosed F]
    {q p : ℕ} (hq : Odd q) (hp : Odd p) (hcop : Nat.Coprime q p) (hq0 : 0 < q) (hqp : q < p)
    (x : F) :
    ¬ ∃ ρ : TwoBridgeGroup q p →* SL(2, F),
      ¬ Riley.IsReducibleSL2Rep ρ ∧ twoBridgeCharCoords ρ = (x, 2) := by
  rw [mem_twoBridgeIrredCharVariety_iff hq hp hcop hq0 hqp x 2]; simp

end CharacterVariety
end TwoBridge
end KnotTheory
