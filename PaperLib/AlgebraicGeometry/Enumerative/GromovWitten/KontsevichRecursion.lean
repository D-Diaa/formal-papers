module

public import PaperLib.AlgebraicGeometry.Enumerative.GromovWitten.PotentialRing
public import Mathlib.RingTheory.MvPowerSeries.Rename

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Kontsevich's Rational Plane Curve Recursion from the $\mathbb{P}^2$ WDVV Equations

On $\mathbb{P}^2$ with basis $(1, H, H^2)$, coordinates $(t_0, t_1, t_2)$ on `Fin 3`, and
anti-diagonal Poincaré pairing $\eta_{\mathbb{P}^2}$, the genus-zero Gromov–Witten prepotential is
$\Phi_F = \frac{1}{2} t_0^2 t_2 + \frac{1}{2} t_0 t_1^2 + F(t_1, t_2)$, with quantum series
$F_a(t_1, t_2) = \sum_{d = 1}^\infty a_d \exp(d t_1) \frac{t_2^{3d - 1}}{(3d - 1)!}$. We formalize
Kontsevich's PDE operator $\mathcal{W}$, quadratic weight $K(d_1, d_2)$, curve counts $N_d$
($N_1, \dots, N_6$, quartic cancellation, positivity, $((d - 1)!)^2$ growth), and the two-way
equivalence between the $81$ WDVV equations on $\mathbb{P}^2$, $\mathcal{W}(F) = 0$, and
Kontsevich's degree recursion.

## Main declarations

* `PaperLib.AlgebraicGeometry.kontsevichWDVVOp`, `PaperLib.AlgebraicGeometry.kontsevichWeight`,
  `PaperLib.AlgebraicGeometry.kontsevichCurveCount`: Kontsevich–WDVV PDE operator, quadratic
  weight $K(d_1, d_2) \in \mathbb{Z}$, and rational plane curve counts $N_d \in \mathbb{Z}$.
* `PaperLib.AlgebraicGeometry.kontsevichWeight_add_symm_mul_factorial`,
  `PaperLib.AlgebraicGeometry.two_le_kontsevichWeight_add_symm`,
  `PaperLib.AlgebraicGeometry.one_le_kontsevichCurveCount`,
  `PaperLib.AlgebraicGeometry.kontsevichCurveCount_lt_succ`,
  `PaperLib.AlgebraicGeometry.factorial_sq_le_kontsevichCurveCount`: quartic cancellation, kernel
  positivity, positivity, strict monotonicity, and $((d - 1)!)^2$ growth (with $N_2, \dots, N_6$).
* `PaperLib.AlgebraicGeometry.p2PoincareMetric`,
  `PaperLib.AlgebraicGeometry.isPoincareMetric_p2PoincareMetric`,
  `PaperLib.AlgebraicGeometry.p2Prepotential`,
  `PaperLib.AlgebraicGeometry.satisfiesFlatIdentity_p2Prepotential`,
  `PaperLib.AlgebraicGeometry.satisfiesWDVV_p2Prepotential_iff`: $\mathbb{P}^2$ metric,
  prepotential, flat identity, and 81-equation `SatisfiesWDVV` equivalence with
  `kontsevichWDVVOp F = 0`.
* `PaperLib.AlgebraicGeometry.p2QuantumSeries`,
  `PaperLib.AlgebraicGeometry.coeff_kontsevichWDVVOp_p2QuantumSeries`,
  `PaperLib.AlgebraicGeometry.kontsevichWDVVOp_p2QuantumSeries_eq_zero_iff`,
  `PaperLib.AlgebraicGeometry.p2Prepotential_p2QuantumSeries_wdvv_iff`,
  `PaperLib.AlgebraicGeometry.kontsevichWDVVOp_p2QuantumSeries_kontsevichCurveCount`,
  `PaperLib.AlgebraicGeometry.kontsevichWDVVOp_p2QuantumSeries_const_one_ne_zero`: quantum
  generating series, two-way recurrence equivalence, uniqueness under $a_1 = 1$, and witnesses.
-/

public section

namespace PaperLib.AlgebraicGeometry

open _root_.MvPowerSeries PaperLib.MvPowerSeries

/-! ### 1. Kontsevich–WDVV PDE operator, quadratic weight, and curve count sequence -/

section Definitions

variable {R : Type*} [CommRing R]

/-- Kontsevich–WDVV operator $\mathcal{W}(F) = \partial_2^3 F + (\partial_1^3 F)
(\partial_1 \partial_2^2 F) - (\partial_1^2 \partial_2 F)^2$ on `MvPowerSeries (Fin 2) R`. -/
@[expose] noncomputable def kontsevichWDVVOp (F : MvPowerSeries (Fin 2) R) :
    MvPowerSeries (Fin 2) R :=
  pderiv 1 (pderiv 1 (pderiv 1 F)) +
    pderiv 0 (pderiv 0 (pderiv 0 F)) * pderiv 0 (pderiv 1 (pderiv 1 F)) -
    (pderiv 0 (pderiv 0 (pderiv 1 F))) ^ 2

/-- Definitional unfolding of `kontsevichWDVVOp F`. -/
theorem kontsevichWDVVOp_def (F : MvPowerSeries (Fin 2) R) :
    kontsevichWDVVOp F = pderiv 1 (pderiv 1 (pderiv 1 F)) +
      pderiv 0 (pderiv 0 (pderiv 0 F)) * pderiv 0 (pderiv 1 (pderiv 1 F)) -
      (pderiv 0 (pderiv 0 (pderiv 1 F))) ^ 2 := rfl

/-- The Kontsevich–WDVV operator vanishes on `0 : MvPowerSeries (Fin 2) R`. -/
@[simp] theorem kontsevichWDVVOp_zero : kontsevichWDVVOp (0 : MvPowerSeries (Fin 2) R) = 0 := by
  simp [kontsevichWDVVOp]

/-- The Kontsevich–WDVV operator vanishes on constant power series `C r`. -/
@[simp] theorem kontsevichWDVVOp_C (r : R) : kontsevichWDVVOp (C r) = 0 := by
  simp [kontsevichWDVVOp]

/-- The Kontsevich–WDVV operator vanishes on coordinate indeterminates `X i`. -/
@[simp] theorem kontsevichWDVVOp_X (i : Fin 2) :
    kontsevichWDVVOp (X i : MvPowerSeries (Fin 2) R) = 0 := by
  fin_cases i <;> simp [kontsevichWDVVOp]

/-- Compatibility of `kontsevichWDVVOp` with coefficient ring homomorphisms `MvPowerSeries.map`. -/
theorem map_kontsevichWDVVOp {S : Type*} [CommRing S] (φ : R →+* S) (F : MvPowerSeries (Fin 2) R) :
    map φ (kontsevichWDVVOp F) = kontsevichWDVVOp (map φ F) := by
  have hm : ∀ (i : Fin 2) (g : MvPowerSeries (Fin 2) R), map φ (pderiv i g) = pderiv i (map φ g) :=
    fun _ _ ↦ by ext n; simp [coeff_pderiv]
  simp [kontsevichWDVVOp, hm]

/-- Kontsevich's quadratic weight $K(d_1, d_2) = d_1^2 d_2^2 \binom{3(d_1 + d_2) - 4}{3d_1 - 2}
- d_1^3 d_2 \binom{3(d_1 + d_2) - 4}{3d_1 - 1} \in \mathbb{Z}$. -/
@[expose] def kontsevichWeight (d₁ d₂ : ℕ) : ℤ :=
  (d₁ : ℤ) ^ 2 * (d₂ : ℤ) ^ 2 * (Nat.choose (3 * (d₁ + d₂) - 4) (3 * d₁ - 2) : ℤ) -
    (d₁ : ℤ) ^ 3 * (d₂ : ℤ) * (Nat.choose (3 * (d₁ + d₂) - 4) (3 * d₁ - 1) : ℤ)

/-- Definitional unfolding of `kontsevichWeight d₁ d₂`. -/
theorem kontsevichWeight_def (d₁ d₂ : ℕ) :
    kontsevichWeight d₁ d₂ =
      (d₁ : ℤ) ^ 2 * (d₂ : ℤ) ^ 2 * (Nat.choose (3 * (d₁ + d₂) - 4) (3 * d₁ - 2) : ℤ) -
        (d₁ : ℤ) ^ 3 * (d₂ : ℤ) * (Nat.choose (3 * (d₁ + d₂) - 4) (3 * d₁ - 1) : ℤ) := rfl

/-- Kontsevich's quadratic weight vanishes when the first degree is `0`. -/
@[simp] theorem kontsevichWeight_zero_left (d₂ : ℕ) : kontsevichWeight 0 d₂ = 0 := by
  simp [kontsevichWeight]

/-- Kontsevich's quadratic weight vanishes when the second degree is `0`. -/
@[simp] theorem kontsevichWeight_zero_right (d₁ : ℕ) : kontsevichWeight d₁ 0 = 0 := by
  simp [kontsevichWeight]

/-- Base evaluation of Kontsevich's quadratic weight: $K(1, 1) = 1$. -/
@[simp] theorem kontsevichWeight_one_one : kontsevichWeight 1 1 = 1 := rfl

/-- Kontsevich's rational plane curve sequence $(N_d)_{d \ge 0}$ in $\mathbb{Z}$, defined by
$N_0 = 0$, $N_1 = 1$, and $N_d = \sum_{d_1 = 1}^{d - 1} N_{d_1} N_{d - d_1} K(d_1, d - d_1)$ for
$d \ge 2$. -/
@[expose] def kontsevichCurveCount : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | d + 2 => (Finset.Ico 1 (d + 2)).attach.sum fun x ↦
      have _hd₁ : x.1 < d + 2 := (Finset.mem_Ico.mp x.2).2
      have _hsub : d + 2 - x.1 < d + 2 := Nat.sub_lt (Nat.succ_pos _) (Finset.mem_Ico.mp x.2).1
      kontsevichCurveCount x.1 * kontsevichCurveCount (d + 2 - x.1) *
        kontsevichWeight x.1 (d + 2 - x.1)

/-- Base value $N_0 = 0$ of Kontsevich's rational plane curve sequence. -/
@[simp] theorem kontsevichCurveCount_zero : kontsevichCurveCount 0 = 0 := by
  rw [kontsevichCurveCount]

/-- Base value $N_1 = 1$: there is a unique line through $2$ distinct points in $\mathbb{P}^2$. -/
@[simp] theorem kontsevichCurveCount_one : kontsevichCurveCount 1 = 1 := by
  rw [kontsevichCurveCount]

/-- Unfolded Kontsevich degree recurrence for $N_d$ when $d \ge 2$. -/
theorem kontsevichCurveCount_eq_sum {d : ℕ} (hd : 2 ≤ d) :
    kontsevichCurveCount d = ∑ d₁ ∈ Finset.Ico 1 d,
      kontsevichCurveCount d₁ * kontsevichCurveCount (d - d₁) * kontsevichWeight d₁ (d - d₁) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  rw [kontsevichCurveCount]
  exact Finset.sum_attach (Finset.Ico 1 (k + 2)) fun d₁ ↦
    kontsevichCurveCount d₁ * kontsevichCurveCount (k + 2 - d₁) * kontsevichWeight d₁ (k + 2 - d₁)

end Definitions

/-! ### 2. Enumerative evaluations, quartic cancellation, positivity, and factorial-square growth -/

section PositivityAndGrowth

/-- There is $N_2 = 1$ smooth conic through $5$ general points in $\mathbb{P}^2$. -/
@[simp] theorem kontsevichCurveCount_two : kontsevichCurveCount 2 = 1 := by
  rw [kontsevichCurveCount_eq_sum le_rfl]; simp

/-- There are $N_3 = 12$ nodal rational cubics through $8$ general points in $\mathbb{P}^2$. -/
@[simp] theorem kontsevichCurveCount_three : kontsevichCurveCount 3 = 12 := by
  rw [kontsevichCurveCount_eq_sum (by decide : 2 ≤ 3)]
  simp [Finset.sum_Ico_succ_top, kontsevichWeight, Nat.choose]

/-- Zeuthen's count: there are $N_4 = 620$ rational plane quartics through $11$ general points. -/
@[simp] theorem kontsevichCurveCount_four : kontsevichCurveCount 4 = 620 := by
  rw [kontsevichCurveCount_eq_sum (by decide : 2 ≤ 4)]
  simp [Finset.sum_Ico_succ_top, kontsevichWeight, Nat.choose]

/-- There are $N_5 = 87304$ rational plane quintics through $14$ general points. -/
theorem kontsevichCurveCount_five : kontsevichCurveCount 5 = 87304 := by
  rw [kontsevichCurveCount_eq_sum (by decide : 2 ≤ 5)]
  simp [Finset.sum_Ico_succ_top, kontsevichWeight, Nat.choose]

/-- There are $N_6 = 26312976$ rational plane sextics through $17$ general points. -/
theorem kontsevichCurveCount_six : kontsevichCurveCount 6 = 26312976 := by
  rw [kontsevichCurveCount_eq_sum (by decide : 2 ≤ 6)]
  simp [Finset.sum_Ico_succ_top, kontsevichCurveCount_five, kontsevichWeight, Nat.choose]

private lemma choose_mul_fac_first {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) :
    (Nat.choose (3 * (d₁ + d₂) - 4) (3 * d₁ - 2) : ℤ) *
        ((3 * d₁ - 1).factorial : ℤ) * ((3 * d₂ - 1).factorial : ℤ) =
      ((3 * (d₁ + d₂) - 4).factorial : ℤ) * (3 * (d₁ : ℤ) - 1) * (3 * (d₂ : ℤ) - 1) := by
  have hch := Nat.choose_mul_factorial_mul_factorial (by omega : 3 * d₁ - 2 ≤ 3 * (d₁ + d₂) - 4)
  rw [show (3 * (d₁ + d₂) - 4) - (3 * d₁ - 2) = 3 * d₂ - 2 by omega] at hch
  have hnat : Nat.choose (3 * (d₁ + d₂) - 4) (3 * d₁ - 2) *
      (3 * d₁ - 1).factorial * (3 * d₂ - 1).factorial =
      (3 * (d₁ + d₂) - 4).factorial * (3 * d₁ - 1) * (3 * d₂ - 1) := by
    rw [← Nat.mul_factorial_pred (by omega : 3 * d₁ - 1 ≠ 0),
      ← Nat.mul_factorial_pred (by omega : 3 * d₂ - 1 ≠ 0),
      show 3 * d₁ - 1 - 1 = 3 * d₁ - 2 by omega, show 3 * d₂ - 1 - 1 = 3 * d₂ - 2 by omega]
    linear_combination ((3 * d₁ - 1) * (3 * d₂ - 1)) * hch
  simpa only [Nat.cast_mul, show ((3 * d₁ - 1 : ℕ) : ℤ) = 3 * d₁ - 1 by omega,
    show ((3 * d₂ - 1 : ℕ) : ℤ) = 3 * d₂ - 1 by omega] using congrArg (Nat.cast (R := ℤ)) hnat

private lemma choose_mul_fac_second {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) :
    (Nat.choose (3 * (d₁ + d₂) - 4) (3 * d₁ - 1) : ℤ) *
        ((3 * d₁ - 1).factorial : ℤ) * ((3 * d₂ - 1).factorial : ℤ) =
      ((3 * (d₁ + d₂) - 4).factorial : ℤ) * (3 * (d₂ : ℤ) - 1) * (3 * (d₂ : ℤ) - 2) := by
  rcases eq_or_lt_of_le hd₂ with rfl | hd₂'
  · rw [show 3 * (d₁ + 1) - 4 = 3 * d₁ - 1 by omega, Nat.choose_self]; norm_num
  · have hch := Nat.choose_mul_factorial_mul_factorial (by omega : 3 * d₁ - 1 ≤ 3 * (d₁ + d₂) - 4)
    rw [show (3 * (d₁ + d₂) - 4) - (3 * d₁ - 1) = 3 * d₂ - 3 by omega] at hch
    have hnat : Nat.choose (3 * (d₁ + d₂) - 4) (3 * d₁ - 1) *
        (3 * d₁ - 1).factorial * (3 * d₂ - 1).factorial =
        (3 * (d₁ + d₂) - 4).factorial * (3 * d₂ - 1) * (3 * d₂ - 2) := by
      rw [← Nat.mul_factorial_pred (by omega : 3 * d₂ - 1 ≠ 0),
        show 3 * d₂ - 1 - 1 = 3 * d₂ - 2 by omega,
        ← Nat.mul_factorial_pred (by omega : 3 * d₂ - 2 ≠ 0),
        show 3 * d₂ - 2 - 1 = 3 * d₂ - 3 by omega]
      linear_combination ((3 * d₂ - 1) * (3 * d₂ - 2)) * hch
    simpa only [Nat.cast_mul, show ((3 * d₂ - 1 : ℕ) : ℤ) = 3 * d₂ - 1 by omega,
      show ((3 * d₂ - 2 : ℕ) : ℤ) = 3 * d₂ - 2 by omega] using congrArg (Nat.cast (R := ℤ)) hnat

/-- Factorial-cleared polynomial formula for $K(d_1, d_2)$ when $d_1, d_2 \ge 1$. -/
theorem kontsevichWeight_mul_factorial {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) :
    kontsevichWeight d₁ d₂ * ((3 * d₁ - 1).factorial : ℤ) * ((3 * d₂ - 1).factorial : ℤ) =
      ((3 * (d₁ + d₂) - 4).factorial : ℤ) *
        ((d₁ : ℤ) ^ 2 * (d₂ : ℤ) ^ 2 * (3 * (d₁ : ℤ) - 1) * (3 * (d₂ : ℤ) - 1) -
          (d₁ : ℤ) ^ 3 * (d₂ : ℤ) * (3 * (d₂ : ℤ) - 1) * (3 * (d₂ : ℤ) - 2)) := by
  rw [kontsevichWeight]
  linear_combination (d₁ : ℤ) ^ 2 * (d₂ : ℤ) ^ 2 * choose_mul_fac_first hd₁ hd₂ -
    (d₁ : ℤ) ^ 3 * (d₂ : ℤ) * choose_mul_fac_second hd₁ hd₂

/-- Quartic cancellation for $K(d_1, d_2) + K(d_2, d_1)$ when $d_1, d_2 \ge 1$. -/
theorem kontsevichWeight_add_symm_mul_factorial {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) :
    (kontsevichWeight d₁ d₂ + kontsevichWeight d₂ d₁) *
        ((3 * d₁ - 1).factorial : ℤ) * ((3 * d₂ - 1).factorial : ℤ) =
      (d₁ : ℤ) * (d₂ : ℤ) * ((3 * (d₁ + d₂) - 4).factorial : ℤ) *
        (3 * (d₁ : ℤ) * (d₂ : ℤ) * ((d₁ : ℤ) + (d₂ : ℤ)) -
          2 * ((d₁ : ℤ) ^ 2 - (d₁ : ℤ) * (d₂ : ℤ) + (d₂ : ℤ) ^ 2)) := by
  have h1 := kontsevichWeight_mul_factorial hd₁ hd₂
  have h2 := kontsevichWeight_mul_factorial hd₂ hd₁
  rw [add_comm d₂ d₁] at h2; linear_combination h1 + h2

/-- Exact cubic formula $2(K(1, m) + K(m, 1)) = m(m^2 + 5m - 2)$ for $m \ge 1$. -/
theorem two_mul_kontsevichWeight_one_add_symm {m : ℕ} (hm : 1 ≤ m) :
    2 * (kontsevichWeight 1 m + kontsevichWeight m 1) =
      (m : ℤ) * ((m : ℤ) ^ 2 + 5 * (m : ℤ) - 2) := by
  have hid := kontsevichWeight_add_symm_mul_factorial le_rfl hm
  have hf1 : (((3 * 1 - 1).factorial : ℕ) : ℤ) = 2 := rfl
  rw [show 3 * (1 + m) - 4 = 3 * m - 1 by omega, hf1] at hid
  apply mul_right_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (3 * m - 1)))
  push_cast at hid; linear_combination hid

/-- Quadratic lower bound $2 m^2 \le K(1, m) + K(m, 1)$ for every $m \ge 1$. -/
theorem two_mul_sq_le_kontsevichWeight_one_add_symm {m : ℕ} (hm : 1 ≤ m) :
    2 * (m : ℤ) ^ 2 ≤ kontsevichWeight 1 m + kontsevichWeight m 1 := by
  have hid := two_mul_kontsevichWeight_one_add_symm hm
  have : (1 : ℤ) ≤ m := Nat.one_le_cast.mpr hm
  have : 0 ≤ (m : ℤ) * (m - 1) * (m + 2) := by positivity
  linarith [show (m : ℤ) * ((m : ℤ) ^ 2 + 5 * m - 2) - 4 * m ^ 2 = m * (m - 1) * (m + 2) by ring]

/-- Uniform strict positivity $2 \le K(d_1, d_2) + K(d_2, d_1)$ for all $d_1, d_2 \ge 1$. -/
theorem two_le_kontsevichWeight_add_symm {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) :
    2 ≤ kontsevichWeight d₁ d₂ + kontsevichWeight d₂ d₁ := by
  rcases eq_or_lt_of_le hd₁ with rfl | hd₁'
  · have := two_mul_sq_le_kontsevichWeight_one_add_symm hd₂
    have : (1 : ℤ) ≤ d₂ := Nat.one_le_cast.mpr hd₂; nlinarith
  · rcases eq_or_lt_of_le hd₂ with rfl | hd₂'
    · rw [add_comm]; have := two_mul_sq_le_kontsevichWeight_one_add_symm hd₁
      have : (1 : ℤ) ≤ d₁ := Nat.one_le_cast.mpr hd₁; nlinarith
    · have hid := kontsevichWeight_add_symm_mul_factorial hd₁ hd₂
      have hch : (1 : ℤ) ≤ (Nat.choose (3 * (d₁ + d₂) - 4) (3 * d₁ - 2) : ℤ) := by
        exact_mod_cast Nat.choose_pos (by omega : 3 * d₁ - 2 ≤ 3 * (d₁ + d₂) - 4)
      have hfp : 0 < ((3 * d₁ - 1).factorial : ℤ) * ((3 * d₂ - 1).factorial : ℤ) := by positivity
      have hfl := le_mul_of_one_le_left (le_of_lt hfp) hch
      rw [← mul_assoc, choose_mul_fac_first hd₁ hd₂] at hfl
      have : (2 : ℤ) ≤ d₁ := by omega
      have : (2 : ℤ) ≤ d₂ := by omega
      have hc : (18 : ℤ) ≤
          3 * (d₁ : ℤ) * d₂ * (d₁ + d₂) - 2 * ((d₁ : ℤ) ^ 2 - d₁ * d₂ + d₂ ^ 2) := by
        rw [show 3 * (d₁ : ℤ) * d₂ * (d₁ + d₂) - 2 * ((d₁ : ℤ) ^ 2 - d₁ * d₂ + d₂ ^ 2) =
          (3 * (d₁ : ℤ) - 2) * d₂ ^ 2 + (3 * (d₂ : ℤ) - 2) * d₁ ^ 2 + 2 * d₁ * d₂ by ring]
        nlinarith
      have hP := le_trans (by nlinarith : 2 * (3 * (d₁ : ℤ) - 1) * (3 * (d₂ : ℤ) - 1) ≤
        (d₁ : ℤ) * d₂ * 18) (mul_le_mul_of_nonneg_left hc (by positivity))
      exact le_of_mul_le_mul_right (le_trans
        (by linarith : _ ≤ ((3 * (d₁ + d₂) - 4).factorial : ℤ) *
          (2 * (3 * (d₁ : ℤ) - 1) * (3 * (d₂ : ℤ) - 1)))
        (le_of_le_of_eq (mul_le_mul_of_nonneg_left hP (by positivity))
          (by linear_combination -hid))) hfp

/-- Symmetrized Kontsevich recurrence: for $d \ge 2$,
$2 N_d = \sum_{d_1 = 1}^{d - 1} N_{d_1} N_{d - d_1} (K(d_1, d - d_1) + K(d - d_1, d_1))$. -/
theorem two_mul_kontsevichCurveCount_eq_sum {d : ℕ} (hd : 2 ≤ d) :
    2 * kontsevichCurveCount d = ∑ d₁ ∈ Finset.Ico 1 d,
      kontsevichCurveCount d₁ * kontsevichCurveCount (d - d₁) *
        (kontsevichWeight d₁ (d - d₁) + kontsevichWeight (d - d₁) d₁) := by
  have hrev : (∑ d₁ ∈ Finset.Ico 1 d,
      kontsevichCurveCount d₁ * kontsevichCurveCount (d - d₁) * kontsevichWeight d₁ (d - d₁)) =
      ∑ d₁ ∈ Finset.Ico 1 d,
        kontsevichCurveCount d₁ * kontsevichCurveCount (d - d₁) * kontsevichWeight (d - d₁) d₁ := by
    refine Finset.sum_nbij' (d - ·) (d - ·)
      (fun _ hd₁ ↦ by rw [Finset.mem_Ico] at hd₁ ⊢; omega)
      (fun _ hd₁ ↦ by rw [Finset.mem_Ico] at hd₁ ⊢; omega)
      (fun _ hd₁ ↦ by rw [Finset.mem_Ico] at hd₁; omega)
      (fun _ hd₁ ↦ by rw [Finset.mem_Ico] at hd₁; omega) fun d₁ hd₁ ↦ ?_
    rw [Finset.mem_Ico] at hd₁; rw [show d - (d - d₁) = d₁ by omega]; ring
  rw [two_mul, kontsevichCurveCount_eq_sum hd]
  conv_lhs => rhs; rw [hrev]
  rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Universal positivity of Kontsevich's rational plane curve numbers: $N_d \ge 1$ for $d \ge 1$. -/
theorem one_le_kontsevichCurveCount {d : ℕ} (hd : 1 ≤ d) : 1 ≤ kontsevichCurveCount d := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    rcases eq_or_lt_of_le hd with rfl | hd2
    · simp
    · have h2d := two_mul_kontsevichCurveCount_eq_sum hd2
      have hnn : ∀ d₁ ∈ Finset.Ico 1 d, 0 ≤ kontsevichCurveCount d₁ *
          kontsevichCurveCount (d - d₁) *
          (kontsevichWeight d₁ (d - d₁) + kontsevichWeight (d - d₁) d₁) := fun d₁ hd₁ ↦ by
        rw [Finset.mem_Ico] at hd₁
        exact mul_nonneg (mul_nonneg (le_trans zero_le_one (ih d₁ hd₁.2 hd₁.1))
          (le_trans zero_le_one (ih (d - d₁) (by omega) (by omega))))
          (le_trans (by decide : (0 : ℤ) ≤ 2) (two_le_kontsevichWeight_add_symm hd₁.1 (by omega)))
      have ht1 : 2 ≤ kontsevichCurveCount 1 * kontsevichCurveCount (d - 1) *
          (kontsevichWeight 1 (d - 1) + kontsevichWeight (d - 1) 1) := by
        have := ih (d - 1) (by omega) (by omega)
        have := two_le_kontsevichWeight_add_symm le_rfl (by omega : 1 ≤ d - 1)
        rw [kontsevichCurveCount_one, one_mul]; nlinarith
      linarith [ht1.trans (h2d.symm ▸ Finset.single_le_sum hnn (Finset.mem_Ico.mpr ⟨le_rfl, hd2⟩))]

/-- Strict positivity $0 < N_d$ of Kontsevich's rational plane curve numbers for $d \ge 1$. -/
theorem kontsevichCurveCount_pos {d : ℕ} (hd : 1 ≤ d) : 0 < kontsevichCurveCount d :=
  lt_of_lt_of_le zero_lt_one (one_le_kontsevichCurveCount hd)

/-- Step growth inequality $(d - 1)^2 N_{d - 1} \le N_d$ for every $d \ge 2$. -/
theorem sq_mul_kontsevichCurveCount_sub_one_le {d : ℕ} (hd : 2 ≤ d) :
    ((d - 1 : ℕ) : ℤ) ^ 2 * kontsevichCurveCount (d - 1) ≤ kontsevichCurveCount d := by
  rcases eq_or_lt_of_le hd with rfl | hd3
  · simp
  · have h2d := two_mul_kontsevichCurveCount_eq_sum hd
    have hsub : ({1, d - 1} : Finset ℕ) ⊆ Finset.Ico 1 d := fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_Ico]; rcases hx with rfl | rfl <;> omega
    have hpair := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun d₁ ↦ kontsevichCurveCount d₁ * kontsevichCurveCount (d - d₁) *
        (kontsevichWeight d₁ (d - d₁) + kontsevichWeight (d - d₁) d₁)) hsub fun d₁ hd₁ _ ↦ by
      rw [Finset.mem_Ico] at hd₁
      exact mul_nonneg (mul_nonneg (le_of_lt (kontsevichCurveCount_pos hd₁.1))
        (le_of_lt (kontsevichCurveCount_pos (by omega))))
        (le_trans (by decide : (0 : ℤ) ≤ 2) (two_le_kontsevichWeight_add_symm hd₁.1 (by omega)))
    rw [Finset.sum_pair (by omega : (1 : ℕ) ≠ d - 1), ← h2d, show d - (d - 1) = 1 by omega,
      kontsevichCurveCount_one, one_mul, mul_one,
      add_comm (kontsevichWeight (d - 1) 1) (kontsevichWeight 1 (d - 1))] at hpair
    have := two_mul_sq_le_kontsevichWeight_one_add_symm (m := d - 1) (by omega)
    have := kontsevichCurveCount_pos (d := d - 1) (by omega); nlinarith

/-- Strict monotonicity $N_d < N_{d + 1}$ of Kontsevich's curve counts for all $d \ge 2$. -/
theorem kontsevichCurveCount_lt_succ {d : ℕ} (hd : 2 ≤ d) :
    kontsevichCurveCount d < kontsevichCurveCount (d + 1) := by
  have hstep := sq_mul_kontsevichCurveCount_sub_one_le (d := d + 1) (by omega)
  simp only [Nat.add_sub_cancel] at hstep
  have : (2 : ℤ) ≤ d := by exact_mod_cast hd
  have : (4 : ℤ) ≤ (d : ℤ) ^ 2 := by nlinarith
  have := one_le_kontsevichCurveCount (d := d) (by omega); nlinarith

/-- Kontsevich's curve count sequence is strictly increasing on `Set.Ici 2`. -/
theorem strictMonoOn_kontsevichCurveCount : StrictMonoOn kontsevichCurveCount (Set.Ici 2) := by
  intro a ha b; rw [Set.mem_Ici] at ha; intro _ hab
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hab; clear hab
  induction k with
  | zero => simpa [Nat.add_assoc] using kontsevichCurveCount_lt_succ ha
  | succ k ih =>
    exact lt_trans (ih (by rw [Set.mem_Ici]; omega))
      (by simpa [Nat.add_assoc] using kontsevichCurveCount_lt_succ (d := a + k + 1) (by omega))

/-- Super-exponential factorial-square lower bound $((d - 1)!)^2 \le N_d$ for every $d \ge 1$. -/
theorem factorial_sq_le_kontsevichCurveCount {d : ℕ} (hd : 1 ≤ d) :
    (((d - 1).factorial : ℕ) : ℤ) ^ 2 ≤ kontsevichCurveCount d := by
  induction d with
  | zero => omega
  | succ m ih =>
    simp only [Nat.add_sub_cancel]; rcases m with _ | m
    · simp
    · have hstep := sq_mul_kontsevichCurveCount_sub_one_le (d := m + 2) (by omega)
      rw [show m + 2 - 1 = m + 1 from rfl] at hstep; rw [Nat.factorial_succ, Nat.cast_mul, mul_pow]
      exact le_trans (mul_le_mul_of_nonneg_left (ih (Nat.succ_pos m)) (sq_nonneg _)) hstep

end PositivityAndGrowth

/-! ### 3. $\mathbb{P}^2$ Poincaré metric, prepotential, and equivalence of the 81 WDVV equations -/

section P2Metric

/-- The anti-diagonal $3 \times 3$ Poincaré intersection matrix $\eta_{\mathbb{P}^2}$ on `Fin 3`
with entries $\eta_{i j} = 1$ when $i + j = 2$ and $0$ otherwise. -/
@[expose] def p2PoincareMetric (R : Type*) [CommRing R] : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j ↦ if i.val + j.val = 2 then 1 else 0

/-- Definitional unfolding of `p2PoincareMetric R` as a `Matrix.of` construction on `Fin 3`. -/
theorem p2PoincareMetric_def (R : Type*) [CommRing R] :
    p2PoincareMetric R = Matrix.of fun i j ↦ if i.val + j.val = 2 then 1 else 0 := rfl

/-- Entry `(i, j)` of `p2PoincareMetric R` is `1` when `i.val + j.val = 2` and `0` otherwise. -/
@[simp] theorem p2PoincareMetric_apply (R : Type*) [CommRing R] (i j : Fin 3) :
    p2PoincareMetric R i j = if i.val + j.val = 2 then 1 else 0 := rfl

/-- The transpose of `p2PoincareMetric R` equals itself. -/
@[simp] theorem transpose_p2PoincareMetric (R : Type*) [CommRing R] :
    Matrix.transpose (p2PoincareMetric R) = p2PoincareMetric R := by
  ext i j; simp [Matrix.transpose_apply, add_comm]

/-- The $\mathbb{P}^2$ Poincaré pairing matrix is symmetric. -/
theorem isSymm_p2PoincareMetric (R : Type*) [CommRing R] : (p2PoincareMetric R).IsSymm :=
  transpose_p2PoincareMetric R

/-- The anti-diagonal matrix `p2PoincareMetric R` is involutive: $\eta_{\mathbb{P}^2}^2 = 1$. -/
@[simp] theorem p2PoincareMetric_mul_self (R : Type*) [CommRing R] :
    p2PoincareMetric R * p2PoincareMetric R = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- The determinant of `p2PoincareMetric R` equals `-1`. -/
@[simp] theorem det_p2PoincareMetric (R : Type*) [CommRing R] :
    (p2PoincareMetric R).det = -1 := by simp [Matrix.det_fin_three]

/-- The determinant of $\eta_{\mathbb{P}^2}$ is $-1$, hence a unit in every commutative ring. -/
theorem isUnit_det_p2PoincareMetric (R : Type*) [CommRing R] :
    IsUnit (p2PoincareMetric R).det := by rw [det_p2PoincareMetric]; exact isUnit_one.neg

/-- The nonsingular inverse of `p2PoincareMetric R` equals itself. -/
@[simp] theorem inv_p2PoincareMetric (R : Type*) [CommRing R] :
    (p2PoincareMetric R)⁻¹ = p2PoincareMetric R := by
  rw [← Matrix.mul_one (p2PoincareMetric R)⁻¹, ← p2PoincareMetric_mul_self R, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (isUnit_det_p2PoincareMetric R), Matrix.one_mul]

/-- The anti-diagonal matrix $\eta_{\mathbb{P}^2}$ is a Poincaré metric matrix on `Fin 3`. -/
theorem isPoincareMetric_p2PoincareMetric (R : Type*) [CommRing R] :
    IsPoincareMetric (p2PoincareMetric R) :=
  isPoincareMetric_iff.mpr ⟨isSymm_p2PoincareMetric R, isUnit_det_p2PoincareMetric R⟩

private lemma not_mem_range_mapDomain_succ {n : Fin 3 →₀ ℕ} (hn : n 0 ≠ 0) :
    n ∉ Set.range (Finsupp.mapDomain (Fin.succ : Fin 2 → Fin 3)) := by
  rintro ⟨m, rfl⟩; exact hn (Finsupp.mapDomain_of_notMem_range m (a := 0) (by simp))

private lemma pderiv_zero_rename_succ {S : Type*} [CommSemiring S] (F : MvPowerSeries (Fin 2) S) :
    pderiv 0 (rename Fin.succ F) = 0 := by
  ext n; rw [coeff_pderiv, coeff_rename_eq_zero, zero_mul, coeff_zero]
  exact not_mem_range_mapDomain_succ (by simp)

private lemma pderiv_succ_rename_succ {S : Type*} [CommSemiring S] (i : Fin 2)
    (F : MvPowerSeries (Fin 2) S) :
    pderiv i.succ (rename Fin.succ F) = rename Fin.succ (pderiv i F) := by
  have hcr : ∀ (G : MvPowerSeries (Fin 2) S) {m : Fin 3 →₀ ℕ}, m 0 = 0 →
      coeff m (rename Fin.succ G) = coeff (Finsupp.single 0 (m 1) + Finsupp.single 1 (m 2)) G :=
    fun G {m} hm ↦ by
      let e : Fin 2 ↪ Fin 3 := ⟨Fin.succ, Fin.succ_injective 2⟩
      have h2 : m = Finsupp.embDomain e (Finsupp.single 0 (m 1) + Finsupp.single 1 (m 2)) := by
        rw [Finsupp.embDomain_eq_mapDomain]; ext j; change _ = (Finsupp.mapDomain Fin.succ _) j
        rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.mapDomain_single]
        fin_cases j <;> simp [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hm]
      conv_lhs => rw [show rename Fin.succ G = rename e G from rfl, h2]
      exact coeff_embDomain_rename e G _
  ext n; by_cases hn : n 0 = 0
  · rw [coeff_pderiv, hcr F (by simp [hn]), hcr _ hn, coeff_pderiv]
    fin_cases i <;> simp [Fin.zero_eta, Fin.mk_one, add_left_comm, add_comm]
  · rw [coeff_pderiv, coeff_rename_eq_zero, coeff_rename_eq_zero, zero_mul]
    · exact not_mem_range_mapDomain_succ hn
    · exact not_mem_range_mapDomain_succ (by simpa using hn)

private lemma pderiv_X_sq {σ S : Type*} [CommSemiring S] (i j : σ) :
    pderiv i ((X j : MvPowerSeries σ S) ^ 2) = 2 * X j * pderiv i (X j) := by
  rw [sq, Derivation.leibniz, smul_eq_mul, two_mul, add_mul]

private lemma sum_antidiagonal_fin2 {M : Type*} [AddCommMonoid M] (n : Fin 2 →₀ ℕ)
    (f : (Fin 2 →₀ ℕ) → (Fin 2 →₀ ℕ) → M) :
    (∑ p ∈ Finset.antidiagonal n, f p.1 p.2) =
      ∑ k₁ ∈ Finset.range (n 1 + 1), ∑ m₁ ∈ Finset.range (n 0 + 1),
        f (Finsupp.single 0 m₁ + Finsupp.single 1 k₁)
          (Finsupp.single 0 (n 0 - m₁) + Finsupp.single 1 (n 1 - k₁)) := by
  have had : ∀ {p : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ)}, p ∈ Finset.antidiagonal n →
      p.1 0 + p.2 0 = n 0 ∧ p.1 1 + p.2 1 = n 1 := fun {p} hp ↦ by
    rw [Finset.mem_antidiagonal] at hp; exact ⟨congr($hp 0), congr($hp 1)⟩
  rw [← Finset.sum_product']; refine Finset.sum_nbij' (fun p ↦ (p.1 1, p.1 0))
    (fun km ↦ (Finsupp.single 0 km.2 + Finsupp.single 1 km.1,
      Finsupp.single 0 (n 0 - km.2) + Finsupp.single 1 (n 1 - km.1)))
    (fun _ hp ↦ by obtain ⟨_, _⟩ := had hp; simp only [Finset.mem_product, Finset.mem_range]; omega)
    (fun _ h ↦ by
      simp only [Finset.mem_product, Finset.mem_range] at h; rw [Finset.mem_antidiagonal]
      ext j; fin_cases j <;> simp [Fin.zero_eta, Fin.mk_one] <;> omega)
    (fun _ hp ↦ by
      obtain ⟨_, _⟩ := had hp; ext j <;> fin_cases j <;> simp [Fin.zero_eta, Fin.mk_one] <;> omega)
    (fun _ _ ↦ by ext <;> simp) fun _ hp ↦ ?_
  dsimp only; obtain ⟨_, _⟩ := had hp
  congr 1 <;> (ext j; fin_cases j <;> simp [Fin.zero_eta, Fin.mk_one] <;> omega)

end P2Metric

section P2WDVV

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The genus-zero Gromov–Witten prepotential
$\Phi_F(t_0, t_1, t_2) = \frac{1}{2} t_0^2 t_2 + \frac{1}{2} t_0 t_1^2 + F(t_1, t_2)$ on
`MvPowerSeries (Fin 3) R` over a commutative $\mathbb{Q}$-algebra `R`. -/
@[expose] noncomputable def p2Prepotential (F : MvPowerSeries (Fin 2) R) :
    MvPowerSeries (Fin 3) R :=
  C (algebraMap ℚ R (1 / 2)) * X 0 ^ 2 * X 2 + C (algebraMap ℚ R (1 / 2)) * X 0 * X 1 ^ 2 +
    rename Fin.succ F

/-- Definitional unfolding of `p2Prepotential F`. -/
theorem p2Prepotential_def (F : MvPowerSeries (Fin 2) R) :
    p2Prepotential F = C (algebraMap ℚ R (1 / 2)) * X 0 ^ 2 * X 2 +
      C (algebraMap ℚ R (1 / 2)) * X 0 * X 1 ^ 2 + rename Fin.succ F := rfl

/-- The constant term of `p2Prepotential F` equals the constant term of `F`. -/
@[simp] theorem constantCoeff_p2Prepotential (F : MvPowerSeries (Fin 2) R) :
    constantCoeff (p2Prepotential F) = constantCoeff F := by simp [p2Prepotential]

private lemma half_mul_two_C : C (algebraMap ℚ R (1 / 2)) * (2 : MvPowerSeries (Fin 3) R) = 1 := by
  have hq : algebraMap ℚ R (1 / 2) * 2 = 1 := by
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul, show (1 / 2 : ℚ) * 2 = 1 by norm_num, map_one]
  rw [← map_ofNat C 2, ← map_mul, hq, map_one]

/-- Unconditional flat-identity equation at `0 : Fin 3` for $\Phi_F$: for all
$j, k \in \{0, 1, 2\}$, $\partial_0 \partial_j \partial_k \Phi_F = (\eta_{\mathbb{P}^2})_{j k}$. -/
theorem pderiv_zero_pderiv_pderiv_p2Prepotential (F : MvPowerSeries (Fin 2) R) (j k : Fin 3) :
    pderiv 0 (pderiv j (pderiv k (p2Prepotential F))) = C (p2PoincareMetric R j k) := by
  have hp0 : pderiv 0 (p2Prepotential F) = X 0 * X 2 + C (algebraMap ℚ R (1 / 2)) * X 1 ^ 2 := by
    rw [p2Prepotential, map_add, map_add, pderiv_zero_rename_succ, add_zero]
    simp only [Derivation.leibniz, smul_eq_mul, pderiv_X_sq, pderiv_C, pderiv_X_self,
      pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 0), pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 0)]
    linear_combination (X 0 * X 2) * half_mul_two_C (R := R)
  have hp2 : ∀ i : Fin 3, pderiv i (2 : MvPowerSeries (Fin 3) R) = 0 := fun _ ↦
    pderiv_C (r := (2 : R))
  rw [MvPowerSeries.pderiv_comm 0 j, MvPowerSeries.pderiv_comm 0 k, hp0]
  fin_cases k <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, map_add, Derivation.leibniz, smul_eq_mul,
      pderiv_X_sq, hp2, pderiv_C, pderiv_X_self, pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 1),
      pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 2), pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 0),
      pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 2), pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 0),
      pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 1), p2PoincareMetric_apply, Fin.val_zero,
      Fin.val_one, Fin.val_two, Nat.reduceAdd, ↓reduceIte, Nat.reduceEqDiff, map_one, map_zero,
      mul_zero, add_zero, zero_add, mul_one]
  exact half_mul_two_C (R := R)

/-- On positive coordinates `a.succ, b.succ, c.succ : Fin 3`, three differentiations of
`p2Prepotential F` yield the lifted third derivative of `F`. -/
theorem pderiv_succ_pderiv_succ_pderiv_succ_p2Prepotential
    (F : MvPowerSeries (Fin 2) R) (a b c : Fin 2) :
    pderiv a.succ (pderiv b.succ (pderiv c.succ (p2Prepotential F))) =
      rename Fin.succ (pderiv a (pderiv b (pderiv c F))) := by
  have hc1 : pderiv b.succ (pderiv c.succ
      (C (algebraMap ℚ R (1 / 2)) * X (0 : Fin 3) ^ 2 * X 2)) = 0 := by
    fin_cases c <;> fin_cases b <;>
      simp [Fin.mk_one, Fin.succ, Fin.reduceFinMk, Derivation.leibniz]
  have hc2 : pderiv a.succ (pderiv b.succ (pderiv c.succ
      (C (algebraMap ℚ R (1 / 2)) * X (0 : Fin 3) * X 1 ^ 2))) = 0 := by
    fin_cases c <;> fin_cases b <;> fin_cases a <;>
      simp [Fin.mk_one, Fin.succ, Fin.reduceFinMk, Derivation.leibniz,
        show pderiv (1 : Fin 3) 2 = 0 from pderiv_C (r := (2 : R)),
        show pderiv (2 : Fin 3) 2 = 0 from pderiv_C (r := (2 : R))]
  rw [p2Prepotential, map_add, map_add, map_add, map_add, map_add, map_add, hc1, map_zero, hc2,
    zero_add, zero_add, pderiv_succ_rename_succ, pderiv_succ_rename_succ, pderiv_succ_rename_succ]

private noncomputable def p2C3 (F : MvPowerSeries (Fin 2) R) (a b c : Fin 3) :
    MvPowerSeries (Fin 3) R := pderiv a (pderiv b (pderiv c (p2Prepotential F)))

private noncomputable def p2WDVVSum (F : MvPowerSeries (Fin 2) R) (i j k l : Fin 3) :
    MvPowerSeries (Fin 3) R :=
  ∑ p : Fin 3, ∑ q : Fin 3, p2C3 F i j p * C ((p2PoincareMetric R)⁻¹ p q) * p2C3 F q k l

private lemma p2WDVVSum_eq_three (F : MvPowerSeries (Fin 2) R) (i j k l : Fin 3) :
    p2WDVVSum F i j k l =
      p2C3 F i j 0 * p2C3 F 2 k l + p2C3 F i j 1 * p2C3 F 1 k l + p2C3 F i j 2 * p2C3 F 0 k l := by
  rw [p2WDVVSum, inv_p2PoincareMetric]
  simp only [Fin.sum_univ_three, p2PoincareMetric_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
    ↓reduceIte, Nat.reduceEqDiff, map_one, map_zero, mul_one, mul_zero, zero_mul, add_zero,
    zero_add]

private lemma p2WDVVSum_one_succ_two_succ_sub (F : MvPowerSeries (Fin 2) R) (j' l' : Fin 2) :
    p2WDVVSum F 1 j'.succ 2 l'.succ - p2WDVVSum F j'.succ 2 1 l'.succ =
      if j' = 0 ∧ l' = 1 then rename Fin.succ (kontsevichWDVVOp F)
      else if j' = 1 ∧ l' = 0 then -rename Fin.succ (kontsevichWDVVOp F)
      else 0 := by
  have hren : rename Fin.succ (kontsevichWDVVOp F) =
      rename Fin.succ (pderiv 1 (pderiv 1 (pderiv 1 F))) +
        rename Fin.succ (pderiv 0 (pderiv 0 (pderiv 0 F))) *
          rename Fin.succ (pderiv 0 (pderiv 1 (pderiv 1 F))) -
        rename Fin.succ (pderiv 0 (pderiv 0 (pderiv 1 F))) ^ 2 := by simp [kontsevichWDVVOp]
  have hz_l : ∀ b c : Fin 3, p2C3 F 0 b c = C (p2PoincareMetric R b c) :=
    pderiv_zero_pderiv_pderiv_p2Prepotential F
  have hz_r : ∀ a b : Fin 3, p2C3 F a b 0 = C (p2PoincareMetric R a b) := fun a b ↦ by
    rw [p2C3, pderiv_comm b 0, pderiv_comm a 0, pderiv_zero_pderiv_pderiv_p2Prepotential]
  have h01 := MvPowerSeries.pderiv_comm (1 : Fin 2) 0 F
  have h100 : pderiv (1 : Fin 2) (pderiv 0 (pderiv 0 F)) =
      pderiv 0 (pderiv 0 (pderiv 1 F)) := by rw [MvPowerSeries.pderiv_comm 1 0, h01]
  have h101 := MvPowerSeries.pderiv_comm (1 : Fin 2) 0 (pderiv 1 F)
  fin_cases j' <;> fin_cases l' <;>
    (rw [p2WDVVSum_eq_three, p2WDVVSum_eq_three]
     simp only [Fin.zero_eta, Fin.mk_one, show (1 : Fin 3) = (0 : Fin 2).succ from rfl,
       show (2 : Fin 3) = (1 : Fin 2).succ from rfl, hz_l, hz_r, p2PoincareMetric_apply,
       Fin.val_succ, Fin.val_zero, Fin.val_one, Nat.reduceAdd, ↓reduceIte, Nat.reduceEqDiff,
       Fin.zero_eq_one_iff, Fin.one_eq_zero_iff, and_self, and_false, false_and, map_one, map_zero]
     simp only [p2C3, pderiv_succ_pderiv_succ_pderiv_succ_p2Prepotential, h01, h100, h101, hren]
     ring)

/-- Equivalence between the $3^4 = 81$ WDVV equations for $\Phi_F$ on `Fin 3` with respect to
$\eta_{\mathbb{P}^2}$ and Kontsevich's third-order PDE $\mathcal{W}(F) = 0$. -/
theorem p2Prepotential_wdvv_iff (F : MvPowerSeries (Fin 2) R) :
    (∀ i j k l : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3,
        pderiv i (pderiv j (pderiv p (p2Prepotential F))) * C ((p2PoincareMetric R)⁻¹ p q) *
          pderiv q (pderiv k (pderiv l (p2Prepotential F))) =
      ∑ p : Fin 3, ∑ q : Fin 3,
        pderiv j (pderiv k (pderiv p (p2Prepotential F))) * C ((p2PoincareMetric R)⁻¹ p q) *
          pderiv q (pderiv i (pderiv l (p2Prepotential F)))) ↔
      kontsevichWDVVOp F = 0 := by
  change (∀ i j k l : Fin 3, p2WDVVSum F i j k l = p2WDVVSum F j k i l) ↔ kontsevichWDVVOp F = 0
  have c12 : ∀ a b c : Fin 3, p2C3 F a b c = p2C3 F b a c := fun a b _ ↦ pderiv_comm a b _
  have c23 : ∀ a b c : Fin 3, p2C3 F a b c = p2C3 F a c b := fun _ b c ↦
    congrArg _ (MvPowerSeries.pderiv_comm b c _)
  have hsw : ∀ a b c d : Fin 3, p2WDVVSum F a b c d = p2WDVVSum F b a c d := fun a b _ _ ↦ by
    simp only [p2WDVVSum_eq_three, c12 a b]
  have hz_m : ∀ a c : Fin 3, p2C3 F a 0 c = C (p2PoincareMetric R a c) := fun a c ↦ by
    rw [c12, p2C3, pderiv_zero_pderiv_pderiv_p2Prepotential]
  have hz1 : ∀ b c d : Fin 3, p2WDVVSum F 0 b c d = p2C3 F b c d := fun b _ _ ↦ by
    rw [p2WDVVSum_eq_three]; fin_cases b <;>
      simp [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, p2C3,
        pderiv_zero_pderiv_pderiv_p2Prepotential]
  have hz3 : ∀ a b d : Fin 3, p2WDVVSum F a b 0 d = p2C3 F a b d := fun a b d ↦ by
    rw [p2WDVVSum_eq_three]; fin_cases d <;>
      simp [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hz_m, c23 a b, c12 a]
  refine ⟨fun h ↦ ?_, fun hW i j k l ↦ ?_⟩
  · have hdiff := p2WDVVSum_one_succ_two_succ_sub F 0 1
    simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, and_self, ↓reduceIte,
      sub_eq_zero.mpr (h 1 1 2 2)] at hdiff
    exact rename_injective (R := R) ⟨Fin.succ, Fin.succ_injective 2⟩ (by simpa using hdiff.symm)
  · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
    · rw [hz1, hz3]
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · rw [hsw, hz1, hz1, c12]
    rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k', rfl⟩
    · rw [hz3, hsw j'.succ 0, hz1, c12]
    rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨l', rfl⟩
    · have hz4 : ∀ a b c : Fin 3, p2WDVVSum F a b c 0 = p2C3 F a b c := fun a b c ↦ by
        rw [show p2WDVVSum F a b c 0 = p2WDVVSum F a b 0 c by
          simp only [p2WDVVSum_eq_three, c23 _ c 0], hz3]
      rw [hz4, hz4, c12 i'.succ, c23 j'.succ]
    have hdiff := p2WDVVSum_one_succ_two_succ_sub F j' l'
    rw [hW, map_zero, neg_zero, ite_self, ite_self] at hdiff
    fin_cases i' <;> fin_cases k'
    · exact hsw _ _ _ _
    · exact sub_eq_zero.mp hdiff
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
      rw [hsw 2 j'.succ, hsw j'.succ 1]; exact (sub_eq_zero.mp hdiff).symm
    · exact hsw _ _ _ _

end P2WDVV

/-! ### 4. Divisor-axiom quantum generating series and Kontsevich's recurrence -/

section QuantumSeries

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The divisor-axiom quantum generating series
$F_a(t_1, t_2) = \sum_{d = 1}^\infty a_d \exp(d t_1) \frac{t_2^{3d - 1}}{(3d - 1)!}$
in `MvPowerSeries (Fin 2) R` over a commutative $\mathbb{Q}$-algebra `R`. -/
@[expose] noncomputable def p2QuantumSeries (a : ℕ → R) : MvPowerSeries (Fin 2) R := fun n ↦
  if n 1 % 3 = 2 then a (n 1 / 3 + 1) * ((n 1 / 3 + 1 : ℕ) : R) ^ (n 0) *
    algebraMap ℚ R (((n 0).factorial * (n 1).factorial : ℚ)⁻¹) else 0

/-- Definitional unfolding of `p2QuantumSeries a` as a formal power series on `Fin 2`. -/
theorem p2QuantumSeries_def (a : ℕ → R) :
    p2QuantumSeries a = fun n ↦ if n 1 % 3 = 2 then
      a (n 1 / 3 + 1) * ((n 1 / 3 + 1 : ℕ) : R) ^ (n 0) *
        algebraMap ℚ R (((n 0).factorial * (n 1).factorial : ℚ)⁻¹) else 0 := rfl

/-- Coefficient evaluation of `p2QuantumSeries a` at a multi-index `n : Fin 2 →₀ ℕ`. -/
@[simp] theorem coeff_p2QuantumSeries (a : ℕ → R) (n : Fin 2 →₀ ℕ) :
    coeff n (p2QuantumSeries a) = if n 1 % 3 = 2 then
      a (n 1 / 3 + 1) * ((n 1 / 3 + 1 : ℕ) : R) ^ (n 0) *
        algebraMap ℚ R (((n 0).factorial * (n 1).factorial : ℚ)⁻¹) else 0 := rfl

/-- Multi-indices `n` with `n 1 % 3 ≠ 2` have vanishing coefficient in `p2QuantumSeries a`. -/
theorem coeff_p2QuantumSeries_of_mod_ne (a : ℕ → R) {n : Fin 2 →₀ ℕ} (hn : n 1 % 3 ≠ 2) :
    coeff n (p2QuantumSeries a) = 0 := by rw [coeff_p2QuantumSeries, ite_eq_right hn]

/-- Coefficient of $t_1^m t_2^{3d - 1}$ in `p2QuantumSeries a` for $d \ge 1$. -/
theorem coeff_p2QuantumSeries_three_mul_sub_one (a : ℕ → R) (m : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    coeff (Finsupp.single 0 m + Finsupp.single 1 (3 * d - 1)) (p2QuantumSeries a) =
      a d * (d : R) ^ m * algebraMap ℚ R ((m.factorial * (3 * d - 1).factorial : ℚ)⁻¹) := by
  rw [coeff_p2QuantumSeries]
  let idx : Fin 2 →₀ ℕ := Finsupp.single 0 m + Finsupp.single 1 (3 * d - 1)
  have hn0 : idx 0 = m := by simp [idx]
  have hn1 : idx 1 = 3 * d - 1 := by simp [idx]
  change (if idx 1 % 3 = 2 then _ else 0) = _
  rw [hn0, hn1, ite_eq_left (by omega : (3 * d - 1) % 3 = 2), show (3 * d - 1) / 3 + 1 = d by omega]

/-- The quantum generating series of the identically zero sequence is `0`. -/
@[simp] theorem p2QuantumSeries_zero : p2QuantumSeries (fun _ ↦ (0 : R)) = 0 := by
  ext n; simp [coeff_p2QuantumSeries]

/-- The constant term of `p2QuantumSeries a` is `0` for every sequence `a : ℕ → R`. -/
@[simp] theorem constantCoeff_p2QuantumSeries (a : ℕ → R) :
    constantCoeff (p2QuantumSeries a) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_p2QuantumSeries]; simp

private noncomputable def modSeries (r s : ℕ) (b : ℕ → R) : MvPowerSeries (Fin 2) R := fun n ↦
  if n 1 % 3 = r then b (n 1 / 3 + s) * ((n 1 / 3 + s : ℕ) : R) ^ (n 0) *
    algebraMap ℚ R (((n 0).factorial * (n 1).factorial : ℚ)⁻¹) else 0

private lemma coeff_pair_modSeries (r s : ℕ) (b : ℕ → R) (m k : ℕ) :
    coeff (Finsupp.single (0 : Fin 2) m + Finsupp.single 1 k) (modSeries r s b) =
      if k % 3 = r then b (k / 3 + s) * ((k / 3 + s : ℕ) : R) ^ m *
        algebraMap ℚ R ((m.factorial * k.factorial : ℚ)⁻¹) else 0 := by
  let idx : Fin 2 →₀ ℕ := Finsupp.single 0 m + Finsupp.single 1 k
  have h0 : idx 0 = m := by simp [idx]
  have h1 : idx 1 = k := by simp [idx]
  change (if idx 1 % 3 = r then b (idx 1 / 3 + s) * ((idx 1 / 3 + s : ℕ) : R) ^ (idx 0) *
    algebraMap ℚ R (((idx 0).factorial * (idx 1).factorial : ℚ)⁻¹) else 0) = _
  rw [h0, h1]

private lemma inv_succ_fac_left (m k : ℕ) :
    algebraMap ℚ R (((m + 1).factorial * k.factorial : ℚ)⁻¹) * ((m : R) + 1) =
      algebraMap ℚ R ((m.factorial * k.factorial : ℚ)⁻¹) := by
  have : ((m : ℚ) + 1) ≠ 0 := by positivity
  rw [← map_one (algebraMap ℚ R), ← map_natCast (algebraMap ℚ R) m, ← map_add, ← map_mul,
    show (((m + 1).factorial * k.factorial : ℚ)⁻¹) * ((m : ℚ) + 1) =
      (m.factorial * k.factorial : ℚ)⁻¹ by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]; field_simp]

private lemma pderiv_zero_modSeries (r s : ℕ) (b : ℕ → R) :
    pderiv 0 (modSeries r s b) = modSeries r s (fun d ↦ b d * (d : R)) := by
  ext n; rw [coeff_pderiv, coeff_apply, coeff_apply]
  simp only [modSeries, Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero]
  split_ifs with h
  · rw [pow_succ, mul_assoc, mul_assoc, inv_succ_fac_left]; ring
  · simp

private lemma pderiv_one_modSeries_step {r r' s s' : ℕ} (b : ℕ → R)
    (hmod : ∀ k, (k + 1) % 3 = r ↔ k % 3 = r')
    (hdiv : ∀ k, k % 3 = r' → (k + 1) / 3 + s = k / 3 + s') :
    pderiv 1 (modSeries r s b) = modSeries r' s' b := by
  ext n; rw [coeff_pderiv, coeff_apply, coeff_apply]
  simp only [modSeries, Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero]
  have hfac : algebraMap ℚ R (((n 0).factorial * (n 1 + 1).factorial : ℚ)⁻¹) * ((n 1 : R) + 1) =
      algebraMap ℚ R (((n 0).factorial * (n 1).factorial : ℚ)⁻¹) := by
    rw [mul_comm ((n 0).factorial : ℚ), inv_succ_fac_left, mul_comm ((n 1).factorial : ℚ)]
  by_cases h : n 1 % 3 = r'
  · rw [ite_eq_left ((hmod (n 1)).mpr h), ite_eq_left h, hdiv (n 1) h, mul_assoc, hfac]
  · rw [ite_eq_right (mt (hmod (n 1)).mp h), ite_eq_right h, zero_mul]

private lemma pderiv_one_p2QuantumSeries_eq (a : ℕ → R) :
    pderiv 1 (p2QuantumSeries a) = modSeries 1 1 a :=
  pderiv_one_modSeries_step a (fun _ ↦ by omega) (fun _ _ ↦ by omega)

private lemma pderiv_one_two_p2QuantumSeries_eq (a : ℕ → R) :
    pderiv 1 (pderiv 1 (p2QuantumSeries a)) = modSeries 0 1 a :=
  (pderiv_one_p2QuantumSeries_eq a).symm ▸
    pderiv_one_modSeries_step a (fun _ ↦ by omega) (fun _ _ ↦ by omega)

private lemma pderiv_one_three_p2QuantumSeries_eq (a : ℕ → R) :
    pderiv 1 (pderiv 1 (pderiv 1 (p2QuantumSeries a))) = modSeries 2 2 a :=
  (pderiv_one_two_p2QuantumSeries_eq a).symm ▸
    pderiv_one_modSeries_step a (fun _ ↦ by omega) (fun _ _ ↦ by omega)

private lemma pderiv_zero_two_pderiv_one_p2QuantumSeries_eq (a : ℕ → R) :
    pderiv 0 (pderiv 0 (pderiv 1 (p2QuantumSeries a))) =
      modSeries 1 1 (fun d ↦ a d * (d : R) ^ 2) := by
  rw [pderiv_one_p2QuantumSeries_eq, pderiv_zero_modSeries, pderiv_zero_modSeries]
  congr 1; ext d; ring

/-- Differentiating `p2QuantumSeries a` along `0 : Fin 2` ($t_1$) multiplies $a_d$ by $d$. -/
@[simp] theorem pderiv_zero_p2QuantumSeries (a : ℕ → R) :
    pderiv 0 (p2QuantumSeries a) = p2QuantumSeries (fun d ↦ a d * (d : R)) :=
  pderiv_zero_modSeries 2 1 a

/-- Multi-index coefficients of $\partial_1^3 F_a$. -/
theorem coeff_pderiv_zero_three_p2QuantumSeries (a : ℕ → R) (n : Fin 2 →₀ ℕ) :
    coeff n (pderiv 0 (pderiv 0 (pderiv 0 (p2QuantumSeries a)))) =
      if n 1 % 3 = 2 then a (n 1 / 3 + 1) * ((n 1 / 3 + 1 : ℕ) : R) ^ 3 *
        ((n 1 / 3 + 1 : ℕ) : R) ^ (n 0) * algebraMap ℚ R (((n 0).factorial * (n 1).factorial : ℚ)⁻¹)
      else 0 := by
  simp only [pderiv_zero_p2QuantumSeries, coeff_p2QuantumSeries]; split_ifs <;> ring

/-- Multi-index coefficients of $\partial_1^2 \partial_2 F_a$. -/
theorem coeff_pderiv_zero_two_pderiv_one_p2QuantumSeries (a : ℕ → R) (n : Fin 2 →₀ ℕ) :
    coeff n (pderiv 0 (pderiv 0 (pderiv 1 (p2QuantumSeries a)))) =
      if n 1 % 3 = 1 then a (n 1 / 3 + 1) * ((n 1 / 3 + 1 : ℕ) : R) ^ 2 *
        ((n 1 / 3 + 1 : ℕ) : R) ^ (n 0) * algebraMap ℚ R (((n 0).factorial * (n 1).factorial : ℚ)⁻¹)
      else 0 := by rw [pderiv_zero_two_pderiv_one_p2QuantumSeries_eq]; rfl

/-- Multi-index coefficients of $\partial_1 \partial_2^2 F_a$. -/
theorem coeff_pderiv_zero_pderiv_one_two_p2QuantumSeries (a : ℕ → R) (n : Fin 2 →₀ ℕ) :
    coeff n (pderiv 0 (pderiv 1 (pderiv 1 (p2QuantumSeries a)))) =
      if n 1 % 3 = 0 then a (n 1 / 3 + 1) * ((n 1 / 3 + 1 : ℕ) : R) *
        ((n 1 / 3 + 1 : ℕ) : R) ^ (n 0) * algebraMap ℚ R (((n 0).factorial * (n 1).factorial : ℚ)⁻¹)
      else 0 := by rw [pderiv_one_two_p2QuantumSeries_eq, pderiv_zero_modSeries]; rfl

/-- Multi-index coefficients of $\partial_2^3 F_a$ (degree $d = n_2 / 3 + 2 \ge 2$). -/
theorem coeff_pderiv_one_three_p2QuantumSeries (a : ℕ → R) (n : Fin 2 →₀ ℕ) :
    coeff n (pderiv 1 (pderiv 1 (pderiv 1 (p2QuantumSeries a)))) =
      if n 1 % 3 = 2 then a (n 1 / 3 + 2) * ((n 1 / 3 + 2 : ℕ) : R) ^ (n 0) *
        algebraMap ℚ R (((n 0).factorial * (n 1).factorial : ℚ)⁻¹) else 0 := by
  rw [pderiv_one_three_p2QuantumSeries_eq]; rfl

private lemma inv_fac_mul_inv_fac_eq_choose {m m₁ k k₁ : ℕ} (hm : m₁ ≤ m) (hk : k₁ ≤ k) :
    algebraMap ℚ R ((m₁.factorial * k₁.factorial : ℚ)⁻¹) *
        algebraMap ℚ R (((m - m₁).factorial * (k - k₁).factorial : ℚ)⁻¹) =
      (m.choose m₁ : R) * (k.choose k₁ : R) *
        algebraMap ℚ R ((m.factorial * k.factorial : ℚ)⁻¹) := by
  have hcm : (m.choose m₁ : ℚ) * m₁.factorial * (m - m₁).factorial = m.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hm
  have hck : (k.choose k₁ : ℚ) * k₁.factorial * (k - k₁).factorial = k.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have fnz (x : ℕ) : (x.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero x)
  have := fnz m₁; have := fnz (m - m₁); have := fnz k₁; have := fnz (k - k₁); have := fnz m
  have := fnz k
  rw [← map_mul, show ((m₁.factorial * k₁.factorial : ℚ)⁻¹) *
      (((m - m₁).factorial * (k - k₁).factorial : ℚ)⁻¹) =
      (m.choose m₁ : ℚ) * (k.choose k₁ : ℚ) * ((m.factorial * k.factorial : ℚ)⁻¹) by
    field_simp; nlinarith [hcm, hck], map_mul, map_mul, map_natCast, map_natCast]

private lemma modSeries_mul_modSeries {r₁ r₂ : ℕ} (hr₁_lo : 1 ≤ r₁) (hr₁_hi : r₁ ≤ 2)
    (hr_sum : r₁ + r₂ = 2) (b₁ b₂ : ℕ → R) :
    modSeries r₁ 1 b₁ * modSeries r₂ 1 b₂ = modSeries 2 2 fun d ↦
      ∑ d₁ ∈ Finset.Ico 1 d,
        b₁ d₁ * b₂ (d - d₁) * (Nat.choose (3 * d - 4) (3 * d₁ - (3 - r₁)) : R) := by
  classical
  ext n; rw [coeff_mul, sum_antidiagonal_fin2 n (fun u v ↦
    coeff u (modSeries r₁ 1 b₁) * coeff v (modSeries r₂ 1 b₂)), coeff_apply]
  by_cases hk_mod : n 1 % 3 = 2
  · set d := n 1 / 3 + 2
    rw [← Finset.sum_filter_of_ne (p := fun k₁ ↦ k₁ % 3 = r₁) fun _ _ hne ↦ by
      by_contra hk₁_ne; exact hne (Finset.sum_eq_zero fun _ _ ↦ by
        rw [coeff_pair_modSeries, ite_eq_right hk₁_ne, zero_mul])]
    simp only [modSeries, hk_mod, ↓reduceIte]; rw [mul_assoc, Finset.sum_mul]
    refine Finset.sum_nbij' (· / 3 + 1) (3 * · - (3 - r₁))
      (fun _ hk₁ ↦ by
        simp only [Finset.mem_filter, Finset.mem_range] at hk₁; rw [Finset.mem_Ico]; omega)
      (fun _ hd₁ ↦ by
        rw [Finset.mem_Ico] at hd₁; simp only [Finset.mem_filter, Finset.mem_range]; omega)
      (fun _ hk₁ ↦ by simp only [Finset.mem_filter, Finset.mem_range] at hk₁; omega)
      (fun _ hd₁ ↦ by rw [Finset.mem_Ico] at hd₁; omega) fun k₁ hk₁ ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_range] at hk₁; set d₁ := k₁ / 3 + 1
    have hsum_m : (∑ m₁ ∈ Finset.range (n 0 + 1),
        coeff (Finsupp.single 0 m₁ + Finsupp.single 1 k₁) (modSeries r₁ 1 b₁) *
          coeff (Finsupp.single 0 (n 0 - m₁) + Finsupp.single 1 (n 1 - k₁)) (modSeries r₂ 1 b₂)) =
        (b₁ d₁ * b₂ (d - d₁) * ((n 1).choose k₁ : R) *
            algebraMap ℚ R (((n 0).factorial * (n 1).factorial : ℚ)⁻¹)) *
          ∑ m₁ ∈ Finset.range (n 0 + 1),
            (d₁ : R) ^ m₁ * ((d - d₁ : ℕ) : R) ^ (n 0 - m₁) * ((n 0).choose m₁ : R) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m₁ hm₁ ↦ ?_
      rw [coeff_pair_modSeries, coeff_pair_modSeries, ite_eq_left hk₁.2,
        ite_eq_left (by omega : (n 1 - k₁) % 3 = r₂), show (n 1 - k₁) / 3 + 1 = d - d₁ by omega]
      linear_combination b₁ d₁ * b₂ (d - d₁) * (d₁ : R) ^ m₁ * ((d - d₁ : ℕ) : R) ^ (n 0 - m₁) *
        inv_fac_mul_inv_fac_eq_choose (R := R) (Nat.le_of_lt_succ (Finset.mem_range.mp hm₁))
          (by omega : k₁ ≤ n 1)
    rw [hsum_m, ← add_pow, ← Nat.cast_add, show d₁ + (d - d₁) = d by omega,
      show 3 * d₁ - (3 - r₁) = k₁ by omega, show 3 * d - 4 = n 1 by omega]; ring
  · simp only [modSeries, hk_mod, ↓reduceIte]
    refine Finset.sum_eq_zero fun k₁ hk₁ ↦ Finset.sum_eq_zero fun _ _ ↦ ?_
    have := Nat.le_of_lt_succ (Finset.mem_range.mp hk₁)
    rw [coeff_pair_modSeries, coeff_pair_modSeries]
    by_cases h1 : k₁ % 3 = r₁
    · rw [ite_eq_right (by omega : (n 1 - k₁) % 3 ≠ r₂), mul_zero]
    · rw [ite_eq_right h1, zero_mul]

/-- Coefficient expansion of $\mathcal{W}(F_a)$: zero for `n 1 % 3 ≠ 2`, and
$(a_d - \sum_{d_1 = 1}^{d - 1} a_{d_1} a_{d - d_1} K(d_1, d - d_1)) d^{n_0} / (n_0!\, n_1!)$ at
`d = n 1 / 3 + 2`. -/
theorem coeff_kontsevichWDVVOp_p2QuantumSeries (a : ℕ → R) (n : Fin 2 →₀ ℕ) :
    coeff n (kontsevichWDVVOp (p2QuantumSeries a)) =
      if n 1 % 3 = 2 then
        (a (n 1 / 3 + 2) - ∑ d₁ ∈ Finset.Ico 1 (n 1 / 3 + 2),
            a d₁ * a (n 1 / 3 + 2 - d₁) * (kontsevichWeight d₁ (n 1 / 3 + 2 - d₁) : R)) *
          ((n 1 / 3 + 2 : ℕ) : R) ^ (n 0) *
          algebraMap ℚ R (((n 0).factorial * (n 1).factorial : ℚ)⁻¹)
      else 0 := by
  have hd000 : pderiv 0 (pderiv 0 (pderiv 0 (p2QuantumSeries a))) =
      modSeries 2 1 (fun d ↦ a d * (d : R) ^ 3) := by
    ext m; rw [coeff_pderiv_zero_three_p2QuantumSeries]; rfl
  rw [kontsevichWDVVOp, sq, pderiv_one_three_p2QuantumSeries_eq, hd000,
    pderiv_one_two_p2QuantumSeries_eq, pderiv_zero_modSeries,
    pderiv_zero_two_pderiv_one_p2QuantumSeries_eq, modSeries_mul_modSeries (by decide) le_rfl rfl,
    modSeries_mul_modSeries le_rfl (by decide) rfl]
  simp only [map_sub, map_add, coeff_apply, modSeries]
  split_ifs with hmod
  · set d := n 1 / 3 + 2
    have hsum_eq : (∑ d₁ ∈ Finset.Ico 1 d, a d₁ * (d₁ : R) ^ 3 * (a (d - d₁) * ((d - d₁ : ℕ) : R)) *
          (Nat.choose (3 * d - 4) (3 * d₁ - (3 - 2)) : R)) -
        (∑ d₁ ∈ Finset.Ico 1 d, a d₁ * (d₁ : R) ^ 2 * (a (d - d₁) * ((d - d₁ : ℕ) : R) ^ 2) *
          (Nat.choose (3 * d - 4) (3 * d₁ - (3 - 1)) : R)) =
        -(∑ d₁ ∈ Finset.Ico 1 d, a d₁ * a (d - d₁) * (kontsevichWeight d₁ (d - d₁) : R)) := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d₁ hd₁ ↦ ?_
      rw [Finset.mem_Ico] at hd₁
      simp only [kontsevichWeight, show d₁ + (d - d₁) = d by omega, Nat.reduceSub, Int.cast_sub,
        Int.cast_mul, Int.cast_pow, Int.cast_natCast]; ring
    linear_combination hsum_eq * ((d : R) ^ n 0 *
      algebraMap ℚ R (((n 0).factorial * (n 1).factorial : ℚ)⁻¹))
  · simp

/-- Equivalence between Kontsevich's PDE $\mathcal{W}(F_a) = 0$ on $F_a$ and Kontsevich's degree
recurrence for $(a_d)_{d \ge 1}$ over any commutative $\mathbb{Q}$-algebra `R`. -/
theorem kontsevichWDVVOp_p2QuantumSeries_eq_zero_iff (a : ℕ → R) :
    kontsevichWDVVOp (p2QuantumSeries a) = 0 ↔ ∀ d : ℕ, 2 ≤ d →
      a d = ∑ d₁ ∈ Finset.Ico 1 d, a d₁ * a (d - d₁) * (kontsevichWeight d₁ (d - d₁) : R) := by
  refine ⟨fun hW d hd ↦ ?_, fun hrec ↦ ?_⟩
  · let idx : Fin 2 →₀ ℕ := Finsupp.single 1 (3 * d - 4)
    have hcoeff := congr(coeff idx $hW)
    rw [coeff_kontsevichWDVVOp_p2QuantumSeries, coeff_zero] at hcoeff
    have hn0 : idx 0 = 0 := by simp [idx]
    have hn1 : idx 1 = 3 * d - 4 := by simp [idx]
    rw [hn0, hn1, ite_eq_left (by omega : (3 * d - 4) % 3 = 2),
      show (3 * d - 4) / 3 + 2 = d by omega, pow_zero, mul_one, Nat.factorial_zero,
      Nat.cast_one, one_mul] at hcoeff
    have hinv : algebraMap ℚ R (((3 * d - 4).factorial : ℚ)⁻¹) *
        algebraMap ℚ R ((3 * d - 4).factorial : ℚ) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), map_one]
    exact sub_eq_zero.mp (by
      linear_combination hcoeff * algebraMap ℚ R ((3 * d - 4).factorial : ℚ) -
        (a d - ∑ d₁ ∈ Finset.Ico 1 d, a d₁ * a (d - d₁) * (kontsevichWeight d₁ (d - d₁) : R)) *
          hinv)
  · ext n; rw [coeff_kontsevichWDVVOp_p2QuantumSeries, coeff_zero]
    split_ifs with hmod
    · rw [hrec (n 1 / 3 + 2) (by omega), sub_self, zero_mul, zero_mul]
    · rfl

/-- Uniqueness of Kontsevich's curve counts: when $a_1 = 1$, $\Phi_{F_a}$ satisfies the $81$ WDVV
equations on `Fin 3` if and only if $a_d = N_d$ (cast to `R`) for every $d \ge 1$. -/
theorem p2Prepotential_p2QuantumSeries_wdvv_iff {a : ℕ → R} (ha₁ : a 1 = 1) :
    (∀ i j k l : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3,
        pderiv i (pderiv j (pderiv p (p2Prepotential (p2QuantumSeries a)))) *
          C ((p2PoincareMetric R)⁻¹ p q) *
          pderiv q (pderiv k (pderiv l (p2Prepotential (p2QuantumSeries a)))) =
      ∑ p : Fin 3, ∑ q : Fin 3,
        pderiv j (pderiv k (pderiv p (p2Prepotential (p2QuantumSeries a)))) *
          C ((p2PoincareMetric R)⁻¹ p q) *
          pderiv q (pderiv i (pderiv l (p2Prepotential (p2QuantumSeries a))))) ↔
      ∀ d : ℕ, 1 ≤ d → a d = (kontsevichCurveCount d : R) := by
  have hcast : ∀ (b : ℕ → R) {d : ℕ} (hd : 2 ≤ d), (∀ k ∈ Finset.Ico 1 d,
      b k = (kontsevichCurveCount k : R)) →
      ∑ d₁ ∈ Finset.Ico 1 d, b d₁ * b (d - d₁) * (kontsevichWeight d₁ (d - d₁) : R) =
        (kontsevichCurveCount d : R) := fun b {d} hd hb ↦ by
    rw [kontsevichCurveCount_eq_sum hd, Int.cast_sum]
    refine Finset.sum_congr rfl fun d₁ hd₁ ↦ ?_
    have hd₂ : d - d₁ ∈ Finset.Ico 1 d := by rw [Finset.mem_Ico] at hd₁ ⊢; omega
    rw [hb d₁ hd₁, hb (d - d₁) hd₂, Int.cast_mul, Int.cast_mul]
  rw [p2Prepotential_wdvv_iff, kontsevichWDVVOp_p2QuantumSeries_eq_zero_iff]
  refine ⟨fun hrec d hd ↦ ?_, fun ha d hd ↦ ?_⟩
  · induction d using Nat.strongRecOn with
    | ind d ih =>
      rcases eq_or_lt_of_le hd with rfl | hd2
      · simp [ha₁]
      · rw [hrec d hd2]
        exact hcast a hd2 fun k hk ↦ ih k (Finset.mem_Ico.mp hk).2 (Finset.mem_Ico.mp hk).1
  · rw [ha d (by omega)]; exact (hcast a hd fun k hk ↦ ha k (Finset.mem_Ico.mp hk).1).symm

variable (R)

/-- Positive witness: the quantum series of Kontsevich's curve counts $N_d$ satisfies
$\mathcal{W}(F_N) = 0$ over every commutative $\mathbb{Q}$-algebra `R`. -/
theorem kontsevichWDVVOp_p2QuantumSeries_kontsevichCurveCount :
    kontsevichWDVVOp (p2QuantumSeries (fun d ↦ (kontsevichCurveCount d : R))) = 0 := by
  rw [kontsevichWDVVOp_p2QuantumSeries_eq_zero_iff]
  intro d hd; rw [kontsevichCurveCount_eq_sum hd, Int.cast_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Int.cast_mul, Int.cast_mul]

/-- Negative witness over `[Nontrivial R]`: $a_d = 1$ fails $\mathcal{W}(F_a) = 0$ at $d = 3$. -/
theorem kontsevichWDVVOp_p2QuantumSeries_const_one_ne_zero_of_nontrivial [Nontrivial R] :
    kontsevichWDVVOp (p2QuantumSeries (fun _ ↦ (1 : R))) ≠ 0 := by
  intro hzero
  have h3 := (kontsevichWDVVOp_p2QuantumSeries_eq_zero_iff (fun _ ↦ (1 : R))).mp hzero 3 (by decide)
  have hk12 : kontsevichWeight 1 2 = 0 := by decide
  have hk21 : kontsevichWeight 2 1 = 12 := by decide
  simp only [Finset.sum_Ico_succ_top, Nat.reduceLeDiff, Finset.Ico_self, Finset.sum_empty, zero_add,
    one_mul, Nat.reduceSub, hk12, hk21, Int.cast_zero, Int.cast_ofNat] at h3
  have h11 : (algebraMap ℚ R) 11 = 0 := by
    rw [show (11 : ℚ) = 12 - 1 by norm_num, map_sub, map_ofNat, map_one, ← h3, sub_self]
  exact one_ne_zero (α := R) (by
    rw [← map_one (algebraMap ℚ R), show (1 : ℚ) = 11 * 11⁻¹ by norm_num, map_mul, h11, zero_mul])

/-- Concrete negative witness over $\mathbb{Q}$: $\mathcal{W}(F_{(1, 1, \dots)}) \neq 0$. -/
theorem kontsevichWDVVOp_p2QuantumSeries_const_one_ne_zero :
    kontsevichWDVVOp (p2QuantumSeries (fun _ ↦ (1 : ℚ))) ≠ 0 :=
  kontsevichWDVVOp_p2QuantumSeries_const_one_ne_zero_of_nontrivial ℚ

variable {R} in
/-- The $\mathbb{P}^2$ prepotential $\Phi_F$ satisfies `SatisfiesFlatIdentity` at `0 : Fin 3`. -/
theorem satisfiesFlatIdentity_p2Prepotential (F : MvPowerSeries (Fin 2) R) :
    SatisfiesFlatIdentity (p2Prepotential F) (p2PoincareMetric R) 0 := by
  rw [satisfiesFlatIdentity_iff]
  intro j k; rw [gwThirdDeriv_def, pderiv_zero_pderiv_pderiv_p2Prepotential]

variable {R} in
/-- `p2Prepotential F` satisfies `SatisfiesWDVV` with respect to `p2PoincareMetric R` if and only
if `kontsevichWDVVOp F = 0`. -/
theorem satisfiesWDVV_p2Prepotential_iff (F : MvPowerSeries (Fin 2) R) :
    SatisfiesWDVV (p2Prepotential F) (p2PoincareMetric R) ↔ kontsevichWDVVOp F = 0 := by
  rw [satisfiesWDVV_iff, ← p2Prepotential_wdvv_iff]
  simp only [gwThirdDeriv_def]

variable {R} in
/-- Under normalization `a 1 = 1`, `p2Prepotential (p2QuantumSeries a)` satisfies `SatisfiesWDVV`
if and only if `a d = (kontsevichCurveCount d : R)` for every `d ≥ 1`. -/
theorem satisfiesWDVV_p2Prepotential_p2QuantumSeries_iff {a : ℕ → R} (ha₁ : a 1 = 1) :
    SatisfiesWDVV (p2Prepotential (p2QuantumSeries a)) (p2PoincareMetric R) ↔
      ∀ d : ℕ, 1 ≤ d → a d = (kontsevichCurveCount d : R) := by
  rw [satisfiesWDVV_iff, ← p2Prepotential_p2QuantumSeries_wdvv_iff ha₁]
  simp only [gwThirdDeriv_def]

/-- Positive `SatisfiesWDVV` witness for Kontsevich's rational plane curve prepotential. -/
theorem satisfiesWDVV_p2Prepotential_kontsevichCurveCount :
    SatisfiesWDVV (p2Prepotential (p2QuantumSeries (fun d ↦ (kontsevichCurveCount d : R))))
      (p2PoincareMetric R) :=
  (satisfiesWDVV_p2Prepotential_iff _).mpr (kontsevichWDVVOp_p2QuantumSeries_kontsevichCurveCount R)

/-- Negative `SatisfiesWDVV` witness over `ℚ`: constant coefficients `a_d = 1` fail WDVV on `ℙ²`. -/
theorem not_satisfiesWDVV_p2Prepotential_const_one :
    ¬ SatisfiesWDVV (p2Prepotential (p2QuantumSeries (fun _ ↦ (1 : ℚ)))) (p2PoincareMetric ℚ) := by
  rw [satisfiesWDVV_p2Prepotential_iff]
  exact kontsevichWDVVOp_p2QuantumSeries_const_one_ne_zero

end QuantumSeries

end PaperLib.AlgebraicGeometry

end
