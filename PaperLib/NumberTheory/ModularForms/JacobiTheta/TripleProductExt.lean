module

public import PaperLib.NumberTheory.ModularForms.JacobiTheta.SimpleZero

import TauCeti.NumberTheory.ModularForms.JacobiTheta.OneVariable
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Jacobi's Triple Product Identity and Euler's Pentagonal Number Theorem

This module proves Jacobi's triple product identity on both the Poincaré upper half-plane
($\mathrm{Im}\,\tau > 0$) and the punctured open unit disk ($\lVert q \rVert < 1$, $w \neq 0$),
evaluating the proportionality constant from
`PaperLib.NumberTheory.ModularForms.JacobiTheta.SimpleZero` via the Gauss--Jacobi quarter-period
duplication argument and deriving Euler's analytic pentagonal number theorem, Gauss's triangular
series identity, and the one-variable theta product.

Given $\mathrm{Im}\,\tau > 0$, set $q = e^{2\pi i \tau}$ and $s = e^{\pi i \tau}$ ($s^2 = q$,
$\lVert s \rVert < 1$). Shifting `exists_jacobiTheta₂_eq_mul_qTheta` by $(1 + \tau)/2$ expresses
$\theta(z, \tau)$ (`jacobiTheta₂ z τ`) as a constant $M(\tau)$ (independent of $z$) times
$\bigl(\prod_{n \ge 1} (1 - q^n)\bigr)\prod_{n \ge 1} (1 + s^{2n - 1} e^{2\pi i z})
(1 + s^{2n - 1} e^{-2\pi i z})$. Evaluating both sides at $z = 1/4$, comparing parity-split theta
series to obtain $\theta(1/4, \tau) = \theta(1/2, 4\tau)$, and matching infinite products via
`TauCeti`'s $q$-Pochhammer splitting lemmas yields $M(\tau) = M(4\tau)$. Iterating $M(\tau) =
M(4^k \tau)$ and passing to the cusp limit $k \to \infty$ ($\mathrm{Im}(4^k \tau) \to +\infty$)
forces $M(\tau) = 1$. Complex-logarithm uniformization then lifts the identity to every
$q, w \in \mathbb{C}$ with $\lVert q \rVert < 1$ and $w \neq 0$.

## Main declarations

- `JacobiTheta.qTheta_sq_neg_mul`, `JacobiTheta.tprod_one_sub_pow_mul_tprod_one_add_pow_odd`,
  `JacobiTheta.tprod_one_sub_pow_mul_one_add_pow_odd`: symmetric odd-exponent factorization of
  $\theta_{s^2}(-s u)$ and quartic $q$-product duplication over complete normed fields.
- `JacobiTheta.jacobiTheta₂_one_fourth_eq`,
  `JacobiTheta.jacobiTheta₂_one_half_four_mul_ne_zero`: quarter-period series duplication
  $\theta(1/4, \tau) = \theta(1/2, 4\tau)$ and nonvanishing at $(1/2, 4\tau)$.
- `JacobiTheta.jacobiTheta₂_eq_tprod`, `JacobiTheta.jacobiTheta_eq_tprod`,
  `JacobiTheta.jacobiTheta₂_sub_one_add_div_two_eq_mul_qTheta`,
  `JacobiTheta.jacobiTheta₂'_neg_one_add_div_two_eq`: exact infinite-product representations of
  `jacobiTheta₂`, `jacobiTheta`, shifted `jacobiTheta₂` against `TauCeti.qTheta`, and Jacobi's
  triple-cube derivative formula for `jacobiTheta₂'` at $-(1 + \tau)/2$.
- `Int.mul_sub_one_nonneg_and_dvd`, `Int.mul_add_one_nonneg_and_dvd`,
  `Int.pentagonal_add_nonneg_and_dvd`, `Int.pentagonal_sub_nonneg_and_dvd`: nonnegativity and
  evenness of $n(n \mp 1)$ and $n(3n \pm 1)$ on $\mathbb{Z}$.
- `Complex.hasSum_qTheta_jacobi_triple_product`, `Complex.mul_qTheta_eq_tsum`,
  `Complex.hasSum_triangular_jacobi_triple_product`,
  `Complex.tprod_triangular_jacobi_triple_product`,
  `Complex.hasSum_sq_jacobi_triple_product`, `Complex.tprod_sq_jacobi_triple_product`: unit-disk
  Jacobi triple product identities in `TauCeti.qTheta`, symmetric triangular-number, and
  square-exponent forms.
- `Complex.hasSum_pentagonal_add`, `Complex.tprod_one_sub_pow_eq_tsum_pentagonal_add`,
  `Complex.hasSum_pentagonal_sub`, `Complex.tprod_one_sub_pow_eq_tsum_pentagonal_sub`,
  `Complex.hasSum_gauss_triangular`, `Complex.tprod_gauss_triangular`,
  `Complex.hasSum_pow_sq_int`, `Complex.tsum_pow_sq_int_eq_tprod`: Euler's analytic pentagonal
  number theorem, Gauss's triangular series identity, and the product expansion of
  $\sum_{n \in \mathbb{Z}} q^{n^2}$ for $\lVert q \rVert < 1$.
- `JacobiTheta.jacobiTheta₂'_neg_one_add_I_div_two_eq`,
  `Complex.tsum_pentagonal_add_one_half_ne_zero`,
  `Complex.tsum_sq_jacobi_triple_product_one_half_one_third_ne_zero`,
  `Complex.not_summable_pentagonal_add_one`, `Complex.not_summable_gauss_triangular_one`: special
  evaluations, nonvanishing examples, and divergence at $q = 1$.
-/

public section

noncomputable section

open Complex Filter Topology
open scoped Real

/-! ### Symmetric `qTheta` Product and Quartic Duplication -/

namespace JacobiTheta

section NormedField

open TauCeti

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

private lemma multipliable_one_add_pow_odd_mul {s : 𝕜} (hs : ‖s‖ < 1) (u : 𝕜) :
    Multipliable fun n : ℕ ↦ 1 + s ^ (2 * n + 1) * u := by
  rcases eq_or_ne s 0 with rfl | hs0
  · simp [multipliable_one]
  · have hs2 : ‖s ^ 2‖ < 1 := norm_pow_lt_one hs two_ne_zero
    refine (multipliable_one_sub_pow_mul hs2 (-s⁻¹ * u)).congr fun n ↦ ?_
    rw [← pow_mul, show 2 * (n + 1) = 2 * n + 1 + 1 by ring, pow_succ]
    field_simp
    ring

/-- Symmetric odd-exponent product expansion of the theta product at nome $s^2$ and argument
$-s u$: for $\lVert s \rVert < 1$ and $u$ in a complete normed field (with $0^{-1} = 0$),
$\theta_{s^2}(-s u) = \prod_{n = 0}^\infty (1 + s^{2n + 1} u)(1 + s^{2n + 1} u^{-1})$. -/
theorem qTheta_sq_neg_mul {s : 𝕜} (hs : ‖s‖ < 1) (u : 𝕜) :
    qTheta (s ^ 2) (-s * u) =
      ∏' n : ℕ, (1 + s ^ (2 * n + 1) * u) * (1 + s ^ (2 * n + 1) * u⁻¹) := by
  rcases eq_or_ne s 0 with rfl | hs0
  · simp [qTheta_def]
  have hs2 : ‖s ^ 2‖ < 1 := norm_pow_lt_one hs two_ne_zero
  rw [qTheta_eq_mul_tprod_mul_tprod hs2 (-s * u), ← mul_assoc]
  have hf : Multipliable fun n : ℕ ↦ 1 + s ^ (2 * (n + 1) + 1) * u :=
    (multipliable_one_sub_pow_mul hs2 (-s * u)).congr fun n ↦ by ring
  have h1 : (1 - (-s * u)) * (∏' n : ℕ, (1 - (s ^ 2) ^ (n + 1) * (-s * u))) =
      ∏' n : ℕ, (1 + s ^ (2 * n + 1) * u) := by
    rw [tprod_eq_zero_mul' (f := fun n : ℕ ↦ 1 + s ^ (2 * n + 1) * u) hf]
    refine congrArg₂ (· * ·) (by ring) (tprod_congr fun n ↦ by ring)
  have h2 : (∏' n : ℕ, (1 - (s ^ 2) ^ (n + 1) * (-s * u)⁻¹)) =
      ∏' n : ℕ, (1 + s ^ (2 * n + 1) * u⁻¹) := by
    refine tprod_congr fun n ↦ ?_
    have hinv : (-s * u)⁻¹ = -(s⁻¹ * u⁻¹) := by
      rw [neg_mul, inv_neg, mul_inv]
    rw [hinv, ← pow_mul, show 2 * (n + 1) = 2 * n + 1 + 1 by ring, pow_succ]
    calc 1 - s ^ (2 * n + 1) * s * -(s⁻¹ * u⁻¹)
        = 1 + s ^ (2 * n + 1) * (s * s⁻¹) * u⁻¹ := by ring
      _ = 1 + s ^ (2 * n + 1) * u⁻¹ := by rw [mul_inv_cancel₀ hs0, mul_one]
  rw [h1, h2, ← (multipliable_one_add_pow_odd_mul hs u).tprod_mul
    (multipliable_one_add_pow_odd_mul hs u⁻¹)]

/-- Quartic $q$-Pochhammer product identity in separated form: for $\lVert q \rVert < 1$ in a
complete normed field,
$\bigl(\prod_{n = 0}^\infty (1 - q^{n + 1})\bigr)\bigl(\prod_{n = 0}^\infty (1 + q^{2n + 1})\bigr)
= \bigl(\prod_{n = 0}^\infty (1 - q^{4(n + 1)})\bigr)
\bigl(\prod_{n = 0}^\infty (1 - q^{4n + 2})\bigr)^2$. -/
theorem tprod_one_sub_pow_mul_tprod_one_add_pow_odd {q : 𝕜} (hq : ‖q‖ < 1) :
    (∏' n : ℕ, (1 - q ^ (n + 1))) * (∏' n : ℕ, (1 + q ^ (2 * n + 1))) =
      (∏' n : ℕ, (1 - q ^ (4 * (n + 1)))) * (∏' n : ℕ, (1 - q ^ (4 * n + 2))) ^ 2 := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one hq two_ne_zero
  rw [tprod_one_sub_pow_eq_tprod_one_sub_pow_odd_mul hq,
    tprod_one_sub_pow_eq_tprod_one_sub_pow_odd_mul hq2]
  have hpair := tprod_one_sub_pow_odd_mul_tprod_one_add_pow_odd hq
  have h4 : (∏' n : ℕ, (1 - ((q ^ 2) ^ 2) ^ (n + 1))) =
      ∏' n : ℕ, (1 - q ^ (4 * (n + 1))) :=
    tprod_congr fun n ↦ by ring
  have h2 : (∏' n : ℕ, (1 - (q ^ 2) ^ (2 * n + 1))) =
      ∏' n : ℕ, (1 - q ^ (4 * n + 2)) :=
    tprod_congr fun n ↦ by ring
  calc ((∏' n : ℕ, (1 - q ^ (2 * n + 1))) *
        ((∏' n : ℕ, (1 - (q ^ 2) ^ (2 * n + 1))) *
          ∏' n : ℕ, (1 - ((q ^ 2) ^ 2) ^ (n + 1)))) *
        ∏' n : ℕ, (1 + q ^ (2 * n + 1))
      = ((∏' n : ℕ, (1 - q ^ (2 * n + 1))) * ∏' n : ℕ, (1 + q ^ (2 * n + 1))) *
          (∏' n : ℕ, (1 - (q ^ 2) ^ (2 * n + 1))) *
          ∏' n : ℕ, (1 - ((q ^ 2) ^ 2) ^ (n + 1)) := by ring
    _ = (∏' n : ℕ, (1 - q ^ (4 * (n + 1)))) * (∏' n : ℕ, (1 - q ^ (4 * n + 2))) ^ 2 := by
      rw [hpair, h2, h4]
      ring

/-- Quartic $q$-Pochhammer product identity in combined form: for $\lVert q \rVert < 1$ in a
complete normed field,
$\prod_{n = 0}^\infty (1 - q^{n + 1})(1 + q^{2n + 1}) =
\prod_{n = 0}^\infty (1 - q^{4(n + 1)})(1 - q^{4n + 2})^2$. -/
theorem tprod_one_sub_pow_mul_one_add_pow_odd {q : 𝕜} (hq : ‖q‖ < 1) :
    (∏' n : ℕ, (1 - q ^ (n + 1)) * (1 + q ^ (2 * n + 1))) =
      ∏' n : ℕ, (1 - q ^ (4 * (n + 1))) * (1 - q ^ (4 * n + 2)) ^ 2 := by
  have hm1 : Multipliable fun n : ℕ ↦ 1 - q ^ (n + 1) := by
    simpa using multipliable_one_sub_pow_mul hq 1
  have hm2 : Multipliable fun n : ℕ ↦ 1 + q ^ (2 * n + 1) :=
    multipliable_one_add_pow_odd hq
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one hq two_ne_zero
  have hq4 : ‖q ^ 4‖ < 1 := norm_pow_lt_one hq (by norm_num)
  have hm4 : Multipliable fun n : ℕ ↦ 1 - q ^ (4 * (n + 1)) :=
    (multipliable_one_sub_pow_mul hq4 1).congr fun n ↦ by ring
  have hmodd2 : Multipliable fun n : ℕ ↦ 1 - q ^ (4 * n + 2) :=
    (multipliable_one_sub_pow_odd hq2).congr fun n ↦ by ring
  have hmsq : Multipliable fun n : ℕ ↦ (1 - q ^ (4 * n + 2)) ^ 2 := by
    simpa only [sq] using hmodd2.mul hmodd2
  rw [hm1.tprod_mul hm2, tprod_one_sub_pow_mul_tprod_one_add_pow_odd hq, hm4.tprod_mul hmsq]
  congr 1
  rw [sq, ← hmodd2.tprod_mul hmodd2]
  exact tprod_congr fun n ↦ (sq _).symm

end NormedField

/-! ### Gauss–Jacobi Quarter-Period Duplication and Constant Evaluation -/

/-- Quarter-period duplication for the two-variable Jacobi theta function: for
$\mathrm{Im}\,\tau > 0$, $\theta(1/4, \tau) = \theta(1/2, 4\tau)$. -/
theorem jacobiTheta₂_one_fourth_eq {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiTheta₂ (1 / 4) τ = jacobiTheta₂ (1 / 2) (4 * τ) := by
  have hsum : Summable fun n : ℤ ↦ jacobiTheta₂_term n (1 / 4) τ :=
    (summable_jacobiTheta₂_term_iff (1 / 4) τ).mpr hτ
  have hsplit : jacobiTheta₂ (1 / 4) τ =
      (∑' m : ℤ, jacobiTheta₂_term (2 * m) (1 / 4) τ) +
        ∑' m : ℤ, jacobiTheta₂_term (2 * m + 1) (1 / 4) τ := by
    rw [jacobiTheta₂, TauCeti.tsum_int_eq_sum_fin_tsum hsum 2, Fin.sum_univ_two]
    simp [mul_comm]
  have heven : (∑' m : ℤ, jacobiTheta₂_term (2 * m) (1 / 4) τ) =
      jacobiTheta₂ (1 / 2) (4 * τ) := by
    rw [jacobiTheta₂]
    refine tsum_congr fun m ↦ ?_
    simp only [jacobiTheta₂_term]
    congr 1
    push_cast
    ring
  have hodd : (∑' m : ℤ, jacobiTheta₂_term (2 * m + 1) (1 / 4) τ) = 0 := by
    set g : ℤ → ℂ := fun m ↦ jacobiTheta₂_term (2 * m + 1) (1 / 4) τ
    have hneg : ∀ m : ℤ, g (-1 - m) = -g m := fun m ↦ by
      have hexp :
          2 * π * I * ((2 * m + 1 : ℤ) : ℂ) * (1 / 4) +
              π * I * ((2 * m + 1 : ℤ) : ℂ) ^ 2 * τ =
            (2 * π * I * ((2 * (-1 - m) + 1 : ℤ) : ℂ) * (1 / 4) +
                π * I * ((2 * (-1 - m) + 1 : ℤ) : ℂ) ^ 2 * τ) +
              (m : ℂ) * (2 * π * I) + π * I := by
        push_cast
        ring
      have hgm : g m = -g (-1 - m) := by
        simp only [g, jacobiTheta₂_term]
        rw [hexp, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I,
          Complex.exp_pi_mul_I]
        ring
      linear_combination hgm
    have hinv : (∑' m : ℤ, g m) = -(∑' m : ℤ, g m) := by
      calc (∑' m : ℤ, g m)
          = ∑' m : ℤ, g (Equiv.subLeft (-1 : ℤ) m) :=
            ((Equiv.subLeft (-1 : ℤ)).tsum_eq g).symm
        _ = ∑' m : ℤ, -g m := tsum_congr hneg
        _ = -(∑' m : ℤ, g m) := tsum_neg
    have h2 : (2 : ℂ) * ∑' m : ℤ, g m = 0 := by linear_combination hinv
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  rw [hsplit, heven, hodd, add_zero]

/-- For every $\tau \in \mathbb{C}$ with $\mathrm{Im}\,\tau > 0$,
$\theta(1/2, 4\tau) \neq 0$. -/
theorem jacobiTheta₂_one_half_four_mul_ne_zero {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiTheta₂ (1 / 2) (4 * τ) ≠ 0 := by
  have h4τ : 0 < (4 * τ).im := by
    have : (4 * τ).im = 4 * τ.im := by simp
    linarith
  rw [ne_eq, jacobiTheta₂_eq_zero_iff h4τ]
  intro hmem
  let L := UpperHalfPlane.periodPair ⟨4 * τ, h4τ⟩
  have h1mem : (1 : ℂ) ∈ L.lattice := by
    simpa [L, UpperHalfPlane.periodPair_ω₂] using L.ω₂_mem_lattice
  have hsub : 1 / 2 + (1 + 4 * τ) / 2 - 1 ∈ L.lattice := sub_mem hmem h1mem
  have hdiv : (((1 : ℤ) : ℂ) * (⟨4 * τ, h4τ⟩ : UpperHalfPlane) + ((0 : ℤ) : ℂ)) / (2 : ℕ) ∈
      L.lattice := by
    convert hsub using 1
    simp only [Int.cast_one, one_mul, Int.cast_zero, add_zero, Nat.cast_ofNat]
    ring
  have hzero :=
    UpperHalfPlane.intCast_comp_eq_zero_of_div_mem_lattice_periodPair (N := 2)
      (b := ![1, 0]) (z := ⟨4 * τ, h4τ⟩) hdiv
  have h0 := congrFun hzero 0
  simp at h0

private def gaussJacobiConst (τ : ℂ) : ℂ :=
  jacobiTheta₂ 0 τ /
    ((∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1))) *
      (∏' n : ℕ, (1 + cexp (π * I * τ) ^ (2 * n + 1))) ^ 2)

private lemma norm_exp_pi_I_mul_lt_one {τ : ℂ} (hτ : 0 < τ.im) :
    ‖cexp (π * I * τ)‖ < 1 := by
  have him : (π * I * τ).re = -π * τ.im := by
    have : π * I * τ = (π * τ) * I := by ring
    rw [this, mul_I_re, im_ofReal_mul]
    ring
  rw [Complex.norm_exp, him, Real.exp_lt_one_iff]
  nlinarith [Real.pi_pos]

private lemma norm_exp_two_pi_I_mul_lt_one' {τ : ℂ} (hτ : 0 < τ.im) :
    ‖cexp (2 * π * I * τ)‖ < 1 :=
  UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨τ, hτ⟩

private lemma tprod_one_add_exp_pi_I_odd_ne_zero {τ : ℂ} (hτ : 0 < τ.im) :
    (∏' n : ℕ, (1 + cexp (π * I * τ) ^ (2 * n + 1))) ≠ 0 := by
  have hs : ‖-cexp (π * I * τ)‖ < 1 := by
    rw [norm_neg]
    exact norm_exp_pi_I_mul_lt_one hτ
  have hne := TauCeti.tprod_one_sub_pow_odd_ne_zero hs
  refine (tprod_congr fun n ↦ ?_).symm.trans_ne hne
  exact TauCeti.one_sub_neg_pow_odd (cexp (π * I * τ)) n

private lemma exp_pi_I_mul_sq (τ : ℂ) : cexp (π * I * τ) ^ 2 = cexp (2 * π * I * τ) := by
  rw [← Complex.exp_nat_mul]
  congr 1; push_cast; ring

private lemma jacobiTheta₂_sub_one_add_div_two_eq_gaussJacobiConst_mul_qTheta {τ : ℂ}
    (hτ : 0 < τ.im) (z : ℂ) :
    jacobiTheta₂ (z - (1 + τ) / 2) τ =
      gaussJacobiConst τ * (∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1))) *
        TauCeti.qTheta (cexp (2 * π * I * τ)) (cexp (2 * π * I * z)) := by
  obtain ⟨c, _, hprop⟩ := exists_jacobiTheta₂_eq_mul_qTheta hτ
  set s : ℂ := cexp (π * I * τ)
  set q : ℂ := cexp (2 * π * I * τ)
  have hs : ‖s‖ < 1 := norm_exp_pi_I_mul_lt_one hτ
  have hq : ‖q‖ < 1 := norm_exp_two_pi_I_mul_lt_one' hτ
  have hsq : s ^ 2 = q := exp_pi_I_mul_sq τ
  have h0 : jacobiTheta₂ 0 τ = c * (∏' n : ℕ, (1 + s ^ (2 * n + 1))) ^ 2 := by
    have hw := hprop ((1 + τ) / 2)
    rw [sub_self] at hw
    have hexp : cexp (2 * π * I * ((1 + τ) / 2)) = -s * 1 := by
      have : 2 * π * I * ((1 + τ) / 2) = π * I + π * I * τ := by ring
      rw [this, Complex.exp_add, Complex.exp_pi_mul_I]
      simp only [s]
      ring
    rw [hw, hexp, ← hsq, qTheta_sq_neg_mul hs 1]
    simp only [inv_one, mul_one]
    congr 1
    have hm : Multipliable fun n : ℕ ↦ 1 + s ^ (2 * n + 1) :=
      TauCeti.multipliable_one_add_pow_odd hs
    rw [sq, ← hm.tprod_mul hm]
  have hPne : (∏' n : ℕ, (1 - q ^ (n + 1))) ≠ 0 := TauCeti.tprod_one_sub_pow_ne_zero hq
  have hSne : (∏' n : ℕ, (1 + s ^ (2 * n + 1))) ≠ 0 := tprod_one_add_exp_pi_I_odd_ne_zero hτ
  have hc_eq : gaussJacobiConst τ * (∏' n : ℕ, (1 - q ^ (n + 1))) = c := by
    simp only [gaussJacobiConst, h0]
    change (c * (∏' n : ℕ, (1 + s ^ (2 * n + 1))) ^ 2) /
        ((∏' n : ℕ, (1 - q ^ (n + 1))) * (∏' n : ℕ, (1 + s ^ (2 * n + 1))) ^ 2) *
        (∏' n : ℕ, (1 - q ^ (n + 1))) = c
    field_simp [hPne, hSne]
  rw [hc_eq, hprop z]

private lemma jacobiTheta₂_eq_gaussJacobiConst_mul {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiTheta₂ z τ =
      gaussJacobiConst τ * (∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1))) *
        ∏' n : ℕ, (1 + cexp (π * I * τ) ^ (2 * n + 1) * cexp (2 * π * I * z)) *
          (1 + cexp (π * I * τ) ^ (2 * n + 1) * (cexp (2 * π * I * z))⁻¹) := by
  have hw := jacobiTheta₂_sub_one_add_div_two_eq_gaussJacobiConst_mul_qTheta hτ (z + (1 + τ) / 2)
  rw [add_sub_cancel_right] at hw
  set s : ℂ := cexp (π * I * τ)
  have hs : ‖s‖ < 1 := norm_exp_pi_I_mul_lt_one hτ
  have hsq : s ^ 2 = cexp (2 * π * I * τ) := exp_pi_I_mul_sq τ
  have hexp : cexp (2 * π * I * (z + (1 + τ) / 2)) = -s * cexp (2 * π * I * z) := by
    have : 2 * π * I * (z + (1 + τ) / 2) = π * I + π * I * τ + 2 * π * I * z := by ring
    rw [this, Complex.exp_add, Complex.exp_add, Complex.exp_pi_mul_I]
    simp only [s]
    ring
  rw [hw, hexp, ← hsq, qTheta_sq_neg_mul hs (cexp (2 * π * I * z)), hsq]

private lemma gaussJacobiConst_eq_four_mul {τ : ℂ} (hτ : 0 < τ.im) :
    gaussJacobiConst τ = gaussJacobiConst (4 * τ) := by
  have h4τ : 0 < (4 * τ).im := by
    have : (4 * τ).im = 4 * τ.im := by simp
    linarith
  set q : ℂ := cexp (2 * π * I * τ)
  set s : ℂ := cexp (π * I * τ)
  have hq : ‖q‖ < 1 := norm_exp_two_pi_I_mul_lt_one' hτ
  have hsq : s ^ 2 = q := exp_pi_I_mul_sq τ
  have hs4 : cexp (π * I * (4 * τ)) = q ^ 2 := by
    simp only [q, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hq4 : cexp (2 * π * I * (4 * τ)) = q ^ 4 := by
    simp only [q, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hexp4 : cexp (2 * π * I * (1 / 4 : ℂ)) = I := by
    have : 2 * π * I * (1 / 4 : ℂ) = (π / 2 : ℝ) * I := by push_cast; ring
    rw [this, Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_two,
      Real.sin_pi_div_two]
    simp
  have hexp2 : cexp (2 * π * I * (1 / 2 : ℂ)) = -1 := by
    have : 2 * π * I * (1 / 2 : ℂ) = π * I := by ring
    rw [this, Complex.exp_pi_mul_I]
  have hlhs := jacobiTheta₂_eq_gaussJacobiConst_mul hτ (1 / 4)
  have hrhs := jacobiTheta₂_eq_gaussJacobiConst_mul h4τ (1 / 2)
  have hprod_lhs :
      (∏' n : ℕ, (1 + s ^ (2 * n + 1) * cexp (2 * π * I * (1 / 4 : ℂ))) *
          (1 + s ^ (2 * n + 1) * (cexp (2 * π * I * (1 / 4 : ℂ)))⁻¹)) =
        ∏' n : ℕ, (1 + q ^ (2 * n + 1)) := by
    rw [hexp4, inv_I]
    refine tprod_congr fun n ↦ ?_
    calc (1 + s ^ (2 * n + 1) * I) * (1 + s ^ (2 * n + 1) * -I)
        = 1 - (s ^ 2) ^ (2 * n + 1) * I ^ 2 := by ring
      _ = 1 + q ^ (2 * n + 1) := by rw [hsq, I_sq]; ring
  have hq2 : ‖q ^ 2‖ < 1 := TauCeti.norm_pow_lt_one hq two_ne_zero
  have hprod_rhs :
      (∏' n : ℕ, (1 + cexp (π * I * (4 * τ)) ^ (2 * n + 1) * cexp (2 * π * I * (1 / 2 : ℂ))) *
          (1 + cexp (π * I * (4 * τ)) ^ (2 * n + 1) * (cexp (2 * π * I * (1 / 2 : ℂ)))⁻¹)) =
        (∏' n : ℕ, (1 - q ^ (4 * n + 2))) ^ 2 := by
    rw [hs4, hexp2, inv_neg, inv_one]
    have hm : Multipliable fun n : ℕ ↦ 1 - q ^ (4 * n + 2) :=
      (TauCeti.multipliable_one_sub_pow_odd hq2).congr fun n ↦ by ring
    conv_rhs => rw [sq, ← hm.tprod_mul hm]
    refine tprod_congr fun n ↦ ?_
    ring
  have h4pow : (∏' n : ℕ, (1 - cexp (2 * π * I * (4 * τ)) ^ (n + 1))) =
      ∏' n : ℕ, (1 - q ^ (4 * (n + 1))) := by
    rw [hq4]
    exact tprod_congr fun n ↦ by ring
  rw [hprod_lhs] at hlhs
  rw [hprod_rhs, h4pow] at hrhs
  set A : ℂ := (∏' n : ℕ, (1 - q ^ (4 * (n + 1)))) * (∏' n : ℕ, (1 - q ^ (4 * n + 2))) ^ 2
  have hAB : (∏' n : ℕ, (1 - q ^ (n + 1))) * (∏' n : ℕ, (1 + q ^ (2 * n + 1))) = A :=
    tprod_one_sub_pow_mul_tprod_one_add_pow_odd hq
  have hmul_lhs : jacobiTheta₂ (1 / 4) τ = gaussJacobiConst τ * A := by
    calc jacobiTheta₂ (1 / 4) τ
        = gaussJacobiConst τ *
            ((∏' n : ℕ, (1 - q ^ (n + 1))) * ∏' n : ℕ, (1 + q ^ (2 * n + 1))) := by
          rw [hlhs, mul_assoc]
      _ = gaussJacobiConst τ * A := by rw [hAB]
  have hmul_rhs : jacobiTheta₂ (1 / 2) (4 * τ) = gaussJacobiConst (4 * τ) * A := by
    rw [hrhs, mul_assoc]
  have hAne : A ≠ 0 := by
    intro hA0
    rw [hA0, mul_zero] at hmul_rhs
    exact jacobiTheta₂_one_half_four_mul_ne_zero hτ hmul_rhs
  apply mul_right_cancel₀ hAne
  rw [← hmul_lhs, ← hmul_rhs, jacobiTheta₂_one_fourth_eq hτ]

private lemma gaussJacobiConst_pow_four_mul {τ : ℂ} (hτ : 0 < τ.im) (k : ℕ) :
    gaussJacobiConst ((4 : ℂ) ^ k * τ) = gaussJacobiConst τ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk_im : 0 < ((4 : ℂ) ^ k * τ).im := by
      have hcast : (4 : ℂ) ^ k = ((4 : ℝ) ^ k : ℝ) := by norm_cast
      rw [hcast, im_ofReal_mul]
      exact mul_pos (by positivity) hτ
    have hstep := (gaussJacobiConst_eq_four_mul hk_im).symm
    rwa [show (4 : ℂ) * ((4 : ℂ) ^ k * τ) = (4 : ℂ) ^ (k + 1) * τ by ring, ih] at hstep

private lemma gaussJacobiConst_eq_one {τ : ℂ} (hτ : 0 < τ.im) : gaussJacobiConst τ = 1 := by
  let τseq : ℕ → ℂ := fun k ↦ (4 : ℂ) ^ k * τ
  have him_eq : ∀ k : ℕ, (τseq k).im = (4 : ℝ) ^ k * τ.im := fun k ↦ by
    dsimp only [τseq]
    have hcast : (4 : ℂ) ^ k = ((4 : ℝ) ^ k : ℝ) := by norm_cast
    rw [hcast, im_ofReal_mul]
  have him_top : Tendsto (fun k : ℕ ↦ (τseq k).im) atTop atTop := by
    simp_rw [him_eq]
    exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4)).atTop_mul_const hτ
  have hnum : Tendsto (fun k : ℕ ↦ jacobiTheta₂ 0 (τseq k)) atTop (𝓝 1) := by
    simp_rw [← jacobiTheta_eq_jacobiTheta₂]
    exact TauCeti.tendsto_jacobiTheta_comap_im_atTop.comp (tendsto_comap_iff.mpr him_top)
  have hs_zero : Tendsto (fun k : ℕ ↦ cexp (π * I * τseq k)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : ∀ k : ℕ, ‖cexp (π * I * τseq k)‖ = Real.exp (-π * (τseq k).im) := fun k ↦ by
      have : (π * I * τseq k).re = -π * (τseq k).im := by
        have hmul : π * I * τseq k = (π * τseq k) * I := by ring
        rw [hmul, mul_I_re, im_ofReal_mul]
        ring
      rw [Complex.norm_exp, this]
    simp_rw [hnorm]
    exact Real.tendsto_exp_atBot.comp
      (him_top.const_mul_atTop_of_neg (neg_neg_of_pos Real.pi_pos))
  have hq_zero : Tendsto (fun k : ℕ ↦ cexp (2 * π * I * τseq k)) atTop (𝓝 0) := by
    simp_rw [← exp_pi_I_mul_sq]
    simpa using hs_zero.pow 2
  have hP_one :
      Tendsto (fun k : ℕ ↦ ∏' n : ℕ, (1 - cexp (2 * π * I * τseq k) ^ (n + 1)))
        atTop (𝓝 1) := by
    simpa using TauCeti.tendsto_tprod_one_sub_pow_mul hq_zero (w := fun _ ↦ (1 : ℂ))
      (by simpa using hq_zero)
  have hQ_one :
      Tendsto (fun k : ℕ ↦ (∏' n : ℕ, (1 + cexp (π * I * τseq k) ^ (2 * n + 1))) ^ 2)
        atTop (𝓝 1) := by
    have hodd :
        Tendsto (fun k : ℕ ↦ ∏' n : ℕ, (1 - (-cexp (π * I * τseq k)) ^ (2 * n + 1)))
          atTop (𝓝 1) := by
      have hcont := (TauCeti.hasDerivAt_tprod_one_sub_pow_odd (𝕜 := ℂ)).continuousAt.tendsto
      have h0 : (∏' n : ℕ, (1 - (0 : ℂ) ^ (2 * n + 1))) = 1 := by simp
      rw [h0] at hcont
      exact hcont.comp (by simpa using hs_zero.neg)
    have hcongr : ∀ k : ℕ,
        (∏' n : ℕ, (1 - (-cexp (π * I * τseq k)) ^ (2 * n + 1))) =
          ∏' n : ℕ, (1 + cexp (π * I * τseq k) ^ (2 * n + 1)) := fun k ↦
      tprod_congr (TauCeti.one_sub_neg_pow_odd _)
    simp_rw [← hcongr]
    simpa using hodd.pow 2
  have hlim : Tendsto (fun k : ℕ ↦ gaussJacobiConst (τseq k)) atTop (𝓝 1) := by
    have hdiv := hnum.div (hP_one.mul hQ_one) (by norm_num : (1 : ℂ) * 1 ≠ 0)
    simpa only [gaussJacobiConst, Pi.div_def, mul_one, div_one] using hdiv
  have hconst : Tendsto (fun k : ℕ ↦ gaussJacobiConst (τseq k)) atTop (𝓝 (gaussJacobiConst τ)) := by
    simp_rw [τseq, gaussJacobiConst_pow_four_mul hτ]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique hconst hlim

/-! ### Upper-Half-Plane Jacobi Triple Product Identities -/

/-- **Jacobi's triple product formula for the two-variable Jacobi theta function**: for every
$\tau \in \mathbb{C}$ with $\mathrm{Im}\,\tau > 0$ and every $z \in \mathbb{C}$,
$\theta(z, \tau) = \bigl(\prod_{n = 0}^\infty (1 - e^{2\pi i \tau (n + 1)})\bigr)
\prod_{n = 0}^\infty (1 + e^{\pi i \tau (2n + 1) + 2\pi i z})
(1 + e^{\pi i \tau (2n + 1) - 2\pi i z})$. -/
theorem jacobiTheta₂_eq_tprod {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiTheta₂ z τ =
      (∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1))) *
        ∏' n : ℕ,
          (1 + cexp (π * I * τ * (2 * n + 1) + 2 * π * I * z)) *
            (1 + cexp (π * I * τ * (2 * n + 1) - 2 * π * I * z)) := by
  rw [jacobiTheta₂_eq_gaussJacobiConst_mul hτ z, gaussJacobiConst_eq_one hτ, one_mul]
  congr 1
  refine tprod_congr fun n ↦ ?_
  rw [← Complex.exp_neg, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add]
  congr 2 <;> · congr 2; push_cast; ring

/-- Infinite-product representation of the one-variable Jacobi theta function on the upper
half-plane: for $\mathrm{Im}\,\tau > 0$,
$\theta(\tau) = \bigl(\prod_{n = 0}^\infty (1 - e^{2\pi i \tau (n + 1)})\bigr)
\prod_{n = 0}^\infty (1 + e^{\pi i \tau (2n + 1)})^2$. -/
theorem jacobiTheta_eq_tprod {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiTheta τ =
      (∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1))) *
        ∏' n : ℕ, (1 + cexp (π * I * τ * (2 * n + 1))) ^ 2 := by
  rw [jacobiTheta_eq_jacobiTheta₂, jacobiTheta₂_eq_tprod hτ 0]
  congr 1
  refine tprod_congr fun n ↦ ?_
  simp [sq]

/-- Exact shifted `TauCeti.qTheta` identity for `jacobiTheta₂`: for $\mathrm{Im}\,\tau > 0$ and
$z \in \mathbb{C}$,
$\theta(z - (1 + \tau)/2, \tau) = \bigl(\prod_{n = 0}^\infty (1 - e^{2\pi i \tau (n + 1)})\bigr)
\theta_q(e^{2\pi i z})$ where $q = e^{2\pi i \tau}$. -/
theorem jacobiTheta₂_sub_one_add_div_two_eq_mul_qTheta {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiTheta₂ (z - (1 + τ) / 2) τ =
      (∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1))) *
        TauCeti.qTheta (cexp (2 * π * I * τ)) (cexp (2 * π * I * z)) := by
  rw [jacobiTheta₂_sub_one_add_div_two_eq_gaussJacobiConst_mul_qTheta hτ z,
    gaussJacobiConst_eq_one hτ, one_mul]

/-- **Jacobi's derivative formula** for the two-variable Jacobi theta function at its simple zero
$-(1 + \tau)/2$: for $\mathrm{Im}\,\tau > 0$,
$\theta'(-(1 + \tau)/2, \tau) = -2\pi i \bigl(\prod_{n = 0}^\infty (1 - e^{2\pi i \tau (n + 1)})
\bigr)^3$. -/
theorem jacobiTheta₂'_neg_one_add_div_two_eq {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiTheta₂' (-(1 + τ) / 2) τ =
      -(2 * π * I) * (∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1))) ^ 3 := by
  set P : ℂ := ∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1))
  have hlhs : HasDerivAt (fun z ↦ jacobiTheta₂ (z - (1 + τ) / 2) τ)
      (jacobiTheta₂' (-(1 + τ) / 2) τ) 0 := by
    have hcomp := (hasDerivAt_jacobiTheta₂_fst (0 - (1 + τ) / 2) hτ).comp (0 : ℂ)
      ((hasDerivAt_id (0 : ℂ)).sub_const ((1 + τ) / 2))
    simpa only [Function.comp_def, id_eq, zero_sub, neg_div, mul_one] using hcomp
  have hrhs : HasDerivAt
      (fun z ↦ P * TauCeti.qTheta (cexp (2 * π * I * τ)) (cexp (2 * π * I * z)))
      (P * (-(2 * π * I) * P ^ 2)) 0 :=
    (TauCeti.hasDerivAt_qTheta_exp_zero (norm_exp_two_pi_I_mul_lt_one' hτ)).const_mul P
  have heq : jacobiTheta₂' (-(1 + τ) / 2) τ = P * (-(2 * π * I) * P ^ 2) :=
    hlhs.unique (hrhs.congr_of_eventuallyEq
      (Eventually.of_forall (jacobiTheta₂_sub_one_add_div_two_eq_mul_qTheta hτ)))
  rw [heq]
  ring

end JacobiTheta

/-! ### Nonnegativity and Parity of Quadratic Exponents -/

namespace Int

private lemma two_mul_toNat_div_two {m : ℤ} (hm0 : 0 ≤ m) (hdvd : 2 ∣ m) :
    (2 : ℤ) * ↑(m.toNat / 2) = m := by
  obtain ⟨k, rfl⟩ := hdvd
  have hk : 0 ≤ k := by omega
  obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hk
  norm_cast
  omega

/-- For every integer $n \in \mathbb{Z}$, $n(n - 1) \ge 0$, $2 \mid n(n - 1)$, and
$2 \cdot \bigl(\mathrm{toNat}(n(n - 1)) / 2\bigr) = n(n - 1)$. -/
theorem mul_sub_one_nonneg_and_dvd (n : ℤ) :
    0 ≤ n * (n - 1) ∧ 2 ∣ n * (n - 1) ∧
      (2 : ℤ) * ↑((n * (n - 1)).toNat / 2) = n * (n - 1) := by
  have h0 : 0 ≤ n * (n - 1) := by
    rcases lt_trichotomy n 0 with h | rfl | h <;> nlinarith
  have hdvd : 2 ∣ n * (n - 1) := (Int.even_mul_pred_self n).two_dvd
  exact ⟨h0, hdvd, two_mul_toNat_div_two h0 hdvd⟩

/-- For every integer $n \in \mathbb{Z}$, $n(n + 1) \ge 0$, $2 \mid n(n + 1)$, and
$2 \cdot \bigl(\mathrm{toNat}(n(n + 1)) / 2\bigr) = n(n + 1)$. -/
theorem mul_add_one_nonneg_and_dvd (n : ℤ) :
    0 ≤ n * (n + 1) ∧ 2 ∣ n * (n + 1) ∧
      (2 : ℤ) * ↑((n * (n + 1)).toNat / 2) = n * (n + 1) := by
  have h := mul_sub_one_nonneg_and_dvd (-n)
  have heq : (-n) * (-n - 1) = n * (n + 1) := by ring
  rwa [heq] at h

/-- For every integer $n \in \mathbb{Z}$, $n(3n + 1) \ge 0$, $2 \mid n(3n + 1)$, and
$2 \cdot \bigl(\mathrm{toNat}(n(3n + 1)) / 2\bigr) = n(3n + 1)$. -/
theorem pentagonal_add_nonneg_and_dvd (n : ℤ) :
    0 ≤ n * (3 * n + 1) ∧ 2 ∣ n * (3 * n + 1) ∧
      (2 : ℤ) * ↑((n * (3 * n + 1)).toNat / 2) = n * (3 * n + 1) := by
  have h0 : 0 ≤ n * (3 * n + 1) := by
    rcases lt_trichotomy n 0 with h | rfl | h <;> nlinarith
  have hdvd : 2 ∣ n * (3 * n + 1) := by
    rcases Int.emod_two_eq_zero_or_one n with h | h
    · obtain ⟨k, rfl⟩ : ∃ k : ℤ, n = 2 * k := ⟨n / 2, by omega⟩
      exact ⟨k * (6 * k + 1), by ring⟩
    · obtain ⟨k, rfl⟩ : ∃ k : ℤ, n = 2 * k + 1 := ⟨n / 2, by omega⟩
      exact ⟨(2 * k + 1) * (3 * k + 2), by ring⟩
  exact ⟨h0, hdvd, two_mul_toNat_div_two h0 hdvd⟩

/-- For every integer $n \in \mathbb{Z}$, $n(3n - 1) \ge 0$, $2 \mid n(3n - 1)$, and
$2 \cdot \bigl(\mathrm{toNat}(n(3n - 1)) / 2\bigr) = n(3n - 1)$. -/
theorem pentagonal_sub_nonneg_and_dvd (n : ℤ) :
    0 ≤ n * (3 * n - 1) ∧ 2 ∣ n * (3 * n - 1) ∧
      (2 : ℤ) * ↑((n * (3 * n - 1)).toNat / 2) = n * (3 * n - 1) := by
  have h := pentagonal_add_nonneg_and_dvd (-n)
  have heq : (-n) * (3 * (-n) + 1) = n * (3 * n - 1) := by ring
  rwa [heq] at h

end Int

/-! ### Unit-Disk Jacobi Triple Product Identities -/

namespace Complex

/-- **Unit-disk Jacobi triple product (`HasSum` form for `TauCeti.qTheta`)**: for $q, w \in
\mathbb{C}$ with $\lVert q \rVert < 1$ and $w \neq 0$,
$\sum_{n \in \mathbb{Z}} (-1)^n q^{n(n - 1)/2} w^n =
\bigl(\prod_{n = 0}^\infty (1 - q^{n + 1})\bigr)\,\theta_q(w)$. -/
theorem hasSum_qTheta_jacobi_triple_product {q w : ℂ} (hq : ‖q‖ < 1) (hw : w ≠ 0) :
    HasSum (fun n : ℤ ↦ (-1 : ℂ) ^ n * q ^ ((n * (n - 1)).toNat / 2) * w ^ n)
      ((∏' n : ℕ, (1 - q ^ (n + 1))) * TauCeti.qTheta q w) := by
  rcases eq_or_ne q 0 with rfl | hq0
  · have hprod : (∏' n : ℕ, (1 - (0 : ℂ) ^ (n + 1))) * TauCeti.qTheta 0 w = 1 - w := by
      simp [TauCeti.qTheta_def]
    rw [hprod]
    have hfin : ∀ n : ℤ, n ∉ ({0, 1} : Finset ℤ) →
        (-1 : ℂ) ^ n * (0 : ℂ) ^ ((n * (n - 1)).toNat / 2) * w ^ n = 0 := by
      intro n hn
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      have hexp_ne : (n * (n - 1)).toNat / 2 ≠ 0 := by
        intro h0
        have hmul := (Int.mul_sub_one_nonneg_and_dvd n).2.2
        rw [h0, Nat.cast_zero, mul_zero] at hmul
        rcases mul_eq_zero.mp hmul.symm with rfl | h1
        · exact hn.1 rfl
        · exact hn.2 (sub_eq_zero.mp h1)
      rw [zero_pow hexp_ne, mul_zero, zero_mul]
    have hval : (1 - w : ℂ) =
        ∑ n ∈ ({0, 1} : Finset ℤ), (-1 : ℂ) ^ n * (0 : ℂ) ^ ((n * (n - 1)).toNat / 2) * w ^ n := by
      simp [sub_eq_add_neg]
    rw [hval]
    exact hasSum_sum_of_ne_finset_zero hfin
  · have h2pi : (2 : ℂ) * π * I ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
    set τ : ℂ := Complex.log q / (2 * π * I)
    set z : ℂ := Complex.log w / (2 * π * I)
    have hexpq : cexp (2 * π * I * τ) = q := by
      have : 2 * π * I * τ = Complex.log q := by
        simp only [τ]
        field_simp [h2pi]
      rw [this, Complex.exp_log hq0]
    have hexpw : cexp (2 * π * I * z) = w := by
      have : 2 * π * I * z = Complex.log w := by
        simp only [z]
        field_simp [h2pi]
      rw [this, Complex.exp_log hw]
    have hτ : 0 < τ.im := by
      have hτ_eq : τ = ((-(1 / (2 * π)) : ℝ) : ℂ) * (Complex.log q * I) := by
        simp only [τ]
        push_cast
        field_simp [Real.pi_ne_zero, I_ne_zero]
        rw [I_sq]
        ring
      rw [hτ_eq, im_ofReal_mul, mul_I_im, Complex.log_re]
      have hlog : Real.log ‖q‖ < 0 := Real.log_neg (norm_pos_iff.mpr hq0) hq
      exact mul_pos_of_neg_of_neg (neg_neg_of_pos (by positivity)) hlog
    have hsum := hasSum_jacobiTheta₂_term (z - (1 + τ) / 2) hτ
    rw [JacobiTheta.jacobiTheta₂_sub_one_add_div_two_eq_mul_qTheta hτ z, hexpq, hexpw] at hsum
    refine hsum.congr_fun fun n ↦ ?_
    set tn : ℕ := (n * (n - 1)).toNat / 2
    have htn : (2 : ℂ) * (tn : ℂ) = (n : ℂ) * ((n : ℂ) - 1) := by
      exact_mod_cast (Int.mul_sub_one_nonneg_and_dvd n).2.2
    have hexp_eq :
        2 * π * I * (n : ℂ) * (z - (1 + τ) / 2) + π * I * (n : ℂ) ^ 2 * τ =
          (n : ℂ) * (-(π * I)) + (tn : ℂ) * (2 * π * I * τ) + (n : ℂ) * (2 * π * I * z) := by
      linear_combination π * I * τ * htn.symm
    have hneg1 : cexp (-(π * I)) = -1 := by
      rw [Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
    simp only [jacobiTheta₂_term]
    rw [hexp_eq, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul, Complex.exp_nat_mul,
      Complex.exp_int_mul, hneg1, hexpq, hexpw]

/-- **Unit-disk Jacobi triple product (`tsum` form for `TauCeti.qTheta`)**: for $q, w \in
\mathbb{C}$ with $\lVert q \rVert < 1$ and $w \neq 0$,
$\bigl(\prod_{n = 0}^\infty (1 - q^{n + 1})\bigr)\,\theta_q(w) =
\sum_{n \in \mathbb{Z}} (-1)^n q^{n(n - 1)/2} w^n$. -/
theorem mul_qTheta_eq_tsum {q w : ℂ} (hq : ‖q‖ < 1) (hw : w ≠ 0) :
    (∏' n : ℕ, (1 - q ^ (n + 1))) * TauCeti.qTheta q w =
      ∑' n : ℤ, (-1 : ℂ) ^ n * q ^ ((n * (n - 1)).toNat / 2) * w ^ n :=
  (hasSum_qTheta_jacobi_triple_product hq hw).tsum_eq.symm

/-- **Symmetric triangular-number Jacobi triple product (`HasSum` form)**: for $q, z \in
\mathbb{C}$ with $\lVert q \rVert < 1$ and $z \neq 0$,
$\sum_{n \in \mathbb{Z}} q^{n(n + 1)/2} z^n =
(1 + z^{-1})\bigl(\prod_{n = 0}^\infty (1 - q^{n + 1})\bigr)
\bigl(\prod_{n = 0}^\infty (1 + q^{n + 1} z^{-1})\bigr)
\bigl(\prod_{n = 0}^\infty (1 + q^{n + 1} z)\bigr)$. -/
theorem hasSum_triangular_jacobi_triple_product {q z : ℂ} (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    HasSum (fun n : ℤ ↦ q ^ ((n * (n + 1)).toNat / 2) * z ^ n)
      ((1 + z⁻¹) * (∏' n : ℕ, (1 - q ^ (n + 1))) *
        (∏' n : ℕ, (1 + q ^ (n + 1) * z⁻¹)) * (∏' n : ℕ, (1 + q ^ (n + 1) * z))) := by
  have hw : -z⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hz)
  have h := (Equiv.neg ℤ).hasSum_iff.mpr (hasSum_qTheta_jacobi_triple_product hq hw)
  have hprod :
      (∏' n : ℕ, (1 - q ^ (n + 1))) * TauCeti.qTheta q (-z⁻¹) =
        (1 + z⁻¹) * (∏' n : ℕ, (1 - q ^ (n + 1))) *
          (∏' n : ℕ, (1 + q ^ (n + 1) * z⁻¹)) * (∏' n : ℕ, (1 + q ^ (n + 1) * z)) := by
    rw [TauCeti.qTheta_eq_mul_tprod_mul_tprod hq (-z⁻¹), inv_neg, inv_inv]
    have h1 : (∏' n : ℕ, (1 - q ^ (n + 1) * -z⁻¹)) = ∏' n : ℕ, (1 + q ^ (n + 1) * z⁻¹) :=
      tprod_congr fun n ↦ by ring
    have h2 : (∏' n : ℕ, (1 - q ^ (n + 1) * -z)) = ∏' n : ℕ, (1 + q ^ (n + 1) * z) :=
      tprod_congr fun n ↦ by ring
    rw [h1, h2]
    ring
  rw [hprod] at h
  refine h.congr_fun fun n ↦ ?_
  simp only [Function.comp_apply, Equiv.neg_apply]
  have hexp : ((-n) * (-n - 1)).toNat / 2 = (n * (n + 1)).toNat / 2 := by
    congr 2
    ring
  have hpow : (-1 : ℂ) ^ (-n) * (-z⁻¹) ^ (-n) = z ^ n := by
    rw [show (-z⁻¹ : ℂ) = (-1 : ℂ) * z⁻¹ by ring, mul_zpow, ← mul_assoc, ← mul_zpow,
      show (-1 : ℂ) * (-1 : ℂ) = 1 by ring, one_zpow, one_mul, inv_zpow', neg_neg]
  rw [hexp]
  symm
  calc (-1 : ℂ) ^ (-n) * q ^ ((n * (n + 1)).toNat / 2) * (-z⁻¹) ^ (-n)
      = q ^ ((n * (n + 1)).toNat / 2) * ((-1 : ℂ) ^ (-n) * (-z⁻¹) ^ (-n)) := by ring
    _ = q ^ ((n * (n + 1)).toNat / 2) * z ^ n := by rw [hpow]

/-- **Symmetric triangular-number Jacobi triple product (`tsum` form)**: for $q, z \in
\mathbb{C}$ with $\lVert q \rVert < 1$ and $z \neq 0$,
$(1 + z^{-1})\bigl(\prod_{n = 0}^\infty (1 - q^{n + 1})\bigr)
\bigl(\prod_{n = 0}^\infty (1 + q^{n + 1} z^{-1})\bigr)
\bigl(\prod_{n = 0}^\infty (1 + q^{n + 1} z)\bigr) =
\sum_{n \in \mathbb{Z}} q^{n(n + 1)/2} z^n$. -/
theorem tprod_triangular_jacobi_triple_product {q z : ℂ} (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    (1 + z⁻¹) * (∏' n : ℕ, (1 - q ^ (n + 1))) *
        (∏' n : ℕ, (1 + q ^ (n + 1) * z⁻¹)) * (∏' n : ℕ, (1 + q ^ (n + 1) * z)) =
      ∑' n : ℤ, q ^ ((n * (n + 1)).toNat / 2) * z ^ n :=
  (hasSum_triangular_jacobi_triple_product hq hz).tsum_eq.symm

/-- **Square-exponent Jacobi triple product (`HasSum` form)**: for $q, z \in \mathbb{C}$ with
$\lVert q \rVert < 1$ and $z \neq 0$,
$\sum_{n \in \mathbb{Z}} q^{n^2} z^n =
\bigl(\prod_{n = 0}^\infty (1 - q^{2(n + 1)})\bigr)
\bigl(\prod_{n = 0}^\infty (1 + q^{2n + 1} z)\bigr)
\bigl(\prod_{n = 0}^\infty (1 + q^{2n + 1} z^{-1})\bigr)$. -/
theorem hasSum_sq_jacobi_triple_product {q z : ℂ} (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    HasSum (fun n : ℤ ↦ q ^ (n ^ 2).toNat * z ^ n)
      ((∏' n : ℕ, (1 - q ^ (2 * (n + 1)))) *
        (∏' n : ℕ, (1 + q ^ (2 * n + 1) * z)) * (∏' n : ℕ, (1 + q ^ (2 * n + 1) * z⁻¹))) := by
  rcases eq_or_ne q 0 with rfl | hq0
  · have hp1 : (∏' n : ℕ, (1 - (0 : ℂ) ^ (2 * (n + 1)))) = 1 := by
      have : (fun n : ℕ ↦ 1 - (0 : ℂ) ^ (2 * (n + 1))) = fun _ ↦ 1 := by
        ext n
        rw [zero_pow (by positivity), sub_zero]
      rw [this, tprod_one]
    have hp2 : ∀ w : ℂ, (∏' n : ℕ, (1 + (0 : ℂ) ^ (2 * n + 1) * w)) = 1 := fun w ↦ by
      have : (fun n : ℕ ↦ 1 + (0 : ℂ) ^ (2 * n + 1) * w) = fun _ ↦ 1 := by
        ext n
        rw [zero_pow (by positivity), zero_mul, add_zero]
      rw [this, tprod_one]
    rw [hp1, hp2 z, hp2 z⁻¹, one_mul, one_mul]
    have h0 : ∀ n : ℤ, n ≠ 0 → (0 : ℂ) ^ (n ^ 2).toNat * z ^ n = 0 := fun n hn ↦ by
      have hsq_pos : 0 < n ^ 2 := sq_pos_of_ne_zero hn
      have hne : (n ^ 2).toNat ≠ 0 := by omega
      rw [zero_pow hne, zero_mul]
    simpa using hasSum_single (0 : ℤ) h0
  · have hq2 : ‖q ^ 2‖ < 1 := TauCeti.norm_pow_lt_one hq two_ne_zero
    have hw : -q * z ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hq0) hz
    have h := hasSum_qTheta_jacobi_triple_product hq2 hw
    have hm1 : Multipliable fun n : ℕ ↦ 1 + q ^ (2 * n + 1) * z :=
      JacobiTheta.multipliable_one_add_pow_odd_mul hq z
    have hm2 : Multipliable fun n : ℕ ↦ 1 + q ^ (2 * n + 1) * z⁻¹ :=
      JacobiTheta.multipliable_one_add_pow_odd_mul hq z⁻¹
    have hprod :
        (∏' n : ℕ, (1 - (q ^ 2) ^ (n + 1))) * TauCeti.qTheta (q ^ 2) (-q * z) =
          (∏' n : ℕ, (1 - q ^ (2 * (n + 1)))) *
            (∏' n : ℕ, (1 + q ^ (2 * n + 1) * z)) *
            (∏' n : ℕ, (1 + q ^ (2 * n + 1) * z⁻¹)) := by
      rw [JacobiTheta.qTheta_sq_neg_mul hq z, hm1.tprod_mul hm2, ← mul_assoc]
      congr 2
      exact tprod_congr fun n ↦ by ring
    rw [hprod] at h
    refine h.congr_fun fun n ↦ ?_
    set tn : ℕ := (n * (n - 1)).toNat / 2
    have htn : (2 * tn : ℤ) + n = ((n ^ 2).toNat : ℤ) := by
      have h2 := (Int.mul_sub_one_nonneg_and_dvd n).2.2
      rw [Int.toNat_of_nonneg (sq_nonneg n)]
      linear_combination h2
    have hsign : (-1 : ℂ) ^ n * (-q * z) ^ n = q ^ n * z ^ n := by
      rw [show (-q * z : ℂ) = (-1 : ℂ) * (q * z) by ring, mul_zpow, ← mul_assoc, ← mul_zpow,
        show (-1 : ℂ) * (-1 : ℂ) = 1 by ring, one_zpow, one_mul, mul_zpow]
    have hqpow : (q ^ 2) ^ tn * q ^ n = q ^ (n ^ 2).toNat := by
      rw [← pow_mul, ← zpow_natCast q (2 * tn), ← zpow_add₀ hq0]
      push_cast
      rw [htn, zpow_natCast]
    symm
    calc (-1 : ℂ) ^ n * (q ^ 2) ^ tn * (-q * z) ^ n
        = (q ^ 2) ^ tn * ((-1 : ℂ) ^ n * (-q * z) ^ n) := by ring
      _ = ((q ^ 2) ^ tn * q ^ n) * z ^ n := by rw [hsign, mul_assoc]
      _ = q ^ (n ^ 2).toNat * z ^ n := by rw [hqpow]

/-- **Square-exponent Jacobi triple product (`tsum` form)**: for $q, z \in \mathbb{C}$ with
$\lVert q \rVert < 1$ and $z \neq 0$,
$\bigl(\prod_{n = 0}^\infty (1 - q^{2(n + 1)})\bigr)
\bigl(\prod_{n = 0}^\infty (1 + q^{2n + 1} z)\bigr)
\bigl(\prod_{n = 0}^\infty (1 + q^{2n + 1} z^{-1})\bigr) =
\sum_{n \in \mathbb{Z}} q^{n^2} z^n$. -/
theorem tprod_sq_jacobi_triple_product {q z : ℂ} (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    (∏' n : ℕ, (1 - q ^ (2 * (n + 1)))) *
        (∏' n : ℕ, (1 + q ^ (2 * n + 1) * z)) * (∏' n : ℕ, (1 + q ^ (2 * n + 1) * z⁻¹)) =
      ∑' n : ℤ, q ^ (n ^ 2).toNat * z ^ n :=
  (hasSum_sq_jacobi_triple_product hq hz).tsum_eq.symm

/-! ### Euler's Pentagonal Number Theorem, Gauss's Triangular Series, and $\theta_3(q)$ -/

/-- **Euler's analytic pentagonal number theorem (`HasSum` form with $n(3n - 1)/2$)**: for every
$q \in \mathbb{C}$ with $\lVert q \rVert < 1$,
$\sum_{n \in \mathbb{Z}} (-1)^n q^{n(3n - 1)/2} = \prod_{n = 0}^\infty (1 - q^{n + 1})$. -/
theorem hasSum_pentagonal_sub {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℤ ↦ (-1 : ℂ) ^ n * q ^ ((n * (3 * n - 1)).toNat / 2))
      (∏' n : ℕ, (1 - q ^ (n + 1))) := by
  rcases eq_or_ne q 0 with rfl | hq0
  · have hprod : (∏' n : ℕ, (1 - (0 : ℂ) ^ (n + 1))) = 1 := by simp
    rw [hprod]
    have h0 : ∀ n : ℤ, n ≠ 0 →
        (-1 : ℂ) ^ n * (0 : ℂ) ^ ((n * (3 * n - 1)).toNat / 2) = 0 := fun n hn ↦ by
      have hge : 2 ≤ n * (3 * n - 1) := by
        rcases lt_or_gt_of_ne hn with h | h <;> nlinarith
      have hne : (n * (3 * n - 1)).toNat / 2 ≠ 0 := by omega
      rw [zero_pow hne, mul_zero]
    simpa using hasSum_single (0 : ℤ) h0
  · have hq3 : ‖q ^ 3‖ < 1 := TauCeti.norm_pow_lt_one hq (by norm_num)
    have h := hasSum_qTheta_jacobi_triple_product hq3 hq0
    rw [mul_comm, TauCeti.qTheta_pow_three_self_mul hq] at h
    refine h.congr_fun fun n ↦ ?_
    rw [mul_assoc]
    congr 1
    set tn : ℕ := (n * (n - 1)).toNat / 2
    set pn : ℕ := (n * (3 * n - 1)).toNat / 2
    have hexp : (3 * tn : ℤ) + n = (pn : ℤ) := by
      have h1 := (Int.mul_sub_one_nonneg_and_dvd n).2.2
      have h2 := (Int.pentagonal_sub_nonneg_and_dvd n).2.2
      have h2eq : (2 : ℤ) * ((3 * tn : ℤ) + n) = (2 : ℤ) * (pn : ℤ) := by
        linear_combination 3 * h1 - h2
      omega
    rw [← pow_mul, ← zpow_natCast q (3 * tn), ← zpow_add₀ hq0]
    push_cast
    rw [hexp, zpow_natCast]

/-- **Euler's analytic pentagonal number theorem (`tsum` form with $n(3n - 1)/2$)**: for every
$q \in \mathbb{C}$ with $\lVert q \rVert < 1$,
$\prod_{n = 0}^\infty (1 - q^{n + 1}) = \sum_{n \in \mathbb{Z}} (-1)^n q^{n(3n - 1)/2}$. -/
theorem tprod_one_sub_pow_eq_tsum_pentagonal_sub {q : ℂ} (hq : ‖q‖ < 1) :
    ∏' n : ℕ, (1 - q ^ (n + 1)) =
      ∑' n : ℤ, (-1 : ℂ) ^ n * q ^ ((n * (3 * n - 1)).toNat / 2) :=
  (hasSum_pentagonal_sub hq).tsum_eq.symm

/-- **Euler's analytic pentagonal number theorem (`HasSum` form with $n(3n + 1)/2$)**: for every
$q \in \mathbb{C}$ with $\lVert q \rVert < 1$,
$\sum_{n \in \mathbb{Z}} (-1)^n q^{n(3n + 1)/2} = \prod_{n = 0}^\infty (1 - q^{n + 1})$. -/
theorem hasSum_pentagonal_add {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℤ ↦ (-1 : ℂ) ^ n * q ^ ((n * (3 * n + 1)).toNat / 2))
      (∏' n : ℕ, (1 - q ^ (n + 1))) := by
  refine ((Equiv.neg ℤ).hasSum_iff.mpr (hasSum_pentagonal_sub hq)).congr_fun fun n ↦ ?_
  simp only [Function.comp_apply, Equiv.neg_apply]
  have hsign : (-1 : ℂ) ^ (-n) = (-1 : ℂ) ^ n := by
    rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]
  have hexp : ((-n) * (3 * (-n) - 1)).toNat / 2 = (n * (3 * n + 1)).toNat / 2 := by
    congr 2
    ring
  rw [hsign, hexp]

/-- **Euler's analytic pentagonal number theorem (`tsum` form with $n(3n + 1)/2$)**: for every
$q \in \mathbb{C}$ with $\lVert q \rVert < 1$,
$\prod_{n = 0}^\infty (1 - q^{n + 1}) = \sum_{n \in \mathbb{Z}} (-1)^n q^{n(3n + 1)/2}$. -/
theorem tprod_one_sub_pow_eq_tsum_pentagonal_add {q : ℂ} (hq : ‖q‖ < 1) :
    ∏' n : ℕ, (1 - q ^ (n + 1)) =
      ∑' n : ℤ, (-1 : ℂ) ^ n * q ^ ((n * (3 * n + 1)).toNat / 2) :=
  (hasSum_pentagonal_add hq).tsum_eq.symm

/-- **Gauss's triangular series identity (`HasSum` form)**: for every $q \in \mathbb{C}$ with
$\lVert q \rVert < 1$,
$\sum_{n = 0}^\infty q^{n(n + 1)/2} = \prod_{m = 0}^\infty (1 + q^{m + 1})(1 - q^{2(m + 1)})$. -/
theorem hasSum_gauss_triangular {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ q ^ (n * (n + 1) / 2))
      (∏' m : ℕ, (1 + q ^ (m + 1)) * (1 - q ^ (2 * (m + 1)))) := by
  have hjtp := hasSum_triangular_jacobi_triple_product hq one_ne_zero
  simp only [inv_one, mul_one, one_zpow] at hjtp
  have hm1 : Multipliable fun m : ℕ ↦ 1 + q ^ (m + 1) := TauCeti.multipliable_one_add_pow hq
  have hq2 : ‖q ^ 2‖ < 1 := TauCeti.norm_pow_lt_one hq two_ne_zero
  have hm2 : Multipliable fun m : ℕ ↦ 1 - q ^ (2 * (m + 1)) :=
    (TauCeti.multipliable_one_sub_pow_mul hq2 1).congr fun m ↦ by ring
  have hprod :
      (1 + (1 : ℂ)) * (∏' m : ℕ, (1 - q ^ (m + 1))) *
          (∏' m : ℕ, (1 + q ^ (m + 1))) * (∏' m : ℕ, (1 + q ^ (m + 1))) =
        2 * ∏' m : ℕ, (1 + q ^ (m + 1)) * (1 - q ^ (2 * (m + 1))) := by
    have heuler := TauCeti.tprod_one_add_pow_mul_tprod_one_sub_pow hq
    have hpow2 : (∏' m : ℕ, (1 - (q ^ 2) ^ (m + 1))) = ∏' m : ℕ, (1 - q ^ (2 * (m + 1))) :=
      tprod_congr fun m ↦ by ring
    rw [hpow2] at heuler
    calc (1 + (1 : ℂ)) * (∏' m : ℕ, (1 - q ^ (m + 1))) *
            (∏' m : ℕ, (1 + q ^ (m + 1))) * (∏' m : ℕ, (1 + q ^ (m + 1)))
        = 2 * ((∏' m : ℕ, (1 + q ^ (m + 1))) *
            ((∏' m : ℕ, (1 + q ^ (m + 1))) * ∏' m : ℕ, (1 - q ^ (m + 1)))) := by ring
      _ = 2 * ((∏' m : ℕ, (1 + q ^ (m + 1))) * ∏' m : ℕ, (1 - q ^ (2 * (m + 1)))) := by
          rw [heuler]
      _ = 2 * ∏' m : ℕ, (1 + q ^ (m + 1)) * (1 - q ^ (2 * (m + 1))) := by
          rw [hm1.tprod_mul hm2]
  rw [hprod] at hjtp
  have hpair := hjtp.nat_add_neg_add_one
  have h2sum : HasSum (fun n : ℕ ↦ (2 : ℂ) * q ^ (n * (n + 1) / 2))
      (2 * ∏' m : ℕ, (1 + q ^ (m + 1)) * (1 - q ^ (2 * (m + 1)))) := by
    refine hpair.congr_fun fun n ↦ ?_
    have hpos : (((n : ℤ) * ((n : ℤ) + 1)).toNat / 2) = n * (n + 1) / 2 := by
      norm_cast
    have hneg : ((-((n : ℤ) + 1) * (-((n : ℤ) + 1) + 1)).toNat / 2) =
        n * (n + 1) / 2 := by
      have : -((n : ℤ) + 1) * (-((n : ℤ) + 1) + 1) = (n : ℤ) * ((n : ℤ) + 1) := by ring
      rw [this, hpos]
    rw [hpos, hneg]
    ring
  exact (hasSum_mul_left_iff two_ne_zero).mp h2sum

/-- **Gauss's triangular series identity (`tsum` form)**: for every $q \in \mathbb{C}$ with
$\lVert q \rVert < 1$,
$\prod_{m = 0}^\infty (1 + q^{m + 1})(1 - q^{2(m + 1)}) = \sum_{n = 0}^\infty q^{n(n + 1)/2}$. -/
theorem tprod_gauss_triangular {q : ℂ} (hq : ‖q‖ < 1) :
    ∏' m : ℕ, (1 + q ^ (m + 1)) * (1 - q ^ (2 * (m + 1))) =
      ∑' n : ℕ, q ^ (n * (n + 1) / 2) :=
  (hasSum_gauss_triangular hq).tsum_eq.symm

/-- **One-variable theta product (`HasSum` form)**: for every $q \in \mathbb{C}$ with
$\lVert q \rVert < 1$,
$\sum_{n \in \mathbb{Z}} q^{n^2} =
\bigl(\prod_{n = 0}^\infty (1 - q^{2(n + 1)})\bigr)
\bigl(\prod_{n = 0}^\infty (1 + q^{2n + 1})^2\bigr)$. -/
theorem hasSum_pow_sq_int {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℤ ↦ q ^ (n ^ 2).toNat)
      ((∏' n : ℕ, (1 - q ^ (2 * (n + 1)))) * ∏' n : ℕ, (1 + q ^ (2 * n + 1)) ^ 2) := by
  have h := hasSum_sq_jacobi_triple_product hq one_ne_zero
  simp only [inv_one, mul_one, one_zpow] at h
  have hm : Multipliable fun n : ℕ ↦ 1 + q ^ (2 * n + 1) :=
    TauCeti.multipliable_one_add_pow_odd hq
  rwa [mul_assoc, ← hm.tprod_mul hm, show (fun n : ℕ ↦ (1 + q ^ (2 * n + 1)) *
    (1 + q ^ (2 * n + 1))) = fun n : ℕ ↦ (1 + q ^ (2 * n + 1)) ^ 2 from funext fun _ ↦ (sq _).symm]
    at h

/-- **One-variable theta product (`tsum` form)**: for every $q \in \mathbb{C}$ with
$\lVert q \rVert < 1$,
$\sum_{n \in \mathbb{Z}} q^{n^2} =
\bigl(\prod_{n = 0}^\infty (1 - q^{2(n + 1)})\bigr)
\bigl(\prod_{n = 0}^\infty (1 + q^{2n + 1})^2\bigr)$. -/
theorem tsum_pow_sq_int_eq_tprod {q : ℂ} (hq : ‖q‖ < 1) :
    ∑' n : ℤ, q ^ (n ^ 2).toNat =
      (∏' n : ℕ, (1 - q ^ (2 * (n + 1)))) * ∏' n : ℕ, (1 + q ^ (2 * n + 1)) ^ 2 :=
  (hasSum_pow_sq_int hq).tsum_eq

end Complex

/-! ### Special Values and Boundary Divergence -/

namespace JacobiTheta

/-- Evaluation of Jacobi's derivative formula at $\tau = i$:
$\theta'(-(1 + i)/2, i) = -2\pi i \bigl(\prod_{n = 0}^\infty (1 - e^{-2\pi(n + 1)})\bigr)^3$. -/
theorem jacobiTheta₂'_neg_one_add_I_div_two_eq :
    jacobiTheta₂' (-(1 + Complex.I) / 2) Complex.I =
      -(2 * π * Complex.I) * (∏' n : ℕ, (1 - cexp (-(2 * π)) ^ (n + 1))) ^ 3 := by
  rw [jacobiTheta₂'_neg_one_add_div_two_eq (by simp)]
  have hexp : (2 : ℂ) * π * Complex.I * Complex.I = -(2 * π) := by
    calc (2 : ℂ) * π * Complex.I * Complex.I
        = (2 : ℂ) * π * Complex.I ^ 2 := by ring
      _ = -(2 * π) := by rw [Complex.I_sq]; ring
  rw [hexp]

end JacobiTheta

namespace Complex

/-- Nonvanishing of Euler's pentagonal series at $q = 1 / 2 \in \mathbb{C}$:
$\sum_{n \in \mathbb{Z}} (-1)^n (1/2)^{n(3n + 1)/2} \neq 0$. -/
theorem tsum_pentagonal_add_one_half_ne_zero :
    (∑' n : ℤ, (-1 : ℂ) ^ n * (1 / 2 : ℂ) ^ ((n * (3 * n + 1)).toNat / 2)) ≠ 0 := by
  have hq : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  rw [← tprod_one_sub_pow_eq_tsum_pentagonal_add hq]
  exact TauCeti.tprod_one_sub_pow_ne_zero hq

/-- Nonvanishing of the square-exponent Jacobi triple product at $q = 1 / 2$ and $z = 1 / 3$:
$\sum_{n \in \mathbb{Z}} (1/2)^{n^2} (1/3)^n \neq 0$. -/
theorem tsum_sq_jacobi_triple_product_one_half_one_third_ne_zero :
    (∑' n : ℤ, (1 / 2 : ℂ) ^ (n ^ 2).toNat * (1 / 3 : ℂ) ^ n) ≠ 0 := by
  have hq : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hq2 : ‖(1 / 4 : ℂ)‖ < 1 := by norm_num
  rw [← tprod_sq_jacobi_triple_product hq (by norm_num : (1 / 3 : ℂ) ≠ 0)]
  have h1 : (∏' n : ℕ, (1 - (1 / 2 : ℂ) ^ (2 * (n + 1)))) ≠ 0 := by
    have heq : (∏' n : ℕ, (1 - (1 / 2 : ℂ) ^ (2 * (n + 1)))) =
        ∏' n : ℕ, (1 - (1 / 4 : ℂ) ^ (n + 1)) := by
      refine tprod_congr fun n ↦ ?_
      rw [pow_mul]
      norm_num
    rw [heq]
    exact TauCeti.tprod_one_sub_pow_ne_zero hq2
  have h2 : (∏' n : ℕ, (1 + (1 / 2 : ℂ) ^ (2 * n + 1) * (1 / 3))) ≠ 0 := by
    have heq : (∏' n : ℕ, (1 + (1 / 2 : ℂ) ^ (2 * n + 1) * (1 / 3))) =
        ∏' n : ℕ, (1 - (1 / 4 : ℂ) ^ (n + 1) * (-2 / 3)) := by
      refine tprod_congr fun n ↦ ?_
      rw [pow_add, pow_mul]
      norm_num
      ring
    rw [heq]
    refine TauCeti.tprod_one_sub_pow_mul_ne_zero hq2 fun n h0 ↦ ?_
    have hnorm : ‖(1 / 4 : ℂ) ^ (n + 1) * (-2 / 3)‖ < 1 := by
      rw [norm_mul, norm_pow]
      have hp : ‖(1 / 4 : ℂ)‖ ^ (n + 1) ≤ 1 := pow_le_one₀ (norm_nonneg _) hq2.le
      have hw : ‖(-2 / 3 : ℂ)‖ < 1 := by norm_num
      nlinarith [norm_nonneg (-2 / 3 : ℂ)]
    have heq1 : (1 / 4 : ℂ) ^ (n + 1) * (-2 / 3) = 1 := (sub_eq_zero.mp h0).symm
    rw [heq1, norm_one] at hnorm
    exact lt_irrefl 1 hnorm
  have h3 : (∏' n : ℕ, (1 + (1 / 2 : ℂ) ^ (2 * n + 1) * (1 / 3 : ℂ)⁻¹)) ≠ 0 := by
    have heq : (∏' n : ℕ, (1 + (1 / 2 : ℂ) ^ (2 * n + 1) * (1 / 3 : ℂ)⁻¹)) =
        ∏' n : ℕ, (1 - (1 / 4 : ℂ) ^ (n + 1) * (-6)) := by
      refine tprod_congr fun n ↦ ?_
      rw [pow_add, pow_mul]
      norm_num
      ring
    rw [heq]
    refine TauCeti.tprod_one_sub_pow_mul_ne_zero hq2 fun n h0 ↦ ?_
    have hre := congrArg Complex.re (sub_eq_zero.mp h0)
    have hpow_re : ((1 / 4 : ℂ) ^ (n + 1) * (-6)).re ≤ 0 := by
      have hcast : (1 / 4 : ℂ) ^ (n + 1) * (-6) = (((1 / 4 : ℝ) ^ (n + 1) * (-6) : ℝ) : ℂ) := by
        push_cast
        ring
      rw [hcast, ofReal_re]
      have hp : 0 ≤ (1 / 4 : ℝ) ^ (n + 1) := by positivity
      linarith
    rw [one_re] at hre
    linarith
  exact mul_ne_zero (mul_ne_zero h1 h2) h3

/-- At $q = 1$ ($\lVert q \rVert = 1$), the bilateral pentagonal series in Euler's pentagonal
number theorem is not summable. -/
theorem not_summable_pentagonal_add_one :
    ¬ Summable (fun n : ℤ ↦ (-1 : ℂ) ^ n * (1 : ℂ) ^ ((n * (3 * n + 1)).toNat / 2)) := by
  intro hsum
  have hnat : Summable (fun k : ℕ ↦ (-1 : ℂ) ^ (k : ℤ) *
      (1 : ℂ) ^ (((k : ℤ) * (3 * (k : ℤ) + 1)).toNat / 2)) :=
    hsum.comp_injective fun _ _ h ↦ Int.ofNat_inj.mp h
  have htend := hnat.tendsto_atTop_zero.norm
  have hnorm : (fun k : ℕ ↦ ‖(-1 : ℂ) ^ (k : ℤ) *
      (1 : ℂ) ^ (((k : ℤ) * (3 * (k : ℤ) + 1)).toNat / 2)‖) = fun _ ↦ (1 : ℝ) := by
    ext k
    simp
  rw [hnorm, norm_zero] at htend
  exact one_ne_zero (tendsto_nhds_unique htend tendsto_const_nhds).symm

/-- At $q = 1$ ($\lVert q \rVert = 1$), Gauss's triangular series
$\sum_{n = 0}^\infty q^{n(n + 1)/2}$ is not summable. -/
theorem not_summable_gauss_triangular_one :
    ¬ Summable (fun n : ℕ ↦ (1 : ℂ) ^ (n * (n + 1) / 2)) := by
  simp [summable_const_iff]

end Complex

end
