module

public import PaperLib.NumberTheory.Padics.DigitPeriodicity
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# $p$-Adic Digit Truncation Fractions, Torus Orbits, and Finite-Level Weyl Orthogonality

This module develops the real and toroidal arithmetic of canonical $p$-adic truncation fractions
and finite-level Weyl exponential sums underlying the equidistribution of $p$-adic digit shifts on
$(\mathbb{R}/\mathbb{Z})^d$, grounded in B. Ferrero and L. C. Washington (*Ann. of Math.* (2)
**109** (1979), 377--395, \S 2), L. C. Washington (*Introduction to Cyclotomic Fields*, 2nd ed.,
GTM 83, Springer, 1997, \S 7.5, pp. 131--133), H. Weyl (*Math. Ann.* **77** (1916), 313--352), and
L. Kuipers and H. Niederreiter (*Uniform Distribution of Sequences*, Wiley-Interscience, 1974).

## Main declarations

* `padicFrac`, `padicTailFrac`, `padicTorusOrbit`: canonical $p$-adic truncation fraction
  $s_{n+1}(\alpha)/p^{n+1} \in [0, 1)$, reverse-digit tail fraction $s_n(\alpha)/p^n \in [0, 1)$,
  and $d$-dimensional torus orbit in `UnitAddTorus d`.
* `padicFrac_eq_tail_add_digit`, `padicFrac_mem_Ico_digit`, `natFloor_mul_padicFrac`,
  `digit_eq_and_abs_padicTailFrac_sub_lt_of_mem_image_Ioo`, `padicFrac_coe_mem_image_Ioo_iff`:
  base-$p$ shift recurrence, floor digit recovery, and Washington's simultaneous digit-and-tail
  window extraction on $\mathbb{R}/\mathbb{Z}$.
* `padicFrac_sum_zsmul_coe_addCircle`, `mFourier_padicTorusOrbit_eq_fourier_sum`,
  `nat_div_appr_eq_of_padicFrac_mem_sector`, `appr_natCast_mul_zmod_eq_of_padicFrac_mem_sector`,
  `sector_floor_and_zmod_appr_of_padicFrac_mem_sector`: exact mod-$1$ $\mathbb{Z}$-linearity on
  `AddCircle (1 : ℝ)`, reduction of $d$-dimensional Fourier characters to $1$-dimensional $p$-adic
  combinations, and the Ferrero--Washington sector floor and `ZMod M` residue congruence.
* `padicFrac_mul_coe_addCircle_of_toZModPow_eq`, `padicLevelWeylAvg`,
  `sum_norm_sq_tail_fourier_appr_eq`, `mean_sq_fourier_appr_le`,
  `mean_sq_padicLevelWeylAvg_le`, `tendsto_mean_sq_padicLevelWeylAvg_zero`: residue-class
  invariance modulo $p^L$, exact tail character orthogonality on `ZMod (p ^ L)`, and the
  finite-level $L^2$ Weyl mean-square bound $(2 v_p(\gamma)^2 + 2(N+1))/(N+1)^2$.
* `padicFrac_zero`, `padicFrac_one`, `padicFrac_neg_one`, `padicFrac_lacunaryTriangular_one`,
  `exists_irrational_digit_tail_window_witness`, `exists_sector_floor_crt_witness`,
  `exists_pos_valuation_weyl_mean_sq_witness`, `mean_sq_fourier_appr_zero_eq_one`,
  `mean_sq_fourier_appr_zero_gt_bound`, `sector_floor_upper_endpoint_ne`: explicit evaluations,
  joint non-vacuity witnesses, and sharpness theorems for $\gamma \neq 0$ and open sectors.
-/

@[expose] public section

open Filter Topology

namespace Iwasawa.WeylTorusEquidistribution

/-! ### 1. $p$-Adic Truncation Fractions, Torus Orbits, and Digit-Tail Window Extraction -/
section TruncationFractions

/-- The $(n + 1)$-st $p$-adic truncation fraction $s_{n+1}(\alpha) / p^{n+1} \in [0, 1)$ of a
$p$-adic integer $\alpha \in \mathbb{Z}_p$, representing the fractional part of $p^{-n-1} \alpha$
governing the torus orbit of $p$-adic digit shifts. -/
noncomputable def padicFrac (p : ℕ) [Fact p.Prime] (α : ℤ_[p]) (n : ℕ) : ℝ :=
  (α.appr (n + 1) : ℝ) / ((p : ℝ) ^ (n + 1))

/-- Definitional unfolding of `padicFrac`. -/
theorem padicFrac_def (p : ℕ) [Fact p.Prime] (α : ℤ_[p]) (n : ℕ) :
    padicFrac p α n = (α.appr (n + 1) : ℝ) / ((p : ℝ) ^ (n + 1)) := rfl

/-- The $n$-th $p$-adic tail fraction $s_n(\alpha) / p^n \in [0, 1)$ recording the reverse base-$p$
rational value $0.d_{n-1}(\alpha)\dots d_0(\alpha)_p$ of the first $n$ canonical digits of
$\alpha \in \mathbb{Z}_p$. -/
noncomputable def padicTailFrac (p : ℕ) [Fact p.Prime] (α : ℤ_[p]) (n : ℕ) : ℝ :=
  (α.appr n : ℝ) / ((p : ℝ) ^ n)

/-- Definitional unfolding of `padicTailFrac`. -/
theorem padicTailFrac_def (p : ℕ) [Fact p.Prime] (α : ℤ_[p]) (n : ℕ) :
    padicTailFrac p α n = (α.appr n : ℝ) / ((p : ℝ) ^ n) := rfl

/-- The $d$-dimensional torus orbit $n \mapsto (s_{n+1}(\alpha_i) / p^{n+1} \bmod 1)_{i \in d}$ in
`UnitAddTorus d = (d → AddCircle (1 : ℝ))` attached to a family $\alpha : d \to \mathbb{Z}_p$. -/
noncomputable def padicTorusOrbit (p : ℕ) [Fact p.Prime] {d : Type*} (α : d → ℤ_[p])
    (n : ℕ) : UnitAddTorus d :=
  fun i ↦ (padicFrac p (α i) n : AddCircle (1 : ℝ))

/-- Definitional unfolding of `padicTorusOrbit`. -/
theorem padicTorusOrbit_def (p : ℕ) [Fact p.Prime] {d : Type*} (α : d → ℤ_[p]) (n : ℕ) :
    padicTorusOrbit p α n = fun i ↦ (padicFrac p (α i) n : AddCircle (1 : ℝ)) := rfl

/-- Coordinatewise evaluation of `padicTorusOrbit`. -/
@[scoped simp]
theorem padicTorusOrbit_apply (p : ℕ) [Fact p.Prime] {d : Type*} (α : d → ℤ_[p]) (n : ℕ) (i : d) :
    padicTorusOrbit p α n i = (padicFrac p (α i) n : AddCircle (1 : ℝ)) := rfl

/-- At index $n = 0$, the tail fraction `padicTailFrac p α 0` vanishes. -/
@[scoped simp]
theorem padicTailFrac_zero_right (p : ℕ) [Fact p.Prime] (α : ℤ_[p]) :
    padicTailFrac p α 0 = 0 := by simp [padicTailFrac]

/-- Shifting the index of `padicTailFrac` by $1$ recovers `padicFrac`. -/
@[scoped simp]
theorem padicTailFrac_succ (p : ℕ) [Fact p.Prime] (α : ℤ_[p]) (n : ℕ) :
    padicTailFrac p α (n + 1) = padicFrac p α n := rfl

/-- Every $p$-adic tail fraction `padicTailFrac p α n` is nonnegative. -/
theorem padicTailFrac_nonneg (p : ℕ) [Fact p.Prime] (α : ℤ_[p]) (n : ℕ) :
    0 ≤ padicTailFrac p α n := by
  rw [padicTailFrac]
  positivity

/-- Every $p$-adic tail fraction `padicTailFrac p α n` is strictly less than $1$. -/
theorem padicTailFrac_lt_one (p : ℕ) [Fact p.Prime] (α : ℤ_[p]) (n : ℕ) :
    padicTailFrac p α n < 1 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) n
  rw [padicTailFrac, div_lt_one hp_pos]
  exact_mod_cast α.appr_lt n

/-- Every $p$-adic tail fraction `padicTailFrac p α n` lies in $[0, 1)$. -/
theorem padicTailFrac_mem_Ico (p : ℕ) [Fact p.Prime] (α : ℤ_[p]) (n : ℕ) :
    padicTailFrac p α n ∈ Set.Ico (0 : ℝ) 1 :=
  ⟨padicTailFrac_nonneg p α n, padicTailFrac_lt_one p α n⟩

/-- Every $p$-adic truncation fraction `padicFrac p α n` is nonnegative. -/
theorem padicFrac_nonneg (p : ℕ) [Fact p.Prime] (α : ℤ_[p]) (n : ℕ) : 0 ≤ padicFrac p α n :=
  padicTailFrac_nonneg p α (n + 1)

/-- Every $p$-adic truncation fraction `padicFrac p α n` is strictly less than $1$. -/
theorem padicFrac_lt_one (p : ℕ) [Fact p.Prime] (α : ℤ_[p]) (n : ℕ) : padicFrac p α n < 1 :=
  padicTailFrac_lt_one p α (n + 1)

/-- Every $p$-adic truncation fraction `padicFrac p α n` lies in $[0, 1)$. -/
theorem padicFrac_mem_Ico (p : ℕ) [Fact p.Prime] (α : ℤ_[p]) (n : ℕ) :
    padicFrac p α n ∈ Set.Ico (0 : ℝ) 1 :=
  ⟨padicFrac_nonneg p α n, padicFrac_lt_one p α n⟩

/-- Multiplying `padicFrac p α n` by $p$ decomposes it as the sum of `padicTailFrac p α n` and the
$n$-th canonical base-$p$ digit $d_n(\alpha)$. -/
theorem mul_padicFrac_eq_tail_add_digit (p : ℕ) [Fact p.Prime] (α : ℤ_[p]) (n : ℕ) :
    (p : ℝ) * padicFrac p α n = padicTailFrac p α n + (α.digit n : ℝ) := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hpn0 : (p : ℝ) ^ n ≠ 0 := pow_ne_zero n hp0
  rw [padicFrac, padicTailFrac, PadicInt.appr_succ_eq_add_digit_mul_pow, pow_succ]
  push_cast
  field_simp

/-- Exact base-$p$ recurrence relating `padicFrac`, `padicTailFrac`, and `PadicInt.digit`:
$s_{n+1}(\alpha) / p^{n+1} = (s_n(\alpha) / p^n + d_n(\alpha)) / p$. -/
theorem padicFrac_eq_tail_add_digit (p : ℕ) [Fact p.Prime] (α : ℤ_[p]) (n : ℕ) :
    padicFrac p α n = (padicTailFrac p α n + (α.digit n : ℝ)) / (p : ℝ) := by
  rw [eq_div_iff (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero), mul_comm]
  exact mul_padicFrac_eq_tail_add_digit p α n

/-- The fraction `padicFrac p α n` lies in $[d_n(\alpha)/p, (d_n(\alpha) + 1)/p)$. -/
theorem padicFrac_mem_Ico_digit (p : ℕ) [Fact p.Prime] (α : ℤ_[p]) (n : ℕ) :
    (α.digit n : ℝ) / (p : ℝ) ≤ padicFrac p α n ∧
      padicFrac p α n < ((α.digit n : ℝ) + 1) / (p : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hlo : 0 ≤ padicTailFrac p α n := padicTailFrac_nonneg p α n
  have hhi : padicTailFrac p α n < 1 := padicTailFrac_lt_one p α n
  rw [padicFrac_eq_tail_add_digit]
  exact ⟨div_le_div_of_nonneg_right (by linarith) hp_pos.le,
    div_lt_div_of_pos_right (by linarith) hp_pos⟩

/-- The natural-number floor $\lfloor p \cdot \mathrm{padicFrac}(p, \alpha, n) \rfloor_+$ recovers
the $n$-th canonical base-$p$ digit $d_n(\alpha)$. -/
@[scoped simp]
theorem natFloor_mul_padicFrac (p : ℕ) [Fact p.Prime] (α : ℤ_[p]) (n : ℕ) :
    ⌊(p : ℝ) * padicFrac p α n⌋₊ = α.digit n := by
  have hmul_nonneg : 0 ≤ (p : ℝ) * padicFrac p α n :=
    mul_nonneg (Nat.cast_nonneg p) (padicFrac_nonneg p α n)
  rw [Nat.floor_eq_iff hmul_nonneg, mul_padicFrac_eq_tail_add_digit]
  have hlo : 0 ≤ padicTailFrac p α n := padicTailFrac_nonneg p α n
  have hhi : padicTailFrac p α n < 1 := padicTailFrac_lt_one p α n
  exact ⟨by linarith, by linarith⟩

/-- The integer floor $\lfloor p \cdot \mathrm{padicFrac}(p, \alpha, n) \rfloor$ equals
$(d_n(\alpha) : \mathbb{Z})$. -/
@[scoped simp]
theorem intFloor_mul_padicFrac (p : ℕ) [Fact p.Prime] (α : ℤ_[p]) (n : ℕ) :
    ⌊(p : ℝ) * padicFrac p α n⌋ = (α.digit n : ℤ) := by
  rw [Int.floor_eq_iff, mul_padicFrac_eq_tail_add_digit]
  push_cast
  have hlo : 0 ≤ padicTailFrac p α n := padicTailFrac_nonneg p α n
  have hhi : padicTailFrac p α n < 1 := padicTailFrac_lt_one p α n
  exact ⟨by linarith, by linarith⟩

/-- The fractional part of $p \cdot \mathrm{padicFrac}(p, \alpha, n)$ equals
`padicTailFrac p α n`. -/
@[scoped simp]
theorem fract_mul_padicFrac (p : ℕ) [Fact p.Prime] (α : ℤ_[p]) (n : ℕ) :
    Int.fract ((p : ℝ) * padicFrac p α n) = padicTailFrac p α n := by
  rw [Int.fract, intFloor_mul_padicFrac, mul_padicFrac_eq_tail_add_digit]
  push_cast
  ring

private lemma eq_of_padicFrac_coe_eq_coe_of_mem_Ico {p : ℕ} [Fact p.Prime] {α : ℤ_[p]} {n : ℕ}
    {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1)
    (heq : (y : AddCircle (1 : ℝ)) = (padicFrac p α n : AddCircle (1 : ℝ))) :
    padicFrac p α n = y := by
  have h1 : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have hy_mem : y ∈ Set.Ico (0 : ℝ) (0 + 1) := by
    rw [zero_add]
    exact ⟨hy0, hy1⟩
  have hf_mem : padicFrac p α n ∈ Set.Ico (0 : ℝ) (0 + 1) := by
    rw [zero_add]
    exact padicFrac_mem_Ico p α n
  exact ((AddCircle.coe_eq_coe_iff_of_mem_Ico hy_mem hf_mem).mp heq).symm

/-- **Simultaneous digit-and-tail window extraction** (Washington, GTM 83, Theorem 7.13): if
$c < p$, $t \in (0, 1)$, $\varepsilon > 0$, $t - \varepsilon > 0$, $t + \varepsilon < 1$, and the
coset of `padicFrac p α n` in $\mathbb{R}/\mathbb{Z}$ lies in the projected open interval
$((c + t - \varepsilon)/p, (c + t + \varepsilon)/p) \bmod 1$, then $d_n(\alpha) = c$ and
$|\mathrm{padicTailFrac}(p, \alpha, n) - t| < \varepsilon$. -/
theorem digit_eq_and_abs_padicTailFrac_sub_lt_of_mem_image_Ioo (p : ℕ) [Fact p.Prime]
    (α : ℤ_[p]) (n c : ℕ) (t ε : ℝ) (hc : c < p) (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε)
    (ht_lo : 0 < t - ε) (ht_hi : t + ε < 1)
    (hmem : (padicFrac p α n : AddCircle (1 : ℝ)) ∈
      QuotientAddGroup.mk '' Set.Ioo (((c : ℝ) + t - ε) / (p : ℝ))
        (((c : ℝ) + t + ε) / (p : ℝ))) :
    α.digit n = c ∧ |padicTailFrac p α n - t| < ε := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hc_nonneg : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
  have hc_le : (c : ℝ) + 1 ≤ (p : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt hc
  have htε_pos : 0 < t + ε := add_pos ht.1 hε
  obtain ⟨y, hy_Ioo, hy_coe⟩ := hmem
  have hy0 : 0 ≤ y := by
    have hlo_pos : 0 < ((c : ℝ) + t - ε) / (p : ℝ) :=
      div_pos (by linarith) hp_pos
    linarith [hy_Ioo.1, htε_pos]
  have hy1 : y < 1 := by
    have hhi_lt : ((c : ℝ) + t + ε) / (p : ℝ) < 1 := by
      rw [div_lt_one hp_pos]
      linarith
    linarith [hy_Ioo.2]
  have hfy : padicFrac p α n = y :=
    eq_of_padicFrac_coe_eq_coe_of_mem_Ico hy0 hy1 hy_coe
  have hmul_lo : (c : ℝ) + t - ε < (p : ℝ) * padicFrac p α n := by
    rw [hfy, mul_comm, ← div_lt_iff₀ hp_pos]
    exact hy_Ioo.1
  have hmul_hi : (p : ℝ) * padicFrac p α n < (c : ℝ) + t + ε := by
    rw [hfy, mul_comm, ← lt_div_iff₀ hp_pos]
    exact hy_Ioo.2
  have hc_floor : ⌊(p : ℝ) * padicFrac p α n⌋₊ = c := by
    have hnn : 0 ≤ (p : ℝ) * padicFrac p α n :=
      mul_nonneg hp_pos.le (padicFrac_nonneg p α n)
    rw [Nat.floor_eq_iff hnn]
    exact ⟨by linarith, by linarith⟩
  have hdig : α.digit n = c := by
    rw [← natFloor_mul_padicFrac p α n]
    exact hc_floor
  refine ⟨hdig, ?_⟩
  rw [mul_padicFrac_eq_tail_add_digit, hdig] at hmul_lo hmul_hi
  rw [abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Converse window inclusion: if $d_n(\alpha) = c$ and
$|\mathrm{padicTailFrac}(p, \alpha, n) - t| < \varepsilon$, then the coset of `padicFrac p α n` in
$\mathbb{R}/\mathbb{Z}$ belongs to the projected open interval
$((c + t - \varepsilon)/p, (c + t + \varepsilon)/p) \bmod 1$. -/
theorem mem_image_Ioo_of_digit_eq_of_abs_padicTailFrac_sub_lt (p : ℕ) [Fact p.Prime]
    (α : ℤ_[p]) (n c : ℕ) (t ε : ℝ) (hdig : α.digit n = c)
    (htail : |padicTailFrac p α n - t| < ε) :
    (padicFrac p α n : AddCircle (1 : ℝ)) ∈
      QuotientAddGroup.mk '' Set.Ioo (((c : ℝ) + t - ε) / (p : ℝ))
        (((c : ℝ) + t + ε) / (p : ℝ)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  obtain ⟨h1, h2⟩ := abs_lt.mp htail
  refine ⟨padicFrac p α n, ?_, rfl⟩
  rw [padicFrac_eq_tail_add_digit, hdig]
  exact ⟨div_lt_div_of_pos_right (by linarith) hp_pos,
    div_lt_div_of_pos_right (by linarith) hp_pos⟩

/-- Exact equivalence between torus membership in the open digit-tail window
$((c + t - \varepsilon)/p, (c + t + \varepsilon)/p) \bmod 1$ and the simultaneous conditions
$d_n(\alpha) = c$ and $|\mathrm{padicTailFrac}(p, \alpha, n) - t| < \varepsilon$. -/
theorem padicFrac_coe_mem_image_Ioo_iff (p : ℕ) [Fact p.Prime]
    (α : ℤ_[p]) (n c : ℕ) (t ε : ℝ) (hc : c < p) (ht_lo : 0 < t - ε) (ht_hi : t + ε < 1) :
    (padicFrac p α n : AddCircle (1 : ℝ)) ∈
      QuotientAddGroup.mk '' Set.Ioo (((c : ℝ) + t - ε) / (p : ℝ))
        (((c : ℝ) + t + ε) / (p : ℝ)) ↔
      α.digit n = c ∧ |padicTailFrac p α n - t| < ε := by
  refine ⟨fun hmem ↦ ?_, fun ⟨hdig, htail⟩ ↦
    mem_image_Ioo_of_digit_eq_of_abs_padicTailFrac_sub_lt p α n c t ε hdig htail⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  rcases hmem with ⟨y, hy_Ioo, hy_coe⟩
  have hlt_num : (c : ℝ) + t - ε < (c : ℝ) + t + ε := by
    have hlt_div : ((c : ℝ) + t - ε) / (p : ℝ) < ((c : ℝ) + t + ε) / (p : ℝ) :=
      hy_Ioo.1.trans hy_Ioo.2
    exact (div_lt_div_iff_of_pos_right hp_pos).mp hlt_div
  have hε : 0 < ε := by linarith
  have ht : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  exact digit_eq_and_abs_padicTailFrac_sub_lt_of_mem_image_Ioo
    p α n c t ε hc ht hε ht_lo ht_hi ⟨y, hy_Ioo, hy_coe⟩

end TruncationFractions

/-! ### 2. Mod-$1$ $\mathbb{Z}$-Linearity, Torus Characters, and Sector Floor Arithmetic -/
section ModOneLinearityAndSectors

/-- Identification of `(padicFrac p α n : AddCircle (1 : ℝ))` with the composite group
homomorphism `ZMod.toAddCircle (PadicInt.toZModPow (n + 1) α)`. -/
theorem toAddCircle_toZModPow_succ (p : ℕ) [Fact p.Prime] (α : ℤ_[p]) (n : ℕ) :
    ZMod.toAddCircle (PadicInt.toZModPow (n + 1) α) = (padicFrac p α n : AddCircle (1 : ℝ)) := by
  rw [ZMod.toAddCircle_apply, PadicInt.val_toZModPow_eq_appr, Nat.cast_pow, padicFrac]

/-- Mod-$1$ additivity of $p$-adic truncation fractions on `AddCircle (1 : ℝ)`. -/
theorem padicFrac_add_coe_addCircle (p : ℕ) [Fact p.Prime] (α β : ℤ_[p]) (n : ℕ) :
    (padicFrac p (α + β) n : AddCircle (1 : ℝ)) =
      (padicFrac p α n : AddCircle (1 : ℝ)) + (padicFrac p β n : AddCircle (1 : ℝ)) := by
  rw [← toAddCircle_toZModPow_succ, map_add, map_add,
    toAddCircle_toZModPow_succ, toAddCircle_toZModPow_succ]

/-- Mod-$1$ negation law for $p$-adic truncation fractions on `AddCircle (1 : ℝ)`. -/
theorem padicFrac_neg_coe_addCircle (p : ℕ) [Fact p.Prime] (α : ℤ_[p]) (n : ℕ) :
    (padicFrac p (-α) n : AddCircle (1 : ℝ)) = -(padicFrac p α n : AddCircle (1 : ℝ)) := by
  rw [← toAddCircle_toZModPow_succ, map_neg, map_neg, toAddCircle_toZModPow_succ]

/-- Mod-$1$ $\mathbb{Z}$-scalar linearity for $p$-adic truncation fractions on
`AddCircle (1 : ℝ)`. -/
theorem padicFrac_zsmul_coe_addCircle (p : ℕ) [Fact p.Prime] (k : ℤ) (α : ℤ_[p]) (n : ℕ) :
    (padicFrac p (k • α) n : AddCircle (1 : ℝ)) =
      k • (padicFrac p α n : AddCircle (1 : ℝ)) := by
  rw [← toAddCircle_toZModPow_succ, map_zsmul, map_zsmul, toAddCircle_toZModPow_succ]

/-- **Mod-$1$ $\mathbb{Z}$-linear combination identity**: for any finite index type $\iota$,
weights $v : \iota \to \mathbb{Z}$, and tuple $\beta : \iota \to \mathbb{Z}_p$, the
$\mathbb{Z}$-linear combination of torus cosets `(padicFrac p (β j) n : AddCircle (1 : ℝ))`
equals the torus coset of `padicFrac p (∑ j, v j • β j) n`. -/
theorem padicFrac_sum_zsmul_coe_addCircle (p : ℕ) [Fact p.Prime] {ι : Type*} [Fintype ι]
    (v : ι → ℤ) (β : ι → ℤ_[p]) (n : ℕ) :
    ∑ j, v j • (padicFrac p (β j) n : AddCircle (1 : ℝ)) =
      (padicFrac p (∑ j, v j • β j) n : AddCircle (1 : ℝ)) := by
  rw [← toAddCircle_toZModPow_succ, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_zsmul, map_zsmul, toAddCircle_toZModPow_succ]

/-- Additivity of `padicTorusOrbit` in the tuple $\alpha : d \to \mathbb{Z}_p$. -/
theorem padicTorusOrbit_add (p : ℕ) [Fact p.Prime] {d : Type*} (α β : d → ℤ_[p]) (n : ℕ) :
    padicTorusOrbit p (α + β) n = padicTorusOrbit p α n + padicTorusOrbit p β n := by
  ext i
  exact padicFrac_add_coe_addCircle p (α i) (β i) n

/-- $\mathbb{Z}$-scalar linearity of `padicTorusOrbit` in the tuple
$\alpha : d \to \mathbb{Z}_p$. -/
theorem padicTorusOrbit_zsmul (p : ℕ) [Fact p.Prime] {d : Type*} (k : ℤ) (α : d → ℤ_[p])
    (n : ℕ) :
    padicTorusOrbit p (k • α) n = k • padicTorusOrbit p α n := by
  ext i
  exact padicFrac_zsmul_coe_addCircle p k (α i) n

private lemma fourier_one_sum_eq_prod {ι : Type*} (s : Finset ι) (f : ι → AddCircle (1 : ℝ)) :
    fourier 1 (∑ j ∈ s, f j) = ∏ j ∈ s, fourier 1 (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.prod_empty, fourier_eval_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, ← ih]
    simp only [fourier_apply, one_smul, AddCircle.toCircle_add, Circle.coe_mul]

/-- **Multivariate Fourier reduction for $p$-adic torus orbits**: evaluating the $d$-dimensional
character `UnitAddTorus.mFourier m` along `padicTorusOrbit p β n` reduces to the one-dimensional
character `fourier 1` along the single $p$-adic integer $\sum_j m_j \beta_j \in \mathbb{Z}_p$. -/
theorem mFourier_padicTorusOrbit_eq_fourier_sum (p : ℕ) [Fact p.Prime] {d : Type*} [Fintype d]
    (m : d → ℤ) (β : d → ℤ_[p]) (n : ℕ) :
    UnitAddTorus.mFourier m (padicTorusOrbit p β n) =
      fourier 1 (padicFrac p (∑ j, m j • β j) n : AddCircle (1 : ℝ)) := by
  rw [← padicFrac_sum_zsmul_coe_addCircle, fourier_one_sum_eq_prod]
  change (∏ j : d, fourier (m j) (padicFrac p (β j) n : AddCircle (1 : ℝ))) = _
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [fourier_apply, fourier_apply, one_smul]

/-- The $m$-th canonical truncation of $(M : \mathbb{Z}_p) z$ equals
$(M \cdot s_m(z)) \bmod p^m$. -/
theorem appr_natCast_mul (p : ℕ) [Fact p.Prime] (M : ℕ) (z : ℤ_[p]) (m : ℕ) :
    (((M : ℤ_[p]) * z).appr m) = (M * z.appr m) % (p ^ m) := by
  have hm := PadicInt.appr_mul_modEq (M : ℤ_[p]) z m
  have hM := (PadicInt.appr_natCast_modEq (p := p) M m).mul_right (z.appr m)
  have hmod : (((M : ℤ_[p]) * z).appr m) % (p ^ m) = (M * z.appr m) % (p ^ m) := hm.trans hM
  rwa [Nat.mod_eq_of_lt (((M : ℤ_[p]) * z).appr_lt m)] at hmod

private lemma sector_mul_appr_bounds {p : ℕ} [Fact p.Prime] {M k n : ℕ} {z : ℤ_[p]}
    (hk : k < M)
    (hmem : (padicFrac p z n : AddCircle (1 : ℝ)) ∈
      QuotientAddGroup.mk '' Set.Ioo ((k : ℝ) / (M : ℝ)) (((k + 1 : ℕ) : ℝ) / (M : ℝ))) :
    k * p ^ (n + 1) < M * z.appr (n + 1) ∧ M * z.appr (n + 1) < (k + 1) * p ^ (n + 1) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hk)
  have hpn_pos : (0 : ℝ) < (p : ℝ) ^ (n + 1) :=
    pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) (n + 1)
  obtain ⟨y, hy_Ioo, hy_coe⟩ := hmem
  have hy0 : 0 ≤ y := by
    have hk0 : (0 : ℝ) ≤ (k : ℝ) / (M : ℝ) := div_nonneg (Nat.cast_nonneg k) hM_pos.le
    linarith [hy_Ioo.1]
  have hy1 : y < 1 := by
    have hk1 : ((k + 1 : ℕ) : ℝ) / (M : ℝ) ≤ 1 := by
      rw [div_le_one hM_pos]
      exact_mod_cast Nat.succ_le_of_lt hk
    linarith [hy_Ioo.2]
  have hfy : padicFrac p z n = y :=
    eq_of_padicFrac_coe_eq_coe_of_mem_Ico hy0 hy1 hy_coe
  rw [← hfy, padicFrac] at hy_Ioo
  have hlo_real : (k : ℝ) * (p : ℝ) ^ (n + 1) < (M : ℝ) * (z.appr (n + 1) : ℝ) := by
    have h1 := (div_lt_div_iff₀ hM_pos hpn_pos).mp hy_Ioo.1
    linarith
  have hhi_real : (M : ℝ) * (z.appr (n + 1) : ℝ) < ((k + 1 : ℕ) : ℝ) * (p : ℝ) ^ (n + 1) := by
    have h2 := (div_lt_div_iff₀ hpn_pos hM_pos).mp hy_Ioo.2
    linarith
  exact ⟨by exact_mod_cast hlo_real, by exact_mod_cast hhi_real⟩

/-- **Sector floor division identity**: if $k < M$ and `(padicFrac p z n : AddCircle (1 : ℝ))`
belongs to the open sector $(k/M, (k+1)/M) \bmod 1$, then the exact natural-number quotient
$(M \cdot s_{n+1}(z)) / p^{n+1}$ equals $k$. -/
theorem nat_div_appr_eq_of_padicFrac_mem_sector (p : ℕ) [Fact p.Prime] {M k : ℕ}
    (hk : k < M) (z : ℤ_[p]) (n : ℕ)
    (hmem : (padicFrac p z n : AddCircle (1 : ℝ)) ∈
      QuotientAddGroup.mk '' Set.Ioo ((k : ℝ) / (M : ℝ)) (((k + 1 : ℕ) : ℝ) / (M : ℝ))) :
    (M * z.appr (n + 1)) / (p ^ (n + 1)) = k := by
  obtain ⟨hlo, hhi⟩ := sector_mul_appr_bounds hk hmem
  exact Nat.div_eq_of_lt_le (Nat.le_of_lt hlo) hhi

/-- **Sector Euclidean decomposition**: if $k < M$ and `(padicFrac p z n : AddCircle (1 : ℝ))`
belongs to $(k/M, (k+1)/M) \bmod 1$, then
$k \cdot p^{n+1} + s_{n+1}(M z) = M \cdot s_{n+1}(z)$ in $\mathbb{N}$. -/
theorem mul_pow_add_appr_natCast_mul_eq_of_padicFrac_mem_sector (p : ℕ) [Fact p.Prime]
    {M k : ℕ} (hk : k < M) (z : ℤ_[p]) (n : ℕ)
    (hmem : (padicFrac p z n : AddCircle (1 : ℝ)) ∈
      QuotientAddGroup.mk '' Set.Ioo ((k : ℝ) / (M : ℝ)) (((k + 1 : ℕ) : ℝ) / (M : ℝ))) :
    k * p ^ (n + 1) + ((M : ℤ_[p]) * z).appr (n + 1) = M * z.appr (n + 1) := by
  have hdiv := nat_div_appr_eq_of_padicFrac_mem_sector p hk z n hmem
  have heucl := Nat.div_add_mod (M * z.appr (n + 1)) (p ^ (n + 1))
  rw [hdiv, mul_comm (p ^ (n + 1)) k, ← appr_natCast_mul p M z (n + 1)] at heucl
  exact heucl

/-- **Sector CRT residue identity** (Ferrero--Washington, 1979, \S 2, Washington, GTM 83, \S 7.5):
if $k < M$ and `(padicFrac p z n : AddCircle (1 : ℝ))` lies in the open sector
$(k/M, (k+1)/M) \bmod 1$, then $s_{n+1}(M z) \equiv -k p^{n+1} \pmod{M}$ in `ZMod M`. -/
theorem appr_natCast_mul_zmod_eq_of_padicFrac_mem_sector (p : ℕ) [Fact p.Prime] {M k : ℕ}
    (hk : k < M) (z : ℤ_[p]) (n : ℕ)
    (hmem : (padicFrac p z n : AddCircle (1 : ℝ)) ∈
      QuotientAddGroup.mk '' Set.Ioo ((k : ℝ) / (M : ℝ)) (((k + 1 : ℕ) : ℝ) / (M : ℝ))) :
    (((M : ℤ_[p]) * z).appr (n + 1) : ZMod M) = -(k : ZMod M) * ((p : ZMod M) ^ (n + 1)) := by
  have heq := congrArg (Nat.cast : ℕ → ZMod M)
    (mul_pow_add_appr_natCast_mul_eq_of_padicFrac_mem_sector p hk z n hmem)
  push_cast at heq
  rw [ZMod.natCast_self, zero_mul] at heq
  linear_combination heq

/-- Combined sector floor and `ZMod M` residue law for `(padicFrac p z n : AddCircle (1 : ℝ))`
in the open sector $(k/M, (k+1)/M) \bmod 1$. -/
theorem sector_floor_and_zmod_appr_of_padicFrac_mem_sector (p : ℕ) [Fact p.Prime] {M k : ℕ}
    (hk : k < M) (z : ℤ_[p]) (n : ℕ)
    (hmem : (padicFrac p z n : AddCircle (1 : ℝ)) ∈
      QuotientAddGroup.mk '' Set.Ioo ((k : ℝ) / (M : ℝ)) (((k + 1 : ℕ) : ℝ) / (M : ℝ))) :
    (M * z.appr (n + 1)) / (p ^ (n + 1)) = k ∧
      (((M : ℤ_[p]) * z).appr (n + 1) : ZMod M) =
        -(k : ZMod M) * ((p : ZMod M) ^ (n + 1)) :=
  ⟨nat_div_appr_eq_of_padicFrac_mem_sector p hk z n hmem,
    appr_natCast_mul_zmod_eq_of_padicFrac_mem_sector p hk z n hmem⟩

end ModOneLinearityAndSectors

/-! ### 3. Finite-Level $\mathbb{Z}/p^L\mathbb{Z}$ Orthogonality and $L^2$ Weyl Sum Bounds -/
section FiniteLevelWeylOrthogonality

/-- Normalized Ces\`aro Weyl exponential average
$(N + 1)^{-1} \sum_{n=0}^{N} \exp(2\pi i \, a.\mathrm{val} \cdot s_{n+1}(\gamma) / p^{n+1})$
on `ZMod (p ^ L)` attached to $\gamma \in \mathbb{Z}_p$ at horizon $N$. -/
noncomputable def padicLevelWeylAvg (p : ℕ) [Fact p.Prime] (L : ℕ) (γ : ℤ_[p]) (N : ℕ)
    (a : ZMod (p ^ L)) : ℂ :=
  ((N + 1 : ℂ))⁻¹ * ∑ n ∈ Finset.range (N + 1),
    fourier 1 ((((a.val * γ.appr (n + 1)) : ℝ) / ((p : ℝ) ^ (n + 1)) : ℝ) : AddCircle (1 : ℝ))

/-- Definitional unfolding of `padicLevelWeylAvg`. -/
theorem padicLevelWeylAvg_def (p : ℕ) [Fact p.Prime] (L : ℕ) (γ : ℤ_[p]) (N : ℕ)
    (a : ZMod (p ^ L)) :
    padicLevelWeylAvg p L γ N a = ((N + 1 : ℂ))⁻¹ * ∑ n ∈ Finset.range (N + 1),
      fourier 1 ((((a.val * γ.appr (n + 1)) : ℝ) / ((p : ℝ) ^ (n + 1)) : ℝ) : AddCircle (1 : ℝ)) :=
  rfl

/-- **Residue-class fiber invariance**: if $n + 1 \le L$ and $\eta \in \mathbb{Z}_p$ reduces to
$a \in \mathrm{ZMod}(p^L)$ under `PadicInt.toZModPow L`, then
`(padicFrac p (η * γ) n : AddCircle (1 : ℝ))` depends only on $a$ and equals
`(a.val * γ.appr (n + 1)) / p ^ (n + 1) mod 1`. -/
theorem padicFrac_mul_coe_addCircle_of_toZModPow_eq (p : ℕ) [Fact p.Prime] {L n : ℕ}
    (hn : n + 1 ≤ L) {η : ℤ_[p]} {a : ZMod (p ^ L)} (hη : PadicInt.toZModPow L η = a)
    (γ : ℤ_[p]) :
    (padicFrac p (η * γ) n : AddCircle (1 : ℝ)) =
      ((((a.val * γ.appr (n + 1)) : ℝ) / ((p : ℝ) ^ (n + 1)) : ℝ) : AddCircle (1 : ℝ)) := by
  have hη_n : PadicInt.toZModPow (n + 1) η = (a.val : ZMod (p ^ (n + 1))) := by
    have ha : a = (a.val : ZMod (p ^ L)) := (ZMod.natCast_zmod_val a).symm
    calc PadicInt.toZModPow (n + 1) η
        = ZMod.cast (PadicInt.toZModPow L η) := (PadicInt.cast_toZModPow (n + 1) L hn η).symm
      _ = ZMod.cast ((a.val : ℕ) : ZMod (p ^ L)) := congrArg ZMod.cast (hη.trans ha)
      _ = (a.val : ZMod (p ^ (n + 1))) :=
          ZMod.cast_natCast (R := ZMod (p ^ (n + 1))) (pow_dvd_pow p hn) a.val
  rw [← toAddCircle_toZModPow_succ, map_mul, hη_n, PadicInt.toZModPow_eq_natCast_appr,
    ← Nat.cast_mul, ZMod.toAddCircle_natCast]
  push_cast
  rfl

/-- Fourier character invariance on residue fibers modulo $p^L$ when $n + 1 \le L$. -/
theorem fourier_padicFrac_mul_of_toZModPow_eq (p : ℕ) [Fact p.Prime] {L n : ℕ}
    (hn : n + 1 ≤ L) {η : ℤ_[p]} {a : ZMod (p ^ L)} (hη : PadicInt.toZModPow L η = a)
    (γ : ℤ_[p]) :
    fourier 1 (padicFrac p (η * γ) n : AddCircle (1 : ℝ)) =
      fourier 1
        ((((a.val * γ.appr (n + 1)) : ℝ) / ((p : ℝ) ^ (n + 1)) : ℝ) : AddCircle (1 : ℝ)) := by
  rw [padicFrac_mul_coe_addCircle_of_toZModPow_eq p hn hη γ]

/-- When $N + 1 \le L$ and `PadicInt.toZModPow L η = a`, the Ces\`aro Weyl sum along the orbit of
$\eta \gamma$ equals `padicLevelWeylAvg p L γ N a`. -/
theorem padicLevelWeylAvg_eq_of_toZModPow_eq (p : ℕ) [Fact p.Prime] {L N : ℕ}
    (hNL : N + 1 ≤ L) {η : ℤ_[p]} {a : ZMod (p ^ L)} (hη : PadicInt.toZModPow L η = a)
    (γ : ℤ_[p]) :
    ((N + 1 : ℂ))⁻¹ * (∑ n ∈ Finset.range (N + 1),
        fourier 1 (padicFrac p (η * γ) n : AddCircle (1 : ℝ))) =
      padicLevelWeylAvg p L γ N a := by
  rw [padicLevelWeylAvg]
  congr 1
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn_lt : n < N + 1 := Finset.mem_range.mp hn
  exact fourier_padicFrac_mul_of_toZModPow_eq p (by omega) hη γ

/-- Every finite-level Ces\`aro Weyl average has complex norm at most $1$. -/
theorem norm_padicLevelWeylAvg_le_one (p : ℕ) [Fact p.Prime] (L : ℕ) (γ : ℤ_[p]) (N : ℕ)
    (a : ZMod (p ^ L)) :
    ‖padicLevelWeylAvg p L γ N a‖ ≤ 1 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hnorm_inv : ‖((N + 1 : ℂ))⁻¹‖ = ((N : ℝ) + 1)⁻¹ := by
    have hcast : ((N + 1 : ℂ)) = (((N : ℝ) + 1 : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [norm_inv, hcast, Complex.norm_of_nonneg hN_pos.le]
  rw [padicLevelWeylAvg, norm_mul, hnorm_inv, inv_mul_le_iff₀ hN_pos, mul_one]
  refine (norm_sum_le (Finset.range (N + 1)) _).trans ?_
  have hsum : (∑ _n ∈ Finset.range (N + 1), (1 : ℝ)) = (N : ℝ) + 1 := by
    simp [Nat.cast_add, Nat.cast_one]
  rw [← hsum]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  rw [fourier_apply, Circle.norm_coe]

/-- At the zero residue $a = 0 \in \mathrm{ZMod}(p^L)$, `padicLevelWeylAvg` equals $1$. -/
@[scoped simp]
theorem padicLevelWeylAvg_zero_char (p : ℕ) [Fact p.Prime] (L : ℕ) (γ : ℤ_[p]) (N : ℕ) :
    padicLevelWeylAvg p L γ N 0 = 1 := by
  have hN0 : ((N : ℂ) + 1) ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero N
  rw [padicLevelWeylAvg]
  have hterm : ∀ n ∈ Finset.range (N + 1),
      fourier 1
        (((((0 : ZMod (p ^ L)).val * γ.appr (n + 1)) : ℝ) / ((p : ℝ) ^ (n + 1)) : ℝ) :
          AddCircle (1 : ℝ)) = 1 := by
    intro n _
    rw [ZMod.val_zero, Nat.cast_zero, zero_mul, zero_div, QuotientAddGroup.mk_zero,
      fourier_eval_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    Nat.cast_add, Nat.cast_one, inv_mul_cancel₀ hN0]

/-- Below the $p$-adic valuation $v_p(\gamma)$ of a nonzero $\gamma \in \mathbb{Z}_p$, the
canonical truncation $\gamma.\mathrm{appr}(n + 1)$ vanishes. -/
theorem appr_eq_zero_of_lt_valuation (p : ℕ) [Fact p.Prime] {γ : ℤ_[p]} (hγ : γ ≠ 0) {n : ℕ}
    (hn : n < γ.valuation) :
    γ.appr (n + 1) = 0 := by
  have hdvd : (p : ℤ_[p]) ^ (n + 1) ∣ γ := by
    rw [← Ideal.mem_span_singleton, PadicInt.mem_span_pow_iff_le_valuation γ hγ (n + 1)]
    omega
  have hz : PadicInt.toZModPow (n + 1) γ = 0 :=
    (PadicInt.toZModPow_eq_zero_iff_dvd (n + 1) γ).mpr hdvd
  rw [← PadicInt.val_toZModPow_eq_appr γ (n + 1), hz, ZMod.val_zero]

private lemma toZModPow_mul_pow_eq_appr_mul_pow {p : ℕ} [Fact p.Prime] {L n : ℕ}
    (hn : n + 1 ≤ L) (γ : ℤ_[p]) :
    PadicInt.toZModPow L (γ * (p : ℤ_[p]) ^ (L - (n + 1))) =
      ((γ.appr (n + 1) * p ^ (L - (n + 1)) : ℕ) : ZMod (p ^ L)) := by
  obtain ⟨q, hq⟩ := PadicInt.dvd_sub_appr γ (n + 1)
  have hdvd : (p : ℤ_[p]) ^ L ∣
      γ * (p : ℤ_[p]) ^ (L - (n + 1)) -
        ((γ.appr (n + 1) * p ^ (L - (n + 1)) : ℕ) : ℤ_[p]) := by
    refine ⟨q, ?_⟩
    have hpow : (p : ℤ_[p]) ^ L = (p : ℤ_[p]) ^ (n + 1) * (p : ℤ_[p]) ^ (L - (n + 1)) := by
      rw [← pow_add, Nat.add_sub_of_le hn]
    push_cast
    rw [hpow]
    linear_combination hq * (p : ℤ_[p]) ^ (L - (n + 1))
  have heq := ((PadicInt.toZModPow_eq_iff_dvd_sub L).mpr hdvd).symm
  rwa [map_natCast] at heq

/-- Representation of the truncation Fourier mode on `ZMod (p ^ L)` via the primitive standard
additive character `ZMod.stdAddChar` when $n + 1 \le L$. -/
theorem fourier_appr_eq_stdAddChar (p : ℕ) [Fact p.Prime] {L n : ℕ} (hn : n + 1 ≤ L)
    (γ : ℤ_[p]) (a : ZMod (p ^ L)) :
    fourier 1
        ((((a.val * γ.appr (n + 1)) : ℝ) / ((p : ℝ) ^ (n + 1)) : ℝ) : AddCircle (1 : ℝ)) =
      ZMod.stdAddChar (a * PadicInt.toZModPow L (γ * (p : ℤ_[p]) ^ (L - (n + 1)))) := by
  rw [toZModPow_mul_pow_eq_appr_mul_pow hn γ]
  have ha_mul : a * ((γ.appr (n + 1) * p ^ (L - (n + 1)) : ℕ) : ZMod (p ^ L)) =
      (((a.val * γ.appr (n + 1) * p ^ (L - (n + 1)) : ℕ) : ℤ) : ZMod (p ^ L)) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
    ring
  rw [ha_mul, ZMod.stdAddChar_coe, fourier_coe_apply]
  congr 1
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hpowC : (p : ℂ) ^ L = (p : ℂ) ^ (n + 1) * (p : ℂ) ^ (L - (n + 1)) := by
    rw [← pow_add, Nat.add_sub_of_le hn]
  push_cast
  rw [hpowC]
  field_simp

private lemma conj_stdAddChar {N : ℕ} [NeZero N] (x : ZMod N) :
    starRingEnd ℂ (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv,
    Circle.coe_inv_eq_conj]

private lemma toZModPow_mul_pow_ne_of_lt {p : ℕ} [Fact p.Prime] {γ : ℤ_[p]} (hγ : γ ≠ 0)
    {L n₁ n₂ : ℕ} (hv : γ.valuation ≤ n₁) (hn12 : n₁ < n₂) (hn2L : n₂ + 1 ≤ L) :
    PadicInt.toZModPow L (γ * (p : ℤ_[p]) ^ (L - (n₁ + 1))) ≠
      PadicInt.toZModPow L (γ * (p : ℤ_[p]) ^ (L - (n₂ + 1))) := by
  intro heq
  have hdvd : (p : ℤ_[p]) ^ L ∣
      γ * (p : ℤ_[p]) ^ (L - (n₂ + 1)) - γ * (p : ℤ_[p]) ^ (L - (n₁ + 1)) :=
    (PadicInt.toZModPow_eq_iff_dvd_sub L).mp heq
  let u1 : ℤ_[p] := 1 - (p : ℤ_[p]) ^ (n₂ - n₁)
  have hu1 : IsUnit u1 := by
    have hp_dvd : (p : ℤ_[p]) ∣ -((p : ℤ_[p]) ^ (n₂ - n₁)) :=
      dvd_neg.mpr (dvd_pow_self (p : ℤ_[p]) (by omega))
    have hu_eq : u1 = 1 + -((p : ℤ_[p]) ^ (n₂ - n₁)) := by ring
    rw [hu_eq]
    exact PadicInt.isUnit_one_add_of_dvd hp_dvd
  have hpow_split : (p : ℤ_[p]) ^ (L - (n₁ + 1)) =
      (p : ℤ_[p]) ^ (L - (n₂ + 1)) * (p : ℤ_[p]) ^ (n₂ - n₁) := by
    rw [← pow_add]
    congr 1
    omega
  have hdiff : γ * (p : ℤ_[p]) ^ (L - (n₂ + 1)) - γ * (p : ℤ_[p]) ^ (L - (n₁ + 1)) =
      γ * (p : ℤ_[p]) ^ (L - (n₂ + 1)) * u1 := by
    dsimp [u1]
    rw [hpow_split]
    ring
  rw [hdiff] at hdvd
  set z : ℤ_[p] := γ * (p : ℤ_[p]) ^ (L - (n₂ + 1)) * u1
  have hp_ne : (p : ℤ_[p]) ^ (L - (n₂ + 1)) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have hz_ne : z ≠ 0 := mul_ne_zero (mul_ne_zero hγ hp_ne) hu1.ne_zero
  have hz_val : z.valuation = γ.valuation + (L - (n₂ + 1)) := by
    dsimp [z]
    rw [PadicInt.valuation_mul (mul_ne_zero hγ hp_ne) hu1.ne_zero,
      PadicInt.valuation_eq_zero_of_isUnit hu1, add_zero,
      PadicInt.valuation_mul hγ hp_ne, PadicInt.valuation_pow, PadicInt.valuation_p, mul_one]
  have hL_le : L ≤ z.valuation :=
    (PadicInt.mem_span_pow_iff_le_valuation z hz_ne L).mp (Ideal.mem_span_singleton.mpr hdvd)
  omega

/-- **Pairwise character orthogonality on `ZMod (p ^ L)`**: for $\gamma \neq 0$ and distinct
indices $n_1 \neq n_2$ satisfying $v_p(\gamma) \le n_i$ and $n_i + 1 \le L$, the cross-correlation
sum of the corresponding Fourier modes over `a : ZMod (p ^ L)` vanishes identically. -/
theorem sum_fourier_appr_mul_conj_eq_zero (p : ℕ) [Fact p.Prime] {γ : ℤ_[p]} (hγ : γ ≠ 0)
    {L n₁ n₂ : ℕ} (hv1 : γ.valuation ≤ n₁) (hv2 : γ.valuation ≤ n₂)
    (h1L : n₁ + 1 ≤ L) (h2L : n₂ + 1 ≤ L) (hne : n₁ ≠ n₂) :
    (∑ a : ZMod (p ^ L),
      fourier 1
        ((((a.val * γ.appr (n₁ + 1)) : ℝ) / ((p : ℝ) ^ (n₁ + 1)) : ℝ) : AddCircle (1 : ℝ)) *
      starRingEnd ℂ (fourier 1
        ((((a.val * γ.appr (n₂ + 1)) : ℝ) / ((p : ℝ) ^ (n₂ + 1)) : ℝ) :
          AddCircle (1 : ℝ)))) = 0 := by
  set ω₁ : ZMod (p ^ L) := PadicInt.toZModPow L (γ * (p : ℤ_[p]) ^ (L - (n₁ + 1)))
  set ω₂ : ZMod (p ^ L) := PadicInt.toZModPow L (γ * (p : ℤ_[p]) ^ (L - (n₂ + 1)))
  have hω_ne : ω₁ ≠ ω₂ := by
    rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
    · exact toZModPow_mul_pow_ne_of_lt hγ hv1 hlt h2L
    · exact False.elim (hne rfl)
    · exact (toZModPow_mul_pow_ne_of_lt hγ hv2 hgt h1L).symm
  have hterm : ∀ a : ZMod (p ^ L),
      fourier 1
        ((((a.val * γ.appr (n₁ + 1)) : ℝ) / ((p : ℝ) ^ (n₁ + 1)) : ℝ) : AddCircle (1 : ℝ)) *
      starRingEnd ℂ (fourier 1
        ((((a.val * γ.appr (n₂ + 1)) : ℝ) / ((p : ℝ) ^ (n₂ + 1)) : ℝ) : AddCircle (1 : ℝ))) =
      ZMod.stdAddChar (a * (ω₁ - ω₂)) := by
    intro a
    rw [fourier_appr_eq_stdAddChar p h1L γ a, fourier_appr_eq_stdAddChar p h2L γ a,
      conj_stdAddChar, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  simp_rw [hterm]
  rw [AddChar.sum_mulShift (ω₁ - ω₂) (ZMod.isPrimitive_stdAddChar (p ^ L))]
  have hsub_ne : ω₁ - ω₂ ≠ 0 := sub_ne_zero.mpr hω_ne
  simp [hsub_ne]

/-- **Exact tail Parseval identity on `ZMod (p ^ L)`**: for $\gamma \neq 0$ and $N + 1 \le L$, the
sum over `a : ZMod (p ^ L)` of the squared norm of the tail Weyl sum over
$\{n \le N \mid v_p(\gamma) \le n\}$ equals $p^L$ times the number of tail indices. -/
theorem sum_norm_sq_tail_fourier_appr_eq (p : ℕ) [Fact p.Prime] {γ : ℤ_[p]} (hγ : γ ≠ 0)
    {L N : ℕ} (hNL : N + 1 ≤ L) :
    (∑ a : ZMod (p ^ L),
      ‖∑ n ∈ (Finset.range (N + 1)).filter (γ.valuation ≤ ·),
        fourier 1
          ((((a.val * γ.appr (n + 1)) : ℝ) / ((p : ℝ) ^ (n + 1)) : ℝ) :
            AddCircle (1 : ℝ))‖ ^ 2) =
      (p : ℝ) ^ L * (((Finset.range (N + 1)).filter (γ.valuation ≤ ·)).card : ℝ) := by
  set B := (Finset.range (N + 1)).filter (γ.valuation ≤ ·)
  let χ : ℕ → ZMod (p ^ L) → ℂ := fun n a ↦
    fourier 1 ((((a.val * γ.appr (n + 1)) : ℝ) / ((p : ℝ) ^ (n + 1)) : ℝ) : AddCircle (1 : ℝ))
  apply Complex.ofReal_injective
  push_cast
  change (∑ a : ZMod (p ^ L), (‖∑ n ∈ B, χ n a‖ : ℂ) ^ 2) = (p : ℂ) ^ L * (B.card : ℂ)
  have hnorm_sq : ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 = z * starRingEnd ℂ z := by
    intro z
    have h1 : (‖z‖ : ℂ) ^ 2 = (((‖z‖ ^ 2 : ℝ)) : ℂ) := by
      push_cast
      rfl
    rw [h1, ← Complex.normSq_eq_norm_sq, Complex.mul_conj]
  have hexpand : ∀ a : ZMod (p ^ L),
      (‖∑ n ∈ B, χ n a‖ : ℂ) ^ 2 =
        ∑ n₁ ∈ B, ∑ n₂ ∈ B, χ n₁ a * starRingEnd ℂ (χ n₂ a) := by
    intro a
    rw [hnorm_sq, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n₁ _ ↦ ?_
    rw [Finset.mul_sum]
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  have hswap : (∑ n₁ ∈ B, ∑ a : ZMod (p ^ L), ∑ n₂ ∈ B, χ n₁ a * starRingEnd ℂ (χ n₂ a)) =
      ∑ n₁ ∈ B, ∑ n₂ ∈ B, ∑ a : ZMod (p ^ L), χ n₁ a * starRingEnd ℂ (χ n₂ a) := by
    refine Finset.sum_congr rfl fun n₁ _ ↦ ?_
    exact Finset.sum_comm
  rw [hswap]
  have hinner : ∀ n₁ ∈ B,
      (∑ n₂ ∈ B, ∑ a : ZMod (p ^ L), χ n₁ a * starRingEnd ℂ (χ n₂ a)) = (p : ℂ) ^ L := by
    intro n₁ hn₁
    rw [Finset.sum_eq_single n₁]
    · have hdiag : ∀ a : ZMod (p ^ L), χ n₁ a * starRingEnd ℂ (χ n₁ a) = 1 := by
        intro a
        rw [← hnorm_sq]
        have hn1 : ‖χ n₁ a‖ = 1 := by
          dsimp only [χ]
          rw [fourier_apply, Circle.norm_coe]
        rw [hn1]
        norm_num
      simp_rw [hdiag]
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one, Nat.cast_pow]
    · intro n₂ hn₂ hne
      have hb1 := Finset.mem_filter.mp hn₁
      have hb2 := Finset.mem_filter.mp hn₂
      have hr1 := Finset.mem_range.mp hb1.1
      have hr2 := Finset.mem_range.mp hb2.1
      exact sum_fourier_appr_mul_conj_eq_zero p hγ hb1.2 hb2.2 (by omega) (by omega) hne.symm
    · intro hn₁_not
      exact False.elim (hn₁_not hn₁)
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_comm]

private lemma norm_add_sq_le_two_mul_add_two_mul (x y : ℂ) :
    ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have htri : ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le x y
  have hnn : 0 ≤ ‖x + y‖ := norm_nonneg (x + y)
  have hsq : ‖x + y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 :=
    pow_le_pow_left₀ hnn htri 2
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

/-- **Finite-level `ZMod (p ^ L)` $L^2$ Weyl sum orthogonality bound** (Washington, GTM 83,
Lemma 7.14 core): for any nonzero $\gamma \in \mathbb{Z}_p$ with valuation
$v = v_p(\gamma)$, any $N \in \mathbb{N}$, and any level $L \ge N + 1$, the normalized mean square
of the Ces\`aro Weyl exponential sum over `a : ZMod (p ^ L)` is at most
$(2 v^2 + 2(N + 1)) / (N + 1)^2$. -/
theorem mean_sq_fourier_appr_le (p : ℕ) [Fact p.Prime] {γ : ℤ_[p]} (hγ : γ ≠ 0)
    (N L : ℕ) (hNL : N + 1 ≤ L) :
    ((p : ℝ) ^ L)⁻¹ * (∑ a : ZMod (p ^ L),
      ‖((N + 1 : ℂ))⁻¹ * ∑ n ∈ Finset.range (N + 1),
        fourier 1
          ((((a.val * γ.appr (n + 1)) : ℝ) / ((p : ℝ) ^ (n + 1)) : ℝ) :
            AddCircle (1 : ℝ))‖ ^ 2) ≤
      (2 * (γ.valuation : ℝ) ^ 2 + 2 * (N + 1 : ℝ)) / ((N + 1 : ℝ) ^ 2) := by
  set v := γ.valuation
  set A := (Finset.range (N + 1)).filter (· < v)
  set B := (Finset.range (N + 1)).filter (v ≤ ·)
  let χ : ℕ → ZMod (p ^ L) → ℂ := fun n a ↦
    fourier 1 ((((a.val * γ.appr (n + 1)) : ℝ) / ((p : ℝ) ^ (n + 1)) : ℝ) : AddCircle (1 : ℝ))
  have hpL_pos : (0 : ℝ) < (p : ℝ) ^ L :=
    pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) L
  have hN_pos : (0 : ℝ) < (N + 1 : ℝ) := by positivity
  have hnorm_inv : ‖((N + 1 : ℂ))⁻¹‖ = ((N + 1 : ℝ))⁻¹ := by
    have hcast : ((N + 1 : ℂ)) = (((N + 1 : ℝ) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [norm_inv, hcast, Complex.norm_of_nonneg hN_pos.le]
  have hsplit : ∀ a : ZMod (p ^ L),
      (∑ n ∈ Finset.range (N + 1), χ n a) = (∑ n ∈ A, χ n a) + (∑ n ∈ B, χ n a) := by
    intro a
    have hnot : (Finset.range (N + 1)).filter (fun n ↦ ¬ n < v) = B := by
      ext n
      simp [B]
    rw [← hnot]
    exact (Finset.sum_filter_add_sum_filter_not (Finset.range (N + 1)) (· < v) (χ · a)).symm
  have hhead_le : ∀ a : ZMod (p ^ L), ‖∑ n ∈ A, χ n a‖ ^ 2 ≤ (v : ℝ) ^ 2 := by
    intro a
    have hsub : A ⊆ Finset.range v := by
      intro n hn
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hn).2
    have hcard : (A.card : ℝ) ≤ (v : ℝ) := by
      have hc : A.card ≤ v := (Finset.card_le_card hsub).trans_eq (Finset.card_range v)
      exact_mod_cast hc
    have hnorm_le : ‖∑ n ∈ A, χ n a‖ ≤ (v : ℝ) := by
      refine (norm_sum_le A _).trans ?_
      have h1 : ∀ n ∈ A, ‖χ n a‖ ≤ (1 : ℝ) := by
        intro n _
        dsimp only [χ]
        rw [fourier_apply, Circle.norm_coe]
      refine (Finset.sum_le_sum h1).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact hcard
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  have hpoint : ∀ a : ZMod (p ^ L),
      ‖((N + 1 : ℂ))⁻¹ * ∑ n ∈ Finset.range (N + 1), χ n a‖ ^ 2 ≤
        ((N + 1 : ℝ) ^ 2)⁻¹ * (2 * (v : ℝ) ^ 2 + 2 * ‖∑ n ∈ B, χ n a‖ ^ 2) := by
    intro a
    rw [norm_mul, hnorm_inv, mul_pow, inv_pow, hsplit a]
    have h2 := norm_add_sq_le_two_mul_add_two_mul (∑ n ∈ A, χ n a) (∑ n ∈ B, χ n a)
    have h3 := hhead_le a
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith
  have hsum_le :
      (∑ a : ZMod (p ^ L), ‖((N + 1 : ℂ))⁻¹ * ∑ n ∈ Finset.range (N + 1), χ n a‖ ^ 2) ≤
        ((N + 1 : ℝ) ^ 2)⁻¹ *
          (2 * (p : ℝ) ^ L * (v : ℝ) ^ 2 +
            2 * ∑ a : ZMod (p ^ L), ‖∑ n ∈ B, χ n a‖ ^ 2) := by
    refine (Finset.sum_le_sum fun a _ ↦ hpoint a).trans_eq ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      ZMod.card, nsmul_eq_mul, ← Finset.mul_sum, Nat.cast_pow]
    ring
  have hB_card : (B.card : ℝ) ≤ (N + 1 : ℝ) := by
    have hc : B.card ≤ N + 1 :=
      (Finset.card_filter_le (Finset.range (N + 1)) (v ≤ ·)).trans_eq (Finset.card_range (N + 1))
    have hc' : (B.card : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast hc
    simpa [Nat.cast_add, Nat.cast_one] using hc'
  have htail_eq := sum_norm_sq_tail_fourier_appr_eq p hγ hNL
  have htail_le : (∑ a : ZMod (p ^ L), ‖∑ n ∈ B, χ n a‖ ^ 2) ≤ (p : ℝ) ^ L * (N + 1 : ℝ) := by
    dsimp only [χ, B, v]
    rw [htail_eq]
    exact mul_le_mul_of_nonneg_left hB_card hpL_pos.le
  calc ((p : ℝ) ^ L)⁻¹ *
        ∑ a : ZMod (p ^ L), ‖((N + 1 : ℂ))⁻¹ * ∑ n ∈ Finset.range (N + 1), χ n a‖ ^ 2
      ≤ ((p : ℝ) ^ L)⁻¹ * (((N + 1 : ℝ) ^ 2)⁻¹ *
          (2 * (p : ℝ) ^ L * (v : ℝ) ^ 2 +
            2 * ∑ a : ZMod (p ^ L), ‖∑ n ∈ B, χ n a‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hpL_pos.le)
    _ ≤ ((p : ℝ) ^ L)⁻¹ * (((N + 1 : ℝ) ^ 2)⁻¹ *
          (2 * (p : ℝ) ^ L * (v : ℝ) ^ 2 + 2 * ((p : ℝ) ^ L * (N + 1 : ℝ)))) := by
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hpL_pos.le)
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith
    _ = (2 * (v : ℝ) ^ 2 + 2 * (N + 1 : ℝ)) / ((N + 1 : ℝ) ^ 2) := by
        have hpL_ne : (p : ℝ) ^ L ≠ 0 := hpL_pos.ne'
        field_simp

/-- Bundled statement of `mean_sq_fourier_appr_le` in terms of `padicLevelWeylAvg`. -/
theorem mean_sq_padicLevelWeylAvg_le (p : ℕ) [Fact p.Prime] {γ : ℤ_[p]} (hγ : γ ≠ 0)
    (N L : ℕ) (hNL : N + 1 ≤ L) :
    ((p : ℝ) ^ L)⁻¹ * (∑ a : ZMod (p ^ L), ‖padicLevelWeylAvg p L γ N a‖ ^ 2) ≤
      (2 * (γ.valuation : ℝ) ^ 2 + 2 * (N + 1 : ℝ)) / ((N + 1 : ℝ) ^ 2) :=
  mean_sq_fourier_appr_le p hγ N L hNL

/-- For every nonzero $\gamma \in \mathbb{Z}_p$ and every level schedule $L : \mathbb{N} \to
\mathbb{N}$ satisfying $N + 1 \le L(N)$, the finite-level $L^2$ Weyl mean square converges to $0$
as $N \to \infty$. -/
theorem tendsto_mean_sq_padicLevelWeylAvg_zero (p : ℕ) [Fact p.Prime] {γ : ℤ_[p]} (hγ : γ ≠ 0)
    (L : ℕ → ℕ) (hL : ∀ N, N + 1 ≤ L N) :
    Tendsto
      (fun N ↦ ((p : ℝ) ^ (L N))⁻¹ *
        ∑ a : ZMod (p ^ (L N)), ‖padicLevelWeylAvg p (L N) γ N a‖ ^ 2)
      atTop (nhds 0) := by
  refine squeeze_zero (fun N ↦ ?_) (fun N ↦ mean_sq_padicLevelWeylAvg_le p hγ N (L N) (hL N)) ?_
  · refine mul_nonneg (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg p) (L N))) ?_
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  · have h_eq : (fun N : ℕ ↦
        (2 * (γ.valuation : ℝ) ^ 2 + 2 * (N + 1 : ℝ)) / ((N + 1 : ℝ) ^ 2)) =
      fun N : ℕ ↦
        (2 * (γ.valuation : ℝ) ^ 2) * (((N : ℝ) + 1) ^ 2)⁻¹ + 2 * ((N : ℝ) + 1)⁻¹ := by
      ext N
      have hN0 : (N : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    rw [h_eq]
    have ht1 : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have ht2 : Tendsto (fun N : ℕ ↦ (((N : ℝ) + 1) ^ 2)⁻¹) atTop (nhds 0) := by
      simpa [inv_pow] using ht1.pow 2
    have hc1 : Tendsto (fun N : ℕ ↦ (2 * (γ.valuation : ℝ) ^ 2) * (((N : ℝ) + 1) ^ 2)⁻¹)
        atTop (nhds 0) := by
      simpa using ht2.const_mul (2 * (γ.valuation : ℝ) ^ 2)
    have hc2 : Tendsto (fun N : ℕ ↦ 2 * ((N : ℝ) + 1)⁻¹) atTop (nhds 0) := by
      simpa using ht1.const_mul 2
    simpa using hc1.add hc2

end FiniteLevelWeylOrthogonality

/-! ### 4. Concrete Evaluations, Non-Vacuity Witnesses, and Sharpness Theorems -/
section WitnessesAndSharpness

/-- For $\alpha = 0 \in \mathbb{Z}_p$, every truncation fraction `padicFrac p 0 n` vanishes. -/
@[scoped simp]
theorem padicFrac_zero (p : ℕ) [Fact p.Prime] (n : ℕ) : padicFrac p 0 n = 0 := by
  have h0 : (0 : ℤ_[p]).appr (n + 1) = 0 := by simpa using PadicInt.appr_natCast (p := p) 0 (n + 1)
  rw [padicFrac, h0, Nat.cast_zero, zero_div]

/-- For $\alpha = 0 \in \mathbb{Z}_p$, every tail fraction `padicTailFrac p 0 n` vanishes. -/
@[scoped simp]
theorem padicTailFrac_zero_left (p : ℕ) [Fact p.Prime] (n : ℕ) : padicTailFrac p 0 n = 0 := by
  have h0 : (0 : ℤ_[p]).appr n = 0 := by simpa using PadicInt.appr_natCast (p := p) 0 n
  rw [padicTailFrac, h0, Nat.cast_zero, zero_div]

/-- For the zero tuple $0 : d \to \mathbb{Z}_p$, `padicTorusOrbit p 0 n` is $0$ in
`UnitAddTorus d`. -/
@[scoped simp]
theorem padicTorusOrbit_zero (p : ℕ) [Fact p.Prime] {d : Type*} (n : ℕ) :
    padicTorusOrbit p (0 : d → ℤ_[p]) n = 0 := by
  ext i
  simp [padicTorusOrbit]

/-- The $0$-th canonical base-$p$ digit of $1 \in \mathbb{Z}_p$ equals $1$. -/
theorem one_digit_zero (p : ℕ) [Fact p.Prime] : (1 : ℤ_[p]).digit 0 = 1 := by
  have ha : (1 : ℤ_[p]).appr 1 = 1 := by
    have h := PadicInt.appr_natCast (p := p) 1 1
    rw [Nat.cast_one, pow_one, Nat.mod_eq_of_lt (Fact.out : p.Prime).one_lt] at h
    exact h
  rw [PadicInt.digit_zero, ha]

/-- For $n \ge 1$, the $(n)$-th canonical base-$p$ digit of $1 \in \mathbb{Z}_p$ vanishes. -/
@[scoped simp]
theorem one_digit_succ (p : ℕ) [Fact p.Prime] (n : ℕ) : (1 : ℤ_[p]).digit (n + 1) = 0 := by
  have hlt1 : 1 < p ^ (n + 1) := Nat.one_lt_pow (Nat.succ_ne_zero n) (Fact.out : p.Prime).one_lt
  have hlt2 : 1 < p ^ (n + 2) :=
    Nat.one_lt_pow (Nat.succ_ne_zero (n + 1)) (Fact.out : p.Prime).one_lt
  have ha1 : (1 : ℤ_[p]).appr (n + 1) = 1 := by
    have h := PadicInt.appr_natCast (p := p) 1 (n + 1)
    rwa [Nat.cast_one, Nat.mod_eq_of_lt hlt1] at h
  have ha2 : (1 : ℤ_[p]).appr (n + 2) = 1 := by
    have h := PadicInt.appr_natCast (p := p) 1 (n + 2)
    rwa [Nat.cast_one, Nat.mod_eq_of_lt hlt2] at h
  rw [PadicInt.digit_def, ha1, ha2, tsub_self, Nat.zero_div]

/-- For $\alpha = 1 \in \mathbb{Z}_p$, `padicFrac p 1 n = 1 / p ^ (n + 1)`. -/
@[scoped simp]
theorem padicFrac_one (p : ℕ) [Fact p.Prime] (n : ℕ) :
    padicFrac p 1 n = 1 / ((p : ℝ) ^ (n + 1)) := by
  have hlt : 1 < p ^ (n + 1) := Nat.one_lt_pow (Nat.succ_ne_zero n) (Fact.out : p.Prime).one_lt
  have ha : (1 : ℤ_[p]).appr (n + 1) = 1 := by
    have h := PadicInt.appr_natCast (p := p) 1 (n + 1)
    rwa [Nat.cast_one, Nat.mod_eq_of_lt hlt] at h
  rw [padicFrac, ha, Nat.cast_one]

/-- For $\alpha = 1 \in \mathbb{Z}_p$, `padicTailFrac p 1 (n + 1) = 1 / p ^ (n + 1)`. -/
theorem padicTailFrac_one_succ (p : ℕ) [Fact p.Prime] (n : ℕ) :
    padicTailFrac p 1 (n + 1) = 1 / ((p : ℝ) ^ (n + 1)) :=
  padicFrac_one p n

/-- For $\alpha = -1 \in \mathbb{Z}_p$, the $n$-th canonical truncation equals $p^n - 1$. -/
@[scoped simp]
theorem appr_neg_one (p : ℕ) [Fact p.Prime] (n : ℕ) : (-1 : ℤ_[p]).appr n = p ^ n - 1 := by
  have hpn_pos : 1 ≤ p ^ n := pow_pos (Fact.out : p.Prime).pos n
  have hz : PadicInt.toZModPow n (-1 : ℤ_[p]) = ((p ^ n - 1 : ℕ) : ZMod (p ^ n)) := by
    rw [map_neg, map_one, Nat.cast_sub hpn_pos, ZMod.natCast_self, zero_sub, Nat.cast_one]
  rw [← PadicInt.val_toZModPow_eq_appr, hz,
    ZMod.val_natCast_of_lt (Nat.sub_lt hpn_pos zero_lt_one)]

/-- For $\alpha = -1 \in \mathbb{Z}_p$, `padicFrac p (-1) n = 1 - 1 / p ^ (n + 1)`. -/
@[scoped simp]
theorem padicFrac_neg_one (p : ℕ) [Fact p.Prime] (n : ℕ) :
    padicFrac p (-1) n = 1 - 1 / ((p : ℝ) ^ (n + 1)) := by
  have hpn_pos : 1 ≤ p ^ (n + 1) := pow_pos (Fact.out : p.Prime).pos (n + 1)
  have hpn_ne : (p : ℝ) ^ (n + 1) ≠ 0 :=
    pow_ne_zero (n + 1) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  rw [padicFrac, appr_neg_one, Nat.cast_sub hpn_pos, Nat.cast_pow, Nat.cast_one, sub_div,
    div_self hpn_ne]

/-- For $\alpha = -1 \in \mathbb{Z}_p$, `padicTailFrac p (-1) n = 1 - 1 / p ^ n`. -/
@[scoped simp]
theorem padicTailFrac_neg_one (p : ℕ) [Fact p.Prime] (n : ℕ) :
    padicTailFrac p (-1) n = 1 - 1 / ((p : ℝ) ^ n) := by
  have hpn_pos : 1 ≤ p ^ n := pow_pos (Fact.out : p.Prime).pos n
  have hpn_ne : (p : ℝ) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  rw [padicTailFrac, appr_neg_one, Nat.cast_sub hpn_pos, Nat.cast_pow, Nat.cast_one, sub_div,
    div_self hpn_ne]

/-- First canonical truncation $s_1(\sum_{k=0}^\infty p^{k(k+1)/2}) = 1$ of
`PadicInt.lacunaryTriangular p`. -/
@[scoped simp]
theorem appr_one_lacunaryTriangular (p : ℕ) [Fact p.Prime] :
    (PadicInt.lacunaryTriangular p).appr 1 = 1 := by
  rw [← PadicInt.digit_zero]
  simpa using PadicInt.lacunaryTriangular_digit_triangular (p := p) 0

/-- Second canonical truncation $s_2(\sum_{k=0}^\infty p^{k(k+1)/2}) = 1 + p$ of
`PadicInt.lacunaryTriangular p`. -/
@[scoped simp]
theorem appr_two_lacunaryTriangular (p : ℕ) [Fact p.Prime] :
    (PadicInt.lacunaryTriangular p).appr 2 = 1 + p := by
  have hd1 : (PadicInt.lacunaryTriangular p).digit 1 = 1 := by
    simpa using PadicInt.lacunaryTriangular_digit_triangular (p := p) 1
  rw [PadicInt.appr_succ_eq_add_digit_mul_pow, appr_one_lacunaryTriangular, hd1, pow_one, one_mul]

/-- Third canonical truncation $s_3(\sum_{k=0}^\infty p^{k(k+1)/2}) = 1 + p$ of
`PadicInt.lacunaryTriangular p` (since $2$ is not a triangular number). -/
@[scoped simp]
theorem appr_three_lacunaryTriangular (p : ℕ) [Fact p.Prime] :
    (PadicInt.lacunaryTriangular p).appr 3 = 1 + p := by
  have hd2 : (PadicInt.lacunaryTriangular p).digit 2 = 0 := by
    refine PadicInt.lacunaryTriangular_digit_eq_zero_of_forall_ne fun k hk ↦ ?_
    rcases k with _ | _ | _ | k
    · norm_num at hk
    · norm_num at hk
    · norm_num at hk
    · have hmul : 12 ≤ (k + 3) * (k + 4) := by nlinarith
      change (k + 3) * (k + 4) / 2 = 2 at hk
      omega
  rw [PadicInt.appr_succ_eq_add_digit_mul_pow, appr_two_lacunaryTriangular, hd2, zero_mul, add_zero]

/-- At $n = 0$, `padicFrac p (PadicInt.lacunaryTriangular p) 0 = 1 / p`. -/
theorem padicFrac_lacunaryTriangular_zero (p : ℕ) [Fact p.Prime] :
    padicFrac p (PadicInt.lacunaryTriangular p) 0 = 1 / (p : ℝ) := by
  rw [padicFrac, appr_one_lacunaryTriangular, pow_one, Nat.cast_one]

/-- At $n = 1$, `padicFrac p (PadicInt.lacunaryTriangular p) 1 = (1 + p) / p ^ 2`. -/
theorem padicFrac_lacunaryTriangular_one (p : ℕ) [Fact p.Prime] :
    padicFrac p (PadicInt.lacunaryTriangular p) 1 = (1 + (p : ℝ)) / ((p : ℝ) ^ 2) := by
  rw [padicFrac, appr_two_lacunaryTriangular]
  push_cast
  rfl

/-- At $n = 2$, `padicFrac p (PadicInt.lacunaryTriangular p) 2 = (1 + p) / p ^ 3`. -/
theorem padicFrac_lacunaryTriangular_two (p : ℕ) [Fact p.Prime] :
    padicFrac p (PadicInt.lacunaryTriangular p) 2 = (1 + (p : ℝ)) / ((p : ℝ) ^ 3) := by
  rw [padicFrac, appr_three_lacunaryTriangular]
  push_cast
  rfl

/-- At every triangular index $k(k+1)/2$, the floor digit extraction on `lacunaryTriangular p`
evaluates to $1$. -/
theorem natFloor_mul_padicFrac_lacunaryTriangular_triangular (p : ℕ) [Fact p.Prime] (k : ℕ) :
    ⌊(p : ℝ) * padicFrac p (PadicInt.lacunaryTriangular p) (k * (k + 1) / 2)⌋₊ = 1 := by
  rw [natFloor_mul_padicFrac, PadicInt.lacunaryTriangular_digit_triangular]

/-- At the non-triangular index $n = 2$, the floor digit extraction on `lacunaryTriangular p`
evaluates to $0$. -/
theorem natFloor_mul_padicFrac_lacunaryTriangular_two (p : ℕ) [Fact p.Prime] :
    ⌊(p : ℝ) * padicFrac p (PadicInt.lacunaryTriangular p) 2⌋₊ = 0 := by
  have h3 := appr_three_lacunaryTriangular p
  rw [PadicInt.appr_succ_eq_add_digit_mul_pow, appr_two_lacunaryTriangular] at h3
  have hp2_pos : 0 < p ^ 2 := pow_pos (Fact.out : p.Prime).pos 2
  have hd2 : (PadicInt.lacunaryTriangular p).digit 2 = 0 := by nlinarith
  rw [natFloor_mul_padicFrac, hd2]

/-- The lacunary triangular series `PadicInt.lacunaryTriangular p` is a unit in $\mathbb{Z}_p$. -/
theorem isUnit_lacunaryTriangular (p : ℕ) [Fact p.Prime] :
    IsUnit (PadicInt.lacunaryTriangular p) := by
  by_contra hnu
  have hdvd : (p : ℤ_[p]) ∣ PadicInt.lacunaryTriangular p := PadicInt.not_isUnit_iff_dvd.mp hnu
  have hz : PadicInt.toZModPow 1 (PadicInt.lacunaryTriangular p) = 0 :=
    (PadicInt.toZModPow_eq_zero_iff_dvd 1 _).mpr (by rwa [pow_one])
  have hval := congrArg ZMod.val hz
  rw [PadicInt.val_toZModPow_eq_appr, appr_one_lacunaryTriangular, ZMod.val_zero] at hval
  exact one_ne_zero hval

/-- The $p$-adic valuation of `PadicInt.lacunaryTriangular p` equals $0$. -/
@[scoped simp]
theorem valuation_lacunaryTriangular (p : ℕ) [Fact p.Prime] :
    (PadicInt.lacunaryTriangular p).valuation = 0 :=
  PadicInt.valuation_eq_zero_of_isUnit (isUnit_lacunaryTriangular p)

/-- Multiplying `PadicInt.lacunaryTriangular p` by $p$ has $p$-adic valuation $1$. -/
@[scoped simp]
theorem valuation_p_mul_lacunaryTriangular (p : ℕ) [Fact p.Prime] :
    ((p : ℤ_[p]) * PadicInt.lacunaryTriangular p).valuation = 1 := by
  rw [← pow_one (p : ℤ_[p]),
    PadicInt.valuation_p_pow_mul 1 _ (isUnit_lacunaryTriangular p).ne_zero,
    valuation_lacunaryTriangular, add_zero]

/-- **Joint non-vacuity witness for Washington's digit-and-tail window extraction**: for every
prime $p$, the irrational element $\alpha = \mathrm{lacunaryTriangular}(p) \in \mathbb{Z}_p$
simultaneously inhabits all hypotheses of `digit_eq_and_abs_padicTailFrac_sub_lt_of_mem_image_Ioo`
at $n = 1$, $c = 1$, $t = 1/p$, and $\varepsilon = 1/(2p)$. -/
theorem exists_irrational_digit_tail_window_witness (p : ℕ) [Fact p.Prime] :
    ∃ (α : ℤ_[p]) (c : ℕ) (t ε : ℝ),
      ((α : ℚ_[p]) ∉ Set.range (Rat.cast : ℚ → ℚ_[p])) ∧
      c < p ∧ t ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < ε ∧ 0 < t - ε ∧ t + ε < 1 ∧
      (padicFrac p α 1 : AddCircle (1 : ℝ)) ∈
        QuotientAddGroup.mk '' Set.Ioo (((c : ℝ) + t - ε) / (p : ℝ))
          (((c : ℝ) + t + ε) / (p : ℝ)) ∧
      α.digit 1 = c ∧ |padicTailFrac p α 1 - t| < ε := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  let α : ℤ_[p] := PadicInt.lacunaryTriangular p
  let t : ℝ := 1 / (p : ℝ)
  let ε : ℝ := 1 / (2 * (p : ℝ))
  have hc : 1 < p := (Fact.out : p.Prime).one_lt
  have ht : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨div_pos one_pos hp_pos, (div_lt_one hp_pos).mpr (by linarith)⟩
  have hε : 0 < ε := div_pos one_pos (by positivity)
  have ht_lo : 0 < t - ε := by
    dsimp only [t, ε]
    have hdiff : 1 / (p : ℝ) - 1 / (2 * (p : ℝ)) = 1 / (2 * (p : ℝ)) := by
      field_simp
      ring
    rwa [hdiff]
  have ht_hi : t + ε < 1 := by
    dsimp only [t, ε]
    have hsum : 1 / (p : ℝ) + 1 / (2 * (p : ℝ)) = 3 / (2 * (p : ℝ)) := by
      field_simp
      ring
    rw [hsum, div_lt_one (by positivity)]
    linarith
  have hdig : α.digit 1 = 1 := by
    simpa [α] using PadicInt.lacunaryTriangular_digit_triangular (p := p) 1
  have htail : |padicTailFrac p α 1 - t| < ε := by
    have htail_eq : padicTailFrac p α 1 = t :=
      (padicTailFrac_succ p α 0).trans (padicFrac_lacunaryTriangular_zero p)
    rw [htail_eq, sub_self, abs_zero]
    exact hε
  exact ⟨α, 1, t, ε, PadicInt.coe_lacunaryTriangular_notMem_range_ratCast, hc, ht, hε, ht_lo,
    ht_hi, mem_image_Ioo_of_digit_eq_of_abs_padicTailFrac_sub_lt p α 1 1 t ε hdig htail, hdig,
    htail⟩

/-- **Joint non-vacuity witness for the Ferrero--Washington sector floor and CRT congruence**: at
$p = 2$, $M = 3$, and $k = 2 < 3$, the irrational dyadic series
$z = \mathrm{lacunaryTriangular}(2) \in \mathbb{Z}_2$ simultaneously inhabits the open sector
$(2/3, 1) \bmod 1$ at $n = 1$ with nonzero `ZMod 3` residue $s_2(3 z) \equiv 1 \pmod 3$. -/
theorem exists_sector_floor_crt_witness :
    ∃ (z : ℤ_[2]) (M k : ℕ),
      ((z : ℚ_[2]) ∉ Set.range (Rat.cast : ℚ → ℚ_[2])) ∧ k < M ∧
      (padicFrac 2 z 1 : AddCircle (1 : ℝ)) ∈
        QuotientAddGroup.mk '' Set.Ioo ((k : ℝ) / (M : ℝ)) (((k + 1 : ℕ) : ℝ) / (M : ℝ)) ∧
      (M * z.appr 2) / (2 ^ 2) = k ∧
      (((M : ℤ_[2]) * z).appr 2 : ZMod M) = -(k : ZMod M) * ((2 : ZMod M) ^ 2) ∧
      (((M : ℤ_[2]) * z).appr 2 : ZMod M) ≠ 0 := by
  let z : ℤ_[2] := PadicInt.lacunaryTriangular 2
  have hk : 2 < 3 := by decide
  have hfrac : padicFrac 2 z 1 = (3 : ℝ) / 4 := by
    dsimp [z]
    rw [padicFrac_lacunaryTriangular_one]
    norm_num
  have hmem : (padicFrac 2 z 1 : AddCircle (1 : ℝ)) ∈
      QuotientAddGroup.mk '' Set.Ioo ((2 : ℝ) / (3 : ℝ)) (((2 + 1 : ℕ) : ℝ) / (3 : ℝ)) := by
    refine ⟨padicFrac 2 z 1, ?_, rfl⟩
    rw [hfrac]
    exact ⟨by norm_num, by norm_num⟩
  obtain ⟨hdiv, hcrt⟩ := sector_floor_and_zmod_appr_of_padicFrac_mem_sector 2 hk z 1 hmem
  have hne : ((((3 : ℕ) : ℤ_[2]) * z).appr 2 : ZMod 3) ≠ 0 := by
    rw [hcrt]
    decide
  exact ⟨z, 3, 2, PadicInt.coe_lacunaryTriangular_notMem_range_ratCast, hk, hmem, hdiv, hcrt, hne⟩

/-- **Joint non-vacuity witness for the finite-level $L^2$ Weyl sum bound with positive valuation**:
for every prime $p$, the irrational element $\gamma = p \cdot \mathrm{lacunaryTriangular}(p)$ has
$\gamma \neq 0$ and $v_p(\gamma) = 1 > 0$, simultaneously inhabiting all hypotheses of
`mean_sq_padicLevelWeylAvg_le` with strictly sub-unit bound $(2 + 2(N + 1))/(N + 1)^2 < 1$ for all
$N \ge 2$ and $L = N + 1$. -/
theorem exists_pos_valuation_weyl_mean_sq_witness (p : ℕ) [Fact p.Prime] :
    ∃ γ : ℤ_[p],
      ((γ : ℚ_[p]) ∉ Set.range (Rat.cast : ℚ → ℚ_[p])) ∧
      γ ≠ 0 ∧ γ.valuation = 1 ∧
      ∀ N ≥ 2,
        ((p : ℝ) ^ (N + 1))⁻¹ *
          (∑ a : ZMod (p ^ (N + 1)), ‖padicLevelWeylAvg p (N + 1) γ N a‖ ^ 2) < 1 := by
  let γ : ℤ_[p] := (p : ℤ_[p]) * PadicInt.lacunaryTriangular p
  have hp_ne : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hγ_ne : γ ≠ 0 := mul_ne_zero hp_ne (isUnit_lacunaryTriangular p).ne_zero
  have hγ_irr : ((γ : ℚ_[p]) ∉ Set.range (Rat.cast : ℚ → ℚ_[p])) := by
    rintro ⟨q, hq⟩
    apply PadicInt.coe_lacunaryTriangular_notMem_range_ratCast (p := p)
    refine ⟨q / (p : ℚ), ?_⟩
    have hpq_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    have hcoe : (γ : ℚ_[p]) = (p : ℚ_[p]) * (PadicInt.lacunaryTriangular p : ℚ_[p]) := by
      change (((p : ℤ_[p]) * PadicInt.lacunaryTriangular p : ℤ_[p]) : ℚ_[p]) = _
      rw [PadicInt.coe_mul, PadicInt.coe_natCast]
    rw [Rat.cast_div, Rat.cast_natCast, hq, hcoe, mul_div_cancel_left₀ _ hpq_ne]
  have hγ_val : γ.valuation = 1 := valuation_p_mul_lacunaryTriangular p
  refine ⟨γ, hγ_irr, hγ_ne, hγ_val, fun N hN ↦ ?_⟩
  have hle := mean_sq_padicLevelWeylAvg_le p hγ_ne N (N + 1) le_rfl
  rw [hγ_val, Nat.cast_one] at hle
  refine hle.trans_lt ?_
  have hN_real : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hden_pos : (0 : ℝ) < ((N : ℝ) + 1) ^ 2 := by positivity
  rw [div_lt_one hden_pos]
  nlinarith

/-- At frequency $\gamma = 0 \in \mathbb{Z}_p$, every finite-level Ces\`aro Weyl average equals $1$
for all $L, N \in \mathbb{N}$ and all $a \in \mathrm{ZMod}(p^L)$. -/
@[scoped simp]
theorem padicLevelWeylAvg_zero_freq (p : ℕ) [Fact p.Prime] (L N : ℕ) (a : ZMod (p ^ L)) :
    padicLevelWeylAvg p L 0 N a = 1 := by
  have hN0 : ((N : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
  rw [padicLevelWeylAvg]
  have hterm : ∀ n ∈ Finset.range (N + 1),
      fourier 1 ((((a.val * (0 : ℤ_[p]).appr (n + 1)) : ℝ) / ((p : ℝ) ^ (n + 1)) : ℝ) :
        AddCircle (1 : ℝ)) = 1 := fun n _ ↦ by
    have h0 : (0 : ℤ_[p]).appr (n + 1) = 0 := by
      simpa using PadicInt.appr_natCast (p := p) 0 (n + 1)
    rw [h0, Nat.cast_zero, mul_zero, zero_div, QuotientAddGroup.mk_zero, fourier_eval_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    Nat.cast_add, Nat.cast_one, inv_mul_cancel₀ hN0]

/-- **Sharpness of $\gamma \neq 0$ (constant unit mean square at $\gamma = 0$)**: when
$\gamma = 0$, the finite-level `ZMod (p ^ L)` $L^2$ Weyl mean square equals $1$ for all $N, L$. -/
theorem mean_sq_fourier_appr_zero_eq_one (p : ℕ) [Fact p.Prime] (N L : ℕ) :
    ((p : ℝ) ^ L)⁻¹ * (∑ a : ZMod (p ^ L),
      ‖((N + 1 : ℂ))⁻¹ * ∑ n ∈ Finset.range (N + 1),
        fourier 1 ((((a.val * (0 : ℤ_[p]).appr (n + 1)) : ℝ) / ((p : ℝ) ^ (n + 1)) : ℝ) :
          AddCircle (1 : ℝ))‖ ^ 2) = 1 := by
  change ((p : ℝ) ^ L)⁻¹ * (∑ a : ZMod (p ^ L), ‖padicLevelWeylAvg p L 0 N a‖ ^ 2) = 1
  simp_rw [padicLevelWeylAvg_zero_freq, norm_one, one_pow]
  have hpL_ne : (p : ℝ) ^ L ≠ 0 := pow_ne_zero L (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one, Nat.cast_pow,
    inv_mul_cancel₀ hpL_ne]

/-- **Sharpness of $\gamma \neq 0$ (violation of the `mean_sq_fourier_appr_le` bound)**: at
$\gamma = 0$, $N = 2$, and $L = 3 \ge N + 1$, the finite-level $L^2$ Weyl mean square ($= 1$)
strictly exceeds $(2 v_p(0)^2 + 2(N + 1)) / (N + 1)^2 = 2/3$. -/
theorem mean_sq_fourier_appr_zero_gt_bound (p : ℕ) [Fact p.Prime] :
    (2 * ((0 : ℤ_[p]).valuation : ℝ) ^ 2 + 2 * (2 + 1 : ℝ)) / ((2 + 1 : ℝ) ^ 2) <
      ((p : ℝ) ^ 3)⁻¹ * (∑ a : ZMod (p ^ 3),
        ‖((2 + 1 : ℂ))⁻¹ * ∑ n ∈ Finset.range (2 + 1),
          fourier 1 ((((a.val * (0 : ℤ_[p]).appr (n + 1)) : ℝ) / ((p : ℝ) ^ (n + 1)) : ℝ) :
            AddCircle (1 : ℝ))‖ ^ 2) := by
  have hrhs : ((p : ℝ) ^ 3)⁻¹ * (∑ a : ZMod (p ^ 3),
      ‖((2 + 1 : ℂ))⁻¹ * ∑ n ∈ Finset.range (2 + 1),
        fourier 1 ((((a.val * (0 : ℤ_[p]).appr (n + 1)) : ℝ) / ((p : ℝ) ^ (n + 1)) : ℝ) :
          AddCircle (1 : ℝ))‖ ^ 2) = 1 := by simpa using mean_sq_fourier_appr_zero_eq_one p 2 3
  rw [hrhs, PadicInt.valuation_zero]
  norm_num

/-- **Sharpness of $\gamma \neq 0$ (non-decay as $N \to \infty$)**: at $\gamma = 0$, the
finite-level $L^2$ Weyl mean square does not converge to $0$ along any level schedule $L$. -/
theorem not_tendsto_mean_sq_padicLevelWeylAvg_zero_of_eq_zero (p : ℕ) [Fact p.Prime]
    (L : ℕ → ℕ) :
    ¬ Tendsto (fun N ↦ ((p : ℝ) ^ (L N))⁻¹ *
        ∑ a : ZMod (p ^ (L N)), ‖padicLevelWeylAvg p (L N) 0 N a‖ ^ 2) atTop (nhds 0) := by
  have heq : (fun N ↦ ((p : ℝ) ^ (L N))⁻¹ *
      ∑ a : ZMod (p ^ (L N)), ‖padicLevelWeylAvg p (L N) 0 N a‖ ^ 2) = fun _ ↦ (1 : ℝ) :=
    funext fun N ↦ mean_sq_fourier_appr_zero_eq_one p N (L N)
  rw [heq]
  intro ht
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds ht
  norm_num at h10

/-- **Sharpness of open-sector hypothesis in `nat_div_appr_eq_of_padicFrac_mem_sector`**: at the
upper boundary $(k + 1)/M$ of $[k/M, (k + 1)/M]$ ($p = 2, M = 2, k = 0, z = 2 \in \mathbb{Z}_2,
n = 1$), the quotient $(M \cdot s_2(z)) / 2^2$ equals $1 \neq k$. -/
theorem sector_floor_upper_endpoint_ne :
    let z : ℤ_[2] := 2
    (padicFrac 2 z 1 : AddCircle (1 : ℝ)) ∈
        QuotientAddGroup.mk '' Set.Icc ((0 : ℝ) / (2 : ℝ)) (((0 + 1 : ℕ) : ℝ) / (2 : ℝ)) ∧
      (2 * z.appr (1 + 1)) / (2 ^ (1 + 1)) ≠ 0 := by
  dsimp only
  have happr : (2 : ℤ_[2]).appr 2 = 2 := by simpa using PadicInt.appr_natCast (p := 2) 2 2
  refine ⟨⟨padicFrac 2 (2 : ℤ_[2]) 1, ?_, rfl⟩, ?_⟩
  · rw [padicFrac, happr]
    exact ⟨by norm_num, by norm_num⟩
  · rw [happr]
    decide

end WitnessesAndSharpness

end Iwasawa.WeylTorusEquidistribution
