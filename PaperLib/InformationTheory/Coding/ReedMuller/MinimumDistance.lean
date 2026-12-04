module

public import PaperLib.InformationTheory.Coding.ReedMuller.Basic
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import Mathlib.FieldTheory.Finite.Basic

/-!
# Kasami–Lin–Peterson Minimum Hamming Distance Formula of Generalized Reed–Muller Codes

This module establishes the exact minimum Hamming distance of generalized $q$-ary Reed–Muller
codes $\mathcal{R}_q(r, n)$ over a finite field $F$ of cardinality $q = \lvert F\rvert$, proved by
Kasami, Lin, and Peterson (1968) and Delsarte, Goethals, and MacWilliams (1970), together with its
specialization to the affine plane $n = 2$ (Paterson 2000) and concrete examples over
$\mathbb{F}_5$.

For $r \in \mathbb{Z}$ and $n \in \mathbb{N}$ over a finite field $F$ ($q = \lvert F\rvert \ge 2$):
* when $r < 0$, $\mathcal{R}_q(r, n) = \bot$ has minimum distance $0$;
* when $r \ge n(q - 1)$, $\mathcal{R}_q(r, n) = \top$ has minimum distance $1$;
* when $0 \le r < n(q - 1)$ with Euclidean division $r = a(q - 1) + b$ ($0 \le a < n$,
  $0 \le b < q - 1$), the minimum Hamming distance of $\mathcal{R}_q(r, n)$ is
  $(q - b) q^{n - 1 - a}$.

## Main declarations

* `Coding.reedMullerMinDistFormula`, `Coding.reedMullerMinDistFormula_def`,
  `Coding.reedMullerMinDistFormula_of_le_one`, `Coding.reedMullerMinDistFormula_of_neg`,
  `Coding.reedMullerMinDistFormula_neg_one`, `Coding.reedMullerMinDistFormula_of_ge`,
  `Coding.reedMullerMinDistFormula_of_lt`, `Coding.reedMullerMinDistFormula_natCast_of_lt`,
  `Coding.reedMullerMinDistFormula_of_div_mod`,
  `Coding.reedMullerMinDistFormula_natCast_of_div_mod`,
  `Coding.reedMullerMinDistFormula_of_lt_sub_one`,
  `Coding.reedMullerMinDistFormula_natCast_of_lt_sub_one`,
  `Coding.reedMullerMinDistFormula_zero`, `Coding.reedMullerMinDistFormula_pos`,
  `Coding.reedMullerMinDistFormula_anti`, `Coding.reedMullerMinDistFormula_succ_add_le`.
* `Coding.mem_reedMullerCode_natCast_iff_reduced`, `Coding.mem_reedMullerCode_natCast_iff`,
  `Coding.totalDegree_reducedMvPolyEvalEquiv_symm_le_iff`.
* `Coding.reedMullerMinDistFormula_totalDegree_le_hammingNorm`,
  `Coding.reedMullerMinDistFormula_le_hammingNorm_evalFuncLinearMap`.
* `Coding.reedMullerFactorPoly`, `Coding.reedMullerFactorPoly_def`,
  `Coding.reedMullerFactorPoly_mem_reducedMvPolySubmodule`,
  `Coding.totalDegree_reedMullerFactorPoly_le`,
  `Coding.hammingNorm_evalFuncLinearMap_reedMullerFactorPoly`,
  `Coding.reedMullerMinWeightPoly`, `Coding.reedMullerMinWeightPoly_mem_reducedMvPolySubmodule`,
  `Coding.totalDegree_reedMullerMinWeightPoly_le`,
  `Coding.evalFuncLinearMap_reedMullerMinWeightPoly_mem`,
  `Coding.hammingNorm_evalFuncLinearMap_reedMullerMinWeightPoly`,
  `Coding.reedMullerMinWeightPoly_ne_zero`,
  `Coding.exists_mem_reducedMvPolySubmodule_hammingNorm_eq`.
* `Coding.hammingMinDist_reedMullerCode`.
* `Coding.hammingMinDist_reedMullerCode_two`,
  `Coding.hammingMinDist_reedMullerCode_two_of_div_mod`,
  `Coding.hammingMinDist_reedMullerCode_two_regimes`,
  `Coding.hammingMinDist_reedMullerCode_zmod_five_two_two`,
  `Coding.hammingMinDist_reedMullerCode_zmod_five_six_two`,
  `Coding.hammingMinDist_reedMullerCode_zmod_five_eight_two`.
-/

public section

open Finset MvPolynomial Submodule
open scoped BigOperators

namespace Coding

open TauCeti

/-! ### 1. Explicit Kasami–Lin–Peterson minimum-distance target formula and regimes -/

section Formula

/-- Explicit Kasami–Lin–Peterson minimum Hamming distance target formula $\Delta_q(r, n)$ for a
generalized $q$-ary Reed–Muller code of order $r \in \mathbb{Z}$ in $n$ variables:
* $0$ when $q \le 1$ or $r < 0$;
* $1$ when $2 \le q$ and $n(q - 1) \le r$;
* $(q - (r \bmod (q - 1))) \cdot q^{n - 1 - \lfloor r / (q - 1)\rfloor}$ when $2 \le q$ and
  $0 \le r < n(q - 1)$. -/
def reedMullerMinDistFormula (q n : ℕ) (r : ℤ) : ℕ :=
  if q ≤ 1 ∨ r < 0 then 0
  else if (n * (q - 1) : ℤ) ≤ r then 1
  else (q - r.toNat % (q - 1)) * q ^ (n - 1 - r.toNat / (q - 1))

/-- Definitional piecewise formula for `Coding.reedMullerMinDistFormula`. -/
theorem reedMullerMinDistFormula_def (q n : ℕ) (r : ℤ) :
    reedMullerMinDistFormula q n r =
      if q ≤ 1 ∨ r < 0 then 0
      else if (n * (q - 1) : ℤ) ≤ r then 1
      else (q - r.toNat % (q - 1)) * q ^ (n - 1 - r.toNat / (q - 1)) :=
  (rfl)

private lemma natCast_mul_sub_one_eq (n q : ℕ) (hq : 1 ≤ q) :
    ((n * (q - 1) : ℕ) : ℤ) = (n * (q - 1) : ℤ) := by
  rw [Nat.cast_mul, Nat.cast_sub hq, Nat.cast_one]

/-- When `q ≤ 1`, `reedMullerMinDistFormula q n r` evaluates to `0`. -/
@[simp]
theorem reedMullerMinDistFormula_of_le_one {q : ℕ} (hq : q ≤ 1) (n : ℕ) (r : ℤ) :
    reedMullerMinDistFormula q n r = 0 := by
  rw [reedMullerMinDistFormula_def, ite_eq_left (Or.inl hq)]

/-- When `r < 0`, `reedMullerMinDistFormula q n r` evaluates to `0`. -/
@[simp]
theorem reedMullerMinDistFormula_of_neg {q n : ℕ} {r : ℤ} (hr : r < 0) :
    reedMullerMinDistFormula q n r = 0 := by
  rw [reedMullerMinDistFormula_def, ite_eq_left (Or.inr hr)]

/-- At order `-1`, `reedMullerMinDistFormula q n (-1)` is `0`. -/
theorem reedMullerMinDistFormula_neg_one (q n : ℕ) :
    reedMullerMinDistFormula q n (-1) = 0 :=
  reedMullerMinDistFormula_of_neg (by omega)

/-- High-degree saturation regime: when `2 ≤ q` and `(n * (q - 1) : ℤ) ≤ r`,
`reedMullerMinDistFormula q n r = 1`. -/
theorem reedMullerMinDistFormula_of_ge {q n : ℕ} {r : ℤ} (hq : 2 ≤ q)
    (hr : (n * (q - 1) : ℤ) ≤ r) :
    reedMullerMinDistFormula q n r = 1 := by
  have hr₀ : 0 ≤ r := by
    have hcast := natCast_mul_sub_one_eq n q (by omega)
    have hnonneg : (0 : ℤ) ≤ ((n * (q - 1) : ℕ) : ℤ) := Nat.cast_nonneg _
    omega
  rw [reedMullerMinDistFormula_def, ite_eq_right (by omega), ite_eq_left hr]

/-- Intermediate-degree regime: when `2 ≤ q` and `0 ≤ r < (n * (q - 1) : ℤ)`,
`reedMullerMinDistFormula q n r` is given by Euclidean division of `r.toNat` by `q - 1`. -/
theorem reedMullerMinDistFormula_of_lt {q n : ℕ} {r : ℤ} (hq : 2 ≤ q) (hr₀ : 0 ≤ r)
    (hr : r < (n * (q - 1) : ℤ)) :
    reedMullerMinDistFormula q n r =
      (q - r.toNat % (q - 1)) * q ^ (n - 1 - r.toNat / (q - 1)) := by
  rw [reedMullerMinDistFormula_def, ite_eq_right (by omega), ite_eq_right (not_le.mpr hr)]

/-- Natural-order intermediate-degree regime: when `2 ≤ q` and `k < n * (q - 1)`,
`reedMullerMinDistFormula q n k = (q - k % (q - 1)) * q ^ (n - 1 - k / (q - 1))`. -/
theorem reedMullerMinDistFormula_natCast_of_lt {q n k : ℕ} (hq : 2 ≤ q)
    (hk : k < n * (q - 1)) :
    reedMullerMinDistFormula q n k = (q - k % (q - 1)) * q ^ (n - 1 - k / (q - 1)) := by
  have hk_int : (k : ℤ) < (n * (q - 1) : ℤ) :=
    natCast_mul_sub_one_eq n q (by omega) ▸ Int.ofNat_lt.mpr hk
  simpa using reedMullerMinDistFormula_of_lt hq (Nat.cast_nonneg k) hk_int

/-- Euclidean-division regime: if `r = a * (q - 1) + b` in `ℤ` with `a < n` and `b < q - 1`, then
`reedMullerMinDistFormula q n r = (q - b) * q ^ (n - 1 - a)`. -/
theorem reedMullerMinDistFormula_of_div_mod {q n a b : ℕ} {r : ℤ}
    (hr : r = a * (q - 1) + b) (ha : a < n) (hb : b < q - 1) :
    reedMullerMinDistFormula q n r = (q - b) * q ^ (n - 1 - a) := by
  have hq : 2 ≤ q := by omega
  let k : ℕ := a * (q - 1) + b
  have hr_eq : r = (k : ℤ) := by
    rw [hr]; simp [k, Nat.cast_sub (show 1 ≤ q by omega)]
  have hk_lt : k < n * (q - 1) := by
    calc
      k < a * (q - 1) + (q - 1) := by omega
      _ = (a + 1) * (q - 1) := by ring
      _ ≤ n * (q - 1) := Nat.mul_le_mul_right (q - 1) ha
  have hcomm : k = b + (q - 1) * a := by change a * (q - 1) + b = b + (q - 1) * a; ring
  have hdiv : k / (q - 1) = a := by
    rw [hcomm, Nat.add_mul_div_left b a (by omega), Nat.div_eq_of_lt hb, zero_add]
  have hmod : k % (q - 1) = b := by
    rw [hcomm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
  rw [hr_eq, reedMullerMinDistFormula_natCast_of_lt hq hk_lt, hdiv, hmod]

/-- Natural-number Euclidean-division regime: if `k = a * (q - 1) + b` with `a < n` and
`b < q - 1`, then `reedMullerMinDistFormula q n k = (q - b) * q ^ (n - 1 - a)`. -/
theorem reedMullerMinDistFormula_natCast_of_div_mod {q n k a b : ℕ}
    (hk : k = a * (q - 1) + b) (ha : a < n) (hb : b < q - 1) :
    reedMullerMinDistFormula q n k = (q - b) * q ^ (n - 1 - a) := by
  refine reedMullerMinDistFormula_of_div_mod ?_ ha hb
  rw [hk, Nat.cast_add, natCast_mul_sub_one_eq a q (by omega)]

/-- Low-degree regime: when `1 ≤ n` and `0 ≤ r < (q - 1 : ℤ)`,
`reedMullerMinDistFormula q n r = (q - r.toNat) * q ^ (n - 1)`. -/
theorem reedMullerMinDistFormula_of_lt_sub_one {q n : ℕ} {r : ℤ} (hn : 1 ≤ n) (hr₀ : 0 ≤ r)
    (hr : r < (q - 1 : ℤ)) :
    reedMullerMinDistFormula q n r = (q - r.toNat) * q ^ (n - 1) := by
  have hlt : r.toNat < q - 1 := by omega
  have hr_eq : r = (0 : ℕ) * (q - 1) + (r.toNat : ℤ) := by
    have := Int.toNat_of_nonneg hr₀
    omega
  simpa using reedMullerMinDistFormula_of_div_mod hr_eq (by omega) hlt

/-- Natural-order low-degree regime: when `1 ≤ n` and `k < q - 1`,
`reedMullerMinDistFormula q n k = (q - k) * q ^ (n - 1)`. -/
theorem reedMullerMinDistFormula_natCast_of_lt_sub_one {q n k : ℕ} (hn : 1 ≤ n)
    (hk : k < q - 1) :
    reedMullerMinDistFormula q n k = (q - k) * q ^ (n - 1) := by
  simpa using reedMullerMinDistFormula_natCast_of_div_mod (a := 0) (b := k) (by simp) (by omega) hk

/-- At degree order `0` with `2 ≤ q`, `reedMullerMinDistFormula q n 0 = q ^ n` for every
`n : ℕ` (including `n = 0`). -/
@[simp]
theorem reedMullerMinDistFormula_zero {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    reedMullerMinDistFormula q n 0 = q ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [reedMullerMinDistFormula_of_ge hq]
  · rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl,
      reedMullerMinDistFormula_natCast_of_lt_sub_one hn (by omega), Nat.sub_zero,
      ← pow_succ', Nat.sub_add_cancel hn]

/-- Whenever `2 ≤ q` and `0 ≤ r`, `reedMullerMinDistFormula q n r` is strictly positive. -/
theorem reedMullerMinDistFormula_pos {q n : ℕ} {r : ℤ} (hq : 2 ≤ q) (hr : 0 ≤ r) :
    0 < reedMullerMinDistFormula q n r := by
  by_cases hge : (n * (q - 1) : ℤ) ≤ r
  · rw [reedMullerMinDistFormula_of_ge hq hge]
    omega
  · rw [reedMullerMinDistFormula_of_lt hq hr (not_le.mp hge)]
    have hmod : r.toNat % (q - 1) < q - 1 := Nat.mod_lt _ (by omega)
    exact Nat.mul_pos (by omega) (Nat.pow_pos (by omega))

/-- Antitonicity of `reedMullerMinDistFormula` on nonnegative orders `0 ≤ r₁ ≤ r₂`. -/
theorem reedMullerMinDistFormula_anti {q n : ℕ} {r₁ r₂ : ℤ} (hr₀ : 0 ≤ r₁) (hr : r₁ ≤ r₂) :
    reedMullerMinDistFormula q n r₂ ≤ reedMullerMinDistFormula q n r₁ := by
  by_cases hq1 : q ≤ 1
  · simp [reedMullerMinDistFormula_of_le_one hq1]
  have hq : 2 ≤ q := by omega
  have hr₂₀ : 0 ≤ r₂ := hr₀.trans hr
  by_cases hge₂ : (n * (q - 1) : ℤ) ≤ r₂
  · rw [reedMullerMinDistFormula_of_ge hq hge₂]
    exact reedMullerMinDistFormula_pos hq hr₀
  have hlt₂ : r₂ < (n * (q - 1) : ℤ) := not_le.mp hge₂
  have hlt₁ : r₁ < (n * (q - 1) : ℤ) := lt_of_le_of_lt hr hlt₂
  rw [reedMullerMinDistFormula_of_lt hq hr₂₀ hlt₂, reedMullerMinDistFormula_of_lt hq hr₀ hlt₁]
  set k₁ := r₁.toNat; set k₂ := r₂.toNat
  have hk_le : k₁ ≤ k₂ := by omega
  set a₁ := k₁ / (q - 1); set b₁ := k₁ % (q - 1)
  set a₂ := k₂ / (q - 1); set b₂ := k₂ % (q - 1)
  have hb₁ : b₁ < q - 1 := Nat.mod_lt k₁ (by omega)
  have hb₂ : b₂ < q - 1 := Nat.mod_lt k₂ (by omega)
  have hk₂_lt : k₂ < n * (q - 1) := by
    have := natCast_mul_sub_one_eq n q (by omega); omega
  have ha₂ : a₂ < n := (Nat.div_lt_iff_lt_mul (by omega)).mpr hk₂_lt
  have ha_le : a₁ ≤ a₂ := Nat.div_le_div_right hk_le
  rcases eq_or_lt_of_le ha_le with ha_eq | ha_lt
  · rw [ha_eq]
    have hb_le : b₁ ≤ b₂ := by
      have h1 := Nat.div_add_mod k₁ (q - 1); have h2 := Nat.div_add_mod k₂ (q - 1)
      change (q - 1) * a₁ + b₁ = k₁ at h1; change (q - 1) * a₂ + b₂ = k₂ at h2
      rw [ha_eq] at h1; omega
    exact Nat.mul_le_mul_right _ (by omega)
  · have hexp : n - 1 - a₂ + 1 ≤ n - 1 - a₁ := by omega
    calc
      (q - b₂) * q ^ (n - 1 - a₂)
        ≤ q * q ^ (n - 1 - a₂) := Nat.mul_le_mul_right _ (by omega)
      _ = 1 * q ^ (n - 1 - a₂ + 1) := by rw [one_mul, pow_succ']
      _ ≤ 1 * q ^ (n - 1 - a₁) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hexp)
      _ ≤ (q - b₁) * q ^ (n - 1 - a₁) := Nat.mul_le_mul_right _ (by omega)

/-- Key inductive product inequality for the Kasami–Lin–Peterson lower bound: when `2 ≤ q`,
`d ≤ n * (q - 1)`, and `t ≤ q - 1`, one has
`reedMullerMinDistFormula q (n + 1) (d + t) ≤ (q - t) * reedMullerMinDistFormula q n d`. -/
theorem reedMullerMinDistFormula_succ_add_le {q n d t : ℕ} (hq : 2 ≤ q) (hd : d ≤ n * (q - 1))
    (ht : t ≤ q - 1) :
    reedMullerMinDistFormula q (n + 1) (d + t : ℕ) ≤
      (q - t) * reedMullerMinDistFormula q n d := by
  rcases eq_or_lt_of_le hd with rfl | hd_lt
  · have hd_ge : (n * (q - 1) : ℤ) ≤ ((n * (q - 1) : ℕ) : ℤ) :=
      (natCast_mul_sub_one_eq n q (by omega)).symm.le
    rw [reedMullerMinDistFormula_of_ge hq hd_ge, mul_one]
    rcases eq_or_lt_of_le ht with rfl | ht_lt
    · have htop := natCast_mul_sub_one_eq (n + 1) q (by omega)
      have hge : ((n + 1 : ℕ) * (q - 1) : ℤ) ≤ ((n * (q - 1) + (q - 1) : ℕ) : ℤ) :=
        htop ▸ Int.ofNat_le.mpr (by ring_nf; rfl)
      rw [reedMullerMinDistFormula_of_ge hq hge]; omega
    · rw [reedMullerMinDistFormula_natCast_of_div_mod (a := n) (b := t) rfl (by omega) ht_lt]
      simp
  · set a := d / (q - 1); set b := d % (q - 1)
    have hb : b < q - 1 := Nat.mod_lt d (by omega)
    have ha : a < n := (Nat.div_lt_iff_lt_mul (by omega)).mpr hd_lt
    have hd_eq : d = a * (q - 1) + b := by
      have h := Nat.div_add_mod d (q - 1); change (q - 1) * a + b = d at h; linarith
    rw [reedMullerMinDistFormula_natCast_of_div_mod hd_eq ha hb]
    by_cases hbt : b + t < q - 1
    · have hdt : d + t = a * (q - 1) + (b + t) := by omega
      rw [reedMullerMinDistFormula_natCast_of_div_mod hdt (by omega) hbt,
        show n + 1 - 1 - a = (n - 1 - a) + 1 by omega, pow_succ', ← mul_assoc, ← mul_assoc]
      refine Nat.mul_le_mul_right _ ?_
      have hle_int : ((q - (b + t) : ℕ) : ℤ) * q ≤ ((q - t : ℕ) : ℤ) * (q - b : ℕ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega),
          Nat.cast_add]
        nlinarith
      exact_mod_cast hle_int
    · set s : ℕ := b + t - (q - 1)
      have hs : s < q - 1 := by omega
      have hdt : d + t = (a + 1) * (q - 1) + s := by
        have hmul : (a + 1) * (q - 1) = a * (q - 1) + (q - 1) := by ring
        omega
      rw [reedMullerMinDistFormula_natCast_of_div_mod hdt (by omega) hs,
        show n + 1 - 1 - (a + 1) = n - 1 - a by omega, ← mul_assoc]
      refine Nat.mul_le_mul_right _ ?_
      have hle_int : ((q - s : ℕ) : ℤ) ≤ ((q - t : ℕ) : ℤ) * (q - b : ℕ) := by
        have hs_eq : (s : ℤ) = (b : ℤ) + t - (q - 1) := by omega
        rw [Nat.cast_sub (show s ≤ q by omega), Nat.cast_sub (show t ≤ q by omega),
          Nat.cast_sub (show b ≤ q by omega), hs_eq]
        nlinarith
      exact_mod_cast hle_int

end Formula

/-! ### 2. Reduced-polynomial degree characterization of `reedMullerCode` -/

section PolynomialCharacterization

/-- A function `c : (Fin n → F) → F` belongs to `reedMullerCode F (k : ℤ) n` (`k : ℕ`) if and only
if it is the evaluation of a polynomial in `reducedMvPolySubmodule F n` of total degree at most
`k`. -/
theorem mem_reedMullerCode_natCast_iff_reduced {F : Type*} [Field F] [Fintype F] {k n : ℕ}
    {c : (Fin n → F) → F} :
    c ∈ reedMullerCode F (k : ℤ) n ↔
      ∃ f ∈ reducedMvPolySubmodule F n, f.totalDegree ≤ k ∧ evalFuncLinearMap F n f = c := by
  constructor
  · intro hc
    let b := reedMullerCodeBasis F (k : ℤ) n
    let f : MvPolynomial (Fin n) F :=
      ∑ i : {i // i ∈ reducedExponentsLE (Fintype.card F) (k : ℤ) n},
        b.repr ⟨c, hc⟩ i • MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm i.1) (1 : F)
    refine ⟨f, ?_, ?_, ?_⟩
    · refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
      rw [mem_reducedMvPolySubmodule_iff]
      intro d hd j
      have hd' := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd)
      subst hd'
      simpa using (mem_reducedExponentsLE_iff.mp i.2).1 j
    · refine MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ ?_
      refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
      refine (MvPolynomial.totalDegree_monomial_le _ (1 : F)).trans ?_
      have hsum_eq :
          ((Finsupp.equivFunOnFinite.symm i.1).sum fun _ ↦ id) = ∑ j : Fin n, i.1 j := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
        rfl
      have hi_le := (mem_reducedExponentsLE_iff.mp i.2).2
      rw [← Nat.cast_sum] at hi_le
      omega
    · have hrepr := b.sum_repr ⟨c, hc⟩
      ext x
      have hx := congrFun (congrArg Subtype.val hrepr) x
      simp only [f, map_sum, map_smul, evalFuncLinearMap_monomial_one, Finset.sum_apply,
        Pi.smul_apply]
      simpa [Submodule.coe_sum, Submodule.coe_smul_of_tower, coe_reedMullerCodeBasis_apply,
        b] using hx
  · rintro ⟨f, _, hdeg, rfl⟩
    exact eval_mem_reedMullerCode_of_totalDegree_le F (f := f) hdeg

/-- Evaluation-image characterization: `c ∈ reedMullerCode F (k : ℤ) n` (`k : ℕ`) if and only if
`c = evalFuncLinearMap F n f` for some `f : MvPolynomial (Fin n) F` with `f.totalDegree ≤ k`. -/
theorem mem_reedMullerCode_natCast_iff {F : Type*} [Field F] [Fintype F] {k n : ℕ}
    {c : (Fin n → F) → F} :
    c ∈ reedMullerCode F (k : ℤ) n ↔
      ∃ f : MvPolynomial (Fin n) F, f.totalDegree ≤ k ∧ evalFuncLinearMap F n f = c :=
  ⟨fun hc ↦
    let ⟨f, _, hdeg, hfc⟩ := mem_reedMullerCode_natCast_iff_reduced.mp hc
    ⟨f, hdeg, hfc⟩,
    fun ⟨f, hdeg, hfc⟩ ↦ hfc ▸ eval_mem_reedMullerCode_of_totalDegree_le F (f := f) hdeg⟩

/-- Under the reduced evaluation isomorphism `reducedMvPolyEvalEquiv F n`, codewords of
`reedMullerCode F (k : ℤ) n` correspond to reduced polynomials of total degree at most `k`. -/
@[simp]
theorem totalDegree_reducedMvPolyEvalEquiv_symm_le_iff {F : Type*} [Field F] [Fintype F]
    {k n : ℕ} {c : (Fin n → F) → F} :
    ((reducedMvPolyEvalEquiv F n).symm c).1.totalDegree ≤ k ↔ c ∈ reedMullerCode F (k : ℤ) n := by
  rw [mem_reedMullerCode_natCast_iff_reduced]
  constructor
  · intro hdeg
    refine ⟨((reducedMvPolyEvalEquiv F n).symm c).1, ((reducedMvPolyEvalEquiv F n).symm c).2,
      hdeg, ?_⟩
    ext x
    rw [evalFuncLinearMap_apply]
    exact eval_reducedMvPolyEvalEquiv_symm F n c x
  · rintro ⟨f, hf_red, hdeg, rfl⟩
    have heq : (reducedMvPolyEvalEquiv F n).symm (evalFuncLinearMap F n f) = ⟨f, hf_red⟩ := by
      apply (reducedMvPolyEvalEquiv F n).injective
      ext x
      simp
    simpa [heq] using hdeg

end PolynomialCharacterization

/-! ### 3. Kasami–Lin–Peterson lower and upper bounds and exact minimum distance -/

section KasamiLinPeterson

private lemma totalDegree_le_of_mem_reducedMvPolySubmodule {F : Type*} [Field F] [Fintype F]
    {n : ℕ} {f : MvPolynomial (Fin n) F} (hf : f ∈ reducedMvPolySubmodule F n) :
    f.totalDegree ≤ n * (Fintype.card F - 1) := by
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun d hd ↦ ?_
  rw [Finsupp.sum_fintype d (fun _ e ↦ e) (fun _ ↦ rfl)]
  calc
    (∑ j : Fin n, d j) ≤ ∑ _j : Fin n, (Fintype.card F - 1) :=
      Finset.sum_le_sum fun j _ ↦ by
        have hj := mem_reducedMvPolySubmodule_iff.mp hf d hd j
        omega
    _ = n * (Fintype.card F - 1) := by simp

private lemma card_eval_ne_zero_univariate_ge {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (p : Polynomial F) (hp : p ≠ 0) (ht : p.natDegree < Fintype.card F) :
    Fintype.card F - p.natDegree ≤ #{x : F | p.eval x ≠ 0} := by
  have hpart :
      #{x : F | p.eval x = 0} + #{x : F | p.eval x ≠ 0} = Fintype.card F := by
    simpa [Finset.card_univ] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset F))
        (fun x : F ↦ p.eval x = 0)
  have hroots : #{x : F | p.eval x = 0} ≤ p.natDegree := by
    calc
      #{x : F | p.eval x = 0} ≤ #p.roots.toFinset := by
        refine Finset.card_le_card fun x hx ↦ ?_
        rw [Finset.mem_filter] at hx
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]
        exact hx.2
      _ ≤ Multiset.card p.roots := p.roots.toFinset_card_le
      _ ≤ p.natDegree := p.card_roots'
  omega

/-- **Kasami–Lin–Peterson weight lower bound** (sharp total-degree form): for every nonzero
reduced polynomial `f ∈ reducedMvPolySubmodule F n`, the Hamming weight of its evaluation on $F^n$
is at least `reedMullerMinDistFormula (Fintype.card F) n f.totalDegree`. -/
theorem reedMullerMinDistFormula_totalDegree_le_hammingNorm {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n : ℕ} {f : MvPolynomial (Fin n) F} (hred : f ∈ reducedMvPolySubmodule F n)
    (hf0 : f ≠ 0) :
    reedMullerMinDistFormula (Fintype.card F) n f.totalDegree ≤
      hammingNorm (evalFuncLinearMap F n f) := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  induction n with
  | zero =>
    have hge : ((0 : ℕ) * (Fintype.card F - 1) : ℤ) ≤ (f.totalDegree : ℤ) := by simp
    rw [reedMullerMinDistFormula_of_ge hq hge]
    have heval_ne : evalFuncLinearMap F 0 f ≠ 0 := fun heq ↦ hf0 <| congrArg Subtype.val
      (a₁ := (⟨f, hred⟩ : reducedMvPolySubmodule F 0)) (a₂ := 0) <|
      (reducedMvPolyEvalEquiv F 0).injective (by ext x; simpa using congrFun heq x)
    exact Nat.succ_le_of_lt (hammingNorm_pos_iff.mpr heval_ne)
  | succ n ih =>
    let p : Polynomial (MvPolynomial (Fin n) F) := MvPolynomial.finSuccEquiv F n f
    have hp0 : p ≠ 0 := (EmbeddingLike.map_ne_zero_iff (f := MvPolynomial.finSuccEquiv F n)).mpr hf0
    let t : ℕ := p.natDegree
    let g : MvPolynomial (Fin n) F := p.leadingCoeff
    have hg0 : g ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp0
    have ht_lt : t < Fintype.card F := by
      rw [show t = f.degreeOf 0 from MvPolynomial.natDegree_finSuccEquiv f]
      exact (mem_reducedMvPolySubmodule_iff_degreeOf_lt.mp hred) 0
    have hg_red : g ∈ reducedMvPolySubmodule F n := mem_reducedMvPolySubmodule_iff.mpr fun d hd j ↦
      by simpa using mem_reducedMvPolySubmodule_iff.mp hred (d.cons t)
          (MvPolynomial.mem_support_coeff_finSuccEquiv.mp hd) j.succ
    have hdeg_add : g.totalDegree + t ≤ f.totalDegree :=
      MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le f t hg0
    have hg_deg_le : g.totalDegree ≤ n * (Fintype.card F - 1) :=
      totalDegree_le_of_mem_reducedMvPolySubmodule hg_red
    have hih := ih hg_red hg0
    let consEquiv : F × (Fin n → F) ≃ (Fin (n + 1) → F) :=
      { toFun := fun xy ↦ Fin.cons xy.1 xy.2
        invFun := fun x ↦ (x 0, Fin.tail x)
        left_inv := fun xy ↦ by ext <;> simp
        right_inv := fun x ↦ Fin.cons_self_tail x }
    have hcount_split :
        hammingNorm (evalFuncLinearMap F (n + 1) f) =
          ∑ y : Fin n → F, #{x₀ : F | MvPolynomial.eval (Fin.cons x₀ y) f ≠ 0} := by
      rw [hammingNorm, Finset.card_filter, ← Equiv.sum_comp consEquiv, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.card_filter]
      exact Finset.sum_congr rfl fun x₀ _ ↦ by simp [consEquiv]
    have hfiber :
        ∀ y ∈ (Finset.univ.filter fun y : Fin n → F ↦ MvPolynomial.eval y g ≠ 0),
          Fintype.card F - t ≤ #{x₀ : F | MvPolynomial.eval (Fin.cons x₀ y) f ≠ 0} := by
      intro y hy
      have hyg : MvPolynomial.eval y g ≠ 0 := (Finset.mem_filter.mp hy).2
      let py : Polynomial F := p.map (MvPolynomial.eval y)
      have hpy_deg : py.natDegree = t :=
        Polynomial.natDegree_map_of_leadingCoeff_ne_zero (MvPolynomial.eval y) hyg
      have hpy_ne : py ≠ 0 := fun h0 ↦ hyg <| by
        have hlc : py.coeff t = MvPolynomial.eval y g := Polynomial.coeff_map _ t
        rw [← hlc, h0, Polynomial.coeff_zero]
      simp_rw [fun x₀ : F ↦ MvPolynomial.eval_eq_eval_mv_eval' y x₀ f]
      exact hpy_deg ▸ card_eval_ne_zero_univariate_ge py hpy_ne (hpy_deg ▸ ht_lt)
    have hprod_le :
        (Fintype.card F - t) * hammingNorm (evalFuncLinearMap F n g) ≤
          hammingNorm (evalFuncLinearMap F (n + 1) f) := by
      have hnorm_g :
          hammingNorm (evalFuncLinearMap F n g) = #{y : Fin n → F | MvPolynomial.eval y g ≠ 0} := by
        simp [hammingNorm]
      rw [hcount_split, hnorm_g]
      calc
        (Fintype.card F - t) * #{y : Fin n → F | MvPolynomial.eval y g ≠ 0}
          = ∑ _y ∈ Finset.univ.filter (fun y : Fin n → F ↦ MvPolynomial.eval y g ≠ 0),
              (Fintype.card F - t) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ y ∈ Finset.univ.filter (fun y : Fin n → F ↦ MvPolynomial.eval y g ≠ 0),
              #{x₀ : F | MvPolynomial.eval (Fin.cons x₀ y) f ≠ 0} := Finset.sum_le_sum hfiber
        _ ≤ ∑ y : Fin n → F, #{x₀ : F | MvPolynomial.eval (Fin.cons x₀ y) f ≠ 0} :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    calc
      reedMullerMinDistFormula (Fintype.card F) (n + 1) f.totalDegree
        ≤ reedMullerMinDistFormula (Fintype.card F) (n + 1) (g.totalDegree + t : ℕ) :=
          reedMullerMinDistFormula_anti (Nat.cast_nonneg _) (Int.ofNat_le.mpr hdeg_add)
      _ ≤ (Fintype.card F - t) * reedMullerMinDistFormula (Fintype.card F) n g.totalDegree :=
          reedMullerMinDistFormula_succ_add_le hq hg_deg_le (by omega)
      _ ≤ (Fintype.card F - t) * hammingNorm (evalFuncLinearMap F n g) :=
          Nat.mul_le_mul_left _ hih
      _ ≤ hammingNorm (evalFuncLinearMap F (n + 1) f) := hprod_le

/-- **Kasami–Lin–Peterson weight lower bound**: for any reduced polynomial
`f ∈ reducedMvPolySubmodule F n` with `f ≠ 0` and `f.totalDegree ≤ k`,
`reedMullerMinDistFormula (Fintype.card F) n k ≤ hammingNorm (evalFuncLinearMap F n f)`. -/
theorem reedMullerMinDistFormula_le_hammingNorm_evalFuncLinearMap {F : Type*} [Field F]
    [Fintype F] [DecidableEq F] {n k : ℕ} {f : MvPolynomial (Fin n) F}
    (hred : f ∈ reducedMvPolySubmodule F n) (hf0 : f ≠ 0) (hdeg : f.totalDegree ≤ k) :
    reedMullerMinDistFormula (Fintype.card F) n k ≤ hammingNorm (evalFuncLinearMap F n f) :=
  (reedMullerMinDistFormula_anti (Nat.cast_nonneg _) (Int.ofNat_le.mpr hdeg)).trans
    (reedMullerMinDistFormula_totalDegree_le_hammingNorm hred hf0)

/-- Explicit factored reduced polynomial in $n$ variables associated to a coordinate cutoff
$a \in \mathbb{N}$ and a root subset $B \subseteq F$:
$$\prod_{j : \mathrm{Fin}\, n} P_j(X_j), \qquad
P_j(X_j) = \begin{cases}
  1 - X_j^{q - 1} & \text{if } j < a,\\
  \prod_{c \in B} (X_j - c) & \text{if } j = a,\\
  1 & \text{if } j > a.
\end{cases}$$ -/
noncomputable def reedMullerFactorPoly (F : Type*) [Field F] [Fintype F] (n a : ℕ)
    (B : Finset F) : MvPolynomial (Fin n) F :=
  ∏ j : Fin n,
    if j.1 < a then 1 - MvPolynomial.X j ^ (Fintype.card F - 1)
    else if j.1 = a then ∏ c ∈ B, (MvPolynomial.X j - MvPolynomial.C c)
    else 1

/-- Definitional product formula for `Coding.reedMullerFactorPoly`. -/
theorem reedMullerFactorPoly_def (F : Type*) [Field F] [Fintype F] (n a : ℕ) (B : Finset F) :
    reedMullerFactorPoly F n a B =
      ∏ j : Fin n,
        if j.1 < a then 1 - MvPolynomial.X j ^ (Fintype.card F - 1)
        else if j.1 = a then ∏ c ∈ B, (MvPolynomial.X j - MvPolynomial.C c)
        else 1 :=
  (rfl)

private lemma degreeOf_sub_le_max {R σ : Type*} [CommRing R] (k : σ) (p q : MvPolynomial σ R) :
    (p - q).degreeOf k ≤ max (p.degreeOf k) (q.degreeOf k) := by
  rw [MvPolynomial.degreeOf_le_iff]; intro d hd; classical
  rw [sub_eq_add_neg] at hd
  rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with hp | hq
  · exact le_max_of_le_left ((MvPolynomial.degreeOf_le_iff.mp le_rfl) d hp)
  · exact le_max_of_le_right ((MvPolynomial.degreeOf_le_iff.mp le_rfl) d (by simpa using hq))

private lemma degreeOf_prod_le_sum {R σ ι : Type*} [CommRing R] (k : σ) (s : Finset ι)
    (P : ι → MvPolynomial σ R) :
    (∏ i ∈ s, P i).degreeOf k ≤ ∑ i ∈ s, (P i).degreeOf k := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s his ih =>
    rw [Finset.prod_cons, Finset.sum_cons]
    refine (Multiset.count_le_of_le k MvPolynomial.degrees_mul_le).trans ?_
    rw [Multiset.count_add, ← MvPolynomial.degreeOf_def, ← MvPolynomial.degreeOf_def]
    exact Nat.add_le_add_left ih _

private lemma degreeOf_X_sub_C_le {F : Type*} [Field F] {n : ℕ} (j l : Fin n) (c : F) :
    (MvPolynomial.X j - MvPolynomial.C c : MvPolynomial (Fin n) F).degreeOf l ≤
      if j = l then 1 else 0 := by
  have h1 : (MvPolynomial.X j - MvPolynomial.C c : MvPolynomial (Fin n) F).degreeOf l ≤
      (MvPolynomial.X j : MvPolynomial (Fin n) F).degreeOf l := by
    simpa [MvPolynomial.degreeOf_C] using
      degreeOf_sub_le_max l (MvPolynomial.X j : MvPolynomial (Fin n) F) (MvPolynomial.C c)
  refine h1.trans ?_
  split_ifs with hjl
  · subst hjl; exact (MvPolynomial.degreeOf_le_totalDegree _ _).trans (by simp)
  · rw [MvPolynomial.degreeOf_eq_sup, MvPolynomial.support_X]
    simp [Finsupp.single_eq_of_ne (Ne.symm hjl)]

private lemma totalDegree_neg_le {R σ : Type*} [CommRing R] (p : MvPolynomial σ R) :
    (-p).totalDegree ≤ p.totalDegree :=
  neg_one_smul R p ▸ MvPolynomial.totalDegree_smul_le (-1 : R) p

private lemma totalDegree_one_sub_X_pow_le {F : Type*} [Field F] {n : ℕ} (j : Fin n) (m : ℕ) :
    (1 - (MvPolynomial.X j : MvPolynomial (Fin n) F) ^ m).totalDegree ≤ m := by
  rw [sub_eq_add_neg]
  exact (MvPolynomial.totalDegree_add _ _).trans
    (max_le (by simp) ((totalDegree_neg_le _).trans (by simp)))

private lemma totalDegree_prod_X_sub_C_le {F : Type*} [Field F] {n : ℕ} (j : Fin n)
    (B : Finset F) :
    (∏ c ∈ B, (MvPolynomial.X j - MvPolynomial.C c : MvPolynomial (Fin n) F)).totalDegree ≤
      #B := by
  refine (MvPolynomial.totalDegree_finsetProd B _).trans ?_
  refine (Finset.sum_le_card_nsmul B _ 1 fun c _ ↦ ?_).trans (by simp)
  rw [sub_eq_add_neg]
  exact (MvPolynomial.totalDegree_add _ _).trans
    (max_le (by simp) ((totalDegree_neg_le _).trans (by simp)))

/-- Whenever `#B < Fintype.card F`, `reedMullerFactorPoly F n a B` is a reduced multivariate
polynomial. -/
theorem reedMullerFactorPoly_mem_reducedMvPolySubmodule {F : Type*} [Field F] [Fintype F]
    {n a : ℕ} {B : Finset F} (hB : #B < Fintype.card F) :
    reedMullerFactorPoly F n a B ∈ reducedMvPolySubmodule F n := by
  rw [mem_reducedMvPolySubmodule_iff_degreeOf_lt, reedMullerFactorPoly_def]
  intro l
  have hfactor : ∀ j : Fin n,
      (if j.1 < a then (1 - MvPolynomial.X j ^ (Fintype.card F - 1) : MvPolynomial (Fin n) F)
       else if j.1 = a then ∏ c ∈ B, (MvPolynomial.X j - MvPolynomial.C c)
       else 1).degreeOf l ≤
        if j = l then Fintype.card F - 1 else 0 := by
    intro j
    by_cases hjl : j = l
    · subst hjl; rw [ite_eq_left rfl]
      refine (MvPolynomial.degreeOf_le_totalDegree _ _).trans ?_
      split_ifs
      · exact totalDegree_one_sub_X_pow_le j _
      · exact (totalDegree_prod_X_sub_C_le j B).trans (by omega)
      · simp
    · rw [ite_eq_right hjl, Nat.le_zero]
      split_ifs
      · have hsub := degreeOf_sub_le_max l (1 : MvPolynomial (Fin n) F)
          ((MvPolynomial.X j : MvPolynomial (Fin n) F) ^ (Fintype.card F - 1))
        rw [MvPolynomial.degreeOf_one, zero_max] at hsub
        have hpow :
            ((MvPolynomial.X j : MvPolynomial (Fin n) F) ^ (Fintype.card F - 1)).degreeOf l ≤
              (Fintype.card F - 1) * (MvPolynomial.X j : MvPolynomial (Fin n) F).degreeOf l := by
          rw [MvPolynomial.degreeOf_def, MvPolynomial.degreeOf_def]
          simpa [Multiset.count_nsmul] using Multiset.count_le_of_le l
            (MvPolynomial.degrees_pow_le (p := (MvPolynomial.X j : MvPolynomial (Fin n) F))
              (n := Fintype.card F - 1))
        have hX0 : (MvPolynomial.X j : MvPolynomial (Fin n) F).degreeOf l = 0 := by
          rw [MvPolynomial.degreeOf_eq_sup, MvPolynomial.support_X]
          simp [Finsupp.single_eq_of_ne (Ne.symm hjl)]
        exact Nat.eq_zero_of_le_zero ((hsub.trans hpow).trans (by simp [hX0]))
      · have hprod := degreeOf_prod_le_sum l B
          (fun c ↦ (MvPolynomial.X j - MvPolynomial.C c : MvPolynomial (Fin n) F))
        have hsum0 : (∑ c ∈ B,
            (MvPolynomial.X j - MvPolynomial.C c : MvPolynomial (Fin n) F).degreeOf l) = 0 :=
          Finset.sum_eq_zero fun c _ ↦ Nat.eq_zero_of_le_zero
            (by simpa [hjl] using degreeOf_X_sub_C_le j l c)
        exact Nat.eq_zero_of_le_zero (hprod.trans (by rw [hsum0]))
      · exact MvPolynomial.degreeOf_one l
  have hle := (degreeOf_prod_le_sum l Finset.univ _).trans (Finset.sum_le_sum fun j _ ↦ hfactor j)
  have hsum : (∑ j : Fin n, if j = l then Fintype.card F - 1 else 0) = Fintype.card F - 1 := by simp
  have hpos : 1 ≤ Fintype.card F := Fintype.card_pos
  exact (hle.trans_eq hsum).trans_lt (by omega)

private lemma card_fin_lt_eq {n a : ℕ} (ha : a ≤ n) : #{j : Fin n | j.1 < a} = a := by
  have heq : #{j : Fin n | j.1 < a} = #(Finset.univ : Finset (Fin a)) :=
    Finset.card_bij (fun (j : Fin n) hj ↦ (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin a))
      (fun _ _ ↦ Finset.mem_univ _) (fun j₁ _ j₂ _ h ↦ Fin.ext (congrArg (Fin.val : Fin a → ℕ) h))
      (fun t _ ↦ ⟨⟨t.1, lt_of_lt_of_le t.2 ha⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.2⟩,
        rfl⟩)
  simpa using heq

private lemma card_fin_gt_eq {n a : ℕ} (ha : a < n) : #{j : Fin n | a < j.1} = n - 1 - a := by
  have heq : #{j : Fin n | a < j.1} = #(Finset.univ : Finset (Fin (n - 1 - a))) :=
    Finset.card_bij
      (fun (j : Fin n) hj ↦
        (⟨j.1 - (a + 1), by have := (Finset.mem_filter.mp hj).2; omega⟩ : Fin (n - 1 - a)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun j₁ hj₁ j₂ hj₂ h ↦ Fin.ext <| by
        have := (Finset.mem_filter.mp hj₁).2; have := (Finset.mem_filter.mp hj₂).2
        have hval := congrArg Fin.val h; dsimp at hval; omega)
      (fun t _ ↦ ⟨⟨a + 1 + t.1, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩)
  simpa using heq

/-- Total-degree bound for `reedMullerFactorPoly F n a B`: it is bounded by `n * (q - 1)` when
`n ≤ a`, and by `a * (q - 1) + #B` when `a < n`. -/
theorem totalDegree_reedMullerFactorPoly_le (F : Type*) [Field F] [Fintype F] (n a : ℕ)
    (B : Finset F) :
    (reedMullerFactorPoly F n a B).totalDegree ≤
      if n ≤ a then n * (Fintype.card F - 1) else a * (Fintype.card F - 1) + #B := by
  rw [reedMullerFactorPoly_def]
  have hprod := (MvPolynomial.totalDegree_finsetProd Finset.univ _).trans <|
    Finset.sum_le_sum fun (j : Fin n) _ ↦ by
      change (if j.1 < a then 1 - MvPolynomial.X j ^ (Fintype.card F - 1)
        else if j.1 = a then ∏ c ∈ B, (MvPolynomial.X j - MvPolynomial.C c)
        else (1 : MvPolynomial (Fin n) F)).totalDegree ≤
          if j.1 < a then Fintype.card F - 1 else if j.1 = a then #B else 0
      split_ifs
      · exact totalDegree_one_sub_X_pow_le j _
      · exact totalDegree_prod_X_sub_C_le j B
      · simp
  refine hprod.trans ?_
  split_ifs with hna
  · have hall : ∀ j ∈ (Finset.univ : Finset (Fin n)),
        (if j.1 < a then Fintype.card F - 1 else if j.1 = a then #B else 0) =
          Fintype.card F - 1 := fun j _ ↦ ite_eq_left (lt_of_lt_of_le j.2 hna)
    rw [Finset.sum_congr rfl hall]; simp
  · have ha : a < n := not_le.mp hna
    let j₀ : Fin n := ⟨a, ha⟩
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
    have hj₀ : (if j₀.1 < a then Fintype.card F - 1 else if j₀.1 = a then #B else 0) = #B := by
      simp [j₀]
    have herase :
        (∑ j ∈ Finset.univ.erase j₀,
            if j.1 < a then Fintype.card F - 1 else if j.1 = a then #B else 0) =
          ∑ j : Fin n, if j.1 < a then Fintype.card F - 1 else 0 := by
      rw [← Finset.add_sum_erase Finset.univ
        (fun j : Fin n ↦ if j.1 < a then Fintype.card F - 1 else 0) (Finset.mem_univ j₀)]
      have h0 : (if j₀.1 < a then Fintype.card F - 1 else 0) = 0 := by simp [j₀]
      rw [h0, zero_add]
      exact Finset.sum_congr rfl fun j hj ↦ by
        simp [show j.1 ≠ a from fun h ↦ (Finset.ne_of_mem_erase hj) (Fin.ext h)]
    rw [hj₀, herase, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      smul_eq_mul, card_fin_lt_eq ha.le, add_comm]

/-- Exact Hamming weight of `evalFuncLinearMap F n (reedMullerFactorPoly F n a B)`: it equals `1`
when `n ≤ a`, and `(Fintype.card F - #B) * Fintype.card F ^ (n - 1 - a)` when `a < n`. -/
theorem hammingNorm_evalFuncLinearMap_reedMullerFactorPoly (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] (n a : ℕ) (B : Finset F) :
    hammingNorm (evalFuncLinearMap F n (reedMullerFactorPoly F n a B)) =
      if n ≤ a then 1 else (Fintype.card F - #B) * Fintype.card F ^ (n - 1 - a) := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  let S : Fin n → Finset F := fun j ↦
    if j.1 < a then {0} else if j.1 = a then Finset.univ \ B else Finset.univ
  have heval_iff : ∀ x : Fin n → F,
      evalFuncLinearMap F n (reedMullerFactorPoly F n a B) x ≠ 0 ↔ x ∈ Fintype.piFinset S := by
    intro x
    rw [evalFuncLinearMap_apply, reedMullerFactorPoly_def, MvPolynomial.eval_prod,
      Finset.prod_ne_zero_iff, Fintype.mem_piFinset]
    refine forall_congr' fun j ↦ ?_
    simp only [Finset.mem_univ, forall_true_left, S]
    split_ifs with hlt heq
    · simp only [map_sub, map_one, map_pow, MvPolynomial.eval_X, Finset.mem_singleton]
      by_cases hx0 : x j = 0
      · rw [hx0, zero_pow (by omega), sub_zero]
        exact ⟨fun _ ↦ rfl, fun _ ↦ (one_ne_zero : (1 : F) ≠ 0)⟩
      · rw [FiniteField.pow_card_sub_one_eq_one (x j) hx0, sub_self]
        exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd h hx0⟩
    · simp only [MvPolynomial.eval_prod, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C,
        Finset.prod_ne_zero_iff, sub_ne_zero, Finset.mem_sdiff, Finset.mem_univ, true_and]
      exact ⟨fun h hc ↦ h (x j) hc rfl, fun h c hc hxc ↦ h (hxc ▸ hc)⟩
    · simp
  have hfilter :
      (Finset.univ.filter fun x : Fin n → F ↦
          evalFuncLinearMap F n (reedMullerFactorPoly F n a B) x ≠ 0) =
        Fintype.piFinset S := by
    ext x; rw [Finset.mem_filter, and_iff_right (Finset.mem_univ x)]; exact heval_iff x
  rw [hammingNorm, hfilter, Fintype.card_piFinset]
  split_ifs with hna
  · exact Finset.prod_eq_one fun j _ ↦ by simp [S, lt_of_lt_of_le j.2 hna]
  · have ha : a < n := not_le.mp hna
    let j₀ : Fin n := ⟨a, ha⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
    have hj₀ : #(S j₀) = Fintype.card F - #B := by
      have hSj₀ : S j₀ = Finset.univ \ B := by simp [S, j₀]
      rw [hSj₀, Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ]
    have herase :
        (∏ j ∈ Finset.univ.erase j₀, #(S j)) = Fintype.card F ^ (n - 1 - a) := by
      have hcongr :
          (∏ j ∈ Finset.univ.erase j₀, #(S j)) =
            ∏ j : Fin n, if a < j.1 then Fintype.card F else 1 := by
        rw [← Finset.mul_prod_erase Finset.univ
          (fun j : Fin n ↦ if a < j.1 then Fintype.card F else 1) (Finset.mem_univ j₀)]
        have h1 : (if a < j₀.1 then Fintype.card F else 1) = 1 := by simp [j₀]
        rw [h1, one_mul]
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hne : j.1 ≠ a := fun h ↦ (Finset.ne_of_mem_erase hj) (Fin.ext h)
        by_cases hlt : j.1 < a
        · simp [S, hlt, show ¬ a < j.1 by omega]
        · simp [S, hlt, hne, show a < j.1 by omega]
      rw [hcongr, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
        card_fin_gt_eq ha]
    rw [hj₀, herase]

private noncomputable def reedMullerRootSubset (F : Type*) [Field F] [Fintype F] (k : ℕ) :
    Finset F :=
  have hb_le : k % (Fintype.card F - 1) ≤ #(Finset.univ : Finset F) := by
    have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
    rw [Finset.card_univ]
    exact (Nat.mod_lt k (by omega)).le.trans (by omega)
  (Finset.exists_subset_card_eq hb_le).choose

private lemma card_reedMullerRootSubset (F : Type*) [Field F] [Fintype F] (k : ℕ) :
    #(reedMullerRootSubset F k) = k % (Fintype.card F - 1) := by
  have hb_le : k % (Fintype.card F - 1) ≤ #(Finset.univ : Finset F) := by
    have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
    rw [Finset.card_univ]
    exact (Nat.mod_lt k (by omega)).le.trans (by omega)
  exact (Finset.exists_subset_card_eq hb_le).choose_spec.2

/-- Canonical minimum-weight reduced polynomial in $n$ variables of total degree at most $k$ over a
finite field $F$, achieving exact Hamming weight
`reedMullerMinDistFormula (Fintype.card F) n k`. -/
noncomputable def reedMullerMinWeightPoly (F : Type*) [Field F] [Fintype F] (n k : ℕ) :
    MvPolynomial (Fin n) F :=
  reedMullerFactorPoly F n (k / (Fintype.card F - 1)) (reedMullerRootSubset F k)

/-- `reedMullerMinWeightPoly F n k` belongs to `reducedMvPolySubmodule F n`. -/
theorem reedMullerMinWeightPoly_mem_reducedMvPolySubmodule (F : Type*) [Field F] [Fintype F]
    (n k : ℕ) :
    reedMullerMinWeightPoly F n k ∈ reducedMvPolySubmodule F n := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  refine reedMullerFactorPoly_mem_reducedMvPolySubmodule ?_
  rw [card_reedMullerRootSubset]
  exact (Nat.mod_lt k (by omega)).trans_le (by omega)

/-- `reedMullerMinWeightPoly F n k` has total degree at most `k`. -/
theorem totalDegree_reedMullerMinWeightPoly_le (F : Type*) [Field F] [Fintype F] (n k : ℕ) :
    (reedMullerMinWeightPoly F n k).totalDegree ≤ k := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  refine (totalDegree_reedMullerFactorPoly_le F n (k / (Fintype.card F - 1)) _).trans ?_
  rw [card_reedMullerRootSubset]
  split_ifs with hna
  · exact (Nat.le_div_iff_mul_le (by omega)).mp hna
  · have hdiv := Nat.div_add_mod k (Fintype.card F - 1)
    linarith

/-- Evaluating `reedMullerMinWeightPoly F n k` produces a codeword in
`reedMullerCode F (k : ℤ) n`. -/
theorem evalFuncLinearMap_reedMullerMinWeightPoly_mem (F : Type*) [Field F] [Fintype F]
    (n k : ℕ) :
    evalFuncLinearMap F n (reedMullerMinWeightPoly F n k) ∈ reedMullerCode F (k : ℤ) n :=
  eval_mem_reedMullerCode_of_totalDegree_le F (totalDegree_reedMullerMinWeightPoly_le F n k)

/-- `reedMullerMinWeightPoly F n k` achieves exact Hamming weight
`reedMullerMinDistFormula (Fintype.card F) n k`. -/
@[simp]
theorem hammingNorm_evalFuncLinearMap_reedMullerMinWeightPoly (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] (n k : ℕ) :
    hammingNorm (evalFuncLinearMap F n (reedMullerMinWeightPoly F n k)) =
      reedMullerMinDistFormula (Fintype.card F) n k := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  rw [reedMullerMinWeightPoly, hammingNorm_evalFuncLinearMap_reedMullerFactorPoly,
    card_reedMullerRootSubset]
  split_ifs with hna
  · have hge_nat : n * (Fintype.card F - 1) ≤ k := (Nat.le_div_iff_mul_le (by omega)).mp hna
    have hge : (n * (Fintype.card F - 1) : ℤ) ≤ (k : ℤ) :=
      natCast_mul_sub_one_eq n (Fintype.card F) (by omega) ▸ Int.ofNat_le.mpr hge_nat
    rw [reedMullerMinDistFormula_of_ge hq hge]
  · have hlt : k < n * (Fintype.card F - 1) :=
      (Nat.div_lt_iff_lt_mul (by omega)).mp (not_le.mp hna)
    rw [reedMullerMinDistFormula_natCast_of_lt hq hlt]

/-- `reedMullerMinWeightPoly F n k` is nonzero for every `n, k : ℕ`. -/
theorem reedMullerMinWeightPoly_ne_zero (F : Type*) [Field F] [Fintype F] (n k : ℕ) :
    reedMullerMinWeightPoly F n k ≠ 0 := by
  classical
  intro h0
  have hpos := reedMullerMinDistFormula_pos (n := n) (r := (k : ℤ))
    (Fintype.one_lt_card (α := F)) (Nat.cast_nonneg k)
  have hnorm := hammingNorm_evalFuncLinearMap_reedMullerMinWeightPoly F n k
  rw [h0, map_zero, hammingNorm_zero] at hnorm
  omega

/-- Existence of a nonzero reduced polynomial of total degree at most `k` whose evaluation achieves
exact Hamming weight `reedMullerMinDistFormula (Fintype.card F) n k`. -/
theorem exists_mem_reducedMvPolySubmodule_hammingNorm_eq (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] (n k : ℕ) :
    ∃ f ∈ reducedMvPolySubmodule F n,
      f ≠ 0 ∧ f.totalDegree ≤ k ∧
        hammingNorm (evalFuncLinearMap F n f) = reedMullerMinDistFormula (Fintype.card F) n k :=
  ⟨reedMullerMinWeightPoly F n k,
    reedMullerMinWeightPoly_mem_reducedMvPolySubmodule F n k,
    reedMullerMinWeightPoly_ne_zero F n k,
    totalDegree_reedMullerMinWeightPoly_le F n k,
    hammingNorm_evalFuncLinearMap_reedMullerMinWeightPoly F n k⟩

/-- **Kasami–Lin–Peterson Minimum Distance Theorem**: for every finite field $F$, integer order
$r \in \mathbb{Z}$, and number of variables $n \in \mathbb{N}$, the minimum Hamming distance of the
generalized Reed–Muller code `reedMullerCode F r n` equals
`reedMullerMinDistFormula (Fintype.card F) n r`. -/
@[simp]
theorem hammingMinDist_reedMullerCode (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (r : ℤ) (n : ℕ) :
    (reedMullerCode F r n : Set ((Fin n → F) → F)).hammingMinDist =
      reedMullerMinDistFormula (Fintype.card F) n r := by
  by_cases hr : r < 0
  · rw [reedMullerCode_of_neg F hr n, reedMullerMinDistFormula_of_neg hr]
    exact Set.hammingMinDist_eq_zero_of_subsingleton (by simp [Set.Subsingleton])
  · have hr₀ : 0 ≤ r := not_lt.mp hr
    let k : ℕ := r.toNat
    have hrk : (k : ℤ) = r := Int.toNat_of_nonneg hr₀
    rw [← hrk]
    let w : (Fin n → F) → F := evalFuncLinearMap F n (reedMullerMinWeightPoly F n k)
    have hw_mem : w ∈ reedMullerCode F (k : ℤ) n :=
      evalFuncLinearMap_reedMullerMinWeightPoly_mem F n k
    have hw_norm : hammingNorm w = reedMullerMinDistFormula (Fintype.card F) n k :=
      hammingNorm_evalFuncLinearMap_reedMullerMinWeightPoly F n k
    have hw_ne : w ≠ 0 := hammingNorm_pos_iff.mp <| hw_norm ▸
      reedMullerMinDistFormula_pos Fintype.one_lt_card (Nat.cast_nonneg k)
    refine le_antisymm
      (hw_norm ▸ Set.hammingMinDist_le_hammingNorm (reedMullerCode F (k : ℤ) n).zero_mem hw_mem
        hw_ne) ?_
    have hne_bot : (reedMullerCode F (k : ℤ) n).toAddSubgroup ≠ ⊥ := fun hbot ↦
      hw_ne (AddSubgroup.mem_bot.mp (hbot ▸ hw_mem))
    change reedMullerMinDistFormula (Fintype.card F) n k ≤
      ((reedMullerCode F (k : ℤ) n).toAddSubgroup : Set ((Fin n → F) → F)).hammingMinDist
    rw [Set.le_hammingMinDist_iff_hammingNorm hne_bot]
    intro c hc hc0
    obtain ⟨f, hf_red, hf_deg, rfl⟩ := mem_reedMullerCode_natCast_iff_reduced.mp hc
    exact reedMullerMinDistFormula_le_hammingNorm_evalFuncLinearMap hf_red
      (fun h0 ↦ hc0 (by simp [h0])) hf_deg

end KasamiLinPeterson

/-! ### 4. Affine plane `n = 2` specialization (Paterson 2000) and `ZMod 5` examples -/

section AffinePlane

/-- **Affine-plane Reed–Muller minimum distance formula** (Paterson 2000, Proposition 2.6.2):
for $k \in \mathbb{N}$ over a finite field $F$ of cardinality $q = \lvert F\rvert$, writing
$r = \lfloor k / (q - 1)\rfloor$ and $s = k \bmod (q - 1)$, the minimum Hamming distance of
`reedMullerCode F (k : ℤ) 2` is $q(q - s)$ when $r = 0$, $q - s$ when $r = 1$, and $1$ when
$r \ge 2$. -/
theorem hammingMinDist_reedMullerCode_two (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (k : ℕ) :
    (reedMullerCode F (k : ℤ) 2 : Set ((Fin 2 → F) → F)).hammingMinDist =
      let q := Fintype.card F
      let r := k / (q - 1)
      let s := k % (q - 1)
      if r = 0 then q * (q - s)
      else if r = 1 then q - s
      else 1 := by
  dsimp only
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  set q := Fintype.card F; set r := k / (q - 1); set s := k % (q - 1)
  have hs : s < q - 1 := Nat.mod_lt k (by omega)
  have hk_eq : k = r * (q - 1) + s := by
    have h := Nat.div_add_mod k (q - 1); change (q - 1) * r + s = k at h; linarith
  rw [hammingMinDist_reedMullerCode]
  by_cases hr0 : r = 0
  · rw [ite_eq_left hr0, reedMullerMinDistFormula_natCast_of_div_mod hk_eq (by omega) hs, hr0]
    simp [mul_comm]
  · rw [ite_eq_right hr0]
    by_cases hr1 : r = 1
    · rw [ite_eq_left hr1, reedMullerMinDistFormula_natCast_of_div_mod hk_eq (by omega) hs, hr1]
      simp
    · rw [ite_eq_right hr1]
      have hr2 : 2 ≤ r := by
        rcases r with _ | _ | r'
        · exact absurd rfl hr0
        · exact absurd rfl hr1
        · omega
      have hge_nat : 2 * (q - 1) ≤ k := by
        calc
          2 * (q - 1) ≤ r * (q - 1) := Nat.mul_le_mul_right _ hr2
          _ ≤ r * (q - 1) + s := Nat.le_add_right _ _
          _ = k := hk_eq.symm
      exact reedMullerMinDistFormula_of_ge hq
        (natCast_mul_sub_one_eq 2 q (by omega) ▸ Int.ofNat_le.mpr hge_nat)

/-- Euclidean-decomposition form of `hammingMinDist_reedMullerCode_two`: if
`r * (Fintype.card F - 1) + s = k` with `s < Fintype.card F - 1`, then the minimum Hamming
distance of `reedMullerCode F (k : ℤ) 2` is `q * (q - s)` when `r = 0`, `q - s` when `r = 1`, and
`1` when `2 ≤ r`. -/
theorem hammingMinDist_reedMullerCode_two_of_div_mod (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] {k r s : ℕ} (hk : r * (Fintype.card F - 1) + s = k)
    (hs : s < Fintype.card F - 1) :
    (reedMullerCode F (k : ℤ) 2 : Set ((Fin 2 → F) → F)).hammingMinDist =
      if r = 0 then Fintype.card F * (Fintype.card F - s)
      else if r = 1 then Fintype.card F - s else 1 := by
  have hcomm : k = s + (Fintype.card F - 1) * r := by linarith
  have hdiv : k / (Fintype.card F - 1) = r := by
    rw [hcomm, Nat.add_mul_div_left s r (by omega), Nat.div_eq_of_lt hs, zero_add]
  have hmod : k % (Fintype.card F - 1) = s := by
    rw [hcomm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs]
  simpa [hdiv, hmod] using hammingMinDist_reedMullerCode_two F k

/-- Explicit three-branch conjunction for the affine-plane Reed–Muller minimum distance formula
under `r * (Fintype.card F - 1) + s = k` and `s < Fintype.card F - 1`. -/
theorem hammingMinDist_reedMullerCode_two_regimes (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] {k r s : ℕ} (hk : r * (Fintype.card F - 1) + s = k)
    (hs : s < Fintype.card F - 1) :
    ((r = 0 →
        (reedMullerCode F (k : ℤ) 2 : Set ((Fin 2 → F) → F)).hammingMinDist =
          Fintype.card F * (Fintype.card F - s)) ∧
      (r = 1 →
        (reedMullerCode F (k : ℤ) 2 : Set ((Fin 2 → F) → F)).hammingMinDist =
          Fintype.card F - s) ∧
      (2 ≤ r →
        (reedMullerCode F (k : ℤ) 2 : Set ((Fin 2 → F) → F)).hammingMinDist = 1)) := by
  rw [hammingMinDist_reedMullerCode_two_of_div_mod F hk hs]
  refine ⟨fun hr0 ↦ by simp [hr0], fun hr1 ↦ by simp [hr1], fun hr2 ↦ ?_⟩
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Local primality fact for `5`, synthesizing `Field (ZMod 5)` in the concrete examples below
without exporting a global instance. -/
local instance instFactPrimeFiveReedMuller : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- Concrete example over $\mathbb{F}_5$ in the `r = 0` regime (`k = 2 = 0 * 4 + 2`):
`reedMullerCode (ZMod 5) 2 2` has minimum Hamming distance $5 \cdot (5 - 2) = 15$. -/
theorem hammingMinDist_reedMullerCode_zmod_five_two_two :
    (reedMullerCode (ZMod 5) 2 2 : Set ((Fin 2 → ZMod 5) → ZMod 5)).hammingMinDist = 15 := by
  rw [hammingMinDist_reedMullerCode, ZMod.card]; norm_num [reedMullerMinDistFormula]

/-- Concrete example over $\mathbb{F}_5$ in the `r = 1` regime (`k = 6 = 1 * 4 + 2`):
`reedMullerCode (ZMod 5) 6 2` has minimum Hamming distance $5 - 2 = 3$. -/
theorem hammingMinDist_reedMullerCode_zmod_five_six_two :
    (reedMullerCode (ZMod 5) 6 2 : Set ((Fin 2 → ZMod 5) → ZMod 5)).hammingMinDist = 3 := by
  rw [hammingMinDist_reedMullerCode, ZMod.card]; norm_num [reedMullerMinDistFormula]

/-- Concrete example over $\mathbb{F}_5$ in the `r = 2` saturation regime (`k = 8 = 2 * 4 + 0`):
`reedMullerCode (ZMod 5) 8 2` has minimum Hamming distance $1$. -/
theorem hammingMinDist_reedMullerCode_zmod_five_eight_two :
    (reedMullerCode (ZMod 5) 8 2 : Set ((Fin 2 → ZMod 5) → ZMod 5)).hammingMinDist = 1 := by
  rw [hammingMinDist_reedMullerCode, ZMod.card]; norm_num [reedMullerMinDistFormula]

end AffinePlane

end Coding
