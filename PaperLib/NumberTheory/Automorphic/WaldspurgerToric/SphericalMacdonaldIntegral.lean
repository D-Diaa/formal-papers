module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Macdonald Spherical Matrix Coefficients and the Unramified Local Waldspurger Toric Integral

Singularity-free Laurent-polynomial theory of the $\mathrm{PGL}_2$ Macdonald spherical function,
its Hecke eigenrelation and Casselman--Macdonald $c$-function decomposition, local Euler factors
across inert, ramified, and split quadratic extensions, and the exact unramified local
Waldspurger--Ichino--Ikeda toric matrix-coefficient period identity.

## Main declarations

- `Automorphic.UnramifiedToric.satakeCharPoly`, `Automorphic.UnramifiedToric.macdonaldSpherical`,
  `Automorphic.UnramifiedToric.macdonaldWeight`
- `Automorphic.UnramifiedToric.macdonaldSpherical_hecke_recurrence`,
  `Automorphic.UnramifiedToric.macdonaldSpherical_eq_macdonaldWeight_sum`
- `Automorphic.UnramifiedToric.QuadSplitType`, `Automorphic.UnramifiedToric.waldspurgerLocalRatio`,
  `Automorphic.UnramifiedToric.rawToricOrbitalIntegral`,
  `Automorphic.UnramifiedToric.normalizedToricIntegral`
- `Automorphic.UnramifiedToric.waldspurgerLocalRatio_inert`,
  `Automorphic.UnramifiedToric.ramifiedToricSum_eq_waldspurgerLocalRatio`,
  `Automorphic.UnramifiedToric.tsum_macdonaldSpherical_mul_zpow`,
  `Automorphic.UnramifiedToric.normalizedToricIntegral_eq_one`
- `Automorphic.UnramifiedToric.waldspurgerLocalRatio_tempered_re_pos`,
  `Automorphic.UnramifiedToric.not_summable_macdonaldSpherical_self`
-/

@[expose] public noncomputable section

open Finset Filter
open scoped Topology

namespace Automorphic.UnramifiedToric

/-! ### 1. Satake Symmetric Character Sums and the Macdonald Spherical Function -/
/-- Symmetric $\mathrm{PGL}_2$ Satake character Laurent sum $U_m(\alpha) = \sum_{j=0}^m
\alpha^{m-2j}$. -/
def satakeCharPoly (α : ℂ) (m : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (m + 1), α ^ ((m : ℤ) - 2 * (j : ℤ))

/-- At degree $0$, the Satake character polynomial equals $1$. -/
@[simp] theorem satakeCharPoly_zero (α : ℂ) : satakeCharPoly α 0 = 1 := by simp [satakeCharPoly]

/-- At degree $1$, the Satake character polynomial equals $\alpha + \alpha^{-1}$. -/
theorem satakeCharPoly_one (α : ℂ) : satakeCharPoly α 1 = α + α⁻¹ := by
  rw [satakeCharPoly, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num

/-- Weyl inversion invariance $U_m(\alpha^{-1}) = U_m(\alpha)$ of the Satake character sum. -/
theorem satakeCharPoly_inv (α : ℂ) (m : ℕ) : satakeCharPoly α⁻¹ m = satakeCharPoly α m := by
  unfold satakeCharPoly
  rw [← Finset.sum_range_reflect (fun j ↦ α ^ ((m : ℤ) - 2 * (j : ℤ))) (m + 1)]
  refine Finset.sum_congr rfl (fun j hj ↦ ?_)
  have hle : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [show (m : ℤ) - 2 * ((m + 1 - 1 - j : ℕ) : ℤ) = -((m : ℤ) - 2 * (j : ℤ)) by omega,
    zpow_neg, inv_zpow]

private lemma satakeCharPoly_succ {α : ℂ} (hα : α ≠ 0) (m : ℕ) :
    satakeCharPoly α (m + 1) = α * satakeCharPoly α m + (α⁻¹) ^ (m + 1) := by
  unfold satakeCharPoly
  rw [Finset.sum_range_succ, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl (fun j _ ↦ ?_)
    rw [show ((m + 1 : ℕ) : ℤ) - 2 * (j : ℤ) = 1 + ((m : ℤ) - 2 * (j : ℤ)) by omega,
      zpow_add₀ hα, zpow_one]
  · rw [show ((m + 1 : ℕ) : ℤ) - 2 * ((m + 1 : ℕ) : ℤ) = -((m + 1 : ℕ) : ℤ) by omega,
      zpow_neg, zpow_natCast, inv_pow]

/-- Weyl character denominator identity $(\alpha - \alpha^{-1}) U_m(\alpha) = \alpha^{m+1} -
\alpha^{-(m+1)}$. -/
theorem satakeCharPoly_weyl_denom {α : ℂ} (hα : α ≠ 0) (m : ℕ) :
    (α - α⁻¹) * satakeCharPoly α m = α ^ (m + 1) - (α⁻¹) ^ (m + 1) := by
  have h1 := satakeCharPoly_succ (inv_ne_zero hα) m
  rw [satakeCharPoly_inv, satakeCharPoly_inv, inv_inv] at h1
  linear_combination h1 - satakeCharPoly_succ hα m

/-- Two-step Chebyshev recurrence $U_{m+2}(\alpha) + U_m(\alpha) = (\alpha + \alpha^{-1})
U_{m+1}(\alpha)$. -/
theorem satakeCharPoly_add_two {α : ℂ} (hα : α ≠ 0) (m : ℕ) :
    satakeCharPoly α (m + 2) + satakeCharPoly α m = (α + α⁻¹) * satakeCharPoly α (m + 1) := by
  have hpow : (α⁻¹) ^ (m + 2) = α⁻¹ * (α⁻¹) ^ (m + 1) := pow_succ' _ _
  linear_combination satakeCharPoly_succ hα (m + 1) + hpow -
    α⁻¹ * satakeCharPoly_succ hα m - satakeCharPoly α m * inv_mul_cancel₀ hα

/-- Macdonald spherical matrix coefficient $\Phi_{s, \alpha}(n)$ on $n \in \mathbb{Z}$ in
singularity-free Laurent-polynomial form. -/
def macdonaldSpherical (s α : ℂ) (n : ℤ) : ℂ :=
  let m := n.natAbs
  if m = 0 then 1
  else
    ((s ^ m)⁻¹ / (1 + (s ^ 2)⁻¹)) *
      ((∑ j ∈ Finset.range (m + 1), α ^ ((m : ℤ) - 2 * (j : ℤ))) -
        (s ^ 2)⁻¹ * (∑ j ∈ Finset.range (m - 1), α ^ ((m : ℤ) - 2 - 2 * (j : ℤ))))

/-- Normalization $\Phi_{s, \alpha}(0) = 1$ at the identity Cartan coset. -/
@[simp] theorem macdonaldSpherical_zero (s α : ℂ) : macdonaldSpherical s α 0 = 1 := by
  simp [macdonaldSpherical]

/-- Explicit Laurent-sum expression for `macdonaldSpherical` at nonzero Cartan depth $n \ne 0$. -/
theorem macdonaldSpherical_of_ne_zero (s α : ℂ) {n : ℤ} (hn : n ≠ 0) : macdonaldSpherical s α n =
      ((s ^ n.natAbs)⁻¹ / (1 + (s ^ 2)⁻¹)) *
        ((∑ j ∈ Finset.range (n.natAbs + 1), α ^ ((n.natAbs : ℤ) - 2 * (j : ℤ))) - (s ^ 2)⁻¹ *
            (∑ j ∈ Finset.range (n.natAbs - 1), α ^ ((n.natAbs : ℤ) - 2 - 2 * (j : ℤ)))) := by
  have hm : n.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hn
  unfold macdonaldSpherical
  simp only [hm, ↓reduceIte]

/-- Expression for `macdonaldSpherical s α (m + 1)` in terms of `satakeCharPoly`. -/
theorem macdonaldSpherical_natCast_succ (s α : ℂ) (m : ℕ) :
    macdonaldSpherical s α ((m + 1 : ℕ) : ℤ) = ((s ^ (m + 1))⁻¹ / (1 + (s ^ 2)⁻¹)) *
        (satakeCharPoly α (m + 1) - if m = 0 then 0 else (s ^ 2)⁻¹ * satakeCharPoly α (m - 1)) := by
  have hn : ((m + 1 : ℕ) : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  rw [macdonaldSpherical_of_ne_zero s α hn, Int.natAbs_natCast]
  congr 1
  cases m with
  | zero => simp [satakeCharPoly]
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    unfold satakeCharPoly
    congr 2
    refine Finset.sum_congr rfl (fun j _ ↦ ?_)
    congr 1
    omega

/-- Cartan inversion symmetry $\Phi_{s, \alpha}(-n) = \Phi_{s, \alpha}(n)$. -/
theorem macdonaldSpherical_neg (s α : ℂ) (n : ℤ) :
    macdonaldSpherical s α (-n) = macdonaldSpherical s α n := by
  unfold macdonaldSpherical
  rw [Int.natAbs_neg]

private lemma macdonaldSpherical_natAbs (s α : ℂ) (n : ℤ) :
    macdonaldSpherical s α (n.natAbs : ℤ) = macdonaldSpherical s α n := by
  unfold macdonaldSpherical
  rw [Int.natAbs_natCast]

/-- Satake Weyl symmetry $\Phi_{s, \alpha^{-1}}(n) = \Phi_{s, \alpha}(n)$. -/
theorem macdonaldSpherical_inv (s α : ℂ) (n : ℤ) :
    macdonaldSpherical s α⁻¹ n = macdonaldSpherical s α n := by
  rw [← macdonaldSpherical_natAbs s α⁻¹ n, ← macdonaldSpherical_natAbs s α n]
  cases n.natAbs with
  | zero => simp
  | succ m =>
    rw [macdonaldSpherical_natCast_succ, macdonaldSpherical_natCast_succ, satakeCharPoly_inv]
    cases m with
    | zero => simp
    | succ r => simp [satakeCharPoly_inv]

private lemma one_add_inv_sq_ne_zero {s : ℂ} (hs : s ≠ 0) (hs2 : s ^ 2 + 1 ≠ 0) :
    1 + (s ^ 2)⁻¹ ≠ 0 := fun h ↦ hs2 (by
  have hmul : s ^ 2 * (1 + (s ^ 2)⁻¹) = 0 := by rw [h, mul_zero]
  rwa [mul_add, mul_one, mul_inv_cancel₀ (pow_ne_zero 2 hs)] at hmul)

private lemma self_add_inv_ne_zero {s : ℂ} (hs : s ≠ 0) (hs2 : s ^ 2 + 1 ≠ 0) :
    s + s⁻¹ ≠ 0 := fun h ↦ hs2 (by
  have hmul : s * (s + s⁻¹) = 0 := by rw [h, mul_zero]
  rwa [mul_add, mul_inv_cancel₀ hs, ← sq] at hmul)

/-- Depth-$1$ evaluation $\Phi_{s, \alpha}(1) = (\alpha + \alpha^{-1}) / (s + s^{-1})$. -/
theorem macdonaldSpherical_one {s : ℂ} (hs : s ≠ 0) (hs2 : s ^ 2 + 1 ≠ 0) (α : ℂ) :
    macdonaldSpherical s α 1 = (α + α⁻¹) / (s + s⁻¹) := by
  rw [show (1 : ℤ) = ((0 + 1 : ℕ) : ℤ) by norm_num, macdonaldSpherical_natCast_succ]
  simp only [↓reduceIte, sub_zero, zero_add, pow_one]
  rw [satakeCharPoly_one]
  have hden1 : 1 + (s ^ 2)⁻¹ ≠ 0 := one_add_inv_sq_ne_zero hs hs2
  have hden2 : s + s⁻¹ ≠ 0 := self_add_inv_ne_zero hs hs2
  simp only [inv_eq_one_div] at hden1 hden2 ⊢
  field_simp [hs, hden1, hden2]

/-- Cleared-denominator depth-$1$ identity $(s^2 + 1) \Phi_{s, \alpha}(1) = s (\alpha +
\alpha^{-1})$. -/
theorem mul_macdonaldSpherical_one {s : ℂ} (hs : s ≠ 0) (hs2 : s ^ 2 + 1 ≠ 0) (α : ℂ) :
    (s ^ 2 + 1) * macdonaldSpherical s α 1 = s * (α + α⁻¹) := by
  rw [macdonaldSpherical_one hs hs2 α]
  have hden : s + s⁻¹ ≠ 0 := self_add_inv_ne_zero hs hs2
  simp only [inv_eq_one_div] at hden ⊢
  field_simp [hs, hden]

/-- Depth-$2$ evaluation $\Phi_{s, \alpha}(2) = ((\alpha + \alpha^{-1})^2 - (1 + s^{-2})) / (s^2 +
1)$. -/
theorem macdonaldSpherical_two {s α : ℂ} (hs : s ≠ 0) (hs2 : s ^ 2 + 1 ≠ 0) (hα : α ≠ 0) :
    macdonaldSpherical s α 2 = ((α + α⁻¹) ^ 2 - (1 + (s ^ 2)⁻¹)) / (s ^ 2 + 1) := by
  rw [show (2 : ℤ) = ((1 + 1 : ℕ) : ℤ) by norm_num, macdonaldSpherical_natCast_succ]
  simp only [Nat.one_ne_zero, ↓reduceIte, Nat.sub_self]
  have hu2 : satakeCharPoly α 2 = (α + α⁻¹) ^ 2 - 1 := by
    have hrec := satakeCharPoly_add_two hα 0
    rw [satakeCharPoly_zero, satakeCharPoly_one] at hrec
    linear_combination hrec
  rw [hu2, satakeCharPoly_zero]
  have hden1 : 1 + (s ^ 2)⁻¹ ≠ 0 := one_add_inv_sq_ne_zero hs hs2
  simp only [inv_eq_one_div] at hden1 ⊢
  field_simp [hs, hs2, hden1]
  ring

/-! ### 2. Exact Hecke Eigenrelation and Casselman--Macdonald $c$-Function Decomposition -/
/-- Shifted two-step Hecke eigenrelation for `macdonaldSpherical` at depth $m + 1 \ge 1$. -/
theorem macdonaldSpherical_hecke_succ {s α : ℂ} (hs : s ≠ 0) (hs2 : s ^ 2 + 1 ≠ 0)
    (hα : α ≠ 0) (m : ℕ) : s * (α + α⁻¹) * macdonaldSpherical s α ((m : ℤ) + 1) =
      s ^ 2 * macdonaldSpherical s α ((m : ℤ) + 2) + macdonaldSpherical s α (m : ℤ) := by
  have hden : 1 + (s ^ 2)⁻¹ ≠ 0 := one_add_inv_sq_ne_zero hs hs2
  cases m with
  | zero =>
    simp only [Nat.cast_zero, zero_add]
    rw [macdonaldSpherical_one hs hs2 α, macdonaldSpherical_two hs hs2 hα, macdonaldSpherical_zero]
    have hden2 : s + s⁻¹ ≠ 0 := self_add_inv_ne_zero hs hs2
    simp only [inv_eq_one_div] at hden2 ⊢
    field_simp [hs, hs2, hden2]
    ring
  | succ k =>
    cases k with
    | zero =>
      rw [show ((1 : ℕ) : ℤ) + 1 = ((1 + 1 : ℕ) : ℤ) by norm_num,
        show ((1 : ℕ) : ℤ) + 2 = ((2 + 1 : ℕ) : ℤ) by norm_num,
        show ((1 : ℕ) : ℤ) = ((0 + 1 : ℕ) : ℤ) by norm_num,
        macdonaldSpherical_natCast_succ, macdonaldSpherical_natCast_succ,
        macdonaldSpherical_natCast_succ]
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.sub_self, sub_zero, zero_add]
      have hu3 : satakeCharPoly α (2 + 1) =
          (α + α⁻¹) * satakeCharPoly α (1 + 1) - satakeCharPoly α 1 :=
        eq_sub_of_add_eq (satakeCharPoly_add_two hα 1)
      have hu1 : satakeCharPoly α (2 - 1) = (α + α⁻¹) * satakeCharPoly α 0 := by
        rw [show 2 - 1 = 1 from rfl, satakeCharPoly_zero, satakeCharPoly_one, mul_one]
      rw [hu3, hu1]
      simp only [inv_eq_one_div] at hden ⊢
      field_simp [hs, hden]
      ring
    | succ r =>
      rw [show ((r + 2 : ℕ) : ℤ) + 1 = (((r + 2) + 1 : ℕ) : ℤ) by omega,
        show ((r + 2 : ℕ) : ℤ) + 2 = (((r + 3) + 1 : ℕ) : ℤ) by omega,
        show ((r + 2 : ℕ) : ℤ) = (((r + 1) + 1 : ℕ) : ℤ) by omega,
        macdonaldSpherical_natCast_succ, macdonaldSpherical_natCast_succ,
        macdonaldSpherical_natCast_succ]
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      rw [show r + 3 + 1 = r + 4 by omega, show r + 3 - 1 = r + 2 by omega,
        show r + 2 + 1 = r + 3 by omega, show r + 2 - 1 = r + 1 by omega,
        show r + 1 + 1 = r + 2 by omega, show r + 1 - 1 = r by omega,
        eq_sub_of_add_eq (satakeCharPoly_add_two hα (r + 2)),
        eq_sub_of_add_eq (satakeCharPoly_add_two hα r),
        show s ^ (r + 3) = s ^ (r + 2) * s from pow_succ _ _,
        show s ^ (r + 4) = s ^ (r + 2) * s ^ 2 by ring]
      simp only [inv_eq_one_div] at hden ⊢
      field_simp [hs, hden, pow_ne_zero (r + 2) hs]
      ring

/-- Exact Hecke eigenrelation for `macdonaldSpherical` for all $m \ge 1$. -/
theorem macdonaldSpherical_hecke_recurrence {s α : ℂ} (hs : s ≠ 0) (hs2 : s ^ 2 + 1 ≠ 0)
    (hα : α ≠ 0) (m : ℕ) (hm : 1 ≤ m) : s * (α + α⁻¹) * macdonaldSpherical s α (m : ℤ) =
      s ^ 2 * macdonaldSpherical s α ((m : ℤ) + 1) + macdonaldSpherical s α ((m : ℤ) - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega,
    show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by omega,
    show (k : ℤ) + 1 + 1 = (k : ℤ) + 2 by ring]
  exact macdonaldSpherical_hecke_succ hs hs2 hα k

private lemma macdonaldSpherical_hecke_bilinear_step {s α : ℂ} (hs : s ≠ 0) (hs2 : s ^ 2 + 1 ≠ 0)
    (hα : α ≠ 0) (m : ℕ) : macdonaldSpherical s α ((m : ℤ) + 2) -
        ((α + α⁻¹) / s) * macdonaldSpherical s α ((m : ℤ) + 1) +
        (s ^ 2)⁻¹ * macdonaldSpherical s α (m : ℤ) = 0 := by
  apply mul_left_cancel₀ (pow_ne_zero 2 hs)
  rw [mul_zero]
  have halg : s ^ 2 * (macdonaldSpherical s α ((m : ℤ) + 2) -
      ((α + α⁻¹) / s) * macdonaldSpherical s α ((m : ℤ) + 1) +
      (s ^ 2)⁻¹ * macdonaldSpherical s α (m : ℤ)) =
      (s ^ 2 * macdonaldSpherical s α ((m : ℤ) + 2) + macdonaldSpherical s α (m : ℤ)) -
        s * (α + α⁻¹) * macdonaldSpherical s α ((m : ℤ) + 1) := by
    simp only [inv_eq_one_div]
    field_simp [hs]
    ring
  rw [halg, ← macdonaldSpherical_hecke_succ hs hs2 hα m, sub_self]

/-- Casselman--Macdonald $c$-function weight $c(s, \alpha) = (1 - (s^2 \alpha^2)^{-1}) / (1 -
(\alpha^2)^{-1})$. -/
def macdonaldWeight (s α : ℂ) : ℂ := (1 - (s ^ 2 * α ^ 2)⁻¹) / (1 - (α ^ 2)⁻¹)

/-- Partition-of-unity identity $c(s, \alpha) + c(s, \alpha^{-1}) = 1 + s^{-2}$ for $\alpha^2 \ne
1$. -/
theorem macdonaldWeight_add_inv (s : ℂ) {α : ℂ} (hα : α ≠ 0) (hα2 : α ^ 2 ≠ 1) :
    macdonaldWeight s α + macdonaldWeight s α⁻¹ = 1 + (s ^ 2)⁻¹ := by
  unfold macdonaldWeight
  have hα_sq : α ^ 2 ≠ 0 := pow_ne_zero 2 hα
  have hden1 : 1 - (α ^ 2)⁻¹ ≠ 0 := fun h ↦ hα2 (inv_eq_one.mp (sub_eq_zero.mp h).symm)
  have hden2 : 1 - α ^ 2 ≠ 0 := sub_ne_zero.mpr hα2.symm
  rw [inv_pow, inv_inv, mul_inv_rev, mul_inv_rev, inv_inv]
  simp only [inv_eq_one_div] at hden1 ⊢
  field_simp [hα_sq, hden1, hden2]
  ring

/-- Casselman--Macdonald $c$-function decomposition of `macdonaldSpherical` for $m \in \mathbb{N}$
when $\alpha^2 \ne 1$. -/
theorem macdonaldSpherical_eq_macdonaldWeight_sum {s α : ℂ} (hs : s ≠ 0) (hs2 : s ^ 2 + 1 ≠ 0)
    (hα : α ≠ 0) (hα2 : α ^ 2 ≠ 1) (m : ℕ) : macdonaldSpherical s α (m : ℕ) = (1 + (s ^ 2)⁻¹)⁻¹ *
        (macdonaldWeight s α * (α / s) ^ m + macdonaldWeight s α⁻¹ * (1 / (α * s)) ^ m) := by
  have hden_s : 1 + (s ^ 2)⁻¹ ≠ 0 := one_add_inv_sq_ne_zero hs hs2
  cases m with
  | zero =>
    simp only [Nat.cast_zero, macdonaldSpherical_zero, pow_zero, mul_one]
    rw [macdonaldWeight_add_inv s hα hα2, inv_mul_cancel₀ hden_s]
  | succ k =>
    have hdiff : α - α⁻¹ ≠ 0 := fun h ↦ hα2 (by
      have heq : α = α⁻¹ := sub_eq_zero.mp h
      calc
        α ^ 2 = α * α := sq α
        _ = α * α⁻¹ := by rw [← heq]
        _ = 1 := mul_inv_cancel₀ hα)
    have hα_sq : α ^ 2 ≠ 0 := pow_ne_zero 2 hα
    have hden1 : 1 - (α ^ 2)⁻¹ ≠ 0 := fun h ↦ hα2 (inv_eq_one.mp (sub_eq_zero.mp h).symm)
    have hden2 : 1 - α ^ 2 ≠ 0 := sub_ne_zero.mpr hα2.symm
    rw [macdonaldSpherical_natCast_succ]
    unfold macdonaldWeight
    rw [inv_pow, inv_inv, mul_inv_rev, mul_inv_rev, inv_inv]
    cases k with
    | zero =>
      simp only [↓reduceIte, sub_zero, zero_add, pow_one]
      rw [satakeCharPoly_one]
      simp only [inv_eq_one_div] at hden_s hden1 ⊢
      field_simp [hs, hα, hα_sq, hden_s, hden1, hden2]
      ring
    | succ r =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      apply mul_left_cancel₀ hdiff
      have hw1 := satakeCharPoly_weyl_denom hα (r + 2)
      rw [show r + 2 + 1 = r + 3 by omega] at hw1
      calc
        (α - α⁻¹) * (((s ^ (r + 2))⁻¹ / (1 + (s ^ 2)⁻¹)) *
            (satakeCharPoly α (r + 2) - (s ^ 2)⁻¹ * satakeCharPoly α r))
            = ((s ^ (r + 2))⁻¹ / (1 + (s ^ 2)⁻¹)) *
                ((α - α⁻¹) * satakeCharPoly α (r + 2) -
                  (s ^ 2)⁻¹ * ((α - α⁻¹) * satakeCharPoly α r)) := by ring
        _ = ((s ^ (r + 2))⁻¹ / (1 + (s ^ 2)⁻¹)) *
              ((α ^ (r + 3) - (α⁻¹) ^ (r + 3)) -
                (s ^ 2)⁻¹ * (α ^ (r + 1) - (α⁻¹) ^ (r + 1))) := by
              rw [hw1, satakeCharPoly_weyl_denom hα r]
        _ = (α - α⁻¹) * ((1 + (s ^ 2)⁻¹)⁻¹ *
              ((1 - (α ^ 2)⁻¹ * (s ^ 2)⁻¹) / (1 - (α ^ 2)⁻¹) * (α / s) ^ (r + 2) +
                (1 - α ^ 2 * (s ^ 2)⁻¹) / (1 - α ^ 2) * (1 / (α * s)) ^ (r + 2))) := by
              rw [inv_pow, inv_pow, div_pow, div_pow, one_pow, mul_pow,
                show α ^ (r + 3) = α ^ (r + 1) * α ^ 2 by ring,
                show α ^ (r + 2) = α ^ (r + 1) * α from pow_succ _ _]
              simp only [inv_eq_one_div] at hden_s hden1 ⊢
              field_simp [hs, hα, hα_sq, hden_s, hden1, hden2, pow_ne_zero (r + 1) hα,
                pow_ne_zero (r + 2) hs]
              ring

/-- Casselman--Macdonald $c$-function decomposition for arbitrary $n \in \mathbb{Z}$ via $|n|$. -/
theorem macdonaldSpherical_int_eq_macdonaldWeight_sum {s α : ℂ} (hs : s ≠ 0) (hs2 : s ^ 2 + 1 ≠ 0)
    (hα : α ≠ 0) (hα2 : α ^ 2 ≠ 1) (n : ℤ) : macdonaldSpherical s α n = (1 + (s ^ 2)⁻¹)⁻¹ *
        (macdonaldWeight s α * (α / s) ^ n.natAbs +
          macdonaldWeight s α⁻¹ * (1 / (α * s)) ^ n.natAbs) := by
  rw [← macdonaldSpherical_natAbs, macdonaldSpherical_eq_macdonaldWeight_sum hs hs2 hα hα2]

/-- Polynomial-times-geometric evaluation of `macdonaldSpherical` on the Weyl wall $\alpha = 1$. -/
theorem macdonaldSpherical_one_satake (s : ℂ) (m : ℕ) (hm : 1 ≤ m) :
    macdonaldSpherical s 1 (m : ℤ) =
      ((s ^ m)⁻¹ / (1 + (s ^ 2)⁻¹)) * ((m + 1 : ℂ) - (s ^ 2)⁻¹ * ((m - 1 : ℕ) : ℂ)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [macdonaldSpherical_natCast_succ]
  have hu : ∀ d : ℕ, satakeCharPoly 1 d = (d + 1 : ℂ) := fun d ↦ by simp [satakeCharPoly]
  cases k with
  | zero => simp [hu]
  | succ r =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hu]
    push_cast
    ring

/-! ### 3. Quadratic Splitting Types, Local Euler Factors, and `waldspurgerLocalRatio` -/
/-- Local splitting behavior of $E_v / F_v$ at an unramified place with optimal torus embedding. -/
inductive QuadSplitType where
  | inert
  | ramified
  | split
  deriving DecidableEq, Repr

/-- Value $\eta_v(\varpi_v) \in \{-1, 0, 1\}$ of the local quadratic character $\eta_{E_v/F_v}$. -/
def QuadSplitType.etaVal : QuadSplitType → ℂ
  | .inert => -1
  | .ramified => 0
  | .split => 1

/-- At an inert place, $\eta_v(\varpi_v) = -1$. -/
@[simp] theorem QuadSplitType.etaVal_inert : QuadSplitType.inert.etaVal = -1 := rfl

/-- At a ramified place, $\eta_v(\varpi_v) = 0$. -/
@[simp] theorem QuadSplitType.etaVal_ramified : QuadSplitType.ramified.etaVal = 0 := rfl

/-- At a split place, $\eta_v(\varpi_v) = 1$. -/
@[simp] theorem QuadSplitType.etaVal_split : QuadSplitType.split.etaVal = 1 := rfl

private lemma inv_pow_four_eq_sq (s : ℂ) : (s ^ 4)⁻¹ = ((s ^ 2)⁻¹) ^ 2 := by
  rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, inv_pow]

/-- Inverse local Dedekind zeta factor $\zeta_v(2)^{-1} = 1 - q_v^{-2} = 1 - s^{-4}$. -/
def localZeta2Inv (s : ℂ) : ℂ := 1 - (s ^ 4)⁻¹

/-- Factorization $1 - s^{-4} = (1 - s^{-2})(1 + s^{-2})$. -/
theorem localZeta2Inv_factor (s : ℂ) : localZeta2Inv s = (1 - (s ^ 2)⁻¹) * (1 + (s ^ 2)⁻¹) := by
  rw [localZeta2Inv, inv_pow_four_eq_sq]
  ring

private lemma sq_add_one_ne_zero_of_localZeta2Inv_ne_zero {s : ℂ} (hs : s ≠ 0)
    (hζ : localZeta2Inv s ≠ 0) : s ^ 2 + 1 ≠ 0 := fun h ↦ hζ (by
  rw [localZeta2Inv_factor]
  have hs_sq : s ^ 2 ≠ 0 := pow_ne_zero 2 hs
  have hinv : 1 + (s ^ 2)⁻¹ = 0 := mul_left_cancel₀ hs_sq (by
    rw [mul_zero, mul_add, mul_one, mul_inv_cancel₀ hs_sq]
    exact h)
  rw [hinv, mul_zero])

/-- Inverse quadratic $L$-factor $L_v(1, \eta_v)^{-1} = 1 - \eta_v(\varpi_v) s^{-2}$. -/
def localQuadLInv (σ : QuadSplitType) (s : ℂ) : ℂ := 1 - σ.etaVal * (s ^ 2)⁻¹

/-- Inert inverse quadratic $L$-factor $1 + s^{-2}$. -/
@[simp] theorem localQuadLInv_inert (s : ℂ) : localQuadLInv .inert s = 1 + (s ^ 2)⁻¹ := by
  simp [localQuadLInv]

/-- Ramified inverse quadratic $L$-factor $1$. -/
@[simp] theorem localQuadLInv_ramified (s : ℂ) : localQuadLInv .ramified s = 1 := by
  simp [localQuadLInv]

/-- Split inverse quadratic $L$-factor $1 - s^{-2}$. -/
@[simp] theorem localQuadLInv_split (s : ℂ) : localQuadLInv .split s = 1 - (s ^ 2)⁻¹ := by
  simp [localQuadLInv]

/-- Inverse adjoint $L$-factor $L_v(1, \pi_v, \mathrm{Ad})^{-1} = (1 - s^{-2})(1 - \alpha^2
s^{-2})(1 - \alpha^{-2} s^{-2})$. -/
def localAdjointLInv (s α : ℂ) : ℂ :=
  (1 - (s ^ 2)⁻¹) * (1 - α ^ 2 * (s ^ 2)⁻¹) * (1 - (α ^ 2)⁻¹ * (s ^ 2)⁻¹)

/-- Weyl invariance of the inverse adjoint $L$-factor under $\alpha \mapsto \alpha^{-1}$. -/
theorem localAdjointLInv_inv (s α : ℂ) : localAdjointLInv s α⁻¹ = localAdjointLInv s α := by
  unfold localAdjointLInv
  rw [inv_pow, inv_inv]
  ring

/-- Inverse Rankin--Selberg / base-change central $L$-factor $L_v(1/2, \pi_{E_v} \otimes
\chi_v)^{-1}$. -/
def localBaseChangeLInv (σ : QuadSplitType) (s α c : ℂ) : ℂ :=
  match σ with
  | .inert => (1 - α ^ 2 * (s ^ 2)⁻¹) * (1 - (α ^ 2)⁻¹ * (s ^ 2)⁻¹)
  | .ramified => (1 - c * α * s⁻¹) * (1 - c * α⁻¹ * s⁻¹)
  | .split =>
      (1 - c * α * s⁻¹) * (1 - c⁻¹ * α * s⁻¹) *
        (1 - c * α⁻¹ * s⁻¹) * (1 - c⁻¹ * α⁻¹ * s⁻¹)

/-- Inert base-change inverse $L$-factor $(1 - \alpha^2 s^{-2})(1 - \alpha^{-2} s^{-2})$. -/
@[simp] theorem localBaseChangeLInv_inert (s α c : ℂ) : localBaseChangeLInv .inert s α c =
      (1 - α ^ 2 * (s ^ 2)⁻¹) * (1 - (α ^ 2)⁻¹ * (s ^ 2)⁻¹) := rfl

/-- Ramified base-change inverse $L$-factor $(1 - c \alpha s^{-1})(1 - c \alpha^{-1} s^{-1})$. -/
@[simp] theorem localBaseChangeLInv_ramified (s α c : ℂ) :
    localBaseChangeLInv .ramified s α c = (1 - c * α * s⁻¹) * (1 - c * α⁻¹ * s⁻¹) := rfl

/-- Split four-factor base-change inverse $L$-polynomial. -/
@[simp] theorem localBaseChangeLInv_split (s α c : ℂ) : localBaseChangeLInv .split s α c =
      (1 - c * α * s⁻¹) * (1 - c⁻¹ * α * s⁻¹) * (1 - c * α⁻¹ * s⁻¹) * (1 - c⁻¹ * α⁻¹ * s⁻¹) := rfl

/-- Unramified local Waldspurger--Ichino--Ikeda Euler factor ratio. -/
def waldspurgerLocalRatio (σ : QuadSplitType) (s α c : ℂ) : ℂ :=
  (localQuadLInv σ s * localAdjointLInv s α) /
    (localZeta2Inv s * localBaseChangeLInv σ s α c)

/-- Weyl invariance of `waldspurgerLocalRatio` under $\alpha \mapsto \alpha^{-1}$. -/
theorem waldspurgerLocalRatio_inv_satake (σ : QuadSplitType) (s α c : ℂ) :
    waldspurgerLocalRatio σ s α⁻¹ c = waldspurgerLocalRatio σ s α c := by
  unfold waldspurgerLocalRatio
  rw [localAdjointLInv_inv]
  congr 2
  cases σ with
  | inert =>
    simp only [localBaseChangeLInv_inert, inv_pow, inv_inv]
    ring
  | ramified =>
    simp only [localBaseChangeLInv_ramified, inv_inv]
    ring
  | split =>
    simp only [localBaseChangeLInv_split, inv_inv]
    ring

/-- Character inversion invariance of the split `waldspurgerLocalRatio` under $c \mapsto c^{-1}$. -/
theorem waldspurgerLocalRatio_split_inv_char (s α c : ℂ) :
    waldspurgerLocalRatio .split s α c⁻¹ = waldspurgerLocalRatio .split s α c := by
  unfold waldspurgerLocalRatio
  congr 2
  simp only [localBaseChangeLInv_split, inv_inv]
  ring

/-- Raw two-coset toric orbital sum $\Phi_{s, \alpha}(0) + c \Phi_{s, \alpha}(1)$ at a ramified
place. -/
def ramifiedToricSum (s α c : ℂ) : ℂ := macdonaldSpherical s α 0 + c * macdonaldSpherical s α 1

/-- Unilateral generating series $\sum_{m=0}^\infty \Phi_{s, \alpha}(m) z^m$. -/
def unilateralToricSeries (s α z : ℂ) : ℂ := ∑' m : ℕ, macdonaldSpherical s α (m : ℤ) * z ^ m

/-- Raw unramified local toric matrix-coefficient orbital integral over $E_v^\times / F_v^\times$
with $\mathrm{vol}(\mathcal{O}_{E_v}^\times / \mathcal{O}_{F_v}^\times) = 1$. -/
def rawToricOrbitalIntegral (σ : QuadSplitType) (s α c : ℂ) : ℂ :=
  match σ with
  | .inert => macdonaldSpherical s α 0
  | .ramified => ramifiedToricSum s α c
  | .split => ∑' n : ℤ, macdonaldSpherical s α n * c ^ n

/-- At an inert place, the raw orbital integral reduces to $\Phi_{s, \alpha}(0)$. -/
@[simp] theorem rawToricOrbitalIntegral_inert (s α c : ℂ) :
    rawToricOrbitalIntegral .inert s α c = macdonaldSpherical s α 0 := rfl

/-- At a ramified place, the raw orbital integral equals `ramifiedToricSum s α c`. -/
@[simp] theorem rawToricOrbitalIntegral_ramified (s α c : ℂ) :
    rawToricOrbitalIntegral .ramified s α c = ramifiedToricSum s α c := rfl

/-- At a split place, the raw orbital integral is $\sum_{n \in \mathbb{Z}} \Phi_{s, \alpha}(n) c^n$.
-/
@[simp] theorem rawToricOrbitalIntegral_split (s α c : ℂ) :
    rawToricOrbitalIntegral .split s α c = ∑' n : ℤ, macdonaldSpherical s α n * c ^ n := rfl

/-- Ichino--Ikeda normalized unramified local toric period integral, with zero fudge factors. -/
def normalizedToricIntegral (σ : QuadSplitType) (s α c : ℂ) : ℂ :=
  rawToricOrbitalIntegral σ s α c / waldspurgerLocalRatio σ s α c

/-! ### 4. Main Unramified Local Toric Integral Identities (Inert, Ramified, and Split) -/
/-- **Theorem A (Inert Euler-Factor Identity)**: `waldspurgerLocalRatio .inert s α 1 = 1`. -/
theorem waldspurgerLocalRatio_inert {s α : ℂ} (hζ : localZeta2Inv s ≠ 0)
    (hBC : localBaseChangeLInv .inert s α 1 ≠ 0) : waldspurgerLocalRatio .inert s α 1 = 1 := by
  unfold waldspurgerLocalRatio
  rw [localQuadLInv_inert, localAdjointLInv, localZeta2Inv_factor, localBaseChangeLInv_inert]
  have hden : (1 - (s ^ 2)⁻¹) * (1 + (s ^ 2)⁻¹) *
      ((1 - α ^ 2 * (s ^ 2)⁻¹) * (1 - (α ^ 2)⁻¹ * (s ^ 2)⁻¹)) ≠ 0 := by
    rw [← localZeta2Inv_factor, ← localBaseChangeLInv_inert (c := 1)]
    exact mul_ne_zero hζ hBC
  rw [div_eq_one_iff_eq hden]
  ring

/-- Inert equality between `rawToricOrbitalIntegral` and `waldspurgerLocalRatio`. -/
theorem rawToricOrbitalIntegral_inert_eq_waldspurgerLocalRatio {s α : ℂ}
    (hζ : localZeta2Inv s ≠ 0) (hBC : localBaseChangeLInv .inert s α 1 ≠ 0) :
    rawToricOrbitalIntegral .inert s α 1 = waldspurgerLocalRatio .inert s α 1 := by
  rw [rawToricOrbitalIntegral_inert, macdonaldSpherical_zero, waldspurgerLocalRatio_inert hζ hBC]

/-- At an inert place, `normalizedToricIntegral .inert s α 1 = 1`. -/
theorem normalizedToricIntegral_inert {s α : ℂ} (hζ : localZeta2Inv s ≠ 0)
    (hBC : localBaseChangeLInv .inert s α 1 ≠ 0) : normalizedToricIntegral .inert s α 1 = 1 := by
  rw [normalizedToricIntegral, rawToricOrbitalIntegral_inert_eq_waldspurgerLocalRatio hζ hBC,
    waldspurgerLocalRatio_inert hζ hBC, div_one]

/-- Rational form $1 + c (\alpha + \alpha^{-1}) / (s + s^{-1})$ of `ramifiedToricSum`. -/
theorem ramifiedToricSum_eq_div {s : ℂ} (hs : s ≠ 0) (hs2 : s ^ 2 + 1 ≠ 0) (α c : ℂ) :
    ramifiedToricSum s α c = 1 + c * (α + α⁻¹) / (s + s⁻¹) := by
  rw [ramifiedToricSum, macdonaldSpherical_zero, macdonaldSpherical_one hs hs2 α, mul_div_assoc]

/-- **Theorem B (Ramified Two-Coset Toric Identity)**: For $c \in \{1, -1\}$, `ramifiedToricSum s α
c = waldspurgerLocalRatio .ramified s α c` identically. -/
theorem ramifiedToricSum_eq_waldspurgerLocalRatio {s α c : ℂ} (hs : s ≠ 0) (hα : α ≠ 0)
    (hc : c = 1 ∨ c = -1) (hζ : localZeta2Inv s ≠ 0)
    (hBC : localBaseChangeLInv .ramified s α c ≠ 0) :
    ramifiedToricSum s α c = waldspurgerLocalRatio .ramified s α c := by
  have hs2 : s ^ 2 + 1 ≠ 0 := sq_add_one_ne_zero_of_localZeta2Inv_ne_zero hs hζ
  have hden_s : s + s⁻¹ ≠ 0 := self_add_inv_ne_zero hs hs2
  rw [ramifiedToricSum_eq_div hs hs2 α c, waldspurgerLocalRatio, eq_div_iff (mul_ne_zero hζ hBC),
    localQuadLInv_ramified, one_mul, localAdjointLInv, localZeta2Inv, localBaseChangeLInv_ramified]
  simp only [inv_eq_one_div] at hden_s ⊢
  rcases hc with rfl | rfl
  · field_simp [hs, hα, hden_s]
    ring
  · field_simp [hs, hα, hden_s]
    ring

/-- At a ramified place with $c \in \{1, -1\}$, `normalizedToricIntegral .ramified s α c = 1`. -/
theorem normalizedToricIntegral_ramified {s α c : ℂ} (hs : s ≠ 0) (hα : α ≠ 0)
    (hc : c = 1 ∨ c = -1) (hζ : localZeta2Inv s ≠ 0)
    (hBC : localBaseChangeLInv .ramified s α c ≠ 0) (hAd : localAdjointLInv s α ≠ 0) :
    normalizedToricIntegral .ramified s α c = 1 := by
  have hw : waldspurgerLocalRatio .ramified s α c ≠ 0 := by
    rw [waldspurgerLocalRatio, localQuadLInv_ramified, one_mul]
    exact div_ne_zero hAd (mul_ne_zero hζ hBC)
  rw [normalizedToricIntegral, rawToricOrbitalIntegral_ramified,
    ramifiedToricSum_eq_waldspurgerLocalRatio hs hα hc hζ hBC, div_self hw]

private lemma satake_monomial_mul_div_pow {s α z : ℂ} (hs : s ≠ 0) (hα : α ≠ 0)
    {m j : ℕ} (hj : j ≤ m) : α ^ ((m : ℤ) - 2 * (j : ℤ)) * (z / s) ^ m =
      (α * z / s) ^ (m - j) * (z / (α * s)) ^ j := by
  rw [show (m : ℤ) - 2 * (j : ℤ) = ((m - j : ℕ) : ℤ) - (j : ℤ) by omega,
    zpow_sub₀ hα, zpow_natCast, zpow_natCast,
    show (z / s) ^ m = (z / s) ^ (m - j) * (z / s) ^ j by rw [← pow_add, Nat.sub_add_cancel hj]]
  simp only [div_pow, mul_pow]
  field_simp [hs, hα, pow_ne_zero j hα, pow_ne_zero (m - j) hs, pow_ne_zero j hs]

private lemma norm_satakeCharPoly_mul_div_pow_le {s α z : ℂ} (hs : s ≠ 0) (hα : α ≠ 0) (m : ℕ) :
    ‖satakeCharPoly α m * (z / s) ^ m‖ ≤ (m + 1 : ℝ) * (max ‖α * z / s‖ ‖z / (α * s)‖) ^ m := by
  set r : ℝ := max ‖α * z / s‖ ‖z / (α * s)‖
  have hr0 : 0 ≤ r := le_trans (norm_nonneg _) (le_max_left _ _)
  unfold satakeCharPoly
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans
    ((Finset.sum_le_sum (g := fun _ ↦ r ^ m) (fun j hj ↦ ?_)).trans_eq ?_)
  · have hle : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [satake_monomial_mul_div_pow hs hα hle, norm_mul, norm_pow, norm_pow]
    exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) (m - j))
      (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) j)
      (pow_nonneg (norm_nonneg _) j) (pow_nonneg hr0 (m - j))).trans_eq
      (by rw [← pow_add, Nat.sub_add_cancel hle])
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    ring

private lemma summable_norm_macdonaldSpherical_mul_pow {s α z : ℂ} (hs : s ≠ 0) (hα : α ≠ 0)
    (h1 : ‖α * z / s‖ < 1) (h2 : ‖z / (α * s)‖ < 1) :
    Summable (fun m : ℕ ↦ ‖macdonaldSpherical s α (m : ℤ) * z ^ m‖) := by
  rw [← summable_nat_add_iff 2]
  set r : ℝ := max ‖α * z / s‖ ‖z / (α * s)‖
  have hr_norm : ‖r‖ < 1 := by
    rw [Real.norm_of_nonneg (le_trans (norm_nonneg _) (le_max_left _ _))]
    exact max_lt h1 h2
  have h_lin := summable_pow_mul_geometric_of_norm_lt_one 1 hr_norm
  have h_geo := summable_pow_mul_geometric_of_norm_lt_one 0 hr_norm
  let A : ℝ := ‖(1 + (s ^ 2)⁻¹)⁻¹‖
  let B : ℝ := ‖(s ^ 2)⁻¹ * (z / s) ^ 2‖
  have hdom : Summable (fun m : ℕ ↦
      A * ((r ^ 2 + B) * ((m : ℝ) ^ 1 * r ^ m) + (3 * r ^ 2 + B) * ((m : ℝ) ^ 0 * r ^ m))) :=
    ((h_lin.mul_left (r ^ 2 + B)).add (h_geo.mul_left (3 * r ^ 2 + B))).mul_left A
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hdom
  rw [show ((m + 2 : ℕ) : ℤ) = (((m + 1) + 1 : ℕ) : ℤ) by omega, macdonaldSpherical_natCast_succ]
  simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  rw [show m + 1 + 1 = m + 2 by omega]
  have halg : ((s ^ (m + 2))⁻¹ / (1 + (s ^ 2)⁻¹)) *
      (satakeCharPoly α (m + 2) - (s ^ 2)⁻¹ * satakeCharPoly α m) * z ^ (m + 2) =
      (1 + (s ^ 2)⁻¹)⁻¹ * (satakeCharPoly α (m + 2) * (z / s) ^ (m + 2) -
        ((s ^ 2)⁻¹ * (z / s) ^ 2) * (satakeCharPoly α m * (z / s) ^ m)) := by
    rw [div_eq_mul_inv, div_pow, ← inv_pow]
    ring
  rw [halg, norm_mul]
  have h_diff : ‖satakeCharPoly α (m + 2) * (z / s) ^ (m + 2) -
      ((s ^ 2)⁻¹ * (z / s) ^ 2) * (satakeCharPoly α m * (z / s) ^ m)‖ ≤
      ((m + 2 : ℕ) + 1 : ℝ) * r ^ (m + 2) + B * ((m + 1 : ℝ) * r ^ m) := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul ((s ^ 2)⁻¹ * (z / s) ^ 2)]
    exact add_le_add (norm_satakeCharPoly_mul_div_pow_le (z := z) hs hα (m + 2))
      (mul_le_mul_of_nonneg_left (norm_satakeCharPoly_mul_div_pow_le (z := z) hs hα m)
        (norm_nonneg _))
  refine (mul_le_mul_of_nonneg_left h_diff (norm_nonneg _)).trans_eq ?_
  push_cast
  ring

/-- Summability of $\sum_{m=0}^\infty \Phi_{s, \alpha}(m) z^m$ when $\|\alpha z / s\| < 1$ and $\|z
/ (\alpha s)\| < 1$. -/
theorem summable_macdonaldSpherical_mul_pow {s α z : ℂ} (hs : s ≠ 0) (hα : α ≠ 0)
    (h1 : ‖α * z / s‖ < 1) (h2 : ‖z / (α * s)‖ < 1) :
    Summable (fun m : ℕ ↦ macdonaldSpherical s α (m : ℤ) * z ^ m) :=
  (summable_norm_macdonaldSpherical_mul_pow hs hα h1 h2).of_norm

/-- Finite-horizon Hecke telescoping of the unilateral Macdonald partial sum for all $\alpha \ne 0$.
-/
theorem unilateralTelescoping_sum_range {s α : ℂ} (hs : s ≠ 0) (hs2 : s ^ 2 + 1 ≠ 0)
    (hα : α ≠ 0) (z : ℂ) (N : ℕ) : (1 - α * z / s) * (1 - z / (α * s)) *
        (∑ m ∈ Finset.range (N + 2), macdonaldSpherical s α (m : ℤ) * z ^ m) =
      1 - ((α + α⁻¹) / (s * (s ^ 2 + 1))) * z -
        ((α + α⁻¹) / s) * z * (macdonaldSpherical s α ((N + 1 : ℕ) : ℤ) * z ^ (N + 1)) +
        (z ^ 2 / s ^ 2) * (macdonaldSpherical s α (N : ℤ) * z ^ N) +
        (z ^ 2 / s ^ 2) * (macdonaldSpherical s α ((N + 1 : ℕ) : ℤ) * z ^ (N + 1)) := by
  have hpoly : (1 - α * z / s) * (1 - z / (α * s)) =
      1 - ((α + α⁻¹) / s) * z + z ^ 2 / s ^ 2 := by
    simp only [inv_eq_one_div]
    field_simp [hs, hα]
    ring
  rw [hpoly]
  induction N with
  | zero =>
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.cast_zero, macdonaldSpherical_zero, pow_zero, mul_one, zero_add, Nat.cast_one,
      pow_one]
    have hlin : 1 + (macdonaldSpherical s α 1 * z - ((α + α⁻¹) / s) * z) =
        1 - ((α + α⁻¹) / (s * (s ^ 2 + 1))) * z := by
      rw [macdonaldSpherical_one hs hs2 α]
      have hden : s + s⁻¹ ≠ 0 := self_add_inv_ne_zero hs hs2
      simp only [inv_eq_one_div] at hden ⊢
      field_simp [hs, hs2, hden]
      ring
    linear_combination hlin
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih,
      show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by omega,
      show ((k + 1 + 1 : ℕ) : ℤ) = (k : ℤ) + 2 by omega,
      show z ^ 2 / s ^ 2 = (s ^ 2)⁻¹ * z ^ 2 by ring]
    have hstep_z : (macdonaldSpherical s α ((k : ℤ) + 2) -
        ((α + α⁻¹) / s) * macdonaldSpherical s α ((k : ℤ) + 1) +
        (s ^ 2)⁻¹ * macdonaldSpherical s α (k : ℤ)) * z ^ (k + 2) = 0 := by
      rw [macdonaldSpherical_hecke_bilinear_step hs hs2 hα k, zero_mul]
    linear_combination hstep_z

private lemma one_sub_ne_zero_of_norm_lt_one {w : ℂ} (hw : ‖w‖ < 1) : 1 - w ≠ 0 := by
  intro h
  rw [(sub_eq_zero.mp h).symm, norm_one] at hw
  exact lt_irrefl 1 hw

private lemma norm_sq_lt_one {w : ℂ} (hw : ‖w‖ < 1) : ‖w ^ 2‖ < 1 := by
  rw [norm_pow, sq]
  exact (mul_lt_mul'' hw hw (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_one 1)

/-- Closed rational evaluation of `unilateralToricSeries` for all $\alpha \ne 0$ (including $\alpha
= \pm 1$). -/
theorem unilateralToricSeries_eq {s α z : ℂ} (hs : s ≠ 0) (hs2 : s ^ 2 + 1 ≠ 0)
    (hα : α ≠ 0) (h1 : ‖α * z / s‖ < 1) (h2 : ‖z / (α * s)‖ < 1) : unilateralToricSeries s α z =
      (1 - ((α + α⁻¹) / (s * (s ^ 2 + 1))) * z) / ((1 - α * z / s) * (1 - z / (α * s))) := by
  let a : ℕ → ℂ := fun m ↦ macdonaldSpherical s α (m : ℤ) * z ^ m
  let P : ℂ := (1 - α * z / s) * (1 - z / (α * s))
  let R : ℂ := 1 - ((α + α⁻¹) / (s * (s ^ 2 + 1))) * z
  have hP : P ≠ 0 := mul_ne_zero (one_sub_ne_zero_of_norm_lt_one h1)
    (one_sub_ne_zero_of_norm_lt_one h2)
  have hsum_norm : Summable (fun m : ℕ ↦ ‖a m‖) :=
    summable_norm_macdonaldSpherical_mul_pow hs hα h1 h2
  have hsum : Summable a := hsum_norm.of_norm
  have htend_shift : Tendsto (fun N : ℕ ↦ P * (∑ m ∈ Finset.range (N + 2), a m)) atTop
      (𝓝 (P * unilateralToricSeries s α z)) :=
    (((hasSum_iff_tendsto_nat_of_summable_norm hsum_norm).mp hsum.hasSum).comp
      (tendsto_add_atTop_nat 2)).const_mul P
  have ha0 : Tendsto a atTop (𝓝 0) := hsum.tendsto_atTop_zero
  have ha1 : Tendsto (fun N : ℕ ↦ a (N + 1)) atTop (𝓝 0) := ha0.comp (tendsto_add_atTop_nat 1)
  have htend_rhs : Tendsto (fun N : ℕ ↦
      R - ((α + α⁻¹) / s) * z * a (N + 1) + (z ^ 2 / s ^ 2) * a N +
        (z ^ 2 / s ^ 2) * a (N + 1)) atTop (𝓝 R) := by
    simpa only [mul_zero, sub_zero, add_zero] using
      (((tendsto_const_nhds (x := R)).sub (ha1.const_mul _)).add (ha0.const_mul _)).add
        (ha1.const_mul _)
  have htend_eq : Tendsto (fun N : ℕ ↦ P * (∑ m ∈ Finset.range (N + 2), a m)) atTop (𝓝 R) :=
    htend_rhs.congr (fun N ↦ (unilateralTelescoping_sum_range hs hs2 hα z N).symm)
  rw [eq_div_iff hP, mul_comm, tendsto_nhds_unique htend_shift htend_eq]

private lemma unilateral_pair_summable {s α c : ℂ} (hs : s ≠ 0) (hα : α ≠ 0) (hc0 : c ≠ 0)
    (h1 : ‖α * c / s‖ < 1) (h2 : ‖α / (c * s)‖ < 1)
    (h3 : ‖c / (α * s)‖ < 1) (h4 : ‖1 / (α * c * s)‖ < 1) :
    ‖α * c⁻¹ / s‖ < 1 ∧ ‖c⁻¹ / (α * s)‖ < 1 ∧
      Summable (fun m : ℕ ↦ macdonaldSpherical s α (m : ℤ) * c ^ (m : ℤ)) ∧
      Summable (fun m : ℕ ↦ macdonaldSpherical s α (-(m : ℤ)) * c ^ (-(m : ℤ))) := by
  have hpos : Summable (fun m : ℕ ↦ macdonaldSpherical s α (m : ℤ) * c ^ (m : ℤ)) := by
    simpa only [zpow_natCast] using summable_macdonaldSpherical_mul_pow hs hα h1 h3
  have h2' : ‖α * c⁻¹ / s‖ < 1 := by rwa [show α * c⁻¹ / s = α / (c * s) by field_simp [hs, hc0]]
  have h4' : ‖c⁻¹ / (α * s)‖ < 1 := by
    rwa [show c⁻¹ / (α * s) = 1 / (α * c * s) by field_simp [hs, hα, hc0]]
  refine ⟨h2', h4', hpos, (summable_macdonaldSpherical_mul_pow hs hα h2' h4').congr (fun _ ↦ ?_)⟩
  rw [macdonaldSpherical_neg, zpow_neg, zpow_natCast, inv_pow]

/-- Summability of $\sum_{n \in \mathbb{Z}} \Phi_{s, \alpha}(n) c^n$ on the open analytic annulus
$\|\alpha c / s\| < 1$, $\|\alpha / (c s)\| < 1$, $\|c / (\alpha s)\| < 1$, $\|1 / (\alpha c s)\| <
1$. -/
theorem summable_macdonaldSpherical_mul_zpow_of_strip {s α c : ℂ} (hs : s ≠ 0) (hα : α ≠ 0)
    (hc0 : c ≠ 0) (h1 : ‖α * c / s‖ < 1) (h2 : ‖α / (c * s)‖ < 1)
    (h3 : ‖c / (α * s)‖ < 1) (h4 : ‖1 / (α * c * s)‖ < 1) :
    Summable (fun n : ℤ ↦ macdonaldSpherical s α n * c ^ n) := by
  obtain ⟨_, _, hpos, hneg⟩ := unilateral_pair_summable hs hα hc0 h1 h2 h3 h4
  exact Summable.of_nat_of_neg hpos hneg

/-- **Theorem C (Split Bilateral Toric Series on the Analytic Annulus)**: On the open convergence
annulus, $\sum_{n \in \mathbb{Z}} \Phi_{s, \alpha}(n) c^n$ equals `waldspurgerLocalRatio .split s α
c` for all $\alpha \ne 0$. -/
theorem tsum_macdonaldSpherical_mul_zpow_of_strip {s α c : ℂ} (hs : s ≠ 0) (hα : α ≠ 0)
    (hc0 : c ≠ 0) (h1 : ‖α * c / s‖ < 1) (h2 : ‖α / (c * s)‖ < 1)
    (h3 : ‖c / (α * s)‖ < 1) (h4 : ‖1 / (α * c * s)‖ < 1) :
    (∑' n : ℤ, macdonaldSpherical s α n * c ^ n) = waldspurgerLocalRatio .split s α c := by
  have hs_inv_lt : ‖(s ^ 2)⁻¹‖ < 1 := by
    rw [show (s ^ 2)⁻¹ = (α * c / s) * (1 / (α * c * s)) by field_simp [hs, hα, hc0], norm_mul]
    exact (mul_lt_mul'' h1 h4 (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_one 1)
  have hζ : localZeta2Inv s ≠ 0 := by
    rw [localZeta2Inv, inv_pow_four_eq_sq]
    exact one_sub_ne_zero_of_norm_lt_one (norm_sq_lt_one hs_inv_lt)
  have hs2 : s ^ 2 + 1 ≠ 0 := sq_add_one_ne_zero_of_localZeta2Inv_ne_zero hs hζ
  obtain ⟨h2', h4', hpos_sum, hneg_sum⟩ := unilateral_pair_summable hs hα hc0 h1 h2 h3 h4
  rw [Summable.tsum_of_nat_of_neg hpos_sum hneg_sum,
    show (∑' m : ℕ, macdonaldSpherical s α (m : ℤ) * c ^ (m : ℤ)) =
      unilateralToricSeries s α c from tsum_congr (fun _ ↦ by rw [zpow_natCast]),
    show (∑' m : ℕ, macdonaldSpherical s α (-(m : ℤ)) * c ^ (-(m : ℤ))) =
      unilateralToricSeries s α c⁻¹ from
      tsum_congr (fun _ ↦ by rw [macdonaldSpherical_neg, zpow_neg, zpow_natCast, inv_pow]),
    macdonaldSpherical_zero, zpow_zero, mul_one,
    unilateralToricSeries_eq hs hs2 hα h1 h3, unilateralToricSeries_eq hs hs2 hα h2' h4']
  have hf1 : 1 - α * c / s ≠ 0 := one_sub_ne_zero_of_norm_lt_one h1
  have hf2 : 1 - c / (α * s) ≠ 0 := one_sub_ne_zero_of_norm_lt_one h3
  have hf3 : 1 - α * c⁻¹ / s ≠ 0 := one_sub_ne_zero_of_norm_lt_one h2'
  have hf4 : 1 - c⁻¹ / (α * s) ≠ 0 := one_sub_ne_zero_of_norm_lt_one h4'
  have e1 : 1 - c * α * s⁻¹ = 1 - α * c / s := by
    rw [div_eq_mul_inv]
    ring
  have e2 : 1 - c⁻¹ * α * s⁻¹ = 1 - α * c⁻¹ / s := by
    rw [div_eq_mul_inv]
    ring
  have e3 : 1 - c * α⁻¹ * s⁻¹ = 1 - c / (α * s) := by field_simp [hs, hα]
  have e4 : 1 - c⁻¹ * α⁻¹ * s⁻¹ = 1 - c⁻¹ / (α * s) := by field_simp [hs, hα]
  have hBC : localBaseChangeLInv .split s α c ≠ 0 := by
    rw [localBaseChangeLInv_split, e1, e2, e3, e4]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hf1 hf3) hf2) hf4
  rw [eq_comm, waldspurgerLocalRatio, div_eq_iff (mul_ne_zero hζ hBC), localQuadLInv_split,
    localAdjointLInv, localZeta2Inv_factor, localBaseChangeLInv_split, e1, e2, e3, e4]
  have hd12 : (1 - α * c / s) * (1 - c / (α * s)) ≠ 0 := mul_ne_zero hf1 hf2
  have hd34 : (1 - α * c⁻¹ / s) * (1 - c⁻¹ / (α * s)) ≠ 0 := mul_ne_zero hf3 hf4
  have hden_u : 1 + (s ^ 2)⁻¹ ≠ 0 := one_add_inv_sq_ne_zero hs hs2
  let u : ℂ := s⁻¹
  let t : ℂ := α + α⁻¹
  let w : ℂ := c + c⁻¹
  have hu2 : (s ^ 2)⁻¹ = u ^ 2 := (inv_pow s 2).symm
  have hcoef : (α + α⁻¹) / (s * (s ^ 2 + 1)) = t * u ^ 3 / (1 + u ^ 2) := by
    have hss2 : s * (s ^ 2 + 1) ≠ 0 := mul_ne_zero hs hs2
    change (α + α⁻¹) / (s * (s ^ 2 + 1)) = (α + α⁻¹) * s⁻¹ ^ 3 / (1 + s⁻¹ ^ 2)
    rw [← hu2]
    simp only [inv_eq_one_div] at hden_u ⊢
    field_simp [hs, hs2, hss2, hden_u]
  have ha_inv : α * α⁻¹ = 1 := mul_inv_cancel₀ hα
  have hc_inv : c * c⁻¹ = 1 := mul_inv_cancel₀ hc0
  let D1 : ℂ := 1 - t * c * u + c ^ 2 * u ^ 2
  let D2 : ℂ := 1 - t * c⁻¹ * u + (c⁻¹) ^ 2 * u ^ 2
  have hD1 : (1 - α * c / s) * (1 - c / (α * s)) = D1 := by
    rw [div_eq_mul_inv, show c / (α * s) = c * α⁻¹ * s⁻¹ by
      rw [div_eq_mul_inv, mul_inv_rev]
      ring]
    linear_combination c ^ 2 * u ^ 2 * ha_inv
  have hD2 : (1 - α * c⁻¹ / s) * (1 - c⁻¹ / (α * s)) = D2 := by
    rw [div_eq_mul_inv, show c⁻¹ / (α * s) = c⁻¹ * α⁻¹ * s⁻¹ by
      rw [div_eq_mul_inv, mul_inv_rev]
      ring]
    linear_combination (c⁻¹) ^ 2 * u ^ 2 * ha_inv
  have hsumD : D1 + D2 = 2 - t * w * u + (w ^ 2 - 2) * u ^ 2 := by
    linear_combination -2 * u ^ 2 * hc_inv
  have hlinD : c * D2 + c⁻¹ * D1 = w * (1 + u ^ 2) - 2 * t * u := by
    linear_combination (-2 * t * u + w * u ^ 2) * hc_inv
  have hprodD : D1 * D2 =
      1 - t * w * u + (t ^ 2 + w ^ 2 - 2) * u ^ 2 - t * w * u ^ 3 + u ^ 4 := by
    linear_combination (t ^ 2 * u ^ 2 - 2 * u ^ 2 - t * w * u ^ 3 +
      (c * c⁻¹ + 1) * u ^ 4) * hc_inv
  have hadj : (1 - α ^ 2 * u ^ 2) * (1 - (α ^ 2)⁻¹ * u ^ 2) =
      1 - (t ^ 2 - 2) * u ^ 2 + u ^ 4 := by
    rw [← inv_pow α 2]
    linear_combination (2 * u ^ 2 + (α * α⁻¹ + 1) * u ^ 4) * ha_inv
  have hcore : ((1 + u ^ 2 - t * u ^ 3 * c) * D2 +
      (1 + u ^ 2 - t * u ^ 3 * c⁻¹) * D1 - (1 + u ^ 2) * (D1 * D2)) =
      (1 - u ^ 2) * (1 - (t ^ 2 - 2) * u ^ 2 + u ^ 4) := by
    calc
      (1 + u ^ 2 - t * u ^ 3 * c) * D2 + (1 + u ^ 2 - t * u ^ 3 * c⁻¹) * D1 -
          (1 + u ^ 2) * (D1 * D2)
          = (1 + u ^ 2) * (D1 + D2) - t * u ^ 3 * (c * D2 + c⁻¹ * D1) -
              (1 + u ^ 2) * (D1 * D2) := by ring
      _ = (1 + u ^ 2) * (2 - t * w * u + (w ^ 2 - 2) * u ^ 2) -
            t * u ^ 3 * (w * (1 + u ^ 2) - 2 * t * u) -
            (1 + u ^ 2) *
              (1 - t * w * u + (t ^ 2 + w ^ 2 - 2) * u ^ 2 - t * w * u ^ 3 + u ^ 4) := by
            rw [hsumD, hlinD, hprodD]
      _ = (1 - u ^ 2) * (1 - (t ^ 2 - 2) * u ^ 2 + u ^ 4) := by ring
  have hprod_rearr : (1 - α * c / s) * (1 - α * c⁻¹ / s) *
      (1 - c / (α * s)) * (1 - c⁻¹ / (α * s)) = D1 * D2 := by
    rw [← hD1, ← hD2]
    ring
  rw [hcoef, hprod_rearr, hD1, hD2, hu2, mul_assoc (1 - u ^ 2), hadj]
  have hD1_ne : D1 ≠ 0 := by rwa [← hD1]
  have hD2_ne : D2 ≠ 0 := by rwa [← hD2]
  have hden_u' : 1 + u ^ 2 ≠ 0 := by rwa [← hu2]
  rw [show 1 - t * u ^ 3 / (1 + u ^ 2) * c = (1 + u ^ 2 - t * u ^ 3 * c) / (1 + u ^ 2) by
      field_simp [hden_u'],
    show 1 - t * u ^ 3 / (1 + u ^ 2) * c⁻¹ = (1 + u ^ 2 - t * u ^ 3 * c⁻¹) / (1 + u ^ 2) by
      field_simp [hden_u']]
  calc
    (1 - u ^ 2) * ((1 - u ^ 2) * (1 - (t ^ 2 - 2) * u ^ 2 + u ^ 4))
        = (1 - u ^ 2) * ((1 + u ^ 2 - t * u ^ 3 * c) * D2 +
            (1 + u ^ 2 - t * u ^ 3 * c⁻¹) * D1 - (1 + u ^ 2) * (D1 * D2)) := by rw [← hcore]
    _ = ((1 + u ^ 2 - t * u ^ 3 * c) / (1 + u ^ 2) / D1 +
          (1 + u ^ 2 - t * u ^ 3 * c⁻¹) / (1 + u ^ 2) / D2 - 1) *
          ((1 - u ^ 2) * (1 + u ^ 2) * (D1 * D2)) := by
          field_simp [hD1_ne, hD2_ne, hden_u']

private lemma strip_bounds_of_unitary_char {s α c : ℂ} (hs : s ≠ 0) (hα : α ≠ 0)
    (hαs : ‖α / s‖ < 1) (hαsinv : ‖(α * s)⁻¹‖ < 1) (hc : ‖c‖ = 1) :
    c ≠ 0 ∧ ‖α * c / s‖ < 1 ∧ ‖α / (c * s)‖ < 1 ∧ ‖c / (α * s)‖ < 1 ∧ ‖1 / (α * c * s)‖ < 1 := by
  have hc0 : c ≠ 0 := fun h ↦ zero_ne_one (by rwa [h, norm_zero] at hc)
  refine ⟨hc0, ?_, ?_, ?_, ?_⟩
  · rwa [show α * c / s = (α / s) * c by ring, norm_mul, hc, mul_one]
  · rwa [show α / (c * s) = (α / s) / c by field_simp [hs, hc0], norm_div, hc, div_one]
  · rwa [div_eq_mul_inv, norm_mul, hc, one_mul]
  · rwa [show 1 / (α * c * s) = (α * s)⁻¹ / c by field_simp [hs, hα, hc0], norm_div, hc, div_one]

/-- **Theorem C.1 (Split Unitary Summability)**: For $\|c\| = 1$, $\|\alpha / s\| < 1$, and
$\|(\alpha s)^{-1}\| < 1$, $\sum_{n \in \mathbb{Z}} \Phi_{s, \alpha}(n) c^n$ is summable. -/
theorem summable_macdonaldSpherical_mul_zpow {s α c : ℂ} (hs : s ≠ 0) (hα : α ≠ 0)
    (hαs : ‖α / s‖ < 1) (hαsinv : ‖(α * s)⁻¹‖ < 1) (hc : ‖c‖ = 1) :
    Summable (fun n : ℤ ↦ macdonaldSpherical s α n * c ^ n) := by
  obtain ⟨hc0, h1, h2, h3, h4⟩ := strip_bounds_of_unitary_char hs hα hαs hαsinv hc
  exact summable_macdonaldSpherical_mul_zpow_of_strip hs hα hc0 h1 h2 h3 h4

/-- **Theorem C.2 (Split Unitary Bilateral Identity)**: For $\|c\| = 1$, $\|\alpha / s\| < 1$, and
$\|(\alpha s)^{-1}\| < 1$, $\sum_{n \in \mathbb{Z}} \Phi_{s, \alpha}(n) c^n$ equals
`waldspurgerLocalRatio .split s α c`. -/
theorem tsum_macdonaldSpherical_mul_zpow {s α c : ℂ} (hs : s ≠ 0) (hα : α ≠ 0)
    (hαs : ‖α / s‖ < 1) (hαsinv : ‖(α * s)⁻¹‖ < 1) (hc : ‖c‖ = 1) :
    (∑' n : ℤ, macdonaldSpherical s α n * c ^ n) = waldspurgerLocalRatio .split s α c := by
  obtain ⟨hc0, h1, h2, h3, h4⟩ := strip_bounds_of_unitary_char hs hα hαs hαsinv hc
  exact tsum_macdonaldSpherical_mul_zpow_of_strip hs hα hc0 h1 h2 h3 h4

private lemma localBaseChangeLInv_ne_zero_of_unitary_strip (σ : QuadSplitType) {s α c : ℂ}
    (hs : s ≠ 0) (hα : α ≠ 0) (hαs : ‖α / s‖ < 1) (hαsinv : ‖(α * s)⁻¹‖ < 1)
    (hc : match σ with | .inert => c = 1 | .ramified => c = 1 ∨ c = -1 | .split => ‖c‖ = 1) :
    localBaseChangeLInv σ s α c ≠ 0 := by
  cases σ with
  | inert =>
    rw [localBaseChangeLInv_inert]
    have hf1 : 1 - α ^ 2 * (s ^ 2)⁻¹ ≠ 0 := by
      rw [show α ^ 2 * (s ^ 2)⁻¹ = (α / s) ^ 2 by rw [div_pow, div_eq_mul_inv]]
      exact one_sub_ne_zero_of_norm_lt_one (norm_sq_lt_one hαs)
    have hf2 : 1 - (α ^ 2)⁻¹ * (s ^ 2)⁻¹ ≠ 0 := by
      have heq : (α ^ 2)⁻¹ * (s ^ 2)⁻¹ = ((α * s)⁻¹) ^ 2 := by
        rw [mul_inv_rev, mul_pow]
        ring
      rw [heq]
      exact one_sub_ne_zero_of_norm_lt_one (norm_sq_lt_one hαsinv)
    exact mul_ne_zero hf1 hf2
  | ramified =>
    have hc_norm : ‖c‖ = 1 := by
      rcases hc with rfl | rfl
      · exact norm_one
      · rw [norm_neg, norm_one]
    obtain ⟨_, h1, _, h3, _⟩ := strip_bounds_of_unitary_char hs hα hαs hαsinv hc_norm
    have e1 : 1 - c * α * s⁻¹ = 1 - α * c / s := by
      rw [div_eq_mul_inv]
      ring
    rw [localBaseChangeLInv_ramified, e1, show 1 - c * α⁻¹ * s⁻¹ = 1 - c / (α * s) by
      field_simp [hs, hα]]
    exact mul_ne_zero (one_sub_ne_zero_of_norm_lt_one h1) (one_sub_ne_zero_of_norm_lt_one h3)
  | split =>
    obtain ⟨hc0, h1, h2, h3, h4⟩ := strip_bounds_of_unitary_char hs hα hαs hαsinv hc
    have e1 : 1 - c * α * s⁻¹ = 1 - α * c / s := by
      rw [div_eq_mul_inv]
      ring
    rw [localBaseChangeLInv_split, e1,
      show 1 - c⁻¹ * α * s⁻¹ = 1 - α / (c * s) by field_simp [hs, hc0],
      show 1 - c * α⁻¹ * s⁻¹ = 1 - c / (α * s) by field_simp [hs, hα],
      show 1 - c⁻¹ * α⁻¹ * s⁻¹ = 1 - 1 / (α * c * s) by field_simp [hs, hα, hc0]]
    exact mul_ne_zero
      (mul_ne_zero
        (mul_ne_zero (one_sub_ne_zero_of_norm_lt_one h1) (one_sub_ne_zero_of_norm_lt_one h2))
        (one_sub_ne_zero_of_norm_lt_one h3))
      (one_sub_ne_zero_of_norm_lt_one h4)

private lemma euler_factors_ne_zero_of_unitary_strip {s α : ℂ} (hs : s ≠ 0) (hα : α ≠ 0)
    (hαs : ‖α / s‖ < 1) (hαsinv : ‖(α * s)⁻¹‖ < 1) :
    ‖(s ^ 2)⁻¹‖ < 1 ∧ localZeta2Inv s ≠ 0 ∧ localAdjointLInv s α ≠ 0 := by
  have hs_inv : ‖(s ^ 2)⁻¹‖ < 1 := by
    rw [show (s ^ 2)⁻¹ = (α / s) * (α * s)⁻¹ by field_simp [hs, hα], norm_mul]
    exact (mul_lt_mul'' hαs hαsinv (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_one 1)
  have hζ : localZeta2Inv s ≠ 0 := by
    rw [localZeta2Inv, inv_pow_four_eq_sq]
    exact one_sub_ne_zero_of_norm_lt_one (norm_sq_lt_one hs_inv)
  have hInert := localBaseChangeLInv_ne_zero_of_unitary_strip .inert (c := 1) hs hα hαs hαsinv rfl
  rw [localBaseChangeLInv_inert] at hInert
  refine ⟨hs_inv, hζ, ?_⟩
  rw [localAdjointLInv, mul_assoc]
  exact mul_ne_zero (one_sub_ne_zero_of_norm_lt_one hs_inv) hInert

/-- At a split place on the unitary strip with $\|c\| = 1$, `normalizedToricIntegral .split s α c =
1`. -/
theorem normalizedToricIntegral_split {s α c : ℂ} (hs : s ≠ 0) (hα : α ≠ 0)
    (hαs : ‖α / s‖ < 1) (hαsinv : ‖(α * s)⁻¹‖ < 1) (hc : ‖c‖ = 1) :
    normalizedToricIntegral .split s α c = 1 := by
  obtain ⟨hs_inv, hζ, hAd⟩ := euler_factors_ne_zero_of_unitary_strip hs hα hαs hαsinv
  have hQ : localQuadLInv .split s ≠ 0 := by
    rw [localQuadLInv_split]
    exact one_sub_ne_zero_of_norm_lt_one hs_inv
  have hBC := localBaseChangeLInv_ne_zero_of_unitary_strip .split hs hα hαs hαsinv hc
  have hw : waldspurgerLocalRatio .split s α c ≠ 0 :=
    div_ne_zero (mul_ne_zero hQ hAd) (mul_ne_zero hζ hBC)
  rw [normalizedToricIntegral, rawToricOrbitalIntegral_split,
    tsum_macdonaldSpherical_mul_zpow hs hα hαs hαsinv hc, div_self hw]

/-- **Unified Unramified Local Waldspurger--Ichino--Ikeda Toric Period Theorem**: Across all three
splitting types $\sigma$, `normalizedToricIntegral σ s α c = 1` on the unitary strip $\|\alpha / s\|
< 1$, $\|(\alpha s)^{-1}\| < 1$ with zero ad-hoc fudge factors. -/
theorem normalizedToricIntegral_eq_one (σ : QuadSplitType) {s α c : ℂ} (hs : s ≠ 0) (hα : α ≠ 0)
    (hαs : ‖α / s‖ < 1) (hαsinv : ‖(α * s)⁻¹‖ < 1)
    (hc : match σ with | .inert => c = 1 | .ramified => c = 1 ∨ c = -1 | .split => ‖c‖ = 1) :
    normalizedToricIntegral σ s α c = 1 := by
  obtain ⟨_, hζ, hAd⟩ := euler_factors_ne_zero_of_unitary_strip hs hα hαs hαsinv
  have hBC := localBaseChangeLInv_ne_zero_of_unitary_strip σ hs hα hαs hαsinv hc
  cases σ with
  | inert =>
    subst hc
    exact normalizedToricIntegral_inert hζ hBC
  | ramified => exact normalizedToricIntegral_ramified hs hα hc hζ hBC hAd
  | split => exact normalizedToricIntegral_split hs hα hαs hαsinv hc

/-! ### 5. Tempered Ramanujan Positivity, Concrete Numerical Witnesses, and Sharpness -/
private lemma conj_pair_euler_pos {u : ℂ} (hu : ‖u‖ = 1) {r : ℝ} (hr : |r| < 1) :
    ∃ x : ℝ, 0 < x ∧ (1 - u * (r : ℂ)) * (1 - u⁻¹ * (r : ℂ)) = (x : ℂ) := by
  have hu0 : u ≠ 0 := fun h ↦ zero_ne_one (by rwa [h, norm_zero] at hu)
  have hnormSq : Complex.normSq u = 1 := by rw [Complex.normSq_eq_norm_sq, hu, one_pow]
  have hconj : (starRingEnd ℂ) u = u⁻¹ := mul_left_cancel₀ hu0 (by
    rw [Complex.mul_conj, hnormSq, Complex.ofReal_one, mul_inv_cancel₀ hu0])
  have hstar : 1 - u⁻¹ * (r : ℂ) = (starRingEnd ℂ) (1 - u * (r : ℂ)) := by
    rw [map_sub, map_one, map_mul, Complex.conj_ofReal, hconj]
  refine ⟨Complex.normSq (1 - u * (r : ℂ)), Complex.normSq_pos.mpr ?_,
    by rw [hstar, Complex.mul_conj]⟩
  apply one_sub_ne_zero_of_norm_lt_one
  rwa [norm_mul, hu, one_mul, Complex.norm_real, Real.norm_eq_abs]

private lemma exists_pos_real_waldspurgerLocalRatio_tempered (σ : QuadSplitType) {q : ℝ}
    (hq : 1 < q) {α c : ℂ} (hα : ‖α‖ = 1)
    (hc : match σ with | .inert => c = 1 | .ramified => c = 1 ∨ c = -1 | .split => ‖c‖ = 1) :
    ∃ x : ℝ, 0 < x ∧ waldspurgerLocalRatio σ (Real.sqrt q) α c = (x : ℂ) := by
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  have hsqrt_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hsqrt_gt : 1 < Real.sqrt q := (Real.lt_sqrt zero_le_one).mpr (by linarith)
  have hq_inv_lt : |q⁻¹| < 1 := by
    rw [abs_of_pos (inv_pos.mpr hq0)]
    exact inv_lt_one_of_one_lt₀ hq
  have hsqrt_inv_lt : |(Real.sqrt q)⁻¹| < 1 := by
    rw [abs_of_pos (inv_pos.mpr hsqrt_pos)]
    exact inv_lt_one_of_one_lt₀ hsqrt_gt
  have hs_sq : ((Real.sqrt q : ℂ) ^ 2)⁻¹ = ((q⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (le_of_lt hq0), ← Complex.ofReal_inv]
  have hs_pow4 : ((Real.sqrt q : ℂ) ^ 4)⁻¹ = (((q ^ 2)⁻¹ : ℝ) : ℂ) := by
    rw [inv_pow_four_eq_sq, hs_sq, ← Complex.ofReal_pow, inv_pow]
  have hs_inv : (Real.sqrt q : ℂ)⁻¹ = (((Real.sqrt q)⁻¹ : ℝ) : ℂ) :=
    (Complex.ofReal_inv (Real.sqrt q)).symm
  have hα2 : ‖α ^ 2‖ = 1 := by rw [norm_pow, hα, one_pow]
  have hζ_pos : 0 < 1 - (q ^ 2)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ (by nlinarith))
  have hζ_eq : localZeta2Inv (Real.sqrt q) = ((1 - (q ^ 2)⁻¹ : ℝ) : ℂ) := by
    rw [localZeta2Inv, hs_pow4, ← Complex.ofReal_one, ← Complex.ofReal_sub]
  obtain ⟨adP, hadP_pos, hadP_eq⟩ := conj_pair_euler_pos hα2 hq_inv_lt
  have hAd_pos : 0 < (1 - q⁻¹) * adP := mul_pos (sub_pos.mpr (inv_lt_one_of_one_lt₀ hq)) hadP_pos
  have hAd_eq : localAdjointLInv (Real.sqrt q) α = (((1 - q⁻¹) * adP : ℝ) : ℂ) := by
    rw [localAdjointLInv, mul_assoc, hs_sq, hadP_eq, ← Complex.ofReal_one,
      ← Complex.ofReal_sub, ← Complex.ofReal_mul]
  obtain ⟨qR, hqR_pos, hqR_eq⟩ : ∃ qR : ℝ, 0 < qR ∧ localQuadLInv σ (Real.sqrt q) = (qR : ℂ) := by
    cases σ with
    | inert =>
      exact ⟨1 + q⁻¹, by positivity,
        by rw [localQuadLInv_inert, hs_sq, Complex.ofReal_add, Complex.ofReal_one]⟩
    | ramified => exact ⟨1, zero_lt_one, by rw [localQuadLInv_ramified, Complex.ofReal_one]⟩
    | split =>
      exact ⟨1 - q⁻¹, sub_pos.mpr (inv_lt_one_of_one_lt₀ hq),
        by rw [localQuadLInv_split, hs_sq, Complex.ofReal_sub, Complex.ofReal_one]⟩
  obtain ⟨bR, hbR_pos, hbR_eq⟩ :
      ∃ bR : ℝ, 0 < bR ∧ localBaseChangeLInv σ (Real.sqrt q) α c = (bR : ℂ) := by
    cases σ with
    | inert => exact ⟨adP, hadP_pos, by rw [localBaseChangeLInv_inert, hs_sq, hadP_eq]⟩
    | ramified =>
      rcases hc with rfl | rfl
      · obtain ⟨b1, hb1_pos, hb1_eq⟩ := conj_pair_euler_pos hα hsqrt_inv_lt
        exact ⟨b1, hb1_pos, by rw [localBaseChangeLInv_ramified, hs_inv, one_mul, one_mul, hb1_eq]⟩
      · have hneg_lt : |-((Real.sqrt q)⁻¹)| < 1 := by rwa [abs_neg]
        obtain ⟨b2, hb2_pos, hb2_eq⟩ := conj_pair_euler_pos hα hneg_lt
        refine ⟨b2, hb2_pos, ?_⟩
        rw [localBaseChangeLInv_ramified, hs_inv]
        have heq : (1 - (-1) * α * (((Real.sqrt q)⁻¹ : ℝ) : ℂ)) *
            (1 - (-1) * α⁻¹ * (((Real.sqrt q)⁻¹ : ℝ) : ℂ)) =
            (1 - α * ((-((Real.sqrt q)⁻¹) : ℝ) : ℂ)) *
              (1 - α⁻¹ * ((-((Real.sqrt q)⁻¹) : ℝ) : ℂ)) := by
          push_cast
          ring
        rw [heq, hb2_eq]
    | split =>
      have hu1 : ‖c * α‖ = 1 := by rw [norm_mul, hc, hα, mul_one]
      have hu2 : ‖c⁻¹ * α‖ = 1 := by rw [norm_mul, norm_inv, hc, inv_one, hα, mul_one]
      obtain ⟨x1, hx1_pos, hx1_eq⟩ := conj_pair_euler_pos hu1 hsqrt_inv_lt
      obtain ⟨x2, hx2_pos, hx2_eq⟩ := conj_pair_euler_pos hu2 hsqrt_inv_lt
      refine ⟨x1 * x2, mul_pos hx1_pos hx2_pos, ?_⟩
      rw [localBaseChangeLInv_split, hs_inv]
      let r0 : ℂ := (((Real.sqrt q)⁻¹ : ℝ) : ℂ)
      have hrearr : (1 - c * α * r0) * (1 - c⁻¹ * α * r0) *
          (1 - c * α⁻¹ * r0) * (1 - c⁻¹ * α⁻¹ * r0) =
          ((1 - (c * α) * r0) * (1 - (c * α)⁻¹ * r0)) *
            ((1 - (c⁻¹ * α) * r0) * (1 - (c⁻¹ * α)⁻¹ * r0)) := by
        rw [mul_inv_rev, mul_inv_rev, inv_inv]
        ring
      rw [hrearr, hx1_eq, hx2_eq, Complex.ofReal_mul]
  refine ⟨(qR * ((1 - q⁻¹) * adP)) / ((1 - (q ^ 2)⁻¹) * bR),
    div_pos (mul_pos hqR_pos hAd_pos) (mul_pos hζ_pos hbR_pos), ?_⟩
  rw [waldspurgerLocalRatio, hqR_eq, hAd_eq, hζ_eq, hbR_eq,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_div]

/-- **Tempered Real-Valuedness**: For $q > 1$, $s = \sqrt{q}$, tempered $\|\alpha\| = 1$, and
unitary character $c$, `waldspurgerLocalRatio` has zero imaginary part. -/
theorem waldspurgerLocalRatio_tempered_im_eq_zero (σ : QuadSplitType) {q : ℝ} (hq : 1 < q)
    {α c : ℂ} (hα : ‖α‖ = 1)
    (hc : match σ with | .inert => c = 1 | .ramified => c = 1 ∨ c = -1 | .split => ‖c‖ = 1) :
    (waldspurgerLocalRatio σ (Real.sqrt q) α c).im = 0 := by
  obtain ⟨x, _, hx⟩ := exists_pos_real_waldspurgerLocalRatio_tempered σ hq hα hc
  rw [hx, Complex.ofReal_im]

/-- **Tempered Ramanujan Positivity**: For $q > 1$, $s = \sqrt{q}$, tempered $\|\alpha\| = 1$, and
unitary character $c$, `waldspurgerLocalRatio` has strictly positive real part. -/
theorem waldspurgerLocalRatio_tempered_re_pos (σ : QuadSplitType) {q : ℝ} (hq : 1 < q)
    {α c : ℂ} (hα : ‖α‖ = 1)
    (hc : match σ with | .inert => c = 1 | .ramified => c = 1 ∨ c = -1 | .split => ‖c‖ = 1) :
    0 < (waldspurgerLocalRatio σ (Real.sqrt q) α c).re := by
  obtain ⟨x, hx_pos, hx⟩ := exists_pos_real_waldspurgerLocalRatio_tempered σ hq hα hc
  rw [hx, Complex.ofReal_re]
  exact hx_pos

private lemma tempered_unitary_strip_of_gt_one {q : ℝ} (hq : 1 < q) {α : ℂ} (hα : ‖α‖ = 1) :
    (Real.sqrt q : ℂ) ≠ 0 ∧ α ≠ 0 ∧ ‖α / (Real.sqrt q : ℂ)‖ < 1 ∧
      ‖(α * (Real.sqrt q : ℂ))⁻¹‖ < 1 := by
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  have hsqrt_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hsqrt_gt : 1 < Real.sqrt q := (Real.lt_sqrt zero_le_one).mpr (by linarith)
  have hs : (Real.sqrt q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hsqrt_pos)
  have hα0 : α ≠ 0 := fun h ↦ zero_ne_one (by rwa [h, norm_zero] at hα)
  have hnorm_s : ‖(Real.sqrt q : ℂ)‖ = Real.sqrt q := by
    rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hsqrt_pos)]
  refine ⟨hs, hα0, ?_, ?_⟩
  · rw [norm_div, hα, hnorm_s, one_div]
    exact inv_lt_one_of_one_lt₀ hsqrt_gt
  · rw [norm_inv, norm_mul, hα, one_mul, hnorm_s]
    exact inv_lt_one_of_one_lt₀ hsqrt_gt

private lemma exists_pos_real_rawToricOrbitalIntegral_tempered (σ : QuadSplitType) {q : ℝ}
    (hq : 1 < q) {α c : ℂ} (hα : ‖α‖ = 1)
    (hc : match σ with | .inert => c = 1 | .ramified => c = 1 ∨ c = -1 | .split => ‖c‖ = 1) :
    ∃ x : ℝ, 0 < x ∧ rawToricOrbitalIntegral σ (Real.sqrt q) α c = (x : ℂ) := by
  obtain ⟨hs, hα0, hαs, hαsinv⟩ := tempered_unitary_strip_of_gt_one hq hα
  have hnorm1 := normalizedToricIntegral_eq_one σ hs hα0 hαs hαsinv hc
  obtain ⟨x, hx_pos, hx⟩ := exists_pos_real_waldspurgerLocalRatio_tempered σ hq hα hc
  have hw_ne : waldspurgerLocalRatio σ (Real.sqrt q) α c ≠ 0 := by
    rw [hx]
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt hx_pos)
  rw [normalizedToricIntegral, div_eq_one_iff_eq hw_ne] at hnorm1
  exact ⟨x, hx_pos, hnorm1.trans hx⟩

/-- For $q > 1$, $s = \sqrt{q}$, tempered $\|\alpha\| = 1$, and unitary character $c$,
`rawToricOrbitalIntegral` has zero imaginary part. -/
theorem rawToricOrbitalIntegral_tempered_im_eq_zero (σ : QuadSplitType) {q : ℝ} (hq : 1 < q)
    {α c : ℂ} (hα : ‖α‖ = 1)
    (hc : match σ with | .inert => c = 1 | .ramified => c = 1 ∨ c = -1 | .split => ‖c‖ = 1) :
    (rawToricOrbitalIntegral σ (Real.sqrt q) α c).im = 0 := by
  obtain ⟨x, _, hx⟩ := exists_pos_real_rawToricOrbitalIntegral_tempered σ hq hα hc
  rw [hx, Complex.ofReal_im]

/-- For $q > 1$, $s = \sqrt{q}$, tempered $\|\alpha\| = 1$, and unitary character $c$,
`rawToricOrbitalIntegral` has strictly positive real part across all three splitting types. -/
theorem rawToricOrbitalIntegral_tempered_re_pos (σ : QuadSplitType) {q : ℝ} (hq : 1 < q)
    {α c : ℂ} (hα : ‖α‖ = 1)
    (hc : match σ with | .inert => c = 1 | .ramified => c = 1 ∨ c = -1 | .split => ‖c‖ = 1) :
    0 < (rawToricOrbitalIntegral σ (Real.sqrt q) α c).re := by
  obtain ⟨x, hx_pos, hx⟩ := exists_pos_real_rawToricOrbitalIntegral_tempered σ hq hα hc
  rw [hx, Complex.ofReal_re]
  exact hx_pos

/-! #### Concrete Numerical Sanity-Check Witnesses -/
/-- Exact rational evaluation $\Phi_{2, 3/2}(1) = 13 / 15$ at $q = 4$, $s = 2$, $\alpha = 3 / 2$. -/
theorem macdonaldSpherical_two_three_halves_one : macdonaldSpherical 2 (3 / 2) 1 = 13 / 15 := by
  rw [macdonaldSpherical_one (by norm_num) (by norm_num)]
  norm_num

/-- Ramified sanity checks at $(q, s, \alpha) = (4, 2, 3/2)$ for $c = 1$ ($28/15$) and $c = -1$
($2/15$). -/
theorem ramified_two_three_halves : ramifiedToricSum 2 (3 / 2) 1 = 28 / 15 ∧
      waldspurgerLocalRatio .ramified 2 (3 / 2) 1 = 28 / 15 ∧
      ramifiedToricSum 2 (3 / 2) (-1) = 2 / 15 ∧
      waldspurgerLocalRatio .ramified 2 (3 / 2) (-1) = 2 / 15 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ramifiedToricSum, macdonaldSpherical_zero, macdonaldSpherical_two_three_halves_one]
    norm_num
  · rw [waldspurgerLocalRatio, localQuadLInv_ramified, localAdjointLInv, localZeta2Inv,
      localBaseChangeLInv_ramified]
    norm_num
  · rw [ramifiedToricSum, macdonaldSpherical_zero, macdonaldSpherical_two_three_halves_one]
    norm_num
  · rw [waldspurgerLocalRatio, localQuadLInv_ramified, localAdjointLInv, localZeta2Inv,
      localBaseChangeLInv_ramified]
    norm_num

/-- Complementary-series split `tsum` witnesses at $(q, s, \alpha) = (4, 2, 3/2)$: $42/5$ at $c = 1$
and $3/70$ at $c = -1$. -/
theorem tsum_split_two_three_halves :
    (∑' n : ℤ, macdonaldSpherical 2 (3 / 2) n * (1 : ℂ) ^ n) = 42 / 5 ∧
      (∑' n : ℤ, macdonaldSpherical 2 (3 / 2) n * (-1 : ℂ) ^ n) = 3 / 70 := by
  refine ⟨?_, ?_⟩
  · rw [tsum_macdonaldSpherical_mul_zpow (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_one, waldspurgerLocalRatio, localQuadLInv_split, localAdjointLInv, localZeta2Inv,
      localBaseChangeLInv_split]
    norm_num
  · rw [tsum_macdonaldSpherical_mul_zpow (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num), waldspurgerLocalRatio, localQuadLInv_split, localAdjointLInv, localZeta2Inv,
      localBaseChangeLInv_split]
    norm_num

/-- Weyl-wall ($\alpha^2 = 1$) split `tsum` witness $\sum_{n \in \mathbb{Z}} \Phi_{2, 1}(n) = 27 /
5$. -/
theorem tsum_split_two_one_one : (∑' n : ℤ, macdonaldSpherical 2 1 n * (1 : ℂ) ^ n) = 27 / 5 := by
  rw [tsum_macdonaldSpherical_mul_zpow (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_one, waldspurgerLocalRatio, localQuadLInv_split, localAdjointLInv, localZeta2Inv,
    localBaseChangeLInv_split]
  norm_num

private lemma sqrt_two_sq_and_pow4 : (Real.sqrt 2 : ℂ) ^ 2 = 2 ∧ (Real.sqrt 2 : ℂ) ^ 4 = 4 := by
  have h2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  refine ⟨h2, ?_⟩
  rw [show (Real.sqrt 2 : ℂ) ^ 4 = ((Real.sqrt 2 : ℂ) ^ 2) ^ 2 by ring, h2]
  norm_num

private lemma ramified_bc_sqrt2_I {c : ℂ} (hc : c = 1 ∨ c = -1) :
    (1 - c * Complex.I * (Real.sqrt 2 : ℂ)⁻¹) *
      (1 - c * Complex.I⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) = 3 / 2 := by
  obtain ⟨hs_sq, _⟩ := sqrt_two_sq_and_pow4
  have hc2 : c ^ 2 = 1 := by
    rcases hc with rfl | rfl
    · norm_num
    · norm_num
  calc
    (1 - c * Complex.I * (Real.sqrt 2 : ℂ)⁻¹) * (1 - c * Complex.I⁻¹ * (Real.sqrt 2 : ℂ)⁻¹)
        = 1 - c ^ 2 * Complex.I ^ 2 * ((Real.sqrt 2 : ℂ) ^ 2)⁻¹ := by
          rw [Complex.inv_I, ← inv_pow]
          ring
    _ = 3 / 2 := by
          rw [hc2, Complex.I_sq, hs_sq]
          norm_num

/-- Prime tempered witness at $(q, s, \alpha) = (2, \sqrt{2}, i)$ in the ramified regime. -/
theorem waldspurgerLocalRatio_ramified_sqrt2_I {c : ℂ} (hc : c = 1 ∨ c = -1) :
    waldspurgerLocalRatio .ramified (Real.sqrt 2) Complex.I c = 1 := by
  obtain ⟨hs_sq, hs_pow4⟩ := sqrt_two_sq_and_pow4
  rw [waldspurgerLocalRatio, localQuadLInv_ramified, localAdjointLInv, localZeta2Inv,
    localBaseChangeLInv_ramified, ramified_bc_sqrt2_I hc, hs_sq, hs_pow4, Complex.I_sq]
  norm_num

/-- Prime tempered split witnesses at $(q, s, \alpha) = (2, \sqrt{2}, i)$: $1/3$ at $c = 1$ and $3$
at $c = i$. -/
theorem tsum_split_sqrt2_I :
    (∑' n : ℤ, macdonaldSpherical (Real.sqrt 2) Complex.I n * (1 : ℂ) ^ n) = 1 / 3 ∧
      (∑' n : ℤ, macdonaldSpherical (Real.sqrt 2) Complex.I n * Complex.I ^ n) = 3 := by
  obtain ⟨hs, hα0, hαs, hαsinv⟩ :=
    tempered_unitary_strip_of_gt_one (q := 2) (by norm_num) Complex.norm_I
  obtain ⟨hs_sq, hs_pow4⟩ := sqrt_two_sq_and_pow4
  refine ⟨?_, ?_⟩
  · rw [tsum_macdonaldSpherical_mul_zpow hs hα0 hαs hαsinv norm_one, waldspurgerLocalRatio,
      localQuadLInv_split, localAdjointLInv, localZeta2Inv, localBaseChangeLInv_split, inv_one]
    have hpair := ramified_bc_sqrt2_I (c := 1) (Or.inl rfl)
    have hbc : (1 - 1 * Complex.I * (Real.sqrt 2 : ℂ)⁻¹) *
        (1 - 1 * Complex.I * (Real.sqrt 2 : ℂ)⁻¹) *
        (1 - 1 * Complex.I⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) *
        (1 - 1 * Complex.I⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) = (3 / 2) * (3 / 2) := by
      linear_combination ((1 - 1 * Complex.I * (Real.sqrt 2 : ℂ)⁻¹) *
        (1 - 1 * Complex.I⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) + 3 / 2) * hpair
    rw [hbc, hs_sq, hs_pow4, Complex.I_sq]
    norm_num
  · rw [tsum_macdonaldSpherical_mul_zpow hs hα0 hαs hαsinv Complex.norm_I, waldspurgerLocalRatio,
      localQuadLInv_split, localAdjointLInv, localZeta2Inv, localBaseChangeLInv_split,
      Complex.inv_I]
    have hi : Complex.I * Complex.I = -1 := by rw [← sq, Complex.I_sq]
    have hbc : (1 - Complex.I * Complex.I * (Real.sqrt 2 : ℂ)⁻¹) *
        (1 - (-Complex.I) * Complex.I * (Real.sqrt 2 : ℂ)⁻¹) *
        (1 - Complex.I * (-Complex.I) * (Real.sqrt 2 : ℂ)⁻¹) *
        (1 - (-Complex.I) * (-Complex.I) * (Real.sqrt 2 : ℂ)⁻¹) = 1 / 4 := by
      rw [neg_mul, mul_neg, neg_mul_neg, hi, neg_neg]
      calc
        (1 - (-1) * (Real.sqrt 2 : ℂ)⁻¹) * (1 - 1 * (Real.sqrt 2 : ℂ)⁻¹) *
            (1 - 1 * (Real.sqrt 2 : ℂ)⁻¹) * (1 - (-1) * (Real.sqrt 2 : ℂ)⁻¹)
            = (1 - ((Real.sqrt 2 : ℂ) ^ 2)⁻¹) ^ 2 := by
              rw [← inv_pow]
              ring
        _ = 1 / 4 := by
              rw [hs_sq]
              norm_num
    rw [hbc, hs_sq, hs_pow4, Complex.I_sq]
    norm_num

/-! #### Boundary Sharpness: Non-Tempered Trivial Representation $\alpha = s$ -/
/-- At $\alpha = s$ (the non-tempered trivial representation), $\Phi_{s, s}(n) = 1$ for all $n \in
\mathbb{Z}$. -/
theorem macdonaldSpherical_self {s : ℂ} (hs : s ≠ 0) (hs2 : s ^ 2 + 1 ≠ 0) (n : ℤ) :
    macdonaldSpherical s s n = 1 := by
  rw [← macdonaldSpherical_natAbs]
  suffices hnat : ∀ m : ℕ, macdonaldSpherical s s (m : ℤ) = 1 from hnat n.natAbs
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    cases m with
    | zero => exact macdonaldSpherical_zero s s
    | succ k =>
      cases k with
      | zero =>
        simp only [zero_add, Nat.cast_one]
        rw [macdonaldSpherical_one hs hs2 s, div_self (self_add_inv_ne_zero hs hs2)]
      | succ r =>
        have hrec := macdonaldSpherical_hecke_succ hs hs2 hs r
        have hr0 : macdonaldSpherical s s (r : ℤ) = 1 := ih r (by omega)
        have hr1 : macdonaldSpherical s s ((r : ℤ) + 1) = 1 := by
          rw [show (r : ℤ) + 1 = ((r + 1 : ℕ) : ℤ) by omega]
          exact ih (r + 1) (by omega)
        rw [hr0, hr1, mul_one, show s * (s + s⁻¹) = s ^ 2 + 1 by
          rw [mul_add, mul_inv_cancel₀ hs, ← sq]] at hrec
        have hstep : s ^ 2 * macdonaldSpherical s s ((r : ℤ) + 2) = s ^ 2 * 1 := by
          linear_combination -hrec
        rw [show ((r + 1 + 1 : ℕ) : ℤ) = (r : ℤ) + 2 by omega]
        exact mul_left_cancel₀ (pow_ne_zero 2 hs) hstep

/-- By Weyl symmetry, $\Phi_{s, s^{-1}}(n) = 1$ for all $n \in \mathbb{Z}$. -/
theorem macdonaldSpherical_inv_self {s : ℂ} (hs : s ≠ 0) (hs2 : s ^ 2 + 1 ≠ 0) (n : ℤ) :
    macdonaldSpherical s s⁻¹ n = 1 := by
  rw [macdonaldSpherical_inv, macdonaldSpherical_self hs hs2 n]

/-- **Unitary-Strip Sharpness Counterexample**: At $\alpha = s$ ($\|\alpha / s\| = 1$), the split
series $n \mapsto \Phi_{s, s}(n) \cdot 1^n$ is **not summable**. -/
theorem not_summable_macdonaldSpherical_self {s : ℂ} (hs : s ≠ 0) (hs2 : s ^ 2 + 1 ≠ 0) :
    ¬ Summable (fun n : ℤ ↦ macdonaldSpherical s s n * (1 : ℂ) ^ n) := by
  intro hsum
  have hnat : Summable (fun m : ℕ ↦ macdonaldSpherical s s (m : ℤ) * (1 : ℂ) ^ (m : ℤ)) :=
    hsum.comp_injective Nat.cast_injective
  have hconst : Summable (fun _ : ℕ ↦ (1 : ℂ)) :=
    hnat.congr (fun _ ↦ by rw [macdonaldSpherical_self hs hs2, one_zpow, mul_one])
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hconst.tendsto_atTop_zero)

/-- Weyl-dual boundary sharpness: at $\alpha = s^{-1}$, $n \mapsto \Phi_{s, s^{-1}}(n) \cdot 1^n$ is
not summable. -/
theorem not_summable_macdonaldSpherical_inv_self {s : ℂ} (hs : s ≠ 0) (hs2 : s ^ 2 + 1 ≠ 0) :
    ¬ Summable (fun n : ℤ ↦ macdonaldSpherical s s⁻¹ n * (1 : ℂ) ^ n) := by
  intro hsum
  exact not_summable_macdonaldSpherical_self hs hs2
    (hsum.congr (fun n ↦ by rw [macdonaldSpherical_inv]))

/-- Companion Euler-pole witness at the boundary $\alpha = s$, $c = 1$: `localBaseChangeLInv .split
s s 1 = 0`. -/
theorem localBaseChangeLInv_split_self_eq_zero {s : ℂ} (hs : s ≠ 0) :
    localBaseChangeLInv .split s s 1 = 0 := by
  rw [localBaseChangeLInv_split, one_mul, mul_inv_cancel₀ hs, sub_self, zero_mul, zero_mul,
    zero_mul]

end Automorphic.UnramifiedToric
