/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import PaperLib.Combinatorics.BooleanFunction.PolynomialGowersNorm
public import PaperLib.Computability.Circuit.BooleanDegreeClosure

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential Correlation Decay of Modular Phases Against Low-Degree Polynomials

This module proves exponential correlation decay between modular linear phases
$\omega^{\sum_i a_i x_i}$ (for a primitive $q$-th root of unity $\omega \in \mathbb{C}$, where
$q \ge 2$ is not a power of a prime $p$) and additive characters $\psi(P(x))$ of low-degree
polynomials $P \in (\mathbb{Z}/p\mathbb{Z})[X_1, \dots, X_n]$, both over $\mathbb{F}_p^\iota$ and
over the Boolean cube $\{0, 1\}^n$. All results are proved entirely under standard Lean axioms.

## Main definitions

* `PaperLib.BooleanFunction.zmodIterDiff`: $k$-fold iterated forward difference operator on
  functions $\mathbb{Z}/p\mathbb{Z} \to \mathbb{Z}/r\mathbb{Z}$.
* `PaperLib.BooleanFunction.modGowersBase`: explicit degree base $C_p = (2p / (p - 1))^{p - 1}$.
* `PaperLib.BooleanFunction.modGowersConst`: explicit exponential decay constant $c_{p, q}$.
* `PaperLib.BooleanFunction.chainVec`: injective prefix-chain embedding
  $\mathbb{Z}/p\mathbb{Z} \to \{0, 1\}^{p - 1}$ with Hamming weight
  $w(v^{(p)}(t)) = t.\mathrm{val}$.

## Main results

* `PaperLib.BooleanFunction.zmodIterDiff_zero`, `PaperLib.BooleanFunction.zmodIterDiff_succ`,
  `PaperLib.BooleanFunction.zmodIterDiff_ne_zero_of_not_const`,
  `PaperLib.BooleanFunction.exists_zmodIterDiff_linear_ne_zero`: non-vanishing of iterated
  differences of non-constant functions $\mathbb{Z}/p\mathbb{Z} \to \mathbb{Z}/r\mathbb{Z}$ for
  distinct primes $p \ne r$.
* `PaperLib.BooleanFunction.gowersBoxDiag_re_zmod_phase_le`,
  `PaperLib.BooleanFunction.gowersNorm_zmod_phase_le`: single-coordinate Gowers $U^k(\mathbb{F}_p)$
  contraction for modular phases $t \mapsto \omega^{a \cdot t.\mathrm{val}}$.
* `PaperLib.BooleanFunction.norm_expect_zmod_phase_mul_addChar_eval_le`: exponential correlation
  decay on $\mathbb{F}_p^\iota$.
* `PaperLib.BooleanFunction.norm_expect_bool_weighted_modPhase_mul_addChar_zmod2_pow_le`,
  `PaperLib.BooleanFunction.norm_expect_bool_weighted_modPhase_mul_addChar_zmod2_le`,
  `PaperLib.BooleanFunction.norm_expect_bool_modPhase_mul_addChar_zmod2_le`: sharp
  Viola–Wigderson correlation decay over $\mathbb{F}_2$ on $\{0, 1\}^\iota$.
* `PaperLib.BooleanFunction.modGowersBase_pos`, `PaperLib.BooleanFunction.one_le_modGowersBase`,
  `PaperLib.BooleanFunction.modGowersBase_two`, `PaperLib.BooleanFunction.modGowersConst_pos`,
  `PaperLib.BooleanFunction.modGowersConst_anti_right`,
  `PaperLib.BooleanFunction.modGowersConst_le_one_sub_cos_pi_div`,
  `PaperLib.BooleanFunction.weight_chainVec`, `PaperLib.BooleanFunction.chainVec_injective`:
  properties of the explicit constants and chain embedding.
* `PaperLib.BooleanFunction.norm_expect_bool_modPhase_mul_addChar_eval_le`,
  `PaperLib.BooleanFunction.norm_expect_bool_cexp_mul_addChar_eval_le`,
  `PaperLib.BooleanFunction.norm_expect_bool_weighted_modPhase_mul_addChar_eval_le`: general-prime
  Bourgain–Green–Viola–Wigderson exponential correlation decay on $\{0, 1\}^n$.

## References

* W. T. Gowers, *A new proof of Szemerédi's theorem*, Geometric and Functional Analysis 11 (2001),
  no. 3, 465–588. DOI: 10.1007/s00039-001-0332-9.
* J. Bourgain, *Estimation of certain exponential sums arising in complexity theory*, Comptes
  Rendus Mathématique. Académie des Sciences. Paris 340 (2005), no. 9, 627–631.
* T. Tao and V. H. Vu, *Additive Combinatorics*, Cambridge Studies in Advanced Mathematics 105,
  Cambridge University Press, 2006. DOI: 10.1017/cbo9780511755149.
* E. Viola and A. Wigderson, *Norms, XOR lemmas, and lower bounds for polynomials and protocols*,
  Theory of Computing 4 (2008), Article 7, 137–168. DOI: 10.4086/toc.2008.v004a007.
* T. Tao, *Higher Order Fourier Analysis*, Graduate Studies in Mathematics 142, American
  Mathematical Society, 2012. DOI: 10.1090/gsm/142.
* R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014.
  DOI: 10.1017/cbo9781139814782.

## Tags

modular phase, Gowers norm, correlation decay, low-degree polynomial, Boolean cube, Viola-Wigderson,
Bourgain
-/

public section

open Finset
open scoped BigOperators

namespace PaperLib.BooleanFunction

/-! ### Private Elementary Helpers -/

private lemma norm_expect_le {κ : Type*} (s : Finset κ) (F : κ → ℂ) :
    ‖𝔼 i ∈ s, F i‖ ≤ 𝔼 i ∈ s, ‖F i‖ := by
  rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_sum_le s F) (Nat.cast_nonneg _)

private lemma expect_le_const {κ : Type*} {s : Finset κ} (hs : s.Nonempty) {f : κ → ℝ} {c : ℝ}
    (hf : ∀ i ∈ s, f i ≤ c) : 𝔼 i ∈ s, f i ≤ c := by
  simpa [Finset.expect_const hs] using Finset.expect_le_expect hf

private lemma expect_prod_type {α β M : Type*} [Fintype α] [Fintype β] [AddCommMonoid M]
    [Module ℚ≥0 M] (f : α × β → M) : (𝔼 p : α × β, f p) = 𝔼 a : α, 𝔼 b : β, f (a, b) := by
  rw [← Finset.univ_product_univ, Finset.expect_product]

private lemma conj_zpow_of_norm_eq_one {ω : ℂ} (hnorm : ‖ω‖ = 1) (m : ℤ) :
    starRingEnd ℂ (ω ^ m) = ω ^ (-m) := by
  have hmul : ω * starRingEnd ℂ ω = 1 := by rw [Complex.mul_conj', hnorm]; norm_num
  rw [map_zpow₀, eq_inv_of_mul_eq_one_right hmul, inv_zpow', zpow_neg]

private lemma expect_le_one_sub_div_card {κ : Type*} [Fintype κ] {f : κ → ℝ}
    {c : ℝ} (h1 : ∀ x, f x ≤ 1) (x₀ : κ) (hx₀ : f x₀ ≤ c) :
    𝔼 x : κ, f x ≤ 1 - (1 - c) / (Fintype.card κ : ℝ) := by
  classical
  have hcard_pos : 0 < Fintype.card κ := Fintype.card_pos_iff.mpr ⟨x₀⟩
  have hpos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr hcard_pos
  have hsum : ∑ x : κ, f x ≤ (Fintype.card κ : ℝ) - (1 - c) := by
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ x₀)]
    have he : ∑ x ∈ Finset.univ.erase x₀, f x ≤ ((Finset.univ.erase x₀).card : ℝ) :=
      (Finset.sum_le_sum fun x _ ↦ h1 x).trans (by simp)
    rw [Finset.card_erase_of_mem (Finset.mem_univ x₀), Finset.card_univ,
      Nat.cast_sub hcard_pos, Nat.cast_one] at he
    linarith
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, div_le_iff₀ hpos]
  have hne : (Fintype.card κ : ℝ) ≠ 0 := hpos.ne'
  have : (1 - (1 - c) / (Fintype.card κ : ℝ)) * (Fintype.card κ : ℝ) =
      (Fintype.card κ : ℝ) - (1 - c) := by field_simp
  linarith

private lemma fin_mul_add_inj {m b : ℕ} {k₁ k₂ : Fin m} {j₁ j₂ : Fin b}
    (h : k₁.val * b + j₁.val = k₂.val * b + j₂.val) : k₁ = k₂ ∧ j₁ = j₂ := by
  have hb : 0 < b := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 j₁
  have hv : b * k₁.val + j₁.val = b * k₂.val + j₂.val := by linarith
  have hk : k₁.val = k₂.val := by
    have hdiv := congrArg (· / b) hv
    rwa [Nat.mul_add_div hb, Nat.mul_add_div hb, Nat.div_eq_of_lt j₁.isLt,
      Nat.div_eq_of_lt j₂.isLt, add_zero, add_zero] at hdiv
  exact ⟨Fin.ext hk, Fin.ext (by rw [hk] at hv; omega)⟩

private lemma prod_filter_le_exp_mul_card {ι : Type*} [Fintype ι] (p : ι → Prop)
    [DecidablePred p] {f : ι → ℝ} {c : ℝ} (hf0 : ∀ i, 0 ≤ f i) (hf1 : ∀ i, f i ≤ 1)
    (hfg : ∀ i, p i → f i ≤ Real.exp (-c)) :
    ∏ i : ι, f i ≤ Real.exp (-c * (#(Finset.univ.filter p) : ℝ)) := by
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ p]
  have hSc : ∏ i ∈ Finset.univ.filter (fun i ↦ ¬ p i), f i ≤ 1 :=
    Finset.prod_le_one₀ (fun i _ ↦ hf0 i) (fun i _ ↦ hf1 i)
  calc (∏ i ∈ Finset.univ.filter p, f i) * (∏ i ∈ Finset.univ.filter (fun i ↦ ¬ p i), f i)
      ≤ (∏ i ∈ Finset.univ.filter p, f i) * 1 :=
        mul_le_mul_of_nonneg_left hSc (Finset.prod_nonneg fun i _ ↦ hf0 i)
    _ ≤ ∏ _i ∈ Finset.univ.filter p, Real.exp (-c) := by
        rw [mul_one]
        exact Finset.prod_le_prod₀ (fun i _ ↦ hf0 i) (fun i hi ↦ hfg i (Finset.mem_filter.mp hi).2)
    _ = Real.exp (-c * (#(Finset.univ.filter p) : ℝ)) := by
        rw [Finset.prod_const, ← Real.exp_nat_mul, mul_comm]

/-! ### Iterated Discrete Differences from `ZMod p` to `ZMod r` -/

section ZModIterDiff

/-- The $k$-fold iterated forward difference operator $\Delta_h^{(k)}$ on functions
$\mathbb{Z}/p\mathbb{Z} \to \mathbb{Z}/r\mathbb{Z}$ along step tuple $h : \mathrm{Fin}\,k \to
\mathbb{Z}/p\mathbb{Z}$. -/
def zmodIterDiff {p r : ℕ} : ∀ {k : ℕ}, (Fin k → ZMod p) → (ZMod p → ZMod r) → ZMod p → ZMod r
  | 0, _, u => u
  | k + 1, h, u =>
      fun x ↦ zmodIterDiff (Fin.init h) u (x + h (Fin.last k)) -
        zmodIterDiff (Fin.init h) u x

/-- The $0$-fold iterated forward difference is the identity. -/
@[simp, grind =]
lemma zmodIterDiff_zero {p r : ℕ} (h : Fin 0 → ZMod p) (u : ZMod p → ZMod r) :
    zmodIterDiff h u = u := by rfl

/-- Recursive step for the $(k + 1)$-fold iterated forward difference. -/
@[simp, grind =]
lemma zmodIterDiff_succ {p r k : ℕ} (h : Fin (k + 1) → ZMod p) (u : ZMod p → ZMod r) :
    zmodIterDiff h u =
      fun x ↦ zmodIterDiff (Fin.init h) u (x + h (Fin.last k)) -
        zmodIterDiff (Fin.init h) u x := by rfl

private lemma sum_forwardDiff_zmod {p r : ℕ} [NeZero p] (a : ZMod p) (v : ZMod p → ZMod r) :
    ∑ x : ZMod p, (v (x + a) - v x) = 0 := by
  rw [Finset.sum_sub_distrib,
    Fintype.sum_equiv (Equiv.addRight a) (fun x ↦ v (x + a)) v (fun _ ↦ rfl), sub_self]

private lemma eq_const_of_forwardDiff_eq_zero {p r : ℕ} (hp : p.Prime) {a : ZMod p} (ha : a ≠ 0)
    {v : ZMod p → ZMod r} (hv : ∀ x, v (x + a) - v x = 0) : ∀ x : ZMod p, v x = v 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hmul : ∀ m : ℕ, v ((m : ZMod p) * a) = v 0 := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.cast_succ, add_mul, one_mul, sub_eq_zero.mp (hv _), ih]
  intro x
  rw [← show ((x * a⁻¹).val : ZMod p) * a = x by
    rw [ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ ha, mul_one], hmul]

private lemma eq_zero_of_forwardDiff_eq_zero_of_sum_eq_zero {p r : ℕ} [NeZero p] (hp : p.Prime)
    (hr : r.Prime) (hpr : p ≠ r) {a : ZMod p} (ha : a ≠ 0) {v : ZMod p → ZMod r}
    (hv : ∀ x, v (x + a) - v x = 0) (hsum : ∑ x : ZMod p, v x = 0) : v = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact r.Prime := ⟨hr⟩
  have hconst := eq_const_of_forwardDiff_eq_zero hp ha hv
  have hpv : (p : ZMod r) * v 0 = 0 := by
    rw [← show (∑ x : ZMod p, v x) = (p : ZMod r) * v 0 by simp [hconst, ZMod.card], hsum]
  have hp_ne : (p : ZMod r) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun hdvd ↦ hpr ((Nat.prime_dvd_prime_iff_eq hr hp).mp hdvd).symm
  funext x
  rw [hconst x, (mul_eq_zero.mp hpv).resolve_left hp_ne]; rfl

/-- For distinct primes $p \ne r$ and any nonzero step tuple $h : \mathrm{Fin}\,k \to
\mathbb{Z}/p\mathbb{Z}$ ($k \ge 1$), the iterated forward difference of any non-constant function
$u : \mathbb{Z}/p\mathbb{Z} \to \mathbb{Z}/r\mathbb{Z}$ is nonzero. -/
theorem zmodIterDiff_ne_zero_of_not_const {p r k : ℕ} (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r)
    (hk : 1 ≤ k) {h : Fin k → ZMod p} (hh : ∀ j, h j ≠ 0) {u : ZMod p → ZMod r}
    (hu : ∃ x, u x ≠ u 0) : zmodIterDiff h u ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction m with
  | zero =>
    intro hzero
    have hdiff : ∀ x : ZMod p, u (x + h (Fin.last 0)) - u x = 0 := fun x ↦ by
      simpa [zmodIterDiff_succ, zmodIterDiff_zero] using congrFun hzero x
    obtain ⟨x, hx⟩ := hu
    exact hx (eq_const_of_forwardDiff_eq_zero hp (hh (Fin.last 0)) hdiff x)
  | succ m ih =>
    intro hzero
    have hdiff : ∀ x : ZMod p,
        zmodIterDiff (Fin.init h) u (x + h (Fin.last (m + 1))) -
          zmodIterDiff (Fin.init h) u x = 0 := fun x ↦ by
      simpa [zmodIterDiff_succ] using congrFun hzero x
    have hsum : ∑ x : ZMod p, zmodIterDiff (Fin.init h) u x = 0 := by
      rw [zmodIterDiff_succ]
      exact sum_forwardDiff_zmod (Fin.init h (Fin.last m))
        (zmodIterDiff (Fin.init (Fin.init h)) u)
    exact ih (fun j ↦ hh j.castSucc)
      (eq_zero_of_forwardDiff_eq_zero_of_sum_eq_zero hp hr hpr (hh (Fin.last (m + 1))) hdiff hsum)

/-- For distinct primes $p \ne r$ and any $a \in \mathbb{N}$ with $r \nmid a$, the $k$-fold
iterated forward difference ($k \ge 1$) of $t \mapsto a \cdot t.\mathrm{val} \bmod r$ along any
nonzero step tuple $h : \mathrm{Fin}\,k \to \mathbb{Z}/p\mathbb{Z}$ does not vanish identically. -/
theorem exists_zmodIterDiff_linear_ne_zero {p r a k : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hpr : p ≠ r) (ha : ¬ r ∣ a) (hk : 1 ≤ k) {h : Fin k → ZMod p} (hh : ∀ j, h j ≠ 0) :
    ∃ x : ZMod p, zmodIterDiff h (fun t : ZMod p ↦ ((a * t.val : ℕ) : ZMod r)) x ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact r.Prime := ⟨hr⟩
  have hu : ∃ x : ZMod p, ((a * x.val : ℕ) : ZMod r) ≠ ((a * (0 : ZMod p).val : ℕ) : ZMod r) := by
    refine ⟨1, ?_⟩
    rw [ZMod.val_one p, mul_one, ZMod.val_zero, mul_zero, Nat.cast_zero, Ne,
      ZMod.natCast_eq_zero_iff]
    exact ha
  have hne := zmodIterDiff_ne_zero_of_not_const hp hr hpr hk hh hu
  by_contra hall
  push Not at hall
  exact hne (funext hall)

end ZModIterDiff

/-! ### Root-of-Unity Bounds and Single-Coordinate Gowers Contraction -/

section SingleCoordGowers

private lemma re_le_cos_two_pi_div_of_pow_eq_one {q : ℕ} {z : ℂ} (hq : 2 ≤ q) (hzq : z ^ q = 1)
    (hz1 : z ≠ 1) : z.re ≤ Real.cos (2 * Real.pi / q) := by
  have : NeZero q := ⟨by omega⟩
  obtain ⟨j, hj_lt, hj_eq⟩ := (Complex.isPrimitiveRoot_exp q (by omega)).eq_pow_of_pow_eq_one hzq
  have hj1 : 1 ≤ j := Nat.pos_of_ne_zero (fun h0 ↦ hz1 (by simpa [h0] using hj_eq.symm))
  have hre : z.re = Real.cos (2 * Real.pi * j / q) := by
    have harg : (j : ℂ) * (2 * Real.pi * Complex.I / q) =
        ((2 * Real.pi * j / q : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [← hj_eq, ← Complex.exp_nat_mul, harg, Complex.exp_ofReal_mul_I_re]
  rw [hre]
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hcos_le : ∀ m : ℕ, 1 ≤ m → 2 * m ≤ q →
      Real.cos (2 * Real.pi * m / q) ≤ Real.cos (2 * Real.pi / q) := fun m hm1 hm2 ↦
    Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
      ((div_le_iff₀ hq_pos).mpr (by
        have : (2 * m : ℝ) ≤ q := (by exact_mod_cast hm2)
        nlinarith [Real.pi_pos]))
      (div_le_div_of_nonneg_right
        (by have : (1 : ℝ) ≤ m := (by exact_mod_cast hm1); nlinarith [Real.pi_pos]) hq_pos.le)
  by_cases hhalf : 2 * j ≤ q
  · exact hcos_le j hj1 hhalf
  · have hsym : Real.cos (2 * Real.pi * j / q) =
        Real.cos (2 * Real.pi * ((q - j : ℕ) : ℝ) / q) := by
      rw [Nat.cast_sub hj_lt.le,
        show 2 * Real.pi * ((q : ℝ) - j) / q = 2 * Real.pi - 2 * Real.pi * j / q by field_simp,
        Real.cos_two_pi_sub]
    exact hsym ▸ hcos_le (q - j) (by omega) (by omega)

private lemma norm_one_add_div_two_le_cos_pi_div {q : ℕ} {z : ℂ} (hq : 2 ≤ q) (hzq : z ^ q = 1)
    (hz1 : z ≠ 1) : ‖(1 + z) / 2‖ ≤ Real.cos (Real.pi / q) := by
  have hnorm_z : ‖z‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg z) (by omega : q ≠ 0)).mp
    (by rw [← norm_pow, hzq, norm_one])
  have hsq : ‖(1 + z) / 2‖ ^ 2 = (1 + z.re) / 2 := by
    rw [norm_div, Complex.norm_ofNat, div_pow, Complex.sq_norm, Complex.normSq_apply]
    have hzsq : z.re * z.re + z.im * z.im = 1 := by
      have h := Complex.sq_norm z
      rw [hnorm_z, one_pow, Complex.normSq_apply] at h; exact h.symm
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add]; nlinarith
  have hcos_sq : Real.cos (Real.pi / q) ^ 2 = (1 + Real.cos (2 * Real.pi / q)) / 2 := by
    rw [show (2 * Real.pi / q : ℝ) = 2 * (Real.pi / q) by ring, Real.cos_two_mul]; ring
  have hcos_nn : 0 ≤ Real.cos (Real.pi / q) := by
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
    have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
    refine Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [div_nonneg Real.pi_pos.le hq_pos.le, Real.pi_pos],
        (div_le_div_iff₀ hq_pos (by norm_num : (0 : ℝ) < 2)).mpr (by nlinarith [Real.pi_pos])⟩
  refine (sq_le_sq₀ (norm_nonneg _) hcos_nn).mp ?_
  rw [hsq, hcos_sq]; linarith [re_le_cos_two_pi_div_of_pow_eq_one hq hzq hz1]

private def zmodIterDiffInt {p : ℕ} :
    ∀ {k : ℕ}, (Fin k → ZMod p) → (ZMod p → ℤ) → ZMod p → ℤ
  | 0, _, f => f
  | k + 1, h, f =>
      fun x ↦ zmodIterDiffInt (Fin.init h) f (x + h (Fin.last k)) -
        zmodIterDiffInt (Fin.init h) f x

private lemma zmodIterDiffInt_cast {p r : ℕ} :
    ∀ {k : ℕ} (h : Fin k → ZMod p) (f : ZMod p → ℤ) (x : ZMod p),
      ((zmodIterDiffInt h f x : ℤ) : ZMod r) = zmodIterDiff h (fun t ↦ (f t : ZMod r)) x
  | 0, _, _, _ => rfl
  | k + 1, h, f, x => by
    simp only [zmodIterDiffInt, zmodIterDiff_succ, Int.cast_sub]
    rw [zmodIterDiffInt_cast (Fin.init h) f (x + h (Fin.last k)),
      zmodIterDiffInt_cast (Fin.init h) f x]

private lemma iterMulDeriv_zpow_of_norm_eq_one {p : ℕ} {ω : ℂ} (hnorm : ‖ω‖ = 1) :
    ∀ {k : ℕ} (h : Fin k → ZMod p) (f : ZMod p → ℤ) (x : ZMod p),
      AddCommGroup.iterMulDeriv h (fun t : ZMod p ↦ ω ^ (f t)) x =
        ω ^ (zmodIterDiffInt h f x)
  | 0, _, _, _ => rfl
  | k + 1, h, f, x => by
    have hω0 : ω ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnorm; norm_num at hnorm
    simp only [AddCommGroup.iterMulDeriv_succ, AddCommGroup.mulDeriv_apply, zmodIterDiffInt]
    rw [iterMulDeriv_zpow_of_norm_eq_one hnorm (Fin.init h) f (x + h (Fin.last k)),
      iterMulDeriv_zpow_of_norm_eq_one hnorm (Fin.init h) f x,
      conj_zpow_of_norm_eq_one hnorm, ← zpow_add₀ hω0, sub_eq_add_neg]

/-- **Single-coordinate Gowers box contraction**: for a prime $p$, $q \ge 2$, a primitive $q$-th
root of unity $\omega$, a prime $r \mid q$ with $r \ne p$, $a \in \mathbb{N}$ with $r \nmid a$,
and $k \ge 1$, the real part of the diagonal $U^k(\mathbb{Z}/p\mathbb{Z})$ box evaluation of
$t \mapsto \omega^{a \cdot t.\mathrm{val}}$ contracts away from $1$. -/
theorem gowersBoxDiag_re_zmod_phase_le {p q r a k : ℕ} [Fact p.Prime] {ω : ℂ} (hq : 2 ≤ q)
    (hω : IsPrimitiveRoot ω q) (hr : r.Prime) (hrq : r ∣ q) (hrp : r ≠ p) (ha : ¬ r ∣ a)
    (hk : 1 ≤ k) :
    (AddCommGroup.gowersBoxDiag k (fun t : ZMod p ↦ ω ^ (a * t.val))).re ≤
      1 - ((1 - Real.cos (2 * Real.pi / q)) / p) * ((p - 1 : ℝ) / p) ^ k := by
  have hp : p.Prime := Fact.out
  have hnorm_ω : ‖ω‖ = 1 := hω.norm'_eq_one (by omega)
  let f : ZMod p → ℤ := fun t ↦ (a * t.val : ℕ)
  let g : ZMod p → ℂ := fun t ↦ ω ^ (a * t.val)
  have hg_eq : g = fun t : ZMod p ↦ ω ^ (f t) := funext fun t ↦ (zpow_natCast ω _).symm
  have hre_eq : (AddCommGroup.gowersBoxDiag k g).re =
      𝔼 h : Fin k → ZMod p, 𝔼 x : ZMod p, (AddCommGroup.iterMulDeriv h g x).re := by
    have h1 := AddCommGroup.expect_iterMulDeriv_eq_parityConj_gowersBoxDiag (d := k) g
    have hpc : (AddCommGroup.parityConj k (AddCommGroup.gowersBoxDiag k g)).re =
        (AddCommGroup.gowersBoxDiag k g).re := by
      rw [AddCommGroup.parityConj_def]; split_ifs <;> simp
    rw [← hpc, ← h1, Finset.expect_comm]; simp only [Complex.re_expect]
  change (AddCommGroup.gowersBoxDiag k g).re ≤ _
  rw [hre_eq]
  have hterm_le_one : ∀ (h : Fin k → ZMod p) (x : ZMod p),
      (AddCommGroup.iterMulDeriv h g x).re ≤ 1 := fun h x ↦ by
    rw [hg_eq, iterMulDeriv_zpow_of_norm_eq_one hnorm_ω]
    exact (Complex.re_le_norm _).trans (by simp [hnorm_ω])
  let Pgood : (Fin k → ZMod p) → Prop := fun h ↦ ∀ j, h j ≠ 0
  have hinner_good : ∀ h : Fin k → ZMod p, Pgood h →
      𝔼 x : ZMod p, (AddCommGroup.iterMulDeriv h g x).re ≤
        1 - (1 - Real.cos (2 * Real.pi / q)) / p := fun h hh ↦ by
    obtain ⟨x₀, hx₀⟩ := exists_zmodIterDiff_linear_ne_zero hp hr hrp.symm ha hk hh
    have hval_ne : AddCommGroup.iterMulDeriv h g x₀ ≠ 1 := by
      rw [hg_eq, iterMulDeriv_zpow_of_norm_eq_one hnorm_ω]
      intro h1
      have hcast : ((zmodIterDiffInt h f x₀ : ℤ) : ZMod r) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
          ((Int.ofNat_dvd.mpr hrq).trans ((hω.zpow_eq_one_iff_dvd _).mp h1))
      rw [zmodIterDiffInt_cast] at hcast; exact hx₀ (by simpa [f] using hcast)
    have hval_pow : (AddCommGroup.iterMulDeriv h g x₀) ^ q = 1 := by
      rw [hg_eq, iterMulDeriv_zpow_of_norm_eq_one hnorm_ω, ← zpow_natCast, ← zpow_mul, mul_comm,
        zpow_mul, zpow_natCast, hω.pow_eq_one, one_zpow]
    simpa [ZMod.card] using expect_le_one_sub_div_card (hterm_le_one h) x₀
      (re_le_cos_two_pi_div_of_pow_eq_one hq hval_pow hval_ne)
  have hcard_H : #(Finset.univ.filter Pgood) = (p - 1) ^ k := by
    have hEq : Finset.univ.filter Pgood =
        Fintype.piFinset (fun _ : Fin k ↦ (Finset.univ : Finset (ZMod p)).erase 0) := by
      ext h; simp [Pgood, Fintype.mem_piFinset]
    rw [hEq, Fintype.card_piFinset]; simp [Finset.card_erase_of_mem, ZMod.card]
  have hsum_outer : ∑ h : Fin k → ZMod p, 𝔼 x : ZMod p, (AddCommGroup.iterMulDeriv h g x).re ≤
      (p : ℝ) ^ k - (p - 1 : ℝ) ^ k * ((1 - Real.cos (2 * Real.pi / q)) / p) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ Pgood]
    have h1 : ∑ h ∈ Finset.univ.filter Pgood, 𝔼 x : ZMod p, (AddCommGroup.iterMulDeriv h g x).re ≤
        (#(Finset.univ.filter Pgood) : ℝ) * (1 - (1 - Real.cos (2 * Real.pi / q)) / p) :=
      (Finset.sum_le_sum fun h hh ↦ hinner_good h (Finset.mem_filter.mp hh).2).trans
        (by rw [Finset.sum_const, nsmul_eq_mul])
    have h2 : ∑ h ∈ Finset.univ.filter (fun h ↦ ¬ Pgood h),
        𝔼 x : ZMod p, (AddCommGroup.iterMulDeriv h g x).re ≤
        (#(Finset.univ.filter (fun h ↦ ¬ Pgood h)) : ℝ) :=
      (Finset.sum_le_sum fun h _ ↦
        expect_le_const Finset.univ_nonempty fun x _ ↦ hterm_le_one h x).trans (by simp)
    have hcard_sum :
        (#(Finset.univ.filter Pgood) : ℝ) + (#(Finset.univ.filter (fun h ↦ ¬ Pgood h)) : ℝ) =
        (p : ℝ) ^ k := by
      have hnat := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin k → ZMod p))) Pgood
      have htot : (Finset.univ : Finset (Fin k → ZMod p)).card = p ^ k := by simp [ZMod.card]
      rw [htot] at hnat; exact_mod_cast hnat
    have hH_cast : (#(Finset.univ.filter Pgood) : ℝ) = (p - 1 : ℝ) ^ k := by
      rw [hcard_H, Nat.cast_pow, Nat.cast_sub hp.one_le, Nat.cast_one]
    have := add_le_add h1 h2; rw [hH_cast] at h1 hcard_sum; linarith
  rw [Finset.expect_eq_sum_div_card,
    show ((Finset.univ : Finset (Fin k → ZMod p)).card : ℝ) = (p : ℝ) ^ k by simp [ZMod.card],
    div_le_iff₀ (pow_pos (Nat.cast_pos.mpr hp.pos) k)]
  have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hrhs : (1 - (1 - Real.cos (2 * Real.pi / q)) / p * ((p - 1 : ℝ) / p) ^ k) * (p : ℝ) ^ k =
      (p : ℝ) ^ k - (p - 1 : ℝ) ^ k * ((1 - Real.cos (2 * Real.pi / q)) / p) := by
    rw [div_pow]; field_simp
  linarith

/-- **Single-coordinate Gowers $U^k(\mathbb{Z}/p\mathbb{Z})$ contraction**: under the hypotheses
of `PaperLib.BooleanFunction.gowersBoxDiag_re_zmod_phase_le`, the $U^k(\mathbb{Z}/p\mathbb{Z})$
norm of $t \mapsto \omega^{a \cdot t.\mathrm{val}}$ decays exponentially in $k$. -/
theorem gowersNorm_zmod_phase_le {p q r a k : ℕ} [Fact p.Prime] {ω : ℂ} (hq : 2 ≤ q)
    (hω : IsPrimitiveRoot ω q) (hr : r.Prime) (hrq : r ∣ q) (hrp : r ≠ p) (ha : ¬ r ∣ a)
    (hk : 1 ≤ k) :
    AddCommGroup.gowersNorm k (fun t : ZMod p ↦ ω ^ (a * t.val)) ≤
      Real.exp (-((1 - Real.cos (2 * Real.pi / q)) / p) * ((p - 1 : ℝ) / (2 * p)) ^ k) := by
  let u : ℝ := ((1 - Real.cos (2 * Real.pi / q)) / p) * ((p - 1 : ℝ) / p) ^ k
  have hbox : (AddCommGroup.gowersBoxDiag k (fun t : ZMod p ↦ ω ^ (a * t.val))).re ≤
      Real.exp (-u) :=
    (gowersBoxDiag_re_zmod_phase_le (p := p) hq hω hr hrq hrp ha hk).trans
      (by linarith [Real.add_one_le_exp (-u)])
  rw [AddCommGroup.gowersNorm_def]
  refine (Real.rpow_le_rpow (AddCommGroup.gowersBoxDiag_re_nonneg hk _) hbox
    (by positivity : (0 : ℝ) ≤ 1 / (2 ^ k : ℝ))).trans_eq ?_
  rw [← Real.exp_mul]
  congr 1
  simp only [u, div_pow, mul_pow]
  have h2k : ((2 : ℝ) ^ k) ≠ 0 := by positivity
  field_simp

end SingleCoordGowers

/-! ### Exponential Correlation Decay on `F_p^ι` -/

section FpDecay

/-- **Exponential correlation decay on $\mathbb{F}_p^\iota$**: for a prime $p$, $q \ge 2$, a
primitive $q$-th root of unity $\omega$, an additive character $\psi : \mathbb{Z}/p\mathbb{Z} \to
\mathbb{C}^\times$, weights $a : \iota \to \mathbb{N}$, and $P \in (\mathbb{Z}/p\mathbb{Z})[X_i :
i \in \iota]$ with $\deg(P) \le d$, the correlation decays exponentially in the number of
coordinates $i \in \iota$ admitting a prime $r \mid q$ with $r \ne p$ and $r \nmid a_i$. -/
theorem norm_expect_zmod_phase_mul_addChar_eval_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p q d : ℕ} [Fact p.Prime] {ω : ℂ} (hq : 2 ≤ q) (hω : IsPrimitiveRoot ω q)
    (ψ : AddChar (ZMod p) ℂ) (a : ι → ℕ) {P : MvPolynomial ι (ZMod p)}
    (hP : P.totalDegree ≤ d) :
    ‖𝔼 x : ι → ZMod p,
        (∏ i, ω ^ (a i * (x i).val)) * ψ (MvPolynomial.eval x P)‖ ≤
      Real.exp (-((1 - Real.cos (2 * Real.pi / q)) / p) *
        ((p - 1 : ℝ) / (2 * p)) ^ (d + 1) *
        (#(Finset.univ.filter (fun i : ι ↦
          ∃ r ∈ q.primeFactors, r ≠ p ∧ ¬ r ∣ a i)) : ℝ)) := by
  let g : ι → ZMod p → ℂ := fun i t ↦ ω ^ (a i * t.val)
  let c : ℝ := ((1 - Real.cos (2 * Real.pi / q)) / p) * ((p - 1 : ℝ) / (2 * p)) ^ (d + 1)
  have hnorm_ω : ‖ω‖ = 1 := hω.norm'_eq_one (by omega)
  have h1 : ‖𝔼 x : ι → ZMod p, (∏ i, g i (x i)) * ψ (MvPolynomial.eval x P)‖ ≤
      ∏ i : ι, AddCommGroup.gowersNorm (d + 1) (g i) :=
    (norm_expect_mul_addChar_eval_le_gowersNorm _ ψ hP).trans_eq
      (gowersNorm_pi_prod (Nat.succ_pos d) g)
  refine h1.trans ?_
  have h2 := prod_filter_le_exp_mul_card
    (fun i : ι ↦ ∃ r ∈ q.primeFactors, r ≠ p ∧ ¬ r ∣ a i) (c := c)
    (fun i ↦ AddCommGroup.gowersNorm_nonneg (Nat.succ_pos d) (g i))
    (fun i ↦ AddCommGroup.gowersNorm_le_one_of_norm_le_one (Nat.succ_pos d)
      (fun t ↦ by simp [g, hnorm_ω]))
    (fun i ⟨r, hr_mem, hrp, ha⟩ ↦ by
      obtain ⟨hr, hrq, _⟩ := Nat.mem_primeFactors.mp hr_mem
      simpa only [c, neg_mul] using
        gowersNorm_zmod_phase_le (p := p) hq hω hr hrq hrp ha (Nat.succ_pos d))
  simpa only [c, neg_mul] using h2

end FpDecay

/-! ### Sharp Viola–Wigderson Correlation Decay over `ZMod 2` on `{0, 1}^ι` -/

section ZMod2Decay

private def boolEquivZMod2 : Bool ≃ ZMod 2 where
  toFun b := if b then 1 else 0
  invFun t := decide (t = 1)
  left_inv b := by cases b <;> decide
  right_inv t := by fin_cases t <;> rfl

private lemma boolEquivZMod2_val (b : Bool) : (boolEquivZMod2 b).val = b.toNat := by
  cases b <;> decide

private lemma mulDeriv_const_mul {G : Type*} [Add G] {c : ℂ} (hc : ‖c‖ = 1) (h : G)
    (f : G → ℂ) : AddCommGroup.mulDeriv h (fun x ↦ c * f x) = AddCommGroup.mulDeriv h f := by
  funext x
  simp only [AddCommGroup.mulDeriv_apply, map_mul]
  have hcc : c * starRingEnd ℂ c = 1 := by rw [Complex.mul_conj', hc]; norm_num
  calc c * f (x + h) * (starRingEnd ℂ c * starRingEnd ℂ (f x))
      = (c * starRingEnd ℂ c) * (f (x + h) * starRingEnd ℂ (f x)) := by ring
    _ = f (x + h) * starRingEnd ℂ (f x) := by rw [hcc, one_mul]

private lemma exists_unit_iterMulDeriv_zmod2_ones {ω : ℂ} (hnorm : ‖ω‖ = 1) :
    ∀ (d : ℕ) (m : ℤ), ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ u : ZMod 2,
      AddCommGroup.iterMulDeriv (fun _ : Fin d ↦ (1 : ZMod 2))
        (fun t : ZMod 2 ↦ ω ^ (m * (t.val : ℤ))) u = c * ω ^ (((-2 : ℤ) ^ d * m) * (u.val : ℤ))
  | 0, _ => ⟨1, norm_one, fun _ ↦ by simp⟩
  | d + 1, m => by
    obtain ⟨c, hc, ih⟩ := exists_unit_iterMulDeriv_zmod2_ones hnorm d m
    have hω0 : ω ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnorm; norm_num at hnorm
    let M : ℤ := (-2 : ℤ) ^ d * m
    refine ⟨ω ^ M, by simp [hnorm], fun u ↦ ?_⟩
    rw [AddCommGroup.iterMulDeriv_succ,
      show AddCommGroup.iterMulDeriv (Fin.init (fun _ : Fin (d + 1) ↦ (1 : ZMod 2)))
        (fun t : ZMod 2 ↦ ω ^ (m * (t.val : ℤ))) = fun t : ZMod 2 ↦ c * ω ^ (M * (t.val : ℤ)) from
          funext ih, mulDeriv_const_mul hc, AddCommGroup.mulDeriv_apply]
    have hu : u = 0 ∨ u = 1 := by fin_cases u <;> first | exact Or.inl rfl | exact Or.inr rfl
    have h1v : (1 : ZMod 2).val = 1 := by decide
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases hu with rfl | rfl
    · simp [h1v]
    · rw [h11, ZMod.val_zero, h1v]
      simp only [Nat.cast_zero, mul_zero, zpow_zero, one_mul, Nat.cast_one, mul_one,
        conj_zpow_of_norm_eq_one hnorm, ← zpow_add₀ hω0]
      congr 1; simp only [M, pow_succ']; ring

/-- **Viola–Wigderson $2^d$-th power correlation bound over $\mathbb{F}_2$**: for $q \ge 2$, a
primitive $q$-th root of unity $\omega$, an additive character $\psi : \mathbb{Z}/2\mathbb{Z} \to
\mathbb{C}^\times$, weights $a : \iota \to \mathbb{N}$, and $P \in (\mathbb{Z}/2\mathbb{Z})[X_i :
i \in \iota]$ with $\deg(P) \le d$, the $2^d$-th power of the correlation on $\{0, 1\}^\iota$
decays exponentially in $\#\{i \in \iota \mid q \nmid 2^d a_i\}$. -/
theorem norm_expect_bool_weighted_modPhase_mul_addChar_zmod2_pow_le {ι : Type*} [Fintype ι]
    [DecidableEq ι] {q d : ℕ} {ω : ℂ} (hq : 2 ≤ q) (hω : IsPrimitiveRoot ω q)
    (ψ : AddChar (ZMod 2) ℂ) (a : ι → ℕ) {P : MvPolynomial ι (ZMod 2)}
    (hP : P.totalDegree ≤ d) :
    ‖𝔼 x : ι → Bool,
        (∏ i, ω ^ (a i * (x i).toNat)) * ψ (PaperLib.BooleanCube.evalBitString P x)‖ ^ (2 ^ d) ≤
      Real.exp (-((1 - Real.cos (Real.pi / q)) / (2 : ℝ) ^ d) *
        (#(Finset.univ.filter (fun i : ι ↦ ¬ q ∣ 2 ^ d * a i)) : ℝ)) := by
  let g : ι → ZMod 2 → ℂ := fun i u ↦ ω ^ (a i * u.val)
  let e : (ι → Bool) ≃ (ι → ZMod 2) := Equiv.piCongrRight (fun _ ↦ boolEquivZMod2)
  have hexp_eq : (𝔼 x : ι → Bool,
        (∏ i, ω ^ (a i * (x i).toNat)) * ψ (PaperLib.BooleanCube.evalBitString P x)) =
      𝔼 y : ι → ZMod 2, (∏ i, g i (y i)) * ψ (MvPolynomial.eval y P) :=
    Fintype.expect_equiv e _ _ fun x ↦ by
      congr 1; exact Finset.prod_congr rfl fun i _ ↦ by simp [g, e, boolEquivZMod2_val]
  rw [hexp_eq]
  refine ((norm_expect_mul_addChar_eval_pow_le_degree_zero _ ψ hP).trans_eq
    (expect_norm_expect_iterMulDeriv_pi_prod d g)).trans ?_
  have hnorm_ω : ‖ω‖ = 1 := hω.norm'_eq_one (by omega)
  have hterm_le_one : ∀ (i : ι) (t : Fin d → ZMod 2),
      ‖𝔼 u : ZMod 2, AddCommGroup.iterMulDeriv t (g i) u‖ ≤ 1 := fun i t ↦
    (norm_expect_le Finset.univ _).trans (expect_le_const Finset.univ_nonempty fun u _ ↦ by
      rw [AddCommGroup.iterMulDeriv_eq_prod, norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _)
        (fun _ _ ↦ by rw [AddCommGroup.norm_parityConj]; simp [g, hnorm_ω]))
  let δ : ℝ := (1 - Real.cos (Real.pi / q)) / (2 : ℝ) ^ d
  have hfac_good : ∀ i : ι, ¬ q ∣ 2 ^ d * a i →
      𝔼 t : Fin d → ZMod 2, ‖𝔼 u : ZMod 2, AddCommGroup.iterMulDeriv t (g i) u‖ ≤
        Real.exp (-δ) := fun i hndvd ↦ by
    let t₁ : Fin d → ZMod 2 := fun _ ↦ 1
    have hg_zpow : g i = fun u : ZMod 2 ↦ ω ^ ((a i : ℤ) * (u.val : ℤ)) :=
      funext fun u ↦ by simp [g, ← zpow_natCast]
    obtain ⟨c, hc, hval⟩ := exists_unit_iterMulDeriv_zmod2_ones hnorm_ω d (a i : ℤ)
    let M : ℤ := (-2 : ℤ) ^ d * (a i : ℤ)
    have ht₁_eq : ‖𝔼 u : ZMod 2, AddCommGroup.iterMulDeriv t₁ (g i) u‖ = ‖(1 + ω ^ M) / 2‖ := by
      have hexp : (𝔼 u : ZMod 2, AddCommGroup.iterMulDeriv t₁ (g i) u) = c * ((1 + ω ^ M) / 2) := by
        rw [hg_zpow]; simp only [t₁, hval, ← Finset.mul_expect]; congr 1
        rw [Finset.expect_eq_sum_div_card, Finset.card_univ, ZMod.card, Nat.cast_ofNat,
          (by decide : (Finset.univ : Finset (ZMod 2)) = {0, 1}),
          Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
        simp [M, (by decide : (1 : ZMod 2).val = 1)]
      rw [hexp, norm_mul, hc, one_mul]
    have hM_ne : ω ^ M ≠ 1 := fun h1 ↦ by
      have hnat : q ∣ M.natAbs := Int.ofNat_dvd_left.mp ((hω.zpow_eq_one_iff_dvd M).mp h1)
      have hnatAbs : M.natAbs = 2 ^ d * a i := by simp [M, Int.natAbs_mul, Int.natAbs_pow]
      exact hndvd (hnatAbs ▸ hnat)
    have hM_pow : (ω ^ M) ^ q = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hω.pow_eq_one, one_zpow]
    have hexp_le : 𝔼 t : Fin d → ZMod 2, ‖𝔼 u : ZMod 2, AddCommGroup.iterMulDeriv t (g i) u‖ ≤
        1 - δ := by
      simpa [δ, ZMod.card] using expect_le_one_sub_div_card (hterm_le_one i) t₁
        (ht₁_eq ▸ norm_one_add_div_two_le_cos_pi_div hq hM_pow hM_ne)
    exact hexp_le.trans (by linarith [Real.add_one_le_exp (-δ)])
  exact prod_filter_le_exp_mul_card (fun i : ι ↦ ¬ q ∣ 2 ^ d * a i)
    (fun i ↦ Finset.expect_nonneg fun _ _ ↦ norm_nonneg _)
    (fun i ↦ expect_le_const Finset.univ_nonempty fun t _ ↦ hterm_le_one i t) hfac_good

/-- **Viola–Wigderson correlation bound over $\mathbb{F}_2$**: taking $2^d$-th roots of
`PaperLib.BooleanFunction.norm_expect_bool_weighted_modPhase_mul_addChar_zmod2_pow_le` gives decay
with denominator $4^d$. -/
theorem norm_expect_bool_weighted_modPhase_mul_addChar_zmod2_le {ι : Type*} [Fintype ι]
    [DecidableEq ι] {q d : ℕ} {ω : ℂ} (hq : 2 ≤ q) (hω : IsPrimitiveRoot ω q)
    (ψ : AddChar (ZMod 2) ℂ) (a : ι → ℕ) {P : MvPolynomial ι (ZMod 2)}
    (hP : P.totalDegree ≤ d) :
    ‖𝔼 x : ι → Bool,
        (∏ i, ω ^ (a i * (x i).toNat)) * ψ (PaperLib.BooleanCube.evalBitString P x)‖ ≤
      Real.exp (-((1 - Real.cos (Real.pi / q)) / (4 : ℝ) ^ d) *
        (#(Finset.univ.filter (fun i : ι ↦ ¬ q ∣ 2 ^ d * a i)) : ℝ)) := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.exp_nonneg _)
    (by positivity : 2 ^ d ≠ 0)).mp ?_
  refine (norm_expect_bool_weighted_modPhase_mul_addChar_zmod2_pow_le hq hω ψ a hP).trans_eq ?_
  rw [← Real.exp_nat_mul]; congr 1
  have h4 : (4 : ℝ) ^ d = (2 : ℝ) ^ d * (2 : ℝ) ^ d := by rw [← mul_pow]; norm_num
  rw [Nat.cast_pow, Nat.cast_ofNat, h4]
  have h2d : (2 : ℝ) ^ d ≠ 0 := by positivity
  field_simp

/-- **Unweighted Viola–Wigderson correlation bound over $\mathbb{F}_2$**: when $q \ge 2$ is not a
power of $2$, the modular phase $\omega^{w(x)}$ has exponentially small correlation against every
degree-$\le d$ polynomial phase over $\mathbb{Z}/2\mathbb{Z}$. -/
theorem norm_expect_bool_modPhase_mul_addChar_zmod2_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q d : ℕ} {ω : ℂ} (hq : 2 ≤ q) (hq_not_pow : ∀ k : ℕ, q ≠ 2 ^ k)
    (hω : IsPrimitiveRoot ω q) (ψ : AddChar (ZMod 2) ℂ) {P : MvPolynomial ι (ZMod 2)}
    (hP : P.totalDegree ≤ d) :
    ‖𝔼 x : ι → Bool,
        ω ^ Cslib.BitString.weight x * ψ (PaperLib.BooleanCube.evalBitString P x)‖ ≤
      Real.exp (-((1 - Real.cos (Real.pi / q)) / (4 : ℝ) ^ d) * (Fintype.card ι : ℝ)) := by
  have hspec := norm_expect_bool_weighted_modPhase_mul_addChar_zmod2_le hq hω ψ (fun _ : ι ↦ 1) hP
  have hphase : ∀ x : ι → Bool, ω ^ Cslib.BitString.weight x = ∏ i : ι, ω ^ (1 * (x i).toNat) :=
    fun x ↦ by simp only [one_mul, Finset.prod_pow_eq_pow_sum, Cslib.BitString.weight_eq_sum_toNat]
  have hnot_dvd : ¬ q ∣ 2 ^ d := fun hdvd ↦ by
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd; exact hq_not_pow k hk
  have hfilter : Finset.univ.filter (fun _ : ι ↦ ¬ q ∣ 2 ^ d * 1) = Finset.univ := by
    ext i; simp [hnot_dvd]
  simpa only [hphase, hfilter, Finset.card_univ] using hspec

end ZMod2Decay

/-! ### Explicit Constants, Chain Embedding, and General-Prime Correlation Decay -/

section GeneralPrimeDecay

/-- Explicit degree-dependence base $C_p = (2p / (p - 1))^{p - 1}$ in the general-prime
Bourgain–Green–Viola–Wigderson correlation bound. -/
@[expose] noncomputable def modGowersBase (p : ℕ) : ℝ :=
  ((2 * p : ℝ) / (p - 1 : ℝ)) ^ (p - 1)

/-- Definitional equation for `PaperLib.BooleanFunction.modGowersBase`. -/
theorem modGowersBase_def (p : ℕ) :
    modGowersBase p = ((2 * p : ℝ) / (p - 1 : ℝ)) ^ (p - 1) :=
  rfl

/-- Explicit exponential decay constant $c_{p, q}$ in the general-prime
Bourgain–Green–Viola–Wigderson correlation bound. -/
@[expose] noncomputable def modGowersConst (p q : ℕ) : ℝ :=
  min ((1 - Real.cos (2 * Real.pi / q)) / (8 * p * (2 : ℝ) ^ (p - 1)))
    ((1 - Real.cos (Real.pi / (p * q))) / p)

/-- Definitional equation for `PaperLib.BooleanFunction.modGowersConst`. -/
theorem modGowersConst_def (p q : ℕ) :
    modGowersConst p q =
      min ((1 - Real.cos (2 * Real.pi / q)) / (8 * p * (2 : ℝ) ^ (p - 1)))
        ((1 - Real.cos (Real.pi / (p * q))) / p) :=
  rfl

/-- Positivity of `PaperLib.BooleanFunction.modGowersBase` for $p \ge 2$. -/
theorem modGowersBase_pos {p : ℕ} (hp : 2 ≤ p) : 0 < modGowersBase p := by
  unfold modGowersBase
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  positivity

/-- Lower bound `1 ≤ modGowersBase p` for $p \ge 2$. -/
theorem one_le_modGowersBase {p : ℕ} (hp : 2 ≤ p) : 1 ≤ modGowersBase p := by
  unfold modGowersBase
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  exact one_le_pow₀ ((one_le_div (by linarith)).mpr (by linarith))

/-- At $p = 2$, `PaperLib.BooleanFunction.modGowersBase 2 = 4`. -/
@[simp]
theorem modGowersBase_two : modGowersBase 2 = 4 := by
  unfold modGowersBase; norm_num

/-- Positivity of `PaperLib.BooleanFunction.modGowersConst` for $p \ge 2$ and $q \ge 2$. -/
theorem modGowersConst_pos {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) : 0 < modGowersConst p q := by
  unfold modGowersConst
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hpq1 : (1 : ℝ) ≤ p * q := by nlinarith
  have hcos_lt : ∀ x : ℝ, 0 < x → x ≤ Real.pi → Real.cos x < 1 := fun x hx0 hxπ ↦ by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le) ⟨hx0.le, hxπ⟩ hx0
  exact lt_min (div_pos (sub_pos.mpr (hcos_lt _ (by positivity)
    ((div_le_iff₀ hq_pos).mpr (by nlinarith [Real.pi_pos])))) (by positivity))
    (div_pos (sub_pos.mpr (hcos_lt _ (by positivity)
      ((div_le_iff₀ (mul_pos hp_pos hq_pos)).mpr (by nlinarith [Real.pi_pos])))) hp_pos)

/-- Antitonicity of `PaperLib.BooleanFunction.modGowersConst p q` in the modulus $q \ge 2$. -/
theorem modGowersConst_anti_right {p q₁ q₂ : ℕ} (hp : 2 ≤ p) (hq₁ : 2 ≤ q₁) (hle : q₁ ≤ q₂) :
    modGowersConst p q₂ ≤ modGowersConst p q₁ := by
  unfold modGowersConst
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hq₁_pos : (0 : ℝ) < q₁ := Nat.cast_pos.mpr (by omega)
  have hq_le : (q₁ : ℝ) ≤ q₂ := by exact_mod_cast hle
  have hq₁2 : (2 : ℝ) ≤ q₁ := by exact_mod_cast hq₁
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hpq1 : (1 : ℝ) ≤ p * q₁ := by nlinarith
  have hcos1 : Real.cos (2 * Real.pi / q₁) ≤ Real.cos (2 * Real.pi / q₂) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
      ((div_le_iff₀ hq₁_pos).mpr (by nlinarith [Real.pi_pos]))
      (div_le_div_of_nonneg_left (by positivity) hq₁_pos hq_le)
  have hcos2 := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
    ((div_le_iff₀ (mul_pos hp_pos hq₁_pos)).mpr (by nlinarith [Real.pi_pos]))
    (div_le_div_of_nonneg_left Real.pi_pos.le (mul_pos hp_pos hq₁_pos)
      (mul_le_mul_of_nonneg_left hq_le hp_pos.le))
  exact min_le_min (div_le_div_of_nonneg_right (by linarith) (by positivity))
    (div_le_div_of_nonneg_right (by linarith) hp_pos.le)

/-- Upper bound `modGowersConst p q ≤ 1 - Real.cos (Real.pi / q)` for $p \ge 2$ and $q \ge 2$. -/
theorem modGowersConst_le_one_sub_cos_pi_div {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    modGowersConst p q ≤ 1 - Real.cos (Real.pi / q) := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
    ((div_le_iff₀ hq_pos).mpr (by nlinarith [Real.pi_pos]))
    (div_le_div_of_nonneg_left Real.pi_pos.le hq_pos (le_mul_of_one_le_left hq_pos.le hp1))
  calc modGowersConst p q ≤ (1 - Real.cos (Real.pi / (p * q))) / p := min_le_right _ _
    _ ≤ 1 - Real.cos (Real.pi / (p * q)) :=
        div_le_self (by linarith [Real.cos_le_one (Real.pi / (p * q))]) hp1
    _ ≤ 1 - Real.cos (Real.pi / q) := by linarith

/-- The prefix-chain embedding $v^{(p)} : \mathbb{Z}/p\mathbb{Z} \to \{0, 1\}^{p - 1}$, sending
$t$ to the indicator of $\{j \in \mathrm{Fin}(p - 1) \mid j < t.\mathrm{val}\}$. -/
@[expose] def chainVec (p : ℕ) (t : ZMod p) : Fin (p - 1) → Bool :=
  fun j ↦ decide (j.val < t.val)

/-- Coordinate characterization of `PaperLib.BooleanFunction.chainVec`. -/
@[simp, grind =]
theorem chainVec_apply (p : ℕ) (t : ZMod p) (j : Fin (p - 1)) :
    chainVec p t j = decide (j.val < t.val) :=
  rfl

/-- The Hamming weight of `PaperLib.BooleanFunction.chainVec p t` equals `t.val` for $p \ge 2$. -/
theorem weight_chainVec {p : ℕ} (hp : 2 ≤ p) (t : ZMod p) :
    Cslib.BitString.weight (chainVec p t) = t.val := by
  have : NeZero p := ⟨by omega⟩
  have ht_le : t.val ≤ p - 1 := Nat.le_sub_one_of_lt (ZMod.val_lt t)
  rw [Cslib.BitString.weight]
  have hbij : #{j : Fin (p - 1) | chainVec p t j = true} = #(Finset.range t.val) := by
    refine Finset.card_bij (fun j _ ↦ j.val) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, chainVec, decide_eq_true_eq] at hj
      exact Finset.mem_range.mpr hj
    · intro m hm
      have hm_lt : m < t.val := Finset.mem_range.mp hm
      exact ⟨⟨m, lt_of_lt_of_le hm_lt ht_le⟩, by simp [chainVec, hm_lt], rfl⟩
  rw [hbij, Finset.card_range]

/-- The prefix-chain map `PaperLib.BooleanFunction.chainVec p` is injective for $p \ge 2$. -/
theorem chainVec_injective {p : ℕ} (hp : 2 ≤ p) : Function.Injective (chainVec p) := by
  have : NeZero p := ⟨by omega⟩
  intro t₁ t₂ h
  exact ZMod.val_injective p (by rw [← weight_chainVec hp t₁, ← weight_chainVec hp t₂, h])

private lemma nat_le_two_pow_sub_one {p : ℕ} (hp : 2 ≤ p) : p ≤ 2 ^ (p - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hp
  induction m with
  | zero => norm_num
  | succ m ih =>
    have h1 : m + 2 ≤ 2 ^ (m + 1) := ih (by omega)
    calc m + 1 + 2 ≤ 2 * (m + 2) := by omega
      _ ≤ 2 * 2 ^ (m + 1) := Nat.mul_le_mul_left 2 h1
      _ = 2 ^ (m + 2) := by ring

private lemma totalDegree_sum_le {α σ R : Type*} [CommRing R] (s : Finset α)
    (f : α → MvPolynomial σ R) {d : ℕ} (hf : ∀ a ∈ s, (f a).totalDegree ≤ d) :
    (∑ a ∈ s, f a).totalDegree ≤ d := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (hf a (Finset.mem_insert_self a s))
        (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)))

private lemma totalDegree_prod_le {α σ R : Type*} [CommRing R] (s : Finset α)
    (f : α → MvPolynomial σ R) :
    (∏ a ∈ s, f a).totalDegree ≤ ∑ a ∈ s, (f a).totalDegree := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

private lemma totalDegree_bind₁_le {σ τ R : Type*} [CommRing R] {k : ℕ}
    (f : σ → MvPolynomial τ R) (hf : ∀ i, (f i).totalDegree ≤ k) (P : MvPolynomial σ R) :
    (MvPolynomial.bind₁ f P).totalDegree ≤ k * P.totalDegree := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine totalDegree_sum_le P.support _ fun s hs ↦ ?_
  rw [MvPolynomial.bind₁_monomial]
  calc (MvPolynomial.C (P.coeff s) * ∏ i ∈ s.support, f i ^ s i).totalDegree
      ≤ (MvPolynomial.C (P.coeff s)).totalDegree +
          (∏ i ∈ s.support, f i ^ s i).totalDegree := MvPolynomial.totalDegree_mul _ _
    _ = (∏ i ∈ s.support, f i ^ s i).totalDegree := by simp
    _ ≤ ∑ i ∈ s.support, (f i ^ s i).totalDegree := totalDegree_prod_le _ _
    _ ≤ ∑ i ∈ s.support, s i * (f i).totalDegree :=
        Finset.sum_le_sum fun i _ ↦ MvPolynomial.totalDegree_pow _ _
    _ ≤ ∑ i ∈ s.support, s i * k :=
        Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left (s i) (hf i)
    _ = k * ∑ i ∈ s.support, s i := by rw [← Finset.sum_mul, mul_comm]
    _ ≤ k * P.totalDegree :=
        Nat.mul_le_mul_left k (Finset.le_sup (f := fun s : σ →₀ ℕ ↦ s.sum fun _ e ↦ e) hs)

private noncomputable def chainCoordPoly {S : Type*} (p : ℕ) [Fact p.Prime] (k : S)
    (j : Fin (p - 1)) : MvPolynomial S (ZMod p) :=
  ∑ c : ZMod p,
    MvPolynomial.C (Cslib.BitString.bitVal (ZMod p) (chainVec p c j)) *
      (1 - (MvPolynomial.X k - MvPolynomial.C c) ^ (p - 1))

private lemma totalDegree_chainCoordPoly_le {S : Type*} {p : ℕ} [Fact p.Prime]
    (k : S) (j : Fin (p - 1)) : (chainCoordPoly p k j).totalDegree ≤ p - 1 := by
  refine totalDegree_sum_le Finset.univ _ fun c _ ↦ ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) ?_)
  have hlin : (MvPolynomial.X k - MvPolynomial.C c : MvPolynomial S (ZMod p)).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_sub _ _).trans (max_le (by rw [MvPolynomial.totalDegree_X]) (by simp))
  exact (MvPolynomial.totalDegree_pow _ _).trans
    ((Nat.mul_le_mul_left (p - 1) hlin).trans (by simp))

private lemma eval_chainCoordPoly {S : Type*} {p : ℕ} [Fact p.Prime] (k : S) (j : Fin (p - 1))
    (t : S → ZMod p) :
    MvPolynomial.eval t (chainCoordPoly p k j) =
      Cslib.BitString.bitVal (ZMod p) (chainVec p (t k) j) := by
  have hp : p.Prime := Fact.out
  unfold chainCoordPoly
  rw [map_sum, Finset.sum_eq_single (t k)]
  · simp only [map_mul, MvPolynomial.eval_C, map_sub, map_one, map_pow, MvPolynomial.eval_X,
      sub_self]
    rw [zero_pow (Nat.sub_ne_zero_of_lt hp.one_lt), sub_zero, mul_one]
  · intro c _ hc
    simp only [map_mul, MvPolynomial.eval_C, map_sub, map_one, map_pow, MvPolynomial.eval_X]
    rw [ZMod.pow_card_sub_one_eq_one (sub_ne_zero.mpr hc.symm), sub_self, mul_zero]
  · exact fun h ↦ absurd (Finset.mem_univ (t k)) h

private lemma one_sub_exp_neg_ge_half {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    u / 2 ≤ 1 - Real.exp (-u) := by
  have hpos : 0 < 1 + u := by linarith
  have hinv : Real.exp (-u) ≤ (1 + u)⁻¹ := by
    rw [Real.exp_neg]; exact inv_anti₀ hpos (by linarith [Real.add_one_le_exp u])
  have h2 : u / 2 ≤ 1 - (1 + u)⁻¹ := by
    rw [le_sub_iff_add_le, inv_eq_one_div,
      div_add_div _ _ (by norm_num : (2 : ℝ) ≠ 0) hpos.ne', div_le_one (by linarith)]
    nlinarith
  linarith

private lemma sum_finset_pow_mul_pow_sub {m : ℕ} (A B : ℝ) :
    ∑ S : Finset (Fin m), A ^ S.card * B ^ (m - S.card) = (A + B) ^ m := by
  rw [add_pow, ← Finset.sum_fiberwise_of_maps_to (g := fun S : Finset (Fin m) ↦ S.card)
    (fun S _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S)))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpow : (Finset.univ : Finset (Finset (Fin m))).filter (fun S ↦ S.card = j) =
      Finset.powersetCard j (Finset.univ : Finset (Fin m)) := by
    ext S; simp [Finset.mem_powersetCard]
  rw [Finset.sum_congr rfl (fun S hS ↦ by rw [(Finset.mem_filter.mp hS).2]),
    Finset.sum_const, nsmul_eq_mul, hpow, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]
  ring

private lemma exists_prime_ne_dvd_of_not_pow {p q : ℕ} (hp : p.Prime) (hq : 2 ≤ q)
    (hq_not_pow : ∀ k : ℕ, q ≠ p ^ k) : ∃ r : ℕ, r.Prime ∧ r ∣ q ∧ r ≠ p := by
  by_contra hall
  push Not at hall
  have hpow : ∀ n : ℕ, 1 ≤ n → (∀ r : ℕ, r.Prime → r ∣ n → r = p) → ∃ k : ℕ, n = p ^ k := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn1 hfac
      by_cases h1 : n = 1
      · exact ⟨0, by simp [h1]⟩
      · have hpdvd : p ∣ n :=
          (hfac n.minFac (Nat.minFac_prime h1) (Nat.minFac_dvd n)) ▸ Nat.minFac_dvd n
        obtain ⟨k, hk⟩ := ih (n / p) (Nat.div_lt_self (by omega) hp.one_lt)
          (Nat.div_pos (Nat.le_of_dvd (by omega) hpdvd) hp.pos)
          (fun r hr hrd ↦ hfac r hr (hrd.trans (Nat.div_dvd_of_dvd hpdvd)))
        exact ⟨k + 1, by rw [pow_succ', ← hk, Nat.mul_div_cancel' hpdvd]⟩
  obtain ⟨k, hk⟩ := hpow q (by omega) hall
  exact hq_not_pow k hk

private noncomputable def blockSplitEquiv {p n m : ℕ} (emb : Fin m × Fin (p - 1) ↪ Fin n) :
    (Fin m × Fin (p - 1)) ⊕ {i : Fin n // i ∉ Finset.univ.image emb} ≃ Fin n :=
  { toFun := Sum.elim emb Subtype.val
    invFun := fun i ↦
      if hi : i ∈ Finset.univ.image emb then
        Sum.inl (Classical.choose (Finset.mem_image.mp hi))
      else Sum.inr ⟨i, hi⟩
    left_inv := fun s ↦ by
      rcases s with kj | ⟨i, hi⟩
      · have hmem : emb kj ∈ Finset.univ.image emb :=
          Finset.mem_image.mpr ⟨kj, Finset.mem_univ _, rfl⟩
        simp only [Sum.elim_inl, hmem, ↓reduceDIte]
        exact congrArg Sum.inl (emb.injective (Classical.choose_spec (Finset.mem_image.mp hmem)).2)
      · simp only [Sum.elim_inr, hi, ↓reduceDIte]
    right_inv := fun i ↦ by
      by_cases hi : i ∈ Finset.univ.image emb
      · simp only [hi, ↓reduceDIte, Sum.elim_inl]
        exact (Classical.choose_spec (Finset.mem_image.mp hi)).2
      · simp only [hi, ↓reduceDIte, Sum.elim_inr] }

private lemma chain_active_sum_norm_le {p q n d m : ℕ} [Fact p.Prime] {ω : ℂ}
    (hq : 2 ≤ q) (hω : IsPrimitiveRoot ω q) (ψ : AddChar (ZMod p) ℂ)
    {P : MvPolynomial (Fin n) (ZMod p)} (hP : P.totalDegree ≤ d)
    (emb : Fin m × Fin (p - 1) ↪ Fin n) (b : Fin m → ℕ)
    (hgood : ∀ k, ∃ r : ℕ, r.Prime ∧ r ∣ q ∧ r ≠ p ∧ ¬ r ∣ b k)
    (z : {i : Fin n // i ∉ Finset.univ.image emb} → Bool)
    (S : Finset (Fin m)) (w : {k : Fin m // k ∉ S} → Fin (p - 1) → Bool) :
    let eIdx := blockSplitEquiv emb
    let combine : (S → ZMod p) → Fin m → Fin (p - 1) → Bool :=
      fun t k ↦ if hk : k ∈ S then chainVec p (t ⟨k, hk⟩) else w ⟨k, hk⟩
    let glue : (Fin m → Fin (p - 1) → Bool) → Fin n → Bool := fun y i ↦
      match eIdx.symm i with | Sum.inl (k, j) => y k j | Sum.inr r => z r
    let u : ℝ := ((1 - Real.cos (2 * Real.pi / q)) / p) *
      ((p - 1 : ℝ) / (2 * p)) ^ ((p - 1) * d + 1)
    ‖∑ t : S → ZMod p, (∏ k : Fin m, ω ^ (b k * Cslib.BitString.weight (combine t k))) *
          ψ (PaperLib.BooleanCube.evalBitString P (glue (combine t)))‖ ≤
      ((p : ℝ) * Real.exp (-u)) ^ S.card := by
  intro eIdx combine glue u
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  have hnorm_ω : ‖ω‖ = 1 := hω.norm'_eq_one (by omega)
  let Φ : Fin n → MvPolynomial S (ZMod p) := fun i ↦ match eIdx.symm i with
    | Sum.inl (k, j) => if hk : k ∈ S then chainCoordPoly p ⟨k, hk⟩ j
        else MvPolynomial.C (Cslib.BitString.bitVal (ZMod p) (w ⟨k, hk⟩ j))
    | Sum.inr r => MvPolynomial.C (Cslib.BitString.bitVal (ZMod p) (z r))
  let Q : MvPolynomial S (ZMod p) := MvPolynomial.bind₁ Φ P
  have hΦ_deg : ∀ i : Fin n, (Φ i).totalDegree ≤ p - 1 := fun i ↦ by
    dsimp only [Φ]; generalize eIdx.symm i = s
    rcases s with ⟨k, j⟩ | r
    · dsimp only; by_cases hk : k ∈ S
      · simp only [hk, ↓reduceDIte]; exact totalDegree_chainCoordPoly_le (S := S) ⟨k, hk⟩ j
      · simp only [hk, ↓reduceDIte, MvPolynomial.totalDegree_C, Nat.zero_le]
    · simp only [MvPolynomial.totalDegree_C, Nat.zero_le]
  have hQ_deg : Q.totalDegree ≤ (p - 1) * d :=
    (totalDegree_bind₁_le Φ hΦ_deg P).trans (Nat.mul_le_mul_left (p - 1) hP)
  have hQ_eval : ∀ t : S → ZMod p,
      MvPolynomial.eval t Q = PaperLib.BooleanCube.evalBitString P (glue (combine t)) := fun t ↦ by
    have hcomp : (MvPolynomial.eval t).comp MvPolynomial.C = RingHom.id (ZMod p) := by ext c; simp
    change (MvPolynomial.eval t) (MvPolynomial.eval₂ MvPolynomial.C Φ P) =
      MvPolynomial.eval (Cslib.BitString.bitPoint (glue (combine t))) P
    rw [MvPolynomial.hom_eval₂, hcomp]
    refine congrArg (fun v ↦ MvPolynomial.eval v P) (funext fun i ↦ ?_)
    dsimp only [Φ, glue, Cslib.BitString.bitPoint]; generalize eIdx.symm i = s
    rcases s with ⟨k, j⟩ | r
    · dsimp only [combine]; by_cases hk : k ∈ S
      · simp only [hk, ↓reduceDIte]; exact eval_chainCoordPoly (S := S) ⟨k, hk⟩ j t
      · simp only [hk, ↓reduceDIte, MvPolynomial.eval_C]
    · simp only [MvPolynomial.eval_C]
  let offPhase : ℂ := ∏ k : {k : Fin m // k ∉ S}, ω ^ (b k.1 * Cslib.BitString.weight (w k))
  have hF_eq : ∀ t : S → ZMod p,
      (∏ k : Fin m, ω ^ (b k * Cslib.BitString.weight (combine t k))) *
          ψ (PaperLib.BooleanCube.evalBitString P (glue (combine t))) =
        offPhase * ((∏ k : S, ω ^ (b k.1 * (t k).val)) * ψ (MvPolynomial.eval t Q)) := fun t ↦ by
    rw [← hQ_eval t, ← mul_assoc]; congr 1
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k : Fin m ↦ k ∈ S), mul_comm,
      show (Finset.univ.filter (fun k : Fin m ↦ k ∈ S)) = S by ext k; simp,
      show (Finset.univ.filter (fun k : Fin m ↦ k ∉ S)) = Sᶜ by ext k; simp]
    congr 1
    · rw [Finset.prod_subtype Sᶜ (fun _ ↦ Finset.mem_compl)]
      exact Finset.prod_congr rfl fun k _ ↦ by simp only [combine, k.2, ↓reduceDIte]
    · rw [Finset.prod_subtype S (fun _ ↦ Iff.rfl)]
      exact Finset.prod_congr rfl fun k _ ↦ by
        simp only [combine, k.2, ↓reduceDIte, weight_chainVec hp2]
  have hsum_eq : (∑ t : S → ZMod p,
        (∏ k : Fin m, ω ^ (b k * Cslib.BitString.weight (combine t k))) *
          ψ (PaperLib.BooleanCube.evalBitString P (glue (combine t)))) =
      offPhase * (((Fintype.card (S → ZMod p) : ℕ) : ℂ) * 𝔼 t : S → ZMod p,
        (∏ k : S, ω ^ (b k.1 * (t k).val)) * ψ (MvPolynomial.eval t Q)) := by
    rw [Finset.expect_eq_sum_div_card, Finset.card_univ,
      mul_div_cancel₀ _ (by simp [ZMod.card, hp.ne_zero]), Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ ↦ hF_eq t
  rw [hsum_eq, norm_mul, show ‖offPhase‖ = 1 by simp [offPhase, norm_prod, hnorm_ω], one_mul,
    norm_mul, Complex.norm_natCast]
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_coe, Nat.cast_pow, mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hdecay := norm_expect_zmod_phase_mul_addChar_eval_le (p := p) hq hω ψ
    (fun k : S ↦ b k.1) hQ_deg
  rw [show Finset.univ.filter (fun k : S ↦
      ∃ r ∈ q.primeFactors, r ≠ p ∧ ¬ r ∣ b k.1) = Finset.univ by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        obtain ⟨r, hr, hrq, hrp, ha⟩ := hgood k.1
        exact ⟨r, Nat.mem_primeFactors.mpr ⟨hr, hrq, by omega⟩, hrp, ha⟩,
    Finset.card_univ, Fintype.card_coe] at hdecay
  refine hdecay.trans_eq ?_; simp only [u, ← Real.exp_nat_mul]; congr 1; ring

private lemma norm_expect_bool_blocks_decay {p q n d m : ℕ} [Fact p.Prime] {ω : ℂ}
    (hq : 2 ≤ q) (hω : IsPrimitiveRoot ω q) (ψ : AddChar (ZMod p) ℂ)
    (a : Fin n → ℕ) {P : MvPolynomial (Fin n) (ZMod p)} (hP : P.totalDegree ≤ d)
    (emb : Fin m × Fin (p - 1) ↪ Fin n) (b : Fin m → ℕ)
    (hconst : ∀ k j, a (emb (k, j)) = b k)
    (hgood : ∀ k, ∃ r : ℕ, r.Prime ∧ r ∣ q ∧ r ≠ p ∧ ¬ r ∣ b k) :
    ‖𝔼 x : Fin n → Bool,
        (∏ i : Fin n, ω ^ (a i * (x i).toNat)) * ψ (PaperLib.BooleanCube.evalBitString P x)‖ ≤
      Real.exp (-((1 - Real.cos (2 * Real.pi / q)) * (p - 1 : ℝ) /
        (4 * p * (2 : ℝ) ^ (p - 1))) * (m : ℝ) / modGowersBase p ^ d) := by
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  have hnorm_ω : ‖ω‖ = 1 := hω.norm'_eq_one (by omega)
  let B := Fin (p - 1) → Bool
  let rem := {i : Fin n // i ∉ Finset.univ.image emb}
  let eIdx := blockSplitEquiv emb
  have heIdx_inl : ∀ k j, eIdx.symm (emb (k, j)) = Sum.inl (k, j) := fun _ _ ↦
    eIdx.symm_apply_eq.mpr rfl
  have heIdx_inr : ∀ r : rem, eIdx.symm r.1 = Sum.inr r := fun _ ↦ eIdx.symm_apply_eq.mpr rfl
  let glue : (Fin m → B) → (rem → Bool) → (Fin n → Bool) := fun y z i ↦
    match eIdx.symm i with | Sum.inl (k, j) => y k j | Sum.inr r => z r
  let eCube : ((rem → Bool) × (Fin m → B)) ≃ (Fin n → Bool) :=
    { toFun := fun p ↦ glue p.2 p.1
      invFun := fun x ↦ (fun r ↦ x r.1, fun k j ↦ x (emb (k, j)))
      left_inv := fun ⟨_, _⟩ ↦ Prod.ext (funext fun _ ↦ by simp only [glue, heIdx_inr])
        (funext fun _ ↦ funext fun _ ↦ by simp only [glue, heIdx_inl])
      right_inv := fun x ↦ funext fun i ↦ by
        simp only [glue]
        cases h : eIdx.symm i with
        | inl kj =>
          have h1 := congrArg eIdx h; rw [Equiv.apply_symm_apply] at h1; rw [h1]; rfl
        | inr r =>
          have h1 := congrArg eIdx h; rw [Equiv.apply_symm_apply] at h1; rw [h1]; rfl }
  have hexp_split :
      (𝔼 x : Fin n → Bool,
        (∏ i : Fin n, ω ^ (a i * (x i).toNat)) * ψ (PaperLib.BooleanCube.evalBitString P x)) =
      𝔼 z : rem → Bool, 𝔼 y : Fin m → B,
        (∏ i : Fin n, ω ^ (a i * (glue y z i).toNat)) *
          ψ (PaperLib.BooleanCube.evalBitString P (glue y z)) := by
    rw [← Fintype.expect_equiv eCube _ _ (fun _ ↦ rfl), expect_prod_type]; rfl
  rw [hexp_split]
  refine (norm_expect_le Finset.univ _).trans (expect_le_const Finset.univ_nonempty fun z _ ↦ ?_)
  have hphase_split : ∀ y : Fin m → B, (∏ i : Fin n, ω ^ (a i * (glue y z i).toNat)) =
      (∏ r : rem, ω ^ (a r.1 * (z r).toNat)) *
        (∏ k : Fin m, ω ^ (b k * Cslib.BitString.weight (y k))) := fun y ↦ by
    rw [← Fintype.prod_equiv eIdx _ _ (fun _ ↦ rfl), Fintype.prod_sum_type, mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun r _ ↦ ?_
      change ω ^ (a r.1 * (glue y z r.1).toNat) = _; simp only [glue, heIdx_inr]
    · rw [Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [Cslib.BitString.weight_eq_sum_toNat, Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      change ω ^ (a (emb (k, j)) * (glue y z (emb (k, j))).toNat) = _
      simp only [glue, heIdx_inl, hconst k j]
  have hpull :
      ‖𝔼 y : Fin m → B, (∏ i : Fin n, ω ^ (a i * (glue y z i).toNat)) *
            ψ (PaperLib.BooleanCube.evalBitString P (glue y z))‖ =
      ‖𝔼 y : Fin m → B, (∏ k : Fin m, ω ^ (b k * Cslib.BitString.weight (y k))) *
            ψ (PaperLib.BooleanCube.evalBitString P (glue y z))‖ := by
    have h1 : (𝔼 y : Fin m → B, (∏ i : Fin n, ω ^ (a i * (glue y z i).toNat)) *
          ψ (PaperLib.BooleanCube.evalBitString P (glue y z))) =
        (∏ r : rem, ω ^ (a r.1 * (z r).toNat)) * 𝔼 y : Fin m → B,
          (∏ k : Fin m, ω ^ (b k * Cslib.BitString.weight (y k))) *
            ψ (PaperLib.BooleanCube.evalBitString P (glue y z)) := by
      rw [Finset.mul_expect]
      exact Finset.expect_congr rfl fun y _ ↦ by rw [hphase_split y, mul_assoc]
    rw [h1, norm_mul, norm_prod]; simp [hnorm_ω]
  rw [hpull]
  let C : Finset B := Finset.univ.image (chainVec p)
  have hC_card : C.card = p := by
    rw [Finset.card_image_of_injective _ (chainVec_injective hp2), Finset.card_univ, ZMod.card]
  let D : ℕ := (p - 1) * d
  let u : ℝ := ((1 - Real.cos (2 * Real.pi / q)) / p) * ((p - 1 : ℝ) / (2 * p)) ^ (D + 1)
  let γ : ℝ := Real.exp (-u)
  let F : (Fin m → B) → ℂ := fun y ↦
    (∏ k : Fin m, ω ^ (b k * Cslib.BitString.weight (y k))) *
      ψ (PaperLib.BooleanCube.evalBitString P (glue y z))
  have hfiber : ∀ S : Finset (Fin m),
      ‖∑ y ∈ (Finset.univ : Finset (Fin m → B)).filter
          (fun y ↦ Finset.univ.filter (fun k ↦ y k ∈ C) = S), F y‖ ≤
        (p * γ) ^ S.card * ((2 ^ (p - 1) - p : ℕ) : ℝ) ^ (m - S.card) := by
    intro S
    let Off := {k : Fin m // k ∉ S}
    let NonC := {v : B // v ∉ C}
    let combine : (S → ZMod p) → (Off → NonC) → (Fin m → B) :=
      fun t w k ↦ if hk : k ∈ S then chainVec p (t ⟨k, hk⟩) else (w ⟨k, hk⟩).1
    have hsum_eq :
        ∑ y ∈ (Finset.univ : Finset (Fin m → B)).filter
            (fun y ↦ Finset.univ.filter (fun k ↦ y k ∈ C) = S), F y =
        ∑ w : Off → NonC, ∑ t : S → ZMod p, F (combine t w) := by
      rw [← Fintype.sum_prod_type_right (f := fun p : (S → ZMod p) × (Off → NonC) ↦
        F (combine p.1 p.2))]
      symm
      refine Finset.sum_bij (fun p _ ↦ combine p.1 p.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro ⟨t, w⟩ _
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, combine]
        split_ifs with hk
        · exact ⟨fun _ ↦ hk, fun _ ↦ Finset.mem_image.mpr ⟨t ⟨k, hk⟩, Finset.mem_univ _, rfl⟩⟩
        · exact ⟨fun h ↦ absurd h (w ⟨k, hk⟩).2, fun h ↦ absurd h hk⟩
      · intro ⟨t₁, w₁⟩ _ ⟨t₂, w₂⟩ _ h
        refine Prod.ext (funext fun k ↦ ?_) (funext fun k ↦ Subtype.ext ?_)
        · have hk := congrFun h k.1; simp only [combine, k.2, ↓reduceDIte] at hk
          exact chainVec_injective hp2 hk
        · have hk := congrFun h k.1; simp only [combine, k.2, ↓reduceDIte] at hk; exact hk
      · intro y hy
        have hmem_iff : ∀ k, y k ∈ C ↔ k ∈ S := fun k ↦ by rw [← (Finset.mem_filter.mp hy).2]; simp
        refine ⟨(fun k ↦ Classical.choose (Finset.mem_image.mp ((hmem_iff k.1).mpr k.2)),
          fun k ↦ ⟨y k.1, fun hc ↦ k.2 ((hmem_iff k.1).mp hc)⟩), Finset.mem_univ _, ?_⟩
        funext k; simp only [combine]
        split_ifs with hk
        · exact (Classical.choose_spec (Finset.mem_image.mp ((hmem_iff k).mpr hk))).2
        · rfl
    rw [hsum_eq]
    calc ‖∑ w : Off → NonC, ∑ t : S → ZMod p, F (combine t w)‖
        ≤ ∑ w : Off → NonC, ‖∑ t : S → ZMod p, F (combine t w)‖ := norm_sum_le _ _
      _ ≤ ∑ _w : Off → NonC, (p * γ) ^ S.card := Finset.sum_le_sum fun w _ ↦
          chain_active_sum_norm_le hq hω ψ hP emb b hgood z S (fun k ↦ (w k).1)
      _ = (p * γ) ^ S.card * ((2 ^ (p - 1) - p : ℕ) : ℝ) ^ (m - S.card) := by
          have hOff : Fintype.card Off = m - S.card := by simp [Off, Fintype.card_fin]
          have hNonC : Fintype.card NonC = 2 ^ (p - 1) - p := by simp [NonC, B, hC_card]
          simp [hOff, hNonC, mul_comm]
  have hsum_norm : ‖∑ y : Fin m → B, F y‖ ≤ ((p * γ) + ((2 ^ (p - 1) - p : ℕ) : ℝ)) ^ m := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun y : Fin m → B ↦ Finset.univ.filter (fun k ↦ y k ∈ C))
      (fun _ _ ↦ Finset.mem_univ _)]
    exact (norm_sum_le _ _).trans
      ((Finset.sum_le_sum fun S _ ↦ hfiber S).trans_eq (sum_finset_pow_mul_pow_sub _ _))
  rw [Finset.expect_eq_sum_div_card, norm_div, Complex.norm_natCast,
    show ((Finset.univ : Finset (Fin m → B)).card : ℝ) = ((2 : ℝ) ^ (p - 1)) ^ m by simp [B]]
  let ρ : ℝ := (p : ℝ) / (2 : ℝ) ^ (p - 1)
  have hle_pow : ‖∑ y : Fin m → B, F y‖ / ((2 : ℝ) ^ (p - 1)) ^ m ≤ (1 - ρ * (1 - γ)) ^ m := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < ((2 : ℝ) ^ (p - 1)) ^ m), ← mul_pow]
    refine hsum_norm.trans_eq (congrArg (· ^ m) ?_)
    rw [Nat.cast_sub (nat_le_two_pow_sub_one hp2), Nat.cast_pow, Nat.cast_ofNat]
    have h2p_ne : (2 : ℝ) ^ (p - 1) ≠ 0 := by positivity
    simp only [ρ]; field_simp; ring
  have hp2' : (2 : ℝ) ≤ p := by exact_mod_cast hp2
  have hu0 : 0 ≤ u :=
    mul_nonneg (div_nonneg (by linarith [Real.cos_le_one (2 * Real.pi / q)]) (by linarith))
      (pow_nonneg (div_nonneg (by linarith) (by positivity)) _)
  have hu1 : u ≤ 1 := by
    have h1 : (1 - Real.cos (2 * Real.pi / q)) / p ≤ 1 :=
      (div_le_one (by linarith)).mpr (by linarith [Real.neg_one_le_cos (2 * Real.pi / q)])
    have h2 : ((p - 1 : ℝ) / (2 * p)) ^ (D + 1) ≤ 1 :=
      pow_le_one₀ (div_nonneg (by linarith) (by positivity))
        ((div_le_one (by linarith)).mpr (by linarith))
    nlinarith [pow_nonneg (div_nonneg (by linarith : (0 : ℝ) ≤ p - 1)
      (by positivity : (0 : ℝ) ≤ 2 * p)) (D + 1)]
  have hbase_nn : 0 ≤ 1 - ρ * (1 - γ) := by
    have hγ1 : γ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hρ1 : ρ ≤ 1 := (div_le_one (by positivity)).mpr
      (by exact_mod_cast nat_le_two_pow_sub_one hp2)
    nlinarith [Real.exp_nonneg (-u), show (0 : ℝ) ≤ ρ by positivity]
  refine hle_pow.trans ?_
  calc (1 - ρ * (1 - γ)) ^ m
      ≤ (Real.exp (-(ρ * (1 - γ)))) ^ m :=
        pow_le_pow_left₀ hbase_nn (by linarith [Real.add_one_le_exp (-(ρ * (1 - γ)))]) m
    _ = Real.exp (-ρ * (1 - γ) * m) := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ Real.exp (-((1 - Real.cos (2 * Real.pi / q)) * (p - 1 : ℝ) /
          (4 * p * (2 : ℝ) ^ (p - 1))) * (m : ℝ) / modGowersBase p ^ d) := by
        apply Real.exp_le_exp.mpr
        have hstep : ρ * (u / 2) * m ≤ ρ * (1 - γ) * m := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (one_sub_exp_neg_ge_half hu0 hu1) (by positivity))
          (Nat.cast_nonneg m)
        have hid : ρ * (u / 2) * m = ((1 - Real.cos (2 * Real.pi / q)) * (p - 1 : ℝ) /
            (4 * p * (2 : ℝ) ^ (p - 1))) * (m : ℝ) / modGowersBase p ^ d := by
          have hbase_inv : ((p - 1 : ℝ) / (2 * p)) ^ D = (modGowersBase p ^ d)⁻¹ := by
            simp only [D, modGowersBase, pow_mul, ← inv_pow, inv_div]
          simp only [ρ, u]; rw [pow_succ, hbase_inv, div_eq_mul_inv]
          have hp_ne : (p : ℝ) ≠ 0 := by linarith
          have h2p_ne : (2 : ℝ) ^ (p - 1) ≠ 0 := by positivity
          field_simp; ring
        simp only [neg_mul, neg_div]; linarith

/-- **Bourgain–Green–Viola–Wigderson exponential correlation decay on $\{0, 1\}^n$**: for a prime
$p$, an integer $q \ge 2$ that is not a power of $p$, a primitive $q$-th root of unity $\omega$,
an additive character $\psi : \mathbb{Z}/p\mathbb{Z} \to \mathbb{C}^\times$, and a polynomial
$P \in (\mathbb{Z}/p\mathbb{Z})[X_1, \dots, X_n]$ of total degree at most $d$,
$$
  \left|\mathbb{E}_{x \in \{0, 1\}^n}\!\left[\omega^{w(x)}\,\psi(P(x))\right]\right|
    \;\le\; \exp\!\left(-c_{p, q}\,\frac{n}{C_p^d}\right).
$$ -/
theorem norm_expect_bool_modPhase_mul_addChar_eval_le {p q n d : ℕ} {ω : ℂ} (hp : p.Prime)
    (hq : 2 ≤ q) (hq_not_pow : ∀ k : ℕ, q ≠ p ^ k) (hω : IsPrimitiveRoot ω q)
    (ψ : AddChar (ZMod p) ℂ) {P : MvPolynomial (Fin n) (ZMod p)} (hP : P.totalDegree ≤ d) :
    ‖𝔼 x : Fin n → Bool,
        ω ^ Cslib.BitString.weight x * ψ (PaperLib.BooleanCube.evalBitString P x)‖ ≤
      Real.exp (-modGowersConst p q * (n : ℝ) / modGowersBase p ^ d) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : 2 ≤ p := hp.two_le
  have hnorm_ω : ‖ω‖ = 1 := hω.norm'_eq_one (by omega)
  by_cases hn0 : n = 0
  · subst hn0; simp only [Nat.cast_zero, mul_zero, zero_div, Real.exp_zero]
    exact (norm_expect_le Finset.univ _).trans (expect_le_const Finset.univ_nonempty fun x _ ↦ by
      rw [norm_mul, norm_pow, hnorm_ω, one_pow, one_mul, norm_addChar_eq_one])
  · by_cases hsmall : n < p - 1
    · obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
      let e : ((Fin n' → Bool) × Bool) ≃ (Fin (n' + 1) → Bool) :=
        { toFun := fun p ↦ Fin.cons p.2 p.1, invFun := fun x ↦ (fun i ↦ x i.succ, x 0)
          left_inv := fun ⟨_, _⟩ ↦ by ext <;> simp
          right_inv := fun x ↦ by funext i; refine Fin.cases ?_ ?_ i <;> simp }
      have hexp : (𝔼 x : Fin (n' + 1) → Bool,
            ω ^ Cslib.BitString.weight x * ψ (PaperLib.BooleanCube.evalBitString P x)) =
          𝔼 y : Fin n' → Bool, (ω ^ Cslib.BitString.weight (Fin.cons false y) *
                ψ (PaperLib.BooleanCube.evalBitString P (Fin.cons false y)) +
              ω ^ Cslib.BitString.weight (Fin.cons true y) *
                ψ (PaperLib.BooleanCube.evalBitString P (Fin.cons true y))) / 2 := by
        rw [← Fintype.expect_equiv e _ _ (fun _ ↦ rfl), expect_prod_type]
        exact Finset.expect_congr rfl fun _ _ ↦ by
          rw [Finset.expect_eq_sum_div_card]; simp [e, add_comm]
      rw [hexp]
      refine (norm_expect_le Finset.univ _).trans
        (expect_le_const Finset.univ_nonempty fun y _ ↦ ?_)
      let t : ZMod p := PaperLib.BooleanCube.evalBitString P (Fin.cons true y) -
        PaperLib.BooleanCube.evalBitString P (Fin.cons false y)
      have hfac : (ω ^ Cslib.BitString.weight (Fin.cons false y) *
              ψ (PaperLib.BooleanCube.evalBitString P (Fin.cons false y)) +
            ω ^ Cslib.BitString.weight (Fin.cons true y) *
              ψ (PaperLib.BooleanCube.evalBitString P (Fin.cons true y))) / 2 =
          (ω ^ Cslib.BitString.weight y *
            ψ (PaperLib.BooleanCube.evalBitString P (Fin.cons false y))) * ((1 + ω * ψ t) / 2) := by
        have hw0 : Cslib.BitString.weight (Fin.cons false y) = Cslib.BitString.weight y := by
          simp [Cslib.BitString.weight_cons_succ]
        have hw1 : Cslib.BitString.weight (Fin.cons true y) = 1 + Cslib.BitString.weight y := by
          simp [Cslib.BitString.weight_cons_succ]
        have hψ : ψ (PaperLib.BooleanCube.evalBitString P (Fin.cons false y)) * ψ t =
            ψ (PaperLib.BooleanCube.evalBitString P (Fin.cons true y)) := by
          rw [← AddChar.map_add_eq_mul]; simp [t]
        rw [hw0, hw1, pow_add, pow_one, ← hψ]; ring
      rw [hfac, norm_mul, norm_mul, norm_pow, hnorm_ω, one_pow, one_mul, norm_addChar_eq_one,
        one_mul]
      have hψp : (ψ t) ^ p = 1 := by
        rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
          AddChar.map_zero_eq_one]
      have hpow_pq : (ω * ψ t) ^ (p * q) = 1 := by
        rw [mul_pow, mul_comm p q, pow_mul, hω.pow_eq_one, one_pow, one_mul, mul_comm q p,
          pow_mul, hψp, one_pow]
      have hne_one : ω * ψ t ≠ 1 := fun h1 ↦ by
        have hp1 : ω ^ p = 1 := by
          have := congrArg (· ^ p) h1; rwa [mul_pow, hψp, mul_one, one_pow] at this
        have hqp : q = p :=
          (hp.eq_one_or_self_of_dvd q (hω.dvd_of_pow_eq_one p hp1)).resolve_left (by omega)
        exact hq_not_pow 1 (by simpa using hqp)
      have hcos := norm_one_add_div_two_le_cos_pi_div (q := p * q) (by nlinarith) hpow_pq hne_one
      have hexp_cos : Real.cos (Real.pi / (p * q : ℕ)) ≤
          Real.exp (-(1 - Real.cos (Real.pi / (p * q)))) := by
        rw [Nat.cast_mul]; linarith [Real.add_one_le_exp (-(1 - Real.cos (Real.pi / (p * q))))]
      refine (hcos.trans hexp_cos).trans (Real.exp_le_exp.mpr ?_)
      have h1 : modGowersConst p q * ((n' + 1 : ℕ) : ℝ) / modGowersBase p ^ d ≤
          modGowersConst p q * ((n' + 1 : ℕ) : ℝ) :=
        div_le_self (mul_nonneg (modGowersConst_pos hp2 hq).le (Nat.cast_nonneg _))
          (one_le_pow₀ (one_le_modGowersBase hp2))
      have h2 : modGowersConst p q * ((n' + 1 : ℕ) : ℝ) ≤
          ((1 - Real.cos (Real.pi / (p * q))) / p) * p :=
        mul_le_mul (min_le_right _ _) (by exact_mod_cast (show n' + 1 ≤ p by omega))
          (Nat.cast_nonneg _)
          (div_nonneg (by linarith [Real.cos_le_one (Real.pi / (p * q))]) (Nat.cast_nonneg p))
      rw [div_mul_cancel₀ _ (by exact_mod_cast hp.ne_zero)] at h2
      rw [neg_mul, neg_div]; linarith
    · push Not at hsmall
      let m : ℕ := n / (p - 1)
      have hm_pos : 1 ≤ m := Nat.div_pos hsmall (by omega)
      have hm_mul_le : m * (p - 1) ≤ n := Nat.div_mul_le_self n (p - 1)
      let emb : Fin m × Fin (p - 1) ↪ Fin n :=
        { toFun := fun kj ↦ ⟨kj.1.val * (p - 1) + kj.2.val, by
            have h1 := Nat.mul_le_mul_right (p - 1) kj.1.isLt
            rw [Nat.succ_mul] at h1; have := kj.2.isLt; omega⟩
          inj' := fun ⟨_, _⟩ ⟨_, _⟩ h ↦
            let ⟨hk, hj⟩ := fin_mul_add_inj (congrArg Fin.val h); Prod.ext hk hj }
      obtain ⟨r, hr, hrq, hrp⟩ := exists_prime_ne_dvd_of_not_pow hp hq hq_not_pow
      have hphase : ∀ x : Fin n → Bool,
          ω ^ Cslib.BitString.weight x = ∏ i : Fin n, ω ^ (1 * (x i).toNat) := fun x ↦ by
        simp only [one_mul, Finset.prod_pow_eq_pow_sum, Cslib.BitString.weight_eq_sum_toNat]
      have hblk := norm_expect_bool_blocks_decay (p := p) hq hω ψ (fun _ ↦ 1) hP emb (fun _ ↦ 1)
        (fun _ _ ↦ rfl) (fun _ ↦ ⟨r, hr, hrq, hrp, hr.not_dvd_one⟩)
      simp only [← hphase] at hblk
      refine hblk.trans (Real.exp_le_exp.mpr ?_)
      have hn_le_2mp : (n : ℝ) ≤ 2 * ((p - 1 : ℝ) * (m : ℝ)) := by
        have hmod : n = (p - 1) * m + n % (p - 1) := (Nat.div_add_mod n (p - 1)).symm
        have hrem_lt : n % (p - 1) < p - 1 := Nat.mod_lt n (by omega)
        have hnat : n ≤ 2 * ((p - 1) * m) := by
          have : p - 1 ≤ (p - 1) * m := Nat.le_mul_of_pos_right _ hm_pos; omega
        have hcast : (n : ℝ) ≤ (2 * ((p - 1) * m) : ℕ) := by exact_mod_cast hnat
        push_cast [Nat.cast_sub hp.one_le] at hcast; linarith
      have hcos_nn : 0 ≤ 1 - Real.cos (2 * Real.pi / q) := by
        linarith [Real.cos_le_one (2 * Real.pi / q)]
      have h1 : modGowersConst p q * (n : ℝ) ≤ ((1 - Real.cos (2 * Real.pi / q)) * (p - 1 : ℝ) /
          (4 * p * (2 : ℝ) ^ (p - 1))) * (m : ℝ) := by
        refine (mul_le_mul (min_le_left _ _) hn_le_2mp (Nat.cast_nonneg n)
          (by positivity)).trans_eq ?_
        have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
        have h2p_ne : (2 : ℝ) ^ (p - 1) ≠ 0 := by positivity
        field_simp; ring
      have hdiv := div_le_div_of_nonneg_right h1 (pow_pos (modGowersBase_pos hp2) d).le
      simp only [neg_mul, neg_div]; linarith

/-- Explicit complex-exponential specialization of
`PaperLib.BooleanFunction.norm_expect_bool_modPhase_mul_addChar_eval_le` at
$\omega = e^{2\pi i / q}$. -/
theorem norm_expect_bool_cexp_mul_addChar_eval_le {p q n d : ℕ} (hp : p.Prime) (hq : 2 ≤ q)
    (hq_not_pow : ∀ k : ℕ, q ≠ p ^ k) (ψ : AddChar (ZMod p) ℂ)
    {P : MvPolynomial (Fin n) (ZMod p)} (hP : P.totalDegree ≤ d) :
    ‖𝔼 x : Fin n → Bool,
        Complex.exp (2 * Real.pi * Complex.I * (Cslib.BitString.weight x : ℂ) / q) *
          ψ (PaperLib.BooleanCube.evalBitString P x)‖ ≤
      Real.exp (-modGowersConst p q * (n : ℝ) / modGowersBase p ^ d) := by
  have hspec := norm_expect_bool_modPhase_mul_addChar_eval_le hp hq hq_not_pow
    (Complex.isPrimitiveRoot_exp q (by omega)) ψ hP
  have hcexp : ∀ x : Fin n → Bool,
      Complex.exp (2 * Real.pi * Complex.I * (Cslib.BitString.weight x : ℂ) / q) =
        Complex.exp (2 * Real.pi * Complex.I / q) ^ Cslib.BitString.weight x := fun x ↦ by
    rw [← Complex.exp_nat_mul]; congr 1; ring
  simpa only [hcexp] using hspec

/-- **Weighted general-prime correlation decay on $\{0, 1\}^n$**: for any weight vector
$a : \mathrm{Fin}\,n \to \mathbb{Z}/q\mathbb{Z}$, grouping coordinates by fibers of $a$ into
disjoint blocks of size $p - 1$ on weights $v$ admitting a prime $r \mid q$ with $r \ne p$ and
$r \nmid v.\mathrm{val}$ yields exponential decay in the total number of coordinates covered by
such blocks. -/
theorem norm_expect_bool_weighted_modPhase_mul_addChar_eval_le {p q n d : ℕ} {ω : ℂ}
    (hp : p.Prime) (hq : 2 ≤ q) (hω : IsPrimitiveRoot ω q) (ψ : AddChar (ZMod p) ℂ)
    (a : Fin n → ZMod q) {P : MvPolynomial (Fin n) (ZMod p)} (hP : P.totalDegree ≤ d) :
    let goodWeights : Finset (ZMod q) :=
      (Finset.univ.image a).filter (fun v : ZMod q ↦ ∃ r ∈ q.primeFactors, r ≠ p ∧ ¬ r ∣ v.val)
    let M : ℕ :=
      ∑ v ∈ goodWeights, #(Finset.univ.filter (fun i : Fin n ↦ a i = v)) / (p - 1)
    ‖𝔼 x : Fin n → Bool,
        (∏ i : Fin n, ω ^ ((a i).val * (x i).toNat)) *
          ψ (PaperLib.BooleanCube.evalBitString P x)‖ ≤
      Real.exp (-modGowersConst p q * (((p - 1) * M : ℕ) : ℝ) / modGowersBase p ^ d) := by
  intro goodWeights M
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : 2 ≤ p := hp.two_le
  let fiber : ZMod q → Finset (Fin n) := fun v ↦ Finset.univ.filter (fun i : Fin n ↦ a i = v)
  let nBlocks : ZMod q → ℕ := fun v ↦ (fiber v).card / (p - 1)
  let BlockIdx := Σ v : goodWeights, Fin (nBlocks v.1)
  have hcard_blk : Fintype.card BlockIdx = M := by
    rw [Fintype.card_sigma]; simp only [Fintype.card_fin]; exact Finset.sum_coe_sort goodWeights _
  let eBlk : Fin M ≃ BlockIdx := (Fintype.equivFinOfCardEq hcard_blk).symm
  have hidx_lt : ∀ (v : ZMod q) (k : Fin (nBlocks v)) (j : Fin (p - 1)),
      k.val * (p - 1) + j.val < (fiber v).card := fun v k j ↦ by
    have h1 := Nat.mul_le_mul_right (p - 1) k.isLt; rw [Nat.succ_mul] at h1
    have h2 : nBlocks v * (p - 1) ≤ (fiber v).card := Nat.div_mul_le_self _ _
    have := j.isLt; omega
  let embSigma : BlockIdx × Fin (p - 1) ↪ Fin n :=
    { toFun := fun ⟨⟨⟨v, _⟩, k⟩, j⟩ ↦
        (fiber v).orderEmbOfFin rfl ⟨k.val * (p - 1) + j.val, hidx_lt v k j⟩
      inj' := fun ⟨⟨⟨v₁, _⟩, k₁⟩, j₁⟩ ⟨⟨⟨v₂, _⟩, k₂⟩, j₂⟩ h ↦ by
        dsimp only at h
        have hv : v₁ = v₂ := by
          have ha₁ := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem (fiber v₁) rfl
            ⟨k₁.val * (p - 1) + j₁.val, hidx_lt v₁ k₁ j₁⟩)).2
          have ha₂ := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem (fiber v₂) rfl
            ⟨k₂.val * (p - 1) + j₂.val, hidx_lt v₂ k₂ j₂⟩)).2
          rw [← ha₁, h, ha₂]
        subst hv
        obtain ⟨hk, hj⟩ := fin_mul_add_inj
          (congrArg Fin.val (((fiber v₁).orderEmbOfFin rfl).injective h))
        exact Prod.ext (Sigma.ext rfl (heq_of_eq hk)) hj }
  let emb : Fin M × Fin (p - 1) ↪ Fin n :=
    (Equiv.prodCongr eBlk (Equiv.refl _)).toEmbedding.trans embSigma
  let b : Fin M → ℕ := fun k ↦ (eBlk k).1.1.val
  have hconst : ∀ k j, (a (emb (k, j))).val = b k := fun k j ↦
    congrArg ZMod.val (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem (fiber (eBlk k).1.1) rfl
      ⟨(eBlk k).2.val * (p - 1) + j.val, hidx_lt _ _ _⟩)).2
  have hgood : ∀ k, ∃ r : ℕ, r.Prime ∧ r ∣ q ∧ r ≠ p ∧ ¬ r ∣ b k := fun k ↦ by
    obtain ⟨r, hr_mem, hrp, hndvd⟩ := (Finset.mem_filter.mp (eBlk k).1.2).2
    obtain ⟨hr, hrq, _⟩ := Nat.mem_primeFactors.mp hr_mem
    exact ⟨r, hr, hrq, hrp, hndvd⟩
  have hblk := norm_expect_bool_blocks_decay (p := p) hq hω ψ (fun i ↦ (a i).val) hP emb b
    hconst hgood
  refine hblk.trans (Real.exp_le_exp.mpr ?_)
  have hcos_nn : 0 ≤ 1 - Real.cos (2 * Real.pi / q) := sub_nonneg.mpr (Real.cos_le_one _)
  have hp1_nn : (0 : ℝ) ≤ (p - 1 : ℝ) := by
    have : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
    linarith
  have h1 : modGowersConst p q * (((p - 1) * M : ℕ) : ℝ) ≤ ((1 - Real.cos (2 * Real.pi / q)) *
      (p - 1 : ℝ) / (4 * p * (2 : ℝ) ^ (p - 1))) * (M : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_sub hp.one_le, Nat.cast_one]
    have hstep := mul_le_mul_of_nonneg_right
      (min_le_left _ _ : modGowersConst p q ≤ _) (mul_nonneg hp1_nn (Nat.cast_nonneg M))
    have hdouble : ((1 - Real.cos (2 * Real.pi / q)) * (p - 1 : ℝ) / (4 * p * (2 : ℝ) ^ (p - 1))) *
        (M : ℝ) = 2 * (((1 - Real.cos (2 * Real.pi / q)) / (8 * p * (2 : ℝ) ^ (p - 1))) *
          ((p - 1 : ℝ) * (M : ℝ))) := by
      have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
      have h2p_ne : (2 : ℝ) ^ (p - 1) ≠ 0 := by positivity
      field_simp; ring
    have hnn : 0 ≤ ((1 - Real.cos (2 * Real.pi / q)) / (8 * p * (2 : ℝ) ^ (p - 1))) *
        ((p - 1 : ℝ) * (M : ℝ)) := by positivity
    unfold modGowersConst; linarith
  have hdiv := div_le_div_of_nonneg_right h1 (pow_pos (modGowersBase_pos hp2) d).le
  simp only [neg_mul, neg_div]; linarith

end GeneralPrimeDecay

/-! ### Concrete Positive and Sharpness Witnesses -/

section ConcreteWitnesses

/-- Positive witness for $p = 2, q = 3$: non-vacuous invocation of the correlation decay theorem
with strictly positive decay rate. -/
example :
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
    let ψ : AddChar (ZMod 2) ℂ := ZMod.stdAddChar
    let P : MvPolynomial (Fin 2) (ZMod 2) := MvPolynomial.X 0 * MvPolynomial.X 1
    0 < modGowersConst 2 3 ∧ modGowersBase 2 = 4 ∧
      ‖𝔼 x : Fin 2 → Bool, ω ^ Cslib.BitString.weight x *
          ψ (PaperLib.BooleanCube.evalBitString P x)‖ ≤
        Real.exp (-modGowersConst 2 3 * 2 / modGowersBase 2 ^ 2) := by
  intro ω ψ P
  have hnot_pow : ∀ k : ℕ, (3 : ℕ) ≠ 2 ^ k := fun k hk ↦ by
    have : k ≤ 2 := by
      by_contra hlt; push Not at hlt
      have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hlt; omega
    interval_cases k <;> norm_num at hk
  have hP : P.totalDegree ≤ 2 := (MvPolynomial.totalDegree_mul _ _).trans
    (by rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X])
  refine ⟨modGowersConst_pos (by norm_num) (by norm_num), modGowersBase_two, ?_⟩
  simpa using norm_expect_bool_modPhase_mul_addChar_eval_le Nat.prime_two (by norm_num)
    hnot_pow (Complex.isPrimitiveRoot_exp 3 (by norm_num)) ψ hP

/-- Positive witness for $p = 3, q = 2$ ($\omega = -1$): non-vacuous invocation of the odd-prime
correlation decay theorem with strictly positive decay rate. -/
example :
    let ψ : AddChar (ZMod 3) ℂ := ZMod.stdAddChar
    let P : MvPolynomial (Fin 2) (ZMod 3) := MvPolynomial.X 0
    0 < modGowersConst 3 2 ∧
      ‖𝔼 x : Fin 2 → Bool, (-1 : ℂ) ^ Cslib.BitString.weight x *
          ψ (PaperLib.BooleanCube.evalBitString P x)‖ ≤
        Real.exp (-modGowersConst 3 2 * 2 / modGowersBase 3 ^ 1) := by
  intro ψ P
  have hnot_pow : ∀ k : ℕ, (2 : ℕ) ≠ 3 ^ k := fun k hk ↦ by
    cases k with
    | zero => norm_num at hk
    | succ k => have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 3) (Nat.succ_pos k); omega
  have hω : IsPrimitiveRoot (-1 : ℂ) 2 := by
    have h := Complex.isPrimitiveRoot_exp 2 (by norm_num)
    rwa [show Complex.exp (2 * Real.pi * Complex.I / ((2 : ℕ) : ℂ)) = -1 by
      push_cast; rw [show (2 * Real.pi * Complex.I / 2 : ℂ) = Real.pi * Complex.I by ring,
        Complex.exp_pi_mul_I]] at h
  refine ⟨modGowersConst_pos (by norm_num) (by norm_num), ?_⟩
  simpa using norm_expect_bool_modPhase_mul_addChar_eval_le Nat.prime_three (by norm_num)
    hnot_pow hω ψ (by simp [P, MvPolynomial.totalDegree_X] : P.totalDegree ≤ 1)

/-- Negative sharpness witness ($p = 2, q = 4$, $\omega = i$): when $q$ is a power of $p$,
exponential decay fails—the quadratic phase $(-1)^{x_0 x_1}$ correlates with $i^{x_0 + x_1}$
with exact modulus $1 / \sqrt{2}$. -/
example :
    let ψ : AddChar (ZMod 2) ℂ := ZMod.stdAddChar
    let P : MvPolynomial (Fin 2) (ZMod 2) := MvPolynomial.X 0 * MvPolynomial.X 1
    IsPrimitiveRoot Complex.I 4 ∧ P.totalDegree ≤ 2 ∧
      ‖𝔼 x : Fin 2 → Bool, Complex.I ^ Cslib.BitString.weight x *
          ψ (PaperLib.BooleanCube.evalBitString P x)‖ = 1 / Real.sqrt 2 := by
  intro ψ P
  have hP : P.totalDegree ≤ 2 := (MvPolynomial.totalDegree_mul _ _).trans
    (by rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X])
  refine ⟨Complex.isPrimitiveRoot_I, hP, ?_⟩
  have hψ0 : ψ 0 = 1 := AddChar.map_zero_eq_one ψ
  have hψ1 : ψ 1 = -1 := by
    rw [show ψ 1 = (ZMod.toCircle (1 : ZMod 2) : ℂ) from ZMod.stdAddChar_apply 1,
      ZMod.toCircle_apply, (by decide : (1 : ZMod 2).val = 1),
      show (2 * Real.pi * Complex.I * (1 : ℕ) / (2 : ℕ) : ℂ) = Real.pi * Complex.I by
        push_cast; ring, Complex.exp_pi_mul_I]
  let e : (Bool × Bool) ≃ (Fin 2 → Bool) :=
    { toFun := fun p ↦ ![p.1, p.2], invFun := fun x ↦ (x 0, x 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun x ↦ by funext i; fin_cases i <;> rfl }
  have hexp : (𝔼 x : Fin 2 → Bool, Complex.I ^ Cslib.BitString.weight x *
        ψ (PaperLib.BooleanCube.evalBitString P x)) = (1 + Complex.I) / 2 := by
    rw [← Fintype.expect_equiv e _ _ (fun _ ↦ rfl), Finset.expect_eq_sum_div_card,
      (by norm_num : ((Finset.univ : Finset (Bool × Bool)).card : ℂ) = 4), Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, e, Equiv.coe_fn_mk]
    have hw : Cslib.BitString.weight (![true, true] : Fin 2 → Bool) = 2 ∧
        Cslib.BitString.weight (![true, false] : Fin 2 → Bool) = 1 ∧
        Cslib.BitString.weight (![false, true] : Fin 2 → Bool) = 1 ∧
        Cslib.BitString.weight (![false, false] : Fin 2 → Bool) = 0 := by decide
    simp only [hw.1, hw.2.1, hw.2.2.1, hw.2.2.2, P, PaperLib.BooleanCube.evalBitString_mul,
      PaperLib.BooleanCube.evalBitString_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Cslib.BitString.bitVal, Bool.false_eq_true, ite_true, ite_false,
      mul_one, mul_zero, hψ0, hψ1, Complex.I_sq]; ring
  have hnorm1I : ‖(1 + Complex.I : ℂ)‖ = Real.sqrt 2 := by
    rw [Complex.norm_def, Complex.normSq_apply]; norm_num
  rw [hexp, norm_div, Complex.norm_ofNat, hnorm1I]
  have hsq2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  field_simp; rw [Real.sq_sqrt (by norm_num)]

end ConcreteWitnesses

end PaperLib.BooleanFunction
