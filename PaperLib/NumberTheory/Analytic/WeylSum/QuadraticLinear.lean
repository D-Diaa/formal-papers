/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs

import Mathlib.NumberTheory.DiophantineApproximation.Basic
import PaperLib.NumberTheory.Analytic.WeylSum.Differencing

/-!
# Quadratic Exponential Sums with Uniform Linear Phase

This module develops quadratic Weyl exponential sums with an arbitrary linear phase shift over
general integer intervals,
$$S(M, L; \alpha, \beta) = \sum_{\ell = M}^{M + L - 1} e(\alpha \ell^2 + \beta \ell),$$
and proves uniform rational-approximation bounds in $(M, \beta)$ together with almost-everywhere
square-root cancellation estimates unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

- `CircleMethod.quadLinearExpSum`: quadratic Weyl sum $S(M, L; \alpha, \beta)$ over the integer
  block $[M, M + L)$.

## Main results

- `CircleMethod.quadLinearExpSum_def`, `CircleMethod.quadLinearExpSum_zero_len`,
  `CircleMethod.quadLinearExpSum_zero_freq`, `CircleMethod.norm_quadLinearExpSum_le`: basic
  unfolding, boundary evaluations, and trivial triangle-inequality bound.
- `CircleMethod.quadLinearExpSum_shift`, `CircleMethod.norm_quadLinearExpSum_shift`: translation
  invariance of the block start $M$ up to a unimodular factor and linear frequency shift.
- `CircleMethod.norm_quadLinearExpSum_sq_le`,
  `CircleMethod.norm_quadLinearExpSum_le_of_rat_approx`: single-step Weyl differencing and the
  uniform rational-approximation bound in $(M, \beta)$.
- `CircleMethod.ae_exists_balanced_rat_approx`: Lebesgue-almost-everywhere well-balanced dyadic
  rational approximations via Dirichlet's theorem and the first Borel--Cantelli lemma.
- `CircleMethod.ae_exists_quadLinearExpSum_bound`,
  `CircleMethod.ae_exists_quadLinearExpSum_bound_all_len`: Lebesgue-almost-everywhere uniform
  $L^{1/2 + \varepsilon}$ cancellation on a single full-measure set independent of $\varepsilon$.
- `CircleMethod.not_quadLinearExpSum_sqrt_bound_at_zero`: sharpness witness showing $\alpha = 0$
  fails any $O(L^{1/2 + \varepsilon})$ bound with $\varepsilon < 1/2$.

## References

- H. Weyl, *Über die Gleichverteilung von Zahlen mod. Eins*, Math. Ann. **77** (1916),
  `doi:10.1007/bf01475864`.
- R. C. Vaughan, *The Hardy--Littlewood Method*, Cambridge University Press, 1997,
  `doi:10.1017/cbo9780511470929`.

## Tags

Weyl sum, quadratic exponential sum, Diophantine approximation, Borel-Cantelli
-/

public section

namespace CircleMethod

/-! ### Definition and index-shift API -/

/-- Quadratic exponential sum with a linear phase shift over an integer block:
$S(M, L; \alpha, \beta) = \sum_{\ell = M}^{M + L - 1} e(\alpha \ell^2 + \beta \ell)$. -/
@[expose] noncomputable def quadLinearExpSum (M : ℤ) (L : ℕ) (α β : ℝ) : ℂ :=
  ∑ l ∈ Finset.Ico M (M + L), stdExp (α * (l : ℝ) ^ 2 + β * (l : ℝ))

/-- Definitional equality for `CircleMethod.quadLinearExpSum`. -/
theorem quadLinearExpSum_def (M : ℤ) (L : ℕ) (α β : ℝ) :
    quadLinearExpSum M L α β =
      ∑ l ∈ Finset.Ico M (M + L), stdExp (α * (l : ℝ) ^ 2 + β * (l : ℝ)) := by rfl

/-- Over an empty block ($L = 0$), `CircleMethod.quadLinearExpSum` vanishes. -/
@[simp, grind =]
theorem quadLinearExpSum_zero_len (M : ℤ) (α β : ℝ) : quadLinearExpSum M 0 α β = 0 := by
  simp [quadLinearExpSum_def]

/-- At zero frequencies $\alpha = \beta = 0$, `CircleMethod.quadLinearExpSum` equals the block
length $L$. -/
@[simp, grind =]
theorem quadLinearExpSum_zero_freq (M : ℤ) (L : ℕ) : quadLinearExpSum M L 0 0 = L := by
  simp [quadLinearExpSum_def]

/-- Trivial triangle-inequality bound $|S(M, L; \alpha, \beta)| \le L$. -/
theorem norm_quadLinearExpSum_le (M : ℤ) (L : ℕ) (α β : ℝ) :
    ‖quadLinearExpSum M L α β‖ ≤ L := by
  rw [quadLinearExpSum_def]
  exact (norm_sum_le _ _).trans (by simp)

/-- Index-shift identity: translating the summation block $[M, M + L)$ by $k \in \mathbb{Z}$
factors out the unimodular constant $e(\alpha k^2 + \beta k)$ and shifts the linear frequency
by $2 \alpha k$. -/
theorem quadLinearExpSum_shift (M k : ℤ) (L : ℕ) (α β : ℝ) :
    quadLinearExpSum (M + k) L α β =
      stdExp (α * (k : ℝ) ^ 2 + β * (k : ℝ)) * quadLinearExpSum M L α (β + 2 * α * k) := by
  rw [quadLinearExpSum_def, quadLinearExpSum_def, Finset.mul_sum]
  refine Finset.sum_nbij (fun l ↦ l - k)
    (fun l hl ↦ by rw [Finset.mem_Ico] at hl ⊢; omega)
    (fun l₁ _ l₂ _ h ↦ by dsimp only at h; omega)
    (fun m hm ↦ by
      rw [Set.mem_image]; rw [Finset.mem_coe, Finset.mem_Ico] at hm
      exact ⟨m + k, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), by omega⟩)
    (fun l _ ↦ by rw [← stdExp_add]; congr 1; push_cast; ring)

/-- Norm invariance under translation of the summation block: shifting $[M, M + L)$ to $[0, L)$
preserves the modulus at the shifted linear frequency $\beta + 2 \alpha M$. -/
theorem norm_quadLinearExpSum_shift (M : ℤ) (L : ℕ) (α β : ℝ) :
    ‖quadLinearExpSum M L α β‖ = ‖quadLinearExpSum 0 L α (β + 2 * α * M)‖ := by
  have h := quadLinearExpSum_shift 0 M L α β
  rw [zero_add] at h
  rw [h, norm_mul, norm_stdExp, one_mul]

/-! ### Weyl squaring and uniform rational-approximation bound -/

private lemma shiftedInter_Icc_one_eq_Ioc (L : ℕ) (h₀ : ℤ) :
    shiftedInter (Finset.Icc 1 (L : ℤ)) (fun _ : Fin 1 ↦ h₀) =
      Finset.Ioc (max 0 (-h₀)) (min (L : ℤ) ((L : ℤ) - h₀)) := by
  ext m
  simp only [mem_shiftedInter_iff, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Finset.mem_Icc, Finset.mem_Ioc, max_lt_iff, le_min_iff]
  constructor
  · intro hall
    have h0 := hall (fun _ ↦ false); have h1 := hall (fun _ ↦ true)
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at h0; simp only [↓reduceIte] at h1
    omega
  · intro ⟨⟨_, _⟩, ⟨_, _⟩⟩ ε; cases ε 0 <;> simp <;> omega

private lemma sum_Ioo_neg_self {α : Type*} [AddCommMonoid α] (L : ℕ) (hL : 1 ≤ L) (f : ℤ → α) :
    ∑ h₀ ∈ Finset.Ioo (-(L : ℤ)) L, f h₀ =
      f 0 + ∑ h ∈ Finset.Icc 1 (L - 1), (f (h : ℤ) + f (-(h : ℤ))) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hL
  induction n with
  | zero =>
    have h0 : Finset.Ioo (-1 : ℤ) 1 = {0} := by
      ext x; simp only [Finset.mem_Ioo, Finset.mem_singleton]; omega
    simp [h0]
  | succ n ih =>
    set m : ℕ := 1 + n
    have hioo : Finset.Ioo (-((m + 1 : ℕ) : ℤ)) (m + 1 : ℕ) =
        insert (m : ℤ) (insert (-(m : ℤ)) (Finset.Ioo (-(m : ℤ)) m)) := by
      ext x; simp only [Finset.mem_Ioo, Finset.mem_insert]; omega
    have hicc : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h1 : (m : ℤ) ∉ insert (-(m : ℤ)) (Finset.Ioo (-(m : ℤ)) m) := by
      simp only [Finset.mem_insert, Finset.mem_Ioo]; omega
    have h2 : -(m : ℤ) ∉ Finset.Ioo (-(m : ℤ)) m := by simp only [Finset.mem_Ioo]; omega
    have h3 : m ∉ Finset.Icc 1 (m - 1) := by simp only [Finset.mem_Icc]; omega
    rw [show 1 + (n + 1) = m + 1 by omega, hioo, Finset.sum_insert h1, Finset.sum_insert h2,
      ih (by omega), Nat.add_sub_cancel, hicc, Finset.sum_insert h3]
    abel

private lemma norm_sum_shiftedInter_quad_le {L : ℕ} {h₀ : ℤ} (hh₀ : h₀ ∈ Finset.Ioo (-(L : ℤ)) L)
    (α β : ℝ) :
    ‖∑ m ∈ shiftedInter (Finset.Icc 1 (L : ℤ)) (fun _ : Fin 1 ↦ h₀),
        stdExp (fwdDiff h₀ (fun l : ℤ ↦ α * (l : ℝ) ^ 2 + β * (l : ℝ)) m)‖ ≤
      Real.expSumCap (L : ℝ) (2 * α * (h₀ : ℝ)) := by
  rw [Finset.mem_Ioo] at hh₀; rw [shiftedInter_Icc_one_eq_Ioc]
  set A : ℤ := max 0 (-h₀); set B : ℤ := min (L : ℤ) ((L : ℤ) - h₀)
  have hAB : A ≤ B := by dsimp [A, B]; omega
  have hBA_le : ((B - A : ℤ) : ℝ) ≤ (L : ℝ) := by
    exact_mod_cast (show B - A ≤ (L : ℤ) by dsimp [A, B]; omega)
  have hfac : ∑ m ∈ Finset.Ioc A B,
      stdExp (fwdDiff h₀ (fun l : ℤ ↦ α * (l : ℝ) ^ 2 + β * (l : ℝ)) m) =
      stdExp (α * (h₀ : ℝ) ^ 2 + β * (h₀ : ℝ)) *
        ∑ m ∈ Finset.Ioc A B, stdExp ((m : ℝ) * (2 * α * (h₀ : ℝ))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [fwdDiff_apply, ← stdExp_add]; congr 1; push_cast; ring
  rw [hfac, norm_mul, norm_stdExp, one_mul]
  exact (norm_sum_Ioc_stdExp_le_expSumCap hAB (2 * α * (h₀ : ℝ))).trans
    (Real.expSumCap_mono_left hBA_le _)

/-- Single-step Weyl differencing bound for quadratic exponential sums with linear phase:
$|S(M, L; \alpha, \beta)|^2 \le L + 2 \sum_{h = 1}^{L - 1} \kappa(L, 2 \alpha h)$,
uniformly in $M \in \mathbb{Z}$ and $\beta \in \mathbb{R}$. -/
theorem norm_quadLinearExpSum_sq_le (M : ℤ) (L : ℕ) (α β : ℝ) :
    ‖quadLinearExpSum M L α β‖ ^ 2 ≤
      (L : ℝ) + 2 * ∑ h ∈ Finset.Icc 1 (L - 1), Real.expSumCap (L : ℝ) (2 * α * (h : ℝ)) := by
  by_cases hL : L = 0
  · subst hL; simp
  have hL1 : 1 ≤ L := Nat.pos_of_ne_zero hL
  -- Step 1: shift `[M, M + L)` to `[1, L]` and apply 1-step Weyl differencing.
  set β' : ℝ := β + 2 * α * ((M - 1 : ℤ) : ℝ)
  set Φ : ℤ → ℝ := fun l ↦ α * (l : ℝ) ^ 2 + β' * (l : ℝ)
  have hnorm_eq : ‖quadLinearExpSum M L α β‖ = ‖phaseExpSum Φ (Finset.Icc 1 (L : ℤ))‖ := by
    have hsh := quadLinearExpSum_shift 1 (M - 1) L α β
    rw [show (1 : ℤ) + (M - 1) = M by omega] at hsh
    rw [hsh, norm_mul, norm_stdExp, one_mul, quadLinearExpSum_def, phaseExpSum_def]
    congr 1; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext l; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  rw [hnorm_eq]
  have hwd := weyl_differencing_bound (P := L) (j := 1) le_rfl (Finset.Subset.refl _) Φ
  simp only [pow_one, Nat.sub_self, pow_zero, one_mul] at hwd
  -- Step 2: collapse `Fin 1 → ℤ` to `ℤ` and fold opposite shifts `±h`.
  have hsum_eq :
      (∑ h ∈ Fintype.piFinset (fun _ : Fin 1 ↦ Finset.Ioo (-(L : ℤ)) L),
        ∑ m ∈ shiftedInter (Finset.Icc 1 (L : ℤ)) h, stdExp (iterFwdDiff h Φ m)) =
      ∑ h₀ ∈ Finset.Ioo (-(L : ℤ)) L,
        ∑ m ∈ shiftedInter (Finset.Icc 1 (L : ℤ)) (fun _ : Fin 1 ↦ h₀),
          stdExp (fwdDiff h₀ Φ m) := by
    refine Finset.sum_nbij (fun h ↦ h 0) (fun h hh ↦ (Fintype.mem_piFinset.mp hh) 0)
      (fun h₁ _ h₂ _ heq ↦ by ext i; rw [Subsingleton.elim i 0]; exact heq)
      (fun h₀ hh₀ ↦ ⟨fun _ ↦ h₀,
        Finset.mem_coe.mpr (Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_coe.mp hh₀), rfl⟩)
      (fun h _ ↦ ?_)
    have hfun : h = fun _ : Fin 1 ↦ h 0 := by ext i; rw [Subsingleton.elim i 0]
    conv_lhs => rw [hfun]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp [iterFwdDiff_succ, iterFwdDiff_zero]
  rw [hsum_eq, Complex.re_sum, sum_Ioo_neg_self L hL1] at hwd
  have hterm0 : (∑ m ∈ shiftedInter (Finset.Icc 1 (L : ℤ)) (fun _ : Fin 1 ↦ (0 : ℤ)),
      stdExp (fwdDiff 0 Φ m)).re = (L : ℝ) := by
    rw [shiftedInter_Icc_one_eq_Ioc]; simp [fwdDiff_apply]
  rw [hterm0] at hwd
  -- Step 3: bound each differenced linear sum by `Real.expSumCap`.
  refine hwd.trans (add_le_add le_rfl ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun h hh ↦ ?_
  rw [Finset.mem_Icc] at hh
  have hpos := (Complex.re_le_norm _).trans
    (norm_sum_shiftedInter_quad_le (L := L) (h₀ := (h : ℤ))
      (Finset.mem_Ioo.mpr ⟨by omega, by omega⟩) α β')
  have hneg := (Complex.re_le_norm _).trans
    (norm_sum_shiftedInter_quad_le (L := L) (h₀ := -(h : ℤ))
      (Finset.mem_Ioo.mpr ⟨by omega, by omega⟩) α β')
  rw [Int.cast_neg, Int.cast_natCast, mul_neg, Real.expSumCap_neg_right] at hneg
  rw [Int.cast_natCast] at hpos
  linarith

/-- Uniform quadratic Weyl bound under a rational approximation $|\alpha - a/q| \le q^{-2}$
with $\gcd(a, q) = 1$:
$$|S(M, L; \alpha, \beta)| \le 8 \Bigl(\frac{L}{\sqrt{q}} + \sqrt{L(1 + \log q)}
  + \sqrt{q(1 + \log q)}\Bigr),$$
uniformly in the starting index $M \in \mathbb{Z}$ and linear shift $\beta \in \mathbb{R}$. -/
theorem norm_quadLinearExpSum_le_of_rat_approx {q : ℕ} {a : ℤ} {α : ℝ}
    (hq : 1 ≤ q) (hcop : IsCoprime a (q : ℤ)) (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (M : ℤ) (L : ℕ) (β : ℝ) :
    ‖quadLinearExpSum M L α β‖ ≤
      8 * ((L : ℝ) / Real.sqrt q + Real.sqrt ((L : ℝ) * (1 + Real.log q)) +
        Real.sqrt ((q : ℝ) * (1 + Real.log q))) := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hlog_nonneg : 0 ≤ Real.log q := Real.log_nonneg (Nat.one_le_cast.mpr hq)
  set A : ℝ := (L : ℝ) / Real.sqrt q
  set B : ℝ := Real.sqrt ((L : ℝ) * (1 + Real.log q))
  set D : ℝ := Real.sqrt ((q : ℝ) * (1 + Real.log q))
  have hA : 0 ≤ A := by positivity
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  by_cases hL : L = 0
  · subst hL; simp only [quadLinearExpSum_zero_len, norm_zero]; positivity
  have hL_pos : 1 ≤ L := Nat.pos_of_ne_zero hL
  -- Step 1: inject `h ↦ 2 * h` into `[1, 2L]` and apply the reciprocal sum bound.
  have hcap_sum : ∑ h ∈ Finset.Icc 1 (L - 1), Real.expSumCap (L : ℝ) (2 * α * (h : ℝ)) ≤
      ∑ m ∈ Finset.Icc 1 (2 * L), Real.expSumCap (L : ℝ) ((m : ℝ) * α) := by
    have himg : ∑ h ∈ Finset.Icc 1 (L - 1), Real.expSumCap (L : ℝ) (2 * α * (h : ℝ)) =
        ∑ m ∈ (Finset.Icc 1 (L - 1)).image (fun h : ℕ ↦ 2 * h),
          Real.expSumCap (L : ℝ) ((m : ℝ) * α) := by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ Nat.mul_left_cancel two_pos h)]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      congr 1; push_cast; ring
    rw [himg]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ ?_)
      (fun m _ _ ↦ Real.expSumCap_nonneg (Nat.cast_nonneg L) _)
    rcases Finset.mem_image.mp hm with ⟨h, hh, rfl⟩
    rw [Finset.mem_Icc] at hh ⊢; omega
  have hrec := sum_Icc_expSumCap_const_le (M := 2 * L) (Y := (L : ℝ)) hq (by omega)
    (Nat.cast_nonneg L) hcop hα
  -- Step 2: combine with `norm_quadLinearExpSum_sq_le` and take square roots.
  have hsq : ‖quadLinearExpSum M L α β‖ ^ 2 ≤ (8 * (A + B + D)) ^ 2 := by
    have h1 := norm_quadLinearExpSum_sq_le M L α β
    have hA2 : A ^ 2 = (L : ℝ) ^ 2 / q := by rw [div_pow, Real.sq_sqrt hq_pos.le]
    have hB2 : B ^ 2 = (L : ℝ) * (1 + Real.log q) := Real.sq_sqrt (by positivity)
    have hD2 : D ^ 2 = (q : ℝ) * (1 + Real.log q) := Real.sq_sqrt (by positivity)
    have hexpand :
        (L : ℝ) + 2 * ((3 * ((2 * L : ℕ) : ℝ) / q + 1) *
          (2 * (L : ℝ) + 4 * q * (1 + Real.log q))) =
        24 * A ^ 2 + 5 * (L : ℝ) + 48 * B ^ 2 + 8 * D ^ 2 := by
      rw [hA2, hB2, hD2]; push_cast; field_simp [hq_pos.ne']; ring
    have hL_le : (L : ℝ) ≤ B ^ 2 := by rw [hB2]; nlinarith [Nat.cast_nonneg (α := ℝ) L]
    have hsum_sq : 24 * A ^ 2 + 53 * B ^ 2 + 8 * D ^ 2 ≤ (8 * (A + B + D)) ^ 2 := by
      nlinarith [mul_nonneg hA hB, mul_nonneg hA hD, mul_nonneg hB hD]
    linarith [h1, hcap_sum, hrec]
  nlinarith [norm_nonneg (quadLinearExpSum M L α β)]

/-! ### Almost-everywhere Diophantine approximation and uniform cancellation -/

private lemma dirichlet_rat_approx (α : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    ∃ (a : ℤ) (q : ℕ), 1 ≤ q ∧ q ≤ N ∧ IsCoprime a (q : ℤ) ∧
      |α - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * (N : ℝ)) := by
  obtain ⟨r, hr_approx, hr_den⟩ := Real.exists_rat_abs_sub_le_and_den_le α hN
  refine ⟨r.num, r.den, r.pos, hr_den,
    Int.isCoprime_iff_nat_coprime.mpr (Int.natAbs_natCast r.den ▸ r.reduced), ?_⟩
  rw [show ((r.num : ℝ) / (r.den : ℝ)) = (r : ℝ) by exact_mod_cast Rat.num_div_den r]
  refine hr_approx.trans (one_div_le_one_div_of_le (by positivity) ?_)
  have hden_pos : (0 : ℝ) < r.den := Nat.cast_pos.mpr r.pos
  nlinarith

private lemma unit_inter_small_den_subset (k : ℤ) {N : ℕ} (hN : 1 ≤ N) (ε : ℝ) :
    Set.Icc (k : ℝ) ((k : ℝ) + 1) ∩
      {α : ℝ | ∃ (a : ℤ) (q : ℕ), 1 ≤ q ∧ (q : ℝ) < (N : ℝ) ^ (1 - ε) ∧
        |α - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * (N : ℝ))} ⊆
      ⋃ q ∈ Finset.Icc 1 ⌊(N : ℝ) ^ (1 - ε)⌋₊,
        ⋃ a ∈ Finset.Icc (k * (q : ℤ) - 1) ((k + 1) * (q : ℤ) + 1),
          Set.Icc ((a : ℝ) / q - 1 / ((q : ℝ) * N)) ((a : ℝ) / q + 1 / ((q : ℝ) * N)) := by
  intro α ⟨hαI, a, q, hq1, hq_lt, happrox⟩
  rw [Set.mem_Icc] at hαI; rw [Set.mem_iUnion₂]
  refine ⟨q, Finset.mem_Icc.mpr ⟨hq1, Nat.le_floor hq_lt.le⟩, ?_⟩
  rw [Set.mem_iUnion₂]
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq1
  have hrad_le : 1 / ((q : ℝ) * N) ≤ 1 / (q : ℝ) :=
    one_div_le_one_div_of_le hq_pos (by nlinarith [show (1 : ℝ) ≤ N by exact_mod_cast hN])
  have habs := abs_le.mp happrox
  have ha_lo : k * (q : ℤ) - 1 ≤ a := by
    have hmul : ((k : ℝ) - 1 / (q : ℝ)) * q ≤ (a : ℝ) := (le_div_iff₀ hq_pos).mp (by linarith)
    rw [sub_mul, one_div_mul_cancel hq_pos.ne'] at hmul
    exact_mod_cast hmul
  have ha_hi : a ≤ (k + 1) * (q : ℤ) + 1 := by
    have hmul : (a : ℝ) ≤ ((k : ℝ) + 1 + 1 / (q : ℝ)) * q := (div_le_iff₀ hq_pos).mp (by linarith)
    rw [add_mul, one_div_mul_cancel hq_pos.ne'] at hmul
    exact_mod_cast (show (a : ℝ) ≤ (((k + 1) * (q : ℤ) + 1 : ℤ) : ℝ) by push_cast; linarith)
  exact ⟨a, Finset.mem_Icc.mpr ⟨ha_lo, ha_hi⟩, Set.mem_Icc.mpr ⟨by linarith, by linarith⟩⟩

private lemma volume_unit_inter_small_den_le (k : ℤ) (j : ℕ) {ε : ℝ} :
    MeasureTheory.volume (Set.Icc (k : ℝ) ((k : ℝ) + 1) ∩
      {α : ℝ | ∃ (a : ℤ) (q : ℕ), 1 ≤ q ∧ (q : ℝ) < ((2 ^ j : ℕ) : ℝ) ^ (1 - ε) ∧
        |α - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * ((2 ^ j : ℕ) : ℝ))}) ≤
      ENNReal.ofReal (8 * ((2 : ℝ) ^ (-ε)) ^ j) := by
  set N : ℕ := 2 ^ j
  have hN_pos : 1 ≤ N := Nat.one_le_two_pow
  have hNR_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  set Q : ℕ := ⌊(N : ℝ) ^ (1 - ε)⌋₊
  -- Step 1: cover `[k, k + 1] ∩ B_j` by finite unions of small-denominator intervals.
  refine (MeasureTheory.measure_mono (unit_inter_small_den_subset k hN_pos ε)).trans ?_
  refine (MeasureTheory.measure_biUnion_finset_le _ _).trans ?_
  -- Step 2: bound the inner union over numerators `a` for each denominator `q`.
  have hterm : ∀ q ∈ Finset.Icc 1 Q,
      MeasureTheory.volume (⋃ a ∈ Finset.Icc (k * (q : ℤ) - 1) ((k + 1) * (q : ℤ) + 1),
          Set.Icc ((a : ℝ) / q - 1 / ((q : ℝ) * N)) ((a : ℝ) / q + 1 / ((q : ℝ) * N))) ≤
        ENNReal.ofReal (8 / (N : ℝ)) := by
    intro q hq
    rw [Finset.mem_Icc] at hq
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq.1
    refine (MeasureTheory.measure_biUnion_finset_le _ _).trans ?_
    have hvol : ∀ a ∈ Finset.Icc (k * (q : ℤ) - 1) ((k + 1) * (q : ℤ) + 1),
        MeasureTheory.volume (Set.Icc ((a : ℝ) / q - 1 / ((q : ℝ) * N))
          ((a : ℝ) / q + 1 / ((q : ℝ) * N))) = ENNReal.ofReal (2 / ((q : ℝ) * N)) := fun a _ ↦ by
      rw [Real.volume_Icc]; exact congrArg ENNReal.ofReal (by ring)
    rw [Finset.sum_congr rfl hvol, Finset.sum_const, nsmul_eq_mul, Int.card_Icc]
    rw [show (k + 1) * (q : ℤ) + 1 + 1 - (k * (q : ℤ) - 1) = ((q + 3 : ℕ) : ℤ) by push_cast; ring]
    rw [Int.toNat_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hq3 : ((q + 3 : ℕ) : ℝ) ≤ 4 * (q : ℝ) := by exact_mod_cast (show q + 3 ≤ 4 * q by omega)
    calc ((q + 3 : ℕ) : ℝ) * (2 / ((q : ℝ) * N))
        ≤ (4 * (q : ℝ)) * (2 / ((q : ℝ) * N)) := mul_le_mul_of_nonneg_right hq3 (by positivity)
      _ = 8 / (N : ℝ) := by field_simp [hq_pos.ne', hNR_pos.ne']; ring
  -- Step 3: sum over `1 ≤ q ≤ Q` and express `N ^ (-ε)` as `((2 : ℝ) ^ (-ε)) ^ j`.
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hQ_le : (Q : ℝ) ≤ (N : ℝ) ^ (1 - ε) := Nat.floor_le (by positivity)
  calc (Q : ℝ) * (8 / (N : ℝ))
      ≤ (N : ℝ) ^ (1 - ε) * (8 / (N : ℝ)) := mul_le_mul_of_nonneg_right hQ_le (by positivity)
    _ = 8 * ((N : ℝ) ^ (1 - ε) / (N : ℝ)) := by ring
    _ = 8 * (N : ℝ) ^ (-ε) := by
        congr 1
        rw [Real.rpow_sub hNR_pos, Real.rpow_one, Real.rpow_neg hNR_pos.le]
        field_simp [hNR_pos.ne']
    _ = 8 * ((2 : ℝ) ^ (-ε)) ^ j := by
        congr 1
        have hN_cast : (N : ℝ) = (2 : ℝ) ^ j := by dsimp [N]; push_cast; rfl
        rw [hN_cast, ← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2),
          mul_comm (j : ℝ) (-ε), Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2), Real.rpow_natCast]

/-- Almost-everywhere well-balanced Diophantine rational approximation along dyadic scales:
for every $\varepsilon > 0$ and Lebesgue-almost every $\alpha \in \mathbb{R}$, for all sufficiently
large $j \in \mathbb{N}$ there exist $a \in \mathbb{Z}$ and $q \in \mathbb{N}$ with
$\gcd(a, q) = 1$, $(2^j)^{1 - \varepsilon} \le q \le 2^j$, and
$|\alpha - a/q| \le (q \cdot 2^j)^{-1}$. -/
theorem ae_exists_balanced_rat_approx {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ α ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ),
      ∀ᶠ j in Filter.atTop,
        ∃ (a : ℤ) (q : ℕ), 1 ≤ q ∧ q ≤ 2 ^ j ∧ IsCoprime a (q : ℤ) ∧
          ((2 ^ j : ℕ) : ℝ) ^ (1 - ε) ≤ (q : ℝ) ∧
          |α - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * ((2 ^ j : ℕ) : ℝ)) := by
  let B : ℕ → Set ℝ := fun j ↦
    {α : ℝ | ∃ (a : ℤ) (q : ℕ), 1 ≤ q ∧ (q : ℝ) < ((2 ^ j : ℕ) : ℝ) ^ (1 - ε) ∧
      |α - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * ((2 ^ j : ℕ) : ℝ))}
  have hsumm : Summable (fun j : ℕ ↦ 8 * ((2 : ℝ) ^ (-ε)) ^ j) :=
    (summable_geometric_of_lt_one (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hε))).mul_left 8
  have htsum_ne_top : ∀ k : ℤ,
      (∑' j : ℕ, MeasureTheory.volume (Set.Icc (k : ℝ) ((k : ℝ) + 1) ∩ B j)) ≠ ⊤ := fun k ↦ by
    have hle : (∑' j : ℕ, MeasureTheory.volume (Set.Icc (k : ℝ) ((k : ℝ) + 1) ∩ B j)) ≤
        ∑' j : ℕ, ENNReal.ofReal (8 * ((2 : ℝ) ^ (-ε)) ^ j) :=
      tsum_le_tsum (fun j ↦ volume_unit_inter_small_den_le k j)
    refine ne_top_of_le_ne_top ?_ hle
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by positivity) hsumm]
    exact ENNReal.ofReal_ne_top
  have hae_all : ∀ᵐ α ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ),
      ∀ k : ℤ, ∀ᶠ j in Filter.atTop, α ∉ Set.Icc (k : ℝ) ((k : ℝ) + 1) ∩ B j :=
    MeasureTheory.ae_all_iff.mpr fun k ↦ MeasureTheory.ae_eventually_notMem (htsum_ne_top k)
  filter_upwards [hae_all] with α hα
  have hmem : α ∈ Set.Icc ((⌊α⌋ : ℤ) : ℝ) (((⌊α⌋ : ℤ) : ℝ) + 1) :=
    ⟨Int.floor_le α, (Int.lt_floor_add_one α).le⟩
  filter_upwards [hα ⌊α⌋] with j hj
  obtain ⟨a, q, hq1, hq_le, hcop, happrox⟩ := dirichlet_rat_approx α (2 ^ j) Nat.one_le_two_pow
  refine ⟨a, q, hq1, hq_le, hcop, ?_, happrox⟩
  by_contra! hlt
  exact hj ⟨hmem, a, q, hq1, hlt, happrox⟩

private lemma sqrt_one_add_log_le {ε x : ℝ} (hε : 0 < ε) (hx : 1 ≤ x) :
    Real.sqrt (1 + Real.log x) ≤ Real.sqrt (1 + (2 * ε)⁻¹) * x ^ ε := by
  have hx_pos : 0 < x := zero_lt_one.trans_le hx
  have hlog : Real.log x ≤ (2 * ε)⁻¹ * x ^ (2 * ε) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos (2 * ε))
    rw [Real.log_rpow hx_pos] at h1
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity : 0 < 2 * ε)]
    linarith
  have h1_le : 1 ≤ x ^ (2 * ε) := Real.one_le_rpow hx (by positivity)
  calc Real.sqrt (1 + Real.log x)
      ≤ Real.sqrt ((1 + (2 * ε)⁻¹) * x ^ (2 * ε)) := Real.sqrt_le_sqrt (by nlinarith)
    _ = Real.sqrt (1 + (2 * ε)⁻¹) * Real.sqrt (x ^ (2 * ε)) := Real.sqrt_mul (by positivity) _
    _ = Real.sqrt (1 + (2 * ε)⁻¹) * x ^ ε := by
        congr 1
        rw [show (2 * ε : ℝ) = ε + ε by ring, Real.rpow_add hx_pos,
          Real.sqrt_mul_self (by positivity)]

/-- Almost-everywhere uniform quadratic Weyl cancellation at dyadic scales: for Lebesgue-almost
every $\alpha \in \mathbb{R}$ (on a single full-measure set independent of $\varepsilon$), for
every $\varepsilon > 0$ there exists $C > 0$ such that for all $j \in \mathbb{N}$, all
$M \in \mathbb{Z}$, all $L \le 2^j$, and all $\beta \in \mathbb{R}$,
$|S(M, L; \alpha, \beta)| \le C (2^j)^{1/2 + \varepsilon}$. -/
theorem ae_exists_quadLinearExpSum_bound :
    ∀ᵐ α ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ),
      ∀ ε > 0, ∃ C > 0,
        ∀ (j : ℕ) (M : ℤ) (L : ℕ), L ≤ 2 ^ j → ∀ (β : ℝ),
          ‖quadLinearExpSum M L α β‖ ≤ C * ((2 ^ j : ℕ) : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
  -- Step 1: intersect the full-measure sets of `ae_exists_balanced_rat_approx` at `1 / (k + 1)`.
  have hae_k : ∀ᵐ α ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ),
      ∀ k : ℕ, ∀ᶠ j in Filter.atTop,
        ∃ (a : ℤ) (q : ℕ), 1 ≤ q ∧ q ≤ 2 ^ j ∧ IsCoprime a (q : ℤ) ∧
          ((2 ^ j : ℕ) : ℝ) ^ (1 - (1 : ℝ) / ((k : ℝ) + 1)) ≤ (q : ℝ) ∧
          |α - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * ((2 ^ j : ℕ) : ℝ)) :=
    MeasureTheory.ae_all_iff.mpr fun k ↦
      ae_exists_balanced_rat_approx (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))
  filter_upwards [hae_k] with α hα ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  set δ : ℝ := 1 / ((k : ℝ) + 1)
  have hδ_le : δ ≤ ε := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
    nlinarith [(div_lt_iff₀ hε).mp hk]
  obtain ⟨J₀, hJ₀⟩ := Filter.eventually_atTop.mp (hα k)
  set K : ℝ := Real.sqrt (1 + (2 * ε)⁻¹)
  set C : ℝ := max (8 * (1 + 2 * K)) ((2 ^ J₀ : ℕ) : ℝ)
  refine ⟨C, lt_of_lt_of_le (by positivity : (0 : ℝ) < 8 * (1 + 2 * K)) (le_max_left _ _), ?_⟩
  intro j M L hL β
  set N : ℝ := ((2 ^ j : ℕ) : ℝ)
  have hN1 : 1 ≤ N := Nat.one_le_cast.mpr Nat.one_le_two_pow
  have hN_pos : 0 < N := zero_lt_one.trans_le hN1
  have hL_le : (L : ℝ) ≤ N := Nat.cast_le.mpr hL
  by_cases hj : j < J₀
  · -- Step 2: cover finitely many small scales `j < J₀` by the trivial bound `L ≤ 2 ^ J₀`.
    have hN_le_J0 : N ≤ ((2 ^ J₀ : ℕ) : ℝ) :=
      Nat.cast_le.mpr (Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hj.le)
    have hpow1 : 1 ≤ N ^ ((1 : ℝ) / 2 + ε) := Real.one_le_rpow hN1 (by positivity)
    calc ‖quadLinearExpSum M L α β‖
        ≤ (L : ℝ) := norm_quadLinearExpSum_le M L α β
      _ ≤ C := hL_le.trans (hN_le_J0.trans (le_max_right _ _))
      _ ≤ C * N ^ ((1 : ℝ) / 2 + ε) := le_mul_of_one_le_right (by positivity) hpow1
  · -- Step 3: apply `norm_quadLinearExpSum_le_of_rat_approx` for `j ≥ J₀`.
    push Not at hj
    obtain ⟨a, q, hq1, hq_le, hcop, hq_lo, happrox⟩ := hJ₀ j hj
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq1
    have hq_leR : (q : ℝ) ≤ N := Nat.cast_le.mpr hq_le
    have happrox2 : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 :=
      happrox.trans (one_div_le_one_div_of_le (by positivity)
        (by rw [sq]; exact mul_le_mul_of_nonneg_left hq_leR hq_pos.le))
    have hweyl := norm_quadLinearExpSum_le_of_rat_approx hq1 hcop happrox2 M L β
    have hterm1 : (L : ℝ) / Real.sqrt q ≤ N ^ ((1 : ℝ) / 2 + ε) := by
      have hsqrt_lo : N ^ ((1 - δ) / 2) ≤ Real.sqrt q := by
        rw [Real.sqrt_eq_rpow]
        calc N ^ ((1 - δ) / 2)
            = (N ^ (1 - δ)) ^ ((1 : ℝ) / 2) := by rw [← Real.rpow_mul hN_pos.le]; congr 1; ring
          _ ≤ (q : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (by positivity) hq_lo (by positivity)
      calc (L : ℝ) / Real.sqrt q
          ≤ N / N ^ ((1 - δ) / 2) :=
            div_le_div₀ hN_pos.le hL_le (Real.rpow_pos_of_pos hN_pos _) hsqrt_lo
        _ = N ^ (1 - (1 - δ) / 2) := by rw [Real.rpow_sub hN_pos, Real.rpow_one]
        _ ≤ N ^ ((1 : ℝ) / 2 + ε) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have hlog_le : 1 + Real.log q ≤ 1 + Real.log N := by linarith [Real.log_le_log hq_pos hq_leR]
    have hlog_q : 0 ≤ 1 + Real.log q := by linarith [Real.log_nonneg (Nat.one_le_cast.mpr hq1)]
    have hsqrt_N : Real.sqrt (N * (1 + Real.log N)) ≤ K * N ^ ((1 : ℝ) / 2 + ε) := by
      rw [Real.sqrt_mul hN_pos.le, Real.sqrt_eq_rpow]
      calc N ^ ((1 : ℝ) / 2) * Real.sqrt (1 + Real.log N)
          ≤ N ^ ((1 : ℝ) / 2) * (K * N ^ ε) :=
            mul_le_mul_of_nonneg_left (sqrt_one_add_log_le hε hN1) (by positivity)
        _ = K * N ^ ((1 : ℝ) / 2 + ε) := by rw [Real.rpow_add hN_pos]; ring
    have hterm2 : Real.sqrt ((L : ℝ) * (1 + Real.log q)) ≤ K * N ^ ((1 : ℝ) / 2 + ε) :=
      (Real.sqrt_le_sqrt (mul_le_mul hL_le hlog_le hlog_q hN_pos.le)).trans hsqrt_N
    have hterm3 : Real.sqrt ((q : ℝ) * (1 + Real.log q)) ≤ K * N ^ ((1 : ℝ) / 2 + ε) :=
      (Real.sqrt_le_sqrt (mul_le_mul hq_leR hlog_le hlog_q hN_pos.le)).trans hsqrt_N
    calc ‖quadLinearExpSum M L α β‖
        ≤ 8 * (1 + 2 * K) * N ^ ((1 : ℝ) / 2 + ε) := by linarith
      _ ≤ C * N ^ ((1 : ℝ) / 2 + ε) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

/-- Almost-everywhere uniform quadratic Weyl cancellation for arbitrary block length $L$:
for Lebesgue-almost every $\alpha \in \mathbb{R}$, for every $\varepsilon > 0$ there exists $C > 0$
such that for all $M \in \mathbb{Z}$, all $L \in \mathbb{N}$, and all $\beta \in \mathbb{R}$,
$|S(M, L; \alpha, \beta)| \le C L^{1/2 + \varepsilon}$. -/
theorem ae_exists_quadLinearExpSum_bound_all_len :
    ∀ᵐ α ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ),
      ∀ ε > 0, ∃ C > 0,
        ∀ (M : ℤ) (L : ℕ) (β : ℝ),
          ‖quadLinearExpSum M L α β‖ ≤ C * (L : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
  filter_upwards [ae_exists_quadLinearExpSum_bound] with α hα ε hε
  obtain ⟨C, hC, hbound⟩ := hα ε hε
  refine ⟨C * (2 : ℝ) ^ ((1 : ℝ) / 2 + ε), by positivity, fun M L β ↦ ?_⟩
  by_cases hL : L = 0
  · subst hL
    simp only [quadLinearExpSum_zero_len, norm_zero, Nat.cast_zero]
    rw [Real.zero_rpow (by linarith), mul_zero]
  set j : ℕ := Nat.log 2 L + 1
  have hL_le : L ≤ 2 ^ j := (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) L).le
  have h2j_le : ((2 ^ j : ℕ) : ℝ) ≤ 2 * (L : ℝ) := by
    exact_mod_cast (show 2 ^ j ≤ 2 * L by
      dsimp [j]; rw [pow_succ']; exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hL))
  calc ‖quadLinearExpSum M L α β‖
      ≤ C * ((2 ^ j : ℕ) : ℝ) ^ ((1 : ℝ) / 2 + ε) := hbound j M L hL_le β
    _ ≤ C * (2 * (L : ℝ)) ^ ((1 : ℝ) / 2 + ε) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg _) h2j_le (by positivity)) hC.le
    _ = C * (2 : ℝ) ^ ((1 : ℝ) / 2 + ε) * (L : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
        rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg L), mul_assoc]

/-- Sharpness and non-vacuity witness: at the rational frequency $\alpha = 0$ (with $\beta = 0$),
$S(0, L; 0, 0) = L$, so no $O(L^{1/2 + \varepsilon})$ bound with $\varepsilon < 1/2$ can hold
uniformly in $L \in \mathbb{N}$. -/
theorem not_quadLinearExpSum_sqrt_bound_at_zero {ε : ℝ} (hε : ε < (1 : ℝ) / 2) (C : ℝ) :
    ¬ ∀ L : ℕ, ‖quadLinearExpSum 0 L 0 0‖ ≤ C * (L : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
  intro h
  set δ : ℝ := (1 : ℝ) / 2 - ε
  have hδ : 0 < δ := sub_pos.mpr hε
  set B : ℝ := max C 0 + 1
  have hB1 : 1 ≤ B := by linarith [le_max_right C 0]
  obtain ⟨L, hL⟩ := exists_nat_gt (B ^ (1 / δ))
  have hL_pos : (0 : ℝ) < L :=
    (zero_lt_one.trans_le (Real.one_le_rpow hB1 (by positivity))).trans hL
  have hbound := h L
  rw [quadLinearExpSum_zero_freq, Complex.norm_natCast] at hbound
  have hpow_gt : B < (L : ℝ) ^ δ := by
    have hlt := Real.rpow_lt_rpow (by positivity) hL hδ
    rwa [← Real.rpow_mul (zero_lt_one.trans_le hB1).le, one_div_mul_cancel hδ.ne',
      Real.rpow_one] at hlt
  have hsplit : (L : ℝ) = (L : ℝ) ^ δ * (L : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
    rw [← Real.rpow_add hL_pos, show δ + ((1 : ℝ) / 2 + ε) = 1 by dsimp [δ]; ring, Real.rpow_one]
  have hC_lt : C < (L : ℝ) ^ δ :=
    (lt_of_le_of_lt (le_max_left C 0) (by linarith : max C 0 < B)).trans hpow_gt
  have hlt_L : C * (L : ℝ) ^ ((1 : ℝ) / 2 + ε) < (L : ℝ) := by
    conv_rhs => rw [hsplit]
    exact mul_lt_mul_of_pos_right hC_lt (Real.rpow_pos_of_pos hL_pos _)
  linarith

end CircleMethod
