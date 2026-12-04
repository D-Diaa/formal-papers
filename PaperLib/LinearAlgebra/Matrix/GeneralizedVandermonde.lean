/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PaperLib.LinearAlgebra.Determinant.GeneralizedVandermonde

import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Instances.Matrix

/-!
# Exponential Kernel and Generalized Vandermonde Matrices

This module develops the real exponential-kernel and generalized Vandermonde theory over `ℝ`:
Rolle-based root bounds for finite real exponential and real-power sums, full nonsingularity
characterizations, linear independence of rows, columns, and power functions, strict positivity
of determinants and ordered minors via Vandermonde homotopy, integer-exponent specializations,
and concrete `Fin 2` hypothesis-sharpness counterexamples.

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.Matrix.expKernel`: the real exponential-kernel matrix `(exp (x i * y j))_{i, j}`.
* `PaperLib.Matrix.rpowVandermonde`: the real generalized Vandermonde matrix `(a i ^ p j)_{i, j}`.

## Main results

* `PaperLib.Real.eq_zero_of_forall_sum_exp_eq_zero`,
  `PaperLib.Real.card_lt_of_forall_sum_exp_eq_zero`, `PaperLib.Real.exists_mem_sum_exp_ne_zero`:
  Rolle root bounds and nonvanishing for finite real exponential sums.
* `PaperLib.Real.eq_zero_of_forall_sum_rpow_eq_zero`,
  `PaperLib.Real.eq_zero_of_forall_pos_sum_rpow_eq_zero`,
  `PaperLib.Real.card_lt_of_forall_sum_rpow_eq_zero`,
  `PaperLib.Real.card_lt_of_forall_pos_sum_rpow_eq_zero`: generalized Vandermonde power root
  bounds for positive bases and positive evaluation points.
* `PaperLib.Real.linearIndependent_exp`, `PaperLib.Real.linearIndependent_rpow`,
  `PaperLib.Real.linearIndependent_zpow`: `ℝ`-linear independence of distinct exponentials on `ℝ`
  and distinct real/integer powers on `Set.Ioi (0 : ℝ)`.
* `PaperLib.Matrix.det_expKernel_ne_zero`, `PaperLib.Matrix.det_expKernel_ne_zero_iff`,
  `PaperLib.Matrix.det_expKernel_eq_zero_iff`, `PaperLib.Matrix.isUnit_expKernel_iff`,
  `PaperLib.Matrix.linearIndependent_expKernel_rows_of_card_le`,
  `PaperLib.Matrix.linearIndependent_expKernel_cols_of_card_le`,
  `PaperLib.Matrix.linearIndependent_expKernel_rows`,
  `PaperLib.Matrix.linearIndependent_expKernel_cols`: nonsingularity and row/column linear
  independence for `PaperLib.Matrix.expKernel`.
* `PaperLib.Matrix.det_expKernel_pos`, `PaperLib.Matrix.det_expKernel_pos_of_strictAnti`,
  `PaperLib.Matrix.det_expKernel_submatrix_pos`: strict positivity of exponential-kernel
  determinants and all order-preserving square minors via Vandermonde homotopy.
* `PaperLib.Matrix.det_rpowVandermonde_ne_zero_iff`, `PaperLib.Matrix.det_rpowVandermonde_pos`,
  `PaperLib.Matrix.det_rpowVandermonde_submatrix_pos`, `PaperLib.Matrix.det_zpow_ne_zero_iff`,
  `PaperLib.Matrix.det_zpow_pos`, `PaperLib.Matrix.det_pow_ne_zero_iff`,
  `PaperLib.Matrix.det_pow_pos`: generalized Vandermonde nonsingularity, total positivity, and
  integer/natural specializations.
* `PaperLib.Matrix.det_rpowVandermonde_finTwo_neg_base_sharpness`,
  `PaperLib.Matrix.det_expKernel_finTwo_noninj_sharpness`,
  `PaperLib.Matrix.det_expKernel_finTwo_reversed_sharpness`: `Fin 2` hypothesis-sharpness
  counterexamples.

## References

* S. M. Fallat and C. R. Johnson, *Totally Nonnegative Matrices*, Princeton University Press, 2011,
  ISBN 978-0-691-12157-4, doi:10.23943/princeton/9780691121574.001.0001.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  ISBN 978-0-521-54823-6, doi:10.1017/cbo9781139020411.
* E. R. Heineman, "Generalized Vandermonde Determinants", *Trans. Amer. Math. Soc.* (1929),
  doi:10.1090/s0002-9947-1929-1501494-2.
* D. Kalman, "The Generalized Vandermonde Matrix", *Math. Mag.* (1984),
  doi:10.1080/0025570x.1984.11977069.
* J. W. Demmel and P. Koev, "The Accurate and Efficient Solution of a Totally Positive Generalized
  Vandermonde Linear System", *SIAM J. Matrix Anal. Appl.* (2005),
  doi:10.1137/s0895479804440335.

## Tags

exponential kernel, generalized Vandermonde matrix, total positivity, Rolle's theorem
-/

public section

open scoped Matrix

namespace PaperLib

/-! ### 1. Exponential sums, power sums, and functional linear independence -/

namespace Real

section ExpSumRootBound

private lemma sum_exp_shift_eq {ι : Type*} [DecidableEq ι] (j₀ : ι) {s' : Finset ι}
    (hj₀ : j₀ ∉ s') (α c : ι → ℝ) (x : ℝ) :
    c j₀ + ∑ j ∈ s', c j * Real.exp ((α j - α j₀) * x) =
      Real.exp (-α j₀ * x) * ∑ j ∈ insert j₀ s', c j * Real.exp (α j * x) := by
  rw [Finset.sum_insert hj₀, mul_add, Finset.mul_sum]
  have h0 : Real.exp (-α j₀ * x) * (c j₀ * Real.exp (α j₀ * x)) = c j₀ := by
    rw [mul_left_comm, ← Real.exp_add]
    simp
  rw [h0]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_left_comm, ← Real.exp_add]
  congr 2
  ring

private lemma hasDerivAt_sum_exp_shift {ι : Type*} (j₀ : ι) (s' : Finset ι) (α c : ι → ℝ)
    (x : ℝ) :
    HasDerivAt (fun y ↦ c j₀ + ∑ j ∈ s', c j * Real.exp ((α j - α j₀) * y))
      (∑ j ∈ s', (c j * (α j - α j₀)) * Real.exp ((α j - α j₀) * x)) x := by
  have hsum_deriv : HasDerivAt
      (fun y ↦ ∑ j ∈ s', c j * Real.exp ((α j - α j₀) * y))
      (∑ j ∈ s', (c j * (α j - α j₀)) * Real.exp ((α j - α j₀) * x)) x := by
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    have hlin : HasDerivAt (fun y ↦ (α j - α j₀) * y) (α j - α j₀) x := by
      simpa using (hasDerivAt_id x).const_mul (α j - α j₀)
    convert hlin.exp.const_mul (c j) using 1
    ring
  exact hsum_deriv.const_add (c j₀)

/-- **Rolle root bound for real exponential sums (generalized Descartes / Laguerre lemma)**:
if exponents `α` are injective on `s : Finset ι` and `∑ j ∈ s, c j * Real.exp (α j * x) = 0`
at at least `s.card` distinct points `x ∈ t`, then all coefficients `c j` vanish on `s`. -/
theorem eq_zero_of_forall_sum_exp_eq_zero {ι : Type*} {s : Finset ι} {α c : ι → ℝ}
    {t : Finset ℝ} (hα : Set.InjOn α s) (hcard : s.card ≤ t.card)
    (hsum : ∀ x ∈ t, ∑ j ∈ s, c j * Real.exp (α j * x) = 0) :
    ∀ j ∈ s, c j = 0 := by
  classical
  induction s using Finset.induction generalizing α c t with
  | empty =>
    intro j hj
    exact (Finset.notMem_empty j hj).elim
  | @insert j₀ s' hj₀ ih =>
    -- Step 1: Factor out `exp (α j₀ * x)` so the `j₀`-term becomes constant `c j₀`.
    rw [Finset.card_insert_of_notMem hj₀] at hcard
    have ht_pos : 0 < t.card := by omega
    let m : ℕ := t.card - 1
    have hm : t.card = m + 1 := by omega
    let f : ℝ → ℝ := fun x ↦ c j₀ + ∑ j ∈ s', c j * Real.exp ((α j - α j₀) * x)
    let f' : ℝ → ℝ := fun x ↦ ∑ j ∈ s', (c j * (α j - α j₀)) * Real.exp ((α j - α j₀) * x)
    have hft : ∀ x ∈ t, f x = 0 := fun x hx ↦ by
      dsimp only [f]
      rw [sum_exp_shift_eq j₀ hj₀ α c x, hsum x hx, mul_zero]
    -- Step 2: Differentiate `f` and apply Rolle's theorem between adjacent sorted nodes of `t`.
    have hf_deriv : ∀ x : ℝ, HasDerivAt f (f' x) x := hasDerivAt_sum_exp_shift j₀ s' α c
    have hf_cont : Continuous f :=
      continuous_iff_continuousAt.mpr fun x ↦ (hf_deriv x).continuousAt
    let e : Fin (m + 1) ↪o ℝ := t.orderEmbOfFin hm
    have hrolle : ∀ k : Fin m, ∃ z ∈ Set.Ioo (e k.castSucc) (e k.succ), f' z = 0 := by
      intro k
      have hk_lt : e k.castSucc < e k.succ := e.strictMono (Fin.castSucc_lt_succ (i := k))
      have hfa : f (e k.castSucc) = 0 := hft _ (t.orderEmbOfFin_mem hm k.castSucc)
      have hfb : f (e k.succ) = 0 := hft _ (t.orderEmbOfFin_mem hm k.succ)
      exact exists_hasDerivAt_eq_zero hk_lt hf_cont.continuousOn (hfa.trans hfb.symm)
        fun x _ ↦ hf_deriv x
    choose z hz_Ioo hz_eq using hrolle
    have hz_strictMono : StrictMono z := by
      intro k₁ k₂ hk
      have hle : k₁.succ ≤ k₂.castSucc := hk
      exact ((hz_Ioo k₁).2.trans_le (e.monotone hle)).trans (hz_Ioo k₂).1
    -- Step 3: Apply the induction hypothesis on the `m` strictly increasing Rolle zeros.
    let t' : Finset ℝ := Finset.univ.image z
    have ht'_card : t'.card = m := by
      rw [Finset.card_image_of_injective _ hz_strictMono.injective, Finset.card_fin]
    have hα' : Set.InjOn (fun j ↦ α j - α j₀) s' := by
      intro j₁ hj₁ j₂ hj₂ h
      exact hα (Finset.mem_insert_of_mem hj₁) (Finset.mem_insert_of_mem hj₂) (sub_left_inj.mp h)
    have ih_res := ih hα' (by omega : s'.card ≤ t'.card) fun w hw ↦ by
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hw
      exact hz_eq k
    -- Step 4: Conclude `c j = 0` on `s'` via injectivity of `α`, then recover `c j₀ = 0`.
    have hcs' : ∀ j ∈ s', c j = 0 := by
      intro j hj
      have hne : α j - α j₀ ≠ 0 := sub_ne_zero.mpr fun h ↦
        hj₀ (hα (Finset.mem_insert_of_mem hj) (Finset.mem_insert_self j₀ s') h ▸ hj)
      exact (mul_eq_zero.mp (ih_res j hj)).resolve_right hne
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj'
    · obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp ht_pos
      have hx0_sum := hsum x₀ hx₀
      rw [Finset.sum_insert hj₀, Finset.sum_eq_zero (fun i hi ↦ by rw [hcs' i hi, zero_mul]),
        add_zero, mul_eq_zero] at hx0_sum
      exact hx0_sum.resolve_right (Real.exp_ne_zero _)
    · exact hcs' j hj'

/-- Contrapositive root bound for exponential sums: a nontrivial linear combination of
`s.card` distinct real exponentials has strictly fewer than `s.card` real zeros. -/
theorem card_lt_of_forall_sum_exp_eq_zero {ι : Type*} {s : Finset ι} {α c : ι → ℝ}
    {t : Finset ℝ} (hα : Set.InjOn α s) (hc : ∃ j ∈ s, c j ≠ 0)
    (hsum : ∀ x ∈ t, ∑ j ∈ s, c j * Real.exp (α j * x) = 0) :
    t.card < s.card := by
  by_contra! hle
  obtain ⟨j, hj, hcj⟩ := hc
  exact hcj (eq_zero_of_forall_sum_exp_eq_zero hα hle hsum j hj)

/-- Nonvanishing form of `Real.eq_zero_of_forall_sum_exp_eq_zero`: if `c` is nonzero somewhere
on `s` and `s.card ≤ t.card`, then the exponential sum is nonzero at some `x ∈ t`. -/
theorem exists_mem_sum_exp_ne_zero {ι : Type*} {s : Finset ι} {α c : ι → ℝ}
    {t : Finset ℝ} (hα : Set.InjOn α s) (hcard : s.card ≤ t.card)
    (hc : ∃ j ∈ s, c j ≠ 0) :
    ∃ x ∈ t, ∑ j ∈ s, c j * Real.exp (α j * x) ≠ 0 := by
  by_contra! hsum
  obtain ⟨j, hj, hcj⟩ := hc
  exact hcj (eq_zero_of_forall_sum_exp_eq_zero hα hcard hsum j hj)

/-- **Generalized Vandermonde power root bound (varying exponent)**: if `a : ι → ℝ` is positive
and injective on `s : Finset ι` and `∑ j ∈ s, c j * a j ^ x = 0` for at least `s.card` distinct
real exponents `x ∈ t`, then `c j = 0` for all `j ∈ s`. -/
theorem eq_zero_of_forall_sum_rpow_eq_zero {ι : Type*} {s : Finset ι} {a c : ι → ℝ}
    {t : Finset ℝ} (ha_pos : ∀ j ∈ s, 0 < a j) (ha : Set.InjOn a s)
    (hcard : s.card ≤ t.card) (hsum : ∀ x ∈ t, ∑ j ∈ s, c j * a j ^ x = 0) :
    ∀ j ∈ s, c j = 0 := by
  have hlog : Set.InjOn (fun j ↦ Real.log (a j)) s := fun j₁ hj₁ j₂ hj₂ h ↦
    ha hj₁ hj₂ (Real.log_injOn_pos (ha_pos j₁ hj₁) (ha_pos j₂ hj₂) h)
  refine eq_zero_of_forall_sum_exp_eq_zero hlog hcard fun x hx ↦ ?_
  calc
    ∑ j ∈ s, c j * Real.exp (Real.log (a j) * x)
        = ∑ j ∈ s, c j * a j ^ x :=
          Finset.sum_congr rfl fun j hj ↦ by rw [← Real.rpow_def_of_pos (ha_pos j hj)]
    _ = 0 := hsum x hx

/-- **Generalized Vandermonde power root bound (varying positive base)**: if exponents `p : ι → ℝ`
are injective on `s : Finset ι`, every evaluation point `x ∈ t` is strictly positive,
`s.card ≤ t.card`, and `∑ j ∈ s, c j * x ^ p j = 0` for all `x ∈ t`, then `c j = 0` for all
`j ∈ s`. -/
theorem eq_zero_of_forall_pos_sum_rpow_eq_zero {ι : Type*} {s : Finset ι} {p c : ι → ℝ}
    {t : Finset ℝ} (ht_pos : ∀ x ∈ t, 0 < x) (hp : Set.InjOn p s)
    (hcard : s.card ≤ t.card) (hsum : ∀ x ∈ t, ∑ j ∈ s, c j * x ^ p j = 0) :
    ∀ j ∈ s, c j = 0 := by
  classical
  let t' : Finset ℝ := t.image Real.log
  have ht'_card : t'.card = t.card :=
    Finset.card_image_of_injOn fun x₁ hx₁ x₂ hx₂ h ↦
      Real.log_injOn_pos (ht_pos x₁ hx₁) (ht_pos x₂ hx₂) h
  refine eq_zero_of_forall_sum_exp_eq_zero hp (ht'_card ▸ hcard) fun y hy ↦ ?_
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  calc
    ∑ j ∈ s, c j * Real.exp (p j * Real.log x)
        = ∑ j ∈ s, c j * x ^ p j :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [mul_comm (p j), ← Real.rpow_def_of_pos (ht_pos x hx)]
    _ = 0 := hsum x hx

/-- Contrapositive power-sum root bound (varying exponent): a nontrivial linear combination
`x ↦ ∑ j ∈ s, c j * a j ^ x` with positive distinct bases `a j` has fewer than `s.card`
real zeros. -/
theorem card_lt_of_forall_sum_rpow_eq_zero {ι : Type*} {s : Finset ι} {a c : ι → ℝ}
    {t : Finset ℝ} (ha_pos : ∀ j ∈ s, 0 < a j) (ha : Set.InjOn a s)
    (hc : ∃ j ∈ s, c j ≠ 0) (hsum : ∀ x ∈ t, ∑ j ∈ s, c j * a j ^ x = 0) :
    t.card < s.card := by
  by_contra! hle
  obtain ⟨j, hj, hcj⟩ := hc
  exact hcj (eq_zero_of_forall_sum_rpow_eq_zero ha_pos ha hle hsum j hj)

/-- Contrapositive power-sum root bound (varying positive base): a nontrivial linear combination
`x ↦ ∑ j ∈ s, c j * x ^ p j` with distinct real exponents `p j` has fewer than `s.card`
strictly positive real zeros. -/
theorem card_lt_of_forall_pos_sum_rpow_eq_zero {ι : Type*} {s : Finset ι} {p c : ι → ℝ}
    {t : Finset ℝ} (ht_pos : ∀ x ∈ t, 0 < x) (hp : Set.InjOn p s)
    (hc : ∃ j ∈ s, c j ≠ 0) (hsum : ∀ x ∈ t, ∑ j ∈ s, c j * x ^ p j = 0) :
    t.card < s.card := by
  by_contra! hle
  obtain ⟨j, hj, hcj⟩ := hc
  exact hcj (eq_zero_of_forall_pos_sum_rpow_eq_zero ht_pos hp hle hsum j hj)

/-- Real exponential functions `x ↦ Real.exp (α i * x)` with pairwise distinct frequencies
`α : ι → ℝ` are `ℝ`-linearly independent in `ℝ → ℝ`. -/
theorem linearIndependent_exp {ι : Type*} {α : ι → ℝ} (hα : Function.Injective α) :
    LinearIndependent ℝ (fun i (x : ℝ) ↦ Real.exp (α i * x)) := by
  refine linearIndependent_iff'.mpr fun s c h i hi ↦ ?_
  let t : Finset ℝ := (Finset.range s.card).image (fun k : ℕ ↦ (k : ℝ))
  have ht_card : t.card = s.card := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  refine eq_zero_of_forall_sum_exp_eq_zero hα.injOn ht_card.symm.le (fun x _ ↦ ?_) i hi
  simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun h x

/-- Real power functions `x ↦ (x : ℝ) ^ p i` on `Set.Ioi (0 : ℝ)` with pairwise distinct
exponents `p : ι → ℝ` are `ℝ`-linearly independent. -/
theorem linearIndependent_rpow {ι : Type*} {p : ι → ℝ} (hp : Function.Injective p) :
    LinearIndependent ℝ (fun i (x : Set.Ioi (0 : ℝ)) ↦ (x : ℝ) ^ p i) := by
  refine linearIndependent_iff'.mpr fun s c h i hi ↦ ?_
  let f : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
  have hf_inj : Function.Injective f := fun k₁ k₂ hk ↦
    Nat.cast_injective (add_right_cancel hk)
  let t : Finset ℝ := (Finset.range s.card).image f
  have ht_card : t.card = s.card := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_range]
  have ht_pos : ∀ x ∈ t, 0 < x := by
    intro x hx
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
    dsimp [f]
    positivity
  refine eq_zero_of_forall_pos_sum_rpow_eq_zero ht_pos hp.injOn ht_card.symm.le
    (fun x hx ↦ ?_) i hi
  simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun h ⟨x, ht_pos x hx⟩

/-- Integer power functions `x ↦ (x : ℝ) ^ k i` on `Set.Ioi (0 : ℝ)` with pairwise distinct
exponents `k : ι → ℤ` are `ℝ`-linearly independent. -/
theorem linearIndependent_zpow {ι : Type*} {k : ι → ℤ} (hk : Function.Injective k) :
    LinearIndependent ℝ (fun i (x : Set.Ioi (0 : ℝ)) ↦ (x : ℝ) ^ k i) := by
  have hk' : Function.Injective (fun i ↦ (k i : ℝ)) := Int.cast_injective.comp hk
  simpa only [Real.rpow_intCast] using linearIndependent_rpow hk'

end ExpSumRootBound

end Real

/-! ### 2. Exponential kernel and generalized Vandermonde matrices -/

namespace Matrix

section Defs

variable {m n l o : Type*}

/-- The real exponential-kernel matrix `(exp (x i * y j))_{i, j}` associated with node vectors
`x : m → ℝ` and `y : n → ℝ`. -/
@[expose] noncomputable def expKernel (x : m → ℝ) (y : n → ℝ) : _root_.Matrix m n ℝ :=
  _root_.Matrix.of fun i j ↦ Real.exp (x i * y j)

/-- Definitional unfolding of `PaperLib.Matrix.expKernel`. -/
theorem expKernel_def (x : m → ℝ) (y : n → ℝ) :
    expKernel x y = _root_.Matrix.of fun i j ↦ Real.exp (x i * y j) := rfl

/-- Entrywise evaluation of `PaperLib.Matrix.expKernel`. -/
@[simp, grind =]
theorem expKernel_apply (x : m → ℝ) (y : n → ℝ) (i : m) (j : n) :
    expKernel x y i j = Real.exp (x i * y j) := rfl

/-- Transposing an exponential-kernel matrix swaps the row and column node vectors. -/
@[simp]
theorem expKernel_transpose (x : m → ℝ) (y : n → ℝ) :
    (expKernel x y)ᵀ = expKernel y x := by
  ext j i
  simp [mul_comm]

/-- Submatrix functoriality of `PaperLib.Matrix.expKernel`. -/
@[simp]
theorem expKernel_submatrix (x : m → ℝ) (y : n → ℝ) (f : l → m) (g : o → n) :
    (expKernel x y).submatrix f g = expKernel (x ∘ f) (y ∘ g) := rfl

/-- Negating both node vectors leaves `PaperLib.Matrix.expKernel` unchanged. -/
@[simp]
theorem expKernel_neg_neg (x : m → ℝ) (y : n → ℝ) :
    expKernel (-x) (-y) = expKernel x y := by
  ext i j
  simp [expKernel_apply]

/-- At natural-number column nodes `0, 1, ..., n - 1`, `PaperLib.Matrix.expKernel` reduces to the
ordinary Vandermonde matrix at the exponentiated row nodes `fun i ↦ Real.exp (x i)`. -/
theorem expKernel_natCast_eq_vandermonde {n : ℕ} (x : Fin n → ℝ) :
    expKernel x (fun j : Fin n ↦ ((j : ℕ) : ℝ)) =
      _root_.Matrix.vandermonde (fun i ↦ Real.exp (x i)) := by
  ext i j
  rw [expKernel_apply, _root_.Matrix.vandermonde_apply, mul_comm, Real.exp_nat_mul]

/-- The real generalized Vandermonde matrix `(a i ^ p j)_{i, j}` with bases `a : m → ℝ` and
real exponents `p : n → ℝ`. -/
@[expose] noncomputable def rpowVandermonde (a : m → ℝ) (p : n → ℝ) : _root_.Matrix m n ℝ :=
  _root_.Matrix.of fun i j ↦ a i ^ p j

/-- Definitional unfolding of `PaperLib.Matrix.rpowVandermonde`. -/
theorem rpowVandermonde_def (a : m → ℝ) (p : n → ℝ) :
    rpowVandermonde a p = _root_.Matrix.of fun i j ↦ a i ^ p j := rfl

/-- Entrywise evaluation of `PaperLib.Matrix.rpowVandermonde`. -/
@[simp, grind =]
theorem rpowVandermonde_apply (a : m → ℝ) (p : n → ℝ) (i : m) (j : n) :
    rpowVandermonde a p i j = a i ^ p j := rfl

/-- Submatrix functoriality of `PaperLib.Matrix.rpowVandermonde`. -/
@[simp]
theorem rpowVandermonde_submatrix (a : m → ℝ) (p : n → ℝ) (f : l → m) (g : o → n) :
    (rpowVandermonde a p).submatrix f g = rpowVandermonde (a ∘ f) (p ∘ g) := rfl

/-- For strictly positive bases `a : m → ℝ`, `PaperLib.Matrix.rpowVandermonde a p` equals
`PaperLib.Matrix.expKernel (fun i ↦ Real.log (a i)) p`. -/
theorem rpowVandermonde_eq_expKernel_log {a : m → ℝ} (ha_pos : ∀ i, 0 < a i) (p : n → ℝ) :
    rpowVandermonde a p = expKernel (fun i ↦ Real.log (a i)) p := by
  ext i j
  rw [rpowVandermonde_apply, expKernel_apply, Real.rpow_def_of_pos (ha_pos i)]

/-- At natural-number column exponents `0, 1, ..., n - 1`, `PaperLib.Matrix.rpowVandermonde`
reduces to `Matrix.vandermonde a`. -/
theorem rpowVandermonde_natCast_eq_vandermonde {n : ℕ} (a : Fin n → ℝ) :
    rpowVandermonde a (fun j : Fin n ↦ ((j : ℕ) : ℝ)) = _root_.Matrix.vandermonde a := by
  ext i j
  rw [rpowVandermonde_apply, _root_.Matrix.vandermonde_apply, Real.rpow_natCast]

/-- At integer-cast exponents `j ↦ (k j : ℝ)`, `PaperLib.Matrix.rpowVandermonde` equals the `zpow`
matrix `(a i ^ k j)_{i, j}`. -/
theorem rpowVandermonde_intCast (a : m → ℝ) (k : n → ℤ) :
    rpowVandermonde a (fun j ↦ (k j : ℝ)) = _root_.Matrix.of fun i j ↦ a i ^ k j := by
  ext i j
  rw [rpowVandermonde_apply, _root_.Matrix.of_apply, Real.rpow_intCast]

/-- At natural-number column exponents `e : Fin n → ℕ`, `PaperLib.Matrix.rpowVandermonde`
coincides with the polynomial-exponent generalized Vandermonde matrix
`Matrix.genVandermonde a e`. -/
theorem rpowVandermonde_natCast_eq_genVandermonde {n : ℕ} (a : Fin n → ℝ) (e : Fin n → ℕ) :
    rpowVandermonde a (fun j ↦ (e j : ℝ)) = _root_.Matrix.genVandermonde a e := by
  ext i j
  rw [rpowVandermonde_apply, _root_.Matrix.genVandermonde_apply, Real.rpow_natCast]

end Defs

/-! ### 3. Nonsingularity and row/column independence of exponential kernels -/

section ExpKernelNonsingular

/-- **Nonsingularity of exponential-kernel matrices**: if `x y : ι → ℝ` are injective on a
finite index type `ι`, then `(PaperLib.Matrix.expKernel x y).det ≠ 0`. -/
theorem det_expKernel_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x y : ι → ℝ} (hx : Function.Injective x) (hy : Function.Injective y) :
    (expKernel x y).det ≠ 0 := by
  intro hdet
  obtain ⟨c, hc_ne, hmul⟩ := _root_.Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hc_zero : ∀ j ∈ (Finset.univ : Finset ι), c j = 0 := by
    refine Real.eq_zero_of_forall_sum_exp_eq_zero hy.injOn (t := Finset.univ.image x) ?_ ?_
    · rw [Finset.card_image_of_injective _ hx]
    · intro z hz
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
      have hi := congrFun hmul i
      simpa [_root_.Matrix.mulVec, dotProduct, expKernel_apply, mul_comm] using hi
  exact hc_ne (funext fun j ↦ hc_zero j (Finset.mem_univ j))

/-- Full nonsingularity characterization for `PaperLib.Matrix.expKernel`: the determinant is
nonzero if and only if both node vectors `x` and `y` are injective. -/
theorem det_expKernel_ne_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x y : ι → ℝ} :
    (expKernel x y).det ≠ 0 ↔ Function.Injective x ∧ Function.Injective y := by
  refine ⟨fun hdet ↦ ⟨?_, ?_⟩, fun ⟨hx, hy⟩ ↦ det_expKernel_ne_zero hx hy⟩
  · intro i₁ i₂ hxeq
    by_contra hne
    exact hdet (_root_.Matrix.det_zero_of_row_eq hne (funext fun j ↦ by simp [hxeq]))
  · intro j₁ j₂ hyeq
    by_contra hne
    exact hdet (_root_.Matrix.det_zero_of_column_eq hne fun i ↦ by simp [hyeq])

/-- Full singularity characterization for `PaperLib.Matrix.expKernel`: the determinant vanishes if
and only if at least one of `x` or `y` fails to be injective. -/
theorem det_expKernel_eq_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x y : ι → ℝ} :
    (expKernel x y).det = 0 ↔ ¬ Function.Injective x ∨ ¬ Function.Injective y := by
  rw [← not_iff_not, not_or, not_not, not_not]
  exact det_expKernel_ne_zero_iff

/-- Invertibility characterization for `PaperLib.Matrix.expKernel` over `ℝ`. -/
theorem isUnit_expKernel_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {x y : ι → ℝ} :
    IsUnit (expKernel x y) ↔ Function.Injective x ∧ Function.Injective y := by
  rw [_root_.Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_expKernel_ne_zero_iff]

/-- **Rectangular row independence for `PaperLib.Matrix.expKernel`**: if `x : m → ℝ` and
`y : n → ℝ` are injective and `Fintype.card m ≤ Fintype.card n`, then the rows of
`PaperLib.Matrix.expKernel x y` are `ℝ`-linearly independent. -/
theorem linearIndependent_expKernel_rows_of_card_le {m n : Type*} [Fintype m] [Fintype n]
    {x : m → ℝ} {y : n → ℝ} (hx : Function.Injective x) (hy : Function.Injective y)
    (hcard : Fintype.card m ≤ Fintype.card n) :
    LinearIndependent ℝ (expKernel x y).row := by
  classical
  refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
  let t : Finset ℝ := Finset.univ.image y
  have ht_card : (Finset.univ : Finset m).card ≤ t.card := by
    simpa [t, Finset.card_image_of_injective _ hy] using hcard
  refine Real.eq_zero_of_forall_sum_exp_eq_zero hx.injOn ht_card (fun z hz ↦ ?_) i
    (Finset.mem_univ i)
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
  have hj := congrFun hc j
  simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, expKernel_apply] using hj

/-- **Rectangular column independence for `PaperLib.Matrix.expKernel`**: if `x : m → ℝ` and
`y : n → ℝ` are injective and `Fintype.card n ≤ Fintype.card m`, then the columns of
`PaperLib.Matrix.expKernel x y` are `ℝ`-linearly independent. -/
theorem linearIndependent_expKernel_cols_of_card_le {m n : Type*} [Fintype m] [Fintype n]
    {x : m → ℝ} {y : n → ℝ} (hx : Function.Injective x) (hy : Function.Injective y)
    (hcard : Fintype.card n ≤ Fintype.card m) :
    LinearIndependent ℝ (expKernel x y).col := by
  have hrows := linearIndependent_expKernel_rows_of_card_le hy hx hcard
  rwa [← expKernel_transpose, _root_.Matrix.row_transpose] at hrows

/-- Row linear independence of a square exponential-kernel matrix with injective nodes. -/
theorem linearIndependent_expKernel_rows {ι : Type*} [Finite ι] {x y : ι → ℝ}
    (hx : Function.Injective x) (hy : Function.Injective y) :
    LinearIndependent ℝ (expKernel x y).row := by
  have := Fintype.ofFinite ι
  exact linearIndependent_expKernel_rows_of_card_le hx hy le_rfl

/-- Column linear independence of a square exponential-kernel matrix with injective nodes. -/
theorem linearIndependent_expKernel_cols {ι : Type*} [Finite ι] {x y : ι → ℝ}
    (hx : Function.Injective x) (hy : Function.Injective y) :
    LinearIndependent ℝ (expKernel x y).col := by
  have := Fintype.ofFinite ι
  exact linearIndependent_expKernel_cols_of_card_le hx hy le_rfl

end ExpKernelNonsingular

/-! ### 4. Total positivity and determinant sign theorem -/

section ExpKernelPos

private theorem det_expKernel_pos_fin {n : ℕ} {x y : Fin n → ℝ}
    (hx : StrictMono x) (hy : StrictMono y) :
    0 < (expKernel x y).det := by
  let yHom : ℝ → Fin n → ℝ := fun t i ↦ (1 - t) * ((i : ℕ) : ℝ) + t * y i
  let g : ℝ → ℝ := fun t ↦ (expKernel x (yHom t)).det
  -- Step 1: At `t = 0`, `expKernel x (yHom 0)` is a Vandermonde matrix with positive determinant.
  have hg0 : 0 < g 0 := by
    have hy0 : yHom 0 = fun i : Fin n ↦ ((i : ℕ) : ℝ) := by
      ext i
      simp [yHom]
    have hexp : expKernel x (yHom 0) = _root_.Matrix.vandermonde (fun i ↦ Real.exp (x i)) := by
      rw [hy0, expKernel_natCast_eq_vandermonde]
    change 0 < (expKernel x (yHom 0)).det
    rw [hexp, _root_.Matrix.det_vandermonde]
    refine Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j hj ↦ ?_
    exact sub_pos.mpr (Real.exp_lt_exp.mpr (hx (Finset.mem_Ioi.mp hj)))
  -- Step 2: Verify `g` is continuous and `yHom t` stays strictly increasing for `t ∈ [0, 1]`.
  have hg_cont : Continuous g := by
    refine Continuous.matrix_det (continuous_matrix fun i j ↦ ?_)
    change Continuous fun t : ℝ ↦ Real.exp (x i * ((1 - t) * ((j : ℕ) : ℝ) + t * y j))
    fun_prop
  have hyHom_strictMono : ∀ t ∈ Set.Icc (0 : ℝ) 1, StrictMono (yHom t) := by
    intro t ht i j hij
    have hij_real : ((i : ℕ) : ℝ) < ((j : ℕ) : ℝ) := Nat.cast_lt.mpr hij
    have hyij : y i < y j := hy hij
    dsimp [yHom]
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simpa using hij_real
    · have h1 : (1 - t) * ((i : ℕ) : ℝ) ≤ (1 - t) * ((j : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hij_real.le (sub_nonneg.mpr ht.2)
      have h2 : t * y i < t * y j := mul_lt_mul_of_pos_left hyij ht0
      linarith
  have hg_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, g t ≠ 0 := fun t ht ↦
    det_expKernel_ne_zero hx.injective (hyHom_strictMono t ht).injective
  -- Step 3: Conclude `0 < g 1` via the intermediate value theorem.
  have hg1 : 0 < g 1 := by
    by_contra! hle
    obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc' (a := (0 : ℝ)) (b := 1) zero_le_one
      hg_cont.continuousOn ⟨hle, hg0.le⟩
    exact hg_ne t ht hgt
  have hy1 : yHom 1 = y := by
    ext i
    simp [yHom]
  simpa [g, hy1] using hg1

/-- **Total positivity / sign theorem for exponential-kernel determinants**: for strictly
increasing real sequences `x, y : ι → ℝ` on any finite linear order `ι`, the determinant
`(PaperLib.Matrix.expKernel x y).det` is strictly positive. -/
theorem det_expKernel_pos {ι : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    {x y : ι → ℝ} (hx : StrictMono x) (hy : StrictMono y) :
    0 < (expKernel x y).det := by
  let e : Fin (Fintype.card ι) ≃o ι := Fintype.orderIsoFinOfCardEq ι rfl
  rw [← _root_.Matrix.det_reindex_self e.symm.toEquiv (expKernel x y)]
  have hre : (expKernel x y).reindex e.symm.toEquiv e.symm.toEquiv =
      expKernel (x ∘ e) (y ∘ e) := by
    ext i j
    simp [_root_.Matrix.reindex_apply]
  rw [hre]
  exact det_expKernel_pos_fin (hx.comp e.strictMono) (hy.comp e.strictMono)

/-- **Strict total positivity of exponential-kernel minors**: every order-preserving square
minor of `PaperLib.Matrix.expKernel x y` for strictly increasing `x : m → ℝ` and `y : n → ℝ` has
strictly positive determinant. -/
theorem det_expKernel_submatrix_pos {m n ι : Type*} [LinearOrder m] [LinearOrder n]
    [Fintype ι] [LinearOrder ι] [DecidableEq ι] {x : m → ℝ} {y : n → ℝ}
    (hx : StrictMono x) (hy : StrictMono y) {rows : ι → m} {cols : ι → n}
    (hrows : StrictMono rows) (hcols : StrictMono cols) :
    0 < ((expKernel x y).submatrix rows cols).det := by
  rw [expKernel_submatrix]
  exact det_expKernel_pos (hx.comp hrows) (hy.comp hcols)

/-- Sign theorem for strictly decreasing node vectors: if both `x` and `y` are `StrictAnti`,
then `(PaperLib.Matrix.expKernel x y).det` is still strictly positive. -/
theorem det_expKernel_pos_of_strictAnti {ι : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    {x y : ι → ℝ} (hx : StrictAnti x) (hy : StrictAnti y) :
    0 < (expKernel x y).det := by
  rw [← expKernel_neg_neg]
  exact det_expKernel_pos hx.neg hy.neg

end ExpKernelPos

/-! ### 5. Generalized Vandermonde determinants and power specializations -/

section RpowVandermonde

private theorem injOn_log_of_pos {ι : Type*} {a : ι → ℝ} (ha_pos : ∀ i, 0 < a i) :
    Function.Injective (fun i ↦ Real.log (a i)) ↔ Function.Injective a :=
  ⟨fun h _ _ ha ↦ h (congrArg Real.log ha),
   fun h _ _ hlog ↦ h (Real.log_injOn_pos (ha_pos _) (ha_pos _) hlog)⟩

private theorem strictMono_log_of_pos {ι : Type*} [Preorder ι] {a : ι → ℝ}
    (ha_pos : ∀ i, 0 < a i) (ha : StrictMono a) :
    StrictMono (fun i ↦ Real.log (a i)) :=
  fun i _ hij ↦ Real.log_lt_log (ha_pos i) (ha hij)

/-- **Generalized Vandermonde nonsingularity**: for strictly positive bases `a : ι → ℝ` and
exponents `p : ι → ℝ` on a finite index type `ι`, if both `a` and `p` are injective, then
`(PaperLib.Matrix.rpowVandermonde a p).det ≠ 0`. -/
theorem det_rpowVandermonde_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a p : ι → ℝ} (ha_pos : ∀ i, 0 < a i) (ha : Function.Injective a)
    (hp : Function.Injective p) :
    (rpowVandermonde a p).det ≠ 0 := by
  rw [rpowVandermonde_eq_expKernel_log ha_pos]
  exact det_expKernel_ne_zero ((injOn_log_of_pos ha_pos).mpr ha) hp

/-- Full nonsingularity characterization for `PaperLib.Matrix.rpowVandermonde` with positive
bases. -/
theorem det_rpowVandermonde_ne_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a p : ι → ℝ} (ha_pos : ∀ i, 0 < a i) :
    (rpowVandermonde a p).det ≠ 0 ↔ Function.Injective a ∧ Function.Injective p := by
  rw [rpowVandermonde_eq_expKernel_log ha_pos, det_expKernel_ne_zero_iff,
    injOn_log_of_pos ha_pos]

/-- Full singularity characterization for `PaperLib.Matrix.rpowVandermonde` with positive
bases. -/
theorem det_rpowVandermonde_eq_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a p : ι → ℝ} (ha_pos : ∀ i, 0 < a i) :
    (rpowVandermonde a p).det = 0 ↔ ¬ Function.Injective a ∨ ¬ Function.Injective p := by
  rw [← not_iff_not, not_or, not_not, not_not]
  exact det_rpowVandermonde_ne_zero_iff ha_pos

/-- Invertibility characterization for `PaperLib.Matrix.rpowVandermonde` with positive bases. -/
theorem isUnit_rpowVandermonde_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a p : ι → ℝ} (ha_pos : ∀ i, 0 < a i) :
    IsUnit (rpowVandermonde a p) ↔ Function.Injective a ∧ Function.Injective p := by
  rw [_root_.Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    det_rpowVandermonde_ne_zero_iff ha_pos]

/-- **Generalized Vandermonde positivity theorem**: for strictly positive, strictly increasing
bases `a : ι → ℝ` and strictly increasing real exponents `p : ι → ℝ` on any finite linear
order `ι`, `(PaperLib.Matrix.rpowVandermonde a p).det > 0`. -/
theorem det_rpowVandermonde_pos {ι : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    {a p : ι → ℝ} (ha_pos : ∀ i, 0 < a i) (ha : StrictMono a) (hp : StrictMono p) :
    0 < (rpowVandermonde a p).det := by
  rw [rpowVandermonde_eq_expKernel_log ha_pos]
  exact det_expKernel_pos (strictMono_log_of_pos ha_pos ha) hp

/-- Strictly decreasing generalized Vandermonde positivity: if `a` and `p` are both strictly
decreasing with positive bases `a`, then `(PaperLib.Matrix.rpowVandermonde a p).det > 0`. -/
theorem det_rpowVandermonde_pos_of_strictAnti {ι : Type*} [Fintype ι] [LinearOrder ι]
    [DecidableEq ι] {a p : ι → ℝ} (ha_pos : ∀ i, 0 < a i) (ha : StrictAnti a)
    (hp : StrictAnti p) :
    0 < (rpowVandermonde a p).det := by
  rw [rpowVandermonde_eq_expKernel_log ha_pos]
  exact det_expKernel_pos_of_strictAnti
    (fun _ _ h ↦ Real.log_lt_log (ha_pos _) (ha h)) hp

/-- **Strict total positivity of generalized Vandermonde minors**: every order-preserving square
minor of `PaperLib.Matrix.rpowVandermonde a p` with positive strictly increasing bases `a` and
strictly increasing exponents `p` has strictly positive determinant. -/
theorem det_rpowVandermonde_submatrix_pos {m n ι : Type*} [LinearOrder m] [LinearOrder n]
    [Fintype ι] [LinearOrder ι] [DecidableEq ι] {a : m → ℝ} {p : n → ℝ}
    (ha_pos : ∀ i, 0 < a i) (ha : StrictMono a) (hp : StrictMono p)
    {rows : ι → m} {cols : ι → n} (hrows : StrictMono rows) (hcols : StrictMono cols) :
    0 < ((rpowVandermonde a p).submatrix rows cols).det := by
  rw [rpowVandermonde_submatrix]
  exact det_rpowVandermonde_pos (fun i ↦ ha_pos (rows i)) (ha.comp hrows) (hp.comp hcols)

/-- **Integer-exponent generalized Vandermonde nonsingularity**: for strictly positive injective
bases `a : ι → ℝ` and injective integer exponents `k : ι → ℤ`, the matrix `(a i ^ k j)_{i, j}`
has nonzero determinant. -/
theorem det_zpow_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a : ι → ℝ} {k : ι → ℤ} (ha_pos : ∀ i, 0 < a i)
    (ha : Function.Injective a) (hk : Function.Injective k) :
    (_root_.Matrix.of fun i j ↦ a i ^ k j).det ≠ 0 := by
  rw [← rpowVandermonde_intCast]
  exact det_rpowVandermonde_ne_zero ha_pos ha (Int.cast_injective.comp hk)

/-- Full nonsingularity characterization for integer-exponent generalized Vandermonde matrices
with positive bases. -/
theorem det_zpow_ne_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a : ι → ℝ} {k : ι → ℤ} (ha_pos : ∀ i, 0 < a i) :
    (_root_.Matrix.of fun i j ↦ a i ^ k j).det ≠ 0 ↔
      Function.Injective a ∧ Function.Injective k := by
  rw [← rpowVandermonde_intCast a k, det_rpowVandermonde_ne_zero_iff ha_pos]
  exact and_congr Iff.rfl
    ⟨fun h _ _ hk ↦ h (congrArg Int.cast hk), fun h ↦ Int.cast_injective.comp h⟩

/-- **Integer-exponent generalized Vandermonde positivity**: for strictly positive, strictly
increasing bases `a : ι → ℝ` and strictly increasing integer exponents `k : ι → ℤ`, the matrix
`(a i ^ k j)_{i, j}` has strictly positive determinant. -/
theorem det_zpow_pos {ι : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    {a : ι → ℝ} {k : ι → ℤ} (ha_pos : ∀ i, 0 < a i) (ha : StrictMono a) (hk : StrictMono k) :
    0 < (_root_.Matrix.of fun i j ↦ a i ^ k j).det := by
  rw [← rpowVandermonde_intCast a k]
  exact det_rpowVandermonde_pos ha_pos ha fun _ _ h ↦ Int.cast_lt.mpr (hk h)

/-- **Natural-exponent generalized Vandermonde nonsingularity**: for strictly positive injective
bases `a : ι → ℝ` and injective natural-number exponents `k : ι → ℕ`, `(a i ^ k j)_{i, j}` has
nonzero determinant. -/
theorem det_pow_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a : ι → ℝ} {k : ι → ℕ} (ha_pos : ∀ i, 0 < a i)
    (ha : Function.Injective a) (hk : Function.Injective k) :
    (_root_.Matrix.of fun i j ↦ a i ^ k j).det ≠ 0 := by
  have hk' : Function.Injective (fun j ↦ (k j : ℤ)) := Nat.cast_injective.comp hk
  simpa using det_zpow_ne_zero ha_pos ha hk'

/-- Full nonsingularity characterization for natural-exponent generalized Vandermonde matrices
with positive bases. -/
theorem det_pow_ne_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a : ι → ℝ} {k : ι → ℕ} (ha_pos : ∀ i, 0 < a i) :
    (_root_.Matrix.of fun i j ↦ a i ^ k j).det ≠ 0 ↔
      Function.Injective a ∧ Function.Injective k := by
  have heq :
      (_root_.Matrix.of fun i j ↦ a i ^ k j) = _root_.Matrix.of fun i j ↦ a i ^ (k j : ℤ) := by
    ext i j
    simp
  rw [heq, det_zpow_ne_zero_iff ha_pos]
  exact and_congr Iff.rfl
    ⟨fun h _ _ hk ↦ h (congrArg Nat.cast hk), fun h ↦ Nat.cast_injective.comp h⟩

/-- **Natural-exponent generalized Vandermonde positivity**: for strictly positive, strictly
increasing bases `a : ι → ℝ` and strictly increasing natural-number exponents `k : ι → ℕ`,
`(a i ^ k j)_{i, j}` has strictly positive determinant. -/
theorem det_pow_pos {ι : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    {a : ι → ℝ} {k : ι → ℕ} (ha_pos : ∀ i, 0 < a i) (ha : StrictMono a) (hk : StrictMono k) :
    0 < (_root_.Matrix.of fun i j ↦ a i ^ k j).det := by
  have hk' : StrictMono (fun j ↦ (k j : ℤ)) := fun _ _ h ↦ Int.cast_lt.mpr (Nat.cast_lt.mpr (hk h))
  simpa using det_zpow_pos ha_pos ha hk'

/-- Rectangular row linear independence for `PaperLib.Matrix.rpowVandermonde` with positive
bases. -/
theorem linearIndependent_rpowVandermonde_rows_of_card_le {m n : Type*} [Fintype m] [Fintype n]
    {a : m → ℝ} {p : n → ℝ} (ha_pos : ∀ i, 0 < a i) (ha : Function.Injective a)
    (hp : Function.Injective p) (hcard : Fintype.card m ≤ Fintype.card n) :
    LinearIndependent ℝ (rpowVandermonde a p).row := by
  rw [rpowVandermonde_eq_expKernel_log ha_pos]
  exact linearIndependent_expKernel_rows_of_card_le ((injOn_log_of_pos ha_pos).mpr ha) hp hcard

/-- Rectangular column linear independence for `PaperLib.Matrix.rpowVandermonde` with positive
bases. -/
theorem linearIndependent_rpowVandermonde_cols_of_card_le {m n : Type*} [Fintype m] [Fintype n]
    {a : m → ℝ} {p : n → ℝ} (ha_pos : ∀ i, 0 < a i) (ha : Function.Injective a)
    (hp : Function.Injective p) (hcard : Fintype.card n ≤ Fintype.card m) :
    LinearIndependent ℝ (rpowVandermonde a p).col := by
  rw [rpowVandermonde_eq_expKernel_log ha_pos]
  exact linearIndependent_expKernel_cols_of_card_le ((injOn_log_of_pos ha_pos).mpr ha) hp hcard

/-- Rectangular row linear independence for integer-exponent generalized Vandermonde matrices
with positive bases. -/
theorem linearIndependent_zpow_rows_of_card_le {m n : Type*} [Fintype m] [Fintype n]
    {a : m → ℝ} {k : n → ℤ} (ha_pos : ∀ i, 0 < a i) (ha : Function.Injective a)
    (hk : Function.Injective k) (hcard : Fintype.card m ≤ Fintype.card n) :
    LinearIndependent ℝ (_root_.Matrix.of fun i j ↦ a i ^ k j).row := by
  rw [← rpowVandermonde_intCast]
  exact linearIndependent_rpowVandermonde_rows_of_card_le ha_pos ha
    (Int.cast_injective.comp hk) hcard

/-- Rectangular column linear independence for integer-exponent generalized Vandermonde matrices
with positive bases. -/
theorem linearIndependent_zpow_cols_of_card_le {m n : Type*} [Fintype m] [Fintype n]
    {a : m → ℝ} {k : n → ℤ} (ha_pos : ∀ i, 0 < a i) (ha : Function.Injective a)
    (hk : Function.Injective k) (hcard : Fintype.card n ≤ Fintype.card m) :
    LinearIndependent ℝ (_root_.Matrix.of fun i j ↦ a i ^ k j).col := by
  rw [← rpowVandermonde_intCast]
  exact linearIndependent_rpowVandermonde_cols_of_card_le ha_pos ha
    (Int.cast_injective.comp hk) hcard

/-- Linear independence of the rows `(a i ^ p j)_j` of a square generalized Vandermonde matrix
with positive injective bases `a` and injective real exponents `p`. -/
theorem linearIndependent_rpow_of_pos {ι : Type*} [Finite ι] {a p : ι → ℝ}
    (ha_pos : ∀ i, 0 < a i) (ha : Function.Injective a) (hp : Function.Injective p) :
    LinearIndependent ℝ (rpowVandermonde a p).row := by
  have := Fintype.ofFinite ι
  exact linearIndependent_rpowVandermonde_rows_of_card_le ha_pos ha hp le_rfl

/-- Linear independence of the columns `(a i ^ p j)_i` of a square generalized Vandermonde
matrix with positive injective bases `a` and injective real exponents `p`. -/
theorem linearIndependent_rpow_cols_of_pos {ι : Type*} [Finite ι] {a p : ι → ℝ}
    (ha_pos : ∀ i, 0 < a i) (ha : Function.Injective a) (hp : Function.Injective p) :
    LinearIndependent ℝ (rpowVandermonde a p).col := by
  have := Fintype.ofFinite ι
  exact linearIndependent_rpowVandermonde_cols_of_card_le ha_pos ha hp le_rfl

/-- Linear independence of the rows `(a i ^ k j)_j` of an integer-exponent generalized
Vandermonde matrix with positive injective bases `a` and injective integer exponents `k`. -/
theorem linearIndependent_zpow_of_pos {ι : Type*} [Finite ι] {a : ι → ℝ} {k : ι → ℤ}
    (ha_pos : ∀ i, 0 < a i) (ha : Function.Injective a) (hk : Function.Injective k) :
    LinearIndependent ℝ (_root_.Matrix.of fun i j ↦ a i ^ k j).row := by
  rw [← rpowVandermonde_intCast]
  exact linearIndependent_rpow_of_pos ha_pos ha (Int.cast_injective.comp hk)

/-- Linear independence of the columns `(a i ^ k j)_i` of an integer-exponent generalized
Vandermonde matrix with positive injective bases `a` and injective integer exponents `k`. -/
theorem linearIndependent_zpow_cols_of_pos {ι : Type*} [Finite ι] {a : ι → ℝ} {k : ι → ℤ}
    (ha_pos : ∀ i, 0 < a i) (ha : Function.Injective a) (hk : Function.Injective k) :
    LinearIndependent ℝ (_root_.Matrix.of fun i j ↦ a i ^ k j).col := by
  rw [← rpowVandermonde_intCast]
  exact linearIndependent_rpow_cols_of_pos ha_pos ha (Int.cast_injective.comp hk)

end RpowVandermonde

/-! ### 6. Non-vacuity and sharpness counterexamples -/

section Counterexamples

private lemma strictMono_finTwo {v : Fin 2 → ℝ} (h : v 0 < v 1) : StrictMono v := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij.ne
  · exact h
  · exact absurd hij (by decide)
  · exact absurd rfl hij.ne

private lemma injective_finTwo {v : Fin 2 → ℝ} (h : v 0 ≠ v 1) : Function.Injective v := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · exact absurd hij h
  · exact absurd hij.symm h
  · rfl

private theorem det_expKernel_finTwo_pos_witness :
    let x : Fin 2 → ℝ := ![0, 1]
    let y : Fin 2 → ℝ := ![1, 2]
    StrictMono x ∧ StrictMono y ∧ 0 < (expKernel x y).det := by
  intro x y
  have hx : StrictMono x := strictMono_finTwo (by norm_num [x])
  have hy : StrictMono y := strictMono_finTwo (by norm_num [y])
  exact ⟨hx, hy, det_expKernel_pos hx hy⟩

private theorem det_rpowVandermonde_finTwo_pos_witness :
    let a : Fin 2 → ℝ := ![1, 2]
    let p : Fin 2 → ℝ := ![1, 3]
    (∀ i, 0 < a i) ∧ StrictMono a ∧ StrictMono p ∧
      (rpowVandermonde a p).det = 6 ∧ 0 < (rpowVandermonde a p).det := by
  intro a p
  have ha_pos : ∀ i, 0 < a i := fun i ↦ by fin_cases i <;> norm_num [a]
  have ha : StrictMono a := strictMono_finTwo (by norm_num [a])
  have hp : StrictMono p := strictMono_finTwo (by norm_num [p])
  have hdet : (rpowVandermonde a p).det = 6 := by
    rw [_root_.Matrix.det_fin_two]
    norm_num [rpowVandermonde_apply, a, p]
  exact ⟨ha_pos, ha, hp, hdet, det_rpowVandermonde_pos ha_pos ha hp⟩

/-- Sharpness counterexample for positivity of bases: with `a = ![-1, 1]` (`∀ i, a i ≠ 0` and
`StrictMono a`) and `p = ![0, 2]` (`StrictMono p`, integer exponents `k = ![0, 2]`), both the
generalized Vandermonde matrix and the `zpow` matrix are singular (`det = 0`). -/
theorem det_rpowVandermonde_finTwo_neg_base_sharpness :
    let a : Fin 2 → ℝ := ![-1, 1]
    let p : Fin 2 → ℝ := ![0, 2]
    let k : Fin 2 → ℤ := ![0, 2]
    (∀ i, a i ≠ 0) ∧ StrictMono a ∧ StrictMono p ∧
      (rpowVandermonde a p).det = 0 ∧ (_root_.Matrix.of fun i j ↦ a i ^ k j).det = 0 := by
  intro a p k
  have ha_ne : ∀ i, a i ≠ 0 := fun i ↦ by fin_cases i <;> norm_num [a]
  have ha : StrictMono a := strictMono_finTwo (by norm_num [a])
  have hp : StrictMono p := strictMono_finTwo (by norm_num [p])
  have hdet_rpow : (rpowVandermonde a p).det = 0 := by
    rw [_root_.Matrix.det_fin_two]
    simp only [rpowVandermonde_apply, a, p, _root_.Matrix.cons_val_zero,
      _root_.Matrix.cons_val_one, Real.rpow_zero]
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hdet_zpow : (_root_.Matrix.of fun i j ↦ a i ^ k j).det = 0 := by
    rw [_root_.Matrix.det_fin_two]
    norm_num [a, k]
  exact ⟨ha_ne, ha, hp, hdet_rpow, hdet_zpow⟩

/-- Sharpness counterexample for injectivity of `x`: when `x = ![0, 0]` and `y = ![0, 1]`,
`StrictMono y` holds, yet `(PaperLib.Matrix.expKernel x y).det = 0`. -/
theorem det_expKernel_finTwo_noninj_sharpness :
    let x : Fin 2 → ℝ := ![0, 0]
    let y : Fin 2 → ℝ := ![0, 1]
    StrictMono y ∧ (expKernel x y).det = 0 := by
  intro x y
  have hy : StrictMono y := strictMono_finTwo (by norm_num [y])
  have hdet : (expKernel x y).det = 0 := by
    rw [_root_.Matrix.det_fin_two]
    norm_num [expKernel_apply, x, y]
  exact ⟨hy, hdet⟩

/-- Sharpness counterexample for `StrictMono` vs `Injective`: when `x = ![1, 0]` and
`y = ![0, 1]`, both `x` and `y` are injective (so `det ≠ 0`), yet
`(PaperLib.Matrix.expKernel x y).det < 0`. -/
theorem det_expKernel_finTwo_reversed_sharpness :
    let x : Fin 2 → ℝ := ![1, 0]
    let y : Fin 2 → ℝ := ![0, 1]
    Function.Injective x ∧ StrictMono y ∧ (expKernel x y).det < 0 := by
  intro x y
  have hx : Function.Injective x := injective_finTwo (by norm_num [x])
  have hy : StrictMono y := strictMono_finTwo (by norm_num [y])
  have hdet : (expKernel x y).det < 0 := by
    rw [_root_.Matrix.det_fin_two]
    simp only [expKernel_apply, x, y, _root_.Matrix.cons_val_zero, _root_.Matrix.cons_val_one,
      mul_zero, Real.exp_zero, mul_one, sub_neg]
    exact Real.one_lt_exp_iff.mpr zero_lt_one
  exact ⟨hx, hy, hdet⟩

end Counterexamples

end Matrix

end PaperLib
