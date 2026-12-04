module

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Polynomial

import PaperLib.NumericalAnalysis.Approximation.Equioscillation.Alternation
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Integer Chebyshev Constants, Classical Interval Evaluation, and Quadratic Folding

This module develops the analytical and algebraic foundations of classical (monic) and integer
Chebyshev constants on subsets of `ℝ`:

1. **Submultiplicative Fekete convergence**: for any sequence `a : ℕ → ℝ` that is nonnegative and
   submultiplicative (`a (m + n) ≤ a m * a n`) for indices `≥ 1`, the `n`-th roots `(a n) ^ (n⁻¹)`
   converge as `n → ∞` to `sInf ((fun n ↦ (a n) ^ (n⁻¹)) '' Set.Ici 1)`, handling vanishing and
   strictly positive infima uniformly.
2. **Uniform polynomial norms and Chebyshev constants**: the supremum norms `polySupNorm K P` for
   `P : ℝ[X]` and `intPolySupNorm K P` for `P : ℤ[X]`, together with the degree-`n` extremal
   sequences `monicChebyshevSeq K n`, `intChebyshevSeq K n` and asymptotic constants
   `monicChebyshevConstant K`, `integerChebyshevConstant K`.
3. **Convergence, monotonicity, comparison, and classical interval evaluation**: Fekete convergence
   of `monicChebyshevSeq` and `intChebyshevSeq`, single-polynomial upper bounds and universal
   lower-bound criteria, set inclusion monotonicity, the comparison
   `monicChebyshevConstant K ≤ integerChebyshevConstant K` when `monicChebyshevConstant K ≤ 1`, and
   exact evaluation `monicChebyshevConstant (Set.Icc a b) = (b - a) / 4` via monic Chebyshev
   polynomials of the first kind.
4. **Reflection symmetry and quadratic folding**: the involutive ring automorphism
   `reflectOneSub : ℤ[X] ≃+* ℤ[X]` (`P ↦ P(1 - X)`), the injective composition homomorphism
   `compQuadFold : ℤ[X] →+* ℤ[X]` (`R ↦ R(X(1 - X))`) whose range is precisely the fixed subring
   `{P : ℤ[X] | reflectOneSub P = P}`, and the exact quadratic folding identity
   `integerChebyshevConstant (Set.Icc 0 1) ^ 2 = integerChebyshevConstant (Set.Icc 0 (1 / 4))`.

## Main declarations

* `PaperLib.IntegerChebyshev.tendsto_rpow_inv_sInf_of_submultiplicative`: multiplicative Fekete
  limit lemma for nonnegative submultiplicative sequences on `Set.Ici 1`.
* `PaperLib.IntegerChebyshev.polySupNorm`, `PaperLib.IntegerChebyshev.intPolySupNorm`: uniform
  supremum norms of real and integer polynomials on `K : Set ℝ`.
* `PaperLib.IntegerChebyshev.monicChebyshevSeq`,
  `PaperLib.IntegerChebyshev.monicChebyshevConstant`: classical degree-`n` monic Chebyshev
  quantities and asymptotic Chebyshev constant `t_ℝ(K)`.
* `PaperLib.IntegerChebyshev.intChebyshevSeq`,
  `PaperLib.IntegerChebyshev.integerChebyshevConstant`: degree-`n` integer Chebyshev quantities
  and asymptotic integer Chebyshev constant `t_ℤ(K)`.
* `PaperLib.IntegerChebyshev.monicChebyshevConstant_le_integerChebyshevConstant`: comparison
  inequality `t_ℝ(K) ≤ t_ℤ(K)` on nonempty compact `K` when `t_ℝ(K) ≤ 1`.
* `PaperLib.IntegerChebyshev.monicChebyshevSeq_Icc`,
  `PaperLib.IntegerChebyshev.monicChebyshevConstant_Icc`: exact evaluation
  `M_n([a, b]) = 2 ((b - a) / 4)^n` (`1 ≤ n`) and `t_ℝ([a, b]) = (b - a) / 4`.
* `PaperLib.IntegerChebyshev.reflectOneSub`, `PaperLib.IntegerChebyshev.quadFoldPoly`,
  `PaperLib.IntegerChebyshev.compQuadFold`,
  `PaperLib.IntegerChebyshev.mem_range_compQuadFold_iff`: invariant subring characterization of
  reflection-symmetric integer polynomials as polynomials in `X(1 - X)`.
* `PaperLib.IntegerChebyshev.integerChebyshevConstant_unitInterval_sq`,
  `PaperLib.IntegerChebyshev.integerChebyshevConstant_unitInterval_eq_sqrt`: exact quadratic
  folding identities `t_ℤ([0, 1])^2 = t_ℤ([0, 1/4])` and `t_ℤ([0, 1]) = √(t_ℤ([0, 1/4]))`.

## Formalization notes

None.
-/

public section

open scoped Polynomial

namespace PaperLib.IntegerChebyshev

/-! ### Submultiplicative Fekete Limit -/

private lemma rpow_natCast_rpow_inv {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : 1 ≤ n) :
    (x ^ n) ^ ((n : ℝ)⁻¹) = x := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, mul_inv_cancel₀ hn0, Real.rpow_one]

private lemma rpow_inv_pow {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : 1 ≤ n) :
    (x ^ ((n : ℝ)⁻¹)) ^ n = x := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, inv_mul_cancel₀ hn0, Real.rpow_one]

private lemma le_pow_of_rpow_inv_le {x y : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : 1 ≤ n)
    (h : x ^ ((n : ℝ)⁻¹) ≤ y) : x ≤ y ^ n := by
  calc x = (x ^ ((n : ℝ)⁻¹)) ^ n := (rpow_inv_pow hx hn).symm
    _ ≤ y ^ n := pow_le_pow_left₀ (Real.rpow_nonneg hx _) h n

private lemma pow_le_of_le_rpow_inv {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {n : ℕ} (hn : 1 ≤ n)
    (h : x ≤ y ^ ((n : ℝ)⁻¹)) : x ^ n ≤ y := by
  calc x ^ n ≤ (y ^ ((n : ℝ)⁻¹)) ^ n := pow_le_pow_left₀ hx h n
    _ = y := rpow_inv_pow hy hn

private lemma tendsto_const_rpow_inv {C : ℝ} (hC : 0 < C) :
    Filter.Tendsto (fun n : ℕ ↦ C ^ ((n : ℝ)⁻¹)) Filter.atTop (nhds 1) := by
  have hinv : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  simpa [Function.comp_def] using (Real.continuousAt_const_rpow hC.ne').tendsto.comp hinv

/-- For a sequence `a : ℕ → ℝ` that is nonnegative on `Set.Ici 1`, the infimum of `(a n) ^ (n⁻¹)`
over `n ≥ 1` is nonnegative. -/
theorem sInf_rpow_inv_nonneg_of_nonneg {a : ℕ → ℝ}
    (ha_nonneg : ∀ n, 1 ≤ n → 0 ≤ a n) :
    0 ≤ sInf ((fun n : ℕ ↦ (a n) ^ ((n : ℝ)⁻¹)) '' Set.Ici 1) :=
  le_csInf (Set.nonempty_Ici.image _) <| by
    rintro _ ⟨n, hn, rfl⟩
    exact Real.rpow_nonneg (ha_nonneg n hn) _

/-- For a sequence `a : ℕ → ℝ` that is nonnegative on `Set.Ici 1`, the infimum of `(a m) ^ (m⁻¹)`
over `m ≥ 1` is bounded above by `(a n) ^ (n⁻¹)` for every `n ≥ 1`. -/
theorem sInf_rpow_inv_le_of_nonneg {a : ℕ → ℝ}
    (ha_nonneg : ∀ n, 1 ≤ n → 0 ≤ a n) {n : ℕ} (hn : 1 ≤ n) :
    sInf ((fun m : ℕ ↦ (a m) ^ ((m : ℝ)⁻¹)) '' Set.Ici 1) ≤ (a n) ^ ((n : ℝ)⁻¹) :=
  csInf_le
    ⟨0, by rintro _ ⟨m, hm, rfl⟩; exact Real.rpow_nonneg (ha_nonneg m hm) _⟩
    ⟨n, hn, rfl⟩

/-- **Submultiplicative Fekete limit**: if `a : ℕ → ℝ` satisfies `0 ≤ a n` for `1 ≤ n` and
`a (m + n) ≤ a m * a n` for `1 ≤ m` and `1 ≤ n`, then `(a n) ^ (n⁻¹)` converges as `n → ∞` to
`sInf ((fun n ↦ (a n) ^ (n⁻¹)) '' Set.Ici 1)`. -/
theorem tendsto_rpow_inv_sInf_of_submultiplicative {a : ℕ → ℝ}
    (ha_nonneg : ∀ n, 1 ≤ n → 0 ≤ a n)
    (ha_sub : ∀ m n, 1 ≤ m → 1 ≤ n → a (m + n) ≤ a m * a n) :
    Filter.Tendsto (fun n : ℕ ↦ (a n) ^ ((n : ℝ)⁻¹)) Filter.atTop
      (nhds (sInf ((fun n : ℕ ↦ (a n) ^ ((n : ℝ)⁻¹)) '' Set.Ici 1))) := by
  set L := sInf ((fun n : ℕ ↦ (a n) ^ ((n : ℝ)⁻¹)) '' Set.Ici 1)
  have hL_nonneg : 0 ≤ L := sInf_rpow_inv_nonneg_of_nonneg ha_nonneg
  refine tendsto_order.mpr ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · refine (Filter.eventually_ge_atTop 1).mono fun n hn ↦
      hb.trans_le (sInf_rpow_inv_le_of_nonneg ha_nonneg hn)
  · set ε : ℝ := b - L with hε_def
    have hε : 0 < ε := sub_pos.mpr hb
    set η : ℝ := L + ε / 2 with hη_def
    have hη_pos : 0 < η := by linarith [hη_def, hε]
    obtain ⟨_, ⟨k, hk, rfl⟩, hk_lt⟩ :=
      exists_lt_of_csInf_lt (Set.nonempty_Ici.image _) (show L < η by linarith [hη_def, hε])
    have hak_le : a k ≤ η ^ k := le_pow_of_rpow_inv_le (ha_nonneg k hk) hk hk_lt.le
    have hmul_k : ∀ q : ℕ, 1 ≤ q → a (q * k) ≤ η ^ (q * k) := by
      intro q hq
      induction q, hq using Nat.le_induction with
      | base => simpa using hak_le
      | succ q hq ih =>
        have hqk : 1 ≤ q * k := Nat.mul_pos hq hk
        calc a ((q + 1) * k)
            = a (q * k + k) := by rw [Nat.add_one_mul]
          _ ≤ a (q * k) * a k := ha_sub (q * k) k hqk hk
          _ ≤ η ^ (q * k) * η ^ k :=
              mul_le_mul ih hak_le (ha_nonneg k hk) (pow_nonneg hη_pos.le _)
          _ = η ^ ((q + 1) * k) := by rw [← pow_add, Nat.add_one_mul]
    set C : ℝ := 1 + ∑ r ∈ Finset.Ico 1 k, a r / η ^ r
    have hsum_nonneg : 0 ≤ ∑ r ∈ Finset.Ico 1 k, a r / η ^ r :=
      Finset.sum_nonneg fun r hr ↦
        div_nonneg (ha_nonneg r (Finset.mem_Ico.mp hr).1) (pow_nonneg hη_pos.le r)
    have hC_ge_one : 1 ≤ C := by linarith
    have hC_pos : 0 < C := by linarith
    have har_le : ∀ r : ℕ, 1 ≤ r → r < k → a r ≤ C * η ^ r := by
      intro r hr1 hrk
      have hmem : r ∈ Finset.Ico 1 k := Finset.mem_Ico.mpr ⟨hr1, hrk⟩
      have hterm_le : a r / η ^ r ≤ ∑ j ∈ Finset.Ico 1 k, a j / η ^ j :=
        Finset.single_le_sum
          (fun j hj ↦ div_nonneg (ha_nonneg j (Finset.mem_Ico.mp hj).1) (pow_nonneg hη_pos.le j))
          hmem
      have hdiv_le : a r / η ^ r ≤ C := by linarith
      exact (div_le_iff₀ (pow_pos hη_pos r)).mp hdiv_le
    have han_le : ∀ n : ℕ, k ≤ n → (a n) ^ ((n : ℝ)⁻¹) ≤ C ^ ((n : ℝ)⁻¹) * η := by
      intro n hnk
      have hn1 : 1 ≤ n := hk.trans hnk
      set q : ℕ := n / k
      set r : ℕ := n % k
      have hq1 : 1 ≤ q := Nat.div_pos hnk hk
      have hrk : r < k := Nat.mod_lt n hk
      have hdiv : q * k + r = n := Nat.div_add_mod' n k
      have han_bound : a n ≤ C * η ^ n := by
        rcases eq_or_ne r 0 with hr0 | hr0
        · have hqn : q * k = n := by omega
          calc a n = a (q * k) := by rw [hqn]
            _ ≤ η ^ (q * k) := hmul_k q hq1
            _ = 1 * η ^ n := by rw [hqn, one_mul]
            _ ≤ C * η ^ n := mul_le_mul_of_nonneg_right hC_ge_one (pow_nonneg hη_pos.le n)
        · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
          have hqk1 : 1 ≤ q * k := Nat.mul_pos hq1 hk
          calc a n = a (q * k + r) := by rw [hdiv]
            _ ≤ a (q * k) * a r := ha_sub (q * k) r hqk1 hr1
            _ ≤ η ^ (q * k) * (C * η ^ r) :=
                mul_le_mul (hmul_k q hq1) (har_le r hr1 hrk)
                  (ha_nonneg r hr1) (pow_nonneg hη_pos.le _)
            _ = C * (η ^ (q * k) * η ^ r) := by ring
            _ = C * η ^ n := by rw [← pow_add, hdiv]
      calc (a n) ^ ((n : ℝ)⁻¹)
          ≤ (C * η ^ n) ^ ((n : ℝ)⁻¹) :=
            Real.rpow_le_rpow (ha_nonneg n hn1) han_bound (by positivity)
        _ = C ^ ((n : ℝ)⁻¹) * (η ^ n) ^ ((n : ℝ)⁻¹) :=
            Real.mul_rpow hC_pos.le (pow_nonneg hη_pos.le n)
        _ = C ^ ((n : ℝ)⁻¹) * η := by rw [rpow_natCast_rpow_inv hη_pos.le hn1]
    have htend : Filter.Tendsto (fun n : ℕ ↦ C ^ ((n : ℝ)⁻¹) * η) Filter.atTop (nhds η) := by
      simpa using (tendsto_const_rpow_inv hC_pos).mul_const η
    have hev_lt : ∀ᶠ n : ℕ in Filter.atTop, C ^ ((n : ℝ)⁻¹) * η < b :=
      htend.eventually (gt_mem_nhds (show η < b by linarith [hε_def, hη_def]))
    filter_upwards [Filter.eventually_ge_atTop k, hev_lt] with n hnk hlt
    exact (han_le n hnk).trans_lt hlt

/-! ### Uniform Polynomial Norms & Chebyshev Constants -/

/-- The uniform supremum norm `sup_{x ∈ K} |P(x)|` of a real polynomial `P : ℝ[X]` on `K : Set ℝ`
(evaluating to `0` on `∅`). -/
noncomputable def polySupNorm (K : Set ℝ) (P : ℝ[X]) : ℝ :=
  sSup ((fun x : ℝ ↦ |P.eval x|) '' K)

/-- Definitional unfolding of `PaperLib.IntegerChebyshev.polySupNorm`. -/
theorem polySupNorm_def (K : Set ℝ) (P : ℝ[X]) :
    polySupNorm K P = sSup ((fun x : ℝ ↦ |P.eval x|) '' K) := by
  rfl

private lemma bddAbove_abs_eval_image {K : Set ℝ} (hK : IsCompact K) (P : ℝ[X]) :
    BddAbove ((fun x : ℝ ↦ |P.eval x|) '' K) :=
  (hK.image (continuous_abs.comp P.continuous)).bddAbove

@[simp, grind =]
theorem polySupNorm_empty (P : ℝ[X]) : polySupNorm ∅ P = 0 := by
  simp [polySupNorm_def]

@[simp, grind =]
theorem polySupNorm_zero (K : Set ℝ) : polySupNorm K 0 = 0 := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact polySupNorm_empty 0
  · simp [polySupNorm_def, hne.image_const]

@[simp, grind =]
theorem polySupNorm_neg (K : Set ℝ) (P : ℝ[X]) : polySupNorm K (-P) = polySupNorm K P := by
  simp [polySupNorm_def]

/-- On a nonempty set `K`, the uniform supremum norm of a constant polynomial `C c` equals `|c|`. -/
theorem polySupNorm_C {K : Set ℝ} (hne : K.Nonempty) (c : ℝ) :
    polySupNorm K (Polynomial.C c) = |c| := by
  simp [polySupNorm_def, hne.image_const]

/-- Pointwise evaluation of `|P.eval x|` at `x ∈ K` is bounded above by `polySupNorm K P` on any
compact set `K`. -/
theorem abs_eval_le_polySupNorm {K : Set ℝ} (hK : IsCompact K) (P : ℝ[X]) {x : ℝ} (hx : x ∈ K) :
    |P.eval x| ≤ polySupNorm K P :=
  le_csSup (bddAbove_abs_eval_image hK P) ⟨x, hx, rfl⟩

/-- On any compact set `K`, `polySupNorm K P` is nonnegative. -/
theorem polySupNorm_nonneg {K : Set ℝ} (hK : IsCompact K) (P : ℝ[X]) :
    0 ≤ polySupNorm K P := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  · exact (abs_nonneg _).trans (abs_eval_le_polySupNorm hK P hx)

/-- If `0 ≤ M` bounds `|P.eval x|` at every `x ∈ K`, then `polySupNorm K P ≤ M`. -/
theorem polySupNorm_le {K : Set ℝ} {P : ℝ[X]} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ x ∈ K, |P.eval x| ≤ M) :
    polySupNorm K P ≤ M := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simpa using hM
  · exact csSup_le (hne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact h x hx)

/-- Every real polynomial `P` attains its uniform supremum norm on any nonempty compact set `K`. -/
theorem exists_mem_abs_eval_eq_polySupNorm {K : Set ℝ} (hK : IsCompact K) (hne : K.Nonempty)
    (P : ℝ[X]) :
    ∃ x ∈ K, |P.eval x| = polySupNorm K P :=
  (hK.image (continuous_abs.comp P.continuous)).sSup_mem (hne.image _)

/-- Submultiplicativity of `polySupNorm` on a compact set `K`. -/
theorem polySupNorm_mul_le {K : Set ℝ} (hK : IsCompact K) (P Q : ℝ[X]) :
    polySupNorm K (P * Q) ≤ polySupNorm K P * polySupNorm K Q := by
  refine polySupNorm_le (mul_nonneg (polySupNorm_nonneg hK P) (polySupNorm_nonneg hK Q))
    fun x hx ↦ ?_
  rw [Polynomial.eval_mul, abs_mul]
  exact mul_le_mul (abs_eval_le_polySupNorm hK P hx) (abs_eval_le_polySupNorm hK Q hx)
    (abs_nonneg _) (polySupNorm_nonneg hK P)

/-- On a nonempty compact set `K`, `polySupNorm K (P ^ n) = (polySupNorm K P) ^ n`. -/
theorem polySupNorm_pow {K : Set ℝ} (hK : IsCompact K) (hne : K.Nonempty) (P : ℝ[X]) (n : ℕ) :
    polySupNorm K (P ^ n) = polySupNorm K P ^ n := by
  refine le_antisymm ?_ ?_
  · refine polySupNorm_le (pow_nonneg (polySupNorm_nonneg hK P) n) fun x hx ↦ ?_
    rw [Polynomial.eval_pow, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_eval_le_polySupNorm hK P hx) n
  · obtain ⟨x, hx, hex⟩ := exists_mem_abs_eval_eq_polySupNorm hK hne P
    calc polySupNorm K P ^ n
        = |P.eval x| ^ n := by rw [hex]
      _ = |(P ^ n).eval x| := by rw [Polynomial.eval_pow, abs_pow]
      _ ≤ polySupNorm K (P ^ n) := abs_eval_le_polySupNorm hK (P ^ n) hx

/-- Monotonicity of `polySupNorm` with respect to set inclusion `K₁ ⊆ K₂` for nonempty `K₁` and
compact `K₂`. -/
theorem polySupNorm_mono {K₁ K₂ : Set ℝ} (hK₂ : IsCompact K₂) (hne₁ : K₁.Nonempty)
    (hsub : K₁ ⊆ K₂) (P : ℝ[X]) :
    polySupNorm K₁ P ≤ polySupNorm K₂ P :=
  csSup_le_csSup (bddAbove_abs_eval_image hK₂ P) (hne₁.image _) (Set.image_mono hsub)

/-- On any compact subspace `K : Set ℝ`, `polySupNorm K P` coincides with the Banach-space norm
`‖P.toContinuousMapOn K‖` in `C(K, ℝ)`. -/
theorem polySupNorm_eq_norm_toContinuousMapOn (K : Set ℝ) [CompactSpace K] (P : ℝ[X]) :
    polySupNorm K P = ‖P.toContinuousMapOn K‖ := by
  have hK : IsCompact K := isCompact_iff_compactSpace.mpr ‹CompactSpace K›
  refine le_antisymm ?_ ?_
  · refine polySupNorm_le (norm_nonneg _) fun x hx ↦ ?_
    simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (P.toContinuousMapOn K) ⟨x, hx⟩
  · refine (ContinuousMap.norm_le _ (polySupNorm_nonneg hK P)).mpr fun t ↦ ?_
    simpa [Real.norm_eq_abs] using abs_eval_le_polySupNorm hK P t.2

/-- The uniform supremum norm `sup_{x ∈ K} |P(x)|` of an integer polynomial `P : ℤ[X]` on
`K : Set ℝ`. -/
noncomputable def intPolySupNorm (K : Set ℝ) (P : ℤ[X]) : ℝ :=
  polySupNorm K (P.map (algebraMap ℤ ℝ))

/-- Definitional unfolding of `PaperLib.IntegerChebyshev.intPolySupNorm`. -/
theorem intPolySupNorm_def (K : Set ℝ) (P : ℤ[X]) :
    intPolySupNorm K P = polySupNorm K (P.map (algebraMap ℤ ℝ)) := by
  rfl

@[simp, grind =]
theorem intPolySupNorm_empty (P : ℤ[X]) : intPolySupNorm ∅ P = 0 := by
  simp [intPolySupNorm_def]

@[simp, grind =]
theorem intPolySupNorm_zero (K : Set ℝ) : intPolySupNorm K 0 = 0 := by
  simp [intPolySupNorm_def]

@[simp, grind =]
theorem intPolySupNorm_neg (K : Set ℝ) (P : ℤ[X]) :
    intPolySupNorm K (-P) = intPolySupNorm K P := by
  simp [intPolySupNorm_def]

/-- On a nonempty compact set `K`, the constant polynomial `1 : ℤ[X]` has uniform norm `1`. -/
theorem intPolySupNorm_one {K : Set ℝ} (hK : IsCompact K) (hne : K.Nonempty) :
    intPolySupNorm K 1 = 1 := by
  obtain ⟨x, _, hex⟩ := exists_mem_abs_eval_eq_polySupNorm hK hne ((1 : ℤ[X]).map (algebraMap ℤ ℝ))
  simpa [intPolySupNorm_def] using hex.symm

/-- On a nonempty set `K`, the uniform norm of `C c : ℤ[X]` equals `|(c : ℝ)|`. -/
theorem intPolySupNorm_C {K : Set ℝ} (hne : K.Nonempty) (c : ℤ) :
    intPolySupNorm K (Polynomial.C c) = |(c : ℝ)| := by
  rw [intPolySupNorm_def, Polynomial.map_C, polySupNorm_C hne]
  rfl

/-- On any compact set `K`, `intPolySupNorm K P` is nonnegative. -/
theorem intPolySupNorm_nonneg {K : Set ℝ} (hK : IsCompact K) (P : ℤ[X]) :
    0 ≤ intPolySupNorm K P :=
  polySupNorm_nonneg hK _

/-- Pointwise bound `|P(x)| ≤ intPolySupNorm K P` at `x ∈ K` on any compact set `K`. -/
theorem abs_eval_le_intPolySupNorm {K : Set ℝ} (hK : IsCompact K) (P : ℤ[X]) {x : ℝ}
    (hx : x ∈ K) :
    |(P.map (algebraMap ℤ ℝ)).eval x| ≤ intPolySupNorm K P :=
  abs_eval_le_polySupNorm hK _ hx

/-- Pointwise upper bound criterion for `intPolySupNorm K P`. -/
theorem intPolySupNorm_le {K : Set ℝ} {P : ℤ[X]} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ x ∈ K, |(P.map (algebraMap ℤ ℝ)).eval x| ≤ M) :
    intPolySupNorm K P ≤ M :=
  polySupNorm_le hM h

/-- Every integer polynomial `P` attains `intPolySupNorm K P` on any nonempty compact set `K`. -/
theorem exists_mem_abs_eval_eq_intPolySupNorm {K : Set ℝ} (hK : IsCompact K) (hne : K.Nonempty)
    (P : ℤ[X]) :
    ∃ x ∈ K, |(P.map (algebraMap ℤ ℝ)).eval x| = intPolySupNorm K P :=
  exists_mem_abs_eval_eq_polySupNorm hK hne _

/-- Submultiplicativity of `intPolySupNorm` on a compact set `K`. -/
theorem intPolySupNorm_mul_le {K : Set ℝ} (hK : IsCompact K) (P Q : ℤ[X]) :
    intPolySupNorm K (P * Q) ≤ intPolySupNorm K P * intPolySupNorm K Q := by
  simpa [intPolySupNorm_def, Polynomial.map_mul] using
    polySupNorm_mul_le hK (P.map (algebraMap ℤ ℝ)) (Q.map (algebraMap ℤ ℝ))

/-- On a nonempty compact set `K`, `intPolySupNorm K (P ^ n) = (intPolySupNorm K P) ^ n`. -/
theorem intPolySupNorm_pow {K : Set ℝ} (hK : IsCompact K) (hne : K.Nonempty) (P : ℤ[X]) (n : ℕ) :
    intPolySupNorm K (P ^ n) = intPolySupNorm K P ^ n := by
  simpa [intPolySupNorm_def, Polynomial.map_pow] using
    polySupNorm_pow hK hne (P.map (algebraMap ℤ ℝ)) n

/-- Finite-product submultiplicativity of `intPolySupNorm` on a compact set `K`. -/
theorem intPolySupNorm_prod_le {ι : Type*} {K : Set ℝ} (hK : IsCompact K) (s : Finset ι)
    (f : ι → ℤ[X]) :
    intPolySupNorm K (∏ i ∈ s, f i) ≤ ∏ i ∈ s, intPolySupNorm K (f i) := by
  induction s using Finset.cons_induction with
  | empty =>
    simpa using intPolySupNorm_le (K := K) (P := 1) zero_le_one (fun _ _ ↦ by simp)
  | cons a s has ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    exact (intPolySupNorm_mul_le hK (f a) (∏ i ∈ s, f i)).trans
      (mul_le_mul_of_nonneg_left ih (intPolySupNorm_nonneg hK (f a)))

/-- Monotonicity of `intPolySupNorm` with respect to set inclusion `K₁ ⊆ K₂`. -/
theorem intPolySupNorm_mono {K₁ K₂ : Set ℝ} (hK₂ : IsCompact K₂) (hne₁ : K₁.Nonempty)
    (hsub : K₁ ⊆ K₂) (P : ℤ[X]) :
    intPolySupNorm K₁ P ≤ intPolySupNorm K₂ P :=
  polySupNorm_mono hK₂ hne₁ hsub _

/-- The `n`-th classical monic Chebyshev quantity `M_n(K)`: the infimum of `polySupNorm K P` over
all monic real polynomials `P : ℝ[X]` of degree `n`. -/
noncomputable def monicChebyshevSeq (K : Set ℝ) (n : ℕ) : ℝ :=
  sInf (polySupNorm K '' {P : ℝ[X] | P.Monic ∧ P.natDegree = n})

/-- Definitional unfolding of `PaperLib.IntegerChebyshev.monicChebyshevSeq`. -/
theorem monicChebyshevSeq_def (K : Set ℝ) (n : ℕ) :
    monicChebyshevSeq K n = sInf (polySupNorm K '' {P : ℝ[X] | P.Monic ∧ P.natDegree = n}) := by
  rfl

/-- The classical monic Chebyshev constant `t_ℝ(K)` of `K : Set ℝ`, defined as
`inf_{n ≥ 1} M_n(K)^(1/n)`. -/
noncomputable def monicChebyshevConstant (K : Set ℝ) : ℝ :=
  sInf ((fun n : ℕ ↦ (monicChebyshevSeq K n) ^ ((n : ℝ)⁻¹)) '' Set.Ici 1)

/-- Definitional unfolding of `PaperLib.IntegerChebyshev.monicChebyshevConstant`. -/
theorem monicChebyshevConstant_def (K : Set ℝ) :
    monicChebyshevConstant K =
      sInf ((fun n : ℕ ↦ (monicChebyshevSeq K n) ^ ((n : ℝ)⁻¹)) '' Set.Ici 1) := by
  rfl

/-- The `n`-th integer Chebyshev quantity `M_{n, ℤ}(K)`: the infimum of `intPolySupNorm K P` over
all nonzero integer polynomials `P : ℤ[X]` of degree at most `n`. -/
noncomputable def intChebyshevSeq (K : Set ℝ) (n : ℕ) : ℝ :=
  sInf (intPolySupNorm K '' {P : ℤ[X] | P ≠ 0 ∧ P.natDegree ≤ n})

/-- Definitional unfolding of `PaperLib.IntegerChebyshev.intChebyshevSeq`. -/
theorem intChebyshevSeq_def (K : Set ℝ) (n : ℕ) :
    intChebyshevSeq K n = sInf (intPolySupNorm K '' {P : ℤ[X] | P ≠ 0 ∧ P.natDegree ≤ n}) := by
  rfl

/-- The integer Chebyshev constant `t_ℤ(K)` of `K : Set ℝ`, defined as
`inf_{n ≥ 1} M_{n, ℤ}(K)^(1/n)`. -/
noncomputable def integerChebyshevConstant (K : Set ℝ) : ℝ :=
  sInf ((fun n : ℕ ↦ (intChebyshevSeq K n) ^ ((n : ℝ)⁻¹)) '' Set.Ici 1)

/-- Definitional unfolding of `PaperLib.IntegerChebyshev.integerChebyshevConstant`. -/
theorem integerChebyshevConstant_def (K : Set ℝ) :
    integerChebyshevConstant K =
      sInf ((fun n : ℕ ↦ (intChebyshevSeq K n) ^ ((n : ℝ)⁻¹)) '' Set.Ici 1) := by
  rfl

/-! ### Convergence, Monotonicity & Classical Chebyshev Evaluation -/

private lemma monicSet_nonempty (n : ℕ) :
    ({P : ℝ[X] | P.Monic ∧ P.natDegree = n}).Nonempty :=
  ⟨Polynomial.X ^ n, Polynomial.monic_X_pow n, Polynomial.natDegree_X_pow n⟩

private lemma intDegLESet_nonempty (n : ℕ) :
    ({P : ℤ[X] | P ≠ 0 ∧ P.natDegree ≤ n}).Nonempty :=
  ⟨1, one_ne_zero, by simp⟩

private lemma bddBelow_polySupNorm_monic {K : Set ℝ} (hK : IsCompact K) (hne : K.Nonempty)
    (n : ℕ) :
    BddBelow (polySupNorm K '' {P : ℝ[X] | P.Monic ∧ P.natDegree = n}) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨P, -, rfl⟩
  obtain ⟨x, hx⟩ := hne
  exact (abs_nonneg _).trans (abs_eval_le_polySupNorm hK P hx)

private lemma bddBelow_intPolySupNorm_degLE {K : Set ℝ} (hK : IsCompact K) (hne : K.Nonempty)
    (n : ℕ) :
    BddBelow (intPolySupNorm K '' {P : ℤ[X] | P ≠ 0 ∧ P.natDegree ≤ n}) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨P, -, rfl⟩
  obtain ⟨x, hx⟩ := hne
  exact (abs_nonneg _).trans (abs_eval_le_intPolySupNorm hK P hx)

private lemma le_mul_csInf_of_forall {β : Type*} {B : Set β} (hB : B.Nonempty) {g : β → ℝ}
    {c a : ℝ} (ha : 0 ≤ a) (h : ∀ y ∈ B, c ≤ a * g y) :
    c ≤ a * sInf (g '' B) := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · obtain ⟨y₀, hy₀⟩ := hB
    simpa using h y₀ hy₀
  · rw [← inv_mul_le_iff₀ ha_pos]
    exact le_csInf (hB.image g) <| by
      rintro _ ⟨y, hy, rfl⟩
      rw [inv_mul_le_iff₀ ha_pos]
      exact h y hy

private lemma csInf_le_mul_csInf {α : Type*} {A B C : Set α} (hA : A.Nonempty) (hB : B.Nonempty)
    {f : α → ℝ} (hfA : ∀ x ∈ A, 0 ≤ f x) (hsInfB : 0 ≤ sInf (f '' B)) (hfC : BddBelow (f '' C))
    (hmul : ∀ x ∈ A, ∀ y ∈ B, ∃ z ∈ C, f z ≤ f x * f y) :
    sInf (f '' C) ≤ sInf (f '' A) * sInf (f '' B) := by
  rw [mul_comm]
  refine le_mul_csInf_of_forall hA hsInfB fun x hx ↦ ?_
  rw [mul_comm]
  refine le_mul_csInf_of_forall hB (hfA x hx) fun y hy ↦ ?_
  obtain ⟨z, hz, hfz⟩ := hmul x hx y hy
  exact (csInf_le hfC ⟨z, hz, rfl⟩).trans hfz

/-- On a nonempty compact set `K`, `monicChebyshevSeq K n` is nonnegative for every `n : ℕ`. -/
theorem monicChebyshevSeq_nonneg {K : Set ℝ} (hK : IsCompact K) (hne : K.Nonempty) (n : ℕ) :
    0 ≤ monicChebyshevSeq K n := by
  obtain ⟨x, hx⟩ := hne
  refine le_csInf ((monicSet_nonempty n).image _) ?_
  rintro _ ⟨P, -, rfl⟩
  exact (abs_nonneg _).trans (abs_eval_le_polySupNorm hK P hx)

/-- Submultiplicativity `M_{m + n}(K) ≤ M_m(K) M_n(K)` of `monicChebyshevSeq` on a nonempty
compact set `K`. -/
theorem monicChebyshevSeq_submultiplicative {K : Set ℝ} (hK : IsCompact K) (hne : K.Nonempty)
    (m n : ℕ) :
    monicChebyshevSeq K (m + n) ≤ monicChebyshevSeq K m * monicChebyshevSeq K n := by
  refine csInf_le_mul_csInf (monicSet_nonempty m) (monicSet_nonempty n)
    (fun P _ ↦ polySupNorm_nonneg hK P) (monicChebyshevSeq_nonneg hK hne n)
    (bddBelow_polySupNorm_monic hK hne (m + n)) fun P ⟨hPm, hPd⟩ Q ⟨hQm, hQd⟩ ↦ ?_
  refine ⟨P * Q, ⟨hPm.mul hQm, ?_⟩, polySupNorm_mul_le hK P Q⟩
  rw [Polynomial.natDegree_mul hPm.ne_zero hQm.ne_zero, hPd, hQd]

/-- On a nonempty compact set `K`, `monicChebyshevConstant K` is nonnegative. -/
theorem monicChebyshevConstant_nonneg {K : Set ℝ} (hK : IsCompact K) (hne : K.Nonempty) :
    0 ≤ monicChebyshevConstant K :=
  sInf_rpow_inv_nonneg_of_nonneg fun n _ ↦ monicChebyshevSeq_nonneg hK hne n

/-- For every `n ≥ 1` on a nonempty compact set `K`, `t_ℝ(K) ≤ M_n(K)^(1/n)`. -/
theorem monicChebyshevConstant_le_rpow_monicChebyshevSeq {K : Set ℝ} (hK : IsCompact K)
    (hne : K.Nonempty) {n : ℕ} (hn : 1 ≤ n) :
    monicChebyshevConstant K ≤ (monicChebyshevSeq K n) ^ ((n : ℝ)⁻¹) :=
  sInf_rpow_inv_le_of_nonneg (fun m _ ↦ monicChebyshevSeq_nonneg hK hne m) hn

/-- For every monic polynomial `P : ℝ[X]` of degree `n ≥ 1` on a nonempty compact set `K`,
`t_ℝ(K) ≤ (polySupNorm K P)^(1/n)`. -/
theorem monicChebyshevConstant_le_rpow_polySupNorm {K : Set ℝ} (hK : IsCompact K)
    (hne : K.Nonempty) {P : ℝ[X]} (hP : P.Monic) {n : ℕ} (hn : 1 ≤ n) (hdeg : P.natDegree = n) :
    monicChebyshevConstant K ≤ (polySupNorm K P) ^ ((n : ℝ)⁻¹) := by
  refine (monicChebyshevConstant_le_rpow_monicChebyshevSeq hK hne hn).trans ?_
  exact Real.rpow_le_rpow (monicChebyshevSeq_nonneg hK hne n)
    (csInf_le (bddBelow_polySupNorm_monic hK hne n) ⟨P, ⟨hP, hdeg⟩, rfl⟩) (by positivity)

/-- Fekete convergence `lim_{n → ∞} M_n(K)^(1/n) = t_ℝ(K)` on a nonempty compact set `K`. -/
theorem tendsto_monicChebyshevSeq_rpow {K : Set ℝ} (hK : IsCompact K) (hne : K.Nonempty) :
    Filter.Tendsto (fun n : ℕ ↦ (monicChebyshevSeq K n) ^ ((n : ℝ)⁻¹)) Filter.atTop
      (nhds (monicChebyshevConstant K)) :=
  tendsto_rpow_inv_sInf_of_submultiplicative (fun n _ ↦ monicChebyshevSeq_nonneg hK hne n)
    (fun m n _ _ ↦ monicChebyshevSeq_submultiplicative hK hne m n)

/-- On a nonempty compact set `K`, `intChebyshevSeq K n` is nonnegative for every `n : ℕ`. -/
theorem intChebyshevSeq_nonneg {K : Set ℝ} (hK : IsCompact K) (hne : K.Nonempty) (n : ℕ) :
    0 ≤ intChebyshevSeq K n := by
  obtain ⟨x, hx⟩ := hne
  refine le_csInf ((intDegLESet_nonempty n).image _) ?_
  rintro _ ⟨P, -, rfl⟩
  exact (abs_nonneg _).trans (abs_eval_le_intPolySupNorm hK P hx)

/-- Testing against `1 : ℤ[X]` bounds `intChebyshevSeq K n ≤ 1` on any nonempty compact set `K`. -/
theorem intChebyshevSeq_le_one {K : Set ℝ} (hK : IsCompact K) (hne : K.Nonempty) (n : ℕ) :
    intChebyshevSeq K n ≤ 1 := by
  rw [← intPolySupNorm_one hK hne]
  exact csInf_le (bddBelow_intPolySupNorm_degLE hK hne n) ⟨1, ⟨one_ne_zero, by simp⟩, rfl⟩

/-- `intChebyshevSeq K` is antitone in the degree bound `n` on any nonempty compact set `K`. -/
theorem intChebyshevSeq_antitone {K : Set ℝ} (hK : IsCompact K) (hne : K.Nonempty) :
    Antitone (intChebyshevSeq K) := by
  intro m n hmn
  refine csInf_le_csInf (bddBelow_intPolySupNorm_degLE hK hne n)
    ((intDegLESet_nonempty m).image _) ?_
  exact Set.image_mono fun P hP ↦ ⟨hP.1, hP.2.trans hmn⟩

/-- Submultiplicativity `M_{m + n, ℤ}(K) ≤ M_{m, ℤ}(K) M_{n, ℤ}(K)` of `intChebyshevSeq` on a
nonempty compact set `K`. -/
theorem intChebyshevSeq_submultiplicative {K : Set ℝ} (hK : IsCompact K) (hne : K.Nonempty)
    (m n : ℕ) :
    intChebyshevSeq K (m + n) ≤ intChebyshevSeq K m * intChebyshevSeq K n := by
  refine csInf_le_mul_csInf (intDegLESet_nonempty m) (intDegLESet_nonempty n)
    (fun P _ ↦ intPolySupNorm_nonneg hK P) (intChebyshevSeq_nonneg hK hne n)
    (bddBelow_intPolySupNorm_degLE hK hne (m + n)) fun P ⟨hP0, hPd⟩ Q ⟨hQ0, hQd⟩ ↦ ?_
  refine ⟨P * Q, ⟨mul_ne_zero hP0 hQ0, ?_⟩, intPolySupNorm_mul_le hK P Q⟩
  exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add hPd hQd)

/-- On a nonempty compact set `K`, `integerChebyshevConstant K` is nonnegative. -/
theorem integerChebyshevConstant_nonneg {K : Set ℝ} (hK : IsCompact K) (hne : K.Nonempty) :
    0 ≤ integerChebyshevConstant K :=
  sInf_rpow_inv_nonneg_of_nonneg fun n _ ↦ intChebyshevSeq_nonneg hK hne n

/-- For every `n ≥ 1` on a nonempty compact set `K`, `t_ℤ(K) ≤ M_{n, ℤ}(K)^(1/n)`. -/
theorem integerChebyshevConstant_le_rpow_intChebyshevSeq {K : Set ℝ} (hK : IsCompact K)
    (hne : K.Nonempty) {n : ℕ} (hn : 1 ≤ n) :
    integerChebyshevConstant K ≤ (intChebyshevSeq K n) ^ ((n : ℝ)⁻¹) :=
  sInf_rpow_inv_le_of_nonneg (fun m _ ↦ intChebyshevSeq_nonneg hK hne m) hn

/-- On any nonempty compact set `K`, `integerChebyshevConstant K ≤ 1`. -/
theorem integerChebyshevConstant_le_one {K : Set ℝ} (hK : IsCompact K) (hne : K.Nonempty) :
    integerChebyshevConstant K ≤ 1 := by
  refine (integerChebyshevConstant_le_rpow_intChebyshevSeq hK hne le_rfl).trans ?_
  simpa using intChebyshevSeq_le_one hK hne 1

/-- Single-polynomial upper bound: for every nonzero `P : ℤ[X]` with `P.natDegree ≤ n` (`1 ≤ n`)
on a nonempty compact set `K`, `integerChebyshevConstant K ≤ (intPolySupNorm K P)^(1/n)`. -/
theorem integerChebyshevConstant_le_rpow_intPolySupNorm {K : Set ℝ} (hK : IsCompact K)
    (hne : K.Nonempty) {P : ℤ[X]} (hP : P ≠ 0) {n : ℕ} (hn : 1 ≤ n) (hdeg : P.natDegree ≤ n) :
    integerChebyshevConstant K ≤ (intPolySupNorm K P) ^ ((n : ℝ)⁻¹) := by
  refine (integerChebyshevConstant_le_rpow_intChebyshevSeq hK hne hn).trans ?_
  exact Real.rpow_le_rpow (intChebyshevSeq_nonneg hK hne n)
    (csInf_le (bddBelow_intPolySupNorm_degLE hK hne n) ⟨P, ⟨hP, hdeg⟩, rfl⟩) (by positivity)

/-- Fekete convergence `lim_{n → ∞} M_{n, ℤ}(K)^(1/n) = t_ℤ(K)` on a nonempty compact set `K`. -/
theorem tendsto_intChebyshevSeq_rpow {K : Set ℝ} (hK : IsCompact K) (hne : K.Nonempty) :
    Filter.Tendsto (fun n : ℕ ↦ (intChebyshevSeq K n) ^ ((n : ℝ)⁻¹)) Filter.atTop
      (nhds (integerChebyshevConstant K)) :=
  tendsto_rpow_inv_sInf_of_submultiplicative (fun n _ ↦ intChebyshevSeq_nonneg hK hne n)
    (fun m n _ _ ↦ intChebyshevSeq_submultiplicative hK hne m n)

/-- Universal lower-bound criterion for `integerChebyshevConstant K`: if `0 ≤ c` satisfies
`c ^ n ≤ intPolySupNorm K P` for every `n ≥ 1` and every nonzero `P : ℤ[X]` of degree at most `n`,
then `c ≤ integerChebyshevConstant K`. -/
theorem le_integerChebyshevConstant_of_forall_poly {K : Set ℝ} (hK : IsCompact K)
    (hne : K.Nonempty) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ n : ℕ, 1 ≤ n → ∀ P : ℤ[X], P ≠ 0 → P.natDegree ≤ n → c ^ n ≤ intPolySupNorm K P) :
    c ≤ integerChebyshevConstant K := by
  refine ge_of_tendsto (tendsto_intChebyshevSeq_rpow hK hne) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hseq : c ^ n ≤ intChebyshevSeq K n :=
    le_csInf ((intDegLESet_nonempty n).image _) <| by
      rintro _ ⟨P, ⟨hP, hdeg⟩, rfl⟩
      exact h n hn P hP hdeg
  calc c = (c ^ n) ^ ((n : ℝ)⁻¹) := (rpow_natCast_rpow_inv hc hn).symm
    _ ≤ (intChebyshevSeq K n) ^ ((n : ℝ)⁻¹) :=
      Real.rpow_le_rpow (pow_nonneg hc n) hseq (by positivity)

/-- Set inclusion monotonicity `t_ℝ(K₁) ≤ t_ℝ(K₂)` for nonempty compact subsets `K₁ ⊆ K₂` of `ℝ`. -/
theorem monicChebyshevConstant_mono {K₁ K₂ : Set ℝ} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (hne₁ : K₁.Nonempty) (hsub : K₁ ⊆ K₂) :
    monicChebyshevConstant K₁ ≤ monicChebyshevConstant K₂ := by
  refine le_csInf (Set.nonempty_Ici.image _) ?_
  rintro _ ⟨n, hn, rfl⟩
  refine (monicChebyshevConstant_le_rpow_monicChebyshevSeq hK₁ hne₁ hn).trans ?_
  refine Real.rpow_le_rpow (monicChebyshevSeq_nonneg hK₁ hne₁ n) ?_ (by positivity)
  refine le_csInf ((monicSet_nonempty n).image _) ?_
  rintro _ ⟨P, hP, rfl⟩
  exact (csInf_le (bddBelow_polySupNorm_monic hK₁ hne₁ n) ⟨P, hP, rfl⟩).trans
    (polySupNorm_mono hK₂ hne₁ hsub P)

/-- Set inclusion monotonicity `t_ℤ(K₁) ≤ t_ℤ(K₂)` for nonempty compact subsets `K₁ ⊆ K₂` of `ℝ`. -/
theorem integerChebyshevConstant_mono {K₁ K₂ : Set ℝ} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (hne₁ : K₁.Nonempty) (hsub : K₁ ⊆ K₂) :
    integerChebyshevConstant K₁ ≤ integerChebyshevConstant K₂ := by
  refine le_csInf (Set.nonempty_Ici.image _) ?_
  rintro _ ⟨n, hn, rfl⟩
  refine (integerChebyshevConstant_le_rpow_intChebyshevSeq hK₁ hne₁ hn).trans ?_
  refine Real.rpow_le_rpow (intChebyshevSeq_nonneg hK₁ hne₁ n) ?_ (by positivity)
  refine le_csInf ((intDegLESet_nonempty n).image _) ?_
  rintro _ ⟨P, hP, rfl⟩
  exact (csInf_le (bddBelow_intPolySupNorm_degLE hK₁ hne₁ n) ⟨P, hP, rfl⟩).trans
    (intPolySupNorm_mono hK₂ hne₁ hsub P)

/-- **Comparison between classical and integer Chebyshev constants**: on a nonempty compact set `K`
with `monicChebyshevConstant K ≤ 1`, one has
`monicChebyshevConstant K ≤ integerChebyshevConstant K`. -/
theorem monicChebyshevConstant_le_integerChebyshevConstant {K : Set ℝ} (hK : IsCompact K)
    (hne : K.Nonempty) (ht : monicChebyshevConstant K ≤ 1) :
    monicChebyshevConstant K ≤ integerChebyshevConstant K := by
  have ht_nonneg : 0 ≤ monicChebyshevConstant K := monicChebyshevConstant_nonneg hK hne
  refine le_integerChebyshevConstant_of_forall_poly hK hne ht_nonneg fun n _ P hP hdeg ↦ ?_
  set d := P.natDegree
  rcases eq_or_ne d 0 with hd0 | hd0
  · have hP_eq : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
    have hc_ne : P.coeff 0 ≠ 0 := fun hc0 ↦ hP (by rw [hP_eq, hc0, map_zero])
    have hc_ge_one : (1 : ℝ) ≤ |(P.coeff 0 : ℝ)| := by exact_mod_cast Int.one_le_abs hc_ne
    calc monicChebyshevConstant K ^ n
        ≤ 1 ^ n := pow_le_pow_left₀ ht_nonneg ht n
      _ = 1 := one_pow n
      _ ≤ intPolySupNorm K P := by rwa [hP_eq, intPolySupNorm_C hne]
  · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
    have hlc_int_ne : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
    have hlc_ge_one : (1 : ℝ) ≤ |(P.leadingCoeff : ℝ)| := by
      exact_mod_cast Int.one_le_abs hlc_int_ne
    have hlc_ne : (P.leadingCoeff : ℝ) ≠ 0 := by exact_mod_cast hlc_int_ne
    set PR : ℝ[X] := P.map (algebraMap ℤ ℝ)
    have hPR_deg : PR.natDegree = d :=
      Polynomial.natDegree_map_eq_of_injective Int.cast_injective P
    have hPR_lc : PR.leadingCoeff = (P.leadingCoeff : ℝ) :=
      Polynomial.leadingCoeff_map_of_injective Int.cast_injective P
    set Q : ℝ[X] := Polynomial.C ((P.leadingCoeff : ℝ)⁻¹) * PR
    have hQ_monic : Q.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hPR_lc,
        inv_mul_cancel₀ hlc_ne]
    have hQ_deg : Q.natDegree = d := by
      rw [Polynomial.natDegree_C_mul (inv_ne_zero hlc_ne), hPR_deg]
    have hQ_norm_le : polySupNorm K Q ≤ intPolySupNorm K P := by
      have hinv_le : |(P.leadingCoeff : ℝ)|⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hlc_ge_one
      refine polySupNorm_le (intPolySupNorm_nonneg hK P) fun x hx ↦ ?_
      rw [Polynomial.eval_mul, Polynomial.eval_C, abs_mul, abs_inv]
      calc |(P.leadingCoeff : ℝ)|⁻¹ * |PR.eval x|
          ≤ 1 * |PR.eval x| := mul_le_mul_of_nonneg_right hinv_le (abs_nonneg _)
        _ ≤ intPolySupNorm K P := by
          rw [one_mul]; exact abs_eval_le_intPolySupNorm hK P hx
    have htd : monicChebyshevConstant K ^ d ≤ polySupNorm K Q :=
      pow_le_of_le_rpow_inv ht_nonneg (polySupNorm_nonneg hK Q) hd1
        (monicChebyshevConstant_le_rpow_polySupNorm hK hne hQ_monic hd1 hQ_deg)
    calc monicChebyshevConstant K ^ n
        ≤ monicChebyshevConstant K ^ d := pow_le_pow_of_le_one ht_nonneg ht hdeg
      _ ≤ polySupNorm K Q := htd
      _ ≤ intPolySupNorm K P := hQ_norm_le

/-- **Classical monic Chebyshev minimax value on `[a, b]`**: for every `a ≤ b` and `1 ≤ n`,
`monicChebyshevSeq (Set.Icc a b) n = 2 * ((b - a) / 4) ^ n`. -/
theorem monicChebyshevSeq_Icc {a b : ℝ} (hab : a ≤ b) {n : ℕ} (hn : 1 ≤ n) :
    monicChebyshevSeq (Set.Icc a b) n = 2 * ((b - a) / 4) ^ n := by
  have hK : IsCompact (Set.Icc a b) := isCompact_Icc
  have hne : (Set.Icc a b).Nonempty := Set.nonempty_Icc.mpr hab
  have hn0 : n ≠ 0 := by omega
  rcases hab.eq_or_lt with rfl | hlt
  · have hrhs : (2 : ℝ) * ((a - a) / 4) ^ n = 0 := by simp [zero_pow hn0]
    rw [hrhs]
    refine le_antisymm ?_ (monicChebyshevSeq_nonneg hK hne n)
    set P : ℝ[X] := (Polynomial.X - Polynomial.C a) ^ n
    have hPm : P.Monic := (Polynomial.monic_X_sub_C a).pow n
    have hPd : P.natDegree = n := by simp [P]
    have hPnorm : polySupNorm (Set.Icc a a) P ≤ 0 := by
      refine polySupNorm_le le_rfl fun x hx ↦ ?_
      have hxa : x = a := le_antisymm hx.2 hx.1
      simp [P, hxa, zero_pow hn0]
    exact (csInf_le (bddBelow_polySupNorm_monic hK hne n) ⟨P, ⟨hPm, hPd⟩, rfl⟩).trans hPnorm
  · set r : ℝ := (b - a) / 2 with hr_def
    set m : ℝ := (a + b) / 2 with hm_def
    have hr_pos : 0 < r := by positivity
    have hr_ne : r ≠ 0 := hr_pos.ne'
    have hscale : 2 * ((b - a) / 4) ^ n = r ^ n * (2 : ℝ)⁻¹ ^ (n - 1) := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.mpr hn
      rw [Nat.add_sub_cancel, pow_succ, pow_succ', mul_assoc, ← mul_pow, hr_def,
        show (b - a) / 2 * (2 : ℝ)⁻¹ = (b - a) / 4 by ring]
      ring
    rw [hscale]
    refine le_antisymm ?_ ?_
    · set L : ℝ[X] := Polynomial.C r⁻¹ * (Polynomial.X - Polynomial.C m)
      have hL_deg : L.natDegree = 1 := by
        rw [Polynomial.natDegree_C_mul (inv_ne_zero hr_ne), Polynomial.natDegree_X_sub_C]
      have hL_lc : L.leadingCoeff = r⁻¹ := by
        rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
          (Polynomial.monic_X_sub_C m).leadingCoeff, mul_one]
      set T : ℝ[X] := Polynomial.monicChebyshevT n
      set P : ℝ[X] := Polynomial.C (r ^ n) * T.comp L
      have hT_monic : T.Monic := Polynomial.monic_monicChebyshevT n
      have hT_deg : T.natDegree = n := Polynomial.natDegree_monicChebyshevT n
      have hP_monic : P.Monic := by
        rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
          Polynomial.leadingCoeff_comp (by omega : L.natDegree ≠ 0), hT_monic.leadingCoeff,
          hT_deg, hL_lc, one_mul, ← mul_pow, mul_inv_cancel₀ hr_ne, one_pow]
      have hP_deg : P.natDegree = n := by
        rw [Polynomial.natDegree_C_mul (pow_ne_zero n hr_ne), Polynomial.natDegree_comp,
          hT_deg, hL_deg, mul_one]
      have hT_norm : polySupNorm (Set.Icc (-1 : ℝ) 1) T = (2 : ℝ)⁻¹ ^ (n - 1) := by
        rw [polySupNorm_eq_norm_toContinuousMapOn, Polynomial.norm_monicChebyshevT_Icc]
      have hP_norm : polySupNorm (Set.Icc a b) P ≤ r ^ n * (2 : ℝ)⁻¹ ^ (n - 1) := by
        refine polySupNorm_le (by positivity) fun x hx ↦ ?_
        have hLx_mem : r⁻¹ * (x - m) ∈ Set.Icc (-1 : ℝ) 1 := by
          refine ⟨?_, ?_⟩
          · rw [← div_eq_inv_mul, le_div_iff₀ hr_pos]; linarith [hx.1, hr_def, hm_def]
          · rw [← div_eq_inv_mul, div_le_iff₀ hr_pos]; linarith [hx.2, hr_def, hm_def]
        have heval : P.eval x = r ^ n * T.eval (r⁻¹ * (x - m)) := by
          simp [P, L, Polynomial.eval_comp]
        rw [heval, abs_mul, abs_of_pos (pow_pos hr_pos n), ← hT_norm]
        exact mul_le_mul_of_nonneg_left
          (abs_eval_le_polySupNorm isCompact_Icc T hLx_mem) (pow_nonneg hr_pos.le n)
      exact (csInf_le (bddBelow_polySupNorm_monic hK hne n) ⟨P, ⟨hP_monic, hP_deg⟩, rfl⟩).trans
        hP_norm
    · refine le_csInf ((monicSet_nonempty n).image _) ?_
      rintro _ ⟨P, ⟨hP_monic, hP_deg⟩, rfl⟩
      set L' : ℝ[X] := Polynomial.C r * (Polynomial.X + Polynomial.C (r⁻¹ * m))
      have hL'_deg : L'.natDegree = 1 := by
        rw [Polynomial.natDegree_C_mul hr_ne, Polynomial.natDegree_X_add_C]
      have hL'_lc : L'.leadingCoeff = r := by
        rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
          (Polynomial.monic_X_add_C (r⁻¹ * m)).leadingCoeff, mul_one]
      set Q : ℝ[X] := Polynomial.C ((r⁻¹) ^ n) * P.comp L'
      have hQ_monic : Q.Monic := by
        rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
          Polynomial.leadingCoeff_comp (by omega : L'.natDegree ≠ 0), hP_monic.leadingCoeff,
          hP_deg, hL'_lc, one_mul, ← mul_pow, inv_mul_cancel₀ hr_ne, one_pow]
      have hQ_deg : Q.natDegree = n := by
        rw [Polynomial.natDegree_C_mul (pow_ne_zero n (inv_ne_zero hr_ne)),
          Polynomial.natDegree_comp, hP_deg, hL'_deg, mul_one]
      have hminimax : (2 : ℝ)⁻¹ ^ (n - 1) ≤ polySupNorm (Set.Icc (-1 : ℝ) 1) Q := by
        rw [polySupNorm_eq_norm_toContinuousMapOn, ← Polynomial.norm_monicChebyshevT_Icc n]
        exact Polynomial.norm_monicChebyshevT_le_of_monic hn hQ_monic hQ_deg
      have hQ_le :
          polySupNorm (Set.Icc (-1 : ℝ) 1) Q ≤ (r⁻¹) ^ n * polySupNorm (Set.Icc a b) P := by
        refine polySupNorm_le (mul_nonneg (by positivity) (polySupNorm_nonneg hK P)) fun t ht ↦ ?_
        have hLt_mem : r * t + m ∈ Set.Icc a b :=
          ⟨by nlinarith [ht.1, hr_def, hm_def], by nlinarith [ht.2, hr_def, hm_def]⟩
        have heval : Q.eval t = (r⁻¹) ^ n * P.eval (r * t + m) := by
          simp [Q, L', Polynomial.eval_comp, mul_add, mul_inv_cancel_left₀ hr_ne]
        rw [heval, abs_mul, abs_of_pos (pow_pos (inv_pos.mpr hr_pos) n)]
        exact mul_le_mul_of_nonneg_left
          (abs_eval_le_polySupNorm hK P hLt_mem) (by positivity)
      have hcomb := hminimax.trans hQ_le
      calc r ^ n * (2 : ℝ)⁻¹ ^ (n - 1)
          ≤ r ^ n * ((r⁻¹) ^ n * polySupNorm (Set.Icc a b) P) :=
            mul_le_mul_of_nonneg_left hcomb (pow_nonneg hr_pos.le n)
        _ = (r * r⁻¹) ^ n * polySupNorm (Set.Icc a b) P := by rw [← mul_assoc, ← mul_pow]
        _ = polySupNorm (Set.Icc a b) P := by rw [mul_inv_cancel₀ hr_ne, one_pow, one_mul]

/-- **Classical Chebyshev constant of `[a, b]`**: for every `a ≤ b`,
`monicChebyshevConstant (Set.Icc a b) = (b - a) / 4`. -/
theorem monicChebyshevConstant_Icc {a b : ℝ} (hab : a ≤ b) :
    monicChebyshevConstant (Set.Icc a b) = (b - a) / 4 := by
  have hK : IsCompact (Set.Icc a b) := isCompact_Icc
  have hne : (Set.Icc a b).Nonempty := Set.nonempty_Icc.mpr hab
  have hc_nonneg : 0 ≤ (b - a) / 4 := div_nonneg (sub_nonneg.mpr hab) (by norm_num)
  have htend1 := tendsto_monicChebyshevSeq_rpow hK hne
  have htend2 : Filter.Tendsto
      (fun n : ℕ ↦ (2 : ℝ) ^ ((n : ℝ)⁻¹) * ((b - a) / 4))
      Filter.atTop (nhds ((b - a) / 4)) := by
    simpa using (tendsto_const_rpow_inv (by norm_num : (0 : ℝ) < 2)).mul_const ((b - a) / 4)
  have hev_eq : (fun n : ℕ ↦ (monicChebyshevSeq (Set.Icc a b) n) ^ ((n : ℝ)⁻¹)) =ᶠ[Filter.atTop]
      fun n : ℕ ↦ (2 : ℝ) ^ ((n : ℝ)⁻¹) * ((b - a) / 4) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [monicChebyshevSeq_Icc hab hn,
      Real.mul_rpow (by norm_num) (pow_nonneg hc_nonneg n),
      rpow_natCast_rpow_inv hc_nonneg hn]
  exact tendsto_nhds_unique htend1 (htend2.congr' hev_eq.symm)

/-- The classical Chebyshev constant of `[0, 1]` equals `1 / 4`. -/
theorem monicChebyshevConstant_unitInterval :
    monicChebyshevConstant (Set.Icc 0 1) = 1 / 4 := by
  rw [monicChebyshevConstant_Icc zero_le_one]
  norm_num

/-- Lower bound `1 / 4 ≤ integerChebyshevConstant (Set.Icc 0 1)` from comparison with the
classical Chebyshev constant. -/
theorem one_fourth_le_integerChebyshevConstant_unitInterval :
    (1 : ℝ) / 4 ≤ integerChebyshevConstant (Set.Icc 0 1) := by
  rw [← monicChebyshevConstant_unitInterval]
  exact monicChebyshevConstant_le_integerChebyshevConstant isCompact_Icc
    (Set.nonempty_Icc.mpr zero_le_one) (by rw [monicChebyshevConstant_unitInterval]; norm_num)

/-- The integer Chebyshev constant of the singleton `{0}` equals `0`. -/
@[simp, grind =]
theorem integerChebyshevConstant_singleton_zero :
    integerChebyshevConstant ({0} : Set ℝ) = 0 := by
  have hK : IsCompact ({0} : Set ℝ) := isCompact_singleton
  have hne : ({0} : Set ℝ).Nonempty := Set.singleton_nonempty 0
  refine le_antisymm ?_ (integerChebyshevConstant_nonneg hK hne)
  have hle := integerChebyshevConstant_le_rpow_intPolySupNorm hK hne
    (P := Polynomial.X) Polynomial.X_ne_zero (n := 1) le_rfl (by simp)
  have hX0 : intPolySupNorm ({0} : Set ℝ) Polynomial.X ≤ 0 :=
    intPolySupNorm_le le_rfl fun x hx ↦ by rw [Set.mem_singleton_iff.mp hx]; simp
  have hX_eq : intPolySupNorm ({0} : Set ℝ) Polynomial.X = 0 :=
    le_antisymm hX0 (intPolySupNorm_nonneg hK Polynomial.X)
  simpa [hX_eq] using hle

/-! ### Symmetric Integer Polynomials & Quadratic Folding -/

/-- The involutive ring automorphism `σ : ℤ[X] ≃+* ℤ[X]` sending `P(X)` to `P(1 - X)`. -/
noncomputable def reflectOneSub : ℤ[X] ≃+* ℤ[X] where
  toFun P := P.comp (1 - Polynomial.X)
  invFun P := P.comp (1 - Polynomial.X)
  left_inv P := by
    dsimp only
    rw [Polynomial.comp_assoc]
    have hcomp : (1 - Polynomial.X : ℤ[X]).comp (1 - Polynomial.X) = Polynomial.X := by
      simp [Polynomial.sub_comp]
    rw [hcomp, Polynomial.comp_X]
  right_inv P := by
    dsimp only
    rw [Polynomial.comp_assoc]
    have hcomp : (1 - Polynomial.X : ℤ[X]).comp (1 - Polynomial.X) = Polynomial.X := by
      simp [Polynomial.sub_comp]
    rw [hcomp, Polynomial.comp_X]
  map_mul' P Q := Polynomial.mul_comp P Q (1 - Polynomial.X)
  map_add' _ _ := Polynomial.add_comp

/-- Definitional unfolding of `PaperLib.IntegerChebyshev.reflectOneSub`. -/
theorem reflectOneSub_def (P : ℤ[X]) :
    reflectOneSub P = P.comp (1 - Polynomial.X) := by
  rfl

@[simp, grind =]
theorem reflectOneSub_symm : reflectOneSub.symm = reflectOneSub := by
  rfl

@[simp, grind =]
theorem reflectOneSub_reflectOneSub (P : ℤ[X]) :
    reflectOneSub (reflectOneSub P) = P :=
  reflectOneSub.symm_apply_apply P

@[simp, grind =]
theorem reflectOneSub_X : reflectOneSub Polynomial.X = 1 - Polynomial.X := by
  simp [reflectOneSub_def]

/-- Evaluation of `reflectOneSub` on constant integer polynomials. -/
@[grind =]
theorem reflectOneSub_C (c : ℤ) : reflectOneSub (Polynomial.C c) = Polynomial.C c := by
  rw [reflectOneSub_def, Polynomial.C_comp]

/-- Real evaluation of `reflectOneSub P` at `x` equals evaluation of `P` at `1 - x`. -/
theorem eval_map_reflectOneSub (P : ℤ[X]) (x : ℝ) :
    ((reflectOneSub P).map (algebraMap ℤ ℝ)).eval x =
      (P.map (algebraMap ℤ ℝ)).eval (1 - x) := by
  rw [reflectOneSub_def, Polynomial.map_comp, Polynomial.eval_comp]
  simp

private lemma natDegree_one_sub_X_int : (1 - Polynomial.X : ℤ[X]).natDegree = 1 := by
  compute_degree!

private lemma leadingCoeff_one_sub_X_int : (1 - Polynomial.X : ℤ[X]).leadingCoeff = -1 := by
  have heq : (1 - Polynomial.X : ℤ[X]) = -(Polynomial.X - 1) := by ring
  rw [heq, Polynomial.leadingCoeff_neg]
  simpa using (Polynomial.monic_X_sub_C (1 : ℤ)).leadingCoeff

/-- `reflectOneSub` preserves `natDegree` for every `P : ℤ[X]`. -/
theorem natDegree_reflectOneSub (P : ℤ[X]) :
    (reflectOneSub P).natDegree = P.natDegree := by
  have hle : ∀ Q : ℤ[X], (reflectOneSub Q).natDegree ≤ Q.natDegree := fun Q ↦ by
    calc (reflectOneSub Q).natDegree
        ≤ Q.natDegree * (1 - Polynomial.X : ℤ[X]).natDegree := by
          rw [reflectOneSub_def]; exact Polynomial.natDegree_comp_le
      _ = Q.natDegree := by rw [natDegree_one_sub_X_int, mul_one]
  exact le_antisymm (hle P) (by simpa using hle (reflectOneSub P))

/-- `reflectOneSub` is an isometry for `intPolySupNorm` on `[0, 1]`. -/
theorem intPolySupNorm_unitInterval_reflectOneSub (P : ℤ[X]) :
    intPolySupNorm (Set.Icc 0 1) (reflectOneSub P) = intPolySupNorm (Set.Icc 0 1) P := by
  have hle : ∀ Q : ℤ[X],
      intPolySupNorm (Set.Icc 0 1) (reflectOneSub Q) ≤ intPolySupNorm (Set.Icc 0 1) Q := by
    intro Q
    refine intPolySupNorm_le (intPolySupNorm_nonneg isCompact_Icc Q) fun x hx ↦ ?_
    rw [eval_map_reflectOneSub]
    exact abs_eval_le_intPolySupNorm isCompact_Icc Q ⟨by linarith [hx.2], by linarith [hx.1]⟩
  exact le_antisymm (hle P) (by simpa using hle (reflectOneSub P))

/-- The quadratic folding polynomial `W(X) = X(1 - X) ∈ ℤ[X]`. -/
noncomputable def quadFoldPoly : ℤ[X] :=
  Polynomial.X * (1 - Polynomial.X)

/-- Definitional unfolding of `PaperLib.IntegerChebyshev.quadFoldPoly`. -/
theorem quadFoldPoly_def : quadFoldPoly = Polynomial.X * (1 - Polynomial.X) := by
  rfl

@[simp, grind =]
theorem natDegree_quadFoldPoly : quadFoldPoly.natDegree = 2 := by
  rw [quadFoldPoly_def]
  compute_degree!

@[simp, grind =]
theorem leadingCoeff_quadFoldPoly : quadFoldPoly.leadingCoeff = -1 := by
  rw [quadFoldPoly_def, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X,
    leadingCoeff_one_sub_X_int, one_mul]

@[simp, grind =]
theorem reflectOneSub_quadFoldPoly : reflectOneSub quadFoldPoly = quadFoldPoly := by
  rw [quadFoldPoly_def, map_mul, reflectOneSub_X, map_sub, map_one, reflectOneSub_X]
  ring

/-- Real evaluation of `quadFoldPoly` at `x` equals `x * (1 - x)`. -/
theorem eval_map_quadFoldPoly (x : ℝ) :
    (quadFoldPoly.map (algebraMap ℤ ℝ)).eval x = x * (1 - x) := by
  simp [quadFoldPoly_def]

/-- The quadratic map `x ↦ x * (1 - x)` maps `[0, 1]` surjectively onto `[0, 1 / 4]`. -/
theorem image_quadFold_unitInterval :
    (fun x : ℝ ↦ x * (1 - x)) '' Set.Icc 0 1 = Set.Icc 0 (1 / 4) := by
  ext y
  simp only [Set.mem_image, Set.mem_Icc]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩
    refine ⟨mul_nonneg hx0 (sub_nonneg.mpr hx1), ?_⟩
    nlinarith [sq_nonneg (x - 1 / 2)]
  · rintro ⟨hy0, hy1⟩
    set s : ℝ := Real.sqrt (1 / 4 - y)
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hs_le : s ≤ 1 / 2 := by
      rw [Real.sqrt_le_iff]
      exact ⟨by norm_num, by linarith⟩
    refine ⟨1 / 2 - s, ⟨by linarith, by linarith⟩, ?_⟩
    have hsq : s ^ 2 = 1 / 4 - y := Real.sq_sqrt (by linarith)
    nlinarith

/-- The quadratic-folding ring homomorphism `R ↦ R ∘ W : ℤ[X] →+* ℤ[X]`, where `W = X(1 - X)`. -/
noncomputable def compQuadFold : ℤ[X] →+* ℤ[X] :=
  Polynomial.compRingHom quadFoldPoly

/-- Definitional characterization of `PaperLib.IntegerChebyshev.compQuadFold` as
`Polynomial.compRingHom quadFoldPoly`. -/
theorem compQuadFold_def : compQuadFold = Polynomial.compRingHom quadFoldPoly := by
  rfl

/-- Pointwise evaluation of `PaperLib.IntegerChebyshev.compQuadFold` as polynomial composition with
`quadFoldPoly`. -/
theorem compQuadFold_apply (R : ℤ[X]) : compQuadFold R = R.comp quadFoldPoly := by
  rfl

@[simp, grind =]
theorem natDegree_compQuadFold (R : ℤ[X]) :
    (compQuadFold R).natDegree = 2 * R.natDegree := by
  rw [compQuadFold_apply, Polynomial.natDegree_comp, natDegree_quadFoldPoly, mul_comm]

/-- `compQuadFold` is injective on `ℤ[X]`. -/
theorem compQuadFold_injective : Function.Injective compQuadFold := by
  rw [injective_iff_map_eq_zero]
  intro R hR0
  by_contra hR_ne
  have hlc : (compQuadFold R).leadingCoeff = R.leadingCoeff * (-1) ^ R.natDegree := by
    rw [compQuadFold_apply,
      Polynomial.leadingCoeff_comp (by simp : quadFoldPoly.natDegree ≠ 0),
      leadingCoeff_quadFoldPoly]
  rw [hR0, Polynomial.leadingCoeff_zero] at hlc
  exact Polynomial.leadingCoeff_ne_zero.mpr hR_ne
    (mul_eq_zero.mp hlc.symm |>.resolve_right (pow_ne_zero _ (by norm_num)))

@[simp, grind =]
theorem reflectOneSub_compQuadFold (R : ℤ[X]) :
    reflectOneSub (compQuadFold R) = compQuadFold R := by
  rw [reflectOneSub_def, compQuadFold_apply, Polynomial.comp_assoc]
  have hW : quadFoldPoly.comp (1 - Polynomial.X) = quadFoldPoly := reflectOneSub_quadFoldPoly
  rw [hW]

/-- Real evaluation of `compQuadFold R` at `x` equals evaluation of `R` at `x * (1 - x)`. -/
theorem eval_map_compQuadFold (R : ℤ[X]) (x : ℝ) :
    ((compQuadFold R).map (algebraMap ℤ ℝ)).eval x =
      (R.map (algebraMap ℤ ℝ)).eval (x * (1 - x)) := by
  rw [compQuadFold_apply, Polynomial.map_comp, Polynomial.eval_comp, eval_map_quadFoldPoly]

/-- Quadratic folding preserves uniform norms: `‖R ∘ W‖_{[0, 1]} = ‖R‖_{[0, 1/4]}`. -/
theorem intPolySupNorm_unitInterval_compQuadFold (R : ℤ[X]) :
    intPolySupNorm (Set.Icc 0 1) (compQuadFold R) = intPolySupNorm (Set.Icc 0 (1 / 4)) R := by
  simp only [intPolySupNorm_def, polySupNorm_def]
  have hfun : (fun x : ℝ ↦ |((compQuadFold R).map (algebraMap ℤ ℝ)).eval x|) =
      (fun w : ℝ ↦ |(R.map (algebraMap ℤ ℝ)).eval w|) ∘ (fun x : ℝ ↦ x * (1 - x)) := by
    ext x
    rw [Function.comp_apply, eval_map_compQuadFold]
  rw [hfun, Set.image_comp, image_quadFold_unitInterval]

/-- **Invariant subring of `reflectOneSub`**: an integer polynomial `P : ℤ[X]` lies in the range
of `compQuadFold` (`P = R(X(1 - X))`) if and only if `reflectOneSub P = P` (`P(1 - X) = P(X)`). -/
theorem mem_range_compQuadFold_iff {P : ℤ[X]} :
    P ∈ Set.range compQuadFold ↔ reflectOneSub P = P := by
  refine ⟨by rintro ⟨R, rfl⟩; exact reflectOneSub_compQuadFold R, fun hP ↦ ?_⟩
  suffices ∀ m : ℕ, ∀ Q : ℤ[X], Q.natDegree = m → reflectOneSub Q = Q →
      Q ∈ Set.range compQuadFold from
    this P.natDegree P rfl hP
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro Q hQm hQ_symm
    by_cases hQ0 : Q = 0
    · exact ⟨0, by simp [hQ0]⟩
    · have hlc_ne : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ0
      have hlc_symm : Q.leadingCoeff * (-1) ^ m = Q.leadingCoeff := by
        have hcomp_lc : (reflectOneSub Q).leadingCoeff = Q.leadingCoeff * (-1) ^ m := by
          rw [reflectOneSub_def,
            Polynomial.leadingCoeff_comp (by rw [natDegree_one_sub_X_int]; omega),
            leadingCoeff_one_sub_X_int, hQm]
        rw [hQ_symm] at hcomp_lc
        exact hcomp_lc.symm
      have hm_even : Even m := by
        rcases Nat.even_or_odd m with heven | hodd
        · exact heven
        · rw [hodd.neg_one_pow] at hlc_symm
          exact absurd (show Q.leadingCoeff = 0 by omega) hlc_ne
      obtain ⟨d, rfl⟩ := hm_even
      have hm_eq : d + d = 2 * d := (two_mul d).symm
      set c : ℤ := (-1) ^ d * Q.leadingCoeff
      have hc_ne : c ≠ 0 := mul_ne_zero (pow_ne_zero d (by norm_num)) hlc_ne
      set T : ℤ[X] := Polynomial.C c * Polynomial.X ^ d
      have hT_deg : T.natDegree = d := by
        rw [Polynomial.natDegree_C_mul hc_ne, Polynomial.natDegree_X_pow]
      have hT_lc : T.leadingCoeff = c := by
        rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
          (Polynomial.monic_X_pow d).leadingCoeff, mul_one]
      have hCT_deg : (compQuadFold T).natDegree = d + d := by
        rw [natDegree_compQuadFold, hT_deg, hm_eq]
      have hCT_ne : compQuadFold T ≠ 0 :=
        compQuadFold_injective.ne_iff' (map_zero compQuadFold) |>.mpr
          (Polynomial.leadingCoeff_ne_zero.mp (by rw [hT_lc]; exact hc_ne))
      have hCT_lc : (compQuadFold T).leadingCoeff = Q.leadingCoeff := by
        rw [compQuadFold_apply,
          Polynomial.leadingCoeff_comp (by simp : quadFoldPoly.natDegree ≠ 0),
          leadingCoeff_quadFoldPoly, hT_lc, hT_deg]
        calc ((-1 : ℤ) ^ d * Q.leadingCoeff) * (-1) ^ d
            = ((-1 : ℤ) * (-1)) ^ d * Q.leadingCoeff := by rw [mul_pow]; ring
          _ = Q.leadingCoeff := by norm_num
      set Q₁ : ℤ[X] := Q - compQuadFold T
      have hQ₁_symm : reflectOneSub Q₁ = Q₁ := by
        rw [map_sub, hQ_symm, reflectOneSub_compQuadFold]
      by_cases hQ₁0 : Q₁ = 0
      · exact ⟨T, sub_eq_zero.mp hQ₁0 |>.symm⟩
      · have hdeg_eq : Q.degree = (compQuadFold T).degree := by
          rw [Polynomial.degree_eq_natDegree hQ0, Polynomial.degree_eq_natDegree hCT_ne,
            hQm, hCT_deg]
        have hdeg_lt : Q₁.degree < Q.degree :=
          Polynomial.degree_sub_lt_left hdeg_eq hQ0 hCT_lc.symm
        rw [Polynomial.degree_eq_natDegree hQ₁0, Polynomial.degree_eq_natDegree hQ0,
          Nat.cast_lt] at hdeg_lt
        obtain ⟨R₁, hR₁⟩ := ih Q₁.natDegree (hQm ▸ hdeg_lt) Q₁ rfl hQ₁_symm
        exact ⟨R₁ + T, by rw [map_add, hR₁, sub_add_cancel]⟩

/-- Every reflection-symmetric integer polynomial `P : ℤ[X]` (`reflectOneSub P = P`) equals
`compQuadFold R` for some `R : ℤ[X]` with `2 * R.natDegree = P.natDegree`. -/
theorem exists_compQuadFold_of_reflectOneSub_eq {P : ℤ[X]} (hP : reflectOneSub P = P) :
    ∃ R : ℤ[X], compQuadFold R = P ∧ 2 * R.natDegree = P.natDegree := by
  obtain ⟨R, rfl⟩ := mem_range_compQuadFold_iff.mpr hP
  exact ⟨R, rfl, (natDegree_compQuadFold R).symm⟩

/-- **Quadratic folding identity (squared form)**:
`integerChebyshevConstant (Set.Icc 0 1) ^ 2 = integerChebyshevConstant (Set.Icc 0 (1 / 4))`. -/
theorem integerChebyshevConstant_unitInterval_sq :
    integerChebyshevConstant (Set.Icc 0 1) ^ 2 =
      integerChebyshevConstant (Set.Icc 0 (1 / 4)) := by
  have hK1 : IsCompact (Set.Icc (0 : ℝ) 1) := isCompact_Icc
  have hne1 : (Set.Icc (0 : ℝ) 1).Nonempty := Set.nonempty_Icc.mpr zero_le_one
  have hK4 : IsCompact (Set.Icc (0 : ℝ) (1 / 4)) := isCompact_Icc
  have hne4 : (Set.Icc (0 : ℝ) (1 / 4)).Nonempty := Set.nonempty_Icc.mpr (by norm_num)
  set t₁ := integerChebyshevConstant (Set.Icc 0 1)
  set t₂ := integerChebyshevConstant (Set.Icc 0 (1 / 4))
  have ht₁ : 0 ≤ t₁ := integerChebyshevConstant_nonneg hK1 hne1
  have ht₂ : 0 ≤ t₂ := integerChebyshevConstant_nonneg hK4 hne4
  refine le_antisymm ?_ ?_
  · refine le_integerChebyshevConstant_of_forall_poly hK4 hne4 (sq_nonneg t₁)
      fun D hD R hR hR_deg ↦ ?_
    set P : ℤ[X] := compQuadFold R
    have hP_ne : P ≠ 0 :=
      compQuadFold_injective.ne_iff' (map_zero compQuadFold) |>.mpr hR
    have h2D : 1 ≤ 2 * D := by omega
    have hP_deg : P.natDegree ≤ 2 * D := by
      rw [natDegree_compQuadFold]; exact Nat.mul_le_mul_left 2 hR_deg
    have hle := integerChebyshevConstant_le_rpow_intPolySupNorm hK1 hne1 hP_ne h2D hP_deg
    have hpow := pow_le_of_le_rpow_inv ht₁ (intPolySupNorm_nonneg hK1 P) h2D hle
    rwa [pow_mul, intPolySupNorm_unitInterval_compQuadFold] at hpow
  · have hsqrt_le : Real.sqrt t₂ ≤ t₁ := by
      refine le_integerChebyshevConstant_of_forall_poly hK1 hne1 (Real.sqrt_nonneg t₂)
        fun n hn P hP hP_deg ↦ ?_
      set S : ℤ[X] := P * reflectOneSub P
      have hS_ne : S ≠ 0 :=
        mul_ne_zero hP (reflectOneSub.injective.ne_iff' (map_zero reflectOneSub) |>.mpr hP)
      have hS_symm : reflectOneSub S = S := by
        rw [map_mul, reflectOneSub_reflectOneSub, mul_comm]
      obtain ⟨R, hR_eq, hR_deg2⟩ := exists_compQuadFold_of_reflectOneSub_eq hS_symm
      have hR_ne : R ≠ 0 := by rintro rfl; exact hS_ne (by simpa using hR_eq.symm)
      have hS_deg : S.natDegree ≤ 2 * n := by
        calc S.natDegree
            ≤ P.natDegree + (reflectOneSub P).natDegree := Polynomial.natDegree_mul_le
          _ = P.natDegree + P.natDegree := by rw [natDegree_reflectOneSub]
          _ ≤ n + n := Nat.add_le_add hP_deg hP_deg
          _ = 2 * n := (two_mul n).symm
      have hR_deg : R.natDegree ≤ n := by omega
      have hle_R := integerChebyshevConstant_le_rpow_intPolySupNorm hK4 hne4 hR_ne hn hR_deg
      have hpow_R : t₂ ^ n ≤ intPolySupNorm (Set.Icc 0 (1 / 4)) R :=
        pow_le_of_le_rpow_inv ht₂ (intPolySupNorm_nonneg hK4 R) hn hle_R
      have hS_norm_le : intPolySupNorm (Set.Icc 0 1) S ≤ intPolySupNorm (Set.Icc 0 1) P ^ 2 := by
        calc intPolySupNorm (Set.Icc 0 1) S
            ≤ intPolySupNorm (Set.Icc 0 1) P * intPolySupNorm (Set.Icc 0 1) (reflectOneSub P) :=
              intPolySupNorm_mul_le hK1 P (reflectOneSub P)
          _ = intPolySupNorm (Set.Icc 0 1) P ^ 2 := by
              rw [intPolySupNorm_unitInterval_reflectOneSub, sq]
      have hsq_le : (Real.sqrt t₂ ^ n) ^ 2 ≤ intPolySupNorm (Set.Icc 0 1) P ^ 2 := by
        calc (Real.sqrt t₂ ^ n) ^ 2
            = (Real.sqrt t₂ ^ 2) ^ n := pow_right_comm (Real.sqrt t₂) n 2
          _ = t₂ ^ n := by rw [Real.sq_sqrt ht₂]
          _ ≤ intPolySupNorm (Set.Icc 0 (1 / 4)) R := hpow_R
          _ = intPolySupNorm (Set.Icc 0 1) S := by
              rw [← hR_eq, intPolySupNorm_unitInterval_compQuadFold]
          _ ≤ intPolySupNorm (Set.Icc 0 1) P ^ 2 := hS_norm_le
      exact nonneg_le_nonneg_of_sq_le_sq (intPolySupNorm_nonneg hK1 P) (by rwa [← sq, ← sq])
    calc t₂ = Real.sqrt t₂ ^ 2 := (Real.sq_sqrt ht₂).symm
      _ ≤ t₁ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg t₂) hsqrt_le 2

/-- **Quadratic folding identity (square-root form)**:
`integerChebyshevConstant (Set.Icc 0 1)` equals
`Real.sqrt (integerChebyshevConstant (Set.Icc 0 (1 / 4)))`. -/
theorem integerChebyshevConstant_unitInterval_eq_sqrt :
    integerChebyshevConstant (Set.Icc 0 1) =
      Real.sqrt (integerChebyshevConstant (Set.Icc 0 (1 / 4))) := by
  rw [← integerChebyshevConstant_unitInterval_sq,
    Real.sqrt_sq (integerChebyshevConstant_nonneg isCompact_Icc (Set.nonempty_Icc.mpr zero_le_one))]

end PaperLib.IntegerChebyshev
end
