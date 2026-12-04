module

public import PaperLib.NumberTheory.Analytic.WeylSum.Basic

import PaperLib.Analysis.NonlinearKineticDecoupling.VinogradovMeanValue
import PaperLib.NumberTheory.Analytic.WeylSum.Differencing
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Vinogradov–Bourgain Sharpened Hua and Weyl Inequalities

This module deduces Bourgain's sharpened $L^{k(k+1)}$ Hua moment bound, Bourgain's sharpened
Weyl minor-arc inequality with exponent $(k(k-1))^{-1}$, and the corresponding power-saving
estimate for complete modular exponential sums $S_k(q, a)$ under standard Lean axioms from the
Bourgain–Demeter–Guth Vinogradov Mean Value Theorem
(`MeasureTheory.bourgainDemeterGuth_vinogradovMeanValue_critical`) together with classical Weyl
differencing (`CircleMethod.exists_weyl_inequality`) for $k = 2$.

- **Bourgain's sharpened Hua's lemma** (`CircleMethod.exists_bourgain_hua_bound`):
  stratifies the $2s$-th moment of `CircleMethod.weylSum k X` at $s = k(k+1)/2$ by the $(k-1)$
  lower-degree power-sum differences, bounds each fiber by the Vinogradov count $J_{s, k}(X)$
  via Fourier inversion on $[0, 1]^k$, and applies the critical Bourgain–Demeter–Guth estimate to
  obtain $\int_0^1 |f_k(\xi; X)|^{k(k+1)}\,d\xi \le C X^{k^2 + \varepsilon}$.
- **Bourgain's sharpened Weyl inequality** (`CircleMethod.exists_bourgain_weyl_inequality`):
  reduces $k = 2$ directly to `CircleMethod.exists_weyl_inequality`, and for $k \ge 3$ shifts the
  Weyl sum by $y \in \{1, \dots, X\}$, averages over dual boxes of volume $(2X)^{-k(k-1)/2}$ via
  Abel partial summation and a Dirichlet Fourier kernel, bounds the box-overlap multiplicity from
  rational-approximation spacing on the $(k-1)$-th coordinate, and invokes the degree-$(k-1)$
  critical Bourgain–Demeter–Guth bound to obtain
  $|f_k(\xi; X)| \le C X^{1+\varepsilon}(q^{-1} + X^{-1} + q X^{-k})^{1/(k(k-1))}$.
- **Complete modular sum bound** (`CircleMethod.exists_completeModSum_bourgain_bound`):
  specializes the sharpened Weyl inequality at $X = q$ and $\xi = a/q$ to bound
  $|q^{-1} S_k(q, a)| \le C q^{\varepsilon - 1/(k(k-1))}$.

## Main declarations

- `CircleMethod.exists_bourgain_hua_bound`: Bourgain's sharpened Hua $L^{k(k+1)}$ moment bound
  for `CircleMethod.weylSum k X`.
- `CircleMethod.exists_bourgain_weyl_inequality`: Bourgain's sharpened Weyl inequality for
  `CircleMethod.weylSum k X` at reduced rational approximations $|\xi - a/q| \le q^{-2}$.
- `CircleMethod.exists_completeModSum_bourgain_bound`: Bourgain's power-saving bound for
  normalized complete modular sums $q^{-1} S_k(q, a)$.
-/

public section

namespace CircleMethod

open MeasureTheory Finset Set

/-! ### Orthogonality and twisted Weyl exponential sums -/

private lemma prod_stdExp {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ∏ i ∈ s, stdExp (f i) = stdExp (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [prod_insert ha, sum_insert ha, ih, stdExp_add]

private lemma integral_zero_one_stdExp_int (m : ℤ) :
    ∫ α in (0 : ℝ)..1, stdExp (α * m) = if m = 0 then (1 : ℂ) else 0 := by
  by_cases hm : m = 0
  · subst hm; simp
  · simp only [hm, ↓reduceIte]
    set c : ℂ := 2 * Real.pi * Complex.I * (m : ℂ)
    have hc_ne : c ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero) (Int.cast_ne_zero.mpr hm)
    set F : ℝ → ℂ := fun α ↦ stdExp (α * m) / c
    have hF_deriv : ∀ α ∈ Ioo (0 : ℝ) 1, HasDerivAt F (stdExp (α * m)) α := fun α _ ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ t * (m : ℝ)) (1 * (m : ℝ)) α :=
        (hasDerivAt_id α).mul_const (m : ℝ)
      have hdiv := ((hasDerivAt_stdExp (α * m)).scomp α hlin).div_const c
      have hd : ((1 * (m : ℝ)) • (2 * Real.pi * Complex.I * stdExp (α * m))) / c =
          stdExp (α * m) := by rw [Complex.real_smul]; dsimp [c]; push_cast; field_simp [hc_ne]
      simpa only [Function.comp_def, hd] using hdiv
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      (by dsimp [F]; fun_prop) hF_deriv
      ((by fun_prop : Continuous fun α : ℝ ↦ stdExp (α * m)).intervalIntegrable 0 1)]
    dsimp [F]; simp [one_mul, zero_mul]

private lemma integral_Icc_zero_one_stdExp_int (m : ℤ) :
    ∫ α in Icc (0 : ℝ) 1, stdExp (α * m) = if m = 0 then (1 : ℂ) else 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  exact integral_zero_one_stdExp_int m

private lemma integral_unitCube_prod_stdExp (k : ℕ) (m : Fin k → ℤ) :
    ∫ α in Set.univ.pi (fun _ : Fin k ↦ Icc (0 : ℝ) 1),
      ∏ j : Fin k, stdExp (α j * m j) = if ∀ j : Fin k, m j = 0 then (1 : ℂ) else 0 := by
  have hpi : (volume : Measure (Fin k → ℝ)).restrict (Set.univ.pi (fun _ : Fin k ↦ Icc (0 : ℝ) 1)) =
      Measure.pi (fun _ : Fin k ↦ (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)) := by
    rw [volume_pi]
    exact Measure.restrict_pi_pi (μ := fun _ : Fin k ↦ (volume : Measure ℝ)) _
  rw [hpi, integral_fintype_prod_eq_prod (f := fun j (t : ℝ) ↦ stdExp (t * m j))]
  simp_rw [integral_Icc_zero_one_stdExp_int]
  by_cases h : ∀ j : Fin k, m j = 0
  · simp [h]
  · simp only [h, ↓reduceIte]; push Not at h
    rcases h with ⟨j, hj⟩; exact prod_eq_zero (Finset.mem_univ j) (by simp [hj])

private noncomputable def twistedWeylSum (d N : ℕ) (c : Fin N → ℂ) (α : Fin d → ℝ) : ℂ :=
  ∑ n : Fin N, c n * stdExp (∑ j : Fin d, α j * (((n : ℕ) + 1 : ℕ) : ℝ) ^ ((j : ℕ) + 1))

private lemma twistedWeylSum_add_intCast (d N : ℕ) (c : Fin N → ℂ) (α : Fin d → ℝ)
    (z : Fin d → ℤ) :
    twistedWeylSum d N c (α + fun j ↦ (z j : ℝ)) = twistedWeylSum d N c α := by
  unfold twistedWeylSum
  refine sum_congr rfl fun n _ ↦ congrArg (c n * ·) ?_
  have hsum : ∑ j : Fin d, (α j + (z j : ℝ)) * (((n : ℕ) + 1 : ℕ) : ℝ) ^ ((j : ℕ) + 1) =
      (∑ j : Fin d, α j * (((n : ℕ) + 1 : ℕ) : ℝ) ^ ((j : ℕ) + 1)) +
        ((∑ j : Fin d, z j * (((n : ℕ) + 1 : ℤ) ^ ((j : ℕ) + 1)) : ℤ) : ℝ) := by
    simp only [add_mul, sum_add_distrib, Int.cast_sum, Int.cast_mul, Int.cast_pow,
      Int.cast_add, Int.cast_natCast, Int.cast_one, Nat.cast_add, Nat.cast_one]
  simpa only [Pi.add_apply, hsum] using stdExp_add_intCast _ _

private lemma norm_twistedWeylSum_le {d N : ℕ} {c : Fin N → ℂ} (hc : ∀ n, ‖c n‖ ≤ 1)
    (α : Fin d → ℝ) : ‖twistedWeylSum d N c α‖ ≤ N := by
  calc ‖twistedWeylSum d N c α‖
      ≤ ∑ n : Fin N, ‖c n * stdExp (∑ j : Fin d, α j * (((n : ℕ) + 1 : ℕ) : ℝ) ^ ((j : ℕ) + 1))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _n : Fin N, (1 : ℝ) := sum_le_sum fun n _ ↦ by
        rw [norm_mul, norm_stdExp, mul_one]; exact hc n
    _ = N := by simp

private lemma norm_twistedWeylSum_pow_eq_sum_prod (s d N : ℕ) (c : Fin N → ℂ) (α : Fin d → ℝ) :
    ((‖twistedWeylSum d N c α‖ ^ (2 * s) : ℝ) : ℂ) =
      ∑ p : (Fin s → Fin N) × (Fin s → Fin N),
        (∏ i : Fin s, c (p.1 i) * star (c (p.2 i))) *
          ∏ j : Fin d, stdExp (α j *
            ((((∑ i : Fin s, ((p.1 i : ℕ) + 1) ^ ((j : ℕ) + 1) : ℕ) : ℤ) -
              ((∑ i : Fin s, ((p.2 i : ℕ) + 1) ^ ((j : ℕ) + 1) : ℕ) : ℤ) : ℤ) : ℝ)) := by
  let e : Fin N → ℂ := fun n ↦
    stdExp (∑ j : Fin d, α j * (((n : ℕ) + 1 : ℕ) : ℝ) ^ ((j : ℕ) + 1))
  have hnorm : ((‖twistedWeylSum d N c α‖ ^ (2 * s) : ℝ) : ℂ) =
      (twistedWeylSum d N c α) ^ s * (star (twistedWeylSum d N c α)) ^ s := by
    rw [pow_mul, Complex.ofReal_pow, Complex.ofReal_pow, Complex.star_def, ← Complex.mul_conj',
      mul_pow]
  rw [hnorm, show (twistedWeylSum d N c α) ^ s =
      ∑ x : Fin s → Fin N, ∏ i : Fin s, (c (x i) * e (x i)) by rw [twistedWeylSum, Fintype.sum_pow],
    show (star (twistedWeylSum d N c α)) ^ s =
      ∑ y : Fin s → Fin N, ∏ i : Fin s, (star (c (y i)) * star (e (y i))) by
        rw [twistedWeylSum, star_sum, Fintype.sum_pow]
        exact sum_congr rfl fun _ _ ↦ prod_congr rfl fun _ _ ↦ by rw [star_mul, mul_comm],
    sum_mul_sum, ← Fintype.sum_prod_type']
  refine sum_congr rfl fun p _ ↦ ?_
  simp only [prod_mul_distrib]
  have hphase : (∏ i : Fin s, e (p.1 i)) * (∏ i : Fin s, star (e (p.2 i))) =
      ∏ j : Fin d, stdExp (α j *
        ((((∑ i : Fin s, ((p.1 i : ℕ) + 1) ^ ((j : ℕ) + 1) : ℕ) : ℤ) -
          ((∑ i : Fin s, ((p.2 i : ℕ) + 1) ^ ((j : ℕ) + 1) : ℕ) : ℤ) : ℤ) : ℝ)) := by
    simp only [e, star_stdExp, prod_stdExp, ← stdExp_add]; congr 1
    rw [sum_neg_distrib, ← sub_eq_add_neg,
      sum_comm (s := (Finset.univ : Finset (Fin s))) (t := (Finset.univ : Finset (Fin d))),
      sum_comm (s := (Finset.univ : Finset (Fin s))) (t := (Finset.univ : Finset (Fin d))),
      ← sum_sub_distrib]
    exact sum_congr rfl fun j _ ↦ by push_cast; rw [mul_sub, mul_sum, mul_sum]
  calc (∏ i : Fin s, c (p.1 i)) * (∏ i : Fin s, e (p.1 i)) *
        ((∏ i : Fin s, star (c (p.2 i))) * (∏ i : Fin s, star (e (p.2 i))))
      = ((∏ i : Fin s, c (p.1 i)) * (∏ i : Fin s, star (c (p.2 i)))) *
        ((∏ i : Fin s, e (p.1 i)) * (∏ i : Fin s, star (e (p.2 i)))) := by ring
    _ = _ := by rw [← prod_mul_distrib, hphase]

private lemma integral_norm_twistedWeylSum_pow_le {s d N : ℕ} {c : Fin N → ℂ}
    (hc : ∀ n, ‖c n‖ ≤ 1) :
    ∫ α in Set.univ.pi (fun _ : Fin d ↦ Icc (0 : ℝ) 1),
      ‖twistedWeylSum d N c α‖ ^ (2 * s) ≤ (vinogradovCount s d N : ℝ) := by
  set U : Set (Fin d → ℝ) := Set.univ.pi (fun _ : Fin d ↦ Icc (0 : ℝ) 1)
  have hU_compact : IsCompact U := isCompact_univ_pi fun _ ↦ isCompact_Icc
  set P : Finset ((Fin s → Fin N) × (Fin s → Fin N)) :=
    Finset.univ.filter fun p ↦ ∀ j : Fin d,
      ∑ i : Fin s, ((p.1 i : ℕ) + 1) ^ ((j : ℕ) + 1) =
        ∑ i : Fin s, ((p.2 i : ℕ) + 1) ^ ((j : ℕ) + 1)
  have hnonneg : 0 ≤ ∫ α in U, ‖twistedWeylSum d N c α‖ ^ (2 * s) :=
    integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) _
  have hEqC : ((∫ α in U, ‖twistedWeylSum d N c α‖ ^ (2 * s) : ℝ) : ℂ) =
      ∑ p ∈ P, ∏ i : Fin s, c (p.1 i) * star (c (p.2 i)) := by
    rw [← integral_complex_ofReal]; simp_rw [norm_twistedWeylSum_pow_eq_sum_prod]
    rw [integral_finsetSum]
    · simp_rw [integral_const_mul]; rw [sum_filter]; refine sum_congr rfl fun p _ ↦ ?_
      rw [integral_unitCube_prod_stdExp]
      have hiff : (∀ j : Fin d,
            (((∑ i : Fin s, ((p.1 i : ℕ) + 1) ^ ((j : ℕ) + 1) : ℕ) : ℤ) -
              ((∑ i : Fin s, ((p.2 i : ℕ) + 1) ^ ((j : ℕ) + 1) : ℕ) : ℤ)) = 0) ↔
            (∀ j : Fin d,
              ∑ i : Fin s, ((p.1 i : ℕ) + 1) ^ ((j : ℕ) + 1) =
                ∑ i : Fin s, ((p.2 i : ℕ) + 1) ^ ((j : ℕ) + 1)) :=
        ⟨fun h j ↦ Int.ofNat.inj (sub_eq_zero.mp (h j)), fun h j ↦ by rw [h j, sub_self]⟩
      split_ifs with h1 h2 h2
      · simp
      · exact absurd (hiff.mp h1) h2
      · exact absurd (hiff.mpr h2) h1
      · simp
    · intro p _
      exact (by fun_prop : Continuous fun α : Fin d → ℝ ↦ _).continuousOn.integrableOn_compact
        hU_compact
  rw [show ∫ α in U, ‖twistedWeylSum d N c α‖ ^ (2 * s) =
      ‖((∫ α in U, ‖twistedWeylSum d N c α‖ ^ (2 * s) : ℝ) : ℂ)‖ by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnonneg],
    hEqC, vinogradovCount_def]
  calc ‖∑ p ∈ P, ∏ i : Fin s, c (p.1 i) * star (c (p.2 i))‖
      ≤ ∑ p ∈ P, ‖∏ i : Fin s, c (p.1 i) * star (c (p.2 i))‖ := norm_sum_le _ _
    _ ≤ ∑ _p ∈ P, (1 : ℝ) := sum_le_sum fun p _ ↦ by
        rw [norm_prod]
        exact prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ by
          rw [norm_mul, norm_star]
          exact (mul_le_mul (hc (p.1 i)) (hc (p.2 i)) (norm_nonneg _) zero_le_one).trans_eq
            (mul_one 1)
    _ = (P.card : ℝ) := by simp

/-! ### Bourgain's sharpened Hua's lemma -/

private lemma integral_norm_weylSum_pow_eq_card (s k X : ℕ) :
    ∫ ξ in (0 : ℝ)..1, ‖weylSum k X ξ‖ ^ (2 * s) =
      ((Finset.univ.filter fun p : (Fin s → Fin X) × (Fin s → Fin X) ↦
        ∑ i : Fin s, ((p.1 i : ℕ) + 1) ^ k = ∑ i : Fin s, ((p.2 i : ℕ) + 1) ^ k).card : ℝ) := by
  apply Complex.ofReal_injective; rw [← intervalIntegral.integral_ofReal]
  have hweyl_fin : ∀ ξ : ℝ,
      weylSum k X ξ = ∑ n : Fin X, stdExp (ξ * (((n : ℕ) + 1 : ℕ) : ℝ) ^ k) := fun ξ ↦ by
    rw [weylSum_def]; symm
    refine sum_nbij (fun n : Fin X ↦ (n : ℕ) + 1)
      (fun n _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun _ _ _ _ h ↦ Fin.ext (Nat.add_right_cancel h)) ?_ (fun _ _ ↦ rfl)
    intro m hm; rw [mem_coe, Finset.mem_Icc] at hm
    exact ⟨⟨m - 1, by omega⟩, mem_coe.mpr (Finset.mem_univ _), by dsimp; omega⟩
  have hexpand : ∀ ξ : ℝ, ((‖weylSum k X ξ‖ ^ (2 * s) : ℝ) : ℂ) =
      ∑ p : (Fin s → Fin X) × (Fin s → Fin X),
        stdExp (ξ * ((((∑ i : Fin s, ((p.1 i : ℕ) + 1) ^ k : ℕ) : ℤ) -
          ((∑ i : Fin s, ((p.2 i : ℕ) + 1) ^ k : ℕ) : ℤ) : ℤ) : ℝ)) := fun ξ ↦ by
    let e : Fin X → ℂ := fun n ↦ stdExp (ξ * (((n : ℕ) + 1 : ℕ) : ℝ) ^ k)
    have hnorm : ((‖weylSum k X ξ‖ ^ (2 * s) : ℝ) : ℂ) =
        (weylSum k X ξ) ^ s * (star (weylSum k X ξ)) ^ s := by
      rw [pow_mul, Complex.ofReal_pow, Complex.ofReal_pow, Complex.star_def, ← Complex.mul_conj',
        mul_pow]
    rw [hnorm, show (weylSum k X ξ) ^ s = ∑ x : Fin s → Fin X, ∏ i : Fin s, e (x i) by
        rw [hweyl_fin, Fintype.sum_pow],
      show (star (weylSum k X ξ)) ^ s = ∑ y : Fin s → Fin X, ∏ i : Fin s, star (e (y i)) by
        rw [hweyl_fin, star_sum, Fintype.sum_pow],
      sum_mul_sum, ← Fintype.sum_prod_type']
    refine sum_congr rfl fun p _ ↦ ?_
    simp only [e, star_stdExp, prod_stdExp, ← stdExp_add]; congr 1
    simp only [sum_neg_distrib, ← sub_eq_add_neg, ← mul_sum]; push_cast; ring
  simp_rw [hexpand]
  rw [intervalIntegral.integral_finsetSum fun p _ ↦ (by fun_prop : Continuous fun ξ : ℝ ↦
    stdExp (ξ * ((((∑ i : Fin s, ((p.1 i : ℕ) + 1) ^ k : ℕ) : ℤ) -
      ((∑ i : Fin s, ((p.2 i : ℕ) + 1) ^ k : ℕ) : ℤ) : ℤ) : ℝ))).intervalIntegrable 0 1]
  simp_rw [integral_zero_one_stdExp_int]
  rw [card_filter, Nat.cast_sum (R := ℝ), Complex.ofReal_sum]
  refine sum_congr rfl fun p _ ↦ ?_
  have hiff : (((∑ i : Fin s, ((p.1 i : ℕ) + 1) ^ k : ℕ) : ℤ) -
        ((∑ i : Fin s, ((p.2 i : ℕ) + 1) ^ k : ℕ) : ℤ) = 0) ↔
        (∑ i : Fin s, ((p.1 i : ℕ) + 1) ^ k = ∑ i : Fin s, ((p.2 i : ℕ) + 1) ^ k) :=
    ⟨fun h ↦ Int.ofNat.inj (sub_eq_zero.mp h), fun h ↦ by rw [h, sub_self]⟩
  split_ifs with h1 h2 h2
  · simp
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · simp

private lemma card_fiber_le_vinogradovCount (s k X : ℕ) (h : Fin k → ℤ) :
    ((Finset.univ.filter fun p : (Fin s → Fin X) × (Fin s → Fin X) ↦
      ∀ j : Fin k,
        (((∑ i : Fin s, ((p.1 i : ℕ) + 1) ^ ((j : ℕ) + 1) : ℕ) : ℤ) -
          ((∑ i : Fin s, ((p.2 i : ℕ) + 1) ^ ((j : ℕ) + 1) : ℕ) : ℤ)) = h j).card : ℝ) ≤
      (vinogradovCount s k X : ℝ) := by
  set U : Set (Fin k → ℝ) := Set.univ.pi (fun _ : Fin k ↦ Icc (0 : ℝ) 1)
  have hU_compact : IsCompact U := isCompact_univ_pi fun _ ↦ isCompact_Icc
  set F : Finset ((Fin s → Fin X) × (Fin s → Fin X)) :=
    Finset.univ.filter fun p ↦ ∀ j : Fin k,
      (((∑ i : Fin s, ((p.1 i : ℕ) + 1) ^ ((j : ℕ) + 1) : ℕ) : ℤ) -
        ((∑ i : Fin s, ((p.2 i : ℕ) + 1) ^ ((j : ℕ) + 1) : ℕ) : ℤ)) = h j
  have hcardC : ((F.card : ℝ) : ℂ) =
      ∫ α in U, ((‖weylExponentialSum k X α‖ ^ (2 * s) : ℝ) : ℂ) *
          ∏ j : Fin k, stdExp (-(α j * (h j : ℝ))) := by
    have hpt : ∀ α : Fin k → ℝ,
        ((‖weylExponentialSum k X α‖ ^ (2 * s) : ℝ) : ℂ) *
            ∏ j : Fin k, stdExp (-(α j * (h j : ℝ))) =
          ∑ p : (Fin s → Fin X) × (Fin s → Fin X),
            ∏ j : Fin k, stdExp (α j *
              (((((∑ i : Fin s, ((p.1 i : ℕ) + 1) ^ ((j : ℕ) + 1) : ℕ) : ℤ) -
                ((∑ i : Fin s, ((p.2 i : ℕ) + 1) ^ ((j : ℕ) + 1) : ℕ) : ℤ)) - h j : ℤ) : ℝ)) := by
      intro α
      have htw1 : twistedWeylSum k X (fun _ ↦ 1) α = weylExponentialSum k X α := by
        rw [twistedWeylSum, weylExponentialSum_def]
        exact sum_congr rfl fun n _ ↦ by rw [one_mul, stdExp_def]; congr 1; push_cast; rfl
      rw [← htw1, norm_twistedWeylSum_pow_eq_sum_prod s k X (fun _ ↦ 1) α, sum_mul]
      refine sum_congr rfl fun p _ ↦ ?_
      rw [show (∏ _i : Fin s, (1 : ℂ) * star (1 : ℂ)) = 1 by simp, one_mul, ← prod_mul_distrib]
      exact prod_congr rfl fun j _ ↦ by rw [← stdExp_add]; congr 1; push_cast; ring
    simp_rw [hpt]
    rw [integral_finsetSum]
    · rw [card_filter, Nat.cast_sum (R := ℝ), Complex.ofReal_sum]
      refine sum_congr rfl fun p _ ↦ ?_
      rw [integral_unitCube_prod_stdExp]
      have hiff : (∀ j : Fin k,
            (((∑ i : Fin s, ((p.1 i : ℕ) + 1) ^ ((j : ℕ) + 1) : ℕ) : ℤ) -
              ((∑ i : Fin s, ((p.2 i : ℕ) + 1) ^ ((j : ℕ) + 1) : ℕ) : ℤ)) - h j = 0) ↔
            (∀ j : Fin k,
              (((∑ i : Fin s, ((p.1 i : ℕ) + 1) ^ ((j : ℕ) + 1) : ℕ) : ℤ) -
                ((∑ i : Fin s, ((p.2 i : ℕ) + 1) ^ ((j : ℕ) + 1) : ℕ) : ℤ)) = h j) := by
        simp only [sub_eq_zero]
      split_ifs with h1 h2 h2
      · simp
      · exact absurd (hiff.mpr h1) h2
      · exact absurd (hiff.mp h2) h1
      · simp
    · intro p _
      exact (by fun_prop : Continuous fun α : Fin k → ℝ ↦ _).continuousOn.integrableOn_compact
        hU_compact
  rw [show (F.card : ℝ) = ‖((F.card : ℝ) : ℂ)‖ by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)], hcardC]
  calc ‖∫ α in U, ((‖weylExponentialSum k X α‖ ^ (2 * s) : ℝ) : ℂ) *
            ∏ j : Fin k, stdExp (-(α j * (h j : ℝ)))‖
      ≤ ∫ α in U, ‖((‖weylExponentialSum k X α‖ ^ (2 * s) : ℝ) : ℂ) *
            ∏ j : Fin k, stdExp (-(α j * (h j : ℝ)))‖ := norm_integral_le_integral_norm _
    _ = ∫ α in U, ‖weylExponentialSum k X α‖ ^ (2 * s) :=
        setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun α _ ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (pow_nonneg (norm_nonneg _) _), norm_prod]; simp
    _ = (vinogradovCount s k X : ℝ) := integral_norm_weylExponentialSum_pow_eq_vinogradovCount s k X

/-- Bourgain's sharpened Hua's lemma: for every degree $k \ge 2$ and $\varepsilon > 0$, there
exists $C > 0$ such that for all $X \ge 1$,
$\int_0^1 |f_k(\xi; X)|^{k(k+1)}\,d\xi \le C X^{k^2 + \varepsilon}$. -/
theorem exists_bourgain_hua_bound {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ X : ℕ, 1 ≤ X →
      ∫ ξ in (0 : ℝ)..1, ‖weylSum k X ξ‖ ^ (k * (k + 1)) ≤
        C * (X : ℝ) ^ (((k * k : ℕ) : ℝ) + ε) := by
  set s : ℕ := vinogradovCritical k
  obtain ⟨C₀, hC₀_pos, hbdg⟩ :=
    bourgainDemeterGuth_vinogradovMeanValue_critical (k := k) (by omega) hε
  refine ⟨((2 * s + 1 : ℕ) : ℝ) ^ (k - 1) * C₀, by positivity, fun X hX ↦ ?_⟩
  have hX_pos : (0 : ℝ) < X := Nat.cast_pos.mpr hX
  rw [← two_mul_vinogradovCritical k, integral_norm_weylSum_pow_eq_card s k X]
  set S_k : Finset ((Fin s → Fin X) × (Fin s → Fin X)) :=
    Finset.univ.filter fun p ↦
      ∑ i : Fin s, ((p.1 i : ℕ) + 1) ^ k = ∑ i : Fin s, ((p.2 i : ℕ) + 1) ^ k
  set φ : (Fin s → Fin X) × (Fin s → Fin X) → (Fin (k - 1) → ℤ) := fun p j ↦
    ((∑ i : Fin s, ((p.1 i : ℕ) + 1) ^ ((j : ℕ) + 1) : ℕ) : ℤ) -
      ((∑ i : Fin s, ((p.2 i : ℕ) + 1) ^ ((j : ℕ) + 1) : ℕ) : ℤ)
  set H : Finset (Fin (k - 1) → ℤ) := Fintype.piFinset fun j : Fin (k - 1) ↦
    Finset.Icc (-((s * X ^ ((j : ℕ) + 1) : ℕ) : ℤ)) ((s * X ^ ((j : ℕ) + 1) : ℕ) : ℤ)
  have hmaps : ∀ p ∈ S_k, φ p ∈ H := fun p _ ↦ by
    rw [Fintype.mem_piFinset]; intro j; rw [Finset.mem_Icc]
    have hsum_nat : ∀ x : Fin s → Fin X,
        ∑ i : Fin s, ((x i : ℕ) + 1) ^ ((j : ℕ) + 1) ≤ s * X ^ ((j : ℕ) + 1) := fun x ↦
      (sum_le_sum fun i _ ↦ Nat.pow_le_pow_left (x i).isLt _).trans_eq (by simp)
    set a₁ : ℕ := ∑ i : Fin s, ((p.1 i : ℕ) + 1) ^ ((j : ℕ) + 1)
    set a₂ : ℕ := ∑ i : Fin s, ((p.2 i : ℕ) + 1) ^ ((j : ℕ) + 1)
    set M : ℕ := s * X ^ ((j : ℕ) + 1)
    have h1 : a₁ ≤ M := hsum_nat p.1
    have h2 : a₂ ≤ M := hsum_nat p.2
    change -(M : ℤ) ≤ (a₁ : ℤ) - (a₂ : ℤ) ∧ (a₁ : ℤ) - (a₂ : ℤ) ≤ (M : ℤ)
    omega
  have hstrat : (S_k.card : ℝ) = ∑ h ∈ H, ((S_k.filter fun p ↦ φ p = h).card : ℝ) := by
    exact_mod_cast card_eq_sum_card_fiberwise hmaps
  have hfiber_le : ∀ h ∈ H,
      ((S_k.filter fun p ↦ φ p = h).card : ℝ) ≤ (vinogradovCount s k X : ℝ) := fun h _ ↦ by
    let h' : Fin k → ℤ := fun j ↦ if hj : (j : ℕ) < k - 1 then h ⟨j, hj⟩ else 0
    have hsub : (S_k.filter fun p ↦ φ p = h) ⊆
        Finset.univ.filter (fun p : (Fin s → Fin X) × (Fin s → Fin X) ↦
          ∀ j : Fin k,
            (((∑ i : Fin s, ((p.1 i : ℕ) + 1) ^ ((j : ℕ) + 1) : ℕ) : ℤ) -
              ((∑ i : Fin s, ((p.2 i : ℕ) + 1) ^ ((j : ℕ) + 1) : ℕ) : ℤ)) = h' j) := by
      intro p hp; simp only [mem_filter, Finset.mem_univ, true_and, S_k] at hp ⊢
      intro j; dsimp only [h']; split_ifs with hj
      · exact congrFun hp.2 ⟨(j : ℕ), hj⟩
      · rw [show (j : ℕ) + 1 = k by omega, hp.1, sub_self]
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
      (card_fiber_le_vinogradovCount s k X h')
  have hH_card : (H.card : ℝ) ≤
      ((2 * s + 1 : ℕ) : ℝ) ^ (k - 1) * (X : ℝ) ^ vinogradovCritical (k - 1) := by
    have hH_nat : H.card ≤ (2 * s + 1) ^ (k - 1) * X ^ vinogradovCritical (k - 1) := by
      rw [Fintype.card_piFinset]
      calc ∏ j : Fin (k - 1),
              (Finset.Icc (-((s * X ^ ((j : ℕ) + 1) : ℕ) : ℤ))
                ((s * X ^ ((j : ℕ) + 1) : ℕ) : ℤ)).card
          ≤ ∏ j : Fin (k - 1), ((2 * s + 1) * X ^ ((j : ℕ) + 1)) :=
            prod_le_prod fun j _ ↦ by
              rw [Int.card_Icc]
              have hpow1 : 1 ≤ X ^ ((j : ℕ) + 1) := Nat.one_le_pow _ _ hX
              have hmul : (2 * s + 1) * X ^ ((j : ℕ) + 1) =
                  2 * (s * X ^ ((j : ℕ) + 1)) + X ^ ((j : ℕ) + 1) := by ring
              omega
        _ = (2 * s + 1) ^ (k - 1) * X ^ vinogradovCritical (k - 1) := by
            rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, prod_pow_eq_pow_sum,
              sum_fin_add_one_eq_vinogradovCritical]
    exact_mod_cast hH_nat
  have hcrit_sum : vinogradovCritical (k - 1) + s = k * k := by
    have h1 := two_mul_vinogradovCritical (k - 1); have h2 := two_mul_vinogradovCritical k
    rw [show k - 1 + 1 = k by omega] at h1
    have : (k - 1) * k + k * (k + 1) = 2 * (k * k) := by zify [show 1 ≤ k by omega]; ring
    omega
  have hexp_eq : (X : ℝ) ^ vinogradovCritical (k - 1) * (X : ℝ) ^ ((s : ℝ) + ε) =
      (X : ℝ) ^ (((k * k : ℕ) : ℝ) + ε) := by
    rw [← Real.rpow_natCast (X : ℝ), ← Real.rpow_add hX_pos]; congr 1
    have hcast : ((vinogradovCritical (k - 1) : ℕ) : ℝ) + (s : ℝ) = ((k * k : ℕ) : ℝ) := by
      exact_mod_cast hcrit_sum
    linarith
  calc (S_k.card : ℝ) = ∑ h ∈ H, ((S_k.filter fun p ↦ φ p = h).card : ℝ) := hstrat
    _ ≤ (H.card : ℝ) * (vinogradovCount s k X : ℝ) := (sum_le_sum hfiber_le).trans_eq (by simp)
    _ ≤ (((2 * s + 1 : ℕ) : ℝ) ^ (k - 1) * (X : ℝ) ^ vinogradovCritical (k - 1)) *
          (C₀ * (X : ℝ) ^ ((s : ℝ) + ε)) :=
        mul_le_mul hH_card (hbdg X hX) (Nat.cast_nonneg _) (by positivity)
    _ = (((2 * s + 1 : ℕ) : ℝ) ^ (k - 1) * C₀) * (X : ℝ) ^ (((k * k : ℕ) : ℝ) + ε) := by
        rw [← hexp_eq]; ring

/-! ### Kernel integrals, weighted Hölder, Abel summation, and torus folding -/

private lemma measurable_expSumCap (Y : ℝ) : Measurable (Real.expSumCap Y) := by
  rw [show Real.expSumCap Y = fun β ↦ if Real.distInt β = 0 then Y else min Y (Real.distInt β)⁻¹
    from funext (Real.expSumCap_def Y)]
  exact Measurable.ite (Real.continuous_distInt.measurable (measurableSet_singleton 0))
    measurable_const (measurable_const.min Real.continuous_distInt.measurable.inv)

private lemma integrableOn_expSumCap_Icc {Y : ℝ} (hY : 0 ≤ Y) :
    IntegrableOn (Real.expSumCap Y) (Icc (0 : ℝ) 1) :=
  Integrable.of_bound (measurable_expSumCap Y).aestronglyMeasurable Y
    (Filter.Eventually.of_forall fun β ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.expSumCap_nonneg hY β)]
      exact Real.expSumCap_le_left Y β)

private lemma integral_Icc_expSumCap_bounds {X : ℕ} (hX : 1 ≤ X) :
    2 ≤ ∫ β in Icc (0 : ℝ) 1, Real.expSumCap (2 * (X : ℝ)) β ∧
      ∫ β in Icc (0 : ℝ) 1, Real.expSumCap (2 * (X : ℝ)) β ≤ 2 * (1 + Real.log (X : ℝ)) := by
  set Y : ℝ := 2 * (X : ℝ)
  have hY2 : 2 ≤ Y := by dsimp [Y]; linarith [show (1 : ℝ) ≤ X from Nat.one_le_cast.mpr hX]
  have hY_pos : 0 < Y := by linarith
  refine ⟨?_, ?_⟩
  · calc (2 : ℝ) = ∫ _β in Icc (0 : ℝ) 1, (2 : ℝ) := by simp
      _ ≤ ∫ β in Icc (0 : ℝ) 1, Real.expSumCap Y β :=
          setIntegral_mono_on (continuous_const.continuousOn.integrableOn_Icc)
            (integrableOn_expSumCap_Icc hY_pos.le) measurableSet_Icc fun β _ ↦ by
              by_cases h0 : Real.distInt β = 0
              · rwa [Real.expSumCap_of_distInt_eq_zero h0]
              · have hpos : 0 < Real.distInt β :=
                  lt_of_le_of_ne (Real.distInt_nonneg β) (Ne.symm h0)
                rw [Real.expSumCap_of_distInt_pos hpos]
                refine le_min hY2 ?_
                rw [le_inv_comm₀ two_pos hpos]; linarith [Real.distInt_le_half β]
  · have hY_inv_pos : 0 < Y⁻¹ := inv_pos.mpr hY_pos
    have hY_inv_le : Y⁻¹ ≤ 1 / 2 := by
      rw [inv_le_comm₀ hY_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
    have hint_01 : IntervalIntegrable (Real.expSumCap Y) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact (integrableOn_expSumCap_Icc hY_pos.le).mono_set Ioc_subset_Icc_self
    have hint_0h := hint_01.mono_set (uIcc_subset_uIcc (by norm_num) (by norm_num) :
      uIcc 0 (1 / 2 : ℝ) ⊆ uIcc 0 1)
    have hint_h1 := hint_01.mono_set (uIcc_subset_uIcc (by norm_num) (by norm_num) :
      uIcc (1 / 2 : ℝ) 1 ⊆ uIcc 0 1)
    have hmem_inv : Y⁻¹ ∈ uIcc (0 : ℝ) (1 / 2) := by
      rw [Set.uIcc_of_le (by norm_num)]; exact ⟨hY_inv_pos.le, hY_inv_le⟩
    have hint_0i := hint_0h.mono_set (uIcc_subset_uIcc left_mem_uIcc hmem_inv)
    have hint_ih := hint_0h.mono_set (uIcc_subset_uIcc hmem_inv right_mem_uIcc)
    have hsym : ∫ β in (1 / 2 : ℝ)..1, Real.expSumCap Y β =
        ∫ β in (0 : ℝ)..(1 / 2), Real.expSumCap Y β := by
      have hcomp := intervalIntegral.integral_comp_sub_left (Real.expSumCap Y) (1 : ℝ)
        (a := (0 : ℝ)) (b := (1 / 2 : ℝ))
      have hper : ∀ β : ℝ, Real.expSumCap Y (1 - β) = Real.expSumCap Y β := fun β ↦ by
        rw [show (1 : ℝ) - β = -(β - (1 : ℤ)) by push_cast; ring,
          Real.expSumCap_neg_right, Real.expSumCap_sub_intCast_right]
      simp_rw [hper] at hcomp; norm_num at hcomp; exact hcomp.symm
    have hpart1 : ∫ β in (0 : ℝ)..Y⁻¹, Real.expSumCap Y β ≤ 1 :=
      (intervalIntegral.integral_mono_on hY_inv_pos.le hint_0i intervalIntegrable_const
        fun β _ ↦ Real.expSumCap_le_left Y β).trans_eq (by simp [inv_mul_cancel₀ hY_pos.ne'])
    have hpart2 : ∫ β in Y⁻¹..(1 / 2 : ℝ), Real.expSumCap Y β ≤ Real.log (X : ℝ) := by
      have hinv_int : IntervalIntegrable (fun β : ℝ ↦ β⁻¹) volume Y⁻¹ (1 / 2) :=
        ContinuousOn.intervalIntegrable fun β hβ ↦ by
          rw [uIcc_of_le hY_inv_le] at hβ
          exact (continuousAt_inv₀ (lt_of_lt_of_le hY_inv_pos hβ.1).ne').continuousWithinAt
      have hdist : ∀ β : ℝ, 0 ≤ β → β ≤ 1 / 2 → Real.distInt β = β := fun β h0 h1 ↦ by
        refine le_antisymm ((Real.distInt_le_abs_sub_int β 0).trans (by simp [abs_of_nonneg h0])) ?_
        obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq β; rw [hm]
        rcases le_or_gt m 0 with hm0 | hm1
        · have : (m : ℝ) ≤ 0 := by exact_mod_cast hm0
          rw [abs_of_nonneg (by linarith)]; linarith
        · have : (1 : ℝ) ≤ m := by exact_mod_cast hm1
          rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
      calc ∫ β in Y⁻¹..(1 / 2 : ℝ), Real.expSumCap Y β
          ≤ ∫ β in Y⁻¹..(1 / 2 : ℝ), β⁻¹ :=
            intervalIntegral.integral_mono_on hY_inv_le hint_ih hinv_int fun β hβ ↦ by
              have hβ_pos : 0 < β := lt_of_lt_of_le hY_inv_pos hβ.1
              have hd := hdist β hβ_pos.le hβ.2
              exact (Real.expSumCap_le_inv_distInt (hd.symm ▸ hβ_pos)).trans_eq (by rw [hd])
        _ = Real.log ((1 / 2 : ℝ) / Y⁻¹) := integral_inv_of_pos hY_inv_pos (by norm_num)
        _ = Real.log (X : ℝ) := by congr 1; dsimp [Y]; field_simp
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      ← intervalIntegral.integral_add_adjacent_intervals hint_0h hint_h1, hsym,
      ← intervalIntegral.integral_add_adjacent_intervals hint_0i hint_ih]
    linarith

private lemma weighted_holder_Icc {w g : ℝ → ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hw_meas : Measurable w) (hg_cont : Continuous g) (hw_nn : ∀ β, 0 ≤ w β)
    (hw_bd : ∃ M, ∀ β, w β ≤ M) (hg_nn : ∀ β, 0 ≤ g β)
    (hL_pos : 0 < ∫ β in Icc (0 : ℝ) 1, w β) :
    (∫ β in Icc (0 : ℝ) 1, w β * g β) ^ m ≤
      (∫ β in Icc (0 : ℝ) 1, w β) ^ (m - 1) * ∫ β in Icc (0 : ℝ) 1, w β * g β ^ m := by
  obtain ⟨M, hM⟩ := hw_bd; have hM_nn : 0 ≤ M := (hw_nn 0).trans (hM 0)
  have hw_int : IntegrableOn w (Icc (0 : ℝ) 1) :=
    Integrable.of_bound hw_meas.aestronglyMeasurable M (Filter.Eventually.of_forall fun β ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hw_nn β)]; exact hM β)
  obtain ⟨G, hG⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont.continuousOn
  have hg_le : ∀ β ∈ Icc (0 : ℝ) 1, g β ≤ G := fun β hβ ↦ by
    have := hG β hβ; rwa [Real.norm_eq_abs, abs_of_nonneg (hg_nn β)] at this
  have hwg_int : IntegrableOn (fun β ↦ w β * g β) (Icc (0 : ℝ) 1) := by
    refine Integrable.of_bound (hw_meas.mul hg_cont.measurable).aestronglyMeasurable (M * G) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with β hβ
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw_nn β) (hg_nn β))]
    exact mul_le_mul (hM β) (hg_le β hβ) (hg_nn β) hM_nn
  have hwgm_int : IntegrableOn (fun β ↦ w β * g β ^ m) (Icc (0 : ℝ) 1) := by
    refine Integrable.of_bound
      (hw_meas.mul (hg_cont.measurable.pow_const m)).aestronglyMeasurable (M * G ^ m) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with β hβ
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw_nn β) (pow_nonneg (hg_nn β) m))]
    exact mul_le_mul (hM β) (pow_le_pow_left₀ (hg_nn β) (hg_le β hβ) m)
      (pow_nonneg (hg_nn β) m) hM_nn
  set L : ℝ := ∫ β in Icc (0 : ℝ) 1, w β
  set I : ℝ := ∫ β in Icc (0 : ℝ) 1, w β * g β
  set A : ℝ := ∫ β in Icc (0 : ℝ) 1, w β * g β ^ m
  have hI_nn : 0 ≤ I := integral_nonneg fun β ↦ mul_nonneg (hw_nn β) (hg_nn β)
  have hA_nn : 0 ≤ A := integral_nonneg fun β ↦ mul_nonneg (hw_nn β) (pow_nonneg (hg_nn β) m)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  set p1 : ℝ := 1 / (m : ℝ); set p2 : ℝ := ((m - 1 : ℕ) : ℝ) / (m : ℝ)
  have hp_sum : p1 + p2 = 1 := by
    dsimp [p1, p2]; rw [Nat.cast_sub hm, Nat.cast_one]; field_simp [hm_pos.ne']; ring
  have hyoung : ∀ t : ℝ, 0 < t → t ^ (m - 1) * I ≤ p1 * A + p2 * t ^ m * L := fun t ht ↦ by
    have hpt : ∀ β : ℝ,
        t ^ (m - 1) * (w β * g β) ≤ p1 * (w β * g β ^ m) + p2 * t ^ m * w β := fun β ↦ by
      have hy := Real.geom_mean_le_arith_mean2_weighted (by dsimp [p1]; positivity)
        (by dsimp [p2]; positivity) (pow_nonneg (hg_nn β) m) (pow_nonneg ht.le m) hp_sum
      have hlhs1 : (g β ^ m) ^ p1 = g β := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (hg_nn β)]
        dsimp [p1]; rw [mul_one_div_cancel hm_pos.ne', Real.rpow_one]
      have hlhs2 : (t ^ m) ^ p2 = t ^ (m - 1) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le, ← Real.rpow_natCast]
        congr 1; dsimp [p2]; field_simp [hm_pos.ne']
      rw [hlhs1, hlhs2] at hy; linarith [mul_le_mul_of_nonneg_left hy (hw_nn β)]
    have hmono := setIntegral_mono_on (hwg_int.const_mul (t ^ (m - 1)))
      ((hwgm_int.const_mul p1).add (hw_int.const_mul (p2 * t ^ m)))
      measurableSet_Icc (fun β _ ↦ hpt β)
    dsimp only [Pi.add_apply] at hmono
    rw [integral_const_mul, integral_add (hwgm_int.const_mul p1) (hw_int.const_mul (p2 * t ^ m)),
      integral_const_mul, integral_const_mul] at hmono
    exact hmono
  rcases hA_nn.eq_or_lt with hA0 | hA_pos
  · have hI0 : I = 0 := by
      by_contra hIne
      set t : ℝ := I / (2 * L)
      have ht_pos : 0 < t := div_pos (lt_of_le_of_ne hI_nn (Ne.symm hIne)) (mul_pos two_pos hL_pos)
      have hyt := hyoung t ht_pos
      rw [← hA0, mul_zero, zero_add,
        show t ^ m = t ^ (m - 1) * t by rw [← pow_succ, Nat.sub_add_cancel hm]] at hyt
      have hle : I ≤ p2 * t * L := le_of_mul_le_mul_left (by linarith) (pow_pos ht_pos _)
      have htL : t * L = I / 2 := by dsimp [t]; field_simp [hL_pos.ne']
      have : 0 ≤ p1 := by dsimp [p1]; positivity
      nlinarith
    rw [hI0, zero_pow (Nat.ne_zero_of_lt hm)]
    exact mul_nonneg (pow_nonneg hL_pos.le _) hA_nn
  · set t : ℝ := (A / L) ^ p1
    have ht_pos : 0 < t := Real.rpow_pos_of_pos (div_pos hA_pos hL_pos) p1
    have htm : t ^ m = A / L := by
      dsimp [t]; rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hA_pos hL_pos).le]
      dsimp [p1]; rw [one_div_mul_cancel hm_pos.ne', Real.rpow_one]
    have hyt := hyoung t ht_pos
    rw [htm, mul_assoc, div_mul_cancel₀ _ hL_pos.ne', ← add_mul, hp_sum, one_mul] at hyt
    have hpow := pow_le_pow_left₀ (mul_nonneg (pow_nonneg ht_pos.le _) hI_nn) hyt m
    rw [mul_pow, ← pow_mul, mul_comm (m - 1) m, pow_mul, htm, div_pow, div_mul_eq_mul_div,
      div_le_iff₀ (pow_pos hL_pos _),
      show A ^ m = A ^ (m - 1) * A by rw [← pow_succ, Nat.sub_add_cancel hm]] at hpow
    exact le_of_mul_le_mul_left (by linarith) (pow_pos hA_pos _)

private lemma abel_summation_Icc {A B : ℕ} (hAB : A ≤ B) (w a : ℕ → ℂ) :
    ∑ m ∈ Finset.Icc A B, w m * a m =
      w B * (∑ m ∈ Finset.Icc A B, a m) +
        ∑ u ∈ Finset.Ico A B, (w u - w (u + 1)) * (∑ m ∈ Finset.Icc A u, a m) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hAB; clear hAB
  induction d with
  | zero => simp
  | succ d ih =>
    have hIcc : Finset.Icc A (A + (d + 1)) = insert (A + d + 1) (Finset.Icc A (A + d)) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hIco : Finset.Ico A (A + (d + 1)) = insert (A + d) (Finset.Ico A (A + d)) := by
      ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIcc, sum_insert (by simp only [Finset.mem_Icc]; omega),
      sum_insert (by simp only [Finset.mem_Icc]; omega),
      hIco, sum_insert (by simp only [Finset.mem_Ico]; omega), ih,
      show A + (d + 1) = A + d + 1 by omega]
    ring

private lemma integral_Icc_dirichlet_kernel_mul {A u N : ℕ} (hA : 1 ≤ A) (hu : u ≤ N)
    (a : ℕ → ℂ) :
    ∑ m ∈ Finset.Icc A u, a m =
      ∫ β in Icc (0 : ℝ) 1,
        (∑ t ∈ Finset.Icc A u, stdExp (-(β * (t : ℝ)))) *
          (∑ m ∈ Finset.Icc 1 N, stdExp (β * (m : ℝ)) * a m) := by
  have hexpand : ∀ β : ℝ,
      (∑ t ∈ Finset.Icc A u, stdExp (-(β * (t : ℝ)))) *
          (∑ m ∈ Finset.Icc 1 N, stdExp (β * (m : ℝ)) * a m) =
        ∑ m ∈ Finset.Icc 1 N, ∑ t ∈ Finset.Icc A u,
          a m * stdExp (β * (((m : ℤ) - (t : ℤ) : ℤ) : ℝ)) := fun β ↦ by
    rw [sum_mul_sum, sum_comm]
    refine sum_congr rfl fun m _ ↦ sum_congr rfl fun t _ ↦ ?_
    rw [show stdExp (-(β * (t : ℝ))) * (stdExp (β * (m : ℝ)) * a m) =
      a m * (stdExp (β * (m : ℝ)) * stdExp (-(β * (t : ℝ)))) by ring, ← stdExp_add]
    congr 2; push_cast; ring
  simp_rw [hexpand]
  rw [integral_finsetSum _ fun m _ ↦ (by fun_prop : Continuous _).continuousOn.integrableOn_Icc]
  have heval : ∀ m ∈ Finset.Icc 1 N,
      ∫ β in Icc (0 : ℝ) 1,
          (∑ t ∈ Finset.Icc A u, a m * stdExp (β * (((m : ℤ) - (t : ℤ) : ℤ) : ℝ))) =
        if m ∈ Finset.Icc A u then a m else 0 := fun m _ ↦ by
    rw [integral_finsetSum _ (fun t _ ↦ (by fun_prop : Continuous _).continuousOn.integrableOn_Icc)]
    simp_rw [integral_const_mul, integral_Icc_zero_one_stdExp_int]
    have hsum : ∑ t ∈ Finset.Icc A u, a m * (if (m : ℤ) - (t : ℤ) = 0 then (1 : ℂ) else 0) =
        ∑ t ∈ Finset.Icc A u, if t = m then a m else 0 := sum_congr rfl fun t _ ↦ by
      have hiff : (m : ℤ) - (t : ℤ) = 0 ↔ t = m := by omega
      split_ifs with h1 h2 h2
      · simp
      · exact absurd (hiff.mp h1) h2
      · exact absurd (hiff.mpr h2) h1
      · simp
    rw [hsum, sum_ite_eq']
  rw [sum_congr rfl heval, ← sum_filter]
  exact sum_congr (by ext m; simp only [mem_filter, Finset.mem_Icc]; omega) fun _ _ ↦ rfl

private lemma norm_dirichlet_kernel_le {A u N : ℕ} (hA : 1 ≤ A) (hu : u ≤ N) (β : ℝ) :
    ‖∑ t ∈ Finset.Icc A u, stdExp (-(β * (t : ℝ)))‖ ≤ Real.expSumCap (N : ℝ) β := by
  by_cases hAu : A ≤ u
  · have hbij : ∑ t ∈ Finset.Icc A u, stdExp (-(β * (t : ℝ))) =
        ∑ z ∈ Finset.Ioc ((A : ℤ) - 1) (u : ℤ), stdExp ((z : ℝ) * (-β)) := by
      refine sum_nbij (Nat.cast : ℕ → ℤ) ?_ (fun _ _ _ _ h ↦ Int.ofNat.inj h) ?_ ?_
      · intro t ht; rw [Finset.mem_Icc] at ht; rw [Finset.mem_Ioc]; omega
      · intro z hz; rw [mem_image]; rw [mem_coe, Finset.mem_Ioc] at hz
        exact ⟨z.toNat, mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
          Int.toNat_of_nonneg (by omega)⟩
      · intro t _; congr 1; push_cast; ring
    rw [hbij]
    refine (norm_sum_Ioc_stdExp_le_expSumCap (by omega) (-β)).trans ?_
    rw [Real.expSumCap_neg_right]
    exact Real.expSumCap_mono_left (by exact_mod_cast (show (u : ℤ) - ((A : ℤ) - 1) ≤ N by omega)) β
  · rw [Finset.Icc_eq_empty hAu, sum_empty, norm_zero]
    exact Real.expSumCap_nonneg (Nat.cast_nonneg N) β

private lemma setIntegral_box_le_torusSlice {d : ℕ} {α δ : Fin d → ℝ}
    (hδ_le : ∀ j, δ j ≤ 1 / 4) {g : (Fin d → ℝ) → ℝ} (hg_cont : Continuous g)
    (hg_nn : ∀ γ, 0 ≤ g γ)
    (hg_per : ∀ γ (z : Fin d → ℤ), g (γ + fun j ↦ (z j : ℝ)) = g γ) :
    ∫ γ in Set.univ.pi (fun j ↦ Ico (α j - δ j) (α j + δ j)), g γ ≤
      ∫ γ in {γ ∈ Set.univ.pi (fun _ : Fin d ↦ Ico (0 : ℝ) 1) |
        ∀ j : Fin d, Real.distInt (γ j - α j) ≤ δ j}, g γ := by
  let n : Fin d → ℤ := fun j ↦ ⌊α j - δ j⌋
  let I : Fin d → Bool → Set ℝ := fun j b ↦
    if b then Ico (α j - δ j) (α j + δ j) ∩ Ico ((n j : ℝ) + 1) ((n j : ℝ) + 2)
    else Ico (α j - δ j) (α j + δ j) ∩ Ico (n j : ℝ) ((n j : ℝ) + 1)
  let B : (Fin d → Bool) → Set (Fin d → ℝ) := fun b ↦ Set.univ.pi (fun j ↦ I j (b j))
  let z : (Fin d → Bool) → (Fin d → ℤ) := fun b j ↦ if b j then n j + 1 else n j
  let zR : (Fin d → Bool) → (Fin d → ℝ) := fun b j ↦ (z b j : ℝ)
  let C : (Fin d → Bool) → Set (Fin d → ℝ) := fun b ↦ (fun γ ↦ γ + zR b) ⁻¹' B b
  set B₀ : Set (Fin d → ℝ) := Set.univ.pi (fun j ↦ Ico (α j - δ j) (α j + δ j))
  set U₀ : Set (Fin d → ℝ) := Set.univ.pi (fun _ : Fin d ↦ Ico (0 : ℝ) 1)
  set T : Set (Fin d → ℝ) := {γ ∈ U₀ | ∀ j : Fin d, Real.distInt (γ j - α j) ≤ δ j}
  have hB_meas : ∀ b, MeasurableSet (B b) := fun b ↦
    MeasurableSet.univ_pi fun j ↦ by cases b j <;> exact measurableSet_Ico.inter measurableSet_Ico
  have hC_meas : ∀ b, MeasurableSet (C b) := fun b ↦
    (measurable_id.add measurable_const) (hB_meas b)
  have hB_union : B₀ = ⋃ b ∈ (Finset.univ : Finset (Fin d → Bool)), B b := by
    ext γ; simp only [B₀, B, mem_univ_pi, Finset.mem_univ, iUnion_true, mem_iUnion]
    constructor
    · intro hγ; refine ⟨fun j ↦ decide ((n j : ℝ) + 1 ≤ γ j), fun j ↦ ?_⟩
      have hfl := Int.floor_le (α j - δ j); have hlt := Int.lt_floor_add_one (α j - δ j)
      by_cases hge : (n j : ℝ) + 1 ≤ γ j
      · simp only [I, decide_eq_true_eq.mpr hge, ↓reduceIte, mem_inter_iff, Set.mem_Ico]
        exact ⟨hγ j, hge, by linarith [(hγ j).2, hδ_le j]⟩
      · simp only [I, decide_eq_false_iff_not.mpr hge, Bool.false_eq_true, ↓reduceIte,
          mem_inter_iff, Set.mem_Ico]
        exact ⟨hγ j, hfl.trans (hγ j).1, not_le.mp hge⟩
    · rintro ⟨b, hb⟩ j; have hj := hb j
      cases hbj : b j <;> simp only [I, hbj, ↓reduceIte, Bool.false_eq_true] at hj <;> exact hj.1
  have hB_disj : Set.Pairwise (Finset.univ : Finset (Fin d → Bool))
      (Function.onFun Disjoint B) := by
    intro b₁ _ b₂ _ hne; rw [Function.onFun, Set.disjoint_left]; intro γ h1 h2
    have ⟨j, hj⟩ : ∃ j, b₁ j ≠ b₂ j := by by_contra h; push Not at h; exact hne (funext h)
    have h1j := h1 j (Set.mem_univ j); have h2j := h2 j (Set.mem_univ j)
    cases hb1 : b₁ j <;> cases hb2 : b₂ j <;> simp only [hb1, hb2] at hj h1j h2j
    · exact hj rfl
    · simp only [I, Bool.false_eq_true, ↓reduceIte, mem_inter_iff, Set.mem_Ico] at h1j h2j; linarith
    · simp only [I, Bool.false_eq_true, ↓reduceIte, mem_inter_iff, Set.mem_Ico] at h1j h2j; linarith
    · exact hj rfl
  have hC_disj : Set.Pairwise (Finset.univ : Finset (Fin d → Bool))
      (Function.onFun Disjoint C) := by
    intro b₁ _ b₂ _ hne; rw [Function.onFun, Set.disjoint_left]; intro γ h1 h2
    have ⟨j, hj⟩ : ∃ j, b₁ j ≠ b₂ j := by by_contra h; push Not at h; exact hne (funext h)
    have h1j := h1 j (Set.mem_univ j); have h2j := h2 j (Set.mem_univ j)
    cases hb1 : b₁ j <;> cases hb2 : b₂ j <;> simp only [hb1, hb2] at hj h1j h2j
    · exact hj rfl
    · simp only [I, zR, z, hb1, hb2, Bool.false_eq_true, ↓reduceIte, Pi.add_apply,
        mem_inter_iff, Set.mem_Ico, Int.cast_add, Int.cast_one] at h1j h2j; linarith [hδ_le j]
    · simp only [I, zR, z, hb1, hb2, Bool.false_eq_true, ↓reduceIte, Pi.add_apply,
        mem_inter_iff, Set.mem_Ico, Int.cast_add, Int.cast_one] at h1j h2j; linarith [hδ_le j]
    · exact hj rfl
  have hC_sub_T : ∀ b, C b ⊆ T := fun b γ hγ ↦ by
    refine ⟨fun j _ ↦ ?_, fun j ↦ ?_⟩
    · have hj := hγ j (Set.mem_univ j)
      cases hbj : b j <;> simp only [I, zR, z, hbj, Bool.false_eq_true, ↓reduceIte, Pi.add_apply,
        mem_inter_iff, Set.mem_Ico, Int.cast_add, Int.cast_one] at hj ⊢ <;>
        exact ⟨by linarith, by linarith⟩
    · have hj := hγ j (Set.mem_univ j)
      have hmem : γ j + (z b j : ℝ) ∈ Ico (α j - δ j) (α j + δ j) := by
        cases hbj : b j <;> simp only [I, zR, z, hbj, Bool.false_eq_true, ↓reduceIte, Pi.add_apply,
          mem_inter_iff] at hj ⊢ <;> exact hj.1
      refine (Real.distInt_le_abs_sub_int (γ j - α j) (-z b j)).trans ?_
      rw [Int.cast_neg, sub_neg_eq_add,
        show γ j - α j + (z b j : ℝ) = (γ j + (z b j : ℝ)) - α j by ring, abs_le]
      exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  have hB₀_int : IntegrableOn g B₀ := (hg_cont.continuousOn.integrableOn_compact
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)).mono_set (pi_mono fun _ _ ↦ Ico_subset_Icc_self)
  have hT_int : IntegrableOn g T := (hg_cont.continuousOn.integrableOn_compact
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)).mono_set fun γ hγ j _ ↦
      Ico_subset_Icc_self (hγ.1 j (Set.mem_univ j))
  have hB_eq_C : ∀ b, ∫ γ in B b, g γ = ∫ γ in C b, g γ := fun b ↦ by
    have hpre := (measurePreserving_add_right (volume : Measure (Fin d → ℝ))
      (zR b)).setIntegral_preimage_emb (measurableEmbedding_addRight (zR b)) g (B b)
    rw [← hpre]; exact setIntegral_congr_fun (hC_meas b) fun γ _ ↦ hg_per γ (z b)
  rw [hB_union, integral_biUnion_finset Finset.univ (fun b _ ↦ hB_meas b) hB_disj
    (fun b _ ↦ hB₀_int.mono_set (by
      rw [hB_union]; exact subset_biUnion_of_mem (Finset.mem_univ b)))]
  simp_rw [hB_eq_C]
  rw [← integral_biUnion_finset Finset.univ (fun b _ ↦ hC_meas b) hC_disj
    (fun b _ ↦ hT_int.mono_set (hC_sub_T b))]
  refine setIntegral_mono_set hT_int (Filter.Eventually.of_forall hg_nn)
    (Filter.Eventually.of_forall fun γ hγ ↦ ?_)
  simp only [mem_iUnion, Finset.mem_univ, exists_true_left] at hγ
  rcases hγ with ⟨b, hb⟩; exact hC_sub_T b hb

/-! ### Overlap multiplicity bound and Bourgain's sharpened Weyl inequality -/

private lemma distInt_mul_ge_one_div_two_mul {k q : ℕ} {a h : ℤ} {ξ : ℝ}
    (hk : 1 ≤ k) (hq : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hξ : |ξ - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (hh1 : 1 ≤ h.natAbs) (hh2 : 2 * (k * h.natAbs) ≤ q) :
    1 / (2 * (q : ℝ)) ≤ Real.distInt ((((k : ℤ) * h : ℤ) : ℝ) * ξ) := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hnot_dvd : ¬ ((q : ℤ) ∣ ((k : ℤ) * h) * a) := fun hdvd ↦ by
    have h1 := Int.natAbs_dvd_natAbs.mpr (hcop.symm.dvd_of_dvd_mul_left (mul_comm _ a ▸ hdvd))
    rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at h1
    have := Nat.le_of_dvd (Nat.mul_pos hk hh1) h1; omega
  have hrat_lb : 1 / (q : ℝ) ≤ Real.distInt ((((k : ℤ) * h * a : ℤ) : ℝ) / q) := by
    obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq ((((k : ℤ) * h * a : ℤ) : ℝ) / q); rw [hm]
    have hnum_ne : (k : ℤ) * h * a - m * q ≠ 0 := fun heq ↦ hnot_dvd ⟨m, by linarith⟩
    rw [show (((k : ℤ) * h * a : ℤ) : ℝ) / q - m = ((((k : ℤ) * h * a - m * q : ℤ) : ℝ) / q) by
      field_simp [hq_pos.ne']; push_cast; ring, abs_div, abs_of_pos hq_pos]
    exact div_le_div_of_nonneg_right (by exact_mod_cast Int.one_le_abs hnum_ne) hq_pos.le
  have herr_ub : |(((k : ℤ) * h : ℤ) : ℝ) * (ξ - (a : ℝ) / q)| ≤ 1 / (2 * (q : ℝ)) := by
    have hkh_abs : |(((k : ℤ) * h : ℤ) : ℝ)| ≤ (q : ℝ) / 2 := by
      have habs_eq : |(((k : ℤ) * h : ℤ) : ℝ)| = ((k * h.natAbs : ℕ) : ℝ) := by
        rw [show (((k : ℤ) * h : ℤ) : ℝ) = (k : ℝ) * (h : ℝ) by push_cast; rfl, abs_mul,
          abs_of_nonneg (Nat.cast_nonneg k), Nat.cast_mul]
        congr 1; rcases Int.natAbs_eq h with heq | heq
        · conv_lhs => rw [heq, Int.cast_natCast]; exact abs_of_nonneg (Nat.cast_nonneg _)
        · conv_lhs => rw [heq, Int.cast_neg, Int.cast_natCast]
          rw [abs_neg]; exact abs_of_nonneg (Nat.cast_nonneg _)
      have : 2 * ((k * h.natAbs : ℕ) : ℝ) ≤ q := by exact_mod_cast hh2
      linarith
    rw [abs_mul]
    calc |(((k : ℤ) * h : ℤ) : ℝ)| * |ξ - (a : ℝ) / q|
        ≤ ((q : ℝ) / 2) * (1 / (q : ℝ) ^ 2) := mul_le_mul hkh_abs hξ (abs_nonneg _) (by positivity)
      _ = 1 / (2 * (q : ℝ)) := by field_simp
  have htri : Real.distInt ((((k : ℤ) * h * a : ℤ) : ℝ) / q) ≤
      Real.distInt ((((k : ℤ) * h : ℤ) : ℝ) * ξ) +
        |(((k : ℤ) * h : ℤ) : ℝ) * (ξ - (a : ℝ) / q)| := by
    rw [show ((((k : ℤ) * h * a : ℤ) : ℝ) / q) =
      (((k : ℤ) * h : ℤ) : ℝ) * ξ + (-((((k : ℤ) * h : ℤ) : ℝ) * (ξ - (a : ℝ) / q))) by
        push_cast; field_simp [hq_pos.ne']; ring]
    refine (Real.distInt_add_le _ _).trans ?_
    rw [Real.distInt_neg]; gcongr
    simpa using Real.distInt_le_abs_sub_int ((((k : ℤ) * h : ℤ) : ℝ) * (ξ - (a : ℝ) / q)) 0
  have hhalf_sub : 1 / (q : ℝ) - 1 / (2 * (q : ℝ)) = 1 / (2 * (q : ℝ)) := by field_simp; ring
  linarith

private lemma card_overlap_le {k X q : ℕ} {a : ℤ} {ξ θ : ℝ}
    (hk : 3 ≤ k) (hX : 1 ≤ X) (hq : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hξ : |ξ - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) :
    (((Finset.Icc 1 X).filter fun y : ℕ ↦
      Real.distInt (θ + (k : ℝ) * (y : ℝ) * ξ) ≤ (2 * (2 * (X : ℝ)) ^ (k - 1))⁻¹).card : ℝ) ≤
      (4 * (k : ℝ) + 1) * (X : ℝ) *
        ((q : ℝ)⁻¹ + (X : ℝ)⁻¹ + (q : ℝ) / (X : ℝ) ^ k) := by
  have hX_pos : (0 : ℝ) < X := Nat.cast_pos.mpr hX
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  set δ : ℝ := (2 * (2 * (X : ℝ)) ^ (k - 1))⁻¹
  set S : Finset ℕ :=
    (Finset.Icc 1 X).filter fun y : ℕ ↦ Real.distInt (θ + (k : ℝ) * (y : ℝ) * ξ) ≤ δ
  have hXW : (X : ℝ) * ((q : ℝ)⁻¹ + (X : ℝ)⁻¹ + (q : ℝ) / (X : ℝ) ^ k) =
      (X : ℝ) / q + 1 + (q : ℝ) / (X : ℝ) ^ (k - 1) := by
    rw [show (X : ℝ) ^ k = (X : ℝ) * (X : ℝ) ^ (k - 1) by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]]
    field_simp [hX_pos.ne', hq_pos.ne']
  change (S.card : ℝ) ≤ _; rw [mul_assoc, hXW]
  by_cases hq_small : q < 2 * k
  · have hcard_le : (S.card : ℝ) ≤ X := by
      simpa using (Nat.cast_le (α := ℝ)).mpr (card_filter_le (Finset.Icc 1 X) _)
    have hq_le : (q : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hq_small.le
    have hX_le : (X : ℝ) ≤ 2 * (k : ℝ) * ((X : ℝ) / q) := by
      rw [show 2 * (k : ℝ) * ((X : ℝ) / q) = (2 * (k : ℝ) * X) / q by ring, le_div_iff₀ hq_pos]
      nlinarith
    have hnn1 : 0 ≤ (X : ℝ) / q := by positivity
    have hnn2 : 0 ≤ (q : ℝ) / (X : ℝ) ^ (k - 1) := by positivity
    nlinarith
  · push Not at hq_small
    set B : ℕ := q / (2 * k); have hB_pos : 1 ≤ B := Nat.div_pos hq_small (by omega)
    have hB_le : 2 * k * B ≤ q := Nat.mul_div_le q (2 * k)
    have hq_le_4kB : q ≤ 4 * k * B := by
      have hlt : q < 2 * k * (B + 1) := Nat.lt_mul_div_succ q (by omega); nlinarith
    set R : ℕ := X / B + 1
    let J : ℕ → Finset ℕ := fun r ↦ Finset.Icc (1 + r * B) (1 + r * B + (B - 1))
    have hcov : S ⊆ (range R).biUnion fun r ↦ S ∩ J r := fun y hy ↦ by
      have hyI := Finset.mem_Icc.mp (mem_filter.mp hy).1
      rw [Finset.mem_biUnion]
      refine ⟨(y - 1) / B, Finset.mem_range.mpr (by
        have := Nat.div_le_div_right (c := B) (show y - 1 ≤ X by omega); omega),
        Finset.mem_inter.mpr ⟨hy, Finset.mem_Icc.mpr ?_⟩⟩
      have h1 : (y - 1) / B * B ≤ y - 1 := Nat.div_mul_le_self (y - 1) B
      have h2 : y - 1 < (y - 1) / B * B + B := by
        have := Nat.lt_mul_div_succ (y - 1) hB_pos; nlinarith
      omega
    have hblock : ∀ r : ℕ, ((S ∩ J r).card : ℝ) ≤ (q : ℝ) / (X : ℝ) ^ (k - 1) + 1 := fun r ↦ by
      let res : ℕ → ℝ := fun y ↦
        (θ + (k : ℝ) * (y : ℝ) * ξ) - round (θ + (k : ℝ) * (y : ℝ) * ξ)
      let f : ℕ → ℕ := fun y ↦ ⌊(res y + δ) * (2 * (q : ℝ))⌋₊
      have h4qδ : 4 * (q : ℝ) * δ ≤ (q : ℝ) / (X : ℝ) ^ (k - 1) := by
        dsimp [δ]
        have h2pow : (4 : ℝ) ≤ (2 : ℝ) ^ (k - 1) := by
          exact_mod_cast (show 2 ^ 2 ≤ 2 ^ (k - 1) from
            Nat.pow_le_pow_right (by norm_num) (by omega))
        have hdenom : 4 * (X : ℝ) ^ (k - 1) ≤ 2 * (2 * (X : ℝ)) ^ (k - 1) := by
          rw [mul_pow]; nlinarith [pow_nonneg hX_pos.le (k - 1)]
        rw [show 4 * (q : ℝ) * (2 * (2 * (X : ℝ)) ^ (k - 1))⁻¹ =
          (4 * (q : ℝ)) / (2 * (2 * (X : ℝ)) ^ (k - 1)) by ring,
          div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have hcard_block : (S ∩ J r).card ≤ ⌊4 * (q : ℝ) * δ⌋₊ + 1 := by
        simpa using card_le_card_of_injOn f (t := range (⌊4 * (q : ℝ) * δ⌋₊ + 1))
          (fun y hy ↦ by
            rw [mem_coe, Finset.mem_inter] at hy
            have hres_abs : |res y| ≤ δ := by
              simpa only [res, ← Real.distInt_def] using (mem_filter.mp hy.1).2
            rw [mem_coe, Finset.mem_range]
            exact Nat.lt_succ_of_le (Nat.floor_mono (by nlinarith [(abs_le.mp hres_abs).2])))
          (fun y₁ hy₁ y₂ hy₂ hfeq ↦ by
            by_contra hne; rw [mem_coe, Finset.mem_inter] at hy₁ hy₂
            have hy1J := Finset.mem_Icc.mp hy₁.2; have hy2J := Finset.mem_Icc.mp hy₂.2
            set h : ℤ := (y₁ : ℤ) - (y₂ : ℤ)
            have hh2 : 2 * (k * h.natAbs) ≤ q :=
              (by ring : 2 * (k * h.natAbs) = 2 * k * h.natAbs).trans_le
                ((Nat.mul_le_mul_left (2 * k) (show h.natAbs ≤ B by dsimp [h]; omega)).trans hB_le)
            have hsep_dist :=
              distInt_mul_ge_one_div_two_mul (by omega) hq hcop hξ (by dsimp [h]; omega) hh2
            have hdiff : res y₁ - res y₂ = (((k : ℤ) * h : ℤ) : ℝ) * ξ -
                ((round (θ + (k : ℝ) * (y₁ : ℝ) * ξ) -
                  round (θ + (k : ℝ) * (y₂ : ℝ) * ξ) : ℤ) : ℝ) := by
              dsimp [res, h]; push_cast; ring
            have hsep : 1 / (2 * (q : ℝ)) ≤ |res y₁ - res y₂| := by
              refine hsep_dist.trans ?_
              rw [← Real.distInt_sub_intCast _ (round (θ + (k : ℝ) * (y₁ : ℝ) * ξ) -
                round (θ + (k : ℝ) * (y₂ : ℝ) * ξ)), ← hdiff]
              simpa using Real.distInt_le_abs_sub_int (res y₁ - res y₂) 0
            have hnn : ∀ y ∈ S, 0 ≤ (res y + δ) * (2 * (q : ℝ)) := fun y hyS ↦ by
              have hres_abs : |res y| ≤ δ := by
                simpa only [res, ← Real.distInt_def] using (mem_filter.mp hyS).2
              nlinarith [(abs_le.mp hres_abs).1]
            have hf1_le := Nat.floor_le (hnn y₁ hy₁.1)
            have hf1_lt := Nat.lt_floor_add_one ((res y₁ + δ) * (2 * (q : ℝ)))
            have hf2_le := Nat.floor_le (hnn y₂ hy₂.1)
            have hf2_lt := Nat.lt_floor_add_one ((res y₂ + δ) * (2 * (q : ℝ)))
            have hfeqR : (f y₁ : ℝ) = (f y₂ : ℝ) := by exact_mod_cast hfeq
            have hlt1 : |(res y₁ + δ) * (2 * (q : ℝ)) - (res y₂ + δ) * (2 * (q : ℝ))| < 1 := by
              rw [abs_lt]; constructor <;> linarith
            have hge1 : 1 ≤ |(res y₁ + δ) * (2 * (q : ℝ)) - (res y₂ + δ) * (2 * (q : ℝ))| := by
              rw [show (res y₁ + δ) * (2 * (q : ℝ)) - (res y₂ + δ) * (2 * (q : ℝ)) =
                (res y₁ - res y₂) * (2 * (q : ℝ)) by ring, abs_mul,
                abs_of_pos (mul_pos two_pos hq_pos)]
              have hmul := mul_le_mul_of_nonneg_right hsep (mul_pos two_pos hq_pos).le
              rwa [one_div_mul_cancel (mul_pos two_pos hq_pos).ne'] at hmul
            linarith)
      have hfloor_le : (⌊4 * (q : ℝ) * δ⌋₊ : ℝ) ≤ 4 * (q : ℝ) * δ := Nat.floor_le (by positivity)
      have hcast : ((S ∩ J r).card : ℝ) ≤ (⌊4 * (q : ℝ) * δ⌋₊ : ℝ) + 1 := by
        exact_mod_cast hcard_block
      linarith
    have hR_le : (R : ℝ) ≤ 4 * (k : ℝ) * ((X : ℝ) / q) + 1 := by
      have hB_posR : (0 : ℝ) < B := Nat.cast_pos.mpr hB_pos
      have hdiv_le : ((X / B : ℕ) : ℝ) ≤ (X : ℝ) / B := Nat.cast_div_le
      have hq_leR : (q : ℝ) ≤ 4 * (k : ℝ) * B := by exact_mod_cast hq_le_4kB
      have hXB : (X : ℝ) / B ≤ 4 * (k : ℝ) * ((X : ℝ) / q) := by
        rw [show 4 * (k : ℝ) * ((X : ℝ) / q) = (4 * (k : ℝ) * X) / q by ring,
          div_le_div_iff₀ hB_posR hq_pos]; nlinarith
      dsimp [R]; push_cast; linarith
    have hcard_sum : (S.card : ℝ) ≤ ∑ r ∈ range R, ((S ∩ J r).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hcov).trans card_biUnion_le
    have hX_div_le : (X : ℝ) / (X : ℝ) ^ (k - 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact (pow_one (X : ℝ)).symm.trans_le (pow_le_pow_right₀ (Nat.one_le_cast.mpr hX) (by omega))
    have hprod_le : (S.card : ℝ) ≤
        (4 * (k : ℝ) * ((X : ℝ) / q) + 1) * ((q : ℝ) / (X : ℝ) ^ (k - 1) + 1) :=
      (hcard_sum.trans ((sum_le_sum fun r _ ↦ hblock r).trans_eq
        (by rw [sum_const, card_range, nsmul_eq_mul]))).trans
        (mul_le_mul_of_nonneg_right hR_le (by positivity))
    have hcross : (4 * (k : ℝ) * ((X : ℝ) / q)) * ((q : ℝ) / (X : ℝ) ^ (k - 1)) =
        4 * (k : ℝ) * ((X : ℝ) / (X : ℝ) ^ (k - 1)) := by field_simp [hq_pos.ne']
    have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hnn1 : 0 ≤ (X : ℝ) / q := by positivity
    have hnn2 : 0 ≤ (q : ℝ) / (X : ℝ) ^ (k - 1) := by positivity
    nlinarith

private lemma norm_weylSum_eq_shifted {k X y : ℕ} (hk : 3 ≤ k) (ξ : ℝ) :
    ‖weylSum k X ξ‖ =
      ‖∑ m ∈ Finset.Icc (1 + y) (X + y),
        stdExp (ξ * (m : ℝ) ^ k +
          ∑ j : Fin (k - 1),
            ((k.choose ((j : ℕ) + 1) : ℝ) * (-(y : ℝ)) ^ (k - ((j : ℕ) + 1)) * ξ) *
              (m : ℝ) ^ ((j : ℕ) + 1))‖ := by
  have hbij : weylSum k X ξ =
      ∑ m ∈ Finset.Icc (1 + y) (X + y), stdExp (ξ * ((m : ℝ) - (y : ℝ)) ^ k) := by
    rw [weylSum_def]
    refine sum_nbij (fun n ↦ n + y) ?_ (fun _ _ _ _ h ↦ Nat.add_right_cancel h) ?_ ?_
    · intro n hn; rw [Finset.mem_Icc] at hn ⊢; omega
    · intro m hm; rw [mem_image]; rw [mem_coe, Finset.mem_Icc] at hm
      exact ⟨m - y, mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by omega⟩
    · intro n _; congr 2; push_cast; ring
  have hbinom : ∀ m : ℕ, ((m : ℝ) - (y : ℝ)) ^ k =
      (-(y : ℝ)) ^ k + (m : ℝ) ^ k +
        ∑ j : Fin (k - 1),
          (k.choose ((j : ℕ) + 1) : ℝ) * (-(y : ℝ)) ^ (k - ((j : ℕ) + 1)) *
            (m : ℝ) ^ ((j : ℕ) + 1) := fun m ↦ by
    rw [sub_eq_add_neg, add_pow, sum_range_succ, Nat.choose_self, Nat.sub_self, pow_zero,
      mul_one, Nat.cast_one, mul_one]
    have hsplit : range k = insert 0 ((range (k - 1)).image (· + 1)) := by
      ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_image]
      constructor
      · intro hr; rcases Nat.eq_zero_or_pos r with rfl | _
        · exact Or.inl rfl
        · exact Or.inr ⟨r - 1, by omega, by omega⟩
      · rintro (rfl | ⟨j, hj, rfl⟩) <;> omega
    rw [hsplit, sum_insert (by simp), pow_zero, one_mul, Nat.sub_zero,
      Nat.choose_zero_right, Nat.cast_one, mul_one,
      sum_image (fun _ _ _ _ h ↦ Nat.succ.inj h), ← Fin.sum_univ_eq_sum_range]
    have hmid : ∑ j : Fin (k - 1),
          (m : ℝ) ^ ((j : ℕ) + 1) * (-(y : ℝ)) ^ (k - ((j : ℕ) + 1)) *
            (k.choose ((j : ℕ) + 1) : ℝ) =
        ∑ j : Fin (k - 1),
          (k.choose ((j : ℕ) + 1) : ℝ) * (-(y : ℝ)) ^ (k - ((j : ℕ) + 1)) *
            (m : ℝ) ^ ((j : ℕ) + 1) := sum_congr rfl fun j _ ↦ by ring
    rw [hmid]; ring
  rw [hbij]
  have hpull : ∑ m ∈ Finset.Icc (1 + y) (X + y), stdExp (ξ * ((m : ℝ) - (y : ℝ)) ^ k) =
      stdExp (ξ * (-(y : ℝ)) ^ k) *
        ∑ m ∈ Finset.Icc (1 + y) (X + y),
          stdExp (ξ * (m : ℝ) ^ k +
            ∑ j : Fin (k - 1),
              ((k.choose ((j : ℕ) + 1) : ℝ) * (-(y : ℝ)) ^ (k - ((j : ℕ) + 1)) * ξ) *
                (m : ℝ) ^ ((j : ℕ) + 1)) := by
    rw [mul_sum]; refine sum_congr rfl fun m _ ↦ ?_
    rw [← stdExp_add, hbinom m]; congr 1
    rw [mul_add, mul_add, mul_sum, add_assoc]; congr 2
    exact sum_congr rfl fun j _ ↦ by ring
  rw [hpull, norm_mul, norm_stdExp, one_mul]

private lemma norm_weylSum_le_integral_of_mem_box {k X y : ℕ} (hk : 3 ≤ k) (hX : 1 ≤ X)
    (hy : y ∈ Finset.Icc 1 X) (ξ : ℝ) {γ : Fin (k - 1) → ℝ}
    (hγ : ∀ j : Fin (k - 1),
      |(k.choose ((j : ℕ) + 1) : ℝ) * (-(y : ℝ)) ^ (k - ((j : ℕ) + 1)) * ξ - γ j| ≤
        (2 * (2 * (X : ℝ)) ^ ((j : ℕ) + 1))⁻¹) :
    ‖weylSum k X ξ‖ ≤
      (1 + Real.pi * ((k - 1 : ℕ) : ℝ)) *
        ∫ β in Icc (0 : ℝ) 1,
          Real.expSumCap (2 * (X : ℝ)) β *
            ‖twistedWeylSum (k - 1) (2 * X)
              (fun n ↦ stdExp (ξ * (((n : ℕ) + 1 : ℕ) : ℝ) ^ k +
                β * (((n : ℕ) + 1 : ℕ) : ℝ))) γ‖ := by
  let α : Fin (k - 1) → ℝ := fun j ↦
    (k.choose ((j : ℕ) + 1) : ℝ) * (-(y : ℝ)) ^ (k - ((j : ℕ) + 1)) * ξ
  let δ : Fin (k - 1) → ℝ := fun j ↦ (2 * (2 * (X : ℝ)) ^ ((j : ℕ) + 1))⁻¹
  set A : ℕ := 1 + y; set B : ℕ := X + y; have hyI := Finset.mem_Icc.mp hy
  have hAB : A ≤ B := by dsimp [A, B]; omega
  have hB_le : B ≤ 2 * X := by dsimp [B]; omega
  let w : ℕ → ℂ := fun m ↦ stdExp (∑ j : Fin (k - 1), (α j - γ j) * (m : ℝ) ^ ((j : ℕ) + 1))
  let a : ℕ → ℂ := fun m ↦
    stdExp (ξ * (m : ℝ) ^ k) * stdExp (∑ j : Fin (k - 1), γ j * (m : ℝ) ^ ((j : ℕ) + 1))
  let cβ : ℝ → Fin (2 * X) → ℂ := fun β n ↦
    stdExp (ξ * (((n : ℕ) + 1 : ℕ) : ℝ) ^ k + β * (((n : ℕ) + 1 : ℕ) : ℝ))
  have hsum_eq : ∑ m ∈ Finset.Icc A B,
        stdExp (ξ * (m : ℝ) ^ k + ∑ j : Fin (k - 1), α j * (m : ℝ) ^ ((j : ℕ) + 1)) =
      ∑ m ∈ Finset.Icc A B, w m * a m := by
    refine sum_congr rfl fun m _ ↦ ?_
    dsimp only [w, a]; rw [← mul_assoc, ← stdExp_add, ← stdExp_add]; congr 1
    have hsub : (∑ j : Fin (k - 1), (α j - γ j) * (m : ℝ) ^ ((j : ℕ) + 1)) +
        (∑ j : Fin (k - 1), γ j * (m : ℝ) ^ ((j : ℕ) + 1)) =
        ∑ j : Fin (k - 1), α j * (m : ℝ) ^ ((j : ℕ) + 1) := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun j _ ↦ by ring
    linarith
  have hfull_eq : ∀ β : ℝ, ∑ m ∈ Finset.Icc 1 (2 * X), stdExp (β * (m : ℝ)) * a m =
      twistedWeylSum (k - 1) (2 * X) (cβ β) γ := fun β ↦ by
    unfold twistedWeylSum; symm
    refine sum_nbij (fun n : Fin (2 * X) ↦ (n : ℕ) + 1)
      (fun n _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun _ _ _ _ h ↦ Fin.ext (Nat.add_right_cancel h)) ?_ ?_
    · intro m hm; rw [mem_coe, Finset.mem_Icc] at hm
      exact ⟨⟨m - 1, by omega⟩, mem_coe.mpr (Finset.mem_univ _), by dsimp; omega⟩
    · intro n _; dsimp only [a, cβ]; rw [← mul_assoc, ← stdExp_add, ← stdExp_add, ← stdExp_add]
      congr 1; ring
  have hint_rhs : IntegrableOn
      (fun β : ℝ ↦ Real.expSumCap (2 * (X : ℝ)) β * ‖twistedWeylSum (k - 1) (2 * X) (cβ β) γ‖)
      (Icc (0 : ℝ) 1) := by
    have hcont_tw : Continuous (fun β : ℝ ↦ ‖twistedWeylSum (k - 1) (2 * X) (cβ β) γ‖) := by
      unfold twistedWeylSum; dsimp only [cβ]; fun_prop
    refine Integrable.of_bound
      ((measurable_expSumCap _).mul hcont_tw.measurable).aestronglyMeasurable
      ((2 * (X : ℝ)) * (2 * (X : ℝ))) (Filter.Eventually.of_forall fun β ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.expSumCap_nonneg (by positivity) β)
      (norm_nonneg _))]
    have htw_le : ‖twistedWeylSum (k - 1) (2 * X) (cβ β) γ‖ ≤ 2 * (X : ℝ) := by
      exact_mod_cast norm_twistedWeylSum_le (d := k - 1) (N := 2 * X) (c := cβ β)
        (fun n ↦ by dsimp [cβ]; rw [norm_stdExp]) γ
    exact mul_le_mul (Real.expSumCap_le_left _ β) htw_le (norm_nonneg _) (by positivity)
  have hpartial : ∀ u ∈ Finset.Icc A B, ‖∑ m ∈ Finset.Icc A u, a m‖ ≤
      ∫ β in Icc (0 : ℝ) 1,
        Real.expSumCap (2 * (X : ℝ)) β * ‖twistedWeylSum (k - 1) (2 * X) (cβ β) γ‖ := fun u hu ↦ by
    have huI := Finset.mem_Icc.mp hu
    rw [integral_Icc_dirichlet_kernel_mul (N := 2 * X) (by omega) (huI.2.trans hB_le) a]
    simp_rw [hfull_eq]
    have hcont_int : Continuous (fun β : ℝ ↦
        ‖(∑ t ∈ Finset.Icc A u, stdExp (-(β * (t : ℝ)))) *
          twistedWeylSum (k - 1) (2 * X) (cβ β) γ‖) := by
      unfold twistedWeylSum; dsimp only [cβ]; fun_prop
    refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on
      hcont_int.continuousOn.integrableOn_Icc hint_rhs measurableSet_Icc fun β _ ↦ ?_)
    rw [norm_mul]
    have hker := norm_dirichlet_kernel_le (A := A) (u := u) (N := 2 * X) (by omega)
      (huI.2.trans hB_le) β
    exact mul_le_mul_of_nonneg_right (by simpa [Nat.cast_mul, Nat.cast_ofNat] using hker)
      (norm_nonneg _)
  have htv : ∑ u ∈ Finset.Ico A B, ‖w u - w (u + 1)‖ ≤ Real.pi * ((k - 1 : ℕ) : ℝ) := by
    have hstep : ∀ u ∈ Finset.Ico A B, ‖w u - w (u + 1)‖ ≤
        2 * Real.pi * ∑ j : Fin (k - 1), δ j *
          (((u + 1 : ℕ) : ℝ) ^ ((j : ℕ) + 1) - (u : ℝ) ^ ((j : ℕ) + 1)) := fun u _ ↦ by
      refine (norm_stdExp_sub_stdExp_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ ↦ ?_)
      have hpow_nn : 0 ≤ ((u + 1 : ℕ) : ℝ) ^ ((j : ℕ) + 1) - (u : ℝ) ^ ((j : ℕ) + 1) :=
        sub_nonneg.mpr (pow_le_pow_left₀ (Nat.cast_nonneg u) (by exact_mod_cast Nat.le_succ u) _)
      rw [show (α j - γ j) * (u : ℝ) ^ ((j : ℕ) + 1) -
          (α j - γ j) * ((u + 1 : ℕ) : ℝ) ^ ((j : ℕ) + 1) =
          -(α j - γ j) * (((u + 1 : ℕ) : ℝ) ^ ((j : ℕ) + 1) - (u : ℝ) ^ ((j : ℕ) + 1)) by ring,
        abs_mul, abs_neg, abs_of_nonneg hpow_nn]
      exact mul_le_mul_of_nonneg_right (hγ j) hpow_nn
    have htelesc : ∀ j : Fin (k - 1),
        ∑ u ∈ Finset.Ico A B, (((u + 1 : ℕ) : ℝ) ^ ((j : ℕ) + 1) - (u : ℝ) ^ ((j : ℕ) + 1)) =
          (B : ℝ) ^ ((j : ℕ) + 1) - (A : ℝ) ^ ((j : ℕ) + 1) := fun j ↦ by
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hAB; rw [hm]
      clear hm hAB hB_le hsum_eq hpartial hstep
      induction m with
      | zero => simp
      | succ m ih =>
        rw [show A + (m + 1) = (A + m) + 1 by omega, sum_Ico_succ_top (Nat.le_add_right A m), ih]
        ring
    calc ∑ u ∈ Finset.Ico A B, ‖w u - w (u + 1)‖
        ≤ 2 * Real.pi * ∑ j : Fin (k - 1),
            δ j * ((B : ℝ) ^ ((j : ℕ) + 1) - (A : ℝ) ^ ((j : ℕ) + 1)) := by
          refine (sum_le_sum hstep).trans_eq ?_
          rw [← mul_sum, sum_comm]; congr 1
          exact sum_congr rfl fun j _ ↦ by rw [← mul_sum, htelesc j]
      _ ≤ 2 * Real.pi * ∑ _j : Fin (k - 1), (1 / 2 : ℝ) := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ ↦ ?_) (by positivity)
          have hpowB : (B : ℝ) ^ ((j : ℕ) + 1) - (A : ℝ) ^ ((j : ℕ) + 1) ≤
              (2 * (X : ℝ)) ^ ((j : ℕ) + 1) := by
            have hA_nn : 0 ≤ (A : ℝ) ^ ((j : ℕ) + 1) := by positivity
            have hB_pow : (B : ℝ) ^ ((j : ℕ) + 1) ≤ (2 * (X : ℝ)) ^ ((j : ℕ) + 1) :=
              pow_le_pow_left₀ (Nat.cast_nonneg B) (by exact_mod_cast hB_le) _
            linarith
          calc δ j * ((B : ℝ) ^ ((j : ℕ) + 1) - (A : ℝ) ^ ((j : ℕ) + 1))
              ≤ δ j * (2 * (X : ℝ)) ^ ((j : ℕ) + 1) :=
                mul_le_mul_of_nonneg_left hpowB (by dsimp [δ]; positivity)
            _ = 1 / 2 := by
                dsimp [δ]; have hX_pos : (0 : ℝ) < X := Nat.cast_pos.mpr hX
                have hpos : (0 : ℝ) < (2 * (X : ℝ)) ^ ((j : ℕ) + 1) := by positivity
                field_simp [hpos.ne']
      _ = Real.pi * ((k - 1 : ℕ) : ℝ) := by simp; ring
  set Iγ : ℝ := ∫ β in Icc (0 : ℝ) 1,
    Real.expSumCap (2 * (X : ℝ)) β * ‖twistedWeylSum (k - 1) (2 * X) (cβ β) γ‖
  have hIγ_nn : 0 ≤ Iγ := integral_nonneg fun β ↦
    mul_nonneg (Real.expSumCap_nonneg (by positivity) β) (norm_nonneg _)
  rw [norm_weylSum_eq_shifted (y := y) hk ξ, hsum_eq, abel_summation_Icc hAB w a]
  calc ‖w B * (∑ m ∈ Finset.Icc A B, a m) +
          ∑ u ∈ Finset.Ico A B, (w u - w (u + 1)) * (∑ m ∈ Finset.Icc A u, a m)‖
      ≤ 1 * Iγ + ∑ u ∈ Finset.Ico A B, ‖w u - w (u + 1)‖ * Iγ :=
        (norm_add_le _ _).trans (add_le_add
          (by rw [norm_mul, show ‖w B‖ = 1 from norm_stdExp _, one_mul, one_mul]
              exact hpartial B (Finset.mem_Icc.mpr ⟨hAB, le_rfl⟩))
          ((norm_sum_le _ _).trans (sum_le_sum fun u hu ↦ by
            rw [norm_mul]; have huI := Finset.mem_Ico.mp hu
            exact mul_le_mul_of_nonneg_left
              (hpartial u (Finset.mem_Icc.mpr ⟨huI.1, huI.2.le⟩)) (norm_nonneg _))))
    _ = (1 + ∑ u ∈ Finset.Ico A B, ‖w u - w (u + 1)‖) * Iγ := by rw [← sum_mul]; ring
    _ ≤ (1 + Real.pi * ((k - 1 : ℕ) : ℝ)) * Iγ :=
        mul_le_mul_of_nonneg_right (by linarith) hIγ_nn

private lemma sum_box_integral_twistedWeylSum_le {k X q : ℕ} {a : ℤ} {ξ : ℝ}
    (hk : 3 ≤ k) (hX : 1 ≤ X) (hq : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hξ : |ξ - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) {c : Fin (2 * X) → ℂ} (hc : ∀ n, ‖c n‖ ≤ 1) :
    ∑ y ∈ Finset.Icc 1 X,
        ∫ γ in Set.univ.pi (fun j : Fin (k - 1) ↦
            Ico
              ((k.choose ((j : ℕ) + 1) : ℝ) * (-(y : ℝ)) ^ (k - ((j : ℕ) + 1)) * ξ -
                (2 * (2 * (X : ℝ)) ^ ((j : ℕ) + 1))⁻¹)
              ((k.choose ((j : ℕ) + 1) : ℝ) * (-(y : ℝ)) ^ (k - ((j : ℕ) + 1)) * ξ +
                (2 * (2 * (X : ℝ)) ^ ((j : ℕ) + 1))⁻¹)),
          ‖twistedWeylSum (k - 1) (2 * X) c γ‖ ^ (2 * vinogradovCritical (k - 1)) ≤
      ((4 * (k : ℝ) + 1) * (X : ℝ) * ((q : ℝ)⁻¹ + (X : ℝ)⁻¹ + (q : ℝ) / (X : ℝ) ^ k)) *
        (vinogradovCount (vinogradovCritical (k - 1)) (k - 1) (2 * X) : ℝ) := by
  classical
  set d : ℕ := k - 1; set s : ℕ := vinogradovCritical d
  set W : ℝ := (q : ℝ)⁻¹ + (X : ℝ)⁻¹ + (q : ℝ) / (X : ℝ) ^ k
  have hX1 : (1 : ℝ) ≤ X := Nat.one_le_cast.mpr hX
  set δ : Fin d → ℝ := fun j ↦ (2 * (2 * (X : ℝ)) ^ ((j : ℕ) + 1))⁻¹
  have hδ_le : ∀ j, δ j ≤ 1 / 4 := fun j ↦ by
    dsimp [δ]
    have hpow : (2 : ℝ) ≤ (2 * (X : ℝ)) ^ ((j : ℕ) + 1) :=
      (by norm_num : (2 : ℝ) = 2 ^ 1).trans_le
        ((pow_le_pow_left₀ zero_le_two (by linarith) 1).trans
          (pow_le_pow_right₀ (by linarith) (by omega)))
    rw [inv_le_comm₀ (by positivity) (by norm_num : (0 : ℝ) < 1 / 4)]; linarith
  let α : ℕ → Fin d → ℝ := fun y j ↦
    (k.choose ((j : ℕ) + 1) : ℝ) * (-(y : ℝ)) ^ (k - ((j : ℕ) + 1)) * ξ
  set U₀ : Set (Fin d → ℝ) := Set.univ.pi fun _ : Fin d ↦ Ico (0 : ℝ) 1
  set U₁ : Set (Fin d → ℝ) := Set.univ.pi fun _ : Fin d ↦ Icc (0 : ℝ) 1
  have hU₀_meas : MeasurableSet U₀ := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
  let T : ℕ → Set (Fin d → ℝ) := fun y ↦ {γ ∈ U₀ | ∀ j : Fin d, Real.distInt (γ j - α y j) ≤ δ j}
  have hT_meas : ∀ y : ℕ, MeasurableSet (T y) := fun y ↦ by
    rw [show T y = U₀ ∩ ⋂ j : Fin d, {γ : Fin d → ℝ | Real.distInt (γ j - α y j) ≤ δ j} by
      ext γ; simp [T]]
    exact hU₀_meas.inter (MeasurableSet.iInter fun j ↦
      (by fun_prop : Continuous fun γ : Fin d → ℝ ↦ Real.distInt (γ j - α y j)).measurable
        measurableSet_Iic)
  let g : (Fin d → ℝ) → ℝ := fun γ ↦ ‖twistedWeylSum d (2 * X) c γ‖ ^ (2 * s)
  have hg_cont : Continuous g := by dsimp only [g]; unfold twistedWeylSum; fun_prop
  have hg_nn : ∀ γ, 0 ≤ g γ := fun _ ↦ pow_nonneg (norm_nonneg _) _
  have hg_per : ∀ γ (z : Fin d → ℤ), g (γ + fun j ↦ (z j : ℝ)) = g γ := fun γ z ↦ by
    dsimp [g]; rw [twistedWeylSum_add_intCast]
  have hg_int_U₀ : IntegrableOn g U₀ := (hg_cont.continuousOn.integrableOn_compact
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)).mono_set (pi_mono fun _ _ ↦ Ico_subset_Icc_self)
  have hind : ∀ y : ℕ, ∫ γ in T y, g γ = ∫ γ in U₀, (T y).indicator g γ := fun y ↦ by
    rw [setIntegral_indicator (hT_meas y), inter_eq_right.mpr (fun γ (hγ : γ ∈ T y) ↦ hγ.1)]
  have hmult : ∀ γ ∈ U₀,
      ∑ y ∈ Finset.Icc 1 X, (T y).indicator g γ ≤ ((4 * (k : ℝ) + 1) * (X : ℝ) * W) * g γ := by
    intro γ _; let j_top : Fin d := ⟨d - 1, by omega⟩
    have hsub_filt : (Finset.Icc 1 X).filter (fun y ↦ γ ∈ T y) ⊆
        (Finset.Icc 1 X).filter fun y : ℕ ↦
          Real.distInt (γ j_top + (k : ℝ) * (y : ℝ) * ξ) ≤ (2 * (2 * (X : ℝ)) ^ (k - 1))⁻¹ := by
      intro y hy; rw [mem_filter] at hy ⊢; refine ⟨hy.1, ?_⟩
      have htop := hy.2.2 j_top
      have hjval : (j_top : ℕ) + 1 = k - 1 := by dsimp [j_top, d]; omega
      have hch : k.choose ((j_top : ℕ) + 1) = k := by
        rw [hjval]
        have h1 := Nat.choose_symm_add (a := k - 1) (b := 1)
        rw [show k - 1 + 1 = k by omega, Nat.choose_one_right] at h1
        simpa [add_comm] using h1
      have hαtop : α y j_top = -((k : ℝ) * (y : ℝ) * ξ) := by
        dsimp [α]; rw [hch, show k - ((j_top : ℕ) + 1) = 1 by omega, pow_one]; ring
      have hδtop : δ j_top = (2 * (2 * (X : ℝ)) ^ (k - 1))⁻¹ := by dsimp [δ]; rw [hjval]
      rw [hαtop, sub_neg_eq_add, hδtop] at htop; exact htop
    have hcard_le : (((Finset.Icc 1 X).filter fun y ↦ γ ∈ T y).card : ℝ) ≤
        (4 * (k : ℝ) + 1) * (X : ℝ) * W :=
      (Nat.cast_le.mpr (Finset.card_le_card hsub_filt)).trans (card_overlap_le hk hX hq hcop hξ)
    have hfilt : ∑ y ∈ Finset.Icc 1 X, (T y).indicator g γ =
        ∑ y ∈ (Finset.Icc 1 X).filter fun y ↦ γ ∈ T y, g γ := by
      rw [sum_filter]
      exact sum_congr rfl fun y _ ↦ by by_cases hy : γ ∈ T y <;> simp [indicator, hy]
    rw [hfilt, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard_le (hg_nn γ)
  have hU₀_eq_U₁ : ∫ γ in U₀, g γ = ∫ γ in U₁, g γ := by
    have hae : U₀ =ᵐ[volume] U₁ := by
      rw [volume_pi]
      simpa only [U₀, U₁, pi_univ_Icc] using
        (Measure.univ_pi_Ico_ae_eq_Icc (μ := fun _ : Fin d ↦ (volume : Measure ℝ))
          (f := fun _ : Fin d ↦ (0 : ℝ)) (g := fun _ : Fin d ↦ (1 : ℝ)))
    exact setIntegral_congr_set hae
  calc ∑ y ∈ Finset.Icc 1 X,
          ∫ γ in Set.univ.pi (fun j ↦ Ico (α y j - δ j) (α y j + δ j)), g γ
      ≤ ∑ y ∈ Finset.Icc 1 X, ∫ γ in T y, g γ :=
        sum_le_sum fun y _ ↦ setIntegral_box_le_torusSlice hδ_le hg_cont hg_nn hg_per
    _ = ∫ γ in U₀, ∑ y ∈ Finset.Icc 1 X, (T y).indicator g γ := by
        simp_rw [hind]; rw [integral_finsetSum _ fun y _ ↦ hg_int_U₀.indicator (hT_meas y)]
    _ ≤ ∫ γ in U₀, ((4 * (k : ℝ) + 1) * (X : ℝ) * W) * g γ :=
        setIntegral_mono_on (integrable_finsetSum _ fun y _ ↦ hg_int_U₀.indicator (hT_meas y))
          (hg_int_U₀.const_mul _) hU₀_meas hmult
    _ = ((4 * (k : ℝ) + 1) * (X : ℝ) * W) * ∫ γ in U₁, g γ := by
        rw [integral_const_mul, hU₀_eq_U₁]
    _ ≤ ((4 * (k : ℝ) + 1) * (X : ℝ) * W) * (vinogradovCount s d (2 * X) : ℝ) :=
        mul_le_mul_of_nonneg_left (integral_norm_twistedWeylSum_pow_le hc)
          (by have : (0 : ℝ) < q := Nat.cast_pos.mpr hq; positivity)

private lemma bourgain_weyl_pow_bound {k : ℕ} (hk : 3 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ C_tot > 0, ∀ (X q : ℕ) (a : ℤ) (ξ : ℝ),
      1 ≤ X → 1 ≤ q → IsCoprime a (q : ℤ) → |ξ - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 →
        ‖weylSum k X ξ‖ ^ (2 * vinogradovCritical (k - 1)) ≤
          C_tot * (X : ℝ) ^ ((2 * vinogradovCritical (k - 1) : ℝ) * (1 + ε)) *
            ((q : ℝ)⁻¹ + (X : ℝ)⁻¹ + (q : ℝ) / (X : ℝ) ^ k) := by
  set d : ℕ := k - 1; set s : ℕ := vinogradovCritical d
  have hs_pos : 1 ≤ s := vinogradovCritical_pos (by omega)
  have h2s_pos : 1 ≤ 2 * s := by omega
  set ε' : ℝ := ((2 * s : ℕ) : ℝ) * ε / 2; have hε'_pos : 0 < ε' := by positivity
  obtain ⟨C_bdg, hC_bdg_pos, hbdg⟩ :=
    bourgainDemeterGuth_vinogradovMeanValue_critical (k := d) (by omega) hε'_pos
  set C_d : ℝ := 1 + Real.pi * (d : ℝ); set C_log : ℝ := (2 * (1 + (ε / 2)⁻¹)) ^ (2 * s)
  set C_tot : ℝ :=
    C_d ^ (2 * s) * C_log * (4 * (k : ℝ) + 1) * (2 : ℝ) ^ s * (C_bdg * (2 : ℝ) ^ ((s : ℝ) + ε'))
  have hC_tot_pos : 0 < C_tot := by
    have : 0 < C_d := by dsimp [C_d]; positivity
    have : 0 < C_log := by dsimp [C_log]; positivity
    dsimp [C_tot]; positivity
  refine ⟨C_tot, hC_tot_pos, fun X q a ξ hX hq hcop hξ ↦ ?_⟩
  have hX_pos : (0 : ℝ) < X := Nat.cast_pos.mpr hX; have hX1 : (1 : ℝ) ≤ X := Nat.one_le_cast.mpr hX
  set W : ℝ := (q : ℝ)⁻¹ + (X : ℝ)⁻¹ + (q : ℝ) / (X : ℝ) ^ k
  have hW_pos : 0 < W := by have : (0 : ℝ) < q := Nat.cast_pos.mpr hq; positivity
  set L : ℝ := ∫ β in Icc (0 : ℝ) 1, Real.expSumCap (2 * (X : ℝ)) β
  obtain ⟨hL_ge2, hL_le⟩ := integral_Icc_expSumCap_bounds hX
  have hL_pos : 0 < L := lt_of_lt_of_le two_pos hL_ge2
  set δ : Fin d → ℝ := fun j ↦ (2 * (2 * (X : ℝ)) ^ ((j : ℕ) + 1))⁻¹
  have hδ_pos : ∀ j, 0 < δ j := fun j ↦ by dsimp [δ]; positivity
  let α : ℕ → Fin d → ℝ := fun y j ↦
    (k.choose ((j : ℕ) + 1) : ℝ) * (-(y : ℝ)) ^ (k - ((j : ℕ) + 1)) * ξ
  let Box : ℕ → Set (Fin d → ℝ) := fun y ↦ Set.univ.pi fun j ↦ Ico (α y j - δ j) (α y j + δ j)
  let cβ : ℝ → Fin (2 * X) → ℂ := fun β n ↦
    stdExp (ξ * (((n : ℕ) + 1 : ℕ) : ℝ) ^ k + β * (((n : ℕ) + 1 : ℕ) : ℝ))
  let F : (Fin d → ℝ) → ℝ → ℝ := fun γ β ↦
    Real.expSumCap (2 * (X : ℝ)) β * ‖twistedWeylSum d (2 * X) (cβ β) γ‖ ^ (2 * s)
  have hvolB : ∀ y : ℕ, (volume (Box y)).toReal = ((2 * (X : ℝ)) ^ s)⁻¹ := fun y ↦ by
    rw [Real.volume_pi_Ico_toReal (fun j ↦ by linarith [hδ_pos j])]
    have hterm : ∀ j : Fin d, (α y j + δ j) - (α y j - δ j) =
        ((2 * (X : ℝ)) ^ ((j : ℕ) + 1))⁻¹ := fun j ↦ by
      dsimp [δ]; have hpos : (0 : ℝ) < (2 * (X : ℝ)) ^ ((j : ℕ) + 1) := by positivity
      field_simp [hpos.ne']; ring
    simp_rw [hterm]
    rw [prod_inv_distrib, prod_pow_eq_pow_sum, sum_fin_add_one_eq_vinogradovCritical]
  have hvolB_ne_top : ∀ y : ℕ, volume (Box y) ≠ ⊤ := fun y ↦ by
    rw [Real.volume_pi_Ico]; exact ENNReal.prod_ne_top fun _ _ ↦ ENNReal.ofReal_ne_top
  have hpoint_y : ∀ y ∈ Finset.Icc 1 X, ∀ γ ∈ Box y,
      ‖weylSum k X ξ‖ ^ (2 * s) ≤
        C_d ^ (2 * s) * L ^ (2 * s - 1) * ∫ β in Icc (0 : ℝ) 1, F γ β := fun y hy γ hγ ↦ by
    have hγ_abs : ∀ j : Fin d, |α y j - γ j| ≤ δ j := fun j ↦ by
      have hj := Set.mem_Ico.mp (hγ j (Set.mem_univ j))
      rw [abs_le]; exact ⟨by linarith, by linarith⟩
    have hpow1 := pow_le_pow_left₀ (norm_nonneg _)
      (norm_weylSum_le_integral_of_mem_box hk hX hy ξ hγ_abs) (2 * s)
    rw [mul_pow] at hpow1
    have hholder := weighted_holder_Icc (w := Real.expSumCap (2 * (X : ℝ)))
      (g := fun β ↦ ‖twistedWeylSum d (2 * X) (cβ β) γ‖) h2s_pos (measurable_expSumCap _)
      (by unfold twistedWeylSum; dsimp only [cβ]; fun_prop)
      (fun β ↦ Real.expSumCap_nonneg (by positivity) β)
      ⟨2 * (X : ℝ), fun β ↦ Real.expSumCap_le_left _ β⟩ (fun _ ↦ norm_nonneg _) hL_pos
    exact hpow1.trans ((mul_le_mul_of_nonneg_left hholder (by positivity)).trans_eq (by ring))
  have hF_int_prod : ∀ y : ℕ, Integrable (Function.uncurry F)
      ((volume.restrict (Box y)).prod (volume.restrict (Icc (0 : ℝ) 1))) := fun y ↦ by
    have : IsFiniteMeasure (volume.restrict (Box y)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr (hvolB_ne_top y)⟩
    have hF_meas : Measurable (Function.uncurry F) :=
      ((measurable_expSumCap _).comp measurable_snd).mul
        (by unfold twistedWeylSum; dsimp only [cβ]; fun_prop : Continuous fun p : (Fin d → ℝ) × ℝ ↦
          ‖twistedWeylSum d (2 * X) (cβ p.2) p.1‖ ^ (2 * s)).measurable
    refine Integrable.of_bound hF_meas.aestronglyMeasurable
      ((2 * (X : ℝ)) * (2 * (X : ℝ)) ^ (2 * s)) (Filter.Eventually.of_forall fun p ↦ ?_)
    change |F p.1 p.2| ≤ _
    rw [abs_of_nonneg (mul_nonneg (Real.expSumCap_nonneg (by positivity) p.2)
      (pow_nonneg (norm_nonneg _) _))]
    have htw : ‖twistedWeylSum d (2 * X) (cβ p.2) p.1‖ ≤ 2 * (X : ℝ) := by
      exact_mod_cast norm_twistedWeylSum_le (d := d) (N := 2 * X) (c := cβ p.2)
        (fun n ↦ by dsimp [cβ]; rw [norm_stdExp]) p.1
    exact mul_le_mul (Real.expSumCap_le_left _ p.2)
      (pow_le_pow_left₀ (norm_nonneg _) htw (2 * s)) (pow_nonneg (norm_nonneg _) _) (by positivity)
  have havg_y : ∀ y ∈ Finset.Icc 1 X,
      ((2 * (X : ℝ)) ^ s)⁻¹ * ‖weylSum k X ξ‖ ^ (2 * s) ≤
        C_d ^ (2 * s) * L ^ (2 * s - 1) * ∫ β in Icc (0 : ℝ) 1,
          Real.expSumCap (2 * (X : ℝ)) β *
            ∫ γ in Box y, ‖twistedWeylSum d (2 * X) (cβ β) γ‖ ^ (2 * s) := fun y hy ↦ by
    have hmono := setIntegral_mono_on (integrableOn_const (hvolB_ne_top y))
      (((hF_int_prod y).integral_prod_left).const_mul _)
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico) (hpoint_y y hy)
    rw [setIntegral_const, smul_eq_mul, measureReal_def, hvolB y, integral_const_mul] at hmono
    dsimp only [Function.uncurry] at hmono
    rw [integral_integral_swap (hF_int_prod y)] at hmono
    refine hmono.trans_eq ?_; congr 1
    exact setIntegral_congr_fun measurableSet_Icc fun β _ ↦ integral_const_mul _ _
  have hsum_avg : (X : ℝ) * (((2 * (X : ℝ)) ^ s)⁻¹ * ‖weylSum k X ξ‖ ^ (2 * s)) ≤
      C_d ^ (2 * s) * L ^ (2 * s) *
        ((4 * (k : ℝ) + 1) * (X : ℝ) * W) * (vinogradovCount s d (2 * X) : ℝ) := by
    have hint_β : ∀ y ∈ Finset.Icc 1 X,
        IntegrableOn (fun β : ℝ ↦ Real.expSumCap (2 * (X : ℝ)) β *
          ∫ γ in Box y, ‖twistedWeylSum d (2 * X) (cβ β) γ‖ ^ (2 * s)) (Icc (0 : ℝ) 1) := fun y _ ↦
      ((hF_int_prod y).integral_prod_right).congr (Filter.Eventually.of_forall fun β ↦ by
        dsimp [Function.uncurry, F]; exact integral_const_mul _ _)
    have hL_pow : L ^ (2 * s - 1) * L = L ^ (2 * s) := by
      rw [← pow_succ, Nat.sub_add_cancel h2s_pos]
    calc (X : ℝ) * (((2 * (X : ℝ)) ^ s)⁻¹ * ‖weylSum k X ξ‖ ^ (2 * s))
        = ∑ _y ∈ Finset.Icc 1 X, (((2 * (X : ℝ)) ^ s)⁻¹ * ‖weylSum k X ξ‖ ^ (2 * s)) := by simp
      _ ≤ C_d ^ (2 * s) * L ^ (2 * s - 1) * ∫ β in Icc (0 : ℝ) 1, Real.expSumCap (2 * (X : ℝ)) β *
            ∑ y ∈ Finset.Icc 1 X, ∫ γ in Box y, ‖twistedWeylSum d (2 * X) (cβ β) γ‖ ^ (2 * s) := by
          refine (sum_le_sum havg_y).trans_eq ?_
          rw [← mul_sum, ← integral_finsetSum _ hint_β]; congr 1
          exact setIntegral_congr_fun measurableSet_Icc fun β _ ↦ (mul_sum _ _ _).symm
      _ ≤ C_d ^ (2 * s) * L ^ (2 * s - 1) * ∫ β in Icc (0 : ℝ) 1, Real.expSumCap (2 * (X : ℝ)) β *
            (((4 * (k : ℝ) + 1) * (X : ℝ) * W) * (vinogradovCount s d (2 * X) : ℝ)) :=
          mul_le_mul_of_nonneg_left (setIntegral_mono_on
            ((integrable_finsetSum (Finset.Icc 1 X) hint_β).congr
              (Filter.Eventually.of_forall fun β ↦ (mul_sum _ _ _).symm))
            ((integrableOn_expSumCap_Icc (by positivity)).mul_const _) measurableSet_Icc
            fun β _ ↦ mul_le_mul_of_nonneg_left
              (sum_box_integral_twistedWeylSum_le hk hX hq hcop hξ
                (fun n ↦ by dsimp [cβ]; rw [norm_stdExp]))
              (Real.expSumCap_nonneg (by positivity) β)) (by positivity)
      _ = C_d ^ (2 * s) * L ^ (2 * s) *
            ((4 * (k : ℝ) + 1) * (X : ℝ) * W) * (vinogradovCount s d (2 * X) : ℝ) := by
          rw [integral_mul_const]
          linear_combination C_d ^ (2 * s) * ((4 * (k : ℝ) + 1) * (X : ℝ) * W) *
            (vinogradovCount s d (2 * X) : ℝ) * hL_pow
  have hnorm_pow_le : ‖weylSum k X ξ‖ ^ (2 * s) ≤
      C_d ^ (2 * s) * L ^ (2 * s) * (4 * (k : ℝ) + 1) * W *
        ((2 : ℝ) ^ s * (X : ℝ) ^ s) * (vinogradovCount s d (2 * X) : ℝ) := by
    have hcancel : (X : ℝ) * (((2 * (X : ℝ)) ^ s)⁻¹ * ‖weylSum k X ξ‖ ^ (2 * s)) ≤
        (X : ℝ) * (((2 * (X : ℝ)) ^ s)⁻¹ *
          (C_d ^ (2 * s) * L ^ (2 * s) * (4 * (k : ℝ) + 1) * W *
            ((2 : ℝ) ^ s * (X : ℝ) ^ s) * (vinogradovCount s d (2 * X) : ℝ))) := by
      refine hsum_avg.trans_eq ?_
      rw [mul_pow]; have h2X_ne : (2 : ℝ) ^ s * (X : ℝ) ^ s ≠ 0 := by positivity
      field_simp [h2X_ne]
    exact le_of_mul_le_mul_left (le_of_mul_le_mul_left hcancel hX_pos) (by positivity)
  have hL_rpow : L ^ (2 * s) ≤ C_log * (X : ℝ) ^ ε' := by
    have hlog_le : Real.log (X : ℝ) ≤ (ε / 2)⁻¹ * (X : ℝ) ^ (ε / 2) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hX_pos (ε / 2))
      rw [Real.log_rpow hX_pos] at h1
      rw [inv_mul_eq_div, le_div_iff₀ (by linarith)]; linarith
    have h1_le : (1 : ℝ) ≤ (X : ℝ) ^ (ε / 2) := Real.one_le_rpow hX1 (by linarith)
    have hL_bound : L ≤ (2 * (1 + (ε / 2)⁻¹)) * (X : ℝ) ^ (ε / 2) := by
      calc L ≤ 2 * (1 + Real.log (X : ℝ)) := hL_le
        _ ≤ 2 * ((X : ℝ) ^ (ε / 2) + (ε / 2)⁻¹ * (X : ℝ) ^ (ε / 2)) := by linarith
        _ = (2 * (1 + (ε / 2)⁻¹)) * (X : ℝ) ^ (ε / 2) := by ring
    calc L ^ (2 * s) ≤ ((2 * (1 + (ε / 2)⁻¹)) * (X : ℝ) ^ (ε / 2)) ^ (2 * s) :=
          pow_le_pow_left₀ hL_pos.le hL_bound (2 * s)
      _ = C_log * (X : ℝ) ^ ε' := by
          rw [mul_pow]; congr 1
          rw [← Real.rpow_natCast ((X : ℝ) ^ (ε / 2)) (2 * s), ← Real.rpow_mul hX_pos.le]
          congr 1; dsimp [ε']; ring
  have hbdg_2X : (vinogradovCount s d (2 * X) : ℝ) ≤
      (C_bdg * (2 : ℝ) ^ ((s : ℝ) + ε')) * (X : ℝ) ^ ((s : ℝ) + ε') := by
    have h := hbdg (2 * X) (by omega)
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow zero_le_two hX_pos.le] at h
    exact h.trans_eq (by ring)
  have hX_exp : (X : ℝ) ^ ε' * (X : ℝ) ^ s * (X : ℝ) ^ ((s : ℝ) + ε') =
      (X : ℝ) ^ ((2 * s : ℝ) * (1 + ε)) := by
    rw [← Real.rpow_natCast (X : ℝ) s, ← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]
    congr 1; dsimp [ε']; push_cast; ring
  calc ‖weylSum k X ξ‖ ^ (2 * s)
      ≤ C_d ^ (2 * s) * L ^ (2 * s) * (4 * (k : ℝ) + 1) * W *
          ((2 : ℝ) ^ s * (X : ℝ) ^ s) * (vinogradovCount s d (2 * X) : ℝ) := hnorm_pow_le
    _ ≤ C_d ^ (2 * s) * (C_log * (X : ℝ) ^ ε') * (4 * (k : ℝ) + 1) * W *
          ((2 : ℝ) ^ s * (X : ℝ) ^ s) *
          ((C_bdg * (2 : ℝ) ^ ((s : ℝ) + ε')) * (X : ℝ) ^ ((s : ℝ) + ε')) := by
        have : 0 ≤ C_d := by dsimp [C_d]; positivity
        have : 0 ≤ C_log := by dsimp [C_log]; positivity
        gcongr
    _ = C_tot * (X : ℝ) ^ ((2 * s : ℝ) * (1 + ε)) * W := by rw [← hX_exp]; dsimp [C_tot]; ring

/-- Bourgain's sharpened Weyl inequality: for every degree $k \ge 2$ and $\varepsilon > 0$, there
exists $C > 0$ such that for all $X \ge 1$, $q \ge 1$, coprime $a \in \mathbb{Z}$ and $q$, and
$|\xi - a/q| \le q^{-2}$,
$|f_k(\xi; X)| \le C X^{1+\varepsilon}(q^{-1} + X^{-1} + q X^{-k})^{1/(k(k-1))}$. -/
theorem exists_bourgain_weyl_inequality {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ (X q : ℕ) (a : ℤ) (ξ : ℝ),
      1 ≤ X → 1 ≤ q → IsCoprime a (q : ℤ) → |ξ - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 →
        ‖weylSum k X ξ‖ ≤ C * (X : ℝ) ^ (1 + ε) *
          ((q : ℝ)⁻¹ + (X : ℝ)⁻¹ + (q : ℝ) / (X : ℝ) ^ k) ^ (1 / ((k : ℝ) * ((k : ℝ) - 1))) := by
  by_cases hk2 : k = 2
  · subst hk2
    obtain ⟨C, hC_pos, hweyl, _⟩ := exists_weyl_inequality (k := 2) (by omega) hε
    refine ⟨C, hC_pos, fun X q a ξ hX hq hcop hξ ↦ ?_⟩
    have hexp :
        (1 : ℝ) / (((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - 1)) = (2 : ℝ) ^ (1 - ((2 : ℕ) : ℝ)) := by
      push_cast; rw [show (1 : ℝ) - 2 = -1 by ring, Real.rpow_neg_one]; norm_num
    rw [hexp]; exact hweyl X q a ξ hX hq hcop hξ
  · have hk3 : 3 ≤ k := by omega
    obtain ⟨C_tot, hC_tot_pos, hpow⟩ := bourgain_weyl_pow_bound hk3 hε
    set s : ℕ := vinogradovCritical (k - 1)
    set θ : ℝ := 1 / ((k : ℝ) * ((k : ℝ) - 1))
    have h2s_eq : ((2 * s : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
      have hnat : 2 * s = (k - 1) * k := by
        simpa [Nat.sub_add_cancel (by omega : 1 ≤ k)] using two_mul_vinogradovCritical (k - 1)
      rw [hnat, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one, mul_comm]
    have h2s_pos : (0 : ℝ) < ((2 * s : ℕ) : ℝ) := by
      rw [h2s_eq]; have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hk3
      nlinarith
    have hθ_pos : 0 < θ := by dsimp [θ]; rw [← h2s_eq]; positivity
    have hθ_inv : θ = ((2 * s : ℕ) : ℝ)⁻¹ := by dsimp [θ]; rw [← h2s_eq, one_div]
    refine ⟨C_tot ^ θ, Real.rpow_pos_of_pos hC_tot_pos θ, fun X q a ξ hX hq hcop hξ ↦ ?_⟩
    have hX_pos : (0 : ℝ) < X := Nat.cast_pos.mpr hX
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    set W : ℝ := (q : ℝ)⁻¹ + (X : ℝ)⁻¹ + (q : ℝ) / (X : ℝ) ^ k
    have hW_pos : 0 < W := by positivity
    have hlhs : (‖weylSum k X ξ‖ ^ (2 * s)) ^ θ = ‖weylSum k X ξ‖ := by
      rw [hθ_inv, ← Real.rpow_natCast _ (2 * s), ← Real.rpow_mul (norm_nonneg _),
        mul_inv_cancel₀ h2s_pos.ne', Real.rpow_one]
    have hrhs : (C_tot * (X : ℝ) ^ ((2 * s : ℝ) * (1 + ε)) * W) ^ θ =
        C_tot ^ θ * (X : ℝ) ^ (1 + ε) * W ^ θ := by
      rw [Real.mul_rpow (by positivity) hW_pos.le,
        Real.mul_rpow hC_tot_pos.le (Real.rpow_nonneg hX_pos.le _)]
      congr 2; rw [hθ_inv, ← Real.rpow_mul hX_pos.le]; congr 1
      have hcast : ((2 * s : ℕ) : ℝ) = (2 * s : ℝ) := by push_cast; rfl
      rw [← hcast]; field_simp [h2s_pos.ne']
    rw [← hlhs, ← hrhs]
    exact Real.rpow_le_rpow (pow_nonneg (norm_nonneg _) _) (hpow X q a ξ hX hq hcop hξ) hθ_pos.le

/-! ### Complete modular exponential sum bound -/

/-- Bourgain's power-saving estimate for normalized complete modular sums: for every degree
$k \ge 2$ and $\varepsilon > 0$, there exists $C > 0$ such that for all $q \ge 1$ and
$a \in \mathbb{Z}$ coprime to $q$,
$|q^{-1} S_k(q, a)| \le C q^{\varepsilon - 1/(k(k-1))}$. -/
theorem exists_completeModSum_bourgain_bound {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ (q : ℕ) (a : ℤ), 1 ≤ q → IsCoprime a (q : ℤ) →
      ‖(q : ℂ)⁻¹ * completeModSum k q a‖ ≤ C * (q : ℝ) ^ (ε - 1 / ((k : ℝ) * ((k : ℝ) - 1))) := by
  obtain ⟨C₀, hC₀_pos, hweyl⟩ := exists_bourgain_weyl_inequality hk hε
  set θ : ℝ := 1 / ((k : ℝ) * ((k : ℝ) - 1))
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hθ_pos : 0 < θ := by dsimp [θ]; exact one_div_pos.mpr (by nlinarith)
  have hθ_le_one : θ ≤ 1 := by dsimp [θ]; rw [div_le_one (by nlinarith)]; nlinarith
  refine ⟨3 * C₀, by positivity, fun q a hq hcop ↦ ?_⟩
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hmod_eq : completeModSum k q a = weylSum k q ((a : ℝ) / q) := by
    rw [completeModSum_def, weylSum_def]
    exact sum_congr rfl fun r _ ↦ by rw [div_mul_eq_mul_div]
  have hspec := hweyl q q a ((a : ℝ) / q) hq hq hcop (by rw [sub_self, abs_zero]; positivity)
  rw [← hmod_eq] at hspec
  have hW_le : (q : ℝ)⁻¹ + (q : ℝ)⁻¹ + (q : ℝ) / (q : ℝ) ^ k ≤ 3 * (q : ℝ)⁻¹ := by
    have hpow : (q : ℝ) ^ 2 ≤ (q : ℝ) ^ k := pow_le_pow_right₀ (Nat.one_le_cast.mpr hq) hk
    have hterm : (q : ℝ) / (q : ℝ) ^ k ≤ (q : ℝ)⁻¹ :=
      (div_le_iff₀ (by positivity)).mpr
        ((by field_simp [hq_pos.ne'] : (q : ℝ) = (q : ℝ)⁻¹ * (q : ℝ) ^ 2).trans_le
          (mul_le_mul_of_nonneg_left hpow (by positivity)))
    linarith
  have hW_rpow : ((q : ℝ)⁻¹ + (q : ℝ)⁻¹ + (q : ℝ) / (q : ℝ) ^ k) ^ θ ≤ 3 * (q : ℝ) ^ (-θ) :=
    (Real.rpow_le_rpow (by positivity) hW_le hθ_pos.le).trans
      ((Real.mul_rpow (by positivity) (by positivity)).trans_le
        ((mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le (by norm_num)
          hθ_le_one).trans_eq (Real.rpow_one 3)) (by positivity)).trans_eq
          (by rw [Real.inv_rpow hq_pos.le, Real.rpow_neg hq_pos.le])))
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  calc (q : ℝ)⁻¹ * ‖completeModSum k q a‖
      ≤ (q : ℝ)⁻¹ * (C₀ * (q : ℝ) ^ (1 + ε) * (3 * (q : ℝ) ^ (-θ))) :=
        mul_le_mul_of_nonneg_left
          (hspec.trans (mul_le_mul_of_nonneg_left hW_rpow (by positivity))) (by positivity)
    _ = 3 * C₀ * ((q : ℝ) ^ (-1 : ℝ) * (q : ℝ) ^ (1 + ε) * (q : ℝ) ^ (-θ)) := by
        rw [Real.rpow_neg_one]; ring
    _ = 3 * C₀ * (q : ℝ) ^ (ε - θ) := by
        rw [← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos]; congr 2; ring

end CircleMethod
