module

public import PaperLib.NumberTheory.DiophantineApproximation.BucketDeterminant
public import Mathlib.NumberTheory.Chebyshev

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.NumberField.Ideal.Basic
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.RingTheory.Ideal.Maximal

/-!
# Salberger Multi-Prime Determinant Covering on Hypersurfaces

This module proves the number-field Salberger determinant covering theorem
(`NumberField.hypersurface_determinant_covering`), combining the bad-prime product bound, Chebyshev
prime pool, minimal product subset extraction, and single-bucket auxiliary form construction from
`BucketDeterminant`.

## Main declarations

- `NumberField.hypersurface_determinant_covering`: Salberger multi-prime determinant covering for
  monic projective hypersurfaces over number fields.
-/

public section

open Filter Topology
open scoped LinearAlgebra.Projectivization NumberField

namespace NumberField

/-! ### Part 1: Bad-Prime Product Bound -/

section BadPrimes

variable {K : Type*} [Field K] [NumberField K]

omit [NumberField K] in
private lemma infinitePlace_natCast_le (w : InfinitePlace K) (k : ℕ) :
    w (k : K) ≤ (k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, Nat.cast_succ]
    calc w ((k : K) + 1)
      _ ≤ w (k : K) + w 1 := w.1.add_le _ _
      _ ≤ (k : ℝ) + 1 := by rw [map_one]; linarith

private lemma finitePlace_natCast_le_one (v : FinitePlace K) (k : ℕ) :
    v (k : K) ≤ 1 := by
  have hk : ((k : 𝓞 K) : K) = (k : K) := by simp
  rw [← hk]
  exact FinitePlace.apply_le_one v (k : 𝓞 K)

private lemma finitePlace_eval_pderiv_le {n δ : ℕ} (v : FinitePlace K)
    {f : MvPolynomial (Fin (n + 2)) K} (hfh : f.IsHomogeneous δ) (x : Fin (n + 2) → K) :
    v (MvPolynomial.eval x (MvPolynomial.pderiv 0 f)) ≤
      (⨆ m : f.support, v (f.coeff m.1)) * (⨆ r : Fin (n + 2), v (x r)) ^ (δ - 1) := by
  classical
  have hBnn : 0 ≤ (⨆ m : f.support, v (f.coeff m.1)) *
      (⨆ r : Fin (n + 2), v (x r)) ^ (δ - 1) :=
    mul_nonneg (Real.iSup_nonneg fun _ ↦ AbsoluteValue.nonneg v.1 _)
      (pow_nonneg (Real.iSup_nonneg fun _ ↦ AbsoluteValue.nonneg v.1 _) _)
  rw [(MvPolynomial.pderiv 0 f).as_sum, map_sum]
  refine finitePlace_sum_le v _ _ hBnn fun s hs ↦ ?_
  have hs_mem : s + Finsupp.single 0 1 ∈ f.support := by
    rw [MvPolynomial.mem_support_iff] at hs ⊢
    intro h0
    apply hs
    rw [MvPolynomial.coeff_pderiv, h0, zero_mul]
  have hs_deg : s.degree = δ - 1 := by
    have hdeg := hfh (MvPolynomial.mem_support_iff.mp hs_mem)
    rw [Finsupp.weight_apply] at hdeg
    simp only [Pi.one_apply, smul_eq_mul, mul_one] at hdeg
    rw [Finsupp.sum_fintype _ (fun _ a ↦ a) (fun _ ↦ rfl), ← Finsupp.degree_eq_sum] at hdeg
    rw [Finsupp.degree_eq_sum] at hdeg
    simp_rw [Finsupp.add_apply] at hdeg
    rw [Finset.sum_add_distrib] at hdeg
    have h1 : (∑ j : Fin (n + 2), Finsupp.single (0 : Fin (n + 2)) 1 j) = 1 := by
      simp [Finsupp.single_apply]
    rw [h1, ← Finsupp.degree_eq_sum] at hdeg
    omega
  have hev : MvPolynomial.eval x (MvPolynomial.monomial s ((MvPolynomial.pderiv 0 f).coeff s)) =
      ((s 0 + 1 : ℕ) : K) * f.coeff (s + Finsupp.single 0 1) *
        MvPolynomial.eval x (MvPolynomial.monomial s (1 : K)) := by
    simp only [MvPolynomial.eval_monomial, MvPolynomial.coeff_pderiv, Nat.cast_add, Nat.cast_one,
      one_mul]
    ring
  rw [hev, map_mul, map_mul]
  have h1 : v ((s 0 + 1 : ℕ) : K) ≤ 1 := finitePlace_natCast_le_one v (s 0 + 1)
  have h2 : v (f.coeff (s + Finsupp.single 0 1)) ≤ ⨆ m : f.support, v (f.coeff m.1) :=
    le_ciSup_of_le (Finite.bddAbove_range _) ⟨s + Finsupp.single 0 1, hs_mem⟩ le_rfl
  have h3 : v (MvPolynomial.eval x (MvPolynomial.monomial s (1 : K))) ≤
      (⨆ r : Fin (n + 2), v (x r)) ^ (δ - 1) :=
    finitePlace_eval_monomial_le v s hs_deg x
  calc v ((s 0 + 1 : ℕ) : K) * v (f.coeff (s + Finsupp.single 0 1)) *
        v (MvPolynomial.eval x (MvPolynomial.monomial s (1 : K)))
    _ ≤ 1 * (⨆ m : f.support, v (f.coeff m.1)) * (⨆ r : Fin (n + 2), v (x r)) ^ (δ - 1) :=
        mul_le_mul (mul_le_mul h1 h2 (AbsoluteValue.nonneg v.1 _) zero_le_one) h3
          (AbsoluteValue.nonneg v.1 _)
          (mul_nonneg zero_le_one (Real.iSup_nonneg fun _ ↦ AbsoluteValue.nonneg v.1 _))
    _ = (⨆ m : f.support, v (f.coeff m.1)) * (⨆ r : Fin (n + 2), v (x r)) ^ (δ - 1) := by
        rw [one_mul]

omit [NumberField K] in
private lemma infinitePlace_eval_pderiv_le {n δ : ℕ} (w : InfinitePlace K)
    {f : MvPolynomial (Fin (n + 2)) K} (hfh : f.IsHomogeneous δ) (x : Fin (n + 2) → K) :
    w (MvPolynomial.eval x (MvPolynomial.pderiv 0 f)) ≤
      (((monomialsOfDeg (n + 2) δ).card * δ : ℕ) : ℝ) *
        (⨆ m : f.support, w (f.coeff m.1)) * (⨆ r : Fin (n + 2), w (x r)) ^ (δ - 1) := by
  classical
  rw [(MvPolynomial.pderiv 0 f).as_sum, map_sum]
  refine le_trans (infinitePlace_sum_le w _ _) ?_
  have hcard_le : (MvPolynomial.pderiv 0 f).support.card ≤ (monomialsOfDeg (n + 2) δ).card := by
    have hinj : Function.Injective (fun s : Fin (n + 2) →₀ ℕ ↦ s + Finsupp.single 0 1) :=
      add_left_injective _
    rw [← Finset.card_image_of_injective _ hinj]
    refine Finset.card_le_card fun m hm ↦ ?_
    rcases Finset.mem_image.mp hm with ⟨s, hs, rfl⟩
    have hs_mem : s + Finsupp.single 0 1 ∈ f.support := by
      rw [MvPolynomial.mem_support_iff] at hs ⊢
      intro h0; apply hs; rw [MvPolynomial.coeff_pderiv, h0, zero_mul]
    rw [mem_monomialsOfDeg]
    have hw := hfh (MvPolynomial.mem_support_iff.mp hs_mem)
    rw [Finsupp.weight_apply] at hw
    simp only [Pi.one_apply, smul_eq_mul, mul_one] at hw
    rw [Finsupp.sum_fintype _ (fun _ a ↦ a) (fun _ ↦ rfl), ← Finsupp.degree_eq_sum] at hw
    exact hw
  calc ∑ s ∈ (MvPolynomial.pderiv 0 f).support,
        w (MvPolynomial.eval x (MvPolynomial.monomial s ((MvPolynomial.pderiv 0 f).coeff s)))
    _ ≤ ∑ _s ∈ (MvPolynomial.pderiv 0 f).support,
          (δ : ℝ) * (⨆ m : f.support, w (f.coeff m.1)) *
            (⨆ r : Fin (n + 2), w (x r)) ^ (δ - 1) := by
        refine Finset.sum_le_sum fun s hs ↦ ?_
        have hs_mem : s + Finsupp.single 0 1 ∈ f.support := by
          rw [MvPolynomial.mem_support_iff] at hs ⊢
          intro h0; apply hs; rw [MvPolynomial.coeff_pderiv, h0, zero_mul]
        have hdeg_add : (s + Finsupp.single 0 1).degree = δ := by
          have hw := hfh (MvPolynomial.mem_support_iff.mp hs_mem)
          rw [Finsupp.weight_apply] at hw
          simp only [Pi.one_apply, smul_eq_mul, mul_one] at hw
          rw [Finsupp.sum_fintype _ (fun _ a ↦ a) (fun _ ↦ rfl), ← Finsupp.degree_eq_sum] at hw
          exact hw
        have hs_deg_add : s.degree + 1 = δ := by
          have h := hdeg_add
          rw [Finsupp.degree_eq_sum] at h
          simp_rw [Finsupp.add_apply] at h
          rw [Finset.sum_add_distrib] at h
          have h1 : (∑ j : Fin (n + 2), Finsupp.single (0 : Fin (n + 2)) 1 j) = 1 := by
            simp [Finsupp.single_apply]
          rw [h1, ← Finsupp.degree_eq_sum] at h
          exact h
        have hs_deg : s.degree = δ - 1 := by omega
        have hs0_le : s 0 + 1 ≤ δ := by
          have hle : s 0 ≤ s.degree := by
            rw [Finsupp.degree_eq_sum]
            exact Finset.single_le_sum (f := fun j : Fin (n + 2) ↦ s j)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (0 : Fin (n + 2)))
          omega
        have hev :
            MvPolynomial.eval x (MvPolynomial.monomial s ((MvPolynomial.pderiv 0 f).coeff s)) =
            ((s 0 + 1 : ℕ) : K) * f.coeff (s + Finsupp.single 0 1) *
              MvPolynomial.eval x (MvPolynomial.monomial s (1 : K)) := by
          simp only [MvPolynomial.eval_monomial, MvPolynomial.coeff_pderiv, Nat.cast_add,
            Nat.cast_one, one_mul]
          ring
        rw [hev, map_mul, map_mul]
        have h1 : w ((s 0 + 1 : ℕ) : K) ≤ (δ : ℝ) :=
          le_trans (infinitePlace_natCast_le w (s 0 + 1)) (Nat.cast_le.mpr hs0_le)
        have h2 : w (f.coeff (s + Finsupp.single 0 1)) ≤ ⨆ m : f.support, w (f.coeff m.1) :=
          le_ciSup_of_le (Finite.bddAbove_range _) ⟨s + Finsupp.single 0 1, hs_mem⟩ le_rfl
        have h3 : w (MvPolynomial.eval x (MvPolynomial.monomial s (1 : K))) ≤
            (⨆ r : Fin (n + 2), w (x r)) ^ (δ - 1) :=
          infinitePlace_eval_monomial_le w s hs_deg x
        exact mul_le_mul (mul_le_mul h1 h2 (AbsoluteValue.nonneg w.1 _) (by positivity)) h3
          (AbsoluteValue.nonneg w.1 _)
          (mul_nonneg (by positivity) (Real.iSup_nonneg fun _ ↦ AbsoluteValue.nonneg w.1 _))
    _ = ((MvPolynomial.pderiv 0 f).support.card : ℝ) * (δ : ℝ) *
          (⨆ m : f.support, w (f.coeff m.1)) * (⨆ r : Fin (n + 2), w (x r)) ^ (δ - 1) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (((monomialsOfDeg (n + 2) δ).card * δ : ℕ) : ℝ) *
          (⨆ m : f.support, w (f.coeff m.1)) * (⨆ r : Fin (n + 2), w (x r)) ^ (δ - 1) := by
        rw [Nat.cast_mul]
        gcongr
        · exact pow_nonneg (Real.iSup_nonneg fun _ ↦ AbsoluteValue.nonneg w.1 _) _
        · exact Real.iSup_nonneg fun _ ↦ AbsoluteValue.nonneg w.1 _

private lemma finitePlace_lt_implies_le_inv_absNorm {n δ : ℕ}
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    {f : MvPolynomial (Fin (n + 2)) K} (hf0 : f ≠ 0)
    {x : Fin (n + 2) → K} (hx : x ≠ 0) {a : K} (ha : a ≠ 0)
    (hlt : FinitePlace.mk v a <
      (⨆ m : f.support, FinitePlace.mk v (f.coeff m.1)) *
        (⨆ r : Fin (n + 2), FinitePlace.mk v (x r)) ^ (δ - 1)) :
    FinitePlace.mk v a ≤ (v.asIdeal.absNorm : ℝ)⁻¹ *
      ((⨆ m : f.support, FinitePlace.mk v (f.coeff m.1)) *
        (⨆ r : Fin (n + 2), FinitePlace.mk v (x r)) ^ (δ - 1)) := by
  have hN1 : (1 : ℝ) < (v.asIdeal.absNorm : ℝ) := by
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm v
  -- Attain both suprema at nonzero elements
  have hfsupp_ne : f.support.Nonempty := MvPolynomial.support_nonempty.mpr hf0
  obtain ⟨m₀, hm₀_mem, hm₀_max⟩ :=
    Finset.exists_max_image f.support (fun m ↦ FinitePlace.mk v (f.coeff m)) hfsupp_ne
  have hm₀_ne : f.coeff m₀ ≠ 0 := MvPolynomial.mem_support_iff.mp hm₀_mem
  have hsup_f : (⨆ m : f.support, FinitePlace.mk v (f.coeff m.1)) =
      FinitePlace.mk v (f.coeff m₀) := by
    have : Nonempty f.support := ⟨⟨m₀, hm₀_mem⟩⟩
    exact le_antisymm (ciSup_le fun m ↦ hm₀_max m.1 m.2)
      (le_ciSup_of_le (Finite.bddAbove_range _) ⟨m₀, hm₀_mem⟩ le_rfl)
  obtain ⟨r₁, hr₁⟩ := Function.ne_iff.mp hx
  obtain ⟨r₀, _, hr₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (n + 2)))
    (fun r ↦ FinitePlace.mk v (x r)) ⟨r₁, Finset.mem_univ r₁⟩
  have hr₀_ne : x r₀ ≠ 0 := fun h0 ↦ by
    have hle := hr₀_max r₁ (Finset.mem_univ r₁)
    rw [h0, map_zero] at hle
    exact (FinitePlace.pos_iff.mpr hr₁).not_ge hle
  have hsup_x : (⨆ r : Fin (n + 2), FinitePlace.mk v (x r)) = FinitePlace.mk v (x r₀) :=
    le_antisymm (ciSup_le fun r ↦ hr₀_max r (Finset.mem_univ r))
      (le_ciSup_of_le (Finite.bddAbove_range _) r₀ le_rfl)
  rw [hsup_f, hsup_x] at hlt ⊢
  rw [FinitePlace.apply_eq_absNorm_zpow (FinitePlace.mk v) ha,
    FinitePlace.apply_eq_absNorm_zpow (FinitePlace.mk v) hm₀_ne,
    FinitePlace.apply_eq_absNorm_zpow (FinitePlace.mk v) hr₀_ne,
    FinitePlace.maximalIdeal_mk v] at hlt ⊢
  set k₁ : ℤ := WithZero.log (v.valuation K a)
  set k₂ : ℤ := WithZero.log (v.valuation K (f.coeff m₀))
  set k₃ : ℤ := WithZero.log (v.valuation K (x r₀))
  rw [← zpow_natCast ((v.asIdeal.absNorm : ℝ) ^ k₃), ← zpow_mul,
    ← zpow_add₀ (by linarith)] at hlt ⊢
  have hk_lt : k₁ < k₂ + k₃ * ((δ - 1 : ℕ) : ℤ) := (zpow_lt_zpow_iff_right₀ hN1).mp hlt
  have hk_le : k₁ ≤ -1 + (k₂ + k₃ * ((δ - 1 : ℕ) : ℤ)) := by omega
  calc (v.asIdeal.absNorm : ℝ) ^ k₁
    _ ≤ (v.asIdeal.absNorm : ℝ) ^ (-1 + (k₂ + k₃ * ((δ - 1 : ℕ) : ℤ))) :=
        zpow_le_zpow_right₀ hN1.le hk_le
    _ = (v.asIdeal.absNorm : ℝ)⁻¹ * (v.asIdeal.absNorm : ℝ) ^ (k₂ + k₃ * ((δ - 1 : ℕ) : ℤ)) := by
        rw [zpow_add₀ (by linarith), zpow_neg_one]

/-- **Bad-prime product bound**: for any pool `Pset` of height-one primes and smooth point `x` with
`a = ∂_0 f(x) ≠ 0`, the primes in `Pset` where `|a|_v < |f|_v |x|_v^{δ-1}` have norm product at most
`(N * δ)^[K:ℚ] * H(f) * H(x)^{δ-1}`. -/
private lemma bad_primes_prod_le {n δ : ℕ}
    {f : MvPolynomial (Fin (n + 2)) K} (hfh : f.IsHomogeneous δ) (hf0 : f ≠ 0)
    {x : Fin (n + 2) → K} (hx : x ≠ 0)
    (ha : MvPolynomial.eval x (MvPolynomial.pderiv 0 f) ≠ 0)
    (Pset : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) :
    let ℬ := Pset.filter fun v ↦
      FinitePlace.mk v (MvPolynomial.eval x (MvPolynomial.pderiv 0 f)) <
        (⨆ m : f.support, FinitePlace.mk v (f.coeff m.1)) *
          (⨆ r : Fin (n + 2), FinitePlace.mk v (x r)) ^ (δ - 1)
    (∀ v ∈ Pset, v ∉ ℬ →
      FinitePlace.mk v (MvPolynomial.eval x (MvPolynomial.pderiv 0 f)) =
        (⨆ m : f.support, FinitePlace.mk v (f.coeff m.1)) *
          (⨆ r : Fin (n + 2), FinitePlace.mk v (x r)) ^ (δ - 1)) ∧
    ∏ v ∈ ℬ, (v.asIdeal.absNorm : ℝ) ≤
      (((monomialsOfDeg (n + 2) δ).card * δ : ℕ) : ℝ) ^ Module.finrank ℚ K *
        f.mulHeight * (Height.mulHeight x) ^ (δ - 1) := by
  classical
  dsimp only
  let a : K := MvPolynomial.eval x (MvPolynomial.pderiv 0 f)
  let ℬ := Pset.filter fun v ↦
    FinitePlace.mk v a <
      (⨆ m : f.support, FinitePlace.mk v (f.coeff m.1)) *
        (⨆ r : Fin (n + 2), FinitePlace.mk v (x r)) ^ (δ - 1)
  refine ⟨fun v hvP hvnotB ↦ ?_, ?_⟩
  · have hvnot : ¬ FinitePlace.mk v a <
        (⨆ m : f.support, FinitePlace.mk v (f.coeff m.1)) *
          (⨆ r : Fin (n + 2), FinitePlace.mk v (x r)) ^ (δ - 1) := fun hlt ↦
      hvnotB (Finset.mem_filter.mpr ⟨hvP, hlt⟩)
    exact le_antisymm (finitePlace_eval_pderiv_le (FinitePlace.mk v) hfh x) (not_lt.mp hvnot)
  · have hprod1 := NumberField.prod_abs_eq_one ha
    let d : ℕ := Module.finrank ℚ K
    let C₀ : ℝ := (((monomialsOfDeg (n + 2) δ).card * δ : ℕ) : ℝ)
    have hf_vec_ne : (fun m : f.support ↦ f.coeff m.1) ≠ 0 := by
      obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hf0
      intro h0
      have := congrFun h0 ⟨m, hm⟩
      exact (MvPolynomial.mem_support_iff.mp hm) this
    have hinf : (∏ w : InfinitePlace K, w a ^ w.mult) ≤
        C₀ ^ d * (∏ w : InfinitePlace K, (⨆ m : f.support, w (f.coeff m.1)) ^ w.mult) *
          (∏ w : InfinitePlace K, (⨆ r : Fin (n + 2), w (x r)) ^ w.mult) ^ (δ - 1) := by
      calc ∏ w : InfinitePlace K, w a ^ w.mult
        _ ≤ ∏ w : InfinitePlace K, (C₀ * (⨆ m : f.support, w (f.coeff m.1)) *
              (⨆ r : Fin (n + 2), w (x r)) ^ (δ - 1)) ^ w.mult :=
            Finset.prod_le_prod₀ (fun w _ ↦ pow_nonneg (AbsoluteValue.nonneg w.1 _) _) fun w _ ↦
              pow_le_pow_left₀ (AbsoluteValue.nonneg w.1 _) (infinitePlace_eval_pderiv_le w hfh x) _
        _ = (∏ w : InfinitePlace K, C₀ ^ w.mult) *
              (∏ w : InfinitePlace K, (⨆ m : f.support, w (f.coeff m.1)) ^ w.mult) *
              (∏ w : InfinitePlace K, ((⨆ r : Fin (n + 2), w (x r)) ^ (δ - 1)) ^ w.mult) := by
            simp_rw [mul_pow, Finset.prod_mul_distrib]
        _ = C₀ ^ d * (∏ w : InfinitePlace K, (⨆ m : f.support, w (f.coeff m.1)) ^ w.mult) *
              (∏ w : InfinitePlace K, (⨆ r : Fin (n + 2), w (x r)) ^ w.mult) ^ (δ - 1) := by
            rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, ← Finset.prod_pow]
            congr 1
            refine Finset.prod_congr rfl fun w _ ↦ by rw [pow_right_comm]
    let indB : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℝ := fun v ↦
      if v ∈ ℬ then (v.asIdeal.absNorm : ℝ)⁻¹ else 1
    let gf : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℝ := fun v ↦
      ⨆ m : f.support, FinitePlace.mk v (f.coeff m.1)
    let gx : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℝ := fun v ↦
      (⨆ r : Fin (n + 2), FinitePlace.mk v (x r)) ^ (δ - 1)
    have hsupp_ind : indB.HasFiniteMulSupport := by
      refine ℬ.finite_toSet.subset fun v hv ↦ ?_
      by_contra hnot
      have hnot' : v ∉ ℬ := Finset.mem_coe.not.mp hnot
      exact hv (by simp [indB, hnot'])
    have hsupp_f : gf.HasFiniteMulSupport :=
      hasFiniteMulSupport_comp_mk (FinitePlace.hasFiniteMulSupport_iSup hf_vec_ne)
    have hsupp_x : gx.HasFiniteMulSupport :=
      (hasFiniteMulSupport_comp_mk (FinitePlace.hasFiniteMulSupport_iSup hx)).pow _
    have hsupp_fx : (fun v ↦ gf v * gx v).HasFiniteMulSupport := hsupp_f.mul hsupp_x
    have hsupp_a : (fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) ↦
        FinitePlace.mk v a).HasFiniteMulSupport :=
      hasFiniteMulSupport_comp_mk (FinitePlace.hasFiniteMulSupport ha)
    have hfin : (∏ᶠ v : FinitePlace K, v a) ≤
        (∏ v ∈ ℬ, (v.asIdeal.absNorm : ℝ))⁻¹ *
          (∏ᶠ v : FinitePlace K, ⨆ m : f.support, v (f.coeff m.1)) *
          (∏ᶠ v : FinitePlace K, ⨆ r : Fin (n + 2), v (x r)) ^ (δ - 1) := by
      rw [← FinitePlace.finprod_comp_mk (fun v : FinitePlace K ↦ v a)]
      have hstep : (∏ᶠ v, FinitePlace.mk v a) ≤ ∏ᶠ v, indB v * (gf v * gx v) := by
        refine finprod_le_finprod₀ hsupp_a
          (fun v ↦ AbsoluteValue.nonneg (FinitePlace.mk v).1 a)
          (hsupp_ind.mul hsupp_fx) fun v ↦ ?_
        by_cases hv : v ∈ ℬ
        · simp only [indB, gf, gx, hv, ↓reduceIte]
          exact finitePlace_lt_implies_le_inv_absNorm v hf0 hx ha (Finset.mem_filter.mp hv).2
        · simp only [indB, gf, gx, hv, ↓reduceIte, one_mul]
          exact finitePlace_eval_pderiv_le (FinitePlace.mk v) hfh x
      refine le_trans hstep ?_
      rw [finprod_mul_distrib hsupp_ind hsupp_fx, finprod_mul_distrib hsupp_f hsupp_x]
      have hind_eq : (∏ᶠ v, indB v) = (∏ v ∈ ℬ, (v.asIdeal.absNorm : ℝ))⁻¹ := by
        rw [finprod_eq_prod_of_mulSupport_subset indB (s := ℬ) (fun v hv ↦ by
          by_contra hnot
          have hnot' : v ∉ ℬ := Finset.mem_coe.not.mp hnot
          exact hv (by simp [indB, hnot']))]
        calc ∏ v ∈ ℬ, indB v
          _ = ∏ v ∈ ℬ, (v.asIdeal.absNorm : ℝ)⁻¹ :=
              Finset.prod_congr rfl fun v hv ↦ by simp [indB, hv]
          _ = (∏ v ∈ ℬ, (v.asIdeal.absNorm : ℝ))⁻¹ := by rw [Finset.prod_inv_distrib]
      rw [hind_eq]
      dsimp only [gf, gx]
      rw [FinitePlace.finprod_comp_mk (fun v : FinitePlace K ↦ ⨆ m : f.support, v (f.coeff m.1)),
        ← finprod_pow (hasFiniteMulSupport_comp_mk (FinitePlace.hasFiniteMulSupport_iSup hx)),
        FinitePlace.finprod_comp_mk (fun v : FinitePlace K ↦ ⨆ r : Fin (n + 2), v (x r)), mul_assoc]
    have hmul : (1 : ℝ) ≤ (∏ v ∈ ℬ, (v.asIdeal.absNorm : ℝ))⁻¹ *
        (C₀ ^ d * f.mulHeight * (Height.mulHeight x) ^ (δ - 1)) := by
      calc (1 : ℝ)
        _ = (∏ w : InfinitePlace K, w a ^ w.mult) * ∏ᶠ v : FinitePlace K, v a := hprod1.symm
        _ ≤ (C₀ ^ d * (∏ w : InfinitePlace K, (⨆ m : f.support, w (f.coeff m.1)) ^ w.mult) *
              (∏ w : InfinitePlace K, (⨆ r, w (x r)) ^ w.mult) ^ (δ - 1)) *
            ((∏ v ∈ ℬ, (v.asIdeal.absNorm : ℝ))⁻¹ *
              (∏ᶠ v : FinitePlace K, ⨆ m : f.support, v (f.coeff m.1)) *
              (∏ᶠ v : FinitePlace K, ⨆ r, v (x r)) ^ (δ - 1)) :=
            mul_le_mul hinf hfin
              (finprod_nonneg fun v ↦ AbsoluteValue.nonneg v.1 a)
              (mul_nonneg (mul_nonneg (by positivity)
                (Finset.prod_nonneg fun w _ ↦
                  pow_nonneg (Real.iSup_nonneg fun _ ↦ AbsoluteValue.nonneg w.1 _) _))
                (pow_nonneg (Finset.prod_nonneg fun w _ ↦
                  pow_nonneg (Real.iSup_nonneg fun _ ↦ AbsoluteValue.nonneg w.1 _) _) _))
        _ = (∏ v ∈ ℬ, (v.asIdeal.absNorm : ℝ))⁻¹ *
              (C₀ ^ d *
                ((∏ w : InfinitePlace K, (⨆ m : f.support, w (f.coeff m.1)) ^ w.mult) *
                  ∏ᶠ v : FinitePlace K, ⨆ m : f.support, v (f.coeff m.1)) *
                ((∏ w : InfinitePlace K, (⨆ r, w (x r)) ^ w.mult) *
                  ∏ᶠ v : FinitePlace K, ⨆ r, v (x r)) ^ (δ - 1)) := by
            rw [mul_pow]; ring
        _ = (∏ v ∈ ℬ, (v.asIdeal.absNorm : ℝ))⁻¹ *
              (C₀ ^ d * f.mulHeight * (Height.mulHeight x) ^ (δ - 1)) := by
            rw [← NumberField.mulHeight_eq hf_vec_ne, ← NumberField.mulHeight_eq hx,
              ← MvPolynomial.mulHeight_eq_support]
    have hB_pos : 0 < ∏ v ∈ ℬ, (v.asIdeal.absNorm : ℝ) :=
      Finset.prod_pos fun v _ ↦ by
        exact_mod_cast (Nat.zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm v))
    have hfin_ineq := mul_le_mul_of_nonneg_left hmul hB_pos.le
    rw [mul_one, ← mul_assoc, mul_inv_cancel₀ hB_pos.ne', one_mul] at hfin_ineq
    exact hfin_ineq

end BadPrimes

/-! ### Part 4: Prime Pool, Chebyshev Bounds, and Salberger Covering Theorem -/

section PrimePoolAndCovering

variable {K : Type*} [Field K] [NumberField K]

private lemma exists_heightOneSpectrum_above_prime {p : ℕ} (hp : p.Prime) :
    ∃ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
      p ∣ v.asIdeal.absNorm ∧
      p ≤ v.asIdeal.absNorm ∧
      v.asIdeal.absNorm ≤ p ^ Module.finrank ℚ K ∧
      v.asIdeal.absNorm ∣ p ^ Module.finrank ℚ K := by
  have hnorm_span : (Ideal.span {(p : 𝓞 K)}).absNorm = p ^ Module.finrank ℚ K := by
    rw [Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank]
  have hne_top : Ideal.span {(p : 𝓞 K)} ≠ ⊤ := by
    intro htop
    rw [htop, Ideal.absNorm_top] at hnorm_span
    have hgt1 : 1 < p ^ Module.finrank ℚ K := one_lt_pow₀ hp.one_lt Module.finrank_pos.ne'
    omega
  obtain ⟨M, hMmax, hleM⟩ := Ideal.exists_le_maximal (Ideal.span {(p : 𝓞 K)}) hne_top
  have hM_ne_bot : M ≠ ⊥ := by
    intro hbot
    have hp_mem : (p : 𝓞 K) ∈ M := hleM (Ideal.subset_span (Set.mem_singleton _))
    rw [hbot, Ideal.mem_bot] at hp_mem
    exact (Nat.cast_ne_zero.mpr hp.ne_zero) hp_mem
  let v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) := ⟨M, hMmax.isPrime, hM_ne_bot⟩
  have hdvd : v.asIdeal.absNorm ∣ p ^ Module.finrank ℚ K := by
    rw [← hnorm_span]
    exact Ideal.absNorm_dvd_absNorm_of_le hleM
  obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  have h1lt : 1 < v.asIdeal.absNorm := HeightOneSpectrum.one_lt_absNorm v
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have : k = 0 := by omega
    rw [this, pow_zero] at hk_eq
    omega
  refine ⟨v, ?_, ?_, ?_, hdvd⟩
  · rw [hk_eq]; exact dvd_pow_self p (by omega)
  · rw [hk_eq]; exact le_trans (by simp) (Nat.pow_le_pow_right hp.pos hk_pos)
  · rw [hk_eq]; exact Nat.pow_le_pow_right hp.pos hk_le

private lemma exists_primePool (L : ℕ) :
    ∃ Pset : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)),
      Pset.card = L.primeCounting ∧
      (∀ v ∈ Pset, (v.asIdeal.absNorm : ℝ) ≤ (L : ℝ) ^ Module.finrank ℚ K) ∧
      Real.exp (Chebyshev.theta (L : ℝ)) ≤ ∏ v ∈ Pset, (v.asIdeal.absNorm : ℝ) := by
  classical
  let P_nat := Nat.primesLE L
  have hP_prime : ∀ p ∈ P_nat, p.Prime := fun p hp ↦ (Nat.mem_primesBelow.mp hp).2
  have hP_le : ∀ p ∈ P_nat, p ≤ L := fun p hp ↦ Nat.lt_succ_iff.mp (Nat.mem_primesBelow.mp hp).1
  let vOf : ℕ → IsDedekindDomain.HeightOneSpectrum (𝓞 K) := fun p ↦
    if hp : p.Prime then (exists_heightOneSpectrum_above_prime (K := K) hp).choose
    else (exists_heightOneSpectrum_above_prime (K := K) Nat.prime_two).choose
  have hvOf_spec : ∀ p (hp : p.Prime),
      p ∣ (vOf p).asIdeal.absNorm ∧
      p ≤ (vOf p).asIdeal.absNorm ∧
      (vOf p).asIdeal.absNorm ≤ p ^ Module.finrank ℚ K ∧
      (vOf p).asIdeal.absNorm ∣ p ^ Module.finrank ℚ K := fun p hp ↦ by
    simp only [vOf, hp, ↓reduceDIte]
    exact (exists_heightOneSpectrum_above_prime (K := K) hp).choose_spec
  have hvOf_inj : Set.InjOn vOf (P_nat : Set ℕ) := by
    intro p hp q hq hEq
    have hpp := hP_prime p hp
    have hqp := hP_prime q hq
    have h1 : q ∣ (vOf p).asIdeal.absNorm := hEq ▸ (hvOf_spec q hqp).1
    have h2 : (vOf p).asIdeal.absNorm ∣ p ^ Module.finrank ℚ K := (hvOf_spec p hpp).2.2.2
    exact ((Nat.prime_dvd_prime_iff_eq hqp hpp).mp (hqp.dvd_of_dvd_pow (dvd_trans h1 h2))).symm
  refine ⟨P_nat.image vOf, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hvOf_inj]
    exact Nat.primesLE_card_eq_primeCounting L
  · intro v hv
    rcases Finset.mem_image.mp hv with ⟨p, hp, rfl⟩
    have hspec := hvOf_spec p (hP_prime p hp)
    have hle : (vOf p).asIdeal.absNorm ≤ L ^ Module.finrank ℚ K :=
      le_trans hspec.2.2.1 (Nat.pow_le_pow_left (hP_le p hp) _)
    exact_mod_cast hle
  · rw [Chebyshev.theta_eq_sum_primesLE_log L, Real.exp_sum,
      Finset.prod_image (fun a ha b hb h ↦ hvOf_inj ha hb h)]
    refine Finset.prod_le_prod₀ (fun p _ ↦ (Real.exp_pos _).le) fun p hp ↦ ?_
    have hpp := hP_prime p hp
    rw [Real.exp_log (Nat.cast_pos.mpr hpp.pos)]
    exact_mod_cast (hvOf_spec p hpp).2.1

private lemma exists_subset_prod_between {U : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))}
    {Q M_max : ℝ} (hQ : 1 ≤ Q) (hM : 1 ≤ M_max)
    (hU_le : ∀ v ∈ U, (v.asIdeal.absNorm : ℝ) ≤ M_max)
    (hU_gt : Q < ∏ v ∈ U, (v.asIdeal.absNorm : ℝ)) :
    ∃ T ⊆ U, Q < ∏ v ∈ T, (v.asIdeal.absNorm : ℝ) ∧
      ∏ v ∈ T, (v.asIdeal.absNorm : ℝ) ≤ Q * M_max := by
  classical
  induction hcard : U.card using Nat.strong_induction_on generalizing U with
  | _ m ih =>
    by_cases hle : ∏ v ∈ U, (v.asIdeal.absNorm : ℝ) ≤ Q * M_max
    · exact ⟨U, Finset.Subset.refl U, hU_gt, hle⟩
    · push Not at hle
      have hU_ne : U.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.prod_empty] at hU_gt
        linarith
      obtain ⟨v₀, hv₀⟩ := hU_ne
      let U' := U.erase v₀
      have hprod_eq : ∏ v ∈ U, (v.asIdeal.absNorm : ℝ) =
          (v₀.asIdeal.absNorm : ℝ) * ∏ v ∈ U', (v.asIdeal.absNorm : ℝ) :=
        (Finset.mul_prod_erase U _ hv₀).symm
      have hv0_le : (v₀.asIdeal.absNorm : ℝ) ≤ M_max := hU_le v₀ hv₀
      have hU'_pos : 0 < ∏ v ∈ U', (v.asIdeal.absNorm : ℝ) :=
        Finset.prod_pos fun v _ ↦ by
          exact_mod_cast (Nat.zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm v))
      have hU'_gt : Q < ∏ v ∈ U', (v.asIdeal.absNorm : ℝ) := by
        have h1 : Q * M_max < M_max * ∏ v ∈ U', (v.asIdeal.absNorm : ℝ) :=
          lt_of_lt_of_le (hprod_eq ▸ hle) (mul_le_mul_of_nonneg_right hv0_le hU'_pos.le)
        rw [mul_comm Q M_max] at h1
        exact lt_of_mul_lt_mul_left h1 (by linarith)
      have hcard' : U'.card < m := by
        rw [← hcard]; exact Finset.card_erase_lt_of_mem hv₀
      obtain ⟨T, hTU', hTgt, hTle⟩ := ih U'.card hcard' (U := U')
        (fun v hv ↦ hU_le v (Finset.mem_of_mem_erase hv)) hU'_gt rfl
      exact ⟨T, Finset.Subset.trans hTU' (Finset.erase_subset v₀ U), hTgt, hTle⟩

private lemma finite_projZeroSet_reduceFormMod {m : ℕ}
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    {f : MvPolynomial (Fin m) K} (hf : f ≠ 0) :
    Finite ((reduceFormMod v f hf).projectiveZeroSet v.asIdeal.ResidueField) := by
  have hL : Finite v.asIdeal.ResidueField := finite_residueField v
  have hFun : Finite (Fin m → v.asIdeal.ResidueField) := @Pi.finite _ _ _ (fun _ ↦ hL)
  have hP : Finite (ℙ v.asIdeal.ResidueField (Fin m → v.asIdeal.ResidueField)) :=
    @Finite.of_surjective _ _ (@Subtype.finite _ hFun _)
      (fun x : {y : Fin m → v.asIdeal.ResidueField // y ≠ 0} ↦
        Projectivization.mk v.asIdeal.ResidueField x.1 x.2)
      (fun p ↦ ⟨⟨p.rep, p.rep_ne_zero⟩, Projectivization.mk_rep p⟩)
  exact @Subtype.finite _ hP _

private lemma natCard_projZeroSet_reduceFormMod_le {n δ : ℕ}
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    {f : MvPolynomial (Fin (n + 2)) K} (hf : f ≠ 0) (hfh : f.IsHomogeneous δ) :
    Nat.card ((reduceFormMod v f hf).projectiveZeroSet v.asIdeal.ResidueField) ≤
      δ * (n + 1) * v.asIdeal.absNorm ^ n := by
  have hsz := @MvPolynomial.IsHomogeneous.natCard_projectiveZeroSet_le
    v.asIdeal.ResidueField _ (finite_residueField v) (n + 1) δ (reduceFormMod v f hf)
    (reduceFormMod_isHomogeneous v hf hfh) (reduceFormMod_ne_zero v hf)
  rw [natCard_residueField v] at hsz
  have hsum : ∑ j ∈ Finset.range (n + 1), v.asIdeal.absNorm ^ j ≤
      (n + 1) * v.asIdeal.absNorm ^ n := by
    calc ∑ j ∈ Finset.range (n + 1), v.asIdeal.absNorm ^ j
      _ ≤ ∑ _j ∈ Finset.range (n + 1), v.asIdeal.absNorm ^ n :=
          Finset.sum_le_sum fun j hj ↦
            Nat.pow_le_pow_right (Nat.zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm v))
              (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      _ = (n + 1) * v.asIdeal.absNorm ^ n := by simp
  calc Nat.card ((reduceFormMod v f hf).projectiveZeroSet v.asIdeal.ResidueField)
    _ ≤ δ * ∑ j ∈ Finset.range (n + 1), v.asIdeal.absNorm ^ j := hsz
    _ ≤ δ * ((n + 1) * v.asIdeal.absNorm ^ n) := Nat.mul_le_mul_left δ hsum
    _ = δ * (n + 1) * v.asIdeal.absNorm ^ n := by ring

private lemma eventually_theta_ge_half_log2 :
    ∃ L₁ : ℕ, 2 ≤ L₁ ∧ ∀ L : ℕ, L₁ ≤ L →
      (Real.log 2 / 2) * (L : ℝ) ≤ Chebyshev.theta (L : ℝ) := by
  have hlog_o : Tendsto (fun x : ℝ ↦ Real.log x / x ^ (1 / 4 : ℝ)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).tendsto_div_nhds_zero
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hev := (hlog_o.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
    (Iio_mem_nhds (show (0 : ℝ) < Real.log 2 / 16 by positivity))
  have hev1 := ((hlog_o.comp (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
    (Iio_mem_nhds (show (0 : ℝ) < Real.log 2 / 16 by positivity))
  have hrpow_o : Tendsto (fun L : ℕ ↦ ((L : ℝ) ^ (1 / 4 : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hev2 := hrpow_o.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  rcases eventually_atTop.mp (hev.and (hev1.and hev2)) with ⟨N₀, hN₀⟩
  refine ⟨max N₀ 4, by omega, fun L hL ↦ ?_⟩
  have hL4 : (4 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (le_trans (le_max_right N₀ 4) hL)
  have hLpos : (0 : ℝ) < (L : ℝ) := by linarith
  have hLge := hN₀ L (le_trans (le_max_left N₀ 4) hL)
  have h1 : Real.log (L : ℝ) ≤ (Real.log 2 / 16) * (L : ℝ) ^ (1 / 4 : ℝ) := by
    have hlt : Real.log (L : ℝ) / (L : ℝ) ^ (1 / 4 : ℝ) < Real.log 2 / 16 := hLge.1
    exact (div_lt_iff₀ (Real.rpow_pos_of_pos hLpos _)).mp hlt |>.le
  have h2 : Real.log ((L : ℝ) + 1) ≤ (Real.log 2 / 16) * ((L : ℝ) + 1) ^ (1 / 4 : ℝ) := by
    have hlt : Real.log ((L : ℝ) + 1) / ((L : ℝ) + 1) ^ (1 / 4 : ℝ) < Real.log 2 / 16 := hLge.2.1
    exact (div_lt_iff₀ (Real.rpow_pos_of_pos (by linarith) _)).mp hlt |>.le
  have hL1_le : ((L : ℝ) + 1) ^ (1 / 4 : ℝ) ≤ 2 * (L : ℝ) := by
    calc ((L : ℝ) + 1) ^ (1 / 4 : ℝ)
      _ ≤ ((L : ℝ) + 1) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = (L : ℝ) + 1 := Real.rpow_one _
      _ ≤ 2 * (L : ℝ) := by linarith
  have hsqrt_rpow : Real.sqrt (L : ℝ) * (L : ℝ) ^ (1 / 4 : ℝ) ≤ (L : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hLpos]
    calc (L : ℝ) ^ ((1 / 2 : ℝ) + 1 / 4)
      _ ≤ (L : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = (L : ℝ) := Real.rpow_one _
  have hterm1 : Real.log ((L : ℝ) + 1) ≤ (Real.log 2 / 8) * (L : ℝ) := by
    calc Real.log ((L : ℝ) + 1)
      _ ≤ (Real.log 2 / 16) * ((L : ℝ) + 1) ^ (1 / 4 : ℝ) := h2
      _ ≤ (Real.log 2 / 16) * (2 * (L : ℝ)) :=
          mul_le_mul_of_nonneg_left hL1_le (by positivity)
      _ = (Real.log 2 / 8) * (L : ℝ) := by ring
  have hterm2 : 2 * Real.sqrt (L : ℝ) * Real.log (L : ℝ) ≤ (Real.log 2 / 8) * (L : ℝ) := by
    calc 2 * Real.sqrt (L : ℝ) * Real.log (L : ℝ)
      _ ≤ 2 * Real.sqrt (L : ℝ) * ((Real.log 2 / 16) * (L : ℝ) ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (Real.log 2 / 8) * (Real.sqrt (L : ℝ) * (L : ℝ) ^ (1 / 4 : ℝ)) := by ring
      _ ≤ (Real.log 2 / 8) * (L : ℝ) := mul_le_mul_of_nonneg_left hsqrt_rpow (by positivity)
  have hge := Chebyshev.theta_ge L
  have hcomm : (L : ℝ) * Real.log 2 = Real.log 2 * (L : ℝ) := mul_comm _ _
  have h8 : Real.log 2 / 8 * (L : ℝ) = (1 / 8) * (Real.log 2 * (L : ℝ)) := by ring
  have h2' : Real.log 2 / 2 * (L : ℝ) = (1 / 2) * (Real.log 2 * (L : ℝ)) := by ring
  have hpos : 0 < Real.log 2 * (L : ℝ) := mul_pos hlog2_pos hLpos
  linarith

private lemma eventually_overhead_le_linear (M_const E_const c_lin : ℝ)
    (hM : 1 ≤ M_const) (hc : 0 < c_lin) :
    ∃ L₂ : ℕ, 4 ≤ L₂ ∧ ∀ L : ℕ, L₂ ≤ L →
      (L.primeCounting : ℝ) * Real.log M_const + E_const * Real.log (L : ℝ) ≤
        c_lin * (L : ℝ) := by
  have hlog_inv : Tendsto (fun L : ℕ ↦ (Real.log (L : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hsqrt_inv : Tendsto (fun L : ℕ ↦ (Real.sqrt (L : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))) |>.congr (fun L ↦ by
          simp only [Function.comp_apply, Real.sqrt_eq_rpow])
  have hlog_div : Tendsto (fun L : ℕ ↦ Real.log (L : ℝ) / (L : ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.rpow_one] using
      ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have hcomb : Tendsto (fun L : ℕ ↦
      (2 * Real.log 4 * (Real.log (L : ℝ))⁻¹ + (Real.sqrt (L : ℝ))⁻¹) * Real.log M_const +
        E_const * (Real.log (L : ℝ) / (L : ℝ))) atTop (𝓝 0) := by
    have h1 := ((hlog_inv.const_mul (2 * Real.log 4)).add hsqrt_inv).mul_const (Real.log M_const)
    have h2 := hlog_div.const_mul E_const
    simpa using h1.add h2
  rcases eventually_atTop.mp (hcomb.eventually (Iio_mem_nhds hc)) with ⟨N₀, hN₀⟩
  refine ⟨max N₀ 4, by omega, fun L hL ↦ ?_⟩
  have hL4 : (4 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (le_trans (le_max_right N₀ 4) hL)
  have hLpos : (0 : ℝ) < (L : ℝ) := by linarith
  have hlogL_pos : 0 < Real.log (L : ℝ) := Real.log_pos (by linarith)
  have hpi := Chebyshev.pi_le_log4_mul_div (x := (L : ℝ)) (by linarith)
  rw [Nat.floor_natCast] at hpi
  have hlog_sqrt : Real.log (Real.sqrt (L : ℝ)) = Real.log (L : ℝ) / 2 := Real.log_sqrt hLpos.le
  rw [hlog_sqrt] at hpi
  have hpi' : (L.primeCounting : ℝ) ≤
      (2 * Real.log 4 * (Real.log (L : ℝ))⁻¹ + (Real.sqrt (L : ℝ))⁻¹) * (L : ℝ) := by
    have hsq : Real.sqrt (L : ℝ) = (Real.sqrt (L : ℝ))⁻¹ * (L : ℝ) := by
      have hspos : 0 < Real.sqrt (L : ℝ) := Real.sqrt_pos.mpr hLpos
      rw [inv_mul_eq_div, eq_div_iff hspos.ne', Real.mul_self_sqrt hLpos.le]
    have hdiv : Real.log 4 * (L : ℝ) / (Real.log (L : ℝ) / 2) =
        2 * Real.log 4 * (Real.log (L : ℝ))⁻¹ * (L : ℝ) := by
      field_simp [hlogL_pos.ne']
    linarith [hpi, hsq, hdiv]
  have hsmall := hN₀ L (le_trans (le_max_left N₀ 4) hL)
  have hMlog : 0 ≤ Real.log M_const := Real.log_nonneg hM
  calc (L.primeCounting : ℝ) * Real.log M_const + E_const * Real.log (L : ℝ)
    _ ≤ ((2 * Real.log 4 * (Real.log (L : ℝ))⁻¹ + (Real.sqrt (L : ℝ))⁻¹) * (L : ℝ)) *
          Real.log M_const + E_const * (Real.log (L : ℝ) / (L : ℝ)) * (L : ℝ) := by
        rw [mul_assoc E_const, div_mul_cancel₀ _ hLpos.ne']
        exact add_le_add (mul_le_mul_of_nonneg_right hpi' hMlog) le_rfl
    _ = ((2 * Real.log 4 * (Real.log (L : ℝ))⁻¹ + (Real.sqrt (L : ℝ))⁻¹) * Real.log M_const +
          E_const * (Real.log (L : ℝ) / (L : ℝ))) * (L : ℝ) := by ring
    _ ≤ c_lin * (L : ℝ) := mul_le_mul_of_nonneg_right hsmall.le hLpos.le

private lemma salberger_prime_pool_covering {n δ D k L : ℕ}
    (hδ : 1 ≤ δ) (hδD : δ ≤ D)
    (hks : (k + n).choose n ≤ (monomialBasis n δ D).card)
    (hK₀_pos : 0 < n * (k + n).choose (n + 1))
    {f : MvPolynomial (Fin (n + 2)) K} (hfh : f.IsHomogeneous δ)
    (hf_monic : (MvPolynomial.finSuccEquiv K (n + 1) f).Monic)
    (hf_deg : (MvPolynomial.finSuccEquiv K (n + 1) f).natDegree = δ)
    {B' Q B_bad : ℝ} (hB'_ge1 : 1 ≤ B') (hQ_ge1 : 1 ≤ Q) (hL_pos : (1 : ℝ) ≤ (L : ℝ))
    (hQ_pow : Q ^ (n * (k + n).choose (n + 1)) =
      ((monomialBasis n δ D).card.factorial : ℝ) ^ Module.finrank ℚ K *
        B' ^ (Module.finrank ℚ K * D * (monomialBasis n δ D).card))
    (Pset : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
    (hPset_le : ∀ v ∈ Pset, (v.asIdeal.absNorm : ℝ) ≤ (L : ℝ) ^ Module.finrank ℚ K)
    (hpool_big : Q * B_bad < ∏ v ∈ Pset, (v.asIdeal.absNorm : ℝ))
    (hbad_le : ∀ (x : Fin (n + 2) → K) (hx : x ≠ 0),
      (Projectivization.mk K x hx).absMulHeight ≤ B' →
      (((monomialsOfDeg (n + 2) δ).card * δ : ℕ) : ℝ) ^ Module.finrank ℚ K *
        f.mulHeight * (Height.mulHeight x) ^ (δ - 1) ≤ B_bad) :
    ∃ Gset : Finset (MvPolynomial (Fin (n + 2)) K),
      (∀ G ∈ Gset, G.IsHomogeneous D ∧ G ∉ Ideal.span {f}) ∧
      (Gset.card : ℝ) ≤
        ((2 * δ * (n + 1) : ℕ) : ℝ) ^ Pset.card * (L : ℝ) ^ (Module.finrank ℚ K * n) * Q ^ n ∧
      ∀ (x : Fin (n + 2) → K) (hx : x ≠ 0),
        MvPolynomial.eval x f = 0 →
        (Projectivization.mk K x hx).absMulHeight ≤ B' →
        MvPolynomial.eval x (MvPolynomial.pderiv 0 f) ≠ 0 →
        ∃ G ∈ Gset, MvPolynomial.eval x G = 0 := by
  classical
  let d : ℕ := Module.finrank ℚ K
  let s : ℕ := (monomialBasis n δ D).card
  let K₀ : ℕ := n * (k + n).choose (n + 1)
  have hf0 : f ≠ 0 := fun h0 ↦ hf_monic.ne_zero (by rw [h0, map_zero])
  let Tset : Finset (Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) :=
    Pset.powerset.filter fun T ↦
      Q < ∏ v ∈ T, (v.asIdeal.absNorm : ℝ) ∧
      ∏ v ∈ T, (v.asIdeal.absNorm : ℝ) ≤ Q * (L : ℝ) ^ d
  let ZType (T : Tset) : Type _ :=
    ∀ v : T.1, (reduceFormMod v.1 f hf0).projectiveZeroSet v.1.asIdeal.ResidueField
  let bucketSet (p : Σ T : Tset, ZType T) : Set (Fin (n + 2) → K) :=
    {x | ∃ hx : x ≠ 0, MvPolynomial.eval x f = 0 ∧
      (Projectivization.mk K x hx).absMulHeight ≤ B' ∧
      (∀ v (hv : v ∈ p.1.1), projReduceMod v x hx = (p.2 ⟨v, hv⟩).1) ∧
      (∀ v ∈ p.1.1, FinitePlace.mk v (MvPolynomial.eval x (MvPolynomial.pderiv 0 f)) =
        (⨆ m : f.support, FinitePlace.mk v (f.coeff m.1)) *
          (⨆ r : Fin (n + 2), FinitePlace.mk v (x r)) ^ (δ - 1))}
  have hbucket_ex : ∀ p : Σ T : Tset, ZType T,
      ∃ G : MvPolynomial (Fin (n + 2)) K,
        G.IsHomogeneous D ∧ G ∉ Ideal.span {f} ∧
        ∀ x ∈ bucketSet p, MvPolynomial.eval x G = 0 := fun p ↦ by
    have hT_pow : (s.factorial : ℝ) ^ d * B' ^ (d * D * s) <
        (∏ v ∈ p.1.1, (v.asIdeal.absNorm : ℝ)) ^ K₀ := by
      rw [← hQ_pow]
      exact pow_lt_pow_left₀ (Finset.mem_filter.mp p.1.2).2.1 (by positivity) hK₀_pos.ne'
    exact exists_aux_form_of_bucket (K := K) hδD hks hB'_ge1 hT_pow hfh hf_monic hf_deg
      (bucketSet p) (fun _ hx ↦ hx.1) (fun _ hx ↦ hx.2.1) (fun _ hx ↦ hx.2.2.1)
      (fun v hv _ hx _ hy ↦ by rw [hx.2.2.2.1 v hv, hy.2.2.2.1 v hv])
      (fun v hv _ hx ↦ hx.2.2.2.2 v hv)
  let bucketForm (p : Σ T : Tset, ZType T) : MvPolynomial (Fin (n + 2)) K :=
    (hbucket_ex p).choose
  have hbucket_spec : ∀ p : Σ T : Tset, ZType T,
      (bucketForm p).IsHomogeneous D ∧ (bucketForm p) ∉ Ideal.span {f} ∧
      ∀ x ∈ bucketSet p, MvPolynomial.eval x (bucketForm p) = 0 := fun p ↦
    (hbucket_ex p).choose_spec
  have hfinZ : ∀ T : Tset, Finite (ZType T) := fun T ↦
    @Pi.finite _ _ _ fun v ↦ finite_projZeroSet_reduceFormMod v.1 hf0
  have hfinSig : Finite (Σ T : Tset, ZType T) :=
    @Finite.instSigma _ _ _ hfinZ
  let allBuckets : Finset (Σ T : Tset, ZType T) := (@Set.finite_univ _ hfinSig).toFinset
  let Gset : Finset (MvPolynomial (Fin (n + 2)) K) := allBuckets.image bucketForm
  refine ⟨Gset, ?_, ?_, ?_⟩
  · intro G hG
    rcases Finset.mem_image.mp hG with ⟨p, _, rfl⟩
    exact ⟨(hbucket_spec p).1, (hbucket_spec p).2.1⟩
  · have hcard_le_sig : Gset.card ≤ Nat.card (Σ T : Tset, ZType T) := by
      calc Gset.card ≤ allBuckets.card := Finset.card_image_le
        _ = (allBuckets : Set (Σ T : Tset, ZType T)).ncard := (Set.ncard_coe_finset _).symm
        _ = (Set.univ : Set (Σ T : Tset, ZType T)).ncard := by
            congr 1; ext p; simp [allBuckets]
        _ = Nat.card (Σ T : Tset, ZType T) := Set.ncard_univ _
    have hcard_sig : (Nat.card (Σ T : Tset, ZType T) : ℝ) ≤
        ∑ T : Tset, ((δ * (n + 1) : ℕ) : ℝ) ^ T.1.card *
          (∏ v ∈ T.1, (v.asIdeal.absNorm : ℝ)) ^ n := by
      rw [@Nat.card_sigma _ _ _ hfinZ, Nat.cast_sum]
      refine Finset.sum_le_sum fun T _ ↦ ?_
      rw [Nat.card_pi, Nat.cast_prod]
      calc ∏ v : T.1, (Nat.card ((reduceFormMod v.1 f hf0).projectiveZeroSet
              v.1.asIdeal.ResidueField) : ℝ)
        _ ≤ ∏ v : T.1, (((δ * (n + 1) : ℕ) : ℝ) * (v.1.asIdeal.absNorm : ℝ) ^ n) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun v _ ↦ by
              exact_mod_cast natCard_projZeroSet_reduceFormMod_le v.1 hf0 hfh
        _ = ∏ v ∈ T.1, (((δ * (n + 1) : ℕ) : ℝ) * (v.asIdeal.absNorm : ℝ) ^ n) :=
            Finset.prod_coe_sort T.1
              (fun v ↦ ((δ * (n + 1) : ℕ) : ℝ) * (v.asIdeal.absNorm : ℝ) ^ n)
        _ = ((δ * (n + 1) : ℕ) : ℝ) ^ T.1.card *
              (∏ v ∈ T.1, (v.asIdeal.absNorm : ℝ)) ^ n := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow]
    have hTset_card : Tset.card ≤ 2 ^ Pset.card := by
      calc Tset.card ≤ Pset.powerset.card := Finset.card_filter_le _ _
        _ = 2 ^ Pset.card := Finset.card_powerset Pset
    have hsum_bound : (∑ T : Tset, ((δ * (n + 1) : ℕ) : ℝ) ^ T.1.card *
          (∏ v ∈ T.1, (v.asIdeal.absNorm : ℝ)) ^ n) ≤
        ((2 * δ * (n + 1) : ℕ) : ℝ) ^ Pset.card * (L : ℝ) ^ (d * n) * Q ^ n := by
      calc ∑ T : Tset, ((δ * (n + 1) : ℕ) : ℝ) ^ T.1.card *
            (∏ v ∈ T.1, (v.asIdeal.absNorm : ℝ)) ^ n
        _ ≤ ∑ _T : Tset, ((δ * (n + 1) : ℕ) : ℝ) ^ Pset.card * (Q * (L : ℝ) ^ d) ^ n := by
            refine Finset.sum_le_sum fun T _ ↦ ?_
            have hTsub : T.1 ⊆ Pset := Finset.mem_powerset.mp (Finset.mem_filter.mp T.2).1
            have hTprod : ∏ v ∈ T.1, (v.asIdeal.absNorm : ℝ) ≤ Q * (L : ℝ) ^ d :=
              (Finset.mem_filter.mp T.2).2.2
            have hdn1 : (1 : ℝ) ≤ ((δ * (n + 1) : ℕ) : ℝ) := by
              exact_mod_cast (Nat.mul_pos (by omega) (Nat.succ_pos n))
            refine mul_le_mul (pow_le_pow_right₀ hdn1 (Finset.card_le_card hTsub))
              (pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _) hTprod n)
              (pow_nonneg (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _) n) (by positivity)
        _ = (Tset.card : ℝ) * (((δ * (n + 1) : ℕ) : ℝ) ^ Pset.card * (Q * (L : ℝ) ^ d) ^ n) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
        _ ≤ (2 : ℝ) ^ Pset.card *
              (((δ * (n + 1) : ℕ) : ℝ) ^ Pset.card * (Q * (L : ℝ) ^ d) ^ n) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hTset_card) (by positivity)
        _ = ((2 * δ * (n + 1) : ℕ) : ℝ) ^ Pset.card * (L : ℝ) ^ (d * n) * Q ^ n := by
            have hM_eq : ((2 * δ * (n + 1) : ℕ) : ℝ) = (2 : ℝ) * ((δ * (n + 1) : ℕ) : ℝ) := by
              push_cast; ring
            rw [hM_eq, mul_pow, mul_pow, ← pow_mul]
            ring
    exact le_trans (Nat.cast_le.mpr hcard_le_sig) (le_trans hcard_sig hsum_bound)
  · intro x hx hxf hxht hxsm
    obtain ⟨hgood_eq, hbad_prod⟩ := bad_primes_prod_le hfh hf0 hx hxsm Pset
    let ℬ := Pset.filter fun v ↦
      FinitePlace.mk v (MvPolynomial.eval x (MvPolynomial.pderiv 0 f)) <
        (⨆ m : f.support, FinitePlace.mk v (f.coeff m.1)) *
          (⨆ r : Fin (n + 2), FinitePlace.mk v (x r)) ^ (δ - 1)
    have hbad_le_C : ∏ v ∈ ℬ, (v.asIdeal.absNorm : ℝ) ≤ B_bad :=
      le_trans hbad_prod (hbad_le x hx hxht)
    let U := Pset \ ℬ
    have hU_gt : Q < ∏ v ∈ U, (v.asIdeal.absNorm : ℝ) := by
      have hsplit : (∏ v ∈ U, (v.asIdeal.absNorm : ℝ)) * (∏ v ∈ ℬ, (v.asIdeal.absNorm : ℝ)) =
          ∏ v ∈ Pset, (v.asIdeal.absNorm : ℝ) := by
        rw [← Finset.prod_union disjoint_sdiff_self_left,
          Finset.sdiff_union_of_subset (Finset.filter_subset _ Pset)]
      have hBpos : 0 < ∏ v ∈ ℬ, (v.asIdeal.absNorm : ℝ) :=
        Finset.prod_pos fun v _ ↦ by
          exact_mod_cast (Nat.zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm v))
      have h1 : Q * ∏ v ∈ ℬ, (v.asIdeal.absNorm : ℝ) <
          (∏ v ∈ U, (v.asIdeal.absNorm : ℝ)) * ∏ v ∈ ℬ, (v.asIdeal.absNorm : ℝ) := by
        rw [hsplit]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hbad_le_C (by positivity)) hpool_big
      exact lt_of_mul_lt_mul_right h1 hBpos.le
    obtain ⟨T, hTU, hTgt, hTle⟩ := exists_subset_prod_between hQ_ge1 (one_le_pow₀ hL_pos)
      (fun v hv ↦ hPset_le v (Finset.mem_sdiff.mp hv).1) hU_gt
    have hT_mem : T ∈ Tset := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.Subset.trans hTU Finset.sdiff_subset), hTgt, hTle⟩
    let res : ZType ⟨T, hT_mem⟩ := fun v ↦
      ⟨projReduceMod v.1 x hx, projReduceMod_mem_projectiveZeroSet v.1 hf0 hfh hx hxf⟩
    let p : Σ T : Tset, ZType T := ⟨⟨T, hT_mem⟩, res⟩
    refine ⟨bucketForm p, Finset.mem_image.mpr
      ⟨p, (Set.Finite.mem_toFinset _).mpr (Set.mem_univ p), rfl⟩, ?_⟩
    exact (hbucket_spec p).2.2 x ⟨hx, hxf, hxht, fun _ _ ↦ rfl,
      fun v hv ↦ hgood_eq v (Finset.mem_sdiff.mp (hTU hv)).1 (Finset.mem_sdiff.mp (hTU hv)).2⟩

/-- **Number-Field Salberger Determinant Covering on Hypersurfaces**:
for every `n ≥ 1`, `δ ≥ 1`, and `ε > 0`, there exist `D_max ≥ δ`, `B₀ > 1`, and `C_cov > 0`
(depending only on `K, n, δ, ε`) such that for every homogeneous form
`f ∈ K[Y_0, ..., Y_{n+1}]` of degree `δ` monic of degree `δ` in `Y_0`, and every `B' ≥ B₀`,
there exists a finite family `Gset` of homogeneous forms of degrees `1 ≤ dG ≤ D_max` avoiding
`Ideal.span {f}`, with `|Gset| ≤ C_cov * B' ^ ((1 + ε) * [K : ℚ] * (n + 1) / δ ^ (1 / n))`,
covering all `x ∈ V(f)(K)` of absolute height `≤ B'` with `∂_0 f(x) ≠ 0`. -/
theorem hypersurface_determinant_covering {n δ : ℕ} (hn : 1 ≤ n) (hδ : 1 ≤ δ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (D_max : ℕ) (B₀ C_cov : ℝ),
      δ ≤ D_max ∧ 1 < B₀ ∧ 0 < C_cov ∧
      ∀ (f : MvPolynomial (Fin (n + 2)) K),
        f.IsHomogeneous δ →
        (MvPolynomial.finSuccEquiv K (n + 1) f).Monic →
        (MvPolynomial.finSuccEquiv K (n + 1) f).natDegree = δ →
        ∀ (B' : ℝ), B₀ ≤ B' →
          ∃ Gset : Finset (MvPolynomial (Fin (n + 2)) K),
            (∀ G ∈ Gset, ∃ dG : ℕ, 1 ≤ dG ∧ dG ≤ D_max ∧ G.IsHomogeneous dG ∧
              G ∉ Ideal.span {f}) ∧
            (Gset.card : ℝ) ≤ C_cov * B' ^ ((1 + ε) * (Module.finrank ℚ K : ℝ) *
              ((n : ℝ) + 1) / (δ : ℝ) ^ ((1 : ℝ) / (n : ℝ))) ∧
            ∀ (x : Fin (n + 2) → K) (hx : x ≠ 0),
              MvPolynomial.eval x f = 0 →
              (Projectivization.mk K x hx).absMulHeight ≤ B' →
              MvPolynomial.eval x (MvPolynomial.pderiv 0 f) ≠ 0 →
              ∃ G ∈ Gset, MvPolynomial.eval x G = 0 := by
  classical
  let d : ℕ := Module.finrank ℚ K
  have hd_pos : 0 < d := Module.finrank_pos
  obtain ⟨D, k, hδD, hk1, hks_raw, hK₀_pos, hexp_lt⟩ :=
    exists_aux_degree_and_exponent hn hδ (half_pos hε)
  let s : ℕ := (monomialBasis n δ D).card
  have hs_eq : s = (D + n + 1).choose (n + 1) - (D - δ + n + 1).choose (n + 1) :=
    card_monomialBasis hδD
  have hks : (k + n).choose n ≤ s := hs_eq ▸ hks_raw
  let K₀ : ℕ := n * (k + n).choose (n + 1)
  have hK₀_real_pos : (0 : ℝ) < (K₀ : ℝ) := Nat.cast_pos.mpr hK₀_pos
  let N : ℕ := (monomialsOfDeg (n + 2) δ).card
  have hN2 : 2 ≤ N := card_monomialsOfDeg_ge_two hn hδ
  -- Constants for Q(B') and bad-prime bound
  let C_Q : ℝ := ((s.factorial : ℝ) ^ d) ^ ((K₀ : ℝ)⁻¹)
  have hCQ_ge1 : 1 ≤ C_Q := by
    refine Real.one_le_rpow (one_le_pow₀ ?_) (by positivity)
    exact_mod_cast Nat.factorial_pos s
  let γ_Q : ℝ := ((d * D * s : ℕ) : ℝ) / (K₀ : ℝ)
  have hγQ_nn : 0 ≤ γ_Q := by positivity
  let C_bad : ℝ := (((N * δ) * (N - 1).factorial : ℕ) : ℝ) ^ d
  have hCbad_ge1 : 1 ≤ C_bad := by
    refine one_le_pow₀ ?_
    exact_mod_cast Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.factorial_pos _)
  let c_bad : ℕ := d * (δ * (N - 1) + (δ - 1))
  let κ : ℝ := 4 * (γ_Q + (c_bad : ℝ) + 1) / Real.log 2
  have hκ_pos : 0 < κ := div_pos (by positivity) (Real.log_pos one_lt_two)
  let β_gap : ℝ := (ε / 2) * (d : ℝ) * ((n : ℝ) + 1) / (δ : ℝ) ^ ((1 : ℝ) / (n : ℝ))
  have hβ_pos : 0 < β_gap := by
    have hδ_pos : (0 : ℝ) < (δ : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 : 0 < (δ : ℝ) ^ ((1 : ℝ) / (n : ℝ)) := Real.rpow_pos_of_pos hδ_pos _
    positivity
  obtain ⟨L₁, hL₁2, htheta_ge⟩ := eventually_theta_ge_half_log2
  let M_const : ℝ := ((2 * δ * (n + 1) : ℕ) : ℝ)
  have hM_ge1 : 1 ≤ M_const := by
    dsimp only [M_const]
    exact_mod_cast (show 1 ≤ 2 * δ * (n + 1) by nlinarith)
  obtain ⟨L₂, hL₂4, hover_le⟩ := eventually_overhead_le_linear M_const ((d * n : ℕ) : ℝ)
    (β_gap / (2 * κ)) hM_ge1 (by positivity)
  let L_min : ℕ := max L₁ L₂
  let R₀ : ℝ := max (max (Real.log (C_Q * C_bad) + 1) (1 / κ)) ((L_min : ℝ) / κ)
  let B₀ : ℝ := Real.exp (max R₀ 1)
  have hB₀_gt1 : 1 < B₀ := Real.one_lt_exp_iff.mpr (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  let C_cov : ℝ := max 1 (C_Q ^ n)
  have hCcov_pos : 0 < C_cov := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨D, B₀, C_cov, hδD, hB₀_gt1, hCcov_pos,
    fun f hfh hf_monic hf_deg B' hB' ↦ ?_⟩
  have hf0 : f ≠ 0 := fun h0 ↦ hf_monic.ne_zero (by rw [h0, map_zero])
  have hB'_gt1 : 1 < B' := lt_of_lt_of_le hB₀_gt1 hB'
  have hB'_ge1 : 1 ≤ B' := hB'_gt1.le
  have hB'_pos : 0 < B' := zero_lt_one.trans hB'_gt1
  have hlogB'_ge : max R₀ 1 ≤ Real.log B' := by
    have := Real.log_le_log (Real.exp_pos _) hB'
    rwa [Real.log_exp] at this
  have hlogB'_pos : 0 < Real.log B' :=
    lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hlogB'_ge)
  -- Apply Heath-Brown large-height dichotomy
  rcases heathBrown_height_or_aux_form hn hδ hB'_ge1 hfh hf0 with
    ⟨G, hG_hom, hG_not, hG_van⟩ | hf_ht_le
  · -- Case 1: single degree-δ auxiliary form G covers everything
    refine ⟨{G}, ?_, ?_, fun x hx hxf hxht hxsm ↦ ⟨G, Finset.mem_singleton_self G,
      hG_van x hx hxf hxht hxsm⟩⟩
    · intro G' hG'
      rw [Finset.mem_singleton.mp hG']
      exact ⟨δ, hδ, hδD, hG_hom, hG_not⟩
    · rw [Finset.card_singleton, Nat.cast_one]
      have hexp_nn : 0 ≤ (1 + ε) * (d : ℝ) * ((n : ℝ) + 1) / (δ : ℝ) ^ ((1 : ℝ) / (n : ℝ)) := by
        have hδ_pos : (0 : ℝ) < (δ : ℝ) := Nat.cast_pos.mpr (by omega)
        have h1 : 0 < (δ : ℝ) ^ ((1 : ℝ) / (n : ℝ)) := Real.rpow_pos_of_pos hδ_pos _
        positivity
      exact le_trans (by linarith [le_max_left (1 : ℝ) (C_Q ^ n)])
        (le_mul_of_one_le_right hCcov_pos.le (Real.one_le_rpow hB'_ge1 hexp_nn))
  · -- Case 2: f.mulHeight is bounded, run Salberger multi-prime determinant covering
    let L : ℕ := ⌈κ * Real.log B'⌉₊
    have hκlog_ge1 : 1 ≤ κ * Real.log B' := by
      have h1 : 1 / κ ≤ Real.log B' :=
        le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
          (le_trans (le_max_left _ _) hlogB'_ge)
      exact (div_le_iff₀ hκ_pos).mp h1 |> fun h ↦ by linarith
    have hL_ge_Lmin : L_min ≤ L := by
      have h1 : (L_min : ℝ) ≤ κ * Real.log B' := by
        have h2 : (L_min : ℝ) / κ ≤ Real.log B' :=
          le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hlogB'_ge)
        exact (div_le_iff₀ hκ_pos).mp h2 |> fun h ↦ by linarith
      exact Nat.le_ceil _ |> fun h2 ↦ by exact_mod_cast le_trans h1 h2
    have hL_le : (L : ℝ) ≤ 2 * κ * Real.log B' := by
      have hlt : (L : ℝ) < κ * Real.log B' + 1 := Nat.ceil_lt_add_one (by positivity)
      linarith
    have hL_ge : κ * Real.log B' ≤ (L : ℝ) := Nat.le_ceil _
    have hL_ge_L1 : L₁ ≤ L := le_trans (le_max_left _ _) hL_ge_Lmin
    have hL_ge_L2 : L₂ ≤ L := le_trans (le_max_right _ _) hL_ge_Lmin
    have hL_pos : (1 : ℝ) ≤ (L : ℝ) := by
      have : 2 ≤ L := le_trans hL₁2 hL_ge_L1
      exact_mod_cast (by omega : 1 ≤ L)
    obtain ⟨Pset, hPset_card, hPset_le, hPset_prod⟩ := exists_primePool (K := K) L
    let Q : ℝ := C_Q * B' ^ γ_Q
    have hQ_ge1 : 1 ≤ Q := one_le_mul_of_one_le_of_one_le hCQ_ge1 (Real.one_le_rpow hB'_ge1 hγQ_nn)
    have hQ_pow : Q ^ K₀ = (s.factorial : ℝ) ^ d * B' ^ (d * D * s) := by
      have h1 : C_Q ^ K₀ = (s.factorial : ℝ) ^ d := by
        dsimp only [C_Q]
        exact Real.rpow_inv_natCast_pow (by positivity) hK₀_pos.ne'
      have h2 : (B' ^ γ_Q) ^ K₀ = B' ^ (d * D * s) := by
        rw [← Real.rpow_natCast (B' ^ γ_Q), ← Real.rpow_mul hB'_pos.le,
          div_mul_cancel₀ _ hK₀_real_pos.ne', Real.rpow_natCast]
      rw [mul_pow, h1, h2]
    have hpool_big : Q * (C_bad * B' ^ c_bad) < ∏ v ∈ Pset, (v.asIdeal.absNorm : ℝ) := by
      have hlog_lhs : Real.log (Q * (C_bad * B' ^ c_bad)) < Chebyshev.theta (L : ℝ) := by
        have hCpos : 0 < C_Q * C_bad := by positivity
        have heq_log : Real.log (Q * (C_bad * B' ^ c_bad)) =
            Real.log (C_Q * C_bad) + (γ_Q + (c_bad : ℝ)) * Real.log B' := by
          have hrew : Q * (C_bad * B' ^ c_bad) =
              (C_Q * C_bad) * (B' ^ γ_Q * B' ^ c_bad) := by dsimp only [Q]; ring
          rw [hrew, Real.log_mul hCpos.ne' (by positivity),
            Real.log_mul (Real.rpow_pos_of_pos hB'_pos _).ne' (by positivity),
            Real.log_rpow hB'_pos, Real.log_pow]
          ring
        rw [heq_log]
        have hth := htheta_ge L hL_ge_L1
        have hκ_eval : (Real.log 2 / 2) * (L : ℝ) ≥ 2 * (γ_Q + (c_bad : ℝ) + 1) * Real.log B' := by
          have h1 := mul_le_mul_of_nonneg_left hL_ge
            (div_nonneg (Real.log_pos one_lt_two).le zero_le_two)
          have h2 : (Real.log 2 / 2) * (κ * Real.log B') =
              2 * (γ_Q + (c_bad : ℝ) + 1) * Real.log B' := by
            dsimp only [κ]
            field_simp [(Real.log_pos one_lt_two).ne']
            ring
          linarith
        have hlogC : Real.log (C_Q * C_bad) + 1 ≤ Real.log B' :=
          le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
            (le_trans (le_max_left _ _) hlogB'_ge)
        nlinarith
      exact lt_of_lt_of_le (by
        rw [← Real.exp_log (show 0 < Q * (C_bad * B' ^ c_bad) by positivity)]
        exact Real.exp_lt_exp.mpr hlog_lhs) hPset_prod
    have hbad_le : ∀ (x : Fin (n + 2) → K) (hx : x ≠ 0),
        (Projectivization.mk K x hx).absMulHeight ≤ B' →
        ((N * δ : ℕ) : ℝ) ^ d * f.mulHeight * (Height.mulHeight x) ^ (δ - 1) ≤
          C_bad * B' ^ c_bad := fun x hx hxht ↦ by
      have hx_mul := mulHeight_le_of_absMulHeight_le hx hxht
      calc ((N * δ : ℕ) : ℝ) ^ d * f.mulHeight * (Height.mulHeight x) ^ (δ - 1)
        _ ≤ ((N * δ : ℕ) : ℝ) ^ d *
              (((N - 1).factorial : ℝ) ^ d * B' ^ (d * δ * (N - 1))) *
              (B' ^ d) ^ (δ - 1) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hf_ht_le (by positivity))
              (pow_le_pow_left₀ (Height.mulHeight_pos x).le hx_mul (δ - 1))
              (pow_nonneg (Height.mulHeight_pos x).le _) (by positivity)
        _ = C_bad * B' ^ c_bad := by
            have hCeq : C_bad = ((N * δ : ℕ) : ℝ) ^ d * ((N - 1).factorial : ℝ) ^ d := by
              dsimp only [C_bad]; rw [Nat.cast_mul, mul_pow]
            have hpoweq : B' ^ (d * δ * (N - 1)) * (B' ^ d) ^ (δ - 1) = B' ^ c_bad := by
              rw [← pow_mul, ← pow_add]
              congr 1; dsimp only [c_bad]; ring
            rw [hCeq, ← hpoweq]; ring
    obtain ⟨Gset, hGset_props, hGset_card, hGset_cov⟩ :=
      salberger_prime_pool_covering hδ hδD hks hK₀_pos hfh hf_monic hf_deg hB'_ge1 hQ_ge1
        hL_pos hQ_pow Pset hPset_le hpool_big hbad_le
    refine ⟨Gset, fun G hG ↦ ⟨D, le_trans hδ hδD, le_rfl, (hGset_props G hG).1,
      (hGset_props G hG).2⟩, ?_, hGset_cov⟩
    -- Bound overhead M_const ^ Pset.card * L ^ (d * n) ≤ B' ^ β_gap
    have hover_bound : M_const ^ Pset.card * (L : ℝ) ^ (d * n) ≤ B' ^ β_gap := by
      have hlog_le :
          Real.log (M_const ^ Pset.card * (L : ℝ) ^ (d * n)) ≤ β_gap * Real.log B' := by
        rw [Real.log_mul (pow_pos (by linarith) _).ne' (pow_pos (by linarith) _).ne',
          Real.log_pow, Real.log_pow, hPset_card]
        have ho := hover_le L hL_ge_L2
        calc (L.primeCounting : ℝ) * Real.log M_const + ((d * n : ℕ) : ℝ) * Real.log (L : ℝ)
          _ ≤ (β_gap / (2 * κ)) * (L : ℝ) := ho
          _ ≤ (β_gap / (2 * κ)) * (2 * κ * Real.log B') :=
              mul_le_mul_of_nonneg_left hL_le (by positivity)
          _ = β_gap * Real.log B' := by field_simp [hκ_pos.ne']
      have h1 : Real.exp (Real.log (M_const ^ Pset.card * (L : ℝ) ^ (d * n))) ≤
          Real.exp (β_gap * Real.log B') := Real.exp_le_exp.mpr hlog_le
      rw [Real.exp_log (by positivity), mul_comm β_gap, ← Real.rpow_def_of_pos hB'_pos] at h1
      exact h1
    have hQn : Q ^ n = C_Q ^ n * B' ^ ((n : ℝ) * γ_Q) := by
      dsimp only [Q]
      rw [mul_pow, ← Real.rpow_natCast (B' ^ γ_Q), ← Real.rpow_mul hB'_pos.le,
        mul_comm γ_Q (n : ℝ)]
    have hexp_total : (n : ℝ) * γ_Q + β_gap ≤
        (1 + ε) * (d : ℝ) * ((n : ℝ) + 1) / (δ : ℝ) ^ ((1 : ℝ) / (n : ℝ)) := by
      have h1 : (n : ℝ) * γ_Q <
          (1 + ε / 2) * (d : ℝ) * ((n : ℝ) + 1) / (δ : ℝ) ^ ((1 : ℝ) / (n : ℝ)) := by
        have hrew : (n : ℝ) * γ_Q = (d : ℝ) *
            (((n : ℝ) * (D : ℝ) * (s : ℝ)) / (K₀ : ℝ)) := by
          dsimp only [γ_Q]; push_cast; ring
        rw [hrew]
        have hlt := mul_lt_mul_of_pos_left (hs_eq ▸ hexp_lt) (Nat.cast_pos.mpr hd_pos)
        have hrew2 : (d : ℝ) * ((1 + ε / 2) * ((n : ℝ) + 1) / (δ : ℝ) ^ ((1 : ℝ) / (n : ℝ))) =
            (1 + ε / 2) * (d : ℝ) * ((n : ℝ) + 1) / (δ : ℝ) ^ ((1 : ℝ) / (n : ℝ)) := by ring
        linarith
      have hadd : (1 + ε / 2) * (d : ℝ) * ((n : ℝ) + 1) / (δ : ℝ) ^ ((1 : ℝ) / (n : ℝ)) +
          β_gap = (1 + ε) * (d : ℝ) * ((n : ℝ) + 1) / (δ : ℝ) ^ ((1 : ℝ) / (n : ℝ)) := by
        dsimp only [β_gap]; ring
      linarith
    calc (Gset.card : ℝ)
      _ ≤ M_const ^ Pset.card * (L : ℝ) ^ (d * n) * Q ^ n := hGset_card
      _ ≤ B' ^ β_gap * (C_Q ^ n * B' ^ ((n : ℝ) * γ_Q)) := by
          rw [← hQn]
          exact mul_le_mul_of_nonneg_right hover_bound (by positivity)
      _ = C_Q ^ n * B' ^ ((n : ℝ) * γ_Q + β_gap) := by
          rw [Real.rpow_add hB'_pos]; ring
      _ ≤ C_cov * B' ^ ((1 + ε) * (d : ℝ) * ((n : ℝ) + 1) /
            (δ : ℝ) ^ ((1 : ℝ) / (n : ℝ))) :=
          mul_le_mul (le_max_right 1 (C_Q ^ n))
            (Real.rpow_le_rpow_of_exponent_le hB'_ge1 hexp_total)
            (Real.rpow_pos_of_pos hB'_pos _).le hCcov_pos.le

end PrimePoolAndCovering

end NumberField
