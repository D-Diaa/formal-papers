/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AnalyticOMinimality.Quasianalytic.Tschirnhausen

/-!
# Blowup Charts A and B for Quasianalytic Local Monomialization

Implements the strong induction on the Newton-polygon exponent degree `α.degree` using Charts A
and B and compactness of `[-1, 1]` (`monomialize_chartAB_step`).

## Main declarations

* `Real.IsQuasianalyticClass.monomialize_chartAB_step`: strong induction on `α.degree` reducing
  a Tschirnhausen-prepared function with `v_{d - 1}(0) = 0` and `(d - k) • α ≤ γ k` to lower
  fiber-regularity orders `r < d` or monomial-times-unit base cases.

## Source correspondence

Corresponds to the blowup chart step (Charts A and B) in Section 2 of
Rolin–Speissegger–Wilkie (2003), *J. Amer. Math. Soc.* 16(4), 751–777.
-/

@[expose] public section

namespace Real

namespace IsQuasianalyticClass

variable {C : FunctionFamily}

/-! ### 1. Monomial and chart helpers -/

private lemma prod_zero_pow_eq_ite {m : ℕ} (γ : Fin m →₀ ℕ) :
    (∏ j : Fin m, (0 : ℝ) ^ (γ j)) = if γ = 0 then 1 else 0 := by
  by_cases hγ : γ = 0
  · subst hγ; simp
  · simp only [hγ, ↓reduceIte]
    have hex : ∃ j : Fin m, γ j ≠ 0 := by
      by_contra hall; push Not at hall; exact hγ (Finsupp.ext hall)
    obtain ⟨j, hj⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ j) (zero_pow hj)

private lemma degree_eq_sum {m : ℕ} (γ : Fin m →₀ ℕ) :
    γ.degree = ∑ j : Fin m, γ j := by
  rw [Finsupp.degree_apply]
  exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ Finsupp.notMem_support_iff.mp hj

private lemma pow_eq_prod_single {m : ℕ} (x : Fin m → ℝ) (i : Fin m) (n : ℕ) :
    (x i) ^ n = ∏ j : Fin m, (x j) ^ (Finsupp.single i n j) := by
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hji; simp [Finsupp.single_eq_of_ne hji]
  · intro h; exact absurd (Finset.mem_univ i) h

private lemma prod_add_single_eq {m : ℕ} (x : Fin m → ℝ) (β : Fin m →₀ ℕ) (i : Fin m) (d : ℕ) :
    (∏ j : Fin m, (x j) ^ ((β + Finsupp.single i d) j)) =
      (∏ j : Fin m, (x j) ^ (β j)) * (x i) ^ d := by
  rw [pow_eq_prod_single x i d, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ by rw [Finsupp.add_apply, pow_add]

private lemma degree_add_eq_of_sub_single {m d : ℕ} (i : Fin m) (γ γ' : Fin d → (Fin m →₀ ℕ))
    (hγ' : ∀ k : Fin d, γ' k + (d - (k : ℕ)) • Finsupp.single i 1 = γ k) (k : Fin d) :
    (γ k).degree + (k : ℕ) = d + (γ' k).degree := by
  have h1 := congrArg Finsupp.degree (hγ' k)
  rw [map_add, map_nsmul, Finsupp.degree_single, smul_eq_mul, mul_one] at h1
  have hklt := k.isLt
  omega

private lemma prod_mul_pow_eq_of_sub_single {m d : ℕ} (x : Fin m → ℝ) (i : Fin m)
    (γ γ' : Fin d → (Fin m →₀ ℕ))
    (hγ' : ∀ k : Fin d, γ' k + (d - (k : ℕ)) • Finsupp.single i 1 = γ k) (k : Fin d) :
    (∏ j : Fin m, (x j) ^ (γ k j)) * (x i) ^ (k : ℕ) =
      (x i) ^ d * ∏ j : Fin m, (x j) ^ (γ' k j) := by
  rw [pow_eq_prod_single x i (k : ℕ), pow_eq_prod_single x i d,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← pow_add, ← pow_add]
  congr 1
  have hj := congrArg (fun f : Fin m →₀ ℕ ↦ f j) (hγ' k)
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hj
  have hklt := k.isLt
  by_cases hji : j = i
  · subst hji
    simp only [Finsupp.single_eq_same, mul_one] at hj ⊢
    omega
  · simp only [Finsupp.single_eq_of_ne hji, mul_zero, add_zero] at hj ⊢
    omega

private def chartAMap {m : ℕ} (i : Fin m) (t₀ ε : ℝ) (w : Fin (m + 1) → ℝ) :
    Fin (m + 1) → ℝ :=
  Fin.snoc (ε • Fin.init w) ((ε * w i.castSucc) * (t₀ + ε * w (Fin.last m)))

private def chartBBase {m : ℕ} (i : Fin m) (t₀ ε : ℝ) (w : Fin (m + 1) → ℝ) : Fin m → ℝ :=
  Function.update (ε • Fin.init w) i ((ε * w i.castSucc) * (t₀ + ε * w (Fin.last m)))

private def chartBMap {m : ℕ} (i : Fin m) (t₀ ε : ℝ) (w : Fin (m + 1) → ℝ) :
    Fin (m + 1) → ℝ :=
  Fin.snoc (chartBBase i t₀ ε w) (ε * w i.castSucc)

private lemma chartAMap_snoc_zero {m : ℕ} (i : Fin m) (t₀ ε u : ℝ) :
    chartAMap i t₀ ε (Fin.snoc (α := fun _ ↦ ℝ) 0 u) = 0 := by
  ext j
  refine Fin.lastCases ?_ (fun k ↦ ?_) j <;> simp [chartAMap]

private lemma chartAMap_zero {m : ℕ} (i : Fin m) (t₀ ε : ℝ) :
    chartAMap i t₀ ε 0 = 0 := by
  ext j
  refine Fin.lastCases ?_ (fun k ↦ ?_) j <;> simp [chartAMap, Fin.init_def]

private lemma chartBBase_snoc_zero {m : ℕ} (i : Fin m) (t₀ ε u : ℝ) :
    chartBBase i t₀ ε (Fin.snoc (α := fun _ ↦ ℝ) 0 u) = 0 := by
  ext k
  simp only [chartBBase, Pi.zero_apply]
  by_cases hki : k = i
  · subst hki; simp
  · simp [Function.update_of_ne hki]

private lemma chartBBase_zero {m : ℕ} (i : Fin m) (t₀ ε : ℝ) :
    chartBBase i t₀ ε 0 = 0 := by
  ext k
  simp only [chartBBase, Pi.zero_apply]
  by_cases hki : k = i
  · subst hki; simp
  · simp [Function.update_of_ne hki, Fin.init_def]

private lemma chartBMap_snoc_zero {m : ℕ} (i : Fin m) (t₀ ε u : ℝ) :
    chartBMap i t₀ ε (Fin.snoc (α := fun _ ↦ ℝ) 0 u) = 0 := by
  ext j
  refine Fin.lastCases ?_ (fun k ↦ ?_) j
  · simp [chartBMap]
  · simp [chartBMap, chartBBase_snoc_zero]

private lemma chartBMap_zero {m : ℕ} (i : Fin m) (t₀ ε : ℝ) :
    chartBMap i t₀ ε 0 = 0 := by
  ext j
  refine Fin.lastCases ?_ (fun k ↦ ?_) j
  · simp [chartBMap]
  · simp [chartBMap, chartBBase_zero]

private lemma isQuasianalyticMap_chartAMap (hC : IsQuasianalyticClass C) {m : ℕ}
    (i : Fin m) {t₀ ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hprod_le : ε * (|t₀| + ε) ≤ 1) :
    IsQuasianalyticMap C (chartAMap i t₀ ε) := by
  refine ⟨?_, ?_⟩
  · intro j
    refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · simp only [chartAMap, Fin.snoc_last]
      exact hC.mul (hC.smul ε (hC.proj i.castSucc))
        (hC.add (hC.const _ t₀) (hC.smul ε (hC.proj (Fin.last m))))
    · simp only [chartAMap, Fin.snoc_castSucc, Pi.smul_apply, smul_eq_mul, Fin.init_def]
      exact hC.smul ε (hC.proj k.castSucc)
  · intro w hw
    rw [Real.mem_unitCube_iff]
    intro j
    refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · simp only [chartAMap, Fin.snoc_last]
      have hwi : |w i.castSucc| ≤ 1 := abs_le.mpr (Real.mem_unitCube_iff.mp hw i.castSucc)
      have hwl : |w (Fin.last m)| ≤ 1 :=
        abs_le.mpr (Real.mem_unitCube_iff.mp hw (Fin.last m))
      refine abs_le.mp ?_
      rw [abs_mul, abs_mul, abs_of_pos hε0]
      have h1 : |t₀ + ε * w (Fin.last m)| ≤ |t₀| + ε := by
        calc |t₀ + ε * w (Fin.last m)| ≤ |t₀| + |ε * w (Fin.last m)| := abs_add_le _ _
          _ = |t₀| + ε * |w (Fin.last m)| := by rw [abs_mul, abs_of_pos hε0]
          _ ≤ |t₀| + ε := by nlinarith [abs_nonneg (w (Fin.last m))]
      have h2 : ε * |w i.castSucc| ≤ ε := by nlinarith [abs_nonneg (w i.castSucc)]
      calc ε * |w i.castSucc| * |t₀ + ε * w (Fin.last m)|
          ≤ ε * (|t₀| + ε) := by
            nlinarith [abs_nonneg (t₀ + ε * w (Fin.last m)), abs_nonneg (w i.castSucc)]
        _ ≤ 1 := hprod_le
    · simp only [chartAMap, Fin.snoc_castSucc, Pi.smul_apply, smul_eq_mul, Fin.init_def]
      have hwk : |w k.castSucc| ≤ 1 := abs_le.mpr (Real.mem_unitCube_iff.mp hw k.castSucc)
      refine abs_le.mp ?_
      rw [abs_mul, abs_of_pos hε0]
      nlinarith [abs_nonneg (w k.castSucc)]

private lemma isQuasianalyticMap_chartBMap (hC : IsQuasianalyticClass C) {m : ℕ}
    (i : Fin m) {t₀ ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hprod_le : ε * (|t₀| + ε) ≤ 1) :
    IsQuasianalyticMap C (chartBMap i t₀ ε) := by
  refine ⟨?_, ?_⟩
  · intro j
    refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · simp only [chartBMap, Fin.snoc_last]
      exact hC.smul ε (hC.proj i.castSucc)
    · simp only [chartBMap, Fin.snoc_castSucc, chartBBase]
      by_cases hki : k = i
      · subst hki
        simp only [Function.update_self]
        exact hC.mul (hC.smul ε (hC.proj k.castSucc))
          (hC.add (hC.const _ t₀) (hC.smul ε (hC.proj (Fin.last m))))
      · simp only [Function.update_of_ne hki, Pi.smul_apply, smul_eq_mul, Fin.init_def]
        exact hC.smul ε (hC.proj k.castSucc)
  · intro w hw
    rw [Real.mem_unitCube_iff]
    intro j
    have hA := (isQuasianalyticMap_chartAMap hC i hε0 hε1 hprod_le).2 w hw
    refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · simpa [chartBMap, chartAMap, Fin.init_def] using Real.mem_unitCube_iff.mp hA i.castSucc
    · simp only [chartBMap, Fin.snoc_castSucc, chartBBase]
      by_cases hki : k = i
      · subst hki
        simpa [chartAMap] using Real.mem_unitCube_iff.mp hA (Fin.last m)
      · simpa [Function.update_of_ne hki, chartAMap] using
          Real.mem_unitCube_iff.mp hA k.castSucc

/-! ### 2. Pullback identities and compact covering -/

private lemma chartAMap_pullback_eq {m d : ℕ} (i : Fin m) (t₀ ε : ℝ)
    (β : Fin m →₀ ℕ) (b : (Fin (m + 1) → ℝ) → ℝ)
    (γ γ' : Fin d → (Fin m →₀ ℕ)) (v : Fin d → (Fin m → ℝ) → ℝ)
    (hγ' : ∀ k : Fin d, γ' k + (d - (k : ℕ)) • Finsupp.single i 1 = γ k)
    (w : Fin (m + 1) → ℝ) :
    (∏ j : Fin m, (chartAMap i t₀ ε w j.castSucc) ^ (β j)) *
      ((chartAMap i t₀ ε w (Fin.last m)) ^ d * b (chartAMap i t₀ ε w) +
        ∑ k : Fin d, (∏ j : Fin m, (chartAMap i t₀ ε w j.castSucc) ^ (γ k j)) *
          v k (Fin.init (chartAMap i t₀ ε w)) * (chartAMap i t₀ ε w (Fin.last m)) ^ (k : ℕ)) =
    (∏ j : Fin m, (w j.castSucc) ^ ((β + Finsupp.single i d) j)) *
      (ε ^ (β.degree + d) *
        ((t₀ + ε * w (Fin.last m)) ^ d * b (chartAMap i t₀ ε w) +
          ∑ k : Fin d, ε ^ ((γ' k).degree) *
            (∏ j : Fin m, (w j.castSucc) ^ (γ' k j)) *
            v k (ε • Fin.init w) * (t₀ + ε * w (Fin.last m)) ^ (k : ℕ))) := by
  have hprod_A : ∀ η : Fin m →₀ ℕ,
      (∏ j : Fin m, (chartAMap i t₀ ε w j.castSucc) ^ (η j)) =
        ε ^ η.degree * ∏ j : Fin m, (w j.castSucc) ^ (η j) := fun η ↦ by
    rw [degree_eq_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [chartAMap, Fin.snoc_castSucc, Pi.smul_apply, smul_eq_mul, Fin.init_def, mul_pow]
  have hβ' := prod_add_single_eq (fun j : Fin m ↦ w j.castSucc) β i d
  have htop : (chartAMap i t₀ ε w (Fin.last m)) ^ d * b (chartAMap i t₀ ε w) =
      (w i.castSucc) ^ d * ε ^ d *
        ((t₀ + ε * w (Fin.last m)) ^ d * b (chartAMap i t₀ ε w)) := by
    simp only [chartAMap, Fin.snoc_last, mul_pow]; ring
  have hterm : ∀ k : Fin d,
      (∏ j : Fin m, (chartAMap i t₀ ε w j.castSucc) ^ (γ k j)) *
        v k (Fin.init (chartAMap i t₀ ε w)) * (chartAMap i t₀ ε w (Fin.last m)) ^ (k : ℕ) =
      (w i.castSucc) ^ d * ε ^ d * (ε ^ ((γ' k).degree) *
        (∏ j : Fin m, (w j.castSucc) ^ (γ' k j)) *
        v k (ε • Fin.init w) * (t₀ + ε * w (Fin.last m)) ^ (k : ℕ)) := by
    intro k
    have hinit : Fin.init (chartAMap i t₀ ε w) = ε • Fin.init w := by ext j; simp [chartAMap]
    rw [hinit, hprod_A (γ k)]
    have hγdeg := degree_add_eq_of_sub_single i γ γ' hγ' k
    have hprod_w := prod_mul_pow_eq_of_sub_single (fun j : Fin m ↦ w j.castSucc) i γ γ' hγ' k
    simp only [chartAMap, Fin.snoc_last, mul_pow]
    calc ε ^ (γ k).degree * (∏ j : Fin m, (w j.castSucc) ^ (γ k j)) *
          v k (ε • Fin.init w) *
          (ε ^ (k : ℕ) * (w i.castSucc) ^ (k : ℕ) * (t₀ + ε * w (Fin.last m)) ^ (k : ℕ))
        = (ε ^ (γ k).degree * ε ^ (k : ℕ)) *
            ((∏ j : Fin m, (w j.castSucc) ^ (γ k j)) * (w i.castSucc) ^ (k : ℕ)) *
            v k (ε • Fin.init w) * (t₀ + ε * w (Fin.last m)) ^ (k : ℕ) := by ring
      _ = (ε ^ d * ε ^ (γ' k).degree) *
            ((w i.castSucc) ^ d * ∏ j : Fin m, (w j.castSucc) ^ (γ' k j)) *
            v k (ε • Fin.init w) * (t₀ + ε * w (Fin.last m)) ^ (k : ℕ) := by
          rw [← pow_add, hγdeg, pow_add, hprod_w]
      _ = (w i.castSucc) ^ d * ε ^ d * (ε ^ (γ' k).degree *
            (∏ j : Fin m, (w j.castSucc) ^ (γ' k j)) *
            v k (ε • Fin.init w) * (t₀ + ε * w (Fin.last m)) ^ (k : ℕ)) := by ring
  rw [hprod_A β, hβ', htop, Finset.sum_congr rfl (fun k _ ↦ hterm k), ← Finset.mul_sum,
    ← mul_add, pow_add]
  ring

private lemma chartBMap_pullback_eq {m d : ℕ} (i : Fin m) (t₀ ε : ℝ)
    (β : Fin m →₀ ℕ) (b : (Fin (m + 1) → ℝ) → ℝ)
    (γ γ' : Fin d → (Fin m →₀ ℕ)) (v : Fin d → (Fin m → ℝ) → ℝ)
    (hγ' : ∀ k : Fin d, γ' k + (d - (k : ℕ)) • Finsupp.single i 1 = γ k)
    (w : Fin (m + 1) → ℝ) :
    (∏ j : Fin m, (chartBMap i t₀ ε w j.castSucc) ^ (β j)) *
      ((chartBMap i t₀ ε w (Fin.last m)) ^ d * b (chartBMap i t₀ ε w) +
        ∑ k : Fin d, (∏ j : Fin m, (chartBMap i t₀ ε w j.castSucc) ^ (γ k j)) *
          v k (Fin.init (chartBMap i t₀ ε w)) * (chartBMap i t₀ ε w (Fin.last m)) ^ (k : ℕ)) =
    (∏ j : Fin m, (w j.castSucc) ^ ((β + Finsupp.single i d) j)) *
      (b (chartBMap i t₀ ε w) +
        ∑ k : Fin d, ε ^ ((γ' k).degree) *
          (∏ j : Fin m, (w j.castSucc) ^ (γ' k j)) *
          v k (chartBBase i t₀ ε w) * (t₀ + ε * w (Fin.last m)) ^ (γ k i)) *
      (ε ^ (β.degree + d) * (t₀ + ε * w (Fin.last m)) ^ (β i)) := by
  have hprod_B : ∀ η : Fin m →₀ ℕ,
      (∏ j : Fin m, (chartBMap i t₀ ε w j.castSucc) ^ (η j)) =
        ε ^ η.degree * (t₀ + ε * w (Fin.last m)) ^ (η i) *
          ∏ j : Fin m, (w j.castSucc) ^ (η j) := by
    intro η
    have htsingle : (t₀ + ε * w (Fin.last m)) ^ (η i) =
        ∏ j : Fin m, (if j = i then (t₀ + ε * w (Fin.last m)) ^ (η j) else 1) := by
      rw [Finset.prod_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [degree_eq_sum, ← Finset.prod_pow_eq_pow_sum, htsingle,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [chartBMap, Fin.snoc_castSucc, chartBBase]
    by_cases hji : j = i
    · subst hji
      simp only [Function.update_self, ↓reduceIte, mul_pow]
      ring
    · simp only [Function.update_of_ne hji, hji, ↓reduceIte, Pi.smul_apply, smul_eq_mul,
        Fin.init_def, mul_pow, mul_one]
  have hβ' := prod_add_single_eq (fun j : Fin m ↦ w j.castSucc) β i d
  have htop : (chartBMap i t₀ ε w (Fin.last m)) ^ d * b (chartBMap i t₀ ε w) =
      (w i.castSucc) ^ d * ε ^ d * b (chartBMap i t₀ ε w) := by
    simp only [chartBMap, Fin.snoc_last, mul_pow]; ring
  have hterm : ∀ k : Fin d,
      (∏ j : Fin m, (chartBMap i t₀ ε w j.castSucc) ^ (γ k j)) *
        v k (Fin.init (chartBMap i t₀ ε w)) * (chartBMap i t₀ ε w (Fin.last m)) ^ (k : ℕ) =
      (w i.castSucc) ^ d * ε ^ d * (ε ^ ((γ' k).degree) *
        (∏ j : Fin m, (w j.castSucc) ^ (γ' k j)) *
        v k (chartBBase i t₀ ε w) * (t₀ + ε * w (Fin.last m)) ^ (γ k i)) := by
    intro k
    have hinit : Fin.init (chartBMap i t₀ ε w) = chartBBase i t₀ ε w := by
      ext j; simp [chartBMap]
    rw [hinit, hprod_B (γ k)]
    have hγdeg := degree_add_eq_of_sub_single i γ γ' hγ' k
    have hprod_w := prod_mul_pow_eq_of_sub_single (fun j : Fin m ↦ w j.castSucc) i γ γ' hγ' k
    simp only [chartBMap, Fin.snoc_last, mul_pow]
    calc ε ^ (γ k).degree * (t₀ + ε * w (Fin.last m)) ^ (γ k i) *
          (∏ j : Fin m, (w j.castSucc) ^ (γ k j)) * v k (chartBBase i t₀ ε w) *
          (ε ^ (k : ℕ) * (w i.castSucc) ^ (k : ℕ))
        = (ε ^ (γ k).degree * ε ^ (k : ℕ)) *
            ((∏ j : Fin m, (w j.castSucc) ^ (γ k j)) * (w i.castSucc) ^ (k : ℕ)) *
            v k (chartBBase i t₀ ε w) * (t₀ + ε * w (Fin.last m)) ^ (γ k i) := by ring
      _ = (ε ^ d * ε ^ (γ' k).degree) *
            ((w i.castSucc) ^ d * ∏ j : Fin m, (w j.castSucc) ^ (γ' k j)) *
            v k (chartBBase i t₀ ε w) * (t₀ + ε * w (Fin.last m)) ^ (γ k i) := by
          rw [← pow_add, hγdeg, pow_add, hprod_w]
      _ = (w i.castSucc) ^ d * ε ^ d * (ε ^ (γ' k).degree *
            (∏ j : Fin m, (w j.castSucc) ^ (γ' k j)) *
            v k (chartBBase i t₀ ε w) * (t₀ + ε * w (Fin.last m)) ^ (γ k i)) := by ring
  rw [hprod_B β, hβ', htop, Finset.sum_congr rfl (fun k _ ↦ hterm k), ← Finset.mul_sum,
    ← mul_add, pow_add]
  ring

/-- Compactness covering of `Metric.ball 0 ρ` by finitely many Chart A and Chart B maps
parametrized by `t₀ ∈ [-1, 1]`. -/
private lemma exists_chartAB_finite_cover {m : ℕ} (i : Fin m)
    (εA δA εB δB : Set.Icc (-1 : ℝ) 1 → ℝ)
    (hεA : ∀ t, 0 < εA t) (hδA : ∀ t, 0 < δA t)
    (hεB : ∀ t, 0 < εB t) (hδB : ∀ t, 0 < δB t) :
    ∃ (FA FB : Finset (Set.Icc (-1 : ℝ) 1)) (ρ : ℝ),
      0 < ρ ∧
      ∀ y ∈ Metric.ball (0 : Fin (m + 1) → ℝ) ρ,
        (∃ t ∈ FA, y ∈ chartAMap i t.1 (εA t) '' Metric.ball 0 (δA t)) ∨
        (∃ t ∈ FB, y ∈ chartBMap i t.1 (εB t) '' Metric.ball 0 (δB t)) := by
  classical
  have hcomp : IsCompact (Set.Icc (-1 : ℝ) 1) := isCompact_Icc
  let tzero : Set.Icc (-1 : ℝ) 1 := ⟨0, by norm_num, by norm_num⟩
  have hcovA : Set.Icc (-1 : ℝ) 1 ⊆
      ⋃ t : Set.Icc (-1 : ℝ) 1, Metric.ball t.1 (εA t * δA t) := fun s hs ↦
    Set.mem_iUnion.mpr ⟨⟨s, hs⟩, Metric.mem_ball_self (mul_pos (hεA _) (hδA _))⟩
  have hcovB : Set.Icc (-1 : ℝ) 1 ⊆
      ⋃ t : Set.Icc (-1 : ℝ) 1, Metric.ball t.1 (εB t * δB t) := fun s hs ↦
    Set.mem_iUnion.mpr ⟨⟨s, hs⟩, Metric.mem_ball_self (mul_pos (hεB _) (hδB _))⟩
  obtain ⟨FA₀, hFA₀⟩ := hcomp.elim_finite_subcover
    (fun t : Set.Icc (-1 : ℝ) 1 ↦ Metric.ball t.1 (εA t * δA t))
    (fun _ ↦ Metric.isOpen_ball) hcovA
  obtain ⟨FB₀, hFB₀⟩ := hcomp.elim_finite_subcover
    (fun t : Set.Icc (-1 : ℝ) 1 ↦ Metric.ball t.1 (εB t * δB t))
    (fun _ ↦ Metric.isOpen_ball) hcovB
  let FA : Finset (Set.Icc (-1 : ℝ) 1) := insert tzero FA₀
  let FB : Finset (Set.Icc (-1 : ℝ) 1) := insert tzero FB₀
  have hFA_ne : FA.Nonempty := ⟨tzero, Finset.mem_insert_self _ _⟩
  have hFB_ne : FB.Nonempty := ⟨tzero, Finset.mem_insert_self _ _⟩
  let ρA : ℝ := FA.inf' hFA_ne fun t ↦ εA t * δA t
  let ρB : ℝ := FB.inf' hFB_ne fun t ↦ εB t * δB t
  have hρA_pos : 0 < ρA := (Finset.lt_inf'_iff hFA_ne).mpr fun t _ ↦ mul_pos (hεA t) (hδA t)
  have hρB_pos : 0 < ρB := (Finset.lt_inf'_iff hFB_ne).mpr fun t _ ↦ mul_pos (hεB t) (hδB t)
  let ρ : ℝ := min ρA ρB
  have hρ_pos : 0 < ρ := lt_min hρA_pos hρB_pos
  refine ⟨FA, FB, ρ, hρ_pos, fun y hy ↦ ?_⟩
  rw [Metric.mem_ball, dist_zero_right] at hy
  by_cases hle : |y (Fin.last m)| ≤ |y i.castSucc|
  · left
    by_cases hxi0 : y i.castSucc = 0
    · have hz0 : y (Fin.last m) = 0 := abs_eq_zero.mp (le_antisymm (by simpa [hxi0] using hle)
        (abs_nonneg _))
      refine ⟨tzero, Finset.mem_insert_self _ _, Fin.snoc ((εA tzero)⁻¹ • Fin.init y) 0, ?_, ?_⟩
      · rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff (hδA tzero)]
        intro j
        refine Fin.lastCases ?_ (fun k ↦ ?_) j
        · simp [hδA tzero]
        · simp only [Fin.snoc_castSucc, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
            abs_inv, abs_of_pos (hεA tzero)]
          have hky : |y k.castSucc| < εA tzero * δA tzero := by
            have h1 : |y k.castSucc| < ρ := by
              rw [← Real.norm_eq_abs]; exact lt_of_le_of_lt (norm_le_pi_norm y k.castSucc) hy
            exact lt_of_lt_of_le h1 (le_trans (min_le_left _ _)
              (Finset.inf'_le _ (Finset.mem_insert_self _ _)))
          have hmul := mul_lt_mul_of_pos_left hky (inv_pos.mpr (hεA tzero))
          rwa [inv_mul_cancel_left₀ (ne_of_gt (hεA tzero))] at hmul
      · ext j
        refine Fin.lastCases ?_ (fun k ↦ ?_) j
        · simp only [chartAMap, Fin.snoc_last, Fin.snoc_castSucc, Pi.smul_apply, smul_eq_mul,
            Fin.init_def, hxi0, mul_zero, zero_mul, hz0]
        · simp only [chartAMap, Fin.snoc_castSucc, Fin.init_snoc, Pi.smul_apply, smul_eq_mul,
            mul_inv_cancel_left₀ (ne_of_gt (hεA tzero))]
          rfl
    · have hs_mem : y (Fin.last m) / y i.castSucc ∈ Set.Icc (-1 : ℝ) 1 := by
        refine abs_le.mp ?_
        rw [abs_div, div_le_one (abs_pos.mpr hxi0)]
        exact hle
      rcases Set.mem_iUnion₂.mp (hFA₀ hs_mem) with ⟨t, ht0, ht_ball⟩
      have htFA : t ∈ FA := Finset.mem_insert_of_mem ht0
      let w : Fin (m + 1) → ℝ := Fin.snoc ((εA t)⁻¹ • Fin.init y)
        ((εA t)⁻¹ * (y (Fin.last m) / y i.castSucc - t.1))
      refine ⟨t, htFA, w, ?_, ?_⟩
      · rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff (hδA t)]
        intro j
        refine Fin.lastCases ?_ (fun k ↦ ?_) j
        · simp only [w, Fin.snoc_last, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos (hεA t)]
          rw [Metric.mem_ball, Real.dist_eq] at ht_ball
          have hmul := mul_lt_mul_of_pos_left ht_ball (inv_pos.mpr (hεA t))
          rwa [inv_mul_cancel_left₀ (ne_of_gt (hεA t))] at hmul
        · simp only [w, Fin.snoc_castSucc, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs,
            abs_mul, abs_inv, abs_of_pos (hεA t)]
          have hky : |y k.castSucc| < εA t * δA t := by
            have h1 : |y k.castSucc| < ρ := by
              rw [← Real.norm_eq_abs]; exact lt_of_le_of_lt (norm_le_pi_norm y k.castSucc) hy
            exact lt_of_lt_of_le h1 (le_trans (min_le_left _ _) (Finset.inf'_le _ htFA))
          have hmul := mul_lt_mul_of_pos_left hky (inv_pos.mpr (hεA t))
          rwa [inv_mul_cancel_left₀ (ne_of_gt (hεA t))] at hmul
      · ext j
        refine Fin.lastCases ?_ (fun k ↦ ?_) j
        · simp only [chartAMap, w, Fin.snoc_last, Fin.snoc_castSucc, Pi.smul_apply,
            smul_eq_mul, Fin.init_def]
          have hεne : εA t ≠ 0 := ne_of_gt (hεA t)
          field_simp [hεne, hxi0]
          ring
        · simp only [chartAMap, w, Fin.snoc_castSucc, Fin.init_snoc, Pi.smul_apply,
            smul_eq_mul, mul_inv_cancel_left₀ (ne_of_gt (hεA t))]
          rfl
  · right
    have hlt : |y i.castSucc| < |y (Fin.last m)| := lt_of_not_ge hle
    have hz_ne : y (Fin.last m) ≠ 0 := fun h0 ↦ by
      rw [h0, abs_zero] at hlt; linarith [abs_nonneg (y i.castSucc)]
    have hs_mem : y i.castSucc / y (Fin.last m) ∈ Set.Icc (-1 : ℝ) 1 := by
      refine abs_le.mp ?_
      rw [abs_div, div_le_one (abs_pos.mpr hz_ne)]
      exact le_of_lt hlt
    rcases Set.mem_iUnion₂.mp (hFB₀ hs_mem) with ⟨t, ht0, ht_ball⟩
    have htFB : t ∈ FB := Finset.mem_insert_of_mem ht0
    let winit : Fin m → ℝ :=
      Function.update ((εB t)⁻¹ • Fin.init y) i ((εB t)⁻¹ * y (Fin.last m))
    let w : Fin (m + 1) → ℝ :=
      Fin.snoc winit ((εB t)⁻¹ * (y i.castSucc / y (Fin.last m) - t.1))
    refine ⟨t, htFB, w, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff (hδB t)]
      intro j
      refine Fin.lastCases ?_ (fun k ↦ ?_) j
      · simp only [w, Fin.snoc_last, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos (hεB t)]
        rw [Metric.mem_ball, Real.dist_eq] at ht_ball
        have hmul := mul_lt_mul_of_pos_left ht_ball (inv_pos.mpr (hεB t))
        rwa [inv_mul_cancel_left₀ (ne_of_gt (hεB t))] at hmul
      · simp only [w, Fin.snoc_castSucc, winit]
        by_cases hki : k = i
        · subst hki
          simp only [Function.update_self, Real.norm_eq_abs, abs_mul, abs_inv,
            abs_of_pos (hεB t)]
          have hzy : |y (Fin.last m)| < εB t * δB t := by
            have h1 : |y (Fin.last m)| < ρ := by
              rw [← Real.norm_eq_abs]
              exact lt_of_le_of_lt (norm_le_pi_norm y (Fin.last m)) hy
            exact lt_of_lt_of_le h1 (le_trans (min_le_right _ _) (Finset.inf'_le _ htFB))
          have hmul := mul_lt_mul_of_pos_left hzy (inv_pos.mpr (hεB t))
          rwa [inv_mul_cancel_left₀ (ne_of_gt (hεB t))] at hmul
        · simp only [Function.update_of_ne hki, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs,
            abs_mul, abs_inv, abs_of_pos (hεB t)]
          have hky : |y k.castSucc| < εB t * δB t := by
            have h1 : |y k.castSucc| < ρ := by
              rw [← Real.norm_eq_abs]; exact lt_of_le_of_lt (norm_le_pi_norm y k.castSucc) hy
            exact lt_of_lt_of_le h1 (le_trans (min_le_right _ _) (Finset.inf'_le _ htFB))
          have hmul := mul_lt_mul_of_pos_left hky (inv_pos.mpr (hεB t))
          rwa [inv_mul_cancel_left₀ (ne_of_gt (hεB t))] at hmul
    · ext j
      refine Fin.lastCases ?_ (fun k ↦ ?_) j
      · simp only [chartBMap, w, winit, Fin.snoc_last, Fin.snoc_castSucc, Function.update_self,
          mul_inv_cancel_left₀ (ne_of_gt (hεB t))]
      · simp only [chartBMap, chartBBase, w, winit, Fin.snoc_castSucc, Fin.init_snoc]
        by_cases hki : k = i
        · subst hki
          simp only [Function.update_self, Fin.snoc_last]
          have hεne : εB t ≠ 0 := ne_of_gt (hεB t)
          field_simp [hεne, hz_ne]
          ring
        · simp only [Function.update_of_ne hki, Pi.smul_apply, smul_eq_mul, Fin.init_def,
            mul_inv_cancel_left₀ (ne_of_gt (hεB t))]

private lemma mapDomain_castSucc_last {m : ℕ} (η : Fin m →₀ ℕ) :
    (η.mapDomain Fin.castSucc) (Fin.last m) = 0 := by
  rw [Finsupp.mapDomain, Finsupp.sum_apply]
  exact Finset.sum_eq_zero fun j _ ↦ Finsupp.single_eq_of_ne (Fin.castSucc_ne_last j).symm

/-- Evaluating a `Fin.castSucc`-embedded monomial on `Fin (m + 1) → ℝ`. -/
theorem prod_mapDomain_castSucc {m : ℕ} (η : Fin m →₀ ℕ) (w : Fin (m + 1) → ℝ) :
    (∏ j : Fin (m + 1), (w j) ^ ((η.mapDomain Fin.castSucc) j)) =
      ∏ j : Fin m, (w j.castSucc) ^ (η j) := by
  rw [Fin.prod_univ_castSucc, mapDomain_castSucc_last, pow_zero, mul_one]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective m)]

/-! ### 3. Main Charts A and B inductive step -/

/-- **Charts A & B inductive step (`monomialize_chartAB_step`).** Given the `z`-regular outer
induction hypothesis for orders `r < d` (`d ≥ 2`), every Tschirnhausen-prepared function whose
lower-order monomials satisfy `(d - k) • α ≤ γ k` with equality and nonvanishing coefficient at
some `k₀ < d` (and `α ≠ 0`, `v_{d - 1}(0) = 0`) admits a local monomialization at `0`. -/
theorem monomialize_chartAB_step (hC : IsQuasianalyticClass C) {m d : ℕ} (hd : 2 ≤ d)
    (ih_d : ∀ r < d, ∀ (β' : Fin m →₀ ℕ) (g' : (Fin (m + 1) → ℝ) → ℝ),
      g' ∈ C (m + 1) → ((Real.partialDeriv (Fin.last m))^[r] g') 0 ≠ 0 →
      HasLocalMonomialization C (fun w ↦ (∏ j : Fin m, (w j.castSucc) ^ (β' j)) * g' w)) :
    ∀ (N : ℕ) (α : Fin m →₀ ℕ), α.degree = N → α ≠ 0 →
      ∀ (β : Fin m →₀ ℕ) (b : (Fin (m + 1) → ℝ) → ℝ),
        b ∈ C (m + 1) → b 0 ≠ 0 →
        ∀ (γ : Fin d → (Fin m →₀ ℕ)) (v : Fin d → (Fin m → ℝ) → ℝ),
          (∀ k, v k ∈ C m) →
          v ⟨d - 1, by omega⟩ 0 = 0 →
          (∀ k : Fin d, (d - (k : ℕ)) • α ≤ γ k) →
          (∃ k₀ : Fin d, γ k₀ = (d - (k₀ : ℕ)) • α ∧ v k₀ 0 ≠ 0) →
          HasLocalMonomialization C (fun w : Fin (m + 1) → ℝ ↦
            (∏ j : Fin m, (w j.castSucc) ^ (β j)) *
              ((w (Fin.last m)) ^ d * b w +
                ∑ k : Fin d, (∏ j : Fin m, (w j.castSucc) ^ (γ k j)) *
                  v k (Fin.init w) * (w (Fin.last m)) ^ (k : ℕ))) := by
  classical
  intro N
  induction N using Nat.strongRecOn with
  | ind N ihN =>
    intro α hα_deg hα_ne β b hb hb0 γ v hv hv_sub hγ_le hk₀_ex
    obtain ⟨k₀, hk₀_eq, hk₀_ne⟩ := hk₀_ex
    obtain ⟨i, hi_ne⟩ : ∃ i : Fin m, α i ≠ 0 := by
      by_contra hall; push Not at hall; exact hα_ne (Finsupp.ext hall)
    have h1le : Finsupp.single i 1 ≤ α := by
      intro j
      by_cases hji : j = i
      · subst hji; simp only [Finsupp.single_eq_same]; omega
      · rw [Finsupp.single_eq_of_ne hji]; exact Nat.zero_le _
    let α' : Fin m →₀ ℕ := α - Finsupp.single i 1
    have hα'_add : α' + Finsupp.single i 1 = α := tsub_add_cancel_of_le h1le
    have hα'_deg_lt : α'.degree < N := by
      have hdeg := congrArg Finsupp.degree hα'_add
      rw [map_add, Finsupp.degree_single, hα_deg] at hdeg
      omega
    let γ' : Fin d → (Fin m →₀ ℕ) :=
      fun k ↦ γ k - (d - (k : ℕ)) • Finsupp.single i 1
    have hγ'_add : ∀ k : Fin d, γ' k + (d - (k : ℕ)) • Finsupp.single i 1 = γ k :=
      fun k ↦ tsub_add_cancel_of_le (le_trans (smul_le_smul_of_nonneg_left h1le (Nat.zero_le _))
        (hγ_le k))
    have hγ'_le : ∀ k : Fin d, (d - (k : ℕ)) • α' ≤ γ' k := fun k j ↦ by
      have h1 := hγ_le k j
      have h2 := congrArg (fun f : Fin m →₀ ℕ ↦ f j) hα'_add
      have h3 := congrArg (fun f : Fin m →₀ ℕ ↦ f j) (hγ'_add k)
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at h1 h2 h3 ⊢
      nlinarith
    have hγ'_k₀ : γ' k₀ = (d - (k₀ : ℕ)) • α' := by
      ext j
      have h2 := congrArg (fun f : Fin m →₀ ℕ ↦ f j) hα'_add
      have h3 := congrArg (fun f : Fin m →₀ ℕ ↦ f j) (hγ'_add k₀)
      have h4 := congrArg (fun f : Fin m →₀ ℕ ↦ f j) hk₀_eq
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at h2 h3 h4 ⊢
      nlinarith
    let F : (Fin (m + 1) → ℝ) → ℝ := fun w ↦
      (∏ j : Fin m, (w j.castSucc) ^ (β j)) *
        ((w (Fin.last m)) ^ d * b w +
          ∑ k : Fin d, (∏ j : Fin m, (w j.castSucc) ^ (γ k j)) *
            v k (Fin.init w) * (w (Fin.last m)) ^ (k : ℕ))
    -- Chart A local monomialization for every t ∈ [-1, 1].
    have hChartA : ∀ t : Set.Icc (-1 : ℝ) 1,
        ∃ ε : ℝ, 0 < ε ∧ IsQuasianalyticMap C (chartAMap i t.1 ε) ∧
          HasLocalMonomialization C (fun w ↦ F (chartAMap i t.1 ε w)) := by
      intro t
      by_cases hα'0 : α' = 0
      · -- α = single i 1: use ε = 1/2 and Chart A polynomial multiplicity bound.
        let ε : ℝ := 1 / 2
        have hε_pos : 0 < ε := by norm_num
        have hmap : IsQuasianalyticMap C (chartAMap i t.1 ε) :=
          isQuasianalyticMap_chartAMap hC i hε_pos (by norm_num) (by
            have ht : |t.1| ≤ 1 := abs_le.mpr t.2
            dsimp only [ε]; linarith)
        let GA : (Fin (m + 1) → ℝ) → ℝ := fun w ↦
          ε ^ (β.degree + d) *
            ((t.1 + ε * w (Fin.last m)) ^ d * b (chartAMap i t.1 ε w) +
              ∑ k : Fin d, ε ^ ((γ' k).degree) *
                (∏ j : Fin m, (w j.castSucc) ^ (γ' k j)) *
                v k (ε • Fin.init w) * (t.1 + ε * w (Fin.last m)) ^ (k : ℕ))
        have hGA_mem : GA ∈ C (m + 1) := by
          refine hC.smul _ (hC.add ?_ (hC.finset_sum Finset.univ fun k _ ↦ ?_))
          · exact hC.mul
              (hC.pow (hC.add (hC.const _ t.1) (hC.smul ε (hC.proj (Fin.last m)))) d)
              (hmap.pullback hC hb)
          · refine hC.mul (hC.mul (hC.mul (hC.const _ _) ?_) ?_)
              (hC.pow (hC.add (hC.const _ t.1) (hC.smul ε (hC.proj (Fin.last m)))) (k : ℕ))
            · exact hC.finset_prod Finset.univ fun j _ ↦
                hC.pow (hC.proj j.castSucc) (γ' k j)
            · exact hC.comp_coord (hC.comp_scale (hv k) (by norm_num [ε])) Fin.castSucc
        let c : Fin d → ℝ := fun k ↦ if γ' k = 0 then v k 0 else 0
        have hc_sub : c ⟨d - 1, by omega⟩ = 0 := by
          dsimp only [c]; split_ifs <;> [exact hv_sub; rfl]
        have hc_ne : ∃ k : Fin d, c k ≠ 0 := ⟨k₀, by
          have hk0 : γ' k₀ = 0 := by rw [hγ'_k₀, hα'0, smul_zero]
          simp [c, hk0, hk₀_ne]⟩
        obtain ⟨r, hr_lt, hr_ne⟩ :=
          exists_deriv_ne_zero_of_monic_vanish_subtop (by omega : 1 ≤ d) hb0 c hc_sub hc_ne t.1
        have hGA_der : ((Real.partialDeriv (Fin.last m))^[r] GA) 0 ≠ 0 := by
          have h0eq : (0 : Fin (m + 1) → ℝ) = Fin.snoc (0 : Fin m → ℝ) 0 := by
            ext j; refine Fin.lastCases ?_ (fun k ↦ ?_) j <;> simp
          rw [h0eq, iterate_partialDeriv_last_snoc]
          have hfib : (fun u : ℝ ↦ GA (Fin.snoc 0 u)) =
              fun u : ℝ ↦ ε ^ (β.degree + d) *
                (b 0 * (t.1 + ε * u) ^ d +
                  ∑ k : Fin d, c k * (t.1 + ε * u) ^ (k : ℕ)) := by
            ext u
            dsimp only [GA]
            rw [chartAMap_snoc_zero, Fin.init_snoc, Fin.snoc_last, smul_zero]
            congr 1
            rw [mul_comm (b 0)]
            congr 1
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have hzp : (∏ j : Fin m,
                (Fin.snoc (α := fun _ ↦ ℝ) (0 : Fin m → ℝ) u j.castSucc) ^ (γ' k j)) =
                if γ' k = 0 then 1 else 0 := by
              simpa [Fin.snoc_castSucc] using prod_zero_pow_eq_ite (γ' k)
            rw [hzp]
            dsimp only [c]
            split_ifs with h0
            · rw [h0, map_zero, pow_zero, one_mul, one_mul]
            · simp
          rw [hfib]
          have hmul : (deriv^[r] (fun u : ℝ ↦ ε ^ (β.degree + d) *
              (b 0 * (t.1 + ε * u) ^ d + ∑ k : Fin d, c k * (t.1 + ε * u) ^ (k : ℕ)))) 0 =
              ε ^ (β.degree + d) *
                (deriv^[r] (fun u : ℝ ↦ b 0 * (t.1 + ε * u) ^ d +
                  ∑ k : Fin d, c k * (t.1 + ε * u) ^ (k : ℕ))) 0 := by
            have hconst : ∀ (q : ℕ) (a : ℝ) (φ : ℝ → ℝ) (z : ℝ),
                (deriv^[q] (fun u ↦ a * φ u)) z = a * (deriv^[q] φ) z := by
              intro q a φ
              induction q with
              | zero => intro z; rfl
              | succ q ihq =>
                intro z
                rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
                have hfun : (deriv^[q] fun s ↦ a * φ s) = fun u ↦ a * (deriv^[q] φ) u :=
                  funext ihq
                rw [hfun, deriv_const_mul_field]
            exact hconst r _ _ 0
          rw [hmul, iterate_deriv_comp_const_add_mul
            (fun s ↦ b 0 * s ^ d + ∑ k : Fin d, c k * s ^ (k : ℕ)) t.1 ε r 0]
          simp only [mul_zero, add_zero]
          exact mul_ne_zero (pow_ne_zero _ (ne_of_gt hε_pos))
            (mul_ne_zero (pow_ne_zero _ (ne_of_gt hε_pos)) hr_ne)
        refine ⟨ε, hε_pos, hmap, ?_⟩
        refine hasLocalMonomialization_of_eqOn (fun w _ ↦ ?_)
          (ih_d r hr_lt (β + Finsupp.single i d) GA hGA_mem hGA_der)
        exact (chartAMap_pullback_eq i t.1 ε β b γ γ' v hγ'_add w).symm
      · -- α' ≠ 0: inner induction at t = 0, unit base case at t ≠ 0.
        by_cases ht0 : t.1 = 0
        · have hmap : IsQuasianalyticMap C (chartAMap i t.1 1) :=
            isQuasianalyticMap_chartAMap hC i zero_lt_one le_rfl (by simp [ht0])
          have hb'_mem : (fun w ↦ b (chartAMap i t.1 1 w)) ∈ C (m + 1) := hmap.pullback hC hb
          have hb'_0 : b (chartAMap i t.1 1 0) ≠ 0 := by
            rw [chartAMap_zero]; exact hb0
          have hih := ihN α'.degree hα'_deg_lt α' rfl hα'0 (β + Finsupp.single i d)
            (fun w ↦ b (chartAMap i t.1 1 w)) hb'_mem hb'_0 γ' v hv hv_sub hγ'_le
            ⟨k₀, hγ'_k₀, hk₀_ne⟩
          refine ⟨1, zero_lt_one, hmap, hasLocalMonomialization_of_eqOn (fun w _ ↦ ?_) hih⟩
          have hpb := chartAMap_pullback_eq i t.1 1 β b γ γ' v hγ'_add w
          simpa [ht0] using hpb.symm
        · let ε : ℝ := 1 / 2
          have hε_pos : 0 < ε := by norm_num
          have hmap : IsQuasianalyticMap C (chartAMap i t.1 ε) :=
            isQuasianalyticMap_chartAMap hC i hε_pos (by norm_num) (by
              have ht : |t.1| ≤ 1 := abs_le.mpr t.2
              dsimp only [ε]; linarith)
          let GA : (Fin (m + 1) → ℝ) → ℝ := fun w ↦
            ε ^ (β.degree + d) *
              ((t.1 + ε * w (Fin.last m)) ^ d * b (chartAMap i t.1 ε w) +
                ∑ k : Fin d, ε ^ ((γ' k).degree) *
                  (∏ j : Fin m, (w j.castSucc) ^ (γ' k j)) *
                  v k (ε • Fin.init w) * (t.1 + ε * w (Fin.last m)) ^ (k : ℕ))
          have hGA_mem : GA ∈ C (m + 1) := by
            refine hC.smul _ (hC.add ?_ (hC.finset_sum Finset.univ fun k _ ↦ ?_))
            · exact hC.mul
                (hC.pow (hC.add (hC.const _ t.1) (hC.smul ε (hC.proj (Fin.last m)))) d)
                (hmap.pullback hC hb)
            · refine hC.mul (hC.mul (hC.mul (hC.const _ _) ?_) ?_)
                (hC.pow (hC.add (hC.const _ t.1) (hC.smul ε (hC.proj (Fin.last m)))) (k : ℕ))
              · exact hC.finset_prod Finset.univ fun j _ ↦
                  hC.pow (hC.proj j.castSucc) (γ' k j)
              · exact hC.comp_coord (hC.comp_scale (hv k) (by norm_num [ε])) Fin.castSucc
          have hGA_0 : GA 0 ≠ 0 := by
            dsimp only [GA]
            rw [chartAMap_zero]
            have hsum0 : ∑ k : Fin d, ε ^ (γ' k).degree *
                (∏ j : Fin m, ((0 : Fin (m + 1) → ℝ) j.castSucc) ^ (γ' k j)) *
                v k (ε • Fin.init (0 : Fin (m + 1) → ℝ)) *
                (t.1 + ε * (0 : Fin (m + 1) → ℝ) (Fin.last m)) ^ (k : ℕ) = 0 := by
              refine Finset.sum_eq_zero fun k _ ↦ ?_
              have hγ'ne : γ' k ≠ 0 := fun h0 ↦ by
                have hle := hγ'_le k
                rw [h0, le_zero_iff] at hle
                have hklt := k.isLt
                have hdsub : d - (k : ℕ) ≠ 0 := by omega
                exact hα'0 ((smul_eq_zero.mp hle).resolve_left hdsub)
              have hzp : (∏ j : Fin m, (0 : ℝ) ^ (γ' k j)) = 0 := by
                rw [prod_zero_pow_eq_ite]; simp [hγ'ne]
              simp only [Pi.zero_apply, hzp, mul_zero, zero_mul]
            rw [hsum0, add_zero]
            simp only [Pi.zero_apply, mul_zero, add_zero]
            exact mul_ne_zero (pow_ne_zero _ (ne_of_gt hε_pos))
              (mul_ne_zero (pow_ne_zero d ht0) hb0)
          refine ⟨ε, hε_pos, hmap,
            hasLocalMonomialization_of_monomial_mul_ne_zero hC
              ((β + Finsupp.single i d).mapDomain Fin.castSucc) hGA_mem hGA_0 (fun w _ ↦ ?_)⟩
          dsimp only [F]
          rw [chartAMap_pullback_eq i t.1 ε β b γ γ' v hγ'_add w, prod_mapDomain_castSucc]
    -- Chart B local monomialization for every t ∈ [-1, 1].
    have hChartB : ∀ t : Set.Icc (-1 : ℝ) 1,
        ∃ ε : ℝ, 0 < ε ∧ IsQuasianalyticMap C (chartBMap i t.1 ε) ∧
          HasLocalMonomialization C (fun w ↦ F (chartBMap i t.1 ε w)) := by
      intro t
      by_cases ht0 : t.1 = 0
      · -- At t = 0: H_B(0) = b 0 ≠ 0 for both α' = 0 and α' ≠ 0!
        let ε : ℝ := 1 / 2
        have hε_pos : 0 < ε := by norm_num
        have hmap : IsQuasianalyticMap C (chartBMap i t.1 ε) :=
          isQuasianalyticMap_chartBMap hC i hε_pos (by norm_num) (by rw [ht0]; norm_num [ε])
        have hbase_map : IsQuasianalyticMap C (chartBBase i t.1 ε) :=
          ⟨fun k ↦ by simpa [chartBMap] using hmap.1 k.castSucc, fun w hw ↦
            Real.mem_unitCube_iff.mpr fun k ↦ by
              simpa [chartBMap] using Real.mem_unitCube_iff.mp (hmap.2 w hw) k.castSucc⟩
        let HB : (Fin (m + 1) → ℝ) → ℝ := fun w ↦
          ε ^ (β.degree + d + β i) *
            (b (chartBMap i t.1 ε w) +
              ∑ k : Fin d, ε ^ ((γ' k).degree) *
                (∏ j : Fin m, (w j.castSucc) ^ (γ' k j)) *
                v k (chartBBase i t.1 ε w) * (t.1 + ε * w (Fin.last m)) ^ (γ k i))
        have hHB_mem : HB ∈ C (m + 1) := by
          refine hC.smul _ (hC.add (hmap.pullback hC hb) (hC.finset_sum Finset.univ fun k _ ↦ ?_))
          refine hC.mul (hC.mul (hC.mul (hC.const _ _) ?_) (hbase_map.pullback hC (hv k)))
            (hC.pow (hC.add (hC.const _ t.1) (hC.smul ε (hC.proj (Fin.last m)))) (γ k i))
          exact hC.finset_prod Finset.univ fun j _ ↦ hC.pow (hC.proj j.castSucc) (γ' k j)
        have hHB_0 : HB 0 ≠ 0 := by
          dsimp only [HB]
          rw [chartBMap_zero]
          have hsum0 : ∑ k : Fin d, ε ^ (γ' k).degree *
              (∏ j : Fin m, ((0 : Fin (m + 1) → ℝ) j.castSucc) ^ (γ' k j)) *
              v k (chartBBase i t.1 ε 0) *
              (t.1 + ε * (0 : Fin (m + 1) → ℝ) (Fin.last m)) ^ (γ k i) = 0 := by
            refine Finset.sum_eq_zero fun k _ ↦ ?_
            have hγi_pos : 0 < γ k i := by
              have h1 := congrArg (fun f : Fin m →₀ ℕ ↦ f i) (hγ'_add k)
              simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
                Finsupp.single_eq_same, mul_one] at h1
              have hklt := k.isLt
              omega
            simp only [ht0, Pi.zero_apply, mul_zero, zero_add, zero_pow (Nat.ne_of_gt hγi_pos),
              mul_zero]
          rw [hsum0, add_zero]
          exact mul_ne_zero (pow_ne_zero _ (ne_of_gt hε_pos)) hb0
        let βB : Fin (m + 1) →₀ ℕ :=
          (β + Finsupp.single i d).mapDomain Fin.castSucc + Finsupp.single (Fin.last m) (β i)
        refine ⟨ε, hε_pos, hmap,
          hasLocalMonomialization_of_monomial_mul_ne_zero hC βB hHB_mem hHB_0 (fun w _ ↦ ?_)⟩
        dsimp only [F]
        rw [chartBMap_pullback_eq i t.1 ε β b γ γ' v hγ'_add w]
        have hprod_βB : (∏ j : Fin (m + 1), (w j) ^ (βB j)) =
            (∏ j : Fin m, (w j.castSucc) ^ ((β + Finsupp.single i d) j)) *
              (w (Fin.last m)) ^ (β i) := by
          rw [Fin.prod_univ_castSucc]
          congr 1
          · refine Finset.prod_congr rfl fun j _ ↦ ?_
            simp only [βB, Finsupp.add_apply,
              Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective m),
              Finsupp.single_eq_of_ne (Fin.castSucc_ne_last j), add_zero]
          · simp only [βB, Finsupp.add_apply, Finsupp.single_eq_same,
              mapDomain_castSucc_last, zero_add]
        rw [hprod_βB]
        dsimp only [HB]
        rw [ht0, zero_add, mul_pow, pow_add]
        ring
      · -- At t ≠ 0: choose ε = min (1/2) (|t|/2), so t + ε * u ≠ 0 on unitCube (m + 1).
        let ε : ℝ := min (1 / 2) (|t.1| / 2)
        have hε_pos : 0 < ε := lt_min (by norm_num) (half_pos (abs_pos.mpr ht0))
        have hε_le_half : ε ≤ 1 / 2 := min_le_left _ _
        have hε_le_t : ε ≤ |t.1| / 2 := min_le_right _ _
        have hmap : IsQuasianalyticMap C (chartBMap i t.1 ε) :=
          isQuasianalyticMap_chartBMap hC i hε_pos (by linarith) (by
            have ht : |t.1| ≤ 1 := abs_le.mpr t.2
            nlinarith [abs_nonneg t.1])
        have hbase_map : IsQuasianalyticMap C (chartBBase i t.1 ε) :=
          ⟨fun k ↦ by simpa [chartBMap] using hmap.1 k.castSucc, fun w hw ↦
            Real.mem_unitCube_iff.mpr fun k ↦ by
              simpa [chartBMap] using Real.mem_unitCube_iff.mp (hmap.2 w hw) k.castSucc⟩
        let UB : (Fin (m + 1) → ℝ) → ℝ := fun w ↦
          ε ^ (β.degree + d) * (t.1 + ε * w (Fin.last m)) ^ (β i)
        have hUB_mem : UB ∈ C (m + 1) := hC.smul _
          (hC.pow (hC.add (hC.const _ t.1) (hC.smul ε (hC.proj (Fin.last m)))) (β i))
        have hUB_ne : ∀ w ∈ Real.unitCube (m + 1), UB w ≠ 0 := fun w hw ↦ by
          refine mul_ne_zero (pow_ne_zero _ (ne_of_gt hε_pos)) (pow_ne_zero _ fun h0 ↦ ?_)
          have hwl : |w (Fin.last m)| ≤ 1 :=
            abs_le.mpr (Real.mem_unitCube_iff.mp hw (Fin.last m))
          have hmul : |ε * w (Fin.last m)| ≤ |t.1| / 2 := by
            rw [abs_mul, abs_of_pos hε_pos]; nlinarith [abs_nonneg (w (Fin.last m))]
          have habs : |t.1| = |ε * w (Fin.last m)| := by
            have : t.1 = -(ε * w (Fin.last m)) := by linarith
            rw [this, abs_neg]
          have : 0 < |t.1| := abs_pos.mpr ht0
          linarith
        let HB : (Fin (m + 1) → ℝ) → ℝ := fun w ↦
          b (chartBMap i t.1 ε w) +
            ∑ k : Fin d, ε ^ ((γ' k).degree) *
              (∏ j : Fin m, (w j.castSucc) ^ (γ' k j)) *
              v k (chartBBase i t.1 ε w) * (t.1 + ε * w (Fin.last m)) ^ (γ k i)
        have hHB_mem : HB ∈ C (m + 1) := by
          refine hC.add (hmap.pullback hC hb) (hC.finset_sum Finset.univ fun k _ ↦ ?_)
          refine hC.mul (hC.mul (hC.mul (hC.const _ _) ?_) (hbase_map.pullback hC (hv k)))
            (hC.pow (hC.add (hC.const _ t.1) (hC.smul ε (hC.proj (Fin.last m)))) (γ k i))
          exact hC.finset_prod Finset.univ fun j _ ↦ hC.pow (hC.proj j.castSucc) (γ' k j)
        have hHB_mon : HasLocalMonomialization C
            (fun w ↦ (∏ j : Fin m, (w j.castSucc) ^ ((β + Finsupp.single i d) j)) * HB w) := by
          by_cases hα'0 : α' = 0
          · -- Chart B multiplicity bound (d ≥ 2) + outer IH for r < d.
            let c : Fin d → ℝ := fun k ↦ if γ' k = 0 then v k 0 else 0
            have hc_sub : c ⟨d - 1, by omega⟩ = 0 := by
              dsimp only [c]; split_ifs <;> [exact hv_sub; rfl]
            obtain ⟨r, hr_lt, hr_ne⟩ :=
              exists_deriv_ne_zero_of_const_vanish_linear hd hb0 c hc_sub t.1
            have hHB_der : ((Real.partialDeriv (Fin.last m))^[r] HB) 0 ≠ 0 := by
              have h0eq : (0 : Fin (m + 1) → ℝ) = Fin.snoc (0 : Fin m → ℝ) 0 := by
                ext j; refine Fin.lastCases ?_ (fun k ↦ ?_) j <;> simp
              rw [h0eq, iterate_partialDeriv_last_snoc]
              have hfib : (fun u : ℝ ↦ HB (Fin.snoc 0 u)) =
                  fun u : ℝ ↦ b 0 +
                    ∑ k : Fin d, c k * (t.1 + ε * u) ^ (d - (k : ℕ)) := by
                ext u
                dsimp only [HB]
                rw [chartBMap_snoc_zero, chartBBase_snoc_zero, Fin.snoc_last]
                congr 1
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                have hzp : (∏ j : Fin m,
                    (Fin.snoc (α := fun _ ↦ ℝ) (0 : Fin m → ℝ) u j.castSucc) ^ (γ' k j)) =
                    if γ' k = 0 then 1 else 0 := by
                  simpa [Fin.snoc_castSucc] using prod_zero_pow_eq_ite (γ' k)
                rw [hzp]
                dsimp only [c]
                split_ifs with h0
                · have hγi : γ k i = d - (k : ℕ) := by
                    have h1 := congrArg (fun f : Fin m →₀ ℕ ↦ f i) (hγ'_add k)
                    rw [h0] at h1
                    simpa using h1.symm
                  rw [h0, hγi, map_zero, pow_zero, one_mul, one_mul]
                · simp
              rw [hfib, iterate_deriv_comp_const_add_mul
                (fun s ↦ b 0 + ∑ k : Fin d, c k * s ^ (d - (k : ℕ))) t.1 ε r 0]
              simp only [mul_zero, add_zero]
              exact mul_ne_zero (pow_ne_zero r (ne_of_gt hε_pos)) hr_ne
            exact ih_d r hr_lt (β + Finsupp.single i d) HB hHB_mem hHB_der
          · -- α' ≠ 0: HB 0 = b 0 ≠ 0 immediately!
            have hHB_0 : HB 0 ≠ 0 := by
              dsimp only [HB]
              rw [chartBMap_zero]
              have hsum0 : ∑ k : Fin d, ε ^ (γ' k).degree *
                  (∏ j : Fin m, ((0 : Fin (m + 1) → ℝ) j.castSucc) ^ (γ' k j)) *
                  v k (chartBBase i t.1 ε 0) *
                  (t.1 + ε * (0 : Fin (m + 1) → ℝ) (Fin.last m)) ^ (γ k i) = 0 := by
                refine Finset.sum_eq_zero fun k _ ↦ ?_
                have hγ'ne : γ' k ≠ 0 := fun h0 ↦ by
                  have hle := hγ'_le k
                  rw [h0, le_zero_iff] at hle
                  have hklt := k.isLt
                  have hdsub : d - (k : ℕ) ≠ 0 := by omega
                  exact hα'0 ((smul_eq_zero.mp hle).resolve_left hdsub)
                have hzp : (∏ j : Fin m, (0 : ℝ) ^ (γ' k j)) = 0 := by
                  rw [prod_zero_pow_eq_ite]; simp [hγ'ne]
                simp only [Pi.zero_apply, hzp, mul_zero, zero_mul]
              rw [hsum0, add_zero]
              exact hb0
            refine hasLocalMonomialization_of_monomial_mul_ne_zero hC
              ((β + Finsupp.single i d).mapDomain Fin.castSucc) hHB_mem hHB_0 (fun w _ ↦ ?_)
            rw [prod_mapDomain_castSucc]
        refine ⟨ε, hε_pos, hmap, hasLocalMonomialization_of_eqOn (fun w _ ↦ ?_)
          (hasLocalMonomialization_mul_unit hC hHB_mon hUB_mem hUB_ne)⟩
        exact (chartBMap_pullback_eq i t.1 ε β b γ γ' v hγ'_add w).symm
    -- Assemble Charts A and B across compact [-1, 1].
    choose εA hεA_pos hεA_map hεA_mon using hChartA
    choose εB hεB_pos hεB_map hεB_mon using hChartB
    choose SA δA ΦA αA uA hδA_pos hΦA hcovA huA huA_ne hmonA using hεA_mon
    choose SB δB ΦB αB uB hδB_pos hΦB hcovB huB huB_ne hmonB using hεB_mon
    obtain ⟨FA, FB, ρ, hρ_pos, hAB_cov⟩ :=
      exists_chartAB_finite_cover i εA δA εB δB hεA_pos hδA_pos hεB_pos hδB_pos
    let eA : Fin FA.card ≃ {t // t ∈ FA} := FA.equivFin.symm
    let eB : Fin FB.card ≃ {t // t ∈ FB} := FB.equivFin.symm
    let ψAll : Fin (FA.card + FB.card) → (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) :=
      Fin.addCases (fun a ↦ chartAMap i (eA a).1.1 (εA (eA a).1))
        (fun b ↦ chartBMap i (eB b).1.1 (εB (eB b).1))
    let δAll : Fin (FA.card + FB.card) → ℝ :=
      Fin.addCases (fun a ↦ δA (eA a).1) (fun b ↦ δB (eB b).1)
    refine hasLocalMonomialization_of_finite_union hC ψAll ?_ δAll ?_ hρ_pos ?_
    · intro r
      refine Fin.addCases (motive := fun r ↦ IsQuasianalyticMap C (ψAll r))
        (fun a ↦ by simpa [ψAll] using hεA_map (eA a).1)
        (fun b ↦ by simpa [ψAll] using hεB_map (eB b).1) r
    · intro r
      refine Fin.addCases
        (motive := fun r ↦ ∃ (S : ℕ) (Φ : Fin S → (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ))
          (α : Fin S → (Fin (m + 1) →₀ ℕ)) (u : Fin S → (Fin (m + 1) → ℝ) → ℝ),
          (∀ l, IsQuasianalyticMap C (Φ l)) ∧
          Metric.ball (0 : Fin (m + 1) → ℝ) (δAll r) ⊆
            ⋃ l : Fin S, Φ l '' Real.unitCube (m + 1) ∧
          (∀ l, u l ∈ C (m + 1)) ∧ (∀ l, ∀ x ∈ Real.unitCube (m + 1), u l x ≠ 0) ∧
          (∀ l, ∀ x ∈ Real.unitCube (m + 1),
            F (ψAll r (Φ l x)) = (∏ j : Fin (m + 1), (x j) ^ (α l j)) * u l x))
        (fun a ↦ by
          refine ⟨SA (eA a).1, ΦA (eA a).1, αA (eA a).1, uA (eA a).1,
            hΦA (eA a).1, ?_, huA (eA a).1, huA_ne (eA a).1, ?_⟩
          · simpa [δAll] using hcovA (eA a).1
          · simpa [ψAll] using hmonA (eA a).1)
        (fun b ↦ by
          refine ⟨SB (eB b).1, ΦB (eB b).1, αB (eB b).1, uB (eB b).1,
            hΦB (eB b).1, ?_, huB (eB b).1, huB_ne (eB b).1, ?_⟩
          · simpa [δAll] using hcovB (eB b).1
          · simpa [ψAll] using hmonB (eB b).1) r
    · intro y hy
      rcases hAB_cov y hy with ⟨t, htFA, hyA⟩ | ⟨t, htFB, hyB⟩
      · refine Set.mem_iUnion.mpr ⟨Fin.castAdd FB.card (eA.symm ⟨t, htFA⟩), ?_⟩
        simpa [ψAll, δAll, eA.apply_symm_apply] using hyA
      · refine Set.mem_iUnion.mpr ⟨Fin.natAdd FA.card (eB.symm ⟨t, htFB⟩), ?_⟩
        simpa [ψAll, δAll, eB.apply_symm_apply] using hyB

end IsQuasianalyticClass

end Real
