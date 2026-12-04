module

public import PaperLib.Combinatorics.SimpleGraph.RibbonGraph.RootedMap.TutteEval

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Low-Genus Tutte Functional Equations for Rooted Orientable Maps

This module derives the six multi-marked Tutte functional equations needed to determine the
ordinary generating functions of rooted orientable maps in genera `0`, `1`, and `2` from the
combinatorial root-edge deletion recurrence `PaperLib.RootedMap.markedMapCount_succ`:

* `PaperLib.RootedMap.tutte_eq_0_1`: `(g = 0, S = ∅)` (planar 1-marked quadratic equation).
* `PaperLib.RootedMap.tutte_eq_0_2`: `(g = 0, S = {1})` (planar 2-marked linear equation).
* `PaperLib.RootedMap.tutte_eq_1_1`: `(g = 1, S = ∅)` (toroidal 1-marked equation).
* `PaperLib.RootedMap.tutte_eq_0_3`: `(g = 0, S = {1, 2})` (planar 3-marked equation).
* `PaperLib.RootedMap.tutte_eq_1_2`: `(g = 1, S = {1})` (toroidal 2-marked equation).
* `PaperLib.RootedMap.tutte_eq_2_1`: `(g = 2, S = ∅)` (genus-`2` 1-marked equation).

## References

* W. T. Tutte, "A Census of Planar Maps," *Canad. J. Math.* **15** (1963), 249–271,
  DOI: `10.4153/cjm-1963-029-x`.
* D. Arquès, "Relations fonctionnelles et dénombrement des cartes pointées sur le tore,"
  *J. Combin. Theory Ser. B* **43** (1987), no. 3, 253–274, DOI: `10.1016/0095-8956(87)90002-5`.
* E. A. Bender and E. R. Canfield, "The number of rooted maps on an orientable surface,"
  *J. Combin. Theory Ser. B* **53** (1991), no. 2, 293–299.
-/

public section

namespace PaperLib.RootedMap

open Finset
open scoped PowerSeries

/-! ### 1. Finite Polynomial Recurrence Helpers -/

section PolyHelpers

private lemma swap23 {M : Type*} [AddCommMonoid M] (n : ℕ) (F : ℕ → ℕ → ℕ → M) :
    ∑ d₀ ∈ Finset.range (2 * (n + 1) + 1), ∑ d₁ ∈ Finset.range (2 * (n + 1) + 1),
        ∑ n₁ ∈ Finset.range (n + 1), F d₀ d₁ n₁ =
      ∑ n₁ ∈ Finset.range (n + 1), ∑ d₁ ∈ Finset.range (2 * (n + 1) + 1),
        ∑ d₀ ∈ Finset.range (2 * (n + 1) + 1), F d₀ d₁ n₁ := by
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext d₁; rw [Finset.sum_comm]
  exact Finset.sum_comm

private lemma swap34 {M : Type*} [AddCommMonoid M] (n : ℕ) (F : ℕ → ℕ → ℕ → ℕ → M) :
    ∑ d₀ ∈ Finset.range (2 * (n + 1) + 1), ∑ d₁ ∈ Finset.range (2 * (n + 1) + 1),
        ∑ d₂ ∈ Finset.range (2 * (n + 1) + 1), ∑ n₁ ∈ Finset.range (n + 1), F d₀ d₁ d₂ n₁ =
      ∑ n₁ ∈ Finset.range (n + 1), ∑ d₁ ∈ Finset.range (2 * (n + 1) + 1),
        ∑ d₂ ∈ Finset.range (2 * (n + 1) + 1), ∑ d₀ ∈ Finset.range (2 * (n + 1) + 1),
          F d₀ d₁ d₂ n₁ := by
  calc
    _ = ∑ d₀ ∈ Finset.range (2 * (n + 1) + 1), ∑ n₁ ∈ Finset.range (n + 1),
          ∑ d₁ ∈ Finset.range (2 * (n + 1) + 1), ∑ d₂ ∈ Finset.range (2 * (n + 1) + 1),
            F d₀ d₁ d₂ n₁ := by
        refine Finset.sum_congr rfl fun d₀ _ ↦ ?_
        conv_lhs => arg 2; ext d₁; rw [Finset.sum_comm]
        exact Finset.sum_comm
    _ = ∑ n₁ ∈ Finset.range (n + 1), ∑ d₀ ∈ Finset.range (2 * (n + 1) + 1),
          ∑ d₁ ∈ Finset.range (2 * (n + 1) + 1), ∑ d₂ ∈ Finset.range (2 * (n + 1) + 1),
            F d₀ d₁ d₂ n₁ := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun n₁ _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d₁ _ ↦ Finset.sum_comm

variable {A : Type*} [CommRing A] [Algebra ℚ A]

private lemma qC_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ) :
    (qC (∑ i ∈ s, f i) : A⟦X⟧) = ∑ i ∈ s, qC (f i) := by
  simp

private lemma poly_term1 {n n₁ : ℕ} (hn₁ : n₁ ≤ n) (f g : ℕ → ℚ)
    (hf : ∀ a, 2 * n₁ < a → f a = 0) (hg : ∀ b, 2 * (n - n₁) < b → g b = 0) (y : A⟦X⟧) :
    ∑ d₀ ∈ Finset.range (2 * (n + 1) + 1),
        qC (if 2 ≤ d₀ then ∑ a ∈ Finset.range (d₀ - 1), f a * g (d₀ - 2 - a) else 0) * y ^ d₀ =
      y ^ 2 * (∑ a ∈ Finset.range (2 * n₁ + 1), qC (f a) * y ^ a) *
        (∑ b ∈ Finset.range (2 * (n - n₁) + 1), qC (g b) * y ^ b) := by
  have hL :
      ∑ d₀ ∈ Finset.range (2 * (n + 1) + 1),
          qC (if 2 ≤ d₀ then ∑ a ∈ Finset.range (d₀ - 1), f a * g (d₀ - 2 - a) else 0) * y ^ d₀ =
        ∑ s ∈ Finset.range (2 * n + 1), ∑ a ∈ Finset.range (s + 1),
          (qC (f a) * qC (g (s - a))) * (y ^ 2 * y ^ a * y ^ (s - a)) := by
    rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 by omega,
      Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [show ¬(2 ≤ 0) by omega, show ¬(2 ≤ 1) by omega, ↓reduceIte, qC_zero, zero_mul,
      add_zero]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have h2 : 2 ≤ s + 1 + 1 := by omega
    simp only [h2, ↓reduceIte, show s + 1 + 1 - 1 = s + 1 by omega,
      show s + 1 + 1 - 2 = s by omega, qC_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have ha_le : a ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    rw [qC_mul, show s + 1 + 1 = 2 + a + (s - a) by omega, pow_add, pow_add]
  rw [hL]
  have hR :
      y ^ 2 * (∑ a ∈ Finset.range (2 * n₁ + 1), qC (f a) * y ^ a) *
          (∑ b ∈ Finset.range (2 * (n - n₁) + 1), qC (g b) * y ^ b) =
        ∑ a ∈ Finset.range (2 * n₁ + 1), ∑ b ∈ Finset.range (2 * (n - n₁) + 1),
          (qC (f a) * qC (g b)) * (y ^ 2 * y ^ a * y ^ b) := by
    conv_lhs => arg 1; rw [Finset.mul_sum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hR, Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij_ne_zero (fun p _ _ ↦ (⟨p.2, p.1 - p.2⟩ : (_ : ℕ) × ℕ)) ?_ ?_ ?_ ?_
  · intro p hp hnz
    simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
    have ha : p.2 ≤ 2 * n₁ := by
      by_contra hgt; push Not at hgt
      exact hnz (by simp [hf p.2 hgt])
    have hb : p.1 - p.2 ≤ 2 * (n - n₁) := by
      by_contra hgt; push Not at hgt
      exact hnz (by simp [hg (p.1 - p.2) hgt])
    omega
  · intro p₁ hp₁ _ p₂ hp₂ _ heq
    simp only [Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
    have h2 : p₁.2 = p₂.2 := congrArg Sigma.fst heq
    have hsub' : p₁.1 - p₁.2 = p₂.1 - p₂.2 := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
    exact Sigma.ext (by omega) (by rw [h2])
  · intro q hq hnz
    simp only [Finset.mem_sigma, Finset.mem_range] at hq
    refine ⟨⟨q.1 + q.2, q.1⟩, ?_, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range]; omega
    · simpa using hnz
    · exact Sigma.ext rfl (by simp)
  · intro _ _ _; rfl

private lemma poly_term2 {n : ℕ} (h : ℕ → ℕ → ℚ)
    (hh : ∀ a b, 2 * n < a + b → h a b = 0) (y : A⟦X⟧) :
    ∑ d₀ ∈ Finset.range (2 * (n + 1) + 1),
        qC (if 2 ≤ d₀ then ∑ a ∈ Finset.range (d₀ - 1), h a (d₀ - 2 - a) else 0) * y ^ d₀ =
      y ^ 2 * ∑ a ∈ Finset.range (2 * n + 1), ∑ b ∈ Finset.range (2 * n + 1),
        qC (h a b) * y ^ a * y ^ b := by
  rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 by omega,
    Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [show ¬(2 ≤ 0) by omega, show ¬(2 ≤ 1) by omega, ↓reduceIte, qC_zero, zero_mul,
    add_zero]
  have hL :
      ∑ s ∈ Finset.range (2 * n + 1),
          qC (if 2 ≤ s + 1 + 1 then ∑ a ∈ Finset.range (s + 1 + 1 - 1),
            h a (s + 1 + 1 - 2 - a) else 0) * y ^ (s + 1 + 1) =
        ∑ p ∈ (Finset.range (2 * n + 1)).sigma (fun s ↦ Finset.range (s + 1)),
          y ^ 2 * (qC (h p.2 (p.1 - p.2)) * y ^ p.2 * y ^ (p.1 - p.2)) := by
    rw [show ∑ p ∈ (Finset.range (2 * n + 1)).sigma (fun s ↦ Finset.range (s + 1)),
        y ^ 2 * (qC (h p.2 (p.1 - p.2)) * y ^ p.2 * y ^ (p.1 - p.2)) =
        ∑ s ∈ Finset.range (2 * n + 1), ∑ a ∈ Finset.range (s + 1),
          y ^ 2 * (qC (h a (s - a)) * y ^ a * y ^ (s - a)) from
      (Finset.sum_sigma' (Finset.range (2 * n + 1)) (fun s ↦ Finset.range (s + 1))
        (fun s a ↦ y ^ 2 * (qC (h a (s - a)) * y ^ a * y ^ (s - a)))).symm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have h2 : 2 ≤ s + 1 + 1 := by omega
    simp only [h2, ↓reduceIte, show s + 1 + 1 - 1 = s + 1 by omega,
      show s + 1 + 1 - 2 = s by omega, qC_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have ha_le : a ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    rw [show s + 1 + 1 = 2 + a + (s - a) by omega, pow_add, pow_add]
    ring
  rw [hL, Finset.mul_sum]
  conv_rhs => arg 2; ext a; rw [Finset.mul_sum]
  rw [Finset.sum_sigma']
  refine Finset.sum_bij_ne_zero (fun p _ _ ↦ (⟨p.2, p.1 - p.2⟩ : (_ : ℕ) × ℕ)) ?_ ?_ ?_ ?_
  · intro p hp _
    simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢; omega
  · intro p₁ hp₁ _ p₂ hp₂ _ heq
    simp only [Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
    have h2 : p₁.2 = p₂.2 := congrArg Sigma.fst heq
    have hsub' : p₁.1 - p₁.2 = p₂.1 - p₂.2 := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
    exact Sigma.ext (by omega) (by rw [h2])
  · intro q hq hnz
    simp only [Finset.mem_sigma, Finset.mem_range] at hq
    have hsum : q.1 + q.2 ≤ 2 * n := by
      by_contra hgt; push Not at hgt
      exact hnz (by simp [hh q.1 q.2 hgt])
    refine ⟨⟨q.1 + q.2, q.1⟩, ?_, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range]; omega
    · simpa using hnz
    · exact Sigma.ext rfl (by simp)
  · intro _ _ _; rfl

private lemma poly_term3 (n : ℕ) (f : ℕ → ℚ) (y : A⟦X⟧) :
    (y - 1) * ∑ d₀ ∈ Finset.range (2 * (n + 1) + 1),
        qC (if 1 ≤ d₀ then ∑ m ∈ Finset.Ico (d₀ - 1) (2 * n + 1), f m else 0) * y ^ d₀ =
      y ^ 2 * (∑ m ∈ Finset.range (2 * n + 1), qC (f m) * y ^ m) -
        y * (∑ m ∈ Finset.range (2 * n + 1), qC (f m)) := by
  rw [show 2 * (n + 1) + 1 = (2 * n + 2) + 1 by omega, Finset.sum_range_succ']
  simp only [show ¬(1 ≤ 0) by omega, ↓reduceIte, qC_zero, zero_mul, add_zero]
  have hswap :
      ∑ k ∈ Finset.range (2 * n + 2),
          qC (if 1 ≤ k + 1 then ∑ m ∈ Finset.Ico (k + 1 - 1) (2 * n + 1), f m else 0) *
            y ^ (k + 1) =
        ∑ m ∈ Finset.range (2 * n + 1),
          qC (f m) * ∑ k ∈ Finset.range (m + 1), y ^ (k + 1) := by
    have h1 : ∀ k ∈ Finset.range (2 * n + 2),
        qC (if 1 ≤ k + 1 then ∑ m ∈ Finset.Ico (k + 1 - 1) (2 * n + 1), f m else 0) *
          y ^ (k + 1) =
        ∑ m ∈ Finset.Ico k (2 * n + 1), qC (f m) * y ^ (k + 1) := by
      intro k _
      have hge : 1 ≤ k + 1 := by omega
      simp only [hge, ↓reduceIte, Nat.add_sub_cancel, qC_sum, Finset.sum_mul]
    rw [Finset.sum_congr rfl h1]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ ↦ (⟨p.2, p.1⟩ : (_ : ℕ) × ℕ)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hp ⊢; omega
    · intro p₁ _ p₂ _ heq
      have h1' : p₁.2 = p₂.2 := congrArg Sigma.fst heq
      have h2' : p₁.1 = p₂.1 := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
      exact Sigma.ext h2' (by rw [h1'])
    · intro q hq
      simp only [Finset.mem_sigma, Finset.mem_range] at hq
      exact ⟨⟨q.2, q.1⟩, by simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico]; omega,
        Sigma.ext rfl HEq.rfl⟩
    · intro _ _; rfl
  have hgeom : ∀ m : ℕ, (y - 1) * ∑ k ∈ Finset.range (m + 1), y ^ (k + 1) = y ^ 2 * y ^ m - y := by
    intro m
    induction m with
    | zero => simp; ring
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ y (m + 1), pow_succ y m]
      ring
  rw [hswap, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  calc
    (y - 1) * (qC (f m) * ∑ k ∈ Finset.range (m + 1), y ^ (k + 1))
      = qC (f m) * ((y - 1) * ∑ k ∈ Finset.range (m + 1), y ^ (k + 1)) := by ring
    _ = qC (f m) * (y ^ 2 * y ^ m - y) := by rw [hgeom m]
    _ = y ^ 2 * (qC (f m) * y ^ m) - y * qC (f m) := by ring

private lemma poly_term4 {n : ℕ} (f : ℕ → ℚ) (hf : ∀ m, 2 * n < m → f m = 0)
    (y₀ y₁ : A⟦X⟧) :
    ∑ d₀ ∈ Finset.range (2 * (n + 1) + 1), ∑ d₁ ∈ Finset.range (2 * (n + 1) + 1),
        qC (if 1 ≤ d₀ then (d₁ : ℚ) * f (d₀ + d₁ - 2) else 0) * y₀ ^ d₀ * y₁ ^ d₁ =
      ∑ m ∈ Finset.range (2 * n + 1), qC (f m) * splitKernel m y₀ y₁ := by
  simp_rw [splitKernel_def, Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij_ne_zero (fun p _ _ ↦ (⟨p.1 + p.2 - 2, p.2⟩ : (_ : ℕ) × ℕ)) ?_ ?_ ?_ ?_
  · intro p hp hnz
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hp ⊢
    have hd0 : 1 ≤ p.1 := by by_contra hlt; exact hnz (by simp [hlt])
    have hd1 : 1 ≤ p.2 := by
      by_contra hlt
      exact hnz (by simp [show p.2 = 0 by omega])
    have hm : p.1 + p.2 - 2 ≤ 2 * n := by
      by_contra hgt; push Not at hgt; exact hnz (by simp [hd0, hf _ hgt])
    omega
  · intro p₁ _ hnz₁ p₂ _ hnz₂ heq
    have hd0₁ : 1 ≤ p₁.1 := by by_contra hlt; exact hnz₁ (by simp [hlt])
    have hd0₂ : 1 ≤ p₂.1 := by by_contra hlt; exact hnz₂ (by simp [hlt])
    have hd1₁ : 1 ≤ p₁.2 := by
      by_contra hlt
      exact hnz₁ (by simp [show p₁.2 = 0 by omega])
    have hd1₂ : 1 ≤ p₂.2 := by
      by_contra hlt
      exact hnz₂ (by simp [show p₂.2 = 0 by omega])
    have hm : p₁.1 + p₁.2 - 2 = p₂.1 + p₂.2 - 2 := congrArg Sigma.fst heq
    have hk : p₁.2 = p₂.2 := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
    exact Sigma.ext (by omega) (by rw [hk])
  · intro q hq hnz
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hq
    refine ⟨⟨q.1 + 2 - q.2, q.2⟩, ?_, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range]; omega
    · have h1 : 1 ≤ q.1 + 2 - q.2 := by omega
      have h2 : q.1 + 2 - q.2 + q.2 - 2 = q.1 := by omega
      simp only [h1, ↓reduceIte, h2, qC_mul, qC_nat]
      intro hz
      exact hnz (by
        rw [show qC (f q.1) * ((q.2 : A⟦X⟧) * y₀ ^ (q.1 + 2 - q.2) * y₁ ^ q.2) =
          (q.2 : A⟦X⟧) * qC (f q.1) * y₀ ^ (q.1 + 2 - q.2) * y₁ ^ q.2 by ring]
        exact hz)
    · exact Sigma.ext (by simp only; omega) HEq.rfl
  · intro p _ hnz
    have hd0 : 1 ≤ p.1 := by by_contra hlt; exact hnz (by simp [hlt])
    have hd1 : 1 ≤ p.2 := by
      by_contra hlt
      exact hnz (by simp [show p.2 = 0 by omega])
    have hexp : p.1 + p.2 - 2 + 2 - p.2 = p.1 := by omega
    simp only [hd0, ↓reduceIte, hexp, qC_mul, qC_nat]
    ring

/-! #### Reusable Bridge and Unmarked-Split Helpers -/

omit [Algebra ℚ A] in
private lemma reflect_mul_sum {n : ℕ} (c : A⟦X⟧) (f g : ℕ → A⟦X⟧)
    (h : ∀ n₁ ≤ n, f n₁ = c * g (n - n₁)) :
    ∑ n₁ ∈ Finset.range (n + 1), f n₁ = c * ∑ n₁ ∈ Finset.range (n + 1), g n₁ := by
  rw [← Finset.sum_range_reflect g (n + 1), Finset.mul_sum]
  refine Finset.sum_congr rfl fun n₁ hn₁ ↦ ?_
  have hle : n₁ ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn₁)
  rw [show n + 1 - 1 - n₁ = n - n₁ by omega]
  exact h n₁ hle

private lemma bridge_11_sum (g₁ g₂ n : ℕ) (y : A⟦X⟧) :
    ∑ d₀ ∈ Finset.range (2 * (n + 1) + 1), ∑ n₁ ∈ Finset.range (n + 1),
        qC (if 2 ≤ d₀ then ∑ a ∈ Finset.range (d₀ - 1),
          c1 g₁ n₁ a * c1 g₂ (n - n₁) (d₀ - 2 - a) else 0) * y ^ d₀ =
      y ^ 2 * ∑ n₁ ∈ Finset.range (n + 1), poly1 g₁ n₁ y * poly1 g₂ (n - n₁) y := by
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n₁ hn₁ ↦ ?_
  have hle : n₁ ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn₁)
  rw [poly_term1 hle (c1 g₁ n₁) (c1 g₂ (n - n₁))
    (fun a ha ↦ markedMapCount_eq_zero_of_gt g₁ n₁ ∅ ha _)
    (fun b hb ↦ markedMapCount_eq_zero_of_gt g₂ (n - n₁) ∅ hb _) y, poly1_def, poly1_def]
  ring

private lemma bridge_11_rev (g₁ g₂ n : ℕ) (y : A⟦X⟧) :
    ∑ d₀ ∈ Finset.range (2 * (n + 1) + 1), ∑ n₁ ∈ Finset.range (n + 1),
        qC (if 2 ≤ d₀ then ∑ a ∈ Finset.range (d₀ - 1),
          c1 g₂ n₁ a * c1 g₁ (n - n₁) (d₀ - 2 - a) else 0) * y ^ d₀ =
      y ^ 2 * ∑ n₁ ∈ Finset.range (n + 1), poly1 g₁ n₁ y * poly1 g₂ (n - n₁) y := by
  rw [bridge_11_sum, ← Finset.sum_range_reflect (fun n₁ ↦ poly1 g₁ n₁ y * poly1 g₂ (n - n₁) y)]
  congr 1
  refine Finset.sum_congr rfl fun n₁ hn₁ ↦ ?_
  have hle : n₁ ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn₁)
  rw [show n + 1 - 1 - n₁ = n - n₁ by omega, show n - (n - n₁) = n₁ by omega, mul_comm]

private lemma bridge_12_sum (g₁ g₂ n : ℕ) (y₀ y₁ : A⟦X⟧) :
    ∑ d₀ ∈ Finset.range (2 * (n + 1) + 1), ∑ d₁ ∈ Finset.range (2 * (n + 1) + 1),
        ∑ n₁ ∈ Finset.range (n + 1),
          qC (if 2 ≤ d₀ then ∑ a ∈ Finset.range (d₀ - 1),
            c1 g₁ n₁ a * c2 g₂ (n - n₁) (d₀ - 2 - a) d₁ else 0) * y₀ ^ d₀ * y₁ ^ d₁ =
      y₀ ^ 2 * ∑ n₁ ∈ Finset.range (n + 1), poly1 g₁ n₁ y₀ * poly2 g₂ (n - n₁) y₀ y₁ := by
  rw [swap23, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n₁ hn₁ ↦ ?_
  have hle : n₁ ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn₁)
  simp_rw [← Finset.sum_mul]
  rw [← Finset.sum_subset (Finset.range_mono (by omega : 2 * (n - n₁) + 1 ≤ 2 * (n + 1) + 1))]
  · have h1 : ∀ d₁ ∈ Finset.range (2 * (n - n₁) + 1),
        (∑ d₀ ∈ Finset.range (2 * (n + 1) + 1),
          qC (if 2 ≤ d₀ then ∑ a ∈ Finset.range (d₀ - 1),
            c1 g₁ n₁ a * c2 g₂ (n - n₁) (d₀ - 2 - a) d₁ else 0) * y₀ ^ d₀) * y₁ ^ d₁ =
        y₀ ^ 2 * poly1 g₁ n₁ y₀ *
          (∑ b ∈ Finset.range (2 * (n - n₁) + 1), qC (c2 g₂ (n - n₁) b d₁) * y₀ ^ b) * y₁ ^ d₁ := by
      intro d₁ _
      rw [poly_term1 hle (c1 g₁ n₁) (fun b ↦ c2 g₂ (n - n₁) b d₁)
        (fun a ha ↦ markedMapCount_eq_zero_of_gt g₁ n₁ ∅ ha _)
        (fun b hb ↦ markedMapCount_eq_zero_of_gt g₂ (n - n₁) {1} hb _) y₀, poly1_def]
    rw [Finset.sum_congr rfl h1, poly2_def]
    rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
    rw [← Finset.sum_mul]
    ring
  · intro d₁ _ hd₁_not
    have hgt : 2 * (n - n₁) < d₁ := by simp only [Finset.mem_range] at hd₁_not; omega
    have hz : ∀ b, c2 g₂ (n - n₁) b d₁ = 0 := fun b ↦
      markedMapCount_eq_zero_of_mem_gt g₂ (n - n₁) (Finset.mem_singleton_self 1) b hgt
    simp [hz]

private lemma bridge_21_sum (g₁ g₂ n : ℕ) (y₀ y₁ : A⟦X⟧) :
    ∑ d₀ ∈ Finset.range (2 * (n + 1) + 1), ∑ d₁ ∈ Finset.range (2 * (n + 1) + 1),
        ∑ n₁ ∈ Finset.range (n + 1),
          qC (if 2 ≤ d₀ then ∑ a ∈ Finset.range (d₀ - 1),
            c2 g₂ n₁ a d₁ * c1 g₁ (n - n₁) (d₀ - 2 - a) else 0) * y₀ ^ d₀ * y₁ ^ d₁ =
      y₀ ^ 2 * ∑ n₁ ∈ Finset.range (n + 1), poly1 g₁ n₁ y₀ * poly2 g₂ (n - n₁) y₀ y₁ := by
  rw [swap23]
  refine reflect_mul_sum (y₀ ^ 2) _ (fun n₁ ↦ poly1 g₁ n₁ y₀ * poly2 g₂ (n - n₁) y₀ y₁)
    fun n₁ hle ↦ ?_
  rw [show n - (n - n₁) = n₁ by omega]
  simp_rw [← Finset.sum_mul]
  rw [← Finset.sum_subset (Finset.range_mono (by omega : 2 * n₁ + 1 ≤ 2 * (n + 1) + 1))]
  · have h1 : ∀ d₁ ∈ Finset.range (2 * n₁ + 1),
        (∑ d₀ ∈ Finset.range (2 * (n + 1) + 1),
          qC (if 2 ≤ d₀ then ∑ a ∈ Finset.range (d₀ - 1),
            c2 g₂ n₁ a d₁ * c1 g₁ (n - n₁) (d₀ - 2 - a) else 0) * y₀ ^ d₀) * y₁ ^ d₁ =
        y₀ ^ 2 * (∑ a ∈ Finset.range (2 * n₁ + 1), qC (c2 g₂ n₁ a d₁) * y₀ ^ a) *
          poly1 g₁ (n - n₁) y₀ * y₁ ^ d₁ := by
      intro d₁ _
      rw [poly_term1 hle (fun a ↦ c2 g₂ n₁ a d₁) (c1 g₁ (n - n₁))
        (fun a ha ↦ markedMapCount_eq_zero_of_gt g₂ n₁ {1} ha _)
        (fun b hb ↦ markedMapCount_eq_zero_of_gt g₁ (n - n₁) ∅ hb _) y₀, poly1_def]
    rw [Finset.sum_congr rfl h1, poly2_def]
    rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
    rw [← Finset.sum_mul]
    ring
  · intro d₁ _ hd₁_not
    have hgt : 2 * n₁ < d₁ := by simp only [Finset.mem_range] at hd₁_not; omega
    have hz : ∀ a, c2 g₂ n₁ a d₁ = 0 := fun a ↦
      markedMapCount_eq_zero_of_mem_gt g₂ n₁ (Finset.mem_singleton_self 1) a hgt
    simp [hz]

private lemma unmarked_2_sum (g n : ℕ) (y₀ y₁ : A⟦X⟧) :
    (y₀ - 1) * ∑ d₀ ∈ Finset.range (2 * (n + 1) + 1), ∑ d₁ ∈ Finset.range (2 * (n + 1) + 1),
        qC (if 1 ≤ d₀ then ∑ m ∈ Finset.Ico (d₀ - 1) (2 * n + 1), c2 g n m d₁ else 0) *
          y₀ ^ d₀ * y₁ ^ d₁ =
      y₀ ^ 2 * poly2 g n y₀ y₁ - y₀ * poly2 g n 1 y₁ := by
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul]
  rw [Finset.mul_sum,
    ← Finset.sum_subset (Finset.range_mono (by omega : 2 * n + 1 ≤ 2 * (n + 1) + 1))]
  · have hterm : ∀ d₁ ∈ Finset.range (2 * n + 1),
        (y₀ - 1) * ((∑ d₀ ∈ Finset.range (2 * (n + 1) + 1),
          qC (if 1 ≤ d₀ then ∑ m ∈ Finset.Ico (d₀ - 1) (2 * n + 1), c2 g n m d₁ else 0) *
            y₀ ^ d₀) * y₁ ^ d₁) =
        y₀ ^ 2 * (∑ m ∈ Finset.range (2 * n + 1), qC (c2 g n m d₁) * y₀ ^ m * y₁ ^ d₁) -
          y₀ * (∑ m ∈ Finset.range (2 * n + 1), qC (c2 g n m d₁) * 1 ^ m * y₁ ^ d₁) := by
      intro d₁ _
      rw [← mul_assoc, poly_term3 n (fun m ↦ c2 g n m d₁) y₀]
      simp only [one_pow, mul_one, ← Finset.sum_mul]
      ring
    simp_rw [poly2_def]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hcomm : ∀ u : A⟦X⟧,
        ∑ d₁ ∈ Finset.range (2 * n + 1), ∑ m ∈ Finset.range (2 * n + 1),
          qC (c2 g n m d₁) * u ^ m * y₁ ^ d₁ =
        ∑ m ∈ Finset.range (2 * n + 1), ∑ d₁ ∈ Finset.range (2 * n + 1),
          qC (c2 g n m d₁) * u ^ m * y₁ ^ d₁ := fun _ ↦ Finset.sum_comm
    rw [hcomm y₀, hcomm 1]
  · intro d₁ _ hd₁_not
    have hgt : 2 * n < d₁ := by simp only [Finset.mem_range] at hd₁_not; omega
    have hz : ∀ m, c2 g n m d₁ = 0 := fun m ↦
      markedMapCount_eq_zero_of_mem_gt g n (Finset.mem_singleton_self 1) m hgt
    simp [hz]

end PolyHelpers

/-! ### 2. The Six Low-Genus Tutte Functional Equations -/

section FunctionalEquations

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- **Equation 1 (`g = 0, S = ∅`)**: planar 1-marked Tutte quadratic functional equation. -/
theorem tutte_eq_0_1 {x : A⟦X⟧} (hx : PowerSeries.constantCoeff x = 0) (y : A⟦X⟧) :
    x * y ^ 2 * (y - 1) * mapSeries1 0 x y ^ 2 +
      (x * y ^ 2 - y + 1) * mapSeries1 0 x y +
      (y - 1 - x * y * mapSeries1 0 x 1) = 0 := by
  have hshift : (y - 1) * mapSeries1 0 x y =
      (y - 1) * 1 + x * evalAtX x (fun n ↦ (y - 1) * poly1 0 (n + 1) y) := by
    rw [mapSeries1_def, evalAtX_shift hx, poly1_zero, ite_eq_left_iff.mpr (by simp), mul_add,
      show (y - 1) * (x * evalAtX x (fun n ↦ poly1 0 (n + 1) y)) =
        x * ((y - 1) * evalAtX x (fun n ↦ poly1 0 (n + 1) y)) by ring,
      ← evalAtX_mul_left hx]
  have hstep : ∀ n : ℕ, (y - 1) * poly1 0 (n + 1) y =
      (y - 1) * (y ^ 2 * ∑ n₁ ∈ Finset.range (n + 1), poly1 0 n₁ y * poly1 0 (n - n₁) y) +
        (y ^ 2 * poly1 0 n y - y * poly1 0 n 1) := by
    intro n
    simp_rw [poly1_def]
    have hrec : ∀ d₀ ∈ Finset.range (2 * (n + 1) + 1),
        qC (c1 0 (n + 1) d₀) * y ^ d₀ =
          (∑ n₁ ∈ Finset.range (n + 1),
            qC (if 2 ≤ d₀ then ∑ a ∈ Finset.range (d₀ - 1),
              c1 0 n₁ a * c1 0 (n - n₁) (d₀ - 2 - a) else 0) * y ^ d₀) +
          qC (if 1 ≤ d₀ then ∑ m ∈ Finset.Ico (d₀ - 1) (2 * n + 1), c1 0 n m else 0) * y ^ d₀ := by
      intro d₀ _
      have hr := markedMapCount_succ 0 n ∅ d₀ (fun _ ↦ 0) (j₀ := 1) (by simp)
      have hr1 : Finset.range (0 + 1) = {0} := by decide
      simp only [hr1, Finset.sum_singleton, Nat.sub_zero, Finset.powerset_empty,
        Finset.empty_sdiff, show ¬(1 ≤ 0) by omega, false_and, ↓reduceIte, add_zero,
        Finset.sum_empty, ite_self] at hr
      change qC (markedMapCount 0 (n + 1) ∅ d₀ (fun _ ↦ 0)) * y ^ d₀ = _
      rw [hr, qC_add, add_mul]
      congr 1
      split_ifs with hd
      · simp only [qC_sum, Finset.sum_mul]; rfl
      · simp
    rw [Finset.sum_congr rfl hrec, Finset.sum_add_distrib, mul_add, bridge_11_sum]
    congr 1
    simpa only [one_pow, mul_one] using poly_term3 n (c1 0 n) y
  have heq : (y - 1) * mapSeries1 0 x y =
      (y - 1) + x * y ^ 2 * (y - 1) * mapSeries1 0 x y ^ 2 +
        x * (y ^ 2 * mapSeries1 0 x y - y * mapSeries1 0 x 1) := by
    rw [hshift, evalAtX_congr x hstep, evalAtX_add, evalAtX_sub,
      evalAtX_mul_left hx, evalAtX_mul_left hx, evalAtX_mul_left hx, evalAtX_mul_left hx,
      evalAtX_cauchy hx (fun n ↦ poly1 0 n y) (fun n ↦ poly1 0 n y)]
    change (y - 1) * 1 + x * ((y - 1) * (y ^ 2 * (mapSeries1 0 x y * mapSeries1 0 x y)) +
      (y ^ 2 * mapSeries1 0 x y - y * mapSeries1 0 x 1)) = _
    ring
  calc
    x * y ^ 2 * (y - 1) * mapSeries1 0 x y ^ 2 +
        (x * y ^ 2 - y + 1) * mapSeries1 0 x y + (y - 1 - x * y * mapSeries1 0 x 1)
      = ((y - 1) + x * y ^ 2 * (y - 1) * mapSeries1 0 x y ^ 2 +
          x * (y ^ 2 * mapSeries1 0 x y - y * mapSeries1 0 x 1)) -
        (y - 1) * mapSeries1 0 x y := by ring
    _ = 0 := by rw [← heq, sub_self]

/-- **Equation 2 (`g = 0, S = {1}`)**: planar 2-marked Tutte functional equation. -/
theorem tutte_eq_0_2 {x : A⟦X⟧} (hx : PowerSeries.constantCoeff x = 0) (y₀ y₁ : A⟦X⟧) :
    (2 * x * y₀ ^ 2 * (y₀ - 1) * mapSeries1 0 x y₀ + (x * y₀ ^ 2 - y₀ + 1)) *
        mapSeries2 0 x y₀ y₁ =
      x * y₀ * mapSeries2 0 x 1 y₁ -
        x * (y₀ - 1) * splitSeries (fun n m ↦ qC (c1 0 n m)) x y₀ y₁ := by
  have hshift : (y₀ - 1) * mapSeries2 0 x y₀ y₁ =
      x * evalAtX x (fun n ↦ (y₀ - 1) * poly2 0 (n + 1) y₀ y₁) := by
    rw [mapSeries2_def, evalAtX_shift hx, poly2_zero, zero_add,
      show (y₀ - 1) * (x * evalAtX x (fun n ↦ poly2 0 (n + 1) y₀ y₁)) =
        x * ((y₀ - 1) * evalAtX x (fun n ↦ poly2 0 (n + 1) y₀ y₁)) by ring,
      ← evalAtX_mul_left hx]
  have hstep : ∀ n : ℕ, (y₀ - 1) * poly2 0 (n + 1) y₀ y₁ =
      (y₀ - 1) * (2 * y₀ ^ 2 * ∑ n₁ ∈ Finset.range (n + 1),
        poly1 0 n₁ y₀ * poly2 0 (n - n₁) y₀ y₁) +
      (y₀ ^ 2 * poly2 0 n y₀ y₁ - y₀ * poly2 0 n 1 y₁) +
      (y₀ - 1) * ∑ m ∈ Finset.range (2 * n + 1), qC (c1 0 n m) * splitKernel m y₀ y₁ := by
    intro n
    have hpow : ({1} : Finset ℕ).powerset = {∅, {1}} := by decide
    have hrec : ∀ d₀ d₁,
        qC (c2 0 (n + 1) d₀ d₁) * y₀ ^ d₀ * y₁ ^ d₁ =
          (∑ n₁ ∈ Finset.range (n + 1),
            qC (if 2 ≤ d₀ then ∑ a ∈ Finset.range (d₀ - 1),
              c1 0 n₁ a * c2 0 (n - n₁) (d₀ - 2 - a) d₁ else 0) * y₀ ^ d₀ * y₁ ^ d₁) +
          (∑ n₁ ∈ Finset.range (n + 1),
            qC (if 2 ≤ d₀ then ∑ a ∈ Finset.range (d₀ - 1),
              c2 0 n₁ a d₁ * c1 0 (n - n₁) (d₀ - 2 - a) else 0) * y₀ ^ d₀ * y₁ ^ d₁) +
          qC (if 1 ≤ d₀ then ∑ m ∈ Finset.Ico (d₀ - 1) (2 * n + 1), c2 0 n m d₁ else 0) *
            y₀ ^ d₀ * y₁ ^ d₁ +
          qC (if 1 ≤ d₀ then (d₁ : ℚ) * c1 0 n (d₀ + d₁ - 2) else 0) * y₀ ^ d₀ * y₁ ^ d₁ := by
      intro d₀ d₁
      have hr := markedMapCount_succ 0 n {1} d₀ (fun _ ↦ d₁) (j₀ := 2) (by decide)
      have hr1 : Finset.range (0 + 1) = {0} := by decide
      simp only [hr1, Finset.sum_singleton, Nat.sub_zero, hpow,
        Finset.sum_pair (by decide : (∅ : Finset ℕ) ≠ {1}), Finset.sdiff_empty,
        Finset.sdiff_self, show ¬(1 ≤ 0) by omega, false_and, ↓reduceIte, add_zero,
        Finset.erase_singleton] at hr
      change qC (markedMapCount 0 (n + 1) {1} d₀ (fun _ ↦ d₁)) * y₀ ^ d₀ * y₁ ^ d₁ = _
      rw [hr]
      have h1 : ∀ k a, markedMapCount 0 k ∅ a (fun _ ↦ d₁) = c1 0 k a := fun k a ↦
        markedMapCount_congr (by simp)
      simp only [h1]
      have hT1 : (if 2 ≤ d₀ then
          ∑ n₁ ∈ Finset.range (n + 1),
            ((∑ a ∈ Finset.range (d₀ - 1), c1 0 n₁ a * c2 0 (n - n₁) (d₀ - 2 - a) d₁) +
             (∑ a ∈ Finset.range (d₀ - 1), c2 0 n₁ a d₁ * c1 0 (n - n₁) (d₀ - 2 - a))) else 0) =
          (∑ n₁ ∈ Finset.range (n + 1),
            if 2 ≤ d₀ then ∑ a ∈ Finset.range (d₀ - 1),
              c1 0 n₁ a * c2 0 (n - n₁) (d₀ - 2 - a) d₁ else 0) +
          (∑ n₁ ∈ Finset.range (n + 1),
            if 2 ≤ d₀ then ∑ a ∈ Finset.range (d₀ - 1),
              c2 0 n₁ a d₁ * c1 0 (n - n₁) (d₀ - 2 - a) else 0) := by
        split_ifs with hd
        · rw [Finset.sum_add_distrib]
        · simp
      rw [show (if 2 ≤ d₀ then ∑ n₁ ∈ Finset.range (n + 1),
          ((∑ a ∈ Finset.range (d₀ - 1),
              c1 0 n₁ a * markedMapCount 0 (n - n₁) {1} (d₀ - 2 - a) (fun _ ↦ d₁)) +
           (∑ a ∈ Finset.range (d₀ - 1),
              markedMapCount 0 n₁ {1} a (fun _ ↦ d₁) * c1 0 (n - n₁) (d₀ - 2 - a))) else 0) =
          (∑ n₁ ∈ Finset.range (n + 1),
            if 2 ≤ d₀ then ∑ a ∈ Finset.range (d₀ - 1),
              c1 0 n₁ a * c2 0 (n - n₁) (d₀ - 2 - a) d₁ else 0) +
          (∑ n₁ ∈ Finset.range (n + 1),
            if 2 ≤ d₀ then ∑ a ∈ Finset.range (d₀ - 1),
              c2 0 n₁ a d₁ * c1 0 (n - n₁) (d₀ - 2 - a) else 0) from hT1]
      simp only [qC_add, qC_sum, Finset.sum_mul, add_mul]
      rfl
    conv_lhs => arg 2; rw [poly2_def]
    simp_rw [hrec, Finset.sum_add_distrib]
    rw [mul_add, mul_add, mul_add, bridge_12_sum, bridge_21_sum, unmarked_2_sum,
      poly_term4 (c1 0 n) (fun m hm ↦ markedMapCount_eq_zero_of_gt 0 n ∅ hm _) y₀ y₁]
    ring
  have heq : (y₀ - 1) * mapSeries2 0 x y₀ y₁ =
      x * (y₀ - 1) * (2 * y₀ ^ 2 * mapSeries1 0 x y₀ * mapSeries2 0 x y₀ y₁) +
      x * (y₀ ^ 2 * mapSeries2 0 x y₀ y₁ - y₀ * mapSeries2 0 x 1 y₁) +
      x * (y₀ - 1) * splitSeries (fun n m ↦ qC (c1 0 n m)) x y₀ y₁ := by
    rw [hshift, evalAtX_congr x hstep, evalAtX_add, evalAtX_add, evalAtX_sub,
      evalAtX_mul_left hx, evalAtX_mul_left hx, evalAtX_mul_left hx, evalAtX_mul_left hx,
      evalAtX_mul_left hx,
      evalAtX_cauchy hx (fun n ↦ poly1 0 n y₀) (fun n ↦ poly2 0 n y₀ y₁)]
    change x * ((y₀ - 1) * (2 * y₀ ^ 2 * (mapSeries1 0 x y₀ * mapSeries2 0 x y₀ y₁)) +
      (y₀ ^ 2 * mapSeries2 0 x y₀ y₁ - y₀ * mapSeries2 0 x 1 y₁) +
      (y₀ - 1) * splitSeries (fun n m ↦ qC (c1 0 n m)) x y₀ y₁) = _
    ring
  calc
    (2 * x * y₀ ^ 2 * (y₀ - 1) * mapSeries1 0 x y₀ + (x * y₀ ^ 2 - y₀ + 1)) *
        mapSeries2 0 x y₀ y₁
      = (x * (y₀ - 1) * (2 * y₀ ^ 2 * mapSeries1 0 x y₀ * mapSeries2 0 x y₀ y₁) +
          x * (y₀ ^ 2 * mapSeries2 0 x y₀ y₁ - y₀ * mapSeries2 0 x 1 y₁) +
          x * (y₀ - 1) * splitSeries (fun n m ↦ qC (c1 0 n m)) x y₀ y₁) -
        (y₀ - 1) * mapSeries2 0 x y₀ y₁ +
        (x * y₀ * mapSeries2 0 x 1 y₁ -
          x * (y₀ - 1) * splitSeries (fun n m ↦ qC (c1 0 n m)) x y₀ y₁) := by ring
    _ = _ := by rw [← heq, sub_self, zero_add]

/-- **Equation 3 (`g = 1, S = ∅`)**: toroidal 1-marked Tutte functional equation. -/
theorem tutte_eq_1_1 {x : A⟦X⟧} (hx : PowerSeries.constantCoeff x = 0) (y : A⟦X⟧) :
    (2 * x * y ^ 2 * (y - 1) * mapSeries1 0 x y + (x * y ^ 2 - y + 1)) *
        mapSeries1 1 x y =
      x * y * mapSeries1 1 x 1 - x * y ^ 2 * (y - 1) * mapSeries2 0 x y y := by
  have hshift : (y - 1) * mapSeries1 1 x y =
      x * evalAtX x (fun n ↦ (y - 1) * poly1 1 (n + 1) y) := by
    rw [mapSeries1_def, evalAtX_shift hx, poly1_zero, ite_eq_right_iff.mpr (by omega), zero_add,
      show (y - 1) * (x * evalAtX x (fun n ↦ poly1 1 (n + 1) y)) =
        x * ((y - 1) * evalAtX x (fun n ↦ poly1 1 (n + 1) y)) by ring,
      ← evalAtX_mul_left hx]
  have hstep : ∀ n : ℕ, (y - 1) * poly1 1 (n + 1) y =
      (y - 1) * (2 * y ^ 2 * ∑ n₁ ∈ Finset.range (n + 1),
        poly1 0 n₁ y * poly1 1 (n - n₁) y) +
      (y - 1) * (y ^ 2 * poly2 0 n y y) +
      (y ^ 2 * poly1 1 n y - y * poly1 1 n 1) := by
    intro n
    have hr2 : Finset.range 2 = {0, 1} := by decide
    have hins : insert (1 : ℕ) (∅ : Finset ℕ) = {1} := by decide
    have hrec : ∀ d₀ ∈ Finset.range (2 * (n + 1) + 1),
        qC (c1 1 (n + 1) d₀) * y ^ d₀ =
          (∑ n₁ ∈ Finset.range (n + 1),
            qC (if 2 ≤ d₀ then ∑ a ∈ Finset.range (d₀ - 1),
              c1 0 n₁ a * c1 1 (n - n₁) (d₀ - 2 - a) else 0) * y ^ d₀) +
          (∑ n₁ ∈ Finset.range (n + 1),
            qC (if 2 ≤ d₀ then ∑ a ∈ Finset.range (d₀ - 1),
              c1 1 n₁ a * c1 0 (n - n₁) (d₀ - 2 - a) else 0) * y ^ d₀) +
          qC (if 2 ≤ d₀ then ∑ a ∈ Finset.range (d₀ - 1), c2 0 n a (d₀ - 2 - a) else 0) * y ^ d₀ +
          qC (if 1 ≤ d₀ then ∑ m ∈ Finset.Ico (d₀ - 1) (2 * n + 1), c1 1 n m else 0) * y ^ d₀ := by
      intro d₀ _
      have hr := markedMapCount_succ 1 n ∅ d₀ (fun _ ↦ 0) (j₀ := 1) (by simp)
      simp only [hr2, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), Nat.sub_zero, Nat.sub_self,
        Finset.powerset_empty, Finset.sum_singleton, Finset.empty_sdiff, le_refl, true_and, hins,
        Finset.sum_empty, ite_self, add_zero] at hr
      change qC (markedMapCount 1 (n + 1) ∅ d₀ (fun _ ↦ 0)) * y ^ d₀ = _
      rw [hr]
      have hT1 : (if 2 ≤ d₀ then
          ∑ n₁ ∈ Finset.range (n + 1),
            ((∑ a ∈ Finset.range (d₀ - 1), c1 0 n₁ a * c1 1 (n - n₁) (d₀ - 2 - a)) +
             (∑ a ∈ Finset.range (d₀ - 1), c1 1 n₁ a * c1 0 (n - n₁) (d₀ - 2 - a))) else 0) =
          (∑ n₁ ∈ Finset.range (n + 1),
            if 2 ≤ d₀ then ∑ a ∈ Finset.range (d₀ - 1),
              c1 0 n₁ a * c1 1 (n - n₁) (d₀ - 2 - a) else 0) +
          (∑ n₁ ∈ Finset.range (n + 1),
            if 2 ≤ d₀ then ∑ a ∈ Finset.range (d₀ - 1),
              c1 1 n₁ a * c1 0 (n - n₁) (d₀ - 2 - a) else 0) := by
        split_ifs with hd
        · rw [Finset.sum_add_distrib]
        · simp
      have hT2 : (if 2 ≤ d₀ then
          ∑ a ∈ Finset.range (d₀ - 1),
            markedMapCount 0 n {1} a (Function.update (fun _ ↦ 0) 1 (d₀ - 2 - a)) else 0) =
          if 2 ≤ d₀ then ∑ a ∈ Finset.range (d₀ - 1), c2 0 n a (d₀ - 2 - a) else 0 := by
        split_ifs with hd
        · refine Finset.sum_congr rfl fun a _ ↦ markedMapCount_congr (by simp)
        · rfl
      change qC (((if 2 ≤ d₀ then ∑ n₁ ∈ Finset.range (n + 1),
          ((∑ a ∈ Finset.range (d₀ - 1), c1 0 n₁ a * c1 1 (n - n₁) (d₀ - 2 - a)) +
           (∑ a ∈ Finset.range (d₀ - 1), c1 1 n₁ a * c1 0 (n - n₁) (d₀ - 2 - a))) else 0) +
        (if 2 ≤ d₀ then ∑ a ∈ Finset.range (d₀ - 1),
          markedMapCount 0 n {1} a (Function.update (fun _ ↦ 0) 1 (d₀ - 2 - a)) else 0)) +
        (if 1 ≤ d₀ then ∑ m ∈ Finset.Ico (d₀ - 1) (2 * n + 1), c1 1 n m else 0)) * y ^ d₀ = _
      rw [hT1, hT2]
      simp only [qC_add, qC_sum, Finset.sum_mul, add_mul]
    conv_lhs => arg 2; rw [poly1_def]
    rw [Finset.sum_congr rfl hrec, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, mul_add, mul_add, mul_add, bridge_11_sum, bridge_11_rev,
      poly_term2 (c2 0 n) (fun a b hab ↦
        markedMapCount_eq_zero_of_add_gt 0 n (Finset.mem_singleton_self 1) hab) y]
    have h3 : (y - 1) * ∑ d₀ ∈ Finset.range (2 * (n + 1) + 1),
        qC (if 1 ≤ d₀ then ∑ m ∈ Finset.Ico (d₀ - 1) (2 * n + 1), c1 1 n m else 0) * y ^ d₀ =
        y ^ 2 * poly1 1 n y - y * poly1 1 n 1 := by
      simpa only [poly1_def, one_pow, mul_one] using poly_term3 n (c1 1 n) y
    rw [h3]
    change _ + _ + (y - 1) * (y ^ 2 * poly2 0 n y y) + _ = _
    ring
  have heq : (y - 1) * mapSeries1 1 x y =
      x * (y - 1) * (2 * y ^ 2 * mapSeries1 0 x y * mapSeries1 1 x y) +
      x * (y - 1) * (y ^ 2 * mapSeries2 0 x y y) +
      x * (y ^ 2 * mapSeries1 1 x y - y * mapSeries1 1 x 1) := by
    rw [hshift, evalAtX_congr x hstep, evalAtX_add, evalAtX_add, evalAtX_sub,
      evalAtX_mul_left hx, evalAtX_mul_left hx, evalAtX_mul_left hx, evalAtX_mul_left hx,
      evalAtX_mul_left hx, evalAtX_mul_left hx,
      evalAtX_cauchy hx (fun n ↦ poly1 0 n y) (fun n ↦ poly1 1 n y)]
    change x * ((y - 1) * (2 * y ^ 2 * (mapSeries1 0 x y * mapSeries1 1 x y)) +
      (y - 1) * (y ^ 2 * mapSeries2 0 x y y) +
      (y ^ 2 * mapSeries1 1 x y - y * mapSeries1 1 x 1)) = _
    ring
  calc
    (2 * x * y ^ 2 * (y - 1) * mapSeries1 0 x y + (x * y ^ 2 - y + 1)) * mapSeries1 1 x y
      = (x * (y - 1) * (2 * y ^ 2 * mapSeries1 0 x y * mapSeries1 1 x y) +
          x * (y - 1) * (y ^ 2 * mapSeries2 0 x y y) +
          x * (y ^ 2 * mapSeries1 1 x y - y * mapSeries1 1 x 1)) -
        (y - 1) * mapSeries1 1 x y +
        (x * y * mapSeries1 1 x 1 - x * y ^ 2 * (y - 1) * mapSeries2 0 x y y) := by ring
    _ = _ := by rw [← heq, sub_self, zero_add]

private lemma bridge_13_sum (n : ℕ) (y₀ y₁ y₂ : A⟦X⟧) :
    ∑ d₀ ∈ Finset.range (2 * (n + 1) + 1), ∑ d₁ ∈ Finset.range (2 * (n + 1) + 1),
        ∑ d₂ ∈ Finset.range (2 * (n + 1) + 1), ∑ n₁ ∈ Finset.range (n + 1),
          qC (if 2 ≤ d₀ then ∑ a ∈ Finset.range (d₀ - 1),
            c1 0 n₁ a * c3 0 (n - n₁) (d₀ - 2 - a) d₁ d₂ else 0) *
            y₀ ^ d₀ * y₁ ^ d₁ * y₂ ^ d₂ =
      y₀ ^ 2 * ∑ n₁ ∈ Finset.range (n + 1), poly1 0 n₁ y₀ * poly3 0 (n - n₁) y₀ y₁ y₂ := by
  rw [swap34, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n₁ hn₁ ↦ ?_
  have hle : n₁ ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn₁)
  simp_rw [← Finset.sum_mul]
  rw [← Finset.sum_subset (Finset.range_mono (by omega : 2 * (n - n₁) + 1 ≤ 2 * (n + 1) + 1))]
  · have hinner : ∀ d₁ ∈ Finset.range (2 * (n - n₁) + 1),
        (∑ d₂ ∈ Finset.range (2 * (n + 1) + 1),
          (∑ d₀ ∈ Finset.range (2 * (n + 1) + 1),
            qC (if 2 ≤ d₀ then ∑ a ∈ Finset.range (d₀ - 1),
              c1 0 n₁ a * c3 0 (n - n₁) (d₀ - 2 - a) d₁ d₂ else 0) * y₀ ^ d₀) *
            y₁ ^ d₁ * y₂ ^ d₂) =
        ∑ d₂ ∈ Finset.range (2 * (n - n₁) + 1),
          (y₀ ^ 2 * poly1 0 n₁ y₀ *
            ∑ b ∈ Finset.range (2 * (n - n₁) + 1),
              qC (c3 0 (n - n₁) b d₁ d₂) * y₀ ^ b) * y₁ ^ d₁ * y₂ ^ d₂ := by
      intro d₁ _
      rw [← Finset.sum_subset (Finset.range_mono (by omega : 2 * (n - n₁) + 1 ≤
        2 * (n + 1) + 1))]
      · refine Finset.sum_congr rfl fun d₂ _ ↦ ?_
        rw [poly_term1 hle (c1 0 n₁) (fun b ↦ c3 0 (n - n₁) b d₁ d₂)
          (fun a ha ↦ markedMapCount_eq_zero_of_gt 0 n₁ ∅ ha _)
          (fun b hb ↦ markedMapCount_eq_zero_of_gt 0 (n - n₁) {1, 2} hb _) y₀, poly1_def]
      · intro d₂ _ hd₂_not
        have hgt : 2 * (n - n₁) < d₂ := by simp only [Finset.mem_range] at hd₂_not; omega
        have hz : ∀ b, c3 0 (n - n₁) b d₁ d₂ = 0 := fun b ↦
          markedMapCount_eq_zero_of_mem_gt 0 (n - n₁) (j := 2) (by decide) b (by simpa using hgt)
        simp [hz]
    rw [Finset.sum_congr rfl hinner, poly3_def]
    calc
      _ = ∑ d₁ ∈ Finset.range (2 * (n - n₁) + 1), ∑ d₂ ∈ Finset.range (2 * (n - n₁) + 1),
            ∑ b ∈ Finset.range (2 * (n - n₁) + 1),
              y₀ ^ 2 * poly1 0 n₁ y₀ *
                (qC (c3 0 (n - n₁) b d₁ d₂) * y₀ ^ b * y₁ ^ d₁ * y₂ ^ d₂) := by
          refine Finset.sum_congr rfl fun d₁ _ ↦ Finset.sum_congr rfl fun d₂ _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun b _ ↦ by ring
      _ = _ := by
          conv_lhs => arg 2; ext d₁; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          simp_rw [← Finset.mul_sum]; ring
  · intro d₁ _ hd₁_not
    have hgt : 2 * (n - n₁) < d₁ := by simp only [Finset.mem_range] at hd₁_not; omega
    have hz : ∀ b d₂, c3 0 (n - n₁) b d₁ d₂ = 0 := fun b d₂ ↦
      markedMapCount_eq_zero_of_mem_gt 0 (n - n₁) (j := 1) (by decide) b (by simpa using hgt)
    simp [hz]

private lemma bridge_31_sum (n : ℕ) (y₀ y₁ y₂ : A⟦X⟧) :
    ∑ d₀ ∈ Finset.range (2 * (n + 1) + 1), ∑ d₁ ∈ Finset.range (2 * (n + 1) + 1),
        ∑ d₂ ∈ Finset.range (2 * (n + 1) + 1), ∑ n₁ ∈ Finset.range (n + 1),
          qC (if 2 ≤ d₀ then ∑ a ∈ Finset.range (d₀ - 1),
            c3 0 n₁ a d₁ d₂ * c1 0 (n - n₁) (d₀ - 2 - a) else 0) *
            y₀ ^ d₀ * y₁ ^ d₁ * y₂ ^ d₂ =
      y₀ ^ 2 * ∑ n₁ ∈ Finset.range (n + 1), poly1 0 n₁ y₀ * poly3 0 (n - n₁) y₀ y₁ y₂ := by
  rw [swap34]
  refine reflect_mul_sum (y₀ ^ 2) _ (fun n₁ ↦ poly1 0 n₁ y₀ * poly3 0 (n - n₁) y₀ y₁ y₂)
    fun n₁ hle ↦ ?_
  rw [show n - (n - n₁) = n₁ by omega]
  simp_rw [← Finset.sum_mul]
  rw [← Finset.sum_subset (Finset.range_mono (by omega : 2 * n₁ + 1 ≤ 2 * (n + 1) + 1))]
  · have hinner : ∀ d₁ ∈ Finset.range (2 * n₁ + 1),
        (∑ d₂ ∈ Finset.range (2 * (n + 1) + 1),
          (∑ d₀ ∈ Finset.range (2 * (n + 1) + 1),
            qC (if 2 ≤ d₀ then ∑ a ∈ Finset.range (d₀ - 1),
              c3 0 n₁ a d₁ d₂ * c1 0 (n - n₁) (d₀ - 2 - a) else 0) * y₀ ^ d₀) *
            y₁ ^ d₁ * y₂ ^ d₂) =
        ∑ d₂ ∈ Finset.range (2 * n₁ + 1),
          (y₀ ^ 2 * (∑ a ∈ Finset.range (2 * n₁ + 1), qC (c3 0 n₁ a d₁ d₂) * y₀ ^ a) *
            poly1 0 (n - n₁) y₀) * y₁ ^ d₁ * y₂ ^ d₂ := by
      intro d₁ _
      rw [← Finset.sum_subset (Finset.range_mono (by omega : 2 * n₁ + 1 ≤ 2 * (n + 1) + 1))]
      · refine Finset.sum_congr rfl fun d₂ _ ↦ ?_
        rw [poly_term1 hle (fun a ↦ c3 0 n₁ a d₁ d₂) (c1 0 (n - n₁))
          (fun a ha ↦ markedMapCount_eq_zero_of_gt 0 n₁ {1, 2} ha _)
          (fun b hb ↦ markedMapCount_eq_zero_of_gt 0 (n - n₁) ∅ hb _) y₀, poly1_def]
      · intro d₂ _ hd₂_not
        have hgt : 2 * n₁ < d₂ := by simp only [Finset.mem_range] at hd₂_not; omega
        have hz : ∀ a, c3 0 n₁ a d₁ d₂ = 0 := fun a ↦
          markedMapCount_eq_zero_of_mem_gt 0 n₁ (j := 2) (by decide) a (by simpa using hgt)
        simp [hz]
    rw [Finset.sum_congr rfl hinner, poly3_def]
    calc
      _ = ∑ d₁ ∈ Finset.range (2 * n₁ + 1), ∑ d₂ ∈ Finset.range (2 * n₁ + 1),
            ∑ a ∈ Finset.range (2 * n₁ + 1),
              y₀ ^ 2 * poly1 0 (n - n₁) y₀ *
                (qC (c3 0 n₁ a d₁ d₂) * y₀ ^ a * y₁ ^ d₁ * y₂ ^ d₂) := by
          refine Finset.sum_congr rfl fun d₁ _ ↦ Finset.sum_congr rfl fun d₂ _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ ↦ by ring
      _ = _ := by
          conv_lhs => arg 2; ext d₁; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          simp_rw [← Finset.mul_sum]; ring
  · intro d₁ _ hd₁_not
    have hgt : 2 * n₁ < d₁ := by simp only [Finset.mem_range] at hd₁_not; omega
    have hz : ∀ a d₂, c3 0 n₁ a d₁ d₂ = 0 := fun a d₂ ↦
      markedMapCount_eq_zero_of_mem_gt 0 n₁ (j := 1) (by decide) a (by simpa using hgt)
    simp [hz]

private lemma bridge_22_sum (n : ℕ) (y₀ y₁ y₂ : A⟦X⟧) :
    ∑ d₀ ∈ Finset.range (2 * (n + 1) + 1), ∑ d₁ ∈ Finset.range (2 * (n + 1) + 1),
        ∑ d₂ ∈ Finset.range (2 * (n + 1) + 1), ∑ n₁ ∈ Finset.range (n + 1),
          qC (if 2 ≤ d₀ then ∑ a ∈ Finset.range (d₀ - 1),
            c2 0 n₁ a d₁ * c2 0 (n - n₁) (d₀ - 2 - a) d₂ else 0) *
            y₀ ^ d₀ * y₁ ^ d₁ * y₂ ^ d₂ =
      y₀ ^ 2 * ∑ n₁ ∈ Finset.range (n + 1), poly2 0 n₁ y₀ y₁ * poly2 0 (n - n₁) y₀ y₂ := by
  rw [swap34, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n₁ hn₁ ↦ ?_
  have hle : n₁ ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn₁)
  simp_rw [← Finset.sum_mul]
  rw [← Finset.sum_subset (Finset.range_mono (by omega : 2 * n₁ + 1 ≤ 2 * (n + 1) + 1))]
  · have hinner : ∀ d₁ ∈ Finset.range (2 * n₁ + 1),
        (∑ d₂ ∈ Finset.range (2 * (n + 1) + 1),
          (∑ d₀ ∈ Finset.range (2 * (n + 1) + 1),
            qC (if 2 ≤ d₀ then ∑ a ∈ Finset.range (d₀ - 1),
              c2 0 n₁ a d₁ * c2 0 (n - n₁) (d₀ - 2 - a) d₂ else 0) * y₀ ^ d₀) *
            y₁ ^ d₁ * y₂ ^ d₂) =
        ∑ d₂ ∈ Finset.range (2 * (n - n₁) + 1),
          (y₀ ^ 2 * (∑ a ∈ Finset.range (2 * n₁ + 1), qC (c2 0 n₁ a d₁) * y₀ ^ a) *
            (∑ b ∈ Finset.range (2 * (n - n₁) + 1), qC (c2 0 (n - n₁) b d₂) * y₀ ^ b)) *
            y₁ ^ d₁ * y₂ ^ d₂ := by
      intro d₁ _
      rw [← Finset.sum_subset (Finset.range_mono (by omega : 2 * (n - n₁) + 1 ≤
        2 * (n + 1) + 1))]
      · refine Finset.sum_congr rfl fun d₂ _ ↦ ?_
        rw [poly_term1 hle (fun a ↦ c2 0 n₁ a d₁) (fun b ↦ c2 0 (n - n₁) b d₂)
          (fun a ha ↦ markedMapCount_eq_zero_of_gt 0 n₁ {1} ha _)
          (fun b hb ↦ markedMapCount_eq_zero_of_gt 0 (n - n₁) {1} hb _) y₀]
      · intro d₂ _ hd₂_not
        have hgt : 2 * (n - n₁) < d₂ := by simp only [Finset.mem_range] at hd₂_not; omega
        have hz : ∀ b, c2 0 (n - n₁) b d₂ = 0 := fun b ↦
          markedMapCount_eq_zero_of_mem_gt 0 (n - n₁) (Finset.mem_singleton_self 1) b hgt
        simp [hz]
    rw [Finset.sum_congr rfl hinner]
    simp_rw [poly2_def]
    have hP1 : ∑ a ∈ Finset.range (2 * n₁ + 1), ∑ d₁ ∈ Finset.range (2 * n₁ + 1),
        qC (c2 0 n₁ a d₁) * y₀ ^ a * y₁ ^ d₁ =
        ∑ d₁ ∈ Finset.range (2 * n₁ + 1),
          (∑ a ∈ Finset.range (2 * n₁ + 1), qC (c2 0 n₁ a d₁) * y₀ ^ a) * y₁ ^ d₁ := by
      rw [Finset.sum_comm]; simp_rw [Finset.sum_mul]
    have hP2 : ∑ b ∈ Finset.range (2 * (n - n₁) + 1), ∑ d₂ ∈ Finset.range (2 * (n - n₁) + 1),
        qC (c2 0 (n - n₁) b d₂) * y₀ ^ b * y₂ ^ d₂ =
        ∑ d₂ ∈ Finset.range (2 * (n - n₁) + 1),
          (∑ b ∈ Finset.range (2 * (n - n₁) + 1), qC (c2 0 (n - n₁) b d₂) * y₀ ^ b) * y₂ ^ d₂ := by
      rw [Finset.sum_comm]; simp_rw [Finset.sum_mul]
    rw [hP1, hP2]
    symm
    rw [← mul_assoc]
    conv_lhs => arg 1; rw [Finset.mul_sum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d₂ _ ↦ by ring
  · intro d₁ _ hd₁_not
    have hgt : 2 * n₁ < d₁ := by simp only [Finset.mem_range] at hd₁_not; omega
    have hz : ∀ a, c2 0 n₁ a d₁ = 0 := fun a ↦
      markedMapCount_eq_zero_of_mem_gt 0 n₁ (Finset.mem_singleton_self 1) a hgt
    simp [hz]

private lemma bridge_22_rev (n : ℕ) (y₀ y₁ y₂ : A⟦X⟧) :
    ∑ d₀ ∈ Finset.range (2 * (n + 1) + 1), ∑ d₁ ∈ Finset.range (2 * (n + 1) + 1),
        ∑ d₂ ∈ Finset.range (2 * (n + 1) + 1), ∑ n₁ ∈ Finset.range (n + 1),
          qC (if 2 ≤ d₀ then ∑ a ∈ Finset.range (d₀ - 1),
            c2 0 n₁ a d₂ * c2 0 (n - n₁) (d₀ - 2 - a) d₁ else 0) *
            y₀ ^ d₀ * y₁ ^ d₁ * y₂ ^ d₂ =
      y₀ ^ 2 * ∑ n₁ ∈ Finset.range (n + 1), poly2 0 n₁ y₀ y₁ * poly2 0 (n - n₁) y₀ y₂ := by
  rw [swap34]
  refine reflect_mul_sum (y₀ ^ 2) _ (fun n₁ ↦ poly2 0 n₁ y₀ y₁ * poly2 0 (n - n₁) y₀ y₂)
    fun n₁ hle ↦ ?_
  rw [show n - (n - n₁) = n₁ by omega]
  simp_rw [← Finset.sum_mul]
  rw [← Finset.sum_subset (Finset.range_mono (by omega : 2 * (n - n₁) + 1 ≤ 2 * (n + 1) + 1))]
  · have hinner : ∀ d₁ ∈ Finset.range (2 * (n - n₁) + 1),
        (∑ d₂ ∈ Finset.range (2 * (n + 1) + 1),
          (∑ d₀ ∈ Finset.range (2 * (n + 1) + 1),
            qC (if 2 ≤ d₀ then ∑ a ∈ Finset.range (d₀ - 1),
              c2 0 n₁ a d₂ * c2 0 (n - n₁) (d₀ - 2 - a) d₁ else 0) * y₀ ^ d₀) *
            y₁ ^ d₁ * y₂ ^ d₂) =
        ∑ d₂ ∈ Finset.range (2 * n₁ + 1),
          (y₀ ^ 2 * (∑ a ∈ Finset.range (2 * n₁ + 1), qC (c2 0 n₁ a d₂) * y₀ ^ a) *
            (∑ b ∈ Finset.range (2 * (n - n₁) + 1), qC (c2 0 (n - n₁) b d₁) * y₀ ^ b)) *
            y₁ ^ d₁ * y₂ ^ d₂ := by
      intro d₁ _
      rw [← Finset.sum_subset (Finset.range_mono (by omega : 2 * n₁ + 1 ≤ 2 * (n + 1) + 1))]
      · refine Finset.sum_congr rfl fun d₂ _ ↦ ?_
        rw [poly_term1 hle (fun a ↦ c2 0 n₁ a d₂) (fun b ↦ c2 0 (n - n₁) b d₁)
          (fun a ha ↦ markedMapCount_eq_zero_of_gt 0 n₁ {1} ha _)
          (fun b hb ↦ markedMapCount_eq_zero_of_gt 0 (n - n₁) {1} hb _) y₀]
      · intro d₂ _ hd₂_not
        have hgt : 2 * n₁ < d₂ := by simp only [Finset.mem_range] at hd₂_not; omega
        have hz : ∀ a, c2 0 n₁ a d₂ = 0 := fun a ↦
          markedMapCount_eq_zero_of_mem_gt 0 n₁ (Finset.mem_singleton_self 1) a hgt
        simp [hz]
    rw [Finset.sum_congr rfl hinner]
    simp_rw [poly2_def]
    have hP1 : ∑ b ∈ Finset.range (2 * (n - n₁) + 1), ∑ d₁ ∈ Finset.range (2 * (n - n₁) + 1),
        qC (c2 0 (n - n₁) b d₁) * y₀ ^ b * y₁ ^ d₁ =
        ∑ d₁ ∈ Finset.range (2 * (n - n₁) + 1),
          (∑ b ∈ Finset.range (2 * (n - n₁) + 1), qC (c2 0 (n - n₁) b d₁) * y₀ ^ b) * y₁ ^ d₁ := by
      rw [Finset.sum_comm]; simp_rw [Finset.sum_mul]
    have hP2 : ∑ a ∈ Finset.range (2 * n₁ + 1), ∑ d₂ ∈ Finset.range (2 * n₁ + 1),
        qC (c2 0 n₁ a d₂) * y₀ ^ a * y₂ ^ d₂ =
        ∑ d₂ ∈ Finset.range (2 * n₁ + 1),
          (∑ a ∈ Finset.range (2 * n₁ + 1), qC (c2 0 n₁ a d₂) * y₀ ^ a) * y₂ ^ d₂ := by
      rw [Finset.sum_comm]; simp_rw [Finset.sum_mul]
    rw [hP1, hP2]
    symm
    rw [← mul_assoc]
    conv_lhs => arg 1; rw [Finset.mul_sum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d₂ _ ↦ by ring
  · intro d₁ _ hd₁_not
    have hgt : 2 * (n - n₁) < d₁ := by simp only [Finset.mem_range] at hd₁_not; omega
    have hz : ∀ b, c2 0 (n - n₁) b d₁ = 0 := fun b ↦
      markedMapCount_eq_zero_of_mem_gt 0 (n - n₁) (Finset.mem_singleton_self 1) b hgt
    simp [hz]

private lemma unmarked_3_sum (n : ℕ) (y₀ y₁ y₂ : A⟦X⟧) :
    (y₀ - 1) * ∑ d₀ ∈ Finset.range (2 * (n + 1) + 1), ∑ d₁ ∈ Finset.range (2 * (n + 1) + 1),
        ∑ d₂ ∈ Finset.range (2 * (n + 1) + 1),
          qC (if 1 ≤ d₀ then ∑ m ∈ Finset.Ico (d₀ - 1) (2 * n + 1), c3 0 n m d₁ d₂ else 0) *
            y₀ ^ d₀ * y₁ ^ d₁ * y₂ ^ d₂ =
      y₀ ^ 2 * poly3 0 n y₀ y₁ y₂ - y₀ * poly3 0 n 1 y₁ y₂ := by
  rw [Finset.sum_comm]
  conv_lhs => arg 2; arg 2; ext d₁; rw [Finset.sum_comm]
  rw [Finset.mul_sum,
    ← Finset.sum_subset (Finset.range_mono (by omega : 2 * n + 1 ≤ 2 * (n + 1) + 1))]
  · have hinner : ∀ d₁ ∈ Finset.range (2 * n + 1),
        (y₀ - 1) * ∑ d₂ ∈ Finset.range (2 * (n + 1) + 1),
          ∑ d₀ ∈ Finset.range (2 * (n + 1) + 1),
            qC (if 1 ≤ d₀ then ∑ m ∈ Finset.Ico (d₀ - 1) (2 * n + 1), c3 0 n m d₁ d₂ else 0) *
              y₀ ^ d₀ * y₁ ^ d₁ * y₂ ^ d₂ =
        y₀ ^ 2 * (∑ d₂ ∈ Finset.range (2 * n + 1), ∑ m ∈ Finset.range (2 * n + 1),
          qC (c3 0 n m d₁ d₂) * y₀ ^ m * y₁ ^ d₁ * y₂ ^ d₂) -
        y₀ * (∑ d₂ ∈ Finset.range (2 * n + 1), ∑ m ∈ Finset.range (2 * n + 1),
          qC (c3 0 n m d₁ d₂) * 1 ^ m * y₁ ^ d₁ * y₂ ^ d₂) := by
      intro d₁ _
      rw [Finset.mul_sum,
        ← Finset.sum_subset (Finset.range_mono (by omega : 2 * n + 1 ≤ 2 * (n + 1) + 1))]
      · have h2 : ∀ d₂ ∈ Finset.range (2 * n + 1),
            (y₀ - 1) * ∑ d₀ ∈ Finset.range (2 * (n + 1) + 1),
              qC (if 1 ≤ d₀ then ∑ m ∈ Finset.Ico (d₀ - 1) (2 * n + 1), c3 0 n m d₁ d₂ else 0) *
                y₀ ^ d₀ * y₁ ^ d₁ * y₂ ^ d₂ =
            y₀ ^ 2 * (∑ m ∈ Finset.range (2 * n + 1),
              qC (c3 0 n m d₁ d₂) * y₀ ^ m * y₁ ^ d₁ * y₂ ^ d₂) -
            y₀ * (∑ m ∈ Finset.range (2 * n + 1),
              qC (c3 0 n m d₁ d₂) * 1 ^ m * y₁ ^ d₁ * y₂ ^ d₂) := by
          intro d₂ _
          simp_rw [← Finset.sum_mul]
          rw [← mul_assoc, ← mul_assoc, poly_term3 n (fun m ↦ c3 0 n m d₁ d₂) y₀]
          simp only [one_pow, mul_one]; ring
        rw [Finset.sum_congr rfl h2, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      · intro d₂ _ hd₂_not
        have hgt : 2 * n < d₂ := by simp only [Finset.mem_range] at hd₂_not; omega
        have hz : ∀ m, c3 0 n m d₁ d₂ = 0 := fun m ↦
          markedMapCount_eq_zero_of_mem_gt 0 n (j := 2) (by decide) m (by simpa using hgt)
        simp [hz]
    have hcomm3 : ∀ u : A⟦X⟧,
        ∑ d₁ ∈ Finset.range (2 * n + 1), ∑ d₂ ∈ Finset.range (2 * n + 1),
            ∑ m ∈ Finset.range (2 * n + 1), qC (c3 0 n m d₁ d₂) * u ^ m * y₁ ^ d₁ * y₂ ^ d₂ =
          poly3 0 n u y₁ y₂ := fun u ↦ by
      rw [poly3_def]
      conv_lhs => arg 2; ext d₁; rw [Finset.sum_comm]
      exact Finset.sum_comm
    rw [Finset.sum_congr rfl hinner, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hcomm3 y₀, hcomm3 1]
  · intro d₁ _ hd₁_not
    have hgt : 2 * n < d₁ := by simp only [Finset.mem_range] at hd₁_not; omega
    have hz : ∀ m d₂, c3 0 n m d₁ d₂ = 0 := fun m d₂ ↦
      markedMapCount_eq_zero_of_mem_gt 0 n (j := 1) (by decide) m (by simpa using hgt)
    simp [hz]

private lemma marked_3_split1 (n : ℕ) (y₀ y₁ y₂ : A⟦X⟧) :
    ∑ d₀ ∈ Finset.range (2 * (n + 1) + 1), ∑ d₁ ∈ Finset.range (2 * (n + 1) + 1),
        ∑ d₂ ∈ Finset.range (2 * (n + 1) + 1),
          qC (if 1 ≤ d₀ then (d₁ : ℚ) * c2 0 n (d₀ + d₁ - 2) d₂ else 0) *
            y₀ ^ d₀ * y₁ ^ d₁ * y₂ ^ d₂ =
      ∑ m ∈ Finset.range (2 * n + 1),
        (∑ d₂ ∈ Finset.range (2 * n + 1), qC (c2 0 n m d₂) * y₂ ^ d₂) *
          splitKernel m y₀ y₁ := by
  calc
    _ = ∑ d₂ ∈ Finset.range (2 * (n + 1) + 1),
          (∑ d₀ ∈ Finset.range (2 * (n + 1) + 1), ∑ d₁ ∈ Finset.range (2 * (n + 1) + 1),
            qC (if 1 ≤ d₀ then (d₁ : ℚ) * c2 0 n (d₀ + d₁ - 2) d₂ else 0) *
              y₀ ^ d₀ * y₁ ^ d₁) * y₂ ^ d₂ := by
        conv_lhs => arg 2; ext d₀; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d₂ _ ↦ ?_
        simp_rw [← Finset.sum_mul]
    _ = ∑ d₂ ∈ Finset.range (2 * n + 1),
          (∑ m ∈ Finset.range (2 * n + 1), qC (c2 0 n m d₂) * splitKernel m y₀ y₁) *
            y₂ ^ d₂ := by
        rw [← Finset.sum_subset (Finset.range_mono (by omega : 2 * n + 1 ≤ 2 * (n + 1) + 1))]
        · refine Finset.sum_congr rfl fun d₂ _ ↦ ?_
          rw [poly_term4 (fun m ↦ c2 0 n m d₂)
            (fun m hm ↦ markedMapCount_eq_zero_of_gt 0 n {1} hm _) y₀ y₁]
        · intro d₂ _ hd₂_not
          have hgt : 2 * n < d₂ := by simp only [Finset.mem_range] at hd₂_not; omega
          have hz : ∀ m, c2 0 n m d₂ = 0 := fun m ↦
            markedMapCount_eq_zero_of_mem_gt 0 n (Finset.mem_singleton_self 1) m hgt
          simp [hz]
    _ = _ := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun d₂ _ ↦ by ring

private lemma marked_3_split2 (n : ℕ) (y₀ y₁ y₂ : A⟦X⟧) :
    ∑ d₀ ∈ Finset.range (2 * (n + 1) + 1), ∑ d₁ ∈ Finset.range (2 * (n + 1) + 1),
        ∑ d₂ ∈ Finset.range (2 * (n + 1) + 1),
          qC (if 1 ≤ d₀ then (d₂ : ℚ) * c2 0 n (d₀ + d₂ - 2) d₁ else 0) *
            y₀ ^ d₀ * y₁ ^ d₁ * y₂ ^ d₂ =
      ∑ m ∈ Finset.range (2 * n + 1),
        (∑ d₁ ∈ Finset.range (2 * n + 1), qC (c2 0 n m d₁) * y₁ ^ d₁) *
          splitKernel m y₀ y₂ := by
  calc
    _ = ∑ d₁ ∈ Finset.range (2 * (n + 1) + 1),
          (∑ d₀ ∈ Finset.range (2 * (n + 1) + 1), ∑ d₂ ∈ Finset.range (2 * (n + 1) + 1),
            qC (if 1 ≤ d₀ then (d₂ : ℚ) * c2 0 n (d₀ + d₂ - 2) d₁ else 0) *
              y₀ ^ d₀ * y₂ ^ d₂) * y₁ ^ d₁ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun d₀ _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun d₂ _ ↦ by ring
    _ = ∑ d₁ ∈ Finset.range (2 * n + 1),
          (∑ m ∈ Finset.range (2 * n + 1), qC (c2 0 n m d₁) * splitKernel m y₀ y₂) *
            y₁ ^ d₁ := by
        rw [← Finset.sum_subset (Finset.range_mono (by omega : 2 * n + 1 ≤ 2 * (n + 1) + 1))]
        · refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
          rw [poly_term4 (fun m ↦ c2 0 n m d₁)
            (fun m hm ↦ markedMapCount_eq_zero_of_gt 0 n {1} hm _) y₀ y₂]
        · intro d₁ _ hd₁_not
          have hgt : 2 * n < d₁ := by simp only [Finset.mem_range] at hd₁_not; omega
          have hz : ∀ m, c2 0 n m d₁ = 0 := fun m ↦
            markedMapCount_eq_zero_of_mem_gt 0 n (Finset.mem_singleton_self 1) m hgt
          simp [hz]
    _ = _ := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun d₁ _ ↦ by ring

/-- **Equation 4 (`g = 0, S = {1, 2}`)**: planar 3-marked Tutte functional equation. -/
theorem tutte_eq_0_3 {x : A⟦X⟧} (hx : PowerSeries.constantCoeff x = 0) (y₀ y₁ y₂ : A⟦X⟧) :
    (2 * x * y₀ ^ 2 * (y₀ - 1) * mapSeries1 0 x y₀ + (x * y₀ ^ 2 - y₀ + 1)) *
        mapSeries3 0 x y₀ y₁ y₂ =
      x * y₀ * mapSeries3 0 x 1 y₁ y₂ -
        x * (y₀ - 1) *
          (2 * y₀ ^ 2 * mapSeries2 0 x y₀ y₁ * mapSeries2 0 x y₀ y₂ +
            splitSeries (fun n m ↦ ∑ d₂ ∈ Finset.range (2 * n + 1),
              qC (c2 0 n m d₂) * y₂ ^ d₂) x y₀ y₁ +
            splitSeries (fun n m ↦ ∑ d₁ ∈ Finset.range (2 * n + 1),
              qC (c2 0 n m d₁) * y₁ ^ d₁) x y₀ y₂) := by
  have hshift : (y₀ - 1) * mapSeries3 0 x y₀ y₁ y₂ =
      x * evalAtX x (fun n ↦ (y₀ - 1) * poly3 0 (n + 1) y₀ y₁ y₂) := by
    rw [mapSeries3_def, evalAtX_shift hx, poly3_zero, zero_add,
      show (y₀ - 1) * (x * evalAtX x (fun n ↦ poly3 0 (n + 1) y₀ y₁ y₂)) =
        x * ((y₀ - 1) * evalAtX x (fun n ↦ poly3 0 (n + 1) y₀ y₁ y₂)) by ring,
      ← evalAtX_mul_left hx]
  have hstep : ∀ n : ℕ, (y₀ - 1) * poly3 0 (n + 1) y₀ y₁ y₂ =
      (y₀ - 1) * (2 * y₀ ^ 2 * ∑ n₁ ∈ Finset.range (n + 1),
        poly1 0 n₁ y₀ * poly3 0 (n - n₁) y₀ y₁ y₂) +
      (y₀ - 1) * (2 * y₀ ^ 2 * ∑ n₁ ∈ Finset.range (n + 1),
        poly2 0 n₁ y₀ y₁ * poly2 0 (n - n₁) y₀ y₂) +
      (y₀ ^ 2 * poly3 0 n y₀ y₁ y₂ - y₀ * poly3 0 n 1 y₁ y₂) +
      (y₀ - 1) * (∑ m ∈ Finset.range (2 * n + 1),
        (∑ d₂ ∈ Finset.range (2 * n + 1), qC (c2 0 n m d₂) * y₂ ^ d₂) * splitKernel m y₀ y₁) +
      (y₀ - 1) * (∑ m ∈ Finset.range (2 * n + 1),
        (∑ d₁ ∈ Finset.range (2 * n + 1), qC (c2 0 n m d₁) * y₁ ^ d₁) * splitKernel m y₀ y₂) := by
    intro n
    have hpow : ({1, 2} : Finset ℕ).powerset = {∅, {1}, {2}, {1, 2}} := by decide
    have hS12 : ({1, 2} : Finset ℕ) \ ∅ = {1, 2} := by decide
    have hS1 : ({1, 2} : Finset ℕ) \ {1} = {2} := by decide
    have hS2 : ({1, 2} : Finset ℕ) \ {2} = {1} := by decide
    have hS0 : ({1, 2} : Finset ℕ) \ {1, 2} = ∅ := by decide
    have he1 : ({1, 2} : Finset ℕ).erase 1 = {2} := by decide
    have he2 : ({1, 2} : Finset ℕ).erase 2 = {1} := by decide
    have hrec : ∀ d₀ d₁ d₂,
        qC (c3 0 (n + 1) d₀ d₁ d₂) * y₀ ^ d₀ * y₁ ^ d₁ * y₂ ^ d₂ =
          (∑ n₁ ∈ Finset.range (n + 1),
            qC (if 2 ≤ d₀ then ∑ a ∈ Finset.range (d₀ - 1),
              c1 0 n₁ a * c3 0 (n - n₁) (d₀ - 2 - a) d₁ d₂ else 0) * y₀ ^ d₀ * y₁ ^ d₁ * y₂ ^ d₂) +
          (∑ n₁ ∈ Finset.range (n + 1),
            qC (if 2 ≤ d₀ then ∑ a ∈ Finset.range (d₀ - 1),
              c3 0 n₁ a d₁ d₂ * c1 0 (n - n₁) (d₀ - 2 - a) else 0) * y₀ ^ d₀ * y₁ ^ d₁ * y₂ ^ d₂) +
          (∑ n₁ ∈ Finset.range (n + 1),
            qC (if 2 ≤ d₀ then ∑ a ∈ Finset.range (d₀ - 1),
              c2 0 n₁ a d₁ * c2 0 (n - n₁) (d₀ - 2 - a) d₂ else 0) * y₀ ^ d₀ * y₁ ^ d₁ * y₂ ^ d₂) +
          (∑ n₁ ∈ Finset.range (n + 1),
            qC (if 2 ≤ d₀ then ∑ a ∈ Finset.range (d₀ - 1),
              c2 0 n₁ a d₂ * c2 0 (n - n₁) (d₀ - 2 - a) d₁ else 0) * y₀ ^ d₀ * y₁ ^ d₁ * y₂ ^ d₂) +
          qC (if 1 ≤ d₀ then ∑ m ∈ Finset.Ico (d₀ - 1) (2 * n + 1), c3 0 n m d₁ d₂ else 0) *
            y₀ ^ d₀ * y₁ ^ d₁ * y₂ ^ d₂ +
          qC (if 1 ≤ d₀ then (d₁ : ℚ) * c2 0 n (d₀ + d₁ - 2) d₂ else 0) *
            y₀ ^ d₀ * y₁ ^ d₁ * y₂ ^ d₂ +
          qC (if 1 ≤ d₀ then (d₂ : ℚ) * c2 0 n (d₀ + d₂ - 2) d₁ else 0) *
            y₀ ^ d₀ * y₁ ^ d₁ * y₂ ^ d₂ := by
      intro d₀ d₁ d₂
      let ds : ℕ → ℕ := fun i ↦ if i = 1 then d₁ else d₂
      have hr := markedMapCount_succ 0 n {1, 2} d₀ ds (j₀ := 3) (by decide)
      have hr1 : Finset.range (0 + 1) = {0} := by decide
      simp only [hr1, Finset.sum_singleton, Nat.sub_zero, hpow,
        Finset.sum_insert (by decide : (∅ : Finset ℕ) ∉ ({{1}, {2}, {1, 2}} : Finset (Finset ℕ))),
        Finset.sum_insert (by decide : ({1} : Finset ℕ) ∉ ({{2}, {1, 2}} : Finset (Finset ℕ))),
        Finset.sum_pair (by decide : ({2} : Finset ℕ) ≠ {1, 2}),
        hS12, hS1, hS2, hS0, show ¬(1 ≤ 0) by omega, false_and, ↓reduceIte, add_zero,
        Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), he1, he2] at hr
      change qC (markedMapCount 0 (n + 1) {1, 2} d₀ ds) * y₀ ^ d₀ * y₁ ^ d₁ * y₂ ^ d₂ = _
      rw [hr]
      have hds1 : ds 1 = d₁ := by simp [ds]
      have hds2 : ds 2 = d₂ := by simp [ds]
      have h1 : ∀ k a, markedMapCount 0 k ∅ a ds = c1 0 k a := fun k a ↦
        markedMapCount_congr (by simp)
      have h2 : ∀ k a, markedMapCount 0 k {1} a ds = c2 0 k a d₁ := fun k a ↦ by
        rw [markedMapCount_singleton_eq, hds1]
      have h3 : ∀ k a, markedMapCount 0 k {2} a ds = c2 0 k a d₂ := fun k a ↦ by
        rw [markedMapCount_singleton_eq, hds2]
      simp only [h1, h2, h3, hds1, hds2]
      have hT1 : (if 2 ≤ d₀ then
          ∑ n₁ ∈ Finset.range (n + 1),
            ((∑ a ∈ Finset.range (d₀ - 1), c1 0 n₁ a * c3 0 (n - n₁) (d₀ - 2 - a) d₁ d₂) +
             ((∑ a ∈ Finset.range (d₀ - 1), c2 0 n₁ a d₁ * c2 0 (n - n₁) (d₀ - 2 - a) d₂) +
              ((∑ a ∈ Finset.range (d₀ - 1), c2 0 n₁ a d₂ * c2 0 (n - n₁) (d₀ - 2 - a) d₁) +
               (∑ a ∈ Finset.range (d₀ - 1), c3 0 n₁ a d₁ d₂ * c1 0 (n - n₁) (d₀ - 2 - a)))))
          else 0) =
          ((∑ n₁ ∈ Finset.range (n + 1), if 2 ≤ d₀ then ∑ a ∈ Finset.range (d₀ - 1),
              c1 0 n₁ a * c3 0 (n - n₁) (d₀ - 2 - a) d₁ d₂ else 0) +
           (∑ n₁ ∈ Finset.range (n + 1), if 2 ≤ d₀ then ∑ a ∈ Finset.range (d₀ - 1),
              c3 0 n₁ a d₁ d₂ * c1 0 (n - n₁) (d₀ - 2 - a) else 0)) +
          ((∑ n₁ ∈ Finset.range (n + 1), if 2 ≤ d₀ then ∑ a ∈ Finset.range (d₀ - 1),
              c2 0 n₁ a d₁ * c2 0 (n - n₁) (d₀ - 2 - a) d₂ else 0) +
           (∑ n₁ ∈ Finset.range (n + 1), if 2 ≤ d₀ then ∑ a ∈ Finset.range (d₀ - 1),
              c2 0 n₁ a d₂ * c2 0 (n - n₁) (d₀ - 2 - a) d₁ else 0)) := by
        split_ifs with hd
        · simp only [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun n₁ _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
        · simp
      rw [show (if 2 ≤ d₀ then ∑ n₁ ∈ Finset.range (n + 1),
          ((∑ a ∈ Finset.range (d₀ - 1),
              c1 0 n₁ a * markedMapCount 0 (n - n₁) {1, 2} (d₀ - 2 - a) ds) +
           ((∑ a ∈ Finset.range (d₀ - 1), c2 0 n₁ a d₁ * c2 0 (n - n₁) (d₀ - 2 - a) d₂) +
            ((∑ a ∈ Finset.range (d₀ - 1), c2 0 n₁ a d₂ * c2 0 (n - n₁) (d₀ - 2 - a) d₁) +
             (∑ a ∈ Finset.range (d₀ - 1),
              markedMapCount 0 n₁ {1, 2} a ds * c1 0 (n - n₁) (d₀ - 2 - a)))))
          else 0) =
          ((∑ n₁ ∈ Finset.range (n + 1), if 2 ≤ d₀ then ∑ a ∈ Finset.range (d₀ - 1),
              c1 0 n₁ a * c3 0 (n - n₁) (d₀ - 2 - a) d₁ d₂ else 0) +
           (∑ n₁ ∈ Finset.range (n + 1), if 2 ≤ d₀ then ∑ a ∈ Finset.range (d₀ - 1),
              c3 0 n₁ a d₁ d₂ * c1 0 (n - n₁) (d₀ - 2 - a) else 0)) +
          ((∑ n₁ ∈ Finset.range (n + 1), if 2 ≤ d₀ then ∑ a ∈ Finset.range (d₀ - 1),
              c2 0 n₁ a d₁ * c2 0 (n - n₁) (d₀ - 2 - a) d₂ else 0) +
           (∑ n₁ ∈ Finset.range (n + 1), if 2 ≤ d₀ then ∑ a ∈ Finset.range (d₀ - 1),
              c2 0 n₁ a d₂ * c2 0 (n - n₁) (d₀ - 2 - a) d₁ else 0)) from hT1]
      have hT4 : (if 1 ≤ d₀ then (d₁ : ℚ) * c2 0 n (d₀ + d₁ - 2) d₂ +
          (d₂ : ℚ) * c2 0 n (d₀ + d₂ - 2) d₁ else 0) =
          (if 1 ≤ d₀ then (d₁ : ℚ) * c2 0 n (d₀ + d₁ - 2) d₂ else 0) +
          (if 1 ≤ d₀ then (d₂ : ℚ) * c2 0 n (d₀ + d₂ - 2) d₁ else 0) := by
        split_ifs <;> ring
      rw [hT4]
      have h3m : ∀ m, markedMapCount 0 n {1, 2} m ds = c3 0 n m d₁ d₂ := fun _ ↦ rfl
      simp only [h3m, qC_add, qC_sum, Finset.sum_mul, add_mul]
      ring
    conv_lhs => arg 2; rw [poly3_def]
    simp_rw [hrec, Finset.sum_add_distrib]
    rw [mul_add, mul_add, mul_add, mul_add, mul_add, mul_add, bridge_13_sum, bridge_31_sum,
      bridge_22_sum, bridge_22_rev, unmarked_3_sum, marked_3_split1, marked_3_split2]
    ring
  have heq : (y₀ - 1) * mapSeries3 0 x y₀ y₁ y₂ =
      x * (y₀ - 1) * (2 * y₀ ^ 2 * mapSeries1 0 x y₀ * mapSeries3 0 x y₀ y₁ y₂) +
      x * (y₀ - 1) * (2 * y₀ ^ 2 * mapSeries2 0 x y₀ y₁ * mapSeries2 0 x y₀ y₂) +
      x * (y₀ ^ 2 * mapSeries3 0 x y₀ y₁ y₂ - y₀ * mapSeries3 0 x 1 y₁ y₂) +
      x * (y₀ - 1) * splitSeries (fun n m ↦ ∑ d₂ ∈ Finset.range (2 * n + 1),
        qC (c2 0 n m d₂) * y₂ ^ d₂) x y₀ y₁ +
      x * (y₀ - 1) * splitSeries (fun n m ↦ ∑ d₁ ∈ Finset.range (2 * n + 1),
        qC (c2 0 n m d₁) * y₁ ^ d₁) x y₀ y₂ := by
    rw [hshift, evalAtX_congr x hstep, evalAtX_add, evalAtX_add, evalAtX_add, evalAtX_add,
      evalAtX_sub, evalAtX_mul_left hx, evalAtX_mul_left hx, evalAtX_mul_left hx,
      evalAtX_mul_left hx, evalAtX_mul_left hx, evalAtX_mul_left hx, evalAtX_mul_left hx,
      evalAtX_mul_left hx,
      evalAtX_cauchy hx (fun n ↦ poly1 0 n y₀) (fun n ↦ poly3 0 n y₀ y₁ y₂),
      evalAtX_cauchy hx (fun n ↦ poly2 0 n y₀ y₁) (fun n ↦ poly2 0 n y₀ y₂)]
    change x * ((y₀ - 1) * (2 * y₀ ^ 2 * (mapSeries1 0 x y₀ * mapSeries3 0 x y₀ y₁ y₂)) +
      (y₀ - 1) * (2 * y₀ ^ 2 * (mapSeries2 0 x y₀ y₁ * mapSeries2 0 x y₀ y₂)) +
      (y₀ ^ 2 * mapSeries3 0 x y₀ y₁ y₂ - y₀ * mapSeries3 0 x 1 y₁ y₂) +
      (y₀ - 1) * splitSeries (fun n m ↦ ∑ d₂ ∈ Finset.range (2 * n + 1),
        qC (c2 0 n m d₂) * y₂ ^ d₂) x y₀ y₁ +
      (y₀ - 1) * splitSeries (fun n m ↦ ∑ d₁ ∈ Finset.range (2 * n + 1),
        qC (c2 0 n m d₁) * y₁ ^ d₁) x y₀ y₂) = _
    ring
  calc
    (2 * x * y₀ ^ 2 * (y₀ - 1) * mapSeries1 0 x y₀ + (x * y₀ ^ 2 - y₀ + 1)) *
        mapSeries3 0 x y₀ y₁ y₂
      = (x * (y₀ - 1) * (2 * y₀ ^ 2 * mapSeries1 0 x y₀ * mapSeries3 0 x y₀ y₁ y₂) +
          x * (y₀ - 1) * (2 * y₀ ^ 2 * mapSeries2 0 x y₀ y₁ * mapSeries2 0 x y₀ y₂) +
          x * (y₀ ^ 2 * mapSeries3 0 x y₀ y₁ y₂ - y₀ * mapSeries3 0 x 1 y₁ y₂) +
          x * (y₀ - 1) * splitSeries (fun n m ↦ ∑ d₂ ∈ Finset.range (2 * n + 1),
            qC (c2 0 n m d₂) * y₂ ^ d₂) x y₀ y₁ +
          x * (y₀ - 1) * splitSeries (fun n m ↦ ∑ d₁ ∈ Finset.range (2 * n + 1),
            qC (c2 0 n m d₁) * y₁ ^ d₁) x y₀ y₂) -
        (y₀ - 1) * mapSeries3 0 x y₀ y₁ y₂ +
        (x * y₀ * mapSeries3 0 x 1 y₁ y₂ -
          x * (y₀ - 1) *
            (2 * y₀ ^ 2 * mapSeries2 0 x y₀ y₁ * mapSeries2 0 x y₀ y₂ +
              splitSeries (fun n m ↦ ∑ d₂ ∈ Finset.range (2 * n + 1),
                qC (c2 0 n m d₂) * y₂ ^ d₂) x y₀ y₁ +
              splitSeries (fun n m ↦ ∑ d₁ ∈ Finset.range (2 * n + 1),
                qC (c2 0 n m d₁) * y₁ ^ d₁) x y₀ y₂)) := by ring
    _ = _ := by rw [← heq, sub_self, zero_add]

/-- **Equation 5 (`g = 1, S = {1}`)**: toroidal 2-marked Tutte functional equation. -/
theorem tutte_eq_1_2 {x : A⟦X⟧} (hx : PowerSeries.constantCoeff x = 0) (y₀ y₁ : A⟦X⟧) :
    (2 * x * y₀ ^ 2 * (y₀ - 1) * mapSeries1 0 x y₀ + (x * y₀ ^ 2 - y₀ + 1)) *
        mapSeries2 1 x y₀ y₁ =
      x * y₀ * mapSeries2 1 x 1 y₁ -
        x * (y₀ - 1) *
          (y₀ ^ 2 * (2 * mapSeries2 0 x y₀ y₁ * mapSeries1 1 x y₀ +
              mapSeries3 0 x y₀ y₁ y₀) +
            splitSeries (fun n m ↦ qC (c1 1 n m)) x y₀ y₁) := by
  have hshift : (y₀ - 1) * mapSeries2 1 x y₀ y₁ =
      x * evalAtX x (fun n ↦ (y₀ - 1) * poly2 1 (n + 1) y₀ y₁) := by
    rw [mapSeries2_def, evalAtX_shift hx, poly2_zero, zero_add,
      show (y₀ - 1) * (x * evalAtX x (fun n ↦ poly2 1 (n + 1) y₀ y₁)) =
        x * ((y₀ - 1) * evalAtX x (fun n ↦ poly2 1 (n + 1) y₀ y₁)) by ring,
      ← evalAtX_mul_left hx]
  have hstep : ∀ n : ℕ, (y₀ - 1) * poly2 1 (n + 1) y₀ y₁ =
      (y₀ - 1) * (2 * y₀ ^ 2 * ∑ n₁ ∈ Finset.range (n + 1),
        poly1 0 n₁ y₀ * poly2 1 (n - n₁) y₀ y₁) +
      (y₀ - 1) * (2 * y₀ ^ 2 * ∑ n₁ ∈ Finset.range (n + 1),
        poly1 1 n₁ y₀ * poly2 0 (n - n₁) y₀ y₁) +
      (y₀ - 1) * (y₀ ^ 2 * poly3 0 n y₀ y₁ y₀) +
      (y₀ ^ 2 * poly2 1 n y₀ y₁ - y₀ * poly2 1 n 1 y₁) +
      (y₀ - 1) * ∑ m ∈ Finset.range (2 * n + 1), qC (c1 1 n m) * splitKernel m y₀ y₁ := by
    intro n
    have hr2 : Finset.range 2 = {0, 1} := by decide
    have hpow : ({1} : Finset ℕ).powerset = {∅, {1}} := by decide
    have hins : insert (2 : ℕ) ({1} : Finset ℕ) = {1, 2} := by decide
    have hrec : ∀ d₀ d₁,
        qC (c2 1 (n + 1) d₀ d₁) * y₀ ^ d₀ * y₁ ^ d₁ =
          (∑ n₁ ∈ Finset.range (n + 1),
            qC (if 2 ≤ d₀ then ∑ a ∈ Finset.range (d₀ - 1),
              c1 0 n₁ a * c2 1 (n - n₁) (d₀ - 2 - a) d₁ else 0) * y₀ ^ d₀ * y₁ ^ d₁) +
          (∑ n₁ ∈ Finset.range (n + 1),
            qC (if 2 ≤ d₀ then ∑ a ∈ Finset.range (d₀ - 1),
              c2 1 n₁ a d₁ * c1 0 (n - n₁) (d₀ - 2 - a) else 0) * y₀ ^ d₀ * y₁ ^ d₁) +
          (∑ n₁ ∈ Finset.range (n + 1),
            qC (if 2 ≤ d₀ then ∑ a ∈ Finset.range (d₀ - 1),
              c1 1 n₁ a * c2 0 (n - n₁) (d₀ - 2 - a) d₁ else 0) * y₀ ^ d₀ * y₁ ^ d₁) +
          (∑ n₁ ∈ Finset.range (n + 1),
            qC (if 2 ≤ d₀ then ∑ a ∈ Finset.range (d₀ - 1),
              c2 0 n₁ a d₁ * c1 1 (n - n₁) (d₀ - 2 - a) else 0) * y₀ ^ d₀ * y₁ ^ d₁) +
          qC (if 2 ≤ d₀ then ∑ a ∈ Finset.range (d₀ - 1),
            c3 0 n a d₁ (d₀ - 2 - a) else 0) * y₀ ^ d₀ * y₁ ^ d₁ +
          qC (if 1 ≤ d₀ then ∑ m ∈ Finset.Ico (d₀ - 1) (2 * n + 1), c2 1 n m d₁ else 0) *
            y₀ ^ d₀ * y₁ ^ d₁ +
          qC (if 1 ≤ d₀ then (d₁ : ℚ) * c1 1 n (d₀ + d₁ - 2) else 0) * y₀ ^ d₀ * y₁ ^ d₁ := by
      intro d₀ d₁
      have hr := markedMapCount_succ 1 n {1} d₀ (fun _ ↦ d₁) (j₀ := 2) (by decide)
      simp only [hr2, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), Nat.sub_zero, Nat.sub_self, hpow,
        Finset.sum_pair (by decide : (∅ : Finset ℕ) ≠ {1}), Finset.sdiff_empty,
        Finset.sdiff_self, le_refl, true_and, hins, Finset.sum_singleton,
        Finset.erase_singleton] at hr
      change qC (markedMapCount 1 (n + 1) {1} d₀ (fun _ ↦ d₁)) * y₀ ^ d₀ * y₁ ^ d₁ = _
      rw [hr]
      have h1 : ∀ g' k a, markedMapCount g' k ∅ a (fun _ ↦ d₁) = c1 g' k a := fun g' k a ↦
        markedMapCount_congr (by simp)
      simp only [h1]
      have hT1 : (if 2 ≤ d₀ then
          ∑ n₁ ∈ Finset.range (n + 1),
            (((∑ a ∈ Finset.range (d₀ - 1), c1 0 n₁ a * c2 1 (n - n₁) (d₀ - 2 - a) d₁) +
              (∑ a ∈ Finset.range (d₀ - 1), c2 0 n₁ a d₁ * c1 1 (n - n₁) (d₀ - 2 - a))) +
             ((∑ a ∈ Finset.range (d₀ - 1), c1 1 n₁ a * c2 0 (n - n₁) (d₀ - 2 - a) d₁) +
              (∑ a ∈ Finset.range (d₀ - 1), c2 1 n₁ a d₁ * c1 0 (n - n₁) (d₀ - 2 - a))))
          else 0) =
          ((∑ n₁ ∈ Finset.range (n + 1), if 2 ≤ d₀ then ∑ a ∈ Finset.range (d₀ - 1),
              c1 0 n₁ a * c2 1 (n - n₁) (d₀ - 2 - a) d₁ else 0) +
           (∑ n₁ ∈ Finset.range (n + 1), if 2 ≤ d₀ then ∑ a ∈ Finset.range (d₀ - 1),
              c2 1 n₁ a d₁ * c1 0 (n - n₁) (d₀ - 2 - a) else 0)) +
          ((∑ n₁ ∈ Finset.range (n + 1), if 2 ≤ d₀ then ∑ a ∈ Finset.range (d₀ - 1),
              c1 1 n₁ a * c2 0 (n - n₁) (d₀ - 2 - a) d₁ else 0) +
           (∑ n₁ ∈ Finset.range (n + 1), if 2 ≤ d₀ then ∑ a ∈ Finset.range (d₀ - 1),
              c2 0 n₁ a d₁ * c1 1 (n - n₁) (d₀ - 2 - a) else 0)) := by
        split_ifs with hd
        · simp only [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun n₁ _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
        · simp
      have hT2 : (if 2 ≤ d₀ then
          ∑ a ∈ Finset.range (d₀ - 1),
            markedMapCount 0 n {1, 2} a (Function.update (fun _ ↦ d₁) 2 (d₀ - 2 - a)) else 0) =
          if 2 ≤ d₀ then ∑ a ∈ Finset.range (d₀ - 1), c3 0 n a d₁ (d₀ - 2 - a) else 0 := by
        split_ifs with hd
        · refine Finset.sum_congr rfl fun a _ ↦ markedMapCount_congr fun i hi ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hi
            rcases hi with rfl | rfl <;> simp
        · rfl
      change qC ((((if 2 ≤ d₀ then ∑ n₁ ∈ Finset.range (n + 1),
          (((∑ a ∈ Finset.range (d₀ - 1), c1 0 n₁ a * c2 1 (n - n₁) (d₀ - 2 - a) d₁) +
            (∑ a ∈ Finset.range (d₀ - 1), c2 0 n₁ a d₁ * c1 1 (n - n₁) (d₀ - 2 - a))) +
           ((∑ a ∈ Finset.range (d₀ - 1), c1 1 n₁ a * c2 0 (n - n₁) (d₀ - 2 - a) d₁) +
            (∑ a ∈ Finset.range (d₀ - 1), c2 1 n₁ a d₁ * c1 0 (n - n₁) (d₀ - 2 - a))))
          else 0) +
        (if 2 ≤ d₀ then ∑ a ∈ Finset.range (d₀ - 1),
          markedMapCount 0 n {1, 2} a (Function.update (fun _ ↦ d₁) 2 (d₀ - 2 - a)) else 0)) +
        (if 1 ≤ d₀ then ∑ m ∈ Finset.Ico (d₀ - 1) (2 * n + 1), c2 1 n m d₁ else 0)) +
        (if 1 ≤ d₀ then (d₁ : ℚ) * c1 1 n (d₀ + d₁ - 2) else 0)) * y₀ ^ d₀ * y₁ ^ d₁ = _
      rw [hT1, hT2]
      simp only [qC_add, qC_sum, Finset.sum_mul, add_mul]
      ring
    have hH :
        ∑ d₀ ∈ Finset.range (2 * (n + 1) + 1), ∑ d₁ ∈ Finset.range (2 * (n + 1) + 1),
            qC (if 2 ≤ d₀ then ∑ a ∈ Finset.range (d₀ - 1),
              c3 0 n a d₁ (d₀ - 2 - a) else 0) * y₀ ^ d₀ * y₁ ^ d₁ =
          y₀ ^ 2 * poly3 0 n y₀ y₁ y₀ := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul]
      rw [← Finset.sum_subset (Finset.range_mono (by omega : 2 * n + 1 ≤ 2 * (n + 1) + 1))]
      · have h1 : ∀ d₁ ∈ Finset.range (2 * n + 1),
            (∑ d₀ ∈ Finset.range (2 * (n + 1) + 1),
              qC (if 2 ≤ d₀ then ∑ a ∈ Finset.range (d₀ - 1),
                c3 0 n a d₁ (d₀ - 2 - a) else 0) * y₀ ^ d₀) * y₁ ^ d₁ =
            y₀ ^ 2 * ∑ a ∈ Finset.range (2 * n + 1), ∑ b ∈ Finset.range (2 * n + 1),
              qC (c3 0 n a d₁ b) * y₀ ^ a * y₁ ^ d₁ * y₀ ^ b := by
          intro d₁ _
          rw [poly_term2 (fun a b ↦ c3 0 n a d₁ b)
            (fun a b hab ↦ markedMapCount_eq_zero_of_add_gt 0 n (j := 2) (by decide)
              (by simpa using hab)) y₀, mul_assoc, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ by ring
        rw [poly3_def, Finset.sum_congr rfl h1, ← Finset.mul_sum, Finset.sum_comm]
      · intro d₁ _ hd₁_not
        have hgt : 2 * n < d₁ := by simp only [Finset.mem_range] at hd₁_not; omega
        have hz : ∀ a b, c3 0 n a d₁ b = 0 := fun a b ↦
          markedMapCount_eq_zero_of_mem_gt 0 n (j := 1) (by decide) a (by simpa using hgt)
        simp [hz]
    conv_lhs => arg 2; rw [poly2_def]
    simp_rw [hrec, Finset.sum_add_distrib]
    rw [mul_add, mul_add, mul_add, mul_add, mul_add, mul_add,
      bridge_12_sum, bridge_21_sum, bridge_12_sum, bridge_21_sum, hH, unmarked_2_sum,
      poly_term4 (c1 1 n) (fun m hm ↦ markedMapCount_eq_zero_of_gt 1 n ∅ hm _) y₀ y₁]
    ring
  have heq : (y₀ - 1) * mapSeries2 1 x y₀ y₁ =
      x * (y₀ - 1) * (2 * y₀ ^ 2 * mapSeries1 0 x y₀ * mapSeries2 1 x y₀ y₁) +
      x * (y₀ - 1) * (2 * y₀ ^ 2 * mapSeries1 1 x y₀ * mapSeries2 0 x y₀ y₁) +
      x * (y₀ - 1) * (y₀ ^ 2 * mapSeries3 0 x y₀ y₁ y₀) +
      x * (y₀ ^ 2 * mapSeries2 1 x y₀ y₁ - y₀ * mapSeries2 1 x 1 y₁) +
      x * (y₀ - 1) * splitSeries (fun n m ↦ qC (c1 1 n m)) x y₀ y₁ := by
    rw [hshift, evalAtX_congr x hstep, evalAtX_add, evalAtX_add, evalAtX_add, evalAtX_add,
      evalAtX_sub, evalAtX_mul_left hx, evalAtX_mul_left hx, evalAtX_mul_left hx,
      evalAtX_mul_left hx, evalAtX_mul_left hx, evalAtX_mul_left hx, evalAtX_mul_left hx,
      evalAtX_mul_left hx, evalAtX_mul_left hx,
      evalAtX_cauchy hx (fun n ↦ poly1 0 n y₀) (fun n ↦ poly2 1 n y₀ y₁),
      evalAtX_cauchy hx (fun n ↦ poly1 1 n y₀) (fun n ↦ poly2 0 n y₀ y₁)]
    change x * ((y₀ - 1) * (2 * y₀ ^ 2 * (mapSeries1 0 x y₀ * mapSeries2 1 x y₀ y₁)) +
      (y₀ - 1) * (2 * y₀ ^ 2 * (mapSeries1 1 x y₀ * mapSeries2 0 x y₀ y₁)) +
      (y₀ - 1) * (y₀ ^ 2 * mapSeries3 0 x y₀ y₁ y₀) +
      (y₀ ^ 2 * mapSeries2 1 x y₀ y₁ - y₀ * mapSeries2 1 x 1 y₁) +
      (y₀ - 1) * splitSeries (fun n m ↦ qC (c1 1 n m)) x y₀ y₁) = _
    ring
  calc
    (2 * x * y₀ ^ 2 * (y₀ - 1) * mapSeries1 0 x y₀ + (x * y₀ ^ 2 - y₀ + 1)) *
        mapSeries2 1 x y₀ y₁
      = (x * (y₀ - 1) * (2 * y₀ ^ 2 * mapSeries1 0 x y₀ * mapSeries2 1 x y₀ y₁) +
          x * (y₀ - 1) * (2 * y₀ ^ 2 * mapSeries1 1 x y₀ * mapSeries2 0 x y₀ y₁) +
          x * (y₀ - 1) * (y₀ ^ 2 * mapSeries3 0 x y₀ y₁ y₀) +
          x * (y₀ ^ 2 * mapSeries2 1 x y₀ y₁ - y₀ * mapSeries2 1 x 1 y₁) +
          x * (y₀ - 1) * splitSeries (fun n m ↦ qC (c1 1 n m)) x y₀ y₁) -
        (y₀ - 1) * mapSeries2 1 x y₀ y₁ +
        (x * y₀ * mapSeries2 1 x 1 y₁ -
          x * (y₀ - 1) *
            (y₀ ^ 2 * (2 * mapSeries2 0 x y₀ y₁ * mapSeries1 1 x y₀ +
                mapSeries3 0 x y₀ y₁ y₀) +
              splitSeries (fun n m ↦ qC (c1 1 n m)) x y₀ y₁)) := by ring
    _ = _ := by rw [← heq, sub_self, zero_add]

/-- **Equation 6 (`g = 2, S = ∅`)**: genus-`2` 1-marked Tutte functional equation. -/
theorem tutte_eq_2_1 {x : A⟦X⟧} (hx : PowerSeries.constantCoeff x = 0) (y : A⟦X⟧) :
    (2 * x * y ^ 2 * (y - 1) * mapSeries1 0 x y + (x * y ^ 2 - y + 1)) *
        mapSeries1 2 x y =
      x * y * mapSeries1 2 x 1 -
        x * y ^ 2 * (y - 1) * (mapSeries1 1 x y ^ 2 + mapSeries2 1 x y y) := by
  have hshift : (y - 1) * mapSeries1 2 x y =
      x * evalAtX x (fun n ↦ (y - 1) * poly1 2 (n + 1) y) := by
    rw [mapSeries1_def, evalAtX_shift hx, poly1_zero, ite_eq_right_iff.mpr (by omega), zero_add,
      show (y - 1) * (x * evalAtX x (fun n ↦ poly1 2 (n + 1) y)) =
        x * ((y - 1) * evalAtX x (fun n ↦ poly1 2 (n + 1) y)) by ring,
      ← evalAtX_mul_left hx]
  have hstep : ∀ n : ℕ, (y - 1) * poly1 2 (n + 1) y =
      (y - 1) * (2 * y ^ 2 * ∑ n₁ ∈ Finset.range (n + 1),
        poly1 0 n₁ y * poly1 2 (n - n₁) y) +
      (y - 1) * (y ^ 2 * ∑ n₁ ∈ Finset.range (n + 1),
        poly1 1 n₁ y * poly1 1 (n - n₁) y) +
      (y - 1) * (y ^ 2 * poly2 1 n y y) +
      (y ^ 2 * poly1 2 n y - y * poly1 2 n 1) := by
    intro n
    have hr3 : Finset.range 3 = {0, 1, 2} := by decide
    have hins : insert (1 : ℕ) (∅ : Finset ℕ) = {1} := by decide
    have hrec : ∀ d₀ ∈ Finset.range (2 * (n + 1) + 1),
        qC (c1 2 (n + 1) d₀) * y ^ d₀ =
          (∑ n₁ ∈ Finset.range (n + 1),
            qC (if 2 ≤ d₀ then ∑ a ∈ Finset.range (d₀ - 1),
              c1 0 n₁ a * c1 2 (n - n₁) (d₀ - 2 - a) else 0) * y ^ d₀) +
          (∑ n₁ ∈ Finset.range (n + 1),
            qC (if 2 ≤ d₀ then ∑ a ∈ Finset.range (d₀ - 1),
              c1 2 n₁ a * c1 0 (n - n₁) (d₀ - 2 - a) else 0) * y ^ d₀) +
          (∑ n₁ ∈ Finset.range (n + 1),
            qC (if 2 ≤ d₀ then ∑ a ∈ Finset.range (d₀ - 1),
              c1 1 n₁ a * c1 1 (n - n₁) (d₀ - 2 - a) else 0) * y ^ d₀) +
          qC (if 2 ≤ d₀ then ∑ a ∈ Finset.range (d₀ - 1), c2 1 n a (d₀ - 2 - a) else 0) * y ^ d₀ +
          qC (if 1 ≤ d₀ then ∑ m ∈ Finset.Ico (d₀ - 1) (2 * n + 1), c1 2 n m else 0) * y ^ d₀ := by
      intro d₀ _
      have hr := markedMapCount_succ 2 n ∅ d₀ (fun _ ↦ 0) (j₀ := 1) (by simp)
      simp only [hr3, Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
        Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), Nat.sub_zero, Nat.sub_self,
        show 2 - 1 = 1 by rfl, Finset.powerset_empty, Finset.sum_singleton, Finset.empty_sdiff,
        show (1 : ℕ) ≤ 2 by omega, true_and, hins, Finset.sum_empty, ite_self, add_zero] at hr
      change qC (markedMapCount 2 (n + 1) ∅ d₀ (fun _ ↦ 0)) * y ^ d₀ = _
      rw [hr]
      have hT1 : (if 2 ≤ d₀ then
          ∑ n₁ ∈ Finset.range (n + 1),
            ((∑ a ∈ Finset.range (d₀ - 1), c1 0 n₁ a * c1 2 (n - n₁) (d₀ - 2 - a)) +
             ((∑ a ∈ Finset.range (d₀ - 1), c1 1 n₁ a * c1 1 (n - n₁) (d₀ - 2 - a)) +
              (∑ a ∈ Finset.range (d₀ - 1), c1 2 n₁ a * c1 0 (n - n₁) (d₀ - 2 - a)))) else 0) =
          ((∑ n₁ ∈ Finset.range (n + 1), if 2 ≤ d₀ then ∑ a ∈ Finset.range (d₀ - 1),
              c1 0 n₁ a * c1 2 (n - n₁) (d₀ - 2 - a) else 0) +
           (∑ n₁ ∈ Finset.range (n + 1), if 2 ≤ d₀ then ∑ a ∈ Finset.range (d₀ - 1),
              c1 2 n₁ a * c1 0 (n - n₁) (d₀ - 2 - a) else 0)) +
          (∑ n₁ ∈ Finset.range (n + 1), if 2 ≤ d₀ then ∑ a ∈ Finset.range (d₀ - 1),
              c1 1 n₁ a * c1 1 (n - n₁) (d₀ - 2 - a) else 0) := by
        split_ifs with hd
        · simp only [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun n₁ _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
        · simp
      have hT2 : (if 2 ≤ d₀ then
          ∑ a ∈ Finset.range (d₀ - 1),
            markedMapCount 1 n {1} a (Function.update (fun _ ↦ 0) 1 (d₀ - 2 - a)) else 0) =
          if 2 ≤ d₀ then ∑ a ∈ Finset.range (d₀ - 1), c2 1 n a (d₀ - 2 - a) else 0 := by
        split_ifs with hd
        · refine Finset.sum_congr rfl fun a _ ↦ markedMapCount_congr (by simp)
        · rfl
      change qC (((if 2 ≤ d₀ then ∑ n₁ ∈ Finset.range (n + 1),
          ((∑ a ∈ Finset.range (d₀ - 1), c1 0 n₁ a * c1 2 (n - n₁) (d₀ - 2 - a)) +
           ((∑ a ∈ Finset.range (d₀ - 1), c1 1 n₁ a * c1 1 (n - n₁) (d₀ - 2 - a)) +
            (∑ a ∈ Finset.range (d₀ - 1), c1 2 n₁ a * c1 0 (n - n₁) (d₀ - 2 - a)))) else 0) +
        (if 2 ≤ d₀ then ∑ a ∈ Finset.range (d₀ - 1),
          markedMapCount 1 n {1} a (Function.update (fun _ ↦ 0) 1 (d₀ - 2 - a)) else 0)) +
        (if 1 ≤ d₀ then ∑ m ∈ Finset.Ico (d₀ - 1) (2 * n + 1), c1 2 n m else 0)) * y ^ d₀ = _
      rw [hT1, hT2]
      simp only [qC_add, qC_sum, Finset.sum_mul, add_mul]
    conv_lhs => arg 2; rw [poly1_def]
    rw [Finset.sum_congr rfl hrec, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, Finset.sum_add_distrib, mul_add, mul_add, mul_add, mul_add,
      bridge_11_sum, bridge_11_rev, bridge_11_sum,
      poly_term2 (c2 1 n) (fun a b hab ↦
        markedMapCount_eq_zero_of_add_gt 1 n (Finset.mem_singleton_self 1) hab) y]
    have h3 : (y - 1) * ∑ d₀ ∈ Finset.range (2 * (n + 1) + 1),
        qC (if 1 ≤ d₀ then ∑ m ∈ Finset.Ico (d₀ - 1) (2 * n + 1), c1 2 n m else 0) * y ^ d₀ =
        y ^ 2 * poly1 2 n y - y * poly1 2 n 1 := by
      simpa only [poly1_def, one_pow, mul_one] using poly_term3 n (c1 2 n) y
    rw [h3]
    change _ + _ + _ + (y - 1) * (y ^ 2 * poly2 1 n y y) + _ = _
    ring
  have heq : (y - 1) * mapSeries1 2 x y =
      x * (y - 1) * (2 * y ^ 2 * mapSeries1 0 x y * mapSeries1 2 x y) +
      x * (y - 1) * (y ^ 2 * mapSeries1 1 x y ^ 2) +
      x * (y - 1) * (y ^ 2 * mapSeries2 1 x y y) +
      x * (y ^ 2 * mapSeries1 2 x y - y * mapSeries1 2 x 1) := by
    rw [hshift, evalAtX_congr x hstep, evalAtX_add, evalAtX_add, evalAtX_add, evalAtX_sub,
      evalAtX_mul_left hx, evalAtX_mul_left hx, evalAtX_mul_left hx, evalAtX_mul_left hx,
      evalAtX_mul_left hx, evalAtX_mul_left hx, evalAtX_mul_left hx, evalAtX_mul_left hx,
      evalAtX_cauchy hx (fun n ↦ poly1 0 n y) (fun n ↦ poly1 2 n y),
      evalAtX_cauchy hx (fun n ↦ poly1 1 n y) (fun n ↦ poly1 1 n y)]
    change x * ((y - 1) * (2 * y ^ 2 * (mapSeries1 0 x y * mapSeries1 2 x y)) +
      (y - 1) * (y ^ 2 * (mapSeries1 1 x y * mapSeries1 1 x y)) +
      (y - 1) * (y ^ 2 * mapSeries2 1 x y y) +
      (y ^ 2 * mapSeries1 2 x y - y * mapSeries1 2 x 1)) = _
    ring
  calc
    (2 * x * y ^ 2 * (y - 1) * mapSeries1 0 x y + (x * y ^ 2 - y + 1)) * mapSeries1 2 x y
      = (x * (y - 1) * (2 * y ^ 2 * mapSeries1 0 x y * mapSeries1 2 x y) +
          x * (y - 1) * (y ^ 2 * mapSeries1 1 x y ^ 2) +
          x * (y - 1) * (y ^ 2 * mapSeries2 1 x y y) +
          x * (y ^ 2 * mapSeries1 2 x y - y * mapSeries1 2 x 1)) -
        (y - 1) * mapSeries1 2 x y +
        (x * y * mapSeries1 2 x 1 -
          x * y ^ 2 * (y - 1) * (mapSeries1 1 x y ^ 2 + mapSeries2 1 x y y)) := by ring
    _ = _ := by rw [← heq, sub_self, zero_add]

end FunctionalEquations

end PaperLib.RootedMap
