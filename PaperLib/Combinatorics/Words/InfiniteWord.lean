module

public import PaperLib.GroupTheory.Growth.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Set.Card

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Interval.Finset.Nat

/-!
# Infinite Words, Complexity Functions, Morse–Hedlund, Recurrence, and Occurrence Counts

Reusable combinatorics on one-sided (`ℕ → α`) and bi-infinite (`ℤ → α`) words over an alphabet `α`:
asymptotic dominance/equivalence on `ℕ → ℕ` bridged to `Group.GrowthLe`/`Group.GrowthEquiv`,
subexponential and polynomially bounded growth regimes, discrete derivatives, subword complexity,
recurrence and quantitative recurrence functions, the one-sided and bi-infinite Morse–Hedlund
theorems, finite-word occurrence counts and frequencies, and nontrivial separation witnesses.

## Main declarations

* `AsymptoticDominates`, `AsymptoticEquiv`, `asymptoticDominates_of_growthLe`,
  `growthLe_iff_asymptoticDominates`, `growthEquiv_iff_asymptoticEquiv`, `IsSubexponentialSeq`,
  `isSubexponentialSeq_iff_tendsto_root`, `IsPolynomiallyBounded`.
* `discreteDeriv`, `sum_discreteDeriv_eq_sub`, `exists_mem_Ico_le_discreteDeriv`,
  `exists_mem_Ico_le_discreteDeriv_real`.
* `infSlice`, `oneSidedLanguageOfLength`, `oneSidedWordFactors`, `oneSidedComplexity`,
  `IsRecurrentOneSided`, `IsUniformlyRecurrentOneSided`, `IsEventuallyPeriodicOneSided`,
  `IsPeriodicOneSided`, `morse_hedlund_oneSided`.
* `biSlice`, `biLanguageOfLength`, `biLanguage`, `biComplexity`, `IsPeriodicBiInfinite`,
  `IsUniformlyRecurrentBiInfinite`, `biRecurrenceFunctionENat`, `biRecurrenceFunction`,
  `morse_hedlund_biInfinite`.
* `wordOccurrenceCount`, `wordOccurrenceCount_append_ge`, `wordOccurrenceCount_append_le`,
  `wordOccurrenceCount_flatten_ge`, `wordOccurrenceCount_flatten_le`, `wordFrequency`.
-/

@[expose] public section

open Filter

namespace InfiniteWord

/-! ### 1. Asymptotic Dominance, Equivalence, and Growth Regimes -/

section Asymptotic

/-- Eventual asymptotic dominance `f ⪯ g`: `∃ C D > 0, ∀ᶠ n, f n ≤ C * g (D * n)`. -/
def AsymptoticDominates (f g : ℕ → ℕ) : Prop :=
  ∃ C D : ℕ, 0 < C ∧ 0 < D ∧ ∀ᶠ n in Filter.atTop, f n ≤ C * g (D * n)

theorem asymptoticDominates_def (f g : ℕ → ℕ) : AsymptoticDominates f g =
    ∃ C D : ℕ, 0 < C ∧ 0 < D ∧ ∀ᶠ n in Filter.atTop, f n ≤ C * g (D * n) := rfl

@[simp, grind =] theorem asymptoticDominates_iff {f g : ℕ → ℕ} : AsymptoticDominates f g ↔
    ∃ C D : ℕ, 0 < C ∧ 0 < D ∧ ∀ᶠ n in Filter.atTop, f n ≤ C * g (D * n) := Iff.rfl

/-- Eventual asymptotic equivalence `f ~ g`: `AsymptoticDominates f g ∧ AsymptoticDominates g f`. -/
def AsymptoticEquiv (f g : ℕ → ℕ) : Prop := AsymptoticDominates f g ∧ AsymptoticDominates g f

theorem asymptoticEquiv_def (f g : ℕ → ℕ) :
    AsymptoticEquiv f g = (AsymptoticDominates f g ∧ AsymptoticDominates g f) := rfl

@[simp, grind =] theorem asymptoticEquiv_iff {f g : ℕ → ℕ} :
    AsymptoticEquiv f g ↔ AsymptoticDominates f g ∧ AsymptoticDominates g f := Iff.rfl

/-- Eventual pointwise inequality implies `AsymptoticDominates`. -/
theorem AsymptoticDominates.of_eventually_le {f g : ℕ → ℕ}
    (h : ∀ᶠ n in Filter.atTop, f n ≤ g n) : AsymptoticDominates f g :=
  ⟨1, 1, Nat.zero_lt_one, Nat.zero_lt_one, h.mono fun _ hn ↦ by simpa only [one_mul] using hn⟩

/-- Pointwise inequality implies `AsymptoticDominates`. -/
theorem AsymptoticDominates.of_le {f g : ℕ → ℕ} (h : ∀ n : ℕ, f n ≤ g n) :
    AsymptoticDominates f g := AsymptoticDominates.of_eventually_le (Eventually.of_forall h)

/-- Reflexivity of `AsymptoticDominates`. -/
theorem AsymptoticDominates.refl (f : ℕ → ℕ) : AsymptoticDominates f f :=
  AsymptoticDominates.of_le fun _ ↦ le_rfl

/-- Transitivity of `AsymptoticDominates`. -/
theorem AsymptoticDominates.trans {f g h : ℕ → ℕ}
    (hfg : AsymptoticDominates f g) (hgh : AsymptoticDominates g h) : AsymptoticDominates f h := by
  obtain ⟨C₁, D₁, hC₁, hD₁, hf⟩ := hfg; obtain ⟨C₂, D₂, hC₂, hD₂, hg⟩ := hgh
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 hf; obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 hg
  refine ⟨C₁ * C₂, D₁ * D₂, Nat.mul_pos hC₁ hC₂, Nat.mul_pos hD₁ hD₂,
    eventually_atTop.2 ⟨max N₁ N₂, fun n hn ↦ ?_⟩⟩
  have hn₂ : N₂ ≤ D₁ * n := ((le_max_right N₁ N₂).trans hn).trans (Nat.le_mul_of_pos_left n hD₁)
  calc f n ≤ C₁ * g (D₁ * n) := hN₁ n ((le_max_left N₁ N₂).trans hn)
    _ ≤ C₁ * (C₂ * h (D₂ * (D₁ * n))) := Nat.mul_le_mul_left C₁ (hN₂ (D₁ * n) hn₂)
    _ = C₁ * C₂ * h (D₁ * D₂ * n) := by rw [← mul_assoc, ← mul_assoc D₂ D₁ n, mul_comm D₂ D₁]

/-- Left multiplication by a natural scalar preserves `AsymptoticDominates`. -/
theorem AsymptoticDominates.mul_left {f g : ℕ → ℕ} (k : ℕ) (hfg : AsymptoticDominates f g) :
    AsymptoticDominates (fun n ↦ k * f n) g := by
  obtain ⟨C, D, hC, hD, hf⟩ := hfg
  refine ⟨max k 1 * C, D, Nat.mul_pos (le_max_right k 1) hC, hD, hf.mono fun n hn ↦ ?_⟩
  have h1 : k * f n ≤ k * C * g (D * n) := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left k hn
  exact h1.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right C (le_max_left k 1)))

/-- Pointwise addition preserves `AsymptoticDominates` when the target sequences are monotone. -/
theorem AsymptoticDominates.add {f₁ f₂ g₁ g₂ : ℕ → ℕ} (h₁ : AsymptoticDominates f₁ g₁)
    (h₂ : AsymptoticDominates f₂ g₂) (hg₁ : Monotone g₁) (hg₂ : Monotone g₂) :
    AsymptoticDominates (fun n ↦ f₁ n + f₂ n) (fun n ↦ g₁ n + g₂ n) := by
  obtain ⟨C₁, D₁, hC₁, hD₁, hf₁⟩ := h₁; obtain ⟨C₂, D₂, _, _, hf₂⟩ := h₂
  refine ⟨max C₁ C₂, max D₁ D₂, lt_of_lt_of_le hC₁ (le_max_left _ _),
    lt_of_lt_of_le hD₁ (le_max_left _ _), (hf₁.and hf₂).mono fun n ⟨hn₁, hn₂⟩ ↦ ?_⟩
  rw [Nat.mul_add]
  have hm₁ := hg₁ (Nat.mul_le_mul_right n (le_max_left D₁ D₂))
  have hm₂ := hg₂ (Nat.mul_le_mul_right n (le_max_right D₁ D₂))
  exact Nat.add_le_add (hn₁.trans (Nat.mul_le_mul (le_max_left C₁ C₂) hm₁))
    (hn₂.trans (Nat.mul_le_mul (le_max_right C₁ C₂) hm₂))

/-- Reflexivity of `AsymptoticEquiv`. -/
theorem AsymptoticEquiv.refl (f : ℕ → ℕ) : AsymptoticEquiv f f := ⟨.refl f, .refl f⟩

/-- Symmetry of `AsymptoticEquiv`. -/
theorem AsymptoticEquiv.symm {f g : ℕ → ℕ} (h : AsymptoticEquiv f g) : AsymptoticEquiv g f :=
  ⟨h.2, h.1⟩

/-- Transitivity of `AsymptoticEquiv`. -/
theorem AsymptoticEquiv.trans {f g h : ℕ → ℕ} (hfg : AsymptoticEquiv f g)
    (hgh : AsymptoticEquiv g h) : AsymptoticEquiv f h := ⟨hfg.1.trans hgh.1, hgh.2.trans hfg.2⟩

/-- `Group.GrowthLe` implies `AsymptoticDominates`. -/
theorem asymptoticDominates_of_growthLe {f g : ℕ → ℕ} (h : Group.GrowthLe f g) :
    AsymptoticDominates f g := by
  rw [Group.growthLe_iff] at h; obtain ⟨C, hC, hf⟩ := h
  exact ⟨C, C, hC, hC, eventually_atTop.2 ⟨1, hf⟩⟩

/-- For monotone `g` with `1 ≤ g 1`, `Group.GrowthLe f g ↔ AsymptoticDominates f g`. -/
theorem growthLe_iff_asymptoticDominates {f g : ℕ → ℕ} (hg : Monotone g) (hg1 : 1 ≤ g 1) :
    Group.GrowthLe f g ↔ AsymptoticDominates f g := by
  refine ⟨asymptoticDominates_of_growthLe, fun ⟨C, D, _, _, h⟩ ↦ ?_⟩
  rw [Group.growthLe_iff]; obtain ⟨N, hN⟩ := eventually_atTop.1 h
  let M : ℕ := (Finset.Ico 1 N).sup f; let K : ℕ := max (max C D) (max M 1)
  have hK1 : 1 ≤ K := (le_max_right M 1).trans (le_max_right _ _)
  refine ⟨K, hK1, fun n hn ↦ ?_⟩
  by_cases hlt : n < N
  · have hfn : f n ≤ K := (Finset.le_sup (f := f) (Finset.mem_Ico.2 ⟨hn, hlt⟩)).trans
      ((le_max_left M 1).trans (le_max_right _ _))
    exact hfn.trans (by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left K (hg1.trans (hg (Nat.mul_pos hK1 hn))))
  · exact (hN n (Nat.le_of_not_lt hlt)).trans (Nat.mul_le_mul
      ((le_max_left C D).trans (le_max_left _ _))
      (hg (Nat.mul_le_mul_right n ((le_max_right C D).trans (le_max_left _ _)))))

/-- For monotone `f, g` with `1 ≤ f 1` and `1 ≤ g 1`, `Group.GrowthEquiv ↔ AsymptoticEquiv`. -/
theorem growthEquiv_iff_asymptoticEquiv {f g : ℕ → ℕ}
    (hf : Monotone f) (hg : Monotone g) (hf1 : 1 ≤ f 1) (hg1 : 1 ≤ g 1) :
    Group.GrowthEquiv f g ↔ AsymptoticEquiv f g := by
  rw [Group.growthEquiv_iff, asymptoticEquiv_iff,
    growthLe_iff_asymptoticDominates hg hg1, growthLe_iff_asymptoticDominates hf hf1]

/-- A sequence `f : ℕ → ℕ` is subexponential if `∀ c > 1, ∀ᶠ n, (f n : ℝ) < c ^ n`. -/
def IsSubexponentialSeq (f : ℕ → ℕ) : Prop :=
  ∀ c : ℝ, 1 < c → ∀ᶠ n : ℕ in Filter.atTop, (f n : ℝ) < c ^ n

theorem isSubexponentialSeq_def (f : ℕ → ℕ) : IsSubexponentialSeq f =
    ∀ c : ℝ, 1 < c → ∀ᶠ n : ℕ in Filter.atTop, (f n : ℝ) < c ^ n := rfl

@[simp, grind =] theorem isSubexponentialSeq_iff {f : ℕ → ℕ} : IsSubexponentialSeq f ↔
    ∀ c : ℝ, 1 < c → ∀ᶠ n : ℕ in Filter.atTop, (f n : ℝ) < c ^ n := Iff.rfl

/-- For `1 ≤ f n` eventually, `IsSubexponentialSeq f ↔ (f n : ℝ) ^ (1 / n) → 1`. -/
theorem isSubexponentialSeq_iff_tendsto_root {f : ℕ → ℕ} (hf : ∀ᶠ n in Filter.atTop, 1 ≤ f n) :
    IsSubexponentialSeq f ↔
      Tendsto (fun n : ℕ ↦ (f n : ℝ) ^ (1 / (n : ℝ))) Filter.atTop (nhds 1) := by
  refine ⟨fun hsub ↦ tendsto_order.2 ⟨fun a ha ↦ (hf.and (eventually_ge_atTop 1)).mono
      fun n ⟨hfn, _⟩ ↦ ha.trans_le (Real.one_le_rpow (by exact_mod_cast hfn) (by positivity)),
    fun b hb ↦ ((hsub b hb).and (eventually_ge_atTop 1)).mono fun n ⟨hlt, hn⟩ ↦ ?_⟩,
    fun htend c hc ↦ ((htend.eventually (gt_mem_nhds hc)).and (eventually_ge_atTop 1)).mono
      fun n ⟨hlt, hn⟩ ↦ ?_⟩
  · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hpow : ((b ^ n : ℝ) ^ (1 / (n : ℝ))) = b := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), mul_one_div_cancel hn0, Real.rpow_one]
    exact (Real.rpow_lt_rpow (Nat.cast_nonneg _) hlt (by positivity)).trans_eq hpow
  · have hn0 : n ≠ 0 := by omega
    have hlhs : ((f n : ℝ) ^ (1 / (n : ℝ))) ^ n = (f n : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
        one_div_mul_cancel (Nat.cast_ne_zero.2 hn0), Real.rpow_one]
    exact hlhs.symm.trans_lt (pow_lt_pow_left₀ hlt (Real.rpow_nonneg (Nat.cast_nonneg _) _) hn0)

/-- A sequence `f : ℕ → ℕ` is polynomially bounded if `∃ C d, ∀ n ≥ 1, f n ≤ C * n ^ d`. -/
def IsPolynomiallyBounded (f : ℕ → ℕ) : Prop := ∃ C d : ℕ, ∀ n : ℕ, 1 ≤ n → f n ≤ C * n ^ d

theorem isPolynomiallyBounded_def (f : ℕ → ℕ) :
    IsPolynomiallyBounded f = ∃ C d : ℕ, ∀ n : ℕ, 1 ≤ n → f n ≤ C * n ^ d := rfl

@[simp, grind =] theorem isPolynomiallyBounded_iff {f : ℕ → ℕ} :
    IsPolynomiallyBounded f ↔ ∃ C d : ℕ, ∀ n : ℕ, 1 ≤ n → f n ≤ C * n ^ d := Iff.rfl

/-- Every polynomially bounded sequence is subexponential. -/
theorem IsPolynomiallyBounded.isSubexponentialSeq {f : ℕ → ℕ} (hf : IsPolynomiallyBounded f) :
    IsSubexponentialSeq f := by
  obtain ⟨C, d, hCd⟩ := hf; intro c hc
  have ht : Tendsto (fun n : ℕ ↦ (C : ℝ) * ((n : ℝ) ^ d / c ^ n)) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using (tendsto_pow_const_div_const_pow_of_one_lt d hc).const_mul (C : ℝ)
  refine ((ht.eventually (gt_mem_nhds zero_lt_one)).and (eventually_ge_atTop 1)).mono
    fun n ⟨hlt, hn⟩ ↦ ?_
  have hcpos : (0 : ℝ) < c ^ n := pow_pos (by linarith) n
  have hmul := mul_lt_mul_of_pos_right hlt hcpos
  rw [mul_assoc, div_mul_cancel₀ _ hcpos.ne', one_mul] at hmul
  exact (by exact_mod_cast hCd n hn : (f n : ℝ) ≤ (C : ℝ) * (n : ℝ) ^ d).trans_lt hmul

/-- Constant `1` is polynomially bounded. -/
theorem isPolynomiallyBounded_const : IsPolynomiallyBounded (fun _ ↦ 1) :=
  ⟨1, 0, fun _ _ ↦ by simp⟩

/-- Constant `1` is subexponential. -/
theorem isSubexponentialSeq_const : IsSubexponentialSeq (fun _ ↦ 1) :=
  isPolynomiallyBounded_const.isSubexponentialSeq

/-- The identity sequence `n ↦ n` is polynomially bounded. -/
theorem isPolynomiallyBounded_id : IsPolynomiallyBounded (fun n ↦ n) := ⟨1, 1, fun _ _ ↦ by simp⟩

/-- The identity sequence `n ↦ n` is subexponential. -/
theorem isSubexponentialSeq_id : IsSubexponentialSeq (fun n ↦ n) :=
  isPolynomiallyBounded_id.isSubexponentialSeq

/-- The exponential sequence `n ↦ 2 ^ n` is not subexponential. -/
theorem not_isSubexponentialSeq_two_pow : ¬ IsSubexponentialSeq (fun n ↦ 2 ^ n) := fun h ↦ by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h 2 one_lt_two); have hlt := hN N le_rfl; simp at hlt

/-- The exponential sequence `n ↦ 2 ^ n` is not polynomially bounded. -/
theorem not_isPolynomiallyBounded_two_pow : ¬ IsPolynomiallyBounded (fun n ↦ 2 ^ n) :=
  fun h ↦ not_isSubexponentialSeq_two_pow h.isSubexponentialSeq

/-- The exponential sequence `n ↦ 2 ^ n` is not asymptotically dominated by `n ↦ n`. -/
theorem not_asymptoticDominates_two_pow_id :
    ¬ AsymptoticDominates (fun n ↦ 2 ^ n) (fun n ↦ n) := fun h ↦ by
  have hle : Group.GrowthLe (fun n ↦ 2 ^ n) (fun n ↦ n) :=
    (growthLe_iff_asymptoticDominates (fun _ _ h ↦ h) le_rfl).2 h
  rw [Group.growthLe_iff] at hle; obtain ⟨C, _, hC⟩ := hle
  exact not_isPolynomiallyBounded_two_pow
    ⟨C * C, 1, fun n hn ↦ by simpa only [pow_one, mul_assoc] using hC n hn⟩

end Asymptotic

/-! ### 2. Discrete Derivative -/

section DiscreteDeriv

/-- Forward discrete derivative `Δf(n) = f (n + 1) - f n` of `f : ℕ → ℕ`. -/
def discreteDeriv (f : ℕ → ℕ) (n : ℕ) : ℕ := f (n + 1) - f n

theorem discreteDeriv_def (f : ℕ → ℕ) (n : ℕ) : discreteDeriv f n = f (n + 1) - f n := rfl

@[simp, grind =] theorem discreteDeriv_apply (f : ℕ → ℕ) (n : ℕ) :
    discreteDeriv f n = f (n + 1) - f n := rfl

/-- Telescoping sum of `discreteDeriv f` over `Finset.Ico a b` for a monotone sequence `f`. -/
theorem sum_discreteDeriv_eq_sub {f : ℕ → ℕ} (hf : Monotone f) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, discreteDeriv f k = f b - f a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hle ih =>
    rw [Finset.sum_Ico_succ_top hle, ih, discreteDeriv_apply]
    have : f a ≤ f b := hf hle; have : f b ≤ f (b + 1) := hf (by omega); omega

/-- Pigeonhole lower bound for `discreteDeriv f` on `Finset.Ico a b` (natural-number form). -/
theorem exists_mem_Ico_le_discreteDeriv {f : ℕ → ℕ} (hf : Monotone f) {a b M : ℕ}
    (hab : a < b) (hM : M * (b - a) ≤ f b - f a) : ∃ m ∈ Finset.Ico a b, M ≤ discreteDeriv f m := by
  by_contra! h
  have hlt := Finset.sum_lt_sum_of_nonempty ⟨a, Finset.mem_Ico.2 ⟨le_rfl, hab⟩⟩ h
  rw [sum_discreteDeriv_eq_sub hf hab.le, Finset.sum_const, Nat.card_Ico, smul_eq_mul,
    mul_comm] at hlt; omega

/-- Pigeonhole lower bound for `discreteDeriv f` on `Finset.Ico a b` (real-valued form). -/
theorem exists_mem_Ico_le_discreteDeriv_real {f : ℕ → ℕ} (hf : Monotone f) {a b : ℕ} (hab : a < b)
    {r : ℝ} (hr : ((b : ℝ) - (a : ℝ)) * r ≤ (f b : ℝ) - (f a : ℝ)) :
    ∃ m ∈ Finset.Ico a b, r ≤ (discreteDeriv f m : ℝ) := by
  by_contra! h
  have hlt := Finset.sum_lt_sum_of_nonempty ⟨a, Finset.mem_Ico.2 ⟨le_rfl, hab⟩⟩ h
  have hsum : ∑ k ∈ Finset.Ico a b, (discreteDeriv f k : ℝ) = (f b : ℝ) - (f a : ℝ) := by
    rw [← Nat.cast_sum, sum_discreteDeriv_eq_sub hf hab.le, Nat.cast_sub (hf hab.le)]
  rw [hsum, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hab.le] at hlt; linarith

end DiscreteDeriv

/-! ### Shared Private Helpers -/

private lemma complexity_le_card_pow_aux {α : Type*} [Fintype α] {s : Set (List α)} {n : ℕ}
    (hsub : s ⊆ Set.range (List.ofFn : (Fin n → α) → List α)) : s.ncard ≤ Fintype.card α ^ n :=
  (Set.ncard_le_ncard hsub (Set.finite_range _)).trans <| by
    rw [← Set.image_univ]
    exact (Set.ncard_image_le Set.finite_univ).trans_eq (by
      rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin])

private lemma complexity_add_le_aux {α : Type*} {s t u : Set (List α)} (hs : s.Finite)
    (ht : t.Finite) (hsub : u ⊆ (fun p : List α × List α ↦ p.1 ++ p.2) '' (s ×ˢ t)) :
    u.ncard ≤ s.ncard * t.ncard :=
  ((Set.ncard_le_ncard hsub ((hs.prod ht).image _)).trans
    (Set.ncard_image_le (hs.prod ht))).trans_eq Set.ncard_prod

private lemma exists_lt_eq_of_finite_range {β : Type*} {s : Set β} (hs : s.Finite)
    (f : ℕ → β) (hf : ∀ i : ℕ, f i ∈ s) : ∃ a b : ℕ, a < b ∧ f a = f b := by
  have : Finite s := hs.to_subtype
  have hnotinj : ¬ Function.Injective (fun i : ℕ ↦ (⟨f i, hf i⟩ : s)) := fun hinj ↦ by
    have : Finite ℕ := Finite.of_injective _ hinj; exact not_finite ℕ
  rw [Function.Injective] at hnotinj; push Not at hnotinj
  obtain ⟨a, b, hab_eq, hab_ne⟩ := hnotinj
  rcases lt_or_gt_of_ne hab_ne with h | h
  · exact ⟨a, b, h, congrArg Subtype.val hab_eq⟩
  · exact ⟨b, a, h, (congrArg Subtype.val hab_eq).symm⟩

private lemma exists_complexity_succ_eq_of_le {p : ℕ → ℕ} (hp0 : p 0 = 1) (hmono : Monotone p)
    {n : ℕ} (hle : p n ≤ n) : ∃ k < n, p (k + 1) = p k := by
  by_contra! hne
  have hgrow : ∀ k ≤ n, k + 1 ≤ p k := fun k ↦ by
    induction k with
    | zero => intro _; rw [hp0]
    | succ k ih =>
      intro hk; have := ih (by omega); have : p k ≤ p (k + 1) := hmono (by omega)
      have := hne k (by omega); omega
  have := hgrow n le_rfl; omega

/-! ### 3. One-Sided Infinite Words -/

section OneSided

variable {α : Type*}

/-- Contiguous slice `[w i, ..., w (i + n - 1)]` of a one-sided infinite word `w : ℕ → α`. -/
def infSlice (w : ℕ → α) (i n : ℕ) : List α := List.ofFn fun k : Fin n ↦ w (i + k)

theorem infSlice_def (w : ℕ → α) (i n : ℕ) :
    infSlice w i n = List.ofFn fun k : Fin n ↦ w (i + k) := rfl

@[simp, grind =] theorem length_infSlice (w : ℕ → α) (i n : ℕ) :
    (infSlice w i n).length = n := by simp only [infSlice, List.length_ofFn]

@[simp, grind =] theorem infSlice_zero (w : ℕ → α) (i : ℕ) : infSlice w i 0 = [] := rfl

@[simp, grind =] theorem infSlice_one (w : ℕ → α) (i : ℕ) : infSlice w i 1 = [w i] := by
  simp [infSlice]

@[simp, grind =] theorem getElem_infSlice (w : ℕ → α) (i n j : ℕ)
    (hj : j < (infSlice w i n).length) : (infSlice w i n)[j] = w (i + j) := by
  simp only [infSlice, List.getElem_ofFn]

private lemma getElem_infSlice_eq {w : ℕ → α} {i j n : ℕ} (k : ℕ)
    (h : infSlice w i n = infSlice w j n) (hk : k < n) : w (i + k) = w (j + k) := by
  have h1 := congrArg (·[k]?) h
  rw [List.getElem?_eq_getElem (by simp [hk]), List.getElem?_eq_getElem (by simp [hk]),
    getElem_infSlice, getElem_infSlice] at h1
  exact Option.some.inj h1

/-- Prefix truncation of a one-sided contiguous slice. -/
theorem infSlice_take (w : ℕ → α) (i n m : ℕ) : (infSlice w i n).take m = infSlice w i (min m n) :=
  List.ext_getElem (by simp) fun _ _ _ ↦ by simp only [List.getElem_take, getElem_infSlice]

/-- Suffix deletion on a one-sided contiguous slice. -/
theorem infSlice_drop (w : ℕ → α) (i n m : ℕ) :
    (infSlice w i n).drop m = infSlice w (i + m) (n - m) :=
  List.ext_getElem (by simp) fun _ _ _ ↦ by
    simp only [List.getElem_drop, getElem_infSlice, Nat.add_assoc]

/-- Concatenation splitting of a one-sided contiguous slice. -/
theorem infSlice_add (w : ℕ → α) (i m n : ℕ) :
    infSlice w i (m + n) = infSlice w i m ++ infSlice w (i + m) n := by
  refine List.ext_getElem (by simp) fun j _ _ ↦ ?_
  rw [getElem_infSlice, List.getElem_append]
  split_ifs with hjm
  · rw [getElem_infSlice]
  · rw [getElem_infSlice, length_infSlice] at *; congr 1; omega

/-- The set of length-`n` factors of a one-sided infinite word `w : ℕ → α`. -/
def oneSidedLanguageOfLength (w : ℕ → α) (n : ℕ) : Set (List α) := {u | ∃ i : ℕ, infSlice w i n = u}

theorem oneSidedLanguageOfLength_def (w : ℕ → α) (n : ℕ) :
    oneSidedLanguageOfLength w n = {u | ∃ i : ℕ, infSlice w i n = u} := rfl

@[simp, grind =] theorem mem_oneSidedLanguageOfLength_iff {w : ℕ → α} {n : ℕ} {u : List α} :
    u ∈ oneSidedLanguageOfLength w n ↔ ∃ i : ℕ, infSlice w i n = u := Iff.rfl

/-- Every element of `oneSidedLanguageOfLength w n` has length `n`. -/
theorem length_eq_of_mem_oneSidedLanguageOfLength {w : ℕ → α} {n : ℕ} {u : List α}
    (hu : u ∈ oneSidedLanguageOfLength w n) : u.length = n := by
  obtain ⟨i, rfl⟩ := hu; exact length_infSlice w i n

@[simp] theorem oneSidedLanguageOfLength_zero (w : ℕ → α) :
    oneSidedLanguageOfLength w 0 = {[]} := by
  ext u; simp only [mem_oneSidedLanguageOfLength_iff, infSlice_zero, exists_const,
    Set.mem_singleton_iff, eq_comm]

/-- `oneSidedLanguageOfLength w n` is finite over any finite alphabet. -/
theorem oneSidedLanguageOfLength_finite [Finite α] (w : ℕ → α) (n : ℕ) :
    (oneSidedLanguageOfLength w n).Finite :=
  (Set.finite_range (List.ofFn : (Fin n → α) → List α)).subset fun _ ⟨i, hi⟩ ↦
    ⟨fun k : Fin n ↦ w (i + k), hi⟩

/-- The set of all finite factors of a one-sided infinite word `w : ℕ → α`. -/
def oneSidedWordFactors (w : ℕ → α) : Set (List α) := {u | ∃ i : ℕ, infSlice w i u.length = u}

theorem oneSidedWordFactors_def (w : ℕ → α) :
    oneSidedWordFactors w = {u | ∃ i : ℕ, infSlice w i u.length = u} := rfl

@[simp, grind =] theorem mem_oneSidedWordFactors_iff {w : ℕ → α} {u : List α} :
    u ∈ oneSidedWordFactors w ↔ ∃ i : ℕ, infSlice w i u.length = u := Iff.rfl

/-- Subword complexity `p_w(n)` of a one-sided infinite word `w : ℕ → α`. -/
noncomputable def oneSidedComplexity (w : ℕ → α) (n : ℕ) : ℕ :=
  (oneSidedLanguageOfLength w n).ncard

theorem oneSidedComplexity_def (w : ℕ → α) (n : ℕ) :
    oneSidedComplexity w n = (oneSidedLanguageOfLength w n).ncard := rfl

/-- Complexity at length `0` is `1`. -/
@[simp] theorem oneSidedComplexity_zero (w : ℕ → α) : oneSidedComplexity w 0 = 1 := by
  rw [oneSidedComplexity, oneSidedLanguageOfLength_zero, Set.ncard_singleton]

/-- Complexity is strictly positive over a finite alphabet. -/
theorem oneSidedComplexity_pos [Finite α] (w : ℕ → α) (n : ℕ) : 0 < oneSidedComplexity w n :=
  (Set.ncard_pos (oneSidedLanguageOfLength_finite w n)).2 ⟨infSlice w 0 n, 0, rfl⟩

private lemma take_image_oneSidedLanguageOfLength (w : ℕ → α) {m n : ℕ} (hmn : m ≤ n) :
    List.take m '' oneSidedLanguageOfLength w n = oneSidedLanguageOfLength w m := by
  ext u
  exact ⟨fun ⟨_, ⟨i, hi⟩, h⟩ ↦ ⟨i, by rw [← h, ← hi, infSlice_take, Nat.min_eq_left hmn]⟩,
    fun ⟨i, hi⟩ ↦ ⟨infSlice w i n, ⟨i, rfl⟩, by rw [infSlice_take, Nat.min_eq_left hmn, hi]⟩⟩

/-- One-sided subword complexity over a finite alphabet is monotone. -/
theorem oneSidedComplexity_mono [Finite α] (w : ℕ → α) : Monotone (oneSidedComplexity w) :=
  fun _ _ hmn ↦ by
    rw [oneSidedComplexity, oneSidedComplexity, ← take_image_oneSidedLanguageOfLength w hmn]
    exact Set.ncard_image_le (oneSidedLanguageOfLength_finite w _)

/-- One-sided subword complexity at length `n` is bounded by `|α| ^ n`. -/
theorem oneSidedComplexity_le_card_pow [Fintype α] (w : ℕ → α) (n : ℕ) :
    oneSidedComplexity w n ≤ Fintype.card α ^ n :=
  complexity_le_card_pow_aux fun _ ⟨i, hi⟩ ↦ ⟨fun k : Fin n ↦ w (i + k), hi⟩

/-- Submultiplicativity of one-sided subword complexity over a finite alphabet. -/
theorem oneSidedComplexity_add_le [Finite α] (w : ℕ → α) (m n : ℕ) :
    oneSidedComplexity w (m + n) ≤ oneSidedComplexity w m * oneSidedComplexity w n :=
  complexity_add_le_aux (oneSidedLanguageOfLength_finite w m) (oneSidedLanguageOfLength_finite w n)
    fun _ ⟨i, hi⟩ ↦ ⟨(infSlice w i m, infSlice w (i + m) n), ⟨⟨i, rfl⟩, ⟨i + m, rfl⟩⟩,
      hi ▸ (infSlice_add w i m n).symm⟩

/-- A one-sided word is recurrent if every factor occurs at arbitrarily large positions. -/
def IsRecurrentOneSided (w : ℕ → α) : Prop :=
  ∀ u ∈ oneSidedWordFactors w, ∀ N : ℕ, ∃ i ≥ N, infSlice w i u.length = u

theorem isRecurrentOneSided_def (w : ℕ → α) : IsRecurrentOneSided w =
    ∀ u ∈ oneSidedWordFactors w, ∀ N : ℕ, ∃ i ≥ N, infSlice w i u.length = u := rfl

@[simp, grind =] theorem isRecurrentOneSided_iff {w : ℕ → α} : IsRecurrentOneSided w ↔
    ∀ u ∈ oneSidedWordFactors w, ∀ N : ℕ, ∃ i ≥ N, infSlice w i u.length = u := Iff.rfl

/-- Recurrence is equivalent to every factor having infinitely many occurrence positions. -/
theorem isRecurrentOneSided_iff_infinite {w : ℕ → α} : IsRecurrentOneSided w ↔
    ∀ u ∈ oneSidedWordFactors w, Set.Infinite {i : ℕ | infSlice w i u.length = u} := by
  refine ⟨fun hw u hu hfin ↦ ?_, fun hw u hu N ↦ ?_⟩
  · obtain ⟨i, hiN, hi⟩ := hw u hu (hfin.toFinset.sup id + 1)
    have : i ≤ hfin.toFinset.sup id := Finset.le_sup (f := id) (hfin.mem_toFinset.2 hi); omega
  · obtain ⟨i, hi, hiN⟩ := (hw u hu).exists_gt N; exact ⟨i, hiN.le, hi⟩

/-- A one-sided word is uniformly recurrent if every factor occurs in every window of some length
`R`. -/
def IsUniformlyRecurrentOneSided (w : ℕ → α) : Prop :=
  ∀ u ∈ oneSidedWordFactors w, ∃ R : ℕ, ∀ j : ℕ,
    ∃ i : ℕ, j ≤ i ∧ i + u.length ≤ j + R ∧ infSlice w i u.length = u

theorem isUniformlyRecurrentOneSided_def (w : ℕ → α) : IsUniformlyRecurrentOneSided w =
    ∀ u ∈ oneSidedWordFactors w, ∃ R : ℕ, ∀ j : ℕ,
      ∃ i : ℕ, j ≤ i ∧ i + u.length ≤ j + R ∧ infSlice w i u.length = u := rfl

@[simp, grind =] theorem isUniformlyRecurrentOneSided_iff {w : ℕ → α} :
    IsUniformlyRecurrentOneSided w ↔ ∀ u ∈ oneSidedWordFactors w, ∃ R : ℕ, ∀ j : ℕ,
      ∃ i : ℕ, j ≤ i ∧ i + u.length ≤ j + R ∧ infSlice w i u.length = u := Iff.rfl

/-- Uniform recurrence implies recurrence for one-sided infinite words. -/
theorem IsUniformlyRecurrentOneSided.isRecurrentOneSided {w : ℕ → α}
    (hw : IsUniformlyRecurrentOneSided w) : IsRecurrentOneSided w := fun u hu N ↦ by
  obtain ⟨R, hR⟩ := hw u hu; obtain ⟨i, hji, _, hi⟩ := hR N; exact ⟨i, hji, hi⟩

/-- A one-sided word is eventually periodic if `∃ p > 0, ∃ N, ∀ i ≥ N, w (i + p) = w i`. -/
def IsEventuallyPeriodicOneSided (w : ℕ → α) : Prop :=
  ∃ p : ℕ, 0 < p ∧ ∃ N : ℕ, ∀ i ≥ N, w (i + p) = w i

theorem isEventuallyPeriodicOneSided_def (w : ℕ → α) : IsEventuallyPeriodicOneSided w =
    ∃ p : ℕ, 0 < p ∧ ∃ N : ℕ, ∀ i ≥ N, w (i + p) = w i := rfl

@[simp, grind =] theorem isEventuallyPeriodicOneSided_iff {w : ℕ → α} :
    IsEventuallyPeriodicOneSided w ↔ ∃ p : ℕ, 0 < p ∧ ∃ N : ℕ, ∀ i ≥ N, w (i + p) = w i := Iff.rfl

/-- A one-sided word is strictly periodic if `∃ p > 0, ∀ i, w (i + p) = w i`. -/
def IsPeriodicOneSided (w : ℕ → α) : Prop := ∃ p : ℕ, 0 < p ∧ ∀ i : ℕ, w (i + p) = w i

theorem isPeriodicOneSided_def (w : ℕ → α) :
    IsPeriodicOneSided w = ∃ p : ℕ, 0 < p ∧ ∀ i : ℕ, w (i + p) = w i := rfl

@[simp, grind =] theorem isPeriodicOneSided_iff {w : ℕ → α} :
    IsPeriodicOneSided w ↔ ∃ p : ℕ, 0 < p ∧ ∀ i : ℕ, w (i + p) = w i := Iff.rfl

/-- Strictly periodic one-sided words are eventually periodic. -/
theorem IsPeriodicOneSided.isEventuallyPeriodicOneSided {w : ℕ → α} (hw : IsPeriodicOneSided w) :
    IsEventuallyPeriodicOneSided w := let ⟨p, hp, h⟩ := hw; ⟨p, hp, 0, fun i _ ↦ h i⟩

private lemma oneSided_eq_tail_of_succ_eq [Finite α] (w : ℕ → α) {n : ℕ}
    (h : oneSidedComplexity w (n + 1) = oneSidedComplexity w n)
    {i j : ℕ} (hij : infSlice w i n = infSlice w j n) : ∀ d : ℕ, w (i + d) = w (j + d) := by
  have hinj := Set.injOn_of_ncard_image_eq
    (by rw [take_image_oneSidedLanguageOfLength w (Nat.le_succ n)]; exact h.symm)
    (oneSidedLanguageOfLength_finite w (n + 1))
  have hdet : ∀ a b : ℕ, infSlice w a n = infSlice w b n →
      infSlice w a (n + 1) = infSlice w b (n + 1) := fun a b hab ↦ hinj ⟨a, rfl⟩ ⟨b, rfl⟩ (by
    rw [infSlice_take, infSlice_take, Nat.min_eq_left (Nat.le_succ n), hab])
  have hstep : ∀ d : ℕ, infSlice w (i + d) n = infSlice w (j + d) n := fun d ↦ by
    induction d with
    | zero => simpa using hij
    | succ d ih =>
      simpa only [infSlice_drop, Nat.add_sub_cancel, Nat.add_assoc] using
        congrArg (List.drop 1) (hdet (i + d) (j + d) ih)
  exact fun d ↦ by
    simpa only [Nat.add_zero] using getElem_infSlice_eq 0 (hdet _ _ (hstep d)) (Nat.zero_lt_succ n)

/-- If `oneSidedComplexity w (n + 1) = oneSidedComplexity w n`, then `w` is eventually periodic. -/
theorem eventually_periodic_of_oneSidedComplexity_succ_eq [Finite α] (w : ℕ → α) {n : ℕ}
    (h : oneSidedComplexity w (n + 1) = oneSidedComplexity w n) :
    IsEventuallyPeriodicOneSided w := by
  obtain ⟨a, b, hlt, hab⟩ := exists_lt_eq_of_finite_range (oneSidedLanguageOfLength_finite w n)
    (fun i ↦ infSlice w i n) (fun i ↦ ⟨i, rfl⟩)
  refine ⟨b - a, by omega, a, fun i hi ↦ ?_⟩
  have heq := oneSided_eq_tail_of_succ_eq w h hab (i - a)
  rw [show a + (i - a) = i by omega, show b + (i - a) = i + (b - a) by omega] at heq; exact heq.symm

/-- If `p_w(n + 1) = p_w(n)`, then `oneSidedComplexity w` is constant for all `m ≥ n`. -/
theorem oneSidedComplexity_eq_of_succ_eq [Finite α] (w : ℕ → α) {n : ℕ}
    (h : oneSidedComplexity w (n + 1) = oneSidedComplexity w n) :
    ∀ m ≥ n, oneSidedComplexity w m = oneSidedComplexity w n := fun m hm ↦ by
  have hinj : (oneSidedLanguageOfLength w m).InjOn (List.take n) := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ htake
    rw [infSlice_take, infSlice_take, Nat.min_eq_left hm] at htake
    exact List.ext_getElem (by simp) fun k _ _ ↦ by
      rw [getElem_infSlice, getElem_infSlice]; exact oneSided_eq_tail_of_succ_eq w h htake k
  rw [oneSidedComplexity, oneSidedComplexity, ← take_image_oneSidedLanguageOfLength w hm,
    hinj.ncard_image]

/-- Morse–Hedlund theorem (one-sided): `p_w(n) ≤ n` implies eventually periodic and bounded. -/
theorem morse_hedlund_oneSided [Finite α] (w : ℕ → α) (h : ∃ n : ℕ, oneSidedComplexity w n ≤ n) :
    IsEventuallyPeriodicOneSided w ∧ ∃ B : ℕ, ∀ m : ℕ, oneSidedComplexity w m ≤ B := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨k, _, hk⟩ :=
    exists_complexity_succ_eq_of_le (oneSidedComplexity_zero w) (oneSidedComplexity_mono w) hn
  refine ⟨eventually_periodic_of_oneSidedComplexity_succ_eq w hk, oneSidedComplexity w k,
    fun m ↦ ?_⟩
  by_cases hmk : m ≤ k
  · exact oneSidedComplexity_mono w hmk
  · exact (oneSidedComplexity_eq_of_succ_eq w hk m (by omega)).le

/-- Contrapositive of one-sided Morse–Hedlund: non-eventually-periodic words satisfy `n + 1 ≤ p`. -/
theorem add_one_le_oneSidedComplexity_of_not_eventually_periodic [Finite α] (w : ℕ → α)
    (hw : ¬ IsEventuallyPeriodicOneSided w) (n : ℕ) : n + 1 ≤ oneSidedComplexity w n := by
  by_contra! hlt; exact hw (morse_hedlund_oneSided w ⟨n, by omega⟩).1

/-- A recurrent eventually periodic one-sided word is strictly periodic. -/
theorem isPeriodicOneSided_of_isRecurrent_of_isEventuallyPeriodic {w : ℕ → α}
    (hrec : IsRecurrentOneSided w) (hev : IsEventuallyPeriodicOneSided w) :
    IsPeriodicOneSided w := by
  obtain ⟨p, hp, N, hN⟩ := hev; refine ⟨p, hp, fun i ↦ ?_⟩
  obtain ⟨j, hjN, hj⟩ := hrec (infSlice w i (p + 1)) ⟨i, by simp⟩ N; rw [length_infSlice] at hj
  have h0 : w j = w i := by simpa only [Nat.add_zero] using getElem_infSlice_eq 0 hj (by omega)
  have hp_eq : w (j + p) = w (i + p) := getElem_infSlice_eq p hj (by omega)
  rw [← hp_eq, hN j hjN, h0]

/-- A recurrent one-sided word with `oneSidedComplexity w n ≤ n` is strictly periodic. -/
theorem isPeriodicOneSided_of_isRecurrentOneSided_of_complexity_le [Finite α] (w : ℕ → α)
    (hrec : IsRecurrentOneSided w) {n : ℕ} (hn : oneSidedComplexity w n ≤ n) :
    IsPeriodicOneSided w :=
  isPeriodicOneSided_of_isRecurrent_of_isEventuallyPeriodic hrec
    (morse_hedlund_oneSided w ⟨n, hn⟩).1

end OneSided

/-! ### 4. Bi-Infinite Words, Complexity, Recurrence Function, and Morse–Hedlund -/

section BiInfinite

variable {α : Type*}

/-- Contiguous slice `[w i, ..., w (i + n - 1)]` of a bi-infinite word `w : ℤ → α`. -/
def biSlice (w : ℤ → α) (i : ℤ) (n : ℕ) : List α := List.ofFn fun k : Fin n ↦ w (i + (k : ℤ))

theorem biSlice_def (w : ℤ → α) (i : ℤ) (n : ℕ) :
    biSlice w i n = List.ofFn fun k : Fin n ↦ w (i + (k : ℤ)) := rfl

@[simp, grind =] theorem length_biSlice (w : ℤ → α) (i : ℤ) (n : ℕ) :
    (biSlice w i n).length = n := by simp only [biSlice, List.length_ofFn]

@[simp, grind =] theorem biSlice_zero (w : ℤ → α) (i : ℤ) : biSlice w i 0 = [] := rfl

@[simp, grind =] theorem biSlice_one (w : ℤ → α) (i : ℤ) : biSlice w i 1 = [w i] := by
  simp [biSlice]

@[simp, grind =] theorem getElem_biSlice (w : ℤ → α) (i : ℤ) (n j : ℕ)
    (hj : j < (biSlice w i n).length) : (biSlice w i n)[j] = w (i + (j : ℤ)) := by
  simp only [biSlice, List.getElem_ofFn]

private lemma getElem_biSlice_eq {w : ℤ → α} {i j : ℤ} {n : ℕ} (k : ℕ)
    (h : biSlice w i n = biSlice w j n) (hk : k < n) : w (i + (k : ℤ)) = w (j + (k : ℤ)) := by
  have h1 := congrArg (·[k]?) h
  rw [List.getElem?_eq_getElem (by simp [hk]), List.getElem?_eq_getElem (by simp [hk]),
    getElem_biSlice, getElem_biSlice] at h1
  exact Option.some.inj h1

/-- Prefix truncation of a bi-infinite contiguous slice. -/
theorem biSlice_take (w : ℤ → α) (i : ℤ) (n m : ℕ) :
    (biSlice w i n).take m = biSlice w i (min m n) :=
  List.ext_getElem (by simp) fun _ _ _ ↦ by simp only [List.getElem_take, getElem_biSlice]

/-- Suffix deletion on a bi-infinite contiguous slice. -/
theorem biSlice_drop (w : ℤ → α) (i : ℤ) (n m : ℕ) :
    (biSlice w i n).drop m = biSlice w (i + (m : ℤ)) (n - m) :=
  List.ext_getElem (by simp) fun _ _ _ ↦ by
    simp only [List.getElem_drop, getElem_biSlice, Nat.cast_add, add_assoc]

/-- Concatenation splitting of a bi-infinite contiguous slice. -/
theorem biSlice_add (w : ℤ → α) (i : ℤ) (m n : ℕ) :
    biSlice w i (m + n) = biSlice w i m ++ biSlice w (i + (m : ℤ)) n := by
  refine List.ext_getElem (by simp) fun j _ _ ↦ ?_
  rw [getElem_biSlice, List.getElem_append]
  split_ifs with hjm
  · rw [getElem_biSlice]
  · rw [getElem_biSlice, length_biSlice] at *; congr 1; omega

/-- Shift compatibility for bi-infinite contiguous slices. -/
theorem biSlice_shift (w : ℤ → α) (s i : ℤ) (n : ℕ) :
    biSlice (fun k ↦ w (k + s)) i n = biSlice w (i + s) n :=
  List.ext_getElem (by simp) fun _ _ _ ↦ by simp only [getElem_biSlice]; congr 1; ring

/-- The set of length-`n` factors of a bi-infinite word `w : ℤ → α`. -/
def biLanguageOfLength (w : ℤ → α) (n : ℕ) : Set (List α) := {u | ∃ i : ℤ, biSlice w i n = u}

theorem biLanguageOfLength_def (w : ℤ → α) (n : ℕ) :
    biLanguageOfLength w n = {u | ∃ i : ℤ, biSlice w i n = u} := rfl

@[simp, grind =] theorem mem_biLanguageOfLength_iff {w : ℤ → α} {n : ℕ} {u : List α} :
    u ∈ biLanguageOfLength w n ↔ ∃ i : ℤ, biSlice w i n = u := Iff.rfl

/-- Every element of `biLanguageOfLength w n` has length `n`. -/
theorem length_eq_of_mem_biLanguageOfLength {w : ℤ → α} {n : ℕ} {u : List α}
    (hu : u ∈ biLanguageOfLength w n) : u.length = n := by
  obtain ⟨i, rfl⟩ := hu; exact length_biSlice w i n

@[simp] theorem biLanguageOfLength_zero (w : ℤ → α) : biLanguageOfLength w 0 = {[]} := by
  ext u; simp only [mem_biLanguageOfLength_iff, biSlice_zero, exists_const,
    Set.mem_singleton_iff, eq_comm]

/-- `biLanguageOfLength w n` is finite over any finite alphabet. -/
theorem biLanguageOfLength_finite [Finite α] (w : ℤ → α) (n : ℕ) :
    (biLanguageOfLength w n).Finite :=
  (Set.finite_range (List.ofFn : (Fin n → α) → List α)).subset fun _ ⟨i, hi⟩ ↦
    ⟨fun k : Fin n ↦ w (i + (k : ℤ)), hi⟩

/-- Shift invariance of `biLanguageOfLength`. -/
theorem biLanguageOfLength_shift (w : ℤ → α) (s : ℤ) (n : ℕ) :
    biLanguageOfLength (fun k ↦ w (k + s)) n = biLanguageOfLength w n := by
  ext u
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i + s, (biSlice_shift w s i n).symm.trans hi⟩,
    fun ⟨i, hi⟩ ↦ ⟨i - s, by rw [biSlice_shift, sub_add_cancel, hi]⟩⟩

/-- The set of all finite factors of a bi-infinite word `w : ℤ → α`. -/
def biLanguage (w : ℤ → α) : Set (List α) := {u | ∃ i : ℤ, biSlice w i u.length = u}

theorem biLanguage_def (w : ℤ → α) : biLanguage w = {u | ∃ i : ℤ, biSlice w i u.length = u} := rfl

@[simp, grind =] theorem mem_biLanguage_iff {w : ℤ → α} {u : List α} :
    u ∈ biLanguage w ↔ ∃ i : ℤ, biSlice w i u.length = u := Iff.rfl

/-- Shift invariance of `biLanguage`. -/
theorem biLanguage_shift (w : ℤ → α) (s : ℤ) : biLanguage (fun k ↦ w (k + s)) = biLanguage w := by
  ext u; exact Set.ext_iff.1 (biLanguageOfLength_shift w s u.length) u

/-- Subword complexity `p_w(n)` of a bi-infinite word `w : ℤ → α`. -/
noncomputable def biComplexity (w : ℤ → α) (n : ℕ) : ℕ := (biLanguageOfLength w n).ncard

theorem biComplexity_def (w : ℤ → α) (n : ℕ) :
    biComplexity w n = (biLanguageOfLength w n).ncard := rfl

/-- Complexity at length `0` is `1`. -/
@[simp] theorem biComplexity_zero (w : ℤ → α) : biComplexity w 0 = 1 := by
  rw [biComplexity, biLanguageOfLength_zero, Set.ncard_singleton]

/-- Complexity of a bi-infinite word is strictly positive over a finite alphabet. -/
theorem biComplexity_pos [Finite α] (w : ℤ → α) (n : ℕ) : 0 < biComplexity w n :=
  (Set.ncard_pos (biLanguageOfLength_finite w n)).2 ⟨biSlice w 0 n, 0, rfl⟩

private lemma take_image_biLanguageOfLength (w : ℤ → α) {m n : ℕ} (hmn : m ≤ n) :
    List.take m '' biLanguageOfLength w n = biLanguageOfLength w m := by
  ext u
  exact ⟨fun ⟨_, ⟨i, hi⟩, h⟩ ↦ ⟨i, by rw [← h, ← hi, biSlice_take, Nat.min_eq_left hmn]⟩,
    fun ⟨i, hi⟩ ↦ ⟨biSlice w i n, ⟨i, rfl⟩, by rw [biSlice_take, Nat.min_eq_left hmn, hi]⟩⟩

private lemma drop_one_image_biLanguageOfLength (w : ℤ → α) (n : ℕ) :
    List.drop 1 '' biLanguageOfLength w (n + 1) = biLanguageOfLength w n := by
  ext u
  exact ⟨fun ⟨_, ⟨i, hi⟩, h⟩ ↦ ⟨i + 1, by
      rw [← h, ← hi, biSlice_drop, Nat.cast_one, Nat.add_sub_cancel]⟩,
    fun ⟨i, hi⟩ ↦ ⟨biSlice w (i - 1) (n + 1), ⟨i - 1, rfl⟩, by
      rw [biSlice_drop, Nat.cast_one, sub_add_cancel, Nat.add_sub_cancel, hi]⟩⟩

/-- Bi-infinite subword complexity over a finite alphabet is monotone. -/
theorem biComplexity_mono [Finite α] (w : ℤ → α) : Monotone (biComplexity w) := fun _ _ hmn ↦ by
  rw [biComplexity, biComplexity, ← take_image_biLanguageOfLength w hmn]
  exact Set.ncard_image_le (biLanguageOfLength_finite w _)

/-- Bi-infinite subword complexity at length `n` is bounded by `|α| ^ n`. -/
theorem biComplexity_le_card_pow [Fintype α] (w : ℤ → α) (n : ℕ) :
    biComplexity w n ≤ Fintype.card α ^ n :=
  complexity_le_card_pow_aux fun _ ⟨i, hi⟩ ↦ ⟨fun k : Fin n ↦ w (i + (k : ℤ)), hi⟩

/-- Submultiplicativity of bi-infinite subword complexity over a finite alphabet. -/
theorem biComplexity_add_le [Finite α] (w : ℤ → α) (m n : ℕ) :
    biComplexity w (m + n) ≤ biComplexity w m * biComplexity w n :=
  complexity_add_le_aux (biLanguageOfLength_finite w m) (biLanguageOfLength_finite w n)
    fun _ ⟨i, hi⟩ ↦ ⟨(biSlice w i m, biSlice w (i + (m : ℤ)) n), ⟨⟨i, rfl⟩, ⟨i + (m : ℤ), rfl⟩⟩,
      hi ▸ (biSlice_add w i m n).symm⟩

/-- Shift invariance of bi-infinite subword complexity. -/
theorem biComplexity_shift (w : ℤ → α) (s : ℤ) (n : ℕ) :
    biComplexity (fun k ↦ w (k + s)) n = biComplexity w n := by
  rw [biComplexity, biComplexity, biLanguageOfLength_shift]

/-- A bi-infinite word is periodic if `∃ p > 0, ∀ i : ℤ, w (i + p) = w i`. -/
def IsPeriodicBiInfinite (w : ℤ → α) : Prop := ∃ p : ℕ, 0 < p ∧ ∀ i : ℤ, w (i + p) = w i

theorem isPeriodicBiInfinite_def (w : ℤ → α) :
    IsPeriodicBiInfinite w = ∃ p : ℕ, 0 < p ∧ ∀ i : ℤ, w (i + p) = w i := rfl

@[simp, grind =] theorem isPeriodicBiInfinite_iff {w : ℤ → α} :
    IsPeriodicBiInfinite w ↔ ∃ p : ℕ, 0 < p ∧ ∀ i : ℤ, w (i + p) = w i := Iff.rfl

/-- A bi-infinite word is uniformly recurrent if every factor occurs in every window of some fixed
length `R`. -/
def IsUniformlyRecurrentBiInfinite (w : ℤ → α) : Prop :=
  ∀ u ∈ biLanguage w, ∃ R : ℕ, ∀ j : ℤ,
    ∃ i : ℤ, j ≤ i ∧ i + (u.length : ℤ) ≤ j + (R : ℤ) ∧ biSlice w i u.length = u

theorem isUniformlyRecurrentBiInfinite_def (w : ℤ → α) : IsUniformlyRecurrentBiInfinite w =
    ∀ u ∈ biLanguage w, ∃ R : ℕ, ∀ j : ℤ,
      ∃ i : ℤ, j ≤ i ∧ i + (u.length : ℤ) ≤ j + (R : ℤ) ∧ biSlice w i u.length = u := rfl

@[simp, grind =] theorem isUniformlyRecurrentBiInfinite_iff {w : ℤ → α} :
    IsUniformlyRecurrentBiInfinite w ↔ ∀ u ∈ biLanguage w, ∃ R : ℕ, ∀ j : ℤ,
      ∃ i : ℤ, j ≤ i ∧ i + (u.length : ℤ) ≤ j + (R : ℤ) ∧ biSlice w i u.length = u := Iff.rfl

/-- Extended-natural recurrence function `Rec_w(n) ∈ ℕ∞` of a bi-infinite word `w : ℤ → α`. -/
noncomputable def biRecurrenceFunctionENat (w : ℤ → α) (n : ℕ) : ℕ∞ :=
  ⨅ (r : ℕ) (_ : ∀ u ∈ biLanguageOfLength w n, ∀ j : ℤ,
    ∃ i : ℤ, j ≤ i ∧ i + (n : ℤ) ≤ j + (r : ℤ) ∧ biSlice w i n = u), (r : ℕ∞)

theorem biRecurrenceFunctionENat_def (w : ℤ → α) (n : ℕ) : biRecurrenceFunctionENat w n =
    ⨅ (r : ℕ) (_ : ∀ u ∈ biLanguageOfLength w n, ∀ j : ℤ,
      ∃ i : ℤ, j ≤ i ∧ i + (n : ℤ) ≤ j + (r : ℤ) ∧ biSlice w i n = u), (r : ℕ∞) := rfl

/-- Natural-valued recurrence function `Rec_w(n) = (biRecurrenceFunctionENat w n).toNat`. -/
noncomputable def biRecurrenceFunction (w : ℤ → α) (n : ℕ) : ℕ :=
  (biRecurrenceFunctionENat w n).toNat

theorem biRecurrenceFunction_def (w : ℤ → α) (n : ℕ) :
    biRecurrenceFunction w n = (biRecurrenceFunctionENat w n).toNat := rfl

private lemma iInf_enat_eq_natFind {P : ℕ → Prop} [DecidablePred P] (h : ∃ r : ℕ, P r) :
    (⨅ (r : ℕ) (_ : P r), (r : ℕ∞)) = ((Nat.find h : ℕ) : ℕ∞) :=
  le_antisymm (iInf_le_of_le (Nat.find h) (iInf_le_of_le (Nat.find_spec h) le_rfl))
    (le_iInf fun _ ↦ le_iInf fun hr ↦ Nat.cast_le.2 (Nat.find_min' h hr))

/-- `biRecurrenceFunctionENat w n ≠ ⊤` iff some finite window captures all length-`n` factors. -/
theorem biRecurrenceFunctionENat_ne_top_iff {w : ℤ → α} {n : ℕ} :
    biRecurrenceFunctionENat w n ≠ ⊤ ↔
      ∃ r : ℕ, ∀ u ∈ biLanguageOfLength w n, ∀ j : ℤ,
        ∃ i : ℤ, j ≤ i ∧ i + (n : ℤ) ≤ j + (r : ℤ) ∧ biSlice w i n = u := by
  classical
  refine ⟨fun hne ↦ by
    by_contra! hno; apply hne
    refine le_antisymm le_top (le_iInf fun r ↦ le_iInf fun hr ↦ ?_)
    obtain ⟨u, hu, j, hj⟩ := hno r; obtain ⟨i, h1, h2, h3⟩ := hr u hu j
    exact absurd h3 (hj i h1 h2),
    fun h ↦ by rw [biRecurrenceFunctionENat, iInf_enat_eq_natFind h]; exact ENat.natCast_ne_top _⟩

/-- For uniformly recurrent `w` over a finite alphabet, `biRecurrenceFunctionENat w n ≠ ⊤`. -/
theorem biRecurrenceFunctionENat_ne_top_of_isUniformlyRecurrent [Finite α] {w : ℤ → α}
    (hw : IsUniformlyRecurrentBiInfinite w) (n : ℕ) : biRecurrenceFunctionENat w n ≠ ⊤ := by
  classical
  rw [biRecurrenceFunctionENat_ne_top_iff]; have hfin := biLanguageOfLength_finite w n
  let rad : List α → ℕ := fun u ↦ if hu : u ∈ biLanguage w then Classical.choose (hw u hu) else 0
  let M : ℕ := hfin.toFinset.sup rad
  refine ⟨M, fun u hu j ↦ ?_⟩
  have hlen : u.length = n := length_eq_of_mem_biLanguageOfLength hu
  have hul : u ∈ biLanguage w := by rw [mem_biLanguage_iff, hlen]; exact hu
  set R := Classical.choose (hw u hul)
  obtain ⟨i, hji, hir, his⟩ := Classical.choose_spec (hw u hul) j
  have hrad : rad u = R := by dsimp only [rad]; split_ifs; rfl
  have hcast : (R : ℤ) ≤ (M : ℤ) :=
    Int.ofNat_le.2 (hrad ▸ Finset.le_sup (f := rad) (hfin.mem_toFinset.2 hu))
  have hlenz : (u.length : ℤ) = (n : ℤ) := by exact_mod_cast hlen
  exact ⟨i, hji, by linarith, by simpa only [hlen] using his⟩

/-- If `biRecurrenceFunctionENat w n ≠ ⊤`, every length-`Rec_w(n)` window contains every factor. -/
theorem biRecurrenceFunction_spec_of_ne_top {w : ℤ → α} {n : ℕ}
    (hne : biRecurrenceFunctionENat w n ≠ ⊤) :
    ∀ u ∈ biLanguageOfLength w n, ∀ j : ℤ, ∃ i : ℤ,
      j ≤ i ∧ i + (n : ℤ) ≤ j + (biRecurrenceFunction w n : ℤ) ∧ biSlice w i n = u := by
  classical
  have hex := biRecurrenceFunctionENat_ne_top_iff.1 hne
  have heq : biRecurrenceFunction w n = Nat.find hex := by
    rw [biRecurrenceFunction, biRecurrenceFunctionENat, iInf_enat_eq_natFind hex,
      ENat.toNat_natCast]
  rw [heq]; exact Nat.find_spec hex

/-- Every length-`Rec_w(n)` window of a uniformly recurrent word captures all length-`n` factors. -/
theorem biRecurrenceFunction_spec [Finite α] {w : ℤ → α}
    (hw : IsUniformlyRecurrentBiInfinite w) (n : ℕ) :
    ∀ u ∈ biLanguageOfLength w n, ∀ j : ℤ, ∃ i : ℤ,
      j ≤ i ∧ i + (n : ℤ) ≤ j + (biRecurrenceFunction w n : ℤ) ∧ biSlice w i n = u :=
  biRecurrenceFunction_spec_of_ne_top (biRecurrenceFunctionENat_ne_top_of_isUniformlyRecurrent hw n)

/-- Upper bound on `biRecurrenceFunction w n` from any valid window length `r`. -/
theorem biRecurrenceFunction_le {w : ℤ → α} {n r : ℕ}
    (hr : ∀ u ∈ biLanguageOfLength w n, ∀ j : ℤ,
      ∃ i : ℤ, j ≤ i ∧ i + (n : ℤ) ≤ j + (r : ℤ) ∧ biSlice w i n = u) :
    biRecurrenceFunction w n ≤ r := by
  classical
  have hex : ∃ r' : ℕ, ∀ u ∈ biLanguageOfLength w n, ∀ j : ℤ,
      ∃ i : ℤ, j ≤ i ∧ i + (n : ℤ) ≤ j + (r' : ℤ) ∧ biSlice w i n = u := ⟨r, hr⟩
  rw [biRecurrenceFunction, biRecurrenceFunctionENat, iInf_enat_eq_natFind hex, ENat.toNat_natCast]
  exact Nat.find_min' hex hr

/-- Lower bound on `biRecurrenceFunction w n` when `biRecurrenceFunctionENat w n ≠ ⊤`. -/
theorem le_biRecurrenceFunction {w : ℤ → α} {n k : ℕ} (hne : biRecurrenceFunctionENat w n ≠ ⊤)
    (hk : ∀ r : ℕ, (∀ u ∈ biLanguageOfLength w n, ∀ j : ℤ,
      ∃ i : ℤ, j ≤ i ∧ i + (n : ℤ) ≤ j + (r : ℤ) ∧ biSlice w i n = u) → k ≤ r) :
    k ≤ biRecurrenceFunction w n :=
  hk (biRecurrenceFunction w n) (biRecurrenceFunction_spec_of_ne_top hne)

/-- Strict lower bound on `biRecurrenceFunction w n` from a length-`k` window missing a factor. -/
theorem lt_biRecurrenceFunction_of_exists_missing {w : ℤ → α} {n k : ℕ}
    (hne : biRecurrenceFunctionENat w n ≠ ⊤)
    (hmiss : ∃ u ∈ biLanguageOfLength w n, ∃ j : ℤ,
      ∀ i : ℤ, j ≤ i → i + (n : ℤ) ≤ j + (k : ℤ) → biSlice w i n ≠ u) :
    k < biRecurrenceFunction w n := by
  by_contra! hle; obtain ⟨u, hu, j, hj⟩ := hmiss
  obtain ⟨i, h1, h2, h3⟩ := biRecurrenceFunction_spec_of_ne_top hne u hu j
  have : (biRecurrenceFunction w n : ℤ) ≤ (k : ℤ) := Int.ofNat_le.2 hle
  exact hj i h1 (by linarith) h3

/-- At length `0`, the recurrence function vanishes. -/
@[simp] theorem biRecurrenceFunction_zero (w : ℤ → α) : biRecurrenceFunction w 0 = 0 :=
  Nat.eq_zero_of_le_zero <| biRecurrenceFunction_le fun _ hu j ↦ by
    rw [biLanguageOfLength_zero, Set.mem_singleton_iff] at hu
    exact ⟨j, le_rfl, by simp, by simp [hu]⟩

/-- Lower bound `n ≤ biRecurrenceFunction w n` whenever `biRecurrenceFunctionENat w n ≠ ⊤`. -/
theorem self_le_biRecurrenceFunction_of_ne_top {w : ℤ → α} {n : ℕ}
    (hne : biRecurrenceFunctionENat w n ≠ ⊤) : n ≤ biRecurrenceFunction w n := by
  obtain ⟨i, h1, h2, _⟩ := biRecurrenceFunction_spec_of_ne_top hne (biSlice w 0 n) ⟨0, rfl⟩ 0; omega

/-- For a uniformly recurrent bi-infinite word over a finite alphabet, `n ≤ Rec_w(n)`. -/
theorem self_le_biRecurrenceFunction [Finite α] {w : ℤ → α}
    (hw : IsUniformlyRecurrentBiInfinite w) (n : ℕ) : n ≤ biRecurrenceFunction w n :=
  self_le_biRecurrenceFunction_of_ne_top
    (biRecurrenceFunctionENat_ne_top_of_isUniformlyRecurrent hw n)

/-- Monotonicity of `biRecurrenceFunction` for a uniformly recurrent bi-infinite word. -/
theorem biRecurrenceFunction_mono [Finite α] {w : ℤ → α}
    (hw : IsUniformlyRecurrentBiInfinite w) : Monotone (biRecurrenceFunction w) := fun m n hmn ↦
  biRecurrenceFunction_le fun u ⟨i₀, hi₀⟩ j ↦ by
    obtain ⟨i, hji, hir, hslice⟩ := biRecurrenceFunction_spec hw n (biSlice w i₀ n) ⟨i₀, rfl⟩ j
    have htake := congrArg (List.take m) hslice
    rw [biSlice_take, biSlice_take, Nat.min_eq_left hmn] at htake
    have : (m : ℤ) ≤ (n : ℤ) := Int.ofNat_le.2 hmn
    exact ⟨i, hji, by linarith, htake.trans hi₀⟩

private lemma biInfinite_right_det [Finite α] (w : ℤ → α) {n : ℕ}
    (h : biComplexity w (n + 1) = biComplexity w n) :
    ∀ i j : ℤ, biSlice w i n = biSlice w j n → biSlice w i (n + 1) = biSlice w j (n + 1) := by
  have hinj := Set.injOn_of_ncard_image_eq
    (by rw [take_image_biLanguageOfLength w (Nat.le_succ n)]; exact h.symm)
    (biLanguageOfLength_finite w (n + 1))
  exact fun i j hij ↦ hinj ⟨i, rfl⟩ ⟨j, rfl⟩ (by
    rw [biSlice_take, biSlice_take, Nat.min_eq_left (Nat.le_succ n), hij])

private lemma biInfinite_left_det [Finite α] (w : ℤ → α) {n : ℕ}
    (h : biComplexity w (n + 1) = biComplexity w n) :
    ∀ i j : ℤ, biSlice w i n = biSlice w j n →
      biSlice w (i - 1) (n + 1) = biSlice w (j - 1) (n + 1) := by
  have hinj := Set.injOn_of_ncard_image_eq
    (by rw [drop_one_image_biLanguageOfLength w n]; exact h.symm)
    (biLanguageOfLength_finite w (n + 1))
  exact fun i j hij ↦ hinj ⟨i - 1, rfl⟩ ⟨j - 1, rfl⟩ (by
    rw [biSlice_drop, biSlice_drop, Nat.cast_one, sub_add_cancel, sub_add_cancel,
      Nat.add_sub_cancel, hij])

private lemma biInfinite_eq_all_of_det [Finite α] (w : ℤ → α) {n : ℕ}
    (h : biComplexity w (n + 1) = biComplexity w n)
    {i j : ℤ} (hij : biSlice w i n = biSlice w j n) : ∀ k : ℤ, w (i + k) = w (j + k) := by
  have hright := biInfinite_right_det w h; have hleft := biInfinite_left_det w h
  have hfwd : ∀ d : ℕ, biSlice w (i + d) n = biSlice w (j + d) n := fun d ↦ by
    induction d with
    | zero => simpa using hij
    | succ d ih =>
      simpa only [biSlice_drop, Nat.cast_one, Nat.add_sub_cancel, Nat.cast_add, add_assoc] using
        congrArg (List.drop 1) (hright (i + d) (j + d) ih)
  have hbwd : ∀ d : ℕ, biSlice w (i - d) n = biSlice w (j - d) n := fun d ↦ by
    induction d with
    | zero => simpa using hij
    | succ d ih =>
      have h2 := congrArg (List.take n) (hleft (i - d) (j - d) ih)
      rw [biSlice_take, biSlice_take, Nat.min_eq_left (Nat.le_succ n)] at h2
      simpa only [Nat.cast_add, Nat.cast_one, sub_add_eq_sub_sub] using h2
  have hhead : ∀ x y : ℤ, biSlice w x n = biSlice w y n → w x = w y := fun x y hxy ↦ by
    simpa only [Nat.cast_zero, add_zero] using getElem_biSlice_eq 0 (hright x y hxy)
      (Nat.zero_lt_succ n)
  intro k
  rcases le_or_gt 0 k with hk | hk
  · lift k to ℕ using hk; exact hhead _ _ (hfwd k)
  · have hm : 0 ≤ -k := by omega
    lift -k to ℕ using hm with d hd
    rw [show k = -(d : ℤ) by omega, ← sub_eq_add_neg, ← sub_eq_add_neg]; exact hhead _ _ (hbwd d)

/-- If `biComplexity w (n + 1) = biComplexity w n`, then `w` is strictly periodic on `ℤ`. -/
theorem isPeriodicBiInfinite_of_biComplexity_succ_eq [Finite α] (w : ℤ → α) {n : ℕ}
    (h : biComplexity w (n + 1) = biComplexity w n) : IsPeriodicBiInfinite w := by
  obtain ⟨a, b, hlt, hab⟩ := exists_lt_eq_of_finite_range (biLanguageOfLength_finite w n)
    (fun i : ℕ ↦ biSlice w (i : ℤ) n) (fun i ↦ ⟨(i : ℤ), rfl⟩)
  refine ⟨b - a, by omega, fun i ↦ ?_⟩
  have heq := biInfinite_eq_all_of_det w h hab (i - (a : ℤ))
  rw [show (a : ℤ) + (i - (a : ℤ)) = i by ring,
    show (b : ℤ) + (i - (a : ℤ)) = i + ((b - a : ℕ) : ℤ) by omega] at heq; exact heq.symm

/-- If `biComplexity w (n + 1) = biComplexity w n`, `biComplexity w` is constant for `m ≥ n`. -/
theorem biComplexity_eq_of_succ_eq [Finite α] (w : ℤ → α) {n : ℕ}
    (h : biComplexity w (n + 1) = biComplexity w n) :
    ∀ m ≥ n, biComplexity w m = biComplexity w n := fun m hm ↦ by
  have hinj : (biLanguageOfLength w m).InjOn (List.take n) := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ htake
    rw [biSlice_take, biSlice_take, Nat.min_eq_left hm] at htake
    exact List.ext_getElem (by simp) fun k _ _ ↦ by
      rw [getElem_biSlice, getElem_biSlice]; exact biInfinite_eq_all_of_det w h htake (k : ℤ)
  rw [biComplexity, biComplexity, ← take_image_biLanguageOfLength w hm, hinj.ncard_image]

/-- Morse–Hedlund theorem (bi-infinite): if `biComplexity w n ≤ n`, `w` is periodic and bounded. -/
theorem morse_hedlund_biInfinite [Finite α] (w : ℤ → α) (h : ∃ n : ℕ, biComplexity w n ≤ n) :
    IsPeriodicBiInfinite w ∧ ∃ B : ℕ, ∀ m : ℕ, biComplexity w m ≤ B := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨k, _, hk⟩ :=
    exists_complexity_succ_eq_of_le (biComplexity_zero w) (biComplexity_mono w) hn
  refine ⟨isPeriodicBiInfinite_of_biComplexity_succ_eq w hk, biComplexity w k, fun m ↦ ?_⟩
  by_cases hmk : m ≤ k
  · exact biComplexity_mono w hmk
  · exact (biComplexity_eq_of_succ_eq w hk m (by omega)).le

/-- Contrapositive of bi-infinite Morse–Hedlund: non-periodic words satisfy `n + 1 ≤ p_w(n)`. -/
theorem add_one_le_biComplexity_of_not_periodic [Finite α] (w : ℤ → α)
    (hw : ¬ IsPeriodicBiInfinite w) (n : ℕ) : n + 1 ≤ biComplexity w n := by
  by_contra! hlt; exact hw (morse_hedlund_biInfinite w ⟨n, by omega⟩).1

end BiInfinite

/-! ### 5. Finite-Word Occurrence Counts and Frequencies -/

section Occurrences

private lemma take_drop_append_left {α : Type*} {w₀ w₁ : List α} {i k : ℕ} (h : i + k ≤ w₀.length) :
    ((w₀ ++ w₁).drop i).take k = (w₀.drop i).take k := by
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]

private lemma take_drop_append_right {α : Type*} (w₀ w₁ : List α) (j k : ℕ) :
    ((w₀ ++ w₁).drop (w₀.length + j)).take k = (w₁.drop j).take k := by
  rw [List.drop_append, List.drop_eq_nil_of_le (Nat.le_add_right w₀.length j)]; simp

variable {α : Type*} [DecidableEq α]

/-- Number of occurrences `Φ_u(w)` of `u` inside `w` (equal to `w.length` when `u = []`). -/
def wordOccurrenceCount (u w : List α) : ℕ :=
  ((Finset.range w.length).filter
    fun i ↦ i + u.length ≤ w.length ∧ (w.drop i).take u.length = u).card

theorem wordOccurrenceCount_def (u w : List α) : wordOccurrenceCount u w =
    ((Finset.range w.length).filter
      fun i ↦ i + u.length ≤ w.length ∧ (w.drop i).take u.length = u).card := rfl

/-- Occurrence count is at most the length of the ambient word. -/
theorem wordOccurrenceCount_le_length (u w : List α) : wordOccurrenceCount u w ≤ w.length := by
  rw [wordOccurrenceCount]
  simpa only [Finset.card_range] using Finset.card_filter_le (Finset.range w.length) _

@[simp] theorem wordOccurrenceCount_nil_right (u : List α) : wordOccurrenceCount u [] = 0 := by
  simp [wordOccurrenceCount]

/-- Occurrence count of the empty word `[]` in `w` equals `w.length`. -/
@[simp] theorem wordOccurrenceCount_nil (w : List α) : wordOccurrenceCount [] w = w.length := by
  simp only [wordOccurrenceCount, List.length_nil, add_zero, List.take_zero, and_true]
  rw [Finset.filter_true_of_mem fun i hi ↦ (Finset.mem_range.1 hi).le, Finset.card_range]

private def occFinset (u w : List α) : Finset ℕ :=
  (Finset.range w.length).filter fun i ↦ i + u.length ≤ w.length ∧ (w.drop i).take u.length = u

/-- Superadditivity of occurrence counts under concatenation (unconditional, including `u = []`). -/
theorem wordOccurrenceCount_append_ge (u w₀ w₁ : List α) :
    wordOccurrenceCount u w₀ + wordOccurrenceCount u w₁ ≤ wordOccurrenceCount u (w₀ ++ w₁) := by
  let S₁ := (occFinset u w₁).image (fun j ↦ w₀.length + j)
  have hdisj : Disjoint (occFinset u w₀) S₁ := Finset.disjoint_left.2 fun i hi₁ hi₂ ↦ by
    simp only [occFinset, Finset.mem_filter, Finset.mem_range] at hi₁
    rcases Finset.mem_image.1 hi₂ with ⟨j, _, rfl⟩; omega
  have hsub : occFinset u w₀ ∪ S₁ ⊆ occFinset u (w₀ ++ w₁) := Finset.union_subset
    (fun i hi ↦ by
      simp only [occFinset, Finset.mem_filter, Finset.mem_range, List.length_append] at hi ⊢
      exact ⟨by omega, by omega, by rw [take_drop_append_left hi.2.1]; exact hi.2.2⟩)
    (fun i hi ↦ by
      rcases Finset.mem_image.1 hi with ⟨j, hj, rfl⟩
      simp only [occFinset, Finset.mem_filter, Finset.mem_range, List.length_append] at hj ⊢
      exact ⟨by omega, by omega, by rw [take_drop_append_right]; exact hj.2.2⟩)
  have hcard : S₁.card = wordOccurrenceCount u w₁ :=
    Finset.card_image_of_injective _ fun _ _ h ↦ Nat.add_left_cancel h
  have hle := (Finset.card_union_of_disjoint hdisj).symm.trans_le (Finset.card_le_card hsub)
  rw [hcard] at hle; exact hle

/-- Almost-subadditivity of occurrence counts under concatenation (including `u = []`). -/
theorem wordOccurrenceCount_append_le (u w₀ w₁ : List α) :
    wordOccurrenceCount u (w₀ ++ w₁) ≤
      wordOccurrenceCount u w₀ + wordOccurrenceCount u w₁ + (u.length - 1) := by
  let L₀ := w₀.length; let S₁ := (occFinset u w₁).image (fun j ↦ L₀ + j)
  let cross : Finset ℕ := Finset.Ico (L₀ + 1 - u.length) L₀
  have hsub : occFinset u (w₀ ++ w₁) ⊆ occFinset u w₀ ∪ S₁ ∪ cross := fun i hi ↦ by
    simp only [occFinset, Finset.mem_filter, Finset.mem_range, List.length_append] at hi
    rcases hi with ⟨hi_len, hi_end, hi_eq⟩
    by_cases hle : L₀ ≤ i
    · refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2
        ⟨i - L₀, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), by omega, ?_⟩, by omega⟩))
      rw [← take_drop_append_right w₀ w₁ (i - L₀) u.length, show w₀.length + (i - L₀) = i by omega]
      exact hi_eq
    · by_cases hfit : i + u.length ≤ L₀
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.2
          ⟨Finset.mem_range.2 (by omega), hfit, by rw [← take_drop_append_left hfit]; exact hi_eq⟩))
      · exact Finset.mem_union_right _ (Finset.mem_Ico.2 (by omega))
  have hcard : S₁.card = (occFinset u w₁).card :=
    Finset.card_image_of_injective _ (fun _ _ h ↦ Nat.add_left_cancel h)
  have hcross : cross.card ≤ u.length - 1 := by simp only [cross, Nat.card_Ico]; omega
  calc wordOccurrenceCount u (w₀ ++ w₁)
      ≤ (occFinset u w₀ ∪ S₁ ∪ cross).card := Finset.card_le_card hsub
    _ ≤ (occFinset u w₀ ∪ S₁).card + cross.card := Finset.card_union_le _ _
    _ ≤ (occFinset u w₀).card + S₁.card + cross.card :=
        Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ wordOccurrenceCount u w₀ + wordOccurrenceCount u w₁ + (u.length - 1) := by
        rw [hcard]; exact Nat.add_le_add_left hcross _

/-- Superadditivity of occurrence counts under `List.flatten`. -/
theorem wordOccurrenceCount_flatten_ge (u : List α) (ws : List (List α)) :
    (ws.map (wordOccurrenceCount u)).sum ≤ wordOccurrenceCount u ws.flatten := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    simpa only [List.map_cons, List.sum_cons, List.flatten_cons] using
      (Nat.add_le_add_left ih _).trans (wordOccurrenceCount_append_ge u w ws.flatten)

/-- Almost-subadditivity of occurrence counts under `List.flatten`. -/
theorem wordOccurrenceCount_flatten_le (u : List α) (ws : List (List α)) :
    wordOccurrenceCount u ws.flatten ≤
      (ws.map (wordOccurrenceCount u)).sum + (ws.length - 1) * (u.length - 1) := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    cases ws with
    | nil => simp
    | cons w₂ rest =>
      simp only [List.flatten_cons, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
      have h1 := wordOccurrenceCount_append_le u w (w₂ ++ rest.flatten)
      have hlen : (rest.length + 1 + 1 - 1) * (u.length - 1) =
          (rest.length + 1 - 1) * (u.length - 1) + (u.length - 1) := by
        rw [show rest.length + 1 + 1 - 1 = (rest.length + 1 - 1) + 1 by omega, Nat.add_one_mul]
      linarith

/-- Empirical frequency `Φ_u(w) / |w|` of occurrences of `u` inside `w` (`0` when `w = []`). -/
noncomputable def wordFrequency (u w : List α) : ℝ :=
  (wordOccurrenceCount u w : ℝ) / (w.length : ℝ)

theorem wordFrequency_def (u w : List α) :
    wordFrequency u w = (wordOccurrenceCount u w : ℝ) / (w.length : ℝ) := rfl

@[simp] theorem wordFrequency_nil (u : List α) : wordFrequency u [] = 0 := by simp [wordFrequency]

/-- Every word frequency is nonnegative. -/
theorem wordFrequency_nonneg (u w : List α) : 0 ≤ wordFrequency u w := by
  rw [wordFrequency]; positivity

/-- Every word frequency is at most `1`. -/
theorem wordFrequency_le_one (u w : List α) : wordFrequency u w ≤ 1 := by
  rw [wordFrequency]
  rcases Nat.eq_zero_or_pos w.length with h0 | hpos
  · simp [h0]
  · exact (div_le_one (Nat.cast_pos.2 hpos)).2 (Nat.cast_le.2 (wordOccurrenceCount_le_length u w))

/-- Clearing the denominator of `wordFrequency` for nonempty words `w ≠ []`. -/
theorem wordFrequency_mul_length {u w : List α} (hw : w ≠ []) :
    wordFrequency u w * (w.length : ℝ) = (wordOccurrenceCount u w : ℝ) := by
  rw [wordFrequency, div_mul_cancel₀]
  exact Nat.cast_ne_zero.2 (List.length_pos_of_ne_nil hw).ne'

end Occurrences

/-! ### 6. Nontrivial Witnesses over `Bool` -/

section Witnesses

private lemma biSlice_const_false (i : ℤ) (n : ℕ) :
    biSlice (fun _ : ℤ ↦ false) i n = List.replicate n false :=
  List.ext_getElem (by simp) fun _ _ _ ↦ by simp only [getElem_biSlice, List.getElem_replicate]

private lemma infSlice_const_false (i n : ℕ) :
    infSlice (fun _ : ℕ ↦ false) i n = List.replicate n false :=
  List.ext_getElem (by simp) fun _ _ _ ↦ by simp only [getElem_infSlice, List.getElem_replicate]

/-- The constant one-sided word `fun _ ↦ false` has complexity `1` at every length. -/
theorem oneSidedComplexity_const_false (n : ℕ) : oneSidedComplexity (fun _ : ℕ ↦ false) n = 1 := by
  rw [oneSidedComplexity, show oneSidedLanguageOfLength (fun _ : ℕ ↦ false) n =
    {List.replicate n false} from Set.ext fun _ ↦ by
      simp only [mem_oneSidedLanguageOfLength_iff, infSlice_const_false, exists_const,
        Set.mem_singleton_iff, eq_comm], Set.ncard_singleton]

/-- The constant one-sided word `fun _ ↦ false` is strictly periodic. -/
theorem isPeriodicOneSided_const_false : IsPeriodicOneSided (fun _ : ℕ ↦ false) :=
  ⟨1, Nat.zero_lt_one, fun _ ↦ rfl⟩

/-- The constant one-sided word `fun _ ↦ false` is uniformly recurrent. -/
theorem isUniformlyRecurrentOneSided_const_false :
    IsUniformlyRecurrentOneSided (fun _ : ℕ ↦ false) := fun u ⟨i, hi⟩ ↦
  ⟨u.length, fun j ↦ ⟨j, le_rfl, le_rfl, by rw [infSlice_const_false, ← infSlice_const_false i,
    hi]⟩⟩

/-- The constant bi-infinite word `fun _ ↦ false` has complexity `1` at every length. -/
theorem biComplexity_const_false (n : ℕ) : biComplexity (fun _ : ℤ ↦ false) n = 1 := by
  rw [biComplexity, show biLanguageOfLength (fun _ : ℤ ↦ false) n =
    {List.replicate n false} from Set.ext fun _ ↦ by
      simp only [mem_biLanguageOfLength_iff, biSlice_const_false, exists_const,
        Set.mem_singleton_iff, eq_comm], Set.ncard_singleton]

/-- The constant bi-infinite word `fun _ ↦ false` is periodic. -/
theorem isPeriodicBiInfinite_const_false : IsPeriodicBiInfinite (fun _ : ℤ ↦ false) :=
  ⟨1, Nat.zero_lt_one, fun _ ↦ rfl⟩

/-- The constant bi-infinite word `fun _ ↦ false` is uniformly recurrent. -/
theorem isUniformlyRecurrentBiInfinite_const_false :
    IsUniformlyRecurrentBiInfinite (fun _ : ℤ ↦ false) := fun u ⟨i, hi⟩ ↦
  ⟨u.length, fun j ↦ ⟨j, le_rfl, le_rfl, by rw [biSlice_const_false, ← biSlice_const_false i,
    hi]⟩⟩

/-- The recurrence function of the constant bi-infinite word `fun _ ↦ false` is `n ↦ n`. -/
theorem biRecurrenceFunction_const_false (n : ℕ) :
    biRecurrenceFunction (fun _ : ℤ ↦ false) n = n :=
  le_antisymm (biRecurrenceFunction_le fun u ⟨i, hi⟩ j ↦
      ⟨j, le_rfl, le_rfl, by rw [biSlice_const_false, ← biSlice_const_false i n, hi]⟩)
    (self_le_biRecurrenceFunction isUniformlyRecurrentBiInfinite_const_false n)

/-- The one-sided impulse word `i ↦ (i = 0)` is eventually periodic. -/
theorem isEventuallyPeriodicOneSided_impulse :
    IsEventuallyPeriodicOneSided (fun i : ℕ ↦ decide (i = 0)) :=
  ⟨1, Nat.zero_lt_one, 1, fun i hi ↦ by simp [Nat.ne_zero_of_lt hi]⟩

/-- The one-sided impulse word `i ↦ (i = 0)` is not strictly periodic. -/
theorem not_isPeriodicOneSided_impulse : ¬ IsPeriodicOneSided (fun i : ℕ ↦ decide (i = 0)) :=
  fun ⟨p, hp, h⟩ ↦ by have := h 0; simp [hp.ne'] at this

/-- The one-sided impulse word `i ↦ (i = 0)` is not recurrent. -/
theorem not_isRecurrentOneSided_impulse : ¬ IsRecurrentOneSided (fun i : ℕ ↦ decide (i = 0)) :=
  fun hrec ↦ by
    obtain ⟨i, hi1, hi⟩ := hrec [true] ⟨0, by simp⟩ 1
    simp only [List.length_singleton, infSlice_one, List.cons.injEq, and_true,
      decide_eq_true_eq] at hi; omega

/-- The one-sided impulse word `i ↦ (i = 0)` is not uniformly recurrent. -/
theorem not_isUniformlyRecurrentOneSided_impulse :
    ¬ IsUniformlyRecurrentOneSided (fun i : ℕ ↦ decide (i = 0)) :=
  fun h ↦ not_isRecurrentOneSided_impulse h.isRecurrentOneSided

/-- The characteristic word of powers of two is not eventually periodic. -/
theorem not_isEventuallyPeriodicOneSided_pow_two :
    ¬ IsEventuallyPeriodicOneSided (fun i : ℕ ↦ decide (∃ k ≤ i, i = 2 ^ k)) := by
  rintro ⟨p, hp, N, hN⟩; let k : ℕ := max N p + 1
  have hk_lt : max N p < 2 ^ k := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) Nat.lt_two_pow_self.le
  have heq := hN (2 ^ k) (by omega); dsimp only at heq
  obtain ⟨m, _, hm⟩ :=
    of_decide_eq_true (heq.trans (decide_eq_true ⟨k, Nat.lt_two_pow_self.le, rfl⟩))
  have : k < m := (Nat.pow_lt_pow_iff_right Nat.one_lt_two).1 (by omega)
  have : m < k + 1 := (Nat.pow_lt_pow_iff_right Nat.one_lt_two).1 (by rw [pow_succ, mul_two]; omega)
  omega

/-- The bi-infinite impulse word `i ↦ (i = 0)` is not uniformly recurrent. -/
theorem not_isUniformlyRecurrentBiInfinite_impulse :
    ¬ IsUniformlyRecurrentBiInfinite (fun i : ℤ ↦ decide (i = 0)) := fun hw ↦ by
  obtain ⟨R, hR⟩ := hw [true] ⟨0, by simp⟩; obtain ⟨i, hi1, _, hi⟩ := hR 1
  simp only [List.length_singleton, biSlice_one, List.cons.injEq, and_true,
    decide_eq_true_eq] at hi; omega

/-- The bi-infinite impulse word `i ↦ (i = 0)` is not periodic. -/
theorem not_isPeriodicBiInfinite_impulse : ¬ IsPeriodicBiInfinite (fun i : ℤ ↦ decide (i = 0)) :=
  fun ⟨p, hp, h⟩ ↦ by have := h 0; simp [hp.ne'] at this

private def altWord (i : ℤ) : Bool := decide (i % 2 = 0)

private lemma biSlice_altWord_emod {i i' : ℤ} (h : i % 2 = i' % 2) (n : ℕ) :
    biSlice altWord i n = biSlice altWord i' n :=
  List.ext_getElem (by simp) fun _ _ _ ↦ by
    simp only [getElem_biSlice, altWord, decide_eq_decide]; omega

private lemma biSlice_altWord_zero_ne_one {n : ℕ} (hn : 1 ≤ n) :
    biSlice altWord 0 n ≠ biSlice altWord 1 n := fun heq ↦ by
  have h0 := getElem_biSlice_eq 0 heq (by omega); simp [altWord] at h0

private lemma altWord_window_spec (n : ℕ) :
    ∀ u ∈ biLanguageOfLength altWord n, ∀ j : ℤ,
      ∃ i : ℤ, j ≤ i ∧ i + (n : ℤ) ≤ j + ((n + 1 : ℕ) : ℤ) ∧ biSlice altWord i n = u := by
  rintro u ⟨i₀, hi₀⟩ j
  by_cases hpar : j % 2 = i₀ % 2
  · exact ⟨j, le_rfl, by omega, (biSlice_altWord_emod hpar n).trans hi₀⟩
  · exact ⟨j + 1, by omega, by omega, (biSlice_altWord_emod (by omega) n).trans hi₀⟩

/-- The period-2 alternating word `i ↦ (i % 2 = 0)` is periodic on `ℤ`. -/
theorem isPeriodicBiInfinite_alternating :
    IsPeriodicBiInfinite (fun i : ℤ ↦ decide (i % 2 = 0)) := ⟨2, by decide, fun _ ↦ by simp⟩

/-- The period-2 alternating word `i ↦ (i % 2 = 0)` is uniformly recurrent. -/
theorem isUniformlyRecurrentBiInfinite_alternating :
    IsUniformlyRecurrentBiInfinite (fun i : ℤ ↦ decide (i % 2 = 0)) := fun u hu ↦
  ⟨u.length + 1, altWord_window_spec u.length u hu⟩

/-- For every `n ≥ 1`, the complexity of the period-2 alternating word is `2`. -/
theorem biComplexity_alternating {n : ℕ} (hn : 1 ≤ n) :
    biComplexity (fun i : ℤ ↦ decide (i % 2 = 0)) n = 2 := by
  have hset : biLanguageOfLength (fun i : ℤ ↦ decide (i % 2 = 0)) n =
      {biSlice altWord 0 n, biSlice altWord 1 n} := Set.ext fun _ ↦
    ⟨fun ⟨i, hi⟩ ↦ (Int.emod_two_eq_zero_or_one i).imp
      (fun h ↦ hi.symm.trans (biSlice_altWord_emod (by omega) n))
      (fun h ↦ hi.symm.trans (biSlice_altWord_emod (by omega) n)),
      fun h ↦ h.elim (fun h ↦ ⟨0, h.symm⟩) (fun h ↦ ⟨1, h.symm⟩)⟩
  rw [biComplexity, hset, Set.ncard_pair (biSlice_altWord_zero_ne_one hn)]

/-- For every `n ≥ 1`, the recurrence function of the period-2 alternating word is `n + 1`. -/
theorem biRecurrenceFunction_alternating {n : ℕ} (hn : 1 ≤ n) :
    biRecurrenceFunction (fun i : ℤ ↦ decide (i % 2 = 0)) n = n + 1 := by
  change biRecurrenceFunction altWord n = n + 1
  apply le_antisymm (biRecurrenceFunction_le (altWord_window_spec n))
  have hne : biRecurrenceFunctionENat altWord n ≠ ⊤ :=
    biRecurrenceFunctionENat_ne_top_of_isUniformlyRecurrent
      isUniformlyRecurrentBiInfinite_alternating n
  have hlt := lt_biRecurrenceFunction_of_exists_missing (k := n) hne
    ⟨biSlice altWord 1 n, ⟨1, rfl⟩, 0, fun i h1 h2 ↦ by
      rw [show i = 0 by omega]; exact biSlice_altWord_zero_ne_one hn⟩
  omega

end Witnesses

end InfiniteWord
