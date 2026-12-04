module

public import PaperLib.Analysis.LocallyConvex.Nuclear
public import PaperLib.Probability.SkorokhodSpace.IntervalUniform
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Tight

import PaperLib.Analysis.LocallyConvex.NuclearSeparable
import PaperLib.Probability.FunctionalLimit.SkorokhodSpace.IntervalCompactness

/-!
# Uniform Seminorm Equiboundedness on Dual Skorokhod Paths from Coordinatewise Tightness

Establishes the foundational Rademacher Paley–Zygmund concentration bound, Hilbert–Schmidt
nuclear basis square-sum estimate, Baire category seminorm continuity bound, and the resulting
high-probability uniform seminorm boundedness theorem
(`PaperLib.ProbabilityTheory.exists_uniform_seminorm_bound_of_tight_evalDual`) for
coordinatewise tight sequences of Borel probability measures on `SkorokhodIcc T (StrongDual ℝ N)`
over a real nuclear Fréchet space `N` and horizon `T > 0`.

## Main results

- `PaperLib.ProbabilityTheory.exists_uniform_seminorm_bound_of_tight_evalDual`:
  given a real nuclear Fréchet space `N`, `T > 0`, a monotone Hilbert–nuclear seminorm sequence
  `h : ℕ → Seminorm ℝ N` generating the topology of `N`, and a sequence `μ` of Borel probability
  measures on `SkorokhodIcc T (StrongDual ℝ N)` whose coordinatewise pushforwards along every
  `SkorokhodIcc.evalDual x` are tight on `SkorokhodIcc T ℝ`, for any `η₀ > 0` there exist
  `k₀ : ℕ`, `R > 0`, and a measurable set `A₁` with `μ n A₁ᶜ ≤ 108 * η₀` for all `n` on which
  `|X t x| ≤ R * h (k₀ + 1) x` uniformly in `t ∈ [0, T]` and `x ∈ N`.

## References

* I. Mitoma, *Tightness of probabilities on $C([0,1]; \mathcal{S}')$ and
  $D([0,1]; \mathcal{S}')$*, Ann. Probab. **11** (1983), no. 4, 989–999.
* M. Ledoux and M. Talagrand, *Probability in Banach Spaces* (1991), Ergebnisse der Mathematik
  und ihrer Grenzgebiete **23**, Springer-Verlag, Berlin, Chapter 4, ISBN 3-540-52013-9.

## Tags

Skorokhod space, Mitoma tightness, nuclear Fréchet space, Baire category, Paley–Zygmund
-/

public section

open Filter MeasureTheory Set TopologicalSpace ProbabilityTheory
open scoped ENNReal NNReal Topology Uniformity

namespace PaperLib

namespace ProbabilityTheory

section DualTightnessBoundHelpers

private noncomputable def rademacherSign {ι : Type*} (σ : ι → Bool) (i : ι) : ℝ :=
  if σ i then 1 else -1

private lemma abs_rademacherSign {ι : Type*} (σ : ι → Bool) (i : ι) :
    |rademacherSign σ i| = 1 := by
  dsimp only [rademacherSign]; split_ifs <;> norm_num

private lemma rademacherSign_sq {ι : Type*} (σ : ι → Bool) (i : ι) :
    rademacherSign σ i * rademacherSign σ i = 1 := by
  dsimp only [rademacherSign]; split_ifs <;> norm_num

private def flipSign {ι : Type*} [DecidableEq ι] (k : ι) : (ι → Bool) ≃ (ι → Bool) where
  toFun σ := Function.update σ k (!(σ k))
  invFun σ := Function.update σ k (!(σ k))
  left_inv σ := by ext j; by_cases hj : j = k <;> simp [hj]
  right_inv σ := by ext j; by_cases hj : j = k <;> simp [hj]

private lemma rademacherSign_flip {ι : Type*} [DecidableEq ι] (k j : ι) (σ : ι → Bool) :
    rademacherSign (flipSign k σ) j =
      if j = k then -rademacherSign σ j else rademacherSign σ j := by
  by_cases hj : j = k
  · subst hj; dsimp only [rademacherSign, flipSign]
    simp only [Equiv.coe_fn_mk, Function.update_self, ↓reduceIte]; cases σ j <;> norm_num
  · dsimp only [rademacherSign, flipSign]; simp [hj]

private lemma sum_eq_zero_of_invol {α : Type*} [Fintype α] (e : α ≃ α) (f : α → ℝ)
    (hf : ∀ x, f (e x) = -f x) : ∑ x : α, f x = 0 := by
  have h1 : ∑ x : α, f (e x) = ∑ x : α, f x := Fintype.sum_equiv e _ _ fun _ ↦ rfl
  have h2 : ∑ x : α, f (e x) = -∑ x : α, f x := by simp_rw [hf, Finset.sum_neg_distrib]
  linarith

private lemma sum_rademacherSign_two {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    ∑ σ : ι → Bool, rademacherSign σ i * rademacherSign σ j =
      if i = j then (2 : ℝ) ^ Fintype.card ι else 0 := by
  by_cases hij : i = j
  · subst hij; simp [rademacherSign_sq]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]
    refine sum_eq_zero_of_invol (flipSign i) _ fun σ ↦ ?_
    simp [rademacherSign_flip, Ne.symm hij]

private lemma sum_rademacherSign_four_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {i₁ i₂ i₃ i₄ : ι}
    (hne : ¬ ((i₁ = i₂ ∧ i₃ = i₄) ∨ (i₁ = i₃ ∧ i₂ = i₄) ∨ (i₁ = i₄ ∧ i₂ = i₃))) :
    ∑ σ : ι → Bool,
        rademacherSign σ i₁ * rademacherSign σ i₂ * rademacherSign σ i₃ * rademacherSign σ i₄ =
      0 := by
  have hk_cases :
      (i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₁ ≠ i₄) ∨ (i₂ ≠ i₁ ∧ i₂ ≠ i₃ ∧ i₂ ≠ i₄) ∨
      (i₃ ≠ i₁ ∧ i₃ ≠ i₂ ∧ i₃ ≠ i₄) ∨ (i₄ ≠ i₁ ∧ i₄ ≠ i₂ ∧ i₄ ≠ i₃) := by
    by_cases h12 : i₁ = i₂
    · have h34 : i₃ ≠ i₄ := fun h ↦ hne (Or.inl ⟨h12, h⟩)
      by_cases h31 : i₃ = i₁
      · exact Or.inr (Or.inr (Or.inr
          ⟨fun h ↦ h34 (h31.trans h.symm), fun h ↦ h34 ((h31.trans h12).trans h.symm),
            h34.symm⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨h31, fun h ↦ h31 (h.trans h12.symm), h34⟩))
    · by_cases h13 : i₁ = i₃
      · exact Or.inr (Or.inl ⟨Ne.symm h12, fun h ↦ h12 (h13.trans h.symm),
          fun h ↦ hne (Or.inr (Or.inl ⟨h13, h⟩))⟩)
      · by_cases h14 : i₁ = i₄
        · exact Or.inr (Or.inl ⟨Ne.symm h12,
            fun h ↦ hne (Or.inr (Or.inr ⟨h14, h⟩)), fun h ↦ h12 (h14.trans h.symm)⟩)
        · exact Or.inl ⟨h12, h13, h14⟩
  rcases hk_cases with ⟨h2, h3, h4⟩ | ⟨h1, h3, h4⟩ | ⟨h1, h2, h4⟩ | ⟨h1, h2, h3⟩
  · refine sum_eq_zero_of_invol (flipSign i₁) _ fun σ ↦ ?_
    simp [rademacherSign_flip, h2.symm, h3.symm, h4.symm]
  · refine sum_eq_zero_of_invol (flipSign i₂) _ fun σ ↦ ?_
    simp [rademacherSign_flip, h1.symm, h3.symm, h4.symm]
  · refine sum_eq_zero_of_invol (flipSign i₃) _ fun σ ↦ ?_
    simp [rademacherSign_flip, h1.symm, h2.symm, h4.symm]
  · refine sum_eq_zero_of_invol (flipSign i₄) _ fun σ ↦ ?_
    simp [rademacherSign_flip, h1.symm, h2.symm, h3.symm]

private lemma rademacher_second_moment {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℝ) :
    ∑ σ : ι → Bool, (∑ i : ι, rademacherSign σ i * a i) ^ 2 =
      (2 : ℝ) ^ Fintype.card ι * ∑ i : ι, (a i) ^ 2 := by
  have hexp : ∀ σ : ι → Bool, (∑ i : ι, rademacherSign σ i * a i) ^ 2 =
      ∑ i : ι, ∑ j : ι, (rademacherSign σ i * rademacherSign σ j) * (a i * a j) := fun σ ↦ by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hswap : ∀ i : ι, (∑ σ : ι → Bool, ∑ j : ι,
        (rademacherSign σ i * rademacherSign σ j) * (a i * a j)) =
      ∑ j : ι, (∑ σ : ι → Bool, rademacherSign σ i * rademacherSign σ j) * (a i * a j) := fun i ↦ by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
  simp_rw [hswap, sum_rademacherSign_two, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, Finset.mul_sum, sq]

private lemma rademacher_fourth_moment {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℝ) :
    ∑ σ : ι → Bool, (∑ i : ι, rademacherSign σ i * a i) ^ 4 ≤
      3 * (2 : ℝ) ^ Fintype.card ι * (∑ i : ι, (a i) ^ 2) ^ 2 := by
  let V := ∑ i : ι, (a i) ^ 2
  have hexp : ∀ σ : ι → Bool, (∑ i : ι, rademacherSign σ i * a i) ^ 4 =
      ∑ i₁ : ι, ∑ i₂ : ι, ∑ i₃ : ι, ∑ i₄ : ι,
        (rademacherSign σ i₁ * rademacherSign σ i₂ * rademacherSign σ i₃ * rademacherSign σ i₄) *
          (a i₁ * a i₂ * a i₃ * a i₄) := fun σ ↦ by
    rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, sq]
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hexp]
  have hswap4 : ∀ f : (ι → Bool) → ι → ι → ι → ι → ℝ,
      (∑ σ : ι → Bool, ∑ i₁ : ι, ∑ i₂ : ι, ∑ i₃ : ι, ∑ i₄ : ι, f σ i₁ i₂ i₃ i₄) =
        ∑ i₁ : ι, ∑ i₂ : ι, ∑ i₃ : ι, ∑ i₄ : ι, ∑ σ : ι → Bool, f σ i₁ i₂ i₃ i₄ := fun f ↦ by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i₃ _ ↦ Finset.sum_comm
  rw [hswap4]
  have hterm : ∀ i₁ i₂ i₃ i₄ : ι,
      (∑ σ : ι → Bool, (rademacherSign σ i₁ * rademacherSign σ i₂ *
          rademacherSign σ i₃ * rademacherSign σ i₄) * (a i₁ * a i₂ * a i₃ * a i₄)) ≤
        (2 : ℝ) ^ Fintype.card ι *
          ((if i₁ = i₂ ∧ i₃ = i₄ then (a i₁) ^ 2 * (a i₃) ^ 2 else 0) +
           (if i₁ = i₃ ∧ i₂ = i₄ then (a i₁) ^ 2 * (a i₂) ^ 2 else 0) +
           (if i₁ = i₄ ∧ i₂ = i₃ then (a i₁) ^ 2 * (a i₂) ^ 2 else 0)) := by
    intro i₁ i₂ i₃ i₄
    rw [← Finset.sum_mul]
    by_cases hpair : (i₁ = i₂ ∧ i₃ = i₄) ∨ (i₁ = i₃ ∧ i₂ = i₄) ∨ (i₁ = i₄ ∧ i₂ = i₃)
    · have hsign_le : (∑ σ : ι → Bool, rademacherSign σ i₁ * rademacherSign σ i₂ *
          rademacherSign σ i₃ * rademacherSign σ i₄) ≤ (2 : ℝ) ^ Fintype.card ι := by
        calc ∑ σ : ι → Bool, rademacherSign σ i₁ * rademacherSign σ i₂ *
              rademacherSign σ i₃ * rademacherSign σ i₄
            ≤ ∑ _σ : ι → Bool, (1 : ℝ) := Finset.sum_le_sum fun σ _ ↦ by
              have h1 : |rademacherSign σ i₁ * rademacherSign σ i₂ *
                  rademacherSign σ i₃ * rademacherSign σ i₄| = 1 := by
                simp [abs_mul, abs_rademacherSign]
              exact (le_abs_self _).trans h1.le
          _ = (2 : ℝ) ^ Fintype.card ι := by simp
      have hprod_nn : 0 ≤ a i₁ * a i₂ * a i₃ * a i₄ := by
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · nlinarith [mul_self_nonneg (a i₁ * a i₃)]
        · nlinarith [mul_self_nonneg (a i₁ * a i₂)]
        · nlinarith [mul_self_nonneg (a i₁ * a i₂)]
      have hdom : a i₁ * a i₂ * a i₃ * a i₄ ≤
          (if i₁ = i₂ ∧ i₃ = i₄ then (a i₁) ^ 2 * (a i₃) ^ 2 else 0) +
          (if i₁ = i₃ ∧ i₂ = i₄ then (a i₁) ^ 2 * (a i₂) ^ 2 else 0) +
          (if i₁ = i₄ ∧ i₂ = i₃ then (a i₁) ^ 2 * (a i₂) ^ 2 else 0) := by
        have ht1 : 0 ≤ if i₁ = i₂ ∧ i₃ = i₄ then (a i₁) ^ 2 * (a i₃) ^ 2 else 0 := by
          split_ifs <;> positivity
        have ht2 : 0 ≤ if i₁ = i₃ ∧ i₂ = i₄ then (a i₁) ^ 2 * (a i₂) ^ 2 else 0 := by
          split_ifs <;> positivity
        have ht3 : 0 ≤ if i₁ = i₄ ∧ i₂ = i₃ then (a i₁) ^ 2 * (a i₂) ^ 2 else 0 := by
          split_ifs <;> positivity
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have heq : a i₁ * a i₁ * a i₃ * a i₃ =
              if i₁ = i₁ ∧ i₃ = i₃ then (a i₁) ^ 2 * (a i₃) ^ 2 else 0 := by simp; ring
          linarith
        · have heq : a i₁ * a i₂ * a i₁ * a i₂ =
              if i₁ = i₁ ∧ i₂ = i₂ then (a i₁) ^ 2 * (a i₂) ^ 2 else 0 := by simp; ring
          linarith
        · have heq : a i₁ * a i₂ * a i₂ * a i₁ =
              if i₁ = i₁ ∧ i₂ = i₂ then (a i₁) ^ 2 * (a i₂) ^ 2 else 0 := by simp; ring
          linarith
      exact (mul_le_mul_of_nonneg_right hsign_le hprod_nn).trans
        (mul_le_mul_of_nonneg_left hdom (by positivity))
    · rw [sum_rademacherSign_four_eq_zero hpair, zero_mul]; positivity
  have hsum_le : (∑ i₁ : ι, ∑ i₂ : ι, ∑ i₃ : ι, ∑ i₄ : ι, ∑ σ : ι → Bool,
        (rademacherSign σ i₁ * rademacherSign σ i₂ *
          rademacherSign σ i₃ * rademacherSign σ i₄) * (a i₁ * a i₂ * a i₃ * a i₄)) ≤
      (2 : ℝ) ^ Fintype.card ι * (3 * V ^ 2) := by
    refine (Finset.sum_le_sum fun i₁ _ ↦ Finset.sum_le_sum fun i₂ _ ↦
      Finset.sum_le_sum fun i₃ _ ↦ Finset.sum_le_sum fun i₄ _ ↦ hterm i₁ i₂ i₃ i₄).trans_eq ?_
    simp only [← Finset.mul_sum]
    congr 1
    have hsplit_add :
        (∑ i₁ : ι, ∑ i₂ : ι, ∑ i₃ : ι, ∑ i₄ : ι,
          ((if i₁ = i₂ ∧ i₃ = i₄ then (a i₁) ^ 2 * (a i₃) ^ 2 else 0) +
           (if i₁ = i₃ ∧ i₂ = i₄ then (a i₁) ^ 2 * (a i₂) ^ 2 else 0) +
           (if i₁ = i₄ ∧ i₂ = i₃ then (a i₁) ^ 2 * (a i₂) ^ 2 else 0))) =
        (∑ i₁ : ι, ∑ i₂ : ι, ∑ i₃ : ι, ∑ i₄ : ι,
          if i₁ = i₂ ∧ i₃ = i₄ then (a i₁) ^ 2 * (a i₃) ^ 2 else 0) +
        (∑ i₁ : ι, ∑ i₂ : ι, ∑ i₃ : ι, ∑ i₄ : ι,
          if i₁ = i₃ ∧ i₂ = i₄ then (a i₁) ^ 2 * (a i₂) ^ 2 else 0) +
        (∑ i₁ : ι, ∑ i₂ : ι, ∑ i₃ : ι, ∑ i₄ : ι,
          if i₁ = i₄ ∧ i₂ = i₃ then (a i₁) ^ 2 * (a i₂) ^ 2 else 0) := by
      simp only [Finset.sum_add_distrib]
    have hite_mul : ∀ (P Q : Prop) [Decidable P] [Decidable Q] (x y : ℝ),
        (if P ∧ Q then x * y else 0) = (if P then x else 0) * (if Q then y else 0) := by
      intro P Q _ _ x y; by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]
    have hite_sum : ∀ (i : ι) (c : ℝ), (∑ j : ι, if i = j then c else 0) = c := fun i c ↦ by
      simp [Finset.sum_ite_eq]
    have h12 : (∑ i₁ : ι, ∑ i₂ : ι, ∑ i₃ : ι, ∑ i₄ : ι,
        if i₁ = i₂ ∧ i₃ = i₄ then (a i₁) ^ 2 * (a i₃) ^ 2 else 0) = V ^ 2 := by
      calc
        (∑ i₁ : ι, ∑ i₂ : ι, ∑ i₃ : ι, ∑ i₄ : ι,
            if i₁ = i₂ ∧ i₃ = i₄ then (a i₁) ^ 2 * (a i₃) ^ 2 else 0)
            = ∑ i₁ : ι, ∑ i₂ : ι, ∑ i₃ : ι, ∑ i₄ : ι,
                (if i₁ = i₂ then (a i₁) ^ 2 else 0) * (if i₃ = i₄ then (a i₃) ^ 2 else 0) := by
              simp_rw [hite_mul]
        _ = ∑ i₁ : ι, ∑ i₂ : ι, ∑ i₃ : ι,
              (if i₁ = i₂ then (a i₁) ^ 2 else 0) * (a i₃) ^ 2 := by
            refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦
              Finset.sum_congr rfl fun i₃ _ ↦ ?_
            rw [← Finset.mul_sum, hite_sum]
        _ = ∑ i₁ : ι, ∑ i₂ : ι, (if i₁ = i₂ then (a i₁) ^ 2 else 0) * V := by
            refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ ?_
            rw [← Finset.mul_sum]
        _ = ∑ i₁ : ι, (a i₁) ^ 2 * V := by
            refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
            rw [← Finset.sum_mul, hite_sum]
        _ = V ^ 2 := by rw [← Finset.sum_mul, sq]
    have h13 : (∑ i₁ : ι, ∑ i₂ : ι, ∑ i₃ : ι, ∑ i₄ : ι,
        if i₁ = i₃ ∧ i₂ = i₄ then (a i₁) ^ 2 * (a i₂) ^ 2 else 0) = V ^ 2 := by
      calc
        (∑ i₁ : ι, ∑ i₂ : ι, ∑ i₃ : ι, ∑ i₄ : ι,
            if i₁ = i₃ ∧ i₂ = i₄ then (a i₁) ^ 2 * (a i₂) ^ 2 else 0)
            = ∑ i₁ : ι, ∑ i₂ : ι, ∑ i₃ : ι, ∑ i₄ : ι,
                (if i₁ = i₃ then (a i₁) ^ 2 else 0) * (if i₂ = i₄ then (a i₂) ^ 2 else 0) := by
              simp_rw [hite_mul]
        _ = ∑ i₁ : ι, ∑ i₂ : ι, ∑ i₃ : ι,
              (if i₁ = i₃ then (a i₁) ^ 2 else 0) * (a i₂) ^ 2 := by
            refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦
              Finset.sum_congr rfl fun i₃ _ ↦ ?_
            rw [← Finset.mul_sum, hite_sum]
        _ = ∑ i₁ : ι, ∑ i₂ : ι, (a i₁) ^ 2 * (a i₂) ^ 2 := by
            refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ ?_
            rw [← Finset.sum_mul, hite_sum]
        _ = ∑ i₁ : ι, (a i₁) ^ 2 * V := by
            refine Finset.sum_congr rfl fun i₁ _ ↦ (Finset.mul_sum _ _ _).symm
        _ = V ^ 2 := by rw [← Finset.sum_mul, sq]
    have h14 : (∑ i₁ : ι, ∑ i₂ : ι, ∑ i₃ : ι, ∑ i₄ : ι,
        if i₁ = i₄ ∧ i₂ = i₃ then (a i₁) ^ 2 * (a i₂) ^ 2 else 0) = V ^ 2 := by
      calc
        (∑ i₁ : ι, ∑ i₂ : ι, ∑ i₃ : ι, ∑ i₄ : ι,
            if i₁ = i₄ ∧ i₂ = i₃ then (a i₁) ^ 2 * (a i₂) ^ 2 else 0)
            = ∑ i₁ : ι, ∑ i₂ : ι, ∑ i₃ : ι, ∑ i₄ : ι,
                (if i₁ = i₄ then (a i₁) ^ 2 else 0) * (if i₂ = i₃ then (a i₂) ^ 2 else 0) := by
              simp_rw [hite_mul]
        _ = ∑ i₁ : ι, ∑ i₂ : ι, ∑ i₃ : ι,
              (a i₁) ^ 2 * (if i₂ = i₃ then (a i₂) ^ 2 else 0) := by
            refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦
              Finset.sum_congr rfl fun i₃ _ ↦ ?_
            rw [← Finset.sum_mul, hite_sum]
        _ = ∑ i₁ : ι, ∑ i₂ : ι, (a i₁) ^ 2 * (a i₂) ^ 2 := by
            refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ ?_
            rw [← Finset.mul_sum, hite_sum]
        _ = ∑ i₁ : ι, (a i₁) ^ 2 * V := by
            refine Finset.sum_congr rfl fun i₁ _ ↦ (Finset.mul_sum _ _ _).symm
        _ = V ^ 2 := by rw [← Finset.sum_mul, sq]
    rw [hsplit_add, h12, h13, h14]; ring
  exact hsum_le.trans_eq (by dsimp only [V]; ring)

private lemma rademacher_paley_zygmund {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℝ)
    (hV : 0 < ∑ i : ι, (a i) ^ 2) :
    (2 : ℝ) ^ Fintype.card ι ≤
      12 * ((Finset.univ.filter fun σ : ι → Bool ↦
        (∑ i : ι, (a i) ^ 2) / 2 ≤ (∑ i : ι, rademacherSign σ i * a i) ^ 2).card : ℝ) := by
  let V := ∑ i : ι, (a i) ^ 2
  let S : (ι → Bool) → ℝ := fun σ ↦ ∑ i : ι, rademacherSign σ i * a i
  let A : Finset (ι → Bool) := Finset.univ.filter fun σ ↦ V / 2 ≤ (S σ) ^ 2
  have hcomp_le : ∑ σ ∈ Finset.univ \ A, (S σ) ^ 2 ≤ (2 : ℝ) ^ Fintype.card ι * (V / 2) :=
    (Finset.sum_le_sum fun σ hσ ↦ by
      have hnot := (Finset.mem_sdiff.mp hσ).2
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
      exact hnot.le).trans ((Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
        fun _ _ _ ↦ by positivity).trans_eq (by simp))
  have hsplit : ∑ σ ∈ Finset.univ \ A, (S σ) ^ 2 + ∑ σ ∈ A, (S σ) ^ 2 =
      (2 : ℝ) ^ Fintype.card ι * V := by
    rw [Finset.sum_sdiff (Finset.subset_univ A)]; exact rademacher_second_moment a
  have hlower : (2 : ℝ) ^ Fintype.card ι * (V / 2) ≤ ∑ σ ∈ A, (S σ) ^ 2 := by linarith
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq A (fun _ ↦ (1 : ℝ)) (fun σ ↦ (S σ) ^ 2)
  have h4A : ∑ σ ∈ A, ((S σ) ^ 2) ^ 2 ≤ 3 * (2 : ℝ) ^ Fintype.card ι * V ^ 2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) fun _ _ _ ↦ by positivity).trans
      (by simpa only [← pow_mul] using rademacher_fourth_moment a)
  have hsq : ((2 : ℝ) ^ Fintype.card ι * (V / 2)) ^ 2 ≤
      (A.card : ℝ) * (3 * (2 : ℝ) ^ Fintype.card ι * V ^ 2) := by
    calc ((2 : ℝ) ^ Fintype.card ι * (V / 2)) ^ 2
        ≤ (∑ σ ∈ A, 1 * (S σ) ^ 2) ^ 2 := by simpa using pow_le_pow_left₀ (by positivity) hlower 2
      _ ≤ (A.card : ℝ) * (∑ σ ∈ A, ((S σ) ^ 2) ^ 2) := by simpa using hcs
      _ ≤ (A.card : ℝ) * (3 * (2 : ℝ) ^ Fintype.card ι * V ^ 2) :=
          mul_le_mul_of_nonneg_left h4A (Nat.cast_nonneg _)
  have hmul : ((2 : ℝ) ^ Fintype.card ι * V ^ 2) * (2 : ℝ) ^ Fintype.card ι ≤
      ((2 : ℝ) ^ Fintype.card ι * V ^ 2) * (12 * (A.card : ℝ)) := by linarith
  exact le_of_mul_le_mul_left hmul (by positivity)

private lemma measure_filter_card_ge_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {ι : Type*} [Fintype ι] [Nonempty ι] (B : ι → Set Ω)
    [∀ ω : Ω, DecidablePred fun i : ι ↦ ω ∈ B i]
    (hB : ∀ i, MeasurableSet (B i)) {η : ℝ≥0∞} (hμ : ∀ i, μ (B i) ≤ η) (k : ℕ) :
    μ { ω : Ω | (Fintype.card ι : ℝ) ≤
        (k : ℝ) * ((Finset.univ.filter fun i : ι ↦ ω ∈ B i).card : ℝ) } ≤ (k : ℝ≥0∞) * η := by
  let E : Set Ω := { ω : Ω | (Fintype.card ι : ℝ) ≤
    (k : ℝ) * ((Finset.univ.filter fun i : ι ↦ ω ∈ B i).card : ℝ) }
  have hE_meas : MeasurableSet E := by
    have heq : (fun ω : Ω ↦ ((Finset.univ.filter fun i : ι ↦ ω ∈ B i).card : ℝ)) =
        fun ω ↦ ∑ i : ι, if ω ∈ B i then (1 : ℝ) else 0 := by
      ext ω; simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    refine measurableSet_le measurable_const (measurable_const.mul ?_)
    rw [heq]
    exact Finset.measurable_sum Finset.univ fun i _ ↦
      Measurable.ite (hB i) measurable_const measurable_const
  have hpoint : ∀ ω : Ω, E.indicator (fun _ ↦ (Fintype.card ι : ℝ≥0∞)) ω ≤
      (k : ℝ≥0∞) * ∑ i : ι, (B i).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω := fun ω ↦ by
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω]
      have hreal : (Fintype.card ι : ℝ) ≤
          (k : ℝ) * ((Finset.univ.filter fun i : ι ↦ ω ∈ B i).card : ℝ) := hω
      have hnat : Fintype.card ι ≤ k * (Finset.univ.filter fun i : ι ↦ ω ∈ B i).card := by
        exact_mod_cast hreal
      have hcast : (Fintype.card ι : ℝ≥0∞) ≤
          (k : ℝ≥0∞) * ((Finset.univ.filter fun i : ι ↦ ω ∈ B i).card : ℝ≥0∞) := by
        exact_mod_cast hnat
      refine hcast.trans_eq (congrArg _ ?_)
      simp only [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; by_cases hi : ω ∈ B i <;> simp [hi]
    · rw [Set.indicator_of_notMem hω]; exact bot_le
  have hsum_lint : ∀ (s : Finset ι),
      (∫⁻ ω, ∑ i ∈ s, (B i).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ∂μ) =
        ∑ i ∈ s, ∫⁻ ω, (B i).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ∂μ := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s his ih =>
        simp_rw [Finset.sum_insert his]
        rw [lintegral_add_left (Measurable.indicator measurable_const (hB i))
          (fun ω ↦ ∑ j ∈ s, (B j).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω), ih]
  have hint1 : (Fintype.card ι : ℝ≥0∞) * μ E ≤ (k : ℝ≥0∞) * ((Fintype.card ι : ℝ≥0∞) * η) := by
    calc (Fintype.card ι : ℝ≥0∞) * μ E
        = ∫⁻ ω, E.indicator (fun _ ↦ (Fintype.card ι : ℝ≥0∞)) ω ∂μ := by
          rw [lintegral_indicator hE_meas, setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ ω, (k : ℝ≥0∞) * ∑ i : ι, (B i).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ∂μ :=
          lintegral_mono hpoint
      _ = (k : ℝ≥0∞) * ∑ i : ι, μ (B i) := by
          rw [lintegral_const_mul' (k : ℝ≥0∞) _ (ENNReal.natCast_ne_top k), hsum_lint]
          congr 1; exact Finset.sum_congr rfl fun i _ ↦ by
            rw [lintegral_indicator (hB i), setLIntegral_const, one_mul]
      _ ≤ (k : ℝ≥0∞) * ∑ _i : ι, η := by gcongr; exact hμ _
      _ = (k : ℝ≥0∞) * ((Fintype.card ι : ℝ≥0∞) * η) := by simp
  rw [mul_left_comm] at hint1
  exact (ENNReal.mul_le_mul_iff_right (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (ENNReal.natCast_ne_top _)).mp hint1

private lemma hilbert_nuclear_basis_sq_sum_le {ι H₂ H₁ : Type*}
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    {T : H₂ →L[ℝ] H₁} (hT : T ∈ TauCeti.nuclearOperators ℝ H₂ H₁) (b : HilbertBasis ι ℝ H₂) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ F : Finset ι, ∑ i ∈ F, ‖T (b i)‖ ^ 2 ≤ C := by
  classical
  obtain ⟨a, f, y, ha, hf, hy, hsum⟩ := TauCeti.mem_nuclearOperators_iff_exists_unit_hasSum.1 hT
  let S₂ : ℝ := ∑' m : ℕ, ‖a m‖
  have hS₂_nn : 0 ≤ S₂ := tsum_nonneg fun _ ↦ norm_nonneg _
  refine ⟨S₂ ^ 2, sq_nonneg _, fun F ↦ ?_⟩
  have hfm_sq : ∀ m : ℕ, ∑ i ∈ F, (f m (b i)) ^ 2 ≤ 1 := fun m ↦ by
    let v : H₂ := ∑ i ∈ F, f m (b i) • b i
    have hv_norm : ‖v‖ ^ 2 = ∑ i ∈ F, (f m (b i)) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [inner_sum]
      have hsum0 : ∑ j ∈ F, inner ℝ (f m (b i) • b i) (f m (b j) • b j) =
          ∑ j ∈ F, if j = i then (f m (b i)) ^ 2 else 0 := Finset.sum_congr rfl fun j _ ↦ by
        rw [real_inner_smul_left, real_inner_smul_right]
        by_cases hji : j = i
        · subst hji
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), real_inner_self_eq_norm_sq,
            b.orthonormal.1, one_pow, mul_one, sq]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hji), b.orthonormal.2 (Ne.symm hji),
            mul_zero, mul_zero]
      rw [hsum0, Finset.sum_ite_eq', ite_eq_left_iff.mpr (fun h ↦ absurd hi h)]
    have hfv : f m v = ‖v‖ ^ 2 := by
      rw [hv_norm, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, sq]
    have hle : ‖v‖ ^ 2 ≤ ‖v‖ := hfv.symm.trans_le ((le_abs_self _).trans
      ((f m).le_opNorm v |>.trans (mul_le_mul_of_nonneg_right (hf m) (norm_nonneg v) |>.trans_eq
        (one_mul _))))
    have hv_le1 : ‖v‖ ≤ 1 := by nlinarith [norm_nonneg v]
    rw [← hv_norm]; nlinarith [norm_nonneg v]
  have hf_le1 : ∀ m : ℕ, ∀ i : ι, |f m (b i)| ≤ 1 := fun m i ↦
    ((Real.norm_eq_abs _).symm.trans_le ((f m).le_opNorm (b i))).trans
      (mul_le_mul (hf m) (b.orthonormal.norm_eq_one i).le (norm_nonneg _) zero_le_one |>.trans_eq
        (one_mul 1))
  have hsum_abs : ∀ i : ι, Summable fun m : ℕ ↦ ‖a m‖ * |f m (b i)| := fun i ↦
    ha.of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ by
      simpa using mul_le_mul_of_nonneg_left (hf_le1 m i) (norm_nonneg (a m))
  have hsum_sq : ∀ i : ι, Summable fun m : ℕ ↦ ‖a m‖ * (f m (b i)) ^ 2 := fun i ↦
    ha.of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ by
      have h1 : (f m (b i)) ^ 2 ≤ 1 := calc
        (f m (b i)) ^ 2 = |f m (b i)| ^ 2 := (sq_abs _).symm
        _ ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hf_le1 m i) 2
        _ = 1 := one_pow 2
      simpa using mul_le_mul_of_nonneg_left h1 (norm_nonneg (a m))
  have hterm_le : ∀ i : ι, ‖T (b i)‖ ≤ ∑' m : ℕ, ‖a m‖ * |f m (b i)| := fun i ↦ by
    have hterm_norm : ∀ m : ℕ, ‖a m • f m (b i) • y m‖ ≤ ‖a m‖ * |f m (b i)| := fun m ↦ calc
      ‖a m • f m (b i) • y m‖ = ‖a m‖ * (‖f m (b i)‖ * ‖y m‖) := by rw [norm_smul, norm_smul]
      _ ≤ ‖a m‖ * (|f m (b i)| * 1) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (Real.norm_eq_abs _).le (hy m) (norm_nonneg _) (abs_nonneg _))
            (norm_nonneg _)
      _ = ‖a m‖ * |f m (b i)| := by rw [mul_one]
    have hnorm_sum : Summable fun m : ℕ ↦ ‖a m • f m (b i) • y m‖ :=
      (hsum_abs i).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_norm
    rw [← (hsum (b i)).tsum_eq]
    exact (norm_tsum_le_tsum_norm hnorm_sum).trans (hnorm_sum.tsum_le_tsum hterm_norm (hsum_abs i))
  have hsq_le : ∀ i : ι, ‖T (b i)‖ ^ 2 ≤ S₂ * ∑' m : ℕ, ‖a m‖ * (f m (b i)) ^ 2 := fun i ↦ by
    have hcs_fin : ∀ M : ℕ, (∑ m ∈ Finset.range M, ‖a m‖ * |f m (b i)|) ^ 2 ≤
        S₂ * ∑' m : ℕ, ‖a m‖ * (f m (b i)) ^ 2 := fun M ↦ by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range M)
        (fun m ↦ Real.sqrt ‖a m‖) (fun m ↦ Real.sqrt ‖a m‖ * |f m (b i)|)
      have hl : (∑ m ∈ Finset.range M, Real.sqrt ‖a m‖ * (Real.sqrt ‖a m‖ * |f m (b i)|)) =
          ∑ m ∈ Finset.range M, ‖a m‖ * |f m (b i)| := Finset.sum_congr rfl fun m _ ↦ by
        rw [← mul_assoc, Real.mul_self_sqrt (norm_nonneg _)]
      have hr1 : (∑ m ∈ Finset.range M, (Real.sqrt ‖a m‖) ^ 2) ≤ S₂ := by
        simpa only [Real.sq_sqrt (norm_nonneg _)] using
          ha.sum_le_tsum (Finset.range M) fun _ _ ↦ norm_nonneg _
      have hr2 : (∑ m ∈ Finset.range M, (Real.sqrt ‖a m‖ * |f m (b i)|) ^ 2) ≤
          ∑' m : ℕ, ‖a m‖ * (f m (b i)) ^ 2 := by
        simpa only [mul_pow, Real.sq_sqrt (norm_nonneg _), sq_abs] using
          (hsum_sq i).sum_le_tsum (Finset.range M) fun _ _ ↦ by positivity
      rw [hl] at h1
      exact h1.trans (mul_le_mul hr1 hr2 (Finset.sum_nonneg fun _ _ ↦ by positivity) hS₂_nn)
    exact (pow_le_pow_left₀ (norm_nonneg _) (hterm_le i) 2).trans
      (le_of_tendsto (((hsum_abs i).tendsto_sum_tsum_nat).pow 2) (Eventually.of_forall hcs_fin))
  calc ∑ i ∈ F, ‖T (b i)‖ ^ 2
      ≤ ∑ i ∈ F, S₂ * ∑' m : ℕ, ‖a m‖ * (f m (b i)) ^ 2 := Finset.sum_le_sum fun i _ ↦ hsq_le i
    _ = S₂ * ∑' m : ℕ, ‖a m‖ * ∑ i ∈ F, (f m (b i)) ^ 2 := by
        rw [← Finset.mul_sum, ← Summable.tsum_finsetSum fun i _ ↦ hsum_sq i]
        congr 1; exact tsum_congr fun m ↦ (Finset.mul_sum _ _ _).symm
    _ ≤ S₂ * ∑' m : ℕ, ‖a m‖ * 1 :=
        mul_le_mul_of_nonneg_left
          (Summable.tsum_le_tsum (fun m ↦ mul_le_mul_of_nonneg_left (hfm_sq m) (norm_nonneg _))
            ((ha.mul_right 1).of_nonneg_of_le
              (fun m ↦ mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
              fun m ↦ mul_le_mul_of_nonneg_left (hfm_sq m) (norm_nonneg _))
            (ha.mul_right 1))
          hS₂_nn
    _ = S₂ ^ 2 := by simp [S₂, sq]

private lemma exists_baire_supAbs_seminorm_bound {N : Type*} [AddCommGroup N] [Module ℝ N]
    [UniformSpace N] [IsFrechetSpace ℝ N] [IsNuclearSpace ℝ N]
    {T : ℝ} (hT : 0 < T) (μ : ℕ → ProbabilityMeasure (SkorokhodIcc T (StrongDual ℝ N)))
    (htight : ∀ x : N, IsTightMeasureSet
      (Set.range fun n : ℕ ↦
        (μ n : Measure (SkorokhodIcc T (StrongDual ℝ N))).map (SkorokhodIcc.evalDual x)))
    {h : ℕ → Seminorm ℝ N} (h_ws : WithSeminorms h) (h_mono : Monotone h)
    {η₀ : ℝ≥0∞} (hη₀ : 0 < η₀) :
    ∃ (k₀ : ℕ) (M₁ : ℝ), 0 < M₁ ∧
      ∀ (x : N) (n : ℕ),
        (μ n : Measure (SkorokhodIcc T (StrongDual ℝ N)))
          { X | M₁ * h k₀ x <
            supAbsFunctional (skorokhodIccEquivD01 hT (SkorokhodIcc.evalDual x X)) } ≤
          2 * η₀ := by
  have := IsFrechetSpace.isUniformAddGroup (𝕜 := ℝ) (E := N)
  have := IsFrechetSpace.polynormableSpace (𝕜 := ℝ) (E := N)
  have := PaperLib.IsNuclearSpace.secondCountableTopology_of_isFrechetSpace (𝕜 := ℝ) (E := N)
  have := IsFrechetSpace.baireSpace (𝕜 := ℝ) (E := N)
  let B (m : ℕ) : Set N :=
    { x : N | ∀ n : ℕ, (μ n : Measure (SkorokhodIcc T (StrongDual ℝ N)))
      { X | (m : ℝ) < supAbsFunctional (skorokhodIccEquivD01 hT (SkorokhodIcc.evalDual x X)) } ≤
        η₀ }
  have hB_closed : ∀ m : ℕ, IsClosed (B m) := fun m ↦ IsSeqClosed.isClosed fun x x₀ hx hlim n ↦ by
    let A (y : N) : Set (SkorokhodIcc T (StrongDual ℝ N)) :=
      { X | (m : ℝ) < supAbsFunctional (skorokhodIccEquivD01 hT (SkorokhodIcc.evalDual y X)) }
    let U (J : ℕ) : Set (SkorokhodIcc T (StrongDual ℝ N)) := ⋂ j ≥ J, A (x j)
    have hU_mono : Monotone U := fun _ _ h12 _ hX ↦ by
      simp only [U, Set.mem_iInter] at hX ⊢; exact fun j hj ↦ hX j (h12.trans hj)
    have hsub : A x₀ ⊆ ⋃ J : ℕ, U J := fun X hX ↦ by
      let f := skorokhodIccEquivD01 hT (SkorokhodIcc.evalDual x₀ X)
      have hlt : (m : ℝ) < sSup (Set.range fun u : unitInterval ↦ |f u|) := hX
      obtain ⟨_, ⟨u₀, rfl⟩, hu₀⟩ := exists_lt_of_lt_csSup (Set.range_nonempty _) hlt
      have htend : Tendsto (fun j : ℕ ↦ |X (iccZeroOneOrderIso T hT u₀) (x j)|)
          atTop (𝓝 |X (iccZeroOneOrderIso T hT u₀) x₀|) :=
        ((X (iccZeroOneOrderIso T hT u₀)).continuous.abs.tendsto x₀).comp hlim
      obtain ⟨J, hJ⟩ := (htend.eventually (Ioi_mem_nhds hu₀)).exists_forall_of_atTop
      refine Set.mem_iUnion.mpr ⟨J, Set.mem_iInter.mpr fun j ↦ Set.mem_iInter.mpr fun hj ↦ ?_⟩
      exact (hJ j hj).trans_le (by
        simpa [skorokhodIccEquivD01_apply, SkorokhodIcc.evalDual_apply] using
          abs_apply_le_supAbsFunctional
            (skorokhodIccEquivD01 hT (SkorokhodIcc.evalDual (x j) X)) u₀)
    calc (μ n : Measure (SkorokhodIcc T (StrongDual ℝ N))) (A x₀)
        ≤ (μ n : Measure _) (⋃ J : ℕ, U J) := measure_mono hsub
      _ = ⨆ J : ℕ, (μ n : Measure _) (U J) := hU_mono.measure_iUnion
      _ ≤ η₀ := iSup_le fun J ↦ (measure_mono fun _ hX ↦ by
          simp only [U, Set.mem_iInter] at hX; exact hX J le_rfl).trans (hx J n)
  have hB_cov : ⋃ m : ℕ, B m = Set.univ := by
    ext x; refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    obtain ⟨M, _, hM⟩ :=
      PaperLib.MeasureTheory.IsTightMeasureSet.exists_supAbs_le_of_skorokhodIcc hT (htight x) hη₀
    obtain ⟨m, hm⟩ := exists_nat_ge M
    refine Set.mem_iUnion.mpr ⟨m, fun n ↦ ?_⟩
    have hmap := hM _ ⟨n, rfl⟩
    dsimp only at hmap
    have hm_set : MeasurableSet { f : SkorokhodIcc T ℝ |
        M < supAbsFunctional (skorokhodIccEquivD01 hT f) } :=
      ((isOpen_Ioi.preimage continuous_supAbsFunctional).preimage
        (skorokhodIccEquivD01 hT).continuous).measurableSet
    rw [Measure.map_apply (SkorokhodIcc.measurable_evalDual x) hm_set] at hmap
    exact (measure_mono fun _ hX ↦ lt_of_le_of_lt hm hX).trans hmap
  obtain ⟨m₀, x₀, hx₀⟩ := nonempty_interior_of_iUnion_of_closed hB_closed hB_cov
  obtain ⟨⟨s, r⟩, hr_pos, hr_sub⟩ := (h_ws.hasBasis_ball (x := x₀)).mem_iff.mp
    (mem_interior_iff_mem_nhds.mp hx₀)
  let k₀ : ℕ := s.sup id
  have hball_sub : ∀ y : N, h k₀ y < r → x₀ + y ∈ B m₀ := fun y hy ↦ by
    refine hr_sub ?_
    rw [Seminorm.mem_ball, add_sub_cancel_left]
    exact Seminorm.finset_sup_apply_lt hr_pos fun k hk ↦
      (h_mono (Finset.le_sup (f := id) hk) y).trans_lt hy
  have hx₀_mem : x₀ ∈ B m₀ := by simpa using hball_sub 0 (by simpa using hr_pos)
  have hcenter : ∀ y : N, h k₀ y < r → ∀ n : ℕ,
      (μ n : Measure (SkorokhodIcc T (StrongDual ℝ N)))
        { X | 2 * (m₀ : ℝ) <
          supAbsFunctional (skorokhodIccEquivD01 hT (SkorokhodIcc.evalDual y X)) } ≤ 2 * η₀ := by
    intro y hy n
    let S₁ : Set (SkorokhodIcc T (StrongDual ℝ N)) :=
      { X | (m₀ : ℝ) < supAbsFunctional (skorokhodIccEquivD01 hT (SkorokhodIcc.evalDual (x₀ +
        y) X)) }
    let S₂ : Set (SkorokhodIcc T (StrongDual ℝ N)) :=
      { X | (m₀ : ℝ) < supAbsFunctional (skorokhodIccEquivD01 hT (SkorokhodIcc.evalDual x₀ X)) }
    have hsub :
        { X | 2 * (m₀ : ℝ) <
            supAbsFunctional (skorokhodIccEquivD01 hT (SkorokhodIcc.evalDual y X)) } ⊆ S₁ ∪ S₂ := by
      intro X hX
      have htri : supAbsFunctional (skorokhodIccEquivD01 hT (SkorokhodIcc.evalDual y X)) ≤
          supAbsFunctional (skorokhodIccEquivD01 hT (SkorokhodIcc.evalDual (x₀ + y) X)) +
            supAbsFunctional (skorokhodIccEquivD01 hT (SkorokhodIcc.evalDual x₀ X)) := by
        refine supAbsFunctional_le fun u ↦ ?_
        have ha1 := abs_apply_le_supAbsFunctional
          (skorokhodIccEquivD01 hT (SkorokhodIcc.evalDual (x₀ + y) X)) u
        have ha2 := abs_apply_le_supAbsFunctional
          (skorokhodIccEquivD01 hT (SkorokhodIcc.evalDual x₀ X)) u
        simp only [skorokhodIccEquivD01_apply, SkorokhodIcc.evalDual_apply, map_add] at ha1 ha2 ⊢
        calc |X (iccZeroOneOrderIso T hT u) y|
            = |(X (iccZeroOneOrderIso T hT u) x₀ + X (iccZeroOneOrderIso T hT u) y) -
                X (iccZeroOneOrderIso T hT u) x₀| := by ring_nf
          _ ≤ |X (iccZeroOneOrderIso T hT u) x₀ + X (iccZeroOneOrderIso T hT u) y| +
                |X (iccZeroOneOrderIso T hT u) x₀| := abs_sub _ _
          _ ≤ _ := add_le_add ha1 ha2
      by_contra hnot
      simp only [S₁, S₂, Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hnot
      linarith [show 2 * (m₀ : ℝ) < supAbsFunctional _ from hX]
    calc (μ n : Measure (SkorokhodIcc T (StrongDual ℝ N)))
          { X | 2 * (m₀ : ℝ) <
            supAbsFunctional (skorokhodIccEquivD01 hT (SkorokhodIcc.evalDual y X)) }
        ≤ (μ n : Measure _) (S₁ ∪ S₂) := measure_mono hsub
      _ ≤ (μ n : Measure _) S₁ + (μ n : Measure _) S₂ := measure_union_le S₁ S₂
      _ ≤ η₀ + η₀ := add_le_add (hball_sub y hy n) (hx₀_mem n)
      _ = 2 * η₀ := (two_mul _).symm
  let M₁ : ℝ := (4 * (m₀ : ℝ) + 2) / r
  have heval_smul : ∀ (c : ℝ) (x : N) (X : SkorokhodIcc T (StrongDual ℝ N)),
      SkorokhodIcc.evalDual (c • x) X = c • SkorokhodIcc.evalDual x X := fun c x X ↦
    SkorokhodIcc.ext fun t ↦ by simp
  refine ⟨k₀, M₁, by positivity, fun x n ↦ ?_⟩
  rcases eq_or_lt_of_le (apply_nonneg (h k₀) x) with hx0 | hx_pos
  · rw [← hx0, mul_zero]
    have hsmul : ∀ j : ℕ, (μ n : Measure (SkorokhodIcc T (StrongDual ℝ N)))
        { X | (2 * (m₀ : ℝ)) / ((j : ℝ) + 1) <
          supAbsFunctional (skorokhodIccEquivD01 hT (SkorokhodIcc.evalDual x X)) } ≤ 2 * η₀ := by
      intro j
      have hj_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      have heq :
          { X | (2 * (m₀ : ℝ)) / ((j : ℝ) + 1) <
              supAbsFunctional (skorokhodIccEquivD01 hT (SkorokhodIcc.evalDual x X)) } =
            { X | 2 * (m₀ : ℝ) < supAbsFunctional (skorokhodIccEquivD01 hT
              (SkorokhodIcc.evalDual (((j : ℝ) + 1) • x) X)) } := by
        ext X
        simp only [Set.mem_ofPred_eq, heval_smul]
        have heq_f : skorokhodIccEquivD01 hT (((j : ℝ) + 1) • SkorokhodIcc.evalDual x X) =
            ((j : ℝ) + 1) • skorokhodIccEquivD01 hT (SkorokhodIcc.evalDual x X) := by ext u; simp
        rw [heq_f, supAbsFunctional_smul, abs_of_pos hj_pos, div_lt_iff₀ hj_pos,
          mul_comm ((j : ℝ) + 1)]
      rw [heq]; exact hcenter _ (by rw [map_smul_eq_mul, ← hx0, mul_zero]; exact hr_pos) n
    by_cases hm₀ : m₀ = 0
    · simpa [hm₀] using hsmul 0
    · have hm₀_pos : 0 < (2 * (m₀ : ℝ)) := by positivity
      let S (j : ℕ) : Set (SkorokhodIcc T (StrongDual ℝ N)) :=
        { X | (2 * (m₀ : ℝ)) / ((j : ℝ) + 1) <
          supAbsFunctional (skorokhodIccEquivD01 hT (SkorokhodIcc.evalDual x X)) }
      have hS_mono : Monotone S := fun j₁ j₂ h12 _ hX ↦
        (div_le_div_of_nonneg_left hm₀_pos.le (by positivity)
          (by exact_mod_cast Nat.succ_le_succ h12)).trans_lt hX
      have hS_union :
          { X : SkorokhodIcc T (StrongDual ℝ N) | 0 <
              supAbsFunctional (skorokhodIccEquivD01 hT (SkorokhodIcc.evalDual x X)) } ⊆
            ⋃ j : ℕ, S j := fun X hX ↦ by
        obtain ⟨j, hj⟩ := exists_nat_one_div_lt (div_pos hX hm₀_pos)
        refine Set.mem_iUnion.mpr ⟨j, ?_⟩
        change (2 * (m₀ : ℝ)) / ((j : ℝ) + 1) < _
        rw [div_eq_mul_one_div]
        exact (mul_lt_mul_of_pos_left hj hm₀_pos).trans_eq (mul_div_cancel₀ _ hm₀_pos.ne')
      calc (μ n : Measure (SkorokhodIcc T (StrongDual ℝ N))) _
          ≤ (μ n : Measure _) (⋃ j : ℕ, S j) := measure_mono hS_union
        _ = ⨆ j : ℕ, (μ n : Measure _) (S j) := hS_mono.measure_iUnion
        _ ≤ 2 * η₀ := iSup_le hsmul
  · let c : ℝ := r / (2 * h k₀ x)
    have hc_pos : 0 < c := by positivity
    have hy_lt : h k₀ (c • x) < r := by
      rw [map_smul_eq_mul, Real.norm_of_nonneg hc_pos.le]
      calc c * h k₀ x = r / 2 := by dsimp only [c]; field_simp
        _ < r := half_lt_self hr_pos
    have hsub :
        { X | M₁ * h k₀ x <
            supAbsFunctional (skorokhodIccEquivD01 hT (SkorokhodIcc.evalDual x X)) } ⊆
          { X | 2 * (m₀ : ℝ) <
            supAbsFunctional (skorokhodIccEquivD01 hT (SkorokhodIcc.evalDual (c • x) X)) } := by
      intro X hX
      have heq_f : skorokhodIccEquivD01 hT (SkorokhodIcc.evalDual (c • x) X) =
          c • skorokhodIccEquivD01 hT (SkorokhodIcc.evalDual x X) := by
        rw [heval_smul]; ext u; simp
      change 2 * (m₀ : ℝ) <
        supAbsFunctional (skorokhodIccEquivD01 hT (SkorokhodIcc.evalDual (c • x) X))
      rw [heq_f, supAbsFunctional_smul, abs_of_pos hc_pos]
      have hprod : 2 * (m₀ : ℝ) < c * (M₁ * h k₀ x) := by
        have hid : c * (M₁ * h k₀ x) = 2 * (m₀ : ℝ) + 1 := by
          dsimp only [c, M₁]; field_simp; ring
        linarith
      exact hprod.trans (mul_lt_mul_of_pos_left hX hc_pos)
    exact (measure_mono hsub).trans (hcenter (c • x) hy_lt n)

end DualTightnessBoundHelpers

/-- **Uniform seminorm boundedness on a high-probability event in $D([0, T], N'_\beta)$**:
let $N$ be a real nuclear Fréchet space, let $T > 0$, let $\{h_k\}_{k \in \mathbb{N}}$ be a
monotone Hilbert–nuclear defining family of seminorms for $N$, and let $\{\mu_n\}_{n \in
\mathbb{N}}$
be a sequence of Borel probability measures on `SkorokhodIcc T (StrongDual ℝ N)` whose coordinate
pushforwards $\{(\mathrm{evalDual}\;x)_\# \mu_n\}_{n \in \mathbb{N}}$ are tight in
`SkorokhodIcc T ℝ` for every $x \in N$. Then for any $\eta_0 > 0$, there exist $k_0 \in \mathbb{N}$,
$R > 0$, and a measurable set $A_1 \subseteq D([0, T], N'_\beta)$ such that
$\mu_n(A_1^c) \le 108 \eta_0$ for all $n$ and $|X(t)(x)| \le R \, h_{k_0 + 1}(x)$ for all
$X \in A_1$, $t \in [0, T]$, and $x \in N$. -/
theorem exists_uniform_seminorm_bound_of_tight_evalDual
    {N : Type*} [AddCommGroup N] [Module ℝ N]
    [UniformSpace N] [IsFrechetSpace ℝ N] [IsNuclearSpace ℝ N]
    {T : ℝ} (hT : 0 < T) (μ : ℕ → ProbabilityMeasure (SkorokhodIcc T (StrongDual ℝ N)))
    (htight : ∀ x : N, IsTightMeasureSet
      (Set.range fun n : ℕ ↦
        (μ n : Measure (SkorokhodIcc T (StrongDual ℝ N))).map (SkorokhodIcc.evalDual x)))
    {h : ℕ → Seminorm ℝ N} (h_ws : WithSeminorms h) (h_mono : Monotone h)
    (h_hilb : ∀ k, (h k).IsHilbert)
    (h_nuc : ∀ k, Seminorm.localLinkingOfLe (h_mono (Nat.le_succ k)) ∈
      TauCeti.nuclearOperators ℝ (h (k + 1)).LocalCompletion (h k).LocalCompletion)
    {η₀ : ℝ≥0∞} (hη₀ : 0 < η₀) :
    ∃ (k₀ : ℕ) (R : ℝ) (A₁ : Set (SkorokhodIcc T (StrongDual ℝ N))),
      0 < R ∧ MeasurableSet A₁ ∧
      (∀ n : ℕ, (μ n : Measure (SkorokhodIcc T (StrongDual ℝ N))) A₁ᶜ ≤ 108 * η₀) ∧
      ∀ X ∈ A₁, ∀ (t : Icc (0 : ℝ) T) (x : N), |X t x| ≤ R * h (k₀ + 1) x := by
  classical
  have := IsFrechetSpace.isUniformAddGroup (𝕜 := ℝ) (E := N)
  have := IsFrechetSpace.polynormableSpace (𝕜 := ℝ) (E := N)
  have := PaperLib.IsNuclearSpace.separableSpace_of_isFrechetSpace (𝕜 := ℝ) (E := N)
  obtain ⟨k₀, M₁, hM₁_pos, hbaire⟩ :=
    exists_baire_supAbs_seminorm_bound hT μ htight h_ws h_mono hη₀
  let p := h k₀
  let q := h (k₀ + 1)
  have hpq : p ≤ q := h_mono (Nat.le_succ k₀)
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq N
  let _ : InnerProductSpace ℝ q.LocalCompletion :=
    Seminorm.LocalCompletion.innerProductSpace (h_hilb (k₀ + 1))
  obtain ⟨ι, hι_count, u, b, hbu, hdecomp⟩ :=
    PaperLib.Seminorm.exists_orthonormal_hilbertBasis_localCompletion
      (h_ws.continuous_seminorm (k₀ + 1)) (h_hilb (k₀ + 1)) d hd
  have : Countable ι := hι_count
  let _ : InnerProductSpace ℝ p.LocalCompletion :=
    Seminorm.LocalCompletion.innerProductSpace (h_hilb k₀)
  obtain ⟨C, hC_nn, hC_sum⟩ := hilbert_nuclear_basis_sq_sum_le (h_nuc k₀) b
  have hC_p : ∀ F : Finset ι, ∑ i ∈ F, (p (u i)) ^ 2 ≤ C := fun F ↦
    (Finset.sum_le_sum fun i _ ↦ by
      rw [hbu i, Seminorm.localLinkingOfLe_apply_toLocalCompletion,
        Seminorm.norm_toLocalCompletion]).trans (hC_sum F)
  obtain ⟨f_inj, hf_inj⟩ := Countable.exists_injective_nat ι
  let Ffin (M : ℕ) : Finset ι := (Finset.range M).preimage f_inj (hf_inj.injOn)
  have hFfin_mono : Monotone Ffin := fun _ _ h12 _ hi ↦ by
    simp only [Ffin, Finset.mem_preimage, Finset.mem_range] at hi ⊢; omega
  choose F_dec c_dec z_dec hz_dec hd_dec hparseval using hdecomp
  let C_sq : ℝ := 60 * M₁ ^ 2 * C
  have hC_sq_nn : 0 ≤ C_sq := by positivity
  let R : ℝ := Real.sqrt C_sq + 1
  have hR_pos : 0 < R := by positivity
  let _ : Fact (0 < T) := ⟨hT⟩
  let qPt : Option ℚ → Icc (0 : ℝ) T
    | none => ⟨T, hT.le, le_rfl⟩
    | some r => ⟨max 0 (min (r : ℝ) T), le_max_left _ _, max_le hT.le (min_le_right _ _)⟩
  let G (M : ℕ) : Set (SkorokhodIcc T (StrongDual ℝ N)) :=
    { X | ∀ t : Icc (0 : ℝ) T, ∑ i ∈ Ffin M, (X t (u i)) ^ 2 ≤ C_sq }
  let Fset (M : ℕ) : Set (SkorokhodIcc T (StrongDual ℝ N)) :=
    { X | ∀ (t : Icc (0 : ℝ) T) (r : ℕ), r < M → X t (z_dec r) = 0 }
  have hG_eq : ∀ M : ℕ, G M = ⋂ o : Option ℚ,
      { X : SkorokhodIcc T (StrongDual ℝ N) | ∑ i ∈ Ffin M, (X (qPt o) (u i)) ^ 2 ≤ C_sq } := by
    intro M; ext X; simp only [Set.mem_iInter, Set.mem_ofPred_eq]; constructor
    · exact fun hX o ↦ hX (qPt o)
    · intro hX t
      rcases eq_or_lt_of_le t.2.2 with htT | htT
      · have ht_eq : t = qPt none := Subtype.ext htT
        rw [ht_eq]; exact hX none
      · have hstep : ∀ k : ℕ, ∃ s : Icc (0 : ℝ) T,
            t < s ∧ (s : ℝ) < (t : ℝ) + 1 / ((k : ℝ) + 1) ∧ ∃ q : ℚ, s = qPt (some q) := by
          intro k
          have hmin : (t : ℝ) < min ((t : ℝ) + 1 / ((k : ℝ) + 1)) T :=
            lt_min (by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]) htT
          obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hmin
          have hr0 : 0 ≤ (r : ℝ) := t.2.1.trans hr1.le
          have hrT : (r : ℝ) ≤ T := (hr2.trans_le (min_le_right _ _)).le
          have hq_eq : qPt (some r) = ⟨(r : ℝ), hr0, hrT⟩ := Subtype.ext (by
            simp only [qPt, min_eq_left hrT, max_eq_right hr0])
          have hval : (qPt (some r) : ℝ) = (r : ℝ) := congrArg Subtype.val hq_eq
          exact ⟨qPt (some r), Subtype.coe_lt_coe.mp (hval ▸ hr1),
            (hval ▸ hr2).trans_le (min_le_left _ _), r, rfl⟩
        choose s hs1 hs2 hs3 using hstep
        have hs_tend : Tendsto s atTop (𝓝 t) := tendsto_subtype_rng.mpr
          (tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg)
            (fun k ↦ by
              rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (Subtype.coe_lt_coe.mpr (hs1 k)))]
              linarith [hs2 k])
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))))
        have hcont_within : ContinuousWithinAt
            (fun z : Icc (0 : ℝ) T ↦ ∑ i ∈ Ffin M, (X z (u i)) ^ 2) (Set.Ioi t) t := by
          have hsum_cwa : ∀ S : Finset ι, ContinuousWithinAt
              (fun z : Icc (0 : ℝ) T ↦ ∑ i ∈ S, (X z (u i)) ^ 2) (Set.Ioi t) t := fun S ↦ by
            induction S using Finset.induction_on with
            | empty => simpa using continuousWithinAt_const
            | @insert i S his ih =>
                simp_rw [Finset.sum_insert his]
                exact (((SkorokhodIcc.evalDual (u i) X).isRightContinuous t).pow 2).add ih
          exact hsum_cwa (Ffin M)
        refine le_of_tendsto (hcont_within.tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hs_tend
            (Eventually.of_forall hs1))) (Eventually.of_forall fun k ↦ ?_)
        obtain ⟨r, hr⟩ := hs3 k; simpa [hr] using hX (some r)
  have hG_meas : ∀ M : ℕ, MeasurableSet (G M) := fun M ↦ by
    rw [hG_eq M]
    exact MeasurableSet.iInter fun o ↦ measurableSet_le
      (Finset.measurable_sum _ fun i _ ↦ ((SkorokhodIcc.measurable_eval (qPt o)).comp
        (SkorokhodIcc.measurable_evalDual (u i))).pow_const 2) measurable_const
  have hF_eq : ∀ M : ℕ, Fset M = ⋂ r : Fin M,
      { X : SkorokhodIcc T (StrongDual ℝ N) |
        supAbsFunctional (skorokhodIccEquivD01 hT (SkorokhodIcc.evalDual (z_dec r.1) X)) = 0 } := by
    intro M; ext X; simp only [Set.mem_iInter, Set.mem_ofPred_eq]; constructor
    · intro hX r
      refine le_antisymm (supAbsFunctional_le fun s ↦ ?_) (supAbsFunctional_nonneg _)
      simp only [skorokhodIccEquivD01_apply, SkorokhodIcc.evalDual_apply]
      rw [hX _ r.1 r.2, abs_zero]
    · intro hX t r hr
      have h0 := abs_apply_le_supAbsFunctional
        (skorokhodIccEquivD01 hT (SkorokhodIcc.evalDual (z_dec r) X))
        ((iccZeroOneOrderIso T hT).symm t)
      rw [hX ⟨r, hr⟩] at h0
      simp only [skorokhodIccEquivD01_apply, OrderIso.apply_symm_apply,
        SkorokhodIcc.evalDual_apply] at h0
      exact abs_eq_zero.mp (le_antisymm h0 (abs_nonneg _))
  have hF_meas : ∀ M : ℕ, MeasurableSet (Fset M) := fun M ↦ by
    rw [hF_eq M]
    exact MeasurableSet.iInter fun r ↦ (measurableSet_singleton (0 : ℝ)).preimage
      (continuous_supAbsFunctional.comp ((skorokhodIccEquivD01 hT).continuous.comp
        (SkorokhodIcc.continuous_evalDual (z_dec r.1)))).measurable
  have hG_bound : ∀ (M n : ℕ),
      (μ n : Measure (SkorokhodIcc T (StrongDual ℝ N))) (G M)ᶜ ≤ 60 * η₀ := fun M n ↦ by
    let v_sig : (Ffin M → Bool) → N := fun σ ↦ ∑ i : Ffin M, rademacherSign σ i • u i.1
    let bad_X (σ : Ffin M → Bool) : Set (SkorokhodIcc T (StrongDual ℝ N)) :=
      { X | M₁ * p (v_sig σ) <
        supAbsFunctional (skorokhodIccEquivD01 hT (SkorokhodIcc.evalDual (v_sig σ) X)) }
    have hbad_meas : ∀ σ, MeasurableSet (bad_X σ) := fun σ ↦
      ((isOpen_Ioi.preimage continuous_supAbsFunctional).preimage
        ((skorokhodIccEquivD01 hT).continuous.comp
          (SkorokhodIcc.continuous_evalDual (v_sig σ)))).measurableSet
    let E : Set (SkorokhodIcc T (StrongDual ℝ N)) :=
      { X | (Fintype.card (Ffin M → Bool) : ℝ) ≤
        (30 : ℝ) * ((Finset.univ.filter fun σ : Ffin M → Bool ↦ X ∈ bad_X σ).card : ℝ) }
    have h60 : (30 : ℝ≥0∞) * (2 * η₀) = 60 * η₀ := by
      rw [← mul_assoc]; congr 1; norm_num
    have hE_le : (μ n : Measure (SkorokhodIcc T (StrongDual ℝ N))) E ≤ 60 * η₀ :=
      (measure_filter_card_ge_le (μ n : Measure _) bad_X hbad_meas (fun σ ↦ hbaire (v_sig σ) n)
        30).trans_eq h60
    have hsub : (G M)ᶜ ⊆ E := fun X hX ↦ by
      by_contra hnotE
      simp only [E, Set.mem_ofPred_eq, not_le] at hnotE
      apply hX; intro t
      let a_vec : Ffin M → ℝ := fun i ↦ X t (u i.1)
      let V : ℝ := ∑ i : Ffin M, (a_vec i) ^ 2
      have hV_eq : V = ∑ i ∈ Ffin M, (X t (u i)) ^ 2 :=
        (Finset.sum_coe_sort (Ffin M) fun i ↦ (X t (u i)) ^ 2)
      rw [← hV_eq]
      rcases le_or_gt V 0 with hV0 | hVpos
      · exact hV0.trans hC_sq_nn
      · have hpz' : (2 : ℝ) ^ (Ffin M).card ≤ 12 * ((Finset.univ.filter fun σ : Ffin M → Bool ↦
            V / 2 ≤ (∑ i : Ffin M, rademacherSign σ i * a_vec i) ^ 2).card : ℝ) := by
          simpa [V, Fintype.card_coe] using rademacher_paley_zygmund a_vec hVpos
        let A_pz := Finset.univ.filter fun σ : Ffin M → Bool ↦
          V / 2 ≤ (∑ i : Ffin M, rademacherSign σ i * a_vec i) ^ 2
        let B_badX := Finset.univ.filter fun σ : Ffin M → Bool ↦ X ∈ bad_X σ
        let B_badp := Finset.univ.filter fun σ : Ffin M → Bool ↦ 30 * C < (p (v_sig σ)) ^ 2
        have hsum_p : ∑ σ : Ffin M → Bool, (p (v_sig σ)) ^ 2 =
            (2 : ℝ) ^ (Ffin M).card * ∑ i ∈ Ffin M, (p (u i)) ^ 2 := by
          simpa only [v_sig, rademacherSign] using
            PaperLib.Seminorm.sum_rademacher_sq_eq_of_isHilbert (h_hilb k₀) (Ffin M) u
        have hbadp_sum : (B_badp.card : ℝ) * (30 * C) ≤ ∑ σ ∈ B_badp, (p (v_sig σ)) ^ 2 := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_le_sum fun σ hσ ↦ (Finset.mem_filter.mp hσ).2.le
        have hbadp_card : (B_badp.card : ℝ) * (30 * C) ≤ (2 : ℝ) ^ (Ffin M).card * C :=
          hbadp_sum.trans ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun _ _ _ ↦ sq_nonneg _).trans
            (hsum_p.symm ▸ mul_le_mul_of_nonneg_left (hC_p (Ffin M)) (by positivity)))
        have hbadp_le : (30 : ℝ) * (B_badp.card : ℝ) ≤ (Fintype.card (Ffin M → Bool) : ℝ) := by
          have hcard_pow : (Fintype.card (Ffin M → Bool) : ℝ) = (2 : ℝ) ^ (Ffin M).card := by
            simp [Fintype.card_bool]
          rw [hcard_pow]
          rcases eq_or_lt_of_le hC_nn with hC0 | hCpos
          · have hzero : B_badp = ∅ := Finset.filter_eq_empty_iff.mpr fun σ _ ↦ by
              have hsp0 : ∑ σ' : Ffin M → Bool, (p (v_sig σ')) ^ 2 = 0 := by
                rw [hsum_p, le_antisymm (hC0 ▸ hC_p (Ffin M))
                  (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), mul_zero]
              have hle : (p (v_sig σ)) ^ 2 ≤ 0 := hsp0 ▸
                Finset.single_le_sum (fun σ' _ ↦ sq_nonneg (p (v_sig σ'))) (Finset.mem_univ σ)
              simp [← hC0, hle]
            simp [hzero]
          · nlinarith
        have hnonempty : (A_pz \ (B_badX ∪ B_badp)).Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
          have hcard_le : (A_pz.card : ℝ) ≤ (B_badX.card : ℝ) + (B_badp.card : ℝ) := by
            exact_mod_cast (Finset.card_le_card hempty).trans (Finset.card_union_le _ _)
          have htot : (Fintype.card (Ffin M → Bool) : ℝ) = (2 : ℝ) ^ (Ffin M).card := by
            simp [Fintype.card_bool]
          linarith
        rcases hnonempty with ⟨σ, hσ⟩
        rw [Finset.mem_sdiff, Finset.mem_union, not_or] at hσ
        have hσ_X : supAbsFunctional (skorokhodIccEquivD01 hT (SkorokhodIcc.evalDual (v_sig σ) X)) ≤
            M₁ * p (v_sig σ) := by
          have hnot := hσ.2.1; simp only [B_badX, Finset.mem_filter, Finset.mem_univ, true_and,
            bad_X, Set.mem_ofPred_eq, not_lt] at hnot; exact hnot
        have hσ_p : (p (v_sig σ)) ^ 2 ≤ 30 * C := by
          have hnot := hσ.2.2; simp only [B_badp, Finset.mem_filter, Finset.mem_univ, true_and,
            not_lt] at hnot; exact hnot
        have hval_eq : X t (v_sig σ) = ∑ i : Ffin M, rademacherSign σ i * a_vec i := by
          simp only [v_sig, map_sum, map_smul, smul_eq_mul, a_vec]
        have hval_abs : |X t (v_sig σ)| ≤
            supAbsFunctional (skorokhodIccEquivD01 hT (SkorokhodIcc.evalDual (v_sig σ) X)) := by
          simpa [skorokhodIccEquivD01_apply, SkorokhodIcc.evalDual_apply] using
            abs_apply_le_supAbsFunctional
              (skorokhodIccEquivD01 hT (SkorokhodIcc.evalDual (v_sig σ) X))
              ((iccZeroOneOrderIso T hT).symm t)
        have hval_sq : (X t (v_sig σ)) ^ 2 ≤ (M₁ * p (v_sig σ)) ^ 2 := by
          rw [← sq_abs (X t (v_sig σ))]; exact pow_le_pow_left₀ (abs_nonneg _)
            (hval_abs.trans hσ_X) 2
        calc V ≤ 2 * (∑ i : Ffin M, rademacherSign σ i * a_vec i) ^ 2 := by
              linarith [(Finset.mem_filter.mp hσ.1).2]
          _ = 2 * (X t (v_sig σ)) ^ 2 := by rw [hval_eq]
          _ ≤ 2 * (M₁ * p (v_sig σ)) ^ 2 := mul_le_mul_of_nonneg_left hval_sq zero_le_two
          _ = 2 * M₁ ^ 2 * (p (v_sig σ)) ^ 2 := by ring
          _ ≤ 2 * M₁ ^ 2 * (30 * C) := mul_le_mul_of_nonneg_left hσ_p (by positivity)
          _ = C_sq := by dsimp only [C_sq]; ring
    exact (measure_mono hsub).trans hE_le
  have hF_bound : ∀ (M n : ℕ),
      (μ n : Measure (SkorokhodIcc T (StrongDual ℝ N))) (Fset M)ᶜ ≤ 48 * η₀ := fun M n ↦ by
    let w_sig : (Fin M → Bool) → N := fun σ ↦ ∑ r : Fin M, rademacherSign σ r • z_dec r.1
    have hsum_p_le : ∀ (s : Finset (Fin M)) (g : Fin M → N),
        p (∑ r ∈ s, g r) ≤ ∑ r ∈ s, p (g r) := fun s g ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert r s hrs ih =>
          simp_rw [Finset.sum_insert hrs]; exact (map_add_le_add p _ _).trans (add_le_add le_rfl ih)
    have hp_w : ∀ σ : Fin M → Bool, p (w_sig σ) = 0 := fun σ ↦ by
      refine le_antisymm ?_ (apply_nonneg p _)
      calc p (w_sig σ) ≤ ∑ r : Fin M, p (rademacherSign σ r • z_dec r.1) :=
            hsum_p_le Finset.univ (fun r ↦ rademacherSign σ r • z_dec r.1)
        _ = ∑ r : Fin M, |rademacherSign σ r| * p (z_dec r.1) :=
            Finset.sum_congr rfl fun r _ ↦ map_smul_eq_mul p _ _
        _ ≤ ∑ r : Fin M, 1 * q (z_dec r.1) := Finset.sum_le_sum fun r _ ↦ by
            rw [abs_rademacherSign]; exact mul_le_mul_of_nonneg_left (hpq (z_dec r.1)) zero_le_one
        _ = 0 := Finset.sum_eq_zero fun r _ ↦ by rw [hz_dec r.1, mul_zero]
    let bad_Z (σ : Fin M → Bool) : Set (SkorokhodIcc T (StrongDual ℝ N)) :=
      { X | 0 < supAbsFunctional (skorokhodIccEquivD01 hT (SkorokhodIcc.evalDual (w_sig σ) X)) }
    have hbadZ_meas : ∀ σ, MeasurableSet (bad_Z σ) := fun σ ↦
      ((isOpen_Ioi.preimage continuous_supAbsFunctional).preimage
        ((skorokhodIccEquivD01 hT).continuous.comp
          (SkorokhodIcc.continuous_evalDual (w_sig σ)))).measurableSet
    have hbadZ_prob : ∀ σ, (μ n : Measure (SkorokhodIcc T (StrongDual ℝ N))) (bad_Z σ) ≤
        2 * η₀ := fun σ ↦ by
      have hb := hbaire (w_sig σ) n; dsimp only [p] at *; rw [hp_w σ, mul_zero] at hb; exact hb
    let Ez : Set (SkorokhodIcc T (StrongDual ℝ N)) :=
      { X | (Fintype.card (Fin M → Bool) : ℝ) ≤
        (24 : ℝ) * ((Finset.univ.filter fun σ : Fin M → Bool ↦ X ∈ bad_Z σ).card : ℝ) }
    have h48 : (24 : ℝ≥0∞) * (2 * η₀) = 48 * η₀ := by
      rw [← mul_assoc]; congr 1; norm_num
    have hEz_le : (μ n : Measure (SkorokhodIcc T (StrongDual ℝ N))) Ez ≤ 48 * η₀ :=
      (measure_filter_card_ge_le (μ n : Measure _) bad_Z hbadZ_meas hbadZ_prob 24).trans_eq h48
    have hsub : (Fset M)ᶜ ⊆ Ez := fun X hX ↦ by
      by_contra hnotEz
      simp only [Ez, Set.mem_ofPred_eq, not_le] at hnotEz
      apply hX; intro t r hr
      let a_vec : Fin M → ℝ := fun j ↦ X t (z_dec j.1)
      let V : ℝ := ∑ j : Fin M, (a_vec j) ^ 2
      have hV_eq_zero : V = 0 := by
        by_contra hVne
        have hVpos : 0 < V :=
          lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hVne)
        have hpz := rademacher_paley_zygmund a_vec hVpos
        let A_pz := Finset.univ.filter fun σ : Fin M → Bool ↦
          V / 2 ≤ (∑ j : Fin M, rademacherSign σ j * a_vec j) ^ 2
        let B_badZ := Finset.univ.filter fun σ : Fin M → Bool ↦ X ∈ bad_Z σ
        have hnonempty : (A_pz \ B_badZ).Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
          have hcard_le : (A_pz.card : ℝ) ≤ (B_badZ.card : ℝ) := by
            exact_mod_cast Finset.card_le_card hempty
          have htot : (Fintype.card (Fin M → Bool) : ℝ) = (2 : ℝ) ^ Fintype.card (Fin M) := by
            simp [Fintype.card_bool]
          linarith
        rcases hnonempty with ⟨σ, hσ⟩
        rw [Finset.mem_sdiff] at hσ
        have hσ_pz := (Finset.mem_filter.mp hσ.1).2
        have hσ_Z : supAbsFunctional (skorokhodIccEquivD01 hT (SkorokhodIcc.evalDual (w_sig σ) X)) =
            0 := by
          have hnot := hσ.2; simp only [B_badZ, Finset.mem_filter, Finset.mem_univ, true_and,
            bad_Z, Set.mem_ofPred_eq, not_lt] at hnot
          exact le_antisymm hnot (supAbsFunctional_nonneg _)
        have hval_abs : |X t (w_sig σ)| ≤ 0 := calc
          |X t (w_sig σ)| ≤ supAbsFunctional
              (skorokhodIccEquivD01 hT (SkorokhodIcc.evalDual (w_sig σ) X)) := by
            simpa [skorokhodIccEquivD01_apply, SkorokhodIcc.evalDual_apply] using
              abs_apply_le_supAbsFunctional
                (skorokhodIccEquivD01 hT (SkorokhodIcc.evalDual (w_sig σ) X))
                ((iccZeroOneOrderIso T hT).symm t)
          _ = 0 := hσ_Z
        have hval0 : X t (w_sig σ) = 0 := abs_eq_zero.mp (le_antisymm hval_abs (abs_nonneg _))
        have hval_eq : X t (w_sig σ) = ∑ j : Fin M, rademacherSign σ j * a_vec j := by
          simp only [w_sig, map_sum, map_smul, smul_eq_mul, a_vec]
        rw [← hval_eq, hval0, zero_pow two_ne_zero] at hσ_pz; linarith
      have hsingle : (X t) (z_dec r) ^ 2 ≤ V :=
        Finset.single_le_sum (fun (j : Fin M) _ ↦ sq_nonneg (a_vec j))
          (Finset.mem_univ (⟨r, hr⟩ : Fin M))
      exact sq_eq_zero_iff.mp (le_antisymm (hsingle.trans_eq hV_eq_zero) (sq_nonneg _))
    exact (measure_mono hsub).trans hEz_le
  let A₁ : Set (SkorokhodIcc T (StrongDual ℝ N)) := (⋂ M : ℕ, G M) ∩ (⋂ M : ℕ, Fset M)
  have hGc_mono : Monotone fun M : ℕ ↦ (G M)ᶜ := fun _ _ h ↦
    Set.compl_subset_compl.mpr fun X hX t ↦
      (Finset.sum_le_sum_of_subset_of_nonneg (hFfin_mono h) fun _ _ _ ↦ sq_nonneg _).trans (hX t)
  have hFc_mono : Monotone fun M : ℕ ↦ (Fset M)ᶜ := fun _ _ h ↦
    Set.compl_subset_compl.mpr fun X hX t r hr ↦ hX t r (hr.trans_le h)
  refine ⟨k₀, R, A₁, hR_pos, (MeasurableSet.iInter hG_meas).inter (MeasurableSet.iInter hF_meas),
    fun n ↦ ?_, fun X hX t x ↦ ?_⟩
  · calc (μ n : Measure (SkorokhodIcc T (StrongDual ℝ N))) A₁ᶜ
        = (μ n : Measure _) ((⋃ M : ℕ, (G M)ᶜ) ∪ (⋃ M : ℕ, (Fset M)ᶜ)) := by
          simp [A₁, Set.compl_iInter]
      _ ≤ (μ n : Measure _) (⋃ M : ℕ, (G M)ᶜ) + (μ n : Measure _) (⋃ M : ℕ, (Fset M)ᶜ) :=
          measure_union_le _ _
      _ = (⨆ M : ℕ, (μ n : Measure _) (G M)ᶜ) + (⨆ M : ℕ, (μ n : Measure _) (Fset M)ᶜ) := by
          rw [hGc_mono.measure_iUnion, hFc_mono.measure_iUnion]
      _ ≤ 60 * η₀ + 48 * η₀ := add_le_add (iSup_le fun M ↦ hG_bound M n)
          (iSup_le fun M ↦ hF_bound M n)
      _ = 108 * η₀ := by ring
  · have hd_bound : ∀ r : ℕ, |X t (d r)| ≤ R * q (d r) := fun r ↦ by
      let M : ℕ := max (r + 1) ((F_dec r).sup (fun i ↦ f_inj i + 1))
      have hF_sub : F_dec r ⊆ Ffin M := fun i hi ↦ by
        simp only [Ffin, Finset.mem_preimage, Finset.mem_range]
        exact (Nat.lt_succ_self (f_inj i)).trans_le
          ((Finset.le_sup (f := fun i ↦ f_inj i + 1) hi).trans (le_max_right _ _))
      have hz0' : X t (z_dec r) = 0 :=
        (Set.mem_iInter.mp hX.2 M) t r ((Nat.lt_succ_self r).trans_le (le_max_left _ _))
      have hG_M : ∑ i ∈ F_dec r, (X t (u i)) ^ 2 ≤ C_sq :=
        (Finset.sum_le_sum_of_subset_of_nonneg hF_sub fun _ _ _ ↦ sq_nonneg _).trans
          ((Set.mem_iInter.mp hX.1 M) t)
      have hexp : X t (d r) = ∑ i ∈ F_dec r, c_dec r i * X t (u i) := by
        rw [hd_dec r, map_add, hz0', add_zero, map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (F_dec r) (c_dec r) (fun i ↦ X t (u i))
      have hsq : (X t (d r)) ^ 2 ≤ (q (d r)) ^ 2 * C_sq := by
        rw [hexp]
        refine hcs.trans ((mul_le_mul_of_nonneg_left hG_M
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans_eq ?_)
        rw [← hparseval r]
      have hR_sq : (q (d r)) ^ 2 * C_sq ≤ (R * q (d r)) ^ 2 := by
        have hCR : C_sq ≤ R ^ 2 := by
          have : (Real.sqrt C_sq) ^ 2 = C_sq := Real.sq_sqrt hC_sq_nn
          nlinarith [Real.sqrt_nonneg C_sq]
        nlinarith [sq_nonneg (q (d r))]
      exact abs_le.mpr (abs_le_of_sq_le_sq' (hsq.trans hR_sq)
        (mul_nonneg hR_pos.le (apply_nonneg q _)))
    have hclosed : IsClosed { y : N | |X t y| ≤ R * q y } :=
      isClosed_le (X t).continuous.abs (continuous_const.mul (h_ws.continuous_seminorm (k₀ + 1)))
    have hdense_mem : { y : N | |X t y| ≤ R * q y } = Set.univ := by
      rw [← Set.univ_subset_iff, ← hd.closure_range]
      exact closure_minimal (by rintro _ ⟨r, rfl⟩; exact hd_bound r) hclosed
    exact (Set.eq_univ_iff_forall.mp hdense_mem) x

end ProbabilityTheory

end PaperLib
