module

public import PaperLib.Analysis.SidonSet.Basic

import Mathlib.Algebra.Order.Chebyshev

/-!
# Sharpness of All-Exponent Quantification: A Non-Sidon $\Lambda(4)$ Sumset

This module constructs under standard Lean axioms an infinite subset of `d → ℤ`—the base-$5$
even–odd sumset
$\{(5^{2j} + 5^{2k + 1})\delta_{i_0} : j, k \in \mathbb{N}\}$—that is unconditionally a
$\Lambda(4)$ set with constant $\sqrt{2}$, yet fails to be a Sidon set. This demonstrates that
boundedness of the $\Lambda(p)$ constant at a single exponent $p = 4 > 2$ does not imply the Sidon
property, so the quantification over all $p > 2$ with $O(\sqrt{p})$ growth in Pisier's theorem is
essential.

## Main declarations

* `UnitAddTorus.evenOddPowFiveSumSet`: the frequency set of vectors vanishing outside `i₀` with
  `i₀`-coordinate $5^{2j} + 5^{2k + 1}$ (`j k : ℕ`).
* `UnitAddTorus.evenOddPowFiveSumSet_infinite`: `evenOddPowFiveSumSet i₀` is infinite.
* `UnitAddTorus.isLambdaSetWith_four_evenOddPowFiveSumSet`,
  `UnitAddTorus.isLambdaSet_four_evenOddPowFiveSumSet`: `evenOddPowFiveSumSet i₀` is a $\Lambda(4)$
  set with constant `Real.sqrt 2`.
* `UnitAddTorus.not_isSidonSet_evenOddPowFiveSumSet`: `evenOddPowFiveSumSet i₀` is not a Sidon set
  (proved via $2^m \times 2^m$ Walsh–Hadamard sign matrices).
-/

@[expose] public section

open scoped BigOperators ComplexConjugate
open MeasureTheory

namespace UnitAddTorus

section PowFiveSumSet

/-- The even–odd base-$5$ sumset along coordinate `i₀ : d`, consisting of all integer frequency
vectors vanishing outside `i₀` whose `i₀`-coordinate equals $5^{2j} + 5^{2k + 1}$ for some
`j k : ℕ`. -/
def evenOddPowFiveSumSet {d : Type*} (i₀ : d) : Set (d → ℤ) :=
  {ξ | (∀ i ≠ i₀, ξ i = 0) ∧ ∃ j k : ℕ, ξ i₀ = (5 : ℤ) ^ (2 * j) + (5 : ℤ) ^ (2 * k + 1)}

/-- Definitional unfolding of `UnitAddTorus.evenOddPowFiveSumSet`. -/
theorem evenOddPowFiveSumSet_def {d : Type*} (i₀ : d) :
    evenOddPowFiveSumSet i₀ =
      {ξ | (∀ i ≠ i₀, ξ i = 0) ∧ ∃ j k : ℕ, ξ i₀ = (5 : ℤ) ^ (2 * j) + (5 : ℤ) ^ (2 * k + 1)} :=
  rfl

/-- Membership characterization for `UnitAddTorus.evenOddPowFiveSumSet`. -/
@[simp, grind =]
theorem mem_evenOddPowFiveSumSet_iff {d : Type*} {i₀ : d} {ξ : d → ℤ} :
    ξ ∈ evenOddPowFiveSumSet i₀ ↔
      (∀ i ≠ i₀, ξ i = 0) ∧ ∃ j k : ℕ, ξ i₀ = (5 : ℤ) ^ (2 * j) + (5 : ℤ) ^ (2 * k + 1) :=
  Iff.rfl

/-- Coordinate-single characterization of membership in `UnitAddTorus.evenOddPowFiveSumSet`. -/
theorem mem_evenOddPowFiveSumSet_iff_piSingle {d : Type*} [DecidableEq d] {i₀ : d} {ξ : d → ℤ} :
    ξ ∈ evenOddPowFiveSumSet i₀ ↔
      ∃ j k : ℕ, ξ = ((5 : ℤ) ^ (2 * j) + (5 : ℤ) ^ (2 * k + 1)) • Pi.single i₀ (1 : ℤ) := by
  rw [mem_evenOddPowFiveSumSet_iff]
  refine ⟨fun ⟨h0, j, k, hval⟩ ↦ ⟨j, k, funext fun i ↦ ?_⟩, ?_⟩
  · by_cases hi : i = i₀
    · subst hi; simp [hval]
    · simp [hi, h0 i hi]
  · rintro ⟨j, k, rfl⟩
    exact ⟨fun i hi ↦ by simp [hi], j, k, by simp⟩

/-! ### 1. Base-$25$ digit separation and additive representation bound -/

private def IsSumAtMostTwoPow25 (X : ℕ) : Prop :=
  X = 0 ∨ (∃ a : ℕ, X = 25 ^ a) ∨ ∃ a b : ℕ, X = 25 ^ a + 25 ^ b

private lemma pow25_divMod (a : ℕ) :
    ∃ q r : ℕ, (q = 0 ∨ ∃ c : ℕ, q = 25 ^ c) ∧ r ≤ 1 ∧ 25 ^ a = 25 * q + r := by
  cases a with
  | zero => exact ⟨0, 1, Or.inl rfl, le_rfl, by norm_num⟩
  | succ c => exact ⟨25 ^ c, 0, Or.inr ⟨c, rfl⟩, Nat.zero_le _, by rw [pow_succ']; omega⟩

private lemma isSumAtMostTwoPow25_divMod {X : ℕ} (hX : IsSumAtMostTwoPow25 X) :
    ∃ Q r : ℕ, IsSumAtMostTwoPow25 Q ∧ r ≤ 2 ∧ X = 25 * Q + r := by
  rcases hX with rfl | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
  · exact ⟨0, 0, Or.inl rfl, Nat.zero_le _, by omega⟩
  · obtain ⟨q, r, hq, hr, heq⟩ := pow25_divMod a
    refine ⟨q, r, ?_, by omega, heq⟩
    rcases hq with rfl | ⟨c, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨c, rfl⟩)
  · obtain ⟨qa, ra, hqa, hra, ha⟩ := pow25_divMod a
    obtain ⟨qb, rb, hqb, hrb, hb⟩ := pow25_divMod b
    refine ⟨qa + qb, ra + rb, ?_, by omega, by omega⟩
    rcases hqa with rfl | ⟨ca, rfl⟩ <;> rcases hqb with rfl | ⟨cb, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨cb, by simp⟩)
    · exact Or.inr (Or.inl ⟨ca, by simp⟩)
    · exact Or.inr (Or.inr ⟨ca, cb, rfl⟩)

private lemma eq_of_add_five_mul_eq :
    ∀ n : ℕ, ∀ {A B A' B' : ℕ}, A + B + A' + B' ≤ n →
      IsSumAtMostTwoPow25 A → IsSumAtMostTwoPow25 B →
      IsSumAtMostTwoPow25 A' → IsSumAtMostTwoPow25 B' →
      A + 5 * B = A' + 5 * B' → A = A' ∧ B = B'
  | 0, A, B, A', B', hle, _, _, _, _, _ => by omega
  | n + 1, A, B, A', B', hle, hA, hB, hA', hB', heq => by
      obtain ⟨QA, rA, hQA, hrA, eqA⟩ := isSumAtMostTwoPow25_divMod hA
      obtain ⟨QB, rB, hQB, hrB, eqB⟩ := isSumAtMostTwoPow25_divMod hB
      obtain ⟨QA', rA', hQA', hrA', eqA'⟩ := isSumAtMostTwoPow25_divMod hA'
      obtain ⟨QB', rB', hQB', hrB', eqB'⟩ := isSumAtMostTwoPow25_divMod hB'
      have hstep : rA = rA' ∧ rB = rB' ∧ QA + 5 * QB = QA' + 5 * QB' := by omega
      rcases Nat.eq_zero_or_pos (QA + QB + QA' + QB') with h0 | hpos
      · omega
      · have hQle : QA + QB + QA' + QB' ≤ n := by omega
        obtain ⟨h1, h2⟩ := eq_of_add_five_mul_eq n hQle hQA hQB hQA' hQB' hstep.2.2
        omega

private lemma pow25_ordered_unique {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂)
    (h : 25 ^ a₁ + 25 ^ a₂ = 25 ^ b₁ + 25 ^ b₂) : a₁ = b₁ ∧ a₂ = b₂ := by
  have hnot_lt : ∀ {x₁ x₂ y₁ y₂ : ℕ}, x₁ ≤ x₂ → y₁ ≤ y₂ → x₁ < y₁ →
      25 ^ x₁ + 25 ^ x₂ ≠ 25 ^ y₁ + 25 ^ y₂ := by
    intro x₁ x₂ y₁ y₂ hx hy hlt heq
    have hmul : 25 ^ x₁ * (1 + 25 ^ (x₂ - x₁)) =
        25 ^ x₁ * (25 * (25 ^ (y₁ - x₁ - 1) + 25 ^ (y₂ - x₁ - 1))) := by
      have h1 : 25 ^ x₂ = 25 ^ x₁ * 25 ^ (x₂ - x₁) := by
        rw [← pow_add, Nat.add_sub_of_le hx]
      have h2 : 25 ^ y₁ = 25 ^ x₁ * (25 * 25 ^ (y₁ - x₁ - 1)) := by
        rw [← pow_succ', ← pow_add, show x₁ + (y₁ - x₁ - 1 + 1) = y₁ by omega]
      have h3 : 25 ^ y₂ = 25 ^ x₁ * (25 * 25 ^ (y₂ - x₁ - 1)) := by
        rw [← pow_succ', ← pow_add, show x₁ + (y₂ - x₁ - 1 + 1) = y₂ by omega]
      linarith
    have hcancel := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 25 ^ x₁) hmul
    cases d : x₂ - x₁ with
    | zero => rw [d] at hcancel; norm_num at hcancel; omega
    | succ k => rw [d, pow_succ'] at hcancel; omega
  have hab : a₁ = b₁ := by
    rcases lt_trichotomy a₁ b₁ with hlt | rfl | hgt
    · exact (hnot_lt ha hb hlt h).elim
    · rfl
    · exact (hnot_lt hb ha hgt h.symm).elim
  subst hab
  exact ⟨rfl, Nat.pow_right_injective (by decide : 2 ≤ 25) (Nat.add_left_cancel h)⟩

private lemma pow25_pair_unique {a₁ a₂ b₁ b₂ : ℕ}
    (h : 25 ^ a₁ + 25 ^ a₂ = 25 ^ b₁ + 25 ^ b₂) :
    (a₁ = b₁ ∧ a₂ = b₂) ∨ (a₁ = b₂ ∧ a₂ = b₁) := by
  rcases le_total a₁ a₂ with ha | ha <;> rcases le_total b₁ b₂ with hb | hb
  · exact Or.inl (pow25_ordered_unique ha hb h)
  · obtain ⟨h1, h2⟩ := pow25_ordered_unique ha hb (by linarith)
    exact Or.inr ⟨h1, h2⟩
  · obtain ⟨h1, h2⟩ := pow25_ordered_unique ha hb (by linarith)
    exact Or.inr ⟨h2, h1⟩
  · obtain ⟨h1, h2⟩ := pow25_ordered_unique ha hb (by linarith)
    exact Or.inl ⟨h2, h1⟩

private lemma pow5_even_odd_sum_unique {j₁ k₁ j₂ k₂ j₁' k₁' j₂' k₂' : ℕ}
    (h : ((5 : ℤ) ^ (2 * j₁) + (5 : ℤ) ^ (2 * k₁ + 1)) +
        ((5 : ℤ) ^ (2 * j₂) + (5 : ℤ) ^ (2 * k₂ + 1)) =
      ((5 : ℤ) ^ (2 * j₁') + (5 : ℤ) ^ (2 * k₁' + 1)) +
        ((5 : ℤ) ^ (2 * j₂') + (5 : ℤ) ^ (2 * k₂' + 1))) :
    ((j₁ = j₁' ∧ j₂ = j₂') ∨ (j₁ = j₂' ∧ j₂ = j₁')) ∧
      ((k₁ = k₁' ∧ k₂ = k₂') ∨ (k₁ = k₂' ∧ k₂ = k₁')) := by
  have hnat : (5 ^ (2 * j₁) + 5 ^ (2 * k₁ + 1)) + (5 ^ (2 * j₂) + 5 ^ (2 * k₂ + 1)) =
      (5 ^ (2 * j₁') + 5 ^ (2 * k₁' + 1)) + (5 ^ (2 * j₂') + 5 ^ (2 * k₂' + 1)) := by
    exact_mod_cast h
  have hev (j : ℕ) : 5 ^ (2 * j) = 25 ^ j := by rw [pow_mul]; norm_num
  have hod (k : ℕ) : 5 ^ (2 * k + 1) = 5 * 25 ^ k := by rw [pow_succ', pow_mul]; norm_num
  simp only [hev, hod] at hnat
  have hlin : (25 ^ j₁ + 25 ^ j₂) + 5 * (25 ^ k₁ + 25 ^ k₂) =
      (25 ^ j₁' + 25 ^ j₂') + 5 * (25 ^ k₁' + 25 ^ k₂') := by linarith
  obtain ⟨hA, hB⟩ := eq_of_add_five_mul_eq _ le_rfl
    (Or.inr (Or.inr ⟨j₁, j₂, rfl⟩)) (Or.inr (Or.inr ⟨k₁, k₂, rfl⟩))
    (Or.inr (Or.inr ⟨j₁', j₂', rfl⟩)) (Or.inr (Or.inr ⟨k₁', k₂', rfl⟩)) hlin
  exact ⟨pow25_pair_unique hA, pow25_pair_unique hB⟩

private lemma pow5_even_odd_inj {j₁ k₁ j₂ k₂ : ℕ}
    (h : (5 : ℤ) ^ (2 * j₁) + (5 : ℤ) ^ (2 * k₁ + 1) =
      (5 : ℤ) ^ (2 * j₂) + (5 : ℤ) ^ (2 * k₂ + 1)) :
    j₁ = j₂ ∧ k₁ = k₂ := by
  obtain ⟨hj, hk⟩ := @pow5_even_odd_sum_unique j₁ k₁ j₁ k₁ j₂ k₂ j₂ k₂ (by linarith)
  exact ⟨by rcases hj with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1,
    by rcases hk with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1⟩

/-- `UnitAddTorus.evenOddPowFiveSumSet i₀` is infinite for any coordinate `i₀ : d`. -/
theorem evenOddPowFiveSumSet_infinite {d : Type*} (i₀ : d) :
    (evenOddPowFiveSumSet i₀).Infinite := by
  classical
  let f : ℕ → d → ℤ := fun j ↦ ((5 : ℤ) ^ (2 * j) + (5 : ℤ) ^ (2 * 0 + 1)) • Pi.single i₀ 1
  refine Set.infinite_of_injective_forall_mem (f := f) (fun j₁ j₂ h ↦ ?_) (fun j ↦ ?_)
  · have hval := congrFun h i₀
    simp only [f, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at hval
    exact (pow5_even_odd_inj hval).1
  · exact (mem_evenOddPowFiveSumSet_iff_piSingle).2 ⟨j, 0, rfl⟩

/-! ### 2. $\Lambda(4)$ bound with constant $\sqrt{2}$ (under standard Lean axioms)-/

/-- **$\Lambda(4)$ bound (under standard Lean axioms)**: `UnitAddTorus.evenOddPowFiveSumSet i₀` is a
  $\Lambda(4)$ set
with constant `Real.sqrt 2`. -/
theorem isLambdaSetWith_four_evenOddPowFiveSumSet {d : Type*} [Fintype d] (i₀ : d) :
    IsLambdaSetWith 4 (evenOddPowFiveSumSet i₀) (Real.sqrt 2) := by
  classical
  intro F hF c
  let P := trigPolyMap F c
  let φ : ℕ → ℕ → d → ℤ := fun j k ↦
    ((5 : ℤ) ^ (2 * j) + (5 : ℤ) ^ (2 * k + 1)) • Pi.single i₀ (1 : ℤ)
  let F₂ : Finset (d → ℤ) := (F ×ˢ F).image fun p ↦ p.1 + p.2
  let R : (d → ℤ) → Finset ((d → ℤ) × (d → ℤ)) := fun η ↦
    (F ×ˢ F).filter fun p ↦ p.1 + p.2 = η
  let b : (d → ℤ) → ℂ := fun η ↦ ∑ p ∈ R η, c p.1 * c p.2
  have hcard_R (η : d → ℤ) : (R η).card ≤ 4 := by
    by_cases hne : (R η).Nonempty
    · obtain ⟨⟨ξ₁, ξ₂⟩, hmem₀⟩ := hne
      have hξ₁ := (mem_evenOddPowFiveSumSet_iff_piSingle).1
        (hF (Finset.mem_product.1 (Finset.mem_filter.1 hmem₀).1).1)
      have hξ₂ := (mem_evenOddPowFiveSumSet_iff_piSingle).1
        (hF (Finset.mem_product.1 (Finset.mem_filter.1 hmem₀).1).2)
      obtain ⟨j₁, k₁, rfl⟩ := hξ₁
      obtain ⟨j₂, k₂, rfl⟩ := hξ₂
      have hη₀ : φ j₁ k₁ + φ j₂ k₂ = η := (Finset.mem_filter.1 hmem₀).2
      let Cands : Finset (ℕ × ℕ) := ({j₁, j₂} : Finset ℕ) ×ˢ ({k₁, k₂} : Finset ℕ)
      let g : ℕ × ℕ → (d → ℤ) × (d → ℤ) := fun jk ↦ (φ jk.1 jk.2, η - φ jk.1 jk.2)
      have hsub : R η ⊆ Cands.image g := by
        intro ⟨ξ₁', ξ₂'⟩ hp
        have hp_prod := (Finset.mem_filter.1 hp).1
        have hp_sum : ξ₁' + ξ₂' = η := (Finset.mem_filter.1 hp).2
        obtain ⟨j₁', k₁', h1'⟩ :=
          (mem_evenOddPowFiveSumSet_iff_piSingle).1 (hF (Finset.mem_product.1 hp_prod).1)
        obtain ⟨j₂', k₂', h2'⟩ :=
          (mem_evenOddPowFiveSumSet_iff_piSingle).1 (hF (Finset.mem_product.1 hp_prod).2)
        dsimp only at h1' h2'
        have hval := congrFun (hp_sum.trans hη₀.symm) i₀
        rw [Pi.add_apply, Pi.add_apply, h1', h2'] at hval
        simp only [φ, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at hval
        obtain ⟨hj, hk⟩ := pow5_even_odd_sum_unique hval
        refine Finset.mem_image.2 ⟨(j₁', k₁'), Finset.mem_product.2 ⟨?_, ?_⟩, ?_⟩
        · rcases hj with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
        · rcases hk with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
        · dsimp only [g, φ]; rw [← h1', ← hp_sum, add_sub_cancel_left]
      calc (R η).card ≤ (Cands.image g).card := Finset.card_le_card hsub
        _ ≤ Cands.card := Finset.card_image_le
        _ = ({j₁, j₂} : Finset ℕ).card * ({k₁, k₂} : Finset ℕ).card := Finset.card_product _ _
        _ ≤ 2 * 2 := Nat.mul_le_mul (Finset.card_le_two) (Finset.card_le_two)
        _ = 4 := rfl
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne]; simp
  have hP_sq (x : UnitAddTorus d) : P x ^ 2 = trigPolyMap F₂ b x := by
    calc P x ^ 2 = (∑ ξ₁ ∈ F, c ξ₁ * mFourier ξ₁ x) * (∑ ξ₂ ∈ F, c ξ₂ * mFourier ξ₂ x) := by
            simp [P, sq]
      _ = ∑ p ∈ F ×ˢ F, (c p.1 * c p.2) * mFourier (p.1 + p.2) x := by
            rw [Finset.sum_mul_sum, ← Finset.sum_product']
            exact Finset.sum_congr rfl fun p _ ↦ by rw [mFourier_add]; ring
      _ = ∑ η ∈ F₂, ∑ p ∈ R η, (c p.1 * c p.2) * mFourier (p.1 + p.2) x :=
            (Finset.sum_fiberwise_of_maps_to
              (fun p hp ↦ Finset.mem_image_of_mem _ hp) _).symm
      _ = trigPolyMap F₂ b x := by
            rw [trigPolyMap_apply]
            refine Finset.sum_congr rfl fun η _ ↦ ?_
            simp only [b, Finset.sum_mul]
            exact Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.1 hp).2]
  have hb_sq (η : d → ℤ) : ‖b η‖ ^ 2 ≤ 4 * ∑ p ∈ R η, ‖c p.1‖ ^ 2 * ‖c p.2‖ ^ 2 := by
    calc ‖b η‖ ^ 2 ≤ (∑ p ∈ R η, ‖c p.1 * c p.2‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ (R η).card * ∑ p ∈ R η, ‖c p.1 * c p.2‖ ^ 2 :=
            sq_sum_le_card_mul_sum_sq
      _ ≤ 4 * ∑ p ∈ R η, ‖c p.1‖ ^ 2 * ‖c p.2‖ ^ 2 := by
            simp_rw [norm_mul, mul_pow]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_R η)
              (Finset.sum_nonneg fun _ _ ↦ by positivity)
  have hl4_pow : (torusLpNorm 4 P) ^ 4 ≤ (Real.sqrt 2 * torusLpNorm 2 P) ^ 4 := by
    have hnorm4 : (torusLpNorm 4 P) ^ 4 = ∫ x : UnitAddTorus d, ‖P x‖ ^ 4 ∂haarMeasure d := by
      simpa only [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using
        torusLpNorm_rpow (by norm_num : (0 : ℝ) < 4) P
    have hsq_int : ∫ x : UnitAddTorus d, ‖P x‖ ^ 4 ∂haarMeasure d = ∑ η ∈ F₂, ‖b η‖ ^ 2 := by
      rw [show (fun x : UnitAddTorus d ↦ ‖P x‖ ^ 4) = fun x ↦ ‖trigPolyMap F₂ b x‖ ^ 2 from
        funext fun x ↦ by rw [← hP_sq x, norm_pow]; ring, integral_norm_sq_trigPolyMap]
    have hfib : (∑ η ∈ F₂, ∑ p ∈ R η, ‖c p.1‖ ^ 2 * ‖c p.2‖ ^ 2) =
        (∑ ξ ∈ F, ‖c ξ‖ ^ 2) ^ 2 := by
      rw [Finset.sum_fiberwise_of_maps_to (fun p hp ↦ Finset.mem_image_of_mem _ hp),
        Finset.sum_product' F F (fun ξ₁ ξ₂ ↦ ‖c ξ₁‖ ^ 2 * ‖c ξ₂‖ ^ 2),
        ← Finset.sum_mul_sum, sq]
    have hrhs : (Real.sqrt 2 * torusLpNorm 2 P) ^ 4 = 4 * (∑ ξ ∈ F, ‖c ξ‖ ^ 2) ^ 2 := by
      rw [mul_pow, show (Real.sqrt 2) ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 by ring,
        Real.sq_sqrt zero_le_two,
        show (torusLpNorm 2 P) ^ 4 = ((torusLpNorm 2 P) ^ 2) ^ 2 by ring,
        torusLpNorm_two_trigPolyMap,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      ring
    calc (torusLpNorm 4 P) ^ 4 = ∑ η ∈ F₂, ‖b η‖ ^ 2 := hnorm4.trans hsq_int
      _ ≤ ∑ η ∈ F₂, 4 * ∑ p ∈ R η, ‖c p.1‖ ^ 2 * ‖c p.2‖ ^ 2 :=
          Finset.sum_le_sum fun η _ ↦ hb_sq η
      _ = 4 * (∑ ξ ∈ F, ‖c ξ‖ ^ 2) ^ 2 := by rw [← Finset.mul_sum, hfib]
      _ = (Real.sqrt 2 * torusLpNorm 2 P) ^ 4 := hrhs.symm
  exact le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0)
    (mul_nonneg (Real.sqrt_nonneg _) (torusLpNorm_nonneg _ _)) hl4_pow

/-- `UnitAddTorus.evenOddPowFiveSumSet i₀` is a $\Lambda(4)$ set. -/
theorem isLambdaSet_four_evenOddPowFiveSumSet {d : Type*} [Fintype d] (i₀ : d) :
    IsLambdaSet 4 (evenOddPowFiveSumSet i₀) :=
  ⟨Real.sqrt 2, Real.sqrt_nonneg 2, isLambdaSetWith_four_evenOddPowFiveSumSet i₀⟩

/-! ### 3. Walsh–Hadamard disproof of the Sidon property -/

private def binVal : ∀ {m : ℕ}, (Fin m → Bool) → ℕ
  | 0, _ => 0
  | _ + 1, u => (if u 0 then 1 else 0) + 2 * binVal (fun r ↦ u r.succ)

private lemma binVal_injective : ∀ {m : ℕ}, Function.Injective (@binVal m)
  | 0, u₁, u₂, _ => funext fun r ↦ Fin.elim0 r
  | m + 1, u₁, u₂, h => by
      simp only [binVal] at h
      cases h1 : u₁ 0 <;> cases h2 : u₂ 0 <;>
        simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at h
      · have htail : (fun r : Fin m ↦ u₁ r.succ) = fun r ↦ u₂ r.succ :=
          binVal_injective (by omega)
        ext r; exact Fin.cases (h1.trans h2.symm) (congrFun htail) r
      · omega
      · omega
      · have htail : (fun r : Fin m ↦ u₁ r.succ) = fun r ↦ u₂ r.succ :=
          binVal_injective (by omega)
        ext r; exact Fin.cases (h1.trans h2.symm) (congrFun htail) r

private def walshReal {m : ℕ} (u v : Fin m → Bool) : ℝ :=
  ∏ r : Fin m, if (u r && v r) then (-1 : ℝ) else 1

private lemma abs_walshReal {m : ℕ} (u v : Fin m → Bool) : |walshReal u v| = 1 := by
  rw [walshReal, Finset.abs_prod]
  exact Finset.prod_eq_one fun r _ ↦ by cases u r && v r <;> norm_num

private lemma sum_walshReal_mul {m : ℕ} (v₁ v₂ : Fin m → Bool) :
    ∑ u : Fin m → Bool, walshReal u v₁ * walshReal u v₂ =
      if v₁ = v₂ then (2 : ℝ) ^ m else 0 := by
  classical
  have hprod : (∑ u : Fin m → Bool, walshReal u v₁ * walshReal u v₂) =
      ∏ r : Fin m, ∑ b : Bool,
        (if (b && v₁ r) then (-1 : ℝ) else 1) * (if (b && v₂ r) then (-1 : ℝ) else 1) := by
    simp only [walshReal, ← Finset.prod_mul_distrib]
    exact (Fintype.prod_sum fun (r : Fin m) (b : Bool) ↦
      (if (b && v₁ r) then (-1 : ℝ) else 1) * (if (b && v₂ r) then (-1 : ℝ) else 1)).symm
  rw [hprod]
  split_ifs with hv
  · subst hv
    have hfac (r : Fin m) : (∑ b : Bool,
        (if (b && v₁ r) then (-1 : ℝ) else 1) * (if (b && v₁ r) then (-1 : ℝ) else 1)) = 2 := by
      rw [Fintype.sum_bool]; cases v₁ r <;> norm_num
    simp_rw [hfac]; simp
  · obtain ⟨r₀, hr₀⟩ := Function.ne_iff.mp hv
    refine Finset.prod_eq_zero (Finset.mem_univ r₀) ?_
    rw [Fintype.sum_bool]; cases h1 : v₁ r₀ <;> cases h2 : v₂ r₀ <;> simp_all

/-- **Non-Sidon sharpness theorem (under standard Lean axioms)**: `UnitAddTorus.evenOddPowFiveSumSet
  i₀` is not a Sidon
set. Together with `UnitAddTorus.isLambdaSetWith_four_evenOddPowFiveSumSet`, this shows under
standard Lean axioms
that boundedness of the $\Lambda(p)$ constant at a single exponent $p = 4 > 2$ does not imply
`IsSidonSet`. -/
theorem not_isSidonSet_evenOddPowFiveSumSet {d : Type*} [Fintype d] (i₀ : d) :
    ¬ IsSidonSet (evenOddPowFiveSumSet i₀) := by
  classical
  rintro ⟨C, hC0, hS⟩
  let m : ℕ := Nat.floor (C ^ 2) + 1
  have hC_lt : C ^ 2 < (2 : ℝ) ^ m := by
    have h1 : C ^ 2 < (m : ℝ) := by
      have hfl := Nat.lt_floor_add_one (C ^ 2); push_cast [m]; exact hfl
    have h2 : (m : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_pow_self one_lt_two
    exact h1.trans h2
  let B := Fin m → Bool
  have hcardB : Fintype.card B = 2 ^ m := by
    dsimp only [B]; rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  let evenF : B → d → ℤ := fun u ↦ ((5 : ℤ) ^ (2 * binVal u)) • Pi.single i₀ (1 : ℤ)
  let oddF : B → d → ℤ := fun v ↦ ((5 : ℤ) ^ (2 * binVal v + 1)) • Pi.single i₀ (1 : ℤ)
  let ψ : B × B → d → ℤ := fun p ↦ evenF p.1 + oddF p.2
  have hψ_eq (p : B × B) : ψ p =
      ((5 : ℤ) ^ (2 * binVal p.1) + (5 : ℤ) ^ (2 * binVal p.2 + 1)) • Pi.single i₀ (1 : ℤ) := by
    simp [ψ, evenF, oddF, add_smul]
  have hψ_inj : Function.Injective ψ := fun p₁ p₂ hp ↦ by
    have hval := congrFun hp i₀
    simp only [hψ_eq, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at hval
    obtain ⟨hj, hk⟩ := pow5_even_odd_inj hval
    exact Prod.ext (binVal_injective hj) (binVal_injective hk)
  let Fm : Finset (d → ℤ) := Finset.univ.image ψ
  have hFm_sub : (Fm : Set (d → ℤ)) ⊆ evenOddPowFiveSumSet i₀ := by
    intro ξ hξ
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.1 hξ
    exact (mem_evenOddPowFiveSumSet_iff_piSingle).2 ⟨binVal p.1, binVal p.2, hψ_eq p⟩
  let c : (d → ℤ) → ℂ := fun ξ ↦
    if h : ∃ p : B × B, ψ p = ξ then (walshReal h.choose.1 h.choose.2 : ℂ) else 0
  have hc_apply (p : B × B) : c (ψ p) = (walshReal p.1 p.2 : ℂ) := by
    have hex : ∃ q : B × B, ψ q = ψ p := ⟨p, rfl⟩
    simp only [c, hex, ↓reduceDIte]
    rw [hψ_inj hex.choose_spec]
  have hsum_c : ∑ ξ ∈ Fm, ‖c ξ‖ = (4 : ℝ) ^ m := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ hψ_inj h)]
    have h1 : ∀ p : B × B, ‖c (ψ p)‖ = 1 := fun p ↦ by
      rw [hc_apply, Complex.norm_real, Real.norm_eq_abs, abs_walshReal]
    simp_rw [h1]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, hcardB, nsmul_eq_mul, mul_one]
    push_cast; rw [← pow_add, show m + m = 2 * m by omega, pow_mul]; norm_num
  have hnorm_P_le : ‖trigPolyMap Fm c‖ ≤ Real.sqrt ((8 : ℝ) ^ m) := by
    refine ContinuousMap.norm_le _ (Real.sqrt_nonneg _) |>.2 fun x ↦ ?_
    let y : B → ℂ := fun v ↦ mFourier (oddF v) x
    let S : B → ℂ := fun u ↦ ∑ v : B, (walshReal u v : ℂ) * y v
    have hP_eval : trigPolyMap Fm c x = ∑ u : B, mFourier (evenF u) x * S u := by
      rw [trigPolyMap_apply, Finset.sum_image (fun _ _ _ _ h ↦ hψ_inj h), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      dsimp only [S]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [hc_apply (u, v)]
      dsimp only [ψ, y]
      rw [mFourier_add]; ring
    have hS_orth : ∑ u : B, ‖S u‖ ^ 2 = (4 : ℝ) ^ m := by
      apply Complex.ofReal_injective
      have hlhs : ((∑ u : B, ‖S u‖ ^ 2 : ℝ) : ℂ) = ∑ u : B, starRingEnd ℂ (S u) * S u := by
        rw [Complex.ofReal_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hlhs]
      have hexp : (∑ u : B, starRingEnd ℂ (S u) * S u) =
          ∑ v₁ : B, ∑ v₂ : B, (starRingEnd ℂ (y v₁) * y v₂) *
            ((∑ u : B, walshReal u v₁ * walshReal u v₂ : ℝ) : ℂ) := calc
        ∑ u : B, starRingEnd ℂ (S u) * S u
            = ∑ u : B, ∑ v₁ : B, ∑ v₂ : B,
                ((walshReal u v₁ : ℂ) * starRingEnd ℂ (y v₁)) *
                  ((walshReal u v₂ : ℂ) * y v₂) := by
              refine Finset.sum_congr rfl fun u _ ↦ ?_
              simp only [S, map_sum, map_mul, Complex.conj_ofReal, Finset.sum_mul]
              exact Finset.sum_congr rfl fun v₁ _ ↦ by rw [Finset.mul_sum]
          _ = ∑ v₁ : B, ∑ u : B, ∑ v₂ : B,
                ((walshReal u v₁ : ℂ) * starRingEnd ℂ (y v₁)) *
                  ((walshReal u v₂ : ℂ) * y v₂) := Finset.sum_comm
          _ = ∑ v₁ : B, ∑ v₂ : B, ∑ u : B,
                ((walshReal u v₁ : ℂ) * starRingEnd ℂ (y v₁)) *
                  ((walshReal u v₂ : ℂ) * y v₂) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ v₁ : B, ∑ v₂ : B, (starRingEnd ℂ (y v₁) * y v₂) *
                ((∑ u : B, walshReal u v₁ * walshReal u v₂ : ℝ) : ℂ) := by
              refine Finset.sum_congr rfl fun v₁ _ ↦ Finset.sum_congr rfl fun v₂ _ ↦ ?_
              rw [Complex.ofReal_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun u _ ↦ by rw [Complex.ofReal_mul]; ring
      rw [hexp]
      have hdiag (v₁ : B) : (∑ v₂ : B, (starRingEnd ℂ (y v₁) * y v₂) *
          ((∑ u : B, walshReal u v₁ * walshReal u v₂ : ℝ) : ℂ)) = ((2 : ℝ) ^ m : ℂ) := by
        have horth (v₂ : B) : (∑ u : B, walshReal u v₁ * walshReal u v₂) =
            if v₁ = v₂ then (2 : ℝ) ^ m else 0 := sum_walshReal_mul v₁ v₂
        simp_rw [horth]
        rw [Finset.sum_eq_single v₁]
        · simp only [↓reduceIte, mul_comm (starRingEnd ℂ (y v₁)), Complex.mul_conj,
            Complex.normSq_eq_norm_sq, y, norm_mFourier_apply, one_pow, Complex.ofReal_one,
            one_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
        · intro v₂ _ hne; simp [hne.symm]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      simp_rw [hdiag]
      rw [Finset.sum_const, Finset.card_univ, hcardB, nsmul_eq_mul]
      push_cast; rw [← pow_add, show m + m = 2 * m by omega, pow_mul]; norm_num
    have hsq_le : ‖trigPolyMap Fm c x‖ ^ 2 ≤ (8 : ℝ) ^ m := by
      calc ‖trigPolyMap Fm c x‖ ^ 2
          ≤ (∑ u : B, ‖mFourier (evenF u) x * S u‖) ^ 2 := by
            rw [hP_eval]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
        _ = (∑ u : B, ‖S u‖) ^ 2 := by simp_rw [norm_mul, norm_mFourier_apply, one_mul]
        _ ≤ (Finset.univ : Finset B).card * ∑ u : B, ‖S u‖ ^ 2 := sq_sum_le_card_mul_sum_sq
        _ = (2 : ℝ) ^ m * (4 : ℝ) ^ m := by rw [Finset.card_univ, hcardB, hS_orth]; push_cast; rfl
        _ = (8 : ℝ) ^ m := by rw [← mul_pow]; norm_num
    exact Real.le_sqrt_of_sq_le hsq_le
  have hsidon := hS Fm hFm_sub c
  rw [hsum_c] at hsidon
  have hbound : (4 : ℝ) ^ m ≤ C * Real.sqrt ((8 : ℝ) ^ m) :=
    hsidon.trans (mul_le_mul_of_nonneg_left hnorm_P_le hC0)
  have hsq_bound : (2 : ℝ) ^ m * (8 : ℝ) ^ m ≤ C ^ 2 * (8 : ℝ) ^ m := calc
    (2 : ℝ) ^ m * (8 : ℝ) ^ m = ((4 : ℝ) ^ m) ^ 2 := by
      rw [← mul_pow, ← pow_mul, mul_comm m 2, pow_mul]; norm_num
    _ ≤ (C * Real.sqrt ((8 : ℝ) ^ m)) ^ 2 := pow_le_pow_left₀ (by positivity) hbound 2
    _ = C ^ 2 * (8 : ℝ) ^ m := by rw [mul_pow, Real.sq_sqrt (by positivity)]
  have h2m_le : (2 : ℝ) ^ m ≤ C ^ 2 :=
    le_of_mul_le_mul_right hsq_bound (by positivity : (0 : ℝ) < (8 : ℝ) ^ m)
  linarith

end PowFiveSumSet

end UnitAddTorus
