module

public import PaperLib.Probability.Combinatorics.Permuton.LawDeterminacy
public import TauCeti.Probability.Distributions.Dirichlet.MixedMoments
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Data.Nat.Choose.Central

/-!
# Catalan Tree Grafting and Dirichlet `(1/2, 1/2, 1/2)` Weights

This module develops the combinatorial and probabilistic grafting machinery underlying the Maazoun
self-similarity of the Catalan signed-tree permutation laws
`ProbabilityTheory.catalanSignedTreePermLaw`, proved under standard Lean axioms:

1. **Dirichlet `(1/2, 1/2, 1/2)` multinomial weights**:
   `ProbabilityTheory.dirichlet_half_multinomial_prob` and
   `ProbabilityTheory.dirichlet_half_multinomial_lintegral` evaluate the multinomial-Dirichlet
   weights in terms of Catalan numbers.
2. **Leaf substitution on permutations and binary trees**:
   `PatternPerm.substAt` inflates a single point of a permutation into a rescaled copy of another
   permutation, `BinaryTree.substLeaf` grafts a binary tree into an indexed leaf, and
   `ProbabilityTheory.signedCatalanPermLaw_substLeaf` establishes their exact law compatibility.
3. **Tree grafting weights and subtree bijection**:
   `ProbabilityTheory.nonRootSubtreeWeight`, `ProbabilityTheory.internalJoinWeight`, and
   `ProbabilityTheory.sumSubtrees` satisfy the exact algebraic identity
   `ProbabilityTheory.tree_grafting_weight_identity` and the fiber summation identity
   `ProbabilityTheory.sum_graft_eq_sumSubtrees`.
-/

public section

noncomputable section

open Filter Function MeasureTheory PaperLib ProbabilityTheory Set TauCeti.Probability Topology
open scoped ENNReal NNReal ProbabilityTheory

/-! ### 1. Dirichlet `(1/2, 1/2, 1/2)` Multinomial Probabilities -/

namespace PaperLib.ProbabilityTheory

private lemma gamma_half_add_nat (n : ℕ) :
    Real.Gamma ((1 / 2 : ℝ) + (n : ℝ)) / Real.Gamma (1 / 2 : ℝ) =
      ((2 * n).factorial : ℝ) / ((4 : ℝ) ^ n * (n.factorial : ℝ)) := by
  have hG : Real.Gamma (1 / 2 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  induction n with
  | zero =>
    simp only [Nat.cast_zero, add_zero, mul_zero, Nat.factorial_zero, Nat.cast_one, pow_zero,
      mul_one, div_one]
    exact div_self hG
  | succ n ih =>
    rw [show (1 / 2 : ℝ) + ((n + 1 : ℕ) : ℝ) = ((1 / 2 : ℝ) + (n : ℝ)) + 1 by push_cast; ring,
      Real.Gamma_add_one (by positivity), mul_div_assoc, ih,
      show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ,
      Nat.factorial_succ n, pow_succ]
    have : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have : (4 : ℝ) ^ n ≠ 0 := by positivity
    have : (n : ℝ) + 1 ≠ 0 := by positivity
    push_cast; field_simp; ring

private lemma gamma_three_halves_add_nat (k : ℕ) :
    Real.Gamma ((3 / 2 : ℝ) + (k : ℝ)) / Real.Gamma (3 / 2 : ℝ) =
      ((2 * k + 1).factorial : ℝ) / ((4 : ℝ) ^ k * (k.factorial : ℝ)) := by
  rw [show (3 / 2 : ℝ) + (k : ℝ) = ((1 / 2 : ℝ) + (k : ℝ)) + 1 by ring,
    Real.Gamma_add_one (by positivity), show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num,
    Real.Gamma_add_one (by norm_num)]
  have hG : Real.Gamma (1 / 2 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  rw [show ((1 / 2 : ℝ) + (k : ℝ)) * Real.Gamma ((1 / 2 : ℝ) + (k : ℝ)) /
      ((1 / 2 : ℝ) * Real.Gamma (1 / 2 : ℝ)) =
      (2 * (k : ℝ) + 1) * (Real.Gamma ((1 / 2 : ℝ) + (k : ℝ)) / Real.Gamma (1 / 2 : ℝ)) by
    field_simp; ring, gamma_half_add_nat k, Nat.factorial_succ]; push_cast; ring

private lemma two_mul_factorial_eq_catalan (n : ℕ) :
    (2 * n).factorial = (n + 1) * catalan n * (n.factorial * n.factorial) := by
  have h1 : (2 * n).choose n * n.factorial * n.factorial = (2 * n).factorial := by
    simpa [show 2 * n - n = n by omega] using
      Nat.choose_mul_factorial_mul_factorial (Nat.le_mul_of_pos_left n Nat.two_pos)
  rw [← h1, ← Nat.centralBinom_eq_two_mul_choose, ← succ_mul_catalan_eq_centralBinom]; ring

private lemma succ_mul_catalan_eq_two_mul (k : ℕ) (hk : 0 < k) :
    (k + 1) * catalan k = 2 * (2 * k - 1) * catalan (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  refine Nat.eq_of_mul_eq_mul_right
    (Nat.mul_pos (Nat.factorial_pos (m + 1)) (Nat.factorial_pos (m + 1))) ?_
  calc (m + 1 + 1) * catalan (m + 1) * ((m + 1).factorial * (m + 1).factorial)
      = (2 * (m + 1)).factorial := (two_mul_factorial_eq_catalan (m + 1)).symm
    _ = (2 * m + 2) * ((2 * m + 1) * ((m + 1) * catalan m * (m.factorial * m.factorial))) := by
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ,
          two_mul_factorial_eq_catalan m]
    _ = 2 * (2 * (m + 1) - 1) * catalan (m + 1 - 1) * ((m + 1).factorial * (m + 1).factorial) := by
        rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, show m + 1 - 1 = m by omega,
          Nat.factorial_succ]; ring

private lemma catalan_pos (n : ℕ) : 0 < catalan n := by
  rw [← BinaryTree.treesOfNumNodesEq_card_eq_catalan]
  refine Finset.card_pos.mpr ?_
  induction n with
  | zero => exact ⟨.nil, by simp⟩
  | succ _ ih =>
    obtain ⟨t, ht⟩ := ih
    exact ⟨.node () t .nil, BinaryTree.mem_treesOfNumNodesEq.mpr
      (by simp [BinaryTree.numNodes, BinaryTree.mem_treesOfNumNodesEq.mp ht])⟩

/-- Exact evaluation of the `Dirichlet(1/2, 1/2, 1/2)` multinomial probability weights in terms
of Catalan numbers. -/
theorem dirichlet_half_multinomial_prob {k : ℕ} (hk : 0 < k) (n₀ n₁ n₂ : ℕ)
    (hsum : n₀ + n₁ + n₂ = k) :
    ((k.factorial : ℝ) / ((n₀.factorial : ℝ) * (n₁.factorial : ℝ) * (n₂.factorial : ℝ))) *
      (∫ Δ, (Δ 0) ^ n₀ * (Δ 1) ^ n₁ * (Δ 2) ^ n₂
        ∂TauCeti.Probability.dirichletMeasure (fun _ : Fin 3 ↦ (1 / 2 : ℝ))) =
      (((n₀ + 1) * catalan n₀ * ((n₁ + 1) * catalan n₁) * ((n₂ + 1) * catalan n₂) : ℕ) : ℝ) /
        ((2 * (2 * k + 1) * (2 * k - 1) * catalan (k - 1) : ℕ) : ℝ) := by
  let m : Fin 3 → ℕ := ![n₀, n₁, n₂]
  rw [show (fun Δ : EuclideanSpace ℝ (Fin 3) ↦ (Δ 0) ^ n₀ * (Δ 1) ^ n₁ * (Δ 2) ^ n₂) =
      fun Δ ↦ ∏ i : Fin 3, (Δ i) ^ (m i) from funext fun Δ ↦ by rw [Fin.prod_univ_three]; rfl,
    TauCeti.Probability.integral_prod_pow_dirichletMeasure (fun _ ↦ by norm_num),
    show (∑ _ : Fin 3, (1 / 2 : ℝ)) = 3 / 2 by simp; norm_num,
    show (∑ i : Fin 3, (m i : ℝ)) = (k : ℝ) by rw [Fin.sum_univ_three]; exact_mod_cast hsum,
    Fin.prod_univ_three, show m 0 = n₀ from rfl, show m 1 = n₁ from rfl, show m 2 = n₂ from rfl,
    gamma_half_add_nat n₀, gamma_half_add_nat n₁, gamma_half_add_nat n₂,
    show Real.Gamma (3 / 2 : ℝ) / Real.Gamma ((3 / 2 : ℝ) + (k : ℝ)) =
      ((4 : ℝ) ^ k * (k.factorial : ℝ)) / ((2 * k + 1).factorial : ℝ) by
        rw [← inv_div, gamma_three_halves_add_nat k, inv_div],
    show (4 : ℝ) ^ k = (4 : ℝ) ^ n₀ * (4 : ℝ) ^ n₁ * (4 : ℝ) ^ n₂ by rw [← hsum, pow_add, pow_add]]
  have h2k1 : ((2 * k + 1).factorial : ℝ) =
      ((2 * (2 * k + 1) * (2 * k - 1) * catalan (k - 1) : ℕ) : ℝ) *
        ((k.factorial : ℝ) * (k.factorial : ℝ)) := by
    exact_mod_cast (by
      rw [Nat.factorial_succ, two_mul_factorial_eq_catalan k, succ_mul_catalan_eq_two_mul k hk]
      ring : (2 * k + 1).factorial =
        (2 * (2 * k + 1) * (2 * k - 1) * catalan (k - 1)) * (k.factorial * k.factorial))
  have h2n : ∀ n : ℕ, ((2 * n).factorial : ℝ) =
      (((n + 1) * catalan n : ℕ) : ℝ) * ((n.factorial : ℝ) * (n.factorial : ℝ)) :=
    fun n ↦ by exact_mod_cast two_mul_factorial_eq_catalan n
  rw [h2k1, h2n n₀, h2n n₁, h2n n₂]
  have h2k : 0 < 2 * k - 1 := by omega
  have hcp := catalan_pos (k - 1)
  have : ((2 * (2 * k + 1) * (2 * k - 1) * catalan (k - 1) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by positivity)
  have : (n₀.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n₀)
  have : (n₁.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n₁)
  have : (n₂.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n₂)
  have : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have : (4 : ℝ) ^ n₀ ≠ 0 := by positivity
  have : (4 : ℝ) ^ n₁ ≠ 0 := by positivity
  have : (4 : ℝ) ^ n₂ ≠ 0 := by positivity
  push_cast; field_simp

/-- Extended-nonnegative-real version of `dirichlet_half_multinomial_prob` for `lintegral`. -/
theorem dirichlet_half_multinomial_lintegral {k : ℕ} (hk : 0 < k) (n₀ n₁ n₂ : ℕ)
    (hsum : n₀ + n₁ + n₂ = k) :
    ((k.choose n₀ * (k - n₀).choose n₁ : ℕ) : ℝ≥0∞) *
      (∫⁻ Δ, ENNReal.ofReal ((Δ.ofLp 0) ^ n₀ * (Δ.ofLp 1) ^ n₁ * (Δ.ofLp 2) ^ n₂)
        ∂TauCeti.Probability.dirichletMeasure (fun _ : Fin 3 ↦ (1 / 2 : ℝ))) =
      (((n₀ + 1) * catalan n₀ * ((n₁ + 1) * catalan n₁) * ((n₂ + 1) * catalan n₂) : ℕ) : ℝ≥0∞) /
        ((2 * (2 * k + 1) * (2 * k - 1) * catalan (k - 1) : ℕ) : ℝ≥0∞) := by
  let D := TauCeti.Probability.dirichletMeasure (fun _ : Fin 3 ↦ (1 / 2 : ℝ))
  let m : Fin 3 → ℕ := ![n₀, n₁, n₂]
  have hint : Integrable (fun Δ : EuclideanSpace ℝ (Fin 3) ↦
      (Δ.ofLp 0) ^ n₀ * (Δ.ofLp 1) ^ n₁ * (Δ.ofLp 2) ^ n₂) D :=
    (show (fun Δ : EuclideanSpace ℝ (Fin 3) ↦ (Δ.ofLp 0) ^ n₀ * (Δ.ofLp 1) ^ n₁ * (Δ.ofLp 2) ^ n₂) =
      fun Δ ↦ ∏ i : Fin 3,
        (Δ.ofLp i) ^ (m i) from funext fun Δ ↦ by rw [Fin.prod_univ_three]; rfl) ▸
      TauCeti.Probability.integrable_prod_pow_dirichletMeasure _ m
  have hnn : 0 ≤ᵐ[D] fun Δ : EuclideanSpace ℝ (Fin 3) ↦
      (Δ.ofLp 0) ^ n₀ * (Δ.ofLp 1) ^ n₁ * (Δ.ofLp 2) ^ n₂ :=
    (TauCeti.Probability.ae_pos_dirichletMeasure (a := fun _ : Fin 3 ↦ (1 / 2 : ℝ))).mono
      fun Δ hΔ ↦ by positivity [hΔ 0, hΔ 1, hΔ 2]
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hchoose : ((k.choose n₀ * (k - n₀).choose n₁ : ℕ) : ℝ) =
      (k.factorial : ℝ) / ((n₀.factorial : ℝ) * (n₁.factorial : ℝ) * (n₂.factorial : ℝ)) := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (show n₀ ≤ k by omega)
    have h2 : (k - n₀).choose n₁ * n₁.factorial * n₂.factorial = (k - n₀).factorial := by
      simpa [show k - n₀ - n₁ = n₂ by omega] using
        Nat.choose_mul_factorial_mul_factorial (show n₁ ≤ k - n₀ by omega)
    rw [eq_div_iff (by positivity [Nat.factorial_pos n₀, Nat.factorial_pos n₁,
      Nat.factorial_pos n₂])]
    exact_mod_cast (by
      calc (k.choose n₀ * (k - n₀).choose n₁) * (n₀.factorial * n₁.factorial * n₂.factorial)
          = k.choose n₀ * n₀.factorial * ((k - n₀).choose n₁ * n₁.factorial * n₂.factorial) := by
            ring
        _ = k.factorial := by rw [h2, h1])
  have h2k : 0 < 2 * k - 1 := by omega
  have hcp := catalan_pos (k - 1)
  rw [hchoose, dirichlet_half_multinomial_prob hk n₀ n₁ n₂ hsum,
    ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

end PaperLib.ProbabilityTheory

/-! ### 2. Leaf Substitution on `PatternPerm` and `BinaryTree Unit` -/

namespace PaperLib.PatternPerm

open _root_.PatternPerm

/-- Projection mapping each index of `σ.substAt j τ` back to its parent index in `σ`. -/
def substIdx (σ : PatternPerm) (j : Fin σ.size) (τ : PatternPerm)
    (i : Fin (σ.size - 1 + τ.size)) : Fin σ.size :=
  if h1 : i.val < j.val then ⟨i.val, by have := j.isLt; omega⟩
  else if h2 : i.val < j.val + τ.size then j
  else ⟨i.val + 1 - τ.size, by have := i.isLt; have := τ.size_pos; omega⟩

/-- Definitional unfolding of `substIdx`. -/
@[simp, grind =]
theorem substIdx_apply (σ : PatternPerm) (j : Fin σ.size) (τ : PatternPerm)
    (i : Fin (σ.size - 1 + τ.size)) :
    substIdx σ j τ i =
      if h1 : i.val < j.val then ⟨i.val, by have := j.isLt; omega⟩
      else if h2 : i.val < j.val + τ.size then j
      else ⟨i.val + 1 - τ.size, by have := i.isLt; have := τ.size_pos; omega⟩ := by rfl

private def substKey (σ : PatternPerm) (j : Fin σ.size) (τ : PatternPerm)
    (i : Fin (σ.size - 1 + τ.size)) : ℕ ×ₗ ℕ :=
  toLex ((σ.perm (substIdx σ j τ i)).val,
    if h : j.val ≤ i.val ∧ i.val < j.val + τ.size then (τ.perm ⟨i.val - j.val, by omega⟩).val
    else 0)

private lemma substKey_injective (σ : PatternPerm) (j : Fin σ.size) (τ : PatternPerm) :
    Function.Injective (substKey σ j τ) := by
  intro a b hab
  have h1 : (σ.perm (substIdx σ j τ a)).val = (σ.perm (substIdx σ j τ b)).val :=
    congrArg (fun x ↦ (ofLex x).1) hab
  have h2 : (if h : j.val ≤ a.val ∧ a.val < j.val + τ.size then
      (τ.perm ⟨a.val - j.val, by omega⟩).val else 0) =
    (if h : j.val ≤ b.val ∧ b.val < j.val + τ.size then
      (τ.perm ⟨b.val - j.val, by omega⟩).val else 0) :=
    congrArg (fun x ↦ (ofLex x).2) hab
  have hidx : (substIdx σ j τ a).val = (substIdx σ j τ b).val :=
    congrArg Fin.val (σ.perm.injective (Fin.ext h1))
  dsimp only [substIdx] at hidx
  have hτ := τ.size_pos
  ext
  by_cases ha1 : a.val < j.val <;> by_cases hb1 : b.val < j.val
  · simp only [ha1, hb1, ↓reduceDIte] at hidx; exact hidx
  · by_cases hb2 : b.val < j.val + τ.size <;>
      simp only [ha1, hb1, hb2, ↓reduceDIte] at hidx <;> omega
  · by_cases ha2 : a.val < j.val + τ.size <;>
      simp only [ha1, ha2, hb1, ↓reduceDIte] at hidx <;> omega
  · by_cases ha2 : a.val < j.val + τ.size <;> by_cases hb2 : b.val < j.val + τ.size
    · rw [dite_eq_left ⟨by omega, ha2⟩, dite_eq_left ⟨by omega, hb2⟩] at h2
      have := congrArg Fin.val (τ.perm.injective (Fin.ext h2)); dsimp at this; omega
    · simp only [ha1, ha2, hb1, hb2, ↓reduceDIte] at hidx; omega
    · simp only [ha1, ha2, hb1, hb2, ↓reduceDIte] at hidx; omega
    · simp only [ha1, ha2, hb1, hb2, ↓reduceDIte] at hidx; omega

/-- Single-point substitution `σ.substAt j τ`: the permutation of size `σ.size - 1 + τ.size`
obtained by inflating the `j`-th point `(j, σ.perm j)` of `σ` into a rescaled copy of `τ`. -/
def substAt (σ : PatternPerm) (j : Fin σ.size) (τ : PatternPerm) : PatternPerm :=
  ofTuple (by have := τ.size_pos; omega) (substKey σ j τ) (substKey_injective σ j τ)

/-- The size of `σ.substAt j τ` is `σ.size - 1 + τ.size`. -/
@[simp, grind =]
theorem size_substAt (σ : PatternPerm) (j : Fin σ.size) (τ : PatternPerm) :
    (σ.substAt j τ).size = σ.size - 1 + τ.size := by rfl

private lemma isOrderIsomorphic_substAt (σ : PatternPerm) (j : Fin σ.size) (τ : PatternPerm) :
    IsOrderIsomorphic (σ.substAt j τ).perm (substKey σ j τ) :=
  isOrderIsomorphic_ofTuple _ _ _

private lemma substKey_lt_iff (σ : PatternPerm) (j : Fin σ.size) (τ : PatternPerm)
    (a b : Fin (σ.size - 1 + τ.size)) :
    substKey σ j τ a < substKey σ j τ b ↔
      σ.perm (substIdx σ j τ a) < σ.perm (substIdx σ j τ b) ∨
        (∃ (ha : j.val ≤ a.val ∧ a.val < j.val + τ.size)
          (hb : j.val ≤ b.val ∧ b.val < j.val + τ.size),
          τ.perm ⟨a.val - j.val, by omega⟩ < τ.perm ⟨b.val - j.val, by omega⟩) := by
  simp only [substKey, Prod.Lex.toLex_lt_toLex, Fin.lt_def]
  have hτ := τ.size_pos
  constructor
  · rintro (h | ⟨heq, hlt⟩)
    · exact Or.inl h
    · have hidx : (substIdx σ j τ a).val = (substIdx σ j τ b).val :=
        congrArg Fin.val (σ.perm.injective (Fin.ext heq))
      dsimp only [substIdx] at hidx
      by_cases ha : j.val ≤ a.val ∧ a.val < j.val + τ.size
      · by_cases hb : j.val ≤ b.val ∧ b.val < j.val + τ.size
        · rw [dite_eq_left ha, dite_eq_left hb] at hlt
          exact Or.inr ⟨ha, hb, hlt⟩
        · rw [dite_eq_left ha, dite_eq_right hb] at hlt; omega
      · by_cases hb : j.val ≤ b.val ∧ b.val < j.val + τ.size
        · exfalso
          by_cases ha1 : a.val < j.val
          · rw [dite_eq_left ha1, dite_eq_right (by omega), dite_eq_left hb.2] at hidx
            dsimp at hidx; omega
          · rw [dite_eq_right ha1, dite_eq_right (by omega), dite_eq_right (by omega),
              dite_eq_left hb.2] at hidx
            dsimp at hidx; omega
        · rw [dite_eq_right ha, dite_eq_right hb] at hlt; omega
  · rintro (h | ⟨ha, hb, hlt⟩)
    · exact Or.inl h
    · refine Or.inr ⟨?_, ?_⟩
      · have hna : ¬ a.val < j.val := by omega
        have hnb : ¬ b.val < j.val := by omega
        dsimp only [substIdx]
        rw [dite_eq_right hna, dite_eq_left ha.2, dite_eq_right hnb, dite_eq_left hb.2]
      · rw [dite_eq_left ha, dite_eq_left hb]; exact hlt

/-- Order characterization of the permutation `(σ.substAt j τ).perm`. -/
theorem perm_substAt_lt_iff (σ : PatternPerm) (j : Fin σ.size) (τ : PatternPerm)
    (a b : Fin (σ.substAt j τ).size) :
    (σ.substAt j τ).perm a < (σ.substAt j τ).perm b ↔
      σ.perm (substIdx σ j τ (a.cast (size_substAt σ j τ))) <
        σ.perm (substIdx σ j τ (b.cast (size_substAt σ j τ))) ∨
        (∃ (ha : j.val ≤ a.val ∧ a.val < j.val + τ.size)
          (hb : j.val ≤ b.val ∧ b.val < j.val + τ.size),
          τ.perm ⟨a.val - j.val, by omega⟩ < τ.perm ⟨b.val - j.val, by omega⟩) :=
  (isOrderIsomorphic_substAt σ j τ a b).trans (substKey_lt_iff σ j τ _ _)

/-- Congruence lemma for `substAt` with equal index values. -/
theorem substAt_congr {σ₁ σ₂ τ₁ τ₂ : PatternPerm} (hσ : σ₁ = σ₂) (hτ : τ₁ = τ₂)
    {j₁ : Fin σ₁.size} {j₂ : Fin σ₂.size} (hj : j₁.val = j₂.val) :
    σ₁.substAt j₁ τ₁ = σ₂.substAt j₂ τ₂ := by
  subst hσ; subst hτ; congr 1; exact Fin.ext hj

/-- Substituting `perm1` at any position leaves `σ` unchanged. -/
@[simp]
theorem substAt_perm1 (σ : PatternPerm) (j : Fin σ.size) :
    σ.substAt j perm1 = σ := by
  symm
  have hsz : σ.size = σ.size - 1 + perm1.size := by rw [size_perm1]; have := σ.size_pos; omega
  refine ofTuple_eq_of_isOrderIsomorphic _ (substKey_injective σ j perm1) hsz fun a b ↦ ?_
  have hp1 : perm1.size = 1 := size_perm1
  have hidx : ∀ x : Fin (σ.size - 1 + perm1.size), (substIdx σ j perm1 x).val = x.val := fun x ↦ by
    dsimp only [substIdx]; split_ifs <;> first | rfl | omega
  have h2 : ∀ x : Fin (σ.size - 1 + perm1.size),
      (if h : j.val ≤ x.val ∧ x.val < j.val + perm1.size then
        (perm1.perm ⟨x.val - j.val, by omega⟩).val else 0) = 0 := fun x ↦ by
    split_ifs with h
    · have := (perm1.perm ⟨x.val - j.val, by omega⟩).isLt; omega
    · rfl
  simp only [substKey, h2, Prod.Lex.toLex_lt_toLex, lt_self_iff_false, and_false, or_false]
  have hfa : substIdx σ j perm1 a = a.cast hsz.symm := Fin.ext (hidx a)
  have hfb : substIdx σ j perm1 b = b.cast hsz.symm := Fin.ext (hidx b)
  rw [hfa, hfb, Fin.lt_def]

/-- Substituting `τ` into `perm1` yields `τ`. -/
@[simp]
theorem perm1_substAt (j : Fin perm1.size) (τ : PatternPerm) :
    substAt perm1 j τ = τ := by
  symm
  have hp1 : perm1.size = 1 := size_perm1
  have hj0 : j.val = 0 := by have := j.isLt; omega
  have hsz : τ.size = perm1.size - 1 + τ.size := by omega
  refine ofTuple_eq_of_isOrderIsomorphic _ (substKey_injective perm1 j τ) hsz fun a b ↦ ?_
  have ha : j.val ≤ a.val ∧ a.val < j.val + τ.size := by have := a.isLt; omega
  have hb : j.val ≤ b.val ∧ b.val < j.val + τ.size := by have := b.isLt; omega
  have h1 : ∀ x : Fin (perm1.size - 1 + τ.size), (perm1.perm (substIdx perm1 j τ x)).val = 0 :=
    fun x ↦ by have := (perm1.perm (substIdx perm1 j τ x)).isLt; omega
  simp only [substKey, h1, dite_eq_left ha, dite_eq_left hb, Prod.Lex.toLex_lt_toLex,
    lt_self_iff_false, true_and, false_or, Fin.lt_def]
  have hfa : (⟨a.val - j.val, by omega⟩ : Fin τ.size) = a.cast hsz.symm :=
    Fin.ext (by change a.val - j.val = a.val; omega)
  have hfb : (⟨b.val - j.val, by omega⟩ : Fin τ.size) = b.cast hsz.symm :=
    Fin.ext (by change b.val - j.val = b.val; omega)
  rw [hfa, hfb]

/-- Signed block sum of two permutations: `directSum` for `false` and `skewSum` for `true`. -/
def signedSum (skew : Bool) (σ₁ σ₂ : PatternPerm) : PatternPerm :=
  if skew then σ₁.skewSum σ₂ else σ₁.directSum σ₂

/-- `signedSum false` is `directSum`. -/
@[simp, grind =]
theorem signedSum_false (σ₁ σ₂ : PatternPerm) :
    signedSum false σ₁ σ₂ = σ₁.directSum σ₂ := by rfl

/-- `signedSum true` is `skewSum`. -/
@[simp, grind =]
theorem signedSum_true (σ₁ σ₂ : PatternPerm) :
    signedSum true σ₁ σ₂ = σ₁.skewSum σ₂ := by rfl

/-- The size of `signedSum skew σ₁ σ₂` is `σ₁.size + σ₂.size`. -/
@[simp, grind =]
theorem size_signedSum (skew : Bool) (σ₁ σ₂ : PatternPerm) :
    (signedSum skew σ₁ σ₂).size = σ₁.size + σ₂.size := by
  cases skew <;> simp [size_directSum, size_skewSum]

/-- Order characterization of `(signedSum skew σ₁ σ₂).perm`. -/
theorem signedSum_perm_lt_iff (skew : Bool) (σ₁ σ₂ : PatternPerm)
    (a b : Fin (signedSum skew σ₁ σ₂).size) :
    (signedSum skew σ₁ σ₂).perm a < (signedSum skew σ₁ σ₂).perm b ↔
      (if ha : a.val < σ₁.size then
        if hb : b.val < σ₁.size then σ₁.perm ⟨a.val, ha⟩ < σ₁.perm ⟨b.val, hb⟩ else (!skew = true)
      else if hb : b.val < σ₁.size then (skew = true)
      else σ₂.perm ⟨a.val - σ₁.size, by
          have : a.val < σ₁.size + σ₂.size := size_signedSum skew σ₁ σ₂ ▸ a.isLt; omega⟩ <
        σ₂.perm ⟨b.val - σ₁.size, by
          have : b.val < σ₁.size + σ₂.size := size_signedSum skew σ₁ σ₂ ▸ b.isLt; omega⟩) := by
  cases skew
  · let a' : Fin (σ₁.directSum σ₂).size := a
    let b' : Fin (σ₁.directSum σ₂).size := b
    change ((σ₁.directSum σ₂).perm a').val < ((σ₁.directSum σ₂).perm b').val ↔ _
    rw [val_perm_directSum, val_perm_directSum]
    split_ifs with ha hb hb
    · exact Fin.lt_def.symm
    · have := (σ₁.perm ⟨a'.val, ha⟩).isLt
      exact ⟨fun _ ↦ rfl, fun _ ↦ by omega⟩
    · have := (σ₁.perm ⟨b'.val, hb⟩).isLt
      exact ⟨fun h ↦ by omega, fun h ↦ by cases h⟩
    · rw [Nat.add_lt_add_iff_left, Fin.lt_def]
  · let a' : Fin (σ₁.skewSum σ₂).size := a
    let b' : Fin (σ₁.skewSum σ₂).size := b
    change ((σ₁.skewSum σ₂).perm a').val < ((σ₁.skewSum σ₂).perm b').val ↔ _
    rw [val_perm_skewSum, val_perm_skewSum]
    split_ifs with ha hb hb
    · rw [Nat.add_lt_add_iff_right, Fin.lt_def]
    · have := (σ₂.perm ⟨b'.val - σ₁.size,
        by have : b'.val < σ₁.size + σ₂.size := b'.isLt; omega⟩).isLt
      exact ⟨fun h ↦ by omega, fun h ↦ by cases h⟩
    · have := (σ₂.perm ⟨a'.val - σ₁.size,
        by have : a'.val < σ₁.size + σ₂.size := a'.isLt; omega⟩).isLt
      exact ⟨fun _ ↦ rfl, fun _ ↦ by omega⟩
    · exact Fin.lt_def.symm

private lemma signedSum_substAt_left (skew : Bool) (σ₁ σ₂ τ : PatternPerm) (j : Fin σ₁.size) :
    substAt (signedSum skew σ₁ σ₂) ⟨j.val, by rw [size_signedSum]; omega⟩ τ =
      signedSum skew (σ₁.substAt j τ) σ₂ := by
  symm
  have hσ₁ := σ₁.size_pos; have hτ := τ.size_pos
  have hsz : (signedSum skew (σ₁.substAt j τ) σ₂).size =
      (signedSum skew σ₁ σ₂).size - 1 + τ.size := by
    rw [size_signedSum, size_substAt, size_signedSum]; omega
  refine ofTuple_eq_of_isOrderIsomorphic _ (substKey_injective _ _ _) hsz fun a b ↦ ?_
  dsimp only
  rw [substKey_lt_iff, signedSum_perm_lt_iff]
  have ha_lt : a.val < σ₁.size + σ₂.size - 1 + τ.size := by
    have := a.isLt; have := size_signedSum skew σ₁ σ₂; omega
  have hb_lt : b.val < σ₁.size + σ₂.size - 1 + τ.size := by
    have := b.isLt; have := size_signedSum skew σ₁ σ₂; omega
  have hidx_lt : ∀ x : Fin ((signedSum skew σ₁ σ₂).size - 1 + τ.size),
      (substIdx (signedSum skew σ₁ σ₂) ⟨j.val, by rw [size_signedSum]; omega⟩ τ x).val < σ₁.size ↔
        x.val < σ₁.size - 1 + τ.size := fun x ↦ by
    dsimp only [substIdx]; split_ifs <;> (dsimp only; omega)
  have hsub_sz : (σ₁.substAt j τ).size = σ₁.size - 1 + τ.size := size_substAt σ₁ j τ
  by_cases ha : a.val < σ₁.size - 1 + τ.size <;> by_cases hb : b.val < σ₁.size - 1 + τ.size
  · rw [dite_eq_left (by simp only [Fin.val_cast, hsub_sz]; exact ha),
      dite_eq_left (by simp only [Fin.val_cast, hsub_sz]; exact hb),
      perm_substAt_lt_iff, signedSum_perm_lt_iff,
      dite_eq_left ((hidx_lt a).mpr ha), dite_eq_left ((hidx_lt b).mpr hb)]
    have hfa : (⟨(substIdx (signedSum skew σ₁ σ₂) ⟨j.val, by rw [size_signedSum]; omega⟩ τ a).val,
        (hidx_lt a).mpr ha⟩ : Fin σ₁.size) =
        substIdx σ₁ j τ (Fin.cast (size_substAt σ₁ j τ) ⟨(a.cast hsz.symm).val,
          by simp only [Fin.val_cast, hsub_sz]; exact ha⟩) := by
      ext; dsimp only [substIdx]; simp only [Fin.val_cast]; split_ifs <;> rfl
    have hfb : (⟨(substIdx (signedSum skew σ₁ σ₂) ⟨j.val, by rw [size_signedSum]; omega⟩ τ b).val,
        (hidx_lt b).mpr hb⟩ : Fin σ₁.size) =
        substIdx σ₁ j τ (Fin.cast (size_substAt σ₁ j τ) ⟨(b.cast hsz.symm).val,
          by simp only [Fin.val_cast, hsub_sz]; exact hb⟩) := by
      ext; dsimp only [substIdx]; simp only [Fin.val_cast]; split_ifs <;> rfl
    rw [hfa, hfb]; rfl
  · rw [dite_eq_left (by simp only [Fin.val_cast, hsub_sz]; exact ha),
      dite_eq_right (by simp only [Fin.val_cast, hsub_sz]; exact hb),
      signedSum_perm_lt_iff, dite_eq_left ((hidx_lt a).mpr ha),
      dite_eq_right (by rw [hidx_lt b]; exact hb)]
    exact (or_iff_left fun ⟨_, h, _⟩ ↦ by dsimp only at h; omega).symm
  · rw [dite_eq_right (by simp only [Fin.val_cast, hsub_sz]; exact ha),
      dite_eq_left (by simp only [Fin.val_cast, hsub_sz]; exact hb),
      signedSum_perm_lt_iff, dite_eq_right (by rw [hidx_lt a]; exact ha),
      dite_eq_left ((hidx_lt b).mpr hb)]
    exact (or_iff_left fun ⟨h, _, _⟩ ↦ by dsimp only at h; omega).symm
  · rw [dite_eq_right (by simp only [Fin.val_cast, hsub_sz]; exact ha),
      dite_eq_right (by simp only [Fin.val_cast, hsub_sz]; exact hb),
      signedSum_perm_lt_iff, dite_eq_right (by rw [hidx_lt a]; exact ha),
      dite_eq_right (by rw [hidx_lt b]; exact hb)]
    have hlt_a : (substIdx (signedSum skew σ₁ σ₂) ⟨j.val, by rw [size_signedSum]; omega⟩ τ a).val <
        σ₁.size + σ₂.size := by
      have := (substIdx (signedSum skew σ₁ σ₂) ⟨j.val, by rw [size_signedSum]; omega⟩ τ a).isLt
      have := size_signedSum skew σ₁ σ₂; omega
    have hlt_b : (substIdx (signedSum skew σ₁ σ₂) ⟨j.val, by rw [size_signedSum]; omega⟩ τ b).val <
        σ₁.size + σ₂.size := by
      have := (substIdx (signedSum skew σ₁ σ₂) ⟨j.val, by rw [size_signedSum]; omega⟩ τ b).isLt
      have := size_signedSum skew σ₁ σ₂; omega
    have hfa : (⟨(substIdx (signedSum skew σ₁ σ₂) ⟨j.val, by rw [size_signedSum]; omega⟩ τ a).val -
        σ₁.size, by omega⟩ : Fin σ₂.size) = ⟨(a.cast hsz.symm).val - (σ₁.substAt j τ).size,
        by simp only [Fin.val_cast, hsub_sz]; omega⟩ := by
      ext; dsimp only [substIdx]; rw [dite_eq_right (by omega), dite_eq_right (by omega)]
      simp only [Fin.val_cast, hsub_sz]; omega
    have hfb : (⟨(substIdx (signedSum skew σ₁ σ₂) ⟨j.val, by rw [size_signedSum]; omega⟩ τ b).val -
        σ₁.size, by omega⟩ : Fin σ₂.size) = ⟨(b.cast hsz.symm).val - (σ₁.substAt j τ).size,
        by simp only [Fin.val_cast, hsub_sz]; omega⟩ := by
      ext; dsimp only [substIdx]; rw [dite_eq_right (by omega), dite_eq_right (by omega)]
      simp only [Fin.val_cast, hsub_sz]; omega
    rw [hfa, hfb]
    exact (or_iff_left fun ⟨h, _, _⟩ ↦ by dsimp only at h; omega).symm

private lemma signedSum_substAt_right (skew : Bool) (σ₁ σ₂ τ : PatternPerm) (j : Fin σ₂.size) :
    substAt (signedSum skew σ₁ σ₂) ⟨σ₁.size + j.val, by rw [size_signedSum]; omega⟩ τ =
      signedSum skew σ₁ (σ₂.substAt j τ) := by
  symm
  have hσ₂ := σ₂.size_pos; have hτ := τ.size_pos
  have hsz : (signedSum skew σ₁ (σ₂.substAt j τ)).size =
      (signedSum skew σ₁ σ₂).size - 1 + τ.size := by
    rw [size_signedSum, size_substAt, size_signedSum]; omega
  refine ofTuple_eq_of_isOrderIsomorphic _ (substKey_injective _ _ _) hsz fun a b ↦ ?_
  dsimp only
  rw [substKey_lt_iff, signedSum_perm_lt_iff]
  have ha_lt : a.val < σ₁.size + σ₂.size - 1 + τ.size := by
    have := a.isLt; have := size_signedSum skew σ₁ σ₂; omega
  have hb_lt : b.val < σ₁.size + σ₂.size - 1 + τ.size := by
    have := b.isLt; have := size_signedSum skew σ₁ σ₂; omega
  have hidx_lt : ∀ x : Fin ((signedSum skew σ₁ σ₂).size - 1 + τ.size),
      (substIdx (signedSum skew σ₁ σ₂) ⟨σ₁.size + j.val, by rw [size_signedSum]; omega⟩ τ x).val <
        σ₁.size ↔ x.val < σ₁.size := fun x ↦ by
    dsimp only [substIdx]; split_ifs <;> (dsimp only; omega)
  by_cases ha : a.val < σ₁.size <;> by_cases hb : b.val < σ₁.size
  · rw [dite_eq_left (by simp only [Fin.val_cast]; exact ha),
      dite_eq_left (by simp only [Fin.val_cast]; exact hb),
      signedSum_perm_lt_iff, dite_eq_left ((hidx_lt a).mpr ha), dite_eq_left ((hidx_lt b).mpr hb)]
    have hfa : (⟨(substIdx (signedSum skew σ₁ σ₂)
          ⟨σ₁.size + j.val, by rw [size_signedSum]; omega⟩ τ a).val,
        (hidx_lt a).mpr ha⟩ : Fin σ₁.size) =
        ⟨(a.cast hsz.symm).val, by simp only [Fin.val_cast]; exact ha⟩ := by
      ext; dsimp only [substIdx]; rw [dite_eq_left (by omega)]; rfl
    have hfb : (⟨(substIdx (signedSum skew σ₁ σ₂)
          ⟨σ₁.size + j.val, by rw [size_signedSum]; omega⟩ τ b).val,
        (hidx_lt b).mpr hb⟩ : Fin σ₁.size) =
        ⟨(b.cast hsz.symm).val, by simp only [Fin.val_cast]; exact hb⟩ := by
      ext; dsimp only [substIdx]; rw [dite_eq_left (by omega)]; rfl
    rw [hfa, hfb]
    exact (or_iff_left fun ⟨h, _, _⟩ ↦ by dsimp only at h; omega).symm
  · rw [dite_eq_left (by simp only [Fin.val_cast]; exact ha),
      dite_eq_right (by simp only [Fin.val_cast]; exact hb),
      signedSum_perm_lt_iff, dite_eq_left ((hidx_lt a).mpr ha),
      dite_eq_right (by rw [hidx_lt b]; exact hb)]
    exact (or_iff_left fun ⟨h, _, _⟩ ↦ by dsimp only at h; omega).symm
  · rw [dite_eq_right (by simp only [Fin.val_cast]; exact ha),
      dite_eq_left (by simp only [Fin.val_cast]; exact hb),
      signedSum_perm_lt_iff, dite_eq_right (by rw [hidx_lt a]; exact ha),
      dite_eq_left ((hidx_lt b).mpr hb)]
    exact (or_iff_left fun ⟨_, h, _⟩ ↦ by dsimp only at h; omega).symm
  · rw [dite_eq_right (by simp only [Fin.val_cast]; exact ha),
      dite_eq_right (by simp only [Fin.val_cast]; exact hb),
      perm_substAt_lt_iff, signedSum_perm_lt_iff,
      dite_eq_right (by rw [hidx_lt a]; exact ha), dite_eq_right (by rw [hidx_lt b]; exact hb)]
    have hlt_a : (substIdx (signedSum skew σ₁ σ₂)
          ⟨σ₁.size + j.val, by rw [size_signedSum]; omega⟩ τ a).val <
        σ₁.size + σ₂.size := by
      have := (substIdx (signedSum skew σ₁ σ₂)
        ⟨σ₁.size + j.val, by rw [size_signedSum]; omega⟩ τ a).isLt
      have := size_signedSum skew σ₁ σ₂; omega
    have hlt_b : (substIdx (signedSum skew σ₁ σ₂)
          ⟨σ₁.size + j.val, by rw [size_signedSum]; omega⟩ τ b).val <
        σ₁.size + σ₂.size := by
      have := (substIdx (signedSum skew σ₁ σ₂)
        ⟨σ₁.size + j.val, by rw [size_signedSum]; omega⟩ τ b).isLt
      have := size_signedSum skew σ₁ σ₂; omega
    have hfa : (⟨(substIdx (signedSum skew σ₁ σ₂)
          ⟨σ₁.size + j.val, by rw [size_signedSum]; omega⟩ τ a).val - σ₁.size, by omega⟩ :
        Fin σ₂.size) = substIdx σ₂ j τ (Fin.cast (size_substAt σ₂ j τ)
          ⟨(a.cast hsz.symm).val - σ₁.size, by simp only [Fin.val_cast, size_substAt]; omega⟩) := by
      ext; dsimp only [substIdx]; simp only [Fin.val_cast]
      split_ifs <;> first | rfl | (dsimp only; omega)
    have hfb : (⟨(substIdx (signedSum skew σ₁ σ₂)
          ⟨σ₁.size + j.val, by rw [size_signedSum]; omega⟩ τ b).val - σ₁.size, by omega⟩ :
        Fin σ₂.size) = substIdx σ₂ j τ (Fin.cast (size_substAt σ₂ j τ)
          ⟨(b.cast hsz.symm).val - σ₁.size, by simp only [Fin.val_cast, size_substAt]; omega⟩) := by
      ext; dsimp only [substIdx]; simp only [Fin.val_cast]
      split_ifs <;> first | rfl | (dsimp only; omega)
    rw [hfa, hfb]
    refine or_congr_right ⟨?_, ?_⟩
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, hlt⟩
      simp only [Fin.val_cast] at h1 h2 h3 h4
      refine ⟨⟨by dsimp; omega, by dsimp; omega⟩, ⟨by dsimp; omega, by dsimp; omega⟩, ?_⟩
      convert hlt using 2 <;> (ext; simp only [Fin.val_cast]; omega)
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, hlt⟩
      dsimp only at h1 h2 h3 h4
      refine ⟨⟨by simp only [Fin.val_cast]; omega, by simp only [Fin.val_cast]; omega⟩,
        ⟨by simp only [Fin.val_cast]; omega, by simp only [Fin.val_cast]; omega⟩, ?_⟩
      convert hlt using 2 <;> (ext; simp only [Fin.val_cast]; omega)

/-- Substitution into the left summand of a `directSum`. -/
theorem directSum_substAt_left (σ₁ σ₂ τ : PatternPerm) (j : Fin σ₁.size) :
    substAt (σ₁.directSum σ₂) ⟨j.val, by rw [size_directSum]; omega⟩ τ =
      (σ₁.substAt j τ).directSum σ₂ :=
  signedSum_substAt_left false σ₁ σ₂ τ j

/-- Substitution into the right summand of a `directSum`. -/
theorem directSum_substAt_right (σ₁ σ₂ τ : PatternPerm) (j : Fin σ₂.size) :
    substAt (σ₁.directSum σ₂) ⟨σ₁.size + j.val, by rw [size_directSum]; omega⟩ τ =
      σ₁.directSum (σ₂.substAt j τ) :=
  signedSum_substAt_right false σ₁ σ₂ τ j

/-- Substitution into the left summand of a `skewSum`. -/
theorem skewSum_substAt_left (σ₁ σ₂ τ : PatternPerm) (j : Fin σ₁.size) :
    substAt (σ₁.skewSum σ₂) ⟨j.val, by rw [size_skewSum]; omega⟩ τ =
      (σ₁.substAt j τ).skewSum σ₂ :=
  signedSum_substAt_left true σ₁ σ₂ τ j

/-- Substitution into the right summand of a `skewSum`. -/
theorem skewSum_substAt_right (σ₁ σ₂ τ : PatternPerm) (j : Fin σ₂.size) :
    substAt (σ₁.skewSum σ₂) ⟨σ₁.size + j.val, by rw [size_skewSum]; omega⟩ τ =
      σ₁.skewSum (σ₂.substAt j τ) :=
  signedSum_substAt_right true σ₁ σ₂ τ j

end PaperLib.PatternPerm

namespace PaperLib.BinaryTree

open _root_.BinaryTree

/-- Graft `t₁` into the `j`-th leaf (in left-to-right inorder traversal) of `t₀`. -/
def substLeaf : (t₀ : BinaryTree Unit) → Fin (t₀.numNodes + 1) → BinaryTree Unit → BinaryTree Unit
  | .nil, _, t₁ => t₁
  | .node () l r, j, t₁ =>
    if h : j.val < l.numNodes + 1 then
      .node () (substLeaf l ⟨j.val, h⟩ t₁) r
    else
      .node () l (substLeaf r ⟨j.val - (l.numNodes + 1), by
        have := j.isLt; simp only [numNodes] at this; omega⟩ t₁)

/-- Base case: grafting into the unique leaf of `.nil` returns `t₁`. -/
@[simp, grind =]
theorem substLeaf_nil (j : Fin ((BinaryTree.nil : BinaryTree Unit).numNodes + 1))
    (t₁ : BinaryTree Unit) : substLeaf BinaryTree.nil j t₁ = t₁ := by rfl

/-- Recursive unfolding of `substLeaf` at an internal node. -/
theorem substLeaf_node (l r : BinaryTree Unit) (j : Fin ((BinaryTree.node () l r).numNodes + 1))
    (t₁ : BinaryTree Unit) :
    substLeaf (BinaryTree.node () l r) j t₁ =
      if h : j.val < l.numNodes + 1 then .node () (substLeaf l ⟨j.val, h⟩ t₁) r
      else .node () l (substLeaf r ⟨j.val - (l.numNodes + 1), by
        have := j.isLt; simp only [numNodes] at this; omega⟩ t₁) := by rfl

/-- Leaf grafting adds internal-node counts. -/
@[simp, grind =]
theorem numNodes_substLeaf (t₀ : BinaryTree Unit) (j : Fin (t₀.numNodes + 1))
    (t₁ : BinaryTree Unit) : (substLeaf t₀ j t₁).numNodes = t₀.numNodes + t₁.numNodes := by
  induction t₀ with
  | nil => simp [numNodes]
  | node u l r ihl ihr =>
    cases u; rw [substLeaf_node]; split_ifs with h <;> simp [numNodes, ihl, ihr] <;> omega

end PaperLib.BinaryTree

namespace PaperLib.ProbabilityTheory

private lemma bind_comm_patternPerm (μ ν : Measure PatternPerm)
    (f : PatternPerm → PatternPerm → Measure PatternPerm) :
    μ.bind (fun a ↦ ν.bind (fun b ↦ f a b)) = ν.bind (fun b ↦ μ.bind (fun a ↦ f a b)) := by
  have : DiscreteMeasurableSpace (PatternPerm × PatternPerm) :=
    ⟨fun s ↦ s.to_countable.measurableSet⟩
  ext s hs
  rw [Measure.bind_apply hs .of_discrete, Measure.bind_apply hs .of_discrete]
  simp_rw [Measure.bind_apply hs .of_discrete]
  exact lintegral_lintegral_swap (Measurable.of_discrete).aemeasurable

/-- Compatibility of `signedCatalanPermLaw` with binary-tree leaf grafting `BinaryTree.substLeaf`
and permutation substitution `PatternPerm.substAt`. -/
theorem signedCatalanPermLaw_substLeaf (p : unitInterval) (t₀ t₁ : BinaryTree Unit)
    (j : Fin (t₀.numNodes + 1)) :
    signedCatalanPermLaw p (BinaryTree.substLeaf t₀ j t₁) =
      (signedCatalanPermLaw p t₀).bind fun σ₀ ↦
        (signedCatalanPermLaw p t₁).map fun σ₁ ↦
          if h : σ₀.size = t₀.numNodes + 1 then σ₀.substAt (j.cast h.symm) σ₁ else σ₀ := by
  induction t₀ with
  | nil =>
    rw [BinaryTree.substLeaf_nil, signedCatalanPermLaw_nil, Measure.dirac_bind .of_discrete]
    have h1 : PatternPerm.perm1.size = (BinaryTree.nil : BinaryTree Unit).numNodes + 1 := rfl
    simp only [h1, ↓reduceDIte, PatternPerm.perm1_substAt, Measure.map_id']
  | node u l r ihl ihr =>
    cases u; rw [BinaryTree.substLeaf_node]
    have hae : ∀ t : BinaryTree Unit, ∀ᵐ σ ∂signedCatalanPermLaw p t, σ.size = t.numNodes + 1 :=
      fun t ↦ by
        rw [ae_iff, show {σ : PatternPerm | ¬ σ.size = t.numNodes + 1} =
          (PatternPerm.permsOfSize (t.numNodes + 1) : Set PatternPerm)ᶜ by
            ext σ; simp [PatternPerm.mem_permsOfSize]]
        exact signedCatalanPermLaw_mem_permsOfSize p t
    have hnum : (BinaryTree.node () l r).numNodes + 1 = (l.numNodes + 1) + (r.numNodes + 1) := by
      simp [BinaryTree.numNodes]; omega
    split_ifs with hj
    · rw [signedCatalanPermLaw_node, signedCatalanPermLaw_node,
        Measure.bind_bind .of_discrete .of_discrete]
      refine Measure.bind_congr_right (.of_forall fun b ↦ ?_); dsimp only
      rw [Measure.bind_bind .of_discrete .of_discrete, ihl ⟨j.val, hj⟩,
        Measure.bind_bind .of_discrete .of_discrete]
      refine Measure.bind_congr_right ?_
      filter_upwards [hae l] with σ hσ
      rw [Measure.bind_map .of_discrete .of_discrete, Measure.bind_map .of_discrete .of_discrete]
      have hrew : (signedCatalanPermLaw p t₁).bind (fun σ₁ ↦
          (signedCatalanPermLaw p r).map fun τ ↦
            if b then (if h : σ.size = l.numNodes + 1 then
              σ.substAt ((⟨j.val, hj⟩ : Fin (l.numNodes + 1)).cast h.symm) σ₁ else σ).skewSum τ
            else (if h : σ.size = l.numNodes + 1 then
              σ.substAt ((⟨j.val, hj⟩ : Fin (l.numNodes + 1)).cast h.symm) σ₁ else σ).directSum τ) =
          (signedCatalanPermLaw p t₁).bind (fun σ₁ ↦
            (signedCatalanPermLaw p r).bind fun τ ↦
              Measure.dirac (if b then (σ.substAt ⟨j.val, by omega⟩ σ₁).skewSum τ
                else (σ.substAt ⟨j.val, by omega⟩ σ₁).directSum τ)) :=
        Measure.bind_congr_right (.of_forall fun σ₁ ↦ by
          simp only [hσ, ↓reduceDIte]; rw [← Measure.bind_dirac_eq_map _ .of_discrete]; rfl)
      rw [hrew, bind_comm_patternPerm]
      refine Measure.bind_congr_right ?_
      filter_upwards [hae r] with τ hτ
      rw [Measure.bind_dirac_eq_map _ .of_discrete]; congr 1; funext σ₁
      cases b
      · have hsz : (σ.directSum τ).size = (BinaryTree.node () l r).numNodes + 1 := by
          rw [PatternPerm.size_directSum, hσ, hτ, hnum]
        simp only [Bool.false_eq_true, ↓reduceIte, hsz, ↓reduceDIte]
        rw [← PatternPerm.directSum_substAt_left]; exact PatternPerm.substAt_congr rfl rfl rfl
      · have hsz : (σ.skewSum τ).size = (BinaryTree.node () l r).numNodes + 1 := by
          rw [PatternPerm.size_skewSum, hσ, hτ, hnum]
        simp only [↓reduceIte, hsz, ↓reduceDIte]
        rw [← PatternPerm.skewSum_substAt_left]; exact PatternPerm.substAt_congr rfl rfl rfl
    · rw [signedCatalanPermLaw_node, signedCatalanPermLaw_node,
        Measure.bind_bind .of_discrete .of_discrete]
      refine Measure.bind_congr_right (.of_forall fun b ↦ ?_); dsimp only
      rw [Measure.bind_bind .of_discrete .of_discrete]
      refine Measure.bind_congr_right ?_
      filter_upwards [hae l] with σ hσ
      rw [Measure.bind_map .of_discrete .of_discrete, ihr,
        Measure.map_bind .of_discrete .of_discrete]
      refine Measure.bind_congr_right ?_
      filter_upwards [hae r] with τ hτ
      rw [Measure.map_map .of_discrete .of_discrete]; congr 1; funext σ₁
      dsimp only [Function.comp_apply]; simp only [hτ, ↓reduceDIte]
      have hjr : j.val - (l.numNodes + 1) < r.numNodes + 1 := by have := j.isLt; omega
      cases b
      · have hsz : (σ.directSum τ).size = (BinaryTree.node () l r).numNodes + 1 := by
          rw [PatternPerm.size_directSum, hσ, hτ, hnum]
        simp only [Bool.false_eq_true, ↓reduceIte, hsz, ↓reduceDIte]
        have hstep := PatternPerm.directSum_substAt_right σ τ σ₁
          ⟨j.val - (l.numNodes + 1), by omega⟩
        exact (congrArg (σ.directSum ·) (PatternPerm.substAt_congr rfl rfl rfl)).trans
          (hstep.symm.trans (PatternPerm.substAt_congr rfl rfl
            (by simp only [Fin.val_cast]; omega)))
      · have hsz : (σ.skewSum τ).size = (BinaryTree.node () l r).numNodes + 1 := by
          rw [PatternPerm.size_skewSum, hσ, hτ, hnum]
        simp only [↓reduceIte, hsz, ↓reduceDIte]
        have hstep := PatternPerm.skewSum_substAt_right σ τ σ₁
          ⟨j.val - (l.numNodes + 1), by omega⟩
        exact (congrArg (σ.skewSum ·) (PatternPerm.substAt_congr rfl rfl rfl)).trans
          (hstep.symm.trans (PatternPerm.substAt_congr rfl rfl
            (by simp only [Fin.val_cast]; omega)))

/-! ### 3. Tree Grafting Weights and Exact Bijection Identity -/

/-- Sum of `2 * leaves(t_v) - 1` over all non-root vertices `v` of a binary tree `t`. -/
def nonRootSubtreeWeight : BinaryTree Unit → ℕ
  | .nil => 0
  | .node () l r =>
    nonRootSubtreeWeight l + nonRootSubtreeWeight r +
      (2 * (l.numNodes + 1) - 1) + (2 * (r.numNodes + 1) - 1)

/-- Base case for `nonRootSubtreeWeight`. -/
@[simp, grind =]
theorem nonRootSubtreeWeight_nil : nonRootSubtreeWeight .nil = 0 := by rfl

/-- Recursive unfolding of `nonRootSubtreeWeight` at an internal node. -/
@[simp, grind =]
theorem nonRootSubtreeWeight_node (l r : BinaryTree Unit) :
    nonRootSubtreeWeight (.node () l r) =
      nonRootSubtreeWeight l + nonRootSubtreeWeight r +
        (2 * (l.numNodes + 1) - 1) + (2 * (r.numNodes + 1) - 1) := by rfl

/-- Sum of `(2 * leaves(t_{v,L}) - 1) * (2 * leaves(t_{v,R}) - 1)` over all internal nodes `v`
of a binary tree `t`. -/
def internalJoinWeight : BinaryTree Unit → ℕ
  | .nil => 0
  | .node () l r =>
    internalJoinWeight l + internalJoinWeight r +
      (2 * (l.numNodes + 1) - 1) * (2 * (r.numNodes + 1) - 1)

/-- Base case for `internalJoinWeight`. -/
@[simp, grind =]
theorem internalJoinWeight_nil : internalJoinWeight .nil = 0 := by rfl

/-- Recursive unfolding of `internalJoinWeight` at an internal node. -/
@[simp, grind =]
theorem internalJoinWeight_node (l r : BinaryTree Unit) :
    internalJoinWeight (.node () l r) =
      internalJoinWeight l + internalJoinWeight r +
        (2 * (l.numNodes + 1) - 1) * (2 * (r.numNodes + 1) - 1) := by rfl

/-- Exact grafting-weight identity for every binary tree `t`:
`3 * (2k - 1) + 2 * nonRootSubtreeWeight t + 2 * internalJoinWeight t = (2k + 1) * (2k - 1)`
where `k = t.numNodes + 1`. -/
theorem tree_grafting_weight_identity (t : BinaryTree Unit) :
    3 * (2 * (t.numNodes + 1) - 1) + 2 * nonRootSubtreeWeight t + 2 * internalJoinWeight t =
      (2 * (t.numNodes + 1) + 1) * (2 * (t.numNodes + 1) - 1) := by
  induction t with
  | nil => simp [BinaryTree.numNodes]
  | node u l r ihl ihr =>
    cases u
    simp only [nonRootSubtreeWeight_node, internalJoinWeight_node, BinaryTree.numNodes] at *
    set a := l.numNodes + 1
    set b := r.numNodes + 1
    have h2a : 1 ≤ 2 * a := by omega
    have h2b : 1 ≤ 2 * b := by omega
    have h2ab : 1 ≤ 2 * (a + b) := by omega
    rw [show l.numNodes + r.numNodes + 1 + 1 = a + b by omega]
    zify [h2a, h2b, h2ab] at ihl ihr ⊢; nlinarith

/-- Sum of a binary-tree weight function `w` over all subtrees of `t` (including `t` itself). -/
def sumSubtrees (w : BinaryTree Unit → ℕ) : BinaryTree Unit → ℕ
  | .nil => w .nil
  | .node () l r => w (.node () l r) + sumSubtrees w l + sumSubtrees w r

/-- Base case for `sumSubtrees`. -/
@[simp, grind =]
theorem sumSubtrees_nil (w : BinaryTree Unit → ℕ) : sumSubtrees w .nil = w .nil := by rfl

/-- Recursive unfolding of `sumSubtrees` at an internal node. -/
@[simp, grind =]
theorem sumSubtrees_node (w : BinaryTree Unit → ℕ) (l r : BinaryTree Unit) :
    sumSubtrees w (.node () l r) =
      w (.node () l r) + sumSubtrees w l + sumSubtrees w r := by rfl

/-- Subtree sum of `2 * leaves(u) - 1` decomposes into the root term plus `nonRootSubtreeWeight`. -/
theorem sumSubtrees_leafWeight (t : BinaryTree Unit) :
    sumSubtrees (fun u ↦ 2 * (u.numNodes + 1) - 1) t =
      (2 * (t.numNodes + 1) - 1) + nonRootSubtreeWeight t := by
  induction t with
  | nil => simp [sumSubtrees_nil, BinaryTree.numNodes]
  | node u l r ihl ihr =>
    cases u; simp only [sumSubtrees_node, nonRootSubtreeWeight_node, ihl, ihr]; ring

/-- Subtree sum of the root join weight equals `internalJoinWeight`. -/
theorem sumSubtrees_joinWeight (t : BinaryTree Unit) :
    sumSubtrees (fun u ↦ match u with
      | .nil => 0
      | .node () l r => (2 * (l.numNodes + 1) - 1) * (2 * (r.numNodes + 1) - 1)) t =
      internalJoinWeight t := by
  induction t with
  | nil => rfl
  | node u l r ihl ihr =>
    cases u; simp only [sumSubtrees_node, internalJoinWeight_node, ihl, ihr]; ring

private lemma sum_treesOfNumNodesEq_succ {M : Type*} [AddCommMonoid M] (n : ℕ)
    (f : BinaryTree Unit → M) :
    ∑ t ∈ BinaryTree.treesOfNumNodesEq (n + 1), f t =
      ∑ ij ∈ Finset.antidiagonal n,
        ∑ l ∈ BinaryTree.treesOfNumNodesEq ij.1,
          ∑ r ∈ BinaryTree.treesOfNumNodesEq ij.2, f (.node () l r) := by
  rw [BinaryTree.treesOfNumNodesEq_succ, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun ij _ ↦ ?_
    simp only [BinaryTree.pairwiseNode, Finset.sum_map, Finset.sum_product]; rfl
  · intro ij₁ _ ij₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
    intro t ht₁ ht₂
    simp only [BinaryTree.pairwiseNode, Finset.mem_map, Finset.mem_product,
      BinaryTree.mem_treesOfNumNodesEq] at ht₁ ht₂
    rcases ht₁ with ⟨⟨l₁, r₁⟩, ⟨hl₁, hr₁⟩, rfl⟩
    rcases ht₂ with ⟨⟨l₂, r₂⟩, ⟨hl₂, hr₂⟩, heq⟩
    injection heq with _ hl hr; subst hl; subst hr
    exact hne (Prod.ext (hl₁.symm.trans hl₂) (hr₁.symm.trans hr₂))

private lemma sum_range_antidiag_snd (a₀ b₀ : ℕ) (f : ℕ → ℕ → ℕ) :
    (∑ m ∈ Finset.range (a₀ + b₀ + 1),
      ∑ ij ∈ Finset.antidiagonal m, if ij.2 = b₀ then f ij.1 m else 0) =
    ∑ a ∈ Finset.range (a₀ + 1), f a (a + b₀) := by
  have h1 : ∀ m ∈ Finset.range (a₀ + b₀ + 1),
      (∑ ij ∈ Finset.antidiagonal m, if ij.2 = b₀ then f ij.1 m else 0) =
      if b₀ ≤ m then f (m - b₀) m else 0 := fun m _ ↦ by
    have h2 : ∀ ij ∈ Finset.antidiagonal m,
        (if ij.2 = b₀ then f ij.1 m else 0) = if ij = (m - b₀, b₀) then f ij.1 m else 0 := by
      intro ij hij; have := Finset.mem_antidiagonal.mp hij
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd (Prod.ext (by omega) h1) h2
      · exact absurd (congrArg Prod.snd h2) h1
      · rfl
    rw [Finset.sum_congr rfl h2, Finset.sum_ite_eq']; simp only [Finset.mem_antidiagonal]
    split_ifs <;> omega
  rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
  exact Finset.sum_bij (fun m _ ↦ m - b₀)
    (fun m hm ↦ by simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢; omega)
    (fun m₁ hm₁ m₂ hm₂ h ↦ by simp only [Finset.mem_filter, Finset.mem_range] at hm₁ hm₂; omega)
    (fun a ha ↦ ⟨a + b₀, by simp only [Finset.mem_filter, Finset.mem_range] at ha ⊢; omega,
      by omega⟩)
    (fun m hm ↦ by simp only [Finset.mem_filter] at hm; congr 1; omega)

private lemma sum_range_antidiag_fst (a₀ b₀ : ℕ) (f : ℕ → ℕ → ℕ) :
    (∑ m ∈ Finset.range (a₀ + b₀ + 1),
      ∑ ij ∈ Finset.antidiagonal m, if ij.1 = a₀ then f ij.2 m else 0) =
    ∑ b ∈ Finset.range (b₀ + 1), f b (a₀ + b) := by
  have h := sum_range_antidiag_snd b₀ a₀ f
  rw [Nat.add_comm b₀ a₀] at h
  refine (Finset.sum_congr rfl fun m _ ↦
    (Finset.Nat.sum_antidiagonal_swap (n := m)
      (f := fun ij ↦ if ij.2 = a₀ then f ij.1 m else 0))).trans
    (h.trans (Finset.sum_congr rfl fun b _ ↦ by rw [Nat.add_comm]))

private lemma graftCount_eq_sumSubtrees (w : BinaryTree Unit → ℕ) (t : BinaryTree Unit) :
    ∑ m ∈ Finset.range (t.numNodes + 1),
      ∑ t₀ ∈ BinaryTree.treesOfNumNodesEq m,
        ∑ j : Fin (t₀.numNodes + 1),
          ∑ t₁ ∈ BinaryTree.treesOfNumNodesEq (t.numNodes - m),
            (if BinaryTree.substLeaf t₀ j t₁ = t then w t₁ else 0) =
      sumSubtrees w t := by
  induction t with
  | nil =>
    rw [show (BinaryTree.nil : BinaryTree Unit).numNodes = 0 from rfl, zero_add, Finset.range_one,
      Finset.sum_singleton, BinaryTree.treesOfNumNodesEq_zero, Finset.sum_singleton,
      ← Equiv.sum_comp (finCongr
        (show (BinaryTree.nil : BinaryTree Unit).numNodes + 1 = 1 from rfl)).symm,
      Fin.sum_univ_one, Finset.sum_singleton, BinaryTree.substLeaf_nil]
    simp [sumSubtrees_nil]
  | node u l r ihl ihr =>
    cases u; set N := l.numNodes + r.numNodes + 1
    have hN : (BinaryTree.node () l r).numNodes = N := by simp [BinaryTree.numNodes, N]
    rw [hN, Finset.sum_range_succ']
    have hzero :
        (∑ t₀ ∈ BinaryTree.treesOfNumNodesEq 0, ∑ j : Fin (t₀.numNodes + 1),
          ∑ t₁ ∈ BinaryTree.treesOfNumNodesEq (N - 0),
            if BinaryTree.substLeaf t₀ j t₁ = BinaryTree.node () l r then w t₁ else 0) =
          w (.node () l r) := by
      rw [BinaryTree.treesOfNumNodesEq_zero, Finset.sum_singleton, Nat.sub_zero,
        ← Equiv.sum_comp (finCongr
          (show (BinaryTree.nil : BinaryTree Unit).numNodes + 1 = 1 from rfl)).symm,
        Fin.sum_univ_one]
      have hsub_nil : ∀ t₁ : BinaryTree Unit,
          BinaryTree.substLeaf BinaryTree.nil ((finCongr
            (show (BinaryTree.nil : BinaryTree Unit).numNodes + 1 = 1 from rfl)).symm 0) t₁ = t₁ :=
        fun _ ↦ BinaryTree.substLeaf_nil _ _
      simp only [hsub_nil, Finset.sum_ite_eq', BinaryTree.mem_treesOfNumNodesEq, hN, ↓reduceIte]
    rw [hzero]
    have hsplit : ∀ m ∈ Finset.range N,
        (∑ t₀ ∈ BinaryTree.treesOfNumNodesEq (m + 1), ∑ j : Fin (t₀.numNodes + 1),
          ∑ t₁ ∈ BinaryTree.treesOfNumNodesEq (N - (m + 1)),
            if BinaryTree.substLeaf t₀ j t₁ = BinaryTree.node () l r then w t₁ else 0) =
        (∑ ij ∈ Finset.antidiagonal m,
          ((∑ l₀ ∈ BinaryTree.treesOfNumNodesEq ij.1, ∑ r₀ ∈ BinaryTree.treesOfNumNodesEq ij.2,
              ∑ j₁ : Fin (l₀.numNodes + 1), ∑ t₁ ∈ BinaryTree.treesOfNumNodesEq (N - (m + 1)),
                if BinaryTree.substLeaf l₀ j₁ t₁ = l ∧ r₀ = r then w t₁ else 0) +
           (∑ l₀ ∈ BinaryTree.treesOfNumNodesEq ij.1, ∑ r₀ ∈ BinaryTree.treesOfNumNodesEq ij.2,
              ∑ j₂ : Fin (r₀.numNodes + 1), ∑ t₁ ∈ BinaryTree.treesOfNumNodesEq (N - (m + 1)),
                if l₀ = l ∧ BinaryTree.substLeaf r₀ j₂ t₁ = r then w t₁ else 0))) := by
      intro m _; rw [sum_treesOfNumNodesEq_succ m]
      refine Finset.sum_congr rfl fun ij _ ↦ ?_; simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l₀ _ ↦ Finset.sum_congr rfl fun r₀ _ ↦ ?_
      have hnode_num : (BinaryTree.node () l₀ r₀).numNodes + 1 =
          (l₀.numNodes + 1) + (r₀.numNodes + 1) := by simp [BinaryTree.numNodes]; omega
      rw [← Equiv.sum_comp (finCongr hnode_num).symm, ← finSumFinEquiv.sum_comp,
        Fintype.sum_sum_type]
      congr 1
      · refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun t₁ _ ↦ ?_
        have hval1 : ((finCongr hnode_num).symm (finSumFinEquiv (Sum.inl j₁))).val = j₁.val := rfl
        rw [BinaryTree.substLeaf_node, dite_eq_left (by rw [hval1]; exact j₁.isLt)]
        have hfin1 : (⟨((finCongr hnode_num).symm (finSumFinEquiv (Sum.inl j₁))).val,
            by rw [hval1]; exact j₁.isLt⟩ : Fin (l₀.numNodes + 1)) = j₁ := Fin.ext hval1
        rw [hfin1]; simp [BinaryTree.node.injEq]
      · refine Finset.sum_congr rfl fun j₂ _ ↦ Finset.sum_congr rfl fun t₁ _ ↦ ?_
        have hval2 : ((finCongr hnode_num).symm (finSumFinEquiv (Sum.inr j₂))).val =
            l₀.numNodes + 1 + j₂.val := rfl
        rw [BinaryTree.substLeaf_node, dite_eq_right (by rw [hval2]; omega)]
        have hfin2 : (⟨((finCongr hnode_num).symm (finSumFinEquiv (Sum.inr j₂))).val -
            (l₀.numNodes + 1), by rw [hval2]; have := j₂.isLt; omega⟩ : Fin (r₀.numNodes + 1)) =
            j₂ := Fin.ext (by change (l₀.numNodes + 1 + j₂.val) - (l₀.numNodes + 1) = j₂.val; omega)
        rw [hfin2]; simp [BinaryTree.node.injEq]
    rw [Finset.sum_congr rfl hsplit]; simp_rw [Finset.sum_add_distrib]
    have hL :
        (∑ m ∈ Finset.range N, ∑ ij ∈ Finset.antidiagonal m,
          ∑ l₀ ∈ BinaryTree.treesOfNumNodesEq ij.1, ∑ r₀ ∈ BinaryTree.treesOfNumNodesEq ij.2,
            ∑ j₁ : Fin (l₀.numNodes + 1), ∑ t₁ ∈ BinaryTree.treesOfNumNodesEq (N - (m + 1)),
              if BinaryTree.substLeaf l₀ j₁ t₁ = l ∧ r₀ = r then w t₁ else 0) =
            sumSubtrees w l := by
      have hite : ∀ m ∈ Finset.range N, ∀ ij ∈ Finset.antidiagonal m,
          (∑ l₀ ∈ BinaryTree.treesOfNumNodesEq ij.1, ∑ r₀ ∈ BinaryTree.treesOfNumNodesEq ij.2,
            ∑ j₁ : Fin (l₀.numNodes + 1), ∑ t₁ ∈ BinaryTree.treesOfNumNodesEq (N - (m + 1)),
              if BinaryTree.substLeaf l₀ j₁ t₁ = l ∧ r₀ = r then w t₁ else 0) =
          if ij.2 = r.numNodes then ∑ l₀ ∈ BinaryTree.treesOfNumNodesEq ij.1,
            ∑ j₁ : Fin (l₀.numNodes + 1), ∑ t₁ ∈ BinaryTree.treesOfNumNodesEq (N - (m + 1)),
              if BinaryTree.substLeaf l₀ j₁ t₁ = l then w t₁ else 0 else 0 := fun m _ ij _ ↦ by
        by_cases hr2 : ij.2 = r.numNodes
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hr2 h)]
          refine Finset.sum_congr rfl fun l₀ _ ↦ ?_
          rw [Finset.sum_eq_single r (fun r₀ _ hne ↦ by simp [hne])
            (fun hnot ↦ absurd (BinaryTree.mem_treesOfNumNodesEq.mpr hr2.symm) hnot)]; simp
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hr2)]
          refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun r₀ hr₀ ↦
            Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ ?_
          have hne : r₀ ≠ r := fun h ↦ hr2 (h ▸ (BinaryTree.mem_treesOfNumNodesEq.mp hr₀).symm)
          simp [hne]
      rw [Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl (hite m hm)]
      have hcoll := sum_range_antidiag_snd l.numNodes r.numNodes (fun a m ↦
        ∑ l₀ ∈ BinaryTree.treesOfNumNodesEq a, ∑ j₁ : Fin (l₀.numNodes + 1),
          ∑ t₁ ∈ BinaryTree.treesOfNumNodesEq (N - (m + 1)),
            if BinaryTree.substLeaf l₀ j₁ t₁ = l then w t₁ else 0)
      rw [show N = l.numNodes + r.numNodes + 1 from rfl] at hcoll ⊢; rw [hcoll, ← ihl]
      exact Finset.sum_congr rfl fun a _ ↦ by
        rw [show l.numNodes + r.numNodes + 1 - (a + r.numNodes + 1) = l.numNodes - a by omega]
    have hR :
        (∑ m ∈ Finset.range N, ∑ ij ∈ Finset.antidiagonal m,
          ∑ l₀ ∈ BinaryTree.treesOfNumNodesEq ij.1, ∑ r₀ ∈ BinaryTree.treesOfNumNodesEq ij.2,
            ∑ j₂ : Fin (r₀.numNodes + 1), ∑ t₁ ∈ BinaryTree.treesOfNumNodesEq (N - (m + 1)),
              if l₀ = l ∧ BinaryTree.substLeaf r₀ j₂ t₁ = r then w t₁ else 0) =
            sumSubtrees w r := by
      have hite : ∀ m ∈ Finset.range N, ∀ ij ∈ Finset.antidiagonal m,
          (∑ l₀ ∈ BinaryTree.treesOfNumNodesEq ij.1, ∑ r₀ ∈ BinaryTree.treesOfNumNodesEq ij.2,
            ∑ j₂ : Fin (r₀.numNodes + 1), ∑ t₁ ∈ BinaryTree.treesOfNumNodesEq (N - (m + 1)),
              if l₀ = l ∧ BinaryTree.substLeaf r₀ j₂ t₁ = r then w t₁ else 0) =
          if ij.1 = l.numNodes then ∑ r₀ ∈ BinaryTree.treesOfNumNodesEq ij.2,
            ∑ j₂ : Fin (r₀.numNodes + 1), ∑ t₁ ∈ BinaryTree.treesOfNumNodesEq (N - (m + 1)),
              if BinaryTree.substLeaf r₀ j₂ t₁ = r then w t₁ else 0 else 0 := fun m _ ij _ ↦ by
        by_cases hl1 : ij.1 = l.numNodes
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hl1 h),
            Finset.sum_eq_single l (fun l₀ _ hne ↦ by simp [hne])
              (fun hnot ↦ absurd (BinaryTree.mem_treesOfNumNodesEq.mpr hl1.symm) hnot)]; simp
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hl1)]
          refine Finset.sum_eq_zero fun l₀ hl₀ ↦ Finset.sum_eq_zero fun _ _ ↦
            Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ ?_
          have hne : l₀ ≠ l := fun h ↦ hl1 (h ▸ (BinaryTree.mem_treesOfNumNodesEq.mp hl₀).symm)
          simp [hne]
      rw [Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl (hite m hm)]
      have hcoll := sum_range_antidiag_fst l.numNodes r.numNodes (fun b m ↦
        ∑ r₀ ∈ BinaryTree.treesOfNumNodesEq b, ∑ j₂ : Fin (r₀.numNodes + 1),
          ∑ t₁ ∈ BinaryTree.treesOfNumNodesEq (N - (m + 1)),
            if BinaryTree.substLeaf r₀ j₂ t₁ = r then w t₁ else 0)
      rw [show N = l.numNodes + r.numNodes + 1 from rfl] at hcoll ⊢; rw [hcoll, ← ihr]
      exact Finset.sum_congr rfl fun b _ ↦ by
        rw [show l.numNodes + r.numNodes + 1 - (l.numNodes + b + 1) = r.numNodes - b by omega]
    rw [hL, hR, sumSubtrees_node]; ring

/-- Reindexing a weighted sum over all tree graftings `t₀.substLeaf j t₁` of total size `n`
into a single sum over `BinaryTree.treesOfNumNodesEq n` weighted by `sumSubtrees w`. -/
theorem sum_graft_eq_sumSubtrees (n : ℕ) (w : BinaryTree Unit → ℕ)
    (g : BinaryTree Unit → ℝ≥0∞) :
    ∑ m ∈ Finset.range (n + 1), ∑ t₀ ∈ BinaryTree.treesOfNumNodesEq m,
      ∑ j : Fin (t₀.numNodes + 1), ∑ t₁ ∈ BinaryTree.treesOfNumNodesEq (n - m),
        (w t₁ : ℝ≥0∞) * g (BinaryTree.substLeaf t₀ j t₁) =
      ∑ t ∈ BinaryTree.treesOfNumNodesEq n, (sumSubtrees w t : ℝ≥0∞) * g t := by
  symm
  have h1 : ∀ t ∈ BinaryTree.treesOfNumNodesEq n, (sumSubtrees w t : ℝ≥0∞) * g t =
      ∑ m ∈ Finset.range (n + 1), ∑ t₀ ∈ BinaryTree.treesOfNumNodesEq m,
        ∑ j : Fin (t₀.numNodes + 1), ∑ t₁ ∈ BinaryTree.treesOfNumNodesEq (n - m),
          if BinaryTree.substLeaf t₀ j t₁ = t then (w t₁ : ℝ≥0∞) * g t else 0 := fun t ht ↦ by
    rw [← graftCount_eq_sumSubtrees w t, BinaryTree.mem_treesOfNumNodesEq.mp ht]
    push_cast; simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]; refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t₀ ht₀ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t₁ ht₁ ↦ ?_
  have hmem : BinaryTree.substLeaf t₀ j t₁ ∈ BinaryTree.treesOfNumNodesEq n := by
    rw [BinaryTree.mem_treesOfNumNodesEq, BinaryTree.numNodes_substLeaf,
      BinaryTree.mem_treesOfNumNodesEq.mp ht₀, BinaryTree.mem_treesOfNumNodesEq.mp ht₁]; omega
  rw [Finset.sum_ite_eq (BinaryTree.treesOfNumNodesEq n) (BinaryTree.substLeaf t₀ j t₁)
    (fun t ↦ (w t₁ : ℝ≥0∞) * g t), ite_eq_left_iff.mpr (fun h ↦ absurd hmem h)]

private lemma lintegral_finset_sum_g {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left (hf a (Finset.mem_insert_self a s)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma lintegral_finset_sum_measure_g {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (ν : ι → Measure α) (f : α → ℝ≥0∞) :
    ∫⁻ x, f x ∂(∑ i ∈ s, ν i) = ∑ i ∈ s, ∫⁻ x, f x ∂(ν i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, lintegral_add_measure, ih]

/-- Signed block sum of two independent Catalan signed-tree permutation laws equals the uniform
mixture of `signedCatalanPermLaw p (.node () l r)` over pairs of subtrees `(l, r)`. -/
theorem catalanSignedTreePermLaw_signedSum_apply (p : unitInterval) {n₁ n₂ : ℕ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (B : Set PatternPerm) :
    ((bernoulliSignMeasure p).bind fun β ↦
      (catalanSignedTreePermLaw p n₁ hn₁).bind fun σ₁ ↦
        (catalanSignedTreePermLaw p n₂ hn₂).map fun σ₂ ↦
          PatternPerm.signedSum β σ₁ σ₂) B =
      (catalan (n₁ - 1) : ℝ≥0∞)⁻¹ * (catalan (n₂ - 1) : ℝ≥0∞)⁻¹ *
        ∑ l ∈ BinaryTree.treesOfNumNodesEq (n₁ - 1),
          ∑ r ∈ BinaryTree.treesOfNumNodesEq (n₂ - 1),
            signedCatalanPermLaw p (.node () l r) B := by
  rw [Measure.bind_apply .of_discrete .of_discrete]
  have hstep : ∀ β : Bool, ((catalanSignedTreePermLaw p n₁ hn₁).bind fun σ₁ ↦
        (catalanSignedTreePermLaw p n₂ hn₂).map fun σ₂ ↦ PatternPerm.signedSum β σ₁ σ₂) B =
      (catalan (n₁ - 1) : ℝ≥0∞)⁻¹ * (catalan (n₂ - 1) : ℝ≥0∞)⁻¹ *
        ∑ l ∈ BinaryTree.treesOfNumNodesEq (n₁ - 1), ∑ r ∈ BinaryTree.treesOfNumNodesEq (n₂ - 1),
          ((signedCatalanPermLaw p l).bind fun σ₁ ↦ (signedCatalanPermLaw p r).map fun σ₂ ↦
            if β then σ₁.skewSum σ₂ else σ₁.directSum σ₂) B := fun β ↦ by
    rw [Measure.bind_apply .of_discrete .of_discrete, catalanSignedTreePermLaw_def,
      lintegral_smul_measure, smul_eq_mul, lintegral_finset_sum_measure_g, mul_assoc]
    congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp_rw [Measure.map_apply .of_discrete .of_discrete, catalanSignedTreePermLaw_apply]
    rw [lintegral_const_mul _ Measurable.of_discrete,
      lintegral_finset_sum_g _ fun _ _ ↦ Measurable.of_discrete]
    congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Measure.bind_apply .of_discrete .of_discrete]
    exact lintegral_congr fun σ₁ ↦ by
      rw [Measure.map_apply .of_discrete .of_discrete]; cases β <;> rfl
  simp_rw [hstep]
  rw [lintegral_const_mul _ Measurable.of_discrete,
    lintegral_finset_sum_g _ fun _ _ ↦ Measurable.of_discrete]
  congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [lintegral_finset_sum_g _ fun _ _ ↦ Measurable.of_discrete]
  exact Finset.sum_congr rfl fun r _ ↦ by
    rw [signedCatalanPermLaw_node, Measure.bind_apply .of_discrete .of_discrete]

/-- The annealed block evaluation value associated with color counts `(n₀, n₁, k - n₀ - n₁)` in
the Catalan tree-grafting decomposition of size `k > 0`. -/
def catalanGraftingBlockWeight (p : unitInterval) (k n₀ n₁ : ℕ) (hk : 0 < k)
    (A : Set PatternPerm) : ℝ≥0∞ :=
  if 0 < n₁ then
    if 0 < k - n₀ - n₁ then
      ((n₀ + 1 : ℕ) : ℝ≥0∞)⁻¹ * (catalan n₀ : ℝ≥0∞)⁻¹ *
        (catalan (n₁ - 1) : ℝ≥0∞)⁻¹ * (catalan (k - n₀ - n₁ - 1) : ℝ≥0∞)⁻¹ *
        ∑ t₀ ∈ BinaryTree.treesOfNumNodesEq n₀, ∑ j : Fin (t₀.numNodes + 1),
          ∑ l ∈ BinaryTree.treesOfNumNodesEq (n₁ - 1),
            ∑ r ∈ BinaryTree.treesOfNumNodesEq (k - n₀ - n₁ - 1),
              signedCatalanPermLaw p (BinaryTree.substLeaf t₀ j (.node () l r)) A
    else
      ((n₀ + 1 : ℕ) : ℝ≥0∞)⁻¹ * (catalan n₀ : ℝ≥0∞)⁻¹ * (catalan (n₁ - 1) : ℝ≥0∞)⁻¹ *
        ∑ t₀ ∈ BinaryTree.treesOfNumNodesEq n₀, ∑ j : Fin (t₀.numNodes + 1),
          ∑ t₁ ∈ BinaryTree.treesOfNumNodesEq (n₁ - 1),
            signedCatalanPermLaw p (BinaryTree.substLeaf t₀ j t₁) A
  else if 0 < k - n₀ - n₁ then
    ((n₀ + 1 : ℕ) : ℝ≥0∞)⁻¹ * (catalan n₀ : ℝ≥0∞)⁻¹ * (catalan (k - n₀ - n₁ - 1) : ℝ≥0∞)⁻¹ *
      ∑ t₀ ∈ BinaryTree.treesOfNumNodesEq n₀, ∑ j : Fin (t₀.numNodes + 1),
        ∑ t₂ ∈ BinaryTree.treesOfNumNodesEq (k - n₀ - n₁ - 1),
          signedCatalanPermLaw p (BinaryTree.substLeaf t₀ j t₂) A
  else catalanSignedTreePermLaw p k hk A

/-- Unfolding of `catalanGraftingBlockWeight` when `n₁ > 0` and `k - n₀ - n₁ > 0`. -/
theorem catalanGraftingBlockWeight_pos (p : unitInterval) {k n₀ n₁ : ℕ} (hk : 0 < k)
    (hn₁ : 0 < n₁) (hn₂ : 0 < k - n₀ - n₁) (A : Set PatternPerm) :
    catalanGraftingBlockWeight p k n₀ n₁ hk A =
      ((n₀ + 1 : ℕ) : ℝ≥0∞)⁻¹ * (catalan n₀ : ℝ≥0∞)⁻¹ * (catalan (n₁ - 1) : ℝ≥0∞)⁻¹ *
        (catalan (k - n₀ - n₁ - 1) : ℝ≥0∞)⁻¹ *
        ∑ t₀ ∈ BinaryTree.treesOfNumNodesEq n₀, ∑ j : Fin (t₀.numNodes + 1),
          ∑ l ∈ BinaryTree.treesOfNumNodesEq (n₁ - 1),
            ∑ r ∈ BinaryTree.treesOfNumNodesEq (k - n₀ - n₁ - 1),
              signedCatalanPermLaw p (BinaryTree.substLeaf t₀ j (.node () l r)) A := by
  simp [catalanGraftingBlockWeight, hn₁, hn₂]

/-- Unfolding of `catalanGraftingBlockWeight` when `n₁ > 0` and `k - n₀ - n₁ = 0`. -/
theorem catalanGraftingBlockWeight_n20 (p : unitInterval) {k n₀ n₁ : ℕ} (hk : 0 < k)
    (hn₁ : 0 < n₁) (hn₂ : k - n₀ - n₁ = 0) (A : Set PatternPerm) :
    catalanGraftingBlockWeight p k n₀ n₁ hk A =
      ((n₀ + 1 : ℕ) : ℝ≥0∞)⁻¹ * (catalan n₀ : ℝ≥0∞)⁻¹ * (catalan (n₁ - 1) : ℝ≥0∞)⁻¹ *
        ∑ t₀ ∈ BinaryTree.treesOfNumNodesEq n₀, ∑ j : Fin (t₀.numNodes + 1),
          ∑ t₁ ∈ BinaryTree.treesOfNumNodesEq (n₁ - 1),
            signedCatalanPermLaw p (BinaryTree.substLeaf t₀ j t₁) A := by
  simp [catalanGraftingBlockWeight, hn₁, hn₂]

/-- Unfolding of `catalanGraftingBlockWeight` when `n₁ = 0` and `0 < k - n₀`. -/
theorem catalanGraftingBlockWeight_n10 (p : unitInterval) {k n₀ : ℕ} (hk : 0 < k)
    (hn₂ : 0 < k - n₀) (A : Set PatternPerm) :
    catalanGraftingBlockWeight p k n₀ 0 hk A =
      ((n₀ + 1 : ℕ) : ℝ≥0∞)⁻¹ * (catalan n₀ : ℝ≥0∞)⁻¹ * (catalan (k - n₀ - 1) : ℝ≥0∞)⁻¹ *
        ∑ t₀ ∈ BinaryTree.treesOfNumNodesEq n₀, ∑ j : Fin (t₀.numNodes + 1),
          ∑ t₂ ∈ BinaryTree.treesOfNumNodesEq (k - n₀ - 1),
            signedCatalanPermLaw p (BinaryTree.substLeaf t₀ j t₂) A := by
  simp [catalanGraftingBlockWeight, hn₂]

/-- Unfolding of `catalanGraftingBlockWeight` at `(k, 0, 0)`. -/
theorem catalanGraftingBlockWeight_n10_n20 (p : unitInterval) {k : ℕ} (hk : 0 < k)
    (A : Set PatternPerm) :
    catalanGraftingBlockWeight p k k 0 hk A = catalanSignedTreePermLaw p k hk A := by
  simp [catalanGraftingBlockWeight]

private lemma catalan_ratio_ennreal (n : ℕ) (hn : 0 < n) :
    (((n + 1) * catalan n : ℕ) : ℝ≥0∞) * (catalan (n - 1) : ℝ≥0∞)⁻¹ =
      ((2 * (2 * n - 1) : ℕ) : ℝ≥0∞) := by
  rw [succ_mul_catalan_eq_two_mul n hn, Nat.cast_mul, mul_assoc,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (catalan_pos (n - 1)).ne')
      (ENNReal.natCast_ne_top _), mul_one]

private lemma double_sum_split_corners (k : ℕ) (f : ℕ → ℕ → ℝ≥0∞) :
    (∑ n₀ ∈ Finset.range (k + 1), ∑ n₁ ∈ Finset.range (k - n₀ + 1), f n₀ n₁) =
      f k 0 + (∑ n₀ ∈ Finset.range k, f n₀ (k - n₀)) + (∑ n₀ ∈ Finset.range k, f n₀ 0) +
        (∑ n₀ ∈ Finset.range k, ∑ a ∈ Finset.range (k - n₀ - 1), f n₀ (a + 1)) := by
  rw [Finset.sum_range_succ, Nat.sub_self, zero_add, Finset.range_one, Finset.sum_singleton]
  have hinner : ∀ n₀ ∈ Finset.range k, (∑ n₁ ∈ Finset.range (k - n₀ + 1), f n₀ n₁) =
      f n₀ (k - n₀) + f n₀ 0 + ∑ a ∈ Finset.range (k - n₀ - 1), f n₀ (a + 1) := fun n₀ hn₀ ↦ by
    have hlt := Finset.mem_range.mp hn₀
    rw [Finset.sum_range_succ,
      show Finset.range (k - n₀) = Finset.range ((k - n₀ - 1) + 1) by congr 1; omega,
      Finset.sum_range_succ']; ring
  rw [Finset.sum_congr rfl hinner]; simp_rw [Finset.sum_add_distrib]; ring

private lemma catalanGrafting_cancel_n0 (n₀ : ℕ) :
    (((n₀ + 1) * catalan n₀ : ℕ) : ℝ≥0∞) *
      (((n₀ + 1 : ℕ) : ℝ≥0∞)⁻¹ * (catalan n₀ : ℝ≥0∞)⁻¹) = 1 := by
  rw [Nat.cast_mul, mul_mul_mul_comm,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n₀)) (ENNReal.natCast_ne_top _),
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (catalan_pos n₀).ne') (ENNReal.natCast_ne_top _),
    one_mul]

private lemma catalanGrafting_leaf_term (p : unitInterval) {k n₀ : ℕ} (hlt : n₀ < k)
    (A : Set PatternPerm) :
    (((n₀ + 1) * catalan n₀ * ((k - n₀ + 1) * catalan (k - n₀)) : ℕ) : ℝ≥0∞) *
      (((n₀ + 1 : ℕ) : ℝ≥0∞)⁻¹ * (catalan n₀ : ℝ≥0∞)⁻¹ * (catalan (k - n₀ - 1) : ℝ≥0∞)⁻¹ *
        ∑ t₀ ∈ BinaryTree.treesOfNumNodesEq n₀, ∑ j : Fin (t₀.numNodes + 1),
          ∑ t₁ ∈ BinaryTree.treesOfNumNodesEq (k - n₀ - 1),
            signedCatalanPermLaw p (BinaryTree.substLeaf t₀ j t₁) A) =
    2 * ∑ t₀ ∈ BinaryTree.treesOfNumNodesEq n₀, ∑ j : Fin (t₀.numNodes + 1),
      ∑ t₁ ∈ BinaryTree.treesOfNumNodesEq ((k - 1) - n₀),
        ((2 * (t₁.numNodes + 1) - 1 : ℕ) : ℝ≥0∞) *
          signedCatalanPermLaw p (BinaryTree.substLeaf t₀ j t₁) A := by
  rw [← mul_assoc, Nat.cast_mul, mul_mul_mul_comm, catalanGrafting_cancel_n0 n₀, one_mul,
    catalan_ratio_ennreal (k - n₀) (by omega), show k - n₀ - 1 = (k - 1) - n₀ by omega,
    Nat.cast_mul, Nat.cast_ofNat, mul_assoc]
  congr 1; simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t₀ _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun t₁ ht₁ ↦ ?_
  rw [show t₁.numNodes + 1 = k - n₀ by have := BinaryTree.mem_treesOfNumNodesEq.mp ht₁; omega]

private lemma catalanGrafting_join_sum (p : unitInterval) {k : ℕ} (hk : 0 < k)
    (A : Set PatternPerm) :
    (∑ n₀ ∈ Finset.range k, ∑ a ∈ Finset.range (k - n₀ - 1),
      (((n₀ + 1) * catalan n₀ * ((a + 1 + 1) * catalan (a + 1)) *
        ((k - n₀ - (a + 1) + 1) * catalan (k - n₀ - (a + 1))) : ℕ) : ℝ≥0∞) *
        catalanGraftingBlockWeight p k n₀ (a + 1) hk A) =
      4 * ∑ t ∈ BinaryTree.treesOfNumNodesEq (k - 1),
        (internalJoinWeight t : ℝ≥0∞) * signedCatalanPermLaw p t A := by
  let wJoin : BinaryTree Unit → ℕ := fun u ↦ match u with
    | .nil => 0 | .node () l r => (2 * (l.numNodes + 1) - 1) * (2 * (r.numNodes + 1) - 1)
  have heq : ∀ n₀ ∈ Finset.range k, (∑ a ∈ Finset.range (k - n₀ - 1),
      (((n₀ + 1) * catalan n₀ * ((a + 1 + 1) * catalan (a + 1)) *
        ((k - n₀ - (a + 1) + 1) * catalan (k - n₀ - (a + 1))) : ℕ) : ℝ≥0∞) *
        catalanGraftingBlockWeight p k n₀ (a + 1) hk A) =
      4 * ∑ t₀ ∈ BinaryTree.treesOfNumNodesEq n₀, ∑ j : Fin (t₀.numNodes + 1),
        ∑ t₁ ∈ BinaryTree.treesOfNumNodesEq ((k - 1) - n₀),
          (wJoin t₁ : ℝ≥0∞) * signedCatalanPermLaw p (BinaryTree.substLeaf t₀ j t₁) A :=
        fun n₀ hn₀ ↦ by
    have hlt := Finset.mem_range.mp hn₀
    cases hd : (k - 1) - n₀ with
    | zero =>
      rw [show k - n₀ - 1 = 0 by omega, Finset.range_zero, Finset.sum_empty,
        BinaryTree.treesOfNumNodesEq_zero]; simp [wJoin]
    | succ d' =>
      rw [show k - n₀ - 1 = d' + 1 by omega]
      have hstep : ∀ a ∈ Finset.range (d' + 1),
          (((n₀ + 1) * catalan n₀ * ((a + 1 + 1) * catalan (a + 1)) *
            ((k - n₀ - (a + 1) + 1) * catalan (k - n₀ - (a + 1))) : ℕ) : ℝ≥0∞) *
            catalanGraftingBlockWeight p k n₀ (a + 1) hk A =
          4 * ∑ t₀ ∈ BinaryTree.treesOfNumNodesEq n₀, ∑ j : Fin (t₀.numNodes + 1),
            ∑ l ∈ BinaryTree.treesOfNumNodesEq a, ∑ r ∈ BinaryTree.treesOfNumNodesEq (d' - a),
              (wJoin (.node () l r) : ℝ≥0∞) *
                signedCatalanPermLaw p (BinaryTree.substLeaf t₀ j (.node () l r)) A := fun a ha ↦ by
        have ha' := Finset.mem_range.mp ha; have h1 : 0 < a + 1 := Nat.succ_pos a
        have h2 : 0 < k - n₀ - (a + 1) := by omega
        have hn2 : k - n₀ - (a + 1) = (d' - a) + 1 := by omega
        rw [catalanGraftingBlockWeight_pos p hk h1 h2, ← mul_assoc]
        have hcoef : (((n₀ + 1) * catalan n₀ * ((a + 1 + 1) * catalan (a + 1)) *
              ((k - n₀ - (a + 1) + 1) * catalan (k - n₀ - (a + 1))) : ℕ) : ℝ≥0∞) *
            (((n₀ + 1 : ℕ) : ℝ≥0∞)⁻¹ * (catalan n₀ : ℝ≥0∞)⁻¹ * (catalan (a + 1 - 1) : ℝ≥0∞)⁻¹ *
              (catalan (k - n₀ - (a + 1) - 1) : ℝ≥0∞)⁻¹) =
            4 * (((2 * (a + 1) - 1) * (2 * ((d' - a) + 1) - 1) : ℕ) : ℝ≥0∞) := by
          rw [Nat.cast_mul, Nat.cast_mul, mul_mul_mul_comm,
            mul_mul_mul_comm (((n₀ + 1) * catalan n₀ : ℕ) : ℝ≥0∞),
            catalanGrafting_cancel_n0 n₀, one_mul, catalan_ratio_ennreal (a + 1) h1,
            catalan_ratio_ennreal (k - n₀ - (a + 1)) h2, hn2]; push_cast; ring
        rw [hcoef, Nat.add_sub_cancel, show k - n₀ - (a + 1) - 1 = d' - a by omega, mul_assoc]
        congr 1; simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t₀ _ ↦ Finset.sum_congr rfl fun j _ ↦
          Finset.sum_congr rfl fun l hl ↦ Finset.sum_congr rfl fun r hr ↦ ?_
        simp only [wJoin, BinaryTree.mem_treesOfNumNodesEq.mp hl,
          BinaryTree.mem_treesOfNumNodesEq.mp hr]
      rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum]; congr 1
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t₀ _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [sum_treesOfNumNodesEq_succ d', Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ ∑ l ∈ BinaryTree.treesOfNumNodesEq a, ∑ r ∈ BinaryTree.treesOfNumNodesEq b,
          (wJoin (.node () l r) : ℝ≥0∞) *
            signedCatalanPermLaw p (BinaryTree.substLeaf t₀ j (.node () l r)) A)]
  rw [Finset.sum_congr rfl heq, ← Finset.mul_sum,
    show Finset.range k = Finset.range ((k - 1) + 1) by congr 1; omega,
    sum_graft_eq_sumSubtrees (k - 1) wJoin (fun t ↦ signedCatalanPermLaw p t A)]
  congr 1
  exact Finset.sum_congr rfl fun t _ ↦
    congrArg (fun n : ℕ ↦ (n : ℝ≥0∞) * signedCatalanPermLaw p t A) (sumSubtrees_joinWeight t)

/-- Exact Catalan tree-grafting summation identity: weighting `catalanGraftingBlockWeight` by the
Dirichlet `(1/2, 1/2, 1/2)` multinomial Catalan weights recovers `catalanSignedTreePermLaw`. -/
theorem catalanGrafting_weighted_sum (p : unitInterval) {k : ℕ} (hk : 0 < k)
    (A : Set PatternPerm) :
    ∑ n₀ ∈ Finset.range (k + 1), ∑ n₁ ∈ Finset.range (k - n₀ + 1),
      ((((n₀ + 1) * catalan n₀ * ((n₁ + 1) * catalan n₁) *
          ((k - n₀ - n₁ + 1) * catalan (k - n₀ - n₁)) : ℕ) : ℝ≥0∞) /
        ((2 * (2 * k + 1) * (2 * k - 1) * catalan (k - 1) : ℕ) : ℝ≥0∞)) *
      catalanGraftingBlockWeight p k n₀ n₁ hk A =
      catalanSignedTreePermLaw p k hk A := by
  let Den : ℝ≥0∞ := ((2 * (2 * k + 1) * (2 * k - 1) * catalan (k - 1) : ℕ) : ℝ≥0∞)
  let F : ℕ → ℕ → ℝ≥0∞ := fun n₀ n₁ ↦
    (((n₀ + 1) * catalan n₀ * ((n₁ + 1) * catalan n₁) *
      ((k - n₀ - n₁ + 1) * catalan (k - n₀ - n₁)) : ℕ) : ℝ≥0∞) *
      catalanGraftingBlockWeight p k n₀ n₁ hk A
  rw [show (∑ n₀ ∈ Finset.range (k + 1), ∑ n₁ ∈ Finset.range (k - n₀ + 1),
      ((((n₀ + 1) * catalan n₀ * ((n₁ + 1) * catalan n₁) *
          ((k - n₀ - n₁ + 1) * catalan (k - n₀ - n₁)) : ℕ) : ℝ≥0∞) / Den) *
        catalanGraftingBlockWeight p k n₀ n₁ hk A) =
      Den⁻¹ * (∑ n₀ ∈ Finset.range (k + 1), ∑ n₁ ∈ Finset.range (k - n₀ + 1), F n₀ n₁) by
    simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      by dsimp only [F]; rw [div_eq_mul_inv, mul_comm _ Den⁻¹, mul_assoc],
    double_sum_split_corners k F]
  have hT1 : F k 0 = ((2 * (2 * k - 1) : ℕ) : ℝ≥0∞) *
      ∑ t ∈ BinaryTree.treesOfNumNodesEq (k - 1), signedCatalanPermLaw p t A := by
    dsimp only [F]
    rw [catalanGraftingBlockWeight_n10_n20, Nat.sub_self, Nat.sub_zero, zero_add, catalan_zero,
      mul_one, mul_one, mul_one, catalanSignedTreePermLaw_apply, ← mul_assoc,
      catalan_ratio_ennreal k hk]
  let L : ℝ≥0∞ := 2 * ∑ t ∈ BinaryTree.treesOfNumNodesEq (k - 1),
    (((2 * (t.numNodes + 1) - 1) + nonRootSubtreeWeight t : ℕ) : ℝ≥0∞) * signedCatalanPermLaw p t A
  have hleaf_sum : (∑ n₀ ∈ Finset.range k, 2 * ∑ t₀ ∈ BinaryTree.treesOfNumNodesEq n₀,
      ∑ j : Fin (t₀.numNodes + 1), ∑ t₁ ∈ BinaryTree.treesOfNumNodesEq ((k - 1) - n₀),
        ((2 * (t₁.numNodes + 1) - 1 : ℕ) : ℝ≥0∞) *
          signedCatalanPermLaw p (BinaryTree.substLeaf t₀ j t₁) A) =
      L := by
    rw [← Finset.mul_sum, show Finset.range k = Finset.range ((k - 1) + 1) by congr 1; omega,
      sum_graft_eq_sumSubtrees (k - 1) (fun u ↦ 2 * (u.numNodes + 1) - 1)
        (fun t ↦ signedCatalanPermLaw p t A)]
    congr 1; exact Finset.sum_congr rfl fun t _ ↦ by rw [sumSubtrees_leafWeight]
  have hT2 : (∑ n₀ ∈ Finset.range k, F n₀ (k - n₀)) = L :=
    (Finset.sum_congr rfl fun n₀ hn₀ ↦ by
      have hlt := Finset.mem_range.mp hn₀; dsimp only [F]
      rw [catalanGraftingBlockWeight_n20 p hk (by omega) (Nat.sub_self _), Nat.sub_self, zero_add,
        catalan_zero, mul_one, mul_one]; exact catalanGrafting_leaf_term p hlt A).trans hleaf_sum
  have hT3 : (∑ n₀ ∈ Finset.range k, F n₀ 0) = L :=
    (Finset.sum_congr rfl fun n₀ hn₀ ↦ by
      have hlt := Finset.mem_range.mp hn₀; dsimp only [F]
      rw [catalanGraftingBlockWeight_n10 p hk (by omega), Nat.sub_zero, zero_add, catalan_zero,
        mul_one, mul_one]; exact catalanGrafting_leaf_term p hlt A).trans hleaf_sum
  rw [hT1, hT2, hT3, catalanGrafting_join_sum p hk A, show
      ((2 * (2 * k - 1) : ℕ) : ℝ≥0∞) *
        (∑ t ∈ BinaryTree.treesOfNumNodesEq (k - 1), signedCatalanPermLaw p t A) + L + L +
      4 * (∑ t ∈ BinaryTree.treesOfNumNodesEq (k - 1),
        (internalJoinWeight t : ℝ≥0∞) * signedCatalanPermLaw p t A) =
      ((2 * (2 * k + 1) * (2 * k - 1) : ℕ) : ℝ≥0∞) *
        ∑ t ∈ BinaryTree.treesOfNumNodesEq (k - 1), signedCatalanPermLaw p t A by
      dsimp only [L]; simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have htk : t.numNodes + 1 = k := by have := BinaryTree.mem_treesOfNumNodesEq.mp ht; omega
      have hid := tree_grafting_weight_identity t; rw [htk] at hid
      have hid2' : ((2 * (2 * k - 1) : ℕ) : ℝ≥0∞) +
          2 * (((2 * k - 1) + nonRootSubtreeWeight t : ℕ) : ℝ≥0∞) +
          2 * (((2 * k - 1) + nonRootSubtreeWeight t : ℕ) : ℝ≥0∞) +
          4 * (internalJoinWeight t : ℝ≥0∞) = ((2 * (2 * k + 1) * (2 * k - 1) : ℕ) : ℝ≥0∞) := by
        exact_mod_cast (by linarith : 2 * (2 * k - 1) + 2 * ((2 * k - 1) + nonRootSubtreeWeight t) +
          2 * ((2 * k - 1) + nonRootSubtreeWeight t) + 4 * internalJoinWeight t =
          2 * (2 * k + 1) * (2 * k - 1))
      rw [htk, ← hid2']; simp only [add_mul, mul_assoc],
    ← mul_assoc, catalanSignedTreePermLaw_apply]; congr 1
  have hnum_ne : ((2 * (2 * k + 1) * (2 * k - 1) : ℕ) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)).ne'
  rw [show Den = ((2 * (2 * k + 1) * (2 * k - 1) : ℕ) : ℝ≥0∞) * (catalan (k - 1) : ℝ≥0∞) from
      Nat.cast_mul _ _,
    ENNReal.mul_inv (Or.inl hnum_ne) (Or.inl (ENNReal.natCast_ne_top _)),
    mul_comm ((2 * (2 * k + 1) * (2 * k - 1) : ℕ) : ℝ≥0∞)⁻¹, mul_assoc,
    ENNReal.inv_mul_cancel hnum_ne (ENNReal.natCast_ne_top _), mul_one]

end PaperLib.ProbabilityTheory

end

