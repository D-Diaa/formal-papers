module

public import Mathlib.Algebra.Group.Conj
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.Support
public import Mathlib.InformationTheory.Hamming

import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Hamming Balls, Factorization Pairs, and Levenshtein Permutation Reconstruction

This module develops the algebraic and combinatorial foundations of sequence reconstruction for
permutations under the Hamming metric. On a finite type `α`, the Hamming distance between
permutations `σ, π : Equiv.Perm α` equals the support cardinality `(σ * π⁻¹).support.card`,
identifying closed Hamming balls `permHammingBall r σ` with right cosets of the bounded-support
set `movedLeSet r = {σ | σ.support.card ≤ r}`. Ball intersections `permHammingBall r π ∩
permHammingBall r 1` correspond bijectively via `τ ↦ (π * τ⁻¹, τ)` to bounded-support
factorization pairs `factorizationPairs r π = {(σ, τ) | σ ∈ movedLeSet r ∧ τ ∈ movedLeSet r ∧
σ * τ = π}`, whose cardinality is invariant under conjugation (`IsConj`).

On `Equiv.Perm (Fin n)`, we define the distance-`d` maximum ball intersection
`ballInterMaxAtDist n d r` and Levenshtein's sequence reconstruction parameter
`permReconstructionNumber n r`, reduce both to bounded-support conjugacy invariants, prove
Levenshtein's unique-reconstruction threshold and its sharpness for `2 ≤ n`, state the
Wang–Fu–Konstantinova conjecture (`WangFuKonstantinovaConjecture`), and compute the radius-`2`
benchmarks on `Fin 3` showing `ballInterMaxAtDist 3 2 2 = 2 < 3 = permReconstructionNumber 3 2`.

## Main declarations

* `PaperLib.InformationTheory.Coding.hammingDist_perm_eq_card_support_mul_inv`,
  `PaperLib.InformationTheory.Coding.hammingDist_perm_mul_right`,
  `PaperLib.InformationTheory.Coding.hammingDist_perm_one_right`,
  `PaperLib.InformationTheory.Coding.hammingDist_perm_one_left`: Hamming distance on `Perm α` as
  support cardinality and right-translation invariance.
* `PaperLib.InformationTheory.Coding.permHammingBall`,
  `PaperLib.InformationTheory.Coding.movedLeSet`: closed Hamming balls $B_r(\sigma)$ and
  bounded-support sets $T_r$, with coset translation `permHammingBall_eq_image_mul_movedLeSet`.
* `PaperLib.InformationTheory.Coding.factorizationPairs`,
  `PaperLib.InformationTheory.Coding.factorizationPairsConjEquiv`,
  `PaperLib.InformationTheory.Coding.interBallEquivFactorizationPairs`: factorization pairs
  $\Omega_r(\pi)$, conjugation equivalence, and ball-intersection equivalence.
* `PaperLib.InformationTheory.Coding.card_factorizationPairs_of_isConj`,
  `PaperLib.InformationTheory.Coding.card_inter_permHammingBall_eq_card_factorizationPairs`,
  `PaperLib.InformationTheory.Coding.card_factorizationPairs_eq_card_image_mul_inter`: conjugacy
  invariance and coset intersection formulas for $|\Omega_r(\pi)|$.
* `PaperLib.InformationTheory.Coding.ballInterMaxAtDist`,
  `PaperLib.InformationTheory.Coding.permReconstructionNumber`: maximum ball-intersection
  parameters $I(n, d, r)$ and $N(n, r)$ on `Perm (Fin n)`, together with conjugacy/support
  reductions and `ballInterMaxAtDist_two_eq_card_factorizationPairs_of_isSwap`.
* `PaperLib.InformationTheory.Coding.eq_of_permReconstructionNumber_lt_card_subset_permHammingBall`,
  `PaperLib.InformationTheory.Coding.exists_ne_and_card_inter_permHammingBall_eq`: Levenshtein's
  unique-reconstruction threshold ($N(n, r) + 1$ copies) and sharpness ($N(n, r)$ copies for
  $2 \le n$).
* `PaperLib.InformationTheory.Coding.WangFuKonstantinovaConjecture`: canonical statement of the
  Wang–Fu–Konstantinova conjecture ($N(n, r) = I(n, 2, r)$ for $5 \le r \le n$).
* `PaperLib.InformationTheory.Coding.ballInterMaxAtDist_three_two_two`,
  `PaperLib.InformationTheory.Coding.ballInterMaxAtDist_three_three_two`,
  `PaperLib.InformationTheory.Coding.permReconstructionNumber_three_two`,
  `PaperLib.InformationTheory.Coding.card_factorizationPairs_one_fin_three_two`: exact radius-`2`
  benchmarks on $\mathfrak{S}_3$.
-/

public section

namespace PaperLib.InformationTheory.Coding

open Equiv Equiv.Perm

section Fintype

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ### Hamming distance and support cardinality on `Perm α` -/

/-- On a finite type `α`, the Hamming distance between permutations `σ` and `π` equals the
cardinality of the support of `σ * π⁻¹`. -/
theorem hammingDist_perm_eq_card_support_mul_inv (σ π : Perm α) :
    hammingDist ⇑σ ⇑π = (σ * π⁻¹).support.card := by
  rw [hammingDist]
  refine Finset.card_bij (fun x _ ↦ π x) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_filter] at hx
    rw [mem_support, mul_apply, Perm.inv_def, symm_apply_apply]
    exact hx.2
  · intro x₁ _ x₂ _ h
    exact π.injective h
  · intro y hy
    refine ⟨π⁻¹ y, ?_, by simp⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [Perm.inv_def, apply_symm_apply]
    exact mem_support.mp hy

/-- Right-multiplying two permutations by `τ` preserves their Hamming distance. -/
theorem hammingDist_perm_mul_right (σ π τ : Perm α) :
    hammingDist ⇑(σ * τ) ⇑(π * τ) = hammingDist ⇑σ ⇑π := by
  rw [hammingDist_perm_eq_card_support_mul_inv, hammingDist_perm_eq_card_support_mul_inv]
  congr 2
  group

/-- The Hamming distance from a permutation `σ` to `1` equals `σ.support.card`. -/
theorem hammingDist_perm_one_right (σ : Perm α) :
    hammingDist ⇑σ ⇑(1 : Perm α) = σ.support.card := by
  rw [hammingDist_perm_eq_card_support_mul_inv, inv_one, mul_one]

/-- The Hamming distance from `1` to a permutation `σ` equals `σ.support.card`. -/
theorem hammingDist_perm_one_left (σ : Perm α) :
    hammingDist ⇑(1 : Perm α) ⇑σ = σ.support.card := by
  rw [hammingDist_comm, hammingDist_perm_one_right]

/-! ### Closed Hamming balls and bounded-support sets -/

/-- The closed Hamming ball $B_r(\sigma) = \{\pi \in \mathfrak{S}_\alpha \mid
d_{\mathrm{H}}(\sigma, \pi) \le r\}$ of radius `r` centered at `σ : Perm α`. -/
@[expose]
def permHammingBall (r : ℕ) (σ : Perm α) : Finset (Perm α) :=
  {π : Perm α | hammingDist ⇑σ ⇑π ≤ r}

/-- Unfolding equation for `permHammingBall`. -/
theorem permHammingBall_def (r : ℕ) (σ : Perm α) :
    permHammingBall r σ = ({π : Perm α | hammingDist ⇑σ ⇑π ≤ r} : Finset (Perm α)) := rfl

@[simp, grind =]
theorem mem_permHammingBall {r : ℕ} {σ π : Perm α} :
    π ∈ permHammingBall r σ ↔ hammingDist ⇑σ ⇑π ≤ r := by
  simp [permHammingBall_def]

/-- Every permutation belongs to the closed Hamming ball of any radius centered at itself. -/
theorem self_mem_permHammingBall (r : ℕ) (σ : Perm α) : σ ∈ permHammingBall r σ := by
  simp

/-- The closed Hamming ball of radius `0` centered at `σ` is the singleton `{σ}`. -/
@[simp, grind =]
theorem permHammingBall_zero (σ : Perm α) : permHammingBall 0 σ = {σ} := by
  ext π
  simp [DFunLike.coe_fn_eq, eq_comm]

/-- When `Fintype.card α ≤ r`, the closed Hamming ball of radius `r` around `σ` is all of
`Perm α`. -/
theorem permHammingBall_eq_univ_of_card_le {r : ℕ} (hr : Fintype.card α ≤ r) (σ : Perm α) :
    permHammingBall r σ = Finset.univ := by
  ext π
  simp only [mem_permHammingBall, Finset.mem_univ, iff_true]
  exact hammingDist_le_card_fintype.trans hr

/-- Right-invariance of Hamming distance implies that every closed Hamming ball of radius `r` in
`Perm α` has the same cardinality as `permHammingBall r 1`. -/
theorem card_permHammingBall_eq_card_one (r : ℕ) (σ : Perm α) :
    (permHammingBall r σ).card = (permHammingBall r (1 : Perm α)).card := by
  refine Finset.card_bij (fun π _ ↦ π * σ⁻¹) ?_ ?_ ?_
  · intro π hπ
    rw [mem_permHammingBall] at hπ ⊢
    have h := hammingDist_perm_mul_right σ π σ⁻¹
    rw [mul_inv_cancel] at h
    rwa [← h] at hπ
  · intro π₁ _ π₂ _ h
    exact mul_right_cancel h
  · intro ρ hρ
    refine ⟨ρ * σ, ?_, by group⟩
    rw [mem_permHammingBall] at hρ ⊢
    have h := hammingDist_perm_mul_right 1 ρ σ
    rw [one_mul] at h
    rwa [← h] at hρ

/-- The bounded-support set $T_r = \{\sigma \in \mathfrak{S}_\alpha \mid |\mathrm{supp}(\sigma)|
\le r\}$ of permutations moving at most `r` points. -/
@[expose]
def movedLeSet (r : ℕ) : Finset (Perm α) :=
  {σ : Perm α | σ.support.card ≤ r}

/-- Unfolding equation for `movedLeSet`. -/
theorem movedLeSet_def (r : ℕ) :
    movedLeSet (α := α) r = ({σ : Perm α | σ.support.card ≤ r} : Finset (Perm α)) := rfl

@[simp, grind =]
theorem mem_movedLeSet {r : ℕ} {σ : Perm α} :
    σ ∈ movedLeSet r ↔ σ.support.card ≤ r := by
  simp [movedLeSet_def]

/-- The identity permutation moves zero points and hence belongs to `movedLeSet r` for every `r`. -/
theorem one_mem_movedLeSet (r : ℕ) : (1 : Perm α) ∈ movedLeSet r := by
  simp

/-- Inversion preserves membership in `movedLeSet r`. -/
@[grind =]
theorem inv_mem_movedLeSet_iff {r : ℕ} {σ : Perm α} :
    σ⁻¹ ∈ movedLeSet r ↔ σ ∈ movedLeSet r := by
  simp

/-- Conjugating `σ` by `δ` via `δ * σ * δ⁻¹` preserves membership in `movedLeSet r`. -/
@[grind =]
theorem conj_mem_movedLeSet_iff {r : ℕ} (δ σ : Perm α) :
    δ * σ * δ⁻¹ ∈ movedLeSet r ↔ σ ∈ movedLeSet r := by
  simp

/-- Right-group-action conjugation `δ⁻¹ * σ * δ` preserves membership in `movedLeSet r`. -/
@[grind =]
theorem inv_mul_mul_mem_movedLeSet_iff {r : ℕ} (δ σ : Perm α) :
    δ⁻¹ * σ * δ ∈ movedLeSet r ↔ σ ∈ movedLeSet r := by
  simpa using conj_mem_movedLeSet_iff (r := r) δ⁻¹ σ

/-- The closed Hamming ball of radius `r` centered at `1` equals `movedLeSet r`. -/
@[simp, grind =]
theorem permHammingBall_one_eq_movedLeSet (r : ℕ) :
    permHammingBall r (1 : Perm α) = movedLeSet r := by
  ext σ
  rw [mem_permHammingBall, hammingDist_perm_one_left, mem_movedLeSet]

/-- Every closed Hamming ball `permHammingBall r σ` is the right translate of `movedLeSet r` by
`σ`. -/
theorem permHammingBall_eq_image_mul_movedLeSet (r : ℕ) (σ : Perm α) :
    permHammingBall r σ = (movedLeSet r).image (· * σ) := by
  ext π
  simp only [mem_permHammingBall, Finset.mem_image, mem_movedLeSet]
  constructor
  · intro hπ
    refine ⟨π * σ⁻¹, ?_, inv_mul_cancel_right π σ⟩
    rwa [hammingDist_comm, hammingDist_perm_eq_card_support_mul_inv] at hπ
  · rintro ⟨ρ, hρ, rfl⟩
    rw [hammingDist_comm, hammingDist_perm_eq_card_support_mul_inv, mul_inv_cancel_right]
    exact hρ

/-! ### Bounded-support factorization pairs and canonical bijections -/

/-- The finset $\Omega_r(\pi) = \{(\sigma, \tau) \in T_r \times T_r \mid \sigma \tau = \pi\}$ of
pairs of permutations moving at most `r` points whose product equals `π`. -/
@[expose]
def factorizationPairs (r : ℕ) (π : Perm α) : Finset (Perm α × Perm α) :=
  {p : Perm α × Perm α | p.1 ∈ movedLeSet r ∧ p.2 ∈ movedLeSet r ∧ p.1 * p.2 = π}

/-- Unfolding equation for `factorizationPairs`. -/
theorem factorizationPairs_def (r : ℕ) (π : Perm α) :
    factorizationPairs r π =
      ({p : Perm α × Perm α | p.1 ∈ movedLeSet r ∧ p.2 ∈ movedLeSet r ∧ p.1 * p.2 = π} :
        Finset (Perm α × Perm α)) := rfl

@[simp, grind =]
theorem mem_factorizationPairs {r : ℕ} {π : Perm α} {p : Perm α × Perm α} :
    p ∈ factorizationPairs r π ↔ p.1 ∈ movedLeSet r ∧ p.2 ∈ movedLeSet r ∧ p.1 * p.2 = π := by
  rw [factorizationPairs_def, Finset.mem_filter]
  simp

/-- If `π` moves strictly more than `2 * r` points, then `π` admits no factorization into two
permutations each moving at most `r` points. -/
theorem factorizationPairs_eq_empty_of_two_mul_lt {r : ℕ} {π : Perm α}
    (h : 2 * r < π.support.card) :
    factorizationPairs r π = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro ⟨τ₁, τ₂⟩ hp
  rw [mem_factorizationPairs, mem_movedLeSet, mem_movedLeSet] at hp
  dsimp only at hp
  rcases hp with ⟨h₁, h₂, rfl⟩
  have hsub : (τ₁ * τ₂).support.card ≤ τ₁.support.card + τ₂.support.card :=
    (Finset.card_le_card (support_mul_le τ₁ τ₂)).trans (Finset.card_union_le _ _)
  omega

/-- Simultaneous conjugation `(τ₁, τ₂) ↦ (σ⁻¹ * τ₁ * σ, σ⁻¹ * τ₂ * σ)` defines an equivalence
between `factorizationPairs r π` and `factorizationPairs r (σ⁻¹ * π * σ)`. -/
@[expose]
def factorizationPairsConjEquiv (r : ℕ) (π σ : Perm α) :
    factorizationPairs r π ≃ factorizationPairs r (σ⁻¹ * π * σ) where
  toFun p := ⟨(σ⁻¹ * p.1.1 * σ, σ⁻¹ * p.1.2 * σ), by
    rcases p with ⟨⟨τ₁, τ₂⟩, hp⟩
    rcases mem_factorizationPairs.mp hp with ⟨h₁, h₂, hmul⟩
    refine mem_factorizationPairs.mpr ⟨?_, ?_, ?_⟩
    · exact (inv_mul_mul_mem_movedLeSet_iff σ τ₁).mpr h₁
    · exact (inv_mul_mul_mem_movedLeSet_iff σ τ₂).mpr h₂
    · dsimp only
      calc
        (σ⁻¹ * τ₁ * σ) * (σ⁻¹ * τ₂ * σ) = σ⁻¹ * (τ₁ * τ₂) * σ := by group
        _ = σ⁻¹ * π * σ := by rw [hmul]⟩
  invFun p := ⟨(σ * p.1.1 * σ⁻¹, σ * p.1.2 * σ⁻¹), by
    rcases p with ⟨⟨τ₁, τ₂⟩, hp⟩
    rcases mem_factorizationPairs.mp hp with ⟨h₁, h₂, hmul⟩
    refine mem_factorizationPairs.mpr ⟨?_, ?_, ?_⟩
    · exact (conj_mem_movedLeSet_iff σ τ₁).mpr h₁
    · exact (conj_mem_movedLeSet_iff σ τ₂).mpr h₂
    · dsimp only
      calc
        (σ * τ₁ * σ⁻¹) * (σ * τ₂ * σ⁻¹) = σ * (τ₁ * τ₂) * σ⁻¹ := by group
        _ = σ * (σ⁻¹ * π * σ) * σ⁻¹ := by rw [hmul]
        _ = π := by group⟩
  left_inv p := by
    ext <;> group
  right_inv p := by
    ext <;> group

@[simp]
theorem factorizationPairsConjEquiv_apply (r : ℕ) (π σ : Perm α)
    (p : factorizationPairs r π) :
    (factorizationPairsConjEquiv r π σ p : Perm α × Perm α) =
      (σ⁻¹ * p.1.1 * σ, σ⁻¹ * p.1.2 * σ) := rfl

@[simp]
theorem factorizationPairsConjEquiv_symm_apply (r : ℕ) (π σ : Perm α)
    (p : factorizationPairs r (σ⁻¹ * π * σ)) :
    ((factorizationPairsConjEquiv r π σ).symm p : Perm α × Perm α) =
      (σ * p.1.1 * σ⁻¹, σ * p.1.2 * σ⁻¹) := rfl

/-- The canonical bijection `τ ↦ (π * τ⁻¹, τ)` from the Hamming ball intersection
`permHammingBall r π ∩ permHammingBall r 1` onto `factorizationPairs r π`. -/
@[expose]
def interBallEquivFactorizationPairs (r : ℕ) (π : Perm α) :
    (permHammingBall r π ∩ permHammingBall r 1 : Finset (Perm α)) ≃ factorizationPairs r π where
  toFun τ := ⟨(π * τ.1⁻¹, τ.1), by
    rcases τ with ⟨τ, hτ⟩
    rcases Finset.mem_inter.mp hτ with ⟨hπ, h1⟩
    rw [mem_permHammingBall, hammingDist_perm_eq_card_support_mul_inv] at hπ
    rw [mem_permHammingBall, hammingDist_perm_one_left] at h1
    exact mem_factorizationPairs.mpr ⟨mem_movedLeSet.mpr hπ, mem_movedLeSet.mpr h1,
      inv_mul_cancel_right π τ⟩⟩
  invFun p := ⟨p.1.2, by
    rcases p with ⟨⟨τ₁, τ₂⟩, hp⟩
    rcases mem_factorizationPairs.mp hp with ⟨h₁, h₂, hmul⟩
    dsimp only at h₁ h₂ hmul ⊢
    refine Finset.mem_inter.mpr ⟨?_, ?_⟩
    · rw [mem_permHammingBall, hammingDist_perm_eq_card_support_mul_inv, ← hmul,
        mul_inv_cancel_right]
      exact mem_movedLeSet.mp h₁
    · rw [mem_permHammingBall, hammingDist_perm_one_left]
      exact mem_movedLeSet.mp h₂⟩
  left_inv τ := by
    ext
    rfl
  right_inv p := by
    rcases p with ⟨⟨τ₁, τ₂⟩, hp⟩
    rcases mem_factorizationPairs.mp hp with ⟨-, -, hmul⟩
    dsimp only at hmul
    apply Subtype.ext
    apply Prod.ext
    · dsimp only
      rw [← hmul, mul_inv_cancel_right]
    · rfl

@[simp]
theorem interBallEquivFactorizationPairs_apply (r : ℕ) (π : Perm α)
    (τ : (permHammingBall r π ∩ permHammingBall r 1 : Finset (Perm α))) :
    (interBallEquivFactorizationPairs r π τ : Perm α × Perm α) = (π * τ.1⁻¹, τ.1) := rfl

@[simp]
theorem interBallEquivFactorizationPairs_symm_apply (r : ℕ) (π : Perm α)
    (p : factorizationPairs r π) :
    ((interBallEquivFactorizationPairs r π).symm p : Perm α) = p.1.2 := rfl

/-! ### Cardinality identities for factorization pairs and ball intersections -/

/-- Conjugating `π` by `σ` leaves the number of radius-`r` factorization pairs unchanged. -/
theorem card_factorizationPairs_conj (r : ℕ) (π σ : Perm α) :
    (factorizationPairs r (σ⁻¹ * π * σ)).card = (factorizationPairs r π).card := by
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  exact (Fintype.card_congr (factorizationPairsConjEquiv r π σ)).symm

/-- Conjugate permutations have the same number of radius-`r` factorization pairs. -/
theorem card_factorizationPairs_of_isConj {r : ℕ} {π₁ π₂ : Perm α} (h : IsConj π₁ π₂) :
    (factorizationPairs r π₁).card = (factorizationPairs r π₂).card := by
  obtain ⟨c, hc⟩ := isConj_iff.mp h
  have hceq : c * π₁ * c⁻¹ = π₂ := by simpa using hc
  rw [← hceq]
  simpa using (card_factorizationPairs_conj r π₁ c⁻¹).symm

/-- The number of radius-`r` factorization pairs of `π` equals the cardinality of the ball
intersection `permHammingBall r π ∩ permHammingBall r 1`. -/
theorem card_factorizationPairs_eq_card_inter_permHammingBall (r : ℕ) (π : Perm α) :
    (factorizationPairs r π).card = (permHammingBall r π ∩ permHammingBall r 1).card := by
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  exact (Fintype.card_congr (interBallEquivFactorizationPairs r π)).symm

/-- Right-translating by `τ⁻¹` identifies `|B_r(π) ∩ B_r(τ)|` with `|Ω_r(π * τ⁻¹)|`. -/
theorem card_inter_permHammingBall_eq_card_factorizationPairs (r : ℕ) (π τ : Perm α) :
    (permHammingBall r π ∩ permHammingBall r τ).card =
      (factorizationPairs r (π * τ⁻¹)).card := by
  rw [card_factorizationPairs_eq_card_inter_permHammingBall]
  refine Finset.card_bij (fun ρ _ ↦ ρ * τ⁻¹) ?_ ?_ ?_
  · intro ρ hρ
    rcases Finset.mem_inter.mp hρ with ⟨hπ, hτ⟩
    refine Finset.mem_inter.mpr ⟨?_, ?_⟩
    · rw [mem_permHammingBall] at hπ ⊢
      have h := hammingDist_perm_mul_right π ρ τ⁻¹
      rwa [← h] at hπ
    · rw [mem_permHammingBall] at hτ ⊢
      have h := hammingDist_perm_mul_right τ ρ τ⁻¹
      rw [mul_inv_cancel] at h
      rwa [← h] at hτ
  · intro ρ₁ _ ρ₂ _ h
    exact mul_right_cancel h
  · intro η hη
    rcases Finset.mem_inter.mp hη with ⟨hπ, h1⟩
    refine ⟨η * τ, Finset.mem_inter.mpr ⟨?_, ?_⟩, by group⟩
    · rw [mem_permHammingBall] at hπ ⊢
      have h := hammingDist_perm_mul_right (π * τ⁻¹) η τ
      rw [inv_mul_cancel_right] at h
      rwa [← h] at hπ
    · rw [mem_permHammingBall] at h1 ⊢
      have h := hammingDist_perm_mul_right 1 η τ
      rw [one_mul] at h
      rwa [← h] at h1

/-- The number of radius-`r` factorization pairs of `π` equals `|(T_r * π) ∩ T_r|`. -/
theorem card_factorizationPairs_eq_card_image_mul_inter (r : ℕ) (π : Perm α) :
    (factorizationPairs r π).card =
      ((movedLeSet r).image (· * π) ∩ movedLeSet r).card := by
  rw [← permHammingBall_eq_image_mul_movedLeSet, ← permHammingBall_one_eq_movedLeSet,
    ← card_factorizationPairs_eq_card_inter_permHammingBall]

/-- At the identity permutation, `|Ω_r(1)| = |T_r|`. -/
@[simp, grind =]
theorem card_factorizationPairs_one (r : ℕ) :
    (factorizationPairs r (1 : Perm α)).card = (movedLeSet (α := α) r).card := by
  rw [card_factorizationPairs_eq_card_inter_permHammingBall, Finset.inter_self,
    permHammingBall_one_eq_movedLeSet]

end Fintype

/-! ### Maximum ball intersections and Levenshtein sequence reconstruction on `Perm (Fin n)` -/

section Fin

/-- The maximum intersection size $I(n, d, r)$ of two radius-`r` Hamming balls in `Perm (Fin n)`
whose centers lie at exact Hamming distance `d` (equal to `0` when no pair of permutations lies at
Hamming distance `d`). -/
@[expose]
def ballInterMaxAtDist (n d r : ℕ) : ℕ :=
  ({p : Perm (Fin n) × Perm (Fin n) | hammingDist ⇑p.1 ⇑p.2 = d} : Finset _).sup fun p ↦
    (permHammingBall r p.1 ∩ permHammingBall r p.2).card

/-- Unfolding equation for `ballInterMaxAtDist`. -/
theorem ballInterMaxAtDist_def (n d r : ℕ) :
    ballInterMaxAtDist n d r =
      ({p : Perm (Fin n) × Perm (Fin n) | hammingDist ⇑p.1 ⇑p.2 = d} : Finset _).sup fun p ↦
        (permHammingBall r p.1 ∩ permHammingBall r p.2).card := rfl

/-- Any two permutations `π, τ : Perm (Fin n)` at Hamming distance `d` have radius-`r` ball
intersection bounded above by `ballInterMaxAtDist n d r`. -/
theorem card_inter_permHammingBall_le_ballInterMaxAtDist {n d r : ℕ} {π τ : Perm (Fin n)}
    (hd : hammingDist ⇑π ⇑τ = d) :
    (permHammingBall r π ∩ permHammingBall r τ).card ≤ ballInterMaxAtDist n d r := by
  rw [ballInterMaxAtDist_def]
  exact Finset.le_sup (f := fun p : Perm (Fin n) × Perm (Fin n) ↦
    (permHammingBall r p.1 ∩ permHammingBall r p.2).card) (b := (π, τ)) (by simp [hd])

/-- By right-translation invariance, `ballInterMaxAtDist n d r` equals the supremum of
`|(factorizationPairs r σ)|` over all permutations `σ : Perm (Fin n)` moving `d` points. -/
theorem ballInterMaxAtDist_eq_sup_support_card (n d r : ℕ) :
    ballInterMaxAtDist n d r =
      ({σ : Perm (Fin n) | σ.support.card = d} : Finset _).sup fun σ ↦
        (factorizationPairs r σ).card := by
  rw [ballInterMaxAtDist_def]
  apply le_antisymm
  · refine Finset.sup_le fun p hp ↦ ?_
    rw [Finset.mem_filter] at hp
    rw [card_inter_permHammingBall_eq_card_factorizationPairs]
    refine Finset.le_sup (f := fun σ : Perm (Fin n) ↦ (factorizationPairs r σ).card) ?_
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by rw [← hammingDist_perm_eq_card_support_mul_inv, hp.2]⟩
  · refine Finset.sup_le fun σ hσ ↦ ?_
    rw [Finset.mem_filter] at hσ
    rw [card_factorizationPairs_eq_card_inter_permHammingBall]
    refine Finset.le_sup (f := fun p : Perm (Fin n) × Perm (Fin n) ↦
      (permHammingBall r p.1 ∩ permHammingBall r p.2).card) (b := (σ, 1)) ?_
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by rw [hammingDist_perm_one_right, hσ.2]⟩

/-- Whenever `2 * r < d`, two Hamming balls of radius `r` around centers at distance `d` are
disjoint, so `ballInterMaxAtDist n d r = 0`. -/
theorem ballInterMaxAtDist_eq_zero_of_two_mul_lt {n d r : ℕ} (h : 2 * r < d) :
    ballInterMaxAtDist n d r = 0 := by
  rw [ballInterMaxAtDist_eq_sup_support_card]
  refine le_antisymm (Finset.sup_le fun σ hσ ↦ ?_) (Nat.zero_le _)
  rw [Finset.mem_filter] at hσ
  rw [factorizationPairs_eq_empty_of_two_mul_lt (by omega), Finset.card_empty]

/-- Because all transpositions in `Perm (Fin n)` form a single conjugacy class equal to the set of
permutations moving `2` points, `I(n, 2, r) = |Ω_r(τ)|` for any transposition `τ`. -/
theorem ballInterMaxAtDist_two_eq_card_factorizationPairs_of_isSwap {n r : ℕ} {τ : Perm (Fin n)}
    (hτ : τ.IsSwap) :
    ballInterMaxAtDist n 2 r = (factorizationPairs r τ).card := by
  rw [ballInterMaxAtDist_eq_sup_support_card]
  apply le_antisymm
  · refine Finset.sup_le fun σ hσ ↦ ?_
    rw [Finset.mem_filter] at hσ
    have hσswap : σ.IsSwap := card_support_eq_two.mp hσ.2
    have hconj : IsConj σ τ := by
      rcases hσswap with ⟨x₁, y₁, hne₁, rfl⟩
      rcases hτ with ⟨x₂, y₂, hne₂, rfl⟩
      exact isConj_iff_cycleType_eq.mpr
        (by rw [(isCycle_swap hne₁).cycleType, (isCycle_swap hne₂).cycleType,
          card_support_swap hne₁, card_support_swap hne₂])
    rw [card_factorizationPairs_of_isConj (r := r) hconj]
  · refine Finset.le_sup (f := fun σ : Perm (Fin n) ↦ (factorizationPairs r σ).card) ?_
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, card_support_eq_two.mpr hτ⟩

/-- Levenshtein's sequence reconstruction parameter $N(n, r)$ on `Perm (Fin n)`, defined as the
maximum cardinality of `permHammingBall r π ∩ permHammingBall r τ` over all pairs of distinct
permutations `π ≠ τ` in `Perm (Fin n)` (`0` when `n ≤ 1`). -/
@[expose]
def permReconstructionNumber (n r : ℕ) : ℕ :=
  ({p : Perm (Fin n) × Perm (Fin n) | p.1 ≠ p.2} : Finset _).sup fun p ↦
    (permHammingBall r p.1 ∩ permHammingBall r p.2).card

/-- Unfolding equation for `permReconstructionNumber`. -/
theorem permReconstructionNumber_def (n r : ℕ) :
    permReconstructionNumber n r =
      ({p : Perm (Fin n) × Perm (Fin n) | p.1 ≠ p.2} : Finset _).sup fun p ↦
        (permHammingBall r p.1 ∩ permHammingBall r p.2).card := rfl

/-- Any two distinct permutations have Hamming distance at least `2`, so `permReconstructionNumber`
equals the supremum over pairs with `2 ≤ hammingDist ⇑p.1 ⇑p.2`. -/
theorem permReconstructionNumber_eq_sup_two_le_hammingDist (n r : ℕ) :
    permReconstructionNumber n r =
      ({p : Perm (Fin n) × Perm (Fin n) | 2 ≤ hammingDist ⇑p.1 ⇑p.2} : Finset _).sup fun p ↦
        (permHammingBall r p.1 ∩ permHammingBall r p.2).card := by
  rw [permReconstructionNumber_def]
  congr 1
  ext ⟨π, τ⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hne
    rw [hammingDist_perm_eq_card_support_mul_inv]
    exact two_le_card_support_of_ne_one (fun h ↦ hne (mul_inv_eq_one.mp h))
  · intro h2 hEq
    subst hEq
    simp at h2

/-- Partitioning distinct pairs by their Hamming distance `d ∈ [2, n]` expresses
`permReconstructionNumber n r` as the supremum of `ballInterMaxAtDist n d r` over `2 ≤ d ≤ n`. -/
theorem permReconstructionNumber_eq_sup_ballInterMaxAtDist (n r : ℕ) :
    permReconstructionNumber n r = (Finset.Icc 2 n).sup fun d ↦ ballInterMaxAtDist n d r := by
  rw [permReconstructionNumber_eq_sup_two_le_hammingDist]
  apply le_antisymm
  · refine Finset.sup_le fun p hp ↦ ?_
    rw [Finset.mem_filter] at hp
    have hd_le : hammingDist ⇑p.1 ⇑p.2 ≤ n := by
      simpa using (hammingDist_le_card_fintype (x := ⇑p.1) (y := ⇑p.2))
    refine (card_inter_permHammingBall_le_ballInterMaxAtDist rfl).trans ?_
    exact Finset.le_sup (f := fun d ↦ ballInterMaxAtDist n d r)
      (Finset.mem_Icc.mpr ⟨hp.2, hd_le⟩)
  · refine Finset.sup_le fun d hd ↦ ?_
    rw [Finset.mem_Icc] at hd
    rw [ballInterMaxAtDist_def]
    refine Finset.sup_le fun p hp ↦ ?_
    rw [Finset.mem_filter] at hp
    refine Finset.le_sup (f := fun p : Perm (Fin n) × Perm (Fin n) ↦
      (permHammingBall r p.1 ∩ permHammingBall r p.2).card) ?_
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by omega⟩

/-- Reducing by right translation and discarding empty factorizations (`2 * r < σ.support.card`)
expresses `permReconstructionNumber n r` as the supremum of `|(factorizationPairs r σ)|` over
nontrivial permutations `σ ≠ 1` moving at most `2 * r` points. -/
theorem permReconstructionNumber_eq_sup_ne_one_factorizationPairs (n r : ℕ) :
    permReconstructionNumber n r =
      ({σ : Perm (Fin n) | σ ≠ 1 ∧ σ.support.card ≤ 2 * r} : Finset _).sup fun σ ↦
        (factorizationPairs r σ).card := by
  rw [permReconstructionNumber_def]
  apply le_antisymm
  · refine Finset.sup_le fun p hp ↦ ?_
    rw [Finset.mem_filter] at hp
    rw [card_inter_permHammingBall_eq_card_factorizationPairs]
    by_cases hle : (p.1 * p.2⁻¹).support.card ≤ 2 * r
    · refine Finset.le_sup (f := fun σ : Perm (Fin n) ↦ (factorizationPairs r σ).card) ?_
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, fun h ↦ hp.2 (mul_inv_eq_one.mp h), hle⟩
    · rw [factorizationPairs_eq_empty_of_two_mul_lt (by omega), Finset.card_empty]
      exact Nat.zero_le _
  · refine Finset.sup_le fun σ hσ ↦ ?_
    rw [Finset.mem_filter] at hσ
    rw [card_factorizationPairs_eq_card_inter_permHammingBall]
    refine Finset.le_sup (f := fun p : Perm (Fin n) × Perm (Fin n) ↦
      (permHammingBall r p.1 ∩ permHammingBall r p.2).card) (b := (σ, 1)) ?_
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hσ.2.1⟩

/-- When `2 ≤ n` and `n ≤ r`, every radius-`r` Hamming ball covers `Perm (Fin n)` and distinct
permutations exist, so `permReconstructionNumber n r = n!`. -/
theorem permReconstructionNumber_eq_factorial_of_le {n r : ℕ} (hn : 2 ≤ n) (hr : n ≤ r) :
    permReconstructionNumber n r = n.factorial := by
  have hr' : Fintype.card (Fin n) ≤ r := by simpa using hr
  rw [permReconstructionNumber_def]
  apply le_antisymm
  · refine Finset.sup_le fun p _ ↦ ?_
    calc (permHammingBall r p.1 ∩ permHammingBall r p.2).card
        ≤ (Finset.univ : Finset (Perm (Fin n))).card := Finset.card_le_univ _
      _ = n.factorial := by rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  · let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    have hne_idx : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
    have hswap_ne : Equiv.swap i₀ i₁ ≠ (1 : Perm (Fin n)) := by
      intro h
      have h0 := Perm.ext_iff.mp h i₀
      rw [swap_apply_left, one_apply] at h0
      exact hne_idx h0.symm
    have hmem : (Equiv.swap i₀ i₁, (1 : Perm (Fin n))) ∈
        ({p : Perm (Fin n) × Perm (Fin n) | p.1 ≠ p.2} : Finset _) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hswap_ne⟩
    have hle_sup := Finset.le_sup (f := fun p : Perm (Fin n) × Perm (Fin n) ↦
      (permHammingBall r p.1 ∩ permHammingBall r p.2).card) hmem
    dsimp only at hle_sup
    have hcard :
        (permHammingBall r (Equiv.swap i₀ i₁) ∩ permHammingBall r (1 : Perm (Fin n))).card =
          n.factorial := by
      rw [permHammingBall_eq_univ_of_card_le hr', permHammingBall_eq_univ_of_card_le hr',
        Finset.inter_self, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    omega

/-- For `2 ≤ n`, the full-error reconstruction number `N(n, n)` equals `n!`. -/
theorem permReconstructionNumber_self {n : ℕ} (hn : 2 ≤ n) :
    permReconstructionNumber n n = n.factorial :=
  permReconstructionNumber_eq_factorial_of_le hn le_rfl

/-! ### Levenshtein unique-reconstruction threshold and sharpness -/

/-- Any pair of distinct permutations `π ≠ τ` in `Perm (Fin n)` has radius-`r` Hamming ball
intersection of size at most `permReconstructionNumber n r`. -/
theorem card_inter_permHammingBall_le_permReconstructionNumber {n r : ℕ} {π τ : Perm (Fin n)}
    (hne : π ≠ τ) :
    (permHammingBall r π ∩ permHammingBall r τ).card ≤ permReconstructionNumber n r := by
  rw [permReconstructionNumber_def]
  have hmem : (π, τ) ∈ ({p : Perm (Fin n) × Perm (Fin n) | p.1 ≠ p.2} : Finset _) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
  have hle := Finset.le_sup (f := fun p : Perm (Fin n) × Perm (Fin n) ↦
    (permHammingBall r p.1 ∩ permHammingBall r p.2).card) hmem
  exact hle

/-- **Levenshtein's unique-reconstruction theorem**: if a set `Y` of strictly more than
`permReconstructionNumber n r` distinct received permutations is contained in both
`permHammingBall r π` and `permHammingBall r τ`, then `π = τ`. -/
theorem eq_of_permReconstructionNumber_lt_card_subset_permHammingBall {n r : ℕ}
    {π τ : Perm (Fin n)} {Y : Finset (Perm (Fin n))}
    (hπ : Y ⊆ permHammingBall r π) (hτ : Y ⊆ permHammingBall r τ)
    (hY : permReconstructionNumber n r < Y.card) :
    π = τ := by
  by_contra hne
  have hle₁ : Y.card ≤ (permHammingBall r π ∩ permHammingBall r τ).card :=
    Finset.card_le_card (Finset.subset_inter hπ hτ)
  have hle₂ := card_inter_permHammingBall_le_permReconstructionNumber (r := r) hne
  omega

/-- **Sharpness of Levenshtein's threshold**: for `2 ≤ n` and any error radius `r`, there exist
distinct permutations `π ≠ τ` in `Perm (Fin n)` whose radius-`r` Hamming balls intersect in
exactly `permReconstructionNumber n r` permutations. -/
theorem exists_ne_and_card_inter_permHammingBall_eq {n : ℕ} (hn : 2 ≤ n) (r : ℕ) :
    ∃ π τ : Perm (Fin n),
      π ≠ τ ∧ (permHammingBall r π ∩ permHammingBall r τ).card = permReconstructionNumber n r := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hne_idx : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have hswap_ne : Equiv.swap i₀ i₁ ≠ (1 : Perm (Fin n)) := by
    intro h
    have h0 := Perm.ext_iff.mp h i₀
    rw [swap_apply_left, one_apply] at h0
    exact hne_idx h0.symm
  have hs_ne : ({p : Perm (Fin n) × Perm (Fin n) | p.1 ≠ p.2} : Finset _).Nonempty :=
    ⟨(Equiv.swap i₀ i₁, 1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hswap_ne⟩⟩
  obtain ⟨p, hmem, hmax⟩ := Finset.exists_max_image
    ({p : Perm (Fin n) × Perm (Fin n) | p.1 ≠ p.2} : Finset _)
    (fun p ↦ (permHammingBall r p.1 ∩ permHammingBall r p.2).card) hs_ne
  have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hmem).2
  refine ⟨p.1, p.2, hne, le_antisymm ?_ ?_⟩
  · exact card_inter_permHammingBall_le_permReconstructionNumber hne
  · rw [permReconstructionNumber_def]
    exact Finset.sup_le fun q hq ↦ hmax q hq

/-! ### The Wang–Fu–Konstantinova conjecture and radius-2 sharpness -/

/-- The **Wang–Fu–Konstantinova conjecture** on sequence reconstruction of permutations under the
Hamming metric: for every error radius `r ≥ 5` and every length `n ≥ r`, the maximum intersection
size `permReconstructionNumber n r` of two distinct radius-`r` Hamming balls in `Perm (Fin n)` is
achieved by centers at Hamming distance `2` (`ballInterMaxAtDist n 2 r`).

Reference: X. Wang, F.-W. Fu, and E. V. Konstantinova, *The sequence reconstruction of
permutations with Hamming metric*, Des. Codes Cryptogr. **93** (2025), 11–37. -/
@[expose]
def WangFuKonstantinovaConjecture : Prop :=
  ∀ ⦃r n : ℕ⦄, 5 ≤ r → r ≤ n → permReconstructionNumber n r = ballInterMaxAtDist n 2 r

/-- Unfolding equation for `WangFuKonstantinovaConjecture`. -/
theorem wangFuKonstantinovaConjecture_def :
    WangFuKonstantinovaConjecture =
      (∀ ⦃r n : ℕ⦄, 5 ≤ r → r ≤ n → permReconstructionNumber n r = ballInterMaxAtDist n 2 r) := rfl

/-- Equivalence characterization of `WangFuKonstantinovaConjecture`. -/
@[grind =]
theorem wangFuKonstantinovaConjecture_iff :
    WangFuKonstantinovaConjecture ↔
      ∀ ⦃r n : ℕ⦄, 5 ≤ r → r ≤ n → permReconstructionNumber n r = ballInterMaxAtDist n 2 r :=
  Iff.rfl

/-- On `Perm (Fin 3)` at radius `2`, the identity has `4` factorization pairs (corresponding to
the identity and the three transpositions in `movedLeSet 2`). -/
theorem card_factorizationPairs_one_fin_three_two :
    (factorizationPairs 2 (1 : Perm (Fin 3))).card = 4 := by
  decide

/-- On `Perm (Fin 3)` at radius `2`, two Hamming balls centered at distance `2` (a transposition)
have intersection size `I(3, 2, 2) = 2`. -/
theorem ballInterMaxAtDist_three_two_two : ballInterMaxAtDist 3 2 2 = 2 := by
  decide

/-- On `Perm (Fin 3)` at radius `2`, two Hamming balls centered at distance `3` (a `3`-cycle)
have intersection size `I(3, 3, 2) = 3`. -/
theorem ballInterMaxAtDist_three_three_two : ballInterMaxAtDist 3 3 2 = 3 := by
  decide

/-- On `Perm (Fin 3)` at radius `2`, the sequence reconstruction number is `N(3, 2) = 3`
(attained by centers differing by a `3`-cycle), strictly exceeding `I(3, 2, 2) = 2` and showing
that transposition dominance fails at error radius `r = 2`. -/
theorem permReconstructionNumber_three_two : permReconstructionNumber 3 2 = 3 := by
  decide

end Fin

end PaperLib.InformationTheory.Coding
