module

public import PaperLib.Combinatorics.SetFamily.ExtremalToolkit.SunflowerErdosKoRadoBollobas
public import PaperLib.Combinatorics.SetFamily.LinearAlgebra
public import PaperLib.Geometry.Convex.BorsukCovering.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extremal Set Theory Toolkit: Fisher, Ray-Chaudhuri–Wilson, and Frankl–Wilson Bounds

Linear-algebra bounds for intersecting set families on `Finset` and `EuclideanSpace` carriers:

1. `IsLIntersecting` and `IsModLIntersecting` predicates bridging to `SetFamily.LinearAlgebra`.
2. **Majumdar–Babai Nonuniform Fisher's Inequality** (`nonuniform_fisher_card_le`) and Majumdar star
   attainment (`nonuniform_fisher_star_attains`).
3. **Nonuniform Ray-Chaudhuri–Wilson and Modular Frankl–Wilson Bounds**
   (`rayChaudhuri_wilson_nonuniform_le`, `frankl_wilson_modular_nonuniform_le`).
4. **Characteristic-Free Ballot-Basis Dimension Bound**
   (`finrank_sliceMultilinearSubmodule_le_choose`) for degree-`≤ s` multilinear functions on
   the `k`-slice over any field `K`.
5. **Uniform Ray-Chaudhuri–Wilson and Prime-Modular Frankl–Wilson Theorems**
   (`rayChaudhuri_wilson_uniform_le`, `frankl_wilson_modular_uniform_le`,
   `frankl_wilson_prime_uniform_le`).
6. **Frankl–Wilson Coloring Bound & Kahn–Kalai Counterexample to Borsuk's Conjecture**
   (`frankl_wilson_forbidden_inter_coloring_bound`, `borsuk_kahn_kalai_constructive_witness`).
-/

public section

namespace Finset.ExtremalSetToolkit

/-! ### Section 1: `L`-Intersecting and Modular `L`-Intersecting Predicates -/

/-- A finite family `ℱ` of finite sets is *`L`-intersecting* if `#(A ∩ B) ∈ L` for every pair of
distinct members `A, B ∈ ℱ`. -/
def IsLIntersecting {α : Type*} [DecidableEq α]
    (L : Finset ℕ) (ℱ : Finset (Finset α)) : Prop :=
  ∀ ⦃A⦄, A ∈ ℱ → ∀ ⦃B⦄, B ∈ ℱ → A ≠ B → #(A ∩ B) ∈ L

/-- Definitional unfolding of `IsLIntersecting`. -/
theorem isLIntersecting_def {α : Type*} [DecidableEq α] (L : Finset ℕ) (ℱ : Finset (Finset α)) :
    IsLIntersecting L ℱ = ∀ ⦃A⦄, A ∈ ℱ → ∀ ⦃B⦄, B ∈ ℱ → A ≠ B → #(A ∩ B) ∈ L := by rfl

/-- Characterization of `IsLIntersecting`. -/
theorem isLIntersecting_iff {α : Type*} [DecidableEq α] {L : Finset ℕ} {ℱ : Finset (Finset α)} :
    IsLIntersecting L ℱ ↔ ∀ ⦃A⦄, A ∈ ℱ → ∀ ⦃B⦄, B ∈ ℱ → A ≠ B → #(A ∩ B) ∈ L := by rfl

/-- Bridge between `IsLIntersecting` and `Set.IsIntersectingOf`. -/
theorem isLIntersecting_iff_set {α : Type*} [DecidableEq α]
    {L : Finset ℕ} {ℱ : Finset (Finset α)} :
    IsLIntersecting L ℱ ↔ Set.IsIntersectingOf (L : Set ℕ) (ℱ : Set (Finset α)) := by
  simp [isLIntersecting_iff, Set.isIntersectingOf_iff]

@[simp]
theorem isLIntersecting_empty {α : Type*} [DecidableEq α] (L : Finset ℕ) :
    IsLIntersecting L (∅ : Finset (Finset α)) := fun _ hA ↦ absurd hA (Finset.notMem_empty _)

@[simp]
theorem isLIntersecting_singleton {α : Type*} [DecidableEq α] (L : Finset ℕ) (A : Finset α) :
    IsLIntersecting L ({A} : Finset (Finset α)) := fun _ hX _ hY hne ↦
  absurd ((Finset.mem_singleton.mp hX).trans (Finset.mem_singleton.mp hY).symm) hne

theorem IsLIntersecting.subset {α : Type*} [DecidableEq α] {L : Finset ℕ}
    {ℱ 𝒢 : Finset (Finset α)} (hsub : 𝒢 ⊆ ℱ) (hℱ : IsLIntersecting L ℱ) :
    IsLIntersecting L 𝒢 := fun _ hA _ hB hne ↦ hℱ (hsub hA) (hsub hB) hne

theorem IsLIntersecting.mono {α : Type*} [DecidableEq α] {L₁ L₂ : Finset ℕ}
    {ℱ : Finset (Finset α)} (hL : L₁ ⊆ L₂) (hℱ : IsLIntersecting L₁ ℱ) :
    IsLIntersecting L₂ ℱ := fun _ hA _ hB hne ↦ hL (hℱ hA hB hne)

/-- A finite family `ℱ` of finite sets is *`L`-intersecting modulo `m`* if
`(#(A ∩ B) : ZMod m) ∈ L` for every pair of distinct members `A, B ∈ ℱ`. -/
def IsModLIntersecting {α : Type*} [DecidableEq α]
    (m : ℕ) (L : Finset (ZMod m)) (ℱ : Finset (Finset α)) : Prop :=
  ∀ ⦃A⦄, A ∈ ℱ → ∀ ⦃B⦄, B ∈ ℱ → A ≠ B → (#(A ∩ B) : ZMod m) ∈ L

/-- Definitional unfolding of `IsModLIntersecting`. -/
theorem isModLIntersecting_def {α : Type*} [DecidableEq α]
    (m : ℕ) (L : Finset (ZMod m)) (ℱ : Finset (Finset α)) :
    IsModLIntersecting m L ℱ =
      ∀ ⦃A⦄, A ∈ ℱ → ∀ ⦃B⦄, B ∈ ℱ → A ≠ B → (#(A ∩ B) : ZMod m) ∈ L := by rfl

/-- Characterization of `IsModLIntersecting`. -/
theorem isModLIntersecting_iff {α : Type*} [DecidableEq α]
    {m : ℕ} {L : Finset (ZMod m)} {ℱ : Finset (Finset α)} :
    IsModLIntersecting m L ℱ ↔
      ∀ ⦃A⦄, A ∈ ℱ → ∀ ⦃B⦄, B ∈ ℱ → A ≠ B → (#(A ∩ B) : ZMod m) ∈ L := by rfl

/-- Bridge between `IsModLIntersecting` and `Set.IsModIntersectingOf`. -/
theorem isModLIntersecting_iff_set {α : Type*} [DecidableEq α]
    {m : ℕ} {L : Finset (ZMod m)} {ℱ : Finset (Finset α)} :
    IsModLIntersecting m L ℱ ↔
      Set.IsModIntersectingOf m (L : Set (ZMod m)) (ℱ : Set (Finset α)) := by
  simp [isModLIntersecting_iff, Set.isModIntersectingOf_iff]

@[simp]
theorem isModLIntersecting_empty {α : Type*} [DecidableEq α] (m : ℕ) (L : Finset (ZMod m)) :
    IsModLIntersecting m L (∅ : Finset (Finset α)) := fun _ hA ↦ absurd hA (Finset.notMem_empty _)

@[simp]
theorem isModLIntersecting_singleton {α : Type*} [DecidableEq α]
    (m : ℕ) (L : Finset (ZMod m)) (A : Finset α) :
    IsModLIntersecting m L ({A} : Finset (Finset α)) := fun _ hX _ hY hne ↦
  absurd ((Finset.mem_singleton.mp hX).trans (Finset.mem_singleton.mp hY).symm) hne

theorem IsModLIntersecting.subset {α : Type*} [DecidableEq α] {m : ℕ} {L : Finset (ZMod m)}
    {ℱ 𝒢 : Finset (Finset α)} (hsub : 𝒢 ⊆ ℱ) (hℱ : IsModLIntersecting m L ℱ) :
    IsModLIntersecting m L 𝒢 := fun _ hA _ hB hne ↦ hℱ (hsub hA) (hsub hB) hne

theorem IsModLIntersecting.mono {α : Type*} [DecidableEq α] {m : ℕ} {L₁ L₂ : Finset (ZMod m)}
    {ℱ : Finset (Finset α)} (hL : L₁ ⊆ L₂) (hℱ : IsModLIntersecting m L₁ ℱ) :
    IsModLIntersecting m L₂ ℱ := fun _ hA _ hB hne ↦ hL (hℱ hA hB hne)

theorem IsLIntersecting.isModLIntersecting {α : Type*} [DecidableEq α] {L : Finset ℕ}
    {ℱ : Finset (Finset α)} (hℱ : IsLIntersecting L ℱ) (m : ℕ) :
    IsModLIntersecting m (L.image (Nat.cast : ℕ → ZMod m)) ℱ :=
  fun _ hA _ hB hne ↦ Finset.mem_image_of_mem _ (hℱ hA hB hne)

/-- Non-vacuity and separation witness for `IsLIntersecting` and `IsModLIntersecting` on `Fin 4`. -/
theorem exists_isLIntersecting_and_not_witness :
    ∃ ℱ 𝒢 : Finset (Finset (Fin 4)),
      #ℱ = 3 ∧ IsLIntersecting {1} ℱ ∧ IsModLIntersecting 2 {1} ℱ ∧
      #𝒢 = 4 ∧ ¬ IsLIntersecting {1} 𝒢 ∧ ¬ IsModLIntersecting 2 {1} 𝒢 := by
  let ℱ : Finset (Finset (Fin 4)) := {{0, 1}, {0, 2}, {0, 3}}
  let 𝒢 : Finset (Finset (Fin 4)) := {{0, 1}, {0, 2}, {0, 3}, {1, 2}}
  refine ⟨ℱ, 𝒢, by decide, ?_, ?_, by decide, ?_, ?_⟩
  · intro A hA B hB hne; fin_cases hA <;> fin_cases hB <;> first | exact absurd rfl hne | decide
  · intro A hA B hB hne; fin_cases hA <;> fin_cases hB <;> first | exact absurd rfl hne | decide
  · intro h; exact absurd (h (A := ({0, 3} : Finset (Fin 4))) (by decide)
      (B := ({1, 2} : Finset (Fin 4))) (by decide) (by decide)) (by decide)
  · intro h; exact absurd (h (A := ({0, 3} : Finset (Fin 4))) (by decide)
      (B := ({1, 2} : Finset (Fin 4))) (by decide) (by decide)) (by decide)

/-! ### Section 2: Majumdar–Babai Nonuniform Fisher's Inequality -/

/-- **Majumdar–Babai Nonuniform Fisher's Inequality**: if `ℱ` is a family of subsets of a nonempty
finite type `α` such that every pair of distinct sets in `ℱ` intersects in exactly `lam ≥ 1`
elements, then `#ℱ ≤ Fintype.card α`. -/
theorem nonuniform_fisher_card_le {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {lam : ℕ} (hlam : 1 ≤ lam) {ℱ : Finset (Finset α)} (hℱ : IsLIntersecting {lam} ℱ) :
    #ℱ ≤ Fintype.card α := by
  have hset : Set.IsIntersectingOf ({lam} : Set ℕ) (ℱ : Set (Finset α)) := by
    simpa [Finset.coe_singleton] using (isLIntersecting_iff_set.mp hℱ)
  exact Finset.card_le_of_isIntersectingOf_singleton hlam hset

/-- Sharpness of `nonuniform_fisher_card_le`: `majumdarStar {x₀}` attains `#ℱ = Fintype.card α`. -/
theorem nonuniform_fisher_star_attains {α : Type*} [Fintype α] [DecidableEq α] (x₀ : α) :
    let ℱ := Finset.majumdarStar ({x₀} : Finset α)
    IsLIntersecting {1} ℱ ∧ #ℱ = Fintype.card α := by
  dsimp only
  have h := Finset.isIntersectingOf_majumdarStar_singleton_and_card x₀
  exact ⟨by rw [isLIntersecting_iff_set, Finset.coe_singleton]; exact h.1, h.2⟩

/-! ### Section 3: Nonuniform Ray-Chaudhuri–Wilson & Modular Frankl–Wilson -/

/-- **Nonuniform Ray-Chaudhuri–Wilson (Babai–Frankl) Bound**: every `L`-intersecting family `ℱ` on
a finite type `α` satisfies `#ℱ ≤ ∑ i ∈ Finset.range (#L + 1), (Fintype.card α).choose i`. -/
theorem rayChaudhuri_wilson_nonuniform_le {α : Type*} [Fintype α] [DecidableEq α]
    {L : Finset ℕ} {ℱ : Finset (Finset α)} (hℱ : IsLIntersecting L ℱ) :
    #ℱ ≤ ∑ i ∈ Finset.range (#L + 1), (Fintype.card α).choose i :=
  Finset.card_le_sum_choose_of_isIntersectingOf (isLIntersecting_iff_set.mp hℱ)

/-- Sharpness of `rayChaudhuri_wilson_nonuniform_le` attained by `{A : Finset α | #A ≤ s}`. -/
theorem rayChaudhuri_wilson_nonuniform_attains {α : Type*} [Fintype α] [DecidableEq α] (s : ℕ) :
    let ℱ : Finset (Finset α) := {A : Finset α | #A ≤ s}
    IsLIntersecting (Finset.range s) ℱ ∧
      #ℱ = ∑ i ∈ Finset.range (s + 1), (Fintype.card α).choose i := by
  dsimp only
  exact ⟨by rw [isLIntersecting_iff_set]; exact Finset.isIntersectingOf_filter_card_le s,
    Finset.card_filter_card_le_eq_sum_choose s⟩

/-- **Nonuniform Modular Frankl–Wilson Theorem**: for a prime `p`, if `ℱ` is `L`-intersecting
modulo `p` and `(#A : ZMod p) ∉ L` for every `A ∈ ℱ`, then
`#ℱ ≤ ∑ i ∈ Finset.range (#L + 1), (Fintype.card α).choose i`. -/
theorem frankl_wilson_modular_nonuniform_le {α : Type*} [Fintype α] [DecidableEq α]
    {p : ℕ} [Fact p.Prime] {L : Finset (ZMod p)} {ℱ : Finset (Finset α)}
    (hℱ : IsModLIntersecting p L ℱ) (hdiag : ∀ A ∈ ℱ, (#A : ZMod p) ∉ L) :
    #ℱ ≤ ∑ i ∈ Finset.range (#L + 1), (Fintype.card α).choose i :=
  Finset.card_le_sum_choose_of_isModIntersectingOf (isModLIntersecting_iff_set.mp hℱ) hdiag

/-! ### Section 4: Characteristic-Free Ballot-Basis Dimension Bound on the `k`-Slice -/

/-- Monotonicity of `n.choose` on the lower half `[0, n / 2]`. -/
private lemma choose_le_choose_of_le_half {n a b : ℕ} (hab : a ≤ b) (h2b : 2 * b ≤ n) :
    n.choose a ≤ n.choose b := by
  induction b with
  | zero => rw [Nat.le_zero.mp hab]
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · have h1 := ih (Nat.lt_succ_iff.mp hlt) (by omega)
      have hstep := Nat.choose_succ_right_eq n b
      have hle : n.choose b * (b + 1) ≤ n.choose (b + 1) * (b + 1) := by
        rw [hstep]
        exact Nat.mul_le_mul_left _ (by omega)
      exact le_trans h1 (Nat.le_of_mul_le_mul_right hle (Nat.succ_pos b))

/-- Exact alternating binomial identity: for all `r, M, y : ℕ` with `y ≤ M` and any commutative
ring `K`,
`∑ j ∈ Finset.range (r + 1), (-1)^j * (M - j).choose (r - j) * y.choose j = (M - y).choose r`. -/
private lemma sum_alternating_choose_sub {K : Type*} [CommRing K] :
    ∀ (y r M : ℕ), y ≤ M →
      ∑ j ∈ Finset.range (r + 1),
        (-1 : K) ^ j * (((M - j).choose (r - j) : ℕ) : K) * ((y.choose j : ℕ) : K) =
      (((M - y).choose r : ℕ) : K)
  | 0, r, M, _ => by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro j _ hj0
        simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hj0)]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos r)) h
  | y + 1, 0, M, _ => by simp
  | y + 1, r + 1, M, hyM => by
      rw [Finset.sum_range_succ']
      have hsplit :
          ∑ j ∈ Finset.range (r + 1),
            (-1 : K) ^ (j + 1) * (((M - (j + 1)).choose (r + 1 - (j + 1)) : ℕ) : K) *
              (((y + 1).choose (j + 1) : ℕ) : K) =
          (∑ j ∈ Finset.range (r + 1),
            (-1 : K) ^ (j + 1) * (((M - (j + 1)).choose (r - j) : ℕ) : K) *
              ((y.choose (j + 1) : ℕ) : K)) -
          (∑ j ∈ Finset.range (r + 1),
            (-1 : K) ^ j * ((((M - 1) - j).choose (r - j) : ℕ) : K) *
              ((y.choose j : ℕ) : K)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hch : (((y + 1).choose (j + 1) : ℕ) : K) =
            (y.choose j : K) + (y.choose (j + 1) : K) := by
          rw [Nat.choose_succ_succ, Nat.cast_add]
        have h1 : r + 1 - (j + 1) = r - j := by omega
        have h2 : M - (j + 1) = (M - 1) - j := by omega
        rw [h1, h2, hch, pow_succ]; ring
      have hih1 :
          (∑ j ∈ Finset.range (r + 1),
            (-1 : K) ^ (j + 1) * (((M - (j + 1)).choose (r - j) : ℕ) : K) *
              ((y.choose (j + 1) : ℕ) : K)) +
          (-1 : K) ^ 0 * (((M - 0).choose (r + 1 - 0) : ℕ) : K) * (((y + 1).choose 0 : ℕ) : K) =
          (((M - y).choose (r + 1) : ℕ) : K) := by
        have h := sum_alternating_choose_sub (K := K) y (r + 1) M (by omega)
        rw [Finset.sum_range_succ'] at h
        convert h using 2
        · exact Finset.sum_congr rfl fun j _ ↦ by rw [show r + 1 - (j + 1) = r - j by omega]
        · simp
      have hih2 := sum_alternating_choose_sub (K := K) y r (M - 1) (by omega)
      have hpas :
          (((M - y).choose (r + 1) : ℕ) : K) =
          ((((M - 1) - y).choose r : ℕ) : K) + ((((M - 1) - y).choose (r + 1) : ℕ) : K) := by
        rw [show M - y = ((M - 1) - y) + 1 by omega, Nat.choose_succ_succ, Nat.cast_add]
      rw [hsplit, hih2, show M - (y + 1) = (M - 1) - y by omega]
      linear_combination hih1 + hpas

/-- Truncated alternating binomial identity when `y < r`. -/
private lemma sum_range_alternating_choose_sub {K : Type*} [CommRing K]
    {r M y : ℕ} (hyr : y < r) (hyM : y ≤ M) :
    ∑ j ∈ Finset.range r,
      (-1 : K) ^ j * (((M - j).choose (r - j) : ℕ) : K) * ((y.choose j : ℕ) : K) =
    (((M - y).choose r : ℕ) : K) := by
  have h := sum_alternating_choose_sub (K := K) y r M hyM
  rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt hyr] at h
  simpa using h

/-- A subset `I ⊆ Fin n` is a *ballot subset* if every prefix `{x : Fin n | x.val < t}` contains
at most `t / 2` elements of `I`, i.e. `2 * #(I.filter (fun x ↦ x.val < t)) ≤ t` for all `t ≤ n`. -/
def IsBallotFinset {n : ℕ} (I : Finset (Fin n)) : Prop :=
  (Finset.univ : Finset (Fin (n + 1))).filter
    (fun t ↦ ¬ (2 * #(I.filter (fun x : Fin n ↦ x.val < t.val)) ≤ t.val)) = ∅

private instance {n : ℕ} (I : Finset (Fin n)) : Decidable (IsBallotFinset I) :=
  inferInstanceAs (Decidable
    ((Finset.univ : Finset (Fin (n + 1))).filter
      (fun t ↦ ¬ (2 * #(I.filter (fun x : Fin n ↦ x.val < t.val)) ≤ t.val)) = ∅))

/-- Characterization of `IsBallotFinset` over natural numbers `t ≤ n`. -/
theorem isBallotFinset_iff {n : ℕ} (I : Finset (Fin n)) :
    IsBallotFinset I ↔ ∀ t : ℕ, t ≤ n → 2 * #(I.filter (fun x : Fin n ↦ x.val < t)) ≤ t := by
  unfold IsBallotFinset
  rw [Finset.filter_eq_empty_iff]
  constructor
  · intro h t ht
    have hmem := h (Finset.mem_univ ⟨t, Nat.lt_succ_of_le ht⟩)
    simpa using hmem
  · intro h t _
    simpa using h t.val (Nat.lt_succ_iff.mp t.isLt)

/-- Definitional unfolding of `IsBallotFinset`. -/
theorem isBallotFinset_def {n : ℕ} (I : Finset (Fin n)) :
    IsBallotFinset I =
      ((Finset.univ : Finset (Fin (n + 1))).filter
        (fun t ↦ ¬ (2 * #(I.filter (fun x : Fin n ↦ x.val < t.val)) ≤ t.val)) = ∅) := by
  rfl

@[simp]
theorem isBallotFinset_empty (n : ℕ) : IsBallotFinset (∅ : Finset (Fin n)) := by
  rw [isBallotFinset_iff]; intro t _; simp

/-- Non-vacuity witness for `IsBallotFinset`: on `Fin 4`, `{1, 3}` is ballot while `{0, 2}` is
not. -/
theorem exists_isBallotFinset_and_not_witness :
    IsBallotFinset ({1, 3} : Finset (Fin 4)) ∧ ¬ IsBallotFinset ({0, 2} : Finset (Fin 4)) := by
  decide

/-- The initial prefix `{x : Fin n | x.val < t}` as a `Finset (Fin n)`. -/
private def prefixFinset (n t : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun x : Fin n ↦ x.val < t)

private lemma card_prefixFinset {n t : ℕ} (ht : t ≤ n) : #(prefixFinset n t) = t := by
  have hbij : #(prefixFinset n t) = #(Finset.univ : Finset (Fin t)) :=
    Finset.card_bij (fun x hx ↦ ⟨x.val, (Finset.mem_filter.mp hx).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ b _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun y _ ↦ ⟨⟨y.val, lt_of_lt_of_le y.isLt ht⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.isLt⟩, Fin.ext rfl⟩)
  simpa using hbij

private lemma filter_lt_succ_card_le {n t : ℕ} (I : Finset (Fin n)) :
    #(I.filter (fun x : Fin n ↦ x.val < t + 1)) ≤
      #(I.filter (fun x : Fin n ↦ x.val < t)) + 1 := by
  by_cases htn : t < n
  · refine (Finset.card_le_card (s := I.filter (fun x : Fin n ↦ x.val < t + 1))
      (t := insert ⟨t, htn⟩ (I.filter (fun x : Fin n ↦ x.val < t))) ?_).trans
      (Finset.card_insert_le _ _)
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [Finset.mem_insert, Finset.mem_filter]
    by_cases hxt : x.val = t
    · exact Or.inl (Fin.ext hxt)
    · exact Or.inr ⟨hx.1, by omega⟩
  · have heq : I.filter (fun x : Fin n ↦ x.val < t + 1) =
        I.filter (fun x : Fin n ↦ x.val < t) := by
      ext x; simp only [Finset.mem_filter]
      exact ⟨fun ⟨hI, _⟩ ↦ ⟨hI, lt_of_lt_of_le x.isLt (Nat.le_of_not_lt htn)⟩,
        fun ⟨hI, hlt⟩ ↦ ⟨hI, Nat.lt_succ_of_lt hlt⟩⟩
    rw [heq]; omega

private lemma card_symmDiff_prefix_filter {n t₀ t : ℕ} (ht : t ≤ t₀) (ht₀ : t₀ ≤ n)
    (I : Finset (Fin n)) :
    #((symmDiff (prefixFinset n t₀) I).filter (fun x : Fin n ↦ x.val < t)) =
      t - #(I.filter (fun x : Fin n ↦ x.val < t)) := by
  have heq : (symmDiff (prefixFinset n t₀) I).filter (fun x : Fin n ↦ x.val < t) =
      prefixFinset n t \ (I.filter (fun x : Fin n ↦ x.val < t)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_symmDiff, Finset.mem_sdiff, prefixFinset,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨(⟨_, hxI⟩ | ⟨_, hnot⟩), hxt⟩
      · exact ⟨hxt, fun ⟨hxI', _⟩ ↦ hxI hxI'⟩
      · exact absurd (lt_of_lt_of_le hxt ht) hnot
    · rintro ⟨hxt, hnot⟩
      exact ⟨Or.inl ⟨lt_of_lt_of_le hxt ht, fun hxI ↦ hnot ⟨hxI, hxt⟩⟩, hxt⟩
  rw [heq, Finset.card_sdiff_of_subset, card_prefixFinset (le_trans ht ht₀)]
  exact fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩

private lemma card_symmDiff_prefix {n t₀ : ℕ} (ht₀ : t₀ ≤ n) (I : Finset (Fin n)) :
    #(symmDiff (prefixFinset n t₀) I) +
      2 * #(I.filter (fun x : Fin n ↦ x.val < t₀)) = t₀ + #I := by
  have h1 := Finset.card_sdiff_add_card_inter (prefixFinset n t₀) I
  have h2 := Finset.card_sdiff_add_card_inter I (prefixFinset n t₀)
  have hsymm : #(symmDiff (prefixFinset n t₀) I) =
      #(prefixFinset n t₀ \ I) + #(I \ prefixFinset n t₀) := by
    rw [symmDiff_def, Finset.card_union_of_disjoint]
    exact Finset.disjoint_left.mpr fun x hx1 hx2 ↦
      (Finset.mem_sdiff.mp hx2).2 (Finset.mem_sdiff.mp hx1).1
  have hinter : I ∩ prefixFinset n t₀ = I.filter (fun x : Fin n ↦ x.val < t₀) := by
    ext x; simp [prefixFinset]
  rw [card_prefixFinset ht₀, Finset.inter_comm, hinter] at h1
  rw [hinter] at h2
  omega

/-- Reflection principle for ballot subsets: for `1 ≤ d` and `2 * d ≤ n`, the number of non-ballot
`d`-subsets of `Fin n` equals `n.choose (d - 1)`. -/
private lemma card_nonBallot_powersetCard {n d : ℕ} (hd : 1 ≤ d) (h2d : 2 * d ≤ n) :
    #(((Finset.univ : Finset (Fin n)).powersetCard d).filter (fun I ↦ ¬ IsBallotFinset I)) =
      n.choose (d - 1) := by
  classical
  have hex_bad : ∀ I : Finset (Fin n), ¬ IsBallotFinset I →
      ∃ t : ℕ, t ≤ n ∧ t < 2 * #(I.filter (fun x : Fin n ↦ x.val < t)) := fun I hI ↦ by
    rw [isBallotFinset_iff] at hI; push Not at hI; exact hI
  have hex_low : ∀ J : Finset (Fin n), #J = d - 1 →
      ∃ t : ℕ, t ≤ n ∧ 2 * #(J.filter (fun x : Fin n ↦ x.val < t)) < t := fun J hJ ↦
    ⟨n, le_rfl, by rw [Finset.filter_true_of_mem fun x _ ↦ x.isLt, hJ]; omega⟩
  let S₀ : Finset (Finset (Fin n)) :=
    ((Finset.univ : Finset (Fin n)).powersetCard d).filter (fun I ↦ ¬ IsBallotFinset I)
  change #S₀ = n.choose (d - 1)
  let phi : (I : Finset (Fin n)) → I ∈ S₀ → Finset (Fin n) := fun I hI ↦
    symmDiff (prefixFinset n (Nat.find (hex_bad I (Finset.mem_filter.mp hI).2))) I
  have hphi_spec : ∀ (I : Finset (Fin n)) (hI : I ∈ S₀),
      let t₀ := Nat.find (hex_bad I (Finset.mem_filter.mp hI).2)
      t₀ ≤ n ∧ 2 * #(I.filter (fun x : Fin n ↦ x.val < t₀)) = t₀ + 1 ∧
        (∀ t < t₀, 2 * #(I.filter (fun x : Fin n ↦ x.val < t)) ≤ t) := fun I hI ↦ by
    have ht₀ := Nat.find_spec (hex_bad I (Finset.mem_filter.mp hI).2)
    set t₀ := Nat.find (hex_bad I (Finset.mem_filter.mp hI).2)
    have hmin : ∀ t < t₀, 2 * #(I.filter (fun x : Fin n ↦ x.val < t)) ≤ t := fun t ht ↦ by
      have hnot := Nat.find_min (hex_bad I (Finset.mem_filter.mp hI).2) ht
      push Not at hnot; exact hnot (le_trans (le_of_lt ht) ht₀.1)
    have ht₀_pos : 1 ≤ t₀ := by
      by_contra h0
      have hz : t₀ = 0 := by omega
      have hlt : 0 < 2 * #(I.filter (fun x : Fin n ↦ x.val < 0)) := by
        simpa [t₀, hz] using ht₀.2
      simp at hlt
    have hprev := hmin (t₀ - 1) (by omega)
    have hstep := filter_lt_succ_card_le (t := t₀ - 1) I
    rw [Nat.sub_add_cancel ht₀_pos] at hstep
    exact ⟨ht₀.1, by omega, hmin⟩
  have hcard_eq :
      #(((Finset.univ : Finset (Fin n)).powersetCard d).filter (fun I ↦ ¬ IsBallotFinset I)) =
      #((Finset.univ : Finset (Fin n)).powersetCard (d - 1)) := by
    refine Finset.card_bij phi ?_ ?_ ?_
    · intro I hI
      have hcardI : #I = d := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hI).1).2
      have hsp := hphi_spec I hI
      have hsd := card_symmDiff_prefix hsp.1 I
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by dsimp only [phi]; omega⟩
    · intro I₁ hI₁ I₂ hI₂ hEq
      have hlow : ∀ (I : Finset (Fin n)) (hI : I ∈ S₀),
          let t₀ := Nat.find (hex_bad I (Finset.mem_filter.mp hI).2)
          (∀ t < t₀, t ≤ 2 * #((phi I hI).filter (fun x : Fin n ↦ x.val < t))) ∧
          2 * #((phi I hI).filter (fun x : Fin n ↦ x.val < t₀)) < t₀ := fun I hI ↦ by
        have hsp := hphi_spec I hI
        refine ⟨fun t ht ↦ ?_, ?_⟩
        · have hf := card_symmDiff_prefix_filter (le_of_lt ht) hsp.1 I
          have hle := hsp.2.2 t ht; dsimp only [phi]; omega
        · have hf := card_symmDiff_prefix_filter le_rfl hsp.1 I
          have heq := hsp.2.1; dsimp only [phi]; omega
      have ht₁_spec := hlow I₁ hI₁
      have ht₂_spec := hlow I₂ hI₂
      set t₁ := Nat.find (hex_bad I₁ (Finset.mem_filter.mp hI₁).2)
      set t₂ := Nat.find (hex_bad I₂ (Finset.mem_filter.mp hI₂).2)
      have ht_eq : t₁ = t₂ := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h1 := ht₂_spec.1 t₁ hlt; rw [← hEq] at h1
          have h2 := ht₁_spec.2; omega
        · have h1 := ht₁_spec.1 t₂ hgt; rw [hEq] at h1
          have h2 := ht₂_spec.2; omega
      change symmDiff (prefixFinset n t₁) I₁ = symmDiff (prefixFinset n t₂) I₂ at hEq
      rw [ht_eq] at hEq
      simpa [symmDiff_symmDiff_cancel_left] using congrArg (symmDiff (prefixFinset n t₂)) hEq
    · intro J hJ
      have hcardJ : #J = d - 1 := (Finset.mem_powersetCard.mp hJ).2
      have ht₁ := Nat.find_spec (hex_low J hcardJ)
      set t₁ := Nat.find (hex_low J hcardJ)
      have hminJ : ∀ t < t₁, t ≤ 2 * #(J.filter (fun x : Fin n ↦ x.val < t)) := fun t ht ↦ by
        have hnot := Nat.find_min (hex_low J hcardJ) ht
        push Not at hnot; exact hnot (le_trans (le_of_lt ht) ht₁.1)
      have ht₁_pos : 1 ≤ t₁ := by
        by_contra h0
        have hz : t₁ = 0 := by omega
        have hlt : 2 * #(J.filter (fun x : Fin n ↦ x.val < 0)) < 0 := by
          simpa [t₁, hz] using ht₁.2
        omega
      have hprevJ := hminJ (t₁ - 1) (by omega)
      have hmonoJ : #(J.filter (fun x : Fin n ↦ x.val < t₁ - 1)) ≤
          #(J.filter (fun x : Fin n ↦ x.val < t₁)) :=
        Finset.card_le_card fun x hx ↦ by
          rw [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, by omega⟩
      have hJ_eq : 2 * #(J.filter (fun x : Fin n ↦ x.val < t₁)) = t₁ - 1 := by omega
      have hsd := card_symmDiff_prefix ht₁.1 J
      have hcardI : #(symmDiff (prefixFinset n t₁) J) = d := by omega
      have hI_lt : ∀ t < t₁,
          2 * #((symmDiff (prefixFinset n t₁) J).filter (fun x : Fin n ↦ x.val < t)) ≤ t :=
        fun t ht ↦ by
          have hf := card_symmDiff_prefix_filter (le_of_lt ht) ht₁.1 J
          have hm := hminJ t ht; omega
      have hI_at : t₁ <
          2 * #((symmDiff (prefixFinset n t₁) J).filter (fun x : Fin n ↦ x.val < t₁)) := by
        have hf := card_symmDiff_prefix_filter le_rfl ht₁.1 J; omega
      have hI_not : ¬ IsBallotFinset (symmDiff (prefixFinset n t₁) J) := fun hbal ↦
        not_le_of_gt hI_at ((isBallotFinset_iff _).mp hbal t₁ ht₁.1)
      have hI_mem : symmDiff (prefixFinset n t₁) J ∈ S₀ :=
        Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcardI⟩, hI_not⟩
      refine ⟨symmDiff (prefixFinset n t₁) J, hI_mem, ?_⟩
      have hfind : Nat.find (hex_bad (symmDiff (prefixFinset n t₁) J) hI_not) = t₁ := by
        apply le_antisymm (Nat.find_min' (hex_bad _ hI_not) ⟨ht₁.1, hI_at⟩)
        by_contra hlt; push Not at hlt
        exact not_le_of_gt (Nat.find_spec (hex_bad _ hI_not)).2 (hI_lt _ hlt)
      dsimp only [phi]; rw [hfind]
      exact symmDiff_symmDiff_cancel_left (prefixFinset n t₁) J
  rw [hcard_eq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Total number of ballot subsets of `Fin n` of size at most `s` equals `n.choose s` whenever
`2 * s ≤ n`. -/
theorem card_ballotFinsets_card_le {n s : ℕ} (h2s : 2 * s ≤ n) :
    Nat.card {I : Finset (Fin n) // #I ≤ s ∧ IsBallotFinset I} = n.choose s := by
  let B : ℕ → Finset (Finset (Fin n)) := fun k ↦
    (Finset.univ : Finset (Finset (Fin n))).filter (fun I ↦ #I ≤ k ∧ IsBallotFinset I)
  suffices h : ∀ k, 2 * k ≤ n → #(B k) = n.choose k by
    rw [Nat.card_eq_fintype_card]
    have heq : Fintype.card {I : Finset (Fin n) // #I ≤ s ∧ IsBallotFinset I} =
        Fintype.card ↥(B s) :=
      Fintype.card_congr
        { toFun := fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
          invFun := fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [heq, Fintype.card_coe]; exact h s h2s
  intro k
  induction k with
  | zero =>
      intro _
      have heq : B 0 = {∅} := by
        ext I
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Nat.le_zero, Finset.card_eq_zero]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ isBallotFinset_empty n⟩⟩
      rw [heq]; simp
  | succ k ih =>
      intro h2k
      have hpart : B (k + 1) =
          B k ∪ ((Finset.univ : Finset (Fin n)).powersetCard (k + 1)).filter IsBallotFinset := by
        ext I
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_powersetCard, Finset.subset_univ]
        constructor
        · rintro ⟨hle, hbal⟩
          rcases Nat.lt_or_eq_of_le hle with hlt | heq
          · exact Or.inl ⟨Nat.lt_succ_iff.mp hlt, hbal⟩
          · exact Or.inr ⟨heq, hbal⟩
        · rintro (⟨hle, hbal⟩ | ⟨heq, hbal⟩)
          · exact ⟨Nat.le_succ_of_le hle, hbal⟩
          · exact ⟨heq.le, hbal⟩
      have hdisj : Disjoint (B k)
          (((Finset.univ : Finset (Fin n)).powersetCard (k + 1)).filter IsBallotFinset) :=
        Finset.disjoint_left.mpr fun I h1 h2 ↦ by
          have := (Finset.mem_filter.mp h1).2.1
          have := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h2).1).2; omega
      have hslice := Finset.card_filter_add_card_filter_not (p := IsBallotFinset)
        (s := (Finset.univ : Finset (Fin n)).powersetCard (k + 1))
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at hslice
      have hnonbal := card_nonBallot_powersetCard (n := n) (d := k + 1) (by omega) h2k
      rw [Nat.add_sub_cancel] at hnonbal
      rw [hpart, Finset.card_union_of_disjoint hdisj, ih (by omega)]; omega

/-- The `K`-linear subspace of functions on the `k`-slice `powersetCard k univ` spanned by
subset indicator monomials `S ↦ [I ⊆ S]` of degree `#I ≤ s`. -/
def sliceMultilinearSubmodule (K α : Type*) [Field K] [Fintype α] [DecidableEq α]
    (k s : ℕ) :
    Submodule K (↥((Finset.univ : Finset α).powersetCard k) → K) :=
  Submodule.span K (Set.range fun I : ↥({I : Finset α | #I ≤ s} : Finset (Finset α)) ↦
    fun S : ↥((Finset.univ : Finset α).powersetCard k) ↦ Finset.subsetMonomial K I.1 S.1)

/-- Definitional unfolding of `sliceMultilinearSubmodule`. -/
theorem sliceMultilinearSubmodule_def (K α : Type*) [Field K] [Fintype α] [DecidableEq α]
    (k s : ℕ) :
    sliceMultilinearSubmodule K α k s =
      Submodule.span K (Set.range fun I : ↥({I : Finset α | #I ≤ s} : Finset (Finset α)) ↦
        fun S : ↥((Finset.univ : Finset α).powersetCard k) ↦
          Finset.subsetMonomial K I.1 S.1) := by
  rfl

/-- Restriction of a `Finset.multilinearSubmodule` element to the `k`-slice lies in
`sliceMultilinearSubmodule`. -/
theorem restrict_mem_sliceMultilinearSubmodule {K α : Type*} [Field K] [Fintype α] [DecidableEq α]
    {k s : ℕ} {f : Finset α → K} (hf : f ∈ Finset.multilinearSubmodule K α s) :
    (fun S : ↥((Finset.univ : Finset α).powersetCard k) ↦ f S.1) ∈
      sliceMultilinearSubmodule K α k s := by
  let rest : (Finset α → K) →ₗ[K] (↥((Finset.univ : Finset α).powersetCard k) → K) :=
    { toFun := fun g S ↦ g S.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  change rest f ∈ sliceMultilinearSubmodule K α k s
  rw [Finset.multilinearSubmodule_def] at hf
  have hle : Submodule.map rest (Submodule.span K
      (Set.range fun J : ↥({J : Finset α | #J ≤ s} : Finset (Finset α)) ↦
        Finset.subsetMonomial K J.1)) ≤ sliceMultilinearSubmodule K α k s := by
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨J, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨J, rfl⟩
  exact hle (Submodule.mem_map_of_mem hf)

/-- Counting identity: summing `subsetMonomial K T S` over `T ∈ E.powersetCard d` equals
`(#(S ∩ E)).choose d`. -/
private lemma sum_powersetCard_subsetMonomial {α K : Type*} [DecidableEq α] [CommRing K]
    (E S : Finset α) (d : ℕ) :
    ∑ T ∈ E.powersetCard d, Finset.subsetMonomial K T S =
      (((#(S ∩ E)).choose d : ℕ) : K) := by
  have hsum : ∑ T ∈ E.powersetCard d, Finset.subsetMonomial K T S =
      ((#((E.powersetCard d).filter (fun T ↦ T ⊆ S)) : ℕ) : K) := by
    simp [Finset.subsetMonomial_apply, Finset.sum_boole]
  rw [hsum]
  have heq : (E.powersetCard d).filter (fun T ↦ T ⊆ S) = (S ∩ E).powersetCard d := by
    ext T; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_inter_iff]; tauto
  rw [heq, Finset.card_powersetCard]

/-- Characteristic-free ballot spanning lemma on `Fin n`: for any field `K` and `s ≤ k`, every
subset monomial `m_I` with `#I ≤ s` restricted to the `k`-slice lies in the `K`-span of the ballot
monomials `{m_J | #J ≤ s ∧ IsBallotFinset J}`. -/
private lemma sliceMonomial_mem_span_ballot {K : Type*} [Field K] {n k s : ℕ} (hsk : s ≤ k) :
    let W := Submodule.span K
      {f : ↥((Finset.univ : Finset (Fin n)).powersetCard k) → K |
        ∃ J : Finset (Fin n), #J ≤ s ∧ IsBallotFinset J ∧
          f = fun S ↦ Finset.subsetMonomial K J S.1}
    ∀ I : Finset (Fin n), #I ≤ s →
      (fun S : ↥((Finset.univ : Finset (Fin n)).powersetCard k) ↦
        Finset.subsetMonomial K I S.1) ∈ W := by
  classical
  intro W
  let meas : Finset (Fin n) → ℕ := fun I ↦ #I * (n * n + 1) + (n * #I - ∑ x ∈ I, x.val)
  suffices h : ∀ m : ℕ, ∀ I : Finset (Fin n), meas I = m → #I ≤ s →
      (fun S : ↥((Finset.univ : Finset (Fin n)).powersetCard k) ↦
        Finset.subsetMonomial K I S.1) ∈ W from fun I hI ↦ h (meas I) I rfl hI
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro I hmeas hIs
    by_cases hbal : IsBallotFinset I
    · exact Submodule.subset_span ⟨I, hIs, hbal, rfl⟩
    · have hex : ∃ t : ℕ, t ≤ n ∧ t < 2 * #(I.filter (fun x : Fin n ↦ x.val < t)) := by
        rw [isBallotFinset_iff] at hbal; push Not at hbal; exact hbal
      have ht₀ := Nat.find_spec hex
      set t₀ := Nat.find hex
      have ht₀_pos : 1 ≤ t₀ := by
        by_contra h0
        have hz : t₀ = 0 := by omega
        have hlt : 0 < 2 * #(I.filter (fun x : Fin n ↦ x.val < 0)) := by
          simpa [t₀, hz] using ht₀.2
        simp at hlt
      have hprev : 2 * #(I.filter (fun x : Fin n ↦ x.val < t₀ - 1)) ≤ t₀ - 1 := by
        have hnot := Nat.find_min hex (m := t₀ - 1) (by omega)
        push Not at hnot; exact hnot (by omega)
      have hstep := filter_lt_succ_card_le (t := t₀ - 1) I
      rw [Nat.sub_add_cancel ht₀_pos] at hstep
      set I₀ : Finset (Fin n) := I.filter (fun x : Fin n ↦ x.val < t₀)
      set B : Finset (Fin n) := I.filter (fun x : Fin n ↦ ¬ (x.val < t₀))
      set r : ℕ := #I₀
      have hr_eq : 2 * r = t₀ + 1 := by omega
      have hI_union : I = I₀ ∪ B := (Finset.filter_union_filter_not_eq _ I).symm
      have hI_disj : Disjoint I₀ B := Finset.disjoint_filter_filter_not I I _
      have hcard_I : #I = r + #B := by rw [hI_union, Finset.card_union_of_disjoint hI_disj]
      set P : Finset (Fin n) := prefixFinset n t₀
      set A : Finset (Fin n) := P \ I₀
      set C : Finset (Fin n) := Finset.univ \ (A ∪ B)
      have hI₀_sub_P : I₀ ⊆ P := fun x hx ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
      have hcardA : #A = r - 1 := by
        rw [Finset.card_sdiff_of_subset hI₀_sub_P, card_prefixFinset ht₀.1]; omega
      have hI₀_sub_C : I₀ ⊆ C := fun x hx ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hAB ↦
        (Finset.mem_union.mp hAB).elim (fun hxA ↦ (Finset.mem_sdiff.mp hxA).2 hx)
          (fun hxB ↦ Finset.disjoint_left.mp hI_disj hx hxB)⟩
      have hdisjAB : Disjoint A B := Finset.disjoint_left.mpr fun x hxA hxB ↦
        (Finset.mem_filter.mp hxB).2 (Finset.mem_filter.mp (Finset.mem_sdiff.mp hxA).1).2
      have hdisjBC : ∀ T ⊆ C, Disjoint B T := fun T hTC ↦
        Finset.disjoint_left.mpr fun x hxB hxT ↦
          (Finset.mem_sdiff.mp (hTC hxT)).2 (Finset.mem_union_right A hxB)
      have hdisjBU : ∀ U ⊆ A, Disjoint B U := fun U hUA ↦
        Finset.disjoint_left.mpr fun x hxB hxU ↦
          Finset.disjoint_left.mp hdisjAB (hUA hxU) hxB
      have hpart_univ : ∀ S : Finset (Fin n), B ⊆ S → #(S ∩ C) + #(S ∩ A) + #B = #S := by
        intro S hBS
        have hdisjCA : Disjoint (S ∩ C) (S ∩ A) := Finset.disjoint_left.mpr fun x h1 h2 ↦
          (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).2).2
            (Finset.mem_union_left B (Finset.mem_inter.mp h2).2)
        have hdisjCAB : Disjoint ((S ∩ C) ∪ (S ∩ A)) B := Finset.disjoint_left.mpr fun x h1 hxB ↦
          (Finset.mem_union.mp h1).elim
            (fun hC ↦ (Finset.mem_sdiff.mp (Finset.mem_inter.mp hC).2).2
              (Finset.mem_union_right A hxB))
            (fun hA ↦ Finset.disjoint_left.mp hdisjAB (Finset.mem_inter.mp hA).2 hxB)
        have hunion : ((S ∩ C) ∪ (S ∩ A)) ∪ B = S := by
          ext x
          simp only [Finset.mem_union, Finset.mem_inter, C, Finset.mem_sdiff, Finset.mem_univ,
            true_and]
          constructor
          · rintro ((⟨hS, _⟩ | ⟨hS, _⟩) | hxB)
            · exact hS
            · exact hS
            · exact hBS hxB
          · intro hS
            by_cases hxB : x ∈ B
            · exact Or.inr hxB
            · by_cases hxA : x ∈ A
              · exact Or.inl (Or.inr ⟨hS, hxA⟩)
              · exact Or.inl (Or.inl ⟨hS, fun h ↦ h.elim hxA hxB⟩)
        rw [← Finset.card_union_of_disjoint hdisjCA, ← Finset.card_union_of_disjoint hdisjCAB,
          hunion]
      have hident :
          (fun S : ↥((Finset.univ : Finset (Fin n)).powersetCard k) ↦
            ∑ T ∈ C.powersetCard r, Finset.subsetMonomial K (B ∪ T) S.1) =
          (fun S : ↥((Finset.univ : Finset (Fin n)).powersetCard k) ↦
            ∑ j ∈ Finset.range r,
              (-1 : K) ^ j * ((((k - #B) - j).choose (r - j) : ℕ) : K) *
                ∑ U ∈ A.powersetCard j, Finset.subsetMonomial K (B ∪ U) S.1) := by
        ext S
        have hSk : #S.1 = k := (Finset.mem_powersetCard.mp S.2).2
        by_cases hBS : B ⊆ S.1
        · have hfac : ∀ (E : Finset (Fin n)) (d : ℕ),
              ∑ T ∈ E.powersetCard d, Finset.subsetMonomial K (B ∪ T) S.1 =
                (((#(S.1 ∩ E)).choose d : ℕ) : K) := fun E d ↦ by
            have hcongr : ∑ T ∈ E.powersetCard d, Finset.subsetMonomial K (B ∪ T) S.1 =
                ∑ T ∈ E.powersetCard d, Finset.subsetMonomial K T S.1 :=
              Finset.sum_congr rfl fun T _ ↦ by
                simp [Finset.subsetMonomial_apply, Finset.union_subset_iff, hBS]
            rw [hcongr]
            exact sum_powersetCard_subsetMonomial E S.1 d
          rw [hfac C r]
          simp_rw [hfac A]
          have hsum_card := hpart_univ S.1 hBS
          have hyr : #(S.1 ∩ A) < r := by
            have := Finset.card_le_card (Finset.inter_subset_right (s₁ := S.1) (s₂ := A)); omega
          rw [show #(S.1 ∩ C) = (k - #B) - #(S.1 ∩ A) by omega]
          exact (sum_range_alternating_choose_sub hyr (by omega)).symm
        · have h0 : ∀ (E : Finset (Fin n)) (d : ℕ),
              ∑ T ∈ E.powersetCard d, Finset.subsetMonomial K (B ∪ T) S.1 = 0 := fun E d ↦
            Finset.sum_eq_zero fun T _ ↦ by
              simp [Finset.subsetMonomial_apply, Finset.union_subset_iff, hBS]
          rw [h0 C r]
          exact (Finset.sum_eq_zero fun j _ ↦ by rw [h0 A j, mul_zero]).symm
      have hI₀_mem : I₀ ∈ C.powersetCard r := Finset.mem_powersetCard.mpr ⟨hI₀_sub_C, rfl⟩
      have hI_eq_fn :
          (fun S : ↥((Finset.univ : Finset (Fin n)).powersetCard k) ↦
            Finset.subsetMonomial K I S.1) =
          (∑ j ∈ Finset.range r,
            ((-1 : K) ^ j * ((((k - #B) - j).choose (r - j) : ℕ) : K)) •
              ∑ U ∈ A.powersetCard j,
                (fun S : ↥((Finset.univ : Finset (Fin n)).powersetCard k) ↦
                  Finset.subsetMonomial K (B ∪ U) S.1)) -
          ∑ T ∈ (C.powersetCard r).erase I₀,
            (fun S : ↥((Finset.univ : Finset (Fin n)).powersetCard k) ↦
              Finset.subsetMonomial K (B ∪ T) S.1) := by
        ext S
        have hS := congrFun hident S
        have hBI : B ∪ I₀ = I := by rw [Finset.union_comm, ← hI_union]
        rw [← Finset.add_sum_erase _ _ hI₀_mem, hBI] at hS
        simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination hS
      rw [hI_eq_fn]
      have hsum_le_mul : ∀ J : Finset (Fin n), ∑ x ∈ J, x.val ≤ n * #J := fun J ↦ by
        calc
          ∑ x ∈ J, x.val ≤ ∑ _x ∈ J, n := Finset.sum_le_sum fun x _ ↦ le_of_lt x.isLt
          _ = n * #J := by simp [Nat.mul_comm]
      refine Submodule.sub_mem W ?_ ?_
      · refine Submodule.sum_mem W fun j hj ↦ Submodule.smul_mem W _
          (Submodule.sum_mem W fun U hU ↦ ?_)
        have hUA : U ⊆ A := (Finset.mem_powersetCard.mp hU).1
        have hcardBU : #(B ∪ U) = #B + j := by
          rw [Finset.card_union_of_disjoint (hdisjBU U hUA), (Finset.mem_powersetCard.mp hU).2]
        have hjlt : j < r := Finset.mem_range.mp hj
        have hmeas_lt : meas (B ∪ U) < m := by
          rw [← hmeas]; dsimp only [meas]
          have hle_n : n * #(B ∪ U) ≤ n * n :=
            Nat.mul_le_mul_left n (by simpa using Finset.card_le_univ (B ∪ U))
          have hmul : (#(B ∪ U) + 1) * (n * n + 1) ≤ #I * (n * n + 1) :=
            Nat.mul_le_mul_right _ (by omega)
          have : #(B ∪ U) * (n * n + 1) + (n * n + 1) = (#(B ∪ U) + 1) * (n * n + 1) := by ring
          omega
        exact ih (meas (B ∪ U)) hmeas_lt (B ∪ U) rfl (by omega)
      · refine Submodule.sum_mem W fun T hT ↦ ?_
        have hTne : T ≠ I₀ := Finset.ne_of_mem_erase hT
        have hTC : T ⊆ C := (Finset.mem_powersetCard.mp (Finset.mem_of_mem_erase hT)).1
        have hcardT : #T = r := (Finset.mem_powersetCard.mp (Finset.mem_of_mem_erase hT)).2
        have hcardBT : #(B ∪ T) = #I := by
          rw [Finset.card_union_of_disjoint (hdisjBC T hTC), hcardT]; omega
        have hsum_gt : ∑ x ∈ I, x.val < ∑ x ∈ B ∪ T, x.val := by
          rw [hI_union, Finset.sum_union hI_disj, Finset.sum_union (hdisjBC T hTC)]
          have hdiff_ne : (T \ I₀).Nonempty := by
            by_contra hemp
            rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
            exact hTne (Finset.eq_of_subset_of_card_le hemp (by omega))
          have hcard_diff : #(I₀ \ T) = #(T \ I₀) := by
            have h1 := Finset.card_sdiff_add_card_inter I₀ T
            have h2 := Finset.card_sdiff_add_card_inter T I₀
            rw [Finset.inter_comm] at h2; omega
          have hlt_left : ∑ x ∈ I₀ \ T, x.val < #(I₀ \ T) * t₀ := by
            have hne' : (I₀ \ T).Nonempty := by
              rw [← Finset.card_pos, hcard_diff, Finset.card_pos]; exact hdiff_ne
            calc
              ∑ x ∈ I₀ \ T, x.val < ∑ _x ∈ I₀ \ T, t₀ :=
                Finset.sum_lt_sum_of_nonempty hne' fun x hx ↦
                  (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2
              _ = #(I₀ \ T) * t₀ := by simp
          have hge_right : #(T \ I₀) * t₀ ≤ ∑ x ∈ T \ I₀, x.val := by
            calc
              #(T \ I₀) * t₀ = ∑ _x ∈ T \ I₀, t₀ := by simp
              _ ≤ ∑ x ∈ T \ I₀, x.val := Finset.sum_le_sum fun x hx ↦ by
                have hxC := hTC (Finset.mem_sdiff.mp hx).1
                by_contra hlt; push Not at hlt
                exact (Finset.mem_sdiff.mp hxC).2 (Finset.mem_union_left B
                  (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
                    (Finset.mem_sdiff.mp hx).2⟩))
          have hsplit1 : ∑ x ∈ I₀, x.val = ∑ x ∈ I₀ \ T, x.val + ∑ x ∈ I₀ ∩ T, x.val := by
            rw [← Finset.sum_union (Finset.disjoint_sdiff_inter I₀ T), Finset.sdiff_union_inter]
          have hsplit2 : ∑ x ∈ T, x.val = ∑ x ∈ T \ I₀, x.val + ∑ x ∈ I₀ ∩ T, x.val := by
            rw [Finset.inter_comm, ← Finset.sum_union (Finset.disjoint_sdiff_inter T I₀),
              Finset.sdiff_union_inter]
          rw [hcard_diff] at hlt_left; omega
        have hsum_le_BT := hsum_le_mul (B ∪ T)
        have hsum_le_I := hsum_le_mul I
        rw [hcardBT] at hsum_le_BT
        have hmeas_lt : meas (B ∪ T) < m := by
          rw [← hmeas]; dsimp only [meas]; rw [hcardBT]; omega
        exact ih (meas (B ∪ T)) hmeas_lt (B ∪ T) rfl (by omega)

/-- **Characteristic-Free Dimension Bound on the `k`-Slice**: over any field `K` (of zero or
positive characteristic), the space of multilinear functions of degree at most `s ≤ k` restricted
to the `k`-subsets of a finite type `α` has dimension at most `(Fintype.card α).choose s`. -/
theorem finrank_sliceMultilinearSubmodule_le_choose {K α : Type*} [Field K]
    [Fintype α] [DecidableEq α] {k s : ℕ} (hsk : s ≤ k) :
    Module.finrank K (sliceMultilinearSubmodule K α k s) ≤ (Fintype.card α).choose s := by
  classical
  set n := Fintype.card α
  by_cases hkn : n < k
  · have hsub := Submodule.finrank_le (sliceMultilinearSubmodule K α k s)
    rw [Module.finrank_pi, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
      Nat.choose_eq_zero_of_lt hkn] at hsub
    exact le_trans hsub (Nat.zero_le _)
  push Not at hkn
  by_cases h2s : n < 2 * s
  · have hsub := Submodule.finrank_le (sliceMultilinearSubmodule K α k s)
    rw [Module.finrank_pi, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ] at hsub
    refine le_trans hsub ?_
    rw [← Nat.choose_symm hkn, ← Nat.choose_symm (le_trans hsk hkn)]
    exact choose_le_choose_of_le_half (by omega) (by omega)
  push Not at h2s
  let e : α ≃ Fin n := Fintype.equivFin α
  let eSlice : ↥((Finset.univ : Finset α).powersetCard k) ≃
      ↥((Finset.univ : Finset (Fin n)).powersetCard k) :=
    { toFun := fun S ↦ ⟨S.1.map e.toEmbedding, Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, by rw [Finset.card_map]; exact (Finset.mem_powersetCard.mp S.2).2⟩⟩
      invFun := fun T ↦ ⟨T.1.map e.symm.toEmbedding, Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, by rw [Finset.card_map]; exact (Finset.mem_powersetCard.mp T.2).2⟩⟩
      left_inv := fun S ↦ Subtype.ext (by ext x; simp)
      right_inv := fun T ↦ Subtype.ext (by ext y; simp) }
  let Φ : (↥((Finset.univ : Finset (Fin n)).powersetCard k) → K) ≃ₗ[K]
      (↥((Finset.univ : Finset α).powersetCard k) → K) :=
    LinearEquiv.funCongrLeft K K eSlice
  let gen : {J : Finset (Fin n) // #J ≤ s ∧ IsBallotFinset J} →
      (↥((Finset.univ : Finset α).powersetCard k) → K) :=
    fun J ↦ Φ (fun T ↦ Finset.subsetMonomial K J.1 T.1)
  have hle_span : sliceMultilinearSubmodule K α k s ≤ Submodule.span K (Set.range gen) := by
    rw [sliceMultilinearSubmodule_def, Submodule.span_le]
    rintro _ ⟨I, rfl⟩
    let I' : Finset (Fin n) := I.1.map e.toEmbedding
    have hI'card : #I' ≤ s := by rw [Finset.card_map]; exact (Finset.mem_filter.mp I.2).2
    have hmem := sliceMonomial_mem_span_ballot (K := K) (n := n) hsk I' hI'card
    have hmem_map := Submodule.mem_map_of_mem (f := Φ.toLinearMap) hmem
    have hEq_fn : Φ (fun T ↦ Finset.subsetMonomial K I' T.1) =
        fun S ↦ Finset.subsetMonomial K I.1 S.1 := by
      ext S
      simp only [Φ, LinearEquiv.funCongrLeft_apply, Finset.subsetMonomial_apply, I', eSlice]
      by_cases hsub : I.1 ⊆ S.1
      · have hsub' : I.1.map e.toEmbedding ⊆ S.1.map e.toEmbedding :=
          Finset.map_subset_map.mpr hsub
        simp [hsub, hsub']
      · have hsub' : ¬ I.1.map e.toEmbedding ⊆ S.1.map e.toEmbedding := fun h ↦
          hsub (Finset.map_subset_map.mp h)
        simp [hsub, hsub']
    dsimp only
    rw [← hEq_fn]
    have hmap_le : Submodule.map Φ.toLinearMap
        (Submodule.span K {f : ↥((Finset.univ : Finset (Fin n)).powersetCard k) → K |
          ∃ J : Finset (Fin n), #J ≤ s ∧ IsBallotFinset J ∧
            f = fun S ↦ Finset.subsetMonomial K J S.1}) ≤ Submodule.span K (Set.range gen) := by
      rw [Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨J, hJs, hJbal, rfl⟩, rfl⟩
      exact Submodule.subset_span ⟨⟨J, hJs, hJbal⟩, rfl⟩
    exact hmap_le hmem_map
  calc
    Module.finrank K (sliceMultilinearSubmodule K α k s)
        ≤ Module.finrank K (Submodule.span K (Set.range gen)) := Submodule.finrank_mono hle_span
    _ ≤ #(Set.range gen).toFinset := finrank_span_le_card _
    _ ≤ Fintype.card {J : Finset (Fin n) // #J ≤ s ∧ IsBallotFinset J} := by
          rw [Set.toFinset_range]; exact Finset.card_image_le
    _ = Nat.card {J : Finset (Fin n) // #J ≤ s ∧ IsBallotFinset J} := Nat.card_eq_fintype_card.symm
    _ = n.choose s := card_ballotFinsets_card_le h2s

/-- Linear-algebra dimension bound helper on `sliceMultilinearSubmodule`. -/
private lemma card_le_choose_of_linearIndependent_slice {K α ι : Type*} [Field K]
    [Fintype α] [DecidableEq α] [Fintype ι] {k s : ℕ} (hsk : s ≤ k)
    {f : ι → ↥((Finset.univ : Finset α).powersetCard k) → K}
    (hf_mem : ∀ i, f i ∈ sliceMultilinearSubmodule K α k s) (hf_li : LinearIndependent K f) :
    Fintype.card ι ≤ (Fintype.card α).choose s := by
  let g : ι → sliceMultilinearSubmodule K α k s := fun i ↦ ⟨f i, hf_mem i⟩
  have hg_li : LinearIndependent K g :=
    LinearIndependent.of_comp (sliceMultilinearSubmodule K α k s).subtype hf_li
  exact le_trans hg_li.fintype_card_le_finrank (finrank_sliceMultilinearSubmodule_le_choose hsk)

/-- Affine intersection form `S ↦ (#(A ∩ S) : K) - c` lies in `multilinearSubmodule K α 1`. -/
private lemma affineInter_mem_multilinearOne {K α : Type*} [Field K] [Fintype α] [DecidableEq α]
    (A : Finset α) (c : K) :
    (fun S : Finset α ↦ (#(A ∩ S) : K) - c) ∈ Finset.multilinearSubmodule K α 1 := by
  have heq : (fun S : Finset α ↦ (#(A ∩ S) : K) - c) =
      (∑ a ∈ A, Finset.subsetMonomial K ({a} : Finset α)) - c • (1 : Finset α → K) := by
    ext S
    rw [Pi.sub_apply, Finset.sum_apply, Finset.sum_subsetMonomial_singleton]
    simp
  rw [heq]
  exact Submodule.sub_mem _
    (Submodule.sum_mem _ fun a _ ↦ Finset.subsetMonomial_mem_multilinearSubmodule (by simp))
    (Submodule.smul_mem _ c (Finset.one_mem_multilinearSubmodule 1))

/-! ### Section 5: Uniform Ray-Chaudhuri–Wilson & Prime-Modular Frankl–Wilson Theorems -/

/-- **Uniform Ray-Chaudhuri–Wilson Theorem (strictly smaller intersection set)**: if `ℱ` is a
`k`-uniform `L`-intersecting family with `∀ l ∈ L, l < k`, then `#ℱ ≤ (Fintype.card α).choose #L`.
-/
theorem rayChaudhuri_wilson_uniform_of_lt_le {α : Type*} [Fintype α] [DecidableEq α]
    {k : ℕ} {L : Finset ℕ} {ℱ : Finset (Finset α)}
    (hsz : (ℱ : Set (Finset α)).Sized k) (hℱ : IsLIntersecting L ℱ) (hL : ∀ l ∈ L, l < k) :
    #ℱ ≤ (Fintype.card α).choose #L :=
  Finset.card_le_choose_of_sized_isIntersectingOf hL hsz (isLIntersecting_iff_set.mp hℱ)

/-- **Ray-Chaudhuri–Wilson Uniform Theorem**: if `ℱ` is a `k`-uniform `L`-intersecting family on a
finite type `α` with `#L ≤ k` and `k + #L ≤ Fintype.card α`, then
`#ℱ ≤ (Fintype.card α).choose #L`. -/
theorem rayChaudhuri_wilson_uniform_le {α : Type*} [Fintype α] [DecidableEq α]
    {k : ℕ} {L : Finset ℕ} {ℱ : Finset (Finset α)}
    (hsz : (ℱ : Set (Finset α)).Sized k) (hℱ : IsLIntersecting L ℱ)
    (hLk : #L ≤ k) (hn : k + #L ≤ Fintype.card α) :
    #ℱ ≤ (Fintype.card α).choose #L := by
  let L' : Finset ℕ := L.filter (· < k)
  have hℱ' : IsLIntersecting L' ℱ := fun A hA B hB hne ↦ by
    refine Finset.mem_filter.mpr ⟨hℱ hA hB hne, ?_⟩
    have hssub : A ∩ B ⊂ A := Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.inter_subset_left, fun heq ↦ by
        have hA_card : #A = k := hsz hA
        have hB_card : #B = k := hsz hB
        exact hne (Finset.eq_of_subset_of_card_le (Finset.inter_eq_left.mp heq) (by omega))⟩
    exact (Finset.card_lt_card hssub).trans_eq (hsz hA)
  exact le_trans
    (rayChaudhuri_wilson_uniform_of_lt_le hsz hℱ' fun l hl ↦ (Finset.mem_filter.mp hl).2)
    (choose_le_choose_of_le_half (Finset.card_filter_le _ _) (by omega))

/-- Sharpness of `rayChaudhuri_wilson_uniform_le`: the full `k`-slice `powersetCard k univ` is
`(Finset.range k)`-intersecting and attains `(Fintype.card α).choose #(Finset.range k)`. -/
theorem rayChaudhuri_wilson_uniform_attains {α : Type*} [Fintype α] [DecidableEq α] (k : ℕ) :
    let ℱ : Finset (Finset α) := (Finset.univ : Finset α).powersetCard k
    (ℱ : Set (Finset α)).Sized k ∧ IsLIntersecting (Finset.range k) ℱ ∧
      #ℱ = (Fintype.card α).choose #(Finset.range k) := by
  dsimp only
  have h := Finset.sized_and_isIntersectingOf_powersetCard_univ (α := α) k
  exact ⟨h.1, by rw [isLIntersecting_iff_set]; exact h.2.2.1, h.2.2.2⟩

/-- **Uniform Modular Frankl–Wilson Theorem**: for a prime `p` and residue set `L : Finset (ZMod p)`
with `(k : ZMod p) ∉ L` and `#L ≤ k`, every `k`-uniform family `ℱ` that is `L`-intersecting modulo
`p` satisfies `#ℱ ≤ (Fintype.card α).choose #L`. -/
theorem frankl_wilson_modular_uniform_le {α : Type*} [Fintype α] [DecidableEq α]
    {p k : ℕ} [Fact p.Prime] {L : Finset (ZMod p)} {ℱ : Finset (Finset α)}
    (hsz : (ℱ : Set (Finset α)).Sized k) (hℱ : IsModLIntersecting p L ℱ)
    (hkL : (k : ZMod p) ∉ L) (hLk : #L ≤ k) :
    #ℱ ≤ (Fintype.card α).choose #L := by
  let f : ↥ℱ → ↥((Finset.univ : Finset α).powersetCard k) → ZMod p :=
    fun A S ↦ ∏ l ∈ L, ((#(A.1 ∩ S.1) : ZMod p) - l)
  have hf_mem : ∀ A : ↥ℱ, f A ∈ sliceMultilinearSubmodule (ZMod p) α k #L := fun A ↦ by
    have hprod_mem : (fun S : Finset α ↦ ∏ l ∈ L, ((#(A.1 ∩ S) : ZMod p) - l)) ∈
        Finset.multilinearSubmodule (ZMod p) α #L := by
      have heq : (fun S : Finset α ↦ ∏ l ∈ L, ((#(A.1 ∩ S) : ZMod p) - l)) =
          ∏ l ∈ L, (fun S : Finset α ↦ (#(A.1 ∩ S) : ZMod p) - l) := by
        ext S; simp [Finset.prod_apply]
      rw [heq]
      exact Finset.prod_mem_multilinearSubmodule le_rfl fun l _ ↦
        affineInter_mem_multilinearOne A.1 l
    exact restrict_mem_sliceMultilinearSubmodule hprod_mem
  have hf_li : LinearIndependent (ZMod p) f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc B
    let Bslice : ↥((Finset.univ : Finset α).powersetCard k) :=
      ⟨B.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hsz B.2⟩⟩
    have heval : ∑ A : ↥ℱ, c A * f A Bslice = 0 := by
      simpa [Finset.sum_apply, Pi.smul_apply] using congr_fun hc Bslice
    rw [Finset.sum_eq_single B] at heval
    · have hfBB : f B Bslice ≠ 0 := by
        simp only [f, Bslice, Finset.inter_self, hsz B.2]
        exact Finset.prod_ne_zero_iff.mpr fun l hl ↦
          sub_ne_zero.mpr fun hEq ↦ hkL (hEq ▸ hl)
      exact (mul_eq_zero.mp heval).resolve_right hfBB
    · intro A _ hAB
      have hmemL : (#(A.1 ∩ B.1) : ZMod p) ∈ L := hℱ A.2 B.2 fun h ↦ hAB (Subtype.ext h)
      have hfAB : f A Bslice = 0 :=
        Finset.prod_eq_zero hmemL (sub_self (#(A.1 ∩ B.1) : ZMod p))
      rw [hfAB, mul_zero]
    · exact fun h ↦ absurd (Finset.mem_univ B) h
  simpa using card_le_choose_of_linearIndependent_slice hLk hf_mem hf_li

/-- **Frankl–Wilson Prime-Modular Uniform Theorem**: for a prime `p`, if `p - 1 ≤ k` and `ℱ` is a
`k`-uniform family of subsets of `α` such that `(#(A ∩ B) : ZMod p) ≠ (k : ZMod p)` for all
distinct `A, B ∈ ℱ`, then `#ℱ ≤ (Fintype.card α).choose (p - 1)`. -/
theorem frankl_wilson_prime_uniform_le {α : Type*} [Fintype α] [DecidableEq α]
    {p k : ℕ} [Fact p.Prime] {ℱ : Finset (Finset α)}
    (hsz : (ℱ : Set (Finset α)).Sized k) (hpk : p - 1 ≤ k)
    (hforb : ∀ ⦃A⦄, A ∈ ℱ → ∀ ⦃B⦄, B ∈ ℱ → A ≠ B → (#(A ∩ B) : ZMod p) ≠ (k : ZMod p)) :
    #ℱ ≤ (Fintype.card α).choose (p - 1) := by
  let L : Finset (ZMod p) := Finset.univ.erase (k : ZMod p)
  have hcardL : #L = p - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  have h := frankl_wilson_modular_uniform_le (L := L) hsz
    (fun A hA B hB hne ↦ Finset.mem_erase.mpr ⟨hforb hA hB hne, Finset.mem_univ _⟩)
    (Finset.notMem_erase _ _) (hcardL.symm ▸ hpk)
  rwa [hcardL] at h

/-- **Forbidden-Intersection Uniform Bound**: for a prime `p` and any `(2 * p - 1)`-uniform family
`ℱ` on `α` avoiding pairwise intersections of size `p - 1`, `#ℱ ≤ (Fintype.card α).choose (p - 1)`.
-/
theorem frankl_wilson_prime_avoid_pred_le {α : Type*} [Fintype α] [DecidableEq α]
    {p : ℕ} [Fact p.Prime] {ℱ : Finset (Finset α)}
    (hsz : (ℱ : Set (Finset α)).Sized (2 * p - 1))
    (hforb : ∀ ⦃A⦄, A ∈ ℱ → ∀ ⦃B⦄, B ∈ ℱ → A ≠ B → #(A ∩ B) ≠ p - 1) :
    #ℱ ≤ (Fintype.card α).choose (p - 1) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  refine frankl_wilson_prime_uniform_le hsz (by omega) fun A hA B hB hne hmod ↦ ?_
  have hlt : #(A ∩ B) < 2 * p - 1 := by
    have hssub : A ∩ B ⊂ A := Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.inter_subset_left, fun heq ↦ by
        have hA_card : #A = 2 * p - 1 := hsz hA
        have hB_card : #B = 2 * p - 1 := hsz hB
        exact hne (Finset.eq_of_subset_of_card_le (Finset.inter_eq_left.mp heq) (by omega))⟩
    exact (Finset.card_lt_card hssub).trans_eq (hsz hA)
  have hmod_nat : #(A ∩ B) % p = p - 1 := by
    have h := (ZMod.natCast_eq_natCast_iff' #(A ∩ B) (2 * p - 1) p).mp hmod
    have hrhs : (2 * p - 1) % p = p - 1 := by
      rw [show 2 * p - 1 = (p - 1) + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    exact h.trans hrhs
  have hdiv_mod := Nat.div_add_mod #(A ∩ B) p
  have hq0 : #(A ∩ B) / p = 0 := by
    by_contra hq
    have h1 : 1 ≤ #(A ∩ B) / p := Nat.pos_of_ne_zero hq
    have h2 : p * 1 ≤ p * (#(A ∩ B) / p) := Nat.mul_le_mul_left p h1
    omega
  rw [hq0, mul_zero, zero_add, hmod_nat] at hdiv_mod
  exact hforb hA hB hne hdiv_mod.symm

/-! ### Section 6: Frankl–Wilson Coloring Bound & Kahn–Kalai Disproof of Borsuk's Conjecture -/

/-- **Frankl–Wilson Forbidden-Intersection Chromatic Lower Bound**: for any prime `p`, every proper
`c`-coloring of the graph on `(2 * p - 1)`-subsets of `Fin n` where distinct sets are adjacent
whenever they intersect in `p - 1` elements satisfies
`n.choose (2 * p - 1) ≤ c * n.choose (p - 1)`. -/
theorem frankl_wilson_forbidden_inter_coloring_bound {p n c : ℕ} [Fact p.Prime]
    (χ : ↥((Finset.univ : Finset (Fin n)).powersetCard (2 * p - 1)) → Fin c)
    (hproper : ∀ A B, A ≠ B → #(A.1 ∩ B.1) = p - 1 → χ A ≠ χ B) :
    n.choose (2 * p - 1) ≤ c * n.choose (p - 1) := by
  let V := (Finset.univ : Finset (Fin n)).powersetCard (2 * p - 1)
  let colorClass : Fin c → Finset (Finset (Fin n)) := fun j ↦
    (Finset.univ.filter (fun A : ↥V ↦ χ A = j)).image Subtype.val
  have hcov : V ⊆ Finset.univ.biUnion colorClass := fun A hA ↦
    Finset.mem_biUnion.mpr ⟨χ ⟨A, hA⟩, Finset.mem_univ _,
      Finset.mem_image.mpr ⟨⟨A, hA⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩⟩
  have hclass_le : ∀ j : Fin c, #(colorClass j) ≤ n.choose (p - 1) := fun j ↦ by
    have hsz : (colorClass j : Set (Finset (Fin n))).Sized (2 * p - 1) := by
      intro A hA; obtain ⟨A', _, rfl⟩ := Finset.mem_image.mp hA
      exact (Finset.mem_powersetCard.mp A'.2).2
    have hforb : ∀ ⦃A⦄, A ∈ colorClass j → ∀ ⦃B⦄, B ∈ colorClass j → A ≠ B →
        #(A ∩ B) ≠ p - 1 := by
      intro A hA B hB hne hinter
      obtain ⟨A', hA', rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨B', hB', rfl⟩ := Finset.mem_image.mp hB
      exact hproper A' B' (fun h ↦ hne (congrArg Subtype.val h)) hinter
        ((Finset.mem_filter.mp hA').2.trans (Finset.mem_filter.mp hB').2.symm)
    simpa using frankl_wilson_prime_avoid_pred_le hsz hforb
  calc
    n.choose (2 * p - 1) = #V := by simp [V, Finset.card_powersetCard]
    _ ≤ #(Finset.univ.biUnion colorClass) := Finset.card_le_card hcov
    _ ≤ ∑ j : Fin c, #(colorClass j) := Finset.card_biUnion_le
    _ ≤ ∑ _j : Fin c, n.choose (p - 1) := Finset.sum_le_sum fun j _ ↦ hclass_le j
    _ = c * n.choose (p - 1) := by simp

/-- Partition of a symmetric sum over `Fin m × Fin m` into diagonal and twice the strict upper
triangle. -/
private lemma sum_prod_eq_two_mul_lt_add_diag {m : ℕ} {M : Type*} [AddCommMonoid M]
    (g : Fin m × Fin m → M) (hsym : ∀ a b, g (b, a) = g (a, b)) :
    ∑ e : Fin m × Fin m, g e =
      2 • (∑ e ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun e ↦ e.1 < e.2), g e) +
      ∑ i : Fin m, g (i, i) := by
  let Slt := (Finset.univ : Finset (Fin m × Fin m)).filter (fun e ↦ e.1 < e.2)
  let Seq := (Finset.univ : Finset (Fin m × Fin m)).filter (fun e ↦ e.1 = e.2)
  let Sgt := (Finset.univ : Finset (Fin m × Fin m)).filter (fun e ↦ e.2 < e.1)
  have hunion : Slt ∪ Seq ∪ Sgt = Finset.univ := by
    ext ⟨a, b⟩
    simp only [Slt, Seq, Sgt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    rcases lt_trichotomy a b with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have hd1 : Disjoint Slt Seq := Finset.disjoint_left.mpr fun e h1 h2 ↦
    ne_of_lt (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hd2 : Disjoint (Slt ∪ Seq) Sgt := Finset.disjoint_left.mpr fun e h1 h2 ↦ by
    have hgt := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h1 with hlt | heq
    · exact lt_asymm (Finset.mem_filter.mp hlt).2 hgt
    · exact ne_of_gt hgt (Finset.mem_filter.mp heq).2
  have hgt_eq : ∑ e ∈ Sgt, g e = ∑ e ∈ Slt, g e :=
    Finset.sum_bij (fun e _ ↦ (e.2, e.1))
      (fun e he ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩)
      (fun _ _ _ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      (fun e he ↦ ⟨(e.2, e.1), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩, rfl⟩)
      (fun e _ ↦ hsym e.2 e.1)
  have heq_eq : ∑ e ∈ Seq, g e = ∑ i : Fin m, g (i, i) :=
    Finset.sum_bij (fun e _ ↦ e.1) (fun _ _ ↦ Finset.mem_univ _)
      (fun a ha b hb h ↦ Prod.ext h
        (((Finset.mem_filter.mp ha).2.symm.trans h).trans (Finset.mem_filter.mp hb).2))
      (fun i _ ↦ ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
      (fun e he ↦ by
        have h12 : e.1 = e.2 := (Finset.mem_filter.mp he).2
        cases e; dsimp at h12 ⊢; rw [h12])
  calc
    ∑ e : Fin m × Fin m, g e = ∑ e ∈ Slt ∪ Seq ∪ Sgt, g e := by rw [hunion]
    _ = ∑ e ∈ Slt, g e + ∑ e ∈ Seq, g e + ∑ e ∈ Sgt, g e := by
          rw [Finset.sum_union hd2, Finset.sum_union hd1]
    _ = 2 • ∑ e ∈ Slt, g e + ∑ i : Fin m, g (i, i) := by rw [hgt_eq, heq_eq, two_nsmul]; abel

private lemma two_mul_choose_two_add (m : ℕ) : 2 * m.choose 2 + m = m * m := by
  rw [Nat.choose_two_right]
  cases m with
  | zero => simp
  | succ k =>
    obtain ⟨r, hr⟩ := Nat.even_mul_pred_self (k + 1)
    simp only [Nat.add_sub_cancel] at hr ⊢
    have hdiv : (k + 1) * k / 2 = r := by omega
    rw [hdiv]; nlinarith

private lemma card_strictPairs (m : ℕ) :
    Fintype.card {e : Fin m × Fin m // e.1 < e.2} = m.choose 2 := by
  have hsum := sum_prod_eq_two_mul_lt_add_diag (m := m) (fun _ ↦ (1 : ℕ)) (fun _ _ ↦ rfl)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    smul_eq_mul, mul_one, ← Fintype.card_subtype] at hsum
  have hch := two_mul_choose_two_add m
  omega

private noncomputable def strictPairEquiv (m : ℕ) :
    {e : Fin m × Fin m // e.1 < e.2} ≃ Fin (m.choose 2) :=
  Fintype.equivFinOfCardEq (card_strictPairs m)

private def kahnKalaiSign (p : ℕ) (S' : Finset (Fin (4 * p - 1))) (i : Fin (4 * p)) : ℝ :=
  if h : i.val < 4 * p - 1 then (if ⟨i.val, h⟩ ∈ S' then 1 else -1) else 1

/-- Explicit Kahn–Kalai point in `EuclideanSpace ℝ (Fin ((4 * p).choose 2))` associated to a
subset `S' ⊆ Fin (4 * p - 1)`, with coordinates `w_{S'}(i) * w_{S'}(j)` for `0 ≤ i < j < 4 * p`. -/
noncomputable def kahnKalaiPoint (p : ℕ) (S' : Finset (Fin (4 * p - 1))) :
    EuclideanSpace ℝ (Fin ((4 * p).choose 2)) :=
  WithLp.toLp 2 fun idx ↦
    let e := (strictPairEquiv (4 * p)).symm idx
    kahnKalaiSign p S' e.1.1 * kahnKalaiSign p S' e.1.2

/-- The finite Kahn–Kalai configuration in `EuclideanSpace ℝ (Fin ((4 * p).choose 2))`, consisting
of `kahnKalaiPoint p S'` as `S'` ranges over all `(2 * p - 1)`-subsets of `Fin (4 * p - 1)`. -/
noncomputable def kahnKalaiSet (p : ℕ) : Set (EuclideanSpace ℝ (Fin ((4 * p).choose 2))) :=
  (kahnKalaiPoint p) ''
    (((Finset.univ : Finset (Fin (4 * p - 1))).powersetCard (2 * p - 1) :
      Finset (Finset (Fin (4 * p - 1)))) : Set (Finset (Fin (4 * p - 1))))

/-- Definitional unfolding of `kahnKalaiSet`. -/
theorem kahnKalaiSet_def (p : ℕ) :
    kahnKalaiSet p =
      (kahnKalaiPoint p) ''
        (((Finset.univ : Finset (Fin (4 * p - 1))).powersetCard (2 * p - 1) :
          Finset (Finset (Fin (4 * p - 1)))) : Set (Finset (Fin (4 * p - 1)))) := by
  rfl

private lemma kahnKalaiSign_sq (p : ℕ) (S' : Finset (Fin (4 * p - 1))) (i : Fin (4 * p)) :
    kahnKalaiSign p S' i * kahnKalaiSign p S' i = 1 := by
  unfold kahnKalaiSign; split_ifs <;> norm_num

private lemma sum_kahnKalaiSign_mul {p : ℕ} (hp : 1 ≤ p)
    {S' T' : Finset (Fin (4 * p - 1))} (hS : #S' = 2 * p - 1) (hT : #T' = 2 * p - 1) :
    ∑ i : Fin (4 * p), kahnKalaiSign p S' i * kahnKalaiSign p T' i =
      4 * ((#(S' ∩ T') : ℝ) + 1 - (p : ℝ)) := by
  let lastIdx : Fin (4 * p) := ⟨4 * p - 1, by omega⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ lastIdx)]
  have hlast_val : kahnKalaiSign p S' lastIdx * kahnKalaiSign p T' lastIdx = 1 := by
    simp [kahnKalaiSign, lastIdx]
  rw [hlast_val]
  have hsum_erase :
      ∑ i ∈ Finset.univ.erase lastIdx, kahnKalaiSign p S' i * kahnKalaiSign p T' i =
      ∑ j : Fin (4 * p - 1),
        (if j ∈ S' then (1 : ℝ) else -1) * (if j ∈ T' then (1 : ℝ) else -1) :=
    Finset.sum_bij
      (fun i hi ↦ ⟨i.val, by
        have hval : i.val ≠ 4 * p - 1 := fun h ↦ Finset.ne_of_mem_erase hi (Fin.ext h)
        omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ b _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun j _ ↦ ⟨⟨j.val, by omega⟩, Finset.mem_erase.mpr
        ⟨fun h ↦ absurd (congrArg Fin.val h) (ne_of_lt j.isLt), Finset.mem_univ _⟩, Fin.ext rfl⟩)
      (fun i hi ↦ by
        have hlt : i.val < 4 * p - 1 := by
          have hval : i.val ≠ 4 * p - 1 := fun h ↦ Finset.ne_of_mem_erase hi (Fin.ext h)
          omega
        simp [kahnKalaiSign, hlt])
  rw [hsum_erase]
  have hterm : ∀ j : Fin (4 * p - 1),
      (if j ∈ S' then (1 : ℝ) else -1) * (if j ∈ T' then (1 : ℝ) else -1) =
      1 - 2 * (if j ∈ S' then (1 : ℝ) else 0) - 2 * (if j ∈ T' then (1 : ℝ) else 0) +
        4 * (if j ∈ S' ∩ T' then (1 : ℝ) else 0) := fun j ↦ by
    by_cases hjS : j ∈ S' <;> by_cases hjT : j ∈ T' <;>
      simp [hjS, hjT, Finset.mem_inter] <;> ring
  simp_rw [hterm]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Finset.sum_boole,
    Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hS, hT, show ((4 * p - 1 : ℕ) : ℝ) = 4 * (p : ℝ) - 1 by
      rw [Nat.cast_sub (by omega)]; push_cast; ring,
    show ((2 * p - 1 : ℕ) : ℝ) = 2 * (p : ℝ) - 1 by
      rw [Nat.cast_sub (by omega)]; push_cast; ring]
  ring

/-- Exact squared Euclidean distance between two Kahn–Kalai points:
`dist (kahnKalaiPoint p S') (kahnKalaiPoint p T') ^ 2 = 16 * p^2 - 16 * (#(S' ∩ T') + 1 - p)^2`. -/
theorem dist_sq_kahnKalaiPoint {p : ℕ} (hp : 1 ≤ p)
    {S' T' : Finset (Fin (4 * p - 1))} (hS : #S' = 2 * p - 1) (hT : #T' = 2 * p - 1) :
    dist (kahnKalaiPoint p S') (kahnKalaiPoint p T') ^ 2 =
      16 * (p : ℝ) ^ 2 - 16 * ((#(S' ∩ T') : ℝ) + 1 - (p : ℝ)) ^ 2 := by
  have hcoord : ∀ idx : Fin ((4 * p).choose 2),
      dist (kahnKalaiPoint p S' idx) (kahnKalaiPoint p T' idx) ^ 2 =
      2 - 2 * ((kahnKalaiSign p S' ((strictPairEquiv (4 * p)).symm idx).1.1 *
                kahnKalaiSign p S' ((strictPairEquiv (4 * p)).symm idx).1.2) *
               (kahnKalaiSign p T' ((strictPairEquiv (4 * p)).symm idx).1.1 *
                kahnKalaiSign p T' ((strictPairEquiv (4 * p)).symm idx).1.2)) := fun idx ↦ by
    rw [Real.dist_eq, sq_abs]
    simp only [kahnKalaiPoint, WithLp.ofLp_toLp]
    set e := (strictPairEquiv (4 * p)).symm idx
    have h1 : (kahnKalaiSign p S' e.1.1 * kahnKalaiSign p S' e.1.2) ^ 2 = 1 := by
      have ha := kahnKalaiSign_sq p S' e.1.1; have hb := kahnKalaiSign_sq p S' e.1.2; nlinarith
    have h2 : (kahnKalaiSign p T' e.1.1 * kahnKalaiSign p T' e.1.2) ^ 2 = 1 := by
      have ha := kahnKalaiSign_sq p T' e.1.1; have hb := kahnKalaiSign_sq p T' e.1.2; nlinarith
    linear_combination h1 + h2
  let g : Fin (4 * p) × Fin (4 * p) → ℝ := fun e ↦
    (kahnKalaiSign p S' e.1 * kahnKalaiSign p T' e.1) *
      (kahnKalaiSign p S' e.2 * kahnKalaiSign p T' e.2)
  have hsum_equiv :
      ∑ idx : Fin ((4 * p).choose 2),
        (kahnKalaiSign p S' ((strictPairEquiv (4 * p)).symm idx).1.1 *
          kahnKalaiSign p S' ((strictPairEquiv (4 * p)).symm idx).1.2) *
        (kahnKalaiSign p T' ((strictPairEquiv (4 * p)).symm idx).1.1 *
          kahnKalaiSign p T' ((strictPairEquiv (4 * p)).symm idx).1.2) =
      ∑ e ∈ (Finset.univ : Finset (Fin (4 * p) × Fin (4 * p))).filter (fun e ↦ e.1 < e.2),
        g e := by
    refine (Fintype.sum_equiv (strictPairEquiv (4 * p)).symm _
      (fun e : {e : Fin (4 * p) × Fin (4 * p) // e.1 < e.2} ↦ g e.1)
      fun idx ↦ by dsimp only [g]; ring).trans ?_
    exact Finset.sum_bij (fun e _ ↦ e.1)
      (fun e _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun e he ↦ ⟨⟨e, (Finset.mem_filter.mp he).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  have htot := sum_prod_eq_two_mul_lt_add_diag g (fun a b ↦ by dsimp only [g]; ring)
  have hdiag : ∑ i : Fin (4 * p), g (i, i) = ((4 * p : ℕ) : ℝ) := by
    have h1 : ∀ i : Fin (4 * p), g (i, i) = 1 := fun i ↦ by
      dsimp only [g]
      have ha := kahnKalaiSign_sq p S' i; have hb := kahnKalaiSign_sq p T' i; nlinarith
    simp [h1]
  rw [hdiag, two_nsmul] at htot
  have hsq : ∑ e : Fin (4 * p) × Fin (4 * p), g e =
      (∑ i : Fin (4 * p), kahnKalaiSign p S' i * kahnKalaiSign p T' i) ^ 2 := by
    rw [Fintype.sum_prod_type, sq, Finset.sum_mul_sum]
  rw [sum_kahnKalaiSign_mul hp hS hT] at hsq
  have hm_eq : ((4 * p : ℕ) : ℝ) = 4 * (p : ℝ) := by push_cast; ring
  have hchoose_real : ((4 * p).choose 2 : ℝ) * 2 + 4 * (p : ℝ) = (4 * (p : ℝ)) ^ 2 := by
    have hcast : ((2 * (4 * p).choose 2 + 4 * p : ℕ) : ℝ) = (((4 * p) * (4 * p) : ℕ) : ℝ) := by
      exact_mod_cast two_mul_choose_two_add (4 * p)
    push_cast at hcast; linear_combination hcast
  have hdist_expand :
      dist (kahnKalaiPoint p S') (kahnKalaiPoint p T') ^ 2 =
      ((4 * p).choose 2 : ℝ) * 2 -
        2 * ∑ e ∈ (Finset.univ : Finset (Fin (4 * p) × Fin (4 * p))).filter (fun e ↦ e.1 < e.2),
          g e := by
    rw [EuclideanSpace.dist_sq_eq]
    simp_rw [hcoord, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hsum_equiv]
  calc
    dist (kahnKalaiPoint p S') (kahnKalaiPoint p T') ^ 2
        = ((4 * p).choose 2 : ℝ) * 2 -
            2 * ∑ e ∈ (Finset.univ : Finset (Fin (4 * p) × Fin (4 * p))).filter
              (fun e ↦ e.1 < e.2), g e := hdist_expand
    _ = ((4 * p).choose 2 : ℝ) * 2 + ((4 * p : ℕ) : ℝ) - ∑ e : Fin (4 * p) × Fin (4 * p), g e := by
          linear_combination htot
    _ = (4 * (p : ℝ)) ^ 2 - (4 * ((#(S' ∩ T') : ℝ) + 1 - (p : ℝ))) ^ 2 := by
          rw [hm_eq, hchoose_real, hsq]
    _ = 16 * (p : ℝ) ^ 2 - 16 * ((#(S' ∩ T') : ℝ) + 1 - (p : ℝ)) ^ 2 := by ring

/-- The Kahn–Kalai configuration `kahnKalaiSet p` has exact diameter `4 * p` for every `p ≥ 2`. -/
theorem diam_kahnKalaiSet {p : ℕ} (hp : 2 ≤ p) :
    Metric.diam (kahnKalaiSet p) = 4 * (p : ℝ) := by
  have hp1 : 1 ≤ p := by omega
  refine le_antisymm ?_ ?_
  · refine Metric.diam_le_of_forall_dist_le (by positivity) ?_
    rintro _ ⟨S', hS', rfl⟩ _ ⟨T', hT', rfl⟩
    have hsq := dist_sq_kahnKalaiPoint hp1 (Finset.mem_powersetCard.mp hS').2
      (Finset.mem_powersetCard.mp hT').2
    have hnn : 0 ≤ 16 * ((#(S' ∩ T') : ℝ) + 1 - (p : ℝ)) ^ 2 := by positivity
    nlinarith [dist_nonneg (x := kahnKalaiPoint p S') (y := kahnKalaiPoint p T')]
  · let S' : Finset (Fin (4 * p - 1)) := prefixFinset (4 * p - 1) (2 * p - 1)
    let T1 : Finset (Fin (4 * p - 1)) := prefixFinset (4 * p - 1) (p - 1)
    let T2 : Finset (Fin (4 * p - 1)) :=
      Finset.univ.filter fun i : Fin (4 * p - 1) ↦ 2 * p - 1 ≤ i.val ∧ i.val < 3 * p - 1
    let T' : Finset (Fin (4 * p - 1)) := T1 ∪ T2
    have hcardS' : #S' = 2 * p - 1 := card_prefixFinset (by omega)
    have hT_disj : Disjoint T1 T2 := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hc2 : #T2 = p := by
      have hbij : #T2 = #(Finset.univ : Finset (Fin p)) :=
        Finset.card_bij
          (fun i hi ↦ ⟨i.val - (2 * p - 1), by have := (Finset.mem_filter.mp hi).2; omega⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun a ha b hb h ↦ by
            have h1 := (Finset.mem_filter.mp ha).2
            have h2 := (Finset.mem_filter.mp hb).2
            have hv : a.val - (2 * p - 1) = b.val - (2 * p - 1) := by
              simpa using congrArg Fin.val h
            exact Fin.ext (by omega))
          (fun j _ ↦ ⟨⟨2 * p - 1 + j.val, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩,
            Fin.ext (by dsimp; omega)⟩)
      simpa using hbij
    have hcardT' : #T' = 2 * p - 1 := by
      rw [Finset.card_union_of_disjoint hT_disj, card_prefixFinset (by omega), hc2]; omega
    have hcard_inter : #(S' ∩ T') = p - 1 := by
      have hinter : S' ∩ T' = T1 := by
        ext i; simp only [S', T', T1, T2, prefixFinset, Finset.mem_inter, Finset.mem_union,
          Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [hinter]; exact card_prefixFinset (by omega)
    have hdist_eq : dist (kahnKalaiPoint p S') (kahnKalaiPoint p T') = 4 * (p : ℝ) := by
      have hsq := dist_sq_kahnKalaiPoint hp1 hcardS' hcardT'
      rw [hcard_inter, Nat.cast_sub hp1, Nat.cast_one] at hsq
      nlinarith [dist_nonneg (x := kahnKalaiPoint p S') (y := kahnKalaiPoint p T')]
    rw [← hdist_eq]
    exact Metric.dist_le_diam_of_mem
      (Set.Finite.isBounded (Set.Finite.image _ (Finset.finite_toSet _)))
      ⟨S', Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcardS'⟩), rfl⟩
      ⟨T', Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcardT'⟩), rfl⟩

/-- Any Borsuk partition of `kahnKalaiSet p` into `c` pieces satisfies the Frankl–Wilson lower
bound `(4 * p - 1).choose (2 * p - 1) ≤ c * (4 * p - 1).choose (p - 1)`. -/
theorem card_le_mul_of_isBorsukPartition_kahnKalaiSet {p c : ℕ} [Fact p.Prime]
    (hpart : PaperLib.EuclideanSpace.IsBorsukPartition (kahnKalaiSet p) c) :
    (4 * p - 1).choose (2 * p - 1) ≤ c * (4 * p - 1).choose (p - 1) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp1 : 1 ≤ p := by omega
  have hbdd : Bornology.IsBounded (kahnKalaiSet p) :=
    Set.Finite.isBounded (Set.Finite.image _ (Finset.finite_toSet _))
  have hdiam : Metric.diam (kahnKalaiSet p) = 4 * (p : ℝ) := diam_kahnKalaiSet hp2
  obtain ⟨C, _, hU, hC_diam⟩ := (PaperLib.EuclideanSpace.isBorsukPartition_iff _ _).mp hpart
  classical
  have hmem_ex : ∀ A : ↥((Finset.univ : Finset (Fin (4 * p - 1))).powersetCard (2 * p - 1)),
      ∃ j : Fin c, kahnKalaiPoint p A.1 ∈ C j := fun A ↦ by
    have hmem : kahnKalaiPoint p A.1 ∈ kahnKalaiSet p := ⟨A.1, A.2, rfl⟩
    rw [← hU] at hmem; exact Set.mem_iUnion.mp hmem
  let χ : ↥((Finset.univ : Finset (Fin (4 * p - 1))).powersetCard (2 * p - 1)) → Fin c :=
    fun A ↦ (hmem_ex A).choose
  refine frankl_wilson_forbidden_inter_coloring_bound χ fun A B _ hinter hχ ↦ ?_
  set j := χ A
  have hCj_bdd : Bornology.IsBounded (C j) :=
    hbdd.subset (by rw [← hU]; exact Set.subset_iUnion C j)
  have hle_diam : dist (kahnKalaiPoint p A.1) (kahnKalaiPoint p B.1) ≤ Metric.diam (C j) :=
    Metric.dist_le_diam_of_mem hCj_bdd (hmem_ex A).choose_spec (hχ ▸ (hmem_ex B).choose_spec)
  have hsq := dist_sq_kahnKalaiPoint hp1 (Finset.mem_powersetCard.mp A.2).2
    (Finset.mem_powersetCard.mp B.2).2
  rw [hinter, Nat.cast_sub hp1, Nat.cast_one] at hsq
  have hdist : dist (kahnKalaiPoint p A.1) (kahnKalaiPoint p B.1) = 4 * (p : ℝ) := by
    nlinarith [dist_nonneg (x := kahnKalaiPoint p A.1) (y := kahnKalaiPoint p B.1)]
  have hlt := hC_diam j
  rw [hdiam] at hlt
  linarith

/-- **Kahn–Kalai General Borsuk Lower Bound**: for every prime `p`, the Borsuk number in dimension
`d = (4 * p).choose 2` satisfies
`(4 * p - 1).choose (2 * p - 1) ≤ borsukNumber ((4 * p).choose 2) * (4 * p - 1).choose (p - 1)`. -/
theorem kahn_kalai_borsukNumber_lower_bound {p : ℕ} [Fact p.Prime] :
    (4 * p - 1).choose (2 * p - 1) ≤
      PaperLib.EuclideanSpace.borsukNumber ((4 * p).choose 2) * (4 * p - 1).choose (p - 1) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hbdd : Bornology.IsBounded (kahnKalaiSet p) :=
    Set.Finite.isBounded (Set.Finite.image _ (Finset.finite_toSet _))
  have hdiam_pos : 0 < Metric.diam (kahnKalaiSet p) := by rw [diam_kahnKalaiSet hp2]; positivity
  exact card_le_mul_of_isBorsukPartition_kahnKalaiSet
    ((PaperLib.EuclideanSpace.mem_borsukAdmissibleSet_iff _ _).mp
      (PaperLib.EuclideanSpace.borsukNumber_mem_borsukAdmissibleSet _)
      (kahnKalaiSet p) hbdd hdiam_pos)

/-- Fast ratio identity for consecutive binomial coefficients. -/
private lemma choose_add_mul_prod (n k m : ℕ) :
    n.choose (k + m) * (∏ i ∈ Finset.range m, (k + 1 + i)) =
      n.choose k * (∏ i ∈ Finset.range m, (n - k - i)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ, show k + (m + 1) = k + m + 1 by omega]
    have hstep := Nat.choose_succ_right_eq n (k + m)
    rw [show n - (k + m) = n - k - m by omega] at hstep
    calc
      n.choose (k + m + 1) * ((∏ i ∈ Finset.range m, (k + 1 + i)) * (k + 1 + m))
          = (n.choose (k + m + 1) * (k + m + 1)) * (∏ i ∈ Finset.range m, (k + 1 + i)) := by ring
      _ = (n.choose (k + m) * (n - k - m)) * (∏ i ∈ Finset.range m, (k + 1 + i)) := by rw [hstep]
      _ = (n.choose (k + m) * (∏ i ∈ Finset.range m, (k + 1 + i))) * (n - k - m) := by ring
      _ = (n.choose k * (∏ i ∈ Finset.range m, (n - k - i))) * (n - k - m) := by rw [ih]
      _ = n.choose k * ((∏ i ∈ Finset.range m, (n - k - i)) * (n - k - m)) := by ring

/-- **Kahn–Kalai Constructive Counterexample to Borsuk's Conjecture**: in dimension `d = 1326`
(corresponding to `p = 13`, `(4 * 13).choose 2 = 1326`), `kahnKalaiSet 13` is bounded, has positive
diameter `52`, admits no `1327`-part Borsuk partition, and witnesses
`1326 + 1 < PaperLib.EuclideanSpace.borsukNumber 1326`. -/
theorem borsuk_kahn_kalai_constructive_witness :
    ∃ (d : ℕ) (X : Set (EuclideanSpace ℝ (Fin d))),
      d = 1326 ∧ Bornology.IsBounded X ∧ 0 < Metric.diam X ∧
      ¬ PaperLib.EuclideanSpace.IsBorsukPartition X (d + 1) ∧
      d + 1 < PaperLib.EuclideanSpace.borsukNumber d := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  have hlb := kahn_kalai_borsukNumber_lower_bound (p := 13)
  have hd_eq : (4 * 13).choose 2 = 1326 := by decide
  have hstrict : 1327 * (51 : ℕ).choose 12 < (51 : ℕ).choose 25 := by
    have hprod := choose_add_mul_prod 51 12 13
    have hpos_ch : 0 < (51 : ℕ).choose 12 := Nat.choose_pos (by omega)
    have hnum : 1327 * (∏ i ∈ Finset.range 13, (12 + 1 + i)) <
        ∏ i ∈ Finset.range 13, (51 - 12 - i) := by decide
    have hcmp : (1327 * (51 : ℕ).choose 12) * (∏ i ∈ Finset.range 13, (12 + 1 + i)) <
        (51 : ℕ).choose 25 * (∏ i ∈ Finset.range 13, (12 + 1 + i)) := by
      calc
        (1327 * (51 : ℕ).choose 12) * (∏ i ∈ Finset.range 13, (12 + 1 + i))
            = (51 : ℕ).choose 12 * (1327 * (∏ i ∈ Finset.range 13, (12 + 1 + i))) := by ring
        _ < (51 : ℕ).choose 12 * (∏ i ∈ Finset.range 13, (51 - 12 - i)) :=
            Nat.mul_lt_mul_of_pos_left hnum hpos_ch
        _ = (51 : ℕ).choose 25 * (∏ i ∈ Finset.range 13, (12 + 1 + i)) := hprod.symm
    exact Nat.lt_of_mul_lt_mul_right hcmp
  have hgt : 1326 + 1 < PaperLib.EuclideanSpace.borsukNumber ((4 * 13).choose 2) := by
    by_contra hle; push Not at hle
    have h1 : (51 : ℕ).choose 25 ≤ 1327 * (51 : ℕ).choose 12 :=
      le_trans hlb (Nat.mul_le_mul_right _ hle)
    omega
  refine ⟨(4 * 13).choose 2, kahnKalaiSet 13, hd_eq,
    Set.Finite.isBounded (Set.Finite.image _ (Finset.finite_toSet _)),
    by rw [diam_kahnKalaiSet (by omega)]; positivity,
    fun hpart ↦ by
      have hcol := card_le_mul_of_isBorsukPartition_kahnKalaiSet hpart
      rw [hd_eq] at hcol
      change (51 : ℕ).choose 25 ≤ 1327 * (51 : ℕ).choose 12 at hcol; omega,
    by rw [hd_eq] at hgt ⊢; exact hgt⟩

end Finset.ExtremalSetToolkit

end
