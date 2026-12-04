module

public import PaperLib.Data.Finset.KoszulSign
public import Mathlib.Algebra.Module.Pi

/-!
# Coordinate Exterior Multiplication, Interior Contraction, and Canonical Anticommutation

This module formalizes coordinate left exterior multiplication (`OrderEmbedding.wedgeCoord`) and
interior contraction (`OrderEmbedding.contractCoord`) on strictly increasing multi-index
coefficient tables `(Fin k ↪o α) → R` over an arbitrary ring `R`:

- **Left `R`-linearity (`OrderEmbedding.wedgeCoordLinearMap`,
  `OrderEmbedding.contractCoordLinearMap`)**: additive and left `R`-linear structure of coordinate
  exterior multiplication and interior contraction over any ring `R` (not assumed commutative).
- **Single-term evaluation, nilpotency, and graded anticommutativity**: exact Koszul-sign
  evaluation and vanishing lemmas, exterior and interior nilpotency (`ε_a ∘ ε_a = 0`,
  `ι_a ∘ ι_a = 0`), and graded anticommutativity (`ε_a ∘ ε_b + ε_b ∘ ε_a = 0`,
  `ι_a ∘ ι_b + ι_b ∘ ι_a = 0`).
- **Euler degree/co-degree identities and Canonical Anticommutation Relations (CAR)**:
  `∑_a ε_a (ι_a c) σ = (k + 1) c σ`, `∑_a ι_a (ε_a c) τ = (|α| - k) c τ`, and
  `ι_a (ε_b c) τ + ε_b (ι_a c) τ = δ_{a, b} c τ`, together with non-vanishing operator witnesses on
  nonempty finite linear orders over nontrivial rings.

## Main declarations

- `OrderEmbedding.wedgeCoord`, `OrderEmbedding.wedgeCoordLinearMap`,
  `OrderEmbedding.contractCoord`, `OrderEmbedding.contractCoordLinearMap`: coordinate exterior
  multiplication and interior contraction operators and their bundled left `R`-linear maps.
- `OrderEmbedding.wedgeCoord_wedgeCoord_self`, `OrderEmbedding.wedgeCoord_wedgeCoord_add_comm`,
  `OrderEmbedding.contractCoord_contractCoord_self`,
  `OrderEmbedding.contractCoord_contractCoord_add_comm`: exterior and interior nilpotency and
  anticommutativity.
- `OrderEmbedding.sum_wedgeCoord_contractCoord`, `OrderEmbedding.sum_contractCoord_wedgeCoord`,
  `OrderEmbedding.contractCoord_wedgeCoord_add_wedgeCoord_contractCoord`,
  `OrderEmbedding.exists_wedgeCoord_ne_zero_and_contractCoord_ne_zero`: Euler degree and co-degree
  identities, canonical anticommutation relation (CAR), and non-zero operator witnesses.
-/

@[expose] public section

open scoped Finset

namespace OrderEmbedding

private lemma neg_one_pow_mul_comm {R : Type*} [Monoid R] [HasDistribNeg R] (n : ℕ) (r : R) :
    (-1 : R) ^ n * r = r * (-1 : R) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : (-1 : R) * r = r * (-1 : R) := by simp
    calc
      (-1 : R) ^ (n + 1) * r = (-1 : R) ^ n * ((-1 : R) * r) := by rw [pow_succ, mul_assoc]
      _ = ((-1 : R) ^ n * r) * (-1 : R) := by rw [h1, ← mul_assoc]
      _ = r * (-1 : R) ^ (n + 1) := by rw [ih, mul_assoc, ← pow_succ]

section WedgeCoord

variable {α R : Type*} [LinearOrder α] [Ring R]

/-- Coordinate left exterior multiplication at index `a : α` on multi-index coefficient tables
`c : (Fin k ↪o α) → R`. -/
def wedgeCoord {k : ℕ} (a : α) (c : (Fin k ↪o α) → R) : (Fin (k + 1) ↪o α) → R :=
  fun σ ↦ ∑ j : Fin (k + 1), if σ j = a then (-1 : R) ^ j.1 * c (σ.omitIndex j) else 0

/-- Definitional unfolding of `OrderEmbedding.wedgeCoord`. -/
lemma wedgeCoord_def {k : ℕ} (a : α) (c : (Fin k ↪o α) → R) :
    wedgeCoord a c =
      fun σ ↦ ∑ j : Fin (k + 1), if σ j = a then (-1 : R) ^ j.1 * c (σ.omitIndex j) else 0 :=
  rfl

/-- Pointwise evaluation of `OrderEmbedding.wedgeCoord` at `σ : Fin (k + 1) ↪o α`. -/
@[grind =]
lemma wedgeCoord_apply {k : ℕ} (a : α) (c : (Fin k ↪o α) → R) (σ : Fin (k + 1) ↪o α) :
    wedgeCoord a c σ =
      ∑ j : Fin (k + 1), if σ j = a then (-1 : R) ^ j.1 * c (σ.omitIndex j) else 0 :=
  rfl

/-- Coordinate exterior multiplication maps the zero coefficient table to zero. -/
@[simp, grind =]
lemma wedgeCoord_zero {k : ℕ} (a : α) :
    wedgeCoord a (0 : (Fin k ↪o α) → R) = 0 := by
  ext σ
  simp [wedgeCoord_apply]

/-- Coordinate exterior multiplication commutes with negation of coefficient tables. -/
@[simp, grind =]
lemma wedgeCoord_neg {k : ℕ} (a : α) (c : (Fin k ↪o α) → R) :
    wedgeCoord a (-c) = -wedgeCoord a c := by
  ext σ
  simp only [wedgeCoord_apply, Pi.neg_apply, mul_neg, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp

/-- Coordinate exterior multiplication distributes over addition of coefficient tables. -/
@[simp, grind =]
lemma wedgeCoord_add {k : ℕ} (a : α) (c₁ c₂ : (Fin k ↪o α) → R) :
    wedgeCoord a (c₁ + c₂) = wedgeCoord a c₁ + wedgeCoord a c₂ := by
  ext σ
  simp only [wedgeCoord_apply, Pi.add_apply, mul_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp

/-- Coordinate exterior multiplication distributes over subtraction of coefficient tables. -/
@[simp, grind =]
lemma wedgeCoord_sub {k : ℕ} (a : α) (c₁ c₂ : (Fin k ↪o α) → R) :
    wedgeCoord a (c₁ - c₂) = wedgeCoord a c₁ - wedgeCoord a c₂ := by
  rw [sub_eq_add_neg, wedgeCoord_add, wedgeCoord_neg, ← sub_eq_add_neg]

/-- Coordinate exterior multiplication commutes with left `R`-scalar multiplication of coefficient
tables. -/
@[simp, grind =]
lemma wedgeCoord_smul {k : ℕ} (a : α) (r : R) (c : (Fin k ↪o α) → R) :
    wedgeCoord a (r • c) = r • wedgeCoord a c := by
  ext σ
  simp only [wedgeCoord_apply, Pi.smul_apply, smul_eq_mul]
  let mulL : R →+ R := ⟨⟨(r * ·), mul_zero r⟩, mul_add r⟩
  change _ = mulL _
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change _ = r * _
  split_ifs
  · rw [← mul_assoc, neg_one_pow_mul_comm, mul_assoc]
  · rw [mul_zero]

/-- Bundled `R`-linear coordinate exterior multiplication map on multi-index coefficient tables. -/
def wedgeCoordLinearMap {k : ℕ} (a : α) :
    ((Fin k ↪o α) → R) →ₗ[R] ((Fin (k + 1) ↪o α) → R) where
  toFun := wedgeCoord a
  map_add' := wedgeCoord_add a
  map_smul' r c := by
    rw [RingHom.id_apply]
    exact wedgeCoord_smul a r c

/-- Applying `OrderEmbedding.wedgeCoordLinearMap` evaluates `OrderEmbedding.wedgeCoord`. -/
@[simp, grind =]
lemma wedgeCoordLinearMap_apply {k : ℕ} (a : α) (c : (Fin k ↪o α) → R) :
    wedgeCoordLinearMap a c = wedgeCoord a c :=
  rfl

/-- Evaluating `wedgeCoord (σ j) c` at `σ` picks out `c (σ.omitIndex j)` weighted by the Koszul
sign `σ.rangeFinset.koszulSign (σ j)`. -/
lemma wedgeCoord_apply_of_eq {k : ℕ} (c : (Fin k ↪o α) → R) (σ : Fin (k + 1) ↪o α)
    (j : Fin (k + 1)) :
    wedgeCoord (σ j) c σ = σ.rangeFinset.koszulSign (σ j) * c (σ.omitIndex j) := by
  rw [Finset.koszulSign_rangeFinset_apply, wedgeCoord_apply, Finset.sum_eq_single j]
  · rw [ite_eq_left rfl]
  · intro j' _ hj'
    exact ite_eq_right (σ.injective.ne hj')
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- Evaluating `wedgeCoord (σ j) c` at `σ` picks out `(-1) ^ j.1 * c (σ.omitIndex j)`. -/
lemma wedgeCoord_apply_of_eq_neg_one_pow {k : ℕ} (c : (Fin k ↪o α) → R) (σ : Fin (k + 1) ↪o α)
    (j : Fin (k + 1)) :
    wedgeCoord (σ j) c σ = (-1 : R) ^ j.1 * c (σ.omitIndex j) := by
  rw [wedgeCoord_apply_of_eq, Finset.koszulSign_rangeFinset_apply]

/-- Evaluating `wedgeCoord a c` at `σ` vanishes whenever `a ∉ σ.rangeFinset`. -/
lemma wedgeCoord_apply_of_notMem {k : ℕ} (c : (Fin k ↪o α) → R) (σ : Fin (k + 1) ↪o α) {a : α}
    (ha : a ∉ σ.rangeFinset) :
    wedgeCoord a c σ = 0 := by
  rw [wedgeCoord_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hne : σ j ≠ a := fun h ↦ ha (h ▸ (mem_rangeFinset_iff σ (σ j)).mpr ⟨j, rfl⟩)
  exact ite_eq_right hne

/-- Exterior nilpotency: applying `wedgeCoord a` twice in succession vanishes identically. -/
@[simp]
theorem wedgeCoord_wedgeCoord_self {k : ℕ} (a : α) (c : (Fin k ↪o α) → R) :
    wedgeCoord a (wedgeCoord a c) = 0 := by
  ext σ
  rw [Pi.zero_apply]
  by_cases ha : a ∈ σ.rangeFinset
  · obtain ⟨j, rfl⟩ := (mem_rangeFinset_iff σ a).mp ha
    rw [wedgeCoord_apply_of_eq,
      wedgeCoord_apply_of_notMem c (σ.omitIndex j) (apply_notMem_rangeFinset_omitIndex σ j),
      mul_zero]
  · exact wedgeCoord_apply_of_notMem (wedgeCoord a c) σ ha

private lemma wedgeCoord_wedgeCoord_apply_of_notMem_right {k : ℕ} {a b : α}
    (c : (Fin k ↪o α) → R) (σ : Fin (k + 2) ↪o α) (hb : b ∉ σ.rangeFinset) :
    wedgeCoord a (wedgeCoord b c) σ = 0 := by
  by_cases ha : a ∈ σ.rangeFinset
  · obtain ⟨j, rfl⟩ := (mem_rangeFinset_iff σ a).mp ha
    have hb' : b ∉ (σ.omitIndex j).rangeFinset := by
      rw [rangeFinset_omitIndex]
      exact fun h ↦ hb (Finset.mem_of_mem_erase h)
    rw [wedgeCoord_apply_of_eq, wedgeCoord_apply_of_notMem c (σ.omitIndex j) hb', mul_zero]
  · exact wedgeCoord_apply_of_notMem (wedgeCoord b c) σ ha

/-- Grassmann exterior anticommutativity: `wedgeCoord a` and `wedgeCoord b` anticommute for all
indices `a, b : α`. -/
theorem wedgeCoord_wedgeCoord_add_comm {k : ℕ} (a b : α) (c : (Fin k ↪o α) → R) :
    wedgeCoord a (wedgeCoord b c) + wedgeCoord b (wedgeCoord a c) = 0 := by
  by_cases hab : a = b
  · subst hab
    simp only [wedgeCoord_wedgeCoord_self, add_zero]
  · ext σ
    rw [Pi.add_apply, Pi.zero_apply]
    by_cases ha : a ∈ σ.rangeFinset
    · by_cases hb : b ∈ σ.rangeFinset
      · obtain ⟨j_a, hja⟩ := (mem_rangeFinset_iff σ a).mp ha
        obtain ⟨j_b, hjb⟩ := (mem_rangeFinset_iff σ b).mp hb
        have hb' : b ∈ (σ.omitIndex j_a).rangeFinset := by
          rw [rangeFinset_omitIndex, hja]
          exact Finset.mem_erase.mpr ⟨Ne.symm hab, hb⟩
        have ha' : a ∈ (σ.omitIndex j_b).rangeFinset := by
          rw [rangeFinset_omitIndex, hjb]
          exact Finset.mem_erase.mpr ⟨hab, ha⟩
        obtain ⟨i_b, hib⟩ := (mem_rangeFinset_iff (σ.omitIndex j_a) b).mp hb'
        obtain ⟨i_a, hia⟩ := (mem_rangeFinset_iff (σ.omitIndex j_b) a).mp ha'
        have homit : (σ.omitIndex j_a).omitIndex i_b = (σ.omitIndex j_b).omitIndex i_a := by
          apply (rangeFinset_eq_iff _ _).mp
          rw [rangeFinset_omitIndex, hib, rangeFinset_omitIndex, hja,
            rangeFinset_omitIndex, hia, rangeFinset_omitIndex, hjb, Finset.erase_right_comm]
        have h1 : wedgeCoord a (wedgeCoord b c) σ =
            (σ.rangeFinset.koszulSign a * (σ.rangeFinset.erase a).koszulSign b) *
              c ((σ.omitIndex j_b).omitIndex i_a) := by
          conv_lhs => rw [← hja, wedgeCoord_apply_of_eq, ← hib, wedgeCoord_apply_of_eq]
          rw [hib, homit, rangeFinset_omitIndex, hja, ← mul_assoc]
        have h2 : wedgeCoord b (wedgeCoord a c) σ =
            (σ.rangeFinset.koszulSign b * (σ.rangeFinset.erase b).koszulSign a) *
              c ((σ.omitIndex j_b).omitIndex i_a) := by
          conv_lhs => rw [← hjb, wedgeCoord_apply_of_eq, ← hia, wedgeCoord_apply_of_eq]
          rw [hia, rangeFinset_omitIndex, hjb, ← mul_assoc]
        rw [h1, h2, ← add_mul, Finset.koszulSign_erase_erase_anticomm ha hb hab, zero_mul]
      · rw [wedgeCoord_wedgeCoord_apply_of_notMem_right c σ hb,
          wedgeCoord_apply_of_notMem (wedgeCoord a c) σ hb, add_zero]
    · rw [wedgeCoord_apply_of_notMem (wedgeCoord b c) σ ha,
        wedgeCoord_wedgeCoord_apply_of_notMem_right c σ ha, add_zero]

end WedgeCoord

section ContractCoord

variable {α R : Type*} [Fintype α] [LinearOrder α] [Ring R]

/-- Coordinate interior contraction at index `a : α` on multi-index coefficient tables
`c : (Fin (k + 1) ↪o α) → R`. -/
noncomputable def contractCoord {k : ℕ} (a : α) (c : (Fin (k + 1) ↪o α) → R) :
    (Fin k ↪o α) → R :=
  fun τ ↦ ∑ σ : Fin (k + 1) ↪o α, ∑ j : Fin (k + 1),
    if σ.omitIndex j = τ ∧ σ j = a then (-1 : R) ^ j.1 * c σ else 0

/-- Definitional unfolding of `OrderEmbedding.contractCoord`. -/
lemma contractCoord_def {k : ℕ} (a : α) (c : (Fin (k + 1) ↪o α) → R) :
    contractCoord a c =
      fun τ ↦ ∑ σ : Fin (k + 1) ↪o α, ∑ j : Fin (k + 1),
        if σ.omitIndex j = τ ∧ σ j = a then (-1 : R) ^ j.1 * c σ else 0 :=
  rfl

/-- Pointwise evaluation of `OrderEmbedding.contractCoord` at `τ : Fin k ↪o α`. -/
@[grind =]
lemma contractCoord_apply {k : ℕ} (a : α) (c : (Fin (k + 1) ↪o α) → R) (τ : Fin k ↪o α) :
    contractCoord a c τ =
      ∑ σ : Fin (k + 1) ↪o α, ∑ j : Fin (k + 1),
        if σ.omitIndex j = τ ∧ σ j = a then (-1 : R) ^ j.1 * c σ else 0 :=
  rfl

/-- Coordinate interior contraction maps the zero coefficient table to zero. -/
@[simp, grind =]
lemma contractCoord_zero {k : ℕ} (a : α) :
    contractCoord a (0 : (Fin (k + 1) ↪o α) → R) = 0 := by
  ext τ
  simp [contractCoord_apply]

/-- Coordinate interior contraction commutes with negation of coefficient tables. -/
@[simp, grind =]
lemma contractCoord_neg {k : ℕ} (a : α) (c : (Fin (k + 1) ↪o α) → R) :
    contractCoord a (-c) = -contractCoord a c := by
  ext τ
  simp only [contractCoord_apply, Pi.neg_apply, mul_neg, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp

/-- Coordinate interior contraction distributes over addition of coefficient tables. -/
@[simp, grind =]
lemma contractCoord_add {k : ℕ} (a : α) (c₁ c₂ : (Fin (k + 1) ↪o α) → R) :
    contractCoord a (c₁ + c₂) = contractCoord a c₁ + contractCoord a c₂ := by
  ext τ
  simp only [contractCoord_apply, Pi.add_apply, mul_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp

/-- Coordinate interior contraction distributes over subtraction of coefficient tables. -/
@[simp, grind =]
lemma contractCoord_sub {k : ℕ} (a : α) (c₁ c₂ : (Fin (k + 1) ↪o α) → R) :
    contractCoord a (c₁ - c₂) = contractCoord a c₁ - contractCoord a c₂ := by
  rw [sub_eq_add_neg, contractCoord_add, contractCoord_neg, ← sub_eq_add_neg]

/-- Coordinate interior contraction commutes with left `R`-scalar multiplication of coefficient
tables. -/
@[simp, grind =]
lemma contractCoord_smul {k : ℕ} (a : α) (r : R) (c : (Fin (k + 1) ↪o α) → R) :
    contractCoord a (r • c) = r • contractCoord a c := by
  ext τ
  simp only [contractCoord_apply, Pi.smul_apply, smul_eq_mul]
  let mulL : R →+ R := ⟨⟨(r * ·), mul_zero r⟩, mul_add r⟩
  change _ = mulL _
  rw [map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change _ = r * _
  split_ifs
  · rw [← mul_assoc, neg_one_pow_mul_comm, mul_assoc]
  · rw [mul_zero]

/-- Bundled `R`-linear coordinate interior contraction map on multi-index coefficient tables. -/
noncomputable def contractCoordLinearMap {k : ℕ} (a : α) :
    ((Fin (k + 1) ↪o α) → R) →ₗ[R] ((Fin k ↪o α) → R) where
  toFun := contractCoord a
  map_add' := contractCoord_add a
  map_smul' r c := by
    rw [RingHom.id_apply]
    exact contractCoord_smul a r c

/-- Applying `OrderEmbedding.contractCoordLinearMap` evaluates `OrderEmbedding.contractCoord`. -/
@[simp, grind =]
lemma contractCoordLinearMap_apply {k : ℕ} (a : α) (c : (Fin (k + 1) ↪o α) → R) :
    contractCoordLinearMap a c = contractCoord a c :=
  rfl

/-- Evaluating `contractCoord a c` at `τ` vanishes whenever `a ∈ τ.rangeFinset`. -/
lemma contractCoord_apply_of_mem {k : ℕ} (c : (Fin (k + 1) ↪o α) → R) (τ : Fin k ↪o α) {a : α}
    (ha : a ∈ τ.rangeFinset) :
    contractCoord a c τ = 0 := by
  rw [contractCoord_apply]
  refine Finset.sum_eq_zero fun σ _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩
    exact absurd ha (apply_notMem_rangeFinset_omitIndex σ j)
  · rfl

/-- Evaluating `contractCoord (σ j) c` at `σ.omitIndex j` picks out `c σ` weighted by the Koszul
sign `(σ.omitIndex j).rangeFinset.koszulSign (σ j)`. -/
lemma contractCoord_omitIndex_apply {k : ℕ} (c : (Fin (k + 1) ↪o α) → R) (σ : Fin (k + 1) ↪o α)
    (j : Fin (k + 1)) :
    contractCoord (σ j) c (σ.omitIndex j) =
      (σ.omitIndex j).rangeFinset.koszulSign (σ j) * c σ := by
  rw [rangeFinset_omitIndex, Finset.koszulSign_erase_self, Finset.koszulSign_rangeFinset_apply]
  simp only [contractCoord_apply, omitIndex_apply_eq_iff]
  rw [Finset.sum_eq_single σ]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'
      simp [hj']
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  · intro σ' _ hσ'
    exact Finset.sum_eq_zero fun j' _ ↦ by simp [hσ']
  · intro hσ
    exact absurd (Finset.mem_univ σ) hσ

/-- If `σ.omitIndex j = τ` and `σ j = a`, then `contractCoord a c τ` equals
`τ.rangeFinset.koszulSign a * c σ`. -/
lemma contractCoord_apply_of_omitIndex_eq {k : ℕ} (c : (Fin (k + 1) ↪o α) → R)
    {σ : Fin (k + 1) ↪o α} {j : Fin (k + 1)} {τ : Fin k ↪o α} {a : α}
    (hτ : σ.omitIndex j = τ) (ha : σ j = a) :
    contractCoord a c τ = τ.rangeFinset.koszulSign a * c σ := by
  subst hτ ha
  exact contractCoord_omitIndex_apply c σ j

/-- If `σ.omitIndex j = τ` and `σ j = a`, then `contractCoord a c τ` equals
`(-1) ^ j.1 * c σ`. -/
lemma contractCoord_apply_of_omitIndex_eq_neg_one_pow {k : ℕ} (c : (Fin (k + 1) ↪o α) → R)
    {σ : Fin (k + 1) ↪o α} {j : Fin (k + 1)} {τ : Fin k ↪o α} {a : α}
    (hτ : σ.omitIndex j = τ) (ha : σ j = a) :
    contractCoord a c τ = (-1 : R) ^ j.1 * c σ := by
  rw [contractCoord_apply_of_omitIndex_eq c hτ ha,
    Finset.koszulSign_eq_neg_one_pow_of_omitIndex_eq hτ ha]

/-- Interior nilpotency: applying `contractCoord a` twice in succession vanishes identically. -/
@[simp]
theorem contractCoord_contractCoord_self {k : ℕ} (a : α) (c : (Fin (k + 2) ↪o α) → R) :
    contractCoord a (contractCoord a c) = 0 := by
  ext τ
  rw [Pi.zero_apply]
  by_cases ha : a ∈ τ.rangeFinset
  · exact contractCoord_apply_of_mem (contractCoord a c) τ ha
  · obtain ⟨σ, j, hτ, rfl⟩ := exists_omitIndex_eq_of_notMem τ ha
    rw [← hτ, contractCoord_omitIndex_apply,
      contractCoord_apply_of_mem c σ ((mem_rangeFinset_iff σ (σ j)).mpr ⟨j, rfl⟩), mul_zero]

private lemma contractCoord_contractCoord_apply_of_mem_right {k : ℕ} {a b : α}
    (c : (Fin (k + 2) ↪o α) → R) (τ : Fin k ↪o α) (hb : b ∈ τ.rangeFinset) :
    contractCoord a (contractCoord b c) τ = 0 := by
  by_cases ha : a ∈ τ.rangeFinset
  · exact contractCoord_apply_of_mem (contractCoord b c) τ ha
  · obtain ⟨σ, j, hτ, rfl⟩ := exists_omitIndex_eq_of_notMem τ ha
    have hb' : b ∈ σ.rangeFinset := by
      rw [← insert_apply_rangeFinset_omitIndex σ j, hτ]
      exact Finset.mem_insert_of_mem hb
    rw [← hτ, contractCoord_omitIndex_apply, contractCoord_apply_of_mem c σ hb', mul_zero]

/-- Interior anticommutativity: `contractCoord a` and `contractCoord b` anticommute for all
indices `a, b : α`. -/
theorem contractCoord_contractCoord_add_comm {k : ℕ} (a b : α) (c : (Fin (k + 2) ↪o α) → R) :
    contractCoord a (contractCoord b c) + contractCoord b (contractCoord a c) = 0 := by
  by_cases hab : a = b
  · subst hab
    simp only [contractCoord_contractCoord_self, add_zero]
  · ext τ
    rw [Pi.add_apply, Pi.zero_apply]
    by_cases ha : a ∈ τ.rangeFinset
    · rw [contractCoord_apply_of_mem (contractCoord b c) τ ha,
        contractCoord_contractCoord_apply_of_mem_right c τ ha, add_zero]
    · by_cases hb : b ∈ τ.rangeFinset
      · rw [contractCoord_contractCoord_apply_of_mem_right c τ hb,
          contractCoord_apply_of_mem (contractCoord a c) τ hb, add_zero]
      · obtain ⟨σ_a, j_a, hτ_a, hja⟩ := exists_omitIndex_eq_of_notMem τ ha
        obtain ⟨σ_b, j_b, hτ_b, hjb⟩ := exists_omitIndex_eq_of_notMem τ hb
        have hrange_a : σ_a.rangeFinset = insert a τ.rangeFinset := by
          rw [← insert_apply_rangeFinset_omitIndex σ_a j_a, hja, hτ_a]
        have hrange_b : σ_b.rangeFinset = insert b τ.rangeFinset := by
          rw [← insert_apply_rangeFinset_omitIndex σ_b j_b, hjb, hτ_b]
        have hb' : b ∉ σ_a.rangeFinset := by
          rw [hrange_a, Finset.mem_insert]
          rintro (rfl | hb_mem)
          · exact hab rfl
          · exact hb hb_mem
        have ha' : a ∉ σ_b.rangeFinset := by
          rw [hrange_b, Finset.mem_insert]
          rintro (rfl | ha_mem)
          · exact hab rfl
          · exact ha ha_mem
        obtain ⟨ρ_a, k_b, hρ_a, hkb⟩ := exists_omitIndex_eq_of_notMem σ_a hb'
        obtain ⟨ρ_b, k_a, hρ_b, hka⟩ := exists_omitIndex_eq_of_notMem σ_b ha'
        have hρ : ρ_a = ρ_b := by
          apply (rangeFinset_eq_iff _ _).mp
          rw [← insert_apply_rangeFinset_omitIndex ρ_a k_b, hkb, hρ_a, hrange_a,
            ← insert_apply_rangeFinset_omitIndex ρ_b k_a, hka, hρ_b, hrange_b,
            Finset.insert_comm]
        have h1 : contractCoord a (contractCoord b c) τ =
            (τ.rangeFinset.koszulSign a * (insert a τ.rangeFinset).koszulSign b) * c ρ_b := by
          have hc1 : contractCoord a (contractCoord b c) τ =
              τ.rangeFinset.koszulSign a * contractCoord b c σ_a := by
            conv_lhs => rw [← hja, ← hτ_a, contractCoord_omitIndex_apply]
            rw [hτ_a, hja]
          have hc2 : contractCoord b c σ_a = σ_a.rangeFinset.koszulSign b * c ρ_a := by
            conv_lhs => rw [← hkb, ← hρ_a, contractCoord_omitIndex_apply]
            rw [hρ_a, hkb]
          rw [hc1, hc2, hrange_a, hρ, ← mul_assoc]
        have h2 : contractCoord b (contractCoord a c) τ =
            (τ.rangeFinset.koszulSign b * (insert b τ.rangeFinset).koszulSign a) * c ρ_b := by
          have hc1 : contractCoord b (contractCoord a c) τ =
              τ.rangeFinset.koszulSign b * contractCoord a c σ_b := by
            conv_lhs => rw [← hjb, ← hτ_b, contractCoord_omitIndex_apply]
            rw [hτ_b, hjb]
          have hc2 : contractCoord a c σ_b = σ_b.rangeFinset.koszulSign a * c ρ_b := by
            conv_lhs => rw [← hka, ← hρ_b, contractCoord_omitIndex_apply]
            rw [hρ_b, hka]
          rw [hc1, hc2, hrange_b, ← mul_assoc]
        rw [h1, h2, ← add_mul, Finset.koszulSign_insert_insert_anticomm ha hb hab, zero_mul]

/-- Diagonal composition `wedgeCoord a (contractCoord a c) σ` equals `c σ` when `a ∈ σ.rangeFinset`
and `0` otherwise. -/
lemma wedgeCoord_contractCoord_self_apply {k : ℕ} (a : α) (c : (Fin (k + 1) ↪o α) → R)
    (σ : Fin (k + 1) ↪o α) :
    wedgeCoord a (contractCoord a c) σ = if a ∈ σ.rangeFinset then c σ else 0 := by
  by_cases ha : a ∈ σ.rangeFinset
  · rw [ite_eq_left ha]
    obtain ⟨j, rfl⟩ := (mem_rangeFinset_iff σ a).mp ha
    rw [wedgeCoord_apply_of_eq, contractCoord_omitIndex_apply, rangeFinset_omitIndex,
      Finset.koszulSign_erase_self, ← mul_assoc, Finset.koszulSign_mul_self, one_mul]
  · rw [ite_eq_right ha]
    exact wedgeCoord_apply_of_notMem (contractCoord a c) σ ha

/-- Diagonal composition `contractCoord a (wedgeCoord a c) τ` equals `0` when `a ∈ τ.rangeFinset`
and `c τ` otherwise. -/
lemma contractCoord_wedgeCoord_self_apply {k : ℕ} (a : α) (c : (Fin k ↪o α) → R)
    (τ : Fin k ↪o α) :
    contractCoord a (wedgeCoord a c) τ = if a ∈ τ.rangeFinset then 0 else c τ := by
  by_cases ha : a ∈ τ.rangeFinset
  · rw [ite_eq_left ha]
    exact contractCoord_apply_of_mem (wedgeCoord a c) τ ha
  · rw [ite_eq_right ha]
    obtain ⟨σ, j, hτ, rfl⟩ := exists_omitIndex_eq_of_notMem τ ha
    rw [← hτ, contractCoord_omitIndex_apply, wedgeCoord_apply_of_eq, rangeFinset_omitIndex,
      Finset.koszulSign_erase_self, ← mul_assoc, Finset.koszulSign_mul_self, one_mul]

/-- Euler degree identity: summing `wedgeCoord a (contractCoord a c) σ` over all `a : α` yields
`(k + 1) * c σ`. -/
theorem sum_wedgeCoord_contractCoord {k : ℕ} (c : (Fin (k + 1) ↪o α) → R)
    (σ : Fin (k + 1) ↪o α) :
    (∑ a : α, wedgeCoord a (contractCoord a c) σ) = (k + 1 : R) * c σ := by
  simp only [wedgeCoord_contractCoord_self_apply]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, card_rangeFinset_fin,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

/-- Euler co-degree identity: summing `contractCoord a (wedgeCoord a c) τ` over all `a : α` yields
`(Fintype.card α - k) * c τ`, where `k ≤ Fintype.card α` by `OrderEmbedding.card_le_of_orderEmb`. -/
theorem sum_contractCoord_wedgeCoord {k : ℕ} (c : (Fin k ↪o α) → R) (τ : Fin k ↪o α) :
    (∑ a : α, contractCoord a (wedgeCoord a c) τ) = ((Fintype.card α - k : ℕ) : R) * c τ := by
  have hterm : ∀ a : α,
      contractCoord a (wedgeCoord a c) τ = if a ∈ τ.rangeFinsetᶜ then c τ else 0 := by
    intro a
    rw [contractCoord_wedgeCoord_self_apply]
    by_cases ha : a ∈ τ.rangeFinset <;> simp [ha]
  simp only [hterm]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, Finset.card_compl,
    card_rangeFinset_fin, nsmul_eq_mul]

/-- Diagonal canonical anticommutation relation:
`contractCoord a (wedgeCoord a c) τ + wedgeCoord a (contractCoord a c) τ = c τ`. -/
theorem contractCoord_wedgeCoord_self_add_wedgeCoord_contractCoord_self {k : ℕ} (a : α)
    (c : (Fin (k + 1) ↪o α) → R) (τ : Fin (k + 1) ↪o α) :
    contractCoord a (wedgeCoord a c) τ + wedgeCoord a (contractCoord a c) τ = c τ := by
  rw [contractCoord_wedgeCoord_self_apply, wedgeCoord_contractCoord_self_apply]
  split_ifs <;> simp

/-- Off-diagonal canonical anticommutation relation: for `a ≠ b`,
`contractCoord a (wedgeCoord b c) τ + wedgeCoord b (contractCoord a c) τ = 0`. -/
theorem contractCoord_wedgeCoord_add_wedgeCoord_contractCoord_of_ne {k : ℕ} {a b : α}
    (hab : a ≠ b) (c : (Fin (k + 1) ↪o α) → R) (τ : Fin (k + 1) ↪o α) :
    contractCoord a (wedgeCoord b c) τ + wedgeCoord b (contractCoord a c) τ = 0 := by
  by_cases ha : a ∈ τ.rangeFinset
  · rw [contractCoord_apply_of_mem (wedgeCoord b c) τ ha, zero_add]
    by_cases hb : b ∈ τ.rangeFinset
    · obtain ⟨j, rfl⟩ := (mem_rangeFinset_iff τ b).mp hb
      have ha' : a ∈ (τ.omitIndex j).rangeFinset := by
        rw [rangeFinset_omitIndex]
        exact Finset.mem_erase.mpr ⟨hab, ha⟩
      rw [wedgeCoord_apply_of_eq, contractCoord_apply_of_mem (a := a) c (τ.omitIndex j) ha',
        mul_zero]
    · exact wedgeCoord_apply_of_notMem (contractCoord a c) τ hb
  · by_cases hb : b ∈ τ.rangeFinset
    · obtain ⟨j_b, hjb⟩ := (mem_rangeFinset_iff τ b).mp hb
      obtain ⟨σ, j_a, hτ, hja⟩ := exists_omitIndex_eq_of_notMem τ ha
      have hrange_σ : σ.rangeFinset = insert a τ.rangeFinset := by
        rw [← insert_apply_rangeFinset_omitIndex σ j_a, hja, hτ]
      have hb_σ : b ∈ σ.rangeFinset := hrange_σ ▸ Finset.mem_insert_of_mem hb
      obtain ⟨k_b, hkb⟩ := (mem_rangeFinset_iff σ b).mp hb_σ
      have ha' : a ∉ (τ.omitIndex j_b).rangeFinset := by
        rw [rangeFinset_omitIndex]
        exact fun h ↦ ha (Finset.mem_of_mem_erase h)
      obtain ⟨σ', k_a, hτ', hka⟩ := exists_omitIndex_eq_of_notMem (τ.omitIndex j_b) ha'
      have h_eq : σ.omitIndex k_b = σ' := by
        apply (rangeFinset_eq_iff _ _).mp
        have hrange_σ' : σ'.rangeFinset = insert a (τ.omitIndex j_b).rangeFinset := by
          rw [← insert_apply_rangeFinset_omitIndex σ' k_a, hka, hτ']
        rw [rangeFinset_omitIndex, hkb, hrange_σ, hrange_σ', rangeFinset_omitIndex, hjb]
        ext x
        simp only [Finset.mem_erase, Finset.mem_insert]
        grind
      have h1 : contractCoord a (wedgeCoord b c) τ =
          (τ.rangeFinset.koszulSign a * (insert a τ.rangeFinset).koszulSign b) * c σ' := by
        conv_lhs =>
          rw [← hja, ← hτ, contractCoord_omitIndex_apply, ← hkb, wedgeCoord_apply_of_eq]
        rw [hτ, hja, hkb, hrange_σ, h_eq, ← mul_assoc]
      have h2 : wedgeCoord b (contractCoord a c) τ =
          (τ.rangeFinset.koszulSign b * (τ.rangeFinset.erase b).koszulSign a) * c σ' := by
        conv_lhs =>
          rw [← hjb, wedgeCoord_apply_of_eq, ← hka, ← hτ', contractCoord_omitIndex_apply]
        rw [hτ', hka, rangeFinset_omitIndex, hjb, ← mul_assoc]
      rw [h1, h2, ← add_mul, Finset.koszulSign_anticomm ha hb, zero_mul]
    · obtain ⟨σ, j_a, hτ, hja⟩ := exists_omitIndex_eq_of_notMem τ ha
      have hrange_σ : σ.rangeFinset = insert a τ.rangeFinset := by
        rw [← insert_apply_rangeFinset_omitIndex σ j_a, hja, hτ]
      have hb_σ : b ∉ σ.rangeFinset := by
        rw [hrange_σ, Finset.mem_insert]
        rintro (rfl | hb_mem)
        · exact hab rfl
        · exact hb hb_mem
      have h1 : contractCoord a (wedgeCoord b c) τ = 0 := by
        rw [← hja, ← hτ, contractCoord_omitIndex_apply,
          wedgeCoord_apply_of_notMem c σ hb_σ, mul_zero]
      rw [h1, wedgeCoord_apply_of_notMem (contractCoord a c) τ hb, add_zero]

/-- Canonical anticommutation relation (CAR) for coordinate exterior multiplication and interior
contraction:
`contractCoord a (wedgeCoord b c) τ + wedgeCoord b (contractCoord a c) τ` equals `c τ` when
`a = b` and `0` otherwise. -/
theorem contractCoord_wedgeCoord_add_wedgeCoord_contractCoord {k : ℕ} (a b : α)
    (c : (Fin (k + 1) ↪o α) → R) (τ : Fin (k + 1) ↪o α) :
    contractCoord a (wedgeCoord b c) τ + wedgeCoord b (contractCoord a c) τ =
      if a = b then c τ else 0 := by
  split_ifs with hab
  · subst hab
    exact contractCoord_wedgeCoord_self_add_wedgeCoord_contractCoord_self a c τ
  · exact contractCoord_wedgeCoord_add_wedgeCoord_contractCoord_of_ne hab c τ

/-- On any nonempty finite linear order `α` over a nontrivial ring `R`, there exist an index `a : α`
and coefficient tables `c₀ : (Fin 0 ↪o α) → R` and `c₁ : (Fin 1 ↪o α) → R` such that both
`wedgeCoord a c₀ ≠ 0` and `contractCoord a c₁ ≠ 0`. -/
theorem exists_wedgeCoord_ne_zero_and_contractCoord_ne_zero [Nonempty α] [Nontrivial R] :
    ∃ (a : α) (c₀ : (Fin 0 ↪o α) → R) (c₁ : (Fin 1 ↪o α) → R),
      wedgeCoord a c₀ ≠ 0 ∧ contractCoord a c₁ ≠ 0 := by
  obtain ⟨a⟩ := ‹Nonempty α›
  let τ₀ : Fin 0 ↪o α := (∅ : Finset α).orderEmbOfFin Finset.card_empty
  let c₀ : (Fin 0 ↪o α) → R := fun _ ↦ 1
  have ha : a ∉ τ₀.rangeFinset := by simp [τ₀]
  have hc : contractCoord a (wedgeCoord a c₀) τ₀ = 1 := by
    rw [contractCoord_wedgeCoord_self_apply, ite_eq_right ha]
  have hc_ne : contractCoord a (wedgeCoord a c₀) ≠ 0 := fun h ↦
    one_ne_zero (α := R) (hc.symm.trans (congr_fun h τ₀))
  have hw_ne : wedgeCoord a c₀ ≠ 0 := fun h ↦ hc_ne (by rw [h, contractCoord_zero])
  exact ⟨a, c₀, wedgeCoord a c₀, hw_ne, hc_ne⟩

end ContractCoord

end OrderEmbedding
