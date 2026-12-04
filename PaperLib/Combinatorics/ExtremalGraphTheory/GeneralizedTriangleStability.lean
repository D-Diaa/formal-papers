module

public import PaperLib.Combinatorics.ExtremalGraphTheory.GeneralizedTriangle
public import PaperLib.Combinatorics.ExtremalGraphTheory.WeightedHypergraphTuran

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity

/-!
# Stability for Generalized-Triangle-Free 3-Graphs

This module evaluates the unweighted Turán density `π(F_5) = 2 / 9` of the generalized triangle
`F_5`, establishes the cancellative cleaning lemma showing that every `F_5`-free 3-graph becomes
cancellative after deleting at most `2 * C(n, 2)` hyperedges, and proves the Keevash–Mubayi
stability theorem for `F_5`-free 3-graphs:

1. **Vertex tripartitions and cross triples**: `IsTripartition`, `IsCrossTriple`, the balanced
   tripartite product upper bound `mul_mul_le_balancedTripartiteCount`, and the exact cross-triple
   count `card_crossTriples_eq_mul_mul`.
2. **Unweighted Turán density of `F_5`**: `extremalDensity_generalizedTriangle` proves
   `extremalDensity 3 generalizedTriangle = 2 / 9`.
3. **Cancellative cleaning lemma**: `exists_isCancellative_sub_card_edges_ge` deletes at most
   `2 * C(|V|, 2)` edges from any `F_5`-free 3-graph to obtain a cancellative subhypergraph.
4. **Keevash–Mubayi stability**:
   `exists_tripartition_symmDiff_and_balance_of_not_embeds_generalizedTriangle` proves
   symmetric-difference and part-size stability via the shadow-graph Cauchy–Schwarz method, with
   the non-cross edge corollary
   `exists_tripartition_of_not_embeds_generalizedTriangle_of_card_edges_ge`.
5. **Non-vacuity witnesses**: positive and negative witnesses on `Fin 6` for `IsTripartition` and
   `IsCrossTriple`.

## Main declarations

- `TauCeti.UniformHypergraph.IsTripartition`, `isTripartition_def`, `isTripartition_iff`,
  `card_add_card_add_card_of_isTripartition`, `mul_mul_le_balancedTripartiteCount`
- `TauCeti.UniformHypergraph.IsCrossTriple`, `isCrossTriple_def`, `isCrossTriple_iff`,
  `instDecidableIsCrossTriple`, `isCrossTriple_iff_exists_mem`, `card_crossTriples_eq_mul_mul`
- `TauCeti.UniformHypergraph.extremalDensity_generalizedTriangle`
- `TauCeti.UniformHypergraph.exists_isCancellative_sub_card_edges_ge`
- `exists_tripartition_symmDiff_and_balance_of_not_embeds_generalizedTriangle`
- `exists_tripartition_of_not_embeds_generalizedTriangle_of_card_edges_ge`

## References

- P. Keevash and D. Mubayi, *Stability theorems for cancellative hypergraphs*, J. Combin.
  Theory Ser. B **92** (2004), 163–175.
-/

public section

open Finset Filter
open scoped symmDiff Topology

namespace TauCeti.UniformHypergraph

/-! ### 1. Vertex Tripartitions and Cross Triples -/

section Tripartition

/-- A **vertex tripartition** of a finite vertex type `V` is a triple `(U₁, U₂, U₃)` of pairwise
disjoint subsets whose union is `Finset.univ`. -/
def IsTripartition {V : Type*} [Fintype V] [DecidableEq V] (U₁ U₂ U₃ : Finset V) : Prop :=
  Disjoint U₁ U₂ ∧ Disjoint U₁ U₃ ∧ Disjoint U₂ U₃ ∧ U₁ ∪ U₂ ∪ U₃ = Finset.univ

/-- Definitional unfolding of `IsTripartition U₁ U₂ U₃`. -/
lemma isTripartition_def {V : Type*} [Fintype V] [DecidableEq V] (U₁ U₂ U₃ : Finset V) :
    IsTripartition U₁ U₂ U₃ =
      (Disjoint U₁ U₂ ∧ Disjoint U₁ U₃ ∧ Disjoint U₂ U₃ ∧ U₁ ∪ U₂ ∪ U₃ = Finset.univ) := by rfl

/-- Normal-form equivalence for `IsTripartition U₁ U₂ U₃`. -/
@[simp, grind =]
lemma isTripartition_iff {V : Type*} [Fintype V] [DecidableEq V] {U₁ U₂ U₃ : Finset V} :
    IsTripartition U₁ U₂ U₃ ↔
      Disjoint U₁ U₂ ∧ Disjoint U₁ U₃ ∧ Disjoint U₂ U₃ ∧ U₁ ∪ U₂ ∪ U₃ = Finset.univ := Iff.rfl

/-- The part sizes of a vertex tripartition sum to `Fintype.card V`. -/
lemma card_add_card_add_card_of_isTripartition {V : Type*} [Fintype V] [DecidableEq V]
    {U₁ U₂ U₃ : Finset V} (hpart : IsTripartition U₁ U₂ U₃) :
    #U₁ + #U₂ + #U₃ = Fintype.card V := by
  rcases isTripartition_iff.mp hpart with ⟨h12, h13, h23, hunion⟩
  rw [← card_union_of_disjoint h12,
    ← card_union_of_disjoint (disjoint_union_left.mpr ⟨h13, h23⟩), hunion, card_univ]

private lemma mul_mul_le_balancedTripartiteCount_of_le :
    ∀ s a b c n : ℕ, a ^ 2 + b ^ 2 + c ^ 2 = s → a ≤ b → b ≤ c → a + b + c = n →
      a * b * c ≤ balancedTripartiteCount n := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro a b c n hs hab hbc hsum
    by_cases hgap : c ≤ a + 1
    · rw [balancedTripartiteCount_def]
      have ha : a = n / 3 := by omega
      have hb : b = (n + 1) / 3 := by omega
      have hc : c = (n + 2) / 3 := by omega
      rw [ha, hb, hc]
    · have hge : a + 2 ≤ c := by omega
      obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
      have hmul : a * b * (c' + 1) ≤ (a + 1) * b * c' := by
        have h1 : a * (c' + 1) ≤ (a + 1) * c' := by nlinarith
        calc a * b * (c' + 1) = a * (c' + 1) * b := by ring
          _ ≤ (a + 1) * c' * b := Nat.mul_le_mul_right b h1
          _ = (a + 1) * b * c' := by ring
      have hsq_lt : (a + 1) ^ 2 + b ^ 2 + c' ^ 2 < s := by nlinarith
      have hsum' : (a + 1) + b + c' = n := by omega
      refine hmul.trans ?_
      by_cases h1 : a + 1 ≤ b
      · by_cases h2 : b ≤ c'
        · exact ih _ hsq_lt (a + 1) b c' n rfl h1 h2 hsum'
        · have hle : c' ≤ b := by omega
          by_cases h3 : a + 1 ≤ c'
          · simpa [mul_assoc, mul_comm, mul_left_comm] using
              ih _ (by linarith) (a + 1) c' b n rfl h3 hle (by omega)
          · simpa [mul_assoc, mul_comm, mul_left_comm] using
              ih _ (by linarith) c' (a + 1) b n rfl (by omega) h1 (by omega)
      · have hle : b ≤ a + 1 := by omega
        have h2 : a + 1 ≤ c' := by omega
        simpa [mul_assoc, mul_comm, mul_left_comm] using
          ih _ (by linarith) b (a + 1) c' n rfl hle h2 (by omega)

/-- For any `a + b + c = n`, the product `a * b * c` is maximized by the balanced tripartite count
`balancedTripartiteCount n`. -/
theorem mul_mul_le_balancedTripartiteCount {a b c n : ℕ} (h : a + b + c = n) :
    a * b * c ≤ balancedTripartiteCount n := by
  have step : ∀ x y z : ℕ, x ≤ y → y ≤ z → x + y + z = n →
      x * y * z ≤ balancedTripartiteCount n :=
    fun x y z hxy hyz hxyz ↦ mul_mul_le_balancedTripartiteCount_of_le _ x y z n rfl hxy hyz hxyz
  rcases le_total a b with hab | hba <;> rcases le_total b c with hbc | hcb <;>
    rcases le_total a c with hac | hca
  · exact step a b c hab hbc h
  · exact step a b c hab hbc h
  · simpa [mul_assoc, mul_comm, mul_left_comm] using step a c b hac hcb (by omega)
  · simpa [mul_assoc, mul_comm, mul_left_comm] using step c a b hca hab (by omega)
  · simpa [mul_assoc, mul_comm, mul_left_comm] using step b a c hba hac (by omega)
  · simpa [mul_assoc, mul_comm, mul_left_comm] using step b c a hbc hca (by omega)
  · simpa [mul_assoc, mul_comm, mul_left_comm] using step b a c hba hac (by omega)
  · simpa [mul_assoc, mul_comm, mul_left_comm] using step c b a hcb hba (by omega)

/-- A finite vertex set `e` is a **cross triple** with respect to `(U₁, U₂, U₃)` if it meets each
part in exactly one vertex. -/
def IsCrossTriple {V : Type*} [DecidableEq V] (U₁ U₂ U₃ e : Finset V) : Prop :=
  #(e ∩ U₁) = 1 ∧ #(e ∩ U₂) = 1 ∧ #(e ∩ U₃) = 1

/-- Definitional unfolding of `IsCrossTriple U₁ U₂ U₃ e`. -/
lemma isCrossTriple_def {V : Type*} [DecidableEq V] (U₁ U₂ U₃ e : Finset V) :
    IsCrossTriple U₁ U₂ U₃ e = (#(e ∩ U₁) = 1 ∧ #(e ∩ U₂) = 1 ∧ #(e ∩ U₃) = 1) := by rfl

/-- Normal-form equivalence for `IsCrossTriple U₁ U₂ U₃ e`. -/
@[simp, grind =]
lemma isCrossTriple_iff {V : Type*} [DecidableEq V] {U₁ U₂ U₃ e : Finset V} :
    IsCrossTriple U₁ U₂ U₃ e ↔ #(e ∩ U₁) = 1 ∧ #(e ∩ U₂) = 1 ∧ #(e ∩ U₃) = 1 := Iff.rfl

/-- Decidability of `IsCrossTriple U₁ U₂ U₃ e`. -/
instance instDecidableIsCrossTriple {V : Type*} [DecidableEq V] (U₁ U₂ U₃ e : Finset V) :
    Decidable (IsCrossTriple U₁ U₂ U₃ e) :=
  decidable_of_iff (#(e ∩ U₁) = 1 ∧ #(e ∩ U₂) = 1 ∧ #(e ∩ U₃) = 1) isCrossTriple_iff.symm

/-- Relative to a vertex tripartition `(U₁, U₂, U₃)`, a finite set `e` is a cross triple if and
only if `e = {x, y, z}` with `x ∈ U₁`, `y ∈ U₂`, and `z ∈ U₃`. -/
theorem isCrossTriple_iff_exists_mem {V : Type*} [Fintype V] [DecidableEq V]
    {U₁ U₂ U₃ e : Finset V} (hpart : IsTripartition U₁ U₂ U₃) :
    IsCrossTriple U₁ U₂ U₃ e ↔ ∃ x ∈ U₁, ∃ y ∈ U₂, ∃ z ∈ U₃, e = {x, y, z} := by
  rcases isTripartition_iff.mp hpart with ⟨h12, h13, h23, hunion⟩
  rw [isCrossTriple_iff]
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ ?_, ?_⟩
  · obtain ⟨x, hx⟩ := card_eq_one.mp h1
    obtain ⟨y, hy⟩ := card_eq_one.mp h2
    obtain ⟨z, hz⟩ := card_eq_one.mp h3
    have hxU : x ∈ U₁ := (mem_inter.mp (hx.symm ▸ mem_singleton_self x)).2
    have hyU : y ∈ U₂ := (mem_inter.mp (hy.symm ▸ mem_singleton_self y)).2
    have hzU : z ∈ U₃ := (mem_inter.mp (hz.symm ▸ mem_singleton_self z)).2
    refine ⟨x, hxU, y, hyU, z, hzU, ?_⟩
    calc e = e ∩ Finset.univ := (inter_univ e).symm
      _ = e ∩ (U₁ ∪ U₂ ∪ U₃) := by rw [hunion]
      _ = (e ∩ U₁) ∪ (e ∩ U₂) ∪ (e ∩ U₃) := by simp only [inter_union_distrib_left]
      _ = {x} ∪ {y} ∪ {z} := by rw [hx, hy, hz]
      _ = {x, y, z} := by ext w; simp only [mem_union, mem_insert, mem_singleton]; tauto
  · rintro ⟨x, hx, y, hy, z, hz, rfl⟩
    have hinter : ∀ (a b c : V) (A B C : Finset V), a ∈ A → b ∈ B → c ∈ C →
        Disjoint A B → Disjoint A C → ({a, b, c} : Finset V) ∩ A = {a} :=
      fun a b c A B C ha hb hc hAB hAC ↦ by
        ext w; simp only [mem_inter, mem_insert, mem_singleton]
        exact ⟨by rintro ⟨rfl | rfl | rfl, hw⟩ <;> [rfl;
          exact absurd hw (Finset.disjoint_right.mp hAB hb);
          exact absurd hw (Finset.disjoint_right.mp hAC hc)],
          by rintro rfl; exact ⟨Or.inl rfl, ha⟩⟩
    have h1 : ({x, y, z} : Finset V) ∩ U₁ = {x} := hinter x y z U₁ U₂ U₃ hx hy hz h12 h13
    have h2 : ({x, y, z} : Finset V) ∩ U₂ = {y} := by
      have hset : ({x, y, z} : Finset V) = {y, x, z} := by
        ext w; simp only [mem_insert, mem_singleton]; tauto
      rw [hset]; exact hinter y x z U₂ U₁ U₃ hy hx hz h12.symm h23
    have h3 : ({x, y, z} : Finset V) ∩ U₃ = {z} := by
      have hset : ({x, y, z} : Finset V) = {z, x, y} := by
        ext w; simp only [mem_insert, mem_singleton]; tauto
      rw [hset]; exact hinter z x y U₃ U₁ U₂ hz hx hy h13.symm h23.symm
    rw [h1, h2, h3, card_singleton, card_singleton, card_singleton]; exact ⟨rfl, rfl, rfl⟩

/-- The number of cross triples with respect to a vertex tripartition `(U₁, U₂, U₃)` equals
`#U₁ * #U₂ * #U₃`. -/
theorem card_crossTriples_eq_mul_mul {V : Type*} [Fintype V] [DecidableEq V]
    {U₁ U₂ U₃ : Finset V} (hpart : IsTripartition U₁ U₂ U₃) :
    #((Finset.univ.powersetCard 3).filter (IsCrossTriple U₁ U₂ U₃)) = #U₁ * #U₂ * #U₃ := by
  rcases isTripartition_iff.mp hpart with ⟨h12, h13, h23, _⟩
  have hbij : #((U₁ ×ˢ U₂) ×ˢ U₃) =
      #((Finset.univ.powersetCard 3).filter (IsCrossTriple U₁ U₂ U₃)) := by
    refine card_bij (fun t _ ↦ ({t.1.1, t.1.2, t.2} : Finset V)) ?_ ?_ ?_
    · rintro ⟨⟨x, y⟩, z⟩ ht
      simp only [mem_product] at ht
      rcases ht with ⟨⟨hx, hy⟩, hz⟩
      have hxy : x ≠ y := fun hEq ↦ Finset.disjoint_left.mp h12 hx (hEq ▸ hy)
      have hxz : x ≠ z := fun hEq ↦ Finset.disjoint_left.mp h13 hx (hEq ▸ hz)
      have hyz : y ≠ z := fun hEq ↦ Finset.disjoint_left.mp h23 hy (hEq ▸ hz)
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩,
        (isCrossTriple_iff_exists_mem hpart).mpr ⟨x, hx, y, hy, z, hz, rfl⟩⟩
      rw [card_insert_of_notMem (by simp [hxy, hxz]), card_pair hyz]
    · rintro ⟨⟨x₁, y₁⟩, z₁⟩ ht₁ ⟨⟨x₂, y₂⟩, z₂⟩ ht₂ hEq
      simp only [mem_product] at ht₁ ht₂
      rcases ht₁ with ⟨⟨hx₁, hy₁⟩, hz₁⟩; rcases ht₂ with ⟨⟨hx₂, hy₂⟩, hz₂⟩
      have huniq : ∀ (a₁ a₂ b c : V) (A B C : Finset V), a₁ ∈ A → b ∈ B → c ∈ C →
          Disjoint A B → Disjoint A C → a₁ ∈ ({a₂, b, c} : Finset V) → a₁ = a₂ :=
        fun a₁ a₂ b c A B C ha₁ hb hc hAB hAC hm ↦ by
          simp only [mem_insert, mem_singleton] at hm
          rcases hm with rfl | rfl | rfl
          · rfl
          · exact absurd hb (Finset.disjoint_left.mp hAB ha₁)
          · exact absurd hc (Finset.disjoint_left.mp hAC ha₁)
      have hx := huniq x₁ x₂ y₂ z₂ U₁ U₂ U₃ hx₁ hy₂ hz₂ h12 h13 (hEq ▸ by simp)
      have hy := huniq y₁ y₂ x₂ z₂ U₂ U₁ U₃ hy₁ hx₂ hz₂ h12.symm h23
        (by have : y₁ ∈ ({x₂, y₂, z₂} : Finset V) := hEq ▸ by simp
            simp only [mem_insert, mem_singleton] at this ⊢; tauto)
      have hz := huniq z₁ z₂ x₂ y₂ U₃ U₁ U₂ hz₁ hx₂ hy₂ h13.symm h23.symm
        (by have : z₁ ∈ ({x₂, y₂, z₂} : Finset V) := hEq ▸ by simp
            simp only [mem_insert, mem_singleton] at this ⊢; tauto)
      rw [hx, hy, hz]
    · intro e he
      rcases (isCrossTriple_iff_exists_mem hpart).mp (mem_filter.mp he).2 with
        ⟨x, hx, y, hy, z, hz, rfl⟩
      exact ⟨((x, y), z), mem_product.mpr ⟨mem_product.mpr ⟨hx, hy⟩, hz⟩, rfl⟩
  rw [← hbij, card_product, card_product]

end Tripartition

/-! ### 2. Unweighted Turán Density of the Generalized Triangle -/

private lemma cast_choose_three (n : ℕ) :
    ((n.choose 3 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 6 := by
  rcases (by omega : n = 0 ∨ n = 1 ∨ 2 ≤ n) with rfl | rfl | hn
  · simp
  · simp [show Nat.choose 1 3 = 0 by decide]
  · have hnat : 6 * n.choose 3 = n * (n - 1) * (n - 2) := by
      have h1 := Nat.descFactorial_eq_factorial_mul_choose n 3
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one] at h1
      simp only [Nat.factorial] at h1; nlinarith
    have hreal : (6 * (n.choose 3 : ℕ) : ℝ) = ((n * (n - 1) * (n - 2) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast [hn, (by omega : 1 ≤ n)] at hreal; linarith

private lemma cast_choose_two (n : ℕ) :
    ((n.choose 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  have hreal : (2 * (n.choose 2 : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := by
    exact_mod_cast (Nat.choose_two_right n ▸ Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd)
  rcases n.eq_zero_or_pos with rfl | hn1
  · simp
  · push_cast [hn1] at hreal; linarith

/-- The unweighted Turán density of the generalized triangle `F_5` is `2 / 9`. -/
theorem extremalDensity_generalizedTriangle :
    extremalDensity 3 generalizedTriangle = 2 / 9 := by
  have hlo : (2 / 9 : ℝ) ≤ extremalDensity 3 generalizedTriangle := by
    refine le_of_tendsto_of_tendsto' tendsto_balancedTripartiteCount_div_choose
      (tendsto_extremalNumber_div_choose (F := generalizedTriangle)) fun n ↦ ?_
    gcongr
    have hle := card_edges_le_extremalNumber (not_embeds_generalizedTriangle_balancedTripartite3 n)
    rwa [Fintype.card_fin, card_edges_balancedTripartite3] at hle
  have hhi : extremalDensity 3 generalizedTriangle ≤ 2 / 9 := by
    have htend : Tendsto (fun n : ℕ ↦ (2 / 9 : ℝ) + 600 / (n : ℝ)) atTop (𝓝 (2 / 9 : ℝ)) := by
      simpa using (tendsto_const_div_atTop_nhds_zero_nat (600 : ℝ)).const_add (2 / 9 : ℝ)
    refine le_of_tendsto_of_tendsto
      (tendsto_extremalNumber_div_choose (F := generalizedTriangle)) htend ?_
    filter_upwards [eventually_ge_atTop 4] with n hn
    obtain ⟨H, hfree, hcard⟩ := exists_not_embeds_card_edges_eq_extremalNumber
      ⟨balancedTripartite3 n, not_embeds_generalizedTriangle_balancedTripartite3 n⟩
    have hbound :=
      card_edges_le_two_ninths_choose_three_add_of_not_embeds_generalizedTriangle H hfree
    rw [Fintype.card_fin, hcard] at hbound
    have hpos : (0 : ℝ) < (n.choose 3 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hchoose_ge : (n : ℝ) ^ 3 / 24 ≤ (n.choose 3 : ℝ) := by
      rw [cast_choose_three]; nlinarith
    rw [div_le_iff₀ hpos]
    have h1 : 25 * (n : ℝ) ^ 2 ≤ 600 / (n : ℝ) * (n.choose 3 : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : (0 : ℝ) < (n : ℝ))]
      nlinarith
    linarith
  exact le_antisymm hhi hlo

/-! ### 3. Cancellative Cleaning Lemma -/

private lemma third_of_triple' {V : Type*} [DecidableEq V] {A : Finset V} (hcard : #A = 3)
    {a b : V} (hab : a ≠ b) (ha : a ∈ A) (hb : b ∈ A) :
    ∃ c ∈ A, a ≠ c ∧ b ≠ c ∧ A = {a, b, c} := by
  have hsub : ({a, b} : Finset V) ⊆ A := fun x hx ↦ by
    simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
  obtain ⟨c, hc_eq⟩ := card_eq_one.mp
    (by rw [card_sdiff_of_subset hsub, hcard, card_pair hab] : #(A \ {a, b}) = 1)
  have hc_mem : c ∈ A \ {a, b} := hc_eq.symm ▸ mem_singleton_self c
  have hcA := (mem_sdiff.mp hc_mem).1; have hc_not := (mem_sdiff.mp hc_mem).2
  have hac : a ≠ c := fun h ↦ hc_not (h ▸ by simp)
  have hbc : b ≠ c := fun h ↦ hc_not (h ▸ by simp)
  refine ⟨c, hcA, hac, hbc, (eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_).symm⟩
  · simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption
  · rw [hcard, card_insert_of_notMem (by simp [hab, hac]), card_pair hbc]

/-- **Cancellative cleaning lemma**: every `F_5`-free 3-uniform hypergraph `H` on a finite vertex
type `V` contains a cancellative subhypergraph `H'` obtained by removing at most
`2 * (Fintype.card V).choose 2` hyperedges. -/
theorem exists_isCancellative_sub_card_edges_ge {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 3 V) (hfree : ¬ generalizedTriangle.Embeds H) :
    ∃ H' : UniformHypergraph 3 V, H'.edges ⊆ H.edges ∧ H'.IsCancellative ∧
      #H.edges ≤ #H'.edges + 2 * (Fintype.card V).choose 2 := by
  let H' : UniformHypergraph 3 V :=
    { edges := H.edges.filter fun e ↦ ∀ p ∈ e.powersetCard 2, 3 ≤ H.codegree p
      edge_card := fun e he ↦ H.edge_card e (mem_filter.mp he).1 }
  have hsub : H'.edges ⊆ H.edges := filter_subset _ _
  have hF5' : ¬ generalizedTriangle.Embeds H' := fun hemb ↦ by
    rcases embeds_iff.mp hemb with ⟨f, hf⟩
    exact hfree (embeds_iff.mpr ⟨f, isEmbed_iff.mpr ⟨(isEmbed_iff.mp hf).1,
      isHom_iff.mpr fun e he ↦ hsub ((isEmbed_iff.mp hf).2.image_mem he)⟩⟩)
  have hK4m' : ¬ tetrahedronMinus3.Embeds H' := fun hemb ↦ by
    rcases (embeds_tetrahedronMinus3_iff H').mp hemb with
      ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, habc, habd, hacd⟩
    have hbc_codeg : 3 ≤ H.codegree {b, c} :=
      (mem_filter.mp habc).2 {b, c} (mem_powersetCard.mpr
        ⟨fun w hw ↦ by simp only [mem_insert, mem_singleton] at hw ⊢; tauto, card_pair hbc⟩)
    have hrem_ne : ((H.edges.filter ({b, c} ⊆ ·)) \ {{a, b, c}, {d, b, c}}).Nonempty := by
      rw [← card_pos]
      have hle : #({({a, b, c} : Finset V), {d, b, c}} : Finset (Finset V)) ≤ 2 :=
        (card_insert_le _ _).trans (by rw [card_singleton])
      have hcard_sdiff := card_sdiff_add_card_inter (H.edges.filter ({b, c} ⊆ ·))
        ({({a, b, c} : Finset V), {d, b, c}} : Finset (Finset V))
      have hinter : #((H.edges.filter ({b, c} ⊆ ·)) ∩ {{a, b, c}, {d, b, c}}) ≤ 2 :=
        (card_le_card inter_subset_right).trans hle
      rw [codegree_def] at hbc_codeg
      omega
    obtain ⟨e, he_sdiff⟩ := hrem_ne
    rcases mem_sdiff.mp he_sdiff with ⟨he_filt, he_not⟩
    rcases mem_filter.mp he_filt with ⟨heH, hbc_sub⟩
    obtain ⟨x, _, hbx, hcx, he_eq⟩ := third_of_triple' (H.edge_card e heH) hbc
      (hbc_sub (by simp)) (hbc_sub (by simp))
    have hax : a ≠ x := fun h ↦ he_not (by
      subst h; simp only [mem_insert, mem_singleton]; left
      rw [he_eq]; ext w; simp only [mem_insert, mem_singleton]; tauto)
    have hdx : d ≠ x := fun h ↦ he_not (by
      subst h; simp only [mem_insert, mem_singleton]; right
      rw [he_eq]; ext w; simp only [mem_insert, mem_singleton]; tauto)
    have hadb : ({a, d, b} : Finset V) ∈ H.edges := by
      convert hsub habd using 1; ext w; simp only [mem_insert, mem_singleton]; tauto
    have hadc : ({a, d, c} : Finset V) ∈ H.edges := by
      convert hsub hacd using 1; ext w; simp only [mem_insert, mem_singleton]; tauto
    exact not_embeds_generalizedTriangle_elim hfree
      had hab hac hax hbd.symm hcd.symm hdx hbc hbx hcx hadb hadc (he_eq ▸ heH)
  have hcan : H'.IsCancellative := (isCancellative_iff_not_embeds H').mpr ⟨hF5', hK4m'⟩
  have hdel : #(H.edges \ H'.edges) ≤ 2 * (Fintype.card V).choose 2 := by
    let badPairs : Finset (Finset V) :=
      ((univ : Finset V).powersetCard 2).filter fun p ↦ H.codegree p ≤ 2
    have hcov : H.edges \ H'.edges ⊆ badPairs.biUnion fun p ↦ H.edges.filter (p ⊆ ·) := by
      intro e he
      rcases mem_sdiff.mp he with ⟨heH, heNot⟩
      have hnot : ¬ ∀ p ∈ e.powersetCard 2, 3 ≤ H.codegree p :=
        fun hall ↦ heNot (mem_filter.mpr ⟨heH, hall⟩)
      push Not at hnot
      rcases hnot with ⟨p, hp, hlt⟩
      rcases mem_powersetCard.mp hp with ⟨hpe, hp2⟩
      exact mem_biUnion.mpr ⟨p, mem_filter.mpr
        ⟨mem_powersetCard.mpr ⟨subset_univ p, hp2⟩, by omega⟩, mem_filter.mpr ⟨heH, hpe⟩⟩
    calc #(H.edges \ H'.edges)
        ≤ #(badPairs.biUnion fun p ↦ H.edges.filter (p ⊆ ·)) := card_le_card hcov
      _ ≤ ∑ p ∈ badPairs, #(H.edges.filter (p ⊆ ·)) := card_biUnion_le
      _ ≤ ∑ _p ∈ badPairs, 2 := sum_le_sum fun p hp ↦ by
          rw [← codegree_def]; exact (mem_filter.mp hp).2
      _ = #badPairs * 2 := by rw [sum_const, smul_eq_mul]
      _ ≤ #((univ : Finset V).powersetCard 2) * 2 :=
          Nat.mul_le_mul_right 2 (card_le_card (filter_subset _ _))
      _ = 2 * (Fintype.card V).choose 2 := by rw [card_powersetCard, card_univ, mul_comm]
  refine ⟨H', hsub, hcan, ?_⟩
  have hsplit := card_sdiff_add_card_eq_card hsub
  omega

/-! ### 4. Keevash–Mubayi Stability for `F_5`-Free 3-Graphs -/

private def pairNbd {V : Type*} [Fintype V] [DecidableEq V] (H : UniformHypergraph 3 V)
    (u v : V) : Finset V :=
  univ.filter fun w ↦ w ≠ u ∧ w ≠ v ∧ ({w, u, v} : Finset V) ∈ H.edges

private lemma card_pairNbd_eq_codegree {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 3 V) {u v : V} (huv : u ≠ v) :
    #(pairNbd H u v) = H.codegree {u, v} := by
  rw [codegree_def]
  refine card_bij (fun w _ ↦ ({w, u, v} : Finset V)) ?_ ?_ ?_
  · intro w hw
    rcases (mem_filter.mp hw).2 with ⟨_, _, hmem⟩
    exact mem_filter.mpr ⟨hmem, fun t ht ↦ by simp only [mem_insert, mem_singleton] at ht ⊢; tauto⟩
  · intro w₁ hw₁ w₂ hw₂ hEq
    rcases (mem_filter.mp hw₁).2 with ⟨hw1u, hw1v, _⟩
    have hm : w₁ ∈ ({w₂, u, v} : Finset V) := hEq ▸ by simp
    simp only [mem_insert, mem_singleton] at hm
    rcases hm with rfl | rfl | rfl
    · rfl
    · exact absurd rfl hw1u
    · exact absurd rfl hw1v
  · intro e he
    rcases mem_filter.mp he with ⟨heH, huv_sub⟩
    obtain ⟨w, _, huw, hvw, he_eq⟩ := third_of_triple' (H.edge_card e heH) huv
      (huv_sub (by simp)) (huv_sub (by simp))
    have htri : ({w, u, v} : Finset V) = e := by
      rw [he_eq]; ext t; simp only [mem_insert, mem_singleton]; tauto
    exact ⟨w, mem_filter.mpr ⟨mem_univ w, huw.symm, hvw.symm, htri.symm ▸ heH⟩, htri⟩

private lemma pairNbd_comm {V : Type*} [Fintype V] [DecidableEq V] (H : UniformHypergraph 3 V)
    (u v : V) : pairNbd H u v = pairNbd H v u := by
  ext w; simp only [pairNbd, mem_filter, mem_univ, true_and]
  have hset : ({w, u, v} : Finset V) = {w, v, u} := by
    ext t; simp only [mem_insert, mem_singleton]; tauto
  rw [hset]; tauto

private lemma pairNbd_indep_shadow {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} (hcan : H.IsCancellative) {u v w₁ w₂ : V}
    (hw₁ : w₁ ∈ pairNbd H u v) (hw₂ : w₂ ∈ pairNbd H u v) (hne : w₁ ≠ w₂) :
    H.codegree {w₁, w₂} = 0 := by
  rw [codegree_def]
  by_contra hpos
  obtain ⟨e, he⟩ := card_pos.mp (Nat.pos_of_ne_zero hpos)
  rcases mem_filter.mp he with ⟨heH, hw12_sub⟩
  rcases (mem_filter.mp hw₁).2 with ⟨hw1u, hw1v, h1⟩
  rcases (mem_filter.mp hw₂).2 with ⟨_, _, h2⟩
  have hne_ab : ({w₁, u, v} : Finset V) ≠ {w₂, u, v} := fun hEq ↦ by
    have hm : w₁ ∈ ({w₂, u, v} : Finset V) := hEq ▸ by simp
    simp [hne, hw1u, hw1v] at hm
  have hsd_sub : ({w₁, u, v} : Finset V) ∆ {w₂, u, v} ⊆ e := fun t ht ↦ by
    rw [mem_symmDiff] at ht; simp only [mem_insert, mem_singleton] at ht
    rcases ht with ⟨rfl | rfl | rfl, hnot⟩ | ⟨rfl | rfl | rfl, hnot⟩
    · exact hw12_sub (by simp)
    · exact absurd (Or.inr (Or.inl rfl)) hnot
    · exact absurd (Or.inr (Or.inr rfl)) hnot
    · exact hw12_sub (by simp)
    · exact absurd (Or.inr (Or.inl rfl)) hnot
    · exact absurd (Or.inr (Or.inr rfl)) hnot
  exact (isCancellative_iff.mp hcan) _ h1 _ h2 _ heH hne_ab hsd_sub

private lemma pairNbd_disjoint {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} (hcan : H.IsCancellative) {a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (he : ({a, b, c} : Finset V) ∈ H.edges) :
    Disjoint (pairNbd H a c) (pairNbd H b c) := by
  rw [Finset.disjoint_left]
  intro w hwa hwb
  rcases (mem_filter.mp hwa).2 with ⟨hwa', _, h1⟩
  rcases (mem_filter.mp hwb).2 with ⟨_, _, h2⟩
  have hne_ab : ({w, a, c} : Finset V) ≠ {w, b, c} := fun hEq ↦ by
    have hm : a ∈ ({w, b, c} : Finset V) := hEq ▸ by simp
    simp [hwa'.symm, hab, hac] at hm
  have hsd_sub : ({w, a, c} : Finset V) ∆ {w, b, c} ⊆ {a, b, c} := fun t ht ↦ by
    rw [mem_symmDiff] at ht; simp only [mem_insert, mem_singleton] at ht ⊢
    tauto
  exact (isCancellative_iff.mp hcan) _ h1 _ h2 _ he hne_ab hsd_sub

private lemma sum_powersetCard_two_codegree {V : Type*} [DecidableEq V]
    (H : UniformHypergraph 3 V) {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∑ p ∈ ({x, y, z} : Finset V).powersetCard 2, H.codegree p =
      H.codegree {y, z} + H.codegree {x, z} + H.codegree {x, y} := by
  have hp_eq : ({x, y, z} : Finset V).powersetCard 2 = {{y, z}, {x, z}, {x, y}} := by
    ext p; rw [mem_powersetCard]
    simp only [mem_insert, mem_singleton]
    refine ⟨fun ⟨hsub, hcard⟩ ↦ ?_, ?_⟩
    · obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp hcard
      have hu : u = x ∨ u = y ∨ u = z := by simpa using hsub (by simp : u ∈ ({u, v} : Finset V))
      have hv : v = x ∨ v = y ∨ v = z := by simpa using hsub (by simp : v ∈ ({u, v} : Finset V))
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
      · exact absurd rfl huv
      · right; right; rfl
      · right; left; rfl
      · right; right; exact pair_comm _ _
      · exact absurd rfl huv
      · left; rfl
      · right; left; exact pair_comm _ _
      · left; exact pair_comm _ _
      · exact absurd rfl huv
    · rintro (rfl | rfl | rfl)
      · exact ⟨fun t ht ↦ by simp only [mem_insert, mem_singleton] at ht ⊢; tauto, card_pair hyz⟩
      · exact ⟨fun t ht ↦ by simp only [mem_insert, mem_singleton] at ht ⊢; tauto, card_pair hxz⟩
      · exact ⟨fun t ht ↦ by simp only [mem_insert, mem_singleton] at ht ⊢; tauto, card_pair hxy⟩
  have h12 : ({y, z} : Finset V) ≠ {x, z} := fun hEq ↦ by
    have hm : y ∈ ({x, z} : Finset V) := hEq ▸ by simp
    simp [hxy.symm, hyz] at hm
  have h13 : ({y, z} : Finset V) ≠ {x, y} := fun hEq ↦ by
    have hm : z ∈ ({x, y} : Finset V) := hEq ▸ by simp
    simp [hxz.symm, hyz.symm] at hm
  have h23 : ({x, z} : Finset V) ≠ {x, y} := fun hEq ↦ by
    have hm : z ∈ ({x, y} : Finset V) := hEq ▸ by simp
    simp [hxz.symm, hyz.symm] at hm
  rw [hp_eq, sum_insert (by simp [h12, h13]), sum_insert (by simp [h23]), sum_singleton]
  omega

private lemma exists_edge_max_codegree_sum {V : Type*} [Fintype V] [DecidableEq V]
    (H' : UniformHypergraph 3 V) (hne : H'.edges.Nonempty) :
    ∃ e₀ ∈ H'.edges,
      9 * #H'.edges ≤
        #(((univ : Finset V).powersetCard 2).filter fun p ↦ 1 ≤ H'.codegree p) *
          ∑ p ∈ e₀.powersetCard 2, H'.codegree p := by
  let G : Finset (Finset V) := ((univ : Finset V).powersetCard 2).filter fun p ↦ 1 ≤ H'.codegree p
  have hsum1 : ∑ p ∈ G, H'.codegree p = 3 * #H'.edges := by
    calc ∑ p ∈ G, H'.codegree p
        = ∑ p ∈ (univ : Finset V).powersetCard 2, H'.codegree p :=
          sum_subset (filter_subset _ _) fun p hp hpG ↦ by
            simp only [G, mem_filter, hp, true_and, not_le] at hpG; omega
      _ = ∑ p ∈ (univ : Finset V).powersetCard 2, ∑ e ∈ H'.edges, if p ⊆ e then 1 else 0 :=
          sum_congr rfl fun p _ ↦ by rw [codegree_def, card_filter]
      _ = ∑ e ∈ H'.edges, ∑ p ∈ (univ : Finset V).powersetCard 2, if p ⊆ e then 1 else 0 :=
          sum_comm
      _ = ∑ e ∈ H'.edges, #(e.powersetCard 2) := sum_congr rfl fun e _ ↦ by
          rw [← card_filter]; congr 1; ext p
          simp only [mem_filter, mem_powersetCard, subset_univ, true_and]; exact and_comm
      _ = ∑ _e ∈ H'.edges, 3 := sum_congr rfl fun e he ↦ by
          rw [card_powersetCard, H'.edge_card e he]; decide
      _ = 3 * #H'.edges := by rw [sum_const, smul_eq_mul, mul_comm]
  have hsum2 : ∑ e ∈ H'.edges, ∑ p ∈ e.powersetCard 2, H'.codegree p =
      ∑ p ∈ G, (H'.codegree p) ^ 2 := by
    calc ∑ e ∈ H'.edges, ∑ p ∈ e.powersetCard 2, H'.codegree p
        = ∑ e ∈ H'.edges, ∑ p ∈ (univ : Finset V).powersetCard 2,
            if p ⊆ e then H'.codegree p else 0 := sum_congr rfl fun e _ ↦ by
          rw [← sum_filter]; congr 1; ext p
          simp only [mem_filter, mem_powersetCard, subset_univ, true_and]; exact and_comm
      _ = ∑ p ∈ (univ : Finset V).powersetCard 2,
            ∑ e ∈ H'.edges, if p ⊆ e then H'.codegree p else 0 := sum_comm
      _ = ∑ p ∈ (univ : Finset V).powersetCard 2, (H'.codegree p) ^ 2 :=
          sum_congr rfl fun p _ ↦ by
            rw [← sum_filter, sum_const, smul_eq_mul, ← codegree_def, sq]
      _ = ∑ p ∈ G, (H'.codegree p) ^ 2 :=
          (sum_subset (filter_subset _ _) fun p hp hpG ↦ by
            simp only [mem_filter, hp, true_and, not_le] at hpG
            have h0 : H'.codegree p = 0 := by omega
            simp [h0]).symm
  have hcs_int : (∑ p ∈ G, (H'.codegree p : ℤ)) ^ 2 ≤
      (#G : ℤ) * ∑ p ∈ G, (H'.codegree p : ℤ) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hcs_nat : (3 * #H'.edges) ^ 2 ≤
      #G * ∑ e ∈ H'.edges, ∑ p ∈ e.powersetCard 2, H'.codegree p := by
    rw [← hsum1, hsum2]; exact_mod_cast hcs_int
  obtain ⟨e₀, he₀, he₀_max⟩ := exists_max_image H'.edges
    (fun e ↦ ∑ p ∈ e.powersetCard 2, H'.codegree p) hne
  refine ⟨e₀, he₀, ?_⟩
  have hsum_le : ∑ e ∈ H'.edges, ∑ p ∈ e.powersetCard 2, H'.codegree p ≤
      #H'.edges * ∑ p ∈ e₀.powersetCard 2, H'.codegree p := by
    calc ∑ e ∈ H'.edges, ∑ p ∈ e.powersetCard 2, H'.codegree p
        ≤ ∑ _e ∈ H'.edges, ∑ p ∈ e₀.powersetCard 2, H'.codegree p :=
          sum_le_sum fun e he ↦ he₀_max e he
      _ = #H'.edges * ∑ p ∈ e₀.powersetCard 2, H'.codegree p := by rw [sum_const, smul_eq_mul]
  have hmul : #H'.edges * (9 * #H'.edges) ≤
      #H'.edges * (#G * ∑ p ∈ e₀.powersetCard 2, H'.codegree p) := by
    have hle := hcs_nat.trans (Nat.mul_le_mul_left #G hsum_le)
    linarith
  exact Nat.le_of_mul_le_mul_left hmul (card_pos.mpr hne)

private lemma cancellative_codegree_deficit_le {n s g a₁ a₂ a₃ : ℕ} {η r : ℝ}
    (hn : 0 < (n : ℝ)) (hr : 0 ≤ r) (hη_le : 27 * η ≤ r ^ 2)
    (hs_eq : s = a₁ + a₂ + a₃) (hs_le : s ≤ n)
    (hg : g + a₁.choose 2 + a₂.choose 2 + a₃.choose 2 ≤ n.choose 2)
    (havg_card : 9 * (1 / 27 - η) * (n : ℝ) ^ 3 ≤ (g : ℝ) * (s : ℝ)) :
    (n : ℝ) - (s : ℝ) ≤ r * (n : ℝ) := by
  have hs_r : (s : ℝ) = (a₁ : ℝ) + (a₂ : ℝ) + (a₃ : ℝ) := by exact_mod_cast hs_eq
  have hsn_r : (s : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hs_le
  have hG_real : (g : ℝ) ≤ (n : ℝ) ^ 2 / 2 - (s : ℝ) ^ 2 / 6 := by
    have hG' : (g : ℝ) + (a₁.choose 2 : ℝ) + (a₂.choose 2 : ℝ) + (a₃.choose 2 : ℝ) ≤
        (n.choose 2 : ℝ) := by exact_mod_cast hg
    rw [cast_choose_two, cast_choose_two, cast_choose_two, cast_choose_two] at hG'
    nlinarith [sq_nonneg ((a₁ : ℝ) - (a₂ : ℝ)), sq_nonneg ((a₂ : ℝ) - (a₃ : ℝ)),
      sq_nonneg ((a₃ : ℝ) - (a₁ : ℝ))]
  have hsr0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
  have h1 : 9 * (1 / 27 - η) * (n : ℝ) ^ 3 ≤ (s : ℝ) * ((n : ℝ) ^ 2 / 2 - (s : ℝ) ^ 2 / 6) := by
    nlinarith
  have h2 : (n : ℝ) * ((n : ℝ) - (s : ℝ)) ^ 2 / 3 ≤ 9 * η * (n : ℝ) ^ 3 := by
    nlinarith [sq_nonneg ((n : ℝ) - (s : ℝ))]
  have h3 : ((n : ℝ) - (s : ℝ)) ^ 2 ≤ (r * (n : ℝ)) ^ 2 := by
    have hdiv : ((n : ℝ) - (s : ℝ)) ^ 2 ≤ 27 * η * (n : ℝ) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (n : ℝ)]
  have hdiff_nn : 0 ≤ r * (n : ℝ) := mul_nonneg hr hn.le
  nlinarith [sq_nonneg (((n : ℝ) - (s : ℝ)) - r * (n : ℝ)),
    sq_nonneg (((n : ℝ) - (s : ℝ)) + r * (n : ℝ))]

private lemma exists_tripartition_nonCross_le_of_isCancellative {V : Type*} [Fintype V]
    [DecidableEq V] (H' : UniformHypergraph 3 V) (hcan : H'.IsCancellative)
    {η r : ℝ} (hr : 0 ≤ r) (hη_le : 27 * η ≤ r ^ 2)
    (hcard : (1 / 27 - η) * (Fintype.card V : ℝ) ^ 3 ≤ (#H'.edges : ℝ)) :
    ∃ U₁ U₂ U₃ : Finset V, IsTripartition U₁ U₂ U₃ ∧
      (#(H'.edges.filter fun e ↦ ¬ IsCrossTriple U₁ U₂ U₃ e) : ℝ) ≤
        r / 2 * (Fintype.card V : ℝ) ^ 3 := by
  rcases H'.edges.eq_empty_or_nonempty with hemp | hne
  · refine ⟨univ, ∅, ∅, by simp [isTripartition_iff], ?_⟩
    rw [hemp, filter_empty, card_empty, Nat.cast_zero]; positivity
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    obtain ⟨e, he⟩ := hne
    have h3 : 3 ≤ Fintype.card V := by
      rw [← H'.edge_card e he]; exact (card_le_card (subset_univ e)).trans_eq card_univ
    exact Nat.cast_pos.mpr (by omega)
  let G : Finset (Finset V) := ((univ : Finset V).powersetCard 2).filter fun p ↦ 1 ≤ H'.codegree p
  obtain ⟨e₀, he₀, havg⟩ := exists_edge_max_codegree_sum H' hne
  let s : ℕ := ∑ p ∈ e₀.powersetCard 2, H'.codegree p
  obtain ⟨x, y, z, hxy, hxz, hyz, he₀_eq⟩ := card_eq_three.mp (H'.edge_card e₀ he₀)
  let A₁ := pairNbd H' y z; let A₂ := pairNbd H' x z; let A₃ := pairNbd H' x y
  have hs_eq : s = #A₁ + #A₂ + #A₃ := by
    dsimp only [s, A₁, A₂, A₃]; rw [he₀_eq, sum_powersetCard_two_codegree H' hxy hxz hyz,
      card_pairNbd_eq_codegree H' hyz, card_pairNbd_eq_codegree H' hxz,
      card_pairNbd_eq_codegree H' hxy]
  have hD12 : Disjoint A₁ A₂ := pairNbd_disjoint hcan hxy.symm hyz (by
    convert he₀_eq ▸ he₀ using 1; ext t; simp only [mem_insert, mem_singleton]; tauto)
  have hD13 : Disjoint A₁ A₃ := by
    dsimp only [A₁, A₃]; rw [pairNbd_comm H' y z]
    exact pairNbd_disjoint hcan hxz.symm hyz.symm (by
      convert he₀_eq ▸ he₀ using 1; ext t; simp only [mem_insert, mem_singleton]; tauto)
  have hD23 : Disjoint A₂ A₃ := by
    dsimp only [A₂, A₃]; rw [pairNbd_comm H' x z, pairNbd_comm H' x y]
    exact pairNbd_disjoint hcan hyz.symm hxz.symm (by
      convert he₀_eq ▸ he₀ using 1; ext t; simp only [mem_insert, mem_singleton]; tauto)
  have hdisj_G : ∀ u v : V, Disjoint G ((pairNbd H' u v).powersetCard 2) := fun u v ↦ by
    rw [Finset.disjoint_left]; intro p hpG hpA
    rcases mem_powersetCard.mp hpA with ⟨hp_sub, hp2⟩
    obtain ⟨w₁, w₂, hne, rfl⟩ := card_eq_two.mp hp2
    have h0 := pairNbd_indep_shadow hcan (hp_sub (by simp)) (hp_sub (by simp)) hne
    have h1 := (mem_filter.mp hpG).2; omega
  have hdisj_p2 : ∀ {S T : Finset V}, Disjoint S T →
      Disjoint (S.powersetCard 2) (T.powersetCard 2) := fun hST ↦ by
    rw [Finset.disjoint_left]; intro p hpS hpT
    rcases mem_powersetCard.mp hpS with ⟨hS, hp2⟩; rcases mem_powersetCard.mp hpT with ⟨hT, _⟩
    obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < #p)
    exact Finset.disjoint_left.mp hST (hS hw) (hT hw)
  have hG_nat : #G + (#A₁).choose 2 + (#A₂).choose 2 + (#A₃).choose 2 ≤
      (Fintype.card V).choose 2 := by
    have hsub_u : G ∪ A₁.powersetCard 2 ∪ A₂.powersetCard 2 ∪ A₃.powersetCard 2 ⊆
        (univ : Finset V).powersetCard 2 := by
      refine union_subset (union_subset (union_subset (filter_subset _ _) ?_) ?_) ?_ <;>
        exact powersetCard_mono (subset_univ _)
    have hc := card_le_card hsub_u
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨disjoint_union_left.mpr
        ⟨hdisj_G x y, hdisj_p2 hD13⟩, hdisj_p2 hD23⟩),
      card_union_of_disjoint (disjoint_union_left.mpr ⟨hdisj_G x z, hdisj_p2 hD12⟩),
      card_union_of_disjoint (hdisj_G y z),
      card_powersetCard, card_powersetCard, card_powersetCard, card_powersetCard, card_univ] at hc
    exact hc
  have hs_le_n : s ≤ Fintype.card V := by
    have hu : #(A₁ ∪ A₂ ∪ A₃) = s := by
      rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hD13, hD23⟩),
        card_union_of_disjoint hD12, hs_eq]
    rw [← hu]; exact (card_le_card (subset_univ _)).trans_eq card_univ
  have havg_r : 9 * (#H'.edges : ℝ) ≤ (#G : ℝ) * (s : ℝ) := by exact_mod_cast havg
  have hns_le := cancellative_codegree_deficit_le hn_pos hr hη_le hs_eq hs_le_n hG_nat
    (by linarith)
  let R : Finset V := univ \ (A₁ ∪ A₂ ∪ A₃); let V₁ : Finset V := A₁ ∪ R
  have hR_disj : Disjoint R (A₁ ∪ A₂ ∪ A₃) := disjoint_sdiff_self_left
  have hpart : IsTripartition V₁ A₂ A₃ := by
    rw [isTripartition_iff]
    refine ⟨disjoint_union_left.mpr ⟨hD12,
        Disjoint.mono_right (subset_union_right.trans subset_union_left) hR_disj⟩,
      disjoint_union_left.mpr ⟨hD13, Disjoint.mono_right subset_union_right hR_disj⟩, hD23, ?_⟩
    ext w; simp only [V₁, R, mem_union, Finset.mem_sdiff, mem_univ, true_and, iff_true]; tauto
  have hR_card : #R = Fintype.card V - s := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ,
      card_union_of_disjoint (disjoint_union_left.mpr ⟨hD13, hD23⟩),
      card_union_of_disjoint hD12, hs_eq]
  have hcross_of_disj : ∀ f ∈ H'.edges, Disjoint f R → IsCrossTriple V₁ A₂ A₃ f := by
    intro f hf hdisjR
    have hsubA : f ⊆ A₁ ∪ A₂ ∪ A₃ := fun w hw ↦ by
      by_contra hnot
      exact Finset.disjoint_left.mp hdisjR hw (Finset.mem_sdiff.mpr ⟨mem_univ w, hnot⟩)
    have hle1 : ∀ u v : V, #(f ∩ pairNbd H' u v) ≤ 1 := fun u v ↦ by
      by_contra hgt
      obtain ⟨w₁, hw₁, w₂, hw₂, hne⟩ := one_lt_card.mp (by omega : 1 < #(f ∩ pairNbd H' u v))
      have h0 := pairNbd_indep_shadow hcan (mem_inter.mp hw₁).2 (mem_inter.mp hw₂).2 hne
      have hpos : 0 < H'.codegree {w₁, w₂} := by
        rw [codegree_def, card_pos]; exact ⟨f, mem_filter.mpr ⟨hf, fun t ht ↦ by
          simp only [mem_insert, mem_singleton] at ht; rcases ht with rfl | rfl
          exacts [(mem_inter.mp hw₁).1, (mem_inter.mp hw₂).1]⟩⟩
      omega
    have h1 : #(f ∩ A₁) ≤ 1 := hle1 y z
    have h2 : #(f ∩ A₂) ≤ 1 := hle1 x z
    have h3 : #(f ∩ A₃) ≤ 1 := hle1 x y
    have hsum_f : #(f ∩ A₁) + #(f ∩ A₂) + #(f ∩ A₃) = 3 := by
      rw [← card_union_of_disjoint (Disjoint.mono inter_subset_right inter_subset_right hD12),
        ← card_union_of_disjoint (disjoint_union_left.mpr
          ⟨Disjoint.mono inter_subset_right inter_subset_right hD13,
            Disjoint.mono inter_subset_right inter_subset_right hD23⟩),
        ← inter_union_distrib_left, ← inter_union_distrib_left,
        inter_eq_left.mpr hsubA, H'.edge_card f hf]
    have hV1 : f ∩ V₁ = f ∩ A₁ := by
      rw [inter_union_distrib_left, disjoint_iff_inter_eq_empty.mp hdisjR, union_empty]
    rw [isCrossTriple_iff, hV1]; omega
  have hnoncross_nat : #(H'.edges.filter fun e ↦ ¬ IsCrossTriple V₁ A₂ A₃ e) ≤
      #R * (Fintype.card V).choose 2 := by
    have hcov : H'.edges.filter (fun e ↦ ¬ IsCrossTriple V₁ A₂ A₃ e) ⊆
        R.biUnion fun v ↦ ((univ : Finset V).powersetCard 2).image (insert v) := fun f hf ↦ by
      rcases mem_filter.mp hf with ⟨hfH, hnc⟩
      obtain ⟨v, hvf, hvR⟩ := not_disjoint_iff.mp (fun hd ↦ hnc (hcross_of_disj f hfH hd))
      exact mem_biUnion.mpr ⟨v, hvR, mem_image.mpr ⟨f.erase v, mem_powersetCard.mpr
        ⟨subset_univ _, by rw [card_erase_of_mem hvf, H'.edge_card f hfH]⟩, insert_erase hvf⟩⟩
    exact (card_le_card hcov).trans (card_biUnion_le.trans
      ((sum_le_sum fun _ _ ↦ card_image_le.trans_eq
        (by rw [card_powersetCard, card_univ])).trans_eq (by rw [sum_const, smul_eq_mul])))
  refine ⟨V₁, A₂, A₃, hpart, ?_⟩
  have hcast : (#(H'.edges.filter fun e ↦ ¬ IsCrossTriple V₁ A₂ A₃ e) : ℝ) ≤
      (#R : ℝ) * ((Fintype.card V).choose 2 : ℝ) := by exact_mod_cast hnoncross_nat
  have hR_real : (#R : ℝ) = (Fintype.card V : ℝ) - (s : ℝ) := by
    rw [hR_card, Nat.cast_sub hs_le_n]
  have hchoose_le : ((Fintype.card V).choose 2 : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 2 := by
    rw [cast_choose_two]; linarith
  calc (#(H'.edges.filter fun e ↦ ¬ IsCrossTriple V₁ A₂ A₃ e) : ℝ)
      ≤ (#R : ℝ) * ((Fintype.card V).choose 2 : ℝ) := hcast
    _ ≤ (r * (Fintype.card V : ℝ)) * ((Fintype.card V : ℝ) ^ 2 / 2) :=
        mul_le_mul (hR_real ▸ hns_le) hchoose_le (Nat.cast_nonneg _) (by positivity)
    _ = r / 2 * (Fintype.card V : ℝ) ^ 3 := by ring

private lemma abs_sub_div_three_le_of_mul_mul_ge {a b c n γ ε : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hn : 0 < n) (hε : 0 ≤ ε)
    (hsum : a + b + c = n) (hprod : (1 / 27 - γ) * n ^ 3 ≤ a * b * c)
    (hγ : 12 * γ ≤ ε ^ 2) :
    |a - n / 3| ≤ ε * n := by
  have hbc : 4 * b * c ≤ (n - a) ^ 2 := by nlinarith [sq_nonneg (b - c)]
  have h4 : 4 * (1 / 27 - γ) * n ^ 3 ≤ a * (n - a) ^ 2 := by nlinarith
  have hpoly : (3 * a - n) ^ 2 * (4 * n - 3 * a) = 4 * n ^ 3 - 27 * a * (n - a) ^ 2 := by ring
  have hge_n : n ≤ 4 * n - 3 * a := by linarith
  have hsq1 : n * (3 * a - n) ^ 2 ≤ 108 * γ * n ^ 3 := by
    have hstep : n * (3 * a - n) ^ 2 ≤ (3 * a - n) ^ 2 * (4 * n - 3 * a) := by
      nlinarith [sq_nonneg (3 * a - n)]
    linarith
  have hsq2 : (a - n / 3) ^ 2 ≤ (ε * n) ^ 2 := by
    have hdiv : (3 * a - n) ^ 2 ≤ 108 * γ * n ^ 2 := by nlinarith
    nlinarith [sq_nonneg n]
  have hεn : 0 ≤ ε * n := mul_nonneg hε hn.le
  rw [abs_le]
  exact ⟨by nlinarith [sq_nonneg ((a - n / 3) + ε * n)],
    by nlinarith [sq_nonneg ((a - n / 3) - ε * n)]⟩

private lemma real_mul_mul_le_cube_div_27 {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a * b * c ≤ (a + b + c) ^ 3 / 27 := by
  have h1 : 0 ≤ a * (b - c) ^ 2 := mul_nonneg ha (sq_nonneg _)
  have h2 : 0 ≤ b * (c - a) ^ 2 := mul_nonneg hb (sq_nonneg _)
  have h3 : 0 ≤ c * (a - b) ^ 2 := mul_nonneg hc (sq_nonneg _)
  have h4 : 0 ≤ (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) :=
    mul_nonneg (by linarith) (by positivity)
  have hid : 2 * ((a + b + c) ^ 3 - 27 * (a * b * c)) =
      (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) +
        6 * (a * (b - c) ^ 2 + b * (c - a) ^ 2 + c * (a - b) ^ 2) := by ring
  linarith

universe u in
/-- **Keevash–Mubayi stability for `F_5`-free 3-graphs**: for every `ε > 0`, there exist `δ > 0`
and `N : ℕ` such that every `F_5`-free 3-uniform hypergraph `H` on at least `N` vertices with at
least `(2 / 9 - δ) * C(|V|, 3)` edges is within `ε * |V| ^ 3` in symmetric difference of the
complete tripartite 3-graph on a vertex tripartition `(U₁, U₂, U₃)` whose part sizes all lie
within `ε * |V|` of `|V| / 3`. -/
theorem exists_tripartition_symmDiff_and_balance_of_not_embeds_generalizedTriangle
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∃ N : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V],
      N ≤ Fintype.card V → ∀ H : UniformHypergraph 3 V,
        ¬ generalizedTriangle.Embeds H →
        (2 / 9 - δ) * ((Fintype.card V).choose 3 : ℝ) ≤ (#H.edges : ℝ) →
        ∃ U₁ U₂ U₃ : Finset V, IsTripartition U₁ U₂ U₃ ∧
          (#(H.edges ∆ ((Finset.univ.powersetCard 3).filter (IsCrossTriple U₁ U₂ U₃))) : ℝ) ≤
            ε * (Fintype.card V : ℝ) ^ 3 ∧
          |(#U₁ : ℝ) - (Fintype.card V : ℝ) / 3| ≤ ε * (Fintype.card V : ℝ) ∧
          |(#U₂ : ℝ) - (Fintype.card V : ℝ) / 3| ≤ ε * (Fintype.card V : ℝ) ∧
          |(#U₃ : ℝ) - (Fintype.card V : ℝ) / 3| ≤ ε * (Fintype.card V : ℝ) := by
  let r : ℝ := min (ε ^ 2 / 12) (min (ε / 3) (1 / 2))
  have hr_pos : 0 < r := lt_min (by positivity) (lt_min (by positivity) (by norm_num))
  have hr_sq : r ≤ ε ^ 2 / 12 := min_le_left _ _
  have hr_eps : r ≤ ε / 3 := (min_le_right _ _).trans (min_le_left _ _)
  have hr_half : r ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  let η₀ : ℝ := r ^ 2 / 27
  have hη₀_pos : 0 < η₀ := by positivity
  let δ : ℝ := 3 * η₀
  have hδ_pos : 0 < δ := by positivity
  let N : ℕ := max 3 (max ⌈20 / (9 * η₀)⌉₊ ⌈2 / ε⌉₊)
  refine ⟨δ, hδ_pos, N, fun {V} _ _ hN H hfree hcardH ↦ ?_⟩
  have hn3 : (3 : ℝ) ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast le_trans (le_max_left _ _) hN
  have hn_η₀ : 20 / (9 * η₀) ≤ (Fintype.card V : ℝ) :=
    (Nat.le_ceil _).trans
      (Nat.cast_le.mpr (le_trans ((le_max_left _ _).trans (le_max_right _ _)) hN))
  have hn_ε : 2 / ε ≤ (Fintype.card V : ℝ) :=
    (Nat.le_ceil _).trans
      (Nat.cast_le.mpr (le_trans ((le_max_right _ _).trans (le_max_right _ _)) hN))
  set n : ℝ := (Fintype.card V : ℝ)
  have hn_pos : 0 < n := by linarith
  obtain ⟨H', hH'_sub, hH'_can, hH'_card⟩ := exists_isCancellative_sub_card_edges_ge H hfree
  let η : ℝ := δ / 6 + 10 / (9 * n)
  have hη_le_η₀ : η ≤ η₀ := by
    have h1 : 10 / (9 * n) ≤ η₀ / 2 := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 9 * n)]
      have h2 : 20 ≤ n * (9 * η₀) := (div_le_iff₀ (by positivity : (0 : ℝ) < 9 * η₀)).mp hn_η₀
      linarith
    have hδ6 : δ / 6 = η₀ / 2 := by dsimp [δ]; ring
    dsimp [η]; linarith
  have hη_le : 27 * η ≤ r ^ 2 := by dsimp [η₀] at hη_le_η₀; linarith
  have hH'_lower : (1 / 27 - η) * n ^ 3 ≤ (#H'.edges : ℝ) := by
    have hclean : (#H.edges : ℝ) ≤ (#H'.edges : ℝ) + n ^ 2 := by
      have hc : (#H.edges : ℝ) ≤ (#H'.edges : ℝ) + 2 * ((Fintype.card V).choose 2 : ℝ) := by
        exact_mod_cast hH'_card
      rw [cast_choose_two] at hc
      nlinarith
    have hch : n ^ 3 / 6 - n ^ 2 / 2 ≤ ((Fintype.card V).choose 3 : ℝ) := by
      rw [cast_choose_three]; nlinarith
    have hδ_lt : δ ≤ 2 / 9 := by dsimp [δ, η₀]; nlinarith
    have hprod_le : (2 / 9 - δ) * (n ^ 3 / 6 - n ^ 2 / 2) ≤ (#H.edges : ℝ) :=
      (mul_le_mul_of_nonneg_left hch (by linarith)).trans hcardH
    have hη_mul : η * n ^ 3 = δ / 6 * n ^ 3 + 10 / 9 * n ^ 2 := by
      dsimp [η]; field_simp [hn_pos.ne']
    nlinarith
  obtain ⟨U₁, U₂, U₃, hpart, hnoncross⟩ :=
    exists_tripartition_nonCross_le_of_isCancellative H' hH'_can hr_pos.le hη_le hH'_lower
  let K : Finset (Finset V) := (Finset.univ.powersetCard 3).filter (IsCrossTriple U₁ U₂ U₃)
  have hH'_sdiff_eq : H'.edges \ K = H'.edges.filter (fun e ↦ ¬ IsCrossTriple U₁ U₂ U₃ e) := by
    ext e; simp only [K, Finset.mem_sdiff, mem_filter, mem_powersetCard, subset_univ, true_and]
    refine ⟨fun ⟨he, hnot⟩ ↦ ⟨he, fun hc ↦ hnot ⟨H'.edge_card e he, hc⟩⟩,
      fun ⟨he, hnc⟩ ↦ ⟨he, fun ⟨_, hc⟩ ↦ hnc hc⟩⟩
  have hH'_sdiff : (#(H'.edges \ K) : ℝ) ≤ r / 2 * n ^ 3 := hH'_sdiff_eq ▸ hnoncross
  have hH_sdiff_K : (#(H.edges \ K) : ℝ) ≤ n ^ 2 + r / 2 * n ^ 3 := by
    have hcov : H.edges \ K ⊆ (H.edges \ H'.edges) ∪ (H'.edges \ K) := fun e he ↦ by
      simp only [Finset.mem_sdiff, mem_union] at he ⊢
      by_cases he' : e ∈ H'.edges
      · exact Or.inr ⟨he', he.2⟩
      · exact Or.inl ⟨he.1, he'⟩
    have hnat : #(H.edges \ K) ≤ #(H.edges \ H'.edges) + #(H'.edges \ K) :=
      (card_le_card hcov).trans (card_union_le _ _)
    have hdiff_nat : #(H.edges \ H'.edges) ≤ 2 * (Fintype.card V).choose 2 := by
      have := card_sdiff_add_card_eq_card hH'_sub; omega
    have hdiff_real : (#(H.edges \ H'.edges) : ℝ) ≤ n ^ 2 := by
      have hc : (#(H.edges \ H'.edges) : ℝ) ≤ 2 * ((Fintype.card V).choose 2 : ℝ) := by
        exact_mod_cast hdiff_nat
      rw [cast_choose_two] at hc; nlinarith
    have hcast : (#(H.edges \ K) : ℝ) ≤ (#(H.edges \ H'.edges) : ℝ) + (#(H'.edges \ K) : ℝ) := by
      exact_mod_cast hnat
    linarith
  let γ : ℝ := η + r / 2
  have hγ_le_r : γ ≤ r := by dsimp [γ, η₀] at hη_le_η₀ ⊢; nlinarith
  have hH'_inter_K : (1 / 27 - γ) * n ^ 3 ≤ (#(H'.edges ∩ K) : ℝ) := by
    have hsplit : #(H'.edges \ K) + #(H'.edges ∩ K) = #H'.edges :=
      card_sdiff_add_card_inter H'.edges K
    have hsplit_r : (#(H'.edges \ K) : ℝ) + (#(H'.edges ∩ K) : ℝ) = (#H'.edges : ℝ) := by
      exact_mod_cast hsplit
    dsimp [γ]; linarith
  have hK_card : (#K : ℝ) = (#U₁ : ℝ) * (#U₂ : ℝ) * (#U₃ : ℝ) := by
    exact_mod_cast card_crossTriples_eq_mul_mul hpart
  have hU_sum : (#U₁ : ℝ) + (#U₂ : ℝ) + (#U₃ : ℝ) = n := by
    dsimp [n]; exact_mod_cast card_add_card_add_card_of_isTripartition hpart
  have hK_le : (#K : ℝ) ≤ n ^ 3 / 27 := by
    rw [hK_card, ← hU_sum]
    exact real_mul_mul_le_cube_div_27 (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hK_sdiff_H : (#(K \ H.edges) : ℝ) ≤ γ * n ^ 3 := by
    have hsub1 : K \ H.edges ⊆ K \ (H'.edges ∩ K) := fun e he ↦ by
      rcases Finset.mem_sdiff.mp he with ⟨heK, heNotH⟩
      exact Finset.mem_sdiff.mpr ⟨heK, fun hmem ↦ heNotH (hH'_sub (mem_inter.mp hmem).1)⟩
    have hsplit : #(K \ (H'.edges ∩ K)) + #(H'.edges ∩ K) = #K :=
      card_sdiff_add_card_eq_card inter_subset_right
    have hle1 : (#(K \ H.edges) : ℝ) ≤ (#(K \ (H'.edges ∩ K)) : ℝ) :=
      Nat.cast_le.mpr (card_le_card hsub1)
    have hsplit_r : (#(K \ (H'.edges ∩ K)) : ℝ) + (#(H'.edges ∩ K) : ℝ) = (#K : ℝ) := by
      exact_mod_cast hsplit
    linarith
  have hsd_bound : (#(H.edges ∆ K) : ℝ) ≤ ε * n ^ 3 := by
    have hsd_card : #(H.edges ∆ K) = #(H.edges \ K) + #(K \ H.edges) := by
      rw [symmDiff_def, card_union_of_disjoint disjoint_sdiff_sdiff]
    have hsd_r : (#(H.edges ∆ K) : ℝ) = (#(H.edges \ K) : ℝ) + (#(K \ H.edges) : ℝ) := by
      exact_mod_cast hsd_card
    have hn2_le : n ^ 2 ≤ ε / 2 * n ^ 3 := by
      have h1 : 2 ≤ n * ε := (div_le_iff₀ hε).mp hn_ε
      have h2 : 0 ≤ n ^ 2 := sq_nonneg n
      have h3 : 2 * n ^ 2 ≤ (n * ε) * n ^ 2 := mul_le_mul_of_nonneg_right h1 h2
      linarith
    have hγr : r / 2 + γ ≤ ε / 2 := by linarith
    have hn3_nn : 0 ≤ n ^ 3 := pow_nonneg hn_pos.le 3
    have hmul : (r / 2 + γ) * n ^ 3 ≤ ε / 2 * n ^ 3 := mul_le_mul_of_nonneg_right hγr hn3_nn
    linarith
  have hprod_ge : (1 / 27 - γ) * n ^ 3 ≤ (#U₁ : ℝ) * (#U₂ : ℝ) * (#U₃ : ℝ) := by
    rw [← hK_card]
    exact hH'_inter_K.trans (Nat.cast_le.mpr (card_le_card inter_subset_right))
  have h12γ : 12 * γ ≤ ε ^ 2 := by linarith
  refine ⟨U₁, U₂, U₃, hpart, hsd_bound,
    abs_sub_div_three_le_of_mul_mul_ge (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      hn_pos hε.le hU_sum hprod_ge h12γ,
    abs_sub_div_three_le_of_mul_mul_ge (b := (#U₁ : ℝ)) (c := (#U₃ : ℝ))
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      hn_pos hε.le (by linarith) (by linarith) h12γ,
    abs_sub_div_three_le_of_mul_mul_ge (b := (#U₁ : ℝ)) (c := (#U₂ : ℝ))
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      hn_pos hε.le (by linarith) (by linarith) h12γ⟩

universe u in
/-- **Non-cross-edge Keevash–Mubayi stability**: for every `ε > 0`, there exist `δ > 0` and
`N : ℕ` such that every `F_5`-free 3-uniform hypergraph `H` on `Fintype.card V > N` vertices with
at least `(1 - δ) * balancedTripartiteCount (Fintype.card V)` edges admits a vertex tripartition
`(U₁, U₂, U₃)` with at most `ε * (Fintype.card V) ^ 3` non-cross hyperedges. -/
theorem exists_tripartition_of_not_embeds_generalizedTriangle_of_card_edges_ge
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∃ N : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V],
      N < Fintype.card V → ∀ H : UniformHypergraph 3 V,
        ¬ generalizedTriangle.Embeds H →
        (1 - δ) * (balancedTripartiteCount (Fintype.card V) : ℝ) ≤ (#H.edges : ℝ) →
        ∃ U₁ U₂ U₃ : Finset V, IsTripartition U₁ U₂ U₃ ∧
          (#(H.edges.filter fun e ↦ ¬ IsCrossTriple U₁ U₂ U₃ e) : ℝ) ≤
            ε * (Fintype.card V : ℝ) ^ 3 := by
  obtain ⟨δ₁, hδ₁, N₁, hstab⟩ :=
    exists_tripartition_symmDiff_and_balance_of_not_embeds_generalizedTriangle.{u} ε hε
  let δ' : ℝ := min δ₁ (1 / 9)
  have hδ'_pos : 0 < δ' := lt_min hδ₁ (by norm_num)
  have hδ'_le1 : δ' ≤ δ₁ := min_le_left _ _
  have hδ'_le9 : δ' ≤ 1 / 9 := min_le_right _ _
  let δ : ℝ := 9 / 4 * δ'
  have hδ_pos : 0 < δ := by positivity
  let N : ℕ := max N₁ (max 3 ⌈4 / δ'⌉₊)
  refine ⟨δ, hδ_pos, N, fun {V} _ _ hN H hfree hcard ↦ ?_⟩
  have hN₁ : N₁ ≤ Fintype.card V := le_trans (le_max_left _ _) (Nat.le_of_lt hN)
  have hn3 : (3 : ℝ) ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast le_trans ((le_max_left _ _).trans (le_max_right _ _)) (Nat.le_of_lt hN)
  have hn_δ' : 4 / δ' ≤ (Fintype.card V : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr
      (le_trans ((le_max_right _ _).trans (le_max_right _ _)) (Nat.le_of_lt hN)))
  set n : ℝ := (Fintype.card V : ℝ)
  have hchoose_le : ((Fintype.card V).choose 3 : ℝ) ≤ n ^ 3 / 6 := by
    rw [cast_choose_three]; nlinarith
  have hbal_ge : (n ^ 3 - 3 * n - 2) / 27 ≤ (balancedTripartiteCount (Fintype.card V) : ℝ) :=
    (balancedTripartiteCount_real_bounds (Fintype.card V)).1
  have hcard' : (2 / 9 - δ₁) * ((Fintype.card V).choose 3 : ℝ) ≤ (#H.edges : ℝ) := by
    have hstep1 : (2 / 9 - δ₁) * ((Fintype.card V).choose 3 : ℝ) ≤
        (2 / 9 - δ') * ((Fintype.card V).choose 3 : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    have hstep2 : (2 / 9 - δ') * ((Fintype.card V).choose 3 : ℝ) ≤ (2 / 9 - δ') * (n ^ 3 / 6) :=
      mul_le_mul_of_nonneg_left hchoose_le (by linarith)
    have hstep3 : (2 / 9 - δ') * (n ^ 3 / 6) ≤ (1 - δ) * ((n ^ 3 - 3 * n - 2) / 27) := by
      have h4 : 4 ≤ n * δ' := (div_le_iff₀ hδ'_pos).mp hn_δ'
      have hδ_le : δ ≤ 1 / 4 := by dsimp [δ]; linarith
      have hmul : 4 * n ^ 2 ≤ δ' * n ^ 3 := by nlinarith [sq_nonneg n]
      dsimp [δ]; nlinarith
    have hstep4 : (1 - δ) * ((n ^ 3 - 3 * n - 2) / 27) ≤
        (1 - δ) * (balancedTripartiteCount (Fintype.card V) : ℝ) :=
      mul_le_mul_of_nonneg_left hbal_ge (by dsimp [δ]; linarith)
    linarith
  obtain ⟨U₁, U₂, U₃, hpart, hsd, -, -, -⟩ := hstab hN₁ H hfree hcard'
  refine ⟨U₁, U₂, U₃, hpart, ?_⟩
  have hsub : H.edges.filter (fun e ↦ ¬ IsCrossTriple U₁ U₂ U₃ e) ⊆
      H.edges ∆ ((Finset.univ.powersetCard 3).filter (IsCrossTriple U₁ U₂ U₃)) := fun e he ↦ by
    rcases mem_filter.mp he with ⟨heH, hnc⟩
    rw [mem_symmDiff]
    exact Or.inl ⟨heH, fun hk ↦ hnc (mem_filter.mp hk).2⟩
  exact (Nat.cast_le.mpr (card_le_card hsub)).trans hsd

/-! ### 5. Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- Positive witness: `({0, 3}, {1, 4}, {2, 5})` is a vertex tripartition of `Fin 6`. -/
theorem isTripartition_fin6_witness :
    IsTripartition ({0, 3} : Finset (Fin 6)) {1, 4} {2, 5} := by rw [isTripartition_iff]; decide

/-- Negative witness: `({0, 1}, {1, 2}, {3, 4, 5})` is not a vertex tripartition of `Fin 6` since
the first two parts share vertex `1`. -/
theorem not_isTripartition_fin6_witness :
    ¬ IsTripartition ({0, 1} : Finset (Fin 6)) {1, 2} {3, 4, 5} := by
  rw [isTripartition_iff]; decide

/-- Positive witness: `{0, 1, 2}` is a cross triple for `({0, 3}, {1, 4}, {2, 5})` on `Fin 6`. -/
theorem isCrossTriple_fin6_witness :
    IsCrossTriple ({0, 3} : Finset (Fin 6)) {1, 4} {2, 5} {0, 1, 2} := by
  rw [isCrossTriple_iff]; decide

/-- Negative witness: `{0, 3, 1}` is not a cross triple for `({0, 3}, {1, 4}, {2, 5})` on `Fin 6`.
-/
theorem not_isCrossTriple_fin6_witness :
    ¬ IsCrossTriple ({0, 3} : Finset (Fin 6)) {1, 4} {2, 5} {0, 3, 1} := by
  rw [isCrossTriple_iff]; decide

end Witnesses

end TauCeti.UniformHypergraph
