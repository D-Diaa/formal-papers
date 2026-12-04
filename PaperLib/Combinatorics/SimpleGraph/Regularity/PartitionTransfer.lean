module

public import PaperLib.Combinatorics.SimpleGraph.Regularity.CutNormSampling
public import Mathlib.Order.Partition.Finpartition

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coupling-Partition Transfer and Regularity Inheritance

General Frieze–Kannan / Lovász–Szegedy / Fischer–Newman coupling-partition transfer lemmas:
independent vertex-coloring product weights, second-moment bounds for linear and pairwise vertex
statistics, signed bilinear coupling cut-norm estimates, weighted `C₄` bounds via coupling cut-norm
and graph uniformity, and pushing a vertex partition across a finite coupling while preserving
part sizes, off-diagonal edge densities, and almost all uniform pairs under standard Lean axioms.

## Main definitions

- `PaperLib.SimpleGraph.coloringProductWeight`: product measure on vertex colorings `V → κ`.

## Main results

- `PaperLib.SimpleGraph.sum_coloringProductWeight_mul_sum_sub_sq_le`,
  `PaperLib.SimpleGraph.sum_coloringProductWeight_mul_pair_sub_sq_le`: second-moment bounds for
  linear and off-diagonal pairwise statistics.
- `PaperLib.SimpleGraph.hasCouplingCutNormLe_signed`: `[-1, 1]` coupling cut-norm bound.
- `PaperLib.SimpleGraph.abs_weighted_c4Sum_le_of_coupling`: weighted `C₄` bound via uniformity.
- `PaperLib.SimpleGraph.exists_pushed_partition_of_couplingCutNorm`: coupling-partition transfer.

## References

- A. Frieze and R. Kannan, *Quick approximation to matrices and applications*, Combinatorica 19
  (1999), no. 2, 175–220.
- L. Lovász and B. Szegedy, *Limits of dense graph sequences*, J. Combin. Theory Ser. B 96
  (2006), no. 6, 933–957.
- E. Fischer and I. Newman, *Testing versus estimation of graph properties*, SIAM J. Comput. 37
  (2007), no. 2, 482–501.
-/

public section

open Finset

namespace PaperLib.SimpleGraph

/-! ### Section 1: Independent Vertex-Coloring Product Weights -/

/-- Product weight of a vertex coloring `c : V → κ` induced by vertex-wise color weights
`w : κ → V → ℝ`. -/
noncomputable def coloringProductWeight {V κ : Type*} [Fintype V]
    (w : κ → V → ℝ) (c : V → κ) : ℝ :=
  ∏ v : V, w (c v) v

private lemma coloringProductWeight_def {V κ : Type*} [Fintype V]
    (w : κ → V → ℝ) (c : V → κ) :
    coloringProductWeight w c = ∏ v : V, w (c v) v := (rfl)

/-- Every coloring product weight is nonnegative when all vertex-wise weights are nonnegative. -/
theorem coloringProductWeight_nonneg {V κ : Type*} [Fintype V]
    {w : κ → V → ℝ} (hw : ∀ i v, 0 ≤ w i v) (c : V → κ) :
    0 ≤ coloringProductWeight w c :=
  prod_nonneg fun v _ ↦ hw (c v) v

/-- The coloring product weights sum to `1` when the weights at each vertex sum to `1`. -/
theorem sum_coloringProductWeight_eq_one {V κ : Type*} [Fintype V] [Fintype κ] [DecidableEq V]
    {w : κ → V → ℝ} (hw : ∀ v, ∑ i : κ, w i v = 1) :
    ∑ c : V → κ, coloringProductWeight w c = 1 := by
  simp_rw [coloringProductWeight_def, ← Fintype.prod_sum fun v i ↦ w i v, hw, prod_const_one]

/-- Expectation of a product of vertex observables over `coloringProductWeight w`. -/
theorem sum_coloringProductWeight_mul_prod_finset {V κ : Type*} [Fintype V] [Fintype κ]
    [DecidableEq V] {w : κ → V → ℝ} (hw : ∀ v, ∑ i : κ, w i v = 1)
    (S : Finset V) (f : V → κ → ℝ) :
    ∑ c : V → κ, coloringProductWeight w c * ∏ v ∈ S, f v (c v) =
      ∏ v ∈ S, ∑ i : κ, w i v * f v i := by
  let g : V → κ → ℝ := fun v i ↦ if v ∈ S then f v i else 1
  have h1 : ∀ c : V → κ, coloringProductWeight w c * ∏ v ∈ S, f v (c v) =
      ∏ v : V, w (c v) v * g v (c v) := fun c ↦ by
    rw [show ∏ v ∈ S, f v (c v) = ∏ v : V, g v (c v) from (prod_congr rfl fun v hv ↦ by
      simp [g, hv]).trans (prod_subset (subset_univ S) fun v _ hv ↦ by simp [g, hv]),
      coloringProductWeight_def, prod_mul_distrib]
  simp_rw [h1, ← Fintype.prod_sum fun v i ↦ w i v * g v i, show ∀ v : V, ∑ i : κ, w i v * g v i =
    if v ∈ S then ∑ i : κ, w i v * f v i else 1 from fun v ↦ by by_cases hv : v ∈ S <;>
    simp [g, hv, hw]]
  exact (prod_subset (subset_univ S) fun v _ hv ↦ by simp [hv]).symm.trans
    (prod_congr rfl fun v hv ↦ by simp [hv])

/-- Second-moment bound for a sum of independent bounded vertex observables under
`coloringProductWeight w`. -/
theorem sum_coloringProductWeight_mul_sum_sub_sq_le {V κ : Type*} [Fintype V] [Fintype κ]
    [DecidableEq V] {w : κ → V → ℝ} (hw0 : ∀ i v, 0 ≤ w i v)
    (hw1 : ∀ v, ∑ i : κ, w i v = 1) (f : V → κ → ℝ) (hf : ∀ v i, |f v i| ≤ 1) :
    let μ : ℝ := ∑ v : V, ∑ i : κ, w i v * f v i
    ∑ c : V → κ, coloringProductWeight w c * (∑ v : V, f v (c v) - μ) ^ 2 ≤
      (Fintype.card V : ℝ) := by
  let μv : V → ℝ := fun v ↦ ∑ i : κ, w i v * f v i
  let g : V → κ → ℝ := fun v i ↦ f v i - μv v
  have hmean : ∀ v : V, ∑ i : κ, w i v * g v i = 0 := fun v ↦ by
    simp_rw [g, mul_sub, sum_sub_distrib, ← sum_mul, hw1 v, one_mul, μv, sub_self]
  have hdiag : ∀ v : V, ∑ c : V → κ, coloringProductWeight w c * g v (c v) ^ 2 ≤ 1 := fun v ↦ by
    have h1 := sum_coloringProductWeight_mul_prod_finset hw1 {v} (fun u i ↦ g u i ^ 2)
    simp_rw [prod_singleton] at h1; rw [h1]
    have hexp : ∑ i : κ, w i v * g v i ^ 2 = (∑ i : κ, w i v * f v i ^ 2) - μv v ^ 2 := by
      simp_rw [g, sub_sq, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
      rw [show ∑ i : κ, w i v * (2 * f v i * μv v) = 2 * μv v ^ 2 from by
        rw [show ∑ i : κ, w i v * (2 * f v i * μv v) = 2 * μv v * ∑ i : κ, w i v * f v i from by
          rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring]; dsimp only [μv]; ring,
        show ∑ i : κ, w i v * μv v ^ 2 = μv v ^ 2 by rw [← sum_mul, hw1 v, one_mul]]; ring
    have hf2 : ∑ i : κ, w i v * f v i ^ 2 ≤ 1 := (sum_le_sum fun i _ ↦
      mul_le_of_le_one_right (hw0 i v) ((sq_le_one_iff_abs_le_one _).2 (hf v i))).trans_eq (hw1 v)
    rw [hexp]; linarith [sq_nonneg (μv v)]
  have hoff : ∀ u v : V, u ≠ v →
      ∑ c : V → κ, coloringProductWeight w c * (g u (c u) * g v (c v)) = 0 := fun u v hne ↦ by
    have h1 := sum_coloringProductWeight_mul_prod_finset hw1 {u, v} g
    simp_rw [prod_pair hne] at h1; rw [h1, hmean u, zero_mul]
  calc ∑ c : V → κ, coloringProductWeight w c * (∑ v : V, f v (c v) - ∑ v : V, μv v) ^ 2
      = ∑ c : V → κ, coloringProductWeight w c * ∑ u : V, ∑ v : V, g u (c u) * g v (c v) :=
        sum_congr rfl fun c _ ↦ by rw [show ∑ v : V, f v (c v) - ∑ v : V, μv v =
          ∑ v : V, g v (c v) from by simp only [g, sum_sub_distrib], sq, sum_mul_sum]
    _ = ∑ u : V, ∑ v : V, ∑ c : V → κ, coloringProductWeight w c * (g u (c u) * g v (c v)) := by
        simp_rw [mul_sum]; rw [sum_comm]; exact sum_congr rfl fun _ _ ↦ sum_comm
    _ = ∑ v : V, ∑ c : V → κ, coloringProductWeight w c * g v (c v) ^ 2 :=
        sum_congr rfl fun u _ ↦ by rw [sum_eq_single u (fun v _ hne ↦ hoff u v hne.symm)
          (fun hn ↦ absurd (mem_univ u) hn)]; simp_rw [sq]
    _ ≤ ∑ _v : V, (1 : ℝ) := sum_le_sum fun v _ ↦ hdiag v
    _ = (Fintype.card V : ℝ) := by simp

private lemma sum_coloringProductWeight_mul_pair_eq {V κ : Type*} [Fintype V] [Fintype κ]
    [DecidableEq V] [DecidableEq κ] {w : κ → V → ℝ} (hw1 : ∀ v, ∑ i : κ, w i v = 1)
    {u₁ u₂ : V} (h12 : u₁ ≠ u₂) (k₁ k₂ : κ) :
    ∑ c : V → κ, coloringProductWeight w c *
        ((if c u₁ = k₁ then (1 : ℝ) else 0) * (if c u₂ = k₂ then 1 else 0)) =
      w k₁ u₁ * w k₂ u₂ := by
  let f : V → κ → ℝ := fun v k ↦
    if v = u₁ then (if k = k₁ then 1 else 0) else (if k = k₂ then 1 else 0)
  have hf1 : ∀ k, f u₁ k = if k = k₁ then 1 else 0 := fun k ↦ by simp [f]
  have hf2 : ∀ k, f u₂ k = if k = k₂ then 1 else 0 := fun k ↦ by simp [f, h12.symm]
  simp_rw [show ∀ c : V → κ, (if c u₁ = k₁ then (1 : ℝ) else 0) * (if c u₂ = k₂ then 1 else 0) =
      ∏ v ∈ ({u₁, u₂} : Finset V), f v (c v) from fun c ↦ by rw [prod_pair h12, hf1, hf2],
    sum_coloringProductWeight_mul_prod_finset hw1, prod_pair h12, hf1, hf2]
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]

private lemma sum_coloringProductWeight_mul_quad_eq {V κ : Type*} [Fintype V] [Fintype κ]
    [DecidableEq V] [DecidableEq κ] {w : κ → V → ℝ} (hw1 : ∀ v, ∑ i : κ, w i v = 1)
    {u₁ u₂ u₃ u₄ : V} (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h14 : u₁ ≠ u₄)
    (h23 : u₂ ≠ u₃) (h24 : u₂ ≠ u₄) (h34 : u₃ ≠ u₄) (k₁ k₂ k₃ k₄ : κ) :
    ∑ c : V → κ, coloringProductWeight w c *
        ((if c u₁ = k₁ then (1 : ℝ) else 0) * (if c u₂ = k₂ then 1 else 0) *
         (if c u₃ = k₃ then 1 else 0) * (if c u₄ = k₄ then 1 else 0)) =
      w k₁ u₁ * w k₂ u₂ * w k₃ u₃ * w k₄ u₄ := by
  let S : Finset V := {u₁, u₂, u₃, u₄}
  let f : V → κ → ℝ := fun v k ↦
    if v = u₁ then (if k = k₁ then 1 else 0) else if v = u₂ then (if k = k₂ then 1 else 0)
    else if v = u₃ then (if k = k₃ then 1 else 0) else (if k = k₄ then 1 else 0)
  have hu1 : u₁ ∉ ({u₂, u₃, u₄} : Finset V) := by simp [h12, h13, h14]
  have hu2 : u₂ ∉ ({u₃, u₄} : Finset V) := by simp [h23, h24]
  have hu3 : u₃ ∉ ({u₄} : Finset V) := by simp [h34]
  have hf1 : ∀ k, f u₁ k = if k = k₁ then 1 else 0 := fun k ↦ by simp [f]
  have hf2 : ∀ k, f u₂ k = if k = k₂ then 1 else 0 := fun k ↦ by simp [f, h12.symm]
  have hf3 : ∀ k, f u₃ k = if k = k₃ then 1 else 0 := fun k ↦ by simp [f, h13.symm, h23.symm]
  have hf4 : ∀ k, f u₄ k = if k = k₄ then 1 else 0 := fun k ↦ by
    simp [f, h14.symm, h24.symm, h34.symm]
  simp_rw [show ∀ c : V → κ, (if c u₁ = k₁ then (1 : ℝ) else 0) * (if c u₂ = k₂ then 1 else 0) *
      (if c u₃ = k₃ then 1 else 0) * (if c u₄ = k₄ then 1 else 0) = ∏ v ∈ S, f v (c v) from
    fun c ↦ by dsimp only [S]; rw [prod_insert hu1, prod_insert hu2, prod_insert hu3,
      prod_singleton, hf1, hf2, hf3, hf4]; ring, sum_coloringProductWeight_mul_prod_finset hw1]
  dsimp only [S]; rw [prod_insert hu1, prod_insert hu2, prod_insert hu3, prod_singleton]
  simp only [hf1, hf2, hf3, hf4, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]
  ring

/-- Second-moment bound for off-diagonal pairwise indicator statistics under
`coloringProductWeight w`. -/
theorem sum_coloringProductWeight_mul_pair_sub_sq_le {V κ : Type*} [Fintype V] [Fintype κ]
    [DecidableEq V] [DecidableEq κ] {w : κ → V → ℝ} (hw0 : ∀ i v, 0 ≤ w i v)
    (hw1 : ∀ v, ∑ i : κ, w i v = 1) (i j : κ) (a : V → V → ℝ) (ha : ∀ u v, |a u v| ≤ 1) :
    let X : (V → κ) → ℝ := fun c ↦
      ∑ u : V, ∑ v : V, if u ≠ v then a u v * (if c u = i ∧ c v = j then (1 : ℝ) else 0) else 0
    let μ : ℝ := ∑ u : V, ∑ v : V, if u ≠ v then a u v * (w i u * w j v) else 0
    ∑ c : V → κ, coloringProductWeight w c * (X c - μ) ^ 2 ≤ 6 * (Fintype.card V : ℝ) ^ 3 := by
  let off : Finset (V × V) := (univ : Finset V).offDiag
  have hoff_eq : off = (univ ×ˢ univ).filter (fun p : V × V ↦ p.1 ≠ p.2) := by
    ext ⟨u, v⟩; simp [off, mem_offDiag]
  let δ : V × V → (V → κ) → ℝ := fun p c ↦
    (if c p.1 = i then (1 : ℝ) else 0) * (if c p.2 = j then 1 else 0) - w i p.1 * w j p.2
  have hsub_eq : ∀ c : V → κ,
      (∑ u : V, ∑ v : V, if u ≠ v then a u v * (if c u = i ∧ c v = j then (1 : ℝ) else 0) else 0) -
        (∑ u : V, ∑ v : V, if u ≠ v then a u v * (w i u * w j v) else 0) =
      ∑ p ∈ off, a p.1 p.2 * δ p c := fun c ↦ by
    rw [hoff_eq, sum_filter, sum_product, ← sum_sub_distrib]
    refine sum_congr rfl fun u _ ↦ ?_; rw [← sum_sub_distrib]
    refine sum_congr rfl fun v _ ↦ ?_; by_cases huv : u = v; · simp [huv]
    · dsimp only [δ]; by_cases h1 : c u = i <;> by_cases h2 : c v = j <;>
        simp [huv, h1, h2]; ring
  have hw_le1 : ∀ k v, w k v ≤ 1 := fun k v ↦
    (single_le_sum (fun k' _ ↦ hw0 k' v) (mem_univ k)).trans_eq (hw1 v)
  have hdisj : ∀ p ∈ off, ∀ q ∈ off, Disjoint ({p.1, p.2} : Finset V) {q.1, q.2} →
      ∑ c : V → κ, coloringProductWeight w c * (δ p c * δ q c) = 0 := fun p hp q hq hdisj ↦ by
    have hpne := (mem_offDiag.1 hp).2.2; have hqne := (mem_offDiag.1 hq).2.2
    have hne : ∀ x ∈ ({p.1, p.2} : Finset V), ∀ y ∈ ({q.1, q.2} : Finset V), x ≠ y :=
      fun x hx y hy hxy ↦ Finset.disjoint_left.1 hdisj hx (hxy ▸ hy)
    let I₁ : (V → κ) → ℝ := fun c ↦
      (if c p.1 = i then (1 : ℝ) else 0) * (if c p.2 = j then 1 else 0)
    let I₂ : (V → κ) → ℝ := fun c ↦
      (if c q.1 = i then (1 : ℝ) else 0) * (if c q.2 = j then 1 else 0)
    let μ₁ := w i p.1 * w j p.2; let μ₂ := w i q.1 * w j q.2
    simp_rw [show ∀ c : V → κ, coloringProductWeight w c * (δ p c * δ q c) =
      coloringProductWeight w c * (I₁ c * I₂ c) - μ₁ * (coloringProductWeight w c * I₂ c) -
        μ₂ * (coloringProductWeight w c * I₁ c) + (μ₁ * μ₂) * coloringProductWeight w c from
      fun c ↦ by dsimp only [δ, I₁, I₂, μ₁, μ₂]; ring, sum_add_distrib, sum_sub_distrib, ← mul_sum]
    have h12 : ∑ c : V → κ, coloringProductWeight w c * (I₁ c * I₂ c) = μ₁ * μ₂ := by
      simp_rw [show ∀ c : V → κ, I₁ c * I₂ c = (if c p.1 = i then (1 : ℝ) else 0) *
          (if c p.2 = j then 1 else 0) * (if c q.1 = i then 1 else 0) *
          (if c q.2 = j then 1 else 0) from fun c ↦ by dsimp only [I₁, I₂]; ring]
      exact (sum_coloringProductWeight_mul_quad_eq hw1 hpne (hne p.1 (by simp) q.1 (by simp))
        (hne p.1 (by simp) q.2 (by simp)) (hne p.2 (by simp) q.1 (by simp))
        (hne p.2 (by simp) q.2 (by simp)) hqne i j i j).trans (by dsimp only [μ₁, μ₂]; ring)
    rw [h12, sum_coloringProductWeight_mul_pair_eq hw1 hpne i j,
      sum_coloringProductWeight_mul_pair_eq hw1 hqne i j, sum_coloringProductWeight_eq_one hw1]
    ring
  have hbd_pair : ∀ p q : V × V,
      (a p.1 p.2 * a q.1 q.2) * ∑ c : V → κ, coloringProductWeight w c * (δ p c * δ q c) ≤ 1 :=
    fun p q ↦ by
      have hδ1 : ∀ r c, |δ r c| ≤ 1 := fun r c ↦ by
        have hw1' : w i r.1 * w j r.2 ≤ 1 :=
          (mul_le_mul (hw_le1 i r.1) (hw_le1 j r.2) (hw0 j r.2) zero_le_one).trans_eq (one_mul _)
        have hw0' := mul_nonneg (hw0 i r.1) (hw0 j r.2)
        dsimp only [δ]; rw [abs_sub_le_iff]; split_ifs <;> constructor <;> linarith
      rw [mul_sum]; refine (sum_le_sum fun c _ ↦ ?_).trans_eq (sum_coloringProductWeight_eq_one hw1)
      have h1 : |a p.1 p.2 * a q.1 q.2| ≤ 1 := by
        rw [abs_mul]; exact (mul_le_mul (ha _ _) (ha _ _) (abs_nonneg _) zero_le_one).trans_eq
          (one_mul _)
      have h2 : |δ p c * δ q c| ≤ 1 := by
        rw [abs_mul]; exact (mul_le_mul (hδ1 p c) (hδ1 q c) (abs_nonneg _) zero_le_one).trans_eq
          (one_mul _)
      have h3 : |(a p.1 p.2 * a q.1 q.2) * (δ p c * δ q c)| ≤ 1 := by
        rw [abs_mul]; exact (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      exact (mul_le_of_le_one_right (coloringProductWeight_nonneg hw0 c) (abs_le.1 h3).2).trans_eq'
        (by ring)
  have hcount : ∀ p : V × V, (#(off.filter fun q ↦
      ¬Disjoint ({p.1, p.2} : Finset V) {q.1, q.2}) : ℝ) ≤ 4 * (Fintype.card V : ℝ) := fun p ↦ by
    have hsub : off.filter (fun q ↦ ¬Disjoint ({p.1, p.2} : Finset V) {q.1, q.2}) ⊆
        ({p.1, p.2} ×ˢ univ) ∪ (univ ×ˢ {p.1, p.2}) := fun q hq ↦ by
      obtain ⟨z, hz1, hz2⟩ := Finset.not_disjoint_iff.1 (mem_filter.1 hq).2
      rcases mem_insert.1 hz2 with rfl | hz2'
      · exact mem_union_left _ (mem_product.2 ⟨hz1, mem_univ _⟩)
      · obtain rfl := mem_singleton.1 hz2'
        exact mem_union_right _ (mem_product.2 ⟨mem_univ _, hz1⟩)
    exact_mod_cast (card_le_card hsub).trans ((card_union_le _ _).trans (by
      simp only [card_product, card_univ]; have := card_le_two (a := p.1) (b := p.2); nlinarith))
  have hoff_card : (#off : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 :=
    mod_cast (hoff_eq ▸ (card_filter_le _ _).trans (by simp) :
      #off ≤ Fintype.card V * Fintype.card V).trans_eq (sq _).symm
  have hV3 : 0 ≤ (Fintype.card V : ℝ) ^ 3 := pow_nonneg (Nat.cast_nonneg _) 3
  calc ∑ c : V → κ, coloringProductWeight w c *
        ((∑ u : V, ∑ v : V, if u ≠ v then a u v *
            (if c u = i ∧ c v = j then (1 : ℝ) else 0) else 0) -
          ∑ u : V, ∑ v : V, if u ≠ v then a u v * (w i u * w j v) else 0) ^ 2
      = ∑ c : V → κ, coloringProductWeight w c *
          ∑ p ∈ off, ∑ q ∈ off, (a p.1 p.2 * a q.1 q.2) * (δ p c * δ q c) :=
        sum_congr rfl fun c _ ↦ by
          rw [hsub_eq c, sq, sum_mul_sum]; congr 1
          exact sum_congr rfl fun p _ ↦ sum_congr rfl fun q _ ↦ by ring
    _ = ∑ p ∈ off, ∑ q ∈ off,
          (a p.1 p.2 * a q.1 q.2) * ∑ c : V → κ, coloringProductWeight w c * (δ p c * δ q c) := by
        simp_rw [mul_sum]; rw [sum_comm]; exact sum_congr rfl fun p _ ↦
          sum_comm.trans (sum_congr rfl fun q _ ↦ sum_congr rfl fun c _ ↦ by ring)
    _ = ∑ p ∈ off, ∑ q ∈ off with ¬Disjoint ({p.1, p.2} : Finset V) {q.1, q.2},
          (a p.1 p.2 * a q.1 q.2) * ∑ c : V → κ, coloringProductWeight w c * (δ p c * δ q c) :=
        sum_congr rfl fun p hp ↦ by
          have hzero : ∑ q ∈ off with ¬¬Disjoint ({p.1, p.2} : Finset V) {q.1, q.2},
              (a p.1 p.2 * a q.1 q.2) *
                ∑ c : V → κ, coloringProductWeight w c * (δ p c * δ q c) = 0 :=
            sum_eq_zero fun q hq ↦ by
              rw [hdisj p hp q (mem_filter.1 hq).1 (of_not_not (mem_filter.1 hq).2), mul_zero]
          rw [← sum_filter_add_sum_filter_not off
            (fun q ↦ ¬Disjoint ({p.1, p.2} : Finset V) {q.1, q.2}), hzero, add_zero]
    _ ≤ ∑ p ∈ off, ∑ _q ∈ off.filter (fun q ↦
          ¬Disjoint ({p.1, p.2} : Finset V) {q.1, q.2}), (1 : ℝ) :=
        sum_le_sum fun p _ ↦ sum_le_sum fun q _ ↦ hbd_pair p q
    _ ≤ ∑ _p ∈ off, 4 * (Fintype.card V : ℝ) :=
        sum_le_sum fun p _ ↦ by simpa only [sum_const, nsmul_eq_mul, mul_one] using hcount p
    _ = (#off : ℝ) * (4 * (Fintype.card V : ℝ)) := by simp [sum_const, nsmul_eq_mul]
    _ ≤ (Fintype.card V : ℝ) ^ 2 * (4 * (Fintype.card V : ℝ)) := by gcongr
    _ ≤ 6 * (Fintype.card V : ℝ) ^ 3 := by nlinarith

/-! ### Section 2: Signed Coupling Cut-Norm and Weighted `C₄` Bound -/

/-- Extreme-point `[-1, 1]` extension of `HasCouplingCutNormLe`: testing against any
`[-1, 1]`-valued functions `f, g : α × β → ℝ` incurs at most `4 * ε`. -/
theorem hasCouplingCutNormLe_signed {α β : Type*} [Fintype α] [Fintype β]
    {H : SimpleGraph α} [DecidableRel H.Adj] {G : SimpleGraph β} [DecidableRel G.Adj]
    {π : α → β → ℝ} {ε : ℝ} (hcut : HasCouplingCutNormLe H G π ε)
    {f g : α × β → ℝ} (hf : ∀ x, |f x| ≤ 1) (hg : ∀ x, |g x| ≤ 1) :
    |∑ a : α, ∑ b : β, ∑ a' : α, ∑ b' : β,
        π a b * π a' b' * f (a, b) * g (a', b') *
          ((if H.Adj a a' then (1 : ℝ) else 0) - (if G.Adj b b' then (1 : ℝ) else 0))| ≤
      4 * ε := by
  rw [hasCouplingCutNormLe_iff] at hcut
  let fp : α × β → ℝ := fun x ↦ max (f x) 0; let fm : α × β → ℝ := fun x ↦ max (-f x) 0
  let gp : α × β → ℝ := fun x ↦ max (g x) 0; let gm : α × β → ℝ := fun x ↦ max (-g x) 0
  have hfp : ∀ x, 0 ≤ fp x ∧ fp x ≤ 1 := fun x ↦
    ⟨le_max_right _ _, max_le (abs_le.1 (hf x)).2 zero_le_one⟩
  have hfm : ∀ x, 0 ≤ fm x ∧ fm x ≤ 1 := fun x ↦
    ⟨le_max_right _ _, max_le (by linarith [(abs_le.1 (hf x)).1]) zero_le_one⟩
  have hgp : ∀ x, 0 ≤ gp x ∧ gp x ≤ 1 := fun x ↦
    ⟨le_max_right _ _, max_le (abs_le.1 (hg x)).2 zero_le_one⟩
  have hgm : ∀ x, 0 ≤ gm x ∧ gm x ≤ 1 := fun x ↦
    ⟨le_max_right _ _, max_le (by linarith [(abs_le.1 (hg x)).1]) zero_le_one⟩
  let B : (α × β → ℝ) → (α × β → ℝ) → ℝ := fun u v ↦
    ∑ a : α, ∑ b : β, ∑ a' : α, ∑ b' : β, π a b * π a' b' * u (a, b) * v (a', b') *
      ((if H.Adj a a' then (1 : ℝ) else 0) - (if G.Adj b b' then (1 : ℝ) else 0))
  have hsplit : B f g = (B fp gp - B fp gm) - (B fm gp - B fm gm) := by
    dsimp only [B]; simp only [← sum_sub_distrib]
    refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦
      sum_congr rfl fun a' _ ↦ sum_congr rfl fun b' _ ↦ ?_
    have hf_eq : f (a, b) = fp (a, b) - fm (a, b) := by
      rcases le_total 0 (f (a, b)) with h | h <;> simp [fp, fm, h]
    have hg_eq : g (a', b') = gp (a', b') - gm (a', b') := by
      rcases le_total 0 (g (a', b')) with h | h <;> simp [gp, gm, h]
    rw [hf_eq, hg_eq]; ring
  change |B f g| ≤ 4 * ε; rw [hsplit]
  linarith [hcut fp gp hfp hgp, hcut fp gm hfp hgm, hcut fm gp hfm hgp, hcut fm gm hfm hgm,
    abs_sub (B fp gp - B fp gm) (B fm gp - B fm gm),
    abs_sub (B fp gp) (B fp gm), abs_sub (B fm gp) (B fm gm)]

private lemma sum_mem_eq_sum_ite {α : Type*} [Fintype α] (A : Finset α)
    [DecidablePred (· ∈ A)] (f : α → ℝ) :
    ∑ a ∈ A, f a = ∑ a : α, (if a ∈ A then (1 : ℝ) else 0) * f a := by
  calc ∑ a ∈ A, f a = ∑ a ∈ univ.filter (· ∈ A), f a := by congr 1; ext a; simp
    _ = ∑ a : α, if a ∈ A then f a else 0 := sum_filter _ _
    _ = ∑ a : α, (if a ∈ A then (1 : ℝ) else 0) * f a :=
      sum_congr rfl fun a _ ↦ by by_cases ha : a ∈ A <;> simp [ha]

private lemma sum_coe_mem_eq_sum_ite {α : Type*} [Fintype α] (A : Finset α)
    [DecidablePred (· ∈ A)] (f : α → ℝ) :
    ∑ a : A, f a.1 = ∑ a : α, (if a ∈ A then (1 : ℝ) else 0) * f a :=
  (Finset.sum_coe_sort A f).trans (sum_mem_eq_sum_ite A f)

private lemma coupling_row_abs_le {α β : Type*} [Fintype α] [Fintype β]
    (hα0 : (0 : ℝ) < Fintype.card α) {π : α → β → ℝ}
    (hπ0 : ∀ a b, 0 ≤ π a b) (hπr : ∀ a, ∑ b : β, π a b = (Fintype.card α : ℝ)⁻¹)
    {v : β → ℝ} (hv : ∀ b, |v b| ≤ 1) (a : α) :
    -1 ≤ (Fintype.card α : ℝ) * ∑ b : β, π a b * v b ∧
      (Fintype.card α : ℝ) * ∑ b : β, π a b * v b ≤ 1 := by
  refine abs_le.1 ?_; rw [abs_mul, abs_of_pos hα0]
  calc (Fintype.card α : ℝ) * |∑ b : β, π a b * v b|
      ≤ (Fintype.card α : ℝ) * ∑ b : β, |π a b * v b| :=
        mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hα0.le
    _ ≤ (Fintype.card α : ℝ) * ∑ b : β, π a b :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun b _ ↦ by
          rw [abs_mul, abs_of_nonneg (hπ0 a b)]
          exact mul_le_of_le_one_right (hπ0 a b) (hv b)) hα0.le
    _ = 1 := by rw [hπr a]; field_simp

/-- Weighted `C₄` bound on `G` induced by a finite coupling with cut-norm at most `ε_FK` against
an `ε_reg`-uniform pair `(A₁, A₂)` in `H`. -/
theorem abs_weighted_c4Sum_le_of_coupling {α β : Type*} [Fintype α] [Fintype β]
    {H : SimpleGraph α} [DecidableRel H.Adj] {G : SimpleGraph β} [DecidableRel G.Adj]
    {π : α → β → ℝ} (hπ : IsFinCoupling π) {ε_FK ε_reg : ℝ}
    (hcut : HasCouplingCutNormLe H G π ε_FK)
    {A₁ A₂ : Finset α} (hunif : H.IsUniform ε_reg A₁ A₂) :
    let q : ℝ := (H.edgeDensity A₁ A₂ : ℝ)
    let w₁ : β → ℝ := fun b ↦ (Fintype.card β : ℝ) * ∑ a ∈ A₁, π a b
    let w₂ : β → ℝ := fun b ↦ (Fintype.card β : ℝ) * ∑ a ∈ A₂, π a b
    let M : β → β → ℝ := fun b₁ b₂ ↦ (if G.Adj b₁ b₂ then (1 : ℝ) else 0) - q
    |∑ u₁ : β, ∑ u₂ : β, ∑ v₁ : β, ∑ v₂ : β,
        w₁ u₁ * w₁ u₂ * w₂ v₁ * w₂ v₂ * M u₁ v₁ * M u₁ v₂ * M u₂ v₁ * M u₂ v₂| ≤
      ((#A₁ : ℝ) * (#A₂ : ℝ) / (Fintype.card α : ℝ) ^ 2) * (Fintype.card β : ℝ) ^ 4 *
        (4 * ε_FK + 8 * ε_reg * ((#A₁ : ℝ) * (#A₂ : ℝ) / (Fintype.card α : ℝ) ^ 2)) := by
  classical
  rcases isEmpty_or_nonempty α with hα | hα; · simp [eq_empty_of_isEmpty A₁, eq_empty_of_isEmpty A₂]
  rcases isEmpty_or_nonempty β with hβ | hβ; · simp [Fintype.card_eq_zero]
  obtain ⟨hπ0, hπr, _⟩ := (isFinCoupling_iff π).1 hπ
  have hα0 : (0 : ℝ) < Fintype.card α := Nat.cast_pos.2 (Fintype.card_pos_iff.2 hα)
  have hβ0 : (0 : ℝ) < Fintype.card β := Nat.cast_pos.2 (Fintype.card_pos_iff.2 hβ)
  let q : ℝ := (H.edgeDensity A₁ A₂ : ℝ)
  let w₁ : β → ℝ := fun b ↦ (Fintype.card β : ℝ) * ∑ a ∈ A₁, π a b
  let w₂ : β → ℝ := fun b ↦ (Fintype.card β : ℝ) * ∑ a ∈ A₂, π a b
  let M : β → β → ℝ := fun b₁ b₂ ↦ (if G.Adj b₁ b₂ then (1 : ℝ) else 0) - q
  have hq0 : 0 ≤ q := Rat.cast_nonneg.2 (H.edgeDensity_nonneg _ _)
  have hq1 : q ≤ 1 := (Rat.cast_le.2 (H.edgeDensity_le_one _ _)).trans_eq Rat.cast_one
  have hM : ∀ b₁ b₂, |M b₁ b₂| ≤ 1 := fun b₁ b₂ ↦ by
    dsimp only [M]; rw [abs_sub_le_iff]; split_ifs <;> constructor <;> linarith
  have hw_sum : ∀ A : Finset α, ∑ b : β, (Fintype.card β : ℝ) * ∑ a ∈ A, π a b =
      (Fintype.card β : ℝ) * (#A : ℝ) / (Fintype.card α : ℝ) := fun A ↦ by
    rw [← mul_sum, sum_comm, sum_congr rfl fun a _ ↦ hπr a, sum_const, nsmul_eq_mul,
      div_eq_mul_inv]; ring
  have hinner : ∀ u₂ v₂ : β,
      |∑ u₁ : β, ∑ v₁ : β, w₁ u₁ * w₂ v₁ * M u₁ v₂ * M u₂ v₁ * M u₁ v₁| ≤
        (Fintype.card β : ℝ) ^ 2 *
          (4 * ε_FK + 8 * ε_reg * ((#A₁ : ℝ) * (#A₂ : ℝ) / (Fintype.card α : ℝ) ^ 2)) := by
    intro u₂ v₂
    let f : α × β → ℝ := fun x ↦ if x.1 ∈ A₁ then M x.2 v₂ else 0
    let g : α × β → ℝ := fun x ↦ if x.1 ∈ A₂ then M u₂ x.2 else 0
    have hf : ∀ x, |f x| ≤ 1 := fun x ↦ by dsimp only [f]; split_ifs; exacts [hM _ _, by norm_num]
    have hg : ∀ x, |g x| ≤ 1 := fun x ↦ by dsimp only [g]; split_ifs; exacts [hM _ _, by norm_num]
    let T₁ : ℝ := ∑ a₁ : α, ∑ u₁ : β, ∑ a₂ : α, ∑ v₁ : β,
      π a₁ u₁ * π a₂ v₁ * f (a₁, u₁) * g (a₂, v₁) *
        ((if H.Adj a₁ a₂ then (1 : ℝ) else 0) - (if G.Adj u₁ v₁ then (1 : ℝ) else 0))
    have hT₁ : |T₁| ≤ 4 * ε_FK := hasCouplingCutNormLe_signed hcut hf hg
    let fH : A₁ → ℝ := fun a₁ ↦ (Fintype.card α : ℝ) * ∑ u₁ : β, π a₁.1 u₁ * M u₁ v₂
    let gH : A₂ → ℝ := fun a₂ ↦ (Fintype.card α : ℝ) * ∑ v₁ : β, π a₂.1 v₁ * M u₂ v₁
    have hfH := fun a₁ : A₁ ↦ coupling_row_abs_le hα0 hπ0 hπr (fun u₁ ↦ hM u₁ v₂) a₁.1
    have hgH := fun a₂ : A₂ ↦ coupling_row_abs_le hα0 hπ0 hπr (fun v₁ ↦ hM u₂ v₁) a₂.1
    let T₂ : ℝ := ((Fintype.card α : ℝ) ^ 2)⁻¹ *
      ∑ a₁ : A₁, ∑ a₂ : A₂, fH a₁ * gH a₂ * centeredMatrix H A₁ A₂ q a₁ a₂
    have hT₂ : |T₂| ≤ 8 * ε_reg * ((#A₁ : ℝ) * (#A₂ : ℝ) / (Fintype.card α : ℝ) ^ 2) := by
      dsimp only [T₂]; rw [abs_mul, abs_of_nonneg (by positivity)]
      have h4 := (abs_sum_sum_mul_le_four_mul_rectMax (centeredMatrix H A₁ A₂ q) hfH hgH).trans
        (mul_le_mul_of_nonneg_left (rectMax_centeredMatrix_le_of_isUniform H hunif) (by norm_num))
      exact (mul_le_mul_of_nonneg_left h4 (by positivity)).trans_eq (by ring)
    have hsplit_inner : ∑ u₁ : β, ∑ v₁ : β, w₁ u₁ * w₂ v₁ * M u₁ v₂ * M u₂ v₁ * M u₁ v₁ =
        (Fintype.card β : ℝ) ^ 2 * (T₂ - T₁) := by
      have hT2_eq : T₂ = ∑ a₁ : α, ∑ a₂ : α, ((Fintype.card α : ℝ) ^ 2)⁻¹ *
          ((if a₁ ∈ A₁ then (1 : ℝ) else 0) * (if a₂ ∈ A₂ then 1 else 0) *
            ((Fintype.card α : ℝ) * ∑ u₁ : β, π a₁ u₁ * M u₁ v₂) *
            ((Fintype.card α : ℝ) * ∑ v₁ : β, π a₂ v₁ * M u₂ v₁)) *
          ((if H.Adj a₁ a₂ then (1 : ℝ) else 0) - q) := by
        dsimp only [T₂, fH, gH]; simp_rw [centeredMatrix_apply]
        rw [sum_coe_mem_eq_sum_ite A₁ (fun a₁ ↦ ∑ a₂ : A₂,
          ((Fintype.card α : ℝ) * ∑ u₁ : β, π a₁ u₁ * M u₁ v₂) *
          ((Fintype.card α : ℝ) * ∑ v₁ : β, π a₂.1 v₁ * M u₂ v₁) *
          ((if H.Adj a₁ a₂.1 then (1 : ℝ) else 0) - q)), mul_sum]
        refine sum_congr rfl fun a₁ _ ↦ ?_
        rw [sum_coe_mem_eq_sum_ite A₂ (fun a₂ ↦
          ((Fintype.card α : ℝ) * ∑ u₁ : β, π a₁ u₁ * M u₁ v₂) *
          ((Fintype.card α : ℝ) * ∑ v₁ : β, π a₂ v₁ * M u₂ v₁) *
          ((if H.Adj a₁ a₂ then (1 : ℝ) else 0) - q)), mul_sum, mul_sum]
        exact sum_congr rfl fun a₂ _ ↦ by ring
      have hT1_eq : T₁ = ∑ a₁ : α, ∑ a₂ : α, ∑ u₁ : β, ∑ v₁ : β,
          π a₁ u₁ * π a₂ v₁ * f (a₁, u₁) * g (a₂, v₁) *
            ((if H.Adj a₁ a₂ then (1 : ℝ) else 0) - (if G.Adj u₁ v₁ then (1 : ℝ) else 0)) :=
        sum_congr rfl fun _ _ ↦ sum_comm
      have hLHS1 : ∀ u₁ v₁ : β, w₁ u₁ * w₂ v₁ * M u₁ v₂ * M u₂ v₁ * M u₁ v₁ =
          (Fintype.card β : ℝ) ^ 2 * ∑ a₁ : α, ∑ a₂ : α,
            π a₁ u₁ * π a₂ v₁ * f (a₁, u₁) * g (a₂, v₁) * M u₁ v₁ := fun u₁ v₁ ↦ by
        dsimp only [w₁, w₂]
        have hA1 : ∑ a₁ ∈ A₁, π a₁ u₁ * M u₁ v₂ = ∑ a₁ : α, π a₁ u₁ * f (a₁, u₁) := by
          rw [sum_mem_eq_sum_ite]; exact sum_congr rfl fun a₁ _ ↦ by
            dsimp only [f]; by_cases h1 : a₁ ∈ A₁ <;> simp [h1]
        have hA2 : ∑ a₂ ∈ A₂, π a₂ v₁ * M u₂ v₁ = ∑ a₂ : α, π a₂ v₁ * g (a₂, v₁) := by
          rw [sum_mem_eq_sum_ite]; exact sum_congr rfl fun a₂ _ ↦ by
            dsimp only [g]; by_cases h2 : a₂ ∈ A₂ <;> simp [h2]
        calc _ = (Fintype.card β : ℝ) ^ 2 *
                ((∑ a₁ ∈ A₁, π a₁ u₁ * M u₁ v₂) * (∑ a₂ ∈ A₂, π a₂ v₁ * M u₂ v₁)) * M u₁ v₁ := by
              simp_rw [← sum_mul]; ring
          _ = (Fintype.card β : ℝ) ^ 2 *
                ((∑ a₁ : α, π a₁ u₁ * f (a₁, u₁)) * (∑ a₂ : α, π a₂ v₁ * g (a₂, v₁))) *
                M u₁ v₁ := by rw [hA1, hA2]
          _ = _ := by
              rw [sum_mul_sum, mul_assoc, sum_mul]; refine congrArg _ (sum_congr rfl fun a₁ _ ↦ ?_)
              rw [sum_mul]; exact sum_congr rfl fun a₂ _ ↦ by ring
      have hLHS : ∑ u₁ : β, ∑ v₁ : β, w₁ u₁ * w₂ v₁ * M u₁ v₂ * M u₂ v₁ * M u₁ v₁ =
          (Fintype.card β : ℝ) ^ 2 * ∑ a₁ : α, ∑ a₂ : α, ∑ u₁ : β, ∑ v₁ : β,
            π a₁ u₁ * π a₂ v₁ * f (a₁, u₁) * g (a₂, v₁) * M u₁ v₁ := by
        simp_rw [hLHS1, ← mul_sum]; congr 1
        exact (sum_congr rfl fun _ _ ↦ sum_comm).trans (sum_comm.trans
          (sum_congr rfl fun _ _ ↦ (sum_congr rfl fun _ _ ↦ sum_comm).trans sum_comm))
      rw [hLHS, hT2_eq, hT1_eq]; congr 1; simp_rw [← sum_sub_distrib]
      refine sum_congr rfl fun a₁ _ ↦ sum_congr rfl fun a₂ _ ↦ ?_
      rw [show ∑ u₁ : β, ∑ v₁ : β, π a₁ u₁ * π a₂ v₁ * f (a₁, u₁) * g (a₂, v₁) * M u₁ v₁ =
          (∑ u₁ : β, ∑ v₁ : β, π a₁ u₁ * π a₂ v₁ * f (a₁, u₁) * g (a₂, v₁) *
            ((if H.Adj a₁ a₂ then (1 : ℝ) else 0) - q)) -
          (∑ u₁ : β, ∑ v₁ : β, π a₁ u₁ * π a₂ v₁ * f (a₁, u₁) * g (a₂, v₁) *
            ((if H.Adj a₁ a₂ then (1 : ℝ) else 0) - (if G.Adj u₁ v₁ then (1 : ℝ) else 0))) from by
        simp only [← sum_sub_distrib]; refine sum_congr rfl fun u₁ _ ↦ sum_congr rfl fun v₁ _ ↦ ?_
        dsimp only [M]; ring]
      congr 1
      have hprod_sum : ∑ u₁ : β, ∑ v₁ : β, π a₁ u₁ * π a₂ v₁ * f (a₁, u₁) * g (a₂, v₁) *
            ((if H.Adj a₁ a₂ then (1 : ℝ) else 0) - q) =
          ((if a₁ ∈ A₁ then (1 : ℝ) else 0) * (if a₂ ∈ A₂ then 1 else 0) *
            (∑ u₁ : β, π a₁ u₁ * M u₁ v₂) * (∑ v₁ : β, π a₂ v₁ * M u₂ v₁)) *
            ((if H.Adj a₁ a₂ then (1 : ℝ) else 0) - q) := by
        symm; rw [show ((if a₁ ∈ A₁ then (1 : ℝ) else 0) * (if a₂ ∈ A₂ then 1 else 0) *
              (∑ u₁ : β, π a₁ u₁ * M u₁ v₂) * (∑ v₁ : β, π a₂ v₁ * M u₂ v₁)) *
              ((if H.Adj a₁ a₂ then (1 : ℝ) else 0) - q) =
            ((if a₁ ∈ A₁ then (1 : ℝ) else 0) * (if a₂ ∈ A₂ then 1 else 0)) *
              ((∑ u₁ : β, π a₁ u₁ * M u₁ v₂) * (∑ v₁ : β, π a₂ v₁ * M u₂ v₁)) *
              ((if H.Adj a₁ a₂ then (1 : ℝ) else 0) - q) by ring, sum_mul_sum]
        simp_rw [mul_sum, sum_mul]; refine sum_congr rfl fun u₁ _ ↦ sum_congr rfl fun v₁ _ ↦ ?_
        dsimp only [f, g]; by_cases h1 : a₁ ∈ A₁ <;> by_cases h2 : a₂ ∈ A₂ <;>
          simp only [h1, h2, ↓reduceIte, mul_one, one_mul, mul_zero, zero_mul]; ring
      rw [hprod_sum]; field_simp
    rw [hsplit_inner, abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left ((abs_sub T₂ T₁).trans (by linarith)) (sq_nonneg _)
  have hw₁0 : ∀ b, 0 ≤ w₁ b := fun b ↦ mul_nonneg hβ0.le (sum_nonneg fun a _ ↦ hπ0 a b)
  have hw₂0 : ∀ b, 0 ≤ w₂ b := fun b ↦ mul_nonneg hβ0.le (sum_nonneg fun a _ ↦ hπ0 a b)
  calc |∑ u₁ : β, ∑ u₂ : β, ∑ v₁ : β, ∑ v₂ : β,
          w₁ u₁ * w₁ u₂ * w₂ v₁ * w₂ v₂ * M u₁ v₁ * M u₁ v₂ * M u₂ v₁ * M u₂ v₂|
      = |∑ u₂ : β, ∑ v₂ : β, w₁ u₂ * w₂ v₂ * M u₂ v₂ *
          (∑ u₁ : β, ∑ v₁ : β, w₁ u₁ * w₂ v₁ * M u₁ v₂ * M u₂ v₁ * M u₁ v₁)| := by
        congr 1; rw [sum_comm]; refine sum_congr rfl fun u₂ _ ↦ ?_
        rw [show ∑ u₁ : β, ∑ v₁ : β, ∑ v₂ : β,
            w₁ u₁ * w₁ u₂ * w₂ v₁ * w₂ v₂ * M u₁ v₁ * M u₁ v₂ * M u₂ v₁ * M u₂ v₂ =
          ∑ v₂ : β, ∑ u₁ : β, ∑ v₁ : β,
            w₁ u₁ * w₁ u₂ * w₂ v₁ * w₂ v₂ * M u₁ v₁ * M u₁ v₂ * M u₂ v₁ * M u₂ v₂ from
          (sum_congr rfl fun _ _ ↦ sum_comm).trans sum_comm]
        refine sum_congr rfl fun v₂ _ ↦ ?_; rw [mul_sum]
        refine sum_congr rfl fun u₁ _ ↦ ?_; rw [mul_sum]
        exact sum_congr rfl fun _ _ ↦ by ring
    _ ≤ ∑ u₂ : β, ∑ v₂ : β, |w₁ u₂ * w₂ v₂ * M u₂ v₂ *
          (∑ u₁ : β, ∑ v₁ : β, w₁ u₁ * w₂ v₁ * M u₁ v₂ * M u₂ v₁ * M u₁ v₁)| :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ ↦ abs_sum_le_sum_abs _ _)
    _ ≤ ∑ u₂ : β, ∑ v₂ : β, w₁ u₂ * w₂ v₂ * ((Fintype.card β : ℝ) ^ 2 *
          (4 * ε_FK + 8 * ε_reg * ((#A₁ : ℝ) * (#A₂ : ℝ) / (Fintype.card α : ℝ) ^ 2))) :=
        sum_le_sum fun u₂ _ ↦ sum_le_sum fun v₂ _ ↦ by
          rw [abs_mul, abs_mul, abs_of_nonneg (mul_nonneg (hw₁0 u₂) (hw₂0 v₂))]
          exact mul_le_mul (mul_le_of_le_one_right (mul_nonneg (hw₁0 u₂) (hw₂0 v₂)) (hM u₂ v₂))
            (hinner u₂ v₂) (abs_nonneg _) (mul_nonneg (hw₁0 u₂) (hw₂0 v₂))
    _ = ((#A₁ : ℝ) * (#A₂ : ℝ) / (Fintype.card α : ℝ) ^ 2) * (Fintype.card β : ℝ) ^ 4 *
          (4 * ε_FK + 8 * ε_reg * ((#A₁ : ℝ) * (#A₂ : ℝ) / (Fintype.card α : ℝ) ^ 2)) := by
        simp_rw [← sum_mul]; rw [← sum_mul_sum, hw_sum A₁, hw_sum A₂]; ring

/-! ### Section 3: Coupling-Partition Transfer Theorem -/

section TransferHelpers

private lemma card_filter_proj_le {β : Type*} [Fintype β]
    (P : β × β × β × β → Prop) [DecidablePred P] (proj : β × β × β × β → β × β × β)
    (hinj : ∀ x y, P x → P y → proj x = proj y → x = y) :
    #(univ.filter P) ≤ Fintype.card β ^ 3 := by
  have h3 : Fintype.card (β × β × β) = Fintype.card β ^ 3 := by simp [Fintype.card_prod]; ring
  rw [← h3, ← card_univ]
  exact card_le_card_of_injOn proj (fun _ _ ↦ mem_univ _) fun x hx y hy hxy ↦
    hinj x y (mem_filter.1 hx).2 (mem_filter.1 hy).2 hxy

private lemma card_bad4_le {β : Type*} [Fintype β] [DecidableEq β] :
    (#(univ.filter fun t : β × β × β × β ↦ t.1 = t.2.1 ∨ t.1 = t.2.2.1 ∨ t.1 = t.2.2.2 ∨
        t.2.1 = t.2.2.1 ∨ t.2.1 = t.2.2.2 ∨ t.2.2.1 = t.2.2.2) : ℝ) ≤
      6 * (Fintype.card β : ℝ) ^ 3 := by
  let S12 := univ.filter fun t : β × β × β × β ↦ t.1 = t.2.1
  let S13 := univ.filter fun t : β × β × β × β ↦ t.1 = t.2.2.1
  let S14 := univ.filter fun t : β × β × β × β ↦ t.1 = t.2.2.2
  let S23 := univ.filter fun t : β × β × β × β ↦ t.2.1 = t.2.2.1
  let S24 := univ.filter fun t : β × β × β × β ↦ t.2.1 = t.2.2.2
  let S34 := univ.filter fun t : β × β × β × β ↦ t.2.2.1 = t.2.2.2
  have hsub : univ.filter (fun t : β × β × β × β ↦ t.1 = t.2.1 ∨ t.1 = t.2.2.1 ∨ t.1 = t.2.2.2 ∨
        t.2.1 = t.2.2.1 ∨ t.2.1 = t.2.2.2 ∨ t.2.2.1 = t.2.2.2) ⊆
      S12 ∪ S13 ∪ S14 ∪ S23 ∪ S24 ∪ S34 := fun t ht ↦ by
    rcases (mem_filter.1 ht).2 with h | h | h | h | h | h <;> simp [S12, S13, S14, S23, S24, S34, h]
  have h12 : #S12 ≤ Fintype.card β ^ 3 := by
    refine card_filter_proj_le _ (fun t ↦ (t.2.1, t.2.2.1, t.2.2.2)) fun _ _ h1 h2 h ↦ ?_
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (h1.trans (h.1.trans h2.symm)) (Prod.ext h.1 (Prod.ext h.2.1 h.2.2))
  have h13 : #S13 ≤ Fintype.card β ^ 3 := by
    refine card_filter_proj_le _ (fun t ↦ (t.2.1, t.2.2.1, t.2.2.2)) fun _ _ h1 h2 h ↦ ?_
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (h1.trans (h.2.1.trans h2.symm)) (Prod.ext h.1 (Prod.ext h.2.1 h.2.2))
  have h14 : #S14 ≤ Fintype.card β ^ 3 := by
    refine card_filter_proj_le _ (fun t ↦ (t.2.1, t.2.2.1, t.2.2.2)) fun _ _ h1 h2 h ↦ ?_
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (h1.trans (h.2.2.trans h2.symm)) (Prod.ext h.1 (Prod.ext h.2.1 h.2.2))
  have h23 : #S23 ≤ Fintype.card β ^ 3 := by
    refine card_filter_proj_le _ (fun t ↦ (t.1, t.2.2.1, t.2.2.2)) fun _ _ h1 h2 h ↦ ?_
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 (Prod.ext (h1.trans (h.2.1.trans h2.symm)) (Prod.ext h.2.1 h.2.2))
  have h24 : #S24 ≤ Fintype.card β ^ 3 := by
    refine card_filter_proj_le _ (fun t ↦ (t.1, t.2.2.1, t.2.2.2)) fun _ _ h1 h2 h ↦ ?_
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 (Prod.ext (h1.trans (h.2.2.trans h2.symm)) (Prod.ext h.2.1 h.2.2))
  have h34 : #S34 ≤ Fintype.card β ^ 3 := by
    refine card_filter_proj_le _ (fun t ↦ (t.1, t.2.1, t.2.2.2)) fun _ _ h1 h2 h ↦ ?_
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 (Prod.ext h.2.1 (Prod.ext (h1.trans (h.2.2.trans h2.symm)) h.2.2))
  have hcu := (card_le_card hsub).trans ((card_union_le _ _).trans (add_le_add ((card_union_le _
    _).trans (add_le_add ((card_union_le _ _).trans (add_le_add ((card_union_le _ _).trans
      (add_le_add (card_union_le _ _) le_rfl)) le_rfl)) le_rfl)) le_rfl))
  exact_mod_cast (by omega : #(univ.filter fun t : β × β × β × β ↦ t.1 = t.2.1 ∨ t.1 = t.2.2.1 ∨
    t.1 = t.2.2.2 ∨ t.2.1 = t.2.2.1 ∨ t.2.1 = t.2.2.2 ∨ t.2.2.1 = t.2.2.2) ≤ 6 * Fintype.card β ^ 3)

private lemma c4Sum_centeredMatrix_eq_sum4 {β : Type*} [Fintype β]
    (G : SimpleGraph β) [DecidableRel G.Adj] (A B : Finset β)
    [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)] (q : ℝ) :
    c4Sum (centeredMatrix G A B q) =
      ∑ u₁ : β, ∑ u₂ : β, ∑ v₁ : β, ∑ v₂ : β,
        (if u₁ ∈ A then (1 : ℝ) else 0) * (if u₂ ∈ A then 1 else 0) *
          (if v₁ ∈ B then 1 else 0) * (if v₂ ∈ B then 1 else 0) *
          (((if G.Adj u₁ v₁ then (1 : ℝ) else 0) - q) *
           ((if G.Adj u₁ v₂ then (1 : ℝ) else 0) - q) *
           ((if G.Adj u₂ v₁ then (1 : ℝ) else 0) - q) *
           ((if G.Adj u₂ v₂ then (1 : ℝ) else 0) - q)) := by
  let M : β → β → ℝ := fun u v ↦ (if G.Adj u v then (1 : ℝ) else 0) - q
  rw [c4Sum_def]; simp_rw [centeredMatrix_apply]
  change ∑ u₁ : A, ∑ u₂ : A, ∑ v₁ : B, ∑ v₂ : B,
      M u₁.1 v₁.1 * M u₁.1 v₂.1 * M u₂.1 v₁.1 * M u₂.1 v₂.1 = _
  rw [sum_coe_mem_eq_sum_ite A (fun u₁ ↦ ∑ u₂ : A, ∑ v₁ : B, ∑ v₂ : B,
      M u₁ v₁.1 * M u₁ v₂.1 * M u₂.1 v₁.1 * M u₂.1 v₂.1)]
  refine sum_congr rfl fun u₁ _ ↦ ?_
  rw [sum_coe_mem_eq_sum_ite A (fun u₂ ↦ ∑ v₁ : B, ∑ v₂ : B,
      M u₁ v₁.1 * M u₁ v₂.1 * M u₂ v₁.1 * M u₂ v₂.1), mul_sum]
  refine sum_congr rfl fun u₂ _ ↦ ?_
  rw [sum_coe_mem_eq_sum_ite B (fun v₁ ↦ ∑ v₂ : B,
      M u₁ v₁ * M u₁ v₂.1 * M u₂ v₁ * M u₂ v₂.1), mul_sum, mul_sum]
  refine sum_congr rfl fun v₁ _ ↦ ?_
  rw [sum_coe_mem_eq_sum_ite B (fun v₂ ↦ M u₁ v₁ * M u₁ v₂ * M u₂ v₁ * M u₂ v₂),
    mul_sum, mul_sum, mul_sum]
  exact sum_congr rfl fun v₂ _ ↦ by dsimp only [M]; ring

private lemma expect_c4Sum_le {α β κ : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    [Fintype κ] [DecidableEq κ] (H : SimpleGraph α) [DecidableRel H.Adj]
    (G : SimpleGraph β) [DecidableRel G.Adj] {π : α → β → ℝ} (hπ : IsFinCoupling π)
    {ε_FK ε_reg : ℝ} (hcut : HasCouplingCutNormLe H G π ε_FK)
    {A₁ A₂ : Finset α} (hunif : H.IsUniform ε_reg A₁ A₂)
    {w : κ → β → ℝ} (hw0 : ∀ k v, 0 ≤ w k v) (hw1 : ∀ v, ∑ k : κ, w k v = 1) {i j : κ}
    (hwi : ∀ b, w i b = (Fintype.card β : ℝ) * ∑ a ∈ A₁, π a b)
    (hwj : ∀ b, w j b = (Fintype.card β : ℝ) * ∑ a ∈ A₂, π a b) :
    ∑ c : β → κ, coloringProductWeight w c *
        c4Sum (centeredMatrix G (univ.filter fun v ↦ c v = i)
          (univ.filter fun v ↦ c v = j) (H.edgeDensity A₁ A₂)) ≤
      ((#A₁ : ℝ) * (#A₂ : ℝ) / (Fintype.card α : ℝ) ^ 2) * (Fintype.card β : ℝ) ^ 4 *
          (4 * ε_FK + 8 * ε_reg * ((#A₁ : ℝ) * (#A₂ : ℝ) / (Fintype.card α : ℝ) ^ 2)) +
        6 * (Fintype.card β : ℝ) ^ 3 := by
  let q : ℝ := (H.edgeDensity A₁ A₂ : ℝ)
  let M : β → β → ℝ := fun u v ↦ (if G.Adj u v then (1 : ℝ) else 0) - q
  have hq0 : 0 ≤ q := Rat.cast_nonneg.2 (H.edgeDensity_nonneg _ _)
  have hq1 : q ≤ 1 := (Rat.cast_le.2 (H.edgeDensity_le_one _ _)).trans_eq Rat.cast_one
  have hM : ∀ u v, |M u v| ≤ 1 := fun u v ↦ by
    dsimp only [M]; rw [abs_sub_le_iff]; split_ifs <;> constructor <;> linarith
  have hw_le1 : ∀ k v, w k v ≤ 1 := fun k v ↦
    (single_le_sum (fun k' _ ↦ hw0 k' v) (mem_univ k)).trans_eq (hw1 v)
  let ind4 : β → β → β → β → (β → κ) → ℝ := fun u₁ u₂ v₁ v₂ c ↦
    (if c u₁ = i then (1 : ℝ) else 0) * (if c u₂ = i then 1 else 0) *
      (if c v₁ = j then 1 else 0) * (if c v₂ = j then 1 else 0)
  let E4 : β → β → β → β → ℝ := fun u₁ u₂ v₁ v₂ ↦
    ∑ c : β → κ, coloringProductWeight w c * ind4 u₁ u₂ v₁ v₂ c
  let W4 : β → β → β → β → ℝ := fun u₁ u₂ v₁ v₂ ↦ w i u₁ * w i u₂ * w j v₁ * w j v₂
  let M4 : β → β → β → β → ℝ := fun u₁ u₂ v₁ v₂ ↦ M u₁ v₁ * M u₁ v₂ * M u₂ v₁ * M u₂ v₂
  have hL : ∑ c : β → κ, coloringProductWeight w c *
        c4Sum (centeredMatrix G (univ.filter fun v ↦ c v = i) (univ.filter fun v ↦ c v = j) q) =
      ∑ u₁ : β, ∑ u₂ : β, ∑ v₁ : β, ∑ v₂ : β, E4 u₁ u₂ v₁ v₂ * M4 u₁ u₂ v₁ v₂ := by
    simp_rw [c4Sum_centeredMatrix_eq_sum4, mem_filter, mem_univ, true_and, mul_sum]
    rw [sum_comm]; refine sum_congr rfl fun u₁ _ ↦ ?_
    rw [sum_comm]; refine sum_congr rfl fun u₂ _ ↦ ?_
    rw [sum_comm]; refine sum_congr rfl fun v₁ _ ↦ ?_
    rw [sum_comm]; refine sum_congr rfl fun v₂ _ ↦ ?_
    rw [sum_mul]; exact sum_congr rfl fun c _ ↦ by dsimp only [E4, ind4, M4, M]; ring
  let Wsum : ℝ := ∑ u₁ : β, ∑ u₂ : β, ∑ v₁ : β, ∑ v₂ : β, W4 u₁ u₂ v₁ v₂ * M4 u₁ u₂ v₁ v₂
  have hWbd : |Wsum| ≤
      ((#A₁ : ℝ) * (#A₂ : ℝ) / (Fintype.card α : ℝ) ^ 2) * (Fintype.card β : ℝ) ^ 4 *
        (4 * ε_FK + 8 * ε_reg * ((#A₁ : ℝ) * (#A₂ : ℝ) / (Fintype.card α : ℝ) ^ 2)) := by
    convert abs_weighted_c4Sum_le_of_coupling hπ hcut hunif using 2
    refine sum_congr rfl fun u₁ _ ↦ sum_congr rfl fun u₂ _ ↦
      sum_congr rfl fun v₁ _ ↦ sum_congr rfl fun v₂ _ ↦ ?_
    dsimp only [W4, M4, M]; rw [hwi, hwi, hwj, hwj]; ring
  let bad : β × β × β × β → Prop := fun t ↦ t.1 = t.2.1 ∨ t.1 = t.2.2.1 ∨ t.1 = t.2.2.2 ∨
    t.2.1 = t.2.2.1 ∨ t.2.1 = t.2.2.2 ∨ t.2.2.1 = t.2.2.2
  have hdiff : ∑ u₁ : β, ∑ u₂ : β, ∑ v₁ : β, ∑ v₂ : β,
        (E4 u₁ u₂ v₁ v₂ - W4 u₁ u₂ v₁ v₂) * M4 u₁ u₂ v₁ v₂ ≤ 6 * (Fintype.card β : ℝ) ^ 3 := by
    have s1 : ∀ u₁ u₂ : β, (∑ v₁ : β, ∑ v₂ : β, (E4 u₁ u₂ v₁ v₂ - W4 u₁ u₂ v₁ v₂) *
        M4 u₁ u₂ v₁ v₂) = ∑ r : β × β, (E4 u₁ u₂ r.1 r.2 - W4 u₁ u₂ r.1 r.2) *
        M4 u₁ u₂ r.1 r.2 := fun u₁ u₂ ↦ (Fintype.sum_prod_type fun r : β × β ↦
          (E4 u₁ u₂ r.1 r.2 - W4 u₁ u₂ r.1 r.2) * M4 u₁ u₂ r.1 r.2).symm
    have s2 : ∀ u₁ : β, (∑ u₂ : β, ∑ r : β × β, (E4 u₁ u₂ r.1 r.2 - W4 u₁ u₂ r.1 r.2) *
        M4 u₁ u₂ r.1 r.2) = ∑ r : β × β × β, (E4 u₁ r.1 r.2.1 r.2.2 -
        W4 u₁ r.1 r.2.1 r.2.2) * M4 u₁ r.1 r.2.1 r.2.2 := fun u₁ ↦ (Fintype.sum_prod_type
          fun r : β × β × β ↦ (E4 u₁ r.1 r.2.1 r.2.2 - W4 u₁ r.1 r.2.1 r.2.2) *
          M4 u₁ r.1 r.2.1 r.2.2).symm
    have hgood : ∑ t ∈ univ with ¬bad t, (E4 t.1 t.2.1 t.2.2.1 t.2.2.2 -
        W4 t.1 t.2.1 t.2.2.1 t.2.2.2) * M4 t.1 t.2.1 t.2.2.1 t.2.2.2 = 0 :=
      sum_eq_zero fun t ht ↦ by
        have hnb := (mem_filter.1 ht).2; dsimp only [bad] at hnb
        rw [not_or, not_or, not_or, not_or, not_or] at hnb
        rcases hnb with ⟨h12, h13, h14, h23, h24, h34⟩; dsimp only [E4, W4, ind4]
        rw [sum_coloringProductWeight_mul_quad_eq hw1 h12 h13 h14 h23 h24 h34 i i j j, sub_self,
          zero_mul]
    rw [show ∑ u₁ : β, ∑ u₂ : β, ∑ v₁ : β, ∑ v₂ : β,
        (E4 u₁ u₂ v₁ v₂ - W4 u₁ u₂ v₁ v₂) * M4 u₁ u₂ v₁ v₂ =
      ∑ t : β × β × β × β, (E4 t.1 t.2.1 t.2.2.1 t.2.2.2 -
        W4 t.1 t.2.1 t.2.2.1 t.2.2.2) * M4 t.1 t.2.1 t.2.2.1 t.2.2.2 by
      simp_rw [s1, s2]; exact (Fintype.sum_prod_type fun t : β × β × β × β ↦
        (E4 t.1 t.2.1 t.2.2.1 t.2.2.2 - W4 t.1 t.2.1 t.2.2.1 t.2.2.2) *
        M4 t.1 t.2.1 t.2.2.1 t.2.2.2).symm, ← sum_filter_add_sum_filter_not univ bad, hgood,
      add_zero]
    have hbad1 : ∀ t ∈ univ.filter bad, (E4 t.1 t.2.1 t.2.2.1 t.2.2.2 -
        W4 t.1 t.2.1 t.2.2.1 t.2.2.2) * M4 t.1 t.2.1 t.2.2.1 t.2.2.2 ≤ 1 :=
      fun ⟨u₁, u₂, v₁, v₂⟩ _ ↦ by
        have hE0 : 0 ≤ E4 u₁ u₂ v₁ v₂ := sum_nonneg fun c _ ↦
          mul_nonneg (coloringProductWeight_nonneg hw0 c) (by dsimp only [ind4]; positivity)
        have hE1 : E4 u₁ u₂ v₁ v₂ ≤ 1 := (sum_le_sum fun c _ ↦ mul_le_of_le_one_right
          (coloringProductWeight_nonneg hw0 c) (by dsimp only [ind4]; split_ifs <;>
            norm_num)).trans_eq (sum_coloringProductWeight_eq_one hw1)
        have hW0 : 0 ≤ W4 u₁ u₂ v₁ v₂ := by dsimp only [W4]; exact mul_nonneg (mul_nonneg
          (mul_nonneg (hw0 i u₁) (hw0 i u₂)) (hw0 j v₁)) (hw0 j v₂)
        have hW1 : W4 u₁ u₂ v₁ v₂ ≤ 1 := by
          have := hw0 i u₁; have := hw0 i u₂; have := hw0 j v₁; have := hw0 j v₂
          dsimp only [W4]; exact (mul_le_mul (mul_le_mul (mul_le_mul (hw_le1 _ _) (hw_le1 _ _)
            (hw0 _ _) zero_le_one |>.trans_eq (one_mul _)) (hw_le1 _ _) (hw0 _ _) zero_le_one
            |>.trans_eq (one_mul _)) (hw_le1 _ _) (hw0 _ _) zero_le_one).trans_eq (one_mul _)
        have hM4 : |M4 u₁ u₂ v₁ v₂| ≤ 1 := by
          rw [show |M4 u₁ u₂ v₁ v₂| = |M u₁ v₁| * |M u₁ v₂| * |M u₂ v₁| * |M u₂ v₂| by
            dsimp only [M4]; simp only [abs_mul]]
          exact (mul_le_mul (mul_le_mul (mul_le_mul (hM _ _) (hM _ _) (abs_nonneg _) zero_le_one
            |>.trans_eq (one_mul _)) (hM _ _) (abs_nonneg _) zero_le_one |>.trans_eq (one_mul _))
            (hM _ _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        exact (le_abs_self _).trans ((abs_mul _ _).trans_le ((mul_le_mul (abs_sub_le_iff.2
          ⟨by linarith, by linarith⟩) hM4 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)))
    exact (sum_le_sum hbad1).trans (by simpa [bad, sum_const, nsmul_eq_mul] using
      (card_bad4_le (β := β)))
  have hsum_eq : ∑ u₁ : β, ∑ u₂ : β, ∑ v₁ : β, ∑ v₂ : β, E4 u₁ u₂ v₁ v₂ * M4 u₁ u₂ v₁ v₂ =
      Wsum + ∑ u₁ : β, ∑ u₂ : β, ∑ v₁ : β, ∑ v₂ : β,
        (E4 u₁ u₂ v₁ v₂ - W4 u₁ u₂ v₁ v₂) * M4 u₁ u₂ v₁ v₂ := by
    dsimp only [Wsum]; simp only [← sum_add_distrib]
    refine sum_congr rfl fun u₁ _ ↦ sum_congr rfl fun u₂ _ ↦
      sum_congr rfl fun v₁ _ ↦ sum_congr rfl fun v₂ _ ↦ by ring
  rw [hL, hsum_eq]; linarith [le_abs_self Wsum]

private lemma partWeight_props {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    {π : α → β → ℝ} (hπ : IsFinCoupling π) (P_α : Finpartition (univ : Finset α))
    (hβ : Nonempty β) (e : Fin #P_α.parts ≃ P_α.parts) :
    let w : Fin #P_α.parts → β → ℝ := fun i v ↦ (Fintype.card β : ℝ) * ∑ a ∈ (e i).1, π a v
    (∀ i v, 0 ≤ w i v) ∧ (∀ v, ∑ i : Fin #P_α.parts, w i v = 1) ∧
      (∀ i : Fin #P_α.parts,
        ∑ v : β, w i v = (Fintype.card β : ℝ) * (#(e i).1 : ℝ) / (Fintype.card α : ℝ)) := by
  obtain ⟨hπ0, hπr, hπc⟩ := (isFinCoupling_iff π).1 hπ
  have hβ0 : (0 : ℝ) < Fintype.card β := Nat.cast_pos.2 (Fintype.card_pos_iff.2 hβ)
  refine ⟨fun i v ↦ mul_nonneg hβ0.le (sum_nonneg fun a _ ↦ hπ0 a v), fun v ↦ ?_, fun i ↦ ?_⟩
  · have hsumA : ∑ i : Fin #P_α.parts, ∑ a ∈ (e i).1, π a v = ∑ a : α, π a v := calc
      _ = ∑ p : P_α.parts, ∑ a ∈ p.1, π a v :=
          Fintype.sum_equiv e (fun i ↦ ∑ a ∈ (e i).1, π a v) (fun p ↦ ∑ a ∈ p.1, π a v) fun _ ↦ rfl
      _ = ∑ p ∈ P_α.parts, ∑ a ∈ p, π a v := sum_coe_sort P_α.parts (fun p ↦ ∑ a ∈ p, π a v)
      _ = ∑ a ∈ P_α.parts.biUnion id, π a v := (sum_biUnion P_α.supIndep.pairwiseDisjoint).symm
      _ = ∑ a : α, π a v := by rw [P_α.biUnion_parts]
    rw [← mul_sum, hsumA, hπc v]; field_simp
  · rw [← mul_sum, sum_comm, sum_congr rfl fun a _ ↦ hπr a, sum_const, nsmul_eq_mul,
      div_eq_mul_inv]; ring

private lemma sizeSlack_expect_le {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    {k : ℕ} (hk0 : 0 < (k : ℝ)) (hβ : Nonempty β) (A : Fin k → Finset α)
    {w : Fin k → β → ℝ} (hw0 : ∀ i v, 0 ≤ w i v) (hw1 : ∀ v, ∑ i : Fin k, w i v = 1)
    (hwi_sum : ∀ i, ∑ v : β, w i v = (Fintype.card β : ℝ) * (#(A i) : ℝ) / (Fintype.card α : ℝ))
    {η_size : ℝ} (hη : 0 < η_size)
    (hN_size : 8 * (k : ℝ) / η_size ^ 2 ≤ (Fintype.card β : ℝ)) :
    ∑ c : β → Fin k, coloringProductWeight w c *
        (∑ i : Fin k, ((#(univ.filter fun v ↦ c v = i) : ℝ) -
            (Fintype.card β : ℝ) * (#(A i) : ℝ) / (Fintype.card α : ℝ)) ^ 2 /
          (η_size * (Fintype.card β : ℝ)) ^ 2) ≤ 1 / 8 := by
  have hβ0 : (0 : ℝ) < Fintype.card β := Nat.cast_pos.2 (Fintype.card_pos_iff.2 hβ)
  have hinner : ∀ i : Fin k, ∑ c : β → Fin k, coloringProductWeight w c *
        ((#(univ.filter fun v ↦ c v = i) : ℝ) -
          (Fintype.card β : ℝ) * (#(A i) : ℝ) / (Fintype.card α : ℝ)) ^ 2 ≤
      (Fintype.card β : ℝ) := fun i ↦ by
    let f : β → Fin k → ℝ := fun _ j ↦ if j = i then 1 else 0
    have hf : ∀ v j, |f v j| ≤ 1 := fun _ j ↦ by dsimp only [f]; split_ifs <;> norm_num
    have hcard : ∀ c : β → Fin k, (#(univ.filter fun v ↦ c v = i) : ℝ) = ∑ v : β, f v (c v) :=
      fun c ↦ by simp only [f, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    have hμ : (Fintype.card β : ℝ) * (#(A i) : ℝ) / (Fintype.card α : ℝ) =
        ∑ v : β, ∑ j : Fin k, w j v * f v j := by
      rw [← hwi_sum i]; exact sum_congr rfl fun v _ ↦ by
        simp only [f, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]
    simpa only [hcard, hμ] using sum_coloringProductWeight_mul_sum_sub_sq_le hw0 hw1 f hf
  calc _ = ∑ i : Fin k, (∑ c : β → Fin k, coloringProductWeight w c *
            ((#(univ.filter fun v ↦ c v = i) : ℝ) -
              (Fintype.card β : ℝ) * (#(A i) : ℝ) / (Fintype.card α : ℝ)) ^ 2) /
          (η_size * (Fintype.card β : ℝ)) ^ 2 := by
        simp_rw [mul_sum]; rw [sum_comm]; exact sum_congr rfl fun i _ ↦ by
          simp_rw [← mul_div_assoc, ← sum_div]
    _ ≤ ∑ _i : Fin k, (Fintype.card β : ℝ) / (η_size * (Fintype.card β : ℝ)) ^ 2 :=
        sum_le_sum fun i _ ↦ div_le_div_of_nonneg_right (hinner i) (by positivity)
    _ = k / (η_size ^ 2 * (Fintype.card β : ℝ)) := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
    _ ≤ 1 / 8 := by
        have h1 : 8 * (k : ℝ) ≤ η_size ^ 2 * (Fintype.card β : ℝ) :=
          ((div_le_iff₀ (by positivity : 0 < η_size ^ 2)).1 hN_size).trans_eq (mul_comm _ _)
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith

private lemma edgeSlack_expect_le {β : Type*} [Fintype β] [DecidableEq β]
    (G : SimpleGraph β) [DecidableRel G.Adj] {k : ℕ} (hβ : Nonempty β)
    {w : Fin k → β → ℝ} (hw0 : ∀ i v, 0 ≤ w i v) (hw1 : ∀ v, ∑ i : Fin k, w i v = 1)
    {η_edge : ℝ} (hη : 0 < η_edge)
    (hN_edge : 48 * (k : ℝ) ^ 2 / η_edge ^ 2 ≤ (Fintype.card β : ℝ)) :
    ∑ c : β → Fin k, coloringProductWeight w c *
        (∑ i : Fin k, ∑ j : Fin k,
          ((#(G.interedges (univ.filter fun v ↦ c v = i) (univ.filter fun v ↦ c v = j)) : ℝ) -
            (∑ u : β, ∑ v : β, (if G.Adj u v then (1 : ℝ) else 0) * (w i u * w j v))) ^ 2 /
          (η_edge * (Fintype.card β : ℝ) ^ 2) ^ 2) ≤ 1 / 8 := by
  have hβ0 : (0 : ℝ) < Fintype.card β := Nat.cast_pos.2 (Fintype.card_pos_iff.2 hβ)
  let μ_edge : Fin k → Fin k → ℝ := fun i j ↦
    ∑ u : β, ∑ v : β, (if G.Adj u v then (1 : ℝ) else 0) * (w i u * w j v)
  have hinner : ∀ i j : Fin k, ∑ c : β → Fin k, coloringProductWeight w c *
        ((#(G.interedges (univ.filter fun v ↦ c v = i) (univ.filter fun v ↦ c v = j)) : ℝ) -
          μ_edge i j) ^ 2 ≤ 6 * (Fintype.card β : ℝ) ^ 3 := fun i j ↦ by
    let a : β → β → ℝ := fun u v ↦ if G.Adj u v then 1 else 0
    have ha : ∀ u v, |a u v| ≤ 1 := fun u v ↦ by dsimp only [a]; split_ifs <;> norm_num
    have hX : ∀ c : β → Fin k,
        (#(G.interedges (univ.filter fun v ↦ c v = i) (univ.filter fun v ↦ c v = j)) : ℝ) =
        ∑ u : β, ∑ v : β, if u ≠ v then
          a u v * (if c u = i ∧ c v = j then (1 : ℝ) else 0) else 0 := fun c ↦ by
      rw [G.interedges_def, card_filter, sum_product]; push_cast
      rw [sum_mem_eq_sum_ite]; refine sum_congr rfl fun u _ ↦ ?_
      rw [sum_mem_eq_sum_ite, mul_sum]; refine sum_congr rfl fun v _ ↦ ?_
      by_cases huv : u = v; · subst huv; simp
      · by_cases h1 : c u = i <;> by_cases h2 : c v = j <;> by_cases h3 : G.Adj u v <;>
          simp [huv, a, h1, h2, h3]
    have hμ : μ_edge i j =
        ∑ u : β, ∑ v : β, if u ≠ v then a u v * (w i u * w j v) else 0 :=
      sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ by
        by_cases huv : u = v; · subst huv; simp
        · simp [huv, a]
    simpa only [hX, hμ] using sum_coloringProductWeight_mul_pair_sub_sq_le hw0 hw1 i j a ha
  calc _ = ∑ i : Fin k, ∑ j : Fin k, (∑ c : β → Fin k, coloringProductWeight w c *
            ((#(G.interedges (univ.filter fun v ↦ c v = i)
                (univ.filter fun v ↦ c v = j)) : ℝ) - μ_edge i j) ^ 2) /
          (η_edge * (Fintype.card β : ℝ) ^ 2) ^ 2 := by
        simp_rw [mul_sum]; rw [sum_comm]; refine sum_congr rfl fun i _ ↦ ?_
        rw [sum_comm]; refine sum_congr rfl fun j _ ↦ ?_
        simp_rw [← mul_div_assoc, ← sum_div]; rfl
    _ ≤ ∑ _i : Fin k, ∑ _j : Fin k,
          (6 * (Fintype.card β : ℝ) ^ 3) / (η_edge * (Fintype.card β : ℝ) ^ 2) ^ 2 :=
        sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦
          div_le_div_of_nonneg_right (hinner i j) (by positivity)
    _ = 6 * (k : ℝ) ^ 2 / (η_edge ^ 2 * (Fintype.card β : ℝ)) := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
    _ ≤ 1 / 8 := by
        have h1 : 48 * (k : ℝ) ^ 2 ≤ η_edge ^ 2 * (Fintype.card β : ℝ) :=
          ((div_le_iff₀ (by positivity : 0 < η_edge ^ 2)).1 hN_edge).trans_eq (mul_comm _ _)
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith

private lemma c4AvgSlack_expect_le {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (H : SimpleGraph α) [DecidableRel H.Adj]
    (G : SimpleGraph β) [DecidableRel G.Adj] {π : α → β → ℝ} (hπ : IsFinCoupling π)
    (P_α : Finpartition (univ : Finset α)) (e : Fin #P_α.parts ≃ P_α.parts)
    {ε_FK ε_reg ε_in η_extra : ℝ} (hk0 : 0 < (#P_α.parts : ℝ)) (hFK : 0 ≤ ε_FK)
    (hreg : 0 < ε_reg) (hε_in : 0 < ε_in) (hη_extra : 0 < η_extra)
    (hcut : HasCouplingCutNormLe H G π ε_FK) (hβ : Nonempty β)
    (hmaxA : ∀ A ∈ P_α.parts, (#A : ℝ) / (Fintype.card α : ℝ) ≤ 2 / (#P_α.parts : ℝ))
    (hc4_reg : 8388608 * ε_reg ≤ (η_extra * ε_in ^ 12) / 4)
    (hc4_fk : 1048576 * (#P_α.parts : ℝ) ^ 2 * ε_FK ≤ (η_extra * ε_in ^ 12) / 8)
    (hc4_N : 3145728 * (#P_α.parts : ℝ) ^ 4 / (η_extra * ε_in ^ 12) ≤ (Fintype.card β : ℝ))
    {w : Fin #P_α.parts → β → ℝ} (hw0 : ∀ i v, 0 ≤ w i v)
    (hw1 : ∀ v, ∑ i : Fin #P_α.parts, w i v = 1)
    (hwi : ∀ i b, w i b = (Fintype.card β : ℝ) * ∑ a ∈ (e i).1, π a b)
    (regPairs : Finset (Fin #P_α.parts × Fin #P_α.parts))
    (hregSub : ∀ p ∈ regPairs, H.IsUniform ε_reg (e p.1).1 (e p.2).1) :
    ∑ c : β → Fin #P_α.parts, coloringProductWeight w c *
        (((#P_α.parts : ℝ) ^ 2 * η_extra)⁻¹ * ∑ p ∈ regPairs, c4Sum (centeredMatrix G
          (univ.filter fun v ↦ c v = p.1) (univ.filter fun v ↦ c v = p.2)
          (H.edgeDensity (e p.1).1 (e p.2).1)) /
          ((ε_in ^ 12 / 256) * ((Fintype.card β : ℝ) / (4 * (#P_α.parts : ℝ))) ^ 4)) ≤ 1 / 2 := by
  let k : ℕ := #P_α.parts; let Nβ : ℝ := (Fintype.card β : ℝ)
  have hβ0 : (0 : ℝ) < Nβ := Nat.cast_pos.2 (Fintype.card_pos_iff.2 hβ)
  let c4Den : ℝ := (ε_in ^ 12 / 256) * (Nβ / (4 * k)) ^ 4
  have hc4Den_pos : 0 < c4Den := by positivity
  have hpair : ∀ p ∈ regPairs, ∑ c : β → Fin k, coloringProductWeight w c *
        c4Sum (centeredMatrix G (univ.filter fun v ↦ c v = p.1)
          (univ.filter fun v ↦ c v = p.2) (H.edgeDensity (e p.1).1 (e p.2).1)) ≤
      (16 * ε_FK / (k : ℝ) ^ 2 + 128 * ε_reg / (k : ℝ) ^ 4) * Nβ ^ 4 + 6 * Nβ ^ 3 := by
    intro ⟨i, j⟩ hp
    have hEc4 := expect_c4Sum_le H G hπ hcut (hregSub (i, j) hp) hw0 hw1 (hwi i) (hwi j)
    have hAprod : (#(e i).1 : ℝ) * (#(e j).1 : ℝ) / (Fintype.card α : ℝ) ^ 2 ≤ 4 / (k : ℝ) ^ 2 :=
      calc _ = ((#(e i).1 : ℝ) / (Fintype.card α : ℝ)) *
              ((#(e j).1 : ℝ) / (Fintype.card α : ℝ)) := by ring
        _ ≤ (2 / k) * (2 / k) := mul_le_mul (hmaxA _ (e i).2) (hmaxA _ (e j).2)
            (by positivity) (by positivity)
        _ = 4 / (k : ℝ) ^ 2 := by ring
    have hA0 : 0 ≤ (#(e i).1 : ℝ) * (#(e j).1 : ℝ) / (Fintype.card α : ℝ) ^ 2 := by positivity
    have hmain : ((#(e i).1 : ℝ) * (#(e j).1 : ℝ) / (Fintype.card α : ℝ) ^ 2) * Nβ ^ 4 *
          (4 * ε_FK + 8 * ε_reg * ((#(e i).1 : ℝ) * (#(e j).1 : ℝ) / (Fintype.card α : ℝ) ^ 2)) ≤
        (16 * ε_FK / (k : ℝ) ^ 2 + 128 * ε_reg / (k : ℝ) ^ 4) * Nβ ^ 4 :=
      calc _ ≤ (4 / (k : ℝ) ^ 2) * Nβ ^ 4 * (4 * ε_FK + 8 * ε_reg * (4 / (k : ℝ) ^ 2)) := by gcongr
        _ = (16 * ε_FK / (k : ℝ) ^ 2 + 128 * ε_reg / (k : ℝ) ^ 4) * Nβ ^ 4 := by ring
    exact hEc4.trans (add_le_add hmain le_rfl)
  have hreg_card : (#regPairs : ℝ) ≤ (k : ℝ) ^ 2 :=
    mod_cast (card_le_univ regPairs).trans_eq (by rw [Fintype.card_prod, Fintype.card_fin, sq])
  have hterm_nn : 0 ≤ ((16 * ε_FK / (k : ℝ) ^ 2 + 128 * ε_reg / (k : ℝ) ^ 4) * Nβ ^ 4 +
      6 * Nβ ^ 3) / c4Den := by positivity
  calc _ = ((k : ℝ) ^ 2 * η_extra)⁻¹ * ∑ p ∈ regPairs, (∑ c : β → Fin k,
          coloringProductWeight w c * c4Sum (centeredMatrix G (univ.filter fun v ↦ c v = p.1)
            (univ.filter fun v ↦ c v = p.2) (H.edgeDensity (e p.1).1 (e p.2).1))) / c4Den := by
        dsimp only [c4Den, k, Nβ]
        simp_rw [mul_left_comm _ ((#P_α.parts : ℝ) ^ 2 * η_extra)⁻¹ _, ← mul_sum]; congr 1
        simp_rw [mul_sum]; rw [sum_comm]; refine sum_congr rfl fun p _ ↦ ?_
        simp_rw [← mul_div_assoc, ← sum_div]
    _ ≤ ((k : ℝ) ^ 2 * η_extra)⁻¹ * ∑ _p ∈ regPairs, ((16 * ε_FK / (k : ℝ) ^ 2 +
          128 * ε_reg / (k : ℝ) ^ 4) * Nβ ^ 4 + 6 * Nβ ^ 3) / c4Den :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun p hp ↦
          div_le_div_of_nonneg_right (hpair p hp) hc4Den_pos.le) (by positivity)
    _ ≤ ((k : ℝ) ^ 2 * η_extra)⁻¹ * ((k : ℝ) ^ 2 * (((16 * ε_FK / (k : ℝ) ^ 2 +
          128 * ε_reg / (k : ℝ) ^ 4) * Nβ ^ 4 + 6 * Nβ ^ 3) / c4Den)) := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hreg_card hterm_nn)
          (by positivity)
    _ = 1048576 * (k : ℝ) ^ 2 * ε_FK / (η_extra * ε_in ^ 12) +
          8388608 * ε_reg / (η_extra * ε_in ^ 12) +
          393216 * (k : ℝ) ^ 4 / ((η_extra * ε_in ^ 12) * Nβ) := by
        dsimp only [c4Den, k, Nβ]; field_simp [hk0.ne', hβ0.ne']; ring
    _ ≤ 1 / 8 + 1 / 4 + 1 / 8 := by
        dsimp only [k, Nβ]
        have h1 : 1048576 * (#P_α.parts : ℝ) ^ 2 * ε_FK / (η_extra * ε_in ^ 12) ≤ 1 / 8 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        have h2 : 8388608 * ε_reg / (η_extra * ε_in ^ 12) ≤ 1 / 4 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        have h3 : 393216 * (#P_α.parts : ℝ) ^ 4 /
            ((η_extra * ε_in ^ 12) * (Fintype.card β : ℝ)) ≤ 1 / 8 := by
          have hN : 3145728 * (#P_α.parts : ℝ) ^ 4 ≤ (η_extra * ε_in ^ 12) * (Fintype.card β : ℝ) :=
            ((div_le_iff₀ (by positivity : 0 < η_extra * ε_in ^ 12)).1 hc4_N).trans_eq
              (mul_comm _ _)
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        linarith
    _ = 1 / 2 := by norm_num

private lemma cutNorm_interedges_sub_mu_le {α β : Type*} [Fintype α] [Fintype β]
    (H : SimpleGraph α) [DecidableRel H.Adj] (G : SimpleGraph β) [DecidableRel G.Adj]
    {π : α → β → ℝ} (hπ : IsFinCoupling π) {ε_FK : ℝ}
    (hcut : HasCouplingCutNormLe H G π ε_FK) (hβ : Nonempty β) (A₁ A₂ : Finset α) :
    let w₁ : β → ℝ := fun b ↦ (Fintype.card β : ℝ) * ∑ a ∈ A₁, π a b
    let w₂ : β → ℝ := fun b ↦ (Fintype.card β : ℝ) * ∑ a ∈ A₂, π a b
    let μ : ℝ := ∑ u : β, ∑ v : β, (if G.Adj u v then (1 : ℝ) else 0) * (w₁ u * w₂ v)
    |(#(H.interedges A₁ A₂) : ℝ) / (Fintype.card α : ℝ) ^ 2 -
        μ / (Fintype.card β : ℝ) ^ 2| ≤ ε_FK := by
  classical
  obtain ⟨_, hπr, _⟩ := (isFinCoupling_iff π).1 hπ
  have hβ0 : (0 : ℝ) < (Fintype.card β : ℝ) := Nat.cast_pos.2 (Fintype.card_pos_iff.2 hβ)
  rw [hasCouplingCutNormLe_iff] at hcut
  let f0 : α × β → ℝ := fun x ↦ if x.1 ∈ A₁ then 1 else 0
  let g0 : α × β → ℝ := fun x ↦ if x.1 ∈ A₂ then 1 else 0
  have hcut_fg := hcut f0 g0 (fun _ ↦ by dsimp only [f0]; split_ifs <;> norm_num)
    (fun _ ↦ by dsimp only [g0]; split_ifs <;> norm_num)
  let Nβ : ℝ := (Fintype.card β : ℝ)
  let w₁ : β → ℝ := fun b ↦ Nβ * ∑ a ∈ A₁, π a b; let w₂ : β → ℝ := fun b ↦ Nβ * ∑ a ∈ A₂, π a b
  let μ : ℝ := ∑ u : β, ∑ v : β, (if G.Adj u v then (1 : ℝ) else 0) * (w₁ u * w₂ v)
  have hsum_eq : ∑ a : α, ∑ b : β, ∑ a' : α, ∑ b' : β,
        π a b * π a' b' * f0 (a, b) * g0 (a', b') *
          ((if H.Adj a a' then (1 : ℝ) else 0) - (if G.Adj b b' then (1 : ℝ) else 0)) =
      (#(H.interedges A₁ A₂) : ℝ) / (Fintype.card α : ℝ) ^ 2 - μ / Nβ ^ 2 := by
    simp_rw [mul_sub, sum_sub_distrib]; congr 1
    · have hH : ∑ a : α, ∑ b : β, ∑ a' : α, ∑ b' : β, π a b * π a' b' * f0 (a, b) * g0 (a', b') *
            (if H.Adj a a' then (1 : ℝ) else 0) = ((Fintype.card α : ℝ) ^ 2)⁻¹ * ∑ a : α, ∑ a' : α,
            (if a ∈ A₁ then (1 : ℝ) else 0) * (if a' ∈ A₂ then 1 else 0) *
              (if H.Adj a a' then (1 : ℝ) else 0) := by
        rw [show ∑ a : α, ∑ b : β, ∑ a' : α, ∑ b' : β, π a b * π a' b' * f0 (a, b) * g0 (a', b') *
            (if H.Adj a a' then (1 : ℝ) else 0) = ∑ a : α, ∑ a' : α, ∑ b : β, ∑ b' : β,
            π a b * π a' b' * f0 (a, b) * g0 (a', b') * (if H.Adj a a' then (1 : ℝ) else 0) from
          sum_congr rfl fun _ _ ↦ sum_comm]; simp_rw [mul_sum]
        refine sum_congr rfl fun a _ ↦ sum_congr rfl fun a' _ ↦ ?_
        have hbb : ∑ b : β, ∑ b' : β, π a b * π a' b' * f0 (a, b) * g0 (a', b') *
              (if H.Adj a a' then (1 : ℝ) else 0) = (∑ b : β, π a b) * (∑ b' : β, π a' b') *
              ((if a ∈ A₁ then (1 : ℝ) else 0) * (if a' ∈ A₂ then 1 else 0) *
                (if H.Adj a a' then (1 : ℝ) else 0)) := by
          rw [sum_mul_sum, sum_mul]; refine sum_congr rfl fun b _ ↦ ?_
          rw [sum_mul]; exact sum_congr rfl fun b' _ ↦ by dsimp only [f0, g0]; ring
        rw [hbb, hπr a, hπr a', ← sq, inv_pow]
      rw [hH, H.interedges_def, card_filter, sum_product]; push_cast
      rw [sum_mem_eq_sum_ite A₁]; simp_rw [sum_mem_eq_sum_ite A₂]
      rw [div_eq_mul_inv, mul_comm _ ((Fintype.card α : ℝ) ^ 2)⁻¹]; congr 1
      refine sum_congr rfl fun _ _ ↦ ?_
      rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
    · have hpi : ∀ b b' : β, ∑ a : α, ∑ a' : α, π a b * π a' b' * f0 (a, b) * g0 (a', b') *
            (if G.Adj b b' then (1 : ℝ) else 0) =
          ((if G.Adj b b' then (1 : ℝ) else 0) * (w₁ b * w₂ b')) / Nβ ^ 2 := fun b b' ↦ by
        have hAi : ∑ a : α, π a b * f0 (a, b) = ∑ a ∈ A₁, π a b := by
          symm; rw [sum_mem_eq_sum_ite A₁]; exact sum_congr rfl fun a _ ↦ by
            dsimp only [f0]; by_cases ha : a ∈ A₁ <;> simp [ha]
        have hAj : ∑ a' : α, π a' b' * g0 (a', b') = ∑ a' ∈ A₂, π a' b' := by
          symm; rw [sum_mem_eq_sum_ite A₂]; exact sum_congr rfl fun a' _ ↦ by
            dsimp only [g0]; by_cases ha' : a' ∈ A₂ <;> simp [ha']
        calc _ = (if G.Adj b b' then (1 : ℝ) else 0) *
                ((∑ a : α, π a b * f0 (a, b)) * (∑ a' : α, π a' b' * g0 (a', b'))) := by
              rw [sum_mul_sum, mul_sum]; refine sum_congr rfl fun a _ ↦ ?_
              rw [mul_sum]; exact sum_congr rfl fun a' _ ↦ by ring
          _ = (if G.Adj b b' then (1 : ℝ) else 0) * ((∑ a ∈ A₁, π a b) * (∑ a' ∈ A₂, π a' b')) :=
              by rw [hAi, hAj]
          _ = _ := by dsimp only [w₁, w₂, Nβ]; field_simp
      calc _ = ∑ b : β, ∑ b' : β, ∑ a : α, ∑ a' : α, π a b * π a' b' * f0 (a, b) * g0 (a', b') *
              (if G.Adj b b' then (1 : ℝ) else 0) :=
            (sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ sum_comm).trans
              (sum_comm.trans (sum_congr rfl fun _ _ ↦ sum_comm))
        _ = ∑ b : β, ∑ b' : β, ((if G.Adj b b' then (1 : ℝ) else 0) * (w₁ b * w₂ b')) / Nβ ^ 2 :=
            sum_congr rfl fun b _ ↦ sum_congr rfl fun b' _ ↦ hpi b b'
        _ = μ / Nβ ^ 2 := by simp_rw [← sum_div]; rfl
  rwa [hsum_eq] at hcut_fg

private lemma edgeDensity_transfer_bound {α β : Type*} [Fintype α] [Fintype β]
    (H : SimpleGraph α) [DecidableRel H.Adj] (G : SimpleGraph β) [DecidableRel G.Adj]
    {A B : Finset α} {B₁ B₂ : Finset β} {k : ℝ} (hk : 0 < k) (hα : Nonempty α) (hβ : Nonempty β)
    (hmaxA : (#A : ℝ) / (Fintype.card α : ℝ) ≤ 2 / k)
    (hmaxB : (#B : ℝ) / (Fintype.card α : ℝ) ≤ 2 / k)
    {ε_FK η_edge η_size : ℝ} (hη_ub : η_size ≤ 1 / (4 * k))
    (hsize1 : |(#B₁ : ℝ) / (Fintype.card β : ℝ) - (#A : ℝ) / (Fintype.card α : ℝ)| ≤ η_size)
    (hsize2 : |(#B₂ : ℝ) / (Fintype.card β : ℝ) - (#B : ℝ) / (Fintype.card α : ℝ)| ≤ η_size)
    (hq1 : 1 / (4 * k) ≤ (#B₁ : ℝ) / (Fintype.card β : ℝ))
    (hq2 : 1 / (4 * k) ≤ (#B₂ : ℝ) / (Fintype.card β : ℝ))
    (hminB : 1 / (2 * k) ≤ (#B : ℝ) / (Fintype.card α : ℝ))
    (hedge : |(#(G.interedges B₁ B₂) : ℝ) / (Fintype.card β : ℝ) ^ 2 -
        (#(H.interedges A B) : ℝ) / (Fintype.card α : ℝ) ^ 2| ≤ ε_FK + η_edge) :
    |(G.edgeDensity B₁ B₂ : ℝ) - (H.edgeDensity A B : ℝ)| ≤
      16 * k ^ 2 * (ε_FK + η_edge + 5 * η_size / k) := by
  have hα0 : (0 : ℝ) < Fintype.card α := Nat.cast_pos.2 (Fintype.card_pos_iff.2 hα)
  have hβ0 : (0 : ℝ) < Fintype.card β := Nat.cast_pos.2 (Fintype.card_pos_iff.2 hβ)
  let p₁ : ℝ := (#A : ℝ) / (Fintype.card α : ℝ); let p₂ : ℝ := (#B : ℝ) / (Fintype.card α : ℝ)
  let q₁ : ℝ := (#B₁ : ℝ) / (Fintype.card β : ℝ); let q₂ : ℝ := (#B₂ : ℝ) / (Fintype.card β : ℝ)
  have hp₂ : 0 < p₂ := lt_of_lt_of_le (by positivity) hminB
  have hq₁pos : 0 < q₁ := lt_of_lt_of_le (by positivity) hq1
  have hq₂pos : 0 < q₂ := lt_of_lt_of_le (by positivity) hq2
  let dH : ℝ := (H.edgeDensity A B : ℝ); let dG : ℝ := (G.edgeDensity B₁ B₂ : ℝ)
  have hdH0 : 0 ≤ dH := Rat.cast_nonneg.2 (H.edgeDensity_nonneg _ _)
  have hdH1 : dH ≤ 1 := (Rat.cast_le.2 (H.edgeDensity_le_one _ _)).trans_eq Rat.cast_one
  have heH : (#(H.interedges A B) : ℝ) / (Fintype.card α : ℝ) ^ 2 = dH * (p₁ * p₂) := by
    rw [show (#(H.interedges A B) : ℝ) = (#A : ℝ) * (#B : ℝ) * dH from by
      simpa [dH] using (H.card_mul_card_mul_edgeDensity_real A B).symm]; dsimp only [p₁,
        p₂]; field_simp
  have heG : (#(G.interedges B₁ B₂) : ℝ) / (Fintype.card β : ℝ) ^ 2 = dG * (q₁ * q₂) := by
    rw [show (#(G.interedges B₁ B₂) : ℝ) = (#B₁ : ℝ) * (#B₂ : ℝ) * dG from by
      simpa [dG] using (G.card_mul_card_mul_edgeDensity_real B₁ B₂).symm]; dsimp only [q₁,
        q₂]; field_simp
  have hq₁ub : q₁ ≤ 9 / (4 * k) := by
    have := (abs_le.1 hsize1).2
    linarith [hmaxA, hη_ub, show 2 / k + 1 / (4 * k) = 9 / (4 * k) by field_simp; ring]
  have hpq_diff : |p₁ * p₂ - q₁ * q₂| ≤ 5 * η_size / k := by
    rw [show p₁ * p₂ - q₁ * q₂ = (p₁ - q₁) * p₂ + q₁ * (p₂ - q₂) by ring]
    have h1 : |(p₁ - q₁) * p₂| ≤ η_size * (2 / k) := by
      rw [abs_mul, abs_sub_comm, abs_of_pos hp₂]
      exact mul_le_mul hsize1 hmaxB hp₂.le (by linarith [abs_nonneg (q₁ - p₁)])
    have h2 : |q₁ * (p₂ - q₂)| ≤ (9 / (4 * k)) * η_size := by
      rw [abs_mul, abs_of_pos hq₁pos, abs_sub_comm]
      exact mul_le_mul hq₁ub hsize2 (abs_nonneg _) (by positivity)
    have h0 : 0 ≤ η_size := (abs_nonneg _).trans hsize1
    have h5 : η_size * (2 / k) + 9 / (4 * k) * η_size ≤ 5 * η_size / k := by
      rw [show η_size * (2 / k) + 9 / (4 * k) * η_size = 17 / 4 * (η_size / k) by field_simp; ring,
        show 5 * η_size / k = 5 * (η_size / k) by ring]
      linarith [show (0 : ℝ) ≤ η_size / k by positivity]
    exact (abs_add_le _ _).trans (by linarith [h1, h2, h5])
  have hnum : |dG - dH| * (q₁ * q₂) ≤ ε_FK + η_edge + 5 * η_size / k := by
    rw [← abs_of_pos (mul_pos hq₁pos hq₂pos), ← abs_mul,
      show (dG - dH) * (q₁ * q₂) = (dG * (q₁ * q₂) - dH * (p₁ * p₂)) +
        dH * (p₁ * p₂ - q₁ * q₂) by ring, ← heG, ← heH]
    have hdH_bd : |dH * (p₁ * p₂ - q₁ * q₂)| ≤ 5 * η_size / k := by
      rw [abs_mul, abs_of_nonneg hdH0]
      exact (mul_le_mul hdH1 hpq_diff (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    exact (abs_add_le _ _).trans (add_le_add hedge hdH_bd)
  have hqprod : 1 / (16 * k ^ 2) ≤ q₁ * q₂ :=
    (show 1 / (16 * k ^ 2) = (1 / (4 * k)) * (1 / (4 * k)) by ring).trans_le
      (mul_le_mul hq1 hq2 (by positivity) hq₁pos.le)
  have hfin : |dG - dH| / (16 * k ^ 2) ≤ ε_FK + η_edge + 5 * η_size / k :=
    ((show |dG - dH| / (16 * k ^ 2) = |dG - dH| * (1 / (16 * k ^ 2)) by ring).trans_le
      (mul_le_mul_of_nonneg_left hqprod (abs_nonneg _))).trans hnum
  exact ((div_le_iff₀ (by positivity : (0 : ℝ) < 16 * k ^ 2)).1 hfin).trans_eq (mul_comm _ _)

private lemma c4AvgSlack_lt_one_imp {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (H : SimpleGraph α) [DecidableRel H.Adj]
    (G : SimpleGraph β) [DecidableRel G.Adj]
    (P_α : Finpartition (univ : Finset α)) (P_β : Finpartition (univ : Finset β))
    (e : Fin #P_α.parts ≃ P_α.parts) (φ : P_α.parts ≃ P_β.parts) {c : β → Fin #P_α.parts}
    (hφ : ∀ X : P_α.parts, (φ X).1 = univ.filter fun v ↦ c v = P_α.parts.equivFin X)
    {ε_reg ε_in η_extra : ℝ} (hk0 : 0 < (#P_α.parts : ℝ)) (hε_in : 0 < ε_in)
    (hη_extra : 0 < η_extra) (hβ : Nonempty β)
    (hB_lb : ∀ i : Fin #P_α.parts,
      1 / (4 * (#P_α.parts : ℝ)) ≤ (#(univ.filter fun v ↦ c v = i) : ℝ) / (Fintype.card β : ℝ))
    (regPairs : Finset (Fin #P_α.parts × Fin #P_α.parts))
    (hreg_mem : ∀ X Y : P_α.parts, X ≠ Y → H.IsUniform ε_reg X.1 Y.1 →
      (P_α.parts.equivFin X, P_α.parts.equivFin Y) ∈ regPairs)
    (hc_c4 : ((#P_α.parts : ℝ) ^ 2 * η_extra)⁻¹ * ∑ p ∈ regPairs,
        c4Sum (centeredMatrix G (univ.filter fun v ↦ c v = p.1) (univ.filter fun v ↦ c v = p.2)
          (H.edgeDensity (e p.1).1 (e p.2).1)) /
        ((ε_in ^ 12 / 256) * ((Fintype.card β : ℝ) / (4 * (#P_α.parts : ℝ))) ^ 4) < 1) :
    (#((Finset.univ : Finset (P_α.parts × P_α.parts)).filter fun p ↦
        p.1 ≠ p.2 ∧ H.IsUniform ε_reg p.1.1 p.2.1 ∧
        ¬ G.IsUniform ε_in (φ p.1).1 (φ p.2).1) : ℝ) ≤
      η_extra * (#P_α.parts : ℝ) ^ 2 := by
  have hβ0 : (0 : ℝ) < (Fintype.card β : ℝ) := Nat.cast_pos.2 (Fintype.card_pos_iff.2 hβ)
  let k : ℕ := #P_α.parts; let Nβ : ℝ := (Fintype.card β : ℝ)
  let c4Den : ℝ := (ε_in ^ 12 / 256) * (Nβ / (4 * k)) ^ 4
  have hc4Den_pos : 0 < c4Den := by positivity
  let badP := (Finset.univ : Finset (P_α.parts × P_α.parts)).filter fun p ↦
    p.1 ≠ p.2 ∧ H.IsUniform ε_reg p.1.1 p.2.1 ∧ ¬ G.IsUniform ε_in (φ p.1).1 (φ p.2).1
  let B : Fin k → Finset β := fun i ↦ univ.filter fun v ↦ c v = i
  let g₃ : Fin k × Fin k → ℝ := fun p ↦
    c4Sum (centeredMatrix G (B p.1) (B p.2) (H.edgeDensity (e p.1).1 (e p.2).1)) / c4Den
  let fidx : P_α.parts × P_α.parts → Fin k × Fin k :=
    fun p ↦ (P_α.parts.equivFin p.1, P_α.parts.equivFin p.2)
  have hf_inj : Function.Injective fidx := fun p q hpq ↦
    Prod.ext (P_α.parts.equivFin.injective (Prod.ext_iff.1 hpq).1)
      (P_α.parts.equivFin.injective (Prod.ext_iff.1 hpq).2)
  let badIdx := badP.image fidx
  have hsub : badIdx ⊆ regPairs := fun q hq ↦ by
    obtain ⟨⟨X, Y⟩, hXY, rfl⟩ := mem_image.1 hq
    exact hreg_mem X Y (mem_filter.1 hXY).2.1 (mem_filter.1 hXY).2.2.1
  have hterm : ∀ q ∈ badIdx, (1 : ℝ) ≤ g₃ q := fun q hq ↦ by
    obtain ⟨⟨X, Y⟩, hXY, rfl⟩ := mem_image.1 hq
    have hnot := (mem_filter.1 hXY).2.2.2; rw [hφ X, hφ Y] at hnot
    let ix := P_α.parts.equivFin X; let iy := P_α.parts.equivFin Y
    have h1 : Nβ / (4 * k) ≤ #(B ix) := by
      dsimp only [Nβ, k]; exact ((le_div_iff₀ hβ0).1 (hB_lb ix)).trans_eq' (by field_simp [hk0.ne'])
    have h2 : Nβ / (4 * k) ≤ #(B iy) := by
      dsimp only [Nβ, k]; exact ((le_div_iff₀ hβ0).1 (hB_lb iy)).trans_eq' (by field_simp [hk0.ne'])
    by_contra! hlt
    have hden_le : c4Den ≤ (ε_in ^ 12 / 256) * (#(B ix) : ℝ) ^ 2 * (#(B iy) : ℝ) ^ 2 := by
      dsimp only [c4Den]; rw [show (Nβ / (4 * k)) ^ 4 = (Nβ / (4 * k)) ^ 2 * (Nβ / (4 * k)) ^ 2
        by ring, ← mul_assoc]; gcongr
    exact hnot (isUniform_of_c4Sum_centeredMatrix_le G hε_in
      (((div_lt_one hc4Den_pos).1 hlt).le.trans hden_le))
  have hsum_le : ∑ p ∈ regPairs, g₃ p ≤ η_extra * (k : ℝ) ^ 2 := by
    have hpos : 0 < (k : ℝ) ^ 2 * η_extra := by dsimp only [k]; positivity
    rw [← show (k : ℝ) ^ 2 * η_extra * (((k : ℝ) ^ 2 * η_extra)⁻¹ * ∑ p ∈ regPairs, g₃ p) =
      ∑ p ∈ regPairs, g₃ p by rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]]
    dsimp only [g₃, c4Den, Nβ, k] at hc_c4 ⊢
    exact ((mul_lt_iff_lt_one_right hpos).2 hc_c4).le.trans_eq (mul_comm _ _)
  calc (#badP : ℝ) = (#badIdx : ℝ) := mod_cast (card_image_of_injective badP hf_inj).symm
    _ = ∑ _q ∈ badIdx, (1 : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one]
    _ ≤ ∑ q ∈ badIdx, g₃ q := sum_le_sum hterm
    _ ≤ ∑ q ∈ regPairs, g₃ q := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
        div_nonneg (c4Sum_nonneg _) hc4Den_pos.le
    _ ≤ η_extra * (k : ℝ) ^ 2 := hsum_le

end TransferHelpers

/-- Main coupling-partition transfer theorem (Frieze–Kannan / Lovász–Szegedy / Fischer–Newman):
given a finite coupling `π : α → β → ℝ` with coupling cut-norm at most `ε_FK` between `H` and `G`,
and a partition `P_α` of `α` with balanced part sizes, random independent coloring of `β`
according to the conditional `π`-weights yields a partition `P_β` of `β` and a bijection
`φ : P_α.parts ≃ P_β.parts` preserving part sizes within `η_size`, off-diagonal edge densities
within `16 * (#P_α.parts)² * (ε_FK + η_edge + 5 * η_size / #P_α.parts)`, and `ε_reg`-regular
pairs as `ε_in`-regular pairs except on at most `η_extra * (#P_α.parts)²` pairs. -/
theorem exists_pushed_partition_of_couplingCutNorm {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (H : SimpleGraph α) [DecidableRel H.Adj] (G : SimpleGraph β) [DecidableRel G.Adj]
    (π : α → β → ℝ) (hπ : IsFinCoupling π)
    (P_α : Finpartition (univ : Finset α))
    {ε_FK ε_reg ε_in η_size η_edge η_extra : ℝ}
    (hFK : 0 ≤ ε_FK) (hreg : 0 < ε_reg) (hε_in : 0 < ε_in)
    (hη_size_pos : 0 < η_size) (hη_edge_pos : 0 < η_edge) (hη_extra_pos : 0 < η_extra)
    (hcut : HasCouplingCutNormLe H G π ε_FK)
    (hα : Nonempty α) (hβ : Nonempty β)
    (hminA : ∀ A ∈ P_α.parts, 1 / (2 * (#P_α.parts : ℝ)) ≤ (#A : ℝ) / (Fintype.card α : ℝ))
    (hmaxA : ∀ A ∈ P_α.parts, (#A : ℝ) / (Fintype.card α : ℝ) ≤ 2 / (#P_α.parts : ℝ))
    (hη_size : η_size ≤ 1 / (4 * (#P_α.parts : ℝ)))
    (hN_size : 8 * (#P_α.parts : ℝ) / η_size ^ 2 ≤ (Fintype.card β : ℝ))
    (hN_edge : 48 * (#P_α.parts : ℝ) ^ 2 / η_edge ^ 2 ≤ (Fintype.card β : ℝ))
    (hc4_reg : 8388608 * ε_reg ≤ (η_extra * ε_in ^ 12) / 4)
    (hc4_fk : 1048576 * (#P_α.parts : ℝ) ^ 2 * ε_FK ≤ (η_extra * ε_in ^ 12) / 8)
    (hc4_N : 3145728 * (#P_α.parts : ℝ) ^ 4 / (η_extra * ε_in ^ 12) ≤ (Fintype.card β : ℝ)) :
    ∃ (P_β : Finpartition (univ : Finset β)) (φ : P_α.parts ≃ P_β.parts),
      (∀ A : P_α.parts,
        |(#(φ A).1 : ℝ) / (Fintype.card β : ℝ) - (#A.1 : ℝ) / (Fintype.card α : ℝ)| ≤ η_size) ∧
      (∀ A B : P_α.parts, A ≠ B →
        |(G.edgeDensity (φ A).1 (φ B).1 : ℝ) - (H.edgeDensity A.1 B.1 : ℝ)| ≤
          16 * (#P_α.parts : ℝ) ^ 2 * (ε_FK + η_edge + 5 * η_size / (#P_α.parts : ℝ))) ∧
      (#((Finset.univ : Finset (P_α.parts × P_α.parts)).filter fun p ↦
          p.1 ≠ p.2 ∧ H.IsUniform ε_reg p.1.1 p.2.1 ∧
          ¬ G.IsUniform ε_in (φ p.1).1 (φ p.2).1) : ℝ) ≤
        η_extra * (#P_α.parts : ℝ) ^ 2 := by
  classical
  let k : ℕ := #P_α.parts
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 (P_α.parts_nonempty (by
    rw [bot_eq_empty, ← nonempty_iff_ne_empty]; exact univ_nonempty_iff.mpr hα)).card_pos
  have hα0 : (0 : ℝ) < Fintype.card α := Nat.cast_pos.2 (Fintype.card_pos_iff.2 hα)
  have hβ0 : (0 : ℝ) < (Fintype.card β : ℝ) := Nat.cast_pos.2 (Fintype.card_pos_iff.2 hβ)
  let Nβ : ℝ := (Fintype.card β : ℝ)
  let e : Fin k ≃ P_α.parts := P_α.parts.equivFin.symm
  let A : Fin k → Finset α := fun i ↦ (e i).1
  let w : Fin k → β → ℝ := fun i v ↦ Nβ * ∑ a ∈ A i, π a v
  obtain ⟨hw0, hw1, hwi_sum⟩ := partWeight_props hπ P_α hβ e
  let B : (β → Fin k) → Fin k → Finset β := fun c i ↦ univ.filter fun v ↦ c v = i
  let μ_edge : Fin k → Fin k → ℝ := fun i j ↦
    ∑ u : β, ∑ v : β, (if G.Adj u v then (1 : ℝ) else 0) * (w i u * w j v)
  let sizeSlack : (β → Fin k) → ℝ := fun c ↦ ∑ i : Fin k,
    ((#(B c i) : ℝ) - Nβ * (#(A i) : ℝ) / (Fintype.card α : ℝ)) ^ 2 / (η_size * Nβ) ^ 2
  let edgeSlack : (β → Fin k) → ℝ := fun c ↦ ∑ i : Fin k, ∑ j : Fin k,
    ((#(G.interedges (B c i) (B c j)) : ℝ) - μ_edge i j) ^ 2 / (η_edge * Nβ ^ 2) ^ 2
  let regPairs : Finset (Fin k × Fin k) :=
    univ.filter fun p : Fin k × Fin k ↦ p.1 ≠ p.2 ∧ H.IsUniform ε_reg (A p.1) (A p.2)
  let c4Den : ℝ := (ε_in ^ 12 / 256) * (Nβ / (4 * k)) ^ 4
  let c4AvgSlack : (β → Fin k) → ℝ := fun c ↦ ((k : ℝ) ^ 2 * η_extra)⁻¹ *
    ∑ p ∈ regPairs, c4Sum (centeredMatrix G (B c p.1) (B c p.2)
      (H.edgeDensity (A p.1) (A p.2))) / c4Den
  have hc4Den_pos : 0 < c4Den := by dsimp only [c4Den, Nβ]; positivity
  have hE_size := sizeSlack_expect_le hk0 hβ A hw0 hw1 hwi_sum hη_size_pos hN_size
  have hE_edge := edgeSlack_expect_le G hβ hw0 hw1 hη_edge_pos hN_edge
  have hE_c4 := c4AvgSlack_expect_le H G hπ P_α e hk0 hFK hreg hε_in hη_extra_pos hcut hβ hmaxA
    hc4_reg hc4_fk hc4_N hw0 hw1 (fun _ _ ↦ rfl) regPairs (fun p hp ↦ (mem_filter.1 hp).2.2)
  have hexists : ∃ c : β → Fin k, sizeSlack c + edgeSlack c + c4AvgSlack c < 1 := by
    by_contra! hge
    have hsum_ge : 1 ≤ ∑ c : β → Fin k, coloringProductWeight w c *
        (sizeSlack c + edgeSlack c + c4AvgSlack c) :=
          (sum_coloringProductWeight_eq_one hw1).symm.trans_le
      (sum_le_sum fun c _ ↦ le_mul_of_one_le_right (coloringProductWeight_nonneg hw0 c) (hge c))
    have hsum_le : ∑ c : β → Fin k, coloringProductWeight w c *
        (sizeSlack c + edgeSlack c + c4AvgSlack c) ≤ 3 / 4 := by
      simp_rw [mul_add, sum_add_distrib]
      change ∑ c, coloringProductWeight w c * sizeSlack c +
          ∑ c, coloringProductWeight w c * edgeSlack c +
          ∑ c, coloringProductWeight w c * c4AvgSlack c ≤ 3 / 4
      linarith
    linarith
  obtain ⟨c, hc_lt⟩ := hexists
  have h_size_nn : 0 ≤ sizeSlack c := sum_nonneg fun _ _ ↦ by positivity
  have h_edge_nn : 0 ≤ edgeSlack c := sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by positivity
  have h_c4_nn : 0 ≤ c4AvgSlack c :=
    mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ div_nonneg (c4Sum_nonneg _) hc4Den_pos.le)
  have hc_size : sizeSlack c < 1 := by linarith
  have hc_edge : edgeSlack c < 1 := by linarith
  have hc_c4 : c4AvgSlack c < 1 := by linarith
  have hsize_bd : ∀ i : Fin k,
      |(#(B c i) : ℝ) / Nβ - (#(A i) : ℝ) / (Fintype.card α : ℝ)| ≤ η_size := fun i ↦ by
    have hterm : ((#(B c i) : ℝ) - Nβ * (#(A i) : ℝ) / (Fintype.card α : ℝ)) ^ 2 /
        (η_size * Nβ) ^ 2 ≤ 1 :=
      (single_le_sum (fun j _ ↦ by positivity) (mem_univ i)).trans hc_size.le
    have habs : |(#(B c i) : ℝ) - Nβ * (#(A i) : ℝ) / (Fintype.card α : ℝ)| ≤ η_size * Nβ := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (by positivity : 0 ≤ η_size * Nβ)]
      exact Real.sqrt_le_sqrt ((div_le_one (by positivity : 0 < (η_size * Nβ) ^ 2)).1 hterm)
    rw [show (#(B c i) : ℝ) / Nβ - (#(A i) : ℝ) / (Fintype.card α : ℝ) =
        ((#(B c i) : ℝ) - Nβ * (#(A i) : ℝ) / (Fintype.card α : ℝ)) / Nβ by
      dsimp only [Nβ]; field_simp [hβ0.ne', hα0.ne'], abs_div, abs_of_pos hβ0]
    exact (div_le_iff₀ hβ0).2 habs
  have hB_lb : ∀ i : Fin k, 1 / (4 * (k : ℝ)) ≤ (#(B c i) : ℝ) / Nβ := fun i ↦ by
    dsimp only [k]; linarith [hminA (A i) (e i).2, (abs_le.1 (hsize_bd i)).1, hη_size,
      show (1 : ℝ) / (2 * (#P_α.parts : ℝ)) = 2 * (1 / (4 * (#P_α.parts : ℝ))) by ring]
  have hB_ne : ∀ i : Fin k, (B c i).Nonempty := fun i ↦ by
    rw [← card_pos]
    exact_mod_cast (div_pos_iff_of_pos_right hβ0).1 (lt_of_lt_of_le (by positivity) (hB_lb i))
  have hB_inj : Function.Injective (B c) := fun i j hij ↦ by
    obtain ⟨v, hv⟩ := hB_ne i; have hvj : v ∈ B c j := hij ▸ hv
    exact (mem_filter.1 hv).2.symm.trans (mem_filter.1 hvj).2
  let partsβ : Finset (Finset β) := (univ : Finset (Fin k)).image (B c)
  have hparts_supIndep : partsβ.SupIndep id := by
    rw [supIndep_iff_pairwiseDisjoint]; intro X hX Y hY hXY
    obtain ⟨i, _, rfl⟩ := mem_image.1 hX; obtain ⟨j, _, rfl⟩ := mem_image.1 hY
    have hij : i ≠ j := fun h ↦ hXY (congrArg (B c) h)
    dsimp only [Function.onFun, id_eq]
    exact Finset.disjoint_left.2 fun v hvi hvj ↦
      hij ((mem_filter.1 hvi).2.symm.trans (mem_filter.1 hvj).2)
  have hparts_sup : partsβ.sup id = univ := by
    ext v; simp only [mem_sup, id_eq, mem_univ, iff_true]
    exact ⟨B c (c v), mem_image_of_mem _ (mem_univ _), mem_filter.2 ⟨mem_univ _, rfl⟩⟩
  let P_β : Finpartition (univ : Finset β) := Finpartition.ofErase partsβ hparts_supIndep hparts_sup
  have hbot_notMem : (⊥ : Finset β) ∉ partsβ := fun h ↦ by
    obtain ⟨i, _, hi⟩ := mem_image.1 h; exact (hB_ne i).ne_empty (bot_eq_empty ▸ hi)
  have hPβ_parts : P_β.parts = partsβ := erase_eq_of_notMem hbot_notMem
  have hB_mem : ∀ i : Fin k, B c i ∈ P_β.parts :=
    fun i ↦ hPβ_parts ▸ mem_image_of_mem _ (mem_univ i)
  let ψ : Fin k ≃ P_β.parts := Equiv.ofBijective (fun i ↦ ⟨B c i, hB_mem i⟩)
    ⟨fun _ _ hij ↦ hB_inj (congrArg Subtype.val hij), fun ⟨X, hX⟩ ↦ by
      rw [hPβ_parts] at hX; obtain ⟨i, _, rfl⟩ := mem_image.1 hX; exact ⟨i, rfl⟩⟩
  let φ : P_α.parts ≃ P_β.parts := P_α.parts.equivFin.trans ψ
  have hφ_eq : ∀ X : P_α.parts, (φ X).1 = B c (P_α.parts.equivFin X) := fun _ ↦ rfl
  refine ⟨P_β, φ, ?_, ?_, ?_⟩
  · intro X
    have hX : A (P_α.parts.equivFin X) = X.1 := congrArg Subtype.val (e.apply_symm_apply X)
    rw [hφ_eq X, ← hX]; exact hsize_bd _
  · intro X Y _
    let i := P_α.parts.equivFin X; let j := P_α.parts.equivFin Y
    have hX : A i = X.1 := congrArg Subtype.val (e.apply_symm_apply X)
    have hY : A j = Y.1 := congrArg Subtype.val (e.apply_symm_apply Y)
    have hedge_ij : |(#(G.interedges (B c i) (B c j)) : ℝ) - μ_edge i j| ≤ η_edge * Nβ ^ 2 := by
      have hterm : ((#(G.interedges (B c i) (B c j)) : ℝ) - μ_edge i j) ^ 2 /
          (η_edge * Nβ ^ 2) ^ 2 ≤ 1 := (single_le_sum (fun _ _ ↦ by positivity) (mem_univ j)).trans
        ((single_le_sum (fun _ _ ↦ sum_nonneg fun _ _ ↦ by positivity)
          (mem_univ i)).trans hc_edge.le)
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (by positivity : 0 ≤ η_edge * Nβ ^ 2)]
      exact Real.sqrt_le_sqrt ((div_le_one (by positivity : 0 < (η_edge * Nβ ^ 2) ^ 2)).1 hterm)
    have hedge_ij' : |(#(G.interedges (B c i) (B c j)) : ℝ) / Nβ ^ 2 - μ_edge i j / Nβ ^ 2| ≤
        η_edge := by
      rw [← sub_div, abs_div, abs_of_pos (pow_pos hβ0 2)]
      exact (div_le_iff₀ (pow_pos hβ0 2)).2 hedge_ij
    have hcut_ij := cutNorm_interedges_sub_mu_le H G hπ hcut hβ (A i) (A j)
    have htri : |(#(G.interedges (B c i) (B c j)) : ℝ) / Nβ ^ 2 -
        (#(H.interedges (A i) (A j)) : ℝ) / (Fintype.card α : ℝ) ^ 2| ≤ ε_FK + η_edge := by
      rw [show (#(G.interedges (B c i) (B c j)) : ℝ) / Nβ ^ 2 -
            (#(H.interedges (A i) (A j)) : ℝ) / (Fintype.card α : ℝ) ^ 2 =
          ((#(G.interedges (B c i) (B c j)) : ℝ) / Nβ ^ 2 - μ_edge i j / Nβ ^ 2) -
            ((#(H.interedges (A i) (A j)) : ℝ) / (Fintype.card α : ℝ) ^ 2 -
              μ_edge i j / Nβ ^ 2) by ring]
      exact (abs_sub _ _).trans (by linarith [hedge_ij', hcut_ij])
    rw [hφ_eq X, hφ_eq Y, ← hX, ← hY]
    exact edgeDensity_transfer_bound H G hk0 hα hβ (hmaxA _ (e i).2) (hmaxA _ (e j).2)
      hη_size (hsize_bd i) (hsize_bd j) (hB_lb i) (hB_lb j) (hminA _ (e j).2) htri
  · exact c4AvgSlack_lt_one_imp H G P_α P_β e φ hφ_eq hk0 hε_in hη_extra_pos hβ hB_lb regPairs
      (fun X Y hne hunif ↦ mem_filter.2 ⟨mem_univ _, fun h ↦ hne (P_α.parts.equivFin.injective h),
        by have hX : A (P_α.parts.equivFin X) = X.1 := congrArg Subtype.val (e.apply_symm_apply X)
           have hY : A (P_α.parts.equivFin Y) = Y.1 := congrArg Subtype.val (e.apply_symm_apply Y)
           change H.IsUniform ε_reg (A (P_α.parts.equivFin X)) (A (P_α.parts.equivFin Y))
           rw [hX, hY]; exact hunif⟩) hc_c4

/-- Non-vacuity witness showing that all hypotheses of
`PaperLib.SimpleGraph.exists_pushed_partition_of_couplingCutNorm` are simultaneously satisfiable
on a non-trivial `2`-part partition with `ε_reg`-uniform off-diagonal parts. -/
private theorem pushed_partition_witness_satisfiable.{u} :
    ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α)
      (β : Type u) (_ : Fintype β) (_ : DecidableEq β)
      (H : SimpleGraph α) (_ : DecidableRel H.Adj)
      (G : SimpleGraph β) (_ : DecidableRel G.Adj)
      (π : α → β → ℝ) (P_α : Finpartition (univ : Finset α))
      (ε_FK ε_reg ε_in η_size η_edge η_extra : ℝ),
      IsFinCoupling π ∧ 0 ≤ ε_FK ∧ 0 < ε_reg ∧ 0 < ε_in ∧
      0 < η_size ∧ 0 < η_edge ∧ 0 < η_extra ∧
      HasCouplingCutNormLe H G π ε_FK ∧ Nonempty α ∧ Nonempty β ∧
      #P_α.parts = 2 ∧
      (∀ A ∈ P_α.parts, ∀ B ∈ P_α.parts, A ≠ B → H.IsUniform ε_reg A B) ∧
      (∀ A ∈ P_α.parts, 1 / (2 * (#P_α.parts : ℝ)) ≤ (#A : ℝ) / (Fintype.card α : ℝ)) ∧
      (∀ A ∈ P_α.parts, (#A : ℝ) / (Fintype.card α : ℝ) ≤ 2 / (#P_α.parts : ℝ)) ∧
      η_size ≤ 1 / (4 * (#P_α.parts : ℝ)) ∧
      8 * (#P_α.parts : ℝ) / η_size ^ 2 ≤ (Fintype.card β : ℝ) ∧
      48 * (#P_α.parts : ℝ) ^ 2 / η_edge ^ 2 ≤ (Fintype.card β : ℝ) ∧
      8388608 * ε_reg ≤ (η_extra * ε_in ^ 12) / 4 ∧
      1048576 * (#P_α.parts : ℝ) ^ 2 * ε_FK ≤ (η_extra * ε_in ^ 12) / 8 ∧
      3145728 * (#P_α.parts : ℝ) ^ 4 / (η_extra * ε_in ^ 12) ≤ (Fintype.card β : ℝ) := by
  let α : Type := Fin 2
  let β : Type u := ULift.{u} (Fin 25165824) ⊕ ULift.{u} (Fin 25165824)
  let P_α : Finpartition (univ : Finset α) := ⊥
  have hcard_α : Fintype.card α = 2 := by simp [α]
  have hcard_β : Fintype.card β = 50331648 := by
    simp [β, Fintype.card_sum, Fintype.card_ulift, Fintype.card_fin]
  have hPcard : #P_α.parts = 2 := by simp [P_α, hcard_α]
  let π : α → β → ℝ := fun _ _ ↦ (1 / 100663296 : ℝ)
  have hπ : IsFinCoupling π := by
    rw [isFinCoupling_iff]; refine ⟨fun _ _ ↦ by norm_num, fun _ ↦ ?_, fun _ ↦ ?_⟩
    · simp only [π, sum_const, card_univ, hcard_β, hcard_α, nsmul_eq_mul]; norm_num
    · simp only [π, sum_const, card_univ, hcard_α, hcard_β, nsmul_eq_mul]; norm_num
  have hcut : HasCouplingCutNormLe (⊥ : SimpleGraph α) (⊥ : SimpleGraph β) π 0 := by
    rw [hasCouplingCutNormLe_iff]; intro f g _ _; simp
  refine ⟨α, inferInstance, inferInstance, β, inferInstance, inferInstance,
    (⊥ : SimpleGraph α), inferInstance, (⊥ : SimpleGraph β), inferInstance,
    π, P_α, 0, 1 / 33554432, 1, 1 / 8, 1, 1, hπ, le_rfl, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, hcut, ⟨0⟩, ⟨Sum.inl ⟨0⟩⟩, hPcard, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A _ B _ _ s _ t _ _ _
    have hbot : ∀ X Y : Finset α, ((⊥ : SimpleGraph α).edgeDensity X Y : ℝ) = 0 :=
      fun X Y ↦ by simp [SimpleGraph.edgeDensity_def, SimpleGraph.interedges_def]
    simp [hbot]
  · intro A hA; obtain ⟨a, _, rfl⟩ := Finpartition.mem_bot_iff.1 hA
    rw [card_singleton, hPcard, hcard_α]; norm_num
  · intro A hA; obtain ⟨a, _, rfl⟩ := Finpartition.mem_bot_iff.1 hA
    rw [card_singleton, hPcard, hcard_α]; norm_num
  · rw [hPcard]; norm_num
  · rw [hPcard, hcard_β]; norm_num
  · rw [hPcard, hcard_β]; norm_num
  · norm_num
  · rw [hPcard]; norm_num
  · rw [hPcard, hcard_β]; norm_num

end PaperLib.SimpleGraph
