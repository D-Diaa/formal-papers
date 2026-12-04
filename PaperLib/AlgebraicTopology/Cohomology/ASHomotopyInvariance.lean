module

public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.UnitInterval
public import PaperLib.AlgebraicTopology.Cohomology.AlexanderSpanier

import Mathlib.Topology.Compactness.Compact
import PaperLib.AlgebraicTopology.Cohomology.PolyhedralNerve

/-!
# Algebraic Prism Cochain Homotopy and Homotopy Invariance for Alexander–Spanier Cohomology

This module proves homotopy invariance of relative integral Alexander–Spanier cohomology
(`AlgebraicTopology.RelASCohomology`) on compact domains and vanishing of reduced
Alexander–Spanier cohomology (`AlgebraicTopology.ReducedASCohomology`) on compact contractible
spaces, entirely under standard Lean axioms via the algebraic prism cochain homotopy operator.

## Main declarations

- `PaperLib.rawASPrism`: the algebraic prism cochain homotopy operator on raw Alexander–Spanier
  cochains.
- `PaperLib.rawASCoboundary_rawASPrism_add`: the chain homotopy identity
  `δ (P_k φ) + P_{k+1} (δ φ) = g^* φ - f^* φ`.
- `PaperLib.relASCohomologyMap_eq_of_homotopy`: homotopy invariance of `RelASCohomology` on
  compact domains with closed subspaces.
- `PaperLib.subsingleton_reducedASCohomology_of_contractibleSpace`: vanishing of reduced
  Alexander–Spanier cohomology on compact contractible spaces.

## References

- Spanier (1966), *Algebraic Topology*, McGraw-Hill, Chapter 6, §§4–5.
-/

public section

open Set Topology AlgebraicTopology
open scoped unitInterval

universe u v

namespace PaperLib

section PrismHomotopy

/-- Prism tuple inserting the transition from `f` to `g` at index `j : Fin (k + 1)`. -/
def prismTuple {X : Type u} {Y : Type v} (f g : X → Y) {k : ℕ}
    (j : Fin (k + 1)) (x : Fin (k + 1) → X) : Fin (k + 2) → Y :=
  fun i ↦ if h : i.val ≤ j.val then f (x ⟨i.val, by omega⟩)
    else g (x ⟨i.val - 1, by omega⟩)

theorem prismTuple_apply {X : Type u} {Y : Type v} (f g : X → Y) {k : ℕ}
    (j : Fin (k + 1)) (x : Fin (k + 1) → X) (i : Fin (k + 2)) :
    prismTuple f g j x i =
      if h : i.val ≤ j.val then f (x ⟨i.val, by omega⟩) else g (x ⟨i.val - 1, by omega⟩) := by
  rfl

theorem range_prismTuple_subset {X : Type u} {Y : Type v} (f g : X → Y) {k : ℕ}
    (j : Fin (k + 1)) (x : Fin (k + 1) → X) :
    range (prismTuple f g j x) ⊆ f '' range x ∪ g '' range x := by
  rintro _ ⟨i, rfl⟩
  dsimp only [prismTuple]
  split_ifs with h
  · exact Or.inl ⟨x ⟨i.val, by omega⟩, mem_range_self _, rfl⟩
  · exact Or.inr ⟨x ⟨i.val - 1, by omega⟩, mem_range_self _, rfl⟩

/-- Algebraic prism cochain homotopy operator sending a raw `(k + 1)`-cochain on `Y` to a raw
`k`-cochain on `X`. -/
def rawASPrism {X : Type u} {Y : Type v} (f g : X → Y) (k : ℕ)
    (φ : (Fin (k + 2) → Y) → ℤ) (x : Fin (k + 1) → X) : ℤ :=
  ∑ j : Fin (k + 1), (-1 : ℤ) ^ (j : ℕ) * φ (prismTuple f g j x)

theorem rawASPrism_apply {X : Type u} {Y : Type v} (f g : X → Y) (k : ℕ)
    (φ : (Fin (k + 2) → Y) → ℤ) (x : Fin (k + 1) → X) :
    rawASPrism f g k φ x =
      ∑ j : Fin (k + 1), (-1 : ℤ) ^ (j : ℕ) * φ (prismTuple f g j x) := by
  rfl

private lemma prismTuple_comp_succAbove_of_lt {X : Type u} {Y : Type v} (f g : X → Y) {k : ℕ}
    (a : Fin (k + 2)) (b : Fin (k + 3)) (hba : b.val < a.val) (y : Fin (k + 2) → X) :
    prismTuple f g a y ∘ b.succAbove =
      prismTuple f g ⟨a.val - 1, by omega⟩ (y ∘ (⟨b.val, by omega⟩ : Fin (k + 2)).succAbove) := by
  funext i
  simp only [Function.comp_apply, prismTuple, Fin.succAbove]
  by_cases hib : i.val < b.val
  · have h1 : (i.castSucc : Fin (k + 3)) < b := by
      rw [Fin.lt_def]; simp only [Fin.val_castSucc]; exact hib
    have hi_le1 : i.val ≤ a.val := by omega
    have hi_le2 : i.val ≤ a.val - 1 := by omega
    simp only [h1, ↓reduceIte, Fin.val_castSucc, hi_le1, hi_le2, ↓reduceDIte]
    have h3 : (⟨i.val, by omega⟩ : Fin (k + 1)).castSucc < ⟨b.val, by omega⟩ := by
      rw [Fin.lt_def]; simp only [Fin.val_castSucc]; exact hib
    simp only [h3, ↓reduceIte]
    rfl
  · have h1 : ¬ (i.castSucc : Fin (k + 3)) < b := by
      rw [Fin.lt_def]; simp only [Fin.val_castSucc]; omega
    simp only [h1, ↓reduceIte, Fin.val_succ]
    by_cases hia : i.val + 1 ≤ a.val
    · have hia' : i.val ≤ a.val - 1 := by omega
      have h2 : ¬ (⟨i.val, by omega⟩ : Fin (k + 1)).castSucc < ⟨b.val, by omega⟩ := by
        rw [Fin.lt_def]; simp only [Fin.val_castSucc]; omega
      simp only [hia, hia', ↓reduceDIte, h2, ↓reduceIte]
      rfl
    · have hia' : ¬ i.val ≤ a.val - 1 := by omega
      have h2 : ¬ (⟨i.val - 1, by omega⟩ : Fin (k + 1)).castSucc < ⟨b.val, by omega⟩ := by
        rw [Fin.lt_def]; simp only [Fin.val_castSucc]; omega
      simp only [hia, hia', ↓reduceDIte, h2, ↓reduceIte]
      congr 2; apply Fin.ext; simp only [Fin.val_succ]; omega

private lemma prismTuple_comp_succAbove_of_gt_succ {X : Type u} {Y : Type v} (f g : X → Y) {k : ℕ}
    (a : Fin (k + 2)) (b : Fin (k + 3)) (hab : a.val + 1 < b.val) (y : Fin (k + 2) → X) :
    prismTuple f g a y ∘ b.succAbove =
      prismTuple f g ⟨a.val, by omega⟩ (y ∘ (⟨b.val - 1, by omega⟩ : Fin (k + 2)).succAbove) := by
  funext i
  simp only [Function.comp_apply, prismTuple, Fin.succAbove]
  by_cases hia : i.val ≤ a.val
  · have h1 : (i.castSucc : Fin (k + 3)) < b := by
      rw [Fin.lt_def]; simp only [Fin.val_castSucc]; omega
    have h2 : (⟨i.val, by omega⟩ : Fin (k + 1)).castSucc < ⟨b.val - 1, by omega⟩ := by
      rw [Fin.lt_def]; simp only [Fin.val_castSucc]; omega
    simp only [h1, ↓reduceIte, Fin.val_castSucc, hia, ↓reduceDIte, h2]
    rfl
  · by_cases hib : i.val < b.val
    · have h1 : (i.castSucc : Fin (k + 3)) < b := by
        rw [Fin.lt_def]; simp only [Fin.val_castSucc]; exact hib
      have h2 : (⟨i.val - 1, by omega⟩ : Fin (k + 1)).castSucc < ⟨b.val - 1, by omega⟩ := by
        rw [Fin.lt_def]; simp only [Fin.val_castSucc]; omega
      simp only [h1, ↓reduceIte, Fin.val_castSucc, hia, ↓reduceDIte, h2]
      rfl
    · have h1 : ¬ (i.castSucc : Fin (k + 3)) < b := by
        rw [Fin.lt_def]; simp only [Fin.val_castSucc]; omega
      have hia1 : ¬ i.val + 1 ≤ a.val := by omega
      have h2 : ¬ (⟨i.val - 1, by omega⟩ : Fin (k + 1)).castSucc < ⟨b.val - 1, by omega⟩ := by
        rw [Fin.lt_def]; simp only [Fin.val_castSucc]; omega
      simp only [h1, ↓reduceIte, Fin.val_succ, hia1, hia, ↓reduceDIte, h2]
      congr 2; apply Fin.ext; simp only [Fin.val_succ]; omega

private lemma prismTuple_comp_succAbove_eq {X : Type u} {Y : Type v} (f g : X → Y) {k : ℕ}
    (a : Fin (k + 2)) (y : Fin (k + 2) → X) :
    prismTuple f g a y ∘ a.castSucc.succAbove =
      fun i : Fin (k + 2) ↦ if i.val < a.val then f (y i) else g (y i) := by
  funext i
  simp only [Function.comp_apply, prismTuple, Fin.succAbove]
  by_cases hia : i.val < a.val
  · have h1 : (i.castSucc : Fin (k + 3)) < a.castSucc := by
      rw [Fin.lt_def]; simp only [Fin.val_castSucc]; exact hia
    have hle : i.val ≤ a.val := by omega
    simp only [h1, ↓reduceIte, Fin.val_castSucc, hle, ↓reduceDIte, hia]
  · have h1 : ¬ (i.castSucc : Fin (k + 3)) < a.castSucc := by
      rw [Fin.lt_def]; simp only [Fin.val_castSucc]; omega
    have hle : ¬ i.val + 1 ≤ a.val := by omega
    simp only [h1, ↓reduceIte, Fin.val_succ, hle, ↓reduceDIte, hia]
    congr 2

private lemma prismTuple_comp_succAbove_succ {X : Type u} {Y : Type v} (f g : X → Y) {k : ℕ}
    (a : Fin (k + 2)) (y : Fin (k + 2) → X) :
    prismTuple f g a y ∘ a.succ.succAbove =
      fun i : Fin (k + 2) ↦ if i.val ≤ a.val then f (y i) else g (y i) := by
  funext i
  simp only [Function.comp_apply, prismTuple, Fin.succAbove]
  by_cases hia : i.val ≤ a.val
  · have h1 : (i.castSucc : Fin (k + 3)) < a.succ := by
      rw [Fin.lt_def]; simp only [Fin.val_castSucc, Fin.val_succ]; omega
    simp only [h1, ↓reduceIte, Fin.val_castSucc, hia, ↓reduceDIte]
  · have h1 : ¬ (i.castSucc : Fin (k + 3)) < a.succ := by
      rw [Fin.lt_def]; simp only [Fin.val_castSucc, Fin.val_succ]; omega
    have hle : ¬ i.val + 1 ≤ a.val := by omega
    simp only [h1, ↓reduceIte, Fin.val_succ, hle, ↓reduceDIte, hia]
    congr 2

/-- Degree-0 prism identity: `P_0 (δ φ) = g^* φ - f^* φ`. -/
theorem rawASPrism_rawASCoboundary_zero {X : Type u} {Y : Type v} (f g : X → Y)
    (φ : (Fin 1 → Y) → ℤ) (y : Fin 1 → X) :
    rawASPrism f g 0 (rawASCoboundary 0 φ) y = φ (g ∘ y) - φ (f ∘ y) := by
  dsimp only [rawASPrism, rawASCoboundary]
  rw [Fin.sum_univ_one, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one]
  have h0 : prismTuple f g 0 y ∘ (0 : Fin 2).succAbove = g ∘ y := by
    funext i; fin_cases i; simp [prismTuple]
  have h1 : prismTuple f g 0 y ∘ (1 : Fin 2).succAbove = f ∘ y := by
    funext i; fin_cases i; simp [prismTuple]
  rw [h0, h1]
  ring

/-- General prism homotopy identity: `δ (P_k φ) + P_{k+1} (δ φ) = g^* φ - f^* φ`. -/
theorem rawASCoboundary_rawASPrism_add {X : Type u} {Y : Type v} (f g : X → Y) (k : ℕ)
    (φ : (Fin (k + 2) → Y) → ℤ) (y : Fin (k + 2) → X) :
    rawASCoboundary k (rawASPrism f g k φ) y +
      rawASPrism f g (k + 1) (rawASCoboundary (k + 1) φ) y =
      φ (g ∘ y) - φ (f ∘ y) := by
  classical
  -- Rewrite `P_{k+1} (δ φ)` by splitting each inner sum over `b : Fin (k + 3)` into four parts:
  -- `b < a`, `b = a`, `b = a + 1`, and `b > a + 1`.
  let F : Fin (k + 2) → Fin (k + 3) → ℤ := fun a b ↦
    (-1 : ℤ) ^ ((a : ℕ) + (b : ℕ)) * φ (prismTuple f g a y ∘ b.succAbove)
  have hPδ : rawASPrism f g (k + 1) (rawASCoboundary (k + 1) φ) y =
      ∑ a : Fin (k + 2), ∑ b : Fin (k + 3), F a b := by
    simp only [rawASPrism, rawASCoboundary, Finset.mul_sum, F]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [pow_add, mul_assoc]
  have hsplit : ∀ a : Fin (k + 2), ∑ b : Fin (k + 3), F a b =
      (∑ b ∈ Finset.univ.filter (fun b : Fin (k + 3) ↦ b.val < a.val), F a b) +
      F a a.castSucc + F a a.succ +
      (∑ b ∈ Finset.univ.filter (fun b : Fin (k + 3) ↦ a.val + 1 < b.val), F a b) := fun a ↦ by
    let Slt := Finset.univ.filter (fun b : Fin (k + 3) ↦ b.val < a.val)
    let Sgt := Finset.univ.filter (fun b : Fin (k + 3) ↦ a.val + 1 < b.val)
    let Sdiag : Finset (Fin (k + 3)) := {a.castSucc, a.succ}
    have hdisj1 : Disjoint Slt Sgt := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
    have hdisj2 : Disjoint (Slt ∪ Sgt) Sdiag := by
      rw [Finset.disjoint_right]
      intro b hb hmem
      rcases Finset.mem_insert.mp hb with rfl | hb2
      · rcases Finset.mem_union.mp hmem with h1 | h2
        · have := (Finset.mem_filter.mp h1).2; simp at this
        · have := (Finset.mem_filter.mp h2).2; simp at this
      · rw [Finset.mem_singleton.mp hb2] at hmem
        rcases Finset.mem_union.mp hmem with h1 | h2
        · have := (Finset.mem_filter.mp h1).2; simp at this
        · have := (Finset.mem_filter.mp h2).2; simp at this
    have huniv : Finset.univ = (Slt ∪ Sgt) ∪ Sdiag := by
      ext b; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Slt, Sgt, Sdiag,
        Finset.mem_insert, Finset.mem_singleton, true_and, true_iff]
      by_cases h1 : b.val < a.val
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : b.val = a.val
        · exact Or.inr (Or.inl (Fin.ext (by simpa using h2)))
        · by_cases h3 : b.val = a.val + 1
          · exact Or.inr (Or.inr (Fin.ext (by simpa using h3)))
          · exact Or.inl (Or.inr (by omega))
    have hne : a.castSucc ≠ a.succ := fun h ↦ by
      have := congrArg Fin.val h; simp at this
    change ∑ b ∈ Finset.univ, F a b =
      (∑ b ∈ Slt, F a b) + F a a.castSucc + F a a.succ + (∑ b ∈ Sgt, F a b)
    rw [huniv, Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_pair hne]
    ring
  -- Telescope the diagonal terms `F a a.castSucc + F a a.succ`.
  let G : ℕ → ℤ := fun m ↦ φ (fun i : Fin (k + 2) ↦ if i.val < m then f (y i) else g (y i))
  have hdiag : ∑ a : Fin (k + 2), (F a a.castSucc + F a a.succ) = φ (g ∘ y) - φ (f ∘ y) := by
    have hterm : ∀ a : Fin (k + 2),
        F a a.castSucc + F a a.succ = G a.val - G (a.val + 1) := fun a ↦ by
      simp only [F, G, Fin.val_castSucc, Fin.val_succ]
      rw [prismTuple_comp_succAbove_eq, prismTuple_comp_succAbove_succ]
      have hsign1 : (-1 : ℤ) ^ ((a : ℕ) + (a : ℕ)) = 1 := by
        rw [← two_mul, pow_mul]; norm_num
      have hsign2 : (-1 : ℤ) ^ ((a : ℕ) + ((a : ℕ) + 1)) = -1 := by
        rw [← add_assoc, pow_succ, ← two_mul, pow_mul]; norm_num
      rw [hsign1, hsign2, one_mul, neg_one_mul]
      have hcond : (fun i : Fin (k + 2) ↦ if i.val ≤ a.val then f (y i) else g (y i)) =
          (fun i : Fin (k + 2) ↦ if i.val < a.val + 1 then f (y i) else g (y i)) := by
        funext i; by_cases h : i.val ≤ a.val
        · have h' : i.val < a.val + 1 := by omega
          simp [h, h']
        · have h' : ¬ i.val < a.val + 1 := by omega
          simp [h, h']
      rw [hcond]; ring
    simp_rw [hterm]
    rw [Fin.sum_univ_eq_sum_range (fun m ↦ G m - G (m + 1)) (k + 2),
      Finset.sum_range_sub' G (k + 2)]
    have hG0 : G 0 = φ (g ∘ y) := by
      dsimp only [G]; congr 1
    have hGk : G (k + 2) = φ (f ∘ y) := by
      dsimp only [G]; congr 1; funext i; simp [i.isLt]
    rw [hG0, hGk]
  -- Rewrite `δ (P_k φ)` as the negative of the off-diagonal sums.
  let H : Fin (k + 2) → Fin (k + 1) → ℤ := fun r j ↦
    (-1 : ℤ) ^ ((r : ℕ) + (j : ℕ)) * φ (prismTuple f g j (y ∘ r.succAbove))
  have hδP : rawASCoboundary k (rawASPrism f g k φ) y =
      (∑ r : Fin (k + 2), ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) ↦ r.val ≤ j.val), H r j) +
      (∑ r : Fin (k + 2),
        ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) ↦ j.val < r.val), H r j) := by
    rw [← Finset.sum_add_distrib]
    simp only [rawASCoboundary, rawASPrism, Finset.mul_sum, H]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hpart := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : Fin (k + 1) ↦ r.val ≤ j.val)
      (fun j : Fin (k + 1) ↦ (-1 : ℤ) ^ ((r : ℕ) + (j : ℕ)) *
        φ (prismTuple f g j (y ∘ r.succAbove)))).symm
    have hrew : (∑ j : Fin (k + 1), (-1 : ℤ) ^ (r : ℕ) *
        ((-1 : ℤ) ^ (j : ℕ) * φ (prismTuple f g j (y ∘ r.succAbove)))) =
        ∑ j : Fin (k + 1), (-1 : ℤ) ^ ((r : ℕ) + (j : ℕ)) *
          φ (prismTuple f g j (y ∘ r.succAbove)) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [pow_add, mul_assoc]
    rw [hrew, hpart]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
  -- Cancel the `b < a` sum with the `r ≤ j` sum.
  have hcancel1 :
      (∑ r : Fin (k + 2), ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) ↦ r.val ≤ j.val), H r j) +
      (∑ a : Fin (k + 2), ∑ b ∈ Finset.univ.filter (fun b : Fin (k + 3) ↦ b.val < a.val), F a b) =
      0 := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    let S₁ := (Finset.univ : Finset (Fin (k + 2))).sigma
      fun r ↦ Finset.univ.filter (fun j : Fin (k + 1) ↦ r.val ≤ j.val)
    let S₂ := (Finset.univ : Finset (Fin (k + 2))).sigma
      fun a ↦ Finset.univ.filter (fun b : Fin (k + 3) ↦ b.val < a.val)
    have hbij : ∑ p ∈ S₂, F p.1 p.2 = ∑ q ∈ S₁, -H q.1 q.2 := by
      refine Finset.sum_bij (fun p hp ↦
        ⟨⟨p.2.val, by
            have := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2; omega⟩,
         ⟨p.1.val - 1, by
            have := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2; omega⟩⟩)
        (fun p hp ↦ by
          have hba := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
          exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩⟩)
        (fun p₁ hp₁ p₂ hp₂ hEq ↦ by
          have hba₁ := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₁).2).2
          have hba₂ := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₂).2).2
          have h1 : p₁.2.val = p₂.2.val := congrArg (fun x ↦ x.1.val) hEq
          have h2 : p₁.1.val - 1 = p₂.1.val - 1 := congrArg (fun x ↦ x.2.val) hEq
          cases p₁ with | mk a₁ b₁ =>
          cases p₂ with | mk a₂ b₂ =>
          dsimp only at h1 h2 hba₁ hba₂
          have ha : a₁ = a₂ := Fin.ext (by omega)
          have hb : b₁ = b₂ := Fin.ext h1
          exact Sigma.ext ha (heq_of_eq hb))
        (fun q hq ↦ by
          have hrj := (Finset.mem_filter.mp (Finset.mem_sigma.mp hq).2).2
          refine ⟨⟨⟨q.2.val + 1, by omega⟩, ⟨q.1.val, by omega⟩⟩, ?_, ?_⟩
          · exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩⟩
          · cases q; exact Sigma.ext (Fin.ext rfl) (heq_of_eq (Fin.ext (by simp))))
        (fun p hp ↦ by
          have hba := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
          simp only [F, H]
          rw [prismTuple_comp_succAbove_of_lt f g p.1 p.2 hba y]
          have hpow : (-1 : ℤ) ^ (p.1.val + p.2.val) = -((-1 : ℤ) ^ (p.2.val + (p.1.val - 1))) := by
            have hsum : p.1.val + p.2.val = (p.2.val + (p.1.val - 1)) + 1 := by omega
            rw [hsum, pow_succ]; ring
          rw [hpow]; ring)
    change (∑ q ∈ S₁, H q.1 q.2) + (∑ p ∈ S₂, F p.1 p.2) = 0
    rw [hbij, Finset.sum_neg_distrib, add_neg_cancel]
  -- Cancel the `b > a + 1` sum with the `j < r` sum.
  have hcancel2 :
      (∑ r : Fin (k + 2), ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) ↦ j.val < r.val), H r j) +
      (∑ a : Fin (k + 2),
        ∑ b ∈ Finset.univ.filter (fun b : Fin (k + 3) ↦ a.val + 1 < b.val), F a b) =
      0 := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    let S₁ := (Finset.univ : Finset (Fin (k + 2))).sigma
      fun r ↦ Finset.univ.filter (fun j : Fin (k + 1) ↦ j.val < r.val)
    let S₂ := (Finset.univ : Finset (Fin (k + 2))).sigma
      fun a ↦ Finset.univ.filter (fun b : Fin (k + 3) ↦ a.val + 1 < b.val)
    have hbij : ∑ p ∈ S₂, F p.1 p.2 = ∑ q ∈ S₁, -H q.1 q.2 := by
      refine Finset.sum_bij (fun p hp ↦
        ⟨⟨p.2.val - 1, by
            have := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2; omega⟩,
         ⟨p.1.val, by
            have := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2; omega⟩⟩)
        (fun p hp ↦ by
          have hab := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
          exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩⟩)
        (fun p₁ hp₁ p₂ hp₂ hEq ↦ by
          have hab₁ := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₁).2).2
          have hab₂ := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₂).2).2
          have h1 : p₁.2.val - 1 = p₂.2.val - 1 := congrArg (fun x ↦ x.1.val) hEq
          have h2 : p₁.1.val = p₂.1.val := congrArg (fun x ↦ x.2.val) hEq
          cases p₁ with | mk a₁ b₁ =>
          cases p₂ with | mk a₂ b₂ =>
          dsimp only at h1 h2 hab₁ hab₂
          have ha : a₁ = a₂ := Fin.ext h2
          have hb : b₁ = b₂ := Fin.ext (by omega)
          exact Sigma.ext ha (heq_of_eq hb))
        (fun q hq ↦ by
          have hjr := (Finset.mem_filter.mp (Finset.mem_sigma.mp hq).2).2
          refine ⟨⟨⟨q.2.val, by omega⟩, ⟨q.1.val + 1, by omega⟩⟩, ?_, ?_⟩
          · exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩⟩
          · cases q; exact Sigma.ext (Fin.ext (by simp)) (heq_of_eq (Fin.ext rfl)))
        (fun p hp ↦ by
          have hab := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
          simp only [F, H]
          rw [prismTuple_comp_succAbove_of_gt_succ f g p.1 p.2 hab y]
          have hpow : (-1 : ℤ) ^ (p.1.val + p.2.val) = -((-1 : ℤ) ^ ((p.2.val - 1) + p.1.val)) := by
            have hsum : p.1.val + p.2.val = ((p.2.val - 1) + p.1.val) + 1 := by omega
            rw [hsum, pow_succ]; ring
          rw [hpow]; ring)
    change (∑ q ∈ S₁, H q.1 q.2) + (∑ p ∈ S₂, F p.1 p.2) = 0
    rw [hbij, Finset.sum_neg_distrib, add_neg_cancel]
  rw [hδP, hPδ]
  simp_rw [hsplit]
  have hsum4 :
      (∑ a : Fin (k + 2),
        ((∑ b ∈ Finset.univ.filter (fun b : Fin (k + 3) ↦ b.val < a.val), F a b) +
          F a a.castSucc + F a a.succ +
          (∑ b ∈ Finset.univ.filter (fun b : Fin (k + 3) ↦ a.val + 1 < b.val), F a b))) =
      (∑ a : Fin (k + 2), ∑ b ∈ Finset.univ.filter (fun b : Fin (k + 3) ↦ b.val < a.val), F a b) +
      (∑ a : Fin (k + 2), (F a a.castSucc + F a a.succ)) +
      (∑ a : Fin (k + 2),
        ∑ b ∈ Finset.univ.filter (fun b : Fin (k + 3) ↦ a.val + 1 < b.val), F a b) := by
    simp only [Finset.sum_add_distrib]
    ring
  rw [hsum4, hdiag]
  linarith

end PrismHomotopy

section HomotopyInvariance

/-- Two continuous pair maps `f, g : (X, A) → (Y, B)` that are contiguous with respect to the
local-zero covers of `δ φ` and `φ|_B` induce the same class in `RelASCohomology X A k`. -/
private lemma relASCohomologyMap_eq_of_contiguous
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (f g : C(X, Y))
    (hf : f '' A ⊆ B) (hg : g '' A ⊆ B) (k : ℕ)
    (c : relASCocycleSubgroup Y B k) (φ : (Fin (k + 1) → Y) → ℤ) (hφ : asCochainMk φ = c.1.1)
    (hZ : ∀ x : X, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧
      ∀ y : Fin (k + 2) → Y, range y ⊆ f '' W ∪ g '' W → rawASCoboundary k φ y = 0)
    (hA : ∀ a : A, ∃ W : Set A, IsOpen W ∧ a ∈ W ∧
      ∀ y : Fin (k + 1) → Y, range y ⊆ f '' (Subtype.val '' W) ∪ g '' (Subtype.val '' W) →
        φ y = 0) :
    relASCohomologyMap f hf k (QuotientAddGroup.mk' (relASCoboundarySubgroup Y B k) c) =
      relASCohomologyMap g hg k (QuotientAddGroup.mk' (relASCoboundarySubgroup Y B k) c) := by
  rw [relASCohomologyMap_mk, relASCohomologyMap_mk]
  symm
  rw [← sub_eq_zero, ← map_sub, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
  have hdiff_eq : asCochainMap g k c.1.1 - asCochainMap f k c.1.1 =
      asCochainMk (fun x : Fin (k + 1) → X ↦ φ (g ∘ x) - φ (f ∘ x)) := by
    rw [← hφ, asCochainMap_asCochainMk, asCochainMap_asCochainMk, ← map_sub]; rfl
  cases k with
  | zero =>
    apply AddSubgroup.mem_bot.mpr
    apply Subtype.ext; apply Subtype.ext
    change asCochainMap g 0 c.1.1 - asCochainMap f 0 c.1.1 = 0
    rw [hdiff_eq, asCochainMk_eq_zero_iff, isLocallyZeroASCochain_iff_forall]
    intro x
    obtain ⟨W, hWo, hxW, hW0⟩ := hZ x
    refine ⟨W, hWo, hxW, fun y hy ↦ ?_⟩
    rw [← rawASPrism_rawASCoboundary_zero f g φ y]
    unfold rawASPrism
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [hW0 _ ((range_prismTuple_subset f g j y).trans
      (union_subset_union (image_mono hy) (image_mono hy))), mul_zero]
  | succ m =>
    rw [mem_relASCoboundarySubgroup_succ_iff]
    have hP_rel : asCochainMk (rawASPrism f g m φ) ∈ relASCochainSubgroup X A m := by
      rw [← asRestrict_eq_zero_iff_mem, asRestrict_asCochainMk, asCochainMk_eq_zero_iff,
        isLocallyZeroASCochain_iff_forall]
      intro a
      obtain ⟨W, hWo, haW, hW0⟩ := hA a
      refine ⟨W, hWo, haW, fun x hx ↦ ?_⟩
      unfold rawASPrism
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hsub : range (Subtype.val ∘ x) ⊆ Subtype.val '' W := by
        rintro _ ⟨i, rfl⟩; exact ⟨x i, hx (mem_range_self i), rfl⟩
      rw [hW0 _ ((range_prismTuple_subset f g j (Subtype.val ∘ x)).trans
        (union_subset_union (image_mono hsub) (image_mono hsub))), mul_zero]
    refine ⟨⟨asCochainMk (rawASPrism f g m φ), hP_rel⟩, Subtype.ext ?_⟩
    change asCoboundary X m (asCochainMk (rawASPrism f g m φ)) =
      asCochainMap g (m + 1) c.1.1 - asCochainMap f (m + 1) c.1.1
    rw [hdiff_eq, asCoboundary_asCochainMk]
    rw [← sub_eq_zero, ← map_sub, asCochainMk_eq_zero_iff, isLocallyZeroASCochain_iff_forall]
    intro x
    obtain ⟨W, hWo, hxW, hW0⟩ := hZ x
    refine ⟨W, hWo, hxW, fun y hy ↦ ?_⟩
    have hid := rawASCoboundary_rawASPrism_add f g m φ y
    have hP0 : rawASPrism f g (m + 1) (rawASCoboundary (m + 1) φ) y = 0 := by
      unfold rawASPrism
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [hW0 _ ((range_prismTuple_subset f g j y).trans
        (union_subset_union (image_mono hy) (image_mono hy))), mul_zero]
    change rawASCoboundary m (rawASPrism f g m φ) y - (φ (g ∘ y) - φ (f ∘ y)) = 0
    linarith

/-- **Homotopy Invariance of Relative Alexander–Spanier Cohomology**: on a compact domain `X` with
closed subset `A ⊆ X`, if `H : C(I × X, Y)` maps `I × A` into `B`, then `H(0, ·)` and `H(1, ·)`
induce the same homomorphism `RelASCohomology Y B k →+ RelASCohomology X A k`. -/
theorem relASCohomologyMap_eq_of_homotopy
    {X : Type u} {Y : Type v} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y]
    {A : Set X} (hA : IsClosed A) {B : Set Y} (H : C(I × X, Y))
    (hHA : ∀ (t : I) (x : X), x ∈ A → H (t, x) ∈ B) (k : ℕ) :
    relASCohomologyMap (A' := A) (A := B)
      ⟨fun x ↦ H (0, x), H.continuous.comp (continuous_const.prodMk continuous_id)⟩
      (by rintro _ ⟨x, hx, rfl⟩; exact hHA 0 x hx) k =
    relASCohomologyMap (A' := A) (A := B)
      ⟨fun x ↦ H (1, x), H.continuous.comp (continuous_const.prodMk continuous_id)⟩
      (by rintro _ ⟨x, hx, rfl⟩; exact hHA 1 x hx) k := by
  classical
  refine AddMonoidHom.ext fun α ↦ ?_
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective (relASCoboundarySubgroup Y B k) α
  obtain ⟨φ, hφ⟩ := QuotientAddGroup.mk'_surjective (asLocallyZeroSubgroup Y k) c.1.1
  change asCochainMk φ = c.1.1 at hφ
  have hδφ : IsLocallyZeroASCochain (k + 1) (rawASCoboundary k φ) := by
    rw [← asCochainMk_eq_zero_iff, ← asCoboundary_asCochainMk, hφ]
    exact congrArg Subtype.val c.2
  have hφB : IsLocallyZeroASCochain k (fun y : Fin (k + 1) → B ↦ φ (Subtype.val ∘ y)) := by
    rw [← asCochainMk_eq_zero_iff, ← asRestrict_asCochainMk, hφ]
    exact (asRestrict_eq_zero_iff_mem B k c.1.1).mpr c.1.2
  have _ : CompactSpace A := isCompact_iff_compactSpace.mp hA.isCompact
  -- Step 1: For each `t : I`, find `δZ(t) > 0` covering `X` for `δφ = 0`.
  have htimeZ : ∀ t : I, ∃ δt : ℝ, 0 < δt ∧ ∀ x : X, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧
      ∀ y : Fin (k + 2) → Y,
        range y ⊆ H '' ({s : I | |(s : ℝ) - (t : ℝ)| < δt} ×ˢ W) → rawASCoboundary k φ y = 0 := by
    intro t
    have hloc : ∀ x : X, ∃ (δx : ℝ) (Wx : Set X), 0 < δx ∧ IsOpen Wx ∧ x ∈ Wx ∧
        ∀ y : Fin (k + 2) → Y,
          range y ⊆ H '' ({s : I | |(s : ℝ) - (t : ℝ)| < δx} ×ˢ Wx) →
            rawASCoboundary k φ y = 0 := by
      intro x
      obtain ⟨U, hUo, htxU, hU0⟩ := isLocallyZeroASCochain_iff_forall.mp hδφ (H (t, x))
      have hpre : H ⁻¹' U ∈ 𝓝 (t, x) := (hUo.preimage H.continuous).mem_nhds htxU
      rw [nhds_prod_eq, Filter.mem_prod_iff] at hpre
      obtain ⟨S, hS, W, hW, hSW⟩ := hpre
      obtain ⟨δx, hδx, hball⟩ := Metric.mem_nhds_iff.mp hS
      obtain ⟨W', hW'sub, hW'o, hxW'⟩ := mem_nhds_iff.mp hW
      refine ⟨δx, W', hδx, hW'o, hxW', fun y hy ↦ hU0 y (hy.trans ?_)⟩
      rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
      have hsS : s ∈ S := hball (by simpa [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] using hs)
      exact hSW ⟨hsS, hW'sub hw⟩
    choose δx Wx hδx hWxo hxWx hWx0 using hloc
    obtain ⟨m, idx, hcov⟩ := exists_fin_subcover_of_compact Wx hWxo
      (eq_univ_of_forall fun x ↦ mem_iUnion.mpr ⟨x, hxWx x⟩)
    by_cases hm : m = 0
    · refine ⟨1, zero_lt_one, fun x ↦ ?_⟩
      exfalso; obtain ⟨i, _⟩ := mem_iUnion.mp (hcov ▸ mem_univ x); exact absurd i.isLt (by omega)
    · let δmin : ℝ := (Finset.univ : Finset (Fin m)).inf'
        (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hm)))
        fun i ↦ δx (idx i)
      have hδpos : 0 < δmin := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hδx (idx i)
      refine ⟨δmin, hδpos, fun x ↦ ?_⟩
      obtain ⟨i, hxi⟩ := mem_iUnion.mp (hcov ▸ mem_univ x)
      have hδle : δmin ≤ δx (idx i) := Finset.inf'_le _ (Finset.mem_univ i)
      exact ⟨Wx (idx i), hWxo _, hxi, fun y hy ↦ hWx0 (idx i) y
        (hy.trans (image_mono (prod_mono (fun s hs ↦ lt_of_lt_of_le hs hδle) Subset.rfl)))⟩
  -- Step 2: For each `t : I`, find `δA(t) > 0` covering `A` for `φ|_B = 0`.
  have htimeA : ∀ t : I, ∃ δt : ℝ, 0 < δt ∧ ∀ a : A, ∃ W : Set A, IsOpen W ∧ a ∈ W ∧
      ∀ y : Fin (k + 1) → Y,
        range y ⊆ H '' ({s : I | |(s : ℝ) - (t : ℝ)| < δt} ×ˢ (Subtype.val '' W)) → φ y = 0 := by
    intro t
    have hloc : ∀ a : A, ∃ (δa : ℝ) (Wa : Set A), 0 < δa ∧ IsOpen Wa ∧ a ∈ Wa ∧
        ∀ y : Fin (k + 1) → Y,
          range y ⊆ H '' ({s : I | |(s : ℝ) - (t : ℝ)| < δa} ×ˢ (Subtype.val '' Wa)) → φ y = 0 := by
      intro a
      obtain ⟨VB, hVBo, htaVB, hVB0⟩ :=
        isLocallyZeroASCochain_iff_forall.mp hφB ⟨H (t, a.1), hHA t a.1 a.2⟩
      obtain ⟨V, hVo, hVeq⟩ := isOpen_induced_iff.mp hVBo
      have htaV : H (t, a.1) ∈ V := by rwa [← hVeq] at htaVB
      have hpre : H ⁻¹' V ∈ 𝓝 (t, a.1) := (hVo.preimage H.continuous).mem_nhds htaV
      rw [nhds_prod_eq, Filter.mem_prod_iff] at hpre
      obtain ⟨S, hS, W, hW, hSW⟩ := hpre
      obtain ⟨δa, hδa, hball⟩ := Metric.mem_nhds_iff.mp hS
      obtain ⟨W', hW'sub, hW'o, haW'⟩ := mem_nhds_iff.mp hW
      refine ⟨δa, Subtype.val ⁻¹' W', hδa, hW'o.preimage continuous_subtype_val, haW',
        fun y hy ↦ ?_⟩
      have hyB : ∀ i, y i ∈ B := fun i ↦ by
        obtain ⟨⟨s, w⟩, ⟨_, ⟨b, _, rfl⟩⟩, hEq⟩ := hy (mem_range_self i)
        exact hEq ▸ hHA s b.1 b.2
      have hyV : ∀ i, (⟨y i, hyB i⟩ : B) ∈ VB := fun i ↦ by
        obtain ⟨⟨s, w⟩, ⟨hs, ⟨b, hb, rfl⟩⟩, hEq⟩ := hy (mem_range_self i)
        have hsS : s ∈ S :=
          hball (by simpa [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] using hs)
        rw [← hVeq]
        change y i ∈ V
        rw [← hEq]
        exact hSW ⟨hsS, hW'sub hb⟩
      exact hVB0 (fun i ↦ ⟨y i, hyB i⟩) (by rintro _ ⟨i, rfl⟩; exact hyV i)
    choose δa Wa hδa hWao haWa hWa0 using hloc
    obtain ⟨m, idx, hcov⟩ := exists_fin_subcover_of_compact Wa hWao
      (eq_univ_of_forall fun a ↦ mem_iUnion.mpr ⟨a, haWa a⟩)
    by_cases hm : m = 0
    · refine ⟨1, zero_lt_one, fun a ↦ ?_⟩
      exfalso; obtain ⟨i, _⟩ := mem_iUnion.mp (hcov ▸ mem_univ a); exact absurd i.isLt (by omega)
    · let δmin : ℝ := (Finset.univ : Finset (Fin m)).inf'
        (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hm)))
        fun i ↦ δa (idx i)
      have hδpos : 0 < δmin := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hδa (idx i)
      refine ⟨δmin, hδpos, fun a ↦ ?_⟩
      obtain ⟨i, hai⟩ := mem_iUnion.mp (hcov ▸ mem_univ a)
      have hδle : δmin ≤ δa (idx i) := Finset.inf'_le _ (Finset.mem_univ i)
      exact ⟨Wa (idx i), hWao _, hai, fun y hy ↦ hWa0 (idx i) y
        (hy.trans (image_mono (prod_mono (fun s hs ↦ lt_of_lt_of_le hs hδle) Subset.rfl)))⟩
  -- Step 3: Compactness of `I` yields a uniform mesh `1 / N`.
  choose δZ hδZpos hδZ using htimeZ
  choose δA hδApos hδA using htimeA
  let δI : I → ℝ := fun t ↦ min (δZ t) (δA t)
  have hδIpos : ∀ t : I, 0 < δI t := fun t ↦ lt_min (hδZpos t) (hδApos t)
  let BallI : I → Set I := fun t ↦ {s : I | |(s : ℝ) - (t : ℝ)| < δI t / 2}
  have hBallIo : ∀ t : I, IsOpen (BallI t) := fun t ↦
    isOpen_lt ((continuous_subtype_val.sub continuous_const).abs) continuous_const
  obtain ⟨mI, idxI, hcovI⟩ := exists_fin_subcover_of_compact BallI hBallIo
    (eq_univ_of_forall fun t ↦ mem_iUnion.mpr ⟨t, by simp [BallI, hδIpos t]⟩)
  have hmI_pos : 0 < mI := by
    by_contra h0
    obtain ⟨i, _⟩ := mem_iUnion.mp (hcovI ▸ mem_univ (0 : I))
    have := i.isLt; omega
  let ε : ℝ := (Finset.univ : Finset (Fin mI)).inf'
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hmI_pos))
    fun i ↦ δI (idxI i) / 2
  have hεpos : 0 < ε := (Finset.lt_inf'_iff _).mpr fun i _ ↦ half_pos (hδIpos (idxI i))
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  have hNpos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    subst hN0; simp at hN; linarith [div_pos zero_lt_one hεpos]
  have hinv_lt : (1 : ℝ) / (N : ℝ) < ε := by
    have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
    rw [div_lt_iff₀ hNR]
    have := (div_lt_iff₀ hεpos).mp hN
    linarith
  -- Step 4: Step along `t_r = r / N` from `r = 0` to `r = N`.
  let tPt : Fin (N + 1) → I := fun r ↦
    ⟨(r : ℝ) / (N : ℝ), div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      (div_le_one (Nat.cast_pos.mpr hNpos)).mpr (by exact_mod_cast Nat.le_of_lt_succ r.isLt)⟩
  let Ht (r : Fin (N + 1)) : C(X, Y) :=
    ⟨fun x ↦ H (tPt r, x), H.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hHtA : ∀ r : Fin (N + 1), Ht r '' A ⊆ B := by
    rintro r _ ⟨x, hx, rfl⟩; exact hHA (tPt r) x hx
  have hstep_eq : ∀ r : Fin N,
      relASCohomologyMap (Ht r.castSucc) (hHtA r.castSucc) k
        (QuotientAddGroup.mk' (relASCoboundarySubgroup Y B k) c) =
      relASCohomologyMap (Ht r.succ) (hHtA r.succ) k
        (QuotientAddGroup.mk' (relASCoboundarySubgroup Y B k) c) := fun r ↦ by
    obtain ⟨q, hq⟩ := mem_iUnion.mp (hcovI ▸ mem_univ (tPt r.castSucc))
    let t₀ := idxI q
    have hεle : ε ≤ δI t₀ / 2 := Finset.inf'_le _ (Finset.mem_univ q)
    have ht1 : |(tPt r.castSucc : ℝ) - (t₀ : ℝ)| < δI t₀ := by
      have hq' : |(tPt r.castSucc : ℝ) - (t₀ : ℝ)| < δI t₀ / 2 := hq
      linarith [hδIpos t₀]
    have ht2 : |(tPt r.succ : ℝ) - (t₀ : ℝ)| < δI t₀ := by
      have hq' : |(tPt r.castSucc : ℝ) - (t₀ : ℝ)| < δI t₀ / 2 := hq
      have hdiff : |(tPt r.succ : ℝ) - (tPt r.castSucc : ℝ)| = 1 / (N : ℝ) := by
        simp only [tPt, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
        rw [add_div, add_sub_cancel_left, abs_of_pos (div_pos zero_lt_one (Nat.cast_pos.mpr hNpos))]
      have htri := abs_sub_le (tPt r.succ : ℝ) (tPt r.castSucc : ℝ) (t₀ : ℝ)
      linarith
    refine relASCohomologyMap_eq_of_contiguous (Ht r.castSucc) (Ht r.succ)
      (hHtA r.castSucc) (hHtA r.succ) k c φ hφ (fun x ↦ ?_) (fun a ↦ ?_)
    · obtain ⟨W, hWo, hxW, hW0⟩ := hδZ t₀ x
      refine ⟨W, hWo, hxW, fun y hy ↦ hW0 y (hy.trans ?_)⟩
      rintro _ (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
      · exact ⟨(tPt r.castSucc, w), ⟨lt_of_lt_of_le ht1 (min_le_left _ _), hw⟩, rfl⟩
      · exact ⟨(tPt r.succ, w), ⟨lt_of_lt_of_le ht2 (min_le_left _ _), hw⟩, rfl⟩
    · obtain ⟨W, hWo, haW, hW0⟩ := hδA t₀ a
      refine ⟨W, hWo, haW, fun y hy ↦ hW0 y (hy.trans ?_)⟩
      rintro _ (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
      · exact ⟨(tPt r.castSucc, w), ⟨lt_of_lt_of_le ht1 (min_le_right _ _), hw⟩, rfl⟩
      · exact ⟨(tPt r.succ, w), ⟨lt_of_lt_of_le ht2 (min_le_right _ _), hw⟩, rfl⟩
  have hind : ∀ m : ℕ, (hm : m ≤ N) →
      relASCohomologyMap (Ht 0) (hHtA 0) k
        (QuotientAddGroup.mk' (relASCoboundarySubgroup Y B k) c) =
      relASCohomologyMap (Ht ⟨m, by omega⟩) (hHtA ⟨m, by omega⟩) k
        (QuotientAddGroup.mk' (relASCoboundarySubgroup Y B k) c) := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      exact (ih (by omega)).trans (hstep_eq ⟨m, by omega⟩)
  have h0_eq : Ht 0 =
      ⟨fun x ↦ H (0, x), H.continuous.comp (continuous_const.prodMk continuous_id)⟩ := by
    apply ContinuousMap.ext; intro x
    change H (tPt 0, x) = H (0, x)
    congr 2; apply Subtype.ext; simp [tPt]
  have hN_eq : Ht ⟨N, Nat.lt_succ_self N⟩ =
      ⟨fun x ↦ H (1, x), H.continuous.comp (continuous_const.prodMk continuous_id)⟩ := by
    apply ContinuousMap.ext; intro x
    change H (tPt ⟨N, Nat.lt_succ_self N⟩, x) = H (1, x)
    congr 2; apply Subtype.ext; simp [tPt, ne_of_gt hNpos]
  have hmap_eq : ∀ (f₁ f₂ : C(X, Y)) (hf₁ : f₁ '' A ⊆ B) (hf₂ : f₂ '' A ⊆ B),
      f₁ = f₂ → relASCohomologyMap f₁ hf₁ k = relASCohomologyMap f₂ hf₂ k := by
    rintro f _ _ _ rfl; rfl
  have hfinal := hind N le_rfl
  rw [hmap_eq _ _ _ (hHtA 0) h0_eq.symm, hmap_eq _ _ _ (hHtA ⟨N, Nat.lt_succ_self N⟩) hN_eq.symm]
  exact hfinal

/-- For a compact space `Y` with a continuous contraction `H : I × Y → Y` to a point `y₀`,
all reduced Alexander–Spanier cohomology groups `ReducedASCohomology Y k` are subsingletons. -/
theorem subsingleton_reducedASCohomology_of_contractibleSpace
    {Y : Type u} [TopologicalSpace Y] [CompactSpace Y] [ContractibleSpace Y] (k : ℕ) :
    Subsingleton (ReducedASCohomology Y k) := by
  obtain ⟨y₀, ⟨H⟩⟩ := id_nullhomotopic Y
  let Hc : C(I × Y, Y) := H.toContinuousMap
  -- Use `RelASCohomology Y ∅ k` via the homotopy `H`!
  have hhom := relASCohomologyMap_eq_of_homotopy (A := (∅ : Set Y)) (B := (∅ : Set Y))
    isClosed_empty Hc (fun _ _ hx ↦ hx.elim) k
  have h0eq : (⟨fun x ↦ Hc (0, x), Hc.continuous.comp (continuous_const.prodMk continuous_id)⟩ :
      C(Y, Y)) = ContinuousMap.id Y := by
    apply ContinuousMap.ext; intro y; exact H.map_zero_left y
  have h1eq : (⟨fun x ↦ Hc (1, x), Hc.continuous.comp (continuous_const.prodMk continuous_id)⟩ :
      C(Y, Y)) = ContinuousMap.const Y y₀ := by
    apply ContinuousMap.ext; intro y; exact H.map_one_left y
  -- Any cocycle `z` in `ASCohomology Y k` is cohomologous to `(const y₀)^* z`, which is a
  -- constant cocycle (`0` for `k ≥ 1`, and in the augmentation image for `k = 0`).
  refine ⟨fun a b ↦ ?_⟩
  rw [← sub_eq_zero]
  obtain ⟨u, hu⟩ := toReducedASCohomology_surjective (Z := Y) k (a - b)
  rw [← hu]
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk'_surjective (asCoboundarySubgroup Y k) u
  -- Lift `z` into `relASCocycleSubgroup Y ∅ k` (trivial since `∅` is empty).
  have hmem0 : ∀ c : ASCochain Y k, c ∈ relASCochainSubgroup Y ∅ k := fun c ↦ by
    rw [← asRestrict_eq_zero_iff_mem]
    obtain ⟨ψ, rfl⟩ := QuotientAddGroup.mk'_surjective (asLocallyZeroSubgroup Y k) c
    change asRestrict Y ∅ k (asCochainMk ψ) = 0
    rw [asRestrict_asCochainMk, asCochainMk_eq_zero_iff, isLocallyZeroASCochain_iff_forall]
    intro x; exact x.2.elim
  let zRel : relASCocycleSubgroup Y ∅ k :=
    ⟨⟨z.1, hmem0 z.1⟩, by rw [mem_relASCocycleSubgroup_iff]; exact Subtype.ext z.2⟩
  have hEqRel :=
    congrArg (fun f ↦ f (QuotientAddGroup.mk' (relASCoboundarySubgroup Y ∅ k) zRel)) hhom
  have h0eval : relASCohomologyMap (A' := ∅) (A := ∅)
      ⟨fun x ↦ Hc (0, x), Hc.continuous.comp (continuous_const.prodMk continuous_id)⟩
      (by rintro _ ⟨_, hx, _⟩; exact hx.elim) k
      (QuotientAddGroup.mk' (relASCoboundarySubgroup Y ∅ k) zRel) =
      QuotientAddGroup.mk' (relASCoboundarySubgroup Y ∅ k) zRel := by
    refine (relASCohomologyMap_mk _ _ k zRel).trans ?_
    apply congrArg (QuotientAddGroup.mk' (relASCoboundarySubgroup Y ∅ k))
    apply Subtype.ext; apply Subtype.ext
    change asCochainMap _ k z.1 = z.1
    rw [h0eq, asCochainMap_id]; rfl
  have h1eval : relASCohomologyMap (A' := ∅) (A := ∅)
      ⟨fun x ↦ Hc (1, x), Hc.continuous.comp (continuous_const.prodMk continuous_id)⟩
      (by rintro _ ⟨_, hx, _⟩; exact hx.elim) k
      (QuotientAddGroup.mk' (relASCoboundarySubgroup Y ∅ k) zRel) =
      QuotientAddGroup.mk' (relASCoboundarySubgroup Y ∅ k)
        ⟨⟨asCochainMap (ContinuousMap.const Y y₀) k z.1, hmem0 _⟩, by
          rw [mem_relASCocycleSubgroup_iff]; ext1
          change asCoboundary Y k (asCochainMap (ContinuousMap.const Y y₀) k z.1) = 0
          rw [asCoboundary_asCochainMap, show asCoboundary Y k z.1 = 0 from z.2, map_zero]⟩ := by
    refine (relASCohomologyMap_mk _ _ k zRel).trans ?_
    apply congrArg (QuotientAddGroup.mk' (relASCoboundarySubgroup Y ∅ k))
    apply Subtype.ext; apply Subtype.ext
    change asCochainMap _ k z.1 = asCochainMap (ContinuousMap.const Y y₀) k z.1
    rw [h1eq]
  rw [h0eval, h1eval, ← sub_eq_zero, ← map_sub, QuotientAddGroup.mk'_apply,
    QuotientAddGroup.eq_zero_iff] at hEqRel
  obtain ⟨ψ, hψ⟩ := QuotientAddGroup.mk'_surjective (asLocallyZeroSubgroup Y k) z.1
  change asCochainMk ψ = z.1 at hψ
  cases k with
  | zero =>
    replace hEqRel := AddSubgroup.mem_bot.mp hEqRel
    have hz_eq : z.1 = asCochainMk (constRawASCochain Y (ψ (fun _ ↦ y₀))) := by
      have hsub0 : z.1 - asCochainMap (ContinuousMap.const Y y₀) 0 z.1 = 0 :=
        congrArg Subtype.val (congrArg Subtype.val hEqRel)
      have hEq1 : z.1 = asCochainMap (ContinuousMap.const Y y₀) 0 z.1 := sub_eq_zero.mp hsub0
      rw [hEq1, ← hψ, asCochainMap_asCochainMk]
      rfl
    rw [toReducedASCohomology_zero_eq_zero_iff]
    refine ⟨ψ (fun _ ↦ y₀), ?_⟩
    rw [asCohomologyZeroAug_apply]
    apply congrArg (QuotientAddGroup.mk' (asCoboundarySubgroup Y 0))
    exact Subtype.ext hz_eq.symm
  | succ m =>
    rw [mem_relASCoboundarySubgroup_succ_iff] at hEqRel
    obtain ⟨b, hb⟩ := hEqRel
    have hconst0 : asCochainMap (ContinuousMap.const Y y₀) (m + 1) z.1 =
        asCoboundary Y m (asCochainMk (fun _ : Fin (m + 1) → Y ↦
          if Even m then (0 : ℤ) else ψ (fun _ ↦ y₀))) := by
      have hδ0 : rawASCoboundary (m + 1) ψ (fun _ ↦ y₀) = 0 := by
        have hloc : IsLocallyZeroASCochain (m + 2) (rawASCoboundary (m + 1) ψ) := by
          rw [← asCochainMk_eq_zero_iff, ← asCoboundary_asCochainMk, hψ]
          exact z.2
        obtain ⟨V, _, hy₀V, hV0⟩ := isLocallyZeroASCochain_iff_forall.mp hloc y₀
        exact hV0 (fun _ ↦ y₀) (by rintro _ ⟨_, rfl⟩; exact hy₀V)
      have halt : ∀ n : ℕ, (∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ)) = if Even n then 1 else 0 := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last]
          rw [ih]
          by_cases hn : Even n
          · have hnot : ¬ Even (n + 1) := by simpa [Nat.even_add_one] using hn
            obtain ⟨r, rfl⟩ := hn
            have hpow : (-1 : ℤ) ^ (r + r + 1) = -1 := by
              rw [pow_succ, ← two_mul, pow_mul]; norm_num
            simp [hnot, hpow]
          · have hev : Even (n + 1) := by simpa [Nat.even_add_one] using hn
            obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.mp hn
            have hpow : (-1 : ℤ) ^ (n + 1) = 1 := by
              rw [hr, show 2 * r + 1 + 1 = 2 * (r + 1) by omega, pow_mul]; norm_num
            simp [hn, hev, hpow]
      rw [← hψ, asCochainMap_asCochainMk, asCoboundary_asCochainMk]
      congr 1; funext x
      simp only [rawASCoboundary]
      have hsum : (∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) *
          (if Even m then (0 : ℤ) else ψ (fun _ ↦ y₀))) =
          (∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ)) *
            (if Even m then (0 : ℤ) else ψ (fun _ ↦ y₀)) := by
        rw [Finset.sum_mul]
      rw [hsum, halt (m + 1)]
      by_cases hm : Even m
      · have hodd : ¬ Even (m + 1) := by simpa [Nat.even_add_one] using hm
        have hev2 : Even (m + 2) := by
          obtain ⟨r, rfl⟩ := hm; exact ⟨r + 1, by omega⟩
        simp only [rawASCoboundary] at hδ0
        have hδ0' : (∑ i : Fin (m + 3), (-1 : ℤ) ^ (i : ℕ)) * ψ (fun _ ↦ y₀) = 0 := by
          rw [Finset.sum_mul]; exact hδ0
        rw [halt (m + 2)] at hδ0'
        simp only [hm, hodd, hev2, ↓reduceIte, one_mul, zero_mul, ContinuousMap.coe_const,
          Function.const_comp] at hδ0' ⊢
        exact hδ0'
      · have hev1 : Even (m + 1) := by simpa [Nat.even_add_one] using hm
        simp [hm, hev1]; rfl
    change QuotientAddGroup.mk' (asCoboundarySubgroup Y (m + 1)) z = 0
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff, mem_asCoboundarySubgroup_succ_iff]
    refine ⟨b.1 + asCochainMk (fun _ : Fin (m + 1) → Y ↦
        if Even m then (0 : ℤ) else ψ (fun _ ↦ y₀)), ?_⟩
    have hb' : asCoboundary Y m b.1 = z.1 - asCochainMap (ContinuousMap.const Y y₀) (m + 1) z.1 :=
      congrArg Subtype.val hb
    rw [map_add, hb', ← hconst0, sub_add_cancel]

end HomotopyInvariance


end PaperLib
