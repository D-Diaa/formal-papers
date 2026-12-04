module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Tactic.Linarith

/-!
# Five-Chain-Free Subsets and the Four-Path LGV Determinant

Develops the diagonal cardinality bounds for five-chain-free subsets of upper-triangular pairs
and proves the prefix-swapping Lindström–Gessel–Viennot determinant identity for non-intersecting
$4$-tuples of binomial lattice paths:

1. **Five-chain-free sets (`IsFiveChainFree`)**: upper bounds `card_le_of_isFiveChainFree`
   ($|S| \le 4n - 6$) and `card_le_of_isFiveChainFree_notMem_corner` ($|S| \le 4n - 7$ when
   omitting the corner $(0, n - 1)$).
2. **Non-intersecting $4$-paths (`NonIntFourPaths`, `lgv_four_paths`)**: expressing the count of
   non-intersecting $4$-tuples of binomial lattice paths from $(0, 1, 2, 3)$ to
   $y_0 < y_1 < y_2 < y_3$ as the $4 \times 4$ determinant $\det(\binom{r}{y_i - j})$.

## Main declarations

* `AlgebraicGeometry.IsFiveChainFree`, `AlgebraicGeometry.isFiveChainFree_iff`,
  `AlgebraicGeometry.instDecidableIsFiveChainFree`,
  `AlgebraicGeometry.card_le_of_isFiveChainFree`,
  `AlgebraicGeometry.card_le_of_isFiveChainFree_notMem_corner`,
  `AlgebraicGeometry.NonIntFourPaths`, `AlgebraicGeometry.lgv_four_paths`.
-/

@[expose] public section

namespace AlgebraicGeometry

open Finset

/-! ### 1. Five-chain-free subsets and diagonal cardinality bounds -/

/-- A subset $S$ of upper-triangular pairs $\{(i, j) \mid i \le j\}$ in $\mathrm{Fin}\, n$ is
**five-chain-free** if it contains no $5$ elements $(a_k, b_k)$ with strictly increasing first
coordinates $a_0 < \dots < a_4$ and strictly increasing second coordinates $b_0 < \dots < b_4$. -/
def IsFiveChainFree {n : ℕ} (S : Finset {p : Fin n × Fin n // p.1 ≤ p.2}) : Prop :=
  ¬∃ (a b : Fin 5 → Fin n), StrictMono a ∧ StrictMono b ∧
    ∃ (hab : ∀ k, a k ≤ b k), ∀ k, (⟨(a k, b k), hab k⟩ : {p : Fin n × Fin n // p.1 ≤ p.2}) ∈ S

@[simp]
theorem isFiveChainFree_iff {n : ℕ} (S : Finset {p : Fin n × Fin n // p.1 ≤ p.2}) :
    IsFiveChainFree S ↔
      ¬∃ (a b : Fin 5 → Fin n), StrictMono a ∧ StrictMono b ∧
        ∃ (hab : ∀ k, a k ≤ b k),
          ∀ k, (⟨(a k, b k), hab k⟩ : {p : Fin n × Fin n // p.1 ≤ p.2}) ∈ S := Iff.rfl

instance instDecidableIsFiveChainFree {n : ℕ}
    (S : Finset {p : Fin n × Fin n // p.1 ≤ p.2}) : Decidable (IsFiveChainFree S) :=
  decidable_of_iff
    (¬∃ (a b : Fin 5 → Fin n), (∀ i j : Fin 5, i < j → a i < a j) ∧
      (∀ i j : Fin 5, i < j → b i < b j) ∧
      ∀ k : Fin 5, if hab : a k ≤ b k then
        (⟨(a k, b k), hab⟩ : {p : Fin n × Fin n // p.1 ≤ p.2}) ∈ S else False)
    (by
      rw [isFiveChainFree_iff]
      refine not_congr ⟨?_, ?_⟩
      · rintro ⟨a, b, ha, hb, hmem⟩
        have hab : ∀ k, a k ≤ b k := fun k ↦ by
          by_cases h : a k ≤ b k
          · exact h
          · have := hmem k; simp only [h, ↓reduceDIte] at this
        refine ⟨a, b, fun i j hij ↦ ha i j hij, fun i j hij ↦ hb i j hij, hab, fun k ↦ ?_⟩
        have := hmem k; simp only [hab k, ↓reduceDIte] at this; exact this
      · rintro ⟨a, b, ha, hb, hab, hmem⟩
        exact ⟨a, b, fun i j hij ↦ ha hij, fun i j hij ↦ hb hij,
          fun k ↦ by simp only [hab k, ↓reduceDIte]; exact hmem k⟩)

/-- The `c`-th upper diagonal of upper-triangular pairs in `Fin n`, consisting of pairs `(i, j)`
with `j - i = c`. -/
def symDiag {n : ℕ} (c : ℕ) : Finset {p : Fin n × Fin n // p.1 ≤ p.2} :=
  Finset.univ.filter fun p ↦ p.1.2.1 - p.1.1.1 = c

/-- The `c`-th upper diagonal of `Fin n` (`c < n`) has cardinality `n - c`. -/
theorem card_symDiag {n : ℕ} (c : ℕ) (hc : c < n) :
    (symDiag (n := n) c).card = n - c := by
  have hbij : (symDiag (n := n) c).card = (Finset.range (n - c)).card := by
    refine Finset.card_bij (fun p _ ↦ p.1.1.1) ?_ ?_ ?_
    · intro p hp
      simp only [symDiag, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hle : p.1.1.1 ≤ p.1.2.1 := p.2
      have hlt : p.1.2.1 < n := p.1.2.2
      exact Finset.mem_range.mpr (by omega)
    · intro p₁ hp₁ p₂ hp₂ h
      simp only [symDiag, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      have hle₁ : p₁.1.1.1 ≤ p₁.1.2.1 := p₁.2
      have hle₂ : p₂.1.1.1 ≤ p₂.1.2.1 := p₂.2
      ext : 1
      exact Prod.ext (Fin.ext h) (Fin.ext (by omega))
    · intro i hi
      have hi' : i < n - c := Finset.mem_range.mp hi
      refine ⟨⟨(⟨i, by omega⟩, ⟨i + c, by omega⟩), by simp [Fin.le_def]⟩, ?_, rfl⟩
      simp [symDiag]
  rw [hbij, Finset.card_range]

/-- A five-chain-free subset meets every upper diagonal in at most `4` elements. -/
theorem card_inter_symDiag_le_four {n : ℕ}
    {S : Finset {p : Fin n × Fin n // p.1 ≤ p.2}} (hS : IsFiveChainFree S) (c : ℕ) :
    (S ∩ symDiag c).card ≤ 4 := by
  by_contra hgt
  push Not at hgt
  let img := (S ∩ symDiag c).image (fun p ↦ p.1.1)
  have hinj : Set.InjOn (fun p : {p : Fin n × Fin n // p.1 ≤ p.2} ↦ p.1.1)
      ((S ∩ symDiag c : Finset _) : Set _) := by
    intro p₁ hp₁ p₂ hp₂ h
    dsimp only at h
    simp only [Finset.mem_coe, Finset.mem_inter, symDiag, Finset.mem_filter,
      Finset.mem_univ, true_and] at hp₁ hp₂
    have hle₁ : p₁.1.1.1 ≤ p₁.1.2.1 := p₁.2
    have hle₂ : p₂.1.1.1 ≤ p₂.1.2.1 := p₂.2
    ext : 1
    exact Prod.ext h (Fin.ext (by have := congrArg Fin.val h; omega))
  have hcard : 5 ≤ img.card := by
    rw [Finset.card_image_of_injOn hinj]; omega
  let e : Fin img.card ≃o img := img.orderIsoOfFin rfl
  let a : Fin 5 → Fin n := fun k ↦ (e ⟨k.1, by omega⟩).1
  have ha_mem : ∀ k : Fin 5, ∃ p ∈ S ∩ symDiag c, p.1.1 = a k := fun k ↦ by
    obtain ⟨p, hp, hpa⟩ := Finset.mem_image.mp (e ⟨k.1, by omega⟩).2
    exact ⟨p, hp, hpa⟩
  have ha_lt : ∀ k : Fin 5, (a k).1 + c < n := fun k ↦ by
    obtain ⟨p, hp, hpa⟩ := ha_mem k
    simp only [Finset.mem_inter, symDiag, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hle : p.1.1.1 ≤ p.1.2.1 := p.2
    have hlt : p.1.2.1 < n := p.1.2.2
    rw [← hpa]; omega
  let b : Fin 5 → Fin n := fun k ↦ ⟨(a k).1 + c, ha_lt k⟩
  apply hS
  refine ⟨a, b, fun i j hij ↦ e.strictMono (by exact hij),
    fun i j hij ↦ ?_, fun k ↦ by simp [b, Fin.le_def], fun k ↦ ?_⟩
  · have hlt : a i < a j := e.strictMono (by exact hij)
    exact Fin.lt_def.mpr (Nat.add_lt_add_right (Fin.lt_def.mp hlt) c)
  · obtain ⟨p, hp, hpa⟩ := ha_mem k
    simp only [Finset.mem_inter, symDiag, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hle : p.1.1.1 ≤ p.1.2.1 := p.2
    have hpeq : (⟨(a k, b k), by simp [b, Fin.le_def]⟩ : {p : Fin n × Fin n // p.1 ≤ p.2}) = p := by
      ext : 1
      refine Prod.ext hpa.symm (Fin.ext ?_)
      simp only [b]; rw [← hpa]; omega
    rw [hpeq]; exact hp.1

/-- Decomposition of the cardinality of a subset `S` of upper-triangular pairs along diagonals. -/
theorem card_eq_sum_symDiag {n : ℕ} (S : Finset {p : Fin n × Fin n // p.1 ≤ p.2}) :
    S.card = ∑ c ∈ Finset.range n, (S ∩ symDiag c).card := by
  rw [← Finset.card_biUnion]
  · congr 1; ext p
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_inter, symDiag,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hp
      have hlt : p.1.2.1 < n := p.1.2.2
      exact ⟨p.1.2.1 - p.1.1.1, by omega, hp, rfl⟩
    · rintro ⟨_, _, hp, _⟩; exact hp
  · intro c₁ _ c₂ _ hne
    change Disjoint (S ∩ symDiag c₁) (S ∩ symDiag c₂)
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [Finset.mem_inter, symDiag, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    exact hne (hp₁.2.symm.trans hp₂.2)

/-- Sum of `min 4 (n - c)` over `c < n` equals `4 * n - 6` for `n ≥ 4`. -/
theorem sum_min_four_sub (n : ℕ) (hn : 4 ≤ n) :
    (∑ c ∈ Finset.range n, min 4 (n - c)) = 4 * n - 6 := by
  have hsplit : Finset.range n = Finset.range (n - 3) ∪ {n - 3, n - 2, n - 1} := by
    ext c; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_insert,
      Finset.mem_singleton]; omega
  rw [hsplit, Finset.sum_union]
  · have h1 : ∑ c ∈ Finset.range (n - 3), min 4 (n - c) = 4 * (n - 3) := by
      have hcongr : ∑ c ∈ Finset.range (n - 3), min 4 (n - c) =
          ∑ _c ∈ Finset.range (n - 3), 4 :=
        Finset.sum_congr rfl fun c hc ↦ by
          have hc' := Finset.mem_range.mp hc; omega
      rw [hcongr, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
    have h2 : ∑ c ∈ ({n - 3, n - 2, n - 1} : Finset ℕ), min 4 (n - c) = 6 := by
      rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
        Finset.sum_singleton]
      omega
    rw [h1, h2]; omega
  · rw [Finset.disjoint_right]
    intro c hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    simp only [Finset.mem_range]; omega

/-- Every strict diagonal $5$-chain-free subset of upper-triangular pairs in $\mathrm{Fin}\, n$
($n \ge 4$) has cardinality at most $4n - 6$. -/
theorem card_le_of_isFiveChainFree {n : ℕ} (hn : 4 ≤ n)
    {S : Finset {p : Fin n × Fin n // p.1 ≤ p.2}} (hS : IsFiveChainFree S) :
    S.card ≤ 4 * n - 6 := by
  rw [card_eq_sum_symDiag, ← sum_min_four_sub n hn]
  refine Finset.sum_le_sum fun c hc ↦ ?_
  have hc' := Finset.mem_range.mp hc
  exact le_min (card_inter_symDiag_le_four hS c)
    ((Finset.card_le_card Finset.inter_subset_right).trans (card_symDiag c hc').le)

/-- Every strict diagonal $5$-chain-free subset omitting the top-right corner $(0, n - 1)$
($n \ge 4$) has cardinality at most $4n - 7$. -/
theorem card_le_of_isFiveChainFree_notMem_corner {n : ℕ} (hn : 4 ≤ n)
    {S : Finset {p : Fin n × Fin n // p.1 ≤ p.2}} (hS : IsFiveChainFree S)
    (hc : (⟨(⟨0, by omega⟩, ⟨n - 1, by omega⟩), by simp [Fin.le_def]⟩ :
      {p : Fin n × Fin n // p.1 ≤ p.2}) ∉ S) :
    S.card ≤ 4 * n - 7 := by
  have hlast : (S ∩ symDiag (n - 1)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro p hp
    simp only [Finset.mem_inter, symDiag, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hlt : p.1.2.1 < n := p.1.2.2
    have hle : p.1.1.1 ≤ p.1.2.1 := p.2
    have hpeq : p = ⟨(⟨0, by omega⟩, ⟨n - 1, by omega⟩), by simp [Fin.le_def]⟩ := by
      apply Subtype.ext
      apply Prod.ext
      · exact Fin.ext (by change p.1.1.1 = 0; omega)
      · exact Fin.ext (by change p.1.2.1 = n - 1; omega)
    exact hc (hpeq ▸ hp.1)
  have hsplit : Finset.range n = insert (n - 1) (Finset.range (n - 1)) := by
    ext c; simp only [Finset.mem_range, Finset.mem_insert]; omega
  rw [card_eq_sum_symDiag, hsplit, Finset.sum_insert (by simp), hlast, zero_add]
  have hsum : (∑ c ∈ Finset.range (n - 1), min 4 (n - c)) = 4 * n - 7 := by
    have hfull := sum_min_four_sub n hn
    rw [hsplit, Finset.sum_insert (by simp)] at hfull
    have h1 : min 4 (n - (n - 1)) = 1 := by omega
    omega
  rw [← hsum]
  refine Finset.sum_le_sum fun c hcm ↦ ?_
  have hc' : c < n := by have := Finset.mem_range.mp hcm; omega
  exact le_min (card_inter_symDiag_le_four hS c)
    ((Finset.card_le_card Finset.inter_subset_right).trans (card_symDiag c hc').le)

/-! ### 2. Non-intersecting $4$-paths and prefix-swapping LGV involution -/

/-- Position at time `t` of a binomial lattice path starting at `x` with step sequence `s`. -/
def pathPos (r : ℕ) (x : ℕ) (s : Fin r → Bool) (t : Fin (r + 1)) : ℕ :=
  x + (Finset.univ.filter fun u : Fin r ↦ u.1 < t.1 ∧ s u = true).card

/-- Initial position of `pathPos` at time `0`. -/
theorem pathPos_zero (r x : ℕ) (s : Fin r → Bool) : pathPos r x s 0 = x := by
  simp [pathPos]

/-- One-step recurrence for `pathPos`. -/
theorem pathPos_succ (r x : ℕ) (s : Fin r → Bool) (t : Fin r) :
    pathPos r x s t.succ = pathPos r x s t.castSucc + if s t = true then 1 else 0 := by
  simp only [pathPos, Fin.val_succ, Fin.val_castSucc]
  by_cases hst : s t = true
  · have hset : (Finset.univ.filter fun u : Fin r ↦ u.1 < t.1 + 1 ∧ s u = true) =
        insert t (Finset.univ.filter fun u : Fin r ↦ u.1 < t.1 ∧ s u = true) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨hu, hsu⟩
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hu) with hlt | heq
        · exact Or.inr ⟨hlt, hsu⟩
        · exact Or.inl (Fin.ext heq)
      · rintro (rfl | ⟨hlt, hsu⟩)
        · exact ⟨Nat.lt_succ_self _, hst⟩
        · exact ⟨Nat.lt_succ_of_lt hlt, hsu⟩
    simp only [hst, ↓reduceIte]
    rw [hset, Finset.card_insert_of_notMem (by simp)]
    omega
  · have hset : (Finset.univ.filter fun u : Fin r ↦ u.1 < t.1 + 1 ∧ s u = true) =
        Finset.univ.filter fun u : Fin r ↦ u.1 < t.1 ∧ s u = true := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hu, hsu⟩
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hu) with hlt | heq
        · exact ⟨hlt, hsu⟩
        · exact absurd (by rwa [Fin.ext heq] at hsu) hst
      · rintro ⟨hlt, hsu⟩; exact ⟨Nat.lt_succ_of_lt hlt, hsu⟩
    rw [hset]
    simp [hst]

private theorem card_paths_eq_choose (r x y : ℕ) :
    (Finset.univ.filter fun s : Fin r → Bool ↦ pathPos r x s (Fin.last r) = y).card =
      if x ≤ y then Nat.choose r (y - x) else 0 := by
  have hlast (s : Fin r → Bool) :
      pathPos r x s (Fin.last r) = x + (Finset.univ.filter fun u : Fin r ↦ s u = true).card := by
    simp only [pathPos, Fin.val_last]
    congr 2; ext u; simp
  simp_rw [hlast]
  split_ifs with hxy
  · have hbij : (Finset.univ.filter fun s : Fin r → Bool ↦
          x + (Finset.univ.filter fun u : Fin r ↦ s u = true).card = y).card =
        (Finset.powersetCard (y - x) (Finset.univ : Finset (Fin r))).card := by
      refine Finset.card_bij (fun s _ ↦ Finset.univ.filter fun u : Fin r ↦ s u = true) ?_ ?_ ?_
      · intro s hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
        rw [Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _, by omega⟩
      · intro s₁ _ s₂ _ h
        ext u
        have hu := Finset.ext_iff.mp h u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        cases hs1 : s₁ u <;> cases hs2 : s₂ u <;> simp_all
      · intro A hA
        rw [Finset.mem_powersetCard] at hA
        refine ⟨fun u ↦ decide (u ∈ A), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
          have hfa : (Finset.univ.filter fun u : Fin r ↦ u ∈ A) = A := by ext u; simp
          rw [hfa, hA.2]; omega
        · ext u; simp
    rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    omega

/-- Non-intersecting `4`-tuples of binomial lattice paths of length `r` from `(0, 1, 2, 3)` to
`y`. -/
def NonIntFourPaths (r : ℕ) (y : Fin 4 → ℕ) : Finset (Fin 4 → (Fin r → Bool)) :=
  Finset.univ.filter fun p ↦
    (∀ i : Fin 4, pathPos r i.1 (p i) (Fin.last r) = y i) ∧
    (∀ t : Fin (r + 1), StrictMono fun i : Fin 4 ↦ pathPos r i.1 (p i) t)

/-- Lindström–Gessel–Viennot determinant formula for `NonIntFourPaths r y`. -/
theorem lgv_four_paths (r : ℕ) (y : Fin 4 → ℕ) (hy : StrictMono y) :
    ((NonIntFourPaths r y).card : ℚ) =
      (Matrix.of fun i j : Fin 4 ↦
        if j.1 ≤ y i then (Nat.choose r (y i - j.1) : ℚ) else 0).det := by
  let Ω : Finset (Equiv.Perm (Fin 4) × (Fin 4 → (Fin r → Bool))) :=
    Finset.univ.filter fun x ↦ ∀ i : Fin 4, pathPos r (x.1 i).1 (x.2 i) (Fin.last r) = y i
  have hdet :
      (Matrix.of fun i j : Fin 4 ↦
        if j.1 ≤ y i then (Nat.choose r (y i - j.1) : ℚ) else 0).det =
      ∑ x ∈ Ω, ((Equiv.Perm.sign x.1 : ℤ) : ℚ) := by
    rw [← Matrix.det_transpose, Matrix.det_apply]
    simp only [Matrix.transpose_apply, Matrix.of_apply, Units.smul_def, zsmul_eq_mul]
    have hprod (σ : Equiv.Perm (Fin 4)) :
        (∏ i : Fin 4, (if (σ i).1 ≤ y i then (Nat.choose r (y i - (σ i).1) : ℚ) else 0)) =
        ((Finset.univ.filter fun p : Fin 4 → (Fin r → Bool) ↦
          ∀ i : Fin 4, pathPos r (σ i).1 (p i) (Fin.last r) = y i).card : ℚ) := by
      have hpi : (Finset.univ.filter fun p : Fin 4 → (Fin r → Bool) ↦
            ∀ i : Fin 4, pathPos r (σ i).1 (p i) (Fin.last r) = y i) =
          Fintype.piFinset fun i : Fin 4 ↦
            Finset.univ.filter fun s : Fin r → Bool ↦ pathPos r (σ i).1 s (Fin.last r) = y i := by
        ext p; simp [Fintype.mem_piFinset]
      rw [hpi, Fintype.card_piFinset, Nat.cast_prod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [card_paths_eq_choose]
      split_ifs
      · rfl
      · simp
    simp_rw [hprod]
    have hfib : (∑ x ∈ Ω, ((Equiv.Perm.sign x.1 : ℤ) : ℚ)) =
        ∑ σ : Equiv.Perm (Fin 4),
          ((Equiv.Perm.sign σ : ℤ) : ℚ) *
            ((Finset.univ.filter fun p : Fin 4 → (Fin r → Bool) ↦
              ∀ i : Fin 4, pathPos r (σ i).1 (p i) (Fin.last r) = y i).card : ℚ) := by
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      dsimp only
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    exact hfib.symm
  rw [hdet]
  let hasColl : Equiv.Perm (Fin 4) × (Fin 4 → (Fin r → Bool)) → Prop := fun x ↦
    ∃ t : Fin (r + 1), ∃ i j : Fin 4, i < j ∧
      pathPos r (x.1 i).1 (x.2 i) t = pathPos r (x.1 j).1 (x.2 j) t
  rw [← Finset.sum_filter_add_sum_filter_not Ω hasColl
    (fun x ↦ ((Equiv.Perm.sign x.1 : ℤ) : ℚ))]
  have hbad : (∑ x ∈ Ω.filter hasColl, ((Equiv.Perm.sign x.1 : ℤ) : ℚ)) = 0 := by
    let collTriples (x : Equiv.Perm (Fin 4) × (Fin 4 → (Fin r → Bool))) :
        Finset (Fin (r + 1) ×ₗ (Fin 4 ×ₗ Fin 4)) :=
      Finset.univ.filter fun c ↦
        (ofLex (ofLex c).2).1 < (ofLex (ofLex c).2).2 ∧
        pathPos r (x.1 (ofLex (ofLex c).2).1).1 (x.2 (ofLex (ofLex c).2).1) (ofLex c).1 =
        pathPos r (x.1 (ofLex (ofLex c).2).2).1 (x.2 (ofLex (ofLex c).2).2) (ofLex c).1
    have hne_triples {x} (hx : hasColl x) : (collTriples x).Nonempty := by
      obtain ⟨t, i, j, hij, heq⟩ := hx
      exact ⟨toLex (t, toLex (i, j)), by simp [collTriples, hij, heq]⟩
    let swapPrefix (x : Equiv.Perm (Fin 4) × (Fin 4 → (Fin r → Bool)))
        (t : Fin (r + 1)) (i j : Fin 4) :
        Equiv.Perm (Fin 4) × (Fin 4 → (Fin r → Bool)) :=
      (x.1 * Equiv.swap i j, fun k u ↦
        if u.1 < t.1 then x.2 (Equiv.swap i j k) u else x.2 k u)
    have hpos_swap (x : Equiv.Perm (Fin 4) × (Fin 4 → (Fin r → Bool)))
        (t : Fin (r + 1)) (i j : Fin 4)
        (hcol : pathPos r (x.1 i).1 (x.2 i) t = pathPos r (x.1 j).1 (x.2 j) t) :
        (∀ u : Fin (r + 1), u.1 ≤ t.1 → ∀ k : Fin 4,
          pathPos r ((swapPrefix x t i j).1 k).1 ((swapPrefix x t i j).2 k) u =
            pathPos r (x.1 (Equiv.swap i j k)).1 (x.2 (Equiv.swap i j k)) u) ∧
        (∀ u : Fin (r + 1), t.1 ≤ u.1 → ∀ k : Fin 4,
          pathPos r ((swapPrefix x t i j).1 k).1 ((swapPrefix x t i j).2 k) u =
            pathPos r (x.1 k).1 (x.2 k) u) := by
      have h1 : ∀ u : Fin (r + 1), u.1 ≤ t.1 → ∀ k : Fin 4,
          pathPos r ((swapPrefix x t i j).1 k).1 ((swapPrefix x t i j).2 k) u =
            pathPos r (x.1 (Equiv.swap i j k)).1 (x.2 (Equiv.swap i j k)) u := by
        intro u hu k
        simp only [pathPos, swapPrefix, Equiv.Perm.coe_mul, Function.comp_apply]
        congr 2; ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor <;> rintro ⟨hw, hsw⟩ <;> exact ⟨hw, by simpa [lt_of_lt_of_le hw hu] using hsw⟩
      refine ⟨h1, fun u hu k ↦ ?_⟩
      have hdecomp (a : ℕ) (s : Fin r → Bool) :
          pathPos r a s u = pathPos r a s t +
            (Finset.univ.filter fun w : Fin r ↦ t.1 ≤ w.1 ∧ w.1 < u.1 ∧ s w = true).card := by
        simp only [pathPos]
        rw [add_assoc]; congr 1
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
          constructor
          · rintro ⟨hwu, hsw⟩
            rcases lt_or_ge w.1 t.1 with hwt | htw
            · exact Or.inl ⟨hwt, hsw⟩
            · exact Or.inr ⟨htw, hwu, hsw⟩
          · rintro (⟨hwt, hsw⟩ | ⟨_, hwu, hsw⟩)
            · exact ⟨lt_of_lt_of_le hwt hu, hsw⟩
            · exact ⟨hwu, hsw⟩
        · rw [Finset.disjoint_left]
          intro w hw1 hw2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw1 hw2
          omega
      rw [hdecomp, hdecomp, h1 t le_rfl k]
      have hteq : pathPos r (x.1 (Equiv.swap i j k)).1 (x.2 (Equiv.swap i j k)) t =
          pathPos r (x.1 k).1 (x.2 k) t := by
        by_cases hki : k = i
        · subst hki; simp [hcol]
        · by_cases hkj : k = j
          · subst hkj; simp [hcol]
          · simp [Equiv.swap_apply_of_ne_of_ne hki hkj]
      rw [hteq]; congr 2; ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, swapPrefix]
      constructor <;> rintro ⟨htw, hwu, hsw⟩ <;>
        exact ⟨htw, hwu, by simpa [not_lt.mpr htw] using hsw⟩
    let ι : (x : Equiv.Perm (Fin 4) × (Fin 4 → (Fin r → Bool))) → x ∈ Ω.filter hasColl →
        Equiv.Perm (Fin 4) × (Fin 4 → (Fin r → Bool)) := fun x hx ↦
      let c := (collTriples x).min' (hne_triples (Finset.mem_filter.mp hx).2)
      swapPrefix x (ofLex c).1 (ofLex (ofLex c).2).1 (ofLex (ofLex c).2).2
    have hι_mem : ∀ x hx, ι x hx ∈ Ω.filter hasColl := by
      intro x hx
      have hxΩ := (Finset.mem_filter.mp hx).1
      have hxc := (Finset.mem_filter.mp hx).2
      let c := (collTriples x).min' (hne_triples hxc)
      have hc_mem : c ∈ collTriples x := Finset.min'_mem _ _
      simp only [collTriples, Finset.mem_filter, Finset.mem_univ, true_and] at hc_mem
      have hpos := hpos_swap x (ofLex c).1 (ofLex (ofLex c).2).1 (ofLex (ofLex c).2).2 hc_mem.2
      simp only [Finset.mem_filter, Ω, Finset.mem_univ, true_and] at hxΩ ⊢
      refine ⟨fun k ↦ ?_, ⟨(ofLex c).1, (ofLex (ofLex c).2).1, (ofLex (ofLex c).2).2,
        hc_mem.1, ?_⟩⟩
      · rw [hpos.2 (Fin.last r) (Nat.le_of_lt_succ (ofLex c).1.isLt) k]
        exact hxΩ k
      · rw [hpos.2 (ofLex c).1 le_rfl, hpos.2 (ofLex c).1 le_rfl]
        exact hc_mem.2
    have hι_min : ∀ x hx,
        (collTriples (ι x hx)).min' (hne_triples (Finset.mem_filter.mp (hι_mem x hx)).2) =
        (collTriples x).min' (hne_triples (Finset.mem_filter.mp hx).2) := by
      intro x hx
      have hxc := (Finset.mem_filter.mp hx).2
      let c := (collTriples x).min' (hne_triples hxc)
      have hc_mem : c ∈ collTriples x := Finset.min'_mem _ _
      simp only [collTriples, Finset.mem_filter, Finset.mem_univ, true_and] at hc_mem
      have hpos := hpos_swap x (ofLex c).1 (ofLex (ofLex c).2).1 (ofLex (ofLex c).2).2 hc_mem.2
      have hmin_le : ∀ d ∈ collTriples x, c ≤ d := fun d hd ↦ Finset.min'_le _ d hd
      have hc_in' : c ∈ collTriples (ι x hx) := by
        simp only [collTriples, Finset.mem_filter, Finset.mem_univ, true_and, ι]
        exact ⟨hc_mem.1, by rw [hpos.2 _ le_rfl, hpos.2 _ le_rfl]; exact hc_mem.2⟩
      apply le_antisymm
      · exact Finset.min'_le _ c hc_in'
      · refine Finset.le_min' _ _ _ fun d hd ↦ ?_
        simp only [collTriples, Finset.mem_filter, Finset.mem_univ, true_and] at hd
        rcases lt_trichotomy (ofLex d).1 (ofLex c).1 with hlt | heq | hgt
        · exfalso
          have h1 := hpos.1 (ofLex d).1 (le_of_lt hlt) (ofLex (ofLex d).2).1
          have h2 := hpos.1 (ofLex d).1 (le_of_lt hlt) (ofLex (ofLex d).2).2
          let a := Equiv.swap (ofLex (ofLex c).2).1 (ofLex (ofLex c).2).2 (ofLex (ofLex d).2).1
          let b := Equiv.swap (ofLex (ofLex c).2).1 (ofLex (ofLex c).2).2 (ofLex (ofLex d).2).2
          have hab_ne : a ≠ b := fun h ↦ ne_of_lt hd.1 ((Equiv.swap _ _).injective h)
          have hcol_ab : pathPos r (x.1 a).1 (x.2 a) (ofLex d).1 =
              pathPos r (x.1 b).1 (x.2 b) (ofLex d).1 := by
            rw [← h1, ← h2]; exact hd.2
          rcases lt_or_gt_of_ne hab_ne with hlt' | hgt'
          · have hle := hmin_le _ (show toLex ((ofLex d).1, toLex (a, b)) ∈ collTriples x by
              simp [collTriples, hlt', hcol_ab])
            have hfst : (ofLex c).1 ≤ (ofLex d).1 := by
              rcases (Prod.Lex.le_iff.mp hle) with hlt1 | ⟨heq1, _⟩
              · exact le_of_lt hlt1
              · exact le_of_eq heq1
            exact not_lt_of_ge hfst hlt
          · have hle := hmin_le _ (show toLex ((ofLex d).1, toLex (b, a)) ∈ collTriples x by
              simp [collTriples, hgt', hcol_ab.symm])
            have hfst : (ofLex c).1 ≤ (ofLex d).1 := by
              rcases (Prod.Lex.le_iff.mp hle) with hlt1 | ⟨heq1, _⟩
              · exact le_of_lt hlt1
              · exact le_of_eq heq1
            exact not_lt_of_ge hfst hlt
        · refine hmin_le d ?_
          simp only [collTriples, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨hd.1, ?_⟩
          have h1 := hpos.2 (ofLex d).1 (by rw [heq]) (ofLex (ofLex d).2).1
          have h2 := hpos.2 (ofLex d).1 (by rw [heq]) (ofLex (ofLex d).2).2
          rw [← h1, ← h2]; exact hd.2
        · exact Prod.Lex.le_iff.mpr (Or.inl hgt)
    have hι_invol : ∀ x hx, ι (ι x hx) (hι_mem x hx) = x := by
      intro x hx
      dsimp only [ι]
      rw [hι_min x hx]
      set c := (collTriples x).min' (hne_triples (Finset.mem_filter.mp hx).2)
      ext : 1
      · simp [swapPrefix, mul_assoc]
      · funext k u
        simp only [swapPrefix]
        split_ifs with hu
        · simp [Equiv.swap_apply_self]
        · rfl
    have hι_neg : ∀ x hx, ((Equiv.Perm.sign x.1 : ℤ) : ℚ) =
        -((Equiv.Perm.sign (ι x hx).1 : ℤ) : ℚ) := by
      intro x hx
      have hc_mem := Finset.min'_mem (collTriples x) (hne_triples (Finset.mem_filter.mp hx).2)
      simp only [collTriples, Finset.mem_filter, Finset.mem_univ, true_and] at hc_mem
      have hne : (ofLex (ofLex ((collTriples x).min' _)).2).1 ≠
          (ofLex (ofLex ((collTriples x).min' _)).2).2 := ne_of_lt hc_mem.1
      change _ = -((Equiv.Perm.sign (x.1 * Equiv.swap _ _) : ℤ) : ℚ)
      rw [map_mul, Equiv.Perm.sign_swap hne]
      simp
    have hsum_eq : (∑ x ∈ Ω.filter hasColl, ((Equiv.Perm.sign x.1 : ℤ) : ℚ)) =
        -(∑ x ∈ Ω.filter hasColl, ((Equiv.Perm.sign x.1 : ℤ) : ℚ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij ι hι_mem ?_ ?_ hι_neg
      · intro x₁ hx₁ x₂ hx₂ h
        calc x₁ = ι (ι x₁ hx₁) (hι_mem x₁ hx₁) := (hι_invol x₁ hx₁).symm
          _ = ι (ι x₂ hx₂) (hι_mem x₂ hx₂) := by simp only [h]
          _ = x₂ := hι_invol x₂ hx₂
      · intro x hx
        exact ⟨ι x hx, hι_mem x hx, hι_invol x hx⟩
    linarith
  rw [hbad, zero_add]
  have hgood_order : ∀ x ∈ Ω.filter (fun x ↦ ¬hasColl x),
      x.1 = 1 ∧ ∀ t : Fin (r + 1), StrictMono fun i : Fin 4 ↦ pathPos r (x.1 i).1 (x.2 i) t := by
    intro x hx
    simp only [Finset.mem_filter, Ω, Finset.mem_univ, true_and, hasColl, not_exists,
      not_and] at hx
    have hstep_pres (i j : Fin 4) (hij : i < j) (t : Fin r) :
        pathPos r (x.1 i).1 (x.2 i) t.castSucc < pathPos r (x.1 j).1 (x.2 j) t.castSucc ↔
        pathPos r (x.1 i).1 (x.2 i) t.succ < pathPos r (x.1 j).1 (x.2 j) t.succ := by
      have hne0 := hx.2 t.castSucc i j hij
      have hne1 := hx.2 t.succ i j hij
      rw [pathPos_succ, pathPos_succ] at hne1 ⊢
      split_ifs at hne1 ⊢ <;> omega
    have hmono (i j : Fin 4) (hij : i < j) (t : Fin (r + 1)) :
        pathPos r (x.1 i).1 (x.2 i) t < pathPos r (x.1 j).1 (x.2 j) t := by
      suffices h : ∀ k (hk : k ≤ r),
          pathPos r (x.1 i).1 (x.2 i) ⟨r - k, by omega⟩ <
          pathPos r (x.1 j).1 (x.2 j) ⟨r - k, by omega⟩ by
        simpa [Nat.sub_sub_self (Nat.le_of_lt_succ t.isLt)] using
          h (r - t.1) (Nat.sub_le r t.1)
      intro k hk
      induction k with
      | zero =>
        change pathPos r (x.1 i).1 (x.2 i) (Fin.last r) <
          pathPos r (x.1 j).1 (x.2 j) (Fin.last r)
        rw [hx.1 i, hx.1 j]; exact hy hij
      | succ k ih =>
        have hlt := ih (by omega)
        have h1 : (⟨r - k, by omega⟩ : Fin (r + 1)) = (⟨r - (k + 1), by omega⟩ : Fin r).succ :=
          Fin.ext (by simp; omega)
        have h2 : (⟨r - (k + 1), by omega⟩ : Fin (r + 1)) =
            (⟨r - (k + 1), by omega⟩ : Fin r).castSucc := rfl
        rw [h1] at hlt; rw [h2]
        exact (hstep_pres i j hij ⟨r - (k + 1), by omega⟩).mpr hlt
    have hσ_mono : StrictMono x.1 := fun i j hij ↦ by
      simpa [pathPos_zero] using hmono i j hij 0
    have hσ_one : x.1 = 1 := by
      have hval : ∀ i : Fin 4, (x.1 i).1 = i.1 := by
        intro i
        have hge : i.1 ≤ (x.1 i).1 := by
          rcases i with ⟨i, hi⟩
          induction i with
          | zero => exact Nat.zero_le _
          | succ m ihm =>
            have hlt := hσ_mono (a := ⟨m, by omega⟩) (b := ⟨m + 1, hi⟩) (by simp [Fin.lt_def])
            have hm := ihm (by omega)
            exact Nat.succ_le_of_lt (lt_of_le_of_lt hm hlt)
        have hle : (x.1 i).1 ≤ i.1 := by
          by_contra hgt
          push Not at hgt
          have hge_all : ∀ k : Fin 4, i ≤ k → k.1 + 1 ≤ (x.1 k).1 := by
            intro ⟨k, hk⟩ hik
            obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hik)
            induction d with
            | zero => simpa using hgt
            | succ d ihd =>
              have hlt := hσ_mono (a := ⟨i.1 + d, by omega⟩) (b := ⟨i.1 + d + 1, hk⟩)
                (by simp [Fin.lt_def])
              have hd := ihd (by omega) (by simp [Fin.le_def])
              exact Nat.succ_le_of_lt (lt_of_le_of_lt hd hlt)
          have hlast := hge_all ⟨3, by omega⟩ (by simp [Fin.le_def]; omega)
          have hlt4 : (x.1 ⟨3, by omega⟩).1 < 4 := (x.1 ⟨3, by omega⟩).isLt
          change 3 + 1 ≤ (x.1 ⟨3, by omega⟩).1 at hlast
          omega
        omega
      ext i; exact hval i
    exact ⟨hσ_one, fun t i j hij ↦ hmono i j hij t⟩
  have hcard_good : (NonIntFourPaths r y).card = (Ω.filter fun x ↦ ¬hasColl x).card := by
    refine Finset.card_bij (fun p _ ↦ (1, p)) ?_ ?_ ?_
    · intro p hp
      simp only [NonIntFourPaths, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [Finset.mem_filter, Ω, Finset.mem_univ, true_and, Equiv.Perm.coe_one, id_eq,
        hasColl, not_exists, not_and]
      exact ⟨hp.1, fun t i j hij ↦ ne_of_lt (hp.2 t hij)⟩
    · intro p₁ _ p₂ _ h; exact congrArg Prod.snd h
    · intro x hx
      obtain ⟨h1, hmono⟩ := hgood_order x hx
      refine ⟨x.2, ?_, Prod.ext h1.symm rfl⟩
      simp only [NonIntFourPaths, Finset.mem_filter, Finset.mem_univ, true_and]
      have hxΩ := (Finset.mem_filter.mp hx).1
      simp only [Ω, Finset.mem_filter, Finset.mem_univ, true_and] at hxΩ
      rw [h1] at hxΩ hmono
      exact ⟨hxΩ, hmono⟩
  rw [hcard_good]
  trans ∑ _x ∈ Ω.filter (fun x ↦ ¬hasColl x), (1 : ℚ)
  · simp
  · refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [(hgood_order x hx).1, map_one]
    simp


theorem mem_symDiag {n : ℕ} {c : ℕ} {p : {p : Fin n × Fin n // p.1 ≤ p.2}} :
    p ∈ symDiag c ↔ p.1.2.1 - p.1.1.1 = c := by
  simp [symDiag]

theorem mem_nonIntFourPaths {r : ℕ} {y : Fin 4 → ℕ} {p : Fin 4 → (Fin r → Bool)} :
    p ∈ NonIntFourPaths r y ↔
      (∀ i : Fin 4, pathPos r i.1 (p i) (Fin.last r) = y i) ∧
      (∀ t : Fin (r + 1), StrictMono fun i : Fin 4 ↦ pathPos r i.1 (p i) t) := by
  simp [NonIntFourPaths]

end AlgebraicGeometry
