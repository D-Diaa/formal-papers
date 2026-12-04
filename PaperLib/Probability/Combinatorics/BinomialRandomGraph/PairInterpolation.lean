module

public import PaperLib.Analysis.Subadditive.PositiveFekete
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fintype.BigOperators

/-!
# Combinatorial Interpolation for Ordered-Pair Multigraph Coloring Costs

Ordered-pair multigraph coloring functional (`pairCost`, `minPairCost`, `meanPairCost`) and its
Poissonized subadditivity (`poissonCost`, `posSubadditive_poissonCost`), de-Poissonization
(`abs_poissonCost_sub_meanPairCost_le`), and supercritical lower bound
(`supercritical_meanPairCost_ge`) for the Bayati–Gamarnik–Tetali interpolation method.

## References
- M. Bayati, D. Gamarnik, and P. Tetali, Ann. Probab. **41**(6) (2013), 4080–4115.
-/

public section

open Filter
open scoped Finset Topology

namespace PaperLib.SimpleGraph

/-! ### 1. Ordered-Pair Multigraph Cost and Equivalence-Relation Inequality -/

section MultigraphInterpolation

/-- Number of monochromatic directed pairs in `E` under a vertex `k`-coloring `col`. -/
def pairCost (k n m : ℕ) (E : Fin m → Fin n × Fin n) (col : Fin n → Fin k) : ℕ :=
  #(Finset.univ.filter fun r : Fin m ↦ col (E r).1 = col (E r).2)

/-- Definitional expansion of `pairCost`. -/
theorem pairCost_def (k n m : ℕ) (E : Fin m → Fin n × Fin n) (col : Fin n → Fin k) :
    pairCost k n m E col = #(Finset.univ.filter fun r : Fin m ↦ col (E r).1 = col (E r).2) := by
  unfold pairCost; rfl

/-- Minimum number of monochromatic directed pairs in `E` over all `k`-colorings `Fin n → Fin k`. -/
def minPairCost (k : ℕ) (hk : 1 ≤ k) (n m : ℕ) (E : Fin m → Fin n × Fin n) : ℕ :=
  (Finset.univ : Finset (Fin n → Fin k)).inf'
    ⟨fun _ ↦ ⟨0, hk⟩, Finset.mem_univ _⟩ (pairCost k n m E)

/-- Definitional expansion of `minPairCost`. -/
theorem minPairCost_def (k : ℕ) (hk : 1 ≤ k) (n m : ℕ) (E : Fin m → Fin n × Fin n) :
    minPairCost k hk n m E = (Finset.univ : Finset (Fin n → Fin k)).inf'
      ⟨fun _ ↦ ⟨0, hk⟩, Finset.mem_univ _⟩ (pairCost k n m E) := by
  unfold minPairCost; rfl

/-- Every `k`-coloring has monochromatic pair count at least `minPairCost`. -/
theorem minPairCost_le {k : ℕ} (hk : 1 ≤ k) {n m : ℕ}
    (E : Fin m → Fin n × Fin n) (col : Fin n → Fin k) :
    minPairCost k hk n m E ≤ pairCost k n m E col :=
  Finset.inf'_le _ (Finset.mem_univ col)

/-- Existence of a `k`-coloring attaining `minPairCost`. -/
theorem exists_pairCost_eq_minPairCost {k : ℕ} (hk : 1 ≤ k) {n m : ℕ}
    (E : Fin m → Fin n × Fin n) :
    ∃ col : Fin n → Fin k, pairCost k n m E col = minPairCost k hk n m E := by
  obtain ⟨col, -, hcol⟩ := Finset.exists_mem_eq_inf'
    ⟨(fun _ : Fin n ↦ (⟨0, hk⟩ : Fin k)), Finset.mem_univ _⟩ (pairCost k n m E)
  exact ⟨col, hcol.symm⟩

/-- The minimum monochromatic pair count in `m` directed pairs is at most `m`. -/
theorem minPairCost_le_length {k : ℕ} (hk : 1 ≤ k) {n m : ℕ}
    (E : Fin m → Fin n × Fin n) :
    minPairCost k hk n m E ≤ m := by
  refine (minPairCost_le hk E (fun _ ↦ ⟨0, hk⟩)).trans ?_
  dsimp only [pairCost]
  exact (Finset.card_filter_le (Finset.univ : Finset (Fin m)) _).trans_eq (by simp)

private lemma pairCost_comp_equiv {k n m m' : ℕ} (e : Fin m' ≃ Fin m)
    (E : Fin m → Fin n × Fin n) (col : Fin n → Fin k) :
    pairCost k n m' (E ∘ e) col = pairCost k n m E col := by
  dsimp only [pairCost]
  refine Finset.card_bij (fun r _ ↦ e r)
    (fun r hr ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩)
    (fun _ _ _ _ h ↦ e.injective h)
    (fun s hs ↦ ⟨e.symm s, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hs).2⟩, e.apply_symm_apply s⟩)

private lemma minPairCost_comp_equiv {k : ℕ} (hk : 1 ≤ k) {n m m' : ℕ} (e : Fin m' ≃ Fin m)
    (E : Fin m → Fin n × Fin n) :
    minPairCost k hk n m' (E ∘ e) = minPairCost k hk n m E := by
  dsimp only [minPairCost]
  exact Finset.inf'_congr _ rfl fun col _ ↦ pairCost_comp_equiv e E col

private lemma pairCost_snoc {k n m : ℕ} (E : Fin m → Fin n × Fin n)
    (p : Fin n × Fin n) (col : Fin n → Fin k) :
    pairCost k n (m + 1) (Fin.snoc E p) col =
      pairCost k n m E col + if col p.1 = col p.2 then 1 else 0 := by
  dsimp only [pairCost]
  rw [Finset.card_eq_sum_ones, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_filter,
    Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

private lemma minPairCost_snoc_bounds {k : ℕ} (hk : 1 ≤ k) {n m : ℕ}
    (E : Fin m → Fin n × Fin n) (p : Fin n × Fin n) :
    minPairCost k hk n m E ≤ minPairCost k hk n (m + 1) (Fin.snoc E p) ∧
      minPairCost k hk n (m + 1) (Fin.snoc E p) ≤ minPairCost k hk n m E + 1 := by
  constructor
  · obtain ⟨col, hcol⟩ := exists_pairCost_eq_minPairCost hk (Fin.snoc E p)
    have hle := minPairCost_le hk E col
    have hsnoc := pairCost_snoc E p col
    omega
  · obtain ⟨col, hcol⟩ := exists_pairCost_eq_minPairCost hk E
    have hle := minPairCost_le hk (Fin.snoc E p) col
    have hsnoc := pairCost_snoc E p col
    split_ifs at hsnoc <;> omega

private def forcedEq (k : ℕ) (hk : 1 ≤ k) (n m : ℕ) (E : Fin m → Fin n × Fin n)
    (u v : Fin n) : Prop :=
  ∀ col : Fin n → Fin k, pairCost k n m E col = minPairCost k hk n m E → col u = col v

private instance instDecidableRelForcedEq (k : ℕ) (hk : 1 ≤ k) (n m : ℕ)
    (E : Fin m → Fin n × Fin n) : DecidableRel (forcedEq k hk n m E) :=
  fun _ _ ↦ inferInstanceAs (Decidable (∀ _col : Fin n → Fin k, _))

private lemma minPairCost_snoc_eq_add_ite {k : ℕ} (hk : 1 ≤ k) {n m : ℕ}
    (E : Fin m → Fin n × Fin n) (p : Fin n × Fin n) :
    minPairCost k hk n (m + 1) (Fin.snoc E p) =
      minPairCost k hk n m E + if forcedEq k hk n m E p.1 p.2 then 1 else 0 := by
  have hb := minPairCost_snoc_bounds hk E p
  split_ifs with hf
  · obtain ⟨col, hcol⟩ := exists_pairCost_eq_minPairCost hk (Fin.snoc E p)
    have hle := minPairCost_le hk E col
    have hsnoc := pairCost_snoc E p col
    rcases lt_or_eq_of_le hle with hlt | heq
    · omega
    · have hp : col p.1 = col p.2 := hf col heq.symm
      simp only [hp, ↓reduceIte] at hsnoc
      omega
  · unfold forcedEq at hf
    push Not at hf
    obtain ⟨col, hcol_opt, hne⟩ := hf
    have hle := minPairCost_le hk (Fin.snoc E p) col
    rw [pairCost_snoc] at hle
    simp only [hne, ↓reduceIte, add_zero, hcol_opt] at hle
    omega

private lemma pairCost_sub_le_hamming {k n m : ℕ} (E E' : Fin m → Fin n × Fin n)
    (col : Fin n → Fin k) :
    pairCost k n m E col ≤
      pairCost k n m E' col + #(Finset.univ.filter fun r : Fin m ↦ E r ≠ E' r) := by
  dsimp only [pairCost]
  have hsub : (Finset.univ.filter fun r : Fin m ↦ col (E r).1 = col (E r).2) ⊆
      (Finset.univ.filter fun r : Fin m ↦ col (E' r).1 = col (E' r).2) ∪
        (Finset.univ.filter fun r : Fin m ↦ E r ≠ E' r) := by
    intro r hr
    have hr' := (Finset.mem_filter.mp hr).2
    by_cases heq : E r = E' r
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq ▸ hr'⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- Hamming-distance Lipschitz bound on `minPairCost`. -/
theorem abs_minPairCost_sub_le_hamming {k : ℕ} (hk : 1 ≤ k) {n m : ℕ}
    (E E' : Fin m → Fin n × Fin n) :
    |(minPairCost k hk n m E : ℝ) - (minPairCost k hk n m E' : ℝ)| ≤
      (#(Finset.univ.filter fun r : Fin m ↦ E r ≠ E' r) : ℝ) := by
  have h1 : minPairCost k hk n m E ≤
      minPairCost k hk n m E' + #(Finset.univ.filter fun r : Fin m ↦ E r ≠ E' r) := by
    obtain ⟨col, hcol⟩ := exists_pairCost_eq_minPairCost hk E'
    exact (minPairCost_le hk E col).trans ((pairCost_sub_le_hamming E E' col).trans (by omega))
  have h2 : minPairCost k hk n m E' ≤
      minPairCost k hk n m E + #(Finset.univ.filter fun r : Fin m ↦ E r ≠ E' r) := by
    obtain ⟨col, hcol⟩ := exists_pairCost_eq_minPairCost hk E
    have hsymm : (Finset.univ.filter fun r : Fin m ↦ E' r ≠ E r) =
        (Finset.univ.filter fun r : Fin m ↦ E r ≠ E' r) := by
      ext r; simp [ne_comm]
    exact (minPairCost_le hk E' col).trans
      ((pairCost_sub_le_hamming E' E col).trans (by rw [hsymm]; omega))
  have h1r : (minPairCost k hk n m E : ℝ) ≤
      (minPairCost k hk n m E' : ℝ) + (#(Finset.univ.filter fun r : Fin m ↦ E r ≠ E' r) : ℝ) := by
    exact_mod_cast h1
  have h2r : (minPairCost k hk n m E' : ℝ) ≤
      (minPairCost k hk n m E : ℝ) + (#(Finset.univ.filter fun r : Fin m ↦ E r ≠ E' r) : ℝ) := by
    exact_mod_cast h2
  rw [abs_sub_le_iff]
  constructor <;> linarith

private lemma equiv_quad_bound {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    (R : Fin (n₁ + n₂) → Fin (n₁ + n₂) → Prop) [DecidableRel R]
    (hrefl : ∀ u, R u u) (hRsymm : ∀ {u v}, R u v → R v u)
    (htrans : ∀ {u v w}, R u v → R v w → R u w) :
    let N := n₁ + n₂
    ((#(Finset.univ.filter fun p : Fin N × Fin N ↦ R p.1 p.2) : ℝ)) / ((N : ℝ) ^ 2) ≤
      ((#(Finset.univ.filter fun p : Fin n₁ × Fin n₁ ↦
          R (Fin.castAdd n₂ p.1) (Fin.castAdd n₂ p.2)) : ℝ)) / ((N : ℝ) * (n₁ : ℝ)) +
      ((#(Finset.univ.filter fun p : Fin n₂ × Fin n₂ ↦
          R (Fin.natAdd n₁ p.1) (Fin.natAdd n₁ p.2)) : ℝ)) / ((N : ℝ) * (n₂ : ℝ)) := by
  intro N
  let c : Fin N → ℕ := fun u ↦ #(Finset.univ.filter fun w : Fin N ↦ R u w)
  let a : Fin N → ℕ := fun u ↦ #(Finset.univ.filter fun x : Fin n₁ ↦ R u (Fin.castAdd n₂ x))
  let b : Fin N → ℕ := fun u ↦ #(Finset.univ.filter fun y : Fin n₂ ↦ R u (Fin.natAdd n₁ y))
  have hc_pos : ∀ u : Fin N, 0 < (c u : ℝ) := fun u ↦
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrefl u⟩⟩)
  have hc_eq_of_R : ∀ {u v : Fin N}, R u v → c u = c v := fun {u v} huv ↦ by
    dsimp only [c]
    congr 1; ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun huw ↦ htrans (hRsymm huv) huw, fun hvw ↦ htrans huv hvw⟩
  have hcab : ∀ u : Fin N, c u = a u + b u := fun u ↦ by
    dsimp only [c, a, b]
    rw [Finset.card_eq_sum_ones, Finset.card_eq_sum_ones, Finset.card_eq_sum_ones,
      Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_add]
  have hfull : (#(Finset.univ.filter fun p : Fin N × Fin N ↦ R p.1 p.2) : ℝ) =
      ∑ u : Fin N, (c u : ℝ) := by
    have hnat : #(Finset.univ.filter fun p : Fin N × Fin N ↦ R p.1 p.2) = ∑ u : Fin N, c u := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      dsimp only [c]
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    exact_mod_cast hnat
  have hfubini_sub : ∀ {m : ℕ} (emb : Fin m → Fin N),
      (#(Finset.univ.filter fun p : Fin m × Fin m ↦ R (emb p.1) (emb p.2)) : ℝ) =
        ∑ u : Fin N, ((#(Finset.univ.filter fun x : Fin m ↦ R u (emb x)) : ℝ) ^ 2) / (c u : ℝ) := by
    intro m emb
    have h1 : ∀ u : Fin N,
        ((#(Finset.univ.filter fun x : Fin m ↦ R u (emb x)) : ℝ) ^ 2) / (c u : ℝ) =
          ∑ p : Fin m × Fin m,
            if R u (emb p.1) ∧ R u (emb p.2) then 1 / (c u : ℝ) else 0 := fun u ↦ by
      have hsq : ((#(Finset.univ.filter fun x : Fin m ↦ R u (emb x)) : ℝ) ^ 2) =
          ∑ p : Fin m × Fin m, if R u (emb p.1) ∧ R u (emb p.2) then (1 : ℝ) else 0 := by
        rw [sq, Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum,
          Finset.sum_mul_sum, ← Fintype.sum_prod_type']
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        split_ifs with h h1 h2 <;> simp_all
      rw [hsq, Finset.sum_div]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      split_ifs <;> simp
    simp_rw [h1]
    rw [Finset.sum_comm, Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp : R (emb p.1) (emb p.2)
    · have hcond : ∀ u : Fin N,
          (R u (emb p.1) ∧ R u (emb p.2)) ↔ R (emb p.1) u := fun u ↦
        ⟨fun h ↦ hRsymm h.1, fun h ↦ ⟨hRsymm h, htrans (hRsymm h) hp⟩⟩
      have hcu : ∀ u : Fin N, R (emb p.1) u → (c u : ℝ) = (c (emb p.1) : ℝ) := fun u hu ↦ by
        rw [hc_eq_of_R (hRsymm hu)]
      have hsum : (∑ u : Fin N, if R u (emb p.1) ∧ R u (emb p.2) then 1 / (c u : ℝ) else 0) =
          ∑ u ∈ Finset.univ.filter (fun u : Fin N ↦ R (emb p.1) u),
            (1 / (c (emb p.1) : ℝ)) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        by_cases hu : R (emb p.1) u
        · have hboth : R u (emb p.1) ∧ R u (emb p.2) := (hcond u).mpr hu
          simp [hu, hboth, hcu u hu]
        · have hnboth : ¬ (R u (emb p.1) ∧ R u (emb p.2)) := mt (hcond u).mp hu
          simp [hu, hnboth]
      simp only [hp, ↓reduceIte, Nat.cast_one]
      rw [hsum, Finset.sum_const, nsmul_eq_mul]
      change (1 : ℝ) = (c (emb p.1) : ℝ) * (1 / (c (emb p.1) : ℝ))
      exact (mul_one_div_cancel (hc_pos (emb p.1)).ne').symm
    · have hempty : ∀ u : Fin N, ¬ (R u (emb p.1) ∧ R u (emb p.2)) := fun u ⟨h1, h2⟩ ↦
        hp (htrans (hRsymm h1) h2)
      simp [hp, hempty]
  rw [hfull, hfubini_sub (Fin.castAdd n₂), hfubini_sub (Fin.natAdd n₁),
    Finset.sum_div, Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun u _ ↦ ?_
  change (c u : ℝ) / ((N : ℝ) ^ 2) ≤
    ((a u : ℝ) ^ 2 / (c u : ℝ)) / ((N : ℝ) * (n₁ : ℝ)) +
      ((b u : ℝ) ^ 2 / (c u : ℝ)) / ((N : ℝ) * (n₂ : ℝ))
  have hn₁_pos : (0 : ℝ) < n₁ := Nat.cast_pos.mpr hn₁
  have hn₂_pos : (0 : ℝ) < n₂ := Nat.cast_pos.mpr hn₂
  have hN_eq : (N : ℝ) = (n₁ : ℝ) + (n₂ : ℝ) := by dsimp [N]; push_cast; rfl
  have hN_pos : (0 : ℝ) < N := by linarith
  have hcu_pos : (0 : ℝ) < c u := hc_pos u
  have hcu_eq : (c u : ℝ) = (a u : ℝ) + (b u : ℝ) := by exact_mod_cast hcab u
  have hident :
      ((a u : ℝ) ^ 2 / (c u : ℝ)) / ((N : ℝ) * (n₁ : ℝ)) +
        ((b u : ℝ) ^ 2 / (c u : ℝ)) / ((N : ℝ) * (n₂ : ℝ)) -
        (c u : ℝ) / ((N : ℝ) ^ 2) =
      ((n₂ : ℝ) * (a u : ℝ) - (n₁ : ℝ) * (b u : ℝ)) ^ 2 /
        ((c u : ℝ) * (N : ℝ) ^ 2 * (n₁ : ℝ) * (n₂ : ℝ)) := by
    rw [hcu_eq, hN_eq]
    field_simp [hcu_pos.ne', hN_pos.ne', hn₁_pos.ne', hn₂_pos.ne']
    ring
  have hnn : 0 ≤ ((n₂ : ℝ) * (a u : ℝ) - (n₁ : ℝ) * (b u : ℝ)) ^ 2 /
      ((c u : ℝ) * (N : ℝ) ^ 2 * (n₁ : ℝ) * (n₂ : ℝ)) := by positivity
  linarith

/-! ### 2. Binomial Convolution Inequality and Poissonized Subadditivity -/

/-- Expected minimum monochromatic pair count over uniform `E : Fin m → Fin n × Fin n`. -/
noncomputable def meanPairCost (k : ℕ) (hk : 1 ≤ k) (n m : ℕ) : ℝ :=
  if n = 0 then 0
  else (∑ E : Fin m → Fin n × Fin n, (minPairCost k hk n m E : ℝ)) / (((n : ℝ) ^ 2) ^ m)

/-- Definitional expansion of `meanPairCost`. -/
theorem meanPairCost_def (k : ℕ) (hk : 1 ≤ k) (n m : ℕ) :
    meanPairCost k hk n m = if n = 0 then 0
      else (∑ E : Fin m → Fin n × Fin n, (minPairCost k hk n m E : ℝ)) / (((n : ℝ) ^ 2) ^ m) := by
  unfold meanPairCost; rfl

/-- Nonnegativity of `meanPairCost`. -/
theorem meanPairCost_nonneg {k : ℕ} (hk : 1 ≤ k) (n m : ℕ) :
    0 ≤ meanPairCost k hk n m := by
  unfold meanPairCost
  split_ifs
  · exact le_rfl
  · exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (by positivity)

/-- Upper bound `meanPairCost k hk n m ≤ m`. -/
theorem meanPairCost_le_length {k : ℕ} (hk : 1 ≤ k) (n m : ℕ) :
    meanPairCost k hk n m ≤ m := by
  unfold meanPairCost
  split_ifs
  · exact Nat.cast_nonneg m
  · have hn_pos : (0 : ℝ) < ((n : ℝ) ^ 2) ^ m := by positivity
    rw [div_le_iff₀ hn_pos]
    calc ∑ E : Fin m → Fin n × Fin n, (minPairCost k hk n m E : ℝ)
        ≤ ∑ _E : Fin m → Fin n × Fin n, (m : ℝ) :=
          Finset.sum_le_sum fun E _ ↦ Nat.cast_le.mpr (minPairCost_le_length hk E)
      _ = (m : ℝ) * (((n : ℝ) ^ 2) ^ m) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
          simp [Fintype.card_pi, Fintype.card_prod, sq]

/-- Monotonicity and unit-Lipschitz increment of `meanPairCost` in `m`. -/
theorem meanPairCost_mono_m {k : ℕ} (hk : 1 ≤ k) {n : ℕ} (hn : 1 ≤ n) {m₁ m₂ : ℕ}
    (hm : m₁ ≤ m₂) :
    meanPairCost k hk n m₁ ≤ meanPairCost k hk n m₂ ∧
      meanPairCost k hk n m₂ - meanPairCost k hk n m₁ ≤ ((m₂ - m₁ : ℕ) : ℝ) := by
  have hstep : ∀ m : ℕ,
      meanPairCost k hk n m ≤ meanPairCost k hk n (m + 1) ∧
        meanPairCost k hk n (m + 1) - meanPairCost k hk n m ≤ 1 := by
    intro m
    have hn0 : n ≠ 0 := by omega
    have hcard : Fintype.card (Fin n × Fin n) = n ^ 2 := by simp [sq]
    have hbij : (∑ E' : Fin (m + 1) → Fin n × Fin n, (minPairCost k hk n (m + 1) E' : ℝ)) =
        ∑ E : Fin m → Fin n × Fin n, ∑ p : Fin n × Fin n,
          (minPairCost k hk n (m + 1) (Fin.snoc E p) : ℝ) := by
      let eqv' : (Fin n × Fin n) × (Fin m → Fin n × Fin n) ≃ (Fin (m + 1) → Fin n × Fin n) :=
        Fin.snocEquiv fun _ : Fin (m + 1) ↦ Fin n × Fin n
      rw [← eqv'.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
      rfl
    have hlo : ∑ E : Fin m → Fin n × Fin n, ((n : ℝ) ^ 2) * (minPairCost k hk n m E : ℝ) ≤
        ∑ E : Fin m → Fin n × Fin n, ∑ p : Fin n × Fin n,
          (minPairCost k hk n (m + 1) (Fin.snoc E p) : ℝ) := by
      refine Finset.sum_le_sum fun E _ ↦ ?_
      calc ((n : ℝ) ^ 2) * (minPairCost k hk n m E : ℝ)
          = ∑ _p : Fin n × Fin n, (minPairCost k hk n m E : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]; push_cast; rfl
        _ ≤ ∑ p : Fin n × Fin n, (minPairCost k hk n (m + 1) (Fin.snoc E p) : ℝ) :=
              Finset.sum_le_sum fun p _ ↦ Nat.cast_le.mpr (minPairCost_snoc_bounds hk E p).1
    have hhi : ∑ E : Fin m → Fin n × Fin n, ∑ p : Fin n × Fin n,
          (minPairCost k hk n (m + 1) (Fin.snoc E p) : ℝ) ≤
        ∑ E : Fin m → Fin n × Fin n,
          ((n : ℝ) ^ 2) * ((minPairCost k hk n m E : ℝ) + 1) := by
      refine Finset.sum_le_sum fun E _ ↦ ?_
      calc ∑ p : Fin n × Fin n, (minPairCost k hk n (m + 1) (Fin.snoc E p) : ℝ)
          ≤ ∑ _p : Fin n × Fin n, ((minPairCost k hk n m E : ℝ) + 1) :=
              Finset.sum_le_sum fun p _ ↦ by exact_mod_cast (minPairCost_snoc_bounds hk E p).2
        _ = ((n : ℝ) ^ 2) * ((minPairCost k hk n m E : ℝ) + 1) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]; push_cast; rfl
    have hn_sq_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    have hpow_pos : (0 : ℝ) < ((n : ℝ) ^ 2) ^ m := by positivity
    unfold meanPairCost
    simp only [hn0, ↓reduceIte, hbij]
    have hp_succ : ((n : ℝ) ^ 2) ^ (m + 1) = (n : ℝ) ^ 2 * ((n : ℝ) ^ 2) ^ m := pow_succ' _ m
    rw [hp_succ]
    constructor
    · rw [div_le_div_iff₀ hpow_pos (mul_pos hn_sq_pos hpow_pos)]
      have hmul : (∑ E : Fin m → Fin n × Fin n, (minPairCost k hk n m E : ℝ)) *
          ((n : ℝ) ^ 2 * ((n : ℝ) ^ 2) ^ m) =
          (∑ E : Fin m → Fin n × Fin n, (n : ℝ) ^ 2 * (minPairCost k hk n m E : ℝ)) *
            ((n : ℝ) ^ 2) ^ m := by
        rw [← Finset.mul_sum]; ring
      nlinarith
    · have hsum_split : (∑ E : Fin m → Fin n × Fin n,
          (n : ℝ) ^ 2 * ((minPairCost k hk n m E : ℝ) + 1)) =
          (n : ℝ) ^ 2 * (∑ E : Fin m → Fin n × Fin n, (minPairCost k hk n m E : ℝ)) +
            (n : ℝ) ^ 2 * (((n : ℝ) ^ 2) ^ m) := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul]
        congr 2
        simp [Fintype.card_pi, Fintype.card_prod, sq]
      have hdiv_le : (∑ E : Fin m → Fin n × Fin n, ∑ p : Fin n × Fin n,
          (minPairCost k hk n (m + 1) (Fin.snoc E p) : ℝ)) /
          ((n : ℝ) ^ 2 * ((n : ℝ) ^ 2) ^ m) ≤
          (∑ E : Fin m → Fin n × Fin n, (minPairCost k hk n m E : ℝ)) / (((n : ℝ) ^ 2) ^ m) +
            1 := by
        rw [div_le_iff₀ (mul_pos hn_sq_pos hpow_pos)]
        have hrw : ((∑ E : Fin m → Fin n × Fin n, (minPairCost k hk n m E : ℝ)) /
            ((n : ℝ) ^ 2) ^ m + 1) * ((n : ℝ) ^ 2 * ((n : ℝ) ^ 2) ^ m) =
            (n : ℝ) ^ 2 * (∑ E : Fin m → Fin n × Fin n, (minPairCost k hk n m E : ℝ)) +
              (n : ℝ) ^ 2 * ((n : ℝ) ^ 2) ^ m := by
          field_simp [hpow_pos.ne']
        linarith
      linarith
  induction m₂, hm using Nat.le_induction with
  | base => simp
  | succ m hle ih =>
    have hs := hstep m
    have hcast : ((m + 1 - m₁ : ℕ) : ℝ) = ((m - m₁ : ℕ) : ℝ) + 1 := by
      rw [Nat.succ_sub hle]; push_cast; rfl
    rw [hcast]
    exact ⟨ih.1.trans hs.1, by linarith [ih.2, hs.2]⟩

/-- Unit-Lipschitz continuity of `meanPairCost` with respect to the pair count `m`. -/
theorem abs_meanPairCost_sub_le {k : ℕ} (hk : 1 ≤ k) {n : ℕ} (hn : 1 ≤ n) (m₁ m₂ : ℕ) :
    |meanPairCost k hk n m₁ - meanPairCost k hk n m₂| ≤ |(m₁ : ℝ) - (m₂ : ℝ)| := by
  rcases le_total m₁ m₂ with h | h
  · have hm := meanPairCost_mono_m hk hn h
    rw [abs_of_nonpos (by linarith [hm.1]), neg_sub,
      abs_of_nonpos (by exact_mod_cast Int.sub_nonpos_of_le (Int.ofNat_le.mpr h)), neg_sub,
      ← Nat.cast_sub h]
    exact hm.2
  · have hm := meanPairCost_mono_m hk hn h
    rw [abs_of_nonneg (by linarith [hm.1]),
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h)), ← Nat.cast_sub h]
    exact hm.2

private noncomputable def splitWeight (n₁ n₂ : ℕ) (p : Fin (n₁ + n₂) × Fin (n₁ + n₂)) : ℝ :=
  if p.1.1 < n₁ ∧ p.2.1 < n₁ then 1 / (((n₁ + n₂ : ℕ) : ℝ) * (n₁ : ℝ))
  else if n₁ ≤ p.1.1 ∧ n₁ ≤ p.2.1 then 1 / (((n₁ + n₂ : ℕ) : ℝ) * (n₂ : ℝ))
  else 0

private lemma splitWeight_nonneg (n₁ n₂ : ℕ) (p : Fin (n₁ + n₂) × Fin (n₁ + n₂)) :
    0 ≤ splitWeight n₁ n₂ p := by
  unfold splitWeight
  split_ifs <;> positivity

private lemma sum_splitWeight_apply {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    (g : Fin (n₁ + n₂) × Fin (n₁ + n₂) → ℝ) :
    ∑ p : Fin (n₁ + n₂) × Fin (n₁ + n₂), splitWeight n₁ n₂ p * g p =
      (1 / (((n₁ + n₂ : ℕ) : ℝ) * (n₁ : ℝ))) *
        (∑ q : Fin n₁ × Fin n₁, g (Fin.castAdd n₂ q.1, Fin.castAdd n₂ q.2)) +
      (1 / (((n₁ + n₂ : ℕ) : ℝ) * (n₂ : ℝ))) *
        (∑ q : Fin n₂ × Fin n₂, g (Fin.natAdd n₁ q.1, Fin.natAdd n₁ q.2)) := by
  let _ := hn₁; let _ := hn₂
  rw [Fintype.sum_prod_type, Fin.sum_univ_add]
  simp_rw [Fin.sum_univ_add]
  have hL : ∀ x : Fin n₁,
      (∑ y : Fin n₁, splitWeight n₁ n₂ (Fin.castAdd n₂ x, Fin.castAdd n₂ y) *
          g (Fin.castAdd n₂ x, Fin.castAdd n₂ y)) +
        (∑ y : Fin n₂, splitWeight n₁ n₂ (Fin.castAdd n₂ x, Fin.natAdd n₁ y) *
          g (Fin.castAdd n₂ x, Fin.natAdd n₁ y)) =
      ∑ y : Fin n₁, (1 / (((n₁ + n₂ : ℕ) : ℝ) * (n₁ : ℝ))) *
        g (Fin.castAdd n₂ x, Fin.castAdd n₂ y) := fun x ↦ by
    have h1 : ∀ y : Fin n₁,
        splitWeight n₁ n₂ (Fin.castAdd n₂ x, Fin.castAdd n₂ y) =
          1 / (((n₁ + n₂ : ℕ) : ℝ) * (n₁ : ℝ)) := fun y ↦ by
      unfold splitWeight; simp
    have h2 : ∀ y : Fin n₂,
        splitWeight n₁ n₂ (Fin.castAdd n₂ x, Fin.natAdd n₁ y) = 0 := fun y ↦ by
      unfold splitWeight; simp
    simp_rw [h1, h2]; simp
  have hR : ∀ x : Fin n₂,
      (∑ y : Fin n₁, splitWeight n₁ n₂ (Fin.natAdd n₁ x, Fin.castAdd n₂ y) *
          g (Fin.natAdd n₁ x, Fin.castAdd n₂ y)) +
        (∑ y : Fin n₂, splitWeight n₁ n₂ (Fin.natAdd n₁ x, Fin.natAdd n₁ y) *
          g (Fin.natAdd n₁ x, Fin.natAdd n₁ y)) =
      ∑ y : Fin n₂, (1 / (((n₁ + n₂ : ℕ) : ℝ) * (n₂ : ℝ))) *
        g (Fin.natAdd n₁ x, Fin.natAdd n₁ y) := fun x ↦ by
    have h1 : ∀ y : Fin n₁,
        splitWeight n₁ n₂ (Fin.natAdd n₁ x, Fin.castAdd n₂ y) = 0 := fun y ↦ by
      unfold splitWeight; simp
    have h2 : ∀ y : Fin n₂,
        splitWeight n₁ n₂ (Fin.natAdd n₁ x, Fin.natAdd n₁ y) =
          1 / (((n₁ + n₂ : ℕ) : ℝ) * (n₂ : ℝ)) := fun y ↦ by
      unfold splitWeight; simp
    simp_rw [h1, h2]; simp
  simp_rw [hL, hR, ← Finset.mul_sum]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]

private lemma sum_splitWeight_eq_one {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) :
    ∑ p : Fin (n₁ + n₂) × Fin (n₁ + n₂), splitWeight n₁ n₂ p = 1 := by
  have h := sum_splitWeight_apply hn₁ hn₂ (fun _ ↦ (1 : ℝ))
  simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul] at h
  rw [h]
  have hn₁_pos : (0 : ℝ) < n₁ := Nat.cast_pos.mpr hn₁
  have hn₂_pos : (0 : ℝ) < n₂ := Nat.cast_pos.mpr hn₂
  push_cast
  field_simp [hn₁_pos.ne', hn₂_pos.ne', (by linarith : (n₁ : ℝ) + (n₂ : ℝ) ≠ 0)]

private lemma step_snoc_splitWeight_ge {k : ℕ} (hk : 1 ≤ k) {n₁ n₂ t : ℕ}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (E : Fin t → Fin (n₁ + n₂) × Fin (n₁ + n₂)) :
    (∑ p : Fin (n₁ + n₂) × Fin (n₁ + n₂),
        (minPairCost k hk (n₁ + n₂) (t + 1) (Fin.snoc E p) : ℝ)) /
        (((n₁ + n₂ : ℕ) : ℝ) ^ 2) ≤
      ∑ p : Fin (n₁ + n₂) × Fin (n₁ + n₂),
        splitWeight n₁ n₂ p * (minPairCost k hk (n₁ + n₂) (t + 1) (Fin.snoc E p) : ℝ) := by
  let N := n₁ + n₂
  let R := forcedEq k hk N t E
  have hrefl : ∀ u, R u u := fun _ _ _ ↦ rfl
  have hRsymm : ∀ {u v}, R u v → R v u := fun h col hcol ↦ (h col hcol).symm
  have htrans : ∀ {u v w}, R u v → R v w → R u w :=
    fun h1 h2 col hcol ↦ (h1 col hcol).trans (h2 col hcol)
  have hsnoc : ∀ p : Fin N × Fin N,
      (minPairCost k hk N (t + 1) (Fin.snoc E p) : ℝ) =
        (minPairCost k hk N t E : ℝ) + if R p.1 p.2 then 1 else 0 := fun p ↦ by
    dsimp only [R, N]
    rw [minPairCost_snoc_eq_add_ite hk E p]
    push_cast
    by_cases hR : forcedEq k hk (n₁ + n₂) t E p.1 p.2 <;> simp [hR]
  have h1 : (∑ p : Fin N × Fin N, (minPairCost k hk N (t + 1) (Fin.snoc E p) : ℝ)) =
      (∑ _p : Fin N × Fin N, (minPairCost k hk N t E : ℝ)) +
        ∑ p : Fin N × Fin N, (if R p.1 p.2 then (1 : ℝ) else 0) := by
    simp_rw [hsnoc]; exact Finset.sum_add_distrib
  have h2 : (∑ p : Fin N × Fin N,
      splitWeight n₁ n₂ p * (minPairCost k hk N (t + 1) (Fin.snoc E p) : ℝ)) =
      (minPairCost k hk N t E : ℝ) +
        ∑ p : Fin N × Fin N, splitWeight n₁ n₂ p * (if R p.1 p.2 then (1 : ℝ) else 0) := by
    simp_rw [hsnoc, mul_add]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_splitWeight_eq_one hn₁ hn₂, one_mul]
  rw [h1, h2, add_div]
  have hconst : (∑ _p : Fin N × Fin N, (minPairCost k hk N t E : ℝ)) / ((N : ℝ) ^ 2) =
      (minPairCost k hk N t E : ℝ) := by
    have hN_pos : (0 : ℝ) < (N : ℝ) ^ 2 := by
      have : 1 ≤ N := by dsimp [N]; omega
      positivity
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Fintype.card_fin]
    push_cast
    rw [ ← sq]
    exact mul_div_cancel_left₀ _ hN_pos.ne'
  rw [hconst, add_le_add_iff_left]
  have hL : (∑ p : Fin N × Fin N, (if R p.1 p.2 then (1 : ℝ) else 0)) =
      (#(Finset.univ.filter fun p : Fin N × Fin N ↦ R p.1 p.2) : ℝ) := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
  rw [hL, sum_splitWeight_apply hn₁ hn₂]
  have hR1 : (∑ q : Fin n₁ × Fin n₁, if R (Fin.castAdd n₂ q.1) (Fin.castAdd n₂ q.2)
        then (1 : ℝ) else 0) =
      (#(Finset.univ.filter fun q : Fin n₁ × Fin n₁ ↦
        R (Fin.castAdd n₂ q.1) (Fin.castAdd n₂ q.2)) : ℝ) := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
  have hR2 : (∑ q : Fin n₂ × Fin n₂, if R (Fin.natAdd n₁ q.1) (Fin.natAdd n₁ q.2)
        then (1 : ℝ) else 0) =
      (#(Finset.univ.filter fun q : Fin n₂ × Fin n₂ ↦
        R (Fin.natAdd n₁ q.1) (Fin.natAdd n₁ q.2)) : ℝ) := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
  rw [hR1, hR2, one_div_mul_eq_div, one_div_mul_eq_div]
  exact equiv_quad_bound hn₁ hn₂ R hrefl hRsymm htrans

private lemma meanPairCost_le_splitWeight_prod {k : ℕ} (hk : 1 ≤ k) {n₁ n₂ : ℕ}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (m : ℕ) :
    meanPairCost k hk (n₁ + n₂) m ≤
      ∑ E : Fin m → Fin (n₁ + n₂) × Fin (n₁ + n₂),
        (∏ r : Fin m, splitWeight n₁ n₂ (E r)) * (minPairCost k hk (n₁ + n₂) m E : ℝ) := by
  let N := n₁ + n₂
  let uW : Fin N × Fin N → ℝ := fun _ ↦ 1 / ((N : ℝ) ^ 2)
  let sW : Fin N × Fin N → ℝ := splitWeight n₁ n₂
  let H : ℕ → ℝ := fun t ↦
    ∑ E : Fin m → Fin N × Fin N,
      (∏ r : Fin m, if r.1 < t then uW (E r) else sW (E r)) *
        (minPairCost k hk N m E : ℝ)
  have hstep : ∀ t < m, H (t + 1) ≤ H t := by
    intro t ht
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨m', rfl⟩
    let tFin : Fin (m' + 1) := ⟨t, ht⟩
    let perm : Fin (m' + 1) ≃ Fin (m' + 1) := Equiv.swap tFin (Fin.last m')
    have hreindex : ∀ c : ℕ,
        H c = ∑ E : Fin (m' + 1) → Fin N × Fin N,
          (∏ r : Fin (m' + 1), if (perm r).1 < c then uW (E r) else sW (E r)) *
            (minPairCost k hk N (m' + 1) E : ℝ) := fun c ↦ by
      dsimp only [H]
      rw [← (Equiv.piCongrLeft' (fun _ ↦ Fin N × Fin N) perm).sum_comp]
      refine Finset.sum_congr rfl fun E _ ↦ ?_
      have hcost : minPairCost k hk N (m' + 1) (E ∘ perm) = minPairCost k hk N (m' + 1) E :=
        minPairCost_comp_equiv hk perm E
      have hprod : (∏ r : Fin (m' + 1),
          if r.1 < c then uW ((E ∘ perm) r) else sW ((E ∘ perm) r)) =
          ∏ r : Fin (m' + 1), if (perm r).1 < c then uW (E r) else sW (E r) := by
        rw [← perm.prod_comp]
        refine Finset.prod_congr rfl fun r _ ↦ ?_
        simp [perm]
      change (∏ r : Fin (m' + 1), if r.1 < c then uW ((E ∘ perm) r) else sW ((E ∘ perm) r)) *
          (minPairCost k hk N (m' + 1) (E ∘ perm) : ℝ) = _
      rw [hprod, hcost]
    let eqv : (Fin N × Fin N) × (Fin m' → Fin N × Fin N) ≃ (Fin (m' + 1) → Fin N × Fin N) :=
      { toFun := fun q ↦ Fin.snoc (α := fun _ ↦ Fin N × Fin N) q.2 q.1
        invFun := fun E ↦ (E (Fin.last m'), Fin.init E)
        left_inv := fun q ↦ Prod.ext
          (Fin.snoc_last (α := fun _ ↦ Fin N × Fin N) q.1 q.2)
          (funext fun i ↦ Fin.snoc_castSucc (α := fun _ ↦ Fin N × Fin N) q.1 q.2 i)
        right_inv := fun E ↦ Fin.snoc_init_self E }
    have hsnoc_sum : ∀ c : ℕ, H c =
        ∑ E₀ : Fin m' → Fin N × Fin N, ∑ p : Fin N × Fin N,
          (∏ r : Fin (m' + 1),
            if (perm r).1 < c then uW (Fin.snoc (α := fun _ ↦ Fin N × Fin N) E₀ p r)
            else sW (Fin.snoc (α := fun _ ↦ Fin N × Fin N) E₀ p r)) *
            (minPairCost k hk N (m' + 1) (Fin.snoc (α := fun _ ↦ Fin N × Fin N) E₀ p) : ℝ) :=
      fun c ↦ by
        rw [hreindex c, ← eqv.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ rfl
    rw [hsnoc_sum (t + 1), hsnoc_sum t]
    refine Finset.sum_le_sum fun E₀ _ ↦ ?_
    let prefProd : ℝ := ∏ r : Fin m',
      if (perm r.castSucc).1 < t then uW (E₀ r) else sW (E₀ r)
    have hpref_nn : 0 ≤ prefProd := Finset.prod_nonneg fun r _ ↦ by
      split_ifs
      · dsimp [uW]; positivity
      · exact splitWeight_nonneg n₁ n₂ _
    have hcast_eq : ∀ r : Fin m',
        ((perm r.castSucc).1 < t + 1) ↔ ((perm r.castSucc).1 < t) := by
      intro r
      have hne : perm r.castSucc ≠ tFin := by
        intro h
        have h1 : r.castSucc = perm tFin := by simpa [perm] using congrArg perm h
        have h2 : perm tFin = Fin.last m' := Equiv.swap_apply_left tFin (Fin.last m')
        exact Fin.castSucc_ne_last r (h1.trans h2)
      have hne_val : (perm r.castSucc).1 ≠ t := fun hv ↦ hne (Fin.ext hv)
      omega
    have hsplitL : ∀ p : Fin N × Fin N,
        (∏ r : Fin (m' + 1),
          if (perm r).1 < t + 1 then uW (Fin.snoc (α := fun _ ↦ Fin N × Fin N) E₀ p r)
          else sW (Fin.snoc (α := fun _ ↦ Fin N × Fin N) E₀ p r)) =
          prefProd * uW p := fun p ↦ by
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      have hlast : perm (Fin.last m') = tFin := Equiv.swap_apply_right tFin (Fin.last m')
      have hlt : (perm (Fin.last m')).1 < t + 1 := by rw [hlast]; exact Nat.lt_succ_self t
      simp only [hlt, ↓reduceIte]
      congr 1
      exact Finset.prod_congr rfl fun r _ ↦ by simp only [hcast_eq r]
    have hsplitR : ∀ p : Fin N × Fin N,
        (∏ r : Fin (m' + 1),
          if (perm r).1 < t then uW (Fin.snoc (α := fun _ ↦ Fin N × Fin N) E₀ p r)
          else sW (Fin.snoc (α := fun _ ↦ Fin N × Fin N) E₀ p r)) =
          prefProd * sW p := fun p ↦ by
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      have hlast : perm (Fin.last m') = tFin := Equiv.swap_apply_right tFin (Fin.last m')
      have hnlt : ¬ (perm (Fin.last m')).1 < t := by rw [hlast]; exact Nat.lt_irrefl t
      simp only [hnlt, ↓reduceIte]
      rfl
    change (∑ p : Fin N × Fin N,
        (∏ r : Fin (m' + 1),
          if (perm r).1 < t + 1 then uW (Fin.snoc (α := fun _ ↦ Fin N × Fin N) E₀ p r)
          else sW (Fin.snoc (α := fun _ ↦ Fin N × Fin N) E₀ p r)) *
          (minPairCost k hk N (m' + 1) (Fin.snoc (α := fun _ ↦ Fin N × Fin N) E₀ p) : ℝ)) ≤
      ∑ p : Fin N × Fin N,
        (∏ r : Fin (m' + 1),
          if (perm r).1 < t then uW (Fin.snoc (α := fun _ ↦ Fin N × Fin N) E₀ p r)
          else sW (Fin.snoc (α := fun _ ↦ Fin N × Fin N) E₀ p r)) *
          (minPairCost k hk N (m' + 1) (Fin.snoc (α := fun _ ↦ Fin N × Fin N) E₀ p) : ℝ)
    simp_rw [hsplitL, hsplitR, mul_assoc, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hpref_nn
    have huW : (∑ p : Fin N × Fin N,
        uW p * (minPairCost k hk N (m' + 1) (Fin.snoc (α := fun _ ↦ Fin N × Fin N) E₀ p) : ℝ)) =
        (∑ p : Fin N × Fin N,
          (minPairCost k hk N (m' + 1) (Fin.snoc (α := fun _ ↦ Fin N × Fin N) E₀ p) : ℝ)) /
          ((N : ℝ) ^ 2) := by
      dsimp only [uW]
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ ↦ one_div_mul_eq_div _ _
    rw [huW]
    exact step_snoc_splitWeight_ge hk hn₁ hn₂ E₀
  have hchain : H m ≤ H 0 := by
    have hall : ∀ t ≤ m, H t ≤ H 0 := by
      intro t
      induction t with
      | zero => intro _; exact le_rfl
      | succ j ih =>
        intro hj
        exact (hstep j (Nat.lt_of_succ_le hj)).trans (ih (Nat.le_of_succ_le hj))
    exact hall m le_rfl
  have hHm : H m = meanPairCost k hk N m := by
    dsimp only [H, meanPairCost]
    have hN0 : N ≠ 0 := by dsimp [N]; omega
    simp only [hN0, ↓reduceIte]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun E _ ↦ ?_
    have hprod : (∏ r : Fin m, if r.1 < m then uW (E r) else sW (E r)) =
        1 / (((N : ℝ) ^ 2) ^ m) := by
      have h1 : ∀ r : Fin m, (if r.1 < m then uW (E r) else sW (E r)) = 1 / ((N : ℝ) ^ 2) :=
        fun r ↦ by simp [r.2, uW]
      simp_rw [h1]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_div_pow]
    rw [hprod, one_div_mul_eq_div]
  have hH0 : H 0 = ∑ E : Fin m → Fin N × Fin N,
      (∏ r : Fin m, sW (E r)) * (minPairCost k hk N m E : ℝ) := by
    dsimp only [H]
    exact Finset.sum_congr rfl fun E _ ↦
      congrArg (· * _) (Finset.prod_congr rfl fun r _ ↦ by simp)
  rwa [hHm, hH0] at hchain

private lemma meanPairCost_binomial_subadditivity {k : ℕ} (hk : 1 ≤ k) {n₁ n₂ : ℕ}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (m : ℕ) :
    meanPairCost k hk (n₁ + n₂) m ≤
      ∑ r ∈ Finset.range (m + 1),
        (m.choose r : ℝ) * ((n₁ : ℝ) / ((n₁ + n₂ : ℕ) : ℝ)) ^ r *
          ((n₂ : ℝ) / ((n₁ + n₂ : ℕ) : ℝ)) ^ (m - r) *
          (meanPairCost k hk n₁ r + meanPairCost k hk n₂ (m - r)) := by
  let N := n₁ + n₂
  have hN_eq : (N : ℝ) = (n₁ : ℝ) + (n₂ : ℝ) := by dsimp [N]; push_cast; rfl
  have hn₁_pos : (0 : ℝ) < n₁ := Nat.cast_pos.mpr hn₁
  have hn₂_pos : (0 : ℝ) < n₂ := Nat.cast_pos.mpr hn₂
  have hN_pos : (0 : ℝ) < N := by linarith
  let isLeft : Fin N × Fin N → Bool := fun p ↦ decide (p.1.1 < n₁ ∧ p.2.1 < n₁)
  let isBlock : (Fin m → Fin N × Fin N) → Prop :=
    fun E ↦ ∀ r : Fin m, (E r).1.1 < n₁ ∧ (E r).2.1 < n₁ ∨ n₁ ≤ (E r).1.1 ∧ n₁ ≤ (E r).2.1
  have hzero_off : ∀ E : Fin m → Fin N × Fin N, ¬ isBlock E →
      (∏ r : Fin m, splitWeight n₁ n₂ (E r)) = 0 := by
    intro E hnot
    unfold isBlock at hnot
    push Not at hnot
    obtain ⟨r, hr1, hr2⟩ := hnot
    refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
    unfold splitWeight
    split_ifs with hc1 hc2
    · have := hr1 hc1.1; omega
    · have := hr2 hc2.1; omega
    · rfl
  let blockExpect : (Fin m → Bool) → ℝ := fun B ↦
    let r := #(Finset.univ.filter fun i : Fin m ↦ B i = true)
    ((n₁ : ℝ) / (N : ℝ)) ^ r * ((n₂ : ℝ) / (N : ℝ)) ^ (m - r) *
      (meanPairCost k hk n₁ r + meanPairCost k hk n₂ (m - r))
  have hdecomp : (∑ E : Fin m → Fin N × Fin N,
      (∏ r : Fin m, splitWeight n₁ n₂ (E r)) * (minPairCost k hk N m E : ℝ)) ≤
      ∑ B : Fin m → Bool, blockExpect B := by
    have hfilter : (∑ E : Fin m → Fin N × Fin N,
        (∏ r : Fin m, splitWeight n₁ n₂ (E r)) * (minPairCost k hk N m E : ℝ)) =
        ∑ B : Fin m → Bool,
          ∑ E ∈ Finset.univ.filter (fun E : Fin m → Fin N × Fin N ↦
              isBlock E ∧ (fun i ↦ isLeft (E i)) = B),
            (∏ r : Fin m, splitWeight n₁ n₂ (E r)) * (minPairCost k hk N m E : ℝ) := by
      rw [← Finset.sum_biUnion]
      · symm
        refine Finset.sum_subset (Finset.subset_univ _) fun E _ hnot ↦ ?_
        simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and,
          not_exists] at hnot
        have hnb : ¬ isBlock E := fun hb ↦ hnot (fun i ↦ isLeft (E i)) ⟨hb, rfl⟩
        rw [hzero_off E hnb, zero_mul]
      · intro B₁ _ B₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro E h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)
    rw [hfilter]
    refine Finset.sum_le_sum fun B _ ↦ ?_
    set S_T := Finset.univ.filter (fun i : Fin m ↦ B i = true)
    set S_F := Finset.univ.filter (fun i : Fin m ↦ B i = false)
    set r := #S_T
    have hr_add : r + #S_F = m := by
      have h := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin m))) (p := fun i : Fin m ↦ B i = true)
      simpa [S_T, S_F, r] using h
    have hSF_card : #S_F = m - r := by omega
    let e₁ : Fin r ≃ {i : Fin m // B i = true} :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_of_subtype S_T (by simp [S_T])])).symm
    let e₂ : Fin (m - r) ≃ {i : Fin m // B i = false} :=
      (Fintype.equivFinOfCardEq (by
        rw [Fintype.card_of_subtype S_F (by simp [S_F]), hSF_card])).symm
    let mkConfig : (Fin r → Fin n₁ × Fin n₁) × (Fin (m - r) → Fin n₂ × Fin n₂) →
        (Fin m → Fin N × Fin N) := fun q i ↦
      if hB : B i = true then
        let p := q.1 (e₁.symm ⟨i, hB⟩)
        (Fin.castAdd n₂ p.1, Fin.castAdd n₂ p.2)
      else
        have hBf : B i = false := Bool.eq_false_iff.mpr hB
        let p := q.2 (e₂.symm ⟨i, hBf⟩)
        (Fin.natAdd n₁ p.1, Fin.natAdd n₁ p.2)
    have hmk_mem : ∀ q, mkConfig q ∈ Finset.univ.filter
        (fun E : Fin m → Fin N × Fin N ↦ isBlock E ∧ (fun i ↦ isLeft (E i)) = B) := by
      intro q
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨fun i ↦ ?_, funext fun i ↦ ?_⟩⟩
      · dsimp only [mkConfig]
        split_ifs with hB
        · exact Or.inl ⟨(q.1 _).1.2, (q.1 _).2.2⟩
        · exact Or.inr ⟨Nat.le_add_right n₁ _, Nat.le_add_right n₁ _⟩
      · dsimp only [mkConfig, isLeft]
        split_ifs with hB
        · simp [(q.1 _).1.2, (q.1 _).2.2, hB]
        · simp [Bool.eq_false_iff.mpr hB]
    have hmc_true : ∀ q (j : Fin r),
        mkConfig q (e₁ j).1 = (Fin.castAdd n₂ (q.1 j).1, Fin.castAdd n₂ (q.1 j).2) := fun q j ↦ by
      dsimp only [mkConfig]
      split_ifs with hB
      · simp [e₁.symm_apply_apply]
      · exact absurd (e₁ j).2 hB
    have hmc_false : ∀ q (j : Fin (m - r)),
        mkConfig q (e₂ j).1 = (Fin.natAdd n₁ (q.2 j).1, Fin.natAdd n₁ (q.2 j).2) := fun q j ↦ by
      dsimp only [mkConfig]
      split_ifs with hB
      · exfalso; rw [(e₂ j).2] at hB; exact Bool.false_ne_true hB
      · simp [e₂.symm_apply_apply]
    have hmk_inj : Function.Injective mkConfig := by
      rintro ⟨E₁, E₂⟩ ⟨E₁', E₂'⟩ heq
      refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)
      · have hi := congrFun heq (e₁ j).1
        rw [hmc_true, hmc_true] at hi
        exact Prod.ext (Fin.castAdd_injective n₁ n₂ (congrArg Prod.fst hi))
          (Fin.castAdd_injective n₁ n₂ (congrArg Prod.snd hi))
      · have hi := congrFun heq (e₂ j).1
        rw [hmc_false, hmc_false] at hi
        exact Prod.ext (Fin.natAdd_injective n₂ n₁ (congrArg Prod.fst hi))
          (Fin.natAdd_injective n₂ n₁ (congrArg Prod.snd hi))
    have hmk_surj : ∀ E ∈ Finset.univ.filter
        (fun E : Fin m → Fin N × Fin N ↦ isBlock E ∧ (fun i ↦ isLeft (E i)) = B),
        ∃ q, mkConfig q = E := by
      intro E hE
      rcases (Finset.mem_filter.mp hE).2 with ⟨hblk, hB_eq⟩
      have hBi : ∀ i : Fin m, isLeft (E i) = B i := congrFun hB_eq
      let E₁ : Fin r → Fin n₁ × Fin n₁ := fun j ↦
        have hL : (E (e₁ j).1).1.1 < n₁ ∧ (E (e₁ j).1).2.1 < n₁ :=
          of_decide_eq_true ((hBi (e₁ j).1).trans (e₁ j).2)
        (⟨(E (e₁ j).1).1.1, hL.1⟩, ⟨(E (e₁ j).1).2.1, hL.2⟩)
      let E₂ : Fin (m - r) → Fin n₂ × Fin n₂ := fun j ↦
        have hR : n₁ ≤ (E (e₂ j).1).1.1 ∧ n₁ ≤ (E (e₂ j).1).2.1 :=
          (hblk (e₂ j).1).resolve_left (of_decide_eq_false ((hBi (e₂ j).1).trans (e₂ j).2))
        (⟨(E (e₂ j).1).1.1 - n₁, by have := (E (e₂ j).1).1.2; dsimp [N] at this; omega⟩,
         ⟨(E (e₂ j).1).2.1 - n₁, by have := (E (e₂ j).1).2.2; dsimp [N] at this; omega⟩)
      refine ⟨(E₁, E₂), funext fun i ↦ ?_⟩
      dsimp only [mkConfig]
      split_ifs with hB_true
      · have hsym : e₁ (e₁.symm ⟨i, hB_true⟩) = ⟨i, hB_true⟩ := e₁.apply_symm_apply _
        ext <;> simp [E₁, hsym]
      · have hBf : B i = false := Bool.eq_false_iff.mpr hB_true
        have hR : n₁ ≤ (E i).1.1 ∧ n₁ ≤ (E i).2.1 :=
          (hblk i).resolve_left (of_decide_eq_false ((hBi i).trans hBf))
        have hsym : e₂ (e₂.symm ⟨i, hBf⟩) = ⟨i, hBf⟩ := e₂.apply_symm_apply _
        ext
        · dsimp [E₂]; rw [hsym]; exact Nat.add_sub_of_le hR.1
        · dsimp [E₂]; rw [hsym]; exact Nat.add_sub_of_le hR.2
    have hprod_val : ∀ q,
        (∏ i : Fin m, splitWeight n₁ n₂ (mkConfig q i)) =
          ((n₁ : ℝ) / (N : ℝ)) ^ r * ((n₂ : ℝ) / (N : ℝ)) ^ (m - r) /
            ((((n₁ : ℝ) ^ 2) ^ r) * (((n₂ : ℝ) ^ 2) ^ (m - r))) := by
      intro q
      have hfactor : ∀ i : Fin m,
          splitWeight n₁ n₂ (mkConfig q i) =
            if B i = true then 1 / ((N : ℝ) * (n₁ : ℝ)) else 1 / ((N : ℝ) * (n₂ : ℝ)) := by
        intro i
        dsimp only [mkConfig, splitWeight, N]
        by_cases hBi : B i = true <;> simp [hBi]
      simp_rw [hfactor]
      rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin m))
        (fun i : Fin m ↦ B i = true)]
      have h1 : (∏ i ∈ Finset.univ.filter (fun i : Fin m ↦ B i = true),
          (if B i = true then 1 / ((N : ℝ) * (n₁ : ℝ)) else 1 / ((N : ℝ) * (n₂ : ℝ)))) =
          (1 / ((N : ℝ) * (n₁ : ℝ))) ^ r := by
        rw [Finset.prod_congr rfl (g := fun _ ↦ 1 / ((N : ℝ) * (n₁ : ℝ)))
          (fun i hi ↦ by have h := (Finset.mem_filter.mp hi).2; simp [h]), Finset.prod_const]
      have h2 : (∏ i ∈ Finset.univ.filter (fun i : Fin m ↦ ¬ B i = true),
          (if B i = true then 1 / ((N : ℝ) * (n₁ : ℝ)) else 1 / ((N : ℝ) * (n₂ : ℝ)))) =
          (1 / ((N : ℝ) * (n₂ : ℝ))) ^ (m - r) := by
        have hcard : #(Finset.univ.filter fun i : Fin m ↦ ¬ B i = true) = m - r := by
          simpa [S_F] using hSF_card
        rw [Finset.prod_congr rfl (g := fun _ ↦ 1 / ((N : ℝ) * (n₂ : ℝ)))
          (fun i hi ↦ by have h := (Finset.mem_filter.mp hi).2; simp [h]),
          Finset.prod_const, hcard]
      rw [h1, h2]
      simp only [div_pow, mul_pow, one_pow]
      field_simp [hn₁_pos.ne', hn₂_pos.ne', hN_pos.ne']
      simp only [← pow_mul, mul_comm 2]
    have hcost_sub : ∀ q,
        minPairCost k hk N m (mkConfig q) ≤
          minPairCost k hk n₁ r q.1 + minPairCost k hk n₂ (m - r) q.2 := by
      rintro ⟨E₁, E₂⟩
      obtain ⟨col₁, hcol₁⟩ := exists_pairCost_eq_minPairCost hk E₁
      obtain ⟨col₂, hcol₂⟩ := exists_pairCost_eq_minPairCost hk E₂
      let col : Fin N → Fin k := fun u ↦
        if hu : u.1 < n₁ then col₁ ⟨u.1, hu⟩
        else col₂ ⟨u.1 - n₁, by have := u.2; dsimp [N] at this; omega⟩
      refine (minPairCost_le hk (mkConfig (E₁, E₂)) col).trans ?_
      rw [← hcol₁, ← hcol₂]
      dsimp only [pairCost]
      rw [Finset.card_eq_sum_ones, Finset.card_eq_sum_ones, Finset.card_eq_sum_ones,
        Finset.sum_filter, Finset.sum_filter, Finset.sum_filter]
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin m))
        (fun i : Fin m ↦ B i = true)]
      have hL_sum : (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ B i = true),
          if col (mkConfig (E₁, E₂) i).1 = col (mkConfig (E₁, E₂) i).2 then 1 else 0) =
          ∑ j : Fin r, if col₁ (E₁ j).1 = col₁ (E₁ j).2 then 1 else 0 := by
        rw [← Finset.sum_coe_sort (Finset.univ.filter fun i : Fin m ↦ B i = true)]
        let eqv1 : Fin r ≃ {x // x ∈ Finset.univ.filter fun i : Fin m ↦ B i = true} :=
          e₁.trans (Equiv.subtypeEquivRight fun i ↦ by simp)
        rw [← eqv1.sum_comp]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hc1 : col (mkConfig (E₁, E₂) (eqv1 j).1).1 = col₁ (E₁ j).1 := by
          change col (mkConfig (E₁, E₂) (e₁ j).1).1 = col₁ (E₁ j).1
          rw [hmc_true (E₁, E₂) j]
          simp [col, Fin.val_castAdd, (E₁ j).1.2]
        have hc2 : col (mkConfig (E₁, E₂) (eqv1 j).1).2 = col₁ (E₁ j).2 := by
          change col (mkConfig (E₁, E₂) (e₁ j).1).2 = col₁ (E₁ j).2
          rw [hmc_true (E₁, E₂) j]
          simp [col, Fin.val_castAdd, (E₁ j).2.2]
        simp only [hc1, hc2]
      have hR_sum : (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ ¬ B i = true),
          if col (mkConfig (E₁, E₂) i).1 = col (mkConfig (E₁, E₂) i).2 then 1 else 0) =
          ∑ j : Fin (m - r), if col₂ (E₂ j).1 = col₂ (E₂ j).2 then 1 else 0 := by
        rw [← Finset.sum_coe_sort (Finset.univ.filter fun i : Fin m ↦ ¬ B i = true)]
        let eqv2 : Fin (m - r) ≃ {x // x ∈ Finset.univ.filter fun i : Fin m ↦ ¬ B i = true} :=
          e₂.trans (Equiv.subtypeEquivRight fun i ↦ by simp [Bool.not_eq_true])
        rw [← eqv2.sum_comp]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hc1 : col (mkConfig (E₁, E₂) (eqv2 j).1).1 = col₂ (E₂ j).1 := by
          change col (mkConfig (E₁, E₂) (e₂ j).1).1 = col₂ (E₂ j).1
          rw [hmc_false (E₁, E₂) j]
          have hx1 : ¬ (n₁ + (E₂ j).1.1) < n₁ := Nat.not_lt.mpr (Nat.le_add_right n₁ _)
          simp [col, Fin.val_natAdd, hx1]
        have hc2 : col (mkConfig (E₁, E₂) (eqv2 j).1).2 = col₂ (E₂ j).2 := by
          change col (mkConfig (E₁, E₂) (e₂ j).1).2 = col₂ (E₂ j).2
          rw [hmc_false (E₁, E₂) j]
          have hx2 : ¬ (n₁ + (E₂ j).2.1) < n₁ := Nat.not_lt.mpr (Nat.le_add_right n₁ _)
          simp [col, Fin.val_natAdd, hx2]
        simp only [hc1, hc2]
      rw [hL_sum, hR_sum]
    have hbij_sum : (∑ E ∈ Finset.univ.filter
          (fun E : Fin m → Fin N × Fin N ↦ isBlock E ∧ (fun i ↦ isLeft (E i)) = B),
          (∏ i : Fin m, splitWeight n₁ n₂ (E i)) * (minPairCost k hk N m E : ℝ)) =
        ∑ q : (Fin r → Fin n₁ × Fin n₁) × (Fin (m - r) → Fin n₂ × Fin n₂),
          (∏ i : Fin m, splitWeight n₁ n₂ (mkConfig q i)) *
            (minPairCost k hk N m (mkConfig q) : ℝ) := by
      symm
      refine Finset.sum_bij (fun q _ ↦ mkConfig q) (fun q _ ↦ hmk_mem q)
        (fun _ _ _ _ h ↦ hmk_inj h) (fun E hE ↦ ?_) (fun _ _ ↦ rfl)
      obtain ⟨q, rfl⟩ := hmk_surj E hE
      exact ⟨q, Finset.mem_univ _, rfl⟩
    rw [hbij_sum]
    set W_B := ((n₁ : ℝ) / (N : ℝ)) ^ r * ((n₂ : ℝ) / (N : ℝ)) ^ (m - r) /
      ((((n₁ : ℝ) ^ 2) ^ r) * (((n₂ : ℝ) ^ 2) ^ (m - r)))
    have hW_nn : 0 ≤ W_B := by positivity
    calc ∑ q : (Fin r → Fin n₁ × Fin n₁) × (Fin (m - r) → Fin n₂ × Fin n₂),
          (∏ i : Fin m, splitWeight n₁ n₂ (mkConfig q i)) *
            (minPairCost k hk N m (mkConfig q) : ℝ)
        ≤ ∑ q : (Fin r → Fin n₁ × Fin n₁) × (Fin (m - r) → Fin n₂ × Fin n₂),
          W_B * ((minPairCost k hk n₁ r q.1 : ℝ) + (minPairCost k hk n₂ (m - r) q.2 : ℝ)) := by
            refine Finset.sum_le_sum fun q _ ↦ ?_
            rw [hprod_val q]
            exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcost_sub q) hW_nn
      _ = blockExpect B := by
          have hblk_eq : blockExpect B =
              ((n₁ : ℝ) / (N : ℝ)) ^ r * ((n₂ : ℝ) / (N : ℝ)) ^ (m - r) *
                (meanPairCost k hk n₁ r + meanPairCost k hk n₂ (m - r)) := rfl
          rw [hblk_eq, ← Finset.mul_sum, Fintype.sum_prod_type]
          simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_prod,
            Fintype.card_fin]
          have hn₁0 : n₁ ≠ 0 := by omega
          have hn₂0 : n₂ ≠ 0 := by omega
          dsimp only [W_B, meanPairCost]
          simp only [hn₁0, hn₂0, ↓reduceIte]
          push_cast
          rw [← sq (n₁ : ℝ), ← sq (n₂ : ℝ), ← Finset.mul_sum]
          field_simp [hn₁_pos.ne', hn₂_pos.ne', hN_pos.ne']
  refine (meanPairCost_le_splitWeight_prod hk hn₁ hn₂ m).trans (hdecomp.trans_eq ?_)
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun B : Fin m → Bool ↦ #(Finset.univ.filter fun i : Fin m ↦ B i = true))
    (t := Finset.range (m + 1))
    (fun B _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
      ((Finset.card_filter_le _ _).trans_eq (by simp))))]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hconst : ∀ B ∈ Finset.univ.filter
      (fun B : Fin m → Bool ↦ #(Finset.univ.filter fun i : Fin m ↦ B i = true) = r),
      blockExpect B =
        ((n₁ : ℝ) / (N : ℝ)) ^ r * ((n₂ : ℝ) / (N : ℝ)) ^ (m - r) *
          (meanPairCost k hk n₁ r + meanPairCost k hk n₂ (m - r)) := fun B hB ↦ by
    dsimp only [blockExpect]
    rw [(Finset.mem_filter.mp hB).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hcard_bool : #(Finset.univ.filter
      (fun B : Fin m → Bool ↦ #(Finset.univ.filter fun i : Fin m ↦ B i = true) = r)) =
      m.choose r := by
    let eqvB : (Fin m → Bool) ≃ Finset (Fin m) :=
      { toFun := fun B ↦ Finset.univ.filter (fun i ↦ B i = true)
        invFun := fun S i ↦ decide (i ∈ S)
        left_inv := fun B ↦ funext fun i ↦ by simp
        right_inv := fun S ↦ by ext i; simp }
    have hm_card : m = #(Finset.univ : Finset (Fin m)) := by simp
    conv_rhs => rw [hm_card, ← Finset.card_powersetCard r (Finset.univ : Finset (Fin m))]
    refine Finset.card_bij (fun B _ ↦ eqvB B)
      (fun B hB ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hB).2⟩)
      (fun _ _ _ _ h ↦ eqvB.injective h)
      (fun S hS ↦ ⟨eqvB.symm S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        change #(eqvB (eqvB.symm S)) = r
        rw [eqvB.apply_symm_apply]
        exact (Finset.mem_powersetCard.mp hS).2⟩,
        eqvB.apply_symm_apply S⟩)
  rw [hcard_bool]
  dsimp only [N]
  ring

private noncomputable def poissonWeight (lam : ℝ) (m : ℕ) : ℝ :=
  Real.exp (-lam) * (lam ^ m / (m.factorial : ℝ))

private lemma poissonWeight_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (m : ℕ) :
    0 ≤ poissonWeight lam m := by
  unfold poissonWeight; positivity

private lemma hasSum_poissonWeight (lam : ℝ) :
    HasSum (poissonWeight lam) 1 := by
  unfold poissonWeight
  have hexp : HasSum (fun m : ℕ ↦ lam ^ m / (m.factorial : ℝ)) (Real.exp lam) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp lam
  have hmul := hexp.mul_left (Real.exp (-lam))
  rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul

private lemma tsum_poissonWeight (lam : ℝ) :
    (∑' m : ℕ, poissonWeight lam m) = 1 :=
  (hasSum_poissonWeight lam).tsum_eq

private lemma hasSum_poissonWeight_mul_nat (lam : ℝ) :
    HasSum (fun m : ℕ ↦ poissonWeight lam m * (m : ℝ)) lam := by
  have hshift : HasSum (fun m : ℕ ↦ poissonWeight lam (m + 1) * ((m + 1 : ℕ) : ℝ)) lam := by
    have heq : (fun m : ℕ ↦ poissonWeight lam (m + 1) * ((m + 1 : ℕ) : ℝ)) =
        fun m : ℕ ↦ lam * poissonWeight lam m := by
      ext m
      unfold poissonWeight
      rw [pow_succ, Nat.factorial_succ]
      push_cast
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hm1]
    rw [heq]
    simpa using (hasSum_poissonWeight lam).mul_left lam
  rw [← hasSum_nat_add_iff' 1]
  simpa using hshift

private lemma hasSum_poissonWeight_mul_sq_sub (lam : ℝ) :
    HasSum (fun m : ℕ ↦ poissonWeight lam m * ((m : ℝ) - lam) ^ 2) lam := by
  have h2 : HasSum (fun m : ℕ ↦ poissonWeight lam m * ((m : ℝ) * ((m : ℝ) - 1))) (lam ^ 2) := by
    have hshift : HasSum (fun m : ℕ ↦
        poissonWeight lam (m + 2) * (((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1))) (lam ^ 2) := by
      have heq : (fun m : ℕ ↦
          poissonWeight lam (m + 2) * (((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1))) =
          fun m : ℕ ↦ lam ^ 2 * poissonWeight lam m := by
        ext m
        unfold poissonWeight
        rw [pow_add, Nat.factorial_succ (m + 1), Nat.factorial_succ m]
        push_cast
        have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
        have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
        field_simp [hm1, hm2]
        ring
      rw [heq]
      simpa using (hasSum_poissonWeight lam).mul_left (lam ^ 2)
    rw [← hasSum_nat_add_iff' 2]
    simpa [Finset.sum_range_succ] using hshift
  have h1 := hasSum_poissonWeight_mul_nat lam
  have h0 := (hasSum_poissonWeight lam).mul_right (lam ^ 2)
  have hlin := ((h2.add h1).sub (h1.mul_right (2 * lam))).add h0
  rw [show lam ^ 2 + lam - lam * (2 * lam) + 1 * lam ^ 2 = lam by ring] at hlin
  exact hlin.congr_fun fun m ↦ by ring

/-- Poissonized expected minimum monochromatic pair count at Poisson mean `γ * n`. -/
noncomputable def poissonCost (k : ℕ) (hk : 1 ≤ k) (γ : ℝ) (n : ℕ) : ℝ :=
  ∑' m : ℕ, poissonWeight (γ * (n : ℝ)) m * meanPairCost k hk n m

private lemma summable_poissonCost_term {k : ℕ} (hk : 1 ≤ k) {γ : ℝ} (hγ : 0 ≤ γ) (n : ℕ) :
    Summable (fun m : ℕ ↦ poissonWeight (γ * (n : ℝ)) m * meanPairCost k hk n m) := by
  refine Summable.of_nonneg_of_le
    (fun m ↦ mul_nonneg (poissonWeight_nonneg (by positivity) m) (meanPairCost_nonneg hk n m))
    (fun m ↦ mul_le_mul_of_nonneg_left (meanPairCost_le_length hk n m)
      (poissonWeight_nonneg (by positivity) m))
    (hasSum_poissonWeight_mul_nat (γ * (n : ℝ))).summable

/-- Nonnegativity and linear upper bound `0 ≤ poissonCost k hk γ n ≤ γ * n`. -/
theorem poissonCost_bounds {k : ℕ} (hk : 1 ≤ k) {γ : ℝ} (hγ : 0 ≤ γ) (n : ℕ) :
    0 ≤ poissonCost k hk γ n ∧ poissonCost k hk γ n ≤ γ * (n : ℝ) := by
  have hs := summable_poissonCost_term hk hγ n
  constructor
  · exact tsum_nonneg fun m ↦
      mul_nonneg (poissonWeight_nonneg (by positivity) m) (meanPairCost_nonneg hk n m)
  · exact (hs.tsum_le_tsum (fun m ↦
      mul_le_mul_of_nonneg_left (meanPairCost_le_length hk n m)
        (poissonWeight_nonneg (by positivity) m))
      (hasSum_poissonWeight_mul_nat (γ * (n : ℝ))).summable).trans_eq
      (hasSum_poissonWeight_mul_nat (γ * (n : ℝ))).tsum_eq

/-- Positive-index subadditivity of `poissonCost k hk γ` on `ℕ`. -/
theorem posSubadditive_poissonCost {k : ℕ} (hk : 1 ≤ k) {γ : ℝ} (hγ : 0 ≤ γ) :
    Subadditive.PosSubadditive (poissonCost k hk γ) := by
  intro n₁ n₂ hn₁ hn₂
  set N := n₁ + n₂
  have hn₁_pos : (0 : ℝ) < n₁ := Nat.cast_pos.mpr hn₁
  have hn₂_pos : (0 : ℝ) < n₂ := Nat.cast_pos.mpr hn₂
  have hN_eq : (N : ℝ) = (n₁ : ℝ) + (n₂ : ℝ) := by dsimp [N]; push_cast; rfl
  have hN_pos : (0 : ℝ) < N := by linarith
  let a₁ : ℕ → ℝ := fun r ↦ poissonWeight (γ * (n₁ : ℝ)) r * meanPairCost k hk n₁ r
  let b₁ : ℕ → ℝ := fun s ↦ poissonWeight (γ * (n₂ : ℝ)) s
  let a₂ : ℕ → ℝ := fun r ↦ poissonWeight (γ * (n₁ : ℝ)) r
  let b₂ : ℕ → ℝ := fun s ↦ poissonWeight (γ * (n₂ : ℝ)) s * meanPairCost k hk n₂ s
  have hterm : ∀ m : ℕ,
      poissonWeight (γ * (N : ℝ)) m * meanPairCost k hk N m ≤
        (∑ r ∈ Finset.range (m + 1), a₁ r * b₁ (m - r)) +
          (∑ r ∈ Finset.range (m + 1), a₂ r * b₂ (m - r)) := by
    intro m
    have hbin : meanPairCost k hk N m ≤
        ∑ r ∈ Finset.range (m + 1),
          (m.choose r : ℝ) * ((n₁ : ℝ) / (N : ℝ)) ^ r * ((n₂ : ℝ) / (N : ℝ)) ^ (m - r) *
            (meanPairCost k hk n₁ r + meanPairCost k hk n₂ (m - r)) :=
      meanPairCost_binomial_subadditivity hk hn₁ hn₂ m
    have hmul := mul_le_mul_of_nonneg_left hbin
      (poissonWeight_nonneg (lam := γ * (N : ℝ)) (by positivity) m)
    refine hmul.trans_eq ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr_le : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hchoose : (m.choose r : ℝ) =
        (m.factorial : ℝ) / ((r.factorial : ℝ) * ((m - r).factorial : ℝ)) := by
      have hnat := Nat.choose_mul_factorial_mul_factorial hr_le
      have hden : (0 : ℝ) < (r.factorial : ℝ) * ((m - r).factorial : ℝ) := by positivity
      rw [eq_div_iff hden.ne']
      exact_mod_cast (by linarith [hnat] : m.choose r * (r.factorial * (m - r).factorial) =
        m.factorial)
    have hexp : Real.exp (-(γ * (N : ℝ))) =
        Real.exp (-(γ * (n₁ : ℝ))) * Real.exp (-(γ * (n₂ : ℝ))) := by
      rw [← Real.exp_add, hN_eq]; congr 1; ring
    have hpow : (γ * (N : ℝ)) ^ m * ((n₁ : ℝ) / (N : ℝ)) ^ r * ((n₂ : ℝ) / (N : ℝ)) ^ (m - r) =
        (γ * (n₁ : ℝ)) ^ r * (γ * (n₂ : ℝ)) ^ (m - r) := by
      rw [show (γ * (N : ℝ)) ^ m = (γ * (N : ℝ)) ^ r * (γ * (N : ℝ)) ^ (m - r) by
        rw [← pow_add, Nat.add_sub_of_le hr_le]]
      simp only [mul_pow, div_pow]
      field_simp [hN_pos.ne']
    dsimp only [a₁, b₁, a₂, b₂, poissonWeight]
    rw [hchoose, hexp]
    have hfac_m : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hfac_r : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    have hfac_mr : ((m - r).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - r))
    calc Real.exp (-(γ * (n₁ : ℝ))) * Real.exp (-(γ * (n₂ : ℝ))) *
          ((γ * (N : ℝ)) ^ m / (m.factorial : ℝ)) *
          ((m.factorial : ℝ) / ((r.factorial : ℝ) * ((m - r).factorial : ℝ)) *
            ((n₁ : ℝ) / (N : ℝ)) ^ r * ((n₂ : ℝ) / (N : ℝ)) ^ (m - r) *
            (meanPairCost k hk n₁ r + meanPairCost k hk n₂ (m - r)))
        = Real.exp (-(γ * (n₁ : ℝ))) * Real.exp (-(γ * (n₂ : ℝ))) *
          (((γ * (N : ℝ)) ^ m * ((n₁ : ℝ) / (N : ℝ)) ^ r * ((n₂ : ℝ) / (N : ℝ)) ^ (m - r)) /
            ((r.factorial : ℝ) * ((m - r).factorial : ℝ))) *
          (meanPairCost k hk n₁ r + meanPairCost k hk n₂ (m - r)) := by
            field_simp [hfac_m, hfac_r, hfac_mr]
      _ = Real.exp (-(γ * (n₁ : ℝ))) * Real.exp (-(γ * (n₂ : ℝ))) *
          (((γ * (n₁ : ℝ)) ^ r * (γ * (n₂ : ℝ)) ^ (m - r)) /
            ((r.factorial : ℝ) * ((m - r).factorial : ℝ))) *
          (meanPairCost k hk n₁ r + meanPairCost k hk n₂ (m - r)) := by rw [hpow]
      _ = _ := by field_simp [hfac_r, hfac_mr]
  have hsN := summable_poissonCost_term hk hγ N
  have hsa₁ := summable_poissonCost_term hk hγ n₁
  have hsb₁ := (hasSum_poissonWeight (γ * (n₂ : ℝ))).summable
  have hsa₂ := (hasSum_poissonWeight (γ * (n₁ : ℝ))).summable
  have hsb₂ := summable_poissonCost_term hk hγ n₂
  let c₁ : ℕ → ℝ := fun m ↦ ∑ r ∈ Finset.range (m + 1), a₁ r * b₁ (m - r)
  let c₂ : ℕ → ℝ := fun m ↦ ∑ r ∈ Finset.range (m + 1), a₂ r * b₂ (m - r)
  have hpart : ∀ M : ℕ,
      ∑ m ∈ Finset.range M, poissonWeight (γ * (N : ℝ)) m * meanPairCost k hk N m ≤
        poissonCost k hk γ n₁ + poissonCost k hk γ n₂ := by
    intro M
    have hleM : ∑ m ∈ Finset.range M, poissonWeight (γ * (N : ℝ)) m * meanPairCost k hk N m ≤
        (∑ m ∈ Finset.range M, c₁ m) + (∑ m ∈ Finset.range M, c₂ m) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun m _ ↦ hterm m
    have hc_bound : ∀ (f g : ℕ → ℝ), (∀ r, 0 ≤ f r) → (∀ s, 0 ≤ g s) →
        Summable f → Summable g →
        ∑ m ∈ Finset.range M, (∑ r ∈ Finset.range (m + 1), f r * g (m - r)) ≤
          (∑' r, f r) * (∑' s, g s) := by
      intro f g hf_nn hg_nn hf hg
      let emb : (Σ _m : ℕ, ℕ) → ℕ × ℕ := fun p ↦ (p.2, p.1 - p.2)
      have hinj : Set.InjOn emb
          ((Finset.sigma (Finset.range M) fun m ↦ Finset.range (m + 1)) : Set (Σ _ : ℕ, ℕ)) := by
        rintro ⟨m₁, r₁⟩ h₁ ⟨m₂, r₂⟩ h₂ heq
        have hr₁ : r₁ ≤ m₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sigma.mp h₁).2)
        have hr₂ : r₂ ≤ m₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sigma.mp h₂).2)
        have hfst : r₁ = r₂ := congrArg Prod.fst heq
        have hsnd : m₁ - r₁ = m₂ - r₂ := congrArg Prod.snd heq
        have hm : m₁ = m₂ := by omega
        subst hfst hm; rfl
      have hmaps : ∀ p ∈ Finset.sigma (Finset.range M) (fun m ↦ Finset.range (m + 1)),
          emb p ∈ Finset.range M ×ˢ Finset.range M := by
        rintro ⟨m, r⟩ hp
        have hm : m < M := Finset.mem_range.mp (Finset.mem_sigma.mp hp).1
        have hr : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sigma.mp hp).2)
        dsimp only [emb]
        exact Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
      let S_sig := Finset.sigma (Finset.range M) fun m ↦ Finset.range (m + 1)
      have hsub_img : S_sig.image emb ⊆ Finset.range M ×ˢ Finset.range M :=
        Finset.image_subset_iff.mpr hmaps
      calc ∑ m ∈ Finset.range M, ∑ r ∈ Finset.range (m + 1), f r * g (m - r)
          = ∑ p ∈ S_sig, f (emb p).1 * g (emb p).2 := by rw [Finset.sum_sigma]
        _ = ∑ q ∈ S_sig.image emb, f q.1 * g q.2 :=
              (Finset.sum_image (f := fun q : ℕ × ℕ ↦ f q.1 * g q.2) hinj).symm
        _ ≤ ∑ q ∈ Finset.range M ×ˢ Finset.range M, f q.1 * g q.2 :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_img
                (fun q _ _ ↦ mul_nonneg (hf_nn q.1) (hg_nn q.2))
        _ = (∑ r ∈ Finset.range M, f r) * (∑ s ∈ Finset.range M, g s) := by
              rw [Finset.sum_product, Finset.sum_mul_sum]
        _ ≤ (∑' r, f r) * (∑' s, g s) :=
              mul_le_mul (hf.sum_le_tsum (Finset.range M) fun r _ ↦ hf_nn r)
                (hg.sum_le_tsum (Finset.range M) fun s _ ↦ hg_nn s)
                (Finset.sum_nonneg fun s _ ↦ hg_nn s) (tsum_nonneg hf_nn)
    have hb1 := hc_bound a₁ b₁
      (fun r ↦ mul_nonneg (poissonWeight_nonneg (by positivity) r) (meanPairCost_nonneg hk n₁ r))
      (fun s ↦ poissonWeight_nonneg (by positivity) s) hsa₁ hsb₁
    have hb2 := hc_bound a₂ b₂
      (fun r ↦ poissonWeight_nonneg (by positivity) r)
      (fun s ↦ mul_nonneg (poissonWeight_nonneg (by positivity) s) (meanPairCost_nonneg hk n₂ s))
      hsa₂ hsb₂
    rw [tsum_poissonWeight (γ * (n₂ : ℝ)), mul_one] at hb1
    rw [tsum_poissonWeight (γ * (n₁ : ℝ)), one_mul] at hb2
    exact hleM.trans (add_le_add hb1 hb2)
  exact le_of_tendsto hsN.hasSum.tendsto_sum_nat (Filter.Eventually.of_forall hpart)

/-! ### 3. De-Poissonization and Supercritical Exponential-Moment Bound -/

/-- De-Poissonization bound comparing `poissonCost k hk γ n` and `meanPairCost k hk n m₀`. -/
theorem abs_poissonCost_sub_meanPairCost_le {k : ℕ} (hk : 1 ≤ k) {γ : ℝ} (hγ : 0 < γ)
    {n : ℕ} (hn : 1 ≤ n) (m₀ : ℕ) :
    |poissonCost k hk γ n - meanPairCost k hk n m₀| ≤
      √(γ * (n : ℝ)) + |γ * (n : ℝ) - (m₀ : ℝ)| := by
  set lam : ℝ := γ * (n : ℝ)
  have hlam_pos : 0 < lam := mul_pos hγ (Nat.cast_pos.mpr hn)
  have hsqrt_pos : 0 < √lam := Real.sqrt_pos.mpr hlam_pos
  have hs_cost : Summable (fun m : ℕ ↦ poissonWeight lam m * meanPairCost k hk n m) :=
    summable_poissonCost_term hk hγ.le n
  have hs_w : Summable (poissonWeight lam) := (hasSum_poissonWeight lam).summable
  have hconst_eq : meanPairCost k hk n m₀ =
      ∑' m : ℕ, poissonWeight lam m * meanPairCost k hk n m₀ := by
    rw [tsum_mul_right, tsum_poissonWeight, one_mul]
  have hdiff_tsum : poissonCost k hk γ n - meanPairCost k hk n m₀ =
      ∑' m : ℕ, poissonWeight lam m * (meanPairCost k hk n m - meanPairCost k hk n m₀) := by
    have h1 : poissonCost k hk γ n =
        ∑' m : ℕ, poissonWeight lam m * meanPairCost k hk n m := rfl
    conv_lhs => rw [h1, hconst_eq]
    rw [← hs_cost.tsum_sub (hs_w.mul_right (meanPairCost k hk n m₀))]
    exact tsum_congr fun m ↦ (mul_sub _ _ _).symm
  let maj : ℕ → ℝ := fun m ↦
    poissonWeight lam m *
      (((m : ℝ) - lam) ^ 2 / (2 * √lam) + √lam / 2 + |lam - (m₀ : ℝ)|)
  have hmaj_sum : HasSum maj (√lam + |lam - (m₀ : ℝ)|) := by
    have h1 := (hasSum_poissonWeight_mul_sq_sub lam).div_const (2 * √lam)
    have h2 := (hasSum_poissonWeight lam).mul_right (√lam / 2 + |lam - (m₀ : ℝ)|)
    have hadd := h1.add h2
    have hval : lam / (2 * √lam) + 1 * (√lam / 2 + |lam - (m₀ : ℝ)|) =
        √lam + |lam - (m₀ : ℝ)| := by
      have hsq : √lam * √lam = lam := Real.mul_self_sqrt hlam_pos.le
      field_simp [hsqrt_pos.ne']
      nlinarith
    rw [hval] at hadd
    refine hadd.congr_fun fun m ↦ ?_
    dsimp only [maj]
    ring
  have hterm_le : ∀ m : ℕ,
      |poissonWeight lam m * (meanPairCost k hk n m - meanPairCost k hk n m₀)| ≤ maj m := by
    intro m
    rw [abs_mul, abs_of_nonneg (poissonWeight_nonneg hlam_pos.le m)]
    refine mul_le_mul_of_nonneg_left ?_ (poissonWeight_nonneg hlam_pos.le m)
    have hlip := abs_meanPairCost_sub_le hk hn m m₀
    have htri : |(m : ℝ) - (m₀ : ℝ)| ≤ |(m : ℝ) - lam| + |lam - (m₀ : ℝ)| := by
      simpa using abs_sub_le (m : ℝ) lam (m₀ : ℝ)
    have hamgm : |(m : ℝ) - lam| ≤ ((m : ℝ) - lam) ^ 2 / (2 * √lam) + √lam / 2 := by
      have hsq : √lam ^ 2 = lam := Real.sq_sqrt hlam_pos.le
      have hmul : 2 * √lam * |(m : ℝ) - lam| ≤ ((m : ℝ) - lam) ^ 2 + lam := by
        nlinarith [sq_nonneg (|(m : ℝ) - lam| - √lam), sq_abs ((m : ℝ) - lam)]
      have hrw : ((m : ℝ) - lam) ^ 2 / (2 * √lam) + √lam / 2 =
          (((m : ℝ) - lam) ^ 2 + lam) / (2 * √lam) := by
        field_simp [hsqrt_pos.ne']
        nlinarith [Real.mul_self_sqrt hlam_pos.le]
      rw [hrw, le_div_iff₀ (by positivity)]
      linarith
    linarith
  have hs_diff : Summable (fun m : ℕ ↦
      poissonWeight lam m * (meanPairCost k hk n m - meanPairCost k hk n m₀)) :=
    (hs_cost.sub (hs_w.mul_right (meanPairCost k hk n m₀))).congr fun m ↦ (mul_sub _ _ _).symm
  rw [hdiff_tsum]
  have hpart_abs : ∀ M : ℕ,
      |∑ m ∈ Finset.range M,
        poissonWeight lam m * (meanPairCost k hk n m - meanPairCost k hk n m₀)| ≤
        √lam + |lam - (m₀ : ℝ)| := fun M ↦
    (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun m _ ↦ hterm_le m).trans
        ((hmaj_sum.summable.sum_le_tsum (Finset.range M) fun m _ ↦
          (abs_nonneg _).trans (hterm_le m)).trans_eq hmaj_sum.tsum_eq))
  exact le_of_tendsto hs_diff.hasSum.tendsto_sum_nat.abs (Eventually.of_forall hpart_abs)

/-- Supercritical linear lower bound on `meanPairCost` at `D_hi = 8 * k * (log k + 1)`. -/
theorem supercritical_meanPairCost_ge {k : ℕ} (hk : 3 ≤ k) :
    let D_hi : ℝ := 8 * (k : ℝ) * (Real.log (k : ℝ) + 1)
    ∀ᶠ n : ℕ in atTop,
      (n : ℝ) / 2 ≤ meanPairCost k (by omega) n ⌊D_hi * (n : ℝ) / 2⌋₊ := by
  classical
  intro D_hi
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < k := by positivity
  have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  filter_upwards [eventually_ge_atTop (4 * k + 4)] with n hn
  have hn1 : 1 ≤ n := by omega
  have hn0 : n ≠ 0 := by omega
  set m := ⌊D_hi * (n : ℝ) / 2⌋₊
  have hm_ge : 4 * (k : ℝ) * (Real.log (k : ℝ) + 1) * (n : ℝ) - 1 ≤ (m : ℝ) := by
    have hlt := Nat.lt_floor_add_one (D_hi * (n : ℝ) / 2)
    have hD : D_hi * (n : ℝ) / 2 = 4 * (k : ℝ) * (Real.log (k : ℝ) + 1) * (n : ℝ) := by
      dsimp [D_hi]; ring
    linarith
  have hexp_col : ∀ col : Fin n → Fin k,
      (∑ E : Fin m → Fin n × Fin n, Real.exp (-(pairCost k n m E col : ℝ))) ≤
        (((n : ℝ) ^ 2) ^ m) * Real.exp (-(m : ℝ) / (2 * (k : ℝ))) := by
    intro col
    have hprod_eq : ∀ E : Fin m → Fin n × Fin n,
        Real.exp (-(pairCost k n m E col : ℝ)) =
          ∏ r : Fin m, Real.exp (-(if col (E r).1 = col (E r).2 then (1 : ℝ) else 0)) := fun E ↦ by
      rw [← Real.exp_sum]
      congr 1
      dsimp only [pairCost]
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      split_ifs <;> simp
    simp_rw [hprod_eq]
    rw [← Fintype.sum_pow (fun p : Fin n × Fin n ↦
      Real.exp (-(if col p.1 = col p.2 then (1 : ℝ) else 0))) m]
    let monoCnt : ℕ := #(Finset.univ.filter fun p : Fin n × Fin n ↦ col p.1 = col p.2)
    have hmono_ge : (n : ℝ) ^ 2 / (k : ℝ) ≤ (monoCnt : ℝ) := by
      let nc : Fin k → ℕ := fun c ↦ #(Finset.univ.filter fun u : Fin n ↦ col u = c)
      have hsum_nc : ∑ c : Fin k, (nc c : ℝ) = n := by
        have hnat : ∑ c : Fin k, nc c = n := by
          simpa [nc] using (Finset.card_eq_sum_card_fiberwise
            (s := (Finset.univ : Finset (Fin n))) (f := col)
            (fun u _ ↦ Finset.mem_univ (col u))).symm
        exact_mod_cast hnat
      have hsum_sq : ∑ c : Fin k, (nc c : ℝ) ^ 2 = monoCnt := by
        have hnat : ∑ c : Fin k, (nc c) ^ 2 = monoCnt := by
          dsimp only [monoCnt, nc]
          rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
          simp_rw [sq, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          by_cases huv : col u = col v
          · simp [huv]
          · simp [huv]
        exact_mod_cast hnat
      rw [div_le_iff₀ hk_pos, ← hsum_sq, ← hsum_nc, mul_comm]
      have h0 : 0 ≤ ∑ c₁ : Fin k, ∑ c₂ : Fin k, ((nc c₁ : ℝ) - (nc c₂ : ℝ)) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
        ← Finset.sum_mul] at h0
      nlinarith [sq (∑ c : Fin k, (nc c : ℝ))]
    have hbase_sum : (∑ p : Fin n × Fin n,
        Real.exp (-(if col p.1 = col p.2 then (1 : ℝ) else 0))) =
        (n : ℝ) ^ 2 - (1 - Real.exp (-1)) * (monoCnt : ℝ) := by
      have hsplit := Finset.sum_filter_add_sum_filter_not
        (s := (Finset.univ : Finset (Fin n × Fin n)))
        (p := fun p : Fin n × Fin n ↦ col p.1 = col p.2)
        (f := fun p : Fin n × Fin n ↦ Real.exp (-(if col p.1 = col p.2 then (1 : ℝ) else 0)))
      rw [← hsplit]
      have h1 : (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ col p.1 = col p.2),
          Real.exp (-(if col p.1 = col p.2 then (1 : ℝ) else 0))) =
          (monoCnt : ℝ) * Real.exp (-1) := by
        rw [Finset.sum_congr rfl (g := fun _ ↦ Real.exp (-1))
          (fun p hp ↦ by have h := (Finset.mem_filter.mp hp).2; simp [h]),
          Finset.sum_const, nsmul_eq_mul]
      have h2 : (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ ¬ col p.1 = col p.2),
          Real.exp (-(if col p.1 = col p.2 then (1 : ℝ) else 0))) =
          ((n : ℝ) ^ 2 - (monoCnt : ℝ)) := by
        rw [Finset.sum_congr rfl (g := fun _ ↦ (1 : ℝ))
          (fun p hp ↦ by have h := (Finset.mem_filter.mp hp).2; simp [h]),
          Finset.sum_const, nsmul_eq_mul, mul_one]
        have htot := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin n × Fin n)))
          (p := fun p : Fin n × Fin n ↦ col p.1 = col p.2)
        have hcard_tot : #(Finset.univ : Finset (Fin n × Fin n)) = n ^ 2 := by simp [sq]
        rw [hcard_tot] at htot
        have hr : (monoCnt : ℝ) +
            (#(Finset.univ.filter fun p : Fin n × Fin n ↦ ¬ col p.1 = col p.2) : ℝ) =
            (n : ℝ) ^ 2 := by exact_mod_cast htot
        linarith
      rw [h1, h2]; ring
    have he1_half : 1 / 2 ≤ 1 - Real.exp (-1) := by
      have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
      have hinv : Real.exp (-1) ≤ 1 / 2 := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (by norm_num) hexp1
      linarith
    have hbase_le : (∑ p : Fin n × Fin n,
        Real.exp (-(if col p.1 = col p.2 then (1 : ℝ) else 0))) ≤
        ((n : ℝ) ^ 2) * Real.exp (-(1 / (2 * (k : ℝ)))) := by
      rw [hbase_sum]
      have h1 : (n : ℝ) ^ 2 / (2 * (k : ℝ)) ≤ (1 - Real.exp (-1)) * (monoCnt : ℝ) := by
        calc (n : ℝ) ^ 2 / (2 * (k : ℝ))
            = (1 / 2) * ((n : ℝ) ^ 2 / (k : ℝ)) := by ring
          _ ≤ (1 - Real.exp (-1)) * (monoCnt : ℝ) :=
              mul_le_mul he1_half hmono_ge (by positivity) (by linarith)
      have h2 : 1 - 1 / (2 * (k : ℝ)) ≤ Real.exp (-(1 / (2 * (k : ℝ)))) := by
        linarith [Real.add_one_le_exp (-(1 / (2 * (k : ℝ))))]
      have h3 : (n : ℝ) ^ 2 - (1 - Real.exp (-1)) * (monoCnt : ℝ) ≤
          (n : ℝ) ^ 2 * (1 - 1 / (2 * (k : ℝ))) := by
        have hcancel : (n : ℝ) ^ 2 * (1 - 1 / (2 * (k : ℝ))) =
            (n : ℝ) ^ 2 - (n : ℝ) ^ 2 / (2 * (k : ℝ)) := by ring
        linarith
      exact h3.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    calc (∑ p : Fin n × Fin n, Real.exp (-(if col p.1 = col p.2 then (1 : ℝ) else 0))) ^ m
        ≤ (((n : ℝ) ^ 2) * Real.exp (-(1 / (2 * (k : ℝ))))) ^ m :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le) hbase_le m
      _ = (((n : ℝ) ^ 2) ^ m) * Real.exp (-(m : ℝ) / (2 * (k : ℝ))) := by
          rw [mul_pow, ← Real.exp_nat_mul]
          congr 2; ring
  let bad := Finset.univ.filter fun E : Fin m → Fin n × Fin n ↦ minPairCost k hk1 n m E < n
  have hbad_le : (#bad : ℝ) ≤ (((n : ℝ) ^ 2) ^ m) / 2 := by
    have hpt_bad : ∀ E ∈ bad,
        (1 : ℝ) ≤ Real.exp (n : ℝ) *
          ∑ col : Fin n → Fin k, Real.exp (-(pairCost k n m E col : ℝ)) := by
      intro E hE
      obtain ⟨col, hcol⟩ := exists_pairCost_eq_minPairCost hk1 E
      have hlt : pairCost k n m E col < n := hcol.trans_lt (Finset.mem_filter.mp hE).2
      have h1 : (1 : ℝ) ≤ Real.exp (n : ℝ) * Real.exp (-(pairCost k n m E col : ℝ)) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by
          linarith [show (pairCost k n m E col : ℝ) ≤ n by exact_mod_cast hlt.le])
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
      exact Finset.single_le_sum
        (f := fun c : Fin n → Fin k ↦ Real.exp (-(pairCost k n m E c : ℝ)))
        (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ col)
    have hsum_bad : (#bad : ℝ) ≤
        Real.exp (n : ℝ) * ∑ col : Fin n → Fin k,
          ∑ E : Fin m → Fin n × Fin n, Real.exp (-(pairCost k n m E col : ℝ)) := by
      calc (#bad : ℝ) = ∑ _E ∈ bad, (1 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ ∑ E ∈ bad, Real.exp (n : ℝ) *
              ∑ col : Fin n → Fin k, Real.exp (-(pairCost k n m E col : ℝ)) :=
            Finset.sum_le_sum hpt_bad
        _ ≤ ∑ E : Fin m → Fin n × Fin n, Real.exp (n : ℝ) *
              ∑ col : Fin n → Fin k, Real.exp (-(pairCost k n m E col : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun _ _ _ ↦ mul_nonneg (Real.exp_pos _).le
                (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)
        _ = _ := by rw [← Finset.mul_sum, Finset.sum_comm]
    have hk_pow : (Fintype.card (Fin n → Fin k) : ℝ) = Real.exp ((n : ℝ) * Real.log (k : ℝ)) := by
      rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fin,
        Nat.cast_pow, Real.exp_nat_mul, Real.exp_log hk_pos]
    have htot_exp : Real.exp (n : ℝ) * ∑ col : Fin n → Fin k,
          ∑ E : Fin m → Fin n × Fin n, Real.exp (-(pairCost k n m E col : ℝ)) ≤
        (((n : ℝ) ^ 2) ^ m) *
          Real.exp ((n : ℝ) + (n : ℝ) * Real.log (k : ℝ) - (m : ℝ) / (2 * (k : ℝ))) := by
      calc Real.exp (n : ℝ) * ∑ col : Fin n → Fin k,
              ∑ E : Fin m → Fin n × Fin n, Real.exp (-(pairCost k n m E col : ℝ))
          ≤ Real.exp (n : ℝ) * ∑ _col : Fin n → Fin k,
              (((n : ℝ) ^ 2) ^ m) * Real.exp (-(m : ℝ) / (2 * (k : ℝ))) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun col _ ↦ hexp_col col)
              (Real.exp_pos _).le
        _ = (((n : ℝ) ^ 2) ^ m) * (Real.exp (n : ℝ) * (Fintype.card (Fin n → Fin k) : ℝ) *
              Real.exp (-(m : ℝ) / (2 * (k : ℝ)))) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
        _ = _ := by rw [hk_pow, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
    have hexp_le_half :
        Real.exp ((n : ℝ) + (n : ℝ) * Real.log (k : ℝ) - (m : ℝ) / (2 * (k : ℝ))) ≤ 1 / 2 := by
      have harg : (n : ℝ) + (n : ℝ) * Real.log (k : ℝ) - (m : ℝ) / (2 * (k : ℝ)) ≤ -1 := by
        have hm_div : 2 * (Real.log (k : ℝ) + 1) * (n : ℝ) - 1 / (2 * (k : ℝ)) ≤
            (m : ℝ) / (2 * (k : ℝ)) := by
          have hdiv := div_le_div_of_nonneg_right hm_ge (by positivity : (0 : ℝ) ≤ 2 * k)
          rwa [show (4 * (k : ℝ) * (Real.log (k : ℝ) + 1) * (n : ℝ) - 1) / (2 * (k : ℝ)) =
            2 * (Real.log (k : ℝ) + 1) * (n : ℝ) - 1 / (2 * (k : ℝ)) by
              field_simp [hk_pos.ne']; ring] at hdiv
        have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
        have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast (by omega : 4 ≤ n)
        have hinv : 1 / (2 * (k : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        nlinarith
      calc Real.exp ((n : ℝ) + (n : ℝ) * Real.log (k : ℝ) - (m : ℝ) / (2 * (k : ℝ)))
          ≤ Real.exp (-1) := Real.exp_le_exp.mpr harg
        _ ≤ 1 / 2 := by
            rw [Real.exp_neg, one_div]
            exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_lt_exp one_ne_zero])
    exact hsum_bad.trans (htot_exp.trans
      (by nlinarith [show (0 : ℝ) ≤ ((n : ℝ) ^ 2) ^ m by positivity]))
  unfold meanPairCost
  simp only [hn0, ↓reduceIte]
  rw [le_div_iff₀ (by positivity)]
  let good := Finset.univ.filter fun E : Fin m → Fin n × Fin n ↦ n ≤ minPairCost k hk1 n m E
  have hcard_tot : (#bad : ℝ) + (#good : ℝ) = ((n : ℝ) ^ 2) ^ m := by
    have hnat := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin m → Fin n × Fin n)))
      (p := fun E : Fin m → Fin n × Fin n ↦ minPairCost k hk1 n m E < n)
    have hgood_eq : (Finset.univ.filter
        fun E : Fin m → Fin n × Fin n ↦ ¬ minPairCost k hk1 n m E < n) = good := by
      ext E; simp [good, not_lt]
    rw [hgood_eq] at hnat
    have hu : #(Finset.univ : Finset (Fin m → Fin n × Fin n)) = (n ^ 2) ^ m := by
      simp [Fintype.card_pi, Fintype.card_prod, sq]
    rw [hu] at hnat
    exact_mod_cast hnat
  have hgood_ge : (((n : ℝ) ^ 2) ^ m) / 2 ≤ (#good : ℝ) := by linarith
  calc (n : ℝ) / 2 * (((n : ℝ) ^ 2) ^ m)
      ≤ (n : ℝ) * (#good : ℝ) := by nlinarith
    _ = ∑ _E ∈ good, (n : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ E ∈ good, (minPairCost k hk1 n m E : ℝ) :=
          Finset.sum_le_sum fun E hE ↦ Nat.cast_le.mpr (Finset.mem_filter.mp hE).2
    _ ≤ ∑ E : Fin m → Fin n × Fin n, (minPairCost k hk1 n m E : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun _ _ _ ↦ Nat.cast_nonneg _

end MultigraphInterpolation

end PaperLib.SimpleGraph
