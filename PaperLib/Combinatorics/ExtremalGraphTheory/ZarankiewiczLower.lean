module

public import PaperLib.Combinatorics.ExtremalGraphTheory.FourCycleExtremal
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Zarankiewicz
public import Mathlib.Data.ZMod.Basic

import PaperLib.Combinatorics.ExtremalGraphTheory.ZarankiewiczBound
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.HeathBrownPrimes
import Mathlib.Algebra.Field.ZMod

/-!
# Zarankiewicz Lower Bounds, Strict $K_{2, 2}$ Upper Bounds, and Alteration Constructions

This module develops lower bounds and sharp asymmetric/symmetric extremal estimates for the
Zarankiewicz function `SimpleGraph.zarankiewicz` and its ordered bipartite-matrix counterpart
`SimpleGraph.orderedZarankiewicz`:

1. **Strict `(2, 2)` Kővári–Sós–Turán bound, Reiman bound, and monotonicity**:
   - Strict inequality `zarankiewicz m n 2 2 < (n - 1) * √m + m` for all `2 ≤ m` and `2 ≤ n`,
     together with the symmetric swapped strict inequality
     `zarankiewicz m n 2 2 < (m - 1) * √n + n`.
   - Reiman's upper bound `zarankiewicz n n 2 2 ≤ (1 / 2) * n * (1 + √(4 * n - 3))` for `1 ≤ n`.
   - Monotonicity `zarankiewicz_mono` in vertex-part sizes `m, n` whenever `1 ≤ s` and `1 ≤ t`.
2. **Projective-plane bipartite incidence graph over $\mathbb{F}_p$**:
   - Construction of `SimpleGraph.pg2BipartiteGraph p` as the bipartite point-line incidence graph
     of $\mathrm{PG}(2, \mathbb{F}_p)$ on `V ⊕ V` (`V = Unit ⊕ ZMod p ⊕ (ZMod p × ZMod p)`), proved
     $K_{2, 2}$-free for every prime `p` with `(p + 1) * (p ^ 2 + p + 1)` edges.
   - Prime-gap bridging via `Nat.exists_prime_gt_and_le_add_rpow` (`θ = 5 / 8 > 7 / 12`), yielding
     `n ^ (3 / 2) - n ^ (4 / 3) ≤ zarankiewicz n n 2 2` eventually in `Filter.atTop`.
3. **Ordered matrix Zarankiewicz function and West's alteration lower bound**:
   - Definition of `SimpleGraph.orderedZarankiewicz m n s t` (forbidding `s × t` all-ones
     submatrices with `s` rows in `Fin m` and `t` columns in `Fin n`), its `_def`, `_le_iff`,
     `lt_*_iff`, swap symmetry, and equality `orderedZarankiewicz m n s s = zarankiewicz m n s s`
     for `1 ≤ s`.
   - Probabilistic alteration bound via Bernoulli edge weights (`sum_bernoulli_supset`) proving
     West's lower bound for `orderedZarankiewicz m n s t` (`1 ≤ m, 1 ≤ n, 1 ≤ s, 1 ≤ t, 1 < s * t`),
     the diagonal corollary for `zarankiewicz m n s s` (`2 ≤ s`), and the unconditional `(2, 2)`
     lower bound `⌊(3 / 4) * m ^ (2 / 3) * n ^ (2 / 3)⌋₊ ≤ zarankiewicz m n 2 2`.
4. **Concrete non-vacuity and exactness witnesses**:
   - `zarankiewicz 4 3 2 2 = 7` (strictly below `(3 - 1) * √4 + 4 = 8`).
   - The Heawood graph `pg2BipartiteGraph 2` has `21` edges and `zarankiewicz 7 7 2 2 = 21`,
     matching Reiman's upper bound.
   - `12 ≤ zarankiewicz 8 8 2 2` from the `(2, 2)` alteration bound, and
     `orderedZarankiewicz 2 1 1 2 = 2`.

## Main declarations

- `SimpleGraph.zarankiewicz_mono`
- `SimpleGraph.zarankiewicz_two_two_lt`, `SimpleGraph.zarankiewicz_two_two_lt_swap`
- `SimpleGraph.zarankiewicz_symm_two_two_le_reiman`
- `SimpleGraph.pg2BipartiteGraph`, `SimpleGraph.pg2BipartiteGraph_def`,
  `SimpleGraph.pg2BipartiteGraph_adj_inl_inr`, `SimpleGraph.pg2BipartiteGraph_adj_inr_inl`,
  `SimpleGraph.pg2BipartiteGraph_adj_inl_inl`, `SimpleGraph.pg2BipartiteGraph_adj_inr_inr`,
  `SimpleGraph.instDecidableRelPg2BipartiteGraphAdj`, `SimpleGraph.pg2BipartiteGraph_le`,
  `SimpleGraph.free_completeBipartiteGraph_two_two_pg2BipartiteGraph`,
  `SimpleGraph.degree_pg2BipartiteGraph_inl`, `SimpleGraph.card_edgeFinset_pg2BipartiteGraph`,
  `SimpleGraph.mul_le_zarankiewicz_of_prime`,
  `SimpleGraph.eventually_rpow_sub_rpow_le_zarankiewicz_symm`
- `SimpleGraph.orderedZarankiewicz`, `SimpleGraph.orderedZarankiewicz_def`,
  `SimpleGraph.orderedZarankiewicz_le_iff`, `SimpleGraph.lt_orderedZarankiewicz_iff`,
  `SimpleGraph.card_edgeFinset_le_orderedZarankiewicz`, `SimpleGraph.orderedZarankiewicz_comm`,
  `SimpleGraph.orderedZarankiewicz_eq_zarankiewicz_diag`,
  `SimpleGraph.orderedZarankiewicz_eq_zarankiewicz_of_eq`
- `SimpleGraph.floor_west_le_orderedZarankiewicz`,
  `SimpleGraph.floor_west_diag_le_zarankiewicz`,
  `SimpleGraph.floor_three_fourths_rpow_le_zarankiewicz_two_two`
- Concrete witnesses: `SimpleGraph.zarankiewicz_four_three_two_two_lt_eight`,
  `SimpleGraph.zarankiewicz_four_three_two_two_eq_seven`,
  `SimpleGraph.free_completeBipartiteGraph_two_two_pg2BipartiteGraph_two`,
  `SimpleGraph.card_edgeFinset_pg2BipartiteGraph_two`,
  `SimpleGraph.zarankiewicz_seven_seven_two_two`,
  `SimpleGraph.twelve_le_zarankiewicz_eight_eight_two_two`,
  `SimpleGraph.orderedZarankiewicz_two_one_one_two`

## References

- T. Kővári, V. T. Sós, and P. Turán, *On a problem of K. Zarankiewicz*, Colloq. Math. **3**
  (1954), 50–57.
- I. Reiman, *Über ein Problem von K. Zarankiewicz*, Acta Math. Acad. Sci. Hungar. **9** (1958),
  269–273.
- P. Erdős and A. Rényi, *On a problem in the theory of graphs*, Publ. Math. Inst. Hungar. Acad.
  Sci. **7** (1962), 623–641.
- D. R. Heath-Brown, *The number of primes in a short interval*, J. Reine Angew. Math. **389**
  (1988), 22–63.
- N. Alon and J. H. Spencer, *The Probabilistic Method*, 4th ed., Wiley (2016).
-/

@[expose] public section

open Filter Finset

namespace SimpleGraph

/-! ### 1. Monotonicity, Strict `(2, 2)` Kővári–Sós–Turán Bounds, and Reiman's Bound -/

section StrictAndReiman

/-- Monotonicity of `zarankiewicz m n s t` in the part sizes `m` and `n` whenever `1 ≤ s` and
`1 ≤ t`. (The assumption `1 ≤ s` and `1 ≤ t` is necessary: `K_{0, 3}` has no edges, so
`zarankiewicz 1 1 0 3 = 1` whereas `zarankiewicz 2 2 0 3 = 0`.) -/
theorem zarankiewicz_mono {m₁ m₂ n₁ n₂ s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hm : m₁ ≤ m₂) (hn : n₁ ≤ n₂) :
    zarankiewicz m₁ n₁ s t ≤ zarankiewicz m₂ n₂ s t := by
  classical
  rw [zarankiewicz_le_iff (Fintype.card_fin m₁) (Fintype.card_fin n₁)
    (Fintype.card_fin s) (Fintype.card_fin t)]
  intro G _ hG hfree
  let f : Fin m₁ ⊕ Fin n₁ ↪ Fin m₂ ⊕ Fin n₂ :=
    Function.Embedding.sumMap (Fin.castLEEmb hm) (Fin.castLEEmb hn)
  let G' : SimpleGraph (Fin m₂ ⊕ Fin n₂) := G.map f
  have hG' : G' ≤ completeBipartiteGraph (Fin m₂) (Fin n₂) := by
    intro x y hxy
    rcases hxy with ⟨_, a, b, hab, rfl, rfl⟩
    have hcomp := hG hab
    cases a <;> cases b <;> simp [f, completeBipartiteGraph_adj] at hcomp ⊢
  have hfree' : (completeBipartiteGraph (Fin s) (Fin t)).Free G' := by
    rintro ⟨c⟩
    have himg : ∀ x : Fin s ⊕ Fin t, ∃ u : Fin m₁ ⊕ Fin n₁, f u = c x := by
      intro x
      cases x with
      | inl i =>
        have hadj : (completeBipartiteGraph (Fin s) (Fin t)).Adj (.inl i) (.inr ⟨0, ht⟩) := by
          simp [completeBipartiteGraph_adj]
        obtain ⟨_, u, _, _, hu, _⟩ := c.toHom.map_adj hadj
        exact ⟨u, hu⟩
      | inr j =>
        have hadj : (completeBipartiteGraph (Fin s) (Fin t)).Adj (.inr j) (.inl ⟨0, hs⟩) := by
          simp [completeBipartiteGraph_adj]
        obtain ⟨_, u, _, _, hu, _⟩ := c.toHom.map_adj hadj
        exact ⟨u, hu⟩
    choose g hg using himg
    exact hfree ⟨{
      toHom := {
        toFun := g
        map_rel' := fun {x y} hadj ↦ by
          obtain ⟨_, u, v, huv, hu, hv⟩ := c.toHom.map_adj hadj
          rw [← f.injective (hu.trans (hg x).symm), ← f.injective (hv.trans (hg y).symm)]
          exact huv }
      injective' := fun x y hxy ↦ c.injective (by
        change c x = c y
        change g x = g y at hxy
        rw [← hg x, ← hg y, hxy]) }⟩
  have hle := (zarankiewicz_le_iff (Fintype.card_fin m₂) (Fintype.card_fin n₂)
    (Fintype.card_fin s) (Fintype.card_fin t) (zarankiewicz m₂ n₂ s t)).mp le_rfl hG' hfree'
  have hcard : #G.edgeFinset = #G'.edgeFinset := by
    simp [G']
  omega

/-- Strict asymmetric Kővári–Sós–Turán upper bound on `zarankiewicz m n 2 2`: for all `2 ≤ m`
and `2 ≤ n`, `zarankiewicz m n 2 2 < (n - 1) * √m + m`. -/
theorem zarankiewicz_two_two_lt_swap {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (zarankiewicz m n 2 2 : ℝ) < ((n : ℝ) - 1) * Real.sqrt (m : ℝ) + (m : ℝ) := by
  have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hsqrt_gt : (1 : ℝ) < Real.sqrt (m : ℝ) :=
    Real.lt_sqrt_of_sq_lt (by linarith : (1 : ℝ) ^ 2 < (m : ℝ))
  have hz_nat : (zarankiewicz m n 2 2) ^ 2 ≤
      m * zarankiewicz m n 2 2 + (2 - 1) * m * n * (n - 1) := by
    rw [zarankiewicz_comm m n 2 2]
    exact zarankiewicz_two_sq_le n m 2
  have hz_sq : (zarankiewicz m n 2 2 : ℝ) ^ 2 ≤
      (m : ℝ) * (zarankiewicz m n 2 2 : ℝ) + (m : ℝ) * (n : ℝ) * ((n : ℝ) - 1) := by
    have hcast : ((zarankiewicz m n 2 2 : ℝ)) ^ 2 ≤
        (m : ℝ) * (zarankiewicz m n 2 2 : ℝ) +
          1 * (m : ℝ) * (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by
      exact_mod_cast hz_nat
    rwa [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, one_mul] at hcast
  set z : ℝ := (zarankiewicz m n 2 2 : ℝ)
  set R : ℝ := ((n : ℝ) - 1) * Real.sqrt (m : ℝ) + (m : ℝ)
  by_contra! hle
  have hsq_sqrt : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt hm0
  have hident : R ^ 2 - (m : ℝ) * R - (m : ℝ) * (n : ℝ) * ((n : ℝ) - 1) =
      (m : ℝ) * ((n : ℝ) - 1) * (Real.sqrt (m : ℝ) - 1) := by
    have hR : R ^ 2 - (m : ℝ) * R =
        ((n : ℝ) - 1) ^ 2 * Real.sqrt (m : ℝ) ^ 2 +
          (m : ℝ) * ((n : ℝ) - 1) * Real.sqrt (m : ℝ) := by
      dsimp [R]; ring
    rw [hR, hsq_sqrt]
    ring
  have hpos : 0 < R ^ 2 - (m : ℝ) * R - (m : ℝ) * (n : ℝ) * ((n : ℝ) - 1) := by
    rw [hident]
    exact mul_pos (mul_pos (by linarith) hn1_pos) (by linarith)
  have hR_gt_m : (m : ℝ) < R := by
    have : 0 < ((n : ℝ) - 1) * Real.sqrt (m : ℝ) := mul_pos hn1_pos (by linarith)
    dsimp [R]; linarith
  have hdiff_nonneg : 0 ≤ (z - R) * (z + R - (m : ℝ)) :=
    mul_nonneg (by linarith) (by linarith)
  have hmono : R ^ 2 - (m : ℝ) * R ≤ z ^ 2 - (m : ℝ) * z := by
    nlinarith
  linarith

/-- Strict asymmetric Kővári–Sós–Turán upper bound on `zarankiewicz m n 2 2`: for all `2 ≤ m`
and `2 ≤ n`, `zarankiewicz m n 2 2 < (m - 1) * √n + n`. -/
theorem zarankiewicz_two_two_lt {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (zarankiewicz m n 2 2 : ℝ) < ((m : ℝ) - 1) * Real.sqrt (n : ℝ) + (n : ℝ) := by
  rw [zarankiewicz_comm m n 2 2]
  exact zarankiewicz_two_two_lt_swap hn hm

/-- Reiman's upper bound on the symmetric Zarankiewicz function `zarankiewicz n n 2 2`: for every
`1 ≤ n`, `zarankiewicz n n 2 2 ≤ (1 / 2) * n * (1 + √(4 * n - 3))`. -/
theorem zarankiewicz_symm_two_two_le_reiman (n : ℕ) (hn : 1 ≤ n) :
    (zarankiewicz n n 2 2 : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) * (1 + Real.sqrt (4 * (n : ℝ) - 3)) := by
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hrad : 0 ≤ 4 * (n : ℝ) - 3 := by linarith
  have hz_nat : (zarankiewicz n n 2 2) ^ 2 ≤
      n * zarankiewicz n n 2 2 + (2 - 1) * n * n * (n - 1) :=
    zarankiewicz_two_sq_le n n 2
  have hz_sq : (zarankiewicz n n 2 2 : ℝ) ^ 2 ≤
      (n : ℝ) * (zarankiewicz n n 2 2 : ℝ) + (n : ℝ) * (n : ℝ) * ((n : ℝ) - 1) := by
    have hcast : ((zarankiewicz n n 2 2 : ℝ)) ^ 2 ≤
        (n : ℝ) * (zarankiewicz n n 2 2 : ℝ) +
          1 * (n : ℝ) * (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by
      exact_mod_cast hz_nat
    rwa [Nat.cast_sub hn, Nat.cast_one, one_mul] at hcast
  set z : ℝ := (zarankiewicz n n 2 2 : ℝ)
  set S : ℝ := (n : ℝ) * Real.sqrt (4 * (n : ℝ) - 3)
  have hS_nonneg : 0 ≤ S := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  have hS_sq : S ^ 2 = (n : ℝ) ^ 2 * (4 * (n : ℝ) - 3) := by
    dsimp [S]
    rw [mul_pow, Real.sq_sqrt hrad]
  have h2z_sq : (2 * z - (n : ℝ)) ^ 2 ≤ S ^ 2 := by
    rw [hS_sq]
    nlinarith
  have hle : 2 * z - (n : ℝ) ≤ S := by
    by_contra! hlt
    have hlt_sq : S ^ 2 < (2 * z - (n : ℝ)) ^ 2 := by nlinarith
    linarith
  dsimp [S] at hle
  linarith

end StrictAndReiman

/-! ### 2. Projective-Plane Bipartite Incidence Graph and Asymptotic Lower Bound -/

section ProjectivePlaneIncidence

private lemma pg2Coord_inl {p : ℕ} (x : Unit) :
    projCoord (.inl x : Unit ⊕ ZMod p ⊕ (ZMod p × ZMod p)) = (0, 0, 1) := by
  cases x
  rfl

private lemma pg2Coord_inr_inl {p : ℕ} (x : ZMod p) :
    projCoord (.inr (.inl x)) = (0, 1, x) :=
  rfl

private lemma pg2Coord_inr_inr {p : ℕ} (x y : ZMod p) :
    projCoord (.inr (.inr (x, y))) = (1, x, y) :=
  rfl

private lemma pg2Dot_eq {p : ℕ} (a b : ZMod p × ZMod p × ZMod p) :
    projDot a b = a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2 :=
  rfl

private lemma projDot_comm {p : ℕ} (a b : ZMod p × ZMod p × ZMod p) :
    projDot a b = projDot b a := by
  rw [pg2Dot_eq, pg2Dot_eq]
  simp only [mul_comm]

private lemma projCoord_ne_zero {p : ℕ} [Fact p.Prime]
    (x : Unit ⊕ ZMod p ⊕ (ZMod p × ZMod p)) : projCoord x ≠ (0, 0, 0) := by
  rcases x with ⟨⟩ | y | ⟨a, b⟩
  · rw [pg2Coord_inl]; simp
  · rw [pg2Coord_inr_inl]; simp
  · rw [pg2Coord_inr_inr]; simp

private lemma projCoord_eq_of_smul {p : ℕ} [Fact p.Prime]
    {x y : Unit ⊕ ZMod p ⊕ (ZMod p × ZMod p)} {c : ZMod p} (hc : c ≠ 0)
    (h0 : (projCoord x).1 = c * (projCoord y).1)
    (h1 : (projCoord x).2.1 = c * (projCoord y).2.1)
    (h2 : (projCoord x).2.2 = c * (projCoord y).2.2) : x = y := by
  rcases x with ⟨⟩ | x1 | ⟨x1, x2⟩ <;> rcases y with ⟨⟩ | y1 | ⟨y1, y2⟩ <;>
    simp only [pg2Coord_inl, pg2Coord_inr_inl, pg2Coord_inr_inr, mul_zero, mul_one] at h0 h1 h2
  · rfl
  · exact absurd h1.symm hc
  · exact absurd h0.symm hc
  · exact absurd h1 one_ne_zero
  · rw [← h1, one_mul] at h2
    exact congrArg (Sum.inr ∘ Sum.inl) h2
  · exact absurd h0.symm hc
  · exact absurd h0 one_ne_zero
  · exact absurd h0 one_ne_zero
  · rw [← h0, one_mul] at h1 h2
    exact congrArg (Sum.inr ∘ Sum.inr) (Prod.ext h1 h2)

private lemma exists_smul_of_minors_zero {K : Type*} [Field K] {a₀ a₁ a₂ b₀ b₁ b₂ : K}
    (ha : (a₀, a₁, a₂) ≠ (0, 0, 0)) (hb : (b₀, b₁, b₂) ≠ (0, 0, 0))
    (m01 : a₀ * b₁ = a₁ * b₀) (m02 : a₀ * b₂ = a₂ * b₀) (m12 : a₁ * b₂ = a₂ * b₁) :
    ∃ c : K, c ≠ 0 ∧ a₀ = c * b₀ ∧ a₁ = c * b₁ ∧ a₂ = c * b₂ := by
  by_cases hb0 : b₀ ≠ 0
  · refine ⟨a₀ / b₀, ?_, (div_mul_cancel₀ _ hb0).symm,
      by field_simp [hb0]; linear_combination -m01,
      by field_simp [hb0]; linear_combination -m02⟩
    intro hc0
    have ha0 : a₀ = 0 := by
      have := congrArg (· * b₀) hc0
      rwa [div_mul_cancel₀ _ hb0, zero_mul] at this
    have ha1 : a₁ = 0 := (mul_eq_zero.mp (by linear_combination -m01 + b₁ * ha0)).resolve_right hb0
    have ha2 : a₂ = 0 := (mul_eq_zero.mp (by linear_combination -m02 + b₂ * ha0)).resolve_right hb0
    exact ha (by simp [ha0, ha1, ha2])
  · push Not at hb0
    by_cases hb1 : b₁ ≠ 0
    · have ha0 : a₀ = 0 :=
        (mul_eq_zero.mp (by linear_combination m01 + a₁ * hb0)).resolve_right hb1
      refine ⟨a₁ / b₁, ?_, by rw [hb0, mul_zero, ha0], (div_mul_cancel₀ _ hb1).symm,
        by field_simp [hb1]; linear_combination -m12⟩
      intro hc0
      have ha1 : a₁ = 0 := by
        have := congrArg (· * b₁) hc0
        rwa [div_mul_cancel₀ _ hb1, zero_mul] at this
      have ha2 : a₂ = 0 :=
        (mul_eq_zero.mp (by linear_combination -m12 + b₂ * ha1)).resolve_right hb1
      exact ha (by simp [ha0, ha1, ha2])
    · push Not at hb1
      have hb2 : b₂ ≠ 0 := fun h ↦ hb (by simp [hb0, hb1, h])
      have ha0 : a₀ = 0 :=
        (mul_eq_zero.mp (by linear_combination m02 + a₂ * hb0)).resolve_right hb2
      have ha1 : a₁ = 0 :=
        (mul_eq_zero.mp (by linear_combination m12 + a₂ * hb1)).resolve_right hb2
      refine ⟨a₂ / b₂, ?_, by rw [hb0, mul_zero, ha0], by rw [hb1, mul_zero, ha1],
        (div_mul_cancel₀ _ hb2).symm⟩
      intro hc0
      have ha2 : a₂ = 0 := by
        have := congrArg (· * b₂) hc0
        rwa [div_mul_cancel₀ _ hb2, zero_mul] at this
      exact ha (by simp [ha0, ha1, ha2])

private lemma cross_prod_unique {p : ℕ} [Fact p.Prime]
    {u v w₁ w₂ : Unit ⊕ ZMod p ⊕ (ZMod p × ZMod p)} (huv : u ≠ v)
    (hu1 : projDot (projCoord u) (projCoord w₁) = 0)
    (hv1 : projDot (projCoord v) (projCoord w₁) = 0)
    (hu2 : projDot (projCoord u) (projCoord w₂) = 0)
    (hv2 : projDot (projCoord v) (projCoord w₂) = 0) : w₁ = w₂ := by
  rcases hcu : projCoord u with ⟨a₀, a₁, a₂⟩
  rcases hcv : projCoord v with ⟨b₀, b₁, b₂⟩
  rcases hcw1 : projCoord w₁ with ⟨x₀, x₁, x₂⟩
  rcases hcw2 : projCoord w₂ with ⟨y₀, y₁, y₂⟩
  rw [hcu, hcw1, pg2Dot_eq] at hu1
  rw [hcv, hcw1, pg2Dot_eq] at hv1
  rw [hcu, hcw2, pg2Dot_eq] at hu2
  rw [hcv, hcw2, pg2Dot_eq] at hv2
  set d₀ := a₁ * b₂ - a₂ * b₁
  set d₁ := a₂ * b₀ - a₀ * b₂
  set d₂ := a₀ * b₁ - a₁ * b₀
  have hd_ne : (d₀, d₁, d₂) ≠ (0, 0, 0) := by
    intro hd0
    simp only [Prod.mk.injEq] at hd0
    obtain ⟨c, hc, h0, h1, h2⟩ := exists_smul_of_minors_zero
      (hcu ▸ projCoord_ne_zero u) (hcv ▸ projCoord_ne_zero v)
      (sub_eq_zero.mp hd0.2.2) (sub_eq_zero.mp hd0.2.1).symm (sub_eq_zero.mp hd0.1)
    exact huv (projCoord_eq_of_smul hc (by rw [hcu, hcv]; exact h0)
      (by rw [hcu, hcv]; exact h1) (by rw [hcu, hcv]; exact h2))
  obtain ⟨c₁, hc₁, hx0, hx1, hx2⟩ := exists_smul_of_minors_zero
    (hcw1 ▸ projCoord_ne_zero w₁) hd_ne
    (by dsimp only [d₀, d₁]; linear_combination -b₂ * hu1 + a₂ * hv1)
    (by dsimp only [d₀, d₂]; linear_combination b₁ * hu1 - a₁ * hv1)
    (by dsimp only [d₁, d₂]; linear_combination -b₀ * hu1 + a₀ * hv1)
  obtain ⟨c₂, hc₂, hy0, hy1, hy2⟩ := exists_smul_of_minors_zero
    (hcw2 ▸ projCoord_ne_zero w₂) hd_ne
    (by dsimp only [d₀, d₁]; linear_combination -b₂ * hu2 + a₂ * hv2)
    (by dsimp only [d₀, d₂]; linear_combination b₁ * hu2 - a₁ * hv2)
    (by dsimp only [d₁, d₂]; linear_combination -b₀ * hu2 + a₀ * hv2)
  refine projCoord_eq_of_smul (div_ne_zero hc₁ hc₂) ?_ ?_ ?_
  · rw [hcw1, hcw2]; change x₀ = (c₁ / c₂) * y₀; rw [hx0, hy0]; field_simp [hc₂]
  · rw [hcw1, hcw2]; change x₁ = (c₁ / c₂) * y₁; rw [hx1, hy1]; field_simp [hc₂]
  · rw [hcw1, hcw2]; change x₂ = (c₁ / c₂) * y₂; rw [hx2, hy2]; field_simp [hc₂]

private lemma card_orth_pg2 (p : ℕ) [Fact p.Prime]
    (u : Unit ⊕ ZMod p ⊕ (ZMod p × ZMod p)) :
    (Finset.univ.filter fun v ↦ projDot (projCoord u) (projCoord v) = 0).card = p + 1 := by
  set S := Finset.univ.filter fun v ↦ projDot (projCoord u) (projCoord v) = 0
  set H := Finset.univ.filter fun w : ZMod p × ZMod p × ZMod p ↦
    projDot (projCoord u) w = 0 ∧ w ≠ (0, 0, 0)
  have hH_card : H.card = p ^ 2 - 1 := by
    set P := Finset.univ.filter fun w : ZMod p × ZMod p × ZMod p ↦ projDot (projCoord u) w = 0
    have hP_card : P.card = p ^ 2 := by
      rcases u with ⟨⟩ | x | ⟨x, y⟩
      · have heq : P = Finset.univ.image
            (fun ab : ZMod p × ZMod p ↦ (ab.1, ab.2, (0 : ZMod p))) := by
          ext ⟨w0, w1, w2⟩
          simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Prod.exists, Prod.mk.injEq]
          simp only [pg2Dot_eq, pg2Coord_inl, zero_mul, zero_add, one_mul]
          exact ⟨fun h ↦ ⟨w0, w1, rfl, rfl, h.symm⟩, by rintro ⟨a, b, rfl, rfl, rfl⟩; rfl⟩
        rw [heq, Finset.card_image_of_injective _ (fun ⟨a1, b1⟩ ⟨a2, b2⟩ h ↦ by
          simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 h.2.1)]
        simp [ZMod.card, sq]
      · have heq : P = Finset.univ.image
            (fun ab : ZMod p × ZMod p ↦ (ab.1, -(x * ab.2), ab.2)) := by
          ext ⟨w0, w1, w2⟩
          simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Prod.exists, Prod.mk.injEq]
          simp only [pg2Dot_eq, pg2Coord_inr_inl, zero_mul, zero_add, one_mul]
          exact ⟨fun h ↦ ⟨w0, w2, rfl, (eq_neg_of_add_eq_zero_left h).symm, rfl⟩,
            by rintro ⟨a, b, _, rfl, rfl⟩; ring⟩
        rw [heq, Finset.card_image_of_injective _ (fun ⟨a1, b1⟩ ⟨a2, b2⟩ h ↦ by
          simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 h.2.2)]
        simp [ZMod.card, sq]
      · have heq : P = Finset.univ.image
            (fun ab : ZMod p × ZMod p ↦ (-(x * ab.1 + y * ab.2), ab.1, ab.2)) := by
          ext ⟨w0, w1, w2⟩
          simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Prod.exists, Prod.mk.injEq]
          simp only [pg2Dot_eq, pg2Coord_inr_inr, one_mul]
          exact ⟨fun h ↦ ⟨w1, w2, by linear_combination -h, rfl, rfl⟩,
            by rintro ⟨a, b, rfl, rfl, rfl⟩; ring⟩
        rw [heq, Finset.card_image_of_injective _ (fun ⟨a1, b1⟩ ⟨a2, b2⟩ h ↦ by
          simp only [Prod.mk.injEq] at h; exact Prod.ext h.2.1 h.2.2)]
        simp [ZMod.card, sq]
    have hH_eq : H = P.erase (0, 0, 0) := by
      ext w
      simp [H, P, and_comm]
    have h0_mem : (0, 0, 0) ∈ P := by
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [pg2Dot_eq]
      simp
    rw [hH_eq, Finset.card_erase_of_mem h0_mem, hP_card]
  have hbij : ((Finset.univ : Finset (ZMod p)ˣ) ×ˢ S).card = H.card := by
    refine Finset.card_bij (fun cv _ ↦ ((cv.1 : ZMod p) * (projCoord cv.2).1,
        (cv.1 : ZMod p) * (projCoord cv.2).2.1, (cv.1 : ZMod p) * (projCoord cv.2).2.2))
      (fun ⟨c, v⟩ hcv ↦ ?_) (fun ⟨c₁, v₁⟩ _ ⟨c₂, v₂⟩ _ heq ↦ ?_) (fun ⟨w0, w1, w2⟩ hw ↦ ?_)
    · simp only [Finset.mem_product, Finset.mem_univ, true_and, S, Finset.mem_filter] at hcv
      simp only [H, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨by rw [pg2Dot_eq] at hcv ⊢; linear_combination (c : ZMod p) * hcv, fun h0 ↦ ?_⟩
      simp only [Prod.mk.injEq] at h0
      exact projCoord_ne_zero v (Prod.ext ((mul_eq_zero.mp h0.1).resolve_left c.ne_zero)
        (Prod.ext ((mul_eq_zero.mp h0.2.1).resolve_left c.ne_zero)
          ((mul_eq_zero.mp h0.2.2).resolve_left c.ne_zero)))
    · simp only [Prod.mk.injEq] at heq
      have hv : v₁ = v₂ := projCoord_eq_of_smul (div_ne_zero c₂.ne_zero c₁.ne_zero)
        (by rw [div_mul_eq_mul_div, ← heq.1, mul_div_cancel_left₀ _ c₁.ne_zero])
        (by rw [div_mul_eq_mul_div, ← heq.2.1, mul_div_cancel_left₀ _ c₁.ne_zero])
        (by rw [div_mul_eq_mul_div, ← heq.2.2, mul_div_cancel_left₀ _ c₁.ne_zero])
      subst hv
      have hc : (c₁ : ZMod p) = (c₂ : ZMod p) := by
        rcases v₁ with ⟨⟩ | x | ⟨x, y⟩ <;>
          simp only [pg2Coord_inl, pg2Coord_inr_inl, pg2Coord_inr_inr, mul_one] at heq
        · exact heq.2.2
        · exact heq.2.1
        · exact heq.1
      exact Prod.ext (Units.ext hc) rfl
    · simp only [H, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      by_cases hw0 : w0 ≠ 0
      · refine ⟨(Units.mk0 w0 hw0, .inr (.inr (w1 / w0, w2 / w0))), ?_, ?_⟩
        · simp only [Finset.mem_product, Finset.mem_univ, true_and, S, Finset.mem_filter]
          have : projDot (projCoord u) (projCoord (.inr (.inr (w1 / w0, w2 / w0)))) =
              projDot (projCoord u) (w0, w1, w2) / w0 := by
            rw [pg2Coord_inr_inr, pg2Dot_eq, pg2Dot_eq]
            field_simp [hw0]
          rw [this, hw.1, zero_div]
        · simp [pg2Coord_inr_inr, mul_div_cancel₀ _ hw0]
      · push Not at hw0
        by_cases hw1 : w1 ≠ 0
        · refine ⟨(Units.mk0 w1 hw1, .inr (.inl (w2 / w1))), ?_, ?_⟩
          · simp only [Finset.mem_product, Finset.mem_univ, true_and, S, Finset.mem_filter]
            have : projDot (projCoord u) (projCoord (.inr (.inl (w2 / w1)))) =
                projDot (projCoord u) (w0, w1, w2) / w1 := by
              rw [pg2Coord_inr_inl, pg2Dot_eq, pg2Dot_eq, hw0]
              field_simp [hw1]
              ring
            rw [this, hw.1, zero_div]
          · simp [pg2Coord_inr_inl, hw0, mul_div_cancel₀ _ hw1]
        · push Not at hw1
          have hw2 : w2 ≠ 0 := fun h ↦ hw.2 (by simp [hw0, hw1, h])
          refine ⟨(Units.mk0 w2 hw2, .inl ()), ?_, ?_⟩
          · simp only [Finset.mem_product, Finset.mem_univ, true_and, S, Finset.mem_filter]
            have : projDot (projCoord u) (projCoord (.inl ())) =
                projDot (projCoord u) (w0, w1, w2) / w2 := by
              rw [pg2Coord_inl, pg2Dot_eq, pg2Dot_eq, hw0, hw1]
              field_simp [hw2]
              ring
            rw [this, hw.1, zero_div]
          · simp [pg2Coord_inl, hw0, hw1]
  rw [Finset.card_product, Finset.card_univ, ZMod.card_units_eq_totient,
    Nat.totient_prime Fact.out, hH_card] at hbij
  have hp2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  have hmul : (p - 1) * S.card = (p - 1) * (p + 1) := by
    rw [hbij]
    zify [show 1 ≤ p by omega, show 1 ≤ p ^ 2 by nlinarith]
    ring
  exact Nat.eq_of_mul_eq_mul_left (by omega) hmul

private lemma card_pg2_point (p : ℕ) [Fact p.Prime] :
    Fintype.card (Unit ⊕ ZMod p ⊕ (ZMod p × ZMod p)) = p ^ 2 + p + 1 := by
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, ZMod.card]
  ring

/-- The **bipartite projective-plane incidence graph** of $\mathrm{PG}(2, \mathbb{F}_p)$
(primarily used for prime `p`): on two copies of `Unit ⊕ ZMod p ⊕ (ZMod p × ZMod p)`, a left
point `Sum.inl x` is adjacent to a right line `Sum.inr y` iff
`projDot (projCoord x) (projCoord y) = 0`. -/
def pg2BipartiteGraph (p : ℕ) :
    SimpleGraph ((Unit ⊕ ZMod p ⊕ (ZMod p × ZMod p)) ⊕ (Unit ⊕ ZMod p ⊕ (ZMod p × ZMod p))) where
  Adj u v :=
    match u, v with
    | .inl x, .inr y => projDot (projCoord x) (projCoord y) = 0
    | .inr y, .inl x => projDot (projCoord x) (projCoord y) = 0
    | _, _ => False
  symm := ⟨by rintro (x | y) (x' | y') h <;> exact h⟩
  loopless := ⟨by rintro (x | y) h <;> exact h⟩

/-- Definitional unfolding of `SimpleGraph.pg2BipartiteGraph`. -/
theorem pg2BipartiteGraph_def (p : ℕ) :
    pg2BipartiteGraph p = {
      Adj u v :=
        match u, v with
        | .inl x, .inr y => projDot (projCoord x) (projCoord y) = 0
        | .inr y, .inl x => projDot (projCoord x) (projCoord y) = 0
        | _, _ => False
      symm := ⟨by rintro (x | y) (x' | y') h <;> exact h⟩
      loopless := ⟨by rintro (x | y) h <;> exact h⟩
    } := rfl

@[simp, grind =]
theorem pg2BipartiteGraph_adj_inl_inr (p : ℕ) (x y : Unit ⊕ ZMod p ⊕ (ZMod p × ZMod p)) :
    (pg2BipartiteGraph p).Adj (Sum.inl x) (Sum.inr y) ↔
      projDot (projCoord x) (projCoord y) = 0 :=
  Iff.rfl

@[simp, grind =]
theorem pg2BipartiteGraph_adj_inr_inl (p : ℕ) (y x : Unit ⊕ ZMod p ⊕ (ZMod p × ZMod p)) :
    (pg2BipartiteGraph p).Adj (Sum.inr y) (Sum.inl x) ↔
      projDot (projCoord x) (projCoord y) = 0 :=
  Iff.rfl

@[simp]
theorem pg2BipartiteGraph_adj_inl_inl (p : ℕ) (x₁ x₂ : Unit ⊕ ZMod p ⊕ (ZMod p × ZMod p)) :
    ¬(pg2BipartiteGraph p).Adj (Sum.inl x₁) (Sum.inl x₂) :=
  not_false

@[simp]
theorem pg2BipartiteGraph_adj_inr_inr (p : ℕ) (y₁ y₂ : Unit ⊕ ZMod p ⊕ (ZMod p × ZMod p)) :
    ¬(pg2BipartiteGraph p).Adj (Sum.inr y₁) (Sum.inr y₂) :=
  not_false

/-- Decidable adjacency instance for `SimpleGraph.pg2BipartiteGraph`. -/
instance instDecidableRelPg2BipartiteGraphAdj (p : ℕ) :
    DecidableRel (pg2BipartiteGraph p).Adj := fun u v ↦ by
  cases u <;> cases v <;> dsimp [pg2BipartiteGraph] <;> infer_instance

/-- `pg2BipartiteGraph p` is a spanning subgraph of the complete bipartite graph on its two
parts. -/
theorem pg2BipartiteGraph_le (p : ℕ) :
    pg2BipartiteGraph p ≤
      completeBipartiteGraph (Unit ⊕ ZMod p ⊕ (ZMod p × ZMod p))
        (Unit ⊕ ZMod p ⊕ (ZMod p × ZMod p)) := by
  rintro (x | y) (x' | y') h <;> simp [completeBipartiteGraph_adj] at h ⊢

private lemma exists_inl_inr_of_isCompleteBetween {V W : Type*} {G : SimpleGraph (V ⊕ W)}
    (hG : G ≤ completeBipartiteGraph V W) {L R : Finset (V ⊕ W)}
    (hL : L.Nonempty) (hR : R.Nonempty) (hcomp : G.IsCompleteBetween L R) :
    (∀ x ∈ L, ∃ v : V, x = Sum.inl v) ∧ (∀ y ∈ R, ∃ w : W, y = Sum.inr w) ∨
      (∀ x ∈ L, ∃ w : W, x = Sum.inr w) ∧ (∀ y ∈ R, ∃ v : V, y = Sum.inl v) := by
  obtain ⟨x₀, hx₀⟩ := hL
  obtain ⟨y₀, hy₀⟩ := hR
  cases hx₀' : x₀ with
  | inl v₀ =>
    left
    have hR_inr : ∀ y ∈ R, ∃ w : W, y = Sum.inr w := by
      intro y hy
      have hadj := hG (hcomp hx₀ hy)
      rw [hx₀'] at hadj
      cases y with
      | inl v => simp [completeBipartiteGraph_adj] at hadj
      | inr w => exact ⟨w, rfl⟩
    obtain ⟨w₀, hw₀⟩ := hR_inr y₀ hy₀
    refine ⟨fun x hx ↦ ?_, hR_inr⟩
    have hadj := hG (hcomp hx hy₀)
    rw [hw₀] at hadj
    cases x with
    | inl v => exact ⟨v, rfl⟩
    | inr w => simp [completeBipartiteGraph_adj] at hadj
  | inr w₀ =>
    right
    have hR_inl : ∀ y ∈ R, ∃ v : V, y = Sum.inl v := by
      intro y hy
      have hadj := hG (hcomp hx₀ hy)
      rw [hx₀'] at hadj
      cases y with
      | inl v => exact ⟨v, rfl⟩
      | inr w => simp [completeBipartiteGraph_adj] at hadj
    obtain ⟨v₀, hv₀⟩ := hR_inl y₀ hy₀
    refine ⟨fun x hx ↦ ?_, hR_inl⟩
    have hadj := hG (hcomp hx hy₀)
    rw [hv₀] at hadj
    cases x with
    | inl v => simp [completeBipartiteGraph_adj] at hadj
    | inr w => exact ⟨w, rfl⟩

/-- For every prime `p`, the projective-plane incidence graph `pg2BipartiteGraph p` is
$K_{2, 2}$-free. -/
theorem free_completeBipartiteGraph_two_two_pg2BipartiteGraph (p : ℕ) [Fact p.Prime] :
    (completeBipartiteGraph (Fin 2) (Fin 2)).Free (pg2BipartiteGraph p) := by
  classical
  rintro hcont
  rw [completeBipartiteGraph_isContained_iff] at hcont
  rcases hcont with ⟨L, R, hLcard, hRcard, hcomp⟩
  simp only [Fintype.card_fin] at hLcard hRcard
  obtain ⟨a₁, a₂, hane, rfl⟩ := Finset.card_eq_two.mp hLcard
  obtain ⟨b₁, b₂, hbne, rfl⟩ := Finset.card_eq_two.mp hRcard
  have hside := exists_inl_inr_of_isCompleteBetween (pg2BipartiteGraph_le p)
    (by simp) (by simp) hcomp
  rcases hside with ⟨hL, hR⟩ | ⟨hL, hR⟩
  · obtain ⟨x₁, rfl⟩ := hL a₁ (by simp)
    obtain ⟨x₂, rfl⟩ := hL a₂ (by simp)
    obtain ⟨y₁, rfl⟩ := hR b₁ (by simp)
    obtain ⟨y₂, rfl⟩ := hR b₂ (by simp)
    have hx : x₁ ≠ x₂ := fun h ↦ hane (congrArg Sum.inl h)
    have hy : y₁ ≠ y₂ := fun h ↦ hbne (congrArg Sum.inr h)
    have h11 : projDot (projCoord x₁) (projCoord y₁) = 0 :=
      (pg2BipartiteGraph_adj_inl_inr p x₁ y₁).mp (hcomp (by simp) (by simp))
    have h12 : projDot (projCoord x₁) (projCoord y₂) = 0 :=
      (pg2BipartiteGraph_adj_inl_inr p x₁ y₂).mp (hcomp (by simp) (by simp))
    have h21 : projDot (projCoord x₂) (projCoord y₁) = 0 :=
      (pg2BipartiteGraph_adj_inl_inr p x₂ y₁).mp (hcomp (by simp) (by simp))
    have h22 : projDot (projCoord x₂) (projCoord y₂) = 0 :=
      (pg2BipartiteGraph_adj_inl_inr p x₂ y₂).mp (hcomp (by simp) (by simp))
    exact hy (cross_prod_unique hx h11 h21 h12 h22)
  · obtain ⟨y₁, rfl⟩ := hL a₁ (by simp)
    obtain ⟨y₂, rfl⟩ := hL a₂ (by simp)
    obtain ⟨x₁, rfl⟩ := hR b₁ (by simp)
    obtain ⟨x₂, rfl⟩ := hR b₂ (by simp)
    have hy : y₁ ≠ y₂ := fun h ↦ hane (congrArg Sum.inr h)
    have hx : x₁ ≠ x₂ := fun h ↦ hbne (congrArg Sum.inl h)
    have h11 : projDot (projCoord x₁) (projCoord y₁) = 0 :=
      (pg2BipartiteGraph_adj_inr_inl p y₁ x₁).mp (hcomp (by simp) (by simp))
    have h12 : projDot (projCoord x₂) (projCoord y₁) = 0 :=
      (pg2BipartiteGraph_adj_inr_inl p y₁ x₂).mp (hcomp (by simp) (by simp))
    have h21 : projDot (projCoord x₁) (projCoord y₂) = 0 :=
      (pg2BipartiteGraph_adj_inr_inl p y₂ x₁).mp (hcomp (by simp) (by simp))
    have h22 : projDot (projCoord x₂) (projCoord y₂) = 0 :=
      (pg2BipartiteGraph_adj_inr_inl p y₂ x₂).mp (hcomp (by simp) (by simp))
    exact hy (cross_prod_unique hx h11 h12 h21 h22)

/-- Every left vertex `Sum.inl x` of `pg2BipartiteGraph p` has degree `p + 1` for prime `p`. -/
theorem degree_pg2BipartiteGraph_inl (p : ℕ) [Fact p.Prime]
    (x : Unit ⊕ ZMod p ⊕ (ZMod p × ZMod p)) :
    (pg2BipartiteGraph p).degree (Sum.inl x) = p + 1 := by
  rw [← card_neighborFinset_eq_degree]
  have hnb : (pg2BipartiteGraph p).neighborFinset (Sum.inl x) =
      (Finset.univ.filter fun y ↦ projDot (projCoord x) (projCoord y) = 0).map
        ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext z
    cases z with
    | inl _ => simp
    | inr y => simp
  rw [hnb, Finset.card_map, card_orth_pg2 p x]

/-- For every prime `p`, `pg2BipartiteGraph p` has `(p + 1) * (p ^ 2 + p + 1)` edges. -/
theorem card_edgeFinset_pg2BipartiteGraph (p : ℕ) [Fact p.Prime] :
    #(pg2BipartiteGraph p).edgeFinset = (p + 1) * (p ^ 2 + p + 1) := by
  rw [← sum_degree_inl_eq_card_edgeFinset (pg2BipartiteGraph_le p)]
  simp only [degree_pg2BipartiteGraph_inl, Finset.sum_const, Finset.card_univ,
    card_pg2_point p, smul_eq_mul, mul_comm]

/-- Projective-plane lower bound on `zarankiewicz n n 2 2`: for every prime `p` satisfying
`p ^ 2 + p + 1 ≤ n`, `(p + 1) * (p ^ 2 + p + 1) ≤ zarankiewicz n n 2 2`. -/
theorem mul_le_zarankiewicz_of_prime {p n : ℕ} [Fact p.Prime] (hpn : p ^ 2 + p + 1 ≤ n) :
    (p + 1) * (p ^ 2 + p + 1) ≤ zarankiewicz n n 2 2 := by
  have hz : (p + 1) * (p ^ 2 + p + 1) ≤ zarankiewicz (p ^ 2 + p + 1) (p ^ 2 + p + 1) 2 2 := by
    have hlt : (p + 1) * (p ^ 2 + p + 1) - 1 <
        zarankiewicz (p ^ 2 + p + 1) (p ^ 2 + p + 1) 2 2 := by
      rw [lt_zarankiewicz_iff (card_pg2_point p) (card_pg2_point p)
        (Fintype.card_fin 2) (Fintype.card_fin 2)]
      refine ⟨pg2BipartiteGraph p, inferInstance, pg2BipartiteGraph_le p,
        free_completeBipartiteGraph_two_two_pg2BipartiteGraph p, ?_⟩
      rw [card_edgeFinset_pg2BipartiteGraph p]
      have hp2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
      have hpos : 0 < (p + 1) * (p ^ 2 + p + 1) := by positivity
      omega
    omega
  exact hz.trans (zarankiewicz_mono (by norm_num) (by norm_num) hpn hpn)

/-- Asymptotic projective-plane lower bound on `zarankiewicz n n 2 2` via Heath-Brown's
short-interval prime theorem (`θ = 5 / 8`): eventually as `n → ∞`,
`n ^ (3 / 2) - n ^ (4 / 3) ≤ zarankiewicz n n 2 2`. -/
theorem eventually_rpow_sub_rpow_le_zarankiewicz_symm :
    ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ ((3 : ℝ) / 2) - (n : ℝ) ^ ((4 : ℝ) / 3) ≤ (zarankiewicz n n 2 2 : ℝ) := by
  obtain ⟨X₀, hX₀, hprime⟩ := Nat.exists_prime_gt_and_le_add_rpow
    (show (7 : ℝ) / 12 < 5 / 8 by norm_num) (by norm_num)
  set M : ℕ := Nat.ceil (max 6 X₀)
  refine eventually_atTop.mpr ⟨M ^ 48 + 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  set t : ℝ := (n : ℝ) ^ ((1 : ℝ) / 48)
  have ht_pos : 0 < t := Real.rpow_pos_of_pos hn_pos _
  have hM_le_n : ((M : ℝ) ^ 48) ≤ (n : ℝ) := by
    have hnat : M ^ 48 ≤ n := by omega
    exact_mod_cast hnat
  have hM_le_t : (M : ℝ) ≤ t := by
    have hrpow : (((M : ℝ) ^ 48) ^ ((1 : ℝ) / 48)) ≤ t :=
      Real.rpow_le_rpow (by positivity) hM_le_n (by positivity)
    have hpow : (((M : ℝ) ^ 48) ^ ((1 : ℝ) / 48)) = (M : ℝ) := by
      rw [← Real.rpow_natCast (M : ℝ) 48, ← Real.rpow_mul (Nat.cast_nonneg M)]
      norm_num
    rwa [hpow] at hrpow
  have h6_le_t : (6 : ℝ) ≤ t := (le_max_left 6 X₀).trans ((Nat.le_ceil _).trans hM_le_t)
  have hX₀_le_t : X₀ ≤ t := (le_max_right 6 X₀).trans ((Nat.le_ceil _).trans hM_le_t)
  have ht_pow : ∀ k : ℕ, t ^ k = (n : ℝ) ^ ((k : ℝ) / 48) := fun k ↦ by
    dsimp [t]
    rw [← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 48)) k, ← Real.rpow_mul hn_pos.le]
    congr 1
    ring
  have ht48 : t ^ 48 = (n : ℝ) := by
    rw [ht_pow 48]
    norm_num
  have ht24 : t ^ 24 = Real.sqrt (n : ℝ) := by
    rw [ht_pow 24, Real.sqrt_eq_rpow]
    norm_num
  have ht72 : t ^ 72 = (n : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [ht_pow 72]
    norm_num
  have ht64 : t ^ 64 = (n : ℝ) ^ ((4 : ℝ) / 3) := by
    rw [ht_pow 64]
    norm_num
  set x : ℝ := t ^ 24 - 2 * t ^ 15
  have ht9_ge : (3 : ℝ) ≤ t ^ 9 := by
    have h1 : (6 : ℝ) ≤ t := h6_le_t
    have h9 : (6 : ℝ) ^ 9 ≤ t ^ 9 := pow_le_pow_left₀ (by norm_num) h1 9
    linarith [show (3 : ℝ) ≤ (6 : ℝ) ^ 9 by norm_num]
  have hx_ge_t : t ≤ x := by
    have ht15_ge : t ≤ t ^ 15 := by
      calc t = t * 1 := (mul_one t).symm
        _ ≤ t * t ^ 14 := mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith)) ht_pos.le
        _ = t ^ 15 := by ring
    dsimp [x]
    nlinarith
  have hx_ge_X₀ : X₀ ≤ x := hX₀_le_t.trans hx_ge_t
  obtain ⟨p, hp_prime, hp_gt, hp_le⟩ := hprime x hx_ge_X₀
  have : Fact p.Prime := ⟨hp_prime⟩
  have hx_nonneg : 0 ≤ x := by linarith
  have hx_le_t24 : x ≤ t ^ 24 := by
    have : 0 ≤ 2 * t ^ 15 := by positivity
    dsimp [x]; linarith
  have hxrpow_le : x ^ ((5 : ℝ) / 8) ≤ t ^ 15 := by
    calc x ^ ((5 : ℝ) / 8)
        ≤ (t ^ 24) ^ ((5 : ℝ) / 8) := Real.rpow_le_rpow hx_nonneg hx_le_t24 (by norm_num)
      _ = t ^ 15 := by
          rw [← Real.rpow_natCast t 24, ← Real.rpow_mul ht_pos.le]
          norm_num
  have hp_le_diff : (p : ℝ) ≤ t ^ 24 - t ^ 15 := by
    dsimp [x] at hp_le
    linarith
  have hp_nonneg : 0 ≤ (p : ℝ) := Nat.cast_nonneg p
  have hp_sq_le : (p : ℝ) ^ 2 ≤ (t ^ 24 - t ^ 15) ^ 2 :=
    pow_le_pow_left₀ hp_nonneg hp_le_diff 2
  have hpoly_le : t ^ 30 + t ^ 24 + 1 ≤ 2 * t ^ 39 := by
    have h30 : t ^ 24 ≤ t ^ 30 := by
      calc t ^ 24 = t ^ 24 * 1 := (mul_one _).symm
        _ ≤ t ^ 24 * t ^ 6 := mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith)) (by positivity)
        _ = t ^ 30 := by ring
    have h1 : (1 : ℝ) ≤ t ^ 30 := one_le_pow₀ (by linarith)
    have h39 : 3 * t ^ 30 ≤ 2 * t ^ 39 := by
      have h9 : (3 : ℝ) ≤ 2 * t ^ 9 := by linarith
      calc 3 * t ^ 30 ≤ (2 * t ^ 9) * t ^ 30 :=
            mul_le_mul_of_nonneg_right h9 (by positivity)
        _ = 2 * t ^ 39 := by ring
    linarith
  have hpn_real : (p : ℝ) ^ 2 + (p : ℝ) + 1 ≤ (n : ℝ) := by
    have hp_le_t24 : (p : ℝ) ≤ t ^ 24 := by linarith [show 0 ≤ t ^ 15 by positivity]
    have hsq_exp : (t ^ 24 - t ^ 15) ^ 2 = t ^ 48 - 2 * t ^ 39 + t ^ 30 := by ring
    linarith
  have hpn : p ^ 2 + p + 1 ≤ n := by exact_mod_cast hpn_real
  have hzar_nat : (p + 1) * (p ^ 2 + p + 1) ≤ zarankiewicz n n 2 2 :=
    mul_le_zarankiewicz_of_prime hpn
  have hp3_le_zar : (p : ℝ) ^ 3 ≤ (zarankiewicz n n 2 2 : ℝ) := by
    have hnat : p ^ 3 ≤ zarankiewicz n n 2 2 :=
      (by nlinarith : p ^ 3 ≤ (p + 1) * (p ^ 2 + p + 1)).trans hzar_nat
    exact_mod_cast hnat
  have hx3_le_p3 : x ^ 3 ≤ (p : ℝ) ^ 3 := pow_le_pow_left₀ hx_nonneg hp_gt.le 3
  have hx3_exp : x ^ 3 = t ^ 72 - 6 * t ^ 63 + 12 * t ^ 54 - 8 * t ^ 45 := by
    dsimp [x]; ring
  have htail_nonneg : 0 ≤ 12 * t ^ 54 - 8 * t ^ 45 := by
    have h45_nn : 0 ≤ t ^ 45 := by positivity
    have h54 : t ^ 45 ≤ t ^ 54 := by
      calc t ^ 45 = t ^ 45 * 1 := (mul_one _).symm
        _ ≤ t ^ 45 * t ^ 9 := mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith)) h45_nn
        _ = t ^ 54 := by ring
    linarith
  have h63_le_64 : 6 * t ^ 63 ≤ t ^ 64 := by
    calc 6 * t ^ 63 ≤ t * t ^ 63 := mul_le_mul_of_nonneg_right h6_le_t (by positivity)
      _ = t ^ 64 := by ring
  linarith

end ProjectivePlaneIncidence

/-! ### 3. Ordered Matrix Zarankiewicz Function and West's Alteration Lower Bound -/

section OrderedZarankiewiczAndWest

/-- The **ordered bipartite-matrix Zarankiewicz function** `orderedZarankiewicz m n s t`: the
maximum number of edges in a subgraph `G ≤ completeBipartiteGraph (Fin m) (Fin n)` that contains
no complete `s × t` biclique with `s` vertices in the left part `Fin m` and `t` vertices in the
right part `Fin n`. -/
noncomputable def orderedZarankiewicz (m n s t : ℕ) : ℕ :=
  Finset.sup
    (@Finset.filter (SimpleGraph (Fin m ⊕ Fin n))
      (fun G ↦ G ≤ completeBipartiteGraph (Fin m) (Fin n) ∧
        ¬ ∃ (L : Finset (Fin m)) (R : Finset (Fin n)),
          L.card = s ∧ R.card = t ∧ ∀ a ∈ L, ∀ b ∈ R, G.Adj (Sum.inl a) (Sum.inr b))
      (Classical.decPred _) Finset.univ)
    (fun G ↦ Nat.card G.edgeSet)

/-- Definitional unfolding of `SimpleGraph.orderedZarankiewicz`. -/
theorem orderedZarankiewicz_def (m n s t : ℕ) :
    orderedZarankiewicz m n s t =
      Finset.sup
        (@Finset.filter (SimpleGraph (Fin m ⊕ Fin n))
          (fun G ↦ G ≤ completeBipartiteGraph (Fin m) (Fin n) ∧
            ¬ ∃ (L : Finset (Fin m)) (R : Finset (Fin n)),
              L.card = s ∧ R.card = t ∧ ∀ a ∈ L, ∀ b ∈ R, G.Adj (Sum.inl a) (Sum.inr b))
          (Classical.decPred _) Finset.univ)
        (fun G ↦ Nat.card G.edgeSet) :=
  rfl

/-- `orderedZarankiewicz m n s t ≤ x` if and only if every `K_{s, t}`-oriented-free subgraph
`G ≤ completeBipartiteGraph (Fin m) (Fin n)` has at most `x` edges. -/
theorem orderedZarankiewicz_le_iff {m n s t : ℕ} (x : ℕ) :
    orderedZarankiewicz m n s t ≤ x ↔
      ∀ ⦃G : SimpleGraph (Fin m ⊕ Fin n)⦄ [DecidableRel G.Adj],
        G ≤ completeBipartiteGraph (Fin m) (Fin n) →
        (¬ ∃ (L : Finset (Fin m)) (R : Finset (Fin n)),
          L.card = s ∧ R.card = t ∧ ∀ a ∈ L, ∀ b ∈ R, G.Adj (Sum.inl a) (Sum.inr b)) →
        #G.edgeFinset ≤ x := by
  classical
  rw [orderedZarankiewicz_def, Finset.sup_le_iff]
  constructor
  · intro h G _ hG hfree
    have hmem : G ∈ @Finset.filter (SimpleGraph (Fin m ⊕ Fin n))
        (fun G ↦ G ≤ completeBipartiteGraph (Fin m) (Fin n) ∧
          ¬ ∃ (L : Finset (Fin m)) (R : Finset (Fin n)),
            L.card = s ∧ R.card = t ∧ ∀ a ∈ L, ∀ b ∈ R, G.Adj (Sum.inl a) (Sum.inr b))
        (Classical.decPred _) Finset.univ := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hG, hfree⟩
    have hle := h G hmem
    rwa [Nat.card_eq_fintype_card, G.card_edgeSet] at hle
  · intro h G hG
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hG
    rw [Nat.card_eq_fintype_card, G.card_edgeSet]
    exact h hG.1 hG.2

/-- `x < orderedZarankiewicz m n s t` if and only if there exists an oriented `K_{s, t}`-free
subgraph `G ≤ completeBipartiteGraph (Fin m) (Fin n)` with strictly more than `x` edges. -/
theorem lt_orderedZarankiewicz_iff {m n s t : ℕ} (x : ℕ) :
    x < orderedZarankiewicz m n s t ↔
      ∃ G : SimpleGraph (Fin m ⊕ Fin n), ∃ _ : DecidableRel G.Adj,
        G ≤ completeBipartiteGraph (Fin m) (Fin n) ∧
        (¬ ∃ (L : Finset (Fin m)) (R : Finset (Fin n)),
          L.card = s ∧ R.card = t ∧ ∀ a ∈ L, ∀ b ∈ R, G.Adj (Sum.inl a) (Sum.inr b)) ∧
        x < #G.edgeFinset := by
  classical
  rw [orderedZarankiewicz_def, Finset.lt_sup_iff]
  constructor
  · rintro ⟨G, hmem, hlt⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    rw [Nat.card_eq_fintype_card, G.card_edgeSet] at hlt
    exact ⟨G, inferInstance, hmem.1, hmem.2, hlt⟩
  · rintro ⟨G, _, hG, hfree, hlt⟩
    refine ⟨G, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hG, hfree⟩
    · rwa [Nat.card_eq_fintype_card, G.card_edgeSet]

/-- Any subgraph `G ≤ completeBipartiteGraph (Fin m) (Fin n)` containing no ordered `s × t`
biclique has at most `orderedZarankiewicz m n s t` edges. -/
theorem card_edgeFinset_le_orderedZarankiewicz {m n s t : ℕ}
    {G : SimpleGraph (Fin m ⊕ Fin n)} [DecidableRel G.Adj]
    (hG : G ≤ completeBipartiteGraph (Fin m) (Fin n))
    (hfree : ¬ ∃ (L : Finset (Fin m)) (R : Finset (Fin n)),
      L.card = s ∧ R.card = t ∧ ∀ a ∈ L, ∀ b ∈ R, G.Adj (Sum.inl a) (Sum.inr b)) :
    #G.edgeFinset ≤ orderedZarankiewicz m n s t :=
  (orderedZarankiewicz_le_iff (orderedZarankiewicz m n s t)).mp le_rfl hG hfree

private lemma orderedZarankiewicz_le_comm (m n s t : ℕ) :
    orderedZarankiewicz m n s t ≤ orderedZarankiewicz n m t s := by
  classical
  rw [orderedZarankiewicz_le_iff]
  intro G _ hG hfree
  let e : Fin m ⊕ Fin n ≃ Fin n ⊕ Fin m := Equiv.sumComm (Fin m) (Fin n)
  let G' : SimpleGraph (Fin n ⊕ Fin m) := G.map e
  have hG' : G' ≤ completeBipartiteGraph (Fin n) (Fin m) := by
    intro x y hxy
    rcases hxy with ⟨_, a, b, hab, rfl, rfl⟩
    exact (completeBipartiteGraphSwapIso (Fin m) (Fin n)).map_rel_iff.mpr (hG hab)
  have hfree' : ¬ ∃ (L : Finset (Fin n)) (R : Finset (Fin m)),
      L.card = t ∧ R.card = s ∧ ∀ b ∈ L, ∀ a ∈ R, G'.Adj (Sum.inl b) (Sum.inr a) := by
    rintro ⟨L, R, hL, hR, hadj⟩
    refine hfree ⟨R, L, hR, hL, fun a ha b hb ↦ ?_⟩
    have h1 := hadj b hb a ha
    change G'.Adj (e (Sum.inr b)) (e (Sum.inl a)) at h1
    exact ((Iso.map e G).map_rel_iff.mp h1).symm
  have hle := card_edgeFinset_le_orderedZarankiewicz hG' hfree'
  have hcard : #G.edgeFinset = #G'.edgeFinset := by
    simpa [G'] using (Iso.map e G).card_edgeFinset_eq
  omega

/-- Swap symmetry of `orderedZarankiewicz`:
`orderedZarankiewicz m n s t = orderedZarankiewicz n m t s`. -/
theorem orderedZarankiewicz_comm (m n s t : ℕ) :
    orderedZarankiewicz m n s t = orderedZarankiewicz n m t s :=
  le_antisymm (orderedZarankiewicz_le_comm m n s t) (orderedZarankiewicz_le_comm n m t s)

private lemma free_completeBipartiteGraph_diag_iff_ordered {m n s : ℕ} (hs : 1 ≤ s)
    {G : SimpleGraph (Fin m ⊕ Fin n)} (hG : G ≤ completeBipartiteGraph (Fin m) (Fin n)) :
    (completeBipartiteGraph (Fin s) (Fin s)).Free G ↔
      ¬ ∃ (L : Finset (Fin m)) (R : Finset (Fin n)),
        L.card = s ∧ R.card = s ∧ ∀ a ∈ L, ∀ b ∈ R, G.Adj (Sum.inl a) (Sum.inr b) := by
  classical
  constructor
  · intro hfree ⟨L, R, hL, hR, hadj⟩
    apply hfree
    rw [completeBipartiteGraph_isContained_iff]
    refine ⟨L.map ⟨Sum.inl, Sum.inl_injective⟩, R.map ⟨Sum.inr, Sum.inr_injective⟩,
      by simp [hL], by simp [hR], ?_⟩
    intro x hx y hy
    rw [Finset.mem_coe, Finset.mem_map] at hx hy
    rcases hx with ⟨a, ha, rfl⟩
    rcases hy with ⟨b, hb, rfl⟩
    exact hadj a ha b hb
  · intro hnot hcont
    rw [completeBipartiteGraph_isContained_iff] at hcont
    rcases hcont with ⟨L', R', hL', hR', hcomp⟩
    simp only [Fintype.card_fin] at hL' hR'
    have hLne : L'.Nonempty := Finset.card_pos.mp (by omega)
    have hRne : R'.Nonempty := Finset.card_pos.mp (by omega)
    rcases exists_inl_inr_of_isCompleteBetween hG hLne hRne hcomp with ⟨hL, hR⟩ | ⟨hL, hR⟩
    · let L : Finset (Fin m) := L'.preimage Sum.inl Sum.inl_injective.injOn
      let R : Finset (Fin n) := R'.preimage Sum.inr Sum.inr_injective.injOn
      have hLcard : L.card = s := by
        have himg : L.image Sum.inl = L' := by
          ext x
          simp only [L, Finset.mem_image, Finset.mem_preimage]
          exact ⟨fun ⟨a, ha, h⟩ ↦ h ▸ ha, fun hx ↦ let ⟨a, ha⟩ := hL x hx; ⟨a, ha ▸ hx, ha.symm⟩⟩
        rw [← himg, Finset.card_image_of_injective _ Sum.inl_injective] at hL'
        exact hL'
      have hRcard : R.card = s := by
        have himg : R.image Sum.inr = R' := by
          ext y
          simp only [R, Finset.mem_image, Finset.mem_preimage]
          exact ⟨fun ⟨b, hb, h⟩ ↦ h ▸ hb, fun hy ↦ let ⟨b, hb⟩ := hR y hy; ⟨b, hb ▸ hy, hb.symm⟩⟩
        rw [← himg, Finset.card_image_of_injective _ Sum.inr_injective] at hR'
        exact hR'
      exact hnot ⟨L, R, hLcard, hRcard, fun a ha b hb ↦
        hcomp (Finset.mem_preimage.mp ha) (Finset.mem_preimage.mp hb)⟩
    · let L : Finset (Fin m) := R'.preimage Sum.inl Sum.inl_injective.injOn
      let R : Finset (Fin n) := L'.preimage Sum.inr Sum.inr_injective.injOn
      have hLcard : L.card = s := by
        have himg : L.image Sum.inl = R' := by
          ext y
          simp only [L, Finset.mem_image, Finset.mem_preimage]
          exact ⟨fun ⟨a, ha, h⟩ ↦ h ▸ ha, fun hy ↦ let ⟨a, ha⟩ := hR y hy; ⟨a, ha ▸ hy, ha.symm⟩⟩
        rw [← himg, Finset.card_image_of_injective _ Sum.inl_injective] at hR'
        exact hR'
      have hRcard : R.card = s := by
        have himg : R.image Sum.inr = L' := by
          ext x
          simp only [R, Finset.mem_image, Finset.mem_preimage]
          exact ⟨fun ⟨b, hb, h⟩ ↦ h ▸ hb, fun hx ↦ let ⟨b, hb⟩ := hL x hx; ⟨b, hb ▸ hx, hb.symm⟩⟩
        rw [← himg, Finset.card_image_of_injective _ Sum.inr_injective] at hL'
        exact hL'
      exact hnot ⟨L, R, hLcard, hRcard, fun a ha b hb ↦
        (hcomp (Finset.mem_preimage.mp hb) (Finset.mem_preimage.mp ha)).symm⟩

/-- On the diagonal `s = t` with `1 ≤ s`, the ordered bipartite-matrix Zarankiewicz function
coincides with Mathlib's `zarankiewicz`:
`orderedZarankiewicz m n s s = zarankiewicz m n s s`. -/
theorem orderedZarankiewicz_eq_zarankiewicz_diag (m n : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    orderedZarankiewicz m n s s = zarankiewicz m n s s := by
  apply le_antisymm
  · rw [orderedZarankiewicz_le_iff]
    intro G _ hG hfree
    have hfree' : (completeBipartiteGraph (Fin s) (Fin s)).Free G :=
      (free_completeBipartiteGraph_diag_iff_ordered hs hG).mpr hfree
    exact (zarankiewicz_le_iff (Fintype.card_fin m) (Fintype.card_fin n)
      (Fintype.card_fin s) (Fintype.card_fin s) (zarankiewicz m n s s)).mp le_rfl hG hfree'
  · rw [zarankiewicz_le_iff (Fintype.card_fin m) (Fintype.card_fin n)
      (Fintype.card_fin s) (Fintype.card_fin s)]
    intro G _ hG hfree
    have hfree' := (free_completeBipartiteGraph_diag_iff_ordered hs hG).mp hfree
    exact card_edgeFinset_le_orderedZarankiewicz hG hfree'

/-- Equal-part version of `orderedZarankiewicz_eq_zarankiewicz_diag`: if `s = t` and `1 ≤ s`, then
`orderedZarankiewicz m n s t = zarankiewicz m n s t`. -/
theorem orderedZarankiewicz_eq_zarankiewicz_of_eq {m n s t : ℕ} (hst : s = t) (hs : 1 ≤ s) :
    orderedZarankiewicz m n s t = zarankiewicz m n s t := by
  subst hst
  exact orderedZarankiewicz_eq_zarankiewicz_diag m n hs

private lemma sum_prod_ite_finset {V : Type*} [Fintype V] [DecidableEq V] (a b : V → ℝ) :
    ∑ S : Finset V, (∏ x : V, if x ∈ S then a x else b x) = ∏ x : V, (a x + b x) := by
  rw [Finset.prod_add]
  have hpow : (Finset.univ : Finset V).powerset = Finset.univ := by
    ext S
    simp only [Finset.powerset_univ, Finset.mem_univ]
  rw [hpow]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Finset.prod_ite]
  have hf1 : (Finset.univ.filter fun x ↦ x ∈ S) = S := by
    ext x
    simp only [Finset.subset_univ, Finset.filter_mem_eq_of_subset]
  have hf2 : (Finset.univ.filter fun x ↦ x ∉ S) = Finset.univ \ S := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
  rw [hf1, hf2]

private lemma sum_bernoulli_supset {V : Type*} [Fintype V] [DecidableEq V] (p : ℝ)
    (E₁ : Finset V) :
    (∑ S : Finset V, if E₁ ⊆ S then (∏ x : V, if x ∈ S then p else 1 - p) else 0) =
      p ^ E₁.card := by
  let a : V → ℝ := fun _ ↦ p
  let b : V → ℝ := fun x ↦ if x ∈ E₁ then 0 else 1 - p
  have hterm : ∀ S : Finset V,
      (∏ x : V, if x ∈ S then a x else b x) =
        if E₁ ⊆ S then (∏ x : V, if x ∈ S then p else 1 - p) else 0 := by
    intro S
    by_cases hcond : E₁ ⊆ S
    · simp only [hcond, ↓reduceIte]
      refine Finset.prod_congr rfl fun x _ ↦ ?_
      by_cases hxS : x ∈ S
      · simp only [hxS, ↓reduceIte, a]
      · have hxE1 : x ∉ E₁ := fun h ↦ hxS (hcond h)
        simp only [hxS, ↓reduceIte, hxE1, b]
    · simp only [hcond, ↓reduceIte]
      obtain ⟨x, hxE1, hxS⟩ := Finset.not_subset.mp hcond
      exact Finset.prod_eq_zero (Finset.mem_univ x)
        (by simp only [hxS, ↓reduceIte, hxE1, b])
  calc
    (∑ S : Finset V, if E₁ ⊆ S then (∏ x : V, if x ∈ S then p else 1 - p) else 0)
      = ∑ S : Finset V, (∏ x : V, if x ∈ S then a x else b x) :=
          Finset.sum_congr rfl fun S _ ↦ (hterm S).symm
    _ = ∏ x : V, (a x + b x) := sum_prod_ite_finset a b
    _ = p ^ E₁.card := by
        have hfac : ∀ x : V, a x + b x = if x ∈ E₁ then p else 1 := fun x ↦ by
          by_cases hx : x ∈ E₁ <;> simp [a, b, hx]
        simp_rw [hfac, ← Finset.prod_filter]
        have hf : (Finset.univ.filter fun x ↦ x ∈ E₁) = E₁ := by
          ext x
          simp only [Finset.subset_univ, Finset.filter_mem_eq_of_subset]
        rw [hf, Finset.prod_const]

private def bipGraphOfEdges {m n : ℕ} (E : Finset (Fin m × Fin n)) :
    SimpleGraph (Fin m ⊕ Fin n) where
  Adj u v :=
    match u, v with
    | .inl a, .inr b => (a, b) ∈ E
    | .inr b, .inl a => (a, b) ∈ E
    | _, _ => False
  symm := ⟨by rintro (a | b) (a' | b') h <;> exact h⟩
  loopless := ⟨by rintro (a | b) h <;> exact h⟩

private lemma bipGraphOfEdges_le {m n : ℕ} (E : Finset (Fin m × Fin n)) :
    bipGraphOfEdges E ≤ completeBipartiteGraph (Fin m) (Fin n) := by
  rintro (a | b) (a' | b') h <;> simp [bipGraphOfEdges, completeBipartiteGraph_adj] at h ⊢

private lemma card_edgeFinset_bipGraphOfEdges {m n : ℕ} (E : Finset (Fin m × Fin n))
    [DecidableRel (bipGraphOfEdges E).Adj] :
    #(bipGraphOfEdges E).edgeFinset = #E := by
  refine (Finset.card_bij (fun p _ ↦ s(Sum.inl p.1, Sum.inr p.2))
    (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_) (fun e he ↦ ?_)).symm
  · rw [mem_edgeFinset]
    exact hp
  · rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
    · exact False.elim (Sum.inl_ne_inr h1)
  · induction e using Sym2.ind with
    | _ u v =>
      rw [mem_edgeFinset] at he
      rcases u with a | b <;> rcases v with a' | b'
      · exact False.elim he
      · exact ⟨(a, b'), he, rfl⟩
      · exact ⟨(a', b), he, Sym2.eq_swap⟩
      · exact False.elim he

/-- **West's alteration lower bound** for `orderedZarankiewicz m n s t`: for all positive integers
`1 ≤ m`, `1 ≤ n`, `1 ≤ s`, `1 ≤ t` with `1 < s * t`,
`⌊(1 - 1 / (s! * t!)) * m ^ (1 - (s - 1) / (s * t - 1)) * n ^ (1 - (t - 1) / (s * t - 1))⌋₊`
is at most `orderedZarankiewicz m n s t`. -/
theorem floor_west_le_orderedZarankiewicz {m n s t : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hs : 1 ≤ s) (ht : 1 ≤ t) (hst : 1 < s * t) :
    Nat.floor ((1 - 1 / ((s.factorial : ℝ) * (t.factorial : ℝ))) *
      (m : ℝ) ^ (1 - ((s : ℝ) - 1) / ((s : ℝ) * (t : ℝ) - 1)) *
      (n : ℝ) ^ (1 - ((t : ℝ) - 1) / ((s : ℝ) * (t : ℝ) - 1))) ≤
      orderedZarankiewicz m n s t := by
  classical
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hs_ge1 : (1 : ℝ) ≤ (s : ℝ) := Nat.one_le_cast.mpr hs
  have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht
  have hst_gt1 : (1 : ℝ) < (s : ℝ) * (t : ℝ) := by exact_mod_cast hst
  set D : ℝ := (s : ℝ) * (t : ℝ) - 1
  have hD_pos : 0 < D := by linarith
  set α : ℝ := ((s : ℝ) - 1) / D
  set β : ℝ := ((t : ℝ) - 1) / D
  have hα_nonneg : 0 ≤ α := div_nonneg (by linarith) hD_pos.le
  have hβ_nonneg : 0 ≤ β := div_nonneg (by linarith) hD_pos.le
  set p : ℝ := (m : ℝ) ^ (-α) * (n : ℝ) ^ (-β)
  have hp_pos : 0 < p := mul_pos (Real.rpow_pos_of_pos hm_pos _) (Real.rpow_pos_of_pos hn_pos _)
  have hp_le1 : p ≤ 1 := by
    have hm_rpow : (m : ℝ) ^ (-α) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hm_ge1 (by linarith)
    have hn_rpow : (n : ℝ) ^ (-β) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn_ge1 (by linarith)
    calc p = (m : ℝ) ^ (-α) * (n : ℝ) ^ (-β) := rfl
      _ ≤ 1 * 1 := mul_le_mul hm_rpow hn_rpow (Real.rpow_nonneg hn_pos.le _) zero_le_one
      _ = 1 := one_mul 1
  have h1p_nonneg : 0 ≤ 1 - p := by linarith
  let w (E : Finset (Fin m × Fin n)) : ℝ :=
    ∏ e : Fin m × Fin n, if e ∈ E then p else 1 - p
  have hw_nonneg : ∀ E : Finset (Fin m × Fin n), 0 ≤ w E := fun E ↦
    Finset.prod_nonneg fun e _ ↦ by
      by_cases he : e ∈ E <;> simp only [he, ↓reduceIte, hp_pos.le, h1p_nonneg]
  have hw_sum : ∑ E : Finset (Fin m × Fin n), w E = 1 := by
    dsimp [w]
    rw [sum_prod_ite_finset]
    simp only [add_sub_cancel, Finset.prod_const_one]
  let U_rect : Finset (Finset (Fin m) × Finset (Fin n)) :=
    (Finset.univ : Finset (Fin m)).powersetCard s ×ˢ
      (Finset.univ : Finset (Fin n)).powersetCard t
  let badRects (E : Finset (Fin m × Fin n)) : Finset (Finset (Fin m) × Finset (Fin n)) :=
    U_rect.filter fun LR ↦ LR.1 ×ˢ LR.2 ⊆ E
  have hE_edges :
      ∑ E : Finset (Fin m × Fin n), w E * (#E : ℝ) = p * (m : ℝ) * (n : ℝ) := by
    have hcard : ∀ E : Finset (Fin m × Fin n),
        (#E : ℝ) = ∑ e : Fin m × Fin n, if e ∈ E then (1 : ℝ) else 0 := fun E ↦ by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_of_subset (Finset.subset_univ E),
        Finset.sum_const, nsmul_eq_mul, mul_one]
    simp_rw [hcard, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm : ∀ e : Fin m × Fin n,
        (∑ E : Finset (Fin m × Fin n), w E * (if e ∈ E then (1 : ℝ) else 0)) = p := fun e ↦ by
      have heq : ∀ E : Finset (Fin m × Fin n),
          w E * (if e ∈ E then (1 : ℝ) else 0) = if ({e} : Finset _) ⊆ E then w E else 0 := by
        intro E
        by_cases he : e ∈ E <;> simp [he]
      simp_rw [heq]
      simpa using sum_bernoulli_supset p ({e} : Finset (Fin m × Fin n))
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul]
    ring
  have hE_bad :
      ∑ E : Finset (Fin m × Fin n), w E * (#(badRects E) : ℝ) =
        (m.choose s : ℝ) * (n.choose t : ℝ) * p ^ (s * t) := by
    have hcard : ∀ E : Finset (Fin m × Fin n),
        (#(badRects E) : ℝ) =
          ∑ LR ∈ U_rect, if LR.1 ×ˢ LR.2 ⊆ E then (1 : ℝ) else 0 := fun E ↦ by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    simp_rw [hcard, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm : ∀ LR ∈ U_rect,
        (∑ E : Finset (Fin m × Fin n), w E * (if LR.1 ×ˢ LR.2 ⊆ E then (1 : ℝ) else 0)) =
          p ^ (s * t) := by
      intro LR hLR
      simp only [U_rect, Finset.mem_product, Finset.mem_powersetCard, Finset.subset_univ,
        true_and] at hLR
      have heq : ∀ E : Finset (Fin m × Fin n),
          w E * (if LR.1 ×ˢ LR.2 ⊆ E then (1 : ℝ) else 0) =
            if LR.1 ×ˢ LR.2 ⊆ E then w E else 0 := fun E ↦ by
        by_cases hsub : LR.1 ×ˢ LR.2 ⊆ E <;> simp [hsub]
      simp_rw [heq]
      rw [sum_bernoulli_supset p (LR.1 ×ˢ LR.2), Finset.card_product, hLR.1, hLR.2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hU_card : (#U_rect : ℝ) = (m.choose s : ℝ) * (n.choose t : ℝ) := by
      dsimp [U_rect]
      rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
        Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul]
    rw [hU_card]
  have hchoose_le :
      (m.choose s : ℝ) * (n.choose t : ℝ) ≤
        (1 / ((s.factorial : ℝ) * (t.factorial : ℝ))) * (m : ℝ) ^ s * (n : ℝ) ^ t := by
    have hm_ch : (s.factorial : ℝ) * (m.choose s : ℝ) ≤ (m : ℝ) ^ s := by
      exact_mod_cast (by
        rw [← Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.descFactorial_le_pow m s)
    have hn_ch : (t.factorial : ℝ) * (n.choose t : ℝ) ≤ (n : ℝ) ^ t := by
      exact_mod_cast (by
        rw [← Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.descFactorial_le_pow n t)
    have hs_fac_pos : (0 : ℝ) < (s.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos s)
    have ht_fac_pos : (0 : ℝ) < (t.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos t)
    have hm_ch' : (m.choose s : ℝ) ≤ (m : ℝ) ^ s / (s.factorial : ℝ) :=
      (le_div_iff₀ hs_fac_pos).mpr (by linarith)
    have hn_ch' : (n.choose t : ℝ) ≤ (n : ℝ) ^ t / (t.factorial : ℝ) :=
      (le_div_iff₀ ht_fac_pos).mpr (by linarith)
    calc
      (m.choose s : ℝ) * (n.choose t : ℝ)
        ≤ ((m : ℝ) ^ s / (s.factorial : ℝ)) * ((n : ℝ) ^ t / (t.factorial : ℝ)) :=
          mul_le_mul hm_ch' hn_ch' (Nat.cast_nonneg _) (by positivity)
      _ = (1 / ((s.factorial : ℝ) * (t.factorial : ℝ))) * (m : ℝ) ^ s * (n : ℝ) ^ t := by ring
  have hpmn_eq : p * (m : ℝ) * (n : ℝ) = (m : ℝ) ^ (1 - α) * (n : ℝ) ^ (1 - β) := by
    have hm1 : (m : ℝ) ^ (-α) * (m : ℝ) = (m : ℝ) ^ (1 - α) := by
      conv_lhs => arg 2; rw [← Real.rpow_one (m : ℝ)]
      rw [← Real.rpow_add hm_pos, sub_eq_add_neg, add_comm]
    have hn1 : (n : ℝ) ^ (-β) * (n : ℝ) = (n : ℝ) ^ (1 - β) := by
      conv_lhs => arg 2; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn_pos, sub_eq_add_neg, add_comm]
    calc
      p * (m : ℝ) * (n : ℝ)
        = ((m : ℝ) ^ (-α) * (m : ℝ)) * ((n : ℝ) ^ (-β) * (n : ℝ)) := by dsimp [p]; ring
      _ = (m : ℝ) ^ (1 - α) * (n : ℝ) ^ (1 - β) := by rw [hm1, hn1]
  have hpst_eq : (m : ℝ) ^ s * (n : ℝ) ^ t * p ^ (s * t) =
      (m : ℝ) ^ (1 - α) * (n : ℝ) ^ (1 - β) := by
    have hD_ne : (s : ℝ) * (t : ℝ) - 1 ≠ 0 := hD_pos.ne'
    have hm_exp : (s : ℝ) + (-α) * ((s : ℝ) * (t : ℝ)) = 1 - α := by
      dsimp [α, D]
      field_simp [hD_ne]
      ring
    have hn_exp : (t : ℝ) + (-β) * ((s : ℝ) * (t : ℝ)) = 1 - β := by
      apply mul_right_cancel₀ hD_pos.ne'
      have hβD : β * D = (t : ℝ) - 1 := div_mul_cancel₀ _ hD_pos.ne'
      have h1 : ((t : ℝ) + (-β) * ((s : ℝ) * (t : ℝ))) * D =
          (t : ℝ) * D - (β * D) * ((s : ℝ) * (t : ℝ)) := by ring
      have h2 : (1 - β) * D = D - β * D := by ring
      rw [h1, h2, hβD]
      dsimp [D]
      ring
    have hm_part : (m : ℝ) ^ s * ((m : ℝ) ^ (-α)) ^ (s * t) = (m : ℝ) ^ (1 - α) := by
      rw [← Real.rpow_natCast (m : ℝ) s, ← Real.rpow_natCast ((m : ℝ) ^ (-α)) (s * t),
        ← Real.rpow_mul hm_pos.le, ← Real.rpow_add hm_pos, Nat.cast_mul, hm_exp]
    have hn_part : (n : ℝ) ^ t * ((n : ℝ) ^ (-β)) ^ (s * t) = (n : ℝ) ^ (1 - β) := by
      rw [← Real.rpow_natCast (n : ℝ) t, ← Real.rpow_natCast ((n : ℝ) ^ (-β)) (s * t),
        ← Real.rpow_mul hn_pos.le, ← Real.rpow_add hn_pos, Nat.cast_mul, hn_exp]
    calc
      (m : ℝ) ^ s * (n : ℝ) ^ t * p ^ (s * t)
        = ((m : ℝ) ^ s * ((m : ℝ) ^ (-α)) ^ (s * t)) *
            ((n : ℝ) ^ t * ((n : ℝ) ^ (-β)) ^ (s * t)) := by
          dsimp [p]; rw [mul_pow]; ring
      _ = (m : ℝ) ^ (1 - α) * (n : ℝ) ^ (1 - β) := by rw [hm_part, hn_part]
  set target : ℝ := (1 - 1 / ((s.factorial : ℝ) * (t.factorial : ℝ))) *
    (m : ℝ) ^ (1 - α) * (n : ℝ) ^ (1 - β)
  have hE_diff : target ≤ ∑ E : Finset (Fin m × Fin n), w E * ((#E : ℝ) - (#(badRects E) : ℝ)) := by
    have hsplit : ∑ E : Finset (Fin m × Fin n), w E * ((#E : ℝ) - (#(badRects E) : ℝ)) =
        (∑ E : Finset (Fin m × Fin n), w E * (#E : ℝ)) -
          (∑ E : Finset (Fin m × Fin n), w E * (#(badRects E) : ℝ)) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [hsplit, hE_edges, hE_bad, hpmn_eq]
    have hbad_le : (m.choose s : ℝ) * (n.choose t : ℝ) * p ^ (s * t) ≤
        (1 / ((s.factorial : ℝ) * (t.factorial : ℝ))) *
          ((m : ℝ) ^ (1 - α) * (n : ℝ) ^ (1 - β)) := by
      calc
        (m.choose s : ℝ) * (n.choose t : ℝ) * p ^ (s * t)
          ≤ ((1 / ((s.factorial : ℝ) * (t.factorial : ℝ))) * (m : ℝ) ^ s * (n : ℝ) ^ t) *
              p ^ (s * t) := mul_le_mul_of_nonneg_right hchoose_le (pow_nonneg hp_pos.le _)
        _ = (1 / ((s.factorial : ℝ) * (t.factorial : ℝ))) *
              ((m : ℝ) ^ s * (n : ℝ) ^ t * p ^ (s * t)) := by ring
        _ = (1 / ((s.factorial : ℝ) * (t.factorial : ℝ))) *
              ((m : ℝ) ^ (1 - α) * (n : ℝ) ^ (1 - β)) := by rw [hpst_eq]
    dsimp [target]
    linarith
  have hexists : ∃ E : Finset (Fin m × Fin n), target ≤ (#E : ℝ) - (#(badRects E) : ℝ) := by
    by_contra! hlt
    have hsum_lt :
        ∑ E : Finset (Fin m × Fin n), w E * ((#E : ℝ) - (#(badRects E) : ℝ)) <
          ∑ E : Finset (Fin m × Fin n), w E * target := by
      have hw_pos : ∃ E₀ : Finset (Fin m × Fin n), 0 < w E₀ := by
        by_contra! hall
        have hle : ∑ E : Finset (Fin m × Fin n), w E ≤ 0 := Finset.sum_nonpos fun E _ ↦ hall E
        linarith [hw_sum]
      obtain ⟨E₀, hE₀⟩ := hw_pos
      exact Finset.sum_lt_sum (fun E _ ↦ mul_le_mul_of_nonneg_left (hlt E).le (hw_nonneg E))
        ⟨E₀, Finset.mem_univ E₀, mul_lt_mul_of_pos_left (hlt E₀) hE₀⟩
    have hsum_target : ∑ E : Finset (Fin m × Fin n), w E * target = target := by
      rw [← Finset.sum_mul, hw_sum, one_mul]
    linarith
  obtain ⟨E, hE⟩ := hexists
  let rep (LR : Finset (Fin m) × Finset (Fin n)) : Fin m × Fin n :=
    if h : LR.1.Nonempty ∧ LR.2.Nonempty then (LR.1.min' h.1, LR.2.min' h.2)
    else (⟨0, hm⟩, ⟨0, hn⟩)
  let E' : Finset (Fin m × Fin n) := E \ (badRects E).image rep
  have hE'_sub : E' ⊆ E := Finset.sdiff_subset
  have hE'_card : (#E : ℝ) - (#(badRects E) : ℝ) ≤ (#E' : ℝ) := by
    have hnat : #E ≤ #E' + #(badRects E) := by
      have h1 : E ⊆ E' ∪ (badRects E).image rep := by
        intro x hx
        by_cases hx' : x ∈ (badRects E).image rep
        · exact Finset.mem_union_right _ hx'
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hx'⟩)
      exact (Finset.card_le_card h1).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _))
    have hreal : (#E : ℝ) ≤ (#E' : ℝ) + (#(badRects E) : ℝ) := by exact_mod_cast hnat
    linarith
  have hE'_free : ¬ ∃ (L : Finset (Fin m)) (R : Finset (Fin n)),
      L.card = s ∧ R.card = t ∧ ∀ a ∈ L, ∀ b ∈ R, (bipGraphOfEdges E').Adj (.inl a) (.inr b) := by
    rintro ⟨L, R, hL, hR, hadj⟩
    have hsub' : L ×ˢ R ⊆ E' := by
      intro ⟨a, b⟩ hab
      rw [Finset.mem_product] at hab
      exact hadj a hab.1 b hab.2
    have hbad_mem : (L, R) ∈ badRects E := by
      simp only [badRects, U_rect, Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard,
        Finset.subset_univ, true_and]
      exact ⟨⟨hL, hR⟩, hsub'.trans hE'_sub⟩
    have hLne : L.Nonempty := Finset.card_pos.mp (by omega)
    have hRne : R.Nonempty := Finset.card_pos.mp (by omega)
    have hrep_mem_rect : rep (L, R) ∈ L ×ˢ R := by
      dsimp [rep]
      split_ifs with h
      · rw [Finset.mem_product]
        exact ⟨Finset.min'_mem L hLne, Finset.min'_mem R hRne⟩
      · exact False.elim (h ⟨hLne, hRne⟩)
    have hrep_in_img : rep (L, R) ∈ (badRects E).image rep :=
      Finset.mem_image.mpr ⟨(L, R), hbad_mem, rfl⟩
    exact (Finset.mem_sdiff.mp (hsub' hrep_mem_rect)).2 hrep_in_img
  have hzar : #E' ≤ orderedZarankiewicz m n s t := by
    rw [← card_edgeFinset_bipGraphOfEdges E']
    exact card_edgeFinset_le_orderedZarankiewicz (bipGraphOfEdges_le E') hE'_free
  have hreal : target ≤ (orderedZarankiewicz m n s t : ℝ) :=
    hE.trans (hE'_card.trans (by exact_mod_cast hzar))
  exact Nat.floor_le_of_le hreal

/-- Diagonal West alteration lower bound for Mathlib's `zarankiewicz m n s s`: for all positive
integers `1 ≤ m`, `1 ≤ n`, and `2 ≤ s`,
`⌊(1 - 1 / (s! * s!)) * m ^ (1 - (s - 1) / (s ^ 2 - 1)) * n ^ (1 - (s - 1) / (s ^ 2 - 1))⌋₊`
is at most `zarankiewicz m n s s`. -/
theorem floor_west_diag_le_zarankiewicz {m n s : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hs : 2 ≤ s) :
    Nat.floor ((1 - 1 / ((s.factorial : ℝ) * (s.factorial : ℝ))) *
      (m : ℝ) ^ (1 - ((s : ℝ) - 1) / ((s : ℝ) * (s : ℝ) - 1)) *
      (n : ℝ) ^ (1 - ((s : ℝ) - 1) / ((s : ℝ) * (s : ℝ) - 1))) ≤
      zarankiewicz m n s s := by
  have hs1 : 1 ≤ s := by omega
  have hss : 1 < s * s := by nlinarith
  rw [← orderedZarankiewicz_eq_zarankiewicz_diag m n hs1]
  exact floor_west_le_orderedZarankiewicz hm hn hs1 hs1 hss

/-- Unconditional `(2, 2)` alteration lower bound on `zarankiewicz m n 2 2`: for all natural
numbers `m, n : ℕ`, `⌊(3 / 4) * m ^ (2 / 3) * n ^ (2 / 3)⌋₊ ≤ zarankiewicz m n 2 2`. -/
theorem floor_three_fourths_rpow_le_zarankiewicz_two_two (m n : ℕ) :
    Nat.floor ((3 / 4 : ℝ) * (m : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3)) ≤
      zarankiewicz m n 2 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have h := floor_west_diag_le_zarankiewicz hm hn (by norm_num : 2 ≤ 2)
      have hc : (1 - 1 / (((2 : ℕ).factorial : ℝ) * ((2 : ℕ).factorial : ℝ))) = 3 / 4 := by
        norm_num [Nat.factorial]
      have he : 1 - (((2 : ℕ) : ℝ) - 1) / (((2 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) - 1) = (2 : ℝ) / 3 := by
        norm_num
      rwa [hc, he] at h

end OrderedZarankiewiczAndWest

/-! ### 4. Concrete Witnesses -/

section Witnesses

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Concrete strictness witness: `zarankiewicz 4 3 2 2 < 8` (since `(3 - 1) * √4 + 4 = 8`). -/
theorem zarankiewicz_four_three_two_two_lt_eight : zarankiewicz 4 3 2 2 < 8 := by
  have hlt := zarankiewicz_two_two_lt_swap (by norm_num : 2 ≤ 4) (by norm_num : 2 ≤ 3)
  have h4 : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h4] at hlt
  norm_num at hlt
  exact_mod_cast hlt

/-- Exact Zarankiewicz value `zarankiewicz 4 3 2 2 = 7`. -/
theorem zarankiewicz_four_three_two_two_eq_seven : zarankiewicz 4 3 2 2 = 7 := by
  classical
  apply le_antisymm
  · have := zarankiewicz_four_three_two_two_lt_eight
    omega
  · have hlt : 6 < zarankiewicz 4 3 2 2 := by
      rw [lt_zarankiewicz_iff (Fintype.card_fin 4) (Fintype.card_fin 3)
        (Fintype.card_fin 2) (Fintype.card_fin 2)]
      let E : Finset (Fin 4 × Fin 3) :=
        {(0, 0), (0, 1), (1, 0), (1, 2), (2, 1), (2, 2), (3, 0)}
      let G := bipGraphOfEdges E
      refine ⟨G, inferInstance, bipGraphOfEdges_le E, ?_, ?_⟩
      · have hrect : E.IsRectFree := by decide
        have hnot : ¬ ∃ (L : Finset (Fin 4)) (R : Finset (Fin 3)),
            L.card = 2 ∧ R.card = 2 ∧ ∀ a ∈ L, ∀ b ∈ R, G.Adj (.inl a) (.inr b) := by
          rintro ⟨L, R, hL, hR, hadj⟩
          obtain ⟨a₁, a₂, ha, rfl⟩ := Finset.card_eq_two.mp hL
          obtain ⟨b₁, b₂, hb, rfl⟩ := Finset.card_eq_two.mp hR
          exact hrect ha hb (hadj a₁ (by simp) b₁ (by simp)) (hadj a₁ (by simp) b₂ (by simp))
            (hadj a₂ (by simp) b₁ (by simp)) (hadj a₂ (by simp) b₂ (by simp))
        exact (free_completeBipartiteGraph_diag_iff_ordered (by norm_num : 1 ≤ 2)
          (bipGraphOfEdges_le E)).mpr hnot
      · rw [card_edgeFinset_bipGraphOfEdges E]
        decide
    omega

/-- Concrete witness: the bipartite incidence graph of $\mathrm{PG}(2, \mathbb{F}_2)$ (the Heawood
graph) is $K_{2, 2}$-free. -/
theorem free_completeBipartiteGraph_two_two_pg2BipartiteGraph_two :
    (completeBipartiteGraph (Fin 2) (Fin 2)).Free (pg2BipartiteGraph 2) :=
  free_completeBipartiteGraph_two_two_pg2BipartiteGraph 2

/-- Concrete witness: the bipartite incidence graph of $\mathrm{PG}(2, \mathbb{F}_2)$ has exactly
`21` edges. -/
theorem card_edgeFinset_pg2BipartiteGraph_two :
    #(pg2BipartiteGraph 2).edgeFinset = 21 := by
  simpa using card_edgeFinset_pg2BipartiteGraph 2

/-- Exact Zarankiewicz value `zarankiewicz 7 7 2 2 = 21`, where the projective-plane incidence
construction over $\mathbb{F}_2$ meets Reiman's upper bound. -/
theorem zarankiewicz_seven_seven_two_two : zarankiewicz 7 7 2 2 = 21 := by
  apply le_antisymm
  · have hreiman := zarankiewicz_symm_two_two_le_reiman 7 (by norm_num)
    have hsqrt : Real.sqrt (4 * ((7 : ℕ) : ℝ) - 3) = 5 := by
      rw [show 4 * ((7 : ℕ) : ℝ) - 3 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt] at hreiman
    norm_num at hreiman
    exact_mod_cast hreiman
  · exact mul_le_zarankiewicz_of_prime (p := 2) (n := 7) (by norm_num)

/-- Concrete alteration witness at `m = n = 8`: `12 ≤ zarankiewicz 8 8 2 2`. -/
theorem twelve_le_zarankiewicz_eight_eight_two_two : 12 ≤ zarankiewicz 8 8 2 2 := by
  have h := floor_three_fourths_rpow_le_zarankiewicz_two_two 8 8
  have h8 : ((8 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) = 4 := by
    rw [show ((8 : ℕ) : ℝ) = 2 ^ 3 by norm_num, ← Real.rpow_natCast (2 : ℝ) 3,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [h8] at h
  norm_num at h
  exact h

/-- Concrete separation witness for `orderedZarankiewicz`: `orderedZarankiewicz 2 1 1 2 = 2`
(whereas `zarankiewicz 2 1 1 2 = 1`). -/
theorem orderedZarankiewicz_two_one_one_two : orderedZarankiewicz 2 1 1 2 = 2 := by
  classical
  apply le_antisymm
  · rw [orderedZarankiewicz_le_iff]
    intro G _ hG _
    have hsum := sum_degree_inr_eq_card_edgeFinset hG
    have hdeg : G.degree (Sum.inr 0) ≤ 2 := by
      have hsub : G.neighborFinset (Sum.inr 0) ⊆
          ({Sum.inl 0, Sum.inl 1} : Finset (Fin 2 ⊕ Fin 1)) := by
        intro x hx
        rw [mem_neighborFinset] at hx
        have hc := hG hx
        rcases x with a | b
        · fin_cases a <;> simp
        · simp [completeBipartiteGraph_adj] at hc
      rw [← card_neighborFinset_eq_degree]
      exact (Finset.card_le_card hsub).trans (by decide)
    have hfin : ∑ w : Fin 1, G.degree (Sum.inr w) = G.degree (Sum.inr 0) := by simp
    omega
  · have hlt : 1 < orderedZarankiewicz 2 1 1 2 := by
      rw [lt_orderedZarankiewicz_iff]
      refine ⟨completeBipartiteGraph (Fin 2) (Fin 1), inferInstance, le_rfl, ?_, ?_⟩
      · rintro ⟨_, R, _, hRcard, _⟩
        have hle : R.card ≤ Fintype.card (Fin 1) := Finset.card_le_univ R
        simp only [Fintype.card_fin] at hle
        omega
      · have hsum := sum_degree_inl_eq_card_edgeFinset
          (le_rfl : completeBipartiteGraph (Fin 2) (Fin 1) ≤ completeBipartiteGraph (Fin 2) (Fin 1))
        have hdeg : ∀ v : Fin 2, (completeBipartiteGraph (Fin 2) (Fin 1)).degree (Sum.inl v) = 1 :=
          fun v ↦ by
            rw [← card_neighborFinset_eq_degree]
            have hnb : (completeBipartiteGraph (Fin 2) (Fin 1)).neighborFinset (Sum.inl v) =
                {Sum.inr 0} := by
              ext x
              rcases x with a | b
              · simp [completeBipartiteGraph_adj]
              · fin_cases b; simp [completeBipartiteGraph_adj]
            rw [hnb, Finset.card_singleton]
        simp_rw [hdeg] at hsum
        simp at hsum
        omega
    omega

end Witnesses

end SimpleGraph
