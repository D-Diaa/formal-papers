module

public import PaperLib.Combinatorics.MixedMetricDimension.GadgetSoundness

/-!
# Completeness of the 3-SAT Gadget for Mixed Metric Dimension

This module constructs the truth-assignment candidate mixed metric basis
`SimpleGraph.mdimTruthBasis Φ τ` of cardinality `2 * Φ.clauses.length + Φ.numVars` in
`SimpleGraph.mdimSATGraph Φ` and proves that, under the 3-SAT regularity conditions
`1 ≤ Φ.clauses.length`, `SimpleGraph.mdimEveryVarOccurs Φ`, and
`SimpleGraph.mdimClauseConsistent Φ`, every satisfying truth assignment `τ` generates all vertices
and edges of `SimpleGraph.mdimSATGraph Φ`. Both regularity hypotheses are structurally necessary for
the `2 * Φ.clauses.length + Φ.numVars` upper bound: an unused variable leaves `F_i` of degree `1`
(forcing `F_i` into every mixed metric generator), while complementary literals in a single clause
`c_j` connect both `T_i` and `F_i` to `c_j^2` and equalize distances to `c_j^1 c_j^2` and
`c_j^2 c_j^4`; both conditions are enforced by linear-size clause normalization in
`Complexity.lean`. Combining completeness with unconditional soundness from `GadgetSoundness.lean`
yields the exact threshold equivalence on both `SimpleGraph.mdimSATGraph Φ` and
`SimpleGraph.mdimSATFinGraph Φ`.

## Main declarations

* `SimpleGraph.mdimTruthBasis`, `SimpleGraph.card_mdimTruthBasis`.
* `SimpleGraph.isMixedMetricGenerator_mdimTruthBasis`.
* `SimpleGraph.mixedMetricDim_mdimSATGraph_eq_of_isSatisfiable`.
* `SimpleGraph.mixedMetricDim_mdimSATGraph_eq_iff_isSatisfiable`.
* `SimpleGraph.mixedMetricDim_mdimSATFinGraph_le_iff_isSatisfiable`.
-/

public section

namespace SimpleGraph

/-! ### 1. Completeness under `mdimEveryVarOccurs` and `mdimClauseConsistent` -/

section Completeness


@[simp]
private def vec6 (a b c d e f : ℕ) (r : Fin 6) : ℕ :=
  if r = 0 then a
  else if r = 1 then b
  else if r = 2 then c
  else if r = 3 then d
  else if r = 4 then e
  else f

private def xDist0 : Fin 6 → ℕ := vec6 0 3 2 3 1 2

private def xDist1 : Fin 6 → ℕ := vec6 3 0 3 2 2 1

private def yDist0 : Fin 6 → ℕ := vec6 0 1 1 2 2 2

private def yDist1 : Fin 6 → ℕ := vec6 1 0 2 1 1 3

private lemma xDist_portal_lip {a b : ℕ} (hab : a ≤ b + 3 ∧ b ≤ a + 3) {r₁ r₂ : Fin 6}
    (hadj : mdimXAdj r₁ r₂ = true) :
    min (a + xDist0 r₂) (b + xDist1 r₂) ≤ min (a + xDist0 r₁) (b + xDist1 r₁) + 1 := by
  fin_cases r₁ <;> fin_cases r₂ <;> simp [mdimXAdj_def, xDist0, xDist1] at hadj ⊢ <;> omega

private lemma yDist_portal_lip {a b : ℕ} (hab : a ≤ b + 1 ∧ b ≤ a + 1) {s₁ s₂ : Fin 6}
    (hadj : mdimYAdj s₁ s₂ = true) :
    min (a + yDist0 s₂) (b + yDist1 s₂) ≤ min (a + yDist0 s₁) (b + yDist1 s₁) + 1 := by
  fin_cases s₁ <;> fin_cases s₂ <;> simp [mdimYAdj_def, yDist0, yDist1] at hadj ⊢ <;> omega

private lemma le_dist_of_lipschitz {W : Type*} {G : SimpleGraph W} {s : W} {f : W → ℕ}
    (h0 : f s = 0) (hlip : ∀ {u v : W}, G.Adj u v → f v ≤ f u + 1)
    {v : W} (hreach : G.Reachable s v) : f v ≤ G.dist s v := by
  obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
  rw [← hp]
  suffices hwalk : ∀ {u w : W} (q : G.Walk u w), f w ≤ f u + q.length by
    simpa [h0] using hwalk p
  intro u w q
  induction q with
  | nil => simp
  | @cons x y z hxy q' ih =>
    have hstep := hlip hxy
    rw [Walk.length_cons]
    omega

private def fC5 (Φ : Computability.ThreeSATInstance) (j : Fin Φ.clauses.length) :
    MDimGadgetVert Φ.numVars Φ.clauses.length → ℕ
  | .inr (k, s) => if k = j then vec6 2 1 3 2 0 4 s else 2 + yDist1 s
  | .inl (i, r) =>
      let dT := if mdimClauseHasLit Φ j i false || !mdimClauseHasLit Φ j i true then 2 else 3
      let dF := if mdimClauseHasLit Φ j i true then 2 else 3
      min (dT + xDist0 r) (dF + xDist1 r)

private lemma fC5_lip (Φ : Computability.ThreeSATInstance) (j : Fin Φ.clauses.length)
    {u v : MDimGadgetVert Φ.numVars Φ.clauses.length}
    (hadj : (mdimSATGraph Φ).Adj u v) : fC5 Φ j v ≤ fC5 Φ j u + 1 := by
  rcases u with ⟨i₁, r₁⟩ | ⟨k₁, s₁⟩ <;> rcases v with ⟨i₂, r₂⟩ | ⟨k₂, s₂⟩
  · rw [mdimSATGraph_adj_inl] at hadj
    rcases hadj with ⟨rfl, hx⟩
    simp only [fC5]
    exact xDist_portal_lip (by split_ifs <;> omega) hx
  · rw [mdimSATGraph_adj_inl_inr, mdimCrossAdj_def] at hadj
    simp only [fC5]
    by_cases hk : k₂ = j
    · subst hk
      fin_cases r₁ <;> fin_cases s₂ <;>
        cases hp : mdimClauseHasLit Φ k₂ i₁ true <;>
        cases hn : mdimClauseHasLit Φ k₂ i₁ false <;>
        simp [hp, hn, xDist0, xDist1] at hadj ⊢
    · simp only [hk, ↓reduceIte]
      fin_cases r₁ <;> fin_cases s₂ <;>
        cases hp : mdimClauseHasLit Φ k₂ i₁ true <;>
        cases hn : mdimClauseHasLit Φ k₂ i₁ false <;>
        simp [hp, hn, xDist0, xDist1, yDist1] at hadj ⊢ <;>
        split_ifs <;> omega
  · rw [mdimSATGraph_adj_inr_inl, mdimCrossAdj_def] at hadj
    simp only [fC5]
    by_cases hk : k₁ = j
    · subst hk
      fin_cases r₂ <;> fin_cases s₁ <;>
        cases hp : mdimClauseHasLit Φ k₁ i₂ true <;>
        cases hn : mdimClauseHasLit Φ k₁ i₂ false <;>
        simp [hp, hn, xDist0, xDist1] at hadj ⊢
    · simp only [hk, ↓reduceIte]
      fin_cases r₂ <;> fin_cases s₁ <;>
        cases hp : mdimClauseHasLit Φ k₁ i₂ true <;>
        cases hn : mdimClauseHasLit Φ k₁ i₂ false <;>
        simp [hp, hn, xDist0, xDist1, yDist1] at hadj ⊢ <;>
        split_ifs <;> omega
  · simp only [fC5]
    by_cases hk12 : k₁ = k₂
    · subst hk12
      rw [mdimSATGraph_adj_inr_same] at hadj
      split_ifs <;> (fin_cases s₁ <;> fin_cases s₂ <;> simp [mdimYAdj_def, yDist1] at hadj ⊢)
    · rw [mdimSATGraph_adj_inr_ne Φ hk12] at hadj
      rcases hadj with ⟨rfl, rfl⟩
      split_ifs <;> simp [yDist1]

private def fC6Coarse (n m : ℕ) (k : Fin m) : MDimGadgetVert n m → ℕ
  | .inr (j, s) => if j = k then vec6 2 3 1 2 4 0 s else 4
  | .inl (_, _) => 3

private lemma fC6Coarse_lip (Φ : Computability.ThreeSATInstance) (k : Fin Φ.clauses.length)
    {u v : MDimGadgetVert Φ.numVars Φ.clauses.length}
    (hadj : (mdimSATGraph Φ).Adj u v) :
    fC6Coarse Φ.numVars Φ.clauses.length k v ≤
      fC6Coarse Φ.numVars Φ.clauses.length k u + 1 := by
  rcases u with ⟨i₁, r₁⟩ | ⟨j₁, s₁⟩ <;> rcases v with ⟨i₂, r₂⟩ | ⟨j₂, s₂⟩
  · simp [fC6Coarse]
  · rw [mdimSATGraph_adj_inl_inr, mdimCrossAdj_def] at hadj
    simp only [fC6Coarse]
    by_cases hj : j₂ = k
    · subst hj
      fin_cases r₁ <;> fin_cases s₂ <;>
        cases hp : mdimClauseHasLit Φ j₂ i₁ true <;>
        cases hn : mdimClauseHasLit Φ j₂ i₁ false <;>
        simp [hp, hn] at hadj ⊢
    · simp [hj]
  · rw [mdimSATGraph_adj_inr_inl, mdimCrossAdj_def] at hadj
    simp only [fC6Coarse]
    by_cases hj : j₁ = k
    · subst hj
      fin_cases r₂ <;> fin_cases s₁ <;>
        cases hp : mdimClauseHasLit Φ j₁ i₂ true <;>
        cases hn : mdimClauseHasLit Φ j₁ i₂ false <;>
        simp [hp, hn] at hadj ⊢
    · simp [hj]
  · simp only [fC6Coarse]
    by_cases hj12 : j₁ = j₂
    · subst hj12
      rw [mdimSATGraph_adj_inr_same] at hadj
      split_ifs <;> (fin_cases s₁ <;> fin_cases s₂ <;> simp [mdimYAdj_def] at hadj ⊢)
    · rw [mdimSATGraph_adj_inr_ne Φ hj12] at hadj
      rcases hadj with ⟨rfl, rfl⟩
      split_ifs <;> simp



/-- The truth-assignment candidate mixed metric basis of size `2 * m + n` in
`SimpleGraph.mdimSATGraph Φ`, selecting `a_i` when `τ i = true`, `b_i` when `τ i = false`, and
both clause leaves `c_j^5` and `c_j^6` for every clause `j`. -/
def mdimTruthBasis (Φ : Computability.ThreeSATInstance) (τ : Fin Φ.numVars → Bool) :
    Finset (MDimGadgetVert Φ.numVars Φ.clauses.length) :=
  (Finset.univ.map ⟨fun i : Fin Φ.numVars ↦ .inl (i, if τ i then 2 else 3),
    fun _ _ h ↦ (Prod.mk.inj (Sum.inl.inj h)).1⟩) ∪
  ((Finset.univ.map ⟨fun j : Fin Φ.clauses.length ↦ .inr (j, 4),
    fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).1⟩) ∪
   (Finset.univ.map ⟨fun j : Fin Φ.clauses.length ↦ .inr (j, 5),
    fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).1⟩))

private lemma mem_mdimTruthBasis_var (Φ : Computability.ThreeSATInstance)
    (τ : Fin Φ.numVars → Bool) (i : Fin Φ.numVars) :
    Sum.inl (i, if τ i then 2 else 3) ∈ mdimTruthBasis Φ τ := by
  simp only [mdimTruthBasis, Finset.mem_union, Finset.mem_map, Finset.mem_univ, true_and]
  exact Or.inl ⟨i, rfl⟩

private lemma mem_mdimTruthBasis_c5 (Φ : Computability.ThreeSATInstance)
    (τ : Fin Φ.numVars → Bool) (j : Fin Φ.clauses.length) :
    Sum.inr (j, 4) ∈ mdimTruthBasis Φ τ := by
  simp only [mdimTruthBasis, Finset.mem_union, Finset.mem_map, Finset.mem_univ, true_and]
  exact Or.inr (Or.inl ⟨j, rfl⟩)

private lemma mem_mdimTruthBasis_c6 (Φ : Computability.ThreeSATInstance)
    (τ : Fin Φ.numVars → Bool) (j : Fin Φ.clauses.length) :
    Sum.inr (j, 5) ∈ mdimTruthBasis Φ τ := by
  simp only [mdimTruthBasis, Finset.mem_union, Finset.mem_map, Finset.mem_univ, true_and]
  exact Or.inr (Or.inr ⟨j, rfl⟩)

/-- `SimpleGraph.mdimTruthBasis Φ τ` has cardinality `2 * Φ.clauses.length + Φ.numVars`. -/
@[simp]
theorem card_mdimTruthBasis (Φ : Computability.ThreeSATInstance) (τ : Fin Φ.numVars → Bool) :
    (mdimTruthBasis Φ τ).card = 2 * Φ.clauses.length + Φ.numVars := by
  classical
  dsimp [mdimTruthBasis]
  rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
  · simp; omega
  · rw [Finset.disjoint_left]
    rintro x hx₁ hx₂
    simp only [Finset.mem_map, Finset.mem_univ, true_and] at hx₁ hx₂
    obtain ⟨j₁, rfl⟩ := hx₁; obtain ⟨j₂, h⟩ := hx₂
    exact absurd (Prod.mk.inj (Sum.inr.inj h)).2 (by decide)
  · rw [Finset.disjoint_left]
    rintro x hxA hxB
    simp only [Finset.mem_union, Finset.mem_map, Finset.mem_univ, true_and] at hxA hxB
    obtain ⟨i, rfl⟩ := hxA
    rcases hxB with ⟨j, h⟩ | ⟨j, h⟩ <;> exact Sum.inr_ne_inl h

private lemma dist_c5_exact_clause {Φ : Computability.ThreeSATInstance}
    (hm : 1 ≤ Φ.clauses.length) (j : Fin Φ.clauses.length) (s : Fin 6) :
    (mdimSATGraph Φ).dist (.inr (j, 4)) (.inr (j, s)) = vec6 2 1 3 2 0 4 s := by
  have hconn := connected_mdimSATGraph hm
  have hlb := le_dist_of_lipschitz (f := fC5 Φ j) (by simp [fC5])
    (fun h ↦ fC5_lip Φ j h) (hconn (.inr (j, 4)) (.inr (j, s)))
  simp only [fC5, ↓reduceIte] at hlb
  have h41 : (mdimSATGraph Φ).Adj (.inr (j, 4)) (.inr (j, 1)) := by simp [mdimYAdj_def]
  have h10 : (mdimSATGraph Φ).Adj (.inr (j, 1)) (.inr (j, 0)) := by simp [mdimYAdj_def]
  have h13 : (mdimSATGraph Φ).Adj (.inr (j, 1)) (.inr (j, 3)) := by simp [mdimYAdj_def]
  have h02 : (mdimSATGraph Φ).Adj (.inr (j, 0)) (.inr (j, 2)) := by simp [mdimYAdj_def]
  have h25 : (mdimSATGraph Φ).Adj (.inr (j, 2)) (.inr (j, 5)) := by simp [mdimYAdj_def]
  apply le_antisymm _ hlb
  fin_cases s
  · exact (mdimSATGraph Φ).dist_le (Walk.cons h41 (Walk.cons h10 Walk.nil))
  · exact (mdimSATGraph Φ).dist_le (Walk.cons h41 Walk.nil)
  · exact (mdimSATGraph Φ).dist_le (Walk.cons h41 (Walk.cons h10 (Walk.cons h02 Walk.nil)))
  · exact (mdimSATGraph Φ).dist_le (Walk.cons h41 (Walk.cons h13 Walk.nil))
  · simp
  · exact (mdimSATGraph Φ).dist_le
      (Walk.cons h41 (Walk.cons h10 (Walk.cons h02 (Walk.cons h25 Walk.nil))))

private lemma dist_c5_ge_two_of_ne_c2_c5 {Φ : Computability.ThreeSATInstance}
    (hm : 1 ≤ Φ.clauses.length) (j : Fin Φ.clauses.length)
    (v : MDimGadgetVert Φ.numVars Φ.clauses.length)
    (hv4 : v ≠ .inr (j, 4)) (hv1 : v ≠ .inr (j, 1)) :
    2 ≤ (mdimSATGraph Φ).dist (.inr (j, 4)) v := by
  have hconn := connected_mdimSATGraph hm
  have hlb := le_dist_of_lipschitz (f := fC5 Φ j) (by simp [fC5])
    (fun h ↦ fC5_lip Φ j h) (hconn (.inr (j, 4)) v)
  rcases v with ⟨i, r⟩ | ⟨k, s⟩
  · simp only [fC5] at hlb
    fin_cases r <;> (split_ifs at hlb <;> simp [xDist0, xDist1] at hlb ⊢ <;> omega)
  · simp only [fC5] at hlb
    by_cases hkj : k = j
    · subst hkj
      simp only [↓reduceIte] at hlb
      fin_cases s
      · simpa using hlb
      · exact (hv1 rfl).elim
      · simp at hlb ⊢; omega
      · simpa using hlb
      · exact (hv4 rfl).elim
      · simp at hlb ⊢; omega
    · simp only [hkj, ↓reduceIte] at hlb
      fin_cases s <;> (simp [yDist1] at hlb ⊢; omega)

private lemma dist_c5_exact_var_of_occurs {Φ : Computability.ThreeSATInstance}
    (hm : 1 ≤ Φ.clauses.length) (hcons : mdimClauseConsistent Φ)
    {j : Fin Φ.clauses.length} {i : Fin Φ.numVars}
    (hocc : mdimClauseHasLit Φ j i true = true ∨ mdimClauseHasLit Φ j i false = true)
    (r : Fin 6) :
    (mdimSATGraph Φ).dist (.inr (j, 4)) (.inl (i, r)) =
      if mdimClauseHasLit Φ j i true = true then vec6 3 2 5 4 4 3 r
      else vec6 2 3 4 5 3 4 r := by
  have hconn := connected_mdimSATGraph hm
  have hlb := le_dist_of_lipschitz (f := fC5 Φ j) (by simp [fC5])
    (fun h ↦ fC5_lip Φ j h) (hconn (.inr (j, 4)) (.inl (i, r)))
  have h41 : (mdimSATGraph Φ).Adj (.inr (j, 4)) (.inr (j, 1)) := by simp [mdimYAdj_def]
  have h10 : (mdimSATGraph Φ).Adj (.inr (j, 1)) (.inr (j, 0)) := by simp [mdimYAdj_def]
  have hx04 : (mdimSATGraph Φ).Adj (.inl (i, 0)) (.inl (i, 4)) := by simp [mdimXAdj_def]
  have hx42 : (mdimSATGraph Φ).Adj (.inl (i, 4)) (.inl (i, 2)) := by simp [mdimXAdj_def]
  have hx15 : (mdimSATGraph Φ).Adj (.inl (i, 1)) (.inl (i, 5)) := by simp [mdimXAdj_def]
  have hx53 : (mdimSATGraph Φ).Adj (.inl (i, 5)) (.inl (i, 3)) := by simp [mdimXAdj_def]
  rcases hocc with hp | hn
  · have hn_f : mdimClauseHasLit Φ j i false = false :=
      Bool.eq_false_iff.mpr fun h ↦ (mdimClauseConsistent_def Φ ▸ hcons) j i ⟨hp, h⟩
    simp only [fC5, hp, hn_f] at hlb ⊢
    have hcT : (mdimSATGraph Φ).Adj (.inr (j, 0)) (.inl (i, 0)) := by
      simp [mdimCrossAdj_def, hp]
    have hcF : (mdimSATGraph Φ).Adj (.inr (j, 1)) (.inl (i, 1)) := by
      simp [mdimCrossAdj_def, hp]
    apply le_antisymm _ (by fin_cases r <;> simp [xDist0, xDist1] at hlb ⊢ <;> omega)
    fin_cases r
    · exact (mdimSATGraph Φ).dist_le (Walk.cons h41 (Walk.cons h10 (Walk.cons hcT Walk.nil)))
    · exact (mdimSATGraph Φ).dist_le (Walk.cons h41 (Walk.cons hcF Walk.nil))
    · exact (mdimSATGraph Φ).dist_le
        (Walk.cons h41 (Walk.cons h10 (Walk.cons hcT (Walk.cons hx04 (Walk.cons hx42 Walk.nil)))))
    · exact (mdimSATGraph Φ).dist_le
        (Walk.cons h41 (Walk.cons hcF (Walk.cons hx15 (Walk.cons hx53 Walk.nil))))
    · exact (mdimSATGraph Φ).dist_le
        (Walk.cons h41 (Walk.cons h10 (Walk.cons hcT (Walk.cons hx04 Walk.nil))))
    · exact (mdimSATGraph Φ).dist_le
        (Walk.cons h41 (Walk.cons hcF (Walk.cons hx15 Walk.nil)))
  · have hp_f : mdimClauseHasLit Φ j i true = false :=
      Bool.eq_false_iff.mpr fun h ↦ (mdimClauseConsistent_def Φ ▸ hcons) j i ⟨h, hn⟩
    simp only [fC5, hp_f, hn] at hlb ⊢
    have hcT : (mdimSATGraph Φ).Adj (.inr (j, 1)) (.inl (i, 0)) := by
      simp [mdimCrossAdj_def, hn]
    have hcF : (mdimSATGraph Φ).Adj (.inr (j, 0)) (.inl (i, 1)) := by
      simp [mdimCrossAdj_def, hn]
    apply le_antisymm _ (by fin_cases r <;> simp [xDist0, xDist1] at hlb ⊢ <;> omega)
    fin_cases r
    · exact (mdimSATGraph Φ).dist_le (Walk.cons h41 (Walk.cons hcT Walk.nil))
    · exact (mdimSATGraph Φ).dist_le (Walk.cons h41 (Walk.cons h10 (Walk.cons hcF Walk.nil)))
    · exact (mdimSATGraph Φ).dist_le
        (Walk.cons h41 (Walk.cons hcT (Walk.cons hx04 (Walk.cons hx42 Walk.nil))))
    · exact (mdimSATGraph Φ).dist_le
        (Walk.cons h41 (Walk.cons h10 (Walk.cons hcF (Walk.cons hx15 (Walk.cons hx53 Walk.nil)))))
    · exact (mdimSATGraph Φ).dist_le
        (Walk.cons h41 (Walk.cons hcT (Walk.cons hx04 Walk.nil)))
    · exact (mdimSATGraph Φ).dist_le
        (Walk.cons h41 (Walk.cons h10 (Walk.cons hcF (Walk.cons hx15 Walk.nil))))

private def fC6Fine (Φ : Computability.ThreeSATInstance) (j : Fin Φ.clauses.length) :
    MDimGadgetVert Φ.numVars Φ.clauses.length → ℕ
  | .inr (k, s) => if k = j then vec6 2 3 1 2 4 0 s else 4
  | .inl (i, r) =>
      if mdimClauseHasLit Φ j i true then vec6 3 4 5 6 4 5 r
      else if mdimClauseHasLit Φ j i false then vec6 4 3 6 5 5 4 r
      else 4

private lemma fC6Fine_lip {Φ : Computability.ThreeSATInstance} (hcons : mdimClauseConsistent Φ)
    (j : Fin Φ.clauses.length) {u v : MDimGadgetVert Φ.numVars Φ.clauses.length}
    (hadj : (mdimSATGraph Φ).Adj u v) : fC6Fine Φ j v ≤ fC6Fine Φ j u + 1 := by
  rcases u with ⟨i₁, r₁⟩ | ⟨k₁, s₁⟩ <;> rcases v with ⟨i₂, r₂⟩ | ⟨k₂, s₂⟩
  · rw [mdimSATGraph_adj_inl] at hadj
    rcases hadj with ⟨rfl, hx⟩
    simp only [fC6Fine]
    split_ifs <;> (fin_cases r₁ <;> fin_cases r₂ <;> simp [mdimXAdj_def] at hx ⊢)
  · rw [mdimSATGraph_adj_inl_inr, mdimCrossAdj_def] at hadj
    simp only [fC6Fine]
    have hnc := (mdimClauseConsistent_def Φ ▸ hcons) j i₁
    by_cases hk : k₂ = j
    · subst hk
      fin_cases r₁ <;> fin_cases s₂ <;>
        cases hp : mdimClauseHasLit Φ k₂ i₁ true <;>
        cases hn : mdimClauseHasLit Φ k₂ i₁ false <;>
        simp [hp, hn] at hnc hadj ⊢
    · simp only [hk, ↓reduceIte]
      fin_cases r₁ <;> fin_cases s₂ <;>
        cases hp : mdimClauseHasLit Φ k₂ i₁ true <;>
        cases hn : mdimClauseHasLit Φ k₂ i₁ false <;>
        simp [hp, hn] at hadj ⊢ <;> split_ifs <;> omega
  · rw [mdimSATGraph_adj_inr_inl, mdimCrossAdj_def] at hadj
    simp only [fC6Fine]
    have hnc := (mdimClauseConsistent_def Φ ▸ hcons) j i₂
    by_cases hk : k₁ = j
    · subst hk
      fin_cases r₂ <;> fin_cases s₁ <;>
        cases hp : mdimClauseHasLit Φ k₁ i₂ true <;>
        cases hn : mdimClauseHasLit Φ k₁ i₂ false <;>
        simp [hp, hn] at hnc hadj ⊢
    · simp only [hk, ↓reduceIte]
      fin_cases r₂ <;> fin_cases s₁ <;>
        cases hp : mdimClauseHasLit Φ k₁ i₂ true <;>
        cases hn : mdimClauseHasLit Φ k₁ i₂ false <;>
        simp [hp, hn] at hadj ⊢ <;> split_ifs <;> omega
  · simp only [fC6Fine]
    by_cases hk12 : k₁ = k₂
    · subst hk12
      rw [mdimSATGraph_adj_inr_same] at hadj
      split_ifs <;> (fin_cases s₁ <;> fin_cases s₂ <;> simp [mdimYAdj_def] at hadj ⊢)
    · rw [mdimSATGraph_adj_inr_ne Φ hk12] at hadj
      rcases hadj with ⟨rfl, rfl⟩
      split_ifs <;> simp

private lemma dist_c6_exact_clause {Φ : Computability.ThreeSATInstance}
    (hm : 1 ≤ Φ.clauses.length) (j : Fin Φ.clauses.length) (s : Fin 6) :
    (mdimSATGraph Φ).dist (.inr (j, 5)) (.inr (j, s)) = vec6 2 3 1 2 4 0 s := by
  have hconn := connected_mdimSATGraph hm
  have hlb := le_dist_of_lipschitz (f := fC6Coarse _ _ j) (by simp [fC6Coarse])
    (fun h ↦ fC6Coarse_lip Φ j h) (hconn (.inr (j, 5)) (.inr (j, s)))
  simp only [fC6Coarse, ↓reduceIte] at hlb
  have h52 : (mdimSATGraph Φ).Adj (.inr (j, 5)) (.inr (j, 2)) := by simp [mdimYAdj_def]
  have h20 : (mdimSATGraph Φ).Adj (.inr (j, 2)) (.inr (j, 0)) := by simp [mdimYAdj_def]
  have h23 : (mdimSATGraph Φ).Adj (.inr (j, 2)) (.inr (j, 3)) := by simp [mdimYAdj_def]
  have h01 : (mdimSATGraph Φ).Adj (.inr (j, 0)) (.inr (j, 1)) := by simp [mdimYAdj_def]
  have h14 : (mdimSATGraph Φ).Adj (.inr (j, 1)) (.inr (j, 4)) := by simp [mdimYAdj_def]
  apply le_antisymm _ hlb
  fin_cases s
  · exact (mdimSATGraph Φ).dist_le (Walk.cons h52 (Walk.cons h20 Walk.nil))
  · exact (mdimSATGraph Φ).dist_le (Walk.cons h52 (Walk.cons h20 (Walk.cons h01 Walk.nil)))
  · exact (mdimSATGraph Φ).dist_le (Walk.cons h52 Walk.nil)
  · exact (mdimSATGraph Φ).dist_le (Walk.cons h52 (Walk.cons h23 Walk.nil))
  · exact (mdimSATGraph Φ).dist_le
      (Walk.cons h52 (Walk.cons h20 (Walk.cons h01 (Walk.cons h14 Walk.nil))))
  · simp

private lemma dist_c6_exact_var_of_occurs {Φ : Computability.ThreeSATInstance}
    (hm : 1 ≤ Φ.clauses.length) (hcons : mdimClauseConsistent Φ)
    {j : Fin Φ.clauses.length} {i : Fin Φ.numVars}
    (hocc : mdimClauseHasLit Φ j i true = true ∨ mdimClauseHasLit Φ j i false = true)
    (r : Fin 6) :
    (mdimSATGraph Φ).dist (.inr (j, 5)) (.inl (i, r)) =
      if mdimClauseHasLit Φ j i true = true then vec6 3 4 5 6 4 5 r
      else vec6 4 3 6 5 5 4 r := by
  have hconn := connected_mdimSATGraph hm
  have hlb := le_dist_of_lipschitz (f := fC6Fine Φ j) (by simp [fC6Fine])
    (fun h ↦ fC6Fine_lip hcons j h) (hconn (.inr (j, 5)) (.inl (i, r)))
  have h52 : (mdimSATGraph Φ).Adj (.inr (j, 5)) (.inr (j, 2)) := by simp [mdimYAdj_def]
  have h20 : (mdimSATGraph Φ).Adj (.inr (j, 2)) (.inr (j, 0)) := by simp [mdimYAdj_def]
  have h01 : (mdimSATGraph Φ).Adj (.inr (j, 0)) (.inr (j, 1)) := by simp [mdimYAdj_def]
  have hx04 : (mdimSATGraph Φ).Adj (.inl (i, 0)) (.inl (i, 4)) := by simp [mdimXAdj_def]
  have hx42 : (mdimSATGraph Φ).Adj (.inl (i, 4)) (.inl (i, 2)) := by simp [mdimXAdj_def]
  have hx45 : (mdimSATGraph Φ).Adj (.inl (i, 4)) (.inl (i, 5)) := by simp [mdimXAdj_def]
  have hx15 : (mdimSATGraph Φ).Adj (.inl (i, 1)) (.inl (i, 5)) := by simp [mdimXAdj_def]
  have hx53 : (mdimSATGraph Φ).Adj (.inl (i, 5)) (.inl (i, 3)) := by simp [mdimXAdj_def]
  rcases hocc with hp | hn
  · simp only [fC6Fine, hp, ↓reduceIte] at hlb ⊢
    have hcT : (mdimSATGraph Φ).Adj (.inr (j, 0)) (.inl (i, 0)) := by
      simp [mdimCrossAdj_def, hp]
    have hcF : (mdimSATGraph Φ).Adj (.inr (j, 1)) (.inl (i, 1)) := by
      simp [mdimCrossAdj_def, hp]
    apply le_antisymm _ hlb
    fin_cases r
    · exact (mdimSATGraph Φ).dist_le (Walk.cons h52 (Walk.cons h20 (Walk.cons hcT Walk.nil)))
    · exact (mdimSATGraph Φ).dist_le
        (Walk.cons h52 (Walk.cons h20 (Walk.cons h01 (Walk.cons hcF Walk.nil))))
    · exact (mdimSATGraph Φ).dist_le
        (Walk.cons h52 (Walk.cons h20 (Walk.cons hcT (Walk.cons hx04 (Walk.cons hx42 Walk.nil)))))
    · exact (mdimSATGraph Φ).dist_le
        (Walk.cons h52 (Walk.cons h20 (Walk.cons h01
          (Walk.cons hcF (Walk.cons hx15 (Walk.cons hx53 Walk.nil))))))
    · exact (mdimSATGraph Φ).dist_le
        (Walk.cons h52 (Walk.cons h20 (Walk.cons hcT (Walk.cons hx04 Walk.nil))))
    · exact (mdimSATGraph Φ).dist_le
        (Walk.cons h52 (Walk.cons h20 (Walk.cons hcT (Walk.cons hx04 (Walk.cons hx45 Walk.nil)))))
  · have hp_f : mdimClauseHasLit Φ j i true = false :=
      Bool.eq_false_iff.mpr fun h ↦ (mdimClauseConsistent_def Φ ▸ hcons) j i ⟨h, hn⟩
    simp only [fC6Fine, hp_f, hn] at hlb ⊢
    have hcT : (mdimSATGraph Φ).Adj (.inr (j, 1)) (.inl (i, 0)) := by
      simp [mdimCrossAdj_def, hn]
    have hcF : (mdimSATGraph Φ).Adj (.inr (j, 0)) (.inl (i, 1)) := by
      simp [mdimCrossAdj_def, hn]
    apply le_antisymm _ hlb
    fin_cases r
    · exact (mdimSATGraph Φ).dist_le
        (Walk.cons h52 (Walk.cons h20 (Walk.cons h01 (Walk.cons hcT Walk.nil))))
    · exact (mdimSATGraph Φ).dist_le (Walk.cons h52 (Walk.cons h20 (Walk.cons hcF Walk.nil)))
    · exact (mdimSATGraph Φ).dist_le
        (Walk.cons h52 (Walk.cons h20 (Walk.cons h01
          (Walk.cons hcT (Walk.cons hx04 (Walk.cons hx42 Walk.nil))))))
    · exact (mdimSATGraph Φ).dist_le
        (Walk.cons h52 (Walk.cons h20 (Walk.cons hcF (Walk.cons hx15 (Walk.cons hx53 Walk.nil)))))
    · exact (mdimSATGraph Φ).dist_le
        (Walk.cons h52 (Walk.cons h20 (Walk.cons h01 (Walk.cons hcT (Walk.cons hx04 Walk.nil)))))
    · exact (mdimSATGraph Φ).dist_le
        (Walk.cons h52 (Walk.cons h20 (Walk.cons hcF (Walk.cons hx15 Walk.nil))))

private def fVarDist (Φ : Computability.ThreeSATInstance) (i : Fin Φ.numVars) (pol : Bool) :
    MDimGadgetVert Φ.numVars Φ.clauses.length → ℕ
  | .inl (k, r) =>
      if k = i then (if pol then vec6 2 3 0 1 1 2 r else vec6 3 2 1 0 2 1 r) else 4
  | .inr (j, s) =>
      let dc1 :=
        if pol then (if mdimClauseHasLit Φ j i true then 3 else 4)
        else (if mdimClauseHasLit Φ j i false then 3 else
              if mdimClauseHasLit Φ j i true then 4 else 5)
      let dc2 :=
        if pol then (if mdimClauseHasLit Φ j i true then 4 else 3)
        else (if mdimClauseHasLit Φ j i true then 3 else 4)
      min (dc1 + yDist0 s) (dc2 + yDist1 s)

private lemma fVarDist_lip {Φ : Computability.ThreeSATInstance} (hcons : mdimClauseConsistent Φ)
    (i : Fin Φ.numVars) (pol : Bool) {u v : MDimGadgetVert Φ.numVars Φ.clauses.length}
    (hadj : (mdimSATGraph Φ).Adj u v) : fVarDist Φ i pol v ≤ fVarDist Φ i pol u + 1 := by
  rcases u with ⟨k₁, r₁⟩ | ⟨j₁, s₁⟩ <;> rcases v with ⟨k₂, r₂⟩ | ⟨j₂, s₂⟩
  · rw [mdimSATGraph_adj_inl] at hadj
    rcases hadj with ⟨rfl, hx⟩
    simp only [fVarDist]
    split_ifs <;> (fin_cases r₁ <;> fin_cases r₂ <;> simp [mdimXAdj_def] at hx ⊢)
  · rw [mdimSATGraph_adj_inl_inr, mdimCrossAdj_def] at hadj
    simp only [fVarDist]
    have hnc := (mdimClauseConsistent_def Φ ▸ hcons) j₂ i
    by_cases hki : k₁ = i
    · subst hki
      fin_cases r₁ <;> fin_cases s₂ <;> cases pol <;>
        cases hp : mdimClauseHasLit Φ j₂ k₁ true <;>
        cases hn : mdimClauseHasLit Φ j₂ k₁ false <;>
        simp [hp, hn, yDist0, yDist1] at hnc hadj ⊢
    · simp only [hki, ↓reduceIte]
      fin_cases r₁ <;> fin_cases s₂ <;> cases pol <;>
        cases hp' : mdimClauseHasLit Φ j₂ k₁ true <;>
        cases hn' : mdimClauseHasLit Φ j₂ k₁ false <;>
        simp [hp', hn', yDist0, yDist1] at hadj ⊢ <;> split_ifs <;> omega
  · rw [mdimSATGraph_adj_inr_inl, mdimCrossAdj_def] at hadj
    simp only [fVarDist]
    have hnc := (mdimClauseConsistent_def Φ ▸ hcons) j₁ i
    by_cases hki : k₂ = i
    · subst hki
      fin_cases r₂ <;> fin_cases s₁ <;> cases pol <;>
        cases hp : mdimClauseHasLit Φ j₁ k₂ true <;>
        cases hn : mdimClauseHasLit Φ j₁ k₂ false <;>
        simp [hp, hn, yDist0, yDist1] at hnc hadj ⊢
    · simp only [hki, ↓reduceIte]
      fin_cases r₂ <;> fin_cases s₁ <;> cases pol <;>
        cases hp' : mdimClauseHasLit Φ j₁ k₂ true <;>
        cases hn' : mdimClauseHasLit Φ j₁ k₂ false <;>
        simp [hp', hn', yDist0, yDist1] at hadj ⊢ <;> split_ifs <;> omega
  · simp only [fVarDist]
    by_cases hj12 : j₁ = j₂
    · subst hj12
      rw [mdimSATGraph_adj_inr_same] at hadj
      exact yDist_portal_lip (by cases pol <;> split_ifs <;> omega) hadj
    · rw [mdimSATGraph_adj_inr_ne Φ hj12] at hadj
      rcases hadj with ⟨rfl, rfl⟩
      cases pol <;> (dsimp; split_ifs <;> simp [yDist0, yDist1])

private lemma dist_var_exact_self_and_other {Φ : Computability.ThreeSATInstance}
    (hm : 1 ≤ Φ.clauses.length) (hcons : mdimClauseConsistent Φ)
    (i : Fin Φ.numVars) (pol : Bool) :
    (∀ r : Fin 6,
      (mdimSATGraph Φ).dist (.inl (i, if pol then 2 else 3)) (.inl (i, r)) =
        if pol then vec6 2 3 0 1 1 2 r else vec6 3 2 1 0 2 1 r) ∧
    (∀ (k : Fin Φ.numVars), k ≠ i → ∀ r : Fin 6,
      4 ≤ (mdimSATGraph Φ).dist (.inl (i, if pol then 2 else 3)) (.inl (k, r))) := by
  have hconn := connected_mdimSATGraph hm
  have h0 : fVarDist Φ i pol (.inl (i, if pol then 2 else 3)) = 0 := by
    cases pol <;> simp [fVarDist]
  refine ⟨fun r ↦ ?_, fun k hki r ↦ ?_⟩
  · have hlb := le_dist_of_lipschitz (f := fVarDist Φ i pol) h0
      (fun h ↦ fVarDist_lip hcons i pol h) (hconn (.inl (i, if pol then 2 else 3)) (.inl (i, r)))
    simp only [fVarDist, ↓reduceIte] at hlb
    apply le_antisymm _ hlb
    have h23 : (mdimSATGraph Φ).Adj (.inl (i, 2)) (.inl (i, 3)) := by simp [mdimXAdj_def]
    have h24 : (mdimSATGraph Φ).Adj (.inl (i, 2)) (.inl (i, 4)) := by simp [mdimXAdj_def]
    have h40 : (mdimSATGraph Φ).Adj (.inl (i, 4)) (.inl (i, 0)) := by simp [mdimXAdj_def]
    have h35 : (mdimSATGraph Φ).Adj (.inl (i, 3)) (.inl (i, 5)) := by simp [mdimXAdj_def]
    have h51 : (mdimSATGraph Φ).Adj (.inl (i, 5)) (.inl (i, 1)) := by simp [mdimXAdj_def]
    cases pol <;> fin_cases r
    · exact (mdimSATGraph Φ).dist_le (Walk.cons h23.symm (Walk.cons h24 (Walk.cons h40 Walk.nil)))
    · exact (mdimSATGraph Φ).dist_le (Walk.cons h35 (Walk.cons h51 Walk.nil))
    · exact (mdimSATGraph Φ).dist_le (Walk.cons h23.symm Walk.nil)
    · simp
    · exact (mdimSATGraph Φ).dist_le (Walk.cons h23.symm (Walk.cons h24 Walk.nil))
    · exact (mdimSATGraph Φ).dist_le (Walk.cons h35 Walk.nil)
    · exact (mdimSATGraph Φ).dist_le (Walk.cons h24 (Walk.cons h40 Walk.nil))
    · exact (mdimSATGraph Φ).dist_le (Walk.cons h23 (Walk.cons h35 (Walk.cons h51 Walk.nil)))
    · simp
    · exact (mdimSATGraph Φ).dist_le (Walk.cons h23 Walk.nil)
    · exact (mdimSATGraph Φ).dist_le (Walk.cons h24 Walk.nil)
    · exact (mdimSATGraph Φ).dist_le (Walk.cons h23 (Walk.cons h35 Walk.nil))
  · have hlb := le_dist_of_lipschitz (f := fVarDist Φ i pol) h0
      (fun h ↦ fVarDist_lip hcons i pol h) (hconn (.inl (i, if pol then 2 else 3)) (.inl (k, r)))
    simpa [fVarDist, hki] using hlb

private lemma dist_var_exact_portals {Φ : Computability.ThreeSATInstance}
    (hm : 1 ≤ Φ.clauses.length) (hcons : mdimClauseConsistent Φ)
    (i : Fin Φ.numVars) (pol : Bool) (j : Fin Φ.clauses.length) :
    (mdimSATGraph Φ).dist (.inl (i, if pol then 2 else 3)) (.inr (j, 0)) =
      (if pol then (if mdimClauseHasLit Φ j i true then 3 else 4)
       else (if mdimClauseHasLit Φ j i false then 3 else
             if mdimClauseHasLit Φ j i true then 4 else 5)) ∧
    (mdimSATGraph Φ).dist (.inl (i, if pol then 2 else 3)) (.inr (j, 1)) =
      (if pol then (if mdimClauseHasLit Φ j i true then 4 else 3)
       else (if mdimClauseHasLit Φ j i true then 3 else 4)) := by
  have hconn := connected_mdimSATGraph hm
  have h0 : fVarDist Φ i pol (.inl (i, if pol then 2 else 3)) = 0 := by
    cases pol <;> simp [fVarDist]
  have hlb0 := le_dist_of_lipschitz (f := fVarDist Φ i pol) h0
    (fun h ↦ fVarDist_lip hcons i pol h) (hconn (.inl (i, if pol then 2 else 3)) (.inr (j, 0)))
  have hlb1 := le_dist_of_lipschitz (f := fVarDist Φ i pol) h0
    (fun h ↦ fVarDist_lip hcons i pol h) (hconn (.inl (i, if pol then 2 else 3)) (.inr (j, 1)))
  have hnc := (mdimClauseConsistent_def Φ ▸ hcons) j i
  have h23 : (mdimSATGraph Φ).Adj (.inl (i, 2)) (.inl (i, 3)) := by simp [mdimXAdj_def]
  have h24 : (mdimSATGraph Φ).Adj (.inl (i, 2)) (.inl (i, 4)) := by simp [mdimXAdj_def]
  have h40 : (mdimSATGraph Φ).Adj (.inl (i, 4)) (.inl (i, 0)) := by simp [mdimXAdj_def]
  have h35 : (mdimSATGraph Φ).Adj (.inl (i, 3)) (.inl (i, 5)) := by simp [mdimXAdj_def]
  have h51 : (mdimSATGraph Φ).Adj (.inl (i, 5)) (.inl (i, 1)) := by simp [mdimXAdj_def]
  have hy01 : (mdimSATGraph Φ).Adj (.inr (j, 0)) (.inr (j, 1)) := by simp [mdimYAdj_def]
  cases pol <;>
    cases hp : mdimClauseHasLit Φ j i true <;>
    cases hn : mdimClauseHasLit Φ j i false
  · -- pol = false, hp = false, hn = false
    simp [fVarDist, hp, hn, yDist0, yDist1] at hlb0 hlb1
    have hc : (mdimSATGraph Φ).Adj (.inl (i, 0)) (.inr (j, 1)) := by
      simp [mdimCrossAdj_def, hp, hn]
    have ub1 := (mdimSATGraph Φ).dist_le
      (Walk.cons h23.symm (Walk.cons h24 (Walk.cons h40 (Walk.cons hc Walk.nil))))
    have ub0 := (mdimSATGraph Φ).dist_le
      (Walk.cons h23.symm (Walk.cons h24 (Walk.cons h40
        (Walk.cons hc (Walk.cons hy01.symm Walk.nil)))))
    dsimp at hlb0 hlb1 ub0 ub1 ⊢; exact ⟨by omega, by omega⟩
  · -- pol = false, hp = false, hn = true
    simp [fVarDist, hp, hn, yDist0, yDist1] at hlb0 hlb1
    have hc : (mdimSATGraph Φ).Adj (.inl (i, 1)) (.inr (j, 0)) := by
      simp [mdimCrossAdj_def, hn]
    have ub0 := (mdimSATGraph Φ).dist_le (Walk.cons h35 (Walk.cons h51 (Walk.cons hc Walk.nil)))
    have ub1 := (mdimSATGraph Φ).dist_le
      (Walk.cons h35 (Walk.cons h51 (Walk.cons hc (Walk.cons hy01 Walk.nil))))
    dsimp at hlb0 hlb1 ub0 ub1 ⊢; exact ⟨by omega, by omega⟩
  · -- pol = false, hp = true, hn = false
    simp [fVarDist, hp, hn, yDist0, yDist1] at hlb0 hlb1
    have hc : (mdimSATGraph Φ).Adj (.inl (i, 1)) (.inr (j, 1)) := by
      simp [mdimCrossAdj_def, hp]
    have ub1 := (mdimSATGraph Φ).dist_le (Walk.cons h35 (Walk.cons h51 (Walk.cons hc Walk.nil)))
    have ub0 := (mdimSATGraph Φ).dist_le
      (Walk.cons h35 (Walk.cons h51 (Walk.cons hc (Walk.cons hy01.symm Walk.nil))))
    dsimp at hlb0 hlb1 ub0 ub1 ⊢; exact ⟨by omega, by omega⟩
  · exact (hnc ⟨hp, hn⟩).elim
  · -- pol = true, hp = false, hn = false
    simp [fVarDist, hp, yDist0, yDist1] at hlb0 hlb1
    have hc : (mdimSATGraph Φ).Adj (.inl (i, 0)) (.inr (j, 1)) := by
      simp [mdimCrossAdj_def, hp, hn]
    have ub1 := (mdimSATGraph Φ).dist_le (Walk.cons h24 (Walk.cons h40 (Walk.cons hc Walk.nil)))
    have ub0 := (mdimSATGraph Φ).dist_le
      (Walk.cons h24 (Walk.cons h40 (Walk.cons hc (Walk.cons hy01.symm Walk.nil))))
    dsimp at hlb0 hlb1 ub0 ub1 ⊢; exact ⟨by omega, by omega⟩
  · -- pol = true, hp = false, hn = true
    simp [fVarDist, hp, yDist0, yDist1] at hlb0 hlb1
    have hc : (mdimSATGraph Φ).Adj (.inl (i, 0)) (.inr (j, 1)) := by
      simp [mdimCrossAdj_def, hn]
    have ub1 := (mdimSATGraph Φ).dist_le (Walk.cons h24 (Walk.cons h40 (Walk.cons hc Walk.nil)))
    have ub0 := (mdimSATGraph Φ).dist_le
      (Walk.cons h24 (Walk.cons h40 (Walk.cons hc (Walk.cons hy01.symm Walk.nil))))
    dsimp at hlb0 hlb1 ub0 ub1 ⊢; exact ⟨by omega, by omega⟩
  · -- pol = true, hp = true, hn = false
    simp [fVarDist, hp, yDist0, yDist1] at hlb0 hlb1
    have hc : (mdimSATGraph Φ).Adj (.inl (i, 0)) (.inr (j, 0)) := by
      simp [mdimCrossAdj_def, hp]
    have ub0 := (mdimSATGraph Φ).dist_le (Walk.cons h24 (Walk.cons h40 (Walk.cons hc Walk.nil)))
    have ub1 := (mdimSATGraph Φ).dist_le
      (Walk.cons h24 (Walk.cons h40 (Walk.cons hc (Walk.cons hy01 Walk.nil))))
    dsimp at hlb0 hlb1 ub0 ub1 ⊢; exact ⟨by omega, by omega⟩
  · exact (hnc ⟨hp, hn⟩).elim

private lemma dist_var_satisfying_clause {Φ : Computability.ThreeSATInstance}
    (hm : 1 ≤ Φ.clauses.length) (hcons : mdimClauseConsistent Φ)
    {i : Fin Φ.numVars} {pol : Bool} {j : Fin Φ.clauses.length}
    (hsat : mdimClauseHasLit Φ j i pol = true) (s : Fin 6) :
    (mdimSATGraph Φ).dist (.inl (i, if pol then 2 else 3)) (.inr (j, s)) =
      vec6 3 4 4 5 5 5 s := by
  have hconn := connected_mdimSATGraph hm
  let u₀ : MDimGadgetVert Φ.numVars Φ.clauses.length := .inl (i, if pol then 2 else 3)
  have h0 : fVarDist Φ i pol u₀ = 0 := by cases pol <;> simp [u₀, fVarDist]
  obtain ⟨hd0, hd1⟩ := dist_var_exact_portals hm hcons i pol j
  have hlb := le_dist_of_lipschitz (f := fVarDist Φ i pol) h0
    (fun h ↦ fVarDist_lip hcons i pol h) (hconn u₀ (.inr (j, s)))
  have hy02 : (mdimSATGraph Φ).Adj (.inr (j, 0)) (.inr (j, 2)) := by simp [mdimYAdj_def]
  have hy13 : (mdimSATGraph Φ).Adj (.inr (j, 1)) (.inr (j, 3)) := by simp [mdimYAdj_def]
  have hy14 : (mdimSATGraph Φ).Adj (.inr (j, 1)) (.inr (j, 4)) := by simp [mdimYAdj_def]
  have hy25 : (mdimSATGraph Φ).Adj (.inr (j, 2)) (.inr (j, 5)) := by simp [mdimYAdj_def]
  have hub2 : (mdimSATGraph Φ).dist u₀ (.inr (j, 2)) ≤
      (mdimSATGraph Φ).dist u₀ (.inr (j, 0)) + 1 := by
    simpa [dist_eq_one_iff_adj.mpr hy02] using
      hconn.dist_triangle (u := u₀) (v := .inr (j, 0)) (w := .inr (j, 2))
  have hub3 : (mdimSATGraph Φ).dist u₀ (.inr (j, 3)) ≤
      (mdimSATGraph Φ).dist u₀ (.inr (j, 1)) + 1 := by
    simpa [dist_eq_one_iff_adj.mpr hy13] using
      hconn.dist_triangle (u := u₀) (v := .inr (j, 1)) (w := .inr (j, 3))
  have hub4 : (mdimSATGraph Φ).dist u₀ (.inr (j, 4)) ≤
      (mdimSATGraph Φ).dist u₀ (.inr (j, 1)) + 1 := by
    simpa [dist_eq_one_iff_adj.mpr hy14] using
      hconn.dist_triangle (u := u₀) (v := .inr (j, 1)) (w := .inr (j, 4))
  have hub5 : (mdimSATGraph Φ).dist u₀ (.inr (j, 5)) ≤
      (mdimSATGraph Φ).dist u₀ (.inr (j, 2)) + 1 := by
    simpa [dist_eq_one_iff_adj.mpr hy25] using
      hconn.dist_triangle (u := u₀) (v := .inr (j, 2)) (w := .inr (j, 5))
  have hnc := (mdimClauseConsistent_def Φ ▸ hcons) j i
  have hd01 : (mdimSATGraph Φ).dist u₀ (.inr (j, 0)) = 3 ∧
      (mdimSATGraph Φ).dist u₀ (.inr (j, 1)) = 4 := by
    dsimp only [u₀]
    cases pol
    · have hp_f : mdimClauseHasLit Φ j i true = false :=
        Bool.eq_false_iff.mpr fun h ↦ hnc ⟨h, hsat⟩
      simp only [hsat, hp_f, ↓reduceIte, Bool.false_eq_true] at hd0 hd1
      exact ⟨hd0, hd1⟩
    · simp only [hsat, ↓reduceIte] at hd0 hd1
      exact ⟨hd0, hd1⟩
  have hlb_val : vec6 3 4 4 5 5 5 s ≤ (mdimSATGraph Φ).dist u₀ (.inr (j, s)) := by
    refine le_trans ?_ hlb
    cases pol
    · have hp_f : mdimClauseHasLit Φ j i true = false :=
        Bool.eq_false_iff.mpr fun h ↦ hnc ⟨h, hsat⟩
      fin_cases s <;> simp [fVarDist, hsat, hp_f, yDist0, yDist1]
    · fin_cases s <;> simp [fVarDist, hsat, yDist0, yDist1]
  change (mdimSATGraph Φ).dist u₀ (.inr (j, s)) = vec6 3 4 4 5 5 5 s
  fin_cases s <;> simp at hlb_val ⊢ <;> omega

private lemma classify_elem {Φ : Computability.ThreeSATInstance}
    (z : MDimGadgetVert Φ.numVars Φ.clauses.length ⊕ (mdimSATGraph Φ).edgeSet) :
    (∃ j₁ j₂ : Fin Φ.clauses.length, j₁ ≠ j₂ ∧
      ∃ h, z = .inr ⟨s(.inr (j₁, 1), .inr (j₂, 1)), h⟩) ∨
    (∃ (i : Fin Φ.numVars) (r : Fin 6) (j : Fin Φ.clauses.length) (s : Fin 6) (h : _),
      mdimCrossAdj Φ i r j s = true ∧ z = .inr ⟨s(.inl (i, r), .inr (j, s)), h⟩) ∨
    (∃ i : Fin Φ.numVars,
      (∃ r : Fin 6, z = .inl (.inl (i, r))) ∨
      (∃ r₁ r₂ : Fin 6, mdimXAdj r₁ r₂ = true ∧
        ∃ h, z = .inr ⟨s(.inl (i, r₁), .inl (i, r₂)), h⟩)) ∨
    (∃ j : Fin Φ.clauses.length,
      (∃ s : Fin 6, z = .inl (.inr (j, s))) ∨
      (∃ s₁ s₂ : Fin 6, mdimYAdj s₁ s₂ = true ∧
        ∃ h, z = .inr ⟨s(.inr (j, s₁), .inr (j, s₂)), h⟩)) := by
  rcases z with (⟨i, r⟩ | ⟨j, s⟩) | ⟨e, he⟩
  · exact Or.inr (Or.inr (Or.inl ⟨i, Or.inl ⟨r, rfl⟩⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨j, Or.inl ⟨s, rfl⟩⟩))
  · let Elem := MDimGadgetVert Φ.numVars Φ.clauses.length ⊕ (mdimSATGraph Φ).edgeSet
    have key : ∀ (a : Sym2 (MDimGadgetVert Φ.numVars Φ.clauses.length))
        (ha : a ∈ (mdimSATGraph Φ).edgeSet),
        (∃ j₁ j₂, j₁ ≠ j₂ ∧ ∃ h, (Sum.inr ⟨a, ha⟩ : Elem) =
          .inr ⟨s(.inr (j₁, 1), .inr (j₂, 1)), h⟩) ∨
        (∃ i r j s h, mdimCrossAdj Φ i r j s = true ∧
          (Sum.inr ⟨a, ha⟩ : Elem) = .inr ⟨s(.inl (i, r), .inr (j, s)), h⟩) ∨
        (∃ i, (∃ r, (Sum.inr ⟨a, ha⟩ : Elem) = .inl (.inl (i, r))) ∨
          (∃ r₁ r₂, mdimXAdj r₁ r₂ = true ∧
            ∃ h, (Sum.inr ⟨a, ha⟩ : Elem) = .inr ⟨s(.inl (i, r₁), .inl (i, r₂)), h⟩)) ∨
        (∃ j, (∃ s, (Sum.inr ⟨a, ha⟩ : Elem) = .inl (.inr (j, s))) ∨
          (∃ s₁ s₂, mdimYAdj s₁ s₂ = true ∧
            ∃ h, (Sum.inr ⟨a, ha⟩ : Elem) = .inr ⟨s(.inr (j, s₁), .inr (j, s₂)), h⟩)) :=
      Sym2.ind fun u v ha ↦ by
        have hadj : (mdimSATGraph Φ).Adj u v := ha
        rcases u with ⟨i₁, r₁⟩ | ⟨j₁, s₁⟩ <;> rcases v with ⟨i₂, r₂⟩ | ⟨j₂, s₂⟩
        · rw [mdimSATGraph_adj_inl] at hadj
          rcases hadj with ⟨rfl, hx⟩
          exact Or.inr (Or.inr (Or.inl ⟨i₁, Or.inr ⟨r₁, r₂, hx, ha, rfl⟩⟩))
        · exact Or.inr (Or.inl ⟨i₁, r₁, j₂, s₂, ha,
            (mdimSATGraph_adj_inl_inr _ _ _ _ _).mp hadj, rfl⟩)
        · have hadj' : (mdimSATGraph Φ).Adj (.inl (i₂, r₂)) (.inr (j₁, s₁)) := hadj.symm
          refine Or.inr (Or.inl ⟨i₂, r₂, j₁, s₁, hadj',
            (mdimSATGraph_adj_inr_inl _ _ _ _ _).mp hadj, ?_⟩)
          exact congrArg Sum.inr (Subtype.ext Sym2.eq_swap)
        · by_cases hj : j₁ = j₂
          · subst hj
            rw [mdimSATGraph_adj_inr_same] at hadj
            exact Or.inr (Or.inr (Or.inr ⟨j₁, Or.inr ⟨s₁, s₂, hadj, ha, rfl⟩⟩))
          · rw [mdimSATGraph_adj_inr_ne Φ hj] at hadj
            rcases hadj with ⟨rfl, rfl⟩
            exact Or.inl ⟨j₁, j₂, hj, ha, rfl⟩
    exact key e he

private lemma elemDist_c5_eq_one_iff {Φ : Computability.ThreeSATInstance}
    (hm : 1 ≤ Φ.clauses.length) (j : Fin Φ.clauses.length)
    (z : MDimGadgetVert Φ.numVars Φ.clauses.length ⊕ (mdimSATGraph Φ).edgeSet) :
    (mdimSATGraph Φ).elemDist (.inr (j, 4)) z = 1 ↔
      z = .inl (.inr (j, 1)) ∨
      ∃ e : (mdimSATGraph Φ).edgeSet, z = .inr e ∧
        Sum.inr (j, 1) ∈ e.1 ∧ Sum.inr (j, 4) ∉ e.1 := by
  rcases z with v | e
  · simp only [elemDist_inl, Sum.inl.injEq, reduceCtorEq, false_and, exists_false, or_false]
    refine ⟨fun h1 ↦ ?_, fun h ↦ by rw [h, dist_c5_exact_clause hm j 1]; rfl⟩
    by_contra hne1
    by_cases hne4 : v = .inr (j, 4)
    · subst hne4; simp at h1
    · have hge2 := dist_c5_ge_two_of_ne_c2_c5 hm j v hne4 hne1
      omega
  · simp only [elemDist_inr, reduceCtorEq, Sum.inr.injEq, exists_eq_left', false_or]
    have key : ∀ s : Sym2 (MDimGadgetVert Φ.numVars Φ.clauses.length),
        s ∈ (mdimSATGraph Φ).edgeSet →
        ((mdimSATGraph Φ).edgeDist (.inr (j, 4)) s = 1 ↔
          Sum.inr (j, 1) ∈ s ∧ Sum.inr (j, 4) ∉ s) :=
      Sym2.ind fun u v hs ↦ by
        rw [edgeDist_mk, Sym2.mem_iff, Sym2.mem_iff, not_or]
        have hd1 : (mdimSATGraph Φ).dist (.inr (j, 4)) (.inr (j, 1)) = 1 := by
          rw [dist_c5_exact_clause hm j 1]; rfl
        by_cases hu4 : u = .inr (j, 4)
        · subst hu4; simp
        · by_cases hv4 : v = .inr (j, 4)
          · subst hv4; simp
          · simp only [Ne.symm hu4, Ne.symm hv4, not_false_eq_true, and_self, and_true]
            by_cases hu1 : u = .inr (j, 1)
            · subst hu1
              have hv_ge : 2 ≤ (mdimSATGraph Φ).dist (.inr (j, 4)) v :=
                dist_c5_ge_two_of_ne_c2_c5 hm j v hv4
                  (fun h ↦ (mdimSATGraph Φ).ne_of_adj hs h.symm)
              simp [hd1]; omega
            · by_cases hv1 : v = .inr (j, 1)
              · subst hv1
                have hu_ge : 2 ≤ (mdimSATGraph Φ).dist (.inr (j, 4)) u :=
                  dist_c5_ge_two_of_ne_c2_c5 hm j u hu4 ((mdimSATGraph Φ).ne_of_adj hs)
                simp [hd1]; omega
              · have hu_ge := dist_c5_ge_two_of_ne_c2_c5 hm j u hu4 hu1
                have hv_ge := dist_c5_ge_two_of_ne_c2_c5 hm j v hv4 hv1
                simp [Ne.symm hu1, Ne.symm hv1]; omega
    exact key e.1 e.2

private lemma sep_corr_edge {Φ : Computability.ThreeSATInstance}
    (hm : 1 ≤ Φ.clauses.length) {τ : Fin Φ.numVars → Bool}
    {j₁ j₂ : Fin Φ.clauses.length} (hj : j₁ ≠ j₂)
    (hadj : (mdimSATGraph Φ).Adj (.inr (j₁, 1)) (.inr (j₂, 1)))
    {z : MDimGadgetVert Φ.numVars Φ.clauses.length ⊕ (mdimSATGraph Φ).edgeSet}
    (hne : (Sum.inr ⟨s(.inr (j₁, 1), .inr (j₂, 1)), hadj⟩ : _ ⊕ _) ≠ z) :
    ∃ w ∈ (mdimTruthBasis Φ τ : Set _),
      (mdimSATGraph Φ).elemDist w (.inr ⟨s(.inr (j₁, 1), .inr (j₂, 1)), hadj⟩) ≠
        (mdimSATGraph Φ).elemDist w z := by
  have hm1 : Sum.inr (j₁, 4) ∈ mdimTruthBasis Φ τ := mem_mdimTruthBasis_c5 Φ τ j₁
  have hm2 : Sum.inr (j₂, 4) ∈ mdimTruthBasis Φ τ := mem_mdimTruthBasis_c5 Φ τ j₂
  have he1 : (mdimSATGraph Φ).elemDist (.inr (j₁, 4))
      (.inr ⟨s(.inr (j₁, 1), .inr (j₂, 1)), hadj⟩) = 1 :=
    (elemDist_c5_eq_one_iff hm j₁ _).mpr (Or.inr ⟨_, rfl, Sym2.mem_mk_left _ _, by
      rw [Sym2.mem_iff]; push Not; exact ⟨by simp, fun h ↦ hj (Prod.mk.inj (Sum.inr.inj h)).1⟩⟩)
  have he2 : (mdimSATGraph Φ).elemDist (.inr (j₂, 4))
      (.inr ⟨s(.inr (j₁, 1), .inr (j₂, 1)), hadj⟩) = 1 :=
    (elemDist_c5_eq_one_iff hm j₂ _).mpr (Or.inr ⟨_, rfl, Sym2.mem_mk_right _ _, by
      rw [Sym2.mem_iff]; push Not; exact ⟨fun h ↦ hj (Prod.mk.inj (Sum.inr.inj h)).1.symm,
        by simp⟩⟩)
  by_contra hnot
  push Not at hnot
  have hz1 := (elemDist_c5_eq_one_iff hm j₁ z).mp ((hnot _ hm1).symm.trans he1)
  have hz2 := (elemDist_c5_eq_one_iff hm j₂ z).mp ((hnot _ hm2).symm.trans he2)
  rcases hz1 with rfl | ⟨e, rfl, h1_in, _⟩
  · rcases hz2 with h | ⟨e, h, _, _⟩
    · exact hj (Prod.mk.inj (Sum.inr.inj (Sum.inl.inj h))).1
    · exact Sum.inl_ne_inr h
  · rcases hz2 with h | ⟨e', he_eq, h2_in, _⟩
    · exact Sum.inr_ne_inl h
    · obtain rfl := Sum.inr.inj he_eq
      apply hne
      congr 1; apply Subtype.ext
      have key : ∀ a : Sym2 (MDimGadgetVert Φ.numVars Φ.clauses.length),
          Sum.inr (j₁, 1) ∈ a → Sum.inr (j₂, 1) ∈ a →
          a = s(.inr (j₁, 1), .inr (j₂, 1)) :=
        Sym2.ind fun u v h1 h2 ↦ by
          rw [Sym2.mem_iff] at h1 h2
          rcases h1 with rfl | rfl <;> rcases h2 with h | h
          · exact (hj (Prod.mk.inj (Sum.inr.inj h)).1.symm).elim
          · subst h; rfl
          · subst h; exact Sym2.eq_swap
          · exact (hj (Prod.mk.inj (Sum.inr.inj h)).1.symm).elim
      exact (key e.1 h1_in h2_in).symm

private lemma sep_cross_edge_s0 {Φ : Computability.ThreeSATInstance}
    (hm : 1 ≤ Φ.clauses.length) (hcons : mdimClauseConsistent Φ)
    {τ : Fin Φ.numVars → Bool} {i : Fin Φ.numVars} {r : Fin 6}
    (hr : r = 0 ∨ r = 1) {j : Fin Φ.clauses.length}
    (hadj : (mdimSATGraph Φ).Adj (.inl (i, r)) (.inr (j, 0)))
    {z : MDimGadgetVert Φ.numVars Φ.clauses.length ⊕ (mdimSATGraph Φ).edgeSet}
    (hnot_corr : ∀ j₁ j₂ : Fin Φ.clauses.length, j₁ ≠ j₂ →
      ∀ h, z ≠ .inr ⟨s(.inr (j₁, 1), .inr (j₂, 1)), h⟩)
    (hne : (Sum.inr ⟨s(.inl (i, r), .inr (j, 0)), hadj⟩ : _ ⊕ _) ≠ z) :
    ∃ w ∈ (mdimTruthBasis Φ τ : Set _),
      (mdimSATGraph Φ).elemDist w (.inr ⟨s(.inl (i, r), .inr (j, 0)), hadj⟩) ≠
        (mdimSATGraph Φ).elemDist w z := by
  have hconn := connected_mdimSATGraph hm
  let vi : MDimGadgetVert Φ.numVars Φ.clauses.length := .inl (i, if τ i then 2 else 3)
  have hvi : vi ∈ mdimTruthBasis Φ τ := mem_mdimTruthBasis_var Φ τ i
  have hc5 : Sum.inr (j, 4) ∈ mdimTruthBasis Φ τ := mem_mdimTruthBasis_c5 Φ τ j
  have hc6 : Sum.inr (j, 5) ∈ mdimTruthBasis Φ τ := mem_mdimTruthBasis_c6 Φ τ j
  have hcr : mdimCrossAdj Φ i r j 0 = true := (mdimSATGraph_adj_inl_inr _ _ _ _ _).mp hadj
  obtain ⟨hd_self, hd_other⟩ := dist_var_exact_self_and_other hm hcons i (τ i)
  obtain ⟨hd_p0, _⟩ := dist_var_exact_portals hm hcons i (τ i) j
  have hc6_ge3 : ∀ (k : Fin Φ.numVars) (r' : Fin 6),
      3 ≤ (mdimSATGraph Φ).dist (.inr (j, 5)) (.inl (k, r')) := fun k r' ↦
    le_dist_of_lipschitz (f := fC6Coarse _ _ j) (by simp [fC6Coarse])
      (fun h ↦ fC6Coarse_lip Φ j h) (hconn (.inr (j, 5)) (.inl (k, r')))
  have hc6_ge4 : ∀ (m' : Fin Φ.clauses.length), m' ≠ j → ∀ s' : Fin 6,
      4 ≤ (mdimSATGraph Φ).dist (.inr (j, 5)) (.inr (m', s')) := fun m' hm' s' ↦ by
    have hlb := le_dist_of_lipschitz (f := fC6Coarse _ _ j) (by simp [fC6Coarse])
      (fun h ↦ fC6Coarse_lip Φ j h) (hconn (.inr (j, 5)) (.inr (m', s')))
    simpa [fC6Coarse, hm'] using hlb
  by_contra hnot
  push Not at hnot
  have eq_vi := hnot vi hvi
  have eq_c5 := hnot (.inr (j, 4)) hc5
  have eq_c6 := hnot (.inr (j, 5)) hc6
  have e_c5 : (mdimSATGraph Φ).elemDist (.inr (j, 4))
      (.inr ⟨s(.inl (i, r), .inr (j, 0)), hadj⟩) = 2 := by
    rw [elemDist_inr, edgeDist_mk, dist_c5_exact_clause hm j 0]
    have hge := dist_c5_ge_two_of_ne_c2_c5 hm j (.inl (i, r)) (by simp) (by simp)
    dsimp; omega
  have e_c6 : (mdimSATGraph Φ).elemDist (.inr (j, 5))
      (.inr ⟨s(.inl (i, r), .inr (j, 0)), hadj⟩) = 2 := by
    rw [elemDist_inr, edgeDist_mk, dist_c6_exact_clause hm j 0]
    have hge := hc6_ge3 i r
    dsimp; omega
  rw [e_c5] at eq_c5; rw [e_c6] at eq_c6
  have e_vi : (mdimSATGraph Φ).elemDist vi (.inr ⟨s(.inl (i, r), .inr (j, 0)), hadj⟩) =
      (mdimSATGraph Φ).dist vi (.inr (j, 0)) - 1 := by
    rw [elemDist_inr, edgeDist_mk]
    have hnc := (mdimClauseConsistent_def Φ ▸ hcons) j i
    rcases hr with rfl | rfl <;> cases hτ : τ i <;>
      cases hp : mdimClauseHasLit Φ j i true <;>
      cases hn : mdimClauseHasLit Φ j i false <;>
      simp [mdimCrossAdj_def, hp, hn] at hnc hcr <;>
      simp only [vi, hτ] at hd_self hd_p0 eq_vi ⊢ <;>
      (rw [hd_self _, hd_p0]; simp [hp, hn])
  have hocc_i : mdimClauseHasLit Φ j i true = true ∨
      mdimClauseHasLit Φ j i false = true := by
    fin_cases r <;>
      cases hp : mdimClauseHasLit Φ j i true <;>
      cases hn : mdimClauseHasLit Φ j i false <;>
      simp [mdimCrossAdj_def, hp, hn] at hcr ⊢
  have hp0_bounds : 3 ≤ (mdimSATGraph Φ).dist vi (.inr (j, 0)) ∧
      (mdimSATGraph Φ).dist vi (.inr (j, 0)) ≤ 4 := by
    dsimp [vi]; rw [hd_p0]
    rcases hocc_i with hp | hn
    · rw [hp]; cases τ i <;> cases mdimClauseHasLit Φ j i false <;> decide
    · rw [hn]; cases τ i <;> cases mdimClauseHasLit Φ j i true <;> decide
  rcases classify_elem z with ⟨j₁, j₂, hj, h, rfl⟩ |
      ⟨i', r', j', s', h', hcr', rfl⟩ |
      ⟨i', ⟨r', rfl⟩ | ⟨r₁, r₂, hx, h, rfl⟩⟩ |
      ⟨j', ⟨s', rfl⟩ | ⟨s₁, s₂, hy, h, rfl⟩⟩
  · exact hnot_corr j₁ j₂ hj h rfl
  · by_cases hj' : j' = j
    · subst hj'
      have hs' : s' = 0 ∨ s' = 1 := by
        fin_cases r' <;> fin_cases s' <;>
          cases hp : mdimClauseHasLit Φ j' i' true <;>
          cases hn : mdimClauseHasLit Φ j' i' false <;>
          simp [mdimCrossAdj_def, hp, hn] at hcr' ⊢
      rcases hs' with rfl | rfl
      · by_cases hi' : i' = i
        · subst hi'
          have hr_eq : r' = r := by
            have hnc := (mdimClauseConsistent_def Φ ▸ hcons) j' i'
            fin_cases r <;> fin_cases r' <;>
              cases hp : mdimClauseHasLit Φ j' i' true <;>
              cases hn : mdimClauseHasLit Φ j' i' false <;>
              simp [mdimCrossAdj_def, hp, hn] at hnc hcr hcr' ⊢
          subst hr_eq; exact hne rfl
        · have hge4 := hd_other i' hi' r'
          rw [e_vi, elemDist_inr, edgeDist_mk] at eq_vi
          dsimp only [vi] at eq_vi hp0_bounds; omega
      · rw [elemDist_inr, edgeDist_mk, dist_c5_exact_clause hm j' 1] at eq_c5
        have hge := dist_c5_ge_two_of_ne_c2_c5 hm j' (.inl (i', r')) (by simp) (by simp)
        dsimp at eq_c5; omega
    · rw [elemDist_inr, edgeDist_mk] at eq_c6
      have h1 := hc6_ge3 i' r'; have h2 := hc6_ge4 j' hj' s'; omega
  · rw [elemDist_inl] at eq_c6; have := hc6_ge3 i' r'; omega
  · rw [elemDist_inr, edgeDist_mk] at eq_c6
    have := hc6_ge3 i' r₁; have := hc6_ge3 i' r₂; omega
  · by_cases hj' : j' = j
    · subst hj'
      rw [elemDist_inl, dist_c5_exact_clause hm j' s'] at eq_c5
      rw [elemDist_inl, dist_c6_exact_clause hm j' s'] at eq_c6
      fin_cases s' <;> simp at eq_c5 eq_c6
      · change (mdimSATGraph Φ).elemDist vi (.inr _) =
            (mdimSATGraph Φ).elemDist vi (.inl (.inr (j', 0))) at eq_vi
        rw [e_vi, elemDist_inl] at eq_vi; omega
      · change (mdimSATGraph Φ).elemDist vi (.inr _) =
            (mdimSATGraph Φ).elemDist vi (.inl (.inr (j', 3))) at eq_vi
        have h0 : fVarDist Φ i (τ i) vi = 0 := by dsimp [vi]; cases τ i <;> simp [fVarDist]
        have hlb3 := le_dist_of_lipschitz (f := fVarDist Φ i (τ i)) h0
          (fun h ↦ fVarDist_lip hcons i (τ i) h) (hconn vi (.inr (j', 3)))
        rw [e_vi, elemDist_inl] at eq_vi
        dsimp only [vi] at eq_vi hlb3
        rw [← eq_vi, hd_p0] at hlb3
        simp only [fVarDist, yDist0, yDist1, vec6, ↓reduceIte, Fin.isValue] at hlb3
        rcases hocc_i with hp | hn
        · rw [hp] at hlb3
          revert hlb3; cases τ i <;> cases mdimClauseHasLit Φ j' i false <;> decide
        · rw [hn] at hlb3
          revert hlb3; cases τ i <;> cases mdimClauseHasLit Φ j' i true <;> decide
    · rw [elemDist_inl] at eq_c6; have := hc6_ge4 j' hj' s'; omega
  · by_cases hj' : j' = j
    · subst hj'
      rw [elemDist_inr, edgeDist_mk, dist_c5_exact_clause hm j' s₁,
        dist_c5_exact_clause hm j' s₂] at eq_c5
      rw [elemDist_inr, edgeDist_mk, dist_c6_exact_clause hm j' s₁,
        dist_c6_exact_clause hm j' s₂] at eq_c6
      fin_cases s₁ <;> fin_cases s₂ <;> simp [mdimYAdj_def] at hy eq_c5 eq_c6
    · rw [elemDist_inr, edgeDist_mk] at eq_c6
      have := hc6_ge4 j' hj' s₁; have := hc6_ge4 j' hj' s₂; omega

private lemma sep_cross_edge_s1 {Φ : Computability.ThreeSATInstance}
    (hm : 1 ≤ Φ.clauses.length) (hcons : mdimClauseConsistent Φ)
    {τ : Fin Φ.numVars → Bool} {i : Fin Φ.numVars} {r : Fin 6}
    (hr : r = 0 ∨ r = 1) {j : Fin Φ.clauses.length}
    (hadj : (mdimSATGraph Φ).Adj (.inl (i, r)) (.inr (j, 1)))
    {z : MDimGadgetVert Φ.numVars Φ.clauses.length ⊕ (mdimSATGraph Φ).edgeSet}
    (hnot_corr : ∀ j₁ j₂ : Fin Φ.clauses.length, j₁ ≠ j₂ →
      ∀ h, z ≠ .inr ⟨s(.inr (j₁, 1), .inr (j₂, 1)), h⟩)
    (hne : (Sum.inr ⟨s(.inl (i, r), .inr (j, 1)), hadj⟩ : _ ⊕ _) ≠ z) :
    ∃ w ∈ (mdimTruthBasis Φ τ : Set _),
      (mdimSATGraph Φ).elemDist w (.inr ⟨s(.inl (i, r), .inr (j, 1)), hadj⟩) ≠
        (mdimSATGraph Φ).elemDist w z := by
  have hconn := connected_mdimSATGraph hm
  let vi : MDimGadgetVert Φ.numVars Φ.clauses.length := .inl (i, if τ i then 2 else 3)
  have hvi : vi ∈ mdimTruthBasis Φ τ := mem_mdimTruthBasis_var Φ τ i
  have hc5 : Sum.inr (j, 4) ∈ mdimTruthBasis Φ τ := mem_mdimTruthBasis_c5 Φ τ j
  have hc6 : Sum.inr (j, 5) ∈ mdimTruthBasis Φ τ := mem_mdimTruthBasis_c6 Φ τ j
  have hcr : mdimCrossAdj Φ i r j 1 = true := (mdimSATGraph_adj_inl_inr _ _ _ _ _).mp hadj
  obtain ⟨hd_self, hd_other⟩ := dist_var_exact_self_and_other hm hcons i (τ i)
  obtain ⟨_, hd_p1⟩ := dist_var_exact_portals hm hcons i (τ i) j
  have hc6_ge3 : ∀ (k : Fin Φ.numVars) (r' : Fin 6),
      3 ≤ (mdimSATGraph Φ).dist (.inr (j, 5)) (.inl (k, r')) := fun k r' ↦
    le_dist_of_lipschitz (f := fC6Coarse _ _ j) (by simp [fC6Coarse])
      (fun h ↦ fC6Coarse_lip Φ j h) (hconn (.inr (j, 5)) (.inl (k, r')))
  by_contra hnot
  push Not at hnot
  have eq_vi := hnot vi hvi
  have eq_c5 := hnot (.inr (j, 4)) hc5
  have eq_c6 := hnot (.inr (j, 5)) hc6
  have e_c5 : (mdimSATGraph Φ).elemDist (.inr (j, 4))
      (.inr ⟨s(.inl (i, r), .inr (j, 1)), hadj⟩) = 1 := by
    rw [elemDist_inr, edgeDist_mk, dist_c5_exact_clause hm j 1]
    have hge := dist_c5_ge_two_of_ne_c2_c5 hm j (.inl (i, r)) (by simp) (by simp)
    dsimp; omega
  have e_c6 : (mdimSATGraph Φ).elemDist (.inr (j, 5))
      (.inr ⟨s(.inl (i, r), .inr (j, 1)), hadj⟩) = 3 := by
    rw [elemDist_inr, edgeDist_mk, dist_c6_exact_clause hm j 1]
    have hge := hc6_ge3 i r
    dsimp; omega
  rw [e_c5] at eq_c5; rw [e_c6] at eq_c6
  have e_vi : (mdimSATGraph Φ).elemDist vi (.inr ⟨s(.inl (i, r), .inr (j, 1)), hadj⟩) =
      (mdimSATGraph Φ).dist vi (.inr (j, 1)) - 1 := by
    rw [elemDist_inr, edgeDist_mk]
    have hnc := (mdimClauseConsistent_def Φ ▸ hcons) j i
    rcases hr with rfl | rfl <;> cases hτ : τ i <;>
      cases hp : mdimClauseHasLit Φ j i true <;>
      cases hn : mdimClauseHasLit Φ j i false <;>
      simp [mdimCrossAdj_def, hp, hn] at hnc hcr <;>
      simp only [vi, hτ] at hd_self hd_p1 eq_vi ⊢ <;>
      (rw [hd_self _, hd_p1]; simp [hp])
  have hp1_bounds : 3 ≤ (mdimSATGraph Φ).dist vi (.inr (j, 1)) ∧
      (mdimSATGraph Φ).dist vi (.inr (j, 1)) ≤ 4 := by
    dsimp [vi]; rw [hd_p1]; cases τ i <;> split_ifs <;> omega
  rcases (elemDist_c5_eq_one_iff hm j z).mp eq_c5.symm with rfl | ⟨e', rfl, h1_in, _⟩
  · rw [e_vi, elemDist_inl] at eq_vi; omega
  · rcases classify_elem (.inr e') with ⟨j₁, j₂, hj, h, he_eq⟩ |
        ⟨i', r', j', s', h', hcr', he_eq⟩ |
        ⟨i', ⟨r', he_eq⟩ | ⟨r₁, r₂, _, h, he_eq⟩⟩ |
        ⟨j', ⟨s', he_eq⟩ | ⟨s₁, s₂, hy, h, he_eq⟩⟩
    · exact hnot_corr j₁ j₂ hj h he_eq
    · obtain rfl := Sum.inr.inj he_eq
      have hj' : j' = j := by
        rw [Sym2.mem_iff] at h1_in
        rcases h1_in with h | h
        · exact (Sum.inr_ne_inl h).elim
        · exact (Prod.mk.inj (Sum.inr.inj h)).1.symm
      subst hj'
      have hs' : s' = 1 := by
        rw [Sym2.mem_iff] at h1_in
        rcases h1_in with h | h
        · exact (Sum.inr_ne_inl h).elim
        · exact (Prod.mk.inj (Sum.inr.inj h)).2.symm
      subst hs'
      by_cases hi' : i' = i
      · subst hi'
        have hr_eq : r' = r := by
          have hnc := (mdimClauseConsistent_def Φ ▸ hcons) j' i'
          fin_cases r <;> fin_cases r' <;>
            cases hp : mdimClauseHasLit Φ j' i' true <;>
            cases hn : mdimClauseHasLit Φ j' i' false <;>
            simp [mdimCrossAdj_def, hp, hn] at hnc hcr hcr' ⊢
        subst hr_eq; exact hne rfl
      · have hge4 := hd_other i' hi' r'
        rw [e_vi, elemDist_inr, edgeDist_mk] at eq_vi
        dsimp only [vi] at eq_vi hp1_bounds; omega
    · exact Sum.inr_ne_inl he_eq
    · obtain rfl := Sum.inr.inj he_eq
      rw [Sym2.mem_iff] at h1_in
      rcases h1_in with h1 | h1 <;> exact Sum.inr_ne_inl h1
    · exact Sum.inr_ne_inl he_eq
    · obtain rfl := Sum.inr.inj he_eq
      have hj' : j' = j := by
        rw [Sym2.mem_iff] at h1_in
        rcases h1_in with h1 | h1 <;> exact (Prod.mk.inj (Sum.inr.inj h1)).1.symm
      subst hj'
      rw [elemDist_inr, edgeDist_mk, dist_c5_exact_clause hm j' s₁,
        dist_c5_exact_clause hm j' s₂] at eq_c5
      rw [elemDist_inr, edgeDist_mk, dist_c6_exact_clause hm j' s₁,
        dist_c6_exact_clause hm j' s₂] at eq_c6
      fin_cases s₁ <;> fin_cases s₂ <;> simp [mdimYAdj_def] at hy eq_c5 eq_c6

private lemma sep_cross_edge {Φ : Computability.ThreeSATInstance}
    (hm : 1 ≤ Φ.clauses.length) (hcons : mdimClauseConsistent Φ)
    {τ : Fin Φ.numVars → Bool} {i : Fin Φ.numVars} {r : Fin 6}
    {j : Fin Φ.clauses.length} {s : Fin 6}
    (hadj : (mdimSATGraph Φ).Adj (.inl (i, r)) (.inr (j, s)))
    {z : MDimGadgetVert Φ.numVars Φ.clauses.length ⊕ (mdimSATGraph Φ).edgeSet}
    (hnot_corr : ∀ j₁ j₂ : Fin Φ.clauses.length, j₁ ≠ j₂ →
      ∀ h, z ≠ .inr ⟨s(.inr (j₁, 1), .inr (j₂, 1)), h⟩)
    (hne : (Sum.inr ⟨s(.inl (i, r), .inr (j, s)), hadj⟩ : _ ⊕ _) ≠ z) :
    ∃ w ∈ (mdimTruthBasis Φ τ : Set _),
      (mdimSATGraph Φ).elemDist w (.inr ⟨s(.inl (i, r), .inr (j, s)), hadj⟩) ≠
        (mdimSATGraph Φ).elemDist w z := by
  have hcr : mdimCrossAdj Φ i r j s = true := (mdimSATGraph_adj_inl_inr _ _ _ _ _).mp hadj
  have hrs : (r = 0 ∨ r = 1) ∧ (s = 0 ∨ s = 1) := by
    fin_cases r <;> fin_cases s <;>
      cases hp : mdimClauseHasLit Φ j i true <;>
      cases hn : mdimClauseHasLit Φ j i false <;>
      simp [mdimCrossAdj_def, hp, hn] at hcr ⊢
  rcases hrs.2 with rfl | rfl
  · exact sep_cross_edge_s0 hm hcons hrs.1 hadj hnot_corr hne
  · exact sep_cross_edge_s1 hm hcons hrs.1 hadj hnot_corr hne

private def mdimXAdjBool (r₁ r₂ : Fin 6) : Bool :=
  (r₁ == 0 && r₂ == 4) || (r₁ == 4 && r₂ == 0) ||
  (r₁ == 2 && r₂ == 4) || (r₁ == 4 && r₂ == 2) ||
  (r₁ == 2 && r₂ == 3) || (r₁ == 3 && r₂ == 2) ||
  (r₁ == 3 && r₂ == 5) || (r₁ == 5 && r₂ == 3) ||
  (r₁ == 4 && r₂ == 5) || (r₁ == 5 && r₂ == 4) ||
  (r₁ == 5 && r₂ == 1) || (r₁ == 1 && r₂ == 5)

private lemma sep_var_vv (pol hp : Bool) :
    ∀ r₁ q₁ : Fin 6, r₁ ≠ q₁ →
      let xv (r : Fin 6) := if pol then vec6 2 3 0 1 1 2 r else vec6 3 2 1 0 2 1 r
      let c5 (r : Fin 6) := if hp then vec6 3 2 5 4 4 3 r else vec6 2 3 4 5 3 4 r
      let c6 (r : Fin 6) := if hp then vec6 3 4 5 6 4 5 r else vec6 4 3 6 5 5 4 r
      ¬ (xv r₁ = xv q₁ ∧ c5 r₁ = c5 q₁ ∧ c6 r₁ = c6 q₁) := by
  cases pol <;> cases hp <;> decide

private lemma sep_var_ve (pol hp : Bool) :
    ∀ r₁ q₁ q₂ : Fin 6, mdimXAdjBool q₁ q₂ = true →
      let xv (r : Fin 6) := if pol then vec6 2 3 0 1 1 2 r else vec6 3 2 1 0 2 1 r
      let c5 (r : Fin 6) := if hp then vec6 3 2 5 4 4 3 r else vec6 2 3 4 5 3 4 r
      let c6 (r : Fin 6) := if hp then vec6 3 4 5 6 4 5 r else vec6 4 3 6 5 5 4 r
      ¬ (xv r₁ = min (xv q₁) (xv q₂) ∧
         c5 r₁ = min (c5 q₁) (c5 q₂) ∧
         c6 r₁ = min (c6 q₁) (c6 q₂)) := by
  cases pol <;> cases hp <;> decide

private lemma sep_var_ee (pol hp : Bool) :
    ∀ r₁ r₂ : Fin 6, mdimXAdjBool r₁ r₂ = true →
      ∀ q₁ q₂ : Fin 6, mdimXAdjBool q₁ q₂ = true →
        ¬ ((r₁ = q₁ ∧ r₂ = q₂) ∨ (r₁ = q₂ ∧ r₂ = q₁)) →
        let xv (r : Fin 6) := if pol then vec6 2 3 0 1 1 2 r else vec6 3 2 1 0 2 1 r
        let c5 (r : Fin 6) := if hp then vec6 3 2 5 4 4 3 r else vec6 2 3 4 5 3 4 r
        let c6 (r : Fin 6) := if hp then vec6 3 4 5 6 4 5 r else vec6 4 3 6 5 5 4 r
        ¬ (min (xv r₁) (xv r₂) = min (xv q₁) (xv q₂) ∧
           min (c5 r₁) (c5 r₂) = min (c5 q₁) (c5 q₂) ∧
           min (c6 r₁) (c6 r₂) = min (c6 q₁) (c6 q₂)) := by
  cases pol <;> cases hp <;> decide

private lemma sep_internal_var_same {Φ : Computability.ThreeSATInstance}
    (hm : 1 ≤ Φ.clauses.length) (hocc : mdimEveryVarOccurs Φ) (hcons : mdimClauseConsistent Φ)
    {τ : Fin Φ.numVars → Bool} (i : Fin Φ.numVars)
    {z₁ z₂ : MDimGadgetVert Φ.numVars Φ.clauses.length ⊕ (mdimSATGraph Φ).edgeSet}
    (hz₁ : (∃ r : Fin 6, z₁ = .inl (.inl (i, r))) ∨
      (∃ r₁ r₂ : Fin 6, mdimXAdj r₁ r₂ = true ∧
        ∃ h, z₁ = .inr ⟨s(.inl (i, r₁), .inl (i, r₂)), h⟩))
    (hz₂ : (∃ r : Fin 6, z₂ = .inl (.inl (i, r))) ∨
      (∃ r₁ r₂ : Fin 6, mdimXAdj r₁ r₂ = true ∧
        ∃ h, z₂ = .inr ⟨s(.inl (i, r₁), .inl (i, r₂)), h⟩))
    (hne : z₁ ≠ z₂) :
    ∃ w ∈ (mdimTruthBasis Φ τ : Set _),
      (mdimSATGraph Φ).elemDist w z₁ ≠ (mdimSATGraph Φ).elemDist w z₂ := by
  obtain ⟨j, hj_occ⟩ := (mdimEveryVarOccurs_def Φ ▸ hocc) i
  let vi : MDimGadgetVert Φ.numVars Φ.clauses.length := .inl (i, if τ i then 2 else 3)
  have hvi : vi ∈ mdimTruthBasis Φ τ := mem_mdimTruthBasis_var Φ τ i
  have hc5 : Sum.inr (j, 4) ∈ mdimTruthBasis Φ τ := mem_mdimTruthBasis_c5 Φ τ j
  have hc6 : Sum.inr (j, 5) ∈ mdimTruthBasis Φ τ := mem_mdimTruthBasis_c6 Φ τ j
  obtain ⟨hd_vi, -⟩ := dist_var_exact_self_and_other hm hcons i (τ i)
  have hd_c5 := dist_c5_exact_var_of_occurs hm hcons hj_occ
  have hd_c6 := dist_c6_exact_var_of_occurs hm hcons hj_occ
  by_contra hnot
  push Not at hnot
  have e1 := hnot vi hvi
  have e2 := hnot (.inr (j, 4)) hc5
  have e3 := hnot (.inr (j, 5)) hc6
  rcases hz₁ with ⟨r₁, rfl⟩ | ⟨r₁, r₂, hx₁, h₁, rfl⟩ <;>
    rcases hz₂ with ⟨q₁, rfl⟩ | ⟨q₁, q₂, hx₂, h₂, rfl⟩
  · simp only [elemDist_inl, vi, hd_vi, hd_c5, hd_c6] at e1 e2 e3
    exact sep_var_vv (τ i) (mdimClauseHasLit Φ j i true) r₁ q₁
      (fun h ↦ hne (h ▸ rfl)) ⟨e1, e2, e3⟩
  · simp only [elemDist_inl, elemDist_inr, edgeDist_mk, vi, hd_vi, hd_c5, hd_c6] at e1 e2 e3
    exact sep_var_ve (τ i) (mdimClauseHasLit Φ j i true) r₁ q₁ q₂
      (by simpa [mdimXAdjBool, mdimXAdj_def] using hx₂) ⟨e1, e2, e3⟩
  · simp only [elemDist_inl, elemDist_inr, edgeDist_mk, vi, hd_vi, hd_c5, hd_c6] at e1 e2 e3
    exact sep_var_ve (τ i) (mdimClauseHasLit Φ j i true) q₁ r₁ r₂
      (by simpa [mdimXAdjBool, mdimXAdj_def] using hx₁) ⟨e1.symm, e2.symm, e3.symm⟩
  · simp only [elemDist_inr, edgeDist_mk, vi, hd_vi, hd_c5, hd_c6] at e1 e2 e3
    refine sep_var_ee (τ i) (mdimClauseHasLit Φ j i true) r₁ r₂
      (by simpa [mdimXAdjBool, mdimXAdj_def] using hx₁) q₁ q₂
      (by simpa [mdimXAdjBool, mdimXAdj_def] using hx₂) ?_ ⟨e1, e2, e3⟩
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hne rfl
    · exact hne (congrArg Sum.inr (Subtype.ext Sym2.eq_swap))

private lemma sum_c5_c6_le_four_of_cls {Φ : Computability.ThreeSATInstance}
    (hm : 1 ≤ Φ.clauses.length) (j : Fin Φ.clauses.length)
    {z : MDimGadgetVert Φ.numVars Φ.clauses.length ⊕ (mdimSATGraph Φ).edgeSet}
    (hz : (∃ s : Fin 6, z = .inl (.inr (j, s))) ∨
      (∃ s₁ s₂ : Fin 6, mdimYAdj s₁ s₂ = true ∧
        ∃ h, z = .inr ⟨s(.inr (j, s₁), .inr (j, s₂)), h⟩)) :
    (mdimSATGraph Φ).elemDist (.inr (j, 4)) z +
      (mdimSATGraph Φ).elemDist (.inr (j, 5)) z ≤ 4 := by
  rcases hz with ⟨s, rfl⟩ | ⟨s₁, s₂, hy, h, rfl⟩
  · simp only [elemDist_inl, dist_c5_exact_clause hm j, dist_c6_exact_clause hm j]
    fin_cases s <;> decide
  · simp only [elemDist_inr, edgeDist_mk, dist_c5_exact_clause hm j, dist_c6_exact_clause hm j]
    fin_cases s₁ <;> fin_cases s₂ <;> simp [mdimYAdj_def] at hy ⊢

private lemma five_le_sum_c5_c6_of_outside_cls {Φ : Computability.ThreeSATInstance}
    (hm : 1 ≤ Φ.clauses.length) (j : Fin Φ.clauses.length)
    {z : MDimGadgetVert Φ.numVars Φ.clauses.length ⊕ (mdimSATGraph Φ).edgeSet}
    (hz : (∃ i : Fin Φ.numVars,
        (∃ r : Fin 6, z = .inl (.inl (i, r))) ∨
        (∃ r₁ r₂ : Fin 6, mdimXAdj r₁ r₂ = true ∧
          ∃ h, z = .inr ⟨s(.inl (i, r₁), .inl (i, r₂)), h⟩)) ∨
      (∃ k : Fin Φ.clauses.length, k ≠ j ∧
        ((∃ s : Fin 6, z = .inl (.inr (k, s))) ∨
         (∃ s₁ s₂ : Fin 6, mdimYAdj s₁ s₂ = true ∧
           ∃ h, z = .inr ⟨s(.inr (k, s₁), .inr (k, s₂)), h⟩)))) :
    5 ≤ (mdimSATGraph Φ).elemDist (.inr (j, 4)) z +
      (mdimSATGraph Φ).elemDist (.inr (j, 5)) z := by
  have hconn := connected_mdimSATGraph hm
  have hc6_var : ∀ i r, 3 ≤ (mdimSATGraph Φ).dist (.inr (j, 5)) (.inl (i, r)) := fun i r ↦
    le_dist_of_lipschitz (f := fC6Coarse _ _ j) (by simp [fC6Coarse])
      (fun h ↦ fC6Coarse_lip Φ j h) (hconn (.inr (j, 5)) (.inl (i, r)))
  have hc6_cls : ∀ k, k ≠ j → ∀ s, 4 ≤ (mdimSATGraph Φ).dist (.inr (j, 5)) (.inr (k, s)) :=
    fun k hk s ↦ by
      have hlb := le_dist_of_lipschitz (f := fC6Coarse _ _ j) (by simp [fC6Coarse])
        (fun h ↦ fC6Coarse_lip Φ j h) (hconn (.inr (j, 5)) (.inr (k, s)))
      simpa [fC6Coarse, hk] using hlb
  rcases hz with ⟨i, ⟨r, rfl⟩ | ⟨r₁, r₂, -, h, rfl⟩⟩ |
      ⟨k, hk, ⟨s, rfl⟩ | ⟨s₁, s₂, -, h, rfl⟩⟩
  · simp only [elemDist_inl]
    have h1 := dist_c5_ge_two_of_ne_c2_c5 hm j (.inl (i, r)) (by simp) (by simp)
    have h2 := hc6_var i r; omega
  · simp only [elemDist_inr, edgeDist_mk]
    have a1 := dist_c5_ge_two_of_ne_c2_c5 hm j (.inl (i, r₁)) (by simp) (by simp)
    have a2 := dist_c5_ge_two_of_ne_c2_c5 hm j (.inl (i, r₂)) (by simp) (by simp)
    have b1 := hc6_var i r₁; have b2 := hc6_var i r₂; omega
  · simp only [elemDist_inl]
    have h1 := dist_c5_ge_two_of_ne_c2_c5 hm j (.inr (k, s))
      (fun h ↦ hk (Prod.mk.inj (Sum.inr.inj h)).1)
      (fun h ↦ hk (Prod.mk.inj (Sum.inr.inj h)).1)
    have h2 := hc6_cls k hk s; omega
  · simp only [elemDist_inr, edgeDist_mk]
    have a1 := dist_c5_ge_two_of_ne_c2_c5 hm j (.inr (k, s₁))
      (fun h ↦ hk (Prod.mk.inj (Sum.inr.inj h)).1)
      (fun h ↦ hk (Prod.mk.inj (Sum.inr.inj h)).1)
    have a2 := dist_c5_ge_two_of_ne_c2_c5 hm j (.inr (k, s₂))
      (fun h ↦ hk (Prod.mk.inj (Sum.inr.inj h)).1)
      (fun h ↦ hk (Prod.mk.inj (Sum.inr.inj h)).1)
    have b1 := hc6_cls k hk s₁; have b2 := hc6_cls k hk s₂; omega

private def mdimYAdjBool (s₁ s₂ : Fin 6) : Bool :=
  (s₁ == 0 && s₂ == 1) || (s₁ == 1 && s₂ == 0) ||
  (s₁ == 1 && s₂ == 4) || (s₁ == 4 && s₂ == 1) ||
  (s₁ == 0 && s₂ == 2) || (s₁ == 2 && s₂ == 0) ||
  (s₁ == 1 && s₂ == 3) || (s₁ == 3 && s₂ == 1) ||
  (s₁ == 2 && s₂ == 5) || (s₁ == 5 && s₂ == 2) ||
  (s₁ == 2 && s₂ == 3) || (s₁ == 3 && s₂ == 2)

private lemma sep_cls_vv :
    ∀ s₁ q₁ : Fin 6, s₁ ≠ q₁ →
      ¬ (vec6 2 1 3 2 0 4 s₁ = vec6 2 1 3 2 0 4 q₁ ∧
         vec6 2 3 1 2 4 0 s₁ = vec6 2 3 1 2 4 0 q₁ ∧
         vec6 3 4 4 5 5 5 s₁ = vec6 3 4 4 5 5 5 q₁) := by
  decide

private lemma sep_cls_ve :
    ∀ s₁ q₁ q₂ : Fin 6, mdimYAdjBool q₁ q₂ = true →
      ¬ (vec6 2 1 3 2 0 4 s₁ = min (vec6 2 1 3 2 0 4 q₁) (vec6 2 1 3 2 0 4 q₂) ∧
         vec6 2 3 1 2 4 0 s₁ = min (vec6 2 3 1 2 4 0 q₁) (vec6 2 3 1 2 4 0 q₂) ∧
         vec6 3 4 4 5 5 5 s₁ = min (vec6 3 4 4 5 5 5 q₁) (vec6 3 4 4 5 5 5 q₂)) := by
  decide

private lemma sep_cls_ee :
    ∀ s₁ s₂ : Fin 6, mdimYAdjBool s₁ s₂ = true →
      ∀ q₁ q₂ : Fin 6, mdimYAdjBool q₁ q₂ = true →
        ¬ ((s₁ = q₁ ∧ s₂ = q₂) ∨ (s₁ = q₂ ∧ s₂ = q₁)) →
        ¬ (min (vec6 2 1 3 2 0 4 s₁) (vec6 2 1 3 2 0 4 s₂) =
             min (vec6 2 1 3 2 0 4 q₁) (vec6 2 1 3 2 0 4 q₂) ∧
           min (vec6 2 3 1 2 4 0 s₁) (vec6 2 3 1 2 4 0 s₂) =
             min (vec6 2 3 1 2 4 0 q₁) (vec6 2 3 1 2 4 0 q₂) ∧
           min (vec6 3 4 4 5 5 5 s₁) (vec6 3 4 4 5 5 5 s₂) =
             min (vec6 3 4 4 5 5 5 q₁) (vec6 3 4 4 5 5 5 q₂)) := by
  decide

private lemma sep_internal_cls_same {Φ : Computability.ThreeSATInstance}
    (hm : 1 ≤ Φ.clauses.length) (hcons : mdimClauseConsistent Φ)
    {τ : Fin Φ.numVars → Bool} (hτ : ∀ c ∈ Φ.clauses, c.Satisfies τ)
    (j : Fin Φ.clauses.length)
    {z₁ z₂ : MDimGadgetVert Φ.numVars Φ.clauses.length ⊕ (mdimSATGraph Φ).edgeSet}
    (hz₁ : (∃ s : Fin 6, z₁ = .inl (.inr (j, s))) ∨
      (∃ s₁ s₂ : Fin 6, mdimYAdj s₁ s₂ = true ∧
        ∃ h, z₁ = .inr ⟨s(.inr (j, s₁), .inr (j, s₂)), h⟩))
    (hz₂ : (∃ s : Fin 6, z₂ = .inl (.inr (j, s))) ∨
      (∃ s₁ s₂ : Fin 6, mdimYAdj s₁ s₂ = true ∧
        ∃ h, z₂ = .inr ⟨s(.inr (j, s₁), .inr (j, s₂)), h⟩))
    (hne : z₁ ≠ z₂) :
    ∃ w ∈ (mdimTruthBasis Φ τ : Set _),
      (mdimSATGraph Φ).elemDist w z₁ ≠ (mdimSATGraph Φ).elemDist w z₂ := by
  have hc_sat : (Φ.clauses[j.1]'j.2).Satisfies τ := hτ _ (List.getElem_mem _)
  obtain ⟨i, pol, hlit, hτi⟩ := (satisfies_iff_exists_mdimClauseHasLit Φ j τ).mp hc_sat
  subst hτi
  have hd_vs := dist_var_satisfying_clause hm hcons hlit
  let vi : MDimGadgetVert Φ.numVars Φ.clauses.length := .inl (i, if τ i then 2 else 3)
  have hvi : vi ∈ mdimTruthBasis Φ τ := mem_mdimTruthBasis_var Φ τ i
  have hc5 : Sum.inr (j, 4) ∈ mdimTruthBasis Φ τ := mem_mdimTruthBasis_c5 Φ τ j
  have hc6 : Sum.inr (j, 5) ∈ mdimTruthBasis Φ τ := mem_mdimTruthBasis_c6 Φ τ j
  by_contra hnot
  push Not at hnot
  have e1 := hnot (.inr (j, 4)) hc5
  have e2 := hnot (.inr (j, 5)) hc6
  have e3 := hnot vi hvi
  rcases hz₁ with ⟨s₁, rfl⟩ | ⟨s₁, s₂, hy₁, h₁, rfl⟩ <;>
    rcases hz₂ with ⟨q₁, rfl⟩ | ⟨q₁, q₂, hy₂, h₂, rfl⟩
  · simp only [elemDist_inl, dist_c5_exact_clause hm j, dist_c6_exact_clause hm j,
      vi, hd_vs] at e1 e2 e3
    exact sep_cls_vv s₁ q₁ (fun h ↦ hne (h ▸ rfl)) ⟨e1, e2, e3⟩
  · simp only [elemDist_inl, elemDist_inr, edgeDist_mk, dist_c5_exact_clause hm j,
      dist_c6_exact_clause hm j, vi, hd_vs] at e1 e2 e3
    exact sep_cls_ve s₁ q₁ q₂ (by simpa [mdimYAdjBool, mdimYAdj_def] using hy₂) ⟨e1, e2, e3⟩
  · simp only [elemDist_inl, elemDist_inr, edgeDist_mk, dist_c5_exact_clause hm j,
      dist_c6_exact_clause hm j, vi, hd_vs] at e1 e2 e3
    exact sep_cls_ve q₁ s₁ s₂ (by simpa [mdimYAdjBool, mdimYAdj_def] using hy₁)
      ⟨e1.symm, e2.symm, e3.symm⟩
  · simp only [elemDist_inr, edgeDist_mk, dist_c5_exact_clause hm j,
      dist_c6_exact_clause hm j, vi, hd_vs] at e1 e2 e3
    refine sep_cls_ee s₁ s₂ (by simpa [mdimYAdjBool, mdimYAdj_def] using hy₁)
      q₁ q₂ (by simpa [mdimYAdjBool, mdimYAdj_def] using hy₂) ?_ ⟨e1, e2, e3⟩
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hne rfl
    · exact hne (congrArg Sum.inr (Subtype.ext Sym2.eq_swap))

/-- **Completeness of `SimpleGraph.mdimTruthBasis`**: under `1 ≤ Φ.clauses.length`,
`mdimEveryVarOccurs Φ`, and `mdimClauseConsistent Φ`, any satisfying truth assignment `τ` of `Φ`
yields a mixed metric generator `mdimTruthBasis Φ τ` of `mdimSATGraph Φ`. -/
theorem isMixedMetricGenerator_mdimTruthBasis {Φ : Computability.ThreeSATInstance}
    (hm : 1 ≤ Φ.clauses.length) (hocc : mdimEveryVarOccurs Φ) (hcons : mdimClauseConsistent Φ)
    {τ : Fin Φ.numVars → Bool} (hτ : ∀ c ∈ Φ.clauses, c.Satisfies τ) :
    (mdimSATGraph Φ).IsMixedMetricGenerator (mdimTruthBasis Φ τ : Set _) := by
  have hconn := connected_mdimSATGraph hm
  rw [hconn.isMixedMetricGenerator_iff_dist]
  intro z₁ z₂ hne
  by_cases hc1 : ∃ j₁ j₂ : Fin Φ.clauses.length, j₁ ≠ j₂ ∧
      ∃ h, z₁ = .inr ⟨s(.inr (j₁, 1), .inr (j₂, 1)), h⟩
  · obtain ⟨j₁, j₂, hj, h, rfl⟩ := hc1
    exact sep_corr_edge hm hj h hne
  · by_cases hc2 : ∃ j₁ j₂ : Fin Φ.clauses.length, j₁ ≠ j₂ ∧
        ∃ h, z₂ = .inr ⟨s(.inr (j₁, 1), .inr (j₂, 1)), h⟩
    · obtain ⟨j₁, j₂, hj, h, rfl⟩ := hc2
      obtain ⟨w, hw, hd⟩ := sep_corr_edge hm hj h hne.symm
      exact ⟨w, hw, hd.symm⟩
    · push Not at hc1 hc2
      rcases classify_elem z₁ with ⟨j₁, j₂, hj, h, hz₁⟩ |
          ⟨i, r, j, s, h, _, rfl⟩ | ⟨i₁, hvar₁⟩ | ⟨j₁, hcls₁⟩
      · exact (hc1 j₁ j₂ hj h hz₁).elim
      · exact sep_cross_edge hm hcons h hc2 hne
      · rcases classify_elem z₂ with ⟨j₁, j₂, hj, h, hz₂⟩ |
            ⟨i, r, j, s, h, _, rfl⟩ | ⟨i₂, hvar₂⟩ | ⟨j₂, hcls₂⟩
        · exact (hc2 j₁ j₂ hj h hz₂).elim
        · obtain ⟨w, hw, hd⟩ := sep_cross_edge hm hcons h hc1 hne.symm
          exact ⟨w, hw, hd.symm⟩
        · by_cases hi : i₁ = i₂
          · subst hi
            exact sep_internal_var_same hm hocc hcons i₁ hvar₁ hvar₂ hne
          · let vi : MDimGadgetVert Φ.numVars Φ.clauses.length :=
              .inl (i₁, if τ i₁ then 2 else 3)
            have hvi : vi ∈ (mdimTruthBasis Φ τ : Set _) :=
              Finset.mem_coe.mpr (mem_mdimTruthBasis_var Φ τ i₁)
            obtain ⟨hd_self, hd_other⟩ := dist_var_exact_self_and_other hm hcons i₁ (τ i₁)
            have hle3 : (mdimSATGraph Φ).elemDist vi z₁ ≤ 3 := by
              rcases hvar₁ with ⟨r, rfl⟩ | ⟨r₁, r₂, -, _, rfl⟩
              · rw [elemDist_inl]; dsimp [vi]; rw [hd_self]; cases τ i₁ <;> fin_cases r <;> decide
              · rw [elemDist_inr, edgeDist_mk]; dsimp [vi]; rw [hd_self, hd_self]
                cases τ i₁ <;> fin_cases r₁ <;> fin_cases r₂ <;> decide
            have hge4 : 4 ≤ (mdimSATGraph Φ).elemDist vi z₂ := by
              rcases hvar₂ with ⟨r, rfl⟩ | ⟨r₁, r₂, -, _, rfl⟩
              · rw [elemDist_inl]; exact hd_other i₂ (Ne.symm hi) r
              · rw [elemDist_inr, edgeDist_mk]
                have := hd_other i₂ (Ne.symm hi) r₁
                have := hd_other i₂ (Ne.symm hi) r₂
                dsimp only [vi]; omega
            exact ⟨vi, hvi, by omega⟩
        · have hle4 := sum_c5_c6_le_four_of_cls hm j₂ hcls₂
          have hge5 := five_le_sum_c5_c6_of_outside_cls hm j₂ (Or.inl ⟨i₁, hvar₁⟩)
          by_contra hnot
          push Not at hnot
          have e1 := hnot (.inr (j₂, 4)) (mem_mdimTruthBasis_c5 Φ τ j₂)
          have e2 := hnot (.inr (j₂, 5)) (mem_mdimTruthBasis_c6 Φ τ j₂)
          omega
      · rcases classify_elem z₂ with ⟨j₁', j₂', hj, h, hz₂⟩ |
            ⟨i, r, j, s, h, _, rfl⟩ | ⟨i₂, hvar₂⟩ | ⟨j₂, hcls₂⟩
        · exact (hc2 j₁' j₂' hj h hz₂).elim
        · obtain ⟨w, hw, hd⟩ := sep_cross_edge hm hcons h hc1 hne.symm
          exact ⟨w, hw, hd.symm⟩
        · have hle4 := sum_c5_c6_le_four_of_cls hm j₁ hcls₁
          have hge5 := five_le_sum_c5_c6_of_outside_cls hm j₁ (Or.inl ⟨i₂, hvar₂⟩)
          by_contra hnot
          push Not at hnot
          have e1 := hnot (.inr (j₁, 4)) (mem_mdimTruthBasis_c5 Φ τ j₁)
          have e2 := hnot (.inr (j₁, 5)) (mem_mdimTruthBasis_c6 Φ τ j₁)
          omega
        · by_cases hj : j₁ = j₂
          · subst hj
            exact sep_internal_cls_same hm hcons hτ j₁ hcls₁ hcls₂ hne
          · have hle4 := sum_c5_c6_le_four_of_cls hm j₁ hcls₁
            have hge5 := five_le_sum_c5_c6_of_outside_cls hm j₁
              (Or.inr ⟨j₂, Ne.symm hj, hcls₂⟩)
            by_contra hnot
            push Not at hnot
            have e1 := hnot (.inr (j₁, 4)) (mem_mdimTruthBasis_c5 Φ τ j₁)
            have e2 := hnot (.inr (j₁, 5)) (mem_mdimTruthBasis_c6 Φ τ j₁)
            omega

/-- **Completeness of the 3-SAT Gadget**: under `1 ≤ Φ.clauses.length`, `mdimEveryVarOccurs Φ`,
and `mdimClauseConsistent Φ`, if `Φ` is satisfiable then
`(mdimSATGraph Φ).mixedMetricDim = 2 * Φ.clauses.length + Φ.numVars`. -/
theorem mixedMetricDim_mdimSATGraph_eq_of_isSatisfiable {Φ : Computability.ThreeSATInstance}
    (hm : 1 ≤ Φ.clauses.length) (hocc : mdimEveryVarOccurs Φ) (hcons : mdimClauseConsistent Φ)
    (hsat : Φ.IsSatisfiable) :
    (mdimSATGraph Φ).mixedMetricDim = 2 * Φ.clauses.length + Φ.numVars := by
  obtain ⟨τ, hτ⟩ := hsat
  apply le_antisymm
  · exact (mixedMetricDim_le_of_isMixedMetricGenerator
      (isMixedMetricGenerator_mdimTruthBasis hm hocc hcons hτ)).trans_eq
      (card_mdimTruthBasis Φ τ)
  · exact two_mul_clauses_add_vars_le_mixedMetricDim_mdimSATGraph Φ

/-- **Full Equivalence for Regular 3-SAT Instances**: under `1 ≤ Φ.clauses.length`,
`mdimEveryVarOccurs Φ`, and `mdimClauseConsistent Φ`,
`(mdimSATGraph Φ).mixedMetricDim = 2 * Φ.clauses.length + Φ.numVars ↔ Φ.IsSatisfiable`. -/
theorem mixedMetricDim_mdimSATGraph_eq_iff_isSatisfiable {Φ : Computability.ThreeSATInstance}
    (hm : 1 ≤ Φ.clauses.length) (hocc : mdimEveryVarOccurs Φ) (hcons : mdimClauseConsistent Φ) :
    (mdimSATGraph Φ).mixedMetricDim = 2 * Φ.clauses.length + Φ.numVars ↔ Φ.IsSatisfiable :=
  ⟨fun h ↦ isSatisfiable_of_mixedMetricDim_mdimSATGraph_le hm h.le,
    mixedMetricDim_mdimSATGraph_eq_of_isSatisfiable hm hocc hcons⟩

/-- **Threshold Equivalence on `Fin (6 * n + 6 * m)`**: under `1 ≤ Φ.clauses.length`,
`mdimEveryVarOccurs Φ`, and `mdimClauseConsistent Φ`,
`(mdimSATFinGraph Φ).mixedMetricDim ≤ 2 * Φ.clauses.length + Φ.numVars ↔ Φ.IsSatisfiable`. -/
theorem mixedMetricDim_mdimSATFinGraph_le_iff_isSatisfiable {Φ : Computability.ThreeSATInstance}
    (hm : 1 ≤ Φ.clauses.length) (hocc : mdimEveryVarOccurs Φ) (hcons : mdimClauseConsistent Φ) :
    (mdimSATFinGraph Φ).mixedMetricDim ≤ 2 * Φ.clauses.length + Φ.numVars ↔ Φ.IsSatisfiable := by
  rw [← (mdimSATGraphIso Φ).mixedMetricDim_eq]
  exact ⟨isSatisfiable_of_mixedMetricDim_mdimSATGraph_le hm,
    fun h ↦ (mixedMetricDim_mdimSATGraph_eq_of_isSatisfiable hm hocc hcons h).le⟩

end Completeness

end SimpleGraph
