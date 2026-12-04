module

public import PaperLib.Combinatorics.Digraph.FeedbackArcSet
public import PaperLib.Combinatorics.Digraph.Graded
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Oriented Ramsey Numbers, Stearns' Bound, Median Orders, and Open Conjectures

This module develops the foundational theory of oriented Ramsey numbers
(`Digraph.IsOrientedRamsey`, `Digraph.orientedRamsey`), Stearns' exponential upper bound, median
orders of finite tournaments (`Digraph.IsMedianOrder`) and their half-interval neighborhood bounds,
canonical open conjecture predicates (`Digraph.OrientedHypercubeRamseyConjecture`,
`Digraph.PolynomialOrientedRamseyQuestion`), and exact small witnesses on `Fin 2` and `Fin 3`,
building on `PaperLib.Combinatorics.Digraph.{Copy, FeedbackArcSet, Graded}`:

1. **Oriented Ramsey property and oriented Ramsey number**:
   `Digraph.IsOrientedRamsey`, `Digraph.orientedRamsey`, monotonicity, copy-containment
   monotonicity, isomorphism and converse invariance, empty-digraph and empty-type evaluations,
   vertex-cardinality lower bounds, disjoint-union subadditivity, and Stearns'
   transitive-subtournament theorem (`Digraph.exists_containsCopy_ofLinearOrder_fin_two_pow`)
   yielding `Digraph.IsAcyclic.isOrientedRamsey_two_pow`,
   `Digraph.IsAcyclic.exists_isOrientedRamsey`, and `Digraph.IsAcyclic.orientedRamsey_le_two_pow`.
2. **Median orders and halving bounds**:
   `Digraph.IsMedianOrder` (vertex orderings maximizing forward arc count), universal existence
   (`Digraph.exists_isMedianOrder`), equivalence with minimizing backward arcs on loopless digraphs,
   converse reversal, and the tournament median-order halving bounds
   `Digraph.IsMedianOrder.le_two_mul_card_inNeighbor_Ico`,
   `Digraph.IsMedianOrder.le_two_mul_card_outNeighbor_Ioc`, and
   `Digraph.IsMedianOrder.le_two_mul_card_outNeighbor_Ioo`.
3. **Canonical open conjectures (`Prop` predicates)**:
   `Digraph.OrientedHypercubeRamseyConjecture` (the directed Burr–Erdős conjecture for the
   oriented hypercube $\vv{Q}_d$, Morawski–Wigderson 2024) and
   `Digraph.PolynomialOrientedRamseyQuestion` (polynomial oriented Ramsey upper bound for
   bounded-degree acyclic digraphs, Fox–He–Wigderson 2023 / Morawski–Wigderson 2024), together
   with natural-number/finite-type reformulations and unconditional base cases (`d = 1` and
   `n ≤ 2`).
4. **Nontrivial witnesses on `Fin 2` and `Fin 3`**:
   `Digraph.orientedRamsey_singleArc`, `Digraph.orientedRamsey_path_fin_three`,
   `Digraph.orientedRamsey_ofLinearOrder_fin_three` (tightness of Stearns' bound at `n = 3`),
   non-existence of oriented Ramsey numbers on `Digraph.cycTournamentFinThree`,
   `Digraph.isMedianOrder_cycTournamentFinThree_id`, sharpness of the factor `2` in the
   median-order halving bounds on `Digraph.cycTournamentFinThree`, and failure of the halving
   bound without `Digraph.IsMedianOrder`.

## Main declarations

- `Digraph.IsOrientedRamsey`, `Digraph.orientedRamsey`,
  `Digraph.exists_containsCopy_ofLinearOrder_fin_two_pow`,
  `Digraph.IsAcyclic.isOrientedRamsey_two_pow`, `Digraph.IsAcyclic.exists_isOrientedRamsey`,
  `Digraph.IsAcyclic.orientedRamsey_le_iff`, `Digraph.IsAcyclic.lt_orientedRamsey_iff`,
  `Digraph.IsAcyclic.le_orientedRamsey_iff`, `Digraph.IsAcyclic.orientedRamsey_sum_le`,
  `Digraph.IsAcyclic.orientedRamsey_le_two_pow`
- `Digraph.IsMedianOrder`, `Digraph.exists_isMedianOrder`,
  `Digraph.IsMedianOrder.le_two_mul_card_inNeighbor_Ico`,
  `Digraph.IsMedianOrder.le_two_mul_card_outNeighbor_Ioc`,
  `Digraph.IsMedianOrder.le_two_mul_card_outNeighbor_Ioo`
- `Digraph.OrientedHypercubeRamseyConjecture`,
  `Digraph.orientedHypercubeRamseyConjecture_iff_nat`,
  `Digraph.orientedRamsey_orientedHypercube_one`,
  `Digraph.PolynomialOrientedRamseyQuestion`,
  `Digraph.polynomialOrientedRamseyQuestion_iff_finite`,
  `Digraph.polynomialOrientedRamseyQuestion_base_le_two`
- `Digraph.orientedRamsey_singleArc`, `Digraph.orientedRamsey_path_fin_three`,
  `Digraph.orientedRamsey_ofLinearOrder_fin_three`,
  `Digraph.isMedianOrder_cycTournamentFinThree_id`,
  `Digraph.cycTournamentFinThree_median_inNeighbor_sharp`,
  `Digraph.cycTournamentFinThree_median_outNeighbor_sharp`,
  `Digraph.exists_fin_three_not_isMedianOrder_inNeighbor_fails`
-/

@[expose] public section

open Finset Function Relation

namespace Digraph

/-! ### 1. Oriented Ramsey Numbers and Stearns' Upper Bound -/

section OrientedRamsey
variable {V W : Type*}

/-- A digraph `D` satisfies `D.IsOrientedRamsey N` if every tournament on `Fin N` contains a
copy of `D`. -/
def IsOrientedRamsey (D : Digraph V) (N : ℕ) : Prop :=
  ∀ T : Digraph (Fin N), T.IsTournament → D.ContainsCopy T

/-- Definitional unfolding of `Digraph.IsOrientedRamsey`. -/
lemma isOrientedRamsey_def (D : Digraph V) (N : ℕ) :
    D.IsOrientedRamsey N = ∀ T : Digraph (Fin N), T.IsTournament → D.ContainsCopy T := rfl

/-- Characterization of `Digraph.IsOrientedRamsey`. -/
@[simp, grind =] theorem isOrientedRamsey_iff {D : Digraph V} {N : ℕ} :
    D.IsOrientedRamsey N ↔ ∀ T : Digraph (Fin N), T.IsTournament → D.ContainsCopy T := .rfl

/-- `Digraph.IsOrientedRamsey` is upward monotone in the host tournament order `N`. -/
theorem IsOrientedRamsey.mono {D : Digraph V} {M N : ℕ} (h : D.IsOrientedRamsey M)
    (hle : M ≤ N) : D.IsOrientedRamsey N := by
  rw [isOrientedRamsey_iff] at h ⊢
  intro T hT
  let f : Fin M → Fin N := Fin.castLE hle
  have hf : Injective f := Fin.castLE_injective hle
  let T' : Digraph (Fin M) := ⟨fun i j ↦ T.Adj (f i) (f j)⟩
  have hT' : T'.IsTournament := by
    rw [isTournament_iff_isLoopless_and_forall_ne, isLoopless_iff]
    exact ⟨fun i hi ↦ hT.isLoopless.not_adj_self (f i) hi,
      fun i j hne ↦ hT.adj_iff_not_adj (hf.ne hne)⟩
  obtain ⟨c⟩ := h T' hT'
  exact ⟨⟨⟨f ∘ c, fun huv ↦ c.map_adj huv⟩, hf.comp c.injective⟩⟩

/-- `Digraph.IsOrientedRamsey` is downward closed in the pattern digraph under copy containment. -/
theorem IsOrientedRamsey.of_copy {D₁ : Digraph V} {D₂ : Digraph W} {N : ℕ}
    (h : D₂.IsOrientedRamsey N) (hsub : D₁.ContainsCopy D₂) : D₁.IsOrientedRamsey N := by
  rw [isOrientedRamsey_iff] at h ⊢
  intro T hT
  exact hsub.trans (h T hT)

/-- `Digraph.IsOrientedRamsey` is downward closed under spanning subdigraph inclusion. -/
theorem IsOrientedRamsey.of_le {D₁ D₂ : Digraph V} {N : ℕ} (h : D₂.IsOrientedRamsey N)
    (hle : D₁ ≤ D₂) : D₁.IsOrientedRamsey N :=
  h.of_copy (ContainsCopy.of_le hle)

/-- Digraph isomorphisms preserve and reflect `Digraph.IsOrientedRamsey`. -/
theorem Iso.isOrientedRamsey_iff {D₁ : Digraph V} {D₂ : Digraph W} (φ : D₁.Iso D₂) {N : ℕ} :
    D₁.IsOrientedRamsey N ↔ D₂.IsOrientedRamsey N :=
  ⟨fun h T hT ↦ φ.containsCopy_iff_left.mp (h T hT),
    fun h T hT ↦ φ.containsCopy_iff_left.mpr (h T hT)⟩

/-- Arc reversal preserves and reflects `Digraph.IsOrientedRamsey`. -/
theorem isOrientedRamsey_reverse_iff {D : Digraph V} {N : ℕ} :
    D.reverse.IsOrientedRamsey N ↔ D.IsOrientedRamsey N := by
  simp only [isOrientedRamsey_iff]
  refine ⟨fun h T hT ↦ ?_, fun h T hT ↦ ?_⟩
  · exact containsCopy_reverse_iff.mp (h T.reverse (isTournament_reverse_iff.mpr hT))
  · rw [← reverse_reverse T, containsCopy_reverse_iff]
    exact h T.reverse (isTournament_reverse_iff.mpr hT)

/-- Any digraph satisfying `D.IsOrientedRamsey N` is necessarily acyclic. -/
theorem IsOrientedRamsey.isAcyclic {D : Digraph V} {N : ℕ} (h : D.IsOrientedRamsey N) :
    D.IsAcyclic := by
  let l : LinearOrder (Fin N) := inferInstance
  have hTl : (ofLinearOrder l).IsAcyclic :=
    (isTournament_ofLinearOrder l).isTrans_iff_irrefl_transGen.mp (isTrans_ofLinearOrder l)
  obtain ⟨c⟩ := h (ofLinearOrder l) (isTournament_ofLinearOrder l)
  exact c.toHom.isAcyclic_of_codomain hTl

/-- Every `D.IsOrientedRamsey N` implies `Fintype.card V ≤ N` on finite vertex types. -/
theorem IsOrientedRamsey.card_le [Fintype V] {D : Digraph V} {N : ℕ} (h : D.IsOrientedRamsey N) :
    Fintype.card V ≤ N := by
  obtain ⟨c⟩ :=
    h (ofLinearOrder (inferInstance : LinearOrder (Fin N))) (isTournament_ofLinearOrder _)
  simpa using c.card_le

/-- The empty digraph `⊥` on a finite type `V` satisfies `(⊥ : Digraph V).IsOrientedRamsey N` if
and only if `Fintype.card V ≤ N`. -/
theorem isOrientedRamsey_bot [Fintype V] {N : ℕ} :
    (⊥ : Digraph V).IsOrientedRamsey N ↔ Fintype.card V ≤ N := by
  refine ⟨IsOrientedRamsey.card_le, fun hcard ↦ ?_⟩
  rw [isOrientedRamsey_iff]
  intro T _
  let emb : V ↪ Fin N := (Fintype.equivFin V).toEmbedding.trans (Fin.castLEEmb hcard)
  exact ⟨⟨⟨emb, fun huv ↦ huv.elim⟩, emb.injective⟩⟩

/-- Every digraph on an empty vertex type satisfies `D.IsOrientedRamsey N` for all `N`. -/
theorem isOrientedRamsey_of_isEmpty [IsEmpty V] (D : Digraph V) (N : ℕ) :
    D.IsOrientedRamsey N := by
  rw [isOrientedRamsey_iff]
  intro T _
  exact ⟨⟨⟨isEmptyElim, fun {u} ↦ isEmptyElim u⟩, fun u ↦ isEmptyElim u⟩⟩

/-- Disjoint-union additivity for `IsOrientedRamsey`: if `D₁` embeds in every `N₁`-tournament and
`D₂` embeds in every `N₂`-tournament, then `D₁.sum D₂` embeds in every `(N₁ + N₂)`-tournament. -/
theorem IsOrientedRamsey.sum {D₁ : Digraph V} {D₂ : Digraph W} {N₁ N₂ : ℕ}
    (h₁ : D₁.IsOrientedRamsey N₁) (h₂ : D₂.IsOrientedRamsey N₂) :
    (D₁.sum D₂).IsOrientedRamsey (N₁ + N₂) := by
  rw [isOrientedRamsey_iff] at h₁ h₂ ⊢
  intro T hT
  let e : Fin N₁ ⊕ Fin N₂ ≃ Fin (N₁ + N₂) := finSumFinEquiv
  let T₁ : Digraph (Fin N₁) := ⟨fun i j ↦ T.Adj (e (.inl i)) (e (.inl j))⟩
  let T₂ : Digraph (Fin N₂) := ⟨fun i j ↦ T.Adj (e (.inr i)) (e (.inr j))⟩
  have hT₁ : T₁.IsTournament := by
    rw [isTournament_iff_isLoopless_and_forall_ne, isLoopless_iff]
    exact ⟨fun i hi ↦ hT.isLoopless.not_adj_self _ hi,
      fun i j hne ↦ hT.adj_iff_not_adj (e.injective.ne (Sum.inl_injective.ne hne))⟩
  have hT₂ : T₂.IsTournament := by
    rw [isTournament_iff_isLoopless_and_forall_ne, isLoopless_iff]
    exact ⟨fun i hi ↦ hT.isLoopless.not_adj_self _ hi,
      fun i j hne ↦ hT.adj_iff_not_adj (e.injective.ne (Sum.inr_injective.ne hne))⟩
  obtain ⟨c₁⟩ := h₁ T₁ hT₁
  obtain ⟨c₂⟩ := h₂ T₂ hT₂
  let g : V ⊕ W → Fin (N₁ + N₂) := Sum.elim (fun v ↦ e (.inl (c₁ v))) (fun w ↦ e (.inr (c₂ w)))
  refine ⟨⟨⟨g, ?_⟩, ?_⟩⟩
  · rintro (u₁ | w₁) (u₂ | w₂) huv
    · exact c₁.map_adj huv
    · exact False.elim huv
    · exact False.elim huv
    · exact c₂.map_adj huv
  · rintro (u₁ | w₁) (u₂ | w₂) hEq
    · exact congrArg Sum.inl (c₁.injective (Sum.inl.inj (e.injective hEq)))
    · exact absurd (e.injective hEq) Sum.inl_ne_inr
    · exact absurd (e.injective hEq) Sum.inr_ne_inl
    · exact congrArg Sum.inr (c₂.injective (Sum.inr.inj (e.injective hEq)))

private def copyOfLinearOrderFinSuccOfOutNeighbor {T : Digraph V}
    (hT : T.IsTournament) {m : ℕ} (v : V)
    (f : (ofLinearOrder (inferInstance : LinearOrder (Fin (m + 1)))).Copy
      (T.induce (T.outNeighborSet v))) :
    (ofLinearOrder (inferInstance : LinearOrder (Fin (m + 2)))).Copy T where
  toHom :=
    { toFun := Fin.cases v (fun i ↦ (f i).1)
      map_rel' := fun {a b} hab ↦ by
        rw [ofLinearOrder_adj (inferInstance : LinearOrder (Fin (m + 2)))] at hab
        induction a using Fin.cases with
        | zero =>
          induction b using Fin.cases with
          | zero => exact (lt_irrefl (0 : Fin (m + 2)) hab).elim
          | succ j => exact (f j).2
        | succ i =>
          induction b using Fin.cases with
          | zero => exact (Fin.not_lt_zero i.succ hab).elim
          | succ j =>
            exact induce_adj.mp
              (f.map_adj ((ofLinearOrder_adj _ i j).mpr (Fin.succ_lt_succ_iff.mp hab))) }
  injective' a b hEq := by
    have hv_ne : ∀ i : Fin (m + 1), (f i).1 ≠ v := fun i heq ↦
      hT.isLoopless.not_adj_self v (by simpa [heq] using (f i).2)
    induction a using Fin.cases with
    | zero =>
      induction b using Fin.cases with
      | zero => rfl
      | succ j => exact (hv_ne j (by simpa using hEq.symm)).elim
    | succ i =>
      induction b using Fin.cases with
      | zero => exact (hv_ne i (by simpa using hEq)).elim
      | succ j => exact congrArg Fin.succ (f.injective (Subtype.ext hEq))

private def copyOfLinearOrderFinSuccOfInNeighbor {T : Digraph V}
    (hT : T.IsTournament) {m : ℕ} (v : V)
    (f : (ofLinearOrder (inferInstance : LinearOrder (Fin (m + 1)))).Copy
      (T.induce (T.inNeighborSet v))) :
    (ofLinearOrder (inferInstance : LinearOrder (Fin (m + 2)))).Copy T where
  toHom :=
    { toFun := Fin.lastCases v (fun i ↦ (f i).1)
      map_rel' := fun {a b} hab ↦ by
        rw [ofLinearOrder_adj (inferInstance : LinearOrder (Fin (m + 2)))] at hab
        induction a using Fin.lastCases with
        | last => exact (Fin.not_lt.mpr (Fin.le_last b) hab).elim
        | cast i =>
          induction b using Fin.lastCases with
          | last =>
            simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
            exact (f i).2
          | cast j =>
            simp only [Fin.lastCases_castSucc]
            exact induce_adj.mp
              (f.map_adj ((ofLinearOrder_adj _ i j).mpr (Fin.castSucc_lt_castSucc_iff.mp hab))) }
  injective' a b hEq := by
    have hv_ne : ∀ i : Fin (m + 1), (f i).1 ≠ v := fun i heq ↦
      hT.isLoopless.not_adj_self v (by simpa [heq] using (f i).2)
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last => rfl
      | cast j => exact (hv_ne j (by simpa using hEq.symm)).elim
    | cast i =>
      induction b using Fin.lastCases with
      | last => exact (hv_ne i (by simpa using hEq)).elim
      | cast j =>
        have hEq' : (f i).1 = (f j).1 := by simpa using hEq
        exact congrArg Fin.castSucc (f.injective (Subtype.ext hEq'))

/-- **Stearns' transitive-subtournament theorem (arbitrary finite host form)**: for any `n ≥ 1`,
every tournament on at least `2 ^ (n - 1)` vertices contains a transitive tournament of order `n`.
-/
theorem exists_containsCopy_ofLinearOrder_of_two_pow_le {n : ℕ} (hn : 1 ≤ n) :
    ∀ (V : Type*) [Fintype V] {T : Digraph V},
      T.IsTournament → 2 ^ (n - 1) ≤ Fintype.card V →
        (ofLinearOrder (inferInstance : LinearOrder (Fin n))).ContainsCopy T := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction m with
  | zero =>
    intro V _ T _ hcard
    simp only [zero_add, Nat.sub_self, pow_zero] at hcard
    obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp hcard
    refine ⟨⟨⟨fun _ ↦ v₀, ?_⟩, fun a b _ ↦ Fin.ext (by omega)⟩⟩
    intro a b hab
    rw [ofLinearOrder_adj (inferInstance : LinearOrder (Fin (0 + 1)))] at hab
    have hEq : a = b := Fin.ext (by omega)
    exact (lt_irrefl a (hEq ▸ hab)).elim
  | succ m ih =>
    intro V _ T hT hcard
    classical
    have hpos : 0 < Fintype.card V := lt_of_lt_of_le (by positivity) hcard
    obtain ⟨v⟩ := Fintype.card_pos_iff.mp hpos
    have hsum : T.outDegree v + T.inDegree v = Fintype.card V - 1 := hT.outDegree_add_inDegree v
    have hpow : 2 ^ ((m + 1 + 1) - 1) = 2 * 2 ^ m := by
      rw [show m + 1 + 1 - 1 = m + 1 by omega, pow_succ']
    rw [hpow] at hcard
    have hcases : 2 ^ m ≤ T.outDegree v ∨ 2 ^ m ≤ T.inDegree v := by omega
    rcases hcases with hout | hin
    · rw [outDegree_def, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at hout
      obtain ⟨f⟩ := ih ↑(T.outNeighborSet v) (hT.induce _) hout
      exact ⟨copyOfLinearOrderFinSuccOfOutNeighbor hT v f⟩
    · rw [inDegree_def, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at hin
      obtain ⟨f⟩ := ih ↑(T.inNeighborSet v) (hT.induce _) hin
      exact ⟨copyOfLinearOrderFinSuccOfInNeighbor hT v f⟩

/-- **Stearns' transitive-subtournament theorem**: for `n ≥ 1`, every tournament on `2 ^ (n - 1)`
vertices contains a copy of the canonical transitive tournament of order `n`. -/
theorem exists_containsCopy_ofLinearOrder_fin_two_pow {n : ℕ} (hn : 1 ≤ n)
    {T : Digraph (Fin (2 ^ (n - 1)))} (hT : T.IsTournament) :
    (ofLinearOrder (inferInstance : LinearOrder (Fin n))).ContainsCopy T :=
  exists_containsCopy_ofLinearOrder_of_two_pow_le hn (Fin (2 ^ (n - 1))) hT (by simp)

/-- Every finite acyclic digraph `D` satisfies `D.IsOrientedRamsey` at
`if Fintype.card V = 0 then 0 else 2 ^ (Fintype.card V - 1)`. -/
theorem IsAcyclic.isOrientedRamsey_two_pow [Fintype V] {D : Digraph V} (hD : D.IsAcyclic) :
    D.IsOrientedRamsey (if Fintype.card V = 0 then 0 else 2 ^ (Fintype.card V - 1)) := by
  split_ifs with hzero
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hzero
    exact isOrientedRamsey_of_isEmpty D 0
  · have hn : 1 ≤ Fintype.card V := Nat.pos_of_ne_zero hzero
    rw [isOrientedRamsey_iff]
    intro T hT
    have hDtrans : D.ContainsCopy
        (ofLinearOrder (inferInstance : LinearOrder (Fin (Fintype.card V)))) :=
      containsCopy_of_isAcyclic_ofLinearOrder hD _ (by simp)
    exact hDtrans.trans (exists_containsCopy_ofLinearOrder_fin_two_pow hn hT)

/-- Every finite acyclic digraph admits a finite Ramsey threshold `N` satisfying
`D.IsOrientedRamsey N`. -/
theorem IsAcyclic.exists_isOrientedRamsey [Finite V] {D : Digraph V} (hD : D.IsAcyclic) :
    ∃ N : ℕ, D.IsOrientedRamsey N := by
  cases nonempty_fintype V
  exact ⟨_, hD.isOrientedRamsey_two_pow⟩

/-- The oriented Ramsey number `D.orientedRamsey` of a digraph `D`: the minimum `N : ℕ`
such that every tournament on `Fin N` contains a copy of `D` (returning `0` by `sInf ∅ = 0` when
no such `N` exists, in particular whenever `D` is infinite or not acyclic). -/
noncomputable def orientedRamsey (D : Digraph V) : ℕ :=
  sInf {N : ℕ | D.IsOrientedRamsey N}

/-- Definitional unfolding of `Digraph.orientedRamsey`. -/
lemma orientedRamsey_def (D : Digraph V) :
    D.orientedRamsey = sInf {N : ℕ | D.IsOrientedRamsey N} := rfl

/-- Any `N` satisfying `D.IsOrientedRamsey N` bounds `D.orientedRamsey` from above. -/
theorem orientedRamsey_le_of_isOrientedRamsey {D : Digraph V} {N : ℕ}
    (h : D.IsOrientedRamsey N) : D.orientedRamsey ≤ N :=
  Nat.sInf_le h

/-- Attainment: every finite acyclic digraph `D` satisfies `D.IsOrientedRamsey D.orientedRamsey`. -/
theorem IsAcyclic.isOrientedRamsey_orientedRamsey [Finite V] {D : Digraph V} (hD : D.IsAcyclic) :
    D.IsOrientedRamsey D.orientedRamsey :=
  Nat.sInf_mem (s := {N : ℕ | D.IsOrientedRamsey N}) hD.exists_isOrientedRamsey

/-- Threshold characterization of `D.orientedRamsey ≤ N` for finite acyclic digraphs. -/
theorem IsAcyclic.orientedRamsey_le_iff [Finite V] {D : Digraph V} (hD : D.IsAcyclic) {N : ℕ} :
    D.orientedRamsey ≤ N ↔ D.IsOrientedRamsey N :=
  ⟨fun h ↦ hD.isOrientedRamsey_orientedRamsey.mono h, orientedRamsey_le_of_isOrientedRamsey⟩

/-- Strict lower-bound characterization of `N < D.orientedRamsey` for finite acyclic digraphs. -/
theorem IsAcyclic.lt_orientedRamsey_iff [Finite V] {D : Digraph V} (hD : D.IsAcyclic) {N : ℕ} :
    N < D.orientedRamsey ↔ ¬ D.IsOrientedRamsey N := by
  rw [← not_le, hD.orientedRamsey_le_iff]

/-- Lower-bound characterization of `N ≤ D.orientedRamsey` for finite acyclic digraphs. -/
theorem IsAcyclic.le_orientedRamsey_iff [Finite V] {D : Digraph V} (hD : D.IsAcyclic) {N : ℕ} :
    N ≤ D.orientedRamsey ↔ ∀ M : ℕ, M < N → ¬ D.IsOrientedRamsey M :=
  ⟨fun h _ hM hRam ↦ (Nat.not_lt_of_ge h) (lt_of_le_of_lt (hD.orientedRamsey_le_iff.mpr hRam) hM),
   fun h ↦ by_contra fun hlt ↦
     h D.orientedRamsey (Nat.lt_of_not_ge hlt) hD.isOrientedRamsey_orientedRamsey⟩

/-- The oriented Ramsey number of any finite acyclic digraph is at least its number of vertices. -/
theorem IsAcyclic.card_le_orientedRamsey [Fintype V] {D : Digraph V} (hD : D.IsAcyclic) :
    Fintype.card V ≤ D.orientedRamsey :=
  hD.isOrientedRamsey_orientedRamsey.card_le

/-- The empty digraph `⊥` on a finite type `V` has oriented Ramsey number `Fintype.card V`. -/
@[simp] theorem orientedRamsey_bot [Fintype V] :
    (⊥ : Digraph V).orientedRamsey = Fintype.card V :=
  le_antisymm (orientedRamsey_le_of_isOrientedRamsey (isOrientedRamsey_bot.mpr le_rfl))
    isAcyclic_bot.card_le_orientedRamsey

/-- Every digraph on an empty type has oriented Ramsey number `0`. -/
@[simp] theorem orientedRamsey_of_isEmpty [IsEmpty V] (D : Digraph V) :
    D.orientedRamsey = 0 :=
  Nat.eq_zero_of_le_zero (orientedRamsey_le_of_isOrientedRamsey (isOrientedRamsey_of_isEmpty D 0))

/-- Copy containment implies monotonicity of oriented Ramsey numbers when the host pattern is
finite and acyclic. -/
theorem IsAcyclic.orientedRamsey_le_of_copy [Finite W] {D₁ : Digraph V}
    {D₂ : Digraph W} (hD₂ : D₂.IsAcyclic) (hsub : D₁.ContainsCopy D₂) :
    D₁.orientedRamsey ≤ D₂.orientedRamsey :=
  orientedRamsey_le_of_isOrientedRamsey (hD₂.isOrientedRamsey_orientedRamsey.of_copy hsub)

/-- Spanning subdigraph inclusion implies monotonicity of oriented Ramsey numbers when the larger
digraph is finite and acyclic. -/
theorem IsAcyclic.orientedRamsey_le_of_le [Finite V] {D₁ D₂ : Digraph V} (hD₂ : D₂.IsAcyclic)
    (hle : D₁ ≤ D₂) : D₁.orientedRamsey ≤ D₂.orientedRamsey :=
  hD₂.orientedRamsey_le_of_copy (ContainsCopy.of_le hle)

/-- Digraph isomorphisms preserve `orientedRamsey`. -/
theorem Iso.orientedRamsey_eq {D₁ : Digraph V} {D₂ : Digraph W}
    (φ : D₁.Iso D₂) : D₁.orientedRamsey = D₂.orientedRamsey := by
  rw [orientedRamsey_def, orientedRamsey_def]
  congr 1; ext N
  exact φ.isOrientedRamsey_iff

/-- Arc reversal preserves `orientedRamsey`. -/
@[simp] theorem orientedRamsey_reverse (D : Digraph V) :
    D.reverse.orientedRamsey = D.orientedRamsey := by
  rw [orientedRamsey_def, orientedRamsey_def]
  congr 1; ext N
  exact isOrientedRamsey_reverse_iff

/-- Disjoint-union subadditivity for oriented Ramsey numbers of finite acyclic digraphs. -/
theorem IsAcyclic.orientedRamsey_sum_le [Finite V] [Finite W] {D₁ : Digraph V}
    {D₂ : Digraph W} (h₁ : D₁.IsAcyclic) (h₂ : D₂.IsAcyclic) :
    (D₁.sum D₂).orientedRamsey ≤ D₁.orientedRamsey + D₂.orientedRamsey :=
  orientedRamsey_le_of_isOrientedRamsey
    (h₁.isOrientedRamsey_orientedRamsey.sum h₂.isOrientedRamsey_orientedRamsey)

/-- **Stearns' exponential upper bound**: every finite acyclic digraph `D` on `V` satisfies
`D.orientedRamsey ≤ 2 ^ (Fintype.card V - 1)`. -/
theorem IsAcyclic.orientedRamsey_le_two_pow [Fintype V] {D : Digraph V} (hD : D.IsAcyclic) :
    D.orientedRamsey ≤ 2 ^ (Fintype.card V - 1) := by
  have hle := orientedRamsey_le_of_isOrientedRamsey hD.isOrientedRamsey_two_pow
  split_ifs at hle with hzero
  · exact hle.trans (Nat.zero_le _)
  · exact hle

end OrientedRamsey

/-! ### 2. Median Orders and Halving Bounds -/

section MedianOrder
variable {V W : Type*}

/-- A bijection `σ : V ≃ Fin (Fintype.card V)` is a *median order* of a finite digraph `T` if it
maximizes the forward arc count `T.forwardArcCount σ` among all vertex orderings. -/
def IsMedianOrder [Fintype V] (T : Digraph V) (σ : V ≃ Fin (Fintype.card V)) : Prop :=
  T.forwardArcCount σ = T.maxForwardArcCount

/-- Definitional unfolding of `Digraph.IsMedianOrder`. -/
lemma isMedianOrder_def [Fintype V] (T : Digraph V) (σ : V ≃ Fin (Fintype.card V)) :
    T.IsMedianOrder σ = (T.forwardArcCount σ = T.maxForwardArcCount) := rfl

/-- Characterization of `Digraph.IsMedianOrder`. -/
@[grind =] theorem isMedianOrder_iff [Fintype V] {T : Digraph V}
    {σ : V ≃ Fin (Fintype.card V)} :
    T.IsMedianOrder σ ↔ T.forwardArcCount σ = T.maxForwardArcCount := .rfl

/-- Every finite digraph admits a median order. -/
theorem exists_isMedianOrder [Fintype V] (T : Digraph V) :
    ∃ σ : V ≃ Fin (Fintype.card V), T.IsMedianOrder σ :=
  T.exists_equiv_fin_forwardArcCount_eq_maxForwardArcCount

/-- A median order maximizes `T.forwardArcCount` over all vertex orderings. -/
theorem IsMedianOrder.forwardArcCount_le [Fintype V] {T : Digraph V}
    {σ : V ≃ Fin (Fintype.card V)} (hσ : T.IsMedianOrder σ) (τ : V ≃ Fin (Fintype.card V)) :
    T.forwardArcCount τ ≤ T.forwardArcCount σ := by
  rw [isMedianOrder_iff.mp hσ]
  exact T.forwardArcCount_le_maxForwardArcCount τ

/-- On a finite loopless digraph, an ordering is a median order if and only if its backward arc
count equals the feedback arc number. -/
theorem IsLoopless.isMedianOrder_iff_backwardArcCount_eq_feedbackArcNumber [Fintype V]
    {T : Digraph V} (hT : T.IsLoopless) (σ : V ≃ Fin (Fintype.card V)) :
    T.IsMedianOrder σ ↔ T.backwardArcCount σ = T.feedbackArcNumber := by
  rw [isMedianOrder_iff]
  exact ⟨fun h ↦ hT.backwardArcCount_eq_feedbackArcNumber_of_forwardArcCount_eq σ.injective h,
    fun h ↦ hT.forwardArcCount_eq_maxForwardArcCount_of_backwardArcCount_eq σ.injective h⟩

/-- Reversing all arcs transforms a median order `σ` into
`σ.trans ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩`. -/
theorem isMedianOrder_reverse_iff [Fintype V] {T : Digraph V}
    {σ : V ≃ Fin (Fintype.card V)} :
    T.reverse.IsMedianOrder (σ.trans ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩) ↔
      T.IsMedianOrder σ := by
  rw [isMedianOrder_iff, isMedianOrder_iff, maxForwardArcCount_reverse, forwardArcCount_reverse]
  have hcomp :
      (σ.trans ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩ : V → Fin (Fintype.card V)) =
        Fin.rev ∘ σ := rfl
  rw [hcomp, backwardArcCount_comp_finRev]

private def shiftDownEquiv {N : ℕ} (j k : ℕ) (hjk : j ≤ k) (hk : k < N) :
    Equiv.Perm (Fin N) where
  toFun i :=
    if i.1 = k then ⟨j, hjk.trans_lt hk⟩
    else if h : j ≤ i.1 ∧ i.1 < k then ⟨i.1 + 1, by omega⟩
    else i
  invFun m :=
    if m.1 = j then ⟨k, hk⟩
    else if h : j < m.1 ∧ m.1 ≤ k then ⟨m.1 - 1, by omega⟩
    else m
  left_inv i := by
    ext; dsimp only
    have hi : i.1 < N := i.isLt
    by_cases hik : i.1 = k
    · simp [hik]
    · by_cases hrange : j ≤ i.1 ∧ i.1 < k
      · have hne : i.1 + 1 ≠ j := by omega
        have hrange' : j < i.1 + 1 ∧ i.1 + 1 ≤ k := by omega
        simp [hik, hrange, hne, hrange']
      · have hne : i.1 ≠ j := fun h ↦ hrange ⟨h.ge, by omega⟩
        have hrange' : ¬ (j < i.1 ∧ i.1 ≤ k) := fun ⟨h1, h2⟩ ↦ hrange ⟨h1.le, by omega⟩
        simp [hik, hrange, hne, hrange']
  right_inv m := by
    ext; dsimp only
    have hm : m.1 < N := m.isLt
    by_cases hmj : m.1 = j
    · simp [hmj]
    · by_cases hrange : j < m.1 ∧ m.1 ≤ k
      · have hne : m.1 - 1 ≠ k := by omega
        have hrange' : j ≤ m.1 - 1 ∧ m.1 - 1 < k := by omega
        simp [hmj, hrange, hne, hrange']
        omega
      · have hne : m.1 ≠ k := fun h ↦ hrange ⟨by omega, h.le⟩
        have hrange' : ¬ (j ≤ m.1 ∧ m.1 < k) := fun ⟨h1, h2⟩ ↦ hrange ⟨by omega, h2.le⟩
        simp [hmj, hrange, hne, hrange']

private lemma shiftDownEquiv_lt_iff {N j k : ℕ} (hjk : j ≤ k) (hk : k < N) {a b : Fin N}
    (ha : ¬ (j ≤ a.1 ∧ a.1 < k ∧ b.1 = k)) (hb : ¬ (a.1 = k ∧ j ≤ b.1 ∧ b.1 < k)) :
    shiftDownEquiv j k hjk hk a < shiftDownEquiv j k hjk hk b ↔ a < b := by
  dsimp only [shiftDownEquiv, Equiv.coe_fn_mk]
  simp only [Fin.lt_def]
  split_ifs <;> (try dsimp) <;> omega

private lemma shiftDownEquiv_lt_of_eq_left {N j k : ℕ} (hjk : j ≤ k) (hk : k < N) {a b : Fin N}
    (ha : a.1 = k) (hb1 : j ≤ b.1) (hb2 : b.1 < k) :
    shiftDownEquiv j k hjk hk a < shiftDownEquiv j k hjk hk b ∧ ¬ (a < b) := by
  dsimp only [shiftDownEquiv, Equiv.coe_fn_mk]
  simp only [Fin.lt_def]
  split_ifs <;> dsimp <;> omega

private lemma shiftDownEquiv_not_lt_of_eq_right {N j k : ℕ} (hjk : j ≤ k) (hk : k < N)
    {a b : Fin N} (ha1 : j ≤ a.1) (ha2 : a.1 < k) (hb : b.1 = k) :
    ¬ (shiftDownEquiv j k hjk hk a < shiftDownEquiv j k hjk hk b) ∧ a < b := by
  dsimp only [shiftDownEquiv, Equiv.coe_fn_mk]
  simp only [Fin.lt_def]
  split_ifs <;> dsimp <;> omega

/-- **Median-order in-neighbor halving bound**: in any median order `σ` of a finite tournament `T`,
for every vertex `v` and every index `j ≤ σ v`, at least half of the vertices in `[j, σ v)` are
in-neighbors of `v`. -/
theorem IsMedianOrder.le_two_mul_card_inNeighbor_Ico [Fintype V] {T : Digraph V}
    (hT : T.IsTournament) {σ : V ≃ Fin (Fintype.card V)} (hσ : T.IsMedianOrder σ)
    {v : V} {j : ℕ} (hj : j ≤ (σ v : ℕ)) :
    (σ v : ℕ) - j ≤ 2 * (by classical exact
      #{u : V | j ≤ (σ u : ℕ) ∧ (σ u : ℕ) < (σ v : ℕ) ∧ T.Adj u v}) := by
  classical
  let k : ℕ := (σ v : ℕ)
  let τ : V ≃ Fin (Fintype.card V) := σ.trans (shiftDownEquiv j k hj (σ v).isLt)
  let I : Finset V := Finset.univ.filter fun u : V ↦ j ≤ (σ u : ℕ) ∧ (σ u : ℕ) < k
  let Iin : Finset V := Finset.univ.filter fun u : V ↦ j ≤ (σ u : ℕ) ∧ (σ u : ℕ) < k ∧ T.Adj u v
  let Iout : Finset V := Finset.univ.filter fun u : V ↦ j ≤ (σ u : ℕ) ∧ (σ u : ℕ) < k ∧ T.Adj v u
  have hI_part : I = Iin ∪ Iout := by
    ext u
    simp only [I, Iin, Iout, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ h.elim (fun x ↦ ⟨x.1, x.2.1⟩) (fun x ↦ ⟨x.1, x.2.1⟩)⟩
    have huv : u ≠ v := fun heq ↦ by subst heq; exact lt_irrefl k h2
    rcases hT.adj_or_adj huv with h12 | h21
    exacts [.inl ⟨h1, h2, h12⟩, .inr ⟨h1, h2, h21⟩]
  have hI_disj : Disjoint Iin Iout := by
    rw [Finset.disjoint_filter]
    intro u _ ⟨_, _, huv⟩ ⟨_, _, hvu⟩
    exact hT.isOriented.not_adj_symm huv hvu
  have hI_card : #I = k - j := by
    have hcard : #I = #(Finset.Ico j k) := by
      refine Finset.card_bij (fun u _ ↦ (σ u : ℕ)) ?_ ?_ ?_
      · intro u hu
        simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        exact Finset.mem_Ico.mpr hu
      · intro u₁ _ u₂ _ hEq
        exact σ.injective (Fin.ext hEq)
      · intro m hm
        obtain ⟨hm1, hm2⟩ := Finset.mem_Ico.mp hm
        have hm_lt : m < Fintype.card V := hm2.trans (σ v).isLt
        refine ⟨σ.symm ⟨m, hm_lt⟩, ?_, by simp⟩
        simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
        exact ⟨hm1, hm2⟩
    rw [hcard, Nat.card_Ico]
  let Fσ : Finset (V × V) := Finset.univ.filter fun p : V × V ↦ T.Adj p.1 p.2 ∧ σ p.1 < σ p.2
  let Fτ : Finset (V × V) := Finset.univ.filter fun p : V × V ↦ T.Adj p.1 p.2 ∧ τ p.1 < τ p.2
  let Ein : Finset (V × V) := Iin.image (fun u ↦ (u, v))
  let Eout : Finset (V × V) := Iout.image (fun u ↦ (v, u))
  have hEin_sub : Ein ⊆ Fσ := by
    rintro ⟨x, y⟩ hp
    obtain ⟨u, hu, hEq⟩ := Finset.mem_image.mp hp
    rcases Prod.ext_iff.mp hEq with ⟨rfl, rfl⟩
    simp only [Iin, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu.2.2, hu.2.1⟩
  have hEout_sub : Eout ⊆ Fτ := by
    rintro ⟨x, y⟩ hp
    obtain ⟨u, hu, hEq⟩ := Finset.mem_image.mp hp
    rcases Prod.ext_iff.mp hEq with ⟨rfl, rfl⟩
    simp only [Iout, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    have hlt := (shiftDownEquiv_lt_of_eq_left hj (σ v).isLt rfl hu.1 hu.2.1).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu.2.2, hlt⟩
  have hsdiff_eq : Fσ \ Ein = Fτ \ Eout := by
    ext ⟨x, y⟩
    simp only [Finset.mem_sdiff, Fσ, Fτ, Ein, Eout, Iin, Iout, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hxy, hσxy⟩, hnot⟩
      have hnot_in : ¬ (j ≤ (σ x : ℕ) ∧ (σ x : ℕ) < k ∧ y = v) := by
        rintro ⟨hx1, hx2, rfl⟩
        exact hnot ⟨x, ⟨hx1, hx2, hxy⟩, rfl, rfl⟩
      have hyx_not : ¬ (x = v ∧ j ≤ (σ y : ℕ) ∧ (σ y : ℕ) < k) := by
        rintro ⟨rfl, _, hy2⟩
        exact lt_asymm hσxy hy2
      have hx_ne : ¬ (j ≤ (σ x : ℕ) ∧ (σ x : ℕ) < k ∧ (σ y : ℕ) = k) := by
        rintro ⟨hx1, hx2, hyk⟩
        exact hnot_in ⟨hx1, hx2, σ.injective (Fin.ext hyk)⟩
      have hy_ne : ¬ ((σ x : ℕ) = k ∧ j ≤ (σ y : ℕ) ∧ (σ y : ℕ) < k) := by
        rintro ⟨hxk, hy1, hy2⟩
        exact hyx_not ⟨σ.injective (Fin.ext hxk), hy1, hy2⟩
      refine ⟨⟨hxy, (shiftDownEquiv_lt_iff hj (σ v).isLt hx_ne hy_ne).mpr hσxy⟩, ?_⟩
      rintro ⟨u, ⟨hu1, hu2, _⟩, rfl, rfl⟩
      exact hyx_not ⟨rfl, hu1, hu2⟩
    · rintro ⟨⟨hxy, hτxy⟩, hnot⟩
      have hnot_out : ¬ (x = v ∧ j ≤ (σ y : ℕ) ∧ (σ y : ℕ) < k) := by
        rintro ⟨rfl, hy1, hy2⟩
        exact hnot ⟨y, ⟨hy1, hy2, hxy⟩, rfl, rfl⟩
      have hx_not : ¬ (j ≤ (σ x : ℕ) ∧ (σ x : ℕ) < k ∧ y = v) := by
        rintro ⟨hx1, hx2, hy⟩
        exact (shiftDownEquiv_not_lt_of_eq_right hj (σ v).isLt hx1 hx2 (by rw [hy])).1 hτxy
      have hx_ne : ¬ (j ≤ (σ x : ℕ) ∧ (σ x : ℕ) < k ∧ (σ y : ℕ) = k) := by
        rintro ⟨hx1, hx2, hyk⟩
        exact hx_not ⟨hx1, hx2, σ.injective (Fin.ext hyk)⟩
      have hy_ne : ¬ ((σ x : ℕ) = k ∧ j ≤ (σ y : ℕ) ∧ (σ y : ℕ) < k) := by
        rintro ⟨hxk, hy1, hy2⟩
        exact hnot_out ⟨σ.injective (Fin.ext hxk), hy1, hy2⟩
      refine ⟨⟨hxy, (shiftDownEquiv_lt_iff hj (σ v).isLt hx_ne hy_ne).mp hτxy⟩, ?_⟩
      rintro ⟨u, ⟨hu1, hu2, _⟩, hux, hvy⟩
      exact hx_not ⟨hux ▸ hu1, hux ▸ hu2, hvy.symm⟩
  have hFτ_le : #Fτ ≤ #Fσ := by
    rw [← T.forwardArcCount_eq_card_filter τ, ← T.forwardArcCount_eq_card_filter σ]
    exact hσ.forwardArcCount_le τ
  have hEin_eq : #Ein = #Iin :=
    Finset.card_image_of_injective Iin fun _ _ h ↦ (Prod.mk.injEq ..).mp h |>.1
  have hEout_eq : #Eout = #Iout :=
    Finset.card_image_of_injective Iout fun _ _ h ↦ (Prod.mk.injEq ..).mp h |>.2
  have hsdiff_card : #Fσ - #Ein = #Fτ - #Eout := by
    rw [← Finset.card_sdiff_of_subset hEin_sub, ← Finset.card_sdiff_of_subset hEout_sub, hsdiff_eq]
  have hEin_le : #Ein ≤ #Fσ := Finset.card_le_card hEin_sub
  have hEout_le : #Eout ≤ #Fτ := Finset.card_le_card hEout_sub
  have hIout_le_Iin : #Iout ≤ #Iin := by omega
  have hI_sum : #I = #Iin + #Iout := by rw [hI_part, Finset.card_union_of_disjoint hI_disj]
  change k - j ≤ 2 * #Iin
  omega

/-- **Median-order out-neighbor halving bound (open-upper interval form)**: in any median order
`σ` of a finite tournament `T`, for every vertex `v` and `j` with `(σ v : ℕ) < j ≤ Fintype.card V`,
at least half of the vertices in `(σ v, j)` are out-neighbors of `v`. -/
theorem IsMedianOrder.le_two_mul_card_outNeighbor_Ioo [Fintype V] {T : Digraph V}
    (hT : T.IsTournament) {σ : V ≃ Fin (Fintype.card V)} (hσ : T.IsMedianOrder σ)
    {v : V} {j : ℕ} (hvj : (σ v : ℕ) < j) (hj : j ≤ Fintype.card V) :
    j - 1 - (σ v : ℕ) ≤ 2 * (by classical exact
      #{u : V | (σ v : ℕ) < (σ u : ℕ) ∧ (σ u : ℕ) < j ∧ T.Adj v u}) := by
  classical
  let τ : V ≃ Fin (Fintype.card V) := σ.trans ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
  have hτ : T.reverse.IsMedianOrder τ := isMedianOrder_reverse_iff.mpr hσ
  have hτ_val : ∀ x : V, (τ x : ℕ) = Fintype.card V - 1 - (σ x : ℕ) := fun x ↦ by
    change (Fin.rev (σ x) : ℕ) = Fintype.card V - 1 - (σ x : ℕ)
    have hlt := (σ x).isLt
    simp only [Fin.val_rev]
    omega
  have hj' : Fintype.card V - j ≤ (τ v : ℕ) := by rw [hτ_val]; omega
  have hbound := hτ.le_two_mul_card_inNeighbor_Ico (isTournament_reverse_iff.mpr hT) hj'
  have hlhs : (τ v : ℕ) - (Fintype.card V - j) = j - 1 - (σ v : ℕ) := by
    rw [hτ_val]; have := (σ v).isLt; omega
  have hfilt :
      Finset.univ.filter
          (fun u : V ↦ Fintype.card V - j ≤ (τ u : ℕ) ∧ (τ u : ℕ) < (τ v : ℕ) ∧
            T.reverse.Adj u v) =
        Finset.univ.filter (fun u : V ↦ (σ v : ℕ) < (σ u : ℕ) ∧ (σ u : ℕ) < j ∧ T.Adj v u) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, reverse_adj, hτ_val]
    have hu := (σ u).isLt
    have hv := (σ v).isLt
    refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨?_, ?_, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨?_, ?_, h3⟩⟩ <;> omega
  rw [hlhs, hfilt] at hbound
  exact hbound

/-- **Median-order out-neighbor halving bound**: in any median order `σ` of a finite tournament
`T`, for every vertex `v` and every index `j` with `(σ v : ℕ) ≤ j < Fintype.card V`, at least half
of the vertices in `(σ v, j]` are out-neighbors of `v`. -/
theorem IsMedianOrder.le_two_mul_card_outNeighbor_Ioc [Fintype V] {T : Digraph V}
    (hT : T.IsTournament) {σ : V ≃ Fin (Fintype.card V)} (hσ : T.IsMedianOrder σ)
    {v : V} {j : ℕ} (hvj : (σ v : ℕ) ≤ j) (hj : j < Fintype.card V) :
    j - (σ v : ℕ) ≤ 2 * (by classical exact
      #{u : V | (σ v : ℕ) < (σ u : ℕ) ∧ (σ u : ℕ) ≤ j ∧ T.Adj v u}) := by
  classical
  have hbound := hσ.le_two_mul_card_outNeighbor_Ioo hT (Nat.lt_succ_of_le hvj) hj
  have hfilt :
      Finset.univ.filter (fun u : V ↦ (σ v : ℕ) < (σ u : ℕ) ∧ (σ u : ℕ) < j + 1 ∧ T.Adj v u) =
        Finset.univ.filter (fun u : V ↦ (σ v : ℕ) < (σ u : ℕ) ∧ (σ u : ℕ) ≤ j ∧ T.Adj v u) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.lt_succ_iff]
  rw [hfilt] at hbound
  simpa using hbound

/-- Consecutive vertices in any median order of a finite tournament are directed forward, so every
median order forms a Hamiltonian directed path. -/
theorem IsMedianOrder.adj_of_succ [Fintype V] {T : Digraph V} (hT : T.IsTournament)
    {σ : V ≃ Fin (Fintype.card V)} (hσ : T.IsMedianOrder σ) {i : ℕ}
    (hi : i + 1 < Fintype.card V) :
    T.Adj (σ.symm ⟨i, Nat.lt_of_succ_lt hi⟩) (σ.symm ⟨i + 1, hi⟩) := by
  classical
  let v := σ.symm ⟨i + 1, hi⟩
  have hle : i ≤ (σ v : ℕ) := by simp [v]
  have hbound := hσ.le_two_mul_card_inNeighbor_Ico hT hle
  have hlhs : (σ v : ℕ) - i = 1 := by simp [v]
  rw [hlhs] at hbound
  have hpos : 0 < #{u : V | i ≤ (σ u : ℕ) ∧ (σ u : ℕ) < (σ v : ℕ) ∧ T.Adj u v} := by omega
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
  have huv_idx : (σ u : ℕ) = i := by
    have hσv : (σ v : ℕ) = i + 1 := by simp [v]
    omega
  have hu_eq : u = σ.symm ⟨i, Nat.lt_of_succ_lt hi⟩ := by
    apply σ.injective
    ext
    simp [huv_idx]
  exact hu_eq ▸ hu.2.2

end MedianOrder

/-! ### 3. Canonical Open Conjecture and Question Predicates -/

section OpenConjectures

/-- The **Oriented Hypercube Ramsey Conjecture** (Morawski–Wigderson 2024, directed analogue of
the Burr–Erdős hypercube conjecture): there exists an absolute constant `C > 0` such that
`(orientedHypercube d).orientedRamsey ≤ C * 2 ^ d` for all `d ≥ 1`. -/
def OrientedHypercubeRamseyConjecture : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 1 ≤ d →
    ((orientedHypercube d).orientedRamsey : ℝ) ≤ C * (2 : ℝ) ^ d

/-- Definitional unfolding of `Digraph.OrientedHypercubeRamseyConjecture`. -/
lemma orientedHypercubeRamseyConjecture_def :
    OrientedHypercubeRamseyConjecture =
      (∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 1 ≤ d →
        ((orientedHypercube d).orientedRamsey : ℝ) ≤ C * (2 : ℝ) ^ d) := rfl

/-- Characterization of `Digraph.OrientedHypercubeRamseyConjecture`. -/
theorem orientedHypercubeRamseyConjecture_iff :
    OrientedHypercubeRamseyConjecture ↔
      ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 1 ≤ d →
        ((orientedHypercube d).orientedRamsey : ℝ) ≤ C * (2 : ℝ) ^ d := .rfl

/-- Natural-number constant formulation of `Digraph.OrientedHypercubeRamseyConjecture`. -/
theorem orientedHypercubeRamseyConjecture_iff_nat :
    OrientedHypercubeRamseyConjecture ↔
      ∃ C : ℕ, 0 < C ∧ ∀ d : ℕ, 1 ≤ d → (orientedHypercube d).orientedRamsey ≤ C * 2 ^ d := by
  constructor
  · rintro ⟨C, hC, hbound⟩
    refine ⟨Nat.ceil C, Nat.ceil_pos.mpr hC, fun d hd ↦ ?_⟩
    have h1 := hbound d hd
    have h2 : C * (2 : ℝ) ^ d ≤ (Nat.ceil C : ℝ) * (2 : ℝ) ^ d :=
      mul_le_mul_of_nonneg_right (Nat.le_ceil C) (by positivity)
    exact_mod_cast h1.trans h2
  · rintro ⟨C, hC, hbound⟩
    refine ⟨(C : ℝ), by exact_mod_cast hC, fun d hd ↦ ?_⟩
    exact_mod_cast hbound d hd

/-- Unconditional `d = 1` base case of `OrientedHypercubeRamseyConjecture`:
`(orientedHypercube 1).orientedRamsey = 2`. -/
theorem orientedRamsey_orientedHypercube_one : (orientedHypercube 1).orientedRamsey = 2 := by
  have hcard : Fintype.card (Fin 1 → Bool) = 2 := by simp
  refine le_antisymm ?_ ?_
  · exact (isAcyclic_orientedHypercube 1).orientedRamsey_le_two_pow.trans (by simp [hcard])
  · exact hcard ▸ (isAcyclic_orientedHypercube 1).card_le_orientedRamsey

/-- The **Polynomial Oriented Ramsey Question** (Fox–He–Wigderson 2023; Morawski–Wigderson 2024):
given `Δ ≥ 1`, does there exist `C > 0` such that every acyclic digraph `D` on `n` vertices with
maximum total degree at most `Δ` satisfies `D.orientedRamsey ≤ n ^ C`? -/
def PolynomialOrientedRamseyQuestion : Prop :=
  ∀ Δ : ℕ, 1 ≤ Δ → ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (D : Digraph (Fin n)), D.IsAcyclic → D.maxTotalDegree ≤ Δ →
      (D.orientedRamsey : ℝ) ≤ (n : ℝ) ^ C

/-- Definitional unfolding of `Digraph.PolynomialOrientedRamseyQuestion`. -/
lemma polynomialOrientedRamseyQuestion_def :
    PolynomialOrientedRamseyQuestion =
      (∀ Δ : ℕ, 1 ≤ Δ → ∃ C : ℝ, 0 < C ∧
        ∀ (n : ℕ) (D : Digraph (Fin n)), D.IsAcyclic → D.maxTotalDegree ≤ Δ →
          (D.orientedRamsey : ℝ) ≤ (n : ℝ) ^ C) := rfl

/-- Characterization of `Digraph.PolynomialOrientedRamseyQuestion`. -/
theorem polynomialOrientedRamseyQuestion_iff :
    PolynomialOrientedRamseyQuestion ↔
      ∀ Δ : ℕ, 1 ≤ Δ → ∃ C : ℝ, 0 < C ∧
        ∀ (n : ℕ) (D : Digraph (Fin n)), D.IsAcyclic → D.maxTotalDegree ≤ Δ →
          (D.orientedRamsey : ℝ) ≤ (n : ℝ) ^ C := .rfl

/-- `Digraph.PolynomialOrientedRamseyQuestion` is equivalent to the same statement quantified over
arbitrary `[Fintype V]` vertex types in any universe. -/
theorem polynomialOrientedRamseyQuestion_iff_finite.{u} :
    PolynomialOrientedRamseyQuestion ↔
      ∀ Δ : ℕ, 1 ≤ Δ → ∃ C : ℝ, 0 < C ∧
        ∀ (V : Type u) [Fintype V] (D : Digraph V), D.IsAcyclic → D.maxTotalDegree ≤ Δ →
          (D.orientedRamsey : ℝ) ≤ (Fintype.card V : ℝ) ^ C := by
  constructor
  · intro h Δ hΔ
    obtain ⟨C, hC, hbound⟩ := h Δ hΔ
    refine ⟨C, hC, fun V _ D hD hdeg ↦ ?_⟩
    let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    let E : Digraph (Fin (Fintype.card V)) := D.mapEquiv e
    let φ : D.Iso E := D.isoMapEquiv e
    have hboundE := hbound (Fintype.card V) E (φ.isAcyclic_iff.mp hD)
      (by rwa [φ.maxTotalDegree_eq])
    rwa [← φ.orientedRamsey_eq] at hboundE
  · intro h Δ hΔ
    obtain ⟨C, hC, hbound⟩ := h Δ hΔ
    refine ⟨C, hC, fun n D hD hdeg ↦ ?_⟩
    let e : Fin n ≃ ULift.{u} (Fin n) := Equiv.ulift.symm
    let E : Digraph (ULift.{u} (Fin n)) := D.mapEquiv e
    let φ : D.Iso E := D.isoMapEquiv e
    have hboundE := hbound (ULift.{u} (Fin n)) E (φ.isAcyclic_iff.mp hD)
      (by rwa [φ.maxTotalDegree_eq])
    have hcard : Fintype.card (ULift.{u} (Fin n)) = n := by simp
    rwa [← φ.orientedRamsey_eq, hcard] at hboundE

/-- For any finite acyclic digraph on at most `2` vertices, the oriented Ramsey number equals the
number of vertices. -/
theorem IsAcyclic.orientedRamsey_eq_card_of_card_le_two {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsAcyclic) (hcard : Fintype.card V ≤ 2) :
    D.orientedRamsey = Fintype.card V := by
  refine le_antisymm ?_ hD.card_le_orientedRamsey
  have htwo := hD.orientedRamsey_le_two_pow
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hpos
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp h0
    simp
  · have hpow : 2 ^ (Fintype.card V - 1) ≤ Fintype.card V := by
      interval_cases h : Fintype.card V <;> decide
    exact htwo.trans hpow

/-- Unconditional `n ≤ 2` base case of `PolynomialOrientedRamseyQuestion`: for any `n ≤ 2`,
every acyclic digraph on `Fin n` satisfies `(D.orientedRamsey : ℝ) ≤ (n : ℝ) ^ C` for all
`C ≥ 1`. -/
theorem polynomialOrientedRamseyQuestion_base_le_two {n : ℕ} (hn : n ≤ 2)
    {D : Digraph (Fin n)} (hD : D.IsAcyclic) {C : ℝ} (hC : 1 ≤ C) :
    (D.orientedRamsey : ℝ) ≤ (n : ℝ) ^ C := by
  rw [hD.orientedRamsey_eq_card_of_card_le_two (by simpa using hn), Fintype.card_fin]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp only [Nat.cast_zero]
    rw [Real.zero_rpow (by linarith)]
  · have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
    calc
      (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (n : ℝ) ^ C := Real.rpow_le_rpow_of_exponent_le h1 hC

end OpenConjectures

/-! ### 4. Nontrivial Witnesses on `Fin 2` and `Fin 3` -/

section Witnesses

/-- Exact oriented Ramsey number on `Fin 2`: `singleArc.orientedRamsey = 2`. -/
theorem orientedRamsey_singleArc : singleArc.orientedRamsey = 2 :=
  isAcyclic_singleArc.orientedRamsey_eq_card_of_card_le_two (by simp)

/-- Exact oriented Ramsey number on `Fin 3`: the directed `2`-arc path `0 → 1 → 2` has oriented
Ramsey number `3`. -/
theorem orientedRamsey_path_fin_three :
    (ofArcSet ({(0, 1), (1, 2)} : Set (Fin 3 × Fin 3))).orientedRamsey = 3 := by
  let P : Digraph (Fin 3) := ofArcSet {(0, 1), (1, 2)}
  have hP : P.IsAcyclic := by
    refine isAcyclic_iff_exists_linearOrder.mpr ⟨inferInstance, fun u v huv ↦ ?_⟩
    simp only [P, ofArcSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at huv
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  refine le_antisymm (orientedRamsey_le_of_isOrientedRamsey ?_)
    (by simpa using hP.card_le_orientedRamsey)
  rw [isOrientedRamsey_iff]
  intro T hT
  obtain ⟨l, hnodup, -, hlen, hchain⟩ := hT.exists_hamiltonian_chain
  rw [Fintype.card_fin] at hlen
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | l'⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · have hnodup' := hnodup
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true] at hnodup'
    have hab_adj : T.Adj a b := (List.isChain_cons_cons.mp hchain).1
    have hbc_adj : T.Adj b c := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hchain).2).1
    let f : Fin 3 → Fin 3 := fun i ↦ match i with | 0 => a | 1 => b | 2 => c
    refine ⟨⟨⟨f, fun {u v} huv ↦ ?_⟩, fun u v hEq ↦ ?_⟩⟩
    · simp only [ofArcSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at huv
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hab_adj
      · exact hbc_adj
    · fin_cases u <;> fin_cases v
      · rfl
      · exact absurd hEq hnodup'.1.1
      · exact absurd hEq hnodup'.1.2
      · exact absurd hEq.symm hnodup'.1.1
      · rfl
      · exact absurd hEq hnodup'.2.1
      · exact absurd hEq.symm hnodup'.1.2
      · exact absurd hEq.symm hnodup'.2.1
      · rfl
  · simp at hlen

/-- Tightness of Stearns' bound at `n = 3`: the transitive `3`-tournament has oriented Ramsey
number `4 = 2 ^ (3 - 1)`, witnessed by `cycTournamentFinThree`. -/
theorem orientedRamsey_ofLinearOrder_fin_three :
    (ofLinearOrder (inferInstance : LinearOrder (Fin 3))).orientedRamsey = 4 := by
  let T3 : Digraph (Fin 3) := ofLinearOrder (inferInstance : LinearOrder (Fin 3))
  have hT3 : T3.IsAcyclic :=
    (isTournament_ofLinearOrder _).isTrans_iff_irrefl_transGen.mp (isTrans_ofLinearOrder _)
  refine le_antisymm ?_ ?_
  · exact hT3.orientedRamsey_le_two_pow.trans (by simp)
  · change 4 ≤ T3.orientedRamsey
    rw [show (4 : ℕ) = 3 + 1 from rfl, Nat.add_one_le_iff, hT3.lt_orientedRamsey_iff,
      isOrientedRamsey_iff]
    push Not
    refine ⟨cycTournamentFinThree, isTournament_cycTournamentFinThree, fun ⟨f⟩ ↦ ?_⟩
    have h01 : cycTournamentFinThree.Adj (f 0) (f 1) :=
      f.map_adj ((ofLinearOrder_adj _ 0 1).mpr (by decide))
    have h12 : cycTournamentFinThree.Adj (f 1) (f 2) :=
      f.map_adj ((ofLinearOrder_adj _ 1 2).mpr (by decide))
    have h02 : cycTournamentFinThree.Adj (f 0) (f 2) :=
      f.map_adj ((ofLinearOrder_adj _ 0 2).mpr (by decide))
    suffices h : ∀ x0 x1 x2 : Fin 3,
        cycTournamentFinThree.Adj x0 x1 → cycTournamentFinThree.Adj x1 x2 →
          ¬ cycTournamentFinThree.Adj x0 x2 by
      exact h _ _ _ h01 h12 h02
    decide

private lemma not_isAcyclic_cycTournamentFinThree : ¬ cycTournamentFinThree.IsAcyclic := fun h ↦
  h 0 (((TransGen.single (show cycTournamentFinThree.Adj 0 1 from by decide)).tail
    (show cycTournamentFinThree.Adj 1 2 from by decide)).tail
    (show cycTournamentFinThree.Adj 2 0 from by decide))

/-- Non-acyclic digraphs do not admit an oriented Ramsey threshold: `cycTournamentFinThree` fails
`IsOrientedRamsey N` for every `N`. -/
theorem not_isOrientedRamsey_cycTournamentFinThree (N : ℕ) :
    ¬ cycTournamentFinThree.IsOrientedRamsey N := fun h ↦
  not_isAcyclic_cycTournamentFinThree h.isAcyclic

/-- The identity ordering on `Fin 3` is a median order of `cycTournamentFinThree`. -/
theorem isMedianOrder_cycTournamentFinThree_id :
    cycTournamentFinThree.IsMedianOrder (Equiv.refl (Fin 3)) := by
  change cycTournamentFinThree.forwardArcCount (Equiv.refl (Fin 3)) =
    cycTournamentFinThree.maxForwardArcCount
  have hmax : cycTournamentFinThree.maxForwardArcCount = 2 := by
    have hsum := isTournament_cycTournamentFinThree.isLoopless
      |>.maxForwardArcCount_add_feedbackArcNumber_eq_arcCount
    have harc : cycTournamentFinThree.arcCount = 3 :=
      isTournament_cycTournamentFinThree.arcCount_eq_choose_two
    have hpos : 1 ≤ cycTournamentFinThree.feedbackArcNumber :=
      Nat.pos_of_ne_zero fun h0 ↦
        not_isAcyclic_cycTournamentFinThree (feedbackArcNumber_eq_zero_iff.mp h0)
    have hle : 2 ≤ cycTournamentFinThree.maxForwardArcCount := by
      have hfwd : cycTournamentFinThree.forwardArcCount
          (Equiv.refl (Fin 3) : Fin 3 ≃ Fin (Fintype.card (Fin 3))) = 2 := by
        rw [forwardArcCount_eq_card_filter]; decide
      exact hfwd ▸ cycTournamentFinThree.forwardArcCount_le_maxForwardArcCount
        (Equiv.refl (Fin 3) : Fin 3 ≃ Fin (Fintype.card (Fin 3)))
    omega
  rw [hmax, forwardArcCount_eq_card_filter]
  decide

/-- Sharpness of the factor `2` in `IsMedianOrder.le_two_mul_card_inNeighbor_Ico` on
`cycTournamentFinThree`: at `v = 2` and `j = 0`, equality holds (`2 = 2 * 1`). -/
theorem cycTournamentFinThree_median_inNeighbor_sharp :
    ((Equiv.refl (Fin 3) (2 : Fin 3) : ℕ) - 0 = 2) ∧
      (by classical exact #{u : Fin 3 | 0 ≤ (Equiv.refl (Fin 3) u : ℕ) ∧
        (Equiv.refl (Fin 3) u : ℕ) < (Equiv.refl (Fin 3) (2 : Fin 3) : ℕ) ∧
        cycTournamentFinThree.Adj u 2}) = 1 := by
  refine ⟨rfl, ?_⟩
  classical
  convert (by decide : #{u : Fin 3 | 0 ≤ (Equiv.refl (Fin 3) u : ℕ) ∧
    (Equiv.refl (Fin 3) u : ℕ) < (Equiv.refl (Fin 3) (2 : Fin 3) : ℕ) ∧
    cycTournamentFinThree.Adj u 2} = 1)

/-- Sharpness of the factor `2` in `IsMedianOrder.le_two_mul_card_outNeighbor_Ioc` on
`cycTournamentFinThree`: at `v = 0` and `j = 2`, equality holds (`2 = 2 * 1`). -/
theorem cycTournamentFinThree_median_outNeighbor_sharp :
    (2 - (Equiv.refl (Fin 3) (0 : Fin 3) : ℕ) = 2) ∧
      (by classical exact #{u : Fin 3 | (Equiv.refl (Fin 3) (0 : Fin 3) : ℕ) <
        (Equiv.refl (Fin 3) u : ℕ) ∧ (Equiv.refl (Fin 3) u : ℕ) ≤ 2 ∧
        cycTournamentFinThree.Adj 0 u}) = 1 := by
  refine ⟨rfl, ?_⟩
  classical
  convert (by decide : #{u : Fin 3 | (Equiv.refl (Fin 3) (0 : Fin 3) : ℕ) <
    (Equiv.refl (Fin 3) u : ℕ) ∧ (Equiv.refl (Fin 3) u : ℕ) ≤ 2 ∧
    cycTournamentFinThree.Adj 0 u} = 1)

/-- Sharpness of the `IsMedianOrder` hypothesis in `le_two_mul_card_inNeighbor_Ico`: the
non-median ordering `Equiv.swap 1 2` of `cycTournamentFinThree` fails the halving bound at
`v = 1`, `j = 1`. -/
theorem exists_fin_three_not_isMedianOrder_inNeighbor_fails :
    ∃ σ : Fin 3 ≃ Fin (Fintype.card (Fin 3)),
      ¬ cycTournamentFinThree.IsMedianOrder σ ∧
      1 ≤ (σ (1 : Fin 3) : ℕ) ∧
      2 * (by classical exact #{u : Fin 3 | 1 ≤ (σ u : ℕ) ∧
        (σ u : ℕ) < (σ (1 : Fin 3) : ℕ) ∧ cycTournamentFinThree.Adj u 1}) <
        (σ (1 : Fin 3) : ℕ) - 1 := by
  let σ : Fin 3 ≃ Fin (Fintype.card (Fin 3)) := Equiv.swap (1 : Fin 3) 2
  refine ⟨σ, ?_, by decide, ?_⟩
  · intro hmed
    have h1 : cycTournamentFinThree.forwardArcCount σ = 1 := by
      rw [forwardArcCount_eq_card_filter]; decide
    have hmed' : cycTournamentFinThree.forwardArcCount (Equiv.refl (Fin 3)) =
        cycTournamentFinThree.maxForwardArcCount := isMedianOrder_cycTournamentFinThree_id
    have h2 : 2 ≤ cycTournamentFinThree.maxForwardArcCount := by
      rw [← hmed', forwardArcCount_eq_card_filter]; decide
    change cycTournamentFinThree.forwardArcCount σ =
      cycTournamentFinThree.maxForwardArcCount at hmed
    omega
  · classical
    convert (by decide : 2 * #{u : Fin 3 | 1 ≤ (σ u : ℕ) ∧
      (σ u : ℕ) < (σ (1 : Fin 3) : ℕ) ∧ cycTournamentFinThree.Adj u 1} < (σ (1 : Fin 3) : ℕ) - 1)

end Witnesses

end Digraph
