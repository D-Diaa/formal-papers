module

public import PaperLib.Combinatorics.SimpleGraph.MixedDimer
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases

/-!
# Weighted Enumeration and $D$-Labelings for Mixed Dimer Covers

This module extends `PaperLib.Combinatorics.SimpleGraph.MixedDimer` with:

1. **Edge-weighted mixed dimer enumeration**: For any commutative monoid `R`, edge weight
   function `w : G.edgeSet → R`, and mixed dimer cover `D : G.MixedDimerCover d`, the weight
   `D.weight w := ∏ e : G.edgeSet, w e ^ D.mult e`, together with the weighted sum
   `G.weightedMixedDimerSum d w := ∑ D : G.MixedDimerCover d, D.weight w` (for `R` a commutative
   semiring), functoriality under graph isomorphisms, and specialization `w ≡ 1` recovering
   `Fintype.card (G.MixedDimerCover d)`.
2. **$D$-labelings on graphs**: Given a `1`-dimer cover (perfect matching) `M : G.MixedDimerCover
   (fun _ ↦ 1)`, a vertex weight function `d : V → ℕ` is an `M`-labeling (`SimpleGraph.IsDLabeling
   G M d`) if `d u = d v` whenever `{u, v}` is an active edge of `M` (`M.mult ⟨s(u, v), huv⟩ = 1`).
   Every `M`-labeling admits a canonical mixed dimer cover `IsDLabeling.canonicalCover` assigning
   multiplicity `d u` to each active edge of `M` and `0` to all other edges, proving
   `Nonempty (G.MixedDimerCover d)`.

All results are proved under standard Lean axioms.

## Main declarations

- `SimpleGraph.MixedDimerCover.weight`, `SimpleGraph.MixedDimerCover.weight_def`,
  `SimpleGraph.MixedDimerCover.weight_one`,
  `SimpleGraph.Iso.mixedDimerCoverEquiv_weight`,
  `SimpleGraph.weightedMixedDimerSum`, `SimpleGraph.weightedMixedDimerSum_def`,
  `SimpleGraph.weightedMixedDimerSum_one`,
  `SimpleGraph.Iso.weightedMixedDimerSum_eq`.
- `SimpleGraph.IsDLabeling`, `SimpleGraph.isDLabeling_def`, `SimpleGraph.isDLabeling_iff`,
  `SimpleGraph.IsDLabeling.canonicalCover`,
  `SimpleGraph.IsDLabeling.canonicalCover_mult`,
  `SimpleGraph.IsDLabeling.nonempty_mixedDimerCover`.
- `SimpleGraph.isDLabeling_cycleGraph_four_witness`: concrete positive and negative witnesses on
  `cycleGraph 4`.
-/

@[expose] public section

namespace SimpleGraph

section Weighted

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
  [∀ v, Fintype (G.incidenceSet v)] [∀ w, Fintype (H.incidenceSet w)]

namespace MixedDimerCover

/-- The edge-weight monomial `∏ e : G.edgeSet, w e ^ D.mult e` of a mixed dimer cover `D`. -/
def weight {R : Type*} [CommMonoid R] [Fintype G.edgeSet] {d : V → ℕ}
    (D : G.MixedDimerCover d) (w : G.edgeSet → R) : R :=
  ∏ e : G.edgeSet, w e ^ D.mult e

/-- Definitional unfolding of `SimpleGraph.MixedDimerCover.weight`. -/
theorem weight_def {R : Type*} [CommMonoid R] [Fintype G.edgeSet] {d : V → ℕ}
    (D : G.MixedDimerCover d) (w : G.edgeSet → R) :
    D.weight w = ∏ e : G.edgeSet, w e ^ D.mult e := rfl

/-- Under unit edge weights `w ≡ 1`, every mixed dimer cover has weight `1`. -/
@[simp]
theorem weight_one {R : Type*} [CommMonoid R] [Fintype G.edgeSet] {d : V → ℕ}
    (D : G.MixedDimerCover d) : D.weight (fun _ ↦ (1 : R)) = 1 := by
  simp [weight_def]

end MixedDimerCover

/-- Transport along a graph isomorphism `e : G ≃g H` preserves mixed dimer weights. -/
theorem Iso.mixedDimerCoverEquiv_weight {R : Type*} [CommMonoid R]
    [Fintype G.edgeSet] [Fintype H.edgeSet]
    (e : G ≃g H) (d : W → ℕ) (w : H.edgeSet → R)
    (D : G.MixedDimerCover (d ∘ e)) :
    (Iso.mixedDimerCoverEquiv e d D).weight w =
      D.weight (fun edgeG ↦ w (Iso.mapEdgeSet e edgeG)) := by
  simp only [MixedDimerCover.weight_def]
  refine (Fintype.prod_equiv (Iso.mapEdgeSet e).symm _ _ fun edgeH ↦ ?_)
  rw [Iso.mixedDimerCoverEquiv_apply_mult, (Iso.mapEdgeSet e).apply_symm_apply]

/-- The weighted sum `∑ D : G.MixedDimerCover d, D.weight w` over all mixed dimer covers of a
finite graph `G`. -/
noncomputable def weightedMixedDimerSum {R : Type*} [CommSemiring R]
    (G : SimpleGraph V) [∀ v, Fintype (G.incidenceSet v)]
    [Finite V] [Fintype G.edgeSet] (d : V → ℕ) (w : G.edgeSet → R) : R :=
  ∑ D : G.MixedDimerCover d, D.weight w

/-- Definitional unfolding of `SimpleGraph.weightedMixedDimerSum`. -/
theorem weightedMixedDimerSum_def {R : Type*} [CommSemiring R]
    (G : SimpleGraph V) [∀ v, Fintype (G.incidenceSet v)]
    [Finite V] [Fintype G.edgeSet] (d : V → ℕ) (w : G.edgeSet → R) :
    G.weightedMixedDimerSum d w = ∑ D : G.MixedDimerCover d, D.weight w := rfl

/-- Under unit edge weights `w ≡ 1`, `weightedMixedDimerSum` counts mixed dimer covers. -/
@[simp]
theorem weightedMixedDimerSum_one {R : Type*} [CommSemiring R]
    (G : SimpleGraph V) [∀ v, Fintype (G.incidenceSet v)]
    [Finite V] [Fintype G.edgeSet] (d : V → ℕ) :
    G.weightedMixedDimerSum d (fun _ ↦ (1 : R)) = Fintype.card (G.MixedDimerCover d) := by
  simp [weightedMixedDimerSum_def]

/-- Graph isomorphisms preserve weighted mixed dimer sums. -/
theorem Iso.weightedMixedDimerSum_eq {R : Type*} [CommSemiring R]
    [Finite V] [Fintype G.edgeSet] [Finite W] [Fintype H.edgeSet]
    (e : G ≃g H) (d : W → ℕ) (w : H.edgeSet → R) :
    G.weightedMixedDimerSum (d ∘ e) (fun edgeG ↦ w (Iso.mapEdgeSet e edgeG)) =
      H.weightedMixedDimerSum d w := by
  simp only [weightedMixedDimerSum_def]
  exact Fintype.sum_equiv (Iso.mixedDimerCoverEquiv e d) _ _
    fun D ↦ (Iso.mixedDimerCoverEquiv_weight e d w D).symm

end Weighted

section DLabeling

variable {V : Type*} (G : SimpleGraph V) [∀ v, Fintype (G.incidenceSet v)]

/-- Given a `1`-dimer cover (perfect matching) `M` of `G`, a vertex weight function `d : V → ℕ`
is an **`M`-labeling** (`IsDLabeling G M d`) if `d u = d v` whenever `{u, v}` is an active edge
of `M`. -/
def IsDLabeling (M : G.MixedDimerCover (fun _ ↦ 1)) (d : V → ℕ) : Prop :=
  ∀ {u v : V} (huv : G.Adj u v), M.mult ⟨s(u, v), huv⟩ = 1 → d u = d v

/-- Definitional unfolding of `SimpleGraph.IsDLabeling`. -/
theorem isDLabeling_def (M : G.MixedDimerCover (fun _ ↦ 1)) (d : V → ℕ) :
    IsDLabeling G M d ↔
      ∀ {u v : V} (huv : G.Adj u v), M.mult ⟨s(u, v), huv⟩ = 1 → d u = d v := Iff.rfl

/-- Edge-quantified characterization of `SimpleGraph.IsDLabeling`. -/
theorem isDLabeling_iff (M : G.MixedDimerCover (fun _ ↦ 1)) (d : V → ℕ) :
    IsDLabeling G M d ↔
      ∀ {u v : V} (e : G.edgeSet), u ∈ (e : Sym2 V) → v ∈ (e : Sym2 V) →
        M.mult e = 1 → d u = d v := by
  constructor
  · intro hM u v ⟨x, hx⟩ hu hv he
    induction x using Sym2.ind with
    | _ a b =>
      rw [Sym2.mem_iff] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · rfl
      · exact hM hx he
      · exact (hM hx he).symm
      · rfl
  · intro hM u v huv he
    exact hM ⟨s(u, v), huv⟩ (Sym2.mem_mk_left u v) (Sym2.mem_mk_right u v) he

/-- Auxiliary symmetric edge multiplicity function for `IsDLabeling.canonicalCover`. -/
noncomputable def IsDLabeling.canonicalMult {G : SimpleGraph V} [∀ v, Fintype (G.incidenceSet v)]
    {M : G.MixedDimerCover (fun _ ↦ 1)} {d : V → ℕ} (hM : IsDLabeling G M d) :
    Sym2 V → ℕ :=
  Sym2.lift ⟨fun u v ↦
    @dite ℕ (G.Adj u v) (Classical.propDecidable _)
      (fun huv ↦ M.mult ⟨s(u, v), huv⟩ * d u) (fun _ ↦ 0),
    fun u v ↦ by
      dsimp only
      by_cases huv : G.Adj u v
      · have hvu : G.Adj v u := huv.symm
        rw [dite_eq_left huv, dite_eq_left hvu]
        have hsym : (⟨s(u, v), huv⟩ : G.edgeSet) = ⟨s(v, u), hvu⟩ := Subtype.ext Sym2.eq_swap
        rw [hsym]
        rcases M.mult_eq_zero_or_one ⟨s(v, u), hvu⟩ with h0 | h1
        · simp [h0]
        · rw [h1, one_mul, one_mul, hM huv (hsym ▸ h1)]
      · have hvu : ¬ G.Adj v u := fun h ↦ huv h.symm
        rw [dite_eq_right huv, dite_eq_right hvu]⟩

@[simp]
theorem IsDLabeling.canonicalMult_mk {G : SimpleGraph V} [∀ v, Fintype (G.incidenceSet v)]
    {M : G.MixedDimerCover (fun _ ↦ 1)} {d : V → ℕ} (hM : IsDLabeling G M d)
    {u v : V} (huv : G.Adj u v) :
    hM.canonicalMult s(u, v) = M.mult ⟨s(u, v), huv⟩ * d u :=
  dite_eq_left huv

/-- Canonical mixed dimer cover associated to an `M`-labeling `d`: each active edge `{u, v}` of
the `1`-dimer cover `M` receives multiplicity `d u` (`= d v`), and all other edges receive `0`. -/
noncomputable def IsDLabeling.canonicalCover {G : SimpleGraph V} [∀ v, Fintype (G.incidenceSet v)]
    {M : G.MixedDimerCover (fun _ ↦ 1)} {d : V → ℕ} (hM : IsDLabeling G M d) :
    G.MixedDimerCover d where
  mult e := hM.canonicalMult e.1
  sum_incidence v := by
    have hterm : ∀ e : G.incidenceSet v,
        hM.canonicalMult e.1 = M.mult ⟨e.1, G.incidenceSet_subset v e.2⟩ * d v := by
      rintro ⟨x, ⟨hab, hv⟩⟩
      induction x using Sym2.ind with
      | _ a b =>
        rcases Sym2.mem_iff.mp hv with rfl | rfl
        · exact hM.canonicalMult_mk hab
        · have hsym : (⟨s(a, v), hab⟩ : G.edgeSet) = ⟨s(v, a), hab.symm⟩ :=
            Subtype.ext Sym2.eq_swap
          have hswap : hM.canonicalMult s(a, v) = hM.canonicalMult s(v, a) :=
            congrArg hM.canonicalMult Sym2.eq_swap
          rw [hswap, hM.canonicalMult_mk hab.symm, hsym]
    simp_rw [hterm]
    rw [← Finset.sum_mul, M.sum_incidence_eq v, one_mul]

/-- Multiplicity formula for `IsDLabeling.canonicalCover` on an edge `{u, v}`. -/
@[simp]
theorem IsDLabeling.canonicalCover_mult {G : SimpleGraph V} [∀ v, Fintype (G.incidenceSet v)]
    {M : G.MixedDimerCover (fun _ ↦ 1)} {d : V → ℕ} (hM : IsDLabeling G M d)
    {u v : V} (huv : G.Adj u v) :
    (hM.canonicalCover).mult ⟨s(u, v), huv⟩ = M.mult ⟨s(u, v), huv⟩ * d u :=
  hM.canonicalMult_mk huv

/-- Every `M`-labeling admits at least one mixed dimer cover. -/
theorem IsDLabeling.nonempty_mixedDimerCover {G : SimpleGraph V} [∀ v, Fintype (G.incidenceSet v)]
    {M : G.MixedDimerCover (fun _ ↦ 1)} {d : V → ℕ} (hM : IsDLabeling G M d) :
    Nonempty (G.MixedDimerCover d) :=
  ⟨hM.canonicalCover⟩

private lemma cycleGraph_four_sub_ne_add (v : Fin 4) : v - 1 ≠ v + 1 := by
  fin_cases v <;> decide

private lemma cycleGraph_four_pair_sum (v : Fin 4) :
    (if s(v, v - 1) = s((0 : Fin 4), 1) ∨ s(v, v - 1) = s((2 : Fin 4), 3) then 1 else 0) +
    (if s(v, v + 1) = s((0 : Fin 4), 1) ∨ s(v, v + 1) = s((2 : Fin 4), 3) then 1 else 0) = 1 := by
  fin_cases v <;> decide

/-- Concrete positive and negative `IsDLabeling` witnesses on `cycleGraph 4`. -/
theorem isDLabeling_cycleGraph_four_witness :
    ∃ (M : (cycleGraph 4).MixedDimerCover (fun _ ↦ 1)),
      IsDLabeling (cycleGraph 4) M ![3, 3, 5, 5] ∧
      ¬ IsDLabeling (cycleGraph 4) M ![3, 4, 5, 5] := by
  classical
  have hadj : ∀ v : Fin 4, (cycleGraph 4).Adj v (v - 1) ∧ (cycleGraph 4).Adj v (v + 1) := fun v ↦
    ⟨cycleGraph_adj.mpr (Or.inl (by simp)), cycleGraph_adj.mpr (Or.inr (by simp))⟩
  let f : (cycleGraph 4).edgeSet → ℕ := fun e ↦ if e.1 = s(0, 1) ∨ e.1 = s(2, 3) then 1 else 0
  let M : (cycleGraph 4).MixedDimerCover (fun _ ↦ 1) :=
    { mult := f
      sum_incidence := fun v ↦ by
        let e₁ : (cycleGraph 4).incidenceSet v :=
          ⟨s(v, v - 1), (cycleGraph 4).mk'_mem_incidenceSet_left_iff.mpr (hadj v).1⟩
        let e₂ : (cycleGraph 4).incidenceSet v :=
          ⟨s(v, v + 1), (cycleGraph 4).mk'_mem_incidenceSet_left_iff.mpr (hadj v).2⟩
        have heq_univ : (Finset.univ : Finset ((cycleGraph 4).incidenceSet v)) = {e₁, e₂} := by
          ext ⟨x, ⟨hab, hv⟩⟩
          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
          have hnb : ∀ y : Fin 4, (cycleGraph 4).Adj v y → y = v - 1 ∨ y = v + 1 := fun y hy ↦ by
            rw [← mem_neighborSet, cycleGraph_neighborSet] at hy; exact hy
          induction x using Sym2.ind with
          | _ a b =>
            rcases Sym2.mem_iff.mp hv with rfl | rfl
            · rcases hnb b hab with rfl | rfl <;> [left; right] <;> rfl
            · rcases hnb a hab.symm with rfl | rfl <;> [left; right] <;>
                exact Subtype.ext Sym2.eq_swap
        have hne_e : e₁ ≠ e₂ := fun h ↦ by
          rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨_, h'⟩ | ⟨h', _⟩
          · exact cycleGraph_four_sub_ne_add v h'
          · exact (hadj v).2.ne h'
        rw [heq_univ, Finset.sum_pair hne_e]
        exact cycleGraph_four_pair_sum v }
  refine ⟨M, fun {u v} huv h1 ↦ ?_, fun hbad ↦ ?_⟩
  · change f ⟨s(u, v), huv⟩ = 1 at h1
    fin_cases u <;> fin_cases v <;> simp [f] at h1 <;> rfl
  · have h01 : (cycleGraph 4).Adj 0 1 := by decide
    have hm01 : M.mult ⟨s(0, 1), h01⟩ = 1 := by simp [M, f]
    have heq := hbad h01 hm01
    exact absurd heq (by decide)

end DLabeling

end SimpleGraph
