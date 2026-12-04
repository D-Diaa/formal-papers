module

public import PaperLib.Combinatorics.SimpleGraph.GraphDecomposition.Basic
public import PaperLib.NumberTheory.PseudoCographsPolar.UnitaryCayley

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Even
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multigraph Tensor Products, Bipartite Splitting, and Wreath-Edgeless Lifts

This module defines the tensor product `M.tensorSimple H` of a loopless multigraph `M` with a
simple graph `H` and the wreath-edgeless lift `M.wreathBot t`, proves bipartite tensor-product
splitting into two vertex-disjoint copies along `× K_2`, establishes tensor doubling of paths and
even-length cycles along `× K_2`, and proves the general tensor-product lifting theorem
(`M.tensorSimple H` inherits `(k; 2 * m * p, 2 * m * q)`-decompositions for even `k`).

## Main definitions

* `PaperLib.SimpleGraph.MultiGraph.tensorSimple`: tensor product of a multigraph with a simple
  graph.
* `PaperLib.SimpleGraph.MultiGraph.wreathBot`: wreath-edgeless multigraph lift `M ∘ K̄_t`.

## Main results

* `PaperLib.SimpleGraph.MultiGraph.tensorSimple_mult_pair`,
  `PaperLib.SimpleGraph.MultiGraph.tensorSimple_ofSimpleGraph`,
  `PaperLib.SimpleGraph.MultiGraph.tensorSimple_fold`,
  `PaperLib.SimpleGraph.MultiGraph.tensorSimple_mapEmb`,
  `PaperLib.SimpleGraph.MultiGraph.tensorSimple_topFinTwo_of_bipartite`: algebraic and bipartite
  splitting properties of `tensorSimple`.
* `PaperLib.SimpleGraph.MultiGraph.pathMultiGraph_tensorSimple_topFinTwo`,
  `PaperLib.SimpleGraph.MultiGraph.cycleMultiGraph_tensorSimple_topFinTwo`,
  `PaperLib.SimpleGraph.MultiGraph.HasPathCycleDecomp.tensorSimple_topFinTwo`,
  `PaperLib.SimpleGraph.MultiGraph.HasPathCycleDecomp.tensorSimple`: path/cycle doubling along
  `× K_2` and general tensor-product lifting.
* `PaperLib.SimpleGraph.MultiGraph.wreathBot_mult_pair`,
  `PaperLib.SimpleGraph.MultiGraph.wreathBot_ofSimpleGraph`,
  `PaperLib.SimpleGraph.MultiGraph.wreathBot_fold`: basic properties of `wreathBot`.

## References

* R. Hammack, W. Imrich, and S. Klavžar, *Handbook of Product Graphs*, 2nd ed., CRC Press (2011),
  DOI `10.1201/b10959`.
* J. A. Bondy and U. S. R. Murty, *Graph Theory*, Graduate Texts in Mathematics **244**, Springer
  (2008), DOI `10.1007/978-1-84628-970-5`.
* G. Sabidussi, *The composition of graphs*, Duke Math. J. **26** (1959), 693–696,
  DOI `10.1215/s0012-7094-59-02667-5`.
* M. Tarsi, *Decomposition of a complete multigraph into simple paths: Nonbalanced handcuffed
  designs*, J. Combin. Theory Ser. A **34** (1983), 60–70, DOI `10.1016/0097-3165(83)90040-7`.
* B. Alspach and H. Gavlas, *Cycle decompositions of $K_n$ and $K_n - I$*, J. Combin. Theory Ser. B
  **81** (2001), 77–99, DOI `10.1006/jctb.2000.1996`.
* D. Bryant, D. Horsley, and W. Pettersson, *Cycle decompositions V: Complete graphs into cycles of
  arbitrary lengths*, Proc. Lond. Math. Soc. **108** (2014), 1153–1192,
  DOI `10.1112/plms/pdt051`.
-/

public section

open Finset

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

namespace MultiGraph

section TensorAndWreath

variable {V W : Type*}

/-- The tensor product of a multigraph `M` on `V` with a simple graph `H` on `W`: the multiplicity
of `s((u₁, w₁), (u₂, w₂))` is `M.mult s(u₁, u₂)` if `H.Adj w₁ w₂`, and `0` otherwise. -/
noncomputable def tensorSimple (M : MultiGraph V) (H : SimpleGraph W) : MultiGraph (V × W) where
  mult e := by
    classical
    exact e.lift
      ⟨fun x y ↦ if H.Adj x.2 y.2 then M.mult s(x.1, y.1) else 0,
       fun x y ↦ by
         have hadj : H.Adj x.2 y.2 ↔ H.Adj y.2 x.2 := H.adj_comm x.2 y.2
         simp [hadj, Sym2.eq_swap]⟩
  loopless x := by
    classical
    change (if H.Adj x.2 x.2 then M.mult s(x.1, x.1) else 0) = 0
    simp

@[simp, grind =]
theorem tensorSimple_mult_pair (M : MultiGraph V) (H : SimpleGraph W) [DecidableRel H.Adj]
    (x y : V × W) :
    (M.tensorSimple H).mult s(x, y) = if H.Adj x.2 y.2 then M.mult s(x.1, y.1) else 0 := by
  classical
  simp only [tensorSimple, Sym2.lift_mk]
  split_ifs <;> rfl

@[simp]
theorem tensorSimple_zero (H : SimpleGraph W) :
    (0 : MultiGraph V).tensorSimple H = 0 := by
  classical
  ext e
  induction e using Sym2.ind with
  | _ x y => simp

@[simp]
theorem tensorSimple_add (M₁ M₂ : MultiGraph V) (H : SimpleGraph W) :
    (M₁ + M₂).tensorSimple H = M₁.tensorSimple H + M₂.tensorSimple H := by
  classical
  ext e
  induction e using Sym2.ind with
  | _ x y =>
    simp only [add_mult, tensorSimple_mult_pair]
    split_ifs <;> simp

@[simp]
theorem tensorSimple_scale (k : ℕ) (M : MultiGraph V) (H : SimpleGraph W) :
    (M.scale k).tensorSimple H = (M.tensorSimple H).scale k := by
  classical
  ext e
  induction e using Sym2.ind with
  | _ x y =>
    simp only [scale_mult, tensorSimple_mult_pair]
    split_ifs <;> simp

@[simp]
theorem tensorSimple_sum {ι : Type*} (s : Finset ι) (f : ι → MultiGraph V) (H : SimpleGraph W) :
    (∑ i ∈ s, f i).tensorSimple H = ∑ i ∈ s, (f i).tensorSimple H := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

theorem tensorSimple_ofSimpleGraph (G : SimpleGraph V) (H : SimpleGraph W) :
    (ofSimpleGraph G).tensorSimple H = ofSimpleGraph (G.tensorProd H) := by
  classical
  ext e
  induction e using Sym2.ind with
  | _ x y =>
    simp only [tensorSimple_mult_pair, ofSimpleGraph_mult_pair, SimpleGraph.tensorProd_adj]
    split_ifs <;> tauto

theorem tensorSimple_fold (G : SimpleGraph V) (H : SimpleGraph W) (k : ℕ) :
    (fold G k).tensorSimple H = fold (G.tensorProd H) k := by
  rw [fold_def, tensorSimple_scale, tensorSimple_ofSimpleGraph, ← fold_def]

theorem tensorSimple_mapEmb {U : Type*} (f : V ↪ U) (M : MultiGraph V) (H : SimpleGraph W) :
    (M.mapEmb f).tensorSimple H =
      (M.tensorSimple H).mapEmb (f.prodMap (Function.Embedding.refl W)) := by
  classical
  ext e
  induction e using Sym2.ind with
  | _ x y =>
    rcases x with ⟨u₁, w₁⟩
    rcases y with ⟨u₂, w₂⟩
    simp only [tensorSimple_mult_pair]
    by_cases h1 : ∃ v₁, f v₁ = u₁
    · by_cases h2 : ∃ v₂, f v₂ = u₂
      · obtain ⟨v₁, rfl⟩ := h1
        obtain ⟨v₂, rfl⟩ := h2
        have hpair : s((f v₁, w₁), (f v₂, w₂)) =
            s((v₁, w₁), (v₂, w₂)).map (f.prodMap (Function.Embedding.refl W)) := rfl
        rw [hpair, mapEmb_mult_map, tensorSimple_mult_pair, mapEmb_mult_pair_apply]
      · have hne1 : ¬ ∃ p : Sym2 V, p.map f = s(u₁, u₂) := by
          rintro ⟨p, hp⟩
          induction p using Sym2.ind with
          | _ a b =>
            rw [Sym2.map_mk] at hp
            simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hp
            rcases hp with ⟨_, hb⟩ | ⟨hb, _⟩
            · exact h2 ⟨b, hb⟩
            · exact h2 ⟨a, hb⟩
        have hne2 : ¬ ∃ p : Sym2 (V × W),
            p.map (f.prodMap (Function.Embedding.refl W)) = s((u₁, w₁), (u₂, w₂)) := by
          rintro ⟨p, hp⟩
          induction p using Sym2.ind with
          | _ a b =>
            rw [Sym2.map_mk, Sym2.eq, Sym2.rel_iff'] at hp
            cases hp with
            | inl h => exact h2 ⟨b.1, (Prod.mk.inj (Prod.mk.inj h).2).1⟩
            | inr h => exact h2 ⟨a.1, (Prod.mk.inj (Prod.mk.inj h).1).1⟩
        rw [mapEmb_mult_of_not_mem _ _ hne1, mapEmb_mult_of_not_mem _ _ hne2]
        simp
    · have hne1 : ¬ ∃ p : Sym2 V, p.map f = s(u₁, u₂) := by
        rintro ⟨p, hp⟩
        induction p using Sym2.ind with
        | _ a b =>
          rw [Sym2.map_mk] at hp
          simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hp
          rcases hp with ⟨ha, _⟩ | ⟨_, ha⟩
          · exact h1 ⟨a, ha⟩
          · exact h1 ⟨b, ha⟩
      have hne2 : ¬ ∃ p : Sym2 (V × W),
          p.map (f.prodMap (Function.Embedding.refl W)) = s((u₁, w₁), (u₂, w₂)) := by
        rintro ⟨p, hp⟩
        induction p using Sym2.ind with
        | _ a b =>
          rw [Sym2.map_mk, Sym2.eq, Sym2.rel_iff'] at hp
          cases hp with
          | inl h => exact h1 ⟨a.1, (Prod.mk.inj (Prod.mk.inj h).1).1⟩
          | inr h => exact h1 ⟨b.1, (Prod.mk.inj (Prod.mk.inj h).2).1⟩
      rw [mapEmb_mult_of_not_mem _ _ hne1, mapEmb_mult_of_not_mem _ _ hne2]
      simp

/-- **Bipartite tensor-product splitting**: if `M` has a proper `2`-coloring `c : V → Bool`, then
`M.tensorSimple (⊤ : SimpleGraph (Fin 2))` splits into two vertex-disjoint copies of `M`. -/
theorem tensorSimple_topFinTwo_of_bipartite {M : MultiGraph V} (c : V → Bool)
    (hc : ∀ u v : V, M.mult s(u, v) ≠ 0 → c u ≠ c v) :
    ∃ (e₀ e₁ : V ↪ V × Fin 2),
      M.tensorSimple (⊤ : SimpleGraph (Fin 2)) = M.mapEmb e₀ + M.mapEmb e₁ := by
  classical
  let f₀ : V → Fin 2 := fun v ↦ if c v then 0 else 1
  let f₁ : V → Fin 2 := fun v ↦ if c v then 1 else 0
  let e₀ : V ↪ V × Fin 2 := ⟨fun v ↦ (v, f₀ v), fun _ _ h ↦ (Prod.mk.inj h).1⟩
  let e₁ : V ↪ V × Fin 2 := ⟨fun v ↦ (v, f₁ v), fun _ _ h ↦ (Prod.mk.inj h).1⟩
  have hval : ∀ (g : V → Fin 2) (e : V ↪ V × Fin 2), (∀ v, e v = (v, g v)) →
      ∀ (u v : V) (a b : Fin 2),
      (M.mapEmb e).mult s((u, a), (v, b)) =
        if a = g u ∧ b = g v then M.mult s(u, v) else 0 := by
    intro g e he u v a b
    by_cases h : a = g u ∧ b = g v
    · simp only [h, and_self, ↓reduceIte]
      rcases h with ⟨rfl, rfl⟩
      rw [← he u, ← he v, mapEmb_mult_pair_apply]
    · simp only [h, ↓reduceIte]
      apply mapEmb_mult_of_not_mem
      rintro ⟨q, hq⟩
      induction q using Sym2.ind with
      | _ r s =>
        rw [Sym2.map_mk, he r, he s] at hq
        simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hq
        rcases hq with ⟨⟨rfl, ha⟩, ⟨rfl, hb⟩⟩ | ⟨⟨rfl, ha⟩, ⟨rfl, hb⟩⟩
        · exact h ⟨ha.symm, hb.symm⟩
        · exact h ⟨hb.symm, ha.symm⟩
  refine ⟨e₀, e₁, ?_⟩
  ext p
  induction p using Sym2.ind with
  | _ x y =>
    rcases x with ⟨u, a⟩
    rcases y with ⟨v, b⟩
    rw [add_mult, tensorSimple_mult_pair, hval f₀ e₀ (fun _ ↦ rfl), hval f₁ e₁ (fun _ ↦ rfl)]
    simp only [SimpleGraph.top_adj]
    by_cases hM : M.mult s(u, v) = 0
    · simp [hM]
    · have hcu := hc u v hM
      cases hu : c u <;> cases hv : c v
      · rw [hu, hv] at hcu; exact absurd rfl hcu
      · fin_cases a <;> fin_cases b <;> simp [f₀, f₁, hu, hv]
      · fin_cases a <;> fin_cases b <;> simp [f₀, f₁, hu, hv]
      · rw [hu, hv] at hcu; exact absurd rfl hcu

/-- Tensoring a path `P_k` with `K_2` yields two vertex-disjoint copies of `P_k`. -/
theorem pathMultiGraph_tensorSimple_topFinTwo (k : ℕ) :
    HasPathCycleDecomp ((pathMultiGraph k).tensorSimple (⊤ : SimpleGraph (Fin 2))) k 2 0 := by
  classical
  obtain ⟨e₀, e₁, heq⟩ := tensorSimple_topFinTwo_of_bipartite
    (M := pathMultiGraph k) (fun i ↦ decide (Even (i : ℕ))) (by
      intro u v hne
      have hadj : (pathGraph (k + 1)).Adj u v := by
        by_contra hn
        apply hne
        rw [pathMultiGraph_def, ofSimpleGraph_mult_pair]
        simp [hn]
      rw [pathGraph_adj] at hadj
      have hpar : Even (u : ℕ) ↔ ¬ Even (v : ℕ) := by
        rcases hadj with h | h <;> rw [← h] <;> simp [Nat.even_add_one]
      intro heq
      have hiff : Even (u : ℕ) ↔ Even (v : ℕ) := by
        simpa [decide_eq_decide] using heq
      tauto)
  rw [heq]
  have h1 : HasPathCycleDecomp ((pathMultiGraph k).mapEmb e₀) k 1 0 :=
    ⟨fun _ ↦ (pathMultiGraph k).mapEmb e₀, Fin.elim0, fun _ ↦ ⟨e₀, rfl⟩, fun j ↦ j.elim0, by simp⟩
  have h2 : HasPathCycleDecomp ((pathMultiGraph k).mapEmb e₁) k 1 0 :=
    ⟨fun _ ↦ (pathMultiGraph k).mapEmb e₁, Fin.elim0, fun _ ↦ ⟨e₁, rfl⟩, fun j ↦ j.elim0, by simp⟩
  exact h1.add h2

/-- Tensoring an even-length cycle `C_k` (`Even k`, `3 ≤ k`) with `K_2` yields two vertex-disjoint
copies of `C_k`. -/
theorem cycleMultiGraph_tensorSimple_topFinTwo {k : ℕ} (hk : 3 ≤ k) (heven : Even k) :
    HasPathCycleDecomp ((cycleMultiGraph k).tensorSimple (⊤ : SimpleGraph (Fin 2))) k 0 2 := by
  classical
  obtain ⟨e₀, e₁, heq⟩ := tensorSimple_topFinTwo_of_bipartite
    (M := cycleMultiGraph k) (fun i ↦ decide (Even (i : ℕ))) (by
      intro u v hne
      have hadj : (cycleGraph k).Adj u v := by
        by_contra hn
        apply hne
        rw [cycleMultiGraph_def, ofSimpleGraph_mult_pair]
        simp [hn]
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
      rw [SimpleGraph.cycleGraph_adj] at hadj
      obtain ⟨r, hr⟩ := heven
      have hsub : ∀ a b : Fin (m + 3), (a - b : Fin (m + 3)) = 1 →
          (Even (a : ℕ) ↔ ¬ Even (b : ℕ)) := by
        intro a b hab
        have hval := congrArg Fin.val hab
        have ha_lt := a.isLt
        have hb_lt := b.isLt
        rw [Fin.val_sub] at hval
        have hone : ((1 : Fin (m + 3)) : ℕ) = 1 := rfl
        rw [hone] at hval
        by_cases hle : (b : ℕ) ≤ (a : ℕ)
        · have hmod : (m + 3 - (b : ℕ) + (a : ℕ)) % (m + 3) = (a : ℕ) - (b : ℕ) := by
            have h1 : m + 3 - (b : ℕ) + (a : ℕ) = (m + 3) + ((a : ℕ) - (b : ℕ)) := by omega
            rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [hmod] at hval
          have h1 : (a : ℕ) = (b : ℕ) + 1 := by omega
          rw [h1]; simp [Nat.even_add_one]
        · have hmod : (m + 3 - (b : ℕ) + (a : ℕ)) % (m + 3) = m + 3 - (b : ℕ) + (a : ℕ) :=
            Nat.mod_eq_of_lt (by omega)
          rw [hmod] at hval
          have h1 : (b : ℕ) = m + 2 ∧ (a : ℕ) = 0 := by omega
          rcases h1 with ⟨hb, ha⟩
          rw [ha, hb]
          have : ¬ Even (m + 2) := by rw [Nat.even_iff]; omega
          simp [this]
      have hpar : Even (u : ℕ) ↔ ¬ Even (v : ℕ) := by
        rcases hadj with h | h
        · exact hsub u v h
        · exact (hsub v u h).symm.not_right
      intro heq
      have hiff : Even (u : ℕ) ↔ Even (v : ℕ) := by
        simpa [decide_eq_decide] using heq
      tauto)
  rw [heq]
  have h1 : HasPathCycleDecomp ((cycleMultiGraph k).mapEmb e₀) k 0 1 :=
    ⟨Fin.elim0, fun _ ↦ (cycleMultiGraph k).mapEmb e₀, fun i ↦ i.elim0, fun _ ↦ ⟨hk, e₀, rfl⟩,
      by simp⟩
  have h2 : HasPathCycleDecomp ((cycleMultiGraph k).mapEmb e₁) k 0 1 :=
    ⟨Fin.elim0, fun _ ↦ (cycleMultiGraph k).mapEmb e₁, fun i ↦ i.elim0, fun _ ↦ ⟨hk, e₁, rfl⟩,
      by simp⟩
  exact h1.add h2

/-- **Tensor doubling along `× K_2` (even `k`)**: if `M` has a `(k; p, q)`-decomposition with
`Even k`, then `M.tensorSimple (⊤ : SimpleGraph (Fin 2))` has a
`(k; 2 * p, 2 * q)`-decomposition. -/
theorem HasPathCycleDecomp.tensorSimple_topFinTwo {M : MultiGraph V} {k p q : ℕ}
    (heven : Even k) (h : HasPathCycleDecomp M k p q) :
    HasPathCycleDecomp (M.tensorSimple (⊤ : SimpleGraph (Fin 2))) k (2 * p) (2 * q) := by
  obtain ⟨P, C, hP, hC, rfl⟩ := h
  rw [tensorSimple_add, tensorSimple_sum, tensorSimple_sum]
  have hPsum : ∀ (n : ℕ) (Q : Fin n → MultiGraph V), (∀ i, IsPathCopy k (Q i)) →
      HasPathCycleDecomp
        (∑ i : Fin n, (Q i).tensorSimple (⊤ : SimpleGraph (Fin 2))) k (2 * n) 0 := by
    intro n
    induction n with
    | zero => intro _ _; simpa using hasPathCycleDecomp_zero k
    | succ n ih =>
      intro Q hQ
      rw [Fin.sum_univ_castSucc]
      have h1 := ih (fun i ↦ Q i.castSucc) (fun i ↦ hQ i.castSucc)
      obtain ⟨f, hf⟩ := hQ (Fin.last n)
      have h2 : HasPathCycleDecomp
          ((Q (Fin.last n)).tensorSimple (⊤ : SimpleGraph (Fin 2))) k 2 0 := by
        rw [hf, tensorSimple_mapEmb]
        exact (pathMultiGraph_tensorSimple_topFinTwo k).mapEmb _
      simpa [Nat.mul_succ] using h1.add h2
  have hCsum : ∀ (n : ℕ) (R : Fin n → MultiGraph V), (∀ j, IsCycleCopy k (R j)) →
      HasPathCycleDecomp
        (∑ j : Fin n, (R j).tensorSimple (⊤ : SimpleGraph (Fin 2))) k 0 (2 * n) := by
    intro n
    induction n with
    | zero => intro _ _; simpa using hasPathCycleDecomp_zero k
    | succ n ih =>
      intro R hR
      rw [Fin.sum_univ_castSucc]
      have h1 := ih (fun j ↦ R j.castSucc) (fun j ↦ hR j.castSucc)
      obtain ⟨hk, f, hf⟩ := hR (Fin.last n)
      have h2 : HasPathCycleDecomp
          ((R (Fin.last n)).tensorSimple (⊤ : SimpleGraph (Fin 2))) k 0 2 := by
        rw [hf, tensorSimple_mapEmb]
        exact (cycleMultiGraph_tensorSimple_topFinTwo hk heven).mapEmb _
      simpa [Nat.mul_succ] using h1.add h2
  simpa using (hPsum p P hP).add (hCsum q C hC)

/-- **General tensor-product lifting (Lemma 1)**: if `M` has a `(k; p, q)`-decomposition with
`Even k`, and `H` is any finite-edge simple graph with `m = H.edgeFinset.card` edges, then
`M.tensorSimple H` has a `(k; 2 * m * p, 2 * m * q)`-decomposition. -/
theorem HasPathCycleDecomp.tensorSimple {M : MultiGraph V} {H : SimpleGraph W}
    [Fintype H.edgeSet] {k p q : ℕ}
    (heven : Even k) (h : HasPathCycleDecomp M k p q) :
    HasPathCycleDecomp (M.tensorSimple H) k (2 * H.edgeFinset.card * p)
      (2 * H.edgeFinset.card * q) := by
  classical
  have hdecomp : ∀ (s : Finset (Sym2 W)), (∀ e ∈ s, e ∈ H.edgeSet) →
      ∃ M' : MultiGraph (V × W),
        (∀ x y : V × W, M'.mult s(x, y) =
          if s(x.2, y.2) ∈ s then M.mult s(x.1, y.1) else 0) ∧
        HasPathCycleDecomp M' k (2 * s.card * p) (2 * s.card * q) := by
    intro s
    induction s using Finset.induction with
    | empty =>
      intro _
      refine ⟨0, fun x y ↦ by simp, ?_⟩
      simpa using hasPathCycleDecomp_zero k
    | insert e s he ih =>
      intro hs
      obtain ⟨M₁, hM₁, hd₁⟩ := ih (fun a ha ↦ hs a (Finset.mem_insert_of_mem ha))
      have heH : e ∈ H.edgeSet := hs e (Finset.mem_insert_self e s)
      induction e using Sym2.ind with
      | _ w₁ w₂ =>
        have hne : w₁ ≠ w₂ := H.ne_of_adj ((SimpleGraph.mem_edgeSet (G := H)).mp heH)
        let f : Fin 2 ↪ W := ⟨fun i ↦ if i = 0 then w₁ else w₂, by
          intro a b hab; fin_cases a <;> fin_cases b <;> simp_all⟩
        let emb : V × Fin 2 ↪ V × W := (Function.Embedding.refl V).prodMap f
        let M₂ : MultiGraph (V × W) :=
          (M.tensorSimple (⊤ : SimpleGraph (Fin 2))).mapEmb emb
        have hM₂ : ∀ x y : V × W, M₂.mult s(x, y) =
            if s(x.2, y.2) = s(w₁, w₂) then M.mult s(x.1, y.1) else 0 := by
          intro ⟨u₁, a⟩ ⟨u₂, b⟩
          by_cases hpair : s(a, b) = s(w₁, w₂)
          · simp only [hpair, ↓reduceIte]
            rw [Sym2.eq, Sym2.rel_iff'] at hpair
            rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · have hp : s((u₁, w₁), (u₂, w₂)) =
                  s((u₁, (0 : Fin 2)), (u₂, (1 : Fin 2))).map emb := rfl
              rw [hp, mapEmb_mult_map, tensorSimple_mult_pair]
              simp
            · have hp : s((u₁, w₂), (u₂, w₁)) =
                  s((u₁, (1 : Fin 2)), (u₂, (0 : Fin 2))).map emb := rfl
              rw [hp, mapEmb_mult_map, tensorSimple_mult_pair]
              simp
          · simp only [hpair, ↓reduceIte]
            by_cases hmem : ∃ r : Sym2 (V × Fin 2), r.map emb = s((u₁, a), (u₂, b))
            · obtain ⟨r, hr⟩ := hmem
              rw [← hr, mapEmb_mult_map]
              induction r using Sym2.ind with
              | _ p₁ p₂ =>
                rcases p₁ with ⟨v₁, i₁⟩
                rcases p₂ with ⟨v₂, i₂⟩
                rw [tensorSimple_mult_pair]
                rw [Sym2.map_mk, Sym2.eq, Sym2.rel_iff'] at hr
                cases hr with
                | inl h =>
                  have ha : f i₁ = a := (Prod.mk.inj (Prod.mk.inj h).1).2
                  have hb : f i₂ = b := (Prod.mk.inj (Prod.mk.inj h).2).2
                  fin_cases i₁ <;> fin_cases i₂
                  · simp
                  · exfalso; apply hpair; rw [← ha, ← hb]; rfl
                  · exfalso; apply hpair; rw [← ha, ← hb, Sym2.eq_swap]; rfl
                  · simp
                | inr h =>
                  have ha : f i₁ = b := (Prod.mk.inj (Prod.mk.inj h).1).2
                  have hb : f i₂ = a := (Prod.mk.inj (Prod.mk.inj h).2).2
                  fin_cases i₁ <;> fin_cases i₂
                  · simp
                  · exfalso; apply hpair; rw [← hb, ← ha, Sym2.eq_swap]; rfl
                  · exfalso; apply hpair; rw [← hb, ← ha]; rfl
                  · simp
            · exact mapEmb_mult_of_not_mem emb _ hmem
        refine ⟨M₁ + M₂, fun x y ↦ ?_, ?_⟩
        · rw [add_mult, hM₁, hM₂]
          by_cases hxy : s(x.2, y.2) = s(w₁, w₂)
          · rw [hxy]
            simp [he]
          · simp [hxy]
        · have hd₂ : HasPathCycleDecomp M₂ k (2 * p) (2 * q) :=
            (h.tensorSimple_topFinTwo heven).mapEmb emb
          have hcard : 2 * (insert s(w₁, w₂) s).card * p = 2 * s.card * p + 2 * p := by
            rw [Finset.card_insert_of_notMem he]; ring
          have hcardq : 2 * (insert s(w₁, w₂) s).card * q = 2 * s.card * q + 2 * q := by
            rw [Finset.card_insert_of_notMem he]; ring
          rw [hcard, hcardq]
          exact hd₁.add hd₂
  obtain ⟨M', hM', hd'⟩ := hdecomp H.edgeFinset (fun e he ↦ SimpleGraph.mem_edgeFinset.mp he)
  have heq : M' = M.tensorSimple H := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      rw [hM', tensorSimple_mult_pair]
      simp [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
  rwa [← heq]

/-- Wreath product of a multigraph `M` on `V` with the edgeless graph `K̄_t` on `Fin t`:
the multiplicity of `s((u, i), (v, j))` is `M.mult s(u, v)` for all `i, j : Fin t`. -/
def wreathBot (M : MultiGraph V) (t : ℕ) : MultiGraph (V × Fin t) where
  mult e := e.lift ⟨fun x y : V × Fin t ↦ M.mult s(x.1, y.1), fun _ _ ↦ by simp [Sym2.eq_swap]⟩
  loopless x := by
    change M.mult s(x.1, x.1) = 0
    exact M.loopless x.1

@[simp, grind =]
theorem wreathBot_mult_pair (M : MultiGraph V) (t : ℕ) (x y : V × Fin t) :
    (M.wreathBot t).mult s(x, y) = M.mult s(x.1, y.1) := by rfl

theorem wreathBot_ofSimpleGraph (G : SimpleGraph V) (t : ℕ) :
    (ofSimpleGraph G).wreathBot t = ofSimpleGraph (wreathProd G (⊥ : SimpleGraph (Fin t))) := by
  classical
  ext e
  induction e using Sym2.ind with
  | _ x y =>
    simp [wreathBot_mult_pair, ofSimpleGraph_mult_pair]

theorem wreathBot_fold (G : SimpleGraph V) (k t : ℕ) :
    (fold G k).wreathBot t = fold (wreathProd G (⊥ : SimpleGraph (Fin t))) k := by
  ext e
  induction e using Sym2.ind with
  | _ x y =>
    rw [fold_def, fold_def, scale_mult, wreathBot_mult_pair, scale_mult,
      ← wreathBot_mult_pair, wreathBot_ofSimpleGraph]

end TensorAndWreath

end MultiGraph

end PaperLib.SimpleGraph
