module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Sym.Sym2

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
# Edge-Multiplicity Multigraphs, Wreath Products, and Path-Cycle Decompositions

This module develops finite loopless multigraphs represented canonically as symmetric
edge-multiplicity functions on unordered pairs (`PaperLib.SimpleGraph.MultiGraph V`), together with
multiplicity scaling (`λ`-fold multigraphs `M.scale λ`), edge-disjoint multigraph addition
(`M₁ + M₂`), isomorphism and embedding transport, the wreath (lexicographic) product
`PaperLib.SimpleGraph.wreathProd`, and edge-disjoint decompositions of multigraphs into copies of
`P_k` (simple paths of length `k`) and `C_k` (simple cycles of length `k`).

## Main definitions

* **Wreath (lexicographic) product of simple graphs**: `PaperLib.SimpleGraph.wreathProd`,
  `PaperLib.SimpleGraph.instDecidableRelWreathProdAdj`,
  `PaperLib.SimpleGraph.Iso.wreathProdCongr`,
  `PaperLib.SimpleGraph.topFinTwoWreathProdBotIso`.
* **Finite loopless multigraphs**: `PaperLib.SimpleGraph.MultiGraph`,
  `PaperLib.SimpleGraph.MultiGraph.ofSimpleGraph`, `PaperLib.SimpleGraph.MultiGraph.fold`,
  `PaperLib.SimpleGraph.MultiGraph.scale`, `PaperLib.SimpleGraph.MultiGraph.mapEquiv`,
  `PaperLib.SimpleGraph.MultiGraph.mapEmb`, `PaperLib.SimpleGraph.MultiGraph.edgeCount`,
  `PaperLib.SimpleGraph.MultiGraph.degree`, `PaperLib.SimpleGraph.MultiGraph.oddDegreeVerts`,
  `PaperLib.SimpleGraph.MultiGraph.oddDegreeCount`.
* **Simple paths and cycles as edge-multiplicity graphs**:
  `PaperLib.SimpleGraph.MultiGraph.pathMultiGraph`,
  `PaperLib.SimpleGraph.MultiGraph.cycleMultiGraph`,
  `PaperLib.SimpleGraph.MultiGraph.IsPathCopy`, `PaperLib.SimpleGraph.MultiGraph.IsCycleCopy`,
  `PaperLib.SimpleGraph.MultiGraph.HasPathCycleDecomp`.

## Main results

* `PaperLib.SimpleGraph.MultiGraph.sum_degree_eq_two_mul_edgeCount`: handshaking identity for
  finite loopless multigraphs.
* `PaperLib.SimpleGraph.MultiGraph.HasPathCycleDecomp.edgeCount_eq`,
  `PaperLib.SimpleGraph.MultiGraph.HasPathCycleDecomp.oddDegreeCount_le_two_mul`,
  `PaperLib.SimpleGraph.MultiGraph.HasPathCycleDecomp.ne_one_of_even_degrees`,
  `PaperLib.SimpleGraph.MultiGraph.HasPathCycleDecomp.card_ge_of_pos_paths`,
  `PaperLib.SimpleGraph.MultiGraph.HasPathCycleDecomp.card_ge_of_pos_cycles`: necessary conditions
  for `(k; p, q)`-decompositions.
* `PaperLib.SimpleGraph.MultiGraph.HasPathCycleDecomp.add`,
  `PaperLib.SimpleGraph.MultiGraph.HasPathCycleDecomp.mapEmb`,
  `PaperLib.SimpleGraph.MultiGraph.HasPathCycleDecomp.mapEquiv`,
  `PaperLib.SimpleGraph.MultiGraph.HasPathCycleDecomp.scale`: algebraic closure laws.

## References

* J. A. Bondy and U. S. R. Murty, *Graph Theory*, Graduate Texts in Mathematics **244**, Springer
  (2008), DOI `10.1007/978-1-84628-970-5`.
* R. Hammack, W. Imrich, and S. Klavžar, *Handbook of Product Graphs*, 2nd ed., CRC Press (2011),
  DOI `10.1201/b10959`.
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

/-! ### 1. Wreath (Lexicographic) Product of Simple Graphs -/

section WreathProd

variable {V V' W W' : Type*}

/-- The wreath (lexicographic) product `wreathProd G H` (written $G \circ H$) of simple graphs `G`
on `V` and `H` on `W`. Two vertices `(g₁, h₁)` and `(g₂, h₂)` are adjacent iff `G.Adj g₁ g₂`, or
`g₁ = g₂` and `H.Adj h₁ h₂`. -/
@[expose]
def wreathProd (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V × W) where
  Adj x y := G.Adj x.1 y.1 ∨ (x.1 = y.1 ∧ H.Adj x.2 y.2)
  symm := ⟨fun _ _ h ↦ by
    rcases h with hG | ⟨h1, hH⟩
    · exact Or.inl hG.symm
    · exact Or.inr ⟨h1.symm, hH.symm⟩⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with hG | ⟨_, hH⟩
    · exact G.loopless.irrefl _ hG
    · exact H.loopless.irrefl _ hH⟩

/-- Definitional formula for adjacency in `PaperLib.SimpleGraph.wreathProd`. -/
theorem wreathProd_def (G : SimpleGraph V) (H : SimpleGraph W) (x y : V × W) :
    (wreathProd G H).Adj x y = (G.Adj x.1 y.1 ∨ (x.1 = y.1 ∧ H.Adj x.2 y.2)) := rfl

@[simp, grind =]
theorem wreathProd_adj {G : SimpleGraph V} {H : SimpleGraph W} {x y : V × W} :
    (wreathProd G H).Adj x y ↔ G.Adj x.1 y.1 ∨ (x.1 = y.1 ∧ H.Adj x.2 y.2) := Iff.rfl

/-- Decidability of adjacency in `PaperLib.SimpleGraph.wreathProd`. -/
instance instDecidableRelWreathProdAdj [DecidableEq V] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] : DecidableRel (wreathProd G H).Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ (_ ∧ _)))

theorem wreathProd_bot_adj {G : SimpleGraph V} {x y : V × W} :
    (wreathProd G (⊥ : SimpleGraph W)).Adj x y ↔ G.Adj x.1 y.1 := by
  simp [wreathProd_adj]

/-- Functorial isomorphism of wreath products induced by graph isomorphisms on both factors. -/
def Iso.wreathProdCongr {G₁ : SimpleGraph V} {G₂ : SimpleGraph V'}
    {H₁ : SimpleGraph W} {H₂ : SimpleGraph W'}
    (e₁ : G₁ ≃g G₂) (e₂ : H₁ ≃g H₂) :
    wreathProd G₁ H₁ ≃g wreathProd G₂ H₂ where
  toEquiv := Equiv.prodCongr e₁.toEquiv e₂.toEquiv
  map_rel_iff' := by
    intro x y
    change (G₂.Adj (e₁ x.1) (e₁ y.1) ∨ (e₁ x.1 = e₁ y.1 ∧ H₂.Adj (e₂ x.2) (e₂ y.2))) ↔
      (G₁.Adj x.1 y.1 ∨ (x.1 = y.1 ∧ H₁.Adj x.2 y.2))
    simp [e₁.map_adj_iff, e₂.map_adj_iff, e₁.injective.eq_iff]

@[simp, grind =]
theorem Iso.wreathProdCongr_apply {G₁ : SimpleGraph V} {G₂ : SimpleGraph V'}
    {H₁ : SimpleGraph W} {H₂ : SimpleGraph W'}
    (e₁ : G₁ ≃g G₂) (e₂ : H₁ ≃g H₂) (x : V × W) :
    Iso.wreathProdCongr e₁ e₂ x = (e₁ x.1, e₂ x.2) := by rfl

/-- The wreath product `wreathProd (⊤ : SimpleGraph (Fin 2)) (⊥ : SimpleGraph W)` is isomorphic to
the complete bipartite graph `completeBipartiteGraph W W`. -/
def topFinTwoWreathProdBotIso (W : Type*) :
    wreathProd (⊤ : SimpleGraph (Fin 2)) (⊥ : SimpleGraph W) ≃g completeBipartiteGraph W W where
  toEquiv :=
    { toFun := fun ⟨i, w⟩ ↦ if i = 0 then Sum.inl w else Sum.inr w
      invFun := fun s ↦ match s with | Sum.inl w => (0, w) | Sum.inr w => (1, w)
      left_inv := fun ⟨i, w⟩ ↦ by fin_cases i <;> rfl
      right_inv := fun s ↦ by cases s <;> rfl }
  map_rel_iff' := by
    rintro ⟨i, u⟩ ⟨j, v⟩
    fin_cases i <;> fin_cases j <;> simp [completeBipartiteGraph]

end WreathProd

/-! ### 2. Loopless Multigraphs as Edge-Multiplicity Functions -/

/-- A loopless multigraph on vertex type `V`, represented by a multiplicity function
`mult : Sym2 V → ℕ` vanishing on the diagonal `Sym2.IsDiag`. -/
@[ext]
structure MultiGraph (V : Type*) where
  /-- Edge multiplicity of each unordered pair of vertices. -/
  mult : Sym2 V → ℕ
  /-- No self-loops: diagonal pairs have multiplicity `0`. -/
  loopless : ∀ v : V, mult s(v, v) = 0

namespace MultiGraph

section Basic

variable {V W : Type*}

/-- Diagonal pairs have multiplicity `0`. -/
theorem mult_diag (M : MultiGraph V) (v : V) : M.mult s(v, v) = 0 := M.loopless v

@[simp, grind =]
theorem mult_eq_zero_of_isDiag (M : MultiGraph V) {e : Sym2 V} (h : e.IsDiag) :
    M.mult e = 0 := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [Sym2.mk_isDiag_iff] at h
    subst h
    exact M.loopless u

/-- The empty multigraph on `V` with zero multiplicity on every edge. -/
@[expose]
def zero : MultiGraph V where
  mult _ := 0
  loopless _ := rfl

instance instZero : Zero (MultiGraph V) := ⟨zero⟩

@[simp, grind =]
theorem zero_mult (e : Sym2 V) : (0 : MultiGraph V).mult e = 0 := rfl

/-- Edge-disjoint union (pointwise multiplicity sum) of two multigraphs on `V`. -/
@[expose]
def add (M₁ M₂ : MultiGraph V) : MultiGraph V where
  mult e := M₁.mult e + M₂.mult e
  loopless v := by simp

instance instAdd : Add (MultiGraph V) := ⟨add⟩

@[simp, grind =]
theorem add_mult (M₁ M₂ : MultiGraph V) (e : Sym2 V) :
    (M₁ + M₂).mult e = M₁.mult e + M₂.mult e := rfl

/-- `λ`-fold scaling `M(λ)` of a multigraph `M`, multiplying every edge multiplicity by `λ`. -/
@[expose]
def scale (k : ℕ) (M : MultiGraph V) : MultiGraph V where
  mult e := k * M.mult e
  loopless v := by simp

@[simp, grind =]
theorem scale_mult (k : ℕ) (M : MultiGraph V) (e : Sym2 V) :
    (M.scale k).mult e = k * M.mult e := rfl

instance instAddCommMonoid : AddCommMonoid (MultiGraph V) where
  add := (· + ·)
  zero := 0
  add_assoc a b c := by ext e; exact Nat.add_assoc _ _ _
  zero_add a := by ext e; exact Nat.zero_add _
  add_zero a := by ext e; exact Nat.add_zero _
  add_comm a b := by ext e; exact Nat.add_comm _ _
  nsmul := scale
  nsmul_zero a := by ext e; exact Nat.zero_mul _
  nsmul_succ n a := by
    ext e
    change (n + 1) * a.mult e = n * a.mult e + a.mult e
    ring

@[simp, grind =]
theorem nsmul_mult (k : ℕ) (M : MultiGraph V) (e : Sym2 V) :
    (k • M).mult e = k * M.mult e := rfl

@[simp, grind =]
theorem sum_mult {ι : Type*} (s : Finset ι) (f : ι → MultiGraph V) (e : Sym2 V) :
    (∑ i ∈ s, f i).mult e = ∑ i ∈ s, (f i).mult e := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Coerce a `SimpleGraph V` into a `MultiGraph V` with multiplicity `1` on edges and `0` on
non-edges. -/
noncomputable def ofSimpleGraph (G : SimpleGraph V) : MultiGraph V where
  mult e := by classical exact if e ∈ G.edgeSet then 1 else 0
  loopless v := by classical simp

/-- Definitional formula for `(ofSimpleGraph G).mult`. -/
theorem ofSimpleGraph_mult_def (G : SimpleGraph V) [DecidablePred (· ∈ G.edgeSet)] (e : Sym2 V) :
    (ofSimpleGraph G).mult e = if e ∈ G.edgeSet then 1 else 0 := by
  classical
  simp only [ofSimpleGraph]
  split_ifs <;> rfl

@[simp, grind =]
theorem ofSimpleGraph_mult_pair (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    (ofSimpleGraph G).mult s(u, v) = if G.Adj u v then 1 else 0 := by
  classical
  simp only [ofSimpleGraph, SimpleGraph.mem_edgeSet]

theorem ofSimpleGraph_mult_eq_one_iff (G : SimpleGraph V) (e : Sym2 V) :
    (ofSimpleGraph G).mult e = 1 ↔ e ∈ G.edgeSet := by
  classical
  simp only [ofSimpleGraph]
  split_ifs with h <;> simp [h]

theorem ofSimpleGraph_mult_eq_zero_iff (G : SimpleGraph V) (e : Sym2 V) :
    (ofSimpleGraph G).mult e = 0 ↔ e ∉ G.edgeSet := by
  classical
  simp only [ofSimpleGraph]
  split_ifs with h <;> simp [h]

@[simp]
theorem ofSimpleGraph_bot : ofSimpleGraph (⊥ : SimpleGraph V) = 0 := by
  ext e
  rw [zero_mult, ofSimpleGraph_mult_eq_zero_iff]
  simp

/-- The `λ`-fold multigraph `G(λ)` obtained from a simple graph `G` by replacing every edge with
`λ` parallel edges. -/
noncomputable def fold (G : SimpleGraph V) (k : ℕ) : MultiGraph V :=
  (ofSimpleGraph G).scale k

theorem fold_def (G : SimpleGraph V) (k : ℕ) : fold G k = (ofSimpleGraph G).scale k := by rfl

@[simp, grind =]
theorem fold_mult (G : SimpleGraph V) (k : ℕ) (e : Sym2 V) :
    (fold G k).mult e = k * (ofSimpleGraph G).mult e := by rfl

@[simp]
theorem fold_one (G : SimpleGraph V) : fold G 1 = ofSimpleGraph G := by
  ext e; simp

@[simp]
theorem fold_zero (G : SimpleGraph V) : fold G 0 = 0 := by
  ext e; simp

theorem fold_add (G : SimpleGraph V) (k₁ k₂ : ℕ) :
    fold G (k₁ + k₂) = fold G k₁ + fold G k₂ := by
  ext e
  change (k₁ + k₂) * (ofSimpleGraph G).mult e =
    k₁ * (ofSimpleGraph G).mult e + k₂ * (ofSimpleGraph G).mult e
  ring

theorem fold_mul (G : SimpleGraph V) (k₁ k₂ : ℕ) :
    fold G (k₁ * k₂) = (fold G k₂).scale k₁ := by
  ext e
  change k₁ * k₂ * (ofSimpleGraph G).mult e = k₁ * (k₂ * (ofSimpleGraph G).mult e)
  ring

/-- Transport a multigraph along an equivalence `σ : V ≃ W`. -/
def mapEquiv (σ : V ≃ W) (M : MultiGraph V) : MultiGraph W where
  mult e := M.mult (e.map σ.symm)
  loopless w := by simp

@[simp, grind =]
theorem mapEquiv_mult (σ : V ≃ W) (M : MultiGraph V) (e : Sym2 W) :
    (M.mapEquiv σ).mult e = M.mult (e.map σ.symm) := by rfl

theorem mapEquiv_mult_pair (σ : V ≃ W) (M : MultiGraph V) (u v : W) :
    (M.mapEquiv σ).mult s(u, v) = M.mult s(σ.symm u, σ.symm v) := by rfl

@[simp]
theorem mapEquiv_zero (σ : V ≃ W) : (0 : MultiGraph V).mapEquiv σ = 0 := by
  ext e; rfl

@[simp]
theorem mapEquiv_add (σ : V ≃ W) (M₁ M₂ : MultiGraph V) :
    (M₁ + M₂).mapEquiv σ = M₁.mapEquiv σ + M₂.mapEquiv σ := by
  ext e; rfl

@[simp]
theorem mapEquiv_scale (σ : V ≃ W) (k : ℕ) (M : MultiGraph V) :
    (M.scale k).mapEquiv σ = (M.mapEquiv σ).scale k := by
  ext e; rfl

@[simp]
theorem mapEquiv_sum {ι : Type*} (σ : V ≃ W) (s : Finset ι) (f : ι → MultiGraph V) :
    (∑ i ∈ s, f i).mapEquiv σ = ∑ i ∈ s, (f i).mapEquiv σ := by
  ext e; simp

theorem mapEquiv_ofSimpleGraph {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    (ofSimpleGraph G).mapEquiv e.toEquiv = ofSimpleGraph H := by
  classical
  ext p
  induction p using Sym2.ind with
  | _ u v =>
    simp only [mapEquiv_mult_pair, ofSimpleGraph_mult_pair]
    have h : G.Adj (e.symm u) (e.symm v) ↔ H.Adj u v := e.symm.map_adj_iff
    change (if G.Adj (e.symm u) (e.symm v) then 1 else 0) = if H.Adj u v then 1 else 0
    simp [h]

theorem mapEquiv_fold {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) :
    (fold G k).mapEquiv e.toEquiv = fold H k := by
  rw [fold_def, mapEquiv_scale, mapEquiv_ofSimpleGraph e, ← fold_def]

/-- Pushforward of a multigraph along an injection `f : V ↪ W`, assigning multiplicity `0` to
edges not in the image of `f`. -/
noncomputable def mapEmb (f : V ↪ W) (M : MultiGraph V) : MultiGraph W where
  mult e := by
    classical
    exact if h : ∃ p : Sym2 V, p.map f = e then M.mult h.choose else 0
  loopless w := by
    classical
    split_ifs with h
    · have hdiag : h.choose.IsDiag := by
        have hp := h.choose_spec
        induction h1 : h.choose using Sym2.ind with
        | _ u v =>
          rw [h1, Sym2.map_mk] at hp
          simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hp
          rcases hp with ⟨hfu, hfv⟩ | ⟨hfu, hfv⟩
          · have huv : u = v := f.injective (hfu.trans hfv.symm)
            subst huv; simp
          · have huv : u = v := f.injective (hfu.trans hfv.symm)
            subst huv; simp
      exact M.mult_eq_zero_of_isDiag hdiag
    · rfl

@[simp]
theorem mapEmb_mult_map (f : V ↪ W) (M : MultiGraph V) (p : Sym2 V) :
    (M.mapEmb f).mult (p.map f) = M.mult p := by
  classical
  simp only [mapEmb]
  have h : ∃ q : Sym2 V, q.map f = p.map f := ⟨p, rfl⟩
  simp only [h, ↓reduceDIte]
  have hq : h.choose = p := Sym2.map.injective f.injective h.choose_spec
  rw [hq]

theorem mapEmb_mult_pair_apply (f : V ↪ W) (M : MultiGraph V) (u v : V) :
    (M.mapEmb f).mult s(f u, f v) = M.mult s(u, v) :=
  mapEmb_mult_map f M s(u, v)

theorem mapEmb_mult_of_not_mem (f : V ↪ W) (M : MultiGraph V) {e : Sym2 W}
    (h : ¬ ∃ p : Sym2 V, p.map f = e) :
    (M.mapEmb f).mult e = 0 := by
  classical
  simp [mapEmb, h]

@[simp]
theorem mapEmb_add (f : V ↪ W) (M₁ M₂ : MultiGraph V) :
    (M₁ + M₂).mapEmb f = M₁.mapEmb f + M₂.mapEmb f := by
  ext e
  by_cases h : ∃ p : Sym2 V, p.map f = e
  · obtain ⟨p, rfl⟩ := h
    simp
  · simp [mapEmb_mult_of_not_mem f _ h]

@[simp]
theorem mapEmb_scale (f : V ↪ W) (k : ℕ) (M : MultiGraph V) :
    (M.scale k).mapEmb f = (M.mapEmb f).scale k := by
  ext e
  by_cases h : ∃ p : Sym2 V, p.map f = e
  · obtain ⟨p, rfl⟩ := h
    simp
  · simp [mapEmb_mult_of_not_mem f _ h]

@[simp]
theorem mapEmb_zero (f : V ↪ W) : (0 : MultiGraph V).mapEmb f = 0 := by
  ext e
  by_cases h : ∃ p : Sym2 V, p.map f = e
  · obtain ⟨p, rfl⟩ := h
    simp
  · simp [mapEmb_mult_of_not_mem f _ h]

@[simp]
theorem mapEmb_sum {ι : Type*} (f : V ↪ W) (s : Finset ι) (g : ι → MultiGraph V) :
    (∑ i ∈ s, g i).mapEmb f = ∑ i ∈ s, (g i).mapEmb f := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

theorem mapEmb_comp {U : Type*} (f : V ↪ W) (g : W ↪ U) (M : MultiGraph V) :
    (M.mapEmb f).mapEmb g = M.mapEmb (f.trans g) := by
  ext e
  by_cases h : ∃ p : Sym2 V, p.map (f.trans g) = e
  · obtain ⟨p, rfl⟩ := h
    have hcomp : p.map (f.trans g) = (p.map f).map g := by
      induction p using Sym2.ind with
      | _ u v => rfl
    rw [hcomp, mapEmb_mult_map, mapEmb_mult_map, ← hcomp, mapEmb_mult_map]
  · rw [mapEmb_mult_of_not_mem (f.trans g) M h]
    by_cases h2 : ∃ q : Sym2 W, q.map g = e
    · obtain ⟨q, rfl⟩ := h2
      rw [mapEmb_mult_map]
      apply mapEmb_mult_of_not_mem
      rintro ⟨p, rfl⟩
      apply h
      refine ⟨p, ?_⟩
      induction p using Sym2.ind with
      | _ u v => rfl
    · exact mapEmb_mult_of_not_mem g (M.mapEmb f) h2

theorem mapEquiv_eq_mapEmb (σ : V ≃ W) (M : MultiGraph V) :
    M.mapEquiv σ = M.mapEmb σ.toEmbedding := by
  ext e
  have h : e = (e.map σ.symm).map σ.toEmbedding := by
    induction e using Sym2.ind with
    | _ u v => simp
  conv_rhs => rw [h]
  rw [mapEmb_mult_map, mapEquiv_mult]

end Basic

/-! ### 3. Edge Count, Degrees, and Handshaking -/

section Degree

variable {V W : Type*}

/-- Total number of edges (counted with multiplicity) of a finite multigraph `M`. -/
def edgeCount [Fintype V] (M : MultiGraph V) : ℕ :=
  ∑ e : Sym2 V, M.mult e

theorem edgeCount_def [Fintype V] (M : MultiGraph V) :
    M.edgeCount = ∑ e : Sym2 V, M.mult e := by rfl

@[simp, grind =]
theorem edgeCount_zero [Fintype V] : (0 : MultiGraph V).edgeCount = 0 := by
  simp [edgeCount_def]

@[simp, grind =]
theorem edgeCount_add [Fintype V] (M₁ M₂ : MultiGraph V) :
    (M₁ + M₂).edgeCount = M₁.edgeCount + M₂.edgeCount := by
  simp [edgeCount_def, Finset.sum_add_distrib]

@[simp, grind =]
theorem edgeCount_scale [Fintype V] (k : ℕ) (M : MultiGraph V) :
    (M.scale k).edgeCount = k * M.edgeCount := by
  simp [edgeCount_def, Finset.mul_sum]

@[simp, grind =]
theorem edgeCount_sum [Fintype V] {ι : Type*} (s : Finset ι) (f : ι → MultiGraph V) :
    (∑ i ∈ s, f i).edgeCount = ∑ i ∈ s, (f i).edgeCount := by
  simp only [edgeCount_def, sum_mult]
  exact Finset.sum_comm

theorem edgeCount_ofSimpleGraph [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet] :
    (ofSimpleGraph G).edgeCount = G.edgeFinset.card := by
  classical
  rw [edgeCount_def]
  have h : (∑ e : Sym2 V, (ofSimpleGraph G).mult e) =
      ∑ e : Sym2 V, if e ∈ G.edgeFinset then 1 else 0 := by
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp [ofSimpleGraph, SimpleGraph.mem_edgeFinset]
  rw [h, Finset.sum_boole, Nat.cast_id]
  congr 1
  ext e
  simp

theorem edgeCount_fold [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet] (k : ℕ) :
    (fold G k).edgeCount = k * G.edgeFinset.card := by
  rw [fold_def, edgeCount_scale, edgeCount_ofSimpleGraph]

theorem edgeCount_mapEquiv [Fintype V] [Fintype W] (σ : V ≃ W) (M : MultiGraph V) :
    (M.mapEquiv σ).edgeCount = M.edgeCount := by
  rw [edgeCount_def, edgeCount_def]
  let eSym : Sym2 W ≃ Sym2 V :=
    { toFun := Sym2.map σ.symm
      invFun := Sym2.map σ
      left_inv := fun e ↦ by induction e using Sym2.ind with | _ u v => simp
      right_inv := fun e ↦ by induction e using Sym2.ind with | _ u v => simp }
  exact Fintype.sum_equiv eSym _ _ fun _ ↦ rfl

theorem edgeCount_mapEmb [Fintype V] [Fintype W] (f : V ↪ W) (M : MultiGraph V) :
    (M.mapEmb f).edgeCount = M.edgeCount := by
  classical
  rw [edgeCount_def, edgeCount_def]
  let g : Sym2 V ↪ Sym2 W := ⟨Sym2.map f, Sym2.map.injective f.injective⟩
  have hsum : (∑ e : Sym2 W, (M.mapEmb f).mult e) =
      ∑ e ∈ Finset.univ.map g, (M.mapEmb f).mult e := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun e _ he ↦ ?_
    apply mapEmb_mult_of_not_mem
    rintro ⟨p, rfl⟩
    exact he (Finset.mem_map.mpr ⟨p, Finset.mem_univ p, rfl⟩)
  rw [hsum, Finset.sum_map]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  exact mapEmb_mult_map f M p

/-- Degree of a vertex `v` in a finite loopless multigraph `M`, equal to `∑ w, M.mult s(v, w)`. -/
def degree [Fintype V] (M : MultiGraph V) (v : V) : ℕ :=
  ∑ w : V, M.mult s(v, w)

theorem degree_def [Fintype V] (M : MultiGraph V) (v : V) :
    M.degree v = ∑ w : V, M.mult s(v, w) := by rfl

@[simp, grind =]
theorem degree_zero [Fintype V] (v : V) : (0 : MultiGraph V).degree v = 0 := by
  simp [degree_def]

@[simp, grind =]
theorem degree_add [Fintype V] (M₁ M₂ : MultiGraph V) (v : V) :
    (M₁ + M₂).degree v = M₁.degree v + M₂.degree v := by
  simp [degree_def, Finset.sum_add_distrib]

@[simp, grind =]
theorem degree_scale [Fintype V] (k : ℕ) (M : MultiGraph V) (v : V) :
    (M.scale k).degree v = k * M.degree v := by
  simp [degree_def, Finset.mul_sum]

@[simp, grind =]
theorem degree_sum [Fintype V] {ι : Type*} (s : Finset ι) (f : ι → MultiGraph V) (v : V) :
    (∑ i ∈ s, f i).degree v = ∑ i ∈ s, (f i).degree v := by
  simp only [degree_def, sum_mult]
  exact Finset.sum_comm

theorem degree_ofSimpleGraph [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (ofSimpleGraph G).degree v = G.degree v := by
  classical
  rw [degree_def, SimpleGraph.degree, SimpleGraph.neighborFinset]
  have h : (∑ w : V, (ofSimpleGraph G).mult s(v, w)) =
      ∑ w : V, if G.Adj v w then 1 else 0 := by
    refine Finset.sum_congr rfl fun w _ ↦ ofSimpleGraph_mult_pair G v w
  rw [h, Finset.sum_boole, Nat.cast_id]
  congr 1
  ext w
  simp [SimpleGraph.mem_neighborSet]

theorem degree_fold [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (v : V) :
    (fold G k).degree v = k * G.degree v := by
  rw [fold_def, degree_scale, degree_ofSimpleGraph]

theorem degree_mapEquiv [Fintype V] [Fintype W] (σ : V ≃ W) (M : MultiGraph V) (w : W) :
    (M.mapEquiv σ).degree w = M.degree (σ.symm w) := by
  rw [degree_def, degree_def]
  exact Fintype.sum_equiv σ.symm _ _ fun _ ↦ rfl

theorem degree_mapEmb_apply [Fintype V] [Fintype W] (f : V ↪ W) (M : MultiGraph V) (v : V) :
    (M.mapEmb f).degree (f v) = M.degree v := by
  classical
  rw [degree_def, degree_def]
  have hsum : (∑ w : W, (M.mapEmb f).mult s(f v, w)) =
      ∑ w ∈ Finset.univ.map f, (M.mapEmb f).mult s(f v, w) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw ↦ ?_
    apply mapEmb_mult_of_not_mem
    rintro ⟨p, hp⟩
    induction p using Sym2.ind with
    | _ x y =>
      rw [Sym2.map_mk] at hp
      simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hp
      rcases hp with ⟨_, rfl⟩ | ⟨rfl, _⟩
      · exact hw (Finset.mem_map.mpr ⟨y, Finset.mem_univ y, rfl⟩)
      · exact hw (Finset.mem_map.mpr ⟨x, Finset.mem_univ x, rfl⟩)
  rw [hsum, Finset.sum_map]
  refine Finset.sum_congr rfl fun x _ ↦ mapEmb_mult_pair_apply f M v x

theorem degree_mapEmb_of_not_mem [Fintype W] (f : V ↪ W) (M : MultiGraph V) {w : W}
    (hw : w ∉ Set.range f) :
    (M.mapEmb f).degree w = 0 := by
  rw [degree_def]
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  apply mapEmb_mult_of_not_mem
  rintro ⟨p, hp⟩
  induction p using Sym2.ind with
  | _ x y =>
    rw [Sym2.map_mk] at hp
    simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hp
    rcases hp with ⟨hfx, _⟩ | ⟨_, hfy⟩
    · exact hw ⟨x, hfx⟩
    · exact hw ⟨y, hfy⟩

/-- Handshaking lemma for finite loopless multigraphs: `∑ v, M.degree v = 2 * M.edgeCount`. -/
theorem sum_degree_eq_two_mul_edgeCount [Fintype V] (M : MultiGraph V) :
    ∑ v : V, M.degree v = 2 * M.edgeCount := by
  classical
  rw [edgeCount_def, Finset.mul_sum]
  have h1 : (∑ v : V, M.degree v) = ∑ x : V × V, M.mult s(x.1, x.2) := by
    simp only [degree_def, Fintype.sum_prod_type]
  rw [h1]
  have hfib : (∑ x : V × V, M.mult s(x.1, x.2)) =
      ∑ e : Sym2 V, ∑ _ ∈ Finset.univ.filter (fun p : V × V ↦ s(p.1, p.2) = e), M.mult e := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : V × V ↦ s(p.1, p.2))
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun p hp ↦ ?_
    rw [(Finset.mem_filter.mp hp).2]
  rw [hfib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Finset.sum_const, smul_eq_mul]
  induction e using Sym2.ind with
  | _ u v =>
    by_cases huv : u = v
    · subst huv
      simp
    · have hcard : (Finset.univ.filter (fun p : V × V ↦ s(p.1, p.2) = s(u, v))).card = 2 := by
        have hset : Finset.univ.filter (fun p : V × V ↦ s(p.1, p.2) = s(u, v)) =
            {(u, v), (v, u)} := by
          ext ⟨a, b⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Prod.mk.injEq, Sym2.eq, Sym2.rel_iff', Prod.swap_prod_mk]
        rw [hset, Finset.card_pair]
        intro h
        exact huv (Prod.mk.inj h).1
      rw [hcard]

/-- The finset of odd-degree vertices of a finite multigraph `M`. -/
def oddDegreeVerts [Fintype V] (M : MultiGraph V) : Finset V :=
  Finset.univ.filter fun v ↦ Odd (M.degree v)

theorem mem_oddDegreeVerts [Fintype V] (M : MultiGraph V) (v : V) :
    v ∈ M.oddDegreeVerts ↔ Odd (M.degree v) := by
  simp [oddDegreeVerts]

/-- The number of odd-degree vertices of a finite multigraph `M`. -/
def oddDegreeCount [Fintype V] (M : MultiGraph V) : ℕ :=
  M.oddDegreeVerts.card

theorem oddDegreeCount_def [Fintype V] (M : MultiGraph V) :
    M.oddDegreeCount = M.oddDegreeVerts.card := by rfl

theorem oddDegreeCount_eq_zero_iff [Fintype V] (M : MultiGraph V) :
    M.oddDegreeCount = 0 ↔ ∀ v : V, Even (M.degree v) := by
  rw [oddDegreeCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  simp only [mem_oddDegreeVerts, Nat.not_odd_iff_even]

theorem oddDegreeCount_mapEquiv [Fintype V] [Fintype W] (σ : V ≃ W) (M : MultiGraph V) :
    (M.mapEquiv σ).oddDegreeCount = M.oddDegreeCount := by
  rw [oddDegreeCount_def, oddDegreeCount_def]
  refine Finset.card_bij (fun w _ ↦ σ.symm w) ?_ ?_ ?_
  · intro w hw
    rw [mem_oddDegreeVerts] at hw ⊢
    rwa [← degree_mapEquiv σ M w]
  · intro w₁ _ w₂ _ h
    exact σ.symm.injective h
  · intro v hv
    refine ⟨σ v, ?_, σ.symm_apply_apply v⟩
    rw [mem_oddDegreeVerts, degree_mapEquiv, σ.symm_apply_apply]
    exact (mem_oddDegreeVerts M v).mp hv

theorem oddDegreeCount_add_le [Fintype V] (M₁ M₂ : MultiGraph V) :
    (M₁ + M₂).oddDegreeCount ≤ M₁.oddDegreeCount + M₂.oddDegreeCount := by
  classical
  have hsub : (M₁ + M₂).oddDegreeVerts ⊆ M₁.oddDegreeVerts ∪ M₂.oddDegreeVerts := by
    intro v hv
    rw [mem_oddDegreeVerts, degree_add] at hv
    rw [Finset.mem_union, mem_oddDegreeVerts, mem_oddDegreeVerts]
    by_contra h
    push Not at h
    exact (Nat.not_odd_iff_even.mpr (h.1.add h.2)) hv
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

theorem oddDegreeCount_add_of_even_right [Fintype V] (M₁ M₂ : MultiGraph V)
    (h₂ : ∀ v : V, Even (M₂.degree v)) :
    (M₁ + M₂).oddDegreeCount = M₁.oddDegreeCount := by
  rw [oddDegreeCount_def, oddDegreeCount_def]
  congr 1
  ext v
  rw [mem_oddDegreeVerts, mem_oddDegreeVerts, degree_add, Nat.odd_add]
  have : ¬ Odd (M₂.degree v) := Nat.not_odd_iff_even.mpr (h₂ v)
  tauto

end Degree

/-! ### 4. Path and Cycle Subgraphs and `(k; p, q)`-Decompositions -/

section PathCycleDecomp

variable {V W : Type*}

private lemma even_sum_nat {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (h : ∀ i ∈ s, Even (f i)) : Even (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => exact Even.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- The simple path graph `P_k` of length `k` (having `k + 1` vertices and `k` edges) as a
`MultiGraph (Fin (k + 1))`. -/
noncomputable def pathMultiGraph (k : ℕ) : MultiGraph (Fin (k + 1)) :=
  ofSimpleGraph (pathGraph (k + 1))

theorem pathMultiGraph_def (k : ℕ) :
    pathMultiGraph k = ofSimpleGraph (pathGraph (k + 1)) := by rfl

/-- The simple cycle graph `C_k` of length `k` (for `k ≥ 3`, having `k` vertices and `k` edges)
as a `MultiGraph (Fin k)`. -/
noncomputable def cycleMultiGraph (k : ℕ) : MultiGraph (Fin k) :=
  ofSimpleGraph (cycleGraph k)

theorem cycleMultiGraph_def (k : ℕ) :
    cycleMultiGraph k = ofSimpleGraph (cycleGraph k) := by rfl

@[simp, grind =]
theorem cycleMultiGraph_mult_pair (k : ℕ) (i j : Fin k) :
    (cycleMultiGraph k).mult s(i, j) = if (cycleGraph k).Adj i j then 1 else 0 := by
  classical
  rw [cycleMultiGraph_def, ofSimpleGraph_mult_pair]

/-- A multigraph `H : MultiGraph V` is a copy of the path `P_k` (length `k`, `k + 1` vertices)
if it is the pushforward of `pathMultiGraph k` along an embedding `Fin (k + 1) ↪ V`. -/
@[expose]
def IsPathCopy (k : ℕ) (H : MultiGraph V) : Prop :=
  ∃ f : Fin (k + 1) ↪ V, H = (pathMultiGraph k).mapEmb f

/-- A multigraph `H : MultiGraph V` is a copy of the cycle `C_k` (length `k`, `k` vertices)
if `3 ≤ k` and it is the pushforward of `cycleMultiGraph k` along an embedding `Fin k ↪ V`. -/
@[expose]
def IsCycleCopy (k : ℕ) (H : MultiGraph V) : Prop :=
  3 ≤ k ∧ ∃ f : Fin k ↪ V, H = (cycleMultiGraph k).mapEmb f

theorem isPathCopy_def (k : ℕ) (H : MultiGraph V) :
    IsPathCopy k H ↔ ∃ f : Fin (k + 1) ↪ V, H = (pathMultiGraph k).mapEmb f := Iff.rfl

theorem isCycleCopy_def (k : ℕ) (H : MultiGraph V) :
    IsCycleCopy k H ↔ 3 ≤ k ∧ ∃ f : Fin k ↪ V, H = (cycleMultiGraph k).mapEmb f := Iff.rfl

theorem IsPathCopy.mapEmb {k : ℕ} {H : MultiGraph V} (h : IsPathCopy k H) (g : V ↪ W) :
    IsPathCopy k (H.mapEmb g) := by
  obtain ⟨f, rfl⟩ := h
  exact ⟨f.trans g, mapEmb_comp f g _⟩

theorem IsCycleCopy.mapEmb {k : ℕ} {H : MultiGraph V} (h : IsCycleCopy k H) (g : V ↪ W) :
    IsCycleCopy k (H.mapEmb g) := by
  obtain ⟨hk, f, rfl⟩ := h
  exact ⟨hk, f.trans g, mapEmb_comp f g _⟩

theorem IsPathCopy.mapEquiv {k : ℕ} {H : MultiGraph V} (h : IsPathCopy k H) (σ : V ≃ W) :
    IsPathCopy k (H.mapEquiv σ) := by
  rw [mapEquiv_eq_mapEmb]
  exact h.mapEmb σ.toEmbedding

theorem IsCycleCopy.mapEquiv {k : ℕ} {H : MultiGraph V} (h : IsCycleCopy k H) (σ : V ≃ W) :
    IsCycleCopy k (H.mapEquiv σ) := by
  rw [mapEquiv_eq_mapEmb]
  exact h.mapEmb σ.toEmbedding

private lemma degree_pathMultiGraph_aux (k : ℕ) (i : Fin (k + 1)) :
    (pathMultiGraph k).degree i =
      (if (i : ℕ) + 1 < k + 1 then 1 else 0) + (if 0 < (i : ℕ) then 1 else 0) := by
  classical
  rw [pathMultiGraph, degree_def]
  have hsum : (∑ j : Fin (k + 1), (ofSimpleGraph (pathGraph (k + 1))).mult s(i, j)) =
      ∑ j : Fin (k + 1), if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then 1 else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ofSimpleGraph_mult_pair]
    simp [pathGraph_adj]
  rw [hsum]
  have hsplit : ∀ j : Fin (k + 1),
      (if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then (1 : ℕ) else 0) =
        (if (i : ℕ) + 1 = (j : ℕ) then 1 else 0) +
        (if (j : ℕ) + 1 = (i : ℕ) then 1 else 0) := by
    intro j; split_ifs <;> omega
  simp_rw [hsplit, Finset.sum_add_distrib]
  congr 1
  · by_cases hi : (i : ℕ) + 1 < k + 1
    · simp only [hi, ↓reduceIte]
      rw [Finset.sum_eq_single (⟨(i : ℕ) + 1, hi⟩ : Fin (k + 1))]
      · simp
      · intro j _ hj
        simp only [ite_eq_right_iff, one_ne_zero, imp_false]
        intro h; exact hj (Fin.ext h.symm)
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hi, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp only [ite_eq_right_iff, one_ne_zero, imp_false]
      have := j.isLt; omega
  · by_cases hi : 0 < (i : ℕ)
    · simp only [hi, ↓reduceIte]
      rw [Finset.sum_eq_single (⟨(i : ℕ) - 1, by omega⟩ : Fin (k + 1))]
      · simp only [ite_eq_left_iff, zero_ne_one, imp_false, not_not]
        omega
      · intro j _ hj
        simp only [ite_eq_right_iff, one_ne_zero, imp_false]
        intro h; exact hj (Fin.ext (by change (j : ℕ) = (i : ℕ) - 1; omega))
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hi, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp only [ite_eq_right_iff, one_ne_zero, imp_false]
      omega

/-- Edge count of `pathMultiGraph k` is `k`. -/
theorem edgeCount_pathMultiGraph (k : ℕ) : (pathMultiGraph k).edgeCount = k := by
  classical
  have h2 : 2 * (pathMultiGraph k).edgeCount = 2 * k := by
    rw [← sum_degree_eq_two_mul_edgeCount]
    simp_rw [degree_pathMultiGraph_aux, Finset.sum_add_distrib]
    have hA : (∑ i : Fin (k + 1), if (i : ℕ) + 1 < k + 1 then (1 : ℕ) else 0) = k := by
      have : (Finset.univ.filter fun i : Fin (k + 1) ↦ (i : ℕ) + 1 < k + 1) =
          Finset.univ.erase (Fin.last k) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
        constructor
        · intro hi heq; subst heq; simp at hi
        · intro hne
          have h1 : (i : ℕ) ≠ k := fun h ↦ hne (Fin.ext h)
          have h2 := i.isLt
          omega
      rw [Finset.sum_boole, Nat.cast_id, this, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]
      omega
    have hB : (∑ i : Fin (k + 1), if 0 < (i : ℕ) then (1 : ℕ) else 0) = k := by
      have : (Finset.univ.filter fun i : Fin (k + 1) ↦ 0 < (i : ℕ)) =
          Finset.univ.erase 0 := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
        constructor
        · intro hi heq; subst heq; simp at hi
        · intro hne
          have h1 : (i : ℕ) ≠ 0 := fun h ↦ hne (Fin.ext h)
          omega
      rw [Finset.sum_boole, Nat.cast_id, this, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]
      omega
    rw [hA, hB]; ring
  omega

/-- Degree of vertex `i` in `pathMultiGraph k` when `1 ≤ k`: endpoints have degree `1` and
interior vertices have degree `2`. -/
theorem degree_pathMultiGraph {k : ℕ} (hk : 1 ≤ k) (i : Fin (k + 1)) :
    (pathMultiGraph k).degree i =
      if i = 0 ∨ i = Fin.last k then 1 else 2 := by
  rw [degree_pathMultiGraph_aux]
  have hi_lt := i.isLt
  by_cases hi0 : i = 0
  · subst hi0; simp; omega
  · by_cases hil : i = Fin.last k
    · subst hil; simp; omega
    · have h0 : 0 < (i : ℕ) := by
        have : (i : ℕ) ≠ 0 := fun h ↦ hi0 (Fin.ext h)
        omega
      have hl : (i : ℕ) + 1 < k + 1 := by
        have : (i : ℕ) ≠ k := fun h ↦ hil (Fin.ext h)
        omega
      simp [hi0, hil, h0, hl]

/-- For `1 ≤ k`, `pathMultiGraph k` has exactly `2` odd-degree vertices (its two endpoints). -/
theorem oddDegreeCount_pathMultiGraph {k : ℕ} (hk : 1 ≤ k) :
    (pathMultiGraph k).oddDegreeCount = 2 := by
  rw [oddDegreeCount_def]
  have hset : (pathMultiGraph k).oddDegreeVerts = {0, Fin.last k} := by
    ext i
    rw [mem_oddDegreeVerts, degree_pathMultiGraph hk, Finset.mem_insert, Finset.mem_singleton]
    split_ifs with h
    · simp [h]
    · simp [h]
  rw [hset, Finset.card_pair]
  intro h; have := congrArg Fin.val h; simp at this; omega

/-- For `3 ≤ k`, every vertex of `cycleMultiGraph k` has degree `2`. -/
theorem degree_cycleMultiGraph {k : ℕ} (hk : 3 ≤ k) (i : Fin k) :
    (cycleMultiGraph k).degree i = 2 := by
  classical
  rw [cycleMultiGraph, degree_ofSimpleGraph]
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
  exact SimpleGraph.cycleGraph_degree_three_le (n := m) (v := i)

/-- For `3 ≤ k`, `cycleMultiGraph k` has `k` edges. -/
theorem edgeCount_cycleMultiGraph {k : ℕ} (hk : 3 ≤ k) :
    (cycleMultiGraph k).edgeCount = k := by
  have h := sum_degree_eq_two_mul_edgeCount (cycleMultiGraph k)
  simp_rw [degree_cycleMultiGraph hk, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at h
  omega

/-- For `3 ≤ k`, `cycleMultiGraph k` has `0` odd-degree vertices. -/
theorem oddDegreeCount_cycleMultiGraph {k : ℕ} (hk : 3 ≤ k) :
    (cycleMultiGraph k).oddDegreeCount = 0 := by
  rw [oddDegreeCount_eq_zero_iff]
  intro i
  rw [degree_cycleMultiGraph hk]
  exact even_two

theorem IsPathCopy.edgeCount_eq [Fintype V] {k : ℕ} {H : MultiGraph V} (h : IsPathCopy k H) :
    H.edgeCount = k := by
  obtain ⟨f, rfl⟩ := h
  rw [edgeCount_mapEmb, edgeCount_pathMultiGraph]

theorem IsCycleCopy.edgeCount_eq [Fintype V] {k : ℕ} {H : MultiGraph V} (h : IsCycleCopy k H) :
    H.edgeCount = k := by
  obtain ⟨hk, f, rfl⟩ := h
  rw [edgeCount_mapEmb, edgeCount_cycleMultiGraph hk]

theorem IsPathCopy.oddDegreeCount_eq [Fintype V] {k : ℕ} (hk : 1 ≤ k) {H : MultiGraph V}
    (h : IsPathCopy k H) : H.oddDegreeCount = 2 := by
  classical
  obtain ⟨f, rfl⟩ := h
  rw [oddDegreeCount_def]
  have hset : ((pathMultiGraph k).mapEmb f).oddDegreeVerts = {f 0, f (Fin.last k)} := by
    ext v
    rw [mem_oddDegreeVerts, Finset.mem_insert, Finset.mem_singleton]
    by_cases hv : v ∈ Set.range f
    · obtain ⟨i, rfl⟩ := hv
      rw [degree_mapEmb_apply, degree_pathMultiGraph hk]
      simp only [EmbeddingLike.apply_eq_iff_eq]
      split_ifs with hi
      · simp [hi]
      · simp [hi]
    · rw [degree_mapEmb_of_not_mem f _ hv]
      have h0 : v ≠ f 0 := fun h0 ↦ hv ⟨0, h0.symm⟩
      have hl : v ≠ f (Fin.last k) := fun hl ↦ hv ⟨Fin.last k, hl.symm⟩
      simp [h0, hl]
  rw [hset, Finset.card_pair]
  intro heq
  have h0 := congrArg Fin.val (f.injective heq)
  simp at h0; omega

theorem IsCycleCopy.even_degree [Fintype V] {k : ℕ} {H : MultiGraph V}
    (h : IsCycleCopy k H) (v : V) : Even (H.degree v) := by
  obtain ⟨hk, f, rfl⟩ := h
  by_cases hv : v ∈ Set.range f
  · obtain ⟨i, rfl⟩ := hv
    rw [degree_mapEmb_apply, degree_cycleMultiGraph hk]
    exact even_two
  · rw [degree_mapEmb_of_not_mem f _ hv]
    exact Even.zero

theorem IsCycleCopy.oddDegreeCount_eq_zero [Fintype V] {k : ℕ} {H : MultiGraph V}
    (h : IsCycleCopy k H) : H.oddDegreeCount = 0 :=
  (oddDegreeCount_eq_zero_iff H).mpr h.even_degree

/-- A multigraph `M` admits a `(k; p, q)`-decomposition (`HasPathCycleDecomp M k p q`) iff `M`
is the edge-disjoint sum of `p` copies of `P_k` and `q` copies of `C_k`. -/
@[expose]
def HasPathCycleDecomp (M : MultiGraph V) (k p q : ℕ) : Prop :=
  ∃ (P : Fin p → MultiGraph V) (C : Fin q → MultiGraph V),
    (∀ i, IsPathCopy k (P i)) ∧
    (∀ j, IsCycleCopy k (C j)) ∧
    M = (∑ i : Fin p, P i) + (∑ j : Fin q, C j)

theorem hasPathCycleDecomp_def (M : MultiGraph V) (k p q : ℕ) :
    HasPathCycleDecomp M k p q ↔
      ∃ (P : Fin p → MultiGraph V) (C : Fin q → MultiGraph V),
        (∀ i, IsPathCopy k (P i)) ∧
        (∀ j, IsCycleCopy k (C j)) ∧
        M = (∑ i : Fin p, P i) + (∑ j : Fin q, C j) := Iff.rfl

theorem hasPathCycleDecomp_zero (k : ℕ) :
    HasPathCycleDecomp (0 : MultiGraph V) k 0 0 :=
  ⟨Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun j ↦ j.elim0, by simp⟩

/-- **Edge-count necessity**: any `(k; p, q)`-decomposition of `M` satisfies
`k * (p + q) = M.edgeCount`. -/
theorem HasPathCycleDecomp.edgeCount_eq [Fintype V] {M : MultiGraph V} {k p q : ℕ}
    (h : HasPathCycleDecomp M k p q) :
    k * (p + q) = M.edgeCount := by
  obtain ⟨P, C, hP, hC, rfl⟩ := h
  rw [edgeCount_add, edgeCount_sum, edgeCount_sum]
  have hPe : ∑ i : Fin p, (P i).edgeCount = p * k := by
    simp_rw [fun i ↦ (hP i).edgeCount_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
  have hCe : ∑ j : Fin q, (C j).edgeCount = q * k := by
    simp_rw [fun j ↦ (hC j).edgeCount_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
  rw [hPe, hCe]
  ring

/-- **Odd-degree lower bound (Remark 1)**: if `M` has `t` odd-degree vertices and `1 ≤ k`,
then any `(k; p, q)`-decomposition of `M` satisfies `t ≤ 2 * p`. -/
theorem HasPathCycleDecomp.oddDegreeCount_le_two_mul [Fintype V] {M : MultiGraph V} {k p q : ℕ}
    (hk : 1 ≤ k) (h : HasPathCycleDecomp M k p q) :
    M.oddDegreeCount ≤ 2 * p := by
  obtain ⟨P, C, hP, hC, rfl⟩ := h
  have hCeven : ∀ v : V, Even ((∑ j : Fin q, C j).degree v) := by
    intro v
    rw [degree_sum]
    exact even_sum_nat _ _ fun j _ ↦ (hC j).even_degree v
  rw [oddDegreeCount_add_of_even_right _ _ hCeven]
  have hPbound : ∀ (n : ℕ) (Q : Fin n → MultiGraph V),
      (∀ i, IsPathCopy k (Q i)) → (∑ i : Fin n, Q i).oddDegreeCount ≤ 2 * n := by
    intro n
    induction n with
    | zero =>
      intro Q _
      simp [oddDegreeCount_def, oddDegreeVerts]
    | succ n ih =>
      intro Q hQ
      rw [Fin.sum_univ_castSucc]
      calc (∑ i : Fin n, Q i.castSucc + Q (Fin.last n)).oddDegreeCount
          ≤ (∑ i : Fin n, Q i.castSucc).oddDegreeCount + (Q (Fin.last n)).oddDegreeCount :=
            oddDegreeCount_add_le _ _
        _ ≤ 2 * n + 2 := by
            gcongr
            · exact ih (fun i ↦ Q i.castSucc) (fun i ↦ hQ i.castSucc)
            · exact le_of_eq ((hQ (Fin.last n)).oddDegreeCount_eq hk)
        _ = 2 * (n + 1) := by ring
  exact hPbound p P hP

/-- **Single-path parity obstruction**: if every vertex of `M` has even degree and `1 ≤ k`,
then `M` cannot admit a `(k; 1, q)`-decomposition. -/
theorem HasPathCycleDecomp.ne_one_of_even_degrees [Fintype V] {M : MultiGraph V} {k p q : ℕ}
    (hk : 1 ≤ k) (heven : ∀ v : V, Even (M.degree v)) (h : HasPathCycleDecomp M k p q) :
    p ≠ 1 := by
  rintro rfl
  obtain ⟨P, C, hP, hC, hM⟩ := h
  have hCeven : ∀ v : V, Even ((∑ j : Fin q, C j).degree v) := by
    intro v
    rw [degree_sum]
    exact even_sum_nat _ _ fun j _ ↦ (hC j).even_degree v
  have hP0odd : (P 0).oddDegreeCount = 2 := (hP 0).oddDegreeCount_eq hk
  have hModd : M.oddDegreeCount = 0 := (oddDegreeCount_eq_zero_iff M).mpr heven
  have hsum : ∑ i : Fin 1, P i = P 0 := Fin.sum_univ_one P
  rw [hM, hsum, oddDegreeCount_add_of_even_right _ _ hCeven, hP0odd] at hModd
  omega

/-- If a `(k; p, q)`-decomposition uses at least one path (`0 < p`), the vertex set has at least
`k + 1` vertices. -/
theorem HasPathCycleDecomp.card_ge_of_pos_paths [Fintype V] {M : MultiGraph V} {k p q : ℕ}
    (hp : 0 < p) (h : HasPathCycleDecomp M k p q) :
    k + 1 ≤ Fintype.card V := by
  obtain ⟨P, _, hP, _, _⟩ := h
  obtain ⟨f, _⟩ := hP ⟨0, hp⟩
  simpa using Fintype.card_le_of_injective f f.injective

/-- If a `(k; p, q)`-decomposition uses at least one cycle (`0 < q`), the vertex set has at least
`k` vertices. -/
theorem HasPathCycleDecomp.card_ge_of_pos_cycles [Fintype V] {M : MultiGraph V} {k p q : ℕ}
    (hq : 0 < q) (h : HasPathCycleDecomp M k p q) :
    k ≤ Fintype.card V := by
  obtain ⟨_, C, _, hC, _⟩ := h
  obtain ⟨_, f, _⟩ := hC ⟨0, hq⟩
  simpa using Fintype.card_le_of_injective f f.injective

/-- Edge-disjoint union of two `(k; pᵢ, qᵢ)`-decompositions yields a
`(k; p₁ + p₂, q₁ + q₂)`-decomposition. -/
theorem HasPathCycleDecomp.add {M₁ M₂ : MultiGraph V} {k p₁ q₁ p₂ q₂ : ℕ}
    (h₁ : HasPathCycleDecomp M₁ k p₁ q₁) (h₂ : HasPathCycleDecomp M₂ k p₂ q₂) :
    HasPathCycleDecomp (M₁ + M₂) k (p₁ + p₂) (q₁ + q₂) := by
  obtain ⟨P₁, C₁, hP₁, hC₁, rfl⟩ := h₁
  obtain ⟨P₂, C₂, hP₂, hC₂, rfl⟩ := h₂
  refine ⟨Fin.append P₁ P₂, Fin.append C₁ C₂, ?_, ?_, ?_⟩
  · intro i; refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
    · simpa using hP₁ a
    · simpa using hP₂ b
  · intro j; refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) j
    · simpa using hC₁ a
    · simpa using hC₂ b
  · rw [Fin.sum_univ_add, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    abel

/-- Pushforward of a `(k; p, q)`-decomposition along an embedding `f : V ↪ W`. -/
theorem HasPathCycleDecomp.mapEmb {M : MultiGraph V} {k p q : ℕ}
    (h : HasPathCycleDecomp M k p q) (f : V ↪ W) :
    HasPathCycleDecomp (M.mapEmb f) k p q := by
  obtain ⟨P, C, hP, hC, rfl⟩ := h
  refine ⟨fun i ↦ (P i).mapEmb f, fun j ↦ (C j).mapEmb f,
    fun i ↦ (hP i).mapEmb f, fun j ↦ (hC j).mapEmb f, ?_⟩
  simp

/-- Transport of a `(k; p, q)`-decomposition along a vertex equivalence `σ : V ≃ W`. -/
theorem HasPathCycleDecomp.mapEquiv {M : MultiGraph V} {k p q : ℕ}
    (h : HasPathCycleDecomp M k p q) (σ : V ≃ W) :
    HasPathCycleDecomp (M.mapEquiv σ) k p q := by
  rw [mapEquiv_eq_mapEmb]
  exact h.mapEmb σ.toEmbedding

/-- Scaling a `(k; p, q)`-decomposition by `m : ℕ` yields a `(k; m * p, m * q)`-decomposition. -/
theorem HasPathCycleDecomp.scale {M : MultiGraph V} {k p q : ℕ} (m : ℕ)
    (h : HasPathCycleDecomp M k p q) :
    HasPathCycleDecomp (M.scale m) k (m * p) (m * q) := by
  induction m with
  | zero =>
    have h0 : M.scale 0 = 0 := by ext e; simp
    rw [h0, zero_mul, zero_mul]
    exact hasPathCycleDecomp_zero k
  | succ m ih =>
    have hs : M.scale (m + 1) = M.scale m + M := by
      ext e; change (m + 1) * M.mult e = m * M.mult e + M.mult e; ring
    rw [hs, Nat.succ_mul, Nat.succ_mul]
    exact ih.add h

end PathCycleDecomp

end MultiGraph

end PaperLib.SimpleGraph
