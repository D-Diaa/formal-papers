module

public import PaperLib.Combinatorics.SimpleGraph.SetSequential.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Degree-Parity Obstructions and Path Impossibility for Set-Sequential Graphs

Degree-parity invariants and structural obstructions for set-sequential (strongly set-colorable)
finite simple graphs over `ZMod 2`:

1. **Zero-sum identity (`namespace PaperLib.ZMod`)**: in dimension `2 ≤ m`, the sum of all vectors
   in `Fin m → ZMod 2` vanishes (`PaperLib.ZMod.sum_univ_vec_eq_zero`).
2. **Even-degree sum invariant (`namespace PaperLib.SimpleGraph`)**: for any `m`-dimensional
   set-sequential labeling `L` with `2 ≤ m`, the labels on the vertices of even degree sum to `0`
   (`PaperLib.SimpleGraph.SetSequentialLabeling.sum_evenDegree_eq_zero`).
3. **Hegde (2009) obstructions (`namespace PaperLib.SimpleGraph`)**: a finite graph on `|V| > 2`
   vertices is not set-sequential when it has:
   - exactly `1` or `2` vertices of even degree
     (`PaperLib.SimpleGraph.not_isSetSequential_of_card_evenDegree_eq_one`,
     `PaperLib.SimpleGraph.not_isSetSequential_of_card_evenDegree_eq_two`);
   - exactly `3` vertices of even degree with at least two adjacent
     (`PaperLib.SimpleGraph.not_isSetSequential_of_card_evenDegree_eq_three_adj`,
     `PaperLib.SimpleGraph.not_isSetSequential_of_card_evenDegree_eq_three_of_adj`);
   - exactly `4` vertices of even degree spanning two vertex-disjoint edges
     (`PaperLib.SimpleGraph.not_isSetSequential_of_card_evenDegree_eq_four_two_edges`).
4. **Path impossibility (`namespace PaperLib.SimpleGraph`)**: neither `pathGraph 4`
   (`PaperLib.SimpleGraph.not_isSetSequential_pathGraph_four`) nor `pathGraph 8`
   (`PaperLib.SimpleGraph.not_isSetSequential_pathGraph_eight`) is set-sequential.
5. **Hypothesis-sharpness witness (`namespace PaperLib.SimpleGraph`)**: the edgeless graph on `3`
   vertices (`⊥ : SimpleGraph (Fin 3)`) has `3` vertices of even degree with no edges and is
   set-sequential (`PaperLib.SimpleGraph.isSetSequentialDim_edgeless_three`,
   `PaperLib.SimpleGraph.isSetSequential_edgeless_three`), showing that the adjacency requirement
   in Hegde's three-even-degree obstruction cannot be dropped.

## Main declarations

- `PaperLib.ZMod.sum_univ_vec_eq_zero`.
- `PaperLib.SimpleGraph.SetSequentialLabeling.sum_evenDegree_eq_zero`.
- `PaperLib.SimpleGraph.not_isSetSequential_of_card_evenDegree_eq_one`,
  `PaperLib.SimpleGraph.not_isSetSequential_of_card_evenDegree_eq_two`,
  `PaperLib.SimpleGraph.not_isSetSequential_of_card_evenDegree_eq_three_adj`,
  `PaperLib.SimpleGraph.not_isSetSequential_of_card_evenDegree_eq_three_of_adj`,
  `PaperLib.SimpleGraph.not_isSetSequential_of_card_evenDegree_eq_four_two_edges`.
- `PaperLib.SimpleGraph.not_isSetSequential_pathGraph_four`,
  `PaperLib.SimpleGraph.not_isSetSequential_pathGraph_eight`.
- `PaperLib.SimpleGraph.isSetSequentialDim_edgeless_three`,
  `PaperLib.SimpleGraph.isSetSequential_edgeless_three`.

## References

- S. M. Hegde, *Set colorings of graphs*, European J. Combin. **30** (2009), no. 4, 986–995.
- A. R. Mehta and G. R. Vijayakumar, *A note on ternary sequences of strings of 0 and 1*, AKCE
  Int. J. Graphs Comb. **5** (2008), no. 2, 175–179.
- P. N. Balister, E. Győri, and R. H. Schelp, *Coloring vertices and edges of a graph by nonempty
  subsets of a set*, European J. Combin. **32** (2011), no. 4, 533–537.
-/

public section

open _root_.Finset

/-! ### 1. Zero-Sum Identity in `Fin m → ZMod 2` -/

namespace PaperLib.ZMod

/-- For `2 ≤ m`, the sum of all binary vectors in `Fin m → ZMod 2` vanishes. -/
theorem sum_univ_vec_eq_zero {m : ℕ} (hm : 2 ≤ m) :
    (∑ x : Fin m → _root_.ZMod 2, x) = 0 := by
  classical
  funext i
  rw [Finset.sum_apply]
  let j : Fin m := if i.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hji : i ≠ j := by
    intro h
    by_cases hi0 : i.1 = 0
    · have hval : i.1 = 1 := by simpa [j, hi0] using congrArg Fin.val h
      omega
    · have hval : i.1 = 0 := by simpa [j, hi0] using congrArg Fin.val h
      exact hi0 hval
  refine Finset.sum_involution (fun x _ ↦ x + Pi.single j 1) ?_ ?_ ?_ ?_
  · intro x _
    rw [Pi.add_apply, Pi.single_eq_of_ne hji, add_zero, two_add_self]
  · intro x _ _ h
    have hj := congrFun h j
    rw [Pi.add_apply, Pi.single_eq_same] at hj
    have hadd := congrArg (x j + ·) hj
    simp [← add_assoc] at hadd
  · intro x _
    exact Finset.mem_univ _
  · intro x _
    funext k
    rw [Pi.add_apply, Pi.add_apply, add_assoc, two_add_self, add_zero]

end PaperLib.ZMod

/-! ### 2. Even-Degree Sum Invariant -/

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

private lemma vec_add_self {m : ℕ} (x : Fin m → _root_.ZMod 2) : x + x = 0 := by
  funext i
  exact PaperLib.ZMod.two_add_self (x i)

private lemma vec_eq_of_add_eq_zero {m : ℕ} {x y : Fin m →
    _root_.ZMod 2} (h : x + y = 0) : x = y := by
  funext i
  exact (PaperLib.ZMod.two_eq_iff_add_eq_zero (x i) (y i)).mpr (congrFun h i)

private lemma add_nsmul_vec_eq_ite {m : ℕ} (d : ℕ) (x : Fin m → _root_.ZMod 2) :
    x + d • x = if Even d then x else 0 := by
  split_ifs with hd
  · obtain ⟨k, rfl⟩ := hd
    rw [add_nsmul, vec_add_self, add_zero]
  · obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp hd
    rw [add_nsmul, two_mul, add_nsmul, one_nsmul, vec_add_self, zero_add, vec_add_self]

private lemma edgeSumLabel_eq_sum_mem {V : Type*} [Fintype V] [DecidableEq V]
    {G : _root_.SimpleGraph V} {m : ℕ} (f : V → Fin m → _root_.ZMod 2) (e : G.edgeSet) :
    edgeSumLabel G f e = ∑ v : V, if v ∈ e.1 then f v else 0 := by
  rcases e with ⟨ed, hed⟩
  induction ed using Sym2.inductionOn with
  | _ u w =>
    have hadj : G.Adj u w := hed
    have huw : u ≠ w := G.ne_of_adj hadj
    rw [edgeSumLabel_mk (h := hadj), ← Finset.sum_filter]
    have hfilt : (Finset.univ.filter fun v : V ↦ v ∈ s(u, w)) = {u, w} := by
      ext v
      simp [Sym2.mem_iff]
    rw [hfilt, Finset.sum_pair huw]

private lemma sum_edgeSumLabel_eq_sum_degree_nsmul {V : Type*} [Fintype V]
    {G : _root_.SimpleGraph V} [DecidableRel G.Adj] {m : ℕ} (f : V → Fin m → _root_.ZMod 2) :
    ∑ e : G.edgeSet, edgeSumLabel G f e = ∑ v : V, G.degree v • f v := by
  classical
  calc
    ∑ e : G.edgeSet, edgeSumLabel G f e
        = ∑ e : G.edgeSet, ∑ v : V, if v ∈ e.1 then f v else 0 := by
          refine Finset.sum_congr rfl fun e _ ↦ edgeSumLabel_eq_sum_mem f e
    _ = ∑ v : V, ∑ e : G.edgeSet, if v ∈ e.1 then f v else 0 := Finset.sum_comm
    _ = ∑ v : V, G.degree v • f v := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_const]
          congr 1
          rw [← G.card_incidenceFinset_eq_degree v, G.incidenceFinset_eq_filter v]
          refine Finset.card_bij (fun (e : G.edgeSet) _ ↦ e.1) ?_ ?_ ?_
          · intro e he
            rw [Finset.mem_filter] at he ⊢
            exact ⟨G.mem_edgeFinset.mpr e.2, he.2⟩
          · intro e₁ _ e₂ _ h
            exact Subtype.ext h
          · intro ed hed
            rw [Finset.mem_filter] at hed
            exact ⟨⟨ed, G.mem_edgeFinset.mp hed.1⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hed.2⟩, rfl⟩

private lemma sum_combinedLabel_eq_zero {V : Type*} [Fintype V] {G : _root_.SimpleGraph V}
    [DecidableRel G.Adj] {m : ℕ} (hm : 2 ≤ m) (L : SetSequentialLabeling G m) :
    ∑ x : V ⊕ G.edgeSet, combinedLabel G L x = 0 := by
  classical
  have hbij :
      ∑ x : V ⊕ G.edgeSet, combinedLabel G L x =
        ∑ y ∈ (Finset.univ : Finset (Fin m → _root_.ZMod 2)).erase 0, y := by
    refine Finset.sum_bij (fun x _ ↦ combinedLabel G L x) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro x _
      exact Finset.mem_erase.mpr ⟨L.ne_zero x, Finset.mem_univ _⟩
    · intro x₁ _ x₂ _ h
      exact L.combinedLabel_inj h
    · intro y hy
      obtain ⟨x, hx⟩ := L.surjective y (Finset.ne_of_mem_erase hy)
      exact ⟨x, Finset.mem_univ x, hx⟩
  rw [hbij]
  have htot := PaperLib.ZMod.sum_univ_vec_eq_zero hm
  rw [← Finset.add_sum_erase Finset.univ (fun y : Fin m → _root_.ZMod 2 ↦ y) (Finset.mem_univ 0),
    zero_add] at htot
  exact htot

/-- In any `m`-dimensional set-sequential labeling (`2 ≤ m`) of a finite simple graph `G`,
the vertex labels over all vertices of even degree sum to `0`. -/
theorem SetSequentialLabeling.sum_evenDegree_eq_zero {V : Type*} [Fintype V]
    {G : _root_.SimpleGraph V} [DecidableRel G.Adj] {m : ℕ} (hm : 2 ≤ m)
    (L : SetSequentialLabeling G m) :
    ∑ v ∈ Finset.univ.filter (fun v ↦ Even (G.degree v)), L v = 0 := by
  have htot := sum_combinedLabel_eq_zero hm L
  rw [Fintype.sum_sum_type] at htot
  simp only [combinedLabel_inl, combinedLabel_inr] at htot
  rw [sum_edgeSumLabel_eq_sum_degree_nsmul, ← Finset.sum_add_distrib] at htot
  rw [Finset.sum_filter]
  exact (Finset.sum_congr rfl fun v _ ↦
    (add_nsmul_vec_eq_ite (G.degree v) (L v)).symm).trans htot

/-! ### 3. Hegde (2009) Degree-Parity Obstructions -/

private lemma two_le_dim_of_two_lt_card {V : Type*} [Fintype V] {G : _root_.SimpleGraph V}
    (hV : 2 < Fintype.card V) {m : ℕ} (hm : IsSetSequentialDim G m) :
    2 ≤ m := by
  classical
  have hcard := hm.card_eq
  by_contra hlt
  have hle : 2 ^ m ≤ (2 : ℕ) ^ 1 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
  omega

private lemma vertex_injective {V : Type*} {G : _root_.SimpleGraph V} {m : ℕ}
    (L : SetSequentialLabeling G m) : Function.Injective L := by
  intro u v h
  have hc : combinedLabel G L (Sum.inl u) = combinedLabel G L (Sum.inl v) := by
    rw [combinedLabel_inl, combinedLabel_inl, h]
  exact Sum.inl.inj (L.combinedLabel_inj hc)

private lemma vertex_ne_edgeSumLabel {V : Type*} {G : _root_.SimpleGraph V} {m : ℕ}
    (L : SetSequentialLabeling G m) (v : V) (e : G.edgeSet) :
    L v ≠ edgeSumLabel G L e := by
  intro h
  have hc : combinedLabel G L (Sum.inl v) = combinedLabel G L (Sum.inr e) := by
    rw [combinedLabel_inl, combinedLabel_inr, h]
  exact Sum.inl_ne_inr (L.combinedLabel_inj hc)

private lemma edgeSumLabel_injective {V : Type*} {G : _root_.SimpleGraph V} {m : ℕ}
    (L : SetSequentialLabeling G m) : Function.Injective (edgeSumLabel G L) := by
  intro e₁ e₂ h
  have hc : combinedLabel G L (Sum.inr e₁) = combinedLabel G L (Sum.inr e₂) := by
    rw [combinedLabel_inr, combinedLabel_inr, h]
  exact Sum.inr.inj (L.combinedLabel_inj hc)

/-- **Hegde's obstruction (1 even-degree vertex)**: no finite simple graph on more than `2`
vertices with exactly `1` vertex of even degree is set-sequential. -/
theorem not_isSetSequential_of_card_evenDegree_eq_one {V : Type*} [Fintype V]
    {G : _root_.SimpleGraph V} [DecidableRel G.Adj] (hV : 2 < Fintype.card V)
    (h1 : (Finset.univ.filter (fun v ↦ Even (G.degree v))).card = 1) :
    ¬ IsSetSequential G := by
  intro hG
  obtain ⟨m, hm⟩ := (isSetSequential_iff G).mp hG
  have hm2 : 2 ≤ m := two_le_dim_of_two_lt_card hV hm
  obtain ⟨L⟩ := (isSetSequentialDim_def G m).mp hm
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp h1
  have hsum := L.sum_evenDegree_eq_zero hm2
  rw [hv, Finset.sum_singleton] at hsum
  exact L.vertex_ne_zero v hsum

/-- **Hegde's obstruction (2 even-degree vertices)**: no finite simple graph on more than `2`
vertices with exactly `2` vertices of even degree is set-sequential. -/
theorem not_isSetSequential_of_card_evenDegree_eq_two {V : Type*} [Fintype V]
    {G : _root_.SimpleGraph V} [DecidableRel G.Adj] (hV : 2 < Fintype.card V)
    (h2 : (Finset.univ.filter (fun v ↦ Even (G.degree v))).card = 2) :
    ¬ IsSetSequential G := by
  classical
  intro hG
  obtain ⟨m, hm⟩ := (isSetSequential_iff G).mp hG
  have hm2 : 2 ≤ m := two_le_dim_of_two_lt_card hV hm
  obtain ⟨L⟩ := (isSetSequentialDim_def G m).mp hm
  obtain ⟨u, v, huv, heven⟩ := Finset.card_eq_two.mp h2
  have hsum := L.sum_evenDegree_eq_zero hm2
  rw [heven, Finset.sum_pair huv] at hsum
  exact huv (vertex_injective L (vec_eq_of_add_eq_zero hsum))

/-- **Hegde's obstruction (3 even-degree vertices with an edge, explicit-set form)**: if a finite
simple graph on more than `2` vertices has even-degree vertex set `{v₁, v₂, v₃}` of three distinct
vertices with `G.Adj v₁ v₂`, then `G` is not set-sequential. -/
theorem not_isSetSequential_of_card_evenDegree_eq_three_adj {V : Type*} [Fintype V]
    [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj] (hV : 2 < Fintype.card V)
    {v₁ v₂ v₃ : V} (hne12 : v₁ ≠ v₂) (hne13 : v₁ ≠ v₃) (hne23 : v₂ ≠ v₃)
    (heven : Finset.univ.filter (fun v ↦ Even (G.degree v)) = {v₁, v₂, v₃})
    (hadj : G.Adj v₁ v₂) : ¬ IsSetSequential G := by
  intro hG
  obtain ⟨m, hm⟩ := (isSetSequential_iff G).mp hG
  have hm2 : 2 ≤ m := two_le_dim_of_two_lt_card hV hm
  obtain ⟨L⟩ := (isSetSequentialDim_def G m).mp hm
  have hsum := L.sum_evenDegree_eq_zero hm2
  have hnot1 : v₁ ∉ ({v₂, v₃} : Finset V) := by simp [hne12, hne13]
  have hnot2 : v₂ ∉ ({v₃} : Finset V) := by simp [hne23]
  rw [heven, Finset.sum_insert hnot1, Finset.sum_insert hnot2, Finset.sum_singleton,
    ← add_assoc] at hsum
  have heq : L v₃ = edgeSumLabel G L ⟨s(v₁, v₂), hadj⟩ := by
    rw [edgeSumLabel_mk]
    exact (vec_eq_of_add_eq_zero hsum).symm
  exact vertex_ne_edgeSumLabel L v₃ ⟨s(v₁, v₂), hadj⟩ heq

/-- **Hegde's obstruction (3 even-degree vertices with an edge, cardinality form)**: no finite
simple graph on more than `2` vertices having exactly `3` vertices of even degree, at least two of
which are adjacent, is set-sequential. -/
theorem not_isSetSequential_of_card_evenDegree_eq_three_of_adj {V : Type*} [Fintype V]
    {G : _root_.SimpleGraph V} [DecidableRel G.Adj] (hV : 2 < Fintype.card V)
    (h3 : (Finset.univ.filter (fun v ↦ Even (G.degree v))).card = 3)
    (hadj : ∃ u v, u ∈ Finset.univ.filter (fun w ↦ Even (G.degree w)) ∧
      v ∈ Finset.univ.filter (fun w ↦ Even (G.degree w)) ∧ G.Adj u v) :
    ¬ IsSetSequential G := by
  classical
  let S := Finset.univ.filter (fun w : V ↦ Even (G.degree w))
  obtain ⟨v₁, v₂, hv₁, hv₂, huv⟩ := hadj
  have hne12 : v₁ ≠ v₂ := G.ne_of_adj huv
  have hv₂_er : v₂ ∈ S.erase v₁ := Finset.mem_erase.mpr ⟨hne12.symm, hv₂⟩
  have hcard1 : ((S.erase v₁).erase v₂).card = 1 := by
    rw [Finset.card_erase_of_mem hv₂_er, Finset.card_erase_of_mem hv₁, h3]
  obtain ⟨v₃, hv₃_eq⟩ := Finset.card_eq_one.mp hcard1
  have hv₃_mem : v₃ ∈ (S.erase v₁).erase v₂ := hv₃_eq ▸ Finset.mem_singleton_self v₃
  have hne23 : v₂ ≠ v₃ := (Finset.mem_erase.mp hv₃_mem).1.symm
  have hne13 : v₁ ≠ v₃ := (Finset.mem_erase.mp (Finset.mem_erase.mp hv₃_mem).2).1.symm
  have hS : S = {v₁, v₂, v₃} := by
    ext x
    constructor
    · intro hx
      by_cases hx1 : x = v₁
      · simp [hx1]
      · by_cases hx2 : x = v₂
        · simp [hx2]
        · have hx_er : x ∈ (S.erase v₁).erase v₂ :=
            Finset.mem_erase.mpr ⟨hx2, Finset.mem_erase.mpr ⟨hx1, hx⟩⟩
          rw [hv₃_eq, Finset.mem_singleton] at hx_er
          simp [hx_er]
    · intro hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hv₁
      · exact hv₂
      · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hv₃_mem).2).2
  exact not_isSetSequential_of_card_evenDegree_eq_three_adj hV hne12 hne13 hne23 hS huv

/-- **Hegde's obstruction (4 even-degree vertices spanning two disjoint edges)**: if a finite
simple graph on more than `2` vertices has even-degree vertex set `{v₁, v₂, v₃, v₄}` of four
pairwise distinct vertices with `G.Adj v₁ v₂` and `G.Adj v₃ v₄`, then `G` is not
set-sequential. -/
theorem not_isSetSequential_of_card_evenDegree_eq_four_two_edges {V : Type*} [Fintype V]
    [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj] (hV : 2 < Fintype.card V)
    {v₁ v₂ v₃ v₄ : V} (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h34 : v₃ ≠ v₄)
    (heven : Finset.univ.filter (fun v ↦ Even (G.degree v)) = {v₁, v₂, v₃, v₄})
    (hadj12 : G.Adj v₁ v₂) (hadj34 : G.Adj v₃ v₄) : ¬ IsSetSequential G := by
  intro hG
  obtain ⟨m, hm⟩ := (isSetSequential_iff G).mp hG
  have hm2 : 2 ≤ m := two_le_dim_of_two_lt_card hV hm
  obtain ⟨L⟩ := (isSetSequentialDim_def G m).mp hm
  have hsum := L.sum_evenDegree_eq_zero hm2
  have hnot1 : v₁ ∉ ({v₂, v₃, v₄} : Finset V) := by simp [h12, h13, h14]
  have hnot2 : v₂ ∉ ({v₃, v₄} : Finset V) := by simp [h23, h24]
  have hnot3 : v₃ ∉ ({v₄} : Finset V) := by simp [h34]
  rw [heven, Finset.sum_insert hnot1, Finset.sum_insert hnot2, Finset.sum_insert hnot3,
    Finset.sum_singleton, ← add_assoc] at hsum
  have hedge_eq :
      edgeSumLabel G L ⟨s(v₁, v₂), hadj12⟩ = edgeSumLabel G L ⟨s(v₃, v₄), hadj34⟩ := by
    rw [edgeSumLabel_mk, edgeSumLabel_mk]
    exact vec_eq_of_add_eq_zero hsum
  have he_eq := edgeSumLabel_injective L hedge_eq
  have hs : (s(v₁, v₂) : Sym2 V) = s(v₃, v₄) := congrArg Subtype.val he_eq
  rcases Sym2.eq_iff.mp hs with ⟨hv13, _⟩ | ⟨hv14, _⟩
  · exact h13 hv13
  · exact h14 hv14

/-! ### 4. Path Impossibility Results (`P₄` and `P₈`) -/

private lemma degree_pathGraph_eq {n : ℕ} (v : Fin n) :
    (pathGraph n).degree v =
      #(Finset.univ.filter fun w : Fin n ↦ v.1 + 1 = w.1 ∨ w.1 + 1 = v.1) := by
  rw [← card_neighborFinset_eq_degree]
  congr 1
  ext w
  simp [mem_neighborFinset, pathGraph_adj]

/-- The path graph `pathGraph 4` (`P₄`) is not set-sequential. -/
theorem not_isSetSequential_pathGraph_four : ¬ IsSetSequential (pathGraph 4) := by
  refine not_isSetSequential_of_card_evenDegree_eq_two ?_ ?_
  · simp
  · have hfilt :
        (Finset.univ.filter fun v : Fin 4 ↦ Even ((pathGraph 4).degree v)) =
          Finset.univ.filter fun v : Fin 4 ↦
            Even #(Finset.univ.filter fun w : Fin 4 ↦ v.1 + 1 = w.1 ∨ w.1 + 1 = v.1) := by
      ext v
      simp [degree_pathGraph_eq]
    rw [hfilt]
    decide

section PathEight

private def p8Edge (j : Fin 7) : (pathGraph 8).edgeSet :=
  ⟨s(⟨j.1, by omega⟩, ⟨j.1 + 1, by omega⟩), by
    rw [mem_edgeSet, pathGraph_adj]
    exact Or.inl rfl⟩

private lemma p8Edge_injective : Function.Injective p8Edge := by
  intro i j h
  have hs : (p8Edge i).1 = (p8Edge j).1 := congrArg Subtype.val h
  dsimp [p8Edge] at hs
  rcases Sym2.eq_iff.mp hs with ⟨h1, _⟩ | ⟨h1, h2⟩
  · have hi := Fin.ext_iff.mp h1
    exact Fin.ext hi
  · have hi := Fin.ext_iff.mp h1
    have hj := Fin.ext_iff.mp h2
    dsimp at hi hj
    omega

private lemma edgeSumLabel_p8Edge {m : ℕ} (f : Fin 8 → Fin m → _root_.ZMod 2) (j : Fin 7) :
    edgeSumLabel (pathGraph 8) f (p8Edge j) =
      f ⟨j.1, by omega⟩ + f ⟨j.1 + 1, by omega⟩ :=
  edgeSumLabel_mk f _

private lemma p8_pair_comb {m : ℕ} (L : SetSequentialLabeling (pathGraph 8) m)
    (j : Fin 7) (a b : _root_.ZMod 2) (hab : ¬ (a = 0 ∧ b = 0)) :
    ∃ x : Fin 8 ⊕ (pathGraph 8).edgeSet,
      (x = Sum.inl ⟨j.1, by omega⟩ ∨
        x = Sum.inl ⟨j.1 + 1, by omega⟩ ∨
        x = Sum.inr (p8Edge j)) ∧
      a • L ⟨j.1, by omega⟩ + b • L ⟨j.1 + 1, by omega⟩ =
        combinedLabel (pathGraph 8) L x := by
  rcases PaperLib.ZMod.two_cases a with rfl | rfl <;>
    rcases PaperLib.ZMod.two_cases b with rfl | rfl
  · exact absurd ⟨rfl, rfl⟩ hab
  · refine ⟨Sum.inl ⟨j.1 + 1, by omega⟩, Or.inr (Or.inl rfl), ?_⟩
    rw [zero_smul, one_smul, zero_add, combinedLabel_inl]
  · refine ⟨Sum.inl ⟨j.1, by omega⟩, Or.inl rfl, ?_⟩
    rw [one_smul, zero_smul, add_zero, combinedLabel_inl]
  · refine ⟨Sum.inr (p8Edge j), Or.inr (Or.inr rfl), ?_⟩
    rw [one_smul, one_smul, combinedLabel_inr, edgeSumLabel_p8Edge]

private lemma p8_first_four_linearIndependent {m : ℕ}
    (L : SetSequentialLabeling (pathGraph 8) m) :
    LinearIndependent (_root_.ZMod 2) ![L 0, L 1, L 2, L 3] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hsum :
      (g 0 • L 0 + g 1 • L 1) + (g 2 • L 2 + g 3 • L 3) = 0 := by
    simpa [Fin.sum_univ_four, add_assoc] using hg
  have hlhs_eq_rhs : g 0 • L 0 + g 1 • L 1 = g 2 • L 2 + g 3 • L 3 :=
    vec_eq_of_add_eq_zero hsum
  have h01 : g 0 = 0 ∧ g 1 = 0 := by
    by_contra hab
    obtain ⟨x, hx_mem, hx_eq⟩ := p8_pair_comb L 0 (g 0) (g 1) hab
    have h0 : (⟨(0 : Fin 7).1, by omega⟩ : Fin 8) = 0 := rfl
    have h1 : (⟨(0 : Fin 7).1 + 1, by omega⟩ : Fin 8) = 1 := rfl
    rw [h0, h1] at hx_eq hx_mem
    by_cases hcd : g 2 = 0 ∧ g 3 = 0
    · rcases hcd with ⟨hc0, hd0⟩
      rw [hc0, hd0, zero_smul, zero_smul, add_zero, hx_eq] at hlhs_eq_rhs
      exact L.ne_zero x hlhs_eq_rhs
    · obtain ⟨y, hy_mem, hy_eq⟩ := p8_pair_comb L 2 (g 2) (g 3) hcd
      have h2 : (⟨(2 : Fin 7).1, by omega⟩ : Fin 8) = 2 := rfl
      have h3 : (⟨(2 : Fin 7).1 + 1, by omega⟩ : Fin 8) = 3 := rfl
      rw [h2, h3] at hy_eq hy_mem
      rw [hx_eq, hy_eq] at hlhs_eq_rhs
      have hxy : x = y := L.combinedLabel_inj hlhs_eq_rhs
      subst hxy
      rcases hx_mem with rfl | rfl | rfl <;> rcases hy_mem with h | h | h
      · exact absurd (Sum.inl.inj h) (by decide)
      · exact absurd (Sum.inl.inj h) (by decide)
      · exact Sum.inl_ne_inr h
      · exact absurd (Sum.inl.inj h) (by decide)
      · exact absurd (Sum.inl.inj h) (by decide)
      · exact Sum.inl_ne_inr h
      · exact Sum.inl_ne_inr h.symm
      · exact Sum.inl_ne_inr h.symm
      · exact absurd (p8Edge_injective (Sum.inr.inj h)) (by decide)
  have h23 : g 2 = 0 ∧ g 3 = 0 := by
    by_contra hcd
    obtain ⟨y, _, hy_eq⟩ := p8_pair_comb L 2 (g 2) (g 3) hcd
    have h2 : (⟨(2 : Fin 7).1, by omega⟩ : Fin 8) = 2 := rfl
    have h3 : (⟨(2 : Fin 7).1 + 1, by omega⟩ : Fin 8) = 3 := rfl
    rw [h2, h3] at hy_eq
    rw [h01.1, h01.2, zero_smul, zero_smul, add_zero, hy_eq] at hlhs_eq_rhs
    exact L.ne_zero y hlhs_eq_rhs.symm
  intro i
  fin_cases i
  · exact h01.1
  · exact h01.2
  · exact h23.1
  · exact h23.2

private def p8IsInit (w : Fin 4 → _root_.ZMod 2) : Bool :=
  match w 0 == 1, w 1 == 1, w 2 == 1, w 3 == 1 with
  | false, false, false, false => true
  | true,  false, false, false => true
  | false, true,  false, false => true
  | false, false, true,  false => true
  | false, false, false, true  => true
  | true,  true,  false, false => true
  | false, true,  true,  false => true
  | false, false, true,  true  => true
  | _,     _,     _,     _     => false

private def p8Cand : Fin 8 → Fin 4 → _root_.ZMod 2
  | 0 => ![1, 0, 1, 0]
  | 1 => ![1, 0, 0, 1]
  | 2 => ![0, 1, 0, 1]
  | 3 => ![1, 1, 1, 0]
  | 4 => ![1, 1, 0, 1]
  | 5 => ![1, 0, 1, 1]
  | 6 => ![0, 1, 1, 1]
  | 7 => ![1, 1, 1, 1]

private def p8CandIdx (w : Fin 4 → _root_.ZMod 2) : Fin 8 :=
  match w 0 == 1, w 1 == 1, w 2 == 1, w 3 == 1 with
  | true,  false, true,  false => 0
  | true,  false, false, true  => 1
  | false, true,  false, true  => 2
  | true,  true,  true,  false => 3
  | true,  true,  false, true  => 4
  | true,  false, true,  true  => 5
  | false, true,  true,  true  => 6
  | _,     _,     _,     _     => 7

private lemma vec4_eta (w : Fin 4 → _root_.ZMod 2) : w = ![w 0, w 1, w 2, w 3] := by
  funext i
  fin_cases i <;> rfl

private lemma p8_eq_cand_of_isInit_false_aux :
    ∀ b₀ b₁ b₂ b₃ : _root_.ZMod 2,
      p8IsInit ![b₀, b₁, b₂, b₃] = false →
        ![b₀, b₁, b₂, b₃] = p8Cand (p8CandIdx ![b₀, b₁, b₂, b₃]) := by
  decide

private lemma p8_eq_cand_of_isInit_false {w : Fin 4 → _root_.ZMod 2} (hw : p8IsInit w = false) :
    w = p8Cand (p8CandIdx w) := by
  have hw' : p8IsInit ![w 0, w 1, w 2, w 3] = false := by rwa [← vec4_eta w]
  have heq := p8_eq_cand_of_isInit_false_aux (w 0) (w 1) (w 2) (w 3) hw'
  rwa [← vec4_eta w] at heq

private lemma p8_cases_of_isInit_true_aux :
    ∀ b₀ b₁ b₂ b₃ : _root_.ZMod 2,
      p8IsInit ![b₀, b₁, b₂, b₃] = true →
        ![b₀, b₁, b₂, b₃] = 0 ∨
        ![b₀, b₁, b₂, b₃] = Pi.single 0 1 ∨
        ![b₀, b₁, b₂, b₃] = Pi.single 1 1 ∨
        ![b₀, b₁, b₂, b₃] = Pi.single 2 1 ∨
        ![b₀, b₁, b₂, b₃] = Pi.single 3 1 ∨
        ![b₀, b₁, b₂, b₃] = Pi.single 0 1 + Pi.single 1 1 ∨
        ![b₀, b₁, b₂, b₃] = Pi.single 1 1 + Pi.single 2 1 ∨
        ![b₀, b₁, b₂, b₃] = Pi.single 2 1 + Pi.single 3 1 := by
  decide

private lemma p8_isInit_false_of_not_init (L' : SetSequentialLabeling (pathGraph 8) 4)
    (h0 : L' 0 = Pi.single 0 1) (h1 : L' 1 = Pi.single 1 1)
    (h2 : L' 2 = Pi.single 2 1) (h3 : L' 3 = Pi.single 3 1)
    (x : Fin 8 ⊕ (pathGraph 8).edgeSet)
    (hx0 : x ≠ Sum.inl 0) (hx1 : x ≠ Sum.inl 1) (hx2 : x ≠ Sum.inl 2) (hx3 : x ≠ Sum.inl 3)
    (he0 : x ≠ Sum.inr (p8Edge 0)) (he1 : x ≠ Sum.inr (p8Edge 1))
    (he2 : x ≠ Sum.inr (p8Edge 2)) :
    p8IsInit (combinedLabel (pathGraph 8) L' x) = false := by
  set w := combinedLabel (pathGraph 8) L' x with hw_def
  by_contra htrue
  have hinit : p8IsInit ![w 0, w 1, w 2, w 3] = true := by
    rw [← vec4_eta w]
    exact Bool.eq_true_of_not_eq_false htrue
  have hcases := p8_cases_of_isInit_true_aux (w 0) (w 1) (w 2) (w 3) hinit
  rw [← vec4_eta w] at hcases
  rcases hcases with hw | hw | hw | hw | hw | hw | hw | hw
  · exact L'.ne_zero x hw
  · exact hx0 (L'.combinedLabel_inj (by rw [← hw_def, hw, ← h0, combinedLabel_inl]))
  · exact hx1 (L'.combinedLabel_inj (by rw [← hw_def, hw, ← h1, combinedLabel_inl]))
  · exact hx2 (L'.combinedLabel_inj (by rw [← hw_def, hw, ← h2, combinedLabel_inl]))
  · exact hx3 (L'.combinedLabel_inj (by rw [← hw_def, hw, ← h3, combinedLabel_inl]))
  · apply he0 (L'.combinedLabel_inj ?_)
    rw [← hw_def, hw, combinedLabel_inr, edgeSumLabel_p8Edge]
    exact (congrArg₂ (· + ·) h0 h1).symm
  · apply he1 (L'.combinedLabel_inj ?_)
    rw [← hw_def, hw, combinedLabel_inr, edgeSumLabel_p8Edge]
    exact (congrArg₂ (· + ·) h1 h2).symm
  · apply he2 (L'.combinedLabel_inj ?_)
    rw [← hw_def, hw, combinedLabel_inr, edgeSumLabel_p8Edge]
    exact (congrArg₂ (· + ·) h2 h3).symm

private lemma p8_evenDegree_finset :
    (Finset.univ.filter fun v : Fin 8 ↦ Even ((pathGraph 8).degree v)) =
      {1, 2, 3, 4, 5, 6} := by
  have hfilt :
      (Finset.univ.filter fun v : Fin 8 ↦ Even ((pathGraph 8).degree v)) =
        Finset.univ.filter fun v : Fin 8 ↦
          Even #(Finset.univ.filter fun w : Fin 8 ↦ v.1 + 1 = w.1 ∨ w.1 + 1 = v.1) := by
    ext v
    simp [degree_pathGraph_eq]
  rw [hfilt]
  decide

private lemma p8_no_valid_cand_pair :
    ∀ p : Fin 8 × Fin 8,
      ¬ (p.1 ≠ p.2 ∧
        p8IsInit (Pi.single 3 1 + p8Cand p.1) = false ∧
        p8IsInit (p8Cand p.1 + p8Cand p.2) = false ∧
        p8IsInit ((Pi.single 1 1 + Pi.single 2 1 + Pi.single 3 1) +
          p8Cand p.1 + p8Cand p.2) = false ∧
        (Pi.single 1 1 + Pi.single 2 1 + Pi.single 3 1) + p8Cand p.1 + p8Cand p.2 ≠
          p8Cand p.1 ∧
        p8IsInit ((Pi.single 1 1 + Pi.single 2 1 + Pi.single 3 1) +
          p8Cand p.1) = false) := by
  decide

/-- The path graph `pathGraph 8` (`P₈`) is not set-sequential. -/
theorem not_isSetSequential_pathGraph_eight : ¬ IsSetSequential (pathGraph 8) := by
  classical
  intro hG
  obtain ⟨m, hm⟩ := (isSetSequential_iff (pathGraph 8)).mp hG
  have htree : (pathGraph 8).IsTree := isTree_pathGraph.mpr (by decide : 8 ≠ 0)
  have hm4 : m = 4 := hm.tree_dim_eq htree (by simp : Fintype.card (Fin 8) = 2 ^ 3)
  subst hm4
  obtain ⟨L⟩ := (isSetSequentialDim_def (pathGraph 8) 4).mp hm
  have hlin := p8_first_four_linearIndependent L
  let b := basisOfPiSpaceOfLinearIndependent hlin
  let eStd := Pi.basisFun (_root_.ZMod 2) (Fin 4)
  let T : (Fin 4 → _root_.ZMod 2) ≃ₗ[_root_.ZMod 2] (Fin 4 → _root_.ZMod 2) :=
    b.equiv eStd (Equiv.refl (Fin 4))
  let L' : SetSequentialLabeling (pathGraph 8) 4 := L.compLinearEquiv T
  have hb_apply : ∀ i : Fin 4, T (![L 0, L 1, L 2, L 3] i) = Pi.single i 1 := by
    intro i
    have hbi : b i = ![L 0, L 1, L 2, L 3] i :=
      congrFun (coe_basisOfPiSpaceOfLinearIndependent hlin) i
    rw [← hbi]
    simp [T, eStd]
  have h0 : L' 0 = Pi.single 0 1 := by simpa [L'] using hb_apply 0
  have h1 : L' 1 = Pi.single 1 1 := by simpa [L'] using hb_apply 1
  have h2 : L' 2 = Pi.single 2 1 := by simpa [L'] using hb_apply 2
  have h3 : L' 3 = Pi.single 3 1 := by simpa [L'] using hb_apply 3
  have heven := L'.sum_evenDegree_eq_zero (by decide : 2 ≤ 4)
  rw [p8_evenDegree_finset] at heven
  have hsum6 : L' 1 + L' 2 + L' 3 + L' 4 + L' 5 + L' 6 = 0 := by
    simpa [add_assoc] using heven
  have h6_eq : L' 6 = (L' 1 + L' 2 + L' 3) + L' 4 + L' 5 := by
    have h := vec_eq_of_add_eq_zero hsum6
    exact h.symm
  have h56_eq : L' 5 + L' 6 = (L' 1 + L' 2 + L' 3) + L' 4 := by
    rw [h6_eq]
    calc
      L' 5 + ((L' 1 + L' 2 + L' 3) + L' 4 + L' 5)
          = ((L' 1 + L' 2 + L' 3) + L' 4) + (L' 5 + L' 5) := by abel
      _ = (L' 1 + L' 2 + L' 3) + L' 4 := by rw [vec_add_self, add_zero]
  have h4_false : p8IsInit (L' 4) = false := by
    simpa [combinedLabel_inl] using
      p8_isInit_false_of_not_init L' h0 h1 h2 h3 (Sum.inl 4)
        (by decide) (by decide) (by decide) (by decide)
        Sum.inl_ne_inr Sum.inl_ne_inr Sum.inl_ne_inr
  have h5_false : p8IsInit (L' 5) = false := by
    simpa [combinedLabel_inl] using
      p8_isInit_false_of_not_init L' h0 h1 h2 h3 (Sum.inl 5)
        (by decide) (by decide) (by decide) (by decide)
        Sum.inl_ne_inr Sum.inl_ne_inr Sum.inl_ne_inr
  let a : Fin 8 := p8CandIdx (L' 4)
  let c : Fin 8 := p8CandIdx (L' 5)
  have ha : L' 4 = p8Cand a := p8_eq_cand_of_isInit_false h4_false
  have hc : L' 5 = p8Cand c := p8_eq_cand_of_isInit_false h5_false
  have hac_ne : a ≠ c := by
    intro heq
    have h45 : L' 4 = L' 5 := by rw [ha, hc, heq]
    exact absurd (vertex_injective L' h45) (by decide)
  have he34_false : p8IsInit (Pi.single 3 1 + p8Cand a) = false := by
    have h := p8_isInit_false_of_not_init L' h0 h1 h2 h3 (Sum.inr (p8Edge 3))
      Sum.inl_ne_inr.symm Sum.inl_ne_inr.symm Sum.inl_ne_inr.symm Sum.inl_ne_inr.symm
      (fun h ↦ absurd (p8Edge_injective (Sum.inr.inj h)) (by decide))
      (fun h ↦ absurd (p8Edge_injective (Sum.inr.inj h)) (by decide))
      (fun h ↦ absurd (p8Edge_injective (Sum.inr.inj h)) (by decide))
    simpa [combinedLabel_inr, edgeSumLabel_p8Edge, h3, ha] using h
  have he45_false : p8IsInit (p8Cand a + p8Cand c) = false := by
    have h := p8_isInit_false_of_not_init L' h0 h1 h2 h3 (Sum.inr (p8Edge 4))
      Sum.inl_ne_inr.symm Sum.inl_ne_inr.symm Sum.inl_ne_inr.symm Sum.inl_ne_inr.symm
      (fun h ↦ absurd (p8Edge_injective (Sum.inr.inj h)) (by decide))
      (fun h ↦ absurd (p8Edge_injective (Sum.inr.inj h)) (by decide))
      (fun h ↦ absurd (p8Edge_injective (Sum.inr.inj h)) (by decide))
    simpa [combinedLabel_inr, edgeSumLabel_p8Edge, ha, hc] using h
  have hv6_false :
      p8IsInit ((Pi.single 1 1 + Pi.single 2 1 + Pi.single 3 1) +
        p8Cand a + p8Cand c) = false := by
    have h := p8_isInit_false_of_not_init L' h0 h1 h2 h3 (Sum.inl 6)
      (by decide) (by decide) (by decide) (by decide)
      Sum.inl_ne_inr Sum.inl_ne_inr Sum.inl_ne_inr
    simpa [combinedLabel_inl, h6_eq, h1, h2, h3, ha, hc] using h
  have hv6_ne_v4 :
      (Pi.single 1 1 + Pi.single 2 1 + Pi.single 3 1) + p8Cand a + p8Cand c ≠
        p8Cand a := by
    intro heq
    have h64 : L' 6 = L' 4 := by
      rw [h6_eq, h1, h2, h3, ha, hc]
      exact heq
    exact absurd (vertex_injective L' h64) (by decide)
  have he56_false :
      p8IsInit ((Pi.single 1 1 + Pi.single 2 1 + Pi.single 3 1) + p8Cand a) = false := by
    have h := p8_isInit_false_of_not_init L' h0 h1 h2 h3 (Sum.inr (p8Edge 5))
      Sum.inl_ne_inr.symm Sum.inl_ne_inr.symm Sum.inl_ne_inr.symm Sum.inl_ne_inr.symm
      (fun h ↦ absurd (p8Edge_injective (Sum.inr.inj h)) (by decide))
      (fun h ↦ absurd (p8Edge_injective (Sum.inr.inj h)) (by decide))
      (fun h ↦ absurd (p8Edge_injective (Sum.inr.inj h)) (by decide))
    simpa [combinedLabel_inr, edgeSumLabel_p8Edge, h56_eq, h1, h2, h3, ha] using h
  exact p8_no_valid_cand_pair (a, c)
    ⟨hac_ne, he34_false, he45_false, hv6_false, hv6_ne_v4, he56_false⟩

end PathEight

/-! ### 5. Sharpness Witness for Hegde's Three-Even-Degree Obstruction -/

/-- The edgeless graph on `3` vertices (`⊥ : SimpleGraph (Fin 3)`) is `2`-dimensionally
set-sequential, witnessing that Hegde's three-even-degree obstruction fails without the adjacency
hypothesis (all `3` vertices of `⊥ : SimpleGraph (Fin 3)` have even degree `0`). -/
theorem isSetSequentialDim_edgeless_three :
    IsSetSequentialDim (⊥ : _root_.SimpleGraph (Fin 3)) 2 := by
  let f : Fin 3 → Fin 2 → _root_.ZMod 2
    | 0 => ![1, 0]
    | 1 => ![0, 1]
    | 2 => ![1, 1]
  refine (isSetSequentialDim_def (⊥ : _root_.SimpleGraph (Fin 3)) 2).mpr
    ⟨SetSequentialLabeling.ofInjective f ?_ ?_ ?_⟩
  · rintro (v | ⟨ed, hed⟩)
    · simp only [combinedLabel_inl]
      fin_cases v
      · intro h; exact absurd (congrFun h 0) (by decide)
      · intro h; exact absurd (congrFun h 1) (by decide)
      · intro h; exact absurd (congrFun h 0) (by decide)
    · induction ed using Sym2.inductionOn with
      | _ u w => exact False.elim hed
  · rintro (v₁ | ⟨ed₁, hed₁⟩) (v₂ | ⟨ed₂, hed₂⟩) heq
    · simp only [combinedLabel_inl] at heq
      fin_cases v₁ <;> fin_cases v₂
      · rfl
      · exact absurd (congrFun heq 0) (by decide)
      · exact absurd (congrFun heq 1) (by decide)
      · exact absurd (congrFun heq 0) (by decide)
      · rfl
      · exact absurd (congrFun heq 0) (by decide)
      · exact absurd (congrFun heq 1) (by decide)
      · exact absurd (congrFun heq 0) (by decide)
      · rfl
    · induction ed₂ using Sym2.inductionOn with
      | _ u w => exact False.elim hed₂
    · induction ed₁ using Sym2.inductionOn with
      | _ u w => exact False.elim hed₁
    · induction ed₁ using Sym2.inductionOn with
      | _ u w => exact False.elim hed₁
  · simp

/-- The edgeless graph on `3` vertices (`⊥ : SimpleGraph (Fin 3)`) is set-sequential. -/
theorem isSetSequential_edgeless_three :
    IsSetSequential (⊥ : _root_.SimpleGraph (Fin 3)) :=
  (isSetSequential_def (⊥ : _root_.SimpleGraph (Fin 3))).mpr
    ⟨2, isSetSequentialDim_edgeless_three⟩

end PaperLib.SimpleGraph
