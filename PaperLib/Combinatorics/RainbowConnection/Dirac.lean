module

public import PaperLib.Combinatorics.RainbowConnection.Basic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Dirac Minimum-Degree Bound for Rainbow Connection

This module proves the unconditional Dirac minimum-degree bound for rainbow connectivity: every
finite simple graph `G` on `n` vertices whose minimum degree is at least `n / 2` satisfies
`G.rainbowConnectionNumber ≤ 3` (and is connected whenever `V` is nonempty).

For `n ≤ 3` the bound follows from `G.rainbowConnectionNumber ≤ n - 1 ≤ 2`. For `n ≥ 4`, fixing any
non-adjacent pair `u ≠ v` and conditioning on edges incident to `v`, inclusion-exclusion
yields at least two common neighbors `z ∈ N(u) ∩ N(v)` together with two distinct relays
`w₁(x) ≠ w₂(x)` in `N(v)` for every `x ∈ N(u) \ N(v)`. Over uniform `3`-edge-colorings, each fixed
non-adjacent pair fails with probability at most `(1 / 9) * (17 / 27) ^ (d - 2)`, whose union bound
over `#Gᶜ.edgeFinset ≤ n * (n - 1 - d) / 2` non-adjacent unordered pairs is strictly below `1` for
all `n ≥ 4`.

## Main results

- `PaperLib.SimpleGraph.connected_of_half_card_le_degree`: nonempty finite graphs with
  `|V| ≤ 2 * δ(G)` are connected.
- `PaperLib.SimpleGraph.rainbowConnectionNumber_le_three_of_half_card_le_degree`: unconditional
  `rc(G) ≤ 3` under `∀ v, Fintype.card V ≤ 2 * G.degree v`.
- `PaperLib.SimpleGraph.rainbowConnectionNumber_le_three_of_half_card_le_degree_real`:
  real-threshold corollary under `∀ v, (Fintype.card V : ℝ) / 2 ≤ (G.degree v : ℝ)`.

## References

- Y. Caro, A. Lev, Y. Roditty, Z. Tuza, and R. Yuster, *On Rainbow Connection*, The Electronic
  Journal of Combinatorics (2008), DOI `10.37236/781`.
- M. Krivelevich and R. Yuster, *The rainbow connection of a graph is (at most) reciprocal to its
  minimum degree*, Journal of Graph Theory (2010), DOI `10.1002/jgt.20418`.
- L. S. Chandran, A. Das, D. Rajendraprasad, and N. M. Varma, *Rainbow connection number and
  connected dominating sets*, Journal of Graph Theory (2012), DOI `10.1002/jgt.20643`.
- N. Alon and J. H. Spencer, *The Probabilistic Method*, Wiley, 2000,
  DOI `10.1002/0471722154`.
- G. Chartrand and P. Zhang, *Chromatic Graph Theory*, Chapman and Hall/CRC, 2008,
  DOI `10.1201/9780429438868`.
-/

public section

open scoped Finset

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section DiracHelpers

private lemma dirac_two_relay_bad_count_le (c₁ c₂ : Fin 3) :
    ((Finset.univ : Finset (Fin 3 × Fin 3 × Fin 3)).filter fun q ↦
      ¬ (q.1 ≠ q.2.1 ∧ q.1 ≠ c₁ ∧ q.2.1 ≠ c₁) ∧
      ¬ (q.1 ≠ q.2.2 ∧ q.1 ≠ c₂ ∧ q.2.2 ≠ c₂)).card ≤ 17 := by
  revert c₁ c₂
  decide

private lemma dirac_pair_arithmetic {n d : ℕ} (hn4 : 4 ≤ n) (hd : n ≤ 2 * d) :
    (n * (n - 1 - d) / 2 : ℕ) * 17 ^ (d - 2) < 9 * 27 ^ (d - 2) := by
  have hd2 : 2 ≤ d := by omega
  have hsub_le : n - 1 - d ≤ d - 1 := by omega
  have hpair_le : n * (n - 1 - d) / 2 ≤ d * (d - 1) := by
    have hmul : n * (n - 1 - d) ≤ 2 * (d * (d - 1)) := by
      calc n * (n - 1 - d) ≤ (2 * d) * (d - 1) := Nat.mul_le_mul hd hsub_le
        _ = 2 * (d * (d - 1)) := by ring
    exact Nat.div_le_of_le_mul hmul
  suffices h_d : ∀ m : ℕ, (m + 2) * (m + 1) * 17 ^ m < 9 * 27 ^ m by
    have hm := h_d (d - 2)
    rw [show d - 2 + 2 = d by omega, show d - 2 + 1 = d - 1 by omega] at hm
    exact (Nat.mul_le_mul_right (17 ^ (d - 2)) hpair_le).trans_lt hm
  intro m
  induction m with
  | zero => norm_num
  | succ m ih =>
    match m with
    | 0 => norm_num
    | 1 => norm_num
    | 2 => norm_num
    | k + 3 =>
      have hstep : (k + 3 + 1 + 2) * 17 ≤ (k + 3 + 1) * 27 := by omega
      calc (k + 3 + 1 + 2) * (k + 3 + 1 + 1) * 17 ^ (k + 3 + 1)
          = ((k + 3 + 1 + 2) * 17) * (k + 3 + 2) * 17 ^ (k + 3) := by ring
        _ ≤ ((k + 3 + 1) * 27) * (k + 3 + 2) * 17 ^ (k + 3) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hstep)
        _ = 27 * ((k + 3 + 2) * (k + 3 + 1) * 17 ^ (k + 3)) := by ring
        _ < 27 * (9 * 27 ^ (k + 3)) := Nat.mul_lt_mul_of_pos_left ih (by norm_num)
        _ = 9 * 27 ^ (k + 3 + 1) := by ring

private lemma dirac_common_neighbors_ge_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hdeg : ∀ w : V, d ≤ G.degree w) (hd_half : Fintype.card V ≤ 2 * d)
    {w v : V} (hwv : w ≠ v) (hnwv : ¬ G.Adj w v) :
    2 ≤ (G.neighborFinset w ∩ G.neighborFinset v).card := by
  have hun_sub : G.neighborFinset w ∪ G.neighborFinset v ⊆ (Finset.univ.erase w).erase v := by
    intro z hz
    rw [Finset.mem_erase, Finset.mem_erase]
    rcases Finset.mem_union.mp hz with hzw | hzv
    · rw [G.mem_neighborFinset w z] at hzw
      exact ⟨fun h ↦ hnwv (h ▸ hzw), hzw.ne', Finset.mem_univ z⟩
    · rw [G.mem_neighborFinset v z] at hzv
      exact ⟨hzv.ne', fun h ↦ hnwv (h ▸ hzv).symm, Finset.mem_univ z⟩
  have hun_le : (G.neighborFinset w ∪ G.neighborFinset v).card ≤ Fintype.card V - 2 := by
    have h1 := Finset.card_le_card hun_sub
    have hvw : v ∈ Finset.univ.erase w := Finset.mem_erase.mpr ⟨hwv.symm, Finset.mem_univ v⟩
    rw [Finset.card_erase_of_mem hvw, Finset.card_erase_of_mem (Finset.mem_univ w),
      Finset.card_univ] at h1
    omega
  have hsum := Finset.card_union_add_card_inter (G.neighborFinset w) (G.neighborFinset v)
  have hcard2 : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨w, v, hwv⟩
  have hdw : d ≤ (G.neighborFinset w).card := hdeg w
  have hdv : d ≤ (G.neighborFinset v).card := hdeg v
  omega

private structure DiracPairGadget {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (u v : V) where
  C₀ : Finset V
  A₀ : Finset V
  hC₀_sub : C₀ ⊆ G.neighborFinset u ∩ G.neighborFinset v
  hA₀_sub : A₀ ⊆ G.neighborFinset u \ G.neighborFinset v
  hC₀_ge2 : 2 ≤ C₀.card
  hsum_d : C₀.card + A₀.card = d
  w₁ : A₀ → V
  w₂ : A₀ → V
  hw₁_mem : ∀ x : A₀, w₁ x ∈ G.neighborFinset v
  hw₂_mem : ∀ x : A₀, w₂ x ∈ G.neighborFinset v
  hw_ne : ∀ x : A₀, w₁ x ≠ w₂ x
  hxw₁ : ∀ x : A₀, G.Adj x.1 (w₁ x)
  hxw₂ : ∀ x : A₀, G.Adj x.1 (w₂ x)
  freeEdge : (C₀ ⊕ (A₀ × Fin 3)) ↪ G.edgeSet
  hfree_inl : ∀ z : C₀, (freeEdge (Sum.inl z)).1 = s(u, z.1)
  hfree_inr0 : ∀ x : A₀, (freeEdge (Sum.inr (x, 0))).1 = s(u, x.1)
  hfree_inr1 : ∀ x : A₀, (freeEdge (Sum.inr (x, 1))).1 = s(x.1, w₁ x)
  hfree_inr2 : ∀ x : A₀, (freeEdge (Sum.inr (x, 2))).1 = s(x.1, w₂ x)
  hfree_not_v : ∀ idx, v ∉ (freeEdge idx).1

private lemma nonempty_diracPairGadget {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hd2 : 2 ≤ d)
    (hdeg : ∀ w : V, d ≤ G.degree w) (hd_half : Fintype.card V ≤ 2 * d)
    {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v) :
    Nonempty (DiracPairGadget G d u v) := by
  let Nu := G.neighborFinset u
  let Nv := G.neighborFinset v
  let C : Finset V := Nu ∩ Nv
  let A : Finset V := Nu \ Nv
  have hCA_disj : Disjoint C A := Finset.disjoint_sdiff.mono_left Finset.inter_subset_right
  have hCA_card : C.card + A.card = G.degree u := by
    have hun : C ∪ A = Nu := by ext z; simp [C, A]
    rw [← Finset.card_union_of_disjoint hCA_disj, hun, _root_.SimpleGraph.degree]
  have hk_ge2 : 2 ≤ C.card := dirac_common_neighbors_ge_two hdeg hd_half huv hnadj
  obtain ⟨C₀, A₀, hC₀_sub, hA₀_sub, hC₀_ge2, hsum_d⟩ :
      ∃ C₀ A₀ : Finset V, C₀ ⊆ C ∧ A₀ ⊆ A ∧ 2 ≤ C₀.card ∧ C₀.card + A₀.card = d := by
    by_cases hdC : d ≤ C.card
    · obtain ⟨C₀, hC₀_sub, hC₀_card⟩ := Finset.exists_subset_card_eq hdC
      exact ⟨C₀, ∅, hC₀_sub, Finset.empty_subset _, by rw [hC₀_card]; exact hd2, by simp [hC₀_card]⟩
    · have hneed : d - C.card ≤ A.card := by have := hdeg u; omega
      obtain ⟨A₀, hA₀_sub, hA₀_card⟩ := Finset.exists_subset_card_eq hneed
      exact ⟨C, A₀, Finset.Subset.refl C, hA₀_sub, hk_ge2, by omega⟩
  have hex_two : ∀ x : A₀, ∃ w₁ w₂ : V, w₁ ∈ Nv ∧ w₂ ∈ Nv ∧ w₁ ≠ w₂ ∧
      G.Adj x.1 w₁ ∧ G.Adj x.1 w₂ := by
    intro x
    have hxA : x.1 ∈ A := hA₀_sub x.2
    have hx_not_Nv : x.1 ∉ Nv := (Finset.mem_sdiff.mp hxA).2
    have hxv : x.1 ≠ v := fun h ↦
      hnadj (h ▸ (G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp hxA).1)
    have hnxv : ¬ G.Adj x.1 v := fun h ↦ hx_not_Nv ((G.mem_neighborFinset _ _).mpr h.symm)
    obtain ⟨S, hS_sub, hS_card⟩ :=
      Finset.exists_subset_card_eq (dirac_common_neighbors_ge_two hdeg hd_half hxv hnxv)
    rcases Finset.card_eq_two.mp hS_card with ⟨w₁, w₂, hw_ne, rfl⟩
    have hw₁ := hS_sub (Finset.mem_insert_self w₁ {w₂})
    have hw₂ := hS_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self w₂))
    rw [Finset.mem_inter, G.mem_neighborFinset x.1 w₁] at hw₁
    rw [Finset.mem_inter, G.mem_neighborFinset x.1 w₂] at hw₂
    exact ⟨w₁, w₂, hw₁.2, hw₂.2, hw_ne, hw₁.1, hw₂.1⟩
  let w₁ : A₀ → V := fun x ↦ Classical.choose (hex_two x)
  let w₂ : A₀ → V := fun x ↦ Classical.choose (Classical.choose_spec (hex_two x))
  have hw_spec : ∀ x : A₀, w₁ x ∈ Nv ∧ w₂ x ∈ Nv ∧ w₁ x ≠ w₂ x ∧
      G.Adj x.1 (w₁ x) ∧ G.Adj x.1 (w₂ x) :=
    fun x ↦ Classical.choose_spec (Classical.choose_spec (hex_two x))
  let fEdge : C₀ ⊕ (A₀ × Fin 3) → G.edgeSet := fun idx ↦
    match idx with
    | Sum.inl z => ⟨s(u, z.1), (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp (hC₀_sub z.2)).1⟩
    | Sum.inr (x, 0) =>
        ⟨s(u, x.1), (G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp (hA₀_sub x.2)).1⟩
    | Sum.inr (x, 1) => ⟨s(x.1, w₁ x), (hw_spec x).2.2.2.1⟩
    | Sum.inr (x, 2) => ⟨s(x.1, w₂ x), (hw_spec x).2.2.2.2⟩
  have hu_not_A : u ∉ A := fun h ↦
    G.loopless.irrefl u ((G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp h).1)
  have hu_not_Nv : u ∉ Nv := fun h ↦ hnadj ((G.mem_neighborFinset _ _).mp h).symm
  have hnot_v : ∀ idx, v ∉ (fEdge idx).1 := by
    intro idx hv_mem
    rcases idx with z | ⟨x, j⟩
    · rcases Sym2.mem_iff.mp hv_mem with hv_eq | hv_eq
      · exact huv hv_eq.symm
      · have hzv : G.Adj v z.1 :=
          (G.mem_neighborFinset v z.1).mp (Finset.mem_inter.mp (hC₀_sub z.2)).2
        exact G.loopless.irrefl v (hv_eq.symm ▸ hzv)
    · fin_cases j <;> rcases Sym2.mem_iff.mp hv_mem with hv_eq | hv_eq
      · exact huv hv_eq.symm
      · exact hnadj (hv_eq ▸ (G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp (hA₀_sub x.2)).1)
      · exact hnadj (hv_eq ▸ (G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp (hA₀_sub x.2)).1)
      · have hw1v : G.Adj v (w₁ x) := (G.mem_neighborFinset v (w₁ x)).mp (hw_spec x).1
        exact G.loopless.irrefl v (hv_eq.symm ▸ hw1v)
      · exact hnadj (hv_eq ▸ (G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp (hA₀_sub x.2)).1)
      · have hw2v : G.Adj v (w₂ x) := (G.mem_neighborFinset v (w₂ x)).mp (hw_spec x).2.1
        exact G.loopless.irrefl v (hv_eq.symm ▸ hw2v)
  have hmem_A : ∀ idx y, y ∈ (fEdge idx).1 → y ∈ A →
      ∃ (x : A₀) (j : Fin 3), idx = Sum.inr (x, j) ∧ y = x.1 := by
    intro idx y hy_edge hyA
    rcases idx with z | ⟨x, j⟩
    · rcases Sym2.mem_iff.mp hy_edge with rfl | rfl
      · exact (hu_not_A hyA).elim
      · exact (Finset.disjoint_left.mp hCA_disj (hC₀_sub z.2) hyA).elim
    · refine ⟨x, j, rfl, ?_⟩
      fin_cases j <;> rcases Sym2.mem_iff.mp hy_edge with rfl | rfl
      · exact (hu_not_A hyA).elim
      · rfl
      · rfl
      · exact ((Finset.mem_sdiff.mp hyA).2 (hw_spec x).1).elim
      · rfl
      · exact ((Finset.mem_sdiff.mp hyA).2 (hw_spec x).2.1).elim
  have hinj : Function.Injective fEdge := by
    intro i₁ i₂ heq
    have hs : (fEdge i₁).1 = (fEdge i₂).1 := Subtype.mk.inj heq
    rcases i₁ with z₁ | ⟨x₁, j₁⟩
    · rcases i₂ with z₂ | ⟨x₂, j₂⟩
      · rcases Sym2.eq_iff.mp hs with ⟨_, h⟩ | ⟨hu_z₂, _⟩
        · exact congrArg Sum.inl (Subtype.ext h)
        · exact (hu_not_Nv (hu_z₂ ▸ (Finset.mem_inter.mp (hC₀_sub z₂.2)).2)).elim
      · have hx₂_in : x₂.1 ∈ (fEdge (Sum.inr (x₂, j₂))).1 := by fin_cases j₂ <;> simp [fEdge]
        rcases hmem_A (Sum.inl z₁) x₂.1 (hs ▸ hx₂_in) (hA₀_sub x₂.2) with ⟨_, _, h, _⟩
        exact nomatch h
    · have hx₁_in : x₁.1 ∈ (fEdge (Sum.inr (x₁, j₁))).1 := by fin_cases j₁ <;> simp [fEdge]
      rcases hmem_A i₂ x₁.1 (hs ▸ hx₁_in) (hA₀_sub x₁.2) with ⟨x₂, j₂, rfl, hx_eq⟩
      obtain rfl : x₁ = x₂ := Subtype.ext hx_eq
      let endpt : Fin 3 → V := fun j ↦
        if j = 0 then u else if j = 1 then w₁ x₁ else w₂ x₁
      have hother : ∀ j : Fin 3, (fEdge (Sum.inr (x₁, j))).1 = s(x₁.1, endpt j) := by
        intro j; fin_cases j <;> simp [fEdge, endpt, Sym2.eq_swap]
      rw [hother j₁, hother j₂] at hs
      have hy_eq : endpt j₁ = endpt j₂ := by
        rcases Sym2.eq_iff.mp hs with ⟨_, h⟩ | ⟨hx_y₂, _⟩
        · exact h
        · exfalso
          fin_cases j₂
          · dsimp [endpt] at hx_y₂; exact hu_not_A (hx_y₂ ▸ hA₀_sub x₁.2)
          · dsimp [endpt] at hx_y₂; exact (hw_spec x₁).2.2.2.1.ne hx_y₂
          · dsimp [endpt] at hx_y₂; exact (hw_spec x₁).2.2.2.2.ne hx_y₂
      have hspec := hw_spec x₁
      fin_cases j₁ <;> fin_cases j₂ <;> dsimp [endpt] at hy_eq <;> first
        | rfl
        | exact (hu_not_Nv (hy_eq ▸ hspec.1)).elim
        | exact (hu_not_Nv (hy_eq ▸ hspec.2.1)).elim
        | exact (hspec.2.2.1 hy_eq).elim
        | exact (hspec.2.2.1 hy_eq.symm).elim
  exact ⟨⟨C₀, A₀, hC₀_sub, hA₀_sub, hC₀_ge2, hsum_d, w₁, w₂,
    fun x ↦ (hw_spec x).1, fun x ↦ (hw_spec x).2.1, fun x ↦ (hw_spec x).2.2.1,
    fun x ↦ (hw_spec x).2.2.2.1, fun x ↦ (hw_spec x).2.2.2.2,
    ⟨fEdge, hinj⟩, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, hnot_v⟩⟩

private lemma dirac_v_not_free {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {u v : V}
    (gad : DiracPairGadget G d u v) {y : V} (hy : G.Adj y v) :
    (⟨s(y, v), hy⟩ : G.edgeSet) ∉ Finset.univ.map gad.freeEdge := by
  intro hmem
  rcases Finset.mem_map.mp hmem with ⟨idx, _, hidx⟩
  exact gad.hfree_not_v idx (hidx ▸ Sym2.mem_mk_right y v)

private def diracBadPred {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {u v : V}
    (gad : DiracPairGadget G d u v)
    (r_col : {e : G.edgeSet // e ∉ Finset.univ.map gad.freeEdge} → Fin 3)
    (f_col : (gad.C₀ ⊕ (gad.A₀ × Fin 3)) → Fin 3) : Prop :=
  (∀ z : gad.C₀,
    let hzv : G.Adj z.1 v :=
      ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp (gad.hC₀_sub z.2)).2).symm
    f_col (Sum.inl z) = r_col ⟨⟨s(z.1, v), hzv⟩, dirac_v_not_free gad hzv⟩) ∧
  (∀ x : gad.A₀,
    let hw1v : G.Adj (gad.w₁ x) v := ((G.mem_neighborFinset _ _).mp (gad.hw₁_mem x)).symm
    let hw2v : G.Adj (gad.w₂ x) v := ((G.mem_neighborFinset _ _).mp (gad.hw₂_mem x)).symm
    let c₁ := r_col ⟨⟨s(gad.w₁ x, v), hw1v⟩, dirac_v_not_free gad hw1v⟩
    let c₂ := r_col ⟨⟨s(gad.w₂ x, v), hw2v⟩, dirac_v_not_free gad hw2v⟩
    let q := (f_col (Sum.inr (x, 0)), f_col (Sum.inr (x, 1)), f_col (Sum.inr (x, 2)))
    ¬ (q.1 ≠ q.2.1 ∧ q.1 ≠ c₁ ∧ q.2.1 ≠ c₁) ∧
    ¬ (q.1 ≠ q.2.2 ∧ q.1 ≠ c₂ ∧ q.2.2 ≠ c₂))

private lemma dirac_badPred_of_not_rainbow {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {u v : V}
    (gad : DiracPairGadget G d u v) (c : G.EdgeLabeling (Fin 3))
    (hnot_rc : ¬ RainbowConnectedPair G c u v) :
    diracBadPred gad (fun r ↦ c r.1) (fun idx ↦ c (gad.freeEdge idx)) := by
  refine ⟨fun z ↦ ?_, fun x ↦ ?_⟩
  · let huz : G.Adj u z.1 :=
      (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp (gad.hC₀_sub z.2)).1
    let hzv : G.Adj z.1 v :=
      ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp (gad.hC₀_sub z.2)).2).symm
    by_contra hne
    apply hnot_rc
    refine ⟨Walk.cons huz hzv.toWalk, (Walk.isRainbow_cons_toWalk_iff huz hzv c).mpr ?_⟩
    have heq_e : gad.freeEdge (Sum.inl z) = ⟨s(u, z.1), huz⟩ := Subtype.ext (gad.hfree_inl z)
    exact heq_e ▸ hne
  · let hux : G.Adj u x.1 :=
      (G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp (gad.hA₀_sub x.2)).1
    let hw1v : G.Adj (gad.w₁ x) v := ((G.mem_neighborFinset _ _).mp (gad.hw₁_mem x)).symm
    let hw2v : G.Adj (gad.w₂ x) v := ((G.mem_neighborFinset _ _).mp (gad.hw₂_mem x)).symm
    have he0 : gad.freeEdge (Sum.inr (x, 0)) = ⟨s(u, x.1), hux⟩ := Subtype.ext (gad.hfree_inr0 x)
    have he1 : gad.freeEdge (Sum.inr (x, 1)) = ⟨s(x.1, gad.w₁ x), gad.hxw₁ x⟩ :=
      Subtype.ext (gad.hfree_inr1 x)
    have he2 : gad.freeEdge (Sum.inr (x, 2)) = ⟨s(x.1, gad.w₂ x), gad.hxw₂ x⟩ :=
      Subtype.ext (gad.hfree_inr2 x)
    refine ⟨fun h1 ↦ hnot_rc ⟨Walk.cons hux (Walk.cons (gad.hxw₁ x) hw1v.toWalk), ?_⟩,
      fun h2 ↦ hnot_rc ⟨Walk.cons hux (Walk.cons (gad.hxw₂ x) hw2v.toWalk), ?_⟩⟩
    · simp only [Adj.toWalk, Walk.isRainbow_cons, Walk.isRainbow_nil, Walk.edgeList_cons,
        Walk.edgeList_nil, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
        or_false, not_or, not_false_eq_true, and_true]
      have hc0 : c (gad.freeEdge (Sum.inr (x, 0))) = c ⟨s(u, x.1), hux⟩ := congrArg c he0
      have hc1 : c (gad.freeEdge (Sum.inr (x, 1))) = c ⟨s(x.1, gad.w₁ x), gad.hxw₁ x⟩ :=
        congrArg c he1
      exact ⟨⟨hc0 ▸ hc1 ▸ h1.1, hc0 ▸ h1.2.1⟩, hc1 ▸ h1.2.2⟩
    · simp only [Adj.toWalk, Walk.isRainbow_cons, Walk.isRainbow_nil, Walk.edgeList_cons,
        Walk.edgeList_nil, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
        or_false, not_or, not_false_eq_true, and_true]
      have hc0 : c (gad.freeEdge (Sum.inr (x, 0))) = c ⟨s(u, x.1), hux⟩ := congrArg c he0
      have hc2 : c (gad.freeEdge (Sum.inr (x, 2))) = c ⟨s(x.1, gad.w₂ x), gad.hxw₂ x⟩ :=
        congrArg c he2
      exact ⟨⟨hc0 ▸ hc2 ▸ h2.1, hc0 ▸ h2.2.1⟩, hc2 ▸ h2.2.2⟩

private lemma card_bad_three_colorings_pair_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hd2 : 2 ≤ d)
    (hdeg : ∀ w : V, d ≤ G.degree w) (hd_half : Fintype.card V ≤ 2 * d)
    {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v)
    (Bad : Finset (G.EdgeLabeling (Fin 3)))
    (hBad : ∀ c ∈ Bad, ¬ RainbowConnectedPair G c u v) :
    Bad.card * (9 * 27 ^ (d - 2)) ≤
      Fintype.card (G.EdgeLabeling (Fin 3)) * 17 ^ (d - 2) := by
  classical
  obtain ⟨gad⟩ := nonempty_diracPairGadget hd2 hdeg hd_half huv hnadj
  let FreeIdx := gad.C₀ ⊕ (gad.A₀ × Fin 3)
  let FreeSet : Finset G.edgeSet := Finset.univ.map gad.freeEdge
  let Rest : Type _ := {e : G.edgeSet // e ∉ FreeSet}
  let splitEquiv : G.EdgeLabeling (Fin 3) ≃ (Rest → Fin 3) × (FreeIdx → Fin 3) :=
    { toFun := fun c ↦ (fun r ↦ c r.1, fun idx ↦ c (gad.freeEdge idx))
      invFun := fun p e ↦
        if h : e ∈ FreeSet then
          p.2 (Classical.choose (Finset.mem_map.mp h))
        else p.1 ⟨e, h⟩
      left_inv := fun c ↦ by
        funext e
        by_cases h : e ∈ FreeSet
        · simp only [h, ↓reduceDIte]
          exact congrArg c (Classical.choose_spec (Finset.mem_map.mp h)).2
        · simp only [h, ↓reduceDIte]
      right_inv := fun ⟨p₁, p₂⟩ ↦ Prod.ext (funext fun r ↦ by simp only [r.2, ↓reduceDIte]; rfl)
        (funext fun r ↦ by
          have hmem : gad.freeEdge r ∈ FreeSet :=
            Finset.mem_map_of_mem gad.freeEdge (Finset.mem_univ r)
          simp only [hmem, ↓reduceDIte]
          rw [gad.freeEdge.injective (Classical.choose_spec (Finset.mem_map.mp hmem)).2]) }
  let badPred := diracBadPred gad
  let freeSplit : (FreeIdx → Fin 3) ≃ (gad.C₀ → Fin 3) × (gad.A₀ → Fin 3 × Fin 3 × Fin 3) :=
    (Equiv.sumArrowEquivProdArrow gad.C₀ (gad.A₀ × Fin 3) (Fin 3)).trans
      (Equiv.prodCongr (Equiv.refl _)
        ((Equiv.curry gad.A₀ (Fin 3) (Fin 3)).trans
          (Equiv.arrowCongr (Equiv.refl gad.A₀)
            { toFun := fun g ↦ (g 0, g 1, g 2)
              invFun := fun t j ↦ match j with | 0 => t.1 | 1 => t.2.1 | 2 => t.2.2
              left_inv := fun g ↦ by ext j; fin_cases j <;> rfl
              right_inv := fun ⟨_, _, _⟩ ↦ rfl })))
  have hfiber_le : ∀ r_col : Rest → Fin 3,
      ((Finset.univ : Finset (FreeIdx → Fin 3)).filter (badPred r_col)).card ≤
        17 ^ gad.A₀.card := by
    intro r_col
    let S_C : Finset (gad.C₀ → Fin 3) :=
      {fun (z : gad.C₀) ↦
        let hzv : G.Adj z.1 v :=
        ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp (gad.hC₀_sub z.2)).2).symm
        r_col ⟨⟨s(z.1, v), hzv⟩, dirac_v_not_free gad hzv⟩}
    let S_A (x : gad.A₀) : Finset (Fin 3 × Fin 3 × Fin 3) :=
      let hw1v : G.Adj (gad.w₁ x) v := ((G.mem_neighborFinset _ _).mp (gad.hw₁_mem x)).symm
      let hw2v : G.Adj (gad.w₂ x) v := ((G.mem_neighborFinset _ _).mp (gad.hw₂_mem x)).symm
      let c₁ := r_col ⟨⟨s(gad.w₁ x, v), hw1v⟩, dirac_v_not_free gad hw1v⟩
      let c₂ := r_col ⟨⟨s(gad.w₂ x, v), hw2v⟩, dirac_v_not_free gad hw2v⟩
      (Finset.univ : Finset (Fin 3 × Fin 3 × Fin 3)).filter fun q ↦
        ¬ (q.1 ≠ q.2.1 ∧ q.1 ≠ c₁ ∧ q.2.1 ≠ c₁) ∧
        ¬ (q.1 ≠ q.2.2 ∧ q.1 ≠ c₂ ∧ q.2.2 ≠ c₂)
    have hmap_sub : (((Finset.univ : Finset (FreeIdx → Fin 3)).filter (badPred r_col)).map
        freeSplit.toEmbedding) ⊆ S_C ×ˢ Fintype.piFinset S_A := by
      intro p hp
      rcases Finset.mem_map.mp hp with ⟨f_col, hf, rfl⟩
      rcases (Finset.mem_filter.mp hf).2 with ⟨hC, hA⟩
      refine Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr (funext hC),
        Fintype.mem_piFinset.mpr fun x ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA x⟩⟩
    calc ((Finset.univ : Finset (FreeIdx → Fin 3)).filter (badPred r_col)).card
        ≤ (S_C ×ˢ Fintype.piFinset S_A).card := by
          rw [← Finset.card_map freeSplit.toEmbedding]
          exact Finset.card_le_card hmap_sub
      _ = 1 * ∏ x : gad.A₀, (S_A x).card := by simp [S_C, Fintype.card_piFinset]
      _ ≤ 1 * ∏ _ : gad.A₀, 17 :=
          Nat.mul_le_mul_left 1
            (Finset.prod_le_prod fun _ _ ↦ dirac_two_relay_bad_count_le _ _)
      _ = 17 ^ gad.A₀.card := by simp
  have htotal_bad :
      Bad.card ≤ 3 ^ Fintype.card Rest * 17 ^ gad.A₀.card := by
    let BadProd : Finset ((Rest → Fin 3) × (FreeIdx → Fin 3)) :=
      Finset.univ.biUnion fun r_col ↦
        ((Finset.univ : Finset (FreeIdx → Fin 3)).filter (badPred r_col)).map
          ⟨fun f_col ↦ (r_col, f_col), fun _ _ h ↦ (Prod.mk.inj h).2⟩
    have hsub_prod : (Bad.map splitEquiv.toEmbedding) ⊆ BadProd := by
      intro p hp
      rcases Finset.mem_map.mp hp with ⟨c, hc, rfl⟩
      refine Finset.mem_biUnion.mpr ⟨(splitEquiv c).1, Finset.mem_univ _,
        Finset.mem_map.mpr ⟨(splitEquiv c).2,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, dirac_badPred_of_not_rainbow gad c (hBad c hc)⟩,
          rfl⟩⟩
    calc Bad.card
        ≤ BadProd.card := by
          rw [← Finset.card_map splitEquiv.toEmbedding]; exact Finset.card_le_card hsub_prod
      _ ≤ ∑ r_col : Rest → Fin 3,
            ((Finset.univ : Finset (FreeIdx → Fin 3)).filter (badPred r_col)).card := by
          refine Finset.card_biUnion_le.trans ?_
          simp only [Finset.card_map]; exact le_rfl
      _ ≤ ∑ _ : Rest → Fin 3, 17 ^ gad.A₀.card :=
          Finset.sum_le_sum fun r_col _ ↦ hfiber_le r_col
      _ = 3 ^ Fintype.card Rest * 17 ^ gad.A₀.card := by simp
  have hFree_card : FreeSet.card = gad.C₀.card + 3 * gad.A₀.card := by
    rw [Finset.card_map, Finset.card_univ, Fintype.card_sum, Fintype.card_prod]
    simp [Nat.mul_comm]
  have hEdgeCol_card :
      Fintype.card (G.EdgeLabeling (Fin 3)) = 3 ^ Fintype.card Rest * 3 ^ FreeSet.card := by
    rw [Fintype.card_congr splitEquiv, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
      Fintype.card_fin]
    congr 2
    rw [Finset.card_map, Finset.card_univ]
  have hC₀_ge2 := gad.hC₀_ge2
  have hsum_d := gad.hsum_d
  have hexp_split : d - 2 = gad.A₀.card + (gad.C₀.card - 2) := by omega
  have hC₀_split : gad.C₀.card = 2 + (gad.C₀.card - 2) := by omega
  calc Bad.card * (9 * 27 ^ (d - 2))
      ≤ (3 ^ Fintype.card Rest * 17 ^ gad.A₀.card) * (9 * 27 ^ (d - 2)) :=
        Nat.mul_le_mul_right _ htotal_bad
    _ = 3 ^ Fintype.card Rest * (3 ^ 2 * 3 ^ (gad.C₀.card - 2) * 3 ^ (3 * gad.A₀.card)) *
          (17 ^ gad.A₀.card * 9 ^ (gad.C₀.card - 2)) := by
        rw [hexp_split, pow_add, show (27 : ℕ) ^ (gad.C₀.card - 2) =
          (3 * 9) ^ (gad.C₀.card - 2) by rfl, mul_pow, pow_mul 3 3 gad.A₀.card]
        ring
    _ = Fintype.card (G.EdgeLabeling (Fin 3)) * (17 ^ gad.A₀.card * 9 ^ (gad.C₀.card - 2)) := by
        have hpow_c : 3 ^ 2 * 3 ^ (gad.C₀.card - 2) * 3 ^ (3 * gad.A₀.card) = 3 ^ FreeSet.card := by
          rw [← pow_add, ← hC₀_split, ← pow_add, hFree_card]
        rw [hpow_c, ← hEdgeCol_card]
    _ ≤ Fintype.card (G.EdgeLabeling (Fin 3)) * (17 ^ gad.A₀.card * 17 ^ (gad.C₀.card - 2)) := by
        refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_)
        exact Nat.pow_le_pow_left (by norm_num) _
    _ = Fintype.card (G.EdgeLabeling (Fin 3)) * 17 ^ (d - 2) := by
        rw [← pow_add, ← hexp_split]

private lemma card_nonAdj_pairs_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hd_le : ∀ w : V, d ≤ G.degree w) :
    (Finset.univ.filter fun e : Sym2 V ↦ ¬ e.IsDiag ∧ e ∉ G.edgeFinset).card ≤
      Fintype.card V * (Fintype.card V - 1 - d) / 2 := by
  let BadPairs := Finset.univ.filter fun e : Sym2 V ↦ ¬ e.IsDiag ∧ e ∉ G.edgeFinset
  let OrdBad : Finset (V × V) :=
    Finset.univ.biUnion fun u ↦
      ((Finset.univ.erase u) \ G.neighborFinset u).map
        ⟨fun v ↦ (u, v), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  have hOrd_card : OrdBad.card ≤ Fintype.card V * (Fintype.card V - 1 - d) := by
    refine Finset.card_biUnion_le.trans ?_
    have hterm : ∀ u : V,
        (((Finset.univ.erase u) \ G.neighborFinset u).map
          ⟨fun v ↦ (u, v), fun _ _ h ↦ (Prod.mk.inj h).2⟩).card ≤
        Fintype.card V - 1 - d := by
      intro u
      rw [Finset.card_map]
      have hsub : G.neighborFinset u ⊆ Finset.univ.erase u := fun v hv ↦
        Finset.mem_erase.mpr ⟨((G.mem_neighborFinset _ _).mp hv).ne', Finset.mem_univ v⟩
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem (Finset.mem_univ u),
        Finset.card_univ, ← _root_.SimpleGraph.degree]
      have := hd_le u
      omega
    calc ∑ u : V, (((Finset.univ.erase u) \ G.neighborFinset u).map _).card
        ≤ ∑ _ : V, (Fintype.card V - 1 - d) := Finset.sum_le_sum fun u _ ↦ hterm u
      _ = Fintype.card V * (Fintype.card V - 1 - d) := by simp
  have htwo_mul : 2 * BadPairs.card ≤ OrdBad.card := by
    have hfib : ∀ e ∈ BadPairs, 2 ≤ (OrdBad.filter fun p ↦ s(p.1, p.2) = e).card := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        have hmem := (Finset.mem_filter.mp he).2
        rw [Sym2.mk_isDiag_iff, G.mem_edgeFinset, G.mem_edgeSet] at hmem
        have huv_ord : (u, v) ∈ OrdBad :=
          Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u, Finset.mem_map.mpr ⟨v,
            Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨Ne.symm hmem.1, Finset.mem_univ v⟩,
              fun hv ↦ hmem.2 ((G.mem_neighborFinset _ _).mp hv)⟩, rfl⟩⟩
        have hvu_ord : (v, u) ∈ OrdBad :=
          Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, Finset.mem_map.mpr ⟨u,
            Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hmem.1, Finset.mem_univ u⟩,
              fun hu ↦ hmem.2 ((G.mem_neighborFinset _ _).mp hu).symm⟩, rfl⟩⟩
        have hpair_sub : ({(u, v), (v, u)} : Finset (V × V)) ⊆
            OrdBad.filter fun p ↦ s(p.1, p.2) = s(u, v) := fun p hp ↦ by
          rcases Finset.mem_insert.mp hp with rfl | hp2
          · exact Finset.mem_filter.mpr ⟨huv_ord, rfl⟩
          · rw [Finset.mem_singleton.mp hp2]
            exact Finset.mem_filter.mpr ⟨hvu_ord, Sym2.eq_swap⟩
        have hne_p : (u, v) ≠ (v, u) := fun h ↦ hmem.1 (Prod.mk.inj h).1
        simpa [Finset.card_pair hne_p] using Finset.card_le_card hpair_sub
    calc 2 * BadPairs.card
        = ∑ _ ∈ BadPairs, 2 := by simp [mul_comm]
      _ ≤ ∑ e ∈ BadPairs, (OrdBad.filter fun p ↦ s(p.1, p.2) = e).card := Finset.sum_le_sum hfib
      _ = (BadPairs.biUnion fun e ↦ OrdBad.filter fun p ↦ s(p.1, p.2) = e).card := by
          rw [Finset.card_biUnion]
          intro e₁ _ e₂ _ hne
          exact Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦
            hne ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2)
      _ ≤ OrdBad.card := Finset.card_le_card
          (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.filter_subset _ _)
  dsimp only [BadPairs] at htwo_mul
  omega

end DiracHelpers

/-- Every nonempty finite graph `G` with minimum degree at least `|V| / 2` (`∀ v, |V| ≤ 2 * deg v`)
is connected. -/
theorem connected_of_half_card_le_degree {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v : V, Fintype.card V ≤ 2 * G.degree v) :
    G.Connected := by
  classical
  refine ⟨fun u v ↦ ?_⟩
  by_cases huv : u = v
  · subst huv; exact Reachable.refl u
  · by_cases hadj : G.Adj u v
    · exact hadj.reachable
    · let d := Finset.univ.inf' Finset.univ_nonempty fun w : V ↦ G.degree w
      have hd_le : ∀ w : V, d ≤ G.degree w := fun w ↦ Finset.inf'_le _ (Finset.mem_univ w)
      have hd_half : Fintype.card V ≤ 2 * d := by
        obtain ⟨w₀, _, hw₀⟩ :=
          Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun w : V ↦ G.degree w)
        simpa [d, ← hw₀] using hdeg w₀
      have h2 := dirac_common_neighbors_ge_two hd_le hd_half huv hadj
      have hpos : 0 < (G.neighborFinset u ∩ G.neighborFinset v).card := by omega
      obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
      rw [Finset.mem_inter, G.mem_neighborFinset u z, G.mem_neighborFinset v z] at hz
      exact hz.1.reachable.trans hz.2.symm.reachable

/-- **Dirac minimum-degree rainbow connection bound**: every finite simple graph `G` whose minimum
degree satisfies `Fintype.card V ≤ 2 * G.degree v` for every `v : V` has
`G.rainbowConnectionNumber ≤ 3`. -/
theorem rainbowConnectionNumber_le_three_of_half_card_le_degree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v : V, Fintype.card V ≤ 2 * G.degree v) :
    G.rainbowConnectionNumber ≤ 3 := by
  classical
  by_cases hn1 : Fintype.card V ≤ 1
  · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hn1
    rw [rainbowConnectionNumber_eq_zero_of_subsingleton]
    exact OrderBot.bot_le _
  · have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have hconn : G.Connected := connected_of_half_card_le_degree hdeg
    by_cases hn3 : Fintype.card V ≤ 3
    · refine (Connected.rainbowConnectionNumber_le_card_sub_one hconn).trans ?_
      exact_mod_cast (by omega : Fintype.card V - 1 ≤ 3)
    · have hn4 : 4 ≤ Fintype.card V := by omega
      let d := Finset.univ.inf' Finset.univ_nonempty fun w : V ↦ G.degree w
      have hd_le : ∀ w : V, d ≤ G.degree w := fun w ↦ Finset.inf'_le _ (Finset.mem_univ w)
      obtain ⟨w₀, _, hw₀⟩ :=
        Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun w : V ↦ G.degree w)
      have hd_half : Fintype.card V ≤ 2 * d := by simpa [d, ← hw₀] using hdeg w₀
      let pairRC (c : G.EdgeLabeling (Fin 3)) : Sym2 V → Prop :=
        Sym2.lift ⟨fun u v ↦ RainbowConnectedPair G c u v,
          fun u v ↦ propext ⟨RainbowConnectedPair.symm, RainbowConnectedPair.symm⟩⟩
      let AllCol : Finset (G.EdgeLabeling (Fin 3)) := Finset.univ
      let BadPairs : Finset (Sym2 V) :=
        Finset.univ.filter fun e ↦ ¬ e.IsDiag ∧ e ∉ G.edgeFinset
      have hbad_pair_le : ∀ e ∈ BadPairs,
          (AllCol.filter fun c ↦ ¬ pairRC c e).card * (9 * 27 ^ (d - 2)) ≤
          Fintype.card (G.EdgeLabeling (Fin 3)) * 17 ^ (d - 2) := by
        intro e he
        induction e using Sym2.ind with
        | _ u v =>
          have hmem := (Finset.mem_filter.mp he).2
          rw [Sym2.mk_isDiag_iff, G.mem_edgeFinset, G.mem_edgeSet] at hmem
          exact card_bad_three_colorings_pair_le (by omega) hd_le hd_half hmem.1 hmem.2
            (AllCol.filter fun c ↦ ¬ pairRC c s(u, v))
            (fun c hc ↦ (Finset.mem_filter.mp hc).2)
      let BadCol := AllCol.filter fun c ↦ ¬ G.IsRainbowConnectedColoring c
      have hBad_sub : BadCol ⊆ BadPairs.biUnion fun e ↦
          AllCol.filter fun c ↦ ¬ pairRC c e := by
        intro c hc
        have hnot := (Finset.mem_filter.mp hc).2
        rw [isRainbowConnectedColoring_iff_forall] at hnot
        simp only [not_forall] at hnot
        obtain ⟨u, v, huv_not⟩ := hnot
        have huv_ne : u ≠ v := fun h ↦ huv_not (h ▸ ⟨Walk.nil, Walk.isRainbow_nil c⟩)
        have hnadj : ¬ G.Adj u v := fun h ↦ huv_not ⟨h.toWalk, Walk.isRainbow_toWalk h c⟩
        have he_mem : s(u, v) ∈ BadPairs := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [Sym2.mk_isDiag_iff, G.mem_edgeFinset, G.mem_edgeSet]
          exact ⟨huv_ne, hnadj⟩
        exact Finset.mem_biUnion.mpr ⟨s(u, v), he_mem,
          Finset.mem_filter.mpr ⟨Finset.mem_univ c, huv_not⟩⟩
      have hcompl_edges : BadPairs.card ≤ Fintype.card V * (Fintype.card V - 1 - d) / 2 :=
        card_nonAdj_pairs_le hd_le
      have hAll_card : AllCol.card = Fintype.card (G.EdgeLabeling (Fin 3)) := by simp [AllCol]
      have hAll_pos : 0 < Fintype.card (G.EdgeLabeling (Fin 3)) :=
        Fintype.card_pos_iff.mpr ⟨fun _ ↦ 0⟩
      have harith := dirac_pair_arithmetic hn4 hd_half
      have hBad_lt : BadCol.card * (9 * 27 ^ (d - 2)) < AllCol.card * (9 * 27 ^ (d - 2)) := by
        calc BadCol.card * (9 * 27 ^ (d - 2))
            ≤ (∑ e ∈ BadPairs, (AllCol.filter fun c ↦ ¬ pairRC c e).card) *
                (9 * 27 ^ (d - 2)) :=
              Nat.mul_le_mul_right _ ((Finset.card_le_card hBad_sub).trans Finset.card_biUnion_le)
          _ = ∑ e ∈ BadPairs,
                (AllCol.filter fun c ↦ ¬ pairRC c e).card * (9 * 27 ^ (d - 2)) :=
              Finset.sum_mul ..
          _ ≤ ∑ _ ∈ BadPairs, Fintype.card (G.EdgeLabeling (Fin 3)) * 17 ^ (d - 2) :=
              Finset.sum_le_sum hbad_pair_le
          _ = BadPairs.card * 17 ^ (d - 2) * Fintype.card (G.EdgeLabeling (Fin 3)) := by
              rw [Finset.sum_const, smul_eq_mul]; ring
          _ ≤ (Fintype.card V * (Fintype.card V - 1 - d) / 2) * 17 ^ (d - 2) *
                Fintype.card (G.EdgeLabeling (Fin 3)) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcompl_edges)
          _ < (9 * 27 ^ (d - 2)) * Fintype.card (G.EdgeLabeling (Fin 3)) :=
              Nat.mul_lt_mul_of_pos_right harith hAll_pos
          _ = AllCol.card * (9 * 27 ^ (d - 2)) := by rw [hAll_card, mul_comm]
      have hcard_lt : BadCol.card < AllCol.card :=
        Nat.lt_of_mul_lt_mul_right hBad_lt
      have hsdiff_ne : (AllCol \ BadCol).Nonempty :=
        Finset.sdiff_nonempty.mpr fun hsub ↦
          (Nat.not_le_of_gt hcard_lt) (Finset.card_le_card hsub)
      obtain ⟨c, hc_sdiff⟩ := hsdiff_ne
      have hc_not_bad : c ∉ BadCol := (Finset.mem_sdiff.mp hc_sdiff).2
      have hc_good : G.IsRainbowConnectedColoring c := by
        by_contra hnot
        exact hc_not_bad (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hnot⟩)
      exact rainbowConnectionNumber_le_iff_isKRainbowConnected.mpr ⟨c, hc_good⟩

/-- Real-threshold form of `rainbowConnectionNumber_le_three_of_half_card_le_degree`: every finite
simple graph `G` with `(Fintype.card V : ℝ) / 2 ≤ (G.degree v : ℝ)` for every `v : V` satisfies
`G.rainbowConnectionNumber ≤ 3`. -/
theorem rainbowConnectionNumber_le_three_of_half_card_le_degree_real {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v : V, (Fintype.card V : ℝ) / 2 ≤ (G.degree v : ℝ)) :
    G.rainbowConnectionNumber ≤ 3 := by
  refine rainbowConnectionNumber_le_three_of_half_card_le_degree fun v ↦ ?_
  have hv := hdeg v
  have hmul : (Fintype.card V : ℝ) ≤ (2 * G.degree v : ℕ) := by push_cast; linarith
  exact_mod_cast hmul

end PaperLib.SimpleGraph
