module

public import PaperLib.Combinatorics.SimpleGraph.Kempe.DegreeChoosability
public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import Mathlib.Combinatorics.SimpleGraph.LineGraph

/-!
# Line-Graph Gallai Obstructions and Cycle List-Coloring

This module establishes the simple-graph line-graph and cycle list-coloring foundations needed for
multigraph edge-precoloring extension via degree-choosability (`Kempe.DegreeChoosability`):

1. **Non-Gallai line graphs (`not_isGallaiTree_lineGraph_of_not_isRegularOfDegree_two`)**: any
   connected finite simple graph `S` of minimum degree at least `2` that is not `2`-regular
   contains an even cycle or an odd tadpole subgraph, inducing a good cycle (`IsGoodCycle`) in
   `S.lineGraph` so `¬ S.lineGraph.IsGallaiTree`.
2. **2-list coloring on cycles (`hasListColoring_cycleGraph_of_exists_ne`,
   `hasListColoring_cycleGraph_even_const`, `HasListColoring.of_iso`)**: any odd or even cycle with
   2-element color lists admits a proper list coloring whenever two adjacent lists differ, and any
   even cycle admits a proper list coloring for any constant 2-element list.
3. **Line graph of a cycle (`isoCycleGraphLineGraph`, `coe_isoCycleGraphLineGraph_apply`)**: a
   graph isomorphism `cycleGraph (r + 3) ≃g S` lifts canonically to `cycleGraph (r + 3) ≃g
   S.lineGraph`.

## Main declarations

- `SimpleGraph.not_isGallaiTree_lineGraph_of_not_isRegularOfDegree_two`: line graph of a
  connected finite graph with minimum degree `≥ 2` and non-2-regularity is not a Gallai tree.
- `SimpleGraph.HasListColoring.of_iso`: transfer of list colorings along graph isomorphisms.
- `SimpleGraph.hasListColoring_cycleGraph_of_exists_ne`: 2-choosability of cycles with two
  distinct adjacent lists.
- `SimpleGraph.hasListColoring_cycleGraph_even_const`: 2-colorability of even cycles with
  constant 2-element lists.
- `SimpleGraph.isoCycleGraphLineGraph`, `SimpleGraph.coe_isoCycleGraphLineGraph_apply`:
  canonical line-graph self-duality isomorphism on cycle graphs.
- `SimpleGraph.witness_not_isGallaiTree_lineGraph_diamondGraph`: concrete non-vacuity witness
  showing `¬ diamondGraph.lineGraph.IsGallaiTree`.
-/

public section

namespace SimpleGraph

section FinCycleHelpers

private lemma fin_val_add_one {r : ℕ} (i : Fin (r + 3)) :
    (i + 1).val = if i.val + 1 = r + 3 then 0 else i.val + 1 := by
  rw [Fin.val_add, Fin.val_one' (r + 3), Nat.mod_eq_of_lt (by omega : 1 < r + 3)]
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

private lemma fin_add_one_add_one_ne {r : ℕ} (i : Fin (r + 3)) : i + 1 + 1 ≠ i := fun h ↦ by
  have hv := congrArg Fin.val h
  rw [fin_val_add_one (i + 1), fin_val_add_one i] at hv
  split_ifs at hv <;> omega

private lemma cycleGraph_adj_iff_add_one {r : ℕ} (i j : Fin (r + 3)) :
    (cycleGraph (r + 3)).Adj i j ↔ j = i + 1 ∨ i = j + 1 := by
  rw [cycleGraph_adj]
  exact ⟨fun h ↦ h.elim (fun h ↦ Or.inr (sub_eq_iff_eq_add'.mp h))
    (fun h ↦ Or.inl (sub_eq_iff_eq_add'.mp h)),
    fun h ↦ h.elim (fun h ↦ h ▸ Or.inr (add_sub_cancel_left i 1))
      (fun h ↦ h ▸ Or.inl (add_sub_cancel_left j 1))⟩

end FinCycleHelpers

section LineGraphNotGallai

private lemma induce_lineGraph_isGoodCycle_of_even_cycle {V : Type*} {S : SimpleGraph V} {r : ℕ}
    (heven : Even (r + 4)) (f : Fin (r + 4) → V) (hf_inj : Function.Injective f)
    (hf_adj : ∀ i : Fin (r + 4), S.Adj (f i) (f (i + 1))) :
    ∃ U : Set S.edgeSet, (S.lineGraph.induce U).IsGoodCycle := by
  let g : Fin (r + 4) → S.edgeSet := fun i ↦ ⟨s(f i, f (i + 1)), (S.mem_edgeSet).mpr (hf_adj i)⟩
  have hg_inj : Function.Injective g := fun i j h ↦ by
    have hs : s(f i, f (i + 1)) = s(f j, f (j + 1)) := congrArg Subtype.val h
    rcases Sym2.eq_iff.mp hs with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact hf_inj h1
    · exfalso
      exact fin_add_one_add_one_ne (r := r + 1) j ((hf_inj h1) ▸ (hf_inj h2))
  let U : Set S.edgeSet := Set.range g
  let e : U ≃ Fin (r + 4) := (Equiv.ofInjective g hg_inj).symm
  have he_symm : ∀ i : Fin (r + 4), (e.symm i).1 = g i := fun _ ↦ rfl
  have hadj_iff : ∀ i j : Fin (r + 4),
      S.lineGraph.Adj (g i) (g j) ↔ (cycleGraph (r + 4)).Adj i j := fun i j ↦ by
    rw [lineGraph_adj_iff_exists, cycleGraph_adj_iff_add_one (r := r + 1)]
    simp only [ne_eq, hg_inj.eq_iff, g, Sym2.mem_iff]
    constructor
    · rintro ⟨hne, z, hzi, hzj⟩
      rcases hzi with rfl | rfl <;> rcases hzj with h | h
      · exact (hne (hf_inj h)).elim
      · exact Or.inr (hf_inj h)
      · exact Or.inl (hf_inj h.symm)
      · exact (hne (add_right_cancel (hf_inj h))).elim
    · rintro (rfl | rfl)
      · refine ⟨fun h ↦ ?_, f (i + 1), Or.inr rfl, Or.inl rfl⟩
        have hv := congrArg Fin.val h
        rw [fin_val_add_one (r := r + 1)] at hv
        split_ifs at hv <;> omega
      · refine ⟨fun h ↦ ?_, f (j + 1), Or.inl rfl, Or.inr rfl⟩
        have hv := congrArg Fin.val h
        rw [fin_val_add_one (r := r + 1)] at hv
        split_ifs at hv <;> omega
  refine ⟨U, isGoodCycle_iff.mpr ⟨r + 4, by omega, heven, e, ?_, 0, 1, ?_⟩⟩
  · intro i j hij
    change S.lineGraph.Adj (e.symm i).1 (e.symm j).1
    rw [he_symm, he_symm]
    exact (hadj_iff i j).mpr hij
  · intro x y hxy
    change S.lineGraph.Adj (e.symm x).1 (e.symm y).1 at hxy
    rw [he_symm, he_symm] at hxy
    exact Or.inl ((hadj_iff x y).mp hxy)

private lemma induce_lineGraph_isGoodCycle_of_odd_tadpole {V : Type*} {S : SimpleGraph V} {r : ℕ}
    (hodd : Odd (r + 3)) (v : Fin (r + 3) → V) (hv_inj : Function.Injective v)
    (hv_adj : ∀ i : Fin (r + 3), S.Adj (v i) (v (i + 1))) {w : V} (hxw : S.Adj (v 0) w)
    (hw_ne : ∀ i : Fin (r + 3), w ≠ v i) :
    ∃ U : Set S.edgeSet, (S.lineGraph.induce U).IsGoodCycle := by
  let h : Fin (r + 4) → S.edgeSet :=
    Fin.cases ⟨s(v 0, w), (S.mem_edgeSet).mpr hxw⟩
      fun i ↦ ⟨s(v i, v (i + 1)), (S.mem_edgeSet).mpr (hv_adj i)⟩
  have hh_inj : Function.Injective h := by
    intro a b
    refine Fin.cases ?_ (fun i ↦ ?_) a <;> refine Fin.cases ?_ (fun j ↦ ?_) b
    · intro _; rfl
    · intro hab
      have hs : s(v 0, w) = s(v j, v (j + 1)) := congrArg Subtype.val hab
      rcases Sym2.eq_iff.mp hs with ⟨_, hw⟩ | ⟨_, hw⟩
      · exact (hw_ne (j + 1) hw).elim
      · exact (hw_ne j hw).elim
    · intro hab
      have hs : s(v i, v (i + 1)) = s(v 0, w) := congrArg Subtype.val hab
      rcases Sym2.eq_iff.mp hs with ⟨_, hw⟩ | ⟨hw, _⟩
      · exact (hw_ne (i + 1) hw.symm).elim
      · exact (hw_ne i hw.symm).elim
    · intro hab
      have hs : s(v i, v (i + 1)) = s(v j, v (j + 1)) := congrArg Subtype.val hab
      rcases Sym2.eq_iff.mp hs with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact congrArg Fin.succ (hv_inj h1)
      · have hij : i = j + 1 := hv_inj h1
        have hji : i + 1 = j := hv_inj h2
        exact (fin_add_one_add_one_ne j (hij ▸ hji)).elim
  let U : Set S.edgeSet := Set.range h
  let e : U ≃ Fin (r + 4) := (Equiv.ofInjective h hh_inj).symm
  have he_symm : ∀ x : Fin (r + 4), (e.symm x).1 = h x := fun _ ↦ rfl
  have hstep : ∀ x : Fin (r + 4), S.lineGraph.Adj (h x) (h (x + 1)) := by
    refine Fin.cases ?_ fun i ↦ ?_
    · have h01 : (0 : Fin (r + 4)) + 1 = (0 : Fin (r + 3)).succ := by
        ext
        rw [fin_val_add_one (r := r + 1)]
        simp
      rw [h01, lineGraph_adj_iff_exists]
      exact ⟨hh_inj.ne (Fin.succ_ne_zero 0).symm, v 0, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
    · by_cases hi : i.val + 1 = r + 3
      · have hs1 : i.succ + 1 = 0 := by
          ext
          rw [fin_val_add_one (r := r + 1), Fin.val_succ]
          simp [show i.val + 1 + 1 = r + 4 by omega]
        have hi1 : i + 1 = 0 := by
          ext
          rw [fin_val_add_one, Fin.val_zero]
          split_ifs; omega
        rw [hs1, lineGraph_adj_iff_exists]
        refine ⟨hh_inj.ne (Fin.succ_ne_zero i), v 0, ?_, Sym2.mem_mk_left _ _⟩
        change v 0 ∈ s(v i, v (i + 1))
        rw [hi1]
        exact Sym2.mem_mk_right _ _
      · have hs1 : i.succ + 1 = (i + 1).succ := by
          ext
          rw [fin_val_add_one (r := r + 1), Fin.val_succ, Fin.val_succ, fin_val_add_one]
          split_ifs <;> omega
        have hne_i : i ≠ i + 1 := fun hEq ↦ by
          have hv := congrArg Fin.val hEq
          rw [fin_val_add_one] at hv
          split_ifs at hv; omega
        rw [hs1, lineGraph_adj_iff_exists]
        exact ⟨hh_inj.ne ((Fin.succ_injective _).ne hne_i), v (i + 1),
          Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩
  have heven : Even (r + 4) := by
    obtain ⟨k, hk⟩ := hodd
    exact ⟨k + 1, by omega⟩
  refine ⟨U, isGoodCycle_iff.mpr
    ⟨r + 4, by omega, heven, e, ?_, (0 : Fin (r + 3)).succ, Fin.last (r + 3), ?_⟩⟩
  · intro x y hxy
    change S.lineGraph.Adj (e.symm x).1 (e.symm y).1
    rw [he_symm, he_symm]
    rcases (cycleGraph_adj_iff_add_one (r := r + 1) x y).mp hxy with rfl | rfl
    · exact hstep x
    · exact (hstep y).symm
  · intro x y
    refine Fin.cases ?_ (fun i ↦ ?_) x <;> refine Fin.cases ?_ (fun j ↦ ?_) y
    · intro hxy
      change S.lineGraph.Adj (e.symm 0).1 (e.symm 0).1 at hxy
      exact (S.lineGraph.loopless.irrefl _ hxy).elim
    · intro hxy
      change S.lineGraph.Adj (h 0) (h j.succ) at hxy
      rw [lineGraph_adj_iff_exists] at hxy
      obtain ⟨_, z, hzx, hzy⟩ := hxy
      change z ∈ s(v 0, w) at hzx
      change z ∈ s(v j, v (j + 1)) at hzy
      rcases Sym2.mem_iff.mp hzx with rfl | rfl
      · rcases Sym2.mem_iff.mp hzy with hj0 | hj1
        · obtain rfl : j = 0 := (hv_inj hj0).symm
          refine Or.inl ((cycleGraph_adj_iff_add_one (r := r + 1) _ _).mpr (Or.inl ?_))
          ext
          rw [fin_val_add_one (r := r + 1)]
          simp
        · have hj_last : j.val + 1 = r + 3 := by
            have hv := congrArg Fin.val (hv_inj hj1).symm
            rw [fin_val_add_one, Fin.val_zero] at hv
            split_ifs at hv; omega
          refine Or.inl ((cycleGraph_adj_iff_add_one (r := r + 1) _ _).mpr (Or.inr ?_))
          ext
          rw [fin_val_add_one (r := r + 1), Fin.val_succ]
          simp [show j.val + 1 + 1 = r + 4 by omega]
      · rcases Sym2.mem_iff.mp hzy with hj | hj
        · exact (hw_ne j hj).elim
        · exact (hw_ne (j + 1) hj).elim
    · intro hxy
      change S.lineGraph.Adj (h i.succ) (h 0) at hxy
      rw [lineGraph_adj_iff_exists] at hxy
      obtain ⟨_, z, hzx, hzy⟩ := hxy
      change z ∈ s(v i, v (i + 1)) at hzx
      change z ∈ s(v 0, w) at hzy
      rcases Sym2.mem_iff.mp hzy with rfl | rfl
      · rcases Sym2.mem_iff.mp hzx with hi0 | hi1
        · obtain rfl : i = 0 := (hv_inj hi0).symm
          refine Or.inl ((cycleGraph_adj_iff_add_one (r := r + 1) _ _).mpr (Or.inr ?_))
          ext
          rw [fin_val_add_one (r := r + 1)]
          simp
        · have hi_last : i.val + 1 = r + 3 := by
            have hv := congrArg Fin.val (hv_inj hi1).symm
            rw [fin_val_add_one, Fin.val_zero] at hv
            split_ifs at hv; omega
          refine Or.inl ((cycleGraph_adj_iff_add_one (r := r + 1) _ _).mpr (Or.inl ?_))
          ext
          rw [fin_val_add_one (r := r + 1), Fin.val_succ]
          simp [show i.val + 1 + 1 = r + 4 by omega]
      · rcases Sym2.mem_iff.mp hzx with hi | hi
        · exact (hw_ne i hi).elim
        · exact (hw_ne (i + 1) hi).elim
    · intro hxy
      change S.lineGraph.Adj (h i.succ) (h j.succ) at hxy
      rw [lineGraph_adj_iff_exists] at hxy
      obtain ⟨hne, z, hzx, hzy⟩ := hxy
      have hij : i ≠ j := fun hEq ↦ hne (hEq ▸ rfl)
      change z ∈ s(v i, v (i + 1)) at hzx
      change z ∈ s(v j, v (j + 1)) at hzy
      have hstep_ij : j = i + 1 ∨ i = j + 1 := by
        rcases Sym2.mem_iff.mp hzx with rfl | rfl <;> rcases Sym2.mem_iff.mp hzy with h1 | h2
        · exact (hij (hv_inj h1)).elim
        · exact Or.inr (hv_inj h2)
        · exact Or.inl (hv_inj h1.symm)
        · exact (hij (add_right_cancel (hv_inj h2))).elim
      rcases hstep_ij with rfl | rfl
      · by_cases hi : i.val + 1 = r + 3
        · refine Or.inr (Or.inr ⟨?_, ?_⟩)
          · ext; simp [Fin.val_succ, Fin.val_last]; omega
          · congr 1; ext; rw [fin_val_add_one, Fin.val_zero]; split_ifs; omega
        · refine Or.inl ((cycleGraph_adj_iff_add_one (r := r + 1) _ _).mpr (Or.inl ?_))
          ext
          rw [fin_val_add_one (r := r + 1), Fin.val_succ, Fin.val_succ, fin_val_add_one]
          split_ifs <;> omega
      · by_cases hj : j.val + 1 = r + 3
        · refine Or.inr (Or.inl ⟨?_, ?_⟩)
          · congr 1; ext; rw [fin_val_add_one, Fin.val_zero]; split_ifs; omega
          · ext; simp [Fin.val_succ, Fin.val_last]; omega
        · refine Or.inl ((cycleGraph_adj_iff_add_one (r := r + 1) _ _).mpr (Or.inr ?_))
          ext
          rw [fin_val_add_one (r := r + 1), Fin.val_succ, Fin.val_succ, fin_val_add_one]
          split_ifs <;> omega

private lemma exists_adj_mem_notMem_of_walk {V : Type*} {S : SimpleGraph V} {A : Set V} {a b : V}
    (p : S.Walk a b) (ha : a ∈ A) (hb : b ∉ A) : ∃ x ∈ A, ∃ y ∉ A, S.Adj x y := by
  induction p with
  | nil => exact (hb ha).elim
  | @cons u v _ hadj q ih =>
    by_cases hv : v ∈ A
    · exact ih hv hb
    · exact ⟨u, ha, v, hv, hadj⟩

private lemma cycle_getVert_injective_and_adj {V : Type*} {S : SimpleGraph V} {x : V}
    {c : S.Walk x x} (hc : c.IsCycle) {r : ℕ} (hlen : c.length = r + 3) :
    Function.Injective (fun i : Fin (r + 3) ↦ c.getVert i.val) ∧
      ∀ i : Fin (r + 3), S.Adj (c.getVert i.val) (c.getVert (i + 1).val) := by
  let idx : Fin (r + 3) → ℕ := fun i ↦ if i.val = 0 then r + 2 else i.val - 1
  have hlt : ∀ i : Fin (r + 3), idx i < c.support.tail.length := fun i ↦ by
    rw [List.length_tail, Walk.length_support, hlen]
    dsimp [idx]
    split_ifs <;> omega
  have hget : ∀ i : Fin (r + 3), c.support.tail[idx i]'(hlt i) = c.getVert i.val := fun i ↦ by
    rw [List.getElem_tail, Walk.support_getElem_eq_getVert]
    dsimp [idx]
    split_ifs with h0
    · rw [h0, show r + 2 + 1 = c.length by omega, Walk.getVert_length, Walk.getVert_zero]
    · congr 1; omega
  refine ⟨fun i j heq ↦ ?_, fun i ↦ ?_⟩
  · have hidx := (List.Nodup.getElem_inj_iff hc.support_nodup).mp
      ((hget i).trans (heq.trans (hget j).symm))
    dsimp [idx] at hidx
    ext
    split_ifs at hidx <;> omega
  · rw [fin_val_add_one]
    split_ifs with hlast
    · have h0 : c.getVert 0 = c.getVert (i.val + 1) := by
        rw [hlast, ← hlen, Walk.getVert_length, Walk.getVert_zero]
      rw [h0]
      exact c.adj_getVert_succ (by omega)
    · exact c.adj_getVert_succ (by omega)

/-- Any connected finite simple graph with minimum degree at least `2` that is not `2`-regular
has a line graph that is not a Gallai tree (because its line graph contains an induced even cycle
or diamond `IsGoodCycle`). -/
theorem not_isGallaiTree_lineGraph_of_not_isRegularOfDegree_two {V : Type*} [Fintype V]
    {S : SimpleGraph V} [DecidableRel S.Adj] (hconn : S.Connected)
    (hdeg2 : ∀ v : V, 2 ≤ S.degree v) (hnreg : ¬ S.IsRegularOfDegree 2) :
    ¬ S.lineGraph.IsGallaiTree := by
  classical
  have hnot_acyc : ¬ S.IsAcyclic := fun hacyc ↦ by
    obtain ⟨v, _, hcard⟩ :=
      hacyc.isSubgraphDegenerate_one Set.univ Set.finite_univ ⟨hconn.nonempty.some, trivial⟩
    have hle : S.degree v ≤ 1 := by
      rw [← ncard_neighborSet]
      simpa [neighborSet] using hcard
    have := hdeg2 v
    omega
  rw [isAcyclic_iff_forall_not_isCycle] at hnot_acyc
  push Not at hnot_acyc
  obtain ⟨v₀, c₀, hc₀⟩ := hnot_acyc
  have hex_deg3 : ∃ x ∈ c₀.support, 3 ≤ S.degree x := by
    by_contra hno
    push Not at hno
    have hdeg_c₀ : ∀ x ∈ c₀.support, S.degree x = 2 := fun x hx ↦
      le_antisymm (Nat.lt_succ_iff.mp (hno x hx)) (hdeg2 x)
    have hlen0 : 3 ≤ c₀.length := hc₀.three_le_length
    obtain ⟨r₀, hr₀⟩ : ∃ r₀, c₀.length = r₀ + 3 := ⟨c₀.length - 3, by omega⟩
    obtain ⟨hf_inj, hf_adj⟩ := cycle_getVert_injective_and_adj hc₀ hr₀
    let f : Fin (r₀ + 3) → V := fun i ↦ c₀.getVert i.val
    have hnbr : ∀ (i : Fin (r₀ + 3)) (y : V), S.Adj (f i) y → y = f (i + 1) ∨ y = f (i - 1) := by
      intro i y hadj
      have hprev : S.Adj (f i) (f (i - 1)) := by
        simpa only [sub_add_cancel] using (hf_adj (i - 1)).symm
      have hab : f (i + 1) ≠ f (i - 1) := fun h ↦
        fin_add_one_add_one_ne (i - 1) (by simpa [sub_add_cancel] using hf_inj h)
      have hsub : ({f (i + 1), f (i - 1)} : Finset V) ⊆ S.neighborFinset (f i) := fun z hz ↦ by
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact (mem_neighborFinset S _ _).mpr (hf_adj i)
        · rw [Finset.mem_singleton.mp hz']
          exact (mem_neighborFinset S _ _).mpr hprev
      have hfi_deg : S.degree (f i) = 2 := hdeg_c₀ _ (c₀.getVert_mem_support _)
      have heq := Finset.eq_of_subset_of_card_le hsub
        (by rw [card_neighborFinset_eq_degree, hfi_deg, Finset.card_pair hab])
      have hy : y ∈ ({f (i + 1), f (i - 1)} : Finset V) :=
        heq.symm ▸ (mem_neighborFinset S _ _).mpr hadj
      exact (Finset.mem_insert.mp hy).imp id Finset.mem_singleton.mp
    have hsurj : Function.Surjective f := fun u ↦ by
      by_contra hu
      obtain ⟨p⟩ := hconn (f 0) u
      obtain ⟨_, ⟨i, rfl⟩, y, hy, hxy⟩ :=
        exists_adj_mem_notMem_of_walk (A := Set.range f) p ⟨0, rfl⟩ hu
      exact (hnbr i y hxy).elim (fun h ↦ hy ⟨i + 1, h.symm⟩) (fun h ↦ hy ⟨i - 1, h.symm⟩)
    exact hnreg fun u ↦ by
      obtain ⟨i, rfl⟩ := hsurj u
      exact hdeg_c₀ _ (c₀.getVert_mem_support _)
  obtain ⟨x, hx_mem, hx_deg⟩ := hex_deg3
  let c : S.Walk x x := c₀.rotate x hx_mem
  have hc : c.IsCycle := hc₀.rotate hx_mem
  have hlen3 : 3 ≤ c.length := hc.three_le_length
  obtain ⟨r, hr⟩ : ∃ r, c.length = r + 3 := ⟨c.length - 3, by omega⟩
  obtain ⟨hv_inj, hv_adj⟩ := cycle_getVert_injective_and_adj hc hr
  let v : Fin (r + 3) → V := fun i ↦ c.getVert i.val
  have hv0 : v 0 = x := Walk.getVert_zero c
  suffices hgood : ∃ U : Set S.edgeSet, (S.lineGraph.induce U).IsGoodCycle by
    obtain ⟨U, hU⟩ := hgood
    exact fun hgt ↦ not_isGallaiForest_of_induce_isGoodCycle hU hgt.2
  rcases Nat.even_or_odd (r + 3) with heven | hodd
  · obtain ⟨r', hr'⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by
      rcases heven with ⟨k, hk⟩; omega⟩
    subst hr'
    have heq : r' + 1 + 3 = r' + 4 := by omega
    let f' : Fin (r' + 4) → V := fun i ↦ v (finCongr heq.symm i)
    refine induce_lineGraph_isGoodCycle_of_even_cycle (heq ▸ heven) f'
      (hv_inj.comp (finCongr heq.symm).injective) fun i ↦ ?_
    have hstep : finCongr heq.symm (i + 1) = finCongr heq.symm i + 1 := by
      ext
      rw [fin_val_add_one]
      change (i + 1).val = _
      rw [fin_val_add_one (r := r' + 1)]
      change _ = if i.val + 1 = r' + 1 + 3 then 0 else i.val + 1
      split_ifs <;> omega
    change S.Adj (v (finCongr heq.symm i)) (v (finCongr heq.symm (i + 1)))
    rw [hstep]
    exact hv_adj _
  · let pair : Finset V := {v 1, v (Fin.last (r + 2))}
    have hcard_lt : pair.card < (S.neighborFinset (v 0)).card := by
      rw [card_neighborFinset_eq_degree, hv0]
      exact lt_of_le_of_lt Finset.card_le_two hx_deg
    obtain ⟨w, hw_nbr, hw_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
    have hxw : S.Adj (v 0) w := (mem_neighborFinset S _ _).mp hw_nbr
    have hw1 : w ≠ v 1 := fun h ↦ hw_not (Finset.mem_insert.mpr (Or.inl h))
    have hwl : w ≠ v (Fin.last (r + 2)) :=
      fun h ↦ hw_not (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h)))
    by_cases hmem : ∃ k : Fin (r + 3), w = v k
    · obtain ⟨k, rfl⟩ := hmem
      have hk0 : k.val ≠ 0 := fun h0 ↦ by
        have hk_eq : k = 0 := Fin.ext (h0.trans (Fin.val_zero (r + 3)).symm)
        exact S.loopless.irrefl (v 0) (hk_eq ▸ hxw)
      have hk1 : k.val ≠ 1 := fun h1 ↦ hw1 (congrArg v (Fin.ext h1))
      have hkl : k.val ≠ r + 2 := fun hl ↦ hwl (congrArg v (Fin.ext hl))
      rcases Nat.even_or_odd k.val with hkeven | hkodd
      · obtain ⟨m, hm⟩ : ∃ m, (r + 3) - k.val + 1 = m + 4 := by
          rcases hodd with ⟨a, ha⟩
          rcases hkeven with ⟨b, hb⟩
          exact ⟨(r + 3) - k.val - 3, by omega⟩
        have hm_even : Even (m + 4) := by
          rw [← hm]
          rcases hodd with ⟨a, ha⟩
          rcases hkeven with ⟨b, hb⟩
          exact ⟨a - b + 1, by omega⟩
        let idx : Fin (m + 4) → Fin (r + 3) := fun j ↦
          if j.val = 0 then 0 else ⟨k.val + j.val - 1, by omega⟩
        have hidx_inj : Function.Injective idx := fun a b hab ↦ by
          have hv := congrArg Fin.val hab
          dsimp [idx] at hv
          ext
          split_ifs at hv <;> simp only [Fin.val_zero] at hv <;> omega
        refine induce_lineGraph_isGoodCycle_of_even_cycle hm_even (v ∘ idx)
          (hv_inj.comp hidx_inj) fun j ↦ ?_
        dsimp [Function.comp, idx]
        by_cases hj0 : j.val = 0
        · have hj1 : (j + 1).val = 1 := by
            rw [fin_val_add_one (r := m + 1), hj0]
            simp
          split_ifs with h1
          · omega
          · have hk_eq : (⟨k.val + (j + 1).val - 1, by omega⟩ : Fin (r + 3)) = k := by
              ext; dsimp; omega
            rw [hk_eq]
            exact hxw
        · by_cases hjl : j.val + 1 = m + 4
          · have hj1 : (j + 1).val = 0 := by
              rw [fin_val_add_one (r := m + 1)]
              split_ifs <;> omega
            split_ifs
            have hstep := hv_adj ⟨k.val + j.val - 1, by omega⟩
            have hnext : (⟨k.val + j.val - 1, by omega⟩ : Fin (r + 3)) + 1 = 0 := by
              ext
              rw [fin_val_add_one, Fin.val_zero]
              dsimp
              split_ifs <;> omega
            rwa [hnext] at hstep
          · have hj1 : (j + 1).val = j.val + 1 := by
              rw [fin_val_add_one (r := m + 1)]
              split_ifs <;> omega
            split_ifs with h1
            · omega
            · have hstep := hv_adj ⟨k.val + j.val - 1, by omega⟩
              have hnext : (⟨k.val + j.val - 1, by omega⟩ : Fin (r + 3)) + 1 =
                  ⟨k.val + (j + 1).val - 1, by omega⟩ := by
                ext
                rw [fin_val_add_one]
                dsimp
                split_ifs <;> omega
              rwa [hnext] at hstep
      · obtain ⟨m, hm⟩ : ∃ m, k.val + 1 = m + 4 := by
          rcases hkodd with ⟨b, hb⟩
          exact ⟨k.val - 3, by omega⟩
        have hm_even : Even (m + 4) := by
          rw [← hm]
          rcases hkodd with ⟨b, hb⟩
          exact ⟨b + 1, by omega⟩
        let idx : Fin (m + 4) → Fin (r + 3) := fun j ↦ ⟨j.val, by omega⟩
        have hidx_inj : Function.Injective idx := fun a b hab ↦
          Fin.ext (congrArg (fun z : Fin (r + 3) ↦ z.val) hab)
        refine induce_lineGraph_isGoodCycle_of_even_cycle hm_even (v ∘ idx)
          (hv_inj.comp hidx_inj) fun j ↦ ?_
        dsimp [Function.comp, idx]
        by_cases hjl : j.val + 1 = m + 4
        · have hj1 : (j + 1).val = 0 := by
            rw [fin_val_add_one (r := m + 1)]
            split_ifs <;> omega
          have hjk : (⟨j.val, by omega⟩ : Fin (r + 3)) = k := by ext; dsimp; omega
          have hj0 : (⟨(j + 1).val, by omega⟩ : Fin (r + 3)) = 0 := by ext; simp [hj1]
          rw [hjk, hj0]
          exact hxw.symm
        · have hj1 : (j + 1).val = j.val + 1 := by
            rw [fin_val_add_one (r := m + 1)]
            split_ifs <;> omega
          have hstep := hv_adj ⟨j.val, by omega⟩
          have hnext : (⟨j.val, by omega⟩ : Fin (r + 3)) + 1 = ⟨(j + 1).val, by omega⟩ := by
            ext
            rw [fin_val_add_one]
            dsimp
            split_ifs <;> omega
          rwa [hnext] at hstep
    · push Not at hmem
      exact induce_lineGraph_isGoodCycle_of_odd_tadpole hodd v hv_inj hv_adj hxw hmem

end LineGraphNotGallai

section CycleListColoring

/-- Transfer a list coloring backwards along a graph isomorphism `e : G₁ ≃g G₂`. -/
theorem HasListColoring.of_iso {V₁ V₂ γ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {L : V₂ → Finset γ} {e : G₁ ≃g G₂} (h : G₁.HasListColoring (fun x ↦ L (e x))) :
    G₂.HasListColoring L := by
  obtain ⟨c, hc⟩ := hasListColoring_iff.mp h
  refine hasListColoring_iff.mpr
    ⟨Coloring.mk (fun y ↦ c (e.symm y))
      fun hxy ↦ c.valid (e.symm.map_adj_iff.mpr hxy), fun y ↦ ?_⟩
  change c (e.symm y) ∈ L y
  simpa using hc (e.symm y)

/-- Any cycle `cycleGraph (r + 3)` with `2`-element color lists admits a proper list coloring
whenever two adjacent vertices have distinct lists. -/
theorem hasListColoring_cycleGraph_of_exists_ne {γ : Type*} {r : ℕ}
    {L : Fin (r + 3) → Finset γ} (hcard2 : ∀ i : Fin (r + 3), (L i).card = 2)
    (hne : ∃ i : Fin (r + 3), L i ≠ L (i + 1)) :
    (cycleGraph (r + 3)).HasListColoring L := by
  classical
  obtain ⟨a, hane⟩ := hne
  have hnot_sub : ¬ L a ⊆ L (a + 1) := fun hsub ↦
    hane (Finset.eq_of_subset_of_card_le hsub (by rw [hcard2 a, hcard2 (a + 1)]))
  obtain ⟨c₀, hc₀a, hc₀b⟩ := Finset.not_subset.mp hnot_sub
  let Gc := cycleGraph (r + 3)
  have hab_ne : a + 1 ≠ a := fun h ↦ by
    have hv := congrArg Fin.val h
    rw [fin_val_add_one] at hv
    split_ifs at hv <;> omega
  have hconn' : (Gc.induce ({a}ᶜ : Set (Fin (r + 3)))).Connected := by
    let base : ({a}ᶜ : Set (Fin (r + 3))) := ⟨a + 1, hab_ne⟩
    have _ : Nonempty ({a}ᶜ : Set (Fin (r + 3))) := ⟨base⟩
    have hnd : ∀ (d : ℕ) (hd : d < r + 2), a + 1 + (⟨d, by omega⟩ : Fin (r + 3)) ≠ a :=
      fun d hd hEq ↦ by
        have hv := congrArg Fin.val (show (1 : Fin (r + 3)) + ⟨d, by omega⟩ = 0 from
          add_left_cancel (a := a) (by simpa [add_assoc] using hEq))
        rw [Fin.val_add, Fin.val_one' (r + 3), Nat.mod_eq_of_lt (by omega : 1 < r + 3),
          Fin.val_zero] at hv
        dsimp at hv
        rw [Nat.mod_eq_of_lt (by omega : 1 + d < r + 3)] at hv
        omega
    have hreach_step : ∀ (d : ℕ) (hd : d < r + 2),
        (Gc.induce ({a}ᶜ : Set (Fin (r + 3)))).Reachable base
          ⟨a + 1 + ⟨d, by omega⟩, hnd d hd⟩ := by
      intro d
      induction d with
      | zero =>
        intro hd
        have h0 : base = ⟨a + 1 + ⟨0, by omega⟩, hnd 0 hd⟩ := Subtype.ext (add_zero (a + 1)).symm
        exact h0 ▸ Reachable.refl _
      | succ d ih =>
        intro hd
        refine (ih (by omega)).trans (Adj.reachable ?_)
        change Gc.Adj (a + 1 + ⟨d, by omega⟩) (a + 1 + ⟨d + 1, by omega⟩)
        have hstep_d : (a + 1 + ⟨d, by omega⟩ : Fin (r + 3)) + 1 = a + 1 + ⟨d + 1, by omega⟩ := by
          have h1 : (⟨d, by omega⟩ : Fin (r + 3)) + 1 = ⟨d + 1, by omega⟩ := by
            ext
            rw [fin_val_add_one]
            dsimp
            split_ifs <;> omega
          rw [add_assoc, h1]
        exact (cycleGraph_adj_iff_add_one _ _).mpr (Or.inl hstep_d.symm)
    refine Connected.mk fun x y ↦ ?_
    have hbase : ∀ z : ({a}ᶜ : Set (Fin (r + 3))),
        (Gc.induce ({a}ᶜ : Set (Fin (r + 3)))).Reachable base z := fun z ↦ by
      let d := (z.1 - (a + 1)).val
      have hd : d < r + 2 := by
        by_contra hge
        have hval : (z.1 - (a + 1)).val = r + 2 := by omega
        have hlast : z.1 - (a + 1) = ⟨r + 2, by omega⟩ := Fin.ext hval
        have hadd1 : (⟨r + 2, by omega⟩ : Fin (r + 3)) + 1 = 0 := by
          ext
          rw [fin_val_add_one, Fin.val_zero]
          dsimp
          split_ifs <;> omega
        have hza : z.1 = a := by
          calc z.1 = a + 1 + (z.1 - (a + 1)) := (add_sub_cancel _ _).symm
            _ = a + (⟨r + 2, by omega⟩ + 1) := by rw [hlast]; abel
            _ = a := by rw [hadd1, add_zero]
        exact z.2 hza
      have hz_eq : (⟨a + 1 + ⟨d, by omega⟩, hnd d hd⟩ : ({a}ᶜ : Set (Fin (r + 3)))) = z :=
        Subtype.ext (add_sub_cancel _ _)
      exact hz_eq ▸ hreach_step d hd
    exact (hbase x).symm.trans (hbase y)
  let L'' : ({a}ᶜ : Set (Fin (r + 3))) → Finset γ :=
    fun x ↦ if Gc.Adj a x.1 then (L x.1).erase c₀ else L x.1
  have hdeg_compl : ∀ x : ({a}ᶜ : Set (Fin (r + 3))),
      (Gc.induce ({a}ᶜ : Set (Fin (r + 3)))).degree x =
        Gc.degree x.1 - (if Gc.Adj a x.1 then 1 else 0) := fun x ↦ by
    have hsub : Finset.map ⟨Subtype.val, Subtype.val_injective⟩
        ((Gc.induce ({a}ᶜ : Set (Fin (r + 3)))).neighborFinset x) =
          (Gc.neighborFinset x.1).erase a := by
      ext z
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk, mem_neighborFinset,
        Finset.mem_erase, ne_eq]
      refine ⟨fun ⟨y, hy, hyz⟩ ↦ hyz ▸ ⟨y.2, hy⟩, fun ⟨hza, hxz⟩ ↦ ⟨⟨z, hza⟩, hxz, rfl⟩⟩
    have hcard := congrArg Finset.card hsub
    rw [Finset.card_map, card_neighborFinset_eq_degree] at hcard
    split_ifs with hax
    · have hmem : a ∈ Gc.neighborFinset x.1 :=
        (mem_neighborFinset Gc x.1 a).mpr hax.symm
      rw [hcard, Finset.card_erase_of_mem hmem, card_neighborFinset_eq_degree]
    · have hnmem : a ∉ Gc.neighborFinset x.1 := fun hm ↦
        hax ((mem_neighborFinset Gc x.1 a).mp hm).symm
      rw [Nat.sub_zero, hcard, Finset.erase_eq_of_notMem hnmem, card_neighborFinset_eq_degree]
  have hdeg_le : ∀ x : ({a}ᶜ : Set (Fin (r + 3))),
      (Gc.induce ({a}ᶜ : Set (Fin (r + 3)))).degree x ≤ (L'' x).card := fun x ↦ by
    rw [hdeg_compl x, cycleGraph_degree_three_le]
    dsimp [L'']
    split_ifs with hax
    · have h1 := Finset.pred_card_le_card_erase (s := L x.1) (a := c₀)
      rw [hcard2 x.1] at h1
      omega
    · rw [hcard2 x.1]
  have hb_lt :
      (Gc.induce ({a}ᶜ : Set (Fin (r + 3)))).degree ⟨a + 1, hab_ne⟩ <
        (L'' ⟨a + 1, hab_ne⟩).card := by
    have hadj_ab : Gc.Adj a (a + 1) := (cycleGraph_adj_iff_add_one _ _).mpr (Or.inl rfl)
    rw [hdeg_compl ⟨a + 1, hab_ne⟩, cycleGraph_degree_three_le]
    dsimp [L'']
    simp only [hadj_ab, ↓reduceIte, Finset.erase_eq_of_notMem hc₀b, hcard2 (a + 1)]
    omega
  obtain ⟨c_sub, hc_sub⟩ := hasListColoring_iff.mp
    (hasListColoring_of_connected_of_exists_degree_lt hconn' hdeg_le
      ⟨⟨a + 1, hab_ne⟩, hb_lt⟩)
  refine hasListColoring_iff.mpr
    ⟨Coloring.mk (fun x ↦ if hx : x = a then c₀ else c_sub ⟨x, hx⟩) ?_, fun x ↦ ?_⟩
  · intro x y hxy
    by_cases hxa : x = a
    · subst hxa
      have hya : y ≠ x := hxy.ne'
      simp only [↓reduceDIte, hya]
      have hmem := hc_sub ⟨y, hya⟩
      dsimp [L''] at hmem
      simp only [show Gc.Adj x y from hxy, ↓reduceIte] at hmem
      exact (Finset.ne_of_mem_erase hmem).symm
    · by_cases hya : y = a
      · subst hya
        simp only [↓reduceDIte, hxa]
        have hmem := hc_sub ⟨x, hxa⟩
        dsimp [L''] at hmem
        simp only [show Gc.Adj y x from hxy.symm, ↓reduceIte] at hmem
        exact Finset.ne_of_mem_erase hmem
      · simp only [hxa, hya, ↓reduceDIte]
        exact c_sub.valid hxy
  · change (if hx : x = a then c₀ else c_sub ⟨x, hx⟩) ∈ L x
    split_ifs with hxa
    · exact hxa ▸ hc₀a
    · have hmem := hc_sub ⟨x, hxa⟩
      dsimp [L''] at hmem
      split_ifs at hmem
      · exact Finset.mem_of_mem_erase hmem
      · exact hmem

/-- Every even cycle `cycleGraph (r + 3)` admits a proper list coloring for any constant
`2`-element color list `L₀`. -/
theorem hasListColoring_cycleGraph_even_const {γ : Type*} {r : ℕ} (heven : Even (r + 3))
    {L₀ : Finset γ} (hcard : L₀.card = 2) :
    (cycleGraph (r + 3)).HasListColoring (fun _ ↦ L₀) := by
  classical
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
  have hmod_ne : ∀ k : Fin (r + 3), (k + 1).val % 2 ≠ k.val % 2 := fun k ↦ by
    rw [fin_val_add_one]
    obtain ⟨m, hm⟩ := heven
    split_ifs <;> omega
  refine hasListColoring_iff.mpr
    ⟨Coloring.mk (fun i ↦ if i.val % 2 = 0 then a else b) ?_, fun i ↦ ?_⟩
  · intro i j hij
    have hpar : i.val % 2 ≠ j.val % 2 := by
      rcases (cycleGraph_adj_iff_add_one i j).mp hij with rfl | rfl
      · exact (hmod_ne i).symm
      · exact hmod_ne j
    split_ifs with hi hj
    · omega
    · exact hab
    · exact hab.symm
    · omega
  · change (if i.val % 2 = 0 then a else b) ∈ ({a, b} : Finset γ)
    split_ifs <;> simp

/-- Canonical graph isomorphism between `cycleGraph (r + 3)` and `S.lineGraph` induced by a
graph isomorphism `ψ : cycleGraph (r + 3) ≃g S`. -/
noncomputable def isoCycleGraphLineGraph {V : Type*} {S : SimpleGraph V} {r : ℕ}
    (ψ : cycleGraph (r + 3) ≃g S) :
    cycleGraph (r + 3) ≃g S.lineGraph := by
  let g : Fin (r + 3) → S.edgeSet := fun i ↦
    ⟨s(ψ i, ψ (i + 1)), (S.mem_edgeSet).mpr
      (ψ.map_rel_iff.mpr ((cycleGraph_adj_iff_add_one i (i + 1)).mpr (Or.inl rfl)))⟩
  have hg_inj : Function.Injective g := fun i j h ↦ by
    have hs : s(ψ i, ψ (i + 1)) = s(ψ j, ψ (j + 1)) := congrArg Subtype.val h
    rcases Sym2.eq_iff.mp hs with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact ψ.injective h1
    · exact (fin_add_one_add_one_ne j (ψ.injective h1 ▸ ψ.injective h2)).elim
  have hg_surj : Function.Surjective g := by
    rintro ⟨w, hw⟩
    refine Sym2.ind (fun x y hxy ↦ ?_) w hw
    let i := ψ.symm x
    let j := ψ.symm y
    have hij : (cycleGraph (r + 3)).Adj i j := by
      refine ψ.map_rel_iff.mp ?_
      simpa [i, j] using (S.mem_edgeSet).mp hxy
    rcases (cycleGraph_adj_iff_add_one i j).mp hij with hji | hij'
    · refine ⟨i, Subtype.ext ?_⟩
      simp [g, ← hji, i, j]
    · refine ⟨j, Subtype.ext ?_⟩
      simp [g, ← hij', i, j, Sym2.eq_swap]
  refine
    { toEquiv := Equiv.ofBijective g ⟨hg_inj, hg_surj⟩
      map_rel_iff' := fun {i j} ↦ ?_ }
  change S.lineGraph.Adj (g i) (g j) ↔ (cycleGraph (r + 3)).Adj i j
  rw [lineGraph_adj_iff_exists, cycleGraph_adj_iff_add_one]
  simp only [ne_eq, hg_inj.eq_iff, g, Sym2.mem_iff]
  constructor
  · rintro ⟨hne, z, hzi, hzj⟩
    rcases hzi with rfl | rfl <;> rcases hzj with h | h
    · exact (hne (ψ.injective h)).elim
    · exact Or.inr (ψ.injective h)
    · exact Or.inl (ψ.injective h.symm)
    · exact (hne (add_right_cancel (ψ.injective h))).elim
  · rintro (rfl | rfl)
    · refine ⟨fun h ↦ ?_, ψ (i + 1), Or.inr rfl, Or.inl rfl⟩
      have hv := congrArg Fin.val h
      rw [fin_val_add_one] at hv
      split_ifs at hv <;> omega
    · refine ⟨fun h ↦ ?_, ψ (j + 1), Or.inl rfl, Or.inr rfl⟩
      have hv := congrArg Fin.val h
      rw [fin_val_add_one] at hv
      split_ifs at hv <;> omega

/-- Edge-image evaluation of `SimpleGraph.isoCycleGraphLineGraph`. -/
@[simp]
theorem coe_isoCycleGraphLineGraph_apply {V : Type*} {S : SimpleGraph V} {r : ℕ}
    (ψ : cycleGraph (r + 3) ≃g S) (i : Fin (r + 3)) :
    (isoCycleGraphLineGraph ψ i).1 = s(ψ i, ψ (i + 1)) := by
  rfl

end CycleListColoring

section Witness

/-- Concrete non-vacuity witness: the `4`-vertex diamond graph `diamondGraph` is connected with
minimum degree at least `2` and is not `2`-regular, so `diamondGraph.lineGraph` is not a
Gallai tree. -/
theorem witness_not_isGallaiTree_lineGraph_diamondGraph :
    ¬ diamondGraph.lineGraph.IsGallaiTree := by
  refine not_isGallaiTree_lineGraph_of_not_isRegularOfDegree_two ?_ ?_ ?_
  · refine Connected.mk fun u v ↦ ?_
    have h01 : diamondGraph.Adj 0 1 := by decide
    have h12 : diamondGraph.Adj 1 2 := by decide
    have h23 : diamondGraph.Adj 2 3 := by decide
    have h0 : ∀ x : Fin 4, diamondGraph.Reachable 0 x := by
      intro x
      fin_cases x
      · exact Reachable.refl 0
      · exact h01.reachable
      · exact h01.reachable.trans h12.reachable
      · exact h01.reachable.trans (h12.reachable.trans h23.reachable)
    exact (h0 u).symm.trans (h0 v)
  · intro v
    fin_cases v <;> decide
  · intro hreg
    have hdeg1 : diamondGraph.degree 1 = 2 := hreg 1
    revert hdeg1
    decide

end Witness

end SimpleGraph
