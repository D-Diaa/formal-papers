module

public import PaperLib.Combinatorics.GraphMinor.InfiniteQuasiTransitive.ThreeConnectivity
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Block Quotients and Degree-3 Twins

This module supplies the structural lemmas used in the Cubic Triangle Theorem for one-ended
vertex-transitive locally finite graphs:

1. **No degree-$3$ twins** (`SimpleGraph.no_twins_of_deg_three`): a connected infinite locally
   finite vertex-transitive $3$-regular graph cannot have two distinct vertices with identical
   open neighborhoods.
2. **Small $3$-atoms force triangles** (`SimpleGraph.exists_triangle_of_small_atom`): in such a
   graph, a connected subset of size $2$ or $3$ with boundary of size $3$ forces a triangle $K_3$.
3. **No two-neighbor block partitions** (`SimpleGraph.not_two_neighbor_blocks`): in a one-ended
   vertex-transitive locally finite graph, a finite connected block whose translates partition $V$
   cannot have its external neighborhood contained in exactly two other blocks.

## Main declarations

* `SimpleGraph.no_twins_of_deg_three`
* `SimpleGraph.exists_triangle_of_small_atom`
* `SimpleGraph.not_two_neighbor_blocks`
-/

@[expose] public section

namespace SimpleGraph

universe u

section BlockQuotient

variable {V : Type u}

/-- If a set has `ncard > 1`, then it contains two distinct elements. -/
lemma exists_ne_of_one_lt_ncard {s : Set V} (h : 1 < s.ncard) :
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b := by
  have hfin : s.Finite := Set.finite_of_ncard_pos (by omega)
  obtain ⟨a, ha⟩ := (Set.ncard_pos hfin).mp (by omega)
  by_contra hno
  push Not at hno
  have hsub : s ⊆ {a} := fun b hb ↦ Set.mem_singleton_iff.mpr (hno a ha b hb).symm
  have hle := Set.ncard_le_ncard hsub (Set.finite_singleton a)
  rw [Set.ncard_singleton] at hle
  omega

/-- If a finite set contains two distinct elements, then its `ncard` is strictly greater
than `1`. -/
lemma one_lt_ncard_of_exists_ne {s : Set V} (hf : s.Finite)
    {a b : V} (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) : 1 < s.ncard := by
  have hsub : ({a, b} : Set V) ⊆ s := by rintro x (rfl | rfl) <;> assumption
  have hle := Set.ncard_le_ncard hsub hf
  rw [Set.ncard_pair hab] at hle
  omega

/-- In a connected infinite locally finite vertex-transitive $3$-regular graph, no two distinct
vertices share the same open neighborhood. -/
theorem no_twins_of_deg_three {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) (hvt : G.IsVertexTransitive) [Infinite V]
    (hreg : ∀ v, G.degree v = 3) {u v : V} (hne : u ≠ v) :
    G.neighborSet u ≠ G.neighborSet v := by
  classical
  intro htwin
  let cls (x : V) : Set V := {y | G.neighborSet y = G.neighborSet x}
  have hcls_fin : ∀ x, (cls x).Finite := fun x ↦ by
    have hcard3 : (G.neighborFinset x).card = 3 := by
      rw [G.card_neighborFinset_eq_degree, hreg x]
    obtain ⟨s, hs⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset x).card)
    have hxs : G.Adj x s := (mem_neighborFinset G x s).mp hs
    refine (G.neighborFinset s).finite_toSet.subset fun y hy ↦ ?_
    rw [Finset.mem_coe, mem_neighborFinset]
    have hys : s ∈ G.neighborSet y := hy.symm ▸ hxs
    exact hys.symm
  have hcls_map : ∀ (e : G ≃g G) (x : V), e '' cls x = cls (e x) := fun e x ↦ by
    ext z
    simp only [Set.mem_image, cls, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, hy, rfl⟩
      ext w
      simp only [mem_neighborSet]
      have h1 : G.Adj (e y) w ↔ G.Adj y (e.symm w) := by
        simpa using (e.symm.map_rel_iff (a := e y) (b := w)).symm
      have h2 : G.Adj (e x) w ↔ G.Adj x (e.symm w) := by
        simpa using (e.symm.map_rel_iff (a := e x) (b := w)).symm
      rw [h1, h2]
      exact Set.ext_iff.mp hy (e.symm w)
    · intro hz
      refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
      ext w
      simp only [mem_neighborSet]
      have h1 : G.Adj (e.symm z) w ↔ G.Adj z (e w) := by
        simpa using (e.map_rel_iff (a := e.symm z) (b := w)).symm
      have h2 : G.Adj x w ↔ G.Adj (e x) (e w) := e.map_rel_iff.symm
      rw [h1, h2]
      exact Set.ext_iff.mp hz (e w)
  have hcls_card : ∀ x y : V, (cls x).ncard = (cls y).ncard := fun x y ↦ by
    obtain ⟨e, rfl⟩ := hvt x y
    rw [← hcls_map e x, Set.ncard_image_of_injective _ e.injective]
  have hc_ge2 : 2 ≤ (cls u).ncard := by
    have hsub : ({u, v} : Set V) ⊆ cls u := by
      rintro w (rfl | rfl)
      · rfl
      · exact htwin.symm
    have hpair : ({u, v} : Set V).ncard = 2 := Set.ncard_pair hne
    exact hpair ▸ Set.ncard_le_ncard hsub (hcls_fin u)
  -- Pick a neighbor `s` of `u`; `N(s)` is a disjoint union of twin classes, so `|cls u| ∣ 3`.
  have hcard3 : (G.neighborFinset u).card = 3 := by
    rw [G.card_neighborFinset_eq_degree, hreg u]
  obtain ⟨s, hs⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset u).card)
  have hus : G.Adj u s := (mem_neighborFinset G u s).mp hs
  have hcls_sub_Ns : ∀ x ∈ G.neighborSet s, cls x ⊆ G.neighborSet s := by
    intro x hxs y hy
    change G.Adj s y
    have h1 : s ∈ G.neighborSet x := hxs.symm
    exact (hy.symm ▸ h1 : s ∈ G.neighborSet y).symm
  have hNs_fin : (G.neighborSet s).Finite := by
    rw [← coe_neighborFinset]; exact (G.neighborFinset s).finite_toSet
  have hNs_card : (G.neighborSet s).ncard = 3 := by
    rw [← coe_neighborFinset, Set.ncard_coe_finset, G.card_neighborFinset_eq_degree, hreg s]
  have hcu_le3 : (cls u).ncard ≤ 3 :=
    hNs_card ▸ Set.ncard_le_ncard (hcls_sub_Ns u hus.symm) hNs_fin
  have hcu_eq3 : (cls u).ncard = 3 := by
    by_contra hne3
    have hcu2 : (cls u).ncard = 2 := by omega
    have hdiff_ne : (G.neighborSet s \ cls u).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
      have := Set.ncard_le_ncard hemp (hcls_fin u)
      omega
    obtain ⟨w, hws, hwu⟩ := hdiff_ne
    have hdisj : Disjoint (cls u) (cls w) := by
      rw [Set.disjoint_left]
      intro z hzu hzw
      exact hwu (hzw.symm.trans hzu)
    have hun : cls u ∪ cls w ⊆ G.neighborSet s :=
      Set.union_subset (hcls_sub_Ns u hus.symm) (hcls_sub_Ns w hws)
    have hle := Set.ncard_le_ncard hun hNs_fin
    rw [Set.ncard_union_eq hdisj (hcls_fin u) (hcls_fin w), hcls_card w u] at hle
    omega
  -- Therefore `cls u = N(s)` and `cls s = N(u)`, so `cls u ∪ cls s` is closed and finite!
  have hclsu_eq : cls u = G.neighborSet s :=
    Set.eq_of_subset_of_ncard_le (hcls_sub_Ns u hus.symm) (by rw [hNs_card, hcu_eq3]) hNs_fin
  have hNu_fin : (G.neighborSet u).Finite := by
    rw [← coe_neighborFinset]; exact (G.neighborFinset u).finite_toSet
  have hNu_card : (G.neighborSet u).ncard = 3 := by
    rw [← coe_neighborFinset, Set.ncard_coe_finset, G.card_neighborFinset_eq_degree, hreg u]
  have hcls_sub_Nu : cls s ⊆ G.neighborSet u := fun y hy ↦ by
    have h1 : u ∈ G.neighborSet s := hus.symm
    exact (hy.symm ▸ h1 : u ∈ G.neighborSet y).symm
  have hclss_eq : cls s = G.neighborSet u :=
    Set.eq_of_subset_of_ncard_le hcls_sub_Nu
      (by rw [hNu_card, hcls_card s u, hcu_eq3]) hNu_fin
  let K : Set V := cls u ∪ cls s
  have hK_fin : K.Finite := (hcls_fin u).union (hcls_fin s)
  have hK_closed : ∀ x ∈ K, ∀ y, G.Adj x y → y ∈ K := by
    rintro x (hxu | hxs) y hxy
    · right
      rw [hclss_eq]
      exact (hxu ▸ hxy : y ∈ G.neighborSet u)
    · left
      rw [hclsu_eq]
      exact (hxs ▸ hxy : y ∈ G.neighborSet s)
  have hK_univ : K = Set.univ := by
    ext z
    simp only [Set.mem_univ, iff_true]
    obtain ⟨p⟩ := hconn.preconnected u z
    suffices ∀ {a b : V} (w : G.Walk a b), a ∈ K → b ∈ K from this p (.inl rfl)
    intro a b w
    induction w with
    | nil => exact id
    | cons h _ ih => intro ha; exact ih (hK_closed _ ha _ h)
  exact Set.infinite_univ (hK_univ ▸ hK_fin)

/-- In a connected infinite locally finite vertex-transitive $3$-regular graph, a finite connected
set `A` of size `2` or `3` with boundary `S` of size `3` forces a triangle $K_3$ in `G`. -/
theorem exists_triangle_of_small_atom {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) (hvt : G.IsVertexTransitive) [Infinite V]
    (hreg : ∀ v, G.degree v = 3) {A S : Set V}
    (hA_conn : (G.induce A).Connected) (hS_fin : S.Finite) (hS_card : S.ncard = 3)
    (hclosed : ∀ x ∈ A, ∀ y, G.Adj x y → y ∈ A ∨ y ∈ S)
    (hcard : A.ncard = 2 ∨ A.ncard = 3) :
    ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a := by
  classical
  have hN_card : ∀ x : V, (G.neighborSet x).ncard = 3 := fun x ↦ by
    rw [← coe_neighborFinset, Set.ncard_coe_finset, G.card_neighborFinset_eq_degree, hreg x]
  have hN_fin : ∀ x : V, (G.neighborSet x).Finite := fun x ↦ by
    rw [← coe_neighborFinset]; exact (G.neighborFinset x).finite_toSet
  rcases hcard with h2 | h3
  · -- `|A| = 2`: say `A = {x, y}` with `G.Adj x y`. Both `N(x)\{y}` and `N(y)\{x}` are 2-subsets
    -- of `S` (size 3), so they share a common vertex `s ∈ S`, forming triangle `{x, y, s}`.
    obtain ⟨x, y, hxy, hA_eq⟩ := Set.ncard_eq_two.mp h2
    have hxA : x ∈ A := hA_eq ▸ Set.mem_insert x {y}
    have hyA : y ∈ A := hA_eq ▸ Set.mem_insert_of_mem x (Set.mem_singleton y)
    have hadj : G.Adj x y := by
      obtain ⟨p⟩ := hA_conn.preconnected ⟨x, hxA⟩ ⟨y, hyA⟩
      cases p with
      | nil => exact absurd rfl hxy
      | @cons _ w _ hxw _ =>
        have hwA : w.1 ∈ ({x, y} : Set V) := hA_eq ▸ w.2
        rcases hwA with hwx | hwy
        · exact (G.loopless.irrefl x (hwx ▸ hxw)).elim
        · exact hwy ▸ hxw
    let Nx := G.neighborSet x \ {y}
    let Ny := G.neighborSet y \ {x}
    have hNx_sub : Nx ⊆ S := by
      intro z ⟨hxz, hzy⟩
      rcases hclosed x hxA z hxz with hzA | hzS
      · rcases (hA_eq ▸ hzA : z ∈ ({x, y} : Set V)) with hzx | hzy'
        · exact (G.loopless.irrefl x (hzx ▸ hxz)).elim
        · exact (hzy hzy').elim
      · exact hzS
    have hNy_sub : Ny ⊆ S := by
      intro z ⟨hyz, hzx⟩
      rcases hclosed y hyA z hyz with hzA | hzS
      · rcases (hA_eq ▸ hzA : z ∈ ({x, y} : Set V)) with hzx' | hzy
        · exact (hzx hzx').elim
        · exact (G.loopless.irrefl y (hzy ▸ hyz)).elim
      · exact hzS
    have hNx_card : Nx.ncard = 2 := by
      have h := Set.ncard_insert_of_notMem (a := y) (s := Nx) (fun h ↦ h.2 rfl) (hN_fin x).sdiff
      rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hadj] at h
      have := hN_card x; omega
    have hNy_card : Ny.ncard = 2 := by
      have h := Set.ncard_insert_of_notMem (a := x) (s := Ny) (fun h ↦ h.2 rfl) (hN_fin y).sdiff
      rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hadj.symm] at h
      have := hN_card y; omega
    have hinter : (Nx ∩ Ny).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hdisj' : Disjoint Nx Ny := Set.disjoint_iff_inter_eq_empty.mpr hemp
      have hle := Set.ncard_le_ncard (Set.union_subset hNx_sub hNy_sub) hS_fin
      rw [Set.ncard_union_eq hdisj' (hN_fin x).sdiff (hN_fin y).sdiff] at hle
      omega
    obtain ⟨s, hsx, hsy⟩ := hinter
    exact ⟨x, y, s, hadj, hsy.1, hsx.1.symm⟩
  · -- `|A| = 3`: say `A = {x, y, z}`. Either triangle, or path `x - y - z`, where `y` has 1
    -- neighbor `s₀ ∈ S`; either `s₀` forms a triangle with `x, y` or `z, y`, or `x, z` are twins!
    obtain ⟨x, y, z, hxy, hxz, hyz, hA_eq⟩ := Set.ncard_eq_three.mp h3
    have hxA : x ∈ A := hA_eq ▸ by simp
    have hyA : y ∈ A := hA_eq ▸ by simp
    have hzA : z ∈ A := hA_eq ▸ by simp
    by_cases htri : G.Adj x y ∧ G.Adj y z ∧ G.Adj z x
    · exact ⟨x, y, z, htri.1, htri.2.1, htri.2.2⟩
    -- Otherwise there is a middle vertex adjacent to the other two, which are non-adjacent.
    have hpath_center : ∃ a b c : V, a ≠ c ∧ A = {a, b, c} ∧
        G.Adj a b ∧ G.Adj b c ∧ ¬ G.Adj a c := by
      have hdeg_in : ∀ u ∈ A, ∃ v ∈ A, G.Adj u v := fun u hu ↦ by
        have hne_other : ∃ w ∈ A, w ≠ u := by
          rcases (hA_eq ▸ hu : u ∈ ({x, y, z} : Set V)) with hux | huy | huz
          · exact ⟨y, hyA, hux ▸ hxy.symm⟩
          · exact ⟨x, hxA, huy ▸ hxy⟩
          · exact ⟨x, hxA, huz ▸ hxz⟩
        obtain ⟨w, hwA, hwu⟩ := hne_other
        obtain ⟨p⟩ := hA_conn.preconnected ⟨u, hu⟩ ⟨w, hwA⟩
        cases p with
        | nil => exact absurd rfl hwu.symm
        | @cons _ t _ hut _ => exact ⟨t.1, t.2, hut⟩
      by_cases hab : G.Adj x y
      · by_cases hbc : G.Adj y z
        · exact ⟨x, y, z, hxz, hA_eq, hab, hbc, fun h ↦ htri ⟨hab, hbc, h.symm⟩⟩
        · obtain ⟨v, hvA, hzv⟩ := hdeg_in z hzA
          rcases (hA_eq ▸ hvA : v ∈ ({x, y, z} : Set V)) with hvx | hvy | hvz
          · refine ⟨z, x, y, hyz.symm, ?_, hvx ▸ hzv, hab, fun h ↦ hbc h.symm⟩
            rw [hA_eq]; ext t; simp; tauto
          · exact (hbc (hvy ▸ hzv).symm).elim
          · exact (G.loopless.irrefl z (hvz ▸ hzv)).elim
      · obtain ⟨v, hvA, hxv⟩ := hdeg_in x hxA
        rcases (hA_eq ▸ hvA : v ∈ ({x, y, z} : Set V)) with hvx | hvy | hvz
        · exact (G.loopless.irrefl x (hvx ▸ hxv)).elim
        · exact (hab (hvy ▸ hxv)).elim
        · obtain ⟨w, hwA, hyw⟩ := hdeg_in y hyA
          rcases (hA_eq ▸ hwA : w ∈ ({x, y, z} : Set V)) with hwx | hwy | hwz
          · exact (hab (hwx ▸ hyw).symm).elim
          · exact (G.loopless.irrefl y (hwy ▸ hyw)).elim
          · refine ⟨x, z, y, hxy, ?_, hvz ▸ hxv, (hwz ▸ hyw).symm, hab⟩
            rw [hA_eq]; ext t; simp; tauto
    obtain ⟨a, b, c, hac, hA_abc, hab, hbc, hnac⟩ := hpath_center
    have haA : a ∈ A := hA_abc ▸ by simp
    have hbA : b ∈ A := hA_abc ▸ by simp
    have hcA : c ∈ A := hA_abc ▸ by simp
    have hNb_sub : G.neighborSet b \ {a, c} ⊆ S := by
      intro w ⟨hbw, hwac⟩
      rcases hclosed b hbA w hbw with hwA | hwS
      · rcases (hA_abc ▸ hwA : w ∈ ({a, b, c} : Set V)) with hwa | hwb | hwc
        · exact (hwac (.inl hwa)).elim
        · exact (G.loopless.irrefl b (hwb ▸ hbw)).elim
        · exact (hwac (.inr hwc)).elim
      · exact hwS
    have hNb_card : (G.neighborSet b \ {a, c}).ncard = 1 := by
      have hsub : ({a, c} : Set V) ⊆ G.neighborSet b := by
        rintro w (rfl | rfl)
        · exact hab.symm
        · exact hbc
      have hun : (G.neighborSet b \ {a, c}) ∪ {a, c} = G.neighborSet b :=
        Set.sdiff_union_of_subset hsub
      have hdisj' : Disjoint (G.neighborSet b \ {a, c}) {a, c} := disjoint_sdiff_self_left
      have h1 := Set.ncard_union_eq hdisj' (hN_fin b).sdiff
        ((Set.finite_singleton c).insert a)
      rw [hun, hN_card b, Set.ncard_pair hac] at h1
      omega
    obtain ⟨s₀, hs₀_eq⟩ := Set.ncard_eq_one.mp hNb_card
    have hs₀_mem : s₀ ∈ G.neighborSet b \ {a, c} := hs₀_eq ▸ Set.mem_singleton s₀
    have hbs₀ : G.Adj b s₀ := hs₀_mem.1
    have hs₀S : s₀ ∈ S := hNb_sub hs₀_mem
    by_cases has₀ : G.Adj a s₀
    · exact ⟨a, b, s₀, hab, hbs₀, has₀.symm⟩
    by_cases hcs₀ : G.Adj c s₀
    · exact ⟨c, b, s₀, hbc.symm, hbs₀, hcs₀.symm⟩
    -- Neither `a` nor `c` is adjacent to `s₀`, so `N(a)\{b} = S\{s₀} = N(c)\{b}`, giving twins!
    have hNa_sub : G.neighborSet a \ {b} ⊆ S \ {s₀} := by
      intro w ⟨haw, hwb⟩
      refine ⟨?_, fun h ↦ has₀ ((Set.mem_singleton_iff.mp h) ▸ haw)⟩
      rcases hclosed a haA w haw with hwA | hwS
      · rcases (hA_abc ▸ hwA : w ∈ ({a, b, c} : Set V)) with hwa | hwb' | hwc
        · exact (G.loopless.irrefl a (hwa ▸ haw)).elim
        · exact (hwb hwb').elim
        · exact (hnac (hwc ▸ haw)).elim
      · exact hwS
    have hNc_sub : G.neighborSet c \ {b} ⊆ S \ {s₀} := by
      intro w ⟨hcw, hwb⟩
      refine ⟨?_, fun h ↦ hcs₀ ((Set.mem_singleton_iff.mp h) ▸ hcw)⟩
      rcases hclosed c hcA w hcw with hwA | hwS
      · rcases (hA_abc ▸ hwA : w ∈ ({a, b, c} : Set V)) with hwa | hwb' | hwc
        · exact (hnac (hwa ▸ hcw).symm).elim
        · exact (hwb hwb').elim
        · exact (G.loopless.irrefl c (hwc ▸ hcw)).elim
      · exact hwS
    have hSs₀_card : (S \ {s₀}).ncard = 2 := by
      have h := Set.ncard_insert_of_notMem (a := s₀) (s := S \ {s₀})
        (fun h ↦ h.2 rfl) hS_fin.sdiff
      rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hs₀S] at h
      omega
    have hNa_card : (G.neighborSet a \ {b}).ncard = 2 := by
      have h := Set.ncard_insert_of_notMem (a := b) (s := G.neighborSet a \ {b})
        (fun h ↦ h.2 rfl) (hN_fin a).sdiff
      rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hab] at h
      have := hN_card a; omega
    have hNc_card : (G.neighborSet c \ {b}).ncard = 2 := by
      have h := Set.ncard_insert_of_notMem (a := b) (s := G.neighborSet c \ {b})
        (fun h ↦ h.2 rfl) (hN_fin c).sdiff
      rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hbc.symm] at h
      have := hN_card c; omega
    have hNa_eq : G.neighborSet a \ {b} = S \ {s₀} :=
      Set.eq_of_subset_of_ncard_le hNa_sub (by omega) hS_fin.sdiff
    have hNc_eq : G.neighborSet c \ {b} = S \ {s₀} :=
      Set.eq_of_subset_of_ncard_le hNc_sub (by omega) hS_fin.sdiff
    have htwin : G.neighborSet a = G.neighborSet c := by
      have h1 : insert b (G.neighborSet a \ {b}) = G.neighborSet a := by
        rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hab]
      have h2 : insert b (G.neighborSet c \ {b}) = G.neighborSet c := by
        rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hbc.symm]
      rw [← h1, ← h2, hNa_eq, hNc_eq]
    exact (no_twins_of_deg_three hconn hvt hreg hac htwin).elim

/-- In a one-ended vertex-transitive locally finite graph, a finite connected block `A` whose
translates partition `V` cannot have `N_G(A)` meeting exactly `2` other blocks. -/
theorem not_two_neighbor_blocks {G : SimpleGraph V} [G.LocallyFinite]
    (hvt : G.IsVertexTransitive) (h1 : G.IsOneEnded)
    {A : Set V} (hA_fin : A.Finite) (hA_ne : A.Nonempty) (hA_conn : (G.induce A).Connected)
    (hpart : ∀ e : G ≃g G, e '' A = A ∨ Disjoint (e '' A) A)
    {B₁ B₂ : Set V} (hB₁ : ∃ e : G ≃g G, e '' A = B₁) (hB₂ : ∃ e : G ≃g G, e '' A = B₂)
    (hB₁_ne_A : B₁ ≠ A) (hB₂_ne_A : B₂ ≠ A) (hB₁₂ : B₁ ≠ B₂)
    (hadj₁ : ∃ x ∈ A, ∃ y ∈ B₁, G.Adj x y) (hadj₂ : ∃ x ∈ A, ∃ y ∈ B₂, G.Adj x y)
    (honly : ∀ x ∈ A, ∀ y, G.Adj x y → y ∈ A ∨ y ∈ B₁ ∨ y ∈ B₂) : False := by
  classical
  have hconn : G.Connected := hvt.connected_of_isOneEnded h1
  let _ : Infinite V := infinite_of_isOneEnded h1
  let Block := {X : Set V // ∃ e : G ≃g G, e '' A = X}
  have hblk_part : ∀ X Y : Block, X = Y ∨ Disjoint X.1 Y.1 := by
    rintro ⟨X, e₁, rfl⟩ ⟨Y, e₂, rfl⟩
    rcases hpart (e₁.trans e₂.symm) with h | h
    · left
      apply Subtype.ext
      have h1' : e₂ '' ((e₁.trans e₂.symm) '' A) = e₂ '' A := congrArg (e₂ '' ·) h
      simpa [Set.image_image] using h1'
    · right
      have h1' := Set.disjoint_image_of_injective e₂.injective h
      simpa [Set.image_image] using h1'
  have hblk_cover : ∀ v : V, ∃ X : Block, v ∈ X.1 := fun v ↦ by
    obtain ⟨a₀, ha₀⟩ := hA_ne
    obtain ⟨e, he⟩ := hvt a₀ v
    exact ⟨⟨e '' A, e, rfl⟩, a₀, ha₀, he⟩
  have hblk_uniq : ∀ {X Y : Block} {v : V}, v ∈ X.1 → v ∈ Y.1 → X = Y :=
    fun {X Y _} hvX hvY ↦
      (hblk_part X Y).resolve_right fun h ↦ Set.disjoint_left.mp h hvX hvY
  -- Define the quotient graph `Q` on `Block`.
  let Q : SimpleGraph Block :=
    { Adj := fun X Y ↦ X ≠ Y ∧ ∃ x ∈ X.1, ∃ y ∈ Y.1, G.Adj x y
      symm := ⟨fun _ _ ⟨hne, x, hx, y, hy, hxy⟩ ↦ ⟨hne.symm, y, hy, x, hx, hxy.symm⟩⟩
      loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩ }
  let bA : Block := ⟨A, Iso.refl, Set.image_id A⟩
  let b₁ : Block := ⟨B₁, hB₁⟩
  let b₂ : Block := ⟨B₂, hB₂⟩
  have hQ_nbr_A : ∀ Y : Block, Q.Adj bA Y ↔ Y = b₁ ∨ Y = b₂ := by
    intro Y
    constructor
    · rintro ⟨hne, x, hxA, y, hyY, hxy⟩
      rcases honly x hxA y hxy with hyA | hy₁ | hy₂
      · exact (hne (hblk_uniq hyA hyY)).elim
      · exact .inl (hblk_uniq hyY hy₁)
      · exact .inr (hblk_uniq hyY hy₂)
    · rintro (rfl | rfl)
      · exact ⟨fun h ↦ hB₁_ne_A (congrArg Subtype.val h).symm, hadj₁⟩
      · exact ⟨fun h ↦ hB₂_ne_A (congrArg Subtype.val h).symm, hadj₂⟩
  -- Every automorphism `e` of `G` induces an automorphism of `Q`.
  let actQ (e : G ≃g G) : Q ≃g Q :=
    { toFun := fun X ↦ ⟨e '' X.1, let ⟨e', he'⟩ := X.2; ⟨e'.trans e, by
        simpa [Set.image_image] using congrArg (e '' ·) he'⟩⟩
      invFun := fun X ↦ ⟨e.symm '' X.1, let ⟨e', he'⟩ := X.2; ⟨e'.trans e.symm, by
        simpa [Set.image_image] using congrArg (e.symm '' ·) he'⟩⟩
      left_inv := fun X ↦ Subtype.ext (by ext v; simp)
      right_inv := fun X ↦ Subtype.ext (by ext v; simp)
      map_rel_iff' := fun {X Y} ↦ by
        constructor
        · rintro ⟨hne, _, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hxy⟩
          exact ⟨fun h ↦ hne (congrArg _ h), x, hx, y, hy, e.map_rel_iff.mp hxy⟩
        · rintro ⟨hne, x, hx, y, hy, hxy⟩
          refine ⟨fun h ↦ hne (Subtype.ext ?_), e x, ⟨x, hx, rfl⟩, e y, ⟨y, hy, rfl⟩,
            e.map_rel_iff.mpr hxy⟩
          have hval : e '' X.1 = e '' Y.1 := congrArg Subtype.val h
          exact e.injective.image_injective hval }
  have hQ_nbr_two : ∀ X : Block, ∃ Y₁ Y₂ : Block, Y₁ ≠ Y₂ ∧
      ∀ Z : Block, Q.Adj X Z ↔ Z = Y₁ ∨ Z = Y₂ := by
    rintro ⟨X, e, rfl⟩
    have hX : (⟨e '' A, e, rfl⟩ : Block) = actQ e bA := Subtype.ext rfl
    refine ⟨actQ e b₁, actQ e b₂, fun h ↦ hB₁₂ (congrArg Subtype.val ((actQ e).injective h)),
      fun Z ↦ ?_⟩
    rw [hX]
    have h1' : Q.Adj (actQ e bA) Z ↔ Q.Adj bA ((actQ e).symm Z) := by
      simpa using ((actQ e).symm.map_rel_iff (a := actQ e bA) (b := Z)).symm
    rw [h1', hQ_nbr_A]
    constructor
    · rintro (h | h)
      · left; exact (actQ e).symm_apply_eq.mp h
      · right; exact (actQ e).symm_apply_eq.mp h
    · rintro (rfl | rfl)
      · left; simp
      · right; simp
  have hQ_lf : Q.LocallyFinite := fun X ↦
    let Y₁ := (hQ_nbr_two X).choose
    let Y₂ := (hQ_nbr_two X).choose_spec.choose
    Fintype.ofFinset {Y₁, Y₂} fun Z ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, mem_neighborSet]
      exact ((hQ_nbr_two X).choose_spec.choose_spec.2 Z).symm
  let _ : Q.LocallyFinite := hQ_lf
  have hQ_reg : ∀ X : Block, Q.degree X = 2 := fun X ↦ by
    obtain ⟨Y₁, Y₂, hne, hZ⟩ := hQ_nbr_two X
    rw [← Q.card_neighborFinset_eq_degree]
    have hset : Q.neighborFinset X = {Y₁, Y₂} := by
      ext Z; simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      exact hZ Z
    rw [hset, Finset.card_pair hne]
  have hQ_conn : Q.Connected := by
    refine (connected_iff Q).mpr ⟨fun X Y ↦ ?_, ⟨bA⟩⟩
    obtain ⟨eX, heX⟩ := X.2
    obtain ⟨eY, heY⟩ := Y.2
    obtain ⟨a₀, ha₀⟩ := hA_ne
    have hxX : eX a₀ ∈ X.1 := heX ▸ ⟨a₀, ha₀, rfl⟩
    have hyY : eY a₀ ∈ Y.1 := heY ▸ ⟨a₀, ha₀, rfl⟩
    obtain ⟨p⟩ := hconn.preconnected (eX a₀) (eY a₀)
    suffices ∀ {u v : V} (w : G.Walk u v) (U W : Block), u ∈ U.1 → v ∈ W.1 →
        Q.Reachable U W from
      this p X Y hxX hyY
    intro u v w
    induction w with
    | nil => intro U W hu hw; rw [hblk_uniq hu hw]
    | @cons u x v hux tail ih =>
      intro U W hu hv
      obtain ⟨M, hxM⟩ := hblk_cover x
      have hUM : Q.Reachable U M := by
        by_cases heq : U = M
        · rw [heq]
        · exact Adj.reachable ⟨heq, u, hu, x, hxM, hux⟩
      exact hUM.trans (ih M W hxM hv)
  have hQ_inf : Infinite Block := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    have huniv : (Set.univ : Set V) = ⋃ X : Block, X.1 := by
      ext v; simp only [Set.mem_univ, Set.mem_iUnion, true_iff]; exact hblk_cover v
    have hfin_V : (Set.univ : Set V).Finite := by
      rw [huniv]
      refine Set.finite_iUnion fun X ↦ ?_
      obtain ⟨e, he⟩ := X.2
      exact he ▸ hA_fin.image e
    exact Set.infinite_univ hfin_V
  let _ : Infinite Block := hQ_inf
  -- `b₁` and `b₂` cannot be reachable in `Q - {bA}` (otherwise `Q` has a finite closed cycle!).
  have hb₁_ne : b₁ ≠ bA := fun h ↦ hB₁_ne_A (congrArg Subtype.val h)
  have hb₂_ne : b₂ ≠ bA := fun h ↦ hB₂_ne_A (congrArg Subtype.val h)
  have hnot_reach : ¬ (Q.induce ({bA} : Set Block)ᶜ).Reachable ⟨b₁, hb₁_ne⟩ ⟨b₂, hb₂_ne⟩ := by
    intro hreach
    have h2 : Q.IsVertexConnected 2 := by
      rw [isVertexConnected_iff]
      refine ⟨by rw [ENat.card_eq_top_of_infinite]; exact le_top, fun S hS ↦ ?_⟩
      have hS_fin : S.Finite := Set.encard_lt_top_iff.mp (hS.trans (ENat.natCast_lt_top 2))
      have hS_lt : S.ncard < 2 := by
        rw [← ENat.natCast_lt_natCast, hS_fin.cast_ncard_eq]; exact hS
      by_cases hS0 : S = ∅
      · subst hS0
        rintro ⟨X, _⟩ ⟨Y, _⟩
        obtain ⟨p⟩ := hQ_conn.preconnected X Y
        exact ⟨p.induce _ fun _ _ ↦ Set.notMem_empty _⟩
      · have hS1 : S.ncard = 1 := by
          have := (Set.ncard_pos hS_fin).mpr (Set.nonempty_iff_ne_empty.mpr hS0); omega
        obtain ⟨X₀, rfl⟩ := Set.ncard_eq_one.mp hS1
        obtain ⟨e, he⟩ := X₀.2
        -- Transport `hreach` along `actQ e`: neighbors of `X₀` are reachable in `Q - {X₀}`!
        have hX₀ : actQ e bA = X₀ := Subtype.ext he
        have hnbr_reach : ∀ Y Z : Block, (hY : Q.Adj X₀ Y) → (hZ : Q.Adj X₀ Z) →
            (Q.induce ({X₀} : Set Block)ᶜ).Reachable ⟨Y, fun h ↦ (h ▸ hY).ne rfl⟩
              ⟨Z, fun h ↦ (h ▸ hZ).ne rfl⟩ := by
          intro Y Z hY hZ
          have hY' : Q.Adj bA ((actQ e).symm Y) := by
            rw [← hX₀] at hY; simpa using (actQ e).symm.map_rel_iff.mpr hY
          have hZ' : Q.Adj bA ((actQ e).symm Z) := by
            rw [← hX₀] at hZ; simpa using (actQ e).symm.map_rel_iff.mpr hZ
          have hmap : ∀ (u v : (({bA} : Set Block)ᶜ : Set Block)),
              (Q.induce ({bA} : Set Block)ᶜ).Reachable u v →
              (Q.induce ({X₀} : Set Block)ᶜ).Reachable
                ⟨actQ e u.1, fun h ↦ u.2 ((actQ e).injective (h.trans hX₀.symm))⟩
                ⟨actQ e v.1, fun h ↦ v.2 ((actQ e).injective (h.trans hX₀.symm))⟩ := by
            rintro u v ⟨p⟩
            let f : Q.induce ({bA} : Set Block)ᶜ →g Q.induce ({X₀} : Set Block)ᶜ :=
              { toFun := fun w ↦
                  ⟨actQ e w.1, fun h ↦ w.2 ((actQ e).injective (h.trans hX₀.symm))⟩
                map_rel' := fun h ↦ (actQ e).map_rel_iff.mpr h }
            exact ⟨p.map f⟩
          rcases (hQ_nbr_A _).mp hY' with hY1 | hY2 <;>
            rcases (hQ_nbr_A _).mp hZ' with hZ1 | hZ2
          · have hYZ : Y = Z := (actQ e).symm.injective (hY1.trans hZ1.symm)
            subst hYZ; rfl
          · have h1' := hmap ⟨b₁, hb₁_ne⟩ ⟨b₂, hb₂_ne⟩ hreach
            have hYeq : actQ e b₁ = Y := by rw [← hY1]; simp
            have hZeq : actQ e b₂ = Z := by rw [← hZ2]; simp
            convert h1' using 1
            · exact Subtype.ext hYeq.symm
            · exact Subtype.ext hZeq.symm
          · have h1' := hmap ⟨b₂, hb₂_ne⟩ ⟨b₁, hb₁_ne⟩ hreach.symm
            have hYeq : actQ e b₂ = Y := by rw [← hY2]; simp
            have hZeq : actQ e b₁ = Z := by rw [← hZ1]; simp
            convert h1' using 1
            · exact Subtype.ext hYeq.symm
            · exact Subtype.ext hZeq.symm
          · have hYZ : Y = Z := (actQ e).symm.injective (hY2.trans hZ2.symm)
            subst hYZ; rfl
        -- From any walk in `Q` avoiding `X₀` except possibly passing through `X₀`, bypass `X₀`.
        rintro ⟨U, hU⟩ ⟨W, hW⟩
        obtain ⟨p⟩ := hQ_conn.preconnected U W
        suffices ∀ n : ℕ, ∀ {u v : Block} (q : Q.Walk u v), q.length ≤ n →
            ∀ (hu : u ≠ X₀) (hv : v ≠ X₀),
            (Q.induce ({X₀} : Set Block)ᶜ).Reachable ⟨u, hu⟩ ⟨v, hv⟩ from
          this p.bypass.length p.bypass le_rfl hU hW
        intro n
        induction n with
        | zero =>
          intro u v q hlen hu hv
          cases q with
          | nil => exact Reachable.refl _
          | cons _ _ => simp at hlen
        | succ n ih =>
          intro u v q hlen hu hv
          cases q with
          | nil => exact Reachable.refl _
          | @cons _ x _ hux tail =>
            simp only [Walk.length_cons] at hlen
            by_cases hx : x = X₀
            · cases tail with
              | nil => exact absurd hx hv
              | @cons _ y _ hxy tail2 =>
                simp only [Walk.length_cons] at hlen
                have hux' : Q.Adj X₀ u := hx ▸ hux.symm
                have hxy' : Q.Adj X₀ y := hx ▸ hxy
                by_cases hy : y = X₀
                · exact (Q.loopless.irrefl X₀ (hy ▸ hxy')).elim
                · exact (hnbr_reach u y hux' hxy').trans (ih tail2 (by omega) hy hv)
            · exact (Adj.reachable (G := Q.induce ({X₀} : Set Block)ᶜ)
                (u := ⟨u, hu⟩) (v := ⟨x, hx⟩) hux).trans (ih tail (by omega) hx hv)
    exact not_isVertexConnected_two_of_regular_two hQ_conn hQ_reg h2
  -- Let `K₁, K₂` be the components of `b₁, b₂` in `Q - {bA}`. Both are infinite by handshaking!
  let K₁ : Q.ComponentCompl ({bA} : Set Block) := Q.componentComplMk hb₁_ne
  let K₂ : Q.ComponentCompl ({bA} : Set Block) := Q.componentComplMk hb₂_ne
  have hK_inf : ∀ (i : Bool),
      ((if i then K₁ else K₂ : Q.ComponentCompl ({bA} : Set Block)) : Set Block).Infinite := by
    intro i hfin
    let K : Q.ComponentCompl ({bA} : Set Block) := if i then K₁ else K₂
    let b₀ : Block := if i then b₁ else b₂
    have hb₀_mem : b₀ ∈ (K : Set Block) := by
      cases i
      · exact Q.componentComplMk_mem hb₂_ne
      · exact Q.componentComplMk_mem hb₁_ne
    have hother_not : (if i then b₂ else b₁) ∉ (K : Set Block) := by
      cases i
      · intro h; exact hnot_reach (ConnectedComponent.exact h.2)
      · intro h; exact hnot_reach (ConnectedComponent.exact h.2).symm
    let _ : Fintype (K : Set Block) := hfin.fintype
    let H : SimpleGraph (K : Set Block) := Q.induce (K : Set Block)
    have hdeg_H : ∀ X : (K : Set Block),
        H.degree X = if X.1 = b₀ then 1 else 2 := fun X ↦ by
      have hsub_K : ∀ Y : Block, Q.Adj X.1 Y → Y = bA ∨ Y ∈ (K : Set Block) := fun Y hXY ↦
        if hYA : Y = bA then .inl hYA else .inr (mem_componentCompl_of_adj X.2 hYA hXY)
      have hmap_card : (H.neighborFinset X).card =
          ((Q.neighborFinset X.1).filter (fun Y ↦ Y ≠ bA)).card := by
        refine Finset.card_bij (fun Y _ ↦ Y.1) ?_ ?_ ?_
        · intro Y hY
          rw [Finset.mem_filter, mem_neighborFinset]
          exact ⟨(mem_neighborFinset H X Y).mp hY, Y.2.1⟩
        · intro Y₁ _ Y₂ _ h; exact Subtype.ext h
        · intro Y hY
          rw [Finset.mem_filter, mem_neighborFinset] at hY
          have hYK : Y ∈ (K : Set Block) := (hsub_K Y hY.1).resolve_left hY.2
          exact ⟨⟨Y, hYK⟩, (mem_neighborFinset H X ⟨Y, hYK⟩).mpr hY.1, rfl⟩
      rw [← H.card_neighborFinset_eq_degree, hmap_card]
      have hcard2 : (Q.neighborFinset X.1).card = 2 := by
        rw [Q.card_neighborFinset_eq_degree, hQ_reg X.1]
      by_cases hXb : X.1 = b₀
      · simp only [hXb, ↓reduceIte]
        have hbA_mem : bA ∈ Q.neighborFinset X.1 := by
          rw [mem_neighborFinset, hXb]
          cases i
          · exact ((hQ_nbr_A b₂).mpr (.inr rfl)).symm
          · exact ((hQ_nbr_A b₁).mpr (.inl rfl)).symm
        have hfilt : (Q.neighborFinset X.1).filter (fun Y ↦ Y ≠ bA) =
            (Q.neighborFinset X.1).erase bA := by
          ext Y; simp [Finset.mem_erase, and_comm]
        rw [hfilt, Finset.card_erase_of_mem hbA_mem, hcard2]
      · simp only [hXb, ↓reduceIte]
        have hbA_not : bA ∉ Q.neighborFinset X.1 := by
          rw [mem_neighborFinset]
          intro hXA
          rcases (hQ_nbr_A X.1).mp hXA.symm with h1' | h2'
          · cases i
            · exact hother_not (h1' ▸ X.2)
            · exact hXb h1'
          · cases i
            · exact hXb h2'
            · exact hother_not (h2' ▸ X.2)
        have hfilt : (Q.neighborFinset X.1).filter (fun Y ↦ Y ≠ bA) = Q.neighborFinset X.1 :=
          Finset.filter_true_of_mem fun Y hY hYA ↦ hbA_not (hYA ▸ hY)
        rw [hfilt, hcard2]
    have hsum_even : Even (∑ X : (K : Set Block), H.degree X) := by
      rw [H.sum_degrees_eq_twice_card_edges]; exact even_two_mul _
    have hsum_odd : Odd (∑ X : (K : Set Block), H.degree X) := by
      let b₀K : (K : Set Block) := ⟨b₀, hb₀_mem⟩
      have h1' : ∑ X : (K : Set Block), H.degree X =
          H.degree b₀K + ∑ X ∈ Finset.univ.erase b₀K, H.degree X :=
        (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b₀K)).symm
      rw [h1', hdeg_H b₀K]
      simp only [b₀K, ↓reduceIte]
      have hrest : ∑ X ∈ Finset.univ.erase b₀K, H.degree X =
          ∑ _X ∈ Finset.univ.erase b₀K, (2 : ℕ) :=
        Finset.sum_congr rfl fun X hX ↦ by
          have hne : X.1 ≠ b₀ := fun h ↦ (Finset.mem_erase.mp hX).1 (Subtype.ext h)
          rw [hdeg_H X]
          simp only [hne, ↓reduceIte]
      rw [hrest, Finset.sum_const, smul_eq_mul, mul_comm]
      exact ⟨(Finset.univ.erase b₀K).card, by ring⟩
    exact (Nat.not_even_iff_odd.mpr hsum_odd) hsum_even
  -- Lift `K₁` and `K₂` to disjoint infinite connected subsets `U₁, U₂` of `G - A`!
  let U₁ : Set V := ⋃ X ∈ (K₁ : Set Block), X.1
  let U₂ : Set V := ⋃ X ∈ (K₂ : Set Block), X.1
  have hU_props : ∀ (K : Q.ComponentCompl ({bA} : Set Block)), (K : Set Block).Infinite →
      let U : Set V := ⋃ X ∈ (K : Set Block), X.1
      U.Infinite ∧ Disjoint U A ∧ (G.induce U).Connected := fun K hKinf ↦ by
    intro U
    have hdisj_UA : Disjoint U A := by
      rw [Set.disjoint_left]
      rintro v hvU hvA
      simp only [U, Set.mem_iUnion, exists_prop] at hvU
      obtain ⟨X, hXK, hvX⟩ := hvU
      exact hXK.1 (hblk_uniq hvX hvA)
    have hinf_U : U.Infinite := by
      intro hfin_U
      have hne_X : ∀ X : Block, X.1.Nonempty := fun ⟨_, e, he⟩ ↦ by
        obtain ⟨a₀, ha₀⟩ := hA_ne; exact ⟨e a₀, he ▸ ⟨a₀, ha₀, rfl⟩⟩
      let f : {X : Block // X ∈ (K : Set Block)} → V := fun X ↦ (hne_X X.1).choose
      have hf_inj : Function.Injective f := fun X Y hXY ↦ by
        have h1' : f X ∈ X.1.1 := (hne_X X.1).choose_spec
        have h2' : f Y ∈ Y.1.1 := (hne_X Y.1).choose_spec
        exact Subtype.ext (hblk_uniq h1' (hXY ▸ h2'))
      have hf_sub : Set.range f ⊆ U := by
        rintro _ ⟨X, rfl⟩
        exact Set.mem_biUnion X.2 (hne_X X.1).choose_spec
      have hfin_rng : (Set.range f).Finite := hfin_U.subset hf_sub
      have hfin_K : Finite {X : Block // X ∈ (K : Set Block)} :=
        @Finite.of_injective _ _ (hfin_rng.to_subtype)
          (fun X ↦ ⟨f X, Set.mem_range_self X⟩)
          (fun _ _ h ↦ hf_inj (congrArg Subtype.val h))
      exact hKinf (Set.toFinite _)
    have hconn_U : (G.induce U).Connected := by
      have hK_conn := connected_induce_componentCompl K
      obtain ⟨⟨X₀, hX₀K⟩⟩ := hK_conn.nonempty
      obtain ⟨e₀, he₀⟩ := X₀.2
      obtain ⟨a₀, ha₀⟩ := hA_ne
      refine (connected_iff _).mpr ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_,
        ⟨⟨e₀ a₀, Set.mem_biUnion hX₀K (he₀ ▸ ⟨a₀, ha₀, rfl⟩)⟩⟩⟩
      simp only [U, Set.mem_iUnion, exists_prop] at hu hv
      obtain ⟨X, hXK, huX⟩ := hu
      obtain ⟨Y, hYK, hvY⟩ := hv
      obtain ⟨p⟩ := hK_conn.preconnected ⟨X, hXK⟩ ⟨Y, hYK⟩
      have hblk_reach : ∀ (Z : Block) (hZK : Z ∈ (K : Set Block)) {x y : V}
          (hx : x ∈ Z.1) (hy : y ∈ Z.1),
          (G.induce U).Reachable ⟨x, Set.mem_biUnion hZK hx⟩ ⟨y, Set.mem_biUnion hZK hy⟩ := by
        intro Z hZK x y hx hy
        obtain ⟨eZ, heZ⟩ := Z.2
        have hx' : eZ.symm x ∈ A := by
          rw [← heZ] at hx; obtain ⟨a, ha, rfl⟩ := hx; simpa using ha
        have hy' : eZ.symm y ∈ A := by
          rw [← heZ] at hy; obtain ⟨a, ha, rfl⟩ := hy; simpa using ha
        obtain ⟨q⟩ := hA_conn.preconnected ⟨eZ.symm x, hx'⟩ ⟨eZ.symm y, hy'⟩
        let ι : G.induce A →g G.induce U :=
          { toFun := fun w ↦ ⟨eZ w.1, Set.mem_biUnion hZK (heZ ▸ ⟨w.1, w.2, rfl⟩)⟩
            map_rel' := fun h ↦ eZ.map_rel_iff.mpr h }
        have hq := Reachable.map ι ⟨q⟩
        convert hq using 1
        · exact Subtype.ext (eZ.apply_symm_apply x).symm
        · exact Subtype.ext (eZ.apply_symm_apply y).symm
      suffices ∀ {P R : (K : Set Block)} (q : (Q.induce (K : Set Block)).Walk P R)
          {x y : V} (hx : x ∈ P.1.1) (hy : y ∈ R.1.1),
          (G.induce U).Reachable ⟨x, Set.mem_biUnion P.2 hx⟩ ⟨y, Set.mem_biUnion R.2 hy⟩ from
        this p huX hvY
      intro P R q
      induction q with
      | @nil P => intro x y hx hy; exact hblk_reach P.1 P.2 hx hy
      | @cons P M R hPM tail ih =>
        intro x y hx hy
        obtain ⟨-, x', hx', m', hm', hx'm'⟩ := hPM
        have h1' := hblk_reach P.1 P.2 hx hx'
        have h2' : (G.induce U).Reachable ⟨x', Set.mem_biUnion P.2 hx'⟩
            ⟨m', Set.mem_biUnion M.2 hm'⟩ := Adj.reachable hx'm'
        exact (h1'.trans h2').trans (ih hm' hy)
    exact ⟨hinf_U, hdisj_UA, hconn_U⟩
  obtain ⟨hU₁_inf, hU₁_disj, hU₁_conn⟩ := hU_props K₁ (hK_inf true)
  obtain ⟨hU₂_inf, hU₂_disj, hU₂_conn⟩ := hU_props K₂ (hK_inf false)
  have hU₁_sub : U₁ ⊆ uniqueInfiniteComp G h1 A hA_fin :=
    subset_uniqueInfiniteComp_of_infinite_connected h1 hA_fin hU₁_disj hU₁_conn hU₁_inf
  have hU₂_sub : U₂ ⊆ uniqueInfiniteComp G h1 A hA_fin :=
    subset_uniqueInfiniteComp_of_infinite_connected h1 hA_fin hU₂_disj hU₂_conn hU₂_inf
  obtain ⟨u₁, hu₁⟩ := hU₁_inf.nonempty
  obtain ⟨u₂, hu₂⟩ := hU₂_inf.nonempty
  obtain ⟨p⟩ := (uniqueInfiniteComp_connected h1 hA_fin).preconnected
    ⟨u₁, hU₁_sub hu₁⟩ ⟨u₂, hU₂_sub hu₂⟩
  -- Project walk `p` in `G - A` to a walk in `Q - {bA}` from `K₁` to `K₂`, contradiction!
  have hproj : ∀ {x y : uniqueInfiniteComp G h1 A hA_fin}
      (w : (G.induce (uniqueInfiniteComp G h1 A hA_fin)).Walk x y)
      (X Y : Block) (hX : X ≠ bA) (hY : Y ≠ bA),
      x.1 ∈ X.1 → y.1 ∈ Y.1 → (Q.induce ({bA} : Set Block)ᶜ).Reachable ⟨X, hX⟩ ⟨Y, hY⟩ := by
    intro x y w
    induction w with
    | nil =>
      intro X Y hX hY hx hy
      have heq : X = Y := hblk_uniq hx hy
      subst heq; rfl
    | @cons x z y hxz tail ih =>
      intro X Y hX hY hx hy
      obtain ⟨M, hzM⟩ := hblk_cover z.1
      have hM_ne : M ≠ bA := fun h ↦ by
        have hMA : M.1 = A := congrArg Subtype.val h
        have hzA : z.1 ∈ A := (Set.ext_iff.mp hMA z.1).mp hzM
        exact Set.disjoint_left.mp (uniqueInfiniteComp_disjoint h1 hA_fin) hzA z.2
      have hXM : (Q.induce ({bA} : Set Block)ᶜ).Reachable ⟨X, hX⟩ ⟨M, hM_ne⟩ := by
        by_cases heq : X = M
        · subst heq; rfl
        · exact Adj.reachable ⟨heq, x.1, hx, z.1, hzM, hxz⟩
      exact hXM.trans (ih M Y hM_ne hY hzM hy)
  simp only [Set.mem_iUnion, exists_prop] at hu₁
  simp only [Set.mem_iUnion, exists_prop] at hu₂
  obtain ⟨X₁, hX₁K₁, hu₁X₁⟩ := hu₁
  obtain ⟨X₂, hX₂K₂, hu₂X₂⟩ := hu₂
  have hreach_X : (Q.induce ({bA} : Set Block)ᶜ).Reachable ⟨X₁, hX₁K₁.1⟩ ⟨X₂, hX₂K₂.1⟩ :=
    hproj p X₁ X₂ hX₁K₁.1 hX₂K₂.1 hu₁X₁ hu₂X₂
  have h1' : (Q.induce ({bA} : Set Block)ᶜ).Reachable ⟨b₁, hb₁_ne⟩ ⟨X₁, hX₁K₁.1⟩ :=
    (ConnectedComponent.exact hX₁K₁.2).symm
  have h2' : (Q.induce ({bA} : Set Block)ᶜ).Reachable ⟨X₂, hX₂K₂.1⟩ ⟨b₂, hb₂_ne⟩ :=
    ConnectedComponent.exact hX₂K₂.2
  exact hnot_reach ((h1'.trans hreach_X).trans h2')

end BlockQuotient

end SimpleGraph
