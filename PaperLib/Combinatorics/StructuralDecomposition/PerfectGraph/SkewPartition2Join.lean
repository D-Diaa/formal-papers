module

public import Mathlib.Tactic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.BasicClassesCore1
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.BasicClasses
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.SkewPartition2JoinCore1

/-!
# Skew Partitions, Balanced Skew Partitions, 2-Joins, and Minimum Imperfect Graphs

This module formalizes structural decomposition cutsets central to perfect graph theory:

1. **Minimum imperfect graphs**: Basic properties including self-complementarity,
   non-colorability by the clique number, and the existence of a maximum clique disjoint
   from any given independent set.
2. **Star cutsets and Chvátal's Star Cutset Lemma**: No finite minimum imperfect graph
   admits a star cutset, an antistar cutset, or a clique cutset.
3. **Skew partitions and balanced skew partitions**: Definitions, self-complementarity,
   relation to star cutsets, and a concrete balanced skew partition on the diamond graph.
4. **2-joins and the Cornuéjols–Cunningham clique-number obstruction**: In any finite
   minimum imperfect graph admitting a non-adjacent proper 2-join `(V₁, V₂; A₁, B₁, A₂, B₂)`,
   all four attachment sets have equal clique number equal to half the clique number of `G`.
   In particular, `G.cliqueNum` must be even.
5. **Homogeneous sets, homogeneous pairs, and odd induced paths in Berge graphs**:
   No finite minimum imperfect graph admits a homogeneous set, and in any Berge graph a
   vertex adjacent to both endpoints of an odd induced path of length at least `3` must
   have an interior neighbor on the path.
-/

@[expose] public section

namespace PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.SkewPartition2Join

open SimpleGraph
open PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.BasicClasses

variable {V : Type*}

/-! ## Section 1: Complete/Anticomplete Relations and Induced Paths -/

/-- **Lovász's Homogeneous Set Lemma**: no finite minimum imperfect graph admits a
homogeneous set. -/
theorem IsMinimumImperfect.not_isHomogeneousSet [Finite V] {G : SimpleGraph V}
    (hG : IsMinimumImperfect G) (X : Set V) : ¬ IsHomogeneousSet G X := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rintro ⟨⟨x₀, x₁, hx₀, hx₁, hne⟩, hX_ne_univ, hhom⟩
  have hcol_of_perf :
      ∀ {W : Type _} [Finite W] {H : SimpleGraph W}, H.IsPerfect → H.Colorable H.cliqueNum := by
    intro W _ H hH
    have : Fintype W := Fintype.ofFinite W
    have h1 := (isPerfect_iff_forall_induce_colorable H).mp hH Set.univ
    let e : H.induce Set.univ ≃g H :=
      { toFun := Subtype.val
        invFun := fun x => ⟨x, trivial⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
    have hle : (H.induce Set.univ).cliqueNum ≤ H.cliqueNum := by
      obtain ⟨K, hK⟩ := (H.induce Set.univ).exists_isNClique_cliqueNum
      rw [← hK.2, ← Finset.card_map e.toEquiv.toEmbedding]
      refine SimpleGraph.IsClique.card_le_cliqueNum ?_
      intro a ha b hb hab
      rw [Finset.coe_map, Set.mem_image] at ha hb
      rcases ha with ⟨a', ha', rfl⟩
      rcases hb with ⟨b', hb', rfl⟩
      exact e.map_rel_iff.mpr (hK.1 ha' hb' (fun h => hab (congrArg e h)))
    obtain ⟨c⟩ := h1.mono hle
    exact ⟨c.comp e.symm.toHom⟩
  let S : Set V := Xᶜ ∪ {x₀}
  have hS_ne : S ≠ Set.univ := by
    intro hS
    have hx₁S : x₁ ∈ S := hS.symm ▸ Set.mem_univ x₁
    rcases hx₁S with hx₁c | hx₁eq
    · exact hx₁c hx₁
    · exact hne (Set.mem_singleton_iff.mp hx₁eq).symm
  have hH_perf : (G.induce S).IsPerfect := hG.2 S hS_ne
  have hX_perf : (G.induce X).IsPerfect := hG.2 X hX_ne_univ
  let x₀_S : ↥S := ⟨x₀, Or.inr rfl⟩
  let H : SimpleGraph ↥S := G.induce S
  let w : ↥S → ℕ := fun u => if u = x₀_S then (G.induce X).cliqueNum else 1
  let E : SimpleGraph (Σ u : ↥S, Fin (w u)) := cliqueExpand H w
  have hE_perf : E.IsPerfect := IsPerfect.cliqueExpand hH_perf w
  have hE_le : E.cliqueNum ≤ G.cliqueNum := by
    refine cliqueNum_cliqueExpand_le H w (fun K hK => ?_)
    by_cases hx₀K : x₀_S ∈ K
    · have hsum : ∑ u ∈ K, w u = w x₀_S + ∑ u ∈ K.erase x₀_S, w u :=
        (Finset.add_sum_erase K w hx₀K).symm
      have hw_erase : ∀ u ∈ K.erase x₀_S, w u = 1 := by
        intro u hu
        simp [w, Finset.ne_of_mem_erase hu]
      rw [hsum, Finset.sum_congr rfl hw_erase, Finset.sum_const, smul_eq_mul, mul_one]
      simp only [w, ↓reduceIte]
      obtain ⟨KX, hKX⟩ := (G.induce X).exists_isNClique_cliqueNum
      let C₁ : Finset V := (K.erase x₀_S).map ⟨Subtype.val, Subtype.val_injective⟩
      let C₂ : Finset V := KX.map ⟨Subtype.val, Subtype.val_injective⟩
      have hC₁_notX : ∀ v ∈ C₁, v ∉ X := by
        intro v hv
        rcases Finset.mem_map.mp hv with ⟨u, hu, rfl⟩
        have hne_u : u ≠ x₀_S := Finset.ne_of_mem_erase hu
        rcases u.2 with huc | hueq
        · exact huc
        · exfalso; apply hne_u; exact Subtype.ext (Set.mem_singleton_iff.mp hueq)
      have hC₂_X : ∀ v ∈ C₂, v ∈ X := by
        intro v hv
        rcases Finset.mem_map.mp hv with ⟨u, _, rfl⟩
        exact u.2
      have hdisj : Disjoint C₁ C₂
          := Finset.disjoint_left.mpr (fun v hv₁ hv₂ => hC₁_notX v hv₁ (hC₂_X v hv₂))
      have hC₁_adj_X : ∀ v ∈ C₁, ∀ x ∈ X, G.Adj v x := by
        intro v hv
        rcases Finset.mem_map.mp hv with ⟨u, hu, rfl⟩
        have hadj₀ : G.Adj u.1 x₀
            := hK (Finset.mem_of_mem_erase hu) hx₀K (Finset.ne_of_mem_erase hu)
        rcases hhom u.1 (hC₁_notX u.1 hv) with hall | hnone
        · exact hall
        · exact (hnone x₀ hx₀ hadj₀).elim
      have hclique : G.IsClique ((C₁ ∪ C₂ : Finset V) : Set V) := by
        intro a ha b hb hab
        rw [Finset.coe_union, Set.mem_union] at ha hb
        rcases ha with ha | ha <;> rcases hb with hb | hb
        · rcases Finset.mem_map.mp ha with ⟨a', ha', rfl⟩
          rcases Finset.mem_map.mp hb with ⟨b', hb', rfl⟩
          exact hK (Finset.mem_of_mem_erase ha') (Finset.mem_of_mem_erase hb')
            (fun h => hab (congrArg Subtype.val h))
        · exact hC₁_adj_X a ha b (hC₂_X b hb)
        · exact (hC₁_adj_X b hb a (hC₂_X a ha)).symm
        · rcases Finset.mem_map.mp ha with ⟨a', ha', rfl⟩
          rcases Finset.mem_map.mp hb with ⟨b', hb', rfl⟩
          exact hKX.1 ha' hb' (fun h => hab (congrArg Subtype.val h))
      have hcard : (C₁ ∪ C₂).card = (K.erase x₀_S).card + (G.induce X).cliqueNum := by
        rw [Finset.card_union_of_disjoint hdisj]
        simp only [C₁, C₂, Finset.card_map, hKX.2]
      have hle := hclique.card_le_cliqueNum
      omega
    · have hw_K : ∀ u ∈ K, w u = 1 := by
        intro u hu
        have hne_u : u ≠ x₀_S := fun h => hx₀K (h ▸ hu)
        simp [w, hne_u]
      rw [Finset.sum_congr rfl hw_K, Finset.sum_const, smul_eq_mul, mul_one]
      let C : Finset V := K.map ⟨Subtype.val, Subtype.val_injective⟩
      have hclique : G.IsClique (C : Set V) := by
        intro a ha b hb hab
        rcases Finset.mem_map.mp ha with ⟨a', ha', rfl⟩
        rcases Finset.mem_map.mp hb with ⟨b', hb', rfl⟩
        exact hK ha' hb' (fun h => hab (congrArg Subtype.val h))
      have hle := hclique.card_le_cliqueNum
      simpa [C] using hle
  obtain ⟨cE⟩ := (hcol_of_perf hE_perf).mono hE_le
  obtain ⟨cX⟩ := hcol_of_perf hX_perf
  have hcolG : G.Colorable G.cliqueNum := by
    refine ⟨SimpleGraph.Coloring.mk (fun v =>
      if hv : v ∈ X then
        cE ⟨x₀_S, ⟨(cX ⟨v, hv⟩).1, by simp [w]⟩⟩
      else
        cE ⟨⟨v, Or.inl hv⟩, ⟨0, by
          have hne_v : (⟨v, Or.inl hv⟩ : ↥S) ≠ x₀_S := by
            intro h
            have hval : v = x₀ := congrArg Subtype.val h
            exact hv (hval ▸ hx₀)
          simp [w, hne_v]⟩⟩) ?_⟩
    intro u v huv
    by_cases hu : u ∈ X <;> by_cases hv : v ∈ X
    · simp only [hu, hv, ↓reduceDIte]
      apply cE.valid
      have hne_c : cX ⟨u, hu⟩ ≠ cX ⟨v, hv⟩ := cX.valid huv
      refine Or.inl ⟨rfl, ?_⟩
      intro h
      injection h with _ h2
      have hval : (cX ⟨u, hu⟩).1 = (cX ⟨v, hv⟩).1 := congrArg (Fin.val (n := w x₀_S)) h2
      exact hne_c (Fin.ext hval)
    · simp only [hu, hv, ↓reduceDIte]
      apply cE.valid
      have hadj_x₀ : G.Adj x₀ v := by
        rcases hhom v hv with hall | hnone
        · exact (hall x₀ hx₀).symm
        · exact (hnone u hu huv.symm).elim
      exact Or.inr hadj_x₀
    · simp only [hu, hv, ↓reduceDIte]
      apply cE.valid
      have hadj_x₀ : G.Adj u x₀ := by
        rcases hhom u hu with hall | hnone
        · exact hall x₀ hx₀
        · exact (hnone v hv huv).elim
      exact Or.inr hadj_x₀
    · simp only [hu, hv, ↓reduceDIte]
      apply cE.valid
      exact Or.inr huv
  exact hG.not_colorable_cliqueNum hcolG

/-- A *homogeneous pair* in `G` is a pair of disjoint nonempty sets `A, B` with
`A ∪ B ≠ Set.univ` such that every vertex outside `A ∪ B` is complete or anticomplete
to `A` and complete or anticomplete to `B`. -/
def IsHomogeneousPair (G : SimpleGraph V) (A B : Set V) : Prop :=
  Disjoint A B ∧ A.Nonempty ∧ B.Nonempty ∧ A ∪ B ≠ Set.univ ∧
    ∀ v ∉ A ∪ B,
      ((∀ a ∈ A, G.Adj v a) ∨ (∀ a ∈ A, ¬ G.Adj v a)) ∧
      ((∀ b ∈ B, G.Adj v b) ∨ (∀ b ∈ B, ¬ G.Adj v b))

/-- Every homogeneous set yields a homogeneous pair by splitting off one vertex. -/
theorem isHomogeneousPair_of_isHomogeneousSet {G : SimpleGraph V} {X : Set V}
    (hX : IsHomogeneousSet G X) :
    ∃ A B : Set V, A ∪ B = X ∧ IsHomogeneousPair G A B := by
  obtain ⟨⟨x, y, hx, hy, hne⟩, hne_univ, hhom⟩ := hX
  have hunion : ({x} : Set V) ∪ (X \ {x}) = X := by
    ext z
    constructor
    · rintro (rfl | ⟨hz, _⟩)
      · exact hx
      · exact hz
    · intro hz
      by_cases hzx : z = x
      · exact Or.inl hzx
      · exact Or.inr ⟨hz, hzx⟩
  refine ⟨{x}, X \ {x}, hunion, ?_, ⟨x, rfl⟩, ⟨y, hy, hne.symm⟩, hunion.symm ▸ hne_univ, ?_⟩
  · simp
  · intro v hv
    have hvX : v ∉ X := hunion ▸ hv
    rcases hhom v hvX with hall | hnone
    · exact ⟨Or.inl (fun a ha => hall a (ha ▸ hx)), Or.inl (fun b hb => hall b hb.1)⟩
    · exact ⟨Or.inr (fun a ha => hnone a (ha ▸ hx)), Or.inr (fun b hb => hnone b hb.1)⟩

/-- In a Berge graph, any vertex adjacent to both endpoints of an odd induced path of length
at least `3` must also be adjacent to an interior vertex of the path. -/
theorem IsBerge.exists_interior_adj_of_odd_inducedPath {G : SimpleGraph V}
    (hG : IsBerge G) (k : ℕ) (hodd : Odd k) (hk : 3 ≤ k)
    (f : Fin (k + 1) → V) (hf : IsInducedPath G k f)
    (t : V) (ht0 : G.Adj t (f 0)) (htk : G.Adj t (f ⟨k, by omega⟩)) :
    ∃ i : Fin (k + 1), 0 < i.val ∧ i.val < k ∧ G.Adj t (f i) := by
  by_contra hno
  push Not at hno
  have ht_not_mem : ∀ r : Fin (k + 1), t ≠ f r := by
    intro r hr
    subst hr
    have h1 := (hf.2 r 0).mp ht0
    have h2 := (hf.2 r ⟨k, by omega⟩).mp htk
    simp only [Fin.val_zero] at h1
    dsimp only at h2
    omega
  let g : Fin (k + 2) → V := fun i =>
    if h : i.val < k + 1 then f ⟨i.val, h⟩ else t
  have hg_inj : Function.Injective g := by
    intro i j hij
    dsimp only [g] at hij
    split_ifs at hij with hi hj hj
    · have := hf.1 hij
      exact Fin.ext (Fin.mk.inj this)
    · exact absurd hij.symm (ht_not_mem ⟨i.val, hi⟩)
    · exact absurd hij (ht_not_mem ⟨j.val, hj⟩)
    · exact Fin.ext (by omega)
  have hadd1 : ∀ a b : Fin (k + 2), a - b = 1 ↔
      a.val = b.val + 1 ∨ (a.val = 0 ∧ b.val = k + 1) := by
    intro a b
    rw [sub_eq_iff_eq_add, Fin.ext_iff, Fin.val_add, Fin.val_one']
    rw [Nat.mod_eq_of_lt (by omega : 1 < k + 2)]
    by_cases hb : b.val < k + 1
    · rw [Nat.mod_eq_of_lt (by omega : 1 + b.val < k + 2)]
      omega
    · have hb' : b.val = k + 1 := by omega
      rw [hb', show 1 + (k + 1) = k + 2 by omega, Nat.mod_self]
      omega
  have hcyc : ∀ i j : Fin (k + 2), (cycleGraph (k + 2)).Adj i j ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
        (i.val = 0 ∧ j.val = k + 1) ∨ (j.val = 0 ∧ i.val = k + 1) := by
    intro i j
    simp only [cycleGraph_adj, hadd1]
    constructor <;> intro h <;> omega
  have hg_adj : ∀ {i j : Fin (k + 2)}, G.Adj (g i) (g j) ↔ (cycleGraph (k + 2)).Adj i j := by
    intro i j
    rw [hcyc i j]
    dsimp only [g]
    split_ifs with hi hj hj
    · rw [hf.2 ⟨i.val, hi⟩ ⟨j.val, hj⟩]
      dsimp only
      constructor <;> intro h <;> omega
    · by_cases hi0 : i.val = 0
      · have hfeq : f ⟨i.val, hi⟩ = f 0 := congrArg f (Fin.ext hi0)
        rw [hfeq]
        exact ⟨fun _ => by omega, fun _ => ht0.symm⟩
      · by_cases hik : i.val = k
        · have hfeq : f ⟨i.val, hi⟩ = f ⟨k, by omega⟩ := congrArg f (Fin.ext hik)
          rw [hfeq]
          exact ⟨fun _ => by omega, fun _ => htk.symm⟩
        · have hna : ¬ G.Adj (f ⟨i.val, hi⟩) t := fun hadj =>
            hno ⟨i.val, hi⟩ (show 0 < i.val by omega) (show i.val < k by omega) hadj.symm
          exact ⟨fun hadj => absurd hadj hna, fun h => by omega⟩
    · by_cases hj0 : j.val = 0
      · have hfeq : f ⟨j.val, hj⟩ = f 0 := congrArg f (Fin.ext hj0)
        rw [hfeq]
        exact ⟨fun _ => by omega, fun _ => ht0⟩
      · by_cases hjk : j.val = k
        · have hfeq : f ⟨j.val, hj⟩ = f ⟨k, by omega⟩ := congrArg f (Fin.ext hjk)
          rw [hfeq]
          exact ⟨fun _ => by omega, fun _ => htk⟩
        · have hna : ¬ G.Adj t (f ⟨j.val, hj⟩) :=
            hno ⟨j.val, hj⟩ (show 0 < j.val by omega) (show j.val < k by omega)
          exact ⟨fun hadj => absurd hadj hna, fun h => by omega⟩
    · exact ⟨fun hadj => absurd rfl (G.ne_of_adj hadj), fun h => by omega⟩
  have h5 : 5 ≤ k + 2 := by omega
  have hodd2 : Odd (k + 2) := by
    rcases hodd with ⟨m, rfl⟩
    exact ⟨m + 1, by omega⟩
  exact hG.1 ⟨k + 2, hodd2, h5, ⟨⟨⟨g, hg_inj⟩, hg_adj⟩⟩⟩

end PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.SkewPartition2Join
