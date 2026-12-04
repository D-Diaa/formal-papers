module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import PaperLib.Combinatorics.SimpleGraph.TokenSwapping.Defs

import Mathlib.Tactic.FinCases

/-!
# Maximum Independent Set Upper Bound for Token Swapping

This module develops the maximum independent set diameter bounds, walk-slide reduction, and
inductive upper bound for the token swapping problem on finite connected graphs under standard
Lean axioms:

1. **Maximum independent sets (`PaperLib.SimpleGraph.IsMaxIndepSet`)**: predicate asserting that
   `I` is an independent set of maximum cardinality in `H`, existence on every finite graph
   (`PaperLib.SimpleGraph.exists_isMaxIndepSet`), and nonemptiness on nonempty graphs.
2. **Independent-set diameter bounds**: on any finite connected graph `H` with maximum independent
   set `I`, every pair of vertices `u, v : V` satisfies
   - `H.dist u v ≤ 2 * (Fintype.card V - I.card)` (valid for every independent set `I`), and
   - `H.dist u v ≤ 2 * I.card - 1` (using maximality of `I` on alternating shortest-path layers).
3. **Walk-slide reduction and non-cut vertices**: sliding a token along a walk `p : H.Walk u v` in
   `p.length` adjacent swaps (`PaperLib.SimpleGraph.Walk.walkSlideSeq`), existence of a non-cut
   vertex on every finite connected graph with at least `2` vertices
   (`PaperLib.SimpleGraph.Connected.exists_noncut_vertex`), and vertex-deletion reduction for
   `tokenSwapDist`.
4. **Maximum independent set upper bound**
   (`PaperLib.SimpleGraph.Connected.tokenSwapDist_le_of_isMaxIndepSet`): for every finite connected
   graph `H` on $n = |V|$ vertices, maximum independent set $I \subseteq V$, and permutation
   $\sigma \in \mathrm{Perm}(V)$,
   \[
     \mathrm{tokenSwapDist}_H(\sigma) \le (|V| - |I|)(2|I| - 1)
     \le \binom{|V|}{2} - \binom{2|I| - |V|}{2} \le \binom{|V|}{2},
   \]
   together with the complete-graph specialization $\mathrm{tokenSwapDist}_{K_n}(\sigma) \le n - 1$
   and sharpness witnesses on $P_3$, $K_3$, and the star graph $K_{1, 4}$.

## Main definitions

- `PaperLib.SimpleGraph.IsMaxIndepSet`: predicate asserting that a finite vertex subset is an
  independent set of maximum cardinality.
- `PaperLib.SimpleGraph.Walk.walkSlideSeq`: sequence of adjacent transpositions sliding a token
  along a walk.

## Main results

- `PaperLib.SimpleGraph.isMaxIndepSet_def`, `PaperLib.SimpleGraph.isMaxIndepSet_iff`,
  `PaperLib.SimpleGraph.exists_isMaxIndepSet`: maximum independent set API and existence.
- `PaperLib.SimpleGraph.IsIndepSet.dist_le_two_mul_card_compl`,
  `PaperLib.SimpleGraph.IsMaxIndepSet.dist_le_two_mul_card_sub_one`,
  `PaperLib.SimpleGraph.IsMaxIndepSet.dist_le_min`: shortest-path distance bounds via independent
  sets.
- `PaperLib.SimpleGraph.Connected.exists_noncut_vertex`,
  `PaperLib.SimpleGraph.Connected.tokenSwapDist_le_dist_add_induce_ne`: walk-slide and
  vertex-deletion reduction.
- `PaperLib.SimpleGraph.Connected.tokenSwapDist_le_of_isMaxIndepSet`,
  `PaperLib.SimpleGraph.Connected.tokenSwapDist_le_choose_sub_of_isMaxIndepSet`,
  `PaperLib.SimpleGraph.Connected.tokenSwapDist_le_choose`,
  `PaperLib.SimpleGraph.tokenSwapDist_top_le`: main upper bounds on `tokenSwapDist`.
- `PaperLib.SimpleGraph.isMaxIndepSet_pathGraph_three`,
  `PaperLib.SimpleGraph.isMaxIndepSet_top_three`: sharpness witnesses on $P_3$ and $K_3$.

## References

- É. Bonnet, T. Miltzow, and P. Rzążewski, *Complexity of Token Swapping and Its Variants*,
  Algorithmica **80**(9) (2018), 2656–2682, DOI: `10.1007/s00453-017-0387-0`.
- J. Kawahara, T. Saitoh, and R. Yoshinaka, *The Time Complexity of the Token Swapping Problem and
  Its Parallel Variants*, in: WALCOM 2017, LNCS **10167**, Springer, 2017, pp. 448–459,
  DOI: `10.1007/978-3-319-53925-6_35`.
- B. Bollobás, *Modern Graph Theory*, Springer, 1998, DOI: `10.1007/978-1-4612-0619-4`.
- S. Jukna, *Extremal Combinatorics*, Springer, 2011, DOI: `10.1007/978-3-642-17364-6`.
- B. E. Sagan, *The Symmetric Group*, 2nd ed., Springer, 2001, DOI: `10.1007/978-1-4757-6804-6`.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section MaxIndepSetAPI

variable {V : Type*}

/-- A finite vertex subset `I : Finset V` is a *maximum independent set* of `H` if `I` is an
independent set in `H` and no independent set in `H` has strictly larger cardinality. -/
def IsMaxIndepSet (H : SimpleGraph V) (I : Finset V) : Prop :=
  H.IsIndepSet (I : Set V) ∧ ∀ J : Finset V, H.IsIndepSet (J : Set V) → J.card ≤ I.card

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsMaxIndepSet`. -/
theorem isMaxIndepSet_def (H : SimpleGraph V) (I : Finset V) :
    IsMaxIndepSet H I =
      (H.IsIndepSet (I : Set V) ∧ ∀ J : Finset V, H.IsIndepSet (J : Set V) → J.card ≤ I.card) := by
  rfl

/-- Characterization of `PaperLib.SimpleGraph.IsMaxIndepSet`. -/
@[grind =]
theorem isMaxIndepSet_iff {H : SimpleGraph V} {I : Finset V} :
    IsMaxIndepSet H I ↔
      H.IsIndepSet (I : Set V) ∧ ∀ J : Finset V, H.IsIndepSet (J : Set V) → J.card ≤ I.card :=
  Iff.rfl

/-- Extract the underlying independent-set property from `PaperLib.SimpleGraph.IsMaxIndepSet`. -/
theorem IsMaxIndepSet.isIndepSet {H : SimpleGraph V} {I : Finset V} (h : IsMaxIndepSet H I) :
    H.IsIndepSet (I : Set V) :=
  h.1

/-- Every independent set `J` has cardinality at most `I.card` when `I` is maximum. -/
theorem IsMaxIndepSet.card_le {H : SimpleGraph V} {I : Finset V} (h : IsMaxIndepSet H I)
    {J : Finset V} (hJ : H.IsIndepSet (J : Set V)) : J.card ≤ I.card :=
  h.2 J hJ

/-- Every finite simple graph admits at least one maximum independent set. -/
theorem exists_isMaxIndepSet [Finite V] (H : SimpleGraph V) :
    ∃ I : Finset V, IsMaxIndepSet H I := by
  classical
  let _ := Fintype.ofFinite V
  let indepSets : Finset (Finset V) :=
    Finset.univ.filter fun J : Finset V ↦ H.IsIndepSet (J : Set V)
  have hne : indepSets.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ ∅, by simp⟩⟩
  obtain ⟨I, hImem, hImax⟩ := Finset.exists_max_image indepSets Finset.card hne
  refine ⟨I, (Finset.mem_filter.mp hImem).2, fun J hJ ↦ ?_⟩
  exact hImax J (Finset.mem_filter.mpr ⟨Finset.mem_univ J, hJ⟩)

/-- Any maximum independent set on a nonempty vertex type has at least one element. -/
theorem IsMaxIndepSet.one_le_card [Nonempty V] {H : SimpleGraph V} {I : Finset V}
    (hI : IsMaxIndepSet H I) : 1 ≤ I.card := by
  obtain ⟨v⟩ := ‹Nonempty V›
  simpa using hI.card_le (J := {v}) (by simp)

end MaxIndepSetAPI

section IndepSetDiameter

variable {V : Type*}

private lemma dist_getVert_le {H : SimpleGraph V} {u v : V} (p : H.Walk u v) (k : ℕ) :
    H.dist u (p.getVert k) ≤ k := by
  induction p generalizing k with
  | nil => simp
  | @cons a b c hadj q ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [Walk.getVert_cons_succ]
      have htri := hadj.reachable.dist_triangle_left (q.getVert k)
      rw [dist_eq_one_iff_adj.mpr hadj] at htri
      have ihk := ih k
      omega

private lemma dist_getVert_right_le {H : SimpleGraph V} {u v : V} (p : H.Walk u v) (k : ℕ) :
    H.dist (p.getVert k) v ≤ p.length - k := by
  induction p generalizing k with
  | nil => simp
  | @cons a b c hadj q ih =>
    cases k with
    | zero =>
      simpa using dist_le (Walk.cons hadj q)
    | succ k =>
      rw [Walk.getVert_cons_succ, Walk.length_cons]
      have ihk := ih k
      omega

private lemma dist_getVert_eq_of_length_eq_dist {H : SimpleGraph V} {u v : V}
    (p : H.Walk u v) (hp : p.length = H.dist u v) {k : ℕ} (hk : k ≤ p.length) :
    H.dist u (p.getVert k) = k := by
  classical
  have hreach1 : H.Reachable u (p.getVert k) :=
    ⟨p.takeUntil (p.getVert k) (p.getVert_mem_support k)⟩
  have htri : H.dist u v ≤ H.dist u (p.getVert k) + H.dist (p.getVert k) v :=
    hreach1.dist_triangle_left v
  have h1 := dist_getVert_le p k
  have h2 := dist_getVert_right_le p k
  omega

/-- For any independent set `I` of a finite connected graph `H`, the shortest-path distance
between any two vertices is at most `2 * (Fintype.card V - I.card)`. -/
theorem IsIndepSet.dist_le_two_mul_card_compl [Fintype V]
    {H : SimpleGraph V} (hH : H.Connected) {I : Finset V} (hI : H.IsIndepSet (I : Set V))
    (u v : V) : H.dist u v ≤ 2 * (Fintype.card V - I.card) := by
  classical
  obtain ⟨p, hp⟩ := hH.exists_walk_length_eq_dist u v
  set d := H.dist u v
  set m := (d + 1) / 2
  let g : ℕ → V := fun r ↦
    if p.getVert (2 * r) ∈ I then p.getVert (2 * r + 1) else p.getVert (2 * r)
  have hg_dist : ∀ r < m, H.dist u (g r) = 2 * r ∨ H.dist u (g r) = 2 * r + 1 := by
    intro r hr
    have h2r : 2 * r ≤ p.length := by omega
    have h2r1 : 2 * r + 1 ≤ p.length := by omega
    dsimp only [g]
    split_ifs
    · exact Or.inr (dist_getVert_eq_of_length_eq_dist p hp h2r1)
    · exact Or.inl (dist_getVert_eq_of_length_eq_dist p hp h2r)
  have hg_not_mem : ∀ r < m, g r ∉ I := by
    intro r hr
    have h2r : 2 * r < p.length := by omega
    have hadj : H.Adj (p.getVert (2 * r)) (p.getVert (2 * r + 1)) := p.adj_getVert_succ h2r
    dsimp only [g]
    split_ifs with hmem
    · intro hmem1
      exact hI hmem hmem1 hadj.ne hadj
    · exact hmem
  have hg_inj : Set.InjOn g (Finset.range m) := by
    intro r₁ hr₁ r₂ hr₂ heq
    rw [Finset.mem_coe, Finset.mem_range] at hr₁ hr₂
    rcases hg_dist r₁ hr₁ with h1 | h1 <;> rcases hg_dist r₂ hr₂ with h2 | h2 <;>
      rw [heq] at h1 <;> omega
  let K : Finset V := (Finset.range m).image g
  have hK_sub : K ⊆ Finset.univ \ I := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hg_not_mem r (Finset.mem_range.mp hr)⟩
  have hK_card : K.card = m := by
    rw [Finset.card_image_of_injOn hg_inj, Finset.card_range]
  have hm_le : m ≤ Fintype.card V - I.card := by
    calc
      m = K.card := hK_card.symm
      _ ≤ (Finset.univ \ I).card := Finset.card_le_card hK_sub
      _ = Fintype.card V - I.card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  omega

/-- For any maximum independent set `I` of a connected graph `H`, the shortest-path distance
between any two vertices is at most `2 * I.card - 1`. -/
theorem IsMaxIndepSet.dist_le_two_mul_card_sub_one
    {H : SimpleGraph V} (hH : H.Connected) {I : Finset V} (hI : IsMaxIndepSet H I)
    (u v : V) : H.dist u v ≤ 2 * I.card - 1 := by
  classical
  obtain ⟨p, hp⟩ := hH.exists_walk_length_eq_dist u v
  set d := H.dist u v
  let f : ℕ → V := fun r ↦ p.getVert (2 * r)
  have hf_dist : ∀ r < d / 2 + 1, H.dist u (f r) = 2 * r := by
    intro r hr
    have h2r : 2 * r ≤ p.length := by omega
    exact dist_getVert_eq_of_length_eq_dist p hp h2r
  have hf_inj : Set.InjOn f (Finset.range (d / 2 + 1)) := by
    intro r₁ hr₁ r₂ hr₂ heq
    rw [Finset.mem_coe, Finset.mem_range] at hr₁ hr₂
    have h1 := hf_dist r₁ hr₁
    have h2 := hf_dist r₂ hr₂
    rw [heq] at h1
    omega
  let J : Finset V := (Finset.range (d / 2 + 1)).image f
  have hJ_indep : H.IsIndepSet (J : Set V) := by
    intro x hx y hy hxy hadj
    rw [Finset.coe_image, Finset.coe_range, Set.mem_image] at hx hy
    obtain ⟨r₁, hr₁, rfl⟩ := hx
    obtain ⟨r₂, hr₂, rfl⟩ := hy
    have hr12 : r₁ ≠ r₂ := fun h ↦ hxy (congrArg f h)
    have h1 := hf_dist r₁ hr₁
    have h2 := hf_dist r₂ hr₂
    have htri12 : H.dist u (f r₂) ≤ H.dist u (f r₁) + 1 := by
      have htri := hadj.symm.reachable.dist_triangle_left u
      have h12 : H.dist (f r₁) u = H.dist u (f r₁) := dist_comm
      have h21 : H.dist (f r₂) u = H.dist u (f r₂) := dist_comm
      rw [dist_eq_one_iff_adj.mpr hadj.symm, h12, h21, add_comm] at htri
      exact htri
    have htri21 : H.dist u (f r₁) ≤ H.dist u (f r₂) + 1 := by
      have htri := hadj.reachable.dist_triangle_left u
      have h12 : H.dist (f r₁) u = H.dist u (f r₁) := dist_comm
      have h21 : H.dist (f r₂) u = H.dist u (f r₂) := dist_comm
      rw [dist_eq_one_iff_adj.mpr hadj, h12, h21, add_comm] at htri
      exact htri
    omega
  have hJ_card : J.card = d / 2 + 1 := by
    rw [Finset.card_image_of_injOn hf_inj, Finset.card_range]
  have hle : d / 2 + 1 ≤ I.card := by
    rw [← hJ_card]
    exact hI.card_le hJ_indep
  omega

/-- Combined shortest-path diameter bound for a maximum independent set `I`:
`H.dist u v ≤ min (2 * I.card - 1) (2 * (Fintype.card V - I.card))`. -/
theorem IsMaxIndepSet.dist_le_min [Fintype V]
    {H : SimpleGraph V} (hH : H.Connected) {I : Finset V} (hI : IsMaxIndepSet H I)
    (u v : V) : H.dist u v ≤ min (2 * I.card - 1) (2 * (Fintype.card V - I.card)) :=
  le_min (hI.dist_le_two_mul_card_sub_one hH u v)
    (IsIndepSet.dist_le_two_mul_card_compl hH hI.isIndepSet u v)

end IndepSetDiameter

section WalkSlideAndNoncut

variable {V : Type*}

/-- Sequence of adjacent transpositions sliding the token at `u` along the walk `p : H.Walk u v`
to vertex `v` in `p.length` swaps. -/
def Walk.walkSlideSeq [DecidableEq V] {H : SimpleGraph V} {u v : V} :
    H.Walk u v → List (Equiv.Perm V)
  | .nil => []
  | .cons (u := a) (v := b) _ q => Equiv.swap a b :: Walk.walkSlideSeq q

/-- `Walk.walkSlideSeq` has length equal to `p.length`. -/
@[simp]
theorem Walk.walkSlideSeq_length [DecidableEq V] {H : SimpleGraph V} {u v : V}
    (p : H.Walk u v) : (Walk.walkSlideSeq p).length = p.length := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [Walk.walkSlideSeq, ih]

/-- Every permutation in `Walk.walkSlideSeq p` is an adjacent swap of `H`. -/
theorem Walk.forall_isAdjSwap_walkSlideSeq [DecidableEq V] {H : SimpleGraph V} {u v : V}
    (p : H.Walk u v) : ∀ τ ∈ Walk.walkSlideSeq p, IsAdjSwap H τ := by
  induction p with
  | nil =>
    intro τ hτ
    exact absurd hτ List.not_mem_nil
  | @cons a b _ hadj q ih =>
    intro τ hτ
    rcases List.mem_cons.mp hτ with rfl | hτ
    · exact isAdjSwap_swap hadj
    · exact ih τ hτ

/-- Applying `Walk.walkSlideSeq p` moves the token starting at `u` to `v`. -/
@[simp]
theorem Walk.applySwapSeq_walkSlideSeq_apply [DecidableEq V] {H : SimpleGraph V} {u v : V}
    (p : H.Walk u v) : applySwapSeq (Walk.walkSlideSeq p) u = v := by
  induction p with
  | nil => simp [Walk.walkSlideSeq]
  | @cons a b _ _ q ih =>
    rw [Walk.walkSlideSeq, applySwapSeq_cons_apply, Equiv.swap_apply_left, ih]

private lemma notMem_support_of_max_dist {H : SimpleGraph V} {r v w : V}
    (hv_max : ∀ z : V, H.dist r z ≤ H.dist r v) (hwv : w ≠ v)
    (p : H.Walk r w) (hp : p.length = H.dist r w) : v ∉ p.support := by
  classical
  intro hvmem
  have hlt : (p.takeUntil v hvmem).length < p.length :=
    p.length_takeUntil_lt_length hvmem hwv.symm
  have h1 : H.dist r v ≤ (p.takeUntil v hvmem).length := dist_le (p.takeUntil v hvmem)
  have hmax := hv_max w
  omega

/-- Every finite connected graph on at least `2` vertices possesses a non-cut vertex `v` whose
deletion `H.induce {w : V | w ≠ v}` remains connected. -/
theorem Connected.exists_noncut_vertex [Fintype V]
    {H : SimpleGraph V} (hH : H.Connected) (hcard : 2 ≤ Fintype.card V) :
    ∃ v : V, (H.induce {w : V | w ≠ v}).Connected := by
  classical
  obtain ⟨r⟩ := hH.nonempty
  let _ : Nonempty V := ⟨r⟩
  obtain ⟨v, _, hv_max⟩ := Finset.exists_max_image Finset.univ (H.dist r) Finset.univ_nonempty
  have hv_ne_r : v ≠ r := by
    have h1lt : 1 < Fintype.card V := by omega
    obtain ⟨w₀, hw₀_ne⟩ := Fintype.exists_ne_of_one_lt_card h1lt r
    have hpos : 0 < H.dist r w₀ := hH.pos_dist_of_ne hw₀_ne.symm
    have hle := hv_max w₀ (Finset.mem_univ w₀)
    rintro rfl
    simp only [dist_self] at hle
    omega
  refine ⟨v, ?_⟩
  let _ : Nonempty {w : V | w ≠ v} := ⟨⟨r, hv_ne_r.symm⟩⟩
  refine ⟨?_⟩
  have hreach_r : ∀ x : {w : V | w ≠ v},
      (H.induce {w : V | w ≠ v}).Reachable ⟨r, hv_ne_r.symm⟩ x := by
    rintro ⟨w, hw⟩
    obtain ⟨p, hp⟩ := hH.exists_walk_length_eq_dist r w
    have hvnot : v ∉ p.support :=
      notMem_support_of_max_dist (fun z ↦ hv_max z (Finset.mem_univ z)) hw p hp
    exact ⟨p.induce {z : V | z ≠ v} (fun _ hz hzv ↦ hvnot (hzv ▸ hz))⟩
  intro x y
  exact (hreach_r x).symm.trans (hreach_r y)

private lemma subtypePerm_ne_spec (τ : Equiv.Perm V) {v : V} (hτ : τ v = v) :
    ∀ x : V, τ x ≠ v ↔ x ≠ v := by
  intro x
  refine ⟨fun h hx ↦ h (hx ▸ hτ), fun h hx ↦ h (τ.injective (hx.trans hτ.symm))⟩

/-- Vertex-deletion step for token swapping: if `H - v` is connected, then any permutation
`σ : Equiv.Perm V` can be realized by first routing `σ⁻¹ v` to `v` in `H.dist (σ⁻¹ v) v` swaps
and then sorting the induced permutation on `H.induce {w : V | w ≠ v}`. -/
theorem Connected.tokenSwapDist_le_dist_add_induce_ne [Finite V] [DecidableEq V]
    {H : SimpleGraph V} (hH : H.Connected) (v : V)
    (hHv : (H.induce {w : V | w ≠ v}).Connected) (σ : Equiv.Perm V) :
    ∃ σ' : Equiv.Perm {w : V | w ≠ v},
      tokenSwapDist H σ ≤ H.dist (σ⁻¹ v) v + tokenSwapDist (H.induce {w : V | w ≠ v}) σ' := by
  set u := σ⁻¹ v
  obtain ⟨p, hp⟩ := hH.exists_walk_length_eq_dist u v
  set S₁ := Walk.walkSlideSeq p
  set π₁ := applySwapSeq S₁
  have hπ₁_u : π₁ u = v := Walk.applySwapSeq_walkSlideSeq_apply p
  set τ := σ * π₁⁻¹
  have hτ_v : τ v = v := by
    dsimp only [τ]
    rw [Equiv.Perm.mul_apply]
    have hinv : π₁⁻¹ v = u := π₁.symm_apply_eq.mpr hπ₁_u.symm
    rw [hinv]
    exact σ.apply_symm_apply v
  let σ' : Equiv.Perm {w : V | w ≠ v} := τ.subtypePerm (subtypePerm_ne_spec τ hτ_v)
  obtain ⟨S₂', hS₂'_valid, hlen₂⟩ := Connected.exists_isSwapSeq_length_eq hHv σ'
  obtain ⟨hS₂'_adj_sub, hS₂'_prod_eq⟩ := isSwapSeq_iff.mp hS₂'_valid
  let S₂ : List (Equiv.Perm V) := S₂'.map Equiv.Perm.ofSubtype
  have hS₂_adj : ∀ ρ ∈ S₂, IsAdjSwap H ρ := by
    intro ρ hρ
    obtain ⟨ρ', hρ', rfl⟩ := List.mem_map.mp hρ
    obtain ⟨x, y, hadj, rfl⟩ := isAdjSwap_iff.mp (hS₂'_adj_sub ρ' hρ')
    rw [Equiv.Perm.ofSubtype_swap_eq]
    exact isAdjSwap_swap hadj
  have hS₂_prod : applySwapSeq S₂ = τ := by
    have hmap : S₂.reverse = S₂'.reverse.map Equiv.Perm.ofSubtype := by
      simp [S₂]
    have hprod : applySwapSeq S₂ = Equiv.Perm.ofSubtype (applySwapSeq S₂') := by
      rw [applySwapSeq_def, hmap, List.prod_hom S₂'.reverse Equiv.Perm.ofSubtype,
        ← applySwapSeq_def]
    rw [hprod, hS₂'_prod_eq]
    refine Equiv.Perm.ofSubtype_subtypePerm (f := τ) (p := fun x ↦ x ≠ v)
      (subtypePerm_ne_spec τ hτ_v) fun x hx ↦ ?_
    rintro rfl
    exact hx hτ_v
  have hS_valid : IsSwapSeq H σ (S₁ ++ S₂) := by
    refine isSwapSeq_iff.mpr ⟨fun ρ hρ ↦ ?_, ?_⟩
    · rcases List.mem_append.mp hρ with h1 | h2
      · exact Walk.forall_isAdjSwap_walkSlideSeq p ρ h1
      · exact hS₂_adj ρ h2
    · rw [applySwapSeq_append, hS₂_prod]
      dsimp only [τ, π₁]
      rw [inv_mul_cancel_right]
  refine ⟨σ', ?_⟩
  calc
    tokenSwapDist H σ ≤ (S₁ ++ S₂).length := tokenSwapDist_le_length hS_valid
    _ = S₁.length + S₂.length := List.length_append
    _ = H.dist (σ⁻¹ v) v + tokenSwapDist (H.induce {w : V | w ≠ v}) σ' := by
      rw [Walk.walkSlideSeq_length p, hp, List.length_map, hlen₂]

end WalkSlideAndNoncut

section MainUpperBounds

variable {V : Type*}

private lemma subtype_indepSet_image [DecidableEq V] {H : SimpleGraph V} {v : V}
    {J : Finset {w : V | w ≠ v}}
    (hJ : (H.induce {w : V | w ≠ v}).IsIndepSet (J : Set {w : V | w ≠ v})) :
    H.IsIndepSet ((J.image Subtype.val : Finset V) : Set V) := by
  intro x hx y hy hxy hadj
  rw [Finset.coe_image, Set.mem_image] at hx hy
  obtain ⟨⟨x', hx'⟩, hxJ, rfl⟩ := hx
  obtain ⟨⟨y', hy'⟩, hyJ, rfl⟩ := hy
  have hne : (⟨x', hx'⟩ : {w : V | w ≠ v}) ≠ ⟨y', hy'⟩ := fun h ↦ hxy (congrArg Subtype.val h)
  exact hJ hxJ hyJ hne hadj

private lemma erase_subtype_indepSet [DecidableEq V] {H : SimpleGraph V} {v : V}
    {I : Finset V} (hI : H.IsIndepSet (I : Set V)) :
    (H.induce {w : V | w ≠ v}).IsIndepSet
      (((I.erase v).subtype fun w ↦ w ≠ v : Finset {w : V | w ≠ v}) : Set {w : V | w ≠ v}) := by
  rintro ⟨x, hx⟩ hxmem ⟨y, hy⟩ hymem hxy hadj
  rw [Finset.mem_coe, Finset.mem_subtype, Finset.mem_erase] at hxmem hymem
  exact hI hxmem.2 hymem.2 (fun h ↦ hxy (Subtype.ext h)) hadj

private theorem tokenSwapDist_le_of_isMaxIndepSet_aux :
    ∀ (n : ℕ) {V : Type*} [Fintype V] [DecidableEq V], Fintype.card V = n →
      ∀ {H : SimpleGraph V}, H.Connected → ∀ {I : Finset V}, IsMaxIndepSet H I →
      ∀ σ : Equiv.Perm V, tokenSwapDist H σ ≤ (Fintype.card V - I.card) * (2 * I.card - 1) := by
  intro n
  induction n with
  | zero =>
    intro V _ _ hcard H hH
    obtain ⟨v⟩ := hH.nonempty
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
    omega
  | succ m ih =>
    intro V _ _ hcard H hH I hI σ
    cases m with
    | zero =>
      have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      have hσ : σ = 1 := Subsingleton.elim σ 1
      rw [hσ, tokenSwapDist_one]
      exact Nat.zero_le _
    | succ k =>
      have hcard_ge2 : 2 ≤ Fintype.card V := by omega
      obtain ⟨v, hHv⟩ := Connected.exists_noncut_vertex hH hcard_ge2
      set V' := {w : V | w ≠ v}
      set H' := H.induce V'
      obtain ⟨σ', hstep⟩ := Connected.tokenSwapDist_le_dist_add_induce_ne hH v hHv σ
      have hV'_card : Fintype.card V' = k + 1 := by
        have hV'_eq : Fintype.card V' = Fintype.card {w : V // ¬ (w = v)} := rfl
        rw [hV'_eq, Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard]
        omega
      obtain ⟨I', hI'⟩ := exists_isMaxIndepSet H'
      have hih := ih hV'_card hHv hI' σ'
      have hI'_le_I : I'.card ≤ I.card := by
        have himg : (I'.image Subtype.val : Finset V).card = I'.card :=
          Finset.card_image_of_injective I' Subtype.val_injective
        rw [← himg]
        exact hI.card_le (subtype_indepSet_image hI'.isIndepSet)
      have hI_sub_le_I' : I.card - 1 ≤ I'.card := by
        let J : Finset V' := (I.erase v).subtype fun w ↦ w ≠ v
        have hJ_card : (I.erase v).card ≤ J.card := by
          have himg : (J.image Subtype.val : Finset V) = I.erase v := by
            ext w
            simp only [J, Finset.mem_image, Finset.mem_subtype, Finset.mem_erase]
            refine ⟨?_, fun h ↦ ⟨⟨w, h.1⟩, h, rfl⟩⟩
            rintro ⟨⟨x, hx⟩, hmem, rfl⟩
            exact hmem
          rw [← himg]
          exact Finset.card_image_le
        have hpred : I.card - 1 ≤ (I.erase v).card := Finset.pred_card_le_card_erase
        have hleJ : J.card ≤ I'.card := hI'.card_le (erase_subtype_indepSet hI.isIndepSet)
        omega
      let _ : Nonempty V := hH.nonempty
      let _ : Nonempty V' := hHv.nonempty
      have hI_pos : 1 ≤ I.card := hI.one_le_card
      have hI'_pos : 1 ≤ I'.card := hI'.one_le_card
      have hI_le_V : I.card ≤ Fintype.card V := I.card_le_univ
      have hI'_le_V' : I'.card ≤ Fintype.card V' := I'.card_le_univ
      have hdist_min := hI.dist_le_min hH (σ⁻¹ v) v
      have hdist_le_I : H.dist (σ⁻¹ v) v ≤ 2 * I.card - 1 :=
        hdist_min.trans (min_le_left _ _)
      have hdist_le_compl : H.dist (σ⁻¹ v) v ≤ 2 * (Fintype.card V - I.card) :=
        hdist_min.trans (min_le_right _ _)
      rcases (by omega : I'.card = I.card ∨ I'.card = I.card - 1) with hEq | hSub
      · have hih' : tokenSwapDist H' σ' ≤ (Fintype.card V' - I.card) * (2 * I.card - 1) := by
          simpa only [hEq] using hih
        have hle1 : H.dist (σ⁻¹ v) v + tokenSwapDist H' σ' ≤
            (2 * I.card - 1) + (Fintype.card V' - I.card) * (2 * I.card - 1) :=
          Nat.add_le_add hdist_le_I hih'
        have halg : (2 * I.card - 1) + (Fintype.card V' - I.card) * (2 * I.card - 1) =
            (Fintype.card V - I.card) * (2 * I.card - 1) := by
          have hsub_eq : Fintype.card V - I.card = 1 + (Fintype.card V' - I.card) := by omega
          rw [hsub_eq, Nat.add_mul, Nat.one_mul]
        exact hstep.trans (hle1.trans_eq halg)
      · have hI_ge2 : 2 ≤ I.card := by omega
        have hih' : tokenSwapDist H' σ' ≤
            (Fintype.card V' - (I.card - 1)) * (2 * (I.card - 1) - 1) := by
          simpa only [hSub] using hih
        have hle2 : H.dist (σ⁻¹ v) v + tokenSwapDist H' σ' ≤
            2 * (Fintype.card V - I.card) +
              (Fintype.card V' - (I.card - 1)) * (2 * (I.card - 1) - 1) :=
          Nat.add_le_add hdist_le_compl hih'
        have halg : 2 * (Fintype.card V - I.card) +
              (Fintype.card V' - (I.card - 1)) * (2 * (I.card - 1) - 1) =
            (Fintype.card V - I.card) * (2 * I.card - 1) := by
          have hsub_eq : Fintype.card V' - (I.card - 1) = Fintype.card V - I.card := by omega
          have hmul_eq : 2 * (I.card - 1) - 1 + 2 = 2 * I.card - 1 := by omega
          rw [hsub_eq, Nat.mul_comm (Fintype.card V - I.card), ← Nat.add_mul,
            Nat.add_comm 2, hmul_eq, Nat.mul_comm]
        exact hstep.trans (hle2.trans_eq halg)

/-- **Maximum Independent Set Upper Bound for Token Swapping**:
Let $H$ be a finite connected graph on $n = |V|$ vertices and let $I \subseteq V$ be a maximum
independent set of $H$. Then for every permutation $\sigma \in \mathrm{Perm}(V)$,
\[
  \mathrm{tokenSwapDist}_H(\sigma) \le (|V| - |I|)(2|I| - 1).
\] -/
theorem Connected.tokenSwapDist_le_of_isMaxIndepSet [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} (hH : H.Connected) {I : Finset V} (hI : IsMaxIndepSet H I)
    (σ : Equiv.Perm V) :
    tokenSwapDist H σ ≤ (Fintype.card V - I.card) * (2 * I.card - 1) :=
  tokenSwapDist_le_of_isMaxIndepSet_aux (Fintype.card V) rfl hH hI σ

private lemma mul_le_choose_two_sub_choose_two {n α : ℕ} (h1 : 1 ≤ α) (hα : α ≤ n) :
    (n - α) * (2 * α - 1) ≤ Nat.choose n 2 - Nat.choose (2 * α - n) 2 := by
  rw [Nat.choose_two_right, Nat.choose_two_right]
  have h2n : 2 * (n * (n - 1) / 2) = n * (n - 1) :=
    Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self n)
  by_cases h2α : n ≤ 2 * α
  · rcases eq_or_lt_of_le hα with rfl | hlt
    · simp
    · set k := 2 * α - n
      set m := n - k
      have hm1 : 1 ≤ m := by omega
      have hnk : n = m + k := by omega
      have h2k : 2 * (k * (k - 1) / 2) = k * (k - 1) :=
        Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self k)
      have hid1 : n * (n - 1) = m * (m + k - 1) + k * m + k * (k - 1) := by
        rcases Nat.eq_zero_or_pos k with hk0 | hkpos
        · simp [hk0, hnk]
        · calc
            n * (n - 1) = (m + k) * (m + k - 1) := by rw [hnk]
            _ = m * (m + k - 1) + k * (m + k - 1) := Nat.add_mul m k (m + k - 1)
            _ = m * (m + k - 1) + k * (m + (k - 1)) := by
              have heq : m + k - 1 = m + (k - 1) := by omega
              rw [heq]
            _ = m * (m + k - 1) + k * m + k * (k - 1) := by
              rw [Nat.mul_add, Nat.add_assoc]
      have hid2 : m * (m + k - 1) + k * m = m * (2 * α - 1) := by
        have hkm : k * m = m * k := Nat.mul_comm k m
        have hsum : m + k - 1 + k = 2 * α - 1 := by omega
        rw [hkm, ← Nat.mul_add, hsum]
      have hm2 : m = 2 * (n - α) := by omega
      have hmul_eq : 2 * ((n - α) * (2 * α - 1)) + k * (k - 1) = n * (n - 1) := by
        rw [← Nat.mul_assoc, ← hm2, ← hid2, ← hid1]
      omega
  · have hzero : 2 * α - n = 0 := by omega
    rw [hzero]
    simp only [Nat.zero_sub, mul_zero, Nat.zero_div, Nat.sub_zero]
    set u := 2 * α - 1
    obtain ⟨d', hd'⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : n - 2 * α ≠ 0)
    have h2α_eq : 2 * α = u + 1 := by omega
    have hn_eq : n = u + d' + 2 := by omega
    have hn1_eq : n - 1 = u + d' + 1 := by omega
    have hna2 : 2 * (n - α) = u + 2 * d' + 3 := by omega
    have hle2 : 2 * ((n - α) * u) ≤ n * (n - 1) := by
      rw [← Nat.mul_assoc, hna2, hn1_eq, hn_eq]
      have hL : (u + 2 * d' + 3) * u = u * u + 2 * (d' * u) + 3 * u := by
        rw [Nat.add_mul, Nat.add_mul, Nat.mul_comm (2 * d') u, mul_left_comm u 2 d',
          Nat.mul_comm u d']
      have hR : (u + d' + 2) * (u + d' + 1) =
          u * u + 2 * (d' * u) + 3 * u + d' * d' + 3 * d' + 2 := by
        simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.two_mul]
        have hud : d' * u = u * d' := Nat.mul_comm d' u
        omega
      omega
    omega

/-- **Binomial-Difference Independent Set Upper Bound**:
For any finite connected graph $H$ on $n = |V|$ vertices, maximum independent set $I \subseteq V$,
and permutation $\sigma \in \mathrm{Perm}(V)$,
\[
  \mathrm{tokenSwapDist}_H(\sigma) \le \binom{|V|}{2} - \binom{2|I| - |V|}{2}.
\] -/
theorem Connected.tokenSwapDist_le_choose_sub_of_isMaxIndepSet [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} (hH : H.Connected) {I : Finset V} (hI : IsMaxIndepSet H I)
    (σ : Equiv.Perm V) :
    tokenSwapDist H σ ≤
      Nat.choose (Fintype.card V) 2 - Nat.choose (2 * I.card - Fintype.card V) 2 := by
  let _ : Nonempty V := hH.nonempty
  exact (Connected.tokenSwapDist_le_of_isMaxIndepSet hH hI σ).trans
    (mul_le_choose_two_sub_choose_two hI.one_le_card I.card_le_univ)

/-- **General Connected-Graph Upper Bound (Yamanaka et al.)**:
On any finite connected graph $H$ on $n = |V|$ vertices, every permutation
$\sigma \in \mathrm{Perm}(V)$ can be realized in at most $\binom{|V|}{2}$ adjacent swaps. -/
theorem Connected.tokenSwapDist_le_choose [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} (hH : H.Connected) (σ : Equiv.Perm V) :
    tokenSwapDist H σ ≤ Nat.choose (Fintype.card V) 2 := by
  let _ : Nonempty V := hH.nonempty
  obtain ⟨I, hI⟩ := exists_isMaxIndepSet H
  exact (Connected.tokenSwapDist_le_choose_sub_of_isMaxIndepSet hH hI σ).trans (Nat.sub_le _ _)

/-- **Complete-Graph Upper Bound**:
On the complete graph $K_n$ (`⊤ : SimpleGraph V`), every permutation $\sigma \in \mathrm{Perm}(V)$
has token swapping distance at most $|V| - 1$. -/
theorem tokenSwapDist_top_le [Fintype V] [DecidableEq V] (σ : Equiv.Perm V) :
    tokenSwapDist (⊤ : SimpleGraph V) σ ≤ Fintype.card V - 1 := by
  by_cases hne : Nonempty V
  · let _ : Nonempty V := hne
    obtain ⟨v₀⟩ := hne
    have hI : IsMaxIndepSet (⊤ : SimpleGraph V) {v₀} := by
      refine ⟨by simp, fun J hJ ↦ ?_⟩
      by_contra hlt
      have h1lt : 1 < J.card := by
        have hsing : ({v₀} : Finset V).card = 1 := Finset.card_singleton v₀
        omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h1lt
      exact hJ ha hb hab (by simp [hab])
    have hbound := Connected.tokenSwapDist_le_of_isMaxIndepSet (connected_top (V := V)) hI σ
    simpa using hbound
  · have hzero : Fintype.card V = 0 := Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hne)
    have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hσ : σ = 1 := Subsingleton.elim σ 1
    rw [hσ, tokenSwapDist_one, hzero]

end MainUpperBounds

section SharpnessWitnesses

/-- Sharpness witness on $P_3$ (`pathGraph 3`): $I = \{0, 2\}$ is a maximum independent set of
cardinality $2$, and the upper bound $(3 - 2)(2 \cdot 2 - 1) = 3$ equals
`tokenSwapDist (pathGraph 3) (Equiv.swap 0 2)`. -/
theorem isMaxIndepSet_pathGraph_three :
    IsMaxIndepSet (pathGraph 3) ({0, 2} : Finset (Fin 3)) ∧
      (3 - ({0, 2} : Finset (Fin 3)).card) * (2 * ({0, 2} : Finset (Fin 3)).card - 1) =
        tokenSwapDist (pathGraph 3) (Equiv.swap (0 : Fin 3) 2) := by
  have hI : IsMaxIndepSet (pathGraph 3) ({0, 2} : Finset (Fin 3)) := by
    refine ⟨?_, fun J hJ ↦ ?_⟩
    · intro x hx y hy hxy hadj
      fin_cases x <;> fin_cases y <;> simp_all [pathGraph_adj]
    · by_contra hlt
      have hcard : ({0, 2} : Finset (Fin 3)).card = 2 := by decide
      have hJ3 : J.card = 3 := by
        have hle : J.card ≤ 3 := by simpa using J.card_le_univ
        omega
      have hJuniv : J = Finset.univ := Finset.eq_univ_of_card J (by simpa using hJ3)
      have h0 : (0 : Fin 3) ∈ J := hJuniv ▸ Finset.mem_univ 0
      have h1 : (1 : Fin 3) ∈ J := hJuniv ▸ Finset.mem_univ 1
      exact hJ h0 h1 (by decide) (by decide)
  refine ⟨hI, ?_⟩
  rw [tokenSwapDist_pathGraph_three_swap]
  decide

/-- Sharpness witness on $K_3$ (`⊤ : SimpleGraph (Fin 3)`): $I = \{0\}$ is a maximum independent
set of cardinality $1$, and the upper bound $(3 - 1)(2 \cdot 1 - 1) = 2$ equals
`tokenSwapDist (⊤ : SimpleGraph (Fin 3)) (finRotate 3)`. -/
theorem isMaxIndepSet_top_three :
    IsMaxIndepSet (⊤ : SimpleGraph (Fin 3)) ({0} : Finset (Fin 3)) ∧
      (3 - ({0} : Finset (Fin 3)).card) * (2 * ({0} : Finset (Fin 3)).card - 1) =
        tokenSwapDist (⊤ : SimpleGraph (Fin 3)) (finRotate 3) := by
  have hI : IsMaxIndepSet (⊤ : SimpleGraph (Fin 3)) ({0} : Finset (Fin 3)) := by
    refine ⟨by simp, fun J hJ ↦ ?_⟩
    by_contra hlt
    have h1lt : 1 < J.card := by
      have : ({0} : Finset (Fin 3)).card = 1 := by decide
      omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h1lt
    exact hJ ha hb hab (by simp [hab])
  refine ⟨hI, ?_⟩
  rw [tokenSwapDist_top_three_finRotate]
  decide

/-- Strict-improvement witness on the $5$-vertex star graph $K_{1, 4}$: the leaf set
$I = \{1, 2, 3, 4\}$ is a maximum independent set of cardinality $4$, yielding the upper bound
$(5 - 4)(2 \cdot 4 - 1) = 7 < 10 = \binom{5}{2}$. -/
private theorem starGraph_five_maxIndepSet_witness :
    let K14 : SimpleGraph (Fin 5) := SimpleGraph.fromRel (fun u v ↦ u = 0 ∧ v ≠ 0)
    let I : Finset (Fin 5) := {1, 2, 3, 4}
    K14.Connected ∧
      IsMaxIndepSet K14 I ∧
      (∀ σ : Equiv.Perm (Fin 5), tokenSwapDist K14 σ ≤ 7) ∧
      7 < Nat.choose 5 2 := by
  intro K14 I
  have hadj0 : ∀ v : Fin 5, v ≠ 0 → K14.Adj 0 v := by
    intro v hv
    simp [K14, hv, hv.symm]
  have hconn : K14.Connected := by
    let _ : Nonempty (Fin 5) := ⟨0⟩
    refine ⟨?_⟩
    intro x y
    have hx : K14.Reachable 0 x := by
      rcases eq_or_ne x 0 with rfl | hx0
      · exact Reachable.refl 0
      · exact (hadj0 x hx0).reachable
    have hy : K14.Reachable 0 y := by
      rcases eq_or_ne y 0 with rfl | hy0
      · exact Reachable.refl 0
      · exact (hadj0 y hy0).reachable
    exact hx.symm.trans hy
  have hI : IsMaxIndepSet K14 I := by
    refine ⟨?_, fun J hJ ↦ ?_⟩
    · intro x hx y hy hxy hadj
      fin_cases x <;> fin_cases y <;> simp_all [K14, I]
    · by_cases h0 : (0 : Fin 5) ∈ J
      · have hsub : J ⊆ {0} := by
          intro x hx
          by_contra hx0
          rw [Finset.mem_singleton] at hx0
          exact hJ h0 hx (Ne.symm hx0) (hadj0 x hx0)
        have hle : J.card ≤ 1 := (Finset.card_le_card hsub).trans (by decide)
        have hI4 : I.card = 4 := by decide
        omega
      · have hsub : J ⊆ I := by
          intro x hx
          fin_cases x
          · exact absurd hx h0
          · decide
          · decide
          · decide
          · decide
        exact Finset.card_le_card hsub
  refine ⟨hconn, hI, fun σ ↦ ?_, by decide⟩
  have hbound := Connected.tokenSwapDist_le_of_isMaxIndepSet hconn hI σ
  have hcard5 : Fintype.card (Fin 5) = 5 := by decide
  have hI4 : I.card = 4 := by decide
  rw [hcard5, hI4] at hbound
  omega

end SharpnessWitnesses

end PaperLib.SimpleGraph
