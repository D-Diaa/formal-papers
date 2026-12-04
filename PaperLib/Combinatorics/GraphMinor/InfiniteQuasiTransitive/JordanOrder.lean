module

public import PaperLib.Combinatorics.GraphMinor.InfiniteQuasiTransitive.MapBoundary
public import PaperLib.Combinatorics.GraphMinor.InfiniteEnds.CanonicalTree

/-!
# Jordan Separation and Cyclic Boundary Order on Planar Combinatorial Maps

This module builds the Jordan-curve separation and cyclic-order consequences of
`SimpleGraph.CombMap.jordan_cycle_partition` needed for the Robertson–Seymour–Thomassen
planarity induction:

1. **`SimpleGraph.CombMap.jordan_cycle_sep`**: any simple cycle `p` in a simple connected planar
   combinatorial map `M` induces a vertex separation `(A_out, B_in)` of `M.toSimpleGraph` with
   `A_out ∩ B_in = {v | v ∈ p.support}`, all vertices on `f_out` in `A_out`, and exact dart-side
   characterization.
2. **`SimpleGraph.CombMap.jordan_triangle_isFace`**: if a triangle `(x, y, z)` in `M` has empty
   strict interior relative to `f_out`, then it bounds an exact triangular face `(M.φ ^ 3) d₀ = d₀`
   distinct from `f_out`.
3. **`SimpleGraph.CombMap.jordan_sigma_side`**: for a simple cycle `p` through `x = M.src d_out`,
   tracks `M.faceOf ((M.σ ^ t) d_out) ∈ Inside` as `t` sweeps across the `σ`-orbit at `x`.
4. **`SimpleGraph.CombMap.jordan_triangle_encloses_between`**: if `d_a, d_s, d_b` appear in order
   `0 ≤ a < s < b < deg(x)` around `x = C[0]` and `M.tgt d_a` is adjacent to `M.tgt d_b`, then
   `M.tgt d_s` is separated from `C` by `{x, M.tgt d_a, M.tgt d_b}`.
5. **`SimpleGraph.CombMap.jordan_order_of_two_paths`**: two vertex-disjoint paths in `M - x` from
   `M.tgt d_a` and `M.tgt d_b` (`0 ≤ a < b < deg(x)`) to `C[i₁]` and `C[i₂]` (with interiors
   disjoint from `C`) satisfy `i₁ < i₂`.

## Main declarations

* `SimpleGraph.CombMap.jordan_cycle_sep`
* `SimpleGraph.CombMap.jordan_triangle_isFace`
* `SimpleGraph.CombMap.jordan_triangle_encloses_between`
* `SimpleGraph.CombMap.jordan_order_of_two_paths`
-/

@[expose] public section

namespace SimpleGraph

namespace CombMap

universe u v

/-- Helper: every vertex in a walk's support is incident to an edge or is its endpoint. -/
private lemma exists_edge_or_eq_end_of_mem_support {V : Type u} {G : SimpleGraph V} {u a v : V}
    (r : G.Walk u a) (hv : v ∈ r.support) : (∃ w, s(v, w) ∈ r.edges) ∨ v = a := by
  induction r with
  | nil => exact Or.inr (List.mem_singleton.mp hv)
  | @cons u w t huw r ih =>
    rcases List.mem_cons.mp hv with rfl | hr
    · exact Or.inl ⟨w, List.mem_cons_self⟩
    · rcases ih hr with ⟨w', hw'⟩ | rfl
      · exact Or.inl ⟨w', List.mem_cons_of_mem _ hw'⟩
      · exact Or.inr rfl

/-- Helper: every vertex on a cycle `p` is incident to an edge of `p`. -/
private lemma exists_edge_of_mem_support_of_isCycle {V : Type u} {G : SimpleGraph V} {a : V}
    {p : G.Walk a a} (hp : p.IsCycle) {v : V} (hv : v ∈ p.support) :
    ∃ w : V, s(v, w) ∈ p.edges := by
  have hne : p ≠ .nil := hp.ne_nil
  cases p with
  | nil => exact absurd rfl hne
  | @cons x y z hxy q =>
    rcases List.mem_cons.mp hv with rfl | hvq
    · exact ⟨y, List.mem_cons_self⟩
    · rcases exists_edge_or_eq_end_of_mem_support q hvq with ⟨w, hw⟩ | rfl
      · exact ⟨w, List.mem_cons_of_mem _ hw⟩
      · exact ⟨y, List.mem_cons_self⟩

/-- Helper: an edge of a walk has both endpoints in its support. -/
private lemma mem_support_of_mem_edges {V : Type u} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) {u w : V} (h : s(u, w) ∈ p.edges) : u ∈ p.support ∧ w ∈ p.support :=
  ⟨p.fst_mem_support_of_mem_edges h, p.snd_mem_support_of_mem_edges h⟩

variable {V : Type u} {D : Type v} [Fintype V] [Fintype D] [DecidableEq V] [DecidableEq D]

/-- Helper: any two adjacent vertices in a simple map have a unique dart from `u` to `w`. -/
lemma exists_dart_of_adj (M : CombMap V D) {u w : V} (h : M.toSimpleGraph.Adj u w) :
    ∃ d : D, M.src d = u ∧ M.tgt d = w := by
  rcases h with ⟨_, d, hs, ht⟩
  exact ⟨d, hs, ht⟩

/-! ### Section 1: Vertex Separation from `jordan_cycle_partition` -/

/-- **Jordan Cycle Vertex Separation**: given a simple cycle `p` in a simple connected planar
combinatorial map `M` with no isolated vertices and an outer face `f_out`, the unique face
partition `Inside` from `jordan_cycle_partition` yields a vertex separation `(A_out, B_in)` of
`M.toSimpleGraph` with `A_out ∩ B_in = {v | v ∈ p.support}`. -/
theorem jordan_cycle_sep (M : CombMap V D) (hconn : M.toSimpleGraph.Connected)
    (hP : M.IsPlanar) (hS : M.IsSimple) [Nonempty D]
    (hno : ∀ v : V, ∃ d : D, M.src d = v) (f_out : M.Face) {a : V}
    (p : M.toSimpleGraph.Walk a a) (hp : p.IsCycle) :
    ∃ Inside : Set M.Face,
      f_out ∉ Inside ∧
      (∀ d : D, (M.faceOf d ∈ Inside ↔ M.faceOf (M.α d) ∉ Inside) ↔
        s(M.src d, M.tgt d) ∈ p.edges) ∧
      (let A_out : Set V := {v | ∃ d : D, M.src d = v ∧ M.faceOf d ∉ Inside}
       let B_in : Set V := {v | ∃ d : D, M.src d = v ∧ M.faceOf d ∈ Inside}
       M.toSimpleGraph.IsSeparation A_out B_in ∧
       A_out ∩ B_in = {v | v ∈ p.support} ∧
       (∀ d : D, M.faceOf d = f_out → M.src d ∈ A_out)) := by
  obtain ⟨Inside, ⟨hfout, hcross⟩, _⟩ := M.jordan_cycle_partition hconn hP hS f_out p hp
  refine ⟨Inside, hfout, hcross, ?_, ?_, ?_⟩
  · -- `IsSeparation A_out B_in`
    refine ⟨?_, ?_⟩
    · ext v
      simp only [Set.mem_union, Set.mem_univ, iff_true]
      obtain ⟨d, hd⟩ := hno v
      by_cases h : M.faceOf d ∈ Inside
      · exact Or.inr ⟨d, hd, h⟩
      · exact Or.inl ⟨d, hd, h⟩
    · intro u hu v hv hadj
      obtain ⟨d, hsu, htv⟩ := M.exists_dart_of_adj hadj
      have hd_out : M.faceOf d ∉ Inside := fun h ↦ hu.2 ⟨d, hsu, h⟩
      have hα_in : M.faceOf (M.α d) ∈ Inside := by
        by_contra h
        exact hv.2 ⟨M.α d, by rw [M.src_α, htv], h⟩
      have hφ_src : M.src (M.φ (M.α d)) = u := by rw [M.src_φ, M.tgt_α, hsu]
      have hφ_in : M.faceOf (M.φ (M.α d)) ∈ Inside := by rw [M.faceOf_φ]; exact hα_in
      exact hu.2 ⟨M.φ (M.α d), hφ_src, hφ_in⟩
  · -- `A_out ∩ B_in = {v | v ∈ p.support}`
    ext v
    constructor
    · rintro ⟨⟨d₁, hs₁, h₁⟩, ⟨d₂, hs₂, h₂⟩⟩
      by_contra hnv
      have hstep : ∀ d : D, M.src d = v →
          (M.faceOf (M.σ d) ∈ Inside ↔ M.faceOf d ∈ Inside) := fun d hsd ↦ by
        have hne : s(M.src d, M.tgt d) ∉ p.edges := fun he ↦
          hnv (hsd ▸ (mem_support_of_mem_edges p he).1)
        have hsame : M.faceOf d ∈ Inside ↔ M.faceOf (M.α d) ∈ Inside := by
          have hc := (hcross d).not.mpr hne
          tauto
        rw [show M.faceOf (M.σ d) = M.faceOf (M.α d) by
          rw [← M.faceOf_φ (M.α d), M.φ_apply, M.α_invol]]
        exact hsame.symm
      obtain ⟨n, hn⟩ := M.σ_trans d₁ d₂ (hs₁.trans hs₂.symm)
      have hinv : ∀ k : ℕ, M.faceOf ((M.σ ^ k) d₁) ∈ Inside ↔ M.faceOf d₁ ∈ Inside := fun k ↦ by
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [pow_succ', Equiv.Perm.mul_apply, hstep _ (by rw [M.src_σ_pow, hs₁]), ih]
      exact h₁ ((hinv n).mp (hn ▸ h₂))
    · intro hv
      obtain ⟨w, he⟩ := exists_edge_of_mem_support_of_isCycle hp hv
      have hadj : M.toSimpleGraph.Adj v w := p.adj_of_mem_edges he
      obtain ⟨d, hsd, htd⟩ := M.exists_dart_of_adj hadj
      have hflip : M.faceOf d ∈ Inside ↔ M.faceOf (M.α d) ∉ Inside :=
        (hcross d).mpr (by rw [hsd, htd]; exact he)
      have hφ_src : M.src (M.φ (M.α d)) = v := by rw [M.src_φ, M.tgt_α, hsd]
      have hφ_face : M.faceOf (M.φ (M.α d)) = M.faceOf (M.α d) := M.faceOf_φ (M.α d)
      by_cases hd : M.faceOf d ∈ Inside
      · exact ⟨⟨M.φ (M.α d), hφ_src, by rw [hφ_face]; exact hflip.mp hd⟩, ⟨d, hsd, hd⟩⟩
      · have hα : M.faceOf (M.α d) ∈ Inside := by tauto
        exact ⟨⟨d, hsd, hd⟩, ⟨M.φ (M.α d), hφ_src, by rw [hφ_face]; exact hα⟩⟩
  · intro d hd
    exact ⟨d, rfl, by rw [hd]; exact hfout⟩

/-! ### Section 2: Empty-Interior Triangle Bounds an Exact Triangular Face -/

/-- If a triangle `(x, y, z)` in a simple connected planar combinatorial map `M` has no vertices
strictly inside it relative to `f_out`, then it bounds an exact triangular face
`(M.φ ^ 3) d₀ = d₀` distinct from `f_out` with `M.src d₀ = x` and
`{M.tgt d₀, M.tgt (M.φ d₀)} = {y, z}`. -/
theorem jordan_triangle_isFace (M : CombMap V D) (hconn : M.toSimpleGraph.Connected)
    (hP : M.IsPlanar) (hS : M.IsSimple) [Nonempty D]
    (hno : ∀ v : V, ∃ d : D, M.src d = v) (f_out : M.Face)
    {x y z : V} (hxy : M.toSimpleGraph.Adj x y) (hyz : M.toSimpleGraph.Adj y z)
    (hzx : M.toSimpleGraph.Adj z x)
    (hempty : ∀ A B : Set V, M.toSimpleGraph.IsSeparation A B →
      (∀ d : D, M.faceOf d = f_out → M.src d ∈ A) →
      A ∩ B = {x, y, z} → B \ A = ∅) :
    ∃ d₀ : D, (M.φ ^ 3) d₀ = d₀ ∧ M.faceOf d₀ ≠ f_out ∧
      M.src d₀ = x ∧
      ((M.tgt d₀ = y ∧ M.tgt (M.φ d₀) = z) ∨ (M.tgt d₀ = z ∧ M.tgt (M.φ d₀) = y)) := by
  have hne_xy : x ≠ y := hxy.ne
  have hne_yz : y ≠ z := hyz.ne
  have hne_zx : z ≠ x := hzx.ne
  let p : M.toSimpleGraph.Walk x x := .cons hxy (.cons hyz (.cons hzx .nil))
  have hp_supp : p.support = [x, y, z, x] := rfl
  have hp_edges : p.edges = [s(x, y), s(y, z), s(z, x)] := rfl
  have hp_cyc : p.IsCycle := by
    refine ⟨⟨?_, by simp [p]⟩, ?_⟩
    · simp [Walk.isTrail_def, hp_edges, hne_xy, hne_yz, hne_zx, hne_xy.symm, hne_zx.symm]
    · simp only [hp_supp, List.tail_cons, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, List.nodup_nil, and_true]
      exact ⟨fun h ↦ h.elim hne_yz (fun h' ↦ hne_xy h'.symm), hne_zx, id⟩
  obtain ⟨Inside, hfout, hcross, hsep, hinter, hfoutA⟩ :=
    M.jordan_cycle_sep hconn hP hS hno f_out p hp_cyc
  have hinter_eq : {v | ∃ d : D, M.src d = v ∧ M.faceOf d ∉ Inside} ∩
      {v | ∃ d : D, M.src d = v ∧ M.faceOf d ∈ Inside} = {x, y, z} := by
    rw [hinter]; ext v; simp [hp_supp, or_comm, or_left_comm]
  have hBA_empty := hempty _ _ hsep hfoutA hinter_eq
  have hBin_sub : ∀ d : D, M.faceOf d ∈ Inside → M.src d = x ∨ M.src d = y ∨ M.src d = z := by
    intro d hd
    have hmem : M.src d ∈ {v | ∃ e : D, M.src e = v ∧ M.faceOf e ∈ Inside} := ⟨d, rfl, hd⟩
    have hA : M.src d ∈ {v | ∃ e : D, M.src e = v ∧ M.faceOf e ∉ Inside} := by
      by_contra hna
      have : M.src d ∈ ({v | ∃ e : D, M.src e = v ∧ M.faceOf e ∈ Inside} \
          {v | ∃ e : D, M.src e = v ∧ M.faceOf e ∉ Inside}) := ⟨hmem, hna⟩
      rw [hBA_empty] at this; exact this
    have hAB : M.src d ∈ ({x, y, z} : Set V) := hinter_eq ▸ ⟨hA, hmem⟩
    simpa using hAB
  have hcross_in : ∀ d : D, M.faceOf d ∈ Inside → M.faceOf (M.α d) ∉ Inside := fun d hd ↦ by
    have hs : M.src d = x ∨ M.src d = y ∨ M.src d = z := hBin_sub d hd
    have ht : M.tgt d = x ∨ M.tgt d = y ∨ M.tgt d = z := by
      rw [← M.src_φ]; exact hBin_sub (M.φ d) (by rw [M.faceOf_φ]; exact hd)
    have hne : M.src d ≠ M.tgt d := hS.1 d
    have he : s(M.src d, M.tgt d) ∈ p.edges := by
      rw [hp_edges]
      rcases hs with h1 | h1 | h1 <;> rcases ht with h2 | h2 | h2 <;>
        simp [h1, h2, Sym2.eq_swap] at hne ⊢
    exact ((hcross d).mpr he).mp hd
  obtain ⟨d_xy, hs_xy, ht_xy⟩ := M.exists_dart_of_adj hxy
  have hxy_edge : s(M.src d_xy, M.tgt d_xy) ∈ p.edges := by
    rw [hs_xy, ht_xy, hp_edges]; exact List.mem_cons_self
  have hflip_xy : M.faceOf d_xy ∈ Inside ↔ M.faceOf (M.α d_xy) ∉ Inside :=
    (hcross d_xy).mpr hxy_edge
  have hex_d0 : ∃ d₀ : D, M.faceOf d₀ ∈ Inside ∧ M.src d₀ = x := by
    by_cases h : M.faceOf d_xy ∈ Inside
    · exact ⟨d_xy, h, hs_xy⟩
    · have hα : M.faceOf (M.α d_xy) ∈ Inside := by tauto
      exact ⟨M.φ (M.α d_xy), by rw [M.faceOf_φ]; exact hα, by rw [M.src_φ, M.tgt_α, hs_xy]⟩
  obtain ⟨d₀, hd₀_in, hs₀⟩ := hex_d0
  let d₁ := M.φ d₀
  let d₂ := M.φ d₁
  let d₃ := M.φ d₂
  have hd₁_in : M.faceOf d₁ ∈ Inside := by rw [M.faceOf_φ]; exact hd₀_in
  have hd₂_in : M.faceOf d₂ ∈ Inside := by rw [M.faceOf_φ]; exact hd₁_in
  have hd₃_in : M.faceOf d₃ ∈ Inside := by rw [M.faceOf_φ]; exact hd₂_in
  have ht₀_mem : M.tgt d₀ = x ∨ M.tgt d₀ = y ∨ M.tgt d₀ = z := by
    rw [← M.src_φ]; exact hBin_sub d₁ hd₁_in
  have ht₁_mem : M.tgt d₁ = x ∨ M.tgt d₁ = y ∨ M.tgt d₁ = z := by
    rw [← M.src_φ]; exact hBin_sub d₂ hd₂_in
  have ht₂_mem : M.tgt d₂ = x ∨ M.tgt d₂ = y ∨ M.tgt d₂ = z := by
    rw [← M.src_φ]; exact hBin_sub d₃ hd₃_in
  have ht₃_mem : M.tgt d₃ = x ∨ M.tgt d₃ = y ∨ M.tgt d₃ = z := by
    rw [← M.src_φ]; exact hBin_sub (M.φ d₃) (by rw [M.faceOf_φ]; exact hd₃_in)
  have hno_back : ∀ d : D, M.faceOf d ∈ Inside → M.tgt (M.φ d) ≠ M.src d := fun d hd heq ↦ by
    have hα : M.φ d = M.α d :=
      hS.2 (M.φ d) (M.α d) (by rw [M.src_φ, M.src_α]) (by rw [heq, M.tgt_α])
    have hin : M.faceOf (M.α d) ∈ Inside := by rw [← hα, M.faceOf_φ]; exact hd
    exact hcross_in d hd hin
  have hs₁ : M.src d₁ = M.tgt d₀ := M.src_φ d₀
  have hs₂ : M.src d₂ = M.tgt d₁ := M.src_φ d₁
  have hs₃ : M.src d₃ = M.tgt d₂ := M.src_φ d₂
  have h01 : M.tgt d₀ ≠ x := by rw [← hs₀]; exact (hS.1 d₀).symm
  have h10 : M.tgt d₁ ≠ x := by rw [← hs₀]; exact hno_back d₀ hd₀_in
  have h1t0 : M.tgt d₁ ≠ M.tgt d₀ := by rw [← hs₁]; exact (hS.1 d₁).symm
  have h2t0 : M.tgt d₂ ≠ M.tgt d₀ := by rw [← hs₁]; exact hno_back d₁ hd₁_in
  have h2t1 : M.tgt d₂ ≠ M.tgt d₁ := by rw [← hs₂]; exact (hS.1 d₂).symm
  have h3t1 : M.tgt d₃ ≠ M.tgt d₁ := by rw [← hs₂]; exact hno_back d₂ hd₂_in
  have h3t2 : M.tgt d₃ ≠ M.tgt d₂ := by rw [← hs₃]; exact (hS.1 d₃).symm
  have ht₂_eq : M.tgt d₂ = x := by
    rcases ht₀_mem with h | h | h
    · exact absurd h h01
    · rcases ht₁_mem with h' | h' | h'
      · exact absurd h' h10
      · exact absurd (h'.trans h.symm) h1t0
      · rcases ht₂_mem with h'' | h'' | h''
        · exact h''
        · exact absurd (h''.trans h.symm) h2t0
        · exact absurd (h''.trans h'.symm) h2t1
    · rcases ht₁_mem with h' | h' | h'
      · exact absurd h' h10
      · rcases ht₂_mem with h'' | h'' | h''
        · exact h''
        · exact absurd (h''.trans h'.symm) h2t1
        · exact absurd (h''.trans h.symm) h2t0
      · exact absurd (h'.trans h.symm) h1t0
  have ht₃_eq : M.tgt d₃ = M.tgt d₀ := by
    rcases ht₀_mem with h | h | h
    · exact absurd h h01
    · rcases ht₁_mem with h' | h' | h'
      · exact absurd h' h10
      · exact absurd (h'.trans h.symm) h1t0
      · rcases ht₃_mem with h'' | h'' | h''
        · exact absurd (h''.trans ht₂_eq.symm) h3t2
        · exact h''.trans h.symm
        · exact absurd (h''.trans h'.symm) h3t1
    · rcases ht₁_mem with h' | h' | h'
      · exact absurd h' h10
      · rcases ht₃_mem with h'' | h'' | h''
        · exact absurd (h''.trans ht₂_eq.symm) h3t2
        · exact absurd (h''.trans h'.symm) h3t1
        · exact h''.trans h.symm
      · exact absurd (h'.trans h.symm) h1t0
  have hd₃_eq : d₃ = d₀ := hS.2 d₃ d₀ (by rw [hs₃, ht₂_eq, hs₀]) ht₃_eq
  refine ⟨d₀, ?_, fun h ↦ hfout (h ▸ hd₀_in), hs₀, ?_⟩
  · change M.φ (M.φ (M.φ d₀)) = d₀; exact hd₃_eq
  · rcases ht₀_mem with h | h | h
    · exact absurd h h01
    · rcases ht₁_mem with h' | h' | h'
      · exact absurd h' h10
      · exact absurd (h'.trans h.symm) h1t0
      · exact Or.inl ⟨h, h'⟩
    · rcases ht₁_mem with h' | h' | h'
      · exact absurd h' h10
      · exact Or.inr ⟨h, h'⟩
      · exact absurd (h'.trans h.symm) h1t0

/-! ### Section 3: Sweeping `Inside` Around a Boundary Vertex `x` -/

/-- Exact characterization of `M.faceOf ((M.σ ^ t) d_out) ∈ Inside` as `t` sweeps the `σ`-orbit
around `x = M.src d_out`: given a simple cycle `p` through `x` whose only two `p`-edges incident to
`x` correspond to `(M.σ ^ a) d_out` and `(M.σ ^ b) d_out` (`0 ≤ a < b < deg`), the face lies in
`Inside` for `a < t ≤ b` and outside `Inside` for `t ≤ a` and `b < t < deg`. -/
theorem jordan_sigma_side (M : CombMap V D) {d_out : D} {Inside : Set M.Face}
    (hfout : M.faceOf d_out ∉ Inside) {a_v : V} {p : M.toSimpleGraph.Walk a_v a_v}
    (hcross : ∀ d : D, (M.faceOf d ∈ Inside ↔ M.faceOf (M.α d) ∉ Inside) ↔
      s(M.src d, M.tgt d) ∈ p.edges)
    {deg a b : ℕ} (ha : a < b) (hb : b < deg)
    (hpedges : ∀ t < deg,
      s(M.src ((M.σ ^ t) d_out), M.tgt ((M.σ ^ t) d_out)) ∈ p.edges ↔ t = a ∨ t = b) :
    ∀ t < deg, M.faceOf ((M.σ ^ t) d_out) ∈ Inside ↔ a < t ∧ t ≤ b := by
  intro t ht
  induction t with
  | zero =>
    simp only [pow_zero, Equiv.Perm.one_apply, Nat.not_lt_zero, false_and, iff_false]
    exact hfout
  | succ t ih =>
    have iht := ih (by omega)
    have hstep : M.faceOf ((M.σ ^ (t + 1)) d_out) ∈ Inside ↔
        M.faceOf (M.α ((M.σ ^ t) d_out)) ∈ Inside := by
      rw [pow_succ', Equiv.Perm.mul_apply,
        show M.faceOf (M.σ ((M.σ ^ t) d_out)) = M.faceOf (M.α ((M.σ ^ t) d_out)) by
          rw [← M.faceOf_φ (M.α ((M.σ ^ t) d_out)), M.φ_apply, M.α_invol]]
    rw [hstep]
    have hc := hcross ((M.σ ^ t) d_out)
    rw [hpedges t (by omega)] at hc
    by_cases hta : t = a
    · subst hta
      have hnot : M.faceOf ((M.σ ^ t) d_out) ∉ Inside := by rw [iht]; omega
      have hflip : M.faceOf ((M.σ ^ t) d_out) ∈ Inside ↔
          M.faceOf (M.α ((M.σ ^ t) d_out)) ∉ Inside := hc.mpr (Or.inl rfl)
      have hin : M.faceOf (M.α ((M.σ ^ t) d_out)) ∈ Inside := by tauto
      simp only [hin, true_iff]; omega
    · by_cases htb : t = b
      · subst htb
        have hin : M.faceOf ((M.σ ^ t) d_out) ∈ Inside := by rw [iht]; omega
        have hflip : M.faceOf ((M.σ ^ t) d_out) ∈ Inside ↔
            M.faceOf (M.α ((M.σ ^ t) d_out)) ∉ Inside := hc.mpr (Or.inr rfl)
        have hnot : M.faceOf (M.α ((M.σ ^ t) d_out)) ∉ Inside := hflip.mp hin
        simp only [hnot, false_iff]; omega
      · have hsame : M.faceOf (M.α ((M.σ ^ t) d_out)) ∈ Inside ↔
            M.faceOf ((M.σ ^ t) d_out) ∈ Inside := by
          have hno : ¬ (t = a ∨ t = b) := fun h ↦ h.elim hta htb
          have hnf := hc.not.mpr hno
          tauto
        rw [hsame, iht]; omega

/-- Helper: injectivity of `t ↦ M.tgt ((M.σ ^ t) d_out)` for `t < deg` when `deg` is the exact
`σ`-cycle length of `d_out` in a simple map. -/
lemma tgt_σ_pow_injective (M : CombMap V D) (hS : M.IsSimple) (d_out : D) {deg : ℕ}
    (hmin : ∀ t, 0 < t → t < deg → (M.σ ^ t) d_out ≠ d_out)
    {t₁ t₂ : ℕ} (h₁ : t₁ < deg) (h₂ : t₂ < deg)
    (heq : M.tgt ((M.σ ^ t₁) d_out) = M.tgt ((M.σ ^ t₂) d_out)) : t₁ = t₂ := by
  have hd : (M.σ ^ t₁) d_out = (M.σ ^ t₂) d_out :=
    hS.2 _ _ (by rw [M.src_σ_pow, M.src_σ_pow]) heq
  by_contra hne
  wlog hlt : t₁ < t₂ generalizing t₁ t₂
  · exact this h₂ h₁ heq.symm hd.symm (Ne.symm hne) (by omega)
  have hdiff : (M.σ ^ (t₂ - t₁)) d_out = d_out := by
    apply (M.σ ^ t₁).injective
    rw [← Equiv.Perm.mul_apply, ← pow_add, show t₁ + (t₂ - t₁) = t₂ by omega]
    exact hd.symm
  exact hmin (t₂ - t₁) (by omega) (by omega) hdiff

/-- **Triangle Enclosure**: in a simple connected planar map `M` with outer face cycle `C` at
`d_out` (`x = M.src d_out`), if `0 ≤ a < s < b < deg` in the `σ`-orbit at `x` and
`M.tgt ((M.σ ^ a) d_out)` is adjacent to `M.tgt ((M.σ ^ b) d_out)`, then every walk in `M - x`
from `M.tgt ((M.σ ^ s) d_out)` to any vertex on `C` meets `{M.tgt ((M.σ ^ a) d_out),
M.tgt ((M.σ ^ b) d_out)}`. -/
theorem jordan_triangle_encloses_between (M : CombMap V D) (hconn : M.toSimpleGraph.Connected)
    (hP : M.IsPlanar) (hS : M.IsSimple) [Nonempty D]
    (hno : ∀ v : V, ∃ d : D, M.src d = v)
    {C : List V} {d_out : D} (hfc : M.IsFaceCycleAt C d_out)
    {deg a s b : ℕ} (hmin : ∀ t, 0 < t → t < deg → (M.σ ^ t) d_out ≠ d_out)
    (has : a < s) (hsb : s < b) (hb : b < deg)
    (hab : M.toSimpleGraph.Adj (M.tgt ((M.σ ^ a) d_out)) (M.tgt ((M.σ ^ b) d_out))) :
    ∀ (c : V), c ∈ C →
      ∀ (q : M.toSimpleGraph.Walk (M.tgt ((M.σ ^ s) d_out)) c),
        M.src d_out ∉ q.support →
        M.tgt ((M.σ ^ a) d_out) ∈ q.support ∨ M.tgt ((M.σ ^ b) d_out) ∈ q.support := by
  let x := M.src d_out
  let na := M.tgt ((M.σ ^ a) d_out)
  let ns := M.tgt ((M.σ ^ s) d_out)
  let nb := M.tgt ((M.σ ^ b) d_out)
  have hxa : M.toSimpleGraph.Adj x na :=
    ⟨by dsimp only [x, na]; rw [← M.src_σ_pow a d_out]; exact hS.1 _,
      (M.σ ^ a) d_out, M.src_σ_pow a d_out, rfl⟩
  have hbx : M.toSimpleGraph.Adj nb x :=
    (M.toSimpleGraph_adj.mpr
      ⟨by rw [← M.src_σ_pow b d_out]; exact hS.1 _,
        (M.σ ^ b) d_out, M.src_σ_pow b d_out, rfl⟩).symm
  let p : M.toSimpleGraph.Walk x x := .cons hxa (.cons hab (.cons hbx .nil))
  have hne_xa : x ≠ na := hxa.ne
  have hne_ab : na ≠ nb := hab.ne
  have hne_bx : nb ≠ x := hbx.ne
  have hp_supp : p.support = [x, na, nb, x] := rfl
  have hp_edges : p.edges = [s(x, na), s(na, nb), s(nb, x)] := rfl
  have hp_cyc : p.IsCycle := by
    refine ⟨⟨?_, by simp [p]⟩, ?_⟩
    · simp [Walk.isTrail_def, hp_edges, hne_xa, hne_ab, hne_bx, hne_xa.symm, hne_bx.symm]
    · simp only [hp_supp, List.tail_cons, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, List.nodup_nil, and_true]
      exact ⟨fun h ↦ h.elim hne_ab (fun h' ↦ hne_xa h'.symm), hne_bx, id⟩
  obtain ⟨Inside, hfout, hcross, hsep, hinter, hfoutA⟩ :=
    M.jordan_cycle_sep hconn hP hS hno (M.faceOf d_out) p hp_cyc
  have hpedges : ∀ t < deg,
      s(M.src ((M.σ ^ t) d_out), M.tgt ((M.σ ^ t) d_out)) ∈ p.edges ↔ t = a ∨ t = b := by
    intro t ht
    rw [M.src_σ_pow t d_out, hp_edges]
    constructor
    · intro hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false, Sym2.eq_iff] at hmem
      rcases hmem with (⟨_, ht'⟩ | ⟨h1, _⟩) | (⟨h1, _⟩ | ⟨h1, _⟩) | (⟨h1, _⟩ | ⟨_, ht'⟩)
      · exact Or.inl (M.tgt_σ_pow_injective hS d_out hmin ht (by omega) ht')
      · exact absurd h1 hne_xa
      · exact absurd h1 hne_xa
      · exact absurd h1 hne_bx.symm
      · exact absurd h1 hne_bx.symm
      · exact Or.inr (M.tgt_σ_pow_injective hS d_out hmin ht hb ht')
    · rintro (rfl | rfl)
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr Sym2.eq_swap))
  have hside := M.jordan_sigma_side hfout hcross (by omega) hb hpedges
  have hs_in : M.faceOf ((M.σ ^ s) d_out) ∈ Inside := (hside s (by omega)).mpr ⟨has, by omega⟩
  have hs_nedge : s(M.src ((M.σ ^ s) d_out), M.tgt ((M.σ ^ s) d_out)) ∉ p.edges := by
    rw [hpedges s (by omega)]; omega
  have hαs_in : M.faceOf (M.α ((M.σ ^ s) d_out)) ∈ Inside := by
    have hc := (hcross ((M.σ ^ s) d_out)).not.mpr hs_nedge
    tauto
  have hns_B : ns ∈ {v | ∃ d : D, M.src d = v ∧ M.faceOf d ∈ Inside} :=
    ⟨M.α ((M.σ ^ s) d_out), M.src_α _, hαs_in⟩
  intro c hc q hnx
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hc
  have hc_A : C[idx] ∈ {v | ∃ d : D, M.src d = v ∧ M.faceOf d ∉ Inside} :=
    hfoutA ((M.φ ^ idx) d_out) (M.faceOf_φ_pow idx d_out) |> fun h ↦ by
      rw [hfc.src_pow ⟨idx, hidx⟩] at h; exact h
  obtain ⟨z, hzq, hzAB⟩ := hsep.symm.exists_mem_inter_of_walk hns_B hc_A q
  rw [Set.inter_comm, hinter] at hzAB
  have hzs : z ∈ [x, na, nb, x] := hzAB
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hzs
  rcases hzs with rfl | rfl | rfl | rfl
  · exact absurd hzq hnx
  · exact Or.inl hzq
  · exact Or.inr hzq
  · exact absurd hzq hnx

/-! ### Section 4: Cyclic Order Preservation of Two Disjoint Boundary Paths -/

private lemma faceCycle_adj_step (M : CombMap V D) (hS : M.IsSimple)
    {C : List V} {d_out : D} (hfc : M.IsFaceCycleAt C d_out) (hpos : 0 < C.length)
    (i j : Fin C.length) (hj : (i.1 + 1) % C.length = j.1) :
    M.toSimpleGraph.Adj (C.get i) (C.get j) := by
  have ht : M.tgt ((M.φ ^ i.1) d_out) = C.get j := by
    rw [hfc.tgt_pow hpos i]
    congr 1; exact Fin.ext hj
  exact M.toSimpleGraph_adj.mpr
    ⟨by rw [← hfc.src_pow i, ← ht]; exact hS.1 _, (M.φ ^ i.1) d_out, hfc.src_pow i, ht⟩

/-- Helper: build the upper arc walk along face cycle `C` from `C[i]` up to `C[0]`,
visiting `[C[i], C[i+1], ..., C[k-1], C[0]]`. -/
private def upperArcWalk (M : CombMap V D) (hS : M.IsSimple)
    {C : List V} {d_out : D} (hfc : M.IsFaceCycleAt C d_out) (hpos : 0 < C.length) :
    ∀ (m : ℕ) (_hm : m ≤ C.length) (i : Fin C.length), i.1 + m = C.length →
      M.toSimpleGraph.Walk (C.get i) (C.get ⟨0, hpos⟩)
  | 0, _, i, hi => by exfalso; have := i.2; omega
  | 1, _, i, hi =>
    .cons (M.faceCycle_adj_step hS hfc hpos i ⟨0, hpos⟩ (by dsimp; rw [hi, Nat.mod_self])) .nil
  | m + 2, hm, i, hi =>
    let i' : Fin C.length := ⟨i.1 + 1, by omega⟩
    .cons (M.faceCycle_adj_step hS hfc hpos i i' (Nat.mod_eq_of_lt (by omega)))
      (upperArcWalk M hS hfc hpos (m + 1) (by omega) i' (by dsimp [i']; omega))

private lemma upperArcWalk_support (M : CombMap V D) (hS : M.IsSimple)
    {C : List V} {d_out : D} (hfc : M.IsFaceCycleAt C d_out) (hpos : 0 < C.length) :
    ∀ (m : ℕ) (hm : m ≤ C.length) (i : Fin C.length) (hi : i.1 + m = C.length) (v : V),
      v ∈ (upperArcWalk M hS hfc hpos m hm i hi).support ↔
        v = C.get ⟨0, hpos⟩ ∨ ∃ j : Fin C.length, i.1 ≤ j.1 ∧ C.get j = v
  | 0, _, i, hi, _ => by exfalso; have := i.2; omega
  | 1, _, i, hi, v => by
    dsimp only [upperArcWalk]
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (rfl | rfl)
      · exact Or.inr ⟨i, le_rfl, rfl⟩
      · exact Or.inl rfl
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact Or.inr rfl
      · exact Or.inl (congrArg C.get (Fin.ext (by have := j.2; omega)))
  | m + 2, hm, i, hi, v => by
    dsimp only [upperArcWalk]
    rw [Walk.support_cons, List.mem_cons,
      upperArcWalk_support M hS hfc hpos (m + 1) (by omega) ⟨i.1 + 1, by omega⟩ (by dsimp; omega) v]
    constructor
    · rintro (rfl | rfl | ⟨j, hj, rfl⟩)
      · exact Or.inr ⟨i, le_rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨j, by dsimp at hj; omega, rfl⟩
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact Or.inr (Or.inl rfl)
      · by_cases heq : j.1 = i.1
        · exact Or.inl (congrArg C.get (Fin.ext heq))
        · exact Or.inr (Or.inr ⟨j, by dsimp; omega, rfl⟩)

private lemma upperArcWalk_isPath (M : CombMap V D) (hS : M.IsSimple)
    {C : List V} {d_out : D} (hfc : M.IsFaceCycleAt C d_out) (hpos : 0 < C.length)
    (hnd : C.Nodup) :
    ∀ (m : ℕ) (hm : m ≤ C.length) (i : Fin C.length) (hi : i.1 + m = C.length),
      0 < i.1 → (upperArcWalk M hS hfc hpos m hm i hi).IsPath
  | 0, _, i, hi, _ => by exfalso; have := i.2; omega
  | 1, _, i, hi, hi0 => by
    dsimp only [upperArcWalk]
    refine Walk.IsPath.cons Walk.IsPath.nil ?_
    simp only [Walk.support_nil, List.mem_singleton]
    intro heq
    have := List.nodup_iff_injective_get.mp hnd heq
    have := congrArg Fin.val this; dsimp at this; omega
  | m + 2, hm, i, hi, hi0 => by
    dsimp only [upperArcWalk]
    refine Walk.IsPath.cons
      (upperArcWalk_isPath M hS hfc hpos hnd (m + 1) (by omega) ⟨i.1 + 1, by omega⟩
        (by dsimp; omega) (by dsimp; omega)) ?_
    rw [upperArcWalk_support]
    rintro (heq | ⟨j, hj, heq⟩)
    · have := congrArg Fin.val (List.nodup_iff_injective_get.mp hnd heq)
      dsimp at this; omega
    · have := congrArg Fin.val (List.nodup_iff_injective_get.mp hnd heq)
      dsimp at hj this; omega

private lemma upperArcWalk_edges_mem (M : CombMap V D) (hS : M.IsSimple)
    {C : List V} {d_out : D} (hfc : M.IsFaceCycleAt C d_out) (hpos : 0 < C.length) :
    ∀ (m : ℕ) (hm : m ≤ C.length) (i : Fin C.length) (hi : i.1 + m = C.length)
      {u w : V}, s(u, w) ∈ (upperArcWalk M hS hfc hpos m hm i hi).edges →
        (∃ j : Fin C.length, i.1 ≤ j.1 ∧
          s(u, w) = s(C.get j, C.get ⟨(j.1 + 1) % C.length, Nat.mod_lt _ hpos⟩))
  | 0, _, i, hi, _, _, _ => by exfalso; have := i.2; omega
  | 1, _, i, hi, u, w, he => by
    dsimp only [upperArcWalk] at he
    simp only [Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at he
    refine ⟨i, le_rfl, ?_⟩
    rw [he]; congr 2; ext; dsimp; rw [hi, Nat.mod_self]
  | m + 2, hm, i, hi, u, w, he => by
    dsimp only [upperArcWalk] at he
    simp only [Walk.edges_cons, List.mem_cons] at he
    rcases he with he | he
    · refine ⟨i, le_rfl, ?_⟩
      rw [he]; congr 2; ext; dsimp; exact (Nat.mod_eq_of_lt (by omega)).symm
    · obtain ⟨j, hj, hje⟩ :=
        upperArcWalk_edges_mem M hS hfc hpos (m + 1) (by omega) ⟨i.1 + 1, by omega⟩
          (by dsimp; omega) he
      exact ⟨j, by dsimp at hj; omega, hje⟩

private lemma last_edge_mem_upperArcWalk (M : CombMap V D) (hS : M.IsSimple)
    {C : List V} {d_out : D} (hfc : M.IsFaceCycleAt C d_out) (hpos : 0 < C.length) :
    ∀ (m : ℕ) (hm : m ≤ C.length) (i : Fin C.length) (hi : i.1 + m = C.length),
      s(C.get ⟨C.length - 1, by omega⟩, C.get ⟨0, hpos⟩) ∈
        (upperArcWalk M hS hfc hpos m hm i hi).edges
  | 0, _, i, hi => by exfalso; have := i.2; omega
  | 1, _, i, hi => by
    dsimp only [upperArcWalk]
    simp only [Walk.edges_cons, Walk.edges_nil, List.mem_singleton]
    have hi_eq : (⟨C.length - 1, by omega⟩ : Fin C.length) = i := Fin.ext (by dsimp; omega)
    rw [hi_eq]
  | m + 2, hm, i, hi => by
    dsimp only [upperArcWalk]
    simp only [Walk.edges_cons, List.mem_cons]
    exact Or.inr (last_edge_mem_upperArcWalk M hS hfc hpos (m + 1) (by omega)
      ⟨i.1 + 1, by omega⟩ (by dsimp; omega))

/-- **Cyclic Order of Two Disjoint Boundary Paths**: in a simple connected planar map `M` with
outer face cycle `C` (`3 ≤ C.length`, `C.Nodup`) at `d_out` (`x = C[0]`), let `deg` be the exact
`σ`-cycle length at `d_out` (so `(M.σ ^ (deg - 1)) d_out` points to `C[C.length - 1]`).
If `0 ≤ a < b < deg`, and `q₁ : M.tgt ((M.σ ^ a) d_out) ⇝ C[i₁]`,
`q₂ : M.tgt ((M.σ ^ b) d_out) ⇝ C[i₂]` are two vertex-disjoint paths in `M - x` whose interiors
are disjoint from `C` (with `0 < i₁, i₂ < C.length`), then `i₁ < i₂`. -/
theorem jordan_order_of_two_paths (M : CombMap V D) (hconn : M.toSimpleGraph.Connected)
    (hP : M.IsPlanar) (hS : M.IsSimple) [Nonempty D]
    (hno : ∀ v : V, ∃ d : D, M.src d = v)
    {C : List V} {d_out : D} (h3 : 3 ≤ C.length) (hnd : C.Nodup)
    (hfc : M.IsFaceCycleAt C d_out)
    {deg a b : ℕ} (hdeg_pos : 0 < deg)
    (hpow_deg : (M.σ ^ deg) d_out = d_out)
    (hmin : ∀ t, 0 < t → t < deg → (M.σ ^ t) d_out ≠ d_out)
    (hab : a < b) (hb : b < deg)
    {i₁ i₂ : Fin C.length} (hi₁ : 0 < i₁.1) (hi₂ : 0 < i₂.1)
    (q₁ : M.toSimpleGraph.Walk (M.tgt ((M.σ ^ a) d_out)) (C.get i₁))
    (q₂ : M.toSimpleGraph.Walk (M.tgt ((M.σ ^ b) d_out)) (C.get i₂))
    (hq₁ : q₁.IsPath) (hdisj : q₁.support.Disjoint q₂.support)
    (hnx₁ : C.get ⟨0, by omega⟩ ∉ q₁.support) (hnx₂ : C.get ⟨0, by omega⟩ ∉ q₂.support)
    (hint₁ : ∀ v ∈ q₁.support, v ≠ C.get i₁ → v ∉ C)
    (hint₂ : ∀ v ∈ q₂.support, v ≠ C.get i₂ → v ∉ C) :
    i₁.1 < i₂.1 := by
  have hpos : 0 < C.length := by omega
  let x := C.get ⟨0, hpos⟩
  have hx_src : M.src d_out = x := by
    have h0 := hfc.src_pow ⟨0, hpos⟩
    simpa [x, pow_zero, Equiv.Perm.one_apply] using h0
  have hi₁_ne_i₂ : i₁ ≠ i₂ := fun h ↦ by
    subst h; exact hdisj q₁.end_mem_support q₂.end_mem_support
  -- Boundary case `a = 0`: `M.tgt d_out = C[1]`, so `i₁ = 1 < i₂`.
  by_cases ha0 : a = 0
  · subst ha0
    have ht0 : M.tgt ((M.σ ^ 0) d_out) = C.get ⟨1, by omega⟩ := by
      simpa [pow_zero, Nat.mod_eq_of_lt (show 1 < C.length by omega)] using
        hfc.tgt_pow hpos ⟨0, hpos⟩
    have hmem1 : C.get ⟨1, by omega⟩ ∈ q₁.support := ht0 ▸ q₁.start_mem_support
    have heq1 : C.get ⟨1, by omega⟩ = C.get i₁ := by
      by_contra hne
      exact hint₁ _ hmem1 hne (List.get_mem C _)
    have hi1 : i₁.1 = 1 :=
      (congrArg Fin.val (List.nodup_iff_injective_get.mp hnd heq1)).symm
    have : i₁.1 ≠ i₂.1 := fun h ↦ hi₁_ne_i₂ (Fin.ext h)
    omega
  -- Identify the last `σ`-dart `(M.σ ^ (deg - 1)) d_out` as pointing to `C[C.length - 1]`.
  have hlast_eq : (M.σ ^ (deg - 1)) d_out = M.α ((M.φ ^ (C.length - 1)) d_out) := by
    apply M.σ.injective
    have h1 : M.σ ((M.σ ^ (deg - 1)) d_out) = d_out := by
      rw [← Equiv.Perm.mul_apply, ← pow_succ', show deg - 1 + 1 = deg by omega, hpow_deg]
    have h2 : M.σ (M.α ((M.φ ^ (C.length - 1)) d_out)) = d_out := by
      rw [← M.φ_apply, ← Equiv.Perm.mul_apply, ← pow_succ',
        show C.length - 1 + 1 = C.length by omega, hfc.1]
    exact h1.trans h2.symm
  have hlast_tgt : M.tgt ((M.σ ^ (deg - 1)) d_out) = C.get ⟨C.length - 1, by omega⟩ := by
    rw [hlast_eq, M.tgt_α, hfc.src_pow ⟨C.length - 1, by omega⟩]
  -- Boundary case `b = deg - 1`: `M.tgt ((M.σ ^ b) d_out) = C[C.length - 1]`, so `i₁ < i₂`.
  by_cases hblast : b = deg - 1
  · subst hblast
    have hmemL : C.get ⟨C.length - 1, by omega⟩ ∈ q₂.support :=
      hlast_tgt ▸ q₂.start_mem_support
    have heqL : C.get ⟨C.length - 1, by omega⟩ = C.get i₂ := by
      by_contra hne
      exact hint₂ _ hmemL hne (List.get_mem C _)
    have hi2 : i₂.1 = C.length - 1 :=
      (congrArg Fin.val (List.nodup_iff_injective_get.mp hnd heqL)).symm
    have : i₁.1 ≠ i₂.1 := fun h ↦ hi₁_ne_i₂ (Fin.ext h)
    have := i₁.2; omega
  -- Main case: `0 < a < b < deg - 1`. Form simple cycle `p = (x → na) + q₁ + upperArcWalk(i₁)`.
  have ha_pos : 0 < a := by omega
  have hb_lt : b < deg - 1 := by omega
  let na := M.tgt ((M.σ ^ a) d_out)
  let nb := M.tgt ((M.σ ^ b) d_out)
  have hxa : M.toSimpleGraph.Adj x na :=
    ⟨by rw [← hx_src, ← M.src_σ_pow a d_out]; exact hS.1 _, (M.σ ^ a) d_out,
      (M.src_σ_pow a d_out).trans hx_src, rfl⟩
  let uArc := upperArcWalk M hS hfc hpos (C.length - i₁.1) (by omega) i₁ (by omega)
  let p : M.toSimpleGraph.Walk x x := .cons hxa (q₁.append uArc)
  have hp_supp_mem : ∀ v : V, v ∈ p.support ↔
      v ∈ q₁.support ∨ v = x ∨ ∃ j : Fin C.length, i₁.1 ≤ j.1 ∧ C.get j = v := fun v ↦ by
    simp only [p, Walk.support_cons, List.mem_cons, Walk.mem_support_append_iff]
    rw [upperArcWalk_support M hS hfc hpos (C.length - i₁.1) (by omega) i₁ (by omega) v]
    tauto
  have hq₁_uArc_tail : ∀ v ∈ q₁.support, v ∈ uArc.support → v = C.get i₁ := fun v hv1 hvu ↦ by
    by_contra hne
    have hnc := hint₁ v hv1 hne
    rcases (upperArcWalk_support M hS hfc hpos _ _ _ _ v).mp hvu with rfl | ⟨j, _, rfl⟩
    · exact hnc (List.get_mem C _)
    · exact hnc (List.get_mem C _)
  have hp_tail_nodup : (q₁.append uArc).support.Nodup := by
    have hpu : uArc.IsPath := upperArcWalk_isPath M hS hfc hpos hnd _ _ _ _ hi₁
    rw [Walk.support_append]
    refine List.Nodup.append hq₁.support_nodup hpu.support_nodup.tail ?_
    intro v hv1 hvt
    have hvu : v ∈ uArc.support := List.mem_of_mem_tail hvt
    have hvi : v = C.get i₁ := hq₁_uArc_tail v hv1 hvu
    subst hvi
    have hhd : uArc.support = C.get i₁ :: uArc.support.tail := by
      cases hu : uArc.support with
      | nil => exact absurd hu uArc.support_ne_nil
      | cons h t =>
        have : h = C.get i₁ := by
          have h1 : uArc.support.head uArc.support_ne_nil = C.get i₁ := uArc.head_support
          simp only [hu, List.head_cons] at h1
          exact h1
        rw [this]; rfl
    have hndu := hpu.support_nodup
    rw [hhd, List.nodup_cons] at hndu
    exact hndu.1 hvt
  have hp_edges_nodup : p.edges.Nodup := by
    have hq_u_path : (q₁.append uArc).IsPath := Walk.IsPath.mk' hp_tail_nodup
    rw [show p = Walk.cons hxa (q₁.append uArc) from rfl, Walk.edges_cons, List.nodup_cons]
    refine ⟨?_, hq_u_path.isTrail.edges_nodup⟩
    intro hmem
    rw [Walk.edges_append, List.mem_append] at hmem
    rcases hmem with hm1 | hmu
    · exact hnx₁ (mem_support_of_mem_edges q₁ hm1).1
    · obtain ⟨j, hj, hje⟩ := upperArcWalk_edges_mem M hS hfc hpos _ _ _ _ hmu
      simp only [Sym2.eq_iff] at hje
      rcases hje with ⟨h1, _⟩ | ⟨h1, h2⟩
      · have hj0 : j.1 = 0 := congrArg Fin.val (List.nodup_iff_injective_get.mp hnd h1.symm)
        omega
      · have hjlast : (j.1 + 1) % C.length = 0 :=
          congrArg Fin.val (List.nodup_iff_injective_get.mp hnd h1.symm)
        have hjval : j.1 = C.length - 1 := by
          have := j.2
          by_cases hlt : j.1 + 1 < C.length
          · rw [Nat.mod_eq_of_lt hlt] at hjlast; omega
          · omega
        have hna_last : na = M.tgt ((M.σ ^ (deg - 1)) d_out) := by
          rw [hlast_tgt, h2]; congr 1; ext; exact hjval
        have ha_eq : a = deg - 1 :=
          M.tgt_σ_pow_injective hS d_out hmin (by omega) (by omega) hna_last
        omega
  have hp_cyc : p.IsCycle := by
    refine ⟨⟨Walk.IsTrail.mk hp_edges_nodup, by simp [p]⟩, ?_⟩
    simpa [p, Walk.support_cons] using hp_tail_nodup
  obtain ⟨Inside, hfout, hcross, hsep, hinter, hfoutA⟩ :=
    M.jordan_cycle_sep hconn hP hS hno (M.faceOf d_out) p hp_cyc
  have hpedges : ∀ t < deg,
      s(M.src ((M.σ ^ t) d_out), M.tgt ((M.σ ^ t) d_out)) ∈ p.edges ↔ t = a ∨ t = deg - 1 := by
    intro t ht
    rw [M.src_σ_pow t d_out, hx_src]
    constructor
    · intro hmem
      simp only [p, Walk.edges_cons, List.mem_cons, Walk.edges_append, List.mem_append] at hmem
      rcases hmem with hfirst | hm1 | hmu
      · simp only [Sym2.eq_iff] at hfirst
        rcases hfirst with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact Or.inl (M.tgt_σ_pow_injective hS d_out hmin ht (by omega) h2)
        · exact absurd h1 hxa.ne
      · exact absurd (mem_support_of_mem_edges q₁ hm1).1 hnx₁
      · obtain ⟨j, hj, hje⟩ := upperArcWalk_edges_mem M hS hfc hpos _ _ _ _ hmu
        simp only [Sym2.eq_iff] at hje
        rcases hje with ⟨h1, _⟩ | ⟨h1, h2⟩
        · have hj0 : j.1 = 0 := congrArg Fin.val (List.nodup_iff_injective_get.mp hnd h1.symm)
          omega
        · have hjlast : (j.1 + 1) % C.length = 0 :=
            congrArg Fin.val (List.nodup_iff_injective_get.mp hnd h1.symm)
          have hjval : j.1 = C.length - 1 := by
            have := j.2
            by_cases hlt : j.1 + 1 < C.length
            · rw [Nat.mod_eq_of_lt hlt] at hjlast; omega
            · omega
          have ht_last : M.tgt ((M.σ ^ t) d_out) = M.tgt ((M.σ ^ (deg - 1)) d_out) := by
            rw [hlast_tgt, h2]; congr 1; ext; exact hjval
          exact Or.inr (M.tgt_σ_pow_injective hS d_out hmin ht (by omega) ht_last)
    · rintro (rfl | rfl)
      · exact List.mem_cons_self
      · rw [hlast_tgt]
        change s(x, C.get ⟨C.length - 1, _⟩) ∈ s(x, na) :: (q₁.append uArc).edges
        rw [List.mem_cons, Walk.edges_append, List.mem_append]
        right; right
        rw [Sym2.eq_swap]
        exact last_edge_mem_upperArcWalk M hS hfc hpos _ _ _ _
  have hside := M.jordan_sigma_side hfout hcross (by omega) (by omega) hpedges
  have hb_in : M.faceOf ((M.σ ^ b) d_out) ∈ Inside := (hside b hb).mpr ⟨hab, by omega⟩
  have hb_nedge : s(M.src ((M.σ ^ b) d_out), M.tgt ((M.σ ^ b) d_out)) ∉ p.edges := by
    rw [hpedges b hb]; omega
  have hαb_in : M.faceOf (M.α ((M.σ ^ b) d_out)) ∈ Inside := by
    have hc := (hcross ((M.σ ^ b) d_out)).not.mpr hb_nedge
    tauto
  have hnb_B : nb ∈ {v | ∃ d : D, M.src d = v ∧ M.faceOf d ∈ Inside} :=
    ⟨M.α ((M.σ ^ b) d_out), M.src_α _, hαb_in⟩
  have hci2_A : C.get i₂ ∈ {v | ∃ d : D, M.src d = v ∧ M.faceOf d ∉ Inside} :=
    hfoutA ((M.φ ^ i₂.1) d_out) (M.faceOf_φ_pow i₂.1 d_out) |> fun h ↦ by
      rw [hfc.src_pow i₂] at h; exact h
  by_contra hnotlt
  have hi2_lt : i₂.1 < i₁.1 := by
    have : i₁.1 ≠ i₂.1 := fun h ↦ hi₁_ne_i₂ (Fin.ext h)
    omega
  obtain ⟨z, hzq2, hzAB⟩ := hsep.symm.exists_mem_inter_of_walk hnb_B hci2_A q₂
  rw [Set.inter_comm, hinter] at hzAB
  rcases (hp_supp_mem z).mp hzAB with hz1 | rfl | ⟨j, hj, rfl⟩
  · exact hdisj hz1 hzq2
  · exact hnx₂ hzq2
  · by_cases heq : C.get j = C.get i₂
    · have := congrArg Fin.val (List.nodup_iff_injective_get.mp hnd heq); omega
    · exact hint₂ _ hzq2 heq (List.get_mem C j)

end CombMap

end SimpleGraph
