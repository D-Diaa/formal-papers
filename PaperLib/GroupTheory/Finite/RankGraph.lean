module

public import PaperLib.GroupTheory.Finite.Fitting
public import PaperLib.GroupTheory.Finite.GeneratingGraph

import PaperLib.GroupTheory.Finite.Crown.Basic
import PaperLib.GroupTheory.Finite.Gaschutz.EulerianFunction
import PaperLib.GroupTheory.Finite.Gaschutz.FrattiniSplitting

/-!
# Rank Graphs of Finite Groups and Solvable Connectivity Reductions

For a group `G` and generator bound `d : ℕ`, `Group.rankGraphAt G d` ($\Gamma_d(G)$) is the
simple graph on `G` joining distinct `x, y : G` that lie in a common generating finset of
cardinality at most `d`, `Group.nonIsolatedRankGraphAt G d` ($\Delta_d(G)$) is its subgraph
induced on non-isolated vertices (`Group.IsNonIsolatedInRankGraphAt`), and `Group.rankGraph G`
($\Delta(G) = \Delta_{d(G)}(G)$) is the rank graph at `d = Group.rank G`.

This module also defines the canonical open conjecture `Group.GeneratingGraphConnectedConjecture`
(that $\Delta(G)$ is preconnected for every finite group `G`) and proves the (Lean with standard
axioms) connectivity
reductions: Frattini lifting, quotient walk lifting via Gaschütz relative lifting, conjugacy-class
reachability, solvable normal subgroup lifting via Schur–Wedderburn complement derivation counting,
unconditional connectedness of $\Delta_d(G)$ and $\Delta(G)$ for finite solvable groups, and the
reduction of `Group.GeneratingGraphConnectedConjecture` to finite groups with trivial solvable
radical.

## Main declarations

- `Group.rankGraphAt`, `Group.IsNonIsolatedInRankGraphAt`, `Group.nonIsolatedRankGraphAt`,
  `Group.rankGraph`, `Group.nonIsolatedRankGraphAtInduceIso`,
  `Group.rankGraphAt_adj_iff_exists_fin`, `Group.rankGraphAt_adj_iff_card_eq`,
  `Group.rankGraphAt_rank_adj_iff_card_eq`.
- `MulEquiv.rankGraphAtIso`, `MulEquiv.nonIsolatedRankGraphAtIso`,
  `MulEquiv.preconnected_nonIsolatedRankGraphAt_iff`,
  `MulEquiv.connected_nonIsolatedRankGraphAt_iff`.
- `Group.isNonIsolatedInGeneratingGraph_iff_rankGraphAt_two`,
  `Group.nonIsolatedGeneratingGraphIsoRankGraphAtTwo`,
  `Group.preconnected_nonIsolatedGeneratingGraph_iff_rankGraphAt_two`,
  `Group.nonempty_nonIsolatedRankGraphAt_iff`,
  `Group.preconnected_nonIsolatedRankGraphAt_of_rank_lt`,
  `Group.connected_nonIsolatedRankGraphAt_of_rank_lt`,
  `Group.preconnected_nonIsolatedRankGraphAt_of_isCyclic`.
- `Group.GeneratingGraphConnectedConjecture`, `Group.generatingGraphConnectedConjecture_iff`,
  `Group.GeneratingGraphConnectedConjecture.preconnected`.
- `Group.connected_rankGraphAt_of_quotient_frattini`,
  `Group.preconnected_nonIsolatedRankGraphAt_of_quotient_frattini`,
  `Group.exists_mul_mem_reachable_of_quotient`,
  `Group.exists_mul_mem_reachable_nonIsolated_of_quotient`,
  `Group.reachable_conj_of_isNonIsolatedInRankGraphAt`,
  `Group.preconnected_nonIsolatedRankGraphAt_of_isSolvable_normal`,
  `Group.preconnected_nonIsolatedGeneratingGraph_of_isSolvable_normal`,
  `Group.preconnected_nonIsolatedRankGraphAt_of_isSolvable`,
  `Group.preconnected_nonIsolatedGeneratingGraph_of_isSolvable`,
  `Group.connected_nonIsolatedRankGraphAt_of_isSolvable`,
  `Group.generatingGraphConnectedConjecture_iff_solvableRadical_eq_bot`.
- Concrete witnesses on `Multiplicative (ZMod 2 × ZMod 2)`, `Equiv.Perm (Fin 3)`, and `PUnit`.
-/

@[expose] public section

open scoped Pointwise IsMulCommutative

/-! ### Rank graph definitions and basic API -/

namespace Group

section BasicDefs

variable (G : Type*) [Group G]

/-- The **rank-$d$ generating graph** $\Gamma_d(G)$ on `G`: distinct `x, y : G` are adjacent iff
there exists a generating finset `s : Finset G` of cardinality at most `d` containing `x` and
`y`. -/
def rankGraphAt (d : ℕ) : SimpleGraph G where
  Adj x y := x ≠ y ∧ ∃ s : Finset G, x ∈ s ∧ y ∈ s ∧ s.card ≤ d ∧ Subgroup.closure (s : Set G) = ⊤
  symm := ⟨fun _ _ ⟨hne, s, hx, hy, hcard, hcl⟩ ↦ ⟨hne.symm, s, hy, hx, hcard, hcl⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- `g : G` is **non-isolated in $\Gamma_d(G)$** if it has at least one neighbor in
`Group.rankGraphAt G d`. -/
def IsNonIsolatedInRankGraphAt (d : ℕ) (g : G) : Prop :=
  ∃ y, (rankGraphAt G d).Adj g y

/-- The **non-isolated rank-$d$ graph** $\Delta_d(G)$ on non-isolated vertices of
`Group.rankGraphAt G d`. -/
def nonIsolatedRankGraphAt (d : ℕ) :
    SimpleGraph {g : G // IsNonIsolatedInRankGraphAt G d g} where
  Adj x y := (rankGraphAt G d).Adj x.1 y.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- The **rank graph** $\Delta(G) = \Delta_{d(G)}(G)$ of a finitely generated group `G`. -/
noncomputable def rankGraph [Group.FG G] :
    SimpleGraph {g : G // IsNonIsolatedInRankGraphAt G (Group.rank G) g} :=
  nonIsolatedRankGraphAt G (Group.rank G)

end BasicDefs

section BasicAPI
variable {G : Type*} [Group G]

@[simp, grind =] theorem rankGraphAt_adj {d : ℕ} {x y : G} :
    (rankGraphAt G d).Adj x y ↔
      x ≠ y ∧ ∃ s : Finset G, x ∈ s ∧ y ∈ s ∧ s.card ≤ d ∧ Subgroup.closure (s : Set G) = ⊤ :=
  Iff.rfl
theorem isNonIsolatedInRankGraphAt_def {d : ℕ} {g : G} :
    IsNonIsolatedInRankGraphAt G d g = ∃ y, (rankGraphAt G d).Adj g y := rfl
@[simp, grind =] theorem isNonIsolatedInRankGraphAt_iff {d : ℕ} {g : G} :
    IsNonIsolatedInRankGraphAt G d g ↔
      ∃ y, g ≠ y ∧ ∃ s : Finset G, g ∈ s ∧ y ∈ s ∧ s.card ≤ d ∧
        Subgroup.closure (s : Set G) = ⊤ := Iff.rfl
@[simp, grind =] theorem nonIsolatedRankGraphAt_adj {d : ℕ}
    {x y : {g : G // IsNonIsolatedInRankGraphAt G d g}} :
    (nonIsolatedRankGraphAt G d).Adj x y ↔ (rankGraphAt G d).Adj x.1 y.1 := Iff.rfl
theorem rankGraph_def [Group.FG G] :
    rankGraph G = nonIsolatedRankGraphAt G (Group.rank G) := rfl
@[simp, grind =] theorem rankGraph_adj [Group.FG G]
    {x y : {g : G // IsNonIsolatedInRankGraphAt G (Group.rank G) g}} :
    (rankGraph G).Adj x y ↔ (rankGraphAt G (Group.rank G)).Adj x.1 y.1 := Iff.rfl

variable (G) in
/-- Canonical isomorphism identifying `Group.nonIsolatedRankGraphAt G d` with the induced subgraph
of `Group.rankGraphAt G d` on non-isolated vertices. -/
def nonIsolatedRankGraphAtInduceIso (d : ℕ) :
    nonIsolatedRankGraphAt G d ≃g
      (rankGraphAt G d).induce {g : G | IsNonIsolatedInRankGraphAt G d g} :=
  ⟨⟨fun x ↦ ⟨x.1, x.2⟩, fun y ↦ ⟨y.1, y.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩

@[simp, grind =] theorem nonIsolatedRankGraphAtInduceIso_apply_val {d : ℕ}
    (x : {g : G // IsNonIsolatedInRankGraphAt G d g}) :
    ((nonIsolatedRankGraphAtInduceIso G d x : G)) = x.1 := rfl
@[simp, grind =] theorem nonIsolatedRankGraphAtInduceIso_symm_apply_val {d : ℕ}
    (y : {g : G | IsNonIsolatedInRankGraphAt G d g}) :
    ((nonIsolatedRankGraphAtInduceIso G d).symm y : G) = y.1 := rfl

/-- If `x` and `y` are adjacent in `Group.rankGraphAt G d`, then `2 ≤ d`. -/
theorem two_le_of_rankGraphAt_adj {d : ℕ} {x y : G} (h : (rankGraphAt G d).Adj x y) : 2 ≤ d := by
  classical
  obtain ⟨hne, s, hx, hy, hcard, -⟩ := h
  have hsub : ({x, y} : Finset G) ⊆ s := fun z hz ↦
    (Finset.mem_insert.mp hz).elim (· ▸ hx) (fun h' ↦ Finset.mem_singleton.mp h' ▸ hy)
  have h2 : ({x, y} : Finset G).card = 2 := by
    rw [Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton]
  exact h2 ▸ (Finset.card_le_card hsub).trans hcard

theorem IsNonIsolatedInRankGraphAt.two_le {d : ℕ} {g : G}
    (hg : IsNonIsolatedInRankGraphAt G d g) : 2 ≤ d :=
  let ⟨_, hadj⟩ := hg; two_le_of_rankGraphAt_adj hadj
/-- If `g` is non-isolated in `Group.rankGraphAt G d`, then `G` is `d`-generated. -/
theorem IsNonIsolatedInRankGraphAt.isDGenerated {d : ℕ} {g : G}
    (hg : IsNonIsolatedInRankGraphAt G d g) : IsDGenerated G d :=
  let ⟨_, _, s, _, _, hcard, hcl⟩ := hg; ⟨s, hcard, hcl⟩
theorem IsNonIsolatedInRankGraphAt.nontrivial {d : ℕ} {g : G}
    (hg : IsNonIsolatedInRankGraphAt G d g) : Nontrivial G :=
  let ⟨y, hne, _⟩ := hg; ⟨⟨g, y, hne⟩⟩

/-- If `g` is non-isolated in `Group.rankGraphAt G d`, then `G` is relatively `(d - 1)`-generated
over `{g}`. -/
theorem IsNonIsolatedInRankGraphAt.isRelativelyDGenerated {d : ℕ} {g : G}
    (hg : IsNonIsolatedInRankGraphAt G d g) : IsRelativelyDGenerated G {g} (d - 1) := by
  classical
  obtain ⟨_, _, s, hgs, _, hcard, hcl⟩ := hg
  let t := s.erase g
  have htcard : t.card ≤ d - 1 := by
    have h1 : t.card + 1 = s.card := Finset.card_erase_add_one hgs; omega
  rcases t.eq_empty_or_nonempty with hte | ⟨x₀, _⟩
  · refine ⟨fun _ ↦ g, eq_top_iff.mpr <| hcl ▸ Subgroup.closure_mono fun z hz ↦ ?_⟩
    by_cases hzg : z = g; · exact Or.inl hzg
    have hmem : z ∈ t := Finset.mem_erase.mpr ⟨hzg, hz⟩
    rw [hte] at hmem; exact (Finset.notMem_empty z hmem).elim
  · let e := t.equivFin
    refine ⟨fun i ↦ if hi : i.1 < t.card then (e.symm ⟨i.1, hi⟩).1 else x₀,
      eq_top_iff.mpr <| hcl ▸ Subgroup.closure_mono fun z hz ↦ ?_⟩
    by_cases hzg : z = g; · exact Or.inl hzg
    right; have hzt : z ∈ t := Finset.mem_erase.mpr ⟨hzg, hz⟩
    let idx := e ⟨z, hzt⟩
    refine ⟨⟨idx.1, idx.2.trans_le htcard⟩, ?_⟩
    simp only [idx.2, ↓reduceDIte]
    exact congrArg Subtype.val (e.symm_apply_apply ⟨z, hzt⟩)

/-- For `2 ≤ d`, adjacency in `Group.rankGraphAt G d` is equivalent to belonging to a generating
`d`-tuple `f : Fin d → G` at coordinates `0` and `1`. -/
theorem rankGraphAt_adj_iff_exists_fin {d : ℕ} (hd : 2 ≤ d) {x y : G} :
    (rankGraphAt G d).Adj x y ↔
      x ≠ y ∧ ∃ f : Fin d → G, f ⟨0, by omega⟩ = x ∧ f ⟨1, by omega⟩ = y ∧
        Subgroup.closure (Set.range f) = ⊤ := by
  classical
  refine ⟨fun ⟨hne, s, hx, hy, hcard, hcl⟩ ↦ ⟨hne, ?_⟩, fun ⟨hne, f, hf0, hf1, hcl⟩ ↦ ?_⟩
  · let t := (s.erase x).erase y
    have hys : y ∈ s.erase x := Finset.mem_erase.mpr ⟨hne.symm, hy⟩
    have htcard : t.card + 2 = s.card := by
      have h1 : t.card + 1 = (s.erase x).card := Finset.card_erase_add_one hys
      have h2 := Finset.card_erase_add_one hx; omega
    let e := t.equivFin
    refine ⟨fun i ↦ if i.1 = 0 then x else if i.1 = 1 then y else
        if hi : i.1 - 2 < t.card then (e.symm ⟨i.1 - 2, hi⟩).1 else x,
      by simp, by simp, eq_top_iff.mpr <| hcl ▸ Subgroup.closure_mono fun z hz ↦ ?_⟩
    by_cases hzx : z = x; · exact ⟨⟨0, by omega⟩, by simp [hzx]⟩
    by_cases hzy : z = y; · exact ⟨⟨1, by omega⟩, by simp [hzy]⟩
    have hzt : z ∈ t := Finset.mem_erase.mpr ⟨hzy, Finset.mem_erase.mpr ⟨hzx, hz⟩⟩
    let idx := e ⟨z, hzt⟩
    refine ⟨⟨idx.1 + 2, by omega⟩, ?_⟩
    simp only [show idx.1 + 2 ≠ 0 by omega, ↓reduceIte, show idx.1 + 2 ≠ 1 by omega,
      show idx.1 + 2 - 2 = idx.1 by omega, idx.2, ↓reduceDIte]
    exact congrArg Subtype.val (e.symm_apply_apply ⟨z, hzt⟩)
  · refine ⟨hne, Finset.univ.image f,
      Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, hf0⟩,
      Finset.mem_image.mpr ⟨⟨1, by omega⟩, Finset.mem_univ _, hf1⟩,
      Finset.card_image_le.trans (by simp), by simpa [Finset.coe_image] using hcl⟩

/-- For `2 ≤ d`, `g` is non-isolated in `Group.rankGraphAt G d` iff `g` and some `y ≠ g` appear
at coordinates `0` and `1` of a generating `d`-tuple. -/
theorem isNonIsolatedInRankGraphAt_iff_exists_fin {d : ℕ} (hd : 2 ≤ d) {g : G} :
    IsNonIsolatedInRankGraphAt G d g ↔
      ∃ y, g ≠ y ∧ ∃ f : Fin d → G, f ⟨0, by omega⟩ = g ∧ f ⟨1, by omega⟩ = y ∧
        Subgroup.closure (Set.range f) = ⊤ := by
  simp only [isNonIsolatedInRankGraphAt_def, rankGraphAt_adj_iff_exists_fin hd]

/-- In a finite group `G`, whenever `d ≤ Nat.card G`, adjacency in `Group.rankGraphAt G d` is
equivalent to lying in a generating finset of exact cardinality `d`. -/
theorem rankGraphAt_adj_iff_card_eq [Finite G] {d : ℕ} (hcard : d ≤ Nat.card G) {x y : G} :
    (rankGraphAt G d).Adj x y ↔
      x ≠ y ∧ ∃ s : Finset G, x ∈ s ∧ y ∈ s ∧ s.card = d ∧ Subgroup.closure (s : Set G) = ⊤ := by
  classical
  cases nonempty_fintype G
  refine ⟨fun ⟨hne, s, hx, hy, hsle, hcl⟩ ↦ ⟨hne, ?_⟩,
    fun ⟨hne, s, hx, hy, hseq, hcl⟩ ↦ ⟨hne, s, hx, hy, hseq.le, hcl⟩⟩
  obtain ⟨t, hst, htcard⟩ :=
    Finset.exists_superset_card_eq hsle (Nat.card_eq_fintype_card (α := G) ▸ hcard)
  exact ⟨t, hst hx, hst hy, htcard,
    eq_top_iff.mpr (hcl ▸ Subgroup.closure_mono (Finset.coe_subset.mpr hst))⟩

/-- At `d = Group.rank G`, adjacency in `Group.rankGraphAt G (Group.rank G)` unconditionally
forces exact generating-set cardinality `Group.rank G`. -/
theorem rankGraphAt_rank_adj_iff_card_eq [Group.FG G] {x y : G} :
    (rankGraphAt G (Group.rank G)).Adj x y ↔
      x ≠ y ∧ ∃ s : Finset G, x ∈ s ∧ y ∈ s ∧ s.card = Group.rank G ∧
        Subgroup.closure (s : Set G) = ⊤ :=
  ⟨fun ⟨hne, s, hx, hy, hsle, hcl⟩ ↦ ⟨hne, s, hx, hy, le_antisymm hsle (Group.rank_le hcl), hcl⟩,
   fun ⟨hne, s, hx, hy, hseq, hcl⟩ ↦ ⟨hne, s, hx, hy, hseq.le, hcl⟩⟩

/-- Reachability in `Group.nonIsolatedRankGraphAt G d` coincides with reachability in
`Group.rankGraphAt G d`. -/
theorem reachable_nonIsolatedRankGraphAt_iff {d : ℕ}
    {x y : {g : G // IsNonIsolatedInRankGraphAt G d g}} :
    (nonIsolatedRankGraphAt G d).Reachable x y ↔ (rankGraphAt G d).Reachable x.1 y.1 := by
  refine ⟨fun ⟨p⟩ ↦ ⟨p.map ⟨Subtype.val, fun h ↦ h⟩⟩, fun ⟨p⟩ ↦ ?_⟩
  have lift : ∀ {u v : G} (q : (rankGraphAt G d).Walk u v)
      (hu : IsNonIsolatedInRankGraphAt G d u) (hv : IsNonIsolatedInRankGraphAt G d v),
      (nonIsolatedRankGraphAt G d).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := fun q ↦ by
    induction q with
    | nil => intro _ _; exact SimpleGraph.Reachable.refl _
    | @cons a b c hab q ih =>
      intro ha hc
      exact SimpleGraph.Reachable.trans
        (SimpleGraph.Adj.reachable (G := nonIsolatedRankGraphAt G d)
          (u := ⟨a, ha⟩) (v := ⟨b, ⟨a, hab.symm⟩⟩) hab) (ih ⟨a, hab.symm⟩ hc)
  exact lift p x.2 y.2

end BasicAPI

end Group

/-! ### Group isomorphism invariance -/

private lemma closure_image_mulEquiv_eq_top_iff {G H : Type*} [Group G] [Group H]
    [DecidableEq H] (e : G ≃* H) (s : Finset G) :
    Subgroup.closure ((s.image e : Finset H) : Set H) = ⊤ ↔
      Subgroup.closure (s : Set G) = ⊤ := by
  rw [Finset.coe_image, show (e : G → H) '' (s : Set G) = e.toMonoidHom '' (s : Set G) from rfl,
    ← MonoidHom.map_closure]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Subgroup.map_top_of_surjective _ e.surjective]⟩
  have hc := congrArg (Subgroup.comap e.toMonoidHom) h
  rwa [Subgroup.comap_map_eq_self_of_injective e.injective, Subgroup.comap_top] at hc

namespace MulEquiv

variable {G H : Type*} [Group G] [Group H]

@[grind =] theorem rankGraphAt_adj_iff (e : G ≃* H) (d : ℕ) (x y : G) :
    (Group.rankGraphAt H d).Adj (e x) (e y) ↔ (Group.rankGraphAt G d).Adj x y := by
  classical
  refine ⟨fun ⟨hne, s, hx, hy, hcard, hcl⟩ ↦ ?_, fun ⟨hne, s, hx, hy, hcard, hcl⟩ ↦ ?_⟩
  · refine ⟨fun h ↦ hne (congrArg e h), s.image e.symm,
      Finset.mem_image.mpr ⟨e x, hx, e.symm_apply_apply x⟩,
      Finset.mem_image.mpr ⟨e y, hy, e.symm_apply_apply y⟩,
      Finset.card_image_le.trans hcard, (closure_image_mulEquiv_eq_top_iff e.symm s).mpr hcl⟩
  · refine ⟨fun h ↦ hne (e.injective h), s.image e, Finset.mem_image_of_mem e hx,
      Finset.mem_image_of_mem e hy, Finset.card_image_le.trans hcard,
      (closure_image_mulEquiv_eq_top_iff e s).mpr hcl⟩

@[grind =] theorem isNonIsolatedInRankGraphAt_iff (e : G ≃* H) (d : ℕ) (g : G) :
    Group.IsNonIsolatedInRankGraphAt H d (e g) ↔ Group.IsNonIsolatedInRankGraphAt G d g :=
  ⟨fun ⟨y, hy⟩ ↦ ⟨e.symm y, (e.rankGraphAt_adj_iff d g (e.symm y)).mp (by simpa using hy)⟩,
   fun ⟨y, hy⟩ ↦ ⟨e y, (e.rankGraphAt_adj_iff d g y).mpr hy⟩⟩

/-- Graph isomorphism `Group.rankGraphAt G d ≃g Group.rankGraphAt H d` induced by `e : G ≃* H`. -/
def rankGraphAtIso (e : G ≃* H) (d : ℕ) :
    Group.rankGraphAt G d ≃g Group.rankGraphAt H d where
  toEquiv := e.toEquiv
  map_rel_iff' := e.rankGraphAt_adj_iff d _ _

@[simp, grind =] theorem rankGraphAtIso_apply (e : G ≃* H) (d : ℕ) (x : G) :
    e.rankGraphAtIso d x = e x := rfl
@[simp, grind =] theorem rankGraphAtIso_symm_apply (e : G ≃* H) (d : ℕ) (y : H) :
    (e.rankGraphAtIso d).symm y = e.symm y := rfl

/-- Graph isomorphism `Group.nonIsolatedRankGraphAt G d ≃g Group.nonIsolatedRankGraphAt H d`
induced by `e : G ≃* H`. -/
def nonIsolatedRankGraphAtIso (e : G ≃* H) (d : ℕ) :
    Group.nonIsolatedRankGraphAt G d ≃g Group.nonIsolatedRankGraphAt H d where
  toFun x := ⟨e x.1, (e.isNonIsolatedInRankGraphAt_iff d x.1).mpr x.2⟩
  invFun y := ⟨e.symm y.1, (e.symm.isNonIsolatedInRankGraphAt_iff d y.1).mpr y.2⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_rel_iff' := e.rankGraphAt_adj_iff d _ _

@[simp, grind =] theorem nonIsolatedRankGraphAtIso_apply_val (e : G ≃* H) (d : ℕ)
    (x : {g : G // Group.IsNonIsolatedInRankGraphAt G d g}) :
    (e.nonIsolatedRankGraphAtIso d x : H) = e x.1 := rfl
@[simp, grind =] theorem nonIsolatedRankGraphAtIso_symm_apply_val (e : G ≃* H) (d : ℕ)
    (y : {h : H // Group.IsNonIsolatedInRankGraphAt H d h}) :
    ((e.nonIsolatedRankGraphAtIso d).symm y : G) = e.symm y.1 := rfl

/-- Isomorphic groups have equivalent preconnectedness of $\Delta_d(G)$. -/
theorem preconnected_nonIsolatedRankGraphAt_iff (e : G ≃* H) (d : ℕ) :
    (Group.nonIsolatedRankGraphAt G d).Preconnected ↔
      (Group.nonIsolatedRankGraphAt H d).Preconnected :=
  let iso := e.nonIsolatedRankGraphAtIso d
  ⟨fun h u v ↦ by simpa using (h (iso.symm u) (iso.symm v)).map iso.toHom,
   fun h u v ↦ by simpa using (h (iso u) (iso v)).map iso.symm.toHom⟩

/-- Isomorphic groups have equivalent connectedness of $\Delta_d(G)$. -/
theorem connected_nonIsolatedRankGraphAt_iff (e : G ≃* H) (d : ℕ) :
    (Group.nonIsolatedRankGraphAt G d).Connected ↔
      (Group.nonIsolatedRankGraphAt H d).Connected := by
  rw [SimpleGraph.connected_iff, SimpleGraph.connected_iff,
    e.preconnected_nonIsolatedRankGraphAt_iff d]
  exact and_congr_right fun _ ↦ (e.nonIsolatedRankGraphAtIso d).toEquiv.nonempty_congr

end MulEquiv

/-! ### Bridge to the generating graph, nonemptiness, and easy connectivity cases -/

namespace Group

section BridgeAndEasy

variable {G : Type*} [Group G]

private lemma rankGraphAt_two_adj_iff {x y : G} :
    (rankGraphAt G 2).Adj x y ↔ x ≠ y ∧ Subgroup.closure ({x, y} : Set G) = ⊤ := by
  classical
  refine ⟨fun ⟨hne, s, hx, hy, hcard, hcl⟩ ↦ ⟨hne, ?_⟩, fun ⟨hne, hcl⟩ ↦ ⟨hne, {x, y},
    by simp, by simp, Finset.card_le_two, by simpa using hcl⟩⟩
  have hsub : ({x, y} : Finset G) ⊆ s := fun z hz ↦ by
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact hx
    · exact Finset.mem_singleton.mp hz' ▸ hy
  have h2 : ({x, y} : Finset G).card = 2 := by
    rw [Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton]
  simpa [← Finset.eq_of_subset_of_card_le hsub (h2 ▸ hcard)] using hcl

/-- In any non-cyclic group `G`, non-isolation in `Group.generatingGraph G` coincides with
non-isolation in `Group.rankGraphAt G 2`. -/
theorem isNonIsolatedInGeneratingGraph_iff_rankGraphAt_two (hnc : ¬ IsCyclic G) {g : G} :
    IsNonIsolatedInGeneratingGraph g ↔ IsNonIsolatedInRankGraphAt G 2 g :=
  ⟨fun ⟨_, y, _, hne, hcl⟩ ↦ ⟨y, rankGraphAt_two_adj_iff.mpr ⟨hne, hcl⟩⟩,
   fun ⟨_, hy⟩ ↦ isNonIsolatedInGeneratingGraph_of_closure_pair_of_not_isCyclic hnc
     (rankGraphAt_two_adj_iff.mp hy).2⟩

variable (G) in
/-- In any non-cyclic group `G`, `Group.nonIsolatedGeneratingGraph G` is canonically isomorphic
to `Group.nonIsolatedRankGraphAt G 2`. -/
def nonIsolatedGeneratingGraphIsoRankGraphAtTwo (hnc : ¬ IsCyclic G) :
    nonIsolatedGeneratingGraph G ≃g nonIsolatedRankGraphAt G 2 where
  toFun x := ⟨x.1, (isNonIsolatedInGeneratingGraph_iff_rankGraphAt_two hnc).mp x.2⟩
  invFun y := ⟨y.1, (isNonIsolatedInGeneratingGraph_iff_rankGraphAt_two hnc).mpr y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by
    intro x y; simp only [nonIsolatedRankGraphAt_adj, nonIsolatedGeneratingGraph_adj,
      Equiv.coe_fn_mk, rankGraphAt_two_adj_iff]

@[simp, grind =] theorem nonIsolatedGeneratingGraphIsoRankGraphAtTwo_apply_val
    (hnc : ¬ IsCyclic G) (x : {g : G // IsNonIsolatedInGeneratingGraph g}) :
    (nonIsolatedGeneratingGraphIsoRankGraphAtTwo G hnc x : G) = x.1 := rfl
@[simp, grind =] theorem nonIsolatedGeneratingGraphIsoRankGraphAtTwo_symm_apply_val
    (hnc : ¬ IsCyclic G) (y : {g : G // IsNonIsolatedInRankGraphAt G 2 g}) :
    ((nonIsolatedGeneratingGraphIsoRankGraphAtTwo G hnc).symm y : G) = y.1 := rfl

private lemma preconnected_of_universal_neighbor {d : ℕ} {g : G}
    (hadj : ∀ {u : G}, u ≠ g → (rankGraphAt G d).Adj u g) :
    (nonIsolatedRankGraphAt G d).Preconnected := fun x y ↦ by
  by_cases hxy : x = y; · exact hxy ▸ SimpleGraph.Reachable.refl _
  by_cases hxg : x.1 = g
  · exact SimpleGraph.Adj.reachable (by
      rw [nonIsolatedRankGraphAt_adj, hxg]
      exact (hadj fun h ↦ hxy (Subtype.ext (hxg.trans h.symm))).symm)
  by_cases hyg : y.1 = g
  · exact SimpleGraph.Adj.reachable (by rw [nonIsolatedRankGraphAt_adj, hyg]; exact hadj hxg)
  let w : {a : G // IsNonIsolatedInRankGraphAt G d a} := ⟨g, ⟨x.1, (hadj hxg).symm⟩⟩
  exact (SimpleGraph.Adj.reachable (u := x) (v := w) (hadj hxg)).trans
    (SimpleGraph.Adj.reachable (u := w) (v := y) (hadj hyg).symm)

/-- For every cyclic group `G` and every `d : ℕ`, `Group.nonIsolatedRankGraphAt G d` is
preconnected. -/
theorem preconnected_nonIsolatedRankGraphAt_of_isCyclic [IsCyclic G] (d : ℕ) :
    (nonIsolatedRankGraphAt G d).Preconnected := fun x y ↦ by
  classical
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp ‹IsCyclic G›
  exact preconnected_of_universal_neighbor (g := g) (fun {u} hu ↦
    ⟨hu, {u, g}, by simp, by simp, Finset.card_le_two.trans x.2.two_le,
      eq_top_iff.mpr <| hg ▸ Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp))⟩) x y

/-- For every group `G`, preconnectedness of `Group.nonIsolatedGeneratingGraph G` is equivalent
to preconnectedness of `Group.nonIsolatedRankGraphAt G 2`. -/
theorem preconnected_nonIsolatedGeneratingGraph_iff_rankGraphAt_two :
    (nonIsolatedGeneratingGraph G).Preconnected ↔ (nonIsolatedRankGraphAt G 2).Preconnected := by
  by_cases hcyc : IsCyclic G
  · exact ⟨fun _ ↦ preconnected_nonIsolatedRankGraphAt_of_isCyclic 2, fun _ ↦
      SimpleGraph.preconnected_of_ediam_ne_top
        (ne_top_of_le_ne_top (by decide) ediam_nonIsolatedGeneratingGraph_le_two_of_isCyclic)⟩
  · let iso := nonIsolatedGeneratingGraphIsoRankGraphAtTwo G hcyc
    exact ⟨fun h u v ↦ by simpa using (h (iso.symm u) (iso.symm v)).map iso.toHom,
      fun h u v ↦ by simpa using (h (iso u) (iso v)).map iso.symm.toHom⟩

/-- `Group.nonIsolatedRankGraphAt G d` is nonempty iff `2 ≤ d`, `G` is nontrivial, and `G` is
`d`-generated. -/
theorem nonempty_nonIsolatedRankGraphAt_iff {d : ℕ} :
    Nonempty {g : G // IsNonIsolatedInRankGraphAt G d g} ↔
      2 ≤ d ∧ Nontrivial G ∧ IsDGenerated G d := by
  classical
  refine ⟨fun ⟨⟨g, hg⟩⟩ ↦ ⟨hg.two_le, hg.nontrivial, hg.isDGenerated⟩,
    fun ⟨hd, hnt, s, hcard, hcl⟩ ↦ ?_⟩
  by_cases h2 : 2 ≤ s.card
  · obtain ⟨x, hx, y, hy, hne⟩ := Finset.one_lt_card.mp (Nat.lt_of_lt_of_le (by decide) h2)
    exact ⟨⟨x, y, hne, s, hx, hy, hcard, hcl⟩⟩
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (show s.card ≤ 1 by omega) with h0 | h1
    · rw [Finset.card_eq_zero.mp h0, Finset.coe_empty, Subgroup.closure_empty] at hcl
      obtain ⟨x, y, hne⟩ := hnt.exists_pair_ne
      exact absurd ((Subgroup.mem_bot.mp (hcl.symm ▸ Subgroup.mem_top x)).trans
        (Subgroup.mem_bot.mp (hcl.symm ▸ Subgroup.mem_top y)).symm) hne
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
      obtain ⟨b, hba⟩ := exists_ne a
      exact ⟨⟨a, b, hba.symm, {a, b}, by simp, by simp, Finset.card_le_two.trans hd,
        eq_top_iff.mpr <| hcl ▸ Subgroup.closure_mono (by simp)⟩⟩

/-- When `Group.rank G < d`, `Group.nonIsolatedRankGraphAt G d` is preconnected (of diameter at
most `2`). -/
theorem preconnected_nonIsolatedRankGraphAt_of_rank_lt [Group.FG G] {d : ℕ}
    (hlt : Group.rank G < d) : (nonIsolatedRankGraphAt G d).Preconnected := fun x y ↦ by
  classical
  have hnt : Nontrivial G := x.2.nontrivial
  obtain ⟨s, hscard, hscl⟩ := Group.rank_spec G
  obtain ⟨g, hgs⟩ : s.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; rintro rfl
    rw [Finset.coe_empty, Subgroup.closure_empty] at hscl
    obtain ⟨a, b, hne⟩ := hnt.exists_pair_ne
    exact hne ((Subgroup.mem_bot.mp (hscl.symm ▸ Subgroup.mem_top a)).trans
      (Subgroup.mem_bot.mp (hscl.symm ▸ Subgroup.mem_top b)).symm)
  exact preconnected_of_universal_neighbor (g := g) (fun {u} hu ↦
    ⟨hu, insert u s, Finset.mem_insert_self u s, Finset.mem_insert_of_mem hgs,
      (Finset.card_insert_le u s).trans (by omega), eq_top_iff.mpr <| hscl ▸
        Subgroup.closure_mono (Finset.coe_subset.mpr (Finset.subset_insert u s))⟩) x y

/-- When `G` is nontrivial, `2 ≤ d`, and `Group.rank G < d`, `Group.nonIsolatedRankGraphAt G d`
is connected. -/
theorem connected_nonIsolatedRankGraphAt_of_rank_lt [Group.FG G] [Nontrivial G] {d : ℕ}
    (hd : 2 ≤ d) (hlt : Group.rank G < d) : (nonIsolatedRankGraphAt G d).Connected :=
  have : Nonempty {g : G // IsNonIsolatedInRankGraphAt G d g} :=
    nonempty_nonIsolatedRankGraphAt_iff.mpr
      ⟨hd, inferInstance, isDGenerated_iff_rank_le.mpr hlt.le⟩
  ⟨preconnected_nonIsolatedRankGraphAt_of_rank_lt hlt⟩

end BridgeAndEasy

/-! ### Canonical Open Conjecture: Connectedness of the Generating Graph -/

/-- **Generating Graph Connectedness Conjecture** (Breuer–Guralnick–Kantor / Lucchini–Maróti):
the non-isolated generating graph $\Delta(G)$ is preconnected for every finite group `G`. -/
def GeneratingGraphConnectedConjecture : Prop :=
  ∀ (G : Type) [Group G] [Finite G], (nonIsolatedGeneratingGraph G).Preconnected

theorem generatingGraphConnectedConjecture_def :
    GeneratingGraphConnectedConjecture =
      ∀ (G : Type) [Group G] [Finite G], (nonIsolatedGeneratingGraph G).Preconnected := rfl

/-- Equivalent formulation of `Group.GeneratingGraphConnectedConjecture` in terms of
`Group.nonIsolatedRankGraphAt G 2`. -/
theorem generatingGraphConnectedConjecture_iff :
    GeneratingGraphConnectedConjecture ↔
      ∀ (G : Type) [Group G] [Finite G], (nonIsolatedRankGraphAt G 2).Preconnected :=
  forall_congr' fun G ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
    preconnected_nonIsolatedGeneratingGraph_iff_rankGraphAt_two (G := G)

/-- Universe-polymorphic form of `Group.GeneratingGraphConnectedConjecture`: transporting along
`Finite.equivFin G` yields preconnectedness in any universe `Type u`. -/
theorem GeneratingGraphConnectedConjecture.preconnected (h : GeneratingGraphConnectedConjecture)
    (G : Type*) [Group G] [Finite G] : (nonIsolatedGeneratingGraph G).Preconnected := by
  let e : G ≃ Fin (Nat.card G) := Finite.equivFin G
  let _ : Group (Fin (Nat.card G)) := e.symm.group
  exact ((e.symm.mulEquiv).preconnected_nonIsolatedGeneratingGraph_iff).mp (h (Fin (Nat.card G)))

/-! ### standard Lean axioms Connectivity Reductions -/

section FrattiniAndQuotient

variable {G : Type*} [Group G]

private lemma closure_image_mk'_eq_top_iff_sup {N : Subgroup G} [N.Normal] (S : Set G) :
    Subgroup.closure (QuotientGroup.mk' N '' S) = ⊤ ↔ Subgroup.closure S ⊔ N = ⊤ := by
  rw [← MonoidHom.map_closure]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hc := congrArg (Subgroup.comap (QuotientGroup.mk' N)) h
    rwa [QuotientGroup.comap_map_mk', Subgroup.comap_top, sup_comm] at hc
  · have hm := congrArg (Subgroup.map (QuotientGroup.mk' N)) h
    rwa [Subgroup.map_sup, QuotientGroup.map_mk'_self, sup_bot_eq,
      Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective N)] at hm

private lemma closure_eq_top_of_quotient_of_le_frattini [Group.FG G] {N : Subgroup G} [N.Normal]
    (hN : N ≤ frattini G) {S : Set G}
    (hq : Subgroup.closure (QuotientGroup.mk' N '' S) = ⊤) : Subgroup.closure S = ⊤ := by
  have : IsCoatomic (Subgroup G) := PaperLib.Group.FG.isCoatomic_subgroup G
  exact frattini_nongenerating <| eq_top_iff.mpr <|
    (closure_image_mk'_eq_top_iff_sup (N := N) S).mp hq ▸ sup_le_sup_left hN _

private lemma rankGraphAt_adj_of_quotient_of_le_frattini [Group.FG G] {N : Subgroup G} [N.Normal]
    (hN : N ≤ frattini G) {d : ℕ} {x y : G}
    (h : (rankGraphAt (G ⧸ N) d).Adj (QuotientGroup.mk' N x) (QuotientGroup.mk' N y)) :
    (rankGraphAt G d).Adj x y := by
  classical
  obtain ⟨hne, s', hx', hy', hcard, hcl⟩ := h
  let π := QuotientGroup.mk' N
  let lift : G ⧸ N → G := fun q ↦
    if q = π x then x else if q = π y then y else (QuotientGroup.mk'_surjective N q).choose
  have hlift : ∀ q, π (lift q) = q := fun q ↦ by
    dsimp only [lift]; split_ifs with h1 h2
    · exact h1.symm
    · exact h2.symm
    · exact (QuotientGroup.mk'_surjective N q).choose_spec
  have hy_eq : lift (π y) = y := by
    dsimp only [lift]; split_ifs with h1 h2
    · exact absurd h1.symm hne
    · rfl
    · exact absurd rfl h2
  refine ⟨fun hxy ↦ hne (congrArg π hxy), s'.image lift,
    Finset.mem_image.mpr ⟨π x, hx', by simp [lift]⟩,
    Finset.mem_image.mpr ⟨π y, hy', hy_eq⟩,
    Finset.card_image_le.trans hcard, closure_eq_top_of_quotient_of_le_frattini hN ?_⟩
  have hImg : QuotientGroup.mk' N '' ((s'.image lift : Finset G) : Set G) = (s' : Set (G ⧸ N)) := by
    rw [Finset.coe_image, ← Set.image_comp, show QuotientGroup.mk' N ∘ lift = id from funext hlift,
      Set.image_id]
  rwa [hImg]

private lemma isNonIsolatedInRankGraphAt_of_surjective {H : Type*} [Group H] [Nontrivial H]
    (φ : G →* H) (hsurj : Function.Surjective φ) {d : ℕ} {x : G}
    (hx : IsNonIsolatedInRankGraphAt G d x) : IsNonIsolatedInRankGraphAt H d (φ x) := by
  classical
  have hd : 2 ≤ d := hx.two_le
  obtain ⟨_, _, s, hxs, _, hcard, hcl⟩ := hx
  let s' := s.image φ
  have hcl' : Subgroup.closure (s' : Set H) = ⊤ := by
    rw [Finset.coe_image, ← MonoidHom.map_closure, hcl, Subgroup.map_top_of_surjective _ hsurj]
  by_cases hex : ∃ q ∈ s', q ≠ φ x
  · obtain ⟨q, hqs', hne⟩ := hex
    exact ⟨q, hne.symm, s', Finset.mem_image_of_mem φ hxs, hqs',
      Finset.card_image_le.trans hcard, hcl'⟩
  · push Not at hex
    obtain ⟨q, hqne⟩ := exists_ne (φ x)
    refine ⟨q, hqne.symm, {φ x, q}, Finset.mem_insert_self _ _,
      Finset.mem_insert_of_mem (Finset.mem_singleton_self _), Finset.card_le_two.trans hd,
      eq_top_iff.mpr <| hcl' ▸ Subgroup.closure_mono fun z hz ↦ ?_⟩
    rw [Finset.coe_insert, Finset.coe_singleton]; exact Or.inl (hex z hz)

private lemma nontrivial_quotient_of_le_frattini [Group.FG G] [Nontrivial G] {N : Subgroup G}
    [N.Normal] (hN : N ≤ frattini G) : Nontrivial (G ⧸ N) := by
  have : IsCoatomic (Subgroup G) := PaperLib.Group.FG.isCoatomic_subgroup G
  obtain ⟨M, hM, _⟩ := (eq_top_or_exists_le_coatom (⊥ : Subgroup G)).resolve_left bot_ne_top
  have hNne : N ≠ ⊤ := fun htop ↦ hM.1 (eq_top_iff.mpr (htop ▸ hN.trans (frattini_le_coatom hM)))
  rw [nontrivial_iff_exists_ne 1]
  obtain ⟨g, hg⟩ : ∃ g : G, g ∉ N := by
    by_contra! hall; exact hNne (eq_top_iff.mpr fun g _ ↦ hall g)
  exact ⟨QuotientGroup.mk' N g, fun h ↦ hg ((QuotientGroup.eq_one_iff g).mp h)⟩

private lemma lift_walk_of_le_frattini [Group.FG G] {N : Subgroup G} [N.Normal]
    (hN : N ≤ frattini G) {d : ℕ} :
    ∀ {u' v' : G ⧸ N} (p : (rankGraphAt (G ⧸ N) d).Walk u' v'), 0 < p.length →
      ∀ (x y : G), QuotientGroup.mk' N x = u' → QuotientGroup.mk' N y = v' →
        (rankGraphAt G d).Reachable x y
  | _, _, .nil, hpos, _, _, _, _ => (Nat.lt_irrefl 0 hpos).elim
  | _, _, .cons hxy .nil, _, x, y, hx, hy =>
    SimpleGraph.Adj.reachable <| rankGraphAt_adj_of_quotient_of_le_frattini hN (by rwa [hx, hy])
  | _, _, .cons (v := z') hxz (.cons hzw p), _, x, y, hx, hy => by
    obtain ⟨z, hz⟩ := QuotientGroup.mk'_surjective N z'
    exact (SimpleGraph.Adj.reachable <|
        rankGraphAt_adj_of_quotient_of_le_frattini hN (by rwa [hx, hz])).trans
      (lift_walk_of_le_frattini hN (.cons hzw p) (Nat.succ_pos _) z y hz hy)

private lemma reachable_of_quotient_of_le_frattini [Group.FG G] {N : Subgroup G} [N.Normal]
    (hN : N ≤ frattini G) {d : ℕ} {x y : G}
    (hxq : IsNonIsolatedInRankGraphAt (G ⧸ N) d (QuotientGroup.mk' N x))
    (hreach : (rankGraphAt (G ⧸ N) d).Reachable (QuotientGroup.mk' N x) (QuotientGroup.mk' N y)) :
    (rankGraphAt G d).Reachable x y := by
  obtain ⟨p⟩ := hreach
  by_cases hp : 0 < p.length
  · exact lift_walk_of_le_frattini hN p hp x y rfl rfl
  · have hqeq := SimpleGraph.Walk.eq_of_length_eq_zero (Nat.eq_zero_of_not_pos hp)
    obtain ⟨q, hq⟩ := hxq
    obtain ⟨z, hz⟩ := QuotientGroup.mk'_surjective N q
    exact (SimpleGraph.Adj.reachable <|
        rankGraphAt_adj_of_quotient_of_le_frattini hN (hz.symm ▸ hq)).trans
      (SimpleGraph.Adj.reachable <|
        rankGraphAt_adj_of_quotient_of_le_frattini hN (hqeq ▸ hz.symm ▸ hq.symm))

private lemma preconnected_nonIsolatedRankGraphAt_of_quotient_of_le_frattini [Group.FG G]
    {N : Subgroup G} [N.Normal] (hN : N ≤ frattini G) {d : ℕ}
    (h : (nonIsolatedRankGraphAt (G ⧸ N) d).Preconnected) :
    (nonIsolatedRankGraphAt G d).Preconnected := fun x y ↦ by
  have : Nontrivial G := x.2.nontrivial
  have : Nontrivial (G ⧸ N) := nontrivial_quotient_of_le_frattini hN
  let mk (z : {g : G // IsNonIsolatedInRankGraphAt G d g}) :
      {q : G ⧸ N // IsNonIsolatedInRankGraphAt (G ⧸ N) d q} :=
    ⟨QuotientGroup.mk' N z.1, isNonIsolatedInRankGraphAt_of_surjective (QuotientGroup.mk' N)
      (QuotientGroup.mk'_surjective N) z.2⟩
  exact reachable_nonIsolatedRankGraphAt_iff.mpr <| reachable_of_quotient_of_le_frattini hN
    (mk x).2 (reachable_nonIsolatedRankGraphAt_iff.mp (h (mk x) (mk y)))

/-- **Frattini connectedness lifting** for $\Gamma_d(G)$: if $\Gamma_d(G / \Phi(G))$ is connected
for a finite group `G`, then $\Gamma_d(G)$ is connected. -/
theorem connected_rankGraphAt_of_quotient_frattini [Finite G] {d : ℕ}
    (h : (rankGraphAt (G ⧸ frattini G) d).Connected) : (rankGraphAt G d).Connected := by
  have : Nonempty G := ⟨1⟩
  refine ⟨fun x y ↦ ?_⟩
  by_cases hsub : Subsingleton (G ⧸ frattini G)
  · have hΦ : frattini G = ⊤ := eq_top_iff.mpr fun g _ ↦
      (QuotientGroup.eq_one_iff g).mp (Subsingleton.elim _ _)
    have : IsCoatomic (Subgroup G) := PaperLib.Group.FG.isCoatomic_subgroup G
    have hbot : (⊥ : Subgroup G) = ⊤ := by
      by_contra hne
      obtain ⟨M, hM, _⟩ := (eq_top_or_exists_le_coatom (⊥ : Subgroup G)).resolve_left hne
      exact hM.1 (eq_top_iff.mpr (hΦ ▸ frattini_le_coatom hM))
    have hxy : x = y := (Subgroup.mem_bot.mp (hbot.symm ▸ Subgroup.mem_top x)).trans
      (Subgroup.mem_bot.mp (hbot.symm ▸ Subgroup.mem_top y)).symm
    exact hxy ▸ SimpleGraph.Reachable.refl _
  · have : Nontrivial (G ⧸ frattini G) := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨q, hqne⟩ := exists_ne (QuotientGroup.mk' (frattini G) x)
    obtain ⟨p⟩ := h.preconnected (QuotientGroup.mk' (frattini G) x) q
    have hxq : IsNonIsolatedInRankGraphAt (G ⧸ frattini G) d (QuotientGroup.mk' (frattini G) x) :=
      match p with | .nil => absurd rfl hqne.symm | .cons hadj _ => ⟨_, hadj⟩
    exact reachable_of_quotient_of_le_frattini le_rfl hxq (h.preconnected _ _)

/-- **Frattini preconnectedness lifting** for $\Delta_d(G)$: if $\Delta_d(G / \Phi(G))$ is
preconnected for a finite group `G`, then $\Delta_d(G)$ is preconnected. -/
theorem preconnected_nonIsolatedRankGraphAt_of_quotient_frattini [Finite G] {d : ℕ}
    (h : (nonIsolatedRankGraphAt (G ⧸ frattini G) d).Preconnected) :
    (nonIsolatedRankGraphAt G d).Preconnected :=
  preconnected_nonIsolatedRankGraphAt_of_quotient_of_le_frattini le_rfl h

private lemma lift_walk_quotient_normal [Finite G] {M : Subgroup G} [M.Normal] {d : ℕ} :
    ∀ {u v : G ⧸ M}, (rankGraphAt (G ⧸ M) d).Walk u v →
      ∀ x : G, QuotientGroup.mk' M x = u → IsNonIsolatedInRankGraphAt G d x →
        ∃ z : G, QuotientGroup.mk' M z = v ∧ (rankGraphAt G d).Reachable x z
  | _, _, .nil, x, hx, _ => ⟨x, hx, SimpleGraph.Reachable.refl _⟩
  | _, _, .cons (u := u) (v := w) huw p, x, hx, hxni => by
    classical
    have hd : 2 ≤ d := two_le_of_rankGraphAt_adj huw
    obtain ⟨hne_uw, f', hf'0, hf'1, hf'cl⟩ := (rankGraphAt_adj_iff_exists_fin hd).mp huw
    choose lift hlift using QuotientGroup.mk'_surjective M
    let g : Fin (d - 1) → G := fun i ↦ lift (f' ⟨i.1 + 1, by omega⟩)
    have himg : QuotientGroup.mk' M '' ({x} ∪ Set.range g) = Set.range f' := by
      ext q; simp only [Set.mem_image, Set.mem_union, Set.mem_singleton_iff, Set.mem_range]
      refine ⟨?_, ?_⟩
      · rintro ⟨a, rfl | ⟨i, rfl⟩, rfl⟩
        · exact ⟨⟨0, by omega⟩, hf'0.trans hx.symm⟩
        · exact ⟨⟨i.1 + 1, by omega⟩, (hlift _).symm⟩
      · rintro ⟨j, rfl⟩
        by_cases hj : j.1 = 0
        · exact ⟨x, Or.inl rfl, hx.trans (hf'0.symm.trans (congrArg f' (Fin.ext hj.symm)))⟩
        · refine ⟨g ⟨j.1 - 1, by omega⟩, Or.inr ⟨⟨j.1 - 1, by omega⟩, rfl⟩, ?_⟩
          have hsub : j.1 - 1 + 1 = j.1 := by omega
          simpa [g, hsub] using hlift (f' j)
    have hsup : Subgroup.closure ({x} ∪ Set.range g) ⊔ M = ⊤ :=
      (closure_image_mk'_eq_top_iff_sup (N := M) _).mp (himg.symm ▸ hf'cl)
    obtain ⟨n, hn⟩ := exists_lift_generators_of_minRelGenerators_le M {x}
      ((minRelGenerators_le_iff {x} (d - 1)).mpr hxni.isRelativelyDGenerated) hsup
    let x₁ := g ⟨0, by omega⟩ * (n ⟨0, by omega⟩ : G)
    have hx₁_mk : QuotientGroup.mk' M x₁ = w := by
      simp only [x₁, map_mul, QuotientGroup.mk'_apply,
        (QuotientGroup.eq_one_iff _).mpr (n ⟨0, by omega⟩).2, mul_one, g]
      exact (hlift _).trans hf'1
    have hx_ne : x ≠ x₁ := fun h ↦
      hne_uw (hx.symm.trans ((congrArg (QuotientGroup.mk' M) h).trans hx₁_mk))
    let s₁ : Finset G := insert x (Finset.univ.image fun i : Fin (d - 1) ↦ g i * (n i : G))
    have hadj : (rankGraphAt G d).Adj x x₁ := by
      refine ⟨hx_ne, s₁, Finset.mem_insert_self _ _,
        Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩),
        (Finset.card_insert_le _ _).trans (by
          have := Finset.card_image_le (s := (Finset.univ : Finset (Fin (d - 1))))
            (f := fun i ↦ g i * (n i : G))
          simp only [Finset.card_univ, Fintype.card_fin] at this; omega), ?_⟩
      simpa [s₁, Finset.coe_insert, Finset.coe_image] using hn
    obtain ⟨z, hz_mk, hz_reach⟩ := lift_walk_quotient_normal p x₁ hx₁_mk ⟨x, hadj.symm⟩
    exact ⟨z, hz_mk, (SimpleGraph.Adj.reachable hadj).trans hz_reach⟩

/-- **Quotient walk lifting**: if `M ⊴ G` in a finite group `G`, `x` is non-isolated in
$\Gamma_d(G)$, and `xM` is reachable from `yM` in $\Gamma_d(G / M)$, then `x` is reachable from
`y * m` in $\Gamma_d(G)$ for some `m ∈ M`. -/
theorem exists_mul_mem_reachable_of_quotient [Finite G] {M : Subgroup G} [M.Normal] {d : ℕ}
    {x y : G} (hx : IsNonIsolatedInRankGraphAt G d x)
    (hreach : (rankGraphAt (G ⧸ M) d).Reachable (x : G ⧸ M) (y : G ⧸ M)) :
    ∃ m ∈ M, (rankGraphAt G d).Reachable x (y * m) := by
  obtain ⟨p⟩ := hreach
  obtain ⟨z, hz_mk, hz_reach⟩ := lift_walk_quotient_normal p x rfl hx
  exact ⟨y⁻¹ * z, QuotientGroup.eq.mp hz_mk.symm, by simpa [mul_inv_cancel_left] using hz_reach⟩

/-- Non-isolated version of `Group.exists_mul_mem_reachable_of_quotient`: lifts quotient
reachability directly to `Group.nonIsolatedRankGraphAt G d`. -/
theorem exists_mul_mem_reachable_nonIsolated_of_quotient [Finite G] {M : Subgroup G} [M.Normal]
    {d : ℕ} {x : {g : G // IsNonIsolatedInRankGraphAt G d g}} {y : G}
    (hreach : (rankGraphAt (G ⧸ M) d).Reachable (x.1 : G ⧸ M) (y : G ⧸ M)) :
    ∃ m ∈ M, ∃ hm : IsNonIsolatedInRankGraphAt G d (y * m),
      (nonIsolatedRankGraphAt G d).Reachable x ⟨y * m, hm⟩ := by
  obtain ⟨m, hmM, hxy⟩ := exists_mul_mem_reachable_of_quotient x.2 hreach
  have hni : ∀ {z : G}, (rankGraphAt G d).Reachable z x.1 → IsNonIsolatedInRankGraphAt G d z := by
    rintro z ⟨p⟩; cases p with
    | nil => exact x.2
    | cons hadj _ => exact ⟨_, hadj⟩
  exact ⟨m, hmM, hni hxy.symm, reachable_nonIsolatedRankGraphAt_iff.mpr hxy⟩

end FrattiniAndQuotient

/-! ### Conjugacy-class reachability in the rank graph -/

section Conjugacy

variable {G : Type*} [Group G]

/-- Non-isolation in `Group.rankGraphAt G d` is invariant under conjugation. -/
theorem IsNonIsolatedInRankGraphAt.conj {d : ℕ} {g : G} (hg : IsNonIsolatedInRankGraphAt G d g)
    (z : G) : IsNonIsolatedInRankGraphAt G d (z⁻¹ * g * z) := by
  simpa [MulAut.conj_apply] using ((MulAut.conj z⁻¹).isNonIsolatedInRankGraphAt_iff d g).mpr hg

/-- **Conjugacy-class reachability**: for any non-isolated vertex `g` of $\Gamma_d(G)$ and any
`z : G`, `g` and `z⁻¹ * g * z` lie in the same connected component of
`Group.nonIsolatedRankGraphAt G d`. -/
theorem reachable_conj_of_isNonIsolatedInRankGraphAt {d : ℕ} {g : G}
    (hg : IsNonIsolatedInRankGraphAt G d g) (z : G) :
    (nonIsolatedRankGraphAt G d).Reachable ⟨g, hg⟩ ⟨z⁻¹ * g * z, hg.conj z⟩ := by
  rw [reachable_nonIsolatedRankGraphAt_iff]
  let Gg : Subgroup G :=
    { carrier := {a : G | (rankGraphAt G d).Reachable g (a⁻¹ * g * a)}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb ↦ by
        have h1 : (rankGraphAt G d).Reachable (b⁻¹ * g * b) (b⁻¹ * (a⁻¹ * g * a) * b) := by
          simpa [MulAut.conj_apply] using ha.map ((MulAut.conj b⁻¹).rankGraphAtIso d).toHom
        exact hb.trans ((show b⁻¹ * (a⁻¹ * g * a) * b = (a * b)⁻¹ * g * (a * b) by group) ▸ h1)
      inv_mem' := fun {a} ha ↦ by
        have h1 : (rankGraphAt G d).Reachable (a * (a⁻¹ * g * a) * a⁻¹) (a * g * a⁻¹) := by
          simpa [MulAut.conj_apply] using ha.symm.map ((MulAut.conj a).rankGraphAtIso d).toHom
        have h2 : a * (a⁻¹ * g * a) * a⁻¹ = g := by group
        have h3 : a * g * a⁻¹ = a⁻¹⁻¹ * g * a⁻¹ := by group
        rwa [h2, h3] at h1 }
  have htop : Gg = ⊤ := by
    obtain ⟨_, _, s, hgs, _, hcard, hcl⟩ := hg
    refine eq_top_iff.mpr <| hcl ▸ (Subgroup.closure_le Gg).mpr fun a has ↦ ?_
    change (rankGraphAt G d).Reachable g (a⁻¹ * g * a)
    by_cases hag : a = g
    · subst hag; simp
    · have hga : (rankGraphAt G d).Adj g a := ⟨Ne.symm hag, s, hgs, has, hcard, hcl⟩
      have ha_conj : (rankGraphAt G d).Adj a (a⁻¹ * g * a) := by
        simpa [MulAut.conj_apply] using
          ((MulAut.conj a⁻¹).rankGraphAtIso d).map_rel_iff.mpr hga.symm
      exact (SimpleGraph.Adj.reachable hga).trans (SimpleGraph.Adj.reachable ha_conj)
  exact show z ∈ Gg by rw [htop]; trivial

end Conjugacy

/-! ### Solvable normal subgroup reduction and unconditional solvable connectedness -/

section SolvableReduction

private lemma inv_crossedProjection_mul_mem {G : Type*} [Group G] {M L : Subgroup G}
    (hML : M.IsComplement' L) (g : G) : ((hML.crossedProjection g)⁻¹ : G) * g ∈ L := by
  obtain ⟨⟨m, l⟩, rfl⟩ := hML.surjective g; rw [hML.crossedProjection_mul]; simp

private lemma eq_of_le_complement {G : Type*} [Group G] {M A L : Subgroup G} [M.Normal]
    (hAL : A ≤ L) (hsup : M ⊔ A = ⊤) (hML : M.IsComplement' L) : A = L := by
  refine le_antisymm hAL fun z hz ↦ ?_
  have hmul : (M : Set G) * (A : Set G) = Set.univ := by
    rw [← Subgroup.normal_mul, hsup, Subgroup.coe_top]
  obtain ⟨m, hm, a, ha, rfl⟩ := Set.mem_mul.mp (hmul ▸ Set.mem_univ z)
  have hmL : m ∈ M ⊓ L :=
    ⟨hm, by simpa [mul_inv_cancel_right] using L.mul_mem hz (L.inv_mem (hAL ha))⟩
  simpa [Subgroup.mem_bot.mp (disjoint_iff.mp hML.disjoint ▸ hmL)] using ha

private lemma eq_of_mul_mem_complement {G : Type*} [Group G] {M L : Subgroup G}
    (hML : M.IsComplement' L) {a b : M} {g : G}
    (ha : (a : G) * g ∈ L) (hb : (b : G) * g ∈ L) : a = b := by
  have hmem : (a : G) * (b : G)⁻¹ ∈ M ⊓ L :=
    ⟨M.mul_mem a.2 (M.inv_mem b.2), by simpa [mul_assoc] using L.mul_mem ha (L.inv_mem hb)⟩
  exact Subtype.ext (mul_inv_eq_one.mp (Subgroup.mem_bot.mp (disjoint_iff.mp hML.disjoint ▸ hmem)))

private lemma coset_mul_ne_of_ne_right {G : Type*} [Group G] {M H : Subgroup G}
    (hMH : M.IsComplement' H) {a b : M} {h₁ h₂ : H} (hne : h₁ ≠ h₂) :
    (a : G) * h₁ ≠ (b : G) * h₂ := fun heq ↦ by
  have hmem : (h₁ : G) * (h₂ : G)⁻¹ ∈ M ⊓ H :=
    ⟨by rw [show (h₁ : G) * (h₂ : G)⁻¹ = (a : G)⁻¹ * (b : G) from
            eq_inv_mul_iff_mul_eq.mpr (by rw [← mul_assoc, heq, mul_inv_cancel_right])]
        exact M.mul_mem (M.inv_mem a.2) b.2, H.mul_mem h₁.2 (H.inv_mem h₂.2)⟩
  exact hne (Subtype.ext (mul_inv_eq_one.mp (Subgroup.mem_bot.mp
    (disjoint_iff.mp hMH.disjoint ▸ hmem))))

private lemma exists_isMinimalNormal_le {G : Type*} [Group G] [Finite G] {N : Subgroup G}
    [N.Normal] (hN : N ≠ ⊥) :
    ∃ M : Subgroup G, PaperLib.Subgroup.IsMinimalNormal M ∧ M ≤ N := by
  classical
  cases nonempty_fintype G
  let _ : Fintype (Subgroup G) := .ofInjective _ SetLike.coe_injective
  let S : Finset (Subgroup G) :=
    Finset.univ.filter fun K : Subgroup G ↦ K.Normal ∧ K ≠ ⊥ ∧ K ≤ N
  have hSne : S.Nonempty :=
    ⟨N, Finset.mem_filter.mpr ⟨Finset.mem_univ _, inferInstance, hN, le_rfl⟩⟩
  obtain ⟨M, hMS, hmin⟩ := Finset.exists_min_image S (fun K ↦ Nat.card K) hSne
  obtain ⟨hMn, hMbot, hMN⟩ := (Finset.mem_filter.mp hMS).2
  refine ⟨M, ⟨hMn, hMbot, fun K hKn hKM ↦ ?_⟩, hMN⟩
  by_cases hKbot : K = ⊥; · exact Or.inl hKbot
  exact Or.inr (Subgroup.eq_of_le_of_card_ge hKM
    (hmin K (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hKn, hKbot, hKM.trans hMN⟩)))

private lemma isMulCommutative_of_isMinimalNormal_of_isSolvable {G : Type*} [Group G]
    {M : Subgroup G} (hM : PaperLib.Subgroup.IsMinimalNormal M) [Group.IsSolvable M] :
    IsMulCommutative M := by
  have : M.Normal := hM.normal
  let C : Subgroup G := (_root_.commutator M).map M.subtype
  have hCn : C.Normal := ⟨fun _ hx g ↦ by
    obtain ⟨m, hm, rfl⟩ := Subgroup.mem_map.mp hx
    refine Subgroup.mem_map.mpr ⟨MulAut.conjNormal g m, ?_, MulAut.conjNormal_apply g m⟩
    have hchar : (_root_.commutator M).Characteristic := inferInstance
    exact Subgroup.characteristic_iff_map_eq.mp hchar (MulAut.conjNormal g) ▸
      Subgroup.mem_map_of_mem (MulAut.conjNormal g).toMonoidHom hm⟩
  rcases hM.eq_bot_or_eq_self hCn (Subgroup.map_subtype_le _) with hbot | hself
  · exact Subgroup.commutator_self_eq_bot_iff.mp (M.map_subtype_commutator.symm.trans hbot)
  · exfalso
    have hctop : _root_.commutator M = ⊤ := eq_top_iff.mpr fun x _ ↦ by
      obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.mp (hself.symm ▸ x.2 : (x : G) ∈ C)
      exact Subtype.ext hyx ▸ hy
    have hder : ∀ k : ℕ, Subgroup.derivedSeries M k = ⊤ := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih => rw [Subgroup.derivedSeries_succ, ih]; exact hctop
    obtain ⟨n, hn⟩ := ‹Group.IsSolvable M›.solvable
    have : Nontrivial M := (Subgroup.nontrivial_iff_ne_bot M).mpr hM.ne_bot
    exact bot_ne_top (hn.symm.trans (hder n))

private lemma mul_self_eq_one_of_natCard_gEnd_eq_two {G : Type*} [Group G] [Finite G]
    {M : Subgroup G} [M.Normal] [IsMulCommutative M]
    (hM : PaperLib.Subgroup.IsMinimalNormal M)
    (hf : let _ := M.conjugationAction; Nat.card (GEnd G (Additive M)) = 2) (m : M) :
    m * m = 1 := by
  classical
  let _ := M.conjugationAction
  let _ : Field (GEnd G (Additive M)) := hM.isIrreducibleGModule.gEndField
  let _ : Fintype (GEnd G (Additive M)) := Fintype.ofFinite _
  have hcard2 : Fintype.card (GEnd G (Additive M)) = 2 := by rwa [← Nat.card_eq_fintype_card]
  have huniv : ({0, 1} : Finset (GEnd G (Additive M))) = Finset.univ := Finset.eq_univ_of_card _
    (by rw [Finset.card_insert_of_notMem (by simp), Finset.card_singleton, hcard2])
  have h11 : (1 : GEnd G (Additive M)) + 1 = 0 := by
    have hmem : (1 : GEnd G (Additive M)) + 1 ∈ ({0, 1} : Finset (GEnd G (Additive M))) :=
      huniv.symm ▸ Finset.mem_univ _
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    exact hmem.resolve_right fun h1 ↦
      one_ne_zero (add_left_cancel (a := (1 : GEnd G (Additive M))) (by simp at h1))
  exact Additive.ofMul.injective
    (congrArg (fun φ : GEnd G (Additive M) ↦ φ.1 (Additive.ofMul m)) h11)

private lemma rankGraphAt_adj_of_insert_insert_erase {G : Type*} [Group G] {d : ℕ} (hd : 2 ≤ d)
    {a b : G} (hne : a ≠ b) (g : Fin (d - 1) → G)
    (hcl : Subgroup.closure
      ({a, b} ∪ Set.image g {i : Fin (d - 1) | i ≠ ⟨0, by omega⟩}) = ⊤) :
    (rankGraphAt G d).Adj a b := by
  classical
  let r : Finset G := (Finset.univ.erase ⟨0, by omega⟩).image g
  refine ⟨hne, insert a (insert b r), Finset.mem_insert_self _ _,
    Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), ?_, ?_⟩
  · have h1 := Finset.card_insert_le a (insert b r); have h2 := Finset.card_insert_le b r
    have hle : r.card ≤ d - 2 := by
      have h3 := Finset.card_image_le
        (s := (Finset.univ : Finset (Fin (d - 1))).erase ⟨0, by omega⟩) (f := g)
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h3
      exact h3.trans (by omega)
    omega
  · convert hcl using 2; ext z; simp [r, Set.mem_insert_iff, or_assoc]

private def cosetSubgroup {G : Type*} [Group G] {M H : Subgroup G} {d : ℕ} (h : H)
    (t : Fin (d - 1) → H) (n : M) (tuple : Fin (d - 1) → M) : Subgroup G :=
  Subgroup.closure ({(n : G) * h} ∪ Set.range (fun i ↦ (tuple i : G) * (t i : G)))

private def cosetOmega {G : Type*} [Group G] {M H : Subgroup G} {d : ℕ} (h : H)
    (t : Fin (d - 1) → H) (n : M) : Set (Fin (d - 1) → M) :=
  {tuple | cosetSubgroup h t n tuple ≠ ⊤}

private lemma cosetSubgroup_sup {G : Type*} [Group G] {M H : Subgroup G} (hMH : M.IsComplement' H)
    {d : ℕ} {h : H} {t : Fin (d - 1) → H}
    (hHgen : Subgroup.closure ({(h : G)} ∪ Set.range (fun i : Fin (d - 1) ↦ (t i : G))) = H)
    (n : M) (tuple : Fin (d - 1) → M) : M ⊔ cosetSubgroup h t n tuple = ⊤ := by
  rw [eq_top_iff, ← hMH.sup_eq_top]
  refine sup_le le_sup_left (hHgen.ge.trans ((Subgroup.closure_le _).mpr ?_))
  rintro _ (rfl | ⟨i, rfl⟩)
  · simpa [cosetSubgroup, inv_mul_cancel_left] using Subgroup.mul_mem _
      (Subgroup.mem_sup_left (M.inv_mem n.2))
      (Subgroup.mem_sup_right (Subgroup.subset_closure (Or.inl rfl) :
        (n : G) * h ∈ cosetSubgroup h t n tuple))
  · simpa [cosetSubgroup, inv_mul_cancel_left] using Subgroup.mul_mem _
      (Subgroup.mem_sup_left (M.inv_mem (tuple i).2))
      (Subgroup.mem_sup_right (Subgroup.subset_closure (Or.inr ⟨i, rfl⟩) :
        (tuple i : G) * (t i : G) ∈ cosetSubgroup h t n tuple))

private lemma cosetSubgroup_isComplement' {G : Type*} [Group G] {M H : Subgroup G} [M.Normal]
    [IsMulCommutative M] (hM : PaperLib.Subgroup.IsMinimalNormal M) (hMH : M.IsComplement' H)
    {d : ℕ} {h : H} {t : Fin (d - 1) → H}
    (hHgen : Subgroup.closure ({(h : G)} ∪ Set.range (fun i : Fin (d - 1) ↦ (t i : G))) = H)
    {n : M} {tuple : Fin (d - 1) → M} (hne : cosetSubgroup h t n tuple ≠ ⊤) :
    M.IsComplement' (cosetSubgroup h t n tuple) := by
  have hsup := cosetSubgroup_sup hMH hHgen n tuple
  rcases hM.eq_bot_or_eq_self (PaperLib.Subgroup.normal_inf_of_normal_comm_of_sup_eq_top hsup)
    inf_le_left with hbot | hself
  · exact Subgroup.isLocalComplement_top_iff.mp ⟨hbot, hsup⟩
  · exact absurd (by rw [← hsup, sup_eq_right.mpr (inf_eq_left.mp hself)]) hne

private lemma cosetSubgroup_adj {G : Type*} [Group G] {M H : Subgroup G} (hMH : M.IsComplement' H)
    {d : ℕ} (hd : 2 ≤ d) {h : H} {t : Fin (d - 1) → H} (ht0 : t ⟨0, by omega⟩ ≠ h)
    {n : M} {tuple : Fin (d - 1) → M} (htop : cosetSubgroup h t n tuple = ⊤) :
    (rankGraphAt G d).Adj ((n : G) * h) ((tuple ⟨0, by omega⟩ : G) * (t ⟨0, by omega⟩ : G)) :=
  rankGraphAt_adj_of_insert_insert_erase hd (coset_mul_ne_of_ne_right hMH ht0.symm)
    (fun i ↦ (tuple i : G) * (t i : G)) <| eq_top_iff.mpr <| by
      rw [← htop, cosetSubgroup, Subgroup.closure_le]; rintro _ (rfl | ⟨i, rfl⟩)
      · exact Subgroup.subset_closure (Or.inl (Or.inl rfl))
      · by_cases hi : i = ⟨0, by omega⟩
        · rw [hi]; exact Subgroup.subset_closure (Or.inl (Or.inr rfl))
        · exact Subgroup.subset_closure (Or.inr ⟨i, hi, rfl⟩)

private lemma coset_gEnd_eq_two_and_witness {G : Type*} [Group G] [Finite G]
    {M H : Subgroup G} [M.Normal] [IsMulCommutative M]
    (hM : PaperLib.Subgroup.IsMinimalNormal M)
    (hMH : M.IsComplement' H) {d : ℕ} (hd : 2 ≤ d) {h : H} (t : Fin (d - 1) → H)
    (ht0 : t ⟨0, by omega⟩ ≠ h)
    (hHgen : Subgroup.closure ({(h : G)} ∪ Set.range (fun i : Fin (d - 1) ↦ (t i : G))) = H)
    {n₁ n₂ : M} (hx₁ : IsNonIsolatedInRankGraphAt G d ((n₁ : G) * h))
    (hx₂ : IsNonIsolatedInRankGraphAt G d ((n₂ : G) * h))
    (hnot_reach : ¬ (rankGraphAt G d).Reachable ((n₁ : G) * h) ((n₂ : G) * h)) :
    (let _ := M.conjugationAction; Nat.card (GEnd G (Additive M)) = 2) ∧
    Nat.card (cosetOmega h t n₂) * 2 = (Nat.card M) ^ (d - 1) ∧
    Disjoint (cosetOmega h t n₁) (cosetOmega h t n₂) ∧
    ∃ v ∈ cosetOmega h t n₁, cosetSubgroup h t n₂ v = ⊤ := by
  classical
  let _ := M.conjugationAction
  let _ : Field (GEnd G (Additive M)) := hM.isIrreducibleGModule.gEndField
  have hΩ_equiv : ∀ n : M,
      cosetOmega h t n ≃ {L : Subgroup G // M.IsComplement' L ∧ {(n : G) * h} ⊆ (L : Set G)} :=
    fun n ↦
      { toFun := fun p ↦ ⟨cosetSubgroup h t n p.1, cosetSubgroup_isComplement' hM hMH hHgen p.2,
          Set.singleton_subset_iff.mpr (Subgroup.subset_closure (Or.inl rfl))⟩
        invFun := fun L ↦ ⟨fun i ↦ (L.2.1.crossedProjection (t i : G))⁻¹, fun htop ↦ by
          have hle : cosetSubgroup h t n (fun i ↦ (L.2.1.crossedProjection (t i : G))⁻¹) ≤ L.1 :=
            (Subgroup.closure_le _).mpr <| by
              rintro _ (rfl | ⟨i, rfl⟩); · exact L.2.2 rfl
              · exact inv_crossedProjection_mul_mem L.2.1 (t i : G)
          exact hM.ne_bot
            (Subgroup.isComplement'_top_right.mp ((eq_top_iff.mpr (htop ▸ hle)) ▸ L.2.1))⟩
        left_inv := fun p ↦ Subtype.ext <| funext fun i ↦
          eq_of_mul_mem_complement (cosetSubgroup_isComplement' hM hMH hHgen p.2) (g := (t i : G))
            (inv_crossedProjection_mul_mem (cosetSubgroup_isComplement' hM hMH hHgen p.2) (t i : G))
            (Subgroup.subset_closure (Or.inr ⟨i, rfl⟩))
        right_inv := fun L ↦ Subtype.ext <| eq_of_le_complement
          ((Subgroup.closure_le _).mpr <| by
            rintro _ (rfl | ⟨i, rfl⟩); · exact L.2.2 rfl
            · exact inv_crossedProjection_mul_mem L.2.1 (t i : G))
          (cosetSubgroup_sup hMH hHgen n _) L.2.1 }
  have hunion : cosetOmega h t n₁ ∪ cosetOmega h t n₂ = Set.univ := by
    ext tuple; simp only [Set.mem_union, Set.mem_univ, iff_true]
    by_contra hneither; push Not at hneither
    exact hnot_reach ((SimpleGraph.Adj.reachable
        (cosetSubgroup_adj hMH hd ht0 (not_not.mp hneither.1))).trans
      (SimpleGraph.Adj.reachable (cosetSubgroup_adj hMH hd ht0 (not_not.mp hneither.2))).symm)
  cases nonempty_fintype G
  have hcard_fun : Nat.card (Fin (d - 1) → M) = (Nat.card M) ^ (d - 1) := by
    rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Fin (d - 1)), Fintype.card_fin]
  have hne_univ : ∀ {n : M}, IsNonIsolatedInRankGraphAt G d ((n : G) * h) →
      Nat.card (cosetOmega h t n) < (Nat.card M) ^ (d - 1) := fun {n} hni ↦ by
    have hsup : Subgroup.closure ({(n : G) * h} ∪ Set.range (fun i : Fin (d - 1) ↦ (t i : G))) ⊔ M =
        ⊤ := by simpa [cosetSubgroup, sup_comm] using cosetSubgroup_sup hMH hHgen n (fun _ ↦ 1)
    obtain ⟨m, hm⟩ := exists_lift_generators_of_minRelGenerators_le M {(n : G) * h}
      ((minRelGenerators_le_iff _ _).mpr hni.isRelativelyDGenerated) hsup
    let tuple : Fin (d - 1) → M := fun i ↦ MulAut.conjNormal (t i : G) (m i)
    have htop : cosetSubgroup h t n tuple = ⊤ := by
      have hreq : (fun i : Fin (d - 1) ↦ (tuple i : G) * (t i : G)) =
          (fun i : Fin (d - 1) ↦ (t i : G) * (m i : G)) := funext fun i ↦ by
        simp [tuple, MulAut.conjNormal_apply]
      simpa [cosetSubgroup, hreq] using hm
    rw [← hcard_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    refine Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective fun hs ↦ ?_
    obtain ⟨⟨w, hnot⟩, heq⟩ := hs tuple
    change w = tuple at heq
    exact hnot (by rw [heq]; exact htop)
  let f := Nat.card (GEnd G (Additive M))
  have hbound : ∀ (n : M), Nat.card (cosetOmega h t n) < (Nat.card M) ^ (d - 1) →
      Nat.card (cosetOmega h t n) * f ≤ (Nat.card M) ^ (d - 1) := fun n hlt ↦ by
    by_cases hne : (cosetOmega h t n).Nonempty
    · obtain ⟨p, hp⟩ := hne; rw [Nat.card_congr (hΩ_equiv n)] at hlt ⊢
      exact Subgroup.natCard_complements_mul_gEnd_le_of_lt_pow hM
        (cosetSubgroup_isComplement' hM hMH hHgen hp) _
        (Set.singleton_subset_iff.mpr (Subgroup.subset_closure (Or.inl rfl))) hlt
    · rw [Nat.card_eq_zero.mpr (Or.inl ⟨fun x ↦ hne ⟨x.1, x.2⟩⟩), zero_mul]; exact Nat.zero_le _
  have hb₁ := hbound n₁ (hne_univ hx₁); have hb₂ := hbound n₂ (hne_univ hx₂)
  let S₁ : Finset (Fin (d - 1) → M) := Finset.univ.filter (· ∈ cosetOmega h t n₁)
  let S₂ : Finset (Fin (d - 1) → M) := Finset.univ.filter (· ∈ cosetOmega h t n₂)
  have hScard : ∀ n : M, (Finset.univ.filter (· ∈ cosetOmega h t n)).card =
      Nat.card (cosetOmega h t n) := fun n ↦ by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
    exact Fintype.card_congr ⟨fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩,
      fun y ↦ ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hS₁ : S₁.card = Nat.card (cosetOmega h t n₁) := hScard n₁
  have hS₂ : S₂.card = Nat.card (cosetOmega h t n₂) := hScard n₂
  have hS_union : S₁ ∪ S₂ = Finset.univ := by
    ext tuple; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
      S₁, S₂]; exact (Set.mem_union _ _ _).mp (hunion.symm ▸ Set.mem_univ tuple)
  have htot : (Nat.card M) ^ (d - 1) = (S₁ ∪ S₂).card := by
    rw [hS_union, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.card_eq_fintype_card]
  have hsum_ge : (Nat.card M) ^ (d - 1) ≤
      Nat.card (cosetOmega h t n₁) + Nat.card (cosetOmega h t n₂) := by
    rw [htot, ← hS₁, ← hS₂]; exact Finset.card_union_le S₁ S₂
  have hmul : (Nat.card M) ^ (d - 1) * f ≤ (Nat.card M) ^ (d - 1) * 2 :=
    calc (Nat.card M) ^ (d - 1) * f
        ≤ (Nat.card (cosetOmega h t n₁) + Nat.card (cosetOmega h t n₂)) * f :=
          Nat.mul_le_mul_right f hsum_ge
      _ = Nat.card (cosetOmega h t n₁) * f + Nat.card (cosetOmega h t n₂) * f := Nat.add_mul _ _ _
      _ ≤ (Nat.card M) ^ (d - 1) + (Nat.card M) ^ (d - 1) := Nat.add_le_add hb₁ hb₂
      _ = (Nat.card M) ^ (d - 1) * 2 := by ring
  have hf_eq : f = 2 :=
    le_antisymm (Nat.le_of_mul_le_mul_left hmul (pow_pos Nat.card_pos _)) Finite.one_lt_card
  rw [hf_eq] at hb₁ hb₂
  have hdisj : Disjoint (cosetOmega h t n₁) (cosetOmega h t n₂) :=
    Set.disjoint_left.mpr fun w hw₁ hw₂ ↦ by
      have hcu := Finset.card_union_add_card_inter S₁ S₂; rw [← htot, hS₁, hS₂] at hcu
      have hemp : S₁ ∩ S₂ = ∅ := Finset.card_eq_zero.mp (by omega)
      exact Finset.notMem_empty w (hemp ▸ Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw₁⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw₂⟩⟩)
  have hM_ge : 2 ≤ Nat.card M :=
    have : Nontrivial M := (Subgroup.nontrivial_iff_ne_bot M).mpr hM.ne_bot
    Finite.one_lt_card
  have hpow_ge : 2 ≤ (Nat.card M) ^ (d - 1) :=
    hM_ge.trans ((pow_one _).symm.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))
  obtain ⟨⟨v, hv⟩, -⟩ := Nat.card_pos_iff.mp (show 0 < Nat.card (cosetOmega h t n₁) by omega)
  exact ⟨hf_eq, by omega, hdisj, v, hv, not_not.mp (Set.disjoint_left.mp hdisj hv)⟩

private lemma cosetSubgroup_isComplement'_modified {G : Type*} [Group G] {M H : Subgroup G}
    [M.Normal] [IsMulCommutative M] (hM : PaperLib.Subgroup.IsMinimalNormal M)
    (hMH : M.IsComplement' H)
    {d : ℕ} (hd : 2 ≤ d) {h : H} {t : Fin (d - 1) → H}
    (hHgen : Subgroup.closure ({(h : G)} ∪ Set.range (fun i : Fin (d - 1) ↦ (t i : G))) = H)
    {n₁ n₂ : M} {v w : Fin (d - 1) → M} (hexp2 : ∀ m : M, m * m = 1)
    (hx₂y₁ : (rankGraphAt G d).Adj ((n₂ : G) * h) ((v ⟨0, by omega⟩ : G) * (t ⟨0, by omega⟩ : G)))
    (hnot_reach : ¬ (rankGraphAt G d).Reachable ((n₁ : G) * h) ((n₂ : G) * h))
    (hK₁w : cosetSubgroup h t n₁ w = ⊤) :
    M.IsComplement' (cosetSubgroup h t
      (n₁ * MulAut.conjNormal (h : G) (w ⟨0, by omega⟩ * v ⟨0, by omega⟩))
      (fun i ↦ if i.1 = 0 then v ⟨0, by omega⟩ else w i * v i)) :=
  cosetSubgroup_isComplement' hM hMH hHgen fun htop ↦ by
    let x₁ : G := (n₁ : G) * h; let y₁ : G := (v ⟨0, by omega⟩ : G) * (t ⟨0, by omega⟩ : G)
    let zw : G := x₁ * ((w ⟨0, by omega⟩ : G) * (t ⟨0, by omega⟩ : G))
    let m₀ : M := n₁ * MulAut.conjNormal (h : G) (w ⟨0, by omega⟩ * v ⟨0, by omega⟩)
    let tupleW : Fin (d - 1) → M := fun i ↦ if i.1 = 0 then v ⟨0, by omega⟩ else w i * v i
    have hx₁_zw : (rankGraphAt G d).Reachable x₁ zw := by
      by_cases hxeq : x₁ = zw; · exact hxeq ▸ SimpleGraph.Reachable.refl _
      refine SimpleGraph.Adj.reachable <| rankGraphAt_adj_of_insert_insert_erase hd hxeq
        (fun i ↦ (w i : G) * (t i : G)) <| eq_top_iff.mpr ?_
      set C₁ := Subgroup.closure ({x₁, zw} ∪ Set.image (fun i ↦ (w i : G) * (t i : G))
        {i : Fin (d - 1) | i ≠ ⟨0, by omega⟩})
      rw [← hK₁w, cosetSubgroup, Subgroup.closure_le]; rintro _ (rfl | ⟨i, rfl⟩)
      · exact Subgroup.subset_closure (Or.inl (Or.inl rfl))
      · by_cases hi : i = ⟨0, by omega⟩
        · rw [hi]; simpa [zw, inv_mul_cancel_left] using C₁.mul_mem
            (C₁.inv_mem (Subgroup.subset_closure (Or.inl (Or.inl rfl))))
            (Subgroup.subset_closure (Or.inl (Or.inr rfl)))
        · exact Subgroup.subset_closure (Or.inr ⟨i, hi, rfl⟩)
    have hnot_y₁_zw : ¬ (rankGraphAt G d).Reachable y₁ zw := fun hyz ↦
      hnot_reach (hx₁_zw.trans (hyz.symm.trans (SimpleGraph.Adj.reachable hx₂y₁).symm))
    have hprod_zw : ((m₀ : G) * h) * y₁ = zw := by
      have hv2 : (v ⟨0, by omega⟩ : G) * (v ⟨0, by omega⟩ : G) = 1 :=
        congrArg Subtype.val (hexp2 (v ⟨0, by omega⟩))
      simp only [m₀, y₁, zw, x₁, Subgroup.coe_mul, MulAut.conjNormal_apply]
      calc (n₁ : G) * ((h : G) * ((w ⟨0, by omega⟩ : G) * (v ⟨0, by omega⟩ : G)) * (h : G)⁻¹) *
            (h : G) * ((v ⟨0, by omega⟩ : G) * (t ⟨0, by omega⟩ : G))
          = (n₁ : G) * (h : G) * (w ⟨0, by omega⟩ : G) *
            ((v ⟨0, by omega⟩ : G) * (v ⟨0, by omega⟩ : G)) * (t ⟨0, by omega⟩ : G) := by group
        _ = (n₁ : G) * (h : G) * ((w ⟨0, by omega⟩ : G) * (t ⟨0, by omega⟩ : G)) := by
            rw [hv2]; group
    refine hnot_y₁_zw <| SimpleGraph.Adj.reachable <| rankGraphAt_adj_of_insert_insert_erase hd
      (fun h ↦ hnot_y₁_zw (h ▸ SimpleGraph.Reachable.refl _))
      (fun i ↦ (tupleW i : G) * (t i : G)) <| eq_top_iff.mpr ?_
    set C₂ := Subgroup.closure ({y₁, zw} ∪ Set.image (fun i ↦ (tupleW i : G) * (t i : G))
      {i : Fin (d - 1) | i ≠ ⟨0, by omega⟩})
    rw [← htop, cosetSubgroup, Subgroup.closure_le]; rintro _ (rfl | ⟨i, rfl⟩)
    · simpa [← hprod_zw, mul_inv_cancel_right, m₀, Subgroup.coe_mul, MulAut.conjNormal_apply] using
        C₂.mul_mem (Subgroup.subset_closure (Or.inl (Or.inr rfl)))
          (C₂.inv_mem (Subgroup.subset_closure (Or.inl (Or.inl rfl))))
    · by_cases hi : i = ⟨0, by omega⟩
      · rw [hi]; exact Subgroup.subset_closure (Or.inl (Or.inl (by simp [y₁])))
      · exact Subgroup.subset_closure (Or.inr ⟨i, hi, rfl⟩)

private lemma coset_reachable_of_abelian_minimal_normal_complement {G : Type*} [Group G] [Finite G]
    {M H : Subgroup G} [IsMulCommutative M] (hM : PaperLib.Subgroup.IsMinimalNormal M)
    (hMH : M.IsComplement' H)
    {d : ℕ} (hd : 2 ≤ d) {h : H} (hh : IsNonIsolatedInRankGraphAt H d h) {n₁ n₂ : M}
    (hx₁ : IsNonIsolatedInRankGraphAt G d ((n₁ : G) * h))
    (hx₂ : IsNonIsolatedInRankGraphAt G d ((n₂ : G) * h)) :
    (rankGraphAt G d).Reachable ((n₁ : G) * h) ((n₂ : G) * h) := by
  classical
  have : M.Normal := hM.normal
  by_contra hnot_reach
  let x₁ : G := (n₁ : G) * h; let x₂ : G := (n₂ : G) * h
  obtain ⟨h', hh'ne, hf, hf0, hf1, hfcl⟩ := (isNonIsolatedInRankGraphAt_iff_exists_fin hd).mp hh
  let t : Fin (d - 1) → H := fun i ↦ hf ⟨i.1 + 1, by omega⟩
  have ht0 : t ⟨0, by omega⟩ ≠ h := by simpa [t, hf1] using hh'ne.symm
  have hHgen : Subgroup.closure ({(h : G)} ∪ Set.range (fun i : Fin (d - 1) ↦ (t i : G))) = H := by
    have hrange : Subgroup.closure (Set.range (fun j : Fin d ↦ (hf j : G))) = H := by
      have : Set.range (fun j : Fin d ↦ (hf j : G)) = H.subtype '' Set.range hf := by
        ext z; simp [Set.mem_image, Set.mem_range]
      rw [this, ← MonoidHom.map_closure, hfcl, Subgroup.map_top, Subgroup.range_subtype]
    refine Eq.trans ?_ hrange; congr 1; ext z
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_range]
    refine ⟨?_, ?_⟩
    · rintro (rfl | ⟨i, rfl⟩)
      · exact ⟨⟨0, by omega⟩, congrArg Subtype.val hf0⟩
      · exact ⟨⟨i.1 + 1, by omega⟩, rfl⟩
    · rintro ⟨j, rfl⟩
      by_cases hj : j.1 = 0
      · exact Or.inl (congrArg Subtype.val (hf0.symm.trans (congrArg hf (Fin.ext hj.symm)))).symm
      · exact Or.inr ⟨⟨j.1 - 1, by omega⟩, by simp [t, show j.1 - 1 + 1 = j.1 by omega]⟩
  obtain ⟨hf_eq, hc₂_eq, hdisj, v, hv, hK₂v⟩ :=
    coset_gEnd_eq_two_and_witness hM hMH hd t ht0 hHgen hx₁ hx₂ hnot_reach
  have hexp2 : ∀ m : M, m * m = 1 := mul_self_eq_one_of_natCard_gEnd_eq_two hM hf_eq
  let y₁ : G := (v ⟨0, by omega⟩ : G) * (t ⟨0, by omega⟩ : G)
  have hx₂y₁ : (rankGraphAt G d).Adj x₂ y₁ := cosetSubgroup_adj hMH hd ht0 hK₂v
  let m₀ (w : Fin (d - 1) → M) : M :=
    n₁ * MulAut.conjNormal (h : G) (w ⟨0, by omega⟩ * v ⟨0, by omega⟩)
  let tupleW (w : Fin (d - 1) → M) : Fin (d - 1) → M :=
    fun i ↦ if i.1 = 0 then v ⟨0, by omega⟩ else w i * v i
  let Lw (w : Fin (d - 1) → M) : Subgroup G := cosetSubgroup h t (m₀ w) (tupleW w)
  have hLw_compl : ∀ w ∈ cosetOmega h t n₂, M.IsComplement' (Lw w) := fun w hw ↦
    cosetSubgroup_isComplement'_modified hM hMH hd hHgen hexp2 hx₂y₁ hnot_reach
      (not_not.mp (Set.disjoint_right.mp hdisj hw))
  let Scomp := {L : Subgroup G // M.IsComplement' L ∧ ({y₁} : Set G) ⊆ (L : Set G)}
  let L₀ : Scomp := ⟨cosetSubgroup h t n₁ v, cosetSubgroup_isComplement' hM hMH hHgen hv,
    Set.singleton_subset_iff.mpr (Subgroup.subset_closure (Or.inr ⟨⟨0, by omega⟩, rfl⟩))⟩
  have hne_L₀ : ∀ w ∈ cosetOmega h t n₂, cosetSubgroup h t n₁ v ≠ Lw w := fun w hw hEq ↦ by
    have hm0 := eq_of_mul_mem_complement (cosetSubgroup_isComplement' hM hMH hHgen hv)
      (Subgroup.subset_closure (Or.inl rfl))
      (by rw [hEq]; exact Subgroup.subset_closure (Or.inl rfl))
    have hwv1 : w ⟨0, by omega⟩ * v ⟨0, by omega⟩ = 1 :=
      (MulAut.conjNormal (h : G)).injective (mul_left_cancel (a := n₁)
        (by simpa [m₀] using hm0.symm))
    have hw0 : w ⟨0, by omega⟩ = v ⟨0, by omega⟩ := by
      simpa [mul_assoc, hexp2] using congrArg (· * v ⟨0, by omega⟩) hwv1
    have hx₁y₁ : (rankGraphAt G d).Adj x₁ y₁ := by
      simpa [x₁, y₁, hw0] using
        cosetSubgroup_adj hMH hd ht0 (not_not.mp (Set.disjoint_right.mp hdisj hw))
    exact hnot_reach
      ((SimpleGraph.Adj.reachable hx₁y₁).trans (SimpleGraph.Adj.reachable hx₂y₁).symm)
  let embed : Option (cosetOmega h t n₂) → Scomp
    | none => L₀
    | some w => ⟨Lw w.1, hLw_compl w.1 w.2, Set.singleton_subset_iff.mpr (by
        have : (tupleW w.1 ⟨0, by omega⟩ : G) * (t ⟨0, by omega⟩ : G) = y₁ := by simp [tupleW, y₁]
        exact this ▸ Subgroup.subset_closure (Or.inr ⟨⟨0, by omega⟩, rfl⟩))⟩
  have hembed_inj : Function.Injective embed := fun a b hab ↦ by
    rcases a with _ | w <;> rcases b with _ | w'
    · rfl
    · exact (hne_L₀ w'.1 w'.2 (congrArg Subtype.val hab)).elim
    · exact (hne_L₀ w.1 w.2 (congrArg Subtype.val hab).symm).elim
    · congr 1; apply Subtype.ext; funext i
      have hEq : Lw w.1 = Lw w'.1 := congrArg Subtype.val hab
      by_cases hi : i.1 = 0
      · rw [show i = ⟨0, by omega⟩ from Fin.ext hi]
        have hm0 := eq_of_mul_mem_complement (hLw_compl w.1 w.2)
          (Subgroup.subset_closure (Or.inl rfl))
          (by rw [hEq]; exact Subgroup.subset_closure (Or.inl rfl))
        exact mul_right_cancel ((MulAut.conjNormal (h : G)).injective (mul_left_cancel hm0))
      · have hti := eq_of_mul_mem_complement (hLw_compl w.1 w.2)
          (Subgroup.subset_closure (Or.inr ⟨i, rfl⟩))
          (by rw [hEq]; exact Subgroup.subset_closure (Or.inr ⟨i, rfl⟩))
        simp only [tupleW, hi, ↓reduceIte] at hti; exact mul_right_cancel hti
  cases nonempty_fintype G
  have hScomp_ge : Nat.card (cosetOmega h t n₂) + 1 ≤ Nat.card Scomp := by
    rw [← show Nat.card (Option (cosetOmega h t n₂)) = Nat.card (cosetOmega h t n₂) + 1 by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_option]]
    exact Nat.card_le_card_of_injective embed hembed_inj
  let proj : Scomp → (Fin (d - 1) → M) := fun L i ↦
    if i.1 = 0 then (L.2.1.crossedProjection (h : G))⁻¹ else (L.2.1.crossedProjection (t i : G))⁻¹
  have hproj_inj : Function.Injective proj := fun L₁ L₂ h12 ↦ Subtype.ext <| by
    let p₀ : M := proj L₁ ⟨0, by omega⟩
    let tup : Fin (d - 1) → M := fun i ↦ if i.1 = 0 then v ⟨0, by omega⟩ else proj L₁ i
    have hle : ∀ (L : Scomp), proj L₁ = proj L → cosetSubgroup h t p₀ tup ≤ L.1 := fun L hEq ↦
      (Subgroup.closure_le _).mpr <| by
        rintro _ (rfl | ⟨i, rfl⟩)
        · rw [show p₀ = (L.2.1.crossedProjection (h : G))⁻¹ by
            simpa [p₀, proj] using congrFun hEq ⟨0, by omega⟩]
          exact inv_crossedProjection_mul_mem L.2.1 (h : G)
        · by_cases hi : i.1 = 0
          · rw [show i = ⟨0, by omega⟩ from Fin.ext hi]; simpa [tup] using L.2.2 rfl
          · dsimp only; rw [show tup i = (L.2.1.crossedProjection (t i : G))⁻¹ by
              simpa [tup, proj, hi] using congrFun hEq i]
            exact inv_crossedProjection_mul_mem L.2.1 (t i : G)
    exact (eq_of_le_complement (hle L₁ rfl) (cosetSubgroup_sup hMH hHgen p₀ tup) L₁.2.1).symm.trans
      (eq_of_le_complement (hle L₂ h12) (cosetSubgroup_sup hMH hHgen p₀ tup) L₂.2.1)
  have hScomp_lt : Nat.card Scomp < (Nat.card M) ^ (d - 1) := by
    rw [← show Nat.card (Fin (d - 1) → M) = (Nat.card M) ^ (d - 1) by
      rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Fin (d - 1)), Fintype.card_fin],
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    refine Fintype.card_lt_of_injective_not_surjective proj hproj_inj fun hsurj ↦ ?_
    obtain ⟨L, hL⟩ := hsurj fun i ↦ if i.1 = 0 then n₂ else v i
    have hK₂v_le : cosetSubgroup h t n₂ v ≤ L.1 := (Subgroup.closure_le _).mpr <| by
      rintro _ (rfl | ⟨i, rfl⟩)
      · rw [← show (L.2.1.crossedProjection (h : G))⁻¹ = n₂ by
          simpa [proj] using congrFun hL ⟨0, by omega⟩]
        exact inv_crossedProjection_mul_mem L.2.1 (h : G)
      · by_cases hi : i.1 = 0
        · rw [show i = ⟨0, by omega⟩ from Fin.ext hi]; exact L.2.2 rfl
        · dsimp only; rw [← show (L.2.1.crossedProjection (t i : G))⁻¹ = v i by
            simpa [proj, hi] using congrFun hL i]
          exact inv_crossedProjection_mul_mem L.2.1 (t i : G)
    exact hM.ne_bot
      (Subgroup.isComplement'_top_right.mp ((eq_top_iff.mpr (hK₂v ▸ hK₂v_le)) ▸ L.2.1))
  let _ := M.conjugationAction
  have hScomp_le : Nat.card Scomp * Nat.card (GEnd G (Additive M)) ≤ (Nat.card M) ^ (d - 1) :=
    Subgroup.natCard_complements_mul_gEnd_le_of_lt_pow hM L₀.2.1 {y₁} L₀.2.2 hScomp_lt
  rw [hf_eq] at hScomp_le; omega

private lemma preconnected_nonIsolatedRankGraphAt_of_isSolvable_normal_aux :
    ∀ (n : ℕ) (G : Type*) [Group G] [Finite G], Nat.card G = n →
      ∀ (N : Subgroup G) [N.Normal] [Group.IsSolvable N] (d : ℕ),
        (nonIsolatedRankGraphAt (G ⧸ N) d).Preconnected →
        (nonIsolatedRankGraphAt G d).Preconnected := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro G _ _ hcard N _ _ d hquot
    by_cases hempty : IsEmpty {g : G // IsNonIsolatedInRankGraphAt G d g}
    · intro x; exact (hempty.false x).elim
    obtain ⟨hd, hnt, _⟩ := nonempty_nonIsolatedRankGraphAt_iff.mp (not_isEmpty_iff.mp hempty)
    by_cases hNbot : N = ⊥
    · subst hNbot
      exact ((QuotientGroup.quotientBot (G := G)).preconnected_nonIsolatedRankGraphAt_iff d).mp
        hquot
    obtain ⟨M, hM, hMN⟩ := exists_isMinimalNormal_le hNbot
    have : M.Normal := hM.normal
    have : Group.IsSolvable M :=
      Group.isSolvable_of_surjective (f := (Subgroup.subgroupOfEquivOfLe hMN).toMonoidHom)
        (Subgroup.subgroupOfEquivOfLe hMN).surjective
    have : IsMulCommutative M := isMulCommutative_of_isMinimalNormal_of_isSolvable hM
    have hquotM : (nonIsolatedRankGraphAt (G ⧸ M) d).Preconnected := by
      let N' : Subgroup (G ⧸ M) := N.map (QuotientGroup.mk' M)
      have : N'.Normal :=
        Subgroup.Normal.map ‹N.Normal› (QuotientGroup.mk' M) (QuotientGroup.mk'_surjective M)
      have hsurjN : Function.Surjective
          (((QuotientGroup.mk' M).comp N.subtype).codRestrict N' fun x ↦
            Subgroup.mem_map_of_mem _ x.2) := by
        rintro ⟨_, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
      have : Group.IsSolvable N' := Group.isSolvable_of_surjective hsurjN
      have hcard_lt : Nat.card (G ⧸ M) < n := by
        rw [← hcard]
        have hM_gt : 1 < Nat.card M :=
          have : Nontrivial M := (Subgroup.nontrivial_iff_ne_bot M).mpr hM.ne_bot
          Finite.one_lt_card
        rw [show Nat.card (G ⧸ M) = M.index from rfl, ← M.card_mul_index]
        exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite) hM_gt
      have hiso : ((G ⧸ M) ⧸ N') ≃* (G ⧸ N) :=
        QuotientGroup.quotientQuotientEquivQuotient M N hMN
      exact ih (Nat.card (G ⧸ M)) hcard_lt (G ⧸ M) rfl N' d
        ((hiso.preconnected_nonIsolatedRankGraphAt_iff d).mpr hquot)
    by_cases hMΦ : M ≤ frattini G
    · exact preconnected_nonIsolatedRankGraphAt_of_quotient_of_le_frattini hMΦ hquotM
    have : IsCoatomic (Subgroup G) := PaperLib.Group.FG.isCoatomic_subgroup G
    obtain ⟨H, hMH⟩ :=
      (PaperLib.Subgroup.IsMinimalNormal.exists_isComplement'_iff_not_le_frattini hM).mpr hMΦ
    by_cases hHsub : Subsingleton H
    · have hHbot : H = ⊥ := eq_bot_iff.mpr fun x hx ↦
        Subgroup.mem_bot.mpr (congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : H) 1))
      have hMtop : M = ⊤ := Subgroup.isComplement'_bot_right.mp (hHbot ▸ hMH)
      have : IsCyclic G := by
        have := hnt; obtain ⟨g, hg⟩ := exists_ne (1 : G)
        refine isCyclic_iff_exists_zpowers_eq_top.mpr ⟨g, ?_⟩
        have hcommG : ∀ a b : G, a * b = b * a := fun a b ↦ congrArg Subtype.val
          (mul_comm (⟨a, hMtop.symm ▸ Subgroup.mem_top a⟩ : M)
            ⟨b, hMtop.symm ▸ Subgroup.mem_top b⟩)
        have hzn : (Subgroup.zpowers g).Normal :=
          ⟨fun x hx k ↦ by rwa [hcommG k x, mul_inv_cancel_right]⟩
        rcases hM.eq_bot_or_eq_self hzn (hMtop ▸ le_top) with hbot | hself
        · exact absurd (Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_zpowers g)) hg
        · exact hself.trans hMtop
      exact preconnected_nonIsolatedRankGraphAt_of_isCyclic d
    · have : Nontrivial H := not_subsingleton_iff_nontrivial.mp hHsub
      let eH : G ⧸ M ≃* H := hMH.symm.QuotientMulEquiv
      have hHpre : (nonIsolatedRankGraphAt H d).Preconnected :=
        (eH.preconnected_nonIsolatedRankGraphAt_iff d).mp hquotM
      have hproj_ni : ∀ {g : G}, IsNonIsolatedInRankGraphAt G d g →
          IsNonIsolatedInRankGraphAt H d (eH (QuotientGroup.mk' M g)) := fun hg ↦
        isNonIsolatedInRankGraphAt_of_surjective (eH.toMonoidHom.comp (QuotientGroup.mk' M))
          (eH.surjective.comp (QuotientGroup.mk'_surjective M)) hg
      intro x y
      have hreach_q : (rankGraphAt (G ⧸ M) d).Reachable (x.1 : G ⧸ M) (y.1 : G ⧸ M) := by
        simpa using (reachable_nonIsolatedRankGraphAt_iff.mp
          (hHpre ⟨_, hproj_ni x.2⟩ ⟨_, hproj_ni y.2⟩)).map (eH.symm.rankGraphAtIso d).toHom
      obtain ⟨m, hmM, hy'ni, hxy'⟩ :=
        exists_mul_mem_reachable_nonIsolated_of_quotient (x := x) hreach_q
      let p := hMH.equiv y.1
      let p1 : M := ⟨p.1.1, p.1.2⟩; let p2 : H := ⟨p.2.1, p.2.2⟩
      have hp : (p1 : G) * (p2 : G) = y.1 := hMH.equiv.symm_apply_apply y.1
      have hh_eq : eH (QuotientGroup.mk' M y.1) = p2 := by
        have h1 : eH (QuotientGroup.mk' M ((p1 : G) * (p2 : G))) = p2 := by
          rw [map_mul, map_mul, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff _).mpr p1.2,
            map_one, one_mul]
          exact eH.symm.injective (by rw [eH.symm_apply_apply]; rfl)
        simpa [hp] using h1
      let m' : M := MulAut.conjNormal y.1 ⟨m, hmM⟩
      have hym_eq : ((m' * p1 : M) : G) * (p2 : G) = y.1 * m := by
        simp only [m', Subgroup.coe_mul, MulAut.conjNormal_apply]; rw [mul_assoc, hp]; group
      have hreach_coset : (rankGraphAt G d).Reachable (y.1 * m) y.1 := by
        rw [← hym_eq, ← hp]
        exact coset_reachable_of_abelian_minimal_normal_complement hM hMH hd (hh_eq ▸ hproj_ni y.2)
          (hym_eq.symm ▸ hy'ni) (hp.symm ▸ y.2)
      exact hxy'.trans (reachable_nonIsolatedRankGraphAt_iff.mpr hreach_coset)

variable {G : Type*} [Group G]

/-- **Solvable normal subgroup lifting** for $\Delta_d(G)$: if `N ⊴ G` is a solvable normal
subgroup of a finite group `G` and $\Delta_d(G / N)$ is preconnected, then $\Delta_d(G)$ is
preconnected. -/
theorem preconnected_nonIsolatedRankGraphAt_of_isSolvable_normal [Finite G] {N : Subgroup G}
    [N.Normal] [Group.IsSolvable N] {d : ℕ}
    (h : (nonIsolatedRankGraphAt (G ⧸ N) d).Preconnected) :
    (nonIsolatedRankGraphAt G d).Preconnected :=
  preconnected_nonIsolatedRankGraphAt_of_isSolvable_normal_aux (Nat.card G) G rfl N d h

/-- **Solvable normal subgroup lifting** for the generating graph $\Delta(G)$: if `N ⊴ G` is a
solvable normal subgroup of a finite group `G` and $\Delta(G / N)$ is preconnected, then
$\Delta(G)$ is preconnected. -/
theorem preconnected_nonIsolatedGeneratingGraph_of_isSolvable_normal [Finite G] {N : Subgroup G}
    [N.Normal] [Group.IsSolvable N]
    (h : (nonIsolatedGeneratingGraph (G ⧸ N)).Preconnected) :
    (nonIsolatedGeneratingGraph G).Preconnected :=
  preconnected_nonIsolatedGeneratingGraph_iff_rankGraphAt_two.mpr <|
    preconnected_nonIsolatedRankGraphAt_of_isSolvable_normal
      (preconnected_nonIsolatedGeneratingGraph_iff_rankGraphAt_two.mp h)

/-- For every finite solvable group `G` and every `d : ℕ`, `Group.nonIsolatedRankGraphAt G d` is
preconnected. -/
theorem preconnected_nonIsolatedRankGraphAt_of_isSolvable [Finite G] [Group.IsSolvable G] (d : ℕ) :
    (nonIsolatedRankGraphAt G d).Preconnected := by
  refine preconnected_nonIsolatedRankGraphAt_of_isSolvable_normal (N := (⊤ : Subgroup G)) fun x ↦ ?_
  exfalso
  have : Subsingleton (G ⧸ (⊤ : Subgroup G)) := ⟨fun a b ↦
    QuotientGroup.induction_on a fun _ ↦ QuotientGroup.induction_on b fun _ ↦
      QuotientGroup.eq.mpr trivial⟩
  obtain ⟨a, b, hne⟩ := x.2.nontrivial.exists_pair_ne
  exact hne (Subsingleton.elim a b)

/-- **Crestani–Lucchini Theorem**: for every finite solvable group `G`, the non-isolated
generating graph $\Delta(G)$ is preconnected. -/
theorem preconnected_nonIsolatedGeneratingGraph_of_isSolvable [Finite G] [Group.IsSolvable G] :
    (nonIsolatedGeneratingGraph G).Preconnected :=
  preconnected_nonIsolatedGeneratingGraph_iff_rankGraphAt_two.mpr
    (preconnected_nonIsolatedRankGraphAt_of_isSolvable 2)

/-- For every nontrivial finite solvable `d`-generated group `G` with `2 ≤ d`,
`Group.nonIsolatedRankGraphAt G d` is connected. -/
theorem connected_nonIsolatedRankGraphAt_of_isSolvable [Finite G] [Nontrivial G]
    [Group.IsSolvable G] {d : ℕ} (hd : 2 ≤ d) (hgen : IsDGenerated G d) :
    (nonIsolatedRankGraphAt G d).Connected :=
  have : Nonempty {g : G // IsNonIsolatedInRankGraphAt G d g} :=
    nonempty_nonIsolatedRankGraphAt_iff.mpr ⟨hd, inferInstance, hgen⟩
  ⟨preconnected_nonIsolatedRankGraphAt_of_isSolvable d⟩

/-- **Solvable-radical reduction of the Generating Graph Connectedness Conjecture**:
`Group.GeneratingGraphConnectedConjecture` holds for all finite groups if and only if it holds
for all finite groups with trivial solvable radical. -/
theorem generatingGraphConnectedConjecture_iff_solvableRadical_eq_bot :
    GeneratingGraphConnectedConjecture ↔
      ∀ (G : Type) [Group G] [Finite G], Subgroup.solvableRadical G = ⊥ →
        (nonIsolatedGeneratingGraph G).Preconnected :=
  ⟨fun h G _ _ _ ↦ h G, fun h G _ _ ↦
    preconnected_nonIsolatedGeneratingGraph_of_isSolvable_normal
      (N := Subgroup.solvableRadical G)
      (h (G ⧸ Subgroup.solvableRadical G) Subgroup.solvableRadical_quotient_solvableRadical_eq_bot)⟩

end SolvableReduction

/-! ### Concrete `[Nontrivial]` and Degenerate Witnesses -/

section Witnesses

/-- Positive adjacency witness on `Multiplicative (ZMod 2 × ZMod 2)`: `(1, 0)` and `(0, 1)` are
adjacent in `Group.rankGraphAt (Multiplicative (ZMod 2 × ZMod 2)) 2`. -/
theorem rankGraphAt_two_adj_multiplicative_zmod_two_prod :
    (rankGraphAt (Multiplicative (ZMod 2 × ZMod 2)) 2).Adj
      (Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2)))
      (Multiplicative.ofAdd ((0 : ZMod 2), (1 : ZMod 2))) := by
  refine rankGraphAt_two_adj_iff.mpr ⟨by decide, eq_top_iff.mpr fun x _ ↦ ?_⟩
  rcases Multiplicative.ofAdd.surjective x with ⟨⟨a, b⟩, rfl⟩
  fin_cases a <;> fin_cases b <;> dsimp only
  · exact one_mem _
  · exact Subgroup.subset_closure (by decide)
  · exact Subgroup.subset_closure (by decide)
  · exact (show Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2)) *
        Multiplicative.ofAdd ((0 : ZMod 2), (1 : ZMod 2)) =
        Multiplicative.ofAdd ((1 : ZMod 2), (1 : ZMod 2)) by decide) ▸
      Subgroup.mul_mem _ (Subgroup.subset_closure (by decide)) (Subgroup.subset_closure (by decide))

/-- Negative witness on `Multiplicative (ZMod 2 × ZMod 2)`: the identity element `1` is isolated
in `Group.rankGraphAt (Multiplicative (ZMod 2 × ZMod 2)) 2`. -/
theorem not_isNonIsolatedInRankGraphAt_two_one_multiplicative_zmod_two_prod :
    ¬ IsNonIsolatedInRankGraphAt (Multiplicative (ZMod 2 × ZMod 2)) 2 1 := by
  rintro ⟨y, hy⟩
  have hcyc : IsCyclic (Multiplicative (ZMod 2 × ZMod 2)) :=
    isCyclic_iff_exists_zpowers_eq_top.mpr ⟨y, eq_top_iff.mpr <|
      (rankGraphAt_two_adj_iff.mp hy).2 ▸ (Subgroup.closure_le _).mpr
        (Set.pair_subset (one_mem _) (Subgroup.mem_zpowers y))⟩
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hcyc
  have hord : orderOf g ≤ 2 := orderOf_le_of_pow_eq_one (by decide) <| by
    rcases Multiplicative.ofAdd.surjective g with ⟨⟨a, b⟩, rfl⟩
    apply Multiplicative.toAdd.injective; fin_cases a <;> fin_cases b <;> decide
  have hcard : Nat.card (Multiplicative (ZMod 2 × ZMod 2)) = orderOf g := by
    rw [← Nat.card_congr Subgroup.topEquiv.toEquiv, ← hg, Nat.card_zpowers]
  have h4 : Nat.card (Multiplicative (ZMod 2 × ZMod 2)) = 4 := by
    rw [Nat.card_eq_fintype_card]; decide
  omega

/-- Positive connectedness witness on `Multiplicative (ZMod 2 × ZMod 2)`:
`Group.nonIsolatedRankGraphAt (Multiplicative (ZMod 2 × ZMod 2)) 2` is connected. -/
theorem connected_nonIsolatedRankGraphAt_two_multiplicative_zmod_two_prod :
    (nonIsolatedRankGraphAt (Multiplicative (ZMod 2 × ZMod 2)) 2).Connected :=
  connected_nonIsolatedRankGraphAt_of_isSolvable le_rfl
    (IsNonIsolatedInRankGraphAt.isDGenerated ⟨_, rankGraphAt_two_adj_multiplicative_zmod_two_prod⟩)

/-- Positive adjacency witness on `Equiv.Perm (Fin 3)`: `(0 1)` and `(1 2)` are adjacent in
`Group.rankGraphAt (Equiv.Perm (Fin 3)) 2`. -/
theorem rankGraphAt_two_adj_perm_fin_three :
    (rankGraphAt (Equiv.Perm (Fin 3)) 2).Adj
      (Equiv.swap (0 : Fin 3) 1) (Equiv.swap (1 : Fin 3) 2) := by
  refine rankGraphAt_two_adj_iff.mpr ⟨by decide, eq_top_iff.mpr ?_⟩
  rw [← Equiv.Perm.closure_isSwap]
  refine (Subgroup.closure_le _).mpr fun σ ⟨i, j, hij, hσ⟩ ↦ ?_
  subst hσ
  let S : Subgroup (Equiv.Perm (Fin 3)) :=
    Subgroup.closure ({Equiv.swap (0 : Fin 3) 1, Equiv.swap 1 2} : Set (Equiv.Perm (Fin 3)))
  have ha : Equiv.swap (0 : Fin 3) 1 ∈ S := Subgroup.subset_closure (by simp)
  have hb : Equiv.swap (1 : Fin 3) 2 ∈ S := Subgroup.subset_closure (by simp)
  have h02 : Equiv.swap (0 : Fin 3) 2 = Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 0 1 := by
    ext x; fin_cases x <;> decide
  have hc02 : Equiv.swap (0 : Fin 3) 2 ∈ S := h02 ▸ S.mul_mem (S.mul_mem ha hb) ha
  change Equiv.swap i j ∈ S
  fin_cases i <;> fin_cases j <;> dsimp only
  all_goals first
    | exact (hij rfl).elim | exact ha | exact hb | exact hc02
    | exact Equiv.swap_comm (α := Fin 3) _ _ ▸ ha
    | exact Equiv.swap_comm (α := Fin 3) _ _ ▸ hb
    | exact Equiv.swap_comm (α := Fin 3) _ _ ▸ hc02

/-- Positive connectedness witness on non-abelian solvable `Equiv.Perm (Fin 3)`:
`Group.nonIsolatedRankGraphAt (Equiv.Perm (Fin 3)) 2` is connected. -/
theorem connected_nonIsolatedRankGraphAt_two_perm_fin_three :
    (nonIsolatedRankGraphAt (Equiv.Perm (Fin 3)) 2).Connected := by
  have : Group.IsSolvable (Equiv.Perm (Fin 3)) :=
    Subgroup.solvableRadical_eq_top_iff.mp Subgroup.solvableRadical_perm_fin_three
  exact connected_nonIsolatedRankGraphAt_of_isSolvable le_rfl
    (IsNonIsolatedInRankGraphAt.isDGenerated ⟨_, rankGraphAt_two_adj_perm_fin_three⟩)

/-- Degenerate trivial-group witness: `Group.nonIsolatedRankGraphAt PUnit d` has empty vertex set
and is preconnected but not connected. -/
theorem isEmpty_and_not_connected_nonIsolatedRankGraphAt_punit (d : ℕ) :
    IsEmpty {g : PUnit.{1} // IsNonIsolatedInRankGraphAt PUnit.{1} d g} ∧
      (nonIsolatedRankGraphAt PUnit.{1} d).Preconnected ∧
      ¬ (nonIsolatedRankGraphAt PUnit.{1} d).Connected := by
  have hempty : IsEmpty {g : PUnit.{1} // IsNonIsolatedInRankGraphAt PUnit.{1} d g} :=
    ⟨fun ⟨g, y, hne, _⟩ ↦ hne (Subsingleton.elim g y)⟩
  exact ⟨hempty, fun x ↦ (hempty.false x).elim, fun h ↦ hempty.false h.nonempty.some⟩

end Witnesses

end Group
