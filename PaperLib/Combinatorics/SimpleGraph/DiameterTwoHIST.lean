module

public import PaperLib.Combinatorics.SimpleGraph.HomeomorphicallyIrreducibleTree
public import Mathlib.Combinatorics.SimpleGraph.Diam

/-!
# Diameter-2 Exception Families for Homeomorphically Irreducible Spanning Trees

This module defines the two infinite families `𝒜` (`PaperLib.SimpleGraph.shanTsuchiyaAGraph`)
and `ℬ` (`PaperLib.SimpleGraph.shanTsuchiyaBGraph`) of diameter-2 graphs without
homeomorphically irreducible spanning trees (HISTs), proves unconditionally that every member
of `𝒜 ∪ ℬ` has diameter `2` and no HIST, and proves that every member of order at least `7`
satisfies `σ₂(G) ≤ 4` under standard Lean axioms.

## Main declarations

- `PaperLib.SimpleGraph.ShanTsuchiyaAVertex`, `PaperLib.SimpleGraph.shanTsuchiyaAVertexEquiv`,
  `PaperLib.SimpleGraph.card_shanTsuchiyaAVertex`, `PaperLib.SimpleGraph.shanTsuchiyaAGraph`,
  `PaperLib.SimpleGraph.shanTsuchiyaBProfile`, `PaperLib.SimpleGraph.shanTsuchiyaBGraph`,
  `PaperLib.SimpleGraph.InShanTsuchiyaFamily`.
- `PaperLib.SimpleGraph.ediam_shanTsuchiyaAGraph`,
  `PaperLib.SimpleGraph.diam_shanTsuchiyaAGraph`,
  `PaperLib.SimpleGraph.ediam_shanTsuchiyaBGraph`,
  `PaperLib.SimpleGraph.diam_shanTsuchiyaBGraph`,
  `PaperLib.SimpleGraph.InShanTsuchiyaFamily.diam_eq_two`.
- `PaperLib.SimpleGraph.InShanTsuchiyaFamily.nonAdjMinDegreeSum_le_four`,
  `PaperLib.SimpleGraph.not_hasHIST_shanTsuchiyaAGraph`,
  `PaperLib.SimpleGraph.not_hasHIST_shanTsuchiyaBGraph`,
  `PaperLib.SimpleGraph.InShanTsuchiyaFamily.not_hasHIST`.

## References

- M. O. Albertson, D. M. Berman, J. P. Hutchinson, and C. Thomassen,
  "Graphs with homeomorphically irreducible spanning trees", *J. Graph Theory* **14** (1990),
  247–258, `doi:10.1002/jgt.3190140212`.
- G. Chen and S. Shan, "Homeomorphically irreducible spanning trees",
  *J. Combin. Theory Ser. B* **103** (2013), 409–414, `doi:10.1016/j.jctb.2013.04.001`.
- G. Chen, H. Ren, and S. Shan, "Homeomorphically irreducible spanning trees in locally connected
  graphs", *Combin. Probab. Comput.* **21** (2012), 107–111, `doi:10.1017/s0963548311000526`.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### Shan–Tsuchiya Diameter-2 Exception Families -/

section ShanTsuchiya

/-- Vertices of the Shan–Tsuchiya graph `Â_m(p₁, ..., p_m)`: a shared apex `root`, `m` clique
vertices `base i`, and `p i` branch vertices `mid i j` for each `i : Fin m`. -/
inductive ShanTsuchiyaAVertex {m : ℕ} (p : Fin m → ℕ) : Type
  | root
  | base (i : Fin m)
  | mid (i : Fin m) (j : Fin (p i))
  deriving DecidableEq

/-- Canonical equivalence decomposing `ShanTsuchiyaAVertex p` into the shared root, base clique,
and indexed branch families. -/
@[expose] def shanTsuchiyaAVertexEquiv {m : ℕ} (p : Fin m → ℕ) :
    ShanTsuchiyaAVertex p ≃ Unit ⊕ Fin m ⊕ Σ i : Fin m, Fin (p i) where
  toFun
    | .root => Sum.inl ()
    | .base i => Sum.inr (Sum.inl i)
    | .mid i j => Sum.inr (Sum.inr ⟨i, j⟩)
  invFun
    | Sum.inl () => .root
    | Sum.inr (Sum.inl i) => .base i
    | Sum.inr (Sum.inr ⟨i, j⟩) => .mid i j
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨⟩ | i | ⟨i, j⟩ <;> rfl

instance instFintypeShanTsuchiyaAVertex {m : ℕ} (p : Fin m → ℕ) :
    Fintype (ShanTsuchiyaAVertex p) :=
  Fintype.ofEquiv _ (shanTsuchiyaAVertexEquiv p).symm

/-- Order formula for `ShanTsuchiyaAVertex p`: `1 + m + ∑ i, p i`. -/
theorem card_shanTsuchiyaAVertex {m : ℕ} (p : Fin m → ℕ) :
    Fintype.card (ShanTsuchiyaAVertex p) = 1 + m + ∑ i : Fin m, p i := by
  rw [Fintype.card_congr (shanTsuchiyaAVertexEquiv p), Fintype.card_sum, Fintype.card_unit,
    Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma]
  simp only [Fintype.card_fin, add_assoc]

/-- The Shan–Tsuchiya family graph `Â_m(p₁, ..., p_m)`: built from `m` copies of `K_{2, p_i}`
by identifying one vertex of each two-element part at `.root` and joining the opposite vertices
`.base i` into a clique. -/
def shanTsuchiyaAGraph {m : ℕ} (p : Fin m → ℕ) : SimpleGraph (ShanTsuchiyaAVertex p) where
  Adj x y := match x, y with
    | .root, .mid _ _ => True
    | .mid _ _, .root => True
    | .base i, .mid i' _ => i = i'
    | .mid i' _, .base i => i = i'
    | .base i₁, .base i₂ => i₁ ≠ i₂
    | _, _ => False
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> simp_all [eq_comm]⟩
  loopless := ⟨fun x h ↦ by cases x <;> simp at h⟩

theorem shanTsuchiyaAGraph_adj_iff {m : ℕ} (p : Fin m → ℕ)
    (x y : ShanTsuchiyaAVertex p) :
    (shanTsuchiyaAGraph p).Adj x y ↔
      match x, y with
      | .root, .mid _ _ => True
      | .mid _ _, .root => True
      | .base i, .mid i' _ => i = i'
      | .mid i' _, .base i => i = i'
      | .base i₁, .base i₂ => i₁ ≠ i₂
      | _, _ => False := Iff.rfl

instance instDecidableRelShanTsuchiyaAGraphAdj {m : ℕ} (p : Fin m → ℕ) :
    DecidableRel (shanTsuchiyaAGraph p).Adj := fun x y ↦ by
  rw [shanTsuchiyaAGraph_adj_iff]
  cases x <;> cases y <;> dsimp <;> infer_instance

@[simp]
theorem shanTsuchiyaAGraph_adj_root_mid {m : ℕ} (p : Fin m → ℕ) (i : Fin m) (j : Fin (p i)) :
    (shanTsuchiyaAGraph p).Adj .root (.mid i j) := trivial

@[simp]
theorem shanTsuchiyaAGraph_adj_mid_root {m : ℕ} (p : Fin m → ℕ) (i : Fin m) (j : Fin (p i)) :
    (shanTsuchiyaAGraph p).Adj (.mid i j) .root := trivial

@[simp]
theorem shanTsuchiyaAGraph_adj_base_mid {m : ℕ} (p : Fin m → ℕ) (i i' : Fin m)
    (j : Fin (p i')) :
    (shanTsuchiyaAGraph p).Adj (.base i) (.mid i' j) ↔ i = i' := Iff.rfl

@[simp]
theorem shanTsuchiyaAGraph_adj_mid_base {m : ℕ} (p : Fin m → ℕ) (i i' : Fin m)
    (j : Fin (p i')) :
    (shanTsuchiyaAGraph p).Adj (.mid i' j) (.base i) ↔ i = i' := Iff.rfl

@[simp]
theorem shanTsuchiyaAGraph_adj_base_base {m : ℕ} (p : Fin m → ℕ) (i₁ i₂ : Fin m) :
    (shanTsuchiyaAGraph p).Adj (.base i₁) (.base i₂) ↔ i₁ ≠ i₂ := Iff.rfl

@[simp]
theorem not_shanTsuchiyaAGraph_adj_root_base {m : ℕ} (p : Fin m → ℕ) (i : Fin m) :
    ¬ (shanTsuchiyaAGraph p).Adj .root (.base i) := fun h ↦ h

@[simp]
theorem not_shanTsuchiyaAGraph_adj_base_root {m : ℕ} (p : Fin m → ℕ) (i : Fin m) :
    ¬ (shanTsuchiyaAGraph p).Adj (.base i) .root := fun h ↦ h

@[simp]
theorem not_shanTsuchiyaAGraph_adj_mid_mid {m : ℕ} (p : Fin m → ℕ)
    (i₁ i₂ : Fin m) (j₁ : Fin (p i₁)) (j₂ : Fin (p i₂)) :
    ¬ (shanTsuchiyaAGraph p).Adj (.mid i₁ j₁) (.mid i₂ j₂) := fun h ↦ h

theorem neighborSet_shanTsuchiyaAGraph_mid {m : ℕ} (p : Fin m → ℕ)
    (i : Fin m) (j : Fin (p i)) :
    (shanTsuchiyaAGraph p).neighborSet (.mid i j) = {.root, .base i} := by
  ext x
  cases x with
  | root => simp [mem_neighborSet]
  | base i' => simp [mem_neighborSet, eq_comm]
  | mid i' j' => simp [mem_neighborSet]

theorem degree_shanTsuchiyaAGraph_mid {m : ℕ} (p : Fin m → ℕ) (i : Fin m) (j : Fin (p i))
    [DecidableRel (shanTsuchiyaAGraph p).Adj] :
    (shanTsuchiyaAGraph p).degree (.mid i j) = 2 := by
  rw [← ncard_neighborSet, neighborSet_shanTsuchiyaAGraph_mid, Set.ncard_pair (by simp)]

/-- Branch-size profile `(2, p)` for the Shan–Tsuchiya graph `B_p`. -/
@[expose] def shanTsuchiyaBProfile (p : ℕ) : Fin 2 → ℕ
  | 0 => 2
  | 1 => p

@[simp]
theorem shanTsuchiyaBProfile_zero (p : ℕ) : shanTsuchiyaBProfile p 0 = 2 := by rfl

@[simp]
theorem shanTsuchiyaBProfile_one (p : ℕ) : shanTsuchiyaBProfile p 1 = p := by rfl

theorem card_shanTsuchiyaAVertex_bProfile (p : ℕ) :
    Fintype.card (ShanTsuchiyaAVertex (shanTsuchiyaBProfile p)) = p + 5 := by
  rw [card_shanTsuchiyaAVertex,
    show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide,
    Finset.sum_pair (by decide), shanTsuchiyaBProfile_zero, shanTsuchiyaBProfile_one]
  omega

/-- The Shan–Tsuchiya family graph `B_p`, obtained from `Â_2(2, p)` by adding the single edge
joining the two branch vertices of the size-2 branch. -/
def shanTsuchiyaBGraph (p : ℕ) : SimpleGraph (ShanTsuchiyaAVertex (shanTsuchiyaBProfile p)) :=
  shanTsuchiyaAGraph (shanTsuchiyaBProfile p) ⊔
    edge (.mid 0 ⟨0, by simp⟩) (.mid 0 ⟨1, by simp⟩)

theorem shanTsuchiyaBGraph_def (p : ℕ) :
    shanTsuchiyaBGraph p =
      shanTsuchiyaAGraph (shanTsuchiyaBProfile p) ⊔
        edge (.mid 0 ⟨0, by simp⟩) (.mid 0 ⟨1, by simp⟩) := by rfl

theorem shanTsuchiyaBGraph_adj (p : ℕ)
    (x y : ShanTsuchiyaAVertex (shanTsuchiyaBProfile p)) :
    (shanTsuchiyaBGraph p).Adj x y ↔
      (shanTsuchiyaAGraph (shanTsuchiyaBProfile p)).Adj x y ∨
        s(x, y) = s(.mid 0 ⟨0, by simp⟩, .mid 0 ⟨1, by simp⟩) := by
  rw [shanTsuchiyaBGraph_def, sup_adj, edge_adj]
  have hne : (ShanTsuchiyaAVertex.mid (p := shanTsuchiyaBProfile p) 0 ⟨0, by simp⟩) ≠
      .mid 0 ⟨1, by simp⟩ := by simp
  constructor
  · rintro (h | ⟨h1, _⟩)
    · exact Or.inl h
    · exact Or.inr (Sym2.eq_iff.mpr h1)
  · rintro (h | hxy)
    · exact Or.inl h
    · refine Or.inr ⟨Sym2.eq_iff.mp hxy, ?_⟩
      rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne
      · exact hne.symm

instance instDecidableRelShanTsuchiyaBGraphAdj (p : ℕ) :
    DecidableRel (shanTsuchiyaBGraph p).Adj :=
  fun x y ↦ decidable_of_iff _ (shanTsuchiyaBGraph_adj p x y).symm

theorem neighborSet_shanTsuchiyaBGraph_mid_one (p : ℕ)
    (j : Fin (shanTsuchiyaBProfile p 1)) :
    (shanTsuchiyaBGraph p).neighborSet (.mid 1 j) = {.root, .base 1} := by
  ext x
  rw [mem_neighborSet, shanTsuchiyaBGraph_adj]
  have hne : s(ShanTsuchiyaAVertex.mid (p := shanTsuchiyaBProfile p) 1 j, x) ≠
      s(.mid 0 ⟨0, by simp⟩, .mid 0 ⟨1, by simp⟩) := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp at h1
  simp only [hne, or_false]
  rw [← mem_neighborSet, neighborSet_shanTsuchiyaAGraph_mid]

theorem degree_shanTsuchiyaBGraph_mid_one (p : ℕ)
    (j : Fin (shanTsuchiyaBProfile p 1)) [DecidableRel (shanTsuchiyaBGraph p).Adj] :
    (shanTsuchiyaBGraph p).degree (.mid 1 j) = 2 := by
  rw [← ncard_neighborSet, neighborSet_shanTsuchiyaBGraph_mid_one, Set.ncard_pair (by simp)]

/-- A graph `G` belongs to the Shan–Tsuchiya exception family `𝒜 ∪ ℬ` if it is isomorphic to
`Â_m(p₁, ..., p_m)` with `m ≥ 1` and `p_i ≥ 1`, or to `B_p` with `p ≥ 1`. -/
def InShanTsuchiyaFamily {V : Type*} (G : SimpleGraph V) : Prop :=
  (∃ (m : ℕ) (p : Fin m → ℕ), 1 ≤ m ∧ (∀ i, 1 ≤ p i) ∧
    Nonempty (G ≃g shanTsuchiyaAGraph p)) ∨
  (∃ p : ℕ, 1 ≤ p ∧ Nonempty (G ≃g shanTsuchiyaBGraph p))

theorem inShanTsuchiyaFamily_def {V : Type*} (G : SimpleGraph V) :
    InShanTsuchiyaFamily G ↔
      (∃ (m : ℕ) (p : Fin m → ℕ), 1 ≤ m ∧ (∀ i, 1 ≤ p i) ∧
        Nonempty (G ≃g shanTsuchiyaAGraph p)) ∨
      (∃ p : ℕ, 1 ≤ p ∧ Nonempty (G ≃g shanTsuchiyaBGraph p)) := by rfl

theorem Iso.inShanTsuchiyaFamily_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : InShanTsuchiyaFamily G ↔ InShanTsuchiyaFamily H := by
  constructor
  · rintro (⟨m, p, hm, hp, ⟨f⟩⟩ | ⟨p, hp, ⟨f⟩⟩)
    · exact Or.inl ⟨m, p, hm, hp, ⟨e.symm.trans f⟩⟩
    · exact Or.inr ⟨p, hp, ⟨e.symm.trans f⟩⟩
  · rintro (⟨m, p, hm, hp, ⟨f⟩⟩ | ⟨p, hp, ⟨f⟩⟩)
    · exact Or.inl ⟨m, p, hm, hp, ⟨e.trans f⟩⟩
    · exact Or.inr ⟨p, hp, ⟨e.trans f⟩⟩

private lemma shanTsuchiyaAGraph_nonAdjMinDegreeSum_le_four {m : ℕ} (hm : 1 ≤ m)
    (p : Fin m → ℕ) (hp : ∀ i, 1 ≤ p i)
    (hcard : 7 ≤ Fintype.card (ShanTsuchiyaAVertex p)) :
    (shanTsuchiyaAGraph p).nonAdjMinDegreeSum ≤ 4 := by
  classical
  rcases eq_or_lt_of_le hm with rfl | hm2
  · have hsum : ∑ i : Fin 1, p i = p 0 := by
      rw [show (Finset.univ : Finset (Fin 1)) = {0} by decide, Finset.sum_singleton]
    have hp0 : 2 ≤ p 0 := by
      have hc := card_shanTsuchiyaAVertex p
      omega
    let u : ShanTsuchiyaAVertex p := .mid 0 ⟨0, by omega⟩
    let v : ShanTsuchiyaAVertex p := .mid 0 ⟨1, by omega⟩
    have huv : u ≠ v := by simp [u, v]
    have hna : ¬ (shanTsuchiyaAGraph p).Adj u v := not_shanTsuchiyaAGraph_adj_mid_mid _ _ _ _ _
    have hle := nonAdjMinDegreeSum_le_add huv hna
    rw [degree_shanTsuchiyaAGraph_mid, degree_shanTsuchiyaAGraph_mid] at hle
    exact hle
  · let i₀ : Fin m := ⟨0, by omega⟩
    let i₁ : Fin m := ⟨1, by omega⟩
    let u : ShanTsuchiyaAVertex p := .mid i₀ ⟨0, hp i₀⟩
    let v : ShanTsuchiyaAVertex p := .mid i₁ ⟨0, hp i₁⟩
    have hi : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
    have huv : u ≠ v := by simp [u, v, hi]
    have hna : ¬ (shanTsuchiyaAGraph p).Adj u v := not_shanTsuchiyaAGraph_adj_mid_mid _ _ _ _ _
    have hle := nonAdjMinDegreeSum_le_add huv hna
    rw [degree_shanTsuchiyaAGraph_mid, degree_shanTsuchiyaAGraph_mid] at hle
    exact hle

private lemma shanTsuchiyaBGraph_nonAdjMinDegreeSum_le_four {p : ℕ}
    (hcard : 7 ≤ Fintype.card (ShanTsuchiyaAVertex (shanTsuchiyaBProfile p))) :
    (shanTsuchiyaBGraph p).nonAdjMinDegreeSum ≤ 4 := by
  classical
  rw [card_shanTsuchiyaAVertex_bProfile] at hcard
  let u : ShanTsuchiyaAVertex (shanTsuchiyaBProfile p) := .mid 1 ⟨0, by simp; omega⟩
  let v : ShanTsuchiyaAVertex (shanTsuchiyaBProfile p) := .mid 1 ⟨1, by simp; omega⟩
  have huv : u ≠ v := by simp [u, v]
  have hna : ¬ (shanTsuchiyaBGraph p).Adj u v := by
    rw [shanTsuchiyaBGraph_adj]
    rintro (h | h)
    · exact not_shanTsuchiyaAGraph_adj_mid_mid _ _ _ _ _ h
    · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp [u] at h1
  have hle := nonAdjMinDegreeSum_le_add huv hna
  rw [degree_shanTsuchiyaBGraph_mid_one, degree_shanTsuchiyaBGraph_mid_one] at hle
  exact hle

/-- Every graph in `𝒜 ∪ ℬ` of order at least `7` (in particular, order at least `10`) has two
non-adjacent vertices of degree `2`, so `σ₂(G) ≤ 4`. -/
theorem InShanTsuchiyaFamily.nonAdjMinDegreeSum_le_four {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcard : 7 ≤ Fintype.card V)
    (hG : InShanTsuchiyaFamily G) : G.nonAdjMinDegreeSum ≤ 4 := by
  classical
  rcases hG with ⟨m, p, hm, hp, ⟨e⟩⟩ | ⟨p, _, ⟨e⟩⟩
  · have hcard' : 7 ≤ Fintype.card (ShanTsuchiyaAVertex p) := by
      rwa [← Fintype.card_congr e.toEquiv]
    rw [e.nonAdjMinDegreeSum_eq]
    exact shanTsuchiyaAGraph_nonAdjMinDegreeSum_le_four hm p hp hcard'
  · have hcard' : 7 ≤ Fintype.card (ShanTsuchiyaAVertex (shanTsuchiyaBProfile p)) := by
      rwa [← Fintype.card_congr e.toEquiv]
    rw [e.nonAdjMinDegreeSum_eq]
    exact shanTsuchiyaBGraph_nonAdjMinDegreeSum_le_four hcard'

private lemma not_two_neighbors_of_isHIST_mid {V : Type*} {G T : SimpleGraph V}
    (hTG : T ≤ G) (hT : T.IsHIST') {x a b : V}
    (hsub : G.neighborSet x ⊆ {a, b}) {v₁ v₂ : V}
    (hv₁ : T.Adj x v₁) (hv₂ : T.Adj x v₂) (hne : v₁ ≠ v₂) : False := by
  have h1 : v₁ ∈ G.neighborSet x := hTG hv₁
  have h2 : v₂ ∈ G.neighborSet x := hTG hv₂
  have hsubT : T.neighborSet x ⊆ {a, b} := (neighborSet_mono hTG x).trans hsub
  have heq : T.neighborSet x = {v₁, v₂} := by
    refine subset_antisymm ?_ ?_
    · intro z hz
      have hzab := hsubT hz
      have h1ab := hsub h1
      have h2ab := hsub h2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hzab h1ab h2ab ⊢
      rcases h1ab with rfl | rfl <;> rcases h2ab with rfl | rfl
      · exact (hne rfl).elim
      · exact hzab
      · exact hzab.symm
      · exact (hne rfl).elim
    · intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, mem_neighborSet] at hz ⊢
      rcases hz with rfl | rfl
      · exact hv₁
      · exact hv₂
  have hcard : (T.neighborSet x).ncard = 2 := by
    rw [heq, Set.ncard_pair hne]
  exact ((isHIST_def' T).mp hT).2 x hcard

/-- Every graph `Â_m(p₁, ..., p_m)` (`m ≥ 1`) has no HIST. -/
theorem not_hasHIST_shanTsuchiyaAGraph {m : ℕ} (hm : 1 ≤ m) (p : Fin m → ℕ) :
    ¬ (shanTsuchiyaAGraph p).HasHIST := by
  intro hhas
  obtain ⟨T, hTG, hT⟩ := (hasHIST_def _).mp hhas
  let hT_tree := hT.isTree
  let i₀ : Fin m := ⟨0, hm⟩
  let q := hT_tree.uniquePath .root (.base i₀)
  have hq_path : q.IsPath := hT_tree.uniquePath_isPath _ _
  cases hq : q with
  | @cons _ v _ hadj_rv r =>
    have hadj_G : (shanTsuchiyaAGraph p).Adj .root v := hTG hadj_rv
    cases hv : v with
    | root => simp [hv] at hadj_G
    | base i' => simp [hv] at hadj_G
    | mid i j =>
      subst hv
      cases hr : r with
      | @cons _ w _ hadj_mw r' =>
        have hnodup : q.support.Nodup := hq_path.support_nodup
        rw [hq, hr, Walk.support_cons, Walk.support_cons, List.nodup_cons, List.mem_cons] at hnodup
        have hnw : .root ≠ w := fun h ↦ hnodup.1 (Or.inr (h ▸ r'.start_mem_support))
        exact not_two_neighbors_of_isHIST_mid hTG hT
          (neighborSet_shanTsuchiyaAGraph_mid p i j).subset
          hadj_rv.symm hadj_mw hnw

private lemma neighborSet_shanTsuchiyaBGraph_base_zero (p : ℕ) :
    (shanTsuchiyaBGraph p).neighborSet (.base 0) =
      {.base 1, .mid 0 ⟨0, by simp⟩, .mid 0 ⟨1, by simp⟩} := by
  ext x
  rw [mem_neighborSet, shanTsuchiyaBGraph_adj]
  have hne : s(ShanTsuchiyaAVertex.base (p := shanTsuchiyaBProfile p) 0, x) ≠
      s(.mid 0 ⟨0, by simp⟩, .mid 0 ⟨1, by simp⟩) := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp at h1
  simp only [hne, or_false]
  cases x with
  | root => simp
  | base i => fin_cases i <;> simp
  | mid i j =>
    fin_cases i
    · have hj : (j = ⟨0, by simp⟩) ∨ (j = ⟨1, by simp⟩) := by
        rcases j with ⟨j, hj⟩
        change j < 2 at hj
        have : j = 0 ∨ j = 1 := by omega
        rcases this with rfl | rfl <;> simp
      simp [hj]
    · simp

private lemma neighborSet_shanTsuchiyaBGraph_mid_zero (p : ℕ) (k : Fin 2) :
    (shanTsuchiyaBGraph p).neighborSet
        (.mid 0 ⟨k.1, by rw [shanTsuchiyaBProfile_zero]; exact k.2⟩) =
      {.root, .base 0, .mid 0 ⟨1 - k.1, by rw [shanTsuchiyaBProfile_zero]; omega⟩} := by
  ext x
  rw [mem_neighborSet, shanTsuchiyaBGraph_adj]
  fin_cases k <;> cases x with
  | root => simp
  | base i => fin_cases i <;> simp
  | mid i j' =>
    fin_cases i
    · rcases j' with ⟨j, hj⟩
      change j < 2 at hj
      have hj' : j = 0 ∨ j = 1 := by omega
      rcases hj' with rfl | rfl
      · simp [Fin.ext_iff]
      · simp [Fin.ext_iff]
    · simp

/-- Every graph `B_p` has no HIST. -/
theorem not_hasHIST_shanTsuchiyaBGraph (p : ℕ) : ¬ (shanTsuchiyaBGraph p).HasHIST := by
  classical
  intro hhas
  obtain ⟨T, hTG, hT⟩ := (hasHIST_def _).mp hhas
  have ⟨hT_tree, hT_deg⟩ := (isHIST_def' T).mp hT
  let y₀ : ShanTsuchiyaAVertex (shanTsuchiyaBProfile p) := .mid 0 ⟨0, by simp⟩
  let y₁ : ShanTsuchiyaAVertex (shanTsuchiyaBProfile p) := .mid 0 ⟨1, by simp⟩
  have hmid1_no_two : ∀ (j : Fin (shanTsuchiyaBProfile p 1))
      {a b : ShanTsuchiyaAVertex (shanTsuchiyaBProfile p)},
      T.Adj (.mid 1 j) a → T.Adj (.mid 1 j) b → a ≠ b → False :=
    fun j {_ _} ha hb hab ↦
      not_two_neighbors_of_isHIST_mid hTG hT
        (neighborSet_shanTsuchiyaBGraph_mid_one p j).subset ha hb hab
  have hba10 : T.Adj (.base 1) (.base 0) ∧ (T.Adj (.base 0) y₀ ∨ T.Adj (.base 0) y₁) := by
    let q := hT_tree.uniquePath (.base 1) .root
    have hq_path : q.IsPath := hT_tree.uniquePath_isPath _ _
    cases hq : q with
    | @cons _ v _ hadj_1v r =>
      have hadj_G : (shanTsuchiyaBGraph p).Adj (.base 1) v := hTG hadj_1v
      rw [shanTsuchiyaBGraph_adj] at hadj_G
      rcases hadj_G with hadj_A | hmk
      · cases hv : v with
        | root => simp [hv] at hadj_A
        | base i =>
          have hi0 : i = 0 := by
            fin_cases i
            · rfl
            · simp [hv] at hadj_A
          subst hi0; subst hv
          refine ⟨hadj_1v, ?_⟩
          cases hr : r with
          | @cons _ w₂ _ hadj_0w r' =>
            have hw2_mem : w₂ ∈ (shanTsuchiyaBGraph p).neighborSet (.base 0) := hTG hadj_0w
            rw [neighborSet_shanTsuchiyaBGraph_base_zero] at hw2_mem
            have hnodup : q.support.Nodup := hq_path.support_nodup
            rw [hq, hr, Walk.support_cons, Walk.support_cons, List.nodup_cons,
              List.mem_cons] at hnodup
            have hw2_ne : w₂ ≠ .base 1 := fun h ↦
              hnodup.1 (Or.inr (h.symm ▸ r'.start_mem_support))
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw2_mem
            rcases hw2_mem with rfl | rfl | rfl
            · exact (hw2_ne rfl).elim
            · exact Or.inl hadj_0w
            · exact Or.inr hadj_0w
        | mid i j =>
          have hi1 : i = 1 := by
            fin_cases i
            · simp [hv] at hadj_A
            · rfl
          subst hi1; subst hv
          cases hr : r with
          | @cons _ w _ hadj_mw r' =>
            have hnodup : q.support.Nodup := hq_path.support_nodup
            rw [hq, hr, Walk.support_cons, Walk.support_cons, List.nodup_cons,
              List.mem_cons] at hnodup
            have hnw : .base 1 ≠ w := fun h ↦ hnodup.1 (Or.inr (h ▸ r'.start_mem_support))
            exact (hmid1_no_two j hadj_1v.symm hadj_mw hnw).elim
      · rcases Sym2.eq_iff.mp hmk with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp at h1
  have hb0_sub : T.neighborSet (.base 0) ⊆ {.base 1, y₀, y₁} :=
    (neighborSet_mono hTG (.base 0)).trans (neighborSet_shanTsuchiyaBGraph_base_zero p).subset
  have hcard_ge_two : 2 ≤ (T.neighborSet (.base 0)).ncard := by
    rcases hba10.2 with h0y | h0y
    · have hsub : {.base 1, y₀} ⊆ T.neighborSet (.base 0) := by
        intro z hz
        rcases hz with rfl | rfl
        · exact hba10.1.symm
        · exact h0y
      have hne : (ShanTsuchiyaAVertex.base (p := shanTsuchiyaBProfile p) 1) ≠ y₀ := by simp [y₀]
      simpa [Set.ncard_pair hne] using Set.ncard_le_ncard hsub (Set.toFinite _)
    · have hsub : {.base 1, y₁} ⊆ T.neighborSet (.base 0) := by
        intro z hz
        rcases hz with rfl | rfl
        · exact hba10.1.symm
        · exact h0y
      have hne : (ShanTsuchiyaAVertex.base (p := shanTsuchiyaBProfile p) 1) ≠ y₁ := by simp [y₁]
      simpa [Set.ncard_pair hne] using Set.ncard_le_ncard hsub (Set.toFinite _)
  have hcard_ge_three : 3 ≤ (T.neighborSet (.base 0)).ncard := by
    have hne2 := hT_deg (.base 0)
    omega
  have hb0y0 : T.Adj (.base 0) y₀ := by
    by_contra hn
    have hsub : T.neighborSet (.base 0) ⊆ {.base 1, y₁} := by
      intro z hz
      have hzm := hb0_sub hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hzm ⊢
      rcases hzm with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact (hn hz).elim
      · exact Or.inr rfl
    have hle := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_insert_le _ _)
    rw [Set.ncard_singleton] at hle
    omega
  have hb0y1 : T.Adj (.base 0) y₁ := by
    by_contra hn
    have hsub : T.neighborSet (.base 0) ⊆ {.base 1, y₀} := by
      intro z hz
      have hzm := hb0_sub hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hzm ⊢
      rcases hzm with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (hn hz).elim
    have hle := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_insert_le _ _)
    rw [Set.ncard_singleton] at hle
    omega
  have hnot_y01 : ¬ T.Adj y₀ y₁ := by
    intro hy01
    have hpath : (Walk.cons hb0y0 (Walk.cons hy01 .nil)).IsPath := by
      rw [Walk.cons_isPath_iff]
      refine ⟨Walk.IsPath.cons Walk.IsPath.nil (by simp [hy01.ne]), ?_⟩
      simp [y₀, y₁]
    have heq := hT_tree.isAcyclic.subsingleton_path (.base 0) y₁ |>.elim
      ⟨_, hpath⟩ (Path.singleton hb0y1)
    have hlen := congrArg (fun x : T.Path (.base 0) y₁ ↦ x.1.length) heq
    simp [Path.singleton] at hlen
  have hroot_y : T.Adj .root y₀ ∨ T.Adj .root y₁ := by
    let q := hT_tree.uniquePath .root (.base 0)
    have hq_path : q.IsPath := hT_tree.uniquePath_isPath _ _
    cases hq : q with
    | @cons _ v _ hadj_rv r =>
      have hadj_G : (shanTsuchiyaBGraph p).Adj .root v := hTG hadj_rv
      rw [shanTsuchiyaBGraph_adj] at hadj_G
      rcases hadj_G with hadj_A | hmk
      · cases hv : v with
        | root => simp [hv] at hadj_A
        | base i => simp [hv] at hadj_A
        | mid i j =>
          subst hv
          fin_cases i
          · rcases j with ⟨j, hj⟩
            change j < 2 at hj
            have hj' : j = 0 ∨ j = 1 := by omega
            rcases hj' with rfl | rfl
            · exact Or.inl hadj_rv
            · exact Or.inr hadj_rv
          · cases hr : r with
            | @cons _ w _ hadj_mw r' =>
              have hnodup : q.support.Nodup := hq_path.support_nodup
              rw [hq, hr, Walk.support_cons, Walk.support_cons, List.nodup_cons,
                List.mem_cons] at hnodup
              have hnw : .root ≠ w := fun h ↦ hnodup.1 (Or.inr (h ▸ r'.start_mem_support))
              exact (hmid1_no_two j hadj_rv.symm hadj_mw hnw).elim
      · rcases Sym2.eq_iff.mp hmk with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp at h1
  rcases hroot_y with hry0 | hry1
  · have hns : T.neighborSet y₀ = {.root, .base 0} := by
      ext z
      refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
      · have hzm := neighborSet_mono hTG y₀ hz
        have hns0 := neighborSet_shanTsuchiyaBGraph_mid_zero p 0
        rw [show (.mid 0 ⟨(0 : Fin 2).1, by simp⟩ :
            ShanTsuchiyaAVertex (shanTsuchiyaBProfile p)) = y₀ from rfl] at hns0
        rw [hns0] at hzm
        simp only [Fin.val_zero, Nat.sub_zero, Set.mem_insert_iff, Set.mem_singleton_iff] at hzm ⊢
        rcases hzm with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact (hnot_y01 hz).elim
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, mem_neighborSet] at hz ⊢
        rcases hz with rfl | rfl
        · exact hry0.symm
        · exact hb0y0.symm
    exact hT_deg y₀ (by rw [hns, Set.ncard_pair (by simp)])
  · have hns : T.neighborSet y₁ = {.root, .base 0} := by
      ext z
      refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
      · have hzm := neighborSet_mono hTG y₁ hz
        have hns1 := neighborSet_shanTsuchiyaBGraph_mid_zero p 1
        rw [show (.mid 0 ⟨(1 : Fin 2).1, by simp⟩ :
            ShanTsuchiyaAVertex (shanTsuchiyaBProfile p)) = y₁ from rfl] at hns1
        rw [hns1] at hzm
        simp only [Fin.val_one, Nat.sub_self, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hzm ⊢
        rcases hzm with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact (hnot_y01 hz.symm).elim
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, mem_neighborSet] at hz ⊢
        rcases hz with rfl | rfl
        · exact hry1.symm
        · exact hb0y1.symm
    exact hT_deg y₁ (by rw [hns, Set.ncard_pair (by simp)])

/-- No graph in the Shan–Tsuchiya exception family `𝒜 ∪ ℬ` has a HIST. -/
theorem InShanTsuchiyaFamily.not_hasHIST {V : Type*} {G : SimpleGraph V}
    (hG : InShanTsuchiyaFamily G) : ¬ G.HasHIST := by
  intro hhas
  rcases hG with ⟨m, p, hm, _, ⟨e⟩⟩ | ⟨p, _, ⟨e⟩⟩
  · exact not_hasHIST_shanTsuchiyaAGraph hm p (e.hasHIST_iff.mp hhas)
  · exact not_hasHIST_shanTsuchiyaBGraph p (e.hasHIST_iff.mp hhas)

private lemma iso_ediam_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : H.ediam = G.ediam := by
  rw [ediam_def, ediam_def]
  apply le_antisymm
  · refine iSup_le fun p ↦ ?_
    have h := e.edist_eq (e.symm p.1) (e.symm p.2)
    rw [e.apply_symm_apply, e.apply_symm_apply] at h
    rw [h]
    exact le_iSup (fun q : V × V ↦ G.edist q.1 q.2) (e.symm p.1, e.symm p.2)
  · refine iSup_le fun p ↦ ?_
    rw [← e.edist_eq p.1 p.2]
    exact le_iSup (fun q : W × W ↦ H.edist q.1 q.2) (e p.1, e p.2)

private lemma iso_diam_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : H.diam = G.diam := by
  rw [diam, diam, iso_ediam_eq e]

private lemma edist_shanTsuchiyaAGraph_le_two {m : ℕ} (p : Fin m → ℕ)
    (hp : ∀ i, 1 ≤ p i) (x y : ShanTsuchiyaAVertex p) :
    (shanTsuchiyaAGraph p).edist x y ≤ 2 := by
  cases x with
  | root =>
    cases y with
    | root => simp
    | base i =>
      exact edist_le (Walk.cons (shanTsuchiyaAGraph_adj_root_mid p i ⟨0, hp i⟩)
        (Walk.cons ((shanTsuchiyaAGraph_adj_mid_base p i i _).mpr rfl) .nil))
    | mid i j =>
      exact (edist_le (Walk.cons (shanTsuchiyaAGraph_adj_root_mid p i j) .nil)).trans (by simp)
  | base i₁ =>
    cases y with
    | root =>
      exact edist_le (Walk.cons ((shanTsuchiyaAGraph_adj_base_mid p i₁ i₁ ⟨0, hp i₁⟩).mpr rfl)
        (Walk.cons (shanTsuchiyaAGraph_adj_mid_root p i₁ _) .nil))
    | base i₂ =>
      by_cases h : i₁ = i₂
      · subst h; simp
      · exact (edist_le (Walk.cons ((shanTsuchiyaAGraph_adj_base_base p i₁ i₂).mpr h)
          .nil)).trans (by simp)
    | mid i₂ j =>
      by_cases h : i₁ = i₂
      · exact (edist_le (Walk.cons ((shanTsuchiyaAGraph_adj_base_mid p i₁ i₂ j).mpr h)
          .nil)).trans (by simp)
      · exact edist_le (Walk.cons ((shanTsuchiyaAGraph_adj_base_base p i₁ i₂).mpr h)
          (Walk.cons ((shanTsuchiyaAGraph_adj_base_mid p i₂ i₂ j).mpr rfl) .nil))
  | mid i₁ j₁ =>
    cases y with
    | root =>
      exact (edist_le (Walk.cons (shanTsuchiyaAGraph_adj_mid_root p i₁ j₁) .nil)).trans (by simp)
    | base i₂ =>
      by_cases h : i₁ = i₂
      · exact (edist_le (Walk.cons ((shanTsuchiyaAGraph_adj_mid_base p i₂ i₁ j₁).mpr h.symm)
          .nil)).trans (by simp)
      · exact edist_le (Walk.cons ((shanTsuchiyaAGraph_adj_mid_base p i₁ i₁ j₁).mpr rfl)
          (Walk.cons ((shanTsuchiyaAGraph_adj_base_base p i₁ i₂).mpr h) .nil))
    | mid i₂ j₂ =>
      exact edist_le (Walk.cons (shanTsuchiyaAGraph_adj_mid_root p i₁ j₁)
        (Walk.cons (shanTsuchiyaAGraph_adj_root_mid p i₂ j₂) .nil))

/-- Every graph `Â_m(p₁, ..., p_m)` with `m ≥ 1` and `p_i ≥ 1` has extended diameter `2`. -/
theorem ediam_shanTsuchiyaAGraph {m : ℕ} (hm : 1 ≤ m) (p : Fin m → ℕ)
    (hp : ∀ i, 1 ≤ p i) : (shanTsuchiyaAGraph p).ediam = 2 := by
  apply le_antisymm
  · exact ediam_le_of_edist_le (edist_shanTsuchiyaAGraph_le_two p hp)
  · let i₀ : Fin m := ⟨0, hm⟩
    have h2 : (shanTsuchiyaAGraph p).edist .root (.base i₀) = 2 := by
      rw [edist_eq_two_iff]
      refine ⟨by simp, not_shanTsuchiyaAGraph_adj_root_base p i₀, .mid i₀ ⟨0, hp i₀⟩, ?_⟩
      rw [mem_commonNeighbors]
      exact ⟨shanTsuchiyaAGraph_adj_root_mid p i₀ _,
        (shanTsuchiyaAGraph_adj_base_mid p i₀ i₀ _).mpr rfl⟩
    exact h2 ▸ edist_le_ediam

/-- Every graph `Â_m(p₁, ..., p_m)` with `m ≥ 1` and `p_i ≥ 1` has diameter `2`. -/
theorem diam_shanTsuchiyaAGraph {m : ℕ} (hm : 1 ≤ m) (p : Fin m → ℕ)
    (hp : ∀ i, 1 ≤ p i) : (shanTsuchiyaAGraph p).diam = 2 := by
  have hediam := ediam_shanTsuchiyaAGraph hm p hp
  have hne : (shanTsuchiyaAGraph p).ediam ≠ ⊤ := by rw [hediam]; decide
  have hcast : (((shanTsuchiyaAGraph p).diam : ℕ) : ℕ∞) = 2 :=
    (natCast_diam_eq_ediam_iff.mpr hne).trans hediam
  exact Nat.cast_injective hcast

/-- Every graph `B_p` with `p ≥ 1` has extended diameter `2`. -/
theorem ediam_shanTsuchiyaBGraph {p : ℕ} (hp : 1 ≤ p) :
    (shanTsuchiyaBGraph p).ediam = 2 := by
  have hprof : ∀ i : Fin 2, 1 ≤ shanTsuchiyaBProfile p i := fun i ↦ by
    fin_cases i
    · simp
    · simpa using hp
  apply le_antisymm
  · exact (ediam_anti le_sup_left).trans (ediam_shanTsuchiyaAGraph (by decide) _ hprof).le
  · have h2 : (shanTsuchiyaBGraph p).edist .root (.base 0) = 2 := by
      rw [edist_eq_two_iff]
      refine ⟨by simp, ?_, .mid 0 ⟨0, by simp⟩, ?_⟩
      · rw [shanTsuchiyaBGraph_adj]
        rintro (h | h)
        · exact not_shanTsuchiyaAGraph_adj_root_base _ _ h
        · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp at h1
      · rw [mem_commonNeighbors, shanTsuchiyaBGraph_adj, shanTsuchiyaBGraph_adj]
        exact ⟨Or.inl (shanTsuchiyaAGraph_adj_root_mid _ 0 _),
          Or.inl ((shanTsuchiyaAGraph_adj_base_mid _ 0 0 _).mpr rfl)⟩
    exact h2 ▸ edist_le_ediam

/-- Every graph `B_p` with `p ≥ 1` has diameter `2`. -/
theorem diam_shanTsuchiyaBGraph {p : ℕ} (hp : 1 ≤ p) :
    (shanTsuchiyaBGraph p).diam = 2 := by
  have hediam := ediam_shanTsuchiyaBGraph hp
  have hne : (shanTsuchiyaBGraph p).ediam ≠ ⊤ := by rw [hediam]; decide
  have hcast : (((shanTsuchiyaBGraph p).diam : ℕ) : ℕ∞) = 2 :=
    (natCast_diam_eq_ediam_iff.mpr hne).trans hediam
  exact Nat.cast_injective hcast

/-- Every graph in the Shan–Tsuchiya exception family `𝒜 ∪ ℬ` has diameter `2`. -/
theorem InShanTsuchiyaFamily.diam_eq_two {V : Type*} {G : SimpleGraph V}
    (hG : InShanTsuchiyaFamily G) : G.diam = 2 := by
  rcases hG with ⟨m, p, hm, hp, ⟨e⟩⟩ | ⟨p, hp, ⟨e⟩⟩
  · rw [← iso_diam_eq e]
    exact diam_shanTsuchiyaAGraph hm p hp
  · rw [← iso_diam_eq e]
    exact diam_shanTsuchiyaBGraph hp

end ShanTsuchiya

end PaperLib.SimpleGraph
