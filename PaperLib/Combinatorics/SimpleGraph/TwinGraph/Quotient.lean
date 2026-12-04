module

public import PaperLib.Combinatorics.SimpleGraph.TwinGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Diam

import PaperLib.Combinatorics.VertexSpan.Metric

/-!
# The Twin Quotient Graph, Vertex-Class Types, and Diameter Comparison

This module develops the twin quotient graph `PaperLib.SimpleGraph.twinGraph` on
`PaperLib.SimpleGraph.TwinClass G`, vertex-class type classification (`(1)`, `(K)`, `(N)`, `(1K)`,
`(1N)`, `(KN)`), non-singleton count `PaperLib.SimpleGraph.twinAlpha`, universal representative
adjacency, exact non-twin quotient distances, and the diameter comparison between `G` and
`twinGraph G` under standard Lean axioms.

## Main definitions

* `PaperLib.SimpleGraph.TwinClass`, `PaperLib.SimpleGraph.toTwinClass`,
  `PaperLib.SimpleGraph.TwinClass.carrier`, `PaperLib.SimpleGraph.twinGraph`: The twin-equivalence
  quotient vertex type, canonical projection, class carriers, and induced twin quotient graph.
* `PaperLib.SimpleGraph.Iso.twinClassEquiv` and `PaperLib.SimpleGraph.Iso.twinGraphIso`:
  Canonical equivalence and graph isomorphism between twin quotients induced by `G ≃g H`.
* `PaperLib.SimpleGraph.IsTwinTypeOne`, `PaperLib.SimpleGraph.IsTwinTypeK`,
  `PaperLib.SimpleGraph.IsTwinTypeN`, `PaperLib.SimpleGraph.IsTwinTypeOneK`,
  `PaperLib.SimpleGraph.IsTwinTypeOneN`, `PaperLib.SimpleGraph.IsTwinTypeKN`, and
  `PaperLib.SimpleGraph.twinAlpha`: Twin-class vertex types `(1)`, `(K)`, `(N)`, their unions, and
  the count `α(G*)` of non-singleton twin classes.

## Main results

* `PaperLib.SimpleGraph.twinGraph_adj_iff_forall`: Universal representative adjacency in
  `twinGraph G`.
* `PaperLib.SimpleGraph.isTwinTypeOne_or_K_or_N`: Trichotomy of twin-class types `(1)`, `(K)`,
  `(N)`.
* `PaperLib.SimpleGraph.edist_twinGraph_eq_of_ne` and
  `PaperLib.SimpleGraph.Connected.dist_twinGraph_eq_of_ne`: Exact equality of `edist` and `dist`
  between distinct twin classes.
* `PaperLib.SimpleGraph.Connected.diam_twinGraph_le`,
  `PaperLib.SimpleGraph.Connected.diam_twinGraph_eq_of_three_le`,
  `PaperLib.SimpleGraph.Connected.diam_twinGraph_lt_iff_eq_top`, and
  `PaperLib.SimpleGraph.eccent_twinGraph_eq_of_no_twin`: Diameter comparison between `G` and
  `twinGraph G`, strict-drop characterization (`twinGraph G = ⊤`), and eccentricity preservation
  for twin-free vertices.

## References

* A. Brandstädt, V. B. Le, and J. P. Spinrad, *Graph Classes: A Survey*, Society for Industrial and
  Applied Mathematics, 1999, doi:10.1137/1.9780898719796.
* B. Bollobás, *Modern Graph Theory*, Graduate Texts in Mathematics, Springer, New York, 1998,
  doi:10.1007/978-1-4612-0619-4.
* R. M. McConnell and J. P. Spinrad, *Modular decomposition and transitive orientation*, Discrete
  Math. (1999), doi:10.1016/s0012-365x(98)00319-7.
* H. L. Bodlaender and R. H. Möhring, *The Pathwidth and Treewidth of Cographs*, SIAM J. Discrete
  Math. (1993), doi:10.1137/0406014.
* G. Chartrand, L. Eroh, M. A. Johnson, and O. R. Oellermann, *Resolvability in graphs and the
  metric dimension of a graph*, Discrete Appl. Math. (2000), doi:10.1016/s0166-218x(00)00198-0.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section TwinQuotient

variable {V W : Type*}

/-- The type of twin-equivalence classes of vertices of `G`. -/
abbrev TwinClass (G : SimpleGraph V) : Type _ :=
  Quotient (twinSetoid G)

/-- Canonical projection sending a vertex `v : V` to its twin class in `TwinClass G`. -/
def toTwinClass (G : SimpleGraph V) (v : V) : TwinClass G :=
  Quotient.mk (twinSetoid G) v

/-- Definitional unfolding of `PaperLib.SimpleGraph.toTwinClass`. -/
theorem toTwinClass_def (G : SimpleGraph V) (v : V) :
    toTwinClass G v = Quotient.mk (twinSetoid G) v := by rfl

/-- Surjectivity of `PaperLib.SimpleGraph.toTwinClass`. -/
theorem toTwinClass_surjective (G : SimpleGraph V) : Function.Surjective (toTwinClass G) :=
  Quotient.mk_surjective

/-- Two vertices have the same twin class if and only if they are equal or twins in `G`. -/
theorem toTwinClass_eq_iff {G : SimpleGraph V} {u v : V} :
    toTwinClass G u = toTwinClass G v ↔ u = v ∨ IsTwin G u v :=
  Quotient.eq.trans twinSetoid_rel_iff

/-- Concrete nontriviality witness: `TwinClass (pathGraph 3)` has at least two distinct
classes. -/
theorem nontrivial_twinClass_pathGraph_three : Nontrivial (TwinClass (pathGraph 3)) := by
  refine ⟨toTwinClass (pathGraph 3) 0, toTwinClass (pathGraph 3) 1, fun h ↦ ?_⟩
  rcases toTwinClass_eq_iff.mp h with h01 | htw
  · exact absurd h01 (by decide)
  · exact not_isTwin_pathGraph_three_zero_one htw

/-- The underlying set of vertices in `V` belonging to a twin class `c : TwinClass G`. -/
def TwinClass.carrier {G : SimpleGraph V} (c : TwinClass G) : Set V :=
  {v : V | toTwinClass G v = c}

/-- Definitional unfolding of `PaperLib.SimpleGraph.TwinClass.carrier`. -/
theorem TwinClass.carrier_def {G : SimpleGraph V} (c : TwinClass G) :
    TwinClass.carrier c = {v : V | toTwinClass G v = c} := by rfl

/-- Membership in `TwinClass.carrier c` is equivalent to `toTwinClass G v = c`. -/
@[simp]
theorem TwinClass.mem_carrier_iff {G : SimpleGraph V} {c : TwinClass G} {v : V} :
    v ∈ TwinClass.carrier c ↔ toTwinClass G v = c := by rfl

/-- Every vertex belongs to the carrier of its own twin class. -/
theorem self_mem_toTwinClass_carrier (G : SimpleGraph V) (v : V) :
    v ∈ TwinClass.carrier (toTwinClass G v) :=
  (TwinClass.mem_carrier_iff).mpr rfl

/-- Every twin class is nonempty. -/
theorem TwinClass.carrier_nonempty {G : SimpleGraph V} (c : TwinClass G) :
    (TwinClass.carrier c).Nonempty := by
  obtain ⟨v, rfl⟩ := toTwinClass_surjective G c
  exact ⟨v, self_mem_toTwinClass_carrier G v⟩

/-- Every twin class is a twin-set of `G`. -/
theorem TwinClass.isTwinSet_carrier {G : SimpleGraph V} (c : TwinClass G) :
    IsTwinSet G (TwinClass.carrier c) := by
  rw [isTwinSet_def]
  intro u hu v hv huv
  rw [TwinClass.mem_carrier_iff] at hu hv
  have heq : toTwinClass G u = toTwinClass G v := hu.trans hv.symm
  exact (toTwinClass_eq_iff.mp heq).resolve_left huv

/-- Distinct twin classes have disjoint carriers. -/
theorem TwinClass.carrier_disjoint {G : SimpleGraph V} {c₁ c₂ : TwinClass G} (hne : c₁ ≠ c₂) :
    Disjoint (TwinClass.carrier c₁) (TwinClass.carrier c₂) :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)

/-- Every twin class in a finite graph has positive cardinality. -/
theorem TwinClass.ncard_pos [Finite V] {G : SimpleGraph V} (c : TwinClass G) :
    0 < (TwinClass.carrier c).ncard :=
  (Set.ncard_pos (Set.toFinite _)).mpr (TwinClass.carrier_nonempty c)

/-- A twin class is a maximal twin-set: no vertex outside `TwinClass.carrier c` is a twin of any
vertex in `TwinClass.carrier c`. -/
theorem TwinClass.not_isTwin_of_mem_of_not_mem {G : SimpleGraph V} {c : TwinClass G} {u v : V}
    (hu : u ∈ TwinClass.carrier c) (hv : v ∉ TwinClass.carrier c) : ¬ IsTwin G u v :=
  fun htw ↦ hv ((toTwinClass_eq_iff.mpr (Or.inr htw.symm)).trans hu)

/-- The *twin quotient graph* `twinGraph G` on `TwinClass G`, where distinct classes `c₁ ≠ c₂`
are adjacent when some vertex of `c₁` is adjacent to some vertex of `c₂` in `G`. -/
def twinGraph (G : SimpleGraph V) : SimpleGraph (TwinClass G) where
  Adj c₁ c₂ :=
    c₁ ≠ c₂ ∧ ∃ u ∈ TwinClass.carrier c₁, ∃ v ∈ TwinClass.carrier c₂, G.Adj u v
  symm := ⟨fun _ _ ⟨hne, u, hu, v, hv, hadj⟩ ↦ ⟨hne.symm, v, hv, u, hu, hadj.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of adjacency in `PaperLib.SimpleGraph.twinGraph`. -/
theorem twinGraph_adj_def (G : SimpleGraph V) (c₁ c₂ : TwinClass G) :
    (twinGraph G).Adj c₁ c₂ ↔
      c₁ ≠ c₂ ∧ ∃ u ∈ TwinClass.carrier c₁, ∃ v ∈ TwinClass.carrier c₂, G.Adj u v :=
  Iff.rfl

/-- **Universal representative adjacency**: two twin classes `c₁` and `c₂` are adjacent in
`twinGraph G` if and only if every vertex in `c₁` is adjacent in `G` to every vertex in `c₂`. -/
theorem twinGraph_adj_iff_forall {G : SimpleGraph V} {c₁ c₂ : TwinClass G} :
    (twinGraph G).Adj c₁ c₂ ↔
      ∀ u ∈ TwinClass.carrier c₁, ∀ v ∈ TwinClass.carrier c₂, G.Adj u v := by
  refine ⟨?_, fun hall ↦ ?_⟩
  · rintro ⟨hne, u₀, hu₀, v₀, hv₀, hadj₀⟩ u hu v hv
    have hdisj := TwinClass.carrier_disjoint hne
    have hv₀_ne_u₀ : v₀ ≠ u₀ := fun e ↦ Set.disjoint_left.mp hdisj hu₀ (e ▸ hv₀)
    have hv₀_ne_u : v₀ ≠ u := fun e ↦ Set.disjoint_left.mp hdisj hu (e ▸ hv₀)
    have hadj_uv₀ : G.Adj u v₀ := by
      rcases eq_or_ne u₀ u with rfl | hne_u
      · exact hadj₀
      · exact ((isTwinSet_def G (TwinClass.carrier c₁)).mp
          (TwinClass.isTwinSet_carrier c₁) hu₀ hu hne_u |>.adj_iff_of_ne
          hv₀_ne_u₀ hv₀_ne_u).mp hadj₀
    rcases eq_or_ne v₀ v with rfl | hne_v
    · exact hadj_uv₀
    · have hu_ne_v₀ : u ≠ v₀ := hv₀_ne_u.symm
      have hu_ne_v : u ≠ v := fun e ↦ Set.disjoint_left.mp hdisj hu (e.symm ▸ hv)
      exact ((isTwinSet_def G (TwinClass.carrier c₂)).mp
        (TwinClass.isTwinSet_carrier c₂) hv₀ hv hne_v |>.adj_iff_of_ne_left
        hu_ne_v₀ hu_ne_v).mp hadj_uv₀
  · obtain ⟨u, hu⟩ := TwinClass.carrier_nonempty c₁
    obtain ⟨v, hv⟩ := TwinClass.carrier_nonempty c₂
    have hne : c₁ ≠ c₂ := fun heq ↦ G.loopless.irrefl u (hall u hu u (heq ▸ hu))
    exact ⟨hne, u, hu, v, hv, hall u hu v hv⟩

/-- For vertices in distinct twin classes, adjacency in `twinGraph G` coincides with adjacency in
`G`. -/
theorem twinGraph_adj_toTwinClass_iff {G : SimpleGraph V} {u v : V}
    (hne : toTwinClass G u ≠ toTwinClass G v) :
    (twinGraph G).Adj (toTwinClass G u) (toTwinClass G v) ↔ G.Adj u v :=
  ⟨fun h ↦ twinGraph_adj_iff_forall.mp h u (self_mem_toTwinClass_carrier G u)
    v (self_mem_toTwinClass_carrier G v),
    fun hadj ↦ ⟨hne, u, self_mem_toTwinClass_carrier G u,
      v, self_mem_toTwinClass_carrier G v, hadj⟩⟩

/-- Canonical equivalence of twin classes induced by a graph isomorphism `f : G ≃g H`. -/
def Iso.twinClassEquiv {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
    TwinClass G ≃ TwinClass H where
  toFun := Quotient.map' f fun _ _ h ↦ by
    rw [twinSetoid_rel_iff] at h ⊢
    exact h.imp (congrArg f) fun htw ↦ (Iso.isTwin_iff f).mpr htw
  invFun := Quotient.map' f.symm fun _ _ h ↦ by
    rw [twinSetoid_rel_iff] at h ⊢
    exact h.imp (congrArg f.symm) fun htw ↦ (Iso.isTwin_iff f.symm).mpr htw
  left_inv c := by
    obtain ⟨v, rfl⟩ := toTwinClass_surjective G c
    exact congrArg (toTwinClass G) (f.symm_apply_apply v)
  right_inv d := by
    obtain ⟨w, rfl⟩ := toTwinClass_surjective H d
    exact congrArg (toTwinClass H) (f.apply_symm_apply w)

/-- `Iso.twinClassEquiv` commutes with `toTwinClass`. -/
@[simp]
theorem Iso.twinClassEquiv_toTwinClass {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    (v : V) : Iso.twinClassEquiv f (toTwinClass G v) = toTwinClass H (f v) := by rfl

/-- Carrier of an image twin class under `Iso.twinClassEquiv f`. -/
theorem Iso.carrier_twinClassEquiv {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    (c : TwinClass G) : TwinClass.carrier (Iso.twinClassEquiv f c) = f '' TwinClass.carrier c := by
  ext w
  simp only [TwinClass.mem_carrier_iff, Set.mem_image]
  refine ⟨fun hw ↦ ?_, ?_⟩
  · obtain ⟨v, rfl⟩ := f.surjective w
    refine ⟨v, ?_, rfl⟩
    exact (Iso.twinClassEquiv f).injective ((Iso.twinClassEquiv_toTwinClass f v).symm.trans hw)
  · rintro ⟨v, hv, rfl⟩
    rw [← Iso.twinClassEquiv_toTwinClass f v, hv]

/-- Canonical isomorphism `twinGraph G ≃g twinGraph H` induced by `f : G ≃g H`. -/
def Iso.twinGraphIso {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
    twinGraph G ≃g twinGraph H where
  toEquiv := Iso.twinClassEquiv f
  map_rel_iff' {c₁ c₂} := by
    rw [twinGraph_adj_iff_forall, twinGraph_adj_iff_forall, Iso.carrier_twinClassEquiv f,
      Iso.carrier_twinClassEquiv f]
    simp [f.map_rel_iff]

/-! ### Twin-class vertex types `(1)`, `(K)`, `(N)` and `twinAlpha` -/

/-- A twin class `c` has *type `(1)`* if it contains exactly one vertex. -/
def IsTwinTypeOne (G : SimpleGraph V) (c : TwinClass G) : Prop :=
  (TwinClass.carrier c).ncard = 1

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsTwinTypeOne`. -/
theorem isTwinTypeOne_def (G : SimpleGraph V) (c : TwinClass G) :
    IsTwinTypeOne G c ↔ (TwinClass.carrier c).ncard = 1 := Iff.rfl

/-- A twin class `c` has *type `(K)`* if `TwinClass.carrier c` has at least two vertices and
induces a clique in `G`. -/
def IsTwinTypeK (G : SimpleGraph V) (c : TwinClass G) : Prop :=
  (TwinClass.carrier c).Nontrivial ∧ G.IsClique (TwinClass.carrier c)

/-- A twin class `c` has *type `(N)`* if `TwinClass.carrier c` has at least two vertices and
induces an independent set in `G`. -/
def IsTwinTypeN (G : SimpleGraph V) (c : TwinClass G) : Prop :=
  (TwinClass.carrier c).Nontrivial ∧ G.IsIndepSet (TwinClass.carrier c)

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsTwinTypeN`. -/
theorem isTwinTypeN_def (G : SimpleGraph V) (c : TwinClass G) :
    IsTwinTypeN G c ↔ (TwinClass.carrier c).Nontrivial ∧ G.IsIndepSet (TwinClass.carrier c) :=
  Iff.rfl

/-- A twin class `c` has *type `(1K)`* if it has type `(1)` or type `(K)`. -/
def IsTwinTypeOneK (G : SimpleGraph V) (c : TwinClass G) : Prop :=
  IsTwinTypeOne G c ∨ IsTwinTypeK G c

/-- A twin class `c` has *type `(1N)`* if it has type `(1)` or type `(N)`. -/
def IsTwinTypeOneN (G : SimpleGraph V) (c : TwinClass G) : Prop :=
  IsTwinTypeOne G c ∨ IsTwinTypeN G c

/-- A twin class `c` has *type `(KN)`* if it has type `(K)` or type `(N)`. -/
def IsTwinTypeKN (G : SimpleGraph V) (c : TwinClass G) : Prop :=
  IsTwinTypeK G c ∨ IsTwinTypeN G c

/-- Number `α(G*)` of twin classes of `G` of type `(K)` or `(N)`. -/
noncomputable def twinAlpha (G : SimpleGraph V) : ℕ :=
  {c : TwinClass G | IsTwinTypeKN G c}.ncard

/-- Definitional unfolding of `PaperLib.SimpleGraph.twinAlpha`. -/
theorem twinAlpha_def (G : SimpleGraph V) :
    twinAlpha G = {c : TwinClass G | IsTwinTypeKN G c}.ncard := by rfl

/-- Mutual exclusion of type `(1)` and type `(K)`. -/
theorem IsTwinTypeOne.not_isTwinTypeK {G : SimpleGraph V} {c : TwinClass G}
    (h : IsTwinTypeOne G c) : ¬ IsTwinTypeK G c := fun hk ↦ by
  obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp h
  exact hk.1.not_subsingleton (hx ▸ Set.subsingleton_singleton)

/-- Mutual exclusion of type `(1)` and type `(N)`. -/
theorem IsTwinTypeOne.not_isTwinTypeN {G : SimpleGraph V} {c : TwinClass G}
    (h : IsTwinTypeOne G c) : ¬ IsTwinTypeN G c := fun hn ↦ by
  obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp h
  exact hn.1.not_subsingleton (hx ▸ Set.subsingleton_singleton)

/-- Mutual exclusion of type `(K)` and type `(N)`. -/
theorem IsTwinTypeK.not_isTwinTypeN {G : SimpleGraph V} {c : TwinClass G}
    (hk : IsTwinTypeK G c) : ¬ IsTwinTypeN G c := by
  rintro ⟨_, hind⟩
  obtain ⟨u, hu, v, hv, huv⟩ := hk.1
  exact absurd (hk.2 hu hv huv) (hind hu hv huv)

/-- **Trichotomy of twin-class types**: every twin class has type `(1)`, `(K)`, or `(N)`. -/
theorem isTwinTypeOne_or_K_or_N (G : SimpleGraph V) (c : TwinClass G) :
    IsTwinTypeOne G c ∨ IsTwinTypeK G c ∨ IsTwinTypeN G c := by
  rcases (TwinClass.carrier c).subsingleton_or_nontrivial with hsub | hnt
  · obtain ⟨u, hu⟩ := TwinClass.carrier_nonempty c
    exact Or.inl (Set.ncard_eq_one.mpr ⟨u, hsub.eq_singleton_of_mem hu⟩)
  · rcases (TwinClass.isTwinSet_carrier c).isClique_or_isIndepSet with hcl | hind
    · exact Or.inr (Or.inl ⟨hnt, hcl⟩)
    · exact Or.inr (Or.inr ⟨hnt, hind⟩)

/-- A twin class has type `(1K)` if and only if its carrier is a clique. -/
theorem isTwinTypeOneK_iff_isClique {G : SimpleGraph V} {c : TwinClass G} :
    IsTwinTypeOneK G c ↔ G.IsClique (TwinClass.carrier c) := by
  refine ⟨?_, fun hcl ↦ ?_⟩
  · rintro (h1 | hk)
    · obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp h1
      rw [hx]; exact Set.pairwise_singleton x G.Adj
    · exact hk.2
  · rcases isTwinTypeOne_or_K_or_N G c with h1 | hk | hn
    · exact Or.inl h1
    · exact Or.inr hk
    · exact False.elim ((IsTwinTypeK.not_isTwinTypeN ⟨hn.1, hcl⟩) hn)

/-- A twin class has type `(1N)` if and only if its carrier is an independent set. -/
theorem isTwinTypeOneN_iff_isIndepSet {G : SimpleGraph V} {c : TwinClass G} :
    IsTwinTypeOneN G c ↔ G.IsIndepSet (TwinClass.carrier c) := by
  refine ⟨?_, fun hind ↦ ?_⟩
  · rintro (h1 | hn)
    · obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp h1
      rw [hx]; exact Set.pairwise_singleton x _
    · exact hn.2
  · rcases isTwinTypeOne_or_K_or_N G c with h1 | hk | hn
    · exact Or.inl h1
    · exact False.elim ((hk.not_isTwinTypeN) ⟨hk.1, hind⟩)
    · exact Or.inr hn

/-- A twin class in a finite graph has type `(KN)` if and only if
`2 ≤ (TwinClass.carrier c).ncard`. -/
theorem isTwinTypeKN_iff_two_le_ncard [Finite V] {G : SimpleGraph V} {c : TwinClass G} :
    IsTwinTypeKN G c ↔ 2 ≤ (TwinClass.carrier c).ncard := by
  refine ⟨fun h ↦ (Set.one_lt_ncard (Set.toFinite _)).mpr (h.elim And.left And.left), fun h2 ↦ ?_⟩
  have hnt : (TwinClass.carrier c).Nontrivial :=
    (Set.one_lt_ncard (Set.toFinite _)).mp (by omega)
  rcases (TwinClass.isTwinSet_carrier c).isClique_or_isIndepSet with hcl | hind
  · exact Or.inl ⟨hnt, hcl⟩
  · exact Or.inr ⟨hnt, hind⟩

/-- A twin class has type `(KN)` if and only if it is not of type `(1)`. -/
theorem isTwinTypeKN_iff_not_isTwinTypeOne {G : SimpleGraph V} {c : TwinClass G} :
    IsTwinTypeKN G c ↔ ¬ IsTwinTypeOne G c := by
  refine ⟨fun h h1 ↦ h.elim h1.not_isTwinTypeK h1.not_isTwinTypeN, fun hn1 ↦ ?_⟩
  rcases isTwinTypeOne_or_K_or_N G c with h1 | hk | hn
  · exact absurd h1 hn1
  · exact Or.inl hk
  · exact Or.inr hn

/-- A vertex `u : V` has no twin in `G` if and only if `toTwinClass G u` has type `(1)`. -/
theorem isTwinTypeOne_toTwinClass_iff {G : SimpleGraph V} {u : V} :
    IsTwinTypeOne G (toTwinClass G u) ↔ ∀ v : V, ¬ IsTwin G u v := by
  rw [isTwinTypeOne_def, Set.ncard_eq_one]
  refine ⟨fun ⟨x, hx⟩ v htw ↦ ?_, fun hno ↦ ⟨u, Set.ext fun v ↦ ?_⟩⟩
  · have hu : u = x := (Set.ext_iff.mp hx u).mp (self_mem_toTwinClass_carrier G u)
    have hv : v = x := (Set.ext_iff.mp hx v).mp
      ((TwinClass.mem_carrier_iff).mpr (toTwinClass_eq_iff.mpr (Or.inr htw.symm)))
    exact htw.ne (hu.trans hv.symm)
  · simp only [TwinClass.mem_carrier_iff, Set.mem_singleton_iff, toTwinClass_eq_iff]
    exact ⟨fun h ↦ h.resolve_right fun htw ↦ hno v htw.symm, fun h ↦ Or.inl h⟩

/-! ### Exact non-twin quotient distances and diameter comparison -/

private lemma exists_twinGraph_walk_le {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    ∃ q : (twinGraph G).Walk (toTwinClass G u) (toTwinClass G v), q.length ≤ p.length := by
  induction p with
  | nil => exact ⟨Walk.nil, le_rfl⟩
  | @cons a b c hadj p ih =>
    obtain ⟨q, hq⟩ := ih
    by_cases hce : toTwinClass G a = toTwinClass G b
    · exact ⟨q.copy hce.symm rfl, by simp [hq, Nat.le_succ_of_le]⟩
    · exact ⟨Walk.cons (twinGraph_adj_toTwinClass_iff hce |>.mpr hadj) q, Nat.succ_le_succ hq⟩

private lemma exists_lift_walk_of_pos_length {G : SimpleGraph V} {c₁ c₂ : TwinClass G}
    (q : (twinGraph G).Walk c₁ c₂) (hlen : 1 ≤ q.length) :
    ∀ u ∈ TwinClass.carrier c₁, ∀ v ∈ TwinClass.carrier c₂,
      ∃ p : G.Walk u v, p.length = q.length := by
  induction q with
  | nil => cases hlen
  | @cons c_a c_b c_c hadj q' ih =>
    intro u hu v hv
    cases q' with
    | nil =>
      exact ⟨Walk.cons (twinGraph_adj_iff_forall.mp hadj u hu v hv) Walk.nil, rfl⟩
    | cons hadj' q'' =>
      obtain ⟨w, hw⟩ := TwinClass.carrier_nonempty c_b
      obtain ⟨p', hp'⟩ := ih (Nat.succ_pos _) w hw v hv
      exact ⟨Walk.cons (twinGraph_adj_iff_forall.mp hadj u hu w hw) p', congrArg Nat.succ hp'⟩

/-- Extended distance in `twinGraph G` never exceeds extended distance in `G`. -/
theorem edist_twinGraph_le (G : SimpleGraph V) (u v : V) :
    (twinGraph G).edist (toTwinClass G u) (toTwinClass G v) ≤ G.edist u v := by
  by_cases hr : G.Reachable u v
  · obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_edist
    obtain ⟨q, hq⟩ := exists_twinGraph_walk_le p
    exact ((twinGraph G).edist_le q).trans ((Nat.cast_le.mpr hq).trans_eq hp)
  · rw [edist_eq_top_of_not_reachable hr]; exact le_top

/-- **Exact non-twin quotient distance (`edist`)**: if `u` and `v` lie in distinct twin classes,
then `(twinGraph G).edist (toTwinClass G u) (toTwinClass G v) = G.edist u v`. -/
theorem edist_twinGraph_eq_of_ne {G : SimpleGraph V} {u v : V}
    (hne : toTwinClass G u ≠ toTwinClass G v) :
    (twinGraph G).edist (toTwinClass G u) (toTwinClass G v) = G.edist u v := by
  refine le_antisymm (edist_twinGraph_le G u v) ?_
  by_cases htop : (twinGraph G).edist (toTwinClass G u) (toTwinClass G v) = ⊤
  · rw [htop]; exact le_top
  · obtain ⟨q, hq⟩ := (reachable_of_edist_ne_top htop).exists_walk_length_eq_edist
    have hq_pos : 1 ≤ q.length := by
      rcases Nat.eq_zero_or_pos q.length with h0 | hpos
      · exact absurd (Walk.eq_of_length_eq_zero h0) hne
      · exact hpos
    obtain ⟨p, hp⟩ := exists_lift_walk_of_pos_length q hq_pos u
      (self_mem_toTwinClass_carrier G u) v (self_mem_toTwinClass_carrier G v)
    exact (G.edist_le p).trans_eq ((congrArg Nat.cast hp).trans hq)

/-- If `G` is connected, then its twin quotient graph `twinGraph G` is connected. -/
theorem Connected.twinGraph {G : SimpleGraph V} (hconn : G.Connected) :
    (PaperLib.SimpleGraph.twinGraph G).Connected := by
  have : Nonempty V := hconn.nonempty
  refine ((PaperLib.SimpleGraph.twinGraph G).connected_iff_exists_forall_reachable).mpr
    ⟨toTwinClass G (Classical.arbitrary V), ?_⟩
  intro c
  obtain ⟨v, rfl⟩ := toTwinClass_surjective G c
  obtain ⟨p⟩ := hconn (Classical.arbitrary V) v
  obtain ⟨q, _⟩ := exists_twinGraph_walk_le p
  exact ⟨q⟩

/-- **Exact non-twin quotient distance (`dist`)**: in a connected graph `G`, any two vertices in
distinct twin classes have `(twinGraph G).dist (toTwinClass G u) (toTwinClass G v) = G.dist u v`. -/
theorem Connected.dist_twinGraph_eq_of_ne {G : SimpleGraph V} (hconn : G.Connected) {u v : V}
    (hne : toTwinClass G u ≠ toTwinClass G v) :
    (PaperLib.SimpleGraph.twinGraph G).dist (toTwinClass G u) (toTwinClass G v) = G.dist u v := by
  have h1 := ((PaperLib.SimpleGraph.Connected.twinGraph hconn)
    (toTwinClass G u) (toTwinClass G v)).coe_dist_eq_edist
  have h2 := (hconn u v).coe_dist_eq_edist
  exact Nat.cast_injective (h1.trans ((edist_twinGraph_eq_of_ne hne).trans h2.symm))

/-- In a connected graph, any two twins lie at distance `1` or `2`. -/
theorem Connected.dist_le_two_of_isTwin {G : SimpleGraph V} (hconn : G.Connected)
    {u v : V} (htw : IsTwin G u v) : G.dist u v ≤ 2 := by
  rw [isTwin_def] at htw
  rcases htw with hadj | hnadj
  · rw [dist_eq_one_iff_adj.mpr hadj.adj]; decide
  · obtain ⟨p⟩ := hconn u v
    cases p with
    | nil => exact absurd rfl hnadj.ne
    | cons hadj_ux p' =>
      rename_i x
      have hadj_vx : G.Adj v x := hnadj.adj_iff_of_ne.mp hadj_ux
      exact G.dist_le (Walk.cons hadj_ux (Walk.cons hadj_vx.symm Walk.nil))

/-- **Twin-quotient diameter bound**: for any finite connected graph `G`,
`(twinGraph G).diam ≤ G.diam`. -/
theorem Connected.diam_twinGraph_le [Finite V] {G : SimpleGraph V} (hconn : G.Connected) :
    (PaperLib.SimpleGraph.twinGraph G).diam ≤ G.diam := by
  have hed : (PaperLib.SimpleGraph.twinGraph G).ediam ≤ G.ediam := by
    refine iSup₂_le fun c₁ c₂ ↦ ?_
    obtain ⟨u, rfl⟩ := toTwinClass_surjective G c₁
    obtain ⟨v, rfl⟩ := toTwinClass_surjective G c₂
    by_cases hne : toTwinClass G u = toTwinClass G v
    · rw [hne, edist_self]; exact zero_le
    · rw [edist_twinGraph_eq_of_ne hne]
      exact le_iSup₂ (f := fun x y : V ↦ G.edist x y) u v
  exact ENat.toNat_le_toNat hed hconn.ediam_ne_top

/-- In a finite connected graph, every vertex lies at distance at most `G.diam`. -/
theorem Connected.dist_le_diam [Finite V] {G : SimpleGraph V} (hconn : G.Connected) (u v : V) :
    G.dist u v ≤ G.diam :=
  ENat.toNat_le_toNat G.edist_le_ediam hconn.ediam_ne_top

/-- In a finite connected graph, some pair of vertices attains `G.dist u v = G.diam`. -/
theorem Connected.exists_dist_eq_diam [Finite V] {G : SimpleGraph V} (hconn : G.Connected) :
    ∃ u v : V, G.dist u v = G.diam := by
  have : Nonempty V := hconn.nonempty
  obtain ⟨u, v, huv⟩ := G.exists_edist_eq_ediam_of_finite
  refine ⟨u, v, ?_⟩
  have h1 := (hconn u v).coe_dist_eq_edist
  have h2 : (G.diam : ℕ∞) = G.ediam := ENat.natCast_toNat hconn.ediam_ne_top
  exact Nat.cast_injective (h1.trans (huv.trans h2.symm))

/-- A finite connected graph has `diam ≤ 1` if and only if it is the complete graph `⊤`. -/
theorem Connected.diam_le_one_iff_eq_top [Finite V] {G : SimpleGraph V} (hconn : G.Connected) :
    G.diam ≤ 1 ↔ G = ⊤ := by
  have hcoe : (G.diam : ℕ∞) = G.ediam := ENat.natCast_toNat hconn.ediam_ne_top
  have hed : G.diam ≤ 1 ↔ G.ediam ≤ 1 := by
    rw [← hcoe]; exact ⟨fun h ↦ by exact_mod_cast h, fun h ↦ by exact_mod_cast h⟩
  rw [hed]
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · refine ⟨fun _ ↦ ?_, fun _ ↦ by rw [ediam_eq_zero_of_subsingleton]; exact zero_le⟩
    ext x y
    have hxy : x = y := Subsingleton.elim x y
    subst hxy; simp
  · refine ⟨fun hle ↦ ?_, fun htop ↦ by rw [htop, ediam_top]⟩
    have hge : 1 ≤ G.ediam := Order.one_le_iff_ne_zero.mpr ediam_ne_zero
    exact ediam_eq_one.mp (le_antisymm hle hge)

/-- **Exact quotient diameter for `diam ≥ 3`**: if `G` is finite and connected with `3 ≤ G.diam`,
then `(twinGraph G).diam = G.diam`. -/
theorem Connected.diam_twinGraph_eq_of_three_le [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hD : 3 ≤ G.diam) :
    (PaperLib.SimpleGraph.twinGraph G).diam = G.diam := by
  have : Nonempty V := hconn.nonempty
  obtain ⟨u, v, huv⟩ := Connected.exists_dist_eq_diam hconn
  have hne_cls : toTwinClass G u ≠ toTwinClass G v := by
    intro heq
    rcases toTwinClass_eq_iff.mp heq with rfl | htw
    · rw [dist_self] at huv; omega
    · have hle2 := Connected.dist_le_two_of_isTwin hconn htw
      omega
  have hd_eq := Connected.dist_twinGraph_eq_of_ne hconn hne_cls
  have hge : G.diam ≤ (PaperLib.SimpleGraph.twinGraph G).diam := by
    rw [← huv, ← hd_eq]
    exact Connected.dist_le_diam (PaperLib.SimpleGraph.Connected.twinGraph hconn) _ _
  exact le_antisymm (Connected.diam_twinGraph_le hconn) hge

/-- **Strict diameter drop characterization**: for a nontrivial finite connected graph `G`,
`(twinGraph G).diam < G.diam` if and only if `twinGraph G = ⊤`. -/
theorem Connected.diam_twinGraph_lt_iff_eq_top [Finite V] [Nontrivial V] {G : SimpleGraph V}
    (hconn : G.Connected) :
    (PaperLib.SimpleGraph.twinGraph G).diam < G.diam ↔ PaperLib.SimpleGraph.twinGraph G = ⊤ := by
  refine ⟨fun hlt ↦ ?_, fun htop ↦ ?_⟩
  · have hD_le2 : G.diam ≤ 2 := by
      by_contra hgt
      have heq := Connected.diam_twinGraph_eq_of_three_le hconn (by omega)
      omega
    exact (Connected.diam_le_one_iff_eq_top
      (PaperLib.SimpleGraph.Connected.twinGraph hconn)).mp (by omega)
  · have hle1 : (PaperLib.SimpleGraph.twinGraph G).diam ≤ 1 :=
      (Connected.diam_le_one_iff_eq_top
        (PaperLib.SimpleGraph.Connected.twinGraph hconn)).mpr htop
    have hD_pos : 1 ≤ G.diam := by
      obtain ⟨u, v, huv⟩ := exists_pair_ne V
      have hpos : 0 < G.dist u v := hconn.pos_dist_of_ne huv
      have hle := Connected.dist_le_diam hconn u v
      omega
    rcases lt_or_eq_of_le hD_pos with h2 | h1
    · omega
    · have hG_top : G = ⊤ := (Connected.diam_le_one_iff_eq_top hconn).mp (by omega)
      have hsub : Subsingleton (TwinClass G) := ⟨by
        intro c₁ c₂
        obtain ⟨u, rfl⟩ := toTwinClass_surjective G c₁
        obtain ⟨v, rfl⟩ := toTwinClass_surjective G c₂
        rcases eq_or_ne u v with rfl | huv
        · rfl
        · refine toTwinClass_eq_iff.mpr
            (Or.inr ((isTwin_def G u v).mpr (Or.inl (isAdjTwin_iff.mpr ?_))))
          subst hG_top
          exact ⟨by simp [huv], fun x hxu hxv ↦ by simp [hxu.symm, hxv.symm]⟩⟩
      have hd0 : (PaperLib.SimpleGraph.twinGraph G).diam = 0 := by
        change (PaperLib.SimpleGraph.twinGraph G).ediam.toNat = 0
        rw [ediam_eq_zero_of_subsingleton]; rfl
      omega

/-- If a vertex `u₀` has no twin in `G`, then its eccentricity in `twinGraph G` equals its
eccentricity in `G`. -/
theorem eccent_twinGraph_eq_of_no_twin {G : SimpleGraph V} {u₀ : V}
    (hno : ∀ v : V, ¬ IsTwin G u₀ v) :
    (twinGraph G).eccent (toTwinClass G u₀) = G.eccent u₀ := by
  rw [eccent, eccent, ← (toTwinClass_surjective G).iSup_comp]
  refine iSup_congr fun v ↦ ?_
  rcases eq_or_ne u₀ v with rfl | hne
  · simp
  · have hne_c : toTwinClass G u₀ ≠ toTwinClass G v := by
      intro heq
      rcases toTwinClass_eq_iff.mp heq with rfl | htw
      · exact hne rfl
      · exact hno v htw
    exact edist_twinGraph_eq_of_ne hne_c

/-- Graph isomorphisms preserve `IsTwinTypeOne` via `Iso.twinGraphIso`. -/
theorem Iso.isTwinTypeOne_twinClassEquiv {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    (c : TwinClass G) : IsTwinTypeOne H (Iso.twinClassEquiv f c) ↔ IsTwinTypeOne G c := by
  rw [isTwinTypeOne_def, isTwinTypeOne_def, Iso.carrier_twinClassEquiv f,
    Set.ncard_image_of_injective _ f.injective]

/-- Graph isomorphisms preserve `IsTwinTypeK` via `Iso.twinGraphIso`. -/
theorem Iso.isTwinTypeK_twinClassEquiv {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    (c : TwinClass G) : IsTwinTypeK H (Iso.twinClassEquiv f c) ↔ IsTwinTypeK G c := by
  rw [IsTwinTypeK, IsTwinTypeK, Iso.carrier_twinClassEquiv f]
  refine and_congr
    ⟨fun ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, huv⟩ ↦ ⟨u, hu, v, hv, ne_of_apply_ne f huv⟩,
     fun ⟨u, hu, v, hv, huv⟩ ↦ ⟨f u, ⟨u, hu, rfl⟩, f v, ⟨v, hv, rfl⟩, f.injective.ne huv⟩⟩
    ⟨fun h u hu v hv huv ↦
      f.map_rel_iff.mp (h (Set.mem_image_of_mem f hu) (Set.mem_image_of_mem f hv)
        (f.injective.ne huv)),
     fun h x hx y hy hxy ↦ by
      rcases hx with ⟨u, hu, rfl⟩
      rcases hy with ⟨v, hv, rfl⟩
      exact f.map_rel_iff.mpr (h hu hv fun e ↦ hxy (congrArg f e))⟩

/-- Graph isomorphisms preserve `IsTwinTypeN` via `Iso.twinGraphIso`. -/
theorem Iso.isTwinTypeN_twinClassEquiv {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    (c : TwinClass G) : IsTwinTypeN H (Iso.twinClassEquiv f c) ↔ IsTwinTypeN G c := by
  rw [isTwinTypeN_def, isTwinTypeN_def, Iso.carrier_twinClassEquiv f]
  refine and_congr
    ⟨fun ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, huv⟩ ↦ ⟨u, hu, v, hv, ne_of_apply_ne f huv⟩,
     fun ⟨u, hu, v, hv, huv⟩ ↦ ⟨f u, ⟨u, hu, rfl⟩, f v, ⟨v, hv, rfl⟩, f.injective.ne huv⟩⟩
    ⟨fun h u hu v hv huv ↦
      mt f.map_rel_iff.mpr (h (Set.mem_image_of_mem f hu) (Set.mem_image_of_mem f hv)
        (f.injective.ne huv)),
     fun h x hx y hy hxy ↦ by
      rcases hx with ⟨u, hu, rfl⟩
      rcases hy with ⟨v, hv, rfl⟩
      exact mt f.map_rel_iff.mp (h hu hv fun e ↦ hxy (congrArg f e))⟩

/-- Graph isomorphisms preserve `twinAlpha`. -/
theorem Iso.twinAlpha_eq {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
    twinAlpha H = twinAlpha G := by
  rw [twinAlpha_def, twinAlpha_def]
  have himg : {d : TwinClass H | IsTwinTypeKN H d} =
      Iso.twinClassEquiv f '' {c : TwinClass G | IsTwinTypeKN G c} := by
    ext d
    obtain ⟨c, rfl⟩ := (Iso.twinClassEquiv f).surjective d
    simp [IsTwinTypeKN, Iso.isTwinTypeK_twinClassEquiv f, Iso.isTwinTypeN_twinClassEquiv f]
  rw [himg, Set.ncard_image_of_injective _ (Iso.twinClassEquiv f).injective]

end TwinQuotient

end PaperLib.SimpleGraph
