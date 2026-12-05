/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import PaperLib.Combinatorics.Polytope.AbstractPolytope.Basic
public import PaperLib.Combinatorics.Polytope.Maniplex.Covering

/-!
# Flag Graphs of Abstract Polytopes, Path Intersection Property, and Polytopality

Flag graphs of abstract `n`-polytopes (`PaperLib.AbstractPolytope.IsAbstractPolytope`), the proof
that every flag graph is an `n`-maniplex, the polytopality predicate `IsPolytopal`, the face poset
`FacePoset X` of a maniplex, and the Garza-Vargas–Hubard path intersection property
characterization (`isPolytopal_iff_hasPathIntersectionProperty`).

## Main declarations

* `PaperLib.Maniplex.flagGraph`, `PaperLib.Maniplex.flagGraph_def`,
  `PaperLib.Maniplex.flagGraph_adj`, `PaperLib.Maniplex.isPremaniplex_flagGraph`,
  `PaperLib.Maniplex.isManiplex_flagGraph`, `PaperLib.Maniplex.IsPolytopal`,
  `PaperLib.Maniplex.isPolytopal_def`, `PaperLib.Maniplex.isPolytopal_flagGraph`,
  `PaperLib.Maniplex.IsPolytopal.of_iso`, `PaperLib.Maniplex.isPolytopal_iff_of_iso`,
  `PaperLib.Maniplex.IsPolytopal.isManiplex`.
* `PaperLib.Maniplex.HasPathIntersectionProperty`,
  `PaperLib.Maniplex.hasPathIntersectionProperty_def`,
  `PaperLib.Maniplex.hasPathIntersectionProperty_iff_hasColors`,
  `PaperLib.Maniplex.hasPathIntersectionProperty_iff_section`,
  `PaperLib.Maniplex.HasPathIntersectionProperty.of_iso`,
  `PaperLib.Maniplex.hasPathIntersectionProperty_iff_of_iso`,
  `PaperLib.Maniplex.IsPolytopal.hasPathIntersectionProperty`.
* `PaperLib.Maniplex.FacePoset`, `PaperLib.Maniplex.FacePoset.faceLe`,
  `PaperLib.Maniplex.FacePoset.instPartialOrder`, `PaperLib.Maniplex.FacePoset.instBoundedOrder`,
  `PaperLib.Maniplex.FacePoset.faceRank`, `PaperLib.Maniplex.FacePoset.faceRank_strictMono`,
  `PaperLib.Maniplex.FacePoset.flagSet`, `PaperLib.Maniplex.FacePoset.isMaxChain_flagSet`,
  `PaperLib.Maniplex.facePosetIsAbstractPolytope`,
  `PaperLib.Maniplex.isPolytopal_iff_hasPathIntersectionProperty`.

## References

* J. Garza-Vargas, I. Hubard, *Polytopality of maniplexes*, Discrete Math. 341 (2018),
  2068–2079, DOI: 10.1016/j.disc.2018.02.017.
* S. Wilson, *Maniplexes: Part 1: Maps, Polytopes, Symmetry and Operators*, Symmetry 4 (2012),
  265–275, DOI: 10.3390/sym4020265.
* B. Monson, D. Pellicer, G. Williams, *Mixing and monodromy of abstract polytopes*,
  Trans. Amer. Math. Soc. 366 (2014), 2651–2681, DOI: 10.1090/s0002-9947-2013-05954-5.
-/

public section

universe u v w x

namespace PaperLib.Maniplex

/-! ### 1. Flag graphs of abstract polytopes and polytopality -/

section

/-- The flag graph `𝒢(P)` of an abstract `n`-polytope `P`, as an `n`-edge-colored graph whose
vertices are `AbstractPolytope.Flag P` and whose `i`-adjacency is `AbstractPolytope.Flag.adj`. -/
@[expose] noncomputable def flagGraph (P : Type u) [PartialOrder P] [BoundedOrder P] {n : ℕ}
    [AbstractPolytope.IsAbstractPolytope P n] : EdgeColoredGraph.{u, u} n :=
  EdgeColoredGraph.ofAdj (fun (Φ : AbstractPolytope.Flag P) i ↦ AbstractPolytope.Flag.adj Φ i)
    (fun (Φ : AbstractPolytope.Flag P) i ↦ AbstractPolytope.Flag.adj_adj Φ i)

theorem flagGraph_def (P : Type u) [PartialOrder P] [BoundedOrder P] {n : ℕ}
    [AbstractPolytope.IsAbstractPolytope P n] :
    flagGraph P = EdgeColoredGraph.ofAdj
      (fun (Φ : AbstractPolytope.Flag P) i ↦ AbstractPolytope.Flag.adj Φ i)
      (fun (Φ : AbstractPolytope.Flag P) i ↦ AbstractPolytope.Flag.adj_adj Φ i) := rfl

@[simp, grind =] theorem flagGraph_adj (P : Type u) [PartialOrder P] [BoundedOrder P] {n : ℕ}
    [AbstractPolytope.IsAbstractPolytope P n] (Φ : AbstractPolytope.Flag P) (i : Fin n) :
    (flagGraph P).adj Φ i = Φ.adj i :=
  EdgeColoredGraph.ofAdj_adj _ _ Φ i

/-- The flag graph of an abstract `n`-polytope is an `n`-premaniplex. -/
theorem isPremaniplex_flagGraph (P : Type u) [PartialOrder P] [BoundedOrder P] {n : ℕ}
    [AbstractPolytope.IsAbstractPolytope P n] : IsPremaniplex (flagGraph P) where
  comm_nonadj i j hij Φ := by
    let Φ' : AbstractPolytope.Flag P := Φ
    have hL : (flagGraph P).adj ((flagGraph P).adj Φ i) j = (Φ'.adj i).adj j :=
      (congrArg (fun x ↦ (flagGraph P).adj x j) (flagGraph_adj P Φ' i)).trans
        (flagGraph_adj P (Φ'.adj i) j)
    have hR : (flagGraph P).adj ((flagGraph P).adj Φ j) i = (Φ'.adj j).adj i :=
      (congrArg (fun x ↦ (flagGraph P).adj x i) (flagGraph_adj P Φ' j)).trans
        (flagGraph_adj P (Φ'.adj j) i)
    refine hL.trans ((AbstractPolytope.Flag.adj_comm Φ' ?_).trans hR.symm)
    have hdist : 1 < Nat.dist i.1 j.1 := hij
    rcases le_total i.1 j.1 with hle | hle
    · rw [Nat.dist_eq_sub_of_le hle] at hdist
      rw [abs_of_nonpos (by omega)]
      omega
    · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hle] at hdist
      rw [abs_of_nonneg (by omega)]
      omega

private lemma path_of_adjWord (P : Type u) [PartialOrder P] [BoundedOrder P] {n : ℕ}
    [AbstractPolytope.IsAbstractPolytope P n] (Φ : AbstractPolytope.Flag P)
    (w : List (Fin n)) (I : Set (Fin n)) (hw : ∀ i ∈ w, i ∈ I) :
    ∃ p : (flagGraph P).toDartGraph.Path (Φ : (flagGraph P).V) (Φ.adjWord w),
      HasColors (flagGraph P) I p := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨.nil, hasColors_nil _⟩
  | append_singleton w i ih =>
    obtain ⟨p, hp⟩ := ih fun j hj ↦ hw j (List.mem_append_left _ hj)
    have hmem : i ∈ I := hw i (List.mem_append_right _ (List.mem_singleton_self i))
    let u : (flagGraph P).V := Φ.adjWord w
    have htgt : (flagGraph P).tgt ((flagGraph P).dartAt u i) = Φ.adjWord (w ++ [i]) := by
      have h1 : (flagGraph P).tgt ((flagGraph P).dartAt u i) = (flagGraph P).adj u i :=
        (flagGraph P).tgt_dartAt u i
      have h2 : (flagGraph P).adj u i = (Φ.adjWord w).adj i := flagGraph_adj P (Φ.adjWord w) i
      exact (h1.trans h2).trans (by rw [AbstractPolytope.Flag.adjWord_append,
        AbstractPolytope.Flag.adjWord_singleton])
    refine ⟨p.cons ((flagGraph P).dartAt u i) ((flagGraph P).src_dartAt u i) htgt, ?_⟩
    refine (hasColors_cons _ _ _ _).mpr ⟨hp, ?_⟩
    rw [EdgeColoredGraph.color_dartAt]
    exact hmem

/-- Every abstract `n`-polytope has a connected, semi-edge-free, parallel-edge-free flag graph
(`IsManiplex (flagGraph P)`). -/
instance isManiplex_flagGraph (P : Type u) [PartialOrder P] [BoundedOrder P] {n : ℕ}
    [AbstractPolytope.IsAbstractPolytope P n] : IsManiplex (flagGraph P) where
  toIsPremaniplex := isPremaniplex_flagGraph P
  connected := by
    obtain ⟨Φ₀⟩ := AbstractPolytope.nonempty_flag (P := P)
    refine DartGraph.connected_of_forall_path (Φ₀ : (flagGraph P).V) fun Ψ ↦ ?_
    obtain ⟨w, hw, _, _⟩ := AbstractPolytope.exists_adjWord_of_stronglyFlagConnected Φ₀ Ψ
    obtain ⟨p, _⟩ := path_of_adjWord P Φ₀ w Set.univ (fun _ _ ↦ trivial)
    exact ⟨p.cast rfl hw⟩
  adj_ne_self i Φ := by
    let Φ' : AbstractPolytope.Flag P := Φ
    have h : (flagGraph P).adj Φ i = Φ'.adj i := flagGraph_adj P Φ' i
    intro heq
    exact Φ'.adj_ne_self i (h.symm.trans heq)
  adj_ne_adj {i j} hij Φ heq := by
    let Φ' : AbstractPolytope.Flag P := Φ
    have h1 : (flagGraph P).adj Φ i = Φ'.adj i := flagGraph_adj P Φ' i
    have h2 : (flagGraph P).adj Φ j = Φ'.adj j := flagGraph_adj P Φ' j
    have hf := congrArg (fun Λ : AbstractPolytope.Flag P ↦ Λ.face i) (h1.symm.trans (heq.trans h2))
    rw [Φ'.face_adj_of_ne hij] at hf
    exact Φ'.face_adj_self_ne i hf

/-- An `n`-edge-colored graph `X` is *polytopal* if it is color-isomorphic to the flag graph of
some abstract `n`-polytope. -/
@[expose] def IsPolytopal {n : ℕ} (X : EdgeColoredGraph.{u, v} n) : Prop :=
  ∃ (P : Type u) (_ : PartialOrder P) (_ : BoundedOrder P)
    (_ : AbstractPolytope.IsAbstractPolytope P n),
    Nonempty (ColorIso X (flagGraph P))

theorem isPolytopal_def {n : ℕ} (X : EdgeColoredGraph.{u, v} n) :
    IsPolytopal X = ∃ (P : Type u) (_ : PartialOrder P) (_ : BoundedOrder P)
      (_ : AbstractPolytope.IsAbstractPolytope P n), Nonempty (ColorIso X (flagGraph P)) := rfl

theorem isPolytopal_flagGraph (P : Type u) [PartialOrder P] [BoundedOrder P] {n : ℕ}
    [AbstractPolytope.IsAbstractPolytope P n] : IsPolytopal (flagGraph P) :=
  ⟨P, inferInstance, inferInstance, inferInstance, ⟨ColorIso.refl _⟩⟩

theorem IsPolytopal.of_iso {n : ℕ} {X : EdgeColoredGraph.{u, v} n}
    {Y : EdgeColoredGraph.{u, w} n} (φ : ColorIso X Y) (hY : IsPolytopal Y) : IsPolytopal X := by
  rcases hY with ⟨P, hpo, hbo, hAP, ⟨ψ⟩⟩
  exact ⟨P, hpo, hbo, hAP, ⟨φ.trans ψ⟩⟩

theorem isPolytopal_iff_of_iso {n : ℕ} {X : EdgeColoredGraph.{u, v} n}
    {Y : EdgeColoredGraph.{u, w} n} (φ : ColorIso X Y) : IsPolytopal X ↔ IsPolytopal Y :=
  ⟨fun hX ↦ hX.of_iso φ.symm, fun hY ↦ hY.of_iso φ⟩

theorem IsPolytopal.isManiplex {n : ℕ} {X : EdgeColoredGraph.{u, v} n} (hX : IsPolytopal X) :
    IsManiplex X := by
  rcases hX with ⟨P, _, _, _, ⟨φ⟩⟩
  have hm := isManiplex_flagGraph P
  exact { comm_nonadj := fun i j hij v ↦ φ.equivV.injective (by
            rw [φ.map_adj, φ.map_adj, φ.map_adj, φ.map_adj]
            exact IsPremaniplex.comm_nonadj i j hij (φ.equivV v))
          connected := φ.symm.toColorHom_isCovering.connected_target hm.connected
          adj_ne_self := fun i v h ↦ hm.adj_ne_self i (φ.equivV v)
            (by rw [← φ.map_adj]; exact congrArg φ.equivV h)
          adj_ne_adj := fun {i j} hij v h ↦ hm.adj_ne_adj hij (φ.equivV v)
            (by rw [← φ.map_adj, ← φ.map_adj]; exact congrArg φ.equivV h) }

end

/-! ### 2. Path Intersection Property and Garza-Vargas–Hubard Polytopality Theorem -/

section

/-- An `n`-edge-colored graph `X` has the *Path Intersection Property* (PIP) if whenever two flags
`u, v : X.V` are joined both by a `[k, n - 1]`-colored path and by a `[0, m]`-colored path, they
are joined by a `[k, m]`-colored path. -/
@[expose] def HasPathIntersectionProperty {n : ℕ} (X : EdgeColoredGraph.{u, v} n) : Prop :=
  ∀ (k m : ℕ) (u v : X.V),
    (ManiplexFundGroupoidIn X (intervalColors n k (n - 1)) u v).Nonempty →
    (ManiplexFundGroupoidIn X (intervalColors n 0 m) u v).Nonempty →
    (ManiplexFundGroupoidIn X (intervalColors n k m) u v).Nonempty

theorem hasPathIntersectionProperty_def {n : ℕ} (X : EdgeColoredGraph.{u, v} n) :
    HasPathIntersectionProperty X = ∀ (k m : ℕ) (u v : X.V),
      (ManiplexFundGroupoidIn X (intervalColors n k (n - 1)) u v).Nonempty →
      (ManiplexFundGroupoidIn X (intervalColors n 0 m) u v).Nonempty →
      (ManiplexFundGroupoidIn X (intervalColors n k m) u v).Nonempty := rfl

theorem hasPathIntersectionProperty_iff_hasColors {n : ℕ} (X : EdgeColoredGraph.{u, v} n) :
    HasPathIntersectionProperty X ↔ ∀ (k m : ℕ) (u v : X.V),
      (∃ p : X.toDartGraph.Path u v, HasColors X (intervalColors n k (n - 1)) p) →
      (∃ q : X.toDartGraph.Path u v, HasColors X (intervalColors n 0 m) q) →
      ∃ r : X.toDartGraph.Path u v, HasColors X (intervalColors n k m) r := by
  refine forall₄_congr fun k m u v ↦ ?_
  simp only [Set.Nonempty, mem_maniplexFundGroupoidIn]
  constructor
  · intro h ⟨p, hp⟩ ⟨q, hq⟩
    obtain ⟨_, r, hr, _⟩ := h ⟨_, p, hp, rfl⟩ ⟨_, q, hq, rfl⟩
    exact ⟨r, hr⟩
  · intro h ⟨_, p, hp, _⟩ ⟨_, q, hq, _⟩
    obtain ⟨r, hr⟩ := h ⟨p, hp⟩ ⟨q, hq⟩
    exact ⟨ManiplexFundGroupoid.mk r, r, hr, rfl⟩

theorem hasPathIntersectionProperty_iff_section {n : ℕ} (X : EdgeColoredGraph.{u, v} n) :
    HasPathIntersectionProperty X ↔ ∀ (k m : ℕ) (u v : X.V),
      sectionOf X (intervalColors n k (n - 1)) u = sectionOf X (intervalColors n k (n - 1)) v →
      sectionOf X (intervalColors n 0 m) u = sectionOf X (intervalColors n 0 m) v →
      sectionOf X (intervalColors n k m) u = sectionOf X (intervalColors n k m) v := by
  refine forall₄_congr fun k m u v ↦ ?_
  rw [nonempty_maniplexFundGroupoidIn_iff_section, nonempty_maniplexFundGroupoidIn_iff_section,
    nonempty_maniplexFundGroupoidIn_iff_section]

theorem HasPathIntersectionProperty.of_iso {n : ℕ} {X : EdgeColoredGraph.{u, v} n}
    {Y : EdgeColoredGraph.{w, x} n} (φ : ColorIso X Y)
    (hY : HasPathIntersectionProperty Y) : HasPathIntersectionProperty X := by
  rw [hasPathIntersectionProperty_iff_hasColors] at hY ⊢
  intro k m u v ⟨p, hp⟩ ⟨q, hq⟩
  obtain ⟨r, hr⟩ := hY k m (φ.equivV u) (φ.equivV v)
    ⟨p.map φ.toColorHom.toHom, (hasColors_map φ.toColorHom p).mpr hp⟩
    ⟨q.map φ.toColorHom.toHom, (hasColors_map φ.toColorHom q).mpr hq⟩
  have hu : φ.symm.toColorHom.mapV (φ.equivV u) = u := φ.equivV.symm_apply_apply u
  have hv : φ.symm.toColorHom.mapV (φ.equivV v) = v := φ.equivV.symm_apply_apply v
  refine ⟨(r.map φ.symm.toColorHom.toHom).cast hu hv, ?_⟩
  rw [hasColors_cast, hasColors_map]; exact hr

theorem hasPathIntersectionProperty_iff_of_iso {n : ℕ} {X : EdgeColoredGraph.{u, v} n}
    {Y : EdgeColoredGraph.{w, x} n} (φ : ColorIso X Y) :
    HasPathIntersectionProperty X ↔ HasPathIntersectionProperty Y :=
  ⟨fun hX ↦ hX.of_iso φ.symm, fun hY ↦ hY.of_iso φ⟩

private lemma flag_face_eq_of_hasColors {n : ℕ} (P : Type u) [PartialOrder P] [BoundedOrder P]
    [AbstractPolytope.IsAbstractPolytope P n] {I : Set (Fin n)} {Φ Ψ : (flagGraph P).V}
    {p : (flagGraph P).toDartGraph.Path Φ Ψ} (hp : HasColors (flagGraph P) I p)
    {i : Fin n} (hi : i ∉ I) :
    (Φ : AbstractPolytope.Flag P).face i = (Ψ : AbstractPolytope.Flag P).face i := by
  induction p with
  | nil => rfl
  | @cons b c p' d hs ht ih =>
    rw [hasColors_cons] at hp
    have hci : (flagGraph P).color d ≠ i := fun e ↦ hi (e ▸ hp.2)
    let b' : AbstractPolytope.Flag P := b
    have hbc : (c : AbstractPolytope.Flag P) = b'.adj ((flagGraph P).color d) := by
      have h1 : c = (flagGraph P).adj b ((flagGraph P).color d) := by
        rw [← ht, ← hs, (flagGraph P).adj_src_color d]
      exact h1.trans (flagGraph_adj P b' ((flagGraph P).color d))
    have hface : (c : AbstractPolytope.Flag P).face i = b'.face i := by
      rw [hbc]; exact b'.face_adj_of_ne hci.symm
    exact (ih hp.1).trans hface.symm

/-- Every polytopal `n`-edge-colored graph satisfies the Path Intersection Property. -/
theorem IsPolytopal.hasPathIntersectionProperty {n : ℕ} {X : EdgeColoredGraph.{u, v} n}
    (hX : IsPolytopal X) : HasPathIntersectionProperty X := by
  rcases hX with ⟨P, _, _, _, ⟨φ⟩⟩
  rw [hasPathIntersectionProperty_iff_of_iso φ, hasPathIntersectionProperty_iff_hasColors]
  intro k m Φ Ψ ⟨p, hp⟩ ⟨q, hq⟩
  let Φ' : AbstractPolytope.Flag P := Φ
  let Ψ' : AbstractPolytope.Flag P := Ψ
  obtain ⟨w, hw_eq, _, hw_dis⟩ := AbstractPolytope.exists_adjWord_of_stronglyFlagConnected Φ' Ψ'
  have hw_col : ∀ i ∈ w, i ∈ intervalColors n k m := by
    intro i hi
    have hnot : Φ'.face i ∉ Ψ'.1 := hw_dis i hi
    rw [mem_intervalColors]
    refine ⟨?_, ?_⟩
    · by_contra hlt
      have heq := flag_face_eq_of_hasColors P hp (i := i) (by simp [mem_intervalColors]; omega)
      exact hnot (heq ▸ Ψ'.face_mem i)
    · by_contra hgt
      have heq := flag_face_eq_of_hasColors P hq (i := i) (by simp [mem_intervalColors]; omega)
      exact hnot (heq ▸ Ψ'.face_mem i)
  obtain ⟨r, hr⟩ := path_of_adjWord P Φ' w (intervalColors n k m) hw_col
  let r' : (flagGraph P).toDartGraph.Path Φ (Φ'.adjWord w : (flagGraph P).V) := r
  have hw_eq' : (Φ'.adjWord w : (flagGraph P).V) = Ψ := hw_eq
  exact ⟨r'.cast rfl hw_eq', (hasColors_cast rfl hw_eq' r').mpr hr⟩

section

/-- Canonical face poset constructed from an `n`-maniplex `X`: least element `⊥`, greatest
element `⊤`, and proper `i`-faces `(i, F : IFace X i)`. -/
inductive FacePoset {n : ℕ} (X : EdgeColoredGraph.{u, v} n) : Type u
  | bot : FacePoset X
  | top : FacePoset X
  | proper (i : Fin n) (F : IFace X i) : FacePoset X

namespace FacePoset
variable {n : ℕ} (X : EdgeColoredGraph.{u, v} n)

/-- Incidence relation defining the partial order on `FacePoset X`. -/
@[expose] def faceLe : FacePoset X → FacePoset X → Prop
  | .bot, _ => True
  | _, .top => True
  | .proper i F, .proper j G => i ≤ j ∧ ∃ v : X.V, faceOf X i v = F ∧ faceOf X j v = G
  | _, _ => False

private lemma split_colors_around {X : EdgeColoredGraph.{u, v} n} [IsPremaniplex X]
    (j : Fin n) {u v : X.V} (huv : faceOf X j u = faceOf X j v) :
    ∃ (w : X.V) (p₁ : X.toDartGraph.Path u w) (p₂ : X.toDartGraph.Path w v),
      HasColors X {c : Fin n | j < c} p₁ ∧ HasColors X {c : Fin n | c < j} p₂ := by
  obtain ⟨⟨p, hp⟩⟩ := (hasColors_iff_section X {j}ᶜ u v).mpr huv
  have hsub : HasColors X ({c : Fin n | j < c} ∪ {c : Fin n | c < j}) p := by
    intro c hc; have := hp c hc; simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at this
    rcases lt_trichotomy c j with h | h | h
    · exact Or.inr h
    · exact False.elim (this h)
    · exact Or.inl h
  have hsep : ∀ a ∈ {c : Fin n | j < c}, ∀ b ∈ {c : Fin n | c < j}, 1 < Nat.dist a.1 b.1 := by
    intro a ha b hb; change j.1 < a.1 at ha; change b.1 < j.1 at hb
    rw [Nat.dist_comm, Nat.dist_eq_sub_of_le (by omega)]; omega
  obtain ⟨w, p₁, p₂, hp₁, hp₂, -⟩ := exists_split_hasColors_of_union hsep hsub
  exact ⟨w, p₁, p₂, hp₁, hp₂⟩

private lemma split_colors_around_rev {X : EdgeColoredGraph.{u, v} n} [IsPremaniplex X]
    (j : Fin n) {u v : X.V} (huv : faceOf X j u = faceOf X j v) :
    ∃ (w : X.V) (p₁ : X.toDartGraph.Path u w) (p₂ : X.toDartGraph.Path w v),
      HasColors X {c : Fin n | c < j} p₁ ∧ HasColors X {c : Fin n | j < c} p₂ := by
  obtain ⟨w, p₁, p₂, hp₁, hp₂⟩ := split_colors_around j huv.symm
  exact ⟨w, p₂.reverse, p₁.reverse, (hasColors_reverse _).mpr hp₂, (hasColors_reverse _).mpr hp₁⟩

private lemma faceOf_eq_of_path_ne {X : EdgeColoredGraph.{u, v} n} {i : Fin n}
    {I : Set (Fin n)} (hi : i ∉ I) {u v : X.V} {p : X.toDartGraph.Path u v}
    (hp : HasColors X I p) : faceOf X i u = faceOf X i v :=
  (hasColors_iff_section X {i}ᶜ u v).mp
    ⟨⟨p, fun c hc heq ↦ hi (heq ▸ hp c hc)⟩⟩

noncomputable instance instPartialOrder [IsManiplex X] : PartialOrder (FacePoset X) where
  le := faceLe X
  le_refl x := by
    cases x with
    | bot => trivial
    | top => trivial
    | proper i F =>
      obtain ⟨v, hv⟩ := Quotient.exists_rep F
      exact ⟨le_rfl, v, hv, hv⟩
  le_trans x y z hxy hyz := by
    cases x with
    | bot => trivial
    | top => cases y with | bot => cases hxy | top => exact hyz | proper => cases hxy
    | proper i F =>
      cases y with
      | bot => cases hxy
      | top => cases z with | bot => cases hyz | top => trivial | proper => cases hyz
      | proper j G =>
        cases z with
        | bot => cases hyz
        | top => trivial
        | proper l H =>
          rcases hxy with ⟨hij, u, rfl, hu⟩
          rcases hyz with ⟨hjl, v, hv, rfl⟩
          refine ⟨hij.trans hjl, ?_⟩
          rcases eq_or_lt_of_le hjl with rfl | hlt
          · exact ⟨u, rfl, hu.trans hv.symm⟩
          · obtain ⟨w, p₁, p₂, hp₁, hp₂⟩ := split_colors_around j (hu.trans hv.symm)
            have hi_eq : faceOf X i u = faceOf X i w :=
              faceOf_eq_of_path_ne (i := i)
                (by simp only [Set.mem_ofPred_eq]; exact hij.not_gt) hp₁
            have hl_eq : faceOf X l w = faceOf X l v :=
              faceOf_eq_of_path_ne (i := l)
                (by simp only [Set.mem_ofPred_eq]; exact hlt.not_gt) hp₂
            exact ⟨w, hi_eq.symm, hl_eq⟩
  le_antisymm x y hxy hyx := by
    cases x with
    | bot =>
      cases y with | bot => rfl | top => cases hyx | proper => cases hyx
    | top =>
      cases y with | bot => cases hxy | top => rfl | proper => cases hxy
    | proper i F =>
      cases y with
      | bot => cases hxy
      | top => cases hyx
      | proper j G =>
        rcases hxy with ⟨hij, u, rfl, hu⟩
        rcases hyx with ⟨hji, -⟩
        have h : i = j := hij.antisymm hji
        subst h; exact congrArg (FacePoset.proper i) hu

noncomputable instance instBoundedOrder [IsManiplex X] : BoundedOrder (FacePoset X) where
  top := FacePoset.top
  bot := FacePoset.bot
  le_top x := by change faceLe X x FacePoset.top; cases x <;> trivial
  bot_le x := by change faceLe X FacePoset.bot x; cases x <;> trivial

theorem bot_eq [IsManiplex X] : (⊥ : FacePoset X) = FacePoset.bot := rfl

theorem top_eq [IsManiplex X] : (⊤ : FacePoset X) = FacePoset.top := rfl

private lemma proper_lt_top [IsManiplex X] (i : Fin n) (F : IFace X i) :
    FacePoset.proper i F < (⊤ : FacePoset X) := by
  refine lt_of_le_of_ne (by change faceLe X _ _; trivial) ?_
  intro h; cases h

private lemma bot_lt_proper [IsManiplex X] (i : Fin n) (F : IFace X i) :
    (⊥ : FacePoset X) < FacePoset.proper i F := by
  refine lt_of_le_of_ne (by change faceLe X _ _; trivial) ?_
  intro h; cases h

private lemma proper_inj {X : EdgeColoredGraph.{u, v} n} {i : Fin n} {F G : IFace X i}
    (h : FacePoset.proper i F = FacePoset.proper i G) : F = G := by
  injection h

private lemma proper_rank_inj {X : EdgeColoredGraph.{u, v} n} {i j : Fin n}
    {F : IFace X i} {G : IFace X j}
    (h : FacePoset.proper i F = FacePoset.proper j G) : i = j := by
  injection h

/-- Integer rank function on `FacePoset X`, assigning `-1` to `⊥`, `n` to `⊤`, and `(i : ℤ)` to
proper `i`-faces. -/
@[expose] def faceRank : FacePoset X → ℤ
  | .bot => -1
  | .top => (n : ℤ)
  | .proper i _ => (i : ℤ)

@[simp] theorem faceRank_bot : faceRank X FacePoset.bot = -1 := rfl

@[simp] theorem faceRank_top : faceRank X FacePoset.top = (n : ℤ) := rfl

@[simp] theorem faceRank_proper (i : Fin n) (F : IFace X i) :
    faceRank X (FacePoset.proper i F) = (i : ℤ) := rfl

theorem faceRank_bounds (x : FacePoset X) : -1 ≤ faceRank X x ∧ faceRank X x ≤ n := by
  cases x with
  | bot => simp
  | top => simp
  | proper i _ => simp

theorem faceRank_strictMono [IsManiplex X] : StrictMono (faceRank X) := by
  intro x y hxy
  cases x with
  | bot =>
    cases y with
    | bot => exact False.elim (lt_irrefl _ hxy)
    | top => simp; omega
    | proper i _ => simp; omega
  | top => exact False.elim (hxy.not_ge le_top)
  | proper i F =>
    cases y with
    | bot => exact False.elim (hxy.not_ge bot_le)
    | top => simp
    | proper j G =>
      simp only [faceRank_proper, Int.ofNat_lt]
      refine lt_of_le_of_ne hxy.le.1 fun heq ↦ ?_
      have hij : i = j := Fin.ext heq
      subst hij
      rcases hxy.le with ⟨_, v, hv1, hv2⟩
      exact hxy.ne (congrArg (FacePoset.proper i) (hv1.symm.trans hv2))

/-- The maximal chain of `FacePoset X` associated to a vertex `v : X.V`. -/
@[expose] def flagSet (v : X.V) : Set (FacePoset X) :=
  {FacePoset.bot, FacePoset.top} ∪ {x | ∃ i : Fin n, x = FacePoset.proper i (faceOf X i v)}

theorem isChain_flagSet [IsManiplex X] (v : X.V) : IsChain (· ≤ ·) (flagSet X v) := by
  rintro x hx y hy _
  rcases hx with (rfl | rfl) | ⟨i, rfl⟩
  · exact Or.inl bot_le
  · exact Or.inr le_top
  · rcases hy with (rfl | rfl) | ⟨j, rfl⟩
    · exact Or.inr bot_le
    · exact Or.inl le_top
    · rcases le_total i j with hij | hji
      · exact Or.inl ⟨hij, v, rfl, rfl⟩
      · exact Or.inr ⟨hji, v, rfl, rfl⟩

theorem isMaxChain_flagSet [IsManiplex X] (v : X.V) : IsMaxChain (· ≤ ·) (flagSet X v) := by
  refine ⟨isChain_flagSet X v, fun T hT hsub ↦ Set.Subset.antisymm hsub fun y hy ↦ ?_⟩
  cases y with
  | bot => exact Or.inl (Or.inl rfl)
  | top => exact Or.inl (Or.inr rfl)
  | proper i F =>
    have hmem : FacePoset.proper i (faceOf X i v) ∈ T := hsub (Or.inr ⟨i, rfl⟩)
    by_cases heq : FacePoset.proper i F = FacePoset.proper i (faceOf X i v)
    · exact Or.inr ⟨i, heq⟩
    · rcases hT hy hmem heq with ⟨_, w, hw1, hw2⟩ | ⟨_, w, hw1, hw2⟩
      · exact Or.inr ⟨i, congrArg (FacePoset.proper i) (hw1.symm.trans hw2)⟩
      · exact Or.inr ⟨i, congrArg (FacePoset.proper i) (hw2.symm.trans hw1)⟩

/-- The flag in `AbstractPolytope.Flag (FacePoset X)` determined by a vertex `v : X.V`. -/
@[expose] def toFlag [IsManiplex X] (v : X.V) : AbstractPolytope.Flag (FacePoset X) :=
  ⟨flagSet X v, isMaxChain_flagSet X v⟩

private lemma exists_path_avoiding_of_pip [IsManiplex X] (hpip : HasPathIntersectionProperty X) :
    ∀ (d : ℕ) (k m : ℕ) (J : Finset (Fin n)) (_ : J.card = d) (u v : X.V),
      (∃ q : X.toDartGraph.Path u v, HasColors X (intervalColors n k m) q) →
      (∀ j ∈ J, k ≤ j.1 ∧ j.1 ≤ m) →
      (∀ j ∈ J, faceOf X j u = faceOf X j v) →
      ∃ p : X.toDartGraph.Path u v,
        HasColors X (intervalColors n k m \ (J : Set (Fin n))) p := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro k m J hcard u v ⟨q, hq⟩ hJsub hagree
    by_cases hJ : J.Nonempty
    · obtain ⟨j, hj⟩ := hJ
      obtain ⟨hkj, hjm⟩ := hJsub j hj
      obtain ⟨w, p₁, p₂, hp₁, hp₂⟩ := split_colors_around j (hagree j hj)
      have hp₁_int : HasColors X (intervalColors n (j.1 + 1) (n - 1)) p₁ := fun c hc ↦ by
        have hgt := hp₁ c hc; simp only [Set.mem_ofPred_eq, Fin.lt_def] at hgt
        rw [mem_intervalColors]; have := c.isLt; omega
      have hqp₂_int : HasColors X (intervalColors n 0 m) (q.append p₂.reverse) := by
        rw [hasColors_append, hasColors_reverse]
        refine ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
        · have h := hq c hc; rw [mem_intervalColors] at h ⊢; omega
        · have h := hp₂ c hc; simp only [Set.mem_ofPred_eq, Fin.lt_def] at h
          rw [mem_intervalColors]; omega
      obtain ⟨r₁, hr₁⟩ := (hasPathIntersectionProperty_iff_hasColors X).mp hpip
        (j.1 + 1) m u w ⟨p₁, hp₁_int⟩ ⟨q.append p₂.reverse, hqp₂_int⟩
      let J_hi : Finset (Fin n) := J.filter fun i ↦ j < i
      have hJhi_lt : J_hi.card < d := hcard ▸ Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun heq ↦ by
          have : j ∈ J_hi := heq ▸ hj
          exact lt_irrefl j (Finset.mem_filter.mp this).2⟩)
      have hJhi_sub : ∀ i ∈ J_hi, j.1 + 1 ≤ i.1 ∧ i.1 ≤ m := by
        intro i hi
        rcases Finset.mem_filter.mp hi with ⟨hiJ, hji⟩
        exact ⟨hji, (hJsub i hiJ).2⟩
      have hJhi_agree : ∀ i ∈ J_hi, faceOf X i u = faceOf X i w := by
        intro i hi
        rcases Finset.mem_filter.mp hi with ⟨hiJ, hji⟩
        have hwv : faceOf X i w = faceOf X i v :=
          faceOf_eq_of_path_ne (i := i) (by simp only [Set.mem_ofPred_eq]; exact hji.not_gt) hp₂
        exact (hagree i hiJ).trans hwv.symm
      obtain ⟨s₁, hs₁⟩ := ih J_hi.card hJhi_lt (j.1 + 1) m J_hi rfl u w
        ⟨r₁, hr₁⟩ hJhi_sub hJhi_agree
      have hs₁' : HasColors X (intervalColors n k m \ (J : Set (Fin n))) s₁ := fun c hc ↦ by
        rcases hs₁ c hc with ⟨hcint, hcnot⟩
        rw [mem_intervalColors] at hcint
        refine ⟨by rw [mem_intervalColors]; omega, fun hcJ ↦ hcnot ?_⟩
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_coe.mp hcJ, Fin.lt_def.mpr (by omega)⟩)
      have hs₂_ex : ∃ s₂ : X.toDartGraph.Path w v,
          HasColors X (intervalColors n k m \ (J : Set (Fin n))) s₂ := by
        by_cases hj0 : j.1 = 0
        · cases p₂ with
          | nil => exact ⟨.nil, hasColors_nil _⟩
          | cons _ e _ _ =>
            have hc := ((hasColors_cons _ _ _ _).mp hp₂).2
            simp only [Set.mem_ofPred_eq, Fin.lt_def] at hc; omega
        · have hp₂_int : HasColors X (intervalColors n 0 (j.1 - 1)) p₂ := fun c hc ↦ by
            have hlt := hp₂ c hc; simp only [Set.mem_ofPred_eq, Fin.lt_def] at hlt
            rw [mem_intervalColors]; omega
          have hr₁q_int : HasColors X (intervalColors n k (n - 1)) (r₁.reverse.append q) := by
            rw [hasColors_append, hasColors_reverse]
            refine ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
            · have h := hr₁ c hc; rw [mem_intervalColors] at h ⊢; have := c.isLt; omega
            · have h := hq c hc; rw [mem_intervalColors] at h ⊢; have := c.isLt; omega
          obtain ⟨r₂, hr₂⟩ := (hasPathIntersectionProperty_iff_hasColors X).mp hpip
            k (j.1 - 1) w v ⟨r₁.reverse.append q, hr₁q_int⟩ ⟨p₂, hp₂_int⟩
          let J_lo : Finset (Fin n) := J.filter fun i ↦ i < j
          have hJlo_lt : J_lo.card < d := hcard ▸ Finset.card_lt_card
            (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun heq ↦ by
              have : j ∈ J_lo := heq ▸ hj
              exact lt_irrefl j (Finset.mem_filter.mp this).2⟩)
          have hJlo_sub : ∀ i ∈ J_lo, k ≤ i.1 ∧ i.1 ≤ j.1 - 1 := by
            intro i hi
            rcases Finset.mem_filter.mp hi with ⟨hiJ, hij⟩
            have _hij' : i.1 < j.1 := hij
            exact ⟨(hJsub i hiJ).1, by omega⟩
          have hJlo_agree : ∀ i ∈ J_lo, faceOf X i w = faceOf X i v := by
            intro i hi
            rcases Finset.mem_filter.mp hi with ⟨hiJ, hij⟩
            have _hij' : i.1 < j.1 := hij
            have huw : faceOf X i u = faceOf X i w :=
              faceOf_eq_of_path_ne (i := i) (by rw [mem_intervalColors]; omega) hr₁
            exact huw.symm.trans (hagree i hiJ)
          obtain ⟨s₂, hs₂⟩ := ih J_lo.card hJlo_lt k (j.1 - 1) J_lo rfl w v
            ⟨r₂, hr₂⟩ hJlo_sub hJlo_agree
          refine ⟨s₂, fun c hc ↦ ?_⟩
          rcases hs₂ c hc with ⟨hcint, hcnot⟩
          rw [mem_intervalColors] at hcint
          refine ⟨by rw [mem_intervalColors]; omega, fun hcJ ↦ hcnot ?_⟩
          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
            ⟨Finset.mem_coe.mp hcJ, Fin.lt_def.mpr (by omega)⟩)
      obtain ⟨s₂, hs₂'⟩ := hs₂_ex
      exact ⟨s₁.append s₂, (hasColors_append _ _).mpr ⟨hs₁', hs₂'⟩⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hJ]
      refine ⟨q, fun c hc ↦ ⟨hq c hc, by simp⟩⟩

private lemma eq_of_forall_faceOf_eq [IsManiplex X] (hpip : HasPathIntersectionProperty X)
    {u v : X.V} (hagree : ∀ i : Fin n, faceOf X i u = faceOf X i v) : u = v := by
  obtain ⟨q⟩ := ‹IsManiplex X›.connected.2 u v
  have hq : HasColors X (intervalColors n 0 (n - 1)) q := fun c _ ↦ by
    rw [mem_intervalColors]; have := c.isLt; omega
  obtain ⟨p, hp⟩ := exists_path_avoiding_of_pip X hpip (Finset.univ : Finset (Fin n)).card
    0 (n - 1) Finset.univ rfl u v ⟨q, hq⟩
    (fun j _ ↦ ⟨Nat.zero_le _, by have := j.isLt; omega⟩) (fun j _ ↦ hagree j)
  cases p with
  | nil => rfl
  | cons _ d _ _ =>
    have hc := ((hasColors_cons _ _ _ _).mp hp).2
    exact False.elim (hc.2 (Finset.mem_coe.mpr (Finset.mem_univ _)))

private lemma faceOf_adj_ne [IsManiplex X] (hpip : HasPathIntersectionProperty X)
    (v : X.V) (i : Fin n) : faceOf X i (X.adj v i) ≠ faceOf X i v := by
  intro heq
  have hall : ∀ j : Fin n, faceOf X j (X.adj v i) = faceOf X j v := by
    intro j
    by_cases hij : j = i
    · subst hij; exact heq
    · exact sectionOf_adj_of_mem X (by simp [Ne.symm hij]) v
  exact IsManiplex.adj_ne_self i v (eq_of_forall_faceOf_eq X hpip hall)

private lemma chain_exists_flag [IsManiplex X] (k : ℕ) (S : Set (FacePoset X))
    (hchain : IsChain (· ≤ ·) S)
    (hlt : ∀ (i : Fin n) (F : IFace X i), FacePoset.proper i F ∈ S → i.1 < k) :
    ∃ v : X.V, ∀ (i : Fin n) (F : IFace X i),
      FacePoset.proper i F ∈ S → faceOf X i v = F := by
  induction k generalizing S with
  | zero =>
    obtain ⟨v₀⟩ := ‹IsManiplex X›.connected.1
    refine ⟨v₀, fun i F hx ↦ ?_⟩
    have := hlt i F hx; omega
  | succ k ih =>
    by_cases hk : ∃ (i : Fin n) (F : IFace X i), FacePoset.proper i F ∈ S ∧ i.1 = k
    · obtain ⟨i_k, F_k, hx_k, rfl⟩ := hk
      let S' : Set (FacePoset X) :=
        { x ∈ S | ∃ (i : Fin n) (F : IFace X i), x = FacePoset.proper i F ∧ i.1 < i_k.1 }
      have hS'_sub : S' ⊆ S := fun _ hx ↦ hx.1
      obtain ⟨v₁, hv₁⟩ := ih S' (hchain.mono hS'_sub) fun i F ⟨_, i', F', heq, hlt'⟩ ↦ by
        have hii : i = i' := proper_rank_inj heq
        subst hii; exact hlt'
      have huniq_k : ∀ F : IFace X i_k, FacePoset.proper i_k F ∈ S → F = F_k := by
        intro F hF
        by_contra hne
        have hne' : FacePoset.proper i_k F ≠ FacePoset.proper i_k F_k :=
          fun h ↦ hne (proper_inj h)
        rcases hchain hF hx_k hne' with ⟨_, z, hz1, hz2⟩ | ⟨_, z, hz1, hz2⟩
        · exact hne (hz1.symm.trans hz2)
        · exact hne (hz2.symm.trans hz1)
      by_cases hne : S'.Nonempty
      · classical
        let R : Finset (Fin n) :=
          Finset.univ.filter fun r ↦ ∃ F : IFace X r, FacePoset.proper r F ∈ S'
        have hRne : R.Nonempty := by
          obtain ⟨x₀, hx₀S, i₀, F₀, rfl, hi₀⟩ := hne
          exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, F₀, hx₀S, i₀, F₀, rfl, hi₀⟩⟩
        let i₀ := R.max' hRne
        obtain ⟨F₀, hF₀S'⟩ := (Finset.mem_filter.mp (Finset.max'_mem R hRne)).2
        have hi₀_lt : i₀.1 < i_k.1 := by
          rcases hF₀S'.2 with ⟨i', F', heq, hlt'⟩
          have hii : i₀ = i' := proper_rank_inj heq
          subst hii; exact hlt'
        have hle_xk : FacePoset.proper i₀ F₀ ≤ FacePoset.proper i_k F_k := by
          have hne' : FacePoset.proper i₀ F₀ ≠ FacePoset.proper i_k F_k :=
            fun h ↦ hi₀_lt.ne (congrArg Fin.val (proper_rank_inj h))
          rcases hchain hF₀S'.1 hx_k hne' with hle | hle
          · exact hle
          · exact False.elim (hi₀_lt.not_ge hle.1)
        obtain ⟨-, u, hu₀, huk⟩ := hle_xk
        have hv₁_eq : faceOf X i₀ v₁ = F₀ := hv₁ i₀ F₀ hF₀S'
        obtain ⟨w, p₁, p₂, hp₁, hp₂⟩ := split_colors_around i₀ (hv₁_eq.trans hu₀.symm)
        refine ⟨w, fun i F hxS ↦ ?_⟩
        have hilt : i.1 ≤ i_k.1 := Nat.le_of_lt_succ (hlt i F hxS)
        rcases eq_or_lt_of_le hilt with hEq | hLt
        · have hii : i = i_k := Fin.ext hEq
          subst hii
          rw [huniq_k F hxS]
          exact (faceOf_eq_of_path_ne (i := i)
            (by simp only [Set.mem_ofPred_eq]; exact hi₀_lt.not_gt) hp₂).trans huk
        · have hxS' : FacePoset.proper i F ∈ S' := ⟨hxS, i, F, rfl, hLt⟩
          have hi_le : i ≤ i₀ :=
            Finset.le_max' R i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, F, hxS'⟩)
          have hw_eq : faceOf X i w = faceOf X i v₁ :=
            (faceOf_eq_of_path_ne (i := i)
              (by simp only [Set.mem_ofPred_eq]; exact hi_le.not_gt) hp₁).symm
          exact hw_eq.trans (hv₁ i F hxS')
      · obtain ⟨u, hu⟩ := Quotient.exists_rep F_k
        refine ⟨u, fun i F hxS ↦ ?_⟩
        have hilt : i.1 ≤ i_k.1 := Nat.le_of_lt_succ (hlt i F hxS)
        rcases eq_or_lt_of_le hilt with hEq | hLt
        · have hii : i = i_k := Fin.ext hEq
          subst hii; rw [huniq_k F hxS]; exact hu
        · exact False.elim (hne ⟨FacePoset.proper i F, hxS, i, F, rfl, hLt⟩)
    · refine ih S hchain fun i F hx ↦ ?_
      refine lt_of_le_of_ne (Nat.le_of_lt_succ (hlt i F hx)) fun heq ↦ ?_
      exact hk ⟨i, F, hx, heq⟩

private lemma exists_flagSet_eq_of_isMaxChain [IsManiplex X] {C : Set (FacePoset X)}
    (hC : IsMaxChain (· ≤ ·) C) : ∃ v : X.V, C = flagSet X v := by
  obtain ⟨v, hv⟩ := chain_exists_flag X n C hC.isChain (fun i _ _ ↦ i.isLt)
  refine ⟨v, hC.2 (isChain_flagSet X v) fun x hx ↦ ?_⟩
  cases x with
  | bot => exact Or.inl (Or.inl rfl)
  | top => exact Or.inl (Or.inr rfl)
  | proper i F => exact Or.inr ⟨i, congrArg (FacePoset.proper i) (hv i F hx).symm⟩

private lemma faceRank_eq_add_one_of_covBy [IsManiplex X] {a b : FacePoset X} (h : a ⋖ b) :
    faceRank X b = faceRank X a + 1 := by
  have hlt : faceRank X a < faceRank X b := faceRank_strictMono X h.lt
  obtain ⟨Φ, haΦ, hbΦ⟩ := AbstractPolytope.exists_flag_mem_pair h.le
  obtain ⟨v, hv⟩ := exists_flagSet_eq_of_isMaxChain X Φ.2
  by_contra hne
  have hmid : faceRank X a + 1 < faceRank X b := by omega
  have ha_ge : -1 ≤ faceRank X a := (faceRank_bounds X a).1
  have hb_le : faceRank X b ≤ n := (faceRank_bounds X b).2
  let i : Fin n := ⟨(faceRank X a + 1).toNat, by omega⟩
  let c : FacePoset X := FacePoset.proper i (faceOf X i v)
  have hcΦ : c ∈ Φ.1 := by rw [hv]; exact Or.inr ⟨i, rfl⟩
  have hrc : faceRank X c = faceRank X a + 1 := by
    rw [show faceRank X c = (i : ℤ) from faceRank_proper X i _]
    dsimp [i]; omega
  have hac : a < c := by
    rcases Φ.le_or_le haΦ hcΦ with hle | hle
    · exact hle.lt_of_ne fun heq ↦ by rw [heq] at hrc; omega
    · have := (faceRank_strictMono X).monotone hle; omega
  have hcb : c < b := by
    rcases Φ.le_or_le hcΦ hbΦ with hle | hle
    · exact hle.lt_of_ne fun heq ↦ by rw [heq] at hrc; omega
    · have := (faceRank_strictMono X).monotone hle; omega
  exact h.2 hac hcb

private lemma eq_or_adj_of_hasColors_singleton {X : EdgeColoredGraph.{u, v} n} {i : Fin n}
    {u v : X.V} {p : X.toDartGraph.Path u v} (hp : HasColors X {i} p) :
    v = u ∨ v = X.adj u i := by
  induction p with
  | nil => exact Or.inl rfl
  | @cons a b q d hsrc htgt ih =>
    rw [hasColors_cons] at hp
    have hc : X.color d = i := hp.2
    have hab : b = X.adj a i := by rw [← htgt, ← hc, ← X.adj_src_color d, hsrc]
    rcases ih hp.1 with rfl | rfl
    · exact Or.inr hab
    · exact Or.inl (hab.trans (X.adj_adj u i))

private lemma faceOf_adj_eq_of_nonadj_path {X : EdgeColoredGraph.{u, v} n} [IsPremaniplex X]
    {i : Fin n} {u v : X.V} {p : X.toDartGraph.Path u v}
    (hp : HasColors X {c : Fin n | 1 < Nat.dist c.1 i.1} p) :
    faceOf X i u = faceOf X i v ∧ faceOf X i (X.adj u i) = faceOf X i (X.adj v i) := by
  refine ⟨faceOf_eq_of_path_ne (i := i) (by simp) hp, ?_⟩
  induction p with
  | nil => rfl
  | @cons a b q d hsrc htgt ih =>
    rw [hasColors_cons] at hp
    have hci : 1 < Nat.dist (X.color d).1 i.1 := hp.2
    have hne : X.color d ≠ i := fun e ↦ by rw [e, Nat.dist_self] at hci; omega
    have hba : X.adj b i = X.adj (X.adj a i) (X.color d) := by
      rw [← htgt, ← X.adj_src_color d, hsrc]
      exact IsPremaniplex.comm_nonadj (X.color d) i hci a
    have hsec : faceOf X i (X.adj b i) = faceOf X i (X.adj a i) := by
      rw [hba]; exact sectionOf_adj_of_mem X (by simp [hne]) (X.adj a i)
    exact (ih hp.1).trans hsec.symm

private lemma diamond_bot_top [IsManiplex X] (hpip : HasPathIntersectionProperty X)
    (hn1 : n = 1) :
    ∃ H₁ H₂ : FacePoset X, H₁ ≠ H₂ ∧
      ∀ H : FacePoset X, (FacePoset.bot < H ∧ H < FacePoset.top) ↔ (H = H₁ ∨ H = H₂) := by
  let i : Fin n := ⟨0, by omega⟩
  obtain ⟨Φ⟩ := ‹IsManiplex X›.connected.1
  refine ⟨FacePoset.proper i (faceOf X i Φ),
    FacePoset.proper i (faceOf X i (X.adj Φ i)), ?_, fun d ↦ ?_⟩
  · exact fun h ↦ faceOf_adj_ne X hpip Φ i (proper_inj h).symm
  · constructor
    · rintro ⟨hbd, hdt⟩
      cases d with
      | bot => exact False.elim (lt_irrefl _ hbd)
      | top => exact False.elim (lt_irrefl _ hdt)
      | proper l H =>
        have hli : l = i := Fin.ext (by have := l.isLt; omega)
        subst hli
        obtain ⟨Ψ, rfl⟩ := Quotient.exists_rep H
        obtain ⟨p⟩ := ‹IsManiplex X›.connected.2 Φ Ψ
        have hp : HasColors X {i} p := fun c _ ↦
          show c = i from Fin.ext (by have := c.isLt; omega)
        rcases eq_or_adj_of_hasColors_singleton hp with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
    · rintro (rfl | rfl) <;> exact ⟨bot_lt_proper X i _, proper_lt_top X i _⟩

private lemma diamond_bot_proper [IsManiplex X] (hpip : HasPathIntersectionProperty X)
    (j : Fin n) (G : IFace X j) (hj1 : j.1 = 1) :
    ∃ H₁ H₂ : FacePoset X, H₁ ≠ H₂ ∧
      ∀ H : FacePoset X,
        (FacePoset.bot < H ∧ H < FacePoset.proper j G) ↔ (H = H₁ ∨ H = H₂) := by
  let i : Fin n := ⟨0, by have := j.isLt; omega⟩
  obtain ⟨Φ, hΦ⟩ := Quotient.exists_rep G
  refine ⟨FacePoset.proper i (faceOf X i Φ),
    FacePoset.proper i (faceOf X i (X.adj Φ i)), ?_, fun d ↦ ?_⟩
  · exact fun h ↦ faceOf_adj_ne X hpip Φ i (proper_inj h).symm
  · constructor
    · rintro ⟨hbd, hdj⟩
      cases d with
      | bot => exact False.elim (lt_irrefl _ hbd)
      | top => exact False.elim (hdj.not_ge le_top)
      | proper l H =>
        have hlt : (l : ℤ) < (j : ℤ) := faceRank_strictMono X hdj
        have hli : l = i := Fin.ext (by dsimp [i]; omega)
        subst hli
        rcases hdj.le with ⟨-, Ψ, hΨi, hΨj⟩
        obtain ⟨w, p₁, p₂, hp₁, hp₂⟩ := split_colors_around j (hΦ.trans hΨj.symm)
        have hp₁' : HasColors X {c : Fin n | 1 < Nat.dist c.1 i.1} p₁ := fun c hc ↦ by
          have hcj := hp₁ c hc; change j.1 < c.1 at hcj
          change 1 < Nat.dist c.1 i.1
          rw [Nat.dist_comm, Nat.dist_eq_sub_of_le (by dsimp [i]; omega)]
          dsimp [i]; omega
        obtain ⟨hwΦ, hwΦa⟩ := faceOf_adj_eq_of_nonadj_path hp₁'
        have hp₂' : HasColors X {i} p₂ := fun c hc ↦ by
          have hcj := hp₂ c hc; change c.1 < j.1 at hcj
          exact Fin.ext (by dsimp [i]; omega)
        rcases eq_or_adj_of_hasColors_singleton hp₂' with rfl | rfl
        · exact Or.inl (congrArg (FacePoset.proper i) (hΨi.symm.trans hwΦ.symm))
        · exact Or.inr (congrArg (FacePoset.proper i) (hΨi.symm.trans hwΦa.symm))
    · have hij_lt : i < j := Fin.mk_lt_mk.mpr (by omega)
      have hij_ne : i ≠ j := ne_of_lt hij_lt
      have hΦj : faceOf X j (X.adj Φ i) = G :=
        (sectionOf_adj_of_mem X (by simp [hij_ne]) Φ).trans hΦ
      rintro (rfl | rfl)
      · exact ⟨bot_lt_proper X i _, lt_of_le_of_ne ⟨hij_lt.le, Φ, rfl, hΦ⟩
          fun heq ↦ hij_ne (proper_rank_inj heq)⟩
      · exact ⟨bot_lt_proper X i _, lt_of_le_of_ne ⟨hij_lt.le, X.adj Φ i, rfl, hΦj⟩
          fun heq ↦ hij_ne (proper_rank_inj heq)⟩

private lemma diamond_proper_top [IsManiplex X] (hpip : HasPathIntersectionProperty X)
    (k : Fin n) (F : IFace X k) (hk2 : k.1 + 2 = n) :
    ∃ H₁ H₂ : FacePoset X, H₁ ≠ H₂ ∧
      ∀ H : FacePoset X,
        (FacePoset.proper k F < H ∧ H < FacePoset.top) ↔ (H = H₁ ∨ H = H₂) := by
  let i : Fin n := ⟨k.1 + 1, by omega⟩
  obtain ⟨Φ, hΦ⟩ := Quotient.exists_rep F
  refine ⟨FacePoset.proper i (faceOf X i Φ),
    FacePoset.proper i (faceOf X i (X.adj Φ i)), ?_, fun d ↦ ?_⟩
  · exact fun h ↦ faceOf_adj_ne X hpip Φ i (proper_inj h).symm
  · constructor
    · rintro ⟨hkd, hdt⟩
      cases d with
      | bot => exact False.elim (hkd.not_ge bot_le)
      | top => exact False.elim (lt_irrefl _ hdt)
      | proper l H =>
        have hlt : (k : ℤ) < (l : ℤ) := faceRank_strictMono X hkd
        have hli : l = i := Fin.ext (by have := l.isLt; dsimp [i]; omega)
        subst hli
        rcases hkd.le with ⟨-, Ψ, hΨk, hΨi⟩
        obtain ⟨w, p₁, p₂, hp₁, hp₂⟩ := split_colors_around_rev k (hΦ.trans hΨk.symm)
        have hp₁' : HasColors X {c : Fin n | 1 < Nat.dist c.1 i.1} p₁ := fun c hc ↦ by
          have hck := hp₁ c hc; change c.1 < k.1 at hck
          change 1 < Nat.dist c.1 i.1
          rw [Nat.dist_eq_sub_of_le (by dsimp [i]; omega)]; dsimp [i]; omega
        obtain ⟨hwΦ, hwΦa⟩ := faceOf_adj_eq_of_nonadj_path hp₁'
        have hp₂' : HasColors X {i} p₂ := fun c hc ↦ by
          have hck := hp₂ c hc; change k.1 < c.1 at hck
          have _hival : i.1 = k.1 + 1 := rfl
          exact Fin.ext (by have := c.isLt; omega)
        rcases eq_or_adj_of_hasColors_singleton hp₂' with rfl | rfl
        · exact Or.inl (congrArg (FacePoset.proper i) (hΨi.symm.trans hwΦ.symm))
        · exact Or.inr (congrArg (FacePoset.proper i) (hΨi.symm.trans hwΦa.symm))
    · have hki_lt : k < i := Fin.mk_lt_mk.mpr (by omega)
      have hki_ne : k ≠ i := ne_of_lt hki_lt
      have hΦk : faceOf X k (X.adj Φ i) = F :=
        (sectionOf_adj_of_mem X (by simp [hki_ne.symm]) Φ).trans hΦ
      rintro (rfl | rfl)
      · exact ⟨lt_of_le_of_ne ⟨hki_lt.le, Φ, hΦ, rfl⟩
          fun heq ↦ hki_ne (proper_rank_inj heq), proper_lt_top X i _⟩
      · exact ⟨lt_of_le_of_ne ⟨hki_lt.le, X.adj Φ i, hΦk, rfl⟩
          fun heq ↦ hki_ne (proper_rank_inj heq), proper_lt_top X i _⟩

private lemma diamond_proper_proper [IsManiplex X] (hpip : HasPathIntersectionProperty X)
    (k m : Fin n) (F : IFace X k) (G : IFace X m)
    (hFG : FacePoset.proper k F < FacePoset.proper m G) (hkm : k.1 + 2 = m.1) :
    ∃ H₁ H₂ : FacePoset X, H₁ ≠ H₂ ∧
      ∀ H : FacePoset X,
        (FacePoset.proper k F < H ∧ H < FacePoset.proper m G) ↔ (H = H₁ ∨ H = H₂) := by
  let i : Fin n := ⟨k.1 + 1, by have := m.isLt; omega⟩
  have hchain2 : IsChain (· ≤ ·) ({FacePoset.proper k F, FacePoset.proper m G} :
      Set (FacePoset X)) := by
    rintro a (rfl | rfl) b (rfl | rfl) hne
    · exact False.elim (hne rfl)
    · exact Or.inl hFG.le
    · exact Or.inr hFG.le
    · exact False.elim (hne rfl)
  obtain ⟨Φ, hΦ⟩ := chain_exists_flag X n _ hchain2 (fun r _ _ ↦ r.isLt)
  have hΦk : faceOf X k Φ = F := hΦ k F (Set.mem_insert _ _)
  have hΦm : faceOf X m Φ = G := hΦ m G (Set.mem_insert_of_mem _ rfl)
  refine ⟨FacePoset.proper i (faceOf X i Φ),
    FacePoset.proper i (faceOf X i (X.adj Φ i)), ?_, fun d ↦ ?_⟩
  · exact fun h ↦ faceOf_adj_ne X hpip Φ i (proper_inj h).symm
  · constructor
    · rintro ⟨hkd, hdm⟩
      cases d with
      | bot => exact False.elim (hkd.not_ge bot_le)
      | top => exact False.elim (hdm.not_ge le_top)
      | proper l H =>
        have hkl : (k : ℤ) < (l : ℤ) := faceRank_strictMono X hkd
        have hlm : (l : ℤ) < (m : ℤ) := faceRank_strictMono X hdm
        have hli : l = i := Fin.ext (by dsimp [i]; omega)
        subst hli
        have hchain3 : IsChain (· ≤ ·)
            ({FacePoset.proper k F, FacePoset.proper i H, FacePoset.proper m G} :
              Set (FacePoset X)) := by
          rintro a (rfl | rfl | rfl) b (rfl | rfl | rfl) hne
          · exact False.elim (hne rfl)
          · exact Or.inl hkd.le
          · exact Or.inl hFG.le
          · exact Or.inr hkd.le
          · exact False.elim (hne rfl)
          · exact Or.inl hdm.le
          · exact Or.inr hFG.le
          · exact Or.inr hdm.le
          · exact False.elim (hne rfl)
        obtain ⟨Ψ, hΨ⟩ := chain_exists_flag X n _ hchain3 (fun r _ _ ↦ r.isLt)
        have hΨk : faceOf X k Ψ = F := hΨ k F (Set.mem_insert _ _)
        have hΨi : faceOf X i Ψ = H := hΨ i H (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
        have hΨm : faceOf X m Ψ = G :=
          hΨ m G (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
        obtain ⟨Ω₁, q₁, q₂, hq₁, hq₂⟩ := split_colors_around_rev k (hΦk.trans hΨk.symm)
        obtain ⟨Ω₂, r₁, r₂, hr₁, hr₂⟩ := split_colors_around m (hΦm.trans hΨm.symm)
        have hgap : HasColors X ({c : Fin n | m < c} ∪ {c : Fin n | c < k})
            (q₁.reverse.append r₁) := by
          rw [hasColors_append, hasColors_reverse]
          exact ⟨HasColors.mono (fun c hc ↦ Or.inr hc) hq₁,
            HasColors.mono (fun c hc ↦ Or.inl hc) hr₁⟩
        have hsep : ∀ a ∈ {c : Fin n | m < c}, ∀ b ∈ {c : Fin n | c < k},
            1 < Nat.dist a.1 b.1 := by
          intro a ha b hb; change m.1 < a.1 at ha; change b.1 < k.1 at hb
          rw [Nat.dist_comm, Nat.dist_eq_sub_of_le (by omega)]; omega
        obtain ⟨Ω₃, p_hi, p_lo, hp_hi, hp_lo, -⟩ := exists_split_hasColors_of_union hsep hgap
        have _hival : i.1 = k.1 + 1 := rfl
        have h_hi : ∃ s₁ : X.toDartGraph.Path Ω₃ Ψ,
            HasColors X (intervalColors n i.1 (n - 1)) s₁ := by
          refine ⟨p_hi.reverse.append q₂, (hasColors_append _ _).mpr ⟨?_, ?_⟩⟩
          · rw [hasColors_reverse]; intro c hc
            have hcm := hp_hi c hc; change m.1 < c.1 at hcm
            rw [mem_intervalColors]; have := c.isLt; omega
          · intro c hc; have hck := hq₂ c hc; change k.1 < c.1 at hck
            rw [mem_intervalColors]; have := c.isLt; omega
        have h_lo : ∃ s₂ : X.toDartGraph.Path Ω₃ Ψ,
            HasColors X (intervalColors n 0 i.1) s₂ := by
          refine ⟨p_lo.append r₂, (hasColors_append _ _).mpr ⟨?_, ?_⟩⟩
          · intro c hc; have hck := hp_lo c hc; change c.1 < k.1 at hck
            rw [mem_intervalColors]; omega
          · intro c hc; have hcm := hr₂ c hc; change c.1 < m.1 at hcm
            rw [mem_intervalColors]; omega
        obtain ⟨s, hs⟩ := (hasPathIntersectionProperty_iff_hasColors X).mp hpip i.1 i.1 Ω₃ Ψ
          h_hi h_lo
        have hs' : HasColors X {i} s := fun c hc ↦ by
          have hci := hs c hc; rw [mem_intervalColors] at hci
          exact Fin.ext (by omega)
        have hnonadj : HasColors X {c : Fin n | 1 < Nat.dist c.1 i.1} (q₁.append p_hi) := by
          rw [hasColors_append]; refine ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
          · have hck := hq₁ c hc; change c.1 < k.1 at hck
            change 1 < Nat.dist c.1 i.1
            rw [Nat.dist_eq_sub_of_le (by omega)]; omega
          · have hcm := hp_hi c hc; change m.1 < c.1 at hcm
            change 1 < Nat.dist c.1 i.1
            rw [Nat.dist_comm, Nat.dist_eq_sub_of_le (by omega)]; omega
        obtain ⟨hΩ₃Φ, hΩ₃Φa⟩ := faceOf_adj_eq_of_nonadj_path hnonadj
        rcases eq_or_adj_of_hasColors_singleton hs' with rfl | rfl
        · exact Or.inl (congrArg (FacePoset.proper i) (hΨi.symm.trans hΩ₃Φ.symm))
        · exact Or.inr (congrArg (FacePoset.proper i) (hΨi.symm.trans hΩ₃Φa.symm))
    · have _hival : i.1 = k.1 + 1 := rfl
      have hki_lt : k < i := Fin.mk_lt_mk.mpr (by omega)
      have him_lt : i < m := Fin.mk_lt_mk.mpr (by omega)
      have hki_ne : k ≠ i := ne_of_lt hki_lt
      have him_ne : i ≠ m := ne_of_lt him_lt
      have hΦka : faceOf X k (X.adj Φ i) = F :=
        (sectionOf_adj_of_mem X (by simp [hki_ne.symm]) Φ).trans hΦk
      have hΦma : faceOf X m (X.adj Φ i) = G :=
        (sectionOf_adj_of_mem X (by simp [him_ne]) Φ).trans hΦm
      rintro (rfl | rfl)
      · exact ⟨lt_of_le_of_ne ⟨hki_lt.le, Φ, hΦk, rfl⟩
          fun heq ↦ hki_ne (proper_rank_inj heq),
          lt_of_le_of_ne ⟨him_lt.le, Φ, rfl, hΦm⟩
          fun heq ↦ him_ne (proper_rank_inj heq)⟩
      · exact ⟨lt_of_le_of_ne ⟨hki_lt.le, X.adj Φ i, hΦka, rfl⟩
          fun heq ↦ hki_ne (proper_rank_inj heq),
          lt_of_le_of_ne ⟨him_lt.le, X.adj Φ i, rfl, hΦma⟩
          fun heq ↦ him_ne (proper_rank_inj heq)⟩

private lemma adjacent_toFlag_adj [IsManiplex X] (hpip : HasPathIntersectionProperty X)
    (v : X.V) (i : Fin n) :
    AbstractPolytope.Adjacent (toFlag X v) (toFlag X (X.adj v i)) := by
  refine ⟨FacePoset.proper i (faceOf X i v), Or.inr ⟨i, rfl⟩,
    FacePoset.proper i (faceOf X i (X.adj v i)), Or.inr ⟨i, rfl⟩,
    fun h ↦ faceOf_adj_ne X hpip v i (proper_inj h).symm, ?_⟩
  ext x
  simp only [Set.mem_sdiff, Set.mem_singleton_iff]
  change (x ∈ flagSet X v ∧ x ≠ FacePoset.proper i (faceOf X i v)) ↔
    (x ∈ flagSet X (X.adj v i) ∧ x ≠ FacePoset.proper i (faceOf X i (X.adj v i)))
  constructor
  · rintro ⟨(hbt | ⟨j, rfl⟩), hne⟩
    · refine ⟨Or.inl hbt, ?_⟩
      rcases hbt with rfl | rfl <;> intro h <;> cases h
    · have hji : j ≠ i := fun e ↦ hne (e ▸ rfl)
      have hfeq : faceOf X j (X.adj v i) = faceOf X j v :=
        sectionOf_adj_of_mem X (by simp [hji.symm]) v
      refine ⟨Or.inr ⟨j, congrArg (FacePoset.proper j) hfeq.symm⟩, fun h ↦ ?_⟩
      exact hji (proper_rank_inj h)
  · rintro ⟨(hbt | ⟨j, rfl⟩), hne⟩
    · refine ⟨Or.inl hbt, ?_⟩
      rcases hbt with rfl | rfl <;> intro h <;> cases h
    · have hji : j ≠ i := fun e ↦ hne (e ▸ rfl)
      have hfeq : faceOf X j (X.adj v i) = faceOf X j v :=
        sectionOf_adj_of_mem X (by simp [hji.symm]) v
      refine ⟨Or.inr ⟨j, congrArg (FacePoset.proper j) hfeq⟩, fun h ↦ ?_⟩
      exact hji (proper_rank_inj h)

private lemma inter_flagSet_subset {u v w : X.V}
    (hagree : ∀ i : Fin n, faceOf X i u = faceOf X i v → faceOf X i u = faceOf X i w) :
    flagSet X u ∩ flagSet X v ⊆ flagSet X w := by
  rintro x ⟨hxu, hxv⟩
  rcases hxu with hbt | ⟨i, rfl⟩
  · exact Or.inl hbt
  · rcases hxv with (h | h) | ⟨j, hj⟩
    · cases h
    · cases h
    · have hij : i = j := proper_rank_inj hj
      subst hij
      have hfeq : faceOf X i u = faceOf X i v := proper_inj hj
      exact Or.inr ⟨i, congrArg (FacePoset.proper i) (hagree i hfeq)⟩

end FacePoset

/-- Whenever an `n`-maniplex `X` satisfies `HasPathIntersectionProperty X`, its face poset
`FacePoset X` is an abstract `n`-polytope (`AbstractPolytope.IsAbstractPolytope`). -/
theorem facePosetIsAbstractPolytope {n : ℕ} (X : EdgeColoredGraph.{u, v} n)
    [IsManiplex X] (hpip : HasPathIntersectionProperty X) :
    AbstractPolytope.IsAbstractPolytope (FacePoset X) n where
  exists_rank := by
    refine ⟨FacePoset.faceRank X, FacePoset.faceRank_strictMono X,
      FacePoset.faceRank_bounds X, fun C hC k hk1 hk2 ↦ ?_⟩
    obtain ⟨v, rfl⟩ := FacePoset.exists_flagSet_eq_of_isMaxChain X hC
    by_cases hbot : k = -1
    · exact ⟨FacePoset.bot, Or.inl (Or.inl rfl), by simp [hbot]⟩
    · by_cases htop : k = n
      · exact ⟨FacePoset.top, Or.inl (Or.inr rfl), by simp [htop]⟩
      · let i : Fin n := ⟨k.toNat, by omega⟩
        exact ⟨FacePoset.proper i (faceOf X i v), Or.inr ⟨i, rfl⟩, by simp [i]; omega⟩
  diamond {F G} hFG hcov := by
    obtain ⟨H, hFH, hHG⟩ := hcov
    have hdiff : FacePoset.faceRank X G = FacePoset.faceRank X F + 2 := by
      rw [FacePoset.faceRank_eq_add_one_of_covBy X hHG,
        FacePoset.faceRank_eq_add_one_of_covBy X hFH]
      omega
    cases F with
    | top => exact False.elim (hFG.not_ge le_top)
    | bot =>
      cases G with
      | bot => exact False.elim (lt_irrefl _ hFG)
      | top =>
        simp only [FacePoset.faceRank_bot, FacePoset.faceRank_top] at hdiff
        exact FacePoset.diamond_bot_top X hpip (by omega)
      | proper j G' =>
        simp only [FacePoset.faceRank_bot, FacePoset.faceRank_proper] at hdiff
        exact FacePoset.diamond_bot_proper X hpip j G' (by omega)
    | proper k F' =>
      cases G with
      | bot => exact False.elim (hFG.not_ge bot_le)
      | top =>
        simp only [FacePoset.faceRank_proper, FacePoset.faceRank_top] at hdiff
        exact FacePoset.diamond_proper_top X hpip k F' (by omega)
      | proper m G' =>
        simp only [FacePoset.faceRank_proper] at hdiff
        exact FacePoset.diamond_proper_proper X hpip k m F' G' hFG (by omega)
  stronglyFlagConnected Φ Ψ := by
    classical
    obtain ⟨u, hu⟩ := FacePoset.exists_flagSet_eq_of_isMaxChain X Φ.2
    obtain ⟨v, hv⟩ := FacePoset.exists_flagSet_eq_of_isMaxChain X Ψ.2
    have hΦ : Φ = FacePoset.toFlag X u := AbstractPolytope.Flag.ext hu
    have hΨ : Ψ = FacePoset.toFlag X v := AbstractPolytope.Flag.ext hv
    subst hΦ; subst hΨ
    let J : Finset (Fin n) := Finset.univ.filter fun i ↦ faceOf X i u = faceOf X i v
    obtain ⟨q⟩ := ‹IsManiplex X›.connected.2 u v
    have hq : HasColors X (intervalColors n 0 (n - 1)) q := fun c _ ↦ by
      rw [mem_intervalColors]; have := c.isLt; omega
    obtain ⟨p, hp⟩ := FacePoset.exists_path_avoiding_of_pip X hpip J.card 0 (n - 1) J rfl u v
      ⟨q, hq⟩ (fun j _ ↦ ⟨Nat.zero_le _, by have := j.isLt; omega⟩)
      (fun j hj ↦ (Finset.mem_filter.mp hj).2)
    have hwalk : ∀ {w : X.V} (r : X.toDartGraph.Path u w),
        HasColors X (intervalColors n 0 (n - 1) \ (J : Set (Fin n))) r →
        Relation.ReflTransGen
          (fun Λ₁ Λ₂ ↦ AbstractPolytope.Adjacent Λ₁ Λ₂ ∧
            ((FacePoset.toFlag X u).1 ∩ (FacePoset.toFlag X v).1) ⊆ Λ₁.1 ∧
            ((FacePoset.toFlag X u).1 ∩ (FacePoset.toFlag X v).1) ⊆ Λ₂.1)
          (FacePoset.toFlag X u) (FacePoset.toFlag X w) := by
      intro w r hr
      induction r with
      | nil => exact Relation.ReflTransGen.refl
      | @cons a b r' d hs ht ih =>
        rw [hasColors_cons] at hr
        have hb : b = X.adj a (X.color d) := by rw [← ht, ← hs, X.adj_src_color d]
        subst hb
        refine Relation.ReflTransGen.tail (ih hr.1)
          ⟨FacePoset.adjacent_toFlag_adj X hpip a (X.color d), ?_, ?_⟩
        · exact FacePoset.inter_flagSet_subset X fun i hi ↦
            FacePoset.faceOf_eq_of_path_ne (i := i)
              (I := intervalColors n 0 (n - 1) \ (J : Set (Fin n)))
              (fun hmem ↦ hmem.2 (Finset.mem_coe.mpr
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))) hr.1
        · exact FacePoset.inter_flagSet_subset X fun i hi ↦ by
            have hia : faceOf X i u = faceOf X i a :=
              FacePoset.faceOf_eq_of_path_ne (i := i)
                (I := intervalColors n 0 (n - 1) \ (J : Set (Fin n)))
                (fun hmem ↦ hmem.2 (Finset.mem_coe.mpr
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))) hr.1
            have hne : X.color d ≠ i := fun heq ↦
              hr.2.2 (heq ▸ Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))
            exact hia.trans (sectionOf_adj_of_mem X (by simp [hne]) a).symm
    exact hwalk p hp

/-- **Garza-Vargas & Hubard Polytopality Theorem**: an `n`-maniplex `X` is polytopal
(isomorphic to the flag graph of an abstract `n`-polytope) if and only if `X` satisfies the
Path Intersection Property. -/
theorem isPolytopal_iff_hasPathIntersectionProperty {n : ℕ} (X : EdgeColoredGraph.{u, v} n)
    [IsManiplex X] : IsPolytopal X ↔ HasPathIntersectionProperty X := by
  refine ⟨IsPolytopal.hasPathIntersectionProperty, fun hpip ↦ ?_⟩
  have hAP : AbstractPolytope.IsAbstractPolytope (FacePoset X) n :=
    facePosetIsAbstractPolytope X hpip
  have hrank : FacePoset.faceRank X = AbstractPolytope.rank (FacePoset X) := by
    apply AbstractPolytope.rank_unique (FacePoset.faceRank_strictMono X)
      (FacePoset.faceRank_bounds X)
    intro C hC k hk1 hk2
    obtain ⟨v, rfl⟩ := FacePoset.exists_flagSet_eq_of_isMaxChain X hC
    by_cases hbot : k = -1
    · exact ⟨FacePoset.bot, Or.inl (Or.inl rfl), by simp [hbot]⟩
    · by_cases htop : k = n
      · exact ⟨FacePoset.top, Or.inl (Or.inr rfl), by simp [htop]⟩
      · let i : Fin n := ⟨k.toNat, by omega⟩
        exact ⟨FacePoset.proper i (faceOf X i v), Or.inr ⟨i, rfl⟩, by simp [i]; omega⟩
  have htoFlag_face : ∀ (v : X.V) (i : Fin n),
      (FacePoset.toFlag X v).face i = FacePoset.proper i (faceOf X i v) := by
    intro v i
    apply AbstractPolytope.Flag.face_eq_of_mem (FacePoset.toFlag X v) (Or.inr ⟨i, rfl⟩)
    rw [← hrank, FacePoset.faceRank_proper]
  refine ⟨FacePoset X, inferInstance, inferInstance, hAP, ⟨?_⟩⟩
  refine (ColorHom.ofMapV (FacePoset.toFlag X) fun v i ↦ ?_).toColorIsoOfBijective ?_
  · rw [flagGraph_adj]
    apply AbstractPolytope.Flag.adj_unique
    · intro j hj
      rw [htoFlag_face, htoFlag_face]
      exact congrArg (FacePoset.proper j)
        (sectionOf_adj_of_mem X (show i ∈ ({j}ᶜ : Set (Fin n)) from hj.symm) v)
    · rw [htoFlag_face, htoFlag_face]
      exact fun h ↦ FacePoset.faceOf_adj_ne X hpip v i (FacePoset.proper_inj h)
  · refine ⟨fun u v heq ↦ FacePoset.eq_of_forall_faceOf_eq X hpip fun i ↦ ?_, fun Φ ↦ ?_⟩
    · change FacePoset.toFlag X u = FacePoset.toFlag X v at heq
      have h1 := congrArg (fun Λ : AbstractPolytope.Flag (FacePoset X) ↦ Λ.face i) heq
      rw [htoFlag_face, htoFlag_face] at h1
      exact FacePoset.proper_inj h1
    · obtain ⟨v, hv⟩ := FacePoset.exists_flagSet_eq_of_isMaxChain X Φ.2
      exact ⟨v, AbstractPolytope.Flag.ext hv.symm⟩

end

end

end PaperLib.Maniplex
