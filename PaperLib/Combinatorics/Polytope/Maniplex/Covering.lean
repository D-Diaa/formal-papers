/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import PaperLib.Combinatorics.Polytope.Maniplex.Basic

/-!
# Maniplex Coverings, Maniplex Homotopy, and Voltage Premaniplexes

Coverings of `n`-edge-colored graphs and premaniplexes, maniplex path homotopy (equivalence with
equality in `UniversalStringGroup n`), color-restricted fundamental groupoids and union-splitting,
and voltage premaniplexes with their derived edge-colored graphs.

## Main declarations

* `PaperLib.Maniplex.ColorHom.IsCovering`,
  `PaperLib.Maniplex.ColorHom.isCovering_iff_surjective_mapV`,
  `PaperLib.Maniplex.ColorHom.isCovering_of_connected`,
  `PaperLib.Maniplex.ColorHom.IsCovering.mapD_surjective`,
  `PaperLib.Maniplex.ColorIso.toColorHom_isCovering`,
  `PaperLib.Maniplex.ColorHom.IsCovering.comp`,
  `PaperLib.Maniplex.ColorHom.IsCovering.connected_target`.
* `PaperLib.Maniplex.ManiplexMove`, `PaperLib.Maniplex.ManiplexHomotopic`,
  `PaperLib.Maniplex.DartGraph.PathHomotopic.toManiplexHomotopic`,
  `PaperLib.Maniplex.maniplexHomotopic_iff_pathWord_eq`,
  `PaperLib.Maniplex.ManiplexFundGroupoid`, `PaperLib.Maniplex.ManiplexFundGroup`,
  `PaperLib.Maniplex.HasColors`, `PaperLib.Maniplex.hasColors_iff_section`,
  `PaperLib.Maniplex.ManiplexFundGroupoidIn`,
  `PaperLib.Maniplex.exists_split_hasColors_of_union`.
* `PaperLib.Maniplex.IsPremaniplexVoltage`,
  `PaperLib.Maniplex.isPremaniplexVoltage_iff_swap`,
  `PaperLib.Maniplex.pathVoltage_eq_of_maniplexHomotopic`,
  `PaperLib.Maniplex.maniplexFundGroupoidVoltage`,
  `PaperLib.Maniplex.EdgeColoredGraph.derivedEdgeColored`,
  `PaperLib.Maniplex.EdgeColoredGraph.derivedEdgeColored_adj`,
  `PaperLib.Maniplex.isPremaniplex_derivedEdgeColored`,
  `PaperLib.Maniplex.EdgeColoredGraph.derivedColorProj`,
  `PaperLib.Maniplex.isCovering_derivedColorProj`,
  `PaperLib.Maniplex.isManiplex_derivedEdgeColored_iff`,
  `PaperLib.Maniplex.EdgeColoredGraph.deckColorAut`,
  `PaperLib.Maniplex.EdgeColoredGraph.deckColorHom`,
  `PaperLib.Maniplex.EdgeColoredGraph.deckColorHom_injective`,
  `PaperLib.Maniplex.EdgeColoredGraph.derivedColorProj_mapV_eq_iff_exists_deck`,
  `PaperLib.Maniplex.liftPath_hasColors`.

## References

* S. Wilson, *Maniplexes: Part 1: Maps, Polytopes, Symmetry and Operators*, Symmetry 4 (2012),
  265–275, DOI: 10.3390/sym4020265.
* A. Malnič, *Group actions, coverings and lifts of automorphisms*, Discrete Mathematics
  182 (1998), 203–218, DOI: 10.1016/s0012-365x(97)00141-6.
* A. Malnič, R. Nedela, M. Škoviera, *Lifting Graph Automorphisms by Voltage Assignments*,
  European Journal of Combinatorics 21 (2000), 927–947, DOI: 10.1006/eujc.2000.0390.
-/

public section

universe u v w x y z

namespace PaperLib.Maniplex

/-! ### 1. Coverings of edge-colored graphs -/

section
namespace ColorHom
variable {n : ℕ} {X : EdgeColoredGraph.{u, v} n} {Y : EdgeColoredGraph.{w, x} n}
  {Z : EdgeColoredGraph.{y, z} n}

/-- A color-preserving homomorphism `f : ColorHom X Y` is a *covering* if `f.mapV` is
surjective. -/
@[expose] def IsCovering (f : ColorHom X Y) : Prop := Function.Surjective f.mapV

theorem isCovering_def (f : ColorHom X Y) : f.IsCovering = Function.Surjective f.mapV := rfl

@[simp, grind =] theorem isCovering_iff_surjective_mapV (f : ColorHom X Y) :
    f.IsCovering ↔ Function.Surjective f.mapV := Iff.rfl

theorem isCovering_id (X : EdgeColoredGraph.{u, v} n) : (ColorHom.id X).IsCovering :=
  Function.surjective_id

theorem isCovering_of_connected (f : ColorHom X Y) [Nonempty X.V]
    (hconn : Y.toDartGraph.Connected) : f.IsCovering := f.surjective_of_connected hconn

theorem IsCovering.mapD_surjective {f : ColorHom X Y} (hf : f.IsCovering) :
    Function.Surjective f.mapD := fun d ↦ by
  obtain ⟨u, hu⟩ := hf (Y.src d)
  exact ⟨X.dartAt u (Y.color d), by rw [f.map_dartAt, hu, Y.dartAt_src_color]⟩

theorem IsCovering.comp {g : ColorHom Y Z} {f : ColorHom X Y} (hg : g.IsCovering)
    (hf : f.IsCovering) : (g.comp f).IsCovering := fun z ↦ by
  obtain ⟨y, rfl⟩ := hg z; obtain ⟨x, rfl⟩ := hf y; exact ⟨x, rfl⟩

theorem IsCovering.connected_target {f : ColorHom X Y} (hf : f.IsCovering)
    (hX : X.toDartGraph.Connected) : Y.toDartGraph.Connected :=
  f.toHom.connected_of_surjective hf hX

theorem IsCovering.isPremaniplex_target {f : ColorHom X Y} (hf : f.IsCovering)
    [IsPremaniplex X] : IsPremaniplex Y where
  comm_nonadj i j hij y := by
    obtain ⟨x, rfl⟩ := hf y
    rw [← f.map_adj, ← f.map_adj, ← f.map_adj, ← f.map_adj, IsPremaniplex.comm_nonadj i j hij x]

theorem IsCovering.ext_comp_left {f : ColorHom X Y} (hf : f.IsCovering) {g₁ g₂ : ColorHom Y Z}
    (h : g₁.comp f = g₂.comp f) : g₁ = g₂ := ColorHom.ext_mapV fun y ↦ by
  obtain ⟨x, rfl⟩ := hf y; exact congrArg (fun k : ColorHom X Z ↦ k.mapV x) h
end ColorHom

theorem ColorIso.toColorHom_isCovering {n : ℕ} {X : EdgeColoredGraph.{u, v} n}
    {Y : EdgeColoredGraph.{w, x} n} (φ : ColorIso X Y) : φ.toColorHom.IsCovering :=
  φ.equivV.surjective
end

/-! ### 2. Maniplex homotopy, fundamental groupoid, and color-restricted paths -/

section

/-- Elementary maniplex moves on paths in `X`: either a `DartGraph.ElementaryMove` or a swap of
two consecutive darts of colors `i, j` with `1 < Nat.dist i.1 j.1` sharing endpoint `z`. -/
inductive ManiplexMove {n : ℕ} (X : EdgeColoredGraph.{u, v} n) {u v : X.V} :
    X.toDartGraph.Path u v → X.toDartGraph.Path u v → Prop
  | elem {p q : X.toDartGraph.Path u v} (h : X.toDartGraph.ElementaryMove p q) :
      ManiplexMove X p q
  | swap {w z : X.V} (a : X.toDartGraph.Path u w) (i j : Fin n)
      (hdist : 1 < Nat.dist i.1 j.1)
      (hij : X.adj (X.adj w i) j = z) (hji : X.adj (X.adj w j) i = z)
      (b : X.toDartGraph.Path z v) :
      ManiplexMove X
        (((a.cons (X.dartAt w i) (X.src_dartAt w i) (X.tgt_dartAt w i)).cons
          (X.dartAt (X.adj w i) j) (X.src_dartAt _ j) (by rw [X.tgt_dartAt, hij])).append b)
        (((a.cons (X.dartAt w j) (X.src_dartAt w j) (X.tgt_dartAt w j)).cons
          (X.dartAt (X.adj w j) i) (X.src_dartAt _ i) (by rw [X.tgt_dartAt, hji])).append b)

/-- Maniplex-homotopy relation on `X.toDartGraph.Path u v`, generated by `ManiplexMove X`. -/
@[expose] def ManiplexHomotopic {n : ℕ} (X : EdgeColoredGraph.{u, v} n) {u v : X.V} :
    X.toDartGraph.Path u v → X.toDartGraph.Path u v → Prop := Relation.EqvGen (ManiplexMove X)

theorem maniplexHomotopic_def {n : ℕ} (X : EdgeColoredGraph.{u, v} n) {u v : X.V}
    (p q : X.toDartGraph.Path u v) :
    ManiplexHomotopic X p q = Relation.EqvGen (ManiplexMove X) p q := rfl
section
variable {n : ℕ} {X : EdgeColoredGraph.{u, v} n}
@[refl] theorem ManiplexHomotopic.refl {u v : X.V} (p : X.toDartGraph.Path u v) :
    ManiplexHomotopic X p p := Relation.EqvGen.refl p

@[symm] theorem ManiplexHomotopic.symm {u v : X.V} {p q : X.toDartGraph.Path u v}
    (h : ManiplexHomotopic X p q) : ManiplexHomotopic X q p := Relation.EqvGen.symm _ _ h

@[trans] theorem ManiplexHomotopic.trans {u v : X.V} {p q r : X.toDartGraph.Path u v}
    (h₁ : ManiplexHomotopic X p q) (h₂ : ManiplexHomotopic X q r) : ManiplexHomotopic X p r :=
  Relation.EqvGen.trans _ _ _ h₁ h₂
namespace DartGraph.PathHomotopic

/-- Graph homotopy of dart paths implies maniplex homotopy. -/
theorem toManiplexHomotopic {u v : X.V} {p q : X.toDartGraph.Path u v}
    (h : X.toDartGraph.PathHomotopic p q) : ManiplexHomotopic X p q := by
  induction h with
  | rel _ _ hm => exact Relation.EqvGen.rel _ _ (ManiplexMove.elem hm)
  | refl => exact ManiplexHomotopic.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end DartGraph.PathHomotopic

private lemma path_cons_two_congr {u w w₁ w₁' z : X.V} (a : X.toDartGraph.Path u w)
    {d₁ d₁' d₂ d₂' : X.D} (hd₁ : d₁ = d₁') (hw₁ : w₁ = w₁') (hd₂ : d₂ = d₂')
    (hs₁ : X.src d₁ = w) (ht₁ : X.tgt d₁ = w₁) (hs₂ : X.src d₂ = w₁) (ht₂ : X.tgt d₂ = z)
    (hs₁' : X.src d₁' = w) (ht₁' : X.tgt d₁' = w₁') (hs₂' : X.src d₂' = w₁')
    (ht₂' : X.tgt d₂' = z) :
    (a.cons d₁ hs₁ ht₁).cons d₂ hs₂ ht₂ = (a.cons d₁' hs₁' ht₁').cons d₂' hs₂' ht₂' := by
  subst hd₁; subst hw₁; subst hd₂; rfl

theorem ManiplexHomotopic.swap_darts {u v w w₁ z : X.V} (a : X.toDartGraph.Path u w)
    {d₁ d₂ : X.D} (hs₁ : X.src d₁ = w) (ht₁ : X.tgt d₁ = w₁) (hs₂ : X.src d₂ = w₁)
    (ht₂ : X.tgt d₂ = z) (hdist : 1 < Nat.dist (X.color d₁).1 (X.color d₂).1)
    (hji : X.adj (X.adj w (X.color d₂)) (X.color d₁) = z) (b : X.toDartGraph.Path z v) :
    ManiplexHomotopic X (((a.cons d₁ hs₁ ht₁).cons d₂ hs₂ ht₂).append b)
      (((a.cons (X.dartAt w (X.color d₂)) (X.src_dartAt w _) (X.tgt_dartAt w _)).cons
        (X.dartAt (X.adj w (X.color d₂)) (X.color d₁)) (X.src_dartAt _ _)
        (by rw [X.tgt_dartAt, hji])).append b) := by
  have hd₁ := (X.dartAt_eq_of_src_color hs₁ rfl).symm
  have hw₁ : w₁ = X.adj w (X.color d₁) := by rw [← ht₁, ← X.adj_src_color d₁, hs₁]
  have hd₂ := (X.dartAt_eq_of_src_color (hs₂.trans hw₁) rfl).symm
  have hij : X.adj (X.adj w (X.color d₁)) (X.color d₂) = z := by
    rw [← hw₁, ← hs₂, X.adj_src_color d₂, ht₂]
  rw [path_cons_two_congr a hd₁ hw₁ hd₂ hs₁ ht₁ hs₂ ht₂ (X.src_dartAt w _) (X.tgt_dartAt w _)
    (X.src_dartAt _ _) (by rw [X.tgt_dartAt, hij])]
  exact Relation.EqvGen.rel _ _ (ManiplexMove.swap a (X.color d₁) (X.color d₂) hdist hij hji b)

theorem ManiplexHomotopic.backtrack {u v w : X.V} (p : X.toDartGraph.Path u v) (d : X.D)
    (hsrc : X.src d = v) (htgt : X.tgt d = w) :
    ManiplexHomotopic X ((p.cons d hsrc htgt).cons (X.inv d) (by simp [htgt]) (by simp [hsrc]))
      p := (DartGraph.PathHomotopic.backtrack p d hsrc htgt).toManiplexHomotopic

theorem ManiplexHomotopic.cons {u v w : X.V} {p q : X.toDartGraph.Path u v}
    (h : ManiplexHomotopic X p q) (d : X.D) (hsrc : X.src d = v) (htgt : X.tgt d = w) :
    ManiplexHomotopic X (p.cons d hsrc htgt) (q.cons d hsrc htgt) := by
  induction h with
  | rel _ _ hm => cases hm with
    | elem he => exact (DartGraph.PathHomotopic.cons (Relation.EqvGen.rel _ _ he) d hsrc
        htgt).toManiplexHomotopic
    | swap a i j hdist hij hji b =>
      exact Relation.EqvGen.rel _ _ (ManiplexMove.swap a i j hdist hij hji (b.cons d hsrc htgt))
  | refl => exact ManiplexHomotopic.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem ManiplexHomotopic.append_left {u v w : X.V} (p : X.toDartGraph.Path u v)
    {q r : X.toDartGraph.Path v w} (h : ManiplexHomotopic X q r) :
    ManiplexHomotopic X (p.append q) (p.append r) := by
  induction h with
  | rel _ _ hm => cases hm with
    | elem he => exact (DartGraph.PathHomotopic.append_left p
        (Relation.EqvGen.rel _ _ he)).toManiplexHomotopic
    | swap a i j hdist hij hji b =>
      rw [← DartGraph.Path.append_assoc, DartGraph.Path.append_cons, DartGraph.Path.append_cons,
        ← DartGraph.Path.append_assoc, DartGraph.Path.append_cons, DartGraph.Path.append_cons]
      exact Relation.EqvGen.rel _ _ (ManiplexMove.swap (p.append a) i j hdist hij hji b)
  | refl => exact ManiplexHomotopic.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem ManiplexHomotopic.append_right {u v w : X.V} {p q : X.toDartGraph.Path u v}
    (h : ManiplexHomotopic X p q) (r : X.toDartGraph.Path v w) :
    ManiplexHomotopic X (p.append r) (q.append r) := by
  induction r with | nil => exact h | cons _ d hs ht ih => exact ih.cons d hs ht

theorem ManiplexHomotopic.append {u v w : X.V} {p₁ p₂ : X.toDartGraph.Path u v}
    {q₁ q₂ : X.toDartGraph.Path v w} (hp : ManiplexHomotopic X p₁ p₂)
    (hq : ManiplexHomotopic X q₁ q₂) : ManiplexHomotopic X (p₁.append q₁) (p₂.append q₂) :=
  (hp.append_right q₁).trans (hq.append_left p₂)

theorem ManiplexHomotopic.append_reverse {u v : X.V} (p : X.toDartGraph.Path u v) :
    ManiplexHomotopic X (p.append p.reverse) .nil :=
  (DartGraph.PathHomotopic.append_reverse p).toManiplexHomotopic

theorem ManiplexHomotopic.reverse_append {u v : X.V} (p : X.toDartGraph.Path u v) :
    ManiplexHomotopic X (p.reverse.append p) .nil :=
  (DartGraph.PathHomotopic.reverse_append p).toManiplexHomotopic

theorem ManiplexHomotopic.reverse {u v : X.V} {p q : X.toDartGraph.Path u v}
    (h : ManiplexHomotopic X p q) : ManiplexHomotopic X p.reverse q.reverse := by
  have h1 : ManiplexHomotopic X p.reverse (p.reverse.append (q.append q.reverse)) := by
    simpa only [DartGraph.Path.append_nil] using
      (ManiplexHomotopic.append_reverse q).symm.append_left p.reverse
  have h2 : ManiplexHomotopic X (p.reverse.append (q.append q.reverse)) q.reverse := by
    rw [← DartGraph.Path.append_assoc]; simpa only [DartGraph.Path.nil_append] using
      ((h.symm.append_left p.reverse).trans (ManiplexHomotopic.reverse_append p)).append_right
        q.reverse
  exact h1.trans h2

theorem ManiplexHomotopic.map {Y : EdgeColoredGraph.{w, x} n} (f : ColorHom X Y) {u v : X.V}
    {p q : X.toDartGraph.Path u v} (h : ManiplexHomotopic X p q) :
    ManiplexHomotopic Y (p.map f.toHom) (q.map f.toHom) := by
  induction h with
  | rel _ _ hm => cases hm with
    | elem he => exact (DartGraph.PathHomotopic.map f.toHom
        (Relation.EqvGen.rel _ _ he)).toManiplexHomotopic
    | @swap w z a i j hdist hij hji b =>
      simp only [DartGraph.Path.map_append, DartGraph.Path.map_cons]
      have hs : Y.adj (Y.adj (f.mapV w) j) i = f.mapV z := by rw [← f.map_adj, ← f.map_adj, hji]
      have ht : Y.adj (Y.adj (f.mapV w) i) j = f.mapV z := by rw [← f.map_adj, ← f.map_adj, hij]
      rw [path_cons_two_congr (a.map f.toHom) (f.map_dartAt w i) (f.map_adj w i)
          ((f.map_dartAt (X.adj w i) j).trans (by rw [f.map_adj])) _ _ _ _
          (Y.src_dartAt _ _) (Y.tgt_dartAt _ _) (Y.src_dartAt _ _) (by rw [Y.tgt_dartAt, ht]),
        path_cons_two_congr (a.map f.toHom) (f.map_dartAt w j) (f.map_adj w j)
          ((f.map_dartAt (X.adj w j) i).trans (by rw [f.map_adj])) _ _ _ _
          (Y.src_dartAt _ _) (Y.tgt_dartAt _ _) (Y.src_dartAt _ _) (by rw [Y.tgt_dartAt, hs])]
      exact Relation.EqvGen.rel _ _
        (ManiplexMove.swap (a.map f.toHom) i j hdist ht hs (b.map f.toHom))
  | refl => exact ManiplexHomotopic.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

@[simp, grind =] theorem pathColors_cast {u v u' v' : X.V} (hu : u = u') (hv : v = v')
    (p : X.toDartGraph.Path u v) : pathColors X (p.cast hu hv) = pathColors X p := by
  subst hu; subst hv; rfl

@[simp, grind =] theorem pathColors_map {Y : EdgeColoredGraph.{w, x} n} (f : ColorHom X Y)
    {u v : X.V} (p : X.toDartGraph.Path u v) : pathColors Y (p.map f.toHom) = pathColors X p := by
  induction p with
  | nil => rfl
  | cons _ d _ _ ih => simp only [DartGraph.Path.map_cons, pathColors_cons, f.map_color, ih]

/-- Maniplex-homotopic paths induce the same element of `UniversalStringGroup n`. -/
theorem pathWord_eq_of_maniplexHomotopic {u v : X.V} {p q : X.toDartGraph.Path u v}
    (h : ManiplexHomotopic X p q) : pathWord X p = pathWord X q := by
  induction h with
  | rel _ _ hm => cases hm with
    | elem he => cases he with | remove a d hs ht b =>
      simp only [pathWord_append, pathWord_cons, X.color_inv_apply, ← mul_assoc,
        UniversalStringGroup.gen_mul_gen_self, one_mul]
    | swap a i j hdist hij hji b =>
      simp only [pathWord_append, pathWord_cons, X.color_dartAt]
      rw [← mul_assoc (UniversalStringGroup.gen i), UniversalStringGroup.gen_comm hdist, mul_assoc]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private inductive WordMove (n : ℕ) : List (Fin n) → List (Fin n) → Prop
  | cancel (a : List (Fin n)) (i : Fin n) (b : List (Fin n)) :
      WordMove n (a ++ [i, i] ++ b) (a ++ b)
  | swap (a : List (Fin n)) (i j : Fin n) (h : 1 < Nat.dist i.1 j.1) (b : List (Fin n)) :
      WordMove n (a ++ [i, j] ++ b) (a ++ [j, i] ++ b)

private abbrev wordSetoid (n : ℕ) : Setoid (List (Fin n)) where
  r := Relation.EqvGen (WordMove n)
  iseqv := Relation.EqvGen.is_equivalence (WordMove n)

private abbrev WordQuot (n : ℕ) : Type := Quotient (wordSetoid n)

private lemma wordEq_ctx {n : ℕ} (a b : List (Fin n)) {xs ys : List (Fin n)}
    (h : Relation.EqvGen (WordMove n) xs ys) :
    Relation.EqvGen (WordMove n) (a ++ xs ++ b) (a ++ ys ++ b) := by
  induction h with
  | rel _ _ hm =>
    cases hm with
    | cancel p i q =>
      have r := Relation.EqvGen.rel _ _ (WordMove.cancel (a ++ p) i (q ++ b))
      simpa only [List.append_assoc] using r
    | swap p i j hdist q =>
      have r := Relation.EqvGen.rel _ _ (WordMove.swap (a ++ p) i j hdist (q ++ b))
      simpa only [List.append_assoc] using r
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

private lemma wordEq_append_reverse (n : ℕ) (xs : List (Fin n)) :
    Relation.EqvGen (WordMove n) (xs ++ xs.reverse) [] := by
  induction xs with
  | nil => exact Relation.EqvGen.refl []
  | cons i xs ih =>
    simpa only [List.reverse_cons, List.cons_append, List.nil_append, List.append_assoc] using
      Relation.EqvGen.trans _ _ _ (wordEq_ctx [i] [i] ih)
        (Relation.EqvGen.rel _ _ (WordMove.cancel [] i []))

private lemma wordEq_reverse {n : ℕ} {xs ys : List (Fin n)}
    (h : Relation.EqvGen (WordMove n) xs ys) :
    Relation.EqvGen (WordMove n) xs.reverse ys.reverse := by
  induction h with
  | rel _ _ hm =>
    cases hm with
    | cancel a i b =>
      have r := Relation.EqvGen.rel _ _ (WordMove.cancel b.reverse i a.reverse)
      simpa only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append, List.append_assoc] using r
    | swap a i j hdist b =>
      have r := Relation.EqvGen.rel _ _
        (WordMove.swap b.reverse j i (by rwa [Nat.dist_comm]) a.reverse)
      simpa only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append, List.append_assoc] using r
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

private lemma wordQuot_sound {n : ℕ} {xs ys : List (Fin n)}
    (h : Relation.EqvGen (WordMove n) xs ys) :
    Quotient.mk (wordSetoid n) xs = Quotient.mk (wordSetoid n) ys := Quotient.sound h

private instance instGroupWordQuot (n : ℕ) : Group (WordQuot n) where
  one := Quotient.mk (wordSetoid n) []
  mul := Quotient.lift₂ (fun xs ys ↦ Quotient.mk (wordSetoid n) (xs ++ ys))
    fun xs₁ xs₂ ys₁ ys₂ h₁ h₂ ↦ wordQuot_sound (Relation.EqvGen.trans _ _ _
      (by simpa only [List.nil_append] using wordEq_ctx [] xs₂ h₁)
      (by simpa only [List.append_nil] using wordEq_ctx ys₁ [] h₂))
  inv := Quotient.lift (fun xs ↦ Quotient.mk (wordSetoid n) xs.reverse)
    fun _ _ h ↦ wordQuot_sound (wordEq_reverse h)
  mul_assoc a b c := by
    induction a using Quotient.ind with | _ xs =>
    induction b using Quotient.ind with | _ ys =>
    induction c using Quotient.ind with | _ zs =>
    exact wordQuot_sound (by rw [List.append_assoc]; exact Relation.EqvGen.refl _)
  one_mul a := by induction a using Quotient.ind with | _ xs => rfl
  mul_one a := by
    induction a using Quotient.ind with | _ xs =>
    exact wordQuot_sound (by rw [List.append_nil]; exact Relation.EqvGen.refl _)
  inv_mul_cancel a := by
    induction a using Quotient.ind with | _ xs =>
    exact wordQuot_sound (by
      simpa only [List.reverse_reverse] using wordEq_append_reverse n xs.reverse)

private def wordQuotLift (n : ℕ) : UniversalStringGroup n →* WordQuot n :=
  (UniversalStringGroup.coxeterSystem n).lift
    ⟨fun i ↦ Quotient.mk (wordSetoid n) [i], fun i j ↦ by
      rw [stringCoxeterMatrix_apply]; split_ifs with hij hdist
      · subst hij; rw [pow_one]
        exact wordQuot_sound (Relation.EqvGen.rel _ _ (WordMove.cancel [] i []))
      · rw [pow_zero]
      · have hgt : 1 < Nat.dist i.1 j.1 :=
          Nat.lt_of_le_of_ne (Nat.dist_pos_of_ne (Fin.val_ne_of_ne hij)) (Ne.symm hdist)
        change (Quotient.mk (wordSetoid n) [i] * Quotient.mk (wordSetoid n) [j]) ^ 2 =
          Quotient.mk (wordSetoid n) []
        rw [pow_two]; exact wordQuot_sound (Relation.EqvGen.trans _ _ _
          (Relation.EqvGen.rel _ _ (WordMove.swap [i] j i (by rwa [Nat.dist_comm]) [j]))
          (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (WordMove.cancel [] i [j, j]))
            (Relation.EqvGen.rel _ _ (WordMove.cancel [] j []))))⟩

private lemma wordQuotLift_wordProd (n : ℕ) (ω : List (Fin n)) :
    wordQuotLift n ((UniversalStringGroup.coxeterSystem n).wordProd ω) =
      Quotient.mk (wordSetoid n) ω := by
  induction ω with
  | nil => rw [CoxeterSystem.wordProd_nil, map_one]; rfl
  | cons i ω ih =>
    rw [CoxeterSystem.wordProd_cons, map_mul, ih]
    have hi : wordQuotLift n ((UniversalStringGroup.coxeterSystem n).simple i) =
        Quotient.mk (wordSetoid n) [i] :=
      (UniversalStringGroup.coxeterSystem n).lift_apply_simple _ i
    rw [hi]; rfl

private noncomputable def walkRevEnd (X : EdgeColoredGraph.{u, v} n) (u : X.V) :
    List (Fin n) → X.V
  | [] => u | i :: cs => X.adj (walkRevEnd X u cs) i

private noncomputable def walkRevPath (X : EdgeColoredGraph.{u, v} n) (u : X.V) :
    (cs : List (Fin n)) → X.toDartGraph.Path u (walkRevEnd X u cs)
  | [] => .nil
  | i :: cs => (walkRevPath X u cs).cons (X.dartAt _ i) (X.src_dartAt _ i) (X.tgt_dartAt _ i)

private def SamePathHom (X : EdgeColoredGraph.{u, v} n) {u v₁ v₂ : X.V}
    (p₁ : X.toDartGraph.Path u v₁) (p₂ : X.toDartGraph.Path u v₂) : Prop :=
  ∃ h : v₁ = v₂, ManiplexHomotopic X (p₁.cast rfl h) p₂

private lemma samePathHom_symm {u v₁ v₂ : X.V} {p₁ : X.toDartGraph.Path u v₁}
    {p₂ : X.toDartGraph.Path u v₂} (h : SamePathHom X p₁ p₂) : SamePathHom X p₂ p₁ := by
  obtain ⟨hv, hm⟩ := h; subst hv; exact ⟨rfl, hm.symm⟩

private lemma samePathHom_trans {u v₁ v₂ v₃ : X.V} {p₁ : X.toDartGraph.Path u v₁}
    {p₂ : X.toDartGraph.Path u v₂} {p₃ : X.toDartGraph.Path u v₃}
    (h₁ : SamePathHom X p₁ p₂) (h₂ : SamePathHom X p₂ p₃) : SamePathHom X p₁ p₃ := by
  obtain ⟨hv₁, hm₁⟩ := h₁; obtain ⟨hv₂, hm₂⟩ := h₂; subst hv₁; subst hv₂; exact ⟨rfl, hm₁.trans hm₂⟩

private lemma walkRevPath_congr (u : X.V) {cs₁ cs₂ : List (Fin n)} (h : cs₁ = cs₂) :
    SamePathHom X (walkRevPath X u cs₁) (walkRevPath X u cs₂) := by
  subst h; exact ⟨rfl, ManiplexHomotopic.refl _⟩

private lemma cast_rfl_cons {u v w w' : X.V} (p : X.toDartGraph.Path u v) (d : X.D)
    (hs : X.src d = v) (ht : X.tgt d = w) (hw : w = w') :
    (p.cons d hs ht).cast rfl hw = p.cons d hs (ht.trans hw) := by subst hw; rfl

private lemma samePathHom_cons_dartAt {u v₁ v₂ : X.V} {p₁ : X.toDartGraph.Path u v₁}
    {p₂ : X.toDartGraph.Path u v₂} (hp : SamePathHom X p₁ p₂) (c : Fin n) :
    SamePathHom X (p₁.cons (X.dartAt v₁ c) (X.src_dartAt v₁ c) (X.tgt_dartAt v₁ c))
      (p₂.cons (X.dartAt v₂ c) (X.src_dartAt v₂ c) (X.tgt_dartAt v₂ c)) := by
  obtain ⟨hv, hm⟩ := hp; subst hv
  exact ⟨rfl, hm.cons (X.dartAt v₁ c) (X.src_dartAt v₁ c) (X.tgt_dartAt v₁ c)⟩

private lemma samePathHom_of_path_rev (u : X.V) {v : X.V} (p : X.toDartGraph.Path u v) :
    SamePathHom X p (walkRevPath X u (pathColors X p).reverse) := by
  induction p with
  | nil => exact ⟨rfl, ManiplexHomotopic.refl .nil⟩
  | @cons v w p d hsrc htgt ih =>
    obtain ⟨hv, hm⟩ := ih
    have hw : w = walkRevEnd X u (X.color d :: (pathColors X p).reverse) := by
      change w = X.adj (walkRevEnd X u (pathColors X p).reverse) (X.color d)
      rw [← htgt, ← X.adj_src_color d]; exact congrArg (fun x ↦ X.adj x (X.color d)) (hsrc.trans hv)
    have hpc : ∀ {v'} (hv' : v = v') {d'} (_hd' : d = d') (hs' : X.src d' = v')
        (ht' : X.tgt d' = walkRevEnd X u (X.color d :: (pathColors X p).reverse)),
        p.cons d hsrc (htgt.trans hw) = (p.cast rfl hv').cons d' hs' ht' := by
      intro _ hv' _ hd' _ _; subst hv'; subst hd'; rfl
    have hd := (X.dartAt_eq_of_src_color (hsrc.trans hv) rfl).symm
    refine samePathHom_trans ⟨hw, ?_⟩ (walkRevPath_congr u (by simp))
    rw [cast_rfl_cons, hpc hv hd (X.src_dartAt _ _) (X.tgt_dartAt _ _)]
    exact hm.cons _ (X.src_dartAt _ _) (X.tgt_dartAt _ _)

private lemma samePathHom_walkRevPath_wordMove [IsPremaniplex X] (u : X.V)
    {cs₁ cs₂ : List (Fin n)} (hm : WordMove n cs₁ cs₂) :
    SamePathHom X (walkRevPath X u cs₁) (walkRevPath X u cs₂) := by
  cases hm with
  | cancel a i b =>
    refine samePathHom_trans
      (walkRevPath_congr u (show a ++ [i, i] ++ b = a ++ i :: i :: b by simp)) ?_
    induction a with
    | nil =>
      let w := walkRevEnd X u b; have hw : X.adj (X.adj w i) i = w := X.adj_adj w i
      refine ⟨hw, ?_⟩
      change ManiplexHomotopic X (DartGraph.Path.cast rfl hw (((walkRevPath X u b).cons
        (X.dartAt w i) (X.src_dartAt w i) (X.tgt_dartAt w i)).cons
        (X.dartAt (X.adj w i) i) (X.src_dartAt _ i) (X.tgt_dartAt _ i))) (walkRevPath X u b)
      rw [cast_rfl_cons]
      simpa only [X.inv_dartAt] using ManiplexHomotopic.backtrack (walkRevPath X u b)
        (X.dartAt w i) (X.src_dartAt w i) (X.tgt_dartAt w i)
    | cons k a ih => exact samePathHom_cons_dartAt ih k
  | swap a i j hdist b =>
    refine samePathHom_trans
      (walkRevPath_congr u (show a ++ [i, j] ++ b = a ++ i :: j :: b by simp))
      (samePathHom_trans ?_
        (walkRevPath_congr u (show a ++ j :: i :: b = a ++ [j, i] ++ b by simp)))
    induction a with
    | nil =>
      let w := walkRevEnd X u b; have hdist' : 1 < Nat.dist j.1 i.1 := by rwa [Nat.dist_comm]
      have hw : X.adj (X.adj w j) i = X.adj (X.adj w i) j := IsPremaniplex.comm_nonadj j i hdist' w
      refine ⟨hw, ?_⟩
      change ManiplexHomotopic X (DartGraph.Path.cast rfl hw (((walkRevPath X u b).cons
        (X.dartAt w j) (X.src_dartAt w j) (X.tgt_dartAt w j)).cons
        (X.dartAt (X.adj w j) i) (X.src_dartAt _ i) (X.tgt_dartAt _ i)))
        (((walkRevPath X u b).cons (X.dartAt w i) (X.src_dartAt w i) (X.tgt_dartAt w i)).cons
          (X.dartAt (X.adj w i) j) (X.src_dartAt _ j) (X.tgt_dartAt _ j))
      rw [cast_rfl_cons]
      have hsw := ManiplexHomotopic.swap_darts (walkRevPath X u b) (X.src_dartAt w j)
        (X.tgt_dartAt w j) (X.src_dartAt _ i) ((X.tgt_dartAt _ i).trans hw)
        (by simpa using hdist') (by simp [w, hw.symm]) .nil
      have hr : ((((walkRevPath X u b).cons (X.dartAt w (X.color (X.dartAt (X.adj w j) i)))
            (X.src_dartAt w _) (X.tgt_dartAt w _)).cons
          (X.dartAt (X.adj w (X.color (X.dartAt (X.adj w j) i))) (X.color (X.dartAt w j)))
            (X.src_dartAt _ _) (by rw [X.tgt_dartAt]; simp [w, hw.symm])).append .nil) =
          ((walkRevPath X u b).cons (X.dartAt w i) (X.src_dartAt w i) (X.tgt_dartAt w i)).cons
            (X.dartAt (X.adj w i) j) (X.src_dartAt _ j) (X.tgt_dartAt _ j) := by
        rw [DartGraph.Path.append_nil]
        exact path_cons_two_congr (walkRevPath X u b) (by rw [X.color_dartAt])
          (by rw [X.color_dartAt]) (by rw [X.color_dartAt]; simp only [X.color_dartAt])
          _ _ _ _ _ _ _ _
      exact hr ▸ hsw
    | cons k a ih => exact samePathHom_cons_dartAt ih k

private lemma samePathHom_walkRevPath_wordEq [IsPremaniplex X] (u : X.V)
    {cs₁ cs₂ : List (Fin n)} (h : Relation.EqvGen (WordMove n) cs₁ cs₂) :
    SamePathHom X (walkRevPath X u cs₁) (walkRevPath X u cs₂) := by
  induction h with
  | rel _ _ hm => exact samePathHom_walkRevPath_wordMove u hm
  | refl => exact ⟨rfl, ManiplexHomotopic.refl _⟩
  | symm _ _ _ ih => exact samePathHom_symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact samePathHom_trans ih₁ ih₂

/-- **Word property for maniplex homotopy**: in an `n`-premaniplex, two paths with the same
endpoints are maniplex-homotopic iff they determine the same element of `UniversalStringGroup n`. -/
theorem maniplexHomotopic_iff_pathWord_eq [IsPremaniplex X] {u v : X.V}
    (p q : X.toDartGraph.Path u v) : ManiplexHomotopic X p q ↔ pathWord X p = pathWord X q := by
  refine ⟨pathWord_eq_of_maniplexHomotopic, fun h ↦ ?_⟩
  rw [pathWord_eq_wordProd, pathWord_eq_wordProd] at h
  have hq := congrArg (wordQuotLift n) h
  rw [wordQuotLift_wordProd, wordQuotLift_wordProd] at hq
  obtain ⟨_, hm⟩ := samePathHom_trans (samePathHom_of_path_rev u p)
    (samePathHom_trans (samePathHom_walkRevPath_wordEq u (Quotient.exact (s := wordSetoid n) hq))
      (samePathHom_symm (samePathHom_of_path_rev u q)))
  simpa only [DartGraph.Path.cast_rfl] using hm
end

section

/-- Setoid of paths from `u` to `v` under maniplex homotopy. -/
@[expose] def maniplexHomotopicSetoid {n : ℕ} (X : EdgeColoredGraph.{u, v} n) (u v : X.V) :
    Setoid (X.toDartGraph.Path u v) where
  r := ManiplexHomotopic X
  iseqv := ⟨ManiplexHomotopic.refl, ManiplexHomotopic.symm, ManiplexHomotopic.trans⟩

/-- Maniplex fundamental groupoid `Π_M(X)`: morphisms `u → v` are maniplex-homotopy classes of
paths `u → v`. -/
@[expose] def ManiplexFundGroupoid {n : ℕ} (X : EdgeColoredGraph.{u, v} n) (u v : X.V) :
    Type (max u v) := Quotient (maniplexHomotopicSetoid X u v)

namespace ManiplexFundGroupoid
variable {n : ℕ} {X : EdgeColoredGraph.{u, v} n}

/-- Equivalence class of a dart path in `ManiplexFundGroupoid X u v`. -/
@[expose] def mk {u v : X.V} (p : X.toDartGraph.Path u v) : ManiplexFundGroupoid X u v :=
  Quotient.mk (maniplexHomotopicSetoid X u v) p

@[elab_as_elim] theorem ind {u v : X.V} {P : ManiplexFundGroupoid X u v → Prop}
    (h : ∀ p : X.toDartGraph.Path u v, P (mk p)) (w : ManiplexFundGroupoid X u v) : P w :=
  Quotient.ind h w

theorem mk_eq_mk_iff {u v : X.V} (p q : X.toDartGraph.Path u v) :
    mk p = mk q ↔ ManiplexHomotopic X p q := Quotient.eq (r := maniplexHomotopicSetoid X u v)

/-- Identity morphism at vertex `u` in `ManiplexFundGroupoid X`. -/
@[expose] def id (u : X.V) : ManiplexFundGroupoid X u u := mk .nil

/-- Composition of morphisms `u → v` and `v → w` in `ManiplexFundGroupoid X`. -/
@[expose] def comp {u v w : X.V} :
    ManiplexFundGroupoid X u v → ManiplexFundGroupoid X v w → ManiplexFundGroupoid X u w :=
  Quotient.lift₂ (fun p q ↦ mk (p.append q)) fun _ _ _ _ hp hq ↦ Quotient.sound (hp.append hq)

@[simp, grind =] theorem mk_append {u v w : X.V} (p : X.toDartGraph.Path u v)
    (q : X.toDartGraph.Path v w) : mk (p.append q) = comp (mk p) (mk q) := rfl

/-- Inverse morphism `v → u` in `ManiplexFundGroupoid X`. -/
@[expose] def inv {u v : X.V} : ManiplexFundGroupoid X u v → ManiplexFundGroupoid X v u :=
  Quotient.lift (fun p ↦ mk p.reverse) fun _ _ h ↦ Quotient.sound h.reverse

@[simp, grind =] theorem mk_reverse {u v : X.V} (p : X.toDartGraph.Path u v) :
    mk p.reverse = inv (mk p) := rfl

theorem comp_assoc {u v w z : X.V} (a : ManiplexFundGroupoid X u v)
    (b : ManiplexFundGroupoid X v w) (c : ManiplexFundGroupoid X w z) :
    comp (comp a b) c = comp a (comp b c) := by
  induction a using ManiplexFundGroupoid.ind with | h p =>
  induction b using ManiplexFundGroupoid.ind with | h q =>
  induction c using ManiplexFundGroupoid.ind with | h r =>
  exact Quotient.sound (by rw [DartGraph.Path.append_assoc])

@[simp, grind =] theorem id_comp {u v : X.V} (a : ManiplexFundGroupoid X u v) :
    comp (id u) a = a := by
  induction a using ManiplexFundGroupoid.ind with | h p =>
  exact Quotient.sound (by rw [DartGraph.Path.nil_append])

@[simp, grind =] theorem comp_id {u v : X.V} (a : ManiplexFundGroupoid X u v) :
    comp a (id v) = a := by
  induction a using ManiplexFundGroupoid.ind with | h p =>
  exact Quotient.sound (by rw [DartGraph.Path.append_nil])

@[simp, grind =] theorem comp_inv {u v : X.V} (a : ManiplexFundGroupoid X u v) :
    comp a (inv a) = id u := by
  induction a using ManiplexFundGroupoid.ind with | h p => exact Quotient.sound (.append_reverse p)

@[simp, grind =] theorem inv_comp {u v : X.V} (a : ManiplexFundGroupoid X u v) :
    comp (inv a) a = id v := by
  induction a using ManiplexFundGroupoid.ind with | h p => exact Quotient.sound (.reverse_append p)

@[simp, grind =] theorem inv_inv {u v : X.V} (a : ManiplexFundGroupoid X u v) :
    inv (inv a) = a := by
  induction a using ManiplexFundGroupoid.ind with | h p =>
  exact Quotient.sound (by rw [DartGraph.Path.reverse_reverse])

/-- Functorial pushforward on `ManiplexFundGroupoid` induced by a `ColorHom`. -/
@[expose] def map {Y : EdgeColoredGraph.{w, x} n} (f : ColorHom X Y) {u v : X.V} :
    ManiplexFundGroupoid X u v → ManiplexFundGroupoid Y (f.mapV u) (f.mapV v) :=
  Quotient.lift (fun p ↦ mk (p.map f.toHom)) fun _ _ h ↦ Quotient.sound (h.map f)

@[simp, grind =] theorem map_mk {Y : EdgeColoredGraph.{w, x} n} (f : ColorHom X Y)
    {u v : X.V} (p : X.toDartGraph.Path u v) : map f (mk p) = mk (p.map f.toHom) := rfl

@[simp, grind =] theorem map_comp {Y : EdgeColoredGraph.{w, x} n} (f : ColorHom X Y)
    {u v w : X.V} (a : ManiplexFundGroupoid X u v) (b : ManiplexFundGroupoid X v w) :
    map f (comp a b) = comp (map f a) (map f b) := by
  induction a using ManiplexFundGroupoid.ind with | h p =>
  induction b using ManiplexFundGroupoid.ind with | h q =>
  rw [← mk_append, map_mk, DartGraph.Path.map_append, mk_append, map_mk, map_mk]
end ManiplexFundGroupoid

/-- Maniplex fundamental group at vertex `u : X.V`. -/
abbrev ManiplexFundGroup {n : ℕ} (X : EdgeColoredGraph.{u, v} n) (u : X.V) : Type (max u v) :=
  ManiplexFundGroupoid X u u

namespace ManiplexFundGroup
variable {n : ℕ} {X : EdgeColoredGraph.{u, v} n}

instance instGroup (u : X.V) : Group (ManiplexFundGroup X u) where
  mul := ManiplexFundGroupoid.comp; one := ManiplexFundGroupoid.id u
  inv := ManiplexFundGroupoid.inv; mul_assoc := ManiplexFundGroupoid.comp_assoc
  one_mul := ManiplexFundGroupoid.id_comp; mul_one := ManiplexFundGroupoid.comp_id
  inv_mul_cancel := ManiplexFundGroupoid.inv_comp

/-- Conjugation isomorphism `ManiplexFundGroup X v ≃* ManiplexFundGroup X u` along `W`. -/
@[expose] def conjMulEquiv {u v : X.V} (W : ManiplexFundGroupoid X u v) :
    ManiplexFundGroup X v ≃* ManiplexFundGroup X u where
  toFun γ := ManiplexFundGroupoid.comp W (ManiplexFundGroupoid.comp γ (ManiplexFundGroupoid.inv W))
  invFun δ := ManiplexFundGroupoid.comp (ManiplexFundGroupoid.inv W) (ManiplexFundGroupoid.comp δ W)
  left_inv γ := by dsimp only; rw [ManiplexFundGroupoid.comp_assoc W,
    ← ManiplexFundGroupoid.comp_assoc W.inv W, ManiplexFundGroupoid.inv_comp,
    ManiplexFundGroupoid.id_comp, ManiplexFundGroupoid.comp_assoc, ManiplexFundGroupoid.inv_comp,
    ManiplexFundGroupoid.comp_id]
  right_inv δ := by dsimp only; rw [ManiplexFundGroupoid.comp_assoc W.inv,
    ← ManiplexFundGroupoid.comp_assoc W W.inv, ManiplexFundGroupoid.comp_inv,
    ManiplexFundGroupoid.id_comp, ManiplexFundGroupoid.comp_assoc, ManiplexFundGroupoid.comp_inv,
    ManiplexFundGroupoid.comp_id]
  map_mul' γ₁ γ₂ := by
    change ManiplexFundGroupoid.comp W
        (ManiplexFundGroupoid.comp (ManiplexFundGroupoid.comp γ₁ γ₂) W.inv) =
      ManiplexFundGroupoid.comp (ManiplexFundGroupoid.comp W (ManiplexFundGroupoid.comp γ₁ W.inv))
        (ManiplexFundGroupoid.comp W (ManiplexFundGroupoid.comp γ₂ W.inv))
    rw [ManiplexFundGroupoid.comp_assoc W,
      ManiplexFundGroupoid.comp_assoc γ₁ W.inv (W.comp (ManiplexFundGroupoid.comp γ₂ W.inv)),
      ← ManiplexFundGroupoid.comp_assoc W.inv W, ManiplexFundGroupoid.inv_comp,
      ManiplexFundGroupoid.id_comp, ← ManiplexFundGroupoid.comp_assoc γ₁ γ₂ W.inv]

@[simp, grind =] theorem conjMulEquiv_apply {u v : X.V} (W : ManiplexFundGroupoid X u v)
    (γ : ManiplexFundGroup X v) : conjMulEquiv W γ =
      ManiplexFundGroupoid.comp W (ManiplexFundGroupoid.comp γ (ManiplexFundGroupoid.inv W)) := rfl

@[simp, grind =] theorem conjMulEquiv_symm_apply {u v : X.V} (W : ManiplexFundGroupoid X u v)
    (δ : ManiplexFundGroup X u) : (conjMulEquiv W).symm δ =
      ManiplexFundGroupoid.comp (ManiplexFundGroupoid.inv W) (ManiplexFundGroupoid.comp δ W) := rfl
end ManiplexFundGroup
end

section
variable {n : ℕ}

/-- A path `p` uses only colors from `I` (`HasColors X I p`) if every color appearing in
`pathColors X p` belongs to `I`. -/
@[expose] def HasColors (X : EdgeColoredGraph.{u, v} n) (I : Set (Fin n)) {u v : X.V}
    (p : X.toDartGraph.Path u v) : Prop := ∀ c ∈ pathColors X p, c ∈ I

theorem hasColors_def (X : EdgeColoredGraph.{u, v} n) (I : Set (Fin n)) {u v : X.V}
    (p : X.toDartGraph.Path u v) : HasColors X I p = ∀ c ∈ pathColors X p, c ∈ I := rfl

theorem hasColors_iff (X : EdgeColoredGraph.{u, v} n) (I : Set (Fin n)) {u v : X.V}
    (p : X.toDartGraph.Path u v) : HasColors X I p ↔ ∀ c ∈ pathColors X p, c ∈ I := Iff.rfl

section
variable {X : EdgeColoredGraph.{u, v} n} {I : Set (Fin n)}

@[simp] theorem hasColors_nil (u : X.V) :
    HasColors X I (.nil : X.toDartGraph.Path u u) := fun _ hc ↦ by simp at hc

@[simp, grind =] theorem hasColors_cons {u v w : X.V} (p : X.toDartGraph.Path u v) (d : X.D)
    (hsrc : X.src d = v) (htgt : X.tgt d = w) :
    HasColors X I (p.cons d hsrc htgt) ↔ HasColors X I p ∧ X.color d ∈ I := by
  simp only [hasColors_iff, pathColors_cons, List.mem_append, List.mem_singleton]
  exact ⟨fun h ↦ ⟨fun c hc ↦ h c (Or.inl hc), h _ (Or.inr rfl)⟩,
    fun ⟨hp, hd⟩ c hc ↦ hc.elim (hp c) (fun e ↦ e ▸ hd)⟩

@[simp, grind =] theorem hasColors_single (d : X.D) :
    HasColors X I (DartGraph.Path.single d) ↔ X.color d ∈ I := by
  change HasColors X I (DartGraph.Path.cons .nil d rfl rfl) ↔ _
  rw [hasColors_cons]; exact and_iff_right (hasColors_nil _)

@[simp, grind =] theorem hasColors_append {u v w : X.V} (p : X.toDartGraph.Path u v)
    (q : X.toDartGraph.Path v w) :
    HasColors X I (p.append q) ↔ HasColors X I p ∧ HasColors X I q := by
  simp only [hasColors_iff, pathColors_append, List.mem_append]
  exact ⟨fun h ↦ ⟨fun c hc ↦ h c (Or.inl hc), fun c hc ↦ h c (Or.inr hc)⟩,
    fun ⟨hp, hq⟩ c hc ↦ hc.elim (hp c) (hq c)⟩

@[simp, grind =] theorem hasColors_reverse {u v : X.V} (p : X.toDartGraph.Path u v) :
    HasColors X I p.reverse ↔ HasColors X I p := by
  simp only [hasColors_iff, pathColors_reverse, List.mem_reverse]

@[simp, grind =] theorem hasColors_cast {u v u' v' : X.V} (hu : u = u') (hv : v = v')
    (p : X.toDartGraph.Path u v) : HasColors X I (p.cast hu hv) ↔ HasColors X I p := by
  subst hu; subst hv; rfl

@[simp, grind =] theorem hasColors_map {Y : EdgeColoredGraph.{w, x} n} (f : ColorHom X Y)
    {u v : X.V} (p : X.toDartGraph.Path u v) :
    HasColors Y I (p.map f.toHom) ↔ HasColors X I p := by simp only [hasColors_iff, pathColors_map]

theorem HasColors.mono {J : Set (Fin n)} (hIJ : I ⊆ J) {u v : X.V}
    {p : X.toDartGraph.Path u v} (hp : HasColors X I p) : HasColors X J p :=
  fun c hc ↦ hIJ (hp c hc)

private lemma sectionOf_eq_of_hasColors {u v : X.V} (p : X.toDartGraph.Path u v)
    (hp : HasColors X I p) : sectionOf X I u = sectionOf X I v := by
  induction p with
  | nil => rfl
  | cons _ d hsrc htgt ih =>
    rw [hasColors_cons] at hp
    have hnext : sectionOf X I (X.src d) = sectionOf X I (X.tgt d) := by
      rw [← X.adj_src_color d]; exact (sectionOf_adj_of_mem X hp.2 _).symm
    rw [hsrc, htgt] at hnext; exact (ih hp.1).trans hnext

/-- There exists an `I`-colored path from `u` to `v` iff `u` and `v` lie in the same
`I`-section of `X`. -/
theorem hasColors_iff_section (X : EdgeColoredGraph.{u, v} n) (I : Set (Fin n)) (u v : X.V) :
    Nonempty { p : X.toDartGraph.Path u v // HasColors X I p } ↔
      sectionOf X I u = sectionOf X I v := by
  refine ⟨fun ⟨⟨p, hp⟩⟩ ↦ sectionOf_eq_of_hasColors p hp, fun hsec ↦ ?_⟩
  obtain ⟨g, hg, hgu⟩ := (sectionOf_eq_iff X).mp hsec
  have hreach : ∀ {g' : Equiv.Perm X.V}, g' ∈ sectionGroup X I → ∀ a : X.V,
      Nonempty { p : X.toDartGraph.Path a (g' a) // HasColors X I p } := by
    intro g' hg'; induction hg' using Subgroup.closure_induction with
    | mem _ h =>
      intro a; rcases h with ⟨c, hc, rfl⟩
      refine ⟨⟨(DartGraph.Path.single (X.dartAt a c)).cast (X.src_dartAt a c)
        ((X.tgt_dartAt a c).trans (X.adjPerm_apply c a).symm), ?_⟩⟩
      rw [hasColors_cast, hasColors_single]; simpa using hc
    | one => intro a; exact ⟨⟨.nil, hasColors_nil a⟩⟩
    | mul x y _ _ ihx ihy =>
      intro a; obtain ⟨⟨py, hpy⟩⟩ := ihy a; obtain ⟨⟨px, hpx⟩⟩ := ihx (y a)
      exact ⟨⟨py.append px, (hasColors_append py px).mpr ⟨hpy, hpx⟩⟩⟩
    | inv x _ ih =>
      intro a; obtain ⟨⟨p, hp⟩⟩ := ih (x⁻¹ a)
      exact ⟨⟨p.reverse.cast (by rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply])
        rfl, by simpa using hp⟩⟩
  obtain ⟨⟨p, hp⟩⟩ := hreach (Subgroup.inv_mem _ hg) u
  have hgu' : g⁻¹ u = v := by rw [← hgu, ← Equiv.Perm.mul_apply, inv_mul_cancel]; rfl
  exact ⟨⟨p.cast rfl hgu', by simpa using hp⟩⟩
end

/-- The subset `ManiplexFundGroupoidIn X I u v` of `ManiplexFundGroupoid X u v` consisting of
homotopy classes represented by paths using only colors in `I`. -/
@[expose] def ManiplexFundGroupoidIn (X : EdgeColoredGraph.{u, v} n) (I : Set (Fin n))
    (u v : X.V) : Set (ManiplexFundGroupoid X u v) :=
  { w | ∃ p : X.toDartGraph.Path u v, HasColors X I p ∧ ManiplexFundGroupoid.mk p = w }

@[grind =] theorem mem_maniplexFundGroupoidIn (X : EdgeColoredGraph.{u, v} n)
    (I : Set (Fin n)) {u v : X.V} (w : ManiplexFundGroupoid X u v) :
    w ∈ ManiplexFundGroupoidIn X I u v ↔
      ∃ p : X.toDartGraph.Path u v, HasColors X I p ∧ ManiplexFundGroupoid.mk p = w := Iff.rfl

theorem nonempty_maniplexFundGroupoidIn_iff_section (X : EdgeColoredGraph.{u, v} n)
    (I : Set (Fin n)) (u v : X.V) :
    (ManiplexFundGroupoidIn X I u v).Nonempty ↔ sectionOf X I u = sectionOf X I v := by
  rw [← hasColors_iff_section]
  exact ⟨fun ⟨_, p, hp, _⟩ ↦ ⟨⟨p, hp⟩⟩, fun ⟨⟨p, hp⟩⟩ ↦ ⟨ManiplexFundGroupoid.mk p, p, hp, rfl⟩⟩

theorem id_mem_maniplexFundGroupoidIn (X : EdgeColoredGraph.{u, v} n) (I : Set (Fin n))
    (u : X.V) : ManiplexFundGroupoid.id u ∈ ManiplexFundGroupoidIn X I u u :=
  ⟨.nil, hasColors_nil u, rfl⟩

theorem comp_mem_maniplexFundGroupoidIn {X : EdgeColoredGraph.{u, v} n} {I : Set (Fin n)}
    {u v w : X.V} {a : ManiplexFundGroupoid X u v} {b : ManiplexFundGroupoid X v w}
    (ha : a ∈ ManiplexFundGroupoidIn X I u v) (hb : b ∈ ManiplexFundGroupoidIn X I v w) :
    ManiplexFundGroupoid.comp a b ∈ ManiplexFundGroupoidIn X I u w := by
  obtain ⟨p, hp, rfl⟩ := ha; obtain ⟨q, hq, rfl⟩ := hb
  exact ⟨p.append q, (hasColors_append p q).mpr ⟨hp, hq⟩, rfl⟩

theorem inv_mem_maniplexFundGroupoidIn {X : EdgeColoredGraph.{u, v} n} {I : Set (Fin n)}
    {u v : X.V} {a : ManiplexFundGroupoid X u v} (ha : a ∈ ManiplexFundGroupoidIn X I u v) :
    ManiplexFundGroupoid.inv a ∈ ManiplexFundGroupoidIn X I v u := by
  obtain ⟨p, hp, rfl⟩ := ha; exact ⟨p.reverse, (hasColors_reverse p).mpr hp, rfl⟩

private lemma append_cons_assoc {X : EdgeColoredGraph.{u, v} n} {u v w z : X.V}
    (p : X.toDartGraph.Path u v) (d : X.D) (hs : X.src d = v) (ht : X.tgt d = w)
    (q : X.toDartGraph.Path w z) :
    (p.cons d hs ht).append q = p.append ((DartGraph.Path.cons .nil d hs ht).append q) := by
  induction q with | nil => rfl | cons _ _ _ _ ih => simp only [DartGraph.Path.append_cons, ih]

private lemma move_dart_left_of_hasColors {X : EdgeColoredGraph.{u, v} n} [IsPremaniplex X]
    {I J : Set (Fin n)} (hsep : ∀ i ∈ I, ∀ j ∈ J, 1 < Nat.dist i.1 j.1) {w z t : X.V}
    (p₂ : X.toDartGraph.Path w z) (hp₂ : HasColors X J p₂) (d : X.D) (hsrc : X.src d = z)
    (htgt : X.tgt d = t) (hc : X.color d ∈ I) :
    ∃ (w' : X.V) (d' : X.D) (hs' : X.src d' = w) (ht' : X.tgt d' = w')
      (p₂' : X.toDartGraph.Path w' t), HasColors X J p₂' ∧ X.color d' ∈ I ∧
        ManiplexHomotopic X (p₂.cons d hsrc htgt)
          ((DartGraph.Path.cons .nil d' hs' ht').append p₂') := by
  induction p₂ generalizing t d with
  | nil => exact ⟨t, d, hsrc, htgt, .nil, hasColors_nil t, hc, ManiplexHomotopic.refl _⟩
  | @cons y z q e hse hte ih =>
    rw [hasColors_cons] at hp₂
    have hdist : 1 < Nat.dist (X.color e).1 (X.color d).1 := by
      rw [Nat.dist_comm]; exact hsep _ hc _ hp₂.2
    have hji : X.adj (X.adj y (X.color d)) (X.color e) = t := by
      rw [← IsPremaniplex.comm_nonadj _ _ hdist y, ← hse, X.adj_src_color e, hte, ← hsrc,
        X.adj_src_color d, htgt]
    have hswap : ManiplexHomotopic X ((q.cons e hse hte).cons d hsrc htgt)
        ((q.cons (X.dartAt y (X.color d)) (X.src_dartAt y _) (X.tgt_dartAt y _)).cons
          (X.dartAt (X.adj y (X.color d)) (X.color e)) (X.src_dartAt _ _)
          (by rw [X.tgt_dartAt, hji])) := by
      simpa only [DartGraph.Path.append_nil] using
        ManiplexHomotopic.swap_darts q hse hte hsrc htgt hdist hji .nil
    obtain ⟨w', d', hs', ht', q', hq', hc', ihq⟩ :=
      ih hp₂.1 (X.dartAt y (X.color d)) (X.src_dartAt y _) (X.tgt_dartAt y _) (by simpa using hc)
    refine ⟨w', d', hs', ht', q'.cons (X.dartAt (X.adj y (X.color d)) (X.color e))
      (X.src_dartAt _ _) (by rw [X.tgt_dartAt, hji]), ?_, hc', ?_⟩
    · rw [hasColors_cons]; exact ⟨hq', by simpa using hp₂.2⟩
    · exact hswap.trans (by rw [DartGraph.Path.append_cons]; exact ihq.cons _ _ _)

/-- **Color-union splitting lemma**: in an `n`-premaniplex, if every color in `I` is
non-consecutive to every color in `J`, then any path with colors in `I ∪ J` is
maniplex-homotopic to `p₁.append p₂` where `p₁` uses colors in `I` and `p₂` uses colors in `J`. -/
theorem exists_split_hasColors_of_union {X : EdgeColoredGraph.{u, v} n} [IsPremaniplex X]
    {I J : Set (Fin n)} (hsep : ∀ i ∈ I, ∀ j ∈ J, 1 < Nat.dist i.1 j.1) {u v : X.V}
    {p : X.toDartGraph.Path u v} (hp : HasColors X (I ∪ J) p) :
    ∃ (w : X.V) (p₁ : X.toDartGraph.Path u w) (p₂ : X.toDartGraph.Path w v),
      HasColors X I p₁ ∧ HasColors X J p₂ ∧ ManiplexHomotopic X p (p₁.append p₂) := by
  induction p with
  | nil => exact ⟨u, .nil, .nil, hasColors_nil u, hasColors_nil u, ManiplexHomotopic.refl _⟩
  | @cons v z p' d hsrc htgt ih =>
    rw [hasColors_cons] at hp; obtain ⟨w, p₁, p₂, hp₁, hp₂, ihp⟩ := ih hp.1
    rcases hp.2 with hcI | hcJ
    · obtain ⟨w', d', hs', ht', p₂', hp₂', hc', hmove⟩ :=
        move_dart_left_of_hasColors hsep p₂ hp₂ d hsrc htgt hcI
      refine ⟨w', p₁.cons d' hs' ht', p₂', (hasColors_cons p₁ d' hs' ht').mpr ⟨hp₁, hc'⟩,
        hp₂', (ihp.cons d hsrc htgt).trans ?_⟩
      rw [← DartGraph.Path.append_cons, append_cons_assoc]; exact hmove.append_left p₁
    · exact ⟨w, p₁, p₂.cons d hsrc htgt, hp₁, (hasColors_cons _ _ _ _).mpr ⟨hp₂, hcJ⟩,
        ihp.cons d hsrc htgt⟩
end
end

/-! ### 3. Voltage premaniplexes and derived edge-colored graphs -/

section

/-- Alternating four-step `(i, j, i, j)` closed path at vertex `v` in an `n`-premaniplex. -/
@[expose] noncomputable def fourCyclePath {n : ℕ} (X : EdgeColoredGraph.{u, v} n)
    [IsPremaniplex X] (i j : Fin n) (h : 1 < Nat.dist i.1 j.1) (v : X.V) :
    X.toDartGraph.Path v v :=
  (((DartGraph.Path.cons .nil (X.dartAt v i) (X.src_dartAt v i) (X.tgt_dartAt v i)).cons
      (X.dartAt (X.adj v i) j) (X.src_dartAt _ j) (X.tgt_dartAt _ j)).cons
    (X.dartAt (X.adj (X.adj v i) j) i) (X.src_dartAt _ i) (X.tgt_dartAt _ i)).cons
    (X.dartAt (X.adj (X.adj (X.adj v i) j) i) j) (X.src_dartAt _ j)
    (by rw [X.tgt_dartAt, IsPremaniplex.adj_four_cycle X h])

/-- A dart voltage assignment `ξ : X.D → G` on an `n`-premaniplex `X` is a *premaniplex
voltage* if every alternating `(i, j, i, j)` four-step cycle (`1 < Nat.dist i.1 j.1`) has
trivial voltage `1`. -/
@[expose] def IsPremaniplexVoltage {n : ℕ} (X : EdgeColoredGraph.{u, v} n) [IsPremaniplex X]
    {G : Type w} [Group G] (ξ : X.D → G) : Prop :=
  X.toDartGraph.IsDartVoltage ξ ∧
    ∀ (i j : Fin n) (h : 1 < Nat.dist i.1 j.1) (v : X.V),
      X.toDartGraph.pathVoltage ξ (fourCyclePath X i j h v) = 1

theorem isPremaniplexVoltage_def {n : ℕ} (X : EdgeColoredGraph.{u, v} n) [IsPremaniplex X]
    {G : Type w} [Group G] (ξ : X.D → G) :
    IsPremaniplexVoltage X ξ = (X.toDartGraph.IsDartVoltage ξ ∧
      ∀ (i j : Fin n) (h : 1 < Nat.dist i.1 j.1) (v : X.V),
        X.toDartGraph.pathVoltage ξ (fourCyclePath X i j h v) = 1) := rfl

theorem IsPremaniplexVoltage.isDartVoltage {n : ℕ} {X : EdgeColoredGraph.{u, v} n}
    [IsPremaniplex X] {G : Type w} [Group G] {ξ : X.D → G} (hξ : IsPremaniplexVoltage X ξ) :
    X.toDartGraph.IsDartVoltage ξ := hξ.1

/-- Equivalence between triviality of alternating `(i, j, i, j)` four-cycle voltages and the
`(i, j)`-swap voltage identity. -/
theorem isPremaniplexVoltage_iff_swap {n : ℕ} (X : EdgeColoredGraph.{u, v} n) [IsPremaniplex X]
    {G : Type w} [Group G] (ξ : X.D → G) :
    IsPremaniplexVoltage X ξ ↔ X.toDartGraph.IsDartVoltage ξ ∧
      ∀ (i j : Fin n), 1 < Nat.dist i.1 j.1 → ∀ v : X.V,
        ξ (X.dartAt (X.adj v i) j) * ξ (X.dartAt v i) =
          ξ (X.dartAt (X.adj v j) i) * ξ (X.dartAt v j) := by
  refine and_congr_right fun hξ ↦ forall₄_congr fun i j hij v ↦ ?_
  have hcomm : X.adj (X.adj v i) j = X.adj (X.adj v j) i := IsPremaniplex.comm_nonadj i j hij v
  have hd3 : X.dartAt (X.adj (X.adj v i) j) i = X.inv (X.dartAt (X.adj v j) i) := by
    rw [hcomm, X.inv_dartAt]
  have hd4 : X.dartAt (X.adj (X.adj (X.adj v i) j) i) j = X.inv (X.dartAt v j) := by
    rw [hcomm, X.adj_adj, X.inv_dartAt]
  simp only [fourCyclePath, DartGraph.pathVoltage_cons, DartGraph.pathVoltage_nil, mul_one,
    hd3, hd4, hξ _]
  rw [← mul_assoc (ξ (X.dartAt v j))⁻¹, ← mul_inv_rev, inv_mul_eq_one, eq_comm]

/-- On an `n`-premaniplex with a premaniplex voltage `ξ`, maniplex-homotopic paths have the
same voltage. -/
theorem pathVoltage_eq_of_maniplexHomotopic {n : ℕ} {X : EdgeColoredGraph.{u, v} n}
    [IsPremaniplex X] {G : Type w} [Group G] {ξ : X.D → G} (hξ : IsPremaniplexVoltage X ξ)
    {u v : X.V} {p q : X.toDartGraph.Path u v} (h : ManiplexHomotopic X p q) :
    X.toDartGraph.pathVoltage ξ p = X.toDartGraph.pathVoltage ξ q := by
  have hswap := (isPremaniplexVoltage_iff_swap X ξ).mp hξ |>.2
  induction h with
  | rel _ _ hm => cases hm with
    | elem he =>
      exact X.toDartGraph.pathVoltage_eq_of_pathHomotopic hξ.isDartVoltage
        (Relation.EqvGen.rel _ _ he)
    | swap a i j hdist hij hji b =>
      simp only [DartGraph.pathVoltage_append, DartGraph.pathVoltage_cons]
      rw [← mul_assoc (ξ _), hswap i j hdist _, mul_assoc (ξ _)]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

section
variable {n : ℕ} (X : EdgeColoredGraph.{u, v} n) [IsPremaniplex X] {G : Type w} [Group G]
  {ξ : X.D → G} (hξ : IsPremaniplexVoltage X ξ)

/-- Anti-multiplicative voltage map `Π_M(X)(u, v) → G` induced by a premaniplex voltage `ξ`. -/
@[expose] def maniplexFundGroupoidVoltage {u v : X.V} : ManiplexFundGroupoid X u v → G :=
  Quotient.lift (X.toDartGraph.pathVoltage ξ) fun _ _ h ↦ pathVoltage_eq_of_maniplexHomotopic hξ h

@[simp, grind =] theorem maniplexFundGroupoidVoltage_mk {u v : X.V} (p : X.toDartGraph.Path u v) :
    maniplexFundGroupoidVoltage X hξ (ManiplexFundGroupoid.mk p) =
      X.toDartGraph.pathVoltage ξ p := rfl

@[simp, grind =] theorem maniplexFundGroupoidVoltage_id (u : X.V) :
    maniplexFundGroupoidVoltage X hξ (ManiplexFundGroupoid.id u) = 1 := rfl

@[simp, grind =] theorem maniplexFundGroupoidVoltage_comp {u v w : X.V}
    (W₁ : ManiplexFundGroupoid X u v) (W₂ : ManiplexFundGroupoid X v w) :
    maniplexFundGroupoidVoltage X hξ (ManiplexFundGroupoid.comp W₁ W₂) =
      maniplexFundGroupoidVoltage X hξ W₂ * maniplexFundGroupoidVoltage X hξ W₁ := by
  induction W₁ using ManiplexFundGroupoid.ind with | h p =>
  induction W₂ using ManiplexFundGroupoid.ind with | h q =>
  rw [← ManiplexFundGroupoid.mk_append, maniplexFundGroupoidVoltage_mk,
    maniplexFundGroupoidVoltage_mk, maniplexFundGroupoidVoltage_mk, DartGraph.pathVoltage_append]

@[simp, grind =] theorem maniplexFundGroupoidVoltage_inv {u v : X.V}
    (W : ManiplexFundGroupoid X u v) :
    maniplexFundGroupoidVoltage X hξ (ManiplexFundGroupoid.inv W) =
      (maniplexFundGroupoidVoltage X hξ W)⁻¹ := by
  induction W using ManiplexFundGroupoid.ind with | h p =>
  rw [← ManiplexFundGroupoid.mk_reverse, maniplexFundGroupoidVoltage_mk,
    maniplexFundGroupoidVoltage_mk, DartGraph.pathVoltage_reverse _ hξ.isDartVoltage]
end

namespace EdgeColoredGraph
variable {n : ℕ} (X : EdgeColoredGraph.{u, v} n) {G : Type w} [Group G]

/-- The derived `n`-edge-colored graph on `X.toDartGraph.derivedGraph ξ hξ` obtained by
inheriting dart colors via `color (d, g) := X.color d`. -/
@[expose] def derivedEdgeColored (ξ : X.D → G) (hξ : X.toDartGraph.IsDartVoltage ξ) :
    EdgeColoredGraph.{max u w, max v w} n where
  toDartGraph := X.toDartGraph.derivedGraph ξ hξ
  color dg := X.color dg.1
  color_inv dg := by rcases dg with ⟨d, _g⟩; exact X.color_inv d
  existsUnique_dart_color vg i := by
    rcases vg with ⟨v, g⟩
    refine ⟨(X.dartAt v i, g), ⟨Prod.ext (X.src_dartAt v i) rfl, X.color_dartAt v i⟩,
      fun ⟨d, g'⟩ ⟨hs, hc⟩ ↦ ?_⟩
    have hdg := Prod.mk.inj hs; exact Prod.ext (X.dartAt_eq_of_src_color hdg.1 hc).symm hdg.2

theorem derivedEdgeColored_toDartGraph (ξ : X.D → G) (hξ : X.toDartGraph.IsDartVoltage ξ) :
    (X.derivedEdgeColored ξ hξ).toDartGraph = X.toDartGraph.derivedGraph ξ hξ := rfl

@[simp, grind =] theorem derivedEdgeColored_color (ξ : X.D → G)
    (hξ : X.toDartGraph.IsDartVoltage ξ) (dg : (X.derivedEdgeColored ξ hξ).D) :
    (X.derivedEdgeColored ξ hξ).color dg = X.color dg.1 := rfl

@[simp, grind =] theorem derivedEdgeColored_dartAt (ξ : X.D → G)
    (hξ : X.toDartGraph.IsDartVoltage ξ) (vg : (X.derivedEdgeColored ξ hξ).V) (i : Fin n) :
    (X.derivedEdgeColored ξ hξ).dartAt vg i = ((X.dartAt vg.1 i, vg.2) : X.D × G) :=
  (X.derivedEdgeColored ξ hξ).dartAt_eq_of_src_color
    (Prod.ext (X.src_dartAt vg.1 i) rfl) (X.color_dartAt vg.1 i)

@[simp, grind =] theorem derivedEdgeColored_adj (ξ : X.D → G)
    (hξ : X.toDartGraph.IsDartVoltage ξ) (vg : (X.derivedEdgeColored ξ hξ).V) (i : Fin n) :
    (X.derivedEdgeColored ξ hξ).adj vg i =
      ((X.adj vg.1 i, ξ (X.dartAt vg.1 i) * vg.2) : X.V × G) := by
  change (X.toDartGraph.derivedGraph ξ hξ).tgt ((X.derivedEdgeColored ξ hξ).dartAt vg i) = _
  rw [derivedEdgeColored_dartAt]; exact Prod.ext (X.tgt_dartAt vg.1 i) rfl

theorem derivedEdgeColored_adj_fst (ξ : X.D → G)
    (hξ : X.toDartGraph.IsDartVoltage ξ) (vg : (X.derivedEdgeColored ξ hξ).V) (i : Fin n) :
    ((X.derivedEdgeColored ξ hξ).adj vg i).1 = X.adj vg.1 i := by rw [derivedEdgeColored_adj]

theorem derivedEdgeColored_adj_snd (ξ : X.D → G)
    (hξ : X.toDartGraph.IsDartVoltage ξ) (vg : (X.derivedEdgeColored ξ hξ).V) (i : Fin n) :
    ((X.derivedEdgeColored ξ hξ).adj vg i).2 = ξ (X.dartAt vg.1 i) * vg.2 := by
  rw [derivedEdgeColored_adj]

/-- Canonical color-preserving projection from `X.derivedEdgeColored ξ hξ` to `X`. -/
@[expose] def derivedColorProj (ξ : X.D → G) (hξ : X.toDartGraph.IsDartVoltage ξ) :
    ColorHom (X.derivedEdgeColored ξ hξ) X where
  toHom := X.toDartGraph.derivedProj hξ; map_color _ := rfl

theorem derivedColorProj_toHom (ξ : X.D → G) (hξ : X.toDartGraph.IsDartVoltage ξ) :
    (X.derivedColorProj ξ hξ).toHom = X.toDartGraph.derivedProj hξ := rfl

@[simp, grind =] theorem derivedColorProj_mapV (ξ : X.D → G)
    (hξ : X.toDartGraph.IsDartVoltage ξ) (vg : (X.derivedEdgeColored ξ hξ).V) :
    (X.derivedColorProj ξ hξ).mapV vg = vg.1 := rfl

@[simp, grind =] theorem derivedColorProj_mapD (ξ : X.D → G)
    (hξ : X.toDartGraph.IsDartVoltage ξ) (dg : (X.derivedEdgeColored ξ hξ).D) :
    (X.derivedColorProj ξ hξ).mapD dg = dg.1 := rfl

/-- Right deck automorphism of `X.derivedEdgeColored ξ hξ` acting on the right by `α : G`. -/
@[expose] def deckColorAut {ξ : X.D → G} (hξ : X.toDartGraph.IsDartVoltage ξ) (α : G) :
    ColorAut (X.derivedEdgeColored ξ hξ) where
  toIso := X.toDartGraph.deckAut hξ α; map_color _ := rfl

/-- Right deck action group homomorphism `G →* ColorAut (X.derivedEdgeColored ξ hξ)`. -/
@[expose] def deckColorHom {ξ : X.D → G} (hξ : X.toDartGraph.IsDartVoltage ξ) :
    G →* ColorAut (X.derivedEdgeColored ξ hξ) where
  toFun := X.deckColorAut hξ
  map_one' := ColorIso.ext_equivV fun ⟨_, _⟩ ↦ Prod.ext rfl (mul_one _)
  map_mul' α β := ColorIso.ext_equivV fun ⟨_, _⟩ ↦ Prod.ext rfl (mul_assoc _ α β).symm

@[simp, grind =] theorem deckColorHom_actV {ξ : X.D → G} (hξ : X.toDartGraph.IsDartVoltage ξ)
    (α : G) (vg : (X.derivedEdgeColored ξ hξ).V) :
    (X.deckColorHom hξ α).actV vg = ((vg.1, vg.2 * α) : X.V × G) := rfl

@[simp, grind =] theorem deckColorHom_actD {ξ : X.D → G} (hξ : X.toDartGraph.IsDartVoltage ξ)
    (α : G) (dg : (X.derivedEdgeColored ξ hξ).D) :
    (X.deckColorHom hξ α).actD dg = ((dg.1, dg.2 * α) : X.D × G) := rfl

@[simp, grind =] theorem derivedColorProj_comp_deckColorHom {ξ : X.D → G}
    (hξ : X.toDartGraph.IsDartVoltage ξ) (α : G) :
    (X.derivedColorProj ξ hξ).comp (X.deckColorHom hξ α).toColorHom = X.derivedColorProj ξ hξ :=
  ColorHom.ext_mapV fun _ ↦ rfl

theorem deckColorHom_injective {ξ : X.D → G} (hξ : X.toDartGraph.IsDartVoltage ξ)
    [Nonempty X.V] : Function.Injective (X.deckColorHom hξ) := by
  intro α β h; obtain ⟨v₀⟩ := ‹Nonempty X.V›
  let vg : (X.derivedEdgeColored ξ hξ).V := (v₀, 1)
  have hv := congrArg (fun φ : ColorAut (X.derivedEdgeColored ξ hξ) ↦ (φ.actV vg).2) h
  have hv' : (1 : G) * α = (1 : G) * β := hv
  rwa [one_mul, one_mul] at hv'

theorem derivedColorProj_mapV_eq_iff_exists_deck {ξ : X.D → G}
    (hξ : X.toDartGraph.IsDartVoltage ξ) (x y : (X.derivedEdgeColored ξ hξ).V) :
    (X.derivedColorProj ξ hξ).mapV x = (X.derivedColorProj ξ hξ).mapV y ↔
      ∃ α : G, (X.deckColorHom hξ α).actV x = y :=
  X.toDartGraph.derivedProj_mapV_eq_iff_exists_deck hξ x y
end EdgeColoredGraph

section
variable {n : ℕ} {X : EdgeColoredGraph.{u, v} n} {G : Type w} [Group G]
/-- Characterization of when `X.derivedEdgeColored ξ hξ` is an `n`-premaniplex. -/
theorem isPremaniplex_derivedEdgeColored_iff [IsPremaniplex X] {ξ : X.D → G}
    (hξ : X.toDartGraph.IsDartVoltage ξ) :
    IsPremaniplex (X.derivedEdgeColored ξ hξ) ↔ IsPremaniplexVoltage X ξ := by
  rw [isPremaniplexVoltage_iff_swap]
  refine ⟨fun hp ↦ ⟨hξ, fun i j hij v ↦ ?_⟩, fun ⟨_, hswap⟩ ↦ ⟨fun i j hij vg ↦ ?_⟩⟩
  · let vg : (X.derivedEdgeColored ξ hξ).V := (v, 1)
    have h := congrArg Prod.snd (hp.comm_nonadj i j hij vg)
    have h1 : ((X.derivedEdgeColored ξ hξ).adj ((X.derivedEdgeColored ξ hξ).adj vg i) j).2 =
        ξ (X.dartAt (X.adj v i) j) * ξ (X.dartAt v i) := by
      rw [EdgeColoredGraph.derivedEdgeColored_adj_snd, EdgeColoredGraph.derivedEdgeColored_adj_fst,
        EdgeColoredGraph.derivedEdgeColored_adj_snd]; simp [vg]
    have h2 : ((X.derivedEdgeColored ξ hξ).adj ((X.derivedEdgeColored ξ hξ).adj vg j) i).2 =
        ξ (X.dartAt (X.adj v j) i) * ξ (X.dartAt v j) := by
      rw [EdgeColoredGraph.derivedEdgeColored_adj_snd, EdgeColoredGraph.derivedEdgeColored_adj_fst,
        EdgeColoredGraph.derivedEdgeColored_adj_snd]; simp [vg]
    exact h1.symm.trans (h.trans h2)
  · refine Prod.ext ?_ ?_
    · rw [EdgeColoredGraph.derivedEdgeColored_adj_fst, EdgeColoredGraph.derivedEdgeColored_adj_fst,
        EdgeColoredGraph.derivedEdgeColored_adj_fst, EdgeColoredGraph.derivedEdgeColored_adj_fst]
      exact IsPremaniplex.comm_nonadj i j hij vg.1
    · simp only [EdgeColoredGraph.derivedEdgeColored_adj_snd,
        EdgeColoredGraph.derivedEdgeColored_adj_fst, ← mul_assoc]; rw [hswap i j hij vg.1]

theorem isPremaniplex_derivedEdgeColored [IsPremaniplex X] {ξ : X.D → G}
    {hξ : X.toDartGraph.IsDartVoltage ξ} (hξ_pre : IsPremaniplexVoltage X ξ) :
    IsPremaniplex (X.derivedEdgeColored ξ hξ) :=
  (isPremaniplex_derivedEdgeColored_iff hξ).mpr hξ_pre

theorem isCovering_derivedColorProj (X : EdgeColoredGraph.{u, v} n) {ξ : X.D → G}
    (hξ : X.toDartGraph.IsDartVoltage ξ) : (X.derivedColorProj ξ hξ).IsCovering :=
  fun v ↦ ⟨(v, 1), rfl⟩

theorem derivedEdgeColored_connected_iff (X : EdgeColoredGraph.{u, v} n) {ξ : X.D → G}
    (hξ : X.toDartGraph.IsDartVoltage ξ) :
    (X.derivedEdgeColored ξ hξ).toDartGraph.Connected ↔
      Nonempty X.V ∧ ∀ u v : X.V, ∀ g : G,
        ∃ p : X.toDartGraph.Path u v, X.toDartGraph.pathVoltage ξ p = g :=
  X.toDartGraph.derivedGraph_connected_iff hξ

/-- Necessary and sufficient criterion for `X.derivedEdgeColored ξ hξ` to be an `n`-maniplex. -/
theorem isManiplex_derivedEdgeColored_iff [IsPremaniplex X] {ξ : X.D → G}
    {hξ : X.toDartGraph.IsDartVoltage ξ} (hξ_pre : IsPremaniplexVoltage X ξ) :
    IsManiplex (X.derivedEdgeColored ξ hξ) ↔
      (Nonempty X.V ∧ ∀ u v : X.V, ∀ g : G,
        ∃ p : X.toDartGraph.Path u v, X.toDartGraph.pathVoltage ξ p = g) ∧
      (∀ (i : Fin n) (v : X.V), X.adj v i = v → ξ (X.dartAt v i) ≠ 1) ∧
      (∀ {i j : Fin n}, i ≠ j → ∀ (v : X.V),
        X.adj v i = X.adj v j → ξ (X.dartAt v i) ≠ ξ (X.dartAt v j)) := by
  have hp : IsPremaniplex (X.derivedEdgeColored ξ hξ) := isPremaniplex_derivedEdgeColored hξ_pre
  constructor
  · intro hm; refine ⟨(derivedEdgeColored_connected_iff X hξ).mp hm.connected,
      fun i v hvi h1 ↦ ?_, fun {i j} hij v hvv heq ↦ ?_⟩
    · let vg : (X.derivedEdgeColored ξ hξ).V := (v, 1)
      apply hm.adj_ne_self i vg
      rw [EdgeColoredGraph.derivedEdgeColored_adj]; exact Prod.ext hvi (by simp [vg, h1])
    · let vg : (X.derivedEdgeColored ξ hξ).V := (v, 1)
      apply hm.adj_ne_adj hij vg
      rw [EdgeColoredGraph.derivedEdgeColored_adj, EdgeColoredGraph.derivedEdgeColored_adj]
      exact Prod.ext hvv (by simp [vg, heq])
  · rintro ⟨hconn, hnoSemi, hnoPar⟩
    refine { toIsPremaniplex := hp, connected := (derivedEdgeColored_connected_iff X hξ).mpr hconn
             adj_ne_self := fun i vg h ↦ ?_, adj_ne_adj := fun {i j} hij vg h ↦ ?_ }
    · rw [EdgeColoredGraph.derivedEdgeColored_adj] at h; rcases Prod.mk.inj h with ⟨h1, h2⟩
      exact hnoSemi i vg.1 h1 (mul_right_cancel (h2.trans (one_mul vg.2).symm))
    · rw [EdgeColoredGraph.derivedEdgeColored_adj, EdgeColoredGraph.derivedEdgeColored_adj] at h
      rcases Prod.mk.inj h with ⟨h1, h2⟩; exact hnoPar hij vg.1 h1 (mul_right_cancel h2)

@[simp, grind =] theorem pathColors_liftPath (X : EdgeColoredGraph.{u, v} n) {ξ : X.D → G}
    (hξ : X.toDartGraph.IsDartVoltage ξ) {u v : X.V} (p : X.toDartGraph.Path u v) (g : G) :
    pathColors (X.derivedEdgeColored ξ hξ) (X.toDartGraph.liftPath hξ p g) = pathColors X p := by
  have hm := congrArg (pathColors X) (X.toDartGraph.liftPath_map_derivedProj hξ p g)
  exact (pathColors_map (X.derivedColorProj ξ hξ)
    (X.toDartGraph.liftPath hξ p g : (X.derivedEdgeColored ξ hξ).toDartGraph.Path _ _)).symm.trans
    hm

@[simp, grind =] theorem liftPath_hasColors (X : EdgeColoredGraph.{u, v} n) {ξ : X.D → G}
    (hξ : X.toDartGraph.IsDartVoltage ξ) {I : Set (Fin n)} {u v : X.V}
    (p : X.toDartGraph.Path u v) (g : G) :
    HasColors (X.derivedEdgeColored ξ hξ) I (X.toDartGraph.liftPath hξ p g) ↔ HasColors X I p := by
  simp only [hasColors_iff]; exact pathColors_liftPath X hξ p g ▸ Iff.rfl
end
end

section

private def twoComplAdj (v : Fin 4) (i : Fin 2) : Fin 4 :=
  match i, v with
  | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 2 | 0, 3 => 3
  | 1, 0 => 2 | 1, 1 => 3 | 1, 2 => 0 | 1, 3 => 1

private def twoComplWitness : EdgeColoredGraph.{0, 0} 2 :=
  EdgeColoredGraph.ofAdj twoComplAdj fun v i ↦ by fin_cases i <;> fin_cases v <;> rfl

private example : SymmetryTypeTwoCompl twoComplWitness 1 := by
  have hadj : ∀ (v : Fin 4) (i : Fin 2),
      twoComplWitness.adj (v : twoComplWitness.V) i = twoComplAdj v i :=
    fun v i ↦ EdgeColoredGraph.ofAdj_adj _ _ v i
  let e : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
  let φ : ColorAut twoComplWitness := ColorAut.ofEquivV (e : Equiv.Perm twoComplWitness.V)
      fun (v : Fin 4) (i : Fin 2) ↦ by
    change e (twoComplWitness.adj v i) = twoComplWitness.adj (e v) i
    rw [hadj v i, hadj (e v) i]
    fin_cases i <;> fin_cases v <;> rfl
  let mk (v : Fin 4) :
      MulAction.orbitRel.Quotient (ColorAut twoComplWitness)ᵐᵒᵖ twoComplWitness.V :=
    Quotient.mk _ v
  have h01 : mk 0 = mk 1 := Quotient.sound ⟨MulOpposite.op φ, rfl⟩
  have h23 : mk 2 = mk 3 := Quotient.sound ⟨MulOpposite.op φ, rfl⟩
  have hneq : ∀ {u v : Fin 4}, (u = 0 ∨ u = 1) → (v = 2 ∨ v = 3) → mk u ≠ mk v := by
    intro u v hu hv h; obtain ⟨ψ, hψ⟩ := Quotient.exact h
    change ψ.unop.actV (v : twoComplWitness.V) = (u : twoComplWitness.V) at hψ
    have hv0 : twoComplWitness.adj (v : twoComplWitness.V) 0 = (v : twoComplWitness.V) := by
      rw [hadj]; rcases hv with rfl | rfl <;> rfl
    have hact : (u : twoComplWitness.V) = twoComplWitness.adj (u : twoComplWitness.V) 0 :=
      hψ.symm.trans ((congrArg ψ.unop.actV hv0).symm.trans
        ((ψ.unop.actV_adj (v : twoComplWitness.V) 0).trans
          (congrArg (fun x ↦ twoComplWitness.adj x 0) hψ)))
    have hu0 : twoComplWitness.adj (u : Fin 4) 0 ≠ u := by
      rw [hadj]; rcases hu with rfl | rfl <;> exact Fin.ne_of_val_ne (by decide)
    exact hu0 hact.symm
  have hstep : ∀ (v : Fin 4) (i : Fin 2),
      Nonempty (twoComplWitness.toDartGraph.Path (v : twoComplWitness.V)
        (twoComplWitness.adj v i)) :=
    fun v i ↦ ⟨DartGraph.Path.cons .nil (twoComplWitness.dartAt v i)
      (twoComplWitness.src_dartAt v i) (twoComplWitness.tgt_dartAt v i)⟩
  have hconn : twoComplWitness.toDartGraph.Connected := by
    refine DartGraph.connected_of_forall_path (0 : Fin 4) ?_
    intro (v : Fin 4); fin_cases v
    · exact ⟨.nil⟩
    · exact ⟨(hstep 0 0).some.cast rfl (hadj 0 0)⟩
    · exact ⟨(hstep 0 1).some.cast rfl (hadj 0 1)⟩
    · exact ⟨(((hstep 0 0).some.cast rfl (hadj 0 0)).append (hstep 1 1).some).cast rfl
        (hadj 1 1)⟩
  let cls : twoComplWitness.V → Fin 2 := fun v : Fin 4 ↦ if v = 0 ∨ v = 1 then 0 else 1
  have hwd : ∀ (u v : twoComplWitness.V),
      (MulAction.orbitRel (ColorAut twoComplWitness)ᵐᵒᵖ twoComplWitness.V).r u v →
        cls u = cls v := by
    intro (u : Fin 4) (v : Fin 4) h
    have hq : mk u = mk v := Quotient.sound h
    fin_cases u <;> fin_cases v <;> simp only [cls] <;> try rfl
    · exact absurd hq (hneq (Or.inl rfl) (Or.inl rfl))
    · exact absurd hq (hneq (Or.inl rfl) (Or.inr rfl))
    · exact absurd hq (hneq (Or.inr rfl) (Or.inl rfl))
    · exact absurd hq (hneq (Or.inr rfl) (Or.inr rfl))
    · exact absurd hq.symm (hneq (Or.inl rfl) (Or.inl rfl))
    · exact absurd hq.symm (hneq (Or.inr rfl) (Or.inl rfl))
    · exact absurd hq.symm (hneq (Or.inl rfl) (Or.inr rfl))
    · exact absurd hq.symm (hneq (Or.inr rfl) (Or.inr rfl))
  have hlinv : ∀ v : twoComplWitness.V,
      (match Quotient.lift cls hwd (⟦v⟧ :
            MulAction.orbitRel.Quotient (ColorAut twoComplWitness)ᵐᵒᵖ twoComplWitness.V) with
        | 0 => mk 0 | 1 => mk 2) = ⟦v⟧ := by
    intro (v : Fin 4); change (match cls v with | 0 => mk 0 | 1 => mk 2) = mk v
    fin_cases v <;> simp [cls, h01, h23]
  refine ⟨hconn, by decide, ⟨⟨Quotient.lift cls hwd,
    fun b ↦ match b with | 0 => mk 0 | 1 => mk 2,
    fun q ↦ Quotient.inductionOn q hlinv,
    fun b ↦ by fin_cases b <;> rfl⟩⟩, ?_⟩
  intro (v : Fin 4) (i : Fin 2)
  change (mk (twoComplWitness.adj (v : Fin 4) i) = mk v) ↔ i.1 ≠ 1
  rw [hadj v i]
  fin_cases i
  · fin_cases v
    · simp only [twoComplAdj, ne_eq, Nat.zero_ne_one, not_false_eq_true, iff_true]
      exact h01.symm
    · simp only [twoComplAdj, ne_eq, Nat.zero_ne_one, not_false_eq_true, iff_true]
      exact h01
    · simp only [twoComplAdj, ne_eq, Nat.zero_ne_one, not_false_eq_true, iff_true]; rfl
    · simp only [twoComplAdj, ne_eq, Nat.zero_ne_one, not_false_eq_true, iff_true]; rfl
  · fin_cases v
    · simp only [twoComplAdj, ne_eq, not_true_eq_false, iff_false]
      exact (hneq (Or.inl rfl) (Or.inl rfl)).symm
    · simp only [twoComplAdj, ne_eq, not_true_eq_false, iff_false]
      exact (hneq (Or.inr rfl) (Or.inr rfl)).symm
    · simp only [twoComplAdj, ne_eq, not_true_eq_false, iff_false]
      exact hneq (Or.inl rfl) (Or.inl rfl)
    · simp only [twoComplAdj, ne_eq, not_true_eq_false, iff_false]
      exact hneq (Or.inr rfl) (Or.inr rfl)

private def chiralMul (i : Fin 4) (x : Fin 6) : Fin 6 :=
  match i with
  | 0 => x
  | 1 => match x with | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 5 | 4 => 3 | 5 => 4
  | 2 => match x with | 0 => 3 | 1 => 4 | 2 => 5 | 3 => 0 | 4 => 1 | 5 => 2
  | 3 => match x with | 0 => 4 | 1 => 5 | 2 => 3 | 3 => 2 | 4 => 0 | 5 => 1

private def chiralMulInv (i : Fin 4) (x : Fin 6) : Fin 6 :=
  match i with
  | 0 => x
  | 1 => match x with | 0 => 2 | 1 => 0 | 2 => 1 | 3 => 4 | 4 => 5 | 5 => 3
  | 2 => match x with | 0 => 3 | 1 => 4 | 2 => 5 | 3 => 0 | 4 => 1 | 5 => 2
  | 3 => match x with | 0 => 4 | 1 => 5 | 2 => 3 | 3 => 2 | 4 => 0 | 5 => 1

private def chiralAdj (v : Fin 6 × Bool) (i : Fin 4) : Fin 6 × Bool :=
  if v.2 then (chiralMulInv i v.1, false) else (chiralMul i v.1, true)

private theorem chiralAdj_inv (v : Fin 6 × Bool) (i : Fin 4) :
    chiralAdj (chiralAdj v i) i = v := by
  cases v with
  | mk x b => cases b <;> fin_cases i <;> fin_cases x <;> rfl

private def chiralWitness : EdgeColoredGraph.{0, 0} 4 :=
  EdgeColoredGraph.ofAdj chiralAdj chiralAdj_inv

private def chiralR : Fin 6 → Fin 6
  | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 4 | 4 => 5 | 5 => 3

private def chiralRInv : Fin 6 → Fin 6
  | 0 => 2 | 1 => 0 | 2 => 1 | 3 => 5 | 4 => 3 | 5 => 4

private def chiralS : Fin 6 → Fin 6
  | 0 => 3 | 1 => 5 | 2 => 4 | 3 => 0 | 4 => 2 | 5 => 1

private theorem chiralR_comm (x : Fin 6) (i : Fin 4) :
    chiralR (chiralMul i x) = chiralMul i (chiralR x) := by
  fin_cases i <;> fin_cases x <;> rfl

private theorem chiralR_commInv (x : Fin 6) (i : Fin 4) :
    chiralR (chiralMulInv i x) = chiralMulInv i (chiralR x) := by
  fin_cases i <;> fin_cases x <;> rfl

private theorem chiralS_comm (x : Fin 6) (i : Fin 4) :
    chiralS (chiralMul i x) = chiralMul i (chiralS x) := by
  fin_cases i <;> fin_cases x <;> rfl

private theorem chiralS_commInv (x : Fin 6) (i : Fin 4) :
    chiralS (chiralMulInv i x) = chiralMulInv i (chiralS x) := by
  fin_cases i <;> fin_cases x <;> rfl

private example : IsChiral chiralWitness := by
  have hadj : ∀ (v : Fin 6 × Bool) (i : Fin 4),
      chiralWitness.adj (v : chiralWitness.V) i = chiralAdj v i :=
    fun v i ↦ EdgeColoredGraph.ofAdj_adj _ _ v i
  let eR : Equiv.Perm (Fin 6 × Bool) :=
    ⟨fun v ↦ (chiralR v.1, v.2), fun v ↦ (chiralRInv v.1, v.2),
      fun ⟨x, b⟩ ↦ Prod.ext (by fin_cases x <;> rfl) rfl,
      fun ⟨x, b⟩ ↦ Prod.ext (by fin_cases x <;> rfl) rfl⟩
  let eS : Equiv.Perm (Fin 6 × Bool) :=
    ⟨fun v ↦ (chiralS v.1, v.2), fun v ↦ (chiralS v.1, v.2),
      fun ⟨x, b⟩ ↦ Prod.ext (by fin_cases x <;> rfl) rfl,
      fun ⟨x, b⟩ ↦ Prod.ext (by fin_cases x <;> rfl) rfl⟩
  let φR : ColorAut chiralWitness := ColorAut.ofEquivV (eR : Equiv.Perm chiralWitness.V)
      fun (v : Fin 6 × Bool) (i : Fin 4) ↦ by
    change eR (chiralWitness.adj v i) = chiralWitness.adj (eR v) i
    rw [hadj v i, hadj (eR v) i]
    rcases v with ⟨x, b⟩; cases b
    · exact Prod.ext (chiralR_comm x i) rfl
    · exact Prod.ext (chiralR_commInv x i) rfl
  let φS : ColorAut chiralWitness := ColorAut.ofEquivV (eS : Equiv.Perm chiralWitness.V)
      fun (v : Fin 6 × Bool) (i : Fin 4) ↦ by
    change eS (chiralWitness.adj v i) = chiralWitness.adj (eS v) i
    rw [hadj v i, hadj (eS v) i]
    rcases v with ⟨x, b⟩; cases b
    · exact Prod.ext (chiralS_comm x i) rfl
    · exact Prod.ext (chiralS_commInv x i) rfl
  let mk (x : Fin 6) (b : Bool) :
      MulAction.orbitRel.Quotient (ColorAut chiralWitness)ᵐᵒᵖ chiralWitness.V :=
    Quotient.mk _ ((x, b) : chiralWitness.V)
  have horb : ∀ (x : Fin 6) (b : Bool), mk x b = mk 0 b := by
    have h01 : ∀ b : Bool, mk 1 b = mk 0 b := fun b ↦ Quotient.sound ⟨MulOpposite.op φR, rfl⟩
    have h12 : ∀ b : Bool, mk 2 b = mk 1 b := fun b ↦ Quotient.sound ⟨MulOpposite.op φR, rfl⟩
    have h03 : ∀ b : Bool, mk 3 b = mk 0 b := fun b ↦ Quotient.sound ⟨MulOpposite.op φS, rfl⟩
    have h34 : ∀ b : Bool, mk 4 b = mk 3 b := fun b ↦ Quotient.sound ⟨MulOpposite.op φR, rfl⟩
    have h45 : ∀ b : Bool, mk 5 b = mk 4 b := fun b ↦ Quotient.sound ⟨MulOpposite.op φR, rfl⟩
    intro x b; fin_cases x
    · rfl
    · exact h01 b
    · exact (h12 b).trans (h01 b)
    · exact h03 b
    · exact (h34 b).trans (h03 b)
    · exact (h45 b).trans ((h34 b).trans (h03 b))
  have hsep : mk 0 false ≠ mk 0 true := by
    intro h; obtain ⟨ψ, hψ⟩ := Quotient.exact h
    change ψ.unop.actV (((0 : Fin 6), true) : chiralWitness.V) =
      (((0 : Fin 6), false) : chiralWitness.V) at hψ
    let w : chiralWitness.V → chiralWitness.V := fun v ↦
      chiralWitness.adj (chiralWitness.adj (chiralWitness.adj (chiralWitness.adj
        (chiralWitness.adj (chiralWitness.adj v 2) 0) 1) 0) 3) 0
    have hw_act : ∀ v, ψ.unop.actV (w v) = w (ψ.unop.actV v) := fun v ↦ by
      simp only [w, ColorAut.actV_adj]
    have hc : ∀ (v : Fin 6 × Bool) (i : Fin 4), chiralWitness.adj v i = chiralAdj v i := hadj
    have hwT : w (((0 : Fin 6), true) : chiralWitness.V) = ((0 : Fin 6), true) := by
      simp only [w, hc]; rfl
    have hwF : w (((0 : Fin 6), false) : chiralWitness.V) = ((1 : Fin 6), false) := by
      simp only [w, hc]; rfl
    have hcontra := hw_act (((0 : Fin 6), true) : chiralWitness.V)
    rw [hwT, hψ, hwF] at hcontra
    exact absurd (congrArg (fun p : Fin 6 × Bool ↦ p.1.1) hcontra) (by decide)
  have hstep : ∀ (v : Fin 6 × Bool) (i : Fin 4),
      Nonempty (chiralWitness.toDartGraph.Path (v : chiralWitness.V) (chiralWitness.adj v i)) :=
    fun v i ↦ ⟨DartGraph.Path.cons .nil (chiralWitness.dartAt v i)
      (chiralWitness.src_dartAt v i) (chiralWitness.tgt_dartAt v i)⟩
  have hstep' : ∀ (v w : Fin 6 × Bool) (i : Fin 4), chiralAdj v i = w →
      Nonempty (chiralWitness.toDartGraph.Path (v : chiralWitness.V) (w : chiralWitness.V)) :=
    fun v _ i hw ↦ ⟨(hstep v i).some.cast rfl ((hadj v i).trans hw)⟩
  have hlink : ∀ {u v w : Fin 6 × Bool},
      Nonempty (chiralWitness.toDartGraph.Path (u : chiralWitness.V) (v : chiralWitness.V)) →
      Nonempty (chiralWitness.toDartGraph.Path (v : chiralWitness.V) (w : chiralWitness.V)) →
      Nonempty (chiralWitness.toDartGraph.Path (u : chiralWitness.V) (w : chiralWitness.V)) :=
    fun ⟨p⟩ ⟨q⟩ ↦ ⟨p.append q⟩
  have hconn : chiralWitness.toDartGraph.Connected := by
    have s0T := hstep' (0, false) (0, true) 0 rfl
    have s1T := hstep' (0, false) (1, true) 1 rfl
    have s3T := hstep' (0, false) (3, true) 2 rfl
    have s4T := hstep' (0, false) (4, true) 3 rfl
    have s1F := hlink s1T (hstep' (1, true) (1, false) 0 rfl)
    have s2T := hlink s1F (hstep' (1, false) (2, true) 1 rfl)
    have s2F := hlink s2T (hstep' (2, true) (2, false) 0 rfl)
    have s3F := hlink s3T (hstep' (3, true) (3, false) 0 rfl)
    have s4F := hlink s4T (hstep' (4, true) (4, false) 0 rfl)
    have s5T := hlink s2F (hstep' (2, false) (5, true) 2 rfl)
    have s5F := hlink s5T (hstep' (5, true) (5, false) 0 rfl)
    refine DartGraph.connected_of_forall_path ((0 : Fin 6), false) fun ⟨x, b⟩ ↦ ?_
    cases b
    · fin_cases x
      · exact ⟨.nil⟩
      · exact s1F
      · exact s2F
      · exact s3F
      · exact s4F
      · exact s5F
    · fin_cases x
      · exact s0T
      · exact s1T
      · exact s2T
      · exact s3T
      · exact s4T
      · exact s5T
  let cls : chiralWitness.V → Fin 2 := fun v : Fin 6 × Bool ↦ if v.2 then 1 else 0
  have hwd : ∀ u v : chiralWitness.V,
      (MulAction.orbitRel (ColorAut chiralWitness)ᵐᵒᵖ chiralWitness.V).r u v →
        cls u = cls v := by
    intro ⟨x, b⟩ ⟨y, c⟩ h
    have hq : mk x b = mk y c := Quotient.sound h
    rw [horb x b, horb y c] at hq
    cases b <;> cases c <;> simp only [cls]
    · exact absurd hq hsep
    · exact absurd hq.symm hsep
  have hlinv : ∀ v : chiralWitness.V,
      (match Quotient.lift cls hwd (⟦v⟧ :
            MulAction.orbitRel.Quotient (ColorAut chiralWitness)ᵐᵒᵖ chiralWitness.V) with
        | 0 => mk 0 false | 1 => mk 0 true) = ⟦v⟧ := by
    intro ⟨x, b⟩; change (match cls (x, b) with | 0 => mk 0 false | 1 => mk 0 true) = mk x b
    rw [horb x b]; cases b <;> rfl
  refine ⟨hconn, ⟨⟨Quotient.lift cls hwd,
    fun b ↦ match b with | 0 => mk 0 false | 1 => mk 0 true,
    fun q ↦ Quotient.inductionOn q hlinv,
    fun b ↦ by fin_cases b <;> rfl⟩⟩, ?_⟩
  intro ⟨x, b⟩ (i : Fin 4)
  change (⟦chiralWitness.adj (x, b) i⟧ :
      MulAction.orbitRel.Quotient (ColorAut chiralWitness)ᵐᵒᵖ chiralWitness.V) ≠
      mk x b
  rw [hadj (x, b) i]; cases b
  · change mk (chiralMul i x) true ≠ mk x false
    rw [horb (chiralMul i x) true, horb x false]; exact hsep.symm
  · change mk (chiralMulInv i x) false ≠ mk x true
    rw [horb (chiralMulInv i x) false, horb x true]; exact hsep

end
end PaperLib.Maniplex
