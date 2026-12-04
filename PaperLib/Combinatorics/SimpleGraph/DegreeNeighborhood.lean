module

public import PaperLib.Combinatorics.SimpleGraph.Shotgun
public import Mathlib.Data.Finset.Sort

/-!
# Degree Neighborhoods, Canonical Degree Labeling, and Unrooted Center Identification

Theory of neighbor-degree multisets (`SimpleGraph.degreeNeighborhood`), degree neighborhood
equivalence (`SimpleGraph.SameDegreeNeighborhood`), lexicographic degree-neighborhood keys
(`SimpleGraph.degreeNeighborhoodKey`) and canonical vertex labeling
(`SimpleGraph.canonicalDegreeLabeling`) with isomorphism equivariance, exact shotgun
reconstruction at radii `r = 2` (for diameter `≤ 2`) and `r = 3` under unique degree
neighborhoods, and unrooted universal-center identification
(`SimpleGraph.HasUniqueUniversalCenter`), proved under standard Lean axioms.

## Main declarations

* `SimpleGraph.degreeNeighborhood`, `SimpleGraph.card_degreeNeighborhood`,
  `SimpleGraph.mem_degreeNeighborhood`.
* `SimpleGraph.SameDegreeNeighborhood`, `SimpleGraph.Iso.degreeNeighborhood_eq`,
  `SimpleGraph.RootedBallIso.degreeNeighborhood_eq`,
  `SimpleGraph.not_rootedBallIso_two_of_ne_degreeNeighborhood`.
* `SimpleGraph.degreeNeighborhoodKey`, `SimpleGraph.degreeNeighborhoodKey_eq_iff`,
  `SimpleGraph.injective_degreeNeighborhoodKey_iff`, `SimpleGraph.Iso.degreeNeighborhoodKey_eq`.
* `SimpleGraph.canonicalDegreeLabeling`, `SimpleGraph.canonicalDegreeLabeling_iso_eq`,
  `SimpleGraph.canonicalDegreeReconstructDir`, `SimpleGraph.canonicalDegreeReconstruct`,
  `SimpleGraph.canonicalDegreeReconstruct_adj`,
  `SimpleGraph.canonicalDegreeReconstruct_eq_of_forall_isIso`,
  `SimpleGraph.canonicalDegreeReconstructAt`, `SimpleGraph.canonicalDegreeReconstructAt_adj`,
  `SimpleGraph.canonicalDegreeReconstructAt_eq_of_forall_isIso`,
  `SimpleGraph.canonicalDegreeLabeling_key_eq_iff_of_ediam_le_two`.
* `SimpleGraph.isExactShotgunReconstructable_two_of_ediam_le_two_of_unique_degreeNeighborhood`,
  `SimpleGraph.isExactShotgunReconstructable_three_of_unique_degreeNeighborhood`.
* `SimpleGraph.HasUniqueUniversalCenter`, `SimpleGraph.hasUniqueUniversalCenter_iff`,
  `SimpleGraph.rootedBallIso_one_of_iso_of_hasUniqueUniversalCenter`,
  `SimpleGraph.Iso.hasUniqueUniversalCenter_iff`.
-/

@[expose] public section

namespace SimpleGraph

section DegreeNeighborhoods

variable {V W : Type*}

/-- The multiset of degrees of neighbors of `u` in a finite simple graph `G`. -/
def degreeNeighborhood [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    Multiset ℕ :=
  (G.neighborFinset u).val.map fun w ↦ G.degree w

/-- Definitional expansion of `SimpleGraph.degreeNeighborhood`. -/
lemma degreeNeighborhood_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    G.degreeNeighborhood u = (G.neighborFinset u).val.map fun w ↦ G.degree w :=
  rfl

/-- The cardinality of `G.degreeNeighborhood u` equals `G.degree u`. -/
@[simp]
lemma card_degreeNeighborhood [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    (G.degreeNeighborhood u).card = G.degree u := by
  simp [degreeNeighborhood_def, G.card_neighborFinset_eq_degree]

/-- Membership in `G.degreeNeighborhood u` characterizes neighbor degrees. -/
@[simp]
lemma mem_degreeNeighborhood [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {u : V} {d : ℕ} :
    d ∈ G.degreeNeighborhood u ↔ ∃ w : V, G.Adj u w ∧ G.degree w = d := by
  simp [degreeNeighborhood_def, mem_neighborFinset]

/-- Two vertices `u` and `v` have the **same degree neighborhood** if their neighbor-degree
multisets coincide. -/
def SameDegreeNeighborhood [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    Prop :=
  G.degreeNeighborhood u = G.degreeNeighborhood v

/-- Definitional expansion of `SimpleGraph.SameDegreeNeighborhood`. -/
lemma sameDegreeNeighborhood_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) :
    G.SameDegreeNeighborhood u v = (G.degreeNeighborhood u = G.degreeNeighborhood v) :=
  rfl

/-- Characterization of `SimpleGraph.SameDegreeNeighborhood`. -/
@[simp, grind =]
lemma sameDegreeNeighborhood_iff [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) :
    G.SameDegreeNeighborhood u v ↔ G.degreeNeighborhood u = G.degreeNeighborhood v :=
  Iff.rfl

/-- Reflexivity of `SimpleGraph.SameDegreeNeighborhood`. -/
lemma SameDegreeNeighborhood.refl [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u : V) : G.SameDegreeNeighborhood u u :=
  rfl

/-- Symmetry of `SimpleGraph.SameDegreeNeighborhood`. -/
lemma SameDegreeNeighborhood.symm [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v : V} (h : G.SameDegreeNeighborhood u v) : G.SameDegreeNeighborhood v u :=
  Eq.symm h

/-- Transitivity of `SimpleGraph.SameDegreeNeighborhood`. -/
lemma SameDegreeNeighborhood.trans [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v w : V} (h₁ : G.SameDegreeNeighborhood u v) (h₂ : G.SameDegreeNeighborhood v w) :
    G.SameDegreeNeighborhood u w :=
  Eq.trans h₁ h₂

/-- Graph isomorphisms preserve `SimpleGraph.degreeNeighborhood`. -/
theorem Iso.degreeNeighborhood_eq [Fintype V] [Fintype W]
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (e : G₁ ≃g G₂) (u : V) :
    G₂.degreeNeighborhood (e u) = G₁.degreeNeighborhood u := by
  classical
  have hfin : G₂.neighborFinset (e u) = (G₁.neighborFinset u).map e.toEquiv.toEmbedding := by
    ext y
    simp only [mem_neighborFinset, Finset.mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
    refine ⟨fun hy ↦ ⟨e.symm y, ?_, e.apply_symm_apply y⟩,
      by rintro ⟨x, hx, rfl⟩; exact e.map_rel_iff.mpr hx⟩
    have : G₂.Adj (e u) (e (e.symm y)) := by simpa only [e.apply_symm_apply] using hy
    exact e.map_rel_iff.mp this
  rw [degreeNeighborhood_def, degreeNeighborhood_def, hfin, Finset.map_val, Multiset.map_map]
  exact Multiset.map_congr rfl fun x _ ↦ by
    change G₂.degree (e x) = G₁.degree x
    exact e.degree_eq x

/-- Rooted `r`-ball isomorphism for `2 ≤ r` preserves `SimpleGraph.degreeNeighborhood`. -/
theorem RootedBallIso.degreeNeighborhood_eq [Fintype V] [Fintype W]
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {u : V} {v : W} {r : ℕ} (hr : 2 ≤ r) (h : RootedBallIso G₁ u G₂ v r) :
    G₁.degreeNeighborhood u = G₂.degreeNeighborhood v := by
  classical
  obtain ⟨e, he⟩ := (rootedBallIso_iff _ _ _ _ _).mp h
  have hr₁ : 1 ≤ r := by omega
  let g : V → W := fun x ↦ if hx : x ∈ G₁.metricBall u r then (e ⟨x, hx⟩ : W) else v
  have hg_img : (G₁.neighborFinset u).image g = G₂.neighborFinset v := by
    ext y
    simp only [Finset.mem_image, mem_neighborFinset]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx_ball := mem_metricBall_of_adj hr₁ hx
      dsimp only [g]; rw [dite_eq_left_of_eq_true (eq_true hx_ball)]
      exact RootedBallIso.adj_of_iso hr₁ e he hx
    · intro hy
      let x' : G₁.metricBall u r := e.symm ⟨y, mem_metricBall_of_adj hr₁ hy⟩
      have hx_adj : G₁.Adj u x'.1 := by
        have hroot : e ⟨u, G₁.self_mem_metricBall u r⟩ = ⟨v, G₂.self_mem_metricBall v r⟩ :=
          Subtype.ext he
        have hsub : e.symm ⟨v, G₂.self_mem_metricBall v r⟩ = ⟨u, G₁.self_mem_metricBall u r⟩ := by
          rw [← hroot, e.symm_apply_apply]
        have hadj := e.symm.map_rel_iff.mpr (show (G₂.induce (G₂.metricBall v r)).Adj
          ⟨v, G₂.self_mem_metricBall v r⟩ ⟨y, mem_metricBall_of_adj hr₁ hy⟩ from hy)
        rw [hsub] at hadj; exact hadj
      refine ⟨x'.1, hx_adj, ?_⟩
      dsimp only [g]; rw [dite_eq_left_of_eq_true (eq_true x'.2)]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨y, mem_metricBall_of_adj hr₁ hy⟩)
  have hg_inj : Set.InjOn g (G₁.neighborFinset u) := fun a ha b hb hab ↦ by
    rw [Finset.mem_coe, mem_neighborFinset] at ha hb
    have ha_ball := mem_metricBall_of_adj hr₁ ha
    have hb_ball := mem_metricBall_of_adj hr₁ hb
    dsimp only [g] at hab
    rw [dite_eq_left_of_eq_true (eq_true ha_ball),
      dite_eq_left_of_eq_true (eq_true hb_ball)] at hab
    exact congrArg Subtype.val (e.injective (Subtype.ext hab))
  have hmult : (G₂.neighborFinset v).val = (G₁.neighborFinset u).val.map g := by
    rw [← hg_img, Finset.image_val_of_injOn hg_inj]
  rw [degreeNeighborhood_def, degreeNeighborhood_def, hmult, Multiset.map_map]
  refine Multiset.map_congr rfl fun x hx ↦ ?_
  have hx_adj : G₁.Adj u x := (mem_neighborFinset G₁ u x).mp hx
  have hx_ball₁ : x ∈ G₁.metricBall u 1 := mem_metricBall_of_adj le_rfl hx_adj
  have hx_ball_r : x ∈ G₁.metricBall u r := mem_metricBall_of_adj hr₁ hx_adj
  have hres := RootedBallIso.restrict_le (by omega : 1 + (r - 1) ≤ r) e he hx_ball₁
  have hg_eq : g x = (e ⟨x, hx_ball_r⟩ : W) := by
    dsimp only [g]; rw [dite_eq_left_of_eq_true (eq_true hx_ball_r)]
  have hiso : RootedBallIso G₁ x G₂ (g x) (r - 1) := by simpa only [hg_eq] using hres.2
  exact hiso.degree_eq (by omega : 1 ≤ r - 1)

/-- Distinct `degreeNeighborhood` multisets obstruct `RootedBallIso` at radius `2`. -/
theorem not_rootedBallIso_two_of_ne_degreeNeighborhood [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v : V} (hne : G.degreeNeighborhood u ≠ G.degreeNeighborhood v) :
    ¬ RootedBallIso G u G v 2 :=
  fun h ↦ hne (h.degreeNeighborhood_eq le_rfl)

/-- Lexicographic canonical key for the degree neighborhood of `u`. -/
def degreeNeighborhoodKey [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    Lex (List ℕ) :=
  toLex ((G.degreeNeighborhood u).sort (· ≤ ·))

/-- Definitional expansion of `SimpleGraph.degreeNeighborhoodKey`. -/
lemma degreeNeighborhoodKey_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    G.degreeNeighborhoodKey u = toLex ((G.degreeNeighborhood u).sort (· ≤ ·)) :=
  rfl

/-- Two vertices share `degreeNeighborhoodKey` iff they have the same degree neighborhood. -/
@[simp]
lemma degreeNeighborhoodKey_eq_iff [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) :
    G.degreeNeighborhoodKey u = G.degreeNeighborhoodKey v ↔ G.SameDegreeNeighborhood u v := by
  rw [degreeNeighborhoodKey_def, degreeNeighborhoodKey_def, toLex_inj, sameDegreeNeighborhood_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have hcoe := congrArg (fun l : List ℕ ↦ (l : Multiset ℕ)) h
  simpa only [Multiset.sort_eq] using hcoe

/-- `degreeNeighborhoodKey` is injective iff distinct vertices have distinct degree
neighborhoods. -/
theorem injective_degreeNeighborhoodKey_iff [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    Function.Injective G.degreeNeighborhoodKey ↔
      ∀ ⦃u v : V⦄, u ≠ v → ¬ G.SameDegreeNeighborhood u v :=
  ⟨fun hinj u v hne hs ↦ hne (hinj ((G.degreeNeighborhoodKey_eq_iff u v).mpr hs)),
   fun huniq u v hk ↦ by_contra fun hne ↦ huniq hne ((G.degreeNeighborhoodKey_eq_iff u v).mp hk)⟩

/-- Graph isomorphisms preserve `SimpleGraph.degreeNeighborhoodKey`. -/
theorem Iso.degreeNeighborhoodKey_eq [Fintype V] [Fintype W]
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (e : G₁ ≃g G₂) (u : V) :
    G₂.degreeNeighborhoodKey (e u) = G₁.degreeNeighborhoodKey u := by
  rw [degreeNeighborhoodKey_def, degreeNeighborhoodKey_def, e.degreeNeighborhood_eq u]

end DegreeNeighborhoods

end SimpleGraph

end

public section

namespace SimpleGraph

section CanonicalLabeling

variable {V W : Type*}

private def degreeKeyRel [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) : Prop :=
  ofLex (G.degreeNeighborhoodKey u) ≤ ofLex (G.degreeNeighborhoodKey v)

private lemma degreeKeyRel_trans [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsTrans V (degreeKeyRel G) :=
  ⟨fun _ _ _ h₁ h₂ ↦ le_trans h₁ h₂⟩

private lemma degreeKeyRel_total [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Std.Total (degreeKeyRel G) :=
  ⟨fun _ _ ↦ le_total _ _⟩

private lemma degreeKeyRel_antisymm [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hinj : Function.Injective G.degreeNeighborhoodKey) : Std.Antisymm (degreeKeyRel G) :=
  ⟨fun _ _ h₁ h₂ ↦ hinj (ofLex.injective (le_antisymm h₁ h₂))⟩

private noncomputable def canonicalDegreeSortedList [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hinj : Function.Injective G.degreeNeighborhoodKey) : List V :=
  @Finset.sort V Finset.univ (degreeKeyRel G) (Classical.decRel (degreeKeyRel G))
    (degreeKeyRel_trans G) (degreeKeyRel_antisymm G hinj) (degreeKeyRel_total G)

private lemma length_canonicalDegreeSortedList [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hinj : Function.Injective G.degreeNeighborhoodKey) :
    (canonicalDegreeSortedList G hinj).length = Fintype.card V := by
  unfold canonicalDegreeSortedList
  rw [@Finset.length_sort V Finset.univ (degreeKeyRel G) (Classical.decRel (degreeKeyRel G))
    (degreeKeyRel_trans G) (degreeKeyRel_antisymm G hinj) (degreeKeyRel_total G),
    Finset.card_univ]

private lemma nodup_canonicalDegreeSortedList [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hinj : Function.Injective G.degreeNeighborhoodKey) :
    (canonicalDegreeSortedList G hinj).Nodup := by
  unfold canonicalDegreeSortedList
  exact @Finset.sort_nodup V Finset.univ (degreeKeyRel G) (Classical.decRel (degreeKeyRel G))
    (degreeKeyRel_trans G) (degreeKeyRel_antisymm G hinj) (degreeKeyRel_total G)

private lemma mem_canonicalDegreeSortedList [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hinj : Function.Injective G.degreeNeighborhoodKey) (u : V) :
    u ∈ canonicalDegreeSortedList G hinj := by
  unfold canonicalDegreeSortedList
  rw [@Finset.mem_sort V Finset.univ (degreeKeyRel G) (Classical.decRel (degreeKeyRel G))
    (degreeKeyRel_trans G) (degreeKeyRel_antisymm G hinj) (degreeKeyRel_total G)]
  exact Finset.mem_univ u

/-- Canonical vertex labeling `V ≃ Fin (Fintype.card V)` obtained by sorting vertices according to
their lexicographic `degreeNeighborhoodKey` when `degreeNeighborhoodKey` is injective. -/
noncomputable def canonicalDegreeLabeling [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hinj : Function.Injective G.degreeNeighborhoodKey) : V ≃ Fin (Fintype.card V) :=
  (Equiv.ofBijective
    (fun i : Fin (Fintype.card V) ↦
      (canonicalDegreeSortedList G hinj)[i.val]'(by
        rw [length_canonicalDegreeSortedList]; exact i.isLt))
    ⟨fun _ _ hij ↦ Fin.ext
        ((nodup_canonicalDegreeSortedList G hinj).getElem_inj_iff.mp hij),
     fun u ↦ by
      obtain ⟨k, hk, hku⟩ := List.mem_iff_getElem.mp (mem_canonicalDegreeSortedList G hinj u)
      exact ⟨⟨k, (length_canonicalDegreeSortedList G hinj) ▸ hk⟩, hku⟩⟩).symm

private lemma canonicalDegreeLabeling_symm_apply [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hinj : Function.Injective G.degreeNeighborhoodKey)
    (i : Fin (Fintype.card V)) :
    (canonicalDegreeLabeling G hinj).symm i =
      (canonicalDegreeSortedList G hinj)[i.val]'(by
        rw [length_canonicalDegreeSortedList]; exact i.isLt) :=
  rfl

private lemma map_canonicalDegreeSortedList_iso [Fintype V] [Fintype W]
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (e : G₁ ≃g G₂) (hinj₁ : Function.Injective G₁.degreeNeighborhoodKey)
    (hinj₂ : Function.Injective G₂.degreeNeighborhoodKey) :
    (canonicalDegreeSortedList G₁ hinj₁).map e = canonicalDegreeSortedList G₂ hinj₂ := by
  have hperm : List.Perm ((canonicalDegreeSortedList G₁ hinj₁).map e)
      (canonicalDegreeSortedList G₂ hinj₂) := by
    refine (List.perm_ext_iff_of_nodup
      ((nodup_canonicalDegreeSortedList G₁ hinj₁).map e.injective)
      (nodup_canonicalDegreeSortedList G₂ hinj₂)).mpr fun w ↦ ?_
    simp only [List.mem_map, mem_canonicalDegreeSortedList, true_and, iff_true]
    exact ⟨e.symm w, e.apply_symm_apply w⟩
  have hpair₁ : ((canonicalDegreeSortedList G₁ hinj₁).map e).Pairwise (degreeKeyRel G₂) := by
    rw [List.pairwise_map]
    have hsort : (canonicalDegreeSortedList G₁ hinj₁).Pairwise (degreeKeyRel G₁) := by
      unfold canonicalDegreeSortedList
      exact @Finset.pairwise_sort V Finset.univ (degreeKeyRel G₁)
        (Classical.decRel (degreeKeyRel G₁)) (degreeKeyRel_trans G₁)
        (degreeKeyRel_antisymm G₁ hinj₁) (degreeKeyRel_total G₁)
    refine hsort.imp fun {a b} hab ↦ ?_
    change ofLex (G₂.degreeNeighborhoodKey (e a)) ≤ ofLex (G₂.degreeNeighborhoodKey (e b))
    rw [e.degreeNeighborhoodKey_eq a, e.degreeNeighborhoodKey_eq b]; exact hab
  have hpair₂ : (canonicalDegreeSortedList G₂ hinj₂).Pairwise (degreeKeyRel G₂) := by
    unfold canonicalDegreeSortedList
    exact @Finset.pairwise_sort W Finset.univ (degreeKeyRel G₂)
      (Classical.decRel (degreeKeyRel G₂)) (degreeKeyRel_trans G₂)
      (degreeKeyRel_antisymm G₂ hinj₂) (degreeKeyRel_total G₂)
  exact @List.Perm.eq_of_pairwise' _ (degreeKeyRel G₂) (degreeKeyRel_antisymm G₂ hinj₂)
    _ _ hpair₁ hpair₂ hperm

/-- Equivariance of `SimpleGraph.canonicalDegreeLabeling` under graph isomorphisms: corresponding
vertices receive identical canonical `ℕ`-indices. -/
theorem canonicalDegreeLabeling_iso_eq [Fintype V] [Fintype W]
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (e : G₁ ≃g G₂) (hinj₁ : Function.Injective G₁.degreeNeighborhoodKey)
    (hinj₂ : Function.Injective G₂.degreeNeighborhoodKey) (u : V) :
    (canonicalDegreeLabeling G₂ hinj₂ (e u)).val = (canonicalDegreeLabeling G₁ hinj₁ u).val := by
  let i : Fin (Fintype.card V) := canonicalDegreeLabeling G₁ hinj₁ u
  let j : Fin (Fintype.card W) := ⟨i.val, (Fintype.card_congr e.toEquiv) ▸ i.isLt⟩
  have hmap := map_canonicalDegreeSortedList_iso e hinj₁ hinj₂
  have hsymm_j : (canonicalDegreeLabeling G₂ hinj₂).symm j = e u := by
    rw [canonicalDegreeLabeling_symm_apply]
    have hi_lt : i.val < ((canonicalDegreeSortedList G₁ hinj₁).map e).length := by
      rw [List.length_map, length_canonicalDegreeSortedList]; exact i.isLt
    have hj_lt : j.val < (canonicalDegreeSortedList G₂ hinj₂).length := by
      rw [length_canonicalDegreeSortedList]; exact j.isLt
    have hget : (canonicalDegreeSortedList G₂ hinj₂)[j.val]'hj_lt =
        ((canonicalDegreeSortedList G₁ hinj₁).map e)[i.val]'hi_lt := by
      simp only [j]
      refine List.getElem_of_eq hmap.symm ?_
    rw [hget, List.getElem_map]
    change e ((canonicalDegreeLabeling G₁ hinj₁).symm i) = e u; simp [i]
  have heq : canonicalDegreeLabeling G₂ hinj₂ (e u) = j := by
    rw [← hsymm_j, Equiv.apply_symm_apply]
  rw [heq]

/-- Exact shotgun `2`-reconstructability for finite graphs of extended diameter at most `2` whose
vertices have pairwise distinct degree neighborhoods. -/
theorem isExactShotgunReconstructable_two_of_ediam_le_two_of_unique_degreeNeighborhood
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (hd : G.ediam ≤ 2)
    (huniq : ∀ ⦃u v : V⦄, u ≠ v → ¬ G.SameDegreeNeighborhood u v) :
    G.IsExactShotgunReconstructable 2 := by
  classical
  rw [isExactShotgunReconstructable_iff]
  intro H hNH
  obtain ⟨e⟩ := isShotgunReconstructable_of_ediam_le hd H hNH
  have heid : ∀ v : V, e v = v := fun v ↦ by
    by_contra hne
    have h2 : H.degreeNeighborhood (e v) = G.degreeNeighborhood v := e.degreeNeighborhood_eq v
    have h3 : G.degreeNeighborhood (e v) = H.degreeNeighborhood (e v) :=
      ((sameNeighborhoods_iff _ _ _).mp hNH (e v)).degreeNeighborhood_eq le_rfl
    exact huniq hne (by rw [sameDegreeNeighborhood_iff, h3, h2])
  ext u v; rw [← e.map_adj_iff, heid u, heid v]

end CanonicalLabeling

end SimpleGraph

end

@[expose] public section

namespace SimpleGraph

open PaperLib.SimpleGraph (FiniteGraph RootedGraph RootedIso)

section DegreeNeighborhoods

variable {V W : Type*}

/-- Directed canonical degree-neighborhood lookup predicate: `H₁` contains a neighbor `y` of
`H₁.root` whose lexicographic degree-neighborhood key in `H₁` equals `H₂.root`'s key in `H₂`. -/
def canonicalDegreeReconstructDir (H₁ H₂ : RootedGraph) : Prop :=
  ∃ y : H₁.base.V,
    H₁.base.graph.degreeNeighborhoodKey y = H₂.base.graph.degreeNeighborhoodKey H₂.root ∧
      H₁.base.graph.Adj H₁.root y

/-- Constructive `r = 2` degree-neighborhood reconstructor from observed rooted `2`-balls
`N : V → RootedGraph` by matching lexicographic degree-neighborhood keys. -/
def canonicalDegreeReconstruct (N : V → RootedGraph) : SimpleGraph V where
  Adj u v := u ≠ v ∧ canonicalDegreeReconstructDir (N u) (N v) ∧
    canonicalDegreeReconstructDir (N v) (N u)
  symm := ⟨fun _ _ ⟨hne, h1, h2⟩ ↦ ⟨hne.symm, h2, h1⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Adjacency characterization of `SimpleGraph.canonicalDegreeReconstruct`. -/
@[simp]
lemma canonicalDegreeReconstruct_adj (N : V → RootedGraph) (u v : V) :
    (canonicalDegreeReconstruct N).Adj u v ↔
      u ≠ v ∧
        (∃ y : (N u).base.V,
          (N u).base.graph.degreeNeighborhoodKey y =
            (N v).base.graph.degreeNeighborhoodKey (N v).root ∧
          (N u).base.graph.Adj (N u).root y) ∧
        (∃ x : (N v).base.V,
          (N v).base.graph.degreeNeighborhoodKey x =
            (N u).base.graph.degreeNeighborhoodKey (N u).root ∧
          (N v).base.graph.Adj (N v).root x) :=
  Iff.rfl

/-- Constructive `r = 2` reconstructor referencing a single observed neighborhood `N v₀` (viewing
the entire graph when diameter is at most `2`) via lexicographic degree-neighborhood keys. -/
def canonicalDegreeReconstructAt (v₀ : V) (N : V → RootedGraph) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ (x y : (N v₀).base.V),
    (N v₀).base.graph.degreeNeighborhoodKey x =
      (N u).base.graph.degreeNeighborhoodKey (N u).root ∧
    (N v₀).base.graph.degreeNeighborhoodKey y =
      (N v).base.graph.degreeNeighborhoodKey (N v).root ∧
    (N v₀).base.graph.Adj x y
  symm := ⟨fun _ _ ⟨hne, x, y, hx, hy, hxy⟩ ↦ ⟨hne.symm, y, x, hy, hx, hxy.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Adjacency characterization of `SimpleGraph.canonicalDegreeReconstructAt`. -/
@[simp]
lemma canonicalDegreeReconstructAt_adj (v₀ : V) (N : V → RootedGraph) (u v : V) :
    (canonicalDegreeReconstructAt v₀ N).Adj u v ↔
      u ≠ v ∧ ∃ (x y : (N v₀).base.V),
        (N v₀).base.graph.degreeNeighborhoodKey x =
          (N u).base.graph.degreeNeighborhoodKey (N u).root ∧
        (N v₀).base.graph.degreeNeighborhoodKey y =
          (N v).base.graph.degreeNeighborhoodKey (N v).root ∧
        (N v₀).base.graph.Adj x y :=
  Iff.rfl

private def rootedIsoFullGraphOfEdiamLeTwo {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : RootedGraph} {v : V}
    (hd : G.ediam ≤ 2) (φ : RootedIso H ((FiniteGraph.ofSimpleGraph G).rootedBall 2 v)) :
    H.base.graph ≃g G :=
  φ.toIso.trans
    { toFun := Subtype.val
      invFun := fun w ↦ ⟨w, mem_closedBallFinset.mpr (edist_le_ediam.trans hd)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := fun {a b} ↦
        FiniteGraph.rootedBall_adj (FiniteGraph.ofSimpleGraph G) 2 v a b }

private lemma rootedIsoFullGraphOfEdiamLeTwo_root {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : RootedGraph} {v : V}
    (hd : G.ediam ≤ 2) (φ : RootedIso H ((FiniteGraph.ofSimpleGraph G).rootedBall 2 v)) :
    rootedIsoFullGraphOfEdiamLeTwo hd φ H.root = v :=
  congrArg Subtype.val φ.map_root

private lemma root_degreeNeighborhoodKey_eq_of_rootedIso {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : RootedGraph} {v : V}
    (φ : RootedIso H ((FiniteGraph.ofSimpleGraph G).rootedBall 2 v)) :
    H.base.graph.degreeNeighborhoodKey H.root = G.degreeNeighborhoodKey v := by
  obtain ⟨e, he, _⟩ := rootedBallIso_of_rootedIso φ
  rw [degreeNeighborhoodKey_def, degreeNeighborhoodKey_def,
    RootedBallIso.degreeNeighborhood_eq (by decide : 2 ≤ 2) ⟨e, he⟩]

/-- Matching canonical degree-neighborhood labels against `(N v₀).base.graph` coincides with
matching lexicographic degree-neighborhood keys under `G.ediam ≤ 2`. -/
theorem canonicalDegreeLabeling_key_eq_iff_of_ediam_le_two {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v₀ u : V} {N : V → RootedGraph}
    (hd : G.ediam ≤ 2) (hinjG : Function.Injective G.degreeNeighborhoodKey)
    (hinj₀ : Function.Injective (N v₀).base.graph.degreeNeighborhoodKey)
    (φ₀ : RootedIso (N v₀) ((FiniteGraph.ofSimpleGraph G).rootedBall 2 v₀))
    (φu : RootedIso (N u) ((FiniteGraph.ofSimpleGraph G).rootedBall 2 u))
    (x : (N v₀).base.V) :
    (canonicalDegreeLabeling (N v₀).base.graph hinj₀ x).val =
        (canonicalDegreeLabeling G hinjG u).val ↔
      (N v₀).base.graph.degreeNeighborhoodKey x =
        (N u).base.graph.degreeNeighborhoodKey (N u).root := by
  let e₀ := rootedIsoFullGraphOfEdiamLeTwo hd φ₀
  rw [← canonicalDegreeLabeling_iso_eq e₀ hinj₀ hinjG x, Fin.val_inj, Equiv.apply_eq_iff_eq]
  have h1 : G.degreeNeighborhoodKey (e₀ x) = (N v₀).base.graph.degreeNeighborhoodKey x :=
    Iso.degreeNeighborhoodKey_eq e₀ x
  have h2 : (N u).base.graph.degreeNeighborhoodKey (N u).root = G.degreeNeighborhoodKey u :=
    root_degreeNeighborhoodKey_eq_of_rootedIso φu
  rw [← hinjG.eq_iff, h1, h2]

/-- Correctness of `SimpleGraph.canonicalDegreeReconstruct`: whenever `G.ediam ≤ 2`, distinct
vertices of `G` have distinct degree neighborhoods, and each `N v` is rooted-isomorphic to the
closed `2`-ball of `G` around `v`, `canonicalDegreeReconstruct N = G`. -/
theorem canonicalDegreeReconstruct_eq_of_forall_isIso {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {N : V → RootedGraph} (hd : G.ediam ≤ 2)
    (huniq : ∀ ⦃u v : V⦄, u ≠ v → ¬ G.SameDegreeNeighborhood u v)
    (hN : ∀ v : V, (N v).IsIso ((FiniteGraph.ofSimpleGraph G).rootedBall 2 v)) :
    canonicalDegreeReconstruct N = G := by
  have hinj : Function.Injective G.degreeNeighborhoodKey :=
    (injective_degreeNeighborhoodKey_iff G).mpr huniq
  have φ : ∀ v : V, RootedIso (N v) ((FiniteGraph.ofSimpleGraph G).rootedBall 2 v) :=
    fun v ↦ Classical.choice (RootedGraph.isIso_iff.mp (hN v))
  have hdir_fwd : ∀ ⦃a b : V⦄, canonicalDegreeReconstructDir (N a) (N b) → G.Adj a b := by
    rintro a b ⟨y, hykey, hyadj⟩
    let ea := rootedIsoFullGraphOfEdiamLeTwo hd (φ a)
    have hkey : G.degreeNeighborhoodKey (ea y) = G.degreeNeighborhoodKey b := by
      have h1 : G.degreeNeighborhoodKey (ea y) = (N a).base.graph.degreeNeighborhoodKey y :=
        Iso.degreeNeighborhoodKey_eq ea y
      have h2 : (N b).base.graph.degreeNeighborhoodKey (N b).root = G.degreeNeighborhoodKey b :=
        root_degreeNeighborhoodKey_eq_of_rootedIso (φ b)
      exact h1.trans (hykey.trans h2)
    have hyb : ea y = b := hinj hkey
    have hadj : G.Adj (ea (N a).root) (ea y) := ea.map_rel_iff.mpr hyadj
    rwa [rootedIsoFullGraphOfEdiamLeTwo_root hd (φ a), hyb] at hadj
  have hdir_bwd : ∀ ⦃a b : V⦄, G.Adj a b → canonicalDegreeReconstructDir (N a) (N b) := by
    intro a b hab
    let ea := rootedIsoFullGraphOfEdiamLeTwo hd (φ a)
    let y := ea.symm b
    have hyb : ea y = b := ea.apply_symm_apply b
    refine ⟨y, ?_, ?_⟩
    · have h1 : G.degreeNeighborhoodKey (ea y) = (N a).base.graph.degreeNeighborhoodKey y :=
        Iso.degreeNeighborhoodKey_eq ea y
      have h2 : (N b).base.graph.degreeNeighborhoodKey (N b).root = G.degreeNeighborhoodKey b :=
        root_degreeNeighborhoodKey_eq_of_rootedIso (φ b)
      exact h1.symm.trans (by rw [hyb, h2])
    · rw [← ea.map_rel_iff, rootedIsoFullGraphOfEdiamLeTwo_root hd (φ a), hyb]; exact hab
  ext u v
  rw [canonicalDegreeReconstruct_adj]
  exact ⟨fun ⟨_, h1, _⟩ ↦ hdir_fwd h1, fun huv ↦ ⟨huv.ne, hdir_bwd huv, hdir_bwd huv.symm⟩⟩

/-- Correctness of `SimpleGraph.canonicalDegreeReconstructAt` at any base vertex `v₀ : V` whenever
`G.ediam ≤ 2`, distinct vertices of `G` have distinct degree neighborhoods, and each `N v` is
rooted-isomorphic to the closed `2`-ball of `G` around `v`. -/
theorem canonicalDegreeReconstructAt_eq_of_forall_isIso {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v₀ : V} {N : V → RootedGraph} (hd : G.ediam ≤ 2)
    (huniq : ∀ ⦃u v : V⦄, u ≠ v → ¬ G.SameDegreeNeighborhood u v)
    (hN : ∀ v : V, (N v).IsIso ((FiniteGraph.ofSimpleGraph G).rootedBall 2 v)) :
    canonicalDegreeReconstructAt v₀ N = G := by
  have hinj : Function.Injective G.degreeNeighborhoodKey :=
    (injective_degreeNeighborhoodKey_iff G).mpr huniq
  have φ : ∀ v : V, RootedIso (N v) ((FiniteGraph.ofSimpleGraph G).rootedBall 2 v) :=
    fun v ↦ Classical.choice (RootedGraph.isIso_iff.mp (hN v))
  let e₀ := rootedIsoFullGraphOfEdiamLeTwo hd (φ v₀)
  ext u v
  rw [canonicalDegreeReconstructAt_adj]
  constructor
  · rintro ⟨_, x, y, hx, hy, hxy⟩
    have hxkey : G.degreeNeighborhoodKey (e₀ x) = G.degreeNeighborhoodKey u := by
      have h1 : G.degreeNeighborhoodKey (e₀ x) = (N v₀).base.graph.degreeNeighborhoodKey x :=
        Iso.degreeNeighborhoodKey_eq e₀ x
      have h2 : (N u).base.graph.degreeNeighborhoodKey (N u).root = G.degreeNeighborhoodKey u :=
        root_degreeNeighborhoodKey_eq_of_rootedIso (φ u)
      exact h1.trans (hx.trans h2)
    have hykey : G.degreeNeighborhoodKey (e₀ y) = G.degreeNeighborhoodKey v := by
      have h1 : G.degreeNeighborhoodKey (e₀ y) = (N v₀).base.graph.degreeNeighborhoodKey y :=
        Iso.degreeNeighborhoodKey_eq e₀ y
      have h2 : (N v).base.graph.degreeNeighborhoodKey (N v).root = G.degreeNeighborhoodKey v :=
        root_degreeNeighborhoodKey_eq_of_rootedIso (φ v)
      exact h1.trans (hy.trans h2)
    rw [← hinj hxkey, ← hinj hykey]
    exact e₀.map_rel_iff.mpr hxy
  · intro huv
    refine ⟨huv.ne, e₀.symm u, e₀.symm v, ?_, ?_, ?_⟩
    · have h1 : G.degreeNeighborhoodKey (e₀ (e₀.symm u)) =
          (N v₀).base.graph.degreeNeighborhoodKey (e₀.symm u) :=
        Iso.degreeNeighborhoodKey_eq e₀ (e₀.symm u)
      have h2 : (N u).base.graph.degreeNeighborhoodKey (N u).root = G.degreeNeighborhoodKey u :=
        root_degreeNeighborhoodKey_eq_of_rootedIso (φ u)
      exact h1.symm.trans (by rw [e₀.apply_symm_apply, h2])
    · have h1 : G.degreeNeighborhoodKey (e₀ (e₀.symm v)) =
          (N v₀).base.graph.degreeNeighborhoodKey (e₀.symm v) :=
        Iso.degreeNeighborhoodKey_eq e₀ (e₀.symm v)
      have h2 : (N v).base.graph.degreeNeighborhoodKey (N v).root = G.degreeNeighborhoodKey v :=
        root_degreeNeighborhoodKey_eq_of_rootedIso (φ v)
      exact h1.symm.trans (by rw [e₀.apply_symm_apply, h2])
    · rw [← e₀.map_rel_iff, e₀.apply_symm_apply, e₀.apply_symm_apply]; exact huv

/-- Exact shotgun `3`-reconstructability for finite graphs whose vertices have pairwise distinct
degree neighborhoods. -/
theorem isExactShotgunReconstructable_three_of_unique_degreeNeighborhood
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (huniq : ∀ ⦃u v : V⦄, u ≠ v → ¬ G.SameDegreeNeighborhood u v) :
    G.IsExactShotgunReconstructable 3 :=
  isExactShotgunReconstructable_of_pairwise_not_rootedBallIso (by decide : 1 ≤ 3) fun _ _ hne ↦
    not_rootedBallIso_two_of_ne_degreeNeighborhood fun heq ↦ huniq hne heq

/-- Vertex `v` is the **unique universal center** of its closed `1`-ball in `G` if `v` is the
only vertex in `G.metricBall v 1` adjacent to every other vertex in `G.metricBall v 1`. -/
def HasUniqueUniversalCenter (G : SimpleGraph V) (v : V) : Prop :=
  ∀ w ∈ G.metricBall v 1, (∀ z ∈ G.metricBall v 1, z ≠ w → G.Adj w z) ↔ w = v

/-- Definitional expansion of `SimpleGraph.HasUniqueUniversalCenter`. -/
lemma hasUniqueUniversalCenter_def (G : SimpleGraph V) (v : V) :
    G.HasUniqueUniversalCenter v =
      (∀ w ∈ G.metricBall v 1, (∀ z ∈ G.metricBall v 1, z ≠ w → G.Adj w z) ↔ w = v) :=
  rfl

/-- Characterization of `SimpleGraph.HasUniqueUniversalCenter` via non-adjacent neighbor pairs. -/
lemma hasUniqueUniversalCenter_iff (G : SimpleGraph V) (v : V) :
    G.HasUniqueUniversalCenter v ↔
      ∀ w : V, G.Adj v w → ∃ z : V, G.Adj v z ∧ z ≠ w ∧ ¬ G.Adj w z := by
  constructor
  · intro h w hvw
    have hnot : ¬ ∀ z ∈ G.metricBall v 1, z ≠ w → G.Adj w z := fun hall ↦
      hvw.ne.symm ((h w (mem_metricBall_of_adj le_rfl hvw)).mp hall)
    push Not at hnot
    obtain ⟨z, hz_ball, hzw, hnadj⟩ := hnot
    have hzv : z ≠ v := by rintro rfl; exact hnadj hvw.symm
    rw [mem_metricBall_iff, Nat.cast_one, edist_le_one_iff_adj_or_eq] at hz_ball
    exact ⟨z, hz_ball.resolve_right hzv.symm, hzw, hnadj⟩
  · intro h w hw_ball
    refine ⟨fun hall ↦ ?_, ?_⟩
    · by_contra hwv
      rw [mem_metricBall_iff, Nat.cast_one, edist_le_one_iff_adj_or_eq] at hw_ball
      obtain ⟨z, hvz, hzw, hnadj⟩ := h w (hw_ball.resolve_right (Ne.symm hwv))
      exact hnadj (hall z (mem_metricBall_of_adj le_rfl hvz) hzw)
    · rintro rfl z hz_ball hzv
      rw [mem_metricBall_iff, Nat.cast_one, edist_le_one_iff_adj_or_eq] at hz_ball
      exact hz_ball.resolve_right hzv.symm

private lemma universal_center_eq_of_induce_iso {G₁ : SimpleGraph V} {v₁ : V}
    {G₂ : SimpleGraph W} {v₂ : W}
    (φ : G₁.induce (G₁.metricBall v₁ 1) ≃g G₂.induce (G₂.metricBall v₂ 1))
    (h₂ : G₂.HasUniqueUniversalCenter v₂) :
    (φ ⟨v₁, G₁.self_mem_metricBall v₁ 1⟩ : W) = v₂ := by
  let u : G₂.metricBall v₂ 1 := φ ⟨v₁, G₁.self_mem_metricBall v₁ 1⟩
  refine (h₂ u.1 u.2).mp fun z hz_ball hzu ↦ ?_
  let z' : G₂.metricBall v₂ 1 := ⟨z, hz_ball⟩
  let x' : G₁.metricBall v₁ 1 := φ.symm z'
  have hxv : x'.1 ≠ v₁ := fun hxeq ↦ by
    have hxsub : x' = ⟨v₁, G₁.self_mem_metricBall v₁ 1⟩ := Subtype.ext hxeq
    have hzsub : z' = u := by
      calc z' = φ (φ.symm z') := (φ.apply_symm_apply z').symm
        _ = φ x' := rfl
        _ = φ ⟨v₁, G₁.self_mem_metricBall v₁ 1⟩ := congrArg φ hxsub
    exact hzu (congrArg Subtype.val hzsub)
  have hax : G₁.Adj v₁ x'.1 := by
    have hx_ball := x'.2
    rw [mem_metricBall_iff, Nat.cast_one, edist_le_one_iff_adj_or_eq] at hx_ball
    exact hx_ball.resolve_right hxv.symm
  have hadj : (G₂.induce (G₂.metricBall v₂ 1)).Adj u (φ x') := φ.map_rel_iff.mpr hax
  exact (by simpa only [x', φ.apply_symm_apply] using hadj :
    (G₂.induce (G₂.metricBall v₂ 1)).Adj u z')

/-- An unrooted isomorphism between closed `1`-balls forces rooted `1`-ball isomorphism whenever at
least one of the two centers is a unique universal center. -/
theorem rootedBallIso_one_of_iso_of_hasUniqueUniversalCenter
    {G₁ : SimpleGraph V} {v₁ : V} {G₂ : SimpleGraph W} {v₂ : W}
    (hc : G₁.HasUniqueUniversalCenter v₁ ∨ G₂.HasUniqueUniversalCenter v₂)
    (hiso : Nonempty (G₁.induce (G₁.metricBall v₁ 1) ≃g G₂.induce (G₂.metricBall v₂ 1))) :
    RootedBallIso G₁ v₁ G₂ v₂ 1 := by
  obtain ⟨e⟩ := hiso
  rcases hc with h₁ | h₂
  · exact ((rootedBallIso_iff _ _ _ _ _).mpr
      ⟨e.symm, universal_center_eq_of_induce_iso e.symm h₁⟩).symm
  · exact (rootedBallIso_iff _ _ _ _ _).mpr ⟨e, universal_center_eq_of_induce_iso e h₂⟩

/-- Global graph isomorphisms preserve `SimpleGraph.HasUniqueUniversalCenter`. -/
theorem Iso.hasUniqueUniversalCenter_iff {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (e : G₁ ≃g G₂) (v : V) :
    G₁.HasUniqueUniversalCenter v ↔ G₂.HasUniqueUniversalCenter (e v) := by
  rw [SimpleGraph.hasUniqueUniversalCenter_iff, SimpleGraph.hasUniqueUniversalCenter_iff]
  constructor
  · intro h w hvw
    have hvw' : G₁.Adj v (e.symm w) :=
      e.map_rel_iff.mp (by simpa [e.apply_symm_apply] using hvw)
    obtain ⟨z, hvz, hzw, hnadj⟩ := h (e.symm w) hvw'
    exact ⟨e z, e.map_rel_iff.mpr hvz,
      fun heq ↦ hzw (by simpa using congrArg e.symm heq),
      fun hadj ↦ hnadj (e.map_rel_iff.mp (by simpa [e.apply_symm_apply] using hadj))⟩
  · intro h w hvw
    obtain ⟨z, hvz, hzw, hnadj⟩ := h (e w) (e.map_rel_iff.mpr hvw)
    exact ⟨e.symm z, e.map_rel_iff.mp (by simpa [e.apply_symm_apply] using hvz),
      fun heq ↦ hzw (by simpa using congrArg e heq),
      fun hadj ↦ hnadj (by simpa [e.apply_symm_apply] using e.map_rel_iff.mpr hadj)⟩

end DegreeNeighborhoods

end SimpleGraph
