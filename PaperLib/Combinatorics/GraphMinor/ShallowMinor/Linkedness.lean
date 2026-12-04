module

public import PaperLib.Combinatorics.GraphMinor.ShallowMinor.Brambles
public import PaperLib.Combinatorics.SimpleGraph.MetricBall

import TauCeti.Combinatorics.SimpleGraph.Connectivity.Menger

/-!
# Depth-$r$ $k$-Linked Sets and Well-Linked Sets

This module develops bounded-depth linkedness and well-linkedness invariants on `SimpleGraph`:

1. **Depth-`r` `k`-linked sets (`PaperLib.SimpleGraph.IsShallowLinkedSet`,
   `PaperLib.SimpleGraph.shallowLinkedness`)**: sets `S` where avoiding fewer than `k` vertices
   leaves a connected radius-`≤ r` subset capturing strictly more than half of `S`, together with
   the induced metric-ball equivalence for finite radii (`isShallowLinkedSet_nat_iff_metricBall`),
   monotonicity, and isomorphism invariance.
2. **Depth-`r` well-linked sets (`PaperLib.SimpleGraph.IsShallowWellLinked`,
   `PaperLib.SimpleGraph.shallowWellLinkedness`)**: sets `S` admitting length-`≤ r` paths in
   `G - Y` between equal-sized `A, B ⊆ S` whenever `Y.ncard < A.ncard`, walk/distance
   characterizations, and Menger's vertex-disjoint path equivalence at `r = ⊤`
   (`isShallowWellLinked_top_iff_disjoint_paths`).

## Main definitions

* `PaperLib.SimpleGraph.IsShallowLinkedSet`, `PaperLib.SimpleGraph.shallowLinkedness`.
* `PaperLib.SimpleGraph.IsShallowWellLinked`, `PaperLib.SimpleGraph.shallowWellLinkedness`.

## Main results

* `PaperLib.SimpleGraph.isShallowLinkedSet_nat_iff_metricBall`,
  `PaperLib.SimpleGraph.connected_and_radius_le_image_metricBall_induce`,
  `PaperLib.SimpleGraph.subset_image_metricBall_induce_of_radius_le`.
* `PaperLib.SimpleGraph.isShallowWellLinked_top_iff_disjoint_paths`,
  `PaperLib.SimpleGraph.isShallowWellLinked_nat_iff_edist`.

## References

* Christian Wulff-Nilsen, *Separator Theorems for Minor-Free and Shallow Minor-Free Graphs with
  Applications*, 2011 IEEE 52nd Annual Symposium on Foundations of Computer Science (FOCS 2011),
  37–46, DOI: 10.1109/focs.2011.15.
* Zdeněk Dvořák and Sergey Norin, *Strongly Sublinear Separators and Polynomial Expansion*,
  SIAM Journal on Discrete Mathematics 30 (2016), no. 2, 1095–1101,
  DOI: 10.1137/15M1017569.
* Neil Robertson and P. D. Seymour, *Graph minors. X. Obstructions to tree-decomposition*,
  Journal of Combinatorial Theory, Series B 52 (1991), no. 2, 153–190,
  DOI: 10.1016/0095-8956(91)90061-n.
* Jaroslav Nešetřil and Patrice Ossona de Mendez, *Sparsity: Graphs, Structures, and Algorithms*,
  Springer, 2012, DOI: 10.1007/978-3-642-27875-4.
* Reinhard Diestel, *Graph Theory* (5th ed.), Springer, 2017, DOI: 10.1007/978-3-662-53622-3.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### Private metric helpers -/

section LinkedHelpers

variable {U W V : Type*}

private lemma radius_anti_linked {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) :
    G₂.radius ≤ G₁.radius := by
  cases isEmpty_or_nonempty V with
  | inl _ => rw [radius_eq_top_of_isEmpty, radius_eq_top_of_isEmpty]
  | inr _ =>
    obtain ⟨u, hu⟩ := G₁.exists_eccent_eq_radius
    refine G₂.radius_le_eccent.trans ((G₂.eccent_le_iff u G₁.radius).mpr fun v ↦ ?_)
    exact (edist_anti h).trans (G₁.edist_le_eccent.trans hu.le)

private lemma iso_radius_eq_linked {G : SimpleGraph U} {H : SimpleGraph W} (e : G ≃g H) :
    G.radius = H.radius := by
  cases isEmpty_or_nonempty U with
  | inl _ =>
    have : IsEmpty W := e.symm.isEmpty
    rw [radius_eq_top_of_isEmpty, radius_eq_top_of_isEmpty]
  | inr _ =>
    have : Nonempty W := ⟨e (Classical.arbitrary U)⟩
    refine le_antisymm ?_ ?_
    · obtain ⟨w, hw⟩ := H.exists_eccent_eq_radius
      refine G.radius_le_eccent.trans ((G.eccent_le_iff (e.symm w) H.radius).mpr fun x ↦ ?_)
      simpa [← hw, ← e.edist_eq (e.symm w) x] using H.edist_le_eccent (u := w) (v := e x)
    · obtain ⟨u, hu⟩ := G.exists_eccent_eq_radius
      refine H.radius_le_eccent.trans ((H.eccent_le_iff (e u) G.radius).mpr fun y ↦ ?_)
      simpa [← hu, ← e.symm.edist_eq (e u) y] using G.edist_le_eccent (u := u) (v := e.symm y)

private lemma edist_start_le_length_of_mem_support {H : SimpleGraph V} {u v z : V}
    (p : H.Walk u v) (hz : z ∈ p.support) : H.edist u z ≤ p.length := by
  induction p with
  | nil =>
    rw [Walk.support_nil, List.mem_singleton] at hz; subst hz; simp
  | @cons a b c hab q ih =>
    rw [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hzq
    · simp
    · calc H.edist a z ≤ H.edist a b + H.edist b z := H.edist_triangle
        _ ≤ 1 + (q.length : ℕ∞) := add_le_add (edist_eq_one_iff_adj.mpr hab).le (ih hzq)
        _ = ((Walk.cons hab q).length : ℕ∞) := by
          simp only [Walk.length_cons, Nat.cast_add, Nat.cast_one, add_comm]

private def induceIsoImage {G : SimpleGraph V} {s : Set V} (t : Set s) :
    (G.induce s).induce t ≃g G.induce (Subtype.val '' t) where
  toFun x := ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
  invFun y := ⟨⟨y.1, y.2.choose_spec.2 ▸ y.2.choose.2⟩, by
    have hy : y.2.choose = ⟨y.1, y.2.choose_spec.2 ▸ y.2.choose.2⟩ :=
      Subtype.ext y.2.choose_spec.2
    exact hy ▸ y.2.choose_spec.1⟩
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
  map_rel_iff' := Iff.rfl

end LinkedHelpers

/-! ### Depth-r k-Linked Sets and Linkedness -/

section ShallowLinkedness

variable {W V : Type*}

/-- A vertex subset `S : Set V` is *depth-`r` `k`-linked* in a graph `G` if for every vertex set
`X` with `X.encard < k`, there is a connected subset `U` in `G - X` of induced radius at most `r`
satisfying `S.encard < 2 * (U ∩ S).encard`. -/
@[expose]
def IsShallowLinkedSet (G : SimpleGraph V) (r : ℕ∞) (k : ℕ) (S : Set V) : Prop :=
  ∀ X : Set V, X.encard < k →
    ∃ U : Set V, Disjoint U X ∧ (G.induce U).Connected ∧ (G.induce U).radius ≤ r ∧
      S.encard < 2 * (U ∩ S).encard

lemma isShallowLinkedSet_def (G : SimpleGraph V) (r : ℕ∞) (k : ℕ) (S : Set V) :
    IsShallowLinkedSet G r k S =
      (∀ X : Set V, X.encard < k →
        ∃ U : Set V, Disjoint U X ∧ (G.induce U).Connected ∧ (G.induce U).radius ≤ r ∧
          S.encard < 2 * (U ∩ S).encard) := rfl

@[grind =]
lemma isShallowLinkedSet_iff {G : SimpleGraph V} {r : ℕ∞} {k : ℕ} {S : Set V} :
    IsShallowLinkedSet G r k S ↔
      ∀ X : Set V, X.encard < k →
        ∃ U : Set V, Disjoint U X ∧ (G.induce U).Connected ∧ (G.induce U).radius ≤ r ∧
          S.encard < 2 * (U ∩ S).encard := Iff.rfl

/-- Characterization of `PaperLib.SimpleGraph.IsShallowLinkedSet` for finite sets `S` using
integer division `S.ncard / 2`. -/
theorem isShallowLinkedSet_iff_ncard_div_two {G : SimpleGraph V} {r : ℕ∞} {k : ℕ} {S : Set V}
    (hS : S.Finite) :
    IsShallowLinkedSet G r k S ↔
      ∀ X : Set V, X.encard < k →
        ∃ U : Set V, Disjoint U X ∧ (G.induce U).Connected ∧ (G.induce U).radius ≤ r ∧
          S.ncard / 2 < (U ∩ S).ncard := by
  simp only [isShallowLinkedSet_iff]
  refine forall₂_congr fun X _ ↦ exists_congr fun U ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hUS : (U ∩ S).Finite := hS.inter_of_right U
  rw [← hS.cast_ncard_eq, ← hUS.cast_ncard_eq]
  norm_cast
  omega

/-- Characterization of `PaperLib.SimpleGraph.IsShallowLinkedSet` for finite sets `S` using real
division `(S.ncard : ℝ) / 2`. -/
theorem isShallowLinkedSet_iff_real_div_two {G : SimpleGraph V} {r : ℕ∞} {k : ℕ} {S : Set V}
    (hS : S.Finite) :
    IsShallowLinkedSet G r k S ↔
      ∀ X : Set V, X.encard < k →
        ∃ U : Set V, Disjoint U X ∧ (G.induce U).Connected ∧ (G.induce U).radius ≤ r ∧
          (S.ncard : ℝ) / 2 < ((U ∩ S).ncard : ℝ) := by
  simp only [isShallowLinkedSet_iff]
  refine forall₂_congr fun X _ ↦ exists_congr fun U ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hUS : (U ∩ S).Finite := hS.inter_of_right U
  rw [← hS.cast_ncard_eq, ← hUS.cast_ncard_eq]
  have hcast :
      ((S.ncard : ℕ∞) < 2 * ((U ∩ S).ncard : ℕ∞)) ↔ S.ncard < 2 * (U ∩ S).ncard := by
    norm_cast
  rw [hcast]
  constructor <;> intro h
  · have h' : (S.ncard : ℝ) < 2 * ((U ∩ S).ncard : ℝ) := by exact_mod_cast h
    linarith
  · exact_mod_cast (by linarith : (S.ncard : ℝ) < 2 * ((U ∩ S).ncard : ℝ))

/-- Every set `S` is depth-`r` `0`-linked in any graph `G`. -/
theorem isShallowLinkedSet_zero (G : SimpleGraph V) (r : ℕ∞) (S : Set V) :
    IsShallowLinkedSet G r 0 S := fun _ h ↦ (not_lt_zero h).elim

/-- Every singleton `{v}` is depth-`r` `1`-linked in any graph `G`. -/
theorem isShallowLinkedSet_singleton_one (G : SimpleGraph V) (r : ℕ∞) (v : V) :
    IsShallowLinkedSet G r 1 {v} := by
  intro X hX
  have hX0 : X = ∅ := Set.encard_eq_zero.mp ((Order.lt_one_iff).mp (by simpa using hX))
  subst hX0
  refine ⟨{v}, by simp, (connected_iff _).mpr ⟨Preconnected.of_subsingleton, ⟨⟨v, rfl⟩⟩⟩, ?_,
    by norm_num⟩
  rw [radius_eq_zero_iff.mpr ⟨⟨⟨v, rfl⟩⟩, inferInstance⟩]
  exact zero_le

/-- Any depth-`r` `k`-linked set `S` satisfies `(k : ℕ∞) ≤ S.encard`. -/
theorem IsShallowLinkedSet.le_encard {G : SimpleGraph V} {r : ℕ∞} {k : ℕ} {S : Set V}
    (h : IsShallowLinkedSet G r k S) : (k : ℕ∞) ≤ S.encard := by
  by_contra! hlt
  obtain ⟨U, hdisj, -, -, hhalf⟩ := h S hlt
  rw [hdisj.inter_eq, Set.encard_empty, mul_zero] at hhalf
  exact not_lt_zero hhalf

/-- Any depth-`r` `k`-linked set `S` satisfies `k ≤ S.ncard`. -/
theorem IsShallowLinkedSet.le_ncard {G : SimpleGraph V} {r : ℕ∞} {k : ℕ} {S : Set V}
    (h : IsShallowLinkedSet G r k S) : k ≤ S.ncard := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Nat.zero_le _
  · obtain ⟨U, -, -, -, hhalf⟩ := h ∅ (by simpa using hk)
    have hfin : S.Finite := Set.encard_lt_top_iff.mp (lt_of_lt_of_le hhalf le_top)
    have hle : (k : ℕ∞) ≤ S.encard := h.le_encard
    rwa [← hfin.cast_ncard_eq, Nat.cast_le] at hle

/-- Any depth-`r` `k`-linked set in a finite graph on `V` satisfies `k ≤ Nat.card V`. -/
theorem IsShallowLinkedSet.le_natCard [Finite V] {G : SimpleGraph V} {r : ℕ∞} {k : ℕ}
    {S : Set V} (h : IsShallowLinkedSet G r k S) : k ≤ Nat.card V :=
  h.le_ncard.trans ((Set.ncard_le_ncard (Set.subset_univ S) Set.finite_univ).trans
    (by rw [Set.ncard_univ]))

/-- Monotonicity of `PaperLib.SimpleGraph.IsShallowLinkedSet` in the radius bound `r`. -/
theorem IsShallowLinkedSet.mono_radius {G : SimpleGraph V} {r₁ r₂ : ℕ∞} {k : ℕ} {S : Set V}
    (h : IsShallowLinkedSet G r₁ k S) (hr : r₁ ≤ r₂) : IsShallowLinkedSet G r₂ k S := fun X hX ↦
  let ⟨U, hd, hc, hr₁, hs⟩ := h X hX; ⟨U, hd, hc, hr₁.trans hr, hs⟩

/-- Downward monotonicity of `PaperLib.SimpleGraph.IsShallowLinkedSet` in the linkedness order
`k`. -/
theorem IsShallowLinkedSet.mono_order {G : SimpleGraph V} {r : ℕ∞} {k₁ k₂ : ℕ} {S : Set V}
    (h : IsShallowLinkedSet G r k₂ S) (hk : k₁ ≤ k₂) : IsShallowLinkedSet G r k₁ S :=
  fun X hX ↦ h X (lt_of_lt_of_le hX (Nat.cast_le.mpr hk))

/-- Monotonicity of `PaperLib.SimpleGraph.IsShallowLinkedSet` under spanning supergraphs
`G₁ ≤ G₂`. -/
theorem IsShallowLinkedSet.mono_graph {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) {r : ℕ∞} {k : ℕ}
    {S : Set V} (h : IsShallowLinkedSet G₁ r k S) : IsShallowLinkedSet G₂ r k S := fun X hX ↦
  let ⟨U, hd, hc, hr, hs⟩ := h X hX
  let hind : G₁.induce U ≤ G₂.induce U := fun _ _ hadj ↦ hle hadj
  ⟨U, hd, hc.mono hind, (radius_anti_linked hind).trans hr, hs⟩

private lemma Iso.isShallowLinkedSet_imp {G₁ : SimpleGraph W} {G₂ : SimpleGraph V} (e : G₁ ≃g G₂)
    {r : ℕ∞} {k : ℕ} {S : Set W} (h : IsShallowLinkedSet G₁ r k S) :
    IsShallowLinkedSet G₂ r k (e '' S) := by
  intro X₂ hX₂
  have hX₁ : (e.symm '' X₂).encard < k := by rwa [e.symm.injective.encard_image]
  obtain ⟨U₁, hdisj, hconn, hrad, hhalf⟩ := h (e.symm '' X₂) hX₁
  let φ : G₁.induce U₁ ≃g G₂.induce (e '' U₁) :=
    { toEquiv := Equiv.Set.image e U₁ e.injective, map_rel_iff' := e.map_rel_iff }
  refine ⟨e '' U₁, Set.disjoint_left.mpr ?_, φ.connected_iff.mp hconn,
    (iso_radius_eq_linked φ).symm ▸ hrad, ?_⟩
  · rintro _ ⟨x, hxU, rfl⟩ hxX
    exact Set.disjoint_left.mp hdisj hxU ⟨e x, hxX, e.symm_apply_apply x⟩
  · rwa [← Set.image_inter e.injective, e.injective.encard_image, e.injective.encard_image]

/-- Graph isomorphism invariance of `PaperLib.SimpleGraph.IsShallowLinkedSet`. -/
theorem Iso.isShallowLinkedSet_iff {G₁ : SimpleGraph W} {G₂ : SimpleGraph V} (e : G₁ ≃g G₂)
    (r : ℕ∞) (k : ℕ) {S : Set W} :
    IsShallowLinkedSet G₁ r k S ↔ IsShallowLinkedSet G₂ r k (e '' S) :=
  ⟨Iso.isShallowLinkedSet_imp e, fun h ↦ by
    simpa [Set.image_image] using Iso.isShallowLinkedSet_imp e.symm h⟩

/-- Every closed `n`-ball `U = Subtype.val '' ((G.induce Xᶜ).metricBall v n)` in `G - X` is disjoint
from `X`, induces a connected subgraph of `G`, and has induced radius at most `n`. -/
theorem connected_and_radius_le_image_metricBall_induce (G : SimpleGraph V) (X : Set V)
    (v : (Xᶜ : Set V)) (n : ℕ) :
    let U : Set V := Subtype.val '' ((G.induce Xᶜ).metricBall v n)
    Disjoint U X ∧ (G.induce U).Connected ∧ (G.induce U).radius ≤ n := by
  classical
  let H := G.induce Xᶜ
  let B := H.metricBall v n
  let U := Subtype.val '' B
  have hdisj : Disjoint U X := Set.disjoint_left.mpr (by rintro _ ⟨w, _, rfl⟩ hwX; exact w.2 hwX)
  have hwalk : ∀ y (hy : y ∈ B), ∃ p : (H.induce B).Walk ⟨v, H.self_mem_metricBall v n⟩ ⟨y, hy⟩,
      p.length ≤ n := by
    intro y hy
    obtain ⟨p, hp⟩ := mem_metricBall_iff_exists_walk.mp hy
    have hsupp : ∀ z ∈ p.support, z ∈ B := fun z hz ↦
      (edist_start_le_length_of_mem_support p hz).trans (Nat.cast_le.mpr hp)
    refine ⟨p.induce B hsupp, ?_⟩
    have hlen := congrArg Walk.length (Walk.map_induce p hsupp)
    rw [Walk.length_map] at hlen
    exact hlen ▸ hp
  have hvB : v ∈ B := H.self_mem_metricBall v n
  have hconnB : (H.induce B).Connected := by
    refine (connected_iff (H.induce B)).mpr ⟨fun a b ↦ ?_, ⟨⟨v, hvB⟩⟩⟩
    obtain ⟨pa, _⟩ := hwalk a.1 a.2
    obtain ⟨pb, _⟩ := hwalk b.1 b.2
    exact (pa.reachable.symm).trans pb.reachable
  let e : H.induce B ≃g G.induce U := induceIsoImage B
  have hradU : (G.induce U).radius ≤ n := by
    refine (radius_induce_le_nat_iff (B := U) ⟨v.1, v, hvB, rfl⟩).mpr
      ⟨v.1, ⟨v, hvB, rfl⟩, fun y hy ↦ ?_⟩
    obtain ⟨w, hwB, rfl⟩ := hy
    obtain ⟨pw, hpw⟩ := hwalk w hwB
    have hed : (H.induce B).edist ⟨v, hvB⟩ ⟨w, hwB⟩ ≤ n :=
      pw.edist_le.trans (Nat.cast_le.mpr hpw)
    have hev : e ⟨v, hvB⟩ = ⟨v.1, ⟨v, hvB, rfl⟩⟩ := rfl
    have hew : e ⟨w, hwB⟩ = ⟨w.1, ⟨w, hwB, rfl⟩⟩ := rfl
    rwa [← hev, ← hew, e.edist_eq]
  exact ⟨hdisj, e.connected_iff.mp hconnB, hradU⟩

/-- Every connected subset `U` in `G - X` of induced radius at most `n : ℕ` lies inside the closed
`n`-ball in `G - X` centered at a radius center `v ∈ U`. -/
theorem subset_image_metricBall_induce_of_radius_le {G : SimpleGraph V} {X U : Set V} {n : ℕ}
    (hdisj : Disjoint U X) (hconn : (G.induce U).Connected)
    (hrad : (G.induce U).radius ≤ (n : ℕ∞)) :
    ∃ (v : V) (hv : v ∉ X), v ∈ U ∧ U ⊆ Subtype.val '' ((G.induce Xᶜ).metricBall ⟨v, hv⟩ n) := by
  have hUne : U.Nonempty := let ⟨⟨u, hu⟩⟩ := hconn.nonempty; ⟨u, hu⟩
  obtain ⟨v, hvU, hdist⟩ := (radius_induce_le_nat_iff hUne).mp hrad
  have hUX : U ⊆ Xᶜ := Set.subset_compl_iff_disjoint_right.mpr hdisj
  refine ⟨v, hUX hvU, hvU, fun y hyU ↦ ⟨⟨y, hUX hyU⟩, ?_, rfl⟩⟩
  exact ((G.induceHomOfLE hUX).toHom.edist_le ⟨v, hvU⟩ ⟨y, hyU⟩).trans (hdist y hyU)

/-- For finite radii `n : ℕ`, depth-`n` `k`-linkedness is equivalent to capturing strictly more than
half of `S` in some closed `n`-ball in `G - X`. -/
theorem isShallowLinkedSet_nat_iff_metricBall {G : SimpleGraph V} {n k : ℕ} {S : Set V} :
    IsShallowLinkedSet G n k S ↔
      ∀ X : Set V, X.encard < k →
        ∃ (v : V) (hv : v ∉ X),
          S.encard < 2 * ((Subtype.val '' ((G.induce Xᶜ).metricBall ⟨v, hv⟩ n)) ∩ S).encard := by
  refine ⟨fun h X hX ↦ ?_, fun h X hX ↦ ?_⟩
  · obtain ⟨U, hdisj, hconn, hrad, hhalf⟩ := h X hX
    obtain ⟨v, hv, _, hsub⟩ := subset_image_metricBall_induce_of_radius_le hdisj hconn hrad
    refine ⟨v, hv, hhalf.trans_le ?_⟩
    gcongr
  · obtain ⟨v, hv, hhalf⟩ := h X hX
    obtain ⟨hdisj, hconn, hrad⟩ :=
      connected_and_radius_le_image_metricBall_induce G X ⟨v, hv⟩ n
    exact ⟨Subtype.val '' ((G.induce Xᶜ).metricBall ⟨v, hv⟩ n), hdisj, hconn, hrad, hhalf⟩

/-- The *depth-`r` linkedness* `shallowLinkedness G r` of a graph `G`. -/
@[expose]
noncomputable def shallowLinkedness (G : SimpleGraph V) (r : ℕ∞) : ℕ :=
  sSup {k : ℕ | ∃ S : Set V, IsShallowLinkedSet G r k S}

lemma shallowLinkedness_def (G : SimpleGraph V) (r : ℕ∞) :
    shallowLinkedness G r = sSup {k : ℕ | ∃ S : Set V, IsShallowLinkedSet G r k S} := rfl

private lemma bddAbove_shallowLinkedness [Finite V] (G : SimpleGraph V) (r : ℕ∞) :
    BddAbove {k : ℕ | ∃ S : Set V, IsShallowLinkedSet G r k S} :=
  ⟨Nat.card V, by rintro k ⟨_, hk⟩; exact hk.le_natCard⟩

/-- Any depth-`r` `k`-linked set certifies `k ≤ shallowLinkedness G r`. -/
theorem IsShallowLinkedSet.le_shallowLinkedness [Finite V] {G : SimpleGraph V} {r : ℕ∞}
    {k : ℕ} {S : Set V} (h : IsShallowLinkedSet G r k S) : k ≤ shallowLinkedness G r :=
  le_csSup (bddAbove_shallowLinkedness G r) ⟨S, h⟩

/-- Every finite graph `G` admits a depth-`r` `(shallowLinkedness G r)`-linked vertex set. -/
theorem exists_isShallowLinkedSet_shallowLinkedness [Finite V] (G : SimpleGraph V) (r : ℕ∞) :
    ∃ S : Set V, IsShallowLinkedSet G r (shallowLinkedness G r) S :=
  Nat.sSup_mem (s := {k : ℕ | ∃ S : Set V, IsShallowLinkedSet G r k S})
    ⟨0, ∅, isShallowLinkedSet_zero G r ∅⟩ (bddAbove_shallowLinkedness G r)

/-- Characterization of `shallowLinkedness G r ≤ m`. -/
theorem shallowLinkedness_le_iff [Finite V] {G : SimpleGraph V} {r : ℕ∞} {m : ℕ} :
    shallowLinkedness G r ≤ m ↔ ∀ k : ℕ, ∀ S : Set V, IsShallowLinkedSet G r k S → k ≤ m :=
  ⟨fun h _ _ hS ↦ hS.le_shallowLinkedness.trans h,
    fun h ↦ csSup_le ⟨0, ∅, isShallowLinkedSet_zero G r ∅⟩ fun k ⟨S, hS⟩ ↦ h k S hS⟩

/-- Characterization of `k ≤ shallowLinkedness G r`. -/
theorem le_shallowLinkedness_iff [Finite V] {G : SimpleGraph V} {r : ℕ∞} {k : ℕ} :
    k ≤ shallowLinkedness G r ↔ ∃ S : Set V, IsShallowLinkedSet G r k S := by
  refine ⟨fun h ↦ ?_, fun ⟨S, hS⟩ ↦ hS.le_shallowLinkedness⟩
  obtain ⟨S, hS⟩ := exists_isShallowLinkedSet_shallowLinkedness G r
  exact ⟨S, hS.mono_order h⟩

/-- For every finite simple graph `G`, `shallowLinkedness G r ≤ Nat.card V`. -/
theorem shallowLinkedness_le_natCard [Finite V] (G : SimpleGraph V) (r : ℕ∞) :
    shallowLinkedness G r ≤ Nat.card V :=
  shallowLinkedness_le_iff.mpr fun _ _ h ↦ h.le_natCard

/-- For every nonempty finite simple graph `G`, `1 ≤ shallowLinkedness G r`. -/
theorem one_le_shallowLinkedness [Finite V] [Nonempty V] (G : SimpleGraph V) (r : ℕ∞) :
    1 ≤ shallowLinkedness G r := by
  obtain ⟨v⟩ := ‹Nonempty V›
  exact (isShallowLinkedSet_singleton_one G r v).le_shallowLinkedness

/-- Monotonicity of `PaperLib.SimpleGraph.shallowLinkedness` in the radius bound `r`. -/
theorem shallowLinkedness_mono [Finite V] (G : SimpleGraph V) {r₁ r₂ : ℕ∞} (hr : r₁ ≤ r₂) :
    shallowLinkedness G r₁ ≤ shallowLinkedness G r₂ :=
  shallowLinkedness_le_iff.mpr fun _ _ h ↦ (h.mono_radius hr).le_shallowLinkedness

/-- Monotonicity of `PaperLib.SimpleGraph.shallowLinkedness` under spanning supergraphs
`G₁ ≤ G₂`. -/
theorem shallowLinkedness_mono_graph [Finite V] {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂)
    (r : ℕ∞) : shallowLinkedness G₁ r ≤ shallowLinkedness G₂ r :=
  shallowLinkedness_le_iff.mpr fun _ _ h ↦ (h.mono_graph hle).le_shallowLinkedness

/-- Graph isomorphism invariance of `PaperLib.SimpleGraph.shallowLinkedness`. -/
theorem Iso.shallowLinkedness_eq [Finite W] [Finite V] {G₁ : SimpleGraph W} {G₂ : SimpleGraph V}
    (e : G₁ ≃g G₂) (r : ℕ∞) : shallowLinkedness G₁ r = shallowLinkedness G₂ r := by
  refine le_antisymm ?_ ?_
  · exact shallowLinkedness_le_iff.mpr fun k S hS ↦
      ((Iso.isShallowLinkedSet_iff e r k).mp hS).le_shallowLinkedness
  · exact shallowLinkedness_le_iff.mpr fun k S hS ↦
      ((Iso.isShallowLinkedSet_iff e.symm r k).mp hS).le_shallowLinkedness

end ShallowLinkedness

/-! ### Depth-r Well-Linked Sets and Well-Linkedness -/

section ShallowWellLinkedness

variable {W V : Type*}

/-- A vertex subset `S : Set V` is *depth-`r` well-linked* in a graph `G` if for any two subsets
`A, B ⊆ S` with `A.encard = B.encard` and any `Y` with `Y.encard < A.encard`, there is an `A`–`B`
path of length at most `r` in `G - Y = G.induce Yᶜ`. -/
@[expose]
def IsShallowWellLinked (G : SimpleGraph V) (r : ℕ∞) (S : Set V) : Prop :=
  ∀ A ⊆ S, ∀ B ⊆ S, A.encard = B.encard → ∀ Y : Set V, Y.encard < A.encard →
    ∃ (a b : (Yᶜ : Set V)) (p : (G.induce Yᶜ).Walk a b),
      a.1 ∈ A ∧ b.1 ∈ B ∧ p.IsPath ∧ (p.length : ℕ∞) ≤ r

lemma isShallowWellLinked_def (G : SimpleGraph V) (r : ℕ∞) (S : Set V) :
    IsShallowWellLinked G r S =
      (∀ A ⊆ S, ∀ B ⊆ S, A.encard = B.encard → ∀ Y : Set V, Y.encard < A.encard →
        ∃ (a b : (Yᶜ : Set V)) (p : (G.induce Yᶜ).Walk a b),
          a.1 ∈ A ∧ b.1 ∈ B ∧ p.IsPath ∧ (p.length : ℕ∞) ≤ r) := rfl

@[grind =]
lemma isShallowWellLinked_iff {G : SimpleGraph V} {r : ℕ∞} {S : Set V} :
    IsShallowWellLinked G r S ↔
      ∀ A ⊆ S, ∀ B ⊆ S, A.encard = B.encard → ∀ Y : Set V, Y.encard < A.encard →
        ∃ (a b : (Yᶜ : Set V)) (p : (G.induce Yᶜ).Walk a b),
          a.1 ∈ A ∧ b.1 ∈ B ∧ p.IsPath ∧ (p.length : ℕ∞) ≤ r := Iff.rfl

/-- Walk characterization of `PaperLib.SimpleGraph.IsShallowWellLinked` dropping `IsPath` via
`Walk.bypass`. -/
theorem isShallowWellLinked_iff_exists_walk {G : SimpleGraph V} {r : ℕ∞} {S : Set V} :
    IsShallowWellLinked G r S ↔
      ∀ A ⊆ S, ∀ B ⊆ S, A.encard = B.encard → ∀ Y : Set V, Y.encard < A.encard →
        ∃ (a b : (Yᶜ : Set V)) (p : (G.induce Yᶜ).Walk a b),
          a.1 ∈ A ∧ b.1 ∈ B ∧ (p.length : ℕ∞) ≤ r := by
  classical
  refine ⟨fun h A hA B hB hcard Y hY ↦ ?_, fun h A hA B hB hcard Y hY ↦ ?_⟩
  · obtain ⟨a, b, p, ha, hb, _, hlen⟩ := h A hA B hB hcard Y hY; exact ⟨a, b, p, ha, hb, hlen⟩
  · obtain ⟨a, b, p, ha, hb, hlen⟩ := h A hA B hB hcard Y hY
    exact ⟨a, b, p.bypass, ha, hb, p.bypass_isPath,
      (Nat.cast_le.mpr p.length_bypass_le_length).trans hlen⟩

/-- Distance characterization of `PaperLib.SimpleGraph.IsShallowWellLinked` using `Reachable` and
`edist` in `G - Y`. -/
theorem isShallowWellLinked_iff_exists_edist {G : SimpleGraph V} {r : ℕ∞} {S : Set V} :
    IsShallowWellLinked G r S ↔
      ∀ A ⊆ S, ∀ B ⊆ S, A.encard = B.encard → ∀ Y : Set V, Y.encard < A.encard →
        ∃ (a b : (Yᶜ : Set V)), a.1 ∈ A ∧ b.1 ∈ B ∧ (G.induce Yᶜ).Reachable a b ∧
          (G.induce Yᶜ).edist a b ≤ r := by
  rw [isShallowWellLinked_iff_exists_walk]
  refine ⟨fun h A hA B hB hcard Y hY ↦ ?_, fun h A hA B hB hcard Y hY ↦ ?_⟩
  · obtain ⟨a, b, p, ha, hb, hlen⟩ := h A hA B hB hcard Y hY
    exact ⟨a, b, ha, hb, ⟨p⟩, p.edist_le.trans hlen⟩
  · obtain ⟨a, b, ha, hb, hreach, hed⟩ := h A hA B hB hcard Y hY
    obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_edist
    exact ⟨a, b, p, ha, hb, hp ▸ hed⟩

/-- Distance characterization of `PaperLib.SimpleGraph.IsShallowWellLinked` for finite radii
`n : ℕ`. -/
theorem isShallowWellLinked_nat_iff_edist {G : SimpleGraph V} {n : ℕ} {S : Set V} :
    IsShallowWellLinked G n S ↔
      ∀ A ⊆ S, ∀ B ⊆ S, A.encard = B.encard → ∀ Y : Set V, Y.encard < A.encard →
        ∃ (a b : (Yᶜ : Set V)), a.1 ∈ A ∧ b.1 ∈ B ∧ (G.induce Yᶜ).edist a b ≤ n := by
  rw [isShallowWellLinked_iff_exists_edist]
  refine ⟨fun h A hA B hB hcard Y hY ↦ ?_, fun h A hA B hB hcard Y hY ↦ ?_⟩
  · obtain ⟨a, b, ha, hb, _, hed⟩ := h A hA B hB hcard Y hY; exact ⟨a, b, ha, hb, hed⟩
  · obtain ⟨a, b, ha, hb, hed⟩ := h A hA B hB hcard Y hY
    exact ⟨a, b, ha, hb,
      reachable_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top n) hed), hed⟩

/-- Ambient-graph walk characterization of `PaperLib.SimpleGraph.IsShallowWellLinked`. -/
theorem isShallowWellLinked_iff_ambient_walk {G : SimpleGraph V} {r : ℕ∞} {S : Set V} :
    IsShallowWellLinked G r S ↔
      ∀ A ⊆ S, ∀ B ⊆ S, A.encard = B.encard → ∀ Y : Set V, Y.encard < A.encard →
        ∃ a ∈ A, ∃ b ∈ B, ∃ p : G.Walk a b, p.IsPath ∧ (p.length : ℕ∞) ≤ r ∧
          ∀ w ∈ p.support, w ∉ Y := by
  refine ⟨fun h A hA B hB hcard Y hY ↦ ?_, fun h A hA B hB hcard Y hY ↦ ?_⟩
  · obtain ⟨a, b, p, ha, hb, hp, hlen⟩ := h A hA B hB hcard Y hY
    have hlen_eq : (p.map (Embedding.induce Yᶜ).toHom).length = p.length :=
      Walk.length_map (Embedding.induce Yᶜ).toHom p
    have hsupp : ∀ w ∈ (p.map (Embedding.induce Yᶜ).toHom).support, w ∉ Y := by
      intro w hw
      rw [Walk.support_map] at hw
      rcases List.mem_map.mp hw with ⟨z, _, rfl⟩
      exact z.2
    exact ⟨a.1, ha, b.1, hb, p.map (Embedding.induce Yᶜ).toHom, hp.map Subtype.val_injective,
      (congrArg Nat.cast hlen_eq).le.trans hlen, hsupp⟩
  · obtain ⟨a, ha, b, hb, p, hp, hlen, havoid⟩ := h A hA B hB hcard Y hY
    let q := p.induce Yᶜ havoid
    have hmap : q.map (Embedding.induce Yᶜ).toHom = p := Walk.map_induce (s := Yᶜ) p havoid
    have hqlen : q.length = p.length := by
      have hm := congrArg Walk.length hmap
      rwa [Walk.length_map] at hm
    have hqpath : q.IsPath := Walk.IsPath.of_map (f := (Embedding.induce Yᶜ).toHom) (hmap.symm ▸ hp)
    exact ⟨⟨a, havoid a p.start_mem_support⟩, ⟨b, havoid b p.end_mem_support⟩, q,
      ha, hb, hqpath, hqlen ▸ hlen⟩

/-- On finite vertex types, `PaperLib.SimpleGraph.IsShallowWellLinked` is equivalent to its
`Set.ncard` formulation. -/
theorem isShallowWellLinked_iff_ncard [Finite V] {G : SimpleGraph V} {r : ℕ∞} {S : Set V} :
    IsShallowWellLinked G r S ↔
      ∀ A ⊆ S, ∀ B ⊆ S, A.ncard = B.ncard → ∀ Y : Set V, Y.ncard < A.ncard →
        ∃ (a b : (Yᶜ : Set V)) (p : (G.induce Yᶜ).Walk a b),
          a.1 ∈ A ∧ b.1 ∈ B ∧ p.IsPath ∧ (p.length : ℕ∞) ≤ r := by
  simp only [isShallowWellLinked_iff, ← (Set.toFinite _).cast_ncard_eq, Nat.cast_inj, Nat.cast_lt]

/-- At depth `⊤`, `IsShallowWellLinked G ⊤ S` is equivalent via Menger's theorem to `A.ncard`
pairwise vertex-disjoint `A`–`B` paths for every equal-sized `A, B ⊆ S`. -/
theorem isShallowWellLinked_top_iff_disjoint_paths [Finite V] {G : SimpleGraph V} {S : Set V} :
    IsShallowWellLinked G ⊤ S ↔
      ∀ A ⊆ S, ∀ B ⊆ S, A.ncard = B.ncard →
        ∃ (a b : Fin A.ncard → V) (P : ∀ i, G.Walk (a i) (b i)),
          (∀ i, a i ∈ A) ∧ (∀ i, b i ∈ B) ∧ (∀ i, (P i).IsPath) ∧
          (∀ i, ∀ v ∈ (P i).support, v ≠ a i → v ≠ b i → v ∉ A ∧ v ∉ B) ∧
          Pairwise fun i j ↦ (P i).support.Disjoint (P j).support := by
  classical
  rw [isShallowWellLinked_iff_ambient_walk]
  have henc : (∀ A ⊆ S, ∀ B ⊆ S, A.encard = B.encard → ∀ Y : Set V, Y.encard < A.encard →
      ∃ a ∈ A, ∃ b ∈ B, ∃ p : G.Walk a b, p.IsPath ∧ (p.length : ℕ∞) ≤ ⊤ ∧
        ∀ w ∈ p.support, w ∉ Y) ↔
      (∀ A ⊆ S, ∀ B ⊆ S, A.ncard = B.ncard → ∀ Y : Set V, Y.ncard < A.ncard →
        ∃ a ∈ A, ∃ b ∈ B, ∃ p : G.Walk a b, p.IsPath ∧ (p.length : ℕ∞) ≤ ⊤ ∧
          ∀ w ∈ p.support, w ∉ Y) := by
    simp only [← (Set.toFinite _).cast_ncard_eq, Nat.cast_inj, Nat.cast_lt]
  rw [henc]
  refine forall₅_congr fun A _ B _ _ ↦ ?_
  let Af : Finset V := (Set.toFinite A).toFinset
  let Bf : Finset V := (Set.toFinite B).toFinset
  have hwalk : (∀ Y : Set V, Y.ncard < A.ncard →
      ∃ a ∈ A, ∃ b ∈ B, ∃ p : G.Walk a b, p.IsPath ∧ (p.length : ℕ∞) ≤ ⊤ ∧
        ∀ w ∈ p.support, w ∉ Y) ↔
      (∀ X : Finset V, X.card < A.ncard →
        ∃ a ∈ Af, ∃ b ∈ Bf, ∃ p : G.Walk a b, ∀ w ∈ p.support, w ∉ X) := by
    refine ⟨fun h X hX ↦ ?_, fun h Y hY ↦ ?_⟩
    · have hY : (X : Set V).ncard < A.ncard := by simpa [Set.ncard_coe_finset] using hX
      obtain ⟨a, ha, b, hb, p, _, _, havoid⟩ := h (X : Set V) hY
      exact ⟨a, (Set.toFinite A).mem_toFinset.mpr ha, b, (Set.toFinite B).mem_toFinset.mpr hb,
        p, fun w hw ↦ havoid w hw⟩
    · let X : Finset V := (Set.toFinite Y).toFinset
      have hX : X.card < A.ncard := by rwa [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
      obtain ⟨a, ha, b, hb, p, havoid⟩ := h X hX
      exact ⟨a, (Set.toFinite A).mem_toFinset.mp ha, b, (Set.toFinite B).mem_toFinset.mp hb,
        p.bypass, p.bypass_isPath, le_top, fun w hw ↦
          (Set.toFinite Y).mem_toFinset.not.mp (havoid w (p.support_bypass_subset_support hw))⟩
  rw [hwalk, forall_exists_walk_iff_exists_paths Af Bf A.ncard]
  simp only [Af, Bf, Set.Finite.mem_toFinset]

/-- The empty set `∅` is depth-`r` well-linked in every graph `G`. -/
theorem isShallowWellLinked_empty (G : SimpleGraph V) (r : ℕ∞) :
    IsShallowWellLinked G r ∅ := by
  intro A hA B _ _ Y hY
  rw [Set.subset_empty_iff.mp hA, Set.encard_empty] at hY
  exact (not_lt_zero hY).elim

/-- Every singleton `{v}` is depth-`r` well-linked in every graph `G`. -/
theorem isShallowWellLinked_singleton (G : SimpleGraph V) (r : ℕ∞) (v : V) :
    IsShallowWellLinked G r {v} := by
  intro A hA B hB hcard Y hY
  rcases Set.subset_singleton_iff_eq.mp hA with rfl | rfl
  · simp at hY
  · rcases Set.subset_singleton_iff_eq.mp hB with rfl | rfl
    · simp at hcard
    · have hY0 : Y = ∅ := Set.encard_eq_zero.mp (by simpa using hY)
      subst hY0
      exact ⟨⟨v, Set.notMem_empty v⟩, ⟨v, Set.notMem_empty v⟩, .nil, rfl, rfl, Walk.IsPath.nil,
        by simp⟩

/-- Any subset of a depth-`r` well-linked set is depth-`r` well-linked. -/
theorem IsShallowWellLinked.subset {G : SimpleGraph V} {r : ℕ∞} {S₁ S₂ : Set V}
    (h : IsShallowWellLinked G r S₂) (hsub : S₁ ⊆ S₂) : IsShallowWellLinked G r S₁ :=
  fun A hA B hB ↦ h A (hA.trans hsub) B (hB.trans hsub)

/-- Monotonicity of `PaperLib.SimpleGraph.IsShallowWellLinked` in the radius bound `r`. -/
theorem IsShallowWellLinked.mono_radius {G : SimpleGraph V} {r₁ r₂ : ℕ∞} {S : Set V}
    (h : IsShallowWellLinked G r₁ S) (hr : r₁ ≤ r₂) : IsShallowWellLinked G r₂ S :=
  fun A hA B hB hcard Y hY ↦
    let ⟨a, b, p, ha, hb, hp, hlen⟩ := h A hA B hB hcard Y hY
    ⟨a, b, p, ha, hb, hp, hlen.trans hr⟩

/-- Monotonicity of `PaperLib.SimpleGraph.IsShallowWellLinked` under spanning supergraphs
`G₁ ≤ G₂`. -/
theorem IsShallowWellLinked.mono_graph {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) {r : ℕ∞}
    {S : Set V} (h : IsShallowWellLinked G₁ r S) : IsShallowWellLinked G₂ r S :=
  fun A hA B hB hcard Y hY ↦
    let ⟨a, b, p, ha, hb, hp, hlen⟩ := h A hA B hB hcard Y hY
    let ι : G₁.induce Yᶜ →g G₂.induce Yᶜ := { toFun := id, map_rel' := fun hadj ↦ hle hadj }
    ⟨a, b, p.map ι, ha, hb, hp.map Function.injective_id, by simpa using hlen⟩

private lemma Iso.isShallowWellLinked_imp {G₁ : SimpleGraph W} {G₂ : SimpleGraph V} (e : G₁ ≃g G₂)
    {r : ℕ∞} {S : Set W} (h : IsShallowWellLinked G₁ r S) :
    IsShallowWellLinked G₂ r (e '' S) := by
  rw [isShallowWellLinked_iff_ambient_walk] at h ⊢
  intro A₂ hA₂ B₂ hB₂ hcard Y₂ hY₂
  have hA₁ : e.symm '' A₂ ⊆ S := by
    rintro w ⟨v, hv, rfl⟩; obtain ⟨w', hw', hwe⟩ := hA₂ hv; simpa [← hwe] using hw'
  have hB₁ : e.symm '' B₂ ⊆ S := by
    rintro w ⟨v, hv, rfl⟩; obtain ⟨w', hw', hwe⟩ := hB₂ hv; simpa [← hwe] using hw'
  have hcard₁ : (e.symm '' A₂).encard = (e.symm '' B₂).encard := by
    simpa [e.symm.injective.encard_image] using hcard
  have hY₁ : (e.symm '' Y₂).encard < (e.symm '' A₂).encard := by
    simpa [e.symm.injective.encard_image] using hY₂
  obtain ⟨a, ha, b, hb, p, hp, hlen, havoid⟩ := h _ hA₁ _ hB₁ hcard₁ _ hY₁
  refine ⟨e a, ?_, e b, ?_, p.map e.toHom, hp.map e.injective, by simpa using hlen,
    fun v hv hvY ↦ ?_⟩
  · obtain ⟨x, hx, hxa⟩ := ha; simpa [← hxa] using hx
  · obtain ⟨x, hx, hxb⟩ := hb; simpa [← hxb] using hx
  · rw [Walk.support_map] at hv
    rcases List.mem_map.mp hv with ⟨z, hz, rfl⟩
    exact havoid z hz ⟨e z, hvY, e.symm_apply_apply z⟩

/-- Graph isomorphism invariance of `PaperLib.SimpleGraph.IsShallowWellLinked`. -/
theorem Iso.isShallowWellLinked_iff {G₁ : SimpleGraph W} {G₂ : SimpleGraph V} (e : G₁ ≃g G₂)
    (r : ℕ∞) {S : Set W} :
    IsShallowWellLinked G₁ r S ↔ IsShallowWellLinked G₂ r (e '' S) :=
  ⟨Iso.isShallowWellLinked_imp e, fun h ↦ by
    simpa [Set.image_image] using Iso.isShallowWellLinked_imp e.symm h⟩

/-- The *depth-`r` well-linkedness* `shallowWellLinkedness G r` of a graph `G`, defined as the
supremum of finite cardinalities of depth-`r` well-linked sets in `G`. -/
@[expose]
noncomputable def shallowWellLinkedness (G : SimpleGraph V) (r : ℕ∞) : ℕ :=
  sSup {k : ℕ | ∃ S : Set V, IsShallowWellLinked G r S ∧ S.encard = k}

lemma shallowWellLinkedness_def (G : SimpleGraph V) (r : ℕ∞) :
    shallowWellLinkedness G r =
      sSup {k : ℕ | ∃ S : Set V, IsShallowWellLinked G r S ∧ S.encard = k} := rfl

private lemma bddAbove_shallowWellLinkedness [Finite V] (G : SimpleGraph V) (r : ℕ∞) :
    BddAbove {k : ℕ | ∃ S : Set V, IsShallowWellLinked G r S ∧ S.encard = k} :=
  ⟨Nat.card V, by
    rintro k ⟨S, _, hS⟩
    rw [← (Set.toFinite S).cast_ncard_eq, Nat.cast_inj] at hS
    rw [← hS]
    exact (Set.ncard_le_ncard (Set.subset_univ S) Set.finite_univ).trans (by rw [Set.ncard_univ])⟩

/-- Every depth-`r` well-linked set `S` satisfies `S.ncard ≤ shallowWellLinkedness G r`. -/
theorem IsShallowWellLinked.ncard_le_shallowWellLinkedness [Finite V] {G : SimpleGraph V}
    {r : ℕ∞} {S : Set V} (h : IsShallowWellLinked G r S) :
    S.ncard ≤ shallowWellLinkedness G r :=
  le_csSup (bddAbove_shallowWellLinkedness G r) ⟨S, h, (Set.toFinite S).cast_ncard_eq.symm⟩

/-- Every finite graph `G` admits a depth-`r` well-linked set of cardinality
`shallowWellLinkedness G r`. -/
theorem exists_isShallowWellLinked_ncard_eq [Finite V] (G : SimpleGraph V) (r : ℕ∞) :
    ∃ S : Set V, IsShallowWellLinked G r S ∧ S.ncard = shallowWellLinkedness G r := by
  obtain ⟨S, hS, hcard⟩ :=
    Nat.sSup_mem (s := {k : ℕ | ∃ S : Set V, IsShallowWellLinked G r S ∧ S.encard = k})
      ⟨0, ∅, isShallowWellLinked_empty G r, Set.encard_empty⟩
      (bddAbove_shallowWellLinkedness G r)
  rw [← (Set.toFinite S).cast_ncard_eq, Nat.cast_inj] at hcard
  exact ⟨S, hS, hcard⟩

/-- Characterization of `shallowWellLinkedness G r ≤ k`. -/
theorem shallowWellLinkedness_le_iff [Finite V] {G : SimpleGraph V} {r : ℕ∞} {k : ℕ} :
    shallowWellLinkedness G r ≤ k ↔
      ∀ S : Set V, IsShallowWellLinked G r S → S.ncard ≤ k := by
  refine ⟨fun h _ hS ↦ hS.ncard_le_shallowWellLinkedness.trans h, fun h ↦ ?_⟩
  refine csSup_le ⟨0, ∅, isShallowWellLinked_empty G r, Set.encard_empty⟩ ?_
  rintro m ⟨S, hS, hcard⟩
  rw [← (Set.toFinite S).cast_ncard_eq, Nat.cast_inj] at hcard
  exact hcard ▸ h S hS

/-- Characterization of `k ≤ shallowWellLinkedness G r`. -/
theorem le_shallowWellLinkedness_iff [Finite V] {G : SimpleGraph V} {r : ℕ∞} {k : ℕ} :
    k ≤ shallowWellLinkedness G r ↔
      ∃ S : Set V, IsShallowWellLinked G r S ∧ S.ncard = k := by
  refine ⟨fun h ↦ ?_, fun ⟨S, hS, hcard⟩ ↦ hcard ▸ hS.ncard_le_shallowWellLinkedness⟩
  obtain ⟨S, hS, hcard⟩ := exists_isShallowWellLinked_ncard_eq G r
  obtain ⟨S', hsub, hcard'⟩ := Set.exists_subset_card_eq (hcard ▸ h)
  exact ⟨S', hS.subset hsub, hcard'⟩

/-- For every finite simple graph `G`, `shallowWellLinkedness G r ≤ Nat.card V`. -/
theorem shallowWellLinkedness_le_natCard [Finite V] (G : SimpleGraph V) (r : ℕ∞) :
    shallowWellLinkedness G r ≤ Nat.card V :=
  shallowWellLinkedness_le_iff.mpr fun S _ ↦
    (Set.ncard_le_ncard (Set.subset_univ S) Set.finite_univ).trans (by rw [Set.ncard_univ])

/-- For every nonempty finite simple graph `G`, `1 ≤ shallowWellLinkedness G r`. -/
theorem one_le_shallowWellLinkedness [Finite V] [Nonempty V] (G : SimpleGraph V) (r : ℕ∞) :
    1 ≤ shallowWellLinkedness G r := by
  obtain ⟨v⟩ := ‹Nonempty V›
  simpa using (isShallowWellLinked_singleton G r v).ncard_le_shallowWellLinkedness

/-- Monotonicity of `PaperLib.SimpleGraph.shallowWellLinkedness` in the radius bound `r`. -/
theorem shallowWellLinkedness_mono [Finite V] (G : SimpleGraph V) {r₁ r₂ : ℕ∞} (hr : r₁ ≤ r₂) :
    shallowWellLinkedness G r₁ ≤ shallowWellLinkedness G r₂ :=
  shallowWellLinkedness_le_iff.mpr fun _ hS ↦ (hS.mono_radius hr).ncard_le_shallowWellLinkedness

/-- Monotonicity of `PaperLib.SimpleGraph.shallowWellLinkedness` under spanning supergraphs
`G₁ ≤ G₂`. -/
theorem shallowWellLinkedness_mono_graph [Finite V] {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂)
    (r : ℕ∞) : shallowWellLinkedness G₁ r ≤ shallowWellLinkedness G₂ r :=
  shallowWellLinkedness_le_iff.mpr fun _ hS ↦ (hS.mono_graph hle).ncard_le_shallowWellLinkedness

/-- Graph isomorphism invariance of `PaperLib.SimpleGraph.shallowWellLinkedness`. -/
theorem Iso.shallowWellLinkedness_eq [Finite W] [Finite V] {G₁ : SimpleGraph W}
    {G₂ : SimpleGraph V} (e : G₁ ≃g G₂) (r : ℕ∞) :
    shallowWellLinkedness G₁ r = shallowWellLinkedness G₂ r := by
  refine le_antisymm ?_ ?_
  · refine shallowWellLinkedness_le_iff.mpr fun S hS ↦ ?_
    rw [← Set.ncard_image_of_injective S e.injective]
    exact ((Iso.isShallowWellLinked_iff e r).mp hS).ncard_le_shallowWellLinkedness
  · refine shallowWellLinkedness_le_iff.mpr fun S hS ↦ ?_
    rw [← Set.ncard_image_of_injective S e.symm.injective]
    exact ((Iso.isShallowWellLinked_iff e.symm r).mp hS).ncard_le_shallowWellLinkedness

end ShallowWellLinkedness

/-! ### Concrete Witnesses -/

section Witnesses

private theorem completeGraph_fin_three_linked_wellLinked_witnesses :
    IsShallowLinkedSet (completeGraph (Fin 3)) 1 2 Set.univ ∧
      ¬ IsShallowLinkedSet (completeGraph (Fin 3)) 0 2 Set.univ ∧
      shallowLinkedness (completeGraph (Fin 3)) 0 = 1 ∧
      shallowLinkedness (completeGraph (Fin 3)) 1 = 2 ∧
      IsShallowWellLinked (completeGraph (Fin 3)) 1 Set.univ ∧
      ¬ IsShallowWellLinked (completeGraph (Fin 3)) 0 Set.univ ∧
      shallowWellLinkedness (completeGraph (Fin 3)) 0 = 1 ∧
      shallowWellLinkedness (completeGraph (Fin 3)) 1 = 3 := by
  have hlink12 : IsShallowLinkedSet (completeGraph (Fin 3)) 1 2 Set.univ := by
    intro X hX
    rw [← (Set.toFinite X).cast_ncard_eq] at hX
    have hX' : X.ncard < 2 := by exact_mod_cast hX
    have hXc_card : 2 ≤ Xᶜ.ncard := by
      have hsum := Set.ncard_add_ncard_compl X; have h3 : Nat.card (Fin 3) = 3 := Nat.card_fin 3
      omega
    obtain ⟨U, hUX, hU2⟩ := Set.exists_subset_card_eq hXc_card
    obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero (by omega : U.ncard ≠ 0)
    have hUconn : ((completeGraph (Fin 3)).induce U).Connected := by
      refine (connected_iff _).mpr ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_, ⟨⟨x, hx⟩⟩⟩
      by_cases hab : a = b
      · subst hab; exact .refl _
      · exact (show ((completeGraph (Fin 3)).induce U).Adj ⟨a, ha⟩ ⟨b, hb⟩ from hab).reachable
    have hUrad : ((completeGraph (Fin 3)).induce U).radius ≤ 1 := by
      refine (radius_induce_le_nat_iff (B := U) ⟨x, hx⟩).mpr ⟨x, hx, fun y hy ↦ ?_⟩
      by_cases hxy : x = y
      · subst hxy; simp
      · exact Walk.edist_le (Walk.cons
          (show ((completeGraph (Fin 3)).induce U).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy) .nil)
    refine ⟨U, Disjoint.mono_left hUX disjoint_compl_left, hUconn, hUrad, ?_⟩
    rw [Set.inter_univ, ← (Set.toFinite Set.univ).cast_ncard_eq, ← (Set.toFinite U).cast_ncard_eq,
      Set.ncard_univ, Nat.card_fin, hU2]
    norm_num
  have hlink0_eq : shallowLinkedness (completeGraph (Fin 3)) 0 = 1 := by
    refine le_antisymm (shallowLinkedness_le_iff.mpr fun k S hS ↦ ?_)
      (one_le_shallowLinkedness (completeGraph (Fin 3)) 0)
    by_contra! hk
    obtain ⟨U, _, _, hrad, hhalf⟩ := hS ∅ (by simp; omega)
    have hsub : Subsingleton U := (radius_eq_zero_iff.mp (le_antisymm hrad zero_le)).2
    have hU1 : (U ∩ S).ncard ≤ 1 := by
      rcases (U ∩ S).eq_empty_or_nonempty with h | ⟨v, hvU, hvS⟩
      · simp [h]
      · have heq : U ∩ S = {v} := Set.eq_singleton_iff_unique_mem.mpr
          ⟨⟨hvU, hvS⟩, fun w ⟨hwU, _⟩ ↦ congrArg Subtype.val (hsub.elim ⟨w, hwU⟩ ⟨v, hvU⟩)⟩
        simp [heq]
    rw [← (Set.toFinite S).cast_ncard_eq, ← (Set.toFinite (U ∩ S)).cast_ncard_eq] at hhalf
    have hhalf' : S.ncard < 2 * (U ∩ S).ncard := by exact_mod_cast hhalf
    have := hS.le_ncard; omega
  have hnot_link02 : ¬ IsShallowLinkedSet (completeGraph (Fin 3)) 0 2 Set.univ := fun h ↦ by
    have := h.le_shallowLinkedness; omega
  have hlink1_eq : shallowLinkedness (completeGraph (Fin 3)) 1 = 2 := by
    refine le_antisymm (shallowLinkedness_le_iff.mpr fun k S hS ↦ ?_) hlink12.le_shallowLinkedness
    by_contra! hk
    have hS3 : S.ncard = 3 := by
      have h1 := hS.le_ncard
      have h2 := (Set.ncard_le_ncard (Set.subset_univ S) Set.finite_univ).trans
        (by rw [Set.ncard_univ, Nat.card_fin])
      omega
    let X : Set (Fin 3) := {0, 1}
    have hX2 : X.ncard ≤ 2 := (Set.ncard_insert_le _ _).trans (by simp)
    have hXlt : X.encard < k := by
      rw [← (Set.toFinite X).cast_ncard_eq]
      exact_mod_cast lt_of_le_of_lt hX2 hk
    obtain ⟨U, hdisj, _, _, hhalf⟩ := hS X hXlt
    have hXc_sing : Xᶜ = {2} := by ext v; fin_cases v <;> simp [X]
    have hU1 : (U ∩ S).ncard ≤ 1 := by
      have hsub : U ∩ S ⊆ {2} :=
        (Set.inter_subset_left.trans (Set.subset_compl_iff_disjoint_right.mpr hdisj)).trans
          hXc_sing.le
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by simp)
    rw [← (Set.toFinite S).cast_ncard_eq, ← (Set.toFinite (U ∩ S)).cast_ncard_eq] at hhalf
    have hhalf' : S.ncard < 2 * (U ∩ S).ncard := by exact_mod_cast hhalf
    omega
  have hwl1 : IsShallowWellLinked (completeGraph (Fin 3)) 1 Set.univ := by
    rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, isShallowWellLinked_nat_iff_edist]
    intro A _ B _ hcard Y hY
    rw [← (Set.toFinite A).cast_ncard_eq, ← (Set.toFinite B).cast_ncard_eq, Nat.cast_inj] at hcard
    rw [← (Set.toFinite Y).cast_ncard_eq, ← (Set.toFinite A).cast_ncard_eq, Nat.cast_lt] at hY
    have hne_diff : ∀ {T : Set (Fin 3)}, Y.ncard < T.ncard → (T \ Y).Nonempty := by
      intro T hT; by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
      have := Set.ncard_le_ncard hempty (Set.toFinite Y); omega
    obtain ⟨a, haA, haY⟩ := hne_diff hY
    obtain ⟨b, hbB, hbY⟩ := hne_diff (hcard ▸ hY)
    refine ⟨⟨a, haY⟩, ⟨b, hbY⟩, haA, hbB, ?_⟩
    by_cases hab : a = b
    · rw [show (⟨a, haY⟩ : (Yᶜ : Set (Fin 3))) = ⟨b, hbY⟩ from Subtype.ext hab]; simp
    · exact (edist_eq_one_iff_adj.mpr (show ((completeGraph (Fin 3)).induce Yᶜ).Adj
        ⟨a, haY⟩ ⟨b, hbY⟩ from hab)).le
  have hnot_wl0 : ¬ IsShallowWellLinked (completeGraph (Fin 3)) 0 Set.univ := by
    intro h
    obtain ⟨a, b, p, ha, hb, _, hlen⟩ :=
      h {0} (Set.subset_univ _) {1} (Set.subset_univ _) (by simp) ∅ (by simp)
    rcases p with _ | ⟨_, _⟩
    · exact absurd ((Set.mem_singleton_iff.mp ha).symm.trans (Set.mem_singleton_iff.mp hb))
        (by decide)
    · simp at hlen
  have hwl0_eq : shallowWellLinkedness (completeGraph (Fin 3)) 0 = 1 := by
    refine le_antisymm (shallowWellLinkedness_le_iff.mpr fun S hS ↦ ?_)
      (one_le_shallowWellLinkedness (completeGraph (Fin 3)) 0)
    by_contra! hgt
    obtain ⟨T, hTS, hT2⟩ := Set.exists_subset_card_eq (by omega : 2 ≤ S.ncard)
    obtain ⟨x, hxT⟩ := Set.nonempty_of_ncard_ne_zero (by omega : T.ncard ≠ 0)
    have hTx1 : (T \ {x}).ncard = 1 := by rw [Set.ncard_sdiff_singleton_of_mem hxT, hT2]
    obtain ⟨y, hy⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (T \ {x}).ncard ≠ 0)
    obtain ⟨a, b, p, ha, hb, _, hlen⟩ := hS {x} (Set.singleton_subset_iff.mpr (hTS hxT))
      {y} (Set.singleton_subset_iff.mpr (hTS hy.1)) (by simp) ∅ (by simp)
    rcases p with _ | ⟨_, _⟩
    · exact hy.2 ((Set.mem_singleton_iff.mp hb).symm.trans (Set.mem_singleton_iff.mp ha))
    · simp at hlen
  have hwl1_eq : shallowWellLinkedness (completeGraph (Fin 3)) 1 = 3 :=
    le_antisymm (by simpa using shallowWellLinkedness_le_natCard (completeGraph (Fin 3)) 1)
      (by simpa using hwl1.ncard_le_shallowWellLinkedness)
  exact ⟨hlink12, hnot_link02, hlink0_eq, hlink1_eq, hwl1, hnot_wl0, hwl0_eq, hwl1_eq⟩

end Witnesses

end PaperLib.SimpleGraph
