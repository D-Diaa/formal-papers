module

public import PaperLib.Combinatorics.SimpleGraph.ComponentLoss.Basic
public import PaperLib.Combinatorics.SimpleGraph.MetricBall
public import PaperLib.Combinatorics.SimpleGraph.Shotgun
public import Mathlib.Combinatorics.SimpleGraph.Metric

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Local Ball Responsibility Certificates for Vertex-Deletion Component Loss

Foundational theory of sealed components `PaperLib.SimpleGraph.IsSealedComponent` and $k$-local
deletion certificates `PaperLib.SimpleGraph.localDeletionCertificate` on simple graphs, built on
closed metric balls `SimpleGraph.metricBall` and spheres `SimpleGraph.metricSphere`.

## Main definitions

- `PaperLib.SimpleGraph.IsSealedComponent`, `PaperLib.SimpleGraph.totalSealedSize`,
  `PaperLib.SimpleGraph.maxSealedSize`, `PaperLib.SimpleGraph.localDeletionCertificate`,
  `PaperLib.SimpleGraph.SameRootedBall`.

## Main results

- **Metric ball/sphere characterizations and sealed-component API**:
  `PaperLib.SimpleGraph.mem_metricBall_iff_reachable_dist`,
  `PaperLib.SimpleGraph.mem_metricBall_iff_of_connected`,
  `PaperLib.SimpleGraph.mem_metricSphere_iff_reachable_dist`,
  `PaperLib.SimpleGraph.mem_metricSphere_iff_of_connected`,
  `PaperLib.SimpleGraph.isSealedComponent_def`, `PaperLib.SimpleGraph.isSealedComponent_top`,
  `PaperLib.SimpleGraph.totalSealedSize_def`, `PaperLib.SimpleGraph.totalSealedSize_zero`,
  `PaperLib.SimpleGraph.totalSealedSize_eq_sum`, `PaperLib.SimpleGraph.maxSealedSize_def`,
  `PaperLib.SimpleGraph.maxSealedSize_zero`, `PaperLib.SimpleGraph.localDeletionCertificate_def`,
  `PaperLib.SimpleGraph.localDeletionCertificate_zero`,
  `PaperLib.SimpleGraph.localDeletionCertificate_eq_min`.
- **Validity, monotonicity, global-ball exactness, and sharpness**:
  `PaperLib.SimpleGraph.one_le_localDeletionCertificate`,
  `PaperLib.SimpleGraph.localDeletionCertificate_mono`,
  `PaperLib.SimpleGraph.localDeletionCertificate_le_vertexDeletionLoss`,
  `PaperLib.SimpleGraph.localDeletionCertificate_eq_of_metricBall_eq_univ`,
  `PaperLib.SimpleGraph.sameRootedBall_def`, `PaperLib.SimpleGraph.sameRootedBall_refl`,
  `PaperLib.SimpleGraph.SameRootedBall.rootedBallIso`,
  `PaperLib.SimpleGraph.localDeletionCertificate_eq_of_rootedBallIso`,
  `PaperLib.SimpleGraph.localDeletionCertificate_le_of_rootedBallIso`,
  `PaperLib.SimpleGraph.exists_connected_sameRootedBall_vertexDeletionLoss_eq`.
- **Path graph evaluation**:
  `PaperLib.SimpleGraph.localDeletionCertificate_pathGraph`,
  `PaperLib.SimpleGraph.sum_localDeletionCertificate_pathGraph`.

## References

- R. Diestel, *Graph Theory*, Graduate Texts in Mathematics 173, Springer, 2025,
  DOI `10.1007/978-3-662-70107-2`.
- X. Li and Y. Mao, *Generalized Connectivity of Graphs*, Springer, 2016,
  DOI `10.1007/978-3-319-33828-6`.
- C. Jordan, *Sur les assemblages de lignes*, J. Reine Angew. Math. 70 (1869), 185–190,
  DOI `10.1515/crll.1869.70.185`.
- C. St. J. A. Nash-Williams, *Edge-disjoint spanning trees of finite graphs*, J. London Math. Soc.
  36 (1961), 445–450, DOI `10.1112/jlms/s1-36.1.445`.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Closed $k$-Ball, $k$-Sphere, Sealed Components, and Local Certificate -/

section Definitions

theorem mem_metricBall_iff_reachable_dist {V : Type*} {G : SimpleGraph V} {i v : V} {k : ℕ} :
    v ∈ G.metricBall i k ↔ G.Reachable i v ∧ G.dist i v ≤ k := by
  rw [metricBall_def, Set.mem_ofPred_eq]
  refine ⟨fun h ↦ ?_, fun ⟨hr, hdist⟩ ↦ ?_⟩
  · have hne : G.edist i v ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top k) h
    have hr : G.Reachable i v := reachable_of_edist_ne_top hne
    refine ⟨hr, ?_⟩
    rw [← hr.coe_dist_eq_edist] at h
    exact Nat.cast_le.mp h
  · rw [← hr.coe_dist_eq_edist]
    exact Nat.cast_le.mpr hdist

theorem mem_metricBall_iff_of_connected {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    {i v : V} {k : ℕ} : v ∈ G.metricBall i k ↔ G.dist i v ≤ k := by
  rw [mem_metricBall_iff_reachable_dist]
  simp [hG i v]

theorem mem_metricSphere_iff_reachable_dist {V : Type*} {G : SimpleGraph V} {i v : V} {k : ℕ} :
    v ∈ G.metricSphere i k ↔ G.Reachable i v ∧ G.dist i v = k := by
  rw [metricSphere_def, Set.mem_ofPred_eq]
  refine ⟨fun h ↦ ?_, fun ⟨hr, hdist⟩ ↦ ?_⟩
  · have hne : G.edist i v ≠ ⊤ := by rw [h]; exact ENat.natCast_ne_top k
    have hr : G.Reachable i v := reachable_of_edist_ne_top hne
    refine ⟨hr, ?_⟩
    rw [← hr.coe_dist_eq_edist] at h
    exact Nat.cast_injective h
  · rw [← hr.coe_dist_eq_edist, hdist]

theorem mem_metricSphere_iff_of_connected {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    {i v : V} {k : ℕ} : v ∈ G.metricSphere i k ↔ G.dist i v = k := by
  rw [mem_metricSphere_iff_reachable_dist]
  simp [hG i v]

/-- A connected component `C` of `G.induce (G.metricBall i k \ {i})` is sealed at radius `k`
around `i` if either `G.metricBall i k = Set.univ` or `C` is disjoint from `G.metricSphere i k`. -/
def IsSealedComponent {V : Type*} (G : SimpleGraph V) (i : V) (k : ℕ)
    (C : (G.induce (G.metricBall i k \ {i})).ConnectedComponent) : Prop :=
  G.metricBall i k = Set.univ ∨ Disjoint (Subtype.val '' C.supp) (G.metricSphere i k)

theorem isSealedComponent_def {V : Type*} (G : SimpleGraph V) (i : V) (k : ℕ)
    (C : (G.induce (G.metricBall i k \ {i})).ConnectedComponent) :
    IsSealedComponent G i k C =
      (G.metricBall i k = Set.univ ∨ Disjoint (Subtype.val '' C.supp) (G.metricSphere i k)) := by
  rfl

/-- Total number of vertices across all sealed components at radius `k` around `i` in `G`. -/
noncomputable def totalSealedSize {V : Type*} (G : SimpleGraph V) (i : V) (k : ℕ) : ℕ :=
  (⋃ C : {C // IsSealedComponent G i k C}, Subtype.val '' C.1.supp).ncard

theorem totalSealedSize_def {V : Type*} (G : SimpleGraph V) (i : V) (k : ℕ) :
    totalSealedSize G i k =
      (⋃ C : {C // IsSealedComponent G i k C}, Subtype.val '' C.1.supp).ncard := by rfl

private lemma ncard_biUnion_finset {α V : Type*} [Finite V]
    (s : Finset α) (f : α → Set V)
    (hdisj : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint (f a) (f b)) :
    (⋃ a ∈ s, f a).ncard = ∑ a ∈ s, (f a).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert has, Set.ncard_union_eq _
      (Set.toFinite _) (Set.toFinite _), ih fun x hx y hy ↦ hdisj x (Finset.mem_insert_of_mem hx)
        y (Finset.mem_insert_of_mem hy)]
    rw [Set.disjoint_left]
    intro x hxa hxb
    rcases Set.mem_iUnion₂.mp hxb with ⟨b, hb, hxb'⟩
    exact Set.disjoint_left.mp (hdisj a (Finset.mem_insert_self a s) b
      (Finset.mem_insert_of_mem hb) (fun h ↦ has (h ▸ hb))) hxa hxb'

theorem totalSealedSize_eq_sum {V : Type*} [Finite V] (G : SimpleGraph V) (i : V) (k : ℕ)
    [Fintype {C // IsSealedComponent G i k C}] :
    totalSealedSize G i k = ∑ C : {C // IsSealedComponent G i k C}, C.1.supp.ncard := by
  rw [totalSealedSize_def]
  have hunion :
      (⋃ C : {C // IsSealedComponent G i k C}, Subtype.val '' C.1.supp) =
        ⋃ C ∈ (Finset.univ : Finset {C // IsSealedComponent G i k C}),
          Subtype.val '' C.1.supp := by
    simp
  rw [hunion, ncard_biUnion_finset]
  · refine Finset.sum_congr rfl fun C _ ↦ ?_
    exact Set.ncard_image_of_injective C.1.supp Subtype.coe_injective
  · intro C₁ _ C₂ _ hne
    rw [Set.disjoint_left]
    rintro x ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    obtain rfl := Subtype.ext hab
    exact hne (Subtype.ext (ConnectedComponent.eq_of_common_vertex ha hb))

/-- Largest order among all sealed components at radius `k` around `i` in `G` (`0` if none). -/
noncomputable def maxSealedSize {V : Type*} (G : SimpleGraph V) (i : V) (k : ℕ) : ℕ :=
  sSup (Set.range fun C : {C // IsSealedComponent G i k C} ↦ C.1.supp.ncard)

theorem maxSealedSize_def {V : Type*} (G : SimpleGraph V) (i : V) (k : ℕ) :
    maxSealedSize G i k =
      sSup (Set.range fun C : {C // IsSealedComponent G i k C} ↦ C.1.supp.ncard) := by rfl

/-- The $k$-local deletion certificate of vertex `i` in `G`, defined as
`Nat.card V - max (Nat.card V - 1 - totalSealedSize G i k) (maxSealedSize G i k)`. -/
noncomputable def localDeletionCertificate {V : Type*} (G : SimpleGraph V) (i : V) (k : ℕ) :
    ℕ :=
  Nat.card V - max (Nat.card V - 1 - totalSealedSize G i k) (maxSealedSize G i k)

theorem localDeletionCertificate_def {V : Type*} (G : SimpleGraph V) (i : V) (k : ℕ) :
    localDeletionCertificate G i k =
      Nat.card V - max (Nat.card V - 1 - totalSealedSize G i k) (maxSealedSize G i k) := by
  rfl

private lemma bddAbove_range_sealed_ncard {V : Type*} [Finite V] (G : SimpleGraph V)
    (i : V) (k : ℕ) :
    BddAbove (Set.range fun C : {C // IsSealedComponent G i k C} ↦ C.1.supp.ncard) := by
  refine ⟨Nat.card V, Set.forall_mem_range.mpr fun C ↦ ?_⟩
  rw [← Set.ncard_image_of_injective C.1.supp Subtype.coe_injective]
  exact Set.ncard_le_card (Subtype.val '' C.1.supp)

private lemma sealedUnion_subset_compl {V : Type*} (G : SimpleGraph V) (i : V) (k : ℕ) :
    (⋃ C : {C // IsSealedComponent G i k C}, Subtype.val '' C.1.supp) ⊆ ({i}ᶜ : Set V) := by
  refine Set.iUnion_subset fun C x hx ↦ ?_
  rcases hx with ⟨y, _, rfl⟩
  exact y.2.2

private lemma totalSealedSize_le_natCard_sub_one {V : Type*} [Finite V]
    (G : SimpleGraph V) (i : V) (k : ℕ) :
    totalSealedSize G i k ≤ Nat.card V - 1 := by
  rw [totalSealedSize_def]
  have hle :
      (⋃ C : {C // IsSealedComponent G i k C}, Subtype.val '' C.1.supp).ncard ≤
        ({i}ᶜ : Set V).ncard :=
    Set.ncard_le_ncard (sealedUnion_subset_compl G i k) (Set.toFinite _)
  rwa [Set.ncard_compl ({i} : Set V) (Set.toFinite _), Set.ncard_singleton] at hle

private lemma maxSealedSize_le_totalSealedSize {V : Type*} [Finite V]
    (G : SimpleGraph V) (i : V) (k : ℕ) :
    maxSealedSize G i k ≤ totalSealedSize G i k := by
  rw [maxSealedSize_def, totalSealedSize_def]
  rcases isEmpty_or_nonempty {C // IsSealedComponent G i k C} with hE | hNE
  · rw [Set.range_eq_empty, csSup_empty, Nat.bot_eq_zero]
    exact Nat.zero_le _
  · obtain ⟨C, hC⟩ :=
      Nat.sSup_mem (Set.range_nonempty _) (bddAbove_range_sealed_ncard G i k)
    change C.1.supp.ncard = _ at hC
    rw [← hC, ← Set.ncard_image_of_injective C.1.supp Subtype.coe_injective]
    exact Set.ncard_le_ncard
      (Set.subset_iUnion (fun C : {C // IsSealedComponent G i k C} ↦ Subtype.val '' C.1.supp) C)
      (Set.toFinite _)

private lemma maxSealedSize_le_natCard_sub_one {V : Type*} [Finite V]
    (G : SimpleGraph V) (i : V) (k : ℕ) :
    maxSealedSize G i k ≤ Nat.card V - 1 :=
  (maxSealedSize_le_totalSealedSize G i k).trans (totalSealedSize_le_natCard_sub_one G i k)

theorem localDeletionCertificate_eq_min {V : Type*} (G : SimpleGraph V) (i : V) (k : ℕ) :
    localDeletionCertificate G i k =
      min (1 + totalSealedSize G i k) (Nat.card V - maxSealedSize G i k) := by
  rw [localDeletionCertificate_def]
  rcases finite_or_infinite V with hfin | hinf
  · have : Nonempty V := ⟨i⟩
    have hpos : 1 ≤ Nat.card V := Nat.card_pos
    omega
  · simp [Nat.card_eq_zero_of_infinite]

private lemma isEmpty_component_zero {V : Type*} (G : SimpleGraph V) (i : V) :
    IsEmpty (G.induce (G.metricBall i 0 \ {i})).ConnectedComponent :=
  ⟨fun C ↦ by
    obtain ⟨⟨v, hvB, hvi⟩, _⟩ := C.exists_rep
    rw [G.metricBall_zero] at hvB
    exact hvi hvB⟩

@[simp] theorem isSealedComponent_top {V : Type*} (i : V) (k : ℕ)
    (C : ((⊤ : SimpleGraph V).induce
      ((⊤ : SimpleGraph V).metricBall i k \ {i})).ConnectedComponent) :
    IsSealedComponent (⊤ : SimpleGraph V) i k C := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact (isEmpty_component_zero (⊤ : SimpleGraph V) i).elim C
  · refine Or.inl (Set.eq_univ_of_forall fun v ↦ ?_)
    rw [mem_metricBall_iff]
    by_cases hvi : v = i
    · simp [hvi]
    · exact le_trans (edist_le (Walk.cons ((top_adj _ _).mpr (Ne.symm hvi)) .nil))
        (Nat.one_le_cast.mpr hk)

@[simp] theorem totalSealedSize_zero {V : Type*} (G : SimpleGraph V) (i : V) :
    totalSealedSize G i 0 = 0 := by
  have : IsEmpty {C // IsSealedComponent G i 0 C} :=
    ⟨fun C ↦ (isEmpty_component_zero G i).false C.1⟩
  rw [totalSealedSize_def, Set.iUnion_of_empty, Set.ncard_empty]

@[simp] theorem maxSealedSize_zero {V : Type*} (G : SimpleGraph V) (i : V) :
    maxSealedSize G i 0 = 0 := by
  have : IsEmpty {C // IsSealedComponent G i 0 C} :=
    ⟨fun C ↦ (isEmpty_component_zero G i).false C.1⟩
  rw [maxSealedSize_def, Set.range_eq_empty, csSup_empty, Nat.bot_eq_zero]

@[simp] theorem localDeletionCertificate_zero {V : Type*} [Finite V] (G : SimpleGraph V)
    (i : V) : localDeletionCertificate G i 0 = 1 := by
  have : Nonempty V := ⟨i⟩
  have hpos : 1 ≤ Nat.card V := Nat.card_pos
  rw [localDeletionCertificate_eq_min, totalSealedSize_zero, maxSealedSize_zero]
  omega

end Definitions

/-! ### 2. Validity, Monotonicity, Global-Ball Exactness, and Sharpness -/

section Properties

private lemma edist_add_one_le_of_lt_natCast {a : ℕ∞} {r : ℕ} (h : a < (r : ℕ∞)) :
    a + 1 ≤ (r : ℕ∞) := by
  have hne : a ≠ ⊤ := ne_top_of_lt h
  obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp hne
  exact Nat.cast_le.mpr (Nat.cast_lt.mp h)

private lemma mem_sealed_of_walk_compl {V : Type*} {G : SimpleGraph V} {i : V} {r : ℕ}
    {C : (G.induce (G.metricBall i r \ {i})).ConnectedComponent}
    (hC : IsSealedComponent G i r C)
    {u v : ({i}ᶜ : Set V)} (p : (G.induce ({i}ᶜ : Set V)).Walk u v)
    (hu : u.1 ∈ Subtype.val '' C.supp) :
    v.1 ∈ Subtype.val '' C.supp := by
  induction p with
  | nil => exact hu
  | @cons u w _v hadj _q ih =>
    refine ih ?_
    rcases hu with ⟨u_sub, huC, hu_eq⟩
    have huB : u.1 ∈ G.metricBall i r := hu_eq ▸ u_sub.2.1
    have hwB : w.1 ∈ G.metricBall i r := by
      rcases hC with huniv | hdisj
      · rw [huniv]
        exact Set.mem_univ _
      · have huF : u.1 ∉ G.metricSphere i r :=
          Set.disjoint_left.mp hdisj ⟨u_sub, huC, hu_eq⟩
        rw [mem_metricBall_iff] at huB
        rw [mem_metricSphere_iff] at huF
        have hlt : G.edist i u.1 < (r : ℕ∞) := lt_of_le_of_ne huB huF
        have hadjG : G.Adj u.1 w.1 := hadj
        have hedist1 : G.edist u.1 w.1 = 1 := edist_eq_one_iff_adj.mpr hadjG
        rw [mem_metricBall_iff]
        calc
          G.edist i w.1 ≤ G.edist i u.1 + G.edist u.1 w.1 := G.edist_triangle
          _ = G.edist i u.1 + 1 := by rw [hedist1]
          _ ≤ (r : ℕ∞) := edist_add_one_le_of_lt_natCast hlt
    have hwS : w.1 ∈ G.metricBall i r \ {i} := ⟨hwB, w.2⟩
    refine ⟨⟨w.1, hwS⟩, ?_, rfl⟩
    have hu_sub_eq : u_sub = ⟨u.1, huB, u.2⟩ := Subtype.ext hu_eq
    rw [hu_sub_eq] at huC
    rw [ConnectedComponent.mem_supp_iff] at huC ⊢
    have hadjS : (G.induce (G.metricBall i r \ {i})).Adj ⟨u.1, huB, u.2⟩ ⟨w.1, hwS⟩ := hadj
    exact (ConnectedComponent.connectedComponentMk_eq_of_adj hadjS).symm.trans huC

private lemma exists_connectedComponent_compl_eq_of_isSealedComponent {V : Type*}
    {G : SimpleGraph V} {i : V} {r : ℕ}
    {C : (G.induce (G.metricBall i r \ {i})).ConnectedComponent}
    (hC : IsSealedComponent G i r C) :
    ∃ D : (G.induce ({i}ᶜ : Set V)).ConnectedComponent,
      Subtype.val '' C.supp = Subtype.val '' D.supp := by
  obtain ⟨x₀, hx₀C⟩ := C.exists_rep
  change (G.induce (G.metricBall i r \ {i})).connectedComponentMk x₀ = C at hx₀C
  subst hx₀C
  let D : (G.induce ({i}ᶜ : Set V)).ConnectedComponent :=
    (G.induce ({i}ᶜ : Set V)).connectedComponentMk ⟨x₀.1, x₀.2.2⟩
  refine ⟨D, Set.Subset.antisymm ?_ ?_⟩
  · rintro y ⟨y', hy'C, rfl⟩
    refine ⟨⟨y'.1, y'.2.2⟩, ?_, rfl⟩
    rw [ConnectedComponent.mem_supp_iff] at hy'C ⊢
    have hreach : (G.induce (G.metricBall i r \ {i})).Reachable x₀ y' :=
      ConnectedComponent.exact hy'C.symm
    let φ := G.induceHomOfLE (Set.sdiff_subset_compl (G.metricBall i r) {i})
    exact (ConnectedComponent.sound (hreach.map φ.toHom)).symm
  · rintro y ⟨y', hy'D, rfl⟩
    rw [ConnectedComponent.mem_supp_iff] at hy'D
    have hreach : (G.induce ({i}ᶜ : Set V)).Reachable ⟨x₀.1, x₀.2.2⟩ y' :=
      ConnectedComponent.exact hy'D.symm
    obtain ⟨p⟩ := hreach
    exact mem_sealed_of_walk_compl hC p
      ⟨x₀, ConnectedComponent.connectedComponentMk_mem, rfl⟩

/-- Every vertex of a finite connected graph has $k$-local deletion certificate at least `1`. -/
theorem one_le_localDeletionCertificate {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (i : V) {k : ℕ} (hk : 1 ≤ k) :
    1 ≤ localDeletionCertificate G i k := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_one.mpr hk
  have : Nonempty V := hG.nonempty
  have hpos : 1 ≤ Nat.card V := Nat.card_pos
  have hmax : maxSealedSize G i (k' + 1) ≤ Nat.card V - 1 :=
    maxSealedSize_le_natCard_sub_one G i (k' + 1)
  rw [localDeletionCertificate_eq_min]
  omega

/-- The $k$-local deletion certificate is nondecreasing in the radius `k ≥ 1`. -/
theorem localDeletionCertificate_mono {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (i : V) {k : ℕ} (hk : 1 ≤ k) :
    localDeletionCertificate G i k ≤ localDeletionCertificate G i (k + 1) := by
  classical
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_one.mpr hk
  have : Nonempty V := hG.nonempty
  have hpos : 1 ≤ Nat.card V := Nat.card_pos
  have hlift :
      ∀ C : {C // IsSealedComponent G i (k' + 1) C},
        ∃ C' : {C' // IsSealedComponent G i (k' + 1 + 1) C'},
          Subtype.val '' C'.1.supp = Subtype.val '' C.1.supp := by
    rintro ⟨C, hC⟩
    obtain ⟨x₀, hx₀C⟩ := C.exists_rep
    have hx₀B' : x₀.1 ∈ G.metricBall i (k' + 1 + 1) \ {i} :=
      ⟨G.metricBall_mono (Nat.le_succ (k' + 1)) x₀.2.1, x₀.2.2⟩
    let C' : (G.induce (G.metricBall i (k' + 1 + 1) \ {i})).ConnectedComponent :=
      (G.induce (G.metricBall i (k' + 1 + 1) \ {i})).connectedComponentMk ⟨x₀.1, hx₀B'⟩
    have himg : Subtype.val '' C'.supp = Subtype.val '' C.supp := by
      refine Set.Subset.antisymm ?_ ?_
      · rintro y ⟨y', hy'C', rfl⟩
        rw [ConnectedComponent.mem_supp_iff] at hy'C'
        have hreach : (G.induce (G.metricBall i (k' + 1 + 1) \ {i})).Reachable
            ⟨x₀.1, hx₀B'⟩ y' :=
          ConnectedComponent.exact hy'C'.symm
        let φ := G.induceHomOfLE (Set.sdiff_subset_compl (G.metricBall i (k' + 1 + 1)) {i})
        obtain ⟨p⟩ := hreach.map φ.toHom
        exact mem_sealed_of_walk_compl hC p ⟨x₀, hx₀C, rfl⟩
      · rintro y ⟨y', hy'C, rfl⟩
        refine ⟨⟨y'.1, G.metricBall_mono (Nat.le_succ (k' + 1)) y'.2.1, y'.2.2⟩, ?_, rfl⟩
        have hx₀mem : x₀ ∈ C.supp := hx₀C
        rw [ConnectedComponent.mem_supp_iff] at hx₀mem hy'C ⊢
        have hreach : (G.induce (G.metricBall i (k' + 1) \ {i})).Reachable x₀ y' :=
          ConnectedComponent.exact (hx₀mem.trans hy'C.symm)
        have hsub : G.metricBall i (k' + 1) \ {i} ⊆ G.metricBall i (k' + 1 + 1) \ {i} :=
          fun z hz ↦ ⟨G.metricBall_mono (Nat.le_succ (k' + 1)) hz.1, hz.2⟩
        exact (ConnectedComponent.sound (hreach.map (G.induceHomOfLE hsub).toHom)).symm
    have hC' : IsSealedComponent G i (k' + 1 + 1) C' := by
      by_cases huniv : G.metricBall i (k' + 1 + 1) = Set.univ
      · exact Or.inl huniv
      · refine Or.inr (Set.disjoint_left.mpr fun y hy hyF ↦ ?_)
        rw [himg] at hy
        rcases hy with ⟨y', _, rfl⟩
        have hy'B := (mem_metricBall_iff_of_connected hG).mp y'.2.1
        rw [mem_metricSphere_iff_of_connected hG] at hyF
        omega
    exact ⟨⟨C', hC'⟩, himg⟩
  choose f hf using hlift
  have htot : totalSealedSize G i (k' + 1) ≤ totalSealedSize G i (k' + 1 + 1) := by
    rw [totalSealedSize_def, totalSealedSize_def]
    refine Set.ncard_le_ncard (Set.iUnion_subset fun C ↦ ?_) (Set.toFinite _)
    rw [← hf C]
    exact Set.subset_iUnion
      (fun C' : {C' // IsSealedComponent G i (k' + 1 + 1) C'} ↦ Subtype.val '' C'.1.supp) (f C)
  rw [localDeletionCertificate_eq_min, localDeletionCertificate_eq_min]
  refine le_min ((min_le_left _ _).trans (Nat.add_le_add_left htot 1)) ?_
  rcases isEmpty_or_nonempty {C' // IsSealedComponent G i (k' + 1 + 1) C'} with hE | hNE
  · have hmax0 : maxSealedSize G i (k' + 1 + 1) = 0 := by
      rw [maxSealedSize_def, Set.range_eq_empty, csSup_empty, Nat.bot_eq_zero]
    rw [hmax0, Nat.sub_zero]
    exact (min_le_right _ _).trans (Nat.sub_le _ _)
  · obtain ⟨Cstar, hCstar⟩ :=
      Nat.sSup_mem (Set.range_nonempty _) (bddAbove_range_sealed_ncard G i (k' + 1 + 1))
    change Cstar.1.supp.ncard = _ at hCstar
    have hmax_eq : maxSealedSize G i (k' + 1 + 1) = Cstar.1.supp.ncard := hCstar.symm
    by_cases hmem : ∃ C, f C = Cstar
    · obtain ⟨C, rfl⟩ := hmem
      have hle : maxSealedSize G i (k' + 1 + 1) ≤ maxSealedSize G i (k' + 1) := by
        rw [hmax_eq]
        have hncard : (f C).1.supp.ncard = C.1.supp.ncard := by
          rw [← Set.ncard_image_of_injective _ Subtype.coe_injective, hf C,
            Set.ncard_image_of_injective _ Subtype.coe_injective]
        rw [hncard, maxSealedSize_def]
        exact le_csSup (bddAbove_range_sealed_ncard G i (k' + 1)) (Set.mem_range_self C)
      exact (min_le_right _ _).trans (Nat.sub_le_sub_left hle _)
    · have hdisj :
          Disjoint (⋃ C : {C // IsSealedComponent G i (k' + 1) C}, Subtype.val '' C.1.supp)
            (Subtype.val '' Cstar.1.supp) := by
        rw [Set.disjoint_iUnion_left]
        intro C
        rw [← hf C, Set.disjoint_left]
        rintro x ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
        obtain rfl := Subtype.ext hab
        exact hmem ⟨C, Subtype.ext (ConnectedComponent.eq_of_common_vertex ha hb)⟩
      have hsub :
          (⋃ C : {C // IsSealedComponent G i (k' + 1) C}, Subtype.val '' C.1.supp) ∪
            (Subtype.val '' Cstar.1.supp) ⊆ ({i}ᶜ : Set V) := by
        refine Set.union_subset (sealedUnion_subset_compl G i (k' + 1)) ?_
        rintro y ⟨y', _, rfl⟩
        exact y'.2.2
      have hcard_union :
          (⋃ C : {C // IsSealedComponent G i (k' + 1) C}, Subtype.val '' C.1.supp).ncard +
            (Subtype.val '' Cstar.1.supp).ncard ≤ ({i}ᶜ : Set V).ncard := by
        rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
        exact Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [← totalSealedSize_def, Set.ncard_image_of_injective _ Subtype.coe_injective, ← hmax_eq,
        Set.ncard_compl ({i} : Set V) (Set.toFinite _), Set.ncard_singleton] at hcard_union
      exact (min_le_left _ _).trans (by omega)

/-- The $k$-local deletion certificate is a valid lower bound on `vertexDeletionLoss G i`. -/
theorem localDeletionCertificate_le_vertexDeletionLoss {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (i : V) {k : ℕ} (hk : 1 ≤ k) :
    localDeletionCertificate G i k ≤ vertexDeletionLoss G i := by
  classical
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_one.mpr hk
  have : Nonempty V := hG.nonempty
  rw [localDeletionCertificate_def, vertexDeletionLoss_def]
  refine Nat.sub_le_sub_left ?_ _
  rcases isEmpty_or_nonempty ({i}ᶜ : Set V) with hE | hNE
  · rw [induceMaxComponentCard_def, largestComponentOrder_of_isEmpty]
    exact Nat.zero_le _
  · obtain ⟨D, hD⟩ :=
      exists_connectedComponent_ncard_eq_largestComponentOrder (G.induce ({i}ᶜ : Set V))
    rw [← induceMaxComponentCard_def] at hD
    rw [← hD]
    by_cases hsealed :
        ∃ C : {C // IsSealedComponent G i (k' + 1) C},
          Subtype.val '' C.1.supp = Subtype.val '' D.supp
    · obtain ⟨C, hCD⟩ := hsealed
      have hncard : D.supp.ncard = C.1.supp.ncard := by
        rw [← Set.ncard_image_of_injective _ Subtype.coe_injective, ← hCD,
          Set.ncard_image_of_injective _ Subtype.coe_injective]
      rw [hncard]
      refine le_trans ?_ (le_max_right _ _)
      rw [maxSealedSize_def]
      exact le_csSup (bddAbove_range_sealed_ncard G i (k' + 1)) (Set.mem_range_self C)
    · refine le_trans ?_ (le_max_left _ _)
      let U : Set V := ⋃ C : {C // IsSealedComponent G i (k' + 1) C}, Subtype.val '' C.1.supp
      have hdisj : Disjoint U (Subtype.val '' D.supp) := by
        rw [Set.disjoint_iUnion_left]
        intro C
        obtain ⟨D_C, hCD_C⟩ := exists_connectedComponent_compl_eq_of_isSealedComponent C.2
        rw [hCD_C, Set.disjoint_left]
        rintro x ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
        obtain rfl := Subtype.ext hab
        have heq : D_C = D := ConnectedComponent.eq_of_common_vertex ha hb
        exact hsealed ⟨C, hCD_C.trans (congrArg (Subtype.val '' ·.supp) heq)⟩
      have hsubD : Subtype.val '' D.supp ⊆ ({i}ᶜ : Set V) := by
        rintro y ⟨y', _, rfl⟩
        exact y'.2
      have hsubU : U ⊆ ({i}ᶜ : Set V) := sealedUnion_subset_compl G i (k' + 1)
      have hcard_union : U.ncard + (Subtype.val '' D.supp).ncard ≤ ({i}ᶜ : Set V).ncard := by
        rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
        exact Set.ncard_le_ncard (Set.union_subset hsubU hsubD) (Set.toFinite _)
      change totalSealedSize G i (k' + 1) + (Subtype.val '' D.supp).ncard ≤ ({i}ᶜ : Set V).ncard
        at hcard_union
      rw [Set.ncard_image_of_injective _ Subtype.coe_injective,
        Set.ncard_compl ({i} : Set V) (Set.toFinite _), Set.ncard_singleton] at hcard_union
      omega

/-- When `G.metricBall i k = Set.univ`, the $k$-local deletion certificate equals
`vertexDeletionLoss G i`. -/
theorem localDeletionCertificate_eq_of_metricBall_eq_univ {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.Connected) (i : V) {k : ℕ} (hk : 1 ≤ k)
    (huniv : G.metricBall i k = Set.univ) :
    localDeletionCertificate G i k = vertexDeletionLoss G i := by
  classical
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_one.mpr hk
  have : Nonempty V := hG.nonempty
  have hsealed : ∀ C : (G.induce (G.metricBall i (k' + 1) \ {i})).ConnectedComponent,
      IsSealedComponent G i (k' + 1) C := fun _ ↦ Or.inl huniv
  have hunion :
      (⋃ C : {C // IsSealedComponent G i (k' + 1) C}, Subtype.val '' C.1.supp) =
        ({i}ᶜ : Set V) := by
    refine Set.Subset.antisymm (sealedUnion_subset_compl G i (k' + 1)) fun x hx ↦ ?_
    have hxB : x ∈ G.metricBall i (k' + 1) \ {i} := ⟨huniv ▸ Set.mem_univ x, hx⟩
    let C0 : (G.induce (G.metricBall i (k' + 1) \ {i})).ConnectedComponent :=
      (G.induce (G.metricBall i (k' + 1) \ {i})).connectedComponentMk ⟨x, hxB⟩
    exact Set.mem_iUnion.mpr ⟨⟨C0, hsealed C0⟩, ⟨⟨x, hxB⟩, rfl, rfl⟩⟩
  have htot : totalSealedSize G i (k' + 1) = Nat.card V - 1 := by
    rw [totalSealedSize_def, hunion, Set.ncard_compl ({i} : Set V) (Set.toFinite _),
      Set.ncard_singleton]
  let e : G.induce (G.metricBall i (k' + 1) \ {i}) ≃g G.induce ({i}ᶜ : Set V) :=
    { toFun := fun x ↦ ⟨x.1, x.2.2⟩
      invFun := fun y ↦ ⟨y.1, huniv ▸ Set.mem_univ y.1, y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  have hrange :
      (Set.range fun C : {C // IsSealedComponent G i (k' + 1) C} ↦ C.1.supp.ncard) =
        Set.range fun D : (G.induce ({i}ᶜ : Set V)).ConnectedComponent ↦ D.supp.ncard := by
    ext n
    simp only [Set.mem_range]
    constructor
    · rintro ⟨⟨C, _⟩, rfl⟩
      exact ⟨e.connectedComponentEquiv C, (Set.ncard_congr' (C.isoEquivSupp e)).symm⟩
    · rintro ⟨D, rfl⟩
      refine ⟨⟨e.connectedComponentEquiv.symm D, hsealed _⟩, ?_⟩
      rw [Set.ncard_congr' ((e.connectedComponentEquiv.symm D).isoEquivSupp e)]
      simp
  have hmax : maxSealedSize G i (k' + 1) = induceMaxComponentCard G ({i}ᶜ : Set V) := by
    have hset_eq :
        (Set.range fun D : (G.induce ({i}ᶜ : Set V)).ConnectedComponent ↦ D.supp.ncard) =
          {m : ℕ | ∃ D : (G.induce ({i}ᶜ : Set V)).ConnectedComponent, m = D.supp.ncard} := by
      ext m
      simp [eq_comm]
    rw [maxSealedSize_def, induceMaxComponentCard_def, largestComponentOrder_def, hrange,
      hset_eq]
  rw [localDeletionCertificate_def, htot, hmax, Nat.sub_self, Nat.zero_max,
    vertexDeletionLoss_def]

/-- Two graphs `G` and `G'` on the same vertex type have the same rooted $k$-ball around `i`
if they share the same closed $k$-ball, identical distances from `i` inside that ball, and
identical induced subgraphs on that ball. -/
def SameRootedBall {V : Type*} (G G' : SimpleGraph V) (i : V) (k : ℕ) : Prop :=
  G'.metricBall i k = G.metricBall i k ∧
    (∀ v ∈ G.metricBall i k, G'.dist i v = G.dist i v) ∧
    G'.induce (G.metricBall i k) = G.induce (G.metricBall i k)

theorem sameRootedBall_def {V : Type*} (G G' : SimpleGraph V) (i : V) (k : ℕ) :
    SameRootedBall G G' i k =
      (G'.metricBall i k = G.metricBall i k ∧
        (∀ v ∈ G.metricBall i k, G'.dist i v = G.dist i v) ∧
        G'.induce (G.metricBall i k) = G.induce (G.metricBall i k)) := by
  rfl

@[simp] theorem sameRootedBall_refl {V : Type*} (G : SimpleGraph V) (i : V) (k : ℕ) :
    SameRootedBall G G i k := by
  exact ⟨rfl, fun _ _ ↦ rfl, rfl⟩

/-- Having the same rooted $k$-ball on the same vertex set induces a `RootedBallIso`. -/
theorem SameRootedBall.rootedBallIso {V : Type*} {G G' : SimpleGraph V} {i : V} {k : ℕ}
    (h : SameRootedBall G G' i k) : RootedBallIso G i G' i k := by
  refine ⟨{
    toFun := fun x ↦ ⟨x.1, h.1.symm ▸ x.2⟩
    invFun := fun y ↦ ⟨y.1, h.1 ▸ y.2⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    map_rel_iff' := by
      intro ⟨a, ha⟩ ⟨b, hb⟩
      change G'.Adj a b ↔ G.Adj a b
      exact iff_of_eq (congrArg (fun rel ↦ rel ⟨a, ha⟩ ⟨b, hb⟩) (SimpleGraph.ext_iff.mp h.2.2)) },
    rfl⟩

private lemma walk_length_induce {V : Type*} {G : SimpleGraph V} (s : Set V) :
    ∀ {u v : V} (p : G.Walk u v) (hp : ∀ z ∈ p.support, z ∈ s),
      (p.induce s hp).length = p.length
  | _, _, .nil, _ => rfl
  | _, _, .cons _ q, hp => by
    simp [Walk.induce, walk_length_induce s q]

private lemma dist_le_of_rootedBallIso {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (hG : G.Connected) {i : V} {i' : W} {k : ℕ}
    (φ : G.induce (G.metricBall i k) ≃g G'.induce (G'.metricBall i' k))
    (hφi : φ ⟨i, G.self_mem_metricBall i k⟩ = ⟨i', G'.self_mem_metricBall i' k⟩)
    (x : G.metricBall i k) : G'.dist i' (φ x).1 ≤ G.dist i x.1 := by
  classical
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist i x.1
  have hz_mem : ∀ z ∈ p.support, z ∈ G.metricBall i k := by
    intro z hz
    have hsub : (p.takeUntil z hz).IsSubwalk p := p.isSubwalk_takeUntil hz
    have hlen : (p.takeUntil z hz).length = G.dist i z := length_eq_dist_of_subwalk hp hsub
    have hle1 : (p.takeUntil z hz).length ≤ p.length := p.length_takeUntil_le_length hz
    have hle2 : G.dist i x.1 ≤ k := (mem_metricBall_iff_of_connected hG).mp x.2
    exact (mem_metricBall_iff_of_connected hG).mpr (hlen ▸ hle1.trans (hp ▸ hle2))
  let pB : (G.induce (G.metricBall i k)).Walk ⟨i, G.self_mem_metricBall i k⟩ x :=
    p.induce (G.metricBall i k) hz_mem
  let pB' := pB.map φ.toHom
  let q' : G'.Walk (φ ⟨i, G.self_mem_metricBall i k⟩).1 (φ x).1 :=
    pB'.map (Embedding.induce (G'.metricBall i' k)).toHom
  let q : G'.Walk i' (φ x).1 := q'.copy (congrArg Subtype.val hφi) rfl
  have hqlen : q.length = G.dist i x.1 :=
    (Walk.length_copy q' (congrArg Subtype.val hφi) rfl).trans
      ((Walk.length_map (Embedding.induce (G'.metricBall i' k)).toHom pB').trans
        ((Walk.length_map φ.toHom pB).trans
          ((walk_length_induce (G.metricBall i k) p hz_mem).trans hp)))
  exact hqlen ▸ dist_le q

private lemma dist_eq_of_rootedBallIso {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (hG : G.Connected) (hG' : G'.Connected) {i : V} {i' : W} {k : ℕ}
    (φ : G.induce (G.metricBall i k) ≃g G'.induce (G'.metricBall i' k))
    (hφi : φ ⟨i, G.self_mem_metricBall i k⟩ = ⟨i', G'.self_mem_metricBall i' k⟩)
    (x : G.metricBall i k) : G'.dist i' (φ x).1 = G.dist i x.1 := by
  refine le_antisymm (dist_le_of_rootedBallIso hG φ hφi x) ?_
  have hsymm : φ.symm ⟨i', G'.self_mem_metricBall i' k⟩ = ⟨i, G.self_mem_metricBall i k⟩ :=
    φ.symm_apply_eq.mpr hφi.symm
  have hback := dist_le_of_rootedBallIso hG' φ.symm hsymm (φ x)
  simpa using hback

private lemma eq_univ_iff_ncard_eq {α : Type*} [Finite α] (S : Set α) :
    S = Set.univ ↔ S.ncard = Nat.card α := by
  refine ⟨fun h ↦ by rw [h, Set.ncard_univ], fun h ↦ ?_⟩
  refine Set.eq_of_subset_of_ncard_le (Set.subset_univ _) ?_ (Set.toFinite _)
  rw [Set.ncard_univ, h]

/-- Isomorphic rooted $k$-balls on finite connected graphs of equal vertex cardinality yield
equal $k$-local deletion certificates. -/
theorem localDeletionCertificate_eq_of_rootedBallIso {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {G' : SimpleGraph W} (hG : G.Connected) (hG' : G'.Connected)
    (hcard : Nat.card V = Nat.card W) {i : V} {i' : W} {k : ℕ}
    (hiso : RootedBallIso G i G' i' k) :
    localDeletionCertificate G i k = localDeletionCertificate G' i' k := by
  classical
  obtain ⟨φ, hφiVal⟩ := hiso
  have hφi : φ ⟨i, G.self_mem_metricBall i k⟩ = ⟨i', G'.self_mem_metricBall i' k⟩ :=
    Subtype.ext hφiVal
  have hsymm : φ.symm ⟨i', G'.self_mem_metricBall i' k⟩ = ⟨i, G.self_mem_metricBall i k⟩ :=
    φ.symm_apply_eq.mpr hφi.symm
  have huniv_iff : G.metricBall i k = Set.univ ↔ G'.metricBall i' k = Set.univ := by
    rw [eq_univ_iff_ncard_eq, eq_univ_iff_ncard_eq, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
      Nat.card_congr φ.toEquiv, hcard]
  let ψ : G.induce (G.metricBall i k \ {i}) ≃g G'.induce (G'.metricBall i' k \ {i'}) :=
    { toFun := fun x ↦ ⟨(φ ⟨x.1, x.2.1⟩).1, (φ ⟨x.1, x.2.1⟩).2, fun h ↦ by
        rw [Set.mem_singleton_iff] at h
        exact x.2.2 (Set.mem_singleton_iff.mpr
          (congrArg Subtype.val (φ.injective ((Subtype.ext h).trans hφi.symm))))⟩
      invFun := fun y ↦ ⟨(φ.symm ⟨y.1, y.2.1⟩).1, (φ.symm ⟨y.1, y.2.1⟩).2, fun h ↦ by
        rw [Set.mem_singleton_iff] at h
        exact y.2.2 (Set.mem_singleton_iff.mpr
          (congrArg Subtype.val (φ.symm.injective ((Subtype.ext h).trans hsymm.symm))))⟩
      left_inv := fun x ↦ by
        ext
        dsimp
        exact congrArg Subtype.val (φ.symm_apply_apply ⟨x.1, x.2.1⟩)
      right_inv := fun y ↦ by
        ext
        dsimp
        exact congrArg Subtype.val (φ.apply_symm_apply ⟨y.1, y.2.1⟩)
      map_rel_iff' := by
        intro a b
        exact φ.map_rel_iff }
  have hsealed_iff : ∀ C : (G.induce (G.metricBall i k \ {i})).ConnectedComponent,
      IsSealedComponent G i k C ↔ IsSealedComponent G' i' k (ψ.connectedComponentEquiv C) := by
    intro C
    rw [isSealedComponent_def, isSealedComponent_def, huniv_iff]
    refine or_congr_right ?_
    constructor
    · intro hdisj
      rw [Set.disjoint_left]
      rintro y ⟨x', hx', rfl⟩ hyF
      let xSub := (C.isoEquivSupp ψ).symm ⟨x', hx'⟩
      have hx : xSub.1 ∈ C.supp := xSub.2
      have hx'eq : ψ xSub.1 = x' :=
        Subtype.ext_iff.mp ((C.isoEquivSupp ψ).apply_symm_apply ⟨x', hx'⟩)
      have hdist : G'.dist i' x'.1 = G.dist i xSub.1.1 := by
        have h1 := dist_eq_of_rootedBallIso hG hG' φ hφi ⟨xSub.1.1, xSub.1.2.1⟩
        have h2 : (φ ⟨xSub.1.1, xSub.1.2.1⟩).1 = x'.1 := congrArg Subtype.val hx'eq
        exact h2 ▸ h1
      rw [mem_metricSphere_iff_of_connected hG'] at hyF
      have hxF : xSub.1.1 ∈ G.metricSphere i k :=
        (mem_metricSphere_iff_of_connected hG).mpr (hdist.symm.trans hyF)
      exact Set.disjoint_left.mp hdisj ⟨xSub.1, hx, rfl⟩ hxF
    · intro hdisj
      rw [Set.disjoint_left]
      rintro y ⟨x, hx, rfl⟩ hyF
      let x' := ψ x
      have hx' : x' ∈ (ψ.connectedComponentEquiv C).supp := (C.isoEquivSupp ψ ⟨x, hx⟩).2
      have hdist : G'.dist i' x'.1 = G.dist i x.1 :=
        dist_eq_of_rootedBallIso hG hG' φ hφi ⟨x.1, x.2.1⟩
      rw [mem_metricSphere_iff_of_connected hG] at hyF
      have hx'F : x'.1 ∈ G'.metricSphere i' k :=
        (mem_metricSphere_iff_of_connected hG').mpr (hdist.trans hyF)
      exact Set.disjoint_left.mp hdisj ⟨x', hx', rfl⟩ hx'F
  have _ : Fintype {C // IsSealedComponent G i k C} := Fintype.ofFinite _
  have _ : Fintype {C' // IsSealedComponent G' i' k C'} := Fintype.ofFinite _
  let eSealed : {C // IsSealedComponent G i k C} ≃ {C' // IsSealedComponent G' i' k C'} :=
    { toFun := fun C ↦ ⟨ψ.connectedComponentEquiv C.1, (hsealed_iff C.1).mp C.2⟩
      invFun := fun C' ↦ ⟨ψ.connectedComponentEquiv.symm C'.1, by
        rw [hsealed_iff]
        simpa using C'.2⟩
      left_inv := fun C ↦ Subtype.ext (ψ.connectedComponentEquiv.left_inv C.1)
      right_inv := fun C' ↦ Subtype.ext (ψ.connectedComponentEquiv.right_inv C'.1) }
  have hncard_eq : ∀ C : {C // IsSealedComponent G i k C},
      (eSealed C).1.supp.ncard = C.1.supp.ncard := fun C ↦
    (Set.ncard_congr' (C.1.isoEquivSupp ψ)).symm
  have htot : totalSealedSize G i k = totalSealedSize G' i' k := by
    rw [totalSealedSize_eq_sum, totalSealedSize_eq_sum]
    exact Fintype.sum_equiv eSealed _ _ fun C ↦ (hncard_eq C).symm
  have hrange :
      (Set.range fun C : {C // IsSealedComponent G i k C} ↦ C.1.supp.ncard) =
        Set.range fun C' : {C' // IsSealedComponent G' i' k C'} ↦ C'.1.supp.ncard := by
    ext n
    simp only [Set.mem_range]
    constructor
    · rintro ⟨C, rfl⟩
      exact ⟨eSealed C, hncard_eq C⟩
    · rintro ⟨C', rfl⟩
      exact ⟨eSealed.symm C',
        (hncard_eq (eSealed.symm C')).symm.trans
          (congrArg (fun C ↦ C.1.supp.ncard) (eSealed.apply_symm_apply C'))⟩
  have hmax : maxSealedSize G i k = maxSealedSize G' i' k := by
    rw [maxSealedSize_def, maxSealedSize_def, hrange]
  rw [localDeletionCertificate_def, localDeletionCertificate_def, hcard, htot, hmax]

/-- If `(G, i)` and `(G', i')` have isomorphic rooted closed $k$-balls on finite connected
graphs of equal vertex cardinality, then
`localDeletionCertificate G i k ≤ vertexDeletionLoss G' i'`. -/
theorem localDeletionCertificate_le_of_rootedBallIso {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {G' : SimpleGraph W} (hG : G.Connected) (hG' : G'.Connected)
    (hcard : Nat.card V = Nat.card W) {i : V} {i' : W} {k : ℕ}
    (hiso : RootedBallIso G i G' i' k) :
    localDeletionCertificate G i k ≤ vertexDeletionLoss G' i' := by
  rw [localDeletionCertificate_eq_of_rootedBallIso hG hG' hcard hiso]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [localDeletionCertificate_zero]
    exact one_le_vertexDeletionLoss G' i'
  · exact localDeletionCertificate_le_vertexDeletionLoss hG' i' hk

private lemma dist_getVert_le {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v) (m : ℕ), G.dist u (p.getVert m) ≤ m
  | _, _, .nil, _ => by simp
  | _, _, .cons _ _, 0 => by simp
  | u, _, .cons (v := b) hadj q, m + 1 => by
    rw [Walk.getVert_cons_succ]
    have htri : G.dist u (q.getVert m) ≤ G.dist u b + G.dist b (q.getVert m) :=
      hadj.reachable.dist_triangle_left (q.getVert m)
    rw [dist_eq_one_iff_adj.mpr hadj] at htri
    have hle := dist_getVert_le q m
    omega

private lemma exists_mem_metricSphere_of_metricBall_ne_univ {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) (i : V) (k : ℕ) (huniv : G.metricBall i k ≠ Set.univ) :
    (G.metricSphere i k).Nonempty := by
  obtain ⟨w, hw⟩ := Set.ne_univ_iff_exists_notMem (G.metricBall i k) |>.mp huniv
  rw [mem_metricBall_iff_of_connected hG, not_le] at hw
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist i w
  refine ⟨p.getVert k, (mem_metricSphere_iff_of_connected hG).mpr ?_⟩
  have h1 : G.dist i (p.getVert k) ≤ k := dist_getVert_le p k
  have hrev : p.reverse.getVert (p.length - k) = p.getVert k := by
    rw [p.getVert_reverse]
    congr 1
    omega
  have h2 : G.dist (p.getVert k) w ≤ p.length - k := by
    rw [← hrev, dist_comm]
    exact dist_getVert_le p.reverse (p.length - k)
  have htri : G.dist i w ≤ G.dist i (p.getVert k) + G.dist (p.getVert k) w :=
    hG.dist_triangle
  omega

private lemma exists_boundary_of_walk {V : Type*} {G : SimpleGraph V} (B : Set V) :
    ∀ {u v : V} (q : G.Walk u v), u ∈ B → v ∉ B →
      ∃ (a b : V) (q₁ : G.Walk u a) (q₂ : G.Walk b v),
        a ∈ B ∧ b ∉ B ∧ G.Adj a b ∧ (∀ x ∈ q₁.support, x ∈ B) ∧
          q.length = q₁.length + 1 + q₂.length
  | _, _, .nil, hu, hv => absurd hu hv
  | u, v, .cons (v := w) hadj q', hu, hv => by
    by_cases hw : w ∈ B
    · obtain ⟨a, b, q₁, q₂, ha, hb, hab, hsupp, hlen⟩ := exists_boundary_of_walk B q' hw hv
      refine ⟨a, b, .cons hadj q₁, q₂, ha, hb, hab, fun x hx ↦ ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact hu
        · exact hsupp x hx
      · rw [Walk.length_cons, Walk.length_cons, hlen]
        omega
    · refine ⟨u, w, .nil, q', hu, hw, hadj, fun x hx ↦ ?_, ?_⟩
      · rw [Walk.support_nil, List.mem_singleton] at hx
        exact hx ▸ hu
      · simp [Walk.length_cons]
        omega

private lemma walk_transfer_of_mem {V : Type*} {G G' : SimpleGraph V} {S : Set V}
    (hSG : ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → G'.Adj a b) :
    ∀ {u v : V} (p : G.Walk u v), (∀ x ∈ p.support, x ∈ S) →
      ∃ q : G'.Walk u v, q.length = p.length
  | _, _, .nil, _ => ⟨.nil, rfl⟩
  | u, v, .cons (v := w) hadj p', hp => by
    have hu : u ∈ S := hp u (Walk.start_mem_support _)
    have hw : w ∈ S := hp w (List.mem_of_mem_tail (Walk.start_mem_support p'))
    obtain ⟨q', hq'⟩ := walk_transfer_of_mem hSG p' fun x hx ↦ hp x (List.mem_of_mem_tail hx)
    exact ⟨.cons (hSG u hu w hw hadj) q', by simp [hq']⟩

private lemma reachable_induce_compl_of_ball {V : Type*} {G G' : SimpleGraph V}
    {B : Set V} {i : V} (hball : ∀ a ∈ B, ∀ b ∈ B, G'.Adj a b ↔ G.Adj a b)
    {u v : ↥(B \ ({i} : Set V))} (hreach : (G.induce (B \ ({i} : Set V))).Reachable u v) :
    (G'.induce ({i}ᶜ : Set V)).Reachable ⟨u.1, u.2.2⟩ ⟨v.1, v.2.2⟩ := by
  obtain ⟨p⟩ := hreach
  induction p with
  | nil => exact Reachable.rfl
  | @cons a b c hadj _q ih =>
    have hadj' : (G'.induce ({i}ᶜ : Set V)).Adj ⟨a.1, a.2.2⟩ ⟨b.1, b.2.2⟩ :=
      (hball a.1 a.2.1 b.1 b.2.1).mpr hadj
    exact (Adj.reachable hadj').trans ih

private lemma mem_set_of_reachable_induce_compl {V : Type*} {G' : SimpleGraph V} {i : V}
    {S : Set V} (hclosed : ∀ u ∈ S, ∀ v ∈ ({i}ᶜ : Set V), G'.Adj u v → v ∈ S)
    {a b : ({i}ᶜ : Set V)} (hreach : (G'.induce ({i}ᶜ : Set V)).Reachable a b)
    (ha : a.1 ∈ S) : b.1 ∈ S := by
  obtain ⟨p⟩ := hreach
  induction p with
  | nil => exact ha
  | @cons u v _w hadj _q ih => exact ih (hclosed u.1 ha v.1 v.2 hadj)

/-- For any finite connected graph `G`, vertex `i`, and radius `k ≥ 1`, there exists a finite
connected graph `G'` on `V` having the same rooted $k$-ball around `i`, identical neighbor sets
on `G.metricBall i k \ G.metricSphere i k`, and
`vertexDeletionLoss G' i = localDeletionCertificate G i k`. -/
theorem exists_connected_sameRootedBall_vertexDeletionLoss_eq {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.Connected) (i : V) {k : ℕ} (hk : 1 ≤ k) :
    ∃ G' : SimpleGraph V, G'.Connected ∧ SameRootedBall G G' i k ∧
      (∀ x ∈ G.metricBall i k \ G.metricSphere i k, G'.neighborSet x = G.neighborSet x) ∧
      vertexDeletionLoss G' i = localDeletionCertificate G i k := by
  classical
  have : Nonempty V := hG.nonempty
  by_cases huniv : G.metricBall i k = Set.univ
  · refine ⟨G, hG, ⟨rfl, fun _ _ ↦ rfl, rfl⟩, fun _ _ ↦ rfl, ?_⟩
    exact (localDeletionCertificate_eq_of_metricBall_eq_univ hG i hk huniv).symm
  · obtain ⟨w₀, hw₀B⟩ := Set.ne_univ_iff_exists_notMem (G.metricBall i k) |>.mp huniv
    obtain ⟨z₀, hz₀F⟩ := exists_mem_metricSphere_of_metricBall_ne_univ hG i k huniv
    let B : Set V := G.metricBall i k
    let F : Set V := G.metricSphere i k
    let T : Set V := F ∪ (Bᶜ \ {w₀})
    have hw₀T : w₀ ∉ T := by
      rintro (hw₀F | ⟨_, hw₀_ne⟩)
      · exact hw₀B (G.metricSphere_subset_metricBall i k hw₀F)
      · exact hw₀_ne rfl
    let G' : SimpleGraph V :=
      { Adj := fun u v ↦ (u ∈ B ∧ v ∈ B ∧ G.Adj u v) ∨ (u = w₀ ∧ v ∈ T) ∨ (v = w₀ ∧ u ∈ T)
        symm := ⟨by
          rintro u v (⟨hu, hv, huv⟩ | ⟨rfl, hv⟩ | ⟨rfl, hu⟩)
          · exact Or.inl ⟨hv, hu, huv.symm⟩
          · exact Or.inr (Or.inr ⟨rfl, hv⟩)
          · exact Or.inr (Or.inl ⟨rfl, hu⟩)⟩
        loopless := ⟨by
          rintro u (⟨_, _, huu⟩ | ⟨rfl, huT⟩ | ⟨rfl, huT⟩)
          · exact G.irrefl huu
          · exact hw₀T huT
          · exact hw₀T huT⟩ }
    have hG'_ball_adj : ∀ a ∈ B, ∀ b ∈ B, G'.Adj a b ↔ G.Adj a b := by
      intro a ha b hb
      refine ⟨?_, fun hab ↦ Or.inl ⟨ha, hb, hab⟩⟩
      rintro (⟨_, _, hab⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩)
      · exact hab
      · exact absurd ha hw₀B
      · exact absurd hb hw₀B
    have hG_adj_mem_B : ∀ x ∈ B \ F, ∀ y : V, G.Adj x y → y ∈ B := by
      intro x ⟨hxB, hxF⟩ y hxy
      rw [mem_metricBall_iff_of_connected hG] at hxB ⊢
      rw [mem_metricSphere_iff_of_connected hG] at hxF
      have htri : G.dist i y ≤ G.dist i x + G.dist x y := hG.dist_triangle
      rw [dist_eq_one_iff_adj.mpr hxy] at htri
      omega
    have hnbr : ∀ x ∈ B \ F, G'.neighborSet x = G.neighborSet x := by
      intro x hx
      ext y
      simp only [mem_neighborSet]
      have hxT : x ∉ T := fun h ↦ h.elim hx.2 fun ⟨h1, _⟩ ↦ h1 hx.1
      refine ⟨?_, fun hxy ↦ Or.inl ⟨hx.1, hG_adj_mem_B x hx y hxy, hxy⟩⟩
      rintro (⟨_, _, hxy⟩ | ⟨rfl, _⟩ | ⟨_, h⟩)
      · exact hxy
      · exact absurd hx.1 hw₀B
      · exact absurd h hxT
    have hreach_B : ∀ v ∈ B, ∃ q : G'.Walk i v, q.length = G.dist i v := by
      intro v hvB
      obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist i v
      have hpB : ∀ x ∈ p.support, x ∈ B := by
        intro x hx
        have hlen : (p.takeUntil x hx).length = G.dist i x :=
          length_eq_dist_of_subwalk hp (p.isSubwalk_takeUntil hx)
        have hle : G.dist i x ≤ G.dist i v :=
          hlen ▸ (p.length_takeUntil_le_length hx).trans hp.le
        exact (mem_metricBall_iff_of_connected hG).mpr
          (hle.trans ((mem_metricBall_iff_of_connected hG).mp hvB))
      obtain ⟨q, hq⟩ :=
        walk_transfer_of_mem (fun a ha b hb h ↦ (hG'_ball_adj a ha b hb).mpr h) p hpB
      exact ⟨q, hq.trans hp⟩
    have hwalk_exit : ∀ {v : V} (q : G'.Walk i v), v ∉ B → k + 1 ≤ q.length := by
      intro v q hvB
      obtain ⟨a, b, q₁, q₂, haB, hbB, hab, hsupp, hlen⟩ :=
        exists_boundary_of_walk B q (G.self_mem_metricBall i k) hvB
      have haF : a ∈ F := by
        rcases hab with ⟨_, hbB', _⟩ | ⟨rfl, _⟩ | ⟨rfl, haT⟩
        · exact absurd hbB' hbB
        · exact absurd haB hw₀B
        · exact haT.elim id fun ⟨haBc, _⟩ ↦ absurd haB haBc
      obtain ⟨q₁G, hq₁G⟩ :=
        walk_transfer_of_mem (fun x hx y hy h ↦ (hG'_ball_adj x hx y hy).mp h) q₁ hsupp
      have hdist_a : G.dist i a = k := (mem_metricSphere_iff_of_connected hG).mp haF
      have hk_le : k ≤ q₁.length := by
        rw [← hdist_a, ← hq₁G]
        exact dist_le q₁G
      omega
    have hconn' : G'.Connected := by
      rw [connected_iff_exists_forall_reachable]
      refine ⟨i, fun v ↦ ?_⟩
      by_cases hvB : v ∈ B
      · exact ⟨(hreach_B v hvB).choose⟩
      · obtain ⟨qz, _⟩ := hreach_B z₀ (G.metricSphere_subset_metricBall i k hz₀F)
        have hiw₀ : G'.Reachable i w₀ :=
          Reachable.trans ⟨qz⟩ (Adj.reachable (Or.inr (Or.inr ⟨rfl, Or.inl hz₀F⟩)))
        by_cases hvw₀ : v = w₀
        · exact hvw₀ ▸ hiw₀
        · exact hiw₀.trans (Adj.reachable (Or.inr (Or.inl ⟨rfl, Or.inr ⟨hvB, hvw₀⟩⟩)))
    have hsame : SameRootedBall G G' i k := by
      refine ⟨?_, ?_, SimpleGraph.ext (funext₂ fun a b ↦ propext (hG'_ball_adj a.1 a.2 b.1 b.2))⟩
      · ext v
        rw [mem_metricBall_iff_of_connected hconn']
        by_cases hvB : v ∈ B
        · exact ⟨fun _ ↦ hvB, fun _ ↦
            (dist_le (hreach_B v hvB).choose).trans
              ((hreach_B v hvB).choose_spec.le.trans ((mem_metricBall_iff_of_connected hG).mp hvB))⟩
        · refine ⟨fun hle ↦ ?_, fun h ↦ absurd h hvB⟩
          obtain ⟨q, hq⟩ := hconn'.exists_walk_length_eq_dist i v
          have hk1 := hwalk_exit q hvB
          omega
      · intro v hvB
        refine le_antisymm ((hreach_B v hvB).choose_spec ▸ dist_le (hreach_B v hvB).choose) ?_
        obtain ⟨q, hq⟩ := hconn'.exists_walk_length_eq_dist i v
        rw [← hq]
        by_cases hsupp : ∀ x ∈ q.support, x ∈ B
        · obtain ⟨qG, hqG⟩ :=
            walk_transfer_of_mem (fun x hx y hy h ↦ (hG'_ball_adj x hx y hy).mp h) q hsupp
          exact hqG ▸ dist_le qG
        · push Not at hsupp
          obtain ⟨x, hx, hxB⟩ := hsupp
          have hk1 := hwalk_exit (q.takeUntil x hx) hxB
          have hle1 := q.length_takeUntil_le_length hx
          have hle2 := (mem_metricBall_iff_of_connected hG).mp hvB
          omega
    refine ⟨G', hconn', hsame, hnbr, ?_⟩
    rw [vertexDeletionLoss_def, localDeletionCertificate_def]
    congr 1
    let U : Set V := ⋃ C : {C // IsSealedComponent G i k C}, Subtype.val '' C.1.supp
    let R : Set V := ({i}ᶜ : Set V) \ U
    have hw₀i : w₀ ≠ i := fun h ↦ hw₀B (h ▸ G.self_mem_metricBall i k)
    have hw₀U : w₀ ∉ U := fun h ↦ by
      rcases Set.mem_iUnion.mp h with ⟨_, y, _, rfl⟩
      exact hw₀B y.2.1
    have hsealed_adj_closed :
        ∀ C : {C // IsSealedComponent G i k C},
          ∀ u ∈ Subtype.val '' C.1.supp, ∀ v ∈ ({i}ᶜ : Set V),
            G'.Adj u v → v ∈ Subtype.val '' C.1.supp := by
      rintro C u ⟨⟨u', hu'B, hu'i⟩, huC, rfl⟩ v hv huv
      have hu'F : u' ∉ F := C.2.elim (fun h ↦ absurd h huniv)
        (fun hdisj ↦ Set.disjoint_left.mp hdisj ⟨⟨u', hu'B, hu'i⟩, huC, rfl⟩)
      have huvG : G.Adj u' v := by rw [← mem_neighborSet, ← hnbr u' ⟨hu'B, hu'F⟩]; exact huv
      have hvB : v ∈ B := hG_adj_mem_B u' ⟨hu'B, hu'F⟩ v huvG
      refine ⟨⟨v, hvB, hv⟩, ?_, rfl⟩
      rw [ConnectedComponent.mem_supp_iff] at huC ⊢
      have hadjS : (G.induce (B \ {i})).Adj ⟨u', hu'B, hu'i⟩ ⟨v, hvB, hv⟩ := huvG
      exact (ConnectedComponent.connectedComponentMk_eq_of_adj hadjS).symm.trans huC
    let D_R : (G'.induce ({i}ᶜ : Set V)).ConnectedComponent :=
      (G'.induce ({i}ᶜ : Set V)).connectedComponentMk ⟨w₀, hw₀i⟩
    have hD_R_supp : Subtype.val '' D_R.supp = R := by
      refine Set.Subset.antisymm ?_ ?_
      · rintro y ⟨y', hy'D, rfl⟩
        refine ⟨y'.2, fun hy'U ↦ ?_⟩
        rcases Set.mem_iUnion.mp hy'U with ⟨C, hy'C⟩
        exact hw₀U (Set.mem_iUnion.mpr ⟨C, mem_set_of_reachable_induce_compl
          (hsealed_adj_closed C) (ConnectedComponent.exact hy'D) hy'C⟩)
      · intro x ⟨hxi, hxU⟩
        refine ⟨⟨x, hxi⟩, ?_, rfl⟩
        rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
        by_cases hxB : x ∈ B
        · let C_x := (G.induce (B \ {i})).connectedComponentMk ⟨x, hxB, hxi⟩
          have hnot_sealed : ¬ IsSealedComponent G i k C_x := fun hs ↦
            hxU (Set.mem_iUnion.mpr ⟨⟨C_x, hs⟩, ⟨⟨x, hxB, hxi⟩, rfl, rfl⟩⟩)
          rw [isSealedComponent_def, not_or, Set.not_disjoint_iff] at hnot_sealed
          obtain ⟨z, ⟨z_sub, hzC, rfl⟩, hzF⟩ := hnot_sealed.2
          have hreach' := reachable_induce_compl_of_ball hG'_ball_adj
            (ConnectedComponent.exact hzC.symm)
          have hzw₀ : (G'.induce ({i}ᶜ : Set V)).Adj ⟨z_sub.1, z_sub.2.2⟩ ⟨w₀, hw₀i⟩ :=
            Or.inr (Or.inr ⟨rfl, Or.inl hzF⟩)
          exact hreach'.trans (Adj.reachable hzw₀)
        · by_cases hxw₀ : x = w₀
          · subst hxw₀
            exact Reachable.rfl
          · exact (Adj.reachable (Or.inr (Or.inl ⟨rfl, Or.inr ⟨hxB, hxw₀⟩⟩) :
              (G'.induce ({i}ᶜ : Set V)).Adj ⟨w₀, hw₀i⟩ ⟨x, hxi⟩)).symm
    have hD_sealed : ∀ C : {C // IsSealedComponent G i k C},
        ∃ D : (G'.induce ({i}ᶜ : Set V)).ConnectedComponent,
          Subtype.val '' D.supp = Subtype.val '' C.1.supp := by
      rintro ⟨C, hC⟩
      obtain ⟨x₀, hx₀C⟩ := C.exists_rep
      change (G.induce (B \ {i})).connectedComponentMk x₀ = C at hx₀C
      subst hx₀C
      let D := (G'.induce ({i}ᶜ : Set V)).connectedComponentMk ⟨x₀.1, x₀.2.2⟩
      refine ⟨D, Set.Subset.antisymm ?_ ?_⟩
      · rintro y ⟨y', hy'D, rfl⟩
        exact mem_set_of_reachable_induce_compl (hsealed_adj_closed ⟨_, hC⟩)
          (ConnectedComponent.exact hy'D.symm)
          ⟨x₀, ConnectedComponent.connectedComponentMk_mem, rfl⟩
      · rintro y ⟨y', hy'C, rfl⟩
        refine ⟨⟨y'.1, y'.2.2⟩, ?_, rfl⟩
        rw [ConnectedComponent.mem_supp_iff] at hy'C ⊢
        exact (ConnectedComponent.sound (reachable_induce_compl_of_ball hG'_ball_adj
          (ConnectedComponent.exact hy'C.symm))).symm
    have hR_ncard : D_R.supp.ncard = Nat.card V - 1 - totalSealedSize G i k := by
      rw [← Set.ncard_image_of_injective _ Subtype.coe_injective, hD_R_supp,
        Set.ncard_sdiff (sealedUnion_subset_compl G i k) (Set.toFinite _),
        Set.ncard_compl ({i} : Set V) (Set.toFinite _), Set.ncard_singleton,
        ← totalSealedSize_def]
    have _ : Nonempty ({i}ᶜ : Set V) := ⟨⟨w₀, hw₀i⟩⟩
    refine le_antisymm ?_ ?_
    · obtain ⟨D, hD⟩ :=
        exists_connectedComponent_ncard_eq_largestComponentOrder (G'.induce ({i}ᶜ : Set V))
      rw [induceMaxComponentCard_def, ← hD]
      obtain ⟨y, hyD⟩ := D.exists_rep
      by_cases hyU : y.1 ∈ U
      · rcases Set.mem_iUnion.mp hyU with ⟨C, hyC⟩
        obtain ⟨D_C, hD_C⟩ := hD_sealed C
        obtain ⟨y', hy'D_C, hy'y⟩ := (hD_C ▸ hyC : y.1 ∈ Subtype.val '' D_C.supp)
        obtain rfl : y = y' := Subtype.ext hy'y.symm
        have hncard : D.supp.ncard = C.1.supp.ncard := by
          rw [ConnectedComponent.eq_of_common_vertex hyD hy'D_C,
            ← Set.ncard_image_of_injective _ Subtype.coe_injective, hD_C,
            Set.ncard_image_of_injective _ Subtype.coe_injective]
        rw [hncard]
        exact le_trans (le_csSup (bddAbove_range_sealed_ncard G i k) (Set.mem_range_self C))
          (le_max_right _ _)
      · obtain ⟨y', hy'D_R, hy'y⟩ := (hD_R_supp ▸ ⟨y.2, hyU⟩ : y.1 ∈ Subtype.val '' D_R.supp)
        obtain rfl : y = y' := Subtype.ext hy'y.symm
        rw [ConnectedComponent.eq_of_common_vertex hyD hy'D_R, hR_ncard]
        exact le_max_left _ _
    · refine max_le ?_ ?_
      · rw [← hR_ncard, induceMaxComponentCard_def]
        exact ncard_supp_le_largestComponentOrder (G'.induce ({i}ᶜ : Set V)) D_R
      · rcases isEmpty_or_nonempty {C // IsSealedComponent G i k C} with hE | hNE
        · rw [maxSealedSize_def, Set.range_eq_empty, csSup_empty, Nat.bot_eq_zero]
          exact Nat.zero_le _
        · obtain ⟨Cstar, hCstar⟩ :=
            Nat.sSup_mem (Set.range_nonempty _) (bddAbove_range_sealed_ncard G i k)
          change Cstar.1.supp.ncard = _ at hCstar
          obtain ⟨D_C, hD_C⟩ := hD_sealed Cstar
          have hncard : D_C.supp.ncard = maxSealedSize G i k := by
            rw [← Set.ncard_image_of_injective _ Subtype.coe_injective, hD_C,
              Set.ncard_image_of_injective _ Subtype.coe_injective, hCstar, maxSealedSize_def]
          rw [← hncard, induceMaxComponentCard_def]
          exact ncard_supp_le_largestComponentOrder (G'.induce ({i}ᶜ : Set V)) D_C

end Properties

/-! ### 3. Path Graph Evaluation and Concrete Witness -/

section PathGraph

private lemma mem_pathBall_sdiff_iff {m k : ℕ} (hm : 0 < m) {i v : Fin m} :
    v ∈ (pathGraph m).metricBall i k \ ({i} : Set (Fin m)) ↔
      Int.natAbs ((i.val : ℤ) - (v.val : ℤ)) ≤ k ∧ v ≠ i := by
  have hconn : (pathGraph m).Connected := connected_pathGraph.mpr hm.ne'
  rw [Set.mem_sdiff, mem_metricBall_iff_of_connected hconn, dist_pathGraph, Set.mem_singleton_iff]

private lemma reachable_induce_pathGraph_sdiff_left {m k : ℕ} (i : Fin m) :
    ∀ (d : ℕ) (a b : Fin m)
      (ha : a ∈ (pathGraph m).metricBall i k \ ({i} : Set (Fin m)))
      (hb : b ∈ (pathGraph m).metricBall i k \ ({i} : Set (Fin m))),
      a.val + d = b.val → b.val < i.val →
        ((pathGraph m).induce ((pathGraph m).metricBall i k \ ({i} : Set (Fin m)))).Reachable
          ⟨a, ha⟩ ⟨b, hb⟩
  | 0, a, b, ha, hb, hab, _ => by
    obtain rfl : a = b := Fin.ext (by omega)
    exact Reachable.rfl
  | d + 1, a, b, ha, hb, hab, hbi => by
    have haB := (mem_pathBall_sdiff_iff (by omega)).mp ha
    let a' : Fin m := ⟨a.val + 1, by omega⟩
    have ha'B : a' ∈ (pathGraph m).metricBall i k \ ({i} : Set (Fin m)) := by
      rw [mem_pathBall_sdiff_iff (by omega)]
      refine ⟨by dsimp [a']; omega, fun h ↦ ?_⟩
      have hval := congrArg Fin.val h
      dsimp [a'] at hval
      omega
    have hadj : ((pathGraph m).induce ((pathGraph m).metricBall i k \ ({i} : Set (Fin m)))).Adj
        ⟨a, ha⟩ ⟨a', ha'B⟩ :=
      pathGraph_adj.mpr (.inl rfl)
    exact (Adj.reachable hadj).trans
      (reachable_induce_pathGraph_sdiff_left i d a' b ha'B hb (by dsimp [a']; omega) hbi)

private lemma reachable_induce_pathGraph_sdiff_right {m k : ℕ} (i : Fin m) :
    ∀ (d : ℕ) (a b : Fin m)
      (ha : a ∈ (pathGraph m).metricBall i k \ ({i} : Set (Fin m)))
      (hb : b ∈ (pathGraph m).metricBall i k \ ({i} : Set (Fin m))),
      a.val + d = b.val → i.val < a.val →
        ((pathGraph m).induce ((pathGraph m).metricBall i k \ ({i} : Set (Fin m)))).Reachable
          ⟨a, ha⟩ ⟨b, hb⟩
  | 0, a, b, ha, hb, hab, _ => by
    obtain rfl : a = b := Fin.ext (by omega)
    exact Reachable.rfl
  | d + 1, a, b, ha, hb, hab, hia => by
    have hbB := (mem_pathBall_sdiff_iff (by omega)).mp hb
    let a' : Fin m := ⟨a.val + 1, by omega⟩
    have ha'B : a' ∈ (pathGraph m).metricBall i k \ ({i} : Set (Fin m)) := by
      rw [mem_pathBall_sdiff_iff (by omega)]
      refine ⟨by dsimp [a']; omega, fun h ↦ ?_⟩
      have hval := congrArg Fin.val h
      dsimp [a'] at hval
      omega
    have ha'i : i.val < a'.val := by dsimp [a']; omega
    have hadj : ((pathGraph m).induce ((pathGraph m).metricBall i k \ ({i} : Set (Fin m)))).Adj
        ⟨a, ha⟩ ⟨a', ha'B⟩ :=
      pathGraph_adj.mpr (.inl rfl)
    exact (Adj.reachable hadj).trans
      (reachable_induce_pathGraph_sdiff_right i d a' b ha'B hb (by dsimp [a']; omega) ha'i)

private lemma reachable_induce_pathGraph_sdiff_iff {m k : ℕ} (i : Fin m)
    (u v : ↥((pathGraph m).metricBall i k \ ({i} : Set (Fin m)))) :
    ((pathGraph m).induce ((pathGraph m).metricBall i k \ ({i} : Set (Fin m)))).Reachable u v ↔
      (u.1.val < i.val ↔ v.1.val < i.val) := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => exact Iff.rfl
    | @cons a b c hadj _q ih =>
      have hstep : a.1.val + 1 = b.1.val ∨ b.1.val + 1 = a.1.val := pathGraph_adj.mp hadj
      have hai : a.1.val ≠ i.val := Fin.val_ne_of_ne a.2.2
      have hbi : b.1.val ≠ i.val := Fin.val_ne_of_ne b.2.2
      have hab : a.1.val < i.val ↔ b.1.val < i.val := by omega
      exact hab.trans ih
  · intro hlt
    by_cases hu : u.1.val < i.val
    · have hv : v.1.val < i.val := hlt.mp hu
      rcases le_total u.1.val v.1.val with huv | hvu
      · exact reachable_induce_pathGraph_sdiff_left i (v.1.val - u.1.val) u.1 v.1 u.2 v.2
          (by omega) hv
      · exact (reachable_induce_pathGraph_sdiff_left i (u.1.val - v.1.val) v.1 u.1 v.2 u.2
          (by omega) hu).symm
    · have hv : ¬ (v.1.val < i.val) := fun h ↦ hu (hlt.mpr h)
      have hui : i.val < u.1.val := lt_of_le_of_ne (not_lt.mp hu) (Fin.val_ne_of_ne u.2.2).symm
      have hvi : i.val < v.1.val := lt_of_le_of_ne (not_lt.mp hv) (Fin.val_ne_of_ne v.2.2).symm
      rcases le_total u.1.val v.1.val with huv | hvu
      · exact reachable_induce_pathGraph_sdiff_right i (v.1.val - u.1.val) u.1 v.1 u.2 v.2
          (by omega) hui
      · exact (reachable_induce_pathGraph_sdiff_right i (u.1.val - v.1.val) v.1 u.1 v.2 u.2
          (by omega) hvi).symm

private lemma ncard_setOf_val_lt {m n : ℕ} (hnm : n ≤ m) :
    ({v : Fin m | v.val < n} : Set (Fin m)).ncard = n := by
  let f : Fin n → Fin m := fun j ↦ ⟨j.val, by omega⟩
  have hinj : Function.Injective f := fun a b h ↦ Fin.ext (Fin.mk.inj h)
  have hrange : Set.range f = {v : Fin m | v.val < n} := by
    ext v
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ j.isLt, fun hv ↦ ⟨⟨v.val, hv⟩, Fin.ext rfl⟩⟩
  rw [← hrange, ← Nat.card_coe_set_eq, Nat.card_congr (Equiv.ofInjective f hinj).symm,
    Nat.card_fin]

private lemma ncard_setOf_lt_val {m n : ℕ} (hnm : n < m) :
    ({v : Fin m | n < v.val} : Set (Fin m)).ncard = m - 1 - n := by
  let f : Fin (m - 1 - n) → Fin m := fun j ↦ ⟨n + 1 + j.val, by omega⟩
  have hinj : Function.Injective f := fun a b h ↦ Fin.ext (by have := Fin.mk.inj h; omega)
  have hrange : Set.range f = {v : Fin m | n < v.val} := by
    ext v
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    refine ⟨?_, fun hv ↦ ⟨⟨v.val - (n + 1), by omega⟩,
      Fin.ext (by change n + 1 + (v.val - (n + 1)) = v.val; omega)⟩⟩
    rintro ⟨j, rfl⟩
    change n < n + 1 + j.val
    omega
  rw [← hrange, ← Nat.card_coe_set_eq, Nat.card_congr (Equiv.ofInjective f hinj).symm,
    Nat.card_fin]

private lemma totalSealedSize_and_maxSealedSize_of_unique_sealed {V : Type*} (G : SimpleGraph V)
    (i : V) (k : ℕ) (C0 : {C // IsSealedComponent G i k C})
    (huniq : ∀ C : {C // IsSealedComponent G i k C}, C = C0) :
    totalSealedSize G i k = C0.1.supp.ncard ∧ maxSealedSize G i k = C0.1.supp.ncard := by
  have hunion :
      (⋃ C : {C // IsSealedComponent G i k C}, Subtype.val '' C.1.supp) =
        Subtype.val '' C0.1.supp :=
    Set.Subset.antisymm (Set.iUnion_subset fun C ↦ by rw [huniq C])
      (Set.subset_iUnion (fun C : {C // IsSealedComponent G i k C} ↦ Subtype.val '' C.1.supp) C0)
  have htot : totalSealedSize G i k = C0.1.supp.ncard := by
    rw [totalSealedSize_def, hunion, Set.ncard_image_of_injective _ Subtype.coe_injective]
  have hrange :
      (Set.range fun C : {C // IsSealedComponent G i k C} ↦ C.1.supp.ncard) =
        {C0.1.supp.ncard} := by
    ext n
    simp only [Set.mem_range, Set.mem_singleton_iff]
    exact ⟨fun ⟨C, hC⟩ ↦ hC ▸ by rw [huniq C], fun hn ↦ ⟨C0, hn.symm⟩⟩
  exact ⟨htot, by rw [maxSealedSize_def, hrange, csSup_singleton]⟩

/-- Explicit evaluation of the $k$-local deletion certificate on `pathGraph m` for `k ≥ 1`
and `m ≥ 2 * k + 2`. -/
theorem localDeletionCertificate_pathGraph {m k : ℕ} (hk : 1 ≤ k) (hm : 2 * k + 2 ≤ m)
    (i : Fin m) :
    localDeletionCertificate (pathGraph m) i k =
      if i.val < k then i.val + 1 else if i.val ≤ m - 1 - k then 1 else m - i.val := by
  have hm0 : 0 < m := by omega
  have hconn : (pathGraph m).Connected := connected_pathGraph.mpr hm0.ne'
  let S := (pathGraph m).metricBall i k \ ({i} : Set (Fin m))
  have hnuniv : (pathGraph m).metricBall i k ≠ Set.univ := by
    intro huniv
    by_cases hik : i.val ≤ k
    · have hmem := (mem_metricBall_iff_of_connected hconn).mp
        (huniv ▸ Set.mem_univ (⟨m - 1, by omega⟩ : Fin m))
      rw [dist_pathGraph] at hmem
      change Int.natAbs ((i.val : ℤ) - ((m - 1 : ℕ) : ℤ)) ≤ k at hmem
      omega
    · have hmem := (mem_metricBall_iff_of_connected hconn).mp
        (huniv ▸ Set.mem_univ (⟨0, hm0⟩ : Fin m))
      rw [dist_pathGraph] at hmem
      change Int.natAbs ((i.val : ℤ) - ((0 : ℕ) : ℤ)) ≤ k at hmem
      omega
  have hnot_sealed :
      ∀ (C : ((pathGraph m).induce S).ConnectedComponent) (x : ↥S),
        x ∈ C.supp → ∀ z : Fin m, z ∈ S → (x.1.val < i.val ↔ z.val < i.val) →
          Int.natAbs ((i.val : ℤ) - (z.val : ℤ)) = k →
            ¬ IsSealedComponent (pathGraph m) i k C := by
    rintro C x hx z hzS hside hdist (huniv | hdisj)
    · exact hnuniv huniv
    · have hzC : (⟨z, hzS⟩ : ↥S) ∈ C.supp := by
        rw [ConnectedComponent.mem_supp_iff] at hx ⊢
        exact (ConnectedComponent.sound
          ((reachable_induce_pathGraph_sdiff_iff i x ⟨z, hzS⟩).mpr hside)).symm.trans hx
      have hzF : z ∈ (pathGraph m).metricSphere i k := by
        rw [mem_metricSphere_iff_of_connected hconn, dist_pathGraph]
        exact hdist
      exact Set.disjoint_left.mp hdisj ⟨⟨z, hzS⟩, hzC, rfl⟩ hzF
  have hnot_sealed_left :
      k ≤ i.val →
        ∀ C : ((pathGraph m).induce S).ConnectedComponent,
          ∀ x : ↥S, x ∈ C.supp → x.1.val < i.val → ¬ IsSealedComponent (pathGraph m) i k C := by
    intro hki C x hx hxi
    refine hnot_sealed C x hx ⟨i.val - k, by omega⟩ ((mem_pathBall_sdiff_iff hm0).mpr ?_)
      (by change x.1.val < i.val ↔ i.val - k < i.val; omega)
      (by change Int.natAbs ((i.val : ℤ) - ((i.val - k : ℕ) : ℤ)) = k; omega)
    exact ⟨by change Int.natAbs ((i.val : ℤ) - ((i.val - k : ℕ) : ℤ)) ≤ k; omega,
      fun h ↦ by have := congrArg Fin.val h; change i.val - k = i.val at this; omega⟩
  have hnot_sealed_right :
      i.val ≤ m - 1 - k →
        ∀ C : ((pathGraph m).induce S).ConnectedComponent,
          ∀ x : ↥S, x ∈ C.supp → i.val < x.1.val → ¬ IsSealedComponent (pathGraph m) i k C := by
    intro hik C x hx hix
    refine hnot_sealed C x hx ⟨i.val + k, by omega⟩ ((mem_pathBall_sdiff_iff hm0).mpr ?_)
      (by change x.1.val < i.val ↔ i.val + k < i.val; omega)
      (by change Int.natAbs ((i.val : ℤ) - ((i.val + k : ℕ) : ℤ)) = k; omega)
    exact ⟨by change Int.natAbs ((i.val : ℤ) - ((i.val + k : ℕ) : ℤ)) ≤ k; omega,
      fun h ↦ by have := congrArg Fin.val h; change i.val + k = i.val at this; omega⟩
  have hzero_cert :
      IsEmpty {C // IsSealedComponent (pathGraph m) i k C} →
        localDeletionCertificate (pathGraph m) i k = 1 := by
    intro hE
    have htot : totalSealedSize (pathGraph m) i k = 0 := by
      rw [totalSealedSize_def, Set.iUnion_of_empty, Set.ncard_empty]
    have hmax : maxSealedSize (pathGraph m) i k = 0 := by
      rw [maxSealedSize_def, Set.range_eq_empty, csSup_empty, Nat.bot_eq_zero]
    rw [localDeletionCertificate_def, htot, hmax, Nat.card_fin]
    omega
  have hside_size :
      ∀ (x₀ : Fin m) (hx₀S : x₀ ∈ S) (P : Fin m → Prop),
        Subtype.val '' (((pathGraph m).induce S).connectedComponentMk ⟨x₀, hx₀S⟩).supp =
          {v : Fin m | P v} →
        (∀ v, P v → v ∉ (pathGraph m).metricSphere i k) →
        (∀ (C : ((pathGraph m).induce S).ConnectedComponent) (x : ↥S),
          x ∈ C.supp → ¬ P x.1 → ¬ IsSealedComponent (pathGraph m) i k C) →
        totalSealedSize (pathGraph m) i k = ({v : Fin m | P v} : Set (Fin m)).ncard ∧
          maxSealedSize (pathGraph m) i k = ({v : Fin m | P v} : Set (Fin m)).ncard := by
    intro x₀ hx₀S P himg hdisjF hother
    let C₀ := ((pathGraph m).induce S).connectedComponentMk ⟨x₀, hx₀S⟩
    have hC₀ : IsSealedComponent (pathGraph m) i k C₀ :=
      Or.inr (Set.disjoint_left.mpr fun v hv hvF ↦ hdisjF v ((Set.ext_iff.mp himg v).mp hv) hvF)
    have huniq : ∀ C : {C // IsSealedComponent (pathGraph m) i k C}, C = ⟨C₀, hC₀⟩ := by
      rintro ⟨C, hC⟩
      obtain ⟨x, hx⟩ := C.exists_rep
      by_cases hPx : P x.1
      · rcases (Set.ext_iff.mp himg x.1).mpr hPx with ⟨y, hy, hyx⟩
        exact Subtype.ext (ConnectedComponent.eq_of_common_vertex hx ((Subtype.ext hyx) ▸ hy))
      · exact absurd hC (hother C x hx hPx)
    obtain ⟨htot, hmax⟩ :=
      totalSealedSize_and_maxSealedSize_of_unique_sealed (pathGraph m) i k ⟨C₀, hC₀⟩ huniq
    have hncard : C₀.supp.ncard = ({v : Fin m | P v} : Set (Fin m)).ncard := by
      rw [← Set.ncard_image_of_injective _ Subtype.coe_injective, himg]
    exact ⟨htot.trans hncard, hmax.trans hncard⟩
  split_ifs with h1 h2
  · by_cases hi0 : i.val = 0
    · refine (hzero_cert ⟨fun ⟨C, hC⟩ ↦ ?_⟩).trans (by omega)
      obtain ⟨x, hx⟩ := C.exists_rep
      exact hnot_sealed_right (by omega) C x hx
        (lt_of_le_of_ne (by omega) (Fin.val_ne_of_ne x.2.2).symm) hC
    · let x₀ : Fin m := ⟨0, hm0⟩
      have hx₀S : x₀ ∈ S := (mem_pathBall_sdiff_iff hm0).mpr
        ⟨by change Int.natAbs ((i.val : ℤ) - ((0 : ℕ) : ℤ)) ≤ k; omega,
          fun h ↦ hi0 (congrArg Fin.val h).symm⟩
      have himg_L : Subtype.val '' (((pathGraph m).induce S).connectedComponentMk ⟨x₀, hx₀S⟩).supp =
          {v : Fin m | v.val < i.val} := by
        ext v
        simp only [Set.mem_image, ConnectedComponent.mem_supp_iff, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨v', hv', rfl⟩
          exact (reachable_induce_pathGraph_sdiff_iff i ⟨x₀, hx₀S⟩ v').mp
            (ConnectedComponent.exact hv'.symm) |>.mp (by change 0 < i.val; omega)
        · intro hvi
          have hvS : v ∈ S := (mem_pathBall_sdiff_iff hm0).mpr ⟨by omega, fun h ↦ by subst h; omega⟩
          exact ⟨⟨v, hvS⟩, (ConnectedComponent.sound
            ((reachable_induce_pathGraph_sdiff_iff i ⟨x₀, hx₀S⟩ ⟨v, hvS⟩).mpr
              (by change 0 < i.val ↔ v.val < i.val; omega))).symm, rfl⟩
      obtain ⟨htot, hmax⟩ := hside_size x₀ hx₀S (fun v ↦ v.val < i.val) himg_L
        (fun v hvi hvF ↦ by
          rw [mem_metricSphere_iff_of_connected hconn, dist_pathGraph] at hvF; omega)
        (fun C x hx hnot ↦ hnot_sealed_right (by omega) C x hx
          (lt_of_le_of_ne (not_lt.mp hnot) (Fin.val_ne_of_ne x.2.2).symm))
      rw [localDeletionCertificate_def, htot, hmax, ncard_setOf_val_lt (by omega), Nat.card_fin]
      omega
  · refine hzero_cert ⟨fun ⟨C, hC⟩ ↦ ?_⟩
    obtain ⟨x, hx⟩ := C.exists_rep
    rcases lt_trichotomy x.1.val i.val with hlt | heq | hgt
    · exact hnot_sealed_left (not_lt.mp h1) C x hx hlt hC
    · exact x.2.2 (Fin.ext heq)
    · exact hnot_sealed_right h2 C x hx hgt hC
  · by_cases him : i.val = m - 1
    · refine (hzero_cert ⟨fun ⟨C, hC⟩ ↦ ?_⟩).trans (by omega)
      obtain ⟨x, hx⟩ := C.exists_rep
      exact hnot_sealed_left (not_lt.mp h1) C x hx
        (lt_of_le_of_ne (by omega) (Fin.val_ne_of_ne x.2.2)) hC
    · let x₀ : Fin m := ⟨m - 1, by omega⟩
      have hx₀S : x₀ ∈ S := (mem_pathBall_sdiff_iff hm0).mpr
        ⟨by change Int.natAbs ((i.val : ℤ) - ((m - 1 : ℕ) : ℤ)) ≤ k; omega,
          fun h ↦ him (congrArg Fin.val h).symm⟩
      have himg_R : Subtype.val '' (((pathGraph m).induce S).connectedComponentMk ⟨x₀, hx₀S⟩).supp =
          {v : Fin m | i.val < v.val} := by
        ext v
        simp only [Set.mem_image, ConnectedComponent.mem_supp_iff, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨v', hv', rfl⟩
          by_contra hiv
          have hx₀lt : x₀.1 < i.val :=
            (reachable_induce_pathGraph_sdiff_iff i ⟨x₀, hx₀S⟩ v').mp
              (ConnectedComponent.exact hv'.symm) |>.mpr
              (lt_of_le_of_ne (not_lt.mp hiv) (Fin.val_ne_of_ne v'.2.2))
          change m - 1 < i.val at hx₀lt
          omega
        · intro hiv
          have hvS : v ∈ S := (mem_pathBall_sdiff_iff hm0).mpr ⟨by omega, fun h ↦ by subst h; omega⟩
          exact ⟨⟨v, hvS⟩, (ConnectedComponent.sound
            ((reachable_induce_pathGraph_sdiff_iff i ⟨x₀, hx₀S⟩ ⟨v, hvS⟩).mpr
              (by change m - 1 < i.val ↔ v.val < i.val; omega))).symm, rfl⟩
      obtain ⟨htot, hmax⟩ := hside_size x₀ hx₀S (fun v ↦ i.val < v.val) himg_R
        (fun v hiv hvF ↦ by
          rw [mem_metricSphere_iff_of_connected hconn, dist_pathGraph] at hvF; omega)
        (fun C x hx hnot ↦ hnot_sealed_left (not_lt.mp h1) C x hx
          (lt_of_le_of_ne (not_lt.mp hnot) (Fin.val_ne_of_ne x.2.2)))
      rw [localDeletionCertificate_def, htot, hmax, ncard_setOf_lt_val i.isLt, Nat.card_fin]
      omega

/-- Sum of $k$-local deletion certificates across all vertices of `pathGraph m` for `k ≥ 1`
and `m ≥ 2 * k + 2`. -/
theorem sum_localDeletionCertificate_pathGraph {m k : ℕ} (hk : 1 ≤ k) (hm : 2 * k + 2 ≤ m) :
    ∑ i : Fin m, localDeletionCertificate (pathGraph m) i k = m + k * (k - 1) := by
  have hterm :
      (∑ i : Fin m, localDeletionCertificate (pathGraph m) i k) =
        ∑ i ∈ Finset.range m,
          (1 + (if i < k then i else 0) + (if m - k ≤ i then m - 1 - i else 0)) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [localDeletionCertificate_pathGraph hk hm i]
    have him : i.val < m := i.isLt
    split_ifs <;> omega
  rw [hterm, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have h1 : (∑ _i ∈ Finset.range m, 1) = m := by simp
  have h2 : (∑ i ∈ Finset.range m, if i < k then i else 0) = k * (k - 1) / 2 := by
    have hsub : (Finset.range m).filter (· < k) = Finset.range k := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [← Finset.sum_filter, hsub, Finset.sum_range_id]
  have h3 : (∑ i ∈ Finset.range m, if m - k ≤ i then m - 1 - i else 0) = k * (k - 1) / 2 := by
    rw [← Finset.sum_filter, ← Finset.sum_range_id]
    refine Finset.sum_bij (fun i _ ↦ m - 1 - i) ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢; omega
    · intro a ha b hb hab; simp only [Finset.mem_filter, Finset.mem_range] at ha hb; omega
    · intro j hj; rw [Finset.mem_range] at hj
      refine ⟨m - 1 - j, by simp only [Finset.mem_filter, Finset.mem_range]; omega, by omega⟩
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_range] at hi; omega
  obtain ⟨t, ht⟩ := Nat.even_mul_pred_self k |>.two_dvd
  rw [h1, h2, h3, ht, Nat.mul_div_right t (by decide)]
  omega

private theorem localDeletionCertificate_pathGraph_eight_three :
    (∀ i : Fin 8,
      localDeletionCertificate (pathGraph 8) i 3 = ![1, 2, 3, 1, 1, 3, 2, 1] i) ∧
    (∑ i : Fin 8, localDeletionCertificate (pathGraph 8) i 3 = 14) := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [localDeletionCertificate_pathGraph (by decide) (by decide) i]
    fin_cases i <;> rfl
  · rw [sum_localDeletionCertificate_pathGraph (by decide) (by decide)]

end PathGraph

end PaperLib.SimpleGraph
