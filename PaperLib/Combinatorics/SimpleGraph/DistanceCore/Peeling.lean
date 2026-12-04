/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.DistanceCore.Defs
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Order.Interval.Finset.Fin

import Mathlib.Tactic.FinCases

/-!
# Minimum-$h$-Degree Peeling Orderings and Exactness of $(k, h)$-Core Numbers

Algorithmic and structural peeling theory for distance-$h$ $k$-cores on finite simple graphs
(`SimpleGraph V` with `[Fintype V]`) under standard Lean axioms:

1. **Elimination active sets**: `PaperLib.SimpleGraph.peelActiveSet` and
   `PaperLib.SimpleGraph.peelActiveBefore` for any vertex ordering
   `σ : Fin (Fintype.card V) ≃ V`, cardinality, antitonicity, and the first-deleted vertex lemma
   for nonempty subsets.
2. **Minimum-$h$-degree peeling and exactness**: `PaperLib.SimpleGraph.IsMinDistDegreePeeling`
   and running-maximum peeling score `PaperLib.SimpleGraph.peelCoreScore`, proving exact equality
   `peelCoreScore G h σ v = distCoreNumber G h v`
   (`PaperLib.SimpleGraph.peelCoreScore_eq_distCoreNumber`) and establishing existence of
   minimum-$h$-degree peeling orderings for every finite graph
   (`PaperLib.SimpleGraph.exists_isMinDistDegreePeeling`,
   `PaperLib.SimpleGraph.exactDistCoreOrder`).
3. **Concrete `[Nontrivial]` witnesses and radius separation**: complete graph evaluation
   `distCoreNumber (⊤ : SimpleGraph V) h v = Fintype.card V - 1` for `1 ≤ h`, and strict radius
   separation on `SimpleGraph.pathGraph 4` (`distCoreNumber (pathGraph 4) 1 v = 1` vs.
   `distCoreNumber (pathGraph 4) 2 v = 2` for every `v : Fin 4`), together with positive and
   negative peeling-ordering witnesses.

## Main definitions

* `PaperLib.SimpleGraph.peelActiveSet`: active vertices remaining at step `t` under elimination
  ordering `σ`.
* `PaperLib.SimpleGraph.peelActiveBefore`: active vertices remaining immediately before deleting
  `v`.
* `PaperLib.SimpleGraph.IsMinDistDegreePeeling`: predicate for minimum-`h`-degree peeling
  orderings.
* `PaperLib.SimpleGraph.peelCoreScore`: running-maximum active `h`-degree score along `σ`.
* `PaperLib.SimpleGraph.exactDistCoreOrder`: canonical minimum-`h`-degree peeling ordering on a
  finite simple graph.

## Main results

* `PaperLib.SimpleGraph.exists_first_deleted_in_finset`,
  `PaperLib.SimpleGraph.exists_first_deleted_in_set`.
* `PaperLib.SimpleGraph.peelCoreScore_eq_distCoreNumber`,
  `PaperLib.SimpleGraph.distCoreNumber_mono_of_isMinDistDegreePeeling`,
  `PaperLib.SimpleGraph.induceDistDegree_peelActiveBefore_le_distCoreNumber`,
  `PaperLib.SimpleGraph.exists_isMinDistDegreePeeling`,
  `PaperLib.SimpleGraph.isMinDistDegreePeeling_exactDistCoreOrder`.
* `PaperLib.SimpleGraph.distCoreNumber_top`,
  `PaperLib.SimpleGraph.distCoreNumber_pathGraph_four_one`,
  `PaperLib.SimpleGraph.distCoreNumber_pathGraph_four_two`,
  `PaperLib.SimpleGraph.distCore_pathGraph_four_separation`,
  `PaperLib.SimpleGraph.not_isMinDistDegreePeeling_pathGraph_four_swap`.

## References

* R. Diestel, *Graph Theory*, 5th ed., Graduate Texts in Mathematics, vol. 173, Springer, 2017.
  DOI: `10.1007/978-3-662-53622-3`.
* B. Bollobás, *Modern Graph Theory*, Graduate Texts in Mathematics, vol. 184, Springer, 1998.
  DOI: `10.1007/978-1-4612-0619-4`.
* S. B. Seidman, *Network structure and minimum degree*, Social Networks 5 (1983), no. 3,
  269–287. DOI: `10.1016/0378-8733(83)90028-x`.
* V. Batagelj and M. Zaveršnik, *Fast algorithms for determining (generalized) core groups in
  social networks*, Adv. Data Anal. Classif. 5 (2010), no. 2, 129–145.
  DOI: `10.1007/s11634-010-0079-y`.
* F. Bonchi, A. Khan, and L. Severini, *Distance-generalized core decomposition*, Proc. ACM
  SIGMOD 2019, 1006–1023. DOI: `10.1145/3299869.3324962`.

## Tags

simple graph, distance-h core, peeling ordering, core decomposition, greedy algorithm
-/

public section

open SimpleGraph

namespace PaperLib.SimpleGraph

/-! ### 1. Elimination Active Sets -/

section EliminationOrderings

variable {V : Type*}

/-- The finset of vertices remaining active at step `t` under elimination ordering `σ`:
all `w : V` with `t ≤ σ.symm w`. -/
def peelActiveSet [Fintype V] (σ : Fin (Fintype.card V) ≃ V) (t : Fin (Fintype.card V)) :
    Finset V :=
  Finset.univ.filter fun w ↦ t ≤ σ.symm w

/-- Definitional expansion of `PaperLib.SimpleGraph.peelActiveSet`. -/
lemma peelActiveSet_def [Fintype V] (σ : Fin (Fintype.card V) ≃ V)
    (t : Fin (Fintype.card V)) :
    peelActiveSet σ t = Finset.univ.filter fun w ↦ t ≤ σ.symm w := by rfl

/-- Membership characterization of `PaperLib.SimpleGraph.peelActiveSet`. -/
@[simp, grind =]
lemma mem_peelActiveSet_iff [Fintype V] {σ : Fin (Fintype.card V) ≃ V}
    {t : Fin (Fintype.card V)} {w : V} :
    w ∈ peelActiveSet σ t ↔ t ≤ σ.symm w := by
  simp [peelActiveSet_def]

/-- The finset of vertices still active immediately before deleting `v` under ordering `σ`. -/
def peelActiveBefore [Fintype V] (σ : Fin (Fintype.card V) ≃ V) (v : V) : Finset V :=
  peelActiveSet σ (σ.symm v)

/-- Definitional expansion of `PaperLib.SimpleGraph.peelActiveBefore`. -/
lemma peelActiveBefore_def [Fintype V] (σ : Fin (Fintype.card V) ≃ V) (v : V) :
    peelActiveBefore σ v = peelActiveSet σ (σ.symm v) := by rfl

/-- Membership characterization of `PaperLib.SimpleGraph.peelActiveBefore`. -/
@[simp, grind =]
lemma mem_peelActiveBefore_iff [Fintype V] {σ : Fin (Fintype.card V) ≃ V} {v w : V} :
    w ∈ peelActiveBefore σ v ↔ σ.symm v ≤ σ.symm w := by
  simp [peelActiveBefore_def]

/-- The vertex deleted at step `t` belongs to `peelActiveSet σ t`. -/
lemma self_mem_peelActiveSet [Fintype V] (σ : Fin (Fintype.card V) ≃ V)
    (t : Fin (Fintype.card V)) : σ t ∈ peelActiveSet σ t := by
  simp

/-- Every vertex belongs to its own pre-deletion active set `peelActiveBefore σ v`. -/
lemma self_mem_peelActiveBefore [Fintype V] (σ : Fin (Fintype.card V) ≃ V) (v : V) :
    v ∈ peelActiveBefore σ v := by
  simp

/-- `peelActiveSet σ` is antitone in the step index `t`. -/
lemma peelActiveSet_anti [Fintype V] (σ : Fin (Fintype.card V) ≃ V)
    {s t : Fin (Fintype.card V)} (hst : s ≤ t) :
    peelActiveSet σ t ⊆ peelActiveSet σ s := fun _ hw ↦
  mem_peelActiveSet_iff.mpr (hst.trans (mem_peelActiveSet_iff.mp hw))

/-- `peelActiveBefore σ` is antitone in elimination order. -/
lemma peelActiveBefore_anti [Fintype V] (σ : Fin (Fintype.card V) ≃ V) {u v : V}
    (huv : σ.symm u ≤ σ.symm v) :
    peelActiveBefore σ v ⊆ peelActiveBefore σ u :=
  peelActiveSet_anti σ huv

/-- At step `t`, `peelActiveSet σ t` has cardinality `Fintype.card V - t.val`. -/
lemma card_peelActiveSet [Fintype V] (σ : Fin (Fintype.card V) ≃ V)
    (t : Fin (Fintype.card V)) :
    (peelActiveSet σ t).card = Fintype.card V - t.val := by
  have heq : peelActiveSet σ t = (Finset.Ici t).map σ.toEmbedding := by
    ext w
    simp only [mem_peelActiveSet_iff, Finset.mem_map, Finset.mem_Ici, Equiv.coe_toEmbedding]
    exact ⟨fun h ↦ ⟨σ.symm w, h, σ.apply_symm_apply w⟩,
      fun ⟨j, hj, hjw⟩ ↦ hjw ▸ (by simpa using hj)⟩
  rw [heq, Finset.card_map, Fin.card_Ici]

/-- Any nonempty `Finset V` contains a first-deleted vertex `u` minimizing `σ.symm`. -/
lemma exists_first_deleted_in_finset [Fintype V] (σ : Fin (Fintype.card V) ≃ V) {F : Finset V}
    (hF : F.Nonempty) : ∃ u ∈ F, ∀ x ∈ F, σ.symm u ≤ σ.symm x :=
  Finset.exists_min_image F σ.symm hF

/-- Any nonempty subset `S : Set V` contains a first-deleted vertex `u` minimizing `σ.symm`. -/
lemma exists_first_deleted_in_set [Fintype V] (σ : Fin (Fintype.card V) ≃ V) {S : Set V}
    (hS : S.Nonempty) : ∃ u ∈ S, ∀ x ∈ S, σ.symm u ≤ σ.symm x := by
  classical
  have hFne : (Set.toFinite S).toFinset.Nonempty := (Set.Finite.toFinset_nonempty _).mpr hS
  obtain ⟨u, huF, huMin⟩ := exists_first_deleted_in_finset σ hFne
  exact ⟨u, (Set.Finite.mem_toFinset _).mp huF,
    fun x hx ↦ huMin x ((Set.Finite.mem_toFinset _).mpr hx)⟩

/-- If `u` precedes every vertex of `S` under `σ`, then `S` is contained in
`peelActiveBefore σ u`. -/
lemma subset_peelActiveBefore_of_forall_le [Fintype V] {σ : Fin (Fintype.card V) ≃ V}
    {S : Set V} {u : V} (hmin : ∀ x ∈ S, σ.symm u ≤ σ.symm x) :
    S ⊆ (peelActiveBefore σ u : Set V) := fun x hx ↦
  Finset.mem_coe.mpr (mem_peelActiveBefore_iff.mpr (hmin x hx))

end EliminationOrderings

/-! ### 2. Minimum-$h$-Degree Peeling and Exactness -/

section MinDistDegreePeeling

variable {V : Type*}

/-- An elimination ordering `σ` is a *minimum-`h`-degree peeling ordering* for `G` if at every
step `t`, the deleted vertex `σ t` minimizes `induceDistDegree G (peelActiveSet σ t : Set V) h`
over all remaining active vertices in `peelActiveSet σ t`. -/
def IsMinDistDegreePeeling (G : SimpleGraph V) [Fintype V] (h : ℕ)
    (σ : Fin (Fintype.card V) ≃ V) : Prop :=
  ∀ t : Fin (Fintype.card V), ∀ w ∈ peelActiveSet σ t,
    induceDistDegree G (peelActiveSet σ t : Set V) h (σ t) ≤
      induceDistDegree G (peelActiveSet σ t : Set V) h w

/-- Definitional expansion of `PaperLib.SimpleGraph.IsMinDistDegreePeeling`. -/
lemma isMinDistDegreePeeling_def (G : SimpleGraph V) [Fintype V] (h : ℕ)
    (σ : Fin (Fintype.card V) ≃ V) :
    IsMinDistDegreePeeling G h σ =
      (∀ t : Fin (Fintype.card V), ∀ w ∈ peelActiveSet σ t,
        induceDistDegree G (peelActiveSet σ t : Set V) h (σ t) ≤
          induceDistDegree G (peelActiveSet σ t : Set V) h w) := by rfl

/-- Logical characterization of `PaperLib.SimpleGraph.IsMinDistDegreePeeling`. -/
@[grind =]
lemma isMinDistDegreePeeling_iff {G : SimpleGraph V} [Fintype V] {h : ℕ}
    {σ : Fin (Fintype.card V) ≃ V} :
    IsMinDistDegreePeeling G h σ ↔
      ∀ t : Fin (Fintype.card V), ∀ w ∈ peelActiveSet σ t,
        induceDistDegree G (peelActiveSet σ t : Set V) h (σ t) ≤
          induceDistDegree G (peelActiveSet σ t : Set V) h w := Iff.rfl

/-- The peeling core score of `v` along ordering `σ` at radius `h`: the running maximum of the
active `h`-degree of `σ s` over all steps `s ≤ σ.symm v`. -/
noncomputable def peelCoreScore (G : SimpleGraph V) [Fintype V] (h : ℕ)
    (σ : Fin (Fintype.card V) ≃ V) (v : V) : ℕ :=
  (Finset.Iic (σ.symm v)).sup fun s ↦ induceDistDegree G (peelActiveSet σ s : Set V) h (σ s)

/-- Definitional expansion of `PaperLib.SimpleGraph.peelCoreScore`. -/
lemma peelCoreScore_def (G : SimpleGraph V) [Fintype V] (h : ℕ)
    (σ : Fin (Fintype.card V) ≃ V) (v : V) :
    peelCoreScore G h σ v =
      (Finset.Iic (σ.symm v)).sup fun s ↦
        induceDistDegree G (peelActiveSet σ s : Set V) h (σ s) := by rfl

/-- The active `h`-degree of `v` at deletion time is at most `peelCoreScore G h σ v`. -/
lemma induceDistDegree_peelActiveBefore_le_peelCoreScore (G : SimpleGraph V) [Fintype V]
    (h : ℕ) (σ : Fin (Fintype.card V) ≃ V) (v : V) :
    induceDistDegree G (peelActiveBefore σ v : Set V) h v ≤ peelCoreScore G h σ v := by
  rw [peelCoreScore_def, peelActiveBefore_def]
  have hmem : σ.symm v ∈ Finset.Iic (σ.symm v) := Finset.mem_Iic.mpr le_rfl
  simpa using Finset.le_sup
    (f := fun s ↦ induceDistDegree G (peelActiveSet σ s : Set V) h (σ s)) hmem

/-- `peelCoreScore G h σ` is monotone along the elimination ordering `σ`. -/
lemma peelCoreScore_mono (G : SimpleGraph V) [Fintype V] (h : ℕ)
    (σ : Fin (Fintype.card V) ≃ V) {u v : V} (huv : σ.symm u ≤ σ.symm v) :
    peelCoreScore G h σ u ≤ peelCoreScore G h σ v := by
  rw [peelCoreScore_def, peelCoreScore_def]
  exact Finset.sup_mono (Finset.Iic_subset_Iic.mpr huv)

/-- Exactness of minimum-`h`-degree peeling: for any minimum-`h`-degree peeling ordering `σ`,
the peeling core score equals `distCoreNumber G h v` at every vertex `v`. -/
theorem peelCoreScore_eq_distCoreNumber {G : SimpleGraph V} [Fintype V] {h : ℕ}
    {σ : Fin (Fintype.card V) ≃ V} (hσ : IsMinDistDegreePeeling G h σ) :
    ∀ v : V, peelCoreScore G h σ v = distCoreNumber G h v := by
  intro v
  apply le_antisymm
  · rw [peelCoreScore_def]
    refine Finset.sup_le fun s hs ↦ ?_
    have hcore : IsDistCoreSet G h (induceDistDegree G (peelActiveSet σ s : Set V) h (σ s))
        (peelActiveSet σ s : Set V) := by
      rw [isDistCoreSet_iff]
      intro w hw
      exact hσ s w (Finset.mem_coe.mp hw)
    have hv : v ∈ (peelActiveSet σ s : Set V) :=
      Finset.mem_coe.mpr (mem_peelActiveSet_iff.mpr (Finset.mem_Iic.mp hs))
    exact mem_distCoreVerts_iff_le_distCoreNumber.mp
      (subset_distCoreVerts_of_isDistCoreSet hcore hv)
  · set k := distCoreNumber G h v
    have hv : v ∈ distCoreVerts G h k := self_mem_distCoreVerts_distCoreNumber G h v
    obtain ⟨u, hu, huMin⟩ := exists_first_deleted_in_set σ ⟨v, hv⟩
    let s := σ.symm u
    have hsv : s ≤ σ.symm v := huMin v hv
    have hsub : distCoreVerts G h k ⊆ (peelActiveSet σ s : Set V) := by
      rw [← peelActiveBefore_def]
      exact subset_peelActiveBefore_of_forall_le huMin
    have hcore : k ≤ induceDistDegree G (distCoreVerts G h k) h u :=
      isDistCoreSet_iff.mp (isDistCoreSet_distCoreVerts G h k) u hu
    have hmono : induceDistDegree G (distCoreVerts G h k) h u ≤
        induceDistDegree G (peelActiveSet σ s : Set V) h (σ s) := by
      simpa [s] using induceDistDegree_mono_set (G := G) hsub u h
    have hsup : induceDistDegree G (peelActiveSet σ s : Set V) h (σ s) ≤
        peelCoreScore G h σ v := by
      rw [peelCoreScore_def]
      exact Finset.le_sup
        (f := fun j ↦ induceDistDegree G (peelActiveSet σ j : Set V) h (σ j))
        (Finset.mem_Iic.mpr hsv)
    exact (hcore.trans hmono).trans hsup

/-- Along any minimum-`h`-degree peeling ordering `σ`, `distCoreNumber G h` is nondecreasing. -/
theorem distCoreNumber_mono_of_isMinDistDegreePeeling {G : SimpleGraph V} [Fintype V] {h : ℕ}
    {σ : Fin (Fintype.card V) ≃ V} (hσ : IsMinDistDegreePeeling G h σ) {u v : V}
    (huv : σ.symm u ≤ σ.symm v) :
    distCoreNumber G h u ≤ distCoreNumber G h v := by
  rw [← peelCoreScore_eq_distCoreNumber hσ u, ← peelCoreScore_eq_distCoreNumber hσ v]
  exact peelCoreScore_mono G h σ huv

/-- Along any minimum-`h`-degree peeling ordering `σ`, the active `h`-degree of `v` upon
deletion is bounded above by `distCoreNumber G h v`. -/
theorem induceDistDegree_peelActiveBefore_le_distCoreNumber {G : SimpleGraph V} [Fintype V]
    {h : ℕ} {σ : Fin (Fintype.card V) ≃ V} (hσ : IsMinDistDegreePeeling G h σ) (v : V) :
    induceDistDegree G (peelActiveBefore σ v : Set V) h v ≤ distCoreNumber G h v := by
  rw [← peelCoreScore_eq_distCoreNumber hσ v]
  exact induceDistDegree_peelActiveBefore_le_peelCoreScore G h σ v

private lemma exists_peeling_inj_on_finset [DecidableEq V] (G : SimpleGraph V) (h : ℕ) :
    ∀ (n : ℕ) (S : Finset V), S.card = n →
      ∃ f : Fin n → V, Function.Injective f ∧ Finset.univ.image f = S ∧
        ∀ t : Fin n, ∀ j : Fin n, t ≤ j →
          induceDistDegree G (((Finset.univ.filter (t ≤ ·)).image f : Finset V) : Set V) h
              (f t) ≤
            induceDistDegree G (((Finset.univ.filter (t ≤ ·)).image f : Finset V) : Set V) h
              (f j) := by
  intro n
  induction n with
  | zero =>
    intro S hS
    obtain rfl : S = ∅ := Finset.card_eq_zero.mp hS
    exact ⟨Fin.elim0, fun i ↦ i.elim0, by simp, fun t ↦ t.elim0⟩
  | succ m ih =>
    intro S hS
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨u, huS, huMin⟩ :=
      Finset.exists_min_image S (fun w ↦ induceDistDegree G (S : Set V) h w) hSne
    obtain ⟨f', hf'inj, hf'img, hf'min⟩ :=
      ih (S.erase u) (by rw [Finset.card_erase_of_mem huS, hS]; omega)
    let f : Fin (m + 1) → V := Fin.cons u f'
    have hnot : u ∉ Finset.univ.image f' := by
      rw [hf'img]
      exact Finset.notMem_erase u S
    have hf_inj : Function.Injective f := by
      refine Fin.cases (fun j ↦ ?_) (fun i j ↦ ?_)
      · refine Fin.cases (fun _ ↦ rfl) (fun j' heq ↦ ?_) j
        exfalso
        apply hnot
        exact Finset.mem_image.mpr ⟨j', Finset.mem_univ j', heq.symm⟩
      · refine Fin.cases (fun heq ↦ ?_) (fun j' heq ↦ ?_) j
        · exfalso
          apply hnot
          exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, heq⟩
        · exact congrArg Fin.succ (hf'inj heq)
    have hf_img : Finset.univ.image f = S := by
      ext w
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨k, rfl⟩
        refine Fin.cases huS (fun k' ↦ ?_) k
        have hk' : f' k' ∈ S.erase u := hf'img ▸ Finset.mem_image_of_mem f' (Finset.mem_univ k')
        exact Finset.mem_of_mem_erase hk'
      · intro hwS
        by_cases hwu : w = u
        · exact ⟨0, hwu.symm⟩
        · have hw' : w ∈ Finset.univ.image f' := hf'img ▸ Finset.mem_erase.mpr ⟨hwu, hwS⟩
          obtain ⟨k', _, hk'⟩ := Finset.mem_image.mp hw'
          exact ⟨k'.succ, hk'⟩
    refine ⟨f, hf_inj, hf_img, ?_⟩
    intro t
    refine Fin.cases ?_ (fun t' ↦ ?_) t
    · intro j _
      have hall : (Finset.univ.filter ((0 : Fin (m + 1)) ≤ ·)).image f = S := by
        simpa [Finset.filter_true_of_mem] using hf_img
      rw [hall]
      have hfj : f j ∈ S := hf_img ▸ Finset.mem_image_of_mem f (Finset.mem_univ j)
      exact huMin (f j) hfj
    · refine Fin.cases (fun hle ↦ (False.elim (by exact (hle.trans_lt (Fin.succ_pos t')).false)))
        (fun j' hle ↦ ?_)
      have hset : (Finset.univ.filter (t'.succ ≤ ·)).image f =
          (Finset.univ.filter (t' ≤ ·)).image f' := by
        ext w
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨k, htk, rfl⟩
          rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k', rfl⟩
          · exact False.elim ((htk.trans_lt (Fin.succ_pos t')).false)
          · exact ⟨k', Fin.succ_le_succ_iff.mp htk, rfl⟩
        · rintro ⟨k', htk', rfl⟩
          exact ⟨k'.succ, Fin.succ_le_succ_iff.mpr htk', rfl⟩
      rw [hset]
      exact hf'min t' j' (Fin.succ_le_succ_iff.mp hle)

/-- Every finite simple graph admits a minimum-`h`-degree peeling ordering for every `h : ℕ`. -/
theorem exists_isMinDistDegreePeeling (G : SimpleGraph V) [Fintype V] (h : ℕ) :
    ∃ σ : Fin (Fintype.card V) ≃ V, IsMinDistDegreePeeling G h σ := by
  classical
  obtain ⟨f, hf_inj, hf_img, hf_min⟩ :=
    exists_peeling_inj_on_finset G h (Fintype.card V) Finset.univ Finset.card_univ
  have hf_surj : Function.Surjective f := fun w ↦ by
    have hw : w ∈ Finset.univ.image f := hf_img.symm ▸ Finset.mem_univ w
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hw
    exact ⟨k, hk⟩
  let σ : Fin (Fintype.card V) ≃ V := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  refine ⟨σ, fun t w hw ↦ ?_⟩
  have hact : peelActiveSet σ t = (Finset.univ.filter (t ≤ ·)).image f := by
    ext x
    simp only [mem_peelActiveSet_iff, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · intro hx
      refine ⟨σ.symm x, hx, ?_⟩
      change σ (σ.symm x) = x
      exact σ.apply_symm_apply x
    · rintro ⟨k, htk, rfl⟩
      have hk : f k = σ k := rfl
      rw [hk, σ.symm_apply_apply]
      exact htk
  rw [hact]
  have hwt : t ≤ σ.symm w := mem_peelActiveSet_iff.mp hw
  have hfw : f (σ.symm w) = w := σ.apply_symm_apply w
  have hft : f t = σ t := rfl
  rw [← hft, ← hfw]
  exact hf_min t (σ.symm w) hwt

/-- Canonical minimum-`h`-degree peeling ordering on a finite simple graph `G`. -/
noncomputable def exactDistCoreOrder (G : SimpleGraph V) [Fintype V] (h : ℕ) :
    Fin (Fintype.card V) ≃ V :=
  Classical.choose (exists_isMinDistDegreePeeling G h)

/-- `exactDistCoreOrder G h` is a minimum-`h`-degree peeling ordering for `G`. -/
theorem isMinDistDegreePeeling_exactDistCoreOrder (G : SimpleGraph V) [Fintype V] (h : ℕ) :
    IsMinDistDegreePeeling G h (exactDistCoreOrder G h) :=
  Classical.choose_spec (exists_isMinDistDegreePeeling G h)

/-- `peelCoreScore G h (exactDistCoreOrder G h)` computes `distCoreNumber G h` on all vertices. -/
theorem peelCoreScore_exactDistCoreOrder (G : SimpleGraph V) [Fintype V] (h : ℕ) (v : V) :
    peelCoreScore G h (exactDistCoreOrder G h) v = distCoreNumber G h v :=
  peelCoreScore_eq_distCoreNumber (isMinDistDegreePeeling_exactDistCoreOrder G h) v

end MinDistDegreePeeling

/-! ### 3. Concrete Witnesses and Radius-Separation Theorems -/

section Witnesses

/-- On the complete graph `⊤ : SimpleGraph V`, every vertex has distance-`h` core number
`Fintype.card V - 1` whenever `1 ≤ h`. -/
theorem distCoreNumber_top {V : Type*} [Fintype V] {h : ℕ} (hh : 1 ≤ h) (v : V) :
    distCoreNumber (⊤ : SimpleGraph V) h v = Fintype.card V - 1 := by
  classical
  apply le_antisymm
  · have hlt : distCoreNumber (⊤ : SimpleGraph V) h v < Fintype.card V := by
      rw [Fintype.card_eq_nat_card]
      exact distCoreNumber_lt_natCard (⊤ : SimpleGraph V) h v
    omega
  · have hcore : IsDistCoreSet (⊤ : SimpleGraph V) h (Fintype.card V - 1) Set.univ := by
      rw [isDistCoreSet_iff]
      intro w _
      have hmono := induceDistDegree_mono_radius (G := (⊤ : SimpleGraph V)) (S := Set.univ) w hh
        Set.finite_univ
      rw [induceDistDegree_one (G := (⊤ : SimpleGraph V)) (Set.mem_univ w), Set.inter_univ,
        ncard_neighborSet, ← card_neighborFinset_eq_degree, neighborFinset_top] at hmono
      simpa [Finset.card_compl] using hmono
    exact mem_distCoreVerts_iff_le_distCoreNumber.mp
      (subset_distCoreVerts_of_isDistCoreSet hcore (Set.mem_univ v))

/-- On the complete graph `⊤ : SimpleGraph V`, `distCore (⊤ : SimpleGraph V) h k = ⊤` for `1 ≤ h`
and `k ≤ Fintype.card V - 1`. -/
theorem distCore_top_of_le {V : Type*} [Fintype V] {h k : ℕ} (hh : 1 ≤ h)
    (hk : k ≤ Fintype.card V - 1) :
    distCore (⊤ : SimpleGraph V) h k = ⊤ := by
  ext v w
  · simp [distCoreNumber_top hh v, hk]
  · simp [distCore_adj_iff, distCoreNumber_top hh v, distCoreNumber_top hh w, hk]

/-- Positive peeling witness on `pathGraph 4` at `h = 1`: the identity ordering is a
minimum-`1`-degree peeling ordering. -/
theorem isMinDistDegreePeeling_pathGraph_four_one :
    IsMinDistDegreePeeling (pathGraph 4) 1 (finCongr (Fintype.card_fin 4)) := by
  rw [isMinDistDegreePeeling_iff]
  intro t w hw
  rw [← card_erase_induceMetricBallFinset, ← card_erase_induceMetricBallFinset]
  rw [mem_peelActiveSet_iff] at hw
  have hw' : t.val ≤ w.val := by simpa [finCongr, Fin.le_def] using hw
  fin_cases t <;> fin_cases w <;> first | exact absurd hw' (by decide) | decide

/-- Positive peeling witness on `pathGraph 4` at `h = 2`: the identity ordering is a
minimum-`2`-degree peeling ordering. -/
theorem isMinDistDegreePeeling_pathGraph_four_two :
    IsMinDistDegreePeeling (pathGraph 4) 2 (finCongr (Fintype.card_fin 4)) := by
  rw [isMinDistDegreePeeling_iff]
  intro t w hw
  rw [← card_erase_induceMetricBallFinset, ← card_erase_induceMetricBallFinset]
  rw [mem_peelActiveSet_iff] at hw
  have hw' : t.val ≤ w.val := by simpa [finCongr, Fin.le_def] using hw
  fin_cases t <;> fin_cases w <;> first | exact absurd hw' (by decide) | decide

/-- At radius `h = 1`, every vertex of `pathGraph 4` has distance-`1` core number `1`. -/
theorem distCoreNumber_pathGraph_four_one (v : Fin 4) :
    distCoreNumber (pathGraph 4) 1 v = 1 := by
  rw [← peelCoreScore_eq_distCoreNumber isMinDistDegreePeeling_pathGraph_four_one v,
    peelCoreScore_def]
  simp_rw [← card_erase_induceMetricBallFinset]
  fin_cases v <;> decide

/-- At radius `h = 2`, every vertex of `pathGraph 4` has distance-`2` core number `2`. -/
theorem distCoreNumber_pathGraph_four_two (v : Fin 4) :
    distCoreNumber (pathGraph 4) 2 v = 2 := by
  rw [← peelCoreScore_eq_distCoreNumber isMinDistDegreePeeling_pathGraph_four_two v,
    peelCoreScore_def]
  simp_rw [← card_erase_induceMetricBallFinset]
  fin_cases v <;> decide

/-- Strict radius separation on `pathGraph 4`: the ordinary `2`-core (`h = 1`) is empty (`⊥`)
whereas the distance-`2` `2`-core (`h = 2`) is the entire graph (`⊤`). -/
theorem distCore_pathGraph_four_separation :
    distCore (pathGraph 4) 1 2 = ⊥ ∧ distCore (pathGraph 4) 2 2 = ⊤ := by
  constructor
  · ext v w
    · simp [distCoreNumber_pathGraph_four_one v]
    · simp [distCore_adj_iff, distCoreNumber_pathGraph_four_one v]
  · ext v w
    · simp [distCoreNumber_pathGraph_four_two v]
    · simp [distCore_adj_iff, distCoreNumber_pathGraph_four_two v,
        distCoreNumber_pathGraph_four_two w]

/-- Non-tautology witness for `IsMinDistDegreePeeling`: swapping `0` and `1` on `pathGraph 4`
fails the minimum-`1`-degree peeling condition at step `0`. -/
theorem not_isMinDistDegreePeeling_pathGraph_four_swap :
    ¬ IsMinDistDegreePeeling (pathGraph 4) 1
      ((finCongr (Fintype.card_fin 4)).trans (Equiv.swap (0 : Fin 4) 1)) := by
  intro hσ
  have h0 := hσ 0 0 (by simp [finCongr])
  rw [← card_erase_induceMetricBallFinset, ← card_erase_induceMetricBallFinset] at h0
  revert h0
  decide

end Witnesses

end PaperLib.SimpleGraph
