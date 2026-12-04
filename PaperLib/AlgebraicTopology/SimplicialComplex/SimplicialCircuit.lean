module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Multiset.AddSub

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.Preimage
import Mathlib.Tactic.Tauto

/-!
# Simplicial Multicomplexes, Boundaries, Cycles, Circuits, and Contractions

This module develops pure $k$-dimensional simplicial multicomplexes (`SimplicialMulticomplex`),
mod-$2$ boundary operators, simplicial $k$-cycles and $k$-circuits (minimal nonempty $k$-cycles),
and symmetric difference and vertex contraction operations preserving cycles.

## Main declarations

* `SimplicialMulticomplex`, `SimplicialMulticomplex.IsSimple`, `SimplicialMulticomplex.IsFace`,
  `SimplicialMulticomplex.vertices`, `SimplicialMulticomplex.ambientGraph`,
  `SimplicialMulticomplex.graph`: pure $k$-multicomplexes, simplicity, faces, and $1$-skeletons.
* `SimplicialMulticomplex.le_of_forall_mem`, `SimplicialMulticomplex.star`,
  `SimplicialMulticomplex.link`, `SimplicialMulticomplex.bdryFaces`,
  `SimplicialMulticomplex.bdry`, `SimplicialMulticomplex.IsCycle`,
  `SimplicialMulticomplex.IsCircuit`, `SimplicialMulticomplex.IsTrivialCircuit`:
  stars, links, boundaries, cycles, circuits, and the simple-vs-trivial dichotomy.
* `SimplicialMulticomplex.symmDiff`, `SimplicialMulticomplex.contractVertexOnto`,
  `SimplicialMulticomplex.bdry_isCycle`, `SimplicialMulticomplex.link_isCycle`,
  `SimplicialMulticomplex.symmDiff_bdryFaces`,
  `SimplicialMulticomplex.IsCycle.contractVertexOnto`: mod-$2$ operations and homology parity.
-/

public section

/-- A pure $k$-dimensional simplicial multicomplex on vertex type $\iota$, given by a multiset
of $(k + 1)$-element subsets of $\iota$. -/
@[ext]
structure SimplicialMulticomplex (ι : Type*) (k : ℕ) where
  /-- The multiset of $k$-simplices of the multicomplex. -/
  simplices : Multiset (Finset ι)
  /-- Every $k$-simplex has cardinality $k + 1$. -/
  card_eq : ∀ s ∈ simplices, s.card = k + 1

namespace SimplicialMulticomplex

private lemma multiset_ne_zero_of_mem {α : Type*} {m : Multiset α} {x : α} (hx : x ∈ m) :
    m ≠ 0 := fun h ↦ Multiset.notMem_zero x (h ▸ hx)

private lemma subset_eq_erase_of_card {α : Type*} [DecidableEq α] {W σ : Finset α}
    (hσW : σ ⊆ W) (hcard : σ.card + 1 = W.card) : ∃ x ∈ W, σ = W.erase x := by
  have hsd : (W \ σ).card = 1 := by rw [Finset.card_sdiff_of_subset hσW]; omega
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hsd
  obtain ⟨hxW, hxσ⟩ := Finset.mem_sdiff.mp (hx.symm ▸ Finset.mem_singleton_self x)
  exact ⟨x, hxW, Finset.eq_of_subset_of_card_le
    (fun y hy ↦ Finset.mem_erase.mpr ⟨fun h ↦ hxσ (h ▸ hy), hσW hy⟩)
    (by rw [Finset.card_erase_of_mem hxW]; omega)⟩

private lemma card_powersetCard_filter_subset {α : Type*} [DecidableEq α] {W F : Finset α}
    (hFW : F ⊆ W) (hcard : F.card + 2 = W.card) :
    ((W.powersetCard (F.card + 1)).filter (F ⊆ ·)).card = 2 := by
  have hdiff : (W \ F).card = 2 := by rw [Finset.card_sdiff_of_subset hFW]; omega
  obtain ⟨a, b, hab, hab_eq⟩ := Finset.card_eq_two.mp hdiff
  have haW : a ∈ W := (Finset.mem_sdiff.mp (hab_eq ▸ Finset.mem_insert_self a {b})).1
  have hset : (W.powersetCard (F.card + 1)).filter (F ⊆ ·) = {W.erase a, W.erase b} := by
    ext σ; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hσW, hσc⟩, hFσ⟩
      obtain ⟨x, hxW, rfl⟩ := subset_eq_erase_of_card hσW (by omega)
      have hx_sd : x ∈ W \ F :=
        Finset.mem_sdiff.mpr ⟨hxW, fun h ↦ Finset.notMem_erase x W (hFσ h)⟩
      rw [hab_eq, Finset.mem_insert, Finset.mem_singleton] at hx_sd
      rcases hx_sd with rfl | rfl <;> simp
    · have hm : ∀ z ∈ W \ F,
          (W.erase z ⊆ W ∧ (W.erase z).card = F.card + 1) ∧ F ⊆ W.erase z := fun z hz ↦ by
        obtain ⟨hzW, hzF⟩ := Finset.mem_sdiff.mp hz
        exact ⟨⟨Finset.erase_subset z W, by rw [Finset.card_erase_of_mem hzW]; omega⟩,
          fun y hy ↦ Finset.mem_erase.mpr ⟨fun h ↦ hzF (h ▸ hy), hFW hy⟩⟩
      rintro (rfl | rfl)
      · exact hm a (hab_eq ▸ Finset.mem_insert_self a {b})
      · exact hm b (hab_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
  rw [hset, Finset.card_pair (fun h ↦ hab ((Finset.erase_inj W haW).mp h))]

private lemma multiset_filter_split {α : Type*} (m : Multiset α) (p q : α → Prop)
    [DecidablePred p] [DecidablePred q] :
    (m.filter p).card =
      (m.filter fun a ↦ p a ∧ q a).card + (m.filter fun a ↦ p a ∧ ¬ q a).card := by
  classical
  rw [← Multiset.card_add]; congr 1; ext a
  simp only [Multiset.count_add, Multiset.count_filter]
  by_cases hp : p a <;> by_cases hq : q a <;> simp [hp, hq]

section BasicAPI

variable {ι : Type*} {k : ℕ}

instance instPartialOrder : PartialOrder (SimplicialMulticomplex ι k) where
  le S T := S.simplices ≤ T.simplices
  lt S T := S.simplices < T.simplices
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  lt_iff_le_not_ge S T := _root_.lt_iff_le_not_ge (a := S.simplices) (b := T.simplices)
  le_antisymm _ _ h1 h2 := SimplicialMulticomplex.ext (le_antisymm h1 h2)

/-- Definitional unfolding of `≤` on `SimplicialMulticomplex`. -/
theorem le_def (S T : SimplicialMulticomplex ι k) :
    (S ≤ T) = (S.simplices ≤ T.simplices) := by rfl

/-- Characterization of `≤` on `SimplicialMulticomplex`. -/
@[simp, grind =] theorem le_iff_simplices {S T : SimplicialMulticomplex ι k} :
    S ≤ T ↔ S.simplices ≤ T.simplices := by rfl

/-- Characterization of `<` on `SimplicialMulticomplex`. -/
@[simp, grind =] theorem lt_iff_simplices {S T : SimplicialMulticomplex ι k} :
    S < T ↔ S.simplices < T.simplices := by rfl

instance instBot : Bot (SimplicialMulticomplex ι k) where
  bot := ⟨0, fun _ h ↦ (Multiset.notMem_zero _ h).elim⟩

/-- The empty multicomplex has no simplices. -/
@[simp, grind =] theorem simplices_bot :
    (⊥ : SimplicialMulticomplex ι k).simplices = 0 := by rfl

instance instOrderBot : OrderBot (SimplicialMulticomplex ι k) where
  bot := ⊥
  bot_le S := Multiset.zero_le S.simplices

instance instAddCommMonoid : AddCommMonoid (SimplicialMulticomplex ι k) where
  zero := ⊥
  add S T := ⟨S.simplices + T.simplices,
    fun s hs ↦ (Multiset.mem_add.mp hs).elim (S.card_eq s) (T.card_eq s)⟩
  nsmul n S := ⟨n • S.simplices, fun s hs ↦ S.card_eq s (Multiset.mem_nsmul.mp hs).2⟩
  nsmul_zero _ := SimplicialMulticomplex.ext (zero_nsmul _)
  nsmul_succ _ _ := SimplicialMulticomplex.ext (succ_nsmul _ _)
  add_assoc _ _ _ := SimplicialMulticomplex.ext (add_assoc _ _ _)
  zero_add _ := SimplicialMulticomplex.ext (zero_add _)
  add_zero _ := SimplicialMulticomplex.ext (add_zero _)
  add_comm _ _ := SimplicialMulticomplex.ext (add_comm _ _)

/-- The zero multicomplex coincides with `⊥`. -/
theorem zero_eq_bot : (0 : SimplicialMulticomplex ι k) = ⊥ := by rfl

/-- The zero multicomplex has empty simplex multiset. -/
@[simp, grind =] theorem simplices_zero :
    (0 : SimplicialMulticomplex ι k).simplices = 0 := by rfl

/-- Addition of multicomplexes adds their simplex multisets. -/
@[simp, grind =] theorem simplices_add (S T : SimplicialMulticomplex ι k) :
    (S + T).simplices = S.simplices + T.simplices := by rfl

instance instSub [DecidableEq ι] : Sub (SimplicialMulticomplex ι k) where
  sub S T := ⟨S.simplices - T.simplices,
    fun s hs ↦ S.card_eq s (Multiset.mem_of_le (Multiset.sub_le_self _ _) hs)⟩

/-- Multiset subtraction characterizes `S - T`. -/
@[simp, grind =] theorem simplices_sub [DecidableEq ι] (S T : SimplicialMulticomplex ι k) :
    (S - T).simplices = S.simplices - T.simplices := by rfl

/-- Cancellation `S - T + T = S` whenever `T ≤ S`. -/
theorem sub_add_cancel [DecidableEq ι] {S T : SimplicialMulticomplex ι k} (hTS : T ≤ S) :
    S - T + T = S := SimplicialMulticomplex.ext (Multiset.sub_add_cancel hTS)

/-- Subtraction strictly decreases total simplex count when `T ≤ S` is nonempty. -/
theorem card_simplices_sub_lt [DecidableEq ι] {S T : SimplicialMulticomplex ι k}
    (hTS : T ≤ S) (hne : T.simplices ≠ 0) : (S - T).simplices.card < S.simplices.card := by
  rw [simplices_sub, Multiset.card_sub hTS]
  have hpos := Multiset.card_pos.mpr hne; have hle := Multiset.card_le_card hTS; omega

/-- Map a multicomplex along an embedding `e : ι ↪ κ`. -/
def mapEmb {κ : Type*} (e : ι ↪ κ) (S : SimplicialMulticomplex ι k) :
    SimplicialMulticomplex κ k where
  simplices := S.simplices.map (Finset.map e)
  card_eq _ ht :=
    let ⟨s, hs, hst⟩ := Multiset.mem_map.mp ht
    hst ▸ (Finset.card_map e).trans (S.card_eq s hs)

/-- Definitional unfolding of `SimplicialMulticomplex.mapEmb`. -/
theorem mapEmb_def {κ : Type*} (e : ι ↪ κ) (S : SimplicialMulticomplex ι k) :
    (S.mapEmb e).simplices = S.simplices.map (Finset.map e) := by rfl

/-- Underlying simplices of `S.mapEmb e`. -/
theorem simplices_mapEmb {κ : Type*} (e : ι ↪ κ) (S : SimplicialMulticomplex ι k) :
    (S.mapEmb e).simplices = S.simplices.map (Finset.map e) := by rfl

/-- Membership in `(S.mapEmb e).simplices`. -/
@[simp, grind =] theorem mem_mapEmb_iff {κ : Type*} (e : ι ↪ κ) (S : SimplicialMulticomplex ι k)
    (t : Finset κ) : t ∈ (S.mapEmb e).simplices ↔ ∃ s ∈ S.simplices, s.map e = t := by
  rw [simplices_mapEmb, Multiset.mem_map]

/-- Map a multicomplex along a vertex equivalence `e : ι ≃ κ`. -/
def mapEquiv {κ : Type*} (e : ι ≃ κ) (S : SimplicialMulticomplex ι k) :
    SimplicialMulticomplex κ k := S.mapEmb e.toEmbedding

/-- Definitional unfolding of `SimplicialMulticomplex.mapEquiv`. -/
theorem mapEquiv_def {κ : Type*} (e : ι ≃ κ) (S : SimplicialMulticomplex ι k) :
    S.mapEquiv e = S.mapEmb e.toEmbedding := by rfl

/-- Underlying simplices of `S.mapEquiv e`. -/
theorem simplices_mapEquiv {κ : Type*} (e : ι ≃ κ) (S : SimplicialMulticomplex ι k) :
    (S.mapEquiv e).simplices = S.simplices.map (Finset.map e.toEmbedding) := by rfl

/-- A multicomplex is **simple** if it has no repeated $k$-simplices (`Nodup`). -/
def IsSimple (S : SimplicialMulticomplex ι k) : Prop := S.simplices.Nodup

/-- Definitional unfolding of `SimplicialMulticomplex.IsSimple`. -/
theorem isSimple_def (S : SimplicialMulticomplex ι k) : S.IsSimple = S.simplices.Nodup := by rfl

/-- Characterization of `SimplicialMulticomplex.IsSimple`. -/
@[simp, grind =] theorem isSimple_iff {S : SimplicialMulticomplex ι k} :
    S.IsSimple ↔ S.simplices.Nodup := by rfl

/-- Every sub-multicomplex of a simple multicomplex is simple. -/
theorem IsSimple.mono {S T : SimplicialMulticomplex ι k} (hle : S ≤ T) (hT : T.IsSimple) :
    S.IsSimple := Multiset.nodup_of_le hle hT

/-- The empty multicomplex is simple. -/
theorem isSimple_bot : (⊥ : SimplicialMulticomplex ι k).IsSimple := by simp

/-- `mapEmb` preserves simplicity. -/
theorem IsSimple.mapEmb {κ : Type*} (e : ι ↪ κ) {S : SimplicialMulticomplex ι k}
    (hS : S.IsSimple) : (S.mapEmb e).IsSimple := Multiset.Nodup.map (Finset.map_injective e) hS

/-- An $r$-face of $S$ is an $(r + 1)$-element subset of some $k$-simplex of $S$. -/
def IsFace (S : SimplicialMulticomplex ι k) (r : ℕ) (R : Finset ι) : Prop :=
  R.card = r + 1 ∧ ∃ s ∈ S.simplices, R ⊆ s

/-- Definitional unfolding of `SimplicialMulticomplex.IsFace`. -/
theorem isFace_def (S : SimplicialMulticomplex ι k) (r : ℕ) (R : Finset ι) :
    S.IsFace r R = (R.card = r + 1 ∧ ∃ s ∈ S.simplices, R ⊆ s) := by rfl

/-- Characterization of `SimplicialMulticomplex.IsFace`. -/
@[simp, grind =] theorem isFace_iff {S : SimplicialMulticomplex ι k} {r : ℕ} {R : Finset ι} :
    S.IsFace r R ↔ R.card = r + 1 ∧ ∃ s ∈ S.simplices, R ⊆ s := by rfl

/-- Monotonicity of `IsFace` under sub-multicomplex inclusion. -/
theorem IsFace.mono {S T : SimplicialMulticomplex ι k} (hle : S ≤ T) {r : ℕ} {R : Finset ι}
    (hR : S.IsFace r R) : T.IsFace r R :=
  ⟨hR.1, let ⟨s, hs, hRs⟩ := hR.2; ⟨s, Multiset.mem_of_le hle hs, hRs⟩⟩

/-- The active vertex set $V(S)$ of a multicomplex $S$. -/
def vertices (S : SimplicialMulticomplex ι k) : Set ι := {v : ι | ∃ s ∈ S.simplices, v ∈ s}

/-- Definitional unfolding of `SimplicialMulticomplex.vertices`. -/
theorem vertices_def (S : SimplicialMulticomplex ι k) :
    S.vertices = {v : ι | ∃ s ∈ S.simplices, v ∈ s} := by rfl

/-- Membership in `S.vertices`. -/
@[simp, grind =] theorem mem_vertices_iff {S : SimplicialMulticomplex ι k} {v : ι} :
    v ∈ S.vertices ↔ ∃ s ∈ S.simplices, v ∈ s := by rfl

/-- Monotonicity of active vertex sets under `S ≤ T`. -/
theorem vertices_mono {S T : SimplicialMulticomplex ι k} (hle : S ≤ T) :
    S.vertices ⊆ T.vertices := fun _ ⟨s, hs, hvs⟩ ↦ ⟨s, Multiset.mem_of_le hle hs, hvs⟩

/-- The active vertex set of `⊥` is empty. -/
@[simp] theorem vertices_bot : (⊥ : SimplicialMulticomplex ι k).vertices = ∅ := by ext v; simp

/-- The ambient $1$-skeleton graph on $\iota$, joining distinct vertices in a common simplex. -/
def ambientGraph (S : SimplicialMulticomplex ι k) : SimpleGraph ι where
  Adj u v := u ≠ v ∧ ∃ s ∈ S.simplices, u ∈ s ∧ v ∈ s
  symm := ⟨fun _ _ ⟨hne, s, hs, hu, hv⟩ ↦ ⟨hne.symm, s, hs, hv, hu⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `SimplicialMulticomplex.ambientGraph`. -/
theorem ambientGraph_def (S : SimplicialMulticomplex ι k) :
    S.ambientGraph =
      { Adj := fun u v ↦ u ≠ v ∧ ∃ s ∈ S.simplices, u ∈ s ∧ v ∈ s
        symm := ⟨fun _ _ ⟨hne, s, hs, hu, hv⟩ ↦ ⟨hne.symm, s, hs, hv, hu⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by rfl

/-- Adjacency characterization of `SimplicialMulticomplex.ambientGraph`. -/
@[simp, grind =] theorem ambientGraph_adj {S : SimplicialMulticomplex ι k} {u v : ι} :
    S.ambientGraph.Adj u v ↔ u ≠ v ∧ ∃ s ∈ S.simplices, u ∈ s ∧ v ∈ s := by rfl

/-- The $1$-skeleton graph $G(S)$ induced on the active vertex set `S.vertices`. -/
def graph (S : SimplicialMulticomplex ι k) : SimpleGraph S.vertices :=
  S.ambientGraph.induce S.vertices

/-- Definitional unfolding of `SimplicialMulticomplex.graph`. -/
theorem graph_def (S : SimplicialMulticomplex ι k) :
    S.graph = S.ambientGraph.induce S.vertices := by rfl

/-- Adjacency characterization of `SimplicialMulticomplex.graph`. -/
@[simp, grind =] theorem graph_adj {S : SimplicialMulticomplex ι k} {u v : S.vertices} :
    S.graph.Adj u v ↔ u.1 ≠ v.1 ∧ ∃ s ∈ S.simplices, u.1 ∈ s ∧ v.1 ∈ s := by simp [graph]

end BasicAPI

section StarLinkBoundaryCycle

variable {ι : Type*} {k : ℕ}

/-- A simple multicomplex is bounded above by any multicomplex containing all its simplices. -/
theorem le_of_forall_mem {A B : SimplicialMulticomplex ι k}
    (hA : A.IsSimple) (h : ∀ s ∈ A.simplices, s ∈ B.simplices) : A ≤ B := by
  classical
  rw [le_iff_simplices, Multiset.le_iff_count]; intro s
  by_cases hs : s ∈ A.simplices
  · rw [Multiset.count_eq_one_of_mem hA hs]; exact Multiset.count_pos.mpr (h s hs)
  · rw [Multiset.count_eq_zero.mpr hs]; exact Nat.zero_le _

/-- The **star** of a vertex subset $F$ in $S$, retaining all $k$-simplices containing $F$. -/
noncomputable def star (S : SimplicialMulticomplex ι k) (F : Finset ι) :
    SimplicialMulticomplex ι k where
  simplices := @Multiset.filter (Finset ι) (F ⊆ ·) (fun _ ↦ Classical.propDecidable _) S.simplices
  card_eq _ hs :=
    S.card_eq _ (@Multiset.mem_of_mem_filter _ _ (fun _ ↦ Classical.propDecidable _) _ _ hs)

/-- Definitional unfolding of `SimplicialMulticomplex.star`. -/
theorem star_def (S : SimplicialMulticomplex ι k) (F : Finset ι) :
    (S.star F).simplices =
      @Multiset.filter (Finset ι) (F ⊆ ·)
        (fun _ ↦ Classical.propDecidable _) S.simplices := by rfl

/-- Under `[DecidableEq ι]`, `(S.star F).simplices` is `S.simplices.filter (F ⊆ ·)`. -/
theorem simplices_star_eq_filter [DecidableEq ι] (S : SimplicialMulticomplex ι k) (F : Finset ι) :
    (S.star F).simplices = S.simplices.filter (F ⊆ ·) := by rw [star_def]; congr 1

/-- Membership in `(S.star F).simplices`. -/
@[simp, grind =] theorem mem_star_iff {S : SimplicialMulticomplex ι k} {F s : Finset ι} :
    s ∈ (S.star F).simplices ↔ s ∈ S.simplices ∧ F ⊆ s := by
  classical
  rw [simplices_star_eq_filter, Multiset.mem_filter]

/-- The star of any subset is a sub-multicomplex of `S`. -/
theorem star_le (S : SimplicialMulticomplex ι k) (F : Finset ι) : S.star F ≤ S := by
  classical
  rw [le_iff_simplices, simplices_star_eq_filter]; exact Multiset.filter_le _ _

/-- Simplicity passes to stars. -/
theorem IsSimple.star {S : SimplicialMulticomplex ι k} (hS : S.IsSimple) (F : Finset ι) :
    (S.star F).IsSimple := hS.mono (S.star_le F)

/-- Monotonicity of stars under `S ≤ T`. -/
theorem star_mono {S T : SimplicialMulticomplex ι k} (hle : S ≤ T) (F : Finset ι) :
    S.star F ≤ T.star F := by
  classical
  rw [le_iff_simplices, simplices_star_eq_filter, simplices_star_eq_filter]
  exact Multiset.filter_le_filter _ hle

/-- Star of the empty multicomplex. -/
@[simp] theorem star_bot (F : Finset ι) : (⊥ : SimplicialMulticomplex ι k).star F = ⊥ := by
  classical
  apply SimplicialMulticomplex.ext; simp [simplices_star_eq_filter]

/-- Additivity of `star` with respect to multicomplex addition. -/
@[simp] theorem star_add (S T : SimplicialMulticomplex ι k) (F : Finset ι) :
    (S + T).star F = S.star F + T.star F := by
  classical
  apply SimplicialMulticomplex.ext
  rw [simplices_star_eq_filter, simplices_add, simplices_add, simplices_star_eq_filter,
    simplices_star_eq_filter, Multiset.filter_add]

/-- Simplex count of `(S + T).star F`. -/
theorem card_star_add (S T : SimplicialMulticomplex ι k) (F : Finset ι) :
    ((S + T).star F).simplices.card =
      (S.star F).simplices.card + (T.star F).simplices.card := by
  rw [star_add, simplices_add, Multiset.card_add]

/-- Equivariance of `star` under `mapEmb`. -/
theorem star_mapEmb {κ : Type*} (e : ι ↪ κ) (S : SimplicialMulticomplex ι k) (F : Finset ι) :
    (S.mapEmb e).star (F.map e) = (S.star F).mapEmb e := by
  classical
  apply SimplicialMulticomplex.ext
  rw [simplices_star_eq_filter, simplices_mapEmb, simplices_mapEmb, simplices_star_eq_filter,
    Multiset.filter_map]
  congr 1; exact Multiset.filter_congr fun s _ ↦ Finset.map_subset_map

/-- Simplex count of `(S.mapEmb e).star (F.map e)` equals `(S.star F).simplices.card`. -/
theorem card_star_mapEmb {κ : Type*} (e : ι ↪ κ) (S : SimplicialMulticomplex ι k) (F : Finset ι) :
    ((S.mapEmb e).star (F.map e)).simplices.card = (S.star F).simplices.card := by
  rw [star_mapEmb, simplices_mapEmb, Multiset.card_map]

/-- The **link** of a face $F$ with $|F| \le k$ in $S$. -/
noncomputable def link [DecidableEq ι] (S : SimplicialMulticomplex ι k) (F : Finset ι)
    (hF : F.card ≤ k) : SimplicialMulticomplex ι (k - F.card) where
  simplices := (S.star F).simplices.map (· \ F)
  card_eq _ ht := by
    obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.mp ht
    obtain ⟨hsS, hFs⟩ := mem_star_iff.mp hs
    rw [Finset.card_sdiff_of_subset hFs, S.card_eq s hsS]; omega

/-- Definitional unfolding of `SimplicialMulticomplex.link`. -/
theorem link_def [DecidableEq ι] (S : SimplicialMulticomplex ι k) (F : Finset ι)
    (hF : F.card ≤ k) : (S.link F hF).simplices = (S.star F).simplices.map (· \ F) := by rfl

/-- Membership in `(S.link F hF).simplices`. -/
@[simp, grind =] theorem mem_link_iff [DecidableEq ι] {S : SimplicialMulticomplex ι k}
    {F : Finset ι} {hF : F.card ≤ k} {t : Finset ι} :
    t ∈ (S.link F hF).simplices ↔ ∃ s ∈ S.simplices, F ⊆ s ∧ s \ F = t := by
  rw [link_def, Multiset.mem_map]; simp only [mem_star_iff, and_assoc]

/-- The set of **boundary ridges** of $S$: $k$-element sets in an odd number of simplices. -/
def bdryFaces (S : SimplicialMulticomplex ι k) : Set (Finset ι) :=
  {F : Finset ι | F.card = k ∧ Odd (S.star F).simplices.card}

/-- Definitional unfolding of `SimplicialMulticomplex.bdryFaces`. -/
theorem bdryFaces_def (S : SimplicialMulticomplex ι k) :
    S.bdryFaces = {F : Finset ι | F.card = k ∧ Odd (S.star F).simplices.card} := by rfl

/-- Membership in `S.bdryFaces`. -/
@[simp, grind =] theorem mem_bdryFaces_iff {S : SimplicialMulticomplex ι k} {F : Finset ι} :
    F ∈ S.bdryFaces ↔ F.card = k ∧ Odd (S.star F).simplices.card := by rfl

/-- The **modulo-$2$ boundary** $\partial S$ of a $k$-multicomplex ($k \ge 1$). -/
noncomputable def bdry [DecidableEq ι] (S : SimplicialMulticomplex ι k) (hk : 1 ≤ k) :
    SimplicialMulticomplex ι (k - 1) where
  simplices := ((S.simplices.toFinset.biUnion (·.powersetCard k)).filter
    fun F ↦ (S.star F).simplices.card % 2 = 1).val
  card_eq F hF := by
    obtain ⟨_, _, hsF⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp (Finset.mem_def.mp hF)).1
    have hcard : F.card = k := (Finset.mem_powersetCard.mp hsF).2
    omega

/-- Membership in `(S.bdry hk).simplices` agrees with `S.bdryFaces`. -/
@[simp, grind =] theorem mem_bdry_iff [DecidableEq ι] {S : SimplicialMulticomplex ι k}
    {hk : 1 ≤ k} {F : Finset ι} : F ∈ (S.bdry hk).simplices ↔ F ∈ S.bdryFaces := by
  change F ∈ (S.simplices.toFinset.biUnion (·.powersetCard k)).filter
      (fun G ↦ (S.star G).simplices.card % 2 = 1) ↔
    F.card = k ∧ Odd (S.star F).simplices.card
  rw [Finset.mem_filter, Finset.mem_biUnion, ← Nat.odd_iff]
  constructor
  · rintro ⟨⟨_, _, hsF⟩, hodd⟩; exact ⟨(Finset.mem_powersetCard.mp hsF).2, hodd⟩
  · rintro ⟨hFcard, hodd⟩
    obtain ⟨s, hs⟩ := Multiset.card_pos_iff_exists_mem.mp
      (Nat.pos_of_ne_zero fun h0 ↦ Nat.not_odd_zero (h0 ▸ hodd))
    obtain ⟨hsS, hFs⟩ := mem_star_iff.mp hs
    exact ⟨⟨s, Multiset.mem_toFinset.mpr hsS, Finset.mem_powersetCard.mpr ⟨hFs, hFcard⟩⟩, hodd⟩

/-- Definitional characterization of `S.bdry hk`. -/
theorem bdry_def [DecidableEq ι] (S : SimplicialMulticomplex ι k) (hk : 1 ≤ k) :
    (S.bdry hk).simplices = ((S.simplices.toFinset.biUnion (·.powersetCard k)).filter
      fun F ↦ (S.star F).simplices.card % 2 = 1).val := by rfl

/-- The boundary $\partial S$ is always simple. -/
theorem bdry_isSimple [DecidableEq ι] (S : SimplicialMulticomplex ι k) (hk : 1 ≤ k) :
    (S.bdry hk).IsSimple := Finset.nodup _

/-- A $k$-multicomplex $S$ is a **simplicial $k$-cycle** if every $k$-element subset $F$ is
contained in an even number of $k$-simplices of $S$. -/
def IsCycle (S : SimplicialMulticomplex ι k) : Prop :=
  ∀ F : Finset ι, F.card = k → Even (S.star F).simplices.card

/-- Definitional unfolding of `SimplicialMulticomplex.IsCycle`. -/
theorem isCycle_def (S : SimplicialMulticomplex ι k) :
    S.IsCycle = (∀ F : Finset ι, F.card = k → Even (S.star F).simplices.card) := by rfl

/-- Characterization of `SimplicialMulticomplex.IsCycle`. -/
@[simp, grind =] theorem isCycle_iff {S : SimplicialMulticomplex ι k} :
    S.IsCycle ↔ ∀ F : Finset ι, F.card = k → Even (S.star F).simplices.card := by rfl

/-- `S` is a $k$-cycle iff `S.bdryFaces = ∅`. -/
theorem isCycle_iff_bdryFaces_eq_empty {S : SimplicialMulticomplex ι k} :
    S.IsCycle ↔ S.bdryFaces = ∅ := by
  rw [isCycle_iff, Set.eq_empty_iff_forall_notMem]
  simp_rw [mem_bdryFaces_iff, not_and, Nat.not_odd_iff_even]

/-- For $k \ge 1$, `S` is a $k$-cycle iff $\partial S = \bot$. -/
theorem isCycle_iff_bdry_eq_bot [DecidableEq ι] {S : SimplicialMulticomplex ι k} (hk : 1 ≤ k) :
    S.IsCycle ↔ S.bdry hk = ⊥ := by
  rw [isCycle_iff_bdryFaces_eq_empty, Set.eq_empty_iff_forall_notMem,
    SimplicialMulticomplex.ext_iff, simplices_bot, Multiset.eq_zero_iff_forall_notMem]
  simp_rw [mem_bdry_iff]

/-- The empty multicomplex `⊥` is a $k$-cycle. -/
theorem isCycle_bot : (⊥ : SimplicialMulticomplex ι k).IsCycle := fun _ _ ↦ by simp

/-- Sum of two $k$-cycles is a $k$-cycle. -/
theorem IsCycle.add {S T : SimplicialMulticomplex ι k} (hS : S.IsCycle) (hT : T.IsCycle) :
    (S + T).IsCycle := fun F hF ↦ by rw [card_star_add]; exact (hS F hF).add (hT F hF)

/-- Difference `S - T` of two $k$-cycles with `T ≤ S` is a $k$-cycle. -/
theorem IsCycle.sub [DecidableEq ι] {S T : SimplicialMulticomplex ι k}
    (hS : S.IsCycle) (hT : T.IsCycle) (hTS : T ≤ S) : (S - T).IsCycle := fun F hF ↦ by
  have hcard : ((S - T).star F).simplices.card + (T.star F).simplices.card =
      (S.star F).simplices.card := by rw [← card_star_add, sub_add_cancel hTS]
  obtain ⟨a, ha⟩ := hS F hF; obtain ⟨b, hb⟩ := hT F hF; exact ⟨a - b, by omega⟩

/-- `mapEmb` preserves $k$-cycles. -/
theorem IsCycle.mapEmb {κ : Type*} (e : ι ↪ κ) {S : SimplicialMulticomplex ι k}
    (hS : S.IsCycle) : (S.mapEmb e).IsCycle := fun G hG ↦ by
  classical
  by_cases hsub : (G : Set κ) ⊆ Set.range e
  · let F : Finset ι := G.preimage e (fun _ _ _ _ h ↦ e.injective h)
    have hFG : F.map e = G := by
      ext y; rw [Finset.mem_map]; constructor
      · rintro ⟨x, hx, rfl⟩; exact Finset.mem_preimage.mp hx
      · intro hy; obtain ⟨x, hx⟩ := hsub hy
        exact ⟨x, Finset.mem_preimage.mpr (hx.symm ▸ hy), hx⟩
    rw [← hFG, card_star_mapEmb]; apply hS; rwa [← Finset.card_map e, hFG]
  · obtain ⟨y, hyG, hy_rng⟩ := Set.not_subset.mp hsub
    have h0 : ((S.mapEmb e).star G).simplices = 0 := by
      rw [Multiset.eq_zero_iff_forall_notMem]; intro t ht
      rw [mem_star_iff, mem_mapEmb_iff] at ht
      obtain ⟨⟨s, _, rfl⟩, hGt⟩ := ht
      obtain ⟨x, _, hxy⟩ := Finset.mem_map.mp (hGt hyG); exact hy_rng ⟨x, hxy⟩
    rw [h0, Multiset.card_zero]; exact Even.zero

/-- **Fundamental identity of simplicial homology mod $2$** ($\partial^2 = 0$): for $k \ge 1$ and
every $k$-multicomplex $S$, $\partial S$ is a $(k - 1)$-cycle. -/
theorem bdry_isCycle [DecidableEq ι] (S : SimplicialMulticomplex ι k) (hk : 1 ≤ k) :
    (S.bdry hk).IsCycle := by
  classical
  intro G hGcard
  let starG := (S.star G).simplices
  let K_G : Finset (Finset ι) := (starG.toFinset.biUnion (·.powersetCard k)).filter (G ⊆ ·)
  have hmem_KG : ∀ F : Finset ι,
      F ∈ K_G ↔ F.card = k ∧ G ⊆ F ∧ 0 < (S.star F).simplices.card := fun F ↦ by
    simp only [K_G, Finset.mem_filter, Finset.mem_biUnion, Multiset.mem_toFinset, mem_star_iff,
      Finset.mem_powersetCard, starG]
    constructor
    · rintro ⟨⟨s, ⟨hsS, _⟩, hFs, hFc⟩, hGF⟩
      exact ⟨hFc, hGF, Multiset.card_pos.mpr
        (multiset_ne_zero_of_mem (mem_star_iff.mpr ⟨hsS, hFs⟩))⟩
    · rintro ⟨hFc, hGF, hpos⟩
      obtain ⟨s, hs⟩ := Multiset.card_pos_iff_exists_mem.mp hpos
      obtain ⟨hsS, hFs⟩ := mem_star_iff.mp hs
      exact ⟨⟨s, ⟨hsS, hGF.trans hFs⟩, hFs, hFc⟩, hGF⟩
  have hsum_eq : (∑ F ∈ K_G, (S.star F).simplices.card) = 2 * starG.card := by
    have hcount : ∀ F ∈ K_G, (S.star F).simplices.card =
        (starG.filter (fun s ↦ F ⊆ s)).card := fun F hF ↦ by
      have hGF := ((hmem_KG F).mp hF).2.1
      rw [simplices_star_eq_filter]; dsimp only [starG]
      rw [simplices_star_eq_filter, Multiset.filter_filter]
      exact congrArg Multiset.card
        (Multiset.filter_congr fun s _ ↦ ⟨fun h ↦ ⟨h, hGF.trans h⟩, fun h ↦ h.1⟩)
    rw [Finset.sum_congr rfl hcount]
    have hswap : ∀ m : Multiset (Finset ι),
        (∑ F ∈ K_G, (m.filter (fun s ↦ F ⊆ s)).card) =
          (m.map (fun s ↦ (K_G.filter (fun F ↦ F ⊆ s)).card)).sum := fun m ↦ by
      induction m using Multiset.induction_on with
      | empty => simp
      | @cons s m ih =>
        rw [Multiset.map_cons, Multiset.sum_cons, ← ih]
        have hstep : ∀ F : Finset ι, (Multiset.filter (fun x ↦ F ⊆ x) (s ::ₘ m)).card =
            (if F ⊆ s then 1 else 0) + (Multiset.filter (fun x ↦ F ⊆ x) m).card := fun F ↦ by
          rw [Multiset.filter_cons]; split_ifs <;> simp [Nat.add_comm]
        simp_rw [hstep, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.card_eq_sum_ones]
    rw [hswap starG]
    have htwo : starG.map (fun s ↦ (K_G.filter (fun F ↦ F ⊆ s)).card) =
        starG.map (fun _ ↦ 2) := by
      refine Multiset.map_congr rfl fun s hs ↦ ?_
      obtain ⟨hsS, hGs⟩ := mem_star_iff.mp hs
      have hset : K_G.filter (fun F ↦ F ⊆ s) = (s.powersetCard (G.card + 1)).filter (G ⊆ ·) := by
        ext F; simp only [Finset.mem_filter, Finset.mem_powersetCard, hmem_KG]
        exact ⟨fun ⟨⟨hFc, hGF, _⟩, hFs⟩ ↦ ⟨⟨hFs, by omega⟩, hGF⟩,
          fun ⟨⟨hFs, hFc⟩, hGF⟩ ↦ ⟨⟨by omega, hGF, Multiset.card_pos.mpr
            (multiset_ne_zero_of_mem (mem_star_iff.mpr ⟨hsS, hFs⟩))⟩, hFs⟩⟩
      rw [hset]
      exact card_powersetCard_filter_subset hGs (by rw [S.card_eq s hsS, hGcard]; omega)
    rw [htwo, Multiset.map_const', Multiset.sum_replicate, smul_eq_mul, mul_comm]
  have hstar_bdry : ((S.bdry hk).star G).simplices.toFinset =
      K_G.filter (fun F ↦ Odd (S.star F).simplices.card) := by
    ext F; simp only [Multiset.mem_toFinset, mem_star_iff, mem_bdry_iff, mem_bdryFaces_iff,
      Finset.mem_filter, hmem_KG]
    exact ⟨fun ⟨⟨hFc, ho⟩, hGF⟩ ↦
        ⟨⟨hFc, hGF, Nat.pos_of_ne_zero fun h0 ↦ Nat.not_odd_zero (h0 ▸ ho)⟩, ho⟩,
      fun ⟨⟨hFc, hGF, _⟩, ho⟩ ↦ ⟨⟨hFc, ho⟩, hGF⟩⟩
  have hcard_bdry : ((S.bdry hk).star G).simplices.card =
      (K_G.filter (fun F ↦ Odd (S.star F).simplices.card)).card := by
    rw [← hstar_bdry, Multiset.toFinset_card_of_nodup ((bdry_isSimple S hk).star G)]
  have hmod : (∑ F ∈ K_G, (S.star F).simplices.card) % 2 =
      (K_G.filter (fun F ↦ Odd (S.star F).simplices.card)).card % 2 := by
    rw [Finset.sum_nat_mod, Finset.card_filter]
    refine congrArg (· % 2) (Finset.sum_congr rfl fun F _ ↦ ?_)
    by_cases hodd : Odd (S.star F).simplices.card
    · simp [hodd, Nat.odd_iff.mp hodd]
    · simp [hodd, Nat.even_iff.mp (Nat.not_odd_iff_even.mp hodd)]
  rw [hsum_eq] at hmod; rw [hcard_bdry, Nat.even_iff]; omega

/-- Links of faces in a $k$-cycle are cycles of the reduced dimension. -/
theorem link_isCycle [DecidableEq ι] {S : SimplicialMulticomplex ι k} (hS : S.IsCycle)
    (F : Finset ι) (hF : F.card ≤ k) : (S.link F hF).IsCycle := by
  classical
  intro G hGcard
  by_cases hdisj : Disjoint G F
  · have hstar_eq : ((S.link F hF).star G).simplices = (S.star (G ∪ F)).simplices.map (· \ F) := by
      rw [simplices_star_eq_filter, link_def, Multiset.filter_map, simplices_star_eq_filter,
        simplices_star_eq_filter, Multiset.filter_filter]
      congr 1; refine Multiset.filter_congr fun s _ ↦ ?_
      simp only [Function.comp_def, Finset.union_subset_iff]
      exact ⟨fun ⟨hGs, hFs⟩ ↦ ⟨hGs.trans Finset.sdiff_subset, hFs⟩, fun ⟨hGs, hFs⟩ ↦
        ⟨fun x hxG ↦ Finset.mem_sdiff.mpr ⟨hGs hxG, Finset.disjoint_left.mp hdisj hxG⟩, hFs⟩⟩
    rw [hstar_eq, Multiset.card_map]; apply hS
    rw [Finset.card_union_of_disjoint hdisj, hGcard]; omega
  · obtain ⟨x, hxG, hxF⟩ := Finset.not_disjoint_iff.mp hdisj
    have h0 : ((S.link F hF).star G).simplices = 0 := by
      rw [Multiset.eq_zero_iff_forall_notMem]; intro t ht
      rw [mem_star_iff, mem_link_iff] at ht
      obtain ⟨⟨s, _, _, rfl⟩, hGt⟩ := ht; exact (Finset.mem_sdiff.mp (hGt hxG)).2 hxF
    rw [h0, Multiset.card_zero]; exact Even.zero

/-- A $k$-multicomplex $S$ is a **simplicial $k$-circuit** if it is a minimal nonempty $k$-cycle. -/
def IsCircuit (S : SimplicialMulticomplex ι k) : Prop :=
  S.IsCycle ∧ S.simplices ≠ 0 ∧ ∀ T ≤ S, T.simplices ≠ 0 → T.IsCycle → T = S

/-- Definitional unfolding of `SimplicialMulticomplex.IsCircuit`. -/
theorem isCircuit_def (S : SimplicialMulticomplex ι k) :
    S.IsCircuit =
      (S.IsCycle ∧ S.simplices ≠ 0 ∧ ∀ T ≤ S, T.simplices ≠ 0 → T.IsCycle → T = S) := by rfl

/-- Characterization of `SimplicialMulticomplex.IsCircuit`. -/
@[simp, grind =] theorem isCircuit_iff {S : SimplicialMulticomplex ι k} :
    S.IsCircuit ↔
      S.IsCycle ∧ S.simplices ≠ 0 ∧ ∀ T ≤ S, T.simplices ≠ 0 → T.IsCycle → T = S := by rfl

/-- Every $k$-circuit is a $k$-cycle. -/
theorem IsCircuit.isCycle {S : SimplicialMulticomplex ι k} (hS : S.IsCircuit) : S.IsCycle := hS.1

/-- Every $k$-circuit is nonempty. -/
theorem IsCircuit.simplices_ne_zero {S : SimplicialMulticomplex ι k} (hS : S.IsCircuit) :
    S.simplices ≠ 0 := hS.2.1

/-- Minimality of a $k$-circuit among nonempty $k$-cycles. -/
theorem IsCircuit.minimal {S T : SimplicialMulticomplex ι k} (hS : S.IsCircuit)
    (hTS : T ≤ S) (hne : T.simplices ≠ 0) (hT : T.IsCycle) : T = S := hS.2.2 T hTS hne hT

/-- `mapEmb` preserves $k$-circuits. -/
theorem IsCircuit.mapEmb {κ : Type*} (e : ι ↪ κ) {S : SimplicialMulticomplex ι k}
    (hS : S.IsCircuit) : (S.mapEmb e).IsCircuit := by
  classical
  refine ⟨hS.isCycle.mapEmb e, by simp [simplices_mapEmb, hS.simplices_ne_zero],
    fun T hTS hTne hTcyc ↦ ?_⟩
  have hT_sub : ∀ t ∈ T.simplices, ∃ s ∈ S.simplices, s.map e = t := fun t ht ↦
    (mem_mapEmb_iff e S t).mp (Multiset.mem_of_le hTS ht)
  let pullback : SimplicialMulticomplex ι k :=
    { simplices := T.simplices.pmap (fun t ht ↦ (hT_sub t ht).choose) (fun _ ht ↦ ht)
      card_eq := fun s hs ↦ by
        obtain ⟨t, ht, rfl⟩ := Multiset.mem_pmap.mp hs
        exact S.card_eq _ (hT_sub t ht).choose_spec.1 }
  have hpull_map : pullback.mapEmb e = T := by
    apply SimplicialMulticomplex.ext; rw [simplices_mapEmb, Multiset.map_pmap]
    have heq : T.simplices.pmap (fun t ht ↦ (hT_sub t ht).choose.map e) (fun _ ht ↦ ht) =
        T.simplices.pmap (fun t _ ↦ t) (fun _ _ ↦ trivial) :=
      Multiset.pmap_congr T.simplices fun t ht _ _ ↦ (hT_sub t ht).choose_spec.2
    rw [heq, Multiset.pmap_eq_map, Multiset.map_id']
  have hpull_le : pullback ≤ S := by
    rw [le_iff_simplices, ← Multiset.map_le_map_iff (Finset.map_injective e)]
    change (pullback.mapEmb e).simplices ≤ (S.mapEmb e).simplices; rw [hpull_map]; exact hTS
  have hpull_ne : pullback.simplices ≠ 0 := fun h0 ↦
    hTne (hpull_map ▸ by rw [simplices_mapEmb, h0, Multiset.map_zero])
  have hpull_cyc : pullback.IsCycle := fun F hF ↦ by
    rw [← card_star_mapEmb e pullback F, hpull_map]; exact hTcyc (F.map e) (by simp [hF])
  rw [← hpull_map, hS.minimal hpull_le hpull_ne hpull_cyc]

/-- A **trivial $k$-circuit** consists of a single $k$-simplex repeated with multiplicity $2$. -/
def IsTrivialCircuit (S : SimplicialMulticomplex ι k) : Prop :=
  ∃ σ : Finset ι, σ.card = k + 1 ∧ S.simplices = σ ::ₘ {σ}

/-- Definitional unfolding of `SimplicialMulticomplex.IsTrivialCircuit`. -/
theorem isTrivialCircuit_def (S : SimplicialMulticomplex ι k) :
    S.IsTrivialCircuit = (∃ σ : Finset ι, σ.card = k + 1 ∧ S.simplices = σ ::ₘ {σ}) := by rfl

/-- Characterization of `SimplicialMulticomplex.IsTrivialCircuit`. -/
@[simp, grind =] theorem isTrivialCircuit_iff {S : SimplicialMulticomplex ι k} :
    S.IsTrivialCircuit ↔ ∃ σ : Finset ι, σ.card = k + 1 ∧ S.simplices = σ ::ₘ {σ} := by rfl

/-- Every trivial $k$-circuit is a $k$-circuit. -/
theorem IsTrivialCircuit.isCircuit {S : SimplicialMulticomplex ι k} (hS : S.IsTrivialCircuit) :
    S.IsCircuit := by
  classical
  obtain ⟨σ, hσcard, hS_eq⟩ := hS
  have hcyc : S.IsCycle := fun F _ ↦ by
    rw [simplices_star_eq_filter, hS_eq]
    by_cases hFσ : F ⊆ σ <;> simp [Multiset.filter_singleton, hFσ]
  refine ⟨hcyc, by rw [hS_eq]; simp, fun T hTS hTne hTcyc ↦ ?_⟩
  have hTS' : T.simplices ≤ σ ::ₘ {σ} := hS_eq ▸ hTS
  have hcard_le : T.simplices.card ≤ 2 := (Multiset.card_le_card hTS').trans (by simp)
  have hcard_pos : 0 < T.simplices.card := Multiset.card_pos.mpr hTne
  have hnot_one : T.simplices.card ≠ 1 := fun h1 ↦ by
    obtain ⟨τ, hτ_eq⟩ := Multiset.card_eq_one.mp h1
    have hτ_mem : τ ∈ σ ::ₘ ({σ} : Multiset (Finset ι)) :=
      Multiset.mem_of_le hTS' (hτ_eq ▸ Multiset.mem_singleton_self τ)
    simp only [Multiset.mem_cons, Multiset.mem_singleton, or_self] at hτ_mem; subst hτ_mem
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < τ.card)
    have hodd := hTcyc (τ.erase x) (by rw [Finset.card_erase_of_mem hx, hσcard]; omega)
    rw [simplices_star_eq_filter, hτ_eq, Multiset.filter_singleton,
      ite_eq_left_iff.mpr (fun h ↦ (h (Finset.erase_subset x τ)).elim),
      Multiset.card_singleton] at hodd
    exact absurd hodd (by decide)
  exact SimplicialMulticomplex.ext (Multiset.eq_of_le_of_card_le hTS
    (by rw [show T.simplices.card = 2 by omega, hS_eq]; simp))

/-- Every $k$-circuit is either simple or a trivial $k$-circuit. -/
theorem IsCircuit.isSimple_or_isTrivialCircuit {S : SimplicialMulticomplex ι k} (hS : S.IsCircuit) :
    S.IsSimple ∨ S.IsTrivialCircuit := by
  classical
  by_cases hsimple : S.IsSimple
  · exact Or.inl hsimple
  · right
    rw [isSimple_iff, Multiset.nodup_iff_count_le_one] at hsimple
    push Not at hsimple; obtain ⟨σ, hcount⟩ := hsimple
    have hσ_mem : σ ∈ S.simplices := Multiset.count_pos.mp (by omega)
    have hσcard : σ.card = k + 1 := S.card_eq σ hσ_mem
    let T : SimplicialMulticomplex ι k := ⟨σ ::ₘ {σ}, fun s hs ↦ by
      simp only [Multiset.mem_cons, Multiset.mem_singleton, or_self] at hs; rw [hs, hσcard]⟩
    have hT_triv : T.IsTrivialCircuit := ⟨σ, hσcard, rfl⟩
    have hTS : T ≤ S := by
      rw [le_iff_simplices, Multiset.le_iff_count]; intro τ
      by_cases hτ : τ = σ
      · subst hτ; change (τ ::ₘ ({τ} : Multiset (Finset ι))).count τ ≤ S.simplices.count τ
        simp only [Multiset.count_cons_self, Multiset.count_singleton, ↓reduceIte]; omega
      · change (σ ::ₘ ({σ} : Multiset (Finset ι))).count τ ≤ S.simplices.count τ
        simp [hτ]
    exact (hS.minimal hTS (by change σ ::ₘ ({σ} : Multiset (Finset ι)) ≠ 0; simp)
      hT_triv.isCircuit.isCycle) ▸ hT_triv

end StarLinkBoundaryCycle

section Operations

variable {ι : Type*} {k : ℕ}

/-- Symmetric difference $S \triangle T$ of two $k$-multicomplexes. -/
def symmDiff [DecidableEq ι] (S T : SimplicialMulticomplex ι k) : SimplicialMulticomplex ι k where
  simplices := (_root_.symmDiff S.simplices.toFinset T.simplices.toFinset).val
  card_eq s hs := by
    have hs' := Finset.mem_symmDiff.mp (Finset.mem_def.mpr hs)
    rw [Multiset.mem_toFinset, Multiset.mem_toFinset] at hs'
    exact hs'.elim (fun h ↦ S.card_eq s h.1) (fun h ↦ T.card_eq s h.1)

/-- Definitional unfolding of `SimplicialMulticomplex.symmDiff`. -/
theorem symmDiff_def [DecidableEq ι] (S T : SimplicialMulticomplex ι k) :
    (S.symmDiff T).simplices =
      (_root_.symmDiff S.simplices.toFinset T.simplices.toFinset).val := by rfl

/-- Membership in `(S.symmDiff T).simplices`. -/
@[simp, grind =] theorem mem_symmDiff_iff [DecidableEq ι] {S T : SimplicialMulticomplex ι k}
    {s : Finset ι} : s ∈ (S.symmDiff T).simplices ↔
      (s ∈ S.simplices ∧ s ∉ T.simplices) ∨ (s ∈ T.simplices ∧ s ∉ S.simplices) := by
  change s ∈ _root_.symmDiff S.simplices.toFinset T.simplices.toFinset ↔ _
  rw [Finset.mem_symmDiff, Multiset.mem_toFinset, Multiset.mem_toFinset]

/-- `S.symmDiff T` is always simple. -/
theorem symmDiff_isSimple [DecidableEq ι] (S T : SimplicialMulticomplex ι k) :
    (S.symmDiff T).IsSimple := Finset.nodup _

/-- Boundary ridges of `S.symmDiff T` equal `S.bdryFaces ∆ T.bdryFaces` for simple $S, T$. -/
theorem symmDiff_bdryFaces [DecidableEq ι] {S T : SimplicialMulticomplex ι k}
    (hS : S.IsSimple) (hT : T.IsSimple) :
    (S.symmDiff T).bdryFaces = _root_.symmDiff S.bdryFaces T.bdryFaces := by
  classical
  ext F; simp only [mem_bdryFaces_iff, Set.mem_symmDiff]
  let A := (S.star F).simplices.toFinset
  let B := (T.star F).simplices.toFinset
  have hstar_card : ((S.symmDiff T).star F).simplices.card + 2 * (A ∩ B).card =
      (S.star F).simplices.card + (T.star F).simplices.card := by
    have hAB : ((S.symmDiff T).star F).simplices.toFinset = _root_.symmDiff A B := by
      ext s; simp only [Multiset.mem_toFinset, mem_star_iff, mem_symmDiff_iff,
        Finset.mem_symmDiff, A, B]; tauto
    have h1 := Finset.card_sdiff_add_card_inter A B
    have h2 : (B \ A).card + (A ∩ B).card = B.card := by
      rw [Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter B A
    have h3 : (_root_.symmDiff A B).card = (A \ B).card + (B \ A).card := by
      rw [Finset.symmDiff_def]; exact Finset.card_union_of_disjoint disjoint_sdiff_sdiff
    rw [← Multiset.toFinset_card_of_nodup ((symmDiff_isSimple S T).star F), hAB, h3,
      ← Multiset.toFinset_card_of_nodup (hS.star F),
      ← Multiset.toFinset_card_of_nodup (hT.star F)]
    change _ = A.card + B.card; omega
  by_cases hFk : F.card = k <;> simp only [hFk, true_and, false_and, or_self]
  rw [Nat.odd_iff, Nat.odd_iff, Nat.odd_iff]; omega

/-- The symmetric difference of two simple $k$-cycles is a $k$-cycle. -/
theorem IsCycle.symmDiff [DecidableEq ι] {S T : SimplicialMulticomplex ι k}
    (hSs : S.IsSimple) (hTs : T.IsSimple) (hS : S.IsCycle) (hT : T.IsCycle) :
    (S.symmDiff T).IsCycle := by
  rw [isCycle_iff_bdryFaces_eq_empty, symmDiff_bdryFaces hSs hTs,
    isCycle_iff_bdryFaces_eq_empty.mp hS, isCycle_iff_bdryFaces_eq_empty.mp hT]
  simp

private lemma injOn_contractMap {ι : Type*} [DecidableEq ι] {u v : ι} (huv : u ≠ v)
    {s : Finset ι} (hnot : ¬ (u ∈ s ∧ v ∈ s)) :
    Set.InjOn (fun x ↦ if x = v then u else x) (s : Set ι) := by
  intro x hx y hy hxy
  by_cases hxv : x = v <;> by_cases hyv : y = v <;> simp only [hxv, hyv, ↓reduceIte] at hxy
  · exact hxv.trans hyv.symm
  · subst hxv; exact (hnot ⟨hxy ▸ hy, hx⟩).elim
  · subst hyv; exact (hnot ⟨hxy.symm ▸ hx, hy⟩).elim
  · exact hxy

/-- Contraction of vertex $v$ onto vertex $u$ in a $k$-multicomplex $S$ (deleting simplices
containing both $u$ and $v$, and mapping $v \mapsto u$ in remaining simplices). -/
def contractVertexOnto [DecidableEq ι] (S : SimplicialMulticomplex ι k) (u v : ι) :
    SimplicialMulticomplex ι k where
  simplices := if u = v then S.simplices else
    (S.simplices.filter fun s ↦ ¬ (u ∈ s ∧ v ∈ s)).map
      (Finset.image (fun x ↦ if x = v then u else x))
  card_eq t ht := by
    by_cases huv : u = v
    · simp only [huv, ↓reduceIte] at ht; exact S.card_eq t ht
    · simp only [huv, ↓reduceIte, Multiset.mem_map, Multiset.mem_filter] at ht
      obtain ⟨s, ⟨hs, hnot⟩, rfl⟩ := ht
      rw [Finset.card_image_of_injOn (injOn_contractMap huv hnot), S.card_eq s hs]

/-- Definitional unfolding of `SimplicialMulticomplex.contractVertexOnto`. -/
theorem contractVertexOnto_def [DecidableEq ι] (S : SimplicialMulticomplex ι k) (u v : ι) :
    (S.contractVertexOnto u v).simplices = if u = v then S.simplices else
      (S.simplices.filter fun s ↦ ¬ (u ∈ s ∧ v ∈ s)).map
        (Finset.image (fun x ↦ if x = v then u else x)) := by rfl

/-- Contraction onto the same vertex is the identity. -/
@[simp] theorem contractVertexOnto_self [DecidableEq ι] (S : SimplicialMulticomplex ι k) (u : ι) :
    S.contractVertexOnto u u = S := by
  apply SimplicialMulticomplex.ext; simp [contractVertexOnto_def]

/-- When $u \ne v$, no simplex of `S.contractVertexOnto u v` contains $v$. -/
theorem notMem_of_mem_contractVertexOnto [DecidableEq ι] {S : SimplicialMulticomplex ι k}
    {u v : ι} (huv : u ≠ v) {t : Finset ι} (ht : t ∈ (S.contractVertexOnto u v).simplices) :
    v ∉ t := by
  rw [contractVertexOnto_def, ite_eq_right_iff.mpr (fun h ↦ (huv h).elim), Multiset.mem_map] at ht
  obtain ⟨s, _, rfl⟩ := ht; intro hv
  obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hv
  split_ifs at hx with hxv <;> [exact huv hx; exact hxv hx]

/-- Star of a face $F$ with $v \in F$ in `S.contractVertexOnto u v` ($u \ne v$) is `⊥`. -/
theorem star_contractVertexOnto_mem_target [DecidableEq ι] (S : SimplicialMulticomplex ι k)
    {u v : ι} (huv : u ≠ v) {F : Finset ι} (hvF : v ∈ F) :
    (S.contractVertexOnto u v).star F = ⊥ := by
  apply SimplicialMulticomplex.ext; rw [simplices_bot, Multiset.eq_zero_iff_forall_notMem]
  intro t ht; rw [mem_star_iff] at ht; exact notMem_of_mem_contractVertexOnto huv ht.1 (ht.2 hvF)

/-- Star count of a $k$-face $F$ avoiding $\{u, v\}$ is unchanged under contracting $v$ onto $u$. -/
theorem card_star_contractVertexOnto_notMem [DecidableEq ι] (S : SimplicialMulticomplex ι k)
    {u v : ι} (huv : u ≠ v) {F : Finset ι} (huF : u ∉ F) (hvF : v ∉ F) (hF : F.card = k) :
    ((S.contractVertexOnto u v).star F).simplices.card = (S.star F).simplices.card := by
  classical
  have hiff : ∀ s : Finset ι,
      (F ⊆ s.image (fun x ↦ if x = v then u else x) ↔ F ⊆ s) := fun s ↦ ⟨fun h x hxF ↦ by
    obtain ⟨y, hys, hyx⟩ := Finset.mem_image.mp (h hxF)
    split_ifs at hyx with hyv <;> [exact (huF (hyx ▸ hxF)).elim; exact hyx ▸ hys],
    fun h x hxF ↦ Finset.mem_image.mpr
      ⟨x, h hxF, ite_eq_right_iff.mpr fun h' ↦ (hvF (h' ▸ hxF)).elim⟩⟩
  have hno_both : ∀ s ∈ S.simplices, F ⊆ s → ¬ (u ∈ s ∧ v ∈ s) := fun s hs hFs ⟨hus, hvs⟩ ↦ by
    have hsub : insert u (insert v F) ⊆ s :=
      Finset.insert_subset_iff.mpr ⟨hus, Finset.insert_subset_iff.mpr ⟨hvs, hFs⟩⟩
    have hu_not : u ∉ insert v F := fun h ↦ (Finset.mem_insert.mp h).elim (fun h' ↦ huv h') huF
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hu_not, Finset.card_insert_of_notMem hvF, hF,
      S.card_eq s hs] at hle
    omega
  rw [simplices_star_eq_filter, contractVertexOnto_def,
    ite_eq_right_iff.mpr (fun h ↦ (huv h).elim), Multiset.filter_map, Multiset.card_map]
  simp only [Function.comp_def]
  have heq : (S.simplices.filter fun s ↦ ¬ (u ∈ s ∧ v ∈ s)).filter
      (fun s ↦ F ⊆ s.image (fun x ↦ if x = v then u else x)) = S.simplices.filter (F ⊆ ·) := by
    ext s; simp only [Multiset.count_filter]
    by_cases hs : s ∈ S.simplices
    · by_cases hnot : ¬ (u ∈ s ∧ v ∈ s)
      · simp [hnot, hiff s]
      · simp [hnot, show ¬ (F ⊆ s) from fun hFs ↦ hnot (hno_both s hs hFs)]
    · simp [Multiset.count_eq_zero.mpr hs]
  rw [heq, simplices_star_eq_filter]

/-- Exact face-star counting identity when $u \in F$ and $v \notin F$. -/
theorem card_star_contractVertexOnto_mem [DecidableEq ι] (S : SimplicialMulticomplex ι k)
    {u v : ι} (huv : u ≠ v) {F : Finset ι} (huF : u ∈ F) (hvF : v ∉ F) :
    ((S.contractVertexOnto u v).star F).simplices.card +
        2 * (S.star (insert v F)).simplices.card =
      (S.star F).simplices.card + (S.star (insert v (F.erase u))).simplices.card := by
  classical
  let Fv : Finset ι := insert v (F.erase u)
  have hchar : ∀ s : Finset ι, ¬ (u ∈ s ∧ v ∈ s) →
      (F ⊆ s.image (fun x ↦ if x = v then u else x) ↔
        (F ⊆ s ∧ v ∉ s) ∨ (Fv ⊆ s ∧ u ∉ s)) := fun s hnot ↦ by
    constructor
    · intro hsub
      have hFu : F.erase u ⊆ s := fun x hx ↦ by
        obtain ⟨hx_ne, hxF⟩ := Finset.mem_erase.mp hx
        obtain ⟨y, hys, hyx⟩ := Finset.mem_image.mp (hsub hxF)
        split_ifs at hyx with hyv <;> [exact (hx_ne hyx.symm).elim; exact hyx ▸ hys]
      obtain ⟨y, hys, hyu⟩ := Finset.mem_image.mp (hsub huF)
      split_ifs at hyu with hyv
      · exact Or.inr
          ⟨Finset.insert_subset_iff.mpr ⟨hyv ▸ hys, hFu⟩, fun hus ↦ hnot ⟨hus, hyv ▸ hys⟩⟩
      · exact Or.inl ⟨fun x hx ↦ if hxu : x = u then hxu ▸ hyu ▸ hys else
          hFu (Finset.mem_erase.mpr ⟨hxu, hx⟩), fun hvs ↦ hnot ⟨hyu ▸ hys, hvs⟩⟩
    · rintro (⟨hFs, _⟩ | ⟨hFvs, _⟩) x hxF
      · exact Finset.mem_image.mpr
          ⟨x, hFs hxF, ite_eq_right_iff.mpr fun h ↦ (hvF (h ▸ hxF)).elim⟩
      · by_cases hxu : x = u
        · exact Finset.mem_image.mpr ⟨v, hFvs (Finset.mem_insert_self v _), by simp [hxu]⟩
        · exact Finset.mem_image.mpr
            ⟨x, hFvs (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxu, hxF⟩)),
              ite_eq_right_iff.mpr fun h ↦ (hvF (h ▸ hxF)).elim⟩
  have hcount_lhs : ((S.contractVertexOnto u v).star F).simplices.card =
      (S.simplices.filter fun s ↦ F ⊆ s ∧ v ∉ s).card +
        (S.simplices.filter fun s ↦ Fv ⊆ s ∧ u ∉ s).card := by
    rw [simplices_star_eq_filter, contractVertexOnto_def,
      ite_eq_right_iff.mpr (fun h ↦ (huv h).elim), Multiset.filter_map,
      Multiset.card_map, Multiset.filter_filter]
    simp only [Function.comp_def]
    have hsplit : Multiset.filter
        (fun s ↦ F ⊆ s.image (fun x ↦ if x = v then u else x) ∧ ¬ (u ∈ s ∧ v ∈ s))
        S.simplices = Multiset.filter (fun s ↦ F ⊆ s ∧ v ∉ s) S.simplices +
          Multiset.filter (fun s ↦ Fv ⊆ s ∧ u ∉ s) S.simplices := by
      ext s; simp only [Multiset.count_add, Multiset.count_filter]
      by_cases hs : s ∈ S.simplices
      · by_cases h1 : F ⊆ s ∧ v ∉ s <;> by_cases h2 : Fv ⊆ s ∧ u ∉ s
        · exact (h2.2 (h1.1 huF)).elim
        · simp [h1, h2, (hchar s (fun h ↦ h1.2 h.2)).mpr (Or.inl h1)]
        · simp [h1, h2, (hchar s (fun h ↦ h2.2 h.1)).mpr (Or.inr h2)]
        · by_cases hnot : ¬ (u ∈ s ∧ v ∈ s)
          · have h3 : ¬ (F ⊆ s.image (fun x ↦ if x = v then u else x)) := by
              rw [hchar s hnot]; exact fun h ↦ h.elim h1 h2
            simp [h1, h2, hnot, h3]
          · simp [h1, h2, hnot]
      · simp [Multiset.count_eq_zero.mpr hs]
    rw [hsplit, Multiset.card_add]
  have hF_split : (S.star F).simplices.card = (S.simplices.filter fun s ↦ F ⊆ s ∧ v ∈ s).card +
      (S.simplices.filter fun s ↦ F ⊆ s ∧ v ∉ s).card := by
    rw [simplices_star_eq_filter]; exact multiset_filter_split _ (F ⊆ ·) (v ∈ ·)
  have hFv_split : (S.star Fv).simplices.card = (S.simplices.filter fun s ↦ Fv ⊆ s ∧ u ∈ s).card +
      (S.simplices.filter fun s ↦ Fv ⊆ s ∧ u ∉ s).card := by
    rw [simplices_star_eq_filter]; exact multiset_filter_split _ (Fv ⊆ ·) (u ∈ ·)
  have h1 : (S.star (insert v F)).simplices.card =
      (S.simplices.filter fun s ↦ F ⊆ s ∧ v ∈ s).card := by
    rw [simplices_star_eq_filter]
    exact congrArg Multiset.card
      (Multiset.filter_congr fun s _ ↦ Finset.insert_subset_iff.trans and_comm)
  have h2 : (S.star (insert v F)).simplices.card =
      (S.simplices.filter fun s ↦ Fv ⊆ s ∧ u ∈ s).card := by
    rw [simplices_star_eq_filter]
    refine congrArg Multiset.card (Multiset.filter_congr fun s _ ↦ ?_)
    simp only [Fv, Finset.insert_subset_iff]
    exact ⟨fun ⟨hv, hF⟩ ↦ ⟨⟨hv, fun x hx ↦ hF (Finset.mem_erase.mp hx).2⟩, hF huF⟩,
      fun ⟨⟨hv, hFu⟩, hu⟩ ↦ ⟨hv, fun x hx ↦
        if hxu : x = u then hxu ▸ hu else hFu (Finset.mem_erase.mpr ⟨hxu, hx⟩)⟩⟩
  dsimp only [Fv] at hcount_lhs hFv_split h2; omega

/-- Vertex contraction `S.contractVertexOnto u v` preserves $k$-cycles. -/
theorem IsCycle.contractVertexOnto [DecidableEq ι] {S : SimplicialMulticomplex ι k}
    (hS : S.IsCycle) (u v : ι) : (S.contractVertexOnto u v).IsCycle := by
  by_cases huv : u = v
  · subst huv; simpa using hS
  · intro F hFcard
    by_cases hvF : v ∈ F
    · rw [star_contractVertexOnto_mem_target S huv hvF, simplices_bot, Multiset.card_zero]
      exact Even.zero
    · by_cases huF : u ∈ F
      · have hform := card_star_contractVertexOnto_mem S huv huF hvF
        have hFv_card : (insert v (F.erase u)).card = k := by
          rw [Finset.card_insert_of_notMem (fun h ↦ hvF (Finset.mem_of_mem_erase h)),
            Finset.card_erase_of_mem huF]
          have := Finset.card_pos.mpr ⟨u, huF⟩; omega
        obtain ⟨a, ha⟩ := hS F hFcard; obtain ⟨b, hb⟩ := hS (insert v (F.erase u)) hFv_card
        exact ⟨a + b - (S.star (insert v F)).simplices.card, by omega⟩
      · rw [card_star_contractVertexOnto_notMem S huv huF hvF hFcard]; exact hS F hFcard

end Operations

end SimplicialMulticomplex

