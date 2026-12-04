module

public import PaperLib.Combinatorics.SimpleGraph.IdentifyingCode.DistanceCode
public import PaperLib.Combinatorics.StructuralDecomposition.Twin

import PaperLib.Combinatorics.SetFamily.BondyInducedSubsets
import Mathlib.Tactic.FinCases

/-!
# Locating-Dominating Codes, Open Locating-Dominating Codes, and Parameter Comparisons

Reusable foundations for locating-dominating (LD) codes, open locating-dominating (OLD) codes,
open-twin-free (false-twin-free) simple graphs, Seo--Slater existence, Bondy vertex deletion, and
the sharp linear comparison inequalities between $\gamma^{\mathrm{LD}}(G)$,
$\gamma^{\mathrm{ID}}(G) = \gamma_1^{\mathrm{ID}}(G)$, and $\gamma^{\mathrm{OLD}}(G)$ on
canonical Mathlib `SimpleGraph` carriers under standard Lean axioms:

1. **Locating-dominating codes (`SimpleGraph.IsLocatingDominatingCode`,
   `SimpleGraph.locatingDominatingNum`)**: dominating vertex sets separating all pairs of distinct
   vertices outside the code by their open-neighborhood traces, with `_def` / `@[simp, grind =]`
   `_iff` APIs, subset monotonicity, isomorphism invariance, optimal finite attainment, and the
   domination lower bound $\gamma(G) \le \gamma^{\mathrm{LD}}(G)$.
2. **Open locating-dominating codes and false-twin-freeness
   (`SimpleGraph.IsOpenLocatingDominatingCode`, `SimpleGraph.IsOpenTwinFree`,
   `SimpleGraph.openLocatingDominatingNum`)**: vertex subsets having nonempty, pairwise distinct
   open-neighborhood intersections across all vertices, the Seo--Slater (2010) existence
   characterization (isolate-free and open-twin-free), connected nontrivial sufficiency, and
   isomorphism invariance.
3. **Bondy vertex deletion and sharp parameter comparisons**: Bondy's induced-subsets deletion
   preserving open-twin-freeness on finite nontrivial graphs
   (`SimpleGraph.IsOpenTwinFree.exists_induce_compl_singleton`), and the sharp two-sided bounds
   $\gamma^{\mathrm{LD}}(G) \le \min(\gamma^{\mathrm{ID}}(G), \gamma^{\mathrm{OLD}}(G))$ and
   $\gamma^{\mathrm{ID}}(G), \gamma^{\mathrm{OLD}}(G) \le 2\,\gamma^{\mathrm{LD}}(G)$.
4. **Concrete finite witnesses**: exact evaluations on `pathGraph 2`, `pathGraph 4`, and
   `completeGraph V` (`Nontrivial V`), plus failure of open-twin-freeness on `pathGraph 3`.

## Main declarations

* `SimpleGraph.IsLocatingDominatingCode`, `SimpleGraph.locatingDominatingNum`,
  `SimpleGraph.dominationNumber_le_locatingDominatingNum`
* `SimpleGraph.IsOpenLocatingDominatingCode`, `SimpleGraph.IsOpenTwinFree`,
  `SimpleGraph.openLocatingDominatingNum`, `SimpleGraph.exists_isOpenLocatingDominatingCode_iff`,
  `SimpleGraph.exists_isOpenLocatingDominatingCode_of_connected_of_nontrivial`
* `SimpleGraph.IsOpenTwinFree.exists_induce_compl_singleton`,
  `SimpleGraph.locatingDominatingNum_le_ballIdentCodeNum_one`,
  `SimpleGraph.locatingDominatingNum_le_openLocatingDominatingNum`,
  `SimpleGraph.ballIdentCodeNum_one_le_two_mul_locatingDominatingNum`,
  `SimpleGraph.openLocatingDominatingNum_le_two_mul_locatingDominatingNum`
* `SimpleGraph.openLocatingDominatingNum_pathGraph_two`,
  `SimpleGraph.openLocatingDominatingNum_pathGraph_four`,
  `SimpleGraph.not_isOpenTwinFree_pathGraph_three`,
  `SimpleGraph.locatingDominatingNum_completeGraph`
-/

public section

namespace SimpleGraph

/-! ### 1. Locating-Dominating Codes -/

section LocatingDominating

variable {V W : Type*}

/-- A vertex subset `C : Set V` is a **locating-dominating code** (LD-code) of `G` if `C` is a
dominating set of `G` and distinct vertices outside `C` have distinct open-neighborhood
intersections `G.neighborSet u ∩ C`. -/
def IsLocatingDominatingCode (G : SimpleGraph V) (C : Set V) : Prop :=
  G.IsDominatingSet C ∧
    ∀ ⦃u v : V⦄, u ∉ C → v ∉ C → G.neighborSet u ∩ C = G.neighborSet v ∩ C → u = v

/-- Logical characterization of `SimpleGraph.IsLocatingDominatingCode`. -/
@[simp, grind =]
theorem isLocatingDominatingCode_iff (G : SimpleGraph V) (C : Set V) :
    G.IsLocatingDominatingCode C ↔
      G.IsDominatingSet C ∧
        ∀ ⦃u v : V⦄, u ∉ C → v ∉ C → G.neighborSet u ∩ C = G.neighborSet v ∩ C → u = v :=
  Iff.rfl

/-- Definitional expansion of `SimpleGraph.IsLocatingDominatingCode`. -/
theorem isLocatingDominatingCode_def (G : SimpleGraph V) (C : Set V) :
    G.IsLocatingDominatingCode C =
      (G.IsDominatingSet C ∧
        ∀ ⦃u v : V⦄, u ∉ C → v ∉ C → G.neighborSet u ∩ C = G.neighborSet v ∩ C → u = v) :=
  propext (isLocatingDominatingCode_iff G C)

/-- Every locating-dominating code of `G` is a dominating set of `G`. -/
theorem IsLocatingDominatingCode.isDominatingSet {G : SimpleGraph V} {C : Set V}
    (h : G.IsLocatingDominatingCode C) : G.IsDominatingSet C :=
  h.1

/-- On the complement `Cᶜ`, the open-neighborhood trace map `u ↦ G.neighborSet u ∩ C` is
injective for any locating-dominating code `C`. -/
theorem IsLocatingDominatingCode.injOn {G : SimpleGraph V} {C : Set V}
    (h : G.IsLocatingDominatingCode C) : Cᶜ.InjOn fun u ↦ G.neighborSet u ∩ C :=
  fun _ hu _ hv heq ↦ h.2 hu hv heq

/-- Any superset of a locating-dominating code is again a locating-dominating code. -/
theorem IsLocatingDominatingCode.mono {G : SimpleGraph V} {C D : Set V}
    (hC : G.IsLocatingDominatingCode C) (hCD : C ⊆ D) : G.IsLocatingDominatingCode D := by
  refine ⟨hC.isDominatingSet.mono hCD, fun u v hu hv heq ↦ ?_⟩
  apply hC.2 (fun h ↦ hu (hCD h)) (fun h ↦ hv (hCD h))
  have hDC : D ∩ C = C := Set.inter_eq_right.mpr hCD
  calc G.neighborSet u ∩ C = (G.neighborSet u ∩ D) ∩ C := by rw [Set.inter_assoc, hDC]
    _ = (G.neighborSet v ∩ D) ∩ C := by rw [heq]
    _ = G.neighborSet v ∩ C := by rw [Set.inter_assoc, hDC]

-- `@[simp]` omitted so `isLocatingDominatingCode_iff` stays in `simpNF`.
/-- The full vertex set `Set.univ` is always a locating-dominating code. -/
theorem isLocatingDominatingCode_univ (G : SimpleGraph V) :
    G.IsLocatingDominatingCode Set.univ :=
  ⟨G.isDominatingSet_univ, fun _ _ hu _ ↦ absurd (Set.mem_univ _) hu⟩

/-- Graph isomorphisms preserve and reflect locating-dominating codes. -/
theorem Iso.isLocatingDominatingCode_image_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (C : Set V) :
    H.IsLocatingDominatingCode (e '' C) ↔ G.IsLocatingDominatingCode C := by
  have hinter : ∀ v : V, H.neighborSet (e v) ∩ (e '' C) = e '' (G.neighborSet v ∩ C) :=
    fun v ↦ by rw [← e.image_neighborSet, Set.image_inter e.injective]
  rw [isLocatingDominatingCode_iff, isLocatingDominatingCode_iff, e.isDominatingSet_image_iff]
  refine and_congr_right fun _ ↦ ⟨fun hsep u v hu hv heq ↦ ?_, fun hsep w₁ w₂ hw₁ hw₂ heq ↦ ?_⟩
  · apply e.injective
    apply hsep
    · rintro ⟨x, hx, hxe⟩; exact hu (e.injective hxe ▸ hx)
    · rintro ⟨x, hx, hxe⟩; exact hv (e.injective hxe ▸ hx)
    · rw [hinter u, hinter v, heq]
  · obtain ⟨u, rfl⟩ := e.surjective w₁
    obtain ⟨v, rfl⟩ := e.surjective w₂
    apply congrArg e (hsep (fun hu ↦ hw₁ (Set.mem_image_of_mem e hu))
      (fun hv ↦ hw₂ (Set.mem_image_of_mem e hv)) ?_)
    rw [hinter u, hinter v] at heq
    exact (Set.image_eq_image e.injective).mp heq

/-- The **locating-dominating number** $\gamma^{\mathrm{LD}}(G)$ of a finite graph `G`: the
minimum cardinality of a locating-dominating code in `G`. -/
noncomputable def locatingDominatingNum [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {k | k ≤ Fintype.card V ∧ ∃ S : Finset V,
    G.IsLocatingDominatingCode (S : Set V) ∧ S.card = k}

/-- Definitional expansion of `SimpleGraph.locatingDominatingNum`. -/
theorem locatingDominatingNum_def [Fintype V] (G : SimpleGraph V) :
    G.locatingDominatingNum =
      sInf {k | ∃ S : Finset V, G.IsLocatingDominatingCode (S : Set V) ∧ S.card = k} := by
  rw [locatingDominatingNum]
  congr 1
  ext k
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨S, hS, hc⟩ ↦ ⟨hc ▸ S.card_le_univ, S, hS, hc⟩⟩

/-- Every finite graph admits a locating-dominating finset of cardinality
`G.locatingDominatingNum`. -/
theorem exists_isLocatingDominatingCode_card_eq_locatingDominatingNum [Fintype V]
    (G : SimpleGraph V) :
    ∃ S : Finset V, G.IsLocatingDominatingCode (S : Set V) ∧
      S.card = G.locatingDominatingNum := by
  rw [locatingDominatingNum_def]
  have huniv : G.IsLocatingDominatingCode ((Finset.univ : Finset V) : Set V) := by
    rw [Finset.coe_univ]
    exact G.isLocatingDominatingCode_univ
  exact Nat.sInf_mem
    (s := {k | ∃ S : Finset V, G.IsLocatingDominatingCode (S : Set V) ∧ S.card = k})
    ⟨Fintype.card V, Finset.univ, huniv, Finset.card_univ⟩

/-- Any locating-dominating finset `S` yields `G.locatingDominatingNum ≤ S.card`. -/
theorem locatingDominatingNum_le_of_isLocatingDominatingCode [Fintype V] {G : SimpleGraph V}
    {S : Finset V} (hS : G.IsLocatingDominatingCode (S : Set V)) :
    G.locatingDominatingNum ≤ S.card := by
  rw [locatingDominatingNum_def]
  exact Nat.sInf_le ⟨S, hS, rfl⟩

/-- The locating-dominating number is always at most `Fintype.card V`. -/
theorem locatingDominatingNum_le_card [Fintype V] (G : SimpleGraph V) :
    G.locatingDominatingNum ≤ Fintype.card V := by
  have huniv : G.IsLocatingDominatingCode ((Finset.univ : Finset V) : Set V) := by
    rw [Finset.coe_univ]
    exact G.isLocatingDominatingCode_univ
  exact (G.locatingDominatingNum_le_of_isLocatingDominatingCode huniv).trans_eq Finset.card_univ

/-- The domination number never exceeds the locating-dominating number:
$\gamma(G) \le \gamma^{\mathrm{LD}}(G)$. -/
theorem dominationNumber_le_locatingDominatingNum [Fintype V] (G : SimpleGraph V) :
    G.dominationNumber ≤ G.locatingDominatingNum := by
  obtain ⟨S, hS, hcard⟩ := G.exists_isLocatingDominatingCode_card_eq_locatingDominatingNum
  exact (G.dominationNumber_le_of_isDominatingSet hS.isDominatingSet).trans_eq hcard

/-- Every finite graph on a nonempty vertex type has `1 ≤ G.locatingDominatingNum`. -/
theorem one_le_locatingDominatingNum_of_nonempty [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ G.locatingDominatingNum :=
  G.one_le_dominationNumber_of_nonempty.trans G.dominationNumber_le_locatingDominatingNum

/-- Graph isomorphisms preserve the locating-dominating number. -/
theorem Iso.locatingDominatingNum_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    G.locatingDominatingNum = H.locatingDominatingNum := by
  rw [locatingDominatingNum_def, locatingDominatingNum_def]
  refine congrArg sInf (Set.ext fun k ↦ ⟨?_, ?_⟩)
  · rintro ⟨S, hS, rfl⟩
    refine ⟨S.map e.toEquiv.toEmbedding, ?_, Finset.card_map _⟩
    simpa [Finset.coe_map] using (e.isLocatingDominatingCode_image_iff (S : Set V)).mpr hS
  · rintro ⟨T, hT, rfl⟩
    refine ⟨T.map e.symm.toEquiv.toEmbedding, ?_, Finset.card_map _⟩
    simpa [Finset.coe_map] using (e.symm.isLocatingDominatingCode_image_iff (T : Set W)).mpr hT

end LocatingDominating

/-! ### 2. Open Locating-Dominating Codes and False-Twin-Freeness -/

section OpenLocatingDominating

variable {V W : Type*}

/-- A vertex subset `C : Set V` is an **open locating-dominating code** (OLD-code) of `G` if
every vertex `v` has a nonempty intersection `G.neighborSet v ∩ C` and the map
`v ↦ G.neighborSet v ∩ C` is injective on `V`. -/
def IsOpenLocatingDominatingCode (G : SimpleGraph V) (C : Set V) : Prop :=
  (∀ v : V, (G.neighborSet v ∩ C).Nonempty) ∧ Function.Injective fun v : V ↦ G.neighborSet v ∩ C

/-- Logical characterization of `SimpleGraph.IsOpenLocatingDominatingCode`. -/
@[simp, grind =]
theorem isOpenLocatingDominatingCode_iff (G : SimpleGraph V) (C : Set V) :
    G.IsOpenLocatingDominatingCode C ↔
      (∀ v : V, (G.neighborSet v ∩ C).Nonempty) ∧
        Function.Injective fun v : V ↦ G.neighborSet v ∩ C :=
  Iff.rfl

/-- Definitional expansion of `SimpleGraph.IsOpenLocatingDominatingCode`. -/
theorem isOpenLocatingDominatingCode_def (G : SimpleGraph V) (C : Set V) :
    G.IsOpenLocatingDominatingCode C =
      ((∀ v : V, (G.neighborSet v ∩ C).Nonempty) ∧
        Function.Injective fun v : V ↦ G.neighborSet v ∩ C) :=
  propext (isOpenLocatingDominatingCode_iff G C)

/-- Every vertex has a neighbor in any open locating-dominating code. -/
theorem IsOpenLocatingDominatingCode.nonempty_inter {G : SimpleGraph V} {C : Set V}
    (h : G.IsOpenLocatingDominatingCode C) (v : V) : (G.neighborSet v ∩ C).Nonempty :=
  h.1 v

/-- The open-neighborhood trace map `v ↦ G.neighborSet v ∩ C` is injective for any open
locating-dominating code `C`. -/
theorem IsOpenLocatingDominatingCode.injective {G : SimpleGraph V} {C : Set V}
    (h : G.IsOpenLocatingDominatingCode C) :
    Function.Injective fun v : V ↦ G.neighborSet v ∩ C :=
  h.2

/-- Every open locating-dominating code of `G` is a locating-dominating code of `G`. -/
theorem IsOpenLocatingDominatingCode.isLocatingDominatingCode {G : SimpleGraph V} {C : Set V}
    (h : G.IsOpenLocatingDominatingCode C) : G.IsLocatingDominatingCode C := by
  refine ⟨fun u _ ↦ ?_, fun u v _ _ heq ↦ h.injective heq⟩
  obtain ⟨w, hwN, hwC⟩ := h.nonempty_inter u
  exact ⟨w, hwC, hwN⟩

/-- Every open locating-dominating code of `G` is a dominating set of `G`. -/
theorem IsOpenLocatingDominatingCode.isDominatingSet {G : SimpleGraph V} {C : Set V}
    (h : G.IsOpenLocatingDominatingCode C) : G.IsDominatingSet C :=
  h.isLocatingDominatingCode.isDominatingSet

/-- Any superset of an open locating-dominating code is again an open locating-dominating
code. -/
theorem IsOpenLocatingDominatingCode.mono {G : SimpleGraph V} {C D : Set V}
    (hC : G.IsOpenLocatingDominatingCode C) (hCD : C ⊆ D) :
    G.IsOpenLocatingDominatingCode D := by
  refine ⟨fun v ↦ (hC.nonempty_inter v).mono (Set.inter_subset_inter_right _ hCD), ?_⟩
  intro u v heq
  dsimp only at heq
  apply hC.injective
  dsimp only
  have hDC : D ∩ C = C := Set.inter_eq_right.mpr hCD
  calc G.neighborSet u ∩ C = (G.neighborSet u ∩ D) ∩ C := by rw [Set.inter_assoc, hDC]
    _ = (G.neighborSet v ∩ D) ∩ C := by rw [heq]
    _ = G.neighborSet v ∩ C := by rw [Set.inter_assoc, hDC]

/-- Graph isomorphisms preserve and reflect open locating-dominating codes. -/
theorem Iso.isOpenLocatingDominatingCode_image_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (C : Set V) :
    H.IsOpenLocatingDominatingCode (e '' C) ↔ G.IsOpenLocatingDominatingCode C := by
  have hinter : ∀ v : V, H.neighborSet (e v) ∩ (e '' C) = e '' (G.neighborSet v ∩ C) :=
    fun v ↦ by rw [← e.image_neighborSet, Set.image_inter e.injective]
  rw [isOpenLocatingDominatingCode_iff, isOpenLocatingDominatingCode_iff]
  refine ⟨fun ⟨hdom, hinj⟩ ↦ ⟨fun v ↦ ?_, fun u v heq ↦ ?_⟩,
    fun ⟨hdom, hinj⟩ ↦ ⟨fun w ↦ ?_, fun w₁ w₂ heq ↦ ?_⟩⟩
  · obtain ⟨w, hw⟩ := hdom (e v)
    rw [hinter v] at hw
    obtain ⟨u, hu, _⟩ := hw
    exact ⟨u, hu⟩
  · dsimp only at heq
    apply e.injective
    apply hinj
    dsimp only
    rw [hinter u, hinter v, heq]
  · obtain ⟨v, rfl⟩ := e.surjective w
    rw [hinter v]
    exact (hdom v).image e
  · obtain ⟨u, rfl⟩ := e.surjective w₁
    obtain ⟨v, rfl⟩ := e.surjective w₂
    dsimp only at heq
    rw [hinter u, hinter v] at heq
    exact congrArg e (hinj ((Set.image_eq_image e.injective).mp heq))

/-- A simple graph `G` is **open-twin-free** (false-twin-free) if distinct vertices have distinct
open neighborhoods, i.e., `G.neighborSet` is injective. -/
def IsOpenTwinFree (G : SimpleGraph V) : Prop :=
  Function.Injective G.neighborSet

/-- Logical characterization of `SimpleGraph.IsOpenTwinFree`. -/
@[simp, grind =]
theorem isOpenTwinFree_iff (G : SimpleGraph V) :
    G.IsOpenTwinFree ↔ Function.Injective G.neighborSet :=
  Iff.rfl

/-- Definitional expansion of `SimpleGraph.IsOpenTwinFree`. -/
theorem isOpenTwinFree_def (G : SimpleGraph V) :
    G.IsOpenTwinFree = Function.Injective G.neighborSet :=
  propext (isOpenTwinFree_iff G)

/-- A simple graph is open-twin-free if and only if it contains no pair of false twins. -/
theorem isOpenTwinFree_iff_not_isFalseTwin (G : SimpleGraph V) :
    G.IsOpenTwinFree ↔ ∀ u v : V, ¬ G.IsFalseTwin u v := by
  simp only [isOpenTwinFree_iff, isFalseTwin_iff_neighborSet_eq, Function.Injective]
  refine ⟨fun h u v ⟨hne, hN⟩ ↦ hne (h hN), fun h u v hN ↦ ?_⟩
  by_contra hne
  exact h u v ⟨hne, hN⟩

/-- Graph isomorphisms preserve and reflect open-twin-freeness. -/
theorem Iso.isOpenTwinFree_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsOpenTwinFree ↔ H.IsOpenTwinFree := by
  rw [SimpleGraph.isOpenTwinFree_iff, SimpleGraph.isOpenTwinFree_iff]
  refine ⟨fun hG w₁ w₂ hw ↦ ?_, fun hH u v huv ↦ ?_⟩
  · obtain ⟨u, rfl⟩ := e.surjective w₁
    obtain ⟨v, rfl⟩ := e.surjective w₂
    rw [← e.image_neighborSet, ← e.image_neighborSet] at hw
    exact congrArg e (hG ((Set.image_eq_image e.injective).mp hw))
  · apply e.injective
    apply hH
    rw [← e.image_neighborSet, ← e.image_neighborSet, huv]

/-- The full vertex set `Set.univ` is an open locating-dominating code of `G` if and only if `G`
has no isolated vertices and is open-twin-free. -/
theorem isOpenLocatingDominatingCode_univ_iff (G : SimpleGraph V) :
    G.IsOpenLocatingDominatingCode Set.univ ↔ (∀ v : V, ¬ G.IsIsolated v) ∧ G.IsOpenTwinFree := by
  simp only [isOpenLocatingDominatingCode_iff, isOpenTwinFree_iff, Set.inter_univ,
    neighborSet_nonempty]

/-- **Seo--Slater characterization (2010)**: a simple graph `G` admits an open
locating-dominating code if and only if `G` has no isolated vertices and is open-twin-free. -/
theorem exists_isOpenLocatingDominatingCode_iff (G : SimpleGraph V) :
    (∃ C : Set V, G.IsOpenLocatingDominatingCode C) ↔
      (∀ v : V, ¬ G.IsIsolated v) ∧ G.IsOpenTwinFree := by
  refine ⟨fun ⟨C, hC⟩ ↦ ?_, fun h ↦ ⟨Set.univ, (G.isOpenLocatingDominatingCode_univ_iff).mpr h⟩⟩
  exact (G.isOpenLocatingDominatingCode_univ_iff).mp (hC.mono (Set.subset_univ C))

/-- Every connected open-twin-free graph on at least two vertices (`[Nontrivial V]`) admits an
open locating-dominating code. Note that `[Nontrivial V]` is essential because the single-vertex
graph `K₁` is connected and open-twin-free yet has an isolated vertex. -/
theorem exists_isOpenLocatingDominatingCode_of_connected_of_nontrivial {G : SimpleGraph V}
    [Nontrivial V] (hconn : G.Connected) (hfree : G.IsOpenTwinFree) :
    ∃ C : Set V, G.IsOpenLocatingDominatingCode C := by
  refine (G.exists_isOpenLocatingDominatingCode_iff).mpr ⟨fun v hiso ↦ ?_, hfree⟩
  obtain ⟨w, hvw⟩ := exists_ne v
  obtain ⟨p⟩ := hconn v w
  cases p with
  | nil => exact absurd rfl hvw
  | @cons _ u _ hadj _ => exact hiso u hadj

/-- The **open locating-dominating number** $\gamma^{\mathrm{OLD}}(G)$ of a finite graph `G`:
the minimum cardinality of an open locating-dominating code in `G` (defaulting to `0` when no
such code exists). -/
noncomputable def openLocatingDominatingNum [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {k | k ≤ Fintype.card V ∧ ∃ S : Finset V,
    G.IsOpenLocatingDominatingCode (S : Set V) ∧ S.card = k}

/-- Definitional expansion of `SimpleGraph.openLocatingDominatingNum`. -/
theorem openLocatingDominatingNum_def [Fintype V] (G : SimpleGraph V) :
    G.openLocatingDominatingNum =
      sInf {k | ∃ S : Finset V, G.IsOpenLocatingDominatingCode (S : Set V) ∧ S.card = k} := by
  rw [openLocatingDominatingNum]
  congr 1
  ext k
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨S, hS, hc⟩ ↦ ⟨hc ▸ S.card_le_univ, S, hS, hc⟩⟩

/-- When `G` admits an open locating-dominating code, some finite code attains cardinality
`G.openLocatingDominatingNum`. -/
theorem exists_isOpenLocatingDominatingCode_card_eq_openLocatingDominatingNum [Fintype V]
    {G : SimpleGraph V} (hex : ∃ C : Set V, G.IsOpenLocatingDominatingCode C) :
    ∃ S : Finset V, G.IsOpenLocatingDominatingCode (S : Set V) ∧
      S.card = G.openLocatingDominatingNum := by
  rw [openLocatingDominatingNum_def]
  have huniv : G.IsOpenLocatingDominatingCode ((Finset.univ : Finset V) : Set V) := by
    rw [Finset.coe_univ, isOpenLocatingDominatingCode_univ_iff]
    exact (G.exists_isOpenLocatingDominatingCode_iff).mp hex
  exact Nat.sInf_mem
    (s := {k | ∃ S : Finset V, G.IsOpenLocatingDominatingCode (S : Set V) ∧ S.card = k})
    ⟨Fintype.card V, Finset.univ, huniv, Finset.card_univ⟩

/-- Any open locating-dominating finset `S` yields `G.openLocatingDominatingNum ≤ S.card`. -/
theorem openLocatingDominatingNum_le_of_isOpenLocatingDominatingCode [Fintype V]
    {G : SimpleGraph V} {S : Finset V} (hS : G.IsOpenLocatingDominatingCode (S : Set V)) :
    G.openLocatingDominatingNum ≤ S.card := by
  rw [openLocatingDominatingNum_def]
  exact Nat.sInf_le ⟨S, hS, rfl⟩

/-- When no open locating-dominating code exists, `G.openLocatingDominatingNum = 0`. -/
theorem openLocatingDominatingNum_eq_zero_of_not_exists [Fintype V] {G : SimpleGraph V}
    (h : ¬ ∃ C : Set V, G.IsOpenLocatingDominatingCode C) : G.openLocatingDominatingNum = 0 := by
  rw [openLocatingDominatingNum_def]
  have hempty :
      {k | ∃ S : Finset V, G.IsOpenLocatingDominatingCode (S : Set V) ∧ S.card = k} = ∅ := by
    ext k
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨S, hS, -⟩
    exact h ⟨(S : Set V), hS⟩
  rw [hempty, Nat.sInf_empty]

/-- The open locating-dominating number is always at most `Fintype.card V`. -/
theorem openLocatingDominatingNum_le_card [Fintype V] (G : SimpleGraph V) :
    G.openLocatingDominatingNum ≤ Fintype.card V := by
  by_cases hex : ∃ C : Set V, G.IsOpenLocatingDominatingCode C
  · have huniv : G.IsOpenLocatingDominatingCode ((Finset.univ : Finset V) : Set V) := by
      rw [Finset.coe_univ, isOpenLocatingDominatingCode_univ_iff]
      exact (G.exists_isOpenLocatingDominatingCode_iff).mp hex
    exact (G.openLocatingDominatingNum_le_of_isOpenLocatingDominatingCode huniv).trans_eq
      Finset.card_univ
  · rw [openLocatingDominatingNum_eq_zero_of_not_exists hex]
    exact Nat.zero_le _

/-- Graph isomorphisms preserve the open locating-dominating number. -/
theorem Iso.openLocatingDominatingNum_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    G.openLocatingDominatingNum = H.openLocatingDominatingNum := by
  rw [openLocatingDominatingNum_def, openLocatingDominatingNum_def]
  refine congrArg sInf (Set.ext fun k ↦ ⟨?_, ?_⟩)
  · rintro ⟨S, hS, rfl⟩
    refine ⟨S.map e.toEquiv.toEmbedding, ?_, Finset.card_map _⟩
    simpa [Finset.coe_map] using (e.isOpenLocatingDominatingCode_image_iff (S : Set V)).mpr hS
  · rintro ⟨T, hT, rfl⟩
    refine ⟨T.map e.symm.toEquiv.toEmbedding, ?_, Finset.card_map _⟩
    simpa [Finset.coe_map] using
      (e.symm.isOpenLocatingDominatingCode_image_iff (T : Set W)).mpr hT

end OpenLocatingDominating

/-! ### 3. Bondy Vertex Deletion and Parameter Comparisons -/

section BondyAndComparisons

variable {V : Type*}

/-- **Bondy vertex deletion for open-twin-free graphs**: every finite nontrivial open-twin-free
graph contains a vertex `x` whose deletion `G.induce {x}ᶜ` remains open-twin-free. -/
theorem IsOpenTwinFree.exists_induce_compl_singleton [Finite V] [Nontrivial V]
    {G : SimpleGraph V} (hfree : G.IsOpenTwinFree) :
    ∃ x : V, (G.induce ({x}ᶜ : Set V)).IsOpenTwinFree := by
  classical
  have := Fintype.ofFinite V
  have hinj : Function.Injective (fun v : V ↦ G.neighborFinset v) := by
    intro u v huv
    apply hfree
    ext w
    simpa only [mem_neighborSet, ← mem_neighborFinset] using Finset.ext_iff.mp huv w
  obtain ⟨x, hxinj⟩ := Finset.exists_inj_erase_of_card_le hinj le_rfl
  refine ⟨x, fun u v huv ↦ Subtype.ext (hxinj ?_)⟩
  dsimp only
  ext w
  by_cases hwx : w = x
  · subst hwx
    simp
  · have hmem := Set.ext_iff.mp huv ⟨w, hwx⟩
    simpa [Finset.mem_erase, hwx] using hmem

/-- Every `1`-identifying code is a locating-dominating code, so
$\gamma^{\mathrm{LD}}(G) \le \gamma^{\mathrm{ID}}(G)$ whenever `G` is closed-twin-free. -/
theorem locatingDominatingNum_le_ballIdentCodeNum_one [Fintype V] {G : SimpleGraph V}
    (htf : G.IsClosedTwinFree) : G.locatingDominatingNum ≤ G.ballIdentCodeNum 1 := by
  have hid := (G.isBallIdentifiable_one_iff_isClosedTwinFree).mpr htf
  obtain ⟨S, hS, hcard⟩ := G.exists_isBallIdentifyingCode_card_eq_ballIdentCodeNum hid
  have hS_one := (G.isBallIdentifyingCode_one_iff (S : Set V)).mp hS
  have hLD : G.IsLocatingDominatingCode (S : Set V) := by
    refine ⟨hS_one.1, fun u v hu hv heq ↦ ?_⟩
    by_contra hne
    apply hS_one.2 u v hne
    ext w
    simp only [Set.mem_inter_iff, mem_closedNeighborSet]
    constructor
    · rintro ⟨rfl | hadj, hw⟩
      · exact absurd hw hu
      · have hwv : w ∈ G.neighborSet v ∩ (S : Set V) := heq ▸ ⟨hadj, hw⟩
        exact ⟨Or.inr hwv.1, hwv.2⟩
    · rintro ⟨rfl | hadj, hw⟩
      · exact absurd hw hv
      · have hwu : w ∈ G.neighborSet u ∩ (S : Set V) := heq.symm ▸ ⟨hadj, hw⟩
        exact ⟨Or.inr hwu.1, hwu.2⟩
  exact (G.locatingDominatingNum_le_of_isLocatingDominatingCode hLD).trans_eq hcard

/-- Every open locating-dominating code is a locating-dominating code, so
$\gamma^{\mathrm{LD}}(G) \le \gamma^{\mathrm{OLD}}(G)$ whenever an OLD-code exists. -/
theorem locatingDominatingNum_le_openLocatingDominatingNum [Fintype V] {G : SimpleGraph V}
    (hex : ∃ C : Set V, G.IsOpenLocatingDominatingCode C) :
    G.locatingDominatingNum ≤ G.openLocatingDominatingNum := by
  obtain ⟨S, hS, hcard⟩ :=
    G.exists_isOpenLocatingDominatingCode_card_eq_openLocatingDominatingNum hex
  exact (G.locatingDominatingNum_le_of_isLocatingDominatingCode
    hS.isLocatingDominatingCode).trans_eq hcard

private lemma sum_card_filter_inter_le [Fintype V] [DecidableEq V]
    (sig : V → Finset V) (C : Finset V) :
    ∑ A ∈ (Finset.univ : Finset V).image sig,
      (Finset.univ.filter (fun v ↦ sig v = A) ∩ C).card ≤ C.card := by
  let 𝔈 := (Finset.univ : Finset V).image sig
  let E : Finset V → Finset V := fun A ↦ Finset.univ.filter fun v ↦ sig v = A
  have hdisj : (𝔈 : Set (Finset V)).Pairwise fun A₁ A₂ ↦ Disjoint (E A₁ ∩ C) (E A₂ ∩ C) := by
    intro A₁ _ A₂ _ hne
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    have h₁ : sig v = A₁ := (Finset.mem_filter.mp (Finset.mem_inter.mp hv₁).1).2
    have h₂ : sig v = A₂ := (Finset.mem_filter.mp (Finset.mem_inter.mp hv₂).1).2
    exact hne (h₁.symm.trans h₂)
  rw [← Finset.card_biUnion hdisj]
  exact Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.inter_subset_right)

private lemma inter_eq_of_inter_eq_of_inter_sdiff_eq {α : Type*} [DecidableEq α]
    {B₁ B₂ C S : Finset α} (hC : B₁ ∩ C = B₂ ∩ C) (hT : B₁ ∩ (S \ C) = B₂ ∩ (S \ C)) :
    B₁ ∩ S = B₂ ∩ S := by
  ext x
  simp only [Finset.mem_inter]
  by_cases hxC : x ∈ C
  · have hmem := Finset.ext_iff.mp hC x
    simp only [Finset.mem_inter, hxC, and_true] at hmem
    exact ⟨fun ⟨h₁, hS⟩ ↦ ⟨hmem.mp h₁, hS⟩, fun ⟨h₂, hS⟩ ↦ ⟨hmem.mpr h₂, hS⟩⟩
  · have hmem := Finset.ext_iff.mp hT x
    simp only [Finset.mem_inter, Finset.mem_sdiff, hxC, not_false_eq_true, and_true] at hmem
    exact ⟨fun ⟨h₁, hS⟩ ↦ ⟨(hmem.mp ⟨h₁, hS⟩).1, hS⟩,
      fun ⟨h₂, hS⟩ ↦ ⟨(hmem.mpr ⟨h₂, hS⟩).1, hS⟩⟩

private lemma exists_sdiff_inj_of_card_le_add_one [Finite V] [DecidableEq V]
    {E C : Finset V} {f : V → Finset V} (hf : Function.Injective f) (hE : E.Nonempty)
    (hdiff : (E \ C).card ≤ 1) (hsig : ∀ u ∈ E, ∀ v ∈ E, f u ∩ C = f v ∩ C) :
    ∃ T : Finset V, T.card ≤ (E ∩ C).card ∧
      ∀ u ∈ E, ∀ v ∈ E, f u ∩ T = f v ∩ T → u = v := by
  have := Fintype.ofFinite V
  let ℱ : Finset (Finset V) := E.image f
  have hℱ_sub : ∀ B ∈ ℱ, B ⊆ Finset.univ := fun _ _ ↦ Finset.subset_univ _
  obtain ⟨S, -, hScard, hSinj⟩ := Finset.exists_subset_injOn_inter_card_lt hℱ_sub (hE.image f)
  have hℱ_le : ℱ.card ≤ (E ∩ C).card + 1 := by
    calc ℱ.card ≤ E.card := Finset.card_image_le
      _ = (E ∩ C).card + (E \ C).card := (Finset.card_inter_add_card_sdiff E C).symm
      _ ≤ (E ∩ C).card + 1 := Nat.add_le_add_left hdiff _
  have hSle : S.card ≤ (E ∩ C).card := by omega
  refine ⟨S \ C, (Finset.card_le_card Finset.sdiff_subset).trans hSle, fun u hu v hv hT ↦ ?_⟩
  have hS_eq := inter_eq_of_inter_eq_of_inter_sdiff_eq (hsig u hu v hv) hT
  exact hf (hSinj (Finset.mem_image_of_mem f hu) (Finset.mem_image_of_mem f hv) hS_eq)

/-- **Upper bound on the radius-`1` identifying code number**: whenever `G` is closed-twin-free,
$\gamma^{\mathrm{ID}}(G) \le 2\,\gamma^{\mathrm{LD}}(G)$. -/
theorem ballIdentCodeNum_one_le_two_mul_locatingDominatingNum [Fintype V] {G : SimpleGraph V}
    (htf : G.IsClosedTwinFree) : G.ballIdentCodeNum 1 ≤ 2 * G.locatingDominatingNum := by
  classical
  obtain ⟨C, hC, hCcard⟩ := G.exists_isLocatingDominatingCode_card_eq_locatingDominatingNum
  let sig : V → Finset V := fun v ↦ G.closedNeighborFinset v ∩ C
  let 𝔈 : Finset (Finset V) := Finset.univ.image sig
  let E : Finset V → Finset V := fun A ↦ Finset.univ.filter fun v ↦ sig v = A
  have hfinj : Function.Injective (fun v : V ↦ G.closedNeighborFinset v) := fun u v huv ↦ by
    apply htf
    ext w
    simpa only [mem_closedNeighborSet, ← mem_closedNeighborFinset] using Finset.ext_iff.mp huv w
  have hpiece : ∀ A : Finset V, ∃ T : Finset V,
      A ∈ 𝔈 → T.card ≤ (E A ∩ C).card ∧
        ∀ u ∈ E A, ∀ v ∈ E A,
          G.closedNeighborFinset u ∩ T = G.closedNeighborFinset v ∩ T → u = v := by
    intro A
    by_cases hA : A ∈ 𝔈
    · obtain ⟨v₀, -, hv₀⟩ := Finset.mem_image.mp hA
      have hE_ne : (E A).Nonempty := ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₀⟩⟩
      have hdiff_le : (E A \ C).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun u hu v hv ↦ ?_
        obtain ⟨huE, huC⟩ := Finset.mem_sdiff.mp hu
        obtain ⟨hvE, hvC⟩ := Finset.mem_sdiff.mp hv
        apply hC.2 (Finset.mem_coe.not.mpr huC) (Finset.mem_coe.not.mpr hvC)
        ext w
        have hmem := Finset.ext_iff.mp
          ((Finset.mem_filter.mp huE).2.trans (Finset.mem_filter.mp hvE).2.symm) w
        simp only [sig, Finset.mem_inter, mem_closedNeighborFinset] at hmem
        simp only [Set.mem_inter_iff, mem_neighborSet, Finset.mem_coe]
        exact ⟨fun ⟨huw, hwC⟩ ↦ ⟨(hmem.mp ⟨Or.inr huw, hwC⟩).1.resolve_left
          (fun hwv ↦ hvC (hwv ▸ hwC)), hwC⟩,
          fun ⟨hvw, hwC⟩ ↦ ⟨(hmem.mpr ⟨Or.inr hvw, hwC⟩).1.resolve_left
            (fun hwu ↦ huC (hwu ▸ hwC)), hwC⟩⟩
      obtain ⟨T, hTc, hTs⟩ := exists_sdiff_inj_of_card_le_add_one hfinj hE_ne hdiff_le
        fun u hu v hv ↦ (Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm
      exact ⟨T, fun _ ↦ ⟨hTc, hTs⟩⟩
    · exact ⟨∅, fun h ↦ absurd h hA⟩
  choose T hT using hpiece
  let D : Finset V := C ∪ 𝔈.biUnion T
  have hCD : C ⊆ D := Finset.subset_union_left
  have hD_code : G.IsBallIdentifyingCode 1 (D : Set V) := by
    rw [isBallIdentifyingCode_one_iff]
    refine ⟨hC.isDominatingSet.mono (Finset.coe_subset.mpr hCD), ?_⟩
    intro u v hne heq
    apply hne
    have hD_fin : G.closedNeighborFinset u ∩ D = G.closedNeighborFinset v ∩ D := by
      rw [← Finset.coe_inj]
      simpa only [Finset.coe_inter, coe_closedNeighborFinset] using heq
    have hC_eq : sig u = sig v := by
      have hcongr := congrArg (· ∩ C) hD_fin
      simpa only [sig, Finset.inter_assoc, Finset.inter_eq_right.mpr hCD] using hcongr
    let A := sig u
    have hA : A ∈ 𝔈 := Finset.mem_image_of_mem sig (Finset.mem_univ u)
    have huE : u ∈ E A := Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩
    have hvE : v ∈ E A := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hC_eq.symm⟩
    have hTA_sub : T A ⊆ D :=
      (Finset.subset_biUnion_of_mem T hA).trans Finset.subset_union_right
    have hT_eq : G.closedNeighborFinset u ∩ T A = G.closedNeighborFinset v ∩ T A := by
      have hcongr := congrArg (· ∩ T A) hD_fin
      simpa only [Finset.inter_assoc, Finset.inter_eq_right.mpr hTA_sub] using hcongr
    exact (hT A hA).2 u huE v hvE hT_eq
  have hD_card : D.card ≤ 2 * C.card := by
    calc D.card ≤ C.card + (𝔈.biUnion T).card := Finset.card_union_le C _
      _ ≤ C.card + ∑ A ∈ 𝔈, (T A).card := Nat.add_le_add_left Finset.card_biUnion_le _
      _ ≤ C.card + ∑ A ∈ 𝔈, (E A ∩ C).card :=
          Nat.add_le_add_left (Finset.sum_le_sum fun A hA ↦ (hT A hA).1) _
      _ ≤ C.card + C.card := Nat.add_le_add_left (sum_card_filter_inter_le sig C) _
      _ = 2 * C.card := (two_mul C.card).symm
  exact (G.ballIdentCodeNum_le_of_isBallIdentifyingCode hD_code).trans
    (hD_card.trans_eq (by rw [hCcard]))

/-- **Upper bound on the open locating-dominating number**: whenever `G` admits an open
locating-dominating code, $\gamma^{\mathrm{OLD}}(G) \le 2\,\gamma^{\mathrm{LD}}(G)$. -/
theorem openLocatingDominatingNum_le_two_mul_locatingDominatingNum [Fintype V]
    {G : SimpleGraph V} (hex : ∃ C : Set V, G.IsOpenLocatingDominatingCode C) :
    G.openLocatingDominatingNum ≤ 2 * G.locatingDominatingNum := by
  classical
  obtain ⟨hnoiso, hfree⟩ := (G.exists_isOpenLocatingDominatingCode_iff).mp hex
  obtain ⟨C, hC, hCcard⟩ := G.exists_isLocatingDominatingCode_card_eq_locatingDominatingNum
  let sig : V → Finset V := fun v ↦ G.neighborFinset v ∩ C
  let 𝔈 : Finset (Finset V) := Finset.univ.image sig
  let E : Finset V → Finset V := fun A ↦ Finset.univ.filter fun v ↦ sig v = A
  have hfinj : Function.Injective (fun v : V ↦ G.neighborFinset v) := fun u v huv ↦ by
    apply hfree
    ext w
    simpa only [mem_neighborSet, ← mem_neighborFinset] using Finset.ext_iff.mp huv w
  have hpiece : ∀ A : Finset V, ∃ T : Finset V,
      A ∈ 𝔈 → T.card ≤ (E A ∩ C).card ∧
        (A = ∅ → ∀ v ∈ E A, (G.neighborFinset v ∩ T).Nonempty) ∧
        (∀ u ∈ E A, ∀ v ∈ E A, G.neighborFinset u ∩ T = G.neighborFinset v ∩ T → u = v) := by
    intro A
    by_cases hA : A ∈ 𝔈
    · obtain ⟨v₀, -, hv₀⟩ := Finset.mem_image.mp hA
      have hE_ne : (E A).Nonempty := ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₀⟩⟩
      by_cases hA0 : A = ∅
      · subst hA0
        have hEC : E ∅ ⊆ C := by
          intro v hv
          by_contra hvC
          obtain ⟨w, hwC, hvw⟩ := hC.isDominatingSet v (Finset.mem_coe.not.mpr hvC)
          have hmem : w ∈ sig v :=
            Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v w).mpr hvw, Finset.mem_coe.mp hwC⟩
          rw [(Finset.mem_filter.mp hv).2] at hmem
          exact Finset.notMem_empty w hmem
        have hEC_eq : E ∅ ∩ C = E ∅ := Finset.inter_eq_left.mpr hEC
        let ℱ : Finset (Finset V) := insert ∅ ((E ∅).image fun v ↦ G.neighborFinset v)
        have hℱ_sub : ∀ B ∈ ℱ, B ⊆ Finset.univ := fun _ _ ↦ Finset.subset_univ _
        obtain ⟨S, -, hScard, hSinj⟩ :=
          Finset.exists_subset_injOn_inter_card_lt hℱ_sub (Finset.insert_nonempty _ _)
        have hℱ_le : ℱ.card ≤ (E ∅ ∩ C).card + 1 := by
          calc ℱ.card ≤ ((E ∅).image fun v ↦ G.neighborFinset v).card + 1 :=
                Finset.card_insert_le _ _
            _ ≤ (E ∅).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
            _ = (E ∅ ∩ C).card + 1 := by rw [hEC_eq]
        have hSle : S.card ≤ (E ∅ ∩ C).card := by omega
        refine ⟨S \ C, fun _ ↦ ⟨(Finset.card_le_card Finset.sdiff_subset).trans hSle, ?_, ?_⟩⟩
        · intro _ v hv
          have hvN_ne : (G.neighborFinset v).Nonempty := by
            obtain ⟨w, hw⟩ := exists_adj_iff_not_isIsolated.mpr (hnoiso v)
            exact ⟨w, (G.mem_neighborFinset v w).mpr hw⟩
          have hS_ne : (G.neighborFinset v ∩ S).Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]
            intro hemp
            apply hvN_ne.ne_empty
            exact hSinj (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hv))
              (Finset.mem_insert_self _ _) (by simpa only [Finset.empty_inter] using hemp)
          obtain ⟨w, hw⟩ := hS_ne
          obtain ⟨hwN, hwS⟩ := Finset.mem_inter.mp hw
          have hwC : w ∉ C := by
            intro hwC
            have hmem : w ∈ sig v := Finset.mem_inter.mpr ⟨hwN, hwC⟩
            rw [(Finset.mem_filter.mp hv).2] at hmem
            exact Finset.notMem_empty w hmem
          exact ⟨w, Finset.mem_inter.mpr ⟨hwN, Finset.mem_sdiff.mpr ⟨hwS, hwC⟩⟩⟩
        · intro u hu v hv hT
          have hS_eq := inter_eq_of_inter_eq_of_inter_sdiff_eq
            ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm) hT
          exact hfinj (hSinj (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hu))
            (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hv)) hS_eq)
      · have hdiff_le : (E A \ C).card ≤ 1 := by
          refine Finset.card_le_one.mpr fun u hu v hv ↦ ?_
          obtain ⟨huE, huC⟩ := Finset.mem_sdiff.mp hu
          obtain ⟨hvE, hvC⟩ := Finset.mem_sdiff.mp hv
          apply hC.2 (Finset.mem_coe.not.mpr huC) (Finset.mem_coe.not.mpr hvC)
          ext w
          have hmem := Finset.ext_iff.mp
            ((Finset.mem_filter.mp huE).2.trans (Finset.mem_filter.mp hvE).2.symm) w
          simpa only [sig, Finset.mem_inter, mem_neighborFinset, Set.mem_inter_iff,
            mem_neighborSet, Finset.mem_coe] using hmem
        obtain ⟨T, hTc, hTs⟩ := exists_sdiff_inj_of_card_le_add_one hfinj hE_ne hdiff_le
          fun u hu v hv ↦ (Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm
        exact ⟨T, fun _ ↦ ⟨hTc, fun h ↦ absurd h hA0, hTs⟩⟩
    · exact ⟨∅, fun h ↦ absurd h hA⟩
  choose T hT using hpiece
  let D : Finset V := C ∪ 𝔈.biUnion T
  have hCD : C ⊆ D := Finset.subset_union_left
  have hD_code : G.IsOpenLocatingDominatingCode (D : Set V) := by
    rw [isOpenLocatingDominatingCode_iff]
    refine ⟨fun v ↦ ?_, fun u v heq ↦ ?_⟩
    · have hvA : sig v ∈ 𝔈 := Finset.mem_image_of_mem sig (Finset.mem_univ v)
      have hvE : v ∈ E (sig v) := Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩
      by_cases h0 : sig v = ∅
      · obtain ⟨w, hw⟩ := (hT (sig v) hvA).2.1 h0 v hvE
        obtain ⟨hwN, hwT⟩ := Finset.mem_inter.mp hw
        have hwD : w ∈ D := Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨sig v, hvA, hwT⟩)
        exact ⟨w, (G.mem_neighborFinset v w).mp hwN, Finset.mem_coe.mpr hwD⟩
      · obtain ⟨w, hw⟩ := Finset.nonempty_iff_ne_empty.mpr h0
        obtain ⟨hwN, hwC⟩ := Finset.mem_inter.mp hw
        exact ⟨w, (G.mem_neighborFinset v w).mp hwN, Finset.mem_coe.mpr (hCD hwC)⟩
    · have hD_fin : G.neighborFinset u ∩ D = G.neighborFinset v ∩ D := by
        rw [← Finset.coe_inj]
        simpa only [Finset.coe_inter, coe_neighborFinset] using heq
      have hC_eq : sig u = sig v := by
        have hcongr := congrArg (· ∩ C) hD_fin
        simpa only [sig, Finset.inter_assoc, Finset.inter_eq_right.mpr hCD] using hcongr
      let A := sig u
      have hA : A ∈ 𝔈 := Finset.mem_image_of_mem sig (Finset.mem_univ u)
      have huE : u ∈ E A := Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩
      have hvE : v ∈ E A := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hC_eq.symm⟩
      have hTA_sub : T A ⊆ D :=
        (Finset.subset_biUnion_of_mem T hA).trans Finset.subset_union_right
      have hT_eq : G.neighborFinset u ∩ T A = G.neighborFinset v ∩ T A := by
        have hcongr := congrArg (· ∩ T A) hD_fin
        simpa only [Finset.inter_assoc, Finset.inter_eq_right.mpr hTA_sub] using hcongr
      exact (hT A hA).2.2 u huE v hvE hT_eq
  have hD_card : D.card ≤ 2 * C.card := by
    calc D.card ≤ C.card + (𝔈.biUnion T).card := Finset.card_union_le C _
      _ ≤ C.card + ∑ A ∈ 𝔈, (T A).card := Nat.add_le_add_left Finset.card_biUnion_le _
      _ ≤ C.card + ∑ A ∈ 𝔈, (E A ∩ C).card :=
          Nat.add_le_add_left (Finset.sum_le_sum fun A hA ↦ (hT A hA).1) _
      _ ≤ C.card + C.card := Nat.add_le_add_left (sum_card_filter_inter_le sig C) _
      _ = 2 * C.card := (two_mul C.card).symm
  exact (G.openLocatingDominatingNum_le_of_isOpenLocatingDominatingCode hD_code).trans
    (hD_card.trans_eq (by rw [hCcard]))

end BondyAndComparisons

/-! ### 4. Concrete Finite Witnesses -/

section Witnesses

variable {V : Type*}

/-- Exact evaluation on $P_2$: $\gamma^{\mathrm{OLD}}(P_2) = 2$. -/
theorem openLocatingDominatingNum_pathGraph_two :
    (pathGraph 2).openLocatingDominatingNum = 2 := by
  have huniv : (pathGraph 2).IsOpenLocatingDominatingCode (Set.univ : Set (Fin 2)) := by
    rw [isOpenLocatingDominatingCode_univ_iff]
    refine ⟨fun v hiso ↦ ?_, fun u v huv ↦ ?_⟩
    · fin_cases v
      · exact hiso 1 (pathGraph_adj.mpr (Or.inl rfl))
      · exact hiso 0 (pathGraph_adj.mpr (Or.inr rfl))
    · fin_cases u <;> fin_cases v
      · rfl
      · have h0 := Set.ext_iff.mp huv 1
        simp [pathGraph_adj] at h0
      · have h0 := Set.ext_iff.mp huv 0
        simp [pathGraph_adj] at h0
      · rfl
  obtain ⟨S, hS, hcard⟩ :=
    (pathGraph 2).exists_isOpenLocatingDominatingCode_card_eq_openLocatingDominatingNum
      ⟨Set.univ, huniv⟩
  have hS_univ : S = Finset.univ := Finset.eq_univ_iff_forall.mpr fun x ↦ by
    fin_cases x
    · obtain ⟨w, hwN, hwS⟩ := hS.nonempty_inter 1
      have hw0 : w = 0 := by
        fin_cases w
        · rfl
        · exact absurd hwN (by decide)
      simpa [hw0] using hwS
    · obtain ⟨w, hwN, hwS⟩ := hS.nonempty_inter 0
      have hw1 : w = 1 := by
        fin_cases w
        · exact absurd hwN (by decide)
        · rfl
      simpa [hw1] using hwS
  rw [← hcard, hS_univ, Finset.card_univ, Fintype.card_fin]

/-- Exact evaluation on $P_4$: $\gamma^{\mathrm{OLD}}(P_4) = 4$. -/
theorem openLocatingDominatingNum_pathGraph_four :
    (pathGraph 4).openLocatingDominatingNum = 4 := by
  have huniv : (pathGraph 4).IsOpenLocatingDominatingCode (Set.univ : Set (Fin 4)) := by
    rw [isOpenLocatingDominatingCode_univ_iff]
    refine ⟨fun v hiso ↦ ?_, fun u v huv ↦ ?_⟩
    · fin_cases v
      · exact hiso 1 (by decide)
      · exact hiso 0 (by decide)
      · exact hiso 1 (by decide)
      · exact hiso 2 (by decide)
    · fin_cases u <;> fin_cases v <;>
        first
        | rfl
        | exact absurd (Set.ext_iff.mp huv 0) (by decide)
        | exact absurd (Set.ext_iff.mp huv 1) (by decide)
        | exact absurd (Set.ext_iff.mp huv 3) (by decide)
  obtain ⟨S, hS, hcard⟩ :=
    (pathGraph 4).exists_isOpenLocatingDominatingCode_card_eq_openLocatingDominatingNum
      ⟨Set.univ, huniv⟩
  have h1 : (1 : Fin 4) ∈ S := by
    obtain ⟨w, hwN, hwS⟩ := hS.nonempty_inter 0
    have hw1 : w = 1 := by
      fin_cases w
      · exact absurd hwN (by decide)
      · rfl
      · exact absurd hwN (by decide)
      · exact absurd hwN (by decide)
    simpa [hw1] using hwS
  have h2 : (2 : Fin 4) ∈ S := by
    obtain ⟨w, hwN, hwS⟩ := hS.nonempty_inter 3
    have hw2 : w = 2 := by
      fin_cases w
      · exact absurd hwN (by decide)
      · exact absurd hwN (by decide)
      · rfl
      · exact absurd hwN (by decide)
    simpa [hw2] using hwS
  have h3 : (3 : Fin 4) ∈ S := by
    by_contra h3
    apply (by decide : (0 : Fin 4) ≠ 2)
    apply hS.injective
    ext w
    fin_cases w <;> simp [mem_neighborSet, pathGraph_adj, h1, h3]
  have h0 : (0 : Fin 4) ∈ S := by
    by_contra h0
    apply (by decide : (1 : Fin 4) ≠ 3)
    apply hS.injective
    ext w
    fin_cases w <;> simp [mem_neighborSet, pathGraph_adj, h0, h2]
  have hS_univ : S = Finset.univ := Finset.eq_univ_iff_forall.mpr fun x ↦ by
    fin_cases x <;> assumption
  rw [← hcard, hS_univ, Finset.card_univ, Fintype.card_fin]

/-- Negative witness: `pathGraph 3` is not open-twin-free (since `0` and `2` are false twins). -/
theorem not_isOpenTwinFree_pathGraph_three : ¬ (pathGraph 3).IsOpenTwinFree := by
  intro hfree
  apply (by decide : (0 : Fin 3) ≠ 2)
  apply hfree
  ext w
  fin_cases w <;> simp [mem_neighborSet, pathGraph_adj]

/-- Exact evaluation on nontrivial complete graphs: for `[Nontrivial V]`,
$\gamma^{\mathrm{LD}}(K_V) = |V| - 1$ (whereas on a single vertex $K_1$ the locating-dominating
number is `1`). -/
theorem locatingDominatingNum_completeGraph [Fintype V] [Nontrivial V] :
    (completeGraph V).locatingDominatingNum = Fintype.card V - 1 := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨v₀, v₁, hvne⟩ := exists_pair_ne V
    let S : Finset V := Finset.univ.erase v₀
    have hS : (completeGraph V).IsLocatingDominatingCode (S : Set V) := by
      refine ⟨fun u hu ↦ ?_, fun u v hu hv _ ↦ ?_⟩
      · have hu0 : u = v₀ := by
          by_contra hne
          exact hu (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩))
        subst hu0
        exact ⟨v₁, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hvne.symm, Finset.mem_univ _⟩), hvne⟩
      · have hu0 : u = v₀ := by
          by_contra hne
          exact hu (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩))
        have hv0 : v = v₀ := by
          by_contra hne
          exact hv (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩))
        exact hu0.trans hv0.symm
    exact ((completeGraph V).locatingDominatingNum_le_of_isLocatingDominatingCode hS).trans_eq
      (Finset.card_erase_of_mem (Finset.mem_univ v₀) |>.trans (by rw [Finset.card_univ]))
  · obtain ⟨S, hS, hcard⟩ :=
      (completeGraph V).exists_isLocatingDominatingCode_card_eq_locatingDominatingNum
    have hcompl : (Finset.univ \ S).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun u hu v hv ↦ ?_
      have huS : u ∉ (S : Set V) := Finset.mem_coe.not.mpr (Finset.mem_sdiff.mp hu).2
      have hvS : v ∉ (S : Set V) := Finset.mem_coe.not.mpr (Finset.mem_sdiff.mp hv).2
      apply hS.2 huS hvS
      ext w
      simp only [Set.mem_inter_iff, mem_neighborSet, completeGraph_eq_top, top_adj]
      exact ⟨fun ⟨hwu, hwS⟩ ↦ ⟨fun hweq ↦ hvS (hweq ▸ hwS), hwS⟩,
        fun ⟨hwv, hwS⟩ ↦ ⟨fun hweq ↦ huS (hweq ▸ hwS), hwS⟩⟩
    have huniv : S.card + (Finset.univ \ S).card = Fintype.card V := by
      simpa only [Finset.univ_inter, Finset.card_univ] using
        Finset.card_inter_add_card_sdiff Finset.univ S
    rw [← hcard]
    omega

end Witnesses

end SimpleGraph
