module

public import PaperLib.Topology.InfiniteDimensionalManifolds.NeighborhoodRetract
public import Mathlib.Topology.Category.TopCat.Sphere
public import Mathlib.Topology.MetricSpace.Closeds
public import TauCeti.Topology.Homotopy.LusternikSchnirelmann.Basic

import TauCeti.Topology.Homotopy.LusternikSchnirelmann.Sphere

/-!
# Closed Lusternik–Schnirelmann Category and ANR Neighborhood Stability

Closed Lusternik–Schnirelmann categorical covers (`TauCeti.ClosedLSCategoricalCover`), the
unnormalized closed Lusternik–Schnirelmann category count (`TauCeti.closedLsCategoryCount`),
fundamental properties `(P1)`–`(P4)` (monotonicity, pullback/subspace transfer, finite union
subadditivity, homotopy deformation invariance, homeomorphism invariance, closed convex sets, and
finite disjoint closed balls in path-connected open sets), `(P5)` ANR open-neighborhood
nullhomotopy extension and equality with open LS category `TauCeti.lsCategoryCount` on compact sets,
Hausdorff-metric upper-semicontinuity on `TopologicalSpace.NonemptyCompacts`, and domain-authentic
witnesses on `unitInterval` and `TopCat.sphere 1`.

## Main declarations

- `TauCeti.ClosedLSCategoricalCover`, `TauCeti.closedLsCategoryCount`: closed categorical covers
  and unnormalized closed LS category count in `ℕ∞`.
- `TauCeti.closedLsCategoryCount_mono`, `TauCeti.closedLsCategoryCount_le_of_mapsTo`,
  `TauCeti.closedLsCategoryCount_subtype_le`,
  `TauCeti.closedLsCategoryCount_subtype_le_of_isClosed`, `TauCeti.closedLsCategoryCount_union_le`,
  `TauCeti.closedLsCategoryCount_biUnion_le`, `TauCeti.closedLsCategoryCount_le_of_homotopic`,
  `Homeomorph.closedLsCategoryCount_image`: fundamental calculus `(P1)`–`(P4)` and homeomorphism
  invariance.
- `TauCeti.closedLsCategoryCount_le_one_of_isClosed_convex`,
  `TauCeti.closedLsCategoryCount_biUnion_le_one_of_pairwiseDisjoint`,
  `TauCeti.closedLsCategoryCount_biUnion_closedBall_le_one`: closed convex sets and finite disjoint
  unions of closed balls in path-connected spaces.
- `IsAbsoluteNeighborhoodRetractForMetrizable.exists_isOpen_nullhomotopic_of_isCompact`,
  `IsAbsoluteNeighborhoodRetractForMetrizable.closedLsCategoryCount_eq_lsCategoryCount`,
  `IsAbsoluteNeighborhoodRetractForMetrizable.exists_isOpen_superset_closedLsCategoryCount_eq`,
  `IsAbsoluteNeighborhoodRetractForMetrizable.eventually_closedLsCategoryCount_le_of_tendsto`,
  `TauCeti.le_closedLsCategoryCount_of_tendsto_nonemptyCompacts`: `(P5)` ANR neighborhood extension,
  closed-vs-open LS category coincidence on compacts, neighborhood stability, and Hausdorff-metric
  upper-semicontinuity (under `TopologicalSpace`).
- `TauCeti.isAbsoluteNeighborhoodRetractForMetrizable_sphere`,
  `TauCeti.closedLsCategoryCount_univ_sphere`,
  `TauCeti.closedLsCategoryCount_univ_topCatSphere_one`,
  `TauCeti.closedLsCategoryCount_univ_unitInterval`,
  `TauCeti.exists_nontrivial_closedLsCategoryCount_witnesses`: ANR property for normed spheres and
  separating witnesses.
-/

@[expose] public section

open Set ContinuousMap TopologicalSpace Topology Filter Metric
open scoped unitInterval ENNReal

namespace TauCeti

/-! ### 1. Closed Lusternik–Schnirelmann Categorical Covers -/

/-- A *closed categorical cover* of a subset `A` of a topological space `M` of size `n`: `n` closed
subsets of `M` covering `A`, each of whose inclusions into `M` is nullhomotopic. -/
@[ext]
structure ClosedLSCategoricalCover (M : Type*) [TopologicalSpace M] (A : Set M) (n : ℕ) where
  /-- The closed sets of the cover. -/
  closeds : Fin n → Closeds M
  /-- The closed sets of the cover contain `A`. -/
  subset_iUnion : A ⊆ ⋃ i, (closeds i : Set M)
  /-- The inclusion of each closed set of the cover into `M` is nullhomotopic. -/
  nullhomotopic : ∀ i, (subtypeVal (closeds i : Set M)).Nullhomotopic

namespace ClosedLSCategoricalCover

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {A B : Set M} {m n : ℕ}

/-- A closed categorical cover of `B` restricts to a closed categorical cover of any `A ⊆ B`. -/
def mono (c : ClosedLSCategoricalCover M B n) (h : A ⊆ B) : ClosedLSCategoricalCover M A n where
  closeds := c.closeds
  subset_iUnion := h.trans c.subset_iUnion
  nullhomotopic := c.nullhomotopic

@[simp, grind =]
theorem mono_closeds (c : ClosedLSCategoricalCover M B n) (h : A ⊆ B) :
    (c.mono h).closeds = c.closeds := rfl

/-- The empty closed categorical cover of `∅` of size `0`. -/
def empty : ClosedLSCategoricalCover M ∅ 0 where
  closeds := Fin.elim0
  subset_iUnion := empty_subset _
  nullhomotopic i := i.elim0

/-- A set has a closed categorical cover of size `0` exactly when it is empty. -/
theorem nonempty_zero_iff : Nonempty (ClosedLSCategoricalCover M A 0) ↔ A = ∅ := by
  refine ⟨fun ⟨c⟩ ↦ ?_, fun h ↦ h ▸ ⟨empty⟩⟩
  simpa using c.subset_iUnion

/-- A single closed set with nullhomotopic inclusion containing `A` gives a cover of size `1`. -/
def single (F : Closeds M) (hA : A ⊆ F) (hF : (subtypeVal (F : Set M)).Nullhomotopic) :
    ClosedLSCategoricalCover M A 1 where
  closeds _ := F
  subset_iUnion := subset_iUnion_of_subset 0 hA
  nullhomotopic _ := hF

@[simp, grind =]
theorem single_closeds (F : Closeds M) (hA : A ⊆ F)
    (hF : (subtypeVal (F : Set M)).Nullhomotopic) (i : Fin 1) :
    (single F hA hF).closeds i = F := rfl

/-- Concatenating closed categorical covers of `A` and `B` yields one of `A ∪ B`. -/
def append (c : ClosedLSCategoricalCover M A m) (d : ClosedLSCategoricalCover M B n) :
    ClosedLSCategoricalCover M (A ∪ B) (m + n) where
  closeds := Fin.append c.closeds d.closeds
  subset_iUnion := by
    refine union_subset (c.subset_iUnion.trans <| iUnion_subset fun i ↦ ?_)
      (d.subset_iUnion.trans <| iUnion_subset fun i ↦ ?_)
    · exact subset_iUnion_of_subset (Fin.castAdd n i) (by simp)
    · exact subset_iUnion_of_subset (Fin.natAdd m i) (by simp)
  nullhomotopic := Fin.addCases (fun i ↦ by rw [Fin.append_left]; exact c.nullhomotopic i)
    (fun i ↦ by rw [Fin.append_right]; exact d.nullhomotopic i)

@[simp, grind =]
theorem append_closeds (c : ClosedLSCategoricalCover M A m) (d : ClosedLSCategoricalCover M B n) :
    (c.append d).closeds = Fin.append c.closeds d.closeds := rfl

/-- On a nonempty space, a closed categorical cover can be padded to any larger size with `⊥`. -/
def pad [Nonempty M] (c : ClosedLSCategoricalCover M A m) (h : m ≤ n) :
    ClosedLSCategoricalCover M A n where
  closeds i := if hi : (i : ℕ) < m then c.closeds ⟨i, hi⟩ else ⊥
  subset_iUnion := c.subset_iUnion.trans <| iUnion_subset fun i ↦
    subset_iUnion_of_subset (Fin.castLE h i) (by simp)
  nullhomotopic i := by
    have key (F : Closeds M) (hF : F = ⊥ ∨ ∃ j, F = c.closeds j) :
        (subtypeVal (F : Set M)).Nullhomotopic := by
      obtain rfl | ⟨j, rfl⟩ := hF
      · exact nullhomotopic_subtypeVal_of_subset_singleton (x := Classical.arbitrary M) (by simp)
      · exact c.nullhomotopic j
    apply key
    split_ifs
    · exact .inr ⟨_, rfl⟩
    · exact .inl rfl

theorem pad_closeds_of_lt [Nonempty M] (c : ClosedLSCategoricalCover M A m) (h : m ≤ n)
    {i : Fin n} (hi : (i : ℕ) < m) : (c.pad h).closeds i = c.closeds ⟨i, hi⟩ := by
  simp [pad, hi]

theorem pad_closeds_of_le [Nonempty M] (c : ClosedLSCategoricalCover M A m) (h : m ≤ n)
    {i : Fin n} (hi : m ≤ (i : ℕ)) : (c.pad h).closeds i = ⊥ := by
  simp [pad, hi.not_gt]

/-- Pullback of closed categorical covers along a map `g : C(M, N)` with a left homotopy inverse
`r : C(N, M)`. -/
def comap {B : Set N} (c : ClosedLSCategoricalCover N B n) (g : C(M, N)) (r : C(N, M))
    (hrg : (r.comp g).Homotopic (ContinuousMap.id M)) (hA : MapsTo g A B) :
    ClosedLSCategoricalCover M A n where
  closeds i := Closeds.preimage (c.closeds i) g.continuous
  subset_iUnion := fun m hm ↦ by simpa using c.subset_iUnion (hA hm)
  nullhomotopic i := by
    let gF : C(Closeds.preimage (c.closeds i) g.continuous, c.closeds i) :=
      ⟨fun m ↦ ⟨g m, m.2⟩, by fun_prop⟩
    obtain ⟨x, hx⟩ := ((c.nullhomotopic i).comp_left gF).comp_right r
    have hj : r.comp ((subtypeVal _).comp gF) = (r.comp g).comp (subtypeVal _) :=
      ContinuousMap.ext fun _ ↦ rfl
    have hhom := (hrg.symm.comp (.refl (subtypeVal (Closeds.preimage (c.closeds i) g.continuous :
      Set M)))).trans (hj ▸ hx)
    rw [ContinuousMap.id_comp] at hhom
    exact ⟨x, hhom⟩

@[simp, grind =]
theorem comap_closeds {B : Set N} (c : ClosedLSCategoricalCover N B n) (g : C(M, N)) (r : C(N, M))
    (hrg : (r.comp g).Homotopic (ContinuousMap.id M)) (hA : MapsTo g A B) (i : Fin n) :
    (c.comap g r hrg hA).closeds i = Closeds.preimage (c.closeds i) g.continuous := rfl

/-- Pushforward of closed categorical covers along a closed embedding `e : M → N`. -/
def map (c : ClosedLSCategoricalCover M A n) {e : M → N} (he : IsClosedEmbedding e) :
    ClosedLSCategoricalCover N (e '' A) n where
  closeds i := ⟨e '' c.closeds i, he.isClosedMap _ (c.closeds i).isClosed⟩
  subset_iUnion := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp (c.subset_iUnion hx)
    exact mem_iUnion.mpr ⟨i, mem_image_of_mem e hi⟩
  nullhomotopic i := by
    let h := he.isEmbedding.homeomorphImage (c.closeds i : Set M)
    have hfac : subtypeVal (e '' c.closeds i) = (⟨e, he.continuous⟩ : C(M, N)).comp
        ((subtypeVal _).comp (h.symm : C(e '' (c.closeds i : Set M), c.closeds i))) :=
      ContinuousMap.ext fun x ↦ (congrArg Subtype.val (h.apply_symm_apply x)).symm
    exact hfac ▸ ((c.nullhomotopic i).comp_left _).comp_right _

@[simp, grind =]
theorem map_closeds (c : ClosedLSCategoricalCover M A n) {e : M → N} (he : IsClosedEmbedding e)
    (i : Fin n) : ((c.map he).closeds i : Set N) = e '' c.closeds i := rfl

/-- Pushforward of a closed categorical cover of a compact set `A ⊆ M` along an arbitrary
topological embedding `e : M → N` into a Hausdorff space `N`, obtained by intersecting each cover
piece with `A`. -/
def mapCompact [T2Space N] (c : ClosedLSCategoricalCover M A n) (hA : IsCompact A) {e : M → N}
    (he : IsEmbedding e) : ClosedLSCategoricalCover N (e '' A) n where
  closeds i := ⟨e '' (A ∩ (c.closeds i : Set M)),
    ((hA.inter_right (c.closeds i).isClosed).image he.continuous).isClosed⟩
  subset_iUnion := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp (c.subset_iUnion hx)
    exact mem_iUnion.mpr ⟨i, mem_image_of_mem e ⟨hx, hi⟩⟩
  nullhomotopic i := by
    let K : Set M := A ∩ (c.closeds i : Set M)
    let h := he.homeomorphImage K
    let inc : C(K, c.closeds i) := ⟨Set.inclusion inter_subset_right, continuous_inclusion _⟩
    have hfac : subtypeVal (e '' K) = (⟨e, he.continuous⟩ : C(M, N)).comp
        ((subtypeVal (c.closeds i : Set M)).comp (inc.comp (h.symm : C(e '' K, K)))) :=
      ContinuousMap.ext fun x ↦ (congrArg Subtype.val (h.apply_symm_apply x)).symm
    exact hfac ▸ ((c.nullhomotopic i).comp_left _).comp_right _

@[simp, grind =]
theorem mapCompact_closeds [T2Space N] (c : ClosedLSCategoricalCover M A n) (hA : IsCompact A)
    {e : M → N} (he : IsEmbedding e) (i : Fin n) :
    ((c.mapCompact hA he).closeds i : Set N) = e '' (A ∩ (c.closeds i : Set M)) := rfl

end ClosedLSCategoricalCover

/-! ### 2. Closed LS Category Count and Fundamental Properties `(P1)`–`(P4)` -/

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

variable (M) in
/-- The unnormalized *closed Lusternik–Schnirelmann category* of a subset `A` of `M`: the least
size of a closed categorical cover of `A`, or `⊤` if `A` has no finite closed categorical cover. -/
noncomputable def closedLsCategoryCount (A : Set M) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : Nonempty (ClosedLSCategoricalCover M A n)), (n : ℕ∞)

/-- Definitional unfolding of `TauCeti.closedLsCategoryCount`. -/
theorem closedLsCategoryCount_def (A : Set M) :
    closedLsCategoryCount M A =
      ⨅ (n : ℕ) (_ : Nonempty (ClosedLSCategoricalCover M A n)), (n : ℕ∞) := rfl

variable {A B : Set M} {n : ℕ}

/-- A closed categorical cover of size `n` bounds `closedLsCategoryCount M A` by `n`. -/
theorem ClosedLSCategoricalCover.closedLsCategoryCount_le (c : ClosedLSCategoricalCover M A n) :
    closedLsCategoryCount M A ≤ n :=
  iInf₂_le n ⟨c⟩

/-- A finite `closedLsCategoryCount M A = n` is attained by a closed categorical cover of size
`n`. -/
theorem nonempty_closedLSCategoricalCover_of_eq (h : closedLsCategoryCount M A = n) :
    Nonempty (ClosedLSCategoricalCover M A n) := by
  rw [closedLsCategoryCount_def, iInf_subtype'] at h
  cases isEmpty_or_nonempty {k : ℕ // Nonempty (ClosedLSCategoricalCover M A k)} with
  | inl _ => simp at h
  | inr _ =>
    obtain ⟨⟨k, hk⟩, hk'⟩ := ENat.exists_eq_iInf
      fun k : {k // Nonempty (ClosedLSCategoricalCover M A k)} ↦ (k.1 : ℕ∞)
    rwa [← Nat.cast_inj.mp (hk'.trans h)]

/-- `closedLsCategoryCount M A ≤ n` holds iff `A` admits a closed categorical cover of size at most
`n`. -/
theorem closedLsCategoryCount_le_iff :
    closedLsCategoryCount M A ≤ n ↔ ∃ m ≤ n, Nonempty (ClosedLSCategoricalCover M A m) := by
  refine ⟨fun h ↦ ?_, fun ⟨m, hm, ⟨c⟩⟩ ↦ c.closedLsCategoryCount_le.trans (by exact_mod_cast hm)⟩
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (h.trans_lt (ENat.natCast_lt_top n)).ne
  exact ⟨m, by exact_mod_cast hm ▸ h, nonempty_closedLSCategoricalCover_of_eq hm.symm⟩

/-- On a nonempty space, `A` has a closed categorical cover of size `n` iff its closed LS count is
at most `n`. -/
theorem nonempty_closedLSCategoricalCover_iff [Nonempty M] :
    Nonempty (ClosedLSCategoricalCover M A n) ↔ closedLsCategoryCount M A ≤ n := by
  refine ⟨fun ⟨c⟩ ↦ c.closedLsCategoryCount_le, fun h ↦ ?_⟩
  obtain ⟨m, hm, ⟨c⟩⟩ := closedLsCategoryCount_le_iff.mp h
  exact ⟨c.pad hm⟩

/-- The closed LS category count of `A` is finite iff `A` admits a closed categorical cover. -/
theorem closedLsCategoryCount_lt_top_iff :
    closedLsCategoryCount M A < ⊤ ↔ ∃ n, Nonempty (ClosedLSCategoricalCover M A n) := by
  refine ⟨fun h ↦ ?_, fun ⟨n, ⟨c⟩⟩ ↦ c.closedLsCategoryCount_le.trans_lt (ENat.natCast_lt_top n)⟩
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp h.ne
  exact ⟨n, nonempty_closedLSCategoricalCover_of_eq hn.symm⟩

/-- The closed LS category count of `A` is `⊤` iff `A` admits no finite closed categorical cover. -/
theorem closedLsCategoryCount_eq_top_iff :
    closedLsCategoryCount M A = ⊤ ↔ ∀ n, IsEmpty (ClosedLSCategoricalCover M A n) := by
  simp only [← not_lt_top_iff, closedLsCategoryCount_lt_top_iff, not_exists, not_nonempty_iff]

/-- **(P1) Monotonicity**: if `A ⊆ B`, then `closedLsCategoryCount M A ≤ closedLsCategoryCount M B`.
-/
theorem closedLsCategoryCount_mono (h : A ⊆ B) :
    closedLsCategoryCount M A ≤ closedLsCategoryCount M B :=
  le_iInf₂ fun _ ⟨c⟩ ↦ (c.mono h).closedLsCategoryCount_le

@[simp]
theorem closedLsCategoryCount_empty : closedLsCategoryCount M ∅ = 0 := by
  simpa using ClosedLSCategoricalCover.empty.closedLsCategoryCount_le (M := M)

@[simp]
theorem closedLsCategoryCount_eq_zero : closedLsCategoryCount M A = 0 ↔ A = ∅ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ closedLsCategoryCount_empty⟩
  exact ClosedLSCategoricalCover.nonempty_zero_iff.mp
    (nonempty_closedLSCategoricalCover_of_eq (n := 0) (by simpa using h))

/-- A subset has positive closed LS category count iff it is nonempty. -/
theorem closedLsCategoryCount_pos : 0 < closedLsCategoryCount M A ↔ A.Nonempty := by
  rw [pos_iff_ne_zero, Ne, closedLsCategoryCount_eq_zero, nonempty_iff_ne_empty]

/-- **(P3) Subadditivity on binary unions**:
`closedLsCategoryCount M (A ∪ B) ≤ closedLsCategoryCount M A + closedLsCategoryCount M B`. -/
theorem closedLsCategoryCount_union_le :
    closedLsCategoryCount M (A ∪ B) ≤ closedLsCategoryCount M A + closedLsCategoryCount M B := by
  cases ha : closedLsCategoryCount M A with
  | top => simp
  | coe m =>
    cases hb : closedLsCategoryCount M B with
    | top => simp
    | coe n =>
      obtain ⟨c⟩ := nonempty_closedLSCategoricalCover_of_eq ha
      obtain ⟨d⟩ := nonempty_closedLSCategoricalCover_of_eq hb
      simpa using (c.append d).closedLsCategoryCount_le

/-- **(P3) Subadditivity on finite unions**:
`closedLsCategoryCount M (⋃ i ∈ s, A i) ≤ ∑ i ∈ s, closedLsCategoryCount M (A i)`. -/
theorem closedLsCategoryCount_biUnion_le {ι : Type*} (s : Finset ι) (A : ι → Set M) :
    closedLsCategoryCount M (⋃ i ∈ s, A i) ≤ ∑ i ∈ s, closedLsCategoryCount M (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hi]
    exact closedLsCategoryCount_union_le.trans (add_le_add_right ih _)

/-- **(P2) Pullback inequality**: if `g : C(M, N)` has a left homotopy inverse `r : C(N, M)` and
maps `A` into `B`, then `closedLsCategoryCount M A ≤ closedLsCategoryCount N B`. -/
theorem closedLsCategoryCount_le_of_mapsTo {B : Set N} (g : C(M, N)) (r : C(N, M))
    (hrg : (r.comp g).Homotopic (ContinuousMap.id M)) (hA : MapsTo g A B) :
    closedLsCategoryCount M A ≤ closedLsCategoryCount N B :=
  le_iInf₂ fun _ ⟨c⟩ ↦ (c.comap g r hrg hA).closedLsCategoryCount_le

/-- Pushforward inequality along a closed embedding `e : M → N`. -/
theorem _root_.Topology.IsClosedEmbedding.closedLsCategoryCount_image_le {e : M → N}
    (he : IsClosedEmbedding e) (A : Set M) :
    closedLsCategoryCount N (e '' A) ≤ closedLsCategoryCount M A :=
  le_iInf₂ fun _ ⟨c⟩ ↦ (c.map he).closedLsCategoryCount_le

/-- Pushforward inequality for a compact set `A` along a topological embedding into a Hausdorff
space `N`. -/
theorem _root_.Topology.IsEmbedding.closedLsCategoryCount_image_le_of_isCompact [T2Space N]
    {e : M → N} (he : IsEmbedding e) (hA : IsCompact A) :
    closedLsCategoryCount N (e '' A) ≤ closedLsCategoryCount M A :=
  le_iInf₂ fun _ ⟨c⟩ ↦ (c.mapCompact hA he).closedLsCategoryCount_le

/-- **(P2) Subspace monotonicity (closed ambient subspace)**: if `S : Set N` is closed and
`A ⊆ S`, then `closedLsCategoryCount N A ≤ closedLsCategoryCount S (Subtype.val ⁻¹' A)`. -/
theorem closedLsCategoryCount_subtype_le_of_isClosed {S A : Set N} (hS : IsClosed S) (hAS : A ⊆ S) :
    closedLsCategoryCount N A ≤ closedLsCategoryCount S (Subtype.val ⁻¹' A) := by
  simpa [image_preimage_eq_of_subset (hAS.trans Subtype.range_coe.superset)] using
    hS.isClosedEmbedding_subtypeVal.closedLsCategoryCount_image_le (Subtype.val ⁻¹' A)

/-- **(P2) Subspace monotonicity (compact subset in Hausdorff space)**: if `N` is Hausdorff,
`A ⊆ S`, and `A` is compact, then
`closedLsCategoryCount N A ≤ closedLsCategoryCount S (Subtype.val ⁻¹' A)`. -/
theorem closedLsCategoryCount_subtype_le [T2Space N] {S A : Set N} (hA : IsCompact A)
    (hAS : A ⊆ S) : closedLsCategoryCount N A ≤ closedLsCategoryCount S (Subtype.val ⁻¹' A) := by
  have hK : IsCompact ((Subtype.val : S → N) ⁻¹' A) := by
    rw [IsInducing.subtypeVal.isCompact_iff,
      image_preimage_eq_of_subset (hAS.trans Subtype.range_coe.superset)]
    exact hA
  simpa [image_preimage_eq_of_subset (hAS.trans Subtype.range_coe.superset)] using
    IsEmbedding.subtypeVal.closedLsCategoryCount_image_le_of_isCompact hK

/-- **(P4) Deformation inequality**: if `A : Set M` is closed and `f : C(A, M)` is homotopic to
the inclusion `subtypeVal A`, then `closedLsCategoryCount M A ≤ closedLsCategoryCount M (range f)`.
-/
theorem closedLsCategoryCount_le_of_homotopic (hA : IsClosed A) (f : C(A, M))
    (hf : f.Homotopic (subtypeVal A)) :
    closedLsCategoryCount M A ≤ closedLsCategoryCount M (range f) := by
  refine le_iInf₂ fun n ⟨c⟩ ↦ ?_
  let F : Fin n → Closeds M := fun i ↦
    ⟨Subtype.val '' (f ⁻¹' (c.closeds i : Set M)),
      hA.isClosedMap_subtype_val _ ((c.closeds i).isClosed.preimage f.continuous)⟩
  have hcov : A ⊆ ⋃ i, (F i : Set M) := fun a ha ↦ by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (c.subset_iUnion (mem_range_self (⟨a, ha⟩ : A)))
    exact mem_iUnion.mpr ⟨i, ⟨a, ha⟩, hi, rfl⟩
  have hnull (i : Fin n) : (subtypeVal (F i : Set M)).Nullhomotopic := by
    have hFA : (F i : Set M) ⊆ A := by rintro _ ⟨x, -, rfl⟩; exact x.2
    let incA : C(F i, A) := ⟨Set.inclusion hFA, continuous_inclusion hFA⟩
    let gB : C(F i, c.closeds i) :=
      ⟨fun x ↦ ⟨f (incA x), by
        obtain ⟨y, hy, hyx⟩ := x.2
        have : incA x = y := Subtype.ext hyx.symm
        simpa [this] using hy⟩, by fun_prop⟩
    have hfg : ((subtypeVal (c.closeds i : Set M)).comp gB).Homotopic
        (subtypeVal (F i : Set M)) := by
      have heq : (subtypeVal (c.closeds i : Set M)).comp gB = f.comp incA :=
        ContinuousMap.ext fun _ ↦ rfl
      rw [heq]
      have hsub : (subtypeVal A).comp incA = subtypeVal (F i : Set M) :=
        ContinuousMap.ext fun _ ↦ rfl
      exact hsub ▸ hf.comp (Homotopic.refl incA)
    obtain ⟨m₀, hm₀⟩ := (c.nullhomotopic i).comp_left gB
    exact ⟨m₀, hfg.symm.trans hm₀⟩
  exact (ClosedLSCategoricalCover.mk F hcov hnull).closedLsCategoryCount_le

/-- Deformation inequality for a global self-map homotopic to `ContinuousMap.id M`. -/
theorem closedLsCategoryCount_le_of_homotopic_id (hA : IsClosed A) (g : C(M, M))
    (hg : g.Homotopic (ContinuousMap.id M)) (hAB : MapsTo g A B) :
    closedLsCategoryCount M A ≤ closedLsCategoryCount M B := by
  let f : C(A, M) := g.comp (subtypeVal A)
  have hf : f.Homotopic (subtypeVal A) := by
    have hid : (ContinuousMap.id M).comp (subtypeVal A) = subtypeVal A := rfl
    exact hid ▸ hg.comp (Homotopic.refl _)
  refine (closedLsCategoryCount_le_of_homotopic hA f hf).trans (closedLsCategoryCount_mono ?_)
  rintro _ ⟨a, rfl⟩
  exact hAB a.2

end TauCeti

/-- A homeomorphism preserves the closed Lusternik–Schnirelmann count of every subset. -/
@[simp]
theorem Homeomorph.closedLsCategoryCount_image {M N : Type*} [TopologicalSpace M]
    [TopologicalSpace N] (e : M ≃ₜ N) (A : Set M) :
    TauCeti.closedLsCategoryCount N (e '' A) = TauCeti.closedLsCategoryCount M A :=
  le_antisymm
    (TauCeti.closedLsCategoryCount_le_of_mapsTo (e.symm : C(N, M)) e
      (e.toContinuousMap_comp_symm ▸ .refl _)
      (by rintro _ ⟨x, hx, rfl⟩; simpa using hx))
    (TauCeti.closedLsCategoryCount_le_of_mapsTo (e : C(M, N)) e.symm
      (e.symm_comp_toContinuousMap ▸ .refl _) (Set.mapsTo_image _ _))

namespace TauCeti

section SpecialCovers

variable {M : Type*} [TopologicalSpace M]

/-- In a contractible space every subset has closed LS category count at most `1`. -/
theorem closedLsCategoryCount_le_one [ContractibleSpace M] (A : Set M) :
    closedLsCategoryCount M A ≤ 1 := by
  have h := (id_nullhomotopic M).comp_left (subtypeVal (⊤ : Closeds M))
  rw [ContinuousMap.id_comp] at h
  simpa using (ClosedLSCategoricalCover.single (A := A) ⊤ (by simp) h).closedLsCategoryCount_le

/-- Every nonempty contractible space has closed LS category count `1` on `univ`. -/
@[simp]
theorem closedLsCategoryCount_univ_of_contractibleSpace [ContractibleSpace M] [Nonempty M] :
    closedLsCategoryCount M univ = 1 :=
  le_antisymm (closedLsCategoryCount_le_one _)
    (Order.one_le_iff_pos.mpr (closedLsCategoryCount_pos.mpr univ_nonempty))

/-- A subset `A` contained in a closed convex subset `C` of a real topological vector space has
closed LS category count at most `1`. -/
theorem closedLsCategoryCount_le_one_of_isClosed_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] {C A : Set E} (hC_cl : IsClosed C)
    (hC_conv : Convex ℝ C) (hAC : A ⊆ C) : closedLsCategoryCount E A ≤ 1 := by
  have hnull : (subtypeVal C).Nullhomotopic := by
    rcases C.eq_empty_or_nonempty with rfl | ⟨c₀, hc₀⟩
    · exact nullhomotopic_subtypeVal_of_subset_singleton (x := (0 : E)) (empty_subset _)
    · exact ⟨c₀, ⟨{
        toFun := fun p ↦ (1 - (p.1 : ℝ)) • p.2.1 + (p.1 : ℝ) • c₀
        continuous_toFun := by fun_prop
        map_zero_left := fun x ↦ by simp
        map_one_left := fun x ↦ by simp }⟩⟩
  simpa using (ClosedLSCategoricalCover.single ⟨C, hC_cl⟩ hAC hnull).closedLsCategoryCount_le

/-- Inside a subset `D` of a real topological vector space, any subset `A` of the preimage of a
convex set `C ⊆ D` whose preimage is closed in `D` has closed LS category count at most `1` in
`D`. -/
theorem closedLsCategoryCount_subtype_le_one_of_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] {D C : Set E} {A : Set D}
    (hCD : C ⊆ D) (hC_cl : IsClosed ((Subtype.val : D → E) ⁻¹' C)) (hC_conv : Convex ℝ C)
    (hAC : A ⊆ Subtype.val ⁻¹' C) : closedLsCategoryCount D A ≤ 1 := by
  rcases D.eq_empty_or_nonempty with rfl | ⟨d₀, hd₀⟩
  · have : A = ∅ := eq_empty_of_subset_empty fun x _ ↦ x.2
    simp [this]
  · have : Nonempty D := ⟨⟨d₀, hd₀⟩⟩
    let F : Closeds D := ⟨Subtype.val ⁻¹' C, hC_cl⟩
    have hnull : (subtypeVal (F : Set D)).Nullhomotopic := by
      rcases C.eq_empty_or_nonempty with rfl | ⟨c₀, hc₀⟩
      · exact nullhomotopic_subtypeVal_of_subset_singleton (x := ⟨d₀, hd₀⟩) (by simp [F])
      · refine ⟨⟨c₀, hCD hc₀⟩, ⟨{
          toFun := fun p ↦
            ⟨(1 - (p.1 : ℝ)) • p.2.1.1 + (p.1 : ℝ) • c₀,
              hCD (hC_conv p.2.2 hc₀ (sub_nonneg.mpr p.1.2.2) p.1.2.1 (by ring))⟩
          continuous_toFun := Continuous.subtype_mk (by fun_prop) _
          map_zero_left := fun x ↦ Subtype.ext (by dsimp; simp; rfl)
          map_one_left := fun x ↦ Subtype.ext (by dsimp; simp) }⟩⟩
    simpa using (ClosedLSCategoricalCover.single F hAC hnull).closedLsCategoryCount_le

/-- In a path-connected space `M`, a finite union of pairwise disjoint closed sets whose inclusions
into `M` are nullhomotopic itself has nullhomotopic inclusion into `M`. -/
theorem nullhomotopic_biUnion_of_pairwiseDisjoint [PathConnectedSpace M] {ι : Type*}
    (s : Finset ι) {F : ι → Closeds M}
    (hdisj : (s : Set ι).PairwiseDisjoint fun i ↦ (F i : Set M))
    (hnull : ∀ i ∈ s, (subtypeVal (F i : Set M)).Nullhomotopic) :
    (subtypeVal (⋃ i ∈ s, (F i : Set M))).Nullhomotopic := by
  classical
  let U : Set M := ⋃ i ∈ s, (F i : Set M)
  let x₀ : M := Classical.arbitrary M
  have hto (i : ι) (hi : i ∈ s) :
      ∃ H : Homotopy (subtypeVal (F i : Set M)) (ContinuousMap.const (F i) x₀), True := by
    obtain ⟨y, ⟨Hy⟩⟩ := hnull i hi
    obtain ⟨γ⟩ := Nonempty.intro (PathConnectedSpace.somePath y x₀)
    exact ⟨Hy.trans ⟨⟨fun p ↦ γ p.1, γ.continuous.comp continuous_fst⟩,
      fun _ ↦ γ.source, fun _ ↦ γ.target⟩, trivial⟩
  choose H _ using fun i : s ↦ hto i.1 i.2
  have hex (u : U) : ∃ i : s, u.1 ∈ (F i.1 : Set M) := by
    obtain ⟨i, hi, hui⟩ := mem_iUnion₂.mp u.2
    exact ⟨⟨i, hi⟩, hui⟩
  choose idx hidx using hex
  let piece : s → Set U := fun i ↦ (Subtype.val : U → M) ⁻¹' (F i.1 : Set M)
  have hpiece_cl : ∀ i : s, IsClosed (piece i) := fun i ↦
    (F i.1).isClosed.preimage continuous_subtype_val
  have hpiece_disj : Pairwise (fun i j ↦ Disjoint (piece i) (piece j)) := fun i j hij ↦
    disjoint_left.mpr fun u h1 h2 ↦
      disjoint_left.mp (hdisj i.2 j.2 (Subtype.coe_ne_coe.mpr hij)) h1 h2
  have hpiece_open (i : s) : IsOpen (piece i) := by
    have hcomp : (piece i)ᶜ = ⋃ j ∈ Finset.univ.erase i, piece j := by
      ext u
      simp only [mem_compl_iff, mem_iUnion, Finset.mem_erase, Finset.mem_univ, and_true,
        exists_prop]
      refine ⟨fun hni ↦ ?_, fun ⟨j, hji, hj⟩ hi ↦
        disjoint_left.mp (hpiece_disj hji) hj hi⟩
      refine ⟨idx u, fun heq ↦ hni (heq ▸ hidx u), hidx u⟩
    rw [← isClosed_compl_iff, hcomp]
    exact isClosed_biUnion_finset fun j _ ↦ hpiece_cl j
  let Gfun : I × U → M := fun p ↦
    H (idx p.2) (p.1, ⟨p.2.1, hidx p.2⟩)
  have hG_eq (i : s) (p : I × U) (hp : p.2 ∈ piece i) :
      Gfun p = H i (p.1, ⟨p.2.1, hp⟩) := by
    have heq : idx p.2 = i := by
      by_contra hne
      exact disjoint_left.mp (hpiece_disj hne) (hidx p.2) hp
    subst heq
    rfl
  have hG_cont : Continuous Gfun := by
    refine continuous_of_continuousOn_iUnion_of_isOpen (s := fun i : s ↦ (univ : Set I) ×ˢ piece i)
      (fun i ↦ ?_) (fun i ↦ isOpen_univ.prod (hpiece_open i))
      (eq_univ_of_forall fun p ↦ mem_iUnion.mpr ⟨idx p.2, mem_univ _, hidx p.2⟩)
    let g_i : C(I × piece i, M) :=
      ⟨fun q ↦ H i (q.1, ⟨q.2.1.1, q.2.2⟩),
        (H i).continuous.comp (continuous_fst.prodMk
          ((continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)).subtype_mk
            _))⟩
    refine continuousOn_iff_continuous_domRestrict.mpr
      ((g_i.continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk fun q ↦ q.2.2))).congr
      fun q ↦ ?_)
    exact (hG_eq i q.1 q.2.2).symm
  refine ⟨x₀, ⟨{
    toFun := Gfun
    continuous_toFun := hG_cont
    map_zero_left := fun u ↦ by simp [Gfun]; rfl
    map_one_left := fun u ↦ by simp [Gfun] }⟩⟩

/-- In a path-connected space `M`, any finite union of pairwise disjoint closed sets with
nullhomotopic inclusions has closed LS category count at most `1`. -/
theorem closedLsCategoryCount_biUnion_le_one_of_pairwiseDisjoint [PathConnectedSpace M]
    {ι : Type*} (s : Finset ι) {F : ι → Closeds M}
    (hdisj : (s : Set ι).PairwiseDisjoint fun i ↦ (F i : Set M))
    (hnull : ∀ i ∈ s, (subtypeVal (F i : Set M)).Nullhomotopic) :
    closedLsCategoryCount M (⋃ i ∈ s, (F i : Set M)) ≤ 1 := by
  let U : Closeds M :=
    ⟨⋃ i ∈ s, (F i : Set M), isClosed_biUnion_finset fun i _ ↦ (F i).isClosed⟩
  exact (ClosedLSCategoricalCover.single U subset_rfl
    (nullhomotopic_biUnion_of_pairwiseDisjoint s hdisj hnull)).closedLsCategoryCount_le

/-- In a path-connected subset `D` of a normed real vector space `E`, any finite union of pairwise
disjoint closed balls contained in `D` has closed LS category count at most `1` in `D`. -/
theorem closedLsCategoryCount_biUnion_closedBall_le_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {D : Set E} [PathConnectedSpace D] {ι : Type*} (s : Finset ι)
    (c : ι → E) (r : ι → ℝ) (hball : ∀ i ∈ s, closedBall (c i) (r i) ⊆ D)
    (hdisj : (s : Set ι).PairwiseDisjoint fun i ↦ closedBall (c i) (r i)) :
    closedLsCategoryCount D (Subtype.val ⁻¹' (⋃ i ∈ s, closedBall (c i) (r i))) ≤ 1 := by
  let F : ι → Closeds D := fun i ↦
    ⟨Subtype.val ⁻¹' closedBall (c i) (r i), isClosed_closedBall.preimage continuous_subtype_val⟩
  have hF_disj : (s : Set ι).PairwiseDisjoint fun i ↦ (F i : Set D) := fun i hi j hj hij ↦
    (hdisj hi hj hij).preimage Subtype.val
  have hF_null (i : ι) (hi : i ∈ s) : (subtypeVal (F i : Set D)).Nullhomotopic := by
    rcases (closedBall (c i) (r i)).eq_empty_or_nonempty with hemp | ⟨x₀, hx₀⟩
    · exact nullhomotopic_subtypeVal_of_subset_singleton (x := Classical.arbitrary D)
        (by simp [F, hemp])
    · have hc_mem : c i ∈ closedBall (c i) (r i) := by
        simpa [dist_self] using (mem_closedBall.mp hx₀).trans' dist_nonneg
      refine ⟨⟨c i, hball i hi hc_mem⟩, ⟨{
        toFun := fun p ↦
          ⟨(1 - (p.1 : ℝ)) • p.2.1.1 + (p.1 : ℝ) • c i,
            hball i hi ((convex_closedBall (c i) (r i)) p.2.2 hc_mem
              (sub_nonneg.mpr p.1.2.2) p.1.2.1 (by ring))⟩
        continuous_toFun := Continuous.subtype_mk (by fun_prop) _
        map_zero_left := fun x ↦ Subtype.ext (by dsimp; simp; rfl)
        map_one_left := fun x ↦ Subtype.ext (by dsimp; simp) }⟩⟩
  have h_eq : (Subtype.val : D → E) ⁻¹' (⋃ i ∈ s, closedBall (c i) (r i)) =
      ⋃ i ∈ s, (F i : Set D) := by
    ext d; simp [F]
  rw [h_eq]
  exact closedLsCategoryCount_biUnion_le_one_of_pairwiseDisjoint s hF_disj hF_null

/-- In a discrete space, the closed LS category count of a set equals its cardinality. -/
@[simp]
theorem closedLsCategoryCount_eq_encard [DiscreteTopology M] (A : Set M) :
    closedLsCategoryCount M A = A.encard := by
  refine le_antisymm ?_ (le_iInf₂ fun n ⟨c⟩ ↦ ?_)
  · cases A.finite_or_infinite with
    | inr hA => simp [hA.encard_eq]
    | inl hA =>
      have hsingle (x : M) : closedLsCategoryCount M {x} ≤ 1 :=
        (ClosedLSCategoricalCover.single ⟨{x}, isClosed_discrete _⟩ subset_rfl
          (nullhomotopic_subtypeVal_of_subset_singleton (x := x)
            subset_rfl)).closedLsCategoryCount_le
      calc closedLsCategoryCount M A = closedLsCategoryCount M (⋃ x ∈ hA.toFinset, {x}) := by simp
        _ ≤ ∑ x ∈ hA.toFinset, closedLsCategoryCount M {x} := closedLsCategoryCount_biUnion_le _ _
        _ ≤ ∑ x ∈ hA.toFinset, 1 := Finset.sum_le_sum fun x _ ↦ hsingle x
        _ = A.encard := by simp [hA.encard_eq_coe_toFinset_card]
  · choose x hx using fun i ↦ exists_subset_singleton_of_nullhomotopic (c.nullhomotopic i)
    calc A.encard ≤ (range x).encard := encard_le_encard <| c.subset_iUnion.trans <|
          iUnion_subset fun i ↦ (hx i).trans <| singleton_subset_iff.mpr (mem_range_self i)
      _ ≤ (univ : Set (Fin n)).encard := by rw [← image_univ]; exact encard_image_le _ _
      _ = n := by simp

end SpecialCovers

end TauCeti

/-! ### 3. `(P5)` ANR Neighborhood Stability, Open-vs-Closed Equality, and Hausdorff USC -/

namespace TopologicalSpace

section ANRStability

private lemma exists_isOpen_univ_prod_subset {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] {F : Set Y} {W : Set (X × Y)} (hW : IsOpen W) (hFW : univ ×ˢ F ⊆ W) :
    ∃ U : Set Y, IsOpen U ∧ F ⊆ U ∧ univ ×ˢ U ⊆ W := by
  have hpt (y : Y) (hy : y ∈ F) : ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧ univ ×ˢ U ⊆ W := by
    obtain ⟨u, U, -, hU, hu, hyU, hsub⟩ :=
      generalized_tube_lemma (isCompact_univ (X := X)) isCompact_singleton hW
        (fun p ⟨_, hp⟩ ↦ hFW ⟨mem_univ p.1, (mem_singleton_iff.mp hp) ▸ hy⟩)
    exact ⟨U, hU, hyU (mem_singleton y), fun p ⟨_, hpU⟩ ↦ hsub ⟨hu (mem_univ p.1), hpU⟩⟩
  choose U hUo hyU hUW using fun y : F ↦ hpt y.1 y.2
  refine ⟨⋃ y : F, U y, isOpen_iUnion hUo, fun y hy ↦ mem_iUnion.mpr ⟨⟨y, hy⟩, hyU ⟨y, hy⟩⟩, ?_⟩
  rintro ⟨x, y⟩ ⟨hx, hyU⟩
  obtain ⟨z, hz⟩ := mem_iUnion.mp hyU
  exact hUW z ⟨hx, hz⟩

/-- **ANR open-neighborhood nullhomotopy extension (closed set)**: if `F` is a closed subset of a
metrizable ANR `M` whose inclusion into `M` is nullhomotopic, then `F` admits an open neighborhood
`U` whose inclusion into `M` is nullhomotopic. -/
theorem IsAbsoluteNeighborhoodRetractForMetrizable.exists_isOpen_nullhomotopic_of_isClosed
    {M : Type*} [TopologicalSpace M] (hM : IsAbsoluteNeighborhoodRetractForMetrizable M)
    {F : Set M} (hF : IsClosed F) (hnull : (subtypeVal F).Nullhomotopic) :
    ∃ U : Set M, IsOpen U ∧ F ⊆ U ∧ (subtypeVal U).Nullhomotopic := by
  have : MetrizableSpace M := hM.metrizableSpace
  obtain ⟨m₀, ⟨H⟩⟩ := hnull
  let Z : Set (I × M) := ({(0 : I), (1 : I)} ×ˢ univ) ∪ (univ ×ˢ F)
  have hZ0 : IsClosed ({(0 : I)} ×ˢ (univ : Set M)) := isClosed_singleton.prod isClosed_univ
  have hZ1 : IsClosed ({(1 : I)} ×ˢ (univ : Set M)) := isClosed_singleton.prod isClosed_univ
  have hZF : IsClosed ((univ : Set I) ×ˢ F) := isClosed_univ.prod hF
  have hZ_cl : IsClosed Z :=
    ((isClosed_singleton.union isClosed_singleton).prod isClosed_univ).union hZF
  let A0 : Set Z := (Subtype.val : Z → I × M) ⁻¹' ({(0 : I)} ×ˢ univ)
  let A1 : Set Z := (Subtype.val : Z → I × M) ⁻¹' ({(1 : I)} ×ˢ univ)
  let AF : Set Z := (Subtype.val : Z → I × M) ⁻¹' (univ ×ˢ F)
  have hA0_cl : IsClosed A0 := hZ0.preimage continuous_subtype_val
  have hA1_cl : IsClosed A1 := hZ1.preimage continuous_subtype_val
  have hAF_cl : IsClosed AF := hZF.preimage continuous_subtype_val
  have hcovZ : A0 ∪ A1 ∪ AF = univ := eq_univ_of_forall fun z ↦ by
    rcases z with ⟨⟨t, m⟩, (⟨ht | ht, -⟩ | ⟨-, hmF⟩)⟩
    · exact Or.inl (Or.inl ⟨ht, mem_univ _⟩)
    · exact Or.inl (Or.inr ⟨ht, mem_univ _⟩)
    · exact Or.inr ⟨mem_univ _, hmF⟩
  classical
  let ffun : Z → M := fun z ↦
    if ht0 : z.1.1 = 0 then z.1.2
    else if ht1 : z.1.1 = 1 then m₀
    else H (z.1.1, ⟨z.1.2, by
      rcases z.2 with ⟨ht | ht, -⟩ | ⟨-, hmF⟩
      · exact False.elim (ht0 ht)
      · exact False.elim (ht1 ht)
      · exact hmF⟩)
  have hffun_0 : ∀ z ∈ A0, ffun z = z.1.2 := fun z hz ↦ by
    have ht0 : z.1.1 = 0 := by simpa [A0] using hz
    simp [ffun, ht0]
  have hffun_1 : ∀ z ∈ A1, ffun z = m₀ := fun z hz ↦ by
    have ht1 : z.1.1 = 1 := by simpa [A1] using hz
    simp [ffun, ht1]
  have hffun_F : ∀ z (hz : z ∈ AF), ffun z = H (z.1.1, ⟨z.1.2, hz.2⟩) := fun z hz ↦ by
    by_cases ht0 : z.1.1 = 0
    · rw [hffun_0 z (by simpa [A0] using ht0)]
      have hH0 : H (0, ⟨z.1.2, hz.2⟩) = z.1.2 := by simp
      simp [ht0, hH0]
    · by_cases ht1 : z.1.1 = 1
      · rw [hffun_1 z (by simpa [A1] using ht1)]
        have hH1 : H (1, ⟨z.1.2, hz.2⟩) = m₀ := by simp
        simp [ht1, hH1]
      · simp [ffun, ht0, ht1]
  have hc0 : ContinuousOn ffun A0 := continuousOn_iff_continuous_domRestrict.mpr
    ((continuous_snd.comp continuous_subtype_val).comp continuous_subtype_val |>.congr fun z ↦
      (hffun_0 z.1 z.2).symm)
  have hc1 : ContinuousOn ffun A1 := continuousOn_iff_continuous_domRestrict.mpr
    (continuous_const.congr fun z ↦ (hffun_1 z.1 z.2).symm)
  have hcF : ContinuousOn ffun AF := continuousOn_iff_continuous_domRestrict.mpr
    ((H.continuous.comp ((continuous_fst.comp (continuous_subtype_val.comp
      continuous_subtype_val)).prodMk
      ((continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk
        fun z ↦ z.2.2))).congr fun z ↦ (hffun_F z.1 z.2).symm)
  have hf_cont : Continuous ffun :=
    continuousOn_univ.mp (hcovZ ▸ (hc0.union_of_isClosed hc1 hA0_cl hA1_cl).union_of_isClosed
      hcF (hA0_cl.union hA1_cl) hAF_cl)
  obtain ⟨W, hW_open, hZW, G, hG⟩ := hM.exists_extension hZ_cl ⟨ffun, hf_cont⟩
  obtain ⟨U, hU_open, hFU, hUW⟩ :=
    exists_isOpen_univ_prod_subset hW_open ((subset_union_right).trans hZW)
  refine ⟨U, hU_open, hFU, m₀, ⟨{
    toFun := fun p ↦ G ⟨(p.1, p.2.1), hUW ⟨mem_univ p.1, p.2.2⟩⟩
    continuous_toFun := G.continuous.comp
      ((continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk _)
    map_zero_left := fun u ↦ by
      have hz0 : ((0 : I), u.1) ∈ Z := Or.inl ⟨Or.inl rfl, mem_univ _⟩
      exact (hG ⟨(0, u.1), hz0⟩).trans (hffun_0 ⟨(0, u.1), hz0⟩ ⟨rfl, mem_univ _⟩)
    map_one_left := fun u ↦ by
      have hz1 : ((1 : I), u.1) ∈ Z := Or.inl ⟨Or.inr rfl, mem_univ _⟩
      exact (hG ⟨(1, u.1), hz1⟩).trans (hffun_1 ⟨(1, u.1), hz1⟩ ⟨rfl, mem_univ _⟩) }⟩⟩

/-- **ANR open-neighborhood nullhomotopy extension (compact set)**: if `F` is a compact subset of a
metrizable ANR `M` whose inclusion into `M` is nullhomotopic, then `F` admits an open neighborhood
`U` whose inclusion into `M` is nullhomotopic. -/
theorem IsAbsoluteNeighborhoodRetractForMetrizable.exists_isOpen_nullhomotopic_of_isCompact
    {M : Type*} [TopologicalSpace M] (hM : IsAbsoluteNeighborhoodRetractForMetrizable M)
    {F : Set M} (hF : IsCompact F) (hnull : (subtypeVal F).Nullhomotopic) :
    ∃ U : Set M, IsOpen U ∧ F ⊆ U ∧ (subtypeVal U).Nullhomotopic :=
  have : MetrizableSpace M := hM.metrizableSpace
  hM.exists_isOpen_nullhomotopic_of_isClosed hF.isClosed hnull

/-- In a metrizable ANR `M`, the open LS category count is bounded above by the closed LS category
count for every subset `A ⊆ M`. -/
theorem IsAbsoluteNeighborhoodRetractForMetrizable.lsCategoryCount_le_closedLsCategoryCount
    {M : Type*} [TopologicalSpace M] (hM : IsAbsoluteNeighborhoodRetractForMetrizable M)
    (A : Set M) : TauCeti.lsCategoryCount M A ≤ TauCeti.closedLsCategoryCount M A := by
  refine le_iInf₂ fun n ⟨c⟩ ↦ ?_
  choose U hUo hFU hUnull using fun i ↦
    hM.exists_isOpen_nullhomotopic_of_isClosed (c.closeds i).isClosed (c.nullhomotopic i)
  exact (TauCeti.LSCategoricalCover.mk (fun i ↦ ⟨U i, hUo i⟩)
    (c.subset_iUnion.trans (iUnion_mono hFU)) hUnull).lsCategoryCount_le

end ANRStability

end TopologicalSpace

namespace TauCeti

/-- In a regular space `M`, the closed LS category count of any compact subset `A` is bounded above
by its open LS category count. -/
theorem closedLsCategoryCount_le_lsCategoryCount_of_isCompact {M : Type*} [TopologicalSpace M]
    [RegularSpace M] {A : Set M} (hA : IsCompact A) :
    closedLsCategoryCount M A ≤ lsCategoryCount M A := by
  classical
  cases hls : lsCategoryCount M A with
  | top => simp
  | coe n =>
    obtain ⟨c⟩ := nonempty_lsCategoricalCover_of_lsCategoryCount_eq hls
    have hpt (x : A) : ∃ (i : Fin n) (V : Set M),
        IsOpen V ∧ x.1 ∈ V ∧ closure V ⊆ (c.opens i : Set M) := by
      obtain ⟨i, hi⟩ := mem_iUnion.mp (c.subset_iUnion x.2)
      obtain ⟨V, hVo, hxV, hclV⟩ := (isCompact_singleton (x := x.1)).exists_isOpen_closure_subset
        ((c.opens i).isOpen.mem_nhdsSet.mpr (singleton_subset_iff.mpr hi))
      exact ⟨i, V, hVo, hxV (mem_singleton _), hclV⟩
    choose idx V hVo hxV hclV using hpt
    obtain ⟨s, hs⟩ := hA.elim_finite_subcover (fun x : A ↦ V x) (fun x ↦ hVo x)
      fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩
    let F : Fin n → Closeds M := fun i ↦
      ⟨⋃ (x ∈ s) (_ : idx x = i), closure (V x),
        isClosed_biUnion_finset fun x _ ↦ isClosed_iUnion_of_finite fun _ ↦ isClosed_closure⟩
    have hFU (i : Fin n) : (F i : Set M) ⊆ (c.opens i : Set M) := by
      rintro m hm
      simp only [F, Closeds.coe_mk, mem_iUnion, exists_prop] at hm
      obtain ⟨x, _, rfl, hxcl⟩ := hm
      exact hclV x hxcl
    have hcov : A ⊆ ⋃ i, (F i : Set M) := hs.trans <| iUnion₂_subset fun x hx ↦
      subset_iUnion_of_subset (idx x) <| subset_iUnion₂_of_subset x hx <|
        subset_iUnion_of_subset rfl subset_closure
    have hnull (i : Fin n) : (subtypeVal (F i : Set M)).Nullhomotopic :=
      (c.nullhomotopic i).comp_left ⟨Set.inclusion (hFU i), continuous_inclusion (hFU i)⟩
    exact (ClosedLSCategoricalCover.mk F hcov hnull).closedLsCategoryCount_le

end TauCeti

namespace TopologicalSpace

/-- **ANR Coincidence Theorem**: for any compact subset `A` of a metrizable ANR `M`, the closed
and open Lusternik–Schnirelmann category counts coincide:
`TauCeti.closedLsCategoryCount M A = TauCeti.lsCategoryCount M A`. -/
theorem IsAbsoluteNeighborhoodRetractForMetrizable.closedLsCategoryCount_eq_lsCategoryCount
    {M : Type*} [TopologicalSpace M] (hM : IsAbsoluteNeighborhoodRetractForMetrizable M)
    {A : Set M} (hA : IsCompact A) :
    TauCeti.closedLsCategoryCount M A = TauCeti.lsCategoryCount M A :=
  have : MetrizableSpace M := hM.metrizableSpace
  le_antisymm (TauCeti.closedLsCategoryCount_le_lsCategoryCount_of_isCompact hA)
    (hM.lsCategoryCount_le_closedLsCategoryCount A)

/-- **(P5) ANR Neighborhood Stability**: for any compact subset `A` of a metrizable ANR `M`, there
exists an open neighborhood `U` of `A` with the same closed and open Lusternik–Schnirelmann category
counts as `A`. -/
theorem IsAbsoluteNeighborhoodRetractForMetrizable.exists_isOpen_superset_closedLsCategoryCount_eq
    {M : Type*} [TopologicalSpace M] (hM : IsAbsoluteNeighborhoodRetractForMetrizable M)
    {A : Set M} (hA : IsCompact A) :
    ∃ U : Set M, IsOpen U ∧ A ⊆ U ∧
      TauCeti.closedLsCategoryCount M U = TauCeti.closedLsCategoryCount M A ∧
      TauCeti.lsCategoryCount M U = TauCeti.lsCategoryCount M A := by
  have : MetrizableSpace M := hM.metrizableSpace
  classical
  cases hls : TauCeti.lsCategoryCount M A with
  | top =>
    have htop_cl : TauCeti.closedLsCategoryCount M A = ⊤ :=
      (hM.closedLsCategoryCount_eq_lsCategoryCount hA).trans hls
    have hclU : TauCeti.closedLsCategoryCount M univ = ⊤ :=
      top_le_iff.mp (htop_cl ▸ TauCeti.closedLsCategoryCount_mono (subset_univ A))
    have hlsU : TauCeti.lsCategoryCount M univ = ⊤ :=
      top_le_iff.mp (hls ▸ TauCeti.lsCategoryCount_mono (subset_univ A))
    exact ⟨univ, isOpen_univ, subset_univ A, hclU.trans htop_cl.symm, hlsU⟩
  | coe n =>
    obtain ⟨c⟩ := TauCeti.nonempty_lsCategoricalCover_of_lsCategoryCount_eq hls
    have hpt (x : A) : ∃ (i : Fin n) (V : Set M),
        IsOpen V ∧ x.1 ∈ V ∧ closure V ⊆ (c.opens i : Set M) := by
      obtain ⟨i, hi⟩ := mem_iUnion.mp (c.subset_iUnion x.2)
      obtain ⟨V, hVo, hxV, hclV⟩ := (isCompact_singleton (x := x.1)).exists_isOpen_closure_subset
        ((c.opens i).isOpen.mem_nhdsSet.mpr (singleton_subset_iff.mpr hi))
      exact ⟨i, V, hVo, hxV (mem_singleton _), hclV⟩
    choose idx V hVo hxV hclV using hpt
    obtain ⟨s, hs⟩ := hA.elim_finite_subcover (fun x : A ↦ V x) (fun x ↦ hVo x)
      fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩
    let U : Set M := ⋃ x ∈ s, V x
    let F : Fin n → Closeds M := fun i ↦
      ⟨⋃ (x ∈ s) (_ : idx x = i), closure (V x),
        isClosed_biUnion_finset fun x _ ↦ isClosed_iUnion_of_finite fun _ ↦ isClosed_closure⟩
    have hFU (i : Fin n) : (F i : Set M) ⊆ (c.opens i : Set M) := by
      rintro m hm
      simp only [F, Closeds.coe_mk, mem_iUnion, exists_prop] at hm
      obtain ⟨x, _, rfl, hxcl⟩ := hm
      exact hclV x hxcl
    have hUcov : U ⊆ ⋃ i, (F i : Set M) := iUnion₂_subset fun x hx ↦
      subset_iUnion_of_subset (idx x) <| subset_iUnion₂_of_subset x hx <|
        subset_iUnion_of_subset rfl subset_closure
    have hnull (i : Fin n) : (subtypeVal (F i : Set M)).Nullhomotopic :=
      (c.nullhomotopic i).comp_left ⟨Set.inclusion (hFU i), continuous_inclusion (hFU i)⟩
    have hcl_U_le : TauCeti.closedLsCategoryCount M U ≤ n :=
      (TauCeti.ClosedLSCategoricalCover.mk F hUcov hnull).closedLsCategoryCount_le
    have hcl_eq : TauCeti.closedLsCategoryCount M U = TauCeti.closedLsCategoryCount M A :=
      le_antisymm (hcl_U_le.trans (by
        rw [hM.closedLsCategoryCount_eq_lsCategoryCount hA, hls]))
        (TauCeti.closedLsCategoryCount_mono hs)
    have hls_eq : TauCeti.lsCategoryCount M U = n :=
      le_antisymm
        ((hM.lsCategoryCount_le_closedLsCategoryCount U).trans
          (hcl_eq.trans (hM.closedLsCategoryCount_eq_lsCategoryCount hA) |>.trans hls).le)
        (hls ▸ TauCeti.lsCategoryCount_mono hs)
    exact ⟨U, isOpen_biUnion fun x _ ↦ hVo x, hs, hcl_eq, hls_eq⟩

/-- **Hausdorff-metric upper-semicontinuity (metric ANR open domain)**: if `D` is an open
metrizable ANR in a metric space `X` and `Aₙ → A` in `NonemptyCompacts X` with `A ⊆ D`, then
eventually `Aₙ ⊆ D` and `closedLsCategoryCount D (Subtype.val ⁻¹' Aₙ) ≤
closedLsCategoryCount D (Subtype.val ⁻¹' A)`. -/
theorem IsAbsoluteNeighborhoodRetractForMetrizable.eventually_closedLsCategoryCount_le_of_tendsto
    {X : Type*} [MetricSpace X] {D : Set X} (hD_open : IsOpen D)
    (hD_anr : IsAbsoluteNeighborhoodRetractForMetrizable ↥D)
    {A_seq : ℕ → NonemptyCompacts X} {A : NonemptyCompacts X}
    (h_tend : Tendsto A_seq atTop (𝓝 A)) (hA_sub : (A : Set X) ⊆ D) :
    ∃ N : ℕ, ∀ n ≥ N, (A_seq n : Set X) ⊆ D ∧
      TauCeti.closedLsCategoryCount D (Subtype.val ⁻¹' (A_seq n : Set X)) ≤
        TauCeti.closedLsCategoryCount D (Subtype.val ⁻¹' (A : Set X)) := by
  have hK : IsCompact ((Subtype.val : D → X) ⁻¹' (A : Set X)) := by
    rw [IsInducing.subtypeVal.isCompact_iff,
      image_preimage_eq_of_subset (hA_sub.trans Subtype.range_coe.superset)]
    exact A.isCompact
  obtain ⟨U, hU_open, hKU, hcl_eq, -⟩ := hD_anr.exists_isOpen_superset_closedLsCategoryCount_eq hK
  let W : Set X := Subtype.val '' U
  have hW_open : IsOpen W := hD_open.isOpenMap_subtype_val _ hU_open
  have hWD : W ⊆ D := by rintro _ ⟨u, -, rfl⟩; exact u.2
  have hAW : (A : Set X) ⊆ W := fun x hx ↦
    ⟨⟨x, hA_sub hx⟩, hKU (by simpa using hx), rfl⟩
  have hW_pre : (Subtype.val : D → X) ⁻¹' W = U :=
    preimage_image_eq U Subtype.val_injective
  rcases Wᶜ.eq_empty_or_nonempty with hWc | hWc_ne
  · refine ⟨0, fun n _ ↦ ?_⟩
    have hAnW : (A_seq n : Set X) ⊆ W := fun x _ ↦ by
      by_contra hxW
      have : x ∈ (∅ : Set X) := hWc ▸ hxW
      exact this
    have hAnU : (Subtype.val : D → X) ⁻¹' (A_seq n : Set X) ⊆ U := by
      rw [← hW_pre]; exact preimage_mono hAnW
    exact ⟨hAnW.trans hWD, (TauCeti.closedLsCategoryCount_mono hAnU).trans_eq hcl_eq⟩
  · obtain ⟨ε, hε_pos, hε⟩ := exists_pos_forall_lt_edist A.isCompact hW_open.isClosed_compl
      (disjoint_compl_right_iff_subset.mpr hAW)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp h_tend) (ε : ℝ) (NNReal.coe_pos.mpr hε_pos)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hfin : hausdorffEDist (A_seq n : Set X) (A : Set X) ≠ ⊤ :=
      hausdorffEDist_ne_top_of_nonempty_of_bounded (A_seq n).nonempty A.nonempty
        (A_seq n).isCompact.isBounded A.isCompact.isBounded
    have hdist_lt : hausdorffDist (A_seq n : Set X) (A : Set X) < ε := by
      simpa [NonemptyCompacts.dist_eq] using hN n hn
    have hAnW : (A_seq n : Set X) ⊆ W := fun y hy ↦ by
      obtain ⟨x, hxA, hyx⟩ := exists_dist_lt_of_hausdorffDist_lt hy hdist_lt hfin
      by_contra hyW
      have hlt : (ε : ℝ≥0∞) < edist x y := hε x hxA y hyW
      have hle : edist x y ≤ (ε : ℝ≥0∞) := by
        rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal (by linarith [dist_comm x y ▸ hyx])
      exact absurd hlt hle.not_gt
    have hAnU : (Subtype.val : D → X) ⁻¹' (A_seq n : Set X) ⊆ U := by
      rw [← hW_pre]; exact preimage_mono hAnW
    exact ⟨hAnW.trans hWD, (TauCeti.closedLsCategoryCount_mono hAnU).trans_eq hcl_eq⟩

end TopologicalSpace

namespace TauCeti

/-- **Hausdorff-metric upper-semicontinuity in open subsets of normed spaces**: if `D` is open in a
real normed space `X`, `Aₙ → A` in `NonemptyCompacts X` with `A ⊆ D`, and
`j ≤ closedLsCategoryCount D (Subtype.val ⁻¹' Aₙ)` for all `n`, then
`j ≤ closedLsCategoryCount D (Subtype.val ⁻¹' A)`. -/
theorem le_closedLsCategoryCount_of_tendsto_nonemptyCompacts {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {D : Set X} (hD_open : IsOpen D) {A_seq : ℕ → NonemptyCompacts X}
    {A : NonemptyCompacts X} (h_tend : Tendsto A_seq atTop (𝓝 A)) (hA_sub : (A : Set X) ⊆ D)
    {j : ℕ∞} (hj : ∀ n, j ≤ closedLsCategoryCount D (Subtype.val ⁻¹' (A_seq n : Set X))) :
    j ≤ closedLsCategoryCount D (Subtype.val ⁻¹' (A : Set X)) := by
  have hX_anr : IsAbsoluteNeighborhoodRetractForMetrizable X :=
    (isAbsoluteNeighborhoodRetractForMetrizable_of_convex (convex_univ : Convex ℝ (univ : Set X)))
      |>.of_homeomorph (Homeomorph.Set.univ X)
  have hD_anr : IsAbsoluteNeighborhoodRetractForMetrizable ↥D :=
    hD_open.isAbsoluteNeighborhoodRetractForMetrizable hX_anr
  obtain ⟨N, hN⟩ := hD_anr.eventually_closedLsCategoryCount_le_of_tendsto hD_open h_tend hA_sub
  exact (hj N).trans (hN N le_rfl).2

/-! ### 4. ANR Property for Spheres and Domain-Authentic Witnesses -/

/-- The unit sphere `Metric.sphere (0 : E) 1` of any real normed space `E` is a metrizable ANR. -/
theorem isAbsoluteNeighborhoodRetractForMetrizable_sphere {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] : IsAbsoluteNeighborhoodRetractForMetrizable (sphere (0 : E) 1) := by
  have hE_anr : IsAbsoluteNeighborhoodRetractForMetrizable E :=
    (isAbsoluteNeighborhoodRetractForMetrizable_of_convex (convex_univ : Convex ℝ (univ : Set E)))
      |>.of_homeomorph (Homeomorph.Set.univ E)
  have hne0_anr : IsAbsoluteNeighborhoodRetractForMetrizable ↥{x : E | x ≠ 0} :=
    isOpen_ne.isAbsoluteNeighborhoodRetractForMetrizable hE_anr
  let i : C(sphere (0 : E) 1, {x : E | x ≠ 0}) :=
    ⟨fun x ↦ ⟨x.1, norm_ne_zero_iff.mp (by simp)⟩, continuous_subtype_val.subtype_mk _⟩
  let r : C({x : E | x ≠ 0}, sphere (0 : E) 1) :=
    ⟨fun x ↦ ⟨‖x.1‖⁻¹ • x.1, by
      simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr x.2)]⟩,
      (((continuous_norm.comp continuous_subtype_val).inv₀
        fun x ↦ norm_ne_zero_iff.mpr x.2).smul continuous_subtype_val).subtype_mk
        fun x ↦ by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr x.2)]⟩
  have hret : IsRetract (sphere (0 : E) 1) {x : E | x ≠ 0} :=
    ⟨i, r, ContinuousMap.ext fun x ↦ Subtype.ext (by simp [i, r])⟩
  exact hne0_anr.of_retract hret

/-- The unit sphere of any nontrivial finite-dimensional real normed space has closed LS category
count `2`. -/
@[simp]
theorem closedLsCategoryCount_univ_sphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] :
    closedLsCategoryCount (sphere (0 : E) 1) univ = 2 := by
  have : CompactSpace (sphere (0 : E) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)
  rw [isAbsoluteNeighborhoodRetractForMetrizable_sphere.closedLsCategoryCount_eq_lsCategoryCount
    isCompact_univ, lsCategoryCount_univ_sphere]

/-- The topological circle `TopCat.sphere 1` has closed LS category count `2`. -/
@[simp]
theorem closedLsCategoryCount_univ_topCatSphere_one.{u} :
    closedLsCategoryCount (TopCat.sphere.{u} 1) univ = 2 := by
  let e : TopCat.sphere.{u} 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    Homeomorph.ulift
  have he : closedLsCategoryCount (TopCat.sphere.{u} 1) univ =
      closedLsCategoryCount (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) univ := by
    rw [← Homeomorph.closedLsCategoryCount_image e univ, image_univ_of_surjective e.surjective]
  rw [he, closedLsCategoryCount_univ_sphere]

/-- The compact unit interval `unitInterval` has closed LS category count `1`. -/
@[simp]
theorem closedLsCategoryCount_univ_unitInterval :
    closedLsCategoryCount I univ = 1 :=
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  closedLsCategoryCount_univ_of_contractibleSpace

/-- Separating nontrivial witnesses for `closedLsCategoryCount`: `unitInterval` is nontrivial with
count `1`, while `TopCat.sphere 1` is nontrivial with count `2`. -/
theorem exists_nontrivial_closedLsCategoryCount_witnesses :
    ∃ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y),
      Nontrivial X ∧ Nontrivial Y ∧
        closedLsCategoryCount X univ = 1 ∧ closedLsCategoryCount Y univ = 2 := by
  obtain ⟨p, hp⟩ := (NormedSpace.sphere_nonempty
    (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := (1 : ℝ))).mpr zero_le_one
  refine ⟨I, TopCat.sphere.{0} 1, inferInstance, inferInstance, inferInstance,
    ⟨⟨ULift.up ⟨p, hp⟩, ULift.up ⟨-p, by simpa using hp⟩, fun h ↦ ?_⟩⟩,
    closedLsCategoryCount_univ_unitInterval, closedLsCategoryCount_univ_topCatSphere_one⟩
  have h0 : p = -p := congrArg (fun q ↦ (q.down : EuclideanSpace ℝ (Fin 2))) h
  exact (ne_neg_of_mem_unit_sphere ℝ ⟨p, hp⟩) (Subtype.ext h0)

end TauCeti

