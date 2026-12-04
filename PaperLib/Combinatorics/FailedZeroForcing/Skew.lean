module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Order.WithBot
import Mathlib.Tactic.FinCases

/-!
# Skew Zero Forcing and Failed Skew Zero Forcing Numbers

Foundational theory of skew zero forcing, skew-stalled vertex sets, failed skew zero forcing sets,
and the failed skew zero forcing number $F^{-}(G)$ on simple graphs, introduced by the IMA--ISU
research group (2010) and Ansill--Jacob--Penzellna--Saavedra (2016).

Unlike standard zero forcing, in skew zero forcing an uncolored vertex may also force its unique
uncolored neighbor. Consequently, the empty set can itself skew-force all vertices of a graph (for
instance in $K_2$ or $P_4$), so we model the failed skew zero forcing number as a `WithBot ℕ`,
taking value `⊥` when no failed skew zero forcing set exists and `(k : WithBot ℕ)` when the largest
failed skew zero forcing set has cardinality `k`.

## Main declarations

- **Skew forcing step and closure**: `SimpleGraph.SkewZeroForces`,
  `SimpleGraph.skewZeroForcingStep`, `SimpleGraph.skewZeroForcingClosure`,
  `SimpleGraph.skewZeroForcingStep_iterate_natCard_eq_skewZeroForcingClosure`,
  `SimpleGraph.skewZeroForcingClosure_idem`.
- **Forcing, failed, and stalled sets**: `SimpleGraph.IsSkewZeroForcingSet`,
  `SimpleGraph.IsFailedSkewZeroForcingSet`, `SimpleGraph.IsStalledSkewZeroForcingSet`,
  `SimpleGraph.IsProperStalledSkewZeroForcingSet`,
  `SimpleGraph.isStalledSkewZeroForcingSet_iff_two_uncolored_neighbors`,
  `SimpleGraph.isStalledSkewZeroForcingSet_iff_skewZeroForcingClosure_eq`,
  `SimpleGraph.isStalledSkewZeroForcingSet_skewZeroForcingClosure`.
- **Failed skew zero forcing number**: `SimpleGraph.failedSkewZeroForcingNumber`,
  `SimpleGraph.IsMaximumFailedSkewZeroForcingSet`,
  `SimpleGraph.failedSkewZeroForcingNumber_eq_bot_iff`,
  `SimpleGraph.failedSkewZeroForcingNumber_eq_zero_iff`,
  `SimpleGraph.failedSkewZeroForcingNumber_eq_one_iff`,
  `SimpleGraph.coe_le_failedSkewZeroForcingNumber_iff`,
  `SimpleGraph.failedSkewZeroForcingNumber_le_coe_iff`,
  `SimpleGraph.Iso.failedSkewZeroForcingNumber_eq`.
- **Structural propagation and components**:
  `SimpleGraph.IsStalledSkewZeroForcingSet.mem_iff_of_degree_eq_two`,
  `SimpleGraph.IsStalledSkewZeroForcingSet.union_of_closed_adj`,
  `SimpleGraph.failedSkewZeroForcingNumber_bot_fin_one`,
  `SimpleGraph.failedSkewZeroForcingNumber_completeGraph_fin_two`.
-/

public section

namespace SimpleGraph

section SkewForcing

variable {V W : Type*}

/-- Vertex `u` **skew zero forces** vertex `v` from colored set `S` in `G` if `v` is the unique
neighbor of `u` outside `S` (whether or not `u` itself belongs to `S`). -/
def SkewZeroForces (G : SimpleGraph V) (S : Set V) (u v : V) : Prop :=
  v ∉ S ∧ G.Adj u v ∧ ∀ w, G.Adj u w → w ∉ S → w = v

lemma skewZeroForces_def (G : SimpleGraph V) (S : Set V) (u v : V) :
    G.SkewZeroForces S u v = (v ∉ S ∧ G.Adj u v ∧ ∀ w, G.Adj u w → w ∉ S → w = v) := by
  unfold SkewZeroForces; rfl

@[simp]
lemma skewZeroForces_iff (G : SimpleGraph V) (S : Set V) (u v : V) :
    G.SkewZeroForces S u v ↔ v ∉ S ∧ G.Adj u v ∧ ∀ w, G.Adj u w → w ∉ S → w = v := by
  unfold SkewZeroForces; rfl

/-- `u` skew zero forces `v` from `S` iff `G.neighborSet u \ S = {v}`. -/
theorem skewZeroForces_iff_neighborSet_sdiff_eq_singleton (G : SimpleGraph V) (S : Set V)
    (u v : V) :
    G.SkewZeroForces S u v ↔ G.neighborSet u \ S = {v} := by
  rw [skewZeroForces_iff, Set.ext_iff]
  constructor
  · rintro ⟨hvS, huv, huniq⟩ w
    simp only [Set.mem_sdiff, mem_neighborSet, Set.mem_singleton_iff]
    exact ⟨fun ⟨huw, hwS⟩ ↦ huniq w huw hwS, fun h ↦ h ▸ ⟨huv, hvS⟩⟩
  · intro h
    have hv := (h v).mpr rfl
    simp only [Set.mem_sdiff, mem_neighborSet] at hv
    refine ⟨hv.2, hv.1, fun w huw hwS ↦ ?_⟩
    exact (h w).mp ⟨huw, hwS⟩

/-- A vertex can skew zero force at most one target from a given colored set `S`. -/
lemma SkewZeroForces.unique_target {G : SimpleGraph V} {S : Set V} {u v w : V}
    (hv : G.SkewZeroForces S u v) (hw : G.SkewZeroForces S u w) : v = w :=
  hw.2.2 v hv.2.1 hv.1

/-- Graph isomorphisms preserve and reflect the skew zero forcing relation. -/
lemma Iso.skewZeroForces_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (S : Set V) (u v : V) :
    H.SkewZeroForces (e '' S) (e u) (e v) ↔ G.SkewZeroForces S u v := by
  simp only [SimpleGraph.skewZeroForces_iff, e.injective.mem_set_image, e.map_rel_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h w huw hwS ↦ ?_, fun h w huw hwS ↦ ?_⟩
  · exact e.injective (h (e w) (e.map_rel_iff.mpr huw) (by simpa [e.injective.mem_set_image]))
  · obtain ⟨w', rfl⟩ := e.surjective w
    exact congrArg e (h w' (e.map_rel_iff.mp huw) (by simpa [e.injective.mem_set_image] using hwS))

/-- One synchronous round of the skew zero forcing color-change rule on `G` starting from `S`. -/
def skewZeroForcingStep (G : SimpleGraph V) (S : Set V) : Set V :=
  S ∪ {v : V | ∃ u, G.SkewZeroForces S u v}

lemma skewZeroForcingStep_def (G : SimpleGraph V) (S : Set V) :
    G.skewZeroForcingStep S = S ∪ {v : V | ∃ u, G.SkewZeroForces S u v} := by
  unfold skewZeroForcingStep; rfl

@[simp]
lemma mem_skewZeroForcingStep (G : SimpleGraph V) (S : Set V) (v : V) :
    v ∈ G.skewZeroForcingStep S ↔ v ∈ S ∨ ∃ u, G.SkewZeroForces S u v := by
  unfold skewZeroForcingStep; rfl

/-- One skew forcing step never removes colored vertices. -/
lemma subset_skewZeroForcingStep (G : SimpleGraph V) (S : Set V) :
    S ⊆ G.skewZeroForcingStep S :=
  Set.subset_union_left

/-- The skew forcing step operator is monotone in the colored set. -/
lemma skewZeroForcingStep_mono {G : SimpleGraph V} {S T : Set V} (hST : S ⊆ T) :
    G.skewZeroForcingStep S ⊆ G.skewZeroForcingStep T := by
  intro v hv
  rcases (G.mem_skewZeroForcingStep S v).mp hv with hvS | ⟨u, _, huv, huniq⟩
  · exact (G.mem_skewZeroForcingStep T v).mpr (Or.inl (hST hvS))
  · rw [G.mem_skewZeroForcingStep]
    by_cases hvT : v ∈ T
    · exact Or.inl hvT
    · exact Or.inr ⟨u, hvT, huv, fun w huw hwT ↦ huniq w huw (fun hwS ↦ hwT (hST hwS))⟩

/-- Graph isomorphisms commute with one skew forcing step. -/
lemma Iso.image_skewZeroForcingStep {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (S : Set V) :
    e '' G.skewZeroForcingStep S = H.skewZeroForcingStep (e '' S) := by
  ext y
  obtain ⟨v, rfl⟩ := e.surjective y
  simp only [Set.mem_image, mem_skewZeroForcingStep, e.injective.eq_iff, exists_eq_right]
  refine or_congr Iff.rfl ⟨fun ⟨u, hf⟩ ↦ ⟨e u, (e.skewZeroForces_iff S u v).mpr hf⟩, ?_⟩
  rintro ⟨u', hf⟩
  obtain ⟨u, rfl⟩ := e.surjective u'
  exact ⟨u, (e.skewZeroForces_iff S u v).mp hf⟩

/-- The **skew zero forcing closure** of `S` in `G` is the union of all finite iterates of
`G.skewZeroForcingStep` starting from `S`. -/
def skewZeroForcingClosure (G : SimpleGraph V) (S : Set V) : Set V :=
  ⋃ n : ℕ, (G.skewZeroForcingStep)^[n] S

lemma skewZeroForcingClosure_def (G : SimpleGraph V) (S : Set V) :
    G.skewZeroForcingClosure S = ⋃ n : ℕ, (G.skewZeroForcingStep)^[n] S := by
  unfold skewZeroForcingClosure; rfl

@[simp]
lemma mem_skewZeroForcingClosure (G : SimpleGraph V) (S : Set V) (v : V) :
    v ∈ G.skewZeroForcingClosure S ↔ ∃ n : ℕ, v ∈ (G.skewZeroForcingStep)^[n] S := by
  rw [skewZeroForcingClosure_def]
  exact Set.mem_iUnion

/-- Every vertex set is contained in its skew zero forcing closure. -/
lemma subset_skewZeroForcingClosure (G : SimpleGraph V) (S : Set V) :
    S ⊆ G.skewZeroForcingClosure S :=
  fun v hv ↦ (G.mem_skewZeroForcingClosure S v).mpr ⟨0, hv⟩

/-- The iterates of `skewZeroForcingStep` are monotone in the iteration count. -/
lemma skewZeroForcingStep_iterate_mono_nat (G : SimpleGraph V) (S : Set V) {m n : ℕ}
    (hmn : m ≤ n) :
    (G.skewZeroForcingStep)^[m] S ⊆ (G.skewZeroForcingStep)^[n] S := by
  induction hmn with
  | refl => exact Set.Subset.rfl
  | step _ ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (G.subset_skewZeroForcingStep _)

/-- The iterates of `skewZeroForcingStep` are monotone in the initial colored set. -/
lemma skewZeroForcingStep_iterate_mono {G : SimpleGraph V} {S T : Set V} (hST : S ⊆ T) (n : ℕ) :
    (G.skewZeroForcingStep)^[n] S ⊆ (G.skewZeroForcingStep)^[n] T := by
  induction n with
  | zero => exact hST
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact G.skewZeroForcingStep_mono ih

/-- The skew zero forcing closure is monotone in the initial colored set. -/
lemma skewZeroForcingClosure_mono {G : SimpleGraph V} {S T : Set V} (hST : S ⊆ T) :
    G.skewZeroForcingClosure S ⊆ G.skewZeroForcingClosure T := by
  intro v hv
  obtain ⟨n, hvn⟩ := (G.mem_skewZeroForcingClosure S v).mp hv
  exact (G.mem_skewZeroForcingClosure T v).mpr ⟨n, G.skewZeroForcingStep_iterate_mono hST n hvn⟩

/-- One skew forcing step is contained in the skew zero forcing closure. -/
lemma skewZeroForcingStep_subset_skewZeroForcingClosure (G : SimpleGraph V) (S : Set V) :
    G.skewZeroForcingStep S ⊆ G.skewZeroForcingClosure S :=
  fun v hv ↦ (G.mem_skewZeroForcingClosure S v).mpr ⟨1, hv⟩

@[simp]
lemma skewZeroForcingClosure_univ (G : SimpleGraph V) :
    G.skewZeroForcingClosure Set.univ = Set.univ :=
  Set.eq_univ_of_univ_subset (G.subset_skewZeroForcingClosure Set.univ)

/-- On a finite vertex type, the skew forcing process stabilizes within `Nat.card V` steps. -/
theorem skewZeroForcingStep_iterate_natCard_eq_skewZeroForcingClosure [Finite V]
    (G : SimpleGraph V) (S : Set V) :
    (G.skewZeroForcingStep)^[Nat.card V] S = G.skewZeroForcingClosure S := by
  have hfix : ∃ k ≤ Nat.card V,
      (G.skewZeroForcingStep)^[k + 1] S = (G.skewZeroForcingStep)^[k] S := by
    by_contra h
    push Not at h
    have hstrict : ∀ k ≤ Nat.card V + 1, k ≤ ((G.skewZeroForcingStep)^[k] S).ncard := by
      intro k hk
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        have hk' : k ≤ Nat.card V := Nat.le_of_succ_le_succ hk
        have hsub : (G.skewZeroForcingStep)^[k] S ⊆ (G.skewZeroForcingStep)^[k + 1] S := by
          rw [Function.iterate_succ_apply']
          exact G.subset_skewZeroForcingStep _
        have hssub : (G.skewZeroForcingStep)^[k] S ⊂ (G.skewZeroForcingStep)^[k + 1] S :=
          hsub.ssubset_of_ne (Ne.symm (h k hk'))
        have hlt := Set.ncard_lt_ncard hssub (Set.toFinite _)
        exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (ih (Nat.le_succ_of_le hk')) hlt)
    have hcard := hstrict (Nat.card V + 1) le_rfl
    have hle : ((G.skewZeroForcingStep)^[Nat.card V + 1] S).ncard ≤ Nat.card V := by
      simpa [Set.ncard_univ] using
        Set.ncard_le_ncard (Set.subset_univ ((G.skewZeroForcingStep)^[Nat.card V + 1] S))
          (Set.toFinite Set.univ)
    omega
  obtain ⟨k, hk, hstab⟩ := hfix
  have hconst : ∀ m, k ≤ m → (G.skewZeroForcingStep)^[m] S = (G.skewZeroForcingStep)^[k] S := by
    intro m hm
    induction hm with
    | refl => rfl
    | @step m _ ih =>
      calc
        (G.skewZeroForcingStep)^[m + 1] S
            = G.skewZeroForcingStep ((G.skewZeroForcingStep)^[m] S) :=
          Function.iterate_succ_apply' G.skewZeroForcingStep m S
        _ = G.skewZeroForcingStep ((G.skewZeroForcingStep)^[k] S) := by rw [ih]
        _ = (G.skewZeroForcingStep)^[k + 1] S :=
          (Function.iterate_succ_apply' G.skewZeroForcingStep k S).symm
        _ = (G.skewZeroForcingStep)^[k] S := hstab
  apply Set.Subset.antisymm
  · exact fun v hv ↦ (G.mem_skewZeroForcingClosure S v).mpr ⟨Nat.card V, hv⟩
  · intro v hv
    obtain ⟨n, hvn⟩ := (G.mem_skewZeroForcingClosure S v).mp hv
    rw [hconst (Nat.card V) hk]
    by_cases hnk : n ≤ k
    · exact G.skewZeroForcingStep_iterate_mono_nat S hnk hvn
    · rw [← hconst n (Nat.le_of_not_ge hnk)]
      exact hvn

/-- On a finite vertex type, the skew zero forcing closure is a fixed point of
`skewZeroForcingStep`. -/
theorem skewZeroForcingStep_skewZeroForcingClosure [Finite V] (G : SimpleGraph V) (S : Set V) :
    G.skewZeroForcingStep (G.skewZeroForcingClosure S) = G.skewZeroForcingClosure S := by
  apply Set.Subset.antisymm _ (G.subset_skewZeroForcingStep _)
  intro v hv
  rw [← G.skewZeroForcingStep_iterate_natCard_eq_skewZeroForcingClosure S] at hv
  exact (G.mem_skewZeroForcingClosure S v).mpr ⟨Nat.card V + 1, by
    rw [Function.iterate_succ_apply']; exact hv⟩

/-- On a finite vertex type, `skewZeroForcingClosure` is idempotent. -/
@[simp]
theorem skewZeroForcingClosure_idem [Finite V] (G : SimpleGraph V) (S : Set V) :
    G.skewZeroForcingClosure (G.skewZeroForcingClosure S) = G.skewZeroForcingClosure S := by
  have hiter : ∀ n,
      (G.skewZeroForcingStep)^[n] (G.skewZeroForcingClosure S) = G.skewZeroForcingClosure S := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, G.skewZeroForcingStep_skewZeroForcingClosure]
  apply Set.Subset.antisymm _ (G.subset_skewZeroForcingClosure _)
  intro v hv
  obtain ⟨n, hvn⟩ := (G.mem_skewZeroForcingClosure _ v).mp hv
  rwa [hiter n] at hvn

/-- Graph isomorphisms commute with the skew zero forcing closure. -/
lemma Iso.image_skewZeroForcingClosure {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (S : Set V) :
    e '' G.skewZeroForcingClosure S = H.skewZeroForcingClosure (e '' S) := by
  have hiter : ∀ n, e '' (G.skewZeroForcingStep)^[n] S = (H.skewZeroForcingStep)^[n] (e '' S) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        e.image_skewZeroForcingStep, ih]
  ext y
  simp only [Set.mem_image, mem_skewZeroForcingClosure]
  constructor
  · rintro ⟨v, ⟨n, hvn⟩, rfl⟩
    exact ⟨n, hiter n ▸ ⟨v, hvn, rfl⟩⟩
  · rintro ⟨n, hyn⟩
    rw [← hiter n] at hyn
    obtain ⟨v, hvn, rfl⟩ := hyn
    exact ⟨v, ⟨n, hvn⟩, rfl⟩

/-- A vertex subset `S` is a **skew zero forcing set** of `G` if its skew zero forcing closure is
all of `Set.univ`. -/
def IsSkewZeroForcingSet (G : SimpleGraph V) (S : Set V) : Prop :=
  G.skewZeroForcingClosure S = Set.univ

lemma isSkewZeroForcingSet_def (G : SimpleGraph V) (S : Set V) :
    G.IsSkewZeroForcingSet S = (G.skewZeroForcingClosure S = Set.univ) := by
  unfold IsSkewZeroForcingSet; rfl

@[simp]
lemma isSkewZeroForcingSet_iff (G : SimpleGraph V) (S : Set V) :
    G.IsSkewZeroForcingSet S ↔ G.skewZeroForcingClosure S = Set.univ := by
  unfold IsSkewZeroForcingSet; rfl

lemma isSkewZeroForcingSet_univ (G : SimpleGraph V) : G.IsSkewZeroForcingSet Set.univ :=
  G.skewZeroForcingClosure_univ

/-- Every superset of a skew zero forcing set is a skew zero forcing set. -/
lemma IsSkewZeroForcingSet.mono {G : SimpleGraph V} {S T : Set V}
    (hS : G.IsSkewZeroForcingSet S) (hST : S ⊆ T) : G.IsSkewZeroForcingSet T :=
  Set.eq_univ_of_univ_subset (hS ▸ G.skewZeroForcingClosure_mono hST)

/-- Graph isomorphisms preserve and reflect skew zero forcing sets. -/
lemma Iso.isSkewZeroForcingSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (S : Set V) :
    H.IsSkewZeroForcingSet (e '' S) ↔ G.IsSkewZeroForcingSet S := by
  rw [isSkewZeroForcingSet_iff, isSkewZeroForcingSet_iff, ← e.image_skewZeroForcingClosure]
  constructor
  · intro h
    ext v
    have hv : e v ∈ e '' G.skewZeroForcingClosure S := h.symm ▸ Set.mem_univ (e v)
    simpa [e.injective.mem_set_image] using hv
  · intro h
    rw [h, Set.image_univ, e.surjective.range_eq]

/-- A vertex subset `S` is a **failed skew zero forcing set** if it is not a skew zero forcing
set. -/
def IsFailedSkewZeroForcingSet (G : SimpleGraph V) (S : Set V) : Prop :=
  ¬ G.IsSkewZeroForcingSet S

lemma isFailedSkewZeroForcingSet_def (G : SimpleGraph V) (S : Set V) :
    G.IsFailedSkewZeroForcingSet S = ¬ G.IsSkewZeroForcingSet S := by
  unfold IsFailedSkewZeroForcingSet; rfl

@[simp]
lemma isFailedSkewZeroForcingSet_iff (G : SimpleGraph V) (S : Set V) :
    G.IsFailedSkewZeroForcingSet S ↔ ¬ G.IsSkewZeroForcingSet S := by
  unfold IsFailedSkewZeroForcingSet; rfl

/-- Every subset of a failed skew zero forcing set is a failed skew zero forcing set. -/
lemma IsFailedSkewZeroForcingSet.anti {G : SimpleGraph V} {S T : Set V}
    (hS : G.IsFailedSkewZeroForcingSet S) (hTS : T ⊆ S) : G.IsFailedSkewZeroForcingSet T :=
  fun hzf ↦ hS (hzf.mono hTS)

/-- Every failed skew zero forcing set is a proper subset of `Set.univ`. -/
lemma IsFailedSkewZeroForcingSet.ne_univ {G : SimpleGraph V} {S : Set V}
    (hS : G.IsFailedSkewZeroForcingSet S) : S ≠ Set.univ :=
  fun h ↦ hS (h ▸ G.isSkewZeroForcingSet_univ)

/-- On a finite vertex type, the skew zero forcing closure of a failed skew zero forcing set is
again a failed skew zero forcing set. -/
lemma IsFailedSkewZeroForcingSet.skewZeroForcingClosure [Finite V] {G : SimpleGraph V} {S : Set V}
    (hS : G.IsFailedSkewZeroForcingSet S) :
    G.IsFailedSkewZeroForcingSet (G.skewZeroForcingClosure S) := by
  rwa [isFailedSkewZeroForcingSet_iff, isSkewZeroForcingSet_iff, G.skewZeroForcingClosure_idem]

/-- Graph isomorphisms preserve and reflect failed skew zero forcing sets. -/
lemma Iso.isFailedSkewZeroForcingSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (S : Set V) :
    H.IsFailedSkewZeroForcingSet (e '' S) ↔ G.IsFailedSkewZeroForcingSet S :=
  not_congr (e.isSkewZeroForcingSet_image_iff S)

/-- A vertex subset `S` is **skew-stalled** if one synchronous skew forcing round adds no new
vertices (`G.skewZeroForcingStep S = S`). -/
def IsStalledSkewZeroForcingSet (G : SimpleGraph V) (S : Set V) : Prop :=
  G.skewZeroForcingStep S = S

lemma isStalledSkewZeroForcingSet_def (G : SimpleGraph V) (S : Set V) :
    G.IsStalledSkewZeroForcingSet S = (G.skewZeroForcingStep S = S) := by
  unfold IsStalledSkewZeroForcingSet; rfl

lemma isStalledSkewZeroForcingSet_iff (G : SimpleGraph V) (S : Set V) :
    G.IsStalledSkewZeroForcingSet S ↔ G.skewZeroForcingStep S = S := by
  unfold IsStalledSkewZeroForcingSet; rfl

@[simp]
lemma isStalledSkewZeroForcingSet_univ (G : SimpleGraph V) :
    G.IsStalledSkewZeroForcingSet Set.univ :=
  Set.eq_univ_of_univ_subset (G.subset_skewZeroForcingStep Set.univ)

/-- `S` is skew-stalled iff no vertex in `G` can skew zero force another vertex from `S`. -/
theorem isStalledSkewZeroForcingSet_iff_forall_not_skewZeroForces (G : SimpleGraph V) (S : Set V) :
    G.IsStalledSkewZeroForcingSet S ↔ ∀ u v, ¬ G.SkewZeroForces S u v := by
  refine ⟨fun h u v hf ↦ hf.1 (h ▸ (G.mem_skewZeroForcingStep S v).mpr (Or.inr ⟨u, hf⟩)),
    fun h ↦ Set.Subset.antisymm (fun v hv ↦ ?_) (G.subset_skewZeroForcingStep S)⟩
  rcases (G.mem_skewZeroForcingStep S v).mp hv with hvS | ⟨u, hf⟩
  · exact hvS
  · exact (h u v hf).elim

/-- `S` is skew-stalled iff every vertex `u` in `G` (colored or uncolored) either has all of its
neighbors in `S` or has at least two distinct neighbors outside `S`. -/
theorem isStalledSkewZeroForcingSet_iff_two_uncolored_neighbors (G : SimpleGraph V) (S : Set V) :
    G.IsStalledSkewZeroForcingSet S ↔
      ∀ u : V, (∀ w, G.Adj u w → w ∈ S) ∨
        ∃ w₁ w₂, w₁ ≠ w₂ ∧ w₁ ∉ S ∧ w₂ ∉ S ∧ G.Adj u w₁ ∧ G.Adj u w₂ := by
  rw [isStalledSkewZeroForcingSet_iff_forall_not_skewZeroForces]
  refine ⟨fun h u ↦ ?_, fun h u v hf ↦ ?_⟩
  · by_cases hex : ∃ w₁, G.Adj u w₁ ∧ w₁ ∉ S
    · obtain ⟨w₁, haw₁, hw₁⟩ := hex
      have hnot := h u w₁
      simp only [skewZeroForces_iff, hw₁, haw₁, true_and, not_false_eq_true, not_forall] at hnot
      obtain ⟨w₂, haw₂, hw₂, hne⟩ := hnot
      exact Or.inr ⟨w₁, w₂, Ne.symm hne, hw₁, hw₂, haw₁, haw₂⟩
    · push Not at hex
      exact Or.inl hex
  · rcases h u with hall | ⟨w₁, w₂, hne, hw₁, hw₂, haw₁, haw₂⟩
    · exact hf.1 (hall v hf.2.1)
    · exact hne ((hf.2.2 w₁ haw₁ hw₁).trans (hf.2.2 w₂ haw₂ hw₂).symm)

/-- `S` is skew-stalled iff it equals its own skew zero forcing closure. -/
theorem isStalledSkewZeroForcingSet_iff_skewZeroForcingClosure_eq (G : SimpleGraph V) (S : Set V) :
    G.IsStalledSkewZeroForcingSet S ↔ G.skewZeroForcingClosure S = S := by
  constructor
  · intro h
    have hiter : ∀ n, (G.skewZeroForcingStep)^[n] S = S := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply', ih]
        exact h
    refine Set.Subset.antisymm (fun v hv ↦ ?_) (G.subset_skewZeroForcingClosure S)
    obtain ⟨n, hvn⟩ := (G.mem_skewZeroForcingClosure S v).mp hv
    rwa [hiter n] at hvn
  · intro h
    rw [isStalledSkewZeroForcingSet_iff]
    refine Set.Subset.antisymm ?_ (G.subset_skewZeroForcingStep S)
    exact (G.skewZeroForcingStep_subset_skewZeroForcingClosure S).trans h.le

/-- Every proper skew-stalled set is a failed skew zero forcing set. -/
lemma IsStalledSkewZeroForcingSet.isFailedSkewZeroForcingSet_of_ne_univ {G : SimpleGraph V}
    {S : Set V} (hS : G.IsStalledSkewZeroForcingSet S) (hne : S ≠ Set.univ) :
    G.IsFailedSkewZeroForcingSet S := by
  rw [isFailedSkewZeroForcingSet_iff, isSkewZeroForcingSet_iff,
    (G.isStalledSkewZeroForcingSet_iff_skewZeroForcingClosure_eq S).mp hS]
  exact hne

/-- On a finite vertex type, the skew zero forcing closure of any set is skew-stalled. -/
lemma isStalledSkewZeroForcingSet_skewZeroForcingClosure [Finite V] (G : SimpleGraph V)
    (S : Set V) :
    G.IsStalledSkewZeroForcingSet (G.skewZeroForcingClosure S) :=
  G.skewZeroForcingStep_skewZeroForcingClosure S

/-- Graph isomorphisms preserve and reflect skew-stalled sets. -/
lemma Iso.isStalledSkewZeroForcingSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (S : Set V) :
    H.IsStalledSkewZeroForcingSet (e '' S) ↔ G.IsStalledSkewZeroForcingSet S := by
  rw [isStalledSkewZeroForcingSet_iff, isStalledSkewZeroForcingSet_iff,
    ← e.image_skewZeroForcingStep]
  exact e.injective.image_injective.eq_iff

/-- A vertex subset `S` is a **proper skew-stalled set** if it is skew-stalled and not all of
`Set.univ`. -/
def IsProperStalledSkewZeroForcingSet (G : SimpleGraph V) (S : Set V) : Prop :=
  G.IsStalledSkewZeroForcingSet S ∧ S ≠ Set.univ

lemma isProperStalledSkewZeroForcingSet_def (G : SimpleGraph V) (S : Set V) :
    G.IsProperStalledSkewZeroForcingSet S = (G.IsStalledSkewZeroForcingSet S ∧ S ≠ Set.univ) := by
  unfold IsProperStalledSkewZeroForcingSet; rfl

lemma isProperStalledSkewZeroForcingSet_iff (G : SimpleGraph V) (S : Set V) :
    G.IsProperStalledSkewZeroForcingSet S ↔ G.IsStalledSkewZeroForcingSet S ∧ S ≠ Set.univ := by
  unfold IsProperStalledSkewZeroForcingSet; rfl

/-- Every proper skew-stalled set is a failed skew zero forcing set. -/
lemma IsProperStalledSkewZeroForcingSet.isFailedSkewZeroForcingSet {G : SimpleGraph V} {S : Set V}
    (hS : G.IsProperStalledSkewZeroForcingSet S) : G.IsFailedSkewZeroForcingSet S :=
  hS.1.isFailedSkewZeroForcingSet_of_ne_univ hS.2

/-- A set `S` is a skew zero forcing set iff every skew-stalled superset of `S` equals
`Set.univ`. -/
theorem isSkewZeroForcingSet_iff_forall_stalled_eq_univ [Finite V] (G : SimpleGraph V)
    (S : Set V) :
    G.IsSkewZeroForcingSet S ↔
      ∀ T : Set V, S ⊆ T → G.IsStalledSkewZeroForcingSet T → T = Set.univ := by
  constructor
  · intro hS T hST hT
    have hcl := G.skewZeroForcingClosure_mono hST
    rw [hS, (G.isStalledSkewZeroForcingSet_iff_skewZeroForcingClosure_eq T).mp hT] at hcl
    exact Set.eq_univ_of_univ_subset hcl
  · intro h
    exact h (G.skewZeroForcingClosure S) (G.subset_skewZeroForcingClosure S)
      (G.isStalledSkewZeroForcingSet_skewZeroForcingClosure S)

end SkewForcing

section FailedSkewNumber

variable {V W : Type*}

/-- The **failed skew zero forcing number** `F⁻(G)` of `G`, taking value `⊥` in `WithBot ℕ` if
no failed skew zero forcing set exists (i.e. `∅` skew-forces `G`), and `(k : WithBot ℕ)` where `k`
is the supremum of cardinalities of failed skew zero forcing sets otherwise. -/
noncomputable def failedSkewZeroForcingNumber (G : SimpleGraph V) : WithBot ℕ :=
  @ite (WithBot ℕ) (∃ S : Set V, G.IsFailedSkewZeroForcingSet S) (Classical.propDecidable _)
    ((sSup {k : ℕ | ∃ S : Set V, G.IsFailedSkewZeroForcingSet S ∧ S.ncard = k} : ℕ) : WithBot ℕ)
    ⊥

lemma failedSkewZeroForcingNumber_def (G : SimpleGraph V) :
    G.failedSkewZeroForcingNumber =
      @ite (WithBot ℕ) (∃ S : Set V, G.IsFailedSkewZeroForcingSet S) (Classical.propDecidable _)
        ((sSup {k : ℕ | ∃ S : Set V, G.IsFailedSkewZeroForcingSet S ∧ S.ncard = k} : ℕ) :
          WithBot ℕ)
        ⊥ := by
  unfold failedSkewZeroForcingNumber; rfl

/-- On a finite vertex type, the set of cardinalities of failed skew zero forcing sets is bounded
above by `Nat.card V`. -/
lemma bddAbove_failedSkewZeroForcing_ncard [Finite V] (G : SimpleGraph V) :
    BddAbove {k : ℕ | ∃ S : Set V, G.IsFailedSkewZeroForcingSet S ∧ S.ncard = k} := by
  refine ⟨Nat.card V, ?_⟩
  rintro k ⟨S, _, rfl⟩
  simpa [Set.ncard_univ] using Set.ncard_le_ncard (Set.subset_univ S) (Set.toFinite Set.univ)

/-- `F⁻(G) = ⊥` iff `G` has no failed skew zero forcing set (equivalently `∅` skew-forces `G`). -/
@[simp]
theorem failedSkewZeroForcingNumber_eq_bot_iff (G : SimpleGraph V) :
    G.failedSkewZeroForcingNumber = ⊥ ↔ G.IsSkewZeroForcingSet ∅ := by
  classical
  rw [failedSkewZeroForcingNumber_def]
  split_ifs with h
  · constructor
    · intro hbot
      exact (WithBot.coe_ne_bot hbot).elim
    · intro hempty
      obtain ⟨S, hS⟩ := h
      exact (hS (hempty.mono (Set.empty_subset S))).elim
  · constructor
    · intro _
      by_contra hne
      exact h ⟨∅, hne⟩
    · intro _; rfl

/-- On a finite vertex type, the cardinality of every failed skew zero forcing set is at most
`F⁻(G)`. -/
theorem IsFailedSkewZeroForcingSet.ncard_le_failedSkewZeroForcingNumber [Finite V]
    {G : SimpleGraph V} {S : Set V} (hS : G.IsFailedSkewZeroForcingSet S) :
    (S.ncard : WithBot ℕ) ≤ G.failedSkewZeroForcingNumber := by
  classical
  rw [failedSkewZeroForcingNumber_def]
  split_ifs with hex
  · exact WithBot.coe_le_coe.mpr
      (le_csSup (G.bddAbove_failedSkewZeroForcing_ncard) ⟨S, hS, rfl⟩)
  · exact (hex ⟨S, hS⟩).elim

/-- Lower bound characterization for `F⁻(G)` on finite graphs. -/
theorem coe_le_failedSkewZeroForcingNumber_iff [Finite V] (G : SimpleGraph V) (n : ℕ) :
    (n : WithBot ℕ) ≤ G.failedSkewZeroForcingNumber ↔
      ∃ S : Set V, G.IsFailedSkewZeroForcingSet S ∧ n ≤ S.ncard := by
  classical
  constructor
  · intro h
    rw [failedSkewZeroForcingNumber_def] at h
    split_ifs at h with hex
    · have h' : n ≤ sSup {k : ℕ | ∃ S : Set V, G.IsFailedSkewZeroForcingSet S ∧ S.ncard = k} :=
        WithBot.coe_le_coe.mp h
      have hne : {k : ℕ | ∃ S : Set V, G.IsFailedSkewZeroForcingSet S ∧ S.ncard = k}.Nonempty := by
        obtain ⟨S, hS⟩ := hex
        exact ⟨S.ncard, S, hS, rfl⟩
      obtain ⟨S, hS, hcard⟩ := Nat.sSup_mem hne (G.bddAbove_failedSkewZeroForcing_ncard)
      exact ⟨S, hS, hcard ▸ h'⟩
    · exact absurd h (by simp)
  · rintro ⟨S, hS, hn⟩
    exact (WithBot.coe_le_coe.mpr hn).trans hS.ncard_le_failedSkewZeroForcingNumber

/-- Upper bound characterization for `F⁻(G)` on finite graphs. -/
theorem failedSkewZeroForcingNumber_le_coe_iff [Finite V] (G : SimpleGraph V) (n : ℕ) :
    G.failedSkewZeroForcingNumber ≤ (n : WithBot ℕ) ↔
      ∀ S : Set V, G.IsFailedSkewZeroForcingSet S → S.ncard ≤ n := by
  classical
  constructor
  · intro h S hS
    exact WithBot.coe_le_coe.mp (hS.ncard_le_failedSkewZeroForcingNumber.trans h)
  · intro h
    rw [failedSkewZeroForcingNumber_def]
    split_ifs with hex
    · refine WithBot.coe_le_coe.mpr ?_
      obtain ⟨S₀, hS₀⟩ := hex
      exact csSup_le ⟨S₀.ncard, S₀, hS₀, rfl⟩ (by rintro k ⟨S, hS, rfl⟩; exact h S hS)
    · exact bot_le

/-- Characterization of `F⁻(G) = 0` on finite graphs: `∅` fails and every nonempty set forces. -/
theorem failedSkewZeroForcingNumber_eq_zero_iff [Finite V] (G : SimpleGraph V) :
    G.failedSkewZeroForcingNumber = ((0 : ℕ) : WithBot ℕ) ↔
      G.IsFailedSkewZeroForcingSet ∅ ∧ ∀ v : V, G.IsSkewZeroForcingSet {v} := by
  constructor
  · intro h
    refine ⟨?_, fun v ↦ ?_⟩
    · have hne : G.failedSkewZeroForcingNumber ≠ ⊥ := by rw [h]; exact WithBot.coe_ne_bot
      simpa [failedSkewZeroForcingNumber_eq_bot_iff] using hne
    · by_contra hfail
      have hle : ({v} : Set V).ncard ≤ 0 :=
        (G.failedSkewZeroForcingNumber_le_coe_iff 0).mp h.le {v} hfail
      simp at hle
  · rintro ⟨h0, h1⟩
    apply le_antisymm
    · rw [G.failedSkewZeroForcingNumber_le_coe_iff 0]
      intro S hS
      by_contra hpos
      have hne : S.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
      obtain ⟨v, hv⟩ := hne
      exact hS ((h1 v).mono (Set.singleton_subset_iff.mpr hv))
    · rw [G.coe_le_failedSkewZeroForcingNumber_iff 0]
      exact ⟨∅, h0, Nat.zero_le _⟩

/-- Characterization of `F⁻(G) = 1` on finite graphs: some singleton fails and every pair forces. -/
theorem failedSkewZeroForcingNumber_eq_one_iff [Finite V] (G : SimpleGraph V) :
    G.failedSkewZeroForcingNumber = ((1 : ℕ) : WithBot ℕ) ↔
      (∃ v : V, G.IsFailedSkewZeroForcingSet {v}) ∧
        ∀ u v : V, u ≠ v → G.IsSkewZeroForcingSet {u, v} := by
  constructor
  · intro h
    constructor
    · obtain ⟨S, hS, hcard⟩ := (G.coe_le_failedSkewZeroForcingNumber_iff 1).mp h.ge
      obtain ⟨v, hv⟩ := Set.nonempty_of_ncard_ne_zero (by omega : S.ncard ≠ 0)
      exact ⟨v, hS.anti (Set.singleton_subset_iff.mpr hv)⟩
    · intro u v huv
      by_contra hfail
      have hle := (G.failedSkewZeroForcingNumber_le_coe_iff 1).mp h.le {u, v} hfail
      rw [Set.ncard_pair huv] at hle
      omega
  · rintro ⟨⟨v, hv⟩, h2⟩
    apply le_antisymm
    · rw [G.failedSkewZeroForcingNumber_le_coe_iff 1]
      intro S hS
      by_contra hgt
      obtain ⟨u, hu⟩ := Set.nonempty_of_ncard_ne_zero (by omega : S.ncard ≠ 0)
      have hne_sdiff : (S \ {u}).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        have hsub : S ⊆ {u} := Set.sdiff_eq_empty.mp hemp
        have hle := Set.ncard_le_ncard hsub (Set.toFinite {u})
        rw [Set.ncard_singleton] at hle
        omega
      obtain ⟨w, hwS, hwu⟩ := hne_sdiff
      exact hS ((h2 u w (Ne.symm hwu)).mono (Set.pair_subset hu hwS))
    · rw [G.coe_le_failedSkewZeroForcingNumber_iff 1]
      exact ⟨{v}, hv, by simp⟩

/-- Graph isomorphisms preserve the failed skew zero forcing number. -/
lemma Iso.failedSkewZeroForcingNumber_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.failedSkewZeroForcingNumber = H.failedSkewZeroForcingNumber := by
  classical
  rw [failedSkewZeroForcingNumber_def, failedSkewZeroForcingNumber_def]
  have hex : (∃ S : Set V, G.IsFailedSkewZeroForcingSet S) ↔
      (∃ T : Set W, H.IsFailedSkewZeroForcingSet T) := by
    constructor
    · rintro ⟨S, hS⟩
      exact ⟨e '' S, (e.isFailedSkewZeroForcingSet_image_iff S).mpr hS⟩
    · rintro ⟨T, hT⟩
      exact ⟨e.symm '' T, (e.symm.isFailedSkewZeroForcingSet_image_iff T).mpr hT⟩
  have hset : {k : ℕ | ∃ S : Set V, G.IsFailedSkewZeroForcingSet S ∧ S.ncard = k} =
      {k : ℕ | ∃ T : Set W, H.IsFailedSkewZeroForcingSet T ∧ T.ncard = k} := by
    ext k
    constructor
    · rintro ⟨S, hS, rfl⟩
      exact ⟨e '' S, (e.isFailedSkewZeroForcingSet_image_iff S).mpr hS,
        Set.ncard_image_of_injective S e.injective⟩
    · rintro ⟨T, hT, rfl⟩
      exact ⟨e.symm '' T, (e.symm.isFailedSkewZeroForcingSet_image_iff T).mpr hT,
        Set.ncard_image_of_injective T e.symm.injective⟩
  split_ifs with h₁ h₂ h₂
  · rw [hset]
  · exact (h₂ (hex.mp h₁)).elim
  · exact (h₁ (hex.mpr h₂)).elim
  · rfl

/-- A vertex subset `S` is a **maximum failed skew zero forcing set** of `G` if it is a failed skew
zero forcing set of largest cardinality among all failed skew zero forcing sets. -/
def IsMaximumFailedSkewZeroForcingSet (G : SimpleGraph V) (S : Set V) : Prop :=
  G.IsFailedSkewZeroForcingSet S ∧ ∀ T : Set V, G.IsFailedSkewZeroForcingSet T → T.ncard ≤ S.ncard

lemma isMaximumFailedSkewZeroForcingSet_def (G : SimpleGraph V) (S : Set V) :
    G.IsMaximumFailedSkewZeroForcingSet S =
      (G.IsFailedSkewZeroForcingSet S ∧
        ∀ T : Set V, G.IsFailedSkewZeroForcingSet T → T.ncard ≤ S.ncard) := by
  unfold IsMaximumFailedSkewZeroForcingSet; rfl

lemma isMaximumFailedSkewZeroForcingSet_iff (G : SimpleGraph V) (S : Set V) :
    G.IsMaximumFailedSkewZeroForcingSet S ↔
      G.IsFailedSkewZeroForcingSet S ∧
        ∀ T : Set V, G.IsFailedSkewZeroForcingSet T → T.ncard ≤ S.ncard := by
  unfold IsMaximumFailedSkewZeroForcingSet; rfl

/-- Every maximum failed skew zero forcing set on a finite graph is skew-stalled. -/
theorem IsMaximumFailedSkewZeroForcingSet.isStalledSkewZeroForcingSet [Finite V]
    {G : SimpleGraph V} {S : Set V} (hS : G.IsMaximumFailedSkewZeroForcingSet S) :
    G.IsStalledSkewZeroForcingSet S := by
  rw [G.isStalledSkewZeroForcingSet_iff_skewZeroForcingClosure_eq]
  have hcl : G.IsFailedSkewZeroForcingSet (G.skewZeroForcingClosure S) :=
    hS.1.skewZeroForcingClosure
  have hle : (G.skewZeroForcingClosure S).ncard ≤ S.ncard := hS.2 _ hcl
  exact (Set.eq_of_subset_of_ncard_le (G.subset_skewZeroForcingClosure S) hle (Set.toFinite _)).symm

/-- If `F⁻(G) = 1` and `{v}` is a failed skew zero forcing set, then `{v}` is skew-stalled. -/
theorem isStalledSkewZeroForcingSet_singleton_of_failedSkewZeroForcingNumber_eq_one [Finite V]
    {G : SimpleGraph V} (hF : G.failedSkewZeroForcingNumber = ((1 : ℕ) : WithBot ℕ)) {v : V}
    (hv : G.IsFailedSkewZeroForcingSet {v}) :
    G.IsStalledSkewZeroForcingSet {v} := by
  have hmax : G.IsMaximumFailedSkewZeroForcingSet {v} := by
    refine ⟨hv, fun T hT ↦ ?_⟩
    simpa using (G.failedSkewZeroForcingNumber_le_coe_iff 1).mp hF.le T hT
  exact hmax.isStalledSkewZeroForcingSet

end FailedSkewNumber

section StructuralLemmas

variable {V : Type*}

/-- **Degree-two propagation invariant**: if `S` is skew-stalled and `w` has exactly two distinct
neighbors `u` and `v`, then `u ∈ S ↔ v ∈ S`. -/
theorem IsStalledSkewZeroForcingSet.mem_iff_of_neighborSet_eq_pair {G : SimpleGraph V}
    {S : Set V} (hS : G.IsStalledSkewZeroForcingSet S) {w u v : V}
    (huv : u ≠ v) (hN : G.neighborSet w = {u, v}) :
    u ∈ S ↔ v ∈ S := by
  have hwu : G.Adj w u := by
    have : u ∈ G.neighborSet w := hN ▸ Set.mem_insert u {v}
    exact this
  have hwv : G.Adj w v := by
    have : v ∈ G.neighborSet w := hN ▸ Set.mem_insert_of_mem u rfl
    exact this
  have htwo := (G.isStalledSkewZeroForcingSet_iff_two_uncolored_neighbors S).mp hS w
  rcases htwo with hall | ⟨x₁, x₂, hxne, hx₁S, hx₂S, hwx₁, hwx₂⟩
  · exact ⟨fun _ ↦ hall v hwv, fun _ ↦ hall u hwu⟩
  · have hx₁ : x₁ = u ∨ x₁ = v := by
      have : x₁ ∈ ({u, v} : Set V) := hN ▸ hwx₁
      simpa using this
    have hx₂ : x₂ = u ∨ x₂ = v := by
      have : x₂ ∈ ({u, v} : Set V) := hN ▸ hwx₂
      simpa using this
    rcases hx₁ with rfl | rfl <;> rcases hx₂ with rfl | rfl
    · exact absurd rfl hxne
    · exact ⟨fun hu ↦ absurd hu hx₁S, fun hv ↦ absurd hv hx₂S⟩
    · exact ⟨fun hu ↦ absurd hu hx₂S, fun hv ↦ absurd hv hx₁S⟩
    · exact absurd rfl hxne

/-- Degree-two form of `mem_iff_of_neighborSet_eq_pair` using `Fintype` degree. -/
theorem IsStalledSkewZeroForcingSet.mem_iff_of_degree_eq_two [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Set V}
    (hS : G.IsStalledSkewZeroForcingSet S) {w u v : V}
    (huv : u ≠ v) (hwu : G.Adj w u) (hwv : G.Adj w v) (hdeg : G.degree w = 2) :
    u ∈ S ↔ v ∈ S := by
  classical
  have hN : G.neighborSet w = {u, v} := by
    have hsub : ({u, v} : Finset V) ⊆ G.neighborFinset w := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [mem_neighborFinset]
      rcases hx with rfl | rfl <;> assumption
    have hcard : ({u, v} : Finset V).card = (G.neighborFinset w).card := by
      rw [Finset.card_pair huv, card_neighborFinset_eq_degree, hdeg]
    have heq := Finset.eq_of_subset_of_card_le hsub hcard.ge
    ext x
    have hmem : x ∈ G.neighborSet w ↔ x ∈ G.neighborFinset w := (mem_neighborFinset G w x).symm
    rw [hmem, ← heq]
    simp
  exact hS.mem_iff_of_neighborSet_eq_pair huv hN

/-- Adding a union of connected components to a skew-stalled set preserves skew-stalledness. -/
theorem IsStalledSkewZeroForcingSet.union_of_closed_adj {G : SimpleGraph V} {S C : Set V}
    (hS : G.IsStalledSkewZeroForcingSet S)
    (hC : ∀ u v, G.Adj u v → (u ∈ C ↔ v ∈ C)) :
    G.IsStalledSkewZeroForcingSet (S ∪ C) := by
  rw [G.isStalledSkewZeroForcingSet_iff_two_uncolored_neighbors] at hS ⊢
  intro u
  by_cases huC : u ∈ C
  · exact Or.inl fun w huw ↦ Or.inr ((hC u w huw).mp huC)
  · rcases hS u with hall | ⟨w₁, w₂, hne, hw₁, hw₂, haw₁, haw₂⟩
    · exact Or.inl fun w huw ↦ Or.inl (hall w huw)
    · refine Or.inr ⟨w₁, w₂, hne, ?_, ?_, haw₁, haw₂⟩
      · rintro (h | h)
        · exact hw₁ h
        · exact huC ((hC u w₁ haw₁).mpr h)
      · rintro (h | h)
        · exact hw₂ h
        · exact huC ((hC u w₂ haw₂).mpr h)

/-- Sanity witness: the 1-vertex edgeless graph `K_1` has `F⁻(K_1) = 0`. -/
theorem failedSkewZeroForcingNumber_bot_fin_one :
    (⊥ : SimpleGraph (Fin 1)).failedSkewZeroForcingNumber = ((0 : ℕ) : WithBot ℕ) := by
  rw [failedSkewZeroForcingNumber_eq_zero_iff]
  refine ⟨?_, fun v ↦ ?_⟩
  · have hst : (⊥ : SimpleGraph (Fin 1)).IsStalledSkewZeroForcingSet ∅ := by
      rw [isStalledSkewZeroForcingSet_iff_two_uncolored_neighbors]
      intro u
      exact Or.inl fun w h ↦ h.elim
    refine hst.isFailedSkewZeroForcingSet_of_ne_univ fun h ↦ ?_
    have : (0 : Fin 1) ∈ (∅ : Set (Fin 1)) := h.symm ▸ Set.mem_univ (0 : Fin 1)
    exact this
  · rw [isSkewZeroForcingSet_iff]
    apply Set.eq_univ_of_univ_subset
    intro x _
    refine (⊥ : SimpleGraph (Fin 1)).subset_skewZeroForcingClosure {v} ?_
    fin_cases v; fin_cases x; rfl

/-- Sanity witness: the complete graph `K_2` has `F⁻(K_2) = ⊥` (the empty set skew-forces `K_2`). -/
theorem failedSkewZeroForcingNumber_completeGraph_fin_two :
    (completeGraph (Fin 2)).failedSkewZeroForcingNumber = ⊥ := by
  rw [failedSkewZeroForcingNumber_eq_bot_iff, isSkewZeroForcingSet_iff]
  apply Set.eq_univ_of_univ_subset
  intro x _
  refine (completeGraph (Fin 2)).skewZeroForcingStep_subset_skewZeroForcingClosure ∅ ?_
  rw [mem_skewZeroForcingStep]
  refine Or.inr ⟨1 - x, ?_⟩
  rw [skewZeroForces_iff]
  fin_cases x <;>
    exact ⟨Set.notMem_empty _, by decide, fun w hw _ ↦ by fin_cases w <;> simp_all⟩

end StructuralLemmas

end SimpleGraph
