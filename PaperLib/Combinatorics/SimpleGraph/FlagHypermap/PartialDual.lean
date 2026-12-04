module

public import PaperLib.Combinatorics.SimpleGraph.FlagHypermap.Basic

/-!
# Hyperedge Partial Duality for Flag Hypermaps

Hyperedge partial duality on a set `A : Set H.Hyperedge` swaps the `0`- and `2`-involutions
`tau0` and `tau2` on the union `partialDualFlags H A` of flags incident to `A`, while leaving
`tau1` unchanged everywhere and leaving `tau0` and `tau2` unchanged outside `partialDualFlags H A`.
All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.FlagHypermap.partialDualFlags`: the `⟨tau0, tau2⟩`-invariant flag set of a
  hyperedge subset `A`.
* `PaperLib.FlagHypermap.tau0PartialDual`, `PaperLib.FlagHypermap.tau2PartialDual`: the
  swapped fixed-point-free involutions on flags (`IsPerfectMatching`).
* `PaperLib.FlagHypermap.partialDual`: the partial-dual flag hypermap `H.partialDual A`.
* `PaperLib.FlagHypermap.partialDualHyperedgeEquiv`: canonical hyperedge correspondence
  `(H.partialDual A).Hyperedge ≃ H.Hyperedge`.

## Main results

* `PaperLib.FlagHypermap.orbitRel_monodromyGroup_partialDual_iff`,
  `PaperLib.FlagHypermap.isConnected_partialDual_iff`,
  `PaperLib.FlagHypermap.orbitRel_edgeGroup_partialDual_iff`: invariance of monodromy orbits,
  connectedness, and hyperedge orbits under partial duality.
* `PaperLib.FlagHypermap.hyperedgeFlagCount_partialDual`,
  `PaperLib.FlagHypermap.hyperedgeValence_partialDual`: preservation of hyperedge flag counts
  and valences.
* `PaperLib.FlagHypermap.partialDual_partialDual`,
  `PaperLib.FlagHypermap.partialDual_partialDual_self`: symmetric-difference law and
  involutivity of partial duality.
* `PaperLib.FlagHypermap.sphericalDipole_partialDual_univ`: witness on `sphericalDipole` that
  partial duality need not preserve bipartiteness.

## Implementation notes

The companion exposition and bibliographic annotations live at and
`annotations/PaperLib/Combinatorics/SimpleGraph/FlagHypermap/PartialDual.jsonl`.

## References

* T. R. S. Walsh, *Hypermaps versus bipartite maps*, J. Combin. Theory Ser. B **18** (1975),
  155–163, `doi:10.1016/0095-8956(75)90042-8`.
* R. P. Bryant and D. Singerman, *Foundations of the theory of maps on surfaces with boundary*,
  Quart. J. Math. **36** (1985), 17–41, `doi:10.1093/qmath/36.1.17`.
* B. Mohar and C. Thomassen, *Graphs on Surfaces*, Johns Hopkins University Press, 2001,
  `doi:10.56021/9780801866890`.
* S. K. Lando and A. K. Zvonkin, *Graphs on Surfaces and Their Applications*, Springer, 2004,
  `doi:10.1007/978-3-540-38361-1`.
* S. Chmutov, *Generalized duality for graphs on surfaces and the signed Bollobás–Riordan
  polynomial*, J. Combin. Theory Ser. B **99** (2009), 617–638,
  `doi:10.1016/j.jctb.2008.09.007`.
* J. A. Ellis-Monaghan and I. Moffatt, *Graphs on Surfaces*, Springer, 2013,
  `doi:10.1007/978-1-4614-6971-1`.
-/

public section
open TauCeti
namespace PaperLib.FlagHypermap

universe u

section PartialDual
variable {X : Type u} (H : FlagHypermap X)

/-! ### Partial-dual flag subsets -/

/-- The set of flags incident to hyperedges in `A`. -/
def partialDualFlags (A : Set H.Hyperedge) : Set X :=
  {x | H.hyperedgeOf x ∈ A}

theorem partialDualFlags_def (A : Set H.Hyperedge) :
    H.partialDualFlags A = {x | H.hyperedgeOf x ∈ A} := (rfl)

@[simp, grind =]
theorem mem_partialDualFlags_iff {A : Set H.Hyperedge} {x : X} :
    x ∈ H.partialDualFlags A ↔ H.hyperedgeOf x ∈ A := Iff.rfl

@[simp]
theorem partialDualFlags_empty : H.partialDualFlags ∅ = ∅ := by
  ext x; simp

@[simp]
theorem partialDualFlags_univ : H.partialDualFlags Set.univ = Set.univ := by
  ext x; simp

/-- Passing to the complement of a hyperedge set takes the complement of its flag union. -/
@[simp]
theorem partialDualFlags_compl (A : Set H.Hyperedge) :
    (H.partialDualFlags A)ᶜ = H.partialDualFlags Aᶜ := by
  ext x; simp

/-- Taking the symmetric difference of hyperedge sets commutes with forming flag unions. -/
theorem partialDualFlags_symmDiff (A B : Set H.Hyperedge) :
    H.partialDualFlags (symmDiff A B) =
      symmDiff (H.partialDualFlags A) (H.partialDualFlags B) := by
  ext x; simp [Set.mem_symmDiff]

/-- `partialDualFlags H A` is invariant under `H.tau0`. -/
theorem tau0_mem_partialDualFlags_iff {A : Set H.Hyperedge} {x : X} :
    H.tau0 x ∈ H.partialDualFlags A ↔ x ∈ H.partialDualFlags A := by
  simp only [mem_partialDualFlags_iff, hyperedgeOf_tau0]

/-- `partialDualFlags H A` is invariant under `H.tau2`. -/
theorem tau2_mem_partialDualFlags_iff {A : Set H.Hyperedge} {x : X} :
    H.tau2 x ∈ H.partialDualFlags A ↔ x ∈ H.partialDualFlags A := by
  simp only [mem_partialDualFlags_iff, hyperedgeOf_tau2]

/-- The complement of `partialDualFlags H A` is invariant under `H.tau0`. -/
theorem tau0_notMem_partialDualFlags_iff {A : Set H.Hyperedge} {x : X} :
    H.tau0 x ∉ H.partialDualFlags A ↔ x ∉ H.partialDualFlags A :=
  H.tau0_mem_partialDualFlags_iff.not

/-- The complement of `partialDualFlags H A` is invariant under `H.tau2`. -/
theorem tau2_notMem_partialDualFlags_iff {A : Set H.Hyperedge} {x : X} :
    H.tau2 x ∉ H.partialDualFlags A ↔ x ∉ H.partialDualFlags A :=
  H.tau2_mem_partialDualFlags_iff.not

/-! ### Partial-dual involutions and hypermap structure -/

/-- The partial-dual `0`-involution on flags, acting as `H.tau2` on `H.partialDualFlags A` and as
`H.tau0` on its complement. -/
noncomputable def tau0PartialDual (A : Set H.Hyperedge) : Equiv.Perm X :=
  let _ := Classical.propDecidable
  Function.Involutive.toPerm
    (fun x ↦ if x ∈ H.partialDualFlags A then H.tau2 x else H.tau0 x) fun x ↦ by
      dsimp only
      by_cases hx : H.hyperedgeOf x ∈ A <;> simp [hx]

/-- The partial-dual `2`-involution on flags, acting as `H.tau0` on `H.partialDualFlags A` and as
`H.tau2` on its complement. -/
noncomputable def tau2PartialDual (A : Set H.Hyperedge) : Equiv.Perm X :=
  let _ := Classical.propDecidable
  Function.Involutive.toPerm
    (fun x ↦ if x ∈ H.partialDualFlags A then H.tau0 x else H.tau2 x) fun x ↦ by
      dsimp only
      by_cases hx : H.hyperedgeOf x ∈ A <;> simp [hx]

@[simp]
theorem tau0PartialDual_apply_of_mem {A : Set H.Hyperedge} {x : X}
    (hx : x ∈ H.partialDualFlags A) :
    H.tau0PartialDual A x = H.tau2 x := by
  let _ := Classical.propDecidable
  have hx' : H.hyperedgeOf x ∈ A := H.mem_partialDualFlags_iff.mp hx
  simp [tau0PartialDual, hx']

@[simp]
theorem tau0PartialDual_apply_of_notMem {A : Set H.Hyperedge} {x : X}
    (hx : x ∉ H.partialDualFlags A) :
    H.tau0PartialDual A x = H.tau0 x := by
  let _ := Classical.propDecidable
  have hx' : H.hyperedgeOf x ∉ A := H.mem_partialDualFlags_iff.not.mp hx
  simp [tau0PartialDual, hx']

@[simp]
theorem tau2PartialDual_apply_of_mem {A : Set H.Hyperedge} {x : X}
    (hx : x ∈ H.partialDualFlags A) :
    H.tau2PartialDual A x = H.tau0 x := by
  let _ := Classical.propDecidable
  have hx' : H.hyperedgeOf x ∈ A := H.mem_partialDualFlags_iff.mp hx
  simp [tau2PartialDual, hx']

@[simp]
theorem tau2PartialDual_apply_of_notMem {A : Set H.Hyperedge} {x : X}
    (hx : x ∉ H.partialDualFlags A) :
    H.tau2PartialDual A x = H.tau2 x := by
  let _ := Classical.propDecidable
  have hx' : H.hyperedgeOf x ∉ A := H.mem_partialDualFlags_iff.not.mp hx
  simp [tau2PartialDual, hx']

@[simp]
theorem tau0PartialDual_empty : H.tau0PartialDual ∅ = H.tau0 := by
  ext x; simp

@[simp]
theorem tau2PartialDual_empty : H.tau2PartialDual ∅ = H.tau2 := by
  ext x; simp

@[simp]
theorem tau0PartialDual_univ : H.tau0PartialDual Set.univ = H.tau2 := by
  ext x; simp

@[simp]
theorem tau2PartialDual_univ : H.tau2PartialDual Set.univ = H.tau0 := by
  ext x; simp

/-- The partial-dual `0`-involution `H.tau0PartialDual A` is a fixed-point-free involution. -/
theorem isPerfectMatching_tau0PartialDual (A : Set H.Hyperedge) :
    IsPerfectMatching (H.tau0PartialDual A) := by
  rw [isPerfectMatching_iff]
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · by_cases hx : x ∈ H.partialDualFlags A
    · rw [H.tau0PartialDual_apply_of_mem hx,
        H.tau0PartialDual_apply_of_mem (H.tau2_mem_partialDualFlags_iff.mpr hx),
        H.tau2_apply_tau2]
    · rw [H.tau0PartialDual_apply_of_notMem hx,
        H.tau0PartialDual_apply_of_notMem (H.tau0_notMem_partialDualFlags_iff.mpr hx),
        H.tau0_apply_tau0]
  · by_cases hx : x ∈ H.partialDualFlags A
    · rw [H.tau0PartialDual_apply_of_mem hx]; exact H.tau2_ne x
    · rw [H.tau0PartialDual_apply_of_notMem hx]; exact H.tau0_ne x

/-- The partial-dual `2`-involution `H.tau2PartialDual A` is a fixed-point-free involution. -/
theorem isPerfectMatching_tau2PartialDual (A : Set H.Hyperedge) :
    IsPerfectMatching (H.tau2PartialDual A) := by
  rw [isPerfectMatching_iff]
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · by_cases hx : x ∈ H.partialDualFlags A
    · rw [H.tau2PartialDual_apply_of_mem hx,
        H.tau2PartialDual_apply_of_mem (H.tau0_mem_partialDualFlags_iff.mpr hx),
        H.tau0_apply_tau0]
    · rw [H.tau2PartialDual_apply_of_notMem hx,
        H.tau2PartialDual_apply_of_notMem (H.tau2_notMem_partialDualFlags_iff.mpr hx),
        H.tau2_apply_tau2]
  · by_cases hx : x ∈ H.partialDualFlags A
    · rw [H.tau2PartialDual_apply_of_mem hx]; exact H.tau0_ne x
    · rw [H.tau2PartialDual_apply_of_notMem hx]; exact H.tau2_ne x

/-- The partial dual of `H` with respect to a hyperedge subset `A : Set H.Hyperedge`, swapping
`tau0` and `tau2` on the flags of `A` and keeping `tau1` fixed everywhere. -/
noncomputable def partialDual (A : Set H.Hyperedge) : FlagHypermap X where
  tau0 := H.tau0PartialDual A
  tau1 := H.tau1
  tau2 := H.tau2PartialDual A
  isPerfectMatching_tau0 := H.isPerfectMatching_tau0PartialDual A
  isPerfectMatching_tau1 := H.isPerfectMatching_tau1
  isPerfectMatching_tau2 := H.isPerfectMatching_tau2PartialDual A

@[simp, grind =]
theorem partialDual_tau0 (A : Set H.Hyperedge) :
    (H.partialDual A).tau0 = H.tau0PartialDual A := (rfl)

@[simp, grind =]
theorem partialDual_tau1 (A : Set H.Hyperedge) :
    (H.partialDual A).tau1 = H.tau1 := (rfl)

@[simp, grind =]
theorem partialDual_tau2 (A : Set H.Hyperedge) :
    (H.partialDual A).tau2 = H.tau2PartialDual A := (rfl)

@[simp]
theorem partialDual_empty : H.partialDual ∅ = H := by
  ext <;> simp

/-! ### Orbit-relation invariance and connectedness -/

private theorem orbitRel_closure_subset_orbitRel {S T : Set (Equiv.Perm X)}
    (hgen : ∀ s ∈ S, ∀ z : X, ∃ t ∈ T, s z = t z) {x y : X} :
    MulAction.orbitRel (Subgroup.closure S) X x y →
      MulAction.orbitRel (Subgroup.closure T) X x y := by
  intro h
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at h
  rcases h with ⟨⟨g, hg⟩, rfl⟩
  suffices ∀ m ∈ Subgroup.closure S, ∀ z : X,
      MulAction.orbitRel (Subgroup.closure T) X (m z) z from this g hg y
  intro m hm
  induction hm using Subgroup.closure_induction with
  | mem s hs =>
    intro z
    obtain ⟨t, ht, htz⟩ := hgen s hs z
    rw [htz]
    exact MulAction.orbitRel_apply.mpr ⟨⟨t, Subgroup.subset_closure ht⟩, rfl⟩
  | one => exact fun z ↦ Setoid.refl' (MulAction.orbitRel _ X) z
  | mul a b _ _ iha ihb =>
    intro z
    exact Setoid.trans' (MulAction.orbitRel _ X) (iha (b z)) (ihb z)
  | inv a _ iha =>
    intro z
    exact Setoid.symm' (MulAction.orbitRel _ X) (by simpa using iha (a⁻¹ z))

private theorem orbitRel_closure_iff_of_gen {S T : Set (Equiv.Perm X)}
    (hST : ∀ s ∈ S, ∀ z : X, ∃ t ∈ T, s z = t z)
    (hTS : ∀ t ∈ T, ∀ z : X, ∃ s ∈ S, t z = s z) {x y : X} :
    MulAction.orbitRel (Subgroup.closure S) X x y ↔
      MulAction.orbitRel (Subgroup.closure T) X x y :=
  ⟨orbitRel_closure_subset_orbitRel hST, orbitRel_closure_subset_orbitRel hTS⟩

private theorem tau0PartialDual_or_tau2PartialDual_eq (A : Set H.Hyperedge) (s : Equiv.Perm X)
    (hs : s = H.tau0PartialDual A ∨ s = H.tau2PartialDual A) (z : X) :
    ∃ t ∈ ({H.tau0, H.tau2} : Set (Equiv.Perm X)), s z = t z := by
  rcases hs with rfl | rfl <;> by_cases hz : z ∈ H.partialDualFlags A
  · exact ⟨H.tau2, by simp, H.tau0PartialDual_apply_of_mem hz⟩
  · exact ⟨H.tau0, by simp, H.tau0PartialDual_apply_of_notMem hz⟩
  · exact ⟨H.tau0, by simp, H.tau2PartialDual_apply_of_mem hz⟩
  · exact ⟨H.tau2, by simp, H.tau2PartialDual_apply_of_notMem hz⟩

private theorem tau0_or_tau2_eq_partialDual (A : Set H.Hyperedge) (t : Equiv.Perm X)
    (ht : t = H.tau0 ∨ t = H.tau2) (z : X) :
    ∃ s ∈ ({H.tau0PartialDual A, H.tau2PartialDual A} : Set (Equiv.Perm X)), t z = s z := by
  rcases ht with rfl | rfl <;> by_cases hz : z ∈ H.partialDualFlags A
  · exact ⟨H.tau2PartialDual A, by simp, (H.tau2PartialDual_apply_of_mem hz).symm⟩
  · exact ⟨H.tau0PartialDual A, by simp, (H.tau0PartialDual_apply_of_notMem hz).symm⟩
  · exact ⟨H.tau0PartialDual A, by simp, (H.tau0PartialDual_apply_of_mem hz).symm⟩
  · exact ⟨H.tau2PartialDual A, by simp, (H.tau2PartialDual_apply_of_notMem hz).symm⟩

/-- Partial duality preserves the orbit relation of the full monodromy group on flags. -/
theorem orbitRel_monodromyGroup_partialDual_iff (A : Set H.Hyperedge) {x y : X} :
    MulAction.orbitRel (H.partialDual A).monodromyGroup X x y ↔
      MulAction.orbitRel H.monodromyGroup X x y := by
  rw [(H.partialDual A).monodromyGroup_def, H.monodromyGroup_def,
    H.partialDual_tau0, H.partialDual_tau1, H.partialDual_tau2]
  refine orbitRel_closure_iff_of_gen (fun s hs z ↦ ?_) (fun t ht z ↦ ?_)
  · rcases Set.mem_insert_iff.mp hs with rfl | hs
    · obtain ⟨t, ht, htz⟩ := H.tau0PartialDual_or_tau2PartialDual_eq A _ (Or.inl rfl) z
      exact ⟨t, by rcases ht with rfl | rfl <;> simp, htz⟩
    · rcases Set.mem_insert_iff.mp hs with rfl | hs
      · exact ⟨H.tau1, by simp, rfl⟩
      · rw [Set.mem_singleton_iff.mp hs]
        obtain ⟨t, ht, htz⟩ := H.tau0PartialDual_or_tau2PartialDual_eq A _ (Or.inr rfl) z
        exact ⟨t, by rcases ht with rfl | rfl <;> simp, htz⟩
  · rcases Set.mem_insert_iff.mp ht with rfl | ht
    · obtain ⟨s, hs, hsz⟩ := H.tau0_or_tau2_eq_partialDual A _ (Or.inl rfl) z
      exact ⟨s, by rcases hs with rfl | rfl <;> simp, hsz⟩
    · rcases Set.mem_insert_iff.mp ht with rfl | ht
      · exact ⟨H.tau1, by simp, rfl⟩
      · rw [Set.mem_singleton_iff.mp ht]
        obtain ⟨s, hs, hsz⟩ := H.tau0_or_tau2_eq_partialDual A _ (Or.inr rfl) z
        exact ⟨s, by rcases hs with rfl | rfl <;> simp, hsz⟩

/-- A partial dual `H.partialDual A` is connected if and only if `H` is connected. -/
@[simp]
theorem isConnected_partialDual_iff (A : Set H.Hyperedge) :
    (H.partialDual A).IsConnected ↔ H.IsConnected := by
  rw [(H.partialDual A).isConnected_iff, H.isConnected_iff]
  refine forall₂_congr fun x y ↦ ?_
  have hL : (∃ g ∈ (H.partialDual A).monodromyGroup, g x = y) ↔
      MulAction.orbitRel (H.partialDual A).monodromyGroup X y x := by
    rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    exact ⟨fun ⟨g, hg, hxy⟩ ↦ ⟨⟨g, hg⟩, hxy⟩, fun ⟨⟨g, hg⟩, hxy⟩ ↦ ⟨g, hg, hxy⟩⟩
  have hR : (∃ g ∈ H.monodromyGroup, g x = y) ↔ MulAction.orbitRel H.monodromyGroup X y x := by
    rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    exact ⟨fun ⟨g, hg, hxy⟩ ↦ ⟨⟨g, hg⟩, hxy⟩, fun ⟨⟨g, hg⟩, hxy⟩ ↦ ⟨g, hg, hxy⟩⟩
  rw [hL, hR, H.orbitRel_monodromyGroup_partialDual_iff A]

/-- Partial duality preserves the orbit relation of the hyperedge-stabilizing subgroup `edgeGroup`.
-/
theorem orbitRel_edgeGroup_partialDual_iff (A : Set H.Hyperedge) {x y : X} :
    MulAction.orbitRel (H.partialDual A).edgeGroup X x y ↔
      MulAction.orbitRel H.edgeGroup X x y := by
  rw [(H.partialDual A).edgeGroup_def, H.edgeGroup_def,
    H.partialDual_tau0, H.partialDual_tau2]
  refine orbitRel_closure_iff_of_gen (fun s hs z ↦ ?_) (fun t ht z ↦ ?_)
  · rcases Set.mem_insert_iff.mp hs with rfl | hs
    · exact H.tau0PartialDual_or_tau2PartialDual_eq A _ (Or.inl rfl) z
    · rw [Set.mem_singleton_iff.mp hs]
      exact H.tau0PartialDual_or_tau2PartialDual_eq A _ (Or.inr rfl) z
  · rcases Set.mem_insert_iff.mp ht with rfl | ht
    · exact H.tau0_or_tau2_eq_partialDual A _ (Or.inl rfl) z
    · rw [Set.mem_singleton_iff.mp ht]
      exact H.tau0_or_tau2_eq_partialDual A _ (Or.inr rfl) z

/-! ### Canonical hyperedge correspondence, valences, and involutivity -/

/-- The canonical bijection `(H.partialDual A).Hyperedge ≃ H.Hyperedge` identifying hyperedges
with identical underlying flag orbits. -/
noncomputable def partialDualHyperedgeEquiv (A : Set H.Hyperedge) :
    (H.partialDual A).Hyperedge ≃ H.Hyperedge :=
  Quotient.congr (Equiv.refl X) fun _ _ ↦ H.orbitRel_edgeGroup_partialDual_iff A

@[simp, grind =]
theorem partialDualHyperedgeEquiv_hyperedgeOf (A : Set H.Hyperedge) (x : X) :
    H.partialDualHyperedgeEquiv A ((H.partialDual A).hyperedgeOf x) = H.hyperedgeOf x := by
  rw [(H.partialDual A).hyperedgeOf_def, H.hyperedgeOf_def]; rfl

@[simp, grind =]
theorem partialDualHyperedgeEquiv_symm_hyperedgeOf (A : Set H.Hyperedge) (x : X) :
    (H.partialDualHyperedgeEquiv A).symm (H.hyperedgeOf x) =
      (H.partialDual A).hyperedgeOf x := by
  rw [H.hyperedgeOf_def, (H.partialDual A).hyperedgeOf_def]; rfl

/-- Partial duality preserves the number of flags incident to each hyperedge. -/
@[simp]
theorem hyperedgeFlagCount_partialDual [Fintype X] (A : Set H.Hyperedge)
    (e : (H.partialDual A).Hyperedge) :
    (H.partialDual A).hyperedgeFlagCount e =
      H.hyperedgeFlagCount (H.partialDualHyperedgeEquiv A e) := by
  classical
  rw [(H.partialDual A).hyperedgeFlagCount_def, H.hyperedgeFlagCount_def]
  congr 1; ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← H.partialDualHyperedgeEquiv_hyperedgeOf A x,
    (H.partialDualHyperedgeEquiv A).apply_eq_iff_eq]

/-- Flag count of a hyperedge transported to `H.partialDual A` via
`(H.partialDualHyperedgeEquiv A).symm`. -/
theorem hyperedgeFlagCount_partialDual_symm [Fintype X] (A : Set H.Hyperedge)
    (e : H.Hyperedge) :
    (H.partialDual A).hyperedgeFlagCount ((H.partialDualHyperedgeEquiv A).symm e) =
      H.hyperedgeFlagCount e := by
  simp

/-- Partial duality preserves the valence of each hyperedge. -/
@[simp]
theorem hyperedgeValence_partialDual [Fintype X] (A : Set H.Hyperedge)
    (e : (H.partialDual A).Hyperedge) :
    (H.partialDual A).hyperedgeValence e =
      H.hyperedgeValence (H.partialDualHyperedgeEquiv A e) := by
  rw [(H.partialDual A).hyperedgeValence_def, H.hyperedgeValence_def,
    H.hyperedgeFlagCount_partialDual A e]

/-- Valence of a hyperedge transported to `H.partialDual A` via
`(H.partialDualHyperedgeEquiv A).symm`. -/
theorem hyperedgeValence_partialDual_symm [Fintype X] (A : Set H.Hyperedge) (e : H.Hyperedge) :
    (H.partialDual A).hyperedgeValence ((H.partialDualHyperedgeEquiv A).symm e) =
      H.hyperedgeValence e := by
  simp

@[simp]
theorem partialDualFlags_partialDual (A B : Set H.Hyperedge) :
    (H.partialDual A).partialDualFlags ((H.partialDualHyperedgeEquiv A).symm '' B) =
      H.partialDualFlags B := by
  ext x
  rw [mem_partialDualFlags_iff, mem_partialDualFlags_iff,
    ← H.partialDualHyperedgeEquiv_symm_hyperedgeOf A x,
    (H.partialDualHyperedgeEquiv A).symm.injective.mem_set_image]

/-- Iterated partial duality on `A` and then `B` equals partial duality on the symmetric
difference `symmDiff A B`. -/
@[simp]
theorem partialDual_partialDual (A B : Set H.Hyperedge) :
    (H.partialDual A).partialDual ((H.partialDualHyperedgeEquiv A).symm '' B) =
      H.partialDual (symmDiff A B) := by
  ext x
  · simp only [partialDual_tau0]
    by_cases hA : x ∈ H.partialDualFlags A <;> by_cases hB : x ∈ H.partialDualFlags B
    · have hAB : x ∉ H.partialDualFlags (symmDiff A B) := by
        rw [partialDualFlags_symmDiff, Set.mem_symmDiff]; tauto
      rw [(H.partialDual A).tau0PartialDual_apply_of_mem (by rwa [partialDualFlags_partialDual]),
        partialDual_tau2, H.tau2PartialDual_apply_of_mem hA,
        H.tau0PartialDual_apply_of_notMem hAB]
    · have hAB : x ∈ H.partialDualFlags (symmDiff A B) := by
        rw [partialDualFlags_symmDiff, Set.mem_symmDiff]; exact Or.inl ⟨hA, hB⟩
      rw [(H.partialDual A).tau0PartialDual_apply_of_notMem (by rwa [partialDualFlags_partialDual]),
        partialDual_tau0, H.tau0PartialDual_apply_of_mem hA,
        H.tau0PartialDual_apply_of_mem hAB]
    · have hAB : x ∈ H.partialDualFlags (symmDiff A B) := by
        rw [partialDualFlags_symmDiff, Set.mem_symmDiff]; exact Or.inr ⟨hB, hA⟩
      rw [(H.partialDual A).tau0PartialDual_apply_of_mem (by rwa [partialDualFlags_partialDual]),
        partialDual_tau2, H.tau2PartialDual_apply_of_notMem hA,
        H.tau0PartialDual_apply_of_mem hAB]
    · have hAB : x ∉ H.partialDualFlags (symmDiff A B) := by
        rw [partialDualFlags_symmDiff, Set.mem_symmDiff]; tauto
      rw [(H.partialDual A).tau0PartialDual_apply_of_notMem (by rwa [partialDualFlags_partialDual]),
        partialDual_tau0, H.tau0PartialDual_apply_of_notMem hA,
        H.tau0PartialDual_apply_of_notMem hAB]
  · simp
  · simp only [partialDual_tau2]
    by_cases hA : x ∈ H.partialDualFlags A <;> by_cases hB : x ∈ H.partialDualFlags B
    · have hAB : x ∉ H.partialDualFlags (symmDiff A B) := by
        rw [partialDualFlags_symmDiff, Set.mem_symmDiff]; tauto
      rw [(H.partialDual A).tau2PartialDual_apply_of_mem (by rwa [partialDualFlags_partialDual]),
        partialDual_tau0, H.tau0PartialDual_apply_of_mem hA,
        H.tau2PartialDual_apply_of_notMem hAB]
    · have hAB : x ∈ H.partialDualFlags (symmDiff A B) := by
        rw [partialDualFlags_symmDiff, Set.mem_symmDiff]; exact Or.inl ⟨hA, hB⟩
      rw [(H.partialDual A).tau2PartialDual_apply_of_notMem (by rwa [partialDualFlags_partialDual]),
        partialDual_tau2, H.tau2PartialDual_apply_of_mem hA,
        H.tau2PartialDual_apply_of_mem hAB]
    · have hAB : x ∈ H.partialDualFlags (symmDiff A B) := by
        rw [partialDualFlags_symmDiff, Set.mem_symmDiff]; exact Or.inr ⟨hB, hA⟩
      rw [(H.partialDual A).tau2PartialDual_apply_of_mem (by rwa [partialDualFlags_partialDual]),
        partialDual_tau0, H.tau0PartialDual_apply_of_notMem hA,
        H.tau2PartialDual_apply_of_mem hAB]
    · have hAB : x ∉ H.partialDualFlags (symmDiff A B) := by
        rw [partialDualFlags_symmDiff, Set.mem_symmDiff]; tauto
      rw [(H.partialDual A).tau2PartialDual_apply_of_notMem (by rwa [partialDualFlags_partialDual]),
        partialDual_tau2, H.tau2PartialDual_apply_of_notMem hA,
        H.tau2PartialDual_apply_of_notMem hAB]

/-- Partial duality on any hyperedge subset `A` is an involution. -/
theorem partialDual_partialDual_self (A : Set H.Hyperedge) :
    (H.partialDual A).partialDual ((H.partialDualHyperedgeEquiv A).symm '' A) = H := by
  rw [partialDual_partialDual, symmDiff_self, Set.bot_eq_empty, partialDual_empty]

end PartialDual

/-! ### Non-preservation of bipartiteness witness -/

/-- Partial duality does not preserve bipartiteness in general: `sphericalDipole` is bipartite,
whereas its total partial dual `sphericalDipole.partialDual Set.univ` has a single vertex and is
therefore not bipartite. -/
theorem sphericalDipole_partialDual_univ :
    Fintype.card (sphericalDipole.partialDual Set.univ).Vertex = 1 ∧
      ¬(sphericalDipole.partialDual Set.univ).IsBipartite := by
  let D := sphericalDipole.partialDual Set.univ
  have htau1 : D.tau1 = sphericalDipole.tau1 := by
    dsimp [D]; rw [partialDual_tau1]
  have htau2 : D.tau2 = sphericalDipole.tau0 := by
    dsimp [D]; rw [partialDual_tau2, tau2PartialDual_univ]
  have hv_all : ∀ x : Fin 4, D.vertexOf x = D.vertexOf 0 := by
    intro x
    rw [eq_comm, D.vertexOf_eq_vertexOf_iff, htau1, htau2]
    fin_cases x
    · exact Or.inl (Equiv.Perm.SameCycle.refl _ _)
    · exact Or.inr ⟨0, by decide⟩
    · exact Or.inr ⟨1, by decide⟩
    · exact Or.inl ⟨1, by decide⟩
  have hcard : Fintype.card D.Vertex = 1 := by
    rw [Fintype.card_eq_one_iff]
    refine ⟨D.vertexOf 0, fun v ↦ ?_⟩
    obtain ⟨x, rfl⟩ := D.vertexOf_surjective v
    exact hv_all x
  have hnb : ¬D.IsBipartite :=
    D.not_isBipartite_of_vertexOf_tau0_eq (hv_all (D.tau0 0))
  exact ⟨hcard, hnb⟩

end PaperLib.FlagHypermap
