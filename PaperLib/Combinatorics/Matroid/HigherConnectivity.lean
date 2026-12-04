module

public import PaperLib.Combinatorics.Matroid.Flat
public import PaperLib.Combinatorics.StructuralDecomposition.MatroidConnectivity
public import PaperLib.Combinatorics.StructuralDecomposition.TutteExcludedMinor

/-!
# Matroid Girth, Vertical and Cyclic Separations, and Higher Connectivity

This module develops extended circuit girth (`Matroid.girth`), vertical separations and vertical
connectivity (`Matroid.IsVerticalSeparation`, `Matroid.verticalConn`,
`Matroid.VerticallyConnected`), cyclic separations and cyclic connectivity
(`Matroid.IsCyclicSeparation`, `Matroid.cyclicConn`), quantitative Tutte connectivity
(`Matroid.tutteConnectivity`), Oxley's Tutte–vertical–cyclic and Tutte–vertical–girth connectivity
theorems, Cunningham's rank-preserving restriction monotonicity for vertical connectivity, and
ground-set nullity monotonicity across matroid minors.

## Main declarations
- `Matroid.girth`: extended circuit girth `sInf {k : ℕ∞ | ∃ C, M.IsCircuit C ∧ C.encard = k}`, with
  `Matroid.girth_eq_top_iff_forall_not_isCircuit`, `Matroid.girth_eq_top_iff_indep_ground`,
  `Matroid.Iso.girth_eq`, `Matroid.girth_anti_of_isRestriction`, `Matroid.one_le_girth`, and
  `Matroid.unif_girth_eq`.
- `Matroid.IsVerticalSeparation`, `Matroid.verticalConn`, `Matroid.VerticallyConnected`: vertical
  `k`-separations, `ℕ∞`-valued vertical connectivity, and vertical `k`-connectivity, with
  `Matroid.verticallyConnected_iff_le_verticalConn` and
  `Matroid.verticalConn_eq_top_of_rank_le_one`.
- `Matroid.IsCyclicSeparation`, `Matroid.cyclicConn`, `Matroid.tutteConnectivity`: dual cyclic
  `k`-separations, primal rank-nullity and exact-separation characterizations
  (`Matroid.isCyclicSeparation_iff_nullity`, `Matroid.isCyclicSeparation_iff_of_tutteConn_eq`),
  cyclic connectivity, and quantitative Tutte connectivity (`Matroid.tutteConnectivity_dual_eq`).
- `Matroid.tutteConnectivity_eq_min_verticalConn_cyclicConn_or`,
  `Matroid.tutteConnectivity_eq_min_verticalConn_cyclicConn_of_lt`, and
  `Matroid.exists_four_elem_tutteConnectivity_ne_min_verticalConn_cyclicConn`: Oxley's Proposition
  8.6.6 refined for `ℕ∞`-valued connectivities together with its exact `4`-element self-dual rank
  boundary witness over `ZMod 2`.
- `Matroid.tutteConnectivity_eq_min_verticalConn_girth`: Oxley's Theorem 8.6.4 relating Tutte
  connectivity, vertical connectivity, and girth outside uniform matroids `unif r n`
  (`2 * r ≤ n + 1`).
- `Matroid.verticalConn_delete_singleton_le`, `Matroid.verticalConn_le_of_isRestriction_rank_eq`,
  `Matroid.VerticallyConnected.of_isRestriction_rank_eq`: Cunningham's Proposition 3 on
  rank-preserving restrictions, plus `Matroid.nullity_ground_le_of_isMinor` and
  `Matroid.nullity_ground_le_of_hasIsoMinor`.
-/

@[expose] public section

open Set

namespace Matroid

/-! ### 1. Extended Circuit Girth -/

section Girth

variable {α β : Type*} {M N : Matroid α} {P : Matroid β} {C : Set α} {q : ℕ∞}

/-- The extended girth `M.girth : ℕ∞` of a matroid `M` is the infimum of `C.encard` over all
circuits `C` of `M`, equal to `⊤` when `M` has no finite circuits. -/
noncomputable def girth (M : Matroid α) : ℕ∞ :=
  sInf {k : ℕ∞ | ∃ C, M.IsCircuit C ∧ C.encard = k}

/-- Unfolded definition of `Matroid.girth`. -/
lemma girth_def (M : Matroid α) :
    M.girth = sInf {k : ℕ∞ | ∃ C, M.IsCircuit C ∧ C.encard = k} := rfl

/-- Every circuit `C` of `M` has extended cardinality at least `M.girth`. -/
lemma girth_le_of_isCircuit (hC : M.IsCircuit C) : M.girth ≤ C.encard :=
  sInf_le ⟨C, hC, rfl⟩

/-- Lower-bound characterization of `Matroid.girth`: `q ≤ M.girth` if and only if `q ≤ C.encard`
for every circuit `C` of `M`. -/
lemma le_girth_iff : q ≤ M.girth ↔ ∀ ⦃C : Set α⦄, M.IsCircuit C → q ≤ C.encard := by
  rw [girth_def, le_sInf_iff]
  exact ⟨fun h C hC ↦ h C.encard ⟨C, hC, rfl⟩, by rintro h _ ⟨C, hC, rfl⟩; exact h hC⟩

/-- If `M` has no circuits, then `M.girth = ⊤`. -/
lemma girth_eq_top_of_forall_not_isCircuit (h : ∀ C, ¬ M.IsCircuit C) : M.girth = ⊤ := by
  rw [girth_def, sInf_eq_top]
  rintro _ ⟨C, hC, rfl⟩
  exact (h C hC).elim

/-- In a finitary matroid, `M.girth = ⊤` if and only if `M` has no circuits. -/
theorem girth_eq_top_iff_forall_not_isCircuit [M.Finitary] :
    M.girth = ⊤ ↔ ∀ C, ¬ M.IsCircuit C := by
  refine ⟨fun htop C hC ↦ ?_, girth_eq_top_of_forall_not_isCircuit⟩
  have hle := girth_le_of_isCircuit hC
  rw [htop, top_le_iff, encard_eq_top_iff] at hle
  exact hle hC.finite

/-- In a finitary matroid, `M.girth = ⊤` if and only if the ground set `M.E` is independent. -/
theorem girth_eq_top_iff_indep_ground [M.Finitary] :
    M.girth = ⊤ ↔ M.Indep M.E := by
  rw [girth_eq_top_iff_forall_not_isCircuit, indep_iff_forall_subset_not_isCircuit Subset.rfl]
  exact ⟨fun h C _ ↦ h C, fun h C hC ↦ h C hC.subset_ground hC⟩

/-- If `M.girth < ⊤`, there exists a finite circuit `C` of `M` achieving `C.encard = M.girth`. -/
lemma exists_isCircuit_encard_eq_girth (h : M.girth < ⊤) :
    ∃ C, M.IsCircuit C ∧ C.Finite ∧ C.encard = M.girth := by
  have hne : {k : ℕ∞ | ∃ C, M.IsCircuit C ∧ C.encard = k}.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    rw [girth_def, hemp, sInf_empty] at h
    exact lt_irrefl ⊤ h
  obtain ⟨C, hC, hEq⟩ := csInf_mem hne
  refine ⟨C, hC, ?_, hEq⟩
  rw [← encard_lt_top_iff, hEq]
  exact h

/-- Bundled matroid isomorphisms preserve extended circuit girth. -/
theorem Iso.girth_eq (e : M.Iso P) : M.girth = P.girth := by
  refine le_antisymm ?_ ?_
  · refine le_girth_iff.mpr fun C hC ↦ ?_
    have hCE : C ⊆ P.E := hC.subset_ground
    rw [← e.symm.encard_image hCE]
    exact girth_le_of_isCircuit ((e.symm.isCircuit_image_iff hCE).mpr hC)
  · refine le_girth_iff.mpr fun C hC ↦ ?_
    have hCE : C ⊆ M.E := hC.subset_ground
    rw [← e.encard_image hCE]
    exact girth_le_of_isCircuit ((e.isCircuit_image_iff hCE).mpr hC)

/-- Propositional matroid isomorphism (`IsIso`) preserves extended circuit girth. -/
theorem IsIso.girth_eq (h : M.IsIso P) : M.girth = P.girth :=
  let ⟨e⟩ := h; e.girth_eq

/-- Extended circuit girth is antitone under matroid restriction: if `N ≤r M`, then
`M.girth ≤ N.girth`. -/
theorem girth_anti_of_isRestriction (h : N ≤r M) : M.girth ≤ N.girth := by
  obtain ⟨R, hR, rfl⟩ := h
  exact le_girth_iff.mpr fun _ hC ↦ girth_le_of_isCircuit ((restrict_isCircuit_iff hR).mp hC).1

/-- Extended circuit girth does not decrease under element deletion: `M.girth ≤ (M ＼ D).girth`. -/
lemma girth_le_delete (M : Matroid α) (D : Set α) : M.girth ≤ (M ＼ D).girth :=
  girth_anti_of_isRestriction (delete_isRestriction M D)

/-- Every matroid has extended circuit girth at least `1`. -/
theorem one_le_girth (M : Matroid α) : 1 ≤ M.girth :=
  le_girth_iff.mpr fun _ hC ↦ one_le_encard_iff_nonempty.mpr hC.nonempty

/-- In a loopless matroid, extended circuit girth is at least `2`. -/
lemma two_le_girth_of_loopless [M.Loopless] : 2 ≤ M.girth :=
  le_girth_iff.mpr fun C hC ↦ by
    by_contra! hlt
    have hle : C.encard ≤ 1 := Order.le_of_lt_add_one (show C.encard < 1 + 1 from hlt)
    obtain ⟨e, rfl⟩ := (encard_le_one_iff_eq.mp hle).resolve_left hC.nonempty.ne_empty
    exact M.not_isLoop e (singleton_isCircuit.mp hC)

/-- In a simple matroid, extended circuit girth is at least `3`. -/
lemma three_le_girth_of_simple [M.Simple] : 3 ≤ M.girth :=
  le_girth_iff.mpr fun _ hC ↦ hC.three_le_encard

/-- Exact girth formula for the canonical uniform matroid `unif r n` ($U_{r,n}$): equal to
`r + 1` when `r < n`, and `⊤` when `n ≤ r`. -/
@[simp] theorem unif_girth_eq (r n : ℕ) :
    (unif r n).girth = if r < n then (r + 1 : ℕ∞) else ⊤ := by
  split_ifs with hrn
  · refine le_antisymm ?_ (le_girth_iff.mpr fun C hC ↦ (unif_isCircuit_iff.mp hC).ge)
    have hle : ((r + 1 : ℕ) : ℕ∞) ≤ (univ : Set (Fin n)).encard := by
      rw [show (univ : Set (Fin n)).encard = (n : ℕ∞) by simp]
      exact Nat.cast_le.mpr hrn
    obtain ⟨C, _, hCcard⟩ := exists_subset_encard_eq hle
    have hcard' : C.encard = (r : ℕ∞) + 1 := by simpa using hCcard
    exact (girth_le_of_isCircuit (unif_isCircuit_iff.mpr hcard')).trans_eq hcard'
  · refine girth_eq_top_iff_indep_ground.mpr ?_
    rw [unif_ground, unif_indep_iff, show (univ : Set (Fin n)).encard = (n : ℕ∞) by simp]
    exact Nat.cast_le.mpr (not_lt.mp hrn)

end Girth

/-! ### 2. Vertical, Cyclic, and Tutte Separations and Connectivities -/

section Separations

variable {α β : Type*} {M : Matroid α} {N : Matroid β} {X : Set α} {k ℓ : ℕ} {q : ℕ∞}

/-- For `1 ≤ k`, a subset `X ⊆ M.E` defines a *vertical `k`-separation* `(X, M.E \ X)` of `M` if
`k ≤ M.rk X`, `k ≤ M.rk (M.E \ X)`, and `M.tutteConn X ≤ k - 1`. -/
def IsVerticalSeparation (M : Matroid α) (k : ℕ) (X : Set α) : Prop :=
  1 ≤ k ∧ X ⊆ M.E ∧ k ≤ M.rk X ∧ k ≤ M.rk (M.E \ X) ∧ M.tutteConn X ≤ k - 1

/-- Unfolded definition of `Matroid.IsVerticalSeparation`. -/
lemma isVerticalSeparation_def (M : Matroid α) (k : ℕ) (X : Set α) :
    M.IsVerticalSeparation k X =
      (1 ≤ k ∧ X ⊆ M.E ∧ k ≤ M.rk X ∧ k ≤ M.rk (M.E \ X) ∧ M.tutteConn X ≤ k - 1) := rfl

/-- Characterization of `Matroid.IsVerticalSeparation`. -/
@[simp, grind =] lemma isVerticalSeparation_iff :
    M.IsVerticalSeparation k X ↔
      1 ≤ k ∧ X ⊆ M.E ∧ k ≤ M.rk X ∧ k ≤ M.rk (M.E \ X) ∧ M.tutteConn X ≤ k - 1 := Iff.rfl

/-- Every vertical `k`-separation satisfies `1 ≤ k`. -/
lemma IsVerticalSeparation.one_le (h : M.IsVerticalSeparation k X) : 1 ≤ k := h.1

/-- Every vertical `k`-separation is contained in the ground set `M.E`. -/
lemma IsVerticalSeparation.subset_ground (h : M.IsVerticalSeparation k X) : X ⊆ M.E := h.2.1

/-- Every vertical `k`-separation satisfies `k ≤ M.rk X`. -/
lemma IsVerticalSeparation.le_rk (h : M.IsVerticalSeparation k X) : k ≤ M.rk X := h.2.2.1

/-- The ground-set complement of a vertical `k`-separation satisfies `k ≤ M.rk (M.E \ X)`. -/
lemma IsVerticalSeparation.le_rk_compl (h : M.IsVerticalSeparation k X) :
    k ≤ M.rk (M.E \ X) := h.2.2.2.1

/-- Every vertical `k`-separation has Tutte connectivity at most `k - 1`. -/
lemma IsVerticalSeparation.tutteConn_le (h : M.IsVerticalSeparation k X) :
    M.tutteConn X ≤ k - 1 := h.2.2.2.2

/-- Ground-set complementation preserves vertical `k`-separations. -/
lemma IsVerticalSeparation.compl (h : M.IsVerticalSeparation k X) :
    M.IsVerticalSeparation k (M.E \ X) :=
  ⟨h.one_le, sdiff_subset, h.le_rk_compl,
    by rw [sdiff_sdiff_cancel_left h.subset_ground]; exact h.le_rk,
    by rw [tutteConn_compl]; exact h.tutteConn_le⟩

/-- In any finite matroid, every vertical `k`-separation is a Tutte `k`-separation. -/
lemma IsVerticalSeparation.isTutteSeparation [M.Finite] (h : M.IsVerticalSeparation k X) :
    M.IsTutteSeparation k X :=
  ⟨h.one_le, h.subset_ground, h.le_rk.trans (rk_le_ncard (M.set_finite X h.subset_ground)),
    h.le_rk_compl.trans (rk_le_ncard M.ground_finite.sdiff), h.tutteConn_le⟩

/-- Bundled matroid isomorphisms transport vertical `k`-separations forward. -/
lemma IsVerticalSeparation.iso_image (h : M.IsVerticalSeparation k X) (e : M.Iso N) :
    N.IsVerticalSeparation k (e.image X) :=
  ⟨h.one_le, e.image_subset_ground X, by rw [e.rk_image h.subset_ground]; exact h.le_rk,
    by rw [← e.image_ground, ← e.image_sdiff, e.rk_image sdiff_subset]; exact h.le_rk_compl,
    by rw [e.tutteConn_image h.subset_ground]; exact h.tutteConn_le⟩

/-- Bundled matroid isomorphisms preserve and reflect vertical `k`-separations on ground subsets. -/
theorem Iso.isVerticalSeparation_image_iff (e : M.Iso N) (hX : X ⊆ M.E) :
    N.IsVerticalSeparation k (e.image X) ↔ M.IsVerticalSeparation k X :=
  ⟨fun h ↦ by simpa [e.symm_image_image hX] using h.iso_image e.symm, fun h ↦ h.iso_image e⟩

/-- In a finite-rank matroid, any vertical `k`-separation satisfies `k < M.rank`. -/
lemma IsVerticalSeparation.lt_rank [RankFinite M] (h : M.IsVerticalSeparation k X) :
    k < M.rank := by
  have h1 := M.tutteConn_add_rank X
  have h2 := h.le_rk
  have h3 := h.le_rk_compl
  have h4 := h.tutteConn_le
  have h5 := h.one_le
  omega

/-- The *vertical connectivity* `M.verticalConn : ℕ∞` of a matroid `M` is the least `k : ℕ` for
which `M` admits a vertical `k`-separation, or `⊤` if no vertical separation exists. -/
noncomputable def verticalConn (M : Matroid α) : ℕ∞ :=
  sInf {k : ℕ∞ | ∃ (n : ℕ) (X : Set α), (n : ℕ∞) = k ∧ M.IsVerticalSeparation n X}

/-- Unfolded definition of `Matroid.verticalConn`. -/
lemma verticalConn_def (M : Matroid α) :
    M.verticalConn =
      sInf {k : ℕ∞ | ∃ (n : ℕ) (X : Set α), (n : ℕ∞) = k ∧ M.IsVerticalSeparation n X} := rfl

/-- Any vertical `k`-separation witnesses `M.verticalConn ≤ k`. -/
lemma verticalConn_le_of_isVerticalSeparation (h : M.IsVerticalSeparation k X) :
    M.verticalConn ≤ (k : ℕ∞) :=
  sInf_le ⟨k, X, rfl, h⟩

/-- Lower-bound characterization of `Matroid.verticalConn`: `q ≤ M.verticalConn` iff `(n : ℕ∞) ≥ q`
for every vertical `n`-separation of `M`. -/
lemma le_verticalConn_iff :
    q ≤ M.verticalConn ↔ ∀ (n : ℕ) (X : Set α), M.IsVerticalSeparation n X → q ≤ (n : ℕ∞) := by
  rw [verticalConn_def, le_sInf_iff]
  exact ⟨fun h n X hn ↦ h (n : ℕ∞) ⟨n, X, rfl, hn⟩,
    by rintro h _ ⟨n, X, rfl, hn⟩; exact h n X hn⟩

/-- Every matroid has vertical connectivity at least `1`. -/
lemma one_le_verticalConn (M : Matroid α) : 1 ≤ M.verticalConn :=
  le_verticalConn_iff.mpr fun _ _ h ↦ Nat.cast_le.mpr h.one_le

/-- If `M.verticalConn < ⊤`, there exist `k : ℕ` and `X ⊆ M.E` achieving `M.verticalConn = k` as a
vertical `k`-separation with `M.tutteConn X = k - 1`. -/
lemma exists_isVerticalSeparation_eq_verticalConn (h : M.verticalConn < ⊤) :
    ∃ (k : ℕ) (X : Set α),
      (k : ℕ∞) = M.verticalConn ∧ M.IsVerticalSeparation k X ∧ M.tutteConn X = k - 1 := by
  have hne :
      {k : ℕ∞ | ∃ (n : ℕ) (X : Set α), (n : ℕ∞) = k ∧ M.IsVerticalSeparation n X}.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    rw [verticalConn_def, hemp, sInf_empty] at h
    exact lt_irrefl ⊤ h
  obtain ⟨k, X, hk, hsep⟩ := csInf_mem hne
  rw [← verticalConn_def] at hk
  refine ⟨k, X, hk, hsep, le_antisymm hsep.tutteConn_le ?_⟩
  by_contra hlt
  have hsep' : M.IsVerticalSeparation (M.tutteConn X + 1) X :=
    ⟨by omega, hsep.subset_ground, by have := hsep.le_rk; omega,
      by have := hsep.le_rk_compl; omega, by omega⟩
  have hle : M.verticalConn ≤ ((M.tutteConn X + 1 : ℕ) : ℕ∞) :=
    verticalConn_le_of_isVerticalSeparation hsep'
  rw [← hk, Nat.cast_le] at hle
  omega

/-- Bundled matroid isomorphisms preserve vertical connectivity. -/
theorem Iso.verticalConn_eq (e : M.Iso N) : M.verticalConn = N.verticalConn := by
  refine le_antisymm ?_ ?_
  · exact le_verticalConn_iff.mpr fun n Y hY ↦
      verticalConn_le_of_isVerticalSeparation (hY.iso_image e.symm)
  · exact le_verticalConn_iff.mpr fun n X hX ↦
      verticalConn_le_of_isVerticalSeparation (hX.iso_image e)

/-- Propositional matroid isomorphism (`IsIso`) preserves vertical connectivity. -/
theorem IsIso.verticalConn_eq (h : M.IsIso N) : M.verticalConn = N.verticalConn :=
  let ⟨e⟩ := h; e.verticalConn_eq

/-- Every finite-rank matroid of rank at most `1` has `M.verticalConn = ⊤`. -/
theorem verticalConn_eq_top_of_rank_le_one [RankFinite M] (hr : M.rank ≤ 1) :
    M.verticalConn = ⊤ := by
  rw [verticalConn_def, sInf_eq_top]
  rintro _ ⟨n, X, rfl, hsep⟩
  have hlt := hsep.lt_rank
  have h1 := hsep.one_le
  omega

/-- A matroid `M` is *vertically `k`-connected* if it admits no vertical `ℓ`-separation for any
`1 ≤ ℓ < k`. -/
def VerticallyConnected (M : Matroid α) (k : ℕ) : Prop :=
  ∀ ℓ, 1 ≤ ℓ → ℓ < k → ∀ X, ¬ M.IsVerticalSeparation ℓ X

/-- Unfolded definition of `Matroid.VerticallyConnected`. -/
lemma verticallyConnected_def (M : Matroid α) (k : ℕ) :
    M.VerticallyConnected k = (∀ ℓ, 1 ≤ ℓ → ℓ < k → ∀ X, ¬ M.IsVerticalSeparation ℓ X) := rfl

/-- Characterization of `Matroid.VerticallyConnected` via `Matroid.verticalConn`: `M` is vertically
`k`-connected if and only if `(k : ℕ∞) ≤ M.verticalConn`. -/
@[simp, grind =] theorem verticallyConnected_iff_le_verticalConn :
    M.VerticallyConnected k ↔ (k : ℕ∞) ≤ M.verticalConn := by
  rw [VerticallyConnected, le_verticalConn_iff]
  refine ⟨fun h n X hsep ↦ ?_, fun h ℓ _ hℓk X hsep ↦ ?_⟩
  · by_contra hlt
    rw [not_le, Nat.cast_lt] at hlt
    exact h n hsep.one_le hlt X hsep
  · exact (Nat.cast_lt.mpr hℓk).not_ge (h ℓ X hsep)

/-- Bundled matroid isomorphisms preserve vertical `k`-connectivity. -/
theorem Iso.verticallyConnected_iff (e : M.Iso N) :
    M.VerticallyConnected k ↔ N.VerticallyConnected k := by
  rw [verticallyConnected_iff_le_verticalConn, verticallyConnected_iff_le_verticalConn,
    e.verticalConn_eq]

/-- Propositional matroid isomorphism (`IsIso`) preserves vertical `k`-connectivity. -/
theorem IsIso.verticallyConnected_iff (h : M.IsIso N) :
    M.VerticallyConnected k ↔ N.VerticallyConnected k :=
  let ⟨e⟩ := h; e.verticallyConnected_iff

/-- Downward monotonicity of vertical `k`-connectivity in the connectivity parameter: if `ℓ ≤ k`
and `M` is vertically `k`-connected, then `M` is vertically `ℓ`-connected. -/
lemma verticallyConnected_mono (hℓk : ℓ ≤ k) (h : M.VerticallyConnected k) :
    M.VerticallyConnected ℓ :=
  verticallyConnected_iff_le_verticalConn.mpr <|
    (Nat.cast_le.mpr hℓk).trans (verticallyConnected_iff_le_verticalConn.mp h)

/-- A subset `X ⊆ M.E` defines a *cyclic `k`-separation* of `M` if `X` is a vertical
`k`-separation of the dual matroid `M✶`. -/
def IsCyclicSeparation (M : Matroid α) (k : ℕ) (X : Set α) : Prop :=
  M✶.IsVerticalSeparation k X

/-- Unfolded definition of `Matroid.IsCyclicSeparation`. -/
lemma isCyclicSeparation_def (M : Matroid α) (k : ℕ) (X : Set α) :
    M.IsCyclicSeparation k X = M✶.IsVerticalSeparation k X := rfl

/-- Characterization of `Matroid.IsCyclicSeparation` via dual vertical separations. -/
@[simp, grind =] lemma isCyclicSeparation_iff :
    M.IsCyclicSeparation k X ↔ M✶.IsVerticalSeparation k X := Iff.rfl

/-- Duality involution between cyclic and vertical separations: `M✶` has `X` as a cyclic
`k`-separation iff `M` has `X` as a vertical `k`-separation. -/
lemma isCyclicSeparation_dual_iff :
    M✶.IsCyclicSeparation k X ↔ M.IsVerticalSeparation k X := by
  rw [isCyclicSeparation_iff, dual_dual]

/-- Ground-set complementation preserves cyclic `k`-separations. -/
lemma IsCyclicSeparation.compl (h : M.IsCyclicSeparation k X) :
    M.IsCyclicSeparation k (M.E \ X) := by
  simpa [IsCyclicSeparation] using IsVerticalSeparation.compl h

/-- In any finite matroid, every cyclic `k`-separation is a Tutte `k`-separation. -/
lemma IsCyclicSeparation.isTutteSeparation [M.Finite] (h : M.IsCyclicSeparation k X) :
    M.IsTutteSeparation k X :=
  isTutteSeparation_dual_iff.mp (IsVerticalSeparation.isTutteSeparation h)

/-- Bundled matroid isomorphisms preserve and reflect cyclic `k`-separations on ground subsets. -/
theorem Iso.isCyclicSeparation_image_iff (e : M.Iso N) (hX : X ⊆ M.E) :
    N.IsCyclicSeparation k (e.image X) ↔ M.IsCyclicSeparation k X := by
  simpa [IsCyclicSeparation] using e.dual.isVerticalSeparation_image_iff (show X ⊆ M✶.E from hX)

/-- Primal rank-nullity characterization of cyclic `k`-separations on a finite matroid: `X` is a
cyclic `k`-separation of `M` if and only if `1 ≤ k`, `X ⊆ M.E`, `M.tutteConn X ≤ k - 1`, and both
sides have nullity at least `k - M.tutteConn X`. -/
theorem isCyclicSeparation_iff_nullity [M.Finite] :
    M.IsCyclicSeparation k X ↔
      1 ≤ k ∧ X ⊆ M.E ∧ k ≤ M.tutteConn X + M.nullity X ∧
        k ≤ M.tutteConn X + M.nullity (M.E \ X) ∧ M.tutteConn X ≤ k - 1 := by
  rw [isCyclicSeparation_iff, isVerticalSeparation_iff, dual_ground, dual_tutteConn_eq]
  refine and_congr_right fun _ ↦ and_congr_right fun hXE ↦ ?_
  have h1 := M.dual_rk_add_rank hXE
  have h2 := M.dual_rk_add_rank (X := M.E \ X) sdiff_subset
  rw [sdiff_sdiff_cancel_left hXE] at h2
  have h3 := M.tutteConn_add_rank X
  have h4 : M.rk X + M.nullity X = X.ncard := by
    simpa [inter_eq_self_of_subset_left hXE] using
      M.rk_add_nullity (X := X) (by rw [inter_eq_self_of_subset_left hXE]; exact M.set_finite X hXE)
  have h5 : M.rk (M.E \ X) + M.nullity (M.E \ X) = (M.E \ X).ncard := by
    simpa [inter_eq_self_of_subset_left sdiff_subset] using
      M.rk_add_nullity (X := M.E \ X)
        (by rw [inter_eq_self_of_subset_left sdiff_subset]; exact M.ground_finite.sdiff)
  omega

/-- Exact-separation characterization of cyclic `k`-separations on a finite matroid: when
`M.tutteConn X = k - 1`, `X` is a cyclic `k`-separation of `M` if and only if `1 ≤ k`, `X ⊆ M.E`,
`M.rk X < X.ncard`, and `M.rk (M.E \ X) < (M.E \ X).ncard` (i.e. both sides are dependent). -/
theorem isCyclicSeparation_iff_of_tutteConn_eq [M.Finite] (htc : M.tutteConn X = k - 1) :
    M.IsCyclicSeparation k X ↔
      1 ≤ k ∧ X ⊆ M.E ∧ M.rk X < X.ncard ∧ M.rk (M.E \ X) < (M.E \ X).ncard := by
  rw [isCyclicSeparation_iff_nullity, htc]
  refine and_congr_right fun hk ↦ and_congr_right fun hXE ↦ ?_
  have h1 : M.rk X + M.nullity X = X.ncard := by
    simpa [inter_eq_self_of_subset_left hXE] using
      M.rk_add_nullity (X := X) (by rw [inter_eq_self_of_subset_left hXE]; exact M.set_finite X hXE)
  have h2 : M.rk (M.E \ X) + M.nullity (M.E \ X) = (M.E \ X).ncard := by
    simpa [inter_eq_self_of_subset_left sdiff_subset] using
      M.rk_add_nullity (X := M.E \ X)
        (by rw [inter_eq_self_of_subset_left sdiff_subset]; exact M.ground_finite.sdiff)
  omega

/-- The *cyclic connectivity* `M.cyclicConn : ℕ∞` of a matroid `M` is the vertical connectivity of
its dual `M✶`. -/
noncomputable def cyclicConn (M : Matroid α) : ℕ∞ :=
  M✶.verticalConn

/-- Unfolded definition of `Matroid.cyclicConn`. -/
lemma cyclicConn_def (M : Matroid α) : M.cyclicConn = M✶.verticalConn := rfl

/-- Cyclic connectivity of the dual matroid recovers vertical connectivity. -/
@[simp] lemma cyclicConn_dual (M : Matroid α) : M✶.cyclicConn = M.verticalConn := by
  rw [cyclicConn_def, dual_dual]

/-- Any cyclic `k`-separation witnesses `M.cyclicConn ≤ k`. -/
lemma cyclicConn_le_of_isCyclicSeparation (h : M.IsCyclicSeparation k X) :
    M.cyclicConn ≤ (k : ℕ∞) :=
  verticalConn_le_of_isVerticalSeparation h

/-- Lower-bound characterization of `Matroid.cyclicConn`. -/
lemma le_cyclicConn_iff :
    q ≤ M.cyclicConn ↔ ∀ (n : ℕ) (X : Set α), M.IsCyclicSeparation n X → q ≤ (n : ℕ∞) :=
  le_verticalConn_iff

/-- Bundled matroid isomorphisms preserve cyclic connectivity. -/
theorem Iso.cyclicConn_eq (e : M.Iso N) : M.cyclicConn = N.cyclicConn :=
  e.dual.verticalConn_eq

/-- Propositional matroid isomorphism (`IsIso`) preserves cyclic connectivity. -/
theorem IsIso.cyclicConn_eq (h : M.IsIso N) : M.cyclicConn = N.cyclicConn :=
  let ⟨e⟩ := h; e.cyclicConn_eq

/-- The quantitative *Tutte connectivity* `M.tutteConnectivity : ℕ∞` of a matroid `M` is the least
`k : ℕ` for which `M` admits a Tutte `k`-separation, or `⊤` if no Tutte separation exists. -/
noncomputable def tutteConnectivity (M : Matroid α) : ℕ∞ :=
  sInf {k : ℕ∞ | ∃ (n : ℕ) (X : Set α), (n : ℕ∞) = k ∧ M.IsTutteSeparation n X}

/-- Unfolded definition of `Matroid.tutteConnectivity`. -/
lemma tutteConnectivity_def (M : Matroid α) :
    M.tutteConnectivity =
      sInf {k : ℕ∞ | ∃ (n : ℕ) (X : Set α), (n : ℕ∞) = k ∧ M.IsTutteSeparation n X} := rfl

/-- Any Tutte `k`-separation witnesses `M.tutteConnectivity ≤ k`. -/
lemma tutteConnectivity_le_of_isTutteSeparation (h : M.IsTutteSeparation k X) :
    M.tutteConnectivity ≤ (k : ℕ∞) :=
  sInf_le ⟨k, X, rfl, h⟩

/-- Lower-bound characterization of `Matroid.tutteConnectivity`. -/
lemma le_tutteConnectivity_iff :
    q ≤ M.tutteConnectivity ↔ ∀ (n : ℕ) (X : Set α), M.IsTutteSeparation n X → q ≤ (n : ℕ∞) := by
  rw [tutteConnectivity_def, le_sInf_iff]
  exact ⟨fun h n X hn ↦ h (n : ℕ∞) ⟨n, X, rfl, hn⟩,
    by rintro h _ ⟨n, X, rfl, hn⟩; exact h n X hn⟩

/-- Every matroid has Tutte connectivity at least `1`. -/
lemma one_le_tutteConnectivity (M : Matroid α) : 1 ≤ M.tutteConnectivity :=
  le_tutteConnectivity_iff.mpr fun _ _ h ↦ Nat.cast_le.mpr h.one_le

/-- If `M.tutteConnectivity < ⊤`, there exist `k : ℕ` and `X ⊆ M.E` achieving
`M.tutteConnectivity = k` as an exact Tutte `k`-separation (`M.tutteConn X = k - 1`). -/
lemma exists_isTutteSeparation_eq_tutteConnectivity (h : M.tutteConnectivity < ⊤) :
    ∃ (k : ℕ) (X : Set α),
      (k : ℕ∞) = M.tutteConnectivity ∧ M.IsTutteSeparation k X ∧ M.tutteConn X = k - 1 := by
  have hne :
      {k : ℕ∞ | ∃ (n : ℕ) (X : Set α), (n : ℕ∞) = k ∧ M.IsTutteSeparation n X}.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    rw [tutteConnectivity_def, hemp, sInf_empty] at h
    exact lt_irrefl ⊤ h
  obtain ⟨k, X, hk, hsep⟩ := csInf_mem hne
  rw [← tutteConnectivity_def] at hk
  refine ⟨k, X, hk, hsep, le_antisymm hsep.tutteConn_le ?_⟩
  by_contra hlt
  have hsep' : M.IsTutteSeparation (M.tutteConn X + 1) X :=
    ⟨by omega, hsep.subset_ground, by have := hsep.le_ncard; omega,
      by have := hsep.le_ncard_compl; omega, by omega⟩
  have hle : M.tutteConnectivity ≤ ((M.tutteConn X + 1 : ℕ) : ℕ∞) :=
    tutteConnectivity_le_of_isTutteSeparation hsep'
  rw [← hk, Nat.cast_le] at hle
  omega

/-- Whitney duality preserves Tutte connectivity on finite matroids. -/
@[simp] theorem tutteConnectivity_dual_eq (M : Matroid α) [M.Finite] :
    M✶.tutteConnectivity = M.tutteConnectivity := by
  refine le_antisymm ?_ ?_
  · exact le_tutteConnectivity_iff.mpr fun n X hX ↦
      tutteConnectivity_le_of_isTutteSeparation hX.dual
  · exact le_tutteConnectivity_iff.mpr fun n X hX ↦
      tutteConnectivity_le_of_isTutteSeparation (isTutteSeparation_dual_iff.mp hX)

/-- Bundled matroid isomorphisms preserve Tutte connectivity. -/
theorem Iso.tutteConnectivity_eq (e : M.Iso N) : M.tutteConnectivity = N.tutteConnectivity := by
  refine le_antisymm ?_ ?_
  · exact le_tutteConnectivity_iff.mpr fun n Y hY ↦
      tutteConnectivity_le_of_isTutteSeparation (hY.iso_image e.symm)
  · exact le_tutteConnectivity_iff.mpr fun n X hX ↦
      tutteConnectivity_le_of_isTutteSeparation (hX.iso_image e)

/-- Propositional matroid isomorphism (`IsIso`) preserves Tutte connectivity. -/
theorem IsIso.tutteConnectivity_eq (h : M.IsIso N) :
    M.tutteConnectivity = N.tutteConnectivity :=
  let ⟨e⟩ := h; e.tutteConnectivity_eq

/-- In a finite matroid, Tutte connectivity is at most vertical connectivity. -/
theorem tutteConnectivity_le_verticalConn (M : Matroid α) [M.Finite] :
    M.tutteConnectivity ≤ M.verticalConn :=
  le_verticalConn_iff.mpr fun _ _ hX ↦
    tutteConnectivity_le_of_isTutteSeparation hX.isTutteSeparation

/-- In a finite matroid, Tutte connectivity is at most cyclic connectivity. -/
theorem tutteConnectivity_le_cyclicConn (M : Matroid α) [M.Finite] :
    M.tutteConnectivity ≤ M.cyclicConn :=
  le_cyclicConn_iff.mpr fun _ _ hX ↦
    tutteConnectivity_le_of_isTutteSeparation hX.isTutteSeparation

/-- In a finite matroid, `M` is connected (`2`-connected) iff `2 ≤ M.tutteConnectivity`. -/
theorem connected_iff_two_le_tutteConnectivity [M.Finite] :
    M.Connected ↔ 2 ≤ M.tutteConnectivity := by
  rw [connected_iff_forall_not_isTutteSeparation_one, show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl,
    le_tutteConnectivity_iff]
  refine ⟨fun h n X hsep ↦ ?_, fun h X h1 ↦ ?_⟩
  · by_cases hn1 : n = 1
    · exact (h X (hn1 ▸ hsep)).elim
    · have := hsep.one_le; exact Nat.cast_le.mpr (by omega)
  · have hle := Nat.cast_le.mp (h 1 X h1)
    omega

/-- A matroid is Tutte `3`-connected iff `3 ≤ M.tutteConnectivity`. -/
theorem threeConnected_iff_three_le_tutteConnectivity :
    M.ThreeConnected ↔ 3 ≤ M.tutteConnectivity := by
  rw [threeConnected_iff, show (3 : ℕ∞) = ((3 : ℕ) : ℕ∞) from rfl, le_tutteConnectivity_iff]
  refine ⟨fun h n X hsep ↦ ?_, fun h X ↦ ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩⟩
  · by_cases hn : n ≤ 2
    · have h1 := hsep.one_le
      rcases (by omega : n = 1 ∨ n = 2) with rfl | rfl
      · exact ((h X).1 hsep).elim
      · exact ((h X).2 hsep).elim
    · exact Nat.cast_le.mpr (by omega)
  · have hle := Nat.cast_le.mp (h 1 X h1); omega
  · have hle := Nat.cast_le.mp (h 2 X h2); omega

end Separations

/-! ### 3. Oxley's Tutte–Vertical–Cyclic and Tutte–Vertical–Girth Identities -/

section OxleyIdentities

variable {α : Type*} {M : Matroid α}

private lemma unifOn_isIso_unif {E : Set α} (hE : E.Finite) (r : ℕ) :
    (unifOn E r).IsIso (unif r E.ncard) := by
  let _ : Fintype E := hE.fintype
  have hcard : Fintype.card E = E.ncard := Set.fintypeCard_eq_ncard E
  let eFin : E ≃ Fin E.ncard := Fintype.equivFinOfCardEq hcard
  let f : (unifOn E r).E ≃ (unif r E.ncard).E :=
    { toFun := fun x ↦ ⟨eFin x, mem_univ _⟩
      invFun := fun y ↦ eFin.symm y.1
      left_inv := fun x ↦ eFin.symm_apply_apply x
      right_inv := fun y ↦ Subtype.ext (eFin.apply_symm_apply y.1) }
  refine ⟨Iso.ofForallIndep f fun I ↦ ?_⟩
  have hsub : ((↑) '' I : Set α) ⊆ E := by rintro a ⟨⟨a, ha⟩, _, rfl⟩; exact ha
  have hcard_eq :
      (((↑) '' (f '' I) : Set (Fin E.ncard))).encard = (((↑) '' I : Set α)).encard := by
    rw [Subtype.val_injective.encard_image, f.injective.encard_image,
      Subtype.val_injective.encard_image]
  rw [unifOn_indep_iff, unif_indep_iff, and_iff_right hsub, hcard_eq]

private lemma circuit_rk_add_one [M.Finite] {C : Set α} (hC : M.IsCircuit C) :
    M.rk C + 1 = C.ncard := by
  obtain ⟨e, heC⟩ := hC.nonempty
  have hB : M.IsBasis (C \ {e}) C := hC.sdiff_singleton_isBasis heC
  have hfin : C.Finite := M.set_finite C hC.subset_ground
  have h1 := ncard_insert_of_notMem (by simp : e ∉ C \ {e}) hfin.sdiff
  rw [insert_sdiff_singleton, insert_eq_of_mem heC] at h1
  rw [hB.rk_eq_ncard]
  omega

private lemma one_dep_one_indep_step [M.Finite] {k : ℕ} {X : Set α}
    (hk : (k : ℕ∞) = M.tutteConnectivity) (hsep : M.IsTutteSeparation k X)
    (htc : M.tutteConn X = k - 1) (hdepX : M.rk X < X.ncard)
    (hindY : ¬ M.rk (M.E \ X) < (M.E \ X).ncard) :
    min M.verticalConn M.cyclicConn ≤ (k : ℕ∞) ∨
      (M.tutteConnectivity = (M.rank : ℕ∞) ∧ M.rank = M✶.rank) := by
  have hXE : X ⊆ M.E := hsep.subset_ground
  have hXfin : X.Finite := M.set_finite X hXE
  have hYfin : (M.E \ X).Finite := M.ground_finite.sdiff
  have htc_add := M.tutteConn_add_rank X
  have hrkY_le : M.rk (M.E \ X) ≤ (M.E \ X).ncard := rk_le_ncard hYfin
  have hrkY_eq : M.rk (M.E \ X) = (M.E \ X).ncard := by omega
  have hkY : k ≤ (M.E \ X).ncard := hsep.le_ncard_compl
  have h1k : 1 ≤ k := hsep.one_le
  have hYind : M.Indep (M.E \ X) := by
    rw [← nullity_eq_zero_iff_indep sdiff_subset hYfin, nullity_def,
      inter_eq_self_of_subset_left sdiff_subset, hrkY_eq, Nat.sub_self]
  have hrkY_rank : M.rk (M.E \ X) ≤ M.rank := M.rk_le_rank (M.E \ X)
  have hrkX_ge : k - 1 ≤ M.rk X := by omega
  rcases (by omega : M.rk X = k - 1 ∨ k ≤ M.rk X) with hrkX | hrkX
  · have hYrank : (M.E \ X).ncard = M.rank := by omega
    have hXdep : M.Dep X := by
      rw [dep_iff, and_iff_left hXE]; intro hI; have := hI.rk_eq_ncard; omega
    obtain ⟨C, hCX, hC⟩ := hXdep.exists_isCircuit_subset
    have hCE : C ⊆ M.E := hCX.trans hXE
    have hCfin : C.Finite := M.set_finite C hCE
    have hCrk := circuit_rk_add_one hC
    have hC_le : C.ncard ≤ k := by have := M.rk_mono hCX; omega
    have hEC_ge : k ≤ (M.E \ C).ncard :=
      hkY.trans (ncard_le_ncard (sdiff_subset_sdiff_right hCX) M.ground_finite.sdiff)
    have hCrk_compl : M.rk (M.E \ C) = M.rank := by
      refine le_antisymm (M.rk_le_rank _) ?_
      rw [← hYrank, ← hrkY_eq]; exact M.rk_mono (sdiff_subset_sdiff_right hCX)
    have hCtc : M.tutteConn C = C.ncard - 1 := by have := M.tutteConn_add_rank C; omega
    have hC_ge : k ≤ C.ncard := by
      by_contra hltC
      have hCpos : 1 ≤ C.ncard :=
        Nat.one_le_iff_ne_zero.mpr ((ncard_pos hCfin).mpr hC.nonempty).ne'
      have hleC := tutteConnectivity_le_of_isTutteSeparation
        ⟨hCpos, hCE, le_rfl, by omega, by omega⟩
      rw [← hk, Nat.cast_le] at hleC; omega
    have hCcard : C.ncard = k := le_antisymm hC_le hC_ge
    by_cases hCX_eq : C = X
    · subst hCX_eq
      by_cases hk_lt_r : k < M.rank
      · obtain ⟨f, hfY⟩ : (M.E \ C).Nonempty := nonempty_of_ncard_ne_zero (by omega)
        have hfC : f ∉ C := hfY.2
        have hfE : f ∈ M.E := hfY.1
        have hCY : M.E \ insert f C = (M.E \ C) \ {f} := by
          ext x; simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]; tauto
        have hrk_Yf : M.rk ((M.E \ C) \ {f}) = M.rank - 1 := by
          rw [(hYind.subset sdiff_subset).rk_eq_ncard]
          have h1 := ncard_insert_of_notMem (by simp : f ∉ (M.E \ C) \ {f}) hYfin.sdiff
          rw [insert_sdiff_singleton, insert_eq_of_mem hfY, hYrank] at h1; omega
        have hrk_ins_le : M.rk (insert f C) ≤ k := by
          have := rk_insert_le (M.isRkFinite_set C) f; omega
        have hrk_ins_ge : k ≤ M.rk (insert f C) := by
          by_contra hlt_ins
          have hrk_ins_eq : M.rk (insert f C) = k - 1 := by
            have := M.rk_mono (subset_insert f C); omega
          have htc_ins : M.tutteConn (insert f C) = k - 2 := by
            have h := M.tutteConn_add_rank (insert f C)
            rw [hCY, hrk_Yf, hrk_ins_eq] at h; omega
          have hcard_ins : (insert f C).ncard = k + 1 := by
            rw [ncard_insert_of_notMem hfC hCfin, hCcard]
          have hcard_Yf : ((M.E \ C) \ {f}).ncard = M.rank - 1 := by
            rw [← (hYind.subset sdiff_subset).rk_eq_ncard, hrk_Yf]
          have hrkf : M.rk {f} = 1 := by
            rw [(hYind.subset (singleton_subset_iff.mpr hfY)).rk_eq_ncard, ncard_singleton]
          have hk2 : 2 ≤ k := by
            have := M.rk_mono (singleton_subset_iff.mpr (mem_insert f C)); omega
          have hle_km1 := tutteConnectivity_le_of_isTutteSeparation (k := k - 1) (X := insert f C)
            ⟨by omega, insert_subset hfE hCE, by omega, by rw [hCY]; omega, by omega⟩
          rw [← hk, Nat.cast_le] at hle_km1; omega
        have hrk_ins_eq : M.rk (insert f C) = k := le_antisymm hrk_ins_le hrk_ins_ge
        have hvsep : M.IsVerticalSeparation k (insert f C) := by
          refine ⟨h1k, insert_subset hfE hCE, by omega, ?_, ?_⟩
          · rw [hCY, hrk_Yf]; omega
          · have h := M.tutteConn_add_rank (insert f C); rw [hCY, hrk_Yf, hrk_ins_eq] at h; omega
        exact Or.inl (min_le_of_left_le (verticalConn_le_of_isVerticalSeparation hvsep))
      · right
        have hr_eq : M.rank = k := by omega
        have hu := ncard_union_eq disjoint_sdiff_right hCfin hYfin
        rw [union_sdiff_cancel hCE, hCcard, hYrank, hr_eq] at hu
        have hd := M.rank_add_dual_rank
        exact ⟨by rw [← hk, hr_eq], by omega⟩
    · have hXgt : k < X.ncard := by
        have hlt' := ncard_lt_ncard (ssubset_of_subset_of_ne hCX hCX_eq) hXfin; omega
      have hEC_gt : M.rank < (M.E \ C).ncard := by
        have hsum1 : C.ncard + (M.E \ C).ncard = M.E.ncard := by
          rw [← ncard_union_eq disjoint_sdiff_right hCfin M.ground_finite.sdiff,
            union_sdiff_cancel hCE]
        have hsum2 : X.ncard + (M.E \ X).ncard = M.E.ncard := by
          rw [← ncard_union_eq disjoint_sdiff_right hXfin hYfin, union_sdiff_cancel hXE]
        omega
      exact Or.inl (min_le_of_right_le (cyclicConn_le_of_isCyclicSeparation
        ((isCyclicSeparation_iff_of_tutteConn_eq (by rw [hCtc, hCcard])).mpr
          ⟨h1k, hCE, by omega, by omega⟩)))
  · exact Or.inl (min_le_of_left_le (verticalConn_le_of_isVerticalSeparation
      ⟨h1k, hXE, hrkX, by omega, hsep.tutteConn_le⟩))

/-- **Oxley's Tutte–Vertical–Cyclic Connectivity Dichotomy** (refining Oxley 2011, Proposition 8.6.6
under `ℕ∞`-valued vertical and cyclic connectivities): for every finite matroid `M`, either
`M.tutteConnectivity = min M.verticalConn M.cyclicConn`, or `M` lies on the self-dual rank boundary
`M.tutteConnectivity = M.rank ∧ M.rank = M✶.rank` (where `2 * M.rank = M.E.ncard` and a circuit of
size `r` complements a base of size `r`). -/
theorem tutteConnectivity_eq_min_verticalConn_cyclicConn_or (M : Matroid α) [M.Finite] :
    M.tutteConnectivity = min M.verticalConn M.cyclicConn ∨
      (M.tutteConnectivity = (M.rank : ℕ∞) ∧ M.rank = M✶.rank) := by
  have hle : M.tutteConnectivity ≤ min M.verticalConn M.cyclicConn :=
    le_min (tutteConnectivity_le_verticalConn M) (tutteConnectivity_le_cyclicConn M)
  rcases eq_top_or_lt_top M.tutteConnectivity with htop | hlt
  · exact Or.inl (le_antisymm hle (htop ▸ le_top))
  obtain ⟨k, X, hk, hsep, htc⟩ := exists_isTutteSeparation_eq_tutteConnectivity hlt
  have hXE : X ⊆ M.E := hsep.subset_ground
  have hrkX_le : M.rk X ≤ X.ncard := rk_le_ncard (M.set_finite X hXE)
  have hrkY_le : M.rk (M.E \ X) ≤ (M.E \ X).ncard := rk_le_ncard M.ground_finite.sdiff
  by_cases hdepX : M.rk X < X.ncard
  · by_cases hdepY : M.rk (M.E \ X) < (M.E \ X).ncard
    · refine Or.inl (le_antisymm hle (min_le_of_right_le ?_))
      rw [← hk]
      exact cyclicConn_le_of_isCyclicSeparation
        ((isCyclicSeparation_iff_of_tutteConn_eq htc).mpr ⟨hsep.one_le, hXE, hdepX, hdepY⟩)
    · exact (one_dep_one_indep_step hk hsep htc hdepX hdepY).imp_left
        fun hmin ↦ le_antisymm hle (hk ▸ hmin)
  · by_cases hdepY : M.rk (M.E \ X) < (M.E \ X).ncard
    · have htc' : M.tutteConn (M.E \ X) = k - 1 := by rw [tutteConn_compl, htc]
      have hindX' : ¬ M.rk (M.E \ (M.E \ X)) < (M.E \ (M.E \ X)).ncard := by
        rwa [sdiff_sdiff_cancel_left hXE]
      exact (one_dep_one_indep_step hk hsep.compl htc' hdepY hindX').imp_left
        fun hmin ↦ le_antisymm hle (hk ▸ hmin)
    · refine Or.inl (le_antisymm hle (min_le_of_left_le ?_))
      rw [← hk]
      have hkX := hsep.le_ncard; have hkY := hsep.le_ncard_compl
      exact verticalConn_le_of_isVerticalSeparation
        ⟨hsep.one_le, hXE, by omega, by omega, hsep.tutteConn_le⟩

/-- **Oxley's Tutte–Vertical–Cyclic Connectivity Identity outside the Self-Dual Rank Boundary**:
if `M.tutteConnectivity < M.rank` or `M.tutteConnectivity < M✶.rank` (in particular whenever
`M.rank ≠ M✶.rank`, e.g. when `M.E.ncard` is odd, or whenever `M.tutteConnectivity ≠ M.rank`),
then `M.tutteConnectivity = min M.verticalConn M.cyclicConn`. -/
theorem tutteConnectivity_eq_min_verticalConn_cyclicConn_of_lt [M.Finite]
    (hlt : M.tutteConnectivity < (M.rank : ℕ∞) ∨ M.tutteConnectivity < (M✶.rank : ℕ∞)) :
    M.tutteConnectivity = min M.verticalConn M.cyclicConn := by
  rcases tutteConnectivity_eq_min_verticalConn_cyclicConn_or M with hEq | ⟨htr, hrr⟩
  · exact hEq
  · rcases hlt with h1 | h2
    · exact (lt_irrefl _ (htr ▸ h1)).elim
    · exact (lt_irrefl _ ((htr.trans (congr_arg Nat.cast hrr)) ▸ h2)).elim

/-- **Sharpness Witness on `4` Elements for `ℕ∞` Vertical and Cyclic Connectivities**: the binary
vector matroid `M` on `Fin 4` with columns `e₁, e₂, e₁ + e₂, e₁ + e₂` over `ZMod 2` has
`M.E.ncard = 4 ≥ 3`, `M.rank = 2`, `M✶.rank = 2`, and `M.tutteConnectivity = 2`, while both
`M.verticalConn = ⊤` and `M.cyclicConn = ⊤` (so
`M.tutteConnectivity ≠ min M.verticalConn M.cyclicConn`). -/
theorem exists_four_elem_tutteConnectivity_ne_min_verticalConn_cyclicConn :
    ∃ M : Matroid (Fin 4),
      M.Finite ∧ M.E.ncard = 4 ∧ M.rank = 2 ∧ M✶.rank = 2 ∧
        M.tutteConnectivity = 2 ∧ M.verticalConn = ⊤ ∧ M.cyclicConn = ⊤ ∧
        M.tutteConnectivity ≠ min M.verticalConn M.cyclicConn := by
  classical
  let v : Fin 4 → Fin 2 → ZMod 2 := fun
    | 0 => ![1, 0]
    | 1 => ![0, 1]
    | 2 => ![1, 1]
    | 3 => ![1, 1]
  let M : Matroid (Fin 4) := vectorMatroid (ZMod 2) v univ
  have hfin : M.Finite := inferInstance
  have hEcard : M.E.ncard = 4 := by
    rw [vectorMatroid_ground, ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hne : ∀ i : Fin 4, v i ≠ 0 := fun i h0 ↦ by
    fin_cases i <;> first | exact one_ne_zero (congr_fun h0 0) | exact one_ne_zero (congr_fun h0 1)
  have hpair_indep : ∀ {a b : Fin 4}, a ≠ b → (a < 2 ∨ b < 2) → M.Indep {a, b} :=
      fun {a b} hab hlt2 ↦ by
    change (vectorMatroid (ZMod 2) v univ).Indep {a, b}
    rw [vectorMatroid_indep_iff_linearIndepOn, and_iff_right (subset_univ _),
      linearIndepOn_insert (mem_singleton_iff.not.mpr hab)]
    refine ⟨LinearIndepOn.singleton (hne b), fun hmem ↦ ?_⟩
    rw [image_singleton, Submodule.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) c with rfl | rfl
    · exact hne a (by simpa using hc.symm)
    · rw [one_smul] at hc
      have hveq : ∀ j : Fin 2, v b j = v a j := fun j ↦ congr_fun hc j
      fin_cases a <;> fin_cases b <;> simp_all [v]
  have h23_not_indep : ¬ M.Indep ({2, 3} : Set (Fin 4)) := by
    change ¬ (vectorMatroid (ZMod 2) v univ).Indep {2, 3}
    rw [vectorMatroid_indep_iff_linearIndepOn, and_iff_right (subset_univ _),
      linearIndepOn_insert (by decide)]
    exact fun h ↦ h.2 <| by
      rw [image_singleton, Submodule.mem_span_singleton]; exact ⟨1, by simp [v]⟩
  have hrank : M.rank = 2 := by
    refine le_antisymm ?_ ?_
    · rw [vectorMatroid_rank_eq_finrank]; exact (Submodule.finrank_le _).trans (by simp)
    · have hind01 : M.Indep ({0, 1} : Set (Fin 4)) := hpair_indep (by decide) (by decide)
      calc 2 = ({0, 1} : Set (Fin 4)).ncard := (ncard_pair (by decide)).symm
        _ = M.rk {0, 1} := hind01.rk_eq_ncard.symm
        _ ≤ M.rank := M.rk_le_rank _
  have hdrank : M✶.rank = 2 := by have := M.rank_add_dual_rank; omega
  have h012 : M.IsCircuit ({0, 1, 2} : Set (Fin 4)) := by
    rw [isCircuit_iff_dep_forall_sdiff_singleton_indep]
    refine ⟨⟨fun hind ↦ ?_, subset_univ _⟩, fun e he ↦ ?_⟩
    · have hrk3 : M.rk {0, 1, 2} = 3 := by
        rw [hind.rk_eq_ncard, ncard_insert_of_notMem (by decide), ncard_pair (by decide)]
      have := M.rk_le_rank {0, 1, 2}; omega
    · rcases he with rfl | rfl | rfl
      · rw [show ({0, 1, 2} : Set (Fin 4)) \ {0} = {1, 2} by ext x; fin_cases x <;> simp]
        exact hpair_indep (by decide) (by decide)
      · rw [show ({0, 1, 2} : Set (Fin 4)) \ {1} = {0, 2} by ext x; fin_cases x <;> simp]
        exact hpair_indep (by decide) (by decide)
      · rw [show ({0, 1, 2} : Set (Fin 4)) \ {2} = {0, 1} by ext x; fin_cases x <;> simp]
        exact hpair_indep (by decide) (by decide)
  have h013 : M.IsCircuit ({0, 1, 3} : Set (Fin 4)) := by
    rw [isCircuit_iff_dep_forall_sdiff_singleton_indep]
    refine ⟨⟨fun hind ↦ ?_, subset_univ _⟩, fun e he ↦ ?_⟩
    · have hrk3 : M.rk {0, 1, 3} = 3 := by
        rw [hind.rk_eq_ncard, ncard_insert_of_notMem (by decide), ncard_pair (by decide)]
      have := M.rk_le_rank {0, 1, 3}; omega
    · rcases he with rfl | rfl | rfl
      · rw [show ({0, 1, 3} : Set (Fin 4)) \ {0} = {1, 3} by ext x; fin_cases x <;> simp]
        exact hpair_indep (by decide) (by decide)
      · rw [show ({0, 1, 3} : Set (Fin 4)) \ {1} = {0, 3} by ext x; fin_cases x <;> simp]
        exact hpair_indep (by decide) (by decide)
      · rw [show ({0, 1, 3} : Set (Fin 4)) \ {3} = {0, 1} by ext x; fin_cases x <;> simp]
        exact hpair_indep (by decide) (by decide)
  have hconn : M.Connected := by
    refine connected_of_forall_circuitRel fun a _ b _ ↦ ?_
    by_cases hab : a = b
    · exact hab ▸ circuitRel_refl (mem_univ a)
    have hC23 : M.IsCircuit ({2, 3} : Set (Fin 4)) := by
      rw [isCircuit_iff_dep_forall_sdiff_singleton_indep]
      refine ⟨⟨h23_not_indep, subset_univ _⟩, fun e he ↦ ?_⟩
      rcases he with rfl | rfl
      · rw [show ({2, 3} : Set (Fin 4)) \ {2} = {3} by ext x; fin_cases x <;> simp,
          vectorMatroid_indep_iff_linearIndepOn]
        exact ⟨subset_univ _, LinearIndepOn.singleton (hne 3)⟩
      · rw [show ({2, 3} : Set (Fin 4)) \ {3} = {2} by ext x; fin_cases x <;> simp,
          vectorMatroid_indep_iff_linearIndepOn]
        exact ⟨subset_univ _, LinearIndepOn.singleton (hne 2)⟩
    fin_cases a <;> fin_cases b <;> first
      | contradiction
      | exact h012.circuitRel (by decide) (by decide)
      | exact h013.circuitRel (by decide) (by decide)
      | exact hC23.circuitRel (by decide) (by decide)
  have ht2 : M.tutteConnectivity = 2 := by
    refine le_antisymm ?_ (connected_iff_two_le_tutteConnectivity.mp hconn)
    have hcompl : M.E \ ({2, 3} : Set (Fin 4)) = {0, 1} := by
      ext x; rw [vectorMatroid_ground]; fin_cases x <;> simp
    have hrk23 : M.rk {2, 3} ≤ 1 := by
      have hle := M.rk_le_ncard (Set.toFinite ({2, 3} : Set (Fin 4)))
      rw [ncard_pair (by decide)] at hle
      by_contra hgt
      have hEq : M.rk {2, 3} = 2 := by omega
      exact h23_not_indep ((nullity_eq_zero_iff_indep (subset_univ _) (Set.toFinite _)).mp
        (by rw [nullity_def, vectorMatroid_ground, inter_univ, ncard_pair (by decide), hEq]))
    have hsep2 : M.IsTutteSeparation 2 {2, 3} := by
      refine ⟨by omega, subset_univ _, by rw [ncard_pair (by decide)],
        by rw [hcompl, ncard_pair (by decide)], ?_⟩
      rw [tutteConn_def, hcompl, hrank]
      have := M.rk_le_rank {0, 1}; omega
    exact tutteConnectivity_le_of_isTutteSeparation hsep2
  have hvtop_of : ∀ (N : Matroid (Fin 4)) [N.Finite], N.Connected → N.rank = 2 →
      N.verticalConn = ⊤ := fun N _ hNconn hNr ↦ by
    rw [verticalConn_def, sInf_eq_top]
    rintro _ ⟨k, X, rfl, hsep⟩
    have hlt := hsep.lt_rank
    have h1 := hsep.one_le
    have hk1 : k = 1 := by omega
    subst hk1
    exact ((connected_iff_forall_not_isTutteSeparation_one.mp hNconn X) hsep.isTutteSeparation).elim
  have hvtop : M.verticalConn = ⊤ := hvtop_of M hconn hrank
  have hctop : M.cyclicConn = ⊤ := hvtop_of M✶ hconn.dual hdrank
  refine ⟨M, hfin, hEcard, hrank, hdrank, ht2, hvtop, hctop, ?_⟩
  rw [ht2, hvtop, hctop, min_self]
  exact ENat.natCast_ne_top 2

/-- **Oxley's Tutte–Vertical–Girth Theorem** (Oxley 2011, Theorem 8.6.4): for every finite matroid
`M` that is not isomorphic to any uniform matroid `unif r n` with `2 * r ≤ n + 1`, the Tutte
connectivity equals the minimum of the vertical connectivity and the circuit girth:
`M.tutteConnectivity = min M.verticalConn M.girth`. -/
theorem tutteConnectivity_eq_min_verticalConn_girth [M.Finite]
    (hnot : ∀ r n : ℕ, 2 * r ≤ n + 1 → ¬ M.IsIso (unif r n)) :
    M.tutteConnectivity = min M.verticalConn M.girth := by
  refine le_antisymm ?_ ?_
  · refine le_min (tutteConnectivity_le_verticalConn M) ?_
    rcases eq_top_or_lt_top M.girth with htop | hlt
    · exact htop ▸ le_top
    obtain ⟨C, hC, hCfin, hCenc⟩ := exists_isCircuit_encard_eq_girth hlt
    have hCE : C ⊆ M.E := hC.subset_ground
    have hg_cast : (C.ncard : ℕ∞) = M.girth := by
      rw [← hCenc, ← hCfin.cast_ncard_eq]
    have hg1 : 1 ≤ C.ncard :=
      Nat.one_le_iff_ne_zero.mpr ((ncard_pos hCfin).mpr hC.nonempty).ne'
    have hCrk := circuit_rk_add_one hC
    have hYfin : (M.E \ C).Finite := M.ground_finite.sdiff
    by_cases hYge : C.ncard ≤ (M.E \ C).ncard
    · have htcC : M.tutteConn C ≤ C.ncard - 1 := by
        have h1 := M.tutteConn_add_rank C
        have h2 := M.rk_le_rank (M.E \ C)
        omega
      rw [← hg_cast]
      exact tutteConnectivity_le_of_isTutteSeparation ⟨hg1, hCE, le_rfl, hYge, htcC⟩
    · by_cases hYdep : M.Dep (M.E \ C)
      · obtain ⟨C', hC'Y, hC'⟩ := hYdep.exists_isCircuit_subset
        have hC'fin : C'.Finite := M.set_finite C' (hC'Y.trans sdiff_subset)
        have hg_le_C' : (C.ncard : ℕ∞) ≤ (C'.ncard : ℕ∞) := by
          rw [hg_cast, hC'fin.cast_ncard_eq]
          exact girth_le_of_isCircuit hC'
        have hle1 : C.ncard ≤ C'.ncard := Nat.cast_le.mp hg_le_C'
        have hle2 : C'.ncard ≤ (M.E \ C).ncard := ncard_le_ncard hC'Y hYfin
        omega
      · have hYind : M.Indep (M.E \ C) := (not_dep_iff sdiff_subset).mp hYdep
        by_cases hrkC_eq : M.rk C = M.rank
        · have hM_unif : M = unifOn M.E M.rank := by
            refine ext_indep rfl fun I (hIE : I ⊆ M.E) ↦ ?_
            have hIfin : I.Finite := M.set_finite I hIE
            rw [unifOn_indep_iff, and_iff_right hIE, ← hIfin.cast_ncard_eq]
            refine ⟨fun hI ↦ Nat.cast_le.mpr ?_, fun hle ↦ ?_⟩
            · rw [← hI.rk_eq_ncard]; exact M.rk_le_rank I
            · by_contra hnotI
              obtain ⟨D, hDI, hD⟩ := ((not_indep_iff hIE).mp hnotI).exists_isCircuit_subset
              have hDfin : D.Finite := M.set_finite D hD.subset_ground
              have hgD : (C.ncard : ℕ∞) ≤ (D.ncard : ℕ∞) := by
                rw [hg_cast, hDfin.cast_ncard_eq]; exact girth_le_of_isCircuit hD
              have h1 : C.ncard ≤ D.ncard := Nat.cast_le.mp hgD
              have h2 : D.ncard ≤ I.ncard := ncard_le_ncard hDI hIfin
              have h3 : I.ncard ≤ M.rank := Nat.cast_le.mp hle
              omega
          have hu : C.ncard + (M.E \ C).ncard = M.E.ncard := by
            rw [← ncard_union_eq disjoint_sdiff_right hCfin hYfin, union_sdiff_cancel hCE]
          have hs_le : (M.E \ C).ncard ≤ M.rank := by
            rw [← hYind.rk_eq_ncard]; exact M.rk_le_rank _
          by_cases h2r : 2 * M.rank ≤ M.E.ncard + 1
          · exfalso
            have hiso : M.IsIso (unif M.rank M.E.ncard) := by
              have h0 := unifOn_isIso_unif M.ground_finite M.rank
              rwa [← hM_unif] at h0
            exact hnot M.rank M.E.ncard h2r hiso
          · let k' : ℕ := M.E.ncard - M.rank + 1
            have hk'_le : (k' : ℕ∞) ≤ M.E.encard := by
              rw [← M.ground_finite.cast_ncard_eq]; exact Nat.cast_le.mpr (by omega)
            obtain ⟨A, hAE, hAenc⟩ := exists_subset_encard_eq hk'_le
            have hAfin : A.Finite := M.set_finite A hAE
            have hAncard : A.ncard = k' := Nat.cast_injective (hAfin.cast_ncard_eq.trans hAenc)
            have hBncard : (M.E \ A).ncard = M.rank - 1 := by
              have huA := ncard_union_eq disjoint_sdiff_right hAfin M.ground_finite.sdiff
              rw [union_sdiff_cancel hAE, hAncard] at huA; omega
            have hAind : M.Indep A := by
              rw [hM_unif, unifOn_indep_iff, and_iff_right hAE, ← hAfin.cast_ncard_eq, hAncard]
              exact Nat.cast_le.mpr (by omega)
            have hBind : M.Indep (M.E \ A) := by
              have hBA : M.E \ A ⊆ M.E := sdiff_subset
              have hBenc : (M.E \ A).encard ≤ (M.rank : ℕ∞) := by
                rw [← M.ground_finite.sdiff.cast_ncard_eq, hBncard]
                exact Nat.cast_le.mpr (by omega)
              rw [hM_unif, unifOn_indep_iff]
              exact ⟨hBA, hBenc⟩
            have hvsep : M.IsVerticalSeparation k' A := by
              refine ⟨by omega, hAE, ?_, ?_, ?_⟩
              · rw [hAind.rk_eq_ncard, hAncard]
              · rw [hBind.rk_eq_ncard, hBncard]; omega
              · rw [tutteConn_def, hAind.rk_eq_ncard, hBind.rk_eq_ncard, hAncard, hBncard]; omega
            have hvle := verticalConn_le_of_isVerticalSeparation hvsep
            exact (tutteConnectivity_le_verticalConn M).trans
              (hvle.trans (by rw [← hg_cast]; exact Nat.cast_le.mpr (by omega)))
        · have hrkC_lt : M.rk C < M.rank := lt_of_le_of_ne (M.rk_le_rank C) hrkC_eq
          have hrkY_eq : M.rk (M.E \ C) = (M.E \ C).ncard := hYind.rk_eq_ncard
          have hk'1 : 1 ≤ (M.E \ C).ncard := by
            by_contra h0
            have hemp : M.E \ C = ∅ := (ncard_eq_zero hYfin).mp (by omega)
            have hCE_eq : C = M.E := by
              refine Subset.antisymm hCE fun x hx ↦ ?_
              by_contra hxC; exact notMem_empty x (hemp ▸ ⟨hx, hxC⟩)
            subst hCE_eq
            exact hrkC_lt.ne M.rk_ground
          have hrkC_ge : (M.E \ C).ncard ≤ M.rk C := by omega
          have hrkY_ge : (M.E \ C).ncard ≤ M.rk (M.E \ C) := by omega
          have htc_le : M.tutteConn C ≤ (M.E \ C).ncard - 1 := by
            rw [tutteConn_def, hrkY_eq]; omega
          have hvsep : M.IsVerticalSeparation (M.E \ C).ncard C :=
            ⟨hk'1, hCE, hrkC_ge, hrkY_ge, htc_le⟩
          have hvle : M.verticalConn ≤ ((M.E \ C).ncard : ℕ∞) :=
            verticalConn_le_of_isVerticalSeparation hvsep
          exact (tutteConnectivity_le_verticalConn M).trans
            (hvle.trans (by rw [← hg_cast]; exact Nat.cast_le.mpr (by omega)))
  · rcases eq_top_or_lt_top M.tutteConnectivity with htop | hlt
    · exact htop ▸ le_top
    obtain ⟨k, X, hk, hsep, _⟩ := exists_isTutteSeparation_eq_tutteConnectivity hlt
    have hXE : X ⊆ M.E := hsep.subset_ground
    have h1k : 1 ≤ k := hsep.one_le
    by_cases hrkX : k ≤ M.rk X
    · by_cases hrkY : k ≤ M.rk (M.E \ X)
      · refine min_le_of_left_le ?_
        rw [← hk]
        exact verticalConn_le_of_isVerticalSeparation ⟨h1k, hXE, hrkX, hrkY, hsep.tutteConn_le⟩
      · have hYdep : ¬ M.Indep (M.E \ X) := fun hI ↦
          hrkY (hI.rk_eq_ncard ▸ hsep.le_ncard_compl)
        obtain ⟨C, hCY, hC⟩ := ((not_indep_iff sdiff_subset).mp hYdep).exists_isCircuit_subset
        have hCfin : C.Finite := M.set_finite C hC.subset_ground
        have hCrk := circuit_rk_add_one hC
        have hCrk_le : M.rk C ≤ M.rk (M.E \ X) := M.rk_mono hCY
        have hC_le : C.ncard ≤ k := by omega
        refine min_le_of_right_le ?_
        calc M.girth ≤ C.encard := girth_le_of_isCircuit hC
          _ = (C.ncard : ℕ∞) := hCfin.cast_ncard_eq.symm
          _ ≤ (k : ℕ∞) := Nat.cast_le.mpr hC_le
          _ = M.tutteConnectivity := hk
    · have hXdep : ¬ M.Indep X := fun hI ↦ hrkX (hI.rk_eq_ncard ▸ hsep.le_ncard)
      obtain ⟨C, hCX, hC⟩ := ((not_indep_iff hXE).mp hXdep).exists_isCircuit_subset
      have hCfin : C.Finite := M.set_finite C hC.subset_ground
      have hCrk := circuit_rk_add_one hC
      have hCrk_le : M.rk C ≤ M.rk X := M.rk_mono hCX
      have hC_le : C.ncard ≤ k := by omega
      refine min_le_of_right_le ?_
      calc M.girth ≤ C.encard := girth_le_of_isCircuit hC
        _ = (C.ncard : ℕ∞) := hCfin.cast_ncard_eq.symm
        _ ≤ (k : ℕ∞) := Nat.cast_le.mpr hC_le
        _ = M.tutteConnectivity := hk

end OxleyIdentities

/-! ### 4. Cunningham's Restriction Monotonicity and Minor Nullity Monotonicity -/

section Monotonicity

variable {α β : Type*} {M N : Matroid α} {P : Matroid β} {k : ℕ}

private lemma verticalConn_delete_singleton_le_of_mem [RankFinite M] {e : α} {ℓ : ℕ} {X : Set α}
    (hrank : (M ＼ {e}).rank = M.rank) (hsep : M.IsVerticalSeparation ℓ X) (heX : e ∈ X) :
    (M ＼ {e}).verticalConn ≤ (ℓ : ℕ∞) := by
  have hXE : X ⊆ M.E := hsep.subset_ground
  have h1l : 1 ≤ ℓ := hsep.one_le
  have hleX : ℓ ≤ M.rk X := hsep.le_rk
  have hleY : ℓ ≤ M.rk (M.E \ X) := hsep.le_rk_compl
  have htc : M.tutteConn X ≤ ℓ - 1 := hsep.tutteConn_le
  have hcompl : (M ＼ {e}).E \ (X \ {e}) = M.E \ X := by
    rw [delete_ground]; ext x; simp only [mem_sdiff, mem_singleton_iff]
    exact ⟨fun ⟨⟨hxE, hne⟩, hnot⟩ ↦ ⟨hxE, fun hxX ↦ hnot ⟨hxX, hne⟩⟩,
      fun ⟨hxE, hxX⟩ ↦ ⟨⟨hxE, fun hxe ↦ hxX (hxe ▸ heX)⟩, fun ⟨hxX', _⟩ ↦ hxX hxX'⟩⟩
  have hrkX' : (M ＼ {e}).rk (X \ {e}) = M.rk (X \ {e}) := by
    rw [delete_rk_eq, sdiff_idem]
  have hrkY' : (M ＼ {e}).rk ((M ＼ {e}).E \ (X \ {e})) = M.rk (M.E \ X) := by
    rw [hcompl, delete_rk_eq]
    congr 1; ext x; simp only [mem_sdiff, mem_singleton_iff]
    exact ⟨fun ⟨h, _⟩ ↦ h, fun ⟨hxE, hxX⟩ ↦ ⟨⟨hxE, hxX⟩, fun hxe ↦ hxX (hxe ▸ heX)⟩⟩
  have hins : insert e (X \ {e}) = X := by rw [insert_sdiff_singleton, insert_eq_of_mem heX]
  have hrk_step : M.rk X ≤ M.rk (X \ {e}) + 1 := by
    simpa [hins] using rk_insert_le (M.isRkFinite_set (X \ {e})) e
  have hrk_mono' : M.rk (X \ {e}) ≤ M.rk X := M.rk_mono sdiff_subset
  rcases (by omega : M.rk (X \ {e}) = M.rk X ∨ M.rk (X \ {e}) + 1 = M.rk X) with hEq | hDrop
  · refine verticalConn_le_of_isVerticalSeparation (X := X \ {e}) ⟨h1l, ?_, ?_, ?_, ?_⟩
    · rw [delete_ground]; exact sdiff_subset_sdiff hXE Subset.rfl
    · rw [hrkX', hEq]; exact hleX
    · rw [hrkY']; exact hleY
    · rw [tutteConn_def, hrkX', hrkY', hEq, hrank, ← tutteConn_def]; exact htc
  · have h2l : 2 ≤ ℓ := by
      by_contra hlt2
      have htc_add := M.tutteConn_add_rank X
      have hrkMe : M.rk (M.E \ {e}) = M.rank := by
        rw [← hrank, ← (M ＼ {e}).rk_ground, delete_rk_eq, delete_ground, sdiff_idem]
      have hunion : (X \ {e}) ∪ (M.E \ X) = M.E \ {e} := by
        ext x; simp only [mem_union, mem_sdiff, mem_singleton_iff]
        exact ⟨fun h ↦ h.elim (fun ⟨hx, hne⟩ ↦ ⟨hXE hx, hne⟩)
          (fun ⟨hxE, hxX⟩ ↦ ⟨hxE, fun hxe ↦ hxX (hxe ▸ heX)⟩),
          fun ⟨hxE, hne⟩ ↦ by
            by_cases hxX : x ∈ X
            · exact Or.inl ⟨hxX, hne⟩
            · exact Or.inr ⟨hxE, hxX⟩⟩
      have hsub := M.rk_submod (X \ {e}) (M.E \ X)
      rw [hunion, hrkMe] at hsub
      omega
    have hvsep' : (M ＼ {e}).IsVerticalSeparation (ℓ - 1) (X \ {e}) := by
      refine ⟨by omega, ?_, ?_, ?_, ?_⟩
      · rw [delete_ground]; exact sdiff_subset_sdiff hXE Subset.rfl
      · rw [hrkX']; omega
      · rw [hrkY']; omega
      · rw [tutteConn_def, hrkX', hrkY', hrank]
        have htc_add := M.tutteConn_add_rank X
        omega
    exact (verticalConn_le_of_isVerticalSeparation hvsep').trans (Nat.cast_le.mpr (by omega))

/-- **Single-Element Deletion Monotonicity for Vertical Connectivity**
(Cunningham 1981, Proposition 3, single-element step, valid on arbitrary `[RankFinite M]`): if
deleting `e` preserves the rank of `M` (`(M ＼ {e}).rank = M.rank`), then
`(M ＼ {e}).verticalConn ≤ M.verticalConn`. -/
lemma verticalConn_delete_singleton_le [RankFinite M] {e : α}
    (hrank : (M ＼ {e}).rank = M.rank) : (M ＼ {e}).verticalConn ≤ M.verticalConn := by
  refine le_verticalConn_iff.mpr fun ℓ X hsep ↦ ?_
  by_cases heX : e ∈ X
  · exact verticalConn_delete_singleton_le_of_mem hrank hsep heX
  · by_cases heE : e ∈ M.E
    · exact verticalConn_delete_singleton_le_of_mem hrank hsep.compl ⟨heE, heX⟩
    · rw [delete_eq_self_iff.mpr (disjoint_singleton_left.mpr heE)]
      exact verticalConn_le_of_isVerticalSeparation hsep

/-- **Cunningham's Rank-Preserving Restriction Monotonicity for Vertical Connectivity**
(Cunningham 1981, Proposition 3): if `M` is a finite matroid and `N ≤r M` is a restriction
satisfying `N.rank = M.rank`, then `N.verticalConn ≤ M.verticalConn`. -/
theorem verticalConn_le_of_isRestriction_rank_eq [M.Finite] (hNM : N ≤r M)
    (hrank : N.rank = M.rank) : N.verticalConn ≤ M.verticalConn := by
  classical
  obtain ⟨D, hDE, rfl⟩ := hNM.exists_eq_delete
  have hDfin : D.Finite := M.set_finite D hDE
  obtain ⟨S, rfl⟩ := hDfin.exists_finset_coe
  have hmain : ∀ (T : Finset α), (T : Set α) ⊆ M.E → (M ＼ (T : Set α)).rank = M.rank →
      (M ＼ (T : Set α)).verticalConn ≤ M.verticalConn := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _ _; simp
    | @insert e T _ ih =>
        intro hTE hTrank
        rw [Finset.coe_insert, insert_eq, union_comm, ← delete_delete]
        have hsub_rank : (M ＼ (T : Set α)).rank = M.rank := by
          refine le_antisymm ?_ ?_
          · rw [← (M ＼ (T : Set α)).rk_ground, delete_rk_eq]
            exact (M.rk_mono sdiff_subset).trans (M.rk_le_rank _)
          · rw [← hTrank]
            have hdel : ((M ＼ (T : Set α)) ＼ {e}).rank ≤ (M ＼ (T : Set α)).rank := by
              rw [← ((M ＼ (T : Set α)) ＼ {e}).rk_ground, delete_rk_eq]
              exact ((M ＼ (T : Set α)).rk_mono sdiff_subset).trans
                ((M ＼ (T : Set α)).rk_le_rank _)
            rwa [delete_delete, union_comm, ← insert_eq, ← Finset.coe_insert] at hdel
        have hstep : ((M ＼ (T : Set α)) ＼ {e}).verticalConn ≤ (M ＼ (T : Set α)).verticalConn :=
          verticalConn_delete_singleton_le (by
            rw [delete_delete, union_comm, ← insert_eq, ← Finset.coe_insert, hTrank, hsub_rank])
        exact hstep.trans
          (ih ((Finset.coe_subset.mpr (Finset.subset_insert e T)).trans hTE) hsub_rank)
  exact hmain S hDE hrank

/-- **Cunningham's Vertical `k`-Connectivity Permanence under Equal-Rank Extensions**
(Cunningham 1981, Proposition 3): if `M` is a finite matroid and contains a vertically
`k`-connected restriction `N ≤r M` with `N.rank = M.rank`, then `M` is vertically `k`-connected. -/
theorem VerticallyConnected.of_isRestriction_rank_eq [M.Finite] (hN : N.VerticallyConnected k)
    (hNM : N ≤r M) (hrank : N.rank = M.rank) : M.VerticallyConnected k :=
  verticallyConnected_iff_le_verticalConn.mpr <|
    (verticallyConnected_iff_le_verticalConn.mp hN).trans
      (verticalConn_le_of_isRestriction_rank_eq hNM hrank)

/-- **Minor Nullity Monotonicity**: for any finite matroid `M` and minor `N ≤m M`, the ground-set
nullity ("co-rank" `|E| - rank`) satisfies `N.nullity N.E ≤ M.nullity M.E`. -/
theorem nullity_ground_le_of_isMinor [M.Finite] (hNM : N ≤m M) :
    N.nullity N.E ≤ M.nullity M.E := by
  obtain ⟨C, D, hCE, hDE, hCD, rfl⟩ := hNM.exists_eq_contract_delete_disjoint
  let E' : Set α := (M ／ C ＼ D).E
  have hE'_eq : E' = M.E \ (C ∪ D) := by
    change (M ／ C ＼ D).E = M.E \ (C ∪ D)
    rw [delete_ground, contract_ground, sdiff_sdiff_left]
  have hE'C_sub : E' ∪ C ⊆ M.E := by
    rw [hE'_eq]; exact union_subset sdiff_subset hCE
  have hdisj_E'C : Disjoint E' C := by
    rw [hE'_eq]
    exact disjoint_sdiff_left.mono_left (sdiff_subset_sdiff Subset.rfl subset_union_left)
  have hfinE' : E'.Finite := M.set_finite E' (hE'_eq ▸ sdiff_subset)
  have hfinC : C.Finite := M.set_finite C hCE
  have hrk_minor : (M ／ C ＼ D).rank + M.rk C = M.rk (E' ∪ C) := by
    have hdisj_ED : Disjoint E' D := by
      change Disjoint (M ／ C ＼ D).E D
      rw [delete_ground]; exact disjoint_sdiff_left
    rw [← (M ／ C ＼ D).rk_ground, delete_rk_eq,
      show (M ／ C ＼ D).E = E' from rfl, sdiff_eq_left.mpr hdisj_ED, contract_rk_add_rk_eq]
  have hrk_mono : M.rk (E' ∪ C) + (M.E \ (E' ∪ C)).ncard ≥ M.rank := by
    have hsub := M.rk_submod (E' ∪ C) (M.E \ (E' ∪ C))
    have hu : (E' ∪ C) ∪ (M.E \ (E' ∪ C)) = M.E := union_sdiff_cancel hE'C_sub
    have hi : (E' ∪ C) ∩ (M.E \ (E' ∪ C)) = ∅ := disjoint_sdiff_right.inter_eq
    rw [hi, hu, rk_empty, zero_add, rk_ground] at hsub
    have hle := M.rk_le_ncard (M.ground_finite.sdiff : (M.E \ (E' ∪ C)).Finite)
    omega
  have hcard_split : E'.ncard + C.ncard + (M.E \ (E' ∪ C)).ncard = M.E.ncard := by
    have h1 := ncard_union_eq hdisj_E'C hfinE' hfinC
    have h2 := ncard_union_eq disjoint_sdiff_right (hfinE'.union hfinC) M.ground_finite.sdiff
    rw [union_sdiff_cancel hE'C_sub] at h2
    omega
  have hrkC_le : M.rk C ≤ C.ncard := rk_le_ncard hfinC
  have hNnull : (M ／ C ＼ D).nullity E' = E'.ncard - (M ／ C ＼ D).rank := by
    change (M ／ C ＼ D).nullity (M ／ C ＼ D).E = E'.ncard - (M ／ C ＼ D).rank
    rw [nullity_def, inter_self, rk_ground]
  have hMnull : M.nullity M.E = M.E.ncard - M.rank := by
    rw [nullity_def, inter_self, rk_ground]
  have hMrank_le : M.rank ≤ M.E.ncard := by
    rw [← rk_ground]; exact rk_le_ncard M.ground_finite
  have hNrank_le : (M ／ C ＼ D).rank ≤ E'.ncard := by
    rw [← rk_ground]; exact rk_le_ncard hfinE'
  change (M ／ C ＼ D).nullity E' ≤ M.nullity M.E
  omega

/-- **Isomorphic-Minor Nullity Monotonicity**: if `M` is a finite matroid and `M.HasIsoMinor P`,
then `P.nullity P.E ≤ M.nullity M.E`. -/
theorem nullity_ground_le_of_hasIsoMinor [M.Finite] (hMP : M.HasIsoMinor P) :
    P.nullity P.E ≤ M.nullity M.E := by
  obtain ⟨M', hM'M, ⟨e⟩⟩ := hMP
  have hEq : P.nullity P.E = M'.nullity M'.E := by
    rw [← e.image_ground, e.nullity_image Subset.rfl]
  exact hEq.trans_le (nullity_ground_le_of_isMinor hM'M)

end Monotonicity

/-! ### 5. Non-Vacuity and Non-Tautology Witnesses on `[Nontrivial α]` -/

section Witnesses

variable (α : Type*) [Nontrivial α]

/-- On any nontrivial carrier `α`, there exists a finite matroid admitting a vertical
`1`-separation (hence `¬ VerticallyConnected 2`). -/
theorem exists_isVerticalSeparation_and_not_verticallyConnected :
    ∃ (M : Matroid α) (X : Set α),
      M.Finite ∧ M.IsVerticalSeparation 1 X ∧ ¬ M.VerticallyConnected 2 := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  let M : Matroid α := freeOn {a, b}
  have hfin : M.Finite := ⟨(finite_singleton b).insert a⟩
  have hcompl : M.E \ {a} = {b} := by
    ext x; rw [freeOn_ground]
    simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
    exact ⟨fun ⟨hx, hxa⟩ ↦ hx.resolve_left hxa, fun hxb ↦ ⟨Or.inr hxb, hxb ▸ hab.symm⟩⟩
  have hrka : M.rk {a} = 1 := by
    rw [(freeOn_indep (singleton_subset_iff.mpr (mem_insert a {b}))).rk_eq_ncard, ncard_singleton]
  have hrkb : M.rk {b} = 1 := by
    rw [(freeOn_indep (singleton_subset_iff.mpr
      (mem_insert_of_mem a (mem_singleton b)))).rk_eq_ncard, ncard_singleton]
  have hrkM : M.rank = 2 := by
    rw [← rk_ground, freeOn_ground, (freeOn_indep Subset.rfl).rk_eq_ncard, ncard_pair hab]
  have hvsep : M.IsVerticalSeparation 1 {a} := by
    refine ⟨le_rfl, singleton_subset_iff.mpr (mem_insert a {b}), by omega, ?_, ?_⟩
    · rw [hcompl]; omega
    · rw [tutteConn_def, hcompl, hrka, hrkb, hrkM]
  exact ⟨M, {a}, hfin, hvsep, fun h2 ↦ h2 1 le_rfl (by omega) {a} hvsep⟩

/-- On any nontrivial carrier `α`, there exists a nonempty finite matroid that has no vertical
`1`-separation and is vertically `2`-connected. -/
theorem exists_not_isVerticalSeparation_and_verticallyConnected :
    ∃ (M : Matroid α) (X : Set α),
      M.Finite ∧ M.Nonempty ∧ X ⊆ M.E ∧ ¬ M.IsVerticalSeparation 1 X ∧
        M.VerticallyConnected 2 := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  let M : Matroid α := unifOn {a, b} 1
  have hfin : M.Finite := ⟨(finite_singleton b).insert a⟩
  have hrle : M.rank ≤ 1 := by
    change (unifOn {a, b} 1).rank ≤ 1
    rw [← rk_ground, unifOn_ground, unifOn_rk_eq ((finite_singleton b).insert a), inter_self]
    exact min_le_right _ _
  have hvtop : M.verticalConn = ⊤ := verticalConn_eq_top_of_rank_le_one hrle
  have hv2 : M.VerticallyConnected 2 :=
    verticallyConnected_iff_le_verticalConn.mpr (hvtop ▸ le_top)
  exact ⟨M, {a}, hfin, ⟨⟨a, mem_insert a {b}⟩⟩, singleton_subset_iff.mpr (mem_insert a {b}),
    hv2 1 le_rfl (by omega) {a}, hv2⟩

/-- On any nontrivial carrier `α`, there exists a finite matroid admitting a cyclic
`1`-separation. -/
theorem exists_isCyclicSeparation :
    ∃ (M : Matroid α) (X : Set α), M.Finite ∧ M.IsCyclicSeparation 1 X := by
  obtain ⟨M, X, hfin, hvsep, _⟩ := exists_isVerticalSeparation_and_not_verticallyConnected α
  exact ⟨M✶, X, inferInstance, isCyclicSeparation_dual_iff.mpr hvsep⟩

/-- On any nontrivial carrier `α`, there exists a nonempty finite matroid and a subset `X ⊆ M.E`
that is not a cyclic `1`-separation. -/
theorem exists_not_isCyclicSeparation :
    ∃ (M : Matroid α) (X : Set α),
      M.Finite ∧ M.Nonempty ∧ X ⊆ M.E ∧ ¬ M.IsCyclicSeparation 1 X := by
  obtain ⟨M, X, hfin, hne, hXE, hnot, _⟩ :=
    exists_not_isVerticalSeparation_and_verticallyConnected α
  exact ⟨M✶, X, inferInstance, ⟨hne.ground_nonempty⟩, hXE,
    fun h ↦ hnot (isCyclicSeparation_dual_iff.mp h)⟩

end Witnesses

end Matroid
