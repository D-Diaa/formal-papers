module

public import PaperLib.Combinatorics.Matroid.Union.EdmondsUnion
public import PaperLib.Combinatorics.Matroid.HigherConnectivity
public import PaperLib.Combinatorics.Graph.TreePacking
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Matroid Covering, Base Packing, Nash–Williams Arboricity, and Tutte $k$-Connectivity

This module develops Edmonds' matroid covering and base-packing min-max theorems from the indexed
matroid union rank formula (`Matroid.indexedUnion`), derives separator decomposition identities for
the covering and packing numbers, deduces the Nash–Williams arboricity and Tutte–Nash-Williams
spanning-tree packing min-max theorems for finite multigraphs (`Graph α β`), and establishes a
self-dual Tutte $k$-connectivity API with separation uncrossing and uniform matroid formulas.

All results are proved under standard Lean axioms.

## Main declarations

- **Edmonds Matroid Covering**: `Matroid.coveringNumber`, `Matroid.coveringNumber_def`,
  `Matroid.coveringNumber_le_coe_iff`, `Matroid.coveringNumber_eq_top_iff_exists_isLoop`,
  `Matroid.coveringNumber_lt_top_of_loopless`, `Matroid.coveringNumber_le_iff_forall_ncard_le`,
  `Matroid.coveringNumber_le_iff_forall_ceil_le`, `Matroid.edmonds_covering_minMax`,
  `Matroid.edmonds_covering_isLeast_isGreatest`, `Matroid.edmonds_covering_nat_div_minMax`,
  `Matroid.coveringNumber_eq_edmonds_sup`, and `Matroid.coveringNumber_of_isSeparator`.
- **Edmonds Base Packing**: `Matroid.packingNumber`, `Matroid.packingNumber_def`,
  `Matroid.coe_le_packingNumber_iff`, `Matroid.packingNumber_eq_top_of_rank_eq_zero`,
  `Matroid.packingNumber_lt_top_of_rank_pos`, `Matroid.coe_le_packingNumber_iff_forall_mul_le`,
  `Matroid.coe_le_packingNumber_iff_forall_le_div`, `Matroid.edmonds_packing_minMax`,
  `Matroid.edmonds_packing_isGreatest_isLeast`, `Matroid.packingNumber_eq_edmonds_inf`, and
  `Matroid.packingNumber_of_isSeparator`.
- **Nash–Williams Arboricity & Tree Packing**: `Graph.exists_forest_partition_iff`,
  `Graph.nashWilliams_arboricity_minMax`, and `Graph.tutte_nashWilliams_tree_packing_minMax`.
- **Tutte $k$-Connectivity**: `Matroid.tutteConn_add_ncard_eq_rk_add_dual_rk`,
  `Matroid.tutteConn_eq_rk_add_dual_rk_sub_ncard`, `Matroid.TutteConnected`,
  `Matroid.tutteConnected_def`, `Matroid.tutteConnected_iff`,
  `Matroid.tutteConnected_iff_le_tutteConnectivity`, `Matroid.tutteConnected_mono`,
  `Matroid.tutteConnected_zero`, `Matroid.tutteConnected_one`,
  `Matroid.tutteConnected_two_iff_connected`, `Matroid.tutteConnected_three_iff_threeConnected`,
  `Matroid.tutteConnected_dual_iff`, `Matroid.Iso.tutteConnected_iff`,
  `Matroid.IsIso.tutteConnected_iff`, `Matroid.IsTutteSeparation.inter_or_union`,
  `Matroid.unif_tutteConn_eq`, and `Matroid.unif_two_four_tutteConnected_three`.
- **Non-Vacuity & Sharpness Witnesses**: `Matroid.exists_covering_packing_unif_two_five`,
  `Graph.exists_banana_arboricity_tree_packing_two`, and
  `Matroid.exists_tutteConnected_hierarchy`.
-/

public section

open Set Function

private lemma enat_eq_of_le_coe_iff {a b : ℕ∞} (h : ∀ k : ℕ, a ≤ (k : ℕ∞) ↔ b ≤ (k : ℕ∞)) :
    a = b := by
  cases a with
  | top =>
    cases b with
    | top => rfl
    | coe n => exact absurd ((h n).mpr le_rfl) (not_le_of_gt (ENat.natCast_lt_top n))
  | coe m =>
    cases b with
    | top => exact absurd ((h m).mp le_rfl) (not_le_of_gt (ENat.natCast_lt_top m))
    | coe n =>
      exact congrArg ((↑) : ℕ → ℕ∞)
        (le_antisymm (Nat.cast_le.mp ((h n).mpr le_rfl)) (Nat.cast_le.mp ((h m).mp le_rfl)))

private lemma enat_eq_of_coe_le_iff {a b : ℕ∞} (h : ∀ k : ℕ, (k : ℕ∞) ≤ a ↔ (k : ℕ∞) ≤ b) :
    a = b := by
  cases a with
  | top =>
    cases b with
    | top => rfl
    | coe n =>
      exact absurd (Nat.cast_le.mp ((h (n + 1)).mp le_top)) (by omega)
  | coe m =>
    cases b with
    | top => exact absurd (Nat.cast_le.mp ((h (m + 1)).mpr le_top)) (by omega)
    | coe n =>
      exact congrArg ((↑) : ℕ → ℕ∞)
        (le_antisymm (Nat.cast_le.mp ((h m).mp le_rfl)) (Nat.cast_le.mp ((h n).mpr le_rfl)))

private lemma nat_ceil_div_le_iff {a b k : ℕ} (hb : 0 < b) :
    Nat.ceil ((a : ℝ) / (b : ℝ)) ≤ k ↔ a ≤ k * b := by
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  rw [Nat.ceil_le, div_le_iff₀ hbR, ← Nat.cast_mul, Nat.cast_le]

private lemma nat_ceil_div_eq_add_sub_one_div {a b : ℕ} (hb : 0 < b) :
    Nat.ceil ((a : ℝ) / (b : ℝ)) = (a + b - 1) / b := by
  refine le_antisymm ?_ ?_
  · rw [nat_ceil_div_le_iff hb]
    have h1 := Nat.div_add_mod (a + b - 1) b
    have h2 := Nat.mod_lt (a + b - 1) hb
    rw [mul_comm] at h1
    omega
  · rw [Nat.div_le_iff_le_mul_add_pred hb]
    have h1 : a ≤ Nat.ceil ((a : ℝ) / (b : ℝ)) * b := (nat_ceil_div_le_iff hb).mp le_rfl
    rw [mul_comm] at h1
    omega

private lemma ncard_sdiff_univ_fin {n : ℕ} (X : Set (Fin n)) :
    (univ \ X).ncard = n - X.ncard := by
  have hsum : X.ncard + (univ \ X).ncard = (univ : Set (Fin n)).ncard := by
    rw [← ncard_union_eq disjoint_sdiff_right (toFinite X) (toFinite _),
      union_sdiff_cancel (subset_univ X)]
  have huniv : (univ : Set (Fin n)).ncard = n := by simp
  omega

private lemma finset_ncard_biUnion_le {ι α : Type*} (s : Finset ι)
    (f : ι → Set α) : (⋃ i ∈ s, f i).ncard ≤ ∑ i ∈ s, (f i).ncard := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (ncard_union_le _ _).trans (Nat.add_le_add_left ih _)

private lemma finset_ncard_biUnion_eq {α : Type*} (s : Finset (Set α))
    (hfin : ∀ S ∈ s, S.Finite) (hdisj : (s : Set (Set α)).PairwiseDisjoint id) :
    (⋃ S ∈ s, S).ncard = ∑ S ∈ s, S.ncard := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert A t hAt ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hAt]
    have hAfin : A.Finite := hfin A (Finset.mem_insert_self A t)
    have htfin : (⋃ S ∈ t, S).Finite :=
      t.finite_toSet.biUnion fun S hS ↦ hfin S (Finset.mem_insert_of_mem hS)
    have hdisjAt : Disjoint A (⋃ S ∈ t, S) :=
      disjoint_iUnion₂_right.mpr fun S hS ↦
        hdisj (Finset.mem_insert_self A t) (Finset.mem_insert_of_mem hS) (fun h ↦ hAt (h ▸ hS))
    rw [ncard_union_eq hdisjAt hAfin htfin,
      ih (fun S hS ↦ hfin S (Finset.mem_insert_of_mem hS))
        (hdisj.subset (by simp [Finset.coe_insert]))]

namespace Matroid

/-! ### 1. Edmonds Matroid Covering Theorem -/

section Covering

variable {α : Type*} {M : Matroid α} {k : ℕ}

/-- The covering number `M.coveringNumber : ℕ∞` of a matroid `M` is the minimum number of pairwise
disjoint independent sets whose union is the ground set `M.E`, equal to `⊤` when no finite
covering exists. -/
noncomputable def coveringNumber (M : Matroid α) : ℕ∞ :=
  ⨅ (k : ℕ) (_ : ∃ Is : Fin k → Set α,
      (∀ i, M.Indep (Is i)) ∧ Pairwise (Disjoint on Is) ∧ ⋃ i, Is i = M.E),
    (k : ℕ∞)

/-- Unfolded definition of `Matroid.coveringNumber`. -/
theorem coveringNumber_def (M : Matroid α) :
    M.coveringNumber =
      ⨅ (k : ℕ) (_ : ∃ Is : Fin k → Set α,
          (∀ i, M.Indep (Is i)) ∧ Pairwise (Disjoint on Is) ∧ ⋃ i, Is i = M.E),
        (k : ℕ∞) := by
  rw [coveringNumber]

private lemma rk_pos_of_loopless_nonempty [M.Finite] [M.Loopless] {X : Set α}
    (hXE : X ⊆ M.E) (hXne : X.Nonempty) : 0 < M.rk X := by
  obtain ⟨e, heX⟩ := hXne
  have hind : M.Indep {e} :=
    indep_singleton.mpr ((M.not_isLoop_iff (hXE heX)).mp (M.not_isLoop e))
  have hle : M.rk {e} ≤ M.rk X := M.rk_mono (singleton_subset_iff.mpr heX)
  rw [hind.rk_eq_ncard, ncard_singleton] at hle
  omega

private lemma exists_covering_mono {k₁ k₂ : ℕ} (h : k₁ ≤ k₂)
    (hcov : ∃ Is : Fin k₁ → Set α,
      (∀ i, M.Indep (Is i)) ∧ Pairwise (Disjoint on Is) ∧ ⋃ i, Is i = M.E) :
    ∃ Is : Fin k₂ → Set α,
      (∀ i, M.Indep (Is i)) ∧ Pairwise (Disjoint on Is) ∧ ⋃ i, Is i = M.E := by
  classical
  rcases hcov with ⟨Is, hI, hdisj, hunion⟩
  refine ⟨fun i ↦ if hi : i.1 < k₁ then Is ⟨i.1, hi⟩ else ∅, ?_, ?_, ?_⟩
  · intro i
    dsimp only
    split_ifs with hi
    · exact hI ⟨i.1, hi⟩
    · exact M.empty_indep
  · intro i j hij
    dsimp only [Function.onFun]
    split_ifs with hi hj hj
    · exact hdisj (fun heq ↦ hij (Fin.ext (Fin.mk.inj heq)))
    · exact disjoint_empty _
    · exact empty_disjoint _
    · exact empty_disjoint _
  · rw [← hunion]
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨i, hx⟩
      split_ifs at hx with hi
      · exact ⟨⟨i.1, hi⟩, hx⟩
      · exact hx.elim
    · rintro ⟨i, hx⟩
      exact ⟨⟨i.1, lt_of_lt_of_le i.2 h⟩, by simp [i.2, hx]⟩

/-- `M.coveringNumber ≤ k` if and only if `M.E` can be partitioned into `k` pairwise disjoint
independent sets of `M`. -/
theorem coveringNumber_le_coe_iff (M : Matroid α) (k : ℕ) :
    M.coveringNumber ≤ (k : ℕ∞) ↔
      ∃ Is : Fin k → Set α,
        (∀ i, M.Indep (Is i)) ∧ Pairwise (Disjoint on Is) ∧ ⋃ i, Is i = M.E := by
  constructor
  · intro hle
    by_contra hnot
    have hinf : ((k + 1 : ℕ) : ℕ∞) ≤ M.coveringNumber := by
      rw [coveringNumber_def]
      refine le_iInf₂ fun m hm ↦ Nat.cast_le.mpr ?_
      by_contra hlt
      exact hnot (exists_covering_mono (by omega) hm)
    exact absurd (Nat.cast_le.mp (hinf.trans hle)) (by omega)
  · intro hcov
    rw [coveringNumber_def]
    exact iInf₂_le k hcov

/-- For a finite matroid `M`, `M.coveringNumber = ⊤` if and only if `M` has a loop. -/
theorem coveringNumber_eq_top_iff_exists_isLoop (M : Matroid α) [M.Finite] :
    M.coveringNumber = ⊤ ↔ ∃ e, M.IsLoop e := by
  constructor
  · intro htop
    by_contra hno
    push Not at hno
    have _ : Finite M.E := M.ground_finite.to_subtype
    let eEquiv : Fin (Nat.card M.E) ≃ M.E := (Finite.equivFin M.E).symm
    have hcov : M.coveringNumber ≤ (Nat.card M.E : ℕ∞) := by
      rw [coveringNumber_le_coe_iff]
      refine ⟨fun i ↦ {(eEquiv i).1}, ?_, ?_, ?_⟩
      · intro i
        exact indep_singleton.mpr ((M.not_isLoop_iff (eEquiv i).2).mp (hno (eEquiv i).1))
      · intro i j hij
        simp only [Function.onFun, disjoint_singleton]
        exact fun heq ↦ hij (eEquiv.injective (Subtype.ext heq))
      · ext x
        simp only [mem_iUnion, mem_singleton_iff]
        exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (eEquiv i).2,
          fun hx ↦ ⟨eEquiv.symm ⟨x, hx⟩, by simp only [Equiv.apply_symm_apply]⟩⟩
    rw [htop] at hcov
    exact not_le_of_gt (ENat.natCast_lt_top _) hcov
  · rintro ⟨e, he⟩
    rw [eq_top_iff, coveringNumber_def]
    refine le_iInf₂ fun k ⟨Is, hI, _, hunion⟩ ↦ ?_
    obtain ⟨i, hei⟩ := mem_iUnion.mp (hunion.symm ▸ he.mem_ground)
    exact (he.dep.not_indep ((hI i).subset (singleton_subset_iff.mpr hei))).elim

/-- Every finite loopless matroid has finite covering number. -/
theorem coveringNumber_lt_top_of_loopless (M : Matroid α) [M.Finite] [M.Loopless] :
    M.coveringNumber < ⊤ := by
  rw [lt_top_iff_ne_top]
  intro htop
  obtain ⟨e, he⟩ := (M.coveringNumber_eq_top_iff_exists_isLoop).mp htop
  exact M.not_isLoop e he

/-- **Edmonds Covering Criterion**: a finite matroid `M` has covering number at most `k` if and only
if every subset `X ⊆ M.E` satisfies `X.ncard ≤ k * M.rk X`. -/
theorem coveringNumber_le_iff_forall_ncard_le (M : Matroid α) [M.Finite] (k : ℕ) :
    M.coveringNumber ≤ (k : ℕ∞) ↔ ∀ X ⊆ M.E, X.ncard ≤ k * M.rk X := by
  rw [coveringNumber_le_coe_iff]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · constructor
    · rintro ⟨_, _, _, hunion⟩ X hXE
      have hE : M.E = ∅ := by simpa using hunion.symm
      rw [hE, subset_empty_iff] at hXE
      simp [hXE]
    · intro h
      have hcard0 : M.E.ncard = 0 :=
        Nat.eq_zero_of_le_zero (by simpa using h M.E Subset.rfl)
      have hE : M.E = ∅ := (ncard_eq_zero M.ground_finite).mp hcard0
      exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, by simp [hE]⟩
  · have _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    let F : Fin k → Matroid α := fun _ ↦ M
    have hFE : (indexedUnion F).E = M.E := by rw [indexedUnion_ground]; exact iUnion_const M.E
    have hEqIndep :
        (∃ Is : Fin k → Set α,
          (∀ i, M.Indep (Is i)) ∧ Pairwise (Disjoint on Is) ∧ ⋃ i, Is i = M.E) ↔
        (indexedUnion F).Indep M.E := by
      rw [indexedUnion_indep_iff_pairwiseDisjoint]
      exact ⟨fun ⟨Is, h1, h2, h3⟩ ↦ ⟨Is, h1, h2, h3.symm⟩,
        fun ⟨Is, h1, h2, h3⟩ ↦ ⟨Is, h1, h2, h3.symm⟩⟩
    rw [hEqIndep]
    have hrk_eq :
        (indexedUnion F).rk M.E =
          sInf ((fun A ↦ k * M.rk A + (M.E \ A).ncard) '' {A | A ⊆ M.E}) := by
      have h := indexedUnion_rk_eq F M.E
      have hunionE : (⋃ _ : Fin k, M.E) = M.E := iUnion_const M.E
      have hsum_rk : ∀ A : Set α, (∑ _ : Fin k, M.rk A) = k * M.rk A := fun A ↦ by
        rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]
      simpa only [F, hunionE, inter_self, hsum_rk] using h
    have himg_ne : ((fun A ↦ k * M.rk A + (M.E \ A).ncard) '' {A | A ⊆ M.E}).Nonempty :=
      ⟨_, ⟨∅, empty_subset _, rfl⟩⟩
    have hind_iff : (indexedUnion F).Indep M.E ↔ M.E.ncard ≤ (indexedUnion F).rk M.E := by
      refine ⟨fun hI ↦ hI.rk_eq_ncard.ge, fun hle ↦ ?_⟩
      rw [← nullity_eq_zero_iff_indep (hFE ▸ Subset.rfl) M.ground_finite]
      have hadd := (indexedUnion F).rk_add_nullity (X := M.E) (by
        rw [hFE, inter_self]; exact M.ground_finite)
      rw [hFE, inter_self] at hadd
      omega
    rw [hind_iff, hrk_eq, le_csInf_iff ⟨0, fun _ _ ↦ Nat.zero_le _⟩ himg_ne]
    constructor
    · intro h X hXE
      have hX : M.E.ncard ≤ k * M.rk X + (M.E \ X).ncard := h _ ⟨X, hXE, rfl⟩
      have hsplit : X.ncard + (M.E \ X).ncard = M.E.ncard := by
        rw [← ncard_union_eq disjoint_sdiff_right (M.ground_finite.subset hXE)
          M.ground_finite.sdiff, union_sdiff_cancel hXE]
      omega
    · rintro h _ ⟨X, hXE, rfl⟩
      have hX := h X hXE
      have hsplit : X.ncard + (M.E \ X).ncard = M.E.ncard := by
        rw [← ncard_union_eq disjoint_sdiff_right (M.ground_finite.subset hXE)
          M.ground_finite.sdiff, union_sdiff_cancel hXE]
      dsimp only
      omega

/-- Ceiling form of Edmonds' covering criterion for finite loopless matroids: `M.coveringNumber ≤ k`
if and only if every nonempty subset `X ⊆ M.E` satisfies `⌈|X| / r(X)⌉ ≤ k`. -/
theorem coveringNumber_le_iff_forall_ceil_le (M : Matroid α) [M.Finite] [M.Loopless] (k : ℕ) :
    M.coveringNumber ≤ (k : ℕ∞) ↔
      ∀ X ⊆ M.E, X.Nonempty → Nat.ceil ((X.ncard : ℝ) / (M.rk X : ℝ)) ≤ k := by
  rw [coveringNumber_le_iff_forall_ncard_le]
  constructor
  · intro h X hXE hXne
    exact (nat_ceil_div_le_iff (M.rk_pos_of_loopless_nonempty hXE hXne)).mpr (h X hXE)
  · intro h X hXE
    rcases X.eq_empty_or_nonempty with rfl | hXne
    · simp
    · exact (nat_ceil_div_le_iff (M.rk_pos_of_loopless_nonempty hXE hXne)).mp (h X hXE hXne)

/-- **Edmonds Matroid Covering Min-Max Theorem**: for a finite loopless matroid `M`, the minimum
number of pairwise disjoint independent sets partitioning `M.E` equals the maximum of
`⌈|X| / r(X)⌉` over all nonempty subsets `X ⊆ M.E`. -/
theorem edmonds_covering_minMax (M : Matroid α) [M.Finite] [M.Loopless] :
    sInf {k : ℕ | ∃ Is : Fin k → Set α, (∀ i, M.Indep (Is i)) ∧
        Pairwise (Disjoint on Is) ∧ ⋃ i, Is i = M.E} =
      sSup ((fun X : Set α ↦ Nat.ceil ((X.ncard : ℝ) / (M.rk X : ℝ))) ''
        {X : Set α | X ⊆ M.E ∧ X.Nonempty}) := by
  set S : Set ℕ := {k : ℕ | ∃ Is : Fin k → Set α, (∀ i, M.Indep (Is i)) ∧
      Pairwise (Disjoint on Is) ∧ ⋃ i, Is i = M.E}
  set f : Set α → ℕ := fun X ↦ Nat.ceil ((X.ncard : ℝ) / (M.rk X : ℝ))
  set T : Set ℕ := f '' {X : Set α | X ⊆ M.E ∧ X.Nonempty}
  have hmemS : ∀ k : ℕ, k ∈ S ↔ ∀ X ⊆ M.E, X.Nonempty → f X ≤ k := fun k ↦ by
    change (∃ Is : Fin k → Set α, _) ↔ _
    rw [← coveringNumber_le_coe_iff, coveringNumber_le_iff_forall_ceil_le]
  rcases M.E.eq_empty_or_nonempty with hE | hEne
  · have h0 : 0 ∈ S := (hmemS 0).mpr fun X hXE hXne ↦
      (hXne.ne_empty (subset_empty_iff.mp (hE ▸ hXE))).elim
    have hTempty : T = ∅ := by
      ext y
      simp only [T, mem_image, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
      intro X hX _
      exact hX.2.ne_empty (subset_empty_iff.mp (hE ▸ hX.1))
    rw [hTempty, csSup_empty]
    exact le_antisymm (Nat.sInf_le h0) (Nat.zero_le _)
  · have hsub : {X : Set α | X ⊆ M.E ∧ X.Nonempty} ⊆ {b | b ⊆ M.E} := fun _ hX ↦ hX.1
    have hTfin : T.Finite := (M.ground_finite.finite_subsets.subset hsub).image f
    have hTne : T.Nonempty := ⟨f M.E, M.E, ⟨Subset.rfl, hEne⟩, rfl⟩
    have hSne : S.Nonempty := by
      obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp M.coveringNumber_lt_top_of_loopless.ne
      exact ⟨k, (coveringNumber_le_coe_iff M k).mp hk.symm.le⟩
    refine le_antisymm ?_ ?_
    · refine Nat.sInf_le ((hmemS _).mpr fun X hXE hXne ↦ ?_)
      exact le_csSup hTfin.bddAbove ⟨X, ⟨hXE, hXne⟩, rfl⟩
    · refine csSup_le hTne ?_
      rintro _ ⟨X, ⟨hXE, hXne⟩, rfl⟩
      exact (hmemS (sInf S)).mp (Nat.sInf_mem hSne) X hXE hXne

/-- Explicit simultaneous `IsLeast` and `IsGreatest` attainment for Edmonds' matroid covering
min-max theorem on any finite loopless matroid with nonempty ground set. -/
theorem edmonds_covering_isLeast_isGreatest (M : Matroid α) [M.Finite] [M.Loopless]
    (hE : M.E.Nonempty) :
    ∃ k : ℕ,
      IsLeast {m : ℕ | ∃ Is : Fin m → Set α, (∀ i, M.Indep (Is i)) ∧
          Pairwise (Disjoint on Is) ∧ ⋃ i, Is i = M.E} k ∧
      IsGreatest ((fun X : Set α ↦ Nat.ceil ((X.ncard : ℝ) / (M.rk X : ℝ))) ''
        {X : Set α | X ⊆ M.E ∧ X.Nonempty}) k := by
  set S : Set ℕ := {m : ℕ | ∃ Is : Fin m → Set α, (∀ i, M.Indep (Is i)) ∧
      Pairwise (Disjoint on Is) ∧ ⋃ i, Is i = M.E}
  set f : Set α → ℕ := fun X ↦ Nat.ceil ((X.ncard : ℝ) / (M.rk X : ℝ))
  set T : Set ℕ := f '' {X : Set α | X ⊆ M.E ∧ X.Nonempty}
  have hsub : {X : Set α | X ⊆ M.E ∧ X.Nonempty} ⊆ {b | b ⊆ M.E} := fun _ hX ↦ hX.1
  have hTfin : T.Finite := (M.ground_finite.finite_subsets.subset hsub).image f
  have hTne : T.Nonempty := ⟨f M.E, M.E, ⟨Subset.rfl, hE⟩, rfl⟩
  have hSne : S.Nonempty := by
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp M.coveringNumber_lt_top_of_loopless.ne
    exact ⟨k, (coveringNumber_le_coe_iff M k).mp hk.symm.le⟩
  refine ⟨sInf S, ⟨Nat.sInf_mem hSne, fun _ hm ↦ Nat.sInf_le hm⟩, ?_⟩
  rw [M.edmonds_covering_minMax]
  exact ⟨Nat.sSup_mem hTne hTfin.bddAbove, fun _ hm ↦ le_csSup hTfin.bddAbove hm⟩

/-- Pure natural-number integer-division form of Edmonds' matroid covering min-max theorem,
replacing `⌈|X| / r(X)⌉` by `(|X| + r(X) - 1) / r(X)`. -/
theorem edmonds_covering_nat_div_minMax (M : Matroid α) [M.Finite] [M.Loopless] :
    sInf {k : ℕ | ∃ Is : Fin k → Set α, (∀ i, M.Indep (Is i)) ∧
        Pairwise (Disjoint on Is) ∧ ⋃ i, Is i = M.E} =
      sSup ((fun X : Set α ↦ (X.ncard + M.rk X - 1) / M.rk X) ''
        {X : Set α | X ⊆ M.E ∧ X.Nonempty}) := by
  rw [M.edmonds_covering_minMax]
  congr 1
  exact Set.image_congr fun X hX ↦
    nat_ceil_div_eq_add_sub_one_div (M.rk_pos_of_loopless_nonempty hX.1 hX.2)

/-- Extended-natural (`ℕ∞`) form of Edmonds' matroid covering theorem for finite loopless
matroids. -/
theorem coveringNumber_eq_edmonds_sup (M : Matroid α) [M.Finite] [M.Loopless] :
    M.coveringNumber =
      ((sSup ((fun X : Set α ↦ Nat.ceil ((X.ncard : ℝ) / (M.rk X : ℝ))) ''
        {X : Set α | X ⊆ M.E ∧ X.Nonempty}) : ℕ) : ℕ∞) := by
  rw [← M.edmonds_covering_minMax]
  set S : Set ℕ := {k : ℕ | ∃ Is : Fin k → Set α, (∀ i, M.Indep (Is i)) ∧
      Pairwise (Disjoint on Is) ∧ ⋃ i, Is i = M.E}
  have hSne : S.Nonempty := by
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp M.coveringNumber_lt_top_of_loopless.ne
    exact ⟨k, (coveringNumber_le_coe_iff M k).mp hk.symm.le⟩
  refine le_antisymm ((coveringNumber_le_coe_iff M (sInf S)).mpr (Nat.sInf_mem hSne)) ?_
  rw [coveringNumber_def]
  exact le_iInf₂ fun k hk ↦ Nat.cast_le.mpr (Nat.sInf_le hk)

end Covering

/-! ### 2. Edmonds Base-Packing Theorem and Separator Decompositions -/

section Packing

variable {α : Type*} {M : Matroid α} {k : ℕ}

/-- The base-packing number `M.packingNumber : ℕ∞` of a matroid `M` is the supremum of `k` over all
families of `k` pairwise disjoint bases of `M`. -/
noncomputable def packingNumber (M : Matroid α) : ℕ∞ :=
  ⨆ (k : ℕ) (_ : ∃ Bs : Fin k → Set α,
      (∀ i, M.IsBase (Bs i)) ∧ Pairwise (Disjoint on Bs)),
    (k : ℕ∞)

/-- Unfolded definition of `Matroid.packingNumber`. -/
theorem packingNumber_def (M : Matroid α) :
    M.packingNumber =
      ⨆ (k : ℕ) (_ : ∃ Bs : Fin k → Set α,
          (∀ i, M.IsBase (Bs i)) ∧ Pairwise (Disjoint on Bs)),
        (k : ℕ∞) := by
  rw [packingNumber]

private lemma exists_packing_anti {k₁ k₂ : ℕ} (h : k₁ ≤ k₂)
    (hpack : ∃ Bs : Fin k₂ → Set α, (∀ i, M.IsBase (Bs i)) ∧ Pairwise (Disjoint on Bs)) :
    ∃ Bs : Fin k₁ → Set α, (∀ i, M.IsBase (Bs i)) ∧ Pairwise (Disjoint on Bs) := by
  rcases hpack with ⟨Bs, hB, hdisj⟩
  exact ⟨fun i ↦ Bs (Fin.castLE h i), fun i ↦ hB _,
    fun i j hij ↦ hdisj (fun heq ↦ hij (Fin.castLE_injective h heq))⟩

/-- `k ≤ M.packingNumber` if and only if `M` admits `k` pairwise disjoint bases. -/
theorem coe_le_packingNumber_iff (M : Matroid α) (k : ℕ) :
    (k : ℕ∞) ≤ M.packingNumber ↔
      ∃ Bs : Fin k → Set α, (∀ i, M.IsBase (Bs i)) ∧ Pairwise (Disjoint on Bs) := by
  constructor
  · intro hle
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
    · by_contra hnot
      have hsup : M.packingNumber ≤ ((k - 1 : ℕ) : ℕ∞) := by
        rw [packingNumber_def]
        refine iSup₂_le fun m hm ↦ Nat.cast_le.mpr ?_
        by_contra hlt
        exact hnot (exists_packing_anti (by omega) hm)
      exact absurd (Nat.cast_le.mp (hle.trans hsup)) (by omega)
  · intro hpack
    rw [packingNumber_def]
    exact le_iSup₂_of_le k hpack le_rfl

/-- Every rank-finite matroid of rank `0` has infinite base-packing number `⊤`. -/
theorem packingNumber_eq_top_of_rank_eq_zero (M : Matroid α) [RankFinite M] (hr : M.rank = 0) :
    M.packingNumber = ⊤ := by
  obtain ⟨B, hB⟩ := M.exists_isBase
  have hBempty : B = ∅ :=
    encard_eq_zero.mp (by rw [hB.encard_eq_eRank, ← M.cast_rank_eq, hr, Nat.cast_zero])
  have hbase0 : M.IsBase ∅ := hBempty ▸ hB
  by_contra hne
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne
  have hle : ((n + 1 : ℕ) : ℕ∞) ≤ M.packingNumber :=
    (coe_le_packingNumber_iff M (n + 1)).mpr
      ⟨fun _ ↦ ∅, fun _ ↦ hbase0, fun _ _ _ ↦ empty_disjoint _⟩
  rw [← hn] at hle
  exact absurd (Nat.cast_le.mp hle) (by omega)

/-- **Edmonds Base-Packing Criterion**: a finite matroid `M` admits `k` pairwise disjoint bases
(`k ≤ M.packingNumber`) if and only if every `X ⊆ M.E` satisfies
`k * (M.rank - M.rk X) ≤ (M.E \ X).ncard`. -/
theorem coe_le_packingNumber_iff_forall_mul_le (M : Matroid α) [M.Finite] (k : ℕ) :
    (k : ℕ∞) ≤ M.packingNumber ↔
      ∀ X ⊆ M.E, k * (M.rank - M.rk X) ≤ (M.E \ X).ncard := by
  rw [coe_le_packingNumber_iff]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨fun _ _ _ ↦ by simp, fun _ ↦ ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩⟩
  · have _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    let F : Fin k → Matroid α := fun _ ↦ M
    rw [← indexedUnion_rank_eq_sum_iff F]
    have hsum : (∑ _ : Fin k, M.rank) = k * M.rank := by
      rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]
    have hFE : (indexedUnion F).E = M.E := by rw [indexedUnion_ground]; exact iUnion_const M.E
    have hle_sum : (indexedUnion F).rank ≤ k * M.rank := by
      have h := indexedUnion_eRank_le_sum F
      rw [← (indexedUnion F).cast_rank_eq] at h
      have h' : (∑ i : Fin k, (F i).eRank) = ((k * M.rank : ℕ) : ℕ∞) := by
        calc (∑ i : Fin k, (F i).eRank) = ∑ _ : Fin k, (M.rank : ℕ∞) := by
              refine Finset.sum_congr rfl fun _ _ ↦ ?_
              exact M.cast_rank_eq.symm
          _ = k • (M.rank : ℕ∞) := by rw [Finset.sum_const, Finset.card_fin]
          _ = ((k * M.rank : ℕ) : ℕ∞) := by rw [nsmul_eq_mul, Nat.cast_mul]
      rw [h'] at h
      exact Nat.cast_le.mp h
    have heq_iff : (indexedUnion F).rank = ∑ _ : Fin k, M.rank ↔
        k * M.rank ≤ (indexedUnion F).rank := by
      rw [hsum]
      exact ⟨fun h ↦ h.ge, fun h ↦ le_antisymm hle_sum h⟩
    rw [heq_iff]
    have hrank_eq :
        (indexedUnion F).rank =
          sInf ((fun A ↦ k * M.rk A + (M.E \ A).ncard) '' {A | A ⊆ M.E}) := by
      have h := indexedUnion_rk_eq F M.E
      have hunionE : (⋃ _ : Fin k, M.E) = M.E := iUnion_const M.E
      have hr : (indexedUnion F).rk M.E = (indexedUnion F).rank := by rw [← hFE, rk_ground]
      have hsum_rk : ∀ A : Set α, (∑ _ : Fin k, M.rk A) = k * M.rk A := fun A ↦ by
        rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]
      rw [hr] at h
      simpa only [F, hunionE, inter_self, hsum_rk] using h
    have himg_ne : ((fun A ↦ k * M.rk A + (M.E \ A).ncard) '' {A | A ⊆ M.E}).Nonempty :=
      ⟨_, ⟨∅, empty_subset _, rfl⟩⟩
    rw [hrank_eq, le_csInf_iff ⟨0, fun _ _ ↦ Nat.zero_le _⟩ himg_ne]
    constructor
    · intro h X hXE
      have hX : k * M.rank ≤ k * M.rk X + (M.E \ X).ncard := h _ ⟨X, hXE, rfl⟩
      rw [Nat.mul_sub]
      omega
    · rintro h _ ⟨X, hXE, rfl⟩
      have hX := h X hXE
      have hrle : k * M.rk X ≤ k * M.rank := Nat.mul_le_mul_left k (M.rk_le_rank X)
      rw [Nat.mul_sub] at hX
      dsimp only
      omega

/-- Every finite matroid of positive rank has finite base-packing number. -/
theorem packingNumber_lt_top_of_rank_pos (M : Matroid α) [M.Finite] (hr : 0 < M.rank) :
    M.packingNumber < ⊤ := by
  have hle : M.packingNumber ≤ (M.E.ncard : ℕ∞) := by
    rw [packingNumber_def]
    refine iSup₂_le fun k hk ↦ Nat.cast_le.mpr ?_
    have h0 := ((coe_le_packingNumber_iff_forall_mul_le M k).mp
      ((coe_le_packingNumber_iff M k).mpr hk)) ∅ (empty_subset _)
    rw [rk_empty, Nat.sub_zero, sdiff_empty] at h0
    have h1 : k * 1 ≤ k * M.rank := Nat.mul_le_mul_left k hr
    omega
  exact hle.trans_lt (ENat.natCast_lt_top _)

/-- Floor-division form of Edmonds' base-packing criterion: `k ≤ M.packingNumber` if and only if
every subset `X ⊆ M.E` with `M.rk X < M.rank` satisfies
`k ≤ (M.E \ X).ncard / (M.rank - M.rk X)`. -/
theorem coe_le_packingNumber_iff_forall_le_div (M : Matroid α) [M.Finite] (k : ℕ) :
    (k : ℕ∞) ≤ M.packingNumber ↔
      ∀ X ⊆ M.E, M.rk X < M.rank → k ≤ (M.E \ X).ncard / (M.rank - M.rk X) := by
  rw [coe_le_packingNumber_iff_forall_mul_le]
  constructor
  · intro h X hXE hlt
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (h X hXE)
  · intro h X hXE
    rcases lt_or_ge (M.rk X) M.rank with hlt | hge
    · exact (Nat.le_div_iff_mul_le (by omega)).mp (h X hXE hlt)
    · simp [Nat.sub_eq_zero_of_le hge]

/-- **Edmonds Base-Packing Min-Max Theorem**: for a finite matroid `M` of positive rank, the
maximum number of pairwise disjoint bases of `M` equals the minimum of
`⌊|E \ X| / (r(M) - r(X))⌋` over all subsets `X ⊆ M.E` with `r(X) < r(M)`. -/
theorem edmonds_packing_minMax (M : Matroid α) [M.Finite] (hr : 0 < M.rank) :
    sSup {k : ℕ | ∃ Bs : Fin k → Set α, (∀ i, M.IsBase (Bs i)) ∧
        Pairwise (Disjoint on Bs)} =
      sInf ((fun X : Set α ↦ (M.E \ X).ncard / (M.rank - M.rk X)) ''
        {X : Set α | X ⊆ M.E ∧ M.rk X < M.rank}) := by
  set S : Set ℕ := {k : ℕ | ∃ Bs : Fin k → Set α, (∀ i, M.IsBase (Bs i)) ∧
      Pairwise (Disjoint on Bs)}
  set f : Set α → ℕ := fun X ↦ (M.E \ X).ncard / (M.rank - M.rk X)
  set T : Set ℕ := f '' {X : Set α | X ⊆ M.E ∧ M.rk X < M.rank}
  have hmemS : ∀ k : ℕ, k ∈ S ↔ ∀ X ⊆ M.E, M.rk X < M.rank → k ≤ f X := fun k ↦ by
    change (∃ Bs : Fin k → Set α, _) ↔ _
    rw [← coe_le_packingNumber_iff, coe_le_packingNumber_iff_forall_le_div]
  have hTne : T.Nonempty := ⟨f ∅, ∅, ⟨empty_subset _, by rwa [rk_empty]⟩, rfl⟩
  have hSne : S.Nonempty := ⟨0, (hmemS 0).mpr fun _ _ _ ↦ Nat.zero_le _⟩
  have hSbdd : BddAbove S :=
    ⟨f ∅, fun k hk ↦ (hmemS k).mp hk ∅ (empty_subset _) (by rwa [rk_empty])⟩
  refine le_antisymm ?_ ?_
  · refine csSup_le hSne fun k hk ↦ le_csInf hTne ?_
    rintro _ ⟨X, ⟨hXE, hlt⟩, rfl⟩
    exact (hmemS k).mp hk X hXE hlt
  · refine le_csSup hSbdd ((hmemS _).mpr fun X hXE hlt ↦ ?_)
    exact Nat.sInf_le ⟨X, ⟨hXE, hlt⟩, rfl⟩

/-- Explicit simultaneous `IsGreatest` and `IsLeast` attainment for Edmonds' base-packing min-max
theorem on any finite matroid of positive rank. -/
theorem edmonds_packing_isGreatest_isLeast (M : Matroid α) [M.Finite] (hr : 0 < M.rank) :
    ∃ k : ℕ,
      IsGreatest {m : ℕ | ∃ Bs : Fin m → Set α, (∀ i, M.IsBase (Bs i)) ∧
          Pairwise (Disjoint on Bs)} k ∧
      IsLeast ((fun X : Set α ↦ (M.E \ X).ncard / (M.rank - M.rk X)) ''
        {X : Set α | X ⊆ M.E ∧ M.rk X < M.rank}) k := by
  set S : Set ℕ := {m : ℕ | ∃ Bs : Fin m → Set α, (∀ i, M.IsBase (Bs i)) ∧
      Pairwise (Disjoint on Bs)}
  set f : Set α → ℕ := fun X ↦ (M.E \ X).ncard / (M.rank - M.rk X)
  set T : Set ℕ := f '' {X : Set α | X ⊆ M.E ∧ M.rk X < M.rank}
  have hTne : T.Nonempty := ⟨f ∅, ∅, ⟨empty_subset _, by rwa [rk_empty]⟩, rfl⟩
  have hSne : S.Nonempty := ⟨0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  have hSbdd : BddAbove S := ⟨f ∅, fun k hk ↦
    (coe_le_packingNumber_iff_forall_le_div M k).mp
      ((coe_le_packingNumber_iff M k).mpr hk) ∅ (empty_subset _) (by rwa [rk_empty])⟩
  refine ⟨sSup S, ⟨Nat.sSup_mem hSne hSbdd, fun _ hm ↦ le_csSup hSbdd hm⟩, ?_⟩
  rw [M.edmonds_packing_minMax hr]
  exact ⟨Nat.sInf_mem hTne, fun _ hm ↦ Nat.sInf_le hm⟩

/-- Extended-natural (`ℕ∞`) form of Edmonds' base-packing theorem for finite matroids of positive
rank. -/
theorem packingNumber_eq_edmonds_inf (M : Matroid α) [M.Finite] (hr : 0 < M.rank) :
    M.packingNumber =
      ((sInf ((fun X : Set α ↦ (M.E \ X).ncard / (M.rank - M.rk X)) ''
        {X : Set α | X ⊆ M.E ∧ M.rk X < M.rank}) : ℕ) : ℕ∞) := by
  rw [← M.edmonds_packing_minMax hr]
  set S : Set ℕ := {k : ℕ | ∃ Bs : Fin k → Set α, (∀ i, M.IsBase (Bs i)) ∧
      Pairwise (Disjoint on Bs)}
  have hSne : S.Nonempty := ⟨0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  have hSbdd : BddAbove S := ⟨(M.E \ ∅).ncard / (M.rank - M.rk ∅), fun k hk ↦
    (coe_le_packingNumber_iff_forall_le_div M k).mp
      ((coe_le_packingNumber_iff M k).mpr hk) ∅ (empty_subset _) (by rwa [rk_empty])⟩
  refine le_antisymm ?_ ((coe_le_packingNumber_iff M (sSup S)).mpr (Nat.sSup_mem hSne hSbdd))
  rw [packingNumber_def]
  exact iSup₂_le fun k hk ↦ Nat.cast_le.mpr (le_csSup hSbdd hk)

private lemma isSeparator_isBase_inter {X B : Set α} (hX : M.IsSeparator X) (hB : M.IsBase B) :
    (M ↾ X).IsBase (B ∩ X) := by
  classical
  rw [isBase_iff_maximal_indep, maximal_subset_iff]
  refine ⟨restrict_indep_iff.mpr ⟨(hX.indep_iff.mp hB.indep).1, inter_subset_right⟩,
    fun J hJ hsub ↦ ?_⟩
  rw [restrict_indep_iff] at hJ
  have h1 : (J ∪ (B \ X)) ∩ X = J := by
    ext x
    simp only [mem_inter_iff, mem_union, mem_sdiff]
    exact ⟨fun ⟨hx, hxX⟩ ↦ hx.elim id (fun h ↦ (h.2 hxX).elim), fun hx ↦ ⟨Or.inl hx, hJ.2 hx⟩⟩
  have h2 : (J ∪ (B \ X)) \ X = B \ X := by
    ext x
    simp only [mem_sdiff, mem_union]
    exact ⟨fun ⟨hx, hxX⟩ ↦ hx.elim (fun h ↦ (hxX (hJ.2 h)).elim) id, fun hx ↦ ⟨Or.inr hx, hx.2⟩⟩
  have hindU : M.Indep (J ∪ (B \ X)) := by
    rw [hX.indep_iff, h1, h2]
    exact ⟨hJ.1, (hX.indep_iff.mp hB.indep).2⟩
  have hBsub : B ⊆ J ∪ (B \ X) := fun x hx ↦
    if hxX : x ∈ X then Or.inl (hsub ⟨hx, hxX⟩) else Or.inr ⟨hx, hxX⟩
  have hEq : B = J ∪ (B \ X) := hB.eq_of_subset_indep hindU hBsub
  ext x
  exact ⟨fun hx ↦ hsub hx, fun hx ↦ ⟨hEq.symm ▸ Or.inl hx, hJ.2 hx⟩⟩

private lemma isSeparator_isBase_iff {X B : Set α} (hX : M.IsSeparator X) :
    M.IsBase B ↔ (M ↾ X).IsBase (B ∩ X) ∧ (M ↾ (M.E \ X)).IsBase (B \ X) ∧ B ⊆ M.E := by
  constructor
  · intro hB
    have hBE : B ⊆ M.E := hB.subset_ground
    have hBdiff : B ∩ (M.E \ X) = B \ X := by
      ext x
      simp only [mem_inter_iff, mem_sdiff]
      exact ⟨fun ⟨hxB, _, hxX⟩ ↦ ⟨hxB, hxX⟩, fun ⟨hxB, hxX⟩ ↦ ⟨hxB, hBE hxB, hxX⟩⟩
    exact ⟨isSeparator_isBase_inter hX hB, hBdiff ▸ isSeparator_isBase_inter hX.compl hB, hBE⟩
  · rintro ⟨hB₁, hB₂, _⟩
    rw [isBase_iff_maximal_indep, maximal_subset_iff]
    refine ⟨hX.indep_iff.mpr ⟨(restrict_indep_iff.mp hB₁.indep).1,
        (restrict_indep_iff.mp hB₂.indep).1⟩, fun J hJ hBJ ↦ ?_⟩
    have hJ₁ : (M ↾ X).Indep (J ∩ X) :=
      restrict_indep_iff.mpr ⟨(hX.indep_iff.mp hJ).1, inter_subset_right⟩
    have hJ₂ : (M ↾ (M.E \ X)).Indep (J \ X) :=
      restrict_indep_iff.mpr ⟨(hX.indep_iff.mp hJ).2, sdiff_subset_sdiff_left hJ.subset_ground⟩
    have hEq₁ : B ∩ X = J ∩ X := hB₁.eq_of_subset_indep hJ₁ (inter_subset_inter_left X hBJ)
    have hEq₂ : B \ X = J \ X := hB₂.eq_of_subset_indep hJ₂ (sdiff_subset_sdiff_left hBJ)
    ext x
    by_cases hxX : x ∈ X
    · have : x ∈ B ∩ X ↔ x ∈ J ∩ X := by rw [hEq₁]
      simpa [hxX] using this
    · have : x ∈ B \ X ↔ x ∈ J \ X := by rw [hEq₂]
      simpa [hxX] using this

/-- Separator decomposition for `Matroid.coveringNumber`: if `X` is a separator of `M`, then
`M.coveringNumber = max (M ↾ X).coveringNumber (M ↾ (M.E \ X)).coveringNumber`. -/
theorem coveringNumber_of_isSeparator {X : Set α} (hX : M.IsSeparator X) :
    M.coveringNumber = max (M ↾ X).coveringNumber (M ↾ (M.E \ X)).coveringNumber := by
  refine enat_eq_of_le_coe_iff fun k ↦ ?_
  rw [max_le_iff, coveringNumber_le_coe_iff, coveringNumber_le_coe_iff, coveringNumber_le_coe_iff]
  constructor
  · rintro ⟨Is, hI, hdisj, hunion⟩
    refine ⟨⟨fun i ↦ Is i ∩ X,
        fun i ↦ restrict_indep_iff.mpr ⟨(hX.indep_iff.mp (hI i)).1, inter_subset_right⟩,
        fun i j hij ↦ (hdisj hij).mono inter_subset_left inter_subset_left,
        by rw [restrict_ground_eq, ← iUnion_inter, hunion, inter_eq_right.mpr hX.subset_ground]⟩,
      ⟨fun i ↦ Is i \ X,
        fun i ↦ restrict_indep_iff.mpr ⟨(hX.indep_iff.mp (hI i)).2,
          sdiff_subset_sdiff_left (hI i).subset_ground⟩,
        fun i j hij ↦ (hdisj hij).mono sdiff_subset sdiff_subset,
        by rw [restrict_ground_eq, ← iUnion_sdiff, hunion]⟩⟩
  · rintro ⟨⟨Is₁, hI₁, hdisj₁, hunion₁⟩, ⟨Is₂, hI₂, hdisj₂, hunion₂⟩⟩
    refine ⟨fun i ↦ Is₁ i ∪ Is₂ i, ?_, ?_, ?_⟩
    · intro i
      have h1 := restrict_indep_iff.mp (hI₁ i)
      have h2 := restrict_indep_iff.mp (hI₂ i)
      rw [hX.indep_iff]
      have hint : (Is₁ i ∪ Is₂ i) ∩ X = Is₁ i := by
        ext x; simp only [mem_inter_iff, mem_union]
        exact ⟨fun ⟨hx, hxX⟩ ↦ hx.elim id (fun h ↦ ((h2.2 h).2 hxX).elim),
          fun hx ↦ ⟨Or.inl hx, h1.2 hx⟩⟩
      have hdiff : (Is₁ i ∪ Is₂ i) \ X = Is₂ i := by
        ext x; simp only [mem_sdiff, mem_union]
        exact ⟨fun ⟨hx, hxX⟩ ↦ hx.elim (fun h ↦ (hxX (h1.2 h)).elim) id,
          fun hx ↦ ⟨Or.inr hx, (h2.2 hx).2⟩⟩
      rw [hint, hdiff]
      exact ⟨h1.1, h2.1⟩
    · intro i j hij
      exact Disjoint.union_left
        (Disjoint.union_right (hdisj₁ hij)
          (disjoint_sdiff_right.mono (restrict_indep_iff.mp (hI₁ i)).2
            (restrict_indep_iff.mp (hI₂ j)).2))
        (Disjoint.union_right
          (disjoint_sdiff_left.mono (restrict_indep_iff.mp (hI₂ i)).2
            (restrict_indep_iff.mp (hI₁ j)).2)
          (hdisj₂ hij))
    · rw [iUnion_union_distrib, hunion₁, hunion₂, restrict_ground_eq, restrict_ground_eq,
        union_sdiff_cancel hX.subset_ground]

/-- Separator decomposition for `Matroid.packingNumber`: if `X` is a separator of `M`, then
`M.packingNumber = min (M ↾ X).packingNumber (M ↾ (M.E \ X)).packingNumber`. -/
theorem packingNumber_of_isSeparator {X : Set α} (hX : M.IsSeparator X) :
    M.packingNumber = min (M ↾ X).packingNumber (M ↾ (M.E \ X)).packingNumber := by
  refine enat_eq_of_coe_le_iff fun k ↦ ?_
  rw [le_min_iff, coe_le_packingNumber_iff, coe_le_packingNumber_iff, coe_le_packingNumber_iff]
  constructor
  · rintro ⟨Bs, hB, hdisj⟩
    refine ⟨⟨fun i ↦ Bs i ∩ X, fun i ↦ ((isSeparator_isBase_iff hX).mp (hB i)).1,
        fun i j hij ↦ (hdisj hij).mono inter_subset_left inter_subset_left⟩,
      ⟨fun i ↦ Bs i \ X, fun i ↦ ((isSeparator_isBase_iff hX).mp (hB i)).2.1,
        fun i j hij ↦ (hdisj hij).mono sdiff_subset sdiff_subset⟩⟩
  · rintro ⟨⟨Bs₁, hB₁, hdisj₁⟩, ⟨Bs₂, hB₂, hdisj₂⟩⟩
    have h1sub : ∀ i, Bs₁ i ⊆ X := fun i ↦ by simpa [restrict_ground_eq] using (hB₁ i).subset_ground
    have h2sub : ∀ i, Bs₂ i ⊆ M.E \ X := fun i ↦ by
      simpa [restrict_ground_eq] using (hB₂ i).subset_ground
    refine ⟨fun i ↦ Bs₁ i ∪ Bs₂ i, fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · have hint : (Bs₁ i ∪ Bs₂ i) ∩ X = Bs₁ i := by
        ext x; simp only [mem_inter_iff, mem_union]
        exact ⟨fun ⟨hx, hxX⟩ ↦ hx.elim id (fun h ↦ ((h2sub i h).2 hxX).elim),
          fun hx ↦ ⟨Or.inl hx, h1sub i hx⟩⟩
      have hdiff : (Bs₁ i ∪ Bs₂ i) \ X = Bs₂ i := by
        ext x; simp only [mem_sdiff, mem_union]
        exact ⟨fun ⟨hx, hxX⟩ ↦ hx.elim (fun h ↦ (hxX (h1sub i h)).elim) id,
          fun hx ↦ ⟨Or.inr hx, (h2sub i hx).2⟩⟩
      rw [isSeparator_isBase_iff hX, hint, hdiff]
      exact ⟨hB₁ i, hB₂ i,
        union_subset ((h1sub i).trans hX.subset_ground) ((h2sub i).trans sdiff_subset)⟩
    · exact Disjoint.union_left
        (Disjoint.union_right (hdisj₁ hij) (disjoint_sdiff_right.mono (h1sub i) (h2sub j)))
        (Disjoint.union_right (disjoint_sdiff_left.mono (h2sub i) (h1sub j)) (hdisj₂ hij))

end Packing

/-! ### 3. Tutte $k$-Connectivity Bridge and Separation Uncrossing -/

section TutteConnectivity

variable {α β : Type*} {M : Matroid α} {N : Matroid β} {X Y : Set α} {k ℓ : ℕ}

/-- Symmetric self-dual additive rank identity for the Tutte connectivity function on a finite
matroid: `M.tutteConn X + X.ncard = M.rk X + M✶.rk X`. -/
theorem tutteConn_add_ncard_eq_rk_add_dual_rk [M.Finite] (hX : X ⊆ M.E) :
    M.tutteConn X + X.ncard = M.rk X + M✶.rk X := by
  have h1 := M.tutteConn_add_rank X
  have h2 := M.dual_rk_add_rank hX
  omega

/-- Self-dual subtraction formula for `M.tutteConn X` on a finite matroid:
`M.tutteConn X = M.rk X + M✶.rk X - X.ncard`. -/
theorem tutteConn_eq_rk_add_dual_rk_sub_ncard [M.Finite] (hX : X ⊆ M.E) :
    M.tutteConn X = M.rk X + M✶.rk X - X.ncard := by
  have h := M.tutteConn_add_ncard_eq_rk_add_dual_rk hX
  omega

/-- A matroid `M` is *Tutte `k`-connected* if it admits no Tutte `ℓ`-separation for any `1 ≤ ℓ < k`.
-/
def TutteConnected (M : Matroid α) (k : ℕ) : Prop :=
  ∀ ℓ, 1 ≤ ℓ → ℓ < k → ∀ X, ¬ M.IsTutteSeparation ℓ X

/-- Unfolded definition of `Matroid.TutteConnected`. -/
theorem tutteConnected_def (M : Matroid α) (k : ℕ) :
    M.TutteConnected k = ∀ ℓ, 1 ≤ ℓ → ℓ < k → ∀ X, ¬ M.IsTutteSeparation ℓ X := by
  rw [TutteConnected]

/-- Characterization of `Matroid.TutteConnected`. -/
@[grind =] theorem tutteConnected_iff :
    M.TutteConnected k ↔ ∀ ℓ, 1 ≤ ℓ → ℓ < k → ∀ X, ¬ M.IsTutteSeparation ℓ X := by
  rw [TutteConnected]

/-- `M` is Tutte `k`-connected if and only if `(k : ℕ∞) ≤ M.tutteConnectivity`. -/
theorem tutteConnected_iff_le_tutteConnectivity :
    M.TutteConnected k ↔ (k : ℕ∞) ≤ M.tutteConnectivity := by
  rw [tutteConnected_iff, le_tutteConnectivity_iff]
  exact ⟨fun h n X hsep ↦ Nat.cast_le.mpr (not_lt.mp fun hlt ↦ h n hsep.one_le hlt X hsep),
    fun h ℓ _ hlt X hsep ↦ (not_le_of_gt hlt) (Nat.cast_le.mp (h ℓ X hsep))⟩

/-- Tutte `k`-connectedness is downward monotone in `k`. -/
lemma tutteConnected_mono (hℓk : ℓ ≤ k) (h : M.TutteConnected k) : M.TutteConnected ℓ := by
  rw [tutteConnected_iff] at h ⊢
  exact fun m hm1 hmℓ X ↦ h m hm1 (lt_of_lt_of_le hmℓ hℓk) X

/-- Every matroid is trivially Tutte `0`-connected. -/
@[simp] lemma tutteConnected_zero (M : Matroid α) : M.TutteConnected 0 := by
  rw [tutteConnected_iff]
  exact fun _ _ hlt _ _ ↦ absurd hlt (Nat.not_lt_zero _)

/-- Every matroid is trivially Tutte `1`-connected. -/
@[simp] lemma tutteConnected_one (M : Matroid α) : M.TutteConnected 1 := by
  rw [tutteConnected_iff]
  exact fun _ h1 hlt _ _ ↦ by omega

/-- A finite matroid is Tutte `2`-connected if and only if it is connected (`Matroid.Connected`). -/
theorem tutteConnected_two_iff_connected [M.Finite] :
    M.TutteConnected 2 ↔ M.Connected := by
  rw [tutteConnected_iff_le_tutteConnectivity, connected_iff_two_le_tutteConnectivity]
  rfl

/-- A matroid is Tutte `3`-connected if and only if it is `Matroid.ThreeConnected`. -/
theorem tutteConnected_three_iff_threeConnected :
    M.TutteConnected 3 ↔ M.ThreeConnected := by
  rw [tutteConnected_iff_le_tutteConnectivity, threeConnected_iff_three_le_tutteConnectivity]
  rfl

/-- Tutte `k`-connectedness is invariant under Whitney duality on finite matroids. -/
theorem tutteConnected_dual_iff [M.Finite] :
    M✶.TutteConnected k ↔ M.TutteConnected k := by
  rw [tutteConnected_iff_le_tutteConnectivity, tutteConnected_iff_le_tutteConnectivity,
    tutteConnectivity_dual_eq]

/-- Bundled matroid isomorphisms preserve Tutte `k`-connectedness. -/
theorem Iso.tutteConnected_iff (e : M.Iso N) :
    M.TutteConnected k ↔ N.TutteConnected k := by
  rw [tutteConnected_iff_le_tutteConnectivity, tutteConnected_iff_le_tutteConnectivity,
    e.tutteConnectivity_eq]

/-- Propositional matroid isomorphism (`IsIso`) preserves Tutte `k`-connectedness. -/
theorem IsIso.tutteConnected_iff (h : M.IsIso N) :
    M.TutteConnected k ↔ N.TutteConnected k :=
  let ⟨e⟩ := h; e.tutteConnected_iff

/-- **Uncrossing of Tutte $k$-Separations**: if `X` and `Y` are Tutte `k`-separations of a finite
matroid `M` with `k ≤ (X ∩ Y).ncard` and `k ≤ (M.E \ (X ∪ Y)).ncard`, then at least one of `X ∩ Y`
or `X ∪ Y` is also a Tutte `k`-separation of `M`. -/
theorem IsTutteSeparation.inter_or_union [M.Finite]
    (hX : M.IsTutteSeparation k X) (hY : M.IsTutteSeparation k Y)
    (hinter : k ≤ (X ∩ Y).ncard) (hcompl : k ≤ (M.E \ (X ∪ Y)).ncard) :
    M.IsTutteSeparation k (X ∩ Y) ∨ M.IsTutteSeparation k (X ∪ Y) := by
  have hsub := M.tutteConn_inter_add_tutteConn_union_le X Y
  have hXt := hX.tutteConn_le
  have hYt := hY.tutteConn_le
  have hdisj : M.tutteConn (X ∩ Y) ≤ k - 1 ∨ M.tutteConn (X ∪ Y) ≤ k - 1 := by omega
  rcases hdisj with h1 | h2
  · exact Or.inl ⟨hX.one_le, inter_subset_left.trans hX.subset_ground, hinter,
      hX.le_ncard_compl.trans
        (ncard_le_ncard (sdiff_subset_sdiff_right inter_subset_left) M.ground_finite.sdiff), h1⟩
  · exact Or.inr ⟨hX.one_le, union_subset hX.subset_ground hY.subset_ground,
      hX.le_ncard.trans
        (ncard_le_ncard subset_union_left
          (M.ground_finite.subset (union_subset hX.subset_ground hY.subset_ground))), hcompl, h2⟩

/-- Exact Tutte connectivity formula for the canonical uniform matroid `unif r n`. -/
theorem unif_tutteConn_eq (r n : ℕ) (X : Set (Fin n)) :
    (unif r n).tutteConn X = min X.ncard r + min (n - X.ncard) r - min n r := by
  rw [tutteConn_def, unif_ground, unif_rk_eq, unif_rk_eq, unif_rank_eq, ncard_sdiff_univ_fin]

/-- The uniform matroid $U_{2,4}$ (`unif 2 4`) is Tutte `3`-connected. -/
theorem unif_two_four_tutteConnected_three : (unif 2 4).TutteConnected 3 :=
  tutteConnected_three_iff_threeConnected.mpr
    unif_two_four_internallyFourConnected.threeConnected

end TutteConnectivity

end Matroid

/-! ### 4. Nash–Williams Arboricity and Tutte–Nash-Williams Spanning-Tree Packing -/

namespace Graph

variable {α β : Type*} {G : Graph α β}

private lemma cycleMatroid_loopless_of_loopless [G.Loopless] : G.cycleMatroid.Loopless := by
  rw [Matroid.loopless_iff_forall_not_isLoop]
  intro e _ he
  obtain ⟨x, hx⟩ := G.cycleMatroid_isLoop_iff_exists_isLoopAt.mp he
  exact G.not_isLoopAt e x hx

private lemma cycleMatroid_rk_induce_le [Finite V(G)] {U : Set α} (hU : U ⊆ V(G))
    (hUne : U.Nonempty) :
    G.cycleMatroid.rk E(G.induce U) ≤ U.ncard - 1 := by
  have hleG : G.induce U ≤ G := G.induce_le hU
  have hEsub : E(G.induce U) ⊆ E(G) := hleG.edgeSet_mono
  obtain ⟨B, hB⟩ := G.cycleMatroid.exists_isBasis (X := E(G.induce U))
    (by rw [G.cycleMatroid_ground]; exact hEsub)
  have hBindForest : ((G.induce U).restrict B).IsForest :=
    ((G.cycleMatroid_indep_iff.mp hB.indep).2).anti (restrict_mono_left hleG B)
  have hBindIndep : (G.induce U).cycleMatroid.Indep B :=
    (G.induce U).cycleMatroid_indep_iff.mpr ⟨hB.subset, hBindForest⟩
  have hVU : V(G.induce U) = U := vertexSet_induce G U
  have _ : Finite V(G.induce U) := by
    rw [hVU]
    exact ((Set.toFinite V(G)).subset hU).to_subtype
  have hcomp_pos : 1 ≤ (G.induce U).componentCount := by
    have hne : (G.induce U).componentCount ≠ 0 :=
      componentCount_eq_zero_iff.not.mpr (by rw [hVU]; exact hUne.ne_empty)
    omega
  rw [hB.rk_eq_ncard]
  calc B.ncard = (G.induce U).cycleMatroid.rk B := hBindIndep.rk_eq_ncard.symm
    _ ≤ (G.induce U).cycleMatroid.rank := (G.induce U).cycleMatroid.rk_le_rank B
    _ = V(G.induce U).ncard - (G.induce U).componentCount := (G.induce U).cycleMatroid_rank_eq
    _ = U.ncard - (G.induce U).componentCount := by rw [hVU]
    _ ≤ U.ncard - 1 := Nat.sub_le_sub_left hcomp_pos _

private lemma ncard_edgeSet_induce_eq_zero_of_ncard_le_one [G.Loopless] {U : Set α}
    (hUfin : U.Finite) (hU : U.ncard ≤ 1) : E(G.induce U).ncard = 0 := by
  have hemp : E(G.induce U) = ∅ := by
    ext e
    simp only [edgeSet_induce, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
    intro x y hlink hx hy
    have hxy : x = y := (ncard_le_one_iff hUfin).mp hU hx hy
    subst hxy
    exact G.not_isLoopAt e x hlink
  rw [hemp, ncard_empty]

/-- **Nash–Williams Forest-Partition Criterion**: the edge set of a finite loopless multigraph `G`
can be partitioned into `k` pairwise edge-disjoint forests if and only if every vertex subset
`U ⊆ V(G)` with `2 ≤ U.ncard` satisfies `E(G.induce U).ncard ≤ k * (U.ncard - 1)`. -/
theorem exists_forest_partition_iff (G : Graph α β)
    [Finite V(G)] [Finite E(G)] [G.Loopless] (k : ℕ) :
    (∃ Fs : Fin k → Set β,
        (∀ i, Fs i ⊆ E(G) ∧ (G.restrict (Fs i)).IsForest) ∧
        Pairwise (Disjoint on Fs) ∧ ⋃ i, Fs i = E(G)) ↔
      ∀ U ⊆ V(G), 2 ≤ U.ncard → E(G.induce U).ncard ≤ k * (U.ncard - 1) := by
  have hcov_iff :
      (∃ Fs : Fin k → Set β,
          (∀ i, Fs i ⊆ E(G) ∧ (G.restrict (Fs i)).IsForest) ∧
          Pairwise (Disjoint on Fs) ∧ ⋃ i, Fs i = E(G)) ↔
        ∀ X ⊆ E(G), X.ncard ≤ k * G.cycleMatroid.rk X := by
    have h3 := (G.cycleMatroid.coveringNumber_le_coe_iff k).symm.trans
      (G.cycleMatroid.coveringNumber_le_iff_forall_ncard_le k)
    simpa [G.cycleMatroid_ground, G.cycleMatroid_indep_iff] using h3
  rw [hcov_iff]
  constructor
  · intro h U hU h2
    have hUne : U.Nonempty := (ncard_pos ((Set.toFinite V(G)).subset hU)).mp (by omega)
    exact (h E(G.induce U) (G.induce_le hU).edgeSet_mono).trans
      (Nat.mul_le_mul_left k (G.cycleMatroid_rk_induce_le hU hUne))
  · intro hind X hXE
    classical
    let H : Graph α β := G.restrict X
    have hVH : V(H) = V(G) := vertexSet_restrict G X
    have hEH : E(H) = X := by rw [edgeSet_restrict, inter_eq_right.mpr hXE]
    have _ : Finite V(H) := by rw [hVH]; infer_instance
    have hVfin : V(G).Finite := Set.toFinite V(G)
    have hEfin : E(G).Finite := Set.toFinite E(G)
    let P : Set (Set α) := H.componentPartition
    have hP : H.IsVertexPartition P := H.isVertexPartition_componentPartition
    have hPfin : P.Finite := hP.finite
    let s : Finset (Set α) := hPfin.toFinset
    have hXsub : X ⊆ ⋃ S ∈ s, E(G.induce S) := by
      intro e heX
      obtain ⟨x, y, hlinkH⟩ := exists_isLink_of_mem_edgeSet (hEH ▸ heX)
      have hlinkG : G.IsLink e x y := ((G.restrict_isLink X e x y).mp hlinkH).2
      let C : H.ConnectedComponent := H.connectedComponentOf x hlinkH.left_mem
      have hxC : x ∈ V(C.1) := mem_vertexSet_connectedComponentOf_self hlinkH.left_mem
      have hyC : y ∈ V(C.1) :=
        (mem_vertexSet_connectedComponentOf_iff hlinkH.left_mem).mpr hlinkH.reachable
      have hCS : V(C.1) ∈ s := hPfin.mem_toFinset.mpr (H.mem_componentPartition_iff.mpr ⟨C, rfl⟩)
      exact mem_biUnion hCS (by rw [edgeSet_induce]; exact ⟨x, y, hlinkG, hxC, hyC⟩)
    have hncard_le : X.ncard ≤ ∑ S ∈ s, E(G.induce S).ncard := by
      have hfin_u : (⋃ S ∈ s, E(G.induce S)).Finite :=
        s.finite_toSet.biUnion fun S hS ↦
          hEfin.subset ((G.induce_le ((hP.subset_vertexSet (hPfin.mem_toFinset.mp hS)).trans
            hVH.subset)).edgeSet_mono)
      exact (ncard_le_ncard hXsub hfin_u).trans (finset_ncard_biUnion_le s fun S ↦ E(G.induce S))
    have hcomp_bound : ∀ S ∈ s, E(G.induce S).ncard ≤ k * (S.ncard - 1) := by
      intro S hS
      have hSV : S ⊆ V(G) := (hP.subset_vertexSet (hPfin.mem_toFinset.mp hS)).trans hVH.subset
      rcases le_or_gt 2 S.ncard with h2 | hlt
      · exact hind S hSV h2
      · rw [G.ncard_edgeSet_induce_eq_zero_of_ncard_le_one (hVfin.subset hSV) (by omega)]
        exact Nat.zero_le _
    have hsum_V : ∑ S ∈ s, S.ncard = V(G).ncard := by
      have hunionV : (⋃ S ∈ s, S) = V(G) := by
        rw [← hVH, ← hP.sUnion_eq, sUnion_eq_biUnion]
        ext x; simp [s, hPfin.mem_toFinset]
      have hfinS : ∀ S ∈ s, S.Finite := fun S hS ↦
        hVfin.subset ((hP.subset_vertexSet (hPfin.mem_toFinset.mp hS)).trans hVH.subset)
      have hdisjS : (s : Set (Set α)).PairwiseDisjoint id := by
        have hcoe : (s : Set (Set α)) = P := hPfin.coe_toFinset
        rw [hcoe]
        exact hP.pairwiseDisjoint
      rw [← hunionV, finset_ncard_biUnion_eq s hfinS hdisjS]
    have hsum_sub : ∑ S ∈ s, (S.ncard - 1) = G.cycleMatroid.rk X := by
      rw [G.cycleMatroid_rk_eq X]
      have hpos : ∀ S ∈ s, 1 ≤ S.ncard := fun S hS ↦
        Nat.one_le_iff_ne_zero.mpr
          ((ncard_pos (hVfin.subset ((hP.subset_vertexSet
            (hPfin.mem_toFinset.mp hS)).trans hVH.subset))).mpr
            (hP.nonempty_of_mem (hPfin.mem_toFinset.mp hS))).ne'
      have hadd : (∑ S ∈ s, (S.ncard - 1)) + s.card = ∑ S ∈ s, S.ncard := by
        have h1 : s.card = ∑ _ ∈ s, 1 := by simp
        rw [h1, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun S hS ↦ Nat.sub_add_cancel (hpos S hS)
      have hcard_eq : s.card = (G.restrict X).componentCount := by
        rw [← H.ncard_componentPartition, ← ncard_coe_finset s, hPfin.coe_toFinset]
      rw [hsum_V, hcard_eq] at hadd
      omega
    calc X.ncard ≤ ∑ S ∈ s, E(G.induce S).ncard := hncard_le
      _ ≤ ∑ S ∈ s, k * (S.ncard - 1) := Finset.sum_le_sum hcomp_bound
      _ = k * ∑ S ∈ s, (S.ncard - 1) := (Finset.mul_sum _ _ _).symm
      _ = k * G.cycleMatroid.rk X := by rw [hsum_sub]

/-- **Nash–Williams Arboricity Min-Max Theorem**: for a finite loopless multigraph `G`, the
minimum number of pairwise edge-disjoint forests partitioning `E(G)` equals the maximum of
`⌈|E(G[U])| / (|U| - 1)⌉` over all vertex subsets `U ⊆ V(G)` of cardinality at least `2`. -/
theorem nashWilliams_arboricity_minMax (G : Graph α β)
    [Finite V(G)] [Finite E(G)] [G.Loopless] :
    sInf {k : ℕ | ∃ Fs : Fin k → Set β,
        (∀ i, Fs i ⊆ E(G) ∧ (G.restrict (Fs i)).IsForest) ∧
        Pairwise (Disjoint on Fs) ∧ ⋃ i, Fs i = E(G)} =
      sSup ((fun U : Set α ↦
          Nat.ceil ((E(G.induce U).ncard : ℝ) / ((U.ncard - 1 : ℕ) : ℝ))) ''
        {U : Set α | U ⊆ V(G) ∧ 2 ≤ U.ncard}) := by
  set S : Set ℕ := {k : ℕ | ∃ Fs : Fin k → Set β,
      (∀ i, Fs i ⊆ E(G) ∧ (G.restrict (Fs i)).IsForest) ∧
      Pairwise (Disjoint on Fs) ∧ ⋃ i, Fs i = E(G)}
  set f : Set α → ℕ := fun U ↦ Nat.ceil ((E(G.induce U).ncard : ℝ) / ((U.ncard - 1 : ℕ) : ℝ))
  set T : Set ℕ := f '' {U : Set α | U ⊆ V(G) ∧ 2 ≤ U.ncard}
  have hmemS : ∀ k : ℕ, k ∈ S ↔ ∀ U ⊆ V(G), 2 ≤ U.ncard → f U ≤ k := fun k ↦ by
    change (∃ Fs : Fin k → Set β, _) ↔ _
    rw [G.exists_forest_partition_iff k]
    exact ⟨fun h U hU h2 ↦ (nat_ceil_div_le_iff (by omega)).mpr (h U hU h2),
      fun h U hU h2 ↦ (nat_ceil_div_le_iff (by omega)).mp (h U hU h2)⟩
  rcases lt_or_ge V(G).ncard 2 with hlt | h2
  · have h0 : 0 ∈ S := (hmemS 0).mpr fun U hU hU2 ↦ by
      have := ncard_le_ncard hU (Set.toFinite V(G))
      omega
    have hTempty : T = ∅ := by
      ext y
      simp only [T, mem_image, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
      intro U hU _
      have := ncard_le_ncard hU.1 (Set.toFinite V(G))
      omega
    rw [hTempty, csSup_empty]
    exact le_antisymm (Nat.sInf_le h0) (Nat.zero_le _)
  · have hsub : {U : Set α | U ⊆ V(G) ∧ 2 ≤ U.ncard} ⊆ {b | b ⊆ V(G)} := fun _ hU ↦ hU.1
    have hTfin : T.Finite := ((Set.toFinite V(G)).finite_subsets.subset hsub).image f
    have hTne : T.Nonempty := ⟨f V(G), V(G), ⟨Subset.rfl, h2⟩, rfl⟩
    have _ : G.cycleMatroid.Loopless := G.cycleMatroid_loopless_of_loopless
    have hSne : S.Nonempty := by
      obtain ⟨k, hk⟩ :=
        ENat.ne_top_iff_exists.mp G.cycleMatroid.coveringNumber_lt_top_of_loopless.ne
      have hcov := (G.cycleMatroid.coveringNumber_le_coe_iff k).mp hk.symm.le
      exact ⟨k, by simpa [S, G.cycleMatroid_ground, G.cycleMatroid_indep_iff] using hcov⟩
    refine le_antisymm ?_ ?_
    · refine Nat.sInf_le ((hmemS _).mpr fun U hU hU2 ↦ ?_)
      exact le_csSup hTfin.bddAbove ⟨U, ⟨hU, hU2⟩, rfl⟩
    · refine csSup_le hTne ?_
      rintro _ ⟨U, ⟨hU, hU2⟩, rfl⟩
      exact (hmemS (sInf S)).mp (Nat.sInf_mem hSne) U hU hU2

/-- **Tutte–Nash-Williams Spanning-Tree Packing Min-Max Theorem**: for a finite multigraph `G`
with at least `2` vertices, the maximum number of pairwise edge-disjoint spanning trees of `G`
equals the minimum of `⌊|E_G(P)| / (|P| - 1)⌋` over all vertex partitions `P` of `G` with at least
`2` parts (with both sides equal to `0` when `G` is disconnected). -/
theorem tutte_nashWilliams_tree_packing_minMax (G : Graph α β)
    [Finite V(G)] [Finite E(G)] (hV : 2 ≤ V(G).ncard) :
    sSup {k : ℕ | ∃ Ts : Fin k → Set β,
        (∀ i, Ts i ⊆ E(G) ∧ (G.restrict (Ts i)).IsSpanningTree G) ∧
        Pairwise (Disjoint on Ts)} =
      sInf ((fun P : Set (Set α) ↦ (G.crossPartitionEdgeSet P).ncard / (P.ncard - 1)) ''
        {P : Set (Set α) | G.IsVertexPartition P ∧ 2 ≤ P.ncard}) := by
  set S : Set ℕ := {k : ℕ | ∃ Ts : Fin k → Set β,
      (∀ i, Ts i ⊆ E(G) ∧ (G.restrict (Ts i)).IsSpanningTree G) ∧
      Pairwise (Disjoint on Ts)}
  set f : Set (Set α) → ℕ := fun P ↦ (G.crossPartitionEdgeSet P).ncard / (P.ncard - 1)
  set T : Set ℕ := f '' {P : Set (Set α) | G.IsVertexPartition P ∧ 2 ≤ P.ncard}
  have hVne : V(G).Nonempty := (ncard_pos (Set.toFinite V(G))).mp (by omega)
  have hmemS : ∀ k : ℕ, k ∈ S ↔ ∀ P, G.IsVertexPartition P → 2 ≤ P.ncard → k ≤ f P := fun k ↦ by
    change (∃ Ts : Fin k → Set β, _) ↔ _
    rw [G.exists_pairwiseDisjoint_isSpanningTree_iff hVne k]
    exact ⟨fun h P hP h2 ↦ (Nat.le_div_iff_mul_le (by omega)).mpr (h P hP),
      fun h P hP ↦ by
        rcases le_or_gt 2 P.ncard with h2 | hlt
        · exact (Nat.le_div_iff_mul_le (by omega)).mp (h P hP h2)
        · simp [show P.ncard - 1 = 0 by omega]⟩
  let P0 : Set (Set α) := singleton '' V(G)
  have hP0 : G.IsVertexPartition P0 := G.isVertexPartition_singletons
  have hP0_two : 2 ≤ P0.ncard := by
    rwa [ncard_image_of_injective V(G) singleton_injective]
  have hTne : T.Nonempty := ⟨f P0, P0, ⟨hP0, hP0_two⟩, rfl⟩
  have hSne : S.Nonempty := ⟨0, (hmemS 0).mpr fun _ _ _ ↦ Nat.zero_le _⟩
  have hSbdd : BddAbove S := ⟨f P0, fun k hk ↦ (hmemS k).mp hk P0 hP0 hP0_two⟩
  refine le_antisymm ?_ ?_
  · refine csSup_le hSne fun k hk ↦ le_csInf hTne ?_
    rintro _ ⟨P, ⟨hP, h2⟩, rfl⟩
    exact (hmemS k).mp hk P hP h2
  · refine le_csSup hSbdd ((hmemS _).mpr fun P hP h2 ↦ ?_)
    exact Nat.sInf_le ⟨P, ⟨hP, h2⟩, rfl⟩

end Graph

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

namespace Matroid

/-- Concrete sharpness witness for Edmonds' covering and base-packing theorems on $U_{2,5}$
(`unif 2 5`): the covering number is `⌈5 / 2⌉ = 3`, the base-packing number is `⌊5 / 2⌋ = 2`,
strictly separating covering and packing on a finite loopless matroid. -/
theorem exists_covering_packing_unif_two_five :
    ∃ (M : Matroid (Fin 5)) (_ : M.Finite) (_ : M.Loopless),
      0 < M.rank ∧
      M.coveringNumber = 3 ∧
      M.packingNumber = 2 ∧
      sInf {k : ℕ | ∃ Is : Fin k → Set (Fin 5), (∀ i, M.Indep (Is i)) ∧
          Pairwise (Disjoint on Is) ∧ ⋃ i, Is i = M.E} = 3 ∧
      sSup ((fun X : Set (Fin 5) ↦ Nat.ceil ((X.ncard : ℝ) / (M.rk X : ℝ))) ''
        {X : Set (Fin 5) | X ⊆ M.E ∧ X.Nonempty}) = 3 ∧
      sSup {k : ℕ | ∃ Bs : Fin k → Set (Fin 5), (∀ i, M.IsBase (Bs i)) ∧
          Pairwise (Disjoint on Bs)} = 2 ∧
      sInf ((fun X : Set (Fin 5) ↦ (M.E \ X).ncard / (M.rank - M.rk X)) ''
        {X : Set (Fin 5) | X ⊆ M.E ∧ M.rk X < M.rank}) = 2 := by
  let M : Matroid (Fin 5) := unif 2 5
  have hL : M.Loopless := by
    rw [loopless_iff_forall_not_isLoop]
    exact fun e _ he ↦ he.dep.not_indep (by simp [M, unif_indep_iff])
  have hr : 0 < M.rank := by simp [M]
  have hcov3 : M.coveringNumber = ((3 : ℕ) : ℕ∞) := by
    have hle : M.coveringNumber ≤ ((3 : ℕ) : ℕ∞) :=
      (coveringNumber_le_iff_forall_ncard_le M 3).mpr fun X _ ↦ by
        have hXle : X.ncard ≤ 5 :=
          (ncard_le_ncard (subset_univ X) finite_univ).trans_eq (by simp)
        rw [show M.rk X = min X.ncard 2 from unif_rk_eq 2 5 X]
        omega
    have hnot2 : ¬ M.coveringNumber ≤ ((2 : ℕ) : ℕ∞) := by
      rw [coveringNumber_le_iff_forall_ncard_le]
      intro h
      have hU := h univ (by simp [M])
      have hcard : (univ : Set (Fin 5)).ncard = 5 := by simp
      have hrk : M.rk univ = 2 := by simp [M, unif_rk_eq]
      omega
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp M.coveringNumber_lt_top_of_loopless.ne
    rw [← hn] at hle hnot2 ⊢
    have hn3 : n ≤ 3 := Nat.cast_le.mp hle
    have hn2 : ¬ n ≤ 2 := fun h ↦ hnot2 (Nat.cast_le.mpr h)
    exact congrArg ((↑) : ℕ → ℕ∞) (by omega)
  have hpack2 : M.packingNumber = ((2 : ℕ) : ℕ∞) := by
    have hge : ((2 : ℕ) : ℕ∞) ≤ M.packingNumber :=
      (coe_le_packingNumber_iff_forall_mul_le M 2).mpr fun X _ ↦ by
        have hcompl : (M.E \ X).ncard = 5 - X.ncard := ncard_sdiff_univ_fin X
        have hrk : M.rk X = min X.ncard 2 := unif_rk_eq 2 5 X
        have hrank : M.rank = 2 := by simp [M]
        omega
    have hnot3 : ¬ ((3 : ℕ) : ℕ∞) ≤ M.packingNumber := by
      rw [coe_le_packingNumber_iff_forall_mul_le]
      intro h
      have h0 := h ∅ (empty_subset _)
      have hcard : (M.E \ ∅).ncard = 5 := by simp [M]
      have hrank : M.rank = 2 := by simp [M]
      rw [rk_empty] at h0
      omega
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (M.packingNumber_lt_top_of_rank_pos hr).ne
    rw [← hn] at hge hnot3 ⊢
    have hn2 : 2 ≤ n := Nat.cast_le.mp hge
    have hn3 : ¬ 3 ≤ n := fun h ↦ hnot3 (Nat.cast_le.mpr h)
    exact congrArg ((↑) : ℕ → ℕ∞) (by omega)
  have hsup3 :
      sSup ((fun X : Set (Fin 5) ↦ Nat.ceil ((X.ncard : ℝ) / (M.rk X : ℝ))) ''
        {X : Set (Fin 5) | X ⊆ M.E ∧ X.Nonempty}) = 3 := by
    have h := M.coveringNumber_eq_edmonds_sup
    rw [hcov3] at h
    exact Nat.cast_inj.mp h.symm
  have hinf2 :
      sInf ((fun X : Set (Fin 5) ↦ (M.E \ X).ncard / (M.rank - M.rk X)) ''
        {X : Set (Fin 5) | X ⊆ M.E ∧ M.rk X < M.rank}) = 2 := by
    have h := M.packingNumber_eq_edmonds_inf hr
    rw [hpack2] at h
    exact Nat.cast_inj.mp h.symm
  exact ⟨M, inferInstance, hL, hr, hcov3, hpack2,
    M.edmonds_covering_minMax.trans hsup3, hsup3,
    (M.edmonds_packing_minMax hr).trans hinf2, hinf2⟩

/-- Strict Tutte $k$-connectivity separation hierarchy: there exist finite matroids witnessing
`¬ TutteConnected 2`, `TutteConnected 2 ∧ ¬ TutteConnected 3`, and
`TutteConnected 3 ∧ ¬ TutteConnected 4`. -/
theorem exists_tutteConnected_hierarchy :
    (∃ (M₁ : Matroid (Fin 2)), M₁.Finite ∧ M₁.TutteConnected 1 ∧ ¬ M₁.TutteConnected 2) ∧
    (∃ (M₂ : Matroid (Fin 4)), M₂.Finite ∧ M₂.TutteConnected 2 ∧ ¬ M₂.TutteConnected 3) ∧
    (∃ (M₃ : Matroid (Fin 6)), M₃.Finite ∧ M₃.TutteConnected 3 ∧ ¬ M₃.TutteConnected 4) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨unif 2 2, inferInstance, tutteConnected_one _, fun h2 ↦ ?_⟩
    refine h2 1 le_rfl (by omega) ({0} : Set (Fin 2)) ⟨le_rfl, subset_univ _, by simp, ?_, ?_⟩
    · change 1 ≤ (univ \ {0} : Set (Fin 2)).ncard
      rw [ncard_sdiff_univ_fin, ncard_singleton]
    · rw [unif_tutteConn_eq, ncard_singleton]
      decide
  · obtain ⟨M₂, hfin, _, _, _, htc, _⟩ :=
      exists_four_elem_tutteConnectivity_ne_min_verticalConn_cyclicConn
    refine ⟨M₂, hfin, ?_, ?_⟩
    · rw [tutteConnected_iff_le_tutteConnectivity, htc]
      exact le_rfl
    · rw [tutteConnected_iff_le_tutteConnectivity, htc]
      intro hle
      have hle' : ((3 : ℕ) : ℕ∞) ≤ ((2 : ℕ) : ℕ∞) := hle
      exact absurd (Nat.cast_le.mp hle') (by omega)
  · refine ⟨unif 2 6, inferInstance, ?_, ?_⟩
    · intro ℓ h1 hlt X hsep
      have htc := hsep.tutteConn_le
      rw [unif_tutteConn_eq] at htc
      have hXle := hsep.le_ncard
      have hCle : ℓ ≤ 6 - X.ncard := by
        simpa [unif_ground, ncard_sdiff_univ_fin] using hsep.le_ncard_compl
      omega
    · intro h4
      let X : Set (Fin 6) := {0, 1, 2}
      have hXcard : X.ncard = 3 := by
        have : X = (({0, 1, 2} : Finset (Fin 6)) : Set (Fin 6)) := by simp [X]
        rw [this, ncard_coe_finset]
        decide
      have hCcard : ((unif 2 6).E \ X).ncard = 3 := by
        change (univ \ X).ncard = 3
        rw [ncard_sdiff_univ_fin, hXcard]
      refine h4 3 (by omega) (by omega) X ⟨by omega, subset_univ _, by omega, by omega, ?_⟩
      rw [unif_tutteConn_eq, hXcard]
      decide

end Matroid

namespace Graph

/-- Concrete multigraph witness on the `2`-edge banana graph showing both the Nash–Williams
arboricity min-max value and the Tutte–Nash-Williams spanning-tree packing min-max value equal `2`.
-/
theorem exists_banana_arboricity_tree_packing_two :
    ∃ (G : Graph Bool (Fin 2)) (_ : Finite V(G)) (_ : Finite E(G)) (_ : G.Loopless),
      2 ≤ V(G).ncard ∧
      sInf {k : ℕ | ∃ Fs : Fin k → Set (Fin 2),
          (∀ i, Fs i ⊆ E(G) ∧ (G.restrict (Fs i)).IsForest) ∧
          Pairwise (Disjoint on Fs) ∧ ⋃ i, Fs i = E(G)} = 2 ∧
      sSup ((fun U : Set Bool ↦
          Nat.ceil ((E(G.induce U).ncard : ℝ) / ((U.ncard - 1 : ℕ) : ℝ))) ''
        {U : Set Bool | U ⊆ V(G) ∧ 2 ≤ U.ncard}) = 2 ∧
      sSup {k : ℕ | ∃ Ts : Fin k → Set (Fin 2),
          (∀ i, Ts i ⊆ E(G) ∧ (G.restrict (Ts i)).IsSpanningTree G) ∧
          Pairwise (Disjoint on Ts)} = 2 ∧
      sInf ((fun P : Set (Set Bool) ↦ (G.crossPartitionEdgeSet P).ncard / (P.ncard - 1)) ''
        {P : Set (Set Bool) | G.IsVertexPartition P ∧ 2 ≤ P.ncard}) = 2 := by
  let G : Graph Bool (Fin 2) := Graph.banana false true (univ : Set (Fin 2))
  have hVG : V(G) = univ := by ext x; cases x <;> simp [G]
  have hEG : E(G) = univ := by simp [G]
  have hVcard : V(G).ncard = 2 := by rw [hVG]; simp
  have hEcard : E(G).ncard = 2 := by rw [hEG]; simp
  have hL : G.Loopless :=
    ⟨fun e x h ↦ Bool.false_ne_true (banana_isLoopAt.mp h).2.2⟩
  have hArbRhs :
      sSup ((fun U : Set Bool ↦
          Nat.ceil ((E(G.induce U).ncard : ℝ) / ((U.ncard - 1 : ℕ) : ℝ))) ''
        {U : Set Bool | U ⊆ V(G) ∧ 2 ≤ U.ncard}) = 2 := by
    have hset :
        ((fun U : Set Bool ↦
            Nat.ceil ((E(G.induce U).ncard : ℝ) / ((U.ncard - 1 : ℕ) : ℝ))) ''
          {U : Set Bool | U ⊆ V(G) ∧ 2 ≤ U.ncard}) = {2} := by
      ext y
      simp only [mem_image, mem_ofPred_eq, mem_singleton_iff]
      constructor
      · rintro ⟨U, ⟨hUV, hU2⟩, rfl⟩
        have hUeq : U = V(G) := eq_of_subset_of_ncard_le hUV (by omega) (Set.toFinite V(G))
        subst hUeq
        rw [G.induce_vertexSet, hEcard, hVcard]
        norm_num
      · rintro rfl
        refine ⟨V(G), ⟨Subset.rfl, by omega⟩, ?_⟩
        rw [G.induce_vertexSet, hEcard, hVcard]
        norm_num
    rw [hset, csSup_singleton]
  have hPackRhs :
      sInf ((fun P : Set (Set Bool) ↦ (G.crossPartitionEdgeSet P).ncard / (P.ncard - 1)) ''
        {P : Set (Set Bool) | G.IsVertexPartition P ∧ 2 ≤ P.ncard}) = 2 := by
    have hset :
        ((fun P : Set (Set Bool) ↦ (G.crossPartitionEdgeSet P).ncard / (P.ncard - 1)) ''
          {P : Set (Set Bool) | G.IsVertexPartition P ∧ 2 ≤ P.ncard}) = {2} := by
      ext y
      simp only [mem_image, mem_ofPred_eq, mem_singleton_iff]
      constructor
      · rintro ⟨P, ⟨hP, hP2⟩, rfl⟩
        have hPcard : P.ncard = 2 := le_antisymm (hP.ncard_le_ncard_vertexSet.trans_eq hVcard) hP2
        have hcross : G.crossPartitionEdgeSet P = E(G) := by
          refine Subset.antisymm (G.crossPartitionEdgeSet_subset_edgeSet P) fun e _ ↦ ?_
          have hlink : G.IsLink e false true := by simp [G]
          rw [G.mem_crossPartitionEdgeSet_iff_of_isLink hlink]
          intro S hSP ⟨hf, ht⟩
          have hSV : S = V(G) := by ext x; cases x <;> simp [hVG, hf, ht]
          have hPeq : P = {S} := by
            ext T
            simp only [mem_singleton_iff]
            refine ⟨fun hTP ↦ by_contra fun hne ↦ ?_, fun h ↦ h ▸ hSP⟩
            obtain ⟨z, hz⟩ := hP.nonempty_of_mem hTP
            have hzS : z ∈ S := by rw [hSV, hVG]; trivial
            exact disjoint_left.mp (hP.pairwiseDisjoint hTP hSP hne) hz hzS
          rw [hPeq, ncard_singleton] at hPcard
          omega
        rw [hcross, hEcard, hPcard]
      · rintro rfl
        let P0 : Set (Set Bool) := singleton '' V(G)
        have hP0 : G.IsVertexPartition P0 := G.isVertexPartition_singletons
        have hP0card : P0.ncard = 2 := by
          rw [ncard_image_of_injective V(G) singleton_injective, hVcard]
        have hcross0 : G.crossPartitionEdgeSet P0 = E(G) := by
          refine Subset.antisymm (G.crossPartitionEdgeSet_subset_edgeSet P0) fun e _ ↦ ?_
          have hlink : G.IsLink e false true := by simp [G]
          rw [G.mem_crossPartitionEdgeSet_iff_of_isLink hlink]
          rintro _ ⟨x, _, rfl⟩ ⟨hf, ht⟩
          exact Bool.false_ne_true (hf.trans ht.symm)
        refine ⟨P0, ⟨hP0, by omega⟩, ?_⟩
        rw [hcross0, hEcard, hP0card]
    rw [hset, csInf_singleton]
  exact ⟨G, inferInstance, inferInstance, hL, by omega,
    G.nashWilliams_arboricity_minMax.trans hArbRhs, hArbRhs,
    (G.tutte_nashWilliams_tree_packing_minMax (by omega)).trans hPackRhs, hPackRhs⟩

end Graph
