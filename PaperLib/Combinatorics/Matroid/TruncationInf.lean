module

public import PaperLib.Combinatorics.Matroid.Finitarization

/-!
# Infinite Matroid Truncation

This module develops the Aigner–Horev–Carmesin–Fröhlich truncation `M.truncationInf k` ($M[k]$)
for an arbitrary (possibly infinite) matroid `M : Matroid α` and parameter `k : ℕ`. Unlike the
rank-bounded `Matroid.truncation` (`PaperLib.Combinatorics.Matroid.Truncation`), whose
independent sets have cardinality at most `s`, `M.truncationInf k` agrees with `M` on all finite
sets and declares an infinite set `I` to be independent if and only if `I ∪ K` is `M`-independent
for some disjoint `k`-element set `K`.

## Main declarations

- Truncation constructor and API: `Matroid.truncationInf`, `Matroid.truncationInf_def`,
  `Matroid.truncationInf_ground`, `Matroid.truncationInf_indep_iff`,
  `Matroid.truncationInf_indep_iff_of_finite`, `Matroid.Indep.of_truncationInf`,
  `Matroid.truncationInf_indep_iff_of_isBase`.
- Base and finitarization properties: `Matroid.truncationInf_zero`,
  `Matroid.truncationInf_eq_self`, `Matroid.instRankInfiniteTruncationInf`,
  `Matroid.truncationInf_isBase_iff`, `Matroid.IsBase.encard_sdiff_eq_of_truncationInf_isBase`,
  `Matroid.truncationInf_finitarization`, `Matroid.truncationInf_truncationInf`,
  `Matroid.truncationInf_mapEquiv`.
-/

public section

open Set

namespace Matroid

section TruncationInf

variable {α β : Type*} {M : Matroid α} {I J B X : Set α} {k k₁ k₂ : ℕ}

private def TruncationInfPred (M : Matroid α) (k : ℕ) (I : Set α) : Prop :=
  (I.Finite ∧ M.Indep I) ∨
    (I.Infinite ∧ ∃ K, Disjoint I K ∧ K.encard = k ∧ M.Indep (I ∪ K))

private lemma truncationInfPred_indep_of {I : Set α} (hI : TruncationInfPred M k I) :
    M.Indep I := by
  rcases hI with ⟨_, hIM⟩ | ⟨_, _, _, _, hIKM⟩
  · exact hIM
  · exact hIKM.subset subset_union_left

private lemma truncationInfPred_empty (M : Matroid α) (k : ℕ) : TruncationInfPred M k ∅ :=
  Or.inl ⟨finite_empty, M.empty_indep⟩

private lemma truncationInfPred_subset {I J : Set α} (hJ : TruncationInfPred M k J)
    (hIJ : I ⊆ J) : TruncationInfPred M k I := by
  by_cases hIfin : I.Finite
  · exact Or.inl ⟨hIfin, (truncationInfPred_indep_of hJ).subset hIJ⟩
  · rcases hJ with ⟨hJfin, _⟩ | ⟨_, K, hJK, hKcard, hJKM⟩
    · exact absurd (hJfin.subset hIJ) hIfin
    · exact Or.inr ⟨hIfin, K, hJK.mono_left hIJ, hKcard,
        hJKM.subset (union_subset_union_left K hIJ)⟩

private lemma sdiff_eq_sdiff_union_sdiff {I B X : Set α} (hIB : I ⊆ B) (hBX : B ⊆ X) :
    X \ I = (X \ B) ∪ (B \ I) := by
  ext x
  simp only [mem_sdiff, mem_union]
  exact ⟨fun ⟨hxX, hxI⟩ ↦ by
      by_cases hxB : x ∈ B
      · exact Or.inr ⟨hxB, hxI⟩
      · exact Or.inl ⟨hxX, hxB⟩,
    fun h ↦ h.elim (fun ⟨hxX, hxB⟩ ↦ ⟨hxX, fun hxI ↦ hxB (hIB hxI)⟩)
      (fun ⟨hxB, hxI⟩ ↦ ⟨hBX hxB, hxI⟩)⟩

private lemma exists_disjoint_encard_indep_union_iff (hB : M.IsBase B)
    (hIB : I ⊆ B) (k : ℕ) :
    (∃ K, Disjoint I K ∧ K.encard = (k : ℕ∞) ∧ M.Indep (I ∪ K)) ↔
      (k : ℕ∞) ≤ (B \ I).encard := by
  constructor
  · rintro ⟨K, hIK, hKcard, hIKM⟩
    obtain ⟨B', hB', hIKB'⟩ := hIKM.exists_isBase_superset
    have heq := hB'.encard_sdiff_eq_of_subset hB (subset_union_left.trans hIKB') hIB
    rw [← heq, ← hKcard]
    exact encard_mono (subset_sdiff.mpr ⟨subset_union_right.trans hIKB', hIK.symm⟩)
  · intro hk
    obtain ⟨K, hKB, hKcard⟩ := exists_subset_encard_eq hk
    exact ⟨K, disjoint_sdiff_right.mono_right hKB, hKcard,
      hB.indep.subset (union_subset hIB (hKB.trans sdiff_subset))⟩

private lemma isBasis_contract_isBase_sdiff {B_X X B : Set α} (hBX : M.IsBasis B_X X)
    (hB : M.IsBase B) (hsub : B_X ⊆ B) : (M ／ X).IsBase (B \ B_X) := by
  rw [hBX.contract_eq_contract_delete, delete_isBase_iff]
  have hbase : (M ／ B_X).IsBase (B \ B_X) := by
    rw [hBX.indep.contract_isBase_iff]
    exact ⟨by rwa [sdiff_union_of_subset hsub], disjoint_sdiff_left⟩
  have hsubE : B \ B_X ⊆ (M ／ B_X).E \ (X \ B_X) := by
    refine subset_sdiff.mpr ⟨hbase.subset_ground, disjoint_left.mpr fun e ⟨heB, heBX⟩ ⟨heX, _⟩ ↦ ?_⟩
    exact heBX (hBX.mem_of_insert_indep heX (hB.indep.subset (insert_subset heB hsub)))
  exact hbase.isBasis_of_subset sdiff_subset hsubE

private lemma truncationInfPred_maximal (M : Matroid α) (k : ℕ) {X I : Set α} (hXE : X ⊆ M.E)
    (hI : TruncationInfPred M k I) (hIX : I ⊆ X) :
    ∃ S, I ⊆ S ∧ Maximal (fun T ↦ TruncationInfPred M k T ∧ T ⊆ X) S := by
  have hIM : M.Indep I := truncationInfPred_indep_of hI
  obtain ⟨B_X, hBX, hIB_X⟩ := hIM.subset_isBasis_of_subset hIX
  by_cases hBXfin : B_X.Finite
  · refine ⟨B_X, hIB_X, ⟨Or.inl ⟨hBXfin, hBX.indep⟩, hBX.subset⟩, fun T ⟨hT, hTX⟩ hBT ↦ ?_⟩
    exact (hBX.eq_of_subset_indep (truncationInfPred_indep_of hT) hBT hTX).symm.subset
  · have hBXinf : B_X.Infinite := hBXfin
    obtain ⟨B₀, hB₀, hBXB₀⟩ := hBX.indep.exists_isBase_superset
    by_cases hcle : (k : ℕ∞) ≤ (B₀ \ B_X).encard
    · obtain ⟨K, hKB₀, hKcard⟩ := exists_subset_encard_eq hcle
      have hBX_tr : TruncationInfPred M k B_X :=
        Or.inr ⟨hBXinf, K, disjoint_sdiff_right.mono_right hKB₀, hKcard,
          hB₀.indep.subset (union_subset hBXB₀ (hKB₀.trans sdiff_subset))⟩
      refine ⟨B_X, hIB_X, ⟨hBX_tr, hBX.subset⟩, fun T ⟨hT, hTX⟩ hBT ↦ ?_⟩
      exact (hBX.eq_of_subset_indep (truncationInfPred_indep_of hT) hBT hTX).symm.subset
    · have hclt : (B₀ \ B_X).encard < k := lt_of_not_ge hcle
      have hCfin : (B₀ \ B_X).Finite :=
        encard_lt_top_iff.mp (lt_trans hclt (ENat.natCast_lt_top k))
      set d : ℕ := (B₀ \ B_X).ncard
      have hd_eq : (B₀ \ B_X).encard = (d : ℕ∞) := hCfin.cast_ncard_eq.symm
      have hdk : d < k := by rw [hd_eq, Nat.cast_lt] at hclt; exact hclt
      set m : ℕ := k - d
      have hm_le : (m : ℕ∞) ≤ (B_X \ I).encard := by
        by_cases hIfin : I.Finite
        · rw [(hBXinf.sdiff hIfin).encard_eq]; exact le_top
        · rcases hI with ⟨hIfin', _⟩ | ⟨_, K, hIK, hKcard, hIKM⟩
          · exact absurd hIfin' hIfin
          · have hkB₀ : (k : ℕ∞) ≤ (B₀ \ I).encard :=
              (exists_disjoint_encard_indep_union_iff hB₀ (hIB_X.trans hBXB₀) k).mp
                ⟨K, hIK, hKcard, hIKM⟩
            have hsdiff : B₀ \ I = (B₀ \ B_X) ∪ (B_X \ I) :=
              sdiff_eq_sdiff_union_sdiff hIB_X hBXB₀
            have hdj : Disjoint (B₀ \ B_X) (B_X \ I) :=
              disjoint_sdiff_left.mono_right sdiff_subset
            rw [hsdiff, encard_union_eq hdj, hd_eq,
              show (k : ℕ∞) = (d : ℕ∞) + (m : ℕ∞) by rw [← Nat.cast_add]; congr 1; omega] at hkB₀
            exact (WithTop.add_le_add_iff_left (ENat.natCast_ne_top d)).mp hkB₀
      obtain ⟨D, hDB, hDcard⟩ := exists_subset_encard_eq hm_le
      have hDfin : D.Finite := finite_of_encard_eq_coe hDcard
      set S : Set α := B_X \ D
      have hIS : I ⊆ S := subset_sdiff.mpr ⟨hIB_X, disjoint_sdiff_right.mono_right hDB⟩
      have hSinf : S.Infinite := hBXinf.sdiff hDfin
      have hK_dj : Disjoint S (D ∪ (B₀ \ B_X)) :=
        disjoint_union_right.mpr ⟨disjoint_sdiff_left, disjoint_sdiff_right.mono_left sdiff_subset⟩
      have hD_dj : Disjoint D (B₀ \ B_X) :=
        disjoint_sdiff_right.mono_left (hDB.trans sdiff_subset)
      have hK_card : (D ∪ (B₀ \ B_X)).encard = (k : ℕ∞) := by
        rw [encard_union_eq hD_dj, hDcard, hd_eq, ← Nat.cast_add]
        congr 1; omega
      have hK_ind : M.Indep (S ∪ (D ∪ (B₀ \ B_X))) :=
        hB₀.indep.subset (union_subset (sdiff_subset.trans hBXB₀)
          (union_subset (hDB.trans (sdiff_subset.trans hBXB₀)) sdiff_subset))
      refine ⟨S, hIS, ⟨Or.inr ⟨hSinf, D ∪ (B₀ \ B_X), hK_dj, hK_card, hK_ind⟩,
        sdiff_subset.trans hBX.subset⟩, fun T ⟨hT, hTX⟩ hST ↦ ?_⟩
      have hTinf : T.Infinite := hSinf.mono hST
      rcases hT with ⟨hTfin, _⟩ | ⟨_, K_T, hTK_dj, hKT_card, hTKM⟩
      · exact absurd hTfin hTinf
      · have hTM : M.Indep T := hTKM.subset subset_union_left
        obtain ⟨B'_X, hB'_X, hTB'_X⟩ := hTM.subset_isBasis_of_subset hTX
        obtain ⟨B'', hB'', hB'_XB''⟩ := hB'_X.indep.exists_isBase_superset
        have hcBase₀ := isBasis_contract_isBase_sdiff hBX hB₀ hBXB₀
        have hcBase'' := isBasis_contract_isBase_sdiff hB'_X hB'' hB'_XB''
        have hd'_eq : (B'' \ B'_X).encard = (d : ℕ∞) := by
          rw [hcBase''.encard_eq_encard_of_isBase hcBase₀, hd_eq]
        have hkB'' : (k : ℕ∞) ≤ (B'' \ T).encard :=
          (exists_disjoint_encard_indep_union_iff hB'' (hTB'_X.trans hB'_XB'') k).mp
            ⟨K_T, hTK_dj, hKT_card, hTKM⟩
        have hsdiff'' : B'' \ T = (B'' \ B'_X) ∪ (B'_X \ T) :=
          sdiff_eq_sdiff_union_sdiff hTB'_X hB'_XB''
        have hdj'' : Disjoint (B'' \ B'_X) (B'_X \ T) :=
          disjoint_sdiff_left.mono_right sdiff_subset
        have hm_le' : (m : ℕ∞) ≤ (B'_X \ T).encard := by
          rw [hsdiff'', encard_union_eq hdj'', hd'_eq,
            show (k : ℕ∞) = (d : ℕ∞) + (m : ℕ∞) by rw [← Nat.cast_add]; congr 1; omega] at hkB''
          exact (WithTop.add_le_add_iff_left (ENat.natCast_ne_top d)).mp hkB''
        have heqS := (hB'_X.isBase_restrict).encard_sdiff_eq_of_subset (hBX.isBase_restrict)
          (hST.trans hTB'_X) sdiff_subset
        have hBX_S : B_X \ S = D := by
          ext x
          simp only [S, mem_sdiff, not_and, not_not]
          exact ⟨fun ⟨hxBX, h⟩ ↦ h hxBX, fun hxD ↦ ⟨(hDB hxD).1, fun _ ↦ hxD⟩⟩
        have hsdiff_T : B'_X \ S = (B'_X \ T) ∪ (T \ S) :=
          sdiff_eq_sdiff_union_sdiff hST hTB'_X
        have hdjT : Disjoint (B'_X \ T) (T \ S) := disjoint_sdiff_left.mono_right sdiff_subset
        rw [hBX_S, hDcard, hsdiff_T, encard_union_eq hdjT] at heqS
        have hTS_zero : (T \ S).encard = 0 := by
          have hm_eq : (B'_X \ T).encard = (m : ℕ∞) :=
            le_antisymm (le_add_right le_rfl |>.trans_eq heqS) hm_le'
          rw [hm_eq] at heqS
          exact WithTop.add_left_cancel (ENat.natCast_ne_top m) (heqS.trans (add_zero _).symm)
        rwa [encard_eq_zero, sdiff_eq_empty] at hTS_zero

private lemma truncationInfPred_isBase_iff_aux (M : Matroid α) (hri : M.RankInfinite) (k : ℕ)
    {B : Set α} :
    Maximal (TruncationInfPred M k) B ↔
      M.Indep B ∧ B.Infinite ∧ ∃ B_M, M.IsBase B_M ∧ B ⊆ B_M ∧ (B_M \ B).encard = k := by
  have hBinf_of_base : ∀ {B₀}, M.IsBase B₀ → B₀.Infinite := fun hB₀ ↦ by
    have := hri
    exact hB₀.infinite
  constructor
  · rintro ⟨hB, hBmax⟩
    have hBM : M.Indep B := truncationInfPred_indep_of hB
    have hBinf : B.Infinite := by
      by_contra hBfin
      obtain ⟨B_M, hB_M, hBB_M⟩ := hBM.exists_isBase_superset
      obtain ⟨e, heB_M, heB⟩ := ((hBinf_of_base hB_M).sdiff (not_infinite.mp hBfin)).nonempty
      have hins : TruncationInfPred M k (insert e B) :=
        Or.inl ⟨(not_infinite.mp hBfin).insert e,
          hB_M.indep.subset (insert_subset heB_M hBB_M)⟩
      exact heB (hBmax hins (subset_insert e B) (mem_insert e B))
    rcases hB with ⟨hBfin, _⟩ | ⟨_, K, hBK, hKcard, hBKM⟩
    · exact absurd hBfin hBinf
    · obtain ⟨B_M, hB_M, hBKB_M⟩ := hBKM.exists_isBase_superset
      have hBB_M : B ⊆ B_M := subset_union_left.trans hBKB_M
      refine ⟨hBM, hBinf, B_M, hB_M, hBB_M, le_antisymm ?_ ?_⟩
      · refine le_of_not_gt fun hlt ↦ ?_
        obtain ⟨D, hDB, hDcard⟩ := exists_subset_encard_eq (Order.add_one_le_of_lt hlt)
        have hDne : D.Nonempty := nonempty_of_encard_ne_zero (by rw [hDcard]; simp)
        obtain ⟨e, heD⟩ := hDne
        have heB : e ∉ B := (hDB heD).2
        have hdj : Disjoint (insert e B) (D \ {e}) := by
          rw [disjoint_insert_left]
          exact ⟨fun h ↦ h.2 rfl, disjoint_sdiff_right.mono_right (sdiff_subset.trans hDB)⟩
        have hcard : (D \ {e}).encard = (k : ℕ∞) := by
          have h1 := encard_sdiff_singleton_add_one heD
          rw [hDcard] at h1
          exact WithTop.add_right_cancel ENat.one_ne_top h1
        have hind : M.Indep (insert e B ∪ (D \ {e})) :=
          hB_M.indep.subset (union_subset (insert_subset (hDB heD).1 hBB_M)
            (sdiff_subset.trans (hDB.trans sdiff_subset)))
        have hins : TruncationInfPred M k (insert e B) :=
          Or.inr ⟨hBinf.mono (subset_insert e B), D \ {e}, hdj, hcard, hind⟩
        exact heB (hBmax hins (subset_insert e B) (mem_insert e B))
      · exact (exists_disjoint_encard_indep_union_iff hB_M hBB_M k).mp
          ⟨K, hBK, hKcard, hBKM⟩
  · rintro ⟨hBM, hBinf, B_M, hB_M, hBB_M, hcard⟩
    have hB_tr : TruncationInfPred M k B :=
      Or.inr ⟨hBinf, (exists_disjoint_encard_indep_union_iff hB_M hBB_M k).mpr hcard.ge⟩
    refine ⟨hB_tr, fun T hT hBT ↦ ?_⟩
    rcases hT with ⟨hTfin, _⟩ | ⟨hTinf, K_T, hTK_T, hKT_card, hTKM⟩
    · exact absurd hTfin (hBinf.mono hBT)
    · have hTM : M.Indep T := hTKM.subset subset_union_left
      obtain ⟨B'_M, hB'_M, hTB'_M⟩ := hTM.exists_isBase_superset
      have hk_le : (k : ℕ∞) ≤ (B'_M \ T).encard :=
        (exists_disjoint_encard_indep_union_iff hB'_M hTB'_M k).mp
          ⟨K_T, hTK_T, hKT_card, hTKM⟩
      have heqB : (B'_M \ B).encard = (k : ℕ∞) := by
        rw [hB'_M.encard_sdiff_eq_of_subset hB_M (hBT.trans hTB'_M) hBB_M, hcard]
      have hsdiff : B'_M \ B = (B'_M \ T) ∪ (T \ B) :=
        sdiff_eq_sdiff_union_sdiff hBT hTB'_M
      have hdj : Disjoint (B'_M \ T) (T \ B) := disjoint_sdiff_left.mono_right sdiff_subset
      rw [hsdiff, encard_union_eq hdj] at heqB
      have hBT_le : (B'_M \ T).encard = (k : ℕ∞) :=
        le_antisymm (le_add_right le_rfl |>.trans heqB.le) hk_le
      rw [hBT_le] at heqB
      have hzero : (T \ B).encard = 0 :=
        WithTop.add_left_cancel (ENat.natCast_ne_top k) (heqB.trans (add_zero _).symm)
      rwa [encard_eq_zero, sdiff_eq_empty] at hzero

private lemma truncationInfPred_aug (M : Matroid α) (k : ℕ) {I B : Set α}
    (hI : TruncationInfPred M k I) (hnotmax : ¬ Maximal (TruncationInfPred M k) I)
    (hBmax : Maximal (TruncationInfPred M k) B) :
    ∃ x ∈ B \ I, TruncationInfPred M k (insert x I) := by
  by_cases hrf : M.RankFinite
  · have hI_free : ∀ J, TruncationInfPred M k J ↔ M.Indep J := fun J ↦
      ⟨truncationInfPred_indep_of, fun hJM ↦ Or.inl ⟨by have := hrf; exact hJM.finite, hJM⟩⟩
    have hI' : M.Indep I := (hI_free I).mp hI
    have hnotmax' : ¬ Maximal M.Indep I := fun hm ↦
      hnotmax ⟨hI, fun J hJ hIJ ↦ hm.2 ((hI_free J).mp hJ) hIJ⟩
    have hBmax' : Maximal M.Indep B :=
      ⟨(hI_free B).mp hBmax.prop, fun J hJ hBJ ↦ hBmax.2 ((hI_free J).mpr hJ) hBJ⟩
    obtain ⟨x, hx, hIx⟩ := hI'.exists_insert_of_not_maximal M hnotmax' hBmax'
    exact ⟨x, hx, (hI_free (insert x I)).mpr hIx⟩
  · have hri : M.RankInfinite := (not_rankFinite_iff M).mp hrf
    obtain ⟨hBM, hBinf, B_M, hB_M, hBB_M, hBM_card⟩ :=
      (truncationInfPred_isBase_iff_aux M hri k).mp hBmax
    have hIM : M.Indep I := truncationInfPred_indep_of hI
    by_cases hIfin : I.Finite
    · have hlt : I.encard < B.encard := by
        rw [hBinf.encard_eq]
        exact hIfin.encard_lt_top
      obtain ⟨x, hx, hins⟩ := hIM.exists_insert_of_encard_lt hBM hlt
      exact ⟨x, hx, Or.inl ⟨hIfin.insert x, hins⟩⟩
    · have hIinf : I.Infinite := hIfin
      have hss : ∃ J, I ⊂ J ∧ TruncationInfPred M k J := by
        by_contra hno
        push Not at hno
        exact hnotmax ⟨hI, fun J hJ hIJ ↦ by
          by_contra hnJI
          exact hno J (hIJ.ssubset_of_ne (fun heq ↦ hnJI heq.symm.subset)) hJ⟩
      obtain ⟨J, hIJ, hJ⟩ := hss
      have hJinf : J.Infinite := hIinf.mono hIJ.subset
      rcases hJ with ⟨hJfin, _⟩ | ⟨_, K_J, hJK, hKJ_card, hJKM⟩
      · exact absurd hJfin hJinf
      · obtain ⟨a, haJ, haI⟩ := exists_of_ssubset hIJ
        have haK : a ∉ K_J := fun haK' ↦ hJK.ne_of_mem haJ haK' rfl
        have hk1_le : ∀ B_I, M.IsBase B_I → I ⊆ B_I → (k + 1 : ℕ∞) ≤ (B_I \ I).encard := by
          intro B_I hBI hIBI
          have hdj1 : Disjoint I (insert a K_J) := by
            rw [disjoint_insert_right]
            exact ⟨haI, hJK.mono_left hIJ.subset⟩
          have hcard1 : (insert a K_J).encard = ((k + 1 : ℕ) : ℕ∞) := by
            rw [encard_insert_of_notMem haK, hKJ_card, Nat.cast_add, Nat.cast_one]
          have hind1 : M.Indep (I ∪ insert a K_J) :=
            hJKM.subset (union_subset (hIJ.subset.trans subset_union_left)
              (insert_subset (Or.inl haJ) subset_union_right))
          simpa [Nat.cast_add, Nat.cast_one] using
            (exists_disjoint_encard_indep_union_iff hBI hIBI (k + 1)).mp
              ⟨insert a K_J, hdj1, hcard1, hind1⟩
        have hex : ∃ b ∈ B \ I, b ∉ M.closure I := by
          by_contra hcl
          push Not at hcl
          have hBsub : B ⊆ M.closure I := fun b hb ↦ by
            by_cases hbI : b ∈ I
            · exact M.subset_closure I hIM.subset_ground hbI
            · exact hcl b ⟨hb, hbI⟩
          obtain ⟨B₁, hB₁, hIB₁, hB₁sub⟩ := hIM.exists_isBase_subset_union_isBase hB_M
          have hdiff_sub : B₁ \ I ⊆ B_M \ B := by
            intro x ⟨hxB₁, hxI⟩
            have hxBM : x ∈ B_M := (hB₁sub hxB₁).elim (fun h ↦ absurd h hxI) id
            refine ⟨hxBM, fun hxB ↦ ?_⟩
            have hxcl : x ∈ M.closure I := hBsub hxB
            exact hxI (hIM.mem_closure_iff.mp hxcl |>.elim
              (fun h ↦ absurd (hB₁.indep.subset (insert_subset hxB₁ hIB₁)) h.not_indep) id)
          have hle1 : (B₁ \ I).encard ≤ (k : ℕ∞) :=
            (encard_mono hdiff_sub).trans_eq hBM_card
          have hge1 := hk1_le B₁ hB₁ hIB₁
          have hlt1 : ((k + 1 : ℕ) : ℕ∞) ≤ (k : ℕ∞) := by
            simpa [Nat.cast_add, Nat.cast_one] using hge1.trans hle1
          exact absurd (Nat.cast_le.mp hlt1) (by omega)
        obtain ⟨b, ⟨hbB, hbI⟩, hbcl⟩ := hex
        have hinsM : M.Indep (insert b I) :=
          hIM.insert_indep_iff.mpr (Or.inl ⟨hBM.subset_ground hbB, hbcl⟩)
        obtain ⟨B₁, hB₁, hinsB₁⟩ := hinsM.exists_isBase_superset
        have hge1 : (k : ℕ∞) + 1 ≤ (B₁ \ I).encard :=
          hk1_le B₁ hB₁ ((subset_insert b I).trans hinsB₁)
        have hB₁_eq : B₁ \ I = insert b (B₁ \ insert b I) := by
          ext x
          simp only [mem_sdiff, mem_insert_iff]
          by_cases hxb : x = b
          · subst hxb; simp [hbI, hinsB₁ (mem_insert x I)]
          · simp [hxb]
        have hb_nmem : b ∉ B₁ \ insert b I := fun h ↦ h.2 (mem_insert b I)
        rw [hB₁_eq, encard_insert_of_notMem hb_nmem] at hge1
        have hk_le : (k : ℕ∞) ≤ (B₁ \ insert b I).encard :=
          (WithTop.add_le_add_iff_right ENat.one_ne_top).mp hge1
        obtain ⟨K, hIK, hKcard, hIKM⟩ :=
          (exists_disjoint_encard_indep_union_iff hB₁ hinsB₁ k).mpr hk_le
        exact ⟨b, ⟨hbB, hbI⟩, Or.inr ⟨hIinf.mono (subset_insert b I), K, hIK, hKcard, hIKM⟩⟩

/-- The `k`-truncation `M.truncationInf k` ($M[k]$) of an arbitrary (possibly infinite) matroid
`M : Matroid α`, having the same ground set and finite independent sets as `M`, and whose infinite
independent sets are those `I` admitting a disjoint `k`-element set `K` with `M.Indep (I ∪ K)`.
-/
def truncationInf (M : Matroid α) (k : ℕ) : Matroid α :=
  (IndepMatroid.mk M.E (TruncationInfPred M k)
    (truncationInfPred_empty M k)
    (fun _ _ hJ hIJ ↦ truncationInfPred_subset hJ hIJ)
    (fun _ _ hI hnotmax hBmax ↦ truncationInfPred_aug M k hI hnotmax hBmax)
    (fun _ hXE _ hI hIX ↦ truncationInfPred_maximal M k hXE hI hIX)
    (fun _ hI ↦ (truncationInfPred_indep_of hI).subset_ground)).matroid

/-- Unfolded characterization of `Matroid.truncationInf` via its ground set and independent sets.
-/
lemma truncationInf_def (M : Matroid α) (k : ℕ) :
    (M.truncationInf k).E = M.E ∧
      ∀ I, (M.truncationInf k).Indep I ↔
        (I.Finite ∧ M.Indep I) ∨
          (I.Infinite ∧ ∃ K, Disjoint I K ∧ K.encard = k ∧ M.Indep (I ∪ K)) :=
  ⟨rfl, fun _ ↦ Iff.rfl⟩

/-- The ground set of `M.truncationInf k` equals `M.E`. -/
@[simp, grind =] lemma truncationInf_ground (M : Matroid α) (k : ℕ) :
    (M.truncationInf k).E = M.E := by rfl

/-- Independence characterization of `M.truncationInf k`: `I` is independent in
`M.truncationInf k` iff either `I` is finite and `M`-independent, or `I` is infinite and extends
to an `M`-independent set `I ∪ K` via a disjoint `k`-element set `K`. -/
@[simp, grind =] lemma truncationInf_indep_iff :
    (M.truncationInf k).Indep I ↔
      (I.Finite ∧ M.Indep I) ∨
        (I.Infinite ∧ ∃ K, Disjoint I K ∧ K.encard = k ∧ M.Indep (I ∪ K)) :=
  Iff.rfl

/-- On finite sets, independence in `M.truncationInf k` coincides with independence in `M`. -/
lemma truncationInf_indep_iff_of_finite (hI : I.Finite) :
    (M.truncationInf k).Indep I ↔ M.Indep I := by
  rw [truncationInf_indep_iff]
  exact ⟨fun h ↦ h.elim And.right (fun hinf ↦ absurd hI hinf.1), fun h ↦ Or.inl ⟨hI, h⟩⟩

/-- Every independent set of `M.truncationInf k` is independent in `M`. -/
lemma Indep.of_truncationInf (hI : (M.truncationInf k).Indep I) : M.Indep I :=
  truncationInfPred_indep_of hI

/-- Relative to any `M`-base `B ⊇ I`, `I` is independent in `M.truncationInf k` if and only if
either `I` is finite or `k ≤ (B \ I).encard`. -/
lemma truncationInf_indep_iff_of_isBase (hB : M.IsBase B) (hIB : I ⊆ B) :
    (M.truncationInf k).Indep I ↔ I.Finite ∨ (k : ℕ∞) ≤ (B \ I).encard := by
  rw [truncationInf_indep_iff]
  constructor
  · rintro (⟨hIfin, _⟩ | ⟨_, K, hIK, hKcard, hIKM⟩)
    · exact Or.inl hIfin
    · exact Or.inr ((exists_disjoint_encard_indep_union_iff hB hIB k).mp ⟨K, hIK, hKcard, hIKM⟩)
  · intro h
    by_cases hIfin : I.Finite
    · exact Or.inl ⟨hIfin, hB.indep.subset hIB⟩
    · rcases h with hIfin' | hk
      · exact absurd hIfin' hIfin
      · exact Or.inr ⟨hIfin,
          (exists_disjoint_encard_indep_union_iff hB hIB k).mpr hk⟩

/-- Truncating by `0` elements leaves `M` unchanged. -/
@[simp] theorem truncationInf_zero (M : Matroid α) : M.truncationInf 0 = M := by
  refine ext_indep rfl fun I _ ↦ ?_
  rw [truncationInf_indep_iff]
  refine ⟨fun h ↦ h.elim And.right fun ⟨_, _, _, _, hIKM⟩ ↦ hIKM.subset subset_union_left,
    fun hIM ↦ ?_⟩
  by_cases hIfin : I.Finite
  · exact Or.inl ⟨hIfin, hIM⟩
  · exact Or.inr ⟨hIfin, ∅, disjoint_empty I, by simp, by rwa [union_empty]⟩

/-- Truncating a finite-rank matroid `M` leaves `M` unchanged. -/
theorem truncationInf_eq_self (M : Matroid α) [M.RankFinite] (k : ℕ) :
    M.truncationInf k = M := by
  refine ext_indep rfl fun I _ ↦ ?_
  rw [truncationInf_indep_iff]
  refine ⟨fun h ↦ h.elim And.right fun ⟨_, _, _, _, hIKM⟩ ↦ hIKM.subset subset_union_left,
    fun hIM ↦ Or.inl ⟨hIM.finite, hIM⟩⟩

/-- Truncating an infinite-rank matroid preserves infinite rank. -/
instance instRankInfiniteTruncationInf (M : Matroid α) [RankInfinite M] (k : ℕ) :
    RankInfinite (M.truncationInf k) := by
  obtain ⟨B₀, hB₀⟩ := M.exists_isBase
  have hB₀inf : B₀.Infinite := hB₀.infinite
  have hk_le : (k : ℕ∞) ≤ B₀.encard := by rw [hB₀inf.encard_eq]; exact le_top
  obtain ⟨K, hKB₀, hKcard⟩ := exists_subset_encard_eq hk_le
  have hKfin : K.Finite := finite_of_encard_eq_coe hKcard
  have hBinf : (B₀ \ K).Infinite := hB₀inf.sdiff hKfin
  have hB_sdiff : B₀ \ (B₀ \ K) = K := by
    ext x
    simp only [mem_sdiff, not_and, not_not]
    exact ⟨fun ⟨hxB, h⟩ ↦ h hxB, fun hxK ↦ ⟨hKB₀ hxK, fun _ ↦ hxK⟩⟩
  have hbase : (M.truncationInf k).IsBase (B₀ \ K) := by
    change Maximal (TruncationInfPred M k) (B₀ \ K)
    refine (truncationInfPred_isBase_iff_aux M ‹RankInfinite M› k).mpr
      ⟨hB₀.indep.subset sdiff_subset, hBinf, B₀, hB₀, sdiff_subset, by rw [hB_sdiff, hKcard]⟩
  exact hbase.rankInfinite_of_infinite hBinf

/-- Base characterization of `M.truncationInf k` when `M` has infinite rank. -/
theorem truncationInf_isBase_iff [RankInfinite M] :
    (M.truncationInf k).IsBase B ↔
      M.Indep B ∧ B.Infinite ∧ ∃ B_M, M.IsBase B_M ∧ B ⊆ B_M ∧ (B_M \ B).encard = k :=
  truncationInfPred_isBase_iff_aux M ‹RankInfinite M› k

/-- Every base `B` of `M.truncationInf k` contained in an `M`-base `B_M` (in an infinite-rank
matroid `M`) satisfies `(B_M \ B).encard = k`. -/
theorem IsBase.encard_sdiff_eq_of_truncationInf_isBase [RankInfinite M] {B_M : Set α}
    (hBM : M.IsBase B_M) (hB : (M.truncationInf k).IsBase B) (hBBM : B ⊆ B_M) :
    (B_M \ B).encard = k := by
  obtain ⟨_, _, B₀, hB₀, hBB₀, hcard⟩ := truncationInf_isBase_iff.mp hB
  rw [hBM.encard_sdiff_eq_of_subset hB₀ hBBM hBB₀, hcard]

/-- Truncating does not change the finitarization: `(M.truncationInf k).finitarization =
M.finitarization`. -/
@[simp] theorem truncationInf_finitarization (M : Matroid α) (k : ℕ) :
    (M.truncationInf k).finitarization = M.finitarization := by
  refine ext_indep rfl fun I _ ↦ ?_
  simp only [finitarization_indep_iff]
  refine ⟨fun h J hJI hJfin ↦ (truncationInf_indep_iff_of_finite hJfin).mp (h J hJI hJfin),
    fun h J hJI hJfin ↦ (truncationInf_indep_iff_of_finite hJfin).mpr (h J hJI hJfin)⟩

/-- Iterated infinite truncation adds the parameters: `(M.truncationInf k₁).truncationInf k₂ =
M.truncationInf (k₁ + k₂)`. -/
@[simp] theorem truncationInf_truncationInf (M : Matroid α) (k₁ k₂ : ℕ) :
    (M.truncationInf k₁).truncationInf k₂ = M.truncationInf (k₁ + k₂) := by
  refine ext_indep rfl fun I _ ↦ ?_
  by_cases hIfin : I.Finite
  · rw [truncationInf_indep_iff_of_finite hIfin, truncationInf_indep_iff_of_finite hIfin,
      truncationInf_indep_iff_of_finite hIfin]
  · simp only [truncationInf_indep_iff, hIfin, false_and, false_or]
    constructor
    · rintro ⟨_, K₂, hIK₂, hK₂card, hIK₂_tr⟩
      have hUinf : (I ∪ K₂).Infinite := fun hfin ↦ hIfin (hfin.subset subset_union_left)
      rcases hIK₂_tr with ⟨hfin, _⟩ | ⟨_, K₁, hUK₁, hK₁card, hUK₁M⟩
      · exact absurd hfin hUinf
      · have hIK₁ : Disjoint I K₁ := hUK₁.mono_left subset_union_left
        have hK₂K₁ : Disjoint K₂ K₁ := hUK₁.mono_left subset_union_right
        refine ⟨hIfin, K₁ ∪ K₂, disjoint_union_right.mpr ⟨hIK₁, hIK₂⟩, ?_, ?_⟩
        · rw [encard_union_eq hK₂K₁.symm, hK₁card, hK₂card, Nat.cast_add]
        · simpa [union_assoc, union_comm K₁ K₂] using hUK₁M
    · rintro ⟨_, K, hIK, hKcard, hIKM⟩
      have hK₂le : (k₂ : ℕ∞) ≤ K.encard := by
        rw [hKcard, Nat.cast_add]
        exact le_add_self
      obtain ⟨K₂, hK₂K, hK₂card⟩ := exists_subset_encard_eq hK₂le
      have hK₁card : (K \ K₂).encard = (k₁ : ℕ∞) := by
        have h1 := encard_sdiff_add_encard_of_subset hK₂K
        rw [hKcard, hK₂card, Nat.cast_add] at h1
        exact WithTop.add_right_cancel (ENat.natCast_ne_top k₂) h1
      refine ⟨hIfin, K₂, hIK.mono_right hK₂K, hK₂card,
        Or.inr ⟨fun hfin ↦ hIfin (hfin.subset subset_union_left),
        K \ K₂, disjoint_union_left.mpr ⟨hIK.mono_right sdiff_subset, disjoint_sdiff_right⟩,
        hK₁card, ?_⟩⟩
      rwa [union_assoc, union_sdiff_cancel hK₂K]

/-- `mapEquiv` commutes with `truncationInf`. -/
theorem truncationInf_mapEquiv (M : Matroid α) (e : α ≃ β) (k : ℕ) :
    (M.truncationInf k).mapEquiv e = (M.mapEquiv e).truncationInf k := by
  refine ext_indep rfl fun I _ ↦ ?_
  rw [mapEquiv_indep_iff, truncationInf_indep_iff, truncationInf_indep_iff]
  have hinf_iff : (e.symm '' I).Infinite ↔ I.Infinite := by
    simp only [Set.Infinite]
    exact ⟨fun h hfin ↦ h (hfin.image e.symm),
      fun h hfin ↦ h (by simpa [Equiv.image_symm_image] using hfin.image e)⟩
  have hfin_iff : (e.symm '' I).Finite ↔ I.Finite := not_iff_not.mp hinf_iff
  simp only [mapEquiv_indep_iff, hfin_iff, hinf_iff]
  refine or_congr (and_congr_right fun _ ↦ Iff.rfl) (and_congr_right fun _ ↦ ?_)
  constructor
  · rintro ⟨K, hIK, hKcard, hIKM⟩
    refine ⟨e '' K, (disjoint_image_iff e.symm.injective).mp (by rwa [Equiv.symm_image_image]),
      by rwa [e.injective.encard_image], ?_⟩
    simpa [image_union, Equiv.symm_image_image] using hIKM
  · rintro ⟨K, hIK, hKcard, hIKM⟩
    refine ⟨e.symm '' K, (disjoint_image_iff e.symm.injective).mpr hIK,
      by rwa [e.symm.injective.encard_image], ?_⟩
    rwa [image_union] at hIKM

end TruncationInf

end Matroid
