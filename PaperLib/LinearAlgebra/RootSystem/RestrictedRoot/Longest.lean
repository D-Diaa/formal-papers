module

public import PaperLib.LinearAlgebra.RootSystem.RestrictedRoot.Base
public import TauCeti.LinearAlgebra.RootSystem.FiniteType.Irreducible
public import TauCeti.LinearAlgebra.RootSystem.HighestRoot.Basic
public import TauCeti.LinearAlgebra.RootSystem.LongestElement

/-!
# Irreducibility, Highest Restricted Root, and Longest-Element Commutation

This module formalizes the remaining parts of `thm:restricted-root-system-structure` (2c, 3):

* **Irreducibility & Highest Restricted Root (2c)**:
  - `RootPairing.Base.highestRoot_mem_nonFixedRoots`: `Θ ∉ Φ₀` when `P` is irreducible and
    `Δ₁ ≠ ∅`.
  - `RootPairing.Base.restrictedRoot_highestRoot_sub_mem`: `Θ̄ - v ∈ ℕ[Δ̄]` for all `v ∈ Φ̄`.
  - `RootPairing.Base.isIrreducible_indivisible_restrictedRootPairing`,
    `RootPairing.Base.isIrreducible_restrictedRootPairing`,
    `RootPairing.Base.isIrreducible_unmultipliable_restrictedRootPairing`: irreducibility of
    `P_{Φ̄}` and its reduced extractions.
  - `RootPairing.Base.isUnmultipliableRoot_restrictedRoot_highestRoot` and
    `RootPairing.Base.highestRoot_unmultipliableSimpleBase_eq`: `Θ̄` is unmultipliable and equals
    the highest root of `((P_{Φ̄})_{unm}, B̂)`.
* **Longest-Element Commutation & Opposition (3)**:
  - `RootPairing.Base.commute_longestElement`: `w₀ * σ = σ * w₀` in `P.Aut`.
  - `RootPairing.Base.opposition_mapsTo_compactSimpleSet`: opposition stabilizes `Δ₀`.
  - `RootPairing.Base.longestElement_restrictedRoot_highestRoot`: `w₀ • Θ̄ = -Θ̄`.
-/

public section

open Function Module Set Submodule
open scoped IsDomain

noncomputable section

namespace RootPairing

namespace Base

section LongestAndIrreducibility

variable {ι K M N : Type*} [Field K] [CharZero K] [Finite ι]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {P : RootPairing ι K M N} [P.IsCrystallographic] [P.IsReduced] (b : P.Base)

private lemma isPos_of_mem_closure_root {κ U V : Type*}
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    {Q : RootPairing κ K U V} (bQ : Q.Base) {i : κ}
    (h : Q.root i ∈ AddSubmonoid.closure (Q.root '' (bQ.support : Set κ))) : bQ.IsPos i := by
  have hcone : Q.root i ∈ TauCeti.posRootCone Q bQ := by
    refine AddSubmonoid.closure_induction (fun y hy ↦ ?_) (zero_mem _)
      (fun _ _ _ _ ha hb ↦ add_mem ha hb) h
    obtain ⟨k, hk, rfl⟩ := hy
    exact TauCeti.root_mem_posRootCone_of_mem_posRoots Q bQ
      ((TauCeti.mem_posRoots Q bQ k).mpr (bQ.isPos_of_mem_support hk))
  exact (TauCeti.mem_posRoots Q bQ i).mp
    ((TauCeti.mem_posRoots_iff_root_mem_posRootCone Q bQ).mpr hcone)

private lemma mem_closure_root_of_isPos {κ U V : Type*}
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    {Q : RootPairing κ K U V} (bQ : Q.Base) {i : κ} (hi : bQ.IsPos i) :
    Q.root i ∈ AddSubmonoid.closure (Q.root '' (bQ.support : Set κ)) := by
  have hcone := TauCeti.root_mem_posRootCone_of_mem_posRoots Q bQ
    ((TauCeti.mem_posRoots Q bQ i).mpr hi)
  obtain ⟨f, hf⟩ := (TauCeti.mem_posRootCone Q bQ).mp hcone
  rw [hf]
  exact sum_mem fun j hj ↦
    nsmul_mem (AddSubmonoid.subset_closure
      (show Q.root j ∈ Q.root '' (bQ.support : Set κ) from ⟨j, hj, rfl⟩)) _

/-! ### 1. Highest Restricted Root and Irreducibility (2c) -/

section Irreducibility

variable [P.IsIrreducible]

/-- When `P` is irreducible and `Δ₁ ≠ ∅`, `b.highestRoot` is not fixed by `σ`. -/
theorem highestRoot_mem_nonFixedRoots [Nonempty ι] {σ : P.Aut}
    (hsplit : b.IsSplitInvolution σ) (hne : (b.splitSimpleSet σ).Nonempty) :
    b.highestRoot ∈ P.nonFixedRoots σ := by
  obtain ⟨i, hi⟩ := hne
  obtain ⟨hi_supp, hi_nf⟩ := b.mem_splitSimpleSet.mp hi
  rw [P.mem_nonFixedRoots]
  intro hfix
  have hlevi : b.highestRoot ∈ P.leviSet (b.compactSimpleSet σ) := by
    rw [← (b.fixedRoots_eq_leviSet_and_not_isPos_of_isSplitInvolution hsplit).1]
    exact P.mem_fixedRoots.mpr hfix
  obtain ⟨c, hc_pos, hc_eq⟩ := b.exists_root_highestRoot_eq_sum_nat
  have hzero_on_compact : ∀ z : P.rootSpan ℤ, (z : M) ∈ span ℤ (P.root '' b.compactSimpleSet σ) →
      b.toWeightBasisInt.repr z ⟨i, hi_supp⟩ = 0 := by
    intro z hz
    have hz_in : z ∈ span ℤ (b.toWeightBasisInt '' b.compactSimpleSubtype σ) := by
      have hsub : (Subtype.val : P.rootSpan ℤ → M) ''
          (b.toWeightBasisInt '' b.compactSimpleSubtype σ) = P.root '' b.compactSimpleSet σ := by
        ext x
        simp only [mem_image, b.mem_compactSimpleSet, b.mem_compactSimpleSubtype]
        refine ⟨by
            rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
            exact ⟨k.1, ⟨k.2, hk⟩, (b.coe_toWeightBasisInt_apply k).symm⟩,
          by
            rintro ⟨k, ⟨hks, hkf⟩, rfl⟩
            exact ⟨b.toWeightBasisInt ⟨k, hks⟩, ⟨⟨k, hks⟩, hkf, rfl⟩,
              b.coe_toWeightBasisInt_apply _⟩⟩
      have hz' : (P.rootSpan ℤ).subtype z ∈
          Submodule.map (P.rootSpan ℤ).subtype
            (span ℤ (b.toWeightBasisInt '' b.compactSimpleSubtype σ)) := by
        rw [Submodule.map_span]
        change (z : M) ∈ span ℤ ((Subtype.val : P.rootSpan ℤ → M) ''
          (b.toWeightBasisInt '' b.compactSimpleSubtype σ))
        rwa [hsub]
      obtain ⟨w, hw, hwz⟩ := hz'
      rwa [Subtype.ext hwz] at hw
    refine Submodule.span_induction (p := fun w _ ↦ b.toWeightBasisInt.repr w ⟨i, hi_supp⟩ = 0)
      ?_ (by simp)
      (fun u v _ _ hu hv ↦ by rw [map_add, Finsupp.coe_add, Pi.add_apply, hu, hv, add_zero])
      (fun a u _ hu ↦ by rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, hu, smul_zero]) hz_in
    rintro _ ⟨k, hk, rfl⟩
    rw [b.toWeightBasisInt.repr_self, Finsupp.single_eq_of_ne]
    rintro rfl
    exact hi_nf (b.mem_compactSimpleSubtype.mp hk)
  have hrepr_zero : b.toWeightBasisInt.repr (P.rootSpanMem ℤ b.highestRoot) ⟨i, hi_supp⟩ = 0 :=
    hzero_on_compact (P.rootSpanMem ℤ b.highestRoot) (P.mem_leviSet_iff.mp hlevi)
  have hmem_eq : P.rootSpanMem ℤ b.highestRoot =
      b.toWeightBasisInt.equivFun.symm (fun k ↦ (c k.1 : ℤ)) := by
    apply Subtype.ext
    rw [Basis.equivFun_symm_apply, Submodule.coe_sum]
    change P.root b.highestRoot = _
    rw [hc_eq, ← Finset.sum_coe_sort b.support (fun k ↦ c k • P.root k)]
    refine Finset.sum_congr rfl fun k _ ↦ by
      rw [AddSubgroupClass.coe_zsmul, b.coe_toWeightBasisInt_apply, natCast_zsmul]
  rw [hmem_eq] at hrepr_zero
  change b.toWeightBasisInt.equivFun
      (b.toWeightBasisInt.equivFun.symm (fun k ↦ (c k.1 : ℤ))) ⟨i, hi_supp⟩ = 0 at hrepr_zero
  rw [LinearEquiv.apply_symm_apply] at hrepr_zero
  dsimp only at hrepr_zero
  have hpos := hc_pos i hi_supp
  omega

/-- **Highest restricted root dominance (`thm:restricted-root-system-structure` (2c))**: when `P` is
irreducible and `σ` is an automorphism of `P`, for every `v ∈ Φ̄` the difference `Θ̄ - v` lies in
`AddSubmonoid.closure (b.restrictedSimpleSet σ)`. -/
theorem restrictedRoot_highestRoot_sub_mem [Nonempty ι] {σ : P.Aut}
    {v : M} (hv : v ∈ P.restrictedRootSet σ) :
    P.restrictedRoot σ b.highestRoot - v ∈ AddSubmonoid.closure (b.restrictedSimpleSet σ) := by
  obtain ⟨j, _, rfl⟩ := mem_restrictedRootSet_iff.mp hv
  obtain ⟨f, hf⟩ := (TauCeti.mem_posRootCone P b).mp (b.root_highestRoot_sub_mem_posRootCone j)
  have hmap : P.restrictedWeightMap σ (P.root b.highestRoot - P.root j) =
      P.restrictedRoot σ b.highestRoot - P.restrictedRoot σ j := by
    rw [map_sub, P.restrictedRoot_eq_restrictedWeightMap, P.restrictedRoot_eq_restrictedWeightMap]
  rw [← hmap, hf, map_sum]
  refine sum_mem fun k hk ↦ ?_
  rw [map_nsmul, ← P.restrictedRoot_eq_restrictedWeightMap]
  by_cases hfix : σ.indexEquiv k = k
  · rw [(P.restrictedRoot_eq_zero_iff σ k).mpr (P.mem_fixedRoots.mpr hfix), smul_zero]
    exact zero_mem _
  · exact nsmul_mem (AddSubmonoid.subset_closure
      (by rw [restrictedSimpleSet_def]; exact ⟨k, b.mem_splitSimpleSet.mpr ⟨hk, hfix⟩, rfl⟩)) _

private lemma exists_pos_coords_restrictedRoot_highestRoot [Nonempty ι] {σ : P.Aut}
    (hnorm : P.IsNormalInvolution σ) (hsplit : b.IsSplitInvolution σ)
    (hne : (b.splitSimpleSet σ).Nonempty) :
    ∃ u : (P.restrictedRootPairing hnorm).indivisibleRoots,
      ∀ s : (b.restrictedSimpleBase hnorm hsplit).support,
        0 < (b.restrictedSimpleBase hnorm hsplit).toWeightBasisInt.repr
          ((P.restrictedRootPairing hnorm).indivisiblePairing.rootSpanMem ℤ u) s := by
  classical
  let PR := P.restrictedRootPairing hnorm
  let Qind := PR.indivisiblePairing
  let bInd := b.restrictedSimpleBase hnorm hsplit
  have hΘ_nf : b.highestRoot ∈ P.nonFixedRoots σ := b.highestRoot_mem_nonFixedRoots hsplit hne
  have hΘ_mem : P.restrictedRoot σ b.highestRoot ∈ P.restrictedRootSet σ :=
    mem_restrictedRootSet_iff.mpr ⟨b.highestRoot, hΘ_nf, rfl⟩
  let Θv : P.restrictedRootSet σ := ⟨P.restrictedRoot σ b.highestRoot, hΘ_mem⟩
  obtain ⟨c, hc_pos, hc_eq⟩ := b.exists_root_highestRoot_eq_sum_nat
  have hΘ_expand : PR.root Θv = ∑ s : bInd.support,
      ((∑ k ∈ b.support.filter (fun k ↦ P.restrictedRoot σ k = s.1.1.1), c k : ℕ) : K) •
        Qind.root s.1 := by
    apply Subtype.ext
    rw [Submodule.coe_sum, P.coe_restrictedRootPairing_root hnorm]
    have hrhs : ∑ s : bInd.support,
        ((((∑ k ∈ b.support.filter (fun k ↦ P.restrictedRoot σ k = s.1.1.1), c k : ℕ) : K) •
          Qind.root s.1 : P.antiFixedWeightSubmodule σ) : M) =
        ∑ s : bInd.support,
          ((∑ k ∈ b.support.filter (fun k ↦ P.restrictedRoot σ k = s.1.1.1), c k : ℕ) : K) •
            s.1.1.1 :=
      Finset.sum_congr rfl fun s _ ↦ by
        rw [SetLike.val_smul, PR.indivisiblePairing_root, P.coe_restrictedRootPairing_root hnorm]
    rw [hrhs]
    change P.restrictedRoot σ b.highestRoot = _
    rw [P.restrictedRoot_eq_restrictedWeightMap, hc_eq, map_sum]
    have hsplit_sum :
        ∑ k ∈ b.support, P.restrictedWeightMap σ (c k • P.root k) =
          ∑ k ∈ b.support.filter (fun k ↦ σ.indexEquiv k ≠ k),
            (c k : K) • P.restrictedRoot σ k := by
      rw [← Finset.sum_filter_add_sum_filter_not b.support (fun k ↦ σ.indexEquiv k ≠ k)]
      have hzero : ∑ k ∈ b.support.filter (fun k ↦ ¬ σ.indexEquiv k ≠ k),
          P.restrictedWeightMap σ (c k • P.root k) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hfix : σ.indexEquiv k = k := not_not.mp (Finset.mem_filter.mp hk).2
        rw [map_nsmul, ← P.restrictedRoot_eq_restrictedWeightMap,
          (P.restrictedRoot_eq_zero_iff σ k).mpr (P.mem_fixedRoots.mpr hfix), smul_zero]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ by
        rw [map_nsmul, ← P.restrictedRoot_eq_restrictedWeightMap, Nat.cast_smul_eq_nsmul K]
    rw [hsplit_sum]
    have hfib : ∑ s : bInd.support,
        ((∑ k ∈ b.support.filter (fun k ↦ P.restrictedRoot σ k = s.1.1.1), c k : ℕ) : K) •
          s.1.1.1 =
        ∑ s : bInd.support,
          ∑ k ∈ b.support.filter (fun k ↦ P.restrictedRoot σ k = s.1.1.1),
            (c k : K) • P.restrictedRoot σ k := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Nat.cast_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2]
    rw [hfib]
    let default_s : bInd.support :=
      ⟨⟨⟨P.restrictedRoot σ hne.choose,
          mem_restrictedRootSet_iff.mpr
            ⟨hne.choose, P.mem_nonFixedRoots.mpr (b.mem_splitSimpleSet.mp hne.choose_spec).2, rfl⟩⟩,
        PR.mem_indivisibleRoots.mpr (b.isIndivisibleRoot_of_mem_restrictedSimpleSet hnorm hsplit
          (by rw [restrictedSimpleSet_def]; exact ⟨hne.choose, hne.choose_spec, rfl⟩))⟩,
        (b.mem_support_restrictedSimpleBase hnorm hsplit _).mpr
          (by change P.restrictedRoot σ hne.choose ∈ b.restrictedSimpleSet σ
              rw [restrictedSimpleSet_def]; exact ⟨hne.choose, hne.choose_spec, rfl⟩)⟩
    refine (Finset.sum_fiberwise_of_maps_to
      (s := b.support.filter (fun k ↦ σ.indexEquiv k ≠ k)) (t := Finset.univ)
      (g := fun k ↦
        if hk : k ∈ b.support ∧ σ.indexEquiv k ≠ k then
          ⟨⟨⟨P.restrictedRoot σ k,
              mem_restrictedRootSet_iff.mpr ⟨k, P.mem_nonFixedRoots.mpr hk.2, rfl⟩⟩,
            PR.mem_indivisibleRoots.mpr (b.isIndivisibleRoot_of_mem_restrictedSimpleSet hnorm hsplit
              (by rw [restrictedSimpleSet_def]; exact ⟨k, b.mem_splitSimpleSet.mpr hk, rfl⟩))⟩,
            (b.mem_support_restrictedSimpleBase hnorm hsplit _).mpr
              (by
                change P.restrictedRoot σ k ∈ b.restrictedSimpleSet σ
                rw [restrictedSimpleSet_def]; exact ⟨k, b.mem_splitSimpleSet.mpr hk, rfl⟩)⟩
        else default_s)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun k ↦ (c k : K) • P.restrictedRoot σ k)).symm.trans
        (Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr (Eq.symm ?_) (fun _ _ ↦ rfl))
    ext k
    simp only [Finset.mem_filter]
    refine ⟨fun ⟨hk_supp, hk_eq⟩ ↦ ?_, fun ⟨⟨hk_supp, hk_nf⟩, hmap⟩ ↦ ?_⟩
    · have hk_nf : σ.indexEquiv k ≠ k := fun hfix ↦ by
        have h0 : P.restrictedRoot σ k = 0 :=
          (P.restrictedRoot_eq_zero_iff σ k).mpr (P.mem_fixedRoots.mpr hfix)
        have hne0 : PR.root s.1.1 ≠ 0 := PR.ne_zero s.1.1
        exact hne0 (Subtype.ext (by
          rw [P.coe_restrictedRootPairing_root hnorm, ← hk_eq, h0]; rfl))
      refine ⟨⟨hk_supp, hk_nf⟩, ?_⟩
      rw [dite_eq_left_of_eq_true (eq_true ⟨hk_supp, hk_nf⟩)]
      exact Subtype.ext (Subtype.ext (Subtype.ext hk_eq))
    · rw [dite_eq_left_of_eq_true (eq_true ⟨hk_supp, hk_nf⟩)] at hmap
      exact ⟨hk_supp, congrArg (fun t : bInd.support ↦ t.1.1.1) hmap⟩
  have hcoord_pos : ∀ s : bInd.support,
      0 < ∑ k ∈ b.support.filter (fun k ↦ P.restrictedRoot σ k = s.1.1.1), c k := by
    intro s
    have hs_mem : s.1.1.1 ∈ b.restrictedSimpleSet σ :=
      (b.mem_support_restrictedSimpleBase hnorm hsplit s.1).mp s.2
    rw [restrictedSimpleSet_def] at hs_mem
    obtain ⟨k, hk_split, hk_eq⟩ := hs_mem
    have hk_filt : k ∈ b.support.filter (fun k ↦ P.restrictedRoot σ k = s.1.1.1) :=
      Finset.mem_filter.mpr ⟨(b.mem_splitSimpleSet.mp hk_split).1, hk_eq⟩
    exact lt_of_lt_of_le (hc_pos k (b.mem_splitSimpleSet.mp hk_split).1)
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hk_filt)
  let Θ_span : Qind.rootSpan ℤ := ⟨PR.root Θv, by
    rw [RootPairing.rootSpan]
    have hrange : range Qind.root = PR.root '' PR.indivisibleRoots := by
      ext x; simp [Qind, PR.indivisiblePairing_root]
    rw [hrange, PR.span_int_indivisibleRoots]
    exact subset_span ⟨Θv, rfl⟩⟩
  have hrepr_Θ : ∀ s : bInd.support,
      bInd.toWeightBasisInt.repr Θ_span s =
      (∑ k ∈ b.support.filter (fun k ↦ P.restrictedRoot σ k = s.1.1.1), c k : ℕ) := by
    have hsum_eq : Θ_span = ∑ s : bInd.support,
        ((∑ k ∈ b.support.filter (fun k ↦ P.restrictedRoot σ k = s.1.1.1), c k : ℕ) : ℤ) •
          bInd.toWeightBasisInt s := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      change PR.root Θv = _
      rw [hΘ_expand]
      refine Finset.sum_congr rfl fun s _ ↦ by
        rw [AddSubgroupClass.coe_zsmul, bInd.coe_toWeightBasisInt_apply,
          ← Int.cast_smul_eq_zsmul K, Int.cast_natCast]
    intro s
    rw [hsum_eq]
    simp [bInd.toWeightBasisInt.repr_self, Finsupp.single_apply]
  by_cases hΘ_ind : PR.IsIndivisibleRoot Θv
  · refine ⟨⟨Θv, PR.mem_indivisibleRoots.mpr hΘ_ind⟩, fun s ↦ ?_⟩
    have h := hrepr_Θ s
    have hp := hcoord_pos s
    have hΘ_eq : Qind.rootSpanMem ℤ ⟨Θv, PR.mem_indivisibleRoots.mpr hΘ_ind⟩ = Θ_span :=
      Subtype.ext (PR.indivisiblePairing_root _)
    rw [hΘ_eq, h]
    omega
  · obtain ⟨η, hη⟩ := (PR.isDivisibleRoot_iff).mp ((PR.not_isIndivisibleRoot_iff).mp hΘ_ind)
    have hη_ind : PR.IsIndivisibleRoot η := PR.isIndivisibleRoot_of_root_eq_two_smul hη
    refine ⟨⟨η, PR.mem_indivisibleRoots.mpr hη_ind⟩, fun s ↦ ?_⟩
    have h2eq : Θ_span =
        (2 : ℤ) • Qind.rootSpanMem ℤ ⟨η, PR.mem_indivisibleRoots.mpr hη_ind⟩ := by
      apply Subtype.ext
      change PR.root Θv = (2 : ℤ) • Qind.root ⟨η, PR.mem_indivisibleRoots.mpr hη_ind⟩
      rw [PR.indivisiblePairing_root, ← Int.cast_smul_eq_zsmul K, Int.cast_ofNat]
      exact hη
    have h := hrepr_Θ s
    rw [h2eq, map_zsmul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at h
    have hp := hcoord_pos s
    dsimp only [bInd, Qind, PR] at h
    omega

/-- **Irreducibility of `(P_{\overline{Φ}})_{\mathrm{ind}}`
(`thm:restricted-root-system-structure` (2c))**: when `P` is an irreducible root system and
`Δ₁ ≠ ∅`, `(P.restrictedRootPairing hnorm).indivisiblePairing` is irreducible. -/
theorem isIrreducible_indivisible_restrictedRootPairing [P.IsRootSystem] [Nonempty ι] {σ : P.Aut}
    (hnorm : P.IsNormalInvolution σ) (hsplit : b.IsSplitInvolution σ)
    (hne : (b.splitSimpleSet σ).Nonempty) :
    (P.restrictedRootPairing hnorm).indivisiblePairing.IsIrreducible := by
  let PR := P.restrictedRootPairing hnorm
  let Qind := PR.indivisiblePairing
  let bInd := b.restrictedSimpleBase hnorm hsplit
  let : Fintype PR.indivisibleRoots := Fintype.ofFinite _
  let := invertibleOfNonzero (two_ne_zero' K)
  have hconn : (TauCeti.diagramGraph bInd.cartanMatrix).Connected := by
    have ⟨i₀, hi₀⟩ := hne
    have hv₀_mem : P.restrictedRoot σ i₀ ∈ P.restrictedRootSet σ :=
      mem_restrictedRootSet_iff.mpr
        ⟨i₀, P.mem_nonFixedRoots.mpr (b.mem_splitSimpleSet.mp hi₀).2, rfl⟩
    let v₀ : bInd.support :=
      ⟨⟨⟨P.restrictedRoot σ i₀, hv₀_mem⟩,
        PR.mem_indivisibleRoots.mpr (b.isIndivisibleRoot_of_mem_restrictedSimpleSet hnorm hsplit
          (by rw [restrictedSimpleSet_def]; exact ⟨i₀, hi₀, rfl⟩))⟩,
        (b.mem_support_restrictedSimpleBase hnorm hsplit _).mpr
          (by change P.restrictedRoot σ i₀ ∈ b.restrictedSimpleSet σ
              rw [restrictedSimpleSet_def]; exact ⟨i₀, hi₀, rfl⟩)⟩
    have : Nonempty bInd.support := ⟨v₀⟩
    let G := TauCeti.diagramGraph bInd.cartanMatrix
    let C : Set bInd.support := {s | G.Reachable v₀ s}
    have hsupp_dich : ∀ u : PR.indivisibleRoots,
        (∀ s : bInd.support, s ∉ C → bInd.toWeightBasisInt.repr (Qind.rootSpanMem ℤ u) s = 0) ∨
        (∀ s : bInd.support, s ∈ C → bInd.toWeightBasisInt.repr (Qind.rootSpanMem ℤ u) s = 0) := by
      intro u
      refine bInd.induction_simple_reflect u
        (p := fun u ↦
          (∀ s : bInd.support, s ∉ C → bInd.toWeightBasisInt.repr (Qind.rootSpanMem ℤ u) s = 0) ∨
          (∀ s : bInd.support, s ∈ C → bInd.toWeightBasisInt.repr (Qind.rootSpanMem ℤ u) s = 0))
        (fun s hs ↦ ?_) (fun x s ih hs ↦ ?_)
      · have hrepr : bInd.toWeightBasisInt.repr (Qind.rootSpanMem ℤ s) =
            Finsupp.single ⟨s, hs⟩ 1 := by
          rw [show Qind.rootSpanMem ℤ s = bInd.toWeightBasisInt ⟨s, hs⟩ from
            Subtype.ext (bInd.coe_toWeightBasisInt_apply ⟨s, hs⟩).symm]
          exact bInd.toWeightBasisInt.repr_self _
        by_cases hsC : (⟨s, hs⟩ : bInd.support) ∈ C
        · left; intro t ht; rw [hrepr, Finsupp.single_eq_of_ne (by rintro rfl; exact ht hsC)]
        · right; intro t ht; rw [hrepr, Finsupp.single_eq_of_ne (by rintro rfl; exact hsC ht)]
      · have hrefl : Qind.rootSpanMem ℤ (Qind.reflectionPerm s x) =
            Qind.rootSpanMem ℤ x - Qind.pairingIn ℤ x s • bInd.toWeightBasisInt ⟨s, hs⟩ := by
          apply Subtype.ext
          change Qind.root (Qind.reflectionPerm s x) =
            Qind.root x - Qind.pairingIn ℤ x s •
              (bInd.toWeightBasisInt ⟨s, hs⟩ : P.antiFixedWeightSubmodule σ)
          rw [bInd.coe_toWeightBasisInt_apply, Qind.root_reflectionPerm, reflection_apply,
            root_coroot'_eq_pairing, ← Qind.algebraMap_pairingIn ℤ, algebraMap_int_eq,
            Int.coe_castRingHom, Int.cast_smul_eq_zsmul]
        have hpair_eq : Qind.pairingIn ℤ x s =
            ∑ t : bInd.support,
              bInd.toWeightBasisInt.repr (Qind.rootSpanMem ℤ x) t *
                bInd.cartanMatrix t ⟨s, hs⟩ := by
          apply FaithfulSMul.algebraMap_injective ℤ K
          rw [Qind.algebraMap_pairingIn, ← Qind.root_coroot_eq_pairing]
          have hx_sum := congrArg (Subtype.val : Qind.rootSpan ℤ → P.antiFixedWeightSubmodule σ)
            (bInd.toWeightBasisInt.sum_repr (Qind.rootSpanMem ℤ x))
          rw [Submodule.coe_sum] at hx_sum
          change ∑ t : bInd.support,
              ((bInd.toWeightBasisInt.repr (Qind.rootSpanMem ℤ x) t • bInd.toWeightBasisInt t :
                Qind.rootSpan ℤ) : P.antiFixedWeightSubmodule σ) = Qind.root x at hx_sum
          simp only [AddSubgroupClass.coe_zsmul, bInd.coe_toWeightBasisInt_apply] at hx_sum
          rw [← hx_sum, map_sum, LinearMap.sum_apply, map_sum]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [map_zsmul, LinearMap.smul_apply, Qind.root_coroot_eq_pairing,
            ← Qind.algebraMap_pairingIn ℤ, map_mul, zsmul_eq_mul, Base.cartanMatrix,
            Base.cartanMatrixIn_def, algebraMap_int_eq, Int.coe_castRingHom]
        have hcart_zero : ∀ a b' : bInd.support, a ∈ C → b' ∉ C → bInd.cartanMatrix a b' = 0 := by
          intro a b' ha hb'
          by_contra hne0
          have hadj : G.Adj a b' := TauCeti.diagramGraph_adj.mpr
            ⟨fun e ↦ hb' (e ▸ ha), hne0,
              fun h0 ↦ hne0 (bInd.cartanMatrix_apply_eq_zero_iff_symm.mpr h0)⟩
          exact hb' (ha.trans hadj.reachable)
        have hcart_zero' : ∀ a b' : bInd.support, a ∉ C → b' ∈ C → bInd.cartanMatrix a b' = 0 := by
          intro a b' ha hb'
          by_contra hne0
          have hadj : G.Adj b' a := TauCeti.diagramGraph_adj.mpr
            ⟨fun e ↦ ha (e ▸ hb'),
              fun h0 ↦ hne0 (bInd.cartanMatrix_apply_eq_zero_iff_symm.mp h0), hne0⟩
          exact ha (hb'.trans hadj.reachable)
        rcases ih with hC | hCc
        · left
          by_cases hsC : (⟨s, hs⟩ : bInd.support) ∈ C
          · intro t ht
            rw [hrefl, map_sub, map_zsmul, bInd.toWeightBasisInt.repr_self, Finsupp.coe_sub,
              Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply, hC t ht,
              Finsupp.single_eq_of_ne (by rintro rfl; exact ht hsC), smul_zero, sub_zero]
          · have hp0 : Qind.pairingIn ℤ x s = 0 := by
              rw [hpair_eq]
              refine Finset.sum_eq_zero fun t _ ↦ ?_
              by_cases htC : t ∈ C
              · rw [hcart_zero t ⟨s, hs⟩ htC hsC, mul_zero]
              · rw [hC t htC, zero_mul]
            intro t ht
            rw [hrefl, hp0, zero_smul, sub_zero]
            exact hC t ht
        · right
          by_cases hsC : (⟨s, hs⟩ : bInd.support) ∈ C
          · have hp0 : Qind.pairingIn ℤ x s = 0 := by
              rw [hpair_eq]
              refine Finset.sum_eq_zero fun t _ ↦ ?_
              by_cases htC : t ∈ C
              · rw [hCc t htC, zero_mul]
              · rw [hcart_zero' t ⟨s, hs⟩ htC hsC, mul_zero]
            intro t ht
            rw [hrefl, hp0, zero_smul, sub_zero]
            exact hCc t ht
          · intro t ht
            rw [hrefl, map_sub, map_zsmul, bInd.toWeightBasisInt.repr_self, Finsupp.coe_sub,
              Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply, hCc t ht,
              Finsupp.single_eq_of_ne (by rintro rfl; exact hsC ht), smul_zero, sub_zero]
    obtain ⟨u, hu_pos⟩ := b.exists_pos_coords_restrictedRoot_highestRoot hnorm hsplit hne
    have hall : ∀ s : bInd.support, s ∈ C := by
      rcases hsupp_dich u with hC | hCc
      · intro s
        by_contra hs
        have h0 := hC s hs
        have hp := hu_pos s
        dsimp only [bInd, Qind, PR] at h0
        omega
      · exfalso
        have h0 := hCc v₀ (SimpleGraph.Reachable.refl v₀)
        have hp := hu_pos v₀
        dsimp only [bInd, Qind, PR] at h0
        omega
    exact ⟨fun s t ↦ (hall s).symm.trans (hall t)⟩
  exact RootPairing.isIrreducible_of_connected_diagramGraph_cartanMatrix bInd hconn

/-- **Irreducibility of `P_{\overline{Φ}}` (`thm:restricted-root-system-structure` (2c))**: when
`P` is an irreducible root system and `Δ₁ ≠ ∅`, `P.restrictedRootPairing hnorm` is irreducible. -/
theorem isIrreducible_restrictedRootPairing [P.IsRootSystem] [Nonempty ι] {σ : P.Aut}
    (hnorm : P.IsNormalInvolution σ) (hsplit : b.IsSplitInvolution σ)
    (hne : (b.splitSimpleSet σ).Nonempty) :
    (P.restrictedRootPairing hnorm).IsIrreducible := by
  let PR := P.restrictedRootPairing hnorm
  have hInd := b.isIrreducible_indivisible_restrictedRootPairing hnorm hsplit hne
  refine ⟨hInd.nontrivial, hInd.nontrivial', fun q hq hne_bot ↦ ?_, fun q hq hne_bot ↦ ?_⟩
  · refine hInd.eq_top_of_invtSubmodule_reflection q (fun i ↦ ?_) hne_bot
    rw [PR.indivisiblePairing_reflection]
    exact hq i.1
  · refine hInd.eq_top_of_invtSubmodule_coreflection q (fun i ↦ ?_) hne_bot
    rw [PR.indivisiblePairing_coreflection]
    exact hq i.1

/-- **Irreducibility of `(P_{\overline{Φ}})_{\mathrm{unm}}`
(`thm:restricted-root-system-structure` (2c))**: when `P` is an irreducible root system and
`Δ₁ ≠ ∅`, `(P.restrictedRootPairing hnorm).unmultipliablePairing` is irreducible. -/
theorem isIrreducible_unmultipliable_restrictedRootPairing [P.IsRootSystem] [Nonempty ι]
    {σ : P.Aut} (hnorm : P.IsNormalInvolution σ) (hsplit : b.IsSplitInvolution σ)
    (hne : (b.splitSimpleSet σ).Nonempty) :
    (P.restrictedRootPairing hnorm).unmultipliablePairing.IsIrreducible := by
  let PR := P.restrictedRootPairing hnorm
  have hPR := b.isIrreducible_restrictedRootPairing hnorm hsplit hne
  refine ⟨hPR.nontrivial, hPR.nontrivial', fun q hq hne_bot ↦ ?_, fun q hq hne_bot ↦ ?_⟩
  · refine hPR.eq_top_of_invtSubmodule_reflection q (fun i ↦ ?_) hne_bot
    have hmem : PR.reflection i ∈ range PR.unmultipliablePairing.reflection := by
      rw [PR.range_reflection_unmultipliablePairing]; exact ⟨i, rfl⟩
    obtain ⟨u, hu⟩ := hmem
    exact hu ▸ hq u
  · refine hPR.eq_top_of_invtSubmodule_coreflection q (fun i ↦ ?_) hne_bot
    by_cases hi : PR.IsUnmultipliableRoot i
    · have h1 := hq ⟨i, PR.mem_unmultipliableRoots.mpr hi⟩
      rwa [PR.unmultipliablePairing_coreflection] at h1
    · obtain ⟨j, hj⟩ := (PR.isMultipliableRoot_iff).mp ((PR.not_isUnmultipliableRoot_iff).mp hi)
      have hj_unm : PR.IsUnmultipliableRoot j := PR.isUnmultipliableRoot_of_root_eq_two_smul hj
      have h1 := hq ⟨j, PR.mem_unmultipliableRoots.mpr hj_unm⟩
      rw [PR.unmultipliablePairing_coreflection, PR.coreflection_eq_of_root_eq_two_smul hj] at h1
      exact h1

/-- `P.restrictedRoot σ b.highestRoot` is unmultipliable in `P.restrictedRootPairing hnorm`. -/
theorem isUnmultipliableRoot_restrictedRoot_highestRoot [Nonempty ι] {σ : P.Aut}
    (hnorm : P.IsNormalInvolution σ) (hsplit : b.IsSplitInvolution σ)
    (hne : (b.splitSimpleSet σ).Nonempty) :
    (P.restrictedRootPairing hnorm).IsUnmultipliableRoot
      ⟨P.restrictedRoot σ b.highestRoot,
        mem_restrictedRootSet_iff.mpr
          ⟨b.highestRoot, b.highestRoot_mem_nonFixedRoots hsplit hne, rfl⟩⟩ := by
  let PR := P.restrictedRootPairing hnorm
  have hΘ_nf := b.highestRoot_mem_nonFixedRoots hsplit hne
  rw [PR.isUnmultipliableRoot_iff]
  intro w hw
  have hw_val : w.1 = (2 : K) • P.restrictedRoot σ b.highestRoot := by
    have h1 := congrArg Subtype.val hw
    dsimp only [PR] at h1
    rwa [P.coe_restrictedRootPairing_root hnorm, SetLike.val_smul,
      P.coe_restrictedRootPairing_root hnorm] at h1
  have hsub := b.restrictedRoot_highestRoot_sub_mem w.2
  rw [hw_val, show P.restrictedRoot σ b.highestRoot - (2 : K) • P.restrictedRoot σ b.highestRoot =
    -P.restrictedRoot σ b.highestRoot by module] at hsub
  have hpos := (b.restrictedRoot_mem_or_neg_mem_closure σ b.highestRoot).1 b.isPos_highestRoot
  have h0 := b.eq_zero_of_mem_closure_restrictedSimpleSet_and_neg hsplit hpos hsub
  exact (P.mem_nonFixedRoots.mp hΘ_nf)
    (P.mem_fixedRoots.mp ((P.restrictedRoot_eq_zero_iff σ _).mp h0))

/-- **Identification of the highest root of `((P_{\overline{Φ}})_{\mathrm{unm}}, \widehat{B})`
(`thm:restricted-root-system-structure` (2c))**: the unmultipliable index representing `Θ̄` equals
`(b.unmultipliableSimpleBase hnorm hsplit).highestRoot`. -/
theorem highestRoot_unmultipliableSimpleBase_eq [P.IsRootSystem] [Nonempty ι] {σ : P.Aut}
    (hnorm : P.IsNormalInvolution σ) (hsplit : b.IsSplitInvolution σ)
    (hne : (b.splitSimpleSet σ).Nonempty) :
    let PR := P.restrictedRootPairing hnorm
    let := b.isIrreducible_unmultipliable_restrictedRootPairing hnorm hsplit hne
    have : Nonempty PR.unmultipliableRoots :=
      ⟨⟨⟨P.restrictedRoot σ b.highestRoot,
          mem_restrictedRootSet_iff.mpr
            ⟨b.highestRoot, b.highestRoot_mem_nonFixedRoots hsplit hne, rfl⟩⟩,
        PR.mem_unmultipliableRoots.mpr
          (b.isUnmultipliableRoot_restrictedRoot_highestRoot hnorm hsplit hne)⟩⟩
    ((b.unmultipliableSimpleBase hnorm hsplit).highestRoot : PR.unmultipliableRoots).1.1 =
      P.restrictedRoot σ b.highestRoot := by
  let PR := P.restrictedRootPairing hnorm
  let Qunm := PR.unmultipliablePairing
  let bUnm := b.unmultipliableSimpleBase hnorm hsplit
  have := b.isIrreducible_unmultipliable_restrictedRootPairing hnorm hsplit hne
  have hΘ_nf := b.highestRoot_mem_nonFixedRoots hsplit hne
  have hΘ_mem : P.restrictedRoot σ b.highestRoot ∈ P.restrictedRootSet σ :=
    mem_restrictedRootSet_iff.mpr ⟨b.highestRoot, hΘ_nf, rfl⟩
  let Θu : PR.unmultipliableRoots :=
    ⟨⟨P.restrictedRoot σ b.highestRoot, hΘ_mem⟩,
      PR.mem_unmultipliableRoots.mpr
        (b.isUnmultipliableRoot_restrictedRoot_highestRoot hnorm hsplit hne)⟩
  have : Nonempty PR.unmultipliableRoots := ⟨Θu⟩
  have hsub_in : ∀ x ∈ AddSubmonoid.closure (Qunm.root '' (bUnm.support : Set _)),
      x.1 ∈ AddSubmonoid.closure (b.restrictedSimpleSet σ) := fun x hx ↦ by
    refine AddSubmonoid.closure_induction (fun y hy ↦ ?_) (by simp)
      (fun y z _ _ hy hz ↦ add_mem hy hz) hx
    obtain ⟨u, hu, rfl⟩ := hy
    obtain ⟨v, rfl⟩ := (b.mem_support_unmultipliableSimpleBase hnorm hsplit u).mp hu
    rw [b.unmultipliableSimpleMap_root hnorm hsplit v]
    have hv_mem : v.1.1.1 ∈ b.restrictedSimpleSet σ :=
      (b.mem_support_restrictedSimpleBase hnorm hsplit v.1).mp v.2
    split_ifs
    · rw [SetLike.val_smul, P.coe_restrictedRootPairing_root hnorm, two_smul]
      exact add_mem (AddSubmonoid.subset_closure hv_mem) (AddSubmonoid.subset_closure hv_mem)
    · rw [P.coe_restrictedRootPairing_root hnorm]
      exact AddSubmonoid.subset_closure hv_mem
  have h1 := bUnm.root_highestRoot_sub_mem_posRootCone Θu
  have h1_cl : (Qunm.root bUnm.highestRoot - Qunm.root Θu).1 ∈
      AddSubmonoid.closure (b.restrictedSimpleSet σ) := by
    obtain ⟨f, hf⟩ := (TauCeti.mem_posRootCone Qunm bUnm).mp h1
    refine hsub_in _ ?_
    rw [hf]
    exact sum_mem fun u hu ↦
      nsmul_mem (AddSubmonoid.subset_closure
        (show Qunm.root u ∈ Qunm.root '' (bUnm.support : Set _) from ⟨u, hu, rfl⟩)) _
  have hval_diff : (Qunm.root bUnm.highestRoot - Qunm.root Θu).1 =
      bUnm.highestRoot.1.1 - P.restrictedRoot σ b.highestRoot := by
    rw [Submodule.coe_sub, PR.unmultipliablePairing_root, PR.unmultipliablePairing_root,
      P.coe_restrictedRootPairing_root hnorm, P.coe_restrictedRootPairing_root hnorm]
  have h2_cl : -(Qunm.root bUnm.highestRoot - Qunm.root Θu).1 ∈
      AddSubmonoid.closure (b.restrictedSimpleSet σ) := by
    rw [hval_diff, neg_sub]
    exact b.restrictedRoot_highestRoot_sub_mem bUnm.highestRoot.1.2
  have h0 := b.eq_zero_of_mem_closure_restrictedSimpleSet_and_neg hsplit h1_cl h2_cl
  rw [hval_diff] at h0
  exact sub_eq_zero.mp h0

end Irreducibility

/-! ### 2. Longest-Element Commutation and Opposition (3) -/

section LongestElement

/-- **Longest-element commutation (`thm:restricted-root-system-structure` (3))**: under a split
normal root involution `σ` relative to `b`, the longest element `w₀ ∈ W(P)` commutes with `σ` in
`P.Aut`. -/
theorem commute_longestElement [P.IsRootSystem] {σ : P.Aut}
    (hnorm : P.IsNormalInvolution σ) (hsplit : b.IsSplitInvolution σ) :
    Commute (TauCeti.longestElement P b : P.Aut) σ := by
  classical
  obtain ⟨hinv, _⟩ := (P.isNormalInvolution_def σ).mp hnorm
  let PR := P.restrictedRootPairing hnorm
  let Qind := PR.indivisiblePairing
  let bInd := b.restrictedSimpleBase hnorm hsplit
  let wInd := TauCeti.longestElement Qind bInd
  -- Step 1: lift `wInd ∈ Qind.weylGroup` to a `σ`-commuting element `u ∈ P.weylGroup`.
  have hlift : ∀ g : Qind.weylGroup,
      ∃ u : P.weylGroup, Commute (u : P.Aut) σ ∧
        ∀ z : P.antiFixedWeightSubmodule σ, u • z.1 = (g • z).1 := by
    rintro ⟨g, hg⟩
    induction hg using weylGroup.induction with
    | mem v =>
      obtain ⟨i, hi_nf, hi_eq⟩ := mem_restrictedRootSet_iff.mp v.1.2
      obtain ⟨⟨w, _, hcomm, hw_smul⟩, _⟩ :=
        P.exists_weylGroup_commute_and_smul_restricted hnorm hi_nf
      refine ⟨w, hcomm, fun z ↦ ?_⟩
      rw [hw_smul z.1 z.2]
      change z.1 - P.toLinearMap z.1 (P.restrictedCoroot σ i) • P.restrictedRoot σ i =
        ((Qind.reflection v) z).1
      rw [reflection_apply, Submodule.coe_sub, SetLike.val_smul, PR.indivisiblePairing_root,
        coe_restrictedRootPairing_root, hi_eq]
      congr 2
      change P.toLinearMap z.1 (P.restrictedCoroot σ i) = Qind.toLinearMap z (Qind.coroot v)
      rw [PR.indivisiblePairing_toLinearMap, PR.indivisiblePairing_coroot,
        restrictedRootPairing_toLinearMap_apply,
        P.coe_restrictedRootPairing_coroot_of_eq hnorm v.1 hi_nf hi_eq]
    | one =>
      exact ⟨1, Commute.one_left σ, fun z ↦ by simp⟩
    | mul g₁ g₂ hg₁ hg₂ ih₁ ih₂ =>
      obtain ⟨u₁, hc₁, hs₁⟩ := ih₁
      obtain ⟨u₂, hc₂, hs₂⟩ := ih₂
      refine ⟨u₁ * u₂, hc₁.mul_left hc₂, fun z ↦ ?_⟩
      let g₁' : Qind.weylGroup := ⟨g₁, hg₁⟩
      let g₂' : Qind.weylGroup := ⟨g₂, hg₂⟩
      change (u₁ * u₂) • z.1 = ((g₁' * g₂') • z).1
      rw [mul_smul, mul_smul, hs₂ z, hs₁ (g₂' • z)]
  obtain ⟨u, hu_comm, hu_smul⟩ := hlift wInd
  -- Step 2: factor `u⁻¹ = wL * r` via `W_{Δ₀}` and set `v := r⁻¹ * w_{0, Δ₀}`.
  let J := b.compactSimpleSubtype σ
  obtain ⟨⟨wL, r⟩, ⟨hwL, hr_min, hu_eq⟩, -⟩ :=
    b.existsUnique_mem_parabolic_mul_isMinimalRightCosetRep J u⁻¹
  let w0J := b.leviLongestElement J
  let v : P.weylGroup := r⁻¹ * w0J
  have hwL_comm : Commute (wL : P.Aut) σ := b.commute_parabolic_compact hwL
  have hw0J_comm : Commute (w0J : P.Aut) σ :=
    b.commute_parabolic_compact (b.leviLongestElement_mem_parabolic J)
  have hr_comm : Commute (r : P.Aut) σ := by
    have hr_eq : r = wL⁻¹ * u⁻¹ := by rw [hu_eq, inv_mul_cancel_left]
    rw [hr_eq, Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_inv]
    exact hwL_comm.inv_left.mul_left hu_comm.inv_left
  have hv_comm : Commute (v : P.Aut) σ := by
    dsimp only [v]; rw [Subgroup.coe_mul, Subgroup.coe_inv]
    exact hr_comm.inv_left.mul_left hw0J_comm
  -- Step 3: show `inversions P b v = posRoots P b`, forcing `v = longestElement P b`.
  have hv_eq : v = TauCeti.longestElement P b := by
    refine b.eq_of_inversions_eq ?_
    rw [TauCeti.inversions_longestElement]
    ext j
    rw [TauCeti.mem_inversions, TauCeti.mem_posRoots]
    refine ⟨fun hj ↦ hj.1, fun hj_pos ↦ ⟨hj_pos, ?_⟩⟩
    have hdisj := b.leviPosRoots_union_unipotentRadicalRoots J
    have hj_mem : j ∈ b.leviPosRoots J ∪ b.unipotentRadicalRoots J := by
      rw [hdisj, TauCeti.mem_posRoots]; exact hj_pos
    rcases hj_mem with hj_levi | hj_unip
    · have hw0j_inv : j ∈ TauCeti.inversions P b w0J := by
        rw [b.inversions_leviLongestElement J]; exact hj_levi
      have hw0j_neg : ¬ b.IsPos (P.weylGroupToPerm w0J j) :=
        ((TauCeti.mem_inversions P b w0J j).mp hw0j_inv).2
      let := P.indexNeg
      have hneg_pos : b.IsPos (-(P.weylGroupToPerm w0J j)) :=
        (IsPos.neg_iff_not b _).mpr hw0j_neg
      have hneg_levi : -(P.weylGroupToPerm w0J j) ∈ b.leviPosRoots J := by
        rw [b.mem_leviPosRoots]
        refine ⟨hneg_pos, ?_⟩
        have heq_img : Subtype.val '' J = b.compactSimpleSet σ := by
          ext x; simp [J, b.mem_compactSimpleSubtype, b.mem_compactSimpleSet, and_comm]
        rw [heq_img]
        have hj_fix : σ.indexEquiv j = j := by
          have hj_l : j ∈ P.leviSet (b.compactSimpleSet σ) := by
            rw [← heq_img]; exact (b.mem_leviPosRoots.mp hj_levi).2
          rw [← (b.fixedRoots_eq_leviSet_and_not_isPos_of_isSplitInvolution hsplit).1] at hj_l
          exact P.mem_fixedRoots.mp hj_l
        have hw0j_fix : σ.indexEquiv (P.weylGroupToPerm w0J j) = P.weylGroupToPerm w0J j := by
          change (σ * (w0J : P.Aut)).indexEquiv j = _
          rw [← hw0J_comm.eq]
          change P.weylGroupToPerm w0J (σ.indexEquiv j) = _
          rw [hj_fix]
        have hw0j_l : P.weylGroupToPerm w0J j ∈ P.leviSet (b.compactSimpleSet σ) := by
          rw [← (b.fixedRoots_eq_leviSet_and_not_isPos_of_isSplitInvolution hsplit).1]
          exact P.mem_fixedRoots.mpr hw0j_fix
        rw [P.mem_leviSet_iff, P.root_neg_index]
        exact neg_mem (P.mem_leviSet_iff.mp hw0j_l)
      have hr_pos : b.IsPos (P.weylGroupToPerm r⁻¹ (-(P.weylGroupToPerm w0J j))) := by
        have hmin_inv := (b.isMinimalRightCosetRep_iff_pos).mp hr_min
        have hspan_pos : P.root (-(P.weylGroupToPerm w0J j)) ∈
            AddSubmonoid.closure (P.root '' (Subtype.val '' J)) := by
          have hsubJ : Subtype.val '' J ⊆ (b.support : Set ι) := by
            rintro _ ⟨k, _, rfl⟩; exact k.2
          have hmem_l : -(P.weylGroupToPerm w0J j) ∈ P.leviSet (Subtype.val '' J) :=
            (b.mem_leviPosRoots.mp hneg_levi).2
          rcases (b.mem_leviSet_iff_mem_closure_or_neg_mem hsubJ).mp hmem_l with h | hneg'
          · exact h
          · exfalso
            have hneg_cl : P.root (-(-(P.weylGroupToPerm w0J j))) ∈
                AddSubmonoid.closure (P.root '' (b.support : Set ι)) := by
              rw [P.root_neg_index]
              exact AddSubmonoid.closure_mono (image_mono hsubJ) hneg'
            exact (IsPos.neg_iff_not b _).mp (isPos_of_mem_closure_root b hneg_cl) hneg_pos
        refine isPos_of_mem_closure_root b ?_
        rw [← P.weylGroup_apply_root]
        refine AddSubmonoid.closure_induction (fun x hx ↦ ?_) (by simp)
          (fun x y _ _ hx hy ↦ by rw [smul_add]; exact add_mem hx hy) hspan_pos
        obtain ⟨k, ⟨k', hk', rfl⟩, rfl⟩ := hx
        rw [P.weylGroup_apply_root]
        exact mem_closure_root_of_isPos b ((TauCeti.mem_posRoots P b _).mp (hmin_inv k' hk'))
      have hneg_v : P.weylGroupToPerm v j =
          -(P.weylGroupToPerm r⁻¹ (-(P.weylGroupToPerm w0J j))) := by
        dsimp only [v]
        rw [map_mul, Equiv.Perm.mul_apply]
        apply P.root.injective
        simp only [P.root_neg_index, ← P.weylGroup_apply_root, smul_neg, neg_neg]
      rw [hneg_v]
      exact (IsPos.neg_iff_not b _).mp (by simpa using hr_pos)
    · have hk_unip : P.weylGroupToPerm w0J j ∈ b.unipotentRadicalRoots J :=
        b.leviLongestElement_mapsTo_unipotentRadicalRoots J hj_unip
      have hm_unip : P.weylGroupToPerm wL (P.weylGroupToPerm w0J j) ∈
          b.unipotentRadicalRoots J :=
        b.mapsTo_unipotentRadicalRoots_of_mem_parabolic hwL hk_unip
      set m := P.weylGroupToPerm wL (P.weylGroupToPerm w0J j)
      have hm_pos : b.IsPos m :=
        (TauCeti.mem_posRoots P b m).mp (b.unipotentRadicalRoots_subset_posRoots J hm_unip)
      have hm_nf : m ∈ P.nonFixedRoots σ := by
        rw [P.mem_nonFixedRoots]
        intro hfix
        have hm_levi : m ∈ P.leviSet (b.compactSimpleSet σ) := by
          rw [← (b.fixedRoots_eq_leviSet_and_not_isPos_of_isSplitInvolution hsplit).1]
          exact P.mem_fixedRoots.mpr hfix
        have hm_in_l : m ∈ b.leviPosRoots J := by
          rw [b.mem_leviPosRoots]
          refine ⟨hm_pos, ?_⟩
          have heq_img : Subtype.val '' J = b.compactSimpleSet σ := by
            ext x; simp [J, b.mem_compactSimpleSubtype, b.mem_compactSimpleSet, and_comm]
          rwa [heq_img]
        exact Set.disjoint_left.mp (b.disjoint_leviPosRoots_unipotentRadicalRoots J)
          hm_in_l hm_unip
      have hv_eq_um : P.weylGroupToPerm v j = P.weylGroupToPerm u m := by
        have hr_inv : r⁻¹ = u * wL := by
          have h1 : u * wL * r = 1 := by rw [mul_assoc, ← hu_eq, mul_inv_cancel]
          exact (eq_inv_of_mul_eq_one_left h1).symm
        dsimp only [v, m]
        rw [hr_inv, map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      rw [hv_eq_um]
      have hcomm_u (k : ι) : σ.indexEquiv (P.weylGroupToPerm u k) =
          P.weylGroupToPerm u (σ.indexEquiv k) := by
        change (σ * (u : P.Aut)).indexEquiv k = ((u : P.Aut) * σ).indexEquiv k
        rw [hu_comm.eq]
      have hum_res : P.restrictedRoot σ (P.weylGroupToPerm u m) = u • P.restrictedRoot σ m := by
        rw [restrictedRoot_def, restrictedRoot_def, smul_sub, hcomm_u]
        simp_rw [← P.weylGroup_apply_root]
      let mv : P.restrictedRootSet σ :=
        ⟨P.restrictedRoot σ m, mem_restrictedRootSet_iff.mpr ⟨m, hm_nf, rfl⟩⟩
      have hpos_mv : P.restrictedRoot σ m ∈ AddSubmonoid.closure (b.restrictedSimpleSet σ) :=
        (b.restrictedRoot_mem_or_neg_mem_closure σ m).1 hm_pos
      have hneg_wInd : -(u • P.restrictedRoot σ m) ∈
          AddSubmonoid.closure (b.restrictedSimpleSet σ) := by
        have hlift_cl : ∀ x : P.antiFixedWeightSubmodule σ,
            x ∈ AddSubmonoid.closure (Qind.root '' (bInd.support : Set _)) →
            x.1 ∈ AddSubmonoid.closure (b.restrictedSimpleSet σ) := fun x hx ↦ by
          refine AddSubmonoid.closure_induction (fun y hy ↦ ?_) (by simp)
            (fun y z _ _ hy hz ↦ add_mem hy hz) hx
          obtain ⟨s, hs, rfl⟩ := hy
          rw [PR.indivisiblePairing_root, P.coe_restrictedRootPairing_root hnorm]
          exact AddSubmonoid.subset_closure
            ((b.mem_support_restrictedSimpleBase hnorm hsplit s).mp hs)
        have hcl_ind : ∀ y : PR.indivisibleRoots,
            y.1.1 ∈ AddSubmonoid.closure (b.restrictedSimpleSet σ) →
            -(wInd • Qind.root y).1 ∈ AddSubmonoid.closure (b.restrictedSimpleSet σ) := by
          intro y hy_cl
          have hy_pos : bInd.IsPos y := by
            rcases bInd.root_mem_or_neg_mem y with h | hneg
            · exact isPos_of_mem_closure_root bInd h
            · exfalso
              have hneg' : -y.1.1 ∈ AddSubmonoid.closure (b.restrictedSimpleSet σ) := by
                have h1 := hlift_cl (-Qind.root y) hneg
                rwa [Submodule.coe_neg, PR.indivisiblePairing_root,
                  P.coe_restrictedRootPairing_root hnorm] at h1
              have h0 := b.eq_zero_of_mem_closure_restrictedSimpleSet_and_neg hsplit hy_cl hneg'
              exact PR.ne_zero y.1 (Subtype.ext (by
                rw [P.coe_restrictedRootPairing_root hnorm]; exact h0))
          have hwy_neg : ¬ bInd.IsPos (Qind.weylGroupToPerm wInd y) := by
            have hinv_y : y ∈ TauCeti.inversions Qind bInd wInd := by
              rw [TauCeti.inversions_longestElement, TauCeti.mem_posRoots]; exact hy_pos
            exact ((TauCeti.mem_inversions Qind bInd wInd y).mp hinv_y).2
          have hwy_cl : -Qind.root (Qind.weylGroupToPerm wInd y) ∈
              AddSubmonoid.closure (Qind.root '' (bInd.support : Set _)) := by
            rcases bInd.root_mem_or_neg_mem (Qind.weylGroupToPerm wInd y) with h | h
            · exact absurd (isPos_of_mem_closure_root bInd h) hwy_neg
            · exact h
          rw [← Qind.weylGroup_apply_root] at hwy_cl
          exact hlift_cl _ hwy_cl
        by_cases hmv_ind : PR.IsIndivisibleRoot mv
        · let y : PR.indivisibleRoots := ⟨mv, PR.mem_indivisibleRoots.mpr hmv_ind⟩
          have h := hcl_ind y hpos_mv
          have hsm : u • mv.1 = (wInd • Qind.root y).1 := by
            have h1 := hu_smul (Qind.root y)
            have h2 : (Qind.root y).1 = mv.1 := by
              rw [PR.indivisiblePairing_root, P.coe_restrictedRootPairing_root hnorm]
            rwa [h2] at h1
          change -(u • mv.1) ∈ AddSubmonoid.closure (b.restrictedSimpleSet σ)
          rwa [hsm]
        · obtain ⟨w, hw⟩ := (PR.isDivisibleRoot_iff).mp ((PR.not_isIndivisibleRoot_iff).mp hmv_ind)
          have hw_ind : PR.IsIndivisibleRoot w := PR.isIndivisibleRoot_of_root_eq_two_smul hw
          let y : PR.indivisibleRoots := ⟨w, PR.mem_indivisibleRoots.mpr hw_ind⟩
          have hw_cl : w.1 ∈ AddSubmonoid.closure (b.restrictedSimpleSet σ) := by
            rcases bInd.root_mem_or_neg_mem y with h | hneg
            · have h1 := hlift_cl (Qind.root y) h
              rwa [PR.indivisiblePairing_root, P.coe_restrictedRootPairing_root hnorm] at h1
            · exfalso
              have hneg_w : -w.1 ∈ AddSubmonoid.closure (b.restrictedSimpleSet σ) := by
                have h1 := hlift_cl (-Qind.root y) hneg
                rwa [Submodule.coe_neg, PR.indivisiblePairing_root,
                  P.coe_restrictedRootPairing_root hnorm] at h1
              have hneg_2w : -(P.restrictedRoot σ m) ∈
                  AddSubmonoid.closure (b.restrictedSimpleSet σ) := by
                have hval : P.restrictedRoot σ m = (2 : K) • w.1 := by
                  have h1 := congrArg Subtype.val hw
                  dsimp only [PR] at h1
                  rw [P.coe_restrictedRootPairing_root hnorm, SetLike.val_smul,
                    P.coe_restrictedRootPairing_root hnorm] at h1
                  exact h1
                rw [hval, show -((2 : K) • w.1) = (-w.1) + (-w.1) by module]
                exact add_mem hneg_w hneg_w
              have h0 := b.eq_zero_of_mem_closure_restrictedSimpleSet_and_neg hsplit
                hpos_mv hneg_2w
              exact (P.mem_nonFixedRoots.mp hm_nf)
                (P.mem_fixedRoots.mp ((P.restrictedRoot_eq_zero_iff σ m).mp h0))
          have h := hcl_ind y hw_cl
          have hsm : u • (Qind.root y).1 = (wInd • Qind.root y).1 := hu_smul (Qind.root y)
          have hval : P.restrictedRoot σ m = (2 : K) • (Qind.root y).1 := by
            have h1 := congrArg Subtype.val hw
            dsimp only [PR] at h1
            rw [PR.indivisiblePairing_root, P.coe_restrictedRootPairing_root hnorm]
            rw [P.coe_restrictedRootPairing_root hnorm, SetLike.val_smul,
              P.coe_restrictedRootPairing_root hnorm] at h1
            exact h1
          rw [hval, smul_comm, two_smul, neg_add, hsm]
          exact add_mem h h
      intro hum_pos
      have hum_cl :=
        (b.restrictedRoot_mem_or_neg_mem_closure σ (P.weylGroupToPerm u m)).1 hum_pos
      rw [hum_res] at hum_cl
      have h0 := b.eq_zero_of_mem_closure_restrictedSimpleSet_and_neg hsplit hum_cl hneg_wInd
      have hum_0 : P.restrictedRoot σ m = 0 := by
        have h1 := congrArg (u⁻¹ • ·) h0
        simpa [inv_smul_smul] using h1
      exact (P.mem_nonFixedRoots.mp hm_nf)
        (P.mem_fixedRoots.mp ((P.restrictedRoot_eq_zero_iff σ m).mp hum_0))
  exact hv_eq ▸ hv_comm

/-- **Opposition stabilizes `Δ₀` (`thm:restricted-root-system-structure` (3))**: under a split
normal root involution `σ` relative to `b`, the opposition involution maps `b.compactSimpleSet σ`
into itself. -/
theorem opposition_mapsTo_compactSimpleSet [P.IsRootSystem] {σ : P.Aut}
    (hnorm : P.IsNormalInvolution σ) (hsplit : b.IsSplitInvolution σ) :
    Set.MapsTo (TauCeti.opposition P b) (b.compactSimpleSet σ) (b.compactSimpleSet σ) := by
  intro k hk
  obtain ⟨hk_supp, hk_fix⟩ := b.mem_compactSimpleSet.mp hk
  rw [b.mem_compactSimpleSet]
  refine ⟨TauCeti.opposition_mem_support P b hk_supp, ?_⟩
  have hcomm := b.commute_longestElement hnorm hsplit
  have hroot : P.root (σ.indexEquiv (TauCeti.opposition P b k)) =
      P.root (TauCeti.opposition P b k) := by
    rw [← Hom.root_weightMap_apply P P _ σ.toHom, TauCeti.root_opposition]
    change σ.weightEquiv (-(TauCeti.longestElement P b • P.root k)) = _
    rw [map_neg]
    have hc : σ.weightEquiv (TauCeti.longestElement P b • P.root k) =
        TauCeti.longestElement P b • σ.weightEquiv (P.root k) := by
      change (σ * (TauCeti.longestElement P b : P.Aut)).weightEquiv (P.root k) =
        ((TauCeti.longestElement P b : P.Aut) * σ).weightEquiv (P.root k)
      rw [hcomm.eq]
    rw [hc, Equiv.weightEquiv_apply, Hom.root_weightMap_apply P P k σ.toHom, hk_fix]
  exact P.root.injective hroot

/-- **`w₀` negates `Θ̄` (`thm:restricted-root-system-structure` (3))**: when `P` is an irreducible
root system and `σ` is a split normal root involution relative to `b`, `w₀ • Θ̄ = -Θ̄`. -/
theorem longestElement_restrictedRoot_highestRoot [P.IsRootSystem] [P.IsIrreducible] [Nonempty ι]
    {σ : P.Aut} (hnorm : P.IsNormalInvolution σ) (hsplit : b.IsSplitInvolution σ) :
    TauCeti.longestElement P b • P.restrictedRoot σ b.highestRoot =
      -P.restrictedRoot σ b.highestRoot := by
  have hcomm := b.commute_longestElement hnorm hsplit
  have hopp_aut : ∀ k ∈ b.support,
      (P.negAut * (TauCeti.longestElement P b : P.Aut)).indexEquiv k ∈ b.support := by
    intro k hk
    have hidx : (P.negAut * (TauCeti.longestElement P b : P.Aut)).indexEquiv k =
        TauCeti.opposition P b k := by
      apply P.root.injective
      rw [TauCeti.root_opposition, ← Hom.root_weightMap_apply P P k _]
      change P.negAut.weightEquiv (TauCeti.longestElement P b • P.root k) = _
      rw [P.negAut_weightEquiv_apply]
    rw [hidx]
    exact TauCeti.opposition_mem_support P b hk
  have hfix_Θ : (P.negAut * (TauCeti.longestElement P b : P.Aut)).indexEquiv b.highestRoot =
      b.highestRoot := b.indexEquiv_highestRoot _ hopp_aut
  have hw0_Θ : TauCeti.longestElement P b • P.root b.highestRoot = -P.root b.highestRoot := by
    have h := congrArg P.root hfix_Θ
    rw [← Hom.root_weightMap_apply P P b.highestRoot _] at h
    change P.negAut.weightEquiv (TauCeti.longestElement P b • P.root b.highestRoot) =
      P.root b.highestRoot at h
    rw [P.negAut_weightEquiv_apply] at h
    exact neg_eq_iff_eq_neg.mp h
  have hcomm_w : ∀ x : M, TauCeti.longestElement P b • σ.weightEquiv x =
      σ.weightEquiv (TauCeti.longestElement P b • x) := fun x ↦ by
    change ((TauCeti.longestElement P b : P.Aut) * σ).weightEquiv x =
      (σ * (TauCeti.longestElement P b : P.Aut)).weightEquiv x
    rw [hcomm.eq]
  rw [restrictedRoot_def, smul_sub, hw0_Θ, ← Hom.root_weightMap_apply P P b.highestRoot σ.toHom]
  change -P.root b.highestRoot -
    TauCeti.longestElement P b • σ.weightEquiv (P.root b.highestRoot) = _
  rw [hcomm_w, hw0_Θ, map_neg]
  abel

end LongestElement

end LongestAndIrreducibility

end Base

end RootPairing
