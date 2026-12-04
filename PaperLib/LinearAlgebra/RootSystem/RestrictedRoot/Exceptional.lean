module

public import PaperLib.LinearAlgebra.RootSystem.RestrictedRoot.Longest
public import TauCeti.LinearAlgebra.RootSystem.FiniteType.Classification
import PaperLib.LinearAlgebra.RootSystem.TitsIndex
import TauCeti.LinearAlgebra.RootSystem.InvariantForm.Hom
import TauCeti.LinearAlgebra.RootSystem.InvariantForm.SquaredLength
import TauCeti.LinearAlgebra.RootSystem.RootLength
import TauCeti.LinearAlgebra.RootSystem.Weyl.Automorphism
import TauCeti.LinearAlgebra.RootSystem.Weyl.BasedAut

/-!
# Weyl-Ascent Negation Criteria, Exceptional Simple Roots, and Satake Characterization

This module formalizes `thm:restricted-root-exceptional-coefficients` (1)–(3a):

* **Weyl-ascent negation criteria (1)**:
  `RootPairing.Base.highestRoot_neg_iff_exists_isLongRoot_neg` and
  `RootPairing.Base.highestShortRoot_neg_iff_exists_isShortRoot_neg` characterize `σ(Θ) = -Θ`
  and `σ(θ) = -θ` via the existence of a negated long or short root.
* **Exceptional simple roots (2a–2b)**:
  `RootPairing.Base.IsExceptionalSimpleRoot.pairingIn_eq_one`,
  `RootPairing.Base.IsExceptionalSimpleRoot.root_ne_neg`,
  `RootPairing.Base.IsExceptionalSimpleRoot.two_smul_restrictedRoot_mem`,
  `RootPairing.Base.IsExceptionalSimpleRoot.satakeDiagramAut`,
  `RootPairing.Base.not_isReduced_of_isExceptionalInvolution`,
  `RootPairing.Base.unique_isMultipliableRoot_restrictedSimpleBase`,
  `RootPairing.Base.IsExceptionalSimpleRoot.eq_or_eq_satakeDiagramAut`, and
  `RootPairing.Base.isExceptionalInvolution_iff_satakeDiagramAut_ne_of_two_smul_mem`.
* **Satake exceptional characterization (3a)**:
  `RootPairing.Base.isExceptionalInvolution_tfae_of_not_isReduced` and
  `RootPairing.Base.isExceptionalInvolution_iff_isSimplyLaced_and_not_isReduced`.

(Unit coefficients `(3b)` are proved in
`PaperLib.LinearAlgebra.RootSystem.RestrictedRoot.Coefficients`.)
-/

public section

open Function Module Set Submodule
open scoped IsDomain

noncomputable section

namespace RootPairing

namespace Base

/-! ### 1. Weyl-Ascent Negation Criteria (`thm:restricted-root-exceptional-coefficients` (1)) -/

section WeylAscentNegation

variable {ι K M N S : Type*} [Field K] [CharZero K] [Finite ι] [Nonempty ι]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {P : RootPairing ι K M N} [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible]
  (b : P.Base) [CommRing S] [LinearOrder S] [IsStrictOrderedRing S] [Algebra S K]
  [FaithfulSMul S K] [Module S M] [IsScalarTower S K M] [P.IsValuedIn S]

omit [Finite ι] [Nonempty ι] [P.IsReduced] [P.IsIrreducible] in
private lemma pairingIn_neg_left (P : RootPairing ι K M N) [P.IsCrystallographic] (i k : ι) :
    let := P.indexNeg
    P.pairingIn ℤ (-i) k = -P.pairingIn ℤ i k := by
  let := P.indexNeg
  apply Int.cast_injective (α := K)
  simp only [Int.cast_neg, ← Int.coe_castRingHom, ← algebraMap_int_eq, P.algebraMap_pairingIn,
    ← P.root_coroot_eq_pairing, P.root_neg_index, map_neg, LinearMap.neg_apply]

omit [Nonempty ι] [P.IsReduced] [P.IsIrreducible] [IsStrictOrderedRing S] in
private lemma exists_dominant_neg {σ : P.Aut} (hnorm : P.IsNormalInvolution σ)
    (hsplit : b.IsSplitInvolution σ) (B : P.RootPositiveForm S) {i : ι}
    (hi_neg : P.root (σ.indexEquiv i) = -P.root i) :
    ∃ j : ι, (∀ k ∈ b.support, 0 ≤ P.pairingIn ℤ j k) ∧
      B.rootLength j = B.rootLength i ∧ P.root (σ.indexEquiv j) = -P.root j := by
  classical
  have : HasUniqueDiv M := .of_isTorsionFree K M
  have : HasUniqueDiv N := .of_isTorsionFree K N
  let := P.indexNeg
  let T : Set ι := {j | B.rootLength j = B.rootLength i ∧ P.root (σ.indexEquiv j) = -P.root j}
  obtain ⟨j, ⟨hj_len, hj_neg⟩, hj_max⟩ :=
    Set.exists_max_image T b.height T.toFinite ⟨i, rfl, hi_neg⟩
  refine ⟨j, fun k hk ↦ ?_, hj_len, hj_neg⟩
  by_contra! hk_lt
  have hk_nf : k ∈ P.nonFixedRoots σ := by
    rw [P.mem_nonFixedRoots]
    intro hfix
    have hp : P.pairingIn ℤ j k = -P.pairingIn ℤ j k := by
      calc P.pairingIn ℤ j k
          = P.pairingIn ℤ (σ.indexEquiv j) (σ.indexEquiv k) :=
            (Hom.pairingIn_indexEquiv σ.toHom ℤ j k).symm
        _ = P.pairingIn ℤ (-j) k := by
            have hj' : σ.indexEquiv j = -j := P.root.injective (by rw [hj_neg, P.root_neg_index])
            rw [hj', hfix]
        _ = -P.pairingIn ℤ j k := pairingIn_neg_left P j k
    omega
  obtain ⟨⟨w, -, hcomm, hw_smul⟩, -⟩ := P.exists_weylGroup_commute_and_smul_restricted hnorm hk_nf
  have hj_anti : P.root j ∈ P.antiFixedWeightSubmodule σ := by
    rw [P.mem_antiFixedWeightSubmodule, Equiv.weightEquiv_apply,
      Hom.root_weightMap_apply P P j σ.toHom, hj_neg]
  have hj'_neg : P.root (σ.indexEquiv (P.weylGroupToPerm w j)) =
      -P.root (P.weylGroupToPerm w j) := by
    have hc : σ.indexEquiv (P.weylGroupToPerm w j) = P.weylGroupToPerm w (σ.indexEquiv j) := by
      change (σ * (w : P.Aut)).indexEquiv j = ((w : P.Aut) * σ).indexEquiv j
      rw [hcomm.eq]
    rw [hc, ← P.weylGroup_apply_root, ← P.weylGroup_apply_root, hj_neg, smul_neg]
  have hj'_len : B.rootLength (P.weylGroupToPerm w j) = B.rootLength i := by
    rw [P.rootLength_weylGroupToPerm, hj_len]
  have hpair_eq (u : ι) : P.pairingIn ℤ j (σ.indexEquiv u) = -P.pairingIn ℤ j u := by
    have h1 := Hom.pairingIn_indexEquiv σ.toHom ℤ j (σ.indexEquiv u)
    rw [((b.isSplitInvolution_def σ).mp hsplit).1.indexEquiv_apply_self] at h1
    have hj' : σ.indexEquiv j = -j := P.root.injective (by rw [hj_neg, P.root_neg_index])
    rw [hj', pairingIn_neg_left P j u] at h1
    exact h1.symm
  obtain ⟨f, -, -, hf⟩ := b.exists_root_eq_sum_int j
  obtain ⟨g, -, -, hg⟩ := b.exists_root_eq_sum_int (σ.indexEquiv k)
  have hk_neg_pos : ¬ b.IsPos (σ.indexEquiv k) :=
    (b.fixedRoots_eq_leviSet_and_not_isPos_of_isSplitInvolution hsplit).2 k
      (b.isPos_of_mem_support hk) hk_nf
  have hht_σk : b.height (σ.indexEquiv k) ≤ -1 := by
    have hlt := (b.isPos_iff).not.mp hk_neg_pos
    have hne0 := b.height_ne_zero (σ.indexEquiv k)
    omega
  have hht_lt : b.height j < b.height (P.weylGroupToPerm w j) := by
    have hsm := hw_smul (P.root j) hj_anti
    rw [P.weylGroup_apply_root] at hsm
    rcases P.trichotomy_of_isNormalInvolution hnorm hk_nf with ⟨hk_neg, _⟩ | ⟨_, hk0⟩ | ⟨_, hk1⟩
    · have hcor := P.restrictedCoroot_of_root_neg hk_neg
      have hrt : P.restrictedRoot σ k = (2 : K) • P.root k := by
        rw [restrictedRoot_def, hk_neg, sub_neg_eq_add, two_smul]
      rw [hcor, hrt, map_smul, root_coroot_eq_pairing,
        ← P.algebraMap_pairingIn ℤ, algebraMap_int_eq, Int.coe_castRingHom, smul_eq_mul,
        smul_smul] at hsm
      have hcoef : ((2 : K)⁻¹ * (P.pairingIn ℤ j k : K)) * (2 : K) = (P.pairingIn ℤ j k : K) := by
        ring
      rw [hcoef, Int.cast_smul_eq_zsmul] at hsm
      have hw_eq : P.root (P.weylGroupToPerm w j) =
          ∑ s ∈ b.support, (f s + if s = k then -P.pairingIn ℤ j k else 0) • P.root s := by
        rw [hsm, hf, Finset.sum_congr rfl fun s _ ↦ add_zsmul _ _ _, Finset.sum_add_distrib]
        have hsing : ∑ s ∈ b.support, (if s = k then -P.pairingIn ℤ j k else 0) • P.root s =
            -P.pairingIn ℤ j k • P.root k := by
          simp [Finset.sum_ite_eq', hk]
        rw [hsing, sub_eq_add_neg, ← neg_smul]
      rw [b.height_eq_sum hw_eq, Finset.sum_add_distrib, ← b.height_eq_sum hf,
        Finset.sum_ite_eq']
      simp [hk]; omega
    · have hcor := P.restrictedCoroot_of_pairingIn_zero hk0
      rw [hcor, restrictedRoot_def, map_smul, map_sub,
        root_coroot_eq_pairing, root_coroot_eq_pairing, ← P.algebraMap_pairingIn ℤ,
        ← P.algebraMap_pairingIn ℤ, hpair_eq k] at hsm
      simp only [algebraMap_int_eq, eq_intCast] at hsm
      simp only [Int.cast_neg] at hsm
      have hcoef : (2 : K)⁻¹ • ((P.pairingIn ℤ j k : K) - -(P.pairingIn ℤ j k : K)) =
          (P.pairingIn ℤ j k : K) := by
        rw [smul_eq_mul]; ring
      rw [hcoef, Int.cast_smul_eq_zsmul] at hsm
      have hw_eq : P.root (P.weylGroupToPerm w j) = ∑ s ∈ b.support,
          (f s + (-P.pairingIn ℤ j k) * ((if s = k then 1 else 0) - g s)) • P.root s := by
        rw [hsm, hf, hg, sub_eq_add_neg, ← neg_smul]
        simp [add_zsmul, mul_zsmul, sub_zsmul, Finset.sum_add_distrib,
          ← Finset.smul_sum, Finset.sum_ite_eq', hk, smul_sub]; abel
      rw [b.height_eq_sum hw_eq]
      simp [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
        Finset.sum_ite_eq', hk, ← b.height_eq_sum hf, ← b.height_eq_sum hg]
      nlinarith
    · have hcor := P.restrictedCoroot_of_pairingIn_one hk1
      rw [hcor, restrictedRoot_def, map_sub,
        root_coroot_eq_pairing, root_coroot_eq_pairing, ← P.algebraMap_pairingIn ℤ,
        ← P.algebraMap_pairingIn ℤ, hpair_eq k] at hsm
      simp only [algebraMap_int_eq, eq_intCast] at hsm
      simp only [Int.cast_neg] at hsm
      have hcoef : ((P.pairingIn ℤ j k : K) - -(P.pairingIn ℤ j k : K)) =
          ((2 * P.pairingIn ℤ j k : ℤ) : K) := by
        push_cast; ring
      rw [hcoef, Int.cast_smul_eq_zsmul] at hsm
      have hw_eq : P.root (P.weylGroupToPerm w j) = ∑ s ∈ b.support,
          (f s + (-2 * P.pairingIn ℤ j k) * ((if s = k then 1 else 0) - g s)) • P.root s := by
        rw [hsm, hf, hg, sub_eq_add_neg, ← neg_smul]
        simp [add_zsmul, mul_zsmul, sub_zsmul, Finset.sum_add_distrib,
          ← Finset.smul_sum, Finset.sum_ite_eq', hk, smul_sub]; abel
      rw [b.height_eq_sum hw_eq]
      simp [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
        Finset.sum_ite_eq', hk, ← b.height_eq_sum hf, ← b.height_eq_sum hg]
      nlinarith
  exact absurd (hj_max _ ⟨hj'_len, hj'_neg⟩) hht_lt.not_ge

/-- **Weyl-ascent negation criterion for the highest root
(`thm:restricted-root-exceptional-coefficients` (1))**: under a split normal root involution `σ`,
`σ(Θ) = -Θ` iff there exists a long root negated by `σ`. -/
theorem highestRoot_neg_iff_exists_isLongRoot_neg {σ : P.Aut} (hnorm : P.IsNormalInvolution σ)
    (hsplit : b.IsSplitInvolution σ) (B : P.RootPositiveForm S) :
    P.root (σ.indexEquiv b.highestRoot) = -P.root b.highestRoot ↔
      ∃ i : ι, P.IsLongRoot B i ∧ P.root (σ.indexEquiv i) = -P.root i := by
  refine ⟨fun h ↦ ⟨b.highestRoot, b.isLongRoot_highestRoot B, h⟩, fun ⟨i, hi_long, hi_neg⟩ ↦ ?_⟩
  obtain ⟨j, hj_dom, hj_len, hj_neg⟩ := b.exists_dominant_neg hnorm hsplit B hi_neg
  have hΘ_len : B.rootLength j = B.rootLength b.highestRoot :=
    le_antisymm ((P.isLongRoot_def B b.highestRoot).mp (b.isLongRoot_highestRoot B) j)
      (hj_len ▸ (P.isLongRoot_def B i).mp hi_long b.highestRoot)
  have hjeq := b.eq_of_forall_pairingIn_nonneg_of_rootLength_eq B hj_dom
    (fun k hk ↦ b.pairingIn_highestRoot_nonneg hk) hΘ_len
  rwa [← hjeq]

/-- **Weyl-ascent negation criterion for the highest short root
(`thm:restricted-root-exceptional-coefficients` (1))**: under a split normal root involution `σ`,
`σ(θ) = -θ` iff there exists a short root negated by `σ`. -/
theorem highestShortRoot_neg_iff_exists_isShortRoot_neg {σ : P.Aut}
    (hnorm : P.IsNormalInvolution σ) (hsplit : b.IsSplitInvolution σ)
    (B : P.RootPositiveForm S) :
    P.root (σ.indexEquiv (b.highestShortRoot B)) = -P.root (b.highestShortRoot B) ↔
      ∃ i : ι, P.IsShortRoot B i ∧ P.root (σ.indexEquiv i) = -P.root i := by
  refine ⟨fun h ↦ ⟨b.highestShortRoot B, b.isShortRoot_highestShortRoot B, h⟩,
    fun ⟨i, hi_short, hi_neg⟩ ↦ ?_⟩
  obtain ⟨j, hj_dom, hj_len, hj_neg⟩ := b.exists_dominant_neg hnorm hsplit B hi_neg
  have hj_short : P.IsShortRoot B j := (P.isShortRoot_def B j).mpr fun k ↦
    hj_len ▸ (P.isShortRoot_def B i).mp hi_short k
  have hjeq := b.eq_highestShortRoot_of_isShortRoot_of_forall_pairingIn_nonneg B hj_short hj_dom
  rwa [← hjeq]

end WeylAscentNegation

/-! ### 2. Exceptional Simple Roots (`thm:restricted-root-exceptional-coefficients` (2)) -/

section ExceptionalRoots

variable {ι K M N : Type*} [Field K] [CharZero K] [Finite ι] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] {P : RootPairing ι K M N} [P.IsCrystallographic] [P.IsReduced]
  (b : P.Base)

/-- Every exceptional simple root satisfies `⟨αᵢ, α_{σ(i)}^∨⟩_ℤ = 1`
(`thm:restricted-root-exceptional-coefficients` (2a)). -/
theorem IsExceptionalSimpleRoot.pairingIn_eq_one {σ : P.Aut} (hnorm : P.IsNormalInvolution σ)
    (hsplit : b.IsSplitInvolution σ) {i : ι} (hex : b.IsExceptionalSimpleRoot σ i) :
    P.pairingIn ℤ i (σ.indexEquiv i) = 1 := by
  classical
  obtain ⟨hi_split, hne_bar, hne0⟩ := (b.isExceptionalSimpleRoot_def σ i).mp hex
  have hi_nf : i ∈ P.nonFixedRoots σ := P.mem_nonFixedRoots.mpr (b.mem_splitSimpleSet.mp hi_split).2
  rcases P.trichotomy_of_isNormalInvolution hnorm hi_nf with ⟨hneg, _⟩ | ⟨_, h0⟩ | ⟨_, h1⟩
  · exfalso
    obtain ⟨-, hmaps, hexp⟩ := b.satakeDiagramAut_mapsTo_and_expansion hsplit
    obtain ⟨c, -, hc⟩ := hexp i hi_split
    rw [hneg, neg_neg] at hc
    have hmem_i : i ∈ b.support := (b.mem_splitSimpleSet.mp hi_split).1
    have hmem_bar : (b.satakeDiagramAut σ).indexEquiv i ∈ b.support :=
      (b.mem_splitSimpleSet.mp (hmaps hi_split)).1
    have hli : ∑ k : b.support,
        ((if k.1 = i then (1 : K) else 0) -
          ((if k.1 = (b.satakeDiagramAut σ).indexEquiv i then (1 : K) else 0) +
            (c k.1 : K))) • P.root k.1 = 0 := by
      have h1 : (∑ k : b.support, (if k.1 = i then (1 : K) else 0) • P.root k.1) = P.root i := by
        rw [Fintype.sum_eq_single ⟨i, hmem_i⟩ (fun k hk ↦ by
          simp [show k.1 ≠ i from fun h ↦ hk (Subtype.ext h)])]
        simp
      have h2 : (∑ k : b.support,
          ((if k.1 = (b.satakeDiagramAut σ).indexEquiv i then (1 : K) else 0) +
            (c k.1 : K)) • P.root k.1) =
          P.root ((b.satakeDiagramAut σ).indexEquiv i) + ∑ k ∈ b.support, c k • P.root k := by
        simp_rw [add_smul, Finset.sum_add_distrib]
        congr 1
        · rw [Fintype.sum_eq_single ⟨(b.satakeDiagramAut σ).indexEquiv i, hmem_bar⟩ (fun k hk ↦ by
            simp [show k.1 ≠ (b.satakeDiagramAut σ).indexEquiv i from fun h ↦ hk (Subtype.ext h)])]
          simp
        · rw [Finset.sum_coe_sort b.support (fun k ↦ (c k : K) • P.root k)]
          simp only [Nat.cast_smul_eq_nsmul]
      simp_rw [sub_smul, Finset.sum_sub_distrib, h1, h2, ← hc, sub_self]
    have h0 := Fintype.linearIndependent_iff.mp b.linearIndepOn_root _ hli
      ⟨(b.satakeDiagramAut σ).indexEquiv i, hmem_bar⟩
    have h0' : (0 : K) - (1 + (c ((b.satakeDiagramAut σ).indexEquiv i) : K)) = 0 := by
      simpa [hne_bar] using h0
    have hnat : ((1 + c ((b.satakeDiagramAut σ).indexEquiv i) : ℕ) : K) = 0 := by
      push_cast; linear_combination -h0'
    exact absurd (Nat.cast_eq_zero.mp hnat) (by omega)
  · exact absurd h0 hne0
  · exact h1

/-- Every exceptional simple root satisfies `α_{σ(i)} ≠ -αᵢ`
(`thm:restricted-root-exceptional-coefficients` (2a)). -/
theorem IsExceptionalSimpleRoot.root_ne_neg {σ : P.Aut} (hnorm : P.IsNormalInvolution σ)
    (hsplit : b.IsSplitInvolution σ) {i : ι} (hex : b.IsExceptionalSimpleRoot σ i) :
    P.root (σ.indexEquiv i) ≠ -P.root i := fun hneg ↦ by
  have hp : P.pairing i (σ.indexEquiv i) = -2 := by
    rw [← P.root_coroot_eq_pairing,
      show P.root i = -P.root (σ.indexEquiv i) by rw [hneg, neg_neg],
      map_neg, LinearMap.neg_apply, root_coroot_eq_pairing, pairing_same]
  have hpZ : P.pairingIn ℤ i (σ.indexEquiv i) = -2 := Int.cast_injective (α := K)
    (by simpa [← Int.coe_castRingHom, ← algebraMap_int_eq, P.algebraMap_pairingIn] using hp)
  have h1 := hex.pairingIn_eq_one b hnorm hsplit
  omega

/-- Every exceptional simple root `i` satisfies `2 ᾱᵢ ∈ Φ̄`
(`thm:restricted-root-exceptional-coefficients` (2a)). -/
theorem IsExceptionalSimpleRoot.two_smul_restrictedRoot_mem {σ : P.Aut}
    (hnorm : P.IsNormalInvolution σ) (hsplit : b.IsSplitInvolution σ) {i : ι}
    (hex : b.IsExceptionalSimpleRoot σ i) :
    (2 : K) • P.restrictedRoot σ i ∈ P.restrictedRootSet σ := by
  have hi_nf : i ∈ P.nonFixedRoots σ := P.mem_nonFixedRoots.mpr
    (b.mem_splitSimpleSet.mp ((b.isExceptionalSimpleRoot_def σ i).mp hex).1).2
  exact (P.two_smul_restrictedRoot_mem_iff hnorm hi_nf).mpr (hex.pairingIn_eq_one b hnorm hsplit)

/-- If `i` is exceptional, then `(b.satakeDiagramAut σ).indexEquiv i` is also exceptional
(`thm:restricted-root-exceptional-coefficients` (2a)). -/
theorem IsExceptionalSimpleRoot.satakeDiagramAut {σ : P.Aut} (hsplit : b.IsSplitInvolution σ)
    {i : ι} (hex : b.IsExceptionalSimpleRoot σ i) :
    b.IsExceptionalSimpleRoot σ ((b.satakeDiagramAut σ).indexEquiv i) := by
  obtain ⟨hi_split, hne_bar, hne0⟩ := (b.isExceptionalSimpleRoot_def σ i).mp hex
  obtain ⟨-, hsq, hcomm⟩ := b.satakeDiagramAut_mem_basedAut hsplit
  obtain ⟨-, hmaps, -⟩ := b.satakeDiagramAut_mapsTo_and_expansion hsplit
  rw [b.isExceptionalSimpleRoot_def]
  refine ⟨hmaps hi_split, ?_, ?_⟩
  · intro hfix
    have hi_eq : ((b.satakeDiagramAut σ) ^ 2).indexEquiv i = i := by rw [hsq]; rfl
    change (b.satakeDiagramAut σ).indexEquiv ((b.satakeDiagramAut σ).indexEquiv i) = i at hi_eq
    rw [hfix] at hi_eq
    exact hne_bar hi_eq
  · have hc : (b.satakeDiagramAut σ).indexEquiv (σ.indexEquiv i) =
        σ.indexEquiv ((b.satakeDiagramAut σ).indexEquiv i) := by
      change (b.satakeDiagramAut σ * σ).indexEquiv i = (σ * b.satakeDiagramAut σ).indexEquiv i
      rw [hcomm.eq]
    rw [← hc, Hom.pairingIn_indexEquiv]
    exact hne0

/-- Whenever `(b, σ)` is exceptional, `P.restrictedRootPairing hnorm` is non-reduced
(`thm:restricted-root-exceptional-coefficients` (2a)). -/
theorem not_isReduced_of_isExceptionalInvolution {σ : P.Aut} (hnorm : P.IsNormalInvolution σ)
    (hsplit : b.IsSplitInvolution σ) (hex : b.IsExceptionalInvolution σ) :
    ¬ (P.restrictedRootPairing hnorm).IsReduced := by
  obtain ⟨i, hi⟩ := (b.isExceptionalInvolution_def σ).mp hex
  have hi_split := ((b.isExceptionalSimpleRoot_def σ i).mp hi).1
  have hiff : ¬ (P.restrictedRootPairing hnorm).IsReduced ↔
      ∃ j ∈ b.splitSimpleSet σ, P.pairingIn ℤ j (σ.indexEquiv j) = 1 :=
    (b.not_isReduced_restrictedRootPairing_iff hnorm hsplit).out 1 2
  exact hiff.mpr ⟨i, hi_split, hi.pairingIn_eq_one b hnorm hsplit⟩

private lemma cartanMatrix_col_not_all_even_of_ne {t : TauCeti.DynkinType} (ht : t.Valid)
    (ht_ne : ¬ t = .A 1 ∧ ¬ ∃ r, 2 ≤ r ∧ t = .B r) (j : Fin t.rank) :
    ∃ i : Fin t.rank, ¬ (2 : ℤ) ∣ t.cartanMatrix i j := by
  revert j
  cases t with
  | A n =>
    intro j; change Fin n at j
    rw [TauCeti.DynkinType.cartanMatrix_A]
    have hn : 2 ≤ n := (TauCeti.DynkinType.valid_A.mp ht).lt_or_eq.elim id
      (fun h ↦ absurd (congrArg TauCeti.DynkinType.A h.symm) ht_ne.1)
    by_cases hj0 : j.val = 0
    · refine ⟨(⟨1, by omega⟩ : Fin n), ?_⟩
      rw [CartanMatrix.A, Matrix.of_apply]
      have hne : (⟨1, by omega⟩ : Fin n) ≠ j := Fin.ne_of_val_ne (by dsimp; omega)
      simp [hne, hj0]
    · refine ⟨(⟨j.val - 1, by omega⟩ : Fin n), ?_⟩
      rw [CartanMatrix.A, Matrix.of_apply]
      have hne : (⟨j.val - 1, by omega⟩ : Fin n) ≠ j := Fin.ne_of_val_ne (by dsimp; omega)
      simp [hne, show j.val - 1 + 1 = j.val by omega]
  | B n => exact fun j ↦ absurd ⟨n, TauCeti.DynkinType.valid_B.mp ht, rfl⟩ ht_ne.2
  | C n =>
    intro j; change Fin n at j
    rw [TauCeti.DynkinType.cartanMatrix_C]
    have hn : 3 ≤ n := TauCeti.DynkinType.valid_C.mp ht
    by_cases hj : j.val + 1 < n - 1
    · refine ⟨(⟨j.val + 1, by omega⟩ : Fin n), ?_⟩
      rw [CartanMatrix.C, Matrix.of_apply]
      have hne : (⟨j.val + 1, by omega⟩ : Fin n) ≠ j := Fin.ne_of_val_ne (by dsimp; omega)
      simp [hne, show ¬ (j.val + 1) + 1 = j.val by omega, show j.val + 1 ≠ n - 1 by omega]
    · refine ⟨(⟨j.val - 1, by omega⟩ : Fin n), ?_⟩
      rw [CartanMatrix.C, Matrix.of_apply]
      have hne : (⟨j.val - 1, by omega⟩ : Fin n) ≠ j := Fin.ne_of_val_ne (by dsimp; omega)
      simp [hne, show (j.val - 1) + 1 = j.val by omega]
  | D n =>
    intro j; change Fin n at j
    rw [TauCeti.DynkinType.cartanMatrix_D]
    have hn : 4 ≤ n := TauCeti.DynkinType.valid_D.mp ht
    by_cases hj0 : j.val = 0
    · refine ⟨(⟨1, by omega⟩ : Fin n), ?_⟩
      rw [CartanMatrix.D, Matrix.of_apply]
      have hne : (⟨1, by omega⟩ : Fin n) ≠ j := Fin.ne_of_val_ne (by dsimp; omega)
      simp [hne, hj0, show ¬ n ≤ 2 by omega, show (1 : ℕ) + 2 < n by omega]
    · by_cases hj_hi : j.val + 2 < n
      · refine ⟨(⟨j.val - 1, by omega⟩ : Fin n), ?_⟩
        rw [CartanMatrix.D, Matrix.of_apply]
        have hne : (⟨j.val - 1, by omega⟩ : Fin n) ≠ j := Fin.ne_of_val_ne (by dsimp; omega)
        simp [hne, show ¬ n ≤ 2 by omega, show j.val - 1 + 1 = j.val by omega, hj_hi]
      · refine ⟨(⟨n - 3, by omega⟩ : Fin n), ?_⟩
        rw [CartanMatrix.D, Matrix.of_apply]
        have hne : (⟨n - 3, by omega⟩ : Fin n) ≠ j := Fin.ne_of_val_ne (by dsimp; omega)
        have hj_tail : j.val + 2 = n ∨ j.val + 1 = n := by omega
        simp [hne, show ¬ n ≤ 2 by omega, show n - 3 + 3 = n by omega, hj_tail]
  | E6 =>
    simp only [TauCeti.DynkinType.cartanMatrix_E6]
    intro j; change Fin 6 at j; fin_cases j <;> decide
  | E7 =>
    simp only [TauCeti.DynkinType.cartanMatrix_E7]
    intro j; change Fin 7 at j; fin_cases j <;> decide
  | E8 =>
    simp only [TauCeti.DynkinType.cartanMatrix_E8]
    intro j; change Fin 8 at j; fin_cases j <;> decide
  | F4 =>
    simp only [TauCeti.DynkinType.cartanMatrix_F4]
    intro j; change Fin 4 at j; fin_cases j <;> decide
  | G2 =>
    simp only [TauCeti.DynkinType.cartanMatrix_G2]
    intro j; change Fin 2 at j; fin_cases j <;> decide

private lemma cartanMatrix_B_col_all_even_iff {n : ℕ} (hn : 2 ≤ n) (j : Fin n) :
    (∀ i : Fin n, (2 : ℤ) ∣ (TauCeti.DynkinType.B n).cartanMatrix i j) ↔ j.val = n - 1 := by
  refine ⟨fun h ↦ ?_, fun hj i ↦ ?_⟩
  · by_contra hne
    have hlt : j.val + 1 < n := by omega
    have h1 := h ⟨j.val + 1, hlt⟩
    rw [TauCeti.DynkinType.cartanMatrix_B, CartanMatrix.B, Matrix.of_apply] at h1
    have hneq : (⟨j.val + 1, hlt⟩ : Fin n) ≠ j := Fin.ne_of_val_ne (by dsimp; omega)
    have hnot : ¬ (⟨j.val + 1, hlt⟩ : Fin n).val + 1 = j.val := by dsimp; omega
    simp only [hneq, ite_false, hnot, ite_true] at h1
    omega
  · rw [TauCeti.DynkinType.cartanMatrix_B, CartanMatrix.B, Matrix.of_apply]
    split_ifs with h1 h2 h3
    · simp
    · simp_all
    · omega
    · simp

private lemma index_eq_rank_sub_one_of_A1_or_B {t : TauCeti.DynkinType}
    (htype : t = .A 1 ∨ ∃ r, 2 ≤ r ∧ t = .B r) (v' : Fin t.rank)
    (heven' : ∀ i : Fin t.rank, (2 : ℤ) ∣ t.cartanMatrix i v') :
    v'.val = t.rank - 1 := by
  rcases htype with rfl | ⟨r, hr, rfl⟩
  · have := v'.isLt; simp only [TauCeti.DynkinType.rank_A] at *; omega
  · exact (cartanMatrix_B_col_all_even_iff hr v').mp heven'

private lemma classifiedDynkinType_and_index_of_isMultipliableRoot [P.IsRootSystem]
    [P.IsIrreducible] [Nonempty ι] {σ : P.Aut} (hnorm : P.IsNormalInvolution σ)
    (hsplit : b.IsSplitInvolution σ) (hne : (b.splitSimpleSet σ).Nonempty)
    {v : (b.restrictedSimpleBase hnorm hsplit).support}
    (hv : (P.restrictedRootPairing hnorm).IsMultipliableRoot v.1) :
    let bInd := b.restrictedSimpleBase hnorm hsplit
    let := b.isIrreducible_indivisible_restrictedRootPairing hnorm hsplit hne
    let t := TauCeti.classifiedDynkinType bInd
    (t = .A 1 ∨ ∃ r, 2 ≤ r ∧ t = .B r) ∧
      ∀ e : bInd.support ≃ Fin t.rank,
        (∀ x y, bInd.cartanMatrix x y = t.cartanMatrix (e x) (e y)) →
        (e v).val = t.rank - 1 := by
  let PR := P.restrictedRootPairing hnorm
  let Qind := PR.indivisiblePairing
  let bInd := b.restrictedSimpleBase hnorm hsplit
  let := b.isIrreducible_indivisible_restrictedRootPairing hnorm hsplit hne
  have : Module.IsReflexive K (P.antiFixedWeightSubmodule σ) := .of_isPerfPair PR.toLinearMap
  have : Module.IsReflexive K (P.antiFixedCoweightSubmodule σ) :=
    .of_isPerfPair PR.flip.toLinearMap
  have : HasUniqueDiv (P.antiFixedWeightSubmodule σ) := .of_isTorsionFree K _
  have : HasUniqueDiv (P.antiFixedCoweightSubmodule σ) := .of_isTorsionFree K _
  obtain ⟨w, hw⟩ := (PR.isMultipliableRoot_iff).mp hv
  have hcor : PR.coroot v.1.1 = (2 : K) • PR.coroot w := PR.coroot_eq_smul_coroot_iff.mpr hw
  have heven : ∀ u : bInd.support, (2 : ℤ) ∣ bInd.cartanMatrix u v := fun u ↦ by
    refine ⟨PR.pairingIn ℤ u.1.1 w, Int.cast_injective (α := K) ?_⟩
    have hL : ((bInd.cartanMatrix u v : ℤ) : K) = PR.pairing u.1.1 v.1.1 := by
      have h1 := Qind.algebraMap_pairingIn ℤ u.1 v.1
      rw [algebraMap_int_eq, Int.coe_castRingHom, ← Qind.root_coroot_eq_pairing,
        PR.indivisiblePairing_toLinearMap, PR.indivisiblePairing_root,
        PR.indivisiblePairing_coroot, PR.root_coroot_eq_pairing] at h1
      simpa only [Base.cartanMatrixIn_def] using h1
    have hR : ((2 * PR.pairingIn ℤ u.1.1 w : ℤ) : K) = (2 : K) * PR.pairing u.1.1 w := by
      push_cast; rw [← PR.algebraMap_pairingIn ℤ]; simp
    rw [hL, hR, ← PR.root_coroot_eq_pairing, ← PR.root_coroot_eq_pairing, hcor, map_smul,
      smul_eq_mul]
  let t := TauCeti.classifiedDynkinType bInd
  have ht := TauCeti.valid_classifiedDynkinType bInd
  have htype : t = .A 1 ∨ ∃ r, 2 ≤ r ∧ t = .B r := by
    obtain ⟨e, he⟩ := (TauCeti.hasCartanType_iff bInd t).mp
      (TauCeti.hasCartanType_classifiedDynkinType bInd)
    by_contra hnot
    obtain ⟨i, hi⟩ := cartanMatrix_col_not_all_even_of_ne ht (not_or.mp hnot) (e v)
    have h1 := heven (e.symm i)
    rw [he (e.symm i) v, Equiv.apply_symm_apply] at h1
    exact hi h1
  refine ⟨htype, fun e he ↦ index_eq_rank_sub_one_of_A1_or_B htype (e v) fun i ↦ ?_⟩
  have h1 := heven (e.symm i)
  rwa [he (e.symm i) v, Equiv.apply_symm_apply] at h1

/-- Structural classification of multipliable simple restricted roots
(`thm:restricted-root-exceptional-coefficients` (2b)): if `v ∈ Δ̄` satisfies `2v ∈ Φ̄`, then
the reduced indivisible restricted root system `(P_{Φ̄})_{ind}` has Cartan type `A₁` or `Bᵣ`
(`r ≥ 2`) with `v` corresponding to the unique short leaf `r - 1`. -/
lemma restrictedSimpleBase_type_of_isMultipliableRoot [P.IsRootSystem] [P.IsIrreducible]
    [Nonempty ι] {σ : P.Aut} (hnorm : P.IsNormalInvolution σ) (hsplit : b.IsSplitInvolution σ)
    (hne : (b.splitSimpleSet σ).Nonempty)
    {v : (b.restrictedSimpleBase hnorm hsplit).support}
    (hv : (P.restrictedRootPairing hnorm).IsMultipliableRoot v.1) :
    let bInd := b.restrictedSimpleBase hnorm hsplit
    let := b.isIrreducible_indivisible_restrictedRootPairing hnorm hsplit hne
    let t := TauCeti.classifiedDynkinType bInd
    (t = .A 1 ∨ ∃ r, 2 ≤ r ∧ t = .B r) ∧
      ∃ e : bInd.support ≃ Fin t.rank,
        (∀ x y, bInd.cartanMatrix x y = t.cartanMatrix (e x) (e y)) ∧ (e v).val = t.rank - 1 := by
  let bInd := b.restrictedSimpleBase hnorm hsplit
  let := b.isIrreducible_indivisible_restrictedRootPairing hnorm hsplit hne
  obtain ⟨htype, hall⟩ :=
    b.classifiedDynkinType_and_index_of_isMultipliableRoot hnorm hsplit hne hv
  obtain ⟨e, he⟩ := (TauCeti.hasCartanType_iff bInd (TauCeti.classifiedDynkinType bInd)).mp
    (TauCeti.hasCartanType_classifiedDynkinType bInd)
  exact ⟨htype, e, he, hall e he⟩

/-- **At most one multipliable simple restricted root
(`thm:restricted-root-exceptional-coefficients` (2b))**: at most one `v ∈ Δ̄` satisfies
`2v ∈ Φ̄`. -/
theorem unique_isMultipliableRoot_restrictedSimpleBase [P.IsRootSystem] [P.IsIrreducible]
    [Nonempty ι] {σ : P.Aut} (hnorm : P.IsNormalInvolution σ) (hsplit : b.IsSplitInvolution σ)
    (hne : (b.splitSimpleSet σ).Nonempty)
    {u v : (b.restrictedSimpleBase hnorm hsplit).support}
    (hu : (P.restrictedRootPairing hnorm).IsMultipliableRoot u.1)
    (hv : (P.restrictedRootPairing hnorm).IsMultipliableRoot v.1) : u = v := by
  let bInd := b.restrictedSimpleBase hnorm hsplit
  let := b.isIrreducible_indivisible_restrictedRootPairing hnorm hsplit hne
  obtain ⟨-, e, he, hev⟩ := b.restrictedSimpleBase_type_of_isMultipliableRoot hnorm hsplit hne hv
  have heu := (b.classifiedDynkinType_and_index_of_isMultipliableRoot hnorm hsplit hne hu).2 e he
  exact e.injective (Fin.ext (heu.trans hev.symm))

lemma splitSimple_mk_mem_support {σ : P.Aut} (hnorm : P.IsNormalInvolution σ)
    (hsplit : b.IsSplitInvolution σ) {i : ι} (hi : i ∈ b.splitSimpleSet σ) :
    let PR := P.restrictedRootPairing hnorm
    let ui : PR.indivisibleRoots :=
      ⟨⟨P.restrictedRoot σ i, mem_restrictedRootSet_iff.mpr
          ⟨i, P.mem_nonFixedRoots.mpr (b.mem_splitSimpleSet.mp hi).2, rfl⟩⟩,
        PR.mem_indivisibleRoots.mpr (b.isIndivisibleRoot_of_mem_restrictedSimpleSet hnorm hsplit
          (b.mem_restrictedSimpleSet.mpr ⟨i, hi, rfl⟩))⟩
    ui ∈ (b.restrictedSimpleBase hnorm hsplit).support :=
  (b.mem_support_restrictedSimpleBase hnorm hsplit _).mpr
    (b.mem_restrictedSimpleSet.mpr ⟨i, hi, rfl⟩)

lemma splitSimple_isMultipliableRoot {σ : P.Aut} (hnorm : P.IsNormalInvolution σ)
    (hsplit : b.IsSplitInvolution σ) {i : ι} (hi : i ∈ b.splitSimpleSet σ)
    (h2 : (2 : K) • P.restrictedRoot σ i ∈ P.restrictedRootSet σ) :
    let PR := P.restrictedRootPairing hnorm
    let v : (b.restrictedSimpleBase hnorm hsplit).support :=
      ⟨_, b.splitSimple_mk_mem_support hnorm hsplit hi⟩
    PR.IsMultipliableRoot v.1.1 :=
  ((P.restrictedRootPairing hnorm).isMultipliableRoot_iff).mpr
    ⟨⟨(2 : K) • P.restrictedRoot σ i, h2⟩, Subtype.ext (by
      dsimp only
      rw [P.coe_restrictedRootPairing_root hnorm, SetLike.val_smul,
        P.coe_restrictedRootPairing_root hnorm])⟩

/-- **At most two exceptional simple roots (`thm:restricted-root-exceptional-coefficients` (2b))**:
if `i` is exceptional, every exceptional simple root belongs to `{i, σ̄(i)}`. -/
theorem IsExceptionalSimpleRoot.eq_or_eq_satakeDiagramAut [P.IsRootSystem] [P.IsIrreducible]
    [Nonempty ι] {σ : P.Aut} (hnorm : P.IsNormalInvolution σ) (hsplit : b.IsSplitInvolution σ)
    {i j : ι} (hi : b.IsExceptionalSimpleRoot σ i) (hj : b.IsExceptionalSimpleRoot σ j) :
    j = i ∨ j = (b.satakeDiagramAut σ).indexEquiv i := by
  have hi_split := ((b.isExceptionalSimpleRoot_def σ i).mp hi).1
  have hj_split := ((b.isExceptionalSimpleRoot_def σ j).mp hj).1
  have heq_u := b.unique_isMultipliableRoot_restrictedSimpleBase hnorm hsplit ⟨i, hi_split⟩
    (b.splitSimple_isMultipliableRoot hnorm hsplit hj_split
      (hj.two_smul_restrictedRoot_mem b hnorm hsplit))
    (b.splitSimple_isMultipliableRoot hnorm hsplit hi_split
      (hi.two_smul_restrictedRoot_mem b hnorm hsplit))
  have hrt_eq : P.restrictedRoot σ j = P.restrictedRoot σ i :=
    congrArg (fun x : (b.restrictedSimpleBase hnorm hsplit).support ↦ x.1.1.1) heq_u
  exact ((b.restrictedRoot_eq_iff_and_linearIndepOn hsplit).1 i hi_split j hj_split).mp hrt_eq.symm

/-- For a split simple root `i ∈ Δ₁` with `2 ᾱᵢ ∈ Φ̄`, `(b, σ)` is exceptional iff
`σ̄(i) ≠ i` (`thm:restricted-root-exceptional-coefficients` (2b)). -/
theorem isExceptionalInvolution_iff_satakeDiagramAut_ne_of_two_smul_mem [P.IsRootSystem]
    [P.IsIrreducible] [Nonempty ι] {σ : P.Aut} (hnorm : P.IsNormalInvolution σ)
    (hsplit : b.IsSplitInvolution σ) {i : ι} (hi : i ∈ b.splitSimpleSet σ)
    (h2 : (2 : K) • P.restrictedRoot σ i ∈ P.restrictedRootSet σ) :
    b.IsExceptionalInvolution σ ↔ (b.satakeDiagramAut σ).indexEquiv i ≠ i := by
  have hi_nf : i ∈ P.nonFixedRoots σ := P.mem_nonFixedRoots.mpr (b.mem_splitSimpleSet.mp hi).2
  have hp1 : P.pairingIn ℤ i (σ.indexEquiv i) = 1 :=
    (P.two_smul_restrictedRoot_mem_iff hnorm hi_nf).mp h2
  refine ⟨fun hex hfix ↦ ?_, fun hne ↦
    (b.isExceptionalInvolution_def σ).mpr
      ⟨i, (b.isExceptionalSimpleRoot_def σ i).mpr ⟨hi, hne, by omega⟩⟩⟩
  obtain ⟨j, hj⟩ := (b.isExceptionalInvolution_def σ).mp hex
  have hj_split := ((b.isExceptionalSimpleRoot_def σ j).mp hj).1
  have heq_u := b.unique_isMultipliableRoot_restrictedSimpleBase hnorm hsplit ⟨i, hi⟩
    (b.splitSimple_isMultipliableRoot hnorm hsplit hj_split
      (hj.two_smul_restrictedRoot_mem b hnorm hsplit))
    (b.splitSimple_isMultipliableRoot hnorm hsplit hi h2)
  have hrt_eq : P.restrictedRoot σ j = P.restrictedRoot σ i :=
    congrArg (fun x : (b.restrictedSimpleBase hnorm hsplit).support ↦ x.1.1.1) heq_u
  rcases ((b.restrictedRoot_eq_iff_and_linearIndepOn hsplit).1
      i hi j hj_split).mp hrt_eq.symm with heq | hbar
  · subst heq; exact ((b.isExceptionalSimpleRoot_def σ _).mp hj).2.1 hfix
  · rw [hfix] at hbar; subst hbar
    exact ((b.isExceptionalSimpleRoot_def σ _).mp hj).2.1 hfix

end ExceptionalRoots

/-! ### 3. Satake Characterization and Unit Coefficients
(`thm:restricted-root-exceptional-coefficients` (3)) -/

section SatakeExceptional

variable {ι K M N : Type*} [Field K] [CharZero K] [Finite ι] [Nonempty ι]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {P : RootPairing ι K M N} [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible]
  (b : P.Base)

private lemma perm_eq_one_of_cartanMatrix_B {n : ℕ} (hn : 2 ≤ n) (π : Equiv.Perm (Fin n))
    (hπ : ∀ i j : Fin n, CartanMatrix.B n (π i) (π j) = CartanMatrix.B n i j) : π = 1 := by
  refine Equiv.Perm.ext fun x ↦ ?_
  have hinv : ∀ i j : Fin n,
      CartanMatrix.B n (π.symm i) (π.symm j) = CartanMatrix.B n i j := fun i j ↦ by
    have h := (hπ (π.symm i) (π.symm j)).symm
    rwa [π.apply_symm_apply, π.apply_symm_apply] at h
  have hneg2 : ∀ a b' : Fin n,
      CartanMatrix.B n a b' = -2 ↔ a.val = n - 2 ∧ b'.val = n - 1 := fun a b' ↦ by
    refine ⟨fun h ↦ ?_, fun ⟨ha, hb⟩ ↦ ?_⟩
    · dsimp [CartanMatrix.B] at h
      split_ifs at h with h1 h2 h3 <;> try (norm_num at h; done)
      exact ⟨by omega, h3⟩
    · have hne : a ≠ b' := Fin.ne_of_val_ne (by omega)
      have hadd : a.val + 1 = b'.val := by omega
      dsimp [CartanMatrix.B]; simp [hne, hadd, hb]
  let i2 : Fin n := ⟨n - 2, by omega⟩
  let i1 : Fin n := ⟨n - 1, by omega⟩
  have h1 := (hneg2 _ _).mp ((hinv i2 i1).trans ((hneg2 i2 i1).mpr ⟨rfl, rfl⟩))
  have hfix_tail : π i1 = i1 ∧ π i2 = i2 :=
    ⟨(π.symm_apply_eq.mp (Fin.ext h1.2)).symm, (π.symm_apply_eq.mp (Fin.ext h1.1)).symm⟩
  have hind : ∀ d < n, π ⟨n - 1 - d, by omega⟩ = ⟨n - 1 - d, by omega⟩ := fun d ↦ by
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro hd
      rcases eq_or_ne d 0 with rfl | hd0
      · exact hfix_tail.1
      rcases eq_or_ne d 1 with rfl | hd1
      · exact (Fin.ext (by dsimp [i2]; omega) : (⟨n - 1 - 1, by omega⟩ : Fin n) = i2) ▸ hfix_tail.2
      have hsucc : π ⟨n - 1 - (d - 1), by omega⟩ = ⟨n - 1 - (d - 1), by omega⟩ :=
        ih (d - 1) (by omega) (by omega)
      have hsucc2 : π ⟨n - 1 - (d - 2), by omega⟩ = ⟨n - 1 - (d - 2), by omega⟩ :=
        ih (d - 2) (by omega) (by omega)
      have hpair : CartanMatrix.B n (π ⟨n - 1 - d, by omega⟩)
          ⟨n - 1 - (d - 1), by omega⟩ = -1 := by
        have hp := hπ ⟨n - 1 - d, by omega⟩ ⟨n - 1 - (d - 1), by omega⟩
        rw [hsucc] at hp; rw [hp]
        have hne : (⟨n - 1 - d, by omega⟩ : Fin n) ≠ ⟨n - 1 - (d - 1), by omega⟩ :=
          Fin.ne_of_val_ne (by dsimp; omega)
        have hadd : (⟨n - 1 - d, by omega⟩ : Fin n).val + 1 =
            (⟨n - 1 - (d - 1), by omega⟩ : Fin n).val := by dsimp; omega
        have hnot : (⟨n - 1 - (d - 1), by omega⟩ : Fin n).val ≠ n - 1 := by dsimp; omega
        dsimp [CartanMatrix.B]; simp [hne, hadd, hnot]
      have hne_up : (π ⟨n - 1 - d, by omega⟩).val ≠ n - 1 - (d - 2) := fun h' ↦ by
        have h1' : π ⟨n - 1 - d, by omega⟩ = π ⟨n - 1 - (d - 2), by omega⟩ := by
          rw [hsucc2]; exact Fin.ext h'
        have := congrArg Fin.val (π.injective h1'); dsimp at this; omega
      dsimp [CartanMatrix.B] at hpair
      split_ifs at hpair with c1 c2 c3 c4
      all_goals try (exfalso; norm_num at hpair; done)
      · exact Fin.ext (by dsimp at *; omega)
      · exact absurd (by dsimp at *; omega) hne_up
  have hx : (⟨n - 1 - (n - 1 - x.val), by omega⟩ : Fin n) = x := Fin.ext (by dsimp; omega)
  simpa only [Equiv.Perm.one_apply] using hx ▸ hind (n - 1 - x.val) (by omega)

private lemma diagramSymmetry_B_eq_bot {n : ℕ} (hn : 2 ≤ n) :
    (TauCeti.DynkinType.B n).diagramSymmetry = ⊥ := by
  ext π; simp only [Subgroup.mem_bot, TauCeti.DynkinType.mem_diagramSymmetry_iff]
  refine ⟨fun hπ ↦ ?_, fun h i j ↦ by subst h; rfl⟩
  rw [TauCeti.DynkinType.cartanMatrix_B] at hπ
  change Equiv.Perm (Fin n) at π
  change ∀ i j : Fin n, CartanMatrix.B n (π i) (π j) = CartanMatrix.B n i j at hπ
  exact perm_eq_one_of_cartanMatrix_B hn π hπ

private lemma perm_eq_one_of_cartanMatrix_C {n : ℕ} (hn : 3 ≤ n) (π : Equiv.Perm (Fin n))
    (hπ : ∀ i j : Fin n, CartanMatrix.C n (π i) (π j) = CartanMatrix.C n i j) : π = 1 := by
  refine Equiv.Perm.ext fun x ↦ ?_
  have hinv : ∀ i j : Fin n,
      CartanMatrix.C n (π.symm i) (π.symm j) = CartanMatrix.C n i j := fun i j ↦ by
    have h := (hπ (π.symm i) (π.symm j)).symm
    rwa [π.apply_symm_apply, π.apply_symm_apply] at h
  have hneg2 : ∀ a b' : Fin n,
      CartanMatrix.C n a b' = -2 ↔ a.val = n - 1 ∧ b'.val = n - 2 := fun a b' ↦ by
    refine ⟨fun h ↦ ?_, fun ⟨ha, hb⟩ ↦ ?_⟩
    · dsimp [CartanMatrix.C] at h
      split_ifs at h with h1 h2 h3 h4 <;> try (norm_num at h; done)
      exact ⟨h4, by omega⟩
    · have hne : a ≠ b' := Fin.ne_of_val_ne (by omega)
      have hnot : ¬ a.val + 1 = b'.val := by omega
      have hadd : b'.val + 1 = a.val := by omega
      dsimp [CartanMatrix.C]; simp [hne, hnot, hadd]; simp [ha]
  let i1 : Fin n := ⟨n - 1, by omega⟩
  let i2 : Fin n := ⟨n - 2, by omega⟩
  have h1 := (hneg2 _ _).mp ((hinv i1 i2).trans ((hneg2 i1 i2).mpr ⟨rfl, rfl⟩))
  have hfix_tail : π i1 = i1 ∧ π i2 = i2 :=
    ⟨(π.symm_apply_eq.mp (Fin.ext h1.1)).symm, (π.symm_apply_eq.mp (Fin.ext h1.2)).symm⟩
  have hind : ∀ d < n, π ⟨n - 1 - d, by omega⟩ = ⟨n - 1 - d, by omega⟩ := fun d ↦ by
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro hd
      rcases eq_or_ne d 0 with rfl | hd0
      · exact hfix_tail.1
      rcases eq_or_ne d 1 with rfl | hd1
      · exact (Fin.ext (by dsimp [i2]; omega) : (⟨n - 1 - 1, by omega⟩ : Fin n) = i2) ▸ hfix_tail.2
      have hsucc : π ⟨n - 1 - (d - 1), by omega⟩ = ⟨n - 1 - (d - 1), by omega⟩ :=
        ih (d - 1) (by omega) (by omega)
      have hsucc2 : π ⟨n - 1 - (d - 2), by omega⟩ = ⟨n - 1 - (d - 2), by omega⟩ :=
        ih (d - 2) (by omega) (by omega)
      have hpair : CartanMatrix.C n (π ⟨n - 1 - d, by omega⟩)
          ⟨n - 1 - (d - 1), by omega⟩ = -1 := by
        have hp := hπ ⟨n - 1 - d, by omega⟩ ⟨n - 1 - (d - 1), by omega⟩
        rw [hsucc] at hp; rw [hp]
        have hne : (⟨n - 1 - d, by omega⟩ : Fin n) ≠ ⟨n - 1 - (d - 1), by omega⟩ :=
          Fin.ne_of_val_ne (by dsimp; omega)
        have hadd : (⟨n - 1 - d, by omega⟩ : Fin n).val + 1 =
            (⟨n - 1 - (d - 1), by omega⟩ : Fin n).val := by dsimp; omega
        dsimp [CartanMatrix.C]; simp [hne, hadd]
      have hne_up : (π ⟨n - 1 - d, by omega⟩).val ≠ n - 1 - (d - 2) := fun h' ↦ by
        have h1' : π ⟨n - 1 - d, by omega⟩ = π ⟨n - 1 - (d - 2), by omega⟩ := by
          rw [hsucc2]; exact Fin.ext h'
        have := congrArg Fin.val (π.injective h1'); dsimp at this; omega
      dsimp [CartanMatrix.C] at hpair
      split_ifs at hpair with c1 c2 c3 c4
      all_goals try (exfalso; norm_num at hpair; done)
      · exact Fin.ext (by dsimp at *; omega)
      · exact absurd (by dsimp at *; omega) hne_up
  have hx : (⟨n - 1 - (n - 1 - x.val), by omega⟩ : Fin n) = x := Fin.ext (by dsimp; omega)
  simpa only [Equiv.Perm.one_apply] using hx ▸ hind (n - 1 - x.val) (by omega)

private lemma diagramSymmetry_C_eq_bot {n : ℕ} (hn : 3 ≤ n) :
    (TauCeti.DynkinType.C n).diagramSymmetry = ⊥ := by
  ext π; simp only [Subgroup.mem_bot, TauCeti.DynkinType.mem_diagramSymmetry_iff]
  refine ⟨fun hπ ↦ ?_, fun h i j ↦ by subst h; rfl⟩
  rw [TauCeti.DynkinType.cartanMatrix_C] at hπ
  change Equiv.Perm (Fin n) at π
  change ∀ i j : Fin n, CartanMatrix.C n (π i) (π j) = CartanMatrix.C n i j at hπ
  exact perm_eq_one_of_cartanMatrix_C hn π hπ

private lemma perm_eq_one_of_cartanMatrix_F4 (π : Equiv.Perm (Fin 4))
    (hπ : ∀ i j : Fin 4, CartanMatrix.F₄ (π i) (π j) = CartanMatrix.F₄ i j) : π = 1 := by
  have h12 : π 1 = 1 ∧ π 2 = 2 := by
    have hcm := hπ 1 2; change CartanMatrix.F₄ (π 1) (π 2) = -2 at hcm
    revert hcm; generalize π 1 = a; generalize π 2 = b'; fin_cases a <;> fin_cases b' <;> decide
  have h0 : π 0 = 0 := by
    have hp := hπ 0 1; rw [h12.1] at hp; change CartanMatrix.F₄ (π 0) 1 = -1 at hp
    have hne : π 0 ≠ 2 := fun h ↦ by have := π.injective (h.trans h12.2.symm); simp at this
    revert hp hne; generalize π 0 = a; fin_cases a <;> decide
  have h3 : π 3 = 3 := by
    have hp := hπ 3 2; rw [h12.2] at hp; change CartanMatrix.F₄ (π 3) 2 = -1 at hp
    have hne : π 3 ≠ 1 := fun h ↦ by have := π.injective (h.trans h12.1.symm); simp at this
    revert hp hne; generalize π 3 = a; fin_cases a <;> decide
  refine Equiv.Perm.ext fun x ↦ ?_
  fin_cases x <;> [exact h0; exact h12.1; exact h12.2; exact h3]

private lemma perm_eq_one_of_cartanMatrix_G2 (π : Equiv.Perm (Fin 2))
    (hπ : ∀ i j : Fin 2,
      CartanMatrix.G₂.transpose (π i) (π j) = CartanMatrix.G₂.transpose i j) : π = 1 := by
  have h01 : π 0 = 0 ∧ π 1 = 1 := by
    have hcm := hπ 0 1; change CartanMatrix.G₂.transpose (π 0) (π 1) = -1 at hcm
    revert hcm; generalize π 0 = a; generalize π 1 = b'; fin_cases a <;> fin_cases b' <;> decide
  refine Equiv.Perm.ext fun x ↦ ?_
  fin_cases x <;> [exact h01.1; exact h01.2]

private lemma diagramSymmetry_eq_bot_of_not_isSimplyLaced {t : TauCeti.DynkinType} (ht : t.Valid)
    (hnot : ¬ t.IsSimplyLaced) : t.diagramSymmetry = ⊥ := by
  rw [← TauCeti.DynkinType.lacingNumber_eq_one_iff] at hnot
  cases t with
  | A _ | D _ | E6 | E7 | E8 => simp at hnot
  | B n => exact diagramSymmetry_B_eq_bot (TauCeti.DynkinType.valid_B.mp ht)
  | C n => exact diagramSymmetry_C_eq_bot (TauCeti.DynkinType.valid_C.mp ht)
  | F4 =>
    ext π; simp only [Subgroup.mem_bot, TauCeti.DynkinType.mem_diagramSymmetry_iff]
    refine ⟨fun hπ ↦ ?_, fun h i j ↦ by subst h; rfl⟩
    rw [TauCeti.DynkinType.cartanMatrix_F4] at hπ
    change Equiv.Perm (Fin 4) at π
    change ∀ i j : Fin 4, CartanMatrix.F₄ (π i) (π j) = CartanMatrix.F₄ i j at hπ
    exact perm_eq_one_of_cartanMatrix_F4 π hπ
  | G2 =>
    ext π; simp only [Subgroup.mem_bot, TauCeti.DynkinType.mem_diagramSymmetry_iff]
    refine ⟨fun hπ ↦ ?_, fun h i j ↦ by subst h; rfl⟩
    rw [TauCeti.DynkinType.cartanMatrix_G2] at hπ
    change Equiv.Perm (Fin 2) at π
    change ∀ i j : Fin 2, CartanMatrix.G₂.transpose (π i) (π j) =
      CartanMatrix.G₂.transpose i j at hπ
    exact perm_eq_one_of_cartanMatrix_G2 π hπ

omit [Nonempty ι] in
private lemma isSimplyLaced_of_basedAut_ne_one [P.IsRootSystem] {τ : P.Aut}
    (hτ_mem : τ ∈ b.basedAut) (hτ_ne : τ ≠ 1) :
    (TauCeti.classifiedDynkinType b).IsSimplyLaced := by
  let t := TauCeti.classifiedDynkinType b
  have ht := TauCeti.valid_classifiedDynkinType b
  by_contra hnot
  have hbot := diagramSymmetry_eq_bot_of_not_isSimplyLaced ht hnot
  obtain ⟨e, he⟩ :=
    (TauCeti.hasCartanType_iff b t).mp (TauCeti.hasCartanType_classifiedDynkinType b)
  have hmaps : ∀ x : b.support, τ.indexEquiv x.1 ∈ b.support := fun x ↦ by
    rw [← Finset.mem_coe, ← b.mem_basedAut_iff.mp hτ_mem]
    exact ⟨x.1, x.2, rfl⟩
  let π : Equiv.Perm b.support :=
    Equiv.ofBijective (fun x : b.support ↦ ⟨τ.indexEquiv x.1, hmaps x⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun x y h ↦ Subtype.ext <|
        τ.indexEquiv.injective (congrArg Subtype.val h), rfl⟩)
  let πt : Equiv.Perm (Fin t.rank) := e.symm.trans (π.trans e)
  have hπt_mem : πt ∈ t.diagramSymmetry :=
    TauCeti.DynkinType.mem_diagramSymmetry_iff.mpr fun i j ↦ by
      have hp : b.cartanMatrix (π (e.symm i)) (π (e.symm j)) =
          b.cartanMatrix (e.symm i) (e.symm j) := by
        simp only [Base.cartanMatrixIn_def]
        exact Hom.pairingIn_indexEquiv τ.toHom ℤ (e.symm i).1 (e.symm j).1
      simp only [πt, Equiv.trans_apply]
      rw [← he (π (e.symm i)) (π (e.symm j)), hp, he, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
  rw [hbot, Subgroup.mem_bot] at hπt_mem
  have hπ_eq_one : π = 1 := by
    ext x
    have h := congrArg (fun f : Equiv.Perm (Fin t.rank) ↦ e.symm (f (e x))) hπt_mem
    simpa [πt] using h
  refine hτ_ne (b.eq_one_of_forall_indexEquiv_eq fun s hs ↦ ?_)
  have h1 := Equiv.Perm.ext_iff.mp hπ_eq_one ⟨s, hs⟩
  simpa [π] using congrArg Subtype.val h1

omit [CharZero K] in
private lemma invariantForm_weylGroup_smul {κ U V : Type*} [AddCommGroup U]
    [Module K U] [AddCommGroup V] [Module K V] {Q : RootPairing κ K U V}
    (BQ : Q.InvariantForm) (w : Q.weylGroup) (x y : U) :
    BQ.form (w • x) (w • y) = BQ.form x y := by
  obtain ⟨w, hw⟩ := w
  induction hw using weylGroup.induction generalizing x y with
  | mem k => exact BQ.isOrthogonal_reflection k x y
  | one => rfl
  | mul a b' ha hb iha ihb =>
    change BQ.form ((⟨a, ha⟩ : Q.weylGroup) • ((⟨b', hb⟩ : Q.weylGroup) • x))
      ((⟨a, ha⟩ : Q.weylGroup) • ((⟨b', hb⟩ : Q.weylGroup) • y)) = BQ.form x y
    rw [iha, ihb]

omit [Nonempty ι] [P.IsReduced] [P.IsIrreducible] in
lemma inv_restrictedRoot_invariantForm_exists {σ : P.Aut}
    (hnorm : P.IsNormalInvolution σ) :
    let : Fintype ι := Fintype.ofFinite ι
    let PR := P.restrictedRootPairing hnorm
    let Qind := PR.indivisiblePairing
    let B₀ := P.posRootForm ℤ
    ∃ B_ind : Qind.InvariantForm, ∀ u : PR.indivisibleRoots,
      B_ind.form (Qind.root u) (Qind.root u) = B₀.form u.1.1 u.1.1 := by
  let : Fintype ι := Fintype.ofFinite ι
  have : HasUniqueDiv M := .of_isTorsionFree K M
  have : HasUniqueDiv N := .of_isTorsionFree K N
  let PR := P.restrictedRootPairing hnorm
  let Qind := PR.indivisiblePairing
  let B₀ := P.posRootForm ℤ
  refine ⟨⟨B₀.form.compl₁₂ (P.antiFixedWeightSubmodule σ).subtype
    (P.antiFixedWeightSubmodule σ).subtype,
    ⟨fun x y ↦ B₀.symm.eq x.1 y.1⟩, fun u ↦ ?_, fun u x y ↦ ?_⟩, fun u ↦ ?_⟩
  · obtain ⟨j, hj_nf, hj⟩ := mem_restrictedRootSet_iff.mp u.1.2
    change B₀.form (Qind.root u : M) (Qind.root u : M) ≠ 0
    rw [PR.indivisiblePairing_root, P.coe_restrictedRootPairing_root hnorm, ← hj,
      restrictedRoot_def]
    let z : P.rootSpan ℤ := P.rootSpanMem ℤ j - P.rootSpanMem ℤ (σ.indexEquiv j)
    have hz_ne : z ≠ 0 := fun hz ↦ (P.mem_nonFixedRoots.mp hj_nf) <| P.root.injective <|
      (sub_eq_zero.mp (congrArg Subtype.val hz)).symm
    have hz_pos := P.posRootForm_posForm_pos_of_ne_zero ℤ hz_ne
    rw [show B₀.form (P.root j - P.root (σ.indexEquiv j))
        (P.root j - P.root (σ.indexEquiv j)) = B₀.form z.1 z.1 from rfl,
      ← B₀.algebraMap_posForm (x := z) (y := z), algebraMap_int_eq, Int.coe_castRingHom]
    exact Int.cast_ne_zero.mpr hz_pos.ne'
  · obtain ⟨i, hi_nf, hi_eq⟩ := mem_restrictedRootSet_iff.mp u.1.2
    obtain ⟨⟨w, -, -, hw_smul⟩, -⟩ := P.exists_weylGroup_commute_and_smul_restricted hnorm hi_nf
    have hrefl_eq : ∀ z : P.antiFixedWeightSubmodule σ,
        (Qind.reflection u z : M) = w • (z : M) := fun z ↦ by
      rw [PR.indivisiblePairing_reflection, PR.reflection_apply, Submodule.coe_sub,
        SetLike.val_smul, P.coe_restrictedRootPairing_root hnorm]
      change (z : M) - (PR.toLinearMap z (PR.coroot u.1)) • u.1.1 = w • (z : M)
      rw [P.restrictedRootPairing_toLinearMap_apply hnorm,
        P.coe_restrictedRootPairing_coroot_of_eq hnorm u.1 hi_nf hi_eq, ← hi_eq, hw_smul z.1 z.2]
    change B₀.toInvariantForm.form (Qind.reflection u x : M) (Qind.reflection u y : M) =
      B₀.toInvariantForm.form x.1 y.1
    rw [hrefl_eq x, hrefl_eq y, invariantForm_weylGroup_smul B₀.toInvariantForm w x.1 y.1]
  · change B₀.form (Qind.root u : M) (Qind.root u : M) = _
    rw [PR.indivisiblePairing_root, P.coe_restrictedRootPairing_root hnorm]

omit [Finite ι] [Nonempty ι] in
lemma rootLength_const_of_isSimplyLaced [Fintype ι] {t : TauCeti.DynkinType}
    (hct : TauCeti.HasCartanType P b t) (ht : t.Valid) (hsl : t.IsSimplyLaced) (u v : ι) :
    (P.posRootForm ℤ).rootLength u = (P.posRootForm ℤ).rootLength v := by
  let B₀ := P.posRootForm ℤ
  obtain ⟨s, -, hs⟩ := B₀.toInvariantForm.exists_range_apply_root_root_eq hct ht
  have hlac : t.lacingNumber = 1 := TauCeti.DynkinType.lacingNumber_eq_one_iff.mpr hsl
  rw [hlac, Int.cast_one, one_mul, Set.pair_eq_singleton] at hs
  have hu : B₀.form (P.root u) (P.root u) = s :=
    Set.mem_singleton_iff.mp (hs ▸ Set.mem_range_self u)
  have hv : B₀.form (P.root v) (P.root v) = s :=
    Set.mem_singleton_iff.mp (hs ▸ Set.mem_range_self v)
  exact FaithfulSMul.algebraMap_injective ℤ K
    (by rw [B₀.algebraMap_rootLength, B₀.algebraMap_rootLength]; exact hu.trans hv.symm)

lemma exists_half_highestRestrictedRoot [P.IsRootSystem] {σ : P.Aut}
    (hnorm : P.IsNormalInvolution σ) (hsplit : b.IsSplitInvolution σ) {i₀ : ι}
    (hi₀_split : i₀ ∈ b.splitSimpleSet σ) (hi₀_pair : P.pairingIn ℤ i₀ (σ.indexEquiv i₀) = 1)
    (hΘ_neg : P.root (σ.indexEquiv b.highestRoot) = -P.root b.highestRoot)
    (hle : let : Fintype ι := Fintype.ofFinite ι
      (P.posRootForm ℤ).rootLength i₀ ≤ (P.posRootForm ℤ).rootLength b.highestRoot) :
    let : Fintype ι := Fintype.ofFinite ι
    let PR := P.restrictedRootPairing hnorm
    let B₀ := P.posRootForm ℤ
    B₀.rootLength b.highestRoot = B₀.rootLength i₀ ∧
      ∃ η : P.restrictedRootSet σ, P.restrictedRoot σ b.highestRoot = (2 : K) • η.1 ∧
        PR.IsIndivisibleRoot η ∧ B₀.form η.1 η.1 = (B₀.rootLength i₀ : K) := by
  let : Fintype ι := Fintype.ofFinite ι
  let PR := P.restrictedRootPairing hnorm
  let Qind := PR.indivisiblePairing
  let bInd := b.restrictedSimpleBase hnorm hsplit
  let B₀ := P.posRootForm ℤ
  have hne : (b.splitSimpleSet σ).Nonempty := ⟨i₀, hi₀_split⟩
  have hi₀_nf : i₀ ∈ P.nonFixedRoots σ :=
    P.mem_nonFixedRoots.mpr (b.mem_splitSimpleSet.mp hi₀_split).2
  let := b.isIrreducible_indivisible_restrictedRootPairing hnorm hsplit hne
  obtain ⟨B_ind, hB_ind⟩ := inv_restrictedRoot_invariantForm_exists hnorm
  let vi : bInd.support := ⟨_, b.splitSimple_mk_mem_support hnorm hsplit hi₀_split⟩
  have : Nonempty PR.indivisibleRoots := ⟨vi.1⟩
  have hvi_mult : PR.IsMultipliableRoot vi.1.1 := b.splitSimple_isMultipliableRoot hnorm hsplit
    hi₀_split ((P.two_smul_restrictedRoot_mem_iff hnorm hi₀_nf).mpr hi₀_pair)
  obtain ⟨htype, -, -, -⟩ :=
    b.restrictedSimpleBase_type_of_isMultipliableRoot hnorm hsplit hne hvi_mult
  have hlac_ind : (TauCeti.classifiedDynkinType bInd).lacingNumber ≤ 2 := by
    rcases htype with hA1 | ⟨r, -, hBr⟩ <;> [rw [hA1]; rw [hBr]] <;> simp
  have hΘ_nf := b.highestRoot_mem_nonFixedRoots hsplit hne
  let Θv : P.restrictedRootSet σ :=
    ⟨P.restrictedRoot σ b.highestRoot,
      mem_restrictedRootSet_iff.mpr ⟨b.highestRoot, hΘ_nf, rfl⟩⟩
  have hΘbar_len : B₀.form Θv.1 Θv.1 = ((4 * B₀.rootLength b.highestRoot : ℤ) : K) := by
    have h : Θv.1 = (2 : K) • P.root b.highestRoot := by
      dsimp only [Θv]; rw [restrictedRoot_def, hΘ_neg, sub_neg_eq_add, ← two_smul K]
    rw [h]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, ← B₀.algebraMap_rootLength,
      algebraMap_int_eq, eq_intCast]
    push_cast; ring
  have hvi_len : B_ind.form (Qind.root vi.1) (Qind.root vi.1) = (B₀.rootLength i₀ : K) := by
    rw [hB_ind vi.1]
    have hform := P.rootForm_restrictedRoot_self_of_pairingIn_one B₀
      (fun x y ↦ σ.toHom.rootForm_weightMap x y) hi₀_pair
    change B₀.form (P.restrictedRoot σ i₀) (P.restrictedRoot σ i₀) = _
    rw [hform, ← B₀.algebraMap_rootLength, algebraMap_int_eq, eq_intCast]
  obtain ⟨s, -, hs⟩ := B_ind.exists_range_apply_root_root_eq
    (TauCeti.hasCartanType_classifiedDynkinType bInd) (TauCeti.valid_classifiedDynkinType bInd)
  obtain ⟨u, hu⟩ := Set.mem_range.mp (hs.symm ▸ Set.mem_insert s _)
  have hu_mem : u.1.1 ∈ P.rootSpan ℤ := by
    obtain ⟨j, -, hj⟩ := mem_restrictedRootSet_iff.mp u.1.2
    rw [← hj, restrictedRoot_def]
    exact sub_mem (subset_span ⟨j, rfl⟩) (subset_span ⟨σ.indexEquiv j, rfl⟩)
  let zu : P.rootSpan ℤ := ⟨u.1.1, hu_mem⟩
  have hzu_ne : zu ≠ 0 := fun hz ↦ PR.ne_zero u.1 <| Subtype.ext <| by
    rw [P.coe_restrictedRootPairing_root hnorm]; exact congrArg Subtype.val hz
  let q := B₀.posForm zu zu
  have hq_pos : 0 < q := P.posRootForm_posForm_pos_of_ne_zero ℤ hzu_ne
  have hq_eq : (q : K) = s := by
    rw [← hu, hB_ind u]
    change _ = B₀.form zu.1 zu.1
    rw [← B₀.algebraMap_posForm (x := zu) (y := zu), algebraMap_int_eq, Int.coe_castRingHom]
  have hmem_ind (w : PR.indivisibleRoots) : B_ind.form (Qind.root w) (Qind.root w) = (q : K) ∨
      B_ind.form (Qind.root w) (Qind.root w) =
        (((TauCeti.classifiedDynkinType bInd).lacingNumber * q : ℤ) : K) := by
    have hw := hs ▸ Set.mem_range_self w
    dsimp only [Qind]
    simpa [hq_eq] using hw
  have hΘ_div : ¬ PR.IsIndivisibleRoot Θv := by
    intro hΘ_ind
    let Θi : PR.indivisibleRoots := ⟨Θv, PR.mem_indivisibleRoots.mpr hΘ_ind⟩
    have hi₀_le : B₀.rootLength i₀ = q ∨
        B₀.rootLength i₀ = (TauCeti.classifiedDynkinType bInd).lacingNumber * q := by
      have h := hmem_ind vi.1; rw [hvi_len] at h
      rcases h with h | h
      · exact Or.inl (Int.cast_injective h)
      · exact Or.inr (Int.cast_injective h)
    have hΘi_mem : 4 * B₀.rootLength b.highestRoot = q ∨
        4 * B₀.rootLength b.highestRoot =
          (TauCeti.classifiedDynkinType bInd).lacingNumber * q := by
      have h := hmem_ind Θi; rw [hB_ind Θi, hΘbar_len] at h
      rcases h with h | h
      · exact Or.inl (Int.cast_injective h)
      · exact Or.inr (Int.cast_injective h)
    have hpos1 : 0 < B₀.rootLength i₀ := B₀.rootLength_pos i₀
    have hle' : B₀.rootLength i₀ ≤ B₀.rootLength b.highestRoot := hle
    have hlac_ge1 : 1 ≤ (TauCeti.classifiedDynkinType bInd).lacingNumber := by
      rcases htype with hA1 | ⟨r, -, hBr⟩ <;> [rw [hA1]; rw [hBr]] <;> simp
    rcases hi₀_le with h1 | h2 <;> rcases hΘi_mem with ha | hb <;> nlinarith
  obtain ⟨η, hη⟩ := (PR.isDivisibleRoot_iff).mp ((PR.not_isIndivisibleRoot_iff).mp hΘ_div)
  have hη_ind : PR.IsIndivisibleRoot η := PR.isIndivisibleRoot_of_root_eq_two_smul hη
  have hη_mult : PR.IsMultipliableRoot η := (PR.isMultipliableRoot_iff).mpr ⟨Θv, hη⟩
  let ηi : PR.indivisibleRoots := ⟨η, PR.mem_indivisibleRoots.mpr hη_ind⟩
  obtain ⟨s', hs'_supp, w, hw⟩ := TauCeti.exists_mem_support_weylGroupToPerm_eq bInd ηi
  have hs'_mult : PR.IsMultipliableRoot s'.1 := by
    have hw_smul : Qind.root (Qind.weylGroupToPerm w s') =
        PR.indivisibleWeylGroupEquiv w • PR.root s'.1 := by
      rw [PR.indivisibleWeylGroupEquiv_smul, ← PR.indivisiblePairing_root s',
        ← Qind.weylGroup_apply_root]
    rw [hw, PR.indivisiblePairing_root] at hw_smul
    have hperm : PR.weylGroupToPerm (PR.indivisibleWeylGroupEquiv w) s'.1 = η :=
      PR.root.injective (by rw [← PR.weylGroup_apply_root]; exact hw_smul.symm)
    have hpres : ∀ g : PR.weylGroup, ∀ z : P.restrictedRootSet σ,
        PR.IsMultipliableRoot (PR.weylGroupToPerm g z) ↔ PR.IsMultipliableRoot z := fun g ↦ by
      obtain ⟨g, hg⟩ := g
      induction hg using weylGroup.induction with
      | mem k => intro z; exact PR.isMultipliableRoot_reflectionPerm_iff k z
      | one => intro z; simp
      | mul g₁ g₂ hg₁ hg₂ ih₁ ih₂ =>
        intro z
        change PR.IsMultipliableRoot (PR.weylGroupToPerm (⟨g₁, hg₁⟩ * ⟨g₂, hg₂⟩) z) ↔ _
        rw [map_mul, Equiv.Perm.mul_apply, ih₁, ih₂]
    exact (hpres (PR.indivisibleWeylGroupEquiv w) s'.1).mp (hperm.symm ▸ hη_mult)
  have hs'_eq : (⟨s', hs'_supp⟩ : bInd.support) = vi :=
    b.unique_isMultipliableRoot_restrictedSimpleBase hnorm hsplit hne hs'_mult hvi_mult
  have hη_len : B_ind.form (Qind.root ηi) (Qind.root ηi) =
      B_ind.form (Qind.root vi.1) (Qind.root vi.1) := by
    rw [← hw, ← Qind.weylGroup_apply_root, invariantForm_weylGroup_smul B_ind w,
      show s' = vi.1 from congrArg Subtype.val hs'_eq]
  have hΘ_2η : P.restrictedRoot σ b.highestRoot = (2 : K) • η.1 := by
    have h := congrArg Subtype.val hη
    dsimp only [PR] at h
    rwa [P.coe_restrictedRootPairing_root hnorm, SetLike.val_smul,
      P.coe_restrictedRootPairing_root hnorm] at h
  have hΘ_4η : B₀.form Θv.1 Θv.1 = 4 * B₀.form η.1 η.1 := by
    rw [show Θv.1 = (2 : K) • η.1 from hΘ_2η]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  have hη_B₀ : B₀.form η.1 η.1 = (B₀.rootLength i₀ : K) := by
    rw [← hB_ind ηi, hη_len, hvi_len]
  have h4_eq : ((4 * B₀.rootLength b.highestRoot : ℤ) : K) = ((4 * B₀.rootLength i₀ : ℤ) : K) := by
    rw [← hΘbar_len, hΘ_4η, hη_B₀]; push_cast; ring
  have hlen_eq : B₀.rootLength b.highestRoot = B₀.rootLength i₀ := by
    have := Int.cast_injective h4_eq; omega
  exact ⟨hlen_eq, η, hΘ_2η, hη_ind, hη_B₀⟩

/-- **Satake exceptional characterization when `P_{Φ̄}` is non-reduced
(`thm:restricted-root-exceptional-coefficients` (3a))**: for a Satake involution `σ` relative to `b`
with `¬ (P.restrictedRootPairing hnorm).IsReduced`, the following are equivalent:
1. `(b, σ)` is exceptional;
2. `σ(Θ) = -Θ`;
3. `P` is simply laced (`(TauCeti.classifiedDynkinType b).IsSimplyLaced`). -/
theorem isExceptionalInvolution_tfae_of_not_isReduced [P.IsRootSystem] {σ : P.Aut}
    (hnorm : P.IsNormalInvolution σ) (hsat : b.IsSatakeInvolution σ)
    (hnot_red : ¬ (P.restrictedRootPairing hnorm).IsReduced) :
    List.TFAE
      [b.IsExceptionalInvolution σ,
       P.root (σ.indexEquiv b.highestRoot) = -P.root b.highestRoot,
       (TauCeti.classifiedDynkinType b).IsSimplyLaced] := by
  let : Fintype ι := Fintype.ofFinite ι
  have hsplit : b.IsSplitInvolution σ := ((b.isSatakeInvolution_def σ).mp hsat).1
  obtain ⟨i₀, hi₀_split, hi₀_pair⟩ :=
    ((b.not_isReduced_restrictedRootPairing_iff hnorm hsplit).out 1 2).mp hnot_red
  have hi₀_nf : i₀ ∈ P.nonFixedRoots σ :=
    P.mem_nonFixedRoots.mpr (b.mem_splitSimpleSet.mp hi₀_split).2
  have hpair_pos : 0 < P.pairingIn ℤ i₀ (σ.indexEquiv i₀) := by omega
  have hi₀_ne : i₀ ≠ σ.indexEquiv i₀ := fun h ↦ (b.mem_splitSimpleSet.mp hi₀_split).2 h.symm
  obtain ⟨γ, hγ⟩ := P.root_sub_root_mem_of_pairingIn_pos hpair_pos hi₀_ne
  have hγ_eq : P.restrictedRoot σ i₀ = P.root γ := by rw [restrictedRoot_def, hγ]
  have hγ_neg : P.root (σ.indexEquiv γ) = -P.root γ := by
    rw [← Hom.root_weightMap_apply P P γ σ.toHom, ← hγ_eq]
    exact P.mem_antiFixedWeightSubmodule.mp
      (P.restrictedRoot_mem_antiFixedWeightSubmodule ((b.isSplitInvolution_def σ).mp hsplit).1 i₀)
  tfae_have 1 → 3 := fun hex ↦ by
    obtain ⟨i, hi⟩ := (b.isExceptionalInvolution_def σ).mp hex
    obtain ⟨hbased, -, -⟩ := b.satakeDiagramAut_mem_basedAut hsplit
    have hne_one : b.satakeDiagramAut σ ≠ 1 := fun h1 ↦ by
      have hfix : (b.satakeDiagramAut σ).indexEquiv i = i := by rw [h1]; rfl
      exact ((b.isExceptionalSimpleRoot_def σ i).mp hi).2.1 hfix
    exact b.isSimplyLaced_of_basedAut_ne_one hbased hne_one
  tfae_have 3 → 2 := fun hsl ↦ by
    let B₀ := P.posRootForm ℤ
    have hconst := b.rootLength_const_of_isSimplyLaced
      (TauCeti.hasCartanType_classifiedDynkinType b) (TauCeti.valid_classifiedDynkinType b) hsl
    have hγ_long : P.IsLongRoot B₀ γ := (P.isLongRoot_def B₀ γ).mpr fun u ↦ (hconst u γ).le
    exact (b.highestRoot_neg_iff_exists_isLongRoot_neg hnorm hsplit B₀).mpr ⟨γ, hγ_long, hγ_neg⟩
  tfae_have 2 → 1 := fun hΘ_neg ↦ by
    by_contra hnot_ex
    have h2 : (2 : K) • P.restrictedRoot σ i₀ ∈ P.restrictedRootSet σ :=
      (P.two_smul_restrictedRoot_mem_iff hnorm hi₀_nf).mpr hi₀_pair
    have hbar_fix : (b.satakeDiagramAut σ).indexEquiv i₀ = i₀ := by
      by_contra hne_bar
      exact hnot_ex ((b.isExceptionalInvolution_iff_satakeDiagramAut_ne_of_two_smul_mem hnorm
        hsplit hi₀_split h2).mpr hne_bar)
    obtain ⟨k, hk_comp, δ, hδ⟩ :=
      ((b.isSatakeInvolution_def σ).mp hsat).2.2 i₀ hi₀_split hbar_fix γ hγ_eq
    have hpair_γk : P.toLinearMap (P.root γ) (P.coroot k) = 0 := by
      rw [← hγ_eq]
      exact (b.pairing_restrictedRoot_compact_and_split hsplit hi₀_split).1 k hk_comp
    let B₀ := P.posRootForm ℤ
    have hform_γk : B₀.form (P.root γ) (P.root k) = 0 := by
      have h2' := B₀.two_mul_apply_root_root γ k
      rw [← P.root_coroot_eq_pairing, hpair_γk, zero_mul] at h2'
      exact (mul_eq_zero.mp h2').resolve_left two_ne_zero
    have hsymm : B₀.form (P.root k) (P.root γ) = 0 := by
      simpa only [RingHom.id_apply, hform_γk] using B₀.symm.eq (P.root k) (P.root γ)
    have hδ_len : B₀.rootLength δ = B₀.rootLength γ + B₀.rootLength k := by
      apply FaithfulSMul.algebraMap_injective ℤ K
      rw [map_add, B₀.algebraMap_rootLength, B₀.algebraMap_rootLength,
        B₀.algebraMap_rootLength, hδ, map_sub, map_sub, LinearMap.sub_apply,
        LinearMap.sub_apply, hform_γk, hsymm]
      ring
    have hk_pos : 0 < B₀.rootLength k := B₀.rootLength_pos k
    have hγ_lt_δ : B₀.rootLength γ < B₀.rootLength δ := by omega
    have hγ_eq_i₀ : B₀.rootLength γ = B₀.rootLength i₀ :=
      FaithfulSMul.algebraMap_injective ℤ K <| by
        have hform := P.rootForm_restrictedRoot_self_of_pairingIn_one B₀
          (fun x y ↦ σ.toHom.rootForm_weightMap x y) hi₀_pair
        rw [hγ_eq] at hform
        rw [B₀.algebraMap_rootLength, B₀.algebraMap_rootLength]
        exact hform
    have h2γ_le_Θ : 2 * B₀.rootLength γ ≤ B₀.rootLength b.highestRoot := by
      obtain ⟨s, -, hs⟩ := B₀.toInvariantForm.exists_range_apply_root_root_eq
        (TauCeti.hasCartanType_classifiedDynkinType b) (TauCeti.valid_classifiedDynkinType b)
      have hlac_ge : 2 ≤ (TauCeti.classifiedDynkinType b).lacingNumber := by
        have hnot_sl : ¬ (TauCeti.classifiedDynkinType b).IsSimplyLaced := fun hsl ↦ by
          have h := b.rootLength_const_of_isSimplyLaced
            (TauCeti.hasCartanType_classifiedDynkinType b) (TauCeti.valid_classifiedDynkinType b)
            hsl γ δ
          change B₀.rootLength γ = B₀.rootLength δ at h
          omega
        cases hty : TauCeti.classifiedDynkinType b <;> simp_all
      obtain ⟨u₀, hu₀⟩ := Set.mem_range.mp (hs.symm ▸ Set.mem_insert s _)
      set m := B₀.rootLength u₀
      have hm_eq : (m : K) = s := by rw [← hu₀]; exact B₀.algebraMap_rootLength u₀
      have hm_pos : 0 < m := B₀.rootLength_pos u₀
      have hm_mem (u : ι) : B₀.rootLength u = m ∨
          B₀.rootLength u = (TauCeti.classifiedDynkinType b).lacingNumber * m := by
        have hu : B₀.form (P.root u) (P.root u) ∈
            ({(m : K), ((TauCeti.classifiedDynkinType b).lacingNumber : K) * (m : K)} :
              Set K) := by
          rw [hm_eq]; exact hs ▸ Set.mem_range_self u
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, ← B₀.algebraMap_rootLength,
          algebraMap_int_eq, eq_intCast] at hu
        rcases hu with hu | hu
        · exact Or.inl (Int.cast_injective hu)
        · exact Or.inr (Int.cast_injective (α := K) (by push_cast; exact hu))
      obtain ⟨u_long, hu_long⟩ := Set.mem_range.mp
        (hs.symm ▸ Set.mem_insert_of_mem s (Set.mem_singleton _))
      have hu_eq : B₀.rootLength u_long =
          (TauCeti.classifiedDynkinType b).lacingNumber * m :=
        FaithfulSMul.algebraMap_injective ℤ K <| by
          change algebraMap ℤ K (B₀.rootLength u_long) = _
          rw [B₀.algebraMap_rootLength]
          dsimp only [RootPositiveForm.toInvariantForm] at hu_long
          rw [hu_long, ← hm_eq, map_mul]
          simp only [algebraMap_int_eq, eq_intCast]
      have hΘ_long := (P.isLongRoot_def B₀ b.highestRoot).mp (b.isLongRoot_highestRoot B₀)
      have hΘ_eq : B₀.rootLength b.highestRoot =
          (TauCeti.classifiedDynkinType b).lacingNumber * m := by
        have h1 := hΘ_long u_long
        rw [hu_eq] at h1
        rcases hm_mem b.highestRoot with hΘ1 | hΘ2
        · nlinarith
        · exact hΘ2
      have hγ_eq_m : B₀.rootLength γ = m := by
        rcases hm_mem γ with hγ1 | hγ2
        · exact hγ1
        · rcases hm_mem δ with hδ1 | hδ2 <;> nlinarith
      nlinarith
    have hpos_γ : 0 < B₀.rootLength γ := B₀.rootLength_pos γ
    obtain ⟨hbad, -⟩ := b.exists_half_highestRestrictedRoot hnorm hsplit hi₀_split hi₀_pair hΘ_neg
      (by change B₀.rootLength i₀ ≤ B₀.rootLength b.highestRoot; omega)
    change B₀.rootLength b.highestRoot = B₀.rootLength i₀ at hbad
    omega
  tfae_finish

/-- **Unconditional Satake exceptional characterization
(`thm:restricted-root-exceptional-coefficients` (3a))**: for a Satake involution `σ`, `(b, σ)` is
exceptional iff `P` is simply laced and `P_{Φ̄}` is non-reduced. -/
theorem isExceptionalInvolution_iff_isSimplyLaced_and_not_isReduced [P.IsRootSystem] {σ : P.Aut}
    (hnorm : P.IsNormalInvolution σ) (hsat : b.IsSatakeInvolution σ) :
    b.IsExceptionalInvolution σ ↔
      (TauCeti.classifiedDynkinType b).IsSimplyLaced ∧
        ¬ (P.restrictedRootPairing hnorm).IsReduced :=
  ⟨fun hex ↦ by
    have hnot := b.not_isReduced_of_isExceptionalInvolution hnorm
      ((b.isSatakeInvolution_def σ).mp hsat).1 hex
    exact ⟨((b.isExceptionalInvolution_tfae_of_not_isReduced hnorm hsat hnot).out 1 3).mp hex,
      hnot⟩,
   fun ⟨hsl, hnot⟩ ↦
    ((b.isExceptionalInvolution_tfae_of_not_isReduced hnorm hsat hnot).out 3 1).mp hsl⟩

end SatakeExceptional

end Base

end RootPairing
