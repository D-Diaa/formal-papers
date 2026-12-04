module

public import Mathlib.LinearAlgebra.RootSystem.BaseExists
public import PaperLib.LinearAlgebra.RootSystem.NonReduced
public import PaperLib.LinearAlgebra.RootSystem.RestrictedRoot.Satake
public import TauCeti.LinearAlgebra.RootSystem.FiniteType.Irreducible
public import TauCeti.LinearAlgebra.RootSystem.HighestRoot.Basic
import TauCeti.LinearAlgebra.RootSystem.HomInvariance
import TauCeti.LinearAlgebra.RootSystem.InvariantForm.Hom
import TauCeti.LinearAlgebra.RootSystem.Weyl.Orbit.Basic

/-!
# Restricted Root Systems, Bases, Irreducibility, Longest Element, and Non-Reducedness

This module formalizes parts (2a–c), (3), and (4b)
(with parts (1a–c, 2a, 4a, 4c) exported from `RestrictedRoot.Satake`):
* **(2a–b)** Diagonal pairing `toLinearMap_restrictedRoot_restrictedCoroot`, perfect anti-fixed
  pairing (`isPerfPair_antiFixedSubmodules`), the crystallographic restricted root pairing
  `restrictedRootPairing` on `(M^{-σ}, N^{-σ})` with `σ`-commuting Weyl reflections
  (`exists_weylGroup_commute_and_smul_restricted`), `instIsRootSystemRestrictedRootPairing`, and
  the canonical equivalence `restrictedRootPairingEquivHalf` with `halfRestrictedRootPairing`.
* **(2c)** Simple bases `Base.restrictedSimpleBase` of `(P_{\overline{Φ}})_{\mathrm{ind}}` and
  `Base.unmultipliableSimpleBase` of `(P_{\overline{Φ}})_{\mathrm{unm}}` (with simple coroots
  `unmultipliableRestrictedCoroot`), irreducibility (`Base.isIrreducible_restrictedRootPairing`),
  and highest restricted root (`Base.restrictedRoot_highestRoot_sub_mem`).
* **(3)** Longest-element commutation (`Base.commute_longestElement`), opposition stabilization of
  `Δ₀` (`Base.opposition_mapsTo_compactSimpleSet`), and `w₀ • Θ̄ = -Θ̄`
  (`Base.longestElement_restrictedRoot_highestRoot`).
* **(4b)** Non-reducedness characterization (`Base.not_isReduced_restrictedRootPairing_iff`).
-/

public section

open Function Module Set Submodule
open scoped IsDomain

noncomputable section

namespace RootPairing

/-! ### 1. Perfect Anti-Fixed Pairing and Restricted Root Pairing (2a–b) -/

section RestrictedPairing

private lemma bijective_compl₁₂_ker_add {R M N : Type*} [CommRing R] [Invertible (2 : R)]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (p : M →ₗ[R] N →ₗ[R] R) [p.IsPerfPair] (fM : M ≃ₗ[R] M) (fN : N ≃ₗ[R] N)
    (hfM : ∀ x, fM (fM x) = x) (hfN : ∀ y, fN (fN y) = y)
    (hadj : ∀ x y, p (fM x) (fN y) = p x y) :
    Bijective (p.compl₁₂ (LinearMap.ker (LinearMap.id + fM.toLinearMap)).subtype
      (LinearMap.ker (LinearMap.id + fN.toLinearMap)).subtype) := by
  set U := LinearMap.ker (LinearMap.id + fM.toLinearMap)
  set V := LinearMap.ker (LinearMap.id + fN.toLinearMap)
  have hmemU (x : M) : x ∈ U ↔ fM x = -x := by
    simp [U, LinearMap.mem_ker, add_comm x, add_eq_zero_iff_eq_neg]
  have hmemV (y : N) : y ∈ V ↔ fN y = -y := by
    simp [V, LinearMap.mem_ker, add_comm y, add_eq_zero_iff_eq_neg]
  let πU : M →ₗ[R] U := (⅟(2 : R) • (LinearMap.id - fM.toLinearMap)).codRestrict U fun x ↦ by
    rw [hmemU]; change fM (⅟(2 : R) • (x - fM x)) = -(⅟(2 : R) • (x - fM x))
    rw [map_smul, map_sub, hfM, ← smul_neg, neg_sub]
  let πV : N →ₗ[R] V := (⅟(2 : R) • (LinearMap.id - fN.toLinearMap)).codRestrict V fun y ↦ by
    rw [hmemV]; change fN (⅟(2 : R) • (y - fN y)) = -(⅟(2 : R) • (y - fN y))
    rw [map_smul, map_sub, hfN, ← smul_neg, neg_sub]
  refine ⟨fun u₁ u₂ hu ↦ ?_, fun φ ↦ ?_⟩
  · have h0 := sub_eq_zero.mpr hu; rw [← map_sub] at h0
    set u := u₁ - u₂
    suffices h : u.1 = 0 from sub_eq_zero.mp (Subtype.ext h)
    refine p.toPerfPair.injective (LinearMap.ext fun y ↦ ?_)
    have hv : p u.1 ((πV y).1) = 0 := DFunLike.congr_fun h0 (πV y)
    have h1 : p u.1 (y - fN y) = 0 := by
      simpa [πV, map_smul, smul_eq_mul, ← mul_assoc] using congrArg ((2 : R) * ·) hv
    have h2 : p u.1 (fN y) = -p u.1 y := by
      rw [← hadj u.1 (fN y), hfN, (hmemU u.1).mp u.2, map_neg, LinearMap.neg_apply]
    have htwo : (2 : R) * p u.1 y = 0 := by rw [map_sub, h2] at h1; linear_combination h1
    simpa [← mul_assoc] using congrArg (⅟(2 : R) * ·) htwo
  · let x₀ : M := p.toPerfPair.symm (φ ∘ₗ πV)
    refine ⟨πU x₀, LinearMap.ext fun v ↦ ?_⟩
    have hv_eq : πV v.1 = v := Subtype.ext <| by
      simp [πV, (hmemV v.1).mp v.2, sub_neg_eq_add, ← two_smul R, smul_smul]
    have hx₀ (y : N) : p x₀ y = φ (πV y) := by
      change p.toPerfPair x₀ y = _; rw [p.toPerfPair.apply_symm_apply]; rfl
    have hfM_v : p (fM x₀) v.1 = -p x₀ v.1 := by
      rw [← hadj (fM x₀) v.1, hfM, (hmemV v.1).mp v.2, map_neg]
    calc p.compl₁₂ U.subtype V.subtype (πU x₀) v
        = ⅟(2 : R) * (p x₀ v.1 - p (fM x₀) v.1) := by simp [πU, map_sub]
      _ = p x₀ v.1 := by rw [hfM_v, sub_neg_eq_add, ← two_mul, ← mul_assoc, invOf_mul_self, one_mul]
      _ = φ v := by rw [hx₀, hv_eq]

variable {ι K M N : Type*} [Field K] [CharZero K] [Finite ι]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  (P : RootPairing ι K M N) [P.IsCrystallographic] [P.IsReduced]

omit [Finite ι] [P.IsCrystallographic] [P.IsReduced] in
/-- **Perfect anti-fixed pairing (`thm:restricted-root-system-structure` (2b))**: restricting
`P.toLinearMap` to `(M^{-σ}, N^{-σ})` gives a perfect bilinear pairing when `σ² = 1`. -/
theorem isPerfPair_antiFixedSubmodules {σ : P.Aut} (hσ : P.IsRootInvolution σ) :
    (P.toLinearMap.compl₁₂ (P.antiFixedWeightSubmodule σ).subtype
      (P.antiFixedCoweightSubmodule σ).subtype).IsPerfPair := by
  let := invertibleOfNonzero (two_ne_zero' K)
  have h1 := bijective_compl₁₂_ker_add P.toLinearMap σ.weightEquiv σ.coweightEquiv
    hσ.weightEquiv_apply_self hσ.coweightEquiv_apply_self
    (fun x y ↦ by rw [σ.toLinearMap_weightEquiv, hσ.coweightEquiv_apply_self])
  have h2 := bijective_compl₁₂_ker_add P.flip.toLinearMap σ.coweightEquiv σ.weightEquiv
    hσ.coweightEquiv_apply_self hσ.weightEquiv_apply_self fun y x ↦ by
      change P.toLinearMap (σ.weightEquiv x) (σ.coweightEquiv y) = P.toLinearMap x y
      rw [σ.toLinearMap_weightEquiv, hσ.coweightEquiv_apply_self]
  have hsubW : P.antiFixedWeightSubmodule σ =
      LinearMap.ker (LinearMap.id + σ.weightEquiv.toLinearMap) :=
    Submodule.ext fun x ↦ by
      simp [mem_antiFixedWeightSubmodule, LinearMap.mem_ker, add_comm x, add_eq_zero_iff_eq_neg]
  have hsubC : P.antiFixedCoweightSubmodule σ =
      LinearMap.ker (LinearMap.id + σ.coweightEquiv.toLinearMap) :=
    Submodule.ext fun y ↦ by
      simp [mem_antiFixedCoweightSubmodule, LinearMap.mem_ker, add_comm y, add_eq_zero_iff_eq_neg]
  rw [hsubW, hsubC]
  exact ⟨h1, h2⟩

omit [CharZero K] [Finite ι] [P.IsCrystallographic] [P.IsReduced] in
private lemma pairing_indexEquiv_right {σ : P.Aut} (hσ : P.IsRootInvolution σ) (j i : ι) :
    P.pairing (σ.indexEquiv j) i = P.pairing j (σ.indexEquiv i) := by
  have h1 : P.pairing (σ.indexEquiv j) (σ.indexEquiv (σ.indexEquiv i)) =
      P.pairing j (σ.indexEquiv i) := σ.toHom.pairing
  rwa [hσ.indexEquiv_apply_self] at h1

omit [P.IsReduced] in
private lemma two_sub_pairing_ne_zero {σ : P.Aut} (hnorm : P.IsNormalInvolution σ)
    {i : ι} (hi : i ∈ P.nonFixedRoots σ) : (2 : K) - P.pairing i (σ.indexEquiv i) ≠ 0 := by
  rw [← P.algebraMap_pairingIn ℤ, algebraMap_int_eq, Int.coe_castRingHom]
  rcases P.trichotomy_of_isNormalInvolution hnorm hi with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;>
    (rw [h]; norm_num)

omit [CharZero K] [Finite ι] [P.IsCrystallographic] [P.IsReduced] in
private lemma rootForm_restrictedRoot_self [Fintype ι] {σ : P.Aut} (hσ : P.IsRootInvolution σ)
    (i : ι) :
    P.RootForm (P.restrictedRoot σ i) (P.restrictedRoot σ i) =
      (2 - P.pairing i (σ.indexEquiv i)) * P.RootForm (P.root i) (P.root i) := by
  have hlen : P.RootForm (P.root (σ.indexEquiv i)) (P.root (σ.indexEquiv i)) =
      P.RootForm (P.root i) (P.root i) := by
    rw [← Hom.root_weightMap_apply P P i σ.toHom]
    exact σ.toHom.rootForm_weightMap (P.root i) (P.root i)
  have h2cross : 2 * P.RootForm (P.root i) (P.root (σ.indexEquiv i)) =
      P.pairing i (σ.indexEquiv i) * P.RootForm (P.root i) (P.root i) := by
    have hpol := congrArg (P.toLinearMap (P.root (σ.indexEquiv i))) (P.rootForm_self_smul_coroot i)
    rw [map_smul, map_nsmul, P.toLinearMap_apply_apply_Polarization, root_coroot_eq_pairing,
      smul_eq_mul, nsmul_eq_mul] at hpol
    have hp := P.pairing_indexEquiv_right hσ i i
    rw [hp] at hpol; linear_combination -hpol
  have hsymm : P.RootForm (P.root (σ.indexEquiv i)) (P.root i) =
      P.RootForm (P.root i) (P.root (σ.indexEquiv i)) := (P.rootForm_symmetric).eq _ _
  rw [restrictedRoot_def, map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply, hsymm, hlen]
  linear_combination -h2cross

omit [Finite ι] [P.IsReduced] in
private lemma restrictedCoroot_eq_polarization [Fintype ι] {σ : P.Aut}
    (hnorm : P.IsNormalInvolution σ) {i : ι} (hi : i ∈ P.nonFixedRoots σ) :
    P.restrictedCoroot σ i =
      (P.RootForm (P.restrictedRoot σ i) (P.restrictedRoot σ i))⁻¹ •
        ((2 : K) • P.Polarization (P.restrictedRoot σ i)) ∧
    P.RootForm (P.restrictedRoot σ i) (P.restrictedRoot σ i) ≠ 0 := by
  have : Finite ι := inferInstance
  obtain ⟨hinv, _⟩ := (P.isNormalInvolution_def σ).mp hnorm
  have hlen_ne : P.RootForm (P.root i) (P.root i) ≠ 0 :=
    (P.posRootForm ℤ).form_apply_root_ne_zero i
  have h2ne := P.two_sub_pairing_ne_zero hnorm hi
  have hrf := P.rootForm_restrictedRoot_self hinv i
  have hrf_ne : P.RootForm (P.restrictedRoot σ i) (P.restrictedRoot σ i) ≠ 0 :=
    hrf ▸ mul_ne_zero h2ne hlen_ne
  have hpol : P.RootForm (P.root i) (P.root i) • (P.coroot i - P.coroot (σ.indexEquiv i)) =
      (2 : K) • P.Polarization (P.restrictedRoot σ i) := by
    have h1 := P.rootForm_self_smul_coroot i
    have h2 := P.rootForm_self_smul_coroot (σ.indexEquiv i)
    have hlen : P.RootForm (P.root (σ.indexEquiv i)) (P.root (σ.indexEquiv i)) =
        P.RootForm (P.root i) (P.root i) := by
      rw [← Hom.root_weightMap_apply P P i σ.toHom]
      exact σ.toHom.rootForm_weightMap (P.root i) (P.root i)
    rw [hlen] at h2
    rw [smul_sub, h1, h2, restrictedRoot_def, map_sub, two_nsmul, two_nsmul, two_smul]; abel
  refine ⟨?_, hrf_ne⟩
  rw [← hpol, hrf, mul_inv_rev, mul_comm (P.RootForm _ _)⁻¹, mul_smul, inv_smul_smul₀ hlen_ne,
    restrictedCoroot_def]

omit [P.IsReduced] in
/-- **Diagonal restricted root-coroot pairing (`thm:restricted-root-system-structure` (2a))**:
for any normal root involution `σ` and `i ∈ P.nonFixedRoots σ`, `⟨ᾱᵢ, ᾱᵢ^∨⟩ = 2`. -/
@[simp] theorem toLinearMap_restrictedRoot_restrictedCoroot {σ : P.Aut}
    (hnorm : P.IsNormalInvolution σ) {i : ι} (hi : i ∈ P.nonFixedRoots σ) :
    P.toLinearMap (P.restrictedRoot σ i) (P.restrictedCoroot σ i) = 2 := by
  have : Fintype ι := Fintype.ofFinite ι
  obtain ⟨hpol, hrf_ne⟩ := P.restrictedCoroot_eq_polarization hnorm hi
  rw [hpol, map_smul, map_smul, P.toLinearMap_apply_apply_Polarization, smul_eq_mul, smul_eq_mul,
    mul_left_comm, inv_mul_cancel₀ hrf_ne, mul_one]

omit [CharZero K] [Finite ι] [P.IsCrystallographic] [P.IsReduced] in
private lemma ofIdx_sq (i : ι) : weylGroup.ofIdx P i ^ 2 = 1 := by
  rw [sq]
  apply Subtype.ext
  refine Equiv.weightHom_injective P <| LinearEquiv.ext fun x ↦ ?_
  change P.reflection i (P.reflection i x) = x
  simp

omit [P.IsReduced] in
/-- **Weyl lift of restricted reflections (`thm:restricted-root-system-structure` (2b))**: for any
normal involution `σ` and `i ∈ P.nonFixedRoots σ`, there exists an involutive Weyl group element
`w ∈ P.weylGroup` commuting with `σ` whose action on `M^{-σ}` coincides with the reflection
`z ↦ z - ⟨z, ᾱᵢ^∨⟩ • ᾱᵢ` and whose pairings `⟨ᾱⱼ, ᾱᵢ^∨⟩` lie in `ℤ`. -/
theorem exists_weylGroup_commute_and_smul_restricted {σ : P.Aut} (hnorm : P.IsNormalInvolution σ)
    {i : ι} (hi : i ∈ P.nonFixedRoots σ) :
    (∃ w : P.weylGroup, w ^ 2 = 1 ∧ Commute (w : P.Aut) σ ∧
      ∀ z ∈ P.antiFixedWeightSubmodule σ,
        w • z = z - P.toLinearMap z (P.restrictedCoroot σ i) • P.restrictedRoot σ i) ∧
    ∀ j : ι, ∃ n : ℤ, P.toLinearMap (P.restrictedRoot σ j) (P.restrictedCoroot σ i) = n := by
  obtain ⟨hinv, _⟩ := (P.isNormalInvolution_def σ).mp hnorm
  have : Fintype ι := Fintype.ofFinite ι
  have : Module.IsReflexive K M := .of_isPerfPair P.toLinearMap
  have : Module.IsReflexive K N := .of_isPerfPair P.flip.toLinearMap
  have : HasUniqueDiv M := .of_isTorsionFree K M
  have : HasUniqueDiv N := .of_isTorsionFree K N
  have hanti_pair (z : M) (hz : z ∈ P.antiFixedWeightSubmodule σ) (k : ι) :
      P.toLinearMap z (P.coroot (σ.indexEquiv k)) = -P.toLinearMap z (P.coroot k) := by
    rw [← hinv.coweightEquiv_coroot k, ← σ.toLinearMap_weightEquiv,
      P.mem_antiFixedWeightSubmodule.mp hz, map_neg, LinearMap.neg_apply]
  rcases P.trichotomy_of_isNormalInvolution hnorm hi with ⟨hneg, hm2⟩ | ⟨_, h0⟩ | ⟨_, h1⟩
  · have hc_neg : P.coroot (σ.indexEquiv i) = -P.coroot i := by
      simpa using P.coroot_eq_smul_coroot_iff.mpr
        (show P.root i = (-1 : K) • P.root (σ.indexEquiv i) by rw [hneg, neg_one_smul, neg_neg])
    have hcor : P.restrictedCoroot σ i = (2 : K)⁻¹ • P.coroot i := by
      rw [restrictedCoroot_def, ← P.algebraMap_pairingIn ℤ, hm2, hc_neg, sub_neg_eq_add,
        ← two_smul K, smul_smul]; norm_num
    have hroot : P.restrictedRoot σ i = (2 : K) • P.root i := by
      rw [restrictedRoot_def, hneg, sub_neg_eq_add, two_smul]
    refine ⟨⟨weylGroup.ofIdx P i, P.ofIdx_sq i, ?_, fun z _ ↦ ?_⟩, fun j ↦ ?_⟩
    · refine Equiv.weightHom_injective P <| LinearEquiv.ext fun x ↦ ?_
      change P.reflection i (σ.weightEquiv x) = σ.weightEquiv (P.reflection i x)
      have hrefl_eq : P.reflection (σ.indexEquiv i) = P.reflection i := by
        ext u; simp [reflection_apply, hneg, hc_neg]
      rw [σ.weightEquiv_reflection, hrefl_eq]
    · change P.reflection i z = _
      rw [reflection_apply, hcor, hroot, map_smul, smul_smul, smul_eq_mul,
        mul_right_comm (2 : K)⁻¹, inv_mul_cancel₀ two_ne_zero, one_mul]; rfl
    · refine ⟨P.pairingIn ℤ j i, ?_⟩
      have hp : P.toLinearMap (P.root (σ.indexEquiv j)) (P.coroot i) = -P.pairing j i := by
        rw [root_coroot_eq_pairing, P.pairing_indexEquiv_right hinv j i, ← root_coroot_eq_pairing,
          hc_neg, map_neg, root_coroot_eq_pairing]
      rw [hcor, restrictedRoot_def, map_sub, LinearMap.sub_apply, map_smul, map_smul, hp,
        root_coroot_eq_pairing, smul_eq_mul, smul_eq_mul, ← mul_sub, sub_neg_eq_add, ← two_mul,
        ← mul_assoc, inv_mul_cancel₀ two_ne_zero, one_mul, ← P.algebraMap_pairingIn ℤ]; simp
  · have hcor : P.restrictedCoroot σ i = (2 : K)⁻¹ • (P.coroot i - P.coroot (σ.indexEquiv i)) := by
      rw [restrictedCoroot_def, ← P.algebraMap_pairingIn ℤ, h0]; simp
    have hp0_1 : P.pairing i (σ.indexEquiv i) = 0 := by
      rw [← P.algebraMap_pairingIn ℤ, h0, map_zero]
    have hp0_2 : P.pairing (σ.indexEquiv i) i = 0 := by
      rw [P.pairing_indexEquiv_right hinv i i, hp0_1]
    have hrefl_comm (x : M) :
        P.reflection i (P.reflection (σ.indexEquiv i) x) =
          x - P.coroot' i x • P.root i -
            P.coroot' (σ.indexEquiv i) x • P.root (σ.indexEquiv i) := by
      rw [reflection_apply, reflection_apply, map_sub, map_smul, root_coroot'_eq_pairing, hp0_2,
        smul_zero, sub_zero]; abel
    have hw_comm : Commute (weylGroup.ofIdx P i) (weylGroup.ofIdx P (σ.indexEquiv i)) :=
      Subtype.ext <| Equiv.weightHom_injective P <| LinearEquiv.ext fun x ↦ by
        change P.reflection i (P.reflection (σ.indexEquiv i) x) =
          P.reflection (σ.indexEquiv i) (P.reflection i x)
        rw [hrefl_comm, reflection_apply, reflection_apply, map_sub, map_smul,
          root_coroot'_eq_pairing, hp0_1, smul_zero, sub_zero]
    let w : P.weylGroup := weylGroup.ofIdx P i * weylGroup.ofIdx P (σ.indexEquiv i)
    refine ⟨⟨w, ?_, ?_, fun z hz ↦ ?_⟩, fun j ↦ ?_⟩
    · rw [Commute.mul_pow hw_comm 2, P.ofIdx_sq, P.ofIdx_sq, one_mul]
    · refine Equiv.weightHom_injective P <| LinearEquiv.ext fun x ↦ ?_
      change P.reflection i (P.reflection (σ.indexEquiv i) (σ.weightEquiv x)) =
        σ.weightEquiv (P.reflection i (P.reflection (σ.indexEquiv i) x))
      rw [σ.weightEquiv_reflection, σ.weightEquiv_reflection, hinv.indexEquiv_apply_self]
      exact congrArg (fun g : P.weylGroup ↦ (g : P.Aut).weightEquiv (σ.weightEquiv x))
        hw_comm.eq
    · have hz_pair : P.toLinearMap z (P.restrictedCoroot σ i) = P.coroot' i z := by
        rw [hcor, map_smul, map_sub, hanti_pair z hz i, sub_neg_eq_add, ← two_mul, smul_eq_mul,
          ← mul_assoc, inv_mul_cancel₀ two_ne_zero, one_mul]; rfl
      change P.reflection i (P.reflection (σ.indexEquiv i) z) = _
      rw [hrefl_comm, hz_pair, show P.coroot' (σ.indexEquiv i) z = -P.coroot' i z from
        hanti_pair z hz i, neg_smul, sub_neg_eq_add, restrictedRoot_def, smul_sub]; abel
    · refine ⟨P.pairingIn ℤ j i - P.pairingIn ℤ (σ.indexEquiv j) i, ?_⟩
      have hpair := hanti_pair _ (P.restrictedRoot_mem_antiFixedWeightSubmodule hinv j) i
      rw [hcor, map_smul, map_sub, hpair, sub_neg_eq_add, ← two_mul, smul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ two_ne_zero, one_mul, restrictedRoot_def, map_sub, LinearMap.sub_apply,
        root_coroot_eq_pairing, root_coroot_eq_pairing, ← P.algebraMap_pairingIn ℤ,
        ← P.algebraMap_pairingIn ℤ]; simp
  · let γ := P.reflectionPerm (σ.indexEquiv i) i
    have hroot : P.root γ = P.restrictedRoot σ i := by
      rw [root_reflectionPerm, reflection_apply, root_coroot'_eq_pairing,
        ← P.algebraMap_pairingIn ℤ, h1, map_one, one_smul, restrictedRoot_def]
    have hcor : P.restrictedCoroot σ i = P.coroot γ := by
      have hpol := (P.restrictedCoroot_eq_polarization hnorm hi).1
      have hrf_ne : P.RootForm (P.root γ) (P.root γ) ≠ 0 :=
        (P.posRootForm ℤ).form_apply_root_ne_zero γ
      rw [← hroot, two_smul K, ← two_nsmul, ← P.rootForm_self_smul_coroot γ,
        inv_smul_smul₀ hrf_ne] at hpol
      exact hpol
    have hneg_γ : P.root (σ.indexEquiv γ) = -P.root γ := by
      rw [← Hom.root_weightMap_apply P P γ σ.toHom]
      change σ.weightEquiv (P.root γ) = -P.root γ
      rw [hroot]
      exact P.mem_antiFixedWeightSubmodule.mp
        (P.restrictedRoot_mem_antiFixedWeightSubmodule hinv i)
    have hc_neg_γ : P.coroot (σ.indexEquiv γ) = -P.coroot γ := by
      simpa using P.coroot_eq_smul_coroot_iff.mpr
        (show P.root γ = (-1 : K) • P.root (σ.indexEquiv γ) by rw [hneg_γ, neg_one_smul, neg_neg])
    refine ⟨⟨weylGroup.ofIdx P γ, P.ofIdx_sq γ, ?_, fun z _ ↦ ?_⟩, fun j ↦ ?_⟩
    · refine Equiv.weightHom_injective P <| LinearEquiv.ext fun x ↦ ?_
      change P.reflection γ (σ.weightEquiv x) = σ.weightEquiv (P.reflection γ x)
      have hrefl_eq : P.reflection (σ.indexEquiv γ) = P.reflection γ := by
        ext u; simp [reflection_apply, hneg_γ, hc_neg_γ]
      rw [σ.weightEquiv_reflection, hrefl_eq]
    · change P.reflection γ z = _; rw [reflection_apply, hcor, hroot]; rfl
    · refine ⟨P.pairingIn ℤ j γ - P.pairingIn ℤ (σ.indexEquiv j) γ, ?_⟩
      rw [hcor, restrictedRoot_def, map_sub, LinearMap.sub_apply, root_coroot_eq_pairing,
        root_coroot_eq_pairing, ← P.algebraMap_pairingIn ℤ, ← P.algebraMap_pairingIn ℤ]; simp

omit [P.IsReduced] in
private lemma restrictedCoroot_eq_of_restrictedRoot_eq {σ : P.Aut} (hnorm : P.IsNormalInvolution σ)
    {i j : ι} (hi : i ∈ P.nonFixedRoots σ) (hj : j ∈ P.nonFixedRoots σ)
    (heq : P.restrictedRoot σ i = P.restrictedRoot σ j) :
    P.restrictedCoroot σ i = P.restrictedCoroot σ j := by
  let : Fintype ι := Fintype.ofFinite ι
  rw [(P.restrictedCoroot_eq_polarization hnorm hi).1,
    (P.restrictedCoroot_eq_polarization hnorm hj).1, heq]

omit [P.IsReduced] in
private lemma restrictedCoroot_injective_on {σ : P.Aut} (hnorm : P.IsNormalInvolution σ)
    {i j : ι} (hi : i ∈ P.nonFixedRoots σ) (hj : j ∈ P.nonFixedRoots σ)
    (hcor : P.restrictedCoroot σ i = P.restrictedCoroot σ j) :
    P.restrictedRoot σ i = P.restrictedRoot σ j := by
  let : Fintype ι := Fintype.ofFinite ι
  let B₀ := P.posRootForm ℤ
  set ui : P.rootSpan ℤ := P.rootSpanMem ℤ i - P.rootSpanMem ℤ (σ.indexEquiv i)
  set uj : P.rootSpan ℤ := P.rootSpanMem ℤ j - P.rootSpanMem ℤ (σ.indexEquiv j)
  have hui_val : (ui : M) = P.restrictedRoot σ i := by simp [ui, restrictedRoot_def]
  have huj_val : (uj : M) = P.restrictedRoot σ j := by simp [uj, restrictedRoot_def]
  let ni : ℤ := B₀.posForm ui ui
  let nj : ℤ := B₀.posForm uj uj
  have hni_cast : (ni : K) = P.RootForm (P.restrictedRoot σ i) (P.restrictedRoot σ i) := by
    have h : (algebraMap ℤ K) (B₀.posForm ui ui) = B₀.form (ui : M) (ui : M) :=
      B₀.algebraMap_posForm
    rw [algebraMap_int_eq, Int.coe_castRingHom, hui_val] at h
    exact h
  have hnj_cast : (nj : K) = P.RootForm (P.restrictedRoot σ j) (P.restrictedRoot σ j) := by
    have h : (algebraMap ℤ K) (B₀.posForm uj uj) = B₀.form (uj : M) (uj : M) :=
      B₀.algebraMap_posForm
    rw [algebraMap_int_eq, Int.coe_castRingHom, huj_val] at h
    exact h
  have hni_ne : (ni : K) ≠ 0 := hni_cast ▸ (P.restrictedCoroot_eq_polarization hnorm hi).2
  have hnj_ne : (nj : K) ≠ 0 := hnj_cast ▸ (P.restrictedCoroot_eq_polarization hnorm hj).2
  have hpol_eq : P.Polarization ((nj : K) • P.restrictedRoot σ i -
      (ni : K) • P.restrictedRoot σ j) = 0 := by
    have h1 := (P.restrictedCoroot_eq_polarization hnorm hi).1
    have h2 := (P.restrictedCoroot_eq_polarization hnorm hj).1
    rw [← hni_cast] at h1; rw [← hnj_cast] at h2
    have h3 : (2 : K) • P.Polarization (P.restrictedRoot σ i) =
        (ni : K) • P.restrictedCoroot σ i := by rw [h1, smul_inv_smul₀ hni_ne]
    have h4 : (2 : K) • P.Polarization (P.restrictedRoot σ j) =
        (nj : K) • P.restrictedCoroot σ j := by rw [h2, smul_inv_smul₀ hnj_ne]
    have h5 : (2 : K) • P.Polarization ((nj : K) • P.restrictedRoot σ i -
        (ni : K) • P.restrictedRoot σ j) = 0 := by
      rw [map_sub, map_smul, map_smul, smul_sub, smul_comm (2 : K) (nj : K),
        smul_comm (2 : K) (ni : K), h3, h4, hcor, smul_smul, smul_smul, mul_comm, sub_self]
    exact (smul_eq_zero.mp h5).resolve_left two_ne_zero
  let z_mem : P.rootSpan ℤ := nj • ui - ni • uj
  have hz_val : (z_mem : M) = (nj : K) • P.restrictedRoot σ i -
      (ni : K) • P.restrictedRoot σ j := by
    change ((nj • ui - ni • uj : P.rootSpan ℤ) : M) = _
    rw [AddSubgroupClass.coe_sub, SetLike.val_smul, SetLike.val_smul, hui_val, huj_val,
      Int.cast_smul_eq_zsmul K, Int.cast_smul_eq_zsmul K]
  have hrf0 : P.RootForm (z_mem : M) (z_mem : M) = 0 := by
    rw [hz_val, ← P.toLinearMap_apply_apply_Polarization, hpol_eq, map_zero]
  have hpos0 : B₀.posForm z_mem z_mem = 0 := FaithfulSMul.algebraMap_injective ℤ K <| by
    rw [B₀.algebraMap_posForm, map_zero]; exact hrf0
  have hz0 : (nj : K) • P.restrictedRoot σ i = (ni : K) • P.restrictedRoot σ j :=
    sub_eq_zero.mp (by rw [← hz_val, P.posRootForm_posForm_anisotropic ℤ z_mem hpos0]; rfl)
  have hsq : (nj : K) * ((nj : K) * (ni : K)) = (ni : K) * ((ni : K) * (nj : K)) := by
    have h := congrArg (fun v ↦ P.RootForm v v) hz0
    rw [map_smul, map_smul, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, ← hni_cast, ← hnj_cast] at h
    exact h
  have hnij : (nj : K) = (ni : K) := by
    have h0 : (ni : K) * (nj : K) * ((nj : K) - (ni : K)) = 0 := by linear_combination hsq
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (mul_ne_zero hni_ne hnj_ne))
  rw [hnij] at hz0
  exact smul_right_injective M hni_ne hz0

omit [CharZero K] [Finite ι] [P.IsCrystallographic] [P.IsReduced] in
private lemma mem_restrictedRootSet_iff_exists {σ : P.Aut} {x : M} :
    x ∈ P.restrictedRootSet σ ↔ ∃ i ∈ P.nonFixedRoots σ, P.restrictedRoot σ i = x := by
  rw [restrictedRootSet_def]; rfl

omit [P.IsReduced] in
/-- **The canonical restricted root pairing `P_{\overline{Φ}}`
(`thm:restricted-root-system-structure` (2b))** on `(M^{-σ}, N^{-σ})`. -/
def restrictedRootPairing {σ : P.Aut} (hnorm : P.IsNormalInvolution σ) :
    RootPairing (P.restrictedRootSet σ) K
      (P.antiFixedWeightSubmodule σ) (P.antiFixedCoweightSubmodule σ) :=
  have hinv := ((P.isNormalInvolution_def σ).mp hnorm).1
  let p := P.toLinearMap.compl₁₂ (P.antiFixedWeightSubmodule σ).subtype
    (P.antiFixedCoweightSubmodule σ).subtype
  have hp : p.IsPerfPair := P.isPerfPair_antiFixedSubmodules hinv
  let rt : P.restrictedRootSet σ ↪ P.antiFixedWeightSubmodule σ :=
    { toFun x := ⟨x.1, let ⟨i, _, hi⟩ := P.mem_restrictedRootSet_iff_exists.mp x.2; hi ▸
        P.restrictedRoot_mem_antiFixedWeightSubmodule hinv i⟩
      inj' u v h := Subtype.ext (congrArg (Subtype.val : P.antiFixedWeightSubmodule σ → M) h) }
  let crt : P.restrictedRootSet σ ↪ P.antiFixedCoweightSubmodule σ :=
    ⟨fun x ↦ ⟨P.restrictedCoroot σ (P.mem_restrictedRootSet_iff_exists.mp x.2).choose,
        P.restrictedCoroot_mem_antiFixedCoweightSubmodule hinv _⟩,
      fun x y h ↦ Subtype.ext <| by
        set ex := P.mem_restrictedRootSet_iff_exists.mp x.2
        set ey := P.mem_restrictedRootSet_iff_exists.mp y.2
        rw [← ex.choose_spec.2, ← ey.choose_spec.2]
        exact P.restrictedCoroot_injective_on hnorm ex.choose_spec.1 ey.choose_spec.1
          (congrArg Subtype.val h)⟩
  have htwo (x : P.restrictedRootSet σ) : p (rt x) (crt x) = 2 := by
    let i := (P.mem_restrictedRootSet_iff_exists.mp x.2).choose
    have hi : i ∈ P.nonFixedRoots σ := (P.mem_restrictedRootSet_iff_exists.mp x.2).choose_spec.1
    have hix : P.restrictedRoot σ i = x.1 :=
      (P.mem_restrictedRootSet_iff_exists.mp x.2).choose_spec.2
    change P.toLinearMap x.1 (P.restrictedCoroot σ i) = 2
    rw [← hix]
    exact P.toLinearMap_restrictedRoot_restrictedCoroot hnorm hi
  have hrefl_mem (x y : P.restrictedRootSet σ) :
      y.1 - P.toLinearMap y.1 (crt x).1 • x.1 ∈ P.restrictedRootSet σ := by
    let i := (P.mem_restrictedRootSet_iff_exists.mp x.2).choose
    have hi : i ∈ P.nonFixedRoots σ := (P.mem_restrictedRootSet_iff_exists.mp x.2).choose_spec.1
    have hix : P.restrictedRoot σ i = x.1 :=
      (P.mem_restrictedRootSet_iff_exists.mp x.2).choose_spec.2
    obtain ⟨j, hj, hjy⟩ := P.mem_restrictedRootSet_iff_exists.mp y.2
    obtain ⟨⟨w, -, hcomm, hw_smul⟩, -⟩ :=
      P.exists_weylGroup_commute_and_smul_restricted hnorm hi
    have hcor_eq : (crt x).1 = P.restrictedCoroot σ i := rfl
    rw [← hjy, hcor_eq, ← hix,
      ← hw_smul _ (P.restrictedRoot_mem_antiFixedWeightSubmodule hinv j)]
    have hcomm_idx : σ.indexEquiv (P.weylGroupToPerm w j) =
        P.weylGroupToPerm w (σ.indexEquiv j) := by
      change (σ * (w : P.Aut)).indexEquiv j = ((w : P.Aut) * σ).indexEquiv j; rw [hcomm.eq]
    exact P.mem_restrictedRootSet_iff_exists.mpr ⟨P.weylGroupToPerm w j, P.mem_nonFixedRoots.mpr
      fun hfix ↦ (P.mem_nonFixedRoots.mp hj)
        ((P.weylGroupToPerm w).injective (hcomm_idx.symm.trans hfix)), by
      rw [restrictedRoot_def, restrictedRoot_def, smul_sub, P.weylGroup_apply_root,
        P.weylGroup_apply_root, hcomm_idx]⟩
  let rPerm (x : P.restrictedRootSet σ) : P.restrictedRootSet σ ≃ P.restrictedRootSet σ :=
    Involutive.toPerm (fun y ↦ ⟨y.1 - P.toLinearMap y.1 (crt x).1 • x.1, hrefl_mem x y⟩) fun y ↦
      Subtype.ext <| by
        have h2 : P.toLinearMap x.1 (crt x).1 = 2 := htwo x
        dsimp only
        rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, h2, smul_eq_mul,
          sub_smul, mul_two, add_smul]; abel
  { toLinearMap := p
    isPerfPair_toLinearMap := hp
    root := rt
    coroot := crt
    root_coroot_two := htwo
    reflectionPerm := rPerm
    reflectionPerm_root := fun _ _ ↦ Subtype.ext rfl
    reflectionPerm_coroot := fun x y ↦ by
      refine hp.bijective_right.injective (LinearMap.ext fun z ↦ ?_)
      let i := (P.mem_restrictedRootSet_iff_exists.mp x.2).choose
      have hi : i ∈ P.nonFixedRoots σ := (P.mem_restrictedRootSet_iff_exists.mp x.2).choose_spec.1
      have hix : P.restrictedRoot σ i = x.1 :=
        (P.mem_restrictedRootSet_iff_exists.mp x.2).choose_spec.2
      set ey := P.mem_restrictedRootSet_iff_exists.mp y.2
      obtain ⟨j, hj, hjy⟩ := P.mem_restrictedRootSet_iff_exists.mp y.2
      obtain ⟨⟨w, hw2, hcomm, hw_smul⟩, -⟩ :=
        P.exists_weylGroup_commute_and_smul_restricted hnorm hi
      have hcomm_idx (k : ι) : σ.indexEquiv (P.weylGroupToPerm w k) =
          P.weylGroupToPerm w (σ.indexEquiv k) := by
        change (σ * (w : P.Aut)).indexEquiv k = ((w : P.Aut) * σ).indexEquiv k; rw [hcomm.eq]
      have hj'_nf : P.weylGroupToPerm w j ∈ P.nonFixedRoots σ :=
        P.mem_nonFixedRoots.mpr fun hfix ↦
          (P.mem_nonFixedRoots.mp hj)
            ((P.weylGroupToPerm w).injective ((hcomm_idx j).symm.trans hfix))
      have hrx' : (rPerm x y).1 = P.restrictedRoot σ (P.weylGroupToPerm w j) := by
        change y.1 - P.toLinearMap y.1 (P.restrictedCoroot σ i) • x.1 = _
        rw [← hix, ← hjy,
          ← hw_smul _ (P.restrictedRoot_mem_antiFixedWeightSubmodule hinv j),
          restrictedRoot_def, restrictedRoot_def, smul_sub, P.weylGroup_apply_root,
          P.weylGroup_apply_root, hcomm_idx]
      have hcy : (crt y).1 = P.restrictedCoroot σ j :=
        P.restrictedCoroot_eq_of_restrictedRoot_eq hnorm ey.choose_spec.1 hj
          (ey.choose_spec.2.trans hjy.symm)
      set erx := P.mem_restrictedRootSet_iff_exists.mp (rPerm x y).2
      have hcrx' : (crt (rPerm x y)).1 = P.restrictedCoroot σ (P.weylGroupToPerm w j) :=
        P.restrictedCoroot_eq_of_restrictedRoot_eq hnorm erx.choose_spec.1 hj'_nf
          (erx.choose_spec.2.trans hrx')
      have hw_inv : w⁻¹ = w := inv_eq_of_mul_eq_one_right (sq w ▸ hw2)
      have hcw (k : ι) : (w : P.Aut).coweightEquiv (P.coroot k) =
          P.coroot (P.weylGroupToPerm w k) := by
        have h := Hom.coroot_coweightMap_apply P P k (w : P.Aut).toHom
        have hsymm : (w : P.Aut).indexEquiv.symm k = P.weylGroupToPerm w k := by
          change P.weylGroupToPerm w⁻¹ k = _; rw [hw_inv]
        rw [Equiv.coweightEquiv_apply, h, hsymm]
      have hcor_w : P.restrictedCoroot σ (P.weylGroupToPerm w j) =
          (w : P.Aut).coweightEquiv (P.restrictedCoroot σ j) := by
        have hp_w : P.pairing (P.weylGroupToPerm w j) (σ.indexEquiv (P.weylGroupToPerm w j)) =
            P.pairing j (σ.indexEquiv j) := by
          rw [hcomm_idx]; exact (w : P.Aut).toHom.pairing
        rw [restrictedCoroot_def, restrictedCoroot_def, hp_w, map_smul, map_sub, hcw, hcw,
          hcomm_idx]
      have hcrt_x : (crt x).1 = P.restrictedCoroot σ i := rfl
      change P.toLinearMap z.1 ((crt y).1 - P.toLinearMap x.1 (crt y).1 • (crt x).1) =
        P.toLinearMap z.1 (crt (rPerm x y)).1
      rw [hcrx', hcor_w, ← hcy, ← (w : P.Aut).toLinearMap_weightEquiv z.1 (crt y).1]
      change P.toLinearMap z.1 ((crt y).1 - P.toLinearMap x.1 (crt y).1 • (crt x).1) =
        P.toLinearMap (w • z.1) (crt y).1
      rw [hw_smul z.1 z.2, hix, ← hcrt_x, map_sub, map_smul, map_sub, LinearMap.sub_apply,
        map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
      ring }

omit [P.IsReduced] in
@[simp] lemma restrictedRootPairing_toLinearMap_apply {σ : P.Aut} (hnorm : P.IsNormalInvolution σ)
    (x : P.antiFixedWeightSubmodule σ) (y : P.antiFixedCoweightSubmodule σ) :
    (P.restrictedRootPairing hnorm).toLinearMap x y = P.toLinearMap x.1 y.1 := by
  rw [restrictedRootPairing]; rfl

omit [P.IsReduced] in
@[simp] lemma coe_restrictedRootPairing_root {σ : P.Aut} (hnorm : P.IsNormalInvolution σ)
    (v : P.restrictedRootSet σ) : ((P.restrictedRootPairing hnorm).root v : M) = v.1 := by
  rw [restrictedRootPairing]; rfl

omit [P.IsReduced] in
lemma coe_restrictedRootPairing_coroot_of_eq {σ : P.Aut} (hnorm : P.IsNormalInvolution σ)
    (v : P.restrictedRootSet σ) {i : ι} (hi : i ∈ P.nonFixedRoots σ)
    (h : P.restrictedRoot σ i = v.1) :
    ((P.restrictedRootPairing hnorm).coroot v : N) = P.restrictedCoroot σ i := by
  set ev := P.mem_restrictedRootSet_iff_exists.mp v.2
  have hc : ((P.restrictedRootPairing hnorm).coroot v : N) = P.restrictedCoroot σ ev.choose := by
    rw [restrictedRootPairing]; rfl
  exact hc.trans (P.restrictedCoroot_eq_of_restrictedRoot_eq hnorm ev.choose_spec.1 hi
    (ev.choose_spec.2.trans h.symm))

omit [P.IsReduced] in
@[simp] lemma coe_restrictedRootPairing_coroot_mk {σ : P.Aut} (hnorm : P.IsNormalInvolution σ)
    {i : ι} (hi : i ∈ P.nonFixedRoots σ) (hmem : P.restrictedRoot σ i ∈ P.restrictedRootSet σ) :
    ((P.restrictedRootPairing hnorm).coroot ⟨P.restrictedRoot σ i, hmem⟩ : N) =
      P.restrictedCoroot σ i :=
  P.coe_restrictedRootPairing_coroot_of_eq hnorm _ hi rfl

omit [CharZero K] [P.IsCrystallographic] [P.IsReduced] in
instance instFiniteRestrictedRootSet (σ : P.Aut) : Finite (P.restrictedRootSet σ) := by
  rw [restrictedRootSet_def]
  exact Set.toFinite _

omit [P.IsReduced] in
/-- The restricted root pairing is crystallographic (`thm:restricted-root-system-structure` (2b)).
-/
instance instIsCrystallographicRestrictedRootPairing {σ : P.Aut} (hnorm : P.IsNormalInvolution σ) :
    (P.restrictedRootPairing hnorm).IsCrystallographic :=
  ⟨fun u v ↦ by
    obtain ⟨j, _, hj⟩ := P.mem_restrictedRootSet_iff_exists.mp u.2
    obtain ⟨i, hi, hiv⟩ := P.mem_restrictedRootSet_iff_exists.mp v.2
    obtain ⟨n, hn⟩ := (P.exists_weylGroup_commute_and_smul_restricted hnorm hi).2 j
    refine ⟨n, ?_⟩
    rw [algebraMap_int_eq, Int.coe_castRingHom, ← root_coroot_eq_pairing,
      restrictedRootPairing_toLinearMap_apply, coe_restrictedRootPairing_root,
      P.coe_restrictedRootPairing_coroot_of_eq hnorm v hi hiv, ← hj, hn]⟩

omit [P.IsReduced] in
/-- When `P` is a root system, `P.restrictedRootPairing hnorm` is a root system on
`(M^{-σ}, N^{-σ})` (`thm:restricted-root-system-structure` (2b)). -/
instance instIsRootSystemRestrictedRootPairing [P.IsRootSystem] {σ : P.Aut}
    (hnorm : P.IsNormalInvolution σ) : (P.restrictedRootPairing hnorm).IsRootSystem where
  span_root_eq_top := eq_top_iff.mpr fun x _ ↦ by
    obtain ⟨hinv, _⟩ := (P.isNormalInvolution_def σ).mp hnorm
    have hx_top : x.1 ∈ span K (range P.root) := by rw [IsRootSystem.span_root_eq_top]; trivial
    let π : M →ₗ[K] P.antiFixedWeightSubmodule σ :=
      ((2 : K)⁻¹ • P.restrictedWeightMap σ).codRestrict (P.antiFixedWeightSubmodule σ) fun m ↦ by
        rw [P.mem_antiFixedWeightSubmodule]
        change σ.weightEquiv ((2 : K)⁻¹ • P.restrictedWeightMap σ m) =
          -((2 : K)⁻¹ • P.restrictedWeightMap σ m)
        rw [restrictedWeightMap_apply, map_smul, map_sub, hinv.weightEquiv_apply_self, ← smul_neg,
          neg_sub]
    have hx_eq : π x.1 = x := Subtype.ext <| by
      change (2 : K)⁻¹ • P.restrictedWeightMap σ x.1 = x.1
      rw [restrictedWeightMap_apply, P.mem_antiFixedWeightSubmodule.mp x.2, sub_neg_eq_add,
        ← two_smul K, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
    rw [← hx_eq]
    refine Submodule.span_induction (p := fun m _ ↦ π m ∈ span K (range
        (P.restrictedRootPairing hnorm).root)) ?_ (by simp)
      (fun u v _ _ hu hv ↦ by rw [map_add]; exact add_mem hu hv)
      (fun c u _ hu ↦ by rw [map_smul]; exact smul_mem _ c hu) hx_top
    rintro _ ⟨i, rfl⟩
    by_cases hi : i ∈ P.nonFixedRoots σ
    · have himem := P.mem_restrictedRootSet_iff_exists.mpr ⟨i, hi, rfl⟩
      have hmem : (P.restrictedRootPairing hnorm).root ⟨P.restrictedRoot σ i, himem⟩ =
          (2 : K) • π (P.root i) := Subtype.ext <| by
        change ((P.restrictedRootPairing hnorm).root ⟨P.restrictedRoot σ i, himem⟩ : M) =
          (2 : K) • ((2 : K)⁻¹ • P.restrictedWeightMap σ (P.root i))
        rw [coe_restrictedRootPairing_root, ← P.restrictedRoot_eq_restrictedWeightMap, smul_smul,
          mul_inv_cancel₀ two_ne_zero, one_smul]
      rw [show π (P.root i) = (2 : K)⁻¹ • (P.restrictedRootPairing hnorm).root
        ⟨P.restrictedRoot σ i, himem⟩ by rw [hmem, inv_smul_smul₀ two_ne_zero]]
      exact smul_mem _ _ (subset_span ⟨_, rfl⟩)
    · have h0 : P.restrictedRoot σ i = 0 := (P.restrictedRoot_eq_zero_iff σ i).mpr
        (P.mem_fixedRoots.mpr (Classical.not_not.mp (mt P.mem_nonFixedRoots.mpr hi)))
      have hπ0 : π (P.root i) = 0 := Subtype.ext <| by
        change (2 : K)⁻¹ • P.restrictedWeightMap σ (P.root i) = 0
        rw [← P.restrictedRoot_eq_restrictedWeightMap, h0, smul_zero]
      rw [hπ0]; exact zero_mem _
  span_coroot_eq_top := eq_top_iff.mpr fun y _ ↦ by
    obtain ⟨hinv, _⟩ := (P.isNormalInvolution_def σ).mp hnorm
    have hy_top : y.1 ∈ span K (range P.coroot) := by rw [IsRootSystem.span_coroot_eq_top]; trivial
    let πc : N →ₗ[K] P.antiFixedCoweightSubmodule σ :=
      ((2 : K)⁻¹ • (LinearMap.id - σ.coweightEquiv.toLinearMap)).codRestrict
        (P.antiFixedCoweightSubmodule σ) fun n ↦ by
          rw [P.mem_antiFixedCoweightSubmodule]
          change σ.coweightEquiv ((2 : K)⁻¹ • (n - σ.coweightEquiv n)) =
            -((2 : K)⁻¹ • (n - σ.coweightEquiv n))
          rw [map_smul, map_sub, hinv.coweightEquiv_apply_self, ← smul_neg, neg_sub]
    have hy_eq : πc y.1 = y := Subtype.ext <| by
      change (2 : K)⁻¹ • (y.1 - σ.coweightEquiv y.1) = y.1
      rw [P.mem_antiFixedCoweightSubmodule.mp y.2, sub_neg_eq_add, ← two_smul K, smul_smul,
        inv_mul_cancel₀ two_ne_zero, one_smul]
    rw [← hy_eq]
    refine Submodule.span_induction (p := fun n _ ↦ πc n ∈ span K (range
        (P.restrictedRootPairing hnorm).coroot)) ?_ (by simp)
      (fun u v _ _ hu hv ↦ by rw [map_add]; exact add_mem hu hv)
      (fun c u _ hu ↦ by rw [map_smul]; exact smul_mem _ c hu) hy_top
    rintro _ ⟨i, rfl⟩
    by_cases hi : i ∈ P.nonFixedRoots σ
    · have himem := P.mem_restrictedRootSet_iff_exists.mpr ⟨i, hi, rfl⟩
      have h2ne := P.two_sub_pairing_ne_zero hnorm hi
      have hπ_eq : πc (P.coroot i) = ((2 : K)⁻¹ * (2 - P.pairing i (σ.indexEquiv i))) •
          (P.restrictedRootPairing hnorm).coroot ⟨P.restrictedRoot σ i, himem⟩ :=
        Subtype.ext <| by
          change (2 : K)⁻¹ • (P.coroot i - σ.coweightEquiv (P.coroot i)) =
            ((2 : K)⁻¹ * (2 - P.pairing i (σ.indexEquiv i))) •
              ((P.restrictedRootPairing hnorm).coroot ⟨P.restrictedRoot σ i, himem⟩ : N)
          rw [P.coe_restrictedRootPairing_coroot_mk hnorm hi himem, restrictedCoroot_def,
            hinv.coweightEquiv_coroot, smul_smul, mul_assoc, mul_inv_cancel₀ h2ne, mul_one]
      rw [hπ_eq]; exact smul_mem _ _ (subset_span ⟨_, rfl⟩)
    · have hfix : σ.indexEquiv i = i := Classical.not_not.mp (mt P.mem_nonFixedRoots.mpr hi)
      have hπ0 : πc (P.coroot i) = 0 := Subtype.ext <| by
        change (2 : K)⁻¹ • (P.coroot i - σ.coweightEquiv (P.coroot i)) = 0
        rw [hinv.coweightEquiv_coroot, hfix, sub_self, smul_zero]
      rw [hπ0]; exact zero_mem _

omit [P.IsReduced] in
/-- **Half-projected restricted root pairing (`thm:restricted-root-system-structure` (2b))** on
`(M^{-σ}, N^{-σ})` with roots `(1/2) ᾱᵢ` and coroots `2 ᾱᵢ^∨`. -/
def halfRestrictedRootPairing {σ : P.Aut} (hnorm : P.IsNormalInvolution σ) :
    RootPairing (P.restrictedRootSet σ) K
      (P.antiFixedWeightSubmodule σ) (P.antiFixedCoweightSubmodule σ) :=
  let PR := P.restrictedRootPairing hnorm
  let := PR.isPerfPair_toLinearMap
  { toLinearMap := PR.toLinearMap
    root :=
      { toFun v := (2 : K)⁻¹ • PR.root v
        inj' _ _ h := PR.root.injective (smul_right_injective _ (inv_ne_zero two_ne_zero) h) }
    coroot :=
      { toFun v := (2 : K) • PR.coroot v
        inj' _ _ h := PR.coroot.injective (smul_right_injective _ two_ne_zero h) }
    root_coroot_two v := by
      change PR.toLinearMap ((2 : K)⁻¹ • PR.root v) ((2 : K) • PR.coroot v) = 2
      rw [map_smul, map_smul, LinearMap.smul_apply, PR.root_coroot_two, smul_eq_mul, smul_eq_mul]
      norm_num
    reflectionPerm := PR.reflectionPerm
    reflectionPerm_root i j := by
      change (2 : K)⁻¹ • PR.root j -
        (PR.toLinearMap ((2 : K)⁻¹ • PR.root j) ((2 : K) • PR.coroot i)) •
          ((2 : K)⁻¹ • PR.root i) =
        (2 : K)⁻¹ • PR.root (PR.reflectionPerm i j)
      rw [← PR.reflectionPerm_root, smul_sub, map_smul, map_smul, LinearMap.smul_apply,
        smul_eq_mul, smul_eq_mul, smul_comm, smul_smul, smul_smul]
      congr 2; ring
    reflectionPerm_coroot i j := by
      change (2 : K) • PR.coroot j -
        (PR.toLinearMap ((2 : K)⁻¹ • PR.root i) ((2 : K) • PR.coroot j)) •
          ((2 : K) • PR.coroot i) =
        (2 : K) • PR.coroot (PR.reflectionPerm i j)
      rw [← PR.reflectionPerm_coroot, smul_sub, map_smul, map_smul, LinearMap.smul_apply,
        smul_eq_mul, smul_eq_mul, smul_comm, smul_smul, smul_smul]
      congr 2; ring }

omit [P.IsReduced] in
/-- **Canonical equivalence between `P.restrictedRootPairing` and `P.halfRestrictedRootPairing`
(`thm:restricted-root-system-structure` (2b))** via `(x, y) ↦ ((1/2) • x, 2 • y)`. -/
def restrictedRootPairingEquivHalf {σ : P.Aut} (hnorm : P.IsNormalInvolution σ) :
    (P.restrictedRootPairing hnorm).Equiv (P.halfRestrictedRootPairing hnorm) where
  weightMap := (2 : K)⁻¹ • LinearMap.id
  coweightMap := (2 : K)⁻¹ • LinearMap.id
  indexEquiv := Equiv.refl _
  weight_coweight_transpose := by
    ext x y
    change (P.halfRestrictedRootPairing hnorm).toLinearMap ((2 : K)⁻¹ • y) x =
      (P.restrictedRootPairing hnorm).toLinearMap y ((2 : K)⁻¹ • x)
    have htl : (P.halfRestrictedRootPairing hnorm).toLinearMap =
        (P.restrictedRootPairing hnorm).toLinearMap := by rw [halfRestrictedRootPairing]
    rw [htl, map_smul, LinearMap.smul_apply, map_smul]
  root_weightMap := by
    ext v : 1
    rw [halfRestrictedRootPairing]; rfl
  coroot_coweightMap := by
    ext v : 1
    change (2 : K)⁻¹ • (P.halfRestrictedRootPairing hnorm).coroot v =
      (P.restrictedRootPairing hnorm).coroot v
    have hc : (P.halfRestrictedRootPairing hnorm).coroot v =
        (2 : K) • (P.restrictedRootPairing hnorm).coroot v := by
      rw [halfRestrictedRootPairing]; rfl
    rw [hc, inv_smul_smul₀ two_ne_zero]
  bijective_weightMap := ⟨fun x y h ↦ by
    have h2 := congrArg ((2 : K) • ·) h
    simpa [smul_smul] using h2,
    fun y ↦ ⟨(2 : K) • y, by simp [smul_smul]⟩⟩
  bijective_coweightMap := ⟨fun x y h ↦ by
    have h2 := congrArg ((2 : K) • ·) h
    simpa [smul_smul] using h2,
    fun y ↦ ⟨(2 : K) • y, by simp [smul_smul]⟩⟩

end RestrictedPairing

end RootPairing
