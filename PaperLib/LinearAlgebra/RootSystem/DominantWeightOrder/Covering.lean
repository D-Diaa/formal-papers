/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.RootSystem.DominantWeightOrder.CosetLattice
public import TauCeti.LinearAlgebra.RootSystem.FiniteType.Classification

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.RootSystem.Flip
import TauCeti.LinearAlgebra.RootSystem.SimpleReflections
import TauCeti.LinearAlgebra.RootSystem.Weyl.DominantIntegral

/-!
# Stembridge's Covering Theorem for Dominant Integral Weights

This module establishes Stembridge's covering theorem for the dominance partial order on dominant
integral weights of a finite reduced crystallographic root system:

1. **Minimal-length positive-root decomposition**: every nonzero element `η ∈ Q⁺(b)` decomposes as
   a nonempty sum of positive roots with pairwise nonnegative `posRootForm` (and hence nonnegative
   coroot pairings `P.pairingIn ℤ β γ ≥ 0`).
2. **Stembridge's covering theorem**: for any strict dominance relation `μ <_b λ` between dominant
   integral weights, there exist a positive root `β ∈ Φ⁺(b)` with `⟨λ, α_β^∨⟩_ℤ ≥ 2` and a
   dominant integral weight `γ = w • (λ - α_β)` satisfying `μ ≤_b λ - α_β ≤_b γ <_b λ`.
   Consequently, every covering difference `λ - μ` in `Λ⁺(P, b)` is a positive root.

See `PaperLib.LinearAlgebra.RootSystem.DominantWeightOrder.TypeA` for the explicit classification
of all covering relations in Cartan type `Aₙ`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `PaperLib.RootSystem.exists_posRoots_list_sum_eq_posForm`,
  `PaperLib.RootSystem.exists_posRoots_list_sum_eq_pairingIn`: minimal-length positive-root
  decomposition with pairwise nonnegative root-form pairings.
* `PaperLib.RootSystem.exists_dominantIntegral_between_sub_posRoot`,
  `PaperLib.RootSystem.exists_posRoot_dominant_between_of_dominanceLT`,
  `PaperLib.RootSystem.sub_eq_posRoot_of_dominantCovers`: Stembridge's covering theorem.

## References

* John R. Stembridge, *The partial order of dominant weights*, Advances in Mathematics **136**
  (1998), 340–364.
* Nicolas Bourbaki, *Lie Groups and Lie Algebras: Chapters 4–6*, Springer, 2002,
  `doi:10.1007/978-3-540-89394-3`.
* James E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, Graduate Texts in
  Mathematics **9**, Springer, 1972, `doi:10.1007/978-1-4612-6398-2`.

## Tags

root system, dominant weight, dominance order, covering relation, Stembridge
-/

public section

open Module Submodule

namespace PaperLib.RootSystem

/-! ### Stembridge's Covering Theorem -/

section CoveringTheorem

variable {ι R M N : Type*} [CommRing R] [CharZero R] [IsDomain R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N}

omit [IsDomain R] in
private lemma two_mul_posRootForm_posForm_rootSpanMem [Fintype ι] [P.IsCrystallographic]
    (j : ι) (x₀ : P.rootSpan ℤ) :
    2 * (P.posRootForm ℤ).posForm (P.rootSpanMem ℤ j) x₀ =
      (P.posRootForm ℤ).rootLength j * P.coroot'In ℤ j x₀ := by
  apply FaithfulSMul.algebraMap_injective ℤ R
  have h1 := P.flip.two_mul_corootForm_coroot_apply j (x₀ : M)
  change 2 * P.RootForm (P.root j) x₀ = P.RootForm (P.root j) (P.root j) * P.coroot' j x₀ at h1
  simp only [map_mul, map_ofNat, RootPairing.RootPositiveForm.algebraMap_posForm,
    RootPairing.RootPositiveForm.algebraMap_rootLength, P.algebraMap_coroot'In_apply]
  exact h1

omit [IsDomain R] in
private lemma posRootForm_posForm_symm [Fintype ι] [P.IsCrystallographic]
    (x y : P.rootSpan ℤ) :
    (P.posRootForm ℤ).posForm x y = (P.posRootForm ℤ).posForm y x := by
  apply FaithfulSMul.algebraMap_injective ℤ R
  simp only [RootPairing.RootPositiveForm.algebraMap_posForm]
  exact (P.posRootForm ℤ).symm.eq (x : M) (y : M)

omit [IsDomain R] in
private lemma mem_posRoots_of_root_mem_posRootCone (b : P.Base) {δ : ι}
    (hcone : P.root δ ∈ TauCeti.posRootCone P b) : δ ∈ TauCeti.posRoots P b := by
  rcases TauCeti.mem_posRoots_or_mem_negRoots P b δ with hpos | hneg
  · exact hpos
  · exfalso
    have hneg_pos : P.reflectionPerm δ δ ∈ TauCeti.posRoots P b :=
      (TauCeti.reflectionPerm_self_mem_posRoots_iff_mem_negRoots P b δ).mpr hneg
    have hneg_cone : -P.root δ ∈ TauCeti.posRootCone P b := by
      have hroot : -P.root δ = P.root (P.reflectionPerm δ δ) := by
        rw [P.root_reflectionPerm, P.reflection_apply_self]
      rw [hroot]
      exact TauCeti.root_mem_posRootCone_of_mem_posRoots P b hneg_pos
    exact P.ne_zero δ (eq_zero_of_mem_posRootCone_of_neg_mem b hcone hneg_cone)

omit [IsDomain R] in
private lemma pairingIn_self_eq_two [P.IsCrystallographic] (i : ι) :
    P.pairingIn ℤ i i = 2 := by
  apply Int.cast_injective (α := R)
  calc ((P.pairingIn ℤ i i : ℤ) : R) = algebraMap ℤ R (P.pairingIn ℤ i i) := rfl
    _ = P.pairing i i := P.algebraMap_pairingIn ℤ i i
    _ = 2 := P.pairing_same i
    _ = ((2 : ℤ) : R) := (Int.cast_ofNat 2).symm

omit [IsDomain R] in
private lemma two_mul_posRootForm_rootSpanMem [Fintype ι] [P.IsCrystallographic] (β γ : ι) :
    2 * (P.posRootForm ℤ).posForm (P.rootSpanMem ℤ β) (P.rootSpanMem ℤ γ) =
      (P.posRootForm ℤ).rootLength γ * P.pairingIn ℤ β γ := by
  rw [posRootForm_posForm_symm, two_mul_posRootForm_posForm_rootSpanMem γ (P.rootSpanMem ℤ β)]
  congr 1

private lemma exists_multiset_posRoots_nonneg_posForm [Fintype ι] [P.IsCrystallographic]
    (b : P.Base) {η : M} (hη_ne : η ≠ 0) :
    ∀ n : ℕ, ∀ m : Multiset ι, m.card = n →
      (∀ β ∈ m, β ∈ TauCeti.posRoots P b) → (m.map P.root).sum = η →
      ∃ m' : Multiset ι, m' ≠ 0 ∧ (∀ β ∈ m', β ∈ TauCeti.posRoots P b) ∧
        (m'.map P.root).sum = η ∧
        ∀ β ∈ m', ∀ γ ∈ m',
          0 ≤ (P.posRootForm ℤ).posForm (P.rootSpanMem ℤ β) (P.rootSpanMem ℤ γ) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro m hm_card hm_pos hm_sum
    by_cases hgood : ∀ β ∈ m, ∀ γ ∈ m,
        0 ≤ (P.posRootForm ℤ).posForm (P.rootSpanMem ℤ β) (P.rootSpanMem ℤ γ)
    · have hm_ne : m ≠ 0 := by
        intro h0
        subst h0
        simp at hm_sum
        exact hη_ne hm_sum.symm
      exact ⟨m, hm_ne, hm_pos, hm_sum, hgood⟩
    · push Not at hgood
      obtain ⟨β, hβ_mem, γ, hγ_mem, hlt⟩ := hgood
      have hβ_pos : β ∈ TauCeti.posRoots P b := hm_pos β hβ_mem
      have hγ_pos : γ ∈ TauCeti.posRoots P b := hm_pos γ hγ_mem
      have hβγ_ne : β ≠ γ := by
        intro heq; subst heq
        have hpos : 0 < (P.posRootForm ℤ).posForm (P.rootSpanMem ℤ β) (P.rootSpanMem ℤ β) :=
          (P.posRootForm ℤ).rootLength_pos β
        omega
      have h2_βγ := two_mul_posRootForm_rootSpanMem (P := P) β γ
      have h2_γβ := two_mul_posRootForm_rootSpanMem (P := P) γ β
      rw [posRootForm_posForm_symm (P.rootSpanMem ℤ γ) (P.rootSpanMem ℤ β)] at h2_γβ
      set lβ : ℤ := (P.posRootForm ℤ).rootLength β
      set lγ : ℤ := (P.posRootForm ℤ).rootLength γ
      set Bβγ : ℤ := (P.posRootForm ℤ).posForm (P.rootSpanMem ℤ β) (P.rootSpanMem ℤ γ)
      have hlβ_pos : 0 < lβ := (P.posRootForm ℤ).rootLength_pos β
      have hlγ_pos : 0 < lγ := (P.posRootForm ℤ).rootLength_pos γ
      set p : ℤ := -P.pairingIn ℤ β γ
      set q : ℤ := -P.pairingIn ℤ γ β
      have hp_pos : 1 ≤ p := by
        have hmul : lγ * P.pairingIn ℤ β γ < 0 := by rw [← h2_βγ]; omega
        have hneg : P.pairingIn ℤ β γ < 0 :=
          (mul_neg_iff.mp hmul).elim (fun ⟨_, h⟩ ↦ h) (fun ⟨h, _⟩ ↦ by omega)
        omega
      have hq_pos : 1 ≤ q := by
        have hmul : lβ * P.pairingIn ℤ γ β < 0 := by rw [← h2_γβ]; omega
        have hneg : P.pairingIn ℤ γ β < 0 :=
          (mul_neg_iff.mp hmul).elim (fun ⟨_, h⟩ ↦ h) (fun ⟨h, _⟩ ↦ by omega)
        omega
      let u : P.rootSpan ℤ := lγ • P.rootSpanMem ℤ β - Bβγ • P.rootSpanMem ℤ γ
      have hu_ne : u ≠ 0 := by
        intro hu0
        have huM : (u : M) = 0 := congrArg Subtype.val hu0
        have hβ_cone : P.root β ∈ TauCeti.posRootCone P b :=
          TauCeti.root_mem_posRootCone_of_mem_posRoots P b hβ_pos
        have hγ_cone : P.root γ ∈ TauCeti.posRootCone P b :=
          TauCeti.root_mem_posRootCone_of_mem_posRoots P b hγ_pos
        have hu_split :
            (u : M) = P.root β + ((lγ - 1).toNat • P.root β + (-Bβγ).toNat • P.root γ) := by
          change lγ • P.root β - Bβγ • P.root γ =
            P.root β + ((lγ - 1).toNat • P.root β + (-Bβγ).toNat • P.root γ)
          rw [← natCast_zsmul, ← natCast_zsmul, Int.toNat_of_nonneg (by omega),
            Int.toNat_of_nonneg (by omega), sub_smul, one_smul, neg_smul]
          abel
        have hrem_cone : (lγ - 1).toNat • P.root β + (-Bβγ).toNat • P.root γ ∈
            TauCeti.posRootCone P b :=
          AddSubmonoid.add_mem _ (AddSubmonoid.nsmul_mem _ hβ_cone _)
            (AddSubmonoid.nsmul_mem _ hγ_cone _)
        exact TauCeti.root_add_ne_zero_of_mem_posRoots_of_mem_posRootCone P b hβ_pos hrem_cone
          (hu_split.symm.trans huM)
      have hu_pos : 0 < (P.posRootForm ℤ).posForm u u :=
        P.posRootForm_posForm_pos_of_ne_zero ℤ hu_ne
      have hu_calc : (P.posRootForm ℤ).posForm u u = lγ * (lβ * lγ - Bβγ * Bβγ) := by
        have hββ : (P.posRootForm ℤ).posForm (P.rootSpanMem ℤ β) (P.rootSpanMem ℤ β) = lβ := rfl
        have hγγ : (P.posRootForm ℤ).posForm (P.rootSpanMem ℤ γ) (P.rootSpanMem ℤ γ) = lγ := rfl
        have hγβ : (P.posRootForm ℤ).posForm (P.rootSpanMem ℤ γ) (P.rootSpanMem ℤ β) = Bβγ :=
          posRootForm_posForm_symm _ _
        simp only [u, map_sub, map_zsmul, LinearMap.sub_apply, LinearMap.smul_apply,
          Int.zsmul_eq_mul, hββ, hγγ, hγβ]
        change lγ * (lγ * lβ - Bβγ * Bβγ) - Bβγ * (lγ * Bβγ - Bβγ * lγ) =
          lγ * (lβ * lγ - Bβγ * Bβγ)
        ring
      have hsq_lt : Bβγ * Bβγ < lβ * lγ := by
        have hprod : 0 < lγ * (lβ * lγ - Bβγ * Bβγ) := hu_calc ▸ hu_pos
        nlinarith
      have hpq_lt : lβ * lγ * (p * q) < 4 * (lβ * lγ) := by
        have h1 : lβ * lγ * (p * q) = (2 * Bβγ) * (2 * Bβγ) := by
          have hβγ_eq : 2 * Bβγ = -lγ * p := by
            have := h2_βγ; dsimp only [Bβγ, lγ, p]; linarith
          have hγβ_eq : 2 * Bβγ = -lβ * q := by
            have := h2_γβ; dsimp only [Bβγ, lβ, q]; linarith
          calc lβ * lγ * (p * q) = (-lγ * p) * (-lβ * q) := by ring
            _ = (2 * Bβγ) * (2 * Bβγ) := by rw [← hβγ_eq, ← hγβ_eq]
        rw [h1]
        nlinarith
      have hpq : p * q < 4 := by nlinarith
      have hp_or_q : p = 1 ∨ q = 1 := by
        by_contra hnot
        push Not at hnot
        have hp2 : 2 ≤ p := by omega
        have hq2 : 2 ≤ q := by omega
        nlinarith
      obtain ⟨δ, hδ_root⟩ : ∃ δ : ι, P.root δ = P.root β + P.root γ := by
        rcases hp_or_q with hp1 | hq1
        · refine ⟨P.reflectionPerm γ β, ?_⟩
          rw [P.root_reflectionPerm, P.reflection_apply, P.root_coroot'_eq_pairing,
            ← P.algebraMap_pairingIn ℤ]
          have hpair : P.pairingIn ℤ β γ = -1 := by omega
          simp [hpair]
        · refine ⟨P.reflectionPerm β γ, ?_⟩
          rw [P.root_reflectionPerm, P.reflection_apply, P.root_coroot'_eq_pairing,
            ← P.algebraMap_pairingIn ℤ]
          have hpair : P.pairingIn ℤ γ β = -1 := by omega
          rw [hpair, eq_intCast, Int.cast_neg, Int.cast_one, neg_one_smul, sub_neg_eq_add]
          exact add_comm _ _
      have hδ_pos : δ ∈ TauCeti.posRoots P b := by
        refine mem_posRoots_of_root_mem_posRootCone b ?_
        rw [hδ_root]
        exact AddSubmonoid.add_mem _ (TauCeti.root_mem_posRootCone_of_mem_posRoots P b hβ_pos)
          (TauCeti.root_mem_posRootCone_of_mem_posRoots P b hγ_pos)
      have hγ_mem' : γ ∈ m.erase β := (Multiset.mem_erase_of_ne hβγ_ne.symm).mpr hγ_mem
      let m₁ : Multiset ι := δ ::ₘ (m.erase β).erase γ
      have hcard1 : (m.erase β).card + 1 = m.card := Multiset.card_erase_add_one hβ_mem
      have hcard2 : ((m.erase β).erase γ).card + 1 = (m.erase β).card :=
        Multiset.card_erase_add_one hγ_mem'
      have hm₁_lt : m₁.card < n := by
        have hcard_m1 : m₁.card = ((m.erase β).erase γ).card + 1 := Multiset.card_cons _ _
        omega
      have hm₁_pos : ∀ α ∈ m₁, α ∈ TauCeti.posRoots P b := by
        intro α hα
        rcases Multiset.mem_cons.mp hα with rfl | hα'
        · exact hδ_pos
        · exact hm_pos α (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hα'))
      have hm₁_sum : (m₁.map P.root).sum = η := by
        have hdecomp : m = β ::ₘ γ ::ₘ (m.erase β).erase γ := by
          rw [Multiset.cons_erase hγ_mem', Multiset.cons_erase hβ_mem]
        have hm_sum' := hm_sum
        conv_lhs at hm_sum' => rw [hdecomp, Multiset.map_cons, Multiset.map_cons,
          Multiset.sum_cons, Multiset.sum_cons]
        rw [Multiset.map_cons, Multiset.sum_cons, hδ_root, ← hm_sum']
        abel
      exact ih m₁.card hm₁_lt m₁ rfl hm₁_pos hm₁_sum

/-- **Minimal-length positive-root decomposition**: every nonzero element `η ∈ Q⁺(b)` admits a
nonempty finite list `L` of positive roots summing to `η` with pairwise nonnegative `posRootForm`
pairings. -/
theorem exists_posRoots_list_sum_eq_posForm [Fintype ι] [P.IsCrystallographic] (b : P.Base)
    {η : M} (hη : η ∈ TauCeti.posRootCone P b) (hη_ne : η ≠ 0) :
    ∃ L : List ι, L ≠ [] ∧ (∀ β ∈ L, β ∈ TauCeti.posRoots P b) ∧ (L.map P.root).sum = η ∧
      ∀ β ∈ L, ∀ γ ∈ L,
        0 ≤ (P.posRootForm ℤ).posForm (P.rootSpanMem ℤ β) (P.rootSpanMem ℤ γ) := by
  obtain ⟨L₀, hL₀_pos, hL₀_sum⟩ := (mem_posRootCone_iff_exists_list_posRoots b).mp hη
  let m₀ : Multiset ι := ↑L₀
  have hm₀_pos : ∀ β ∈ m₀, β ∈ TauCeti.posRoots P b := fun β hβ ↦ hL₀_pos β hβ
  have hm₀_sum : (m₀.map P.root).sum = η := by simpa [m₀] using hL₀_sum
  obtain ⟨m', hm'_ne, hm'_pos, hm'_sum, hm'_good⟩ :=
    exists_multiset_posRoots_nonneg_posForm b hη_ne m₀.card m₀ rfl hm₀_pos hm₀_sum
  obtain ⟨L, hLm⟩ := Quotient.exists_rep m'
  have hL_ne : L ≠ [] := by
    intro h0
    apply hm'_ne
    rw [← hLm, h0]
    rfl
  refine ⟨L, hL_ne, fun β hβ ↦ hm'_pos β ?_, ?_, fun β hβ γ hγ ↦ hm'_good β ?_ γ ?_⟩
  · simpa [← hLm] using hβ
  · have hcoe : (↑L : Multiset ι) = m' := hLm
    simpa [← hcoe] using hm'_sum
  · simpa [← hLm] using hβ
  · simpa [← hLm] using hγ

/-- Variant of `exists_posRoots_list_sum_eq_posForm` assuming only `[Finite ι]` and stating
nonnegativity of `P.pairingIn ℤ β γ`. -/
theorem exists_posRoots_list_sum_eq_pairingIn [Finite ι] [P.IsCrystallographic] (b : P.Base)
    {η : M} (hη : η ∈ TauCeti.posRootCone P b) (hη_ne : η ≠ 0) :
    ∃ L : List ι, L ≠ [] ∧ (∀ β ∈ L, β ∈ TauCeti.posRoots P b) ∧ (L.map P.root).sum = η ∧
      ∀ β ∈ L, ∀ γ ∈ L, 0 ≤ P.pairingIn ℤ β γ := by
  have := Fintype.ofFinite ι
  obtain ⟨L, hL_ne, hL_pos, hL_sum, hL_form⟩ :=
    exists_posRoots_list_sum_eq_posForm b hη hη_ne
  refine ⟨L, hL_ne, hL_pos, hL_sum, fun β hβ γ hγ ↦ ?_⟩
  have h2 := two_mul_posRootForm_rootSpanMem (P := P) β γ
  have hlγ : 0 < (P.posRootForm ℤ).rootLength γ := (P.posRootForm ℤ).rootLength_pos γ
  have hnonneg : 0 ≤ (P.posRootForm ℤ).rootLength γ * P.pairingIn ℤ β γ := by
    rw [← h2]
    exact mul_nonneg (by omega) (hL_form β hβ γ hγ)
  nlinarith

/-- **Weyl-dominant projection below `λ`**: if `λ ∈ Λ⁺(P, b)` and `β ∈ Φ⁺(b)` satisfies
`⟨λ, α_β^∨⟩_ℤ ≥ 2`, then there exists `w ∈ W(P)` such that `γ := w • (λ - α_β) ∈ Λ⁺(P, b)`
and `λ - α_β ≤_b γ <_b λ`. -/
theorem exists_dominantIntegral_between_sub_posRoot [Finite ι] [P.IsRootSystem]
    [P.IsCrystallographic] [P.IsReduced] (b : P.Base) {lam : M}
    (hlam : b.IsDominantIntegral lam) {β : ι} (_hβ : β ∈ TauCeti.posRoots P b)
    (hpair : 2 ≤ weightCorootInt P β ⟨lam, hlam.mem_weightLattice⟩) :
    ∃ w : P.weylGroup,
      b.IsDominantIntegral (w • (lam - P.root β)) ∧
        dominanceLE b (lam - P.root β) (w • (lam - P.root β)) ∧
        dominanceLT b (w • (lam - P.root β)) lam := by
  have hsub_w : lam - P.root β ∈ P.weightLattice :=
    Submodule.sub_mem _ hlam.mem_weightLattice (P.root_mem_weightLattice β)
  obtain ⟨w, hw_dom⟩ := b.exists_weylGroup_smul_isDominantIntegral hsub_w
  let γ : M := w • (lam - P.root β)
  have hle : dominanceLE b (lam - P.root β) γ := by
    rw [dominanceLE_iff]
    have hdom_γ := (RootPairing.Base.isDominantIntegral_iff b).mp hw_dom
    have hcone := TauCeti.sub_weylGroup_smul_mem_posRootCone_of_dominantIntegral hdom_γ w⁻¹
    simpa [γ, inv_smul_smul] using hcone
  have hlt : dominanceLT b γ lam := by
    rw [dominanceLT_iff]
    let β' : ι := P.weylGroupToPerm w β
    have hγ_eq : γ = w • lam - P.root β' := by
      simp [γ, β', smul_sub, P.weylGroup_apply_root]
    have hdom_lam := (RootPairing.Base.isDominantIntegral_iff b).mp hlam
    by_cases hβ'_pos : β' ∈ TauCeti.posRoots P b
    · have hlam_le : dominanceLE b γ lam := by
        rw [dominanceLE_iff]
        have hdiff : lam - γ = (lam - w • lam) + P.root β' := by rw [hγ_eq]; abel
        rw [hdiff]
        exact AddSubmonoid.add_mem _
          (TauCeti.sub_weylGroup_smul_mem_posRootCone_of_dominantIntegral hdom_lam w)
          (TauCeti.root_mem_posRootCone_of_mem_posRoots P b hβ'_pos)
      have hne : γ ≠ lam := by
        intro heq
        have hsum0 : P.root β' + (lam - w • lam) = 0 := by
          calc P.root β' + (lam - w • lam) = lam - (w • lam - P.root β') := by abel
            _ = lam - γ := by rw [← hγ_eq]
            _ = 0 := sub_eq_zero.mpr heq.symm
        exact TauCeti.root_add_ne_zero_of_mem_posRoots_of_mem_posRootCone P b hβ'_pos
          (TauCeti.sub_weylGroup_smul_mem_posRootCone_of_dominantIntegral hdom_lam w) hsum0
      exact ⟨hlam_le, hne⟩
    · have hβ'_neg : β' ∈ TauCeti.negRoots P b :=
        (TauCeti.mem_posRoots_or_mem_negRoots P b β').resolve_left hβ'_pos
      let δ : ι := P.reflectionPerm β' β'
      have hδ_pos : δ ∈ TauCeti.posRoots P b :=
        (TauCeti.reflectionPerm_self_mem_posRoots_iff_mem_negRoots P b β').mpr hβ'_neg
      have hδ_root : P.root δ = -P.root β' := by
        simp [δ, P.root_reflectionPerm, P.reflection_apply_self]
      have hγ_eq' : γ = w • lam + P.root δ := by rw [hγ_eq, hδ_root, sub_eq_add_neg]
      have hγ_pair : 0 ≤ weightCorootInt P δ ⟨γ, hw_dom.mem_weightLattice⟩ :=
        weightCorootInt_nonneg_of_isDominantIntegral P b hw_dom hδ_pos
      have hwlam_w : w • lam ∈ P.weightLattice :=
        P.weylGroup_smul_mem_weightLattice w hlam.mem_weightLattice
      have hwl_β' : weightCorootInt P β' ⟨w • lam, hwlam_w⟩ =
          weightCorootInt P β ⟨lam, hlam.mem_weightLattice⟩ :=
        weightCorootInt_weylGroup_smul P w β ⟨lam, hlam.mem_weightLattice⟩
      have hwl_δ : weightCorootInt P δ ⟨w • lam, hwlam_w⟩ =
          -weightCorootInt P β ⟨lam, hlam.mem_weightLattice⟩ := by
        dsimp only [δ]
        rw [weightCorootInt_reflectionPerm_self, hwl_β']
      have hδ_self : weightCorootInt P δ ⟨P.root δ, P.root_mem_weightLattice δ⟩ = 2 := by
        rw [weightCorootInt_root, pairingIn_self_eq_two]
      have hγ_sum : (⟨γ, hw_dom.mem_weightLattice⟩ : P.weightLattice) =
          ⟨w • lam, hwlam_w⟩ + ⟨P.root δ, P.root_mem_weightLattice δ⟩ := by
        ext; exact hγ_eq'
      have hγ_split : weightCorootInt P δ ⟨γ, hw_dom.mem_weightLattice⟩ =
          weightCorootInt P δ ⟨w • lam, hwlam_w⟩ + 2 := by
        rw [hγ_sum, map_add, hδ_self]
      have hwl_δ_eq : weightCorootInt P δ ⟨w • lam, hwlam_w⟩ = -2 := by omega
      have hcor_wl : P.coroot' δ (w • lam) = (-2 : ℤ) := by
        rw [← intCast_weightCorootInt P δ ⟨w • lam, hwlam_w⟩, hwl_δ_eq]
      let v : P.weylGroup :=
        ⟨RootPairing.Equiv.reflection P δ, P.reflection_mem_weylGroup δ⟩ * w
      have hv_lam : v • lam = γ + P.root δ := by
        change P.reflection δ (w • lam) = γ + P.root δ
        rw [P.reflection_apply, hcor_wl, hγ_eq', Int.cast_neg, Int.cast_ofNat, neg_smul,
          sub_neg_eq_add, two_smul]
        abel
      have hlam_le : dominanceLE b γ lam := by
        rw [dominanceLE_iff]
        have hdiff : lam - γ = (lam - v • lam) + P.root δ := by rw [hv_lam]; abel
        rw [hdiff]
        exact AddSubmonoid.add_mem _
          (TauCeti.sub_weylGroup_smul_mem_posRootCone_of_dominantIntegral hdom_lam v)
          (TauCeti.root_mem_posRootCone_of_mem_posRoots P b hδ_pos)
      have hne : γ ≠ lam := by
        intro heq
        have hsum0 : P.root δ + (lam - v • lam) = 0 := by
          calc P.root δ + (lam - v • lam) = lam - (v • lam - P.root δ) := by abel
            _ = lam - γ := by rw [hv_lam, add_sub_cancel_right]
            _ = 0 := sub_eq_zero.mpr heq.symm
        exact TauCeti.root_add_ne_zero_of_mem_posRoots_of_mem_posRootCone P b hδ_pos
          (TauCeti.sub_weylGroup_smul_mem_posRootCone_of_dominantIntegral hdom_lam v) hsum0
      exact ⟨hlam_le, hne⟩
  exact ⟨w, hw_dom, hle, hlt⟩

/-- **Stembridge's covering theorem (part 1)**: if `μ <_b λ` are dominant integral weights, then
there exist a positive root `β ∈ Φ⁺(b)` and a dominant integral weight `γ ∈ Λ⁺(P, b)` such that
`⟨λ, α_β^∨⟩_ℤ ≥ 2` and `μ ≤_b λ - α_β ≤_b γ <_b λ`. -/
theorem exists_posRoot_dominant_between_of_dominanceLT [Finite ι] [P.IsRootSystem]
    [P.IsCrystallographic] [P.IsReduced] (b : P.Base) {μ lam : M}
    (hμ : b.IsDominantIntegral μ) (hlam : b.IsDominantIntegral lam)
    (hlt : dominanceLT b μ lam) :
    ∃ β ∈ TauCeti.posRoots P b, ∃ γ : M,
      b.IsDominantIntegral γ ∧
        2 ≤ weightCorootInt P β ⟨lam, hlam.mem_weightLattice⟩ ∧
        dominanceLE b μ (lam - P.root β) ∧
        dominanceLE b (lam - P.root β) γ ∧
        dominanceLT b γ lam := by
  classical
  have := Fintype.ofFinite ι
  rw [dominanceLT_iff] at hlt
  let η : M := lam - μ
  have hη_cone : η ∈ TauCeti.posRootCone P b := (dominanceLE_iff b).mp hlt.1
  have hη_ne : η ≠ 0 := sub_ne_zero.mpr hlt.2.symm
  obtain ⟨L, hL_ne, hL_pos, hL_sum, hL_form⟩ :=
    exists_posRoots_list_sum_eq_posForm b hη_cone hη_ne
  let m : ℕ := b.cartanMatrix.det.natAbs
  have hm_pos : 0 < m := Int.natAbs_pos.mpr (cartanMatrix_det_ne_zero b)
  have hm_gt0 : (0 : ℤ) < m := Int.natCast_pos.mpr hm_pos
  have hmμ_span : m • μ ∈ P.rootSpan ℤ :=
    natAbs_det_cartanMatrix_smul_mem_rootSpan b hμ.mem_weightLattice
  have hmlam_span : m • lam ∈ P.rootSpan ℤ :=
    natAbs_det_cartanMatrix_smul_mem_rootSpan b hlam.mem_weightLattice
  have hη_span : η ∈ P.rootSpan ℤ := by
    rw [← hL_sum]
    exact list_sum_mem fun x hx ↦ by
      obtain ⟨β, _, rfl⟩ := List.mem_map.mp hx
      exact Submodule.subset_span ⟨β, rfl⟩
  let η_sub : P.rootSpan ℤ := ⟨η, hη_span⟩
  let mμ_sub : P.rootSpan ℤ := ⟨m • μ, hmμ_span⟩
  let mlam_sub : P.rootSpan ℤ := ⟨m • lam, hmlam_span⟩
  have hmlam_eq : mlam_sub = mμ_sub + (m : ℤ) • η_sub := by
    ext
    change m • lam = m • μ + (m : ℤ) • (lam - μ)
    rw [natCast_zsmul, smul_sub]
    abel
  have hmμ_pair : ∀ i ∈ b.support, 0 ≤ P.coroot'In ℤ i mμ_sub := fun i hi ↦ by
    have hcor :
        P.coroot'In ℤ i mμ_sub = (m : ℤ) * weightCorootInt P i ⟨μ, hμ.mem_weightLattice⟩ := by
      apply FaithfulSMul.algebraMap_injective ℤ R
      have h1 := P.algebraMap_coroot'In_apply (S := ℤ) i mμ_sub
      have h2 := intCast_weightCorootInt P i ⟨μ, hμ.mem_weightLattice⟩
      simp only [eq_intCast, mμ_sub, map_nsmul, nsmul_eq_mul] at h1 ⊢
      rw [h1, ← h2]
      push_cast
      rfl
    have hμ_nonneg :=
      (isDominantIntegral_iff_forall_weightCorootInt_nonneg P b hμ.mem_weightLattice).mp hμ i hi
    rw [hcor]
    exact mul_nonneg hm_gt0.le hμ_nonneg
  have hmμ_η_nonneg : 0 ≤ (P.posRootForm ℤ).posForm mμ_sub η_sub := by
    have hη_repr := ((simpleRootSpanBasis b).sum_repr η_sub).symm
    have hη_nonneg := (mem_posRootCone_iff_forall_nonneg_repr b (x := η_sub)).mp hη_cone
    have h2 : 2 * (P.posRootForm ℤ).posForm mμ_sub η_sub =
        ∑ i : b.support, (simpleRootSpanBasis b).repr η_sub i *
          ((P.posRootForm ℤ).rootLength i.1 * P.coroot'In ℤ i.1 mμ_sub) := by
      conv_lhs => enter [2, 2]; rw [hη_repr]
      simp only [map_sum, map_zsmul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsym := posRootForm_posForm_symm mμ_sub (simpleRootSpanBasis b i)
      have hsub_eq : simpleRootSpanBasis b i = P.rootSpanMem ℤ i.1 :=
        Subtype.ext (coe_simpleRootSpanBasis b i)
      have h2i := two_mul_posRootForm_posForm_rootSpanMem (P := P) i.1 mμ_sub
      rw [hsym, hsub_eq]
      linear_combination ((simpleRootSpanBasis b).repr η_sub i) * h2i
    have hsum_nonneg : 0 ≤ ∑ i : b.support, (simpleRootSpanBasis b).repr η_sub i *
        ((P.posRootForm ℤ).rootLength i.1 * P.coroot'In ℤ i.1 mμ_sub) := by
      refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (hη_nonneg i) ?_
      exact mul_nonneg ((P.posRootForm ℤ).rootLength_pos i.1).le (hmμ_pair i.1 i.2)
    omega
  have hη_sub_sum : η_sub = (L.map (P.rootSpanMem ℤ)).sum := by
    apply Subtype.ext
    change η = ((L.map (P.rootSpanMem ℤ)).sum : M)
    have hfn : (Subtype.val ∘ P.rootSpanMem ℤ : ι → M) = P.root := rfl
    rw [AddSubmonoidClass.coe_list_sum, List.map_map, hfn, hL_sum]
  have hsum_len_le : (L.map fun β ↦ (P.posRootForm ℤ).rootLength β).sum ≤
      (P.posRootForm ℤ).posForm η_sub η_sub := by
    have hcalc : (P.posRootForm ℤ).posForm η_sub η_sub =
        (L.map fun β ↦ (L.map fun γ ↦
          (P.posRootForm ℤ).posForm (P.rootSpanMem ℤ β) (P.rootSpanMem ℤ γ)).sum).sum := by
      nth_rw 1 [hη_sub_sum]
      have hlin_sum : ∀ (l : List (P.rootSpan ℤ →ₗ[ℤ] ℤ)) (y : P.rootSpan ℤ),
          l.sum y = (l.map fun f ↦ f y).sum := fun l y ↦ by
        induction l with
        | nil => simp
        | cons f t ih => simp [ih]
      rw [map_list_sum, hlin_sum, List.map_map, List.map_map]
      refine congrArg List.sum (List.map_congr_left fun β _ ↦ ?_)
      simp only [Function.comp_apply]
      rw [hη_sub_sum, map_list_sum, List.map_map]
      rfl
    rw [hcalc]
    clear hcalc
    have hsingle : ∀ (β : ι) (M_list : List ι), β ∈ M_list →
        (∀ γ ∈ M_list,
          0 ≤ (P.posRootForm ℤ).posForm (P.rootSpanMem ℤ β) (P.rootSpanMem ℤ γ)) →
        (P.posRootForm ℤ).rootLength β ≤
          (M_list.map fun γ ↦
            (P.posRootForm ℤ).posForm (P.rootSpanMem ℤ β) (P.rootSpanMem ℤ γ)).sum := by
      intro β M_list hβM hnonneg
      induction M_list with
      | nil => cases hβM
      | cons a t ih =>
        simp only [List.map_cons, List.sum_cons]
        have ha0 : 0 ≤ (P.posRootForm ℤ).posForm (P.rootSpanMem ℤ β) (P.rootSpanMem ℤ a) :=
          hnonneg a (by simp)
        rcases List.mem_cons.mp hβM with rfl | hβt
        · have ht_nonneg : 0 ≤ (t.map fun γ ↦
              (P.posRootForm ℤ).posForm (P.rootSpanMem ℤ β) (P.rootSpanMem ℤ γ)).sum :=
            List.sum_nonneg fun x hx ↦ by
              obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hx
              exact hnonneg γ (by simp [hγ])
          change (P.posRootForm ℤ).posForm (P.rootSpanMem ℤ β) (P.rootSpanMem ℤ β) ≤ _
          linarith
        · have hih := ih hβt fun γ hγ ↦ hnonneg γ (by simp [hγ])
          linarith
    have hdiag_le : ∀ β ∈ L, (P.posRootForm ℤ).rootLength β ≤
        (L.map fun γ ↦
          (P.posRootForm ℤ).posForm (P.rootSpanMem ℤ β) (P.rootSpanMem ℤ γ)).sum :=
      fun β hβ ↦ hsingle β L hβ (hL_form β hβ)
    clear hL_sum hη_sub_sum
    have hgen : ∀ L' : List ι, (∀ β ∈ L', β ∈ L) →
        (L'.map fun β ↦ (P.posRootForm ℤ).rootLength β).sum ≤
        (L'.map fun β ↦ (L.map fun γ ↦
          (P.posRootForm ℤ).posForm (P.rootSpanMem ℤ β) (P.rootSpanMem ℤ γ)).sum).sum := by
      intro L' hL'
      induction L' with
      | nil => simp
      | cons β t ih =>
        simp only [List.map_cons, List.sum_cons]
        exact add_le_add (hdiag_le β (hL' β (by simp))) (ih fun γ hγ ↦ hL' γ (by simp [hγ]))
    exact hgen L fun _ h ↦ h
  have h2_lhs : 2 * (P.posRootForm ℤ).posForm mlam_sub η_sub =
      (L.map fun β ↦ (m : ℤ) * (P.posRootForm ℤ).rootLength β *
        weightCorootInt P β ⟨lam, hlam.mem_weightLattice⟩).sum := by
    rw [hη_sub_sum, map_list_sum, List.map_map, ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun β _ ↦ ?_)
    have hsym := posRootForm_posForm_symm mlam_sub (P.rootSpanMem ℤ β)
    have h2β := two_mul_posRootForm_posForm_rootSpanMem (P := P) β mlam_sub
    have hcor : P.coroot'In ℤ β mlam_sub =
        (m : ℤ) * weightCorootInt P β ⟨lam, hlam.mem_weightLattice⟩ := by
      apply FaithfulSMul.algebraMap_injective ℤ R
      have h1 := P.algebraMap_coroot'In_apply (S := ℤ) β mlam_sub
      have h2 := intCast_weightCorootInt P β ⟨lam, hlam.mem_weightLattice⟩
      simp only [eq_intCast, mlam_sub, map_nsmul, nsmul_eq_mul] at h1 ⊢
      rw [h1, ← h2]
      push_cast
      rfl
    change 2 * (P.posRootForm ℤ).posForm mlam_sub (P.rootSpanMem ℤ β) = _
    rw [hsym, h2β, hcor]
    ring
  have hmlam_η_ge : (m : ℤ) * (L.map fun β ↦ (P.posRootForm ℤ).rootLength β).sum ≤
      (P.posRootForm ℤ).posForm mlam_sub η_sub := by
    rw [hmlam_eq, map_add, LinearMap.add_apply, map_zsmul, LinearMap.smul_apply, Int.zsmul_eq_mul]
    have hmul := mul_le_mul_of_nonneg_left hsum_len_le hm_gt0.le
    linarith
  have hsum_pos : 0 < (L.map fun β ↦ (m : ℤ) * (P.posRootForm ℤ).rootLength β).sum := by
    cases L with
    | nil => exact absurd rfl hL_ne
    | cons β t =>
      simp only [List.map_cons, List.sum_cons]
      have h1 : 0 < (m : ℤ) * (P.posRootForm ℤ).rootLength β :=
        mul_pos hm_gt0 ((P.posRootForm ℤ).rootLength_pos β)
      have h2 : 0 ≤ (t.map fun γ ↦ (m : ℤ) * (P.posRootForm ℤ).rootLength γ).sum :=
        List.sum_nonneg fun x hx ↦ by
          obtain ⟨γ, _, rfl⟩ := List.mem_map.mp hx
          exact mul_nonneg hm_gt0.le ((P.posRootForm ℤ).rootLength_pos γ).le
      linarith
  obtain ⟨β, hβ_L, hβ_ge2⟩ :
      ∃ β ∈ L, 2 ≤ weightCorootInt P β ⟨lam, hlam.mem_weightLattice⟩ := by
    by_contra hnot
    push Not at hnot
    have hle1 : (L.map fun β ↦ (m : ℤ) * (P.posRootForm ℤ).rootLength β *
          weightCorootInt P β ⟨lam, hlam.mem_weightLattice⟩).sum ≤
        (L.map fun β ↦ (m : ℤ) * (P.posRootForm ℤ).rootLength β).sum := by
      clear hL_sum hη_sub_sum h2_lhs hmlam_η_ge hsum_pos hL_ne hsum_len_le
      have hgen : ∀ L' : List ι, (∀ β ∈ L', weightCorootInt P β ⟨lam, hlam.mem_weightLattice⟩ ≤ 1) →
          (L'.map fun β ↦ (m : ℤ) * (P.posRootForm ℤ).rootLength β *
            weightCorootInt P β ⟨lam, hlam.mem_weightLattice⟩).sum ≤
          (L'.map fun β ↦ (m : ℤ) * (P.posRootForm ℤ).rootLength β).sum := by
        intro L' hL'
        induction L' with
        | nil => simp
        | cons γ t ih =>
          simp only [List.map_cons, List.sum_cons]
          have hγ1 : weightCorootInt P γ ⟨lam, hlam.mem_weightLattice⟩ ≤ 1 := hL' γ (by simp)
          have hpos : 0 ≤ (m : ℤ) * (P.posRootForm ℤ).rootLength γ :=
            mul_nonneg hm_gt0.le ((P.posRootForm ℤ).rootLength_pos γ).le
          exact add_le_add (mul_le_of_le_one_right hpos hγ1) (ih fun α hα ↦ hL' α (by simp [hα]))
      exact hgen L fun γ hγ ↦ by have := hnot γ hγ; omega
    have hmul_sum : (L.map fun β ↦ (m : ℤ) * (P.posRootForm ℤ).rootLength β).sum =
        (m : ℤ) * (L.map fun β ↦ (P.posRootForm ℤ).rootLength β).sum := by
      rw [← List.sum_map_mul_left]
    linarith
  have hβ_pos : β ∈ TauCeti.posRoots P b := hL_pos β hβ_L
  have hμ_le_sub : dominanceLE b μ (lam - P.root β) := by
    rw [dominanceLE_iff]
    have hdiff : (lam - P.root β) - μ = ((L.erase β).map P.root).sum := by
      have h1 : (L.erase β).map P.root = (L.map P.root).erase (P.root β) :=
        List.map_erase P.root.injective L
      have hmem : P.root β ∈ L.map P.root := List.mem_map_of_mem hβ_L
      have hsum_er : P.root β + ((L.map P.root).erase (P.root β)).sum = (L.map P.root).sum :=
        List.sum_erase hmem
      rw [h1]
      calc (lam - P.root β) - μ = (lam - μ) - P.root β := by abel
        _ = (L.map P.root).sum - P.root β := by rw [hL_sum]
        _ = ((L.map P.root).erase (P.root β)).sum := by rw [← hsum_er]; abel
    rw [hdiff, mem_posRootCone_iff_exists_list_posRoots]
    exact ⟨L.erase β, fun γ hγ ↦ hL_pos γ (List.mem_of_mem_erase hγ), rfl⟩
  obtain ⟨w, hw_dom, hsub_le, hγ_lt⟩ :=
    exists_dominantIntegral_between_sub_posRoot b hlam hβ_pos hβ_ge2
  exact ⟨β, hβ_pos, w • (lam - P.root β), hw_dom, hβ_ge2, hμ_le_sub, hsub_le, hγ_lt⟩

/-- **Stembridge's covering theorem (part 2)**: if `μ ⋖ λ` is a covering relation in the poset
of dominant integral weights `(Λ⁺(P, b), ≤_b)`, then `λ - μ` is a positive root. -/
theorem sub_eq_posRoot_of_dominantCovers [Finite ι] [P.IsRootSystem] [P.IsCrystallographic]
    [P.IsReduced] (b : P.Base) {μ lam : M} (hcov : DominantCovers b μ lam) :
    ∃ β ∈ TauCeti.posRoots P b, lam - μ = P.root β := by
  rw [dominantCovers_iff] at hcov
  rcases hcov with ⟨hμ, hlam, hlt, hno⟩
  obtain ⟨β, hβ_pos, γ, hγ_dom, _, hμ_le_sub, hsub_le_γ, hγ_lt⟩ :=
    exists_posRoot_dominant_between_of_dominanceLT b hμ hlam hlt
  have hμ_le_γ : dominanceLE b μ γ := dominanceLE_trans b hμ_le_sub hsub_le_γ
  have hμ_eq_γ : μ = γ := by
    by_contra hne
    exact hno ⟨γ, hγ_dom, (dominanceLT_iff b).mpr ⟨hμ_le_γ, hne⟩, hγ_lt⟩
  have hγ_le_sub : dominanceLE b γ (lam - P.root β) := hμ_eq_γ ▸ hμ_le_sub
  have hsub_eq_γ : lam - P.root β = γ := dominanceLE_antisymm b hsub_le_γ hγ_le_sub
  have hsub_eq_μ : lam - P.root β = μ := hsub_eq_γ.trans hμ_eq_γ.symm
  refine ⟨β, hβ_pos, ?_⟩
  rw [← hsub_eq_μ]
  abel

end CoveringTheorem

end PaperLib.RootSystem
