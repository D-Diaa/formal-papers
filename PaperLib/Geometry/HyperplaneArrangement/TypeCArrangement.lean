/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.HyperplaneArrangement.FiniteField

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Logic.Relation

/-!
# Whitney Expansion and Type C Finite-Field Polynomials

This module establishes Whitney's central subset-expansion formula for set-based affine
arrangements and develops Athanasiadis's odd-modulus point-counting method for Type C hyperplane
arrangements and their boxed extensions over `EuclideanSpace ℝ (Fin n)`, under standard Lean
axioms:

- **Whitney's central subset-expansion formula**: for any central finite affine arrangement `A`
  (`∀ H ∈ A, 0 ∈ H`) in a finite-dimensional vector space `V` over a field `K`,
  `charPolySet A = ∑ S ∈ A.powerset, (-1 : Polynomial ℤ) ^ S.card * X ^ finrank K ↥(...)`.
- **Canonical Type C hyperplanes and boxed extensions**: `coordZeroHyperplane`,
  `sumZeroHyperplane`, `diffZeroHyperplane`, and `coordHalfHyperplane`, primitive integer
  defining equations, membership characterizations over `ℝ` and over arbitrary commutative rings
  `F`, `IsTypeCHyperplane`, `IsTypeCArrangement`, `boxedTypeCArrangement`, and rationality.
- **Exact odd-modulus point counting**: via signed parity components (`Relation.EqvGen` on
  `Fin n × Bool`), for every `S ⊆ A` and every odd `q ≥ 1`, both `⨅ H ∈ S, H.direction` over `ℝ`
  and the zero locus of `S` over `ZMod q` are parameterized by free component assignments,
  yielding `(charPolySet A).eval q = |modComplement (ZMod q) A|` for all odd `q`.
- **Boxed shift theorem**: for every odd `q ≥ 3`, a symmetric-representative bijection
  `ZMod (q - 2) ≃ {a : ZMod q // 2 * a ≠ 1 ∧ 2 * a ≠ -1}` identifies boxed complement counts over
  `ZMod q` with Type C complement counts over `ZMod (q - 2)`, proving
  `charPolySet (boxedTypeCArrangement n A) = (charPolySet A).comp (X - 2)`.

## Main declarations

- `HyperplaneArrangement.charPolySet_eq_sum_powerset_of_zero_mem`.
- `HyperplaneArrangement.coordZeroHyperplane`, `HyperplaneArrangement.sumZeroHyperplane`,
  `HyperplaneArrangement.diffZeroHyperplane`, `HyperplaneArrangement.coordHalfHyperplane`.
- `HyperplaneArrangement.IsTypeCHyperplane`, `HyperplaneArrangement.IsTypeCArrangement`,
  `HyperplaneArrangement.boxedTypeCArrangement`,
  `HyperplaneArrangement.isRationalArrangement_of_isTypeCArrangement`,
  `HyperplaneArrangement.isRationalArrangement_boxedTypeCArrangement`.
- `HyperplaneArrangement.isUnit_two_zmod_of_odd`,
  `HyperplaneArrangement.charPolySet_eval_odd_eq_natCard_modComplement`,
  `HyperplaneArrangement.charPolySet_boxedTypeCArrangement`.
-/

public section

namespace HyperplaneArrangement

open scoped Affine Finset
open Module (finrank)

/-! ### 1. Whitney's central subset-expansion formula -/

section WhitneyCentral

private lemma sum_powerset_insert_of_notMem {α R : Type*} [DecidableEq α] [AddCommMonoid R]
    {a : α} {B : Finset α} (ha : a ∉ B) (h : Finset α → R) :
    ∑ S ∈ (insert a B).powerset, h S = ∑ S ∈ B.powerset, (h S + h (insert a S)) := by
  have hdisj : Disjoint B.powerset (B.powerset.image (insert a)) := by
    rw [Finset.disjoint_left]
    intro S hS₁ hS₂
    obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hS₂
    exact ha (Finset.mem_powerset.mp hS₁ (Finset.mem_insert_self a T))
  have hinj : Set.InjOn (insert a) (B.powerset : Set (Finset α)) := by
    intro S₁ hS₁ S₂ hS₂ hEq
    have h₁ : a ∉ S₁ := fun hmem ↦ ha (Finset.mem_powerset.mp hS₁ hmem)
    have h₂ : a ∉ S₂ := fun hmem ↦ ha (Finset.mem_powerset.mp hS₂ hmem)
    simpa [h₁, h₂] using congrArg (fun S ↦ S.erase a) hEq
  rw [Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image hinj,
    Finset.sum_add_distrib]

private lemma sum_powerset_neg_one_pow_image {α β R : Type*} [DecidableEq β]
    [CommRing R] (B : Finset α) (f : α → β) (g : Finset β → R) :
    ∑ S ∈ B.powerset, (-1 : R) ^ S.card * g (S.image f) =
      ∑ T ∈ (B.image f).powerset, (-1 : R) ^ T.card * g T := by
  classical
  induction B using Finset.induction generalizing g with
  | empty => simp
  | insert a B' ha ih =>
    rw [sum_powerset_insert_of_notMem ha]
    have hstep :
        ∑ S ∈ B'.powerset,
          ((-1 : R) ^ S.card * g (S.image f) +
            (-1 : R) ^ (insert a S).card * g ((insert a S).image f)) =
          ∑ S ∈ B'.powerset,
            (-1 : R) ^ S.card * (g (S.image f) - g (insert (f a) (S.image f))) := by
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      have haS : a ∉ S := fun hmem ↦ ha (Finset.mem_powerset.mp hS hmem)
      rw [Finset.card_insert_of_notMem haS, Finset.image_insert, pow_succ]
      ring
    rw [hstep, ih (fun T ↦ g T - g (insert (f a) T))]
    by_cases hfa : f a ∈ B'.image f
    · have himg : (insert a B').image f = B'.image f := by
        rw [Finset.image_insert, Finset.insert_eq_of_mem hfa]
      rw [himg]
      have hU : B'.image f = insert (f a) ((B'.image f).erase (f a)) :=
        (Finset.insert_erase hfa).symm
      rw [hU, sum_powerset_insert_of_notMem (Finset.notMem_erase _ _),
        sum_powerset_insert_of_notMem (Finset.notMem_erase _ _)]
      refine Finset.sum_congr rfl fun T hT ↦ ?_
      have hfaT : f a ∉ T := fun hmem ↦
        Finset.notMem_erase (f a) (B'.image f) (Finset.mem_powerset.mp hT hmem)
      rw [Finset.insert_idem, sub_self, mul_zero, add_zero, Finset.card_insert_of_notMem hfaT,
        pow_succ]
      ring
    · rw [Finset.image_insert, sum_powerset_insert_of_notMem hfa]
      refine Finset.sum_congr rfl fun T hT ↦ ?_
      have hfaT : f a ∉ T := fun hmem ↦ hfa (Finset.mem_powerset.mp hT hmem)
      rw [Finset.card_insert_of_notMem hfaT, pow_succ]
      ring

private lemma sum_powerset_neg_one_pow {α : Type*} [DecidableEq α] (B : Finset α) :
    ∑ S ∈ B.powerset, (-1 : ℤ) ^ S.card = if B = ∅ then 1 else 0 := by
  induction B using Finset.induction with
  | empty => simp
  | insert a B' ha _ =>
    rw [sum_powerset_insert_of_notMem ha,
      ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.insert_ne_empty a B')]
    refine Finset.sum_eq_zero fun S hS ↦ ?_
    have haS : a ∉ S := fun hmem ↦ ha (Finset.mem_powerset.mp hS hmem)
    rw [Finset.card_insert_of_notMem haS, pow_succ]
    ring

private lemma charPolySet_eq_sum_powerset_of_zero_mem_aux {K : Type*} [Field K] :
    ∀ (m : ℕ) {V : Type*} [AddCommGroup V] [Module K V] [Module.Finite K V]
      {A : Finset (AffineHyperplane K V)}, A.card ≤ m → (∀ H ∈ A, (0 : V) ∈ H) →
      charPolySet A =
        ∑ S ∈ A.powerset,
          (-1 : Polynomial ℤ) ^ S.card *
            Polynomial.X ^ finrank K ↥(⨅ H ∈ S, H.direction) := by
  intro m
  induction m with
  | zero =>
    intro V _ _ _ A hcard _
    have hA : A = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    subst hA
    have htop : (⨅ H ∈ (∅ : Finset (AffineHyperplane K V)), H.direction) = ⊤ := by simp
    rw [charPolySet_empty, Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty,
      pow_zero, one_mul, htop, finrank_top]
  | succ m ih =>
    classical
    intro V _ _ _ A hcard h0
    rcases A.eq_empty_or_nonempty with rfl | ⟨H₀, hH₀⟩
    · have htop : (⨅ H ∈ (∅ : Finset (AffineHyperplane K V)), H.direction) = ⊤ := by simp
      rw [charPolySet_empty, Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty,
        pow_zero, one_mul, htop, finrank_top]
    · let B : Finset (AffineHyperplane K V) := A.erase H₀
      have hH₀_notMem : H₀ ∉ B := Finset.notMem_erase H₀ A
      have hAB : insert H₀ B = A := Finset.insert_erase hH₀
      have hB_card : B.card ≤ m := by
        have hB_lt : B.card < A.card := Finset.card_erase_lt_of_mem hH₀
        omega
      have hB0 : ∀ H ∈ B, (0 : V) ∈ H := fun H hH ↦ h0 H (Finset.mem_of_mem_erase hH)
      have hIH_B := ih hB_card hB0
      let W₀ : Submodule K V := H₀.direction
      have hmem_H₀ : ∀ v : V, v ∈ H₀ ↔ v ∈ W₀ := fun v ↦ by
        change v ∈ H₀.toAffineSubspace ↔ v ∈ W₀
        rw [← H₀.toAffineSubspace.vsub_right_mem_direction_iff_mem (h0 H₀ hH₀) v,
          vsub_eq_sub, sub_zero]
        rfl
      let eW : ↥H₀ ≃ᵃ[K] ↥W₀ :=
        { toFun := fun x ↦ ⟨x.1, (hmem_H₀ x.1).mp x.2⟩
          invFun := fun w ↦ ⟨w.1, (hmem_H₀ w.1).mpr w.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          linear := LinearEquiv.refl K ↥W₀
          map_vadd' := fun _ _ ↦ by ext; rfl }
      let R : Finset (AffineHyperplane K ↥W₀) := restrictAlong A H₀ eW
      let rest (H : ↥B) : AffineHyperplane K ↥H₀ :=
        restrictHyperplane (Finset.mem_erase.mp H.2).1
          ⟨0, Set.mem_inter (h0 H₀ hH₀) (h0 H.1 (Finset.mem_of_mem_erase H.2))⟩
      have hrest_mem : ∀ (H : ↥B) (x : ↥H₀), x ∈ rest H ↔ (x : V) ∈ H.1 :=
        fun H _ ↦ mem_restrictHyperplane_iff _ _
      have hrest_dir : ∀ (H : ↥B),
          (rest H).direction = H.1.direction.comap H₀.direction.subtype :=
        fun H ↦ direction_restrictHyperplane _ _
      let π : ↥B → AffineHyperplane K ↥W₀ := fun H ↦ (rest H).map eW
      have hR_eq : R = B.attach.image π := by
        ext K'
        rw [mem_restrictAlong_iff, mem_restrictAffine_iff, Finset.mem_image]
        constructor
        · rintro ⟨H, hHA, hne, hinter, hEq⟩
          have hHB : H ∈ B := Finset.mem_erase.mpr ⟨hne, hHA⟩
          refine ⟨⟨H, hHB⟩, Finset.mem_attach B _, ?_⟩
          have hEq' := congrArg (AffineHyperplane.map eW) hEq
          rw [← AffineHyperplane.map_symm, Equiv.apply_symm_apply] at hEq'
          have hrest : rest ⟨H, hHB⟩ = restrictHyperplane hne hinter :=
            AffineHyperplane.ext fun x ↦
              (hrest_mem ⟨H, hHB⟩ x).trans (mem_restrictHyperplane_iff hne hinter).symm
          dsimp only [π]
          rwa [hrest]
        · rintro ⟨⟨H, hHB⟩, _, rfl⟩
          refine ⟨H, Finset.mem_of_mem_erase hHB, (Finset.mem_erase.mp hHB).1,
            ⟨0, Set.mem_inter (h0 H₀ hH₀) (h0 H (Finset.mem_of_mem_erase hHB))⟩, ?_⟩
          dsimp only [π]
          rw [← AffineHyperplane.map_symm, Equiv.symm_apply_apply]
      have hR_card : R.card ≤ m := by
        rw [hR_eq]
        exact le_trans Finset.card_image_le (by simpa using hB_card)
      have hR0 : ∀ K' ∈ R, (0 : ↥W₀) ∈ K' := fun K' hK' ↦ by
        rw [hR_eq, Finset.mem_image] at hK'
        obtain ⟨H, _, rfl⟩ := hK'
        dsimp only [π]
        rw [AffineHyperplane.mem_map_iff, hrest_mem H]
        exact h0 H.1 (Finset.mem_of_mem_erase H.2)
      have hIH_R := ih hR_card hR0
      have hfinrank : ∀ S' : Finset ↥B,
          finrank K ↥(⨅ K' ∈ S'.image π, K'.direction) =
            finrank K ↥(⨅ H ∈ insert H₀ (S'.image Subtype.val), H.direction) := fun S' ↦ by
        have hmap :
            (⨅ K' ∈ S'.image π, K'.direction).map W₀.subtype =
              ⨅ H ∈ insert H₀ (S'.image Subtype.val), H.direction := by
          ext v
          simp only [Submodule.mem_map, Submodule.mem_iInf, Finset.mem_image, Finset.mem_insert,
            forall_eq_or_imp, forall_exists_index, and_imp]
          constructor
          · rintro ⟨w, hw, rfl⟩
            refine ⟨w.2, fun H h hh hEq ↦ ?_⟩
            subst hEq
            have hw' := hw (π h) h hh rfl
            dsimp only [π] at hw'
            rw [AffineHyperplane.direction_map, hrest_dir h, Submodule.mem_map] at hw'
            obtain ⟨u, hu, huw⟩ := hw'
            have hu_eq : (u : V) = W₀.subtype w := by
              rw [← huw]; rfl
            rw [← hu_eq]
            exact Submodule.mem_comap.mp hu
          · rintro ⟨hv₀, hvS⟩
            refine ⟨⟨v, hv₀⟩, fun K' h hh hEq ↦ ?_, rfl⟩
            subst hEq
            dsimp only [π]
            rw [AffineHyperplane.direction_map, hrest_dir h, Submodule.mem_map]
            exact ⟨⟨v, hv₀⟩, Submodule.mem_comap.mpr (hvS h.1 h hh rfl), rfl⟩
        rw [← hmap]
        exact ((⨅ K' ∈ S'.image π, K'.direction).equivMapOfInjective
          W₀.subtype W₀.injective_subtype).finrank_eq
      have hR_sum :
          charPolySet R =
            ∑ S' ∈ B.attach.powerset,
              (-1 : Polynomial ℤ) ^ S'.card *
                Polynomial.X ^ finrank K ↥(⨅ K' ∈ S'.image π, K'.direction) := by
        rw [hIH_R, hR_eq]
        exact (sum_powerset_neg_one_pow_image B.attach π
          (fun T ↦ Polynomial.X ^ finrank K ↥(⨅ K' ∈ T, K'.direction))).symm
      have hR_sum' :
          -charPolySet R =
            ∑ S ∈ B.powerset,
              (-1 : Polynomial ℤ) ^ (insert H₀ S).card *
                Polynomial.X ^ finrank K ↥(⨅ H ∈ insert H₀ S, H.direction) := by
        rw [hR_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_bij (fun S' _ ↦ S'.image Subtype.val) ?_ ?_ ?_ ?_
        · intro S' _
          exact Finset.mem_powerset.mpr (Finset.image_subset_iff.mpr fun H _ ↦ H.2)
        · intro S₁ _ S₂ _ hEq
          exact Finset.image_injective Subtype.val_injective hEq
        · intro S hS
          refine ⟨B.attach.filter (fun H ↦ H.1 ∈ S),
            Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
          ext H
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and,
            Subtype.exists]
          exact ⟨fun ⟨H', hHB, hH'S, hEq⟩ ↦ hEq ▸ hH'S,
            fun hHS ↦ ⟨H, Finset.mem_powerset.mp hS hHS, hHS, rfl⟩⟩
        · intro S' hS'
          have hnot : H₀ ∉ S'.image Subtype.val := by
            simp only [Finset.mem_image, Subtype.exists]
            rintro ⟨H, hHB, _, rfl⟩
            exact hH₀_notMem hHB
          rw [Finset.card_insert_of_notMem hnot,
            Finset.card_image_of_injective S' Subtype.val_injective, hfinrank S', pow_succ]
          ring
      have hsub := charPolySet_eq_sub_restrictAlong hH₀ eW
      change charPolySet A = charPolySet B - charPolySet R at hsub
      rw [hsub, sub_eq_add_neg, hIH_B, hR_sum', ← hAB,
        sum_powerset_insert_of_notMem hH₀_notMem]
      simp_rw [← Finset.sum_add_distrib]

/-- **Whitney's central subset-expansion formula**: for any finite central affine hyperplane
arrangement `A` (`∀ H ∈ A, 0 ∈ H`) in a finite-dimensional vector space `V` over a field `K`,
`charPolySet A = ∑ S ∈ A.powerset, (-1) ^ S.card * X ^ finrank K ↥(⨅ H ∈ S, H.direction)`. -/
theorem charPolySet_eq_sum_powerset_of_zero_mem {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [Module.Finite K V] {A : Finset (AffineHyperplane K V)}
    (h0 : ∀ H ∈ A, (0 : V) ∈ H) :
    charPolySet A =
      ∑ S ∈ A.powerset,
        (-1 : Polynomial ℤ) ^ S.card * Polynomial.X ^ finrank K ↥(⨅ H ∈ S, H.direction) :=
  charPolySet_eq_sum_powerset_of_zero_mem_aux A.card le_rfl h0

end WhitneyCentral

/-! ### 2. Canonical Type C hyperplanes and boxed arrangements -/

section TypeCHyperplanes

private def coordVec {n : ℕ} (i : Fin n) : Fin n → ℤ := Pi.single i 1

private lemma coordVec_ne_zero {n : ℕ} (i : Fin n) : coordVec i ≠ 0 := fun h ↦ by
  have := congrFun h i
  simp [coordVec] at this

private lemma intEqGcd_coordVec {n : ℕ} (i : Fin n) : intEqGcd (coordVec i) 0 = 1 := by
  rw [intEqGcd_def, Int.natAbs_zero, Nat.gcd_zero_left]
  refine Nat.dvd_one.mp ?_
  have hdvd := Finset.gcd_dvd (Finset.mem_univ i) (f := fun j : Fin n ↦ (coordVec i j).natAbs)
  simpa [coordVec] using hdvd

private def sumVec {n : ℕ} (i j : Fin n) : Fin n → ℤ := Pi.single i 1 + Pi.single j 1

private lemma sumVec_ne_zero {n : ℕ} {i j : Fin n} (hij : i ≠ j) : sumVec i j ≠ 0 := fun h ↦ by
  have := congrFun h i
  simp [sumVec, Pi.single_eq_of_ne hij] at this

private lemma intEqGcd_sumVec {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    intEqGcd (sumVec i j) 0 = 1 := by
  rw [intEqGcd_def, Int.natAbs_zero, Nat.gcd_zero_left]
  refine Nat.dvd_one.mp ?_
  have hdvd := Finset.gcd_dvd (Finset.mem_univ i) (f := fun k : Fin n ↦ (sumVec i j k).natAbs)
  simpa [sumVec, Pi.single_eq_of_ne hij] using hdvd

private def diffVec {n : ℕ} (i j : Fin n) : Fin n → ℤ := Pi.single i 1 - Pi.single j 1

private lemma diffVec_ne_zero {n : ℕ} {i j : Fin n} (hij : i ≠ j) : diffVec i j ≠ 0 := fun h ↦ by
  have := congrFun h i
  simp [diffVec, Pi.single_eq_of_ne hij] at this

private lemma intEqGcd_diffVec {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    intEqGcd (diffVec i j) 0 = 1 := by
  rw [intEqGcd_def, Int.natAbs_zero, Nat.gcd_zero_left]
  refine Nat.dvd_one.mp ?_
  have hdvd := Finset.gcd_dvd (Finset.mem_univ i) (f := fun k : Fin n ↦ (diffVec i j k).natAbs)
  simpa [diffVec, Pi.single_eq_of_ne hij] using hdvd

private def coordHalfVec {n : ℕ} (i : Fin n) : Fin n → ℤ := Pi.single i 2

private lemma coordHalfVec_ne_zero {n : ℕ} (i : Fin n) : coordHalfVec i ≠ 0 := fun h ↦ by
  have := congrFun h i
  simp [coordHalfVec] at this

private lemma intEqGcd_coordHalfVec {n : ℕ} (b : Bool) (i : Fin n) :
    intEqGcd (coordHalfVec i) (if b then 1 else -1) = 1 := by
  rw [intEqGcd_def]
  cases b <;> simp

/-- Coordinate hyperplane `{x ∈ ℝⁿ | x i = 0}` in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def coordZeroHyperplane (n : ℕ) (i : Fin n) :
    AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)) :=
  mkOfIntEq (coordVec_ne_zero i) 0

/-- Sum hyperplane `{x ∈ ℝⁿ | x i + x j = 0}` in `EuclideanSpace ℝ (Fin n)`. When `i = j`, this
equals `coordZeroHyperplane n i`. -/
noncomputable def sumZeroHyperplane (n : ℕ) (i j : Fin n) :
    AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)) :=
  if hij : i = j then coordZeroHyperplane n i else mkOfIntEq (sumVec_ne_zero hij) 0

/-- Difference hyperplane `{x ∈ ℝⁿ | x i - x j = 0}` in `EuclideanSpace ℝ (Fin n)` (with diagonal
fallback `coordZeroHyperplane n i` when `i = j`). -/
noncomputable def diffZeroHyperplane (n : ℕ) (i j : Fin n) :
    AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)) :=
  if hij : i = j then coordZeroHyperplane n i else mkOfIntEq (diffVec_ne_zero hij) 0

/-- Boxed half-integer hyperplane `{x ∈ ℝⁿ | 2 * x i = ±1}` in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def coordHalfHyperplane (n : ℕ) (b : Bool) (i : Fin n) :
    AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)) :=
  mkOfIntEq (coordHalfVec_ne_zero i) (if b then 1 else -1)

@[simp] theorem sumZeroHyperplane_self (n : ℕ) (i : Fin n) :
    sumZeroHyperplane n i i = coordZeroHyperplane n i :=
  dite_eq_left_of_eq_true (eq_true rfl)

@[simp] theorem diffZeroHyperplane_self (n : ℕ) (i : Fin n) :
    diffZeroHyperplane n i i = coordZeroHyperplane n i :=
  dite_eq_left_of_eq_true (eq_true rfl)

theorem isPrimitiveIntEq_coordZeroHyperplane (n : ℕ) (i : Fin n) :
    IsPrimitiveIntEq (coordZeroHyperplane n i) (Pi.single i 1) 0 :=
  isPrimitiveIntEq_iff.mpr ⟨isIntDefiningEq_mkOfIntEq (coordVec_ne_zero i) 0, intEqGcd_coordVec i⟩

theorem isPrimitiveIntEq_sumZeroHyperplane {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    IsPrimitiveIntEq (sumZeroHyperplane n i j) (Pi.single i 1 + Pi.single j 1) 0 := by
  rw [sumZeroHyperplane, dite_eq_right_of_eq_false (eq_false hij)]
  exact isPrimitiveIntEq_iff.mpr
    ⟨isIntDefiningEq_mkOfIntEq (sumVec_ne_zero hij) 0, intEqGcd_sumVec hij⟩

theorem isPrimitiveIntEq_diffZeroHyperplane {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    IsPrimitiveIntEq (diffZeroHyperplane n i j) (Pi.single i 1 - Pi.single j 1) 0 := by
  rw [diffZeroHyperplane, dite_eq_right_of_eq_false (eq_false hij)]
  exact isPrimitiveIntEq_iff.mpr
    ⟨isIntDefiningEq_mkOfIntEq (diffVec_ne_zero hij) 0, intEqGcd_diffVec hij⟩

theorem isPrimitiveIntEq_coordHalfHyperplane (n : ℕ) (b : Bool) (i : Fin n) :
    IsPrimitiveIntEq (coordHalfHyperplane n b i) (Pi.single i 2) (if b then 1 else -1) :=
  isPrimitiveIntEq_iff.mpr
    ⟨isIntDefiningEq_mkOfIntEq (coordHalfVec_ne_zero i) _, intEqGcd_coordHalfVec b i⟩

@[simp, grind =] theorem mem_coordZeroHyperplane_iff {n : ℕ} {i : Fin n}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ coordZeroHyperplane n i ↔ x i = 0 := by
  rw [coordZeroHyperplane, mem_mkOfIntEq_iff]
  simp [coordVec, Pi.single_apply]

@[simp, grind =] theorem mem_sumZeroHyperplane_iff {n : ℕ} {i j : Fin n}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ sumZeroHyperplane n i j ↔ x i + x j = 0 := by
  by_cases hij : i = j
  · subst hij
    rw [sumZeroHyperplane_self, mem_coordZeroHyperplane_iff]
    constructor <;> intro h <;> linarith
  · rw [sumZeroHyperplane, dite_eq_right_of_eq_false (eq_false hij), mem_mkOfIntEq_iff]
    simp [sumVec, Pi.single_apply, add_mul, Finset.sum_add_distrib]

theorem mem_diffZeroHyperplane_iff {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ diffZeroHyperplane n i j ↔ x i - x j = 0 := by
  rw [diffZeroHyperplane, dite_eq_right_of_eq_false (eq_false hij), mem_mkOfIntEq_iff]
  simp [diffVec, Pi.single_apply, sub_mul, Finset.sum_sub_distrib]

@[simp, grind =] theorem mem_coordHalfHyperplane_iff {n : ℕ} {b : Bool} {i : Fin n}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ coordHalfHyperplane n b i ↔ x i = if b then (1 / 2 : ℝ) else -(1 / 2 : ℝ) := by
  rw [coordHalfHyperplane, mem_mkOfIntEq_iff]
  have hsum : (∑ k : Fin n, (coordHalfVec i k : ℝ) * x k) = 2 * x i := by
    simp [coordHalfVec, Pi.single_apply]
  rw [hsum]
  cases b <;> simp only [↓reduceIte, Bool.false_eq_true, Int.cast_one, Int.cast_neg] <;>
    constructor <;> intro h <;> linarith

theorem sumZeroHyperplane_comm (n : ℕ) (i j : Fin n) :
    sumZeroHyperplane n i j = sumZeroHyperplane n j i :=
  AffineHyperplane.ext fun x ↦ by
    rw [mem_sumZeroHyperplane_iff, mem_sumZeroHyperplane_iff, add_comm]

theorem diffZeroHyperplane_comm (n : ℕ) (i j : Fin n) :
    diffZeroHyperplane n i j = diffZeroHyperplane n j i := by
  by_cases hij : i = j
  · subst hij; rfl
  · refine AffineHyperplane.ext fun x ↦ ?_
    rw [mem_diffZeroHyperplane_iff hij, mem_diffZeroHyperplane_iff (Ne.symm hij),
      sub_eq_zero, sub_eq_zero, eq_comm]

section ModTypeC
variable (F : Type*) [CommRing F] {n : ℕ}

@[simp, grind =] theorem mem_modHyperplane_coordZeroHyperplane_iff {i : Fin n}
    {x : Fin n → F} :
    x ∈ modHyperplane F (coordZeroHyperplane n i) ↔ x i = 0 := by
  rw [mem_modHyperplane_of_isPrimitiveIntEq F (isPrimitiveIntEq_coordZeroHyperplane n i)]
  simp [Pi.single_apply]

theorem mem_modHyperplane_sumZeroHyperplane_iff {i j : Fin n} (hij : i ≠ j)
    {x : Fin n → F} :
    x ∈ modHyperplane F (sumZeroHyperplane n i j) ↔ x i + x j = 0 := by
  rw [mem_modHyperplane_of_isPrimitiveIntEq F (isPrimitiveIntEq_sumZeroHyperplane hij)]
  simp [Pi.single_apply, add_mul, Finset.sum_add_distrib]

theorem mem_modHyperplane_diffZeroHyperplane_iff {i j : Fin n} (hij : i ≠ j)
    {x : Fin n → F} :
    x ∈ modHyperplane F (diffZeroHyperplane n i j) ↔ x i - x j = 0 := by
  rw [mem_modHyperplane_of_isPrimitiveIntEq F (isPrimitiveIntEq_diffZeroHyperplane hij)]
  simp [Pi.single_apply, sub_mul, Finset.sum_sub_distrib]

@[simp, grind =] theorem mem_modHyperplane_coordHalfHyperplane_iff {b : Bool} {i : Fin n}
    {x : Fin n → F} :
    x ∈ modHyperplane F (coordHalfHyperplane n b i) ↔ (2 : F) * x i = if b then 1 else -1 := by
  rw [mem_modHyperplane_of_isPrimitiveIntEq F (isPrimitiveIntEq_coordHalfHyperplane n b i)]
  have hsum : (∑ k : Fin n, ((Pi.single i (2 : ℤ) : Fin n → ℤ) k : F) * x k) =
      (2 : F) * x i := by
    simp [Pi.single_apply]
  rw [hsum]
  cases b <;> simp

end ModTypeC

/-- Predicate that a hyperplane `H` in `EuclideanSpace ℝ (Fin n)` belongs to the Type C Coxeter
arrangement (`x_i = 0`, `x_i + x_j = 0`, or `x_i - x_j = 0` with `i ≠ j`). -/
def IsTypeCHyperplane {n : ℕ} (H : AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n))) : Prop :=
  (∃ i : Fin n, H = coordZeroHyperplane n i) ∨
  (∃ i j : Fin n, i ≠ j ∧ H = sumZeroHyperplane n i j) ∨
  (∃ i j : Fin n, i ≠ j ∧ H = diffZeroHyperplane n i j)

lemma isTypeCHyperplane_def {n : ℕ} (H : AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n))) :
    IsTypeCHyperplane H ↔
      (∃ i : Fin n, H = coordZeroHyperplane n i) ∨
      (∃ i j : Fin n, i ≠ j ∧ H = sumZeroHyperplane n i j) ∨
      (∃ i j : Fin n, i ≠ j ∧ H = diffZeroHyperplane n i j) := by
  rfl

@[simp, grind =] theorem isTypeCHyperplane_iff {n : ℕ}
    {H : AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n))} :
    IsTypeCHyperplane H ↔
      (∃ i : Fin n, H = coordZeroHyperplane n i) ∨
      (∃ i j : Fin n, i ≠ j ∧ H = sumZeroHyperplane n i j) ∨
      (∃ i j : Fin n, i ≠ j ∧ H = diffZeroHyperplane n i j) := by
  rfl

theorem isTypeCHyperplane_coordZeroHyperplane (n : ℕ) (i : Fin n) :
    IsTypeCHyperplane (coordZeroHyperplane n i) :=
  Or.inl ⟨i, rfl⟩

theorem isTypeCHyperplane_sumZeroHyperplane (n : ℕ) (i j : Fin n) :
    IsTypeCHyperplane (sumZeroHyperplane n i j) := by
  by_cases hij : i = j
  · subst hij; exact Or.inl ⟨i, sumZeroHyperplane_self n i⟩
  · exact Or.inr (Or.inl ⟨i, j, hij, rfl⟩)

theorem isTypeCHyperplane_diffZeroHyperplane (n : ℕ) (i j : Fin n) :
    IsTypeCHyperplane (diffZeroHyperplane n i j) := by
  by_cases hij : i = j
  · subst hij; exact Or.inl ⟨i, diffZeroHyperplane_self n i⟩
  · exact Or.inr (Or.inr ⟨i, j, hij, rfl⟩)

theorem zero_mem_of_isTypeCHyperplane {n : ℕ}
    {H : AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n))} (hH : IsTypeCHyperplane H) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ H := by
  rcases hH with ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩
  · simp [mem_coordZeroHyperplane_iff]
  · simp [mem_sumZeroHyperplane_iff]
  · rw [mem_diffZeroHyperplane_iff hij]; simp

theorem isRationalHyperplane_of_isTypeCHyperplane {n : ℕ}
    {H : AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n))} (hH : IsTypeCHyperplane H) :
    IsRationalHyperplane H := by
  rcases hH with ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩
  · exact isRationalHyperplane_iff.mpr
      ⟨_, _, (isPrimitiveIntEq_iff.mp (isPrimitiveIntEq_coordZeroHyperplane n i)).1⟩
  · exact isRationalHyperplane_iff.mpr
      ⟨_, _, (isPrimitiveIntEq_iff.mp (isPrimitiveIntEq_sumZeroHyperplane hij)).1⟩
  · exact isRationalHyperplane_iff.mpr
      ⟨_, _, (isPrimitiveIntEq_iff.mp (isPrimitiveIntEq_diffZeroHyperplane hij)).1⟩

theorem isRationalHyperplane_coordHalfHyperplane (n : ℕ) (b : Bool) (i : Fin n) :
    IsRationalHyperplane (coordHalfHyperplane n b i) :=
  isRationalHyperplane_iff.mpr
    ⟨_, _, (isPrimitiveIntEq_iff.mp (isPrimitiveIntEq_coordHalfHyperplane n b i)).1⟩

/-- Predicate that every hyperplane in `A` is a Type C hyperplane. -/
def IsTypeCArrangement {n : ℕ}
    (A : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))) : Prop :=
  ∀ H ∈ A, IsTypeCHyperplane H

lemma isTypeCArrangement_def {n : ℕ}
    (A : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))) :
    IsTypeCArrangement A ↔ ∀ H ∈ A, IsTypeCHyperplane H := by
  rfl

@[simp, grind =] theorem isTypeCArrangement_iff {n : ℕ}
    {A : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))} :
    IsTypeCArrangement A ↔ ∀ H ∈ A, IsTypeCHyperplane H := by
  rfl

theorem isTypeCArrangement_empty (n : ℕ) :
    IsTypeCArrangement (∅ : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))) :=
  fun _ h ↦ (Finset.notMem_empty _ h).elim

theorem isTypeCArrangement_singleton {n : ℕ}
    {H : AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n))} :
    IsTypeCArrangement ({H} : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))) ↔
      IsTypeCHyperplane H := by
  simp [isTypeCArrangement_def]

theorem isTypeCArrangement_insert {n : ℕ}
    [DecidableEq (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))]
    {H : AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n))}
    {A : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))} :
    IsTypeCArrangement (insert H A) ↔ IsTypeCHyperplane H ∧ IsTypeCArrangement A := by
  simp [isTypeCArrangement_def]

theorem IsTypeCArrangement.mono {n : ℕ}
    {A B : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))} (hAB : A ⊆ B)
    (hB : IsTypeCArrangement B) : IsTypeCArrangement A :=
  fun H hH ↦ hB H (hAB hH)

theorem IsTypeCArrangement.erase {n : ℕ}
    [DecidableEq (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))]
    {A : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))}
    (hA : IsTypeCArrangement A) (H : AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n))) :
    IsTypeCArrangement (A.erase H) :=
  hA.mono (Finset.erase_subset H A)

theorem zero_mem_of_isTypeCArrangement {n : ℕ}
    {A : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))} (hA : IsTypeCArrangement A) :
    ∀ H ∈ A, (0 : EuclideanSpace ℝ (Fin n)) ∈ H :=
  fun H hH ↦ zero_mem_of_isTypeCHyperplane (hA H hH)

theorem isRationalArrangement_of_isTypeCArrangement {n : ℕ}
    {A : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))} (hA : IsTypeCArrangement A) :
    IsRationalArrangement A :=
  isRationalArrangement_iff.mpr fun H hH ↦ isRationalHyperplane_of_isTypeCHyperplane (hA H hH)

/-- Boxed extension of an arrangement `A` in `ℝⁿ` obtained by adjoining the bounding hyperplanes
`{x_i = ±1/2}` for all `i : Fin n`. -/
noncomputable def boxedTypeCArrangement (n : ℕ)
    (A : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))) :
    Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n))) := by
  classical
  exact A ∪ Finset.univ.image (fun p : Bool × Fin n ↦ coordHalfHyperplane n p.1 p.2)

lemma boxedTypeCArrangement_def (n : ℕ)
    (A : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n))))
    [DecidableEq (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))] :
    boxedTypeCArrangement n A =
      A ∪ Finset.univ.image (fun p : Bool × Fin n ↦ coordHalfHyperplane n p.1 p.2) := by
  classical
  ext H
  simp [boxedTypeCArrangement]

@[simp, grind =] theorem mem_boxedTypeCArrangement_iff {n : ℕ}
    {A : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))}
    {H : AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n))} :
    H ∈ boxedTypeCArrangement n A ↔
      H ∈ A ∨ ∃ (b : Bool) (i : Fin n), H = coordHalfHyperplane n b i := by
  classical
  simp only [boxedTypeCArrangement, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
    true_and, Prod.exists]
  exact or_congr_right ⟨fun ⟨b, i, hEq⟩ ↦ ⟨b, i, hEq.symm⟩, fun ⟨b, i, hEq⟩ ↦ ⟨b, i, hEq.symm⟩⟩

theorem isRationalArrangement_boxedTypeCArrangement {n : ℕ}
    {A : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))} (hA : IsTypeCArrangement A) :
    IsRationalArrangement (boxedTypeCArrangement n A) := by
  rw [isRationalArrangement_iff]
  intro H hH
  rcases mem_boxedTypeCArrangement_iff.mp hH with hHA | ⟨b, i, rfl⟩
  · exact isRationalHyperplane_of_isTypeCHyperplane (hA H hHA)
  · exact isRationalHyperplane_coordHalfHyperplane n b i

end TypeCHyperplanes

/-! ### 3. Signed parity components and exact odd-modulus point counting -/

section OddModulusCounting

/-- Whenever `q : ℕ` is odd, `2` is a unit in `ZMod q`. -/
theorem isUnit_two_zmod_of_odd {q : ℕ} (hq : Odd q) : IsUnit (2 : ZMod q) := by
  have hcop : Nat.Coprime 2 q := Nat.coprime_two_left.mpr hq
  exact (ZMod.isUnit_iff_coprime 2 q).mpr hcop

private def flipSign {n : ℕ} (p : Fin n × Bool) : Fin n × Bool := (p.1, !p.2)

private def signedVal {R : Type*} [Ring R] {n : ℕ} (x : Fin n → R) (p : Fin n × Bool) : R :=
  if p.2 then -x p.1 else x p.1

private lemma signedVal_flipSign {R : Type*} [Ring R] {n : ℕ} (x : Fin n → R)
    (p : Fin n × Bool) : signedVal x (flipSign p) = -signedVal x p := by
  rcases p with ⟨i, b⟩
  cases b <;> simp [signedVal, flipSign]

private def typeCRel {n : ℕ} (S : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n))))
    (p q : Fin n × Bool) : Prop :=
  (p.1 = q.1 ∧ p.2 ≠ q.2 ∧ coordZeroHyperplane n p.1 ∈ S) ∨
  (p.1 ≠ q.1 ∧ p.2 = q.2 ∧ diffZeroHyperplane n p.1 q.1 ∈ S) ∨
  (p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ sumZeroHyperplane n p.1 q.1 ∈ S)

private lemma typeCRel_flipSign {n : ℕ}
    {S : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))} {p q : Fin n × Bool}
    (h : typeCRel S p q) : typeCRel S (flipSign p) (flipSign q) := by
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl ⟨h1, by simpa [flipSign] using h2, h3⟩
  · exact Or.inr (Or.inl ⟨h1, by simpa [flipSign] using h2, h3⟩)
  · exact Or.inr (Or.inr ⟨h1, by simpa [flipSign] using h2, h3⟩)

private lemma eqvGen_typeCRel_flipSign {n : ℕ}
    {S : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))} {p q : Fin n × Bool}
    (h : Relation.EqvGen (typeCRel S) p q) :
    Relation.EqvGen (typeCRel S) (flipSign p) (flipSign q) := by
  induction h with
  | rel _ _ hrel => exact Relation.EqvGen.rel _ _ (typeCRel_flipSign hrel)
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

private abbrev SignedComp {n : ℕ} (S : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))) :
    Type :=
  Quotient (Relation.EqvGen.setoid (typeCRel S))

private noncomputable instance instFintypeSignedComp {n : ℕ}
    (S : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))) : Fintype (SignedComp S) := by
  classical
  exact Quotient.fintype (Relation.EqvGen.setoid (typeCRel S))

private def flipComp {n : ℕ} {S : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))} :
    SignedComp S → SignedComp S :=
  Quotient.lift (fun p ↦ ⟦flipSign p⟧) fun _ _ h ↦ Quotient.sound (eqvGen_typeCRel_flipSign h)

private lemma flipComp_flipComp {n : ℕ}
    {S : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))} (c : SignedComp S) :
    flipComp (flipComp c) = c := by
  refine Quotient.inductionOn c fun p ↦ ?_
  change ⟦flipSign (flipSign p)⟧ = ⟦p⟧
  simp [flipSign]

private def pairCode {n : ℕ} (p : Fin n × Bool) : ℕ :=
  2 * p.1.1 + if p.2 then 1 else 0

private lemma pairCode_injective {n : ℕ} : Function.Injective (pairCode (n := n)) := by
  intro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ h
  simp only [pairCode] at h
  cases b₁ <;> cases b₂ <;> simp at h
  · exact Prod.ext (Fin.ext (by omega)) rfl
  · omega
  · omega
  · exact Prod.ext (Fin.ext (by omega)) rfl

private noncomputable def pairCodeSet {n : ℕ}
    {S : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))} (c : SignedComp S) :
    Finset ℕ := by
  classical
  exact (Finset.univ.filter fun p : Fin n × Bool ↦ (⟦p⟧ : SignedComp S) = c).image pairCode

private lemma pairCodeSet_nonempty {n : ℕ}
    {S : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))} (c : SignedComp S) :
    (pairCodeSet c).Nonempty := by
  classical
  obtain ⟨p, hp⟩ := Quotient.exists_rep c
  exact ⟨pairCode p, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩)⟩

private noncomputable def minPairCode {n : ℕ}
    {S : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))} (c : SignedComp S) : ℕ :=
  (pairCodeSet c).min' (pairCodeSet_nonempty c)

private lemma minPairCode_injective {n : ℕ}
    {S : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))} :
    Function.Injective (minPairCode (S := S)) := by
  classical
  intro c₁ c₂ hEq
  have hmem₁ : minPairCode c₁ ∈ pairCodeSet c₁ := Finset.min'_mem _ (pairCodeSet_nonempty c₁)
  have hmem₂ : minPairCode c₂ ∈ pairCodeSet c₂ := Finset.min'_mem _ (pairCodeSet_nonempty c₂)
  rw [← hEq] at hmem₂
  simp only [pairCodeSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and] at hmem₁ hmem₂
  obtain ⟨p₁, hp₁, hcode₁⟩ := hmem₁
  obtain ⟨p₂, hp₂, hcode₂⟩ := hmem₂
  have hp : p₁ = p₂ := pairCode_injective (hcode₁.trans hcode₂.symm)
  exact hp₁.symm.trans (hp ▸ hp₂)

private def FreeComp {n : ℕ} (S : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))) :
    Type :=
  {c : SignedComp S // minPairCode c < minPairCode (flipComp c)}

private noncomputable instance instFintypeFreeComp {n : ℕ}
    (S : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))) : Fintype (FreeComp S) := by
  classical
  exact Subtype.fintype _

private noncomputable def expandComp {R : Type*} [Ring R] {n : ℕ}
    {S : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))}
    (y : FreeComp S → R) (c : SignedComp S) : R := by
  classical
  exact if h₁ : minPairCode c < minPairCode (flipComp c) then y ⟨c, h₁⟩
  else if h₂ : minPairCode (flipComp c) < minPairCode c then
    -y ⟨flipComp c, (flipComp_flipComp c).symm ▸ h₂⟩
  else 0

private lemma expandComp_of_lt {R : Type*} [Ring R] {n : ℕ}
    {S : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))}
    (y : FreeComp S → R) {c : SignedComp S}
    (h : minPairCode c < minPairCode (flipComp c)) :
    expandComp y c = y ⟨c, h⟩ := by
  rw [expandComp, dite_eq_left_of_eq_true (eq_true h)]

private lemma expandComp_of_flip_lt {R : Type*} [Ring R] {n : ℕ}
    {S : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))}
    (y : FreeComp S → R) {c : SignedComp S}
    (h : minPairCode (flipComp c) < minPairCode c) :
    expandComp y c = -y ⟨flipComp c, (flipComp_flipComp c).symm ▸ h⟩ := by
  have hnot : ¬ minPairCode c < minPairCode (flipComp c) := by omega
  rw [expandComp, dite_eq_right_of_eq_false (eq_false hnot), dite_eq_left_of_eq_true (eq_true h)]

private lemma expandComp_of_eq {R : Type*} [Ring R] {n : ℕ}
    {S : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))}
    (y : FreeComp S → R) {c : SignedComp S}
    (h : minPairCode c = minPairCode (flipComp c)) :
    expandComp y c = 0 := by
  have hnot₁ : ¬ minPairCode c < minPairCode (flipComp c) := by omega
  have hnot₂ : ¬ minPairCode (flipComp c) < minPairCode c := by omega
  rw [expandComp, dite_eq_right_of_eq_false (eq_false hnot₁),
    dite_eq_right_of_eq_false (eq_false hnot₂)]

private lemma expandComp_flipComp {R : Type*} [Ring R] {n : ℕ}
    {S : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))}
    (y : FreeComp S → R) (c : SignedComp S) :
    expandComp y (flipComp c) = -expandComp y c := by
  rcases lt_trichotomy (minPairCode c) (minPairCode (flipComp c)) with h₁ | heq | h₂
  · have h₁' : minPairCode (flipComp (flipComp c)) < minPairCode (flipComp c) := by
      rwa [flipComp_flipComp]
    rw [expandComp_of_lt y h₁, expandComp_of_flip_lt y h₁']
    exact congrArg (fun z ↦ -y z) (Subtype.ext (flipComp_flipComp c))
  · have heq' : minPairCode (flipComp c) = minPairCode (flipComp (flipComp c)) := by
      rw [flipComp_flipComp, heq]
    rw [expandComp_of_eq y heq, expandComp_of_eq y heq', neg_zero]
  · have h₂' : minPairCode (flipComp c) < minPairCode (flipComp (flipComp c)) := by
      rwa [flipComp_flipComp]
    rw [expandComp_of_flip_lt y h₂, expandComp_of_lt y h₂', neg_neg]

private lemma expandComp_add {R : Type*} [Ring R] {n : ℕ}
    {S : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))}
    (y₁ y₂ : FreeComp S → R) (c : SignedComp S) :
    expandComp (y₁ + y₂) c = expandComp y₁ c + expandComp y₂ c := by
  rcases lt_trichotomy (minPairCode c) (minPairCode (flipComp c)) with h₁ | heq | h₂
  · rw [expandComp_of_lt _ h₁, expandComp_of_lt _ h₁, expandComp_of_lt _ h₁]; rfl
  · rw [expandComp_of_eq _ heq, expandComp_of_eq _ heq, expandComp_of_eq _ heq, add_zero]
  · rw [expandComp_of_flip_lt _ h₂, expandComp_of_flip_lt _ h₂, expandComp_of_flip_lt _ h₂]
    change -(y₁ _ + y₂ _) = -y₁ _ + -y₂ _
    abel

private lemma expandComp_smul {R : Type*} [CommRing R] {n : ℕ}
    {S : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))}
    (r : R) (y : FreeComp S → R) (c : SignedComp S) :
    expandComp (r • y) c = r * expandComp y c := by
  rcases lt_trichotomy (minPairCode c) (minPairCode (flipComp c)) with h₁ | heq | h₂
  · rw [expandComp_of_lt _ h₁, expandComp_of_lt _ h₁]; rfl
  · rw [expandComp_of_eq _ heq, expandComp_of_eq _ heq, mul_zero]
  · rw [expandComp_of_flip_lt _ h₂, expandComp_of_flip_lt _ h₂]
    change -(r * y _) = r * -y _
    ring

private noncomputable def expandVec {R : Type*} [Ring R] {n : ℕ}
    {S : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))}
    (y : FreeComp S → R) (i : Fin n) : R :=
  expandComp y (⟦((i, false) : Fin n × Bool)⟧ : SignedComp S)

private lemma expandVec_def {R : Type*} [Ring R] {n : ℕ}
    {S : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))}
    (y : FreeComp S → R) (i : Fin n) :
    expandVec y i = expandComp y (⟦((i, false) : Fin n × Bool)⟧ : SignedComp S) :=
  rfl

private lemma flipComp_mk {n : ℕ} {S : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))}
    (p : Fin n × Bool) :
    flipComp (⟦p⟧ : SignedComp S) = (⟦flipSign p⟧ : SignedComp S) :=
  rfl

private lemma signedVal_expandVec {R : Type*} [Ring R] {n : ℕ}
    {S : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))}
    (y : FreeComp S → R) (p : Fin n × Bool) :
    signedVal (expandVec y) p = expandComp y (⟦p⟧ : SignedComp S) := by
  rcases p with ⟨i, b⟩
  cases b
  · have hsv : signedVal (expandVec y) (i, false) = expandVec y i := rfl
    rw [hsv, expandVec_def]
  · have hsv : signedVal (expandVec y) (i, true) = -expandVec y i := rfl
    have hflip : flipComp (⟦((i, false) : Fin n × Bool)⟧ : SignedComp S) =
        (⟦((i, true) : Fin n × Bool)⟧ : SignedComp S) := rfl
    rw [hsv, expandVec_def, ← expandComp_flipComp, hflip]

private lemma expandVec_mem_equations {R : Type*} [Ring R] {n : ℕ}
    {S : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))} (y : FreeComp S → R) :
    (∀ i, coordZeroHyperplane n i ∈ S → expandVec y i = 0) ∧
    (∀ i j, i ≠ j → diffZeroHyperplane n i j ∈ S → expandVec y i - expandVec y j = 0) ∧
    (∀ i j, i ≠ j → sumZeroHyperplane n i j ∈ S → expandVec y i + expandVec y j = 0) := by
  refine ⟨fun i hi ↦ ?_, fun i j hij hmem ↦ ?_, fun i j hij hmem ↦ ?_⟩
  · have hq : (⟦((i, false) : Fin n × Bool)⟧ : SignedComp S) =
        flipComp (⟦((i, false) : Fin n × Bool)⟧ : SignedComp S) :=
      Quotient.sound (Relation.EqvGen.rel _ _ (Or.inl ⟨rfl, Bool.false_ne_true, hi⟩))
    have hc : minPairCode (⟦((i, false) : Fin n × Bool)⟧ : SignedComp S) =
        minPairCode (flipComp (⟦((i, false) : Fin n × Bool)⟧ : SignedComp S)) :=
      congrArg minPairCode hq
    exact expandComp_of_eq y hc
  · have hq : (⟦((i, false) : Fin n × Bool)⟧ : SignedComp S) =
        (⟦((j, false) : Fin n × Bool)⟧ : SignedComp S) :=
      Quotient.sound (Relation.EqvGen.rel _ _ (Or.inr (Or.inl ⟨hij, rfl, hmem⟩)))
    rw [expandVec_def, expandVec_def, hq, sub_self]
  · have hq : (⟦((i, false) : Fin n × Bool)⟧ : SignedComp S) =
        flipComp (⟦((j, false) : Fin n × Bool)⟧ : SignedComp S) :=
      Quotient.sound (Relation.EqvGen.rel _ _ (Or.inr (Or.inr ⟨hij, Bool.false_ne_true, hmem⟩)))
    rw [expandVec_def, expandVec_def, hq, expandComp_flipComp, neg_add_cancel]

private lemma signedVal_eq_of_eqvGen {R : Type*} [CommRing R] {n : ℕ}
    {S : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))}
    {x : Fin n → R}
    (hcoord : ∀ i, coordZeroHyperplane n i ∈ S → x i = 0)
    (hdiff : ∀ i j, i ≠ j → diffZeroHyperplane n i j ∈ S → x i - x j = 0)
    (hsum : ∀ i j, i ≠ j → sumZeroHyperplane n i j ∈ S → x i + x j = 0)
    {p q : Fin n × Bool} (h : Relation.EqvGen (typeCRel S) p q) :
    signedVal x p = signedVal x q := by
  induction h with
  | rel a b hab =>
    rcases hab with ⟨h1, _, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · have ha : x a.1 = 0 := hcoord a.1 h3
      have hb : x b.1 = 0 := h1 ▸ ha
      cases a.2 <;> cases b.2 <;> simp [signedVal, ha, hb]
    · have hsub : x a.1 = x b.1 := sub_eq_zero.mp (hdiff a.1 b.1 h1 h3)
      cases hb1 : a.2 <;> cases hb2 : b.2 <;> simp_all [signedVal]
    · have hadd : x a.1 = -x b.1 := eq_neg_of_add_eq_zero_left (hsum a.1 b.1 h1 h3)
      cases hb1 : a.2 <;> cases hb2 : b.2 <;> simp_all [signedVal]
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

private noncomputable def compressVec {R : Type*} [CommRing R] {n : ℕ}
    {S : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))}
    (x : Fin n → R)
    (hcoord : ∀ i, coordZeroHyperplane n i ∈ S → x i = 0)
    (hdiff : ∀ i j, i ≠ j → diffZeroHyperplane n i j ∈ S → x i - x j = 0)
    (hsum : ∀ i j, i ≠ j → sumZeroHyperplane n i j ∈ S → x i + x j = 0) :
    FreeComp S → R :=
  fun c ↦ Quotient.lift (signedVal x)
    (fun _ _ h ↦ signedVal_eq_of_eqvGen hcoord hdiff hsum h) c.1

private lemma compressVec_expandVec {R : Type*} [CommRing R] {n : ℕ}
    {S : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))}
    (y : FreeComp S → R) :
    compressVec (expandVec y) (expandVec_mem_equations y).1
      (expandVec_mem_equations y).2.1 (expandVec_mem_equations y).2.2 = y := by
  ext ⟨c, hc⟩
  obtain ⟨p, rfl⟩ := Quotient.exists_rep c
  change signedVal (expandVec y) p = y ⟨(⟦p⟧ : SignedComp S), hc⟩
  rw [signedVal_expandVec]
  exact expandComp_of_lt y hc

private lemma expandVec_compressVec {R : Type*} [CommRing R] (hu2 : IsUnit (2 : R)) {n : ℕ}
    {S : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))}
    (x : Fin n → R)
    (hcoord : ∀ i, coordZeroHyperplane n i ∈ S → x i = 0)
    (hdiff : ∀ i j, i ≠ j → diffZeroHyperplane n i j ∈ S → x i - x j = 0)
    (hsum : ∀ i j, i ≠ j → sumZeroHyperplane n i j ∈ S → x i + x j = 0) :
    expandVec (compressVec x hcoord hdiff hsum) = x := by
  ext i
  let f : SignedComp S → R := Quotient.lift (signedVal x)
    (fun _ _ h ↦ signedVal_eq_of_eqvGen hcoord hdiff hsum h)
  have hf_flip : ∀ c : SignedComp S, f (flipComp c) = -f c := fun c ↦ by
    refine Quotient.inductionOn c fun p ↦ ?_
    exact signedVal_flipSign x p
  have hcf : ∀ (c : SignedComp S) (hc : minPairCode c < minPairCode (flipComp c)),
      compressVec x hcoord hdiff hsum ⟨c, hc⟩ = f c := fun _ _ ↦ rfl
  rw [expandVec_def]
  rcases lt_trichotomy (minPairCode (⟦((i, false) : Fin n × Bool)⟧ : SignedComp S))
      (minPairCode (flipComp (⟦((i, false) : Fin n × Bool)⟧ : SignedComp S))) with
      h₁ | hcode | h₂
  · rw [expandComp_of_lt _ h₁, hcf]; rfl
  · have hq : (⟦((i, false) : Fin n × Bool)⟧ : SignedComp S) =
        flipComp (⟦((i, false) : Fin n × Bool)⟧ : SignedComp S) :=
      minPairCode_injective hcode
    have hneg : f (⟦((i, false) : Fin n × Bool)⟧ : SignedComp S) =
        -f (⟦((i, false) : Fin n × Bool)⟧ : SignedComp S) := by
      calc f (⟦((i, false) : Fin n × Bool)⟧ : SignedComp S)
          = f (flipComp (⟦((i, false) : Fin n × Bool)⟧ : SignedComp S)) := congrArg f hq
        _ = -f (⟦((i, false) : Fin n × Bool)⟧ : SignedComp S) := hf_flip _
    have h2 : (2 : R) * x i = 0 := by
      have hxx : x i = -x i := hneg
      calc (2 : R) * x i = x i + x i := two_mul (x i)
        _ = x i + (-x i) := by rw [← hxx]
        _ = 0 := add_neg_cancel (x i)
    rw [expandComp_of_eq _ hcode]
    exact (hu2.mul_right_eq_zero.mp h2).symm
  · rw [expandComp_of_flip_lt _ h₂, hcf, hf_flip, neg_neg]; rfl

private lemma mem_iInf_direction_iff_real {n : ℕ}
    {S A : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))}
    (hSA : S ⊆ A) (hA : IsTypeCArrangement A) (v : EuclideanSpace ℝ (Fin n)) :
    v ∈ (⨅ H ∈ S, H.direction) ↔
      (∀ i, coordZeroHyperplane n i ∈ S → v i = 0) ∧
      (∀ i j, i ≠ j → diffZeroHyperplane n i j ∈ S → v i - v j = 0) ∧
      (∀ i j, i ≠ j → sumZeroHyperplane n i j ∈ S → v i + v j = 0) := by
  have hmem_dir : ∀ H ∈ S, v ∈ H.direction ↔ v ∈ H := fun H hHS ↦ by
    have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ H := zero_mem_of_isTypeCHyperplane (hA H (hSA hHS))
    change v ∈ H.toAffineSubspace.direction ↔ v ∈ H.toAffineSubspace
    rw [← H.toAffineSubspace.vadd_mem_iff_mem_direction v h0, vadd_eq_add, add_zero]
  rw [Submodule.mem_iInf]
  simp only [Submodule.mem_iInf]
  constructor
  · intro hv
    refine ⟨fun i hi ↦ ?_, fun i j hij hmem ↦ ?_, fun i j hij hmem ↦ ?_⟩
    · exact (mem_coordZeroHyperplane_iff.mp ((hmem_dir _ hi).mp (hv _ hi)))
    · exact (mem_diffZeroHyperplane_iff hij).mp ((hmem_dir _ hmem).mp (hv _ hmem))
    · exact mem_sumZeroHyperplane_iff.mp ((hmem_dir _ hmem).mp (hv _ hmem))
  · rintro ⟨hc, hd, hs⟩ H hHS
    rw [hmem_dir H hHS]
    rcases hA H (hSA hHS) with ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩
    · exact mem_coordZeroHyperplane_iff.mpr (hc i hHS)
    · exact mem_sumZeroHyperplane_iff.mpr (hs i j hij hHS)
    · exact (mem_diffZeroHyperplane_iff hij).mpr (hd i j hij hHS)

private noncomputable def iInfDirectionLinearEquivFreeComp {n : ℕ}
    {S A : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))}
    (hSA : S ⊆ A) (hA : IsTypeCArrangement A) :
    (FreeComp S → ℝ) ≃ₗ[ℝ] ↥(⨅ H ∈ S, H.direction) where
  toFun y := ⟨WithLp.toLp 2 (expandVec y), (mem_iInf_direction_iff_real hSA hA _).mpr
    (expandVec_mem_equations y)⟩
  invFun v := compressVec (fun i ↦ v.1 i)
    ((mem_iInf_direction_iff_real hSA hA v.1).mp v.2).1
    ((mem_iInf_direction_iff_real hSA hA v.1).mp v.2).2.1
    ((mem_iInf_direction_iff_real hSA hA v.1).mp v.2).2.2
  map_add' y₁ y₂ := Subtype.ext <| PiLp.ext fun _ ↦ expandComp_add y₁ y₂ _
  map_smul' r y := Subtype.ext <| PiLp.ext fun _ ↦ expandComp_smul r y _
  left_inv y := compressVec_expandVec y
  right_inv v := Subtype.ext <| PiLp.ext fun i ↦ congrFun
    (expandVec_compressVec (isUnit_iff_ne_zero.mpr two_ne_zero) (fun j ↦ v.1 j)
      ((mem_iInf_direction_iff_real hSA hA v.1).mp v.2).1
      ((mem_iInf_direction_iff_real hSA hA v.1).mp v.2).2.1
      ((mem_iInf_direction_iff_real hSA hA v.1).mp v.2).2.2) i

private lemma mem_modHyperplane_all_iff_typeC {F : Type*} [CommRing F] {n : ℕ}
    {S A : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))}
    (hSA : S ⊆ A) (hA : IsTypeCArrangement A) (x : Fin n → F) :
    (∀ H ∈ S, x ∈ modHyperplane F H) ↔
      (∀ i, coordZeroHyperplane n i ∈ S → x i = 0) ∧
      (∀ i j, i ≠ j → diffZeroHyperplane n i j ∈ S → x i - x j = 0) ∧
      (∀ i j, i ≠ j → sumZeroHyperplane n i j ∈ S → x i + x j = 0) := by
  constructor
  · intro hx
    refine ⟨fun i hi ↦ ?_, fun i j hij hmem ↦ ?_, fun i j hij hmem ↦ ?_⟩
    · exact mem_modHyperplane_coordZeroHyperplane_iff F |>.mp (hx _ hi)
    · exact (mem_modHyperplane_diffZeroHyperplane_iff F hij).mp (hx _ hmem)
    · exact (mem_modHyperplane_sumZeroHyperplane_iff F hij).mp (hx _ hmem)
  · rintro ⟨hc, hd, hs⟩ H hHS
    rcases hA H (hSA hHS) with ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩
    · exact (mem_modHyperplane_coordZeroHyperplane_iff F).mpr (hc i hHS)
    · exact (mem_modHyperplane_sumZeroHyperplane_iff F hij).mpr (hs i j hij hHS)
    · exact (mem_modHyperplane_diffZeroHyperplane_iff F hij).mpr (hd i j hij hHS)

private noncomputable def modZeroSetEquivFreeComp {n : ℕ}
    {S A : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))}
    (hSA : S ⊆ A) (hA : IsTypeCArrangement A) {q : ℕ} (hq : Odd q) :
    (FreeComp S → ZMod q) ≃ {x : Fin n → ZMod q // ∀ H ∈ S, x ∈ modHyperplane (ZMod q) H} where
  toFun y := ⟨expandVec y, (mem_modHyperplane_all_iff_typeC hSA hA _).mpr
    (expandVec_mem_equations y)⟩
  invFun x := compressVec x.1
    ((mem_modHyperplane_all_iff_typeC hSA hA x.1).mp x.2).1
    ((mem_modHyperplane_all_iff_typeC hSA hA x.1).mp x.2).2.1
    ((mem_modHyperplane_all_iff_typeC hSA hA x.1).mp x.2).2.2
  left_inv y := compressVec_expandVec y
  right_inv x := Subtype.ext <| expandVec_compressVec (isUnit_two_zmod_of_odd hq) x.1
    ((mem_modHyperplane_all_iff_typeC hSA hA x.1).mp x.2).1
    ((mem_modHyperplane_all_iff_typeC hSA hA x.1).mp x.2).2.1
    ((mem_modHyperplane_all_iff_typeC hSA hA x.1).mp x.2).2.2

private lemma natCard_modZeroSet_eq_pow_finrank {n : ℕ}
    {S A : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))}
    (hSA : S ⊆ A) (hA : IsTypeCArrangement A) {q : ℕ} (hq : Odd q) :
    Nat.card {x : Fin n → ZMod q // ∀ H ∈ S, x ∈ modHyperplane (ZMod q) H} =
      q ^ finrank ℝ ↥(⨅ H ∈ S, H.direction) := by
  classical
  let _ : NeZero q := ⟨hq.pos.ne'⟩
  have hdim : finrank ℝ ↥(⨅ H ∈ S, H.direction) = Fintype.card (FreeComp S) := by
    rw [← (iInfDirectionLinearEquivFreeComp hSA hA).finrank_eq,
      Module.finrank_fintype_fun_eq_card]
  rw [hdim, ← Nat.card_congr (modZeroSetEquivFreeComp hSA hA hq), Nat.card_eq_fintype_card,
    Fintype.card_fun, ZMod.card]

/-- **Odd-modulus Type C point-counting theorem**: for every Type C arrangement `A` in `ℝⁿ` and
every odd `q : ℕ` (`q ≥ 1`), evaluating `charPolySet A` at `q` counts the mod-`q` arrangement
complement `modComplement (ZMod q) A`. -/
theorem charPolySet_eval_odd_eq_natCard_modComplement {n : ℕ}
    {A : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))}
    (hA : IsTypeCArrangement A) {q : ℕ} (hq : Odd q) :
    (charPolySet A).eval (q : ℤ) = (Nat.card ↥(modComplement (ZMod q) A) : ℤ) := by
  classical
  let _ : NeZero q := ⟨hq.pos.ne'⟩
  rw [charPolySet_eq_sum_powerset_of_zero_mem (zero_mem_of_isTypeCArrangement hA),
    ← Polynomial.coe_evalRingHom, map_sum]
  simp_rw [Polynomial.coe_evalRingHom]
  have hterm : ∀ S ∈ A.powerset,
      ((-1 : Polynomial ℤ) ^ S.card * Polynomial.X ^ finrank ℝ ↥(⨅ H ∈ S, H.direction)).eval
          (q : ℤ) =
        ∑ x : Fin n → ZMod q,
          if ∀ H ∈ S, x ∈ modHyperplane (ZMod q) H then (-1 : ℤ) ^ S.card else 0 := by
    intro S hS
    rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_one,
      Polynomial.eval_pow, Polynomial.eval_X, ← Nat.cast_pow,
      ← natCard_modZeroSet_eq_pow_finrank (Finset.mem_powerset.mp hS) hA hq,
      Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Finset.mul_sum, mul_ite, mul_one,
      mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  have hinner : ∀ x : Fin n → ZMod q,
      (∑ S ∈ A.powerset,
        if ∀ H ∈ S, x ∈ modHyperplane (ZMod q) H then (-1 : ℤ) ^ S.card else 0) =
        if x ∈ modComplement (ZMod q) A then (1 : ℤ) else 0 := by
    intro x
    let Ax : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n))) :=
      A.filter fun H ↦ x ∈ modHyperplane (ZMod q) H
    have hfilt : A.powerset.filter (fun S ↦ ∀ H ∈ S, x ∈ modHyperplane (ZMod q) H) =
        Ax.powerset := by
      ext S
      simp [Ax, Finset.subset_iff, forall_and]
    rw [← Finset.sum_filter, hfilt, sum_powerset_neg_one_pow]
    have hAx : Ax = ∅ ↔ x ∈ modComplement (ZMod q) A := by
      simp [Ax, Finset.filter_eq_empty_iff, mem_modComplement_iff]
    simp [hAx]
  rw [Finset.sum_congr rfl fun x _ ↦ hinner x, natCard_modComplement_eq_card_filter,
    Finset.card_filter, Nat.cast_sum]
  simp

end OddModulusCounting

/-! ### 4. Boxed shift theorem (`t ↦ t - 2`) -/

section BoxedShift

private def symmRep (q : ℕ) (m : ZMod (q - 2)) : ℤ :=
  if m.val ≤ (q - 3) / 2 then (m.val : ℤ) else (m.val : ℤ) - (q - 2 : ℕ)

private lemma symmRep_bounds {q : ℕ} (hq : Odd q) (hq3 : 3 ≤ q) (m : ZMod (q - 2)) :
    -(((q - 3) / 2 : ℕ) : ℤ) ≤ symmRep q m ∧ symmRep q m ≤ ((q - 3) / 2 : ℕ) := by
  let _ : NeZero (q - 2) := ⟨by omega⟩
  have hm_lt : m.val < q - 2 := ZMod.val_lt m
  have ⟨k, hk⟩ := hq
  have hk1 : 1 ≤ k := by omega
  have hhalf : (q - 3) / 2 = k - 1 := by omega
  dsimp only [symmRep]
  split_ifs with h <;> omega

private lemma intCast_symmRep_subTwo {q : ℕ} (hq3 : 3 ≤ q) (m : ZMod (q - 2)) :
    (symmRep q m : ZMod (q - 2)) = m := by
  have hqm : 0 < q - 2 := by omega
  let _ : NeZero (q - 2) := ⟨hqm.ne'⟩
  dsimp only [symmRep]
  split_ifs
  · simp
  · simp

private lemma symmRep_intCast_subTwo {q : ℕ} (hq : Odd q) (hq3 : 3 ≤ q) {r : ℤ}
    (hr1 : -(((q - 3) / 2 : ℕ) : ℤ) ≤ r) (hr2 : r ≤ ((q - 3) / 2 : ℕ)) :
    symmRep q (r : ZMod (q - 2)) = r := by
  have hqm : 0 < q - 2 := by omega
  let _ : NeZero (q - 2) := ⟨hqm.ne'⟩
  have ⟨k, hk⟩ := hq
  have hk1 : 1 ≤ k := by omega
  have hhalf : (q - 3) / 2 = k - 1 := by omega
  have hq2 : (q - 2 : ℕ) = 2 * k - 1 := by omega
  by_cases hr0 : 0 ≤ r
  · have hnat : ((r : ZMod (q - 2)).val : ℤ) = r := by
      have hlift : r = (r.toNat : ℤ) := (Int.toNat_of_nonneg hr0).symm
      rw [hlift, Int.cast_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    dsimp only [symmRep]
    split_ifs <;> omega
  · have hpos : 0 ≤ r + (q - 2 : ℕ) := by omega
    have hlt : (r + (q - 2 : ℕ)).toNat < q - 2 := by omega
    have hval : ((r : ZMod (q - 2)).val : ℤ) = r + (q - 2 : ℕ) := by
      have heq : (r : ZMod (q - 2)) = (((r + (q - 2 : ℕ)).toNat : ℕ) : ZMod (q - 2)) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg hpos, Int.cast_add, Int.cast_natCast,
          ZMod.natCast_self, add_zero]
      rw [heq, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Int.toNat_of_nonneg hpos]
    dsimp only [symmRep]
    split_ifs <;> omega

private lemma box_cond_of_symmRep {q : ℕ} (hq : Odd q) (hq3 : 3 ≤ q) (m : ZMod (q - 2)) :
    (2 : ZMod q) * (symmRep q m : ZMod q) ≠ 1 ∧ (2 : ZMod q) * (symmRep q m : ZMod q) ≠ -1 := by
  have ⟨k, hk⟩ := hq
  have hk1 : 1 ≤ k := by omega
  obtain ⟨hlo, hhi⟩ := symmRep_bounds hq hq3 m
  have hhalf : (q - 3) / 2 = k - 1 := by omega
  have hqZ : (q : ℤ) = 2 * k + 1 := by omega
  have hlo' : -((k : ℤ) - 1) ≤ symmRep q m := by omega
  have hhi' : symmRep q m ≤ (k : ℤ) - 1 := by omega
  have hq_pos : 0 < q := by omega
  constructor <;> intro heq
  · have hdvd : (q : ℤ) ∣ (2 * symmRep q m - 1) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      exact sub_eq_zero.mpr heq
    have hzero : 2 * symmRep q m - 1 = 0 := by
      rcases hdvd with ⟨t, ht⟩
      have ht0 : t = 0 := by nlinarith
      rw [ht0, mul_zero] at ht
      exact ht
    omega
  · have hdvd : (q : ℤ) ∣ (2 * symmRep q m + 1) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      exact eq_neg_iff_add_eq_zero.mp heq
    have hzero : 2 * symmRep q m + 1 = 0 := by
      rcases hdvd with ⟨t, ht⟩
      have ht0 : t = 0 := by nlinarith
      rw [ht0, mul_zero] at ht
      exact ht
    omega

private def zmodSubTwoEquivBoxed {q : ℕ} (hq : Odd q) (hq3 : 3 ≤ q) :
    ZMod (q - 2) ≃ {a : ZMod q // (2 : ZMod q) * a ≠ 1 ∧ (2 : ZMod q) * a ≠ -1} where
  toFun m := ⟨(symmRep q m : ZMod q), box_cond_of_symmRep hq hq3 m⟩
  invFun a :=
    ((if a.1.val ≤ (q - 3) / 2 then (a.1.val : ℤ) else (a.1.val : ℤ) - (q : ℕ) : ℤ) :
      ZMod (q - 2))
  left_inv m := by
    have hq_pos : 0 < q := by omega
    let _ : NeZero q := ⟨hq_pos.ne'⟩
    have ⟨k, hk⟩ := hq
    have hk1 : 1 ≤ k := by omega
    obtain ⟨hlo, hhi⟩ := symmRep_bounds hq hq3 m
    have hhalf : (q - 3) / 2 = k - 1 := by omega
    dsimp only
    by_cases hr0 : 0 ≤ symmRep q m
    · have hval : ((symmRep q m : ZMod q).val : ℤ) = symmRep q m := by
        have hlift : symmRep q m = ((symmRep q m).toNat : ℤ) := (Int.toNat_of_nonneg hr0).symm
        rw [hlift, Int.cast_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      split_ifs
      · rw [hval, intCast_symmRep_subTwo hq3]
      · omega
    · have hpos : 0 ≤ symmRep q m + (q : ℕ) := by omega
      have hlt : (symmRep q m + (q : ℕ)).toNat < q := by omega
      have hval : ((symmRep q m : ZMod q).val : ℤ) = symmRep q m + (q : ℕ) := by
        have heq : (symmRep q m : ZMod q) = (((symmRep q m + (q : ℕ)).toNat : ℕ) : ZMod q) := by
          rw [← Int.cast_natCast, Int.toNat_of_nonneg hpos, Int.cast_add, Int.cast_natCast,
            ZMod.natCast_self, add_zero]
        rw [heq, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Int.toNat_of_nonneg hpos]
      split_ifs
      · omega
      · rw [hval, add_sub_cancel_right, intCast_symmRep_subTwo hq3]
  right_inv a := by
    have hq_pos : 0 < q := by omega
    let _ : NeZero q := ⟨hq_pos.ne'⟩
    have ⟨k, hk⟩ := hq
    have hk1 : 1 ≤ k := by omega
    have hhalf : (q - 3) / 2 = k - 1 := by omega
    have ha_lt : a.1.val < q := ZMod.val_lt a.1
    have hnot1 : a.1.val ≠ k := fun h ↦ a.2.2 <| by
      have hcast : a.1 = (k : ZMod q) := by rw [← h, ZMod.natCast_zmod_val]
      have hz : ((2 * k + 1 : ℕ) : ZMod q) = 0 :=
        (ZMod.natCast_eq_zero_iff (2 * k + 1) q).mpr ⟨1, by omega⟩
      rw [hcast, eq_neg_iff_add_eq_zero]
      push_cast at hz ⊢
      exact hz
    have hnot2 : a.1.val ≠ k + 1 := fun h ↦ a.2.1 <| by
      have hcast : a.1 = ((k + 1 : ℕ) : ZMod q) := by rw [← h, ZMod.natCast_zmod_val]
      have hdvd : (q : ℤ) ∣ (2 * (k + 1 : ℤ) - 1) := ⟨1, by omega⟩
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (2 * (k + 1 : ℤ) - 1) q).mpr hdvd
      rw [hcast, ← sub_eq_zero]
      push_cast at hz ⊢
      exact hz
    let r : ℤ := if a.1.val ≤ (q - 3) / 2 then (a.1.val : ℤ) else (a.1.val : ℤ) - (q : ℕ)
    have hr_bounds : -(((q - 3) / 2 : ℕ) : ℤ) ≤ r ∧ r ≤ ((q - 3) / 2 : ℕ) := by
      dsimp [r]; split_ifs <;> omega
    refine Subtype.ext ?_
    dsimp only
    change (symmRep q (r : ZMod (q - 2)) : ZMod q) = a.1
    rw [symmRep_intCast_subTwo hq hq3 hr_bounds.1 hr_bounds.2]
    dsimp [r]
    split_ifs
    · simp
    · simp

private lemma zmodSubTwoEquivBoxed_eq_zero_iff {q : ℕ} (hq : Odd q) (hq3 : 3 ≤ q)
    (m : ZMod (q - 2)) : (zmodSubTwoEquivBoxed hq hq3 m).1 = 0 ↔ m = 0 := by
  have ⟨k, hk⟩ := hq
  have hk1 : 1 ≤ k := by omega
  obtain ⟨hlo, hhi⟩ := symmRep_bounds hq hq3 m
  have hhalf : (q - 3) / 2 = k - 1 := by omega
  have hqZ : (q : ℤ) = 2 * k + 1 := by omega
  have hlo' : -((k : ℤ) - 1) ≤ symmRep q m := by omega
  have hhi' : symmRep q m ≤ (k : ℤ) - 1 := by omega
  change (symmRep q m : ZMod q) = 0 ↔ m = 0
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨t, ht⟩
    have ht0 : t = 0 := by nlinarith
    have hm0 : symmRep q m = 0 := by rw [ht0, mul_zero] at ht; exact ht
    rw [← intCast_symmRep_subTwo hq3 m, hm0, Int.cast_zero]
  · intro hm
    subst hm
    have h0 : symmRep q 0 = 0 := by simp [symmRep]
    rw [h0]
    exact dvd_zero _

private lemma zmodSubTwoEquivBoxed_add_eq_zero_iff {q : ℕ} (hq : Odd q) (hq3 : 3 ≤ q)
    (m₁ m₂ : ZMod (q - 2)) :
    (zmodSubTwoEquivBoxed hq hq3 m₁).1 + (zmodSubTwoEquivBoxed hq hq3 m₂).1 = 0 ↔
      m₁ + m₂ = 0 := by
  have ⟨k, hk⟩ := hq
  have hk1 : 1 ≤ k := by omega
  obtain ⟨hlo₁, hhi₁⟩ := symmRep_bounds hq hq3 m₁
  obtain ⟨hlo₂, hhi₂⟩ := symmRep_bounds hq hq3 m₂
  have hhalf : (q - 3) / 2 = k - 1 := by omega
  have hqZ : (q : ℤ) = 2 * k + 1 := by omega
  have hq2Z : ((q - 2 : ℕ) : ℤ) = 2 * k - 1 := by omega
  have hlo₁' : -((k : ℤ) - 1) ≤ symmRep q m₁ := by omega
  have hhi₁' : symmRep q m₁ ≤ (k : ℤ) - 1 := by omega
  have hlo₂' : -((k : ℤ) - 1) ≤ symmRep q m₂ := by omega
  have hhi₂' : symmRep q m₂ ≤ (k : ℤ) - 1 := by omega
  change (symmRep q m₁ : ZMod q) + (symmRep q m₂ : ZMod q) = 0 ↔ m₁ + m₂ = 0
  rw [← Int.cast_add, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hr_eq : ((symmRep q m₁ + symmRep q m₂ : ℤ) : ZMod (q - 2)) = m₁ + m₂ := by
    rw [Int.cast_add, intCast_symmRep_subTwo hq3, intCast_symmRep_subTwo hq3]
  rw [← hr_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨t, ht⟩
    have ht0 : t = 0 := by nlinarith
    have hsum0 : symmRep q m₁ + symmRep q m₂ = 0 := by rw [ht0, mul_zero] at ht; exact ht
    rw [hsum0]
    exact dvd_zero _
  · rintro ⟨t, ht⟩
    have ht0 : t = 0 := by nlinarith
    have hsum0 : symmRep q m₁ + symmRep q m₂ = 0 := by rw [ht0, mul_zero] at ht; exact ht
    rw [hsum0]
    exact dvd_zero _

private lemma zmodSubTwoEquivBoxed_sub_eq_zero_iff {q : ℕ} (hq : Odd q) (hq3 : 3 ≤ q)
    (m₁ m₂ : ZMod (q - 2)) :
    (zmodSubTwoEquivBoxed hq hq3 m₁).1 - (zmodSubTwoEquivBoxed hq hq3 m₂).1 = 0 ↔
      m₁ - m₂ = 0 := by
  have ⟨k, hk⟩ := hq
  have hk1 : 1 ≤ k := by omega
  obtain ⟨hlo₁, hhi₁⟩ := symmRep_bounds hq hq3 m₁
  obtain ⟨hlo₂, hhi₂⟩ := symmRep_bounds hq hq3 m₂
  have hhalf : (q - 3) / 2 = k - 1 := by omega
  have hqZ : (q : ℤ) = 2 * k + 1 := by omega
  have hq2Z : ((q - 2 : ℕ) : ℤ) = 2 * k - 1 := by omega
  have hlo₁' : -((k : ℤ) - 1) ≤ symmRep q m₁ := by omega
  have hhi₁' : symmRep q m₁ ≤ (k : ℤ) - 1 := by omega
  have hlo₂' : -((k : ℤ) - 1) ≤ symmRep q m₂ := by omega
  have hhi₂' : symmRep q m₂ ≤ (k : ℤ) - 1 := by omega
  change (symmRep q m₁ : ZMod q) - (symmRep q m₂ : ZMod q) = 0 ↔ m₁ - m₂ = 0
  rw [← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hr_eq : ((symmRep q m₁ - symmRep q m₂ : ℤ) : ZMod (q - 2)) = m₁ - m₂ := by
    rw [Int.cast_sub, intCast_symmRep_subTwo hq3, intCast_symmRep_subTwo hq3]
  rw [← hr_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨t, ht⟩
    have ht0 : t = 0 := by nlinarith
    have hsub0 : symmRep q m₁ - symmRep q m₂ = 0 := by rw [ht0, mul_zero] at ht; exact ht
    rw [hsub0]
    exact dvd_zero _
  · rintro ⟨t, ht⟩
    have ht0 : t = 0 := by nlinarith
    have hsub0 : symmRep q m₁ - symmRep q m₂ = 0 := by rw [ht0, mul_zero] at ht; exact ht
    rw [hsub0]
    exact dvd_zero _

private noncomputable def boxedComplementEquiv {n : ℕ}
    {A : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))}
    (hA : IsTypeCArrangement A) {q : ℕ} (hq : Odd q) (hq3 : 3 ≤ q) :
    ↥(modComplement (ZMod (q - 2)) A) ≃
      ↥(modComplement (ZMod q) (boxedTypeCArrangement n A)) := by
  let e := zmodSubTwoEquivBoxed hq hq3
  have hmem_box : ∀ x : Fin n → ZMod q,
      x ∈ modComplement (ZMod q) (boxedTypeCArrangement n A) ↔
        (∀ H ∈ A, x ∉ modHyperplane (ZMod q) H) ∧
          (∀ i : Fin n, (2 : ZMod q) * x i ≠ 1 ∧ (2 : ZMod q) * x i ≠ -1) := fun x ↦ by
    rw [mem_modComplement_iff]
    constructor
    · intro hx
      refine ⟨fun H hH ↦ hx H (mem_boxedTypeCArrangement_iff.mpr (Or.inl hH)), fun i ↦ ⟨?_, ?_⟩⟩
      · have h1 := hx _ (mem_boxedTypeCArrangement_iff.mpr (Or.inr ⟨true, i, rfl⟩))
        simp only [mem_modHyperplane_coordHalfHyperplane_iff, ↓reduceIte] at h1
        exact h1
      · have h2 := hx _ (mem_boxedTypeCArrangement_iff.mpr (Or.inr ⟨false, i, rfl⟩))
        simpa [mem_modHyperplane_coordHalfHyperplane_iff] using h2
    · rintro ⟨hxA, hxBox⟩ H hH
      rcases mem_boxedTypeCArrangement_iff.mp hH with hHA | ⟨b, i, rfl⟩
      · exact hxA H hHA
      · rw [mem_modHyperplane_coordHalfHyperplane_iff]
        cases b
        · simpa using (hxBox i).2
        · simpa using (hxBox i).1
  have hpres : ∀ (y : Fin n → ZMod (q - 2)) (H : AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n))),
      H ∈ A →
      ((fun i ↦ (e (y i)).1) ∈ modHyperplane (ZMod q) H ↔
        y ∈ modHyperplane (ZMod (q - 2)) H) := by
    intro y H hHA
    rcases hA H hHA with ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩
    · rw [mem_modHyperplane_coordZeroHyperplane_iff, mem_modHyperplane_coordZeroHyperplane_iff]
      exact zmodSubTwoEquivBoxed_eq_zero_iff hq hq3 (y i)
    · rw [mem_modHyperplane_sumZeroHyperplane_iff _ hij,
        mem_modHyperplane_sumZeroHyperplane_iff _ hij]
      exact zmodSubTwoEquivBoxed_add_eq_zero_iff hq hq3 (y i) (y j)
    · rw [mem_modHyperplane_diffZeroHyperplane_iff _ hij,
        mem_modHyperplane_diffZeroHyperplane_iff _ hij]
      exact zmodSubTwoEquivBoxed_sub_eq_zero_iff hq hq3 (y i) (y j)
  refine
    { toFun := fun y ↦ ⟨fun i ↦ (e (y.1 i)).1, (hmem_box _).mpr
        ⟨fun H hH ↦ mt (hpres y.1 H hH).mp ((mem_modComplement_iff (ZMod (q - 2))).mp y.2 H hH),
          fun i ↦ (e (y.1 i)).2⟩⟩
      invFun := fun x ↦ ⟨fun i ↦ e.symm ⟨x.1 i, ((hmem_box x.1).mp x.2).2 i⟩,
        (mem_modComplement_iff (ZMod (q - 2))).mpr fun H hH ↦ ?_⟩
      left_inv := fun y ↦ Subtype.ext <| funext fun i ↦ e.symm_apply_apply (y.1 i)
      right_inv := fun x ↦ Subtype.ext <| funext fun i ↦ by
        exact congrArg Subtype.val (e.apply_symm_apply ⟨x.1 i, ((hmem_box x.1).mp x.2).2 i⟩) }
  have hback : (fun i ↦ (e (e.symm ⟨x.1 i, ((hmem_box x.1).mp x.2).2 i⟩)).1) = x.1 :=
    funext fun i ↦
      congrArg Subtype.val (e.apply_symm_apply ⟨x.1 i, ((hmem_box x.1).mp x.2).2 i⟩)
  intro hmem
  exact ((hmem_box x.1).mp x.2).1 H hH (hback ▸ (hpres _ H hH).mpr hmem)

/-- **Boxed Type C shift theorem**: adjoining the bounding hyperplanes `{x_i = ±1/2}` to any
Type C arrangement `A` in `ℝⁿ` shifts the characteristic polynomial via `t ↦ t - 2`. -/
theorem charPolySet_boxedTypeCArrangement {n : ℕ}
    {A : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))}
    (hA : IsTypeCArrangement A) :
    charPolySet (boxedTypeCArrangement n A) = (charPolySet A).comp (Polynomial.X - 2) := by
  refine charPolySet_eq_of_forall_prime_ge (isRationalArrangement_boxedTypeCArrangement hA)
    (N₀ := 3) fun p hp hp3 ↦ ?_
  have hp_odd : Odd p := hp.out.odd_of_ne_two (by omega)
  have hq2_odd : Odd (p - 2) := by
    obtain ⟨k, hk⟩ := hp_odd
    exact ⟨k - 1, by omega⟩
  rw [← Nat.card_congr (boxedComplementEquiv hA hp_odd hp3),
    ← charPolySet_eval_odd_eq_natCard_modComplement hA hq2_odd, Polynomial.eval_comp,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_ofNat]
  congr 1
  omega

end BoxedShift

/-! ### 5. Concrete Type C and boxed witness benchmarks -/

section Witnesses

/-- Boxed empty arrangement in `ℝⁿ` has characteristic polynomial `(X - 2) ^ n`. -/
theorem charPolySet_boxedTypeCArrangement_empty (n : ℕ) :
    charPolySet (boxedTypeCArrangement n ∅) = (Polynomial.X - 2) ^ n := by
  rw [charPolySet_boxedTypeCArrangement (isTypeCArrangement_empty n), charPolySet_empty,
    finrank_euclideanSpace_fin, Polynomial.X_pow_comp]

/-- Boxed empty arrangement in `ℝ²` has characteristic polynomial `(X - 2) ^ 2`. -/
theorem charPolySet_boxedTypeCArrangement_empty_fin2 :
    charPolySet (boxedTypeCArrangement 2 ∅) = (Polynomial.X - 2) ^ 2 :=
  charPolySet_boxedTypeCArrangement_empty 2

/-- Boxed `{x₀ + x₁ = 0}` arrangement in `ℝ²` has characteristic polynomial `(X - 2) * (X - 3)`.
-/
theorem charPolySet_boxedTypeCArrangement_sumZero_fin2 :
    charPolySet (boxedTypeCArrangement 2 {sumZeroHyperplane 2 0 1}) =
      (Polynomial.X - 2) * (Polynomial.X - 3) := by
  have hA : IsTypeCArrangement ({sumZeroHyperplane 2 0 1} :
      Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin 2)))) :=
    isTypeCArrangement_singleton.mpr (isTypeCHyperplane_sumZeroHyperplane 2 0 1)
  rw [charPolySet_boxedTypeCArrangement hA, charPolySet_singleton, finrank_euclideanSpace_fin]
  simp only [Nat.add_one_sub_one, pow_one, Polynomial.sub_comp, Polynomial.pow_comp,
    Polynomial.X_comp]
  ring

end Witnesses

end HyperplaneArrangement
