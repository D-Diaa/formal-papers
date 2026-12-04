/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlQuatAlg

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.Linarith

/-!
# Exactness and Cohomology Dimensions of the 4-Periodic Quaternion Resolution

Proves exactness of `QuatPresentation.quatComplex` at all degrees (`quatResolution`), shows that
every coboundary map on `Hom_Q(quatComplex, 𝔽₂)` vanishes (`quatDiff_comp_trivial_eq_zero`), and
deduces `dim_{𝔽₂} H^n(Q_{4m}; 𝔽₂) = quatRank n` (`1, 2, 2, 1, …`) (`finrank_groupCohomology_quat`).

## References

* H. Cartan and S. Eilenberg, *Homological Algebra*, Princeton Univ. Press, 1956, Ch. XII, §7.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex Finsupp
open scoped BigOperators DirectSum

namespace PaperLib.Algebra.KTheory.QuillenFiniteField

namespace QuatPresentation

variable {Q : Type} [Group Q] (P : QuatPresentation Q)

/-! ### 3. Exactness of the 4-Periodic Resolution -/

private lemma monoidAlg_eq_of_add_eq_zero {u v : MonoidAlgebra (ZMod 2) Q} (h : u + v = 0) :
    u = v := by
  have h1 := congrArg (· + v) h
  rw [add_assoc, monoidAlg_add_self, add_zero, zero_add] at h1
  exact h1

private lemma algN_apply (g : Q) : P.algN.coeff g = 1 := by
  rw [algN_eq, MonoidAlgebra.coeff_sum, finsupp_sum_apply,
    Finset.sum_eq_single (P.elemEquiv.symm g)]
  · simp [ofG_eq]
  · intro x _ hx
    have hne : P.elemEquiv x ≠ g := fun h ↦ hx (P.elemEquiv.injective (by simpa using h))
    simp [ofG_eq, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma algTFull_coeff_one : P.algTFull.coeff 1 = 1 := by
  rw [algTFull_eq, MonoidAlgebra.coeff_sum, finsupp_sum_apply,
    Finset.sum_eq_single 0]
  · simp [ofG_eq]
  · intro r hr hne
    have hne' : P.a ^ r ≠ 1 := fun h ↦ by
      have := P.a_pow_injective (s := ⟨r, Finset.mem_range.mp hr⟩)
        (t := ⟨0, by have := P.hm; omega⟩) (by simpa using h)
      exact hne (congrArg Fin.val this)
    simp [ofG_eq, hne']
  · intro h; exact absurd (Finset.mem_range.mpr (by have := P.hm; omega)) h

private lemma coeff_mul_ofG_inv (u : MonoidAlgebra (ZMod 2) Q) (x h : Q) :
    (u * ofG h).coeff x = u.coeff (x * h⁻¹) := by
  induction u using MonoidAlgebra.induction_linear with
  | zero => simp
  | add u₁ u₂ hu₁ hu₂ => simp [add_mul, hu₁, hu₂]
  | single k c =>
    have hsg : MonoidAlgebra.single k c = c • ofG k := by
      rw [ofG_eq, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [hsg, smul_mul_assoc, ofG_mul, MonoidAlgebra.coeff_smul_apply,
      MonoidAlgebra.coeff_smul_apply, ofG_eq, MonoidAlgebra.coeff_single,
      MonoidAlgebra.coeff_single]
    by_cases hk : k * h = x
    · subst hk; simp
    · have hne : k ≠ x * h⁻¹ := fun hh ↦ hk (by rw [hh, inv_mul_cancel_right])
      rw [Finsupp.single_eq_of_ne (Ne.symm hk), Finsupp.single_eq_of_ne (Ne.symm hne)]

private lemma coeff_mul_ofG (u : MonoidAlgebra (ZMod 2) Q) (g h : Q) :
    (u * ofG h).coeff (g * h) = u.coeff g := by
  rw [coeff_mul_ofG_inv, mul_inv_cancel_right]

private lemma cyc_sum_decomp {u : MonoidAlgebra (ZMod 2) Q}
    (hu : ∀ s : Fin (2 * P.m), u.coeff (P.a ^ s.val * P.j) = 0) :
    u = ∑ s : Fin (2 * P.m), u.coeff (P.a ^ s.val) • ofG (P.a ^ s.val) := by
  ext g
  rw [MonoidAlgebra.coeff_sum, finsupp_sum_apply]
  rcases P.hgen g with ⟨s, rfl | rfl⟩
  · rw [Finset.sum_eq_single s]
    · simp [ofG_eq]
    · intro t _ hts
      rw [MonoidAlgebra.coeff_smul_apply, ofG_eq, MonoidAlgebra.coeff_single,
        Finsupp.single_eq_of_ne (fun h ↦ hts (P.a_pow_injective h).symm), smul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [hu s]; symm
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    rw [MonoidAlgebra.coeff_smul_apply, ofG_eq, MonoidAlgebra.coeff_single,
      Finsupp.single_eq_of_ne (P.a_pow_ne_a_pow_mul_j t s).symm, smul_zero]

/-- Exactness at degree `0`: `range d₁ = ker ε`. -/
private lemma range_d1_eq_ker_aug :
    LinearMap.range P.d1.hom.toLinearMap = LinearMap.ker (quatAug Q).hom.toLinearMap := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker]
    exact ConcreteCategory.congr_hom P.d1_comp_quatAug x
  · intro x hx
    rw [LinearMap.mem_ker] at hx
    change (quatAug Q).hom x = 0 at hx
    have haug0 : algAug (x 0) = 0 := by rwa [quatAug_apply] at hx
    have hmem_one : ∀ g : Q, ∃ y : (Rep.free (ZMod 2) Q (Fin 2)).V,
        P.d1.hom y 0 = ofG g + 1 := fun g ↦ by
      have htel : ∀ k : ℕ, (∑ r ∈ Finset.range k, ofG (P.a ^ r)) * (ofG P.a + 1) =
          ofG (P.a ^ k) + 1 := fun k ↦ by
        induction k with
        | zero => simp [ofG_one, monoidAlg_add_self]
        | succ k ih =>
          rw [Finset.sum_range_succ, add_mul, ih, mul_add, mul_one, ofG_mul, ← pow_succ]
          have hre : ofG (P.a ^ k) + 1 + (ofG (P.a ^ (k + 1)) + ofG (P.a ^ k)) =
              ofG (P.a ^ (k + 1)) + 1 + (ofG (P.a ^ k) + ofG (P.a ^ k)) := by abel
          rw [hre, monoidAlg_add_self, add_zero]
      rcases P.hgen g with ⟨s, rfl | rfl⟩
      · refine ⟨Finsupp.single 0 (∑ r ∈ Finset.range s.val, ofG (P.a ^ r)), ?_⟩
        rw [P.d1_apply]
        simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
          zero_mul, add_zero]
        exact htel s.val
      · refine ⟨Finsupp.single 0 (∑ r ∈ Finset.range s.val, ofG (P.a ^ r)) +
            Finsupp.single 1 (ofG (P.a ^ s.val)), ?_⟩
        rw [P.d1_apply]
        simp only [Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
          Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add]
        rw [htel s.val, mul_add, mul_one, ofG_mul]
        have hc : ∀ u v : MonoidAlgebra (ZMod 2) Q, u + 1 + (v + u) = v + 1 := fun u v ↦ by
          have : u + 1 + (v + u) = (u + u) + (v + 1) := by abel
          rw [this, monoidAlg_add_self, zero_add]
        exact hc _ _
    have hlift : ∀ u : MonoidAlgebra (ZMod 2) Q,
        ∃ y : (Rep.free (ZMod 2) Q (Fin 2)).V, P.d1.hom y 0 = u + algAug u • 1 := fun u ↦ by
      induction u using MonoidAlgebra.induction_linear with
      | zero => exact ⟨0, by simp⟩
      | add u₁ u₂ hu₁ hu₂ =>
        rcases hu₁ with ⟨y₁, hy₁⟩; rcases hu₂ with ⟨y₂, hy₂⟩
        refine ⟨y₁ + y₂, ?_⟩
        rw [map_add, Finsupp.add_apply, hy₁, hy₂, map_add, add_smul]; abel
      | single g c =>
        rcases hmem_one g with ⟨yg, hyg⟩
        refine ⟨c • yg, ?_⟩
        rw [map_smul, Finsupp.smul_apply, hyg, smul_add]
        have hsg : MonoidAlgebra.single g c = c • ofG g := by
          rw [ofG_eq, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
        rw [hsg, map_smul, algAug_ofG, smul_eq_mul, mul_one]
    rcases hlift (x 0) with ⟨y, hy⟩
    rw [haug0, zero_smul, add_zero] at hy
    refine ⟨y, ?_⟩
    apply Finsupp.ext; intro k; fin_cases k; exact hy

/-- Exactness at degree `4k` (`k ≥ 1`): `range d₁ = ker d₄`. -/
private lemma range_d1_eq_ker_d4 :
    LinearMap.range P.d1.hom.toLinearMap = LinearMap.ker P.d4.hom.toLinearMap := by
  rw [P.range_d1_eq_ker_aug]
  ext x
  simp only [LinearMap.mem_ker]
  change (quatAug Q).hom x = 0 ↔ P.d4.hom x = 0
  rw [quatAug_apply]
  have hN_ne : P.algN ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun z : MonoidAlgebra (ZMod 2) Q ↦ z.coeff 1) h0
    rw [P.algN_apply 1, MonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h1
    exact one_ne_zero h1
  constructor
  · intro h0
    apply Finsupp.ext; intro k; fin_cases k
    change P.d4.hom x 0 = 0
    rw [P.d4_apply, P.mul_algN_eq, h0, zero_smul]
  · intro h0
    have h00 := congrArg (fun z : (Rep.free (ZMod 2) Q (Fin 1)).V ↦ z 0) h0
    change P.d4.hom x 0 = 0 at h00
    rw [P.d4_apply, P.mul_algN_eq] at h00
    exact (smul_eq_zero.mp h00).resolve_right hN_ne

/-- Exactness at degree `4k + 3`: `range d₄ = ker d₃`. -/
private lemma range_d4_eq_ker_d3 :
    LinearMap.range P.d4.hom.toLinearMap = LinearMap.ker P.d3.hom.toLinearMap := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker]
    exact ConcreteCategory.congr_hom P.d4_comp_d3 x
  · intro x hx
    rw [LinearMap.mem_ker] at hx
    have h0 : x 0 * ofG P.a = x 0 := by
      have hx0 := congrArg (fun z : (Rep.free (ZMod 2) Q (Fin 2)).V ↦ z 0) hx
      change P.d3.hom x 0 = 0 at hx0
      rw [P.d3_apply_0, mul_add, mul_one] at hx0
      exact monoidAlg_eq_of_add_eq_zero hx0
    have h1 : x 0 * ofG (P.a * P.j) = x 0 := by
      have hx1 := congrArg (fun z : (Rep.free (ZMod 2) Q (Fin 2)).V ↦ z 1) hx
      change P.d3.hom x 1 = 0 at hx1
      rw [P.d3_apply_1, mul_add, mul_one] at hx1
      exact monoidAlg_eq_of_add_eq_zero hx1
    have hj : x 0 * ofG P.j = x 0 := by
      have := congrArg (· * ofG P.j) h0
      rw [mul_assoc, ofG_mul, h1] at this
      exact this.symm
    have hca : ∀ g : Q, (x 0).coeff (g * P.a) = (x 0).coeff g := fun g ↦ by
      rw [← coeff_mul_ofG (x 0) g P.a, h0]
    have hcj : ∀ g : Q, (x 0).coeff (g * P.j) = (x 0).coeff g := fun g ↦ by
      rw [← coeff_mul_ofG (x 0) g P.j, hj]
    have hcapow : ∀ k : ℕ, (x 0).coeff (P.a ^ k) = (x 0).coeff 1 := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, hca, ih]
    have hconst : ∀ g : Q, (x 0).coeff g = (x 0).coeff 1 := fun g ↦ by
      rcases P.hgen g with ⟨s, rfl | rfl⟩
      · exact hcapow s.val
      · rw [hcj, hcapow]
    refine ⟨Finsupp.single 0 (MonoidAlgebra.single 1 ((x 0).coeff 1)), ?_⟩
    apply Finsupp.ext; intro k; fin_cases k
    change P.d4.hom (Finsupp.single 0 (MonoidAlgebra.single 1 ((x 0).coeff 1))) 0 = x 0
    rw [P.d4_apply]
    simp only [Finsupp.single_eq_same]
    ext g
    have hsg : MonoidAlgebra.single (1 : Q) ((x 0).coeff 1) = (x 0).coeff 1 • ofG 1 := by
      rw [ofG_eq, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [hsg, smul_mul_assoc, ofG_one, one_mul, MonoidAlgebra.coeff_smul_apply, smul_eq_mul,
      P.algN_apply g, mul_one, hconst g]

/-- Projection of `u ∈ 𝔽₂[Q]` onto the `⟨a⟩`-component `u₀` (in `𝔽₂[Q]` supported on `⟨a⟩`). -/
private def cycPart0 (u : MonoidAlgebra (ZMod 2) Q) : MonoidAlgebra (ZMod 2) Q :=
  ∑ s : Fin (2 * P.m), MonoidAlgebra.single (P.a ^ s.val) (u.coeff (P.a ^ s.val))

/-- Projection of `u ∈ 𝔽₂[Q]` onto the `⟨a⟩j`-component `u₁` (in `𝔽₂[Q]` supported on `⟨a⟩`). -/
private def cycPart1 (u : MonoidAlgebra (ZMod 2) Q) : MonoidAlgebra (ZMod 2) Q :=
  ∑ s : Fin (2 * P.m), MonoidAlgebra.single (P.a ^ s.val) (u.coeff (P.a ^ s.val * P.j))

private lemma cycPart0_coeff (u : MonoidAlgebra (ZMod 2) Q) (s : Fin (2 * P.m)) :
    (P.cycPart0 u).coeff (P.a ^ s.val) = u.coeff (P.a ^ s.val) := by
  rw [cycPart0, MonoidAlgebra.coeff_sum, finsupp_sum_apply,
    Finset.sum_eq_single s]
  · simp
  · intro t _ hts
    rw [MonoidAlgebra.coeff_single]
    exact Finsupp.single_eq_of_ne fun h ↦ hts (P.a_pow_injective h).symm
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma cycPart0_coeff_j (u : MonoidAlgebra (ZMod 2) Q) (s : Fin (2 * P.m)) :
    (P.cycPart0 u).coeff (P.a ^ s.val * P.j) = 0 := by
  rw [cycPart0, MonoidAlgebra.coeff_sum, finsupp_sum_apply]
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  rw [MonoidAlgebra.coeff_single]
  exact Finsupp.single_eq_of_ne (P.a_pow_ne_a_pow_mul_j t s).symm

private lemma cycPart1_coeff (u : MonoidAlgebra (ZMod 2) Q) (s : Fin (2 * P.m)) :
    (P.cycPart1 u).coeff (P.a ^ s.val) = u.coeff (P.a ^ s.val * P.j) := by
  rw [cycPart1, MonoidAlgebra.coeff_sum, finsupp_sum_apply,
    Finset.sum_eq_single s]
  · simp
  · intro t _ hts
    rw [MonoidAlgebra.coeff_single]
    exact Finsupp.single_eq_of_ne fun h ↦ hts (P.a_pow_injective h).symm
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma cycPart1_coeff_j (u : MonoidAlgebra (ZMod 2) Q) (s : Fin (2 * P.m)) :
    (P.cycPart1 u).coeff (P.a ^ s.val * P.j) = 0 := by
  rw [cycPart1, MonoidAlgebra.coeff_sum, finsupp_sum_apply]
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  rw [MonoidAlgebra.coeff_single]
  exact Finsupp.single_eq_of_ne (P.a_pow_ne_a_pow_mul_j t s).symm

private lemma cyc_decomp (u : MonoidAlgebra (ZMod 2) Q) :
    u = P.cycPart0 u + P.cycPart1 u * ofG P.j := by
  ext g
  rw [MonoidAlgebra.coeff_add, Finsupp.add_apply]
  rcases P.hgen g with ⟨s, rfl | rfl⟩
  · rw [P.cycPart0_coeff, coeff_mul_ofG_inv]
    have hinv : P.a ^ s.val * P.j⁻¹ = P.a ^ ((s.val + P.m) % (2 * P.m)) * P.j := by
      have hj_inv : P.j⁻¹ = P.a ^ P.m * P.j := by
        apply inv_eq_of_mul_eq_one_right
        rw [← mul_assoc, P.j_mul_a_pow, mul_assoc, ← sq, P.hj_sq, inv_pow, inv_mul_cancel]
      rw [hj_inv, ← mul_assoc, ← pow_add]
      congr 1
      have hmod : P.a ^ ((s.val + P.m) % (2 * P.m)) = P.a ^ (s.val + P.m) := by
        conv_rhs => rw [← Nat.div_add_mod (s.val + P.m) (2 * P.m)]
        rw [pow_add, pow_mul, P.a_pow_two_mul_m, one_pow, one_mul]
      exact hmod.symm
    rw [hinv, P.cycPart1_coeff_j u
      ⟨(s.val + P.m) % (2 * P.m), Nat.mod_lt _ (by have := P.hm; omega)⟩,
      add_zero]
  · rw [P.cycPart0_coeff_j, zero_add, coeff_mul_ofG_inv, mul_inv_cancel_right, P.cycPart1_coeff]

private lemma cyc_eq_iff {u₀ u₁ v₀ v₁ : MonoidAlgebra (ZMod 2) Q}
    (hu₀ : ∀ s : Fin (2 * P.m), u₀.coeff (P.a ^ s.val * P.j) = 0)
    (hu₁ : ∀ s : Fin (2 * P.m), u₁.coeff (P.a ^ s.val * P.j) = 0)
    (hv₀ : ∀ s : Fin (2 * P.m), v₀.coeff (P.a ^ s.val * P.j) = 0)
    (hv₁ : ∀ s : Fin (2 * P.m), v₁.coeff (P.a ^ s.val * P.j) = 0)
    (heq : u₀ + u₁ * ofG P.j = v₀ + v₁ * ofG P.j) :
    u₀ = v₀ ∧ u₁ = v₁ := by
  have hinv_j : ∀ s : Fin (2 * P.m),
      ∃ t : Fin (2 * P.m), P.a ^ s.val * P.j⁻¹ = P.a ^ t.val * P.j := fun s ↦ by
    refine ⟨⟨(s.val + P.m) % (2 * P.m), Nat.mod_lt _ (by have := P.hm; omega)⟩, ?_⟩
    have hj_inv : P.j⁻¹ = P.a ^ P.m * P.j := by
      apply inv_eq_of_mul_eq_one_right
      rw [← mul_assoc, P.j_mul_a_pow, mul_assoc, ← sq, P.hj_sq, inv_pow, inv_mul_cancel]
    rw [hj_inv, ← mul_assoc, ← pow_add]
    congr 1
    conv_lhs => rw [← Nat.div_add_mod (s.val + P.m) (2 * P.m)]
    rw [pow_add, pow_mul, P.a_pow_two_mul_m, one_pow, one_mul]
  constructor
  · ext g
    rcases P.hgen g with ⟨s, rfl | rfl⟩
    · have h := congrArg (fun z : MonoidAlgebra (ZMod 2) Q ↦ z.coeff (P.a ^ s.val)) heq
      rw [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_add, Finsupp.add_apply, Finsupp.add_apply,
        coeff_mul_ofG_inv, coeff_mul_ofG_inv] at h
      rcases hinv_j s with ⟨t, ht⟩
      rw [ht, hu₁ t, hv₁ t, add_zero, add_zero] at h
      exact h
    · rw [hu₀ s, hv₀ s]
  · ext g
    rcases P.hgen g with ⟨s, rfl | rfl⟩
    · have h := congrArg (fun z : MonoidAlgebra (ZMod 2) Q ↦ z.coeff (P.a ^ s.val * P.j)) heq
      rw [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_add, Finsupp.add_apply, Finsupp.add_apply,
        hu₀ s, hv₀ s, zero_add, zero_add, coeff_mul_ofG_inv, coeff_mul_ofG_inv,
        mul_inv_cancel_right] at h
      exact h
    · rw [hu₁ s, hv₁ s]

/-- A `⟨a⟩`-supported element lies in `ker (· * (a + 1))` iff it is a multiple of `T_full`. -/
private lemma cyc_ker_a_add_one {u : MonoidAlgebra (ZMod 2) Q}
    (hu : ∀ s : Fin (2 * P.m), u.coeff (P.a ^ s.val * P.j) = 0)
    (h0 : u * (ofG P.a + 1) = 0) :
    ∃ c : ZMod 2, u = c • P.algTFull := by
  have ha : u * ofG P.a = u := monoidAlg_eq_of_add_eq_zero (by simpa [mul_add] using h0)
  have hca : ∀ k : ℕ, u.coeff (P.a ^ k) = u.coeff 1 := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      conv_lhs => rw [pow_succ, ← ha, coeff_mul_ofG u (P.a ^ k) P.a]
      exact ih
  refine ⟨u.coeff 1, ?_⟩
  ext g
  rw [MonoidAlgebra.coeff_smul_apply, smul_eq_mul, algTFull_eq, MonoidAlgebra.coeff_sum,
    finsupp_sum_apply]
  rcases P.hgen g with ⟨s, rfl | rfl⟩
  · rw [Finset.sum_eq_single s.val]
    · simp [ofG_eq, hca s.val]
    · intro r hr hne
      have hne' : P.a ^ r ≠ P.a ^ s.val := fun h ↦
        hne (congrArg Fin.val (P.a_pow_injective (s := ⟨r, Finset.mem_range.mp hr⟩) (t := s) h))
      simp [ofG_eq, hne']
    · intro h; exact absurd (Finset.mem_range.mpr s.isLt) h
  · rw [hu s]
    symm; rw [mul_eq_zero]; right
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    simp [ofG_eq, P.a_pow_ne_a_pow_mul_j ⟨r, Finset.mem_range.mp hr⟩ s]

/-- A `⟨a⟩`-supported element with `algAug u = 0` is divisible by `(a + 1)` in `𝔽₂[⟨a⟩]`. -/
private lemma cyc_mem_mul_a_add_one {u : MonoidAlgebra (ZMod 2) Q}
    (hu : ∀ s : Fin (2 * P.m), u.coeff (P.a ^ s.val * P.j) = 0)
    (haug : algAug u = 0) :
    ∃ w : MonoidAlgebra (ZMod 2) Q,
      (∀ s : Fin (2 * P.m), w.coeff (P.a ^ s.val * P.j) = 0) ∧ u = w * (ofG P.a + 1) := by
  have hu_eq := P.cyc_sum_decomp hu
  have hsum0 : ∑ s : Fin (2 * P.m), u.coeff (P.a ^ s.val) = 0 := by
    have h := congrArg algAug hu_eq
    rw [haug, map_sum] at h
    simp only [map_smul, algAug_ofG, smul_eq_mul, mul_one] at h
    exact h.symm
  let w : MonoidAlgebra (ZMod 2) Q :=
    ∑ s : Fin (2 * P.m), u.coeff (P.a ^ s.val) • (∑ r ∈ Finset.range s.val, ofG (P.a ^ r))
  refine ⟨w, fun t ↦ ?_, ?_⟩
  · dsimp only [w]
    rw [MonoidAlgebra.coeff_sum, finsupp_sum_apply]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    rw [MonoidAlgebra.coeff_smul_apply, MonoidAlgebra.coeff_sum, finsupp_sum_apply,
      Finset.sum_eq_zero, smul_zero]
    intro r hr
    rw [ofG_eq, MonoidAlgebra.coeff_single]
    have hr' : r < 2 * P.m := lt_trans (Finset.mem_range.mp hr) s.isLt
    exact Finsupp.single_eq_of_ne (P.a_pow_ne_a_pow_mul_j ⟨r, hr'⟩ t).symm
  · dsimp only [w]
    rw [Finset.sum_mul]
    have hterm : ∀ s : Fin (2 * P.m),
        (∑ r ∈ Finset.range s.val, ofG (P.a ^ r)) * (ofG P.a + 1) = ofG (P.a ^ s.val) + 1 := by
      intro s
      have htel : ∀ k : ℕ, (∑ r ∈ Finset.range k, ofG (P.a ^ r)) * (ofG P.a + 1) =
          ofG (P.a ^ k) + 1 := fun k ↦ by
        induction k with
        | zero => simp [ofG_one, monoidAlg_add_self]
        | succ k ih =>
          rw [Finset.sum_range_succ, add_mul, ih, mul_add, mul_one, ofG_mul, ← pow_succ]
          have hre : ofG (P.a ^ k) + 1 + (ofG (P.a ^ (k + 1)) + ofG (P.a ^ k)) =
              ofG (P.a ^ (k + 1)) + 1 + (ofG (P.a ^ k) + ofG (P.a ^ k)) := by abel
          rw [hre, monoidAlg_add_self, add_zero]
      exact htel s.val
    simp_rw [smul_mul_assoc, hterm, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul,
      hsum0, zero_smul, add_zero]
    exact hu_eq

/-- Every `⟨a⟩`-supported element commutes with `ofG P.a` and `ofG P.a⁻¹`. -/
private lemma cyc_comm_a {u : MonoidAlgebra (ZMod 2) Q}
    (hu : ∀ s : Fin (2 * P.m), u.coeff (P.a ^ s.val * P.j) = 0) :
    u * ofG P.a = ofG P.a * u := by
  have hu_eq := P.cyc_sum_decomp hu
  conv_lhs => rw [hu_eq]
  conv_rhs => rw [hu_eq]
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [smul_mul_assoc, mul_smul_comm, ofG_mul, ofG_mul, ← pow_succ, ← pow_succ']

/-- `⟨a⟩`-support is preserved under multiplication by `ofG (P.a ^ k)`. -/
private lemma cyc_mul_a_pow_supp {u : MonoidAlgebra (ZMod 2) Q}
    (hu : ∀ s : Fin (2 * P.m), u.coeff (P.a ^ s.val * P.j) = 0) (k : ℕ) :
    ∀ s : Fin (2 * P.m), (u * ofG (P.a ^ k)).coeff (P.a ^ s.val * P.j) = 0 := fun s ↦ by
  rw [coeff_mul_ofG_inv]
  have hpow_inv : (P.a ^ k)⁻¹ = P.a ^ ((2 * P.m - k % (2 * P.m)) % (2 * P.m)) := by
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_add]
    have hdiv : 2 * P.m ∣ k + (2 * P.m - k % (2 * P.m)) % (2 * P.m) := by
      have hmod := Nat.div_add_mod k (2 * P.m)
      have hlt : k % (2 * P.m) < 2 * P.m := Nat.mod_lt k (by have := P.hm; omega)
      by_cases hz : k % (2 * P.m) = 0
      · rw [hz, Nat.sub_zero, Nat.mod_self, add_zero]
        exact Nat.dvd_of_mod_eq_zero hz
      · rw [Nat.mod_eq_of_lt (by omega)]
        exact ⟨k / (2 * P.m) + 1, by rw [mul_add, mul_one]; omega⟩
    rcases hdiv with ⟨q, hq⟩
    rw [hq, pow_mul, P.a_pow_two_mul_m, one_pow]
  rw [hpow_inv, mul_assoc, P.j_mul_a_pow, ← mul_assoc]
  have hinv_k : P.a⁻¹ ^ ((2 * P.m - k % (2 * P.m)) % (2 * P.m)) = P.a ^ (k % (2 * P.m)) := by
    rw [inv_pow, ← hpow_inv, inv_inv]
    conv_lhs => rw [← Nat.div_add_mod k (2 * P.m)]
    rw [pow_add, pow_mul, P.a_pow_two_mul_m, one_pow, one_mul]
  rw [hinv_k, ← pow_add]
  have hmod : P.a ^ (s.val + k % (2 * P.m)) = P.a ^ ((s.val + k % (2 * P.m)) % (2 * P.m)) := by
    conv_lhs => rw [← Nat.div_add_mod (s.val + k % (2 * P.m)) (2 * P.m)]
    rw [pow_add, pow_mul, P.a_pow_two_mul_m, one_pow, one_mul]
  rw [hmod]
  exact hu ⟨(s.val + k % (2 * P.m)) % (2 * P.m), Nat.mod_lt _ (by have := P.hm; omega)⟩

/-- Kernel elements of `d₂` have zero augmentation on both `⟨a⟩`-components of `x 0`. -/
private lemma ker_d2_aug_zero {x : (Rep.free (ZMod 2) Q (Fin 2)).V} (hx : P.d2.hom x = 0) :
    algAug (P.cycPart0 (x 0)) = 0 ∧ algAug (P.cycPart1 (x 0)) = 0 := by
  have hi : x 0 * P.algT + x 1 * (ofG (P.a * P.j) + 1) = 0 := by
    have h := congrArg (fun z : (Rep.free (ZMod 2) Q (Fin 2)).V ↦ z 0) hx
    change P.d2.hom x 0 = 0 at h
    rwa [P.d2_apply_0] at h
  have hii : x 0 * (ofG P.j + 1) + x 1 * (ofG P.a + 1) = 0 := by
    have h := congrArg (fun z : (Rep.free (ZMod 2) Q (Fin 2)).V ↦ z 1) hx
    change P.d2.hom x 1 = 0 at h
    rwa [P.d2_apply_1] at h
  -- Split `x 0 = α₀ + α₁ * j` and `x 1 = β₀ + β₁ * j` over `𝔽₂[⟨a⟩]`.
  let α₀ := P.cycPart0 (x 0)
  let α₁ := P.cycPart1 (x 0)
  let β₀ := P.cycPart0 (x 1)
  let β₁ := P.cycPart1 (x 1)
  have hα₀ : ∀ s : Fin (2 * P.m), α₀.coeff (P.a ^ s.val * P.j) = 0 := P.cycPart0_coeff_j (x 0)
  have hα₁ : ∀ s : Fin (2 * P.m), α₁.coeff (P.a ^ s.val * P.j) = 0 := P.cycPart1_coeff_j (x 0)
  have hβ₀ : ∀ s : Fin (2 * P.m), β₀.coeff (P.a ^ s.val * P.j) = 0 := P.cycPart0_coeff_j (x 1)
  have hβ₁ : ∀ s : Fin (2 * P.m), β₁.coeff (P.a ^ s.val * P.j) = 0 := P.cycPart1_coeff_j (x 1)
  have hx0 : x 0 = α₀ + α₁ * ofG P.j := P.cyc_decomp (x 0)
  have hx1 : x 1 = β₀ + β₁ * ofG P.j := P.cyc_decomp (x 1)
  have hj_a : ofG P.j * ofG P.a = ofG P.a⁻¹ * ofG P.j := by
    rw [ofG_mul, ofG_mul, P.j_mul_a]
  have hj_sq : ofG P.j * ofG P.j = ofG (P.a ^ P.m) := by
    rw [ofG_mul, ← sq, P.hj_sq]
  have hj_aj : ofG P.j * ofG (P.a * P.j) = ofG (P.a ^ (P.m - 1)) := by
    rw [ofG_mul, ← mul_assoc, P.j_mul_a, mul_assoc, ← sq, P.hj_sq]
    congr 1
    have hm1 : 1 ≤ P.m := by have := P.hm; omega
    conv_rhs => rw [← one_mul (P.a ^ (P.m - 1)), ← inv_mul_cancel P.a, mul_assoc, ← pow_succ',
      Nat.sub_add_cancel hm1]
  have hj_T : ofG P.j * P.algT = P.algTBar * ofG P.j := by
    rw [algT_eq, algTBar_eq, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ofG_mul, ofG_mul, P.j_mul_a_pow]
  have h_a_inv_supp : ∀ {u : MonoidAlgebra (ZMod 2) Q},
      (∀ s : Fin (2 * P.m), u.coeff (P.a ^ s.val * P.j) = 0) →
        ∀ s : Fin (2 * P.m), (u * ofG P.a⁻¹).coeff (P.a ^ s.val * P.j) = 0 := by
    intro u hu s; rw [P.a_inv_eq]; exact P.cyc_mul_a_pow_supp hu _ s
  have h_T_supp : ∀ {u : MonoidAlgebra (ZMod 2) Q},
      (∀ s : Fin (2 * P.m), u.coeff (P.a ^ s.val * P.j) = 0) →
        ∀ s : Fin (2 * P.m), (u * P.algT).coeff (P.a ^ s.val * P.j) = 0 := by
    intro u hu s
    rw [algT_eq, Finset.mul_sum, MonoidAlgebra.coeff_sum, finsupp_sum_apply]
    exact Finset.sum_eq_zero fun k _ ↦ P.cyc_mul_a_pow_supp hu k s
  have h_TBar_supp : ∀ {u : MonoidAlgebra (ZMod 2) Q},
      (∀ s : Fin (2 * P.m), u.coeff (P.a ^ s.val * P.j) = 0) →
        ∀ s : Fin (2 * P.m), (u * P.algTBar).coeff (P.a ^ s.val * P.j) = 0 := by
    intro u hu s
    rw [algTBar_eq, Finset.mul_sum, MonoidAlgebra.coeff_sum, finsupp_sum_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [P.a_inv_eq, ← pow_mul]
    exact P.cyc_mul_a_pow_supp hu _ s
  have h_a1_supp : ∀ {u : MonoidAlgebra (ZMod 2) Q},
      (∀ s : Fin (2 * P.m), u.coeff (P.a ^ s.val * P.j) = 0) →
        ∀ s : Fin (2 * P.m), (u * ofG P.a).coeff (P.a ^ s.val * P.j) = 0 := by
    intro u hu s
    have := P.cyc_mul_a_pow_supp hu 1 s; simpa using this
  -- Rewrite (ii) in `A ⊕ A*j`:
  have hii_split :
      (α₀ + α₁ * ofG (P.a ^ P.m) + β₀ * (ofG P.a + 1)) +
      (α₀ + α₁ + β₁ * (ofG P.a⁻¹ + 1)) * ofG P.j = 0 + 0 * ofG P.j := by
    rw [zero_mul, add_zero, ← hii, hx0, hx1]
    have h1 : (α₀ + α₁ * ofG P.j) * (ofG P.j + 1) =
        (α₀ + α₁ * ofG (P.a ^ P.m)) + (α₀ + α₁) * ofG P.j := by
      rw [add_mul, mul_add, mul_add, mul_one, mul_one, mul_assoc, hj_sq, add_mul]; abel
    have h2 : (β₀ + β₁ * ofG P.j) * (ofG P.a + 1) =
        β₀ * (ofG P.a + 1) + (β₁ * (ofG P.a⁻¹ + 1)) * ofG P.j := by
      rw [add_mul, mul_add, mul_add, mul_one, mul_one, mul_assoc, hj_a, ← mul_assoc]
      conv_rhs => rw [mul_add, mul_one, add_mul]
    rw [h1, h2, add_mul]; abel
  have hii_parts := P.cyc_eq_iff
    (fun s ↦ by
      simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, mul_add, mul_one, hα₀ s,
        P.cyc_mul_a_pow_supp hα₁ P.m s, h_a1_supp hβ₀ s, hβ₀ s, add_zero])
    (fun s ↦ by
      simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, mul_add, mul_one, hα₀ s, hα₁ s,
        h_a_inv_supp hβ₁ s, hβ₁ s, add_zero])
    (fun _ ↦ rfl) (fun _ ↦ rfl) hii_split
  have hii0 : α₀ + α₁ * ofG (P.a ^ P.m) + β₀ * (ofG P.a + 1) = 0 := hii_parts.1
  have hii1 : α₀ + α₁ + β₁ * (ofG P.a⁻¹ + 1) = 0 := hii_parts.2
  -- Rewrite (i) in `A ⊕ A*j`:
  have hi_split :
      (α₀ * P.algT + β₁ * ofG (P.a ^ (P.m - 1)) + β₀) +
      (α₁ * P.algTBar + β₀ * ofG P.a + β₁) * ofG P.j = 0 + 0 * ofG P.j := by
    rw [zero_mul, add_zero, ← hi, hx0, hx1]
    have h1 : (α₀ + α₁ * ofG P.j) * P.algT =
        α₀ * P.algT + (α₁ * P.algTBar) * ofG P.j := by
      rw [add_mul, mul_assoc, hj_T, ← mul_assoc]
    have h2 : (β₀ + β₁ * ofG P.j) * (ofG (P.a * P.j) + 1) =
        (β₁ * ofG (P.a ^ (P.m - 1)) + β₀) + (β₀ * ofG P.a + β₁) * ofG P.j := by
      rw [add_mul, mul_add, mul_add, mul_one, mul_one, mul_assoc, hj_aj,
        ← ofG_mul, ← mul_assoc, add_mul]
      abel
    rw [h1, h2]
    conv_lhs => rw [add_mul, add_mul]
    conv_rhs => rw [add_mul]
    abel
  have hi_parts := P.cyc_eq_iff
    (fun s ↦ by
      simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, h_T_supp hα₀ s,
        P.cyc_mul_a_pow_supp hβ₁ (P.m - 1) s, hβ₀ s, add_zero])
    (fun s ↦ by
      simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, h_TBar_supp hα₁ s,
        h_a1_supp hβ₀ s, hβ₁ s, add_zero])
    (fun _ ↦ rfl) (fun _ ↦ rfl) hi_split
  have hi0 : α₀ * P.algT + β₁ * ofG (P.a ^ (P.m - 1)) + β₀ = 0 := hi_parts.1
  have hi1 : α₁ * P.algTBar + β₀ * ofG P.a + β₁ = 0 := hi_parts.2
  -- Step 1: `(β₀ + β₁ * a⁻¹ + α₁ * T) * (a + 1) = 0`, so `β₀ = β₁ * a⁻¹ + α₁ * T + λ • T_full`.
  have hβ0_ker : (β₀ + β₁ * ofG P.a⁻¹ + α₁ * P.algT) * (ofG P.a + 1) = 0 := by
    have ha_inv_id : ofG P.a⁻¹ * (ofG P.a + 1) = ofG P.a⁻¹ + 1 := by
      rw [mul_add, mul_one, ofG_mul, inv_mul_cancel, ofG_one, add_comm]
    have hα0_eq : α₀ = α₁ + β₁ * (ofG P.a⁻¹ + 1) :=
      monoidAlg_eq_of_add_eq_zero (by rw [← add_assoc]; exact hii1)
    rw [add_mul, add_mul, mul_assoc, ha_inv_id, mul_assoc, P.algT_mul_a_add_one]
    have h1 : α₁ * (ofG (P.a ^ P.m) + 1) = α₁ * ofG (P.a ^ P.m) + α₁ := by rw [mul_add, mul_one]
    rw [h1]
    have h2 := hii0
    rw [hα0_eq] at h2
    have hsum : β₀ * (ofG P.a + 1) + β₁ * (ofG P.a⁻¹ + 1) + (α₁ * ofG (P.a ^ P.m) + α₁) =
        α₁ + β₁ * (ofG P.a⁻¹ + 1) + α₁ * ofG (P.a ^ P.m) + β₀ * (ofG P.a + 1) := by abel
    rw [hsum, h2]
  have hβ0_supp : ∀ s : Fin (2 * P.m),
      (β₀ + β₁ * ofG P.a⁻¹ + α₁ * P.algT).coeff (P.a ^ s.val * P.j) = 0 :=
    fun s ↦ by
      simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, hβ₀ s, h_a_inv_supp hβ₁ s,
        h_T_supp hα₁ s, add_zero]
  obtain ⟨lam, hlam⟩ := P.cyc_ker_a_add_one hβ0_supp hβ0_ker
  have hβ0_eq : β₀ = β₁ * ofG P.a⁻¹ + α₁ * P.algT + lam • P.algTFull := by
    have := congrArg (· + (β₁ * ofG P.a⁻¹ + α₁ * P.algT)) hlam
    have hL : β₀ + β₁ * ofG P.a⁻¹ + α₁ * P.algT + (β₁ * ofG P.a⁻¹ + α₁ * P.algT) = β₀ := by
      have : β₀ + β₁ * ofG P.a⁻¹ + α₁ * P.algT + (β₁ * ofG P.a⁻¹ + α₁ * P.algT) =
          β₀ + ((β₁ * ofG P.a⁻¹ + α₁ * P.algT) + (β₁ * ofG P.a⁻¹ + α₁ * P.algT)) := by abel
      rw [this, monoidAlg_add_self, add_zero]
    rw [hL] at this
    rw [this, add_comm]
  -- Step 2: Plug `hβ0_eq` into `hi0` to force `lam = 0`!
  have hlam0 : lam = 0 := by
    have hsub := hi0
    rw [hβ0_eq] at hsub
    have hα_sum : α₀ + α₁ = β₁ * (ofG P.a⁻¹ + 1) := monoidAlg_eq_of_add_eq_zero hii1
    have hcancel : α₀ * P.algT + β₁ * ofG (P.a ^ (P.m - 1)) +
        (β₁ * ofG P.a⁻¹ + α₁ * P.algT) = 0 := by
      have h1 : α₀ * P.algT + β₁ * ofG (P.a ^ (P.m - 1)) +
          (β₁ * ofG P.a⁻¹ + α₁ * P.algT) =
          (α₀ + α₁) * P.algT + β₁ * (ofG (P.a ^ (P.m - 1)) + ofG P.a⁻¹) := by
        rw [add_mul, mul_add]; abel
      rw [h1, hα_sum, mul_assoc]
      have h2 : (ofG P.a⁻¹ + 1) * P.algT = ofG (P.a ^ (P.m - 1)) + ofG P.a⁻¹ := by
        have ha_inv_a : ofG P.a⁻¹ + 1 = ofG P.a⁻¹ * (ofG P.a + 1) := by
          rw [mul_add, mul_one, ofG_mul, inv_mul_cancel, ofG_one, add_comm]
        rw [ha_inv_a, mul_assoc, P.a_add_one_mul_algT, mul_add, mul_one, ofG_mul]
        congr 2
        have hm1 : 1 ≤ P.m := by have := P.hm; omega
        conv_rhs => rw [← one_mul (P.a ^ (P.m - 1)), ← inv_mul_cancel P.a, mul_assoc,
          ← pow_succ', Nat.sub_add_cancel hm1]
      rw [h2, monoidAlg_add_self]
    have hlamT : lam • P.algTFull = 0 := by
      have : α₀ * P.algT + β₁ * ofG (P.a ^ (P.m - 1)) +
          (β₁ * ofG P.a⁻¹ + α₁ * P.algT + lam • P.algTFull) =
          (α₀ * P.algT + β₁ * ofG (P.a ^ (P.m - 1)) +
          (β₁ * ofG P.a⁻¹ + α₁ * P.algT)) + lam • P.algTFull := by abel
      rw [this, hcancel, zero_add] at hsub
      exact hsub
    have h := congrArg (fun z : MonoidAlgebra (ZMod 2) Q ↦ z.coeff 1) hlamT
    rw [MonoidAlgebra.coeff_smul_apply, P.algTFull_coeff_one, smul_eq_mul, mul_one,
      MonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h
    exact h
  rw [hlam0, zero_smul, add_zero] at hβ0_eq
  -- Step 3: Plug `hβ0_eq` into `hi1` to get `α₁ * T_full = 0`, so `algAug α₁ = algAug α₀ = 0`!
  have hα1_TF : α₁ * P.algTFull = 0 := by
    have hsub := hi1
    rw [hβ0_eq, add_mul, mul_assoc, ofG_mul, inv_mul_cancel, ofG_one, mul_one] at hsub
    have hcommT : P.algT * ofG P.a = ofG P.a * P.algT := by
      rw [algT_eq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [ofG_mul, ofG_mul, ← pow_succ, ← pow_succ']
    rw [mul_assoc, hcommT] at hsub
    rw [← P.algTBar_add_a_mul_algT, mul_add]
    have hre : α₁ * P.algTBar + (β₁ + α₁ * (ofG P.a * P.algT)) + β₁ =
        α₁ * P.algTBar + α₁ * (ofG P.a * P.algT) := by
      have : α₁ * P.algTBar + (β₁ + α₁ * (ofG P.a * P.algT)) + β₁ =
          (α₁ * P.algTBar + α₁ * (ofG P.a * P.algT)) + (β₁ + β₁) := by abel
      rw [this, monoidAlg_add_self, add_zero]
    rw [← hre]
    exact hsub
  have haug_α1 : algAug α₁ = 0 := by
    have hTF_mul : α₁ * P.algTFull = algAug α₁ • P.algTFull := by
      have hα1_eq := P.cyc_sum_decomp hα₁
      have ha_TF : ∀ k : ℕ, ofG (P.a ^ k) * P.algTFull = P.algTFull := fun k ↦ by
        induction k with
        | zero => simp [ofG_one]
        | succ k ih =>
          have hca : ofG P.a * P.algTFull = P.algTFull := by
            have hcomm : ofG P.a * P.algTFull = P.algTFull * ofG P.a := by
              rw [algTFull_eq, Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              rw [ofG_mul, ofG_mul, ← pow_succ', ← pow_succ]
            rw [hcomm, P.algTFull_mul_a]
          rw [pow_succ', ← ofG_mul, mul_assoc, ih, hca]
      conv_lhs => rw [hα1_eq, Finset.sum_mul]
      simp_rw [smul_mul_assoc, ha_TF, ← Finset.sum_smul]
      congr 1
      conv_rhs => rw [hα1_eq, map_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [map_smul, algAug_ofG, smul_eq_mul, mul_one]
    rw [hTF_mul] at hα1_TF
    have h := congrArg (fun z : MonoidAlgebra (ZMod 2) Q ↦ z.coeff 1) hα1_TF
    rw [MonoidAlgebra.coeff_smul_apply, P.algTFull_coeff_one, smul_eq_mul, mul_one,
      MonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h
    exact h
  have haug_α0 : algAug α₀ = 0 := by
    have h := congrArg algAug hii1
    rw [map_add, map_add, map_zero, algAug_mul, map_add, algAug_ofG, algAug_one,
      CharTwo.add_self_eq_zero, mul_zero, add_zero, haug_α1, add_zero] at h
    exact h
  exact ⟨haug_α0, haug_α1⟩

/-- Exactness at degree `4k + 2`: `range d₃ = ker d₂`. -/
private lemma range_d3_eq_ker_d2 :
    LinearMap.range P.d3.hom.toLinearMap = LinearMap.ker P.d2.hom.toLinearMap := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker]
    exact ConcreteCategory.congr_hom P.d3_comp_d2 x
  · intro x hx
    rw [LinearMap.mem_ker] at hx
    obtain ⟨haug_α0, haug_α1⟩ := P.ker_d2_aug_zero hx
    have hj_a : ofG P.j * ofG P.a = ofG P.a⁻¹ * ofG P.j := by
      rw [ofG_mul, ofG_mul, P.j_mul_a]
    obtain ⟨w₀, _, hw₀⟩ := P.cyc_mem_mul_a_add_one (P.cycPart0_coeff_j (x 0)) haug_α0
    obtain ⟨w₁', _, hw₁'⟩ := P.cyc_mem_mul_a_add_one (P.cycPart1_coeff_j (x 0)) haug_α1
    let w : MonoidAlgebra (ZMod 2) Q := w₀ + (w₁' * ofG P.a) * ofG P.j
    have hw_a : w * (ofG P.a + 1) = x 0 := by
      dsimp only [w]
      rw [add_mul, ← hw₀, mul_add, mul_one, mul_assoc, hj_a, ← mul_assoc, mul_assoc w₁',
        ofG_mul, mul_inv_cancel, ofG_one, mul_one, ← add_mul, add_comm w₁']
      have h1 : w₁' * ofG P.a + w₁' = w₁' * (ofG P.a + 1) := by rw [mul_add, mul_one]
      rw [h1, ← hw₁', ← P.cyc_decomp (x 0)]
    let y : (Rep.free (ZMod 2) Q (Fin 2)).V := x + P.d3.hom (Finsupp.single (0 : Fin 1) w)
    have hy0 : y 0 = 0 := by
      simp only [y, Finsupp.add_apply, P.d3_apply_0, Finsupp.single_eq_same, hw_a,
        monoidAlg_add_self]
    have hy_ker : P.d2.hom y = 0 := by
      have hx' : P.d2.hom x = 0 := hx
      rw [map_add, hx', zero_add]
      have h32 := LinearMap.congr_fun
        (congrArg (fun φ : Rep.free (ZMod 2) Q (Fin 1) ⟶ Rep.free (ZMod 2) Q (Fin 2) ↦
          φ.hom.toLinearMap) P.d3_comp_d2) (Finsupp.single (0 : Fin 1) w)
      exact h32
    have hy1_ker3 : P.d3.hom (Finsupp.single (0 : Fin 1) (y 1)) = 0 := by
      apply Finsupp.ext; intro k; fin_cases k
      · change P.d3.hom (Finsupp.single (0 : Fin 1) (y 1)) 0 = 0
        rw [P.d3_apply_0, Finsupp.single_eq_same]
        have h := congrArg (fun z : (Rep.free (ZMod 2) Q (Fin 2)).V ↦ z 1) hy_ker
        rw [P.d2_apply_1, hy0, zero_mul, zero_add, Finsupp.zero_apply] at h
        exact h
      · change P.d3.hom (Finsupp.single (0 : Fin 1) (y 1)) 1 = 0
        rw [P.d3_apply_1, Finsupp.single_eq_same]
        have h := congrArg (fun z : (Rep.free (ZMod 2) Q (Fin 2)).V ↦ z 0) hy_ker
        rw [P.d2_apply_0, hy0, zero_mul, zero_add, Finsupp.zero_apply] at h
        exact h
    have hy1_mem : Finsupp.single (0 : Fin 1) (y 1) ∈ LinearMap.range P.d4.hom.toLinearMap := by
      rw [P.range_d4_eq_ker_d3]
      exact hy1_ker3
    rcases hy1_mem with ⟨z, hz⟩
    have hy1_eq : y 1 = algAug (z 0) • P.algN := by
      have h : (P.d4.hom z) 0 = (Finsupp.single (0 : Fin 1) (y 1)) 0 :=
        congrArg (fun u : (Rep.free (ZMod 2) Q (Fin 1)).V ↦ u 0) hz
      rw [P.d4_apply, Finsupp.single_eq_same, P.mul_algN_eq] at h
      exact h.symm
    refine ⟨Finsupp.single (0 : Fin 1) (w + algAug (z 0) • P.algTFull), ?_⟩
    apply Finsupp.ext; intro k; fin_cases k
    · change P.d3.hom _ 0 = x 0
      rw [P.d3_apply_0, Finsupp.single_eq_same, add_mul, smul_mul_assoc,
        P.algTFull_mul_a_add_one, smul_zero, add_zero, hw_a]
    · change P.d3.hom _ 1 = x 1
      rw [P.d3_apply_1, Finsupp.single_eq_same, add_mul, smul_mul_assoc,
        P.algTFull_mul_aj_add_one, ← hy1_eq]
      have hy1_def : y 1 = x 1 + w * (ofG (P.a * P.j) + 1) := by
        simp [y, P.d3_apply_1]
      rw [hy1_def, add_left_comm, monoidAlg_add_self, add_zero]

/-- Exactness at degree `4k + 1`: `range d₂ = ker d₁`, by finite-dimensional rank-nullity! -/
private lemma range_d2_eq_ker_d1 :
    LinearMap.range P.d2.hom.toLinearMap = LinearMap.ker P.d1.hom.toLinearMap := by
  let : Fintype Q := Fintype.ofEquiv _ P.elemEquiv
  have hle : LinearMap.range P.d2.hom.toLinearMap ≤ LinearMap.ker P.d1.hom.toLinearMap := by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker]
    exact ConcreteCategory.congr_hom P.d2_comp_d1 x
  -- Compare `Module.finrank (ZMod 2)` of both finite-dimensional `𝔽₂`-vector spaces!
  have hdim_R : Module.finrank (ZMod 2) (MonoidAlgebra (ZMod 2) Q) = 4 * P.m := by
    rw [(MonoidAlgebra.coeffLinearEquiv (ZMod 2)).finrank_eq,
      Module.finrank_finsupp_self, P.card_Q]
  have hdim_free : ∀ r : ℕ, Module.finrank (ZMod 2) (Rep.free (ZMod 2) Q (Fin r)).V =
      r * (4 * P.m) := fun r ↦ by
    change Module.finrank (ZMod 2) (Fin r →₀ MonoidAlgebra (ZMod 2) Q) = r * (4 * P.m)
    rw [Module.finrank_finsupp, Fintype.card_fin, hdim_R]
  have haug_surj : Function.Surjective (quatAug Q).hom.toLinearMap := fun c ↦
    ⟨Finsupp.single 0 (MonoidAlgebra.single 1 c), by
      change (quatAug Q).hom _ = c
      rw [quatAug_apply, Finsupp.single_eq_same]
      have hsg : MonoidAlgebra.single (1 : Q) c = c • ofG 1 := by
        rw [ofG_eq, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [hsg, map_smul, algAug_ofG, smul_eq_mul, mul_one]⟩
  have hrk_aug : Module.finrank (ZMod 2) (LinearMap.range (quatAug Q).hom.toLinearMap) = 1 := by
    rw [LinearMap.range_eq_top.mpr haug_surj, finrank_top]
    exact Module.finrank_self (ZMod 2)
  have hker_aug : Module.finrank (ZMod 2) (LinearMap.ker (quatAug Q).hom.toLinearMap) =
      4 * P.m - 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (quatAug Q).hom.toLinearMap
    rw [hrk_aug, hdim_free 1, one_mul] at hrn; omega
  have hrk_d1 : Module.finrank (ZMod 2) (LinearMap.range P.d1.hom.toLinearMap) = 4 * P.m - 1 := by
    rw [P.range_d1_eq_ker_aug, hker_aug]
  have hker_d1 : Module.finrank (ZMod 2) (LinearMap.ker P.d1.hom.toLinearMap) = 4 * P.m + 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker P.d1.hom.toLinearMap
    rw [hrk_d1, hdim_free 2] at hrn; have := P.hm; omega
  have hrk_d4 : Module.finrank (ZMod 2) (LinearMap.range P.d4.hom.toLinearMap) = 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker P.d4.hom.toLinearMap
    rw [← P.range_d1_eq_ker_d4, hrk_d1, hdim_free 1, one_mul] at hrn; have := P.hm; omega
  have hrk_d3 : Module.finrank (ZMod 2) (LinearMap.range P.d3.hom.toLinearMap) = 4 * P.m - 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker P.d3.hom.toLinearMap
    rw [← P.range_d4_eq_ker_d3, hrk_d4, hdim_free 1, one_mul] at hrn; have := P.hm; omega
  have hrk_d2 : Module.finrank (ZMod 2) (LinearMap.range P.d2.hom.toLinearMap) = 4 * P.m + 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker P.d2.hom.toLinearMap
    rw [← P.range_d3_eq_ker_d2, hrk_d3, hdim_free 2] at hrn; have := P.hm; omega
  exact Submodule.eq_of_le_of_finrank_eq hle (hrk_d2.trans hker_d1.symm)

/-- Augmentation chain map `quatComplex ⟶ single₀ (trivial 𝔽₂ Q 𝔽₂)`. -/
def quatResolutionπ :
    P.quatComplex ⟶ (ChainComplex.single₀ (Rep (ZMod 2) Q)).obj (Rep.trivial (ZMod 2) Q (ZMod 2)) :=
  (P.quatComplex.toSingle₀Equiv _).symm ⟨quatAug Q, by
    change P.d1 ≫ quatAug Q = 0
    exact P.d1_comp_quatAug⟩

/-- **4-Periodic Projective Resolution of `𝔽₂` over `Q_{4m}`**. -/
@[expose] def quatResolution : ProjectiveResolution (Rep.trivial (ZMod 2) Q (ZMod 2)) where
  complex := P.quatComplex
  projective n := inferInstanceAs (Projective (Rep.free (ZMod 2) Q (Fin (quatRank n))))
  π := P.quatResolutionπ
  quasiIso := {
    quasiIsoAt := fun m ↦ by
      cases m with
      | zero =>
        rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros' _ rfl rfl rfl]
        constructor
        · apply (forget₂ _ (ModuleCat (ZMod 2))).reflects_exact_of_faithful
          rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
          exact P.range_d1_eq_ker_aug
        · rw [Rep.epi_iff_surjective]
          intro c
          let c₀ : ZMod 2 := c
          refine ⟨(Finsupp.single (0 : Fin 1) (MonoidAlgebra.single (1 : Q) c₀) :
            (Rep.free (ZMod 2) Q (Fin 1)).V), ?_⟩
          change (quatAug Q).hom
            (Finsupp.single (0 : Fin 1) (MonoidAlgebra.single (1 : Q) c₀)) = c₀
          rw [quatAug_apply, Finsupp.single_eq_same]
          have hsg : MonoidAlgebra.single (1 : Q) c₀ = c₀ • ofG (1 : Q) := by
            rw [ofG_eq, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
          rw [hsg, map_smul, algAug_ofG, smul_eq_mul, mul_one]
      | succ m =>
        rw [quasiIsoAt_iff_exactAt' (hL := ChainComplex.exactAt_succ_single_obj ..),
          HomologicalComplex.exactAt_iff' _ (m + 2) (m + 1) m (by simp) (by simp)]
        apply (forget₂ _ (ModuleCat (ZMod 2))).reflects_exact_of_faithful
        rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
        have hstep : ∀ k : ℕ,
            LinearMap.range (P.quatDiff (k + 1)).hom.toLinearMap =
              LinearMap.ker (P.quatDiff k).hom.toLinearMap := fun k ↦ by
          induction k using Nat.strong_induction_on with
          | ind k ih =>
            match k with
            | 0 => exact P.range_d2_eq_ker_d1
            | 1 => exact P.range_d3_eq_ker_d2
            | 2 => exact P.range_d4_eq_ker_d3
            | 3 => exact P.range_d1_eq_ker_d4
            | r + 4 => exact ih r (by omega)
        have hd_eq : ∀ k : ℕ, P.quatComplex.d (k + 1) k = P.quatDiff k := fun k ↦
          P.quatComplex_d k
        have hf : ((P.quatComplex.sc' (m + 2) (m + 1) m).map
            (forget₂ (Rep (ZMod 2) Q) (ModuleCat (ZMod 2)))).f.hom =
            (P.quatDiff (m + 1)).hom.toLinearMap :=
          congrArg (fun φ ↦ φ.hom.toLinearMap) (hd_eq (m + 1))
        have hg : ((P.quatComplex.sc' (m + 2) (m + 1) m).map
            (forget₂ (Rep (ZMod 2) Q) (ModuleCat (ZMod 2)))).g.hom =
            (P.quatDiff m).hom.toLinearMap :=
          congrArg (fun φ ↦ φ.hom.toLinearMap) (hd_eq m)
        rw [hf, hg]
        exact hstep m }

/-! ### 4. Zero Coboundaries, Exact Cohomology Dimensions, and 4-Periodicity -/

/-- Every coboundary map on `Hom_Q(quatComplex, 𝔽₂)` vanishes identically! -/
lemma quatDiff_comp_trivial_eq_zero (n : ℕ)
    (φ : quatObj Q n ⟶ Rep.trivial (ZMod 2) Q (ZMod 2)) :
    P.quatDiff n ≫ φ = 0 := by
  have hφ_eval : ∀ {r : ℕ} (ψ : Rep.free (ZMod 2) Q (Fin r) ⟶ Rep.trivial (ZMod 2) Q (ZMod 2))
      (x : (Rep.free (ZMod 2) Q (Fin r)).V),
      ψ.hom x = ∑ k : Fin r, algAug (x k) * ψ.hom (qBas k) := fun {r} ψ x ↦ by
    have hx : x = ∑ k : Fin r, Finsupp.single k (x k) := (Finsupp.univ_sum_single x).symm
    conv_lhs => rw [hx, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    induction (x k) using MonoidAlgebra.induction_linear with
    | zero => simp
    | add u v hu hv => rw [Finsupp.single_add, map_add, hu, hv, map_add, add_mul]
    | single g c =>
      have hsmul : Finsupp.single k (MonoidAlgebra.single g c) =
          c • ((Rep.free (ZMod 2) Q (Fin r)).ρ g (qBas k)) := by
        rw [qBas_eq, show (1 : MonoidAlgebra (ZMod 2) Q) = MonoidAlgebra.single 1 1 from rfl,
          show ((Rep.free (ZMod 2) Q (Fin r)).ρ g) (Finsupp.single k (MonoidAlgebra.single 1 1)) =
            Finsupp.single k (MonoidAlgebra.single (g * 1) 1) from
            Representation.free_single_single g 1 k (1 : ZMod 2),
          mul_one, Finsupp.smul_single, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [hsmul, map_smul]
      have hcomm : ψ.hom ((Rep.free (ZMod 2) Q (Fin r)).ρ g (qBas k)) =
          (Rep.trivial (ZMod 2) Q (ZMod 2)).ρ g (ψ.hom (qBas k)) :=
        LinearMap.congr_fun (ψ.hom.isIntertwining' g) (qBas k)
      change c • ψ.hom ((Rep.free (ZMod 2) Q (Fin r)).ρ g (qBas k)) = _
      rw [hcomm]
      change c • ψ.hom (qBas k) = algAug (MonoidAlgebra.single g c) * ψ.hom (qBas k)
      have hsg : MonoidAlgebra.single g c = c • ofG g := by
        rw [ofG_eq, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [hsg, map_smul, algAug_ofG, smul_eq_mul, smul_eq_mul, mul_one]
  have hmain : ∀ k : ℕ, ∀ (ψ : quatObj Q k ⟶ Rep.trivial (ZMod 2) Q (ZMod 2)),
      P.quatDiff k ≫ ψ = 0 := fun k ↦ by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      match k with
      | 0 =>
        intro (ψ : Rep.free (ZMod 2) Q (Fin 1) ⟶ Rep.trivial (ZMod 2) Q (ZMod 2))
        apply Rep.free_ext; intro (i : Fin 2)
        change (P.d1 ≫ ψ).hom (qBas i) = 0
        rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, hφ_eval, Fin.sum_univ_one,
          P.d1_apply]
        fin_cases i <;>
          simp [qBas_eq, algAug_ofG, algAug_one, CharTwo.add_self_eq_zero]
      | 1 =>
        intro (ψ : Rep.free (ZMod 2) Q (Fin 2) ⟶ Rep.trivial (ZMod 2) Q (ZMod 2))
        apply Rep.free_ext; intro (i : Fin 2)
        change (P.d2 ≫ ψ).hom (qBas i) = 0
        rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, hφ_eval, Fin.sum_univ_two,
          P.d2_apply_0, P.d2_apply_1]
        fin_cases i <;>
          simp [qBas_eq, P.algAug_algT, algAug_ofG, algAug_one, CharTwo.add_self_eq_zero]
      | 2 =>
        intro (ψ : Rep.free (ZMod 2) Q (Fin 2) ⟶ Rep.trivial (ZMod 2) Q (ZMod 2))
        apply Rep.free_ext; intro (i : Fin 1)
        fin_cases i
        change (P.d3 ≫ ψ).hom (qBas 0) = 0
        rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, hφ_eval, Fin.sum_univ_two,
          P.d3_apply_0, P.d3_apply_1]
        simp [qBas_eq, algAug_ofG, algAug_one, CharTwo.add_self_eq_zero]
      | 3 =>
        intro (ψ : Rep.free (ZMod 2) Q (Fin 1) ⟶ Rep.trivial (ZMod 2) Q (ZMod 2))
        apply Rep.free_ext; intro (i : Fin 1)
        fin_cases i
        change (P.d4 ≫ ψ).hom (qBas 0) = 0
        rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, hφ_eval, Fin.sum_univ_one,
          P.d4_apply]
        simp [qBas_eq, P.algAug_algN]
      | r + 4 => exact ih r (by omega)
  exact hmain n φ

/-- The differential `(k + 1) → k` of `P.quatResolution.complex` equals `P.quatDiff k`. -/
@[simp] theorem quatResolution_d (k : ℕ) :
    P.quatResolution.complex.d (k + 1) k = P.quatDiff k :=
  P.quatComplex_d k

/-- The augmentation `quatAug Q` evaluates to `1` on the standard generator `qBas 0`. -/
@[simp] theorem quatAug_qBas : (quatAug Q).hom (qBas 0) = (1 : ZMod 2) := by
  rw [quatAug_apply, qBas_eq, Finsupp.single_eq_same, algAug_one]

/-- Every differential of the cochain complex `Hom_Q(P.quatResolution.complex, 𝔽₂)` vanishes. -/
theorem quatResolution_linearYoneda_d (i j : ℕ) :
    (P.quatResolution.complex.linearYonedaObj (ZMod 2)
      (Rep.trivial (ZMod 2) Q (ZMod 2))).d i j = 0 := by
  by_cases h : (ComplexShape.up ℕ).Rel i j
  · rcases h with rfl
    ext φ
    change P.quatResolution.complex.d (i + 1) i ≫ φ = 0
    rw [P.quatResolution_d i]
    exact P.quatDiff_comp_trivial_eq_zero i φ
  · exact (P.quatResolution.complex.linearYonedaObj (ZMod 2)
      (Rep.trivial (ZMod 2) Q (ZMod 2))).shape i j h

/-- The cochain complex `Hom_Q(quatComplex, 𝔽₂)` has identically zero differential, so its
`n`-th cohomology is canonically isomorphic to `Fin (quatRank n) → 𝔽₂`. -/
def quatCohomIsoFun (n : ℕ) :
    ((P.quatResolution.complex.linearYonedaObj (ZMod 2)
        (Rep.trivial (ZMod 2) Q (ZMod 2))).homology n : Type) ≃ₗ[ZMod 2]
      (Fin (quatRank n) → ZMod 2) := by
  let T := Rep.trivial (ZMod 2) Q (ZMod 2)
  let C := P.quatResolution.complex.linearYonedaObj (ZMod 2) T
  have hd_zero : ∀ i j : ℕ, C.d i j = 0 := fun i j ↦ by
    by_cases h : (ComplexShape.up ℕ).Rel i j
    · rcases h with rfl
      ext φ
      change P.quatComplex.d (i + 1) i ≫ φ = 0
      rw [P.quatComplex_d i]
      exact P.quatDiff_comp_trivial_eq_zero i φ
    · exact C.shape i j h
  have hsc : (C.sc n).g = 0 := hd_zero n ((ComplexShape.up ℕ).next n)
  have hsf : (C.sc n).f = 0 := hd_zero ((ComplexShape.up ℕ).prev n) n
  let eH : C.homology n ≅ C.X n :=
    (ShortComplex.LeftHomologyData.ofZeros (C.sc n) hsf hsc).homologyIso
  exact eH.toLinearEquiv ≪≫ₗ Rep.freeLiftLEquiv (ZMod 2) Q (Fin (quatRank n)) T

include P in
/-- **Exact Mod-`2` Cohomology Dimensions of `Q_{4m}`**:
`dim_{𝔽₂} H^n(Q; 𝔽₂) = quatRank n` (`1, 2, 2, 1, 1, 2, 2, 1, …`). -/
theorem finrank_groupCohomology_quat (n : ℕ) :
    Module.finrank (ZMod 2)
        (groupCohomology (Rep.trivial (ZMod 2) Q (ZMod 2)) n : Type) =
      quatRank n := by
  let T := Rep.trivial (ZMod 2) Q (ZMod 2)
  let e : (groupCohomology T n : Type) ≃ₗ[ZMod 2] (Fin (quatRank n) → ZMod 2) :=
    (groupCohomologyIso T n P.quatResolution).toLinearEquiv ≪≫ₗ P.quatCohomIsoFun n
  rw [e.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, Module.finrank_self, smul_eq_mul, mul_one]

end QuatPresentation

end PaperLib.Algebra.KTheory.QuillenFiniteField
