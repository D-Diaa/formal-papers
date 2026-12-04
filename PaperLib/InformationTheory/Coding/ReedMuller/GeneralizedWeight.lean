/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Coding.GeneralizedCovering.PlotkinSum
public import PaperLib.InformationTheory.GeneralizedHammingWeight.WeiDuality

import PaperLib.InformationTheory.Coding.ReedMuller.AffineAction
import PaperLib.InformationTheory.GeneralizedHammingWeight.Locality

/-!
# Generalized Hamming Weights of First-Order and Order-(m - 2) Binary Reed–Muller Codes

This module computes the generalized Hamming weights (Wei's hierarchy) of the first-order
generalized Reed–Muller codes $\mathcal{R}_q(1, m)$ over every finite field $F$
($q = \lvert F \rvert$) and, via Wei duality, the complete hierarchy of the complementary
$(m - 2)$-th order binary Reed–Muller codes $\mathcal{R}_2(m - 2, m)$ for $m \ge 2$.

## Main definitions

None (all results characterize `TauCeti.generalizedHammingWeight` and `TauCeti.ghwFinset` on
`TauCeti.reedMullerCode`).

## Main results

* `PaperLib.ReedMuller.ghwFinset_reindex`,
  `PaperLib.ReedMuller.generalizedHammingWeight_eq_of_filter_ghwFinset`:
  coordinate-reindexing invariance of `TauCeti.ghwFinset` and order-counting characterization.
* `PaperLib.ReedMuller.finrank_reedMullerCode_one`,
  `PaperLib.ReedMuller.subcodeSupport_reedMullerCode_one`,
  `PaperLib.ReedMuller.generalizedHammingWeight_one_top`,
  `PaperLib.ReedMuller.generalizedHammingWeight_one_eq`, `PaperLib.ReedMuller.ghwFinset_one`,
  `PaperLib.ReedMuller.generalizedHammingWeight_one_binary`,
  `PaperLib.ReedMuller.generalizedHammingWeight_one_binary_top`,
  `PaperLib.ReedMuller.ghwFinset_one_binary`:
  dimension, full support, exact generalized Hamming weights, and complete weight set of
  first-order $q$-ary and binary Reed–Muller codes $\mathcal{R}_q(1, m)$.
* `PaperLib.ReedMuller.euclideanDual_reedMullerCode_sub_two_binary`,
  `PaperLib.ReedMuller.finrank_reedMullerCode_sub_two_binary`,
  `PaperLib.ReedMuller.ghwFinset_sub_two_binary`,
  `PaperLib.ReedMuller.generalizedHammingWeight_sub_two_binary_eq`,
  `PaperLib.ReedMuller.generalizedHammingWeight_sub_two_binary_two_pow_pred_sub`,
  `PaperLib.ReedMuller.generalizedHammingWeight_sub_two_binary_two_pow_pred_sub_one`,
  `PaperLib.ReedMuller.generalizedHammingWeight_sub_two_binary_two_pow_pred_sub_two_mul`,
  `PaperLib.ReedMuller.generalizedHammingWeight_two_four_one`,
  `PaperLib.ReedMuller.generalizedHammingWeight_two_four_two`,
  `PaperLib.ReedMuller.six_le_generalizedHammingWeight_two_four_two`: Euclidean duality, dimension,
  weight set, closed-form hierarchy, and explicit boundary evaluations for
  $\mathcal{R}_2(m - 2, m)$.
* `PaperLib.ReedMuller.generalizedHammingWeight_one_zmod_two_reindex`,
  `PaperLib.ReedMuller.generalizedHammingWeight_one_zmod_two_top_reindex`,
  `PaperLib.ReedMuller.ghwFinset_one_zmod_two_reindex`,
  `PaperLib.ReedMuller.ghwFinset_sub_two_zmod_two_reindex`,
  `PaperLib.ReedMuller.generalizedHammingWeight_sub_two_zmod_two_eq_reindex`,
  `PaperLib.ReedMuller.ghwFinset_reedMullerCode_zmod_two_one_three`:
  lexicographic `ZMod 2` reindexing corollaries via `PaperLib.ReedMuller.finTwoPowEquivFun` and
  concrete evaluation on $\mathcal{R}_2(1, 3)$.

## References

* V. K. Wei, *Generalized Hamming weights for linear codes*, IEEE Transactions on Information
  Theory 37(5) (1991), 1412–1418, doi:10.1109/18.133259.
* P. Heijnen and R. Pellikaan, *Generalized Hamming weights of $q$-ary Reed-Muller codes*, IEEE
  Transactions on Information Theory 44(1) (1998), 181–196, doi:10.1109/18.651015.
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland
  Mathematical Library 16, North-Holland, Amsterdam, 1977, ISBN 0-444-85193-3.
* W. C. Huffman and V. Pless, *Fundamentals of Error-Correcting Codes*, Cambridge University
  Press, Cambridge, 2003, ISBN 978-0-521-78280-7.

## Tags

coding theory, Reed-Muller code, generalized Hamming weight, Wei duality
-/

public section

open Finset Submodule TauCeti
open scoped BigOperators

namespace PaperLib

namespace ReedMuller

/-! ### 1. Coordinate reindexing and order-counting API -/

section ReindexAndOrderCounting

/-- Coordinate reindexing preserves the generalized Hamming weight set `TauCeti.ghwFinset`. -/
@[simp]
theorem ghwFinset_reindex {F ι κ : Type*} [Field F]
    (C : LinearCode F ι) (e : κ ≃ ι) :
    TauCeti.ghwFinset (TauCeti.reindex C e) = TauCeti.ghwFinset C := by
  rw [TauCeti.ghwFinset_def, TauCeti.ghwFinset_def, TauCeti.finrank_reindex]
  exact Finset.image_congr fun r _ ↦ InformationTheory.generalizedHammingWeight_reindex C e r

/-- Order-counting characterization of generalized Hamming weights: if `w ∈ ghwFinset C` and
exactly `r` elements of `ghwFinset C` are at most `w`, then `generalizedHammingWeight C r = w`. -/
theorem generalizedHammingWeight_eq_of_filter_ghwFinset {F ι : Type*} [Field F] [Finite ι]
    (C : LinearCode F ι) {r w : ℕ} (hw : w ∈ TauCeti.ghwFinset C)
    (hcard : ((TauCeti.ghwFinset C).filter (· ≤ w)).card = r) :
    TauCeti.generalizedHammingWeight C r = w := by
  rcases TauCeti.mem_ghwFinset.mp hw with ⟨i, hi1, hik, rfl⟩
  have hfilter :
      (TauCeti.ghwFinset C).filter (· ≤ TauCeti.generalizedHammingWeight C i) =
        (Finset.Icc 1 i).image (TauCeti.generalizedHammingWeight C) := by
    ext d
    simp only [Finset.mem_filter, TauCeti.mem_ghwFinset, Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨j, hj1, hjk, rfl⟩, hle⟩
      refine ⟨j, ⟨hj1, ?_⟩, rfl⟩
      by_contra hgt
      have hlt := TauCeti.generalizedHammingWeight_strictMonoOn C (by omega : i < j) hjk
      omega
    · rintro ⟨j, ⟨hj1, hji⟩, rfl⟩
      refine ⟨⟨j, hj1, hji.trans hik, rfl⟩, ?_⟩
      rcases eq_or_lt_of_le hji with rfl | hlt
      · exact le_rfl
      · exact (TauCeti.generalizedHammingWeight_strictMonoOn C hlt hik).le
  have himg_card : ((Finset.Icc 1 i).image (TauCeti.generalizedHammingWeight C)).card = i := by
    rw [Finset.card_image_of_injOn]
    · simp
    · intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_Icc] at ha hb
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exact absurd hab (TauCeti.generalizedHammingWeight_strictMonoOn C hlt (hb.2.trans hik)).ne
      · rfl
      · exact absurd hab (TauCeti.generalizedHammingWeight_strictMonoOn C hgt (ha.2.trans hik)).ne'
  rw [hfilter, himg_card] at hcard
  rw [← hcard]

end ReindexAndOrderCounting

/-! ### 2. Generalized Hamming weights of first-order Reed–Muller codes $\mathcal{R}_q(1, m)$ -/

section FirstOrderReedMuller

private lemma monomialFun_single_one {F : Type*} [CommSemiring F] {m : ℕ} (j : Fin m)
    (x : Fin m → F) :
    TauCeti.monomialFun F (Pi.single j 1) x = x j := by
  rw [TauCeti.monomialFun_apply, Finset.prod_eq_single j]
  · simp
  · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma eq_zero_or_single_one_of_sum_le_one {m : ℕ} {i : Fin m → ℕ}
    (hsum : ∑ j : Fin m, i j ≤ 1) :
    i = 0 ∨ ∃ k : Fin m, i = Pi.single k 1 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hsum with h0 | h1
  · left; ext j
    exact Nat.eq_zero_of_le_zero
      ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans h0.le)
  · right
    have hex : ∃ k : Fin m, i k ≠ 0 := by
      by_contra hall; push Not at hall
      have hzero : ∑ j : Fin m, i j = 0 := Finset.sum_eq_zero fun j _ ↦ hall j
      omega
    rcases hex with ⟨k, hk0⟩
    have hadd := Finset.add_sum_erase Finset.univ i (Finset.mem_univ k)
    have hrest : ∑ j ∈ Finset.univ.erase k, i j = 0 := by
      have : 1 ≤ i k := Nat.pos_of_ne_zero hk0; omega
    have hik_eq : i k = 1 := by omega
    refine ⟨k, funext fun j ↦ ?_⟩
    by_cases hjk : j = k
    · subst hjk; simp [hik_eq]
    · have hj0 : i j = 0 := Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩)).trans hrest.le)
      simp [Pi.single_eq_of_ne hjk, hj0]

/-- Over every finite field $F$, the first-order generalized Reed–Muller code
`TauCeti.reedMullerCode F 1 m` has dimension `m + 1`. -/
theorem finrank_reedMullerCode_one (F : Type*) [Field F] [Fintype F] (m : ℕ) :
    Module.finrank F (TauCeti.reedMullerCode F 1 m) = m + 1 := by
  rw [TauCeti.finrank_reedMullerCode]
  have hcard :
      #((TauCeti.reducedExponents (Fintype.card F) m).filter fun i ↦ (∑ j, i j : ℤ) ≤ 1) =
        #(Finset.univ : Finset (Option (Fin m))) := by
    refine (Finset.card_bij
      (fun (o : Option (Fin m)) _ ↦ Option.elim o (0 : Fin m → ℕ) fun k ↦ Pi.single k 1)
      (fun o _ ↦ ?_) (fun o₁ _ o₂ _ heq ↦ ?_) (fun i hi ↦ ?_)).symm
    · cases o with
      | none => simp [TauCeti.mem_reducedExponents_iff, Fintype.card_pos]
      | some k =>
        rw [Finset.mem_filter, TauCeti.mem_reducedExponents_iff]
        refine ⟨fun j ↦ ?_, by rw [← Nat.cast_sum]; simp⟩
        by_cases hjk : j = k
        · subst hjk; simpa using Fintype.one_lt_card
        · simp [Pi.single_eq_of_ne hjk, Fintype.card_pos]
    · cases o₁ with
      | none => cases o₂ with
        | none => rfl
        | some k₂ => exact absurd (congrFun heq k₂) (by simp)
      | some k₁ => cases o₂ with
        | none => exact absurd (congrFun heq k₁) (by simp)
        | some k₂ =>
          congr 1; by_contra hne
          exact absurd (congrFun heq k₁) (by simp [Pi.single_eq_of_ne hne])
    · rw [Finset.mem_filter, ← Nat.cast_sum] at hi
      rcases eq_zero_or_single_one_of_sum_le_one (by omega : ∑ j : Fin m, i j ≤ 1) with
        rfl | ⟨k, rfl⟩
      · exact ⟨none, Finset.mem_univ _, rfl⟩
      · exact ⟨some k, Finset.mem_univ _, rfl⟩
  rw [hcard, Finset.card_univ, Fintype.card_option, Fintype.card_fin]

/-- Over every finite field $F$, `TauCeti.reedMullerCode F 1 m` has full coordinate support
`Set.univ` (since it contains the all-ones constant codeword). -/
@[simp]
theorem subcodeSupport_reedMullerCode_one (F : Type*) [Field F] [Fintype F] (m : ℕ) :
    TauCeti.subcodeSupport (TauCeti.reedMullerCode F 1 m) = Set.univ := by
  rw [Set.eq_univ_iff_forall]
  intro x
  rw [TauCeti.mem_subcodeSupport]
  refine ⟨TauCeti.monomialFun F (0 : Fin m → ℕ), ?_, by simp⟩
  exact TauCeti.monomialFun_mem_reedMullerCode F
    (TauCeti.mem_reducedExponents_iff.mpr fun _ ↦ Fintype.card_pos) (by simp)

/-- Top generalized Hamming weight of the first-order generalized Reed–Muller code:
$d_{m + 1}(\mathcal{R}_q(1, m)) = \lvert F \rvert^m$. -/
theorem generalizedHammingWeight_one_top (F : Type*) [Field F] [Fintype F] (m : ℕ) :
    TauCeti.generalizedHammingWeight (TauCeti.reedMullerCode F 1 m) (m + 1) =
      Fintype.card F ^ m := by
  rw [← finrank_reedMullerCode_one F m,
    TauCeti.generalizedHammingWeight_finrank_eq_ncard_subcodeSupport,
    subcodeSupport_reedMullerCode_one, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_fin]

private lemma reedMullerCode_one_add_sub {F : Type*} [Field F] [Fintype F] {m : ℕ}
    {f : (Fin m → F) → F} (hf : f ∈ TauCeti.reedMullerCode F 1 m) (u v : Fin m → F) :
    f (u + v) - f u = f v - f 0 := by
  rw [TauCeti.reedMullerCode_def] at hf
  refine Submodule.span_induction (p := fun g _ ↦ g (u + v) - g u = g v - g 0)
    ?_ (by simp)
    (fun g₁ g₂ _ _ h₁ h₂ ↦ by
      simp only [Pi.add_apply]; rw [add_sub_add_comm, h₁, h₂, ← add_sub_add_comm])
    (fun c g _ hg ↦ by simp only [Pi.smul_apply, smul_eq_mul]; rw [← mul_sub, hg, mul_sub]) hf
  rintro _ ⟨i, hi, rfl⟩
  rw [Finset.mem_coe, TauCeti.mem_reducedExponentsLE_iff, ← Nat.cast_sum] at hi
  rcases eq_zero_or_single_one_of_sum_le_one (by omega : ∑ j : Fin m, i j ≤ 1) with
    rfl | ⟨k, rfl⟩
  · simp
  · simp only [monomialFun_single_one, Pi.add_apply, Pi.zero_apply]; ring

private lemma reedMullerCode_one_smul_sub {F : Type*} [Field F] [Fintype F] {m : ℕ}
    {f : (Fin m → F) → F} (hf : f ∈ TauCeti.reedMullerCode F 1 m) (c : F) (v : Fin m → F) :
    f (c • v) - f 0 = c * (f v - f 0) := by
  rw [TauCeti.reedMullerCode_def] at hf
  refine Submodule.span_induction (p := fun g _ ↦ g (c • v) - g 0 = c * (g v - g 0))
    ?_ (by simp)
    (fun g₁ g₂ _ _ h₁ h₂ ↦ by
      simp only [Pi.add_apply]; rw [add_sub_add_comm, h₁, h₂, ← mul_add, ← add_sub_add_comm])
    (fun a g _ hg ↦ by simp only [Pi.smul_apply, smul_eq_mul]; rw [← mul_sub, hg]; ring) hf
  rintro _ ⟨i, hi, rfl⟩
  rw [Finset.mem_coe, TauCeti.mem_reducedExponentsLE_iff, ← Nat.cast_sum] at hi
  rcases eq_zero_or_single_one_of_sum_le_one (by omega : ∑ j : Fin m, i j ≤ 1) with
    rfl | ⟨k, rfl⟩
  · simp
  · simp only [monomialFun_single_one, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]; ring

private def rmOneLinearPart {F : Type*} [Field F] [Fintype F] (m : ℕ) :
    TauCeti.reedMullerCode F 1 m →ₗ[F] Module.Dual F (Fin m → F) where
  toFun f :=
    { toFun := fun v ↦ f.1 v - f.1 0
      map_add' := fun u v ↦ by
        have h := reedMullerCode_one_add_sub f.2 u v
        rw [← sub_add_sub_cancel (f.1 (u + v)) (f.1 u) (f.1 0), h, add_comm]
      map_smul' := fun c v ↦ by simpa using reedMullerCode_one_smul_sub f.2 c v }
  map_add' f g := by ext v; simp [sub_add_sub_comm]
  map_smul' c f := by ext v; simp [mul_sub]

private lemma ncard_compl_subcodeSupport_le_of_le_reedMullerCode_one
    {F : Type*} [Field F] [Fintype F] {m s : ℕ} {D : LinearCode F (Fin m → F)}
    (hD : D ≤ TauCeti.reedMullerCode F 1 m) (hs : Module.finrank F D = s) :
    (TauCeti.subcodeSupport D)ᶜ.ncard ≤ Fintype.card F ^ (m - s) := by
  classical
  by_cases hne : (TauCeti.subcodeSupport D)ᶜ.Nonempty
  · -- Step 1: Pick a common zero `x₀ ∉ supp(D)` and inject `D` into `(F^m)*` via homogeneous parts.
    rcases hne with ⟨x₀, hx₀⟩
    have hx₀_van : ∀ f : D, f.1 x₀ = 0 := by
      intro f; by_contra hne0
      rw [Set.mem_compl_iff, TauCeti.mem_subcodeSupport] at hx₀
      exact hx₀ ⟨f.1, f.2, hne0⟩
    let ι : D →ₗ[F] Module.Dual F (Fin m → F) :=
      (rmOneLinearPart m).comp (Submodule.inclusion hD)
    have hι_inj : Function.Injective ι := by
      rw [injective_iff_map_eq_zero]
      intro f hf; ext v
      have hv0 : f.1 v - f.1 0 = 0 := LinearMap.congr_fun hf v
      have hx0 : f.1 x₀ - f.1 0 = 0 := LinearMap.congr_fun hf x₀
      rw [hx₀_van f, zero_sub, neg_eq_zero] at hx0
      rwa [hx0, sub_zero] at hv0
    -- Step 2: Dualize `ι` to a surjection `ψ : (Fin m → F) →ₗ[F] D*` with `(m - s)`-dim kernel.
    let ψ : (Fin m → F) →ₗ[F] Module.Dual F D :=
      ι.dualMap.comp (Module.evalEquiv F (Fin m → F)).toLinearMap
    have hrange_top : LinearMap.range ψ = ⊤ :=
      LinearMap.range_eq_top.mpr ((LinearMap.dualMap_surjective_of_injective hι_inj).comp
        (Module.evalEquiv F (Fin m → F)).surjective)
    have hker_dim : Module.finrank F (LinearMap.ker ψ) = m - s := by
      have hrn := LinearMap.finrank_range_add_finrank_ker ψ
      rw [hrange_top, finrank_top, Subspace.dual_finrank_eq, hs,
        Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
      omega
    -- Step 3: Identify `(subcodeSupport D)ᶜ` as the affine translate `x₀ + ker ψ` and count it.
    have hset : (TauCeti.subcodeSupport D)ᶜ =
        (fun v : Fin m → F ↦ x₀ + v) '' (LinearMap.ker ψ : Set (Fin m → F)) := by
      ext x
      simp only [Set.mem_compl_iff, TauCeti.mem_subcodeSupport, not_exists, not_and,
        not_not, Set.mem_image, SetLike.mem_coe, LinearMap.mem_ker]
      constructor
      · intro hx
        refine ⟨x - x₀, ?_, add_sub_cancel x₀ x⟩
        ext f
        have hlin := reedMullerCode_one_add_sub (hD f.2) x₀ (x - x₀)
        rw [add_sub_cancel, hx₀_van f, sub_zero] at hlin
        change f.1 (x - x₀) - f.1 0 = 0
        rw [← hlin, hx f.1 f.2]
      · rintro ⟨v, hv, rfl⟩ f hf
        have hv0 := reedMullerCode_one_add_sub (hD hf) x₀ v
        have hfv : f v - f 0 = 0 := LinearMap.congr_fun hv ⟨f, hf⟩
        have hx0 := hx₀_van ⟨f, hf⟩
        dsimp at hx0
        rw [hx0, sub_zero] at hv0
        rw [hv0, hfv]
    rw [hset, Set.ncard_image_of_injective _ (add_right_injective x₀), ← Nat.card_coe_set_eq]
    change Nat.card (LinearMap.ker ψ) ≤ _
    rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card, hker_dim]
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, Set.ncard_empty]
    exact Nat.zero_le _

private noncomputable def coordProjSubcode (F : Type*) [Field F] {m s : ℕ} (hsm : s ≤ m) :
    LinearCode F (Fin m → F) :=
  Submodule.span F (Set.range fun k : Fin s ↦ (fun x : Fin m → F ↦ x (Fin.castLE hsm k)))

private lemma coordProjSubcode_le_reedMullerCode_one (F : Type*) [Field F] [Fintype F]
    {m s : ℕ} (hsm : s ≤ m) :
    coordProjSubcode F hsm ≤ TauCeti.reedMullerCode F 1 m := by
  rw [coordProjSubcode, Submodule.span_le]
  rintro _ ⟨k, rfl⟩
  dsimp only
  have hmono : (fun x : Fin m → F ↦ x (Fin.castLE hsm k)) =
      TauCeti.monomialFun F (Pi.single (Fin.castLE hsm k) 1) := by
    ext x; exact (monomialFun_single_one (Fin.castLE hsm k) x).symm
  rw [hmono]
  refine TauCeti.monomialFun_mem_reedMullerCode F
    (TauCeti.mem_reducedExponents_iff.mpr fun j ↦ ?_) (by rw [← Nat.cast_sum]; simp)
  by_cases hjk : j = Fin.castLE hsm k
  · subst hjk; simpa using Fintype.one_lt_card
  · simp [Pi.single_eq_of_ne hjk, Fintype.card_pos]

private lemma finrank_coordProjSubcode (F : Type*) [Field F] {m s : ℕ} (hsm : s ≤ m) :
    Module.finrank F (coordProjSubcode F hsm) = s := by
  have hli : LinearIndependent F
      (fun k : Fin s ↦ (fun x : Fin m → F ↦ x (Fin.castLE hsm k))) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k₀
    have hev := congrFun hc (Pi.single (Fin.castLE hsm k₀) (1 : F))
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hev
    rw [Finset.sum_eq_single k₀] at hev
    · simpa using hev
    · intro k _ hkne
      simp [Pi.single_eq_of_ne (fun h ↦ hkne (Fin.castLE_injective hsm h))]
    · intro hk₀; exact absurd (Finset.mem_univ k₀) hk₀
  rw [coordProjSubcode, finrank_span_eq_card hli, Fintype.card_fin]

private lemma ncard_subcodeSupport_coordProjSubcode (F : Type*) [Field F] [Fintype F]
    {m s : ℕ} (hsm : s ≤ m) :
    (TauCeti.subcodeSupport (coordProjSubcode F hsm)).ncard =
      Fintype.card F ^ m - Fintype.card F ^ (m - s) := by
  classical
  have hcompl_iff (x : Fin m → F) :
      x ∈ (TauCeti.subcodeSupport (coordProjSubcode F hsm))ᶜ ↔
        ∀ k : Fin s, x (Fin.castLE hsm k) = 0 := by
    simp only [Set.mem_compl_iff, TauCeti.mem_subcodeSupport, not_exists, not_and, not_not]
    refine ⟨fun hx k ↦ hx _ (Submodule.subset_span ⟨k, rfl⟩), fun hx f hf ↦ ?_⟩
    rw [coordProjSubcode] at hf
    refine Submodule.span_induction ?_ rfl (fun _ _ _ _ h₁ h₂ ↦ by simp [h₁, h₂])
      (fun c _ _ hg ↦ by simp [hg]) hf
    rintro _ ⟨k, rfl⟩; exact hx k
  let e : (Fin (m - s) → F) ≃ ↥(TauCeti.subcodeSupport (coordProjSubcode F hsm))ᶜ :=
    { toFun := fun y ↦ ⟨fun j ↦ if hj : (j : ℕ) < s then 0 else y ⟨(j : ℕ) - s, by omega⟩,
        (hcompl_iff _).mpr fun k ↦ by simp [k.2]⟩
      invFun := fun x t ↦ x.1 ⟨s + t.1, by omega⟩
      left_inv := fun y ↦ by ext t; simp [show ¬ s + t.1 < s by omega]
      right_inv := fun x ↦ by
        ext j; by_cases hj : (j : ℕ) < s
        · simpa [hj] using ((hcompl_iff x.1).mp x.2 ⟨j.1, hj⟩).symm
        · simp only [hj, ↓reduceDIte]; exact congrArg x.1 (Fin.ext (by dsimp; omega)) }
  have hcompl_card : (TauCeti.subcodeSupport (coordProjSubcode F hsm))ᶜ.ncard =
      Fintype.card F ^ (m - s) := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_congr e, Nat.card_eq_fintype_card,
      Fintype.card_fun, Fintype.card_fin]
  have hsum := Set.ncard_add_ncard_compl (TauCeti.subcodeSupport (coordProjSubcode F hsm))
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, hcompl_card] at hsum
  omega

/-- Exact generalized Hamming weights of the first-order generalized Reed–Muller code
$\mathcal{R}_q(1, m)$ over any finite field $F$:
$d_s(\mathcal{R}_q(1, m)) = \lvert F \rvert^m - \lvert F \rvert^{m - s}$ for $s \le m$. -/
theorem generalizedHammingWeight_one_eq {F : Type*} [Field F] [Fintype F]
    {m s : ℕ} (hsm : s ≤ m) :
    TauCeti.generalizedHammingWeight (TauCeti.reedMullerCode F 1 m) s =
      Fintype.card F ^ m - Fintype.card F ^ (m - s) := by
  have hs_fin : s ≤ Module.finrank F (TauCeti.reedMullerCode F 1 m) := by
    rw [finrank_reedMullerCode_one]
    omega
  refine le_antisymm ?_ ?_
  · calc
      TauCeti.generalizedHammingWeight (TauCeti.reedMullerCode F 1 m) s
        ≤ (TauCeti.subcodeSupport (coordProjSubcode F hsm)).ncard :=
          TauCeti.generalizedHammingWeight_le_ncard_subcodeSupport
            (coordProjSubcode_le_reedMullerCode_one F hsm) (finrank_coordProjSubcode F hsm)
      _ = Fintype.card F ^ m - Fintype.card F ^ (m - s) :=
          ncard_subcodeSupport_coordProjSubcode F hsm
  · rw [TauCeti.le_generalizedHammingWeight_iff hs_fin]
    intro D hDC hDr
    have hcompl := ncard_compl_subcodeSupport_le_of_le_reedMullerCode_one hDC hDr
    have hsum := Set.ncard_add_ncard_compl (TauCeti.subcodeSupport D)
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin] at hsum
    omega

/-- Complete generalized Hamming weight set of the first-order generalized Reed–Muller code
$\mathcal{R}_q(1, m)$ over any finite field $F$. -/
theorem ghwFinset_one (F : Type*) [Field F] [Fintype F] (m : ℕ) :
    TauCeti.ghwFinset (TauCeti.reedMullerCode F 1 m) =
      insert (Fintype.card F ^ m)
        ((Finset.Icc 1 m).image fun s ↦ Fintype.card F ^ m - Fintype.card F ^ (m - s)) := by
  rw [TauCeti.ghwFinset_def, finrank_reedMullerCode_one]
  ext d
  simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨s, ⟨hs1, hsm1⟩, rfl⟩
    rcases eq_or_lt_of_le hsm1 with rfl | hlt
    · exact Or.inl (generalizedHammingWeight_one_top F m)
    · exact Or.inr ⟨s, ⟨hs1, Nat.lt_succ_iff.mp hlt⟩,
        (generalizedHammingWeight_one_eq (Nat.lt_succ_iff.mp hlt)).symm⟩
  · rintro (rfl | ⟨s, ⟨_, hsm⟩, rfl⟩)
    · exact ⟨m + 1, ⟨by omega, le_rfl⟩, generalizedHammingWeight_one_top F m⟩
    · exact ⟨s, ⟨by omega, by omega⟩, generalizedHammingWeight_one_eq hsm⟩

/-- **First-order binary Reed–Muller GHWs**: when $\lvert F \rvert = 2$ and $1 \le s \le m$,
$d_s(\mathcal{R}_2(1, m)) = 2^m - 2^{m - s}$. -/
theorem generalizedHammingWeight_one_binary {F : Type*} [Field F] [Fintype F]
    (hF : Fintype.card F = 2) {m s : ℕ} (_hs1 : 1 ≤ s) (hsm : s ≤ m) :
    TauCeti.generalizedHammingWeight (TauCeti.reedMullerCode F 1 m) s =
      2 ^ m - 2 ^ (m - s) := by
  rw [generalizedHammingWeight_one_eq hsm, hF]

/-- **Top GHW of first-order binary Reed–Muller codes**: when $\lvert F \rvert = 2$,
$d_{m + 1}(\mathcal{R}_2(1, m)) = 2^m$. -/
theorem generalizedHammingWeight_one_binary_top {F : Type*} [Field F] [Fintype F]
    (hF : Fintype.card F = 2) (m : ℕ) :
    TauCeti.generalizedHammingWeight (TauCeti.reedMullerCode F 1 m) (m + 1) = 2 ^ m := by
  rw [generalizedHammingWeight_one_top F m, hF]

/-- **Complete GHW set of first-order binary Reed–Muller codes**: when $\lvert F \rvert = 2$,
`TauCeti.ghwFinset (TauCeti.reedMullerCode F 1 m)` equals
`insert (2 ^ m) ((Finset.Icc 1 m).image fun s ↦ 2 ^ m - 2 ^ (m - s))`. -/
theorem ghwFinset_one_binary {F : Type*} [Field F] [Fintype F]
    (hF : Fintype.card F = 2) (m : ℕ) :
    TauCeti.ghwFinset (TauCeti.reedMullerCode F 1 m) =
      insert (2 ^ m) ((Finset.Icc 1 m).image fun s ↦ 2 ^ m - 2 ^ (m - s)) := by
  rw [ghwFinset_one F m, hF]

end FirstOrderReedMuller

/-! ### 3. Generalized Hamming weights of $\mathcal{R}_2(m - 2, m)$ via Wei duality -/

section SubTwoReedMuller

/-- For $\lvert F \rvert = 2$ and $m \ge 2$, the Euclidean dual of
`TauCeti.reedMullerCode F ((m - 2 : ℕ) : ℤ) m` is `TauCeti.reedMullerCode F 1 m`. -/
theorem euclideanDual_reedMullerCode_sub_two_binary {F : Type*} [Field F] [Fintype F]
    (hF : Fintype.card F = 2) {m : ℕ} (hm : 2 ≤ m) :
    Submodule.euclideanDual (TauCeti.reedMullerCode F ((m - 2 : ℕ) : ℤ) m) =
      TauCeti.reedMullerCode F 1 m := by
  rw [TauCeti.euclideanDual_reedMullerCode, hF]
  congr 2
  omega

/-- For $\lvert F \rvert = 2$ and $m \ge 2$, the dimension of
`TauCeti.reedMullerCode F ((m - 2 : ℕ) : ℤ) m` is $2^m - (m + 1)$. -/
theorem finrank_reedMullerCode_sub_two_binary {F : Type*} [Field F] [Fintype F]
    (hF : Fintype.card F = 2) {m : ℕ} (hm : 2 ≤ m) :
    Module.finrank F (TauCeti.reedMullerCode F ((m - 2 : ℕ) : ℤ) m) = 2 ^ m - (m + 1) := by
  have hsum := Submodule.finrank_add_finrank_euclideanDual
    (TauCeti.reedMullerCode F ((m - 2 : ℕ) : ℤ) m)
  rw [euclideanDual_reedMullerCode_sub_two_binary hF hm, finrank_reedMullerCode_one,
    Fintype.card_fun, Fintype.card_fin, hF] at hsum
  omega

/-- **Complete GHW set of $\mathcal{R}_2(m - 2, m)$ via Wei duality**: for $\lvert F \rvert = 2$
and $m \ge 2$,
`TauCeti.ghwFinset (TauCeti.reedMullerCode F ((m - 2 : ℕ) : ℤ) m)` equals
`Finset.Icc 1 (2 ^ m) \ insert 1 ((Finset.Icc 1 m).image fun s ↦ 2 ^ (m - s) + 1)`. -/
theorem ghwFinset_sub_two_binary {F : Type*} [Field F] [Fintype F]
    (hF : Fintype.card F = 2) {m : ℕ} (hm : 2 ≤ m) :
    TauCeti.ghwFinset (TauCeti.reedMullerCode F ((m - 2 : ℕ) : ℤ) m) =
      Finset.Icc 1 (2 ^ m) \ (insert 1 ((Finset.Icc 1 m).image fun s ↦ 2 ^ (m - s) + 1)) := by
  rw [TauCeti.ghwFinset_eq_sdiff_image_euclideanDual,
    euclideanDual_reedMullerCode_sub_two_binary hF hm, ghwFinset_one_binary hF m]
  have hcard : Fintype.card (Fin m → F) = 2 ^ m := by
    rw [Fintype.card_fun, Fintype.card_fin, hF]
  rw [hcard, Finset.image_insert]
  have htop : 2 ^ m + 1 - 2 ^ m = 1 := by omega
  rw [htop]
  congr 2
  ext x
  simp only [Finset.mem_image, Finset.mem_Icc]
  have hdiff : ∀ s, 2 ^ m + 1 - (2 ^ m - 2 ^ (m - s)) = 2 ^ (m - s) + 1 := fun s ↦ by
    have hpow : 2 ^ (m - s) ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (Nat.sub_le m s)
    rw [add_comm (2 ^ m) 1, Nat.add_sub_assoc (Nat.sub_le _ _), Nat.sub_sub_self hpow, add_comm]
  constructor
  · rintro ⟨_, ⟨s, ⟨hs1, hsm⟩, rfl⟩, rfl⟩
    exact ⟨s, ⟨hs1, hsm⟩, (hdiff s).symm⟩
  · rintro ⟨s, ⟨hs1, hsm⟩, rfl⟩
    exact ⟨2 ^ m - 2 ^ (m - s), ⟨s, ⟨hs1, hsm⟩, rfl⟩, hdiff s⟩

private lemma image_two_pow_sub_eq_range (m : ℕ) :
    ((Finset.Icc 1 m).image fun s ↦ 2 ^ (m - s) + 1) =
      (Finset.range m).image fun k ↦ 2 ^ k + 1 := by
  ext x
  simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_range]
  constructor
  · rintro ⟨s, ⟨hs1, hsm⟩, rfl⟩
    exact ⟨m - s, by omega, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨m - k, ⟨by omega, by omega⟩, by rw [show m - (m - k) = k by omega]⟩

private lemma add_two_le_two_pow_succ {t : ℕ} (ht : 1 ≤ t) : t + 2 ≤ 2 ^ (t + 1) := by
  induction t with
  | zero => omega
  | succ t ih =>
    rcases Nat.eq_zero_or_pos t with rfl | ht_pos
    · norm_num
    · have := ih ht_pos; rw [pow_succ']; omega

private lemma le_two_pow (t : ℕ) : t ≤ 2 ^ t := by
  induction t with
  | zero => simp
  | succ t ih => have := Nat.one_le_pow t 2 (by omega); rw [pow_succ']; omega

/-- **Closed-form generalized Hamming weights of $\mathcal{R}_2(m - 2, m)$**: for
$\lvert F \rvert = 2$, $m \ge 2$, $1 \le t \le m - 1$, and $2^t - t \le r \le 2^{t + 1} - (t + 2)$,
$d_r(\mathcal{R}_2(m - 2, m)) = r + t + 2$. -/
theorem generalizedHammingWeight_sub_two_binary_eq {F : Type*} [Field F] [Fintype F]
    (hF : Fintype.card F = 2) {m t r : ℕ} (hm : 2 ≤ m) (ht1 : 1 ≤ t) (htm : t ≤ m - 1)
    (hr1 : 2 ^ t - t ≤ r) (hr2 : r ≤ 2 ^ (t + 1) - (t + 2)) :
    TauCeti.generalizedHammingWeight (TauCeti.reedMullerCode F ((m - 2 : ℕ) : ℤ) m) r =
      r + t + 2 := by
  -- Step 1: Bound the candidate weight `w := r + t + 2` within `[4, 2^m]`.
  let w : ℕ := r + t + 2
  let G : Finset ℕ := insert 1 ((Finset.range m).image fun k ↦ 2 ^ k + 1)
  have ht_le : t ≤ 2 ^ t := le_two_pow t
  have ht2_le : t + 2 ≤ 2 ^ (t + 1) := add_two_le_two_pow_succ ht1
  have hw_low : 2 ^ t + 2 ≤ w := by omega
  have hw_high : w ≤ 2 ^ (t + 1) := by omega
  have hw_top : w ≤ 2 ^ m := hw_high.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hw_ge_four : 4 ≤ w := calc
    4 = 2 ^ 1 + 2 := by norm_num
    _ ≤ 2 ^ t + 2 := Nat.add_le_add_right (Nat.pow_le_pow_right (by omega) ht1) 2
    _ ≤ w := hw_low
  -- Step 2: Verify `w ∉ G`, so `w` belongs to `ghwFinset (R_2(m - 2, m)) = [1, 2^m] \ G`.
  have hw_not_mem : w ∉ G := by
    simp only [G, Finset.mem_insert, Finset.mem_image, Finset.mem_range, not_or, not_exists,
      not_and]
    refine ⟨by omega, fun k _ hkeq ↦ ?_⟩
    rcases le_or_gt k t with hkt | htk
    · have hpow : 2 ^ k ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) hkt; omega
    · have hpow : 2 ^ (t + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) htk; omega
  have hghw : TauCeti.ghwFinset (TauCeti.reedMullerCode F ((m - 2 : ℕ) : ℤ) m) =
      Finset.Icc 1 (2 ^ m) \ G := by
    rw [ghwFinset_sub_two_binary hF hm, image_two_pow_sub_eq_range]
  have hw_mem : w ∈ TauCeti.ghwFinset (TauCeti.reedMullerCode F ((m - 2 : ℕ) : ℤ) m) := by
    rw [hghw, Finset.mem_sdiff, Finset.mem_Icc]
    exact ⟨⟨by omega, hw_top⟩, hw_not_mem⟩
  -- Step 3: Count the `t + 2` dual gaps in `G` at most `w`, hence `r` weights at most `w`.
  have hG_filter : G.filter (· ≤ w) =
      insert 1 ((Finset.range (t + 1)).image fun k ↦ 2 ^ k + 1) := by
    ext x
    simp only [G, Finset.mem_filter, Finset.mem_insert, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨rfl | ⟨k, _hk, rfl⟩, hxw⟩
      · exact Or.inl rfl
      · right
        refine ⟨k, ?_, rfl⟩
        by_contra hnot
        have hpow : 2 ^ (t + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
        omega
    · rintro (rfl | ⟨k, hk, rfl⟩)
      · exact ⟨Or.inl rfl, by omega⟩
      · have hpow : 2 ^ k ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) (Nat.lt_succ_iff.mp hk)
        exact ⟨Or.inr ⟨k, by omega, rfl⟩, by omega⟩
  have hG_card : (G.filter (· ≤ w)).card = t + 2 := by
    rw [hG_filter, Finset.card_insert_of_notMem]
    · rw [Finset.card_image_of_injective]
      · simp
      · intro a b hab
        dsimp only at hab
        exact Nat.pow_right_injective (by norm_num : 1 < 2) (by omega : 2 ^ a = 2 ^ b)
    · simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and]
      intro k _ hk
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by omega)
      omega
  have hfilter_eq : (TauCeti.ghwFinset (TauCeti.reedMullerCode F ((m - 2 : ℕ) : ℤ) m)).filter
      (· ≤ w) = Finset.Icc 1 w \ (G.filter (· ≤ w)) := by
    rw [hghw]
    ext x
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_Icc]
    exact ⟨fun ⟨⟨⟨hx1, _⟩, hxG⟩, hxw⟩ ↦ ⟨⟨hx1, hxw⟩, fun h ↦ hxG h.1⟩,
      fun ⟨⟨hx1, hxw⟩, hxG⟩ ↦ ⟨⟨⟨hx1, hxw.trans hw_top⟩, fun hx_in ↦ hxG ⟨hx_in, hxw⟩⟩, hxw⟩⟩
  have hsub : G.filter (· ≤ w) ⊆ Finset.Icc 1 w := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [Finset.mem_Icc]
    refine ⟨?_, hx.2⟩
    rcases Finset.mem_insert.mp hx.1 with rfl | hx_img
    · exact le_rfl
    · rcases Finset.mem_image.mp hx_img with ⟨k, _, rfl⟩
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by omega)
      omega
  have hcard : ((TauCeti.ghwFinset (TauCeti.reedMullerCode F ((m - 2 : ℕ) : ℤ) m)).filter
      (· ≤ w)).card = r := by
    rw [hfilter_eq, Finset.card_sdiff_of_subset hsub, hG_card, Nat.card_Icc]
    omega
  exact generalizedHammingWeight_eq_of_filter_ghwFinset _ hw_mem hcard

private lemma add_two_le_two_pow_sub_two {m : ℕ} (hm : 5 ≤ m) : m + 2 ≤ 2 ^ (m - 2) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases (by omega : m = 4 ∨ 5 ≤ m) with rfl | hm5
    · norm_num
    · have ih' := ih hm5
      rw [show m + 1 - 2 = (m - 2) + 1 by omega, pow_succ']; omega

private lemma le_two_pow_pred {m : ℕ} (hm : 1 ≤ m) : m ≤ 2 ^ (m - 1) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · norm_num
    · have ih' := ih hm_pos
      have h1 : 1 ≤ 2 ^ (m - 1) := Nat.one_le_pow _ _ (by omega)
      rw [Nat.add_sub_cancel, show m = (m - 1) + 1 by omega, pow_succ']
      omega

/-- Exact GHW evaluation for $\mathcal{R}_2(m - 2, m)$ at index $r = 2^{m - 1} - m$ ($m \ge 3$):
$d_{2^{m - 1} - m}(\mathcal{R}_2(m - 2, m)) = 2^{m - 1}$. -/
theorem generalizedHammingWeight_sub_two_binary_two_pow_pred_sub {F : Type*} [Field F] [Fintype F]
    (hF : Fintype.card F = 2) {m : ℕ} (hm : 3 ≤ m) :
    TauCeti.generalizedHammingWeight (TauCeti.reedMullerCode F ((m - 2 : ℕ) : ℤ) m)
      (2 ^ (m - 1) - m) = 2 ^ (m - 1) := by
  have hpow : 2 ^ (m - 1) = 2 * 2 ^ (m - 2) := by
    rw [show m - 1 = (m - 2) + 1 by omega, pow_succ']
  have h2 : 2 ≤ 2 ^ (m - 2) := by
    simpa using Nat.pow_le_pow_right (n := 2) (by omega) (show 1 ≤ m - 2 by omega)
  have hm_le : m ≤ 2 ^ (m - 1) := le_two_pow_pred (by omega)
  have heq := generalizedHammingWeight_sub_two_binary_eq hF (m := m) (t := m - 2)
    (r := 2 ^ (m - 1) - m) (by omega) (by omega) (by omega) (by omega)
    (by rw [show m - 2 + 1 = m - 1 by omega, show m - 2 + 2 = m by omega])
  omega

/-- Exact GHW evaluation for $\mathcal{R}_2(m - 2, m)$ at index $r = 2^{m - 1} - 1$ ($m \ge 3$):
$d_{2^{m - 1} - 1}(\mathcal{R}_2(m - 2, m)) = 2^{m - 1} + m$. -/
theorem generalizedHammingWeight_sub_two_binary_two_pow_pred_sub_one
    {F : Type*} [Field F] [Fintype F] (hF : Fintype.card F = 2) {m : ℕ} (hm : 3 ≤ m) :
    TauCeti.generalizedHammingWeight (TauCeti.reedMullerCode F ((m - 2 : ℕ) : ℤ) m)
      (2 ^ (m - 1) - 1) = 2 ^ (m - 1) + m := by
  have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
  have hm_le : m ≤ 2 ^ (m - 1) := le_two_pow_pred (by omega)
  have heq := generalizedHammingWeight_sub_two_binary_eq hF (m := m) (t := m - 1)
    (r := 2 ^ (m - 1) - 1) (by omega) (by omega) le_rfl (by omega)
    (by rw [show m - 1 + 1 = m by omega, show m - 1 + 2 = m + 1 by omega]; omega)
  have h1 : 1 ≤ 2 ^ (m - 1) := Nat.one_le_pow _ _ (by omega)
  omega

/-- Exact GHW evaluation for $\mathcal{R}_2(m - 2, m)$ at index $r = 2^{m - 1} - 2m$ ($m \ge 5$):
$d_{2^{m - 1} - 2m}(\mathcal{R}_2(m - 2, m)) = 2^{m - 1} - m$. -/
theorem generalizedHammingWeight_sub_two_binary_two_pow_pred_sub_two_mul
    {F : Type*} [Field F] [Fintype F] (hF : Fintype.card F = 2) {m : ℕ} (hm : 5 ≤ m) :
    TauCeti.generalizedHammingWeight (TauCeti.reedMullerCode F ((m - 2 : ℕ) : ℤ) m)
      (2 ^ (m - 1) - 2 * m) = 2 ^ (m - 1) - m := by
  have hpow : 2 ^ (m - 1) = 2 * 2 ^ (m - 2) := by
    rw [show m - 1 = (m - 2) + 1 by omega, pow_succ']
  have hm2 : m + 2 ≤ 2 ^ (m - 2) := add_two_le_two_pow_sub_two hm
  have heq := generalizedHammingWeight_sub_two_binary_eq hF (m := m) (t := m - 2)
    (r := 2 ^ (m - 1) - 2 * m) (by omega) (by omega) (by omega) (by omega)
    (by rw [show m - 2 + 1 = m - 1 by omega, show m - 2 + 2 = m by omega]; omega)
  omega

/-- First generalized Hamming weight of $\mathcal{R}_2(2, 4)$: $d_1(\mathcal{R}_2(2, 4)) = 4$. -/
theorem generalizedHammingWeight_two_four_one {F : Type*} [Field F] [Fintype F]
    (hF : Fintype.card F = 2) :
    TauCeti.generalizedHammingWeight (TauCeti.reedMullerCode F 2 4) 1 = 4 := by
  simpa using generalizedHammingWeight_sub_two_binary_eq hF (m := 4) (t := 1) (r := 1)
    (by omega) (by omega) (by omega) (by omega) (by omega)

/-- Second generalized Hamming weight of $\mathcal{R}_2(2, 4)$: $d_2(\mathcal{R}_2(2, 4)) = 6$. -/
theorem generalizedHammingWeight_two_four_two {F : Type*} [Field F] [Fintype F]
    (hF : Fintype.card F = 2) :
    TauCeti.generalizedHammingWeight (TauCeti.reedMullerCode F 2 4) 2 = 6 := by
  simpa using generalizedHammingWeight_sub_two_binary_eq hF (m := 4) (t := 2) (r := 2)
    (by omega) (by omega) (by omega) (by omega) (by omega)

/-- Lower bound $6 \le d_2(\mathcal{R}_2(2, 4))$. -/
theorem six_le_generalizedHammingWeight_two_four_two {F : Type*} [Field F] [Fintype F]
    (hF : Fintype.card F = 2) :
    6 ≤ TauCeti.generalizedHammingWeight (TauCeti.reedMullerCode F 2 4) 2 :=
  (generalizedHammingWeight_two_four_two hF).ge

end SubTwoReedMuller

/-! ### 4. `ZMod 2` reindexing corollaries -/

section ZModTwoReindex

/-- First-order binary Reed–Muller GHWs over `ZMod 2` indexed on `Fin (2 ^ m)` via
`finTwoPowEquivFun`. -/
theorem generalizedHammingWeight_one_zmod_two_reindex {m s : ℕ} (hs1 : 1 ≤ s) (hsm : s ≤ m) :
    TauCeti.generalizedHammingWeight
      (TauCeti.reindex (TauCeti.reedMullerCode (ZMod 2) 1 m) (finTwoPowEquivFun m)) s =
        2 ^ m - 2 ^ (m - s) := by
  rw [InformationTheory.generalizedHammingWeight_reindex]
  exact generalizedHammingWeight_one_binary (ZMod.card 2) hs1 hsm

/-- Top first-order binary Reed–Muller GHW over `ZMod 2` indexed on `Fin (2 ^ m)` via
`finTwoPowEquivFun`. -/
theorem generalizedHammingWeight_one_zmod_two_top_reindex (m : ℕ) :
    TauCeti.generalizedHammingWeight
      (TauCeti.reindex (TauCeti.reedMullerCode (ZMod 2) 1 m) (finTwoPowEquivFun m)) (m + 1) =
        2 ^ m := by
  rw [InformationTheory.generalizedHammingWeight_reindex]
  exact generalizedHammingWeight_one_binary_top (ZMod.card 2) m

/-- Complete GHW set of $\mathcal{R}_2(1, m)$ over `ZMod 2` indexed on `Fin (2 ^ m)` via
`finTwoPowEquivFun`. -/
theorem ghwFinset_one_zmod_two_reindex (m : ℕ) :
    TauCeti.ghwFinset
      (TauCeti.reindex (TauCeti.reedMullerCode (ZMod 2) 1 m) (finTwoPowEquivFun m)) =
        insert (2 ^ m) ((Finset.Icc 1 m).image fun s ↦ 2 ^ m - 2 ^ (m - s)) := by
  rw [ghwFinset_reindex]
  exact ghwFinset_one_binary (ZMod.card 2) m

/-- Complete GHW set of $\mathcal{R}_2(m - 2, m)$ over `ZMod 2` indexed on `Fin (2 ^ m)` via
`finTwoPowEquivFun`. -/
theorem ghwFinset_sub_two_zmod_two_reindex {m : ℕ} (hm : 2 ≤ m) :
    TauCeti.ghwFinset
      (TauCeti.reindex (TauCeti.reedMullerCode (ZMod 2) ((m - 2 : ℕ) : ℤ) m)
        (finTwoPowEquivFun m)) =
      Finset.Icc 1 (2 ^ m) \ (insert 1 ((Finset.Icc 1 m).image fun s ↦ 2 ^ (m - s) + 1)) := by
  rw [ghwFinset_reindex]
  exact ghwFinset_sub_two_binary (ZMod.card 2) hm

/-- Closed-form GHWs of $\mathcal{R}_2(m - 2, m)$ over `ZMod 2` indexed on `Fin (2 ^ m)` via
`finTwoPowEquivFun`. -/
theorem generalizedHammingWeight_sub_two_zmod_two_eq_reindex {m t r : ℕ} (hm : 2 ≤ m)
    (ht1 : 1 ≤ t) (htm : t ≤ m - 1) (hr1 : 2 ^ t - t ≤ r) (hr2 : r ≤ 2 ^ (t + 1) - (t + 2)) :
    TauCeti.generalizedHammingWeight
      (TauCeti.reindex (TauCeti.reedMullerCode (ZMod 2) ((m - 2 : ℕ) : ℤ) m)
        (finTwoPowEquivFun m)) r = r + t + 2 := by
  rw [InformationTheory.generalizedHammingWeight_reindex]
  exact generalizedHammingWeight_sub_two_binary_eq (ZMod.card 2) hm ht1 htm hr1 hr2

/-- The $[8, 4, 4]_2$ self-dual code $\mathcal{R}_2(1, 3)$ has GHW set $\{4, 6, 7, 8\}$. -/
theorem ghwFinset_reedMullerCode_zmod_two_one_three :
    TauCeti.ghwFinset (TauCeti.reedMullerCode (ZMod 2) 1 3) = {4, 6, 7, 8} := by
  rw [ghwFinset_one_binary (ZMod.card 2) 3]
  decide

end ZModTwoReindex

end ReedMuller

end PaperLib
