/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Regular.RegularSequence

import Mathlib.Order.Int.LeastGreatest
import TauCeti.Algebra.DirectSum.Internal
import TauCeti.LinearAlgebra.Graded.ExtendByZero
import TauCeti.RingTheory.MvPolynomial.RegularSequence
import TauCeti.RingTheory.Regular.Pair
import TauCeti.RingTheory.Regular.RegularSequence

/-!
# Permutable Weakly Regular Sequences and Graded Permutability

Sequential weak regularity of a list of ring elements on a module depends in general on the order
of its entries. This module provides two foundational permutability results for weakly regular
sequences:

1. **Subsequence characterization (Stacks Tag `07DW`)**: over any commutative ring `R` and any
   `R`-module `M`, every permutation of `rs : List R` is weakly `M`-regular if and only if every
   order-preserving sublist of `rs` is weakly `M`-regular
   (`PaperLib.CohomologicalSupport.forall_perm_isWeaklyRegular_iff_forall_sublist`).
2. **Graded permutability**: in an internally `ℕ`-graded commutative ring `R` (`GradedRing 𝒜`), any
   weakly `R`-regular sequence of homogeneous elements of strictly positive degrees remains weakly
   `R`-regular under every permutation
   (`PaperLib.CohomologicalSupport.isWeaklyRegular_of_perm_of_gradedRing`), with no Noetherian or
   finiteness hypotheses.

## Main declarations

* `PaperLib.CohomologicalSupport.forall_perm_isWeaklyRegular_iff_forall_sublist`: equivalence
  between permutation invariance and order-preserving sublist weak regularity.
* `PaperLib.CohomologicalSupport.isWeaklyRegular_of_perm_of_gradedRing`: permutation invariance of
  weakly regular positive-degree homogeneous sequences in an internally `ℕ`-graded commutative
  ring.

## References

* The Stacks Project Authors, *The Stacks Project*, Tag `07DW`,
  <https://stacks.math.columbia.edu/tag/07DW>.
* W. Bruns and J. Herzog, *Cohen–Macaulay rings*, Cambridge Studies in Advanced Mathematics 39,
  Cambridge University Press (1998), ISBN 0-521-56674-6.
* H. Matsumura, *Commutative Ring Theory*, Cambridge University Press (1987),
  ISBN 9781139171762, doi:10.1017/CBO9781139171762.
-/

universe u v

open scoped Pointwise DirectSum List

namespace PaperLib.CohomologicalSupport

open RingTheory.Sequence

section SublistCharacterization

private lemma ideal_ofList_eq_of_perm {R : Type*} [Semiring R] {rs₁ rs₂ : List R}
    (h : rs₁.Perm rs₂) : Ideal.ofList rs₁ = Ideal.ofList rs₂ :=
  congrArg Ideal.span (Set.ext fun _ ↦ h.mem_iff)

private lemma isWeaklyRegular_swap_pair_iff {R : Type u} [CommRing R] {M : Type v}
    [AddCommGroup M] [Module R M] {a b : R} (h : IsWeaklyRegular M [a, b]) :
    IsWeaklyRegular M [b, a] ↔ IsSMulRegular M b := by
  have hswap := h.isSMulRegular_quotSMulTop_pow_swap 1 1
  rw [pow_one, pow_one] at hswap
  rw [isWeaklyRegular_cons_iff, isWeaklyRegular_singleton_iff]
  exact and_iff_left hswap

private lemma isWeaklyRegular_cons_swap_iff {R : Type u} [CommRing R] {M : Type v}
    [AddCommGroup M] [Module R M] {a b : R} {v : List R} (h : IsWeaklyRegular M (a :: b :: v)) :
    IsWeaklyRegular M (b :: a :: v) ↔ IsSMulRegular M b := by
  change IsWeaklyRegular M ([a, b] ++ v) at h
  change IsWeaklyRegular M ([b, a] ++ v) ↔ IsSMulRegular M b
  rw [isWeaklyRegular_append_iff] at h ⊢
  have heq : (Ideal.ofList [b, a] • ⊤ : Submodule R M) = Ideal.ofList [a, b] • ⊤ :=
    congrArg (· • ⊤) (ideal_ofList_eq_of_perm (List.Perm.swap a b []))
  rw [(Submodule.quotEquivOfEq _ _ heq).isWeaklyRegular_congr v, and_iff_left h.2]
  exact isWeaklyRegular_swap_pair_iff h.1

private lemma exists_perm_append_of_sublist {α : Type*} {sub rs : List α} (h : sub <+ rs) :
    ∃ compl : List α, rs.Perm (sub ++ compl) := by
  induction h with
  | slnil => exact ⟨[], List.Perm.nil⟩
  | @cons _ _ a _ ih =>
    obtain ⟨compl, hperm⟩ := ih
    exact ⟨a :: compl, (hperm.cons a).trans List.perm_middle.symm⟩
  | @cons_cons _ _ a _ ih =>
    obtain ⟨compl, hperm⟩ := ih
    exact ⟨compl, hperm.cons a⟩

private lemma isWeaklyRegular_cons_of_forall_sublist_concat {R : Type u} [CommRing R]
    {M : Type v} [AddCommGroup M] [Module R M] {w : List R} {x : R}
    (h : ∀ s : List R, s <+ w ++ [x] → IsWeaklyRegular M s) :
    IsWeaklyRegular M (x :: w) := by
  induction w generalizing M with
  | nil => exact h [x] (List.Sublist.refl [x])
  | cons a w' ih =>
    have ha : IsSMulRegular M a :=
      (isWeaklyRegular_singleton_iff M a).mp
        (h [a] ((List.nil_sublist (w' ++ [x])).cons_cons a))
    have hx : IsSMulRegular M x :=
      (isWeaklyRegular_singleton_iff M x).mp
        (h [x] ((List.sublist_append_right w' [x]).cons a))
    have hquot : IsWeaklyRegular (QuotSMulTop a M) (x :: w') :=
      ih fun s hs ↦ ((isWeaklyRegular_cons_iff M a s).mp (h (a :: s) (hs.cons_cons a))).2
    have hax : IsWeaklyRegular M (a :: x :: w') :=
      (isWeaklyRegular_cons_iff M a (x :: w')).mpr ⟨ha, hquot⟩
    exact (isWeaklyRegular_cons_swap_iff hax).mpr hx

private lemma isWeaklyRegular_of_perm_of_forall_sublist_len {R : Type u} [CommRing R] :
    ∀ (n : ℕ) {M : Type v} [AddCommGroup M] [Module R M] {rs rs' : List R},
      rs.length = n →
      (∀ sub : List R, sub <+ rs → IsWeaklyRegular M sub) →
      rs.Perm rs' → IsWeaklyRegular M rs'
  | 0, M, _, _, rs, rs', hlen, _, hperm => by
    have hrs : rs = [] := List.length_eq_zero_iff.mp hlen
    subst hrs
    have hrs' : rs' = [] := List.perm_nil.mp hperm.symm
    subst hrs'
    exact IsWeaklyRegular.nil R M
  | n + 1, M, _, _, rs, rs', hlen, hsub, hperm => by
    cases rs' with
    | nil =>
      have := hperm.length_eq
      simp [hlen] at this
    | cons x t' =>
      have hx_mem : x ∈ rs := hperm.mem_iff.mpr List.mem_cons_self
      obtain ⟨u, v, rfl⟩ := List.append_of_mem hx_mem
      have hx : IsSMulRegular M x := by
        refine (isWeaklyRegular_singleton_iff M x).mp (hsub [x] ?_)
        exact ((List.nil_sublist v).cons_cons x).trans (List.sublist_append_right u (x :: v))
      have ht_perm : (u ++ v).Perm t' :=
        (List.perm_middle.symm.trans hperm).cons_inv
      have huv_len : (u ++ v).length = n := by
        simp only [List.length_append, List.length_cons] at hlen ⊢
        omega
      refine (isWeaklyRegular_cons_iff M x t').mpr ⟨hx, ?_⟩
      refine isWeaklyRegular_of_perm_of_forall_sublist_len n huv_len (fun w hw ↦ ?_) ht_perm
      obtain ⟨w₁, w₂, rfl, hw₁, hw₂⟩ := List.sublist_append_iff.mp hw
      have hxw₁ : IsWeaklyRegular M (x :: w₁) := by
        refine isWeaklyRegular_cons_of_forall_sublist_concat fun s hs ↦ hsub s (hs.trans ?_)
        exact hw₁.append ((List.nil_sublist v).cons_cons x)
      have hw₁xw₂ : IsWeaklyRegular M ((w₁ ++ [x]) ++ w₂) := by
        have hsub' : w₁ ++ x :: w₂ <+ u ++ x :: v := hw₁.append (hw₂.cons_cons x)
        simpa only [List.append_assoc, List.singleton_append] using hsub (w₁ ++ x :: w₂) hsub'
      have hperm_w₁ : (x :: w₁).Perm (w₁ ++ [x]) := by
        simpa using (List.perm_middle (l₁ := w₁) (a := x) (l₂ := [])).symm
      have heq : (Ideal.ofList (x :: w₁) • ⊤ : Submodule R M) = Ideal.ofList (w₁ ++ [x]) • ⊤ :=
        congrArg (· • ⊤) (ideal_ofList_eq_of_perm hperm_w₁)
      have hw₂_quot : IsWeaklyRegular (M ⧸ (Ideal.ofList (x :: w₁) • ⊤ : Submodule R M)) w₂ :=
        ((Submodule.quotEquivOfEq _ _ heq).isWeaklyRegular_congr w₂).mpr
          ((isWeaklyRegular_append_iff M (w₁ ++ [x]) w₂).mp hw₁xw₂).2
      have htotal : IsWeaklyRegular M (x :: (w₁ ++ w₂)) :=
        (isWeaklyRegular_append_iff M (x :: w₁) w₂).mpr ⟨hxw₁, hw₂_quot⟩
      exact ((isWeaklyRegular_cons_iff M x (w₁ ++ w₂)).mp htotal).2

/-- **Subsequence characterization of weak permutability** (Stacks Tag `07DW`): over any commutative
ring `R` and any `R`-module `M`, every permutation of `rs` is weakly `M`-regular if and only if
every order-preserving sublist of `rs` is weakly `M`-regular. -/
public theorem forall_perm_isWeaklyRegular_iff_forall_sublist {R : Type u} [CommRing R]
    (M : Type v) [AddCommGroup M] [Module R M] (rs : List R) :
    (∀ rs' : List R, rs.Perm rs' → IsWeaklyRegular M rs') ↔
      ∀ sub : List R, sub <+ rs → IsWeaklyRegular M sub := by
  refine ⟨fun h sub hsub ↦ ?_,
    fun h rs' hperm ↦ isWeaklyRegular_of_perm_of_forall_sublist_len rs.length rfl h hperm⟩
  obtain ⟨compl, hperm⟩ := exists_perm_append_of_sublist hsub
  exact ((isWeaklyRegular_append_iff M sub compl).mp (h (sub ++ compl) hperm)).1

end SublistCharacterization

section GradedPermutability

private lemma coe_decompose_smul_of_mem_graded {k : Type*} [Semiring k] {R : Type u} [CommRing R]
    [Module k R] {M : Type v} [AddCommGroup M] [Module k M] [Module R M]
    {𝒜 : ℕ → Submodule k R} {ℳ : ℤ → Submodule k M} [DirectSum.Decomposition ℳ]
    (hsmul : ∀ ⦃d : ℕ⦄ ⦃i : ℤ⦄ {r : R} {m : M}, r ∈ 𝒜 d → m ∈ ℳ i → r • m ∈ ℳ ((d : ℤ) + i))
    {d : ℕ} {r : R} (hr : r ∈ 𝒜 d) (y : M) (i : ℤ) :
    (DirectSum.decompose ℳ (r • y) i : M) = r • (DirectSum.decompose ℳ y (i - d) : M) := by
  have hshift := DirectSum.map_decompose_shift ℳ ℳ (DistribSMul.toAddMonoidHom M r)
    (fun j : ℤ ↦ (d : ℤ) + j) (add_right_injective (d : ℤ))
    (fun _ _ hx ↦ hsmul hr hx) (i - d) y
  rw [add_sub_cancel] at hshift
  exact hshift.symm

private lemma isHomogeneous_ofList_smul_top {k : Type*} [Semiring k] {R : Type u} [CommRing R]
    [Module k R] {M : Type v} [AddCommGroup M] [Module k M] [Module R M]
    (𝒜 : ℕ → Submodule k R) (ℳ : ℤ → Submodule k M) [DirectSum.Decomposition ℳ]
    (hsmul : ∀ ⦃d : ℕ⦄ ⦃i : ℤ⦄ {r : R} {m : M}, r ∈ 𝒜 d → m ∈ ℳ i → r • m ∈ ℳ ((d : ℤ) + i))
    {s : List R} (hs : ∀ r ∈ s, ∃ d : ℕ, r ∈ 𝒜 d) :
    DirectSum.SetLike.IsHomogeneous ℳ (Ideal.ofList s • (⊤ : Submodule R M)) := by
  intro i x hx
  refine Submodule.smul_induction_on hx (fun a ha y _ ↦ ?_) (fun u v hu hv ↦ ?_)
  · suffices ∀ z : M,
        (DirectSum.decompose ℳ (a • z) i : M) ∈ Ideal.ofList s • (⊤ : Submodule R M) from this y
    refine Submodule.span_induction
      (p := fun a _ ↦ ∀ z : M,
        (DirectSum.decompose ℳ (a • z) i : M) ∈ Ideal.ofList s • (⊤ : Submodule R M))
      (fun r hr z ↦ ?_) (fun _ ↦ by simp)
      (fun a₁ a₂ _ _ ih₁ ih₂ z ↦ by
        simpa only [add_smul, DirectSum.decompose_add, DirectSum.add_apply,
          AddMemClass.coe_add] using add_mem (ih₁ z) (ih₂ z))
      (fun c a _ ih z ↦ by
        rw [smul_eq_mul, mul_comm, mul_smul]
        exact ih (c • z)) ha
    obtain ⟨d, hrd⟩ := hs r hr
    rw [coe_decompose_smul_of_mem_graded hsmul hrd z i]
    exact Submodule.smul_mem_smul (Ideal.subset_span hr) Submodule.mem_top
  · simpa only [DirectSum.decompose_add, DirectSum.add_apply, AddMemClass.coe_add] using
      add_mem hu hv

private lemma torsionBy_quot_eq_bot_of_bddBelow_graded {k : Type*} [Semiring k] {R : Type u}
    [CommRing R] [Module k R] {M : Type v} [AddCommGroup M] [Module k M] [Module R M]
    {𝒜 : ℕ → Submodule k R} {ℳ : ℤ → Submodule k M} [DirectSum.Decomposition ℳ]
    (hsmul : ∀ ⦃d : ℕ⦄ ⦃i : ℤ⦄ {r : R} {m : M}, r ∈ 𝒜 d → m ∈ ℳ i → r • m ∈ ℳ ((d : ℤ) + i))
    (hb₀ : ∃ b₀ : ℤ, ∀ i < b₀, ℳ i = ⊥) {s : List R} (hs : ∀ r ∈ s, ∃ d : ℕ, r ∈ 𝒜 d)
    {a b : R} {da db : ℕ} (hda : 1 ≤ da) (ha : a ∈ 𝒜 da) (hb : b ∈ 𝒜 db)
    (hK : Submodule.torsionBy R (M ⧸ (Ideal.ofList s • ⊤ : Submodule R M)) b =
      a • Submodule.torsionBy R (M ⧸ (Ideal.ofList s • ⊤ : Submodule R M)) b) :
    Submodule.torsionBy R (M ⧸ (Ideal.ofList s • ⊤ : Submodule R M)) b = ⊥ := by
  classical
  let U : Submodule R M := Ideal.ofList s • ⊤
  let K : Submodule R (M ⧸ U) := Submodule.torsionBy R (M ⧸ U) b
  change K = ⊥
  have hU : DirectSum.SetLike.IsHomogeneous ℳ U := isHomogeneous_ofList_smul_top 𝒜 ℳ hsmul hs
  obtain ⟨b₀, hb₀⟩ := hb₀
  by_contra hne
  obtain ⟨q, hqK, hq0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective U q
  have hwU : w ∉ U := fun hw ↦ hq0 ((Submodule.Quotient.mk_eq_zero U).mpr hw)
  have hbw : b • w ∈ U := by
    have hb0 : b • (Submodule.Quotient.mk w : M ⧸ U) = 0 :=
      (Submodule.mem_torsionBy_iff (R := R) (a := b) (Submodule.Quotient.mk w : M ⧸ U)).mp hqK
    rwa [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hb0
  have hexists_comp : ∃ i : ℤ, (DirectSum.decompose ℳ w i : M) ∉ U := by
    by_contra! hall
    refine hwU ?_
    rw [← DirectSum.sum_support_decompose ℳ w]
    exact U.sum_mem fun i _ ↦ hall i
  obtain ⟨i₁, hi₁⟩ := hexists_comp
  let P : ℤ → Prop := fun i ↦ ∃ z ∈ ℳ i, z ∉ U ∧ b • z ∈ U
  have hPi₁ : P i₁ := by
    refine ⟨(DirectSum.decompose ℳ w i₁ : M), (DirectSum.decompose ℳ w i₁).property, hi₁, ?_⟩
    have hcomp := coe_decompose_smul_of_mem_graded hsmul hb w ((db : ℤ) + i₁)
    rw [add_sub_cancel_left] at hcomp
    rw [← hcomp]
    exact hU ((db : ℤ) + i₁) hbw
  have hbdd : ∃ lb : ℤ, ∀ i : ℤ, P i → lb ≤ i := by
    refine ⟨b₀, fun i ⟨z, hz, hzU, _⟩ ↦ ?_⟩
    by_contra! hlt
    rw [hb₀ i hlt, Submodule.mem_bot] at hz
    exact hzU (hz ▸ U.zero_mem)
  obtain ⟨i₀, ⟨z, hz, hzU, hbz⟩, hmin⟩ := Int.exists_least_of_bdd hbdd ⟨i₁, hPi₁⟩
  have hqzK : (Submodule.Quotient.mk z : M ⧸ U) ∈ a • K := by
    rw [← hK]
    refine (Submodule.mem_torsionBy_iff (R := R) (a := b) (Submodule.Quotient.mk z : M ⧸ U)).mpr ?_
    rwa [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  obtain ⟨qy, hqyK, haqy⟩ := (Submodule.mem_smul_pointwise_iff_exists _ a K).mp hqzK
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective U qy
  have hby : b • y ∈ U := by
    have hb0 : b • (Submodule.Quotient.mk y : M ⧸ U) = 0 :=
      (Submodule.mem_torsionBy_iff (R := R) (a := b) (Submodule.Quotient.mk y : M ⧸ U)).mp hqyK
    rwa [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hb0
  have hzay : z - a • y ∈ U := by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub,
      Submodule.Quotient.mk_smul, haqy, sub_self]
  let y' : M := (DirectSum.decompose ℳ y (i₀ - da) : M)
  have hzay' : z - a • y' ∈ U := by
    have hcomp : (DirectSum.decompose ℳ (z - a • y) i₀ : M) ∈ U := hU i₀ hzay
    have hadd : (DirectSum.decompose ℳ z i₀ : M) =
        (DirectSum.decompose ℳ (z - a • y) i₀ : M) +
          (DirectSum.decompose ℳ (a • y) i₀ : M) := by
      have h1 : z = (z - a • y) + a • y := (sub_add_cancel z (a • y)).symm
      conv_lhs => rw [h1]
      rw [DirectSum.decompose_add, DirectSum.add_apply, AddMemClass.coe_add]
    have hsub_eq : (DirectSum.decompose ℳ (z - a • y) i₀ : M) =
        (DirectSum.decompose ℳ z i₀ : M) - (DirectSum.decompose ℳ (a • y) i₀ : M) :=
      eq_sub_of_add_eq hadd.symm
    rw [hsub_eq, DirectSum.decompose_of_mem_same ℳ hz,
      coe_decompose_smul_of_mem_graded hsmul ha y i₀] at hcomp
    exact hcomp
  have hy'U : y' ∉ U := fun hyU ↦ hzU (by simpa using U.add_mem hzay' (U.smul_mem a hyU))
  have hby' : b • y' ∈ U := by
    have hcomp := coe_decompose_smul_of_mem_graded hsmul hb y ((db : ℤ) + (i₀ - da))
    rw [add_sub_cancel_left] at hcomp
    rw [← hcomp]
    exact hU ((db : ℤ) + (i₀ - da)) hby
  have hle := hmin (i₀ - da) ⟨y', (DirectSum.decompose ℳ y (i₀ - da)).property, hy'U, hby'⟩
  omega

private lemma isWeaklyRegular_of_perm_of_bddBelow_graded {k : Type*} [Semiring k] {R : Type u}
    [CommRing R] [Module k R] {M : Type v} [AddCommGroup M] [Module k M] [Module R M]
    {𝒜 : ℕ → Submodule k R} {ℳ : ℤ → Submodule k M} [DirectSum.Decomposition ℳ]
    (hsmul : ∀ ⦃d : ℕ⦄ ⦃i : ℤ⦄ {r : R} {m : M}, r ∈ 𝒜 d → m ∈ ℳ i → r • m ∈ ℳ ((d : ℤ) + i))
    (hb₀ : ∃ b₀ : ℤ, ∀ i < b₀, ℳ i = ⊥) {rs rs' : List R}
    (h : IsWeaklyRegular M rs) (hperm : rs.Perm rs')
    (hrs : ∀ r ∈ rs, ∃ d ≥ 1, r ∈ 𝒜 d) : IsWeaklyRegular M rs' :=
  h.prototype_perm hperm fun a b s hsub hK ↦ by
    obtain ⟨da, hda, ha⟩ := hrs a (hsub.subset List.mem_cons_self)
    obtain ⟨db, _, hb⟩ := hrs b (hsub.subset (List.mem_cons_of_mem a List.mem_cons_self))
    have hs : ∀ r ∈ s, ∃ d : ℕ, r ∈ 𝒜 d := fun r hr ↦ by
      obtain ⟨d, _, hrd⟩ :=
        hrs r (hsub.subset (List.mem_cons_of_mem a (List.mem_cons_of_mem b hr)))
      exact ⟨d, hrd⟩
    exact torsionBy_quot_eq_bot_of_bddBelow_graded hsmul hb₀ hs hda ha hb hK

private lemma extendByZero_smul_mem {k : Type*} [Semiring k] {R : Type u} [CommRing R]
    [Module k R] {M : Type v} [AddCommGroup M] [Module k M] [Module R M]
    {𝒜 : ℕ → Submodule k R} {ℳ' : ℕ → Submodule k M} [SetLike.GradedSMul 𝒜 ℳ']
    ⦃d : ℕ⦄ ⦃i : ℤ⦄ {r : R} {m : M} (hr : r ∈ 𝒜 d)
    (hm : m ∈ TauCeti.Graded.extendByZero ℳ' i) :
    r • m ∈ TauCeti.Graded.extendByZero ℳ' ((d : ℤ) + i) := by
  rcases lt_or_ge i 0 with hi | hi
  · rw [TauCeti.Graded.extendByZero_of_neg ℳ' hi, Submodule.mem_bot] at hm
    simp [hm]
  · lift i to ℕ using hi
    rw [TauCeti.Graded.extendByZero_natCast] at hm
    rw [← Nat.cast_add, TauCeti.Graded.extendByZero_natCast]
    exact SetLike.GradedSMul.smul_mem hr hm

/-- **Graded permutability of weakly regular sequences on internally `ℕ`-graded commutative
rings**: if `[GradedRing 𝒜]` and every entry of `rs` is homogeneous of degree `≥ 1` in `𝒜`, then
every permutation of a weakly `R`-regular sequence `rs` is weakly `R`-regular. -/
public theorem isWeaklyRegular_of_perm_of_gradedRing {k : Type*} [Semiring k] {R : Type u}
    [CommRing R] [Module k R] (𝒜 : ℕ → Submodule k R) [GradedRing 𝒜] {rs rs' : List R}
    (h : IsWeaklyRegular R rs) (hperm : rs.Perm rs')
    (hrs : ∀ r ∈ rs, ∃ d ≥ 1, r ∈ 𝒜 d) : IsWeaklyRegular R rs' := by
  let _ : DirectSum.Decomposition (TauCeti.Graded.extendByZero 𝒜) :=
    (TauCeti.Graded.isInternal_extendByZero_iff.mpr
      (DirectSum.Decomposition.isInternal 𝒜)).chooseDecomposition
  exact isWeaklyRegular_of_perm_of_bddBelow_graded (extendByZero_smul_mem (𝒜 := 𝒜) (ℳ' := 𝒜))
    ⟨0, fun _ hi ↦ TauCeti.Graded.extendByZero_of_neg 𝒜 hi⟩ h hperm hrs

end GradedPermutability

section Witnesses

example :
    Nontrivial (MvPolynomial (Fin 2) ℤ) ∧
      (∀ rs' : List (MvPolynomial (Fin 2) ℤ),
        [(MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ), MvPolynomial.X 1].Perm rs' →
          IsWeaklyRegular (MvPolynomial (Fin 2) ℤ) rs') ∧
      (∀ sub : List (MvPolynomial (Fin 2) ℤ),
        sub <+ [(MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ), MvPolynomial.X 1] →
          IsWeaklyRegular (MvPolynomial (Fin 2) ℤ) sub) := by
  let _ : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin 2) ℤ) := MvPolynomial.gradedAlgebra
  have hreg : IsWeaklyRegular (MvPolynomial (Fin 2) ℤ)
      [(MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ), MvPolynomial.X 1] := by
    simpa using MvPolynomial.isWeaklyRegular_map_X (R := ℤ) ([0, 1] : List (Fin 2)) (by decide)
  have hperm : ∀ rs' : List (MvPolynomial (Fin 2) ℤ),
      [(MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ), MvPolynomial.X 1].Perm rs' →
        IsWeaklyRegular (MvPolynomial (Fin 2) ℤ) rs' := fun rs' hp ↦ by
    refine isWeaklyRegular_of_perm_of_gradedRing
      (MvPolynomial.homogeneousSubmodule (Fin 2) ℤ) hreg hp fun r hr ↦ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨1, le_rfl, MvPolynomial.isHomogeneous_X ℤ (0 : Fin 2)⟩
    · exact ⟨1, le_rfl, MvPolynomial.isHomogeneous_X ℤ (1 : Fin 2)⟩
  refine ⟨inferInstance, hperm, ?_⟩
  exact (forall_perm_isWeaklyRegular_iff_forall_sublist (MvPolynomial (Fin 2) ℤ) _).mp hperm

end Witnesses

end PaperLib.CohomologicalSupport
