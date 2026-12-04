/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlStableLimit

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stable `PolyExtAlg` Inverse-Limit Isomorphism to `LangFrobeniusCohomology`

This module constructs the generic degree-preserving algebra isomorphism
`stableGLCohomologyEquivLangFrob : StableGLCohomologyRing F ℓ ≃ₐ[ZMod ℓ]`
`(isDGAlgebra_langFrobDiff (ZMod ℓ) q).Cohomology`
from compatible finite-rank `PolyExtAlg` presentations of `H^*(GL_N(F); ZMod ℓ)`.

## References

* D. Quillen, *On the cohomology and $K$-theory of the general linear groups over a finite field*,
  Ann. of Math. (2) **96** (1972), 552–586, §§4–8.
-/

public noncomputable section

open Matrix
open PaperLib.Algebra.KTheory.QuillenFiniteField.PolyExteriorDga
open PaperLib.Algebra.KTheory.QuillenFiniteField.KoszulHomotopy
open scoped BigOperators DirectSum TensorProduct

namespace PaperLib.Algebra.KTheory.QuillenFiniteField

section PolyExtInverseLimit

private lemma extSign_empty_left (J : Finset ℕ+) : PolyExteriorDga.extSign ∅ J = 1 := by
  have h1 : LangFrobE2Alg.monom ℤ 0 ∅ * LangFrobE2Alg.monom ℤ 0 J =
      LangFrobE2Alg.monom ℤ 0 J := by
    rw [← LangFrobE2Alg.one_def, one_mul]
  rw [LangFrobE2Alg.monom_mul_monom, ite_eq_left (Finset.disjoint_empty_left J),
    zero_add, Finset.empty_union] at h1
  have hc := congrArg (fun x : LangFrobE2Alg ℤ ↦ x.toFinsupp (0, J)) h1
  rw [LangFrobE2Alg.toFinsupp_units_zsmul, LangFrobE2Alg.toFinsupp_monom,
    Finsupp.coe_smul, Pi.smul_apply, Finsupp.single_eq_same, Units.smul_def,
    zsmul_eq_mul, mul_one] at hc
  exact Units.ext hc

private lemma cGen_pow_eq_monom {R : Type*} [CommRing R] (a : ℕ+) (n : ℕ) :
    LangFrobE2Alg.cGen R a ^ n = LangFrobE2Alg.monom R (Finsupp.single a n) ∅ := by
  rw [← LangFrobE2Alg.polyToAlg_X, ← map_pow, MvPolynomial.X_pow_eq_monomial,
    LangFrobE2Alg.polyToAlg_monomial_one]

private lemma eGen_eq_monom {R : Type*} [CommRing R] (a : ℕ+) :
    LangFrobE2Alg.eGen R a = LangFrobE2Alg.monom R 0 {a} := by
  have h := LangFrobE2Alg.prod_sort_eGen (R := R) ({a} : Finset ℕ+)
  simpa using h

private lemma polyExt_finset_sum_coeff {R : Type*} [CommRing R] {m : ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → PolyExtAlg R m) (K : Finset (Fin m)) :
    (∑ i ∈ s, f i).coeff K = ∑ i ∈ s, (f i).coeff K := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [PolyExtAlg.zero_coeff]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, PolyExtAlg.add_coeff, ih]

private lemma cohomologyRing_one_apply_ne {G : Type} [Group G] (ℓ : ℕ) (d : ℕ) (hd : d ≠ 0) :
    (1 : groupCohomology.CohomologyRing (ZMod ℓ) G) d = 0 :=
  DirectSum.of_eq_of_ne _ _ _ hd

private lemma cohomologyRing_list_prod_hom {G : Type} [Group G] (ℓ : ℕ)
    (L : List (ℕ × groupCohomology.CohomologyRing (ZMod ℓ) G))
    (hL : ∀ p ∈ L, ∀ n, n ≠ p.1 → p.2 n = 0)
    (n : ℕ) (hn : n ≠ (L.map Prod.fst).sum) :
    (L.map Prod.snd).prod n = 0 := by
  induction L generalizing n with
  | nil =>
    simp only [List.map_nil, List.sum_nil, List.prod_nil] at hn ⊢
    exact cohomologyRing_one_apply_ne ℓ n hn
  | cons p L ih =>
    simp only [List.map_cons, List.sum_cons, List.prod_cons] at hn ⊢
    have hp := hL p List.mem_cons_self
    have htail := ih (fun q hq ↦ hL q (List.mem_cons_of_mem p hq))
    have hp_of : p.2 = DirectSum.of _ p.1 (p.2 p.1) := by
      ext m; by_cases hmp : m = p.1
      · subst hmp; rw [DirectSum.of_eq_same]
      · rw [DirectSum.of_eq_of_ne _ _ _ hmp, hp m hmp]
    have htail_of : (L.map Prod.snd).prod =
        DirectSum.of _ (L.map Prod.fst).sum
          ((L.map Prod.snd).prod (L.map Prod.fst).sum) := by
      ext m; by_cases hmt : m = (L.map Prod.fst).sum
      · subst hmt; rw [DirectSum.of_eq_same]
      · rw [DirectSum.of_eq_of_ne _ _ _ hmt, htail m hmt]
    rw [hp_of, htail_of, DirectSum.of_mul_of]
    exact DirectSum.of_eq_of_ne _ _ _ hn

private lemma finset_sort_sum_eq {α : Type*} [LinearOrder α] (S : Finset α) (g : α → ℕ) :
    ((S.sort (· ≤ ·)).map g).sum = ∑ j ∈ S, g j := by
  classical
  conv_rhs => rw [← Finset.sort_toFinset (r := (· ≤ ·)) S]
  exact (List.sum_toFinset g (S.sort_nodup (· ≤ ·))).symm

private lemma finset_prod_eq_toList_map {α M : Type*} [CommMonoid M]
    (s : Finset α) (f : α → M) :
    ∏ a ∈ s, f a = (s.toList.map f).prod := by
  rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl

private lemma finset_sum_eq_toList_map {α M : Type*} [AddCommMonoid M]
    (s : Finset α) (f : α → M) :
    ∑ a ∈ s, f a = (s.toList.map f).sum := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl

private lemma list_prod_flatMap {α M : Type*} [Monoid M] (L : List α) (f : α → List M) :
    (L.flatMap f).prod = (L.map fun a ↦ (f a).prod).prod := by
  induction L with
  | nil => simp
  | cons a L ih => simp [List.flatMap_cons, List.prod_append, ih]

private lemma list_sum_flatMap {α M : Type*} [AddCommMonoid M] (L : List α) (f : α → List M) :
    (L.flatMap f).sum = (L.map fun a ↦ (f a).sum).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [List.flatMap_cons, List.sum_append, ih]

private lemma list_eq_of_pairwise_lt {α : Type*} [LinearOrder α] :
    ∀ {L₁ L₂ : List α}, L₁.Pairwise (· < ·) → L₂.Pairwise (· < ·) →
      (∀ x, x ∈ L₁ ↔ x ∈ L₂) → L₁ = L₂
  | [], [], _, _, _ => rfl
  | [], y :: _, _, _, h => absurd ((h y).mpr List.mem_cons_self) (List.not_mem_nil)
  | x :: _, [], _, _, h => absurd ((h x).mp List.mem_cons_self) (List.not_mem_nil)
  | x :: t₁, y :: t₂, h₁, h₂, h => by
    rw [List.pairwise_cons] at h₁ h₂
    have hxy : x = y := by
      rcases lt_trichotomy x y with hlt | rfl | hgt
      · rcases List.mem_cons.mp ((h x).mp List.mem_cons_self) with rfl | hxt₂
        · exact absurd hlt (lt_irrefl _)
        · exact absurd (lt_trans hlt (h₂.1 x hxt₂)) (lt_irrefl _)
      · rfl
      · rcases List.mem_cons.mp ((h y).mpr List.mem_cons_self) with rfl | hyt₁
        · exact absurd hgt (lt_irrefl _)
        · exact absurd (lt_trans hgt (h₁.1 y hyt₁)) (lt_irrefl _)
    subst hxy
    congr 1
    refine list_eq_of_pairwise_lt h₁.2 h₂.2 fun z ↦ ?_
    have hz := h z
    simp only [List.mem_cons] at hz
    constructor
    · intro hzt₁
      exact (hz.mp (Or.inr hzt₁)).resolve_left (ne_of_gt (h₁.1 z hzt₁))
    · intro hzt₂
      exact (hz.mpr (Or.inr hzt₂)).resolve_left (ne_of_gt (h₂.1 z hzt₂))

private lemma surv_monom_zero_empty_eq_one (ℓ : ℕ) (P : ℕ+ → Prop)
    (hp : LangFrobE2Alg.monom (ZMod ℓ) 0 ∅ ∈ KoszulHomotopy.survSubalg (ZMod ℓ) P) :
    (⟨LangFrobE2Alg.monom (ZMod ℓ) 0 ∅, hp⟩ : KoszulHomotopy.survSubalg (ZMod ℓ) P) = 1 :=
  Subtype.ext LangFrobE2Alg.one_def.symm

private lemma surv_monom_insert_eq (ℓ : ℕ) (P : ℕ+ → Prop) (a : ℕ+) (J : Finset ℕ+)
    (ha : a ∉ J)
    (h1 : LangFrobE2Alg.monom (ZMod ℓ) 0 (insert a J) ∈ KoszulHomotopy.survSubalg (ZMod ℓ) P)
    (h2 : LangFrobE2Alg.eGen (ZMod ℓ) a ∈ KoszulHomotopy.survSubalg (ZMod ℓ) P)
    (h3 : LangFrobE2Alg.monom (ZMod ℓ) 0 J ∈ KoszulHomotopy.survSubalg (ZMod ℓ) P) :
    (⟨LangFrobE2Alg.monom (ZMod ℓ) 0 (insert a J), h1⟩ : KoszulHomotopy.survSubalg (ZMod ℓ) P) =
      ((PolyExteriorDga.extSign {a} J : ℤ) : ZMod ℓ) •
        (⟨LangFrobE2Alg.eGen (ZMod ℓ) a, h2⟩ * ⟨LangFrobE2Alg.monom (ZMod ℓ) 0 J, h3⟩) := by
  have hdisj : Disjoint ({a} : Finset ℕ+) J := Finset.disjoint_singleton_left.mpr ha
  have hsq : PolyExteriorDga.extSign {a} J * PolyExteriorDga.extSign {a} J = 1 := by
    rcases Int.units_eq_one_or (PolyExteriorDga.extSign {a} J) with h | h <;> simp [h]
  apply Subtype.ext
  change LangFrobE2Alg.monom (ZMod ℓ) 0 (insert a J) =
    ((PolyExteriorDga.extSign {a} J : ℤ) : ZMod ℓ) •
      (LangFrobE2Alg.eGen (ZMod ℓ) a * LangFrobE2Alg.monom (ZMod ℓ) 0 J)
  rw [eGen_eq_monom, LangFrobE2Alg.monom_mul_monom, ite_eq_left hdisj, zero_add,
    Finset.singleton_union, Int.cast_smul_eq_zsmul (ZMod ℓ), ← Units.smul_def, ← mul_smul,
    hsq, one_smul]

private lemma surv_sum_monom (ℓ : ℕ) (P : ℕ+ → Prop)
    (z : KoszulHomotopy.survSubalg (ZMod ℓ) P) :
    z = ∑ mon ∈ z.1.support.attach,
      z.1.coeff mon.1 •
        (⟨LangFrobE2Alg.monom (ZMod ℓ) mon.1.1 mon.1.2,
          KoszulHomotopy.mem_survSubalg_iff.mpr fun _ hm' ↦
            (Finset.mem_singleton.mp (LangFrobE2Alg.support_monom_subset _ _ hm')) ▸
              (KoszulHomotopy.mem_survSubalg_iff.mp z.2 mon.1 mon.2)⟩ :
          KoszulHomotopy.survSubalg (ZMod ℓ) P) := by
  apply Subtype.ext
  simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
  rw [Finset.sum_attach (f := fun mon ↦
    z.1.coeff mon • LangFrobE2Alg.monom (ZMod ℓ) mon.1 mon.2)]
  exact (LangFrobE2Alg.sum_monom_eq z.1).symm

private lemma cohomologyRing_mul_exact_deg {G : Type} [Group G] {ℓ : ℕ} {d₁ d₂ : ℕ}
    {x y : groupCohomology.CohomologyRing (ZMod ℓ) G}
    (hx : ∀ d, d ≠ d₁ → x d = 0) (hy : ∀ d, d ≠ d₂ → y d = 0)
    (d : ℕ) (hd : d ≠ d₁ + d₂) : (x * y) d = 0 := by
  have hx_of : x = DirectSum.of _ d₁ (x d₁) := by
    ext m; by_cases hm : m = d₁
    · subst hm; rw [DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ hm, hx m hm]
  have hy_of : y = DirectSum.of _ d₂ (y d₂) := by
    ext m; by_cases hm : m = d₂
    · subst hm; rw [DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ hm, hy m hm]
  rw [hx_of, hy_of, DirectSum.of_mul_of]
  exact DirectSum.of_eq_of_ne _ _ _ hd

private lemma survToPolyExt_vanish_of_ne_deg {F : Type} [Field F] (ℓ r : ℕ) [Fact ℓ.Prime]
    (hr : 1 ≤ r)
    (e : ∀ N : ℕ, PolyExtAlg (ZMod ℓ) (N / r) ≃ₐ[ZMod ℓ]
      groupCohomology.CohomologyRing (ZMod ℓ) (Matrix.GeneralLinearGroup (Fin N) F))
    (hdegX : ∀ (N : ℕ) (j : Fin (N / r)) (d : ℕ),
      d ≠ 2 * r * (j.val + 1) → (e N (PolyExtAlg.xGen j)) d = 0)
    (hdegY : ∀ (N : ℕ) (j : Fin (N / r)) (d : ℕ),
      d ≠ 2 * r * (j.val + 1) - 1 → (e N (PolyExtAlg.yGen j)) d = 0)
    (z : KoszulHomotopy.survSubalg (ZMod ℓ) (fun k : ℕ+ ↦ ¬ r ∣ (k : ℕ)))
    (N d : ℕ) (hd : ∀ m ∈ z.1.support, d ≠ PolyExteriorDga.totalDeg m) :
    (e N (survToPolyExt (ZMod ℓ) r (N / r) hr z)) d = 0 := by
  classical
  let P : ℕ+ → Prop := fun k ↦ ¬ r ∣ (k : ℕ)
  have hpoly_deg : ∀ (s : Finset ℕ+) (hs : ∀ k ∈ s, ¬ P k) (α' : ℕ+ →₀ ℕ)
      (hsupp : α'.support ⊆ s),
      ∀ d', d' ≠ PolyExteriorDga.baseDeg (α', ∅) →
        (e N (survToPolyExt (ZMod ℓ) r (N / r) hr
          ⟨LangFrobE2Alg.monom (ZMod ℓ) α' ∅,
            KoszulHomotopy.mem_survSubalg_iff.mpr fun m' hm' ↦
              (Finset.mem_singleton.mp (LangFrobE2Alg.support_monom_subset _ _ hm')) ▸
                ⟨fun k hk ↦ hs k (hsupp hk), by simp⟩⟩)) d' = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _ α' hsupp d' hd'
      have hα0 : α' = 0 := Finsupp.support_eq_empty.mp (Finset.subset_empty.mp hsupp)
      subst hα0
      rw [surv_monom_zero_empty_eq_one, map_one, map_one]
      exact cohomologyRing_one_apply_ne ℓ d' (by
        have := PolyExteriorDga.baseDeg_zero ∅; omega)
    | insert a s ha ih =>
      intro hs α' hsupp
      let α_rest := α'.erase a
      have hsupp_rest : α_rest.support ⊆ s := fun k hk ↦ by
        rw [Finsupp.support_erase, Finset.mem_erase] at hk
        exact (Finset.mem_insert.mp (hsupp hk.2)).resolve_left hk.1
      have hadd : α' = Finsupp.single a (α' a) + α_rest := by
        ext k; by_cases hka : k = a
        · subst hka; simp [α_rest]
        · simp [α_rest, hka]
      have hmul_mon : LangFrobE2Alg.monom (ZMod ℓ) α' ∅ =
          LangFrobE2Alg.cGen (ZMod ℓ) a ^ (α' a) * LangFrobE2Alg.monom (ZMod ℓ) α_rest ∅ := by
        rw [cGen_pow_eq_monom, LangFrobE2Alg.monom_mul_monom, ← hadd,
          ite_eq_left (Finset.disjoint_empty_left ∅), Finset.empty_union,
          extSign_empty_left, one_smul]
      have hc1 : LangFrobE2Alg.cGen (ZMod ℓ) a ∈ KoszulHomotopy.survSubalg (ZMod ℓ) P := by
        rw [KoszulHomotopy.mem_survSubalg_iff]; intro m' hm'
        rw [Finset.mem_singleton.mp (LangFrobE2Alg.support_cGen_subset a hm')]
        exact ⟨fun k hk ↦ (Finset.mem_singleton.mp (Finsupp.support_single_subset hk)) ▸
          hs a (Finset.mem_insert_self a s), by simp⟩
      have hca_deg : ∀ n : ℕ, ∀ d', d' ≠ 2 * (a : ℕ) * n →
          (e N (survToPolyExt (ZMod ℓ) r (N / r) hr
            ⟨LangFrobE2Alg.cGen (ZMod ℓ) a ^ n, pow_mem hc1 n⟩)) d' = 0 := by
        intro n
        induction n with
        | zero =>
          intro d' hd'
          have h1 : (⟨LangFrobE2Alg.cGen (ZMod ℓ) a ^ 0, pow_mem hc1 0⟩ :
              KoszulHomotopy.survSubalg (ZMod ℓ) P) = 1 := Subtype.ext (pow_zero _)
          rw [h1, map_one, map_one]
          exact cohomologyRing_one_apply_ne ℓ d' (by omega)
        | succ n ihn =>
          have ha_dvd : r ∣ (a : ℕ) := not_not.mp (hs a (Finset.mem_insert_self a s))
          have h1_deg : ∀ d', d' ≠ 2 * (a : ℕ) →
              (e N (survToPolyExt (ZMod ℓ) r (N / r) hr
                ⟨LangFrobE2Alg.cGen (ZMod ℓ) a, hc1⟩)) d' = 0 := by
            intro d' hd'
            have hc_eq : (⟨LangFrobE2Alg.cGen (ZMod ℓ) a, hc1⟩ :
                KoszulHomotopy.survSubalg (ZMod ℓ) P) =
                KoszulHomotopy.survSubalgEquivTensor (ZMod ℓ) P
                  (MvPolynomial.X ⟨a, hs a (Finset.mem_insert_self a s)⟩ ⊗ₜ[ZMod ℓ] 1) :=
              Subtype.ext (KoszulHomotopy.survSubalgEquivTensor_X_tmul_one P
                ⟨a, hs a (Finset.mem_insert_self a s)⟩).symm
            rw [hc_eq, survToPolyExt_X_tmul_one]
            split_ifs with hlt
            · have hmul_a : r * ((a : ℕ) / r - 1 + 1) = (a : ℕ) := by
                have hqpos : 1 ≤ (a : ℕ) / r :=
                  Nat.div_pos (Nat.le_of_dvd a.pos ha_dvd) (by omega)
                rw [Nat.sub_add_cancel hqpos, Nat.mul_div_cancel' ha_dvd]
              exact hdegX N ⟨(a : ℕ) / r - 1, hlt⟩ d' (by
                intro heq; dsimp only at heq
                have : 2 * r * ((a : ℕ) / r - 1 + 1) = 2 * (a : ℕ) := by rw [mul_assoc, hmul_a]
                omega)
            · rw [map_zero]; rfl
          have hpow_split : (⟨LangFrobE2Alg.cGen (ZMod ℓ) a ^ (n + 1), pow_mem hc1 (n + 1)⟩ :
              KoszulHomotopy.survSubalg (ZMod ℓ) P) =
              ⟨LangFrobE2Alg.cGen (ZMod ℓ) a ^ n, pow_mem hc1 n⟩ *
                ⟨LangFrobE2Alg.cGen (ZMod ℓ) a, hc1⟩ := Subtype.ext (pow_succ _ n)
          intro d' hd'
          rw [hpow_split, map_mul, map_mul]
          exact cohomologyRing_mul_exact_deg ihn h1_deg d' (by
            have : 2 * (a : ℕ) * n + 2 * (a : ℕ) = 2 * (a : ℕ) * (n + 1) := by ring
            omega)
      intro d' hd'
      have hsub_eq : ∀ hp, (⟨LangFrobE2Alg.monom (ZMod ℓ) α' ∅, hp⟩ :
          KoszulHomotopy.survSubalg (ZMod ℓ) P) =
          ⟨LangFrobE2Alg.cGen (ZMod ℓ) a ^ (α' a), pow_mem hc1 (α' a)⟩ *
          ⟨LangFrobE2Alg.monom (ZMod ℓ) α_rest ∅,
            KoszulHomotopy.mem_survSubalg_iff.mpr fun m' hm' ↦
              (Finset.mem_singleton.mp (LangFrobE2Alg.support_monom_subset _ _ hm')) ▸
                ⟨fun k hk ↦ hs k (Finset.mem_insert_of_mem (hsupp_rest hk)), by simp⟩⟩ :=
        fun _ ↦ Subtype.ext hmul_mon
      rw [hsub_eq, map_mul, map_mul]
      refine cohomologyRing_mul_exact_deg (hca_deg (α' a))
        (ih (fun k hk ↦ hs k (Finset.mem_insert_of_mem hk)) α_rest hsupp_rest) d' ?_
      have hbd : 2 * (a : ℕ) * α' a + PolyExteriorDga.baseDeg (α_rest, ∅) =
          PolyExteriorDga.baseDeg (α', ∅) := by
        conv_rhs => rw [hadd, PolyExteriorDga.baseDeg_add _ _ ∅ ∅, PolyExteriorDga.baseDeg_eq]
        rw [Finsupp.sum_single_index (by simp)]
      omega
  have hext_deg : ∀ (J : Finset ℕ+) (hJ : ∀ k ∈ J, ¬ P k),
      ∀ d', d' ≠ PolyExteriorDga.fiberDeg (0, J) →
        (e N (survToPolyExt (ZMod ℓ) r (N / r) hr
          ⟨LangFrobE2Alg.monom (ZMod ℓ) 0 J, KoszulHomotopy.mem_survSubalg_iff.mpr fun m' hm' ↦
            (Finset.mem_singleton.mp (LangFrobE2Alg.support_monom_subset _ _ hm')) ▸
              ⟨by simp, hJ⟩⟩)) d' = 0 := by
    intro J
    induction J using Finset.induction_on with
    | empty =>
      intro _ d' hd'
      rw [surv_monom_zero_empty_eq_one, map_one, map_one]
      exact cohomologyRing_one_apply_ne ℓ d' (by
        have := PolyExteriorDga.fiberDeg_empty 0; omega)
    | insert a J ha ih =>
      intro hJ d' hd'
      have he1 : LangFrobE2Alg.eGen (ZMod ℓ) a ∈ KoszulHomotopy.survSubalg (ZMod ℓ) P := by
        rw [KoszulHomotopy.mem_survSubalg_iff]; intro m' hm'
        rw [Finset.mem_singleton.mp (LangFrobE2Alg.support_eGen_subset a hm')]
        exact ⟨by simp, fun k hk ↦ (Finset.mem_singleton.mp hk) ▸
          hJ a (Finset.mem_insert_self a J)⟩
      have hJ_mem : LangFrobE2Alg.monom (ZMod ℓ) 0 J ∈ KoszulHomotopy.survSubalg (ZMod ℓ) P :=
        KoszulHomotopy.mem_survSubalg_iff.mpr fun m' hm' ↦
          (Finset.mem_singleton.mp (LangFrobE2Alg.support_monom_subset _ _ hm')) ▸
            ⟨by simp, fun k hk ↦ hJ k (Finset.mem_insert_of_mem hk)⟩
      have h1_deg : ∀ d'', d'' ≠ 2 * (a : ℕ) - 1 →
          (e N (survToPolyExt (ZMod ℓ) r (N / r) hr
            ⟨LangFrobE2Alg.eGen (ZMod ℓ) a, he1⟩)) d'' = 0 := by
        intro d'' hd''
        have ha_dvd : r ∣ (a : ℕ) := not_not.mp (hJ a (Finset.mem_insert_self a J))
        have he_eq : (⟨LangFrobE2Alg.eGen (ZMod ℓ) a, he1⟩ :
            KoszulHomotopy.survSubalg (ZMod ℓ) P) =
            KoszulHomotopy.survSubalgEquivTensor (ZMod ℓ) P
              (1 ⊗ₜ[ZMod ℓ] ExteriorAlgebra.ι (ZMod ℓ)
                (Finsupp.single ⟨a, hJ a (Finset.mem_insert_self a J)⟩ (1 : ZMod ℓ))) :=
          Subtype.ext (KoszulHomotopy.survSubalgEquivTensor_one_tmul_ι P
            ⟨a, hJ a (Finset.mem_insert_self a J)⟩).symm
        rw [he_eq, survToPolyExt_one_tmul_ι]
        split_ifs with hlt
        · have hmul_a : r * ((a : ℕ) / r - 1 + 1) = (a : ℕ) := by
            have hqpos : 1 ≤ (a : ℕ) / r :=
              Nat.div_pos (Nat.le_of_dvd a.pos ha_dvd) (by omega)
            rw [Nat.sub_add_cancel hqpos, Nat.mul_div_cancel' ha_dvd]
          exact hdegY N ⟨(a : ℕ) / r - 1, hlt⟩ d'' (by
            intro heq; dsimp only at heq
            have : 2 * r * ((a : ℕ) / r - 1 + 1) = 2 * (a : ℕ) := by rw [mul_assoc, hmul_a]
            omega)
        · rw [map_zero]; rfl
      rw [surv_monom_insert_eq ℓ P a J ha _ he1 hJ_mem, map_smul, map_smul, map_mul, map_mul,
        DirectSum.smul_apply]
      rw [cohomologyRing_mul_exact_deg h1_deg
        (ih fun k hk ↦ hJ k (Finset.mem_insert_of_mem hk)) d' (by
          have hfib : PolyExteriorDga.fiberDeg (0, insert a J) =
              (2 * (a : ℕ) - 1) + PolyExteriorDga.fiberDeg (0, J) := by
            rw [PolyExteriorDga.fiberDeg_eq, PolyExteriorDga.fiberDeg_eq, Finset.sum_insert ha]
          omega), smul_zero]
  rw [surv_sum_monom ℓ P z, map_sum, map_sum]
  change (DirectSum.component (ZMod ℓ) ℕ _ d) _ = 0
  rw [map_sum]
  refine Finset.sum_eq_zero fun mon _ ↦ ?_
  rw [map_smul, map_smul, map_smul]
  have hsurv := KoszulHomotopy.mem_survSubalg_iff.mp z.2 mon.1 mon.2
  have hsplit : ∀ hp, (⟨LangFrobE2Alg.monom (ZMod ℓ) mon.1.1 mon.1.2, hp⟩ :
      KoszulHomotopy.survSubalg (ZMod ℓ) P) =
      ⟨LangFrobE2Alg.monom (ZMod ℓ) mon.1.1 ∅,
        KoszulHomotopy.mem_survSubalg_iff.mpr fun m' hm' ↦
          (Finset.mem_singleton.mp (LangFrobE2Alg.support_monom_subset _ _ hm')) ▸
            ⟨hsurv.1, by simp⟩⟩ *
      ⟨LangFrobE2Alg.monom (ZMod ℓ) 0 mon.1.2,
        KoszulHomotopy.mem_survSubalg_iff.mpr fun m' hm' ↦
          (Finset.mem_singleton.mp (LangFrobE2Alg.support_monom_subset _ _ hm')) ▸
            ⟨by simp, hsurv.2⟩⟩ := fun _ ↦ by
    apply Subtype.ext
    change _ = LangFrobE2Alg.monom (ZMod ℓ) mon.1.1 ∅ * LangFrobE2Alg.monom (ZMod ℓ) 0 mon.1.2
    rw [LangFrobE2Alg.monom_mul_monom, ite_eq_left (Finset.disjoint_empty_left mon.1.2),
      add_zero, Finset.empty_union, extSign_empty_left, one_smul]
  rw [hsplit, map_mul, map_mul]
  change z.1.coeff mon.1 •
    ((e N (survToPolyExt (ZMod ℓ) r (N / r) hr _)) *
      (e N (survToPolyExt (ZMod ℓ) r (N / r) hr _))) d = 0
  rw [cohomologyRing_mul_exact_deg
    (hpoly_deg mon.1.1.support hsurv.1 mon.1.1 (Finset.Subset.refl _))
    (hext_deg mon.1.2 hsurv.2) d (by
      have hne := hd mon.1 mon.2
      have htot : PolyExteriorDga.totalDeg mon.1 =
          PolyExteriorDga.baseDeg (mon.1.1, ∅) + PolyExteriorDga.fiberDeg (0, mon.1.2) := by
        rw [PolyExteriorDga.totalDeg_eq, PolyExteriorDga.baseDeg_eq, PolyExteriorDga.baseDeg_eq,
          PolyExteriorDga.fiberDeg_eq, PolyExteriorDga.fiberDeg_eq]
      omega), smul_zero]

private lemma survToPolyExt_degree_bound {F : Type} [Field F] (ℓ r : ℕ) [Fact ℓ.Prime] (hr : 1 ≤ r)
    (e : ∀ N : ℕ, PolyExtAlg (ZMod ℓ) (N / r) ≃ₐ[ZMod ℓ]
      groupCohomology.CohomologyRing (ZMod ℓ) (Matrix.GeneralLinearGroup (Fin N) F))
    (hdegX : ∀ (N : ℕ) (j : Fin (N / r)) (d : ℕ),
      d ≠ 2 * r * (j.val + 1) → (e N (PolyExtAlg.xGen j)) d = 0)
    (hdegY : ∀ (N : ℕ) (j : Fin (N / r)) (d : ℕ),
      d ≠ 2 * r * (j.val + 1) - 1 → (e N (PolyExtAlg.yGen j)) d = 0)
    (z : KoszulHomotopy.survSubalg (ZMod ℓ) (fun k : ℕ+ ↦ ¬ r ∣ (k : ℕ))) (D : ℕ)
    (hD : ∀ m ∈ z.1.support, PolyExteriorDga.totalDeg m ≤ D)
    (N d : ℕ) (hd : D < d) :
    (e N (survToPolyExt (ZMod ℓ) r (N / r) hr z)) d = 0 :=
  survToPolyExt_vanish_of_ne_deg ℓ r hr e hdegX hdegY z N d fun m hm ↦ by
    have := hD m hm; omega

private lemma survToPolyExt_roundtrip_of_le (ℓ r m : ℕ) (hr : 1 ≤ r)
    (z : KoszulHomotopy.survSubalg (ZMod ℓ) (fun k : ℕ+ ↦ ¬ r ∣ (k : ℕ)))
    (hm : ∀ mon ∈ z.1.support,
      (∀ k ∈ mon.1.support, (k : ℕ) < m) ∧ (∀ k ∈ mon.2, (k : ℕ) < m)) :
    polyExtToSurv (ZMod ℓ) r m hr (survToPolyExt (ZMod ℓ) r m hr z) = z := by
  classical
  let P : ℕ+ → Prop := fun k ↦ ¬ r ∣ (k : ℕ)
  let fRound := (polyExtToSurv (ZMod ℓ) r m hr).comp (survToPolyExt (ZMod ℓ) r m hr)
  have hc_id : ∀ (k : ℕ+) (hk : ¬ P k) (_hklt : (k : ℕ) < m),
      fRound (KoszulHomotopy.survSubalgEquivTensor (ZMod ℓ) P
        (MvPolynomial.X ⟨k, hk⟩ ⊗ₜ[ZMod ℓ] 1)) =
        KoszulHomotopy.survSubalgEquivTensor (ZMod ℓ) P
          (MvPolynomial.X ⟨k, hk⟩ ⊗ₜ[ZMod ℓ] 1) := by
    intro k hk hklt
    have hdvd : r ∣ (k : ℕ) := not_not.mp hk
    have hlt : (k : ℕ) / r - 1 < m := by
      have : (k : ℕ) / r ≤ (k : ℕ) := Nat.div_le_self _ _
      omega
    dsimp only [fRound, AlgHom.comp_apply]
    rw [survToPolyExt_X_tmul_one, dite_eq_left hlt]
    apply Subtype.ext
    have hL : (polyExtToSurv (ZMod ℓ) r m hr (PolyExtAlg.xGen ⟨(k : ℕ) / r - 1, hlt⟩)).1 =
        LangFrobE2Alg.cGen (ZMod ℓ) k := by
      rw [polyExtToSurv_xGen]
      congr 1; apply Subtype.ext
      change ((k : ℕ) / r - 1 + 1) * r = (k : ℕ)
      have hqpos : 1 ≤ (k : ℕ) / r := Nat.div_pos (Nat.le_of_dvd k.pos hdvd) (by omega)
      rw [Nat.sub_add_cancel hqpos, Nat.div_mul_cancel hdvd]
    have hR : (KoszulHomotopy.survSubalgEquivTensor (ZMod ℓ) P
        (MvPolynomial.X ⟨k, hk⟩ ⊗ₜ[ZMod ℓ] 1)).1 = LangFrobE2Alg.cGen (ZMod ℓ) k :=
      KoszulHomotopy.survSubalgEquivTensor_X_tmul_one P ⟨k, hk⟩
    exact hL.trans hR.symm
  have he_id : ∀ (k : ℕ+) (hk : ¬ P k) (_hklt : (k : ℕ) < m),
      fRound (KoszulHomotopy.survSubalgEquivTensor (ZMod ℓ) P
        (1 ⊗ₜ[ZMod ℓ] ExteriorAlgebra.ι (ZMod ℓ) (Finsupp.single ⟨k, hk⟩ 1))) =
        KoszulHomotopy.survSubalgEquivTensor (ZMod ℓ) P
          (1 ⊗ₜ[ZMod ℓ] ExteriorAlgebra.ι (ZMod ℓ) (Finsupp.single ⟨k, hk⟩ 1)) := by
    intro k hk hklt
    have hdvd : r ∣ (k : ℕ) := not_not.mp hk
    have hlt : (k : ℕ) / r - 1 < m := by
      have : (k : ℕ) / r ≤ (k : ℕ) := Nat.div_le_self _ _
      omega
    dsimp only [fRound, AlgHom.comp_apply]
    rw [survToPolyExt_one_tmul_ι, dite_eq_left hlt]
    apply Subtype.ext
    have hL : (polyExtToSurv (ZMod ℓ) r m hr (PolyExtAlg.yGen ⟨(k : ℕ) / r - 1, hlt⟩)).1 =
        LangFrobE2Alg.eGen (ZMod ℓ) k := by
      rw [polyExtToSurv_yGen]
      congr 1; apply Subtype.ext
      change ((k : ℕ) / r - 1 + 1) * r = (k : ℕ)
      have hqpos : 1 ≤ (k : ℕ) / r := Nat.div_pos (Nat.le_of_dvd k.pos hdvd) (by omega)
      rw [Nat.sub_add_cancel hqpos, Nat.div_mul_cancel hdvd]
    have hR : (KoszulHomotopy.survSubalgEquivTensor (ZMod ℓ) P
        (1 ⊗ₜ[ZMod ℓ] ExteriorAlgebra.ι (ZMod ℓ) (Finsupp.single ⟨k, hk⟩ 1))).1 =
        LangFrobE2Alg.eGen (ZMod ℓ) k :=
      KoszulHomotopy.survSubalgEquivTensor_one_tmul_ι P ⟨k, hk⟩
    exact hL.trans hR.symm
  have hpoly_r : ∀ (s : Finset ℕ+) (_hs : ∀ k ∈ s, ¬ P k) (_hsle : ∀ k ∈ s, (k : ℕ) < m)
      (α' : ℕ+ →₀ ℕ) (_hsupp : α'.support ⊆ s)
      (hp : LangFrobE2Alg.monom (ZMod ℓ) α' ∅ ∈ KoszulHomotopy.survSubalg (ZMod ℓ) P),
      fRound ⟨LangFrobE2Alg.monom (ZMod ℓ) α' ∅, hp⟩ =
        ⟨LangFrobE2Alg.monom (ZMod ℓ) α' ∅, hp⟩ := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _ _ α' hsupp hp
      have hα0 : α' = 0 := Finsupp.support_eq_empty.mp (Finset.subset_empty.mp hsupp)
      subst hα0
      rw [surv_monom_zero_empty_eq_one, map_one]
    | insert a s ha ih =>
      intro hs hsle α' hsupp hp
      let α_rest := α'.erase a
      have hsupp_rest : α_rest.support ⊆ s := fun k hk ↦ by
        rw [Finsupp.support_erase, Finset.mem_erase] at hk
        exact (Finset.mem_insert.mp (hsupp hk.2)).resolve_left hk.1
      have hadd : α' = Finsupp.single a (α' a) + α_rest := by
        ext k; by_cases hka : k = a
        · subst hka; simp [α_rest]
        · simp [α_rest, hka]
      have hmul_mon : LangFrobE2Alg.monom (ZMod ℓ) α' ∅ =
          LangFrobE2Alg.cGen (ZMod ℓ) a ^ (α' a) * LangFrobE2Alg.monom (ZMod ℓ) α_rest ∅ := by
        rw [cGen_pow_eq_monom, LangFrobE2Alg.monom_mul_monom, ← hadd,
          ite_eq_left (Finset.disjoint_empty_left ∅), Finset.empty_union,
          extSign_empty_left, one_smul]
      have hc1 : LangFrobE2Alg.cGen (ZMod ℓ) a ∈ KoszulHomotopy.survSubalg (ZMod ℓ) P := by
        rw [KoszulHomotopy.mem_survSubalg_iff]; intro m' hm'
        rw [Finset.mem_singleton.mp (LangFrobE2Alg.support_cGen_subset a hm')]
        exact ⟨fun k hk ↦ (Finset.mem_singleton.mp (Finsupp.support_single_subset hk)) ▸
          hs a (Finset.mem_insert_self a s), by simp⟩
      have hc_a : (⟨LangFrobE2Alg.cGen (ZMod ℓ) a, hc1⟩ : KoszulHomotopy.survSubalg (ZMod ℓ) P) =
          KoszulHomotopy.survSubalgEquivTensor (ZMod ℓ) P
            (MvPolynomial.X ⟨a, hs a (Finset.mem_insert_self a s)⟩ ⊗ₜ[ZMod ℓ] 1) :=
        Subtype.ext (KoszulHomotopy.survSubalgEquivTensor_X_tmul_one P
          ⟨a, hs a (Finset.mem_insert_self a s)⟩).symm
      have hrest_mem : LangFrobE2Alg.monom (ZMod ℓ) α_rest ∅ ∈
          KoszulHomotopy.survSubalg (ZMod ℓ) P :=
        KoszulHomotopy.mem_survSubalg_iff.mpr fun m' hm' ↦
          (Finset.mem_singleton.mp (LangFrobE2Alg.support_monom_subset _ _ hm')) ▸
            ⟨fun k hk ↦ hs k (Finset.mem_insert_of_mem (hsupp_rest hk)), by simp⟩
      have hsub_eq : (⟨LangFrobE2Alg.monom (ZMod ℓ) α' ∅, hp⟩ :
          KoszulHomotopy.survSubalg (ZMod ℓ) P) =
          (⟨LangFrobE2Alg.cGen (ZMod ℓ) a, hc1⟩ : KoszulHomotopy.survSubalg (ZMod ℓ) P) ^ (α' a) *
          ⟨LangFrobE2Alg.monom (ZMod ℓ) α_rest ∅, hrest_mem⟩ :=
        Subtype.ext hmul_mon
      rw [hsub_eq, map_mul, map_pow, hc_a, hc_id a (hs a (Finset.mem_insert_self a s))
        (hsle a (Finset.mem_insert_self a s)), ← hc_a,
        ih (fun k hk ↦ hs k (Finset.mem_insert_of_mem hk))
          (fun k hk ↦ hsle k (Finset.mem_insert_of_mem hk)) α_rest hsupp_rest hrest_mem]
  have hext_r : ∀ (J : Finset ℕ+) (_hJ : ∀ k ∈ J, ¬ P k) (_hJle : ∀ k ∈ J, (k : ℕ) < m)
      (hp : LangFrobE2Alg.monom (ZMod ℓ) 0 J ∈ KoszulHomotopy.survSubalg (ZMod ℓ) P),
      fRound ⟨LangFrobE2Alg.monom (ZMod ℓ) 0 J, hp⟩ =
        ⟨LangFrobE2Alg.monom (ZMod ℓ) 0 J, hp⟩ := by
    intro J
    induction J using Finset.induction_on with
    | empty =>
      intro _ _ hp
      rw [surv_monom_zero_empty_eq_one, map_one]
    | insert a J ha ih =>
      intro hJ hJle hp
      have he1 : LangFrobE2Alg.eGen (ZMod ℓ) a ∈ KoszulHomotopy.survSubalg (ZMod ℓ) P := by
        rw [KoszulHomotopy.mem_survSubalg_iff]; intro m' hm'
        rw [Finset.mem_singleton.mp (LangFrobE2Alg.support_eGen_subset a hm')]
        exact ⟨by simp, fun k hk ↦ (Finset.mem_singleton.mp hk) ▸
          hJ a (Finset.mem_insert_self a J)⟩
      have hJ_mem : LangFrobE2Alg.monom (ZMod ℓ) 0 J ∈ KoszulHomotopy.survSubalg (ZMod ℓ) P :=
        KoszulHomotopy.mem_survSubalg_iff.mpr fun m' hm' ↦
          (Finset.mem_singleton.mp (LangFrobE2Alg.support_monom_subset _ _ hm')) ▸
            ⟨by simp, fun k hk ↦ hJ k (Finset.mem_insert_of_mem hk)⟩
      have he_a : (⟨LangFrobE2Alg.eGen (ZMod ℓ) a, he1⟩ : KoszulHomotopy.survSubalg (ZMod ℓ) P) =
          KoszulHomotopy.survSubalgEquivTensor (ZMod ℓ) P
            (1 ⊗ₜ[ZMod ℓ] ExteriorAlgebra.ι (ZMod ℓ)
              (Finsupp.single ⟨a, hJ a (Finset.mem_insert_self a J)⟩ 1)) :=
        Subtype.ext (KoszulHomotopy.survSubalgEquivTensor_one_tmul_ι P
          ⟨a, hJ a (Finset.mem_insert_self a J)⟩).symm
      rw [surv_monom_insert_eq ℓ P a J ha hp he1 hJ_mem, map_smul, map_mul, he_a,
        he_id a (hJ a (Finset.mem_insert_self a J)) (hJle a (Finset.mem_insert_self a J)), ← he_a,
        ih (fun k hk ↦ hJ k (Finset.mem_insert_of_mem hk))
          (fun k hk ↦ hJle k (Finset.mem_insert_of_mem hk)) hJ_mem]
  change fRound z = z
  conv_lhs => rw [surv_sum_monom ℓ P z]
  conv_rhs => rw [surv_sum_monom ℓ P z]
  rw [map_sum]
  refine Finset.sum_congr rfl fun ⟨mon, hmon⟩ _ ↦ ?_
  rw [map_smul]; congr 1
  have hsurv := KoszulHomotopy.mem_survSubalg_iff.mp z.2 mon hmon
  have hp1 : LangFrobE2Alg.monom (ZMod ℓ) mon.1 ∅ ∈ KoszulHomotopy.survSubalg (ZMod ℓ) P :=
    KoszulHomotopy.mem_survSubalg_iff.mpr fun m' hm' ↦
      (Finset.mem_singleton.mp (LangFrobE2Alg.support_monom_subset _ _ hm')) ▸
        ⟨hsurv.1, by simp⟩
  have hp2 : LangFrobE2Alg.monom (ZMod ℓ) 0 mon.2 ∈ KoszulHomotopy.survSubalg (ZMod ℓ) P :=
    KoszulHomotopy.mem_survSubalg_iff.mpr fun m' hm' ↦
      (Finset.mem_singleton.mp (LangFrobE2Alg.support_monom_subset _ _ hm')) ▸
        ⟨by simp, hsurv.2⟩
  have hsplit : ∀ hp, (⟨LangFrobE2Alg.monom (ZMod ℓ) mon.1 mon.2, hp⟩ :
      KoszulHomotopy.survSubalg (ZMod ℓ) P) =
      ⟨LangFrobE2Alg.monom (ZMod ℓ) mon.1 ∅, hp1⟩ *
      ⟨LangFrobE2Alg.monom (ZMod ℓ) 0 mon.2, hp2⟩ := fun _ ↦ by
    apply Subtype.ext
    change _ = LangFrobE2Alg.monom (ZMod ℓ) mon.1 ∅ * LangFrobE2Alg.monom (ZMod ℓ) 0 mon.2
    rw [LangFrobE2Alg.monom_mul_monom, ite_eq_left (Finset.disjoint_empty_left mon.2),
      add_zero, Finset.empty_union, extSign_empty_left, one_smul]
  rw [hsplit, map_mul,
    hpoly_r mon.1.support hsurv.1 (hm mon hmon).1 mon.1 (Finset.Subset.refl _) hp1,
    hext_r mon.2 hsurv.2 (hm mon hmon).2 hp2]

private lemma polyExt_monom_exact_deg {F : Type} [Field F] (ℓ r N : ℕ)
    (eN : PolyExtAlg (ZMod ℓ) (N / r) ≃ₐ[ZMod ℓ]
      groupCohomology.CohomologyRing (ZMod ℓ) (Matrix.GeneralLinearGroup (Fin N) F))
    (hdegX : ∀ (j : Fin (N / r)) (d : ℕ),
      d ≠ 2 * r * (j.val + 1) → (eN (PolyExtAlg.xGen j)) d = 0)
    (hdegY : ∀ (j : Fin (N / r)) (d : ℕ),
      d ≠ 2 * r * (j.val + 1) - 1 → (eN (PolyExtAlg.yGen j)) d = 0)
    (K : Finset (Fin (N / r))) (α : Fin (N / r) →₀ ℕ) (d : ℕ)
    (hne : d ≠ (α.sum fun j k ↦ 2 * r * (j.val + 1) * k) +
      ∑ j ∈ K, (2 * r * (j.val + 1) - 1)) :
    (eN (PolyExtAlg.polyIncl (MvPolynomial.monomial α (1 : ZMod ℓ)) *
      PolyExtAlg.yMonom K)) d = 0 := by
  classical
  let listX : List (ℕ × groupCohomology.CohomologyRing (ZMod ℓ)
      (Matrix.GeneralLinearGroup (Fin N) F)) :=
    (α.support.toList).flatMap fun j ↦
      List.replicate (α j) (2 * r * (j.val + 1), eN (PolyExtAlg.xGen j))
  let listY : List (ℕ × groupCohomology.CohomologyRing (ZMod ℓ)
      (Matrix.GeneralLinearGroup (Fin N) F)) :=
    (K.sort (· ≤ ·)).map fun j ↦ (2 * r * (j.val + 1) - 1, eN (PolyExtAlg.yGen j))
  have hL_prod : eN (PolyExtAlg.polyIncl (MvPolynomial.monomial α (1 : ZMod ℓ)) *
      PolyExtAlg.yMonom K) = ((listX ++ listY).map Prod.snd).prod := by
    rw [map_mul, List.map_append, List.prod_append]
    congr 1
    · rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod, finset_prod_eq_toList_map,
        map_list_prod, map_list_prod, List.map_map, List.map_map]
      dsimp only [listX]
      rw [List.map_flatMap, list_prod_flatMap]
      congr 1
      refine List.map_congr_left fun j _ ↦ ?_
      dsimp only [Function.comp_apply]
      rw [map_pow, map_pow, ← PolyExtAlg.xGen_eq_polyIncl, List.map_replicate, List.prod_replicate]
    · rw [PolyExtAlg.yMonom_eq_list_prod, map_list_prod, List.map_map]
      dsimp only [listY]; rw [List.map_map]; rfl
  have hL_sum : ((listX ++ listY).map Prod.fst).sum =
      (α.sum fun j k ↦ 2 * r * (j.val + 1) * k) + ∑ j ∈ K, (2 * r * (j.val + 1) - 1) := by
    rw [List.map_append, List.sum_append]
    congr 1
    · dsimp only [listX]
      rw [List.map_flatMap, list_sum_flatMap, Finsupp.sum, finset_sum_eq_toList_map]
      congr 1
      refine List.map_congr_left fun j _ ↦ ?_
      rw [List.map_replicate, List.sum_replicate, smul_eq_mul, mul_comm]
    · dsimp only [listY]; rw [List.map_map]; exact finset_sort_sum_eq K _
  rw [hL_prod]
  exact cohomologyRing_list_prod_hom ℓ (listX ++ listY) (fun p hp ↦ by
    rcases List.mem_append.mp hp with hpX | hpY
    · rcases List.mem_flatMap.mp hpX with ⟨j, _, hrep⟩
      rw [(List.mem_replicate.mp hrep).2]; exact hdegX j
    · rcases List.mem_map.mp hpY with ⟨j, _, rfl⟩; exact hdegY j)
    d (hL_sum.symm ▸ hne)

private lemma polyExtTrunc_coeff_eq_zero_of_lt (ℓ : ℕ) {m₀ m : ℕ} (hm : m₀ ≤ m)
    (w : PolyExtAlg (ZMod ℓ) m) (hw : polyExtTrunc (ZMod ℓ) hm w = 0)
    (K : Finset (Fin m)) (α : Fin m →₀ ℕ)
    (hK : ∀ j ∈ K, j.val < m₀) (hα : ∀ j ∈ α.support, j.val < m₀) :
    (w.coeff K).coeff α = 0 := by
  classical
  let emb : Fin m₀ ↪ Fin m := Fin.castLEEmb hm
  let K' : Finset (Fin m₀) := K.attach.image fun j ↦ ⟨j.1.val, hK j.1 j.2⟩
  let α' : Fin m₀ →₀ ℕ :=
    Finsupp.onFinset (α.support.attach.image fun j ↦ ⟨j.1.val, hα j.1 j.2⟩)
      (fun i ↦ α (emb i)) (fun i hi ↦ by
        rw [Finset.mem_image]
        exact ⟨⟨emb i, Finsupp.mem_support_iff.mpr hi⟩, Finset.mem_attach _ _,
          Fin.ext rfl⟩)
  have hsort_lt : ∀ {α' : Type} [LinearOrder α'] (S : Finset α'),
      (S.sort (· ≤ ·)).Pairwise (· < ·) := fun S ↦
    ((S.pairwise_sort (· ≤ ·)).and (S.sort_nodup (· ≤ ·))).imp fun h ↦ lt_of_le_of_ne h.1 h.2
  have hsort_emb : ∀ (J : Finset (Fin m)) (hJ : ∀ j ∈ J, j.val < m₀),
      let J' : Finset (Fin m₀) := J.attach.image fun j ↦ ⟨j.1.val, hJ j.1 j.2⟩
      polyExtTrunc (ZMod ℓ) hm (PolyExtAlg.yMonom J) = PolyExtAlg.yMonom J' := by
    intro J hJ J'
    have hmap_sort : (J'.sort (· ≤ ·)).map emb = J.sort (· ≤ ·) := by
      refine list_eq_of_pairwise_lt
        ((hsort_lt J').map emb fun a b hab ↦ hab)
        (hsort_lt J) fun j ↦ ?_
      rw [List.mem_map, Finset.mem_sort]
      constructor
      · rintro ⟨i, hi, rfl⟩
        rw [Finset.mem_sort] at hi
        rcases Finset.mem_image.mp hi with ⟨⟨j', hj'⟩, _, hEq⟩
        have : emb i = j' := Fin.ext (by
          have := congrArg Fin.val hEq; simpa [emb] using this.symm)
        rwa [this]
      · intro hj
        refine ⟨⟨j.val, hJ j hj⟩, ?_, Fin.ext rfl⟩
        rw [Finset.mem_sort, Finset.mem_image]
        exact ⟨⟨j, hj⟩, Finset.mem_attach _ _, rfl⟩
    rw [PolyExtAlg.yMonom_eq_list_prod, PolyExtAlg.yMonom_eq_list_prod,
      map_list_prod, List.map_map, ← hmap_sort, List.map_map]
    congr 1; refine List.map_congr_left fun i _ ↦ ?_
    dsimp only [Function.comp_apply]
    rw [polyExtTrunc_yGen]; simp [emb, i.isLt]
  have hcoeff : ((polyExtTrunc (ZMod ℓ) hm w).coeff K').coeff α' = (w.coeff K).coeff α := by
    conv_lhs => rw [PolyExtAlg.eq_sum_single w]
    rw [map_sum, polyExt_finset_sum_coeff, MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_single K]
    · rw [PolyExtAlg.single_eq_polyIncl_mul, ← PolyExtAlg.yMonom_eq_single, map_mul,
        polyExtTrunc_polyIncl (ZMod ℓ) hm (w.coeff K),
        hsort_emb K hK, PolyExtAlg.yMonom_eq_single, ← PolyExtAlg.single_eq_polyIncl_mul,
        PolyExtAlg.single_coeff, ite_eq_left rfl]
      conv_lhs => rw [MvPolynomial.as_sum (w.coeff K)]
      rw [map_sum, MvPolynomial.coeff_sum]
      rw [Finset.sum_eq_single α]
      · rw [MvPolynomial.aeval_monomial, ← MvPolynomial.C_eq_algebraMap, MvPolynomial.coeff_C_mul]
        have hprod : (α.prod fun j k ↦
            (if hj : j.val < m₀ then
              (MvPolynomial.X ⟨j.val, hj⟩ : MvPolynomial (Fin m₀) (ZMod ℓ))
            else 0) ^ k) = MvPolynomial.monomial α' 1 := by
          rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod, Finsupp.prod]
          refine Finset.prod_bij (fun j hj ↦ ⟨j.val, hα j hj⟩)
            (fun j hj ↦ by rw [Finsupp.mem_support_iff] at hj ⊢; simpa [α', emb] using hj)
            (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin m₀ → ℕ) h))
            (fun i hi ↦ ⟨emb i, by
              rw [Finsupp.mem_support_iff] at hi ⊢; simpa [α', emb] using hi, Fin.ext rfl⟩)
            (fun j hj ↦ by simp [hα j hj, α', emb])
        rw [hprod, MvPolynomial.coeff_monomial, ite_eq_left rfl, mul_one]
      · intro β _ hne
        rw [MvPolynomial.aeval_monomial, ← MvPolynomial.C_eq_algebraMap, MvPolynomial.coeff_C_mul]
        by_cases hβ_in : ∀ j ∈ β.support, j.val < m₀
        · let β' : Fin m₀ →₀ ℕ :=
            Finsupp.onFinset (β.support.attach.image fun j ↦ ⟨j.1.val, hβ_in j.1 j.2⟩)
              (fun i ↦ β (emb i)) (fun i hi ↦ by
                rw [Finset.mem_image]
                exact ⟨⟨emb i, Finsupp.mem_support_iff.mpr hi⟩, Finset.mem_attach _ _,
                  Fin.ext rfl⟩)
          have hprod : (β.prod fun j k ↦
              (if hj : j.val < m₀ then
                (MvPolynomial.X ⟨j.val, hj⟩ : MvPolynomial (Fin m₀) (ZMod ℓ))
              else 0) ^ k) = MvPolynomial.monomial β' 1 := by
            rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod, Finsupp.prod]
            refine Finset.prod_bij (fun j hj ↦ ⟨j.val, hβ_in j hj⟩)
              (fun j hj ↦ by rw [Finsupp.mem_support_iff] at hj ⊢; simpa [β', emb] using hj)
              (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin m₀ → ℕ) h))
              (fun i hi ↦ ⟨emb i, by
                rw [Finsupp.mem_support_iff] at hi ⊢; simpa [β', emb] using hi, Fin.ext rfl⟩)
              (fun j hj ↦ by simp [hβ_in j hj, β', emb])
          have hne' : β' ≠ α' := fun hEq' ↦ hne <| Finsupp.ext fun j ↦ by
            by_cases hj : j.val < m₀
            · have h := DFunLike.congr_fun hEq' ⟨j.val, hj⟩; simpa [β', α', emb] using h
            · have h1 : β j = 0 := not_not.mp fun h0 ↦
                hj (hβ_in j (Finsupp.mem_support_iff.mpr h0))
              have h2 : α j = 0 := not_not.mp fun h0 ↦
                hj (hα j (Finsupp.mem_support_iff.mpr h0))
              rw [h1, h2]
          rw [hprod, MvPolynomial.coeff_monomial, ite_eq_right hne', mul_zero]
        · push Not at hβ_in
          rcases hβ_in with ⟨j, hj_supp, hj_ge⟩
          have hzero_prod : (β.prod fun i k ↦
              (if hi : i.val < m₀ then
                (MvPolynomial.X ⟨i.val, hi⟩ : MvPolynomial (Fin m₀) (ZMod ℓ))
              else 0) ^ k) = 0 := by
            rw [Finsupp.prod]
            refine Finset.prod_eq_zero hj_supp ?_
            rw [dite_eq_right (not_lt.mpr hj_ge), zero_pow (Finsupp.mem_support_iff.mp hj_supp)]
          rw [hzero_prod]; exact mul_zero _
      · intro hnot
        simp [MvPolynomial.notMem_support_iff.mp hnot]
    · intro J _ hJK
      rw [PolyExtAlg.single_eq_polyIncl_mul, ← PolyExtAlg.yMonom_eq_single, map_mul]
      by_cases hJ_in : ∀ j ∈ J, j.val < m₀
      · let J' : Finset (Fin m₀) := J.attach.image fun j ↦ ⟨j.1.val, hJ_in j.1 j.2⟩
        have hJne : J' ≠ K' := fun hEq' ↦ hJK <| Finset.ext fun j ↦ by
          constructor
          · intro hj
            have hm' : (⟨j.val, hJ_in j hj⟩ : Fin m₀) ∈ K' := by
              rw [← hEq', Finset.mem_image]; exact ⟨⟨j, hj⟩, Finset.mem_attach _ _, rfl⟩
            rcases Finset.mem_image.mp hm' with ⟨⟨j', hj'⟩, _, hEq''⟩
            have : j = j' := Fin.ext (by simpa using (congrArg Fin.val hEq'').symm)
            rwa [this]
          · intro hj
            have hm' : (⟨j.val, hK j hj⟩ : Fin m₀) ∈ J' := by
              rw [hEq', Finset.mem_image]; exact ⟨⟨j, hj⟩, Finset.mem_attach _ _, rfl⟩
            rcases Finset.mem_image.mp hm' with ⟨⟨j', hj'⟩, _, hEq''⟩
            have : j = j' := Fin.ext (by simpa using (congrArg Fin.val hEq'').symm)
            rwa [this]
        rw [polyExtTrunc_polyIncl (ZMod ℓ) hm (w.coeff J),
          hsort_emb J hJ_in, PolyExtAlg.yMonom_eq_single, ← PolyExtAlg.single_eq_polyIncl_mul,
          PolyExtAlg.single_coeff, ite_eq_right hJne.symm]
        rfl
      · push Not at hJ_in
        rcases hJ_in with ⟨j, hjJ, hj_ge⟩
        have hzero_ext : polyExtTrunc (ZMod ℓ) hm (PolyExtAlg.yMonom J) = 0 := by
          rw [PolyExtAlg.yMonom_eq_list_prod, map_list_prod]
          refine List.prod_eq_zero ?_
          rw [List.mem_map]
          refine ⟨PolyExtAlg.yGen j,
            List.mem_map.mpr ⟨j, (Finset.mem_sort _).mpr hjJ, rfl⟩, ?_⟩
          rw [polyExtTrunc_yGen, dite_eq_right (not_lt.mpr hj_ge)]
        rw [hzero_ext, mul_zero, PolyExtAlg.zero_coeff]
        rfl
    · intro h; exact absurd (Finset.mem_univ K) h
  rw [hw, PolyExtAlg.zero_coeff] at hcoeff
  exact hcoeff.symm

private lemma polyExtTrunc_ker_vanish_le {F : Type} [Field F] (ℓ r D N₀ N : ℕ)
    (hr : 1 ≤ r) (hN₀ : N₀ / r = D + 1) (hge : N₀ ≤ N)
    (eN : PolyExtAlg (ZMod ℓ) (N / r) ≃ₐ[ZMod ℓ]
      groupCohomology.CohomologyRing (ZMod ℓ) (Matrix.GeneralLinearGroup (Fin N) F))
    (hdegX : ∀ (j : Fin (N / r)) (d : ℕ),
      d ≠ 2 * r * (j.val + 1) → (eN (PolyExtAlg.xGen j)) d = 0)
    (hdegY : ∀ (j : Fin (N / r)) (d : ℕ),
      d ≠ 2 * r * (j.val + 1) - 1 → (eN (PolyExtAlg.yGen j)) d = 0)
    (w : PolyExtAlg (ZMod ℓ) (N / r))
    (hw : polyExtTrunc (ZMod ℓ) (Nat.div_le_div_right hge) w = 0) (d : ℕ) (hd : d ≤ D) :
    (eN w) d = 0 := by
  classical
  rw [PolyExtAlg.eq_sum_single w, map_sum]
  change (DirectSum.component (ZMod ℓ) ℕ _ d) _ = 0
  rw [map_sum]
  refine Finset.sum_eq_zero fun K _ ↦ ?_
  rw [PolyExtAlg.single_eq_polyIncl_mul, ← PolyExtAlg.yMonom_eq_single,
    MvPolynomial.as_sum (w.coeff K), map_sum, Finset.sum_mul, map_sum, map_sum]
  refine Finset.sum_eq_zero fun α _ ↦ ?_
  have hmonC : MvPolynomial.monomial α ((w.coeff K).coeff α) =
      ((w.coeff K).coeff α) • MvPolynomial.monomial α (1 : ZMod ℓ) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hmonC, map_smul, smul_mul_assoc, map_smul, map_smul]
  change ((w.coeff K).coeff α) •
    (eN (PolyExtAlg.polyIncl (MvPolynomial.monomial α (1 : ZMod ℓ)) * PolyExtAlg.yMonom K)) d = 0
  by_cases hlow : (∀ j ∈ K, j.val < N₀ / r) ∧ (∀ j ∈ α.support, j.val < N₀ / r)
  · rw [polyExtTrunc_coeff_eq_zero_of_lt ℓ (Nat.div_le_div_right hge) w hw K α hlow.1 hlow.2,
      zero_smul]
  · rw [polyExt_monom_exact_deg ℓ r N eN hdegX hdegY K α d ?_, smul_zero]
    have hhigh := not_and_or.mp hlow
    rcases hhigh with hK_hi | hα_hi
    · push Not at hK_hi
      rcases hK_hi with ⟨j, hjK, hj_ge⟩
      have hterm : 2 * r * (j.val + 1) - 1 ≤ ∑ i ∈ K, (2 * r * (i.val + 1) - 1) :=
        Finset.single_le_sum (f := fun i : Fin (N / r) ↦ 2 * r * (i.val + 1) - 1)
          (fun _ _ ↦ Nat.zero_le _) hjK
      have hmul : 2 * (D + 2) ≤ 2 * r * (j.val + 1) := by
        have : D + 1 ≤ j.val := by omega
        nlinarith
      omega
    · push Not at hα_hi
      rcases hα_hi with ⟨j, hjα, hj_ge⟩
      have hpos : 1 ≤ α j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hjα)
      have hterm : 2 * r * (j.val + 1) * α j ≤ α.sum fun i k ↦ 2 * r * (i.val + 1) * k := by
        rw [Finsupp.sum]
        exact Finset.single_le_sum (f := fun i : Fin (N / r) ↦ 2 * r * (i.val + 1) * α i)
          (fun _ _ ↦ Nat.zero_le _) hjα
      have hmul : 2 * (D + 2) ≤ 2 * r * (j.val + 1) * α j := by
        have : D + 1 ≤ j.val := by omega
        have h1 : 2 * (D + 2) ≤ 2 * r * (j.val + 1) := by nlinarith
        nlinarith
      omega

private lemma polyExtToSurv_totalDeg_bound {F : Type} [Field F] (ℓ r D N₀ : ℕ) (hr : 1 ≤ r)
    (eN₀ : PolyExtAlg (ZMod ℓ) (N₀ / r) ≃ₐ[ZMod ℓ]
      groupCohomology.CohomologyRing (ZMod ℓ) (Matrix.GeneralLinearGroup (Fin N₀) F))
    (hdegX : ∀ (j : Fin (N₀ / r)) (d : ℕ),
      d ≠ 2 * r * (j.val + 1) → (eN₀ (PolyExtAlg.xGen j)) d = 0)
    (hdegY : ∀ (j : Fin (N₀ / r)) (d : ℕ),
      d ≠ 2 * r * (j.val + 1) - 1 → (eN₀ (PolyExtAlg.yGen j)) d = 0)
    (u₀ : PolyExtAlg (ZMod ℓ) (N₀ / r))
    (hu₀D : ∀ d, D < d → (eN₀ u₀) d = 0) :
    ∀ m ∈ (polyExtToSurv (ZMod ℓ) r (N₀ / r) hr u₀).1.support,
      PolyExteriorDga.totalDeg m ≤ D := by
  classical
  let wDeg (J : Finset (Fin (N₀ / r))) (β : Fin (N₀ / r) →₀ ℕ) : ℕ :=
    (β.sum fun j k ↦ 2 * r * (j.val + 1) * k) + ∑ j ∈ J, (2 * r * (j.val + 1) - 1)
  have hsupp_u0 : ∀ (K : Finset (Fin (N₀ / r))) (α : Fin (N₀ / r) →₀ ℕ),
      D < wDeg K α → (u₀.coeff K).coeff α = 0 := by
    intro K α hdeg_hi
    let pLow (J : Finset (Fin (N₀ / r))) : MvPolynomial (Fin (N₀ / r)) (ZMod ℓ) :=
      ∑ β ∈ (u₀.coeff J).support.filter (fun β ↦ wDeg J β ≤ D),
        MvPolynomial.monomial β ((u₀.coeff J).coeff β)
    let pHigh (J : Finset (Fin (N₀ / r))) : MvPolynomial (Fin (N₀ / r)) (ZMod ℓ) :=
      ∑ β ∈ (u₀.coeff J).support.filter (fun β ↦ D < wDeg J β),
        MvPolynomial.monomial β ((u₀.coeff J).coeff β)
    let uLow : PolyExtAlg (ZMod ℓ) (N₀ / r) :=
      ∑ J : Finset (Fin (N₀ / r)), PolyExtAlg.single J (pLow J)
    let uHigh : PolyExtAlg (ZMod ℓ) (N₀ / r) :=
      ∑ J : Finset (Fin (N₀ / r)), PolyExtAlg.single J (pHigh J)
    have hu_split : u₀ = uLow + uHigh := by
      apply PolyExtAlg.ext; intro J
      rw [PolyExtAlg.add_coeff]
      simp only [uLow, uHigh, polyExt_finset_sum_coeff, PolyExtAlg.single_coeff,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, pLow, pHigh]
      rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega)]
      have hunion : (u₀.coeff J).support.filter (fun β ↦ wDeg J β ≤ D) ∪
          (u₀.coeff J).support.filter (fun β ↦ D < wDeg J β) = (u₀.coeff J).support := by
        ext β; simp only [Finset.mem_union, Finset.mem_filter]; constructor
        · rintro (h | h) <;> exact h.1
        · intro h; by_cases hle' : wDeg J β ≤ D
          · exact Or.inl ⟨h, hle'⟩
          · exact Or.inr ⟨h, not_le.mp hle'⟩
      rw [hunion]; exact MvPolynomial.as_sum (u₀.coeff J)
    have hfilt_zero : ∀ (pred : Finset (Fin (N₀ / r)) → (Fin (N₀ / r) →₀ ℕ) → Prop)
        [∀ J, DecidablePred (pred J)] (d : ℕ),
        (∀ J β, pred J β → d ≠ wDeg J β) →
        (eN₀ (∑ J : Finset (Fin (N₀ / r)),
          PolyExtAlg.single J (∑ β ∈ (u₀.coeff J).support.filter (pred J),
            MvPolynomial.monomial β ((u₀.coeff J).coeff β)))) d = 0 := by
      intro pred _ d hne
      rw [map_sum]
      change (DirectSum.component (ZMod ℓ) ℕ _ d) _ = 0
      rw [map_sum]
      refine Finset.sum_eq_zero fun J _ ↦ ?_
      rw [PolyExtAlg.single_eq_polyIncl_mul, ← PolyExtAlg.yMonom_eq_single,
        map_sum, Finset.sum_mul, map_sum, map_sum]
      refine Finset.sum_eq_zero fun β hβ ↦ ?_
      have hmC : MvPolynomial.monomial β ((u₀.coeff J).coeff β) =
          ((u₀.coeff J).coeff β) • MvPolynomial.monomial β (1 : ZMod ℓ) := by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [hmC, map_smul, smul_mul_assoc, map_smul, map_smul]
      change ((u₀.coeff J).coeff β) •
        (eN₀ (PolyExtAlg.polyIncl (MvPolynomial.monomial β (1 : ZMod ℓ)) *
          PolyExtAlg.yMonom J)) d = 0
      rw [polyExt_monom_exact_deg ℓ r N₀ eN₀ hdegX hdegY J β d
        (hne J β (Finset.mem_filter.mp hβ).2), smul_zero]
    have heHigh0 : eN₀ uHigh = 0 := by
      ext d
      by_cases hd : d ≤ D
      · exact hfilt_zero (fun J β ↦ D < wDeg J β) d (fun _ _ hgt ↦ by omega)
      · have hgt : D < d := not_le.mp hd
        have hLow0 : (eN₀ uLow) d = 0 :=
          hfilt_zero (fun J β ↦ wDeg J β ≤ D) d (fun _ _ hle ↦ by omega)
        have htot0 : (eN₀ u₀) d = 0 := hu₀D d hgt
        rw [hu_split, map_add] at htot0
        change (eN₀ uLow) d + (eN₀ uHigh) d = 0 at htot0
        rw [hLow0, zero_add] at htot0
        exact htot0
    have huHigh0 : uHigh = 0 := eN₀.injective (heHigh0.trans (map_zero eN₀).symm)
    have hc := congrArg (fun x : PolyExtAlg (ZMod ℓ) (N₀ / r) ↦ (x.coeff K).coeff α) huHigh0
    simp only [uHigh, polyExt_finset_sum_coeff, PolyExtAlg.single_coeff,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, pHigh, MvPolynomial.coeff_sum,
      MvPolynomial.coeff_monomial, PolyExtAlg.zero_coeff] at hc
    change _ = (0 : ZMod ℓ) at hc
    by_cases hmem : α ∈ (u₀.coeff K).support
    · have hfmem : α ∈ (u₀.coeff K).support.filter (fun β ↦ D < wDeg K β) :=
        Finset.mem_filter.mpr ⟨hmem, hdeg_hi⟩
      rw [Finset.sum_eq_single α (fun _ _ hne ↦ ite_eq_right hne) (fun h ↦ absurd hfmem h),
        ite_eq_left rfl] at hc
      exact hc
    · exact MvPolynomial.notMem_support_iff.mp hmem
  have hprod_tot : ∀ (L : List (ℕ × LangFrobE2Alg (ZMod ℓ))),
      (∀ p ∈ L, ∀ m ∈ p.2.support, PolyExteriorDga.totalDeg m = p.1) →
      ∀ m ∈ (L.map Prod.snd).prod.support, PolyExteriorDga.totalDeg m = (L.map Prod.fst).sum := by
    intro L
    induction L with
    | nil =>
      intro _ m hm
      simp only [List.map_nil, List.prod_nil, List.sum_nil] at hm ⊢
      have h1 : (1 : LangFrobE2Alg (ZMod ℓ)) ∈ LangFrobE2Alg.totalGrading (ZMod ℓ) 0 :=
        SetLike.GradedOne.one_mem
      exact Int.ofNat.inj (LangFrobE2Alg.mem_totalGrading_iff.mp h1 m hm)
    | cons p L ih =>
      intro hL m hm
      simp only [List.map_cons, List.prod_cons, List.sum_cons] at hm ⊢
      have hp := hL p List.mem_cons_self
      have htail := ih (fun q hq ↦ hL q (List.mem_cons_of_mem p hq))
      have hdeg_p : p.2 ∈ LangFrobE2Alg.totalGrading (ZMod ℓ) (p.1 : ℤ) :=
        LangFrobE2Alg.mem_totalGrading_iff.mpr fun m' hm' ↦ congrArg Nat.cast (hp m' hm')
      have hdeg_t : (L.map Prod.snd).prod ∈
          LangFrobE2Alg.totalGrading (ZMod ℓ) ((L.map Prod.fst).sum : ℤ) :=
        LangFrobE2Alg.mem_totalGrading_iff.mpr fun m' hm' ↦ congrArg Nat.cast (htail m' hm')
      have hmul_deg := SetLike.GradedMul.mul_mem hdeg_p hdeg_t
      have hm_eq := LangFrobE2Alg.mem_totalGrading_iff.mp hmul_deg m hm
      exact Int.ofNat.inj (by simpa [Nat.cast_add] using hm_eq)
  have hmon_incl : ∀ (K : Finset (Fin (N₀ / r))) (α : Fin (N₀ / r) →₀ ℕ),
      ∀ m ∈ (polyExtToSurv (ZMod ℓ) r (N₀ / r) hr
        (PolyExtAlg.polyIncl (MvPolynomial.monomial α (1 : ZMod ℓ)) *
          PolyExtAlg.yMonom K)).1.support,
      PolyExteriorDga.totalDeg m = wDeg K α := by
    intro K α
    let mkK : Fin (N₀ / r) → ℕ+ := fun j ↦
      Nat.toPNat ((j.val + 1) * r) (Nat.mul_pos (Nat.succ_pos _) (by omega))
    let listX : List (ℕ × LangFrobE2Alg (ZMod ℓ)) :=
      (α.support.toList).flatMap fun j ↦
        List.replicate (α j) (2 * r * (j.val + 1), LangFrobE2Alg.cGen (ZMod ℓ) (mkK j))
    let listY : List (ℕ × LangFrobE2Alg (ZMod ℓ)) :=
      (K.sort (· ≤ ·)).map fun j ↦
        (2 * r * (j.val + 1) - 1, LangFrobE2Alg.eGen (ZMod ℓ) (mkK j))
    have hval_eq : (polyExtToSurv (ZMod ℓ) r (N₀ / r) hr
        (PolyExtAlg.polyIncl (MvPolynomial.monomial α (1 : ZMod ℓ)) *
          PolyExtAlg.yMonom K)).1 = ((listX ++ listY).map Prod.snd).prod := by
      rw [map_mul, Subalgebra.coe_mul, List.map_append, List.prod_append]
      congr 1
      · rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod, finset_prod_eq_toList_map,
          map_list_prod, map_list_prod]
        change (Subalgebra.val _) _ = _
        rw [map_list_prod (Subalgebra.val _), List.map_map, List.map_map, List.map_map]
        dsimp only [listX]
        rw [List.map_flatMap, list_prod_flatMap]
        congr 1
        refine List.map_congr_left fun j _ ↦ ?_
        dsimp only [Function.comp_apply]
        rw [map_pow, map_pow, ← PolyExtAlg.xGen_eq_polyIncl, map_pow (Subalgebra.val _),
          show (Subalgebra.val _) ((polyExtToSurv (ZMod ℓ) r (N₀ / r) hr) (PolyExtAlg.xGen j)) =
            LangFrobE2Alg.cGen (ZMod ℓ) (mkK j) from polyExtToSurv_xGen (ZMod ℓ) r (N₀ / r) hr j,
          List.map_replicate, List.prod_replicate]
      · rw [PolyExtAlg.yMonom_eq_list_prod, map_list_prod]
        change (Subalgebra.val _) _ = _
        rw [map_list_prod (Subalgebra.val _), List.map_map, List.map_map]
        dsimp only [listY]; rw [List.map_map]
        congr 1; refine List.map_congr_left fun j _ ↦ ?_
        exact polyExtToSurv_yGen (ZMod ℓ) r (N₀ / r) hr j
    have hsum_eq : ((listX ++ listY).map Prod.fst).sum = wDeg K α := by
      rw [List.map_append, List.sum_append]
      congr 1
      · dsimp only [listX]
        rw [List.map_flatMap, list_sum_flatMap, Finsupp.sum, finset_sum_eq_toList_map]
        congr 1
        refine List.map_congr_left fun j _ ↦ ?_
        rw [List.map_replicate, List.sum_replicate, smul_eq_mul, mul_comm]
      · dsimp only [listY]; rw [List.map_map]; exact finset_sort_sum_eq K _
    intro m hm
    rw [hval_eq] at hm
    rw [← hsum_eq]
    refine hprod_tot (listX ++ listY) (fun p hp m' hm' ↦ ?_) m hm
    rcases List.mem_append.mp hp with hpX | hpY
    · rcases List.mem_flatMap.mp hpX with ⟨j, _, hrep⟩
      rw [(List.mem_replicate.mp hrep).2] at hm' ⊢
      dsimp only
      have := LangFrobE2Alg.mem_totalGrading_iff.mp
        (LangFrobE2Alg.cGen_mem_totalGrading (mkK j)) m' hm'
      have hnat := Int.ofNat.inj this
      change PolyExteriorDga.totalDeg m' = 2 * ((j.val + 1) * r) at hnat
      linarith
    · rcases List.mem_map.mp hpY with ⟨j, _, rfl⟩
      dsimp only
      have := LangFrobE2Alg.mem_totalGrading_iff.mp
        (LangFrobE2Alg.eGen_mem_totalGrading (mkK j)) m' hm'
      have hnat := Int.ofNat.inj this
      change PolyExteriorDga.totalDeg m' = 2 * ((j.val + 1) * r) - 1 at hnat
      have : 2 * ((j.val + 1) * r) = 2 * r * (j.val + 1) := by ring
      omega
  let S : Submodule (ZMod ℓ) (LangFrobE2Alg (ZMod ℓ)) :=
    { carrier := {x | ∀ m ∈ x.support, PolyExteriorDga.totalDeg m ≤ D}
      zero_mem' := fun _ hm ↦ by simp [LangFrobE2Alg.support_zero] at hm
      add_mem' := fun ha hb m hm ↦
        (Finset.mem_union.mp (LangFrobE2Alg.support_add hm)).elim (ha m) (hb m)
      smul_mem' := fun _ _ hx m hm ↦ hx m (LangFrobE2Alg.support_smul hm) }
  have hmemS : (polyExtToSurv (ZMod ℓ) r (N₀ / r) hr u₀).1 ∈ S := by
    rw [PolyExtAlg.eq_sum_single u₀, map_sum, AddSubmonoidClass.coe_finsetSum]
    refine Submodule.sum_mem S fun K _ ↦ ?_
    rw [PolyExtAlg.single_eq_polyIncl_mul, ← PolyExtAlg.yMonom_eq_single,
      MvPolynomial.as_sum (u₀.coeff K), map_sum, Finset.sum_mul, map_sum,
      AddSubmonoidClass.coe_finsetSum]
    refine Submodule.sum_mem S fun α _ ↦ ?_
    have hmC : MvPolynomial.monomial α ((u₀.coeff K).coeff α) =
        ((u₀.coeff K).coeff α) • MvPolynomial.monomial α (1 : ZMod ℓ) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hmC, map_smul, smul_mul_assoc, map_smul, SetLike.val_smul]
    by_cases hdeg : D < wDeg K α
    · rw [hsupp_u0 K α hdeg, zero_smul]; exact S.zero_mem
    · refine S.smul_mem _ fun m hm ↦ ?_
      rw [hmon_incl K α m hm]; omega
  exact hmemS

/-- **Generic `PolyExtAlg` Inverse-Limit Isomorphism to `LangFrobeniusCohomology`**:
given compatible rank-`N` isomorphisms
`e N : PolyExtAlg (ZMod ℓ) (N / r) ≃ₐ[ZMod ℓ] CohomologyRing (ZMod ℓ) (GL (Fin N) F)` with
generator degrees `2r(j+1)` and `2r(j+1) - 1`, builds the degree-preserving algebra isomorphism
`StableGLCohomologyRing F ℓ ≃ₐ[ZMod ℓ]`
`(isDGAlgebra_langFrobDiff (ZMod ℓ) (Fintype.card F)).Cohomology`! -/
def stableGLCohomologyEquivLangFrob (F : Type) [Field F] [Fintype F] (ℓ : ℕ) [Fact ℓ.Prime]
    (hndvd : ¬ ℓ ∣ Fintype.card F)
    (e : ∀ N : ℕ,
      PolyExtAlg (ZMod ℓ) (N / LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd)
        ≃ₐ[ZMod ℓ] groupCohomology.CohomologyRing (ZMod ℓ) (Matrix.GeneralLinearGroup (Fin N) F))
    (hcompat : ∀ {N M : ℕ} (h : N ≤ M)
      (z : PolyExtAlg (ZMod ℓ)
        (M / LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd)),
      groupCohomology.cohomologyRingMap (k := ZMod ℓ) (glStabHom F h) (e M z) =
        e N (polyExtTrunc (ZMod ℓ) (Nat.div_le_div_right h) z))
    (hdegX : ∀ (N : ℕ)
      (j : Fin (N / LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd)) (d : ℕ),
      d ≠ 2 * LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd * (j.val + 1) →
        (e N (PolyExtAlg.xGen j)) d = 0)
    (hdegY : ∀ (N : ℕ)
      (j : Fin (N / LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd)) (d : ℕ),
      d ≠ 2 * LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd * (j.val + 1) - 1 →
        (e N (PolyExtAlg.yGen j)) d = 0) :
    StableGLCohomologyRing F ℓ ≃ₐ[ZMod ℓ]
      (LangFrobE2Alg.isDGAlgebra_langFrobDiff (ZMod ℓ) (Fintype.card F)).Cohomology := by
  classical
  let q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  let r := LangFrobeniusCohomology.adamsMulOrder q ℓ hndvd
  have hr : 1 ≤ r := LangFrobeniusCohomology.one_le_adamsMulOrder q ℓ hndvd
  let P : ℕ+ → Prop := fun k ↦ ¬ r ∣ (k : ℕ)
  let toStable : KoszulHomotopy.survSubalg (ZMod ℓ) P →ₐ[ZMod ℓ] StableGLCohomologyRing F ℓ :=
    { toFun := fun z ↦
        ⟨fun N ↦ e N (survToPolyExt (ZMod ℓ) r (N / r) hr z),
          mem_stableGLCohomologyRing.mpr ⟨fun N M h ↦ by
            rw [hcompat h, ← AlgHom.comp_apply, polyExtTrunc_comp_survToPolyExt],
          ⟨z.1.support.sup PolyExteriorDga.totalDeg,
            survToPolyExt_degree_bound ℓ r hr e hdegX hdegY z _
              (fun m hm ↦ Finset.le_sup hm)⟩⟩⟩
      map_one' := Subtype.ext (funext fun N ↦ by simp)
      map_mul' := fun x y ↦ Subtype.ext (funext fun N ↦ by simp)
      map_zero' := Subtype.ext (funext fun N ↦ by simp)
      map_add' := fun x y ↦ Subtype.ext (funext fun N ↦ by simp)
      commutes' := fun c ↦ Subtype.ext (funext fun N ↦ by
        change e N (survToPolyExt (ZMod ℓ) r (N / r) hr (algebraMap (ZMod ℓ) _ c)) =
          algebraMap (ZMod ℓ) _ c
        rw [AlgHom.commutes, AlgEquiv.commutes]) }
  have htoStable_inj : Function.Injective toStable := by
    intro z₁ z₂ hEq
    suffices h0 : ∀ z : KoszulHomotopy.survSubalg (ZMod ℓ) P, toStable z = 0 → z = 0 by
      exact sub_eq_zero.mp (h0 (z₁ - z₂) (by rw [map_sub, hEq, sub_self]))
    intro z hz
    let maxIdx : ℕ := z.1.support.sup fun mon ↦
      max (mon.1.support.sup fun k ↦ (k : ℕ)) (mon.2.sup fun k ↦ (k : ℕ))
    let m := maxIdx + 1
    let N := m * r
    have hNm : N / r = m := Nat.mul_div_cancel m (by omega)
    have hzeroN : survToPolyExt (ZMod ℓ) r (N / r) hr z = 0 :=
      (e N).injective (by
        have h := congrFun (congrArg Subtype.val hz) N
        simpa [toStable] using h)
    have hround : polyExtToSurv (ZMod ℓ) r (N / r) hr
        (survToPolyExt (ZMod ℓ) r (N / r) hr z) = z := by
      refine survToPolyExt_roundtrip_of_le ℓ r (N / r) hr z fun mon hmon ↦ ⟨?_, ?_⟩
      · intro k hk
        have hle := le_trans (le_trans (Finset.le_sup (f := fun j : ℕ+ ↦ (j : ℕ)) hk)
            (le_max_left _ _))
          (Finset.le_sup (f := fun mon' : PolyExteriorDga.LangFrobMonom ↦
            max (mon'.1.support.sup fun k ↦ (k : ℕ)) (mon'.2.sup fun k ↦ (k : ℕ))) hmon)
        omega
      · intro k hk
        have hle := le_trans (le_trans (Finset.le_sup (f := fun j : ℕ+ ↦ (j : ℕ)) hk)
            (le_max_right _ _))
          (Finset.le_sup (f := fun mon' : PolyExteriorDga.LangFrobMonom ↦
            max (mon'.1.support.sup fun k ↦ (k : ℕ)) (mon'.2.sup fun k ↦ (k : ℕ))) hmon)
        omega
    rw [← hround, hzeroN, map_zero]
  have htoStable_surj : Function.Surjective toStable := by
    intro f
    rcases (mem_stableGLCohomologyRing.mp f.2).2 with ⟨D, hD⟩
    let m₀ := D + 1
    let N₀ := m₀ * r
    have hN₀m : N₀ / r = m₀ := Nat.mul_div_cancel m₀ (by omega)
    let u₀ : PolyExtAlg (ZMod ℓ) (N₀ / r) := (e N₀).symm (f.1 N₀)
    let z₀ : KoszulHomotopy.survSubalg (ZMod ℓ) P := polyExtToSurv (ZMod ℓ) r (N₀ / r) hr u₀
    refine ⟨z₀, Subtype.ext (funext fun N ↦ ?_)⟩
    change e N (survToPolyExt (ZMod ℓ) r (N / r) hr z₀) = f.1 N
    by_cases hle : N ≤ N₀
    · have h1 : f.1 N = groupCohomology.cohomologyRingMap (k := ZMod ℓ) (glStabHom F hle)
          (f.1 N₀) := ((mem_stableGLCohomologyRing.mp f.2).1 N N₀ hle).symm
      rw [h1, ← (e N₀).apply_symm_apply (f.1 N₀)]
      change _ = groupCohomology.cohomologyRingMap (k := ZMod ℓ) (glStabHom F hle) (e N₀ u₀)
      rw [hcompat hle u₀]
      congr 1
      have hcomp := AlgHom.congr_fun
        (polyExtTrunc_comp_survToPolyExt (ZMod ℓ) r hr (Nat.div_le_div_right (c := r) hle)) z₀
      dsimp only [AlgHom.comp_apply] at hcomp
      rw [← hcomp]
      congr 1
      exact AlgHom.congr_fun (survToPolyExt_comp_polyExtToSurv (ZMod ℓ) r (N₀ / r) hr) u₀
    · have hge : N₀ ≤ N := le_of_not_ge hle
      let uN : PolyExtAlg (ZMod ℓ) (N / r) := (e N).symm (f.1 N)
      let vN : PolyExtAlg (ZMod ℓ) (N / r) := survToPolyExt (ZMod ℓ) r (N / r) hr z₀
      change e N vN = f.1 N
      suffices hEq : vN = uN by
        rw [hEq]; exact (e N).apply_symm_apply (f.1 N)
      have htrunc_eq : polyExtTrunc (ZMod ℓ) (Nat.div_le_div_right (c := r) hge) vN =
          polyExtTrunc (ZMod ℓ) (Nat.div_le_div_right (c := r) hge) uN := by
        have hL : polyExtTrunc (ZMod ℓ) (Nat.div_le_div_right (c := r) hge) vN = u₀ := by
          have hc := AlgHom.congr_fun
            (polyExtTrunc_comp_survToPolyExt (ZMod ℓ) r hr (Nat.div_le_div_right (c := r) hge)) z₀
          dsimp only [AlgHom.comp_apply] at hc
          rw [hc]
          exact AlgHom.congr_fun (survToPolyExt_comp_polyExtToSurv (ZMod ℓ) r (N₀ / r) hr) u₀
        have hR : polyExtTrunc (ZMod ℓ) (Nat.div_le_div_right hge) uN = u₀ := by
          apply (e N₀).injective
          rw [← hcompat hge uN, (e N).apply_symm_apply,
            (mem_stableGLCohomologyRing.mp f.2).1 N₀ N hge, (e N₀).apply_symm_apply]
        exact hL.trans hR.symm
      have hu₀_deg : ∀ m ∈ z₀.1.support, PolyExteriorDga.totalDeg m ≤ D :=
        polyExtToSurv_totalDeg_bound ℓ r D N₀ hr (e N₀) (hdegX N₀) (hdegY N₀) u₀
          (fun d hd ↦ by rw [(e N₀).apply_symm_apply]; exact hD N₀ d hd)
      apply (e N).injective
      ext d
      by_cases hd : d ≤ D
      · have hdiff := polyExtTrunc_ker_vanish_le ℓ r D N₀ N hr hN₀m hge (e N) (hdegX N) (hdegY N)
          (vN - uN) (by rw [map_sub, htrunc_eq, sub_self]) d hd
        rw [map_sub] at hdiff
        exact sub_eq_zero.mp hdiff
      · have hgt : D < d := not_le.mp hd
        rw [survToPolyExt_degree_bound ℓ r hr e hdegX hdegY z₀ D hu₀_deg N d hgt,
          (e N).apply_symm_apply, hD N d hgt]
  let eSurv : KoszulHomotopy.survSubalg (ZMod ℓ) P ≃ₐ[ZMod ℓ] StableGLCohomologyRing F ℓ :=
    AlgEquiv.ofBijective toStable ⟨htoStable_inj, htoStable_surj⟩
  exact eSurv.symm.trans (LangFrobeniusCohomology.langFrobCohomologyEquivSurv hq hndvd).symm

/-- **Rank-`N` Projection Compatibility of `stableGLCohomologyEquivLangFrob`**:
evaluating the inverse isomorphism at `c` and projecting to rank `N` applies `e N ∘ survToPolyExt`
to `langFrobCohomologyEquivSurv c`. -/
theorem stableGLProj_stableGLCohomologyEquivLangFrob_symm (F : Type) [Field F] [Fintype F]
    (ℓ : ℕ) [Fact ℓ.Prime] (hndvd : ¬ ℓ ∣ Fintype.card F)
    (e : ∀ N : ℕ,
      PolyExtAlg (ZMod ℓ) (N / LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd)
        ≃ₐ[ZMod ℓ] groupCohomology.CohomologyRing (ZMod ℓ) (Matrix.GeneralLinearGroup (Fin N) F))
    (hcompat : ∀ {N M : ℕ} (h : N ≤ M)
      (z : PolyExtAlg (ZMod ℓ)
        (M / LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd)),
      groupCohomology.cohomologyRingMap (k := ZMod ℓ) (glStabHom F h) (e M z) =
        e N (polyExtTrunc (ZMod ℓ) (Nat.div_le_div_right h) z))
    (hdegX : ∀ (N : ℕ)
      (j : Fin (N / LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd)) (d : ℕ),
      d ≠ 2 * LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd * (j.val + 1) →
        (e N (PolyExtAlg.xGen j)) d = 0)
    (hdegY : ∀ (N : ℕ)
      (j : Fin (N / LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd)) (d : ℕ),
      d ≠ 2 * LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd * (j.val + 1) - 1 →
        (e N (PolyExtAlg.yGen j)) d = 0)
    (N : ℕ)
    (c : (LangFrobE2Alg.isDGAlgebra_langFrobDiff (ZMod ℓ) (Fintype.card F)).Cohomology) :
    stableGLProj F ℓ N
        ((stableGLCohomologyEquivLangFrob F ℓ hndvd e hcompat hdegX hdegY).symm c) =
      e N (survToPolyExt (ZMod ℓ)
        (LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd)
        (N / LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd)
        (LangFrobeniusCohomology.one_le_adamsMulOrder (Fintype.card F) ℓ hndvd)
        (LangFrobeniusCohomology.langFrobCohomologyEquivSurv Fintype.one_lt_card hndvd c)) := by
  rfl

private lemma langFrob_coeff_sum {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι)
    (f : ι → LangFrobE2Alg R) (m : PolyExteriorDga.LangFrobMonom) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, LangFrobE2Alg.coeff_add, ih]

private lemma langFrob_coeff_sub {R : Type*} [CommRing R] (x y : LangFrobE2Alg R)
    (m : PolyExteriorDga.LangFrobMonom) :
    (x - y).coeff m = x.coeff m - y.coeff m := by
  rw [sub_eq_add_neg, LangFrobE2Alg.coeff_add, ← neg_one_smul R y, LangFrobE2Alg.coeff_smul,
    neg_one_mul, ← sub_eq_add_neg]

private lemma langFrob_coeff_monom {R : Type*} [CommRing R]
    (a b : PolyExteriorDga.LangFrobMonom) :
    (LangFrobE2Alg.monom R a.1 a.2).coeff b = if a = b then 1 else 0 := by
  rw [LangFrobE2Alg.coeff_eq_toFinsupp, LangFrobE2Alg.toFinsupp_monom, Prod.mk.eta]
  by_cases h : a = b
  · rw [h, Finsupp.single_eq_same, ite_eq_left rfl]
  · rw [Finsupp.single_eq_of_ne (Ne.symm h), ite_eq_right h]

/-- **Exact Grading Preservation of `stableGLCohomologyEquivLangFrob`**:
for every degree `d : ℕ`, `x ∈ stableGLGrading F ℓ d` if and only if its image lies in
`(isDGAlgebra_langFrobDiff (ZMod ℓ) |F|).cohomologyGrading d`. -/
theorem stableGLCohomologyEquivLangFrob_mem_grading (F : Type) [Field F] [Fintype F]
    (ℓ : ℕ) [Fact ℓ.Prime] (hndvd : ¬ ℓ ∣ Fintype.card F)
    (e : ∀ N : ℕ,
      PolyExtAlg (ZMod ℓ) (N / LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd)
        ≃ₐ[ZMod ℓ] groupCohomology.CohomologyRing (ZMod ℓ) (Matrix.GeneralLinearGroup (Fin N) F))
    (hcompat : ∀ {N M : ℕ} (h : N ≤ M)
      (z : PolyExtAlg (ZMod ℓ)
        (M / LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd)),
      groupCohomology.cohomologyRingMap (k := ZMod ℓ) (glStabHom F h) (e M z) =
        e N (polyExtTrunc (ZMod ℓ) (Nat.div_le_div_right h) z))
    (hdegX : ∀ (N : ℕ)
      (j : Fin (N / LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd)) (d : ℕ),
      d ≠ 2 * LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd * (j.val + 1) →
        (e N (PolyExtAlg.xGen j)) d = 0)
    (hdegY : ∀ (N : ℕ)
      (j : Fin (N / LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd)) (d : ℕ),
      d ≠ 2 * LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd * (j.val + 1) - 1 →
        (e N (PolyExtAlg.yGen j)) d = 0)
    (d : ℕ) (x : StableGLCohomologyRing F ℓ) :
    x ∈ stableGLGrading F ℓ d ↔
      stableGLCohomologyEquivLangFrob F ℓ hndvd e hcompat hdegX hdegY x ∈
        (LangFrobE2Alg.isDGAlgebra_langFrobDiff (ZMod ℓ) (Fintype.card F)).cohomologyGrading
          (d : ℤ) := by
  classical
  let eStab := stableGLCohomologyEquivLangFrob F ℓ hndvd e hcompat hdegX hdegY
  let r := LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd
  have hr : 1 ≤ r := LangFrobeniusCohomology.one_le_adamsMulOrder (Fintype.card F) ℓ hndvd
  let P : ℕ+ → Prop := fun k ↦ ¬ r ∣ (k : ℕ)
  let c := eStab x
  let z : KoszulHomotopy.survSubalg (ZMod ℓ) P :=
    LangFrobeniusCohomology.langFrobCohomologyEquivSurv Fintype.one_lt_card hndvd c
  have hproj : ∀ N : ℕ, stableGLProj F ℓ N x = e N (survToPolyExt (ZMod ℓ) r (N / r) hr z) := by
    intro N
    have hx : x = eStab.symm c := (eStab.symm_apply_apply x).symm
    conv_lhs => rw [hx]
    exact stableGLProj_stableGLCohomologyEquivLangFrob_symm F ℓ hndvd e hcompat hdegX hdegY N c
  rw [mem_stableGLGrading,
    LangFrobeniusCohomology.langFrobCohomologyEquivSurv_grading Fintype.one_lt_card hndvd,
    LangFrobE2Alg.mem_totalGrading_iff]
  constructor
  · intro hx m hm
    let zEq : KoszulHomotopy.survSubalg (ZMod ℓ) P :=
      ⟨∑ mon ∈ z.1.support.filter (fun u ↦ PolyExteriorDga.totalDeg u = d),
          z.1.coeff mon • LangFrobE2Alg.monom (ZMod ℓ) mon.1 mon.2,
        KoszulHomotopy.mem_survSubalg_iff.mpr fun u hu ↦ by
          have hsupp : u ∈ z.1.support := by
            by_contra hnot
            have h0 : (∑ mon ∈ z.1.support.filter (fun v ↦ PolyExteriorDga.totalDeg v = d),
                z.1.coeff mon • LangFrobE2Alg.monom (ZMod ℓ) mon.1 mon.2).coeff u = 0 := by
              rw [langFrob_coeff_sum]
              refine Finset.sum_eq_zero fun mon hmon ↦ ?_
              have hne : mon ≠ u := fun h ↦ hnot (h ▸ (Finset.mem_filter.mp hmon).1)
              rw [LangFrobE2Alg.coeff_smul, langFrob_coeff_monom, ite_eq_right hne, mul_zero]
            exact (LangFrobE2Alg.mem_support_iff.mp hu) h0
          exact KoszulHomotopy.mem_survSubalg_iff.mp z.2 u hsupp⟩
    let zNe : KoszulHomotopy.survSubalg (ZMod ℓ) P := z - zEq
    have hcoeff_eq : ∀ u : PolyExteriorDga.LangFrobMonom,
        zEq.1.coeff u = if PolyExteriorDga.totalDeg u = d then z.1.coeff u else 0 := fun u ↦ by
      change (∑ mon ∈ z.1.support.filter (fun v ↦ PolyExteriorDga.totalDeg v = d),
          z.1.coeff mon • LangFrobE2Alg.monom (ZMod ℓ) mon.1 mon.2).coeff u = _
      rw [langFrob_coeff_sum]
      by_cases hu : u ∈ z.1.support.filter (fun v ↦ PolyExteriorDga.totalDeg v = d)
      · rw [Finset.sum_eq_single u]
        · rw [LangFrobE2Alg.coeff_smul, langFrob_coeff_monom, ite_eq_left rfl, mul_one,
            ite_eq_left (Finset.mem_filter.mp hu).2]
        · intro mon _ hne
          rw [LangFrobE2Alg.coeff_smul, langFrob_coeff_monom, ite_eq_right hne, mul_zero]
        · intro h; exact absurd hu h
      · rw [Finset.sum_eq_zero]
        · by_cases hd' : PolyExteriorDga.totalDeg u = d
          · rw [ite_eq_left hd']
            have hnot : u ∉ z.1.support := fun hs ↦ hu (Finset.mem_filter.mpr ⟨hs, hd'⟩)
            by_contra hne0
            exact hnot (LangFrobE2Alg.mem_support_iff.mpr (Ne.symm hne0))
          · rw [ite_eq_right hd']
        · intro mon hmon
          have hne : mon ≠ u := fun h ↦ hu (h ▸ hmon)
          rw [LangFrobE2Alg.coeff_smul, langFrob_coeff_monom, ite_eq_right hne, mul_zero]
    have hsupp_eq : ∀ u ∈ zEq.1.support, PolyExteriorDga.totalDeg u = d := fun u hu ↦ by
      by_contra hne
      have h0 := hcoeff_eq u
      rw [ite_eq_right hne] at h0
      exact (LangFrobE2Alg.mem_support_iff.mp hu) h0
    have hsupp_ne : ∀ u ∈ zNe.1.support, d ≠ PolyExteriorDga.totalDeg u := fun u hu heq ↦ by
      have h0 : zNe.1.coeff u = 0 := by
        change (z.1 - zEq.1).coeff u = 0
        rw [langFrob_coeff_sub, hcoeff_eq u, ite_eq_left heq.symm, sub_self]
      exact (LangFrobE2Alg.mem_support_iff.mp hu) h0
    have hzNe0 : zNe = 0 := by
      let cNe :=
        (LangFrobeniusCohomology.langFrobCohomologyEquivSurv Fintype.one_lt_card hndvd).symm zNe
      suffices hxNe0 : eStab.symm cNe = 0 by
        have hc0 : cNe = 0 := eStab.symm.injective (hxNe0.trans (map_zero eStab.symm).symm)
        have := congrArg (LangFrobeniusCohomology.langFrobCohomologyEquivSurv Fintype.one_lt_card
          hndvd) hc0
        simpa [cNe] using this
      apply Subtype.ext; funext N; ext n
      change stableGLProj F ℓ N (eStab.symm cNe) n = 0
      rw [stableGLProj_stableGLCohomologyEquivLangFrob_symm]
      have hzNe_c : LangFrobeniusCohomology.langFrobCohomologyEquivSurv Fintype.one_lt_card hndvd
          cNe = zNe := AlgEquiv.apply_symm_apply _ zNe
      rw [hzNe_c]
      by_cases hn : n = d
      · subst hn
        exact survToPolyExt_vanish_of_ne_deg ℓ r hr e hdegX hdegY zNe N n hsupp_ne
      · have hz0 : (e N (survToPolyExt (ZMod ℓ) r (N / r) hr z)) n = 0 := by
          rw [← hproj N]; exact hx N n hn
        have hEq0 : (e N (survToPolyExt (ZMod ℓ) r (N / r) hr zEq)) n = 0 :=
          survToPolyExt_vanish_of_ne_deg ℓ r hr e hdegX hdegY zEq N n fun u hu ↦ by
            rw [hsupp_eq u hu]; exact hn
        change (e N (survToPolyExt (ZMod ℓ) r (N / r) hr (z - zEq))) n = 0
        rw [map_sub, map_sub]
        change (e N (survToPolyExt (ZMod ℓ) r (N / r) hr z)) n -
            (e N (survToPolyExt (ZMod ℓ) r (N / r) hr zEq)) n = 0
        rw [hz0, hEq0, sub_self]
    have hEqz : z = zEq := sub_eq_zero.mp hzNe0
    have hmEq : m ∈ zEq.1.support := by rwa [← hEqz]
    exact congrArg Nat.cast (hsupp_eq m hmEq)
  · intro hz N n hn
    rw [hproj N]
    exact survToPolyExt_vanish_of_ne_deg ℓ r hr e hdegX hdegY z N n fun m hm ↦ by
      have hmd : PolyExteriorDga.totalDeg m = d := Int.ofNat.inj (hz m hm)
      omega

/-- **Degree-`d` Linear Equivalence of `stableGLCohomologyEquivLangFrob`**:
for every `d : ℕ`, restricts `stableGLCohomologyEquivLangFrob` to an explicit `ZMod ℓ`-linear
isomorphism `stableGLGrading F ℓ d ≃ₗ[ZMod ℓ] cohomologyGrading d`. -/
def stableGLCohomologyGradingEquivLangFrob (F : Type) [Field F] [Fintype F]
    (ℓ : ℕ) [Fact ℓ.Prime] (hndvd : ¬ ℓ ∣ Fintype.card F)
    (e : ∀ N : ℕ,
      PolyExtAlg (ZMod ℓ) (N / LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd)
        ≃ₐ[ZMod ℓ] groupCohomology.CohomologyRing (ZMod ℓ) (Matrix.GeneralLinearGroup (Fin N) F))
    (hcompat : ∀ {N M : ℕ} (h : N ≤ M)
      (z : PolyExtAlg (ZMod ℓ)
        (M / LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd)),
      groupCohomology.cohomologyRingMap (k := ZMod ℓ) (glStabHom F h) (e M z) =
        e N (polyExtTrunc (ZMod ℓ) (Nat.div_le_div_right h) z))
    (hdegX : ∀ (N : ℕ)
      (j : Fin (N / LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd)) (d : ℕ),
      d ≠ 2 * LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd * (j.val + 1) →
        (e N (PolyExtAlg.xGen j)) d = 0)
    (hdegY : ∀ (N : ℕ)
      (j : Fin (N / LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd)) (d : ℕ),
      d ≠ 2 * LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd * (j.val + 1) - 1 →
        (e N (PolyExtAlg.yGen j)) d = 0)
    (d : ℕ) :
    stableGLGrading F ℓ d ≃ₗ[ZMod ℓ]
      (LangFrobE2Alg.isDGAlgebra_langFrobDiff (ZMod ℓ) (Fintype.card F)).cohomologyGrading
        (d : ℤ) :=
  let eStab := stableGLCohomologyEquivLangFrob F ℓ hndvd e hcompat hdegX hdegY
  let hmem := stableGLCohomologyEquivLangFrob_mem_grading F ℓ hndvd e hcompat hdegX hdegY d
  { toFun := fun x ↦ ⟨eStab x.1, (hmem x.1).mp x.2⟩
    invFun := fun y ↦ ⟨eStab.symm y.1, (hmem (eStab.symm y.1)).mpr (by
      rw [AlgEquiv.apply_symm_apply]; exact y.2)⟩
    map_add' := fun a b ↦ Subtype.ext (eStab.map_add' a.1 b.1)
    map_smul' := fun c a ↦ Subtype.ext (eStab.toLinearEquiv.map_smul' c a.1)
    left_inv := fun a ↦ Subtype.ext (eStab.symm_apply_apply a.1)
    right_inv := fun b ↦ Subtype.ext (eStab.apply_symm_apply b.1) }

@[simp]
theorem stableGLCohomologyGradingEquivLangFrob_apply (F : Type) [Field F] [Fintype F]
    (ℓ : ℕ) [Fact ℓ.Prime] (hndvd : ¬ ℓ ∣ Fintype.card F)
    (e : ∀ N : ℕ,
      PolyExtAlg (ZMod ℓ) (N / LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd)
        ≃ₐ[ZMod ℓ] groupCohomology.CohomologyRing (ZMod ℓ) (Matrix.GeneralLinearGroup (Fin N) F))
    (hcompat : ∀ {N M : ℕ} (h : N ≤ M)
      (z : PolyExtAlg (ZMod ℓ)
        (M / LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd)),
      groupCohomology.cohomologyRingMap (k := ZMod ℓ) (glStabHom F h) (e M z) =
        e N (polyExtTrunc (ZMod ℓ) (Nat.div_le_div_right h) z))
    (hdegX : ∀ (N : ℕ)
      (j : Fin (N / LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd)) (d : ℕ),
      d ≠ 2 * LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd * (j.val + 1) →
        (e N (PolyExtAlg.xGen j)) d = 0)
    (hdegY : ∀ (N : ℕ)
      (j : Fin (N / LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd)) (d : ℕ),
      d ≠ 2 * LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd * (j.val + 1) - 1 →
        (e N (PolyExtAlg.yGen j)) d = 0)
    (d : ℕ) (x : stableGLGrading F ℓ d) :
    (stableGLCohomologyGradingEquivLangFrob F ℓ hndvd e hcompat hdegX hdegY d x).1 =
      stableGLCohomologyEquivLangFrob F ℓ hndvd e hcompat hdegX hdegY x.1 := by
  rfl

end PolyExtInverseLimit

end PaperLib.Algebra.KTheory.QuillenFiniteField
