/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import TauCeti.RingTheory.AdicRing.CompletedAway

import PaperLib.RingTheory.AdicCompletion.CompletedAway.Basic
import TauCeti.RingTheory.Flat.Pi
import TauCeti.RingTheory.Huber.Padic.Basic
import TauCeti.RingTheory.Huber.Restricted.Adic
import TauCeti.RingTheory.Huber.WeightedEval.Completion

/-!
# Faithful Flatness of Formal Zariski Covers and Two-Open Sheaf Glueing

For a complete adic ring `A` (`TauCeti.IsAdicRing A`), this module proves faithful flatness of
finite formal Zariski covers over Noetherian complete adic rings
(`PaperLib.AdicRing.CompletedAway.faithfullyFlat_pi_iff`,
`PaperLib.AdicRing.CompletedAway.algebraMap_pi_injective`,
`PaperLib.AdicRing.CompletedAway.forall_isUnit_algebraMap_iff`), the unconditional (non-Noetherian)
two-open formal Zariski sheaf exact sequence
`0 → A → CompletedAway A f × CompletedAway A g → CompletedAway A (f * g)`
(`PaperLib.AdicRing.CompletedAway.prod_algebraMap_injective`,
`PaperLib.AdicRing.CompletedAway.restrict_eq_iff_exists`,
`PaperLib.AdicRing.CompletedAway.existsUnique_of_restrict_eq`,
`PaperLib.AdicRing.CompletedAway.glue`), and a nontrivial incomparable formal cover witness on
`ℤ_[2]⟨X⟩`
(`PaperLib.AdicRing.CompletedAway.exists_nontrivial_incomparable_formal_cover`).

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.AdicRing.CompletedAway.glue`: unique glued global element `a : A` extracted from
  compatible sections over a two-open formal Zariski cover `D(f) ∪ D(g) = Spf A`.

## Main results

* `PaperLib.AdicRing.CompletedAway.map_maximal_eq_top_iff`,
  `PaperLib.AdicRing.CompletedAway.faithfullyFlat_pi_iff`,
  `PaperLib.AdicRing.CompletedAway.faithfullyFlat_pi_iff_radical_eq_top`,
  `PaperLib.AdicRing.CompletedAway.algebraMap_pi_injective`,
  `PaperLib.AdicRing.CompletedAway.forall_isUnit_algebraMap_iff`: faithful flatness and descent for
  finite Noetherian formal Zariski covers.
* `PaperLib.AdicRing.CompletedAway.span_pair_sup_ideal_eq_top_iff_one_mem_radical`,
  `PaperLib.AdicRing.CompletedAway.existsUnique_of_restrict_eq`,
  `PaperLib.AdicRing.CompletedAway.prod_algebraMap_injective`,
  `PaperLib.AdicRing.CompletedAway.restrict_eq_iff_exists`,
  `PaperLib.AdicRing.CompletedAway.glue_def`, `PaperLib.AdicRing.CompletedAway.glue_spec`,
  `PaperLib.AdicRing.CompletedAway.algebraMap_glue_left`,
  `PaperLib.AdicRing.CompletedAway.algebraMap_glue_right`,
  `PaperLib.AdicRing.CompletedAway.glue_eq_of_algebraMap_eq`: unconditional two-open formal Zariski
  sheaf glueing.
* `PaperLib.AdicRing.CompletedAway.exists_nontrivial_incomparable_formal_cover`: nontrivial
  incomparable formal Zariski cover witness on `ℤ_[2]⟨X⟩`.

## References

* [A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique: I. Le langage des
  schémas*][grothendieck-1971] (1971), Grundlehren der Mathematischen Wissenschaften 166, Ch. 0,
  §7.6; Ch. I, §10.1 (10.1.3--10.1.4), ISBN 978-3-540-05113-8.
* [H. Matsumura, *Commutative Ring Theory*][matsumura1987] (1987), Cambridge University Press, Ch.
  3, §§7--8, doi:10.1017/cbo9781139171762, ISBN 9781139171762.

## Tags

adic ring, completed localization, formal spectrum, faithfully flat, sheaf glueing, Zariski cover
-/

public section

open Filter Topology TauCeti
open TauCeti.AdicRing (CompletedAway)
open TauCeti.AdicRing.CompletedAway
open _root_.AdicRing.CompletedAway (liftAdic liftAdic_algebraMap)

namespace PaperLib.AdicRing.CompletedAway

/-! ### 1. Faithful flatness of finite Noetherian formal Zariski covers -/
section FaithfullyFlat

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsAdicRing A]

private theorem radical_le_of_isMaximal_of_isAdic {I : Ideal A} (hI : IsAdic I) (m : Ideal A)
    (hm : m.IsMaximal) : I.radical ≤ m := by
  have := hI.isAdicComplete
  have hle : I.radical ≤ Ideal.jacobson (⊥ : Ideal A) :=
    (Ideal.isRadical_jacobson ⊥).radical_le_iff.mpr
      (Ideal.jacobson_bot (R := A) ▸ IsAdicComplete.le_jacobson I)
  exact hle.trans (sInf_le ⟨bot_le, hm⟩)

/-- For any maximal ideal `m` of `A` and `f : A`, `m.map (algebraMap A (CompletedAway A f)) = ⊤`
iff `f ∈ m`. -/
theorem map_maximal_eq_top_iff {m : Ideal A} (hm : m.IsMaximal) (f : A) :
    m.map (algebraMap A (CompletedAway A f)) = ⊤ ↔ f ∈ m := by
  refine ⟨fun htop ↦ ?_, fun hf ↦ Ideal.eq_top_of_isUnit_mem _
    (Ideal.mem_map_of_mem _ hf) (isUnit_algebraMap_self A f)⟩
  by_contra hfm
  have := hm
  have hm_open : IsOpen (m : Set A) :=
    ((IsAdicRing.ideal_spec A).2.1.isOpen_iff_le_of_isRadical hm.isPrime.isRadical).mpr
      (Ideal.le_radical.trans
        (radical_le_of_isMaximal_of_isAdic (IsAdicRing.ideal_spec A).2.1 m hm))
  have : DiscreteTopology (A ⧸ m) := QuotientAddGroup.discreteTopology_iff.mpr hm_open
  let : Field (A ⧸ m) := Ideal.Quotient.field m
  have hmk_ne : Ideal.Quotient.mk m f ≠ 0 := by rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
  have hcont : Continuous (Ideal.Quotient.mk m) := continuous_quotient_mk'
  let φ := liftAdic (Ideal.Quotient.mk m) hcont (IsUnit.mk0 _ hmk_ne)
  have hker : m.map (algebraMap A (CompletedAway A f)) ≤ RingHom.ker φ :=
    Ideal.map_le_iff_le_comap.mpr fun a ha ↦ by
      rw [Ideal.mem_comap, RingHom.mem_ker, show φ (algebraMap A _ a) = Ideal.Quotient.mk m a from
        liftAdic_algebraMap _ hcont _ a, Ideal.Quotient.eq_zero_iff_mem.mpr ha]
  exact one_ne_zero (α := A ⧸ m) ((map_one φ).symm.trans (hker (htop ▸ Submodule.mem_top)))

private lemma pi_single_mem_ideal_map {ι : Type*} [DecidableEq ι]
    {R : Type*} [CommRing R] {S : ι → Type*} [∀ i, CommRing (S i)] [∀ i, Algebra R (S i)]
    (m : Ideal R) (i : ι) {y : S i} (hy : y ∈ m.map (algebraMap R (S i))) :
    Pi.single (M := S) i y ∈ m.map (algebraMap R (∀ j, S j)) := by
  refine Submodule.span_induction
    (p := fun z _ ↦ Pi.single (M := S) i z ∈ m.map (algebraMap R (∀ j, S j)))
    (fun z hz ↦ ?_) (by simp)
    (fun _ _ _ _ hx hy ↦ by rw [Pi.single_add]; exact add_mem hx hy)
    (fun c x _ hx ↦ ?_) hy
  · obtain ⟨a, ha, rfl⟩ := hz
    rw [show Pi.single (M := S) i (algebraMap R (S i) a) =
        Pi.single (M := S) i 1 * algebraMap R (∀ j, S j) a by
      ext j; rcases eq_or_ne j i with rfl | hij <;> simp [*]]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ ha)
  · rw [show Pi.single (M := S) i (c • x) =
        Pi.single (M := S) i c * Pi.single (M := S) i x by
      ext j; rcases eq_or_ne j i with rfl | hij <;> simp [*]]
    exact Ideal.mul_mem_left _ _ hx

section NoethCover

variable [IsNoetherianRing A] {ι : Type*} [Finite ι]

/-- Over a Noetherian complete adic ring `A`, `∀ i, CompletedAway A (f i)` is faithfully flat over
`A` iff `Ideal.span (Set.range f) ⊔ IsAdicRing.ideal A = ⊤`. -/
theorem faithfullyFlat_pi_iff (f : ι → A) :
    Module.FaithfullyFlat A (∀ i, CompletedAway A (f i)) ↔
      Ideal.span (Set.range f) ⊔ IsAdicRing.ideal A = ⊤ := by
  refine ⟨fun hff ↦ ?_, fun htop ↦ ?_⟩
  · -- Forward direction: if the cover is not formal-Zariski, pick a maximal ideal containing it.
    by_contra hne
    obtain ⟨m, hm, hle⟩ := (Ideal.span (Set.range f) ⊔ IsAdicRing.ideal A).exists_le_maximal hne
    have hfm (i : ι) : f i ∈ m :=
      hle (Ideal.mem_sup_left (Ideal.subset_span (Set.mem_range_self i)))
    have hcomap := m.comap_map_eq_self_of_faithfullyFlat (B := ∀ i, CompletedAway A (f i))
    have hmap_top : m.map (algebraMap A (∀ i, CompletedAway A (f i))) = ⊤ := by
      have := Fintype.ofFinite ι
      classical
      rw [Ideal.eq_top_iff_one, show (1 : ∀ i, CompletedAway A (f i)) =
        ∑ i, Pi.single (M := fun j ↦ CompletedAway A (f j)) i 1 by ext j; simp]
      refine sum_mem fun i _ ↦ pi_single_mem_ideal_map m i ?_
      rw [(map_maximal_eq_top_iff hm (f i)).mpr (hfm i)]
      exact Submodule.mem_top
    rw [hmap_top, Ideal.comap_top] at hcomap
    exact hm.ne_top hcomap.symm
  · -- Converse direction: each maximal ideal avoids at least one `f i`, so that factor stays
    -- proper under `m`.
    refine Module.FaithfullyFlat.pi_of_exists_submodule_ne_top fun m hm ↦ ?_
    have hnot_all : ¬ ∀ i, f i ∈ m := fun hall ↦ hm.ne_top (top_le_iff.mp
      (htop ▸ sup_le (Ideal.span_le.mpr (Set.range_subset_iff.mpr hall))
        (Ideal.le_radical.trans
          (radical_le_of_isMaximal_of_isAdic (IsAdicRing.ideal_spec A).2.1 m hm))))
    push Not at hnot_all
    obtain ⟨i, hi⟩ := hnot_all
    exact ⟨i, by rw [Ideal.smul_top_eq_map, Ne, Submodule.restrictScalars_eq_top_iff,
      map_maximal_eq_top_iff hm (f i)]; exact hi⟩

/-- Radical form of `PaperLib.AdicRing.CompletedAway.faithfullyFlat_pi_iff`. -/
theorem faithfullyFlat_pi_iff_radical_eq_top (f : ι → A) :
    Module.FaithfullyFlat A (∀ i, CompletedAway A (f i)) ↔
      (Ideal.span (Set.range f) ⊔ IsAdicRing.ideal A).radical = ⊤ :=
  (faithfullyFlat_pi_iff f).trans Ideal.radical_eq_top.symm

/-- Over a Noetherian complete adic ring `A`, a finite formal Zariski cover `f : ι → A` makes
`a ↦ fun i ↦ algebraMap A (CompletedAway A (f i)) a` injective. -/
theorem algebraMap_pi_injective {f : ι → A}
    (hcover : Ideal.span (Set.range f) ⊔ IsAdicRing.ideal A = ⊤) :
    Function.Injective (fun (a : A) i ↦ algebraMap A (CompletedAway A (f i)) a) :=
  have := (faithfullyFlat_pi_iff f).mpr hcover
  FaithfulSMul.algebraMap_injective A (∀ i, CompletedAway A (f i))

/-- Over a Noetherian complete adic ring `A`, a finite formal Zariski cover `f : ι → A` reflects
units. -/
theorem forall_isUnit_algebraMap_iff {f : ι → A}
    (hcover : Ideal.span (Set.range f) ⊔ IsAdicRing.ideal A = ⊤) {u : A} :
    (∀ i, IsUnit (algebraMap A (CompletedAway A (f i)) u)) ↔ IsUnit u :=
  have := (faithfullyFlat_pi_iff f).mpr hcover
  ⟨fun hu ↦ isUnit_of_map_unit (algebraMap A (∀ i, CompletedAway A (f i))) u (Pi.isUnit_iff.mpr hu),
    fun hu _ ↦ hu.map _⟩

end NoethCover

end FaithfullyFlat

/-! ### 2. Unconditional two-open formal Zariski sheaf glueing -/
section FormalZariskiGlueing

private theorem existsUnique_away_pair {R T : Type*} [CommRing R] [CommRing T] [Algebra R T]
    {r s : R} [IsLocalization.Away (r * s) T] (hrs : Ideal.span ({r, s} : Set R) = ⊤)
    (u : Localization.Away r) (v : Localization.Away s)
    (huv : IsLocalization.Away.awayToAwayRight r s (P := T) u =
      IsLocalization.Away.awayToAwayLeft s r (P := T) v) :
    ∃! a : R, algebraMap R (Localization.Away r) a = u ∧
      algebraMap R (Localization.Away s) a = v := by
  classical
  rcases eq_or_ne r s with rfl | hne
  · -- Case 1 (`r = s`): `r` is a unit, so `R ≃+* Localization.Away r ≃+* T`.
    have hr : IsUnit r := Ideal.span_singleton_eq_top.mp (by simpa using hrs)
    let eR := IsLocalization.atUnits R (Submonoid.powers r) (S := Localization.Away r)
      (by rintro _ ⟨n, rfl⟩; exact hr.pow n)
    let eT := IsLocalization.atUnits R (Submonoid.powers (r * r)) (S := T)
      (by rintro _ ⟨n, rfl⟩; exact (hr.mul hr).pow n)
    have hvu : eR.symm u = eR.symm v := eT.injective <| by
      change algebraMap R T (eR.symm u) = algebraMap R T (eR.symm v)
      rw [← IsLocalization.Away.awayToAwayRight_eq r r (P := T) (S := Localization.Away r),
        ← IsLocalization.Away.awayToAwayLeft_eq r r (P := T) (S := Localization.Away r)]
      exact (congrArg _ (eR.apply_symm_apply u)).trans
        (huv.trans (congrArg _ (eR.apply_symm_apply v)).symm)
    exact ⟨eR.symm u, ⟨eR.apply_symm_apply u, hvu ▸ eR.apply_symm_apply v⟩,
      fun a ha ↦ eR.injective (ha.1.trans (eR.apply_symm_apply u).symm)⟩
  · -- Case 2 (`r ≠ s`): invoke two-element Zariski sheaf glueing on `Spec R`.
    have htrans {P : Type _} [CommRing P] [Algebra R P] [IsLocalization.Away (r * s) P]
        {g₁ : Localization.Away r →+* P} {g₂ : Localization.Away s →+* P}
        (hg₁ : ∀ x, g₁ (algebraMap R _ x) = algebraMap R P x)
        (hg₂ : ∀ x, g₂ (algebraMap R _ x) = algebraMap R P x) : g₁ u = g₂ v := by
      let e := IsLocalization.algEquiv (Submonoid.powers (r * s)) T P
      have h1 : e.toRingHom.comp (IsLocalization.Away.awayToAwayRight r s (P := T)) = g₁ :=
        IsLocalization.ringHom_ext (Submonoid.powers r) <| RingHom.ext fun x ↦ by
          simp [IsLocalization.Away.awayToAwayRight_eq, hg₁]
      have h2 : e.toRingHom.comp (IsLocalization.Away.awayToAwayLeft s r (P := T)) = g₂ :=
        IsLocalization.ringHom_ext (Submonoid.powers s) <| RingHom.ext fun x ↦ by
          simp [IsLocalization.Away.awayToAwayLeft_eq, hg₂]
      simpa [← h1, ← h2] using congrArg e huv
    have hdiag (x : R) (w : Localization.Away x) :
        IsLocalization.Away.awayToAwayRight x x (P := Localization.Away (x * x)) w =
          IsLocalization.Away.awayToAwayLeft x x (P := Localization.Away (x * x)) w :=
      DFunLike.congr_fun (IsLocalization.ringHom_ext (Submonoid.powers x) <| RingHom.ext fun a ↦ by
        simp [IsLocalization.Away.awayToAwayRight_eq, IsLocalization.Away.awayToAwayLeft_eq]) w
    let f : ∀ a : ({r, s} : Set R), Localization.Away a.1 := fun ⟨x, hx⟩ ↦
      if h : x = r then h.symm ▸ u else (hx.resolve_left h).symm ▸ v
    obtain ⟨a, ha, huniq⟩ := Localization.existsUnique_algebraMap_eq_of_span_eq_top ({r, s} : Set R)
      hrs f fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ by
        rcases hx with hx | hx <;> rcases hy with hy | hy <;> subst x <;> subst y
        · simpa [f] using hdiag r u
        · simpa [f, hne.symm] using
            htrans (IsLocalization.Away.awayToAwayRight_eq r s)
              (IsLocalization.Away.awayToAwayLeft_eq s r)
        · have : IsLocalization.Away (r * s) (Localization.Away (s * r)) := by
            rw [mul_comm]; infer_instance
          simpa [f, hne.symm] using
            (htrans (IsLocalization.Away.awayToAwayLeft_eq r s)
              (IsLocalization.Away.awayToAwayRight_eq s r)).symm
        · simpa [f, hne.symm] using hdiag s v
    refine ⟨a, ⟨by simpa [f] using ha ⟨r, Set.mem_insert r {s}⟩,
      by simpa [f, hne.symm] using ha ⟨s, Set.mem_insert_of_mem r rfl⟩⟩, fun b hb ↦ huniq b ?_⟩
    rintro ⟨x, hx | hx⟩ <;> subst x
    · simpa [f] using hb.1
    · simpa [f, hne.symm] using hb.2

private lemma span_quotientMk_pair_eq_top {A : Type*} [CommRing A] (I : Ideal A) {f g : A}
    (hcover : Ideal.span ({f, g} : Set A) ⊔ I = ⊤) (n : ℕ) :
    Ideal.span ({Ideal.Quotient.mk (I ^ n) f,
      Ideal.Quotient.mk (I ^ n) g} : Set (A ⧸ I ^ n)) = ⊤ := by
  have hsup : Ideal.span ({f, g} : Set A) ⊔ I ^ n = ⊤ := by
    rw [← Ideal.radical_eq_top] at hcover ⊢
    refine top_unique (hcover ▸ Ideal.radical_le_radical_iff.mpr
      (sup_le (le_sup_left.trans Ideal.le_radical) ?_))
    rcases n with _ | n
    · rw [pow_zero, Ideal.one_eq_top, sup_top_eq, Ideal.radical_top]; exact le_top
    · exact fun x hx ↦ ⟨n + 1, Ideal.mem_sup_right (Ideal.pow_mem_pow hx (n + 1))⟩
  have hmap := congrArg (Ideal.map (Ideal.Quotient.mk (I ^ n))) hsup
  rwa [Ideal.map_top, Ideal.map_sup, Ideal.map_span, Set.image_insert_eq, Set.image_singleton,
    Ideal.map_quotient_self, sup_bot_eq] at hmap

private lemma map_pow_eq_bot_of_quotient_tower {A : Type*} [CommRing A] (I : Ideal A)
    {m n : ℕ} (hmn : m ≤ n) {B : Type*} [Semiring B] [Algebra A B]
    [Algebra (A ⧸ I ^ m) B] [IsScalarTower A (A ⧸ I ^ m) B] :
    (I ^ n).map (algebraMap A B) = ⊥ := by
  have hsub : (I ^ n).map (Ideal.Quotient.mk (I ^ m)) = ⊥ := eq_bot_iff.mpr
    (Ideal.map_quotient_self (I ^ m) ▸ Ideal.map_mono (Ideal.pow_le_pow_right hmn))
  rw [IsScalarTower.algebraMap_eq A (A ⧸ I ^ m) B, ← Ideal.map_map,
    Ideal.Quotient.algebraMap_eq, hsub, Ideal.map_bot]

private noncomputable def awayAlgHomOfQuotient {A T : Type*} [CommRing A] [CommRing T]
    [Algebra A T] (I : Ideal A) (n : ℕ) [Algebra (A ⧸ I ^ n) T]
    [IsScalarTower A (A ⧸ I ^ n) T] {x : A ⧸ I ^ n}
    (φ : Localization.Away x →+* T)
    (hφ : ∀ z, φ (algebraMap (A ⧸ I ^ n) _ z) = algebraMap (A ⧸ I ^ n) T z) :
    Localization.Away x →ₐ[A] T where
  toRingHom := φ
  commutes' a := by
    rw [IsScalarTower.algebraMap_apply A (A ⧸ I ^ n) (Localization.Away x),
      IsScalarTower.algebraMap_apply A (A ⧸ I ^ n) T]
    exact hφ _

section GlueHelpers

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsAdicRing A]

private lemma quotientPowEquiv_mk_algebraMap (x : A) (n : ℕ) (b : A) :
    quotientPowEquiv A x n (Ideal.Quotient.mk _ (algebraMap A (CompletedAway A x) b)) =
      algebraMap (A ⧸ IsAdicRing.ideal A ^ n)
        (Localization.Away (Ideal.Quotient.mk (IsAdicRing.ideal A ^ n) x))
        (Ideal.Quotient.mk (IsAdicRing.ideal A ^ n) b) :=
  ((quotientPowEquiv A x n).commutes b).trans
    (IsScalarTower.algebraMap_apply A (A ⧸ IsAdicRing.ideal A ^ n) _ b)

private lemma factorPow_eq_of_quotientPowEquiv_eq {m n : ℕ} (hmn : m ≤ n) (x : A)
    (w : CompletedAway A x) (c : A ⧸ IsAdicRing.ideal A ^ n)
    (hc : algebraMap (A ⧸ IsAdicRing.ideal A ^ n)
        (Localization.Away (Ideal.Quotient.mk (IsAdicRing.ideal A ^ n) x)) c =
      quotientPowEquiv A x n (Ideal.Quotient.mk _ w)) :
    algebraMap (A ⧸ IsAdicRing.ideal A ^ m)
        (Localization.Away (Ideal.Quotient.mk (IsAdicRing.ideal A ^ m) x))
        (Ideal.Quotient.factorPow (IsAdicRing.ideal A) hmn c) =
      quotientPowEquiv A x m (Ideal.Quotient.mk _ w) := by
  let I := IsAdicRing.ideal A
  let hm_unit : IsUnit
      (((algebraMap (A ⧸ I ^ m) (Localization.Away (Ideal.Quotient.mk (I ^ m) x))).comp
        (Ideal.Quotient.factorPow I hmn)) (Ideal.Quotient.mk (I ^ n) x)) :=
    IsLocalization.Away.algebraMap_isUnit (Ideal.Quotient.mk (I ^ m) x)
  let redx : Localization.Away (Ideal.Quotient.mk (I ^ n) x) →ₐ[A]
      Localization.Away (Ideal.Quotient.mk (I ^ m) x) :=
    { toRingHom := IsLocalization.Away.lift (Ideal.Quotient.mk (I ^ n) x) hm_unit
      commutes' := fun a ↦ by
        rw [IsScalarTower.algebraMap_apply A (A ⧸ I ^ n)]
        exact IsLocalization.Away.lift_eq _ hm_unit (algebraMap A (A ⧸ I ^ n) a) }
  have hpow : (I ^ n).map (algebraMap A (Localization.Away (Ideal.Quotient.mk (I ^ m) x))) = ⊥ :=
    map_pow_eq_bot_of_quotient_tower I hmn
  have hred_eq := DFunLike.congr_fun (algHom_ext_of_map_pow_eq_bot hpow
    (redx.comp ((quotientPowEquiv A x n).toAlgHom.comp (Ideal.Quotient.mkₐ A _)))
    ((quotientPowEquiv A x m).toAlgHom.comp (Ideal.Quotient.mkₐ A _))) w
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Ideal.Quotient.mkₐ_eq_mk] at hred_eq
  exact (IsLocalization.Away.lift_eq _ hm_unit c).symm.trans ((congrArg redx hc).trans hred_eq)

private lemma algebraMap_eq_of_forall_quotientPowEquiv (x a : A) (w : CompletedAway A x)
    (ha : ∀ n, algebraMap (A ⧸ IsAdicRing.ideal A ^ n)
        (Localization.Away (Ideal.Quotient.mk (IsAdicRing.ideal A ^ n) x))
        (Ideal.Quotient.mk (IsAdicRing.ideal A ^ n) a) =
      quotientPowEquiv A x n (Ideal.Quotient.mk _ w)) :
    algebraMap A (CompletedAway A x) a = w := by
  have := (isAdic A x).isAdicComplete
  refine (IsHausdorff.eq_iff_smodEq
    (I := (IsAdicRing.ideal A).map (algebraMap A (CompletedAway A x)))).mpr fun n ↦ ?_
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← Ideal.Quotient.eq]
  exact (quotientPowEquiv A x n).injective ((quotientPowEquiv_mk_algebraMap x n a).trans (ha n))

end GlueHelpers

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsAdicRing A]

/-- Equivalence between `Ideal.span {f, g} ⊔ IsAdicRing.ideal A = ⊤` and
`1 ∈ (Ideal.span {f, g} ⊔ IsAdicRing.ideal A).radical`. -/
theorem span_pair_sup_ideal_eq_top_iff_one_mem_radical {f g : A} :
    Ideal.span ({f, g} : Set A) ⊔ IsAdicRing.ideal A = ⊤ ↔
      (1 : A) ∈ (Ideal.span ({f, g} : Set A) ⊔ IsAdicRing.ideal A).radical :=
  Ideal.radical_eq_top.symm.trans (Ideal.eq_top_iff_one _)

/-- **Formal Zariski sheaf glueing for two basic opens** (without any Noetherian assumption): if
`Ideal.span {f, g} ⊔ IsAdicRing.ideal A = ⊤` and `u`, `v` agree on `D(f * g)`, a unique `a : A`
restricts to `u` and `v`. -/
theorem existsUnique_of_restrict_eq {f g : A}
    (hcover : Ideal.span ({f, g} : Set A) ⊔ IsAdicRing.ideal A = ⊤)
    (u : CompletedAway A f) (v : CompletedAway A g)
    (hf : f * g ∈ (Ideal.span {f} ⊔ IsAdicRing.ideal A).radical :=
      Ideal.le_radical (Ideal.mem_sup_left (Ideal.mem_span_singleton.mpr (dvd_mul_right f g))))
    (hg : f * g ∈ (Ideal.span {g} ⊔ IsAdicRing.ideal A).radical :=
      Ideal.le_radical (Ideal.mem_sup_left (Ideal.mem_span_singleton.mpr (dvd_mul_left g f))))
    (huv : restrict hf u = restrict hg v) :
    ∃! a : A, algebraMap A (CompletedAway A f) a = u ∧ algebraMap A (CompletedAway A g) a = v := by
  set I := IsAdicRing.ideal A
  have : IsAdicComplete I A := (IsAdicRing.ideal_spec A).2.2
  -- Step 1: Reduce the cover modulo `I ^ n` and relate localizations of `A ⧸ I ^ n`.
  have hspan_n (n : ℕ) := span_quotientMk_pair_eq_top I hcover n
  have hloc_mul (n : ℕ) :
      IsLocalization.Away (Ideal.Quotient.mk (I ^ n) f * Ideal.Quotient.mk (I ^ n) g)
        (Localization.Away (Ideal.Quotient.mk (I ^ n) (f * g))) := by rw [← map_mul]; infer_instance
  -- Step 2: Check compatibility of `u mod I ^ n` and `v mod I ^ n` in `(A ⧸ I ^ n)_{fg}`.
  have hcompat (n : ℕ) :
      let := hloc_mul n
      IsLocalization.Away.awayToAwayRight (Ideal.Quotient.mk (I ^ n) f)
          (Ideal.Quotient.mk (I ^ n) g) (P := Localization.Away (Ideal.Quotient.mk (I ^ n) (f * g)))
          (quotientPowEquiv A f n (Ideal.Quotient.mk _ u)) =
        IsLocalization.Away.awayToAwayLeft (Ideal.Quotient.mk (I ^ n) g)
          (Ideal.Quotient.mk (I ^ n) f) (P := Localization.Away (Ideal.Quotient.mk (I ^ n) (f * g)))
          (quotientPowEquiv A g n (Ideal.Quotient.mk _ v)) := by
    let := hloc_mul n
    let T := Localization.Away (Ideal.Quotient.mk (I ^ n) (f * g))
    let fn := Ideal.Quotient.mk (I ^ n) f; let gn := Ideal.Quotient.mk (I ^ n) g
    let rRight : Localization.Away fn →ₐ[A] T :=
      awayAlgHomOfQuotient I n (IsLocalization.Away.awayToAwayRight fn gn (P := T))
        (IsLocalization.Away.awayToAwayRight_eq fn gn)
    let rLeft : Localization.Away gn →ₐ[A] T :=
      awayAlgHomOfQuotient I n (IsLocalization.Away.awayToAwayLeft gn fn (P := T))
        (IsLocalization.Away.awayToAwayLeft_eq gn fn)
    have hpow_bot : (I ^ n).map (algebraMap A T) = ⊥ :=
      map_pow_eq_bot_of_quotient_tower I (le_refl n)
    have hlu := DFunLike.congr_fun (algHom_ext_of_map_pow_eq_bot hpow_bot
      (rRight.comp ((quotientPowEquiv A f n).toAlgHom.comp (Ideal.Quotient.mkₐ A _)))
      ((quotientPowEquiv A (f * g) n).toAlgHom.comp
        ((Ideal.Quotient.mkₐ A _).comp (restrict hf)))) u
    have hrv := DFunLike.congr_fun (algHom_ext_of_map_pow_eq_bot hpow_bot
      (rLeft.comp ((quotientPowEquiv A g n).toAlgHom.comp (Ideal.Quotient.mkₐ A _)))
      ((quotientPowEquiv A (f * g) n).toAlgHom.comp
        ((Ideal.Quotient.mkₐ A _).comp (restrict hg)))) v
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Ideal.Quotient.mkₐ_eq_mk] at hlu hrv
    exact hlu.trans (huv ▸ hrv.symm)
  -- Step 3: Glue at each discrete level `A ⧸ I ^ n` and show transition compatibility.
  choose an han han_uniq using fun n ↦
    let := hloc_mul n; existsUnique_away_pair (hspan_n n) _ _ (hcompat n)
  have hfactor {m n : ℕ} (hmn : m ≤ n) : Ideal.Quotient.factorPow I hmn (an n) = an m :=
    han_uniq m _ ⟨factorPow_eq_of_quotientPowEquiv_eq hmn f u (an n) (han n).1,
      factorPow_eq_of_quotientPowEquiv_eq hmn g v (an n) (han n).2⟩
  -- Step 4: Lift `(an n)` to an `I`-adic Cauchy sequence in `A` and pass to its limit `a`.
  choose a_seq ha_seq using fun n ↦ Ideal.Quotient.mk_surjective (an n)
  obtain ⟨a, ha⟩ := IsPrecomplete.prec inferInstance
    ((AdicCompletion.isAdicCauchy_iff I A a_seq).mpr fun n ↦ by
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← Ideal.Quotient.eq]
      have hf_step := hfactor n.le_succ; rwa [← ha_seq (n + 1), ← ha_seq n, eq_comm] at hf_step)
  have hmk_a (n : ℕ) : Ideal.Quotient.mk (I ^ n) a = an n := by
    rw [← ha_seq n, eq_comm, Ideal.Quotient.eq]
    have hn := ha n; rwa [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at hn
  -- Step 5: Verify restrictions and uniqueness via `I`-adic separatedness.
  refine ⟨a, ⟨algebraMap_eq_of_forall_quotientPowEquiv f a u fun n ↦ (hmk_a n).symm ▸ (han n).1,
      algebraMap_eq_of_forall_quotientPowEquiv g a v fun n ↦ (hmk_a n).symm ▸ (han n).2⟩,
    fun b ⟨hbu, hbv⟩ ↦ (IsHausdorff.eq_iff_smodEq (I := I)).mpr fun n ↦ ?_⟩
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← Ideal.Quotient.eq, hmk_a n]
  exact han_uniq n (Ideal.Quotient.mk (I ^ n) b)
    ⟨(quotientPowEquiv_mk_algebraMap f n b).symm.trans (by rw [hbu]),
      (quotientPowEquiv_mk_algebraMap g n b).symm.trans (by rw [hbv])⟩

/-- Without any Noetherian assumption on `A`, if `Ideal.span {f, g} ⊔ IsAdicRing.ideal A = ⊤`, then
`a ↦ (algebraMap A (CompletedAway A f) a, algebraMap A (CompletedAway A g) a)` is injective. -/
theorem prod_algebraMap_injective {f g : A}
    (hcover : Ideal.span ({f, g} : Set A) ⊔ IsAdicRing.ideal A = ⊤) :
    Function.Injective (fun a : A ↦
      (algebraMap A (CompletedAway A f) a, algebraMap A (CompletedAway A g) a)) := fun x y hxy ↦
  (existsUnique_of_restrict_eq hcover _ _
    (huv := by rw [AlgHom.commutes, AlgHom.commutes])).unique
    ⟨rfl, rfl⟩ ⟨(congrArg Prod.fst hxy).symm, (congrArg Prod.snd hxy).symm⟩

/-- Exactness at `CompletedAway A f × CompletedAway A g` of the two-open sheaf sequence. -/
theorem restrict_eq_iff_exists {f g : A}
    (hcover : Ideal.span ({f, g} : Set A) ⊔ IsAdicRing.ideal A = ⊤)
    (u : CompletedAway A f) (v : CompletedAway A g)
    (hf : f * g ∈ (Ideal.span {f} ⊔ IsAdicRing.ideal A).radical :=
      Ideal.le_radical (Ideal.mem_sup_left (Ideal.mem_span_singleton.mpr (dvd_mul_right f g))))
    (hg : f * g ∈ (Ideal.span {g} ⊔ IsAdicRing.ideal A).radical :=
      Ideal.le_radical (Ideal.mem_sup_left (Ideal.mem_span_singleton.mpr (dvd_mul_left g f)))) :
    restrict hf u = restrict hg v ↔
      ∃ a : A, algebraMap A (CompletedAway A f) a = u ∧ algebraMap A (CompletedAway A g) a = v :=
  ⟨fun huv ↦ (existsUnique_of_restrict_eq hcover u v hf hg huv).exists,
    fun ⟨a, hau, hav⟩ ↦ by rw [← hau, ← hav, AlgHom.commutes, AlgHom.commutes]⟩

/-- Glued global element `a : A` extracted from compatible sections over `D(f) ∪ D(g) = Spf A`. -/
noncomputable def glue {f g : A} (hcover : Ideal.span ({f, g} : Set A) ⊔ IsAdicRing.ideal A = ⊤)
    (u : CompletedAway A f) (v : CompletedAway A g)
    (hf : f * g ∈ (Ideal.span {f} ⊔ IsAdicRing.ideal A).radical :=
      Ideal.le_radical (Ideal.mem_sup_left (Ideal.mem_span_singleton.mpr (dvd_mul_right f g))))
    (hg : f * g ∈ (Ideal.span {g} ⊔ IsAdicRing.ideal A).radical :=
      Ideal.le_radical (Ideal.mem_sup_left (Ideal.mem_span_singleton.mpr (dvd_mul_left g f))))
    (huv : restrict hf u = restrict hg v) : A :=
  Classical.choose (existsUnique_of_restrict_eq hcover u v hf hg huv).exists

section GlueAPI

variable {f g : A} (hcover : Ideal.span ({f, g} : Set A) ⊔ IsAdicRing.ideal A = ⊤)
  (u : CompletedAway A f) (v : CompletedAway A g)
  (hf : f * g ∈ (Ideal.span {f} ⊔ IsAdicRing.ideal A).radical)
  (hg : f * g ∈ (Ideal.span {g} ⊔ IsAdicRing.ideal A).radical)
  (huv : restrict hf u = restrict hg v)

/-- Unfolding equation for `PaperLib.AdicRing.CompletedAway.glue`. -/
theorem glue_def : glue hcover u v hf hg huv =
    Classical.choose (existsUnique_of_restrict_eq hcover u v hf hg huv).exists := by rfl

/-- Characteristic specification of `PaperLib.AdicRing.CompletedAway.glue`. -/
theorem glue_spec : algebraMap A (CompletedAway A f) (glue hcover u v hf hg huv) = u ∧
    algebraMap A (CompletedAway A g) (glue hcover u v hf hg huv) = v :=
  Classical.choose_spec (existsUnique_of_restrict_eq hcover u v hf hg huv).exists

/-- The glued element restricts to `u` in `CompletedAway A f`. -/
@[simp, grind =] theorem algebraMap_glue_left :
    algebraMap A (CompletedAway A f) (glue hcover u v hf hg huv) = u :=
  (glue_spec hcover u v hf hg huv).1

/-- The glued element restricts to `v` in `CompletedAway A g`. -/
@[simp, grind =] theorem algebraMap_glue_right :
    algebraMap A (CompletedAway A g) (glue hcover u v hf hg huv) = v :=
  (glue_spec hcover u v hf hg huv).2

/-- Uniqueness equation for `PaperLib.AdicRing.CompletedAway.glue`. -/
theorem glue_eq_of_algebraMap_eq {a : A}
    (hau : algebraMap A (CompletedAway A f) a = u) (hav : algebraMap A (CompletedAway A g) a = v) :
    a = glue hcover u v hf hg huv :=
  (existsUnique_of_restrict_eq hcover u v hf hg huv).unique ⟨hau, hav⟩
    (glue_spec hcover u v hf hg huv)

end GlueAPI

end FormalZariskiGlueing

/-! ### 3. Non-vacuity and non-degeneracy witness on `ℤ_[2]⟨X⟩` -/
section Witnesses

open TauCeti.Huber

/-- Non-vacuity and non-degeneracy witness on `ℤ_[2]⟨X⟩`: there exist a Noetherian complete adic
ring `A` and `f, g : A` forming a formal Zariski cover `Ideal.span {f, g} ⊔ I = ⊤` with
`CompletedAway A f` and `CompletedAway A g` both nontrivial and incomparable (`D(f) ⊈ D(g)` and
`D(g) ⊈ D(f)`). -/
theorem exists_nontrivial_incomparable_formal_cover :
    ∃ (A : Type) (_ : CommRing A) (_ : TopologicalSpace A) (_ : IsTopologicalRing A)
      (_ : IsAdicRing A) (_ : IsNoetherianRing A) (f g : A),
      Nontrivial A ∧ Nontrivial (CompletedAway A f) ∧ Nontrivial (CompletedAway A g) ∧
      Ideal.span ({f, g} : Set A) ⊔ IsAdicRing.ideal A = ⊤ ∧
      Module.FaithfullyFlat A (∀ i : Fin 2, CompletedAway A (![f, g] i)) ∧
      ¬ Nonempty (CompletedAway A f →ₐ[A] CompletedAway A g) ∧
      ¬ Nonempty (CompletedAway A g →ₐ[A] CompletedAway A f) := by
  -- Step 1: Construct `A = ℤ_[2]⟨X⟩`, a Noetherian complete adic ring, and evaluations at `1`, `0`.
  have : IsAdicRing ℤ_[2] :=
    ⟨IsLocalRing.maximalIdeal ℤ_[2],
      by rw [_root_.PadicInt.maximalIdeal_eq_span_p]; exact Submodule.fg_span_singleton _,
      TauCeti.Huber.PadicInt.isAdic_maximalIdeal, inferInstance⟩
  let A := restrictedMvPowerSeriesCompletion 1 ℤ_[2]
  have hnoeth : IsNoetherianRing A :=
    isNoetherianRing_restrictedMvPowerSeriesCompletion_of_isAdic 1
      TauCeti.Huber.PadicInt.isAdic_maximalIdeal
  let X : A := ((weightedX _ isWeightFamily_one_weight 0 :
    weightedRestrictedSubring (fun _ : Fin 1 ↦ ({1} : Set ℤ_[2])) isWeightFamily_one_weight) : A)
  obtain ⟨ev1, ⟨hev1_c, -, hev1_X⟩, -⟩ :=
    existsUnique_continuous_ringHom_restrictedMvPowerSeriesCompletion_of_isLinearTopology
      (k := 1) (φ := RingHom.id ℤ_[2]) continuous_id (fun _ ↦ (1 : ℤ_[2]))
  obtain ⟨ev0, ⟨hev0_c, -, hev0_X⟩, -⟩ :=
    existsUnique_continuous_ringHom_restrictedMvPowerSeriesCompletion_of_isLinearTopology
      (k := 1) (φ := RingHom.id ℤ_[2]) continuous_id (fun _ ↦ (0 : ℤ_[2]))
  let φ1 : CompletedAway A X →+* ℤ_[2] := lift ev1 hev1_c (by rw [hev1_X 0]; exact isUnit_one)
  let φ0 : CompletedAway A (1 - X) →+* ℤ_[2] :=
    lift ev0 hev0_c (by rw [map_sub, map_one, hev0_X 0, sub_zero]; exact isUnit_one)
  -- Step 2: Verify the formal Zariski cover `{X, 1 - X}` and faithful flatness.
  have hcover : Ideal.span ({X, 1 - X} : Set A) ⊔ IsAdicRing.ideal A = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    have hmem : X + (1 - X) ∈ Ideal.span ({X, 1 - X} : Set A) :=
      add_mem (Ideal.subset_span (Set.mem_insert X {1 - X}))
        (Ideal.subset_span (Set.mem_insert_of_mem X (Set.mem_singleton (1 - X))))
    rw [add_sub_cancel] at hmem
    exact Ideal.mem_sup_left hmem
  have hrange : Set.range (![X, 1 - X] : Fin 2 → A) = ({X, 1 - X} : Set A) := by
    ext z
    simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_insert_iff, Set.mem_singleton_iff, eq_comm]
  refine ⟨A, inferInstance, inferInstance, inferInstance, inferInstance, hnoeth, X, 1 - X,
    ev1.domain_nontrivial, φ1.domain_nontrivial, φ0.domain_nontrivial, hcover,
    (faithfullyFlat_pi_iff _).mpr (hrange ▸ hcover), ?_, ?_⟩
  -- Step 3: Show `CompletedAway A X` and `CompletedAway A (1 - X)` admit no maps either way.
  · rw [nonempty_algHom_iff, ← isUnit_algebraMap_iff]
    intro hu; have hmap := hu.map φ0; rw [lift_algebraMap, hev0_X 0] at hmap
    exact not_isUnit_zero hmap
  · rw [nonempty_algHom_iff, ← isUnit_algebraMap_iff]
    intro hu; have hmap := hu.map φ1
    rw [lift_algebraMap, map_sub, map_one, hev1_X 0, sub_self] at hmap
    exact not_isUnit_zero hmap

end Witnesses

end PaperLib.AdicRing.CompletedAway
end
