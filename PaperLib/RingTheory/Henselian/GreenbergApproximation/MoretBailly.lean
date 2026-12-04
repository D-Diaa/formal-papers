/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.Henselian.GreenbergApproximation.Defs
public import Mathlib.FieldTheory.Perfect
public import Mathlib.FieldTheory.TranscendentalSeparable
public import Mathlib.RingTheory.Henselian
public import Mathlib.Topology.Algebra.Valued.ValuedField

import PaperLib.FieldTheory.Separable.MacLane
import PaperLib.RingTheory.Henselian.GreenbergApproximation.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.PowerBasis
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.Algebra.UniformRing
import Mathlib.Topology.UniformSpace.Cauchy

/-!
# Moret-Bailly's Greenberg Approximation Theorem

This module proves Laurent Moret-Bailly's general valuation-ring Greenberg approximation theorem
(Moret-Bailly 2012, Theorem 1.2) unconditionally from standard Lean axioms on valuation domains and
derives its immediate corollaries over perfect fraction fields, in characteristic zero, and for
lifting homomorphisms out of finitely presented algebras (callers stating
`Algebra.IsTranscendentalSeparable (FractionRing V) (...).Completion` need `open scoped PaperLib`).

## Main declarations

* `PaperLib.ValuationRing.hasGreenbergApproximation_of_isTranscendentalSeparable_completion`: every
  Henselian valuation domain `V` whose completed fraction field
  `(ValuationRing.valuation V (FractionRing V)).Completion` is transcendentally separable over
  `FractionRing V` satisfies `PaperLib.ValuationRing.HasGreenbergApproximation V`.
* `PaperLib.ValuationRing.hasGreenbergApproximation_of_perfectField`: every Henselian valuation
  domain `V` with `PerfectField (FractionRing V)` satisfies
  `PaperLib.ValuationRing.HasGreenbergApproximation V`.
* `PaperLib.ValuationRing.hasGreenbergApproximation_of_charZero`: every characteristic-zero
  Henselian valuation domain `V` satisfies `PaperLib.ValuationRing.HasGreenbergApproximation V`.
* Morphism-lifting form of Moret-Bailly's Greenberg approximation theorem for arbitrary finitely
  presented `V`-algebras `B`:
`PaperLib.ValuationRing.exists_algHom_of_finitePresentation_of_isTranscendentalSeparable_completion`
-/

public section

open Filter Polynomial Topology
open scoped TensorProduct IntermediateField

universe u w

namespace PaperLib

open scoped PaperLib

namespace ValuationRing

/-! ### Private Section 1: Ultrapowers of Henselian valuation domains and the separation ideal -/

section UltrapowerHenselian

private lemma germ_coe_dvd_coe_iff {U M : Type*} {l : Filter U} [Monoid M] {f g : U → M} :
    (↑f : Filter.Germ l M) ∣ ↑g ↔ ∀ᶠ u in l, f u ∣ g u := by
  constructor
  · rintro ⟨c, hc⟩
    induction c using Filter.Germ.inductionOn with | h c =>
    rw [← Filter.Germ.coe_mul, Filter.Germ.coe_eq] at hc
    exact hc.mono fun u hu ↦ ⟨c u, hu⟩
  · intro h
    classical
    let c : U → M := fun u ↦ if hu : f u ∣ g u then hu.choose else 1
    refine ⟨↑c, Filter.Germ.coe_eq.mpr (h.mono fun u hu ↦ ?_)⟩
    change g u = f u * (if h' : f u ∣ g u then h'.choose else 1)
    rw [dite_eq_left_of_eq_true (eq_true hu)]
    exact hu.choose_spec

private lemma germ_const_dvd_const_iff {U M : Type*} {l : Filter U} [NeBot l] [Monoid M]
    {a b : M} :
    (↑(fun _ : U ↦ a) : Filter.Germ l M) ∣ ↑(fun _ : U ↦ b) ↔ a ∣ b := by
  rw [germ_coe_dvd_coe_iff, eventually_const]

private lemma germ_isUnit_coe_iff {U M : Type*} {l : Filter U} [Monoid M] {f : U → M} :
    IsUnit (↑f : Filter.Germ l M) ↔ ∀ᶠ u in l, IsUnit (f u) := by
  constructor
  · rintro ⟨⟨x, y, hxy, hyx⟩, rfl⟩
    induction y using Filter.Germ.inductionOn with | h g =>
    change (↑(f * g) : Filter.Germ l M) = ↑(1 : U → M) at hxy
    change (↑(g * f) : Filter.Germ l M) = ↑(1 : U → M) at hyx
    rw [Filter.Germ.coe_eq] at hxy hyx
    filter_upwards [hxy, hyx] with u h₁ h₂
    exact ⟨⟨f u, g u, h₁, h₂⟩, rfl⟩
  · intro h
    classical
    let g : U → M := fun u ↦ if hu : IsUnit (f u) then ↑hu.unit⁻¹ else 1
    refine ⟨⟨↑f, ↑g, Filter.Germ.coe_eq.mpr ?_, Filter.Germ.coe_eq.mpr ?_⟩, rfl⟩
    · exact h.mono fun u hu ↦ by
        change f u * g u = 1
        simp only [g, dite_eq_left_of_eq_true (eq_true hu), IsUnit.mul_val_inv]
    · exact h.mono fun u hu ↦ by
        change g u * f u = 1
        simp only [g, dite_eq_left_of_eq_true (eq_true hu), IsUnit.val_inv_mul]

private instance germ_isDomain {U R : Type*} (𝒰 : Ultrafilter U) [CommRing R] [IsDomain R] :
    IsDomain (Filter.Germ (𝒰 : Filter U) R) := by
  have : NoZeroDivisors (Filter.Germ (𝒰 : Filter U) R) :=
    { eq_zero_or_eq_zero_of_mul_eq_zero := fun {x y} ↦ by
        induction x using Filter.Germ.inductionOn with | h f =>
        induction y using Filter.Germ.inductionOn with | h g =>
        change (↑(f * g) : Filter.Germ (𝒰 : Filter U) R) = ↑(0 : U → R) →
          (↑f : Filter.Germ (𝒰 : Filter U) R) = ↑(0 : U → R) ∨
            (↑g : Filter.Germ (𝒰 : Filter U) R) = ↑(0 : U → R)
        simp only [Filter.Germ.coe_eq]
        exact fun h ↦ Ultrafilter.eventually_or.mp (h.mono fun _ hu ↦ mul_eq_zero.mp hu) }
  exact NoZeroDivisors.to_isDomain _

private instance germ_valuationRing {U V : Type*} (𝒰 : Ultrafilter U) [CommRing V] [IsDomain V]
    [ValuationRing V] :
    ValuationRing (Filter.Germ (𝒰 : Filter U) V) := by
  have _ : PreValuationRing (Filter.Germ (𝒰 : Filter U) V) :=
    { cond' := fun x y ↦ by
        induction x using Filter.Germ.inductionOn with | h f =>
        induction y using Filter.Germ.inductionOn with | h g =>
        have htot : ∀ᶠ u in (𝒰 : Filter U), f u ∣ g u ∨ g u ∣ f u :=
          Eventually.of_forall fun u ↦ ValuationRing.dvd_total (f u) (g u)
        rcases Ultrafilter.eventually_or.mp htot with h₁ | h₂
        · obtain ⟨c, hc⟩ := germ_coe_dvd_coe_iff.mpr h₁
          exact ⟨c, Or.inl hc.symm⟩
        · obtain ⟨c, hc⟩ := germ_coe_dvd_coe_iff.mpr h₂
          exact ⟨c, Or.inr hc.symm⟩ }
  exact {}

private lemma germ_sum_eval_coe {U R : Type*} {l : Filter U} [CommSemiring R]
    (c : ℕ → U → R) (a : U → R) :
    ∀ n : ℕ,
      (∑ k ∈ Finset.range n,
          Polynomial.C (↑(c k) : Filter.Germ l R) * Polynomial.X ^ k).eval (↑a) =
        (↑(fun u ↦ (∑ k ∈ Finset.range n,
          Polynomial.C (c k u) * Polynomial.X ^ k).eval (a u)) : Filter.Germ l R)
  | 0 => by simp; rfl
  | n + 1 => by
    rw [Finset.sum_range_succ, Polynomial.eval_add, germ_sum_eval_coe c a n,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    simp only [Finset.sum_range_succ, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rfl

private lemma germ_poly_eval_coe {U R : Type*} {l : Filter U} [CommSemiring R]
    (c : ℕ → U → R) (d : ℕ) (a : U → R) :
    (Polynomial.X ^ d + ∑ k ∈ Finset.range d,
        Polynomial.C (↑(c k) : Filter.Germ l R) * Polynomial.X ^ k).eval (↑a) =
      (↑(fun u ↦ (Polynomial.X ^ d + ∑ k ∈ Finset.range d,
        Polynomial.C (c k u) * Polynomial.X ^ k).eval (a u)) : Filter.Germ l R) := by
  rw [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, germ_sum_eval_coe]
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X]
  rfl

private lemma germ_sum_deriv_eval_coe {U R : Type*} {l : Filter U} [CommSemiring R]
    (c : ℕ → U → R) (a : U → R) :
    ∀ n : ℕ,
      (∑ k ∈ Finset.range n,
          Polynomial.C (↑(c k) : Filter.Germ l R) * Polynomial.X ^ k).derivative.eval (↑a) =
        (↑(fun u ↦ (∑ k ∈ Finset.range n,
          Polynomial.C (c k u) * Polynomial.X ^ k).derivative.eval (a u)) : Filter.Germ l R)
  | 0 => by simp; rfl
  | n + 1 => by
    rw [Finset.sum_range_succ, map_add, Polynomial.eval_add, germ_sum_deriv_eval_coe c a n,
      Polynomial.derivative_C_mul_X_pow, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    simp only [Finset.sum_range_succ, map_add, Polynomial.eval_add,
      Polynomial.derivative_C_mul_X_pow, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    rfl

private lemma germ_poly_deriv_eval_coe {U R : Type*} {l : Filter U} [CommSemiring R]
    (c : ℕ → U → R) (d : ℕ) (a : U → R) :
    (Polynomial.X ^ d + ∑ k ∈ Finset.range d,
        Polynomial.C (↑(c k) : Filter.Germ l R) * Polynomial.X ^ k).derivative.eval (↑a) =
      (↑(fun u ↦ (Polynomial.X ^ d + ∑ k ∈ Finset.range d,
        Polynomial.C (c k u) * Polynomial.X ^ k).derivative.eval (a u)) : Filter.Germ l R) := by
  rw [map_add, Polynomial.eval_add, Polynomial.derivative_X_pow, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, germ_sum_deriv_eval_coe]
  simp only [map_add, Polynomial.eval_add, Polynomial.derivative_X_pow, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rfl

private instance germ_henselianLocalRing {U V : Type*} (𝒰 : Ultrafilter U) [CommRing V]
    [IsDomain V] [ValuationRing V] [HenselianLocalRing V] :
    HenselianLocalRing (Filter.Germ (𝒰 : Filter U) V) := by
  classical
  refine { is_henselian := fun f hf_monic a₀ hfa₀ hderiv ↦ ?_ }
  let d := f.natDegree
  let c : ℕ → U → V := fun k ↦ Quotient.out (f.coeff k)
  have hc : ∀ k, (↑(c k) : Filter.Germ (𝒰 : Filter U) V) = f.coeff k :=
    fun k ↦ Quotient.out_eq _
  have hf_eq : f = Polynomial.X ^ d + ∑ k ∈ Finset.range d,
      Polynomial.C (↑(c k) : Filter.Germ (𝒰 : Filter U) V) * Polynomial.X ^ k := by
    conv_lhs => rw [f.as_sum_range_C_mul_X_pow]
    rw [Finset.sum_range_succ, add_comm]
    have hlead : f.coeff f.natDegree = 1 := hf_monic.leadingCoeff
    rw [hlead, map_one, one_mul]
    simp only [d, hc]
  let α₀ : U → V := Quotient.out a₀
  have hα₀ : (↑α₀ : Filter.Germ (𝒰 : Filter U) V) = a₀ := Quotient.out_eq a₀
  let fu : U → V[X] := fun u ↦
    Polynomial.X ^ d + ∑ k ∈ Finset.range d, Polynomial.C (c k u) * Polynomial.X ^ k
  have hfu_monic : ∀ u, (fu u).Monic := fun u ↦
    Polynomial.monic_X_pow_add (lt_of_le_of_lt (Polynomial.degree_sum_le _ _) <|
      (Finset.sup_lt_iff (WithBot.bot_lt_coe d)).mpr fun k hk ↦
        lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _)
          (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hk)))
  have hev_max : ∀ᶠ u in (𝒰 : Filter U), (fu u).eval (α₀ u) ∈ IsLocalRing.maximalIdeal V := by
    have hnu : ¬ IsUnit (f.eval a₀) := (IsLocalRing.mem_maximalIdeal _).mp hfa₀
    rw [hf_eq, ← hα₀, germ_poly_eval_coe, germ_isUnit_coe_iff, ← Ultrafilter.eventually_not] at hnu
    exact hnu.mono fun u hu ↦ (IsLocalRing.mem_maximalIdeal _).mpr hu
  have hder_unit : ∀ᶠ u in (𝒰 : Filter U), IsUnit ((fu u).derivative.eval (α₀ u)) := by
    rwa [hf_eq, ← hα₀, germ_poly_deriv_eval_coe, germ_isUnit_coe_iff] at hderiv
  have hboth := hev_max.and hder_unit
  let α : U → V := fun u ↦
    if hu : (fu u).eval (α₀ u) ∈ IsLocalRing.maximalIdeal V ∧
        IsUnit ((fu u).derivative.eval (α₀ u)) then
      (HenselianLocalRing.is_henselian (fu u) (hfu_monic u) (α₀ u) hu.1 hu.2).choose
    else 0
  refine ⟨↑α, ?_, ?_⟩
  · change f.eval (↑α) = 0
    rw [hf_eq, germ_poly_eval_coe]
    exact Filter.Germ.coe_eq.mpr (hboth.mono fun u hu ↦ by
      simp only [α, dite_eq_left_of_eq_true (eq_true hu)]
      exact (HenselianLocalRing.is_henselian (fu u) (hfu_monic u) (α₀ u) hu.1 hu.2).choose_spec.1)
  · rw [IsLocalRing.mem_maximalIdeal, ← hα₀]
    change ¬ IsUnit (↑(α - α₀) : Filter.Germ (𝒰 : Filter U) V)
    rw [germ_isUnit_coe_iff, ← Ultrafilter.eventually_not]
    exact hboth.mono fun u hu ↦ by
      simp only [Pi.sub_apply, α, dite_eq_left_of_eq_true (eq_true hu)]
      exact (IsLocalRing.mem_maximalIdeal _).mp
        (HenselianLocalRing.is_henselian (fu u) (hfu_monic u) (α₀ u) hu.1 hu.2).choose_spec.2

private def sepIdeal {U : Type*} (𝒰 : Ultrafilter U) (V : Type*) [CommRing V] :
    Ideal (Filter.Germ (𝒰 : Filter U) V) :=
  ⨅ c : {c : V // c ≠ 0}, Ideal.span {algebraMap V (Filter.Germ (𝒰 : Filter U) V) c.1}

private lemma mem_sepIdeal_iff {U V : Type*} {𝒰 : Ultrafilter U} [CommRing V]
    {x : Filter.Germ (𝒰 : Filter U) V} :
    x ∈ sepIdeal 𝒰 V ↔ ∀ c : V, c ≠ 0 → algebraMap V (Filter.Germ (𝒰 : Filter U) V) c ∣ x := by
  simp only [sepIdeal, Ideal.mem_iInf, Ideal.mem_span_singleton, Subtype.forall]

private lemma algebraMap_notMem_sepIdeal {U V : Type*} (𝒰 : Ultrafilter U) [CommRing V]
    [IsDomain V] {a : V} (ha₀ : a ≠ 0) (ha_unit : ¬ IsUnit a) {c : V} (hc : c ≠ 0) :
    algebraMap V (Filter.Germ (𝒰 : Filter U) V) c ∉ sepIdeal 𝒰 V := by
  intro hmem
  have hdvd : algebraMap V (Filter.Germ (𝒰 : Filter U) V) (c * a) ∣
      algebraMap V (Filter.Germ (𝒰 : Filter U) V) c :=
    mem_sepIdeal_iff.mp hmem (c * a) (mul_ne_zero hc ha₀)
  rw [Filter.Germ.algebraMap_eq, Filter.Germ.algebraMap_eq, germ_const_dvd_const_iff] at hdvd
  change c * a ∣ c at hdvd
  obtain ⟨u, hu⟩ := hdvd
  exact ha_unit (IsUnit.of_mul_eq_one u (mul_left_cancel₀ hc (by linear_combination -hu)))

private lemma sepIdeal_isPrime {U V : Type*} (𝒰 : Ultrafilter U) [CommRing V] [IsDomain V]
    [ValuationRing V] {a : V} (ha₀ : a ≠ 0) (ha_unit : ¬ IsUnit a) :
    (sepIdeal 𝒰 V).IsPrime := by
  refine ⟨fun htop ↦ algebraMap_notMem_sepIdeal 𝒰 ha₀ ha_unit one_ne_zero
    (htop ▸ Submodule.mem_top), fun {x y} hxy ↦ ?_⟩
  by_contra hnot
  push Not at hnot
  obtain ⟨hx, hy⟩ := hnot
  rw [mem_sepIdeal_iff] at hx hy hxy
  push Not at hx hy
  obtain ⟨c₁, hc₁, hnd₁⟩ := hx
  obtain ⟨c₂, hc₂, hnd₂⟩ := hy
  have hd₁ : x ∣ algebraMap V _ c₁ :=
    (ValuationRing.dvd_total x (algebraMap V _ c₁)).resolve_right hnd₁
  have hd₂ : y ∣ algebraMap V _ c₂ :=
    (ValuationRing.dvd_total y (algebraMap V _ c₂)).resolve_right hnd₂
  have hd_mul : x * y ∣ algebraMap V _ (c₁ * c₂) := by
    rw [map_mul]; exact mul_dvd_mul hd₁ hd₂
  have hc_dvd : algebraMap V (Filter.Germ (𝒰 : Filter U) V) (c₁ * c₂ * a) ∣
      algebraMap V (Filter.Germ (𝒰 : Filter U) V) (c₁ * c₂) :=
    (hxy (c₁ * c₂ * a) (mul_ne_zero (mul_ne_zero hc₁ hc₂) ha₀)).trans hd_mul
  rw [Filter.Germ.algebraMap_eq, Filter.Germ.algebraMap_eq, germ_const_dvd_const_iff] at hc_dvd
  change c₁ * c₂ * a ∣ c₁ * c₂ at hc_dvd
  obtain ⟨u, hu⟩ := hc_dvd
  exact ha_unit (IsUnit.of_mul_eq_one u
    (mul_left_cancel₀ (mul_ne_zero hc₁ hc₂) (by linear_combination -hu)))

end UltrapowerHenselian

/-! ### Private Section 2: Henselianity and pullback for prime localizations of valuation rings -/

section LocalizationHenselian

private lemma isUnit_add_of_mem_maximalIdeal {R : Type*} [CommRing R] [IsLocalRing R]
    {u m : R} (hu : IsUnit u) (hm : m ∈ IsLocalRing.maximalIdeal R) : IsUnit (u + m) := by
  by_contra hnu
  have hmem := (IsLocalRing.maximalIdeal R).sub_mem ((IsLocalRing.mem_maximalIdeal _).mpr hnu) hm
  rw [add_sub_cancel_right] at hmem
  exact (IsLocalRing.mem_maximalIdeal _).mp hmem hu

private lemma henselianLocalRing_localization_atPrime {R : Type*} [CommRing R] [IsDomain R]
    [ValuationRing R] [HenselianLocalRing R] (P : Ideal R) [P.IsPrime] :
    HenselianLocalRing (Localization.AtPrime P) := by
  classical
  let W := Localization.AtPrime P
  refine { is_henselian := fun g hg_monic a₀ hga₀ hderiv ↦ ?_ }
  let h : W[X] := g.comp (Polynomial.X + Polynomial.C a₀)
  have hh_monic : h.Monic := hg_monic.comp (Polynomial.monic_X_add_C a₀)
    (by rw [Polynomial.natDegree_X_add_C]; exact one_ne_zero)
  have hh0 : h.eval 0 ∈ IsLocalRing.maximalIdeal W := by
    simpa [h, Polynomial.eval_comp] using hga₀
  have hh_deriv : IsUnit (h.derivative.eval 0) := by
    have hcomp : h.derivative = g.derivative.comp (Polynomial.X + Polynomial.C a₀) := by
      simp [h, Polynomial.derivative_comp]
    simpa [hcomp, Polynomial.eval_comp] using hderiv
  suffices ∃ y : W, h.IsRoot y ∧ y ∈ IsLocalRing.maximalIdeal W by
    obtain ⟨y, hy_root, hy_mem⟩ := this
    refine ⟨y + a₀, ?_, by simpa using hy_mem⟩
    change g.eval (y + a₀) = 0
    have : h.eval y = g.eval (y + a₀) := by simp [h, Polynomial.eval_comp]
    exact this ▸ hy_root
  let d := h.natDegree
  rcases Nat.eq_zero_or_pos d with hd0 | hd_pos
  · exfalso
    have hh1 : h = 1 := Polynomial.eq_one_of_monic_natDegree_zero hh_monic hd0
    exact (IsLocalRing.mem_maximalIdeal _).mp (hh1 ▸ hh0) (by simp)
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hd_pos) with hd1 | hd2
  · have hh_lin : h = Polynomial.X + Polynomial.C (h.coeff 0) :=
      hh_monic.eq_X_add_C hd1.symm
    refine ⟨-h.coeff 0, ?_, ?_⟩
    · change h.eval (-h.coeff 0) = 0; rw [hh_lin]; simp
    · have hc0 : h.coeff 0 = h.eval 0 := Polynomial.coeff_zero_eq_eval_zero h
      exact hc0 ▸ (IsLocalRing.maximalIdeal W).neg_mem hh0
  by_cases hc0_zero : h.coeff 0 = 0
  · refine ⟨0, ?_, zero_mem _⟩
    change h.eval 0 = 0
    rw [← Polynomial.coeff_zero_eq_eval_zero h]
    exact hc0_zero
  choose p_k hp_k using fun k : Fin d ↦ IsLocalization.surj P.primeCompl (h.coeff k.1)
  let s : P.primeCompl := ∏ k : Fin d, (p_k k).2
  let b : ℕ → R := fun k ↦
    if hk : k < d then
      (p_k ⟨k, hk⟩).1 * ∏ j ∈ Finset.univ.erase ⟨k, hk⟩, ((p_k j).2 : R)
    else 0
  have hb_eq : ∀ k < d, algebraMap R W (b k) = h.coeff k * algebraMap R W s.1 := fun k hk ↦ by
    have hprod : (s : R) = ((p_k ⟨k, hk⟩).2 : R) *
        ∏ j ∈ Finset.univ.erase ⟨k, hk⟩, ((p_k j).2 : R) := by
      change P.primeCompl.subtype (∏ j : Fin d, (p_k j).2) = _
      rw [map_prod]
      exact (Finset.mul_prod_erase Finset.univ (fun j ↦ ((p_k j).2 : R)) (Finset.mem_univ _)).symm
    simp only [b, dite_eq_left_of_eq_true (eq_true hk), map_mul]
    rw [hprod, map_mul, ← mul_assoc, hp_k ⟨k, hk⟩]
  have hs_unit : IsUnit (algebraMap R W s.1) := IsLocalization.map_units W s
  have hb0_mem : b 0 ∈ P := by
    rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff W P, hb_eq 0 hd_pos]
    have hc0 : h.coeff 0 = h.eval 0 := Polynomial.coeff_zero_eq_eval_zero h
    exact hc0 ▸ (IsLocalRing.maximalIdeal W).mul_mem_right _ hh0
  have hb1_notMem : b 1 ∉ P := by
    rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff W P, IsLocalRing.mem_maximalIdeal]
    intro hnu
    apply hnu
    rw [hb_eq 1 hd2]
    have hc1 : h.coeff 1 = h.derivative.eval 0 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
      simp
    exact (hc1 ▸ hh_deriv).mul hs_unit
  have hsb1_notMem : s.1 * (b 1) ^ 2 ∉ P :=
    P.primeCompl.mul_mem s.2 (P.primeCompl.pow_mem hb1_notMem 2)
  have hdvd_b0 : s.1 * (b 1) ^ 2 ∣ b 0 :=
    (ValuationRing.dvd_total (s.1 * (b 1) ^ 2) (b 0)).resolve_right fun h ↦
      hsb1_notMem (P.mem_of_dvd h hb0_mem)
  obtain ⟨e, he⟩ := hdvd_b0
  have he_mem_P : e ∈ P :=
    (Ideal.IsPrime.mem_or_mem ‹_› (he ▸ hb0_mem)).resolve_left hsb1_notMem
  have he_max : e ∈ IsLocalRing.maximalIdeal R :=
    IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top ‹_›) he_mem_P
  let S : R[X] :=
    (∑ k ∈ Finset.Ico 2 d,
      Polynomial.C (b k * s.1 ^ (k - 1) * (b 1) ^ (k - 2) * e ^ (k - 2)) *
        Polynomial.X ^ (d - k)) +
    Polynomial.C (s.1 ^ d * (b 1) ^ (d - 2) * e ^ (d - 2))
  let Q : R[X] := Polynomial.X ^ d + Polynomial.X ^ (d - 1) + Polynomial.C e * S
  have hQ_monic : Q.Monic := by
    rw [show Q = Polynomial.X ^ d + (Polynomial.X ^ (d - 1) + Polynomial.C e * S) by
      simp [Q, add_assoc]]
    refine Polynomial.monic_X_pow_add (lt_of_le_of_lt (Polynomial.degree_add_le _ _)
      (max_lt ?_ ?_))
    · rw [Polynomial.degree_X_pow]
      exact WithBot.coe_lt_coe.mpr (Nat.sub_lt hd_pos Nat.one_pos)
    · have hCmul : (Polynomial.C e * S).degree ≤ S.degree := by
        simpa only [zero_add] using
          (Polynomial.degree_mul_le (Polynomial.C e) S).trans
            (add_le_add Polynomial.degree_C_le le_rfl)
      refine lt_of_le_of_lt hCmul
        (lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_))
      · refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _)
          ((Finset.sup_lt_iff (WithBot.bot_lt_coe d)).mpr fun k hk ↦ ?_)
        have hk2 : 2 ≤ k := (Finset.mem_Ico.mp hk).1
        refine lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _)
          (WithBot.coe_lt_coe.mpr (Nat.sub_lt hd_pos (by omega)))
      · exact lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr hd_pos)
  have hneg1_pow_add : (-1 : R) ^ d + (-1 : R) ^ (d - 1) = 0 := by
    have hd_eq : d = d - 1 + 1 := (Nat.sub_add_cancel hd_pos).symm
    conv_lhs => lhs; rw [hd_eq, pow_succ]
    ring
  have hQ_eval : Q.eval (-1) ∈ IsLocalRing.maximalIdeal R := by
    have hev : Q.eval (-1) = e * S.eval (-1) := by
      simp [Q, hneg1_pow_add]
    exact hev ▸ (IsLocalRing.maximalIdeal R).mul_mem_right _ he_max
  have hQ_deriv : IsUnit (Q.derivative.eval (-1)) := by
    have hd_sub : d - 1 = d - 2 + 1 := by omega
    have h1 : (Polynomial.X ^ d + Polynomial.X ^ (d - 1) : R[X]).derivative.eval (-1) =
        -((-1 : R) ^ (d - 2)) := by
      simp only [map_add, Polynomial.derivative_X_pow, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      rw [hd_sub, pow_succ]
      have hcast : ((d : R) * (-1) + ((d - 2 + 1 : ℕ) : R)) = -1 := by
        rw [← hd_sub, Nat.cast_sub hd_pos]; ring
      have hsub2 : d - 2 + 1 - 1 = d - 2 := by omega
      rw [hsub2]
      linear_combination ((-1 : R) ^ (d - 2)) * hcast
    have hder : Q.derivative.eval (-1) =
        -((-1 : R) ^ (d - 2)) + e * S.derivative.eval (-1) := by
      have hQ' : Q.derivative =
          (Polynomial.X ^ d + Polynomial.X ^ (d - 1)).derivative +
            Polynomial.C e * S.derivative := by
        simp [Q, Polynomial.derivative_mul]
      rw [hQ', Polynomial.eval_add, h1, Polynomial.eval_mul, Polynomial.eval_C]
    rw [hder]
    exact isUnit_add_of_mem_maximalIdeal ((isUnit_one.neg.pow (d - 2)).neg)
      ((IsLocalRing.maximalIdeal R).mul_mem_right _ he_max)
  obtain ⟨w, hw_root, hw_sub⟩ := HenselianLocalRing.is_henselian Q hQ_monic (-1) hQ_eval hQ_deriv
  have hw_unit : IsUnit w := by
    rw [show w = -1 + (w - (-1)) by ring]
    exact isUnit_add_of_mem_maximalIdeal isUnit_one.neg hw_sub
  let wW_unit : Wˣ := Units.map (algebraMap R W).toMonoidHom hw_unit.unit
  let y : W := algebraMap R W (s.1 * b 1 * e) * ↑wW_unit⁻¹
  have hy_max : y ∈ IsLocalRing.maximalIdeal W := by
    have heW : algebraMap R W e ∈ IsLocalRing.maximalIdeal W :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff W P e).mpr he_mem_P
    dsimp only [y]
    rw [show s.1 * b 1 * e = e * (s.1 * b 1) by ring, map_mul, mul_assoc]
    exact (IsLocalRing.maximalIdeal W).mul_mem_right _ heW
  refine ⟨y, ?_, hy_max⟩
  have hwW_mul : algebraMap R W w * ↑wW_unit⁻¹ = 1 := by
    change algebraMap R W (hw_unit.unit : R) * ↑wW_unit⁻¹ = 1
    exact wW_unit.mul_inv
  have hy_pow : ∀ k ≤ d,
      y ^ k * (algebraMap R W w) ^ d =
        algebraMap R W ((s.1 * b 1 * e) ^ k * w ^ (d - k)) := fun k hk ↦ by
    rw [map_mul, map_pow, map_pow]
    have hwd : (algebraMap R W w) ^ d =
        (algebraMap R W w) ^ k * (algebraMap R W w) ^ (d - k) := by
      rw [← pow_add, Nat.add_sub_cancel' hk]
    rw [hwd, ← mul_assoc]
    congr 1
    dsimp only [y]
    rw [mul_pow, mul_assoc, ← mul_pow, mul_comm _ (algebraMap R W w), hwW_mul, one_pow, mul_one]
  have hmul_zero : h.eval y * algebraMap R W s.1 * (algebraMap R W w) ^ d =
      algebraMap R W (b 0 * Q.eval w) := by
    have hevalW : ∀ p : W[X], Polynomial.evalRingHom y p = p.eval y := fun _ ↦ rfl
    have hevalR : ∀ p : R[X], Polynomial.evalRingHom w p = p.eval w := fun _ ↦ rfl
    change (Polynomial.evalRingHom y) h * algebraMap R W s.1 * (algebraMap R W w) ^ d =
      algebraMap R W (b 0 * (Polynomial.evalRingHom w) Q)
    conv_lhs => rw [h.as_sum_range_C_mul_X_pow]
    rw [map_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_range_succ]
    have hlead' : h.coeff d = 1 := hh_monic.leadingCoeff
    simp only [hevalW, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, show h.natDegree = d from rfl, hlead', one_mul]
    have hsum_split : Finset.range d = insert 0 (insert 1 (Finset.Ico 2 d)) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hsum_split, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    have ht0 : h.coeff 0 * y ^ 0 * algebraMap R W s.1 * (algebraMap R W w) ^ d =
        algebraMap R W (b 0 * w ^ d) := by
      rw [pow_zero, mul_one, ← hb_eq 0 hd_pos, map_mul, map_pow]
    have ht1 : h.coeff 1 * y ^ 1 * algebraMap R W s.1 * (algebraMap R W w) ^ d =
        algebraMap R W (b 0 * w ^ (d - 1)) := by
      rw [show h.coeff 1 * y ^ 1 * algebraMap R W s.1 * (algebraMap R W w) ^ d =
          (h.coeff 1 * algebraMap R W s.1) * (y ^ 1 * (algebraMap R W w) ^ d) by ring,
        ← hb_eq 1 hd2, hy_pow 1 hd_pos, ← map_mul]
      congr 1
      rw [he]; ring
    have htd : y ^ d * algebraMap R W s.1 * (algebraMap R W w) ^ d =
        algebraMap R W (b 0 * (e * (s.1 ^ d * (b 1) ^ (d - 2) * e ^ (d - 2)))) := by
      rw [show y ^ d * algebraMap R W s.1 * (algebraMap R W w) ^ d =
          algebraMap R W s.1 * (y ^ d * (algebraMap R W w) ^ d) by ring,
        hy_pow d le_rfl, Nat.sub_self, pow_zero, mul_one, ← map_mul]
      congr 1
      have hd_eq : d = (d - 2) + 2 := by omega
      conv_lhs => rw [hd_eq]
      have hsd_eq : s.1 ^ d = s.1 ^ ((d - 2) + 2) := by rw [← hd_eq]
      rw [hsd_eq, he]; ring
    have ht_sum : ∑ k ∈ Finset.Ico 2 d,
        h.coeff k * y ^ k * algebraMap R W s.1 * (algebraMap R W w) ^ d =
        algebraMap R W (b 0 * (e * ∑ k ∈ Finset.Ico 2 d,
          b k * s.1 ^ (k - 1) * (b 1) ^ (k - 2) * e ^ (k - 2) * w ^ (d - k))) := by
      rw [map_mul, map_mul, map_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk2 : 2 ≤ k := (Finset.mem_Ico.mp hk).1
      have hkd : k < d := (Finset.mem_Ico.mp hk).2
      rw [show h.coeff k * y ^ k * algebraMap R W s.1 * (algebraMap R W w) ^ d =
          (h.coeff k * algebraMap R W s.1) * (y ^ k * (algebraMap R W w) ^ d) by ring,
        ← hb_eq k hkd, hy_pow k hkd.le, ← map_mul, ← map_mul, ← map_mul]
      congr 1
      have hk_eq : k = (k - 2) + 2 := by omega
      conv_lhs => rw [show (s.1 * b 1 * e) ^ k = (s.1 * b 1 * e) ^ ((k - 2) + 2) by rw [← hk_eq]]
      have hs_eq : s.1 ^ (k - 1) = s.1 ^ (k - 2) * s.1 := by
        rw [← pow_succ, show k - 2 + 1 = k - 1 by omega]
      rw [hs_eq, he]; ring
    rw [ht0, ht1, ht_sum, htd]
    simp only [Q, S, map_add, map_pow, map_mul, map_sum]
    simp only [hevalR, Polynomial.eval_X, Polynomial.eval_C]
    ring
  rw [hw_root.eq_zero, mul_zero, map_zero] at hmul_zero
  have hwW_ne : (algebraMap R W w) ^ d ≠ 0 :=
    pow_ne_zero d ((IsUnit.map (algebraMap R W) hw_unit).ne_zero)
  exact mul_right_cancel₀ hs_unit.ne_zero
    (mul_right_cancel₀ hwW_ne (by simpa using hmul_zero))

private lemma exists_preimage_of_residue_eq {R : Type*} [CommRing R] [IsDomain R]
    [ValuationRing R] (P : Ideal R) [P.IsPrime]
    {w : Localization.AtPrime P} {z : R}
    (hw : IsLocalRing.residue (Localization.AtPrime P) w = algebraMap R P.ResidueField z) :
    ∃ z' : R, algebraMap R (Localization.AtPrime P) z' = w ∧ z - z' ∈ P := by
  let W := Localization.AtPrime P
  have hz_res : algebraMap R P.ResidueField z = IsLocalRing.residue W (algebraMap R W z) := rfl
  rw [hz_res, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff] at hw
  obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj P.primeCompl (w - algebraMap R W z)
  have hr_max : algebraMap R W r ∈ IsLocalRing.maximalIdeal W :=
    hrs ▸ (IsLocalRing.maximalIdeal W).mul_mem_right _ hw
  have hr_P : r ∈ P := (IsLocalization.AtPrime.to_map_mem_maximal_iff W P r).mp hr_max
  have hs_dvd_r : s.1 ∣ r :=
    (ValuationRing.dvd_total s.1 r).resolve_right fun hrs_dvd ↦ s.2 (P.mem_of_dvd hrs_dvd hr_P)
  obtain ⟨t, rfl⟩ := hs_dvd_r
  have ht_P : t ∈ P := (Ideal.IsPrime.mem_or_mem ‹_› hr_P).resolve_left s.2
  have hs_unit : IsUnit (algebraMap R W s.1) := IsLocalization.map_units W s
  have hsub_eq : w - algebraMap R W z = algebraMap R W t :=
    mul_right_cancel₀ hs_unit.ne_zero (by rw [hrs, map_mul, mul_comm])
  refine ⟨z + t, ?_, ?_⟩
  · rw [map_add, ← hsub_eq, add_sub_cancel]
  · rw [show z - (z + t) = -t by ring]
    exact P.neg_mem ht_P

end LocalizationHenselian

/-! ### Private Section 3: Topological Frobenius independence and separability -/

section SeparabilityTransfer

private lemma tendsto_sum_finset {α ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] {l : Filter α} (s : Finset ι) {f : ι → α → E} {a : ι → E}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun u ↦ ∑ i ∈ s, f i u) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert i t hit ih =>
    simp only [Finset.sum_insert hit]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma tendsto_zero_of_tendsto_sum_pow_mul {E Γ₀ : Type*} [Field E]
    [LinearOrderedCommGroupWithZero Γ₀] [Valued E Γ₀] [CompleteSpace E]
    {p : ℕ} [Fact p.Prime] [CharP E p] :
    ∀ {r : ℕ} {s : Fin r → E}
      (_ : ∀ y : Fin r → E, ∑ i, s i * (y i) ^ p = 0 → ∀ i, y i = 0)
      {α : Type*} {l : Filter α} {x : Fin r → α → E}
      (_ : Tendsto (fun u ↦ ∑ i, s i * (x i u) ^ p) l (𝓝 0)) (i : Fin r),
      Tendsto (x i) l (𝓝 0)
  | 0, _, _, _, _, _, _, i => i.elim0
  | r + 1, s, hs_indep, α, l, x, hsum, i₀ => by
    classical
    rw [Filter.tendsto_iff_ultrafilter]
    intro g hg
    by_contra hnot_tendsto
    have hsum_g : Tendsto (fun u ↦ ∑ i, s i * (x i u) ^ p) g (𝓝 0) := hsum.mono_left hg
    rw [(Valued.hasBasis_nhds_zero E Γ₀).tendsto_right_iff] at hnot_tendsto
    push Not at hnot_tendsto
    obtain ⟨γ, -, hnot_ev⟩ := hnot_tendsto
    have hge_γ : ∀ᶠ u in (g : Filter α), γ.1 ≤ Valued.v.restrict (x i₀ u) :=
      hnot_ev.mono fun _ hu ↦ not_lt.mp hu
    have hex_max : ∀ u : α, ∃ k : Fin (r + 1),
        ∀ i : Fin (r + 1), Valued.v.restrict (x i u) ≤ Valued.v.restrict (x k u) := fun u ↦ by
      obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ
        (fun i : Fin (r + 1) ↦ Valued.v.restrict (x i u)) Finset.univ_nonempty
      exact ⟨k, fun i ↦ hk i (Finset.mem_univ i)⟩
    obtain ⟨k, hk_ev⟩ := Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall hex_max)
    have hA : ∀ᶠ u in (g : Filter α),
        (∀ i, Valued.v.restrict (x i u) ≤ Valued.v.restrict (x k u)) ∧
          γ.1 ≤ Valued.v.restrict (x k u) :=
      (hk_ev.and hge_γ).mono fun u ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂.trans (h₁ i₀)⟩
    let d : Fin r → α → E := fun j u ↦ x (k.succAbove j) u / x k u
    have hnorm_sum : Tendsto (fun u ↦ s k + ∑ j : Fin r, s (k.succAbove j) * (d j u) ^ p)
        g (𝓝 0) := by
      rw [(Valued.hasBasis_nhds_zero E Γ₀).tendsto_right_iff]
      intro δ _
      let ε : (Valued.v (R := E)).ValueGroup₀ˣ := δ * γ ^ p
      have hε : ∀ᶠ u in (g : Filter α),
          Valued.v.restrict (∑ i, s i * (x i u) ^ p) < ε.1 :=
        ((Valued.hasBasis_nhds_zero E Γ₀).tendsto_right_iff.mp hsum_g) ε trivial
      filter_upwards [hA, hε] with u ⟨_, hγk⟩ hu_lt
      have hxk_pos : 0 < Valued.v.restrict (x k u) := lt_of_lt_of_le γ.zero_lt hγk
      have hxk_ne : x k u ≠ 0 := fun h0 ↦ hxk_pos.ne' (by simp [h0])
      have hmul_eq : (s k + ∑ j : Fin r, s (k.succAbove j) * (d j u) ^ p) * (x k u) ^ p =
          ∑ i : Fin (r + 1), s i * (x i u) ^ p := by
        rw [Fin.sum_univ_succAbove _ k, add_mul, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [d, div_pow, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero p hxk_ne)]
      have hle_mul :
          Valued.v.restrict (s k + ∑ j : Fin r, s (k.succAbove j) * (d j u) ^ p) * γ.1 ^ p ≤
            Valued.v.restrict (∑ i, s i * (x i u) ^ p) := by
        calc Valued.v.restrict (s k + ∑ j : Fin r, s (k.succAbove j) * (d j u) ^ p) * γ.1 ^ p
            ≤ Valued.v.restrict (s k + ∑ j : Fin r, s (k.succAbove j) * (d j u) ^ p) *
                (Valued.v.restrict (x k u)) ^ p :=
              mul_le_mul_right (pow_le_pow_left' hγk p) _
          _ = Valued.v.restrict (∑ i, s i * (x i u) ^ p) := by
              rw [← map_pow, ← Valuation.map_mul, hmul_eq]
      have hlt_mul :
          Valued.v.restrict (s k + ∑ j : Fin r, s (k.succAbove j) * (d j u) ^ p) * γ.1 ^ p <
            δ.1 * γ.1 ^ p :=
        lt_of_le_of_lt hle_mul (by simpa [ε, Units.val_mul, Units.val_pow_eq_pow_val] using hu_lt)
      exact lt_of_mul_lt_mul_right hlt_mul zero_le
    have hdiff_sum : Tendsto
        (fun q : α × α ↦ ∑ j : Fin r, s (k.succAbove j) * (d j q.1 - d j q.2) ^ p)
        ((g : Filter α) ×ˢ (g : Filter α)) (𝓝 0) := by
      have h1 : Tendsto (fun q : α × α ↦
          (s k + ∑ j : Fin r, s (k.succAbove j) * (d j q.1) ^ p) -
            (s k + ∑ j : Fin r, s (k.succAbove j) * (d j q.2) ^ p))
          ((g : Filter α) ×ˢ (g : Filter α)) (𝓝 (0 - 0)) :=
        (hnorm_sum.comp tendsto_fst).sub (hnorm_sum.comp tendsto_snd)
      rw [sub_self] at h1
      refine h1.congr fun q ↦ ?_
      rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsub_pow : (d j q.1 - d j q.2) ^ p = (d j q.1) ^ p - (d j q.2) ^ p := by
        simpa [frobenius_def] using map_sub (frobenius E p) (d j q.1) (d j q.2)
      rw [hsub_pow, mul_sub]
    have hs_sub : ∀ y : Fin r → E,
        ∑ j : Fin r, s (k.succAbove j) * (y j) ^ p = 0 → ∀ j, y j = 0 := fun y hy j ↦ by
      have h0 : ∑ i : Fin (r + 1), s i * (@Fin.insertNth r (fun _ ↦ E) k 0 y i) ^ p = 0 := by
        rw [Fin.sum_univ_succAbove _ k, Fin.insertNth_apply_same,
          zero_pow (Fact.out : p.Prime).ne_zero, mul_zero, zero_add]
        simpa [Fin.insertNth_apply_succAbove] using hy
      simpa [Fin.insertNth_apply_succAbove] using hs_indep _ h0 (k.succAbove j)
    have hcauchy : ∀ j : Fin r, ∃ y : E, Tendsto (d j) g (𝓝 y) := fun j ↦ by
      have ht := tendsto_zero_of_tendsto_sum_pow_mul hs_sub hdiff_sum j
      exact (cauchy_map_iff_exists_tendsto (f := d j) (l := (g : Filter α))).mp
        ((IsUniformAddGroup.cauchy_map_iff_tendsto (g : Filter α) (d j)).mpr ⟨g.neBot, ht⟩)
    choose y hy using hcauchy
    have hlim : Tendsto (fun u ↦ s k + ∑ j : Fin r, s (k.succAbove j) * (d j u) ^ p) g
        (𝓝 (s k + ∑ j : Fin r, s (k.succAbove j) * (y j) ^ p)) :=
      tendsto_const_nhds.add <| tendsto_sum_finset Finset.univ fun j _ ↦
        tendsto_const_nhds.mul ((hy j).pow p)
    have hzero_lim : s k + ∑ j : Fin r, s (k.succAbove j) * (y j) ^ p = 0 :=
      tendsto_nhds_unique hlim hnorm_sum
    have h1_zero : (@Fin.insertNth r (fun _ ↦ E) k 1 y) k = 0 := by
      refine hs_indep (@Fin.insertNth r (fun _ ↦ E) k 1 y) ?_ k
      rw [Fin.sum_univ_succAbove _ k, Fin.insertNth_apply_same, one_pow, mul_one]
      simpa [Fin.insertNth_apply_succAbove] using hzero_lim
    simp at h1_zero

private lemma isReduced_of_pow_prime_eq_zero {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime]
    (hstep : ∀ z : R, z ^ p = 0 → z = 0) : IsReduced R := by
  have hpow : ∀ (m : ℕ) (z : R), z ^ (p ^ m) = 0 → z = 0 := by
    intro m
    induction m with
    | zero => intro z hz; simpa using hz
    | succ m ih =>
      intro z hz
      rw [pow_succ', pow_mul] at hz
      exact hstep z (ih (z ^ p) hz)
  refine ⟨fun z ⟨k, hk⟩ ↦ hpow k z ?_⟩
  have hle : k ≤ p ^ k := (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
  rw [← Nat.add_sub_cancel' hle, pow_add, hk, zero_mul]

private lemma exists_max_dvd_fin {R : Type*} [CommRing R] [IsDomain R] [ValuationRing R]
    {r : ℕ} (hr : 0 < r) (y : Fin r → R) :
    ∃ k : Fin r, ∀ i : Fin r, y k ∣ y i := by
  induction r with
  | zero => exact (Nat.not_lt_zero 0 hr).elim
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨0, fun i ↦ Subsingleton.elim (0 : Fin 1) i ▸ dvd_rfl⟩
    · obtain ⟨k, hk⟩ := ih hn (fun j ↦ y j.succ)
      rcases ValuationRing.dvd_total (y 0) (y k.succ) with h | h
      · exact ⟨0, Fin.cases dvd_rfl fun j ↦ h.trans (hk j)⟩
      · exact ⟨k.succ, Fin.cases h hk⟩

private theorem isTranscendentalSeparable_sepIdeal_residueField
    {U : Type u} (𝒰 : Ultrafilter U) {V : Type u} [CommRing V] [IsDomain V] [ValuationRing V]
    {a : V} (ha₀ : a ≠ 0) (ha_unit : ¬ IsUnit a)
    (P : Ideal (Filter.Germ (𝒰 : Filter U) V)) [P.IsPrime] (hP_le : P ≤ sepIdeal 𝒰 V)
    [Algebra.IsTranscendentalSeparable (FractionRing V)
      (ValuationRing.valuation V (FractionRing V)).Completion]
    {L : Type u} [Field L] [Algebra (Filter.Germ ↑𝒰 V ⧸ P) L]
    [IsFractionRing (Filter.Germ ↑𝒰 V ⧸ P) L]
    [Algebra (FractionRing V) L]
    (hcomm : ∀ v : V,
      algebraMap (FractionRing V) L (algebraMap V (FractionRing V) v) =
        algebraMap (Filter.Germ (𝒰 : Filter U) V ⧸ P) L
          (Ideal.Quotient.mk P (algebraMap V _ v))) :
    Algebra.IsTranscendentalSeparable (FractionRing V) L := by
  classical
  let K := FractionRing V
  let v := ValuationRing.valuation V K
  let hv := ValuationRing.integers V K
  let E := v.Completion
  have _ : ValuationRing (Filter.Germ (𝒰 : Filter U) V ⧸ P) :=
    Function.Surjective.valuationRing (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective
  obtain _ | ⟨p, hp, _⟩ := CharP.exists' K
  · exact inferInstance
  have _ : ExpChar K p := .prime hp.out
  have _ : CharP E p := charP_of_injective_algebraMap (algebraMap K E).injective p
  have _ : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  rw [Algebra.isTranscendentalSeparable_iff_isReduced_adjoinPthRoots_tensorProduct K L p]
  have hRedE : IsReduced (AdjoinPthRoots K ⊗[K] E) :=
    (Algebra.isTranscendentalSeparable_iff_isReduced_adjoinPthRoots_tensorProduct K E p).mp ‹_›
  have hRedE' : IsReduced (E ⊗[K] AdjoinPthRoots K) :=
    isReduced_of_injective (Algebra.TensorProduct.comm K E (AdjoinPthRoots K))
      (Algebra.TensorProduct.comm K E (AdjoinPthRoots K)).injective
  suffices IsReduced (L ⊗[K] AdjoinPthRoots K) from
    isReduced_of_injective (Algebra.TensorProduct.comm K (AdjoinPthRoots K) L)
      (Algebra.TensorProduct.comm K (AdjoinPthRoots K) L).injective
  rcases subsingleton_or_nontrivial (L ⊗[K] AdjoinPthRoots K) with _ | _
  · infer_instance
  have _ : ExpChar (L ⊗[K] AdjoinPthRoots K) p :=
    expChar_of_injective_algebraMap (algebraMap K (L ⊗[K] AdjoinPthRoots K)).injective p
  refine isReduced_of_pow_prime_eq_zero (p := p) fun z hz ↦ ?_
  let b := Module.Basis.ofVectorSpace K (AdjoinPthRoots K)
  let bL := b.baseChange L
  let S := (bL.repr z).support
  by_cases hS : S = ∅
  · exact bL.repr.injective (by rw [map_zero]; exact Finsupp.support_eq_empty.mp hS)
  have hS_ne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS
  let eS : Fin S.card ≃ S := S.equivFin.symm
  have hcard_pos : 0 < S.card := Finset.card_pos.mpr hS_ne
  have hz_eq : z = ∑ i : Fin S.card, bL.repr z (eS i).1 ⊗ₜ[K] b (eS i).1 := by
    conv_lhs => rw [← bL.linearCombination_repr z]
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    change ∑ x ∈ S, bL.repr z x • bL x = _
    rw [← S.sum_attach]
    refine (Fintype.sum_equiv eS _ _ fun i ↦ ?_).symm
    simp [bL, TensorProduct.smul_tmul']
  let sK : Fin S.card → K := fun i ↦ (AdjoinPthRoots.root K).symm (b (eS i).1)
  have hzp : z ^ p =
      (∑ i : Fin S.card, algebraMap K L (sK i) * (bL.repr z (eS i).1) ^ p) ⊗ₜ[K] 1 := by
    conv_lhs => rw [hz_eq]
    rw [sum_pow_char]
    simp_rw [Algebra.TensorProduct.tmul_pow, ← AdjoinPthRoots.algebraMap_root_symm p,
      Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
      Algebra.smul_def, mul_one, ← TensorProduct.sum_tmul]
    rfl
  rw [hz] at hzp
  have hrel_L : ∑ i : Fin S.card, algebraMap K L (sK i) * (bL.repr z (eS i).1) ^ p = 0 :=
    Algebra.TensorProduct.includeLeft_injective (algebraMap K (AdjoinPthRoots K)).injective
      (hzp.symm.trans
        (map_zero (Algebra.TensorProduct.includeLeft : L →ₐ[K] L ⊗[K] AdjoinPthRoots K)).symm)
  -- Clear denominators of `sK` in `V` and of `bL.repr z` in `V̄ = Ṽ ⧸ q`:
  choose numK denK hdenK hnsK using fun i : Fin S.card ↦
    IsFractionRing.div_surjective (A := V) (sK i)
  let dV : V := ∏ i : Fin S.card, denK i
  have hdV_ne : dV ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ nonZeroDivisors.ne_zero (hdenK i)
  let sV : Fin S.card → V := fun i ↦
    numK i * ∏ j ∈ Finset.univ.erase i, denK j
  have hsV_eq : ∀ i, algebraMap V K (sV i) = algebraMap V K dV * sK i := fun i ↦ by
    have hprod : dV = denK i * ∏ j ∈ Finset.univ.erase i, denK j :=
      (Finset.mul_prod_erase Finset.univ denK (Finset.mem_univ i)).symm
    have hden_ne : algebraMap V K (denK i) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective V K)).mpr (nonZeroDivisors.ne_zero (hdenK i))
    rw [hprod, map_mul, map_mul, ← hnsK i]
    field_simp [hden_ne]
  -- Independence of `sV` over `E ^ p`:
  have hsE_indep : ∀ y : Fin S.card → E,
      ∑ i, algebraMap V E (sV i) * (y i) ^ p = 0 → ∀ i, y i = 0 := by
    let bE := b.baseChange E
    have _ : CharP (E ⊗[K] AdjoinPthRoots K) p :=
      charP_of_injective_algebraMap
        (Algebra.TensorProduct.includeLeft_injective (S := K)
          (algebraMap K (AdjoinPthRoots K)).injective) p
    intro y hy i₀
    have hdE_ne : algebraMap V K dV ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective V K)).mpr hdV_ne
    have hy' : ∑ i, algebraMap K E (sK i) * (y i) ^ p = 0 := by
      have hmul : algebraMap K E (algebraMap V K dV) *
          ∑ i, algebraMap K E (sK i) * (y i) ^ p = 0 := by
        rw [Finset.mul_sum, ← hy]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← mul_assoc, ← map_mul, ← hsV_eq i, ← IsScalarTower.algebraMap_apply V K E]
      exact (mul_eq_zero.mp hmul).resolve_left ((map_ne_zero_iff _ (algebraMap K E).injective).mpr
        hdE_ne)
    let w : E ⊗[K] AdjoinPthRoots K := ∑ i : Fin S.card, y i ⊗ₜ[K] b (eS i).1
    have hwp : w ^ p = 0 := by
      dsimp only [w]
      rw [sum_pow_char]
      simp_rw [Algebra.TensorProduct.tmul_pow, ← AdjoinPthRoots.algebraMap_root_symm p,
        Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
        Algebra.smul_def, ← TensorProduct.sum_tmul]
      change (∑ i, algebraMap K E (sK i) * (y i) ^ p) ⊗ₜ[K] 1 = 0
      rw [hy', TensorProduct.zero_tmul]
    have hw0 : w = 0 := hRedE'.eq_zero w ⟨p, hwp⟩
    have hw_repr : bE.repr w (eS i₀).1 = y i₀ := by
      change Finsupp.applyAddHom (eS i₀).1
        (bE.repr (∑ j : Fin S.card, y j ⊗ₜ[K] b (eS j).1)) = y i₀
      rw [map_sum, map_sum]
      rw [Finset.sum_eq_single i₀
        (fun j _ hji ↦ by
          have hne : (eS i₀).1 ≠ (eS j).1 := fun h ↦ hji (eS.injective (Subtype.ext h.symm))
          change (b.baseChange E).repr (y j ⊗ₜ[K] b (eS j).1) (eS i₀).1 = 0
          rw [b.baseChange_repr_tmul (S := E), b.repr_self, Finsupp.single_eq_of_ne hne, zero_smul])
        (fun h ↦ (h (Finset.mem_univ i₀)).elim)]
      change (b.baseChange E).repr (y i₀ ⊗ₜ[K] b (eS i₀).1) (eS i₀).1 = y i₀
      rw [b.baseChange_repr_tmul (S := E), b.repr_self, Finsupp.single_eq_same, one_smul]
    rw [← hw_repr, hw0, map_zero, Finsupp.zero_apply]
  -- Clear denominators of `bL.repr z (eS i).1` in `V̄ = Ṽ ⧸ P`:
  let Vbar := Filter.Germ (𝒰 : Filter U) V ⧸ P
  choose numL denL hdenL hnyL using fun i : Fin S.card ↦
    IsFractionRing.div_surjective (A := Vbar) (bL.repr z (eS i).1)
  let dBar : Vbar := ∏ i : Fin S.card, denL i
  have hdBar_ne : dBar ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ nonZeroDivisors.ne_zero (hdenL i)
  let yBar₀ : Fin S.card → Vbar := fun i ↦
    numL i * ∏ j ∈ Finset.univ.erase i, denL j
  have hyBar₀_eq : ∀ i, algebraMap Vbar L (yBar₀ i) =
      algebraMap Vbar L dBar * bL.repr z (eS i).1 := fun i ↦ by
    have hprod : dBar = denL i * ∏ j ∈ Finset.univ.erase i, denL j :=
      (Finset.mul_prod_erase Finset.univ denL (Finset.mem_univ i)).symm
    have hden_ne : algebraMap Vbar L (denL i) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective Vbar L)).mpr
        (nonZeroDivisors.ne_zero (hdenL i))
    rw [hprod, map_mul, map_mul, ← hnyL i]
    field_simp [hden_ne]
  have hyBar₀_ne : ∃ i, yBar₀ i ≠ 0 := by
    have hi₀ : bL.repr z (eS ⟨0, hcard_pos⟩).1 ≠ 0 :=
      Finsupp.mem_support_iff.mp (eS ⟨0, hcard_pos⟩).2
    refine ⟨⟨0, hcard_pos⟩, fun h0 ↦ ?_⟩
    have hmul := hyBar₀_eq ⟨0, hcard_pos⟩
    rw [h0, map_zero] at hmul
    exact mul_ne_zero
      ((map_ne_zero_iff _ (IsFractionRing.injective Vbar L)).mpr hdBar_ne) hi₀ hmul.symm
  obtain ⟨k, hk_dvd⟩ := exists_max_dvd_fin hcard_pos yBar₀
  have hyk_ne : yBar₀ k ≠ 0 := by
    obtain ⟨i, hi⟩ := hyBar₀_ne
    exact fun h0 ↦ hi (zero_dvd_iff.mp (h0 ▸ hk_dvd i))
  choose yBar hyBar using fun i : Fin S.card ↦ hk_dvd i
  have hyBar_k : yBar k = 1 :=
    mul_left_cancel₀ hyk_ne (by rw [← hyBar k, mul_one])
  have hrel_Vbar : ∑ i : Fin S.card, algebraMap V Vbar (sV i) * (yBar i) ^ p = 0 := by
    apply IsFractionRing.injective Vbar L
    rw [map_zero, map_sum]
    have hmul : (algebraMap Vbar L (yBar₀ k)) ^ p *
        ∑ i : Fin S.card, algebraMap Vbar L (algebraMap V Vbar (sV i) * (yBar i) ^ p) = 0 := by
      rw [Finset.mul_sum]
      have hterm : ∀ i : Fin S.card,
          (algebraMap Vbar L (yBar₀ k)) ^ p *
            algebraMap Vbar L (algebraMap V Vbar (sV i) * (yBar i) ^ p) =
            algebraMap K L (algebraMap V K dV) * (algebraMap Vbar L dBar) ^ p *
              (algebraMap K L (sK i) * (bL.repr z (eS i).1) ^ p) := fun i ↦ by
        have hmap_sV : algebraMap Vbar L (algebraMap V Vbar (sV i)) =
            algebraMap K L (algebraMap V K (sV i)) := (hcomm (sV i)).symm
        rw [(algebraMap Vbar L).map_mul (algebraMap V Vbar (sV i)) (yBar i ^ p), map_pow,
          hmap_sV, hsV_eq i, (algebraMap K L).map_mul (algebraMap V K dV) (sK i)]
        have hy_mul : (algebraMap Vbar L (yBar₀ k)) ^ p * (algebraMap Vbar L (yBar i)) ^ p =
            (algebraMap Vbar L dBar) ^ p * (bL.repr z (eS i).1) ^ p := by
          rw [← mul_pow, ← map_mul, ← hyBar i, hyBar₀_eq i, mul_pow]
        calc (algebraMap Vbar L (yBar₀ k)) ^ p *
              ((algebraMap K L (algebraMap V K dV) * algebraMap K L (sK i)) *
                (algebraMap Vbar L (yBar i)) ^ p)
            = (algebraMap K L (algebraMap V K dV) * algebraMap K L (sK i)) *
                ((algebraMap Vbar L (yBar₀ k)) ^ p * (algebraMap Vbar L (yBar i)) ^ p) := by ring
          _ = algebraMap K L (algebraMap V K dV) * (algebraMap Vbar L dBar) ^ p *
                (algebraMap K L (sK i) * (bL.repr z (eS i).1) ^ p) := by rw [hy_mul]; ring
      simp_rw [hterm, ← Finset.mul_sum, hrel_L, mul_zero]
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero p
      ((map_ne_zero_iff _ (IsFractionRing.injective Vbar L)).mpr hyk_ne))
  -- Lift `yBar` to `Ṽ` with coordinate `k` equal to `1`:
  let yTilde : Fin S.card → Filter.Germ (𝒰 : Filter U) V := fun i ↦
    if i = k then 1 else (Ideal.Quotient.mk_surjective (yBar i)).choose
  have hyTilde_mk : ∀ i, Ideal.Quotient.mk P (yTilde i) = yBar i := fun i ↦ by
    by_cases hik : i = k
    · subst hik; simp [yTilde, hyBar_k]
    · simp only [yTilde, hik, ↓reduceIte]
      exact (Ideal.Quotient.mk_surjective (yBar i)).choose_spec
  let yU : Fin S.card → U → V := fun i ↦
    if i = k then fun _ ↦ 1 else Quotient.out (yTilde i)
  have hyU_coe : ∀ i, (↑(yU i) : Filter.Germ (𝒰 : Filter U) V) = yTilde i := fun i ↦ by
    by_cases hik : i = k
    · subst hik; simp [yU, yTilde]; rfl
    · simp only [yU, hik, ↓reduceIte]; exact Quotient.out_eq _
  have hsum_mem_P :
      (∑ i : Fin S.card, algebraMap V (Filter.Germ (𝒰 : Filter U) V) (sV i) *
        (yTilde i) ^ p) ∈ P := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum]
    simp only [map_mul, map_pow, hyTilde_mk]
    exact hrel_Vbar
  -- For every `c ≠ 0` in `V`, pick `u_c : U` where `c ∣ ∑ i, sV i * (yU i u_c) ^ p`:
  have hex_u : ∀ c : {c : V // c ≠ 0},
      ∃ u : U, c.1 ∣ ∑ i : Fin S.card, sV i * (yU i u) ^ p := fun c ↦ by
    have hdvd := mem_sepIdeal_iff.mp (hP_le hsum_mem_P) c.1 c.2
    have hcoe_sum : ∀ A : Finset (Fin S.card),
        (∑ i ∈ A, algebraMap V (Filter.Germ (𝒰 : Filter U) V) (sV i) * (yTilde i) ^ p) =
          (↑(fun u ↦ ∑ i ∈ A, sV i * (yU i u) ^ p) : Filter.Germ (𝒰 : Filter U) V) := by
      intro A
      induction A using Finset.induction_on with
      | empty => simp; rfl
      | insert j B hjB ih =>
        rw [Finset.sum_insert hjB, ih, ← hyU_coe j, Filter.Germ.algebraMap_eq]
        simp only [Finset.sum_insert hjB]
        rfl
    rw [hcoe_sum Finset.univ, Filter.Germ.algebraMap_eq, germ_coe_dvd_coe_iff] at hdvd
    exact hdvd.exists
  choose uOf huOf using hex_u
  -- Equip `{c : V // c ≠ 0}` with divisibility preorder so `v (c) → 0` along `atTop`:
  let C_ord : Preorder {c : V // c ≠ 0} :=
    { le := fun c₁ c₂ ↦ c₁.1 ∣ c₂.1
      le_refl := fun c ↦ dvd_rfl
      le_trans := fun _ _ _ ↦ dvd_trans }
  have _ : Nonempty {c : V // c ≠ 0} := ⟨⟨1, one_ne_zero⟩⟩
  have _ : @IsDirected {c : V // c ≠ 0} C_ord.le :=
    ⟨fun c₁ c₂ ↦ ⟨⟨c₁.1 * c₂.1, mul_ne_zero c₁.2 c₂.2⟩,
      dvd_mul_right c₁.1 c₂.1, dvd_mul_left c₂.1 c₁.1⟩⟩
  let lC : Filter {c : V // c ≠ 0} := @Filter.atTop {c : V // c ≠ 0} C_ord
  have _ : lC.NeBot := @Filter.atTop_neBot {c : V // c ≠ 0} C_ord _ _
  let xNet : Fin S.card → {c : V // c ≠ 0} → E := fun i c ↦
    algebraMap K E (algebraMap V K (yU i (uOf c)))
  have hval_algebraMap : ∀ r : K, Valued.v (algebraMap K E r) = v r := fun r ↦ by
    rw [UniformSpace.Completion.algebraMap_def]
    exact Valued.extensionValuation_apply_coe (WithVal.toVal v r)
  have htendsto_sum :
      Tendsto (fun c ↦ ∑ i : Fin S.card, algebraMap V E (sV i) * (xNet i c) ^ p) lC (𝓝 0) := by
    rw [(Valued.hasBasis_nhds_zero E (_root_.ValuationRing.ValueGroup V K)).tendsto_right_iff]
    intro γ _
    obtain ⟨rE, sE, hrE₀, hsE₀, hrs_eq⟩ := Valuation.exists_div_eq_of_unit Valued.v γ
    obtain ⟨rk, hrk⟩ := Valued.exists_coe_eq_v rE
    obtain ⟨sk, hsk⟩ := Valued.exists_coe_eq_v sE
    have hrk_ne : rk.ofVal ≠ 0 := fun h0 ↦
      hrE₀.ne' (hrk.trans (by change v rk.ofVal = 0; rw [h0, map_zero]))
    have hsk_ne : sk.ofVal ≠ 0 := fun h0 ↦
      hsE₀.ne' (hsk.trans (by change v sk.ofVal = 0; rw [h0, map_zero]))
    obtain ⟨num, den, hden, hnd⟩ := IsFractionRing.div_surjective (A := V) (rk.ofVal / sk.ofVal)
    have hnum_ne : num ≠ 0 := fun h0 ↦
      div_ne_zero hrk_ne hsk_ne (by simp [← hnd, h0])
    have hva_lt : v (algebraMap V K a) < 1 :=
      lt_of_le_of_ne (hv.map_le_one a) fun h1 ↦ ha_unit
        (hv.isUnit_of_one
          (IsUnit.mk0 _ ((map_ne_zero_iff _ (IsFractionRing.injective V K)).mpr ha₀)) h1)
    let c₀ : {c : V // c ≠ 0} := ⟨num * a, mul_ne_zero hnum_ne ha₀⟩
    refine Filter.mem_of_superset (f := lC) (@Filter.mem_atTop _ C_ord c₀) fun c hc_dvd ↦ ?_
    change Valued.v.restrict _ < γ.1
    rw [← hrs_eq, ← map_div₀]
    have hsum_eq : (∑ i : Fin S.card, algebraMap V E (sV i) * (xNet i c) ^ p) =
        algebraMap K E (algebraMap V K (∑ i : Fin S.card, sV i * (yU i (uOf c)) ^ p)) := by
      simp only [xNet, IsScalarTower.algebraMap_apply V K E, map_sum, map_mul, map_pow]
    rw [hsum_eq]
    have hle_c : v (algebraMap V K (∑ i : Fin S.card, sV i * (yU i (uOf c)) ^ p)) ≤
        v (algebraMap V K c.1) := hv.le_of_dvd (huOf c)
    have hle_c₀ : v (algebraMap V K c.1) ≤ v (algebraMap V K c₀.1) := hv.le_of_dvd hc_dvd
    have hlt_q : v (algebraMap V K c₀.1) < v (rk.ofVal / sk.ofVal) := by
      have hvnum_pos : 0 < v (algebraMap V K num) :=
        (Valuation.pos_iff v).mpr ((map_ne_zero_iff _ (IsFractionRing.injective V K)).mpr hnum_ne)
      have hvden_pos : 0 < v (algebraMap V K (den : V)) :=
        (Valuation.pos_iff v).mpr
          ((map_ne_zero_iff _ (IsFractionRing.injective V K)).mpr (nonZeroDivisors.ne_zero hden))
      calc v (algebraMap V K (num * a))
          = v (algebraMap V K num) * v (algebraMap V K a) := by
            rw [RingHom.map_mul, Valuation.map_mul]
        _ < v (algebraMap V K num) := mul_lt_of_lt_one_right hvnum_pos hva_lt
        _ ≤ v (algebraMap V K num) / v (algebraMap V K (den : V)) := by
            rw [le_div_iff₀ hvden_pos]
            exact mul_le_of_le_one_right' (hv.map_le_one (den : V))
        _ = v (rk.ofVal / sk.ofVal) := by rw [← Valuation.map_div, hnd]
    have hv_lt : Valued.v (algebraMap K E
        (algebraMap V K (∑ i : Fin S.card, sV i * (yU i (uOf c)) ^ p))) <
        Valued.v (rE / sE) := by
      rw [hval_algebraMap, Valuation.map_div,
        show Valued.v rE = v rk.ofVal from hrk,
        show Valued.v sE = v sk.ofVal from hsk, ← Valuation.map_div]
      exact (hle_c.trans hle_c₀).trans_lt hlt_q
    exact (Valuation.restrict_lt_iff (v := Valued.v)).mpr hv_lt
  have htendsto_k := tendsto_zero_of_tendsto_sum_pow_mul hsE_indep htendsto_sum k
  have hxk_one : xNet k = fun _ ↦ 1 := by
    funext c; simp [xNet, yU]
  rw [hxk_one] at htendsto_k
  exact absurd (tendsto_nhds_unique htendsto_k tendsto_const_nhds) zero_ne_one

end SeparabilityTransfer

/-! ### Private Section 4: Lifting finitely generated separable residue subfields to `W` -/

section ResidueFieldSection

private lemma exists_algHom_lift_transcendental {K W : Type*} [Field K] [CommRing W]
    [IsLocalRing W] [Algebra K W] :
    let L := IsLocalRing.ResidueField W
    ∀ {E : IntermediateField K L} (s : Finset E)
      (_ : AlgebraicIndependent K ((↑) : s → E)),
      ∃ σ₀ : IntermediateField.adjoin K (s : Set E) →ₐ[K] W,
        ∀ x : IntermediateField.adjoin K (s : Set E),
          IsLocalRing.residue W (σ₀ x) = ((x : E) : L) := by
  classical
  intro L E s hs_ind
  let K₀ := IntermediateField.adjoin K (s : Set E)
  let P := MvPolynomial s K
  let evK₀ : P →ₐ[K] K₀ :=
    MvPolynomial.aeval (fun t : s ↦ (⟨t.1, IntermediateField.subset_adjoin K (s : Set E) t.2⟩ : K₀))
  have hevK₀_inj : Function.Injective evK₀ := by
    intro p₁ p₂ hp
    have hevE : MvPolynomial.aeval ((↑) : s → E) p₁ = MvPolynomial.aeval ((↑) : s → E) p₂ := by
      have hcomp : (IsScalarTower.toAlgHom K K₀ E).comp evK₀ =
          MvPolynomial.aeval ((↑) : s → E) := by
        ext t
        simp [evK₀]
      simpa [← hcomp] using congrArg (IsScalarTower.toAlgHom K K₀ E) hp
    exact hs_ind hevE
  have hunit_K₀ : ∀ q : nonZeroDivisors P, IsUnit (evK₀ q.1) := fun q ↦
    isUnit_iff_ne_zero.mpr ((map_ne_zero_iff evK₀ hevK₀_inj).mpr (nonZeroDivisors.ne_zero q.2))
  let φ_ring : FractionRing P →+* K₀ := IsLocalization.lift (M := nonZeroDivisors P) hunit_K₀
  let φ : FractionRing P →ₐ[K] K₀ :=
    { φ_ring with
      commutes' := fun c ↦ by
        rw [IsScalarTower.algebraMap_apply K P (FractionRing P)]
        change IsLocalization.lift hunit_K₀ (algebraMap P (FractionRing P) (MvPolynomial.C c)) = _
        rw [IsLocalization.lift_eq]
        exact evK₀.commutes c }
  have hφ_surj : Function.Surjective φ := by
    intro x
    let F : IntermediateField K E := φ.fieldRange.map (IsScalarTower.toAlgHom K K₀ E)
    have hs_le : (s : Set E) ⊆ F := fun y hy ↦ by
      change y ∈ (φ.fieldRange.map (IsScalarTower.toAlgHom K K₀ E) : Set E)
      rw [IntermediateField.coe_map, Set.mem_image]
      refine ⟨evK₀ (MvPolynomial.X ⟨y, hy⟩), ?_, ?_⟩
      · exact ⟨algebraMap P (FractionRing P) (MvPolynomial.X ⟨y, hy⟩),
          by change φ _ = _; simp [φ, φ_ring, IsLocalization.lift_eq]⟩
      · dsimp only [evK₀]
        rw [MvPolynomial.aeval_X]
        rfl
    have hK₀_le : K₀ ≤ F := IntermediateField.adjoin_le_iff.mpr hs_le
    have hxF : (x : E) ∈ (F : Set E) := hK₀_le x.2
    rw [IntermediateField.coe_map, Set.mem_image] at hxF
    obtain ⟨z, ⟨u, hu⟩, hz_eq⟩ := hxF
    exact ⟨u, hu.trans (Subtype.ext hz_eq)⟩
  let eK₀ : FractionRing P ≃ₐ[K] K₀ := AlgEquiv.ofBijective φ ⟨φ.injective, hφ_surj⟩
  choose tW htW using fun t : s ↦ IsLocalRing.residue_surjective ((t.1 : E) : L)
  let τ : P →ₐ[K] W := MvPolynomial.aeval tW
  have hres_τ : ∀ p : P, IsLocalRing.residue W (τ p) = ((evK₀ p : E) : L) := by
    let resAlg : W →ₐ[K] L :=
      { IsLocalRing.residue W with
        commutes' := fun _ ↦ rfl }
    let incAlg : K₀ →ₐ[K] L := E.val.comp (IsScalarTower.toAlgHom K K₀ E)
    have hcomp : resAlg.comp τ = incAlg.comp evK₀ := by
      ext t
      simp only [AlgHom.comp_apply, τ, evK₀, MvPolynomial.aeval_X]
      exact htW t
    exact fun p ↦ AlgHom.congr_fun hcomp p
  have hunit_W : ∀ q : nonZeroDivisors P, IsUnit (τ q.1) := fun q ↦ by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit, hres_τ]
    have hne0 : evK₀ q.1 ≠ 0 := (map_ne_zero_iff evK₀ hevK₀_inj).mpr (nonZeroDivisors.ne_zero q.2)
    exact (map_ne_zero_iff (E.val.comp (IsScalarTower.toAlgHom K K₀ E))
      (E.val.comp (IsScalarTower.toAlgHom K K₀ E)).injective).mpr hne0
  let ψ_ring : FractionRing P →+* W := IsLocalization.lift (M := nonZeroDivisors P) hunit_W
  let ψ : FractionRing P →ₐ[K] W :=
    { ψ_ring with
      commutes' := fun c ↦ by
        rw [IsScalarTower.algebraMap_apply K P (FractionRing P)]
        change IsLocalization.lift hunit_W (algebraMap P (FractionRing P) (MvPolynomial.C c)) = _
        rw [IsLocalization.lift_eq]
        exact τ.commutes c }
  have hres_ψ : (IsLocalRing.residue W).comp ψ.toRingHom =
      (E.val.comp (IsScalarTower.toAlgHom K K₀ E)).toRingHom.comp φ.toRingHom := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors P) (RingHom.ext fun p ↦ ?_)
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    change IsLocalRing.residue W (ψ_ring (algebraMap P (FractionRing P) p)) =
      ((φ_ring (algebraMap P (FractionRing P) p) : E) : L)
    rw [IsLocalization.lift_eq, IsLocalization.lift_eq]
    exact hres_τ p
  refine ⟨ψ.comp eK₀.symm.toAlgHom, fun x ↦ ?_⟩
  have h1 := RingHom.congr_fun hres_ψ (eK₀.symm x)
  have hφ_symm : φ (eK₀.symm x) = x := eK₀.apply_symm_apply x
  simpa [AlgHom.comp_apply, hφ_symm] using h1

private lemma exists_algHom_lift_separable_step {K W : Type*} [Field K] [CommRing W]
    [HenselianLocalRing W] [Algebra K W] :
    let L := IsLocalRing.ResidueField W
    ∀ {E : IntermediateField K L} {F : IntermediateField K E}
      (σF : F →ₐ[K] W)
      (_ : ∀ x : F, IsLocalRing.residue W (σF x) = ((x : E) : L))
      {β : E} (_ : IsSeparable F β),
      ∃ σ' : (IntermediateField.adjoin F ({β} : Set E)).restrictScalars K →ₐ[K] W,
        ∀ x : (IntermediateField.adjoin F ({β} : Set E)).restrictScalars K,
          IsLocalRing.residue W (σ' x) = ((x : E) : L) := by
  intro L E F σF hσF β hβ_sep
  let _ : Algebra F W := σF.toRingHom.toAlgebra
  have _ : IsScalarTower K F W := IsScalarTower.of_algebraMap_eq' σF.comp_algebraMap.symm
  let _ : Algebra F L := (E.val.comp (IsScalarTower.toAlgHom K F E)).toRingHom.toAlgebra
  let resF : W →ₐ[F] L :=
    { IsLocalRing.residue W with
      commutes' := fun x ↦ hσF x }
  have hβ_int : IsIntegral F β := hβ_sep.isIntegral
  let pb : PowerBasis F F⟮β⟯ := IntermediateField.adjoin.powerBasis hβ_int
  have hpb_gen : (pb.gen : E) = β := IntermediateField.AdjoinSimple.algebraMap_gen F β
  let g : F[X] := minpoly F pb.gen
  have hg_eq : minpoly F β = g := by
    rw [← hpb_gen]
    exact minpoly.algebraMap_eq F⟮β⟯.val.injective pb.gen
  have hg_monic : g.Monic := minpoly.monic pb.isIntegral_gen
  have hg_sep : g.Separable := hg_eq ▸ hβ_sep
  let gW : W[X] := g.map σF.toRingHom
  have hgW_monic : gW.Monic := hg_monic.map σF.toRingHom
  obtain ⟨a₀, ha₀⟩ := IsLocalRing.residue_surjective (β : L)
  have hres_map : ∀ q : F[X],
      IsLocalRing.residue W ((q.map σF.toRingHom).eval a₀) = (Polynomial.aeval β q : L) :=
    fun q ↦ by
      have hcomp : (IsLocalRing.residue W).comp σF.toRingHom =
          E.val.toRingHom.comp (algebraMap F E) := RingHom.ext hσF
      rw [Polynomial.eval_map, Polynomial.hom_eval₂, hcomp, ha₀]
      exact (Polynomial.hom_eval₂ q (algebraMap F E) E.val.toRingHom β).symm
  have hgW_eval : gW.eval a₀ ∈ IsLocalRing.maximalIdeal W := by
    rw [← IsLocalRing.residue_eq_zero_iff]
    dsimp only [gW]
    rw [hres_map, ← hg_eq, minpoly.aeval]
    rfl
  have hgW_deriv : IsUnit (gW.derivative.eval a₀) := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
    have hd : gW.derivative = g.derivative.map σF.toRingHom :=
      Polynomial.derivative_map g σF.toRingHom
    rw [hd, hres_map]
    have hne : Polynomial.aeval β g.derivative ≠ 0 :=
      hg_sep.aeval_derivative_ne_zero (by rw [← hg_eq]; exact minpoly.aeval F β)
    exact (map_ne_zero_iff E.val E.val.injective).mpr hne
  obtain ⟨b, hb_root, hb_sub⟩ :=
    HenselianLocalRing.is_henselian gW hgW_monic a₀ hgW_eval hgW_deriv
  have hb_res : IsLocalRing.residue W b = (β : L) := by
    rw [← ha₀, ← sub_eq_zero, ← map_sub]
    exact (IsLocalRing.residue_eq_zero_iff _).mpr hb_sub
  have hb_aeval : Polynomial.aeval b g = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map]
    exact hb_root
  let liftF : F⟮β⟯ →ₐ[F] W := pb.lift b hb_aeval
  let incEL : E →ₐ[F] L :=
    { E.val.toRingHom with
      commutes' := fun _ ↦ rfl }
  let incF : F⟮β⟯ →ₐ[F] L := incEL.comp F⟮β⟯.val
  have hcomp_eq : resF.comp liftF = incF := by
    apply pb.algHom_ext
    simp only [AlgHom.comp_apply, liftF, pb.lift_gen]
    exact hb_res.trans (congrArg Subtype.val hpb_gen.symm)
  exact ⟨liftF.restrictScalars K, fun x ↦ AlgHom.congr_fun hcomp_eq x⟩

private lemma exists_tuple_lift_of_transcendentalSeparable
    {K W : Type*} [Field K] [CommRing W] [HenselianLocalRing W] [Algebra K W]
    [Algebra.IsTranscendentalSeparable K (IsLocalRing.ResidueField W)]
    {n m : ℕ} (g : Fin m → MvPolynomial (Fin n) K)
    (zL : Fin n → IsLocalRing.ResidueField W)
    (hzL : ∀ j : Fin m, MvPolynomial.aeval zL (g j) = 0) :
    ∃ w' : Fin n → W,
      (∀ j : Fin m, MvPolynomial.aeval w' (g j) = 0) ∧
      (∀ i : Fin n, IsLocalRing.residue W (w' i) = zL i) := by
  classical
  let L := IsLocalRing.ResidueField W
  let E : IntermediateField K L := IntermediateField.adjoin K (Set.range zL)
  have _ : Algebra.EssFiniteType K E :=
    IntermediateField.essFiniteType_iff.mpr
      ⟨Finset.univ.image zL, by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]⟩
  have _ : Algebra.IsTranscendentalSeparable K E :=
    Algebra.IsTranscendentalSeparable.of_algHom E.val
  have hE_sepGen : Algebra.IsSeparablyGenerated K E :=
    Algebra.IsTranscendentalSeparable.isSeparablyGenerated_of_essFiniteType K E
  obtain ⟨s, hs_tb, hs_sep⟩ :=
    (Algebra.isSeparablyGenerated_iff_exists_finset_isSeparatingTranscendenceBasis K E).mp
      hE_sepGen
  obtain ⟨σ₀, hσ₀⟩ := exists_algHom_lift_transcendental (W := W) s hs_tb.1
  let K₀ : IntermediateField K E := IntermediateField.adjoin K (s : Set E)
  let zE : Fin n → E := fun i ↦
    ⟨zL i, IntermediateField.subset_adjoin K (Set.range zL) ⟨i, rfl⟩⟩
  have hind : ∀ k : ℕ, k ≤ n →
      ∃ (Fk : IntermediateField K E) (σk : Fk →ₐ[K] W),
        K₀ ≤ Fk ∧
        (∀ i : Fin n, i.1 < k → zE i ∈ Fk) ∧
        (∀ x : Fk, IsLocalRing.residue W (σk x) = ((x : E) : L)) := by
    intro k
    induction k with
    | zero => exact fun _ ↦ ⟨K₀, σ₀, le_rfl, fun i hi ↦ (Nat.not_lt_zero i.1 hi).elim, hσ₀⟩
    | succ k ih =>
      intro hk
      obtain ⟨Fk, σk, hK₀_le, hmem_k, hσk⟩ := ih (Nat.le_of_succ_le hk)
      let ik : Fin n := ⟨k, hk⟩
      let _ : Algebra K₀ Fk := (IntermediateField.inclusion hK₀_le).toRingHom.toAlgebra
      have _ : IsScalarTower K₀ Fk E := IsScalarTower.of_algebraMap_eq' rfl
      have hFk_sep : Algebra.IsSeparable Fk E :=
        Algebra.isSeparable_tower_top_of_isSeparable K₀ Fk E
      have hβ_sep : IsSeparable Fk (zE ik) := Algebra.IsSeparable.isSeparable Fk (zE ik)
      obtain ⟨σ', hσ'⟩ := exists_algHom_lift_separable_step σk hσk hβ_sep
      let Fk' : IntermediateField K E :=
        (IntermediateField.adjoin Fk ({zE ik} : Set E)).restrictScalars K
      have hFk_le : Fk ≤ Fk' := fun x hx ↦
        IntermediateField.algebraMap_mem Fk⟮zE ik⟯ ⟨x, hx⟩
      refine ⟨Fk', σ', hK₀_le.trans hFk_le, fun i hi ↦ ?_, hσ'⟩
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with hik | hilt
      · have hi_eq : i = ik := Fin.ext hik
        rw [hi_eq]
        exact IntermediateField.subset_adjoin Fk ({zE ik} : Set E) rfl
      · exact hFk_le (hmem_k i hilt)
  obtain ⟨Fn, σn, _, hmem_n, hσn⟩ := hind n le_rfl
  let zF : Fin n → Fn := fun i ↦ ⟨zE i, hmem_n i i.2⟩
  let ι : Fn →ₐ[K] L := E.val.comp Fn.val
  have hι_zF : ∀ i, ι (zF i) = zL i := fun _ ↦ rfl
  refine ⟨fun i ↦ σn (zF i), fun j ↦ ?_, fun i ↦ hσn (zF i)⟩
  have hcomp_σ : (MvPolynomial.aeval (fun i ↦ σn (zF i))) =
      σn.comp (MvPolynomial.aeval zF) := by
    ext i; simp
  have hcomp_ι : ι.comp (MvPolynomial.aeval zF) = MvPolynomial.aeval zL := by
    ext i; simp [hι_zF]
  have hzero_Fn : MvPolynomial.aeval zF (g j) = 0 :=
    ι.injective (by rw [map_zero]; exact (AlgHom.congr_fun hcomp_ι (g j)).trans (hzL j))
  rw [AlgHom.congr_fun hcomp_σ (g j), AlgHom.comp_apply, hzero_Fn, map_zero]

end ResidueFieldSection

/-! ### Public Section 5: Moret-Bailly's Greenberg approximation theorem and corollaries -/

private lemma exists_root_of_mem_prime {V R : Type u} [CommRing V] [IsDomain V]
    [CommRing R] [IsDomain R] [ValuationRing R] [HenselianLocalRing R] [Algebra V R]
    (P : Ideal R) [P.IsPrime]
    (hdisj : ∀ c : V, c ≠ 0 → algebraMap V R c ∉ P)
    (hsep : ∀ (L : Type u) [Field L] [Algebra (R ⧸ P) L] [IsFractionRing (R ⧸ P) L]
      [Algebra (FractionRing V) L],
      (∀ v : V, algebraMap (FractionRing V) L (algebraMap V (FractionRing V) v) =
        algebraMap (R ⧸ P) L (Ideal.Quotient.mk P (algebraMap V R v))) →
      Algebra.IsTranscendentalSeparable (FractionRing V) L)
    {n m : ℕ} (f : Fin m → MvPolynomial (Fin n) V) (z : Fin n → R)
    (hfz : ∀ j : Fin m, MvPolynomial.aeval z (f j) ∈ P) :
    ∃ z' : Fin n → R,
      (∀ j : Fin m, MvPolynomial.aeval z' (f j) = 0) ∧
      (∀ i : Fin n, z i - z' i ∈ P) := by
  let W := Localization.AtPrime P
  have _ : HenselianLocalRing W := henselianLocalRing_localization_atPrime P
  let K := FractionRing V
  let φVW : V →+* W := (algebraMap R W).comp (algebraMap V R)
  have hunit_V_W : ∀ c : nonZeroDivisors V, IsUnit (φVW c.1) := fun c ↦
    IsLocalization.map_units W
      (⟨algebraMap V R c.1, hdisj c.1 (nonZeroDivisors.ne_zero c.2)⟩ : P.primeCompl)
  let ιKW : K →+* W := IsLocalization.lift (M := nonZeroDivisors V) hunit_V_W
  let _ : Algebra K W := ιKW.toAlgebra
  have hιKW_eq : ∀ v : V, algebraMap K W (algebraMap V K v) = algebraMap R W (algebraMap V R v) :=
    fun v ↦ IsLocalization.lift_eq hunit_V_W v
  have hcomm_KL : ∀ v : V,
      algebraMap K P.ResidueField (algebraMap V K v) =
        algebraMap (R ⧸ P) P.ResidueField (Ideal.Quotient.mk P (algebraMap V R v)) := fun v ↦ by
    rw [IsScalarTower.algebraMap_apply K W P.ResidueField,
      IsLocalRing.ResidueField.algebraMap_eq, hιKW_eq v,
      Ideal.algebraMap_quotient_residueField_mk,
      IsScalarTower.algebraMap_apply R W P.ResidueField,
      IsLocalRing.ResidueField.algebraMap_eq]
  have _ : Algebra.IsTranscendentalSeparable K P.ResidueField :=
    hsep P.ResidueField hcomm_KL
  let gK : Fin m → MvPolynomial (Fin n) K := fun j ↦ MvPolynomial.map (algebraMap V K) (f j)
  let zL : Fin n → P.ResidueField := fun i ↦ algebraMap R P.ResidueField (z i)
  have hzL_zero : ∀ j : Fin m, MvPolynomial.aeval zL (gK j) = 0 := fun j ↦ by
    have haev : MvPolynomial.aeval zL (gK j) =
        algebraMap R P.ResidueField (MvPolynomial.aeval z (f j)) := by
      dsimp only [gK, zL]
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.aeval_def]
      have hcomp_VL : (algebraMap K P.ResidueField).comp (algebraMap V K) =
          (algebraMap R P.ResidueField).comp (algebraMap V R) :=
        RingHom.ext fun v ↦ by
          simp only [RingHom.comp_apply]
          rw [IsScalarTower.algebraMap_apply K W P.ResidueField,
            IsLocalRing.ResidueField.algebraMap_eq, hιKW_eq v,
            IsScalarTower.algebraMap_apply R W P.ResidueField,
            IsLocalRing.ResidueField.algebraMap_eq]
      rw [hcomp_VL, MvPolynomial.hom_eval₂]
    rw [haev]
    exact Ideal.algebraMap_residueField_eq_zero.mpr (hfz j)
  obtain ⟨w', hw'_zero, hw'_res⟩ :=
    exists_tuple_lift_of_transcendentalSeparable (K := K) (W := W) gK zL hzL_zero
  choose z' hz'_W hz'_sub using fun i : Fin n ↦ exists_preimage_of_residue_eq P (hw'_res i)
  have hinj_W : Function.Injective (algebraMap R W) :=
    IsLocalization.injective W P.primeCompl_le_nonZeroDivisors
  refine ⟨z', fun j ↦ ?_, hz'_sub⟩
  apply hinj_W
  rw [map_zero]
  have haev : algebraMap R W (MvPolynomial.aeval z' (f j)) = MvPolynomial.aeval w' (gK j) := by
    dsimp only [gK]
    rw [MvPolynomial.aeval_def w', MvPolynomial.eval₂_map, MvPolynomial.aeval_def z']
    have hcomp_VW : (algebraMap K W).comp (algebraMap V K) =
        (algebraMap R W).comp (algebraMap V R) :=
      RingHom.ext fun v ↦ hιKW_eq v
    rw [hcomp_VW, MvPolynomial.hom_eval₂]
    congr 1; funext i; exact hz'_W i
  rw [haev, hw'_zero j]

/-- **Moret-Bailly's Greenberg approximation theorem**: every Henselian valuation domain `V` whose
completed fraction field `(ValuationRing.valuation V (FractionRing V)).Completion` is
transcendentally separable over `FractionRing V` satisfies `ValuationRing.HasGreenbergApproximation
V`. -/
theorem hasGreenbergApproximation_of_isTranscendentalSeparable_completion
    (V : Type u) [CommRing V] [IsDomain V] [ValuationRing V] [HenselianLocalRing V]
    [Algebra.IsTranscendentalSeparable (FractionRing V)
      (ValuationRing.valuation V (FractionRing V)).Completion] :
    HasGreenbergApproximation V := by
  classical
  by_cases hField : IsField V
  · exact hasGreenbergApproximation_of_isField hField
  have ⟨a₀, ha₀, ha₀_unit⟩ : ∃ a₀ : V, a₀ ≠ 0 ∧ ¬ IsUnit a₀ := by
    by_contra h_all
    push Not at h_all
    exact hField
      { exists_pair_ne := exists_pair_ne V
        mul_comm := mul_comm
        mul_inv_cancel := fun {x} hx ↦
          let ⟨u, hu⟩ := h_all x hx
          ⟨↑u⁻¹, hu ▸ u.mul_inv⟩ }
  intro n m f
  by_contra h_fail
  push Not at h_fail
  let U : Type u := { p : ℕ × V // 0 < p.1 ∧ p.2 ≠ 0 }
  let U_ord : Preorder U :=
    { le := fun u₁ u₂ ↦ u₁.1.1 ≤ u₂.1.1 ∧ u₁.1.2 ∣ u₂.1.2
      le_refl := fun u ↦ ⟨le_rfl, dvd_rfl⟩
      le_trans := fun _ _ _ h₁ h₂ ↦ ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩ }
  have _ : Nonempty U := ⟨⟨(1, 1), Nat.one_pos, one_ne_zero⟩⟩
  have _ : @IsDirected U U_ord.le :=
    ⟨fun u₁ u₂ ↦ ⟨⟨(max u₁.1.1 u₂.1.1, u₁.1.2 * u₂.1.2),
      lt_of_lt_of_le u₁.2.1 (le_max_left _ _), mul_ne_zero u₁.2.2 u₂.2.2⟩,
      ⟨le_max_left _ _, dvd_mul_right _ _⟩,
      ⟨le_max_right _ _, dvd_mul_left _ _⟩⟩⟩
  let l_top : Filter U := @Filter.atTop U U_ord
  have _ : l_top.NeBot := @Filter.atTop_neBot U U_ord _ _
  let 𝒰 : Ultrafilter U := Ultrafilter.of l_top
  have h𝒰_le : (𝒰 : Filter U) ≤ l_top := Ultrafilter.of_le l_top
  choose aU haU_ne haU_unit zU hzU_dvd hzU_no_sol using fun u : U ↦ show ∃ a : V,
      a ≠ 0 ∧ ¬ IsUnit a ∧ ∃ z : Fin n → V,
        (∀ j : Fin m, a ^ u.1.1 * u.1.2 ∣ MvPolynomial.eval z (f j)) ∧
        ∀ z' : Fin n → V, (∀ j : Fin m, MvPolynomial.eval z' (f j) = 0) →
          ∃ i : Fin n, ¬ a ∣ z i - z' i from by
    obtain ⟨a, ha₀, ha_unit, hnot⟩ := h_fail u.1.1 u.1.2 u.2.1 u.2.2
    exact ⟨a, ha₀, ha_unit, hnot (mul_ne_zero (pow_ne_zero _ ha₀) u.2.2)⟩
  let Vtilde := Filter.Germ (𝒰 : Filter U) V
  let q : Ideal Vtilde := sepIdeal 𝒰 V
  have _ : q.IsPrime := sepIdeal_isPrime 𝒰 ha₀ ha₀_unit
  let atilde : Vtilde := (↑aU : _)
  have hatilde_ne : atilde ≠ 0 := fun h0 ↦
    let ⟨u, hu⟩ := (Filter.Germ.coe_eq.mp h0).exists; haU_ne u hu
  have hatilde_unit : ¬ IsUnit atilde := fun hu ↦
    let ⟨u, hu⟩ := (germ_isUnit_coe_iff.mp hu).exists; haU_unit u hu
  let z : Fin n → Vtilde := fun i ↦ (↑(fun u : U ↦ zU u i) : _)
  have ⟨z', hz'_zero, hz'_dvd⟩ : ∃ z' : Fin n → Vtilde,
      (∀ j : Fin m, MvPolynomial.aeval z' (f j) = 0) ∧
      (∀ i : Fin n, atilde ∣ z i - z' i) := by
    by_cases hatilde_q : atilde ∈ q
    · let P : Ideal Vtilde := ⨅ N : ℕ, Ideal.span {atilde ^ (N + 1)}
      have hP_mem_iff : ∀ x : Vtilde, x ∈ P ↔ ∀ N : ℕ, atilde ^ (N + 1) ∣ x := fun x ↦ by
        simp only [P, Ideal.mem_iInf, Ideal.mem_span_singleton]
      have hP_le : P ≤ q := fun x hx ↦ by
        rw [mem_sepIdeal_iff]
        intro c hc
        exact (mem_sepIdeal_iff.mp hatilde_q c hc).trans ((pow_one atilde) ▸ (hP_mem_iff x).mp hx 0)
      have hP_disj : ∀ c : V, c ≠ 0 → algebraMap V Vtilde c ∉ P := fun c hc hx ↦
        algebraMap_notMem_sepIdeal 𝒰 ha₀ ha₀_unit hc (hP_le hx)
      have hP_prime : P.IsPrime := by
        refine ⟨fun htop ↦ hP_disj 1 one_ne_zero (htop ▸ Submodule.mem_top), fun {x y} hxy ↦ ?_⟩
        by_contra hnot
        obtain ⟨hx, hy⟩ := not_or.mp hnot
        rw [hP_mem_iff] at hx hy hxy
        push Not at hx hy
        obtain ⟨N₁, hnd₁⟩ := hx
        obtain ⟨N₂, hnd₂⟩ := hy
        have hd₁ : x ∣ atilde ^ (N₁ + 1) :=
          (ValuationRing.dvd_total x (atilde ^ (N₁ + 1))).resolve_right hnd₁
        have hd₂ : y ∣ atilde ^ (N₂ + 1) :=
          (ValuationRing.dvd_total y (atilde ^ (N₂ + 1))).resolve_right hnd₂
        have hd_mul : x * y ∣ atilde ^ (N₁ + N₂ + 2) := by
          have hexp : N₁ + 1 + (N₂ + 1) = N₁ + N₂ + 2 := by omega
          rw [← hexp, pow_add]
          exact mul_dvd_mul hd₁ hd₂
        have hd_pow : atilde ^ (N₁ + N₂ + 2) * atilde ∣ atilde ^ (N₁ + N₂ + 2) * 1 := by
          rw [← pow_succ, mul_one]
          exact (hxy (N₁ + N₂ + 2)).trans hd_mul
        have hpow_ne : atilde ^ (N₁ + N₂ + 2) ≠ 0 := pow_ne_zero _ hatilde_ne
        exact hatilde_unit (isUnit_iff_dvd_one.mpr ((mul_dvd_mul_iff_left hpow_ne).mp hd_pow))
      have hfz_mem_P : ∀ j : Fin m, MvPolynomial.aeval z (f j) ∈ P := fun j ↦ by
        rw [hP_mem_iff]
        intro N
        let u₀ : U := ⟨(N + 1, 1), Nat.succ_pos N, one_ne_zero⟩
        have hev_ge : ∀ᶠ u in (𝒰 : Filter U), U_ord.le u₀ u :=
          h𝒰_le (@Filter.mem_atTop U U_ord u₀)
        have hev_dvd : ∀ᶠ u in (𝒰 : Filter U),
            aU u ^ (N + 1) ∣ MvPolynomial.eval (zU u) (f j) :=
          hev_ge.mono fun u ⟨hN_le, _⟩ ↦
            ((pow_dvd_pow (aU u) hN_le).trans (dvd_mul_right _ u.1.2)).trans (hzU_dvd u j)
        have haev_z := Filter.Germ.mvPolynomial_aeval_self_coe (l := (𝒰 : Filter U))
          (fun i u ↦ zU u i) (f j)
        change (↑(fun u : U ↦ aU u ^ (N + 1)) : Vtilde) ∣
          MvPolynomial.aeval (fun i ↦ (↑(fun u ↦ zU u i) : Vtilde)) (f j)
        rw [haev_z, germ_coe_dvd_coe_iff]
        exact hev_dvd
      obtain ⟨z', hz'_zero, hz'_sub⟩ :=
        exists_root_of_mem_prime P hP_disj
          (fun L _ _ _ _ hcomm ↦
            isTranscendentalSeparable_sepIdeal_residueField 𝒰 ha₀ ha₀_unit P hP_le hcomm)
          f z hfz_mem_P
      exact ⟨z', hz'_zero, fun i ↦ (pow_one atilde) ▸ (hP_mem_iff _).mp (hz'_sub i) 0⟩
    · have hfz_mem_q : ∀ j : Fin m, MvPolynomial.aeval z (f j) ∈ q := fun j ↦ by
        rw [mem_sepIdeal_iff]
        intro c hc
        let u₀ : U := ⟨(1, c), Nat.one_pos, hc⟩
        have hev_ge : ∀ᶠ u in (𝒰 : Filter U), U_ord.le u₀ u :=
          h𝒰_le (@Filter.mem_atTop U U_ord u₀)
        have hev_dvd : ∀ᶠ u in (𝒰 : Filter U), c ∣ MvPolynomial.eval (zU u) (f j) :=
          hev_ge.mono fun u ⟨_, huc⟩ ↦
            (huc.trans (dvd_mul_left u.1.2 (aU u ^ u.1.1))).trans (hzU_dvd u j)
        have haev_z := Filter.Germ.mvPolynomial_aeval_self_coe (l := (𝒰 : Filter U))
          (fun i u ↦ zU u i) (f j)
        change algebraMap V Vtilde c ∣
          MvPolynomial.aeval (fun i ↦ (↑(fun u ↦ zU u i) : Vtilde)) (f j)
        rw [haev_z, Filter.Germ.algebraMap_eq, germ_coe_dvd_coe_iff]
        exact hev_dvd
      obtain ⟨z', hz'_zero, hz'_sub⟩ :=
        exists_root_of_mem_prime q
          (fun c hc ↦ algebraMap_notMem_sepIdeal 𝒰 ha₀ ha₀_unit hc)
          (fun L _ _ _ _ hcomm ↦
            isTranscendentalSeparable_sepIdeal_residueField 𝒰 ha₀ ha₀_unit q le_rfl hcomm)
          f z hfz_mem_q
      rw [mem_sepIdeal_iff] at hatilde_q
      push Not at hatilde_q
      obtain ⟨c₀, hc₀, hnd₀⟩ := hatilde_q
      have hatilde_dvd_c₀ : atilde ∣ algebraMap V Vtilde c₀ :=
        (ValuationRing.dvd_total atilde (algebraMap V Vtilde c₀)).resolve_right hnd₀
      exact ⟨z', hz'_zero, fun i ↦
        hatilde_dvd_c₀.trans (mem_sepIdeal_iff.mp (hz'_sub i) c₀ hc₀)⟩
  let z'U : Fin n → U → V := fun i ↦ Quotient.out (z' i)
  have hz'U_coe : ∀ i, (↑(z'U i) : Filter.Germ (𝒰 : Filter U) V) = z' i :=
    fun i ↦ Quotient.out_eq _
  have hev_zero : ∀ᶠ u in (𝒰 : Filter U),
      ∀ j : Fin m, MvPolynomial.eval (fun i ↦ z'U i u) (f j) = 0 := Filter.eventually_all.mpr
    fun j ↦ Filter.Germ.coe_eq.mp <| by
      have h0 := hz'_zero j
      rw [show z' = fun i ↦ (↑(z'U i) : Vtilde) from funext fun i ↦ (hz'U_coe i).symm,
        Filter.Germ.mvPolynomial_aeval_self_coe] at h0
      exact h0
  have hev_dvd_a : ∀ᶠ u in (𝒰 : Filter U), ∀ i : Fin n, aU u ∣ zU u i - z'U i u :=
    Filter.eventually_all.mpr fun i ↦ germ_coe_dvd_coe_iff.mp <| by
      have hd := hz'_dvd i
      rwa [show z i - z' i = (↑(fun u : U ↦ zU u i - z'U i u) : Vtilde) by
        dsimp only [z]; rw [← hz'U_coe i]; rfl] at hd
  obtain ⟨u, hu_zero, hu_dvd⟩ := (hev_zero.and hev_dvd_a).exists
  obtain ⟨i, hi_ndvd⟩ := hzU_no_sol u (fun i ↦ z'U i u) hu_zero
  exact hi_ndvd (hu_dvd i)

/-- Every Henselian valuation domain whose fraction field is perfect satisfies the Greenberg
approximation property. -/
theorem hasGreenbergApproximation_of_perfectField
    (V : Type u) [CommRing V] [IsDomain V] [ValuationRing V] [HenselianLocalRing V]
    [PerfectField (FractionRing V)] :
    HasGreenbergApproximation V :=
  hasGreenbergApproximation_of_isTranscendentalSeparable_completion V

/-- Every characteristic-zero Henselian valuation domain satisfies the Greenberg approximation
property. -/
theorem hasGreenbergApproximation_of_charZero
    (V : Type u) [CommRing V] [IsDomain V] [ValuationRing V] [HenselianLocalRing V]
    [CharZero V] :
    HasGreenbergApproximation V := by
  have : CharZero (FractionRing V) :=
    charZero_of_injective_algebraMap (IsFractionRing.injective V (FractionRing V))
  exact hasGreenbergApproximation_of_perfectField V

/-- Finitely presented algebra morphism lifting via Moret-Bailly's Greenberg approximation theorem:
for every finitely presented `V`-algebra `B` over a Henselian valuation domain `V` with
transcendentally separable completed fraction field, there exist `N > 0` and `b ≠ 0` in `V`
uniformly in `a` such that for every nonzero non-unit `a ∈ V`, one has `a ^ N * b ≠ 0` and every
`V`-algebra homomorphism `B →ₐ[V] V ⧸ (a^N * b)` lifts modulo `(a)` to `B →ₐ[V] V`. -/
theorem exists_algHom_of_finitePresentation_of_isTranscendentalSeparable_completion
    {V : Type u} [CommRing V] [IsDomain V] [ValuationRing V] [HenselianLocalRing V]
    [Algebra.IsTranscendentalSeparable (FractionRing V)
      (ValuationRing.valuation V (FractionRing V)).Completion]
    (B : Type w) [CommRing B] [Algebra V B] [Algebra.FinitePresentation V B] :
    ∃ (N : ℕ) (hN : 0 < N) (b : V), b ≠ 0 ∧
      ∀ (a : V), a ≠ 0 → ¬ IsUnit a →
        a ^ N * b ≠ 0 ∧
        ∀ w₀ : B →ₐ[V] V ⧸ Ideal.span {a ^ N * b},
          ∃ w : B →ₐ[V] V, ∀ x : B,
            Ideal.Quotient.mk (Ideal.span {a}) (w x) =
              Ideal.Quotient.factor
                (Ideal.span_singleton_le_span_singleton.mpr ((dvd_pow_self a hN.ne').mul_right b))
                (w₀ x) :=
  (hasGreenbergApproximation_of_isTranscendentalSeparable_completion V)
    |>.exists_algHom_of_finitePresentation B

end ValuationRing

end PaperLib
