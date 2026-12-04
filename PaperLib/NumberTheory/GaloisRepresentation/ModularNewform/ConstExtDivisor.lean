/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers contributors
-/
module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.FormalLaurentField

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Constant-Extension Divisor Pushforward for Algebraic Function Fields

This module develops the pushforward of Weil divisors along arbitrary (possibly transcendental)
constant-field extensions of an algebraic function field over an algebraically closed base field,
under standard Lean axioms:

1. **Rigidity and order compatibility of constant places** (`constExtValSubringStd`,
   `constExtValSubringStd_eq_integers_constExtPlace`, `ord_constExtPlace_right`,
   `eq_constExtPlace_of_ord_right_ne_zero`): for an algebraically closed base field `k`, a function
   field `F / k`, and any constant extension `K / k` with `IsDomain (K ⊗[k] F)`, every place `Q`
   of `FractionRing (K ⊗[k] F)` on which some `1 ⊗ u` (`u ∈ F`) has nonzero order is uniquely of
   the form `constExtPlace hF K P₀ hP₀`, with `Q.ord (1 ⊗ f) = P₀.ord f`.
2. **Divisor pushforward** (`constExtDivisorMap`, `constExtDivisorMap_ofPoint`,
   `constExtDivisorMap_nonneg`, `constExtDivisorMap_principal`): pushes divisors forward along
   `constExtPlace`, preserving effectiveness and principal divisors.
3. **Characteristic-`ℓ` base-change compatibility** (`tensorBaseChangeFracEquiv`,
   `constExtDivisorMapMod`, `constExtDivisorMapMod_nonneg`, `constExtDivisorMapMod_principal`):
   transports divisors along any extension `κ →+* K_mod` of algebraically closed `ZMod ℓ`-fields
   between `FractionRing (κ ⊗[ZMod ℓ] F_mod)` and `FractionRing (K_mod ⊗[ZMod ℓ] F_mod)`.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM **254**, Springer (2009),
  Ch. 3.
-/

public section

open AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry
open PaperLib.GaloisRepresentation.ModularNewform.CastelnuovoCorrespondence
open PaperLib.GaloisRepresentation.ModularNewform.ColemanEdixhovenSemisimplicity
open PaperLib.GaloisRepresentation.ModularNewform.FormalTubeLifting
open scoped BigOperators IntermediateField LaurentSeries TensorProduct WithZero

namespace PaperLib.GaloisRepresentation.ModularNewform.TateTubeSpecialization

universe u v

/-! ### 1. Constant-Extension Divisor Pushforward -/

section ConstExtDivisorMap

private theorem valuation_add_eq_right_of_lt {R Γ₀ : Type*} [Ring R]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation R Γ₀) {x y : R} (h : v x < v y) :
    v (x + y) = v y := by
  refine le_antisymm ((v.map_add x y).trans (max_le h.le le_rfl)) ?_
  by_contra hlt; push Not at hlt
  have hle : v (x + y - x) ≤ max (v (x + y)) (v x) := v.map_sub (x + y) x
  rw [add_sub_cancel_left] at hle
  exact not_lt_of_ge hle (max_lt hlt h)

private theorem laurentSeries_orderTop_add_inv' {K : Type*} [Field K] {x : LaurentSeries K}
    (hx : x ≠ 0) : ∃ m : ℤ, x.orderTop = m ∧ x⁻¹.orderTop = (-m : ℤ) := by
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp (HahnSeries.orderTop_ne_top.mpr hx)
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp (HahnSeries.orderTop_ne_top.mpr (inv_ne_zero hx))
  have hsum : (m : WithTop ℤ) + (n : WithTop ℤ) = (0 : WithTop ℤ) := by
    rw [hm, hn, ← HahnSeries.orderTop_mul, mul_inv_cancel₀ hx, HahnSeries.orderTop_one]
  have hmn : m + n = 0 := WithTop.coe_injective (by simpa [WithTop.coe_add] using hsum)
  exact ⟨m, hm.symm, by rw [← hn]; congr 1; omega⟩

/-- Exposed valuation subring `{z | 0 ≤ (constExtFracToLaurent P₀ hP₀ ht₀ z).orderTop}` of
`FractionRing (K ⊗[k] F)` attached to a degree-one place `P₀ : Place k F` and uniformizer `t₀`. -/
@[expose]
noncomputable def constExtValSubringStd {k F K : Type*} [Field k] [Field F] [Algebra k F]
    [Field K] [Algebra k K] [IsDomain (K ⊗[k] F)]
    (P₀ : Place k F) (hP₀ : P₀.degree = 1) {t₀ : F} (ht₀ : P₀.ord t₀ = 1) :
    ValuationSubring (FractionRing (K ⊗[k] F)) where
  carrier := {z | 0 ≤ (constExtFracToLaurent (K := K) P₀ hP₀ ht₀ z).orderTop}
  mul_mem' {a b} ha hb := by
    change 0 ≤ (constExtFracToLaurent (K := K) P₀ hP₀ ht₀ (a * b)).orderTop
    rw [map_mul, HahnSeries.orderTop_mul]
    exact add_nonneg ha hb
  one_mem' := by
    change 0 ≤ (constExtFracToLaurent (K := K) P₀ hP₀ ht₀ 1).orderTop
    rw [map_one, HahnSeries.orderTop_one]
  add_mem' {a b} ha hb := by
    change 0 ≤ (constExtFracToLaurent (K := K) P₀ hP₀ ht₀ (a + b)).orderTop
    rw [map_add]
    exact (le_min ha hb).trans HahnSeries.min_orderTop_le_orderTop_add
  zero_mem' := by
    change 0 ≤ (constExtFracToLaurent (K := K) P₀ hP₀ ht₀ 0).orderTop
    rw [map_zero, HahnSeries.orderTop_zero]
    exact le_top
  neg_mem' {a} ha := by
    change 0 ≤ (constExtFracToLaurent (K := K) P₀ hP₀ ht₀ (-a)).orderTop
    rw [map_neg, HahnSeries.orderTop_neg]
    exact ha
  mem_or_inv_mem' a := by
    change 0 ≤ (constExtFracToLaurent (K := K) P₀ hP₀ ht₀ a).orderTop ∨
      0 ≤ (constExtFracToLaurent (K := K) P₀ hP₀ ht₀ a⁻¹).orderTop
    by_cases ha0 : a = 0
    · left; rw [ha0, map_zero, HahnSeries.orderTop_zero]; exact le_top
    · have hne : constExtFracToLaurent (K := K) P₀ hP₀ ht₀ a ≠ 0 := (_root_.map_ne_zero _).mpr ha0
      obtain ⟨m, hm, hinv⟩ := laurentSeries_orderTop_add_inv' hne
      rw [map_inv₀, hm, hinv]
      rcases le_total (0 : ℤ) m with h | h
      · left; exact WithTop.coe_le_coe.mpr h
      · right; exact WithTop.coe_le_coe.mpr (by omega)

theorem constExtValSubringStd_ne_top {k F K : Type*} [Field k] [Field F] [Algebra k F]
    [Field K] [Algebra k K] [IsDomain (K ⊗[k] F)]
    (P₀ : Place k F) (hP₀ : P₀.degree = 1) {t₀ : F} (ht₀ : P₀.ord t₀ = 1) :
    constExtValSubringStd (K := K) P₀ hP₀ ht₀ ≠ ⊤ := by
  intro htop
  let z : FractionRing (K ⊗[k] F) :=
    algebraMap (K ⊗[k] F) (FractionRing (K ⊗[k] F)) ((1 : K) ⊗ₜ[k] t₀⁻¹)
  have hz : z ∈ constExtValSubringStd (K := K) P₀ hP₀ ht₀ := by rw [htop]; trivial
  change 0 ≤ (constExtFracToLaurent (K := K) P₀ hP₀ ht₀ z).orderTop at hz
  have hmap : constExtFracToLaurent (K := K) P₀ hP₀ ht₀ z =
      HahnSeries.single (-1 : ℤ) (1 : K) := by
    dsimp only [z]
    rw [constExtFracToLaurent_algebraMap, constExtTensorToLaurent_tmul, map_one, one_mul,
      map_inv₀, P₀.laurentSeriesExpansion_uniformizer hP₀ ht₀, map_inv₀]
    have h1 : laurentSeriesMapRingHom (algebraMap k K) (HahnSeries.single (1 : ℤ) (1 : k)) =
        HahnSeries.single (1 : ℤ) (1 : K) := by
      ext n; by_cases hn : n = 1 <;> simp [hn]
    rw [h1]
    apply inv_eq_of_mul_eq_one_right
    rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one]; rfl
  rw [hmap, HahnSeries.orderTop_single (one_ne_zero : (1 : K) ≠ 0)] at hz
  have : (0 : ℤ) ≤ -1 := WithTop.coe_le_coe.mp hz
  omega

/-- If a place `Q` of `FractionRing (K ⊗[k] F)` restricts on `1 ⊗ F` to a degree-one place `P₀` of
`F / k`, then `constExtValSubringStd P₀ hP₀ ht₀ = Q.integers`. -/
theorem eq_constExtValSubringStd_of_mem_integers_right_iff {k : Type u} {F : Type v} [Field k]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) (K : Type v) [Field K] [Algebra k K]
    [IsDomain (K ⊗[k] F)] {P₀ : Place k F} (hP₀ : P₀.degree = 1)
    {Q : Place K (FractionRing (K ⊗[k] F))}
    (hQ_iff : ∀ f : F,
      algebraMap (K ⊗[k] F) (FractionRing (K ⊗[k] F)) ((1 : K) ⊗ₜ[k] f) ∈ Q.integers ↔
        f ∈ P₀.integers) :
    ∀ {t₀ : F} (ht₀ : P₀.ord t₀ = 1),
      constExtValSubringStd (K := K) P₀ hP₀ ht₀ = Q.integers := by
  classical
  intro t₀ ht₀
  let E := FractionRing (K ⊗[k] F)
  let ιR : F →+* E :=
    (algebraMap (K ⊗[k] F) E).comp (Algebra.TensorProduct.includeRight : F →ₐ[k] K ⊗[k] F)
  have ht₀_ne : t₀ ≠ 0 := fun h ↦ by rw [h, Place.ord_zero] at ht₀; exact zero_ne_one ht₀
  have ht₀_mem : ιR t₀ ∈ Q.integers :=
    (hQ_iff t₀).mpr (P₀.mem_integers_iff_ord_nonneg.mpr (by omega))
  have ht₀_val_lt : Q.valuation (ιR t₀) < 1 := by
    refine lt_of_le_of_ne ((Place.mem_integers_iff Q).mp ht₀_mem) fun h1 ↦ ?_
    have hinv : t₀⁻¹ ∈ P₀.integers :=
      (hQ_iff t₀⁻¹).mp (by
        change ιR t₀⁻¹ ∈ Q.integers
        rw [map_inv₀, Place.mem_integers_iff, map_inv₀, h1, inv_one])
    have := P₀.mem_integers_iff_ord_nonneg.mp hinv
    rw [P₀.ord_inv, ht₀] at this
    omega
  have ht₀_ord_pos : 0 < Q.ord (ιR t₀) :=
    (Q.valuation_lt_one_iff_ord_pos ((_root_.map_ne_zero _).mpr ht₀_ne)).mp ht₀_val_lt
  let b := Module.Basis.ofVectorSpace k K
  let coordF : Module.Basis.ofVectorSpaceIndex k K → (K ⊗[k] F →ₗ[k] F) := fun i ↦
    (TensorProduct.lid k F).toLinearMap.comp ((b.coord i).rTensor F)
  have hreconstruct : ∀ w : K ⊗[k] F,
      ∃ s : Finset (Module.Basis.ofVectorSpaceIndex k K),
        w = ∑ i ∈ s, b i ⊗ₜ[k] coordF i w := fun w ↦ by
    induction w using TensorProduct.inductionOn with
    | tmul c f =>
      refine ⟨(b.repr c).support, ?_⟩
      have hc : c = ∑ i ∈ (b.repr c).support, (b.coord i c) • b i := by
        simpa [Finsupp.linearCombination_apply, Finsupp.sum, Module.Basis.coord_apply] using
          (b.linearCombination_repr c).symm
      conv_lhs => rw [hc, TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hcf : coordF i (c ⊗ₜ[k] f) = (b.coord i c) • f := by simp [coordF]
      rw [hcf, TensorProduct.smul_tmul]
    | add x y hx hy =>
      obtain ⟨sx, hxeq⟩ := hx
      obtain ⟨sy, hyeq⟩ := hy
      refine ⟨sx ∪ sy, ?_⟩
      have hsub : ∀ (s₁ s₂ : Finset (Module.Basis.ofVectorSpaceIndex k K)) (z : K ⊗[k] F),
          s₁ ⊆ s₂ → z = ∑ i ∈ s₁, b i ⊗ₜ[k] coordF i z →
          z = ∑ i ∈ s₂, b i ⊗ₜ[k] coordF i z := fun s₁ s₂ z h12 hz ↦ by
        have hzero : ∀ j ∉ s₁, coordF j z = 0 := fun j hj ↦ by
          rw [hz, map_sum]
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hne : j ≠ i := fun h ↦ hj (h ▸ hi)
          change (b.coord j (b i)) • coordF i z = 0
          rw [Module.Basis.coord_apply, b.repr_self, Finsupp.single_eq_of_ne hne, zero_smul]
        conv_lhs => rw [hz]
        exact Finset.sum_subset h12 fun j _ hj ↦ by rw [hzero j hj, TensorProduct.tmul_zero]
      have hx' := hsub sx (sx ∪ sy) x Finset.subset_union_left hxeq
      have hy' := hsub sy (sx ∪ sy) y Finset.subset_union_right hyeq
      calc x + y
          = (∑ i ∈ sx ∪ sy, b i ⊗ₜ[k] coordF i x) + (∑ i ∈ sx ∪ sy, b i ⊗ₜ[k] coordF i y) :=
            congrArg₂ (· + ·) hx' hy'
        _ = ∑ i ∈ sx ∪ sy, (b i ⊗ₜ[k] coordF i x + b i ⊗ₜ[k] coordF i y) :=
            Finset.sum_add_distrib.symm
        _ = ∑ i ∈ sx ∪ sy, b i ⊗ₜ[k] coordF i (x + y) :=
            Finset.sum_congr rfl fun i _ ↦ by rw [map_add, TensorProduct.tmul_add]
  have htensor_ord : ∀ w : K ⊗[k] F, w ≠ 0 →
      ∃ m : ℤ, (constExtTensorToLaurent (K := K) P₀ hP₀ ht₀ w).orderTop = (m : WithTop ℤ) ∧
        Q.ord (algebraMap (K ⊗[k] F) E w) = m * Q.ord (ιR t₀) := fun w hw0 ↦ by
    obtain ⟨s, hs⟩ := hreconstruct w
    let s' := s.filter fun i ↦ coordF i w ≠ 0
    have hs'_ne : s'.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hw0
      rw [hs]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have h0 : coordF i w = 0 := by
        by_contra hne
        have : i ∈ s' := Finset.mem_filter.mpr ⟨hi, hne⟩
        rw [hempty] at this; simp at this
      rw [h0, TensorProduct.tmul_zero]
    have hw_eq : w = ∑ i ∈ s', b i ⊗ₜ[k] coordF i w := by
      rw [Finset.sum_filter]
      conv_lhs => rw [hs]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with h
      · rfl
      · push Not at h; rw [h, TensorProduct.tmul_zero]
    obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_min_image s' (fun i ↦ P₀.ord (coordF i w)) hs'_ne
    set m : ℤ := P₀.ord (coordF i₀ w)
    refine ⟨m, ?_, ?_⟩
    · have hcoeff : ∀ (i : Module.Basis.ofVectorSpaceIndex k K) (n : ℤ),
          b.coord i ((constExtTensorToLaurent (K := K) P₀ hP₀ ht₀ w).coeff n) =
            (P₀.laurentSeriesExpansion hP₀ ht₀ (coordF i w)).coeff n := fun i n ↦ by
        conv_lhs => rw [hw_eq, map_sum, HahnSeries.coeff_sum, map_sum]
        conv_rhs => rw [hw_eq, map_sum, map_sum, HahnSeries.coeff_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [constExtTensorToLaurent_tmul, TauCeti.LaurentSeries.coeff_algebraMap_mul,
          coeff_laurentSeriesMapRingHom, mul_comm (b j), ← Algebra.smul_def, map_smul, smul_eq_mul]
        have hcf : coordF i (b j ⊗ₜ[k] coordF j w) = (b.coord i (b j)) • coordF j w := by
          simp [coordF]
        rw [hcf, Algebra.smul_def, map_mul, AlgHom.commutes,
          TauCeti.LaurentSeries.coeff_algebraMap_mul, mul_comm]
      have hge : (m : WithTop ℤ) ≤ (constExtTensorToLaurent (K := K) P₀ hP₀ ht₀ w).orderTop := by
        refine HahnSeries.le_orderTop_iff_forall.mpr fun n hn ↦ ?_
        have hnm : n < m := WithTop.coe_lt_coe.mp hn
        apply b.repr.injective
        rw [map_zero]
        ext i
        change b.coord i ((constExtTensorToLaurent (K := K) P₀ hP₀ ht₀ w).coeff n) = 0
        rw [hcoeff i n]
        by_cases hi : i ∈ s'
        · have hle : m ≤ P₀.ord (coordF i w) := hmin i hi
          rw [← P₀.laurentCoeff_apply hP₀ ht₀ n]
          exact P₀.laurentCoeff_eq_zero_of_lt_ord hP₀ ht₀ (by omega)
        · have h0 : coordF i w = 0 := by
            by_contra hne
            have hi_s : i ∈ s := by
              by_contra hns
              apply hne
              rw [hs, map_sum]
              refine Finset.sum_eq_zero fun j hj ↦ ?_
              have hne' : i ≠ j := fun h ↦ hns (h ▸ hj)
              change (b.coord i (b j)) • coordF j w = 0
              rw [Module.Basis.coord_apply, b.repr_self, Finsupp.single_eq_of_ne hne', zero_smul]
            exact hi (Finset.mem_filter.mpr ⟨hi_s, hne⟩)
          rw [h0, map_zero, HahnSeries.coeff_zero]
      have hne_m : (constExtTensorToLaurent (K := K) P₀ hP₀ ht₀ w).coeff m ≠ 0 := by
        intro h0
        have hc := hcoeff i₀ m
        rw [h0, map_zero] at hc
        have hi₀_ne : coordF i₀ w ≠ 0 := (Finset.mem_filter.mp hi₀).2
        have hnz := P₀.laurentCoeff_ord_ne_zero hP₀ ht₀ hi₀_ne
        rw [P₀.laurentCoeff_apply hP₀ ht₀ m] at hnz
        exact hnz hc.symm
      exact le_antisymm (HahnSeries.orderTop_le_of_coeff_ne_zero hne_m) hge
    · let g : Module.Basis.ofVectorSpaceIndex k K → F := fun i ↦ t₀ ^ (-m) * coordF i w
      have hg_int : ∀ i ∈ s', g i ∈ P₀.integers := fun i hi ↦ by
        have hne : coordF i w ≠ 0 := (Finset.mem_filter.mp hi).2
        rw [P₀.mem_integers_iff_ord_nonneg, P₀.ord_mul (zpow_ne_zero (-m) ht₀_ne) hne,
          P₀.ord_zpow, ht₀, mul_one]
        have := hmin i hi
        omega
      let a : Module.Basis.ofVectorSpaceIndex k K → k := fun i ↦
        (P₀.laurentSeriesExpansion hP₀ ht₀ (g i)).coeff 0
      have ha_sub : ∀ i ∈ s', P₀.valuation (g i - algebraMap k F (a i)) < 1 := fun i hi ↦ by
        obtain ⟨c, hc⟩ :=
          (P₀.degree_eq_one_iff_forall_exists_valuation_sub_lt_one.mp hP₀) (g i) (hg_int i hi)
        have hca : a i = c := by
          dsimp only [a]
          have hsub0 : (P₀.laurentSeriesExpansion hP₀ ht₀
              (g i - algebraMap k F c)).coeff 0 = 0 := by
            by_cases h0 : g i - algebraMap k F c = 0
            · rw [h0, map_zero, HahnSeries.coeff_zero]
            · have hpos : 0 < P₀.ord (g i - algebraMap k F c) :=
                (P₀.valuation_lt_one_iff_ord_pos h0).mp hc
              rw [← P₀.laurentCoeff_apply hP₀ ht₀ 0]
              exact P₀.laurentCoeff_eq_zero_of_lt_ord hP₀ ht₀ hpos
          rw [map_sub, AlgHom.commutes, HahnSeries.coeff_sub, sub_eq_zero] at hsub0
          have hc0 : (algebraMap k (LaurentSeries k) c).coeff 0 = c := by
            rw [← mul_one (algebraMap k (LaurentSeries k) c),
              TauCeti.LaurentSeries.coeff_algebraMap_mul, HahnSeries.coeff_one]; simp
          rwa [hc0] at hsub0
        rwa [hca]
      have ha_i₀_ne : a i₀ ≠ 0 := by
        intro h0
        have hval := ha_sub i₀ hi₀
        rw [h0, map_zero, sub_zero] at hval
        have hgi₀_ne : g i₀ ≠ 0 :=
          mul_ne_zero (zpow_ne_zero (-m) ht₀_ne) (Finset.mem_filter.mp hi₀).2
        have hpos := (P₀.valuation_lt_one_iff_ord_pos hgi₀_ne).mp hval
        rw [P₀.ord_mul (zpow_ne_zero (-m) ht₀_ne) (Finset.mem_filter.mp hi₀).2,
          P₀.ord_zpow, ht₀, mul_one] at hpos
        omega
      let c_sum : K := ∑ i ∈ s', a i • b i
      have hc_ne : c_sum ≠ 0 := by
        intro h0
        have hcoord := congrArg (b.coord i₀) h0
        rw [map_zero, map_sum] at hcoord
        have hsingle : ∑ i ∈ s', b.coord i₀ (a i • b i) = a i₀ := by
          rw [Finset.sum_eq_single i₀]
          · rw [map_smul, Module.Basis.coord_apply, b.repr_self, Finsupp.single_eq_same,
              smul_eq_mul, mul_one]
          · intro j _ hji
            rw [map_smul, Module.Basis.coord_apply, b.repr_self,
              Finsupp.single_eq_of_ne (Ne.symm hji), smul_zero]
          · intro h; exact absurd hi₀ h
        rw [hsingle] at hcoord
        exact ha_i₀_ne hcoord
      let w' : E := ιR (t₀ ^ (-m)) * algebraMap (K ⊗[k] F) E w
      have hw'_eq : w' = ∑ i ∈ s', algebraMap K E (b i) * ιR (g i) := by
        dsimp only [w']
        rw [hw_eq, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have htmul : algebraMap (K ⊗[k] F) E (b i ⊗ₜ[k] coordF i w) =
            algebraMap K E (b i) * ιR (coordF i w) := by
          have hprod : (b i ⊗ₜ[k] coordF i w : K ⊗[k] F) =
              (b i ⊗ₜ[k] (1 : F)) * ((1 : K) ⊗ₜ[k] coordF i w) := by
            rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
          rw [hprod, map_mul]
          rfl
        rw [htmul, ← mul_assoc, mul_comm (ιR (t₀ ^ (-m))), mul_assoc, ← map_mul]
      have hdiff_lt : Q.valuation (w' - algebraMap K E c_sum) < 1 := by
        have hsub : w' - algebraMap K E c_sum =
            ∑ i ∈ s', algebraMap K E (b i) * ιR (g i - algebraMap k F (a i)) := by
          rw [hw'_eq, map_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_sub, mul_sub]
          congr 1
          have hιa : ιR (algebraMap k F (a i)) = algebraMap K E (algebraMap k K (a i)) := by
            dsimp only [ιR, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
              Algebra.TensorProduct.includeRight_apply]
            rw [← mul_one (algebraMap k F (a i)), ← Algebra.smul_def, ← TensorProduct.smul_tmul,
              Algebra.smul_def, mul_one, IsScalarTower.algebraMap_apply K (K ⊗[k] F) E,
              Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
          rw [hιa, ← map_mul, Algebra.smul_def, mul_comm]
        rw [hsub]
        have hterm : ∀ i ∈ s', Q.valuation
            (algebraMap K E (b i) * ιR (g i - algebraMap k F (a i))) < 1 := fun i hi ↦ by
          rw [map_mul]
          have hbi_le : Q.valuation (algebraMap K E (b i)) ≤ 1 :=
            (Place.mem_integers_iff Q).mp (Q.algebraMap_mem_integers _)
          have hgi_lt : Q.valuation (ιR (g i - algebraMap k F (a i))) < 1 := by
            by_cases h0 : g i - algebraMap k F (a i) = 0
            · rw [h0, map_zero, map_zero]; exact zero_lt_one
            · have hpos := (P₀.valuation_lt_one_iff_ord_pos h0).mp (ha_sub i hi)
              have hdiv_mem : t₀⁻¹ * (g i - algebraMap k F (a i)) ∈ P₀.integers := by
                rw [P₀.mem_integers_iff_ord_nonneg, P₀.ord_mul (inv_ne_zero ht₀_ne) h0,
                  P₀.ord_inv, ht₀]
                omega
              have hdiv_Q : ιR (t₀⁻¹ * (g i - algebraMap k F (a i))) ∈ Q.integers :=
                (hQ_iff _).mpr hdiv_mem
              have hfac : ιR (g i - algebraMap k F (a i)) =
                  ιR t₀ * ιR (t₀⁻¹ * (g i - algebraMap k F (a i))) := by
                rw [← map_mul, ← mul_assoc, mul_inv_cancel₀ ht₀_ne, one_mul]
              rw [hfac, map_mul]
              have hle : Q.valuation (ιR (t₀⁻¹ * (g i - algebraMap k F (a i)))) ≤ 1 :=
                (Place.mem_integers_iff Q).mp hdiv_Q
              exact (mul_le_mul_of_nonneg_left hle zero_le).trans_lt (by simpa using ht₀_val_lt)
          exact (mul_le_mul_of_nonneg_right hbi_le zero_le).trans_lt (by simpa using hgi_lt)
        clear ha_sub
        revert hterm
        induction s' using Finset.induction_on with
        | empty => intro _; simp
        | insert i t hi ih =>
          intro hterm
          rw [Finset.sum_insert hi]
          exact (Q.valuation.map_add _ _).trans_lt
            (max_lt (hterm i (Finset.mem_insert_self i t))
              (ih fun j hj ↦ hterm j (Finset.mem_insert_of_mem hj)))
      have hc_val : Q.valuation (algebraMap K E c_sum) = 1 := Q.isTrivialOn.eq_one c_sum hc_ne
      have hw'_val : Q.valuation w' = 1 := by
        have h1 : w' = (w' - algebraMap K E c_sum) + algebraMap K E c_sum := by ring
        rw [h1, valuation_add_eq_right_of_lt Q.valuation (by rw [hc_val]; exact hdiff_lt), hc_val]
      have hw'_ord : Q.ord w' = 0 := by
        have h1 : 0 ≤ Q.ord w' := Q.mem_integers_iff_ord_nonneg.mp
          ((Place.mem_integers_iff Q).mpr hw'_val.le)
        have h2 : 0 ≤ Q.ord w'⁻¹ := Q.mem_integers_iff_ord_nonneg.mp
          ((Place.mem_integers_iff Q).mpr (by rw [map_inv₀, hw'_val, inv_one]))
        rw [Q.ord_inv] at h2
        omega
      dsimp only [w'] at hw'_ord
      have hNEw : algebraMap (K ⊗[k] F) E w ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective _ E)).mpr hw0
      rw [Q.ord_mul ((_root_.map_ne_zero _).mpr (zpow_ne_zero (-m) ht₀_ne)) hNEw,
        map_zpow₀, Q.ord_zpow] at hw'_ord
      linarith
  have hle : constExtValSubringStd (K := K) P₀ hP₀ ht₀ ≤ Q.integers := by
    intro z hz
    change 0 ≤ (constExtFracToLaurent (K := K) P₀ hP₀ ht₀ z).orderTop at hz
    obtain ⟨⟨num, den⟩, hnd⟩ := IsLocalization.surj (nonZeroDivisors (K ⊗[k] F)) z
    have hden0 : den.1 ≠ 0 := nonZeroDivisors.ne_zero den.2
    by_cases hnum0 : num = 0
    · have hz0 : z = 0 := by
        rw [hnum0, map_zero] at hnd
        exact (mul_eq_zero.mp hnd).resolve_right
          ((map_ne_zero_iff _ (IsFractionRing.injective _ E)).mpr hden0)
      rw [hz0]; exact zero_mem _
    · obtain ⟨mn, hmn_top, hmn_ord⟩ := htensor_ord num hnum0
      obtain ⟨md, hmd_top, hmd_ord⟩ := htensor_ord den.1 hden0
      have hz_eq : z = algebraMap (K ⊗[k] F) E num / algebraMap (K ⊗[k] F) E den.1 :=
        eq_div_of_mul_eq ((map_ne_zero_iff _ (IsFractionRing.injective _ E)).mpr hden0) hnd
      have hphi_eq : constExtFracToLaurent (K := K) P₀ hP₀ ht₀ z *
          constExtTensorToLaurent (K := K) P₀ hP₀ ht₀ den.1 =
          constExtTensorToLaurent (K := K) P₀ hP₀ ht₀ num := by
        have h := congrArg (constExtFracToLaurent (K := K) P₀ hP₀ ht₀) hnd
        rwa [map_mul, constExtFracToLaurent_algebraMap, constExtFracToLaurent_algebraMap] at h
      have hmn_ge : md ≤ mn := by
        have htop := congrArg HahnSeries.orderTop hphi_eq
        rw [HahnSeries.orderTop_mul, hmd_top, hmn_top] at htop
        have hle' : (0 : WithTop ℤ) + (md : WithTop ℤ) ≤ (mn : WithTop ℤ) := by
          rw [← htop]; exact add_le_add hz le_rfl
        rw [zero_add] at hle'
        exact WithTop.coe_le_coe.mp hle'
      rw [Q.mem_integers_iff_ord_nonneg, hz_eq,
        Q.ord_div ((map_ne_zero_iff _ (IsFractionRing.injective _ E)).mpr hnum0)
          ((map_ne_zero_iff _ (IsFractionRing.injective _ E)).mpr hden0),
        hmn_ord, hmd_ord]
      nlinarith
  let hFK := isFunctionField_fractionRing_tensorProduct hF K
  let P_val : Place K E := Place.ofValuationSubring
    (A := constExtValSubringStd (K := K) P₀ hP₀ ht₀) hFK (fun c ↦ by
      change 0 ≤ (constExtFracToLaurent (K := K) P₀ hP₀ ht₀ (algebraMap K E c)).orderTop
      rw [constExtFracToLaurent_algebraMap_left]
      exact HahnSeries.le_orderTop_iff_forall.mpr fun n hn ↦ by
        have hn' : n < 0 := WithTop.coe_lt_coe.mp hn
        have hc := TauCeti.LaurentSeries.coeff_algebraMap_mul c (1 : LaurentSeries K) n
        rw [mul_one, HahnSeries.coeff_one] at hc
        rw [hc]; simp [hn'.ne])
    (constExtValSubringStd_ne_top (K := K) P₀ hP₀ ht₀)
  have hPeq : P_val = Q := Place.eq_of_integers_le (by
    dsimp only [P_val]; rw [Place.integers_ofValuationSubring]; exact hle)
  rw [← hPeq]
  dsimp only [P_val]
  rw [Place.integers_ofValuationSubring]

/-- The valuation ring of `constExtPlace hF K P₀ hP₀` equals `constExtValSubringStd P₀ hP₀ ht₀`
for every uniformizer `t₀` of `P₀`. -/
theorem constExtValSubringStd_eq_integers_constExtPlace {k : Type u} {F : Type v} [Field k]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) (K : Type v) [Field K] [Algebra k K]
    [IsDomain (K ⊗[k] F)] (P₀ : Place k F) (hP₀ : P₀.degree = 1) {t₀ : F} (ht₀ : P₀.ord t₀ = 1) :
    constExtValSubringStd (K := K) P₀ hP₀ ht₀ = (constExtPlace hF K P₀ hP₀).integers :=
  eq_constExtValSubringStd_of_mem_integers_right_iff hF K hP₀
    (mem_integers_constExtPlace_right hF K P₀ hP₀) ht₀

/-- The order of `1 ⊗ f` at `constExtPlace hF K P₀ hP₀` equals `P₀.ord f`. -/
theorem ord_constExtPlace_right {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (K : Type v) [Field K] [Algebra k K] [IsDomain (K ⊗[k] F)]
    (P₀ : Place k F) (hP₀ : P₀.degree = 1) (f : F) :
    (constExtPlace hF K P₀ hP₀).ord
      (algebraMap (K ⊗[k] F) (FractionRing (K ⊗[k] F)) ((1 : K) ⊗ₜ[k] f)) = P₀.ord f := by
  by_cases hf0 : f = 0
  · subst hf0; simp
  obtain ⟨t₀, ht₀⟩ := P₀.ord_surjective 1
  let Q := constExtPlace hF K P₀ hP₀
  let φ := constExtFracToLaurent (K := K) P₀ hP₀ ht₀
  have hQ_int : Q.integers = constExtValSubringStd (K := K) P₀ hP₀ ht₀ :=
    (constExtValSubringStd_eq_integers_constExtPlace hF K P₀ hP₀ ht₀).symm
  let tK : FractionRing (K ⊗[k] F) := algebraMap (K ⊗[k] F) _ ((1 : K) ⊗ₜ[k] t₀)
  have htK0 : tK ≠ 0 := by
    intro h0
    have h1 := congrArg φ h0
    rw [map_zero, constExtFracToLaurent_algebraMap, constExtTensorToLaurent_tmul, map_one,
      one_mul, P₀.laurentSeriesExpansion_uniformizer hP₀ ht₀] at h1
    have hc := congrArg (fun g : LaurentSeries K ↦ g.coeff 1) h1
    simp at hc
  have hφ_tK : φ tK = HahnSeries.single (1 : ℤ) (1 : K) := by
    dsimp only [tK, φ]
    rw [constExtFracToLaurent_algebraMap, constExtTensorToLaurent_tmul, map_one, one_mul,
      P₀.laurentSeriesExpansion_uniformizer hP₀ ht₀]
    ext n; by_cases hn : n = 1 <;> simp [hn]
  have hφ_tK_zpow : ∀ n : ℤ, (φ (tK ^ n)).orderTop = (n : WithTop ℤ) := fun n ↦ by
    rw [map_zpow₀, hφ_tK]
    have hsing : (HahnSeries.single (1 : ℤ) (1 : K) : LaurentSeries K) ^ n =
        HahnSeries.single n (1 : K) := by
      have hnat : ∀ m : ℕ, (HahnSeries.single (1 : ℤ) (1 : K) : LaurentSeries K) ^ m =
          HahnSeries.single (m : ℤ) (1 : K) := fun m ↦ by
        induction m with
        | zero => simp [HahnSeries.single_zero_one]
        | succ m ih => rw [pow_succ, ih, HahnSeries.single_mul_single, mul_one]; congr 1
      cases n with
      | ofNat m => exact hnat m
      | negSucc m =>
        rw [zpow_negSucc, hnat (m + 1)]
        apply inv_eq_of_mul_eq_one_right
        rw [HahnSeries.single_mul_single, mul_one]
        have hsum : ((m + 1 : ℕ) : ℤ) + Int.negSucc m = 0 := by omega
        rw [hsum]; rfl
    rw [hsing, HahnSeries.orderTop_single (one_ne_zero : (1 : K) ≠ 0)]
  have hord_tK : Q.ord tK = 1 := by
    have htK_mem : tK ∈ Q.integers := by
      rw [hQ_int]; change 0 ≤ (φ tK).orderTop
      rw [hφ_tK, HahnSeries.orderTop_single (one_ne_zero : (1 : K) ≠ 0)]
      exact WithTop.coe_le_coe.mpr zero_le_one
    have hpos : 0 < Q.ord tK := by
      refine lt_of_le_of_ne (Q.mem_integers_iff_ord_nonneg.mp htK_mem) fun h0 ↦ ?_
      have hinv : tK⁻¹ ∈ Q.integers :=
        Q.mem_integers_iff_ord_nonneg.mpr (by rw [Q.ord_inv, ← h0, neg_zero])
      rw [hQ_int] at hinv; change 0 ≤ (φ (tK⁻¹)).orderTop at hinv
      rw [← zpow_neg_one, hφ_tK_zpow (-1)] at hinv
      exact absurd (WithTop.coe_le_coe.mp hinv) (by omega)
    obtain ⟨u, hu⟩ := Q.ord_surjective 1
    have hu0 : u ≠ 0 := fun h ↦ by rw [h, Place.ord_zero] at hu; exact zero_ne_one hu
    have hu_mem : u ∈ Q.integers := Q.mem_integers_iff_ord_nonneg.mpr (by omega)
    have hφu_ne : φ u ≠ 0 := (_root_.map_ne_zero _).mpr hu0
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp (HahnSeries.orderTop_ne_top.mpr hφu_ne)
    have hr_pos : 0 < r := by
      have hr0 : 0 ≤ r := by
        rw [hQ_int] at hu_mem; change 0 ≤ (φ u).orderTop at hu_mem
        rw [← hr] at hu_mem; exact WithTop.coe_le_coe.mp hu_mem
      refine lt_of_le_of_ne hr0 fun h0 ↦ ?_
      have hinv : u⁻¹ ∈ Q.integers := by
        rw [hQ_int]; change 0 ≤ (φ u⁻¹).orderTop
        have hmul : (φ u).orderTop + (φ u⁻¹).orderTop = (0 : WithTop ℤ) := by
          rw [← HahnSeries.orderTop_mul, ← map_mul, mul_inv_cancel₀ hu0, map_one,
            HahnSeries.orderTop_one]
        rw [← hr, ← h0] at hmul
        change (0 : WithTop ℤ) + (φ u⁻¹).orderTop = 0 at hmul
        rw [zero_add] at hmul; rw [hmul]
      have := Q.mem_integers_iff_ord_nonneg.mp hinv
      rw [Q.ord_inv, hu] at this; omega
    have hrat : u * tK⁻¹ ∈ Q.integers := by
      rw [hQ_int]; change 0 ≤ (φ (u * tK⁻¹)).orderTop
      rw [map_mul, HahnSeries.orderTop_mul, ← hr, ← zpow_neg_one, hφ_tK_zpow (-1),
        ← WithTop.coe_add]
      exact WithTop.coe_le_coe.mpr (by omega)
    have hge := Q.mem_integers_iff_ord_nonneg.mp hrat
    rw [Q.ord_mul hu0 (inv_ne_zero htK0), Q.ord_inv, hu] at hge; omega
  let z : FractionRing (K ⊗[k] F) := algebraMap (K ⊗[k] F) _ ((1 : K) ⊗ₜ[k] f)
  have hz0 : z ≠ 0 := by
    intro h0
    have h1 := congrArg φ h0
    rw [map_zero, constExtFracToLaurent_algebraMap, constExtTensorToLaurent_tmul, map_one,
      one_mul] at h1
    apply hf0
    apply (P₀.laurentSeriesExpansion hP₀ ht₀).injective
    rw [map_zero]
    ext n
    have hc := congrArg (fun g : LaurentSeries K ↦ g.coeff n) h1
    rw [coeff_laurentSeriesMapRingHom, HahnSeries.coeff_zero] at hc
    exact (map_eq_zero_iff (algebraMap k K) (algebraMap k K).injective).mp hc
  have hordTop_f : (φ z).orderTop = (P₀.ord f : WithTop ℤ) := by
    dsimp only [z, φ]
    rw [constExtFracToLaurent_algebraMap, constExtTensorToLaurent_tmul, map_one, one_mul]
    refine le_antisymm ?_ ?_
    · refine HahnSeries.orderTop_le_of_coeff_ne_zero ?_
      rw [coeff_laurentSeriesMapRingHom, ← P₀.laurentCoeff_apply hP₀ ht₀]
      exact (map_ne_zero_iff _ (algebraMap k K).injective).mpr
        (P₀.laurentCoeff_ord_ne_zero hP₀ ht₀ hf0)
    · refine HahnSeries.le_orderTop_iff_forall.mpr fun n hn ↦ ?_
      rw [coeff_laurentSeriesMapRingHom, ← P₀.laurentCoeff_apply hP₀ ht₀,
        P₀.laurentCoeff_eq_zero_of_lt_ord hP₀ ht₀ (WithTop.coe_lt_coe.mp hn), map_zero]
  set m := P₀.ord f
  have hunit1 : z * tK ^ (-m) ∈ Q.integers := by
    rw [hQ_int]; change 0 ≤ (φ (z * tK ^ (-m))).orderTop
    rw [map_mul, HahnSeries.orderTop_mul, hordTop_f, hφ_tK_zpow (-m), ← WithTop.coe_add,
      add_neg_cancel]
    rfl
  have hunit2 : (z * tK ^ (-m))⁻¹ ∈ Q.integers := by
    rw [hQ_int]; change 0 ≤ (φ ((z * tK ^ (-m))⁻¹)).orderTop
    have hsum : (φ (z * tK ^ (-m))).orderTop + (φ ((z * tK ^ (-m))⁻¹)).orderTop =
        (0 : WithTop ℤ) := by
      rw [← HahnSeries.orderTop_mul, ← map_mul,
        mul_inv_cancel₀ (mul_ne_zero hz0 (zpow_ne_zero (-m) htK0)), map_one,
        HahnSeries.orderTop_one]
    have h0 : (φ (z * tK ^ (-m))).orderTop = (0 : WithTop ℤ) := by
      rw [map_mul, HahnSeries.orderTop_mul, hordTop_f, hφ_tK_zpow (-m), ← WithTop.coe_add,
        add_neg_cancel]
      rfl
    rw [h0, zero_add] at hsum; rw [hsum]
  have h1 := Q.mem_integers_iff_ord_nonneg.mp hunit1
  have h2 := Q.mem_integers_iff_ord_nonneg.mp hunit2
  rw [Q.ord_inv] at h2
  have h0 : Q.ord (z * tK ^ (-m)) = 0 := by omega
  rw [Q.ord_mul hz0 (zpow_ne_zero (-m) htK0), Q.ord_zpow, hord_tK, mul_one] at h0
  change Q.ord z = m
  omega

/-- If a place `Q` of `FractionRing (K ⊗[k] F)` over an algebraically closed base field `k` has
nontrivial restriction to `F`, then `Q = constExtPlace hF K P₀ hP₀` for that unique restricted
place `P₀` of `F / k`. -/
theorem eq_constExtPlace_of_ord_right_ne_zero {k : Type u} {F : Type v} [Field k] [IsAlgClosed k]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) (K : Type v) [Field K] [Algebra k K]
    [IsDomain (K ⊗[k] F)] (Q : Place K (FractionRing (K ⊗[k] F))) {u : F}
    (hu : Q.ord (algebraMap (K ⊗[k] F) (FractionRing (K ⊗[k] F)) ((1 : K) ⊗ₜ[k] u)) ≠ 0) :
    ∃ P₀ : Place k F,
      Q = constExtPlace hF K P₀ (P₀.degree_eq_one_of_isAlgClosed_of_isFunctionField hF) := by
  let E := FractionRing (K ⊗[k] F)
  let ιR : F →+* E :=
    (algebraMap (K ⊗[k] F) E).comp (Algebra.TensorProduct.includeRight : F →ₐ[k] K ⊗[k] F)
  let V_F : ValuationSubring F := Q.integers.comap ιR
  have hk_le : ∀ c : k, algebraMap k F c ∈ V_F := fun c ↦ by
    change ιR (algebraMap k F c) ∈ Q.integers
    have hEq : ιR (algebraMap k F c) = algebraMap K E (algebraMap k K c) := by
      dsimp only [ιR, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Algebra.TensorProduct.includeRight_apply]
      rw [← mul_one (algebraMap k F c), ← Algebra.smul_def, ← TensorProduct.smul_tmul,
        Algebra.smul_def, mul_one, IsScalarTower.algebraMap_apply K (K ⊗[k] F) E,
        Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    rw [hEq]
    exact Q.algebraMap_mem_integers _
  have hVF_ne_top : V_F ≠ ⊤ := by
    intro htop
    have hu_int : ιR u ∈ Q.integers := show u ∈ V_F by rw [htop]; trivial
    have hu_inv : ιR u⁻¹ ∈ Q.integers := show u⁻¹ ∈ V_F by rw [htop]; trivial
    have h1 := Q.mem_integers_iff_ord_nonneg.mp hu_int
    have h2 := Q.mem_integers_iff_ord_nonneg.mp hu_inv
    rw [map_inv₀, Q.ord_inv] at h2
    change Q.ord (ιR u) ≠ 0 at hu
    omega
  let P₀ : Place k F := Place.ofValuationSubring hF hk_le hVF_ne_top
  have hP₀ : P₀.degree = 1 := P₀.degree_eq_one_of_isAlgClosed_of_isFunctionField hF
  obtain ⟨t₀, ht₀⟩ := P₀.ord_surjective 1
  have hQ_iff : ∀ f : F,
      algebraMap (K ⊗[k] F) E ((1 : K) ⊗ₜ[k] f) ∈ Q.integers ↔ f ∈ P₀.integers := fun f ↦ by
    rw [Place.integers_ofValuationSubring]; rfl
  have h1 := eq_constExtValSubringStd_of_mem_integers_right_iff hF K hP₀ hQ_iff ht₀
  have h2 := constExtValSubringStd_eq_integers_constExtPlace hF K P₀ hP₀ ht₀
  exact ⟨P₀, Place.eq_of_integers_le (h1.symm.trans h2).le⟩

/-- **Constant-Extension Divisor Pushforward**: for an algebraically closed field `k`, a function
field `F / k`, and any field extension `K / k` with `IsDomain (K ⊗[k] F)`, pushes divisors of
`F / k` forward to `FractionRing (K ⊗[k] F) / K` along `constExtPlace`. -/
noncomputable def constExtDivisorMap {k : Type u} {F : Type v} [Field k] [IsAlgClosed k]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) (K : Type v) [Field K] [Algebra k K]
    [IsDomain (K ⊗[k] F)] :
    Divisor k F →+ Divisor K (FractionRing (K ⊗[k] F)) :=
  Finsupp.mapDomain.addMonoidHom fun P₀ ↦
    constExtPlace hF K P₀ (P₀.degree_eq_one_of_isAlgClosed_of_isFunctionField hF)

/-- `constExtDivisorMap` sends `ofPoint P₀` to `ofPoint (constExtPlace P₀)`. -/
@[simp]
theorem constExtDivisorMap_ofPoint {k : Type u} {F : Type v} [Field k] [IsAlgClosed k]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) (K : Type v) [Field K] [Algebra k K]
    [IsDomain (K ⊗[k] F)] (P₀ : Place k F) :
    constExtDivisorMap hF K (WeilDivisor.ofPoint P₀) =
      WeilDivisor.ofPoint
        (constExtPlace hF K P₀ (P₀.degree_eq_one_of_isAlgClosed_of_isFunctionField hF)) := by
  rw [← one_zsmul (WeilDivisor.ofPoint P₀), ← WeilDivisor.single_eq_zsmul_ofPoint,
    ← one_zsmul (WeilDivisor.ofPoint _), ← WeilDivisor.single_eq_zsmul_ofPoint]
  exact Finsupp.mapDomain_single

/-- `constExtDivisorMap` preserves effective divisors (`0 ≤ C → 0 ≤ constExtDivisorMap C`). -/
theorem constExtDivisorMap_nonneg {k : Type u} {F : Type v} [Field k] [IsAlgClosed k]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) (K : Type v) [Field K] [Algebra k K]
    [IsDomain (K ⊗[k] F)] {C : Divisor k F} (hC : 0 ≤ C) :
    0 ≤ constExtDivisorMap hF K C := by
  classical
  intro Q
  change (0 : ℤ) ≤ (Finsupp.mapDomain _ C) Q
  rw [Finsupp.mapDomain_apply]
  refine Finsupp.sum_nonneg fun P₀ _ ↦ ?_
  rw [Finsupp.single_apply]
  split_ifs
  · exact hC P₀
  · exact le_rfl

/-- `constExtDivisorMap` maps principal divisors to principal divisors (`div (1 ⊗ u)`). -/
theorem constExtDivisorMap_principal {k : Type u} {F : Type v} [Field k] [IsAlgClosed k]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) (K : Type v) [Field K] [Algebra k K]
    [IsDomain (K ⊗[k] F)] (u : Fˣ) :
    ∃ u' : (FractionRing (K ⊗[k] F))ˣ,
      Divisor.principal (isFunctionField_fractionRing_tensorProduct hF K) u' =
        constExtDivisorMap hF K (Divisor.principal hF u) := by
  classical
  let ιR : F →+* FractionRing (K ⊗[k] F) :=
    (algebraMap (K ⊗[k] F) _).comp (Algebra.TensorProduct.includeRight : F →ₐ[k] K ⊗[k] F)
  let u' : (FractionRing (K ⊗[k] F))ˣ := Units.map ιR.toMonoidHom u
  let emb : Place k F → Place K (FractionRing (K ⊗[k] F)) := fun P₀ ↦
    constExtPlace hF K P₀ (P₀.degree_eq_one_of_isAlgClosed_of_isFunctionField hF)
  have hemb_inj : Function.Injective emb := fun P₁ P₂ h ↦ constExtPlace_injective hF K _ _ h
  refine ⟨u', WeilDivisor.ext fun Q ↦ ?_⟩
  rw [Divisor.coeff_principal]
  change Q.ord (ιR u.1) = (Finsupp.mapDomain emb (Divisor.principal hF u)) Q
  by_cases h0 : Q.ord (ιR u.1) = 0
  · rw [h0]
    symm
    by_cases hex : Q ∈ Set.range emb
    · obtain ⟨P₀, rfl⟩ := hex
      rw [Finsupp.mapDomain_apply]
      rw [Finsupp.sum]
      by_cases hmem : P₀ ∈ (Divisor.principal hF u).support
      · rw [Finset.sum_eq_single P₀]
        · rw [Finsupp.single_eq_same]
          change (Divisor.principal hF u).coeff P₀ = 0
          rw [Divisor.coeff_principal, ← ord_constExtPlace_right hF K P₀ _ u.1]
          exact h0
        · intro P₁ _ hne
          exact Finsupp.single_eq_of_ne fun h ↦ hne (hemb_inj h.symm)
        · intro h; exact absurd hmem h
      · exact Finset.sum_eq_zero fun P₁ hP₁ ↦
          Finsupp.single_eq_of_ne fun h ↦ hmem (hemb_inj h.symm ▸ hP₁)
    · exact Finsupp.mapDomain_of_notMem_range _ _ hex
  · obtain ⟨P₀, rfl⟩ := eq_constExtPlace_of_ord_right_ne_zero hF K Q h0
    rw [Finsupp.mapDomain_apply, Finsupp.sum]
    have hmem : P₀ ∈ (Divisor.principal hF u).support := by
      rw [Finsupp.mem_support_iff]
      change (Divisor.principal hF u).coeff P₀ ≠ 0
      rw [Divisor.coeff_principal, ← ord_constExtPlace_right hF K P₀ _ u.1]
      exact h0
    rw [Finset.sum_eq_single P₀]
    · rw [Finsupp.single_eq_same]
      change (constExtPlace hF K P₀ _).ord (ιR u.1) = (Divisor.principal hF u).coeff P₀
      rw [Divisor.coeff_principal]
      exact ord_constExtPlace_right hF K P₀ _ u.1
    · intro P₁ _ hne
      exact Finsupp.single_eq_of_ne fun h ↦ hne (hemb_inj h.symm)
    · intro h; exact absurd hmem h

section TensorBaseChangeMod

private noncomputable def tensorBaseChangeRightHom (ℓ : ℕ) [Fact ℓ.Prime]
    {F_mod : Type v} [Field F_mod] [Algebra (ZMod ℓ) F_mod]
    (κ K_mod : Type v) [Field κ] [Field K_mod]
    [Algebra (ZMod ℓ) κ] [Algebra (ZMod ℓ) K_mod] [Algebra κ K_mod]
    [IsScalarTower (ZMod ℓ) κ K_mod]
    [IsDomain (κ ⊗[ZMod ℓ] F_mod)] [IsDomain (K_mod ⊗[ZMod ℓ] F_mod)] :
    FractionRing (κ ⊗[ZMod ℓ] F_mod) →+* FractionRing (K_mod ⊗[ZMod ℓ] F_mod) := by
  let ι_map : (κ ⊗[ZMod ℓ] F_mod) →ₐ[ZMod ℓ] (K_mod ⊗[ZMod ℓ] F_mod) :=
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom (ZMod ℓ) κ K_mod)
      (AlgHom.id (ZMod ℓ) F_mod)
  have hι_map_inj : Function.Injective ι_map := by
    have hEq : ι_map.toLinearMap =
        LinearMap.rTensor F_mod (IsScalarTower.toAlgHom (ZMod ℓ) κ K_mod).toLinearMap := by
      ext c f; rfl
    change Function.Injective ι_map.toLinearMap
    rw [hEq]
    exact Module.Flat.rTensor_preserves_injective_linearMap _ (algebraMap κ K_mod).injective
  exact IsFractionRing.lift
    (g := (algebraMap (K_mod ⊗[ZMod ℓ] F_mod) (FractionRing (K_mod ⊗[ZMod ℓ] F_mod))).comp
      ι_map.toRingHom)
    ((IsFractionRing.injective _ (FractionRing (K_mod ⊗[ZMod ℓ] F_mod))).comp hι_map_inj)

private lemma tensorBaseChangeRightHom_algebraMap (ℓ : ℕ) [Fact ℓ.Prime]
    {F_mod : Type v} [Field F_mod] [Algebra (ZMod ℓ) F_mod]
    (κ K_mod : Type v) [Field κ] [Field K_mod]
    [Algebra (ZMod ℓ) κ] [Algebra (ZMod ℓ) K_mod] [Algebra κ K_mod]
    [IsScalarTower (ZMod ℓ) κ K_mod]
    [IsDomain (κ ⊗[ZMod ℓ] F_mod)] [IsDomain (K_mod ⊗[ZMod ℓ] F_mod)]
    (a : κ) (f : F_mod) :
    tensorBaseChangeRightHom ℓ (F_mod := F_mod) κ K_mod
        (algebraMap (κ ⊗[ZMod ℓ] F_mod) (FractionRing (κ ⊗[ZMod ℓ] F_mod)) (a ⊗ₜ[ZMod ℓ] f)) =
      algebraMap (K_mod ⊗[ZMod ℓ] F_mod) (FractionRing (K_mod ⊗[ZMod ℓ] F_mod))
        (algebraMap κ K_mod a ⊗ₜ[ZMod ℓ] f) := by
  dsimp only [tensorBaseChangeRightHom]
  rw [IsFractionRing.lift_algebraMap]; rfl

private noncomputable def tensorBaseChangeTenHom (ℓ : ℕ) [Fact ℓ.Prime]
    {F_mod : Type v} [Field F_mod] [Algebra (ZMod ℓ) F_mod]
    (κ K_mod : Type v) [Field κ] [Field K_mod]
    [Algebra (ZMod ℓ) κ] [Algebra (ZMod ℓ) K_mod] [Algebra κ K_mod]
    [IsScalarTower (ZMod ℓ) κ K_mod]
    [IsDomain (κ ⊗[ZMod ℓ] F_mod)] [IsDomain (K_mod ⊗[ZMod ℓ] F_mod)] :
    (K_mod ⊗[κ] FractionRing (κ ⊗[ZMod ℓ] F_mod)) →ₐ[κ]
      FractionRing (K_mod ⊗[ZMod ℓ] F_mod) :=
  Algebra.TensorProduct.lift
    ((Algebra.ofId K_mod (FractionRing (K_mod ⊗[ZMod ℓ] F_mod))).restrictScalars κ)
    { tensorBaseChangeRightHom ℓ (F_mod := F_mod) κ K_mod with
      commutes' := fun c ↦ by
        change tensorBaseChangeRightHom ℓ (F_mod := F_mod) κ K_mod
            (algebraMap κ (FractionRing (κ ⊗[ZMod ℓ] F_mod)) c) =
          algebraMap κ (FractionRing (K_mod ⊗[ZMod ℓ] F_mod)) c
        rw [IsScalarTower.algebraMap_apply κ (κ ⊗[ZMod ℓ] F_mod) (FractionRing (κ ⊗[ZMod ℓ] F_mod))]
        change tensorBaseChangeRightHom ℓ (F_mod := F_mod) κ K_mod
            (algebraMap (κ ⊗[ZMod ℓ] F_mod) _ (c ⊗ₜ[ZMod ℓ] (1 : F_mod))) = _
        rw [tensorBaseChangeRightHom_algebraMap,
          IsScalarTower.algebraMap_apply κ K_mod (FractionRing (K_mod ⊗[ZMod ℓ] F_mod)),
          IsScalarTower.algebraMap_apply K_mod (K_mod ⊗[ZMod ℓ] F_mod) _]
        rfl }
    fun _ _ ↦ Commute.all _ _

private lemma tensorBaseChangeTenHom_comp (ℓ : ℕ) [Fact ℓ.Prime]
    {F_mod : Type v} [Field F_mod] [Algebra (ZMod ℓ) F_mod]
    (κ K_mod : Type v) [Field κ] [Field K_mod]
    [Algebra (ZMod ℓ) κ] [Algebra (ZMod ℓ) K_mod] [Algebra κ K_mod]
    [IsScalarTower (ZMod ℓ) κ K_mod]
    [IsDomain (κ ⊗[ZMod ℓ] F_mod)] [IsDomain (K_mod ⊗[ZMod ℓ] F_mod)]
    (v : K_mod ⊗[κ] (κ ⊗[ZMod ℓ] F_mod)) :
    tensorBaseChangeTenHom ℓ (F_mod := F_mod) κ K_mod
        (Algebra.TensorProduct.map (AlgHom.id κ K_mod)
          (IsScalarTower.toAlgHom κ (κ ⊗[ZMod ℓ] F_mod) (FractionRing (κ ⊗[ZMod ℓ] F_mod))) v) =
      algebraMap (K_mod ⊗[ZMod ℓ] F_mod) (FractionRing (K_mod ⊗[ZMod ℓ] F_mod))
        (Algebra.TensorProduct.cancelBaseChange (ZMod ℓ) κ K_mod K_mod F_mod v) := by
  induction v using TensorProduct.inductionOn with
  | add v₁ v₂ ih₁ ih₂ => rw [map_add, map_add, map_add, map_add, ih₁, ih₂]
  | tmul c t =>
    induction t using TensorProduct.inductionOn with
    | add t₁ t₂ ih₁ ih₂ =>
      rw [TensorProduct.tmul_add, map_add, map_add, map_add, map_add, ih₁, ih₂]
    | tmul a f =>
      rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, IsScalarTower.coe_toAlgHom']
      dsimp only [tensorBaseChangeTenHom]
      rw [Algebra.TensorProduct.lift_tmul]
      change algebraMap K_mod _ c *
          tensorBaseChangeRightHom ℓ (F_mod := F_mod) κ K_mod
            (algebraMap (κ ⊗[ZMod ℓ] F_mod) _ (a ⊗ₜ[ZMod ℓ] f)) = _
      rw [tensorBaseChangeRightHom_algebraMap,
        IsScalarTower.algebraMap_apply K_mod (K_mod ⊗[ZMod ℓ] F_mod) _, ← map_mul]
      congr 1
      change (c ⊗ₜ[ZMod ℓ] (1 : F_mod)) * (algebraMap κ K_mod a ⊗ₜ[ZMod ℓ] f) = _
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul,
        Algebra.TensorProduct.cancelBaseChange_tmul, Algebra.smul_def, mul_comm]

private lemma tensorBaseChange_clear_denom (ℓ : ℕ) [Fact ℓ.Prime]
    {F_mod : Type v} [Field F_mod] [Algebra (ZMod ℓ) F_mod]
    (κ K_mod : Type v) [Field κ] [Field K_mod]
    [Algebra (ZMod ℓ) κ] [Algebra κ K_mod]
    (z : K_mod ⊗[κ] FractionRing (κ ⊗[ZMod ℓ] F_mod)) :
    ∃ d : nonZeroDivisors (κ ⊗[ZMod ℓ] F_mod),
      ∃ u : K_mod ⊗[κ] (κ ⊗[ZMod ℓ] F_mod),
        Algebra.TensorProduct.map (AlgHom.id κ K_mod)
          (IsScalarTower.toAlgHom κ (κ ⊗[ZMod ℓ] F_mod) (FractionRing (κ ⊗[ZMod ℓ] F_mod))) u =
          ((1 : K_mod) ⊗ₜ[κ]
            algebraMap (κ ⊗[ZMod ℓ] F_mod) (FractionRing (κ ⊗[ZMod ℓ] F_mod)) d.1) * z := by
  induction z using TensorProduct.inductionOn with
  | tmul c y =>
    obtain ⟨⟨a, d⟩, hd⟩ := IsLocalization.surj (nonZeroDivisors (κ ⊗[ZMod ℓ] F_mod)) y
    refine ⟨d, c ⊗ₜ[κ] a, ?_⟩
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, IsScalarTower.coe_toAlgHom',
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_comm (algebraMap _ _ d.1), hd]
  | add x y ihx ihy =>
    obtain ⟨dx, ux, hux⟩ := ihx
    obtain ⟨dy, uy, huy⟩ := ihy
    refine ⟨dx * dy, ((1 : K_mod) ⊗ₜ[κ] dy.1) * ux + ((1 : K_mod) ⊗ₜ[κ] dx.1) * uy, ?_⟩
    rw [map_add, map_mul, map_mul, hux, huy]
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, IsScalarTower.coe_toAlgHom',
      Submonoid.coe_mul, map_mul]
    have hswap : ∀ a b : FractionRing (κ ⊗[ZMod ℓ] F_mod),
        ((1 : K_mod) ⊗ₜ[κ] (a * b)) =
        ((1 : K_mod) ⊗ₜ[κ] a) * ((1 : K_mod) ⊗ₜ[κ] b) := fun a b ↦ by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    rw [hswap, mul_add]; ring

private lemma tensorBaseChangeTenHom_injective (ℓ : ℕ) [Fact ℓ.Prime]
    {F_mod : Type v} [Field F_mod] [Algebra (ZMod ℓ) F_mod]
    (κ K_mod : Type v) [Field κ] [Field K_mod]
    [Algebra (ZMod ℓ) κ] [Algebra (ZMod ℓ) K_mod] [Algebra κ K_mod]
    [IsScalarTower (ZMod ℓ) κ K_mod]
    [IsDomain (κ ⊗[ZMod ℓ] F_mod)] [IsDomain (K_mod ⊗[ZMod ℓ] F_mod)]
    [IsDomain (K_mod ⊗[κ] FractionRing (κ ⊗[ZMod ℓ] F_mod))] :
    Function.Injective (tensorBaseChangeTenHom ℓ (F_mod := F_mod) κ K_mod) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨d, u, hu⟩ := tensorBaseChange_clear_denom ℓ (F_mod := F_mod) κ K_mod z
  let e_cancel := Algebra.TensorProduct.cancelBaseChange (ZMod ℓ) κ K_mod K_mod F_mod
  have h0 : algebraMap (K_mod ⊗[ZMod ℓ] F_mod) (FractionRing (K_mod ⊗[ZMod ℓ] F_mod))
      (e_cancel u) = 0 := by
    rw [← tensorBaseChangeTenHom_comp, hu, map_mul, hz, mul_zero]
  have hu0 : u = 0 :=
    e_cancel.injective (IsFractionRing.injective _ _ (h0.trans (map_zero _).symm))
  rw [hu0, map_zero] at hu
  have hd_ne : ((1 : K_mod) ⊗ₜ[κ]
      algebraMap (κ ⊗[ZMod ℓ] F_mod) (FractionRing (κ ⊗[ZMod ℓ] F_mod)) d.1 :
      K_mod ⊗[κ] FractionRing (κ ⊗[ZMod ℓ] F_mod)) ≠ 0 := by
    intro hd0
    have hd1 : algebraMap (κ ⊗[ZMod ℓ] F_mod) (FractionRing (κ ⊗[ZMod ℓ] F_mod)) d.1 ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (nonZeroDivisors.ne_zero d.2)
    have h1 : (1 : K_mod) ⊗ₜ[κ] (1 : FractionRing (κ ⊗[ZMod ℓ] F_mod)) = 0 := by
      have := congrArg (((1 : K_mod) ⊗ₜ[κ]
        (algebraMap (κ ⊗[ZMod ℓ] F_mod) (FractionRing (κ ⊗[ZMod ℓ] F_mod)) d.1)⁻¹) * ·) hd0
      simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, inv_mul_cancel₀ hd1,
        mul_zero] at this
      exact this
    have h2 := congrArg (tensorBaseChangeTenHom ℓ (F_mod := F_mod) κ K_mod) h1
    rw [map_zero] at h2
    exact one_ne_zero ((map_one (tensorBaseChangeTenHom ℓ (F_mod := F_mod) κ K_mod)).symm.trans h2)
  exact (mul_eq_zero.mp hu.symm).resolve_left hd_ne

private noncomputable def tensorBaseChangeFracHom (ℓ : ℕ) [Fact ℓ.Prime]
    {F_mod : Type v} [Field F_mod] [Algebra (ZMod ℓ) F_mod]
    (κ K_mod : Type v) [Field κ] [Field K_mod]
    [Algebra (ZMod ℓ) κ] [Algebra (ZMod ℓ) K_mod] [Algebra κ K_mod]
    [IsScalarTower (ZMod ℓ) κ K_mod]
    [IsDomain (κ ⊗[ZMod ℓ] F_mod)] [IsDomain (K_mod ⊗[ZMod ℓ] F_mod)]
    [IsDomain (K_mod ⊗[κ] FractionRing (κ ⊗[ZMod ℓ] F_mod))] :
    FractionRing (K_mod ⊗[κ] FractionRing (κ ⊗[ZMod ℓ] F_mod)) →+*
      FractionRing (K_mod ⊗[ZMod ℓ] F_mod) :=
  IsFractionRing.lift
    (K := FractionRing (K_mod ⊗[κ] FractionRing (κ ⊗[ZMod ℓ] F_mod)))
    (g := (tensorBaseChangeTenHom ℓ (F_mod := F_mod) κ K_mod).toRingHom)
    (tensorBaseChangeTenHom_injective ℓ (F_mod := F_mod) κ K_mod)

private lemma tensorBaseChangeFracHom_surjective (ℓ : ℕ) [Fact ℓ.Prime]
    {F_mod : Type v} [Field F_mod] [Algebra (ZMod ℓ) F_mod]
    (κ K_mod : Type v) [Field κ] [Field K_mod]
    [Algebra (ZMod ℓ) κ] [Algebra (ZMod ℓ) K_mod] [Algebra κ K_mod]
    [IsScalarTower (ZMod ℓ) κ K_mod]
    [IsDomain (κ ⊗[ZMod ℓ] F_mod)] [IsDomain (K_mod ⊗[ZMod ℓ] F_mod)]
    [IsDomain (K_mod ⊗[κ] FractionRing (κ ⊗[ZMod ℓ] F_mod))] :
    Function.Surjective (tensorBaseChangeFracHom ℓ (F_mod := F_mod) κ K_mod) := fun w ↦ by
  let e_cancel := Algebra.TensorProduct.cancelBaseChange (ZMod ℓ) κ K_mod K_mod F_mod
  obtain ⟨⟨a, d⟩, hd⟩ := IsLocalization.surj (nonZeroDivisors (K_mod ⊗[ZMod ℓ] F_mod)) w
  let emb : (K_mod ⊗[ZMod ℓ] F_mod) →+*
      FractionRing (K_mod ⊗[κ] FractionRing (κ ⊗[ZMod ℓ] F_mod)) :=
    (algebraMap (K_mod ⊗[κ] FractionRing (κ ⊗[ZMod ℓ] F_mod)) _).comp
      ((Algebra.TensorProduct.map (AlgHom.id κ K_mod)
        (IsScalarTower.toAlgHom κ (κ ⊗[ZMod ℓ] F_mod)
          (FractionRing (κ ⊗[ZMod ℓ] F_mod)))).comp
        (e_cancel.symm.toAlgHom.restrictScalars κ)).toRingHom
  have hemb : ∀ t : K_mod ⊗[ZMod ℓ] F_mod,
      tensorBaseChangeFracHom ℓ (F_mod := F_mod) κ K_mod (emb t) =
        algebraMap (K_mod ⊗[ZMod ℓ] F_mod) (FractionRing (K_mod ⊗[ZMod ℓ] F_mod)) t := fun t ↦ by
    dsimp only [tensorBaseChangeFracHom, emb, RingHom.comp_apply, AlgHom.coe_toRingHom,
      AlgHom.comp_apply]
    rw [IsFractionRing.lift_algebraMap]
    change tensorBaseChangeTenHom ℓ (F_mod := F_mod) κ K_mod
      (Algebra.TensorProduct.map (AlgHom.id κ K_mod)
        (IsScalarTower.toAlgHom κ (κ ⊗[ZMod ℓ] F_mod) (FractionRing (κ ⊗[ZMod ℓ] F_mod)))
        (e_cancel.symm t)) = _
    rw [tensorBaseChangeTenHom_comp, AlgEquiv.apply_symm_apply]
  refine ⟨emb a / emb d.1, ?_⟩
  rw [map_div₀, hemb a, hemb d.1]
  exact div_eq_of_eq_mul
    ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (nonZeroDivisors.ne_zero d.2))
    hd.symm

/-- Canonical isomorphism between
`FractionRing (K_mod ⊗[κ] FractionRing (κ ⊗[ZMod ℓ] F_mod))` and
`FractionRing (K_mod ⊗[ZMod ℓ] F_mod)` for fields `κ →+* K_mod` over `ZMod ℓ`. -/
noncomputable def tensorBaseChangeFracEquiv (ℓ : ℕ) [Fact ℓ.Prime]
    {F_mod : Type v} [Field F_mod] [Algebra (ZMod ℓ) F_mod]
    (κ K_mod : Type v) [Field κ] [Field K_mod]
    [Algebra (ZMod ℓ) κ] [Algebra (ZMod ℓ) K_mod] [Algebra κ K_mod]
    [IsScalarTower (ZMod ℓ) κ K_mod]
    [IsDomain (κ ⊗[ZMod ℓ] F_mod)] [IsDomain (K_mod ⊗[ZMod ℓ] F_mod)]
    [IsDomain (K_mod ⊗[κ] FractionRing (κ ⊗[ZMod ℓ] F_mod))] :
    FractionRing (K_mod ⊗[κ] FractionRing (κ ⊗[ZMod ℓ] F_mod)) ≃+*
      FractionRing (K_mod ⊗[ZMod ℓ] F_mod) :=
  RingEquiv.ofBijective (tensorBaseChangeFracHom ℓ (F_mod := F_mod) κ K_mod)
    ⟨(tensorBaseChangeFracHom ℓ (F_mod := F_mod) κ K_mod).injective,
      tensorBaseChangeFracHom_surjective ℓ (F_mod := F_mod) κ K_mod⟩

@[simp]
theorem tensorBaseChangeFracEquiv_algebraMap_left (ℓ : ℕ) [Fact ℓ.Prime]
    {F_mod : Type v} [Field F_mod] [Algebra (ZMod ℓ) F_mod]
    (κ K_mod : Type v) [Field κ] [Field K_mod]
    [Algebra (ZMod ℓ) κ] [Algebra (ZMod ℓ) K_mod] [Algebra κ K_mod]
    [IsScalarTower (ZMod ℓ) κ K_mod]
    [IsDomain (κ ⊗[ZMod ℓ] F_mod)] [IsDomain (K_mod ⊗[ZMod ℓ] F_mod)]
    [IsDomain (K_mod ⊗[κ] FractionRing (κ ⊗[ZMod ℓ] F_mod))] (c : K_mod) :
    tensorBaseChangeFracEquiv ℓ (F_mod := F_mod) κ K_mod
        (algebraMap K_mod (FractionRing (K_mod ⊗[κ] FractionRing (κ ⊗[ZMod ℓ] F_mod))) c) =
      algebraMap K_mod (FractionRing (K_mod ⊗[ZMod ℓ] F_mod)) c := by
  rw [IsScalarTower.algebraMap_apply K_mod (K_mod ⊗[κ] FractionRing (κ ⊗[ZMod ℓ] F_mod)) _]
  change tensorBaseChangeFracHom ℓ (F_mod := F_mod) κ K_mod
    (algebraMap (K_mod ⊗[κ] FractionRing (κ ⊗[ZMod ℓ] F_mod)) _ (c ⊗ₜ[κ] 1)) = _
  dsimp only [tensorBaseChangeFracHom]
  rw [IsFractionRing.lift_algebraMap]
  change tensorBaseChangeTenHom ℓ (F_mod := F_mod) κ K_mod (c ⊗ₜ[κ] 1) = _
  dsimp only [tensorBaseChangeTenHom]
  rw [Algebra.TensorProduct.lift_tmul]
  change algebraMap K_mod _ c * tensorBaseChangeRightHom ℓ (F_mod := F_mod) κ K_mod 1 = _
  rw [map_one, mul_one]

attribute [local instance] Algebra.TensorProduct.rightAlgebra
  Algebra.TensorProduct.right_isScalarTower

/-- **Constant-Extension Divisor Pushforward on `ZMod ℓ`-Curves**: pushes divisors along any
extension `κ →+* K_mod` of algebraically closed `ZMod ℓ`-fields, preserving effectiveness and
principal divisors. -/
noncomputable def constExtDivisorMapMod {ℓ : ℕ} [Fact ℓ.Prime]
    {F_mod : Type v} [Field F_mod] [Algebra (ZMod ℓ) F_mod]
    (hF_mod : IsFunctionField (ZMod ℓ) F_mod)
    (κ K_mod : Type v) [Field κ] [IsAlgClosed κ] [Field K_mod]
    [Algebra (ZMod ℓ) κ] [Algebra (ZMod ℓ) K_mod] [Algebra κ K_mod]
    [IsScalarTower (ZMod ℓ) κ K_mod]
    [IsDomain (κ ⊗[ZMod ℓ] F_mod)] [IsDomain (K_mod ⊗[ZMod ℓ] F_mod)] :
    Divisor κ (FractionRing (κ ⊗[ZMod ℓ] F_mod)) →+
      Divisor K_mod (FractionRing (K_mod ⊗[ZMod ℓ] F_mod)) := by
  let hFκ := isFunctionField_fractionRing_tensorProduct hF_mod κ
  let _ := isGeometricallyReduced_of_perfectField hFκ
  let _ : IsDomain (FractionRing (κ ⊗[ZMod ℓ] F_mod) ⊗[κ] K_mod) :=
    isDomain_tensorProduct_of_isGeometricallyReduced isIntegrallyClosedIn_of_isAlgClosed K_mod
  let _ : IsDomain (K_mod ⊗[κ] FractionRing (κ ⊗[ZMod ℓ] F_mod)) :=
    (Algebra.TensorProduct.comm κ K_mod _).toMulEquiv.isDomain _
  let eF := tensorBaseChangeFracEquiv ℓ (F_mod := F_mod) κ K_mod
  have hcomm : ∀ c : K_mod,
      eF (algebraMap K_mod (FractionRing (K_mod ⊗[κ] FractionRing (κ ⊗[ZMod ℓ] F_mod))) c) =
        algebraMap K_mod (FractionRing (K_mod ⊗[ZMod ℓ] F_mod)) ((RingEquiv.refl K_mod) c) :=
    fun c ↦ tensorBaseChangeFracEquiv_algebraMap_left ℓ (F_mod := F_mod) κ K_mod c
  exact (Finsupp.mapDomain.addMonoidHom
    (Place.equivOfRingEquiv (RingEquiv.refl K_mod) eF hcomm)).comp
      (constExtDivisorMap hFκ K_mod)

/-- `constExtDivisorMapMod` preserves effective divisors. -/
theorem constExtDivisorMapMod_nonneg {ℓ : ℕ} [Fact ℓ.Prime]
    {F_mod : Type v} [Field F_mod] [Algebra (ZMod ℓ) F_mod]
    (hF_mod : IsFunctionField (ZMod ℓ) F_mod)
    (κ K_mod : Type v) [Field κ] [IsAlgClosed κ] [Field K_mod]
    [Algebra (ZMod ℓ) κ] [Algebra (ZMod ℓ) K_mod] [Algebra κ K_mod]
    [IsScalarTower (ZMod ℓ) κ K_mod]
    [IsDomain (κ ⊗[ZMod ℓ] F_mod)] [IsDomain (K_mod ⊗[ZMod ℓ] F_mod)]
    {C : Divisor κ (FractionRing (κ ⊗[ZMod ℓ] F_mod))} (hC : 0 ≤ C) :
    0 ≤ constExtDivisorMapMod hF_mod κ K_mod C := by
  classical
  intro Q
  dsimp only [constExtDivisorMapMod, AddMonoidHom.comp_apply]
  change (0 : ℤ) ≤ (Finsupp.mapDomain _ (constExtDivisorMap _ K_mod C)) Q
  rw [Finsupp.mapDomain_apply]
  refine Finsupp.sum_nonneg fun P _ ↦ ?_
  rw [Finsupp.single_apply]
  split_ifs
  · exact constExtDivisorMap_nonneg _ K_mod hC P
  · exact le_rfl

/-- `constExtDivisorMapMod` preserves principal divisors. -/
theorem constExtDivisorMapMod_principal {ℓ : ℕ} [Fact ℓ.Prime]
    {F_mod : Type v} [Field F_mod] [Algebra (ZMod ℓ) F_mod]
    (hF_mod : IsFunctionField (ZMod ℓ) F_mod)
    (κ K_mod : Type v) [Field κ] [IsAlgClosed κ] [Field K_mod]
    [Algebra (ZMod ℓ) κ] [Algebra (ZMod ℓ) K_mod] [Algebra κ K_mod]
    [IsScalarTower (ZMod ℓ) κ K_mod]
    [IsDomain (κ ⊗[ZMod ℓ] F_mod)] [IsDomain (K_mod ⊗[ZMod ℓ] F_mod)]
    (u : (FractionRing (κ ⊗[ZMod ℓ] F_mod))ˣ) :
    ∃ u' : (FractionRing (K_mod ⊗[ZMod ℓ] F_mod))ˣ,
      Divisor.principal (isFunctionField_fractionRing_tensorProduct hF_mod K_mod) u' =
        constExtDivisorMapMod hF_mod κ K_mod
          (Divisor.principal (isFunctionField_fractionRing_tensorProduct hF_mod κ) u) := by
  classical
  let hFκ := isFunctionField_fractionRing_tensorProduct hF_mod κ
  let _ := isGeometricallyReduced_of_perfectField hFκ
  let _ : IsDomain (FractionRing (κ ⊗[ZMod ℓ] F_mod) ⊗[κ] K_mod) :=
    isDomain_tensorProduct_of_isGeometricallyReduced isIntegrallyClosedIn_of_isAlgClosed K_mod
  let _ : IsDomain (K_mod ⊗[κ] FractionRing (κ ⊗[ZMod ℓ] F_mod)) :=
    (Algebra.TensorProduct.comm κ K_mod _).toMulEquiv.isDomain _
  let eF := tensorBaseChangeFracEquiv ℓ (F_mod := F_mod) κ K_mod
  have hcomm : ∀ c : K_mod,
      eF (algebraMap K_mod (FractionRing (K_mod ⊗[κ] FractionRing (κ ⊗[ZMod ℓ] F_mod))) c) =
        algebraMap K_mod (FractionRing (K_mod ⊗[ZMod ℓ] F_mod)) ((RingEquiv.refl K_mod) c) :=
    fun c ↦ tensorBaseChangeFracEquiv_algebraMap_left ℓ (F_mod := F_mod) κ K_mod c
  obtain ⟨u₁, hu₁⟩ := constExtDivisorMap_principal hFκ K_mod u
  refine ⟨Units.map eF.toMonoidHom u₁, WeilDivisor.ext fun Q ↦ ?_⟩
  rw [Divisor.coeff_principal]
  dsimp only [constExtDivisorMapMod, AddMonoidHom.comp_apply]
  rw [← hu₁]
  let hFK_mod := isFunctionField_fractionRing_tensorProduct hFκ K_mod
  let eP := Place.equivOfRingEquiv (RingEquiv.refl K_mod) eF hcomm
  change Q.ord (eF u₁.1) = (Finsupp.mapDomain eP (Divisor.principal hFK_mod u₁)) Q
  rw [Finsupp.mapDomain_apply, Finsupp.sum]
  have hQ : Q = eP (eP.symm Q) := (eP.apply_symm_apply Q).symm
  by_cases hmem : eP.symm Q ∈ (Divisor.principal hFK_mod u₁).support
  · rw [Finset.sum_eq_single (eP.symm Q)]
    · rw [eP.apply_symm_apply, Finsupp.single_eq_same]
      change Q.ord (eF u₁.1) = (Divisor.principal hFK_mod u₁).coeff (eP.symm Q)
      rw [Divisor.coeff_principal]
      conv_lhs => rw [hQ]
      dsimp only [eP]
      rw [Place.ord_equivOfRingEquiv, RingEquiv.symm_apply_apply]
    · intro P₁ _ hne
      exact Finsupp.single_eq_of_ne fun h ↦ hne (eP.injective (h.symm.trans hQ))
    · intro h; exact absurd hmem h
  · rw [Finset.sum_eq_zero fun P₁ hP₁ ↦
      Finsupp.single_eq_of_ne fun h ↦ hmem (eP.injective (h.symm.trans hQ) ▸ hP₁)]
    have h0 : (Divisor.principal hFK_mod u₁).coeff (eP.symm Q) = 0 :=
      Finsupp.notMem_support_iff.mp hmem
    rw [Divisor.coeff_principal] at h0
    conv_lhs => rw [hQ]
    dsimp only [eP]
    rw [Place.ord_equivOfRingEquiv, RingEquiv.symm_apply_apply, h0]

end TensorBaseChangeMod

end ConstExtDivisorMap

end PaperLib.GaloisRepresentation.ModularNewform.TateTubeSpecialization
