/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.FunctionFieldGauss

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.Complex
import TauCeti.FieldTheory.FunctionField.Consequences.HighDegree
import TauCeti.FieldTheory.FunctionField.Differential.CanonicalDivisor
import TauCeti.FieldTheory.FunctionField.Divisor.DisjointSupport
import PaperLib.NumberTheory.ClassFieldHecke.FunctionFieldRay

/-!
# Hecke $L$-Polynomials, Exact Degree, and Top-Degree Leading Coefficient Norm

Proves polynomiality of the complete Hecke $L$-series, exact degree
$N = 2g - 2 + \deg \mathfrak{m}(\xi)$, and exact top-degree leading coefficient norm
$\|a_N(\xi)\| = q^{N/2}$ for every non-norm-twist idelic Hecke character $\xi$ on a geometric
global function field $K / \mathbb{F}_q$.

## Main declarations

* `TauCeti.FunctionField.two_mul_genus_sub_two_add_degree_conductorDivisor_nonneg`
* `TauCeti.FunctionField.heckeLSeriesCoeff_eq_zero_of_gt`
* `TauCeti.FunctionField.norm_heckeLSeriesCoeff_top`
* `TauCeti.FunctionField.coe_heckeCompleteLPoly`
* `TauCeti.FunctionField.natDegree_heckeCompleteLPoly`
-/

@[expose] public section

open TauCeti AlgebraicGeometry Polynomial
open scoped BigOperators WithZero

namespace TauCeti.FunctionField

section RamifiedPoly

variable {Fq K : Type*} [Field Fq] [Finite Fq] [Field K] [Algebra Fq K]

/-- Evaluation map $L(D) \to \prod_{P \in S} \mathcal{O}_P / \mathfrak{m}_P^{c_P}$ for a divisor
$D$ disjoint from $S$. -/
private noncomputable def ramifiedEvalMap (hK : IsFunctionField Fq K)
    (ξ : FunctionFieldIdeleGroup Fq K →* Circle)
    (S : Finset (Place Fq K)) (D : divAway S) :
    riemannRochSpace D.1 →ₗ[Fq]
      (∀ P : S, P.1.integers ⧸
        (IsLocalRing.maximalIdeal P.1.integers ^ localConductorExp hK ξ P.1)) where
  toFun f P := Ideal.Quotient.mk _ ⟨(f : K), by
    have hf := (mem_riemannRochSpace_iff (D := D.1)).mp f.2 P.1
    rw [D.2 P.1 P.2] at hf
    exact P.1.mem_filtration_zero_iff.mp (by simpa [Place.mem_filtration_iff] using hf)⟩
  map_add' _ _ := funext fun _ ↦ rfl
  map_smul' c f := funext fun P ↦ by
    have hmem : (f : K) ∈ P.1.integers := by
      have hf := (mem_riemannRochSpace_iff (D := D.1)).mp f.2 P.1
      rw [D.2 P.1 P.2] at hf
      exact P.1.mem_filtration_zero_iff.mp (by simpa [Place.mem_filtration_iff] using hf)
    have hmemc : ((c • f : riemannRochSpace D.1) : K) ∈ P.1.integers := by
      have hf := (mem_riemannRochSpace_iff (D := D.1)).mp (c • f).2 P.1
      rw [D.2 P.1 P.2] at hf
      exact P.1.mem_filtration_zero_iff.mp (by simpa [Place.mem_filtration_iff] using hf)
    change Ideal.Quotient.mk
        (IsLocalRing.maximalIdeal P.1.integers ^ localConductorExp hK ξ P.1)
        (⟨((c • f : riemannRochSpace D.1) : K), hmemc⟩ : P.1.integers) =
      c • Ideal.Quotient.mk
        (IsLocalRing.maximalIdeal P.1.integers ^ localConductorExp hK ξ P.1)
        (⟨(f : K), hmem⟩ : P.1.integers)
    have hsm : (⟨((c • f : riemannRochSpace D.1) : K), hmemc⟩ : P.1.integers) =
        c • (⟨(f : K), hmem⟩ : P.1.integers) := Subtype.ext (by
      change c • (f : K) = algebraMap Fq K c * (f : K)
      rw [Algebra.smul_def])
    rw [hsm]
    exact map_smul
      (Ideal.Quotient.mkₐ Fq (IsLocalRing.maximalIdeal P.1.integers ^ localConductorExp hK ξ P.1))
      c _

private lemma finrank_ker_ramifiedEvalMap (hK : IsFunctionField Fq K)
    {ξ : FunctionFieldIdeleGroup Fq K →* Circle}
    (hξ : IsIdelicHeckeChar hK ξ) (S : Finset (Place Fq K))
    (hS_iff : ∀ P : Place Fq K, P ∈ S ↔ localConductorExp hK ξ P ≠ 0) (D : divAway S) :
    Module.finrank Fq (LinearMap.ker (ramifiedEvalMap hK ξ S D)) =
      Divisor.dim (D.1 - conductorDivisor hK ξ) := by
  have _ : FiniteDimensional Fq (riemannRochSpace D.1) := finiteDimensional_riemannRochSpace hK D.1
  have _ : FiniteDimensional Fq (riemannRochSpace (D.1 - conductorDivisor hK ξ)) :=
    finiteDimensional_riemannRochSpace hK _
  have hker : LinearMap.ker (ramifiedEvalMap hK ξ S D) =
      (riemannRochSpace (D.1 - conductorDivisor hK ξ)).submoduleOf (riemannRochSpace D.1) := by
    ext f
    rw [LinearMap.mem_ker, Submodule.submoduleOf, Submodule.mem_comap, Submodule.coe_subtype,
      mem_riemannRochSpace_iff]
    constructor
    · intro hfev P
      by_cases hPS : P ∈ S
      · have hq := congrFun hfev ⟨P, hPS⟩
        rw [Pi.zero_apply] at hq; change Ideal.Quotient.mk _ _ = 0 at hq
        rw [Ideal.Quotient.eq_zero_iff_mem, P.mem_maximalIdeal_pow_iff_coe_mem_filtration] at hq
        rw [WeilDivisor.coeff_sub, D.2 P hPS, coeff_conductorDivisor hK hξ.continuous P, zero_sub]
        exact P.mem_filtration_iff.mp hq
      · rw [WeilDivisor.coeff_sub, coeff_conductorDivisor hK hξ.continuous P,
          show localConductorExp hK ξ P = 0 from by by_contra hne; exact hPS ((hS_iff P).mpr hne),
          Nat.cast_zero, sub_zero]
        exact mem_riemannRochSpace_iff.mp f.2 P
    · intro hf; funext P
      change Ideal.Quotient.mk _ _ = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, P.1.mem_maximalIdeal_pow_iff_coe_mem_filtration]
      have hP := hf P.1
      rw [WeilDivisor.coeff_sub, D.2 P.1 P.2, coeff_conductorDivisor hK hξ.continuous P.1,
        zero_sub] at hP
      exact P.1.mem_filtration_iff.mpr hP
  rw [hker, Divisor.dim_def]
  exact (Submodule.submoduleOfEquivOfLe
    (riemannRochSpace_mono (sub_le_self _ (conductorDivisor_nonneg hK hξ.continuous)))).finrank_eq

private lemma heckeDivisorValue_principal_add (hK : IsFunctionField Fq K)
    {ξ : FunctionFieldIdeleGroup Fq K →* Circle}
    (hξ : IsIdelicHeckeChar hK ξ) (S : Finset (Place Fq K))
    (hS_iff : ∀ P : Place Fq K, P ∈ S ↔ localConductorExp hK ξ P ≠ 0)
    (D : divAway S) (f : Kˣ) (hE0 : 0 ≤ Divisor.principal hK f + D.1)
    (hfS : ∀ P : S, P.1.valuation (f : K) = 1) :
    heckeDivisorValue hK ξ (Divisor.principal hK f + D.1) =
      ((∏ P ∈ D.1.support,
        (let _ := isNonarchimedeanLocalField_completion hK P
         localComponent ξ P (exists_isUniformizer P.Completion).choose) ^
          D.1.coeff P : Circle) : ℂ) *
      ∏ P : S, ((localModChar hK hξ P.1 (Nat.pos_of_ne_zero ((hS_iff P.1).mp P.2))
        (((isUnit_mk_integers_quot_iff P.1 (Nat.pos_of_ne_zero ((hS_iff P.1).mp P.2))
          ⟨(f : K), P.1.mem_integers_iff.mpr (hfS P).le⟩).mpr (hfS P)).unit) : Circle) : ℂ) := by
  classical
  let raw : Place Fq K → Circle := fun P ↦
    let _ := isNonarchimedeanLocalField_completion hK P
    localComponent ξ P (exists_isUniformizer P.Completion).choose
  have hval_ord (P : Place Fq K) {x : K} (hv : P.valuation x = 1) : P.ord x = 0 := by
    have hx0 : x ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hv; exact zero_ne_one hv
    have he := P.valuation_eq_exp_neg_ord hx0
    rw [hv, ← WithZero.exp_zero] at he; have := WithZero.exp_injective he; omega
  let E := Divisor.principal hK f + D.1
  have hE_away (P : Place Fq K) (hPS : P ∈ S) : E.coeff P = 0 := by
    rw [WeilDivisor.coeff_add, Divisor.coeff_principal, D.2 P hPS, add_zero]
    exact hval_ord P (hfS ⟨P, hPS⟩)
  obtain ⟨S', hS'out, hprod_f⟩ := idelic_eq_prod_localComponent hK hξ.continuous
    (functionFieldPrincipalIdeleHom hK f)
  rw [hξ.map_principal f] at hprod_f
  let T : Finset (Place Fq K) := S ∪ S' ∪ D.1.support ∪ E.support
  have hprod_T : ∏ P ∈ T, localComponent ξ P
      (ideleCoordUnit P (functionFieldPrincipalIdeleHom hK f)) = 1 := by
    rw [← Finset.prod_subset (Finset.subset_union_right.trans
      (Finset.subset_union_left.trans Finset.subset_union_left))
      (fun P _ hPn ↦ by
        let _ := isNonarchimedeanLocalField_completion hK P
        exact (isUnramifiedAt_iff hK hξ.continuous P).mp (hS'out P hPn).1
          ((mem_unitFiltration_zero_completion_iff_ord_eq_zero P).mpr
            (ord_eq_zero_of_idele_mem_integers (hS'out P hPn).2.1 (hS'out P hPn).2.2)))]
    exact hprod_f.symm
  have hS_sub_T : S ⊆ T :=
    Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  rw [← Finset.prod_sdiff hS_sub_T] at hprod_T
  have hraw (P : Place Fq K) (hPnS : P ∉ S) :
      localComponent ξ P (ideleCoordUnit P (functionFieldPrincipalIdeleHom hK f)) =
        raw P ^ P.ord (f : K) := by
    let _ := isNonarchimedeanLocalField_completion hK P
    have hϖ : P.completionPlace.ord ((exists_isUniformizer P.Completion).choose : P.Completion) =
        1 := by
      have hu := (isUniformizer_def _).mp (exists_isUniformizer P.Completion).choose_spec
      rw [← toAdd_normalizedValuation_completion, hu, toAdd_ofAdd]
    have hc0 : localConductorExp hK ξ P = 0 := by by_contra hne; exact hPnS ((hS_iff P).mpr hne)
    rw [localComponent_eq_uniformizer_zpow_of_unramified hK hξ.continuous hc0 hϖ]
    congr 1; exact P.ord_completionEmbedding (f : K)
  have hE_raw : (∏ P ∈ T \ S, raw P ^ E.coeff P) =
      (∏ P ∈ D.1.support, raw P ^ D.1.coeff P) *
      (∏ P ∈ S, localComponent ξ P (ideleCoordUnit P (functionFieldPrincipalIdeleHom hK f)))⁻¹ := by
    have hsplit : ∏ P ∈ T \ S, raw P ^ E.coeff P =
        (∏ P ∈ T \ S, raw P ^ P.ord (f : K)) * (∏ P ∈ T \ S, raw P ^ D.1.coeff P) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun P _ ↦ by
        rw [← zpow_add]; congr 1
        exact (WeilDivisor.coeff_add _ _ P).trans (by rw [Divisor.coeff_principal])
    rw [hsplit]
    have h1 : (∏ P ∈ T \ S, raw P ^ P.ord (f : K)) =
        (∏ P ∈ S, localComponent ξ P (ideleCoordUnit P (functionFieldPrincipalIdeleHom hK f)))⁻¹ :=
      eq_inv_of_mul_eq_one_left <| by
        rw [← hprod_T]; congr 1
        exact Finset.prod_congr rfl fun P hP ↦ (hraw P (Finset.mem_sdiff.mp hP).2).symm
    have h2 : (∏ P ∈ T \ S, raw P ^ D.1.coeff P) = ∏ P ∈ D.1.support, raw P ^ D.1.coeff P := by
      have hDsub : D.1.support ⊆ T \ S := fun P hP ↦
        Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_right _ hP),
          fun hPS ↦ (Finsupp.mem_support_iff.mp hP) (D.2 P hPS)⟩
      exact (Finset.prod_subset hDsub fun P _ hPn ↦ by
        rw [show D.1.coeff P = 0 from Finsupp.notMem_support_iff.mp hPn, zpow_zero]).symm
    rw [h1, h2, mul_comm]
  have hE_lhs : heckeDivisorValue hK ξ E = ((∏ P ∈ T \ S, raw P ^ E.coeff P : Circle) : ℂ) := by
    have hEsub : E.support ⊆ T \ S := fun P hP ↦
      Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hP,
        fun hPS ↦ (Finsupp.mem_support_iff.mp hP) (hE_away P hPS)⟩
    rw [heckeDivisorValue_def]
    have hcoe : ((∏ P ∈ T \ S, raw P ^ E.coeff P : Circle) : ℂ) =
        ∏ P ∈ T \ S, ((raw P ^ E.coeff P : Circle) : ℂ) := map_prod (Submonoid.subtype _) _ _
    rw [hcoe]
    refine (Finset.prod_subset hEsub fun P _ hPn ↦ by
      rw [show E.coeff P = 0 from Finsupp.notMem_support_iff.mp hPn,
        Int.toNat_zero, pow_zero]).trans
      (Finset.prod_congr rfl fun P hP ↦ ?_)
    have hc0 : localConductorExp hK ξ P = 0 := by
      by_contra hne; exact (Finset.mem_sdiff.mp hP).2 ((hS_iff P).mpr hne)
    rw [heckePlaceValue_def, ite_eq_left hc0,
      show E.coeff P = ((E.coeff P).toNat : ℤ) from
        (Int.toNat_of_nonneg (WeilDivisor.coeff_nonneg hE0 P)).symm, zpow_natCast, Circle.coe_pow]
    rfl
  rw [hE_lhs, hE_raw, Circle.coe_mul]; congr 1
  rw [← Finset.prod_coe_sort S, ← Finset.prod_inv_distrib]
  have hcoe2 : ((∏ P : S, (localComponent ξ P.1
        (ideleCoordUnit P.1 (functionFieldPrincipalIdeleHom hK f)))⁻¹ : Circle) : ℂ) =
      ∏ P : S, (((localComponent ξ P.1
        (ideleCoordUnit P.1 (functionFieldPrincipalIdeleHom hK f)))⁻¹ : Circle) : ℂ) :=
    map_prod (Submonoid.subtype _) _ _
  rw [hcoe2]
  refine Finset.prod_congr rfl fun P _ ↦ ?_
  congr 1; rw [localModChar_eval hK hξ P.1 _ _ (hfS P) _ rfl]; congr 2; exact Units.ext rfl

/-- Class-by-class character-sum expansion for `(q - 1) * a_n(ξ)` when `S = supp(m) ≠ ∅`. -/
private lemma heckeLSeriesCoeff_ramified_class_sum (hK : IsFunctionField Fq K)
    (hex : IsIntegrallyClosedIn Fq K)
    {ξ : FunctionFieldIdeleGroup Fq K →* Circle} (hξ : IsIdelicHeckeChar hK ξ)
    (S : Finset (Place Fq K)) (hS_iff : ∀ P : Place Fq K, P ∈ S ↔ localConductorExp hK ξ P ≠ 0)
    (hS_ne : S.Nonempty) (n : ℕ)
    [Fintype {c : (Place.orderSystem hK).ClassGroup // Divisor.degreeClass hK c = (n : ℤ)}]
    [Fintype (∀ P : S, (P.1.integers ⧸
      (IsLocalRing.maximalIdeal P.1.integers ^ localConductorExp hK ξ P.1))ˣ)]
    (hdec : DecidablePred fun (p : divAway S × (∀ P : S, P.1.integers ⧸
      (IsLocalRing.maximalIdeal P.1.integers ^ localConductorExp hK ξ P.1))) ↦
        p.2 ∈ LinearMap.range (ramifiedEvalMap hK ξ S p.1)) :
    let _ := hdec
    ∃ rep : {c : (Place.orderSystem hK).ClassGroup // Divisor.degreeClass hK c = (n : ℤ)} →
        divAway S,
      (∀ c, (Place.orderSystem hK).divisorClass (rep c).1 = c.1) ∧
      ((Nat.card Fq : ℂ) - 1) * heckeLSeriesCoeff hK ξ n =
        ∑ c : {c : (Place.orderSystem hK).ClassGroup // Divisor.degreeClass hK c = (n : ℤ)},
          ((∏ P ∈ (rep c).1.support,
            (let _ := isNonarchimedeanLocalField_completion hK P
             localComponent ξ P (exists_isUniformizer P.Completion).choose) ^
              (rep c).1.coeff P : Circle) : ℂ) *
            (Nat.card Fq : ℂ) ^ Divisor.dim ((rep c).1 - conductorDivisor hK ξ) *
            ∑ u : ∀ P : S, (P.1.integers ⧸
              (IsLocalRing.maximalIdeal P.1.integers ^ localConductorExp hK ξ P.1))ˣ,
              if ((rep c), (fun P : S ↦ (u P : P.1.integers ⧸ _))) ∈
                  {p : divAway S × _ | p.2 ∈ LinearMap.range (ramifiedEvalMap hK ξ S p.1)} then
                ∏ P : S, ((localModChar hK hξ P.1 (Nat.pos_of_ne_zero ((hS_iff P.1).mp P.2))
                  (u P) : Circle) : ℂ)
              else 0 := by
  classical
  let _ := hdec
  dsimp only
  let R (P : Place Fq K) : Type _ :=
    P.integers ⧸ (IsLocalRing.maximalIdeal P.integers ^ localConductorExp hK ξ P)
  let χ (P : S) := localModChar hK hξ P.1 (Nat.pos_of_ne_zero ((hS_iff P.1).mp P.2))
  have hm (P : S) : 1 ≤ localConductorExp hK ξ P.1 := Nat.pos_of_ne_zero ((hS_iff P.1).mp P.2)
  have hval_ne (P : Place Fq K) {x : K} (hv : P.valuation x = 1) : x ≠ 0 :=
    fun h0 ↦ by rw [h0, map_zero] at hv; exact zero_ne_one hv
  have hval_ord (P : Place Fq K) {x : K} (hv : P.valuation x = 1) : P.ord x = 0 := by
    have he := P.valuation_eq_exp_neg_ord (hval_ne P hv)
    rw [hv, ← WithZero.exp_zero] at he; have := WithZero.exp_injective he; omega
  have hrep_ex (c : {c : (Place.orderSystem hK).ClassGroup //
      Divisor.degreeClass hK c = (n : ℤ)}) :
      ∃ D : divAway S, (Place.orderSystem hK).divisorClass D.1 = c.1 := by
    obtain ⟨D₀, hD₀⟩ := (Place.orderSystem hK).divisorClass_surjective c.1
    obtain ⟨D', hlin, hdisj⟩ := Divisor.exists_linearlyEquivalent_disjoint_support hK D₀ S
    exact ⟨⟨D', fun P hPS ↦ by
      by_contra hne
      exact Finset.disjoint_left.mp hdisj (WeilDivisor.mem_support_iff.mpr hne) hPS⟩,
      ((Place.orderSystem hK).divisorClass_eq_iff.mpr hlin.symm).trans hD₀⟩
  choose rep hrep using hrep_ex
  refine ⟨rep, hrep, ?_⟩
  have _ : Finite (Divisor.effectiveDivisorsOfDegree Fq K n) :=
    (Divisor.finite_effectiveDivisorsOfDegree hK n).to_subtype
  let _ : Fintype (Divisor.effectiveDivisorsOfDegree Fq K n) := Fintype.ofFinite _
  let _ : Fintype Fq := Fintype.ofFinite Fq
  let _ : Fintype Fqˣ := Fintype.ofFinite Fqˣ
  let effS (c : {c : (Place.orderSystem hK).ClassGroup // Divisor.degreeClass hK c = (n : ℤ)}) :=
    {E : Divisor Fq K //
      0 ≤ E ∧ (Place.orderSystem hK).divisorClass E = c.1 ∧ ∀ P ∈ S, E.coeff P = 0}
  have _ (c : {c : (Place.orderSystem hK).ClassGroup // Divisor.degreeClass hK c = (n : ℤ)}) :
      Finite (effS c) :=
    Finite.of_injective (fun E : effS c ↦ (⟨E.1, E.2.1, by
      rw [← Divisor.degreeClass_divisorClass hK E.1, E.2.2.1, c.2]⟩ :
      Divisor.effectiveDivisorsOfDegree Fq K n)) fun _ _ h ↦
      Subtype.ext (congrArg (fun x : Divisor.effectiveDivisorsOfDegree Fq K n ↦ x.1) h)
  let _ (c : {c : (Place.orderSystem hK).ClassGroup // Divisor.degreeClass hK c = (n : ℤ)}) :
      Fintype (effS c) := Fintype.ofFinite _
  have hsplit_eff : heckeLSeriesCoeff hK ξ n =
      ∑ c : {c : (Place.orderSystem hK).ClassGroup // Divisor.degreeClass hK c = (n : ℤ)},
        ∑ E : effS c, heckeDivisorValue hK ξ E.1 := by
    rw [heckeLSeriesCoeff_def]
    dsimp only
    rw [← Fintype.sum_sigma (f := fun p : Σ c, effS c ↦ heckeDivisorValue hK ξ p.2.1)]
    let good := {D : Divisor.effectiveDivisorsOfDegree Fq K n // ∀ P ∈ S, D.1.coeff P = 0}
    let _ : Fintype good := Fintype.ofFinite _
    have hfilt : ∑ D : Divisor.effectiveDivisorsOfDegree Fq K n, heckeDivisorValue hK ξ D.1 =
        ∑ D : good, heckeDivisorValue hK ξ D.1.1 := by
      have hsub : ∑ D : good, heckeDivisorValue hK ξ D.1.1 =
          ∑ D ∈ Finset.univ.filter (fun D : Divisor.effectiveDivisorsOfDegree Fq K n ↦
            ∀ P ∈ S, D.1.coeff P = 0), heckeDivisorValue hK ξ D.1 :=
        (Finset.sum_subtype (p := fun D : Divisor.effectiveDivisorsOfDegree Fq K n ↦
            ∀ P ∈ S, D.1.coeff P = 0)
          (Finset.univ.filter fun D : Divisor.effectiveDivisorsOfDegree Fq K n ↦
            ∀ P ∈ S, D.1.coeff P = 0) (by simp) (fun D ↦ heckeDivisorValue hK ξ D.1)).symm
      rw [hsub, Finset.sum_filter]
      refine Finset.sum_congr rfl fun D _ ↦ ?_
      split_ifs with h
      · rfl
      · push Not at h; obtain ⟨P, hPS, hDP⟩ := h
        exact heckeDivisorValue_eq_zero_of_ramified hK ξ D.2.1 hDP ((hS_iff P).mp hPS)
    rw [hfilt]
    exact Fintype.sum_equiv
      { toFun := fun D ↦ ⟨⟨(Place.orderSystem hK).divisorClass D.1.1, by
          rw [Divisor.degreeClass_divisorClass, D.1.2.2]⟩, ⟨D.1.1, D.1.2.1, rfl, D.2⟩⟩
        invFun := fun p ↦ ⟨⟨p.2.1, p.2.2.1, by
          rw [← Divisor.degreeClass_divisorClass hK p.2.1, p.2.2.2.1, p.1.2]⟩, p.2.2.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _, hEc, _⟩⟩ ↦ by cases hEc; rfl } _ _ fun _ ↦ rfl
  rw [hsplit_eff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have _ : FiniteDimensional Fq (riemannRochSpace (rep c).1) :=
    finiteDimensional_riemannRochSpace hK (rep c).1
  have _ : Finite (riemannRochSpace (rep c).1) := Module.finite_of_finite Fq
  let _ : Fintype (riemannRochSpace (rep c).1) := Fintype.ofFinite _
  let goodF :=
    {f : riemannRochSpace (rep c).1 // ∀ P : S, IsUnit (ramifiedEvalMap hK ξ S (rep c) f P)}
  let _ : Fintype goodF := Fintype.ofFinite _
  have hgoodF_val (f : goodF) (P : S) : P.1.valuation (f.1 : K) = 1 :=
    (isUnit_mk_integers_quot_iff P.1 (hm P) _).mp (f.2 P)
  have hgoodF_ne (f : goodF) : (f.1 : K) ≠ 0 := by
    obtain ⟨P₀, hP₀⟩ := hS_ne; exact hval_ne P₀ (hgoodF_val f ⟨P₀, hP₀⟩)
  let Φ : goodF → effS c := fun f ↦
    ⟨Divisor.principal hK (Units.mk0 (f.1 : K) (hgoodF_ne f)) + (rep c).1,
      fun P ↦ by
        change 0 ≤ (Divisor.principal hK (Units.mk0 (f.1 : K) (hgoodF_ne f)) + (rep c).1).coeff P
        rw [WeilDivisor.coeff_add, Divisor.coeff_principal, Units.val_mk0]
        have hord := (mem_riemannRochSpace_iff_neg_le_ord (hgoodF_ne f)).mp f.1.2 P; omega,
      by rw [map_add, (Divisor.divisorClass_eq_zero_iff hK).mpr ⟨_, rfl⟩, zero_add, hrep c],
      fun P hPS ↦ by
        rw [WeilDivisor.coeff_add, Divisor.coeff_principal, Units.val_mk0, (rep c).2 P hPS,
          add_zero]
        exact hval_ord P (hgoodF_val f ⟨P, hPS⟩)⟩
  have hΦ_fiber (E : effS c) : ∃ f₀ : goodF, Φ f₀ = E ∧
      ∀ f : goodF, Φ f = E ↔ ∃ a : Fqˣ, (f.1 : K) = algebraMap Fq K a * (f₀.1 : K) := by
    obtain ⟨u, hu⟩ := (Divisor.divisorClass_eq_zero_iff hK (D := E.1 - (rep c).1)).mp
      (by rw [map_sub, E.2.2.1, hrep c, sub_self])
    have hEeq : E.1 = Divisor.principal hK u + (rep c).1 := eq_add_of_sub_eq hu.symm
    have hu_mem : (u : K) ∈ riemannRochSpace (rep c).1 := by
      rw [mem_riemannRochSpace_iff_neg_le_ord u.ne_zero]; intro P
      have h0 := WeilDivisor.coeff_nonneg E.2.1 P
      rw [hEeq, WeilDivisor.coeff_add, Divisor.coeff_principal] at h0; omega
    have hu_val (P : S) : P.1.valuation (u : K) = 1 := by
      have hord : P.1.ord (u : K) = 0 := by
        have h0 := E.2.2.2 P.1 P.2
        rw [hEeq, WeilDivisor.coeff_add, Divisor.coeff_principal, (rep c).2 P.1 P.2, add_zero] at h0
        exact h0
      rw [P.1.valuation_eq_exp_neg_ord u.ne_zero, hord, neg_zero, WithZero.exp_zero]
    let f₀ : goodF :=
      ⟨⟨(u : K), hu_mem⟩, fun P ↦ (isUnit_mk_integers_quot_iff P.1 (hm P) _).mpr (hu_val P)⟩
    have hf₀_eq : Φ f₀ = E := Subtype.ext (by
      change Divisor.principal hK (Units.mk0 (u : K) _) + (rep c).1 = E.1
      rw [hEeq]; congr 1; exact congrArg (Divisor.principal hK) (Units.ext rfl))
    refine ⟨f₀, hf₀_eq, fun f ↦ ⟨fun hΦ ↦ ?_, fun ⟨a, ha⟩ ↦ ?_⟩⟩
    · have hΦ' : (Φ f).1 = (Φ f₀).1 := congrArg Subtype.val (hΦ.trans hf₀_eq.symm)
      have hprin : Divisor.principal hK (Units.mk0 (f.1 : K) (hgoodF_ne f)) =
          Divisor.principal hK (Units.mk0 (f₀.1 : K) (hgoodF_ne f₀)) :=
        add_right_cancel hΦ'
      have hrat : (f.1 : K) / (f₀.1 : K) ∈ riemannRochSpace (0 : Divisor Fq K) := by
        rw [mem_riemannRochSpace_iff_neg_le_ord (div_ne_zero (hgoodF_ne f) (hgoodF_ne f₀))]
        intro P
        have hord_eq : P.ord (f.1 : K) = P.ord (f₀.1 : K) := by
          simpa [Divisor.coeff_principal] using congrArg (fun D : Divisor Fq K ↦ D.coeff P) hprin
        rw [P.ord_div (hgoodF_ne f) (hgoodF_ne f₀), hord_eq, sub_self]; simp
      rw [riemannRochSpace_zero_of_isIntegrallyClosedIn hK hex] at hrat
      obtain ⟨a, ha⟩ := hrat
      have ha0 : a ≠ 0 := fun h0 ↦ by
        rw [h0, map_zero] at ha; exact div_ne_zero (hgoodF_ne f) (hgoodF_ne f₀) ha.symm
      exact ⟨Units.mk0 a ha0, ((eq_div_iff (hgoodF_ne f₀)).mp ha).symm⟩
    · rw [← hf₀_eq]
      refine Subtype.ext (congrArg (· + (rep c).1) (WeilDivisor.ext fun P ↦ ?_))
      rw [Divisor.coeff_principal, Divisor.coeff_principal, Units.val_mk0, Units.val_mk0, ha,
        P.ord_mul (by simp [a.ne_zero]) (hgoodF_ne f₀),
        hval_ord P (place_valuation_algebraMap P a.ne_zero), zero_add]
  have hq_sub_eq : ((Nat.card Fq : ℂ) - 1) * ∑ E : effS c, heckeDivisorValue hK ξ E.1 =
      ∑ f : goodF, heckeDivisorValue hK ξ (Φ f).1 := by
    have hcard_Fqx : (Fintype.card Fqˣ : ℂ) = (Nat.card Fq : ℂ) - 1 := by
      have hnat : Fintype.card Fqˣ = Fintype.card Fq - 1 := by
        convert Fintype.card_units (α := Fq)
      rw [hnat, Nat.cast_sub (Fintype.card_pos (α := Fq)), Nat.cast_one, Nat.card_eq_fintype_card]
    rw [← hcard_Fqx, Finset.mul_sum]; symm
    rw [← Fintype.sum_equiv (Equiv.sigmaFiberEquiv Φ)
        (fun p ↦ heckeDivisorValue hK ξ (Φ p.2.1).1)
        (fun f ↦ heckeDivisorValue hK ξ (Φ f).1) (fun _ ↦ rfl),
      Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun E _ ↦ ?_
    have hconst : ∑ f : {f : goodF // Φ f = E}, heckeDivisorValue hK ξ (Φ f.1).1 =
        ∑ _f : {f : goodF // Φ f = E}, heckeDivisorValue hK ξ E.1 :=
      Finset.sum_congr rfl fun f _ ↦ by rw [f.2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul]; congr 1
    obtain ⟨f₀, _, hfib⟩ := hΦ_fiber E
    let constUnit (P : S) (a : Fqˣ) : (R P.1)ˣ :=
      ((isUnit_mk_integers_quot_iff P.1 (hm P) ⟨algebraMap Fq K a,
        P.1.mem_integers_iff.mpr (place_valuation_algebraMap P.1 a.ne_zero).le⟩).mpr
        (place_valuation_algebraMap P.1 a.ne_zero)).unit
    have hsmul_good (a : Fqˣ) (P : S) : IsUnit (ramifiedEvalMap hK ξ S (rep c) (a.1 • f₀.1) P) := by
      rw [map_smul, Pi.smul_apply]
      have hsm : a.1 • ramifiedEvalMap hK ξ S (rep c) f₀.1 P =
          (constUnit P a : R P.1) * ramifiedEvalMap hK ξ S (rep c) f₀.1 P := by
        rw [Algebra.smul_def]; rfl
      rw [hsm]; exact (constUnit P a).isUnit.mul (f₀.2 P)
    have hsmul_val (a : Fqˣ) : ((a.1 • f₀.1 : riemannRochSpace (rep c).1) : K) =
        algebraMap Fq K a * (f₀.1 : K) := Algebra.smul_def a.1 (f₀.1 : K)
    let eA : Fqˣ ≃ {f : goodF // Φ f = E} :=
      { toFun := fun a ↦ ⟨⟨a.1 • f₀.1, hsmul_good a⟩, (hfib _).mpr ⟨a, hsmul_val a⟩⟩
        invFun := fun f ↦ ((hfib f.1).mp f.2).choose
        left_inv := fun a ↦ Units.ext <| by
          have h :=
            ((hfib ⟨a.1 • f₀.1, hsmul_good a⟩).mp ((hfib _).mpr ⟨a, hsmul_val a⟩)).choose_spec
          have h' : algebraMap Fq K a * (f₀.1 : K) =
              algebraMap Fq K (((hfib ⟨a.1 • f₀.1, hsmul_good a⟩).mp
                ((hfib _).mpr ⟨a, hsmul_val a⟩)).choose) * (f₀.1 : K) :=
            (hsmul_val a).symm.trans h
          exact (algebraMap Fq K).injective (mul_right_cancel₀ (hgoodF_ne f₀) h'.symm)
        right_inv := fun f ↦ Subtype.ext (Subtype.ext (Subtype.ext <| by
          rw [hsmul_val]; exact ((hfib f.1).mp f.2).choose_spec.symm)) }
    exact_mod_cast (Fintype.card_congr eA).symm
  rw [hq_sub_eq]
  have hval_good (f : goodF) : heckeDivisorValue hK ξ (Φ f).1 =
      ((∏ P ∈ (rep c).1.support,
        (let _ := isNonarchimedeanLocalField_completion hK P
         localComponent ξ P (exists_isUniformizer P.Completion).choose) ^
          (rep c).1.coeff P : Circle) : ℂ) *
      ∏ P : S, ((χ P (f.2 P).unit : Circle) : ℂ) := by
    rw [heckeDivisorValue_principal_add hK hξ S hS_iff (rep c) (Units.mk0 (f.1 : K) (hgoodF_ne f))
      (Φ f).2.1 (hgoodF_val f)]
    rfl
  simp_rw [hval_good, ← Finset.mul_sum, mul_assoc]; congr 1
  have hker_card : (Fintype.card (LinearMap.ker (ramifiedEvalMap hK ξ S (rep c))) : ℂ) =
      (Nat.card Fq : ℂ) ^ Divisor.dim ((rep c).1 - conductorDivisor hK ξ) := by
    rw [Module.card_eq_pow_finrank (K := Fq), finrank_ker_ramifiedEvalMap hK hξ S hS_iff (rep c),
      Nat.card_eq_fintype_card]
    push_cast; rfl
  let toU : goodF → ∀ P : S, (R P.1)ˣ := fun f P ↦ (f.2 P).unit
  rw [← Fintype.sum_equiv (Equiv.sigmaFiberEquiv toU)
      (fun p ↦ ∏ P : S, ((χ P (toU p.2.1 P) : Circle) : ℂ))
      (fun f ↦ ∏ P : S, ((χ P (f.2 P).unit : Circle) : ℂ)) (fun _ ↦ rfl),
    Fintype.sum_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hconst : ∑ f : {f : goodF // toU f = u}, ∏ P : S, ((χ P (toU f.1 P) : Circle) : ℂ) =
      ∑ _f : {f : goodF // toU f = u}, ∏ P : S, ((χ P (u P) : Circle) : ℂ) :=
    Finset.sum_congr rfl fun f _ ↦ by rw [f.2]
  rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  split_ifs with hmem
  · obtain ⟨f₀, hf₀⟩ := hmem
    let eK : LinearMap.ker (ramifiedEvalMap hK ξ S (rep c)) ≃ {f : goodF // toU f = u} :=
      { toFun := fun v ↦
          ⟨⟨f₀ + v.1, fun P ↦ by
              rw [map_add, LinearMap.mem_ker.mp v.2, add_zero, hf₀]; exact (u P).isUnit⟩,
            funext fun P ↦ Units.ext <| by
              change ramifiedEvalMap hK ξ S (rep c) (f₀ + v.1) P = (u P : R P.1)
              rw [map_add, LinearMap.mem_ker.mp v.2, add_zero, hf₀]⟩
        invFun := fun f ↦
          ⟨f.1.1 - f₀, by
            rw [LinearMap.mem_ker, map_sub, hf₀, sub_eq_zero]
            funext P; exact congrArg (fun g : ∀ P : S, (R P.1)ˣ ↦ (g P : R P.1)) f.2⟩
        left_inv := fun v ↦ Subtype.ext (add_sub_cancel_left f₀ v.1)
        right_inv := fun f ↦ Subtype.ext (Subtype.ext (add_sub_cancel f₀ f.1.1)) }
    rw [← Fintype.card_congr eK, hker_card]
  · have _ : IsEmpty {f : goodF // toU f = u} := ⟨fun f ↦ hmem ⟨f.1.1, funext fun P ↦
      congrArg (fun g : ∀ P : S, (R P.1)ˣ ↦ (g P : R P.1)) f.2⟩⟩
    rw [Fintype.card_eq_zero]; simp

/-- Ramified polynomiality and top-degree leading coefficient norm: if
$\mathrm{supp}\,\mathfrak{m}(\xi) \ne \emptyset$, then $0 \le 2g - 2 + \deg \mathfrak{m}(\xi)$,
$a_n(\xi) = 0$ for all $n > 2g - 2 + \deg \mathfrak{m}(\xi)$, and
$\|a_N(\xi)\|^2 = q^N$. -/
private lemma heckeLSeriesCoeff_ramified (hK : IsFunctionField Fq K)
    (hex : IsIntegrallyClosedIn Fq K) {ξ : FunctionFieldIdeleGroup Fq K →* Circle}
    (hξ : IsIdelicHeckeChar hK ξ) (hS_ne : (conductorDivisor hK ξ).support.Nonempty) :
    0 ≤ 2 * (genus Fq K : ℤ) - 2 + Divisor.degree (conductorDivisor hK ξ) ∧
    (∀ n : ℕ, 2 * (genus Fq K : ℤ) - 2 + Divisor.degree (conductorDivisor hK ξ) < (n : ℤ) →
      heckeLSeriesCoeff hK ξ n = 0) ∧
    ‖heckeLSeriesCoeff hK ξ (heckeLDegree hK ξ)‖ ^ 2 =
      (Nat.card Fq : ℝ) ^ (heckeLDegree hK ξ) := by
  classical
  let m : Place Fq K → ℕ := localConductorExp hK ξ
  let S : Finset (Place Fq K) := (finite_ramifiedPlaces hK hξ.continuous).toFinset
  have hS_iff (P : Place Fq K) : P ∈ S ↔ m P ≠ 0 := by simp [S, m]
  have hm : ∀ P ∈ S, 1 ≤ m P := fun P hP ↦ Nat.pos_of_ne_zero ((hS_iff P).mp hP)
  have hS_ne' : S.Nonempty := by
    obtain ⟨P, hP⟩ := hS_ne
    refine ⟨P, (hS_iff P).mpr ?_⟩
    have hc := WeilDivisor.mem_support_iff.mp hP
    rw [coeff_conductorDivisor hK hξ.continuous P] at hc; exact_mod_cast hc
  let M : Divisor Fq K := conductorDivisor hK ξ
  have hdegM_eq : Divisor.degree M = ∑ P ∈ S, (m P : ℤ) * (P.degree : ℤ) :=
    degree_conductorDivisor hK hξ.continuous fun P hPn ↦ by
      by_contra hne; exact hPn ((hS_iff P).mpr hne)
  have hdegM_pos : 1 ≤ Divisor.degree M := by
    obtain ⟨P₀, hP₀⟩ := hS_ne'
    have h1 : (1 : ℤ) ≤ (m P₀ : ℤ) * (P₀.degree : ℤ) := by
      have := hm P₀ hP₀; have := P₀.one_le_degree_of_isFunctionField hK; nlinarith
    rw [hdegM_eq]
    exact h1.trans (Finset.single_le_sum (f := fun P : Place Fq K ↦ (m P : ℤ) * (P.degree : ℤ))
      (fun P _ ↦ by positivity) hP₀)
  let R (P : Place Fq K) : Type _ := P.integers ⧸ (IsLocalRing.maximalIdeal P.integers ^ m P)
  let Q : Type _ := ∀ P : S, R P.1
  have hR_fin (P : S) : Finite (R P.1) := (card_integers_quot_pow hK P.1 (m P.1)).1
  have hR_card (P : S) : Nat.card (R P.1) = Nat.card Fq ^ (m P.1 * P.1.degree) :=
    (card_integers_quot_pow hK P.1 (m P.1)).2
  let χ (P : S) : (R P.1)ˣ →* Circle := localModChar hK hξ P.1 (hm P.1 P.2)
  let constUnit (P : S) (c : Fqˣ) : (R P.1)ˣ :=
    ((isUnit_mk_integers_quot_iff P.1 (hm P.1 P.2) ⟨algebraMap Fq K c,
      P.1.mem_integers_iff.mpr (place_valuation_algebraMap P.1 c.ne_zero).le⟩).mpr
      (place_valuation_algebraMap P.1 c.ne_zero)).unit
  have hχ_prod_const (c : Fqˣ) : ∏ P : S, χ P (constUnit P c) = 1 :=
    prod_localModChar_const hK hξ S hS_iff c
  have hN_nonneg : 0 ≤ 2 * (genus Fq K : ℤ) - 2 + Divisor.degree M := by
    by_contra hlt
    have hdegM1 : Divisor.degree M = 1 := by omega
    obtain ⟨P₀, hP₀⟩ := hS_ne'
    have hS_sing : S = {P₀} := by
      ext P; simp only [Finset.mem_singleton]
      refine ⟨fun hP ↦ ?_, fun h ↦ h ▸ hP₀⟩
      by_contra hne
      have hsub : ({P, P₀} : Finset _) ⊆ S := by
        intro Q hQ; simp only [Finset.mem_insert, Finset.mem_singleton] at hQ
        rcases hQ with rfl | rfl <;> assumption
      have h1 : (1 : ℤ) ≤ (m P : ℤ) * (P.degree : ℤ) := by
        have := hm P hP; have := P.one_le_degree_of_isFunctionField hK; nlinarith
      have h2 : (1 : ℤ) ≤ (m P₀ : ℤ) * (P₀.degree : ℤ) := by
        have := hm P₀ hP₀; have := P₀.one_le_degree_of_isFunctionField hK; nlinarith
      have hsum2 : (2 : ℤ) ≤ Divisor.degree M := by
        rw [hdegM_eq]
        calc (2 : ℤ) ≤ (m P : ℤ) * (P.degree : ℤ) + (m P₀ : ℤ) * (P₀.degree : ℤ) := by omega
          _ = ∑ Q ∈ ({P, P₀} : Finset _), (m Q : ℤ) * (Q.degree : ℤ) := by rw [Finset.sum_pair hne]
          _ ≤ ∑ Q ∈ S, (m Q : ℤ) * (Q.degree : ℤ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      linarith
    have hm1_d1 : m P₀ * P₀.degree = 1 := by
      rw [hS_sing, Finset.sum_singleton] at hdegM_eq
      exact_mod_cast (show ((m P₀ * P₀.degree : ℕ) : ℤ) = 1 by push_cast; linarith)
    have hcardR : Nat.card (R P₀) = Nat.card Fq := by rw [hR_card ⟨P₀, hP₀⟩, hm1_d1, pow_one]
    have _ : Finite (R P₀) := hR_fin ⟨P₀, hP₀⟩
    have _ : Nontrivial (R P₀) := Finite.one_lt_card_iff_nontrivial.mp
      (by rw [hcardR]; exact Finite.one_lt_card (α := Fq))
    let ι : Fq →+* R P₀ := (Ideal.Quotient.mk _).comp
      ((algebraMap Fq K).codRestrict P₀.integers.toSubring fun c ↦ by
        rcases eq_or_ne c 0 with rfl | hc
        · simp
        · exact P₀.mem_integers_iff.mpr (place_valuation_algebraMap P₀ hc).le)
    let _ : Fintype Fq := Fintype.ofFinite Fq
    let _ : Fintype (R P₀) := Fintype.ofFinite _
    have hι_surj : Function.Surjective ι :=
      ((Fintype.bijective_iff_injective_and_card ι).mpr
        ⟨ι.injective, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcardR]⟩).2
    obtain ⟨w, _, hw_ne⟩ := localModChar_primitive hK hξ P₀ (hm P₀ hP₀) 0 (by simp)
    obtain ⟨c, hc⟩ := hι_surj w.1
    have hc0 : c ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hc; exact w.ne_zero hc.symm
    have hprod1 := hχ_prod_const (Units.mk0 c hc0)
    have hsing : ∏ P : S, χ P (constUnit P (Units.mk0 c hc0)) = χ ⟨P₀, hP₀⟩ w := by
      rw [Finset.prod_eq_single (⟨P₀, hP₀⟩ : S)
        (fun P _ hne ↦ absurd (Subtype.ext (Finset.mem_singleton.mp (hS_sing ▸ P.2))) hne)
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      congr 1; exact Units.ext hc
    exact hw_ne (hsing.symm.trans hprod1)
  have _ (P : S) : Finite (R P.1) := hR_fin P
  let _ (P : S) : Fintype (R P.1) := Fintype.ofFinite _
  let _ : Fintype (∀ P : S, (R P.1)ˣ) := Pi.instFintype
  let _ : Fintype Fq := Fintype.ofFinite Fq
  let _ : Fintype Fqˣ := Fintype.ofFinite Fqˣ
  have hsum_Q_zero :
      ∑ u : ∀ P : S, (R P.1)ˣ, ∏ P : S, ((χ P (u P) : Circle) : ℂ) = 0 := by
    rw [← Fintype.prod_sum (fun (P : S) (u : (R P.1)ˣ) ↦ ((χ P u : Circle) : ℂ))]
    obtain ⟨P₀, hP₀⟩ := hS_ne'
    refine Finset.prod_eq_zero (Finset.mem_univ (⟨P₀, hP₀⟩ : S)) ?_
    let _ : Fintype (R P₀) := inferInstanceAs (Fintype (R (⟨P₀, hP₀⟩ : S).1))
    have _ : Nontrivial (R P₀) := Finite.one_lt_card_iff_nontrivial.mp <| by
      rw [hR_card ⟨P₀, hP₀⟩]
      exact one_lt_pow₀ (Finite.one_lt_card (α := Fq))
        (mul_pos (hm P₀ hP₀) (P₀.one_le_degree_of_isFunctionField hK)).ne'
    obtain ⟨w, _, hw_ne⟩ := localModChar_primitive hK hξ P₀ (hm P₀ hP₀) 0 (by simp)
    have hmul : ((χ ⟨P₀, hP₀⟩ w : Circle) : ℂ) * ∑ u : (R P₀)ˣ, ((χ ⟨P₀, hP₀⟩ u : Circle) : ℂ) =
        ∑ u : (R P₀)ˣ, ((χ ⟨P₀, hP₀⟩ u : Circle) : ℂ) := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.mulLeft w) _ _ fun u ↦ ?_
      change ((χ ⟨P₀, hP₀⟩ w : Circle) : ℂ) * ((χ ⟨P₀, hP₀⟩ u : Circle) : ℂ) =
        ((χ ⟨P₀, hP₀⟩ (w * u) : Circle) : ℂ)
      rw [map_mul, Circle.coe_mul]
    have hz : (((χ ⟨P₀, hP₀⟩ w : Circle) : ℂ) - 1) *
        ∑ u : (R P₀)ˣ, ((χ ⟨P₀, hP₀⟩ u : Circle) : ℂ) = 0 := by
      rw [sub_mul, one_mul, hmul, sub_self]
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr fun h ↦ hw_ne (Subtype.ext h))
  have hQ_finrank : (Module.finrank Fq Q : ℤ) = Divisor.degree M := by
    have _ (P : S) : FiniteDimensional Fq (R P.1) := Module.Finite.of_finite
    rw [Module.finrank_pi_fintype, Nat.cast_sum, hdegM_eq, ← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    have hcard := hR_card P
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Module.card_eq_pow_finrank (K := Fq) (V := R P.1)] at hcard
    rw [Nat.pow_right_injective (Fintype.one_lt_card (α := Fq)) hcard, Nat.cast_mul]
  have hq1_ne : (Nat.card Fq : ℂ) - 1 ≠ 0 := by
    have hlt : (1 : ℝ) < (Nat.card Fq : ℝ) := by exact_mod_cast Finite.one_lt_card (α := Fq)
    intro h0
    have hre := congrArg Complex.re h0
    simp only [Complex.sub_re, Complex.natCast_re, Complex.one_re, Complex.zero_re] at hre
    linarith
  have hM_deg : Divisor.degree (conductorDivisor hK ξ) = Divisor.degree M := rfl
  let hdec : DecidablePred fun (p : divAway S × (∀ P : S, R P.1)) ↦
      p.2 ∈ LinearMap.range (ramifiedEvalMap hK ξ S p.1) := Classical.decPred _
  let _ := hdec
  refine ⟨hN_nonneg, fun n hn ↦ ?_, ?_⟩
  · have _ := Divisor.finite_degreeClass_eq hK (n : ℤ)
    let _ := Fintype.ofFinite {c : (Place.orderSystem hK).ClassGroup //
      Divisor.degreeClass hK c = (n : ℤ)}
    have hcs := heckeLSeriesCoeff_ramified_class_sum hK hex hξ S hS_iff hS_ne' n hdec
    dsimp only at hcs
    obtain ⟨rep, hrep, hmul⟩ := hcs
    have h_zero (c : {c : (Place.orderSystem hK).ClassGroup //
        Divisor.degreeClass hK c = (n : ℤ)}) :
        ((∏ P ∈ (rep c).1.support,
          (let _ := isNonarchimedeanLocalField_completion hK P
           localComponent ξ P (exists_isUniformizer P.Completion).choose) ^
            (rep c).1.coeff P : Circle) : ℂ) *
          (Nat.card Fq : ℂ) ^ Divisor.dim ((rep c).1 - conductorDivisor hK ξ) *
          (∑ u : ∀ P : S, (R P.1)ˣ,
            if ((rep c), (fun P : S ↦ (u P : R P.1))) ∈
                {p : divAway S × _ | p.2 ∈ LinearMap.range (ramifiedEvalMap hK ξ S p.1)} then
              ∏ P : S, ((χ P (u P) : Circle) : ℂ)
            else 0) = 0 := by
      have _ : FiniteDimensional Fq Q := by
        have _ : Finite Q := inferInstance; exact Module.Finite.of_finite
      have _ : FiniteDimensional Fq (riemannRochSpace (rep c).1) :=
        finiteDimensional_riemannRochSpace hK _
      have hdegD : Divisor.degree (rep c).1 = (n : ℤ) := by
        rw [← Divisor.degreeClass_divisorClass hK (rep c).1, hrep c, c.2]
      have hdim1 :=
        Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree hK hex
          (D := (rep c).1) (by rw [hdegD]; omega)
      have hdim2 :=
        Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree hK hex
          (D := (rep c).1 - conductorDivisor hK ξ) (by rw [Divisor.degree_sub, hdegD]; omega)
      have hrng_top : LinearMap.range (ramifiedEvalMap hK ξ S (rep c)) = ⊤ :=
        Submodule.eq_top_of_finrank_eq <| by
          have hrn := LinearMap.finrank_range_add_finrank_ker (ramifiedEvalMap hK ξ S (rep c))
          rw [finrank_ker_ramifiedEvalMap hK hξ S hS_iff (rep c), ← Divisor.dim_def] at hrn
          rw [Divisor.degree_sub, hdegD] at hdim2; rw [hdegD] at hdim1
          change _ = Module.finrank Fq Q
          omega
      have hite_top : ∀ u : ∀ P : S, (R P.1)ˣ,
          (if ((rep c), (fun P : S ↦ (u P : R P.1))) ∈
              {p : divAway S × _ | p.2 ∈ LinearMap.range (ramifiedEvalMap hK ξ S p.1)} then
            ∏ P : S, ((χ P (u P) : Circle) : ℂ)
          else 0) = ∏ P : S, ((χ P (u P) : Circle) : ℂ) := fun u ↦
        ite_eq_left (Set.mem_ofPred_eq.mpr (by rw [hrng_top]; trivial))
      simp_rw [hite_top, hsum_Q_zero, mul_zero]
    rw [Finset.sum_eq_zero fun c _ ↦ h_zero c] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left hq1_ne
  · set N := heckeLDegree hK ξ
    have hNz : (N : ℤ) = 2 * (genus Fq K : ℤ) - 2 + Divisor.degree M :=
      Int.toNat_of_nonneg hN_nonneg
    have _ := Divisor.finite_degreeClass_eq hK (N : ℤ)
    let _ := Fintype.ofFinite {c : (Place.orderSystem hK).ClassGroup //
      Divisor.degreeClass hK c = (N : ℤ)}
    have hcs := heckeLSeriesCoeff_ramified_class_sum hK hex hξ S hS_iff hS_ne' N hdec
    dsimp only at hcs
    obtain ⟨rep, hrep, hmul⟩ := hcs
    have _ : FiniteDimensional Fq Q := by
      have _ : Finite Q := inferInstance; exact Module.Finite.of_finite
    let c₀ : {c : (Place.orderSystem hK).ClassGroup // Divisor.degreeClass hK c = (N : ℤ)} :=
      ⟨canonicalClass hK hex + (Place.orderSystem hK).divisorClass M, by
        rw [map_add, degreeClass_canonicalClass hK hex, Divisor.degreeClass_divisorClass, hNz]⟩
    have hvanish_ne (c : {c : (Place.orderSystem hK).ClassGroup //
        Divisor.degreeClass hK c = (N : ℤ)}) (hcne : c ≠ c₀) :
        (∑ u : ∀ P : S, (R P.1)ˣ,
          if ((rep c), (fun P : S ↦ (u P : R P.1))) ∈
              {p : divAway S × _ | p.2 ∈ LinearMap.range (ramifiedEvalMap hK ξ S p.1)} then
            ∏ P : S, ((χ P (u P) : Circle) : ℂ)
          else 0) = 0 := by
      have _ : FiniteDimensional Fq (riemannRochSpace (rep c).1) :=
        finiteDimensional_riemannRochSpace hK _
      have hdegD : Divisor.degree (rep c).1 = (N : ℤ) := by
        rw [← Divisor.degreeClass_divisorClass hK (rep c).1, hrep c, c.2]
      have hdim1 :=
        Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree hK hex
          (D := (rep c).1) (by rw [hdegD, hNz]; omega)
      obtain ⟨W, hWclass⟩ := (Place.orderSystem hK).divisorClass_surjective (canonicalClass hK hex)
      have hW := isRiemannRochDivisor_of_divisorClass_eq_canonicalClass hK hex hWclass
      have hRR := Divisor.isRiemannRochDivisor_iff.mp hW ((rep c).1 - conductorDivisor hK ξ)
      have hdim_W : Divisor.dim (W - ((rep c).1 - conductorDivisor hK ξ)) = 0 := by
        by_contra hne
        have hcl := divisorClass_eq_zero_of_deg_zero_dim_pos hK
          (D := W - ((rep c).1 - conductorDivisor hK ξ))
          (by rw [Divisor.degree_sub, Divisor.degree_sub, hW.degree_eq hK hex, hdegD, hNz]; omega)
          (by omega)
        rw [map_sub, map_sub, sub_eq_zero, hWclass, hrep c] at hcl
        exact hcne (Subtype.ext (eq_add_of_sub_eq hcl.symm))
      rw [hdim_W, Divisor.degree_sub, hdegD, hNz] at hRR
      have hrng_top : LinearMap.range (ramifiedEvalMap hK ξ S (rep c)) = ⊤ :=
        Submodule.eq_top_of_finrank_eq <| by
          have hrn := LinearMap.finrank_range_add_finrank_ker (ramifiedEvalMap hK ξ S (rep c))
          rw [finrank_ker_ramifiedEvalMap hK hξ S hS_iff (rep c), ← Divisor.dim_def] at hrn
          rw [hdegD, hNz] at hdim1
          change _ = Module.finrank Fq Q
          omega
      have hite_top : ∀ u : ∀ P : S, (R P.1)ˣ,
          (if ((rep c), (fun P : S ↦ (u P : R P.1))) ∈
              {p : divAway S × _ | p.2 ∈ LinearMap.range (ramifiedEvalMap hK ξ S p.1)} then
            ∏ P : S, ((χ P (u P) : Circle) : ℂ)
          else 0) = ∏ P : S, ((χ P (u P) : Circle) : ℂ) := fun u ↦
        ite_eq_left (Set.mem_ofPred_eq.mpr (by rw [hrng_top]; trivial))
      simp_rw [hite_top]; exact hsum_Q_zero
    rw [Finset.sum_eq_single c₀ (fun c _ hcne ↦ by rw [hvanish_ne c hcne, mul_zero])
      (fun h ↦ absurd (Finset.mem_univ c₀) h)] at hmul
    have _ : FiniteDimensional Fq (riemannRochSpace (rep c₀).1) :=
      finiteDimensional_riemannRochSpace hK _
    have hD₀_M_class : (Place.orderSystem hK).divisorClass ((rep c₀).1 - conductorDivisor hK ξ) =
        canonicalClass hK hex := by
      rw [map_sub, hrep c₀]; change canonicalClass hK hex + _ - _ = _; abel
    have hD₀_M_dim : Divisor.dim ((rep c₀).1 - conductorDivisor hK ξ) = genus Fq K :=
      (isRiemannRochDivisor_of_divisorClass_eq_canonicalClass hK hex hD₀_M_class).dim_eq hK hex
    have hdegD₀ : Divisor.degree (rep c₀).1 = (N : ℤ) := by
      rw [← Divisor.degreeClass_divisorClass hK (rep c₀).1, hrep c₀, c₀.2]
    have hD₀_dim :=
      Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree hK hex
        (D := (rep c₀).1) (by rw [hdegD₀, hNz]; omega)
    have hcodim1 :
        Module.finrank Fq (Q ⧸ LinearMap.range (ramifiedEvalMap hK ξ S (rep c₀))) = 1 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker (ramifiedEvalMap hK ξ S (rep c₀))
      have hquot : Module.finrank Fq (Q ⧸ LinearMap.range (ramifiedEvalMap hK ξ S (rep c₀))) +
          Module.finrank Fq (LinearMap.range (ramifiedEvalMap hK ξ S (rep c₀))) =
          Module.finrank Fq Q :=
        Submodule.finrank_quotient_add_finrank (LinearMap.range (ramifiedEvalMap hK ξ S (rep c₀)))
      rw [finrank_ker_ramifiedEvalMap hK hξ S hS_iff (rep c₀), hD₀_M_dim, ← Divisor.dim_def] at hrn
      rw [hdegD₀, hNz] at hD₀_dim
      omega
    let e1 : (Q ⧸ LinearMap.range (ramifiedEvalMap hK ξ S (rep c₀))) ≃ₗ[Fq] Fq :=
      LinearEquiv.ofFinrankEq (Q ⧸ LinearMap.range (ramifiedEvalMap hK ξ S (rep c₀))) Fq
        (by rw [hcodim1, Module.finrank_self])
    let lam : Q →ₗ[Fq] Fq :=
      e1.toLinearMap.comp (Submodule.mkQ (LinearMap.range (ramifiedEvalMap hK ξ S (rep c₀))))
    have hker_lam : LinearMap.ker lam = LinearMap.range (ramifiedEvalMap hK ξ S (rep c₀)) := by
      ext x
      rw [LinearMap.mem_ker]
      change e1 (Submodule.Quotient.mk x) = 0 ↔ _
      rw [LinearEquiv.map_eq_zero_iff, Submodule.Quotient.mk_eq_zero]
    let lamP (P : S) : R P.1 →ₗ[Fq] Fq := lam.comp (LinearMap.single Fq (fun Q : S ↦ R Q.1) P)
    have hlam_sum (x : Q) : lam x = ∑ P : S, lamP P (x P) := by
      have hx : x = ∑ P : S, LinearMap.single Fq (fun Q : S ↦ R Q.1) P (x P) := by
        ext P; rw [Finset.sum_apply, Finset.sum_eq_single P
          (fun Q _ hQP ↦ by simp [LinearMap.single_apply, Pi.single_eq_of_ne (Ne.symm hQP)])
          (fun h ↦ absurd (Finset.mem_univ P) h)]
        simp [LinearMap.single_apply]
      conv_lhs => rw [hx]
      rw [map_sum]; rfl
    have hlamP_nontriv (P₀ : S) :
        ∃ y : P₀.1.integers, (y : K) ∈ P₀.1.filtration ((m P₀.1 - 1 : ℕ) : ℤ) ∧
          lamP P₀ (Ideal.Quotient.mk _ y) ≠ 0 := by
      by_contra hvan; push Not at hvan
      let D₁ : Divisor Fq K := (rep c₀).1 - M + WeilDivisor.ofPoint P₀.1
      have hD₀_le_D₁ : (rep c₀).1 - M ≤ D₁ := fun P ↦ by
        change ((rep c₀).1 - M).coeff P ≤ D₁.coeff P; rw [WeilDivisor.coeff_add]
        have h0 : 0 ≤ (WeilDivisor.ofPoint P₀.1).coeff P := by
          by_cases hPP₀ : P = P₀.1
          · subst hPP₀; rw [WeilDivisor.coeff_ofPoint_self]; omega
          · rw [WeilDivisor.coeff_ofPoint_of_ne hPP₀]
        omega
      let ev₁ : riemannRochSpace D₁ →ₗ[Fq]
          (↥(P₀.1.filtration ((m P₀.1 - 1 : ℕ) : ℤ)) ⧸
            (P₀.1.filtration (m P₀.1)).submoduleOf (P₀.1.filtration ((m P₀.1 - 1 : ℕ) : ℤ))) :=
        { toFun := fun f ↦ Submodule.Quotient.mk ⟨(f : K), by
            have hf := (mem_riemannRochSpace_iff (D := D₁)).mp f.2 P₀.1
            rw [WeilDivisor.coeff_add, WeilDivisor.coeff_sub, (rep c₀).2 P₀.1 P₀.2,
              coeff_conductorDivisor hK hξ.continuous P₀.1, WeilDivisor.coeff_ofPoint_self] at hf
            have h1 := hm P₀.1 P₀.2
            have hdeg_eq : (0 : ℤ) - (m P₀.1 : ℤ) + 1 = -((m P₀.1 - 1 : ℕ) : ℤ) := by omega
            change P₀.1.valuation (f : K) ≤ WithZero.exp ((0 : ℤ) - (m P₀.1 : ℤ) + 1) at hf
            rw [hdeg_eq] at hf
            exact P₀.1.mem_filtration_iff.mpr hf⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      have hev₁_surj : Function.Surjective ev₁ := fun z ↦ by
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ z
        have hy_int : (y : K) ∈ P₀.1.integers :=
          P₀.1.mem_filtration_zero_iff.mp (P₀.1.filtration_antitone (Nat.cast_nonneg _) y.2)
        have hmem_ker : LinearMap.single Fq (fun Q : S ↦ R Q.1) P₀
            (Ideal.Quotient.mk _ ⟨(y : K), hy_int⟩) ∈ LinearMap.ker lam :=
          hvan ⟨(y : K), hy_int⟩ y.2
        rw [hker_lam] at hmem_ker; obtain ⟨f, hf⟩ := hmem_ker
        have hf_D₁ : (f : K) ∈ riemannRochSpace D₁ := by
          rw [mem_riemannRochSpace_iff]; intro P
          by_cases hPS : P ∈ S
          · have hq := congrFun hf ⟨P, hPS⟩
            by_cases hPP₀ : P = P₀.1
            · subst hPP₀
              rw [LinearMap.single_apply, Pi.single_eq_same] at hq
              change Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ _ at hq
              have hdiff := (P₀.1.mem_maximalIdeal_pow_iff_coe_mem_filtration _ _).mp
                (Ideal.Quotient.eq.mp hq)
              have hdiff' : (f : K) - (y : K) ∈ P₀.1.filtration (m P₀.1) := hdiff
              have hf_filt : (f : K) ∈ P₀.1.filtration ((m P₀.1 - 1 : ℕ) : ℤ) := by
                rw [show (f : K) = ((f : K) - (y : K)) + (y : K) by ring]
                exact (P₀.1.filtration _).add_mem (P₀.1.filtration_antitone (by omega) hdiff') y.2
              rw [WeilDivisor.coeff_add, WeilDivisor.coeff_sub, (rep c₀).2 P₀.1 hPS,
                coeff_conductorDivisor hK hξ.continuous P₀.1, WeilDivisor.coeff_ofPoint_self]
              have h1 := hm P₀.1 hPS
              have hdeg_eq : (0 : ℤ) - (m P₀.1 : ℤ) + 1 = -((m P₀.1 - 1 : ℕ) : ℤ) := by omega
              change P₀.1.valuation (f : K) ≤ WithZero.exp ((0 : ℤ) - (m P₀.1 : ℤ) + 1)
              rw [hdeg_eq]; exact P₀.1.mem_filtration_iff.mp hf_filt
            · rw [LinearMap.single_apply,
                Pi.single_eq_of_ne (fun h ↦ hPP₀ (congrArg Subtype.val h))] at hq
              change Ideal.Quotient.mk _ _ = 0 at hq
              rw [Ideal.Quotient.eq_zero_iff_mem,
                P.mem_maximalIdeal_pow_iff_coe_mem_filtration] at hq
              rw [WeilDivisor.coeff_add, WeilDivisor.coeff_sub, (rep c₀).2 P hPS,
                coeff_conductorDivisor hK hξ.continuous P, WeilDivisor.coeff_ofPoint_of_ne hPP₀,
                add_zero, zero_sub]
              exact P.mem_filtration_iff.mp hq
          · have hneP₀ : P ≠ P₀.1 := fun h ↦ hPS (h.symm ▸ P₀.2)
            rw [WeilDivisor.coeff_add, WeilDivisor.coeff_sub,
              coeff_conductorDivisor hK hξ.continuous P,
              show localConductorExp hK ξ P = 0 from
                by_contra fun hne ↦ hPS ((hS_iff P).mpr hne),
              Nat.cast_zero, sub_zero, WeilDivisor.coeff_ofPoint_of_ne hneP₀, add_zero]
            exact mem_riemannRochSpace_iff.mp f.2 P
        refine ⟨⟨(f : K), hf_D₁⟩, ?_⟩
        change Submodule.Quotient.mk _ = Submodule.Quotient.mk _; rw [Submodule.Quotient.eq]
        have hq := congrFun hf P₀; rw [LinearMap.single_apply, Pi.single_eq_same] at hq
        exact (P₀.1.mem_maximalIdeal_pow_iff_coe_mem_filtration _ _).mp (Ideal.Quotient.eq.mp hq)
      have hker_ev₁ : LinearMap.ker ev₁ =
          (riemannRochSpace ((rep c₀).1 - M)).submoduleOf (riemannRochSpace D₁) := by
        ext f
        rw [LinearMap.mem_ker]
        change ev₁ f = 0 ↔ (f : K) ∈ riemannRochSpace ((rep c₀).1 - M)
        rw [mem_riemannRochSpace_iff]
        constructor
        · intro hfev P
          by_cases hPP₀ : P = P₀.1
          · subst hPP₀
            change Submodule.Quotient.mk _ = 0 at hfev; rw [Submodule.Quotient.mk_eq_zero] at hfev
            rw [WeilDivisor.coeff_sub, (rep c₀).2 P₀.1 P₀.2,
              coeff_conductorDivisor hK hξ.continuous P₀.1, zero_sub]
            exact P₀.1.mem_filtration_iff.mp hfev
          · have hP := mem_riemannRochSpace_iff.mp f.2 P
            rw [WeilDivisor.coeff_add, WeilDivisor.coeff_ofPoint_of_ne hPP₀, add_zero] at hP
            exact hP
        · intro hf; change Submodule.Quotient.mk _ = 0; rw [Submodule.Quotient.mk_eq_zero]
          have hP := hf P₀.1
          rw [WeilDivisor.coeff_sub, (rep c₀).2 P₀.1 P₀.2,
            coeff_conductorDivisor hK hξ.continuous P₀.1, zero_sub] at hP
          exact P₀.1.mem_filtration_iff.mpr hP
      have _ : FiniteDimensional Fq (riemannRochSpace D₁) :=
        finiteDimensional_riemannRochSpace hK D₁
      have _ : FiniteDimensional Fq (riemannRochSpace ((rep c₀).1 - M)) :=
        finiteDimensional_riemannRochSpace hK _
      have _ : Module.Finite Fq P₀.1.ResidueField := P₀.1.finiteDimensional_residueField hK
      have _ : FiniteDimensional Fq
          (↥(P₀.1.filtration ((m P₀.1 - 1 : ℕ) : ℤ)) ⧸
            (P₀.1.filtration (m P₀.1)).submoduleOf (P₀.1.filtration ((m P₀.1 - 1 : ℕ) : ℤ))) :=
        Place.finiteDimensional_quotient_filtration P₀.1 _ _
      have hrn := LinearMap.finrank_range_add_finrank_ker ev₁
      rw [LinearMap.range_eq_top.mpr hev₁_surj, finrank_top, hker_ev₁,
        (Submodule.submoduleOfEquivOfLe (riemannRochSpace_mono hD₀_le_D₁)).finrank_eq,
        ← Divisor.dim_def, ← Divisor.dim_def, hD₀_M_dim] at hrn
      have hquot_fr : Module.finrank Fq
          (↥(P₀.1.filtration ((m P₀.1 - 1 : ℕ) : ℤ)) ⧸
            (P₀.1.filtration (m P₀.1)).submoduleOf (P₀.1.filtration ((m P₀.1 - 1 : ℕ) : ℤ))) =
          P₀.1.degree := by
        have h := Place.finrank_quotient_filtration_add P₀.1 ((m P₀.1 - 1 : ℕ) : ℤ) 1
        have h1eq : ((m P₀.1 - 1 : ℕ) : ℤ) + ((1 : ℕ) : ℤ) = (m P₀.1 : ℤ) := by
          have := hm P₀.1 P₀.2; omega
        rw [one_mul, h1eq] at h
        exact h
      have hdegD₁ : Divisor.degree D₁ = 2 * (genus Fq K : ℤ) - 2 + (P₀.1.degree : ℤ) := by
        rw [map_add, Divisor.degree_sub, hdegD₀, hNz, Divisor.degree_ofPoint]; omega
      have hdimD₁ :=
        Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree hK hex
          (D := D₁) (by rw [hdegD₁]; have := P₀.1.one_le_degree_of_isFunctionField hK; omega)
      rw [hquot_fr] at hrn; rw [hdegD₁] at hdimD₁; omega
    let ψ₀ : AddChar Fq ℂ := AddChar.FiniteField.primitiveChar_to_Complex Fq
    have hψ₀_prim : ψ₀.IsPrimitive := AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive Fq
    have hψ₀_ex_ne : ∃ z : Fq, ψ₀ z ≠ 1 := by
      by_contra h; push Not at h
      have h1 : ψ₀.mulShift 1 ≠ 1 := hψ₀_prim one_ne_zero
      apply h1; ext a; simp [h]
    have hψ₀_norm (a : Fq) : ‖ψ₀ a‖ = 1 := by
      have hp : ringChar Fq ≠ 0 := CharP.ringChar_ne_zero_of_finite Fq
      have hpow : ψ₀ a ^ ringChar Fq = 1 := by
        rw [← AddChar.map_nsmul_eq_pow]
        have h0 : (ringChar Fq : Fq) = 0 := CharP.cast_eq_zero Fq (ringChar Fq)
        rw [nsmul_eq_mul, h0, zero_mul, AddChar.map_zero_eq_one]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hp).mp (by rw [← norm_pow, hpow, norm_one])
    have hψ₀_ind (x : Fq) : (∑ t : Fq, ψ₀ (t * x)) = if x = 0 then (Nat.card Fq : ℂ) else 0 := by
      split_ifs with hx
      · subst hx; simp [Nat.card_eq_fintype_card]
      · obtain ⟨z, hz⟩ := hψ₀_ex_ne
        have ht₀ : ψ₀ ((z * x⁻¹) * x) ≠ 1 := by rwa [mul_assoc, inv_mul_cancel₀ hx, mul_one]
        have hsh : ψ₀ ((z * x⁻¹) * x) * ∑ t : Fq, ψ₀ (t * x) = ∑ t : Fq, ψ₀ (t * x) := by
          rw [Finset.mul_sum]
          refine Fintype.sum_equiv (Equiv.addLeft (z * x⁻¹)) _ _ fun t ↦ ?_
          change ψ₀ ((z * x⁻¹) * x) * ψ₀ (t * x) = ψ₀ ((z * x⁻¹ + t) * x)
          rw [add_mul, AddChar.map_add_eq_mul]
        have hz0 : (ψ₀ ((z * x⁻¹) * x) - 1) * ∑ t : Fq, ψ₀ (t * x) = 0 := by
          rw [sub_mul, one_mul, hsh, sub_self]
        exact (mul_eq_zero.mp hz0).resolve_left (sub_ne_zero.mpr ht₀)
    let ψP (P : S) : AddChar (R P.1) ℂ := ψ₀.compAddMonoidHom (lamP P).toAddMonoidHom
    have hψP_prim (P : S) : ∀ a : R P.1, a ≠ 0 → ∃ y : R P.1, ψP P (a * y) ≠ 1 := fun a ha ↦ by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
      have hx_not : x ∉ IsLocalRing.maximalIdeal P.1.integers ^ m P.1 :=
        fun h ↦ ha (Ideal.Quotient.eq_zero_iff_mem.mpr h)
      have hx0 : (x : K) ≠ 0 := fun h0 ↦ hx_not (by
        rw [P.1.mem_maximalIdeal_pow_iff_coe_mem_filtration, h0]; exact Submodule.zero_mem _)
      have hord_lt : P.1.ord (x : K) < (m P.1 : ℤ) := by
        by_contra hge
        exact hx_not ((P.1.mem_maximalIdeal_pow_iff_coe_mem_filtration _ _).mpr
          ((P.1.mem_filtration_iff_le_ord hx0).mpr (by omega)))
      obtain ⟨y₀, hy₀_filt, hy₀_lam⟩ := hlamP_nontriv P
      have hy₀0 : (y₀ : K) ≠ 0 := fun h0 ↦ hy₀_lam (by
        have hyz : y₀ = 0 := Subtype.ext h0; rw [hyz, map_zero, map_zero])
      have hy₀_ord : ((m P.1 - 1 : ℕ) : ℤ) ≤ P.1.ord (y₀ : K) :=
        (P.1.mem_filtration_iff_le_ord hy₀0).mp hy₀_filt
      have hz_int : (y₀ : K) / (x : K) ∈ P.1.integers := by
        rw [P.1.mem_integers_iff_ord_nonneg, P.1.ord_div hy₀0 hx0]; omega
      obtain ⟨z, hz⟩ := hψ₀_ex_ne
      let c : Fq := z * (lamP P (Ideal.Quotient.mk _ y₀))⁻¹
      refine ⟨c • Ideal.Quotient.mk _ ⟨(y₀ : K) / (x : K), hz_int⟩, ?_⟩
      change ψ₀ (lamP P (Ideal.Quotient.mk _ x *
        (c • Ideal.Quotient.mk _ ⟨(y₀ : K) / (x : K), hz_int⟩))) ≠ 1
      have hprod_eq : Ideal.Quotient.mk (IsLocalRing.maximalIdeal P.1.integers ^ m P.1) x *
          Ideal.Quotient.mk _ ⟨(y₀ : K) / (x : K), hz_int⟩ = Ideal.Quotient.mk _ y₀ := by
        rw [← map_mul]; congr 1; exact Subtype.ext (mul_div_cancel₀ _ hx0)
      rw [mul_smul_comm, hprod_eq, map_smul, smul_eq_mul]
      dsimp only [c]; rwa [mul_assoc, inv_mul_cancel₀ hy₀_lam, mul_one]
    have hker_sum_eq :
        (Nat.card Fq : ℂ) * ∑ u : ∀ P : S, (R P.1)ˣ,
          (if ((rep c₀), (fun P : S ↦ (u P : R P.1))) ∈
              {p : divAway S × _ | p.2 ∈ LinearMap.range (ramifiedEvalMap hK ξ S p.1)} then
            ∏ P : S, ((χ P (u P) : Circle) : ℂ)
          else 0) =
        ((Nat.card Fq : ℂ) - 1) *
          ∏ P : S, ∑ u : (R P.1)ˣ, ((χ P u : Circle) : ℂ) * ψP P (u : R P.1) := by
      have hstep1 : (Nat.card Fq : ℂ) * ∑ u : ∀ P : S, (R P.1)ˣ,
            (if ((rep c₀), (fun P : S ↦ (u P : R P.1))) ∈
                {p : divAway S × _ | p.2 ∈ LinearMap.range (ramifiedEvalMap hK ξ S p.1)} then
              ∏ P : S, ((χ P (u P) : Circle) : ℂ)
            else 0) =
          ∑ t : Fq, ∑ u : ∀ P : S, (R P.1)ˣ,
            (∏ P : S, ((χ P (u P) : Circle) : ℂ)) * ψ₀ (t * lam (fun P : S ↦ (u P : R P.1))) := by
        rw [Finset.mul_sum, Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [← Finset.mul_sum, hψ₀_ind]
        have hiff : ((rep c₀), (fun P : S ↦ (u P : R P.1))) ∈
              {p : divAway S × _ | p.2 ∈ LinearMap.range (ramifiedEvalMap hK ξ S p.1)} ↔
            lam (fun P : S ↦ (u P : R P.1)) = 0 := by
          rw [Set.mem_ofPred_eq, ← hker_lam, LinearMap.mem_ker]
        by_cases hmem : lam (fun P : S ↦ (u P : R P.1)) = 0
        · rw [ite_eq_left (hiff.mpr hmem), ite_eq_left hmem]; ring
        · rw [ite_eq_right (fun h ↦ hmem (hiff.mp h)), ite_eq_right hmem]; ring
      rw [hstep1, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fq))]
      have h0 : ∑ u : ∀ P : S, (R P.1)ˣ,
          (∏ P : S, ((χ P (u P) : Circle) : ℂ)) * ψ₀ (0 * lam (fun P : S ↦ (u P : R P.1))) = 0 := by
        have h1 : ∀ u : ∀ P : S, (R P.1)ˣ,
            (∏ P : S, ((χ P (u P) : Circle) : ℂ)) * ψ₀ (0 * lam (fun P : S ↦ (u P : R P.1))) =
              ∏ P : S, ((χ P (u P) : Circle) : ℂ) := fun u ↦ by
          rw [zero_mul, AddChar.map_zero_eq_one, mul_one]
        simp_rw [h1]; exact hsum_Q_zero
      rw [h0, zero_add]
      let eNZ : Fqˣ ≃ {t : Fq // t ≠ 0} :=
        { toFun := fun t ↦ ⟨t.1, t.ne_zero⟩
          invFun := fun t ↦ Units.mk0 t.1 t.2
          left_inv := fun _ ↦ Units.ext rfl
          right_inv := fun _ ↦ Subtype.ext rfl }
      have hsub_t :
          ∑ x ∈ Finset.univ.erase (0 : Fq), ∑ u : ∀ P : S, (R P.1)ˣ,
            (∏ P : S, ((χ P (u P) : Circle) : ℂ)) * ψ₀ (x * lam (fun P : S ↦ (u P : R P.1))) =
          ∑ t : {t : Fq // t ≠ 0}, ∑ u : ∀ P : S, (R P.1)ˣ,
            (∏ P : S, ((χ P (u P) : Circle) : ℂ)) * ψ₀ (t.1 * lam (fun P : S ↦ (u P : R P.1))) :=
        Finset.sum_subtype (p := fun t : Fq ↦ t ≠ 0) (Finset.univ.erase (0 : Fq)) (by simp)
          (fun x ↦ ∑ u : ∀ P : S, (R P.1)ˣ,
            (∏ P : S, ((χ P (u P) : Circle) : ℂ)) *
              ψ₀ (x * lam (fun P : S ↦ (u P : R P.1))))
      rw [hsub_t, ← Fintype.sum_equiv eNZ
        (fun t : Fqˣ ↦ ∑ u : ∀ P : S, (R P.1)ˣ,
          (∏ P : S, ((χ P (u P) : Circle) : ℂ)) * ψ₀ ((t : Fq) * lam (fun P : S ↦ (u P : R P.1))))
        (fun t : {t : Fq // t ≠ 0} ↦ ∑ u : ∀ P : S, (R P.1)ˣ,
          (∏ P : S, ((χ P (u P) : Circle) : ℂ)) * ψ₀ (t.1 * lam (fun P : S ↦ (u P : R P.1))))
        (fun _ ↦ rfl)]
      have hconst_t (t : Fqˣ) :
          ∑ u : ∀ P : S, (R P.1)ˣ,
            (∏ P : S, ((χ P (u P) : Circle) : ℂ)) *
              ψ₀ ((t : Fq) * lam (fun P : S ↦ (u P : R P.1))) =
          ∏ P : S, ∑ u : (R P.1)ˣ, ((χ P u : Circle) : ℂ) * ψP P (u : R P.1) := by
        let tU : ∀ P : S, (R P.1)ˣ := fun P ↦ constUnit P t
        have ht_shift : ∑ u : ∀ P : S, (R P.1)ˣ,
              (∏ P : S, ((χ P (u P) : Circle) : ℂ)) *
                ψ₀ ((t : Fq) * lam (fun P : S ↦ (u P : R P.1))) =
            ∑ u : ∀ P : S, (R P.1)ˣ,
              (∏ P : S, ((χ P (u P) : Circle) : ℂ)) * ψ₀ (lam (fun P : S ↦ (u P : R P.1))) := by
          refine Fintype.sum_equiv (Equiv.mulLeft tU) _ _ fun u ↦ ?_
          have hlam_t : (t : Fq) * lam (fun P : S ↦ (u P : R P.1)) =
              lam (fun P : S ↦ (((tU * u) P : (R P.1)ˣ) : R P.1)) := by
            rw [← smul_eq_mul, ← map_smul]; congr 1
          have hχ_t : ∏ P : S, ((χ P ((tU * u) P) : Circle) : ℂ) =
              ∏ P : S, ((χ P (u P) : Circle) : ℂ) := by
            have h1 : ∏ P : S, ((χ P ((tU * u) P) : Circle) : ℂ) =
                (∏ P : S, ((χ P (tU P) : Circle) : ℂ)) * ∏ P : S, ((χ P (u P) : Circle) : ℂ) := by
              rw [← Finset.prod_mul_distrib]
              exact Finset.prod_congr rfl fun P _ ↦ by
                change ((χ P (tU P * u P) : Circle) : ℂ) = _; rw [map_mul, Circle.coe_mul]
            have hcoe_t : ((∏ P : S, χ P (tU P) : Circle) : ℂ) =
                ∏ P : S, ((χ P (tU P) : Circle) : ℂ) :=
              map_prod (Submonoid.subtype _) _ _
            rw [h1, ← hcoe_t, hχ_prod_const t, Circle.coe_one, one_mul]
          change (∏ P : S, ((χ P (u P) : Circle) : ℂ)) *
              ψ₀ ((t : Fq) * lam (fun P : S ↦ (u P : R P.1))) =
            (∏ P : S, ((χ P ((tU * u) P) : Circle) : ℂ)) *
              ψ₀ (lam (fun P : S ↦ (((tU * u) P : (R P.1)ˣ) : R P.1)))
          rw [hlam_t, hχ_t]
        rw [ht_shift]
        have hprod_sum :
            ∑ u : ∀ P : S, (R P.1)ˣ, ∏ P : S, ((χ P (u P) : Circle) : ℂ) * ψP P (u P : R P.1) =
              ∏ P : S, ∑ u : (R P.1)ˣ, ((χ P u : Circle) : ℂ) * ψP P (u : R P.1) :=
          (Fintype.prod_sum
            (fun (P : S) (u : (R P.1)ˣ) ↦ ((χ P u : Circle) : ℂ) * ψP P (u : R P.1))).symm
        rw [← hprod_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        have hψ_sum : ψ₀ (∑ P : S, lamP P (u P : R P.1)) = ∏ P : S, ψP P (u P : R P.1) := by
          have hgen (T : Finset S) :
              ψ₀ (∑ P ∈ T, lamP P (u P : R P.1)) = ∏ P ∈ T, ψP P (u P : R P.1) := by
            induction T using Finset.induction_on with
            | empty => simp [AddChar.map_zero_eq_one]
            | insert a s has ih =>
              rw [Finset.sum_insert has, Finset.prod_insert has, AddChar.map_add_eq_mul, ih]; rfl
          exact hgen Finset.univ
        rw [hlam_sum, hψ_sum, ← Finset.prod_mul_distrib]
      simp_rw [hconst_t, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      congr 1
      have hnat : Fintype.card Fqˣ = Fintype.card Fq - 1 := by
        convert Fintype.card_units (α := Fq)
      rw [hnat, Nat.cast_sub (Fintype.card_pos (α := Fq)), Nat.cast_one, Nat.card_eq_fintype_card]
    have hmul_q' : ((Nat.card Fq : ℂ) - 1) * ((Nat.card Fq : ℂ) * heckeLSeriesCoeff hK ξ N) =
        ((Nat.card Fq : ℂ) - 1) *
          (((∏ P ∈ (rep c₀).1.support,
            (let _ := isNonarchimedeanLocalField_completion hK P
             localComponent ξ P (exists_isUniformizer P.Completion).choose) ^
              (rep c₀).1.coeff P : Circle) : ℂ) *
            (Nat.card Fq : ℂ) ^ genus Fq K *
            ∏ P : S, ∑ u : (R P.1)ˣ, ((χ P u : Circle) : ℂ) * ψP P (u : R P.1)) := by
      have hmul_rw : (Nat.card Fq : ℂ) * (((Nat.card Fq : ℂ) - 1) * heckeLSeriesCoeff hK ξ N) =
          ((∏ P ∈ (rep c₀).1.support,
            (let _ := isNonarchimedeanLocalField_completion hK P
             localComponent ξ P (exists_isUniformizer P.Completion).choose) ^
              (rep c₀).1.coeff P : Circle) : ℂ) *
          (Nat.card Fq : ℂ) ^ Divisor.dim ((rep c₀).1 - conductorDivisor hK ξ) *
          ((Nat.card Fq : ℂ) * ∑ u : ∀ P : S, (R P.1)ˣ,
            if ((rep c₀), (fun P : S ↦ (u P : R P.1))) ∈
                {p : divAway S × _ | p.2 ∈ LinearMap.range (ramifiedEvalMap hK ξ S p.1)} then
              ∏ P : S, ((χ P (u P) : Circle) : ℂ)
            else 0) := by
        rw [hmul]; ring
      calc ((Nat.card Fq : ℂ) - 1) * ((Nat.card Fq : ℂ) * heckeLSeriesCoeff hK ξ N)
          = (Nat.card Fq : ℂ) * (((Nat.card Fq : ℂ) - 1) * heckeLSeriesCoeff hK ξ N) := by ring
        _ = _ := hmul_rw
        _ = _ := by rw [hker_sum_eq, hD₀_M_dim]; ring
    have hnorm_q := congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) (mul_left_cancel₀ hq1_ne hmul_q')
    simp only [norm_mul, norm_pow, Complex.norm_natCast, Circle.norm_coe, one_mul,
      norm_prod, mul_pow] at hnorm_q
    rw [← Finset.prod_pow] at hnorm_q
    have hgauss_prod : ∏ P : S, ‖∑ u : (R P.1)ˣ, ((χ P u : Circle) : ℂ) * ψP P (u : R P.1)‖ ^ 2 =
        (Nat.card Fq : ℝ) ^ (Divisor.degree M).toNat := by
      have hterm (P : S) : ‖∑ u : (R P.1)ˣ, ((χ P u : Circle) : ℂ) * ψP P (u : R P.1)‖ ^ 2 =
          (Nat.card Fq : ℝ) ^ (m P.1 * P.1.degree) := by
        rw [norm_sq_localGaussSum (χ P) (localModChar_primitive hK hξ P.1 (hm P.1 P.2))
          (ψP P) (fun _ ↦ hψ₀_norm _) (hψP_prim P), hR_card P, Nat.cast_pow]
      simp_rw [hterm, Finset.prod_pow_eq_pow_sum]; congr 1
      have hd : Divisor.degree M = ((∑ P : S, m P.1 * P.1.degree : ℕ) : ℤ) := by
        rw [hdegM_eq, ← Finset.sum_coe_sort S, Nat.cast_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; rfl
      rw [hd, Int.toNat_natCast]
    rw [hgauss_prod] at hnorm_q
    have hq_rpos : (0 : ℝ) < (Nat.card Fq : ℝ) := by exact_mod_cast Nat.card_pos (α := Fq)
    have hexp : 2 + N = 2 * genus Fq K + (Divisor.degree M).toNat := by
      have : ((Divisor.degree M).toNat : ℤ) = Divisor.degree M := Int.toNat_of_nonneg (by omega)
      omega
    have hfinal : (Nat.card Fq : ℝ) ^ 2 * ‖heckeLSeriesCoeff hK ξ N‖ ^ 2 =
        (Nat.card Fq : ℝ) ^ 2 * (Nat.card Fq : ℝ) ^ N := by
      rw [hnorm_q, ← pow_mul, ← pow_add, ← pow_add, mul_comm (genus Fq K) 2, hexp]
    exact mul_left_cancel₀ (pow_ne_zero 2 hq_rpos.ne') hfinal

private lemma unramified_and_degree_zero_of_support_not_nonempty (hK : IsFunctionField Fq K)
    {ξ : FunctionFieldIdeleGroup Fq K →* Circle} (hξ : IsIdelicHeckeChar hK ξ)
    (hS : ¬ (conductorDivisor hK ξ).support.Nonempty) :
    (∀ P : Place Fq K, localConductorExp hK ξ P = 0) ∧
      Divisor.degree (conductorDivisor hK ξ) = 0 := by
  rw [Finset.not_nonempty_iff_eq_empty] at hS
  have hunram (P : Place Fq K) : localConductorExp hK ξ P = 0 := by
    have h0 : (conductorDivisor hK ξ).coeff P = 0 :=
      Finsupp.notMem_support_iff.mp (by rw [hS]; simp)
    rw [coeff_conductorDivisor hK hξ.continuous P] at h0; exact_mod_cast h0
  refine ⟨hunram, ?_⟩
  rw [degree_conductorDivisor hK hξ.continuous (S := ∅) (fun P _ ↦ hunram P)]; simp

/-- For any non-norm-twist idelic Hecke character $\xi$ on a geometric global function field
$K/\mathbb{F}_q$, we have $2g - 2 + \deg \mathfrak{m}(\xi) \ge 0$. -/
theorem two_mul_genus_sub_two_add_degree_conductorDivisor_nonneg (hK : IsFunctionField Fq K)
    (hex : IsIntegrallyClosedIn Fq K) {ξ : FunctionFieldIdeleGroup Fq K →* Circle}
    (hξ : IsIdelicHeckeChar hK ξ) (hnot : ¬ IsNormTwist Fq K ξ) :
    0 ≤ 2 * (genus Fq K : ℤ) - 2 + Divisor.degree (conductorDivisor hK ξ) := by
  by_cases hS : (conductorDivisor hK ξ).support.Nonempty
  · exact (heckeLSeriesCoeff_ramified hK hex hξ hS).1
  · obtain ⟨hunram, hdeg0⟩ := unramified_and_degree_zero_of_support_not_nonempty hK hξ hS
    have hg1 := (heckeLSeriesCoeff_unramified hK hex hξ hnot hunram).1
    omega

/-- **Polynomiality of Hecke $L$-series**: for any non-norm-twist idelic Hecke character $\xi$ on a
geometric global function field $K/\mathbb{F}_q$, $a_n(\xi) = 0$ for all
$n > 2g - 2 + \deg \mathfrak{m}(\xi)$. -/
theorem heckeLSeriesCoeff_eq_zero_of_gt (hK : IsFunctionField Fq K)
    (hex : IsIntegrallyClosedIn Fq K) {ξ : FunctionFieldIdeleGroup Fq K →* Circle}
    (hξ : IsIdelicHeckeChar hK ξ) (hnot : ¬ IsNormTwist Fq K ξ)
    {n : ℕ} (hn : heckeLDegree hK ξ < n) :
    heckeLSeriesCoeff hK ξ n = 0 := by
  have hnn := two_mul_genus_sub_two_add_degree_conductorDivisor_nonneg hK hex hξ hnot
  have hnz : 2 * (genus Fq K : ℤ) - 2 + Divisor.degree (conductorDivisor hK ξ) < (n : ℤ) := by
    have : (heckeLDegree hK ξ : ℤ) =
        2 * (genus Fq K : ℤ) - 2 + Divisor.degree (conductorDivisor hK ξ) :=
      Int.toNat_of_nonneg hnn
    omega
  by_cases hS : (conductorDivisor hK ξ).support.Nonempty
  · exact (heckeLSeriesCoeff_ramified hK hex hξ hS).2.1 n hnz
  · obtain ⟨hunram, hdeg0⟩ := unramified_and_degree_zero_of_support_not_nonempty hK hξ hS
    exact (heckeLSeriesCoeff_unramified hK hex hξ hnot hunram).2.1 n (by omega)

/-- **Top-degree leading coefficient norm**: for any non-norm-twist idelic Hecke character $\xi$ on
a geometric global function field $K/\mathbb{F}_q$ with $N = 2g - 2 + \deg \mathfrak{m}(\xi)$,
$\|a_N(\xi)\| = q^{N/2}$. -/
theorem norm_heckeLSeriesCoeff_top (hK : IsFunctionField Fq K)
    (hex : IsIntegrallyClosedIn Fq K) {ξ : FunctionFieldIdeleGroup Fq K →* Circle}
    (hξ : IsIdelicHeckeChar hK ξ) (hnot : ¬ IsNormTwist Fq K ξ) :
    ‖heckeLSeriesCoeff hK ξ (heckeLDegree hK ξ)‖ =
      (Nat.card Fq : ℝ) ^ ((heckeLDegree hK ξ : ℝ) / 2) := by
  have hq0 : (0 : ℝ) ≤ (Nat.card Fq : ℝ) := Nat.cast_nonneg _
  have hsq : ‖heckeLSeriesCoeff hK ξ (heckeLDegree hK ξ)‖ ^ 2 =
      (Nat.card Fq : ℝ) ^ (heckeLDegree hK ξ) := by
    by_cases hS : (conductorDivisor hK ξ).support.Nonempty
    · exact (heckeLSeriesCoeff_ramified hK hex hξ hS).2.2
    · obtain ⟨hunram, hdeg0⟩ := unramified_and_degree_zero_of_support_not_nonempty hK hξ hS
      obtain ⟨hg1, _, hnorm⟩ := heckeLSeriesCoeff_unramified hK hex hξ hnot hunram
      have hN : heckeLDegree hK ξ = 2 * genus Fq K - 2 := by
        rw [heckeLDegree_def, hdeg0, add_zero]; omega
      rw [hN, hnorm, ← pow_mul, show (genus Fq K - 1) * 2 = 2 * genus Fq K - 2 by omega]
  have hrhs : ((Nat.card Fq : ℝ) ^ ((heckeLDegree hK ξ : ℝ) / 2)) ^ 2 =
      (Nat.card Fq : ℝ) ^ (heckeLDegree hK ξ) := by
    rw [← Real.rpow_natCast ((Nat.card Fq : ℝ) ^ _), ← Real.rpow_mul hq0, Nat.cast_ofNat,
      div_mul_cancel₀ _ (two_ne_zero (α := ℝ)), Real.rpow_natCast]
  exact (sq_eq_sq₀ (norm_nonneg _) (Real.rpow_nonneg hq0 _)).mp (hsq.trans hrhs.symm)

/-- The formal complete Hecke $L$-series equals the polynomial `heckeCompleteLPoly` for every
non-norm-twist idelic Hecke character. -/
theorem coe_heckeCompleteLPoly (hK : IsFunctionField Fq K) (hex : IsIntegrallyClosedIn Fq K)
    {ξ : FunctionFieldIdeleGroup Fq K →* Circle} (hξ : IsIdelicHeckeChar hK ξ)
    (hnot : ¬ IsNormTwist Fq K ξ) :
    (heckeCompleteLPoly hK ξ : PowerSeries ℂ) = heckeCompleteLSeries hK ξ := by
  ext n
  rw [Polynomial.coeff_coe, coeff_heckeCompleteLPoly, coeff_heckeCompleteLSeries]
  split_ifs with h
  · rfl
  · exact (heckeLSeriesCoeff_eq_zero_of_gt hK hex hξ hnot (not_le.mp h)).symm

/-- Exact degree of `heckeCompleteLPoly hK ξ`: $\deg \Lambda_{\mathrm{poly}}(u, \xi) =
2g - 2 + \deg \mathfrak{m}(\xi)$. -/
theorem natDegree_heckeCompleteLPoly (hK : IsFunctionField Fq K) (hex : IsIntegrallyClosedIn Fq K)
    {ξ : FunctionFieldIdeleGroup Fq K →* Circle} (hξ : IsIdelicHeckeChar hK ξ)
    (hnot : ¬ IsNormTwist Fq K ξ) :
    (heckeCompleteLPoly hK ξ).natDegree = heckeLDegree hK ξ := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ by
      rw [coeff_heckeCompleteLPoly, ite_eq_right (not_le.mpr hn)]
  · rw [coeff_heckeCompleteLPoly, ite_eq_left le_rfl]
    intro h0
    have hn := norm_heckeLSeriesCoeff_top hK hex hξ hnot
    rw [h0, norm_zero] at hn
    exact (Real.rpow_pos_of_pos (by exact_mod_cast Nat.card_pos (α := Fq)) _).ne hn

end RamifiedPoly

end TauCeti.FunctionField
