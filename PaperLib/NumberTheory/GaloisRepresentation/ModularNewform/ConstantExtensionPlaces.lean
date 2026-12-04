module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ColemanEdixhovenSemisimplicity
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.GaussDivisorReduction
public import TauCeti.FieldTheory.FunctionField.ConstantExtension.FractionField
public import TauCeti.FieldTheory.FunctionField.Divisor.Conorm
public import TauCeti.FieldTheory.FunctionField.Place.Existence
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic

import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.Trace.Basic
import Mathlib.Tactic.Ring
import TauCeti.FieldTheory.FunctionField.Place.Approximation
import TauCeti.FieldTheory.FunctionField.Place.Extension.Equiv
import TauCeti.FieldTheory.FunctionField.Place.Extension.Existence
import TauCeti.FieldTheory.FunctionField.Place.Extension.Fundamental
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus

/-!
# Constant-Extension Places, Riemann–Roch Base Change, and Genus Invariance

Over an algebraically closed field `k` of characteristic zero and an algebraic function field
`F / k`, this module develops the constant-place and Riemann–Roch base-change theory for arbitrary
(including transcendental) constant extensions `F_K = Frac(K ⊗[k] F)` under standard Lean axioms:

1. **Constant places via Gauss valuation rings**: applying `GaussDivisorReduction.gaussRing` to
   `K ⊗[k] 𝒪_P`, we construct the unique degree-`1` constant place `constPlace hF K hFK P`
   extending `P : Place k F` across arbitrary `K / k`, verify `constPlace_ord_tensorRightMap`,
   `constPlace_unique`, and `constPlace_ord_le_tensorBasisCoord`, and define `constDiv`.
2. **Riemann–Roch base change and genus invariance**: using trace duality over `RatFunc K`, we
   prove `riemannRochSpace_constDiv_eq_span` (`L(constDiv D) = span_K (1 ⊗ L(D))`), deduce
   `dim_constDiv`, exactness of constants `isIntegrallyClosedIn_fractionRing_tensorProduct`, and
   `genus_fractionRing_tensorProduct_eq` (`genus K (FractionRing (K ⊗[k] F)) = genus k F`).

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., Graduate Texts in Mathematics
  **254**, Springer (2009), §1.1, §3.1, and §3.6.
* A. Weil, *Sur les courbes algébriques et les variétés qui s'en déduisent*, Actualités Sci. Ind.
  **1041**, Hermann, Paris (1948).
-/

public section

open PaperLib.GaloisRepresentation.ModularNewform.CastelnuovoCorrespondence
open PaperLib.GaloisRepresentation.ModularNewform.ColemanEdixhovenSemisimplicity
open PaperLib.GaloisRepresentation.ModularNewform.GaussDivisorReduction
open TauCeti TauCeti.AlgebraicGeometry
open scoped BigOperators IntermediateField TensorProduct

namespace PaperLib.GaloisRepresentation.ModularNewform.ConstantExtensionPlaces

/-! ### 1. Constant-Extension Places, Riemann–Roch Spaces, and Genus Invariance -/

section ConstantExtensionPlaces

/-- Right factor embedding `f ↦ 1 ⊗ f : F →ₐ[k] FractionRing (K ⊗[k] F)`. -/
noncomputable def tensorRightMap (k K F : Type*) [Field k] [Field K] [Field F]
    [Algebra k K] [Algebra k F] : F →ₐ[k] FractionRing (K ⊗[k] F) :=
  (IsScalarTower.toAlgHom k (K ⊗[k] F) (FractionRing (K ⊗[k] F))).comp
    Algebra.TensorProduct.includeRight

@[simp]
theorem tensorRightMap_apply {k K F : Type*} [Field k] [Field K] [Field F]
    [Algebra k K] [Algebra k F] (f : F) :
    tensorRightMap k K F f =
      algebraMap (K ⊗[k] F) (FractionRing (K ⊗[k] F)) (1 ⊗ₜ[k] f) := by
  simp [tensorRightMap]

/-- Evaluation homomorphism `placeEval hF P : P.integers →ₐ[k] k` at a place `P` of `F / k`
over an algebraically closed field `k`. -/
noncomputable def placeEval {k F : Type*} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (P : Place k F) : P.integers →ₐ[k] k :=
  (P.residueFieldEquivOfDegreeEqOne
    (P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF)).symm.toAlgHom.comp
    (IsScalarTower.toAlgHom k P.integers P.ResidueField)

theorem placeEval_eq_zero_iff {k F : Type*} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (P : Place k F) (x : P.integers) :
    placeEval hF P x = 0 ↔ x ∈ IsLocalRing.maximalIdeal P.integers := by
  dsimp only [placeEval]
  rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, map_eq_zero_iff _ (AlgEquiv.injective _)]
  exact IsLocalRing.residue_eq_zero_iff (x := x)

/-- Coordinate projection `K ⊗[k] M →ₗ[k] M` with respect to the `i`-th basis vector of `b`. -/
noncomputable def tensorBasisCoord {k K M ι : Type*} [Field k] [AddCommGroup K]
    [Module k K] [AddCommGroup M] [Module k M] (b : Module.Basis ι k K) (i : ι) :
    K ⊗[k] M →ₗ[k] M :=
  (TensorProduct.lid k M).toLinearMap.comp (LinearMap.rTensor M (b.coord i))

theorem tensorBasisCoord_tmul {k K M ι : Type*} [Field k] [AddCommGroup K]
    [Module k K] [AddCommGroup M] [Module k M] (b : Module.Basis ι k K) (i : ι) (c : K) (m : M) :
    tensorBasisCoord b i (c ⊗ₜ[k] m) = b.repr c i • m := by
  simp [tensorBasisCoord]

theorem exists_eq_sum_tensorBasisCoord {k K M ι : Type*} [Field k] [AddCommGroup K]
    [Module k K] [AddCommGroup M] [Module k M] (b : Module.Basis ι k K) (u : K ⊗[k] M) :
    ∃ s : Finset ι, (∀ i, i ∉ s → tensorBasisCoord b i u = 0) ∧
      u = ∑ i ∈ s, b i ⊗ₜ[k] tensorBasisCoord b i u := by
  classical
  induction u using TensorProduct.inductionOn with
  | tmul c m =>
    refine ⟨(b.repr c).support, fun i hi ↦ ?_, ?_⟩
    · rw [tensorBasisCoord_tmul, Finsupp.notMem_support_iff.mp hi, zero_smul]
    · conv_lhs => rw [← b.linearCombination_repr c]
      rw [Finsupp.linearCombination_apply, Finsupp.sum, TensorProduct.sum_tmul]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [tensorBasisCoord_tmul, TensorProduct.smul_tmul]
  | add u₁ u₂ ih₁ ih₂ =>
    obtain ⟨s₁, h₁0, h₁⟩ := ih₁; obtain ⟨s₂, h₂0, h₂⟩ := ih₂
    refine ⟨s₁ ∪ s₂, fun i hi ↦ ?_, ?_⟩
    · rw [map_add, h₁0 i (fun h ↦ hi (Finset.mem_union_left _ h)),
        h₂0 i (fun h ↦ hi (Finset.mem_union_right _ h)), add_zero]
    · have hs₁ : u₁ = ∑ i ∈ s₁ ∪ s₂, b i ⊗ₜ[k] tensorBasisCoord b i u₁ :=
        h₁.trans (Finset.sum_subset Finset.subset_union_left fun i _ hi ↦ by
          rw [h₁0 i hi, TensorProduct.tmul_zero])
      have hs₂ : u₂ = ∑ i ∈ s₁ ∪ s₂, b i ⊗ₜ[k] tensorBasisCoord b i u₂ :=
        h₂.trans (Finset.sum_subset Finset.subset_union_right fun i _ hi ↦ by
          rw [h₂0 i hi, TensorProduct.tmul_zero])
      conv_lhs => rw [hs₁, hs₂]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_add, TensorProduct.tmul_add]

private theorem eq_zero_of_forall_tensorBasisCoord_eq_zero {k K M ι : Type*} [Field k]
    [AddCommGroup K] [Module k K] [AddCommGroup M] [Module k M] (b : Module.Basis ι k K)
    {u : K ⊗[k] M} (h : ∀ i, tensorBasisCoord b i u = 0) : u = 0 := by
  obtain ⟨s, -, hs⟩ := exists_eq_sum_tensorBasisCoord b u
  rw [hs]; exact Finset.sum_eq_zero fun i _ ↦ by rw [h i, TensorProduct.tmul_zero]

private theorem tensorBasisCoord_one_tmul_mul {k K M ι : Type*} [Field k] [CommRing K]
    [Algebra k K] [CommRing M] [Algebra k M] (b : Module.Basis ι k K) (i : ι) (x : M)
    (u : K ⊗[k] M) :
    tensorBasisCoord b i ((1 ⊗ₜ[k] x) * u) = x * tensorBasisCoord b i u := by
  induction u using TensorProduct.inductionOn with
  | tmul c y =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, tensorBasisCoord_tmul,
      tensorBasisCoord_tmul, mul_smul_comm]
  | add u₁ u₂ h₁ h₂ => rw [mul_add, map_add, map_add, mul_add, h₁, h₂]

private theorem one_tmul_pow {k K M : Type*} [CommRing k] [CommRing K] [Algebra k K]
    [CommRing M] [Algebra k M] (x : M) (n : ℕ) :
    (1 ⊗ₜ[k] x : K ⊗[k] M) ^ n = 1 ⊗ₜ[k] (x ^ n) := by
  induction n with
  | zero => simp [Algebra.TensorProduct.one_def]
  | succ m ih => rw [pow_succ, ih, Algebra.TensorProduct.tmul_mul_tmul, one_mul, pow_succ]

/-- Abstract construction of a degree-`1` place of `F_K / K` from a separated principal maximal
ideal `(π) = ker (ev : A →ₐ[K] K)` in a `K`-subalgebra `A` with `Frac(A) = F_K`. -/
private theorem exists_place_of_gaussRing {K A F_K : Type*} [Field K] [CommRing A] [IsDomain A]
    [Field F_K] [Algebra K A] [Algebra K F_K] [Algebra A F_K] [IsScalarTower K A F_K]
    [IsFractionRing A F_K] (hFK : IsFunctionField K F_K)
    {π : A} (hπ0 : π ≠ 0) (hP : (Ideal.span ({π} : Set A)).IsPrime)
    (hsep : ∀ a : A, a ≠ 0 → ∃ n : ℕ, ¬ π ^ (n + 1) ∣ a)
    (ev : A →ₐ[K] K) (hker : RingHom.ker ev.toRingHom = Ideal.span ({π} : Set A)) :
    ∃ Q : Place K F_K,
      Q.integers = gaussRing F_K hπ0 hP hsep ∧
      Q.degree = 1 ∧
      (∀ z : F_Kˣ, Q.ord (z : F_K) = gaussValInt F_K hπ0 hP hsep z) ∧
      (∀ Q' : Place K F_K,
        (∀ a : A, algebraMap A F_K a ∈ Q'.integers) →
        0 < Q'.ord (algebraMap A F_K π) → Q' = Q) := by
  let V : ValuationSubring F_K := gaussRing F_K hπ0 hP hsep
  have hπF : algebraMap A F_K π ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective A F_K)).mpr hπ0
  have hπ_val : gaussValInt F_K hπ0 hP hsep (Units.mk0 (algebraMap A F_K π) hπF) = 1 := by
    rw [gaussValInt_algebraMap hπ0 hP hsep hπ0, gaussValNat_self hπ0 hP hsep]; rfl
  have hA_mem : ∀ a : A, algebraMap A F_K a ∈ V := fun a ↦
    (mem_gaussRing_iff hπ0 hP hsep).mpr fun haF ↦ by
      have ha0 : a ≠ 0 := fun h ↦ haF (by rw [h, map_zero])
      rw [gaussValInt_algebraMap hπ0 hP hsep ha0]; exact Int.natCast_nonneg _
  have hK_mem : ∀ c : K, algebraMap K F_K c ∈ V := fun c ↦ by
    rw [IsScalarTower.algebraMap_apply K A F_K]; exact hA_mem (algebraMap K A c)
  have hV_top : V ≠ ⊤ := fun htop ↦ by
    have hinv : (algebraMap A F_K π)⁻¹ ∈ V := htop ▸ ValuationSubring.mem_top _
    have hge := (mem_gaussRing_iff hπ0 hP hsep).mp hinv (inv_ne_zero hπF)
    rw [show Units.mk0 (algebraMap A F_K π)⁻¹ (inv_ne_zero hπF) =
      (Units.mk0 (algebraMap A F_K π) hπF)⁻¹ from Units.ext rfl,
      gaussValInt_inv, hπ_val] at hge
    omega
  let Q : Place K F_K := Place.ofValuationSubring hFK hK_mem hV_top
  have hQint : Q.integers = V := Place.integers_ofValuationSubring hFK hK_mem hV_top
  have hQord_eq : ∀ z : F_Kˣ, Q.ord (z : F_K) = gaussValInt F_K hπ0 hP hsep z := by
    have hπ_pos : 0 < Q.ord (algebraMap A F_K π) := by
      have hnot : (algebraMap A F_K π)⁻¹ ∉ Q.integers := fun h ↦ by
        rw [hQint] at h; have hge := (mem_gaussRing_iff hπ0 hP hsep).mp h (inv_ne_zero hπF)
        rw [show Units.mk0 (algebraMap A F_K π)⁻¹ (inv_ne_zero hπF) =
          (Units.mk0 (algebraMap A F_K π) hπF)⁻¹ from Units.ext rfl,
          gaussValInt_inv, hπ_val] at hge
        omega
      have hneg := lt_of_not_ge (Q.mem_integers_iff_ord_nonneg.not.mp hnot)
      rw [Q.ord_inv] at hneg; omega
    have hmul_ord (z : F_Kˣ) :
        Q.ord (z : F_K) = gaussValInt F_K hπ0 hP hsep z * Q.ord (algebraMap A F_K π) := by
      set n := gaussValInt F_K hπ0 hP hsep z
      set u := gaussNormalize F_K hπ0 hP hsep z
      have hu0 : Q.ord (u : F_K) = 0 := by
        have h1 : (u : F_K) ∈ Q.integers := by
          rw [hQint, mem_gaussRing_iff]; intro hu
          rw [show Units.mk0 (u : F_K) hu = u from Units.ext rfl, gaussValInt_gaussNormalize]
        have h2 : (u : F_K)⁻¹ ∈ Q.integers := by
          rw [hQint, mem_gaussRing_iff]; intro hui
          rw [show Units.mk0 (u : F_K)⁻¹ hui = u⁻¹ from Units.ext (by simp),
            gaussValInt_inv, gaussValInt_gaussNormalize]; simp
        have o1 := Q.mem_integers_iff_ord_nonneg.mp h1
        have o2 := Q.mem_integers_iff_ord_nonneg.mp h2; rw [Q.ord_inv] at o2; omega
      have hz : (z : F_K) = (algebraMap A F_K π) ^ n * (u : F_K) := by
        dsimp only [u]; rw [val_gaussNormalize, ← mul_assoc, ← zpow_add₀ hπF,
          add_neg_cancel, zpow_zero, one_mul]
      rw [hz, Q.ord_mul (zpow_ne_zero n hπF) u.ne_zero, Q.ord_zpow, hu0, add_zero]
    obtain ⟨tQ, htQ, -⟩ := Q.exists_ord_eq_one_and_forall_mem_ord_eq_zero ∅
    have htQ0 : tQ ≠ 0 := by intro h; rw [h, Place.ord_zero] at htQ; norm_num at htQ
    have h1 : (1 : ℤ) = gaussValInt F_K hπ0 hP hsep (Units.mk0 tQ htQ0) *
        Q.ord (algebraMap A F_K π) := by
      simpa [htQ] using hmul_ord (Units.mk0 tQ htQ0)
    have hordπ : Q.ord (algebraMap A F_K π) = 1 := by
      have hdvd : Q.ord (algebraMap A F_K π) ∣ 1 :=
        ⟨gaussValInt F_K hπ0 hP hsep (Units.mk0 tQ htQ0), by linarith⟩
      rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hdvd) with h | h <;> omega
    intro z; rw [hmul_ord z, hordπ, mul_one]
  refine ⟨Q, hQint, ?_, hQord_eq, ?_⟩
  · rw [Place.degree_eq_one_iff_algebraMap_surjective]
    intro y; obtain ⟨⟨z, hz⟩, rfl⟩ := IsLocalRing.residue_surjective y
    rcases eq_or_ne z 0 with rfl | hz0
    · exact ⟨0, by simp [show (⟨0, hz⟩ : Q.integers) = 0 from rfl]⟩
    · have hzV : z ∈ V := by rwa [← hQint]
      have hgn : 0 ≤ gaussValInt F_K hπ0 hP hsep (Units.mk0 z hz0) :=
        (mem_gaussRing_iff hπ0 hP hsep).mp hzV hz0
      obtain ⟨u, v, -, hv, hdiv⟩ := exists_ratio_notMem_of_gaussValInt_eq_zero hπ0 hP hsep
        (gaussValInt_gaussNormalize hπ0 hP hsep (Units.mk0 z hz0))
      let m := (gaussValInt F_K hπ0 hP hsep (Units.mk0 z hz0)).toNat
      let u' : A := π ^ m * u
      have hz_eq : z = algebraMap A F_K u' / algebraMap A F_K v := by
        have h1 : z = (algebraMap A F_K π) ^ gaussValInt F_K hπ0 hP hsep (Units.mk0 z hz0) *
            (gaussNormalize F_K hπ0 hP hsep (Units.mk0 z hz0) : F_K) := by
          rw [val_gaussNormalize, ← mul_assoc, ← zpow_add₀ hπF, add_neg_cancel, zpow_zero, one_mul]
          rfl
        have hpow : (algebraMap A F_K π) ^ gaussValInt F_K hπ0 hP hsep (Units.mk0 z hz0) =
            algebraMap A F_K (π ^ m) := by
          rw [map_pow, ← zpow_natCast, Int.toNat_of_nonneg hgn]
        rw [h1, hpow, hdiv, ← mul_div_assoc, ← map_mul]
      have hev_v : ev v ≠ 0 := fun h0 ↦ hv (hker ▸ h0)
      set c := ev u' / ev v
      refine ⟨c, ?_⟩
      have hsub : u' - algebraMap K A c * v ∈ Ideal.span ({π} : Set A) := by
        rw [← hker]; change ev (u' - algebraMap K A c * v) = 0
        simp [c, hev_v]
      obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hsub
      have hv0 : v ≠ 0 := fun h ↦ hv (h ▸ Ideal.zero_mem _)
      have hvF : algebraMap A F_K v ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective A F_K)).mpr hv0
      have hdiff : z - algebraMap K F_K c =
          algebraMap A F_K π * (algebraMap A F_K w / algebraMap A F_K v) := by
        rw [hz_eq, IsScalarTower.algebraMap_apply K A F_K c, div_sub' hvF,
          mul_comm (algebraMap A F_K v), ← map_mul, ← map_sub, hw, map_mul, mul_div_assoc]
      have hmem_m : (⟨z, hz⟩ : Q.integers) - algebraMap K Q.integers c ∈
          IsLocalRing.maximalIdeal Q.integers := by
        rw [Q.mem_maximalIdeal_iff_valuation_lt_one]
        change Q.valuation (z - algebraMap K F_K c) < 1
        rcases eq_or_ne (z - algebraMap K F_K c) 0 with hd0 | hd0
        · rw [hd0, map_zero]; exact zero_lt_one
        · rw [Q.valuation_lt_one_iff_ord_pos hd0, hdiff]
          have hw0 : w ≠ 0 := fun h ↦ hd0 (by rw [hdiff, h, map_zero, zero_div, mul_zero])
          have hwF : algebraMap A F_K w ≠ 0 :=
            (map_ne_zero_iff _ (IsFractionRing.injective A F_K)).mpr hw0
          have hQord (x : F_K) (hx : x ≠ 0) :
              Q.ord x = gaussValInt F_K hπ0 hP hsep (Units.mk0 x hx) := hQord_eq (Units.mk0 x hx)
          rw [Q.ord_mul hπF (div_ne_zero hwF hvF), Q.ord_div hwF hvF,
            hQord _ hπF, hπ_val, hQord _ hwF, gaussValInt_algebraMap hπ0 hP hsep hw0,
            hQord _ hvF, gaussValInt_algebraMap hπ0 hP hsep hv0,
            (gaussValNat_eq_zero_iff hπ0 hsep hv0).mpr hv]
          omega
      have hres := (IsLocalRing.residue_eq_zero_iff (x := (⟨z, hz⟩ : Q.integers) -
        algebraMap K Q.integers c)).mpr hmem_m
      rw [map_sub] at hres
      exact (sub_eq_zero.mp hres).symm
  · intro Q' hAQ' hπQ'
    have hnotP_unit : ∀ v : A, v ∉ Ideal.span ({π} : Set A) →
        Q'.ord (algebraMap A F_K v) = 0 := fun v hv ↦ by
      have hev_v : ev v ≠ 0 := fun h0 ↦ hv (hker ▸ h0)
      have hsub : v - algebraMap K A (ev v) ∈ Ideal.span ({π} : Set A) := by
        rw [← hker]; change ev (v - algebraMap K A (ev v)) = 0
        simp
      obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hsub
      have hv_eq : algebraMap A F_K v = algebraMap K F_K (ev v) +
          algebraMap A F_K π * algebraMap A F_K w := by
        rw [← map_mul, ← hw, map_sub, IsScalarTower.algebraMap_apply K A F_K, add_sub_cancel]
      have h1 : Q'.valuation (algebraMap A F_K π * algebraMap A F_K w) < 1 := by
        rw [map_mul]
        calc Q'.valuation (algebraMap A F_K π) * Q'.valuation (algebraMap A F_K w)
            ≤ Q'.valuation (algebraMap A F_K π) * 1 :=
              mul_le_mul_of_nonneg_left (Q'.mem_integers_iff.mp (hAQ' w)) zero_le
          _ = Q'.valuation (algebraMap A F_K π) := mul_one _
          _ < 1 := (Q'.valuation_lt_one_iff_ord_pos hπF).mpr hπQ'
      have h2 : Q'.valuation (algebraMap K F_K (ev v)) = 1 := Q'.isTrivialOn.eq_one _ hev_v
      have hval1 : Q'.valuation (algebraMap A F_K v) = 1 := by
        rw [hv_eq]
        exact (Q'.valuation.map_add_eq_of_lt_left (by rw [h2]; exact h1)).trans h2
      simp [Place.ord_def, hval1]
    refine (Place.eq_of_integers_le (P := Q) (Q := Q') fun z hz ↦ ?_).symm
    rw [hQint] at hz
    rcases eq_or_ne z 0 with rfl | hz0
    · exact Q'.integers.zero_mem
    · have hgn : 0 ≤ gaussValInt F_K hπ0 hP hsep (Units.mk0 z hz0) :=
        (mem_gaussRing_iff hπ0 hP hsep).mp hz hz0
      obtain ⟨u, v, -, hv, hdiv⟩ := exists_ratio_notMem_of_gaussValInt_eq_zero hπ0 hP hsep
        (gaussValInt_gaussNormalize hπ0 hP hsep (Units.mk0 z hz0))
      have hz_eq : z = (algebraMap A F_K π) ^ (gaussValInt F_K hπ0 hP hsep (Units.mk0 z hz0)) *
          (algebraMap A F_K u / algebraMap A F_K v) := by
        rw [← hdiv, val_gaussNormalize, ← mul_assoc, ← zpow_add₀ hπF,
          add_neg_cancel, zpow_zero, one_mul]; rfl
      have hv_inv : (algebraMap A F_K v)⁻¹ ∈ Q'.integers := by
        rw [Q'.mem_integers_iff_ord_nonneg, Q'.ord_inv, hnotP_unit v hv]; simp
      rw [hz_eq, ← Int.toNat_of_nonneg hgn, zpow_natCast, div_eq_mul_inv]
      exact mul_mem (pow_mem (hAQ' π) _) (mul_mem (hAQ' u) hv_inv)

private theorem constPlace_unique_aux {k F : Type*} [Field k] [Field F] [Algebra k F]
    {K : Type*} [Field K] [Algebra k K] [IsDomain (K ⊗[k] F)]
    (P : Place k F) {t_P : F} (ht_P : P.ord t_P = 1) (ht0 : t_P ≠ 0)
    (Q' : Place K (FractionRing (K ⊗[k] F)))
    (hQ'int : ∀ f ∈ P.integers, tensorRightMap k K F f ∈ Q'.integers)
    (hpos : ∃ f ∈ P.integers, 0 < P.ord f ∧ 0 < Q'.ord (tensorRightMap k K F f)) :
    (∀ (c : K) (x : P.integers),
        algebraMap (K ⊗[k] F) (FractionRing (K ⊗[k] F)) (c ⊗ₜ[k] x.1) ∈ Q'.integers) ∧
      0 < Q'.ord (tensorRightMap k K F t_P) := by
  let F_K := FractionRing (K ⊗[k] F)
  refine ⟨fun c x ↦ ?_, ?_⟩
  · have hc : algebraMap (K ⊗[k] F) F_K (c ⊗ₜ[k] x.1) =
        algebraMap K F_K c * tensorRightMap k K F x.1 := by
      rw [tensorRightMap_apply, IsScalarTower.algebraMap_apply K (K ⊗[k] F) F_K,
        Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
        ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [hc]; exact mul_mem (Q'.algebraMap_mem_integers c) (hQ'int x.1 x.2)
  · rcases hpos with ⟨f, _, hf_pos, hfQ'⟩
    have hf0 : f ≠ 0 := by intro h; rw [h, Place.ord_zero] at hf_pos; omega
    set m := P.ord f; set u := t_P ^ (-m) * f
    have hu0 : u ≠ 0 := mul_ne_zero (zpow_ne_zero (-m) ht0) hf0
    have hu_ord : P.ord u = 0 := by
      rw [P.ord_mul (zpow_ne_zero (-m) ht0) hf0, P.ord_zpow, ht_P, mul_one]; omega
    have hQ'u : Q'.ord (tensorRightMap k K F u) = 0 := by
      have o1 := Q'.mem_integers_iff_ord_nonneg.mp (hQ'int u (P.mem_integers_iff_ord_nonneg.mpr
        (by omega)))
      have o2 := Q'.mem_integers_iff_ord_nonneg.mp (hQ'int u⁻¹ (by
        rw [P.mem_integers_iff_ord_nonneg, P.ord_inv, hu_ord]; simp))
      rw [map_inv₀, Q'.ord_inv] at o2; omega
    have hfeq : tensorRightMap k K F f =
        (tensorRightMap k K F t_P) ^ m * tensorRightMap k K F u := by
      have h1 : f = t_P ^ m * u := by
        dsimp only [u]; rw [← mul_assoc, ← zpow_add₀ ht0, add_neg_cancel, zpow_zero, one_mul]
      rw [h1, map_mul, map_zpow₀]
    have htF0 : tensorRightMap k K F t_P ≠ 0 :=
      (map_ne_zero_iff _ (tensorRightMap k K F).injective).mpr ht0
    have htm0 : (tensorRightMap k K F t_P) ^ m ≠ 0 := zpow_ne_zero m htF0
    have huF0 : tensorRightMap k K F u ≠ 0 :=
      (map_ne_zero_iff _ (tensorRightMap k K F).injective).mpr hu0
    rw [hfeq, Q'.ord_mul htm0 huF0, Q'.ord_zpow, hQ'u, add_zero] at hfQ'
    nlinarith

private theorem exists_constPlace_spec {k F : Type*} [Field k] [IsAlgClosed k] [Field F]
    [Algebra k F] (hF : IsFunctionField k F) (K : Type*) [Field K] [Algebra k K]
    [IsDomain (K ⊗[k] F)] (hFK : IsFunctionField K (FractionRing (K ⊗[k] F)))
    (P : Place k F) :
    ∃ Q : Place K (FractionRing (K ⊗[k] F)),
      Q.degree = 1 ∧
      (∀ f : F, Q.ord (tensorRightMap k K F f) = P.ord f) ∧
      (∀ (Q' : Place K (FractionRing (K ⊗[k] F))),
        (∀ f ∈ P.integers, tensorRightMap k K F f ∈ Q'.integers) →
        (∃ f ∈ P.integers, 0 < P.ord f ∧ 0 < Q'.ord (tensorRightMap k K F f)) →
        Q' = Q) ∧
      (∀ (u : K ⊗[k] F) (m : ℤ),
        m ≤ Q.ord (algebraMap (K ⊗[k] F) (FractionRing (K ⊗[k] F)) u) →
        ∀ i : Module.Basis.ofVectorSpaceIndex k K,
          tensorBasisCoord (Module.Basis.ofVectorSpace k K) i u ≠ 0 →
          m ≤ P.ord (tensorBasisCoord (Module.Basis.ofVectorSpace k K) i u)) := by
  classical
  set b := Module.Basis.ofVectorSpace k K
  obtain ⟨t_P, ht_P, -⟩ := P.exists_ord_eq_one_and_forall_mem_ord_eq_zero ∅
  have ht0 : t_P ≠ 0 := by intro h; rw [h, Place.ord_zero] at ht_P; norm_num at ht_P
  have ht_int : t_P ∈ P.integers := P.mem_integers_iff_ord_nonneg.mpr (by omega)
  let tO : P.integers := ⟨t_P, ht_int⟩
  have h1ne : ∃ i, b.repr (1 : K) i ≠ 0 := by
    by_contra hall; push Not at hall
    exact one_ne_zero (b.repr.injective (Finsupp.ext fun i ↦ by simpa using hall i))
  have htn_ne : ∀ r : ℕ, (1 ⊗ₜ[k] t_P : K ⊗[k] F) ^ r ≠ 0 := fun r h ↦ by
    obtain ⟨j, hj⟩ := h1ne
    have h2 := congrArg (tensorBasisCoord b j) h
    rw [one_tmul_pow, tensorBasisCoord_tmul, map_zero, smul_eq_zero] at h2
    exact h2.elim hj (pow_ne_zero r ht0)
  have hdiv_t : ∀ (x : P.integers), x ∈ IsLocalRing.maximalIdeal P.integers →
      ∃ y : P.integers, x = tO * y := fun x hx ↦ by
    by_cases hx0 : x.1 = 0
    · exact ⟨0, Subtype.ext (by simp [hx0])⟩
    · have hxpos : 0 < P.ord x.1 := (P.mem_maximalIdeal_iff_ord_pos hx0).mp hx
      have hy : t_P⁻¹ * x.1 ∈ P.integers := by
        rw [P.mem_integers_iff_ord_nonneg, P.ord_mul (inv_ne_zero ht0) hx0, P.ord_inv, ht_P]; omega
      exact ⟨⟨t_P⁻¹ * x.1, hy⟩, Subtype.ext (by simp [tO, mul_inv_cancel_left₀ ht0])⟩
  let A := K ⊗[k] P.integers
  let F_K := FractionRing (K ⊗[k] F)
  let j_P : A →ₐ[k] K ⊗[k] F :=
    Algebra.TensorProduct.map (AlgHom.id k K) (IsScalarTower.toAlgHom k P.integers F)
  have hj_tmul (c : K) (x : P.integers) : j_P (c ⊗ₜ[k] x) = c ⊗ₜ[k] x.1 := by
    rw [Algebra.TensorProduct.map_tmul]; rfl
  have hj_coord (i) (u : A) : tensorBasisCoord b i (j_P u) = (tensorBasisCoord b i u).1 := by
    induction u using TensorProduct.inductionOn with
    | tmul c x =>
      rw [hj_tmul, tensorBasisCoord_tmul, tensorBasisCoord_tmul]
      change (b.repr c i) • (x : F) = ((b.repr c i • x : P.integers) : F)
      rw [Algebra.smul_def, Algebra.smul_def]; rfl
    | add u₁ u₂ h₁ h₂ => simp [map_add, h₁, h₂]
  have hj_inj : Function.Injective j_P := fun u₁ u₂ h ↦ by
    rw [← sub_eq_zero]
    refine eq_zero_of_forall_tensorBasisCoord_eq_zero b fun i ↦ Subtype.ext ?_
    rw [← hj_coord i, map_sub, h, sub_self, map_zero]; rfl
  let φ_P : A →ₐ[k] F_K := (IsScalarTower.toAlgHom k (K ⊗[k] F) F_K).comp j_P
  have hφ_inj : Function.Injective φ_P := (IsFractionRing.injective (K ⊗[k] F) F_K).comp hj_inj
  let _ : IsDomain A := hφ_inj.isDomain
  let _ : Algebra A F_K := φ_P.toRingHom.toAlgebra
  have _ : IsScalarTower K A F_K :=
    IsScalarTower.of_algebraMap_eq (R := K) (S := A) (A := F_K) fun c ↦ by
    change algebraMap K F_K c = algebraMap (K ⊗[k] F) F_K (j_P (c ⊗ₜ[k] 1))
    rw [hj_tmul, IsScalarTower.algebraMap_apply K (K ⊗[k] F) F_K,
      Algebra.TensorProduct.algebraMap_apply]
    simp [Algebra.algebraMap_self]
  let π : A := 1 ⊗ₜ[k] tO
  have hπ_img : j_P π = 1 ⊗ₜ[k] t_P := hj_tmul 1 tO
  have hclear : ∀ u : K ⊗[k] F, ∃ (n : ℕ) (a : A), j_P a = (1 ⊗ₜ[k] t_P) ^ n * u := fun u ↦ by
    obtain ⟨s, -, hs⟩ := exists_eq_sum_tensorBasisCoord b u
    let n : ℕ := s.sup fun i ↦ (-P.ord (tensorBasisCoord b i u)).toNat
    have hmem (i : _) (hi : i ∈ s) : t_P ^ n * tensorBasisCoord b i u ∈ P.integers := by
      rcases eq_or_ne (tensorBasisCoord b i u) 0 with h0 | h0
      · simp [h0]
      · rw [P.mem_integers_iff_ord_nonneg, P.ord_mul (pow_ne_zero n ht0) h0, P.ord_pow, ht_P,
          mul_one]
        have hle : (-P.ord (tensorBasisCoord b i u)).toNat ≤ n :=
          Finset.le_sup (f := fun j ↦ (-P.ord (tensorBasisCoord b j u)).toNat) hi
        omega
    refine ⟨n, ∑ i ∈ s.attach, b i.1 ⊗ₜ[k] ⟨t_P ^ n * tensorBasisCoord b i.1 u, hmem i.1 i.2⟩, ?_⟩
    rw [map_sum, one_tmul_pow]
    conv_rhs => rw [hs]
    rw [Finset.mul_sum, ← Finset.sum_attach s]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [hj_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  have _ : IsFractionRing A F_K := by
    refine ⟨fun s ↦ isUnit_iff_ne_zero.mpr <|
      (map_ne_zero_iff φ_P.toRingHom hφ_inj).mpr (mem_nonZeroDivisors_iff_ne_zero.mp s.2),
      fun z ↦ ?_, fun {a b} h ↦ ⟨1, by simpa using hφ_inj h⟩⟩
    obtain ⟨⟨u, v⟩, huv⟩ := IsLocalization.surj (nonZeroDivisors (K ⊗[k] F)) z
    obtain ⟨n₁, a₁, ha₁⟩ := hclear u
    obtain ⟨n₂, a₂, ha₂⟩ := hclear v.1
    set n := max n₁ n₂
    let a : A := π ^ (n - n₁) * a₁
    let d : A := π ^ (n - n₂) * a₂
    have hda : j_P a = (1 ⊗ₜ[k] t_P) ^ n * u := by
      rw [map_mul, map_pow, hπ_img, ha₁, ← mul_assoc, ← pow_add,
        Nat.sub_add_cancel (le_max_left _ _)]
    have hdd : j_P d = (1 ⊗ₜ[k] t_P) ^ n * v.1 := by
      rw [map_mul, map_pow, hπ_img, ha₂, ← mul_assoc, ← pow_add,
        Nat.sub_add_cancel (le_max_right _ _)]
    have hd0 : d ≠ 0 := fun hd ↦ by
      rw [hd, map_zero] at hdd
      exact (mul_eq_zero.mp hdd.symm).elim (htn_ne n) (mem_nonZeroDivisors_iff_ne_zero.mp v.2)
    refine ⟨⟨a, ⟨d, mem_nonZeroDivisors_iff_ne_zero.mpr hd0⟩⟩, ?_⟩
    change z * algebraMap (K ⊗[k] F) F_K (j_P d) = algebraMap (K ⊗[k] F) F_K (j_P a)
    rw [hdd, hda, map_mul, map_mul, mul_left_comm, huv]
  have hπ0 : π ≠ 0 := fun h ↦ by
    have h1 := congrArg j_P h; rw [hπ_img, map_zero] at h1
    exact htn_ne 1 (by simpa using h1)
  let ev_P : A →ₐ[K] K :=
    Algebra.TensorProduct.lift (AlgHom.id K K)
      ((Algebra.ofId k K).comp (placeEval hF P)) (fun _ _ ↦ Commute.all _ _)
  have hev_tmul (c : K) (x : P.integers) :
      ev_P (c ⊗ₜ[k] x) = c * algebraMap k K (placeEval hF P x) := by
    dsimp only [ev_P]; rw [Algebra.TensorProduct.lift_tmul]; rfl
  have hev_ker : RingHom.ker ev_P.toRingHom = Ideal.span ({π} : Set A) := by
    refine le_antisymm (fun u hu ↦ ?_) (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
    · obtain ⟨s, -, hs⟩ := exists_eq_sum_tensorBasisCoord b u
      have hev0 : ev_P u = 0 := hu
      rw [hs, map_sum] at hev0
      have hlin : ∑ i ∈ s, placeEval hF P (tensorBasisCoord b i u) • b i = 0 := by
        refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hev0
        rw [hev_tmul, Algebra.smul_def, mul_comm]
      have hcoord0 : ∀ i ∈ s, placeEval hF P (tensorBasisCoord b i u) = 0 := fun i hi ↦
        Fintype.linearIndependent_iff.mp (b.linearIndependent.comp (Subtype.val : s → _)
          Subtype.val_injective) (fun j ↦ placeEval hF P (tensorBasisCoord b j.1 u))
          (by simpa [Finset.sum_coe_sort] using
            (Finset.sum_attach s fun j ↦ placeEval hF P (tensorBasisCoord b j u) • b j).trans hlin)
          ⟨i, hi⟩
      have hdiv_all : ∀ i : s, ∃ y : P.integers, tensorBasisCoord b i.1 u = tO * y := fun i ↦
        hdiv_t _ ((placeEval_eq_zero_iff hF P _).mp (hcoord0 i.1 i.2))
      choose y hy using hdiv_all
      rw [Ideal.mem_span_singleton]
      refine ⟨∑ i ∈ s.attach, b i.1 ⊗ₜ[k] y i, ?_⟩
      rw [hs, Finset.mul_sum, ← Finset.sum_attach s]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [hy i, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    · change ev_P π = 0
      rw [hev_tmul, one_mul, (placeEval_eq_zero_iff hF P tO).mpr
        ((P.mem_maximalIdeal_iff_ord_pos ht0).mpr (show 0 < P.ord t_P by omega)), map_zero]
  have hP : (Ideal.span ({π} : Set A)).IsPrime := by
    rw [← hev_ker]; exact RingHom.ker_isPrime ev_P.toRingHom
  have hsep : ∀ u : A, u ≠ 0 → ∃ n : ℕ, ¬ π ^ (n + 1) ∣ u := fun u hu0 ↦ by
    obtain ⟨i, hi⟩ : ∃ i, tensorBasisCoord b i u ≠ 0 := by
      by_contra hall; push Not at hall
      exact hu0 (eq_zero_of_forall_tensorBasisCoord_eq_zero b hall)
    have hxi0 : (tensorBasisCoord b i u).1 ≠ 0 := fun h ↦ hi (Subtype.ext h)
    refine ⟨(P.ord (tensorBasisCoord b i u).1).toNat, fun ⟨v, hv⟩ ↦ ?_⟩
    rw [one_tmul_pow] at hv
    have hc := congrArg (fun z ↦ (tensorBasisCoord b i z).1) hv
    rw [tensorBasisCoord_one_tmul_mul] at hc
    have hv0 : (tensorBasisCoord b i v).1 ≠ 0 := fun h ↦ by
      rw [Subring.coe_mul, h, mul_zero] at hc; exact hxi0 hc
    have hord := congrArg P.ord hc
    rw [Subring.coe_mul, SubmonoidClass.coe_pow,
      P.ord_mul (pow_ne_zero _ ht0) hv0, P.ord_pow, ht_P, mul_one] at hord
    have hv_nn := P.mem_integers_iff_ord_nonneg.mp (tensorBasisCoord b i v).2
    have hx_nn := P.mem_integers_iff_ord_nonneg.mp (tensorBasisCoord b i u).2
    omega
  obtain ⟨Q, -, hQdeg, hQord_eq, hQuniq⟩ :=
    exists_place_of_gaussRing hFK hπ0 hP hsep ev_P hev_ker
  have hπF : algebraMap A F_K π ≠ 0 := (map_ne_zero_iff _ hφ_inj).mpr hπ0
  have hπ_val : gaussValInt F_K hπ0 hP hsep (Units.mk0 (algebraMap A F_K π) hπF) = 1 := by
    rw [gaussValInt_algebraMap hπ0 hP hsep hπ0, gaussValNat_self hπ0 hP hsep]; rfl
  have hQord (x : F_K) (hx : x ≠ 0) :
      Q.ord x = gaussValInt F_K hπ0 hP hsep (Units.mk0 x hx) := hQord_eq (Units.mk0 x hx)
  refine ⟨Q, hQdeg, ?_, ?_, ?_⟩
  · intro f
    rcases eq_or_ne f 0 with rfl | hf0
    · simp
    · set m := P.ord f; set u := t_P ^ (-m) * f
      have hu0 : u ≠ 0 := mul_ne_zero (zpow_ne_zero (-m) ht0) hf0
      have hu_ord : P.ord u = 0 := by
        rw [P.ord_mul (zpow_ne_zero (-m) ht0) hf0, P.ord_zpow, ht_P, mul_one]; omega
      have hu_int : u ∈ P.integers := P.mem_integers_iff_ord_nonneg.mpr (by omega)
      have hu_notm : (⟨u, hu_int⟩ : P.integers) ∉ IsLocalRing.maximalIdeal P.integers := by
        rw [P.mem_maximalIdeal_iff_ord_pos hu0, hu_ord]; omega
      have h1u_notP : (1 ⊗ₜ[k] ⟨u, hu_int⟩ : A) ∉ Ideal.span ({π} : Set A) := by
        rw [← hev_ker]; change ev_P (1 ⊗ₜ[k] ⟨u, hu_int⟩) ≠ 0
        rw [hev_tmul, one_mul, ne_eq, map_eq_zero_iff _ (algebraMap k K).injective,
          placeEval_eq_zero_iff]
        exact hu_notm
      have hf_eq : f = t_P ^ m * u := by
        dsimp only [u]; rw [← mul_assoc, ← zpow_add₀ ht0, add_neg_cancel, zpow_zero, one_mul]
      have himg : tensorRightMap k K F f =
          (algebraMap A F_K π) ^ m * algebraMap A F_K (1 ⊗ₜ[k] ⟨u, hu_int⟩) := by
        rw [hf_eq, map_mul, map_zpow₀]
        change algebraMap (K ⊗[k] F) F_K (1 ⊗ₜ[k] t_P) ^ m *
            algebraMap (K ⊗[k] F) F_K (1 ⊗ₜ[k] u) =
          algebraMap (K ⊗[k] F) F_K (j_P π) ^ m *
            algebraMap (K ⊗[k] F) F_K (j_P (1 ⊗ₜ[k] ⟨u, hu_int⟩))
        rw [hπ_img, hj_tmul]
      have h1u0 : (1 ⊗ₜ[k] ⟨u, hu_int⟩ : A) ≠ 0 := fun h ↦ h1u_notP (h ▸ Ideal.zero_mem _)
      have h1uF : algebraMap A F_K (1 ⊗ₜ[k] ⟨u, hu_int⟩) ≠ 0 := (map_ne_zero_iff _ hφ_inj).mpr h1u0
      rw [himg, Q.ord_mul (zpow_ne_zero m hπF) h1uF, Q.ord_zpow,
        hQord _ hπF, hπ_val, hQord _ h1uF, gaussValInt_algebraMap hπ0 hP hsep h1u0,
        (gaussValNat_eq_zero_iff hπ0 hsep h1u0).mpr h1u_notP]
      simp [m]
  · intro Q' hQ'int hpos
    obtain ⟨htens, hπpos⟩ := constPlace_unique_aux P ht_P ht0 Q' hQ'int hpos
    have hAQ' : ∀ a : A, algebraMap A F_K a ∈ Q'.integers := fun a ↦ by
      induction a using TensorProduct.inductionOn with
      | tmul c x =>
        change algebraMap (K ⊗[k] F) F_K (j_P (c ⊗ₜ[k] x)) ∈ Q'.integers
        rw [hj_tmul]; exact htens c x
      | add a₁ a₂ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
    have hπQ' : 0 < Q'.ord (algebraMap A F_K π) := by
      change 0 < Q'.ord (algebraMap (K ⊗[k] F) F_K (j_P π))
      rw [hπ_img]; exact hπpos
    exact hQuniq Q' hAQ' hπQ'
  · intro u m hm i hi
    rcases eq_or_ne u 0 with rfl | hu0
    · exfalso; simp at hi
    · let u' : K ⊗[k] F := (1 ⊗ₜ[k] (t_P ^ (-m))) * u
      have hu'_coord : tensorBasisCoord b i u' = t_P ^ (-m) * tensorBasisCoord b i u :=
        tensorBasisCoord_one_tmul_mul b i (t_P ^ (-m)) u
      have hu'0 : u' ≠ 0 := fun h ↦ by
        rw [h, map_zero] at hu'_coord; exact mul_ne_zero (zpow_ne_zero (-m) ht0) hi hu'_coord.symm
      have hu'F : algebraMap (K ⊗[k] F) F_K u' ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective (K ⊗[k] F) F_K)).mpr hu'0
      have hu'_ord : 0 ≤ Q.ord (algebraMap (K ⊗[k] F) F_K u') := by
        have htm : algebraMap (K ⊗[k] F) F_K (1 ⊗ₜ[k] (t_P ^ (-m))) =
            (algebraMap A F_K π) ^ (-m) := by
          change tensorRightMap k K F (t_P ^ (-m)) =
            (algebraMap (K ⊗[k] F) F_K (j_P π)) ^ (-m)
          rw [map_zpow₀, tensorRightMap_apply, hπ_img]
        have huF : algebraMap (K ⊗[k] F) F_K u ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective (K ⊗[k] F) F_K)).mpr hu0
        have hQord_pi : Q.ord (algebraMap A F_K π) = 1 := (hQord _ hπF).trans hπ_val
        have hu'_eq' : algebraMap (K ⊗[k] F) F_K u' =
            (algebraMap A F_K π) ^ (-m) * algebraMap (K ⊗[k] F) F_K u := by
          rw [← htm]; exact map_mul _ _ _
        rw [hu'_eq', Q.ord_mul (zpow_ne_zero (-m) hπF) huF, Q.ord_zpow, hQord_pi]
        dsimp only [F_K] at *; omega
      obtain ⟨r, a, ha⟩ := hclear u'
      have ha0 : a ≠ 0 := fun h0 ↦ by
        rw [h0, map_zero] at ha; exact (mul_eq_zero.mp ha.symm).elim (htn_ne r) hu'0
      have hgn_a : r ≤ gaussValNat hsep a ha0 := by
        have haF : algebraMap A F_K a ≠ 0 := (map_ne_zero_iff _ hφ_inj).mpr ha0
        have hQord_pi : Q.ord (algebraMap A F_K π) = 1 := (hQord _ hπF).trans hπ_val
        have hqa : Q.ord (algebraMap A F_K a) = (gaussValNat hsep a ha0 : ℤ) :=
          (hQord _ haF).trans (gaussValInt_algebraMap hπ0 hP hsep ha0)
        have haF_eq : algebraMap A F_K a =
            (algebraMap A F_K π) ^ r * algebraMap (K ⊗[k] F) F_K u' := by
          change algebraMap (K ⊗[k] F) F_K (j_P a) =
            (algebraMap (K ⊗[k] F) F_K (j_P π)) ^ r * _
          rw [ha, map_mul, map_pow, hπ_img]
        have hord_mul : Q.ord (algebraMap A F_K a) =
            (r : ℤ) * Q.ord (algebraMap A F_K π) + Q.ord (algebraMap (K ⊗[k] F) F_K u') := by
          rw [haF_eq, Q.ord_mul (pow_ne_zero r hπF) hu'F, Q.ord_pow]
        rw [hQord_pi, mul_one] at hord_mul
        omega
      obtain ⟨w, -, hw⟩ := exists_gauss_factor hsep ha0
      obtain ⟨a', ha_eq⟩ : ∃ a' : A, a = π ^ r * a' :=
        ⟨π ^ (gaussValNat hsep a ha0 - r) * w, by
          rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hgn_a]; exact hw⟩
      have hu'_eq : u' = j_P a' :=
        mul_left_cancel₀ (htn_ne r) (by rw [← ha, ha_eq, map_mul, map_pow, hπ_img])
      have hmem : tensorBasisCoord (M := F) b i u' ∈ P.integers := by
        rw [hu'_eq, hj_coord i a']
        exact (tensorBasisCoord (M := P.integers) b i a').2
      have hord_nn : (0 : ℤ) ≤ P.ord (tensorBasisCoord (M := F) b i u') :=
        P.mem_integers_iff_ord_nonneg.mp hmem
      rw [hu'_coord] at hord_nn
      have hord_prod : P.ord (t_P ^ (-m) * tensorBasisCoord (M := F) b i u) =
          (-m) * P.ord t_P + P.ord (tensorBasisCoord (M := F) b i u) := by
        rw [P.ord_mul (zpow_ne_zero (-m) ht0) hi, P.ord_zpow]
      rw [hord_prod, ht_P] at hord_nn
      omega

/-- Unique constant place `constPlace hF K hFK P` of `FractionRing (K ⊗[k] F)` extending
`P : Place k F` across an arbitrary (possibly transcendental) constant extension `K / k`. -/
noncomputable def constPlace {k F : Type*} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (K : Type*) [Field K] [Algebra k K] [IsDomain (K ⊗[k] F)]
    (hFK : IsFunctionField K (FractionRing (K ⊗[k] F))) (P : Place k F) :
    Place K (FractionRing (K ⊗[k] F)) :=
  (exists_constPlace_spec hF K hFK P).choose

theorem constPlace_degree {k F : Type*} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (K : Type*) [Field K] [Algebra k K] [IsDomain (K ⊗[k] F)]
    (hFK : IsFunctionField K (FractionRing (K ⊗[k] F))) (P : Place k F) :
    (constPlace hF K hFK P).degree = 1 :=
  (exists_constPlace_spec hF K hFK P).choose_spec.1

theorem constPlace_ord_tensorRightMap {k F : Type*} [Field k] [IsAlgClosed k] [Field F]
    [Algebra k F] (hF : IsFunctionField k F) (K : Type*) [Field K] [Algebra k K]
    [IsDomain (K ⊗[k] F)] (hFK : IsFunctionField K (FractionRing (K ⊗[k] F)))
    (P : Place k F) (f : F) :
    (constPlace hF K hFK P).ord (tensorRightMap k K F f) = P.ord f :=
  (exists_constPlace_spec hF K hFK P).choose_spec.2.1 f

theorem constPlace_unique {k F : Type*} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (K : Type*) [Field K] [Algebra k K] [IsDomain (K ⊗[k] F)]
    (hFK : IsFunctionField K (FractionRing (K ⊗[k] F))) (P : Place k F)
    (Q : Place K (FractionRing (K ⊗[k] F)))
    (hint : ∀ f ∈ P.integers, tensorRightMap k K F f ∈ Q.integers)
    (hpos : ∃ f ∈ P.integers, 0 < P.ord f ∧ 0 < Q.ord (tensorRightMap k K F f)) :
    Q = constPlace hF K hFK P :=
  (exists_constPlace_spec hF K hFK P).choose_spec.2.2.1 Q hint hpos

theorem constPlace_ord_le_tensorBasisCoord {k F : Type*} [Field k] [IsAlgClosed k] [Field F]
    [Algebra k F] (hF : IsFunctionField k F) (K : Type*) [Field K] [Algebra k K]
    [IsDomain (K ⊗[k] F)] (hFK : IsFunctionField K (FractionRing (K ⊗[k] F)))
    (P : Place k F) (u : K ⊗[k] F) (m : ℤ)
    (hm : m ≤ (constPlace hF K hFK P).ord (algebraMap (K ⊗[k] F) (FractionRing (K ⊗[k] F)) u))
    (i : Module.Basis.ofVectorSpaceIndex k K)
    (hi : tensorBasisCoord (Module.Basis.ofVectorSpace k K) i u ≠ 0) :
    m ≤ P.ord (tensorBasisCoord (Module.Basis.ofVectorSpace k K) i u) :=
  (exists_constPlace_spec hF K hFK P).choose_spec.2.2.2 u m hm i hi

theorem constPlace_injective {k F : Type*} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (K : Type*) [Field K] [Algebra k K] [IsDomain (K ⊗[k] F)]
    (hFK : IsFunctionField K (FractionRing (K ⊗[k] F))) :
    Function.Injective (constPlace hF K hFK) := fun P₁ P₂ h ↦ by
  refine Place.eq_of_integers_le fun f hf ↦ ?_
  rw [P₂.mem_integers_iff_ord_nonneg, ← constPlace_ord_tensorRightMap hF K hFK P₂, ← h,
    constPlace_ord_tensorRightMap]
  exact P₁.mem_integers_iff_ord_nonneg.mp hf

/-- Constant-divisor embedding `constDiv : Divisor k F →+ Divisor K (FractionRing (K ⊗[k] F))`. -/
noncomputable def constDiv {k F : Type*} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (K : Type*) [Field K] [Algebra k K] [IsDomain (K ⊗[k] F)]
    (hFK : IsFunctionField K (FractionRing (K ⊗[k] F))) :
    Divisor k F →+ Divisor K (FractionRing (K ⊗[k] F)) :=
  Finsupp.mapDomain.addMonoidHom (constPlace hF K hFK)

@[simp]
theorem coeff_constDiv_constPlace {k F : Type*} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (K : Type*) [Field K] [Algebra k K] [IsDomain (K ⊗[k] F)]
    (hFK : IsFunctionField K (FractionRing (K ⊗[k] F))) (D : Divisor k F) (P : Place k F) :
    (constDiv hF K hFK D).coeff (constPlace hF K hFK P) = D.coeff P :=
  Finsupp.mapDomain_apply_of_injective (constPlace_injective hF K hFK) D P

theorem coeff_constDiv_of_not_range {k F : Type*} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (K : Type*) [Field K] [Algebra k K] [IsDomain (K ⊗[k] F)]
    (hFK : IsFunctionField K (FractionRing (K ⊗[k] F))) (D : Divisor k F)
    {Q : Place K (FractionRing (K ⊗[k] F))} (hQ : ∀ P : Place k F, Q ≠ constPlace hF K hFK P) :
    (constDiv hF K hFK D).coeff Q = 0 :=
  Finsupp.mapDomain_of_notMem_range D Q (fun ⟨P, hP⟩ ↦ hQ P hP.symm)

@[simp]
theorem constDiv_ofPoint {k F : Type*} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (K : Type*) [Field K] [Algebra k K] [IsDomain (K ⊗[k] F)]
    (hFK : IsFunctionField K (FractionRing (K ⊗[k] F))) (P : Place k F) :
    constDiv hF K hFK (WeilDivisor.ofPoint P) = WeilDivisor.ofPoint (constPlace hF K hFK P) := by
  refine WeilDivisor.ext fun Q ↦ ?_
  by_cases hQ : ∃ P' : Place k F, Q = constPlace hF K hFK P'
  · obtain ⟨P', rfl⟩ := hQ
    rw [coeff_constDiv_constPlace]
    by_cases hPP' : P' = P
    · subst hPP'; simp
    · rw [WeilDivisor.coeff_ofPoint_of_ne hPP',
        WeilDivisor.coeff_ofPoint_of_ne (fun h ↦ hPP' (constPlace_injective hF K hFK h))]
  · push Not at hQ
    rw [coeff_constDiv_of_not_range hF K hFK _ hQ, WeilDivisor.coeff_ofPoint_of_ne (hQ P)]

theorem degree_constDiv {k F : Type*} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (K : Type*) [Field K] [Algebra k K] [IsDomain (K ⊗[k] F)]
    (hFK : IsFunctionField K (FractionRing (K ⊗[k] F))) (D : Divisor k F) :
    Divisor.degree (constDiv hF K hFK D) = Divisor.degree D := by
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D₁ D₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | single P n =>
    rw [WeilDivisor.single_eq_zsmul_ofPoint, map_zsmul, constDiv_ofPoint,
      Divisor.degree_zsmul, Divisor.degree_zsmul, Divisor.degree_ofPoint, Divisor.degree_ofPoint,
      constPlace_degree, P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF]

theorem tensorRightMap_mem_integers_of_ne_constPlace {k F : Type*} [Field k] [IsAlgClosed k]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) (K : Type*) [Field K] [Algebra k K]
    [IsDomain (K ⊗[k] F)] (hFK : IsFunctionField K (FractionRing (K ⊗[k] F)))
    {Q : Place K (FractionRing (K ⊗[k] F))} (hQ : ∀ P : Place k F, Q ≠ constPlace hF K hFK P)
    (f : F) : tensorRightMap k K F f ∈ Q.integers := by
  by_contra hf
  let B : ValuationSubring F := Q.integers.comap (tensorRightMap k K F).toRingHom
  have hkB : ∀ c : k, algebraMap k F c ∈ B := fun c ↦ by
    change tensorRightMap k K F (algebraMap k F c) ∈ Q.integers
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply k K (FractionRing (K ⊗[k] F))]
    exact Q.algebraMap_mem_integers _
  have hBtop : B ≠ ⊤ := fun htop ↦ hf (by
    have h1 : f ∈ B := by rw [htop]; exact ValuationSubring.mem_top f
    exact h1)
  let P : Place k F := Place.ofValuationSubring hF hkB hBtop
  have hPint : P.integers = B := Place.integers_ofValuationSubring hF hkB hBtop
  have hfinv_mem : f⁻¹ ∈ P.integers := by
    rw [hPint]; change tensorRightMap k K F f⁻¹ ∈ Q.integers
    rw [map_inv₀]; exact (Q.integers.mem_or_inv_mem (tensorRightMap k K F f)).resolve_left hf
  have hfinv_pos : 0 < P.ord f⁻¹ := by
    have hnot : f ∉ P.integers := fun h ↦ by rw [hPint] at h; exact hf h
    have hneg : P.ord f < 0 := lt_of_not_ge (P.mem_integers_iff_ord_nonneg.not.mp hnot)
    rw [P.ord_inv]; omega
  have hQfinv : 0 < Q.ord (tensorRightMap k K F f⁻¹) := by
    have hneg : Q.ord (tensorRightMap k K F f) < 0 :=
      lt_of_not_ge (Q.mem_integers_iff_ord_nonneg.not.mp hf)
    rw [map_inv₀, Q.ord_inv]; omega
  exact hQ P (constPlace_unique hF K hFK P Q
    (fun g hg ↦ by rw [hPint] at hg; exact hg) ⟨f⁻¹, hfinv_mem, hfinv_pos, hQfinv⟩)

/-- A `k`-linearly independent family in `F` remains `K`-linearly independent in
`FractionRing (K ⊗[k] F)` via `f ↦ 1 ⊗ f`. -/
theorem linearIndependent_tensorRightMap {k K F ι : Type*} [Field k] [Field K] [Field F]
    [Algebra k K] [Algebra k F] {v : ι → F}
    (hv : LinearIndependent k v) :
    LinearIndependent K (fun i ↦ tensorRightMap k K F (v i)) := by
  classical
  set b := Module.Basis.ofVectorSpace k K
  rw [linearIndependent_iff']
  intro s g hsum
  have hten : ∑ j ∈ s, g j ⊗ₜ[k] v j = (0 : K ⊗[k] F) := by
    apply IsFractionRing.injective (K ⊗[k] F) (FractionRing (K ⊗[k] F))
    rw [map_zero, map_sum]
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hsum
    rw [Algebra.smul_def, tensorRightMap_apply, IsScalarTower.algebraMap_apply K (K ⊗[k] F),
      Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  intro j hj
  apply b.repr.injective
  ext i
  have hci := congrArg (tensorBasisCoord b i) hten
  rw [map_sum, map_zero] at hci
  simp_rw [tensorBasisCoord_tmul] at hci
  exact (linearIndependent_iff'.mp hv s (fun l ↦ b.repr (g l) i) hci j hj).trans (by simp)

/-- Every monic polynomial in `K[X]` whose irreducible factors each divide some nonzero polynomial
over an algebraically closed subfield `k` already comes from `k[X]`. -/
private theorem exists_map_eq_of_forall_irreducible_dvd_map {k K : Type*} [Field k] [IsAlgClosed k]
    [Field K] [Algebra k K] {v : Polynomial K} (hv : v.Monic)
    (hfac : ∀ p : Polynomial K, Irreducible p → p ∣ v →
      ∃ g : Polynomial k, g ≠ 0 ∧ p ∣ g.map (algebraMap k K)) :
    ∃ v₀ : Polynomial k, v₀.Monic ∧ v₀.map (algebraMap k K) = v := by
  classical
  induction hn : v.natDegree using Nat.strong_induction_on generalizing v with
  | ind d ih =>
    rcases eq_or_ne d 0 with rfl | hd0
    · exact ⟨1, Polynomial.monic_one, by
        rw [Polynomial.map_one, Polynomial.eq_one_of_monic_natDegree_zero hv hn]⟩
    · have hnotu : ¬ IsUnit v := fun hu ↦
        hd0 (hn.symm.trans (Polynomial.natDegree_eq_zero_of_isUnit hu))
      obtain ⟨p, hp_irr, hp_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnotu hv.ne_zero
      obtain ⟨g, hg0, hpg⟩ := hfac p hp_irr hp_dvd
      have hroot : ∃ c : k, p ∣ Polynomial.X - Polynomial.C (algebraMap k K c) := by
        have hg_eq : g = Polynomial.C g.leadingCoeff *
            (g.roots.map fun a ↦ Polynomial.X - Polynomial.C a).prod :=
          (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
            (Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits g))).symm
        have hmap : g.map (algebraMap k K) = Polynomial.C (algebraMap k K g.leadingCoeff) *
            (g.roots.map fun a ↦ Polynomial.X - Polynomial.C (algebraMap k K a)).prod := by
          conv_lhs => rw [hg_eq]
          rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod, Multiset.map_map]
          congr 2; ext a; simp
        rw [hmap] at hpg
        have hlc : IsUnit (Polynomial.C (algebraMap k K g.leadingCoeff)) :=
          Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr
            ((map_ne_zero_iff _ (algebraMap k K).injective).mpr
              (Polynomial.leadingCoeff_ne_zero.mpr hg0)))
        have hpdvd_prod :
            p ∣ (g.roots.map fun a ↦ Polynomial.X - Polynomial.C (algebraMap k K a)).prod :=
          (hp_irr.prime.dvd_mul.mp hpg).resolve_left
            (fun h ↦ hp_irr.not_isUnit (isUnit_of_dvd_unit h hlc))
        have hdvd_ms : ∀ s : Multiset (Polynomial K), p ∣ s.prod → ∃ q ∈ s, p ∣ q := fun s ↦ by
          induction s using Multiset.induction_on with
          | empty => intro h; exact absurd (isUnit_of_dvd_one h) hp_irr.not_isUnit
          | cons a t ih =>
            rw [Multiset.prod_cons]; intro h
            rcases hp_irr.prime.dvd_mul.mp h with hpa | hpt
            · exact ⟨a, Multiset.mem_cons_self a t, hpa⟩
            · obtain ⟨q, hqt, hpq⟩ := ih hpt; exact ⟨q, Multiset.mem_cons_of_mem hqt, hpq⟩
        obtain ⟨q, hq_mem, hpq⟩ := hdvd_ms _ hpdvd_prod
        obtain ⟨c, -, rfl⟩ := Multiset.mem_map.mp hq_mem
        exact ⟨c, hpq⟩
      obtain ⟨c, hpc⟩ := hroot
      have hlin_irr : Irreducible (Polynomial.X - Polynomial.C (algebraMap k K c)) :=
        Polynomial.irreducible_X_sub_C _
      have hlin_dvd : Polynomial.X - Polynomial.C (algebraMap k K c) ∣ v := by
        have ⟨u, hu⟩ := hpc
        have hu_u : IsUnit u := (hlin_irr.isUnit_or_isUnit hu).resolve_left hp_irr.not_isUnit
        exact (associated_of_dvd_dvd hpc ⟨((hu_u.unit⁻¹ : (Polynomial K)ˣ) : Polynomial K), by
          rw [hu, mul_assoc]; simp⟩).symm.dvd.trans hp_dvd
      obtain ⟨w, hw⟩ := hlin_dvd
      have hlin_mon : (Polynomial.X - Polynomial.C (algebraMap k K c)).Monic :=
        Polynomial.monic_X_sub_C _
      have hw_mon : w.Monic := by
        have h1 := hv
        rw [hw, Polynomial.Monic, Polynomial.leadingCoeff_mul, hlin_mon.leadingCoeff, one_mul] at h1
        exact h1
      have hw_deg : w.natDegree < d := by
        have hdeg := Polynomial.natDegree_mul hlin_mon.ne_zero hw_mon.ne_zero
        rw [← hw, hn, Polynomial.natDegree_X_sub_C] at hdeg; omega
      obtain ⟨w₀, hw₀_mon, hw₀_eq⟩ := ih w.natDegree hw_deg hw_mon
        (fun q hq hqw ↦ hfac q hq (hw ▸ dvd_mul_of_dvd_right hqw _)) rfl
      refine ⟨(Polynomial.X - Polynomial.C c) * w₀, (Polynomial.monic_X_sub_C c).mul hw₀_mon, ?_⟩
      rw [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, hw₀_eq, hw]

section RiemannRochBaseChange

attribute [local instance] Algebra.TensorProduct.rightAlgebra
  Algebra.TensorProduct.right_isScalarTower

private theorem trace_mem_range_tensor_of_mem_riemannRochSpace {k F K : Type*} [Field k]
    [CharZero k] [IsAlgClosed k] [Field F] [Algebra k F] (hF : IsFunctionField k F)
    [Field K] [Algebra k K] [IsDomain (K ⊗[k] F)]
    (hFK : IsFunctionField K (FractionRing (K ⊗[k] F)))
    [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F]
    [Algebra (RatFunc K) (FractionRing (K ⊗[k] F))]
    [IsScalarTower K (RatFunc K) (FractionRing (K ⊗[k] F))]
    [FiniteDimensional (RatFunc K) (FractionRing (K ⊗[k] F))]
    [Algebra (RatFunc k) (RatFunc K)] [IsScalarTower k (RatFunc k) (RatFunc K)]
    [Algebra (RatFunc k) (FractionRing (K ⊗[k] F))]
    [IsScalarTower (RatFunc k) F (FractionRing (K ⊗[k] F))]
    [IsScalarTower (RatFunc k) (RatFunc K) (FractionRing (K ⊗[k] F))]
    {x : F}
    (hxK_map : algebraMap (RatFunc K) (FractionRing (K ⊗[k] F)) RatFunc.X =
      algebraMap F (FractionRing (K ⊗[k] F)) x)
    (hXK_map : algebraMap (RatFunc k) (RatFunc K) RatFunc.X = RatFunc.X)
    {D : Divisor k F} {z : FractionRing (K ⊗[k] F)}
    (hz : z ∈ riemannRochSpace (constDiv hF K hFK D)) (hz0 : z ≠ 0) (y : F) :
    algebraMap (RatFunc K) (FractionRing (K ⊗[k] F))
        (Algebra.trace (RatFunc K) (FractionRing (K ⊗[k] F))
          (z * algebraMap F (FractionRing (K ⊗[k] F)) y)) ∈
      (algebraMap (K ⊗[k] F) (FractionRing (K ⊗[k] F))).range := by
  let F_K := FractionRing (K ⊗[k] F)
  have hright_eq : ∀ f : F, algebraMap F F_K f = tensorRightMap k K F f := fun f ↦
    IsScalarTower.algebraMap_apply F (K ⊗[k] F) F_K f
  set r := Algebra.trace (RatFunc K) F_K (z * algebraMap F F_K y)
  have hfac : ∀ p : Polynomial K, Irreducible p → p ∣ r.denom →
      ∃ g : Polynomial k, g ≠ 0 ∧ p ∣ g.map (algebraMap k K) := by
    intro p hp hp_dvd
    by_contra hnone; push Not at hnone
    let q₀ := Place.adicOfIrreducible hp
    have hr_not : r ∉ q₀.integers := by
      intro hmem
      have hnum_not : ¬ p ∣ r.num := fun hpn ↦
        hp.not_isUnit (r.isCoprime_num_denom.isUnit_of_dvd' hpn hp_dvd)
      have hnum0 : r.num ≠ 0 := fun h0 ↦ hnum_not (h0 ▸ dvd_zero p)
      have hnum_ord : q₀.ord (algebraMap (Polynomial K) (RatFunc K) r.num) = 0 := by
        have hle := q₀.mem_integers_iff_ord_nonneg.mp (q₀.algebraMap_polynomial_mem_integers
          (Place.X_mem_integers_adicOfIrreducible hp) (by simp) r.num)
        by_contra hne
        have hpos : 0 < q₀.ord (algebraMap (Polynomial K) (RatFunc K) r.num) := by omega
        have hlt : q₀.valuation (algebraMap (Polynomial K) (RatFunc K) r.num) < 1 :=
          (q₀.valuation_lt_one_iff_ord_pos (by simpa using hnum0)).mpr hpos
        rw [Place.valuation_adicOfIrreducible] at hlt
        have hmemP := (IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem
          (IsDedekindDomain.HeightOneSpectrum.ofIrreducible hp) r.num).mp hlt
        rw [IsDedekindDomain.HeightOneSpectrum.ofIrreducible_asIdeal,
          Ideal.mem_span_singleton] at hmemP
        exact hnum_not hmemP
      have hden_pos : 0 < q₀.ord (algebraMap (Polynomial K) (RatFunc K) r.denom) := by
        obtain ⟨s, hs⟩ := hp_dvd
        have hs0 : s ≠ 0 := fun h ↦ r.denom_ne_zero (by rw [hs, h, mul_zero])
        rw [hs, map_mul, q₀.ord_mul (by simpa using hp.ne_zero) (by simpa using hs0),
          (Place.isUniformizer_iff_ord_eq_one q₀).mp (Place.isUniformizer_adicOfIrreducible hp)]
        have hs_nn := q₀.mem_integers_iff_ord_nonneg.mp (q₀.algebraMap_polynomial_mem_integers
          (Place.X_mem_integers_adicOfIrreducible hp) (by simp) s)
        omega
      have hr_eq : r = algebraMap (Polynomial K) (RatFunc K) r.num /
          algebraMap (Polynomial K) (RatFunc K) r.denom := (RatFunc.num_div_denom r).symm
      have hord_r := q₀.mem_integers_iff_ord_nonneg.mp hmem
      rw [hr_eq, q₀.ord_div (by simpa using hnum0) (by simpa using r.denom_ne_zero), hnum_ord]
        at hord_r
      omega
    have hint_zy : IsIntegral q₀.integers (z * algebraMap F F_K y) := by
      rw [Place.isIntegral_iff_forall_restrict_eq_mem_integers hFK q₀]
      intro Q hQ
      have hQ_ne : ∀ P : Place k F, Q ≠ constPlace hF K hFK P := by
        rintro P rfl
        obtain ⟨tP, htP, -⟩ := P.exists_ord_eq_one_and_forall_mem_ord_eq_zero ∅
        have hRk_int : ∀ w : RatFunc k, algebraMap (RatFunc k) F_K w ∈
            (constPlace hF K hFK P).integers := fun w ↦ by
          rw [IsScalarTower.algebraMap_apply (RatFunc k) (RatFunc K) F_K,
            ← Place.mem_integers_restrict_iff K (RatFunc K) (constPlace hF K hFK P), hQ]
          have hmap (s : Polynomial k) :
              algebraMap (RatFunc k) (RatFunc K) (algebraMap (Polynomial k) (RatFunc k) s) =
                algebraMap (Polynomial K) (RatFunc K) (s.map (algebraMap k K)) := by
            induction s using Polynomial.induction_on' with
            | add s₁ s₂ h₁ h₂ => rw [Polynomial.map_add, map_add, map_add, map_add, h₁, h₂]
            | monomial n c =>
              rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C,
                Polynomial.map_pow, Polynomial.map_X, map_mul, map_pow, map_mul, map_pow,
                map_mul, map_pow, Polynomial.C_eq_algebraMap, Polynomial.C_eq_algebraMap,
                ← IsScalarTower.algebraMap_apply k (Polynomial k) (RatFunc k),
                ← IsScalarTower.algebraMap_apply K (Polynomial K) (RatFunc K),
                RatFunc.algebraMap_X, RatFunc.algebraMap_X,
                ← IsScalarTower.algebraMap_apply k (RatFunc k) (RatFunc K),
                IsScalarTower.algebraMap_apply k K (RatFunc K), hXK_map]
          have hw_eq : algebraMap (RatFunc k) (RatFunc K) w =
              algebraMap (Polynomial K) (RatFunc K) (w.num.map (algebraMap k K)) /
              algebraMap (Polynomial K) (RatFunc K) (w.denom.map (algebraMap k K)) := by
            conv_lhs => rw [← RatFunc.num_div_denom w]
            rw [map_div₀, hmap, hmap]
          rw [hw_eq, div_eq_mul_inv]
          refine mul_mem (q₀.algebraMap_polynomial_mem_integers
            (Place.X_mem_integers_adicOfIrreducible hp) (by simp) _) ?_
          rw [q₀.mem_integers_iff_ord_nonneg, q₀.ord_inv]
          have hd_ord : q₀.ord (algebraMap (Polynomial K) (RatFunc K)
              (w.denom.map (algebraMap k K))) = 0 := by
            have hle := q₀.mem_integers_iff_ord_nonneg.mp (q₀.algebraMap_polynomial_mem_integers
              (Place.X_mem_integers_adicOfIrreducible hp) (by simp)
              (w.denom.map (algebraMap k K)))
            by_contra hne
            have hpos : 0 < q₀.ord (algebraMap (Polynomial K) (RatFunc K)
                (w.denom.map (algebraMap k K))) := by omega
            have hlt := (q₀.valuation_lt_one_iff_ord_pos (by
              simpa [Polynomial.map_eq_zero_iff (algebraMap k K).injective] using
                w.denom_ne_zero)).mpr hpos
            rw [Place.valuation_adicOfIrreducible] at hlt
            have hmemP := (IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem
              (IsDedekindDomain.HeightOneSpectrum.ofIrreducible hp) _).mp hlt
            rw [IsDedekindDomain.HeightOneSpectrum.ofIrreducible_asIdeal,
              Ideal.mem_span_singleton] at hmemP
            exact hnone w.denom w.denom_ne_zero hmemP
          omega
        have hF_int : algebraMap F F_K tP⁻¹ ∈ (constPlace hF K hFK P).integers :=
          (constPlace hF K hFK P).mem_integers_of_isIntegral (R := RatFunc k) hRk_int
            ((Algebra.IsIntegral.isIntegral (R := RatFunc k) tP⁻¹).map
              (IsScalarTower.toAlgHom (RatFunc k) F F_K))
        have hnn := (constPlace hF K hFK P).mem_integers_iff_ord_nonneg.mp hF_int
        rw [hright_eq tP⁻¹, constPlace_ord_tensorRightMap, P.ord_inv, htP] at hnn; omega
      have hzQ : z ∈ Q.integers := by
        have hord := (mem_riemannRochSpace_iff_neg_le_ord hz0).mp hz Q
        rw [coeff_constDiv_of_not_range hF K hFK D hQ_ne, neg_zero] at hord
        exact Q.mem_integers_iff_ord_nonneg.mpr hord
      rw [hright_eq y]
      exact mul_mem hzQ (tensorRightMap_mem_integers_of_ne_constPlace hF K hFK hQ_ne y)
    have hr_int : IsIntegral q₀.integers r := Algebra.isIntegral_trace hint_zy
    obtain ⟨⟨r', hr'⟩, hr'eq⟩ := IsIntegrallyClosedIn.isIntegral_iff.mp hr_int
    exact hr_not (hr'eq ▸ hr')
  obtain ⟨v₀, -, hv₀_eq⟩ := exists_map_eq_of_forall_irreducible_dvd_map r.monic_denom hfac
  have hr_eq : algebraMap (RatFunc K) F_K r =
      algebraMap (RatFunc K) F_K (algebraMap (Polynomial K) (RatFunc K) r.num) *
        (algebraMap (RatFunc K) F_K (algebraMap (Polynomial K) (RatFunc K) r.denom))⁻¹ := by
    rw [← div_eq_mul_inv, ← map_div₀, RatFunc.num_div_denom]
  rw [hr_eq, ← hv₀_eq]
  have hpoly_mem (s : Polynomial K) :
      algebraMap (RatFunc K) F_K (algebraMap (Polynomial K) (RatFunc K) s) ∈
        (algebraMap (K ⊗[k] F) F_K).range := by
    induction s using Polynomial.induction_on' with
    | add s₁ s₂ h₁ h₂ => rw [map_add, map_add]; exact add_mem h₁ h₂
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
        Polynomial.C_eq_algebraMap, ← IsScalarTower.algebraMap_apply K (Polynomial K) (RatFunc K),
        RatFunc.algebraMap_X, ← IsScalarTower.algebraMap_apply K (RatFunc K) F_K, hxK_map]
      refine ⟨c ⊗ₜ[k] (x ^ n), ?_⟩
      rw [show (c ⊗ₜ[k] (x ^ n) : K ⊗[k] F) = (c ⊗ₜ[k] 1) * (1 ⊗ₜ[k] x) ^ n by
          rw [one_tmul_pow, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul],
        map_mul, map_pow]
      rfl
  have hden_mem : (algebraMap (RatFunc K) F_K (algebraMap (Polynomial K) (RatFunc K)
      (v₀.map (algebraMap k K))))⁻¹ ∈ (algebraMap (K ⊗[k] F) F_K).range := by
    have hv₀_eq' : ∀ s : Polynomial k, algebraMap (RatFunc K) F_K
        (algebraMap (Polynomial K) (RatFunc K) (s.map (algebraMap k K))) =
        algebraMap F F_K (Polynomial.aeval x s) := fun s ↦ by
      induction s using Polynomial.induction_on' with
      | add s₁ s₂ h₁ h₂ =>
        rw [Polynomial.map_add, map_add, map_add, Polynomial.aeval_add, map_add, h₁, h₂]
      | monomial n c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C,
          Polynomial.map_pow, Polynomial.map_X, map_mul, map_pow, map_mul, map_pow,
          Polynomial.C_eq_algebraMap,
          ← IsScalarTower.algebraMap_apply K (Polynomial K) (RatFunc K), RatFunc.algebraMap_X,
          ← IsScalarTower.algebraMap_apply K (RatFunc K) F_K, hxK_map,
          Polynomial.aeval_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow, map_mul, map_pow,
          ← IsScalarTower.algebraMap_apply k K F_K, ← IsScalarTower.algebraMap_apply k F F_K]
    rw [hv₀_eq' v₀, ← map_inv₀]
    exact ⟨1 ⊗ₜ[k] (Polynomial.aeval x v₀)⁻¹, (hright_eq _).symm⟩
  exact mul_mem (hpoly_mem r.num) hden_mem

private theorem eq_sum_trace_dual_of_basis_map {R S F E ι : Type*} [Field R] [Field S] [Field F]
    [Field E] [Algebra R F] [Algebra S E] [Algebra R S] [Algebra F E] [Algebra R E]
    [IsScalarTower R S E] [IsScalarTower R F E] [FiniteDimensional R F] [Algebra.IsSeparable R F]
    [Fintype ι] [DecidableEq ι]
    (bF : Module.Basis ι R F) (bE : Module.Basis ι S E)
    (hb : ∀ i, bE i = algebraMap F E (bF i)) (z : E) :
    let bF_dual := (Algebra.traceForm R F).dualBasis (traceForm_nondegenerate R F) bF
    z = ∑ i, algebraMap S E (Algebra.trace S E (z * algebraMap F E (bF_dual i))) *
      algebraMap F E (bF i) := by
  intro bF_dual
  have htrace_compat (a : F) :
      Algebra.trace S E (algebraMap F E a) = algebraMap R S (Algebra.trace R F a) := by
    rw [Algebra.trace_eq_matrix_trace bE, Algebra.trace_eq_matrix_trace bF]
    simp only [Matrix.trace, Matrix.diag_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hrepr : bE.repr (algebraMap F E a * bE i) =
        (bF.repr (a * bF i)).mapRange (algebraMap R S) (map_zero _) := by
      apply bE.repr.symm.injective
      rw [LinearEquiv.symm_apply_apply, Module.Basis.repr_symm_apply,
        Finsupp.linearCombination_apply,
        Finsupp.sum_fintype _ _ (fun j ↦ zero_smul S (bE j)), hb, ← map_mul]
      conv_lhs => rw [← bF.sum_repr (a * bF i)]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finsupp.mapRange_apply, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply R F E,
        IsScalarTower.algebraMap_apply R S E, ← Algebra.smul_def, hb]
    have hmat := congrArg (fun f ↦ f i) hrepr
    simpa [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply] using hmat
  conv_lhs => rw [← bE.sum_repr z]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hb, Algebra.smul_def]
  congr 1
  conv_rhs => rw [← bE.sum_repr z]
  rw [Finset.sum_mul, map_sum, Finset.sum_eq_single i]
  · rw [smul_mul_assoc, map_smul, hb, ← map_mul, htrace_compat,
      show Algebra.trace R F (bF i * bF_dual i) = 1 by
        simpa [Algebra.traceForm_apply, mul_comm] using
          (Algebra.traceForm R F).apply_dualBasis_left (traceForm_nondegenerate R F) bF i i,
      map_one, smul_eq_mul, mul_one]
  · intro j _ hji
    rw [smul_mul_assoc, map_smul, hb, ← map_mul, htrace_compat,
      show Algebra.trace R F (bF j * bF_dual i) = 0 by
        simpa [Algebra.traceForm_apply, mul_comm, hji] using
          (Algebra.traceForm R F).apply_dualBasis_left (traceForm_nondegenerate R F) bF i j,
      map_zero, smul_zero]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- **Base-Change Theorem for Riemann–Roch Spaces across Arbitrary Constant Extensions**: over an
algebraically closed field `k` of characteristic zero and any (possibly transcendental) extension
`K / k`, `L(constDiv D)` is the `K`-span of `1 ⊗ L(D)`. -/
theorem riemannRochSpace_constDiv_eq_span {k F : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) (K : Type*) [Field K] [Algebra k K]
    [IsDomain (K ⊗[k] F)] (hFK : IsFunctionField K (FractionRing (K ⊗[k] F))) (D : Divisor k F) :
    riemannRochSpace (constDiv hF K hFK D) =
      Submodule.span K (tensorRightMap k K F '' (riemannRochSpace D : Set F)) := by
  classical
  let F_K := FractionRing (K ⊗[k] F)
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · intro z hz
    rcases eq_or_ne z 0 with rfl | hz0
    · exact Submodule.zero_mem _
    have hz_range : z ∈ (algebraMap (K ⊗[k] F) F_K).range := by
      have hright_eq : ∀ f : F, algebraMap F F_K f = tensorRightMap k K F f := fun f ↦
        IsScalarTower.algebraMap_apply F (K ⊗[k] F) F_K f
      obtain ⟨x, hx⟩ := hF.exists_transcendental
      have _ : FiniteDimensional k⟮x⟯ F := hF.finiteDimensional_adjoin hx
      have _ : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
      have _ : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
      have _ : CharZero F_K := charZero_of_injective_algebraMap (algebraMap K F_K).injective
      have H_disj : (IsScalarTower.toAlgHom k K F_K).fieldRange.LinearDisjoint F := by
        let i := IsScalarTower.toAlgHom k (K ⊗[k] F) F_K
        have H := (Subalgebra.LinearDisjoint.include_range k K F).map i
          (IsFractionRing.injective (K ⊗[k] F) F_K)
        rw [IntermediateField.linearDisjoint_iff, AlgHom.fieldRange_toSubalgebra]
        simpa only [← AlgHom.range_comp,
          show i.comp Algebra.TensorProduct.includeLeft = IsScalarTower.toAlgHom k K F_K from
            AlgHom.toRingHom_injective (IsScalarTower.algebraMap_eq K (K ⊗[k] F) F_K).symm,
          show i.comp Algebra.TensorProduct.includeRight = IsScalarTower.toAlgHom k F F_K from
            AlgHom.toRingHom_injective (IsScalarTower.algebraMap_eq F (K ⊗[k] F) F_K).symm] using H
      have hcomp_top : constantCompositum F K F_K = ⊤ := by
        rw [constantCompositum_def]
        have hs : (algebraMap (K ⊗[k] F) F_K).range =
            Subring.closure (Set.range (algebraMap F F_K) ∪ Set.range (algebraMap K F_K)) := by
          rw [RingHom.range_eq_map, ← Algebra.TensorProduct.closure_range_union_range_eq_top k K F,
            RingHom.map_closure, Set.image_union, ← Set.range_comp, ← Set.range_comp,
            show (algebraMap (K ⊗[k] F) F_K) ∘
                (Algebra.TensorProduct.includeLeft : K →ₐ[k] K ⊗[k] F) = algebraMap K F_K from
              funext fun c ↦ (IsScalarTower.algebraMap_apply K (K ⊗[k] F) F_K c).symm,
            show (algebraMap (K ⊗[k] F) F_K) ∘
                (Algebra.TensorProduct.includeRight : F →ₐ[k] K ⊗[k] F) = algebraMap F F_K from
              funext fun f ↦ (IsScalarTower.algebraMap_apply F (K ⊗[k] F) F_K f).symm,
            Set.union_comm]
        apply IntermediateField.toSubfield_injective
        rw [IntermediateField.adjoin_toSubfield,
          ← IsFractionRing.ringHom_fieldRange_eq_of_comp_eq_of_range_eq
            (f := RingHom.id F_K) (g := algebraMap (K ⊗[k] F) F_K) rfl hs]
        exact RingHom.fieldRange_eq_top_iff.mpr Function.surjective_id
      have hxK : Transcendental K (algebraMap F F_K x) := H_disj.transcendental_algebraMap hx
      have hxk : Transcendental k (algebraMap F F_K x) :=
        (transcendental_algebraMap_iff (algebraMap F F_K).injective).mpr hx
      let _ := ratFuncAlgebraOfTranscendental hx
      let _ := isScalarTower_ratFuncAlgebraOfTranscendental hx
      let _ : FiniteDimensional (RatFunc k) F := isFunctionField_iff_functionField.mp hF
      let _ := ratFuncAlgebraOfTranscendental hxK
      let _ := isScalarTower_ratFuncAlgebraOfTranscendental hxK
      let _ : FiniteDimensional (RatFunc K) F_K := isFunctionField_iff_functionField.mp hFK
      let _ := ratFuncAlgebraOfTranscendental hxk
      let _ := isScalarTower_ratFuncAlgebraOfTranscendental hxk
      let _ := isScalarTower_ratFuncAlgebraOfTranscendental_algebraMap (F' := F_K) hx
      have hXk : Transcendental k (RatFunc.X : RatFunc K) := fun halg ↦
        RatFunc.transcendental_X (halg.tower_top K)
      let _ := ratFuncAlgebraOfTranscendental hXk
      let _ := isScalarTower_ratFuncAlgebraOfTranscendental hXk
      let _ : IsScalarTower (RatFunc k) (RatFunc K) F_K :=
        isScalarTower_ratFunc_ratFunc_of_transcendental hxk hxK hXk
      have hsub_eq : (IsScalarTower.toAlgHom k (RatFunc k) F).fieldRange = k⟮x⟯ := by
        apply le_antisymm
        · rintro _ ⟨q, rfl⟩
          induction q using RatFunc.induction_on with
          | f p r _hr =>
            rw [map_div₀]
            have hpoly (s : Polynomial k) : algebraMap (RatFunc k) F
                (algebraMap (Polynomial k) (RatFunc k) s) ∈ k⟮x⟯ := by
              induction s using Polynomial.induction_on' with
              | add s₁ s₂ h₁ h₂ => rw [map_add, map_add]; exact add_mem h₁ h₂
              | monomial n c =>
                rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
                  Polynomial.C_eq_algebraMap,
                  ← IsScalarTower.algebraMap_apply k (Polynomial k) (RatFunc k),
                  RatFunc.algebraMap_X, ← IsScalarTower.algebraMap_apply k (RatFunc k) F,
                  algebraMap_ratFuncAlgebraOfTranscendental_X]
                exact mul_mem (IntermediateField.algebraMap_mem _ c)
                  (pow_mem (IntermediateField.mem_adjoin_simple_self k x) n)
            exact div_mem (hpoly p) (hpoly r)
        · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
          exact ⟨RatFunc.X, algebraMap_ratFuncAlgebraOfTranscendental_X hx⟩
      have hK_eq : IntermediateField.adjoin K (Set.range (algebraMap k⟮x⟯ F_K)) =
          (IsScalarTower.toAlgHom K (RatFunc K) F_K).fieldRange := by
        apply le_antisymm
        · rw [IntermediateField.adjoin_le_iff]
          rintro _ ⟨⟨y, hy⟩, rfl⟩
          rw [← hsub_eq] at hy
          obtain ⟨q, rfl⟩ := hy
          refine ⟨algebraMap (RatFunc k) (RatFunc K) q, ?_⟩
          change algebraMap (RatFunc K) F_K (algebraMap (RatFunc k) (RatFunc K) q) =
            algebraMap F F_K (algebraMap (RatFunc k) F q)
          rw [← IsScalarTower.algebraMap_apply (RatFunc k) (RatFunc K) F_K,
            ← IsScalarTower.algebraMap_apply (RatFunc k) F F_K]
        · rintro _ ⟨q, rfl⟩
          induction q using RatFunc.induction_on with
          | f p r _hr =>
            rw [map_div₀]
            have hx_mem : algebraMap F F_K x ∈
                IntermediateField.adjoin K (Set.range (algebraMap k⟮x⟯ F_K)) :=
              IntermediateField.subset_adjoin K _
                ⟨⟨x, IntermediateField.mem_adjoin_simple_self k x⟩, rfl⟩
            have hpoly (s : Polynomial K) : algebraMap (RatFunc K) F_K
                (algebraMap (Polynomial K) (RatFunc K) s) ∈
                IntermediateField.adjoin K (Set.range (algebraMap k⟮x⟯ F_K)) := by
              induction s using Polynomial.induction_on' with
              | add s₁ s₂ h₁ h₂ => rw [map_add, map_add]; exact add_mem h₁ h₂
              | monomial n c =>
                rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
                  Polynomial.C_eq_algebraMap,
                  ← IsScalarTower.algebraMap_apply K (Polynomial K) (RatFunc K),
                  RatFunc.algebraMap_X, ← IsScalarTower.algebraMap_apply K (RatFunc K) F_K,
                  algebraMap_ratFuncAlgebraOfTranscendental_X]
                exact mul_mem (IntermediateField.algebraMap_mem _ c) (pow_mem hx_mem n)
            exact div_mem (hpoly p) (hpoly r)
      let eRK : RatFunc K ≃ₐ[K] IntermediateField.adjoin K (Set.range (algebraMap k⟮x⟯ F_K)) :=
        (AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom K (RatFunc K) F_K)).trans
          (IntermediateField.equivOfEq hK_eq.symm)
      let eRk_sub : RatFunc k ≃ₐ[k] k⟮x⟯ :=
        (AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom k (RatFunc k) F)).trans
          (IntermediateField.equivOfEq hsub_eq)
      let bF := Module.finBasis (RatFunc k) F
      let bF_sub : Module.Basis (Fin (Module.finrank (RatFunc k) F)) k⟮x⟯ F :=
        Module.Basis.mk (v := bF)
          (by
            rw [linearIndependent_iff']
            intro s c hsum j hj
            have h0 : ∑ i ∈ s, eRk_sub.symm (c i) • bF i = 0 := by
              refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hsum
              rw [Algebra.smul_def, Algebra.smul_def]
              congr 1
              exact congrArg Subtype.val (eRk_sub.apply_symm_apply (c i))
            exact eRk_sub.symm.injective
              ((linearIndependent_iff'.mp bF.linearIndependent s _ h0 j hj).trans
                (map_zero _).symm))
          (by
            intro w _
            rw [← bF.sum_repr w]
            exact Submodule.sum_mem _ fun i _ ↦ by
              have hsmul : bF.repr w i • bF i = eRk_sub (bF.repr w i) • bF i := by
                rw [Algebra.smul_def, Algebra.smul_def]; rfl
              rw [hsmul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
      have hbF_sub (i : Fin (Module.finrank (RatFunc k) F)) : bF_sub i = bF i :=
        Module.Basis.mk_apply _ _ i
      let bFK_sub := constantExtensionBasisOfLinearDisjoint H_disj hcomp_top k⟮x⟯ bF_sub
      let bFK : Module.Basis (Fin (Module.finrank (RatFunc k) F)) (RatFunc K) F_K :=
        Module.Basis.mk (v := fun i ↦ algebraMap F F_K (bF i))
          (by
            rw [linearIndependent_iff']
            intro s c hsum j hj
            have h0 : ∑ i ∈ s, eRK (c i) • bFK_sub i = 0 := by
              refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hsum
              rw [Algebra.smul_def, Algebra.smul_def, constantExtensionBasisOfLinearDisjoint_apply,
                hbF_sub]
              rfl
            exact eRK.injective
              ((linearIndependent_iff'.mp bFK_sub.linearIndependent s _ h0 j hj).trans
                (map_zero _).symm))
          (by
            intro w _
            rw [← bFK_sub.sum_repr w]
            exact Submodule.sum_mem _ fun i _ ↦ by
              have hsmul : bFK_sub.repr w i • bFK_sub i = eRK.symm (bFK_sub.repr w i) •
                  algebraMap F F_K (bF i) := by
                rw [Algebra.smul_def, Algebra.smul_def,
                  constantExtensionBasisOfLinearDisjoint_apply, hbF_sub]
                congr 1
                exact (congrArg Subtype.val (eRK.apply_symm_apply (bFK_sub.repr w i))).symm
              rw [hsmul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
      have hz_sum := eq_sum_trace_dual_of_basis_map bF bFK (fun i ↦ Module.Basis.mk_apply _ _ i) z
      rw [hz_sum]
      exact sum_mem fun i _ ↦ mul_mem
        (trace_mem_range_tensor_of_mem_riemannRochSpace hF hFK
          (algebraMap_ratFuncAlgebraOfTranscendental_X hxK)
          (algebraMap_ratFuncAlgebraOfTranscendental_X hXk) hz hz0 _)
        ⟨1 ⊗ₜ[k] bF i, (hright_eq _).symm⟩
    -- Step 2: expand `z = ∑ b i ⊗ f_i` and use `constPlace_ord_le_tensorBasisCoord`.
    obtain ⟨u, rfl⟩ := hz_range
    set b := Module.Basis.ofVectorSpace k K
    obtain ⟨s, -, hs⟩ := exists_eq_sum_tensorBasisCoord b u
    have hcoord_mem (i : _) : tensorBasisCoord b i u ∈ riemannRochSpace D := by
      rcases eq_or_ne (tensorBasisCoord b i u) 0 with h0 | hi0
      · rw [h0]; exact zero_mem _
      · rw [mem_riemannRochSpace_iff_neg_le_ord hi0]
        intro P
        have hord_z := (mem_riemannRochSpace_iff_neg_le_ord hz0).mp hz (constPlace hF K hFK P)
        rw [coeff_constDiv_constPlace] at hord_z
        exact constPlace_ord_le_tensorBasisCoord hF K hFK P u (-D.coeff P) hord_z i hi0
    rw [hs, map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    have htmul : algebraMap (K ⊗[k] F) F_K (b i ⊗ₜ[k] tensorBasisCoord b i u) =
        b i • tensorRightMap k K F (tensorBasisCoord b i u) := by
      rw [Algebra.smul_def, tensorRightMap_apply, IsScalarTower.algebraMap_apply K (K ⊗[k] F) F_K,
        Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
        ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [htmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hcoord_mem i, rfl⟩)
  · rintro _ ⟨f, hf, rfl⟩
    rcases eq_or_ne f 0 with rfl | hfF
    · rw [map_zero]; exact zero_mem _
    · have hf0 : tensorRightMap k K F f ≠ 0 :=
        (map_ne_zero_iff _ (tensorRightMap k K F).injective).mpr hfF
      change tensorRightMap k K F f ∈ riemannRochSpace (constDiv hF K hFK D)
      rw [mem_riemannRochSpace_iff_neg_le_ord hf0]
      intro Q
      by_cases hQ : ∃ P : Place k F, Q = constPlace hF K hFK P
      · obtain ⟨P, rfl⟩ := hQ
        rw [constPlace_ord_tensorRightMap, coeff_constDiv_constPlace]
        exact (mem_riemannRochSpace_iff_neg_le_ord hfF).mp hf P
      · push Not at hQ
        rw [coeff_constDiv_of_not_range hF K hFK D hQ, neg_zero]
        exact Q.mem_integers_iff_ord_nonneg.mp
          (tensorRightMap_mem_integers_of_ne_constPlace hF K hFK hQ f)

end RiemannRochBaseChange

theorem dim_constDiv {k F : Type*} [Field k] [CharZero k] [IsAlgClosed k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (K : Type*) [Field K] [Algebra k K] [IsDomain (K ⊗[k] F)]
    (hFK : IsFunctionField K (FractionRing (K ⊗[k] F))) (D : Divisor k F) :
    Divisor.dim (constDiv hF K hFK D) = Divisor.dim D := by
  classical
  have _ := finiteDimensional_riemannRochSpace hF D
  let b := Module.finBasis k (riemannRochSpace D)
  have hli : LinearIndependent K (fun i ↦ tensorRightMap k K F (b i : F)) :=
    linearIndependent_tensorRightMap (b.linearIndependent.map' (riemannRochSpace D).subtype
      (Submodule.ker_subtype _))
  have hspan : Submodule.span K (Set.range fun i ↦ tensorRightMap k K F (b i : F)) =
      riemannRochSpace (constDiv hF K hFK D) := by
    rw [riemannRochSpace_constDiv_eq_span hF K hFK D]
    refine le_antisymm (Submodule.span_mono fun _ ⟨i, hi⟩ ↦ ⟨(b i : F), (b i).2, hi⟩)
      (Submodule.span_le.mpr fun _ ⟨f, hf, hfeq⟩ ↦ ?_)
    subst hfeq
    have hf' : f = ∑ i, b.repr ⟨f, hf⟩ i • (b i : F) := by
      have h1 := congrArg Subtype.val (b.sum_repr ⟨f, hf⟩).symm
      simpa only [Submodule.coe_sum, SetLike.val_smul] using h1
    rw [hf', map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [map_smul, ← algebraMap_smul K]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  rw [Divisor.dim_def, Divisor.dim_def, ← hspan, finrank_span_eq_card hli, Fintype.card_fin]

/-- Exactness of constants across arbitrary constant extensions: `K` is integrally closed in
`FractionRing (K ⊗[k] F)` over an algebraically closed field `k` of characteristic zero. -/
theorem isIntegrallyClosedIn_fractionRing_tensorProduct {k F : Type*} [Field k] [CharZero k]
    [IsAlgClosed k] [Field F] [Algebra k F] (hF : IsFunctionField k F) (K : Type*) [Field K]
    [Algebra k K] [IsDomain (K ⊗[k] F)] (hFK : IsFunctionField K (FractionRing (K ⊗[k] F))) :
    IsIntegrallyClosedIn K (FractionRing (K ⊗[k] F)) := by
  refine isIntegrallyClosedIn_iff_forall_isAlgebraic.mpr fun z hz ↦ ?_
  have hz0_mem : z ∈ riemannRochSpace (constDiv hF K hFK 0) := by
    rw [map_zero]
    rcases eq_or_ne z 0 with rfl | hz0
    · exact zero_mem _
    · rw [mem_riemannRochSpace_iff_neg_le_ord hz0]
      intro Q; rw [WeilDivisor.coeff_zero, neg_zero, Q.ord_eq_zero_of_isAlgebraic hz]
  rw [riemannRochSpace_constDiv_eq_span hF K hFK 0] at hz0_mem
  have hle : Submodule.span K
      (tensorRightMap k K F '' (riemannRochSpace (0 : Divisor k F) : Set F)) ≤
      (Algebra.linearMap K (FractionRing (K ⊗[k] F))).range := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨f, hf, rfl⟩
    have hf_alg : IsAlgebraic k f := by
      by_contra htr
      obtain ⟨P, hP⟩ := Place.exists_ord_pos hF (show Transcendental k f⁻¹ from fun h ↦ by
        exact htr (by simpa using h.inv))
      have hf0 : f ≠ 0 := fun h0 ↦ htr (h0 ▸ isAlgebraic_zero)
      have hnn := (mem_riemannRochSpace_iff_neg_le_ord hf0).mp hf P
      rw [WeilDivisor.coeff_zero, neg_zero] at hnn
      rw [P.ord_inv] at hP; omega
    obtain ⟨c, rfl⟩ :=
      isIntegrallyClosedIn_iff_forall_isAlgebraic.mp isIntegrallyClosedIn_of_isAlgClosed f hf_alg
    refine ⟨algebraMap k K c, ?_⟩
    change algebraMap K (FractionRing (K ⊗[k] F)) (algebraMap k K c) =
      tensorRightMap k K F (algebraMap k F c)
    rw [(tensorRightMap k K F).commutes, ← IsScalarTower.algebraMap_apply k K]
  exact hle hz0_mem

/-- **Genus Invariance across Arbitrary Constant Extensions**: over an algebraically closed field
`k` of characteristic zero and any (possibly transcendental) extension `K / k`,
`genus K (FractionRing (K ⊗[k] F)) = genus k F`. -/
theorem genus_fractionRing_tensorProduct_eq {k F : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) (K : Type*) [Field K] [Algebra k K]
    [IsDomain (K ⊗[k] F)] (hFK : IsFunctionField K (FractionRing (K ⊗[k] F))) :
    genus K (FractionRing (K ⊗[k] F)) = genus k F := by
  obtain ⟨c₁, hc₁⟩ := exists_forall_dim_eq_degree_add_one_sub_genus hF
    isIntegrallyClosedIn_of_isAlgClosed
  obtain ⟨c₂, hc₂⟩ := exists_forall_dim_eq_degree_add_one_sub_genus hFK
    (isIntegrallyClosedIn_fractionRing_tensorProduct hF K hFK)
  obtain ⟨P⟩ := Place.nonempty hF
  set n : ℕ := max c₁.toNat c₂.toNat + 1
  let D : Divisor k F := (n : ℤ) • WeilDivisor.ofPoint P
  have hdeg : Divisor.degree D = n := by
    simp [D, P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF]
  have h1 := hc₁ D (by rw [hdeg]; omega)
  have h2 := hc₂ (constDiv hF K hFK D) (by rw [degree_constDiv, hdeg]; omega)
  rw [dim_constDiv hF K hFK D, degree_constDiv] at h2
  omega

end ConstantExtensionPlaces

end PaperLib.GaloisRepresentation.ModularNewform.ConstantExtensionPlaces
