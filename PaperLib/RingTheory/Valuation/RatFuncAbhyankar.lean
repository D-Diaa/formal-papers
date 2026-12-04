module

public import PaperLib.RingTheory.Valuation.RatFuncMonomial
public import Mathlib.RingTheory.AlgebraicIndependent.Basic

import PaperLib.Algebra.Tropical.Valuation
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.GroupTheory.DivisibleHull
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Abhyankar Inequality for Rational Function Fields

Establishes Abhyankar's inequality for additive valuations
`w : AddValuation (RatFunc K) (WithTop Γ)` over `K`, defines valuation-transcendental vs.
valuation-algebraic extensions via the rational rank of `w(K(X)) / v(K)` and the transcendence
degree of `K(X)w / Kv`, and characterizes `IsValuationTranscendental` explicitly.

## Main declarations

* `AddValuation.ratFuncBaseMap`, `AddValuation.ratFuncBaseMap_algebraMap`,
  `AddValuation.ratFuncBaseMap_C`, `AddValuation.ratFuncBaseMap_X`,
  `AddValuation.ratFuncBaseMap_injective`: base change of rational function fields.
* `AddValuation.resSubringHom`, `AddValuation.resSubringHom_coe`,
  `AddValuation.instIsLocalHomResSubringHom`, `AddValuation.resHom`, `AddValuation.resHom_residue`,
  `AddValuation.resAlgebra`, `AddValuation.resAlgebra_algebraMap`, `AddValuation.valueGroupQuot`:
  canonical residue-field algebra structure and value-group quotient for `(RatFunc K / K, w)`.
* `AddValuation.trdeg_ratFunc_eq_one`, `AddValuation.ratFunc_abhyankar_ineq`,
  `AddValuation.IsValuationTranscendental`, `AddValuation.IsValuationAlgebraic`,
  `AddValuation.isValuationTranscendental_iff_ratFunc`,
  `AddValuation.ratFunc_abhyankar_monomial_witness`: Abhyankar's inequality
  `ratRank(w(K(X))/v(K)) + trdeg(K(X)w/Kv) ≤ 1`, explicit dichotomy, and a monomial example.
-/

public section

open scoped Polynomial TensorProduct

universe u₁ u₂

namespace AddValuation

section Setup

/-- Canonical field embedding `RatFunc K →+* RatFunc L` induced by `algebraMap K L`. -/
noncomputable def ratFuncBaseMap (K L : Type*) [Field K] [Field L] [Algebra K L] :
    RatFunc K →+* RatFunc L :=
  RatFunc.mapRingHom (Polynomial.mapRingHom (algebraMap K L))
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (Polynomial.map_injective _ (algebraMap K L).injective))

variable {K L Γ : Type*} [Field K] [Field L] [Algebra K L]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

@[simp]
theorem ratFuncBaseMap_algebraMap (f : K[X]) :
    ratFuncBaseMap K L (algebraMap K[X] (RatFunc K) f) =
      algebraMap L[X] (RatFunc L) (f.map (algebraMap K L)) := by
  rw [ratFuncBaseMap, RatFunc.mapRingHom_algebraMap]
  rfl

@[simp]
theorem ratFuncBaseMap_C (c : K) :
    ratFuncBaseMap K L (RatFunc.C c) = RatFunc.C (algebraMap K L c) := by
  rw [← RatFunc.algebraMap_C, ratFuncBaseMap_algebraMap, Polynomial.map_C, RatFunc.algebraMap_C]

@[simp]
theorem ratFuncBaseMap_X :
    ratFuncBaseMap K L (RatFunc.X : RatFunc K) = (RatFunc.X : RatFunc L) := by
  rw [← RatFunc.algebraMap_X, ratFuncBaseMap_algebraMap, Polynomial.map_X, RatFunc.algebraMap_X]

theorem ratFuncBaseMap_injective : Function.Injective (ratFuncBaseMap K L) :=
  (ratFuncBaseMap K L).injective

/-- Restriction of `algebraMap K (RatFunc K)` to valuation subrings for `w` on `RatFunc K`. -/
noncomputable def resSubringHom (w : AddValuation (RatFunc K) (WithTop Γ)) :
    (w.comap (algebraMap K (RatFunc K))).valuationSubring →+* w.valuationSubring :=
  (algebraMap K (RatFunc K)).restrict _ w.valuationSubring fun _ hx ↦ hx

theorem resSubringHom_coe (w : AddValuation (RatFunc K) (WithTop Γ))
    (x : (w.comap (algebraMap K (RatFunc K))).valuationSubring) :
    (resSubringHom w x : RatFunc K) = algebraMap K (RatFunc K) x.1 := by
  rw [resSubringHom]
  rfl

private lemma isLocalHom_of_valuationSubring_comap {A B : Type*} [Field A] [Field B]
    (φ : A →+* B) (VA : ValuationSubring A) (VB : ValuationSubring B)
    (h : VB.comap φ = VA) (hsub : ∀ a : A, a ∈ VA → φ a ∈ VB) :
    IsLocalHom (φ.restrict VA VB hsub) := by
  refine ⟨fun ⟨a, ha⟩ hu ↦ ?_⟩
  rcases hu with ⟨⟨u, v, huv, _⟩, hua⟩
  have huv' : φ a * v.1 = 1 := by
    have h1 := congrArg Subtype.val huv
    have h2 : u.1 = φ a := congrArg Subtype.val hua
    rwa [MulMemClass.coe_mul, h2] at h1
  have hfa0 : φ a ≠ 0 := fun h0 ↦ by simp [h0] at huv'
  have ha0 : a ≠ 0 := fun h0 ↦ hfa0 (by simp [h0])
  have hveq : v.1 = φ a⁻¹ := by rw [map_inv₀]; exact eq_inv_of_mul_eq_one_right huv'
  have hainv : a⁻¹ ∈ VA := by rw [← h]; change φ a⁻¹ ∈ VB; rw [← hveq]; exact v.2
  exact isUnit_iff_exists_inv.mpr ⟨⟨a⁻¹, hainv⟩, Subtype.ext (mul_inv_cancel₀ ha0)⟩

instance instIsLocalHomResSubringHom (w : AddValuation (RatFunc K) (WithTop Γ)) :
    IsLocalHom (resSubringHom w) :=
  isLocalHom_of_valuationSubring_comap (algebraMap K (RatFunc K)) _ w.valuationSubring rfl _

/-- Canonical residue field homomorphism `Kv →+* K(X)w` induced by `algebraMap K (RatFunc K)`. -/
noncomputable def resHom (w : AddValuation (RatFunc K) (WithTop Γ)) :
    (w.comap (algebraMap K (RatFunc K))).ResidueField →+* w.ResidueField :=
  IsLocalRing.ResidueField.map (resSubringHom w)

theorem resHom_residue (w : AddValuation (RatFunc K) (WithTop Γ))
    (x : (w.comap (algebraMap K (RatFunc K))).valuationSubring) :
    resHom w (IsLocalRing.residue _ x) =
      IsLocalRing.residue w.valuationSubring (resSubringHom w x) := by
  rw [resHom, IsLocalRing.ResidueField.map_residue]

/-- Explicit `Kv`-algebra structure on `K(X)w` (not registered globally). -/
@[instance_reducible]
noncomputable def resAlgebra (w : AddValuation (RatFunc K) (WithTop Γ)) :
    Algebra (w.comap (algebraMap K (RatFunc K))).ResidueField w.ResidueField :=
  (resHom w).toAlgebra

theorem resAlgebra_algebraMap (w : AddValuation (RatFunc K) (WithTop Γ)) :
    @algebraMap (w.comap (algebraMap K (RatFunc K))).ResidueField w.ResidueField _ _
      w.resAlgebra = w.resHom := by
  rw [resAlgebra]
  rfl

/-- Value group quotient `w(K(X)) / v(K)` for `v = w|_K`. -/
abbrev valueGroupQuot (w : AddValuation (RatFunc K) (WithTop Γ)) : Type _ :=
  w.valueGroup ⧸ ((w.comap (algebraMap K (RatFunc K))).valueGroup).addSubgroupOf w.valueGroup

end Setup

section Abhyankar

/-- The transcendence degree of `RatFunc K` over `K` is `1`. -/
theorem trdeg_ratFunc_eq_one (K : Type u₁) [Field K] : Algebra.trdeg K (RatFunc K) = 1 := by
  let x : PUnit.{u₁ + 1} → RatFunc K := fun _ ↦ RatFunc.X
  have hind : AlgebraicIndependent K x :=
    algebraicIndependent_unique_type_iff.mpr (RatFunc.transcendental_X (K := K))
  have halg : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range x)) (RatFunc K) := by
    refine ⟨fun z ↦ ?_⟩
    have hmem : ∀ f : K[X], algebraMap K[X] (RatFunc K) f ∈ Algebra.adjoin K (Set.range x) := by
      intro f
      induction f using Polynomial.induction_on' with
      | add p q hp hq => rw [_root_.map_add]; exact add_mem hp hq
      | monomial n a =>
        rw [RatFunc.algebraMap_monomial]
        refine mul_mem ?_ (pow_mem (Algebra.subset_adjoin (Set.mem_range_self PUnit.unit)) n)
        rw [← RatFunc.algebraMap_eq_C]
        exact Subalgebra.algebraMap_mem _ a
    let d : Algebra.adjoin K (Set.range x) := ⟨algebraMap K[X] (RatFunc K) z.denom, hmem z.denom⟩
    let n : Algebra.adjoin K (Set.range x) := ⟨algebraMap K[X] (RatFunc K) z.num, hmem z.num⟩
    have hd0 : d ≠ 0 := fun h0 ↦
      (map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).mpr z.denom_ne_zero
        (congrArg Subtype.val h0)
    refine ⟨Polynomial.C d * Polynomial.X - Polynomial.C n, fun h0 ↦ ?_, ?_⟩
    · have hc := congrArg (fun p : (Algebra.adjoin K (Set.range x))[X] ↦ p.coeff 1) h0
      simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C,
        Nat.one_ne_zero, ↓reduceIte, sub_zero, Polynomial.coeff_zero] at hc
      exact hd0 hc
    · simp only [Polynomial.aeval_sub, Polynomial.aeval_mul, Polynomial.aeval_C, Polynomial.aeval_X,
        Subalgebra.algebraMap_eq]
      change algebraMap K[X] (RatFunc K) z.denom * z - algebraMap K[X] (RatFunc K) z.num = 0
      have hz0 : algebraMap K[X] (RatFunc K) z.denom ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).mpr z.denom_ne_zero
      have hz : z = algebraMap K[X] (RatFunc K) z.num / algebraMap K[X] (RatFunc K) z.denom :=
        (RatFunc.num_div_denom z).symm
      conv_lhs => arg 1; arg 2; rw [hz]
      rw [mul_div_cancel₀ _ hz0, sub_self]
  have htb : IsTranscendenceBasis K x :=
    isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.mpr ⟨hind, halg⟩
  simpa using htb.cardinalMk_eq_trdeg.symm

variable {K : Type u₁} {Γ : Type u₂} [Field K]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

private lemma exists_mvPolynomial_ne_zero_aeval_eq_zero (u₁ u₂ : RatFunc K) :
    ∃ P : MvPolynomial (Fin 2) K, P ≠ 0 ∧ MvPolynomial.aeval ![u₁, u₂] P = 0 := by
  by_contra hnone
  push Not at hnone
  have hind : AlgebraicIndependent K ![u₁, u₂] :=
    algebraicIndependent_iff_injective_aeval.mpr
      ((injective_iff_map_eq_zero _).mpr fun P hP ↦ by
        by_contra hP0
        exact hnone P hP0 hP)
  let x : ULift.{u₁} (Fin 2) → RatFunc K := fun i ↦ ![u₁, u₂] i.down
  have hind' : AlgebraicIndependent K x := hind.comp ULift.down fun _ _ h ↦ ULift.ext h
  have hle : 2 ≤ Algebra.trdeg K (RatFunc K) := by
    simpa using hind'.cardinalMk_le_trdeg
  rw [trdeg_ratFunc_eq_one] at hle
  norm_num at hle

private lemma inv_mul_mem_valuationSubring_of_le (v : AddValuation K (WithTop Γ))
    {c a : K} (hc0 : c ≠ 0) (hle : v c ≤ v a) :
    c⁻¹ * a ∈ v.valuationSubring := by
  by_cases ha0 : a = 0
  · rw [ha0, mul_zero]; exact zero_mem _
  · rw [mem_valuationSubring_iff]
    have hmul : v (c⁻¹ * a) + v c = v a := by
      rw [← v.map_mul, mul_comm c⁻¹ a, mul_assoc, inv_mul_cancel₀ hc0, mul_one]
    obtain ⟨α, hα⟩ := WithTop.ne_top_iff_exists.mp (v.ne_top_iff.mpr hc0)
    obtain ⟨β, hβ⟩ := WithTop.ne_top_iff_exists.mp (v.ne_top_iff.mpr ha0)
    obtain ⟨γ, hγ⟩ := WithTop.ne_top_iff_exists.mp
      (v.ne_top_iff.mpr (mul_ne_zero (inv_ne_zero hc0) ha0))
    rw [← hα, ← hβ] at hle
    rw [← hγ, ← hα, ← hβ, ← WithTop.coe_add, WithTop.coe_inj] at hmul
    rw [WithTop.coe_le_coe] at hle
    rw [← hγ, ← WithTop.coe_zero, WithTop.coe_le_coe, ← add_le_add_iff_right α, zero_add, hmul]
    exact hle

private lemma min_coeff_normalize (v : AddValuation K (WithTop Γ))
    (f : MvPolynomial (Fin 2) K) (hf0 : f ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ (∀ m, c⁻¹ * f.coeff m ∈ v.valuationSubring) ∧
      ∃ m₀, c⁻¹ * f.coeff m₀ = 1 := by
  have hsupp : f.support.Nonempty := MvPolynomial.support_nonempty.mpr hf0
  obtain ⟨m₀, hm₀, hmin⟩ := f.support.exists_min_image (fun m ↦ v (f.coeff m)) hsupp
  let c : K := f.coeff m₀
  have hc0 : c ≠ 0 := MvPolynomial.mem_support_iff.mp hm₀
  refine ⟨c, hc0, fun m ↦ ?_, m₀, inv_mul_cancel₀ hc0⟩
  by_cases hm : m ∈ f.support
  · exact inv_mul_mem_valuationSubring_of_le v hc0 (hmin m hm)
  · rw [MvPolynomial.notMem_support_iff.mp hm, mul_zero]; exact zero_mem _

private lemma not_algebraicIndependent_resField_pair
    (w : AddValuation (RatFunc K) (WithTop Γ)) (r₁ r₂ : w.ResidueField) :
    let _ := w.resAlgebra
    ¬ AlgebraicIndependent (w.comap (algebraMap K (RatFunc K))).ResidueField ![r₁, r₂] := by
  dsimp only
  let _ := w.resAlgebra
  intro hind
  obtain ⟨u₁, hu₁⟩ := IsLocalRing.residue_surjective r₁
  obtain ⟨u₂, hu₂⟩ := IsLocalRing.residue_surjective r₂
  obtain ⟨P, hP0, hPa⟩ := exists_mvPolynomial_ne_zero_aeval_eq_zero u₁.1 u₂.1
  let v := w.comap (algebraMap K (RatFunc K))
  obtain ⟨c, _, hmem, m₀, hm₀_one⟩ := min_coeff_normalize v P hP0
  let P' : MvPolynomial (Fin 2) K := MvPolynomial.C c⁻¹ * P
  have hP'a : MvPolynomial.aeval ![u₁.1, u₂.1] P' = 0 := by simp [P', hPa]
  have hmem' : ∀ m, P'.coeff m ∈ v.valuationSubring := fun m ↦ by
    simpa [P', MvPolynomial.coeff_C_mul] using hmem m
  let Pres : MvPolynomial (Fin 2) v.ResidueField :=
    ∑ m ∈ P'.support, MvPolynomial.monomial m
      (IsLocalRing.residue v.valuationSubring ⟨P'.coeff m, hmem' m⟩)
  have hPres0 : Pres ≠ 0 := by
    intro heq
    have hcoeff := congrArg (fun p : MvPolynomial (Fin 2) v.ResidueField ↦ p.coeff m₀) heq
    rw [AddMonoidAlgebra.coeff_zero] at hcoeff
    have hPres_c : Pres.coeff m₀ =
        ∑ m ∈ P'.support, (MvPolynomial.monomial m
          (IsLocalRing.residue v.valuationSubring ⟨P'.coeff m, hmem' m⟩)).coeff m₀ := by
      simp [Pres]
    rw [hPres_c, Finset.sum_eq_single m₀
      (fun m _ hm ↦ by simp [MvPolynomial.coeff_monomial, hm])
      (fun hnot ↦ by exfalso; exact hnot (MvPolynomial.mem_support_iff.mpr <| by
        simp [P', MvPolynomial.coeff_C_mul, hm₀_one]))] at hcoeff
    simp only [MvPolynomial.coeff_monomial, ↓reduceIte] at hcoeff
    have h1 : (⟨P'.coeff m₀, hmem' m₀⟩ : v.valuationSubring) = 1 :=
      Subtype.ext (by simp [P', MvPolynomial.coeff_C_mul, hm₀_one])
    rw [h1, _root_.map_one] at hcoeff
    exact one_ne_zero hcoeff
  have hPres_eval : MvPolynomial.aeval ![r₁, r₂] Pres = 0 := by
    let Psub : MvPolynomial (Fin 2) w.valuationSubring :=
      ∑ m ∈ P'.support, MvPolynomial.monomial m (resSubringHom w ⟨P'.coeff m, hmem' m⟩)
    have hPsub_val : (MvPolynomial.aeval ![u₁, u₂] Psub : RatFunc K) = 0 := by
      have hmap : MvPolynomial.aeval ![u₁.1, u₂.1] P' =
          (MvPolynomial.aeval ![u₁, u₂] Psub : RatFunc K) := by
        conv_lhs => rw [P'.as_sum]
        simp only [Psub, _root_.map_sum, MvPolynomial.aeval_monomial]
        change _ = w.valuationSubring.subtype (∑ m ∈ P'.support,
          (algebraMap w.valuationSubring w.valuationSubring)
            (resSubringHom w ⟨P'.coeff m, hmem' m⟩) * m.prod fun i k ↦ ![u₁, u₂] i ^ k)
        rw [_root_.map_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        change (algebraMap K (RatFunc K)) (P'.coeff m) * m.prod (fun i k ↦ ![u₁.1, u₂.1] i ^ k) =
          w.valuationSubring.subtype ((algebraMap w.valuationSubring w.valuationSubring)
            (resSubringHom w ⟨P'.coeff m, hmem' m⟩) * m.prod fun i k ↦ ![u₁, u₂] i ^ k)
        rw [_root_.map_mul, Algebra.algebraMap_self, RingHom.id_apply, _root_.map_finsuppProd]
        congr 1
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        dsimp only
        rw [_root_.map_pow]
        fin_cases i <;> rfl
      rw [← hmap, hP'a]
    have hsub_zero : MvPolynomial.aeval ![u₁, u₂] Psub = 0 := Subtype.ext hPsub_val
    have hres_eq : MvPolynomial.aeval ![r₁, r₂] Pres =
        IsLocalRing.residue w.valuationSubring (MvPolynomial.aeval ![u₁, u₂] Psub) := by
      simp only [Pres, Psub, _root_.map_sum, MvPolynomial.aeval_monomial]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [_root_.map_mul, _root_.map_finsuppProd]
      have hfst : (algebraMap v.ResidueField w.ResidueField)
          (IsLocalRing.residue v.valuationSubring ⟨P'.coeff m, hmem' m⟩) =
          IsLocalRing.residue w.valuationSubring
            ((algebraMap w.valuationSubring w.valuationSubring)
              (resSubringHom w ⟨P'.coeff m, hmem' m⟩)) := by
        rw [Algebra.algebraMap_self, RingHom.id_apply]
        change resHom w (IsLocalRing.residue v.valuationSubring ⟨P'.coeff m, hmem' m⟩) = _
        rw [resHom, IsLocalRing.ResidueField.map_residue]
      rw [hfst]
      congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      dsimp only
      rw [_root_.map_pow]
      fin_cases i <;> simp [hu₁, hu₂]
    rw [hres_eq, hsub_zero, _root_.map_zero]
  exact hPres0 ((algebraicIndependent_iff_injective_aeval.mp hind) hPres_eval)

private lemma trdeg_resField_le_one (w : AddValuation (RatFunc K) (WithTop Γ)) :
    let _ := w.resAlgebra
    Algebra.trdeg (w.comap (algebraMap K (RatFunc K))).ResidueField w.ResidueField ≤ 1 := by
  dsimp only
  let _ := w.resAlgebra
  rw [trdeg_eq_iSup_cardinalMk_isTranscendenceBasis]
  refine ciSup_le' fun ⟨s, hs⟩ ↦ ?_
  by_contra hlt
  rw [not_le, Cardinal.one_lt_iff_nontrivial] at hlt
  obtain ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩, hne⟩ := exists_pair_ne s
  have hind : AlgebraicIndependent (w.comap (algebraMap K (RatFunc K))).ResidueField
      ![x₁, x₂] := by
    have hcomp := hs.1.comp (fun i ↦ ![⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩] i) fun a b hab ↦ by
      fin_cases a <;> fin_cases b
      · rfl
      · exact absurd hab hne
      · exact absurd hab.symm hne
      · rfl
    convert hcomp using 1
    ext i
    fin_cases i <;> rfl
  exact not_algebraicIndependent_resField_pair w x₁ x₂ hind

private lemma zsmul_add_zsmul_not_indep (w : AddValuation (RatFunc K) (WithTop Γ))
    {x₁ x₂ : RatFunc K} {γ₁ γ₂ : Γ}
    (hw₁ : w x₁ = (γ₁ : WithTop Γ)) (hw₂ : w x₂ = (γ₂ : WithTop Γ)) :
    ∃ (a b : ℤ), (a, b) ≠ (0, 0) ∧
      a • γ₁ + b • γ₂ ∈ (w.comap (algebraMap K (RatFunc K))).valueGroup := by
  let v := w.comap (algebraMap K (RatFunc K))
  by_contra hnone
  push Not at hnone
  obtain ⟨P, hP0, hPa⟩ := exists_mvPolynomial_ne_zero_aeval_eq_zero x₁ x₂
  let term : (Fin 2 →₀ ℕ) → RatFunc K :=
    fun m ↦ algebraMap K (RatFunc K) (P.coeff m) * x₁ ^ (m 0) * x₂ ^ (m 1)
  have hPsum : MvPolynomial.aeval ![x₁, x₂] P = ∑ m ∈ P.support, term m := by
    conv_lhs => rw [P.as_sum]
    simp only [_root_.map_sum, MvPolynomial.aeval_monomial, term]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
    simp [mul_assoc]
  have hval_term : ∀ m ∈ P.support,
      w (term m) = v (P.coeff m) + (m 0 : ℕ) • (γ₁ : WithTop Γ) + (m 1 : ℕ) • (γ₂ : WithTop Γ) :=
    fun m _ ↦ by
      simp only [term, w.map_mul, w.map_pow, hw₁, hw₂]; rfl
  have hne_top : ∀ m ∈ P.support, w (term m) ≠ ⊤ := fun m hm ↦ by
    rw [hval_term m hm]
    have hc0 : P.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
    exact WithTop.add_ne_top.mpr
      ⟨WithTop.add_ne_top.mpr ⟨v.ne_top_iff.mpr hc0,
        (WithTop.coe_nsmul γ₁ (m 0)).symm ▸ WithTop.coe_ne_top⟩,
       (WithTop.coe_nsmul γ₂ (m 1)).symm ▸ WithTop.coe_ne_top⟩
  have hdist : ∀ m₁ ∈ P.support, ∀ m₂ ∈ P.support, m₁ ≠ m₂ → w (term m₁) ≠ w (term m₂) := by
    intro m₁ hm₁ m₂ hm₂ hne heq
    rw [hval_term m₁ hm₁, hval_term m₂ hm₂] at heq
    obtain ⟨α₁, hα₁⟩ := WithTop.ne_top_iff_exists.mp
      (v.ne_top_iff.mpr (MvPolynomial.mem_support_iff.mp hm₁))
    obtain ⟨α₂, hα₂⟩ := WithTop.ne_top_iff_exists.mp
      (v.ne_top_iff.mpr (MvPolynomial.mem_support_iff.mp hm₂))
    rw [← hα₁, ← hα₂] at heq
    have heq' : α₁ + (m₁ 0 : ℤ) • γ₁ + (m₁ 1 : ℤ) • γ₂ =
        α₂ + (m₂ 0 : ℤ) • γ₁ + (m₂ 1 : ℤ) • γ₂ := by
      rw [← WithTop.coe_inj]
      simpa [← WithTop.coe_nsmul, natCast_zsmul] using heq
    have hdiff : ((m₁ 0 : ℤ) - (m₂ 0 : ℤ)) • γ₁ + ((m₁ 1 : ℤ) - (m₂ 1 : ℤ)) • γ₂ = α₂ - α₁ := by
      simp only [sub_smul]
      rw [eq_sub_iff_add_eq]
      calc (m₁ 0 : ℤ) • γ₁ - (m₂ 0 : ℤ) • γ₁ + ((m₁ 1 : ℤ) • γ₂ - (m₂ 1 : ℤ) • γ₂) + α₁
          = (α₁ + (m₁ 0 : ℤ) • γ₁ + (m₁ 1 : ℤ) • γ₂) -
              ((m₂ 0 : ℤ) • γ₁ + (m₂ 1 : ℤ) • γ₂) := by abel
        _ = (α₂ + (m₂ 0 : ℤ) • γ₁ + (m₂ 1 : ℤ) • γ₂) -
              ((m₂ 0 : ℤ) • γ₁ + (m₂ 1 : ℤ) • γ₂) := by rw [heq']
        _ = α₂ := by abel
    have hmem_v : α₂ - α₁ ∈ v.valueGroup := by
      refine v.valueGroup.sub_mem (v.mem_valueGroup_of_eq_coe hα₂.symm)
        (v.mem_valueGroup_of_eq_coe hα₁.symm)
    have hpair : (((m₁ 0 : ℤ) - (m₂ 0 : ℤ)), ((m₁ 1 : ℤ) - (m₂ 1 : ℤ))) ≠ (0, 0) := by
      intro h0
      apply hne
      ext i
      fin_cases i
      · exact Nat.cast_injective (sub_eq_zero.mp (congrArg Prod.fst h0))
      · exact Nat.cast_injective (sub_eq_zero.mp (congrArg Prod.snd h0))
    exact hnone _ _ hpair (hdiff ▸ hmem_v)
  obtain ⟨m₀, hm₀, hmin⟩ :=
    P.support.exists_min_image (fun m ↦ w (term m)) (MvPolynomial.support_nonempty.mpr hP0)
  have hsum_val := w.map_sum_eq_of_lt hm₀ fun m hm hne ↦
    lt_of_le_of_ne (hmin m hm) (hdist m₀ hm₀ m hm hne.symm)
  rw [← hPsum, hPa, w.map_zero] at hsum_val
  exact hne_top m₀ hm₀ hsum_val.symm

private lemma rank_valueGroupQuot_le_one (w : AddValuation (RatFunc K) (WithTop Γ)) :
    Module.rank ℚ (ℚ ⊗[ℤ] w.valueGroupQuot) ≤ 1 := by
  by_cases hex : ∃ q₀ : w.valueGroupQuot, (1 : ℚ) ⊗ₜ[ℤ] q₀ ≠ 0
  · obtain ⟨q₀, hq₀⟩ := hex
    obtain ⟨g₀, rfl⟩ := QuotientAddGroup.mk_surjective q₀
    obtain ⟨x₁, hx₁, hwx₁⟩ := (w.mem_valueGroup_field_iff g₀.1).mp g₀.2
    have hspan :
        Submodule.span ℚ {(1 : ℚ) ⊗ₜ[ℤ] (QuotientAddGroup.mk g₀ : w.valueGroupQuot)} = ⊤ := by
      rw [Submodule.eq_top_iff']
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul r q =>
        obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective q
        obtain ⟨x₂, hx₂, hwx₂⟩ := (w.mem_valueGroup_field_iff g.1).mp g.2
        obtain ⟨a, b, hab, hmem⟩ := zsmul_add_zsmul_not_indep w hwx₁ hwx₂
        have hrel : a • (QuotientAddGroup.mk g₀ : w.valueGroupQuot) +
            b • (QuotientAddGroup.mk g : w.valueGroupQuot) = (0 : w.valueGroupQuot) := by
          rw [← QuotientAddGroup.mk_zsmul, ← QuotientAddGroup.mk_zsmul,
            ← QuotientAddGroup.mk_add, QuotientAddGroup.eq_zero_iff]
          exact hmem
        have hb0 : b ≠ 0 := by
          intro hb
          subst hb
          simp only [zero_smul, add_zero] at hrel
          have ha0 : a ≠ 0 := fun ha ↦ hab (Prod.ext ha rfl)
          have hz0 : (a : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] (QuotientAddGroup.mk g₀ : w.valueGroupQuot)) = 0 := by
            rw [Int.cast_smul_eq_zsmul, ← TensorProduct.tmul_smul, hrel, TensorProduct.tmul_zero]
          exact hq₀ ((smul_eq_zero.mp hz0).resolve_left (Int.cast_ne_zero.mpr ha0))
        have htmul_eq : (1 : ℚ) ⊗ₜ[ℤ] (QuotientAddGroup.mk g : w.valueGroupQuot) =
            (-(a : ℚ) / (b : ℚ)) • ((1 : ℚ) ⊗ₜ[ℤ] (QuotientAddGroup.mk g₀ : w.valueGroupQuot)) := by
          have hqb : (b : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] (QuotientAddGroup.mk g : w.valueGroupQuot)) =
              (-(a : ℚ)) • ((1 : ℚ) ⊗ₜ[ℤ] (QuotientAddGroup.mk g₀ : w.valueGroupQuot)) := by
            have h0 : (a : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] (QuotientAddGroup.mk g₀ : w.valueGroupQuot)) +
                (b : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] (QuotientAddGroup.mk g : w.valueGroupQuot)) = 0 := by
              rw [Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, ← TensorProduct.tmul_smul,
                ← TensorProduct.tmul_smul, ← TensorProduct.tmul_add, hrel, TensorProduct.tmul_zero]
            rw [eq_neg_of_add_eq_zero_right h0, neg_smul]
          have hbinv := congrArg ((b : ℚ)⁻¹ • ·) hqb
          rw [smul_smul, inv_mul_cancel₀ (Int.cast_ne_zero.mpr hb0), one_smul, smul_smul] at hbinv
          rwa [div_eq_mul_inv, mul_comm (-(a : ℚ))]
        have hr : r ⊗ₜ[ℤ] (QuotientAddGroup.mk g : w.valueGroupQuot) =
            (r * (-(a : ℚ) / (b : ℚ))) •
              ((1 : ℚ) ⊗ₜ[ℤ] (QuotientAddGroup.mk g₀ : w.valueGroupQuot)) := by
          rw [← mul_one r, ← smul_eq_mul, ← TensorProduct.smul_tmul', htmul_eq, smul_smul]
          simp only [smul_eq_mul, mul_one]
        rw [hr]
        exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      | add x y hx hy => exact add_mem hx hy
    calc Module.rank ℚ (ℚ ⊗[ℤ] w.valueGroupQuot)
        = Module.rank ℚ (⊤ : Submodule ℚ (ℚ ⊗[ℤ] w.valueGroupQuot)) := (rank_top ℚ _).symm
      _ = Module.rank ℚ (Submodule.span ℚ
            {(1 : ℚ) ⊗ₜ[ℤ] (QuotientAddGroup.mk g₀ : w.valueGroupQuot)}) := by
          rw [hspan]
      _ ≤ Cardinal.mk ({(1 : ℚ) ⊗ₜ[ℤ] (QuotientAddGroup.mk g₀ : w.valueGroupQuot)} :
            Set (ℚ ⊗[ℤ] w.valueGroupQuot)) := rank_span_le _
      _ = 1 := Cardinal.mk_singleton _
  · push Not at hex
    have hsub : Subsingleton (ℚ ⊗[ℤ] w.valueGroupQuot) := by
      refine ⟨fun x y ↦ ?_⟩
      have h0 : ∀ z : ℚ ⊗[ℤ] w.valueGroupQuot, z = 0 := fun z ↦ by
        induction z using TensorProduct.inductionOn with
        | tmul r q =>
          rw [← mul_one r, ← smul_eq_mul, ← TensorProduct.smul_tmul', hex q, smul_zero]
        | add a b ha hb => rw [ha, hb, add_zero]
      rw [h0 x, h0 y]
    simp

private lemma valuation_eq_v_of_transcendental_res
    (w : AddValuation (RatFunc K) (WithTop Γ))
    {x₂ : RatFunc K} (hx₂ : x₂ ∈ w.valuationSubring)
    (htr : let _ := w.resAlgebra; Transcendental
      (w.comap (algebraMap K (RatFunc K))).ResidueField
      (IsLocalRing.residue w.valuationSubring ⟨x₂, hx₂⟩))
    (f : K[X]) (hf0 : f ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ w (Polynomial.aeval x₂ (f.map (algebraMap K (RatFunc K)))) =
      w (algebraMap K (RatFunc K) c) := by
  let _ := w.resAlgebra
  let v := w.comap (algebraMap K (RatFunc K))
  have hsupp : f.support.Nonempty := Polynomial.support_nonempty.mpr hf0
  obtain ⟨i₀, hi₀, hmin⟩ := f.support.exists_min_image (fun i ↦ v (f.coeff i)) hsupp
  let c : K := f.coeff i₀
  have hc0 : c ≠ 0 := Polynomial.mem_support_iff.mp hi₀
  have hmem : ∀ i, c⁻¹ * f.coeff i ∈ v.valuationSubring := fun i ↦ by
    by_cases hi : i ∈ f.support
    · rw [mem_valuationSubring_iff]
      have hmul : v (c⁻¹ * f.coeff i) + v c = v (f.coeff i) := by
        rw [← v.map_mul, mul_comm c⁻¹, mul_assoc, inv_mul_cancel₀ hc0, mul_one]
      have hle := hmin i hi
      obtain ⟨α, hα⟩ := WithTop.ne_top_iff_exists.mp (v.ne_top_iff.mpr hc0)
      obtain ⟨β, hβ⟩ := WithTop.ne_top_iff_exists.mp
        (v.ne_top_iff.mpr (Polynomial.mem_support_iff.mp hi))
      have hfin : v (c⁻¹ * f.coeff i) ≠ ⊤ :=
        v.ne_top_iff.mpr (mul_ne_zero (inv_ne_zero hc0) (Polynomial.mem_support_iff.mp hi))
      obtain ⟨γ, hγ⟩ := WithTop.ne_top_iff_exists.mp hfin
      rw [← hα, ← hβ] at hle
      rw [← hγ, ← hα, ← hβ, ← WithTop.coe_add, WithTop.coe_inj] at hmul
      rw [WithTop.coe_le_coe] at hle
      rw [← hγ, ← WithTop.coe_zero, WithTop.coe_le_coe, ← add_le_add_iff_right α, zero_add, hmul]
      exact hle
    · rw [Polynomial.notMem_support_iff.mp hi, mul_zero]; exact zero_mem _
  let g : v.ResidueField[X] :=
    ∑ i ∈ f.support, Polynomial.C
      (IsLocalRing.residue v.valuationSubring ⟨c⁻¹ * f.coeff i, hmem i⟩) * Polynomial.X ^ i
  have hg0 : g ≠ 0 := by
    intro heq
    have hcoeff := congrArg (Polynomial.lcoeff v.ResidueField i₀) heq
    rw [LinearMap.map_zero, _root_.map_sum] at hcoeff
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow] at hcoeff
    rw [Finset.sum_eq_single i₀
      (fun i _ hi ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hi)
      (fun hnot ↦ absurd hi₀ hnot), ite_eq_left (rfl : i₀ = i₀)] at hcoeff
    have h1 : (⟨c⁻¹ * f.coeff i₀, hmem i₀⟩ : v.valuationSubring) = 1 :=
      Subtype.ext (inv_mul_cancel₀ hc0)
    rw [h1, _root_.map_one] at hcoeff
    exact one_ne_zero hcoeff
  have heval_ne : Polynomial.aeval (IsLocalRing.residue w.valuationSubring ⟨x₂, hx₂⟩) g ≠ 0 :=
    fun hz ↦ htr ⟨g, hg0, hz⟩
  let u_sub : w.valuationSubring :=
    ∑ i ∈ f.support, resSubringHom w ⟨c⁻¹ * f.coeff i, hmem i⟩ * ⟨x₂, hx₂⟩ ^ i
  have hu_coe : (u_sub : RatFunc K) = algebraMap K (RatFunc K) c⁻¹ *
      Polynomial.aeval x₂ (f.map (algebraMap K (RatFunc K))) := by
    rw [Polynomial.aeval_map_algebraMap, Polynomial.aeval_def, Polynomial.eval₂_eq_sum]
    change w.valuationSubring.subtype u_sub = _
    rw [_root_.map_sum, Polynomial.sum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change algebraMap K (RatFunc K) (c⁻¹ * f.coeff i) * x₂ ^ i = _
    rw [_root_.map_mul, mul_assoc]
  have hres_eq : IsLocalRing.residue w.valuationSubring u_sub =
      Polynomial.aeval (IsLocalRing.residue w.valuationSubring ⟨x₂, hx₂⟩) g := by
    simp only [u_sub, g, _root_.map_sum, _root_.map_mul, _root_.map_pow,
      Polynomial.aeval_C, Polynomial.aeval_X]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
  have hw_u : w (u_sub : RatFunc K) = 0 := by
    rw [← w.residue_ne_zero_iff, hres_eq]
    exact heval_ne
  refine ⟨c, hc0, ?_⟩
  rw [hu_coe, w.map_mul] at hw_u
  have hinv_add : w (algebraMap K (RatFunc K) c⁻¹) + w (algebraMap K (RatFunc K) c) = 0 := by
    rw [← w.map_mul, ← _root_.map_mul, inv_mul_cancel₀ hc0, _root_.map_one, w.map_one]
  have hvc_fin : w (algebraMap K (RatFunc K) c) ≠ ⊤ :=
    w.ne_top_iff.mpr ((map_ne_zero_iff _ (algebraMap K (RatFunc K)).injective).mpr hc0)
  have hvc_inv_fin : w (algebraMap K (RatFunc K) c⁻¹) ≠ ⊤ :=
    w.ne_top_iff.mpr
      ((map_ne_zero_iff _ (algebraMap K (RatFunc K)).injective).mpr (inv_ne_zero hc0))
  obtain ⟨α, hα⟩ := WithTop.ne_top_iff_exists.mp hvc_fin
  obtain ⟨α', hα'⟩ := WithTop.ne_top_iff_exists.mp hvc_inv_fin
  rw [← hα, ← hα', ← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_inj] at hinv_add
  rw [← hα'] at hw_u
  rw [← hα]
  cases hwe : w (Polynomial.aeval x₂ (f.map (algebraMap K (RatFunc K)))) with
  | top => rw [hwe, add_top] at hw_u; exact absurd hw_u WithTop.top_ne_coe
  | coe β =>
    rw [hwe, ← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_inj] at hw_u
    rw [WithTop.coe_inj]
    calc β = 0 + β := (zero_add β).symm
      _ = (α' + α) + β := by rw [hinv_add]
      _ = (α' + β) + α := by abel
      _ = 0 + α := by rw [hw_u]
      _ = α := zero_add α

private lemma not_pos_rank_and_pos_trdeg (w : AddValuation (RatFunc K) (WithTop Γ))
    {x₁ x₂ : RatFunc K} (_hx₁ : x₁ ≠ 0) {γ₁ : Γ} (hw₁ : w x₁ = (γ₁ : WithTop Γ))
    (htors : ∀ n : ℤ, n ≠ 0 → n • γ₁ ∉ (w.comap (algebraMap K (RatFunc K))).valueGroup)
    (hx₂ : x₂ ∈ w.valuationSubring)
    (htr : let _ := w.resAlgebra; Transcendental
      (w.comap (algebraMap K (RatFunc K))).ResidueField
      (IsLocalRing.residue w.valuationSubring ⟨x₂, hx₂⟩)) : False := by
  obtain ⟨P, hP0, hPa⟩ := exists_mvPolynomial_ne_zero_aeval_eq_zero x₁ x₂
  let S₀ : Finset ℕ := P.support.image fun m ↦ m 0
  have hS₀ : S₀.Nonempty := (MvPolynomial.support_nonempty.mpr hP0).image _
  let polyOf : ℕ → K[X] := fun i ↦
    ∑ m ∈ P.support.filter (· 0 = i), Polynomial.C (P.coeff m) * Polynomial.X ^ (m 1)
  have hpoly_ne : ∀ i ∈ S₀, polyOf i ≠ 0 := fun i hi ↦ by
    rw [Finset.mem_image] at hi
    obtain ⟨m₀, hm₀, rfl⟩ := hi
    intro heq
    have hcoeff := congrArg (Polynomial.lcoeff K (m₀ 1)) heq
    rw [LinearMap.map_zero, _root_.map_sum] at hcoeff
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow] at hcoeff
    change (∑ m ∈ P.support.filter (· 0 = m₀ 0),
      if m₀ 1 = m 1 then P.coeff m else 0) = 0 at hcoeff
    have hsum1 : (∑ m ∈ P.support.filter (· 0 = m₀ 0),
        if m₀ 1 = m 1 then P.coeff m else 0) = P.coeff m₀ := by
      have hm₀f : m₀ ∈ P.support.filter (· 0 = m₀ 0) := Finset.mem_filter.mpr ⟨hm₀, rfl⟩
      rw [Finset.sum_eq_single_of_mem m₀ hm₀f]
      · simp
      · intro m hm hne
        exact ite_eq_right_iff.mpr fun heq1 ↦ absurd (by
          ext k
          fin_cases k
          · exact (Finset.mem_filter.mp hm).2
          · exact heq1.symm) hne
    rw [hsum1] at hcoeff
    exact MvPolynomial.mem_support_iff.mp hm₀ hcoeff
  let term : ℕ → RatFunc K := fun i ↦
    Polynomial.aeval x₂ ((polyOf i).map (algebraMap K (RatFunc K))) * x₁ ^ i
  have hPsum : MvPolynomial.aeval ![x₁, x₂] P = ∑ i ∈ S₀, term i := by
    conv_lhs => rw [P.as_sum]
    rw [MvPolynomial.aeval_sum]
    have hgrp : ∀ f : (Fin 2 →₀ ℕ) → RatFunc K,
        ∑ m ∈ P.support, f m = ∑ i ∈ S₀, ∑ m ∈ P.support.filter (· 0 = i), f m :=
      fun f ↦ (Finset.sum_fiberwise_of_maps_to (fun m hm ↦ Finset.mem_image_of_mem _ hm) f).symm
    rw [hgrp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [term, polyOf, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_filter] at hm
    simp only [MvPolynomial.aeval_monomial, Polynomial.aeval_mul, Polynomial.aeval_C,
      Polynomial.aeval_X_pow, ← hm.2]
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Algebra.algebraMap_self,
      RingHom.id_apply, RatFunc.algebraMap_eq_C]
    ring
  have hterm_val : ∀ i ∈ S₀, ∃ c : K, c ≠ 0 ∧
      w (term i) = w (algebraMap K (RatFunc K) c) + i • (γ₁ : WithTop Γ) := fun i hi ↦ by
    obtain ⟨c, hc0, hwc⟩ :=
      valuation_eq_v_of_transcendental_res w hx₂ htr (polyOf i) (hpoly_ne i hi)
    exact ⟨c, hc0, by simp only [term, w.map_mul, w.map_pow, hwc, hw₁]⟩
  choose cOf hcOf0 hwTerm using hterm_val
  have hne_top : ∀ i ∈ S₀, w (term i) ≠ ⊤ := fun i hi ↦ by
    rw [hwTerm i hi]
    exact WithTop.add_ne_top.mpr
      ⟨w.ne_top_iff.mpr ((map_ne_zero_iff _ (algebraMap K (RatFunc K)).injective).mpr (hcOf0 i hi)),
       (WithTop.coe_nsmul γ₁ i).symm ▸ WithTop.coe_ne_top⟩
  have hdist : ∀ i₁ ∈ S₀, ∀ i₂ ∈ S₀, i₁ ≠ i₂ → w (term i₁) ≠ w (term i₂) := by
    intro i₁ hi₁ i₂ hi₂ hne heq
    rw [hwTerm i₁ hi₁, hwTerm i₂ hi₂] at heq
    let v := w.comap (algebraMap K (RatFunc K))
    obtain ⟨α₁, hα₁⟩ := WithTop.ne_top_iff_exists.mp (v.ne_top_iff.mpr (hcOf0 i₁ hi₁))
    obtain ⟨α₂, hα₂⟩ := WithTop.ne_top_iff_exists.mp (v.ne_top_iff.mpr (hcOf0 i₂ hi₂))
    have heq' : (α₁ : Γ) + (i₁ : ℤ) • γ₁ = α₂ + (i₂ : ℤ) • γ₁ := by
      change v (cOf i₁ hi₁) + i₁ • (γ₁ : WithTop Γ) =
        v (cOf i₂ hi₂) + i₂ • (γ₁ : WithTop Γ) at heq
      rw [← hα₁, ← hα₂, ← WithTop.coe_nsmul, ← WithTop.coe_nsmul, ← natCast_zsmul γ₁ i₁,
        ← natCast_zsmul γ₁ i₂, ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_inj] at heq
      exact heq
    have hdiff : ((i₁ : ℤ) - (i₂ : ℤ)) • γ₁ = α₂ - α₁ := by
      simp only [sub_smul]
      rw [eq_sub_iff_add_eq]
      calc (i₁ : ℤ) • γ₁ - (i₂ : ℤ) • γ₁ + α₁
          = (α₁ + (i₁ : ℤ) • γ₁) - (i₂ : ℤ) • γ₁ := by abel
        _ = (α₂ + (i₂ : ℤ) • γ₁) - (i₂ : ℤ) • γ₁ := by rw [heq']
        _ = α₂ := by abel
    exact htors ((i₁ : ℤ) - (i₂ : ℤ)) (by omega)
      (hdiff ▸ v.valueGroup.sub_mem (v.mem_valueGroup_of_eq_coe hα₂.symm)
        (v.mem_valueGroup_of_eq_coe hα₁.symm))
  obtain ⟨i₀, hi₀, hmin⟩ := S₀.exists_min_image (fun i ↦ w (term i)) hS₀
  have hsum_val := w.map_sum_eq_of_lt hi₀ fun i hi hne ↦
    lt_of_le_of_ne (hmin i hi) (hdist i₀ hi₀ i hi hne.symm)
  rw [← hPsum, hPa, w.map_zero] at hsum_val
  exact hne_top i₀ hi₀ hsum_val.symm

/-- **Abhyankar's inequality for rational function fields `K(X) / K`**:
`ratRank(w(K(X)) / v(K)) + trdeg(K(X)w / Kv) ≤ 1`. -/
theorem ratFunc_abhyankar_ineq (w : AddValuation (RatFunc K) (WithTop Γ)) :
    let _ := w.resAlgebra
    Cardinal.lift.{u₁} (Module.rank ℚ (ℚ ⊗[ℤ] w.valueGroupQuot)) +
      Cardinal.lift.{u₂}
        (Algebra.trdeg (w.comap (algebraMap K (RatFunc K))).ResidueField w.ResidueField) ≤ 1 := by
  dsimp only
  let _ := w.resAlgebra
  have hrank : Module.rank ℚ (ℚ ⊗[ℤ] w.valueGroupQuot) ≤ 1 := rank_valueGroupQuot_le_one w
  have htrdeg :
      Algebra.trdeg (w.comap (algebraMap K (RatFunc K))).ResidueField w.ResidueField ≤ 1 :=
    trdeg_resField_le_one w
  by_cases hr0 : Module.rank ℚ (ℚ ⊗[ℤ] w.valueGroupQuot) = 0
  · rw [hr0, Cardinal.lift_zero, zero_add]
    exact (Cardinal.lift_le.mpr htrdeg).trans_eq Cardinal.lift_one
  · by_cases ht0 :
        Algebra.trdeg (w.comap (algebraMap K (RatFunc K))).ResidueField w.ResidueField = 0
    · rw [ht0, Cardinal.lift_zero, add_zero]
      exact (Cardinal.lift_le.mpr hrank).trans_eq Cardinal.lift_one
    · exfalso
      have hrpos : 0 < Module.rank ℚ (ℚ ⊗[ℤ] w.valueGroupQuot) := pos_iff_ne_zero.mpr hr0
      have hq₀ : ∃ q₀ : w.valueGroupQuot, (1 : ℚ) ⊗ₜ[ℤ] q₀ ≠ 0 := by
        by_contra hnone
        push Not at hnone
        have hsub : Subsingleton (ℚ ⊗[ℤ] w.valueGroupQuot) := ⟨fun x y ↦ by
          have hz : ∀ z : ℚ ⊗[ℤ] w.valueGroupQuot, z = 0 := fun z ↦ by
            induction z using TensorProduct.inductionOn with
            | tmul r q => rw [← mul_one r, ← smul_eq_mul, ← TensorProduct.smul_tmul', hnone q,
                smul_zero]
            | add a b ha hb => rw [ha, hb, add_zero]
          rw [hz x, hz y]⟩
        simp at hrpos
      obtain ⟨q₀, hq₀⟩ := hq₀
      obtain ⟨g₀, rfl⟩ := QuotientAddGroup.mk_surjective q₀
      obtain ⟨x₁, hx₁, hwx₁⟩ := (w.mem_valueGroup_field_iff g₀.1).mp g₀.2
      have htors : ∀ n : ℤ, n ≠ 0 →
          n • g₀.1 ∉ (w.comap (algebraMap K (RatFunc K))).valueGroup := by
        intro n hn hmem
        have hqn : n • (QuotientAddGroup.mk g₀ : w.valueGroupQuot) = (0 : w.valueGroupQuot) := by
          rw [← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq_zero_iff]
          exact hmem
        have hz : (n : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] (QuotientAddGroup.mk g₀ : w.valueGroupQuot)) = 0 := by
          rw [Int.cast_smul_eq_zsmul, ← TensorProduct.tmul_smul, hqn, TensorProduct.tmul_zero]
        exact hq₀ ((smul_eq_zero.mp hz).resolve_left (Int.cast_ne_zero.mpr hn))
      have htrpos : 0 < Algebra.trdeg
          (w.comap (algebraMap K (RatFunc K))).ResidueField w.ResidueField :=
        pos_iff_ne_zero.mpr ht0
      rw [trdeg_eq_iSup_cardinalMk_isTranscendenceBasis] at htrpos
      have hne_empty : ∃ ι : { s : Set w.ResidueField //
          IsTranscendenceBasis (w.comap (algebraMap K (RatFunc K))).ResidueField
            (Subtype.val : s → w.ResidueField) },
          ι.1.Nonempty := by
        by_contra hnone
        push Not at hnone
        have hzero : ⨆ ι : { s : Set w.ResidueField // IsTranscendenceBasis
            (w.comap (algebraMap K (RatFunc K))).ResidueField
              (Subtype.val : s → w.ResidueField) },
            Cardinal.mk ι.1 = 0 := by
          refine le_antisymm (ciSup_le' fun ι ↦ ?_) zero_le
          rw [hnone ι]
          simp
        rw [hzero] at htrpos
        exact lt_irrefl 0 htrpos
      obtain ⟨⟨s, hs⟩, ⟨r, hr⟩⟩ := hne_empty
      obtain ⟨u₂, hu₂⟩ := IsLocalRing.residue_surjective r
      have htr_r : Transcendental (w.comap (algebraMap K (RatFunc K))).ResidueField r := by
        have hind1 : AlgebraicIndependent (w.comap (algebraMap K (RatFunc K))).ResidueField
            (fun _ : PUnit.{1} ↦ r) :=
          hs.1.comp (fun _ ↦ ⟨r, hr⟩) fun _ _ _ ↦ rfl
        exact algebraicIndependent_unique_type_iff.mp hind1
      exact not_pos_rank_and_pos_trdeg w hx₁ hwx₁ htors u₂.2 (hu₂ ▸ htr_r)

/-- A valuation `w` on `RatFunc K` is *valuation transcendental* over `K` if equality holds in
Abhyankar's inequality: `ratRank(w(K(X))/v(K)) + trdeg(K(X)w/Kv) = 1`. -/
def IsValuationTranscendental (w : AddValuation (RatFunc K) (WithTop Γ)) : Prop :=
  let _ := w.resAlgebra
  Cardinal.lift.{u₁} (Module.rank ℚ (ℚ ⊗[ℤ] w.valueGroupQuot)) +
    Cardinal.lift.{u₂}
      (Algebra.trdeg (w.comap (algebraMap K (RatFunc K))).ResidueField w.ResidueField) = 1

/-- A valuation `w` on `RatFunc K` is *valuation algebraic* over `K` if it is not valuation
transcendental (i.e., strict inequality `< 1`, equivalently `= 0`, holds in Abhyankar's
inequality). -/
def IsValuationAlgebraic (w : AddValuation (RatFunc K) (WithTop Γ)) : Prop :=
  ¬ w.IsValuationTranscendental

/-- Explicit dichotomy for `IsValuationTranscendental`: either some element of `RatFunc K` has
nontorsion valuation modulo `v(K)` or the residue field extension is transcendental. -/
theorem isValuationTranscendental_iff_ratFunc (w : AddValuation (RatFunc K) (WithTop Γ)) :
    w.IsValuationTranscendental ↔
      (∃ x : RatFunc K, x ≠ 0 ∧ ∀ n : ℕ, 0 < n →
        ¬ ∃ c : K, n • w x = w (algebraMap K (RatFunc K) c)) ∨
      (let _ := w.resAlgebra; ∃ y : w.ResidueField,
        Transcendental (w.comap (algebraMap K (RatFunc K))).ResidueField y) := by
  let _ := w.resAlgebra
  have hineq := ratFunc_abhyankar_ineq w
  constructor
  · intro h1
    by_contra hneither
    push Not at hneither
    rcases hneither with ⟨hnorank, hnotr⟩
    have hnotr' : ∀ y : w.ResidueField,
        ¬ Transcendental (w.comap (algebraMap K (RatFunc K))).ResidueField y :=
      fun y hy ↦ hnotr ⟨y, hy⟩
    have hrank0 : Module.rank ℚ (ℚ ⊗[ℤ] w.valueGroupQuot) = 0 := by
      suffices Subsingleton (ℚ ⊗[ℤ] w.valueGroupQuot) by simp
      refine ⟨fun a b ↦ ?_⟩
      have hz : ∀ z : ℚ ⊗[ℤ] w.valueGroupQuot, z = 0 := fun z ↦ by
        induction z using TensorProduct.inductionOn with
        | tmul r q =>
          obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective q
          obtain ⟨x, hx, hwx⟩ := (w.mem_valueGroup_field_iff g.1).mp g.2
          obtain ⟨n, hn, c, hc⟩ := hnorank x hx
          have hc0 : c ≠ 0 := fun h0 ↦ by
            rw [h0, _root_.map_zero, w.map_zero, hwx, ← WithTop.coe_nsmul] at hc
            exact WithTop.coe_ne_top hc
          have hmem : (n : ℤ) • g.1 ∈ (w.comap (algebraMap K (RatFunc K))).valueGroup := by
            rw [natCast_zsmul]
            refine (w.comap (algebraMap K (RatFunc K))).mem_valueGroup_of_eq_coe (a := c) ?_
            rw [comap_apply, ← hc, hwx, ← WithTop.coe_nsmul]
          have hqn : (n : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] (QuotientAddGroup.mk g : w.valueGroupQuot)) = 0 := by
            have hq0 : ((n : ℤ) • (QuotientAddGroup.mk g : w.valueGroupQuot)) = 0 := by
              rw [← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq_zero_iff]
              exact hmem
            rw [← Int.cast_natCast n, Int.cast_smul_eq_zsmul, ← TensorProduct.tmul_smul,
              hq0, TensorProduct.tmul_zero]
          have h10 : (1 : ℚ) ⊗ₜ[ℤ] (QuotientAddGroup.mk g : w.valueGroupQuot) = 0 :=
            (smul_eq_zero.mp hqn).resolve_left (Nat.cast_ne_zero.mpr hn.ne')
          rw [← mul_one r, ← smul_eq_mul, ← TensorProduct.smul_tmul', h10, smul_zero]
        | add p q hp hq => rw [hp, hq, add_zero]
      rw [hz a, hz b]
    have htr0 :
        Algebra.trdeg (w.comap (algebraMap K (RatFunc K))).ResidueField w.ResidueField = 0 := by
      rw [trdeg_eq_iSup_cardinalMk_isTranscendenceBasis]
      refine le_antisymm (ciSup_le' fun ⟨s, hs⟩ ↦ ?_) zero_le
      by_contra hne
      have hne' : s.Nonempty := Set.nonempty_iff_ne_empty.mpr fun he ↦ hne (by simp [he])
      obtain ⟨y, hy⟩ := hne'
      exact hnotr' y (algebraicIndependent_unique_type_iff.mp <|
        hs.1.comp (fun _ : PUnit.{1} ↦ ⟨y, hy⟩) fun _ _ _ ↦ rfl)
    rw [IsValuationTranscendental, hrank0, htr0] at h1
    simp at h1
  · rintro (⟨x, hx, htors⟩ | ⟨y, htr⟩)
    · have hne0 : Module.rank ℚ (ℚ ⊗[ℤ] w.valueGroupQuot) ≠ 0 := by
        obtain ⟨γ, hγ⟩ := WithTop.ne_top_iff_exists.mp (w.ne_top_iff.mpr hx)
        have hg : γ ∈ w.valueGroup := w.mem_valueGroup_of_eq_coe hγ.symm
        intro h0
        have hsub : Subsingleton (ℚ ⊗[ℤ] w.valueGroupQuot) := by
          rw [rank_zero_iff] at h0; exact h0
        have ht0 : (1 : ℚ) ⊗ₜ[ℤ] (QuotientAddGroup.mk (⟨γ, hg⟩ : w.valueGroup) :
            w.valueGroupQuot) = 0 :=
          Subsingleton.elim _ _
        let f : ℚ →ₗ[ℤ] (w.valueGroupQuot →ₗ[ℤ] DivisibleHull w.valueGroupQuot) :=
          { toFun := fun r ↦
              { toFun := fun q ↦ r • (q : DivisibleHull w.valueGroupQuot)
                map_add' := fun q₁ q₂ ↦ by rw [DivisibleHull.coe_add, smul_add]
                map_smul' := fun n q ↦ by
                  simp only [RingHom.id_apply]
                  have hq : ((n • q : w.valueGroupQuot) : DivisibleHull w.valueGroupQuot) =
                      n • (q : DivisibleHull w.valueGroupQuot) :=
                    (DivisibleHull.coeAddMonoidHom w.valueGroupQuot).map_zsmul n q
                  rw [hq, ← Int.cast_smul_eq_zsmul ℚ n, smul_comm r (n : ℚ),
                    Int.cast_smul_eq_zsmul] }
            map_add' := fun r₁ r₂ ↦ by ext q; simp [add_smul]
            map_smul' := fun n r ↦ by
              ext q
              simp only [RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply]
              rw [zsmul_eq_mul, ← Int.cast_smul_eq_zsmul ℚ n, smul_smul] }
        let L := TensorProduct.lift f
        have hL0 : ((QuotientAddGroup.mk (⟨γ, hg⟩ : w.valueGroup) : w.valueGroupQuot) :
            DivisibleHull w.valueGroupQuot) =
              ((0 : w.valueGroupQuot) : DivisibleHull w.valueGroupQuot) := by
          calc ((QuotientAddGroup.mk (⟨γ, hg⟩ : w.valueGroup) : w.valueGroupQuot) :
                DivisibleHull w.valueGroupQuot)
              = (1 : ℚ) • ((QuotientAddGroup.mk (⟨γ, hg⟩ : w.valueGroup) : w.valueGroupQuot) :
                  DivisibleHull w.valueGroupQuot) := (one_smul _ _).symm
            _ = L ((1 : ℚ) ⊗ₜ[ℤ] (QuotientAddGroup.mk (⟨γ, hg⟩ : w.valueGroup) :
                  w.valueGroupQuot)) := rfl
            _ = L 0 := by rw [ht0]
            _ = 0 := _root_.map_zero L
            _ = ((0 : w.valueGroupQuot) : DivisibleHull w.valueGroupQuot) :=
                ((DivisibleHull.coeAddMonoidHom w.valueGroupQuot).map_zero).symm
        obtain ⟨u, hu⟩ := DivisibleHull.mk_eq_mk.mp hL0
        simp only [PNat.val_ofNat, one_smul, smul_zero] at hu
        rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hu
        obtain ⟨c, hc⟩ := ((w.comap (algebraMap K (RatFunc K))).mem_valueGroup_field_iff _).mp hu
        refine htors u.val u.pos ⟨c, ?_⟩
        rw [← hγ, ← WithTop.coe_nsmul]
        exact hc.2.symm
      have hpos : 1 ≤ Cardinal.lift.{u₁} (Module.rank ℚ (ℚ ⊗[ℤ] w.valueGroupQuot)) := by
        rw [Cardinal.one_le_iff_pos, pos_iff_ne_zero, ne_eq, Cardinal.lift_eq_zero]
        exact hne0
      exact le_antisymm hineq (hpos.trans (le_add_of_nonneg_right zero_le))
    · have hge : 1 ≤ Algebra.trdeg (w.comap (algebraMap K (RatFunc K))).ResidueField
          w.ResidueField := by
        have h := (algebraicIndependent_unique_type_iff (x := fun _ : PUnit.{u₁ + 1} ↦ y)).mpr htr
        have hle := h.cardinalMk_le_trdeg
        rwa [Cardinal.mk_punit] at hle
      have hge' : 1 ≤ Cardinal.lift.{u₂}
          (Algebra.trdeg (w.comap (algebraMap K (RatFunc K))).ResidueField w.ResidueField) :=
        le_trans (by rw [Cardinal.lift_one]) (Cardinal.lift_le.mpr hge)
      exact le_antisymm hineq (hge'.trans (le_add_of_nonneg_left zero_le))

end Abhyankar

section Witnesses

/-- Non-vacuous witness over `ℚ`: the `(0, 1)` monomial valuation on `RatFunc ℚ` over the
trivial valuation on `ℚ` is valuation transcendental via its value-group rank. -/
theorem ratFunc_abhyankar_monomial_witness :
    let v : AddValuation ℚ (WithTop ℤ) :=
      AddValuation.of (fun x : ℚ ↦ if x = 0 then (⊤ : WithTop ℤ) else (0 : WithTop ℤ))
        (by simp) (by simp) (fun x y ↦ by
          by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> by_cases hxy : x + y = 0 <;>
            simp [hx, hy, hxy])
        (fun x y ↦ by
          by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [hx, hy, mul_eq_zero])
    (monomialRatFunc v 0 (1 : ℤ)).IsValuationTranscendental ∧
    (∀ n : ℕ, 0 < n → ¬ ∃ c : ℚ,
      n • monomialRatFunc v 0 (1 : ℤ) (RatFunc.X : RatFunc ℚ) =
        monomialRatFunc v 0 (1 : ℤ) (RatFunc.C c)) := by
  intro v
  have htors : ∀ n : ℕ, 0 < n → ¬ ∃ c : ℚ,
      n • monomialRatFunc v 0 (1 : ℤ) (RatFunc.X : RatFunc ℚ) =
        monomialRatFunc v 0 (1 : ℤ) (RatFunc.C c) := by
    intro n hn ⟨c, hc⟩
    have hX : (RatFunc.X : RatFunc ℚ) = RatFunc.X - RatFunc.C 0 := by simp
    rw [hX, monomialRatFunc_X_sub_C, WithTop.coe_one, monomialRatFunc_C] at hc
    by_cases hc0 : c = 0
    · rw [hc0, v.map_zero] at hc
      change n • (1 : WithTop ℤ) = ⊤ at hc
      rw [← WithTop.coe_one, ← WithTop.coe_nsmul] at hc
      exact WithTop.coe_ne_top hc
    · have hvc0 : v c = (0 : WithTop ℤ) := by simp [v, hc0]
      rw [hvc0] at hc
      change n • ((1 : ℤ) : WithTop ℤ) = ((0 : ℤ) : WithTop ℤ) at hc
      rw [← WithTop.coe_nsmul, WithTop.coe_inj, nsmul_eq_mul, mul_one] at hc
      omega
  refine ⟨(isValuationTranscendental_iff_ratFunc _).mpr (Or.inl ⟨RatFunc.X, ?_, ?_⟩), htors⟩
  · rw [← RatFunc.algebraMap_X]
    exact (map_ne_zero_iff _ (IsFractionRing.injective ℚ[X] (RatFunc ℚ))).mpr Polynomial.X_ne_zero
  · intro n hn ⟨c, hc⟩
    rw [RatFunc.algebraMap_eq_C] at hc
    exact htors n hn ⟨c, hc⟩

end Witnesses

end AddValuation
