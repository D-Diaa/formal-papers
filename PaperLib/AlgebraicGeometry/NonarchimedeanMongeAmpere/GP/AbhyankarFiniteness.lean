module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.BlowupComposition
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.ModelDomination
public import PaperLib.AlgebraicGeometry.Variety.Basic

import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import TauCeti.AlgebraicGeometry.ResidueField
import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint
import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.Basic

/-!
# Abhyankar Transcendence-Degree Bounds and Gauss Finiteness

We establish the Abhyankar transcendence-degree inequality for valuation rings and proper flat
models over `K°`, prove that Berkovich points reducing to top-dimensional special-fiber points
must lie over the generic point of `X`, prove the rank-1 valuation linear-independence bound
(`n ≤ [L : F₀]`), and deduce finiteness of the reduction preimage of every top-dimensional
special-fiber point as well as finiteness of maximal special-fiber points and of the set of
top-dimensional reduction points.

## Main results

- `AlgebraicGeometry.algebraicIndependent_lift_of_valuationSubring`
- `AlgebraicGeometry.trdeg_le_of_valuationSubring`
- `AlgebraicGeometry.reductionCenter_over_eq_closedPoint`
- `AlgebraicGeometry.specialFiberResidueFieldHom`
- `AlgebraicGeometry.trdeg_residueField_le_varietyDim_of_model`
- `AlgebraicGeometry.trdeg_residueField_valuationSubring_le`
- `AlgebraicGeometry.point_eq_genericPoint_of_trdeg_ge_varietyDim`
- `AlgebraicGeometry.point_eq_genericPoint_of_reductionCenter_trdeg_eq`
- `AlgebraicGeometry.exists_seminorm_lt_one_lt_of_ne`
- `AlgebraicGeometry.exists_seminorm_gt_one_and_lt_one`
- `AlgebraicGeometry.card_le_finrank_of_agree_on_subfield`
- `AlgebraicGeometry.finite_of_agree_on_subfield`
- `AlgebraicGeometry.finite_reductionCenter_preimage_of_trdeg_eq`
- `AlgebraicGeometry.finite_maximal_specialFiber`
- `AlgebraicGeometry.exists_integral_specialFiber_component`
- `AlgebraicGeometry.finite_topDim_reduction_points`
-/

public section

universe u

open CategoryTheory Limits Opposite TopologicalSpace TauCeti.AlgebraicGeometry
open scoped Cardinal

namespace AlgebraicGeometry

/-! ### Part 1: Abhyankar Transcendence-Degree Inequality -/

section Abhyankar

/-- Among finitely many nonzero elements of a field `K` with a valuation subring `R`, one achieves
maximal valuation so that all ratios by it belong to `R`. -/
theorem exists_div_mem_valuationSubring_of_finset {K : Type*} [Field K] (R : ValuationSubring K)
    {α : Type*} {s : Finset α} (hs : s.Nonempty) (f : α → K) (hf : ∀ a ∈ s, f a ≠ 0) :
    ∃ a₀ ∈ s, ∀ a ∈ s, f a / f a₀ ∈ R := by
  classical
  induction s using Finset.induction with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert a t hat ih =>
    by_cases ht : t.Nonempty
    · obtain ⟨b, hbt, hb⟩ := ih ht (fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))
      have ha0 : f a ≠ 0 := hf a (Finset.mem_insert_self a t)
      have hb0 : f b ≠ 0 := hf b (Finset.mem_insert_of_mem hbt)
      rcases R.mem_or_inv_mem (f a / f b) with h | h
      · refine ⟨b, Finset.mem_insert_of_mem hbt, fun x hx ↦ ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxt
        · exact h
        · exact hb x hxt
      · refine ⟨a, Finset.mem_insert_self a t, fun x hx ↦ ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxt
        · rw [div_self ha0]; exact R.one_mem
        · have hba : f b / f a ∈ R := by rwa [inv_div] at h
          have hmul : f x / f a = (f x / f b) * (f b / f a) := by
            field_simp [ha0, hb0]
          rw [hmul]
          exact R.toSubring.mul_mem (hb x hxt) hba
    · rw [Finset.not_nonempty_iff_eq_empty.mp ht]
      refine ⟨a, Finset.mem_singleton_self a, fun x hx ↦ ?_⟩
      rw [Finset.mem_singleton.mp hx, div_self (hf a (Finset.mem_insert_self a t))]
      exact R.one_mem

/-- Any family of elements in a subring `B ↪ L` over a valuation subring `R ⊆ K` whose
reductions in a field `F` over `κ(R)` are algebraically independent over `κ(R)` is already
algebraically independent over `K` in `L`. -/
theorem algebraicIndependent_lift_of_valuationSubring {K L F B : Type*} [Field K] [Field L]
    [Field F] [CommRing B] (R : ValuationSubring K) [Algebra K L]
    [Algebra (IsLocalRing.ResidueField R) F] (iB : B →+* L) (hiB : Function.Injective iB)
    (rB : R →+* B) (hL : ∀ c : R, iB (rB c) = algebraMap K L c) (ρ : B →+* F)
    (hF : ∀ c : R,
      ρ (rB c) = algebraMap (IsLocalRing.ResidueField R) F (IsLocalRing.residue R c))
    {ι : Type*} {x : ι → B}
    (hind : AlgebraicIndependent (IsLocalRing.ResidueField R) (ρ ∘ x)) :
    AlgebraicIndependent K (iB ∘ x) := by
  classical
  rw [algebraicIndependent_iff]
  intro P hP
  by_contra hPne
  have hsupp : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hPne
  obtain ⟨m₀, hm₀, hmax⟩ := exists_div_mem_valuationSubring_of_finset R hsupp
    (fun m ↦ P.coeff m) (fun m hm ↦ MvPolynomial.mem_support_iff.mp hm)
  let c₀ : K := P.coeff m₀
  have hc₀ : c₀ ≠ 0 := MvPolynomial.mem_support_iff.mp hm₀
  let coeffQ : (ι →₀ ℕ) → R := fun m ↦
    if hm : m ∈ P.support then ⟨P.coeff m / c₀, hmax m hm⟩ else 0
  let Q : MvPolynomial ι R := ∑ m ∈ P.support, MvPolynomial.monomial m (coeffQ m)
  have hQcoeff : ∀ m, Q.coeff m = coeffQ m := fun m ↦ by
    simp only [Q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
    by_cases hm : m ∈ P.support
    · simp only [hm, ite_true]
    · simp only [hm, ite_false, coeffQ, dite_false]
  have hQmap : MvPolynomial.map R.subtype Q = MvPolynomial.C c₀⁻¹ * P := by
    ext m
    rw [MvPolynomial.coeff_map, hQcoeff, MvPolynomial.coeff_C_mul]
    by_cases hm : m ∈ P.support
    · simp only [coeffQ, hm, dite_true, ValuationSubring.coe_subtype, div_eq_inv_mul]
    · have h0 : P.coeff m = 0 := Classical.not_not.mp (mt MvPolynomial.mem_support_iff.mpr hm)
      simp only [coeffQ, hm, dite_false, map_zero, h0, mul_zero]
  have hevalL : iB (MvPolynomial.eval₂ rB x Q) = 0 := by
    rw [MvPolynomial.hom_eval₂]
    have hcomp : iB.comp rB = (algebraMap K L).comp R.subtype := by
      ext c; exact hL c
    rw [hcomp, ← MvPolynomial.eval₂_map, ← MvPolynomial.aeval_def, hQmap, map_mul]
    change MvPolynomial.aeval (iB ∘ x) (MvPolynomial.C c₀⁻¹) *
      MvPolynomial.aeval (iB ∘ x) P = 0
    rw [hP, mul_zero]
  have hevalB : MvPolynomial.eval₂ rB x Q = 0 := hiB (hevalL.trans (map_zero iB).symm)
  have hevalF : MvPolynomial.aeval (ρ ∘ x) (MvPolynomial.map (IsLocalRing.residue R) Q) = 0 := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    have hcomp : (algebraMap (IsLocalRing.ResidueField R) F).comp (IsLocalRing.residue R) =
        ρ.comp rB := by
      ext c; exact (hF c).symm
    rw [hcomp]
    change MvPolynomial.eval₂ (ρ.comp rB) (fun i ↦ ρ (x i)) Q = 0
    rw [← MvPolynomial.hom_eval₂, hevalB, map_zero]
  have hQres0 : MvPolynomial.map (IsLocalRing.residue R) Q = 0 :=
    (algebraicIndependent_iff.mp hind) _ hevalF
  have h01 : (0 : IsLocalRing.ResidueField R) = 1 := by
    have hcm := congrArg
      (fun f : MvPolynomial ι (IsLocalRing.ResidueField R) ↦ f.coeff m₀) hQres0
    rw [MvPolynomial.coeff_map, hQcoeff] at hcm
    have hQm₀ : coeffQ m₀ = 1 := by
      apply Subtype.ext
      simp only [coeffQ, hm₀, dite_true, Subring.coe_one, c₀, div_self hc₀]
    rw [hQm₀, map_one] at hcm
    exact hcm.symm
  exact zero_ne_one h01

/-- **Abhyankar transcendence-degree bound** for a subring `B ↪ L` over a valuation subring
`R ⊆ K` admitting a surjection `B →+* F` onto a `κ(R)`-field `F`. -/
theorem trdeg_le_of_valuationSubring {K L F B : Type u} [Field K] [Field L] [Field F] [CommRing B]
    (R : ValuationSubring K) [Algebra K L] [Algebra (IsLocalRing.ResidueField R) F]
    (iB : B →+* L) (hiB : Function.Injective iB) (rB : R →+* B)
    (hL : ∀ c : R, iB (rB c) = algebraMap K L c) (ρ : B →+* F) (hρ : Function.Surjective ρ)
    (hF : ∀ c : R,
      ρ (rB c) = algebraMap (IsLocalRing.ResidueField R) F (IsLocalRing.residue R c)) :
    Algebra.trdeg (IsLocalRing.ResidueField R) F ≤ Algebra.trdeg K L := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis (IsLocalRing.ResidueField R) F
  have hchoose : ∀ a : s, ∃ b : B, ρ b = a.1 := fun a ↦ hρ a.1
  choose x hx using hchoose
  have hcomp : ρ ∘ x = ((↑) : s → F) := funext hx
  have hindF : AlgebraicIndependent (IsLocalRing.ResidueField R) (ρ ∘ x) := hcomp ▸ hs.1
  have hindL : AlgebraicIndependent K (iB ∘ x) :=
    algebraicIndependent_lift_of_valuationSubring R iB hiB rB hL ρ hF hindF
  rw [← hs.cardinalMk_eq_trdeg]
  exact hindL.cardinalMk_le_trdeg

/-- The reduction center of any Berkovich point on a proper flat model lies in the special fiber
over the closed point of `Spec K°`. -/
theorem reductionCenter_over_eq_closedPoint {K : Type u} [NormedField K] [IsUltrametricDist K]
    {X 𝒳 : Scheme.{u}} [Scheme.Over X (Spec (.of K))]
    [Scheme.Over 𝒳 (Spec (.of (NormedField.valuationSubring K)))] {j : X ⟶ 𝒳}
    (h𝒳 : IsProperFlatModelOver K X 𝒳 j) (p : X.BerkovichAnalytification K) :
    (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) (reductionCenter h𝒳 p) =
      IsLocalRing.closedPoint (NormedField.valuationSubring K) := by
  let zq : Spec (.of p.valuationSubring) := IsLocalRing.closedPoint p.valuationSubring
  have hcomp := congrArg (fun f : Spec (.of p.valuationSubring) ⟶
      Spec (.of (NormedField.valuationSubring K)) ↦ f zq) (reductionLift_fac_right h𝒳 p)
  rw [reductionCenter_def]
  exact hcomp.trans (IsLocalRing.comap_closedPoint p.baseToValuationSubring)

private lemma isLocalHom_baseRingToStalk_of_closedPoint {R : Type u} [CommRing R] [IsLocalRing R]
    (𝒳 : Scheme.{u}) [Scheme.Over 𝒳 (Spec (.of R))] {ξ : 𝒳}
    (hξ : (𝒳 ↘ Spec (.of R)) ξ = IsLocalRing.closedPoint R) :
    IsLocalHom (algebraMap R (𝒳.presheaf.stalk ξ)) := by
  let zξ : Spec (𝒳.presheaf.stalk ξ) := IsLocalRing.closedPoint (𝒳.presheaf.stalk ξ)
  have hcomp := congrArg (fun f : Spec (𝒳.presheaf.stalk ξ) ⟶ Spec (.of R) ↦ f zξ)
    (Scheme.fromSpecStalk_comp_over R 𝒳 ξ)
  have hL : (𝒳.fromSpecStalk ξ ≫ (𝒳 ↘ Spec (.of R))) zξ =
      IsLocalRing.closedPoint R := by
    change (𝒳 ↘ Spec (.of R)) (𝒳.fromSpecStalk ξ zξ) = _
    rw [Scheme.fromSpecStalk_closedPoint, hξ]
  have hR : Spec.map (CommRingCat.ofHom (algebraMap R (𝒳.presheaf.stalk ξ))) zξ =
      IsLocalRing.closedPoint R := hcomp.symm.trans hL
  have hcomap : (IsLocalRing.maximalIdeal (𝒳.presheaf.stalk ξ)).comap
      (algebraMap R (𝒳.presheaf.stalk ξ)) = IsLocalRing.maximalIdeal R :=
    congrArg PrimeSpectrum.asIdeal hR
  refine ⟨fun c hc ↦ ?_⟩
  by_contra hnu
  have hmem : c ∈ IsLocalRing.maximalIdeal R := (IsLocalRing.mem_maximalIdeal c).mpr hnu
  rw [← hcomap, Ideal.mem_comap] at hmem
  exact (IsLocalRing.mem_maximalIdeal _).mp hmem hc

/-- Canonical ring homomorphism `κ(K°) →+* κ(ξ)` at any point `ξ` in the special fiber of a
`K°`-scheme `𝒳`. -/
noncomputable def specialFiberResidueFieldHom (K : Type u) [NormedField K] [IsUltrametricDist K]
    (𝒳 : Scheme.{u}) [Scheme.Over 𝒳 (Spec (.of (NormedField.valuationSubring K)))] {ξ : 𝒳}
    (hξ : (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) ξ =
      IsLocalRing.closedPoint (NormedField.valuationSubring K)) :
    IsLocalRing.ResidueField (NormedField.valuationSubring K) →+* 𝒳.residueField ξ :=
  let _ : IsLocalHom (algebraMap (NormedField.valuationSubring K) (𝒳.presheaf.stalk ξ)) :=
    isLocalHom_baseRingToStalk_of_closedPoint 𝒳 hξ
  IsLocalRing.ResidueField.map
    (algebraMap (NormedField.valuationSubring K) (𝒳.presheaf.stalk ξ))

@[simp]
theorem specialFiberResidueFieldHom_residue (K : Type u) [NormedField K] [IsUltrametricDist K]
    (𝒳 : Scheme.{u}) [Scheme.Over 𝒳 (Spec (.of (NormedField.valuationSubring K)))] {ξ : 𝒳}
    (hξ : (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) ξ =
      IsLocalRing.closedPoint (NormedField.valuationSubring K))
    (c : NormedField.valuationSubring K) :
    specialFiberResidueFieldHom K 𝒳 hξ
        (IsLocalRing.residue (NormedField.valuationSubring K) c) =
      algebraMap (NormedField.valuationSubring K) (𝒳.residueField ξ) c := by
  let _ : IsLocalHom (algebraMap (NormedField.valuationSubring K) (𝒳.presheaf.stalk ξ)) :=
    isLocalHom_baseRingToStalk_of_closedPoint 𝒳 hξ
  exact IsLocalRing.ResidueField.map_residue
    (algebraMap (NormedField.valuationSubring K) (𝒳.presheaf.stalk ξ)) c

private lemma residueFieldFromBase_eq_algebraMap {K : Type u} [Field K] {X : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] (x : X) (c : K) :
    X.residueFieldFromBase K x c = algebraMap K (X.residueField x) c := by
  rw [Scheme.residueFieldBaseAlgebra_eq_compHom K X x, Algebra.compHom_algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply, Scheme.residueFieldFromBase_eq_Γevaluation]
  rfl

private lemma baseRingToFunctionField_model_compat {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}} [Scheme.Over X (Spec (.of K))]
    [Scheme.Over 𝒳 (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] [IsIntegral 𝒳] {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    (c : NormedField.valuationSubring K) :
    let _ : IsOpenImmersion j := isOpenImmersion_of_isProperFlatModelOver K h𝒳
    j.functionFieldMap (algebraMap (NormedField.valuationSubring K) 𝒳.functionField c) =
      algebraMap K X.functionField (c : K) := by
  let _ : IsOpenImmersion j := isOpenImmersion_of_isProperFlatModelOver K h𝒳
  have hspec :
      Spec.map (CommRingCat.ofHom
          (algebraMap (NormedField.valuationSubring K) 𝒳.functionField) ≫ j.functionFieldMap) =
        Spec.map (CommRingCat.ofHom ((algebraMap K X.functionField).comp
          (NormedField.valuationSubring K).subtype)) := by
    rw [Spec.map_comp, ← Scheme.fromSpecStalk_genericPoint_comp_over,
      Scheme.Hom.SpecMap_functionFieldMap_fromSpecStalk_assoc, h𝒳.isPullback.w,
      ← Category.assoc, Scheme.fromSpecStalk_genericPoint_comp_over,
      NormedField.specValuationSubringMap_def, ← Spec.map_comp]
    rfl
  exact ConcreteCategory.congr_hom (Spec.map_injective hspec) c

/-- For any point `ξ` in the special fiber of an integral proper flat model `𝒳` of `X`,
`trdeg_{κ(K°)} κ(ξ) ≤ dim_K X`. -/
theorem trdeg_residueField_le_varietyDim_of_model (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}} [Scheme.Over X (Spec (.of K))]
    [Scheme.Over 𝒳 (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] [IsIntegral 𝒳] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j) {ξ : 𝒳}
    (hξ : (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) ξ =
      IsLocalRing.closedPoint (NormedField.valuationSubring K)) :
    let _ := (specialFiberResidueFieldHom K 𝒳 hξ).toAlgebra
    Algebra.trdeg (IsLocalRing.ResidueField (NormedField.valuationSubring K))
      (𝒳.residueField ξ) ≤ (X.varietyDim K : Cardinal) := by
  let _ : IsOpenImmersion j := isOpenImmersion_of_isProperFlatModelOver K h𝒳
  let _ : Algebra (IsLocalRing.ResidueField (NormedField.valuationSubring K))
      (𝒳.residueField ξ) := (specialFiberResidueFieldHom K 𝒳 hξ).toAlgebra
  rw [Scheme.cast_varietyDim_eq_trdeg_functionField K]
  let iB : 𝒳.presheaf.stalk ξ →+* X.functionField :=
    j.functionFieldMap.hom.comp (algebraMap (𝒳.presheaf.stalk ξ) 𝒳.functionField)
  have hiB : Function.Injective iB :=
    j.functionFieldMap.hom.injective.comp
      (IsFractionRing.injective (𝒳.presheaf.stalk ξ) 𝒳.functionField)
  have hL : ∀ c : NormedField.valuationSubring K,
      iB (algebraMap (NormedField.valuationSubring K) (𝒳.presheaf.stalk ξ) c) =
        algebraMap K X.functionField (c : K) := fun c ↦ by
    change j.functionFieldMap (algebraMap (𝒳.presheaf.stalk ξ) 𝒳.functionField
      (algebraMap (NormedField.valuationSubring K) (𝒳.presheaf.stalk ξ) c)) = _
    rw [← IsScalarTower.algebraMap_apply (NormedField.valuationSubring K) (𝒳.presheaf.stalk ξ)
      𝒳.functionField c]
    exact baseRingToFunctionField_model_compat h𝒳 c
  have hF : ∀ c : NormedField.valuationSubring K,
      (𝒳.residue ξ).hom
          (algebraMap (NormedField.valuationSubring K) (𝒳.presheaf.stalk ξ) c) =
        algebraMap (IsLocalRing.ResidueField (NormedField.valuationSubring K))
          (𝒳.residueField ξ) (IsLocalRing.residue (NormedField.valuationSubring K) c) :=
    fun c ↦ by
    change (𝒳.residue ξ).hom
        (algebraMap (NormedField.valuationSubring K) (𝒳.presheaf.stalk ξ) c) =
      specialFiberResidueFieldHom K 𝒳 hξ
        (IsLocalRing.residue (NormedField.valuationSubring K) c)
    rw [specialFiberResidueFieldHom_residue]
    rfl
  exact trdeg_le_of_valuationSubring (NormedField.valuationSubring K) iB hiB
    (algebraMap (NormedField.valuationSubring K) (𝒳.presheaf.stalk ξ)) hL (𝒳.residue ξ).hom
    Ideal.Quotient.mk_surjective hF

/-- For any Berkovich point `p ∈ X^{\mathrm{an}}`, the residue field of its valuation subring
satisfies `trdeg_{κ(K°)} κ(R_p) ≤ trdeg_K κ(p.point)`. -/
theorem trdeg_residueField_valuationSubring_le {K : Type u} [NormedField K] [IsUltrametricDist K]
    {X : Scheme.{u}} [Scheme.Over X (Spec (.of K))] (p : X.BerkovichAnalytification K) :
    let _ := (IsLocalRing.ResidueField.map p.baseToValuationSubring).toAlgebra
    Algebra.trdeg (IsLocalRing.ResidueField (NormedField.valuationSubring K))
      (IsLocalRing.ResidueField p.valuationSubring) ≤
      Algebra.trdeg K (X.residueField p.point) := by
  let _ : Algebra (IsLocalRing.ResidueField (NormedField.valuationSubring K))
      (IsLocalRing.ResidueField p.valuationSubring) :=
    (IsLocalRing.ResidueField.map p.baseToValuationSubring).toAlgebra
  refine trdeg_le_of_valuationSubring (NormedField.valuationSubring K)
    p.valuationSubring.subtype Subtype.val_injective p.baseToValuationSubring
    (fun c ↦ ?_) (IsLocalRing.residue p.valuationSubring) Ideal.Quotient.mk_surjective
    (fun c ↦ ?_)
  · change X.residueFieldFromBase K p.point (c : K) = algebraMap K (X.residueField p.point) (c : K)
    exact residueFieldFromBase_eq_algebraMap p.point (c : K)
  · exact (IsLocalRing.ResidueField.map_residue p.baseToValuationSubring c).symm

/-- On an integral scheme locally of finite type over a field `K`, any point whose residue field
has transcendence degree at least `X.varietyDim K` over `K` must be the generic point of `X`. -/
theorem point_eq_genericPoint_of_trdeg_ge_varietyDim (K : Type u) [Field K] {X : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [IsIntegral X] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    {x : X} (hge : (X.varietyDim K : Cardinal) ≤ Algebra.trdeg K (X.residueField x)) :
    x = genericPoint X := by
  have hlt : Algebra.trdeg K (X.residueField x) < Cardinal.aleph0 := by
    obtain ⟨A, g, _, y, φ, hφ, rfl, hA⟩ :=
      (X ↘ Spec (.of K)).exists_isOpenImmersion_finiteType x
    let _ : Algebra K A := φ.hom.toAlgebra
    have _ : Algebra.FiniteType K A := hA
    have _ := y.isPrime
    rw [(g.residueFieldAlgEquivOfIsOpenImmersion φ hφ y).trdeg_eq]
    have _ : Algebra.FiniteType K (A ⧸ y.asIdeal) := Algebra.FiniteType.of_surjective
      (IsScalarTower.toAlgHom K A (A ⧸ y.asIdeal)) Ideal.Quotient.mk_surjective
    have hltQ : Algebra.trdeg K (A ⧸ y.asIdeal) < Cardinal.aleph0 :=
      trdeg_lt_aleph0_of_finiteType
    have htr_eq : Algebra.trdeg K y.asIdeal.ResidueField = Algebra.trdeg K (A ⧸ y.asIdeal) := by
      have _ : Algebra.IsAlgebraic (A ⧸ y.asIdeal) y.asIdeal.ResidueField := by
        refine ⟨fun z ↦ ?_⟩
        obtain ⟨⟨a, s⟩, hsz⟩ := IsLocalization.surj (nonZeroDivisors (A ⧸ y.asIdeal)) z
        have hs0 : (s : A ⧸ y.asIdeal) ≠ 0 := nonZeroDivisors.ne_zero s.2
        refine ⟨Polynomial.C (s : A ⧸ y.asIdeal) * Polynomial.X - Polynomial.C a, ?_, ?_⟩
        · intro h0
          have h1 := congrArg (fun p : Polynomial (A ⧸ y.asIdeal) ↦ p.coeff 1) h0
          simp [hs0] at h1
        · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
          rw [mul_comm, hsz, sub_self]
      have hadd := trdeg_add_eq K (A ⧸ y.asIdeal) (A := y.asIdeal.ResidueField)
      rw [trdeg_eq_zero (R := A ⧸ y.asIdeal), add_zero] at hadd
      exact hadd.symm
    rwa [htr_eq]
  have hnat : X.varietyDim K ≤ (Algebra.trdeg K (X.residueField x)).toNat := by
    rw [← Nat.cast_le (α := Cardinal), Cardinal.cast_toNat_of_lt_aleph0 hlt]
    exact hge
  have hsum := TauCeti.AlgebraicGeometry.coheight_add_height_eq_topologicalKrullDim K x
  rw [TauCeti.AlgebraicGeometry.height_eq_toNat_trdeg_residueField K x,
    Scheme.topologicalKrullDim_eq_varietyDim K] at hsum
  have hcoh : Order.coheight x = 0 := by
    cases hc : Order.coheight x with
    | top =>
      rw [hc, ← WithBot.coe_add, top_add] at hsum
      exact (WithTop.top_ne_coe (WithBot.coe_inj.mp hsum)).elim
    | coe n =>
      rw [hc] at hsum
      have hne : n + (Algebra.trdeg K (X.residueField x)).toNat = X.varietyDim K := by
        exact_mod_cast hsum
      have hn0 : n = 0 := by omega
      simp [hn0]
  exact TauCeti.AlgebraicGeometry.Scheme.eq_genericPoint_of_isMax (Order.coheight_eq_zero.mp hcoh)

/-- Any Berkovich point `p ∈ X^{\mathrm{an}}` whose reduction center `red_𝒳(p)` has residue
field transcendence degree at least `X.varietyDim K` over `κ(K°)` must satisfy
`p.point = genericPoint X`. -/
theorem point_eq_genericPoint_of_reductionCenter_trdeg_eq {K : Type u} [NormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}} [Scheme.Over X (Spec (.of K))]
    [Scheme.Over 𝒳 (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] [LocallyOfFiniteType (X ↘ Spec (.of K))] {j : X ⟶ 𝒳}
    (h𝒳 : IsProperFlatModelOver K X 𝒳 j) {p : X.BerkovichAnalytification K}
    (hge : let _ := (specialFiberResidueFieldHom K 𝒳
        (reductionCenter_over_eq_closedPoint h𝒳 p)).toAlgebra
      (X.varietyDim K : Cardinal) ≤
        Algebra.trdeg (IsLocalRing.ResidueField (NormedField.valuationSubring K))
          (𝒳.residueField (reductionCenter h𝒳 p))) :
    p.point = genericPoint X := by
  let R := NormedField.valuationSubring K
  let κ := IsLocalRing.ResidueField R
  let kp := IsLocalRing.ResidueField p.valuationSubring
  let _ : Algebra κ (𝒳.residueField (reductionCenter h𝒳 p)) :=
    (specialFiberResidueFieldHom K 𝒳 (reductionCenter_over_eq_closedPoint h𝒳 p)).toAlgebra
  let _ : Algebra κ kp := (IsLocalRing.ResidueField.map p.baseToValuationSubring).toAlgebra
  let g : Spec (.of kp) ⟶ 𝒳 :=
    Spec.map (CommRingCat.ofHom (IsLocalRing.residue p.valuationSubring)) ≫ reductionLift h𝒳 p
  let w : Spec (.of kp) := IsLocalRing.closedPoint kp
  have hgw : g w = reductionCenter h𝒳 p := by
    rw [reductionCenter_def]
    change reductionLift h𝒳 p
      (Spec.map (CommRingCat.ofHom (IsLocalRing.residue p.valuationSubring)) w) = _
    congr 1
    exact IsLocalRing.comap_closedPoint (IsLocalRing.residue p.valuationSubring)
  let φ : 𝒳.residueField (reductionCenter h𝒳 p) →+* kp :=
    ((𝒳.residueFieldCongr hgw.symm).hom ≫ g.residueFieldMap w ≫
      (Scheme.Spec.residueFieldIsoOfField w).hom).hom
  have hg_over : g ≫ (𝒳 ↘ Spec (.of R)) =
      Spec.map (CommRingCat.ofHom ((IsLocalRing.residue p.valuationSubring).comp
        p.baseToValuationSubring)) := by
    dsimp only [g]
    rw [Category.assoc, reductionLift_fac_right, ← Spec.map_comp]
    rfl
  have hφ_compat : ∀ c : R,
      φ (algebraMap R (𝒳.residueField (reductionCenter h𝒳 p)) c) =
        IsLocalRing.residue p.valuationSubring (p.baseToValuationSubring c) := by
    intro c
    have hspec :
        Spec.map (CommRingCat.ofHom (algebraMap R (𝒳.residueField (reductionCenter h𝒳 p))) ≫
            CommRingCat.ofHom φ) =
          Spec.map (CommRingCat.ofHom ((IsLocalRing.residue p.valuationSubring).comp
            p.baseToValuationSubring)) := by
      rw [Spec.map_comp, ← Scheme.fromSpecResidueField_comp_over R 𝒳 (reductionCenter h𝒳 p)]
      have hφ_fac : Spec.map (CommRingCat.ofHom φ) ≫
          𝒳.fromSpecResidueField (reductionCenter h𝒳 p) = g := by
        dsimp only [φ]
        rw [CommRingCat.ofHom_hom, Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc,
          Scheme.residueFieldCongr_fromSpecResidueField,
          Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField, ← Category.assoc]
        have hself : Spec.map (Scheme.Spec.residueFieldIsoOfField w).hom ≫
            (Spec (.of kp)).fromSpecResidueField w = 𝟙 (Spec (.of kp)) := by
          have h1 := (Spec (.of kp)).fromSpecResidueField_comp_over (k := kp) w
          have hbase : (Spec (.of kp) ↘ Spec (.of kp)) = 𝟙 (Spec (.of kp)) := by
            rw [specOverSpec_over]; exact Spec.map_id _
          rw [hbase, Category.comp_id] at h1
          have h2 : (Scheme.Spec.residueFieldIsoOfField w).inv =
              CommRingCat.ofHom (algebraMap kp ((Spec (.of kp)).residueField w)) := by
            rw [Scheme.Spec.residueFieldIsoOfField_inv]
            ext a
            rw [Scheme.algebraMap_residueField_eq_residue_comp_baseRingToStalk,
              CommRingCat.ofHom_apply, RingHom.comp_apply, Scheme.residue_baseRingToStalk,
              Scheme.Modules.baseRingToGlobalSections_apply, hbase, Scheme.Hom.id_appTop]
            simp only [CommRingCat.id_apply]
            rfl
          rw [h1, ← h2, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id]
        rw [hself, Category.id_comp]
      rw [← Category.assoc, hφ_fac, hg_over]
    exact ConcreteCategory.congr_hom (Spec.map_injective hspec) c
  let φAlg : 𝒳.residueField (reductionCenter h𝒳 p) →ₐ[κ] kp :=
    { toRingHom := φ
      commutes' := fun a ↦ by
        obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective a
        change φ (specialFiberResidueFieldHom K 𝒳 _ (IsLocalRing.residue R c)) =
          IsLocalRing.ResidueField.map p.baseToValuationSubring (IsLocalRing.residue R c)
        rw [specialFiberResidueFieldHom_residue, hφ_compat c,
          IsLocalRing.ResidueField.map_residue] }
  have h1 : Algebra.trdeg κ (𝒳.residueField (reductionCenter h𝒳 p)) ≤
      Algebra.trdeg κ kp :=
    trdeg_le_of_injective φAlg φAlg.injective
  have h2 := trdeg_residueField_valuationSubring_le p
  exact point_eq_genericPoint_of_trdeg_ge_varietyDim K ((hge.trans h1).trans h2)

end Abhyankar

/-! ### Part 2: Rank-1 Valuation Linear-Independence Bound and Gauss Finiteness -/

section RankOneIndependence

private lemma seminorm_eq_zero_iff_of_field {L : Type*} [Field L] (v : MulRingSeminorm L)
    {a : L} : v a = 0 ↔ a = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ map_zero v⟩
  by_contra hne
  have h1 : v a * v a⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hne, map_one]
  rw [h0, zero_mul] at h1
  exact zero_ne_one h1

private lemma seminorm_pos_iff_of_field {L : Type*} [Field L] (v : MulRingSeminorm L)
    {a : L} : 0 < v a ↔ a ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (apply_nonneg v a), ne_comm,
    not_iff_not, seminorm_eq_zero_iff_of_field]

private lemma seminorm_inv_of_field {L : Type*} [Field L] (v : MulRingSeminorm L) (a : L) :
    v a⁻¹ = (v a)⁻¹ := by
  by_cases ha : a = 0
  · simp [ha]
  · refine eq_inv_of_mul_eq_one_right ?_
    rw [← map_mul, mul_inv_cancel₀ ha, map_one]

private lemma seminorm_div_of_field {L : Type*} [Field L] (v : MulRingSeminorm L) (a b : L) :
    v (a / b) = v a / v b := by
  rw [div_eq_mul_inv, div_eq_mul_inv, map_mul, seminorm_inv_of_field]

private lemma seminorm_add_eq_max_of_ne {L : Type*} [Field L] {v : MulRingSeminorm L}
    (hu : v.IsUltrametric) {a b : L} (hne : v a ≠ v b) :
    v (a + b) = max (v a) (v b) := by
  refine le_antisymm (hu a b) ?_
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [max_eq_right hlt.le]
    have h1 : v b ≤ max (v (a + b)) (v a) := by
      have := hu (a + b) (-a)
      simpa [map_neg_eq_map] using this
    exact (le_max_iff.mp h1).resolve_right (not_le_of_gt hlt)
  · rw [max_eq_left hgt.le]
    have h1 : v a ≤ max (v (a + b)) (v b) := by
      have := hu (a + b) (-b)
      simpa [map_neg_eq_map] using this
    exact (le_max_iff.mp h1).resolve_right (not_le_of_gt hgt)

private lemma seminorm_sum_lt_of_forall_lt {L : Type*} [Field L] {v : MulRingSeminorm L}
    (hu : v.IsUltrametric) {ι : Type*} (s : Finset ι) (f : ι → L) {M : ℝ} (hM : 0 < M)
    (hf : ∀ i ∈ s, v (f i) < M) : v (∑ i ∈ s, f i) < M := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hM
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat]
    refine (hu _ _).trans_lt (max_lt (hf a (Finset.mem_insert_self a t)) ?_)
    exact ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)

/-- Two distinct multiplicative seminorms on a field extension `L / K` extending `‖·‖` on a
nontrivially normed field `K` are separated by an element `z ∈ L` with `v₁ z < 1 < v₂ z`. -/
theorem exists_seminorm_lt_one_lt_of_ne {K L : Type*} [NontriviallyNormedField K] [Field L]
    [Algebra K L] {v₁ v₂ : MulRingSeminorm L}
    (hv₁ : ∀ c : K, v₁ (algebraMap K L c) = ‖c‖)
    (hv₂ : ∀ c : K, v₂ (algebraMap K L c) = ‖c‖)
    (hne : v₁ ≠ v₂) : ∃ z : L, v₁ z < 1 ∧ 1 < v₂ z := by
  have hex : ∃ a : L, v₁ a ≠ v₂ a := by
    by_contra h
    push Not at h
    exact hne (DFunLike.ext _ _ h)
  obtain ⟨a, ha⟩ := hex
  have ha0 : a ≠ 0 := fun h0 ↦ ha (by simp [h0])
  have hpair : ∃ b : L, 0 < v₁ b ∧ v₁ b < v₂ b := by
    rcases lt_or_gt_of_ne ha with hlt | hgt
    · exact ⟨a, (seminorm_pos_iff_of_field v₁).mpr ha0, hlt⟩
    · refine ⟨a⁻¹, (seminorm_pos_iff_of_field v₁).mpr (inv_ne_zero ha0), ?_⟩
      rw [seminorm_inv_of_field, seminorm_inv_of_field]
      exact inv_strictAnti₀ ((seminorm_pos_iff_of_field v₂).mpr ha0) hgt
  obtain ⟨b, hb1, hb12⟩ := hpair
  have hb2 : 0 < v₂ b := hb1.trans hb12
  obtain ⟨π, hπ0, hπ1⟩ := NormedField.exists_norm_lt_one K
  have hratio_lt : v₁ b / v₂ b < 1 := (div_lt_one hb2).mpr hb12
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hπ0 hratio_lt
  rw [div_pow, div_lt_iff₀ (pow_pos hb2 n)] at hn
  let r : ℝ := ‖π‖⁻¹
  have hr1 : 1 < r := (one_lt_inv₀ hπ0).mpr hπ1
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have hlogr : 0 < Real.log r := Real.log_pos hr1
  have h1pos : 0 < v₁ (b ^ n) := by rw [map_pow]; exact pow_pos hb1 n
  have hr_mul : r * v₁ (b ^ n) < v₂ (b ^ n) := by
    rw [map_pow, map_pow]
    calc r * (v₁ b) ^ n = ‖π‖⁻¹ * (v₁ b) ^ n := rfl
      _ < ‖π‖⁻¹ * (‖π‖ * (v₂ b) ^ n) := mul_lt_mul_of_pos_left hn (inv_pos.mpr hπ0)
      _ = (v₂ b) ^ n := by field_simp [hπ0.ne']
  let k : ℤ := ⌊Real.log (v₁ (b ^ n)) / Real.log r⌋ + 1
  have hk_gt : Real.log (v₁ (b ^ n)) / Real.log r < (k : ℝ) := by
    push_cast [k]; exact Int.lt_floor_add_one _
  have hk_le : (k : ℝ) ≤ Real.log (v₁ (b ^ n)) / Real.log r + 1 := by
    push_cast [k]; linarith [Int.floor_le (Real.log (v₁ (b ^ n)) / Real.log r)]
  have hlog_lt : Real.log (v₁ (b ^ n)) < (k : ℝ) * Real.log r :=
    (div_lt_iff₀ hlogr).mp hk_gt
  have hlog_le : (k : ℝ) * Real.log r ≤ Real.log (r * v₁ (b ^ n)) := by
    rw [Real.log_mul hr0.ne' h1pos.ne']
    have hmul := mul_le_mul_of_nonneg_right hk_le hlogr.le
    rw [add_mul, one_mul, div_mul_cancel₀ _ hlogr.ne'] at hmul
    linarith
  have hpow_eq : r ^ k = Real.exp ((k : ℝ) * Real.log r) := by
    rw [← Real.rpow_intCast r k, Real.rpow_def_of_pos hr0, mul_comm]
  have hlt1 : v₁ (b ^ n) < r ^ k := by
    rw [hpow_eq, ← Real.exp_log h1pos]
    exact Real.exp_lt_exp.mpr hlog_lt
  have hlt2 : r ^ k < v₂ (b ^ n) := by
    have hle : r ^ k ≤ r * v₁ (b ^ n) := by
      rw [hpow_eq, ← Real.exp_log (mul_pos hr0 h1pos)]
      exact Real.exp_le_exp.mpr hlog_le
    exact hle.trans_lt hr_mul
  refine ⟨algebraMap K L (π ^ k) * b ^ n, ?_, ?_⟩
  · rw [map_mul, hv₁, norm_zpow, show ‖π‖ ^ k = (r ^ k)⁻¹ by simp [r]]
    exact (inv_mul_lt_one₀ (zpow_pos hr0 k)).mpr hlt1
  · rw [map_mul, hv₂, norm_zpow, show ‖π‖ ^ k = (r ^ k)⁻¹ by simp [r]]
    exact (one_lt_inv_mul₀ (zpow_pos hr0 k)).mpr hlt2

private lemma exists_pow_mul_lt_one {a b : ℝ} (ha : a < 1) (hb : 0 ≤ b) :
    ∃ n : ℕ, a ^ n * b < 1 := by
  by_cases hb0 : b = 0
  · exact ⟨0, by simp [hb0]⟩
  · have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos one_pos hb_pos) ha
    exact ⟨n, by rwa [lt_div_iff₀ hb_pos] at hn⟩

/-- Weak approximation isolation: for any finite injective family of ultrametric multiplicative
seminorms `v₀, ..., v_m` on `L / K` extending `‖·‖`, there is `x ∈ L` with `1 < v₀(x)`
and `v_j(x) < 1` for all `j ≠ 0`. -/
theorem exists_seminorm_gt_one_and_lt_one {K L : Type*} [NontriviallyNormedField K] [Field L]
    [Algebra K L] : ∀ {m : ℕ} (v : Fin (m + 1) → MulRingSeminorm L),
    (∀ i, (v i).IsUltrametric) →
    (∀ i c, v i (algebraMap K L c) = ‖c‖) →
    Function.Injective v →
    ∃ x : L, 1 < v 0 x ∧ ∀ j : Fin (m + 1), j ≠ 0 → v j x < 1
  | 0, v, _, hv_ext, _ => by
    obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm K
    refine ⟨algebraMap K L c, by rwa [hv_ext], fun j hj ↦ ?_⟩
    exact absurd (Fin.eq_zero j) hj
  | m + 1, v, hv_u, hv_ext, hv_inj => by
    let v' : Fin (m + 1) → MulRingSeminorm L := fun i ↦ v i.castSucc
    have hv'_inj : Function.Injective v' := hv_inj.comp (Fin.castSucc_injective (m + 1))
    obtain ⟨y, hy0, hy_lt⟩ := exists_seminorm_gt_one_and_lt_one v'
      (fun i ↦ hv_u i.castSucc) (fun i c ↦ hv_ext i.castSucc c) hv'_inj
    let jL : Fin (m + 2) := Fin.last (m + 1)
    have hneL : v jL ≠ v 0 := fun h ↦ by
      have h0 := congrArg Fin.val (hv_inj h)
      simp [jL] at h0
    obtain ⟨w, hwL, hw0⟩ := exists_seminorm_lt_one_lt_of_ne (hv_ext jL) (hv_ext 0) hneL
    have hy0' : 1 < v 0 y := hy0
    have hcast_ne : ∀ k : Fin (m + 1), k.castSucc ≠ 0 → k ≠ 0 := fun k hk h0 ↦
      hk (by simp [h0])
    rcases lt_trichotomy (v jL y) 1 with hLlt | hLeq | hLgt
    · refine ⟨y, hy0', fun j ↦ Fin.lastCases (fun _ ↦ hLlt) (fun k hk ↦ ?_) j⟩
      exact hy_lt k (hcast_ne k hk)
    · choose N hN using fun k : {k : Fin (m + 1) // k ≠ 0} ↦
        exists_pow_mul_lt_one (hy_lt k.1 k.2) (apply_nonneg (v k.1.castSucc) w)
      let n₀ : ℕ := Finset.univ.sup N
      refine ⟨y ^ n₀ * w, ?_, fun j ↦ Fin.lastCases (fun _ ↦ ?_) (fun k hk ↦ ?_) j⟩
      · rw [map_mul, map_pow]
        exact one_lt_mul_of_le_of_lt (one_le_pow₀ hy0'.le) hw0
      · rw [map_mul, map_pow, hLeq, one_pow, one_mul]; exact hwL
      · have hk0 : k ≠ 0 := hcast_ne k hk
        rw [map_mul, map_pow]
        let k' : {k : Fin (m + 1) // k ≠ 0} := ⟨k, hk0⟩
        have hle : (v k.castSucc y) ^ n₀ ≤ (v k.castSucc y) ^ N k' :=
          pow_le_pow_of_le_one (apply_nonneg _ _) (hy_lt k hk0).le
            (Finset.le_sup (f := N) (Finset.mem_univ k'))
        exact (mul_le_mul_of_nonneg_right hle (apply_nonneg _ _)).trans_lt (hN k')
    · choose N hN using fun k : {k : Fin (m + 1) // k ≠ 0} ↦
        exists_pow_mul_lt_one (hy_lt k.1 k.2) (apply_nonneg (v k.1.castSucc) w)
      let n₀ : ℕ := max 1 (Finset.univ.sup N)
      have hn₀_pos : 0 < n₀ := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
      let u : L := y ^ n₀ / (1 + y ^ n₀)
      have hu0 : v 0 u = 1 := by
        have hgt : v 0 1 < v 0 (y ^ n₀) := by
          rw [map_one, map_pow]; exact one_lt_pow₀ hy0' hn₀_pos.ne'
        have hadd : v 0 (1 + y ^ n₀) = v 0 (y ^ n₀) := by
          rw [seminorm_add_eq_max_of_ne (hv_u 0) hgt.ne, max_eq_right hgt.le]
        rw [seminorm_div_of_field, hadd, div_self (by linarith [map_one (v 0)])]
      have huL : v jL u = 1 := by
        have hgt : v jL 1 < v jL (y ^ n₀) := by
          rw [map_one, map_pow]; exact one_lt_pow₀ hLgt hn₀_pos.ne'
        have hadd : v jL (1 + y ^ n₀) = v jL (y ^ n₀) := by
          rw [seminorm_add_eq_max_of_ne (hv_u jL) hgt.ne, max_eq_right hgt.le]
        rw [seminorm_div_of_field, hadd, div_self (by linarith [map_one (v jL)])]
      refine ⟨u * w, ?_, fun j ↦ Fin.lastCases (fun _ ↦ ?_) (fun k hk ↦ ?_) j⟩
      · rw [map_mul, hu0, one_mul]; exact hw0
      · rw [map_mul, huL, one_mul]; exact hwL
      · have hk0 : k ≠ 0 := hcast_ne k hk
        have hlt : v k.castSucc (y ^ n₀) < v k.castSucc 1 := by
          rw [map_one, map_pow]
          exact pow_lt_one₀ (apply_nonneg _ _) (hy_lt k hk0) hn₀_pos.ne'
        have hadd : v k.castSucc (1 + y ^ n₀) = 1 := by
          rw [seminorm_add_eq_max_of_ne (hv_u k.castSucc) hlt.ne', max_eq_left hlt.le, map_one]
        have huk : v k.castSucc u = (v k.castSucc y) ^ n₀ := by
          rw [seminorm_div_of_field, hadd, div_one, map_pow]
        rw [map_mul, huk]
        let k' : {k : Fin (m + 1) // k ≠ 0} := ⟨k, hk0⟩
        have hle : (v k.castSucc y) ^ n₀ ≤ (v k.castSucc y) ^ N k' :=
          pow_le_pow_of_le_one (apply_nonneg _ _) (hy_lt k hk0).le
            ((Finset.le_sup (f := N) (Finset.mem_univ k')).trans (le_max_right _ _))
        exact (mul_le_mul_of_nonneg_right hle (apply_nonneg _ _)).trans_lt (hN k')

/-- **Rank-1 valuation linear-independence bound**: at most `[L : F₀]` pairwise distinct
ultrametric multiplicative seminorms on `L` extending `‖·‖` on `K` can agree on a subfield
`F₀ ⊆ L` of finite codimension. -/
theorem card_le_finrank_of_agree_on_subfield {K F₀ L : Type*} [NontriviallyNormedField K]
    [Field F₀] [Field L] [Algebra K L] [Algebra F₀ L] [FiniteDimensional F₀ L]
    {n : ℕ} (v : Fin n → MulRingSeminorm L)
    (hv_u : ∀ i, (v i).IsUltrametric)
    (hv_ext : ∀ i c, v i (algebraMap K L c) = ‖c‖)
    (hv_F₀ : ∀ i j (c : F₀), v i (algebraMap F₀ L c) = v j (algebraMap F₀ L c))
    (hv_inj : Function.Injective v) : n ≤ Module.finrank F₀ L := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ m =>
    have hex : ∀ i : Fin (m + 1),
        ∃ e : L, v i e = 1 ∧ ∀ j : Fin (m + 1), j ≠ i → v j e < 1 := by
      intro i
      let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 i
      obtain ⟨x, hx0, hxlt⟩ := exists_seminorm_gt_one_and_lt_one (v ∘ σ)
        (fun k ↦ hv_u (σ k)) (fun k c ↦ hv_ext (σ k) c) (hv_inj.comp σ.injective)
      have hxi : 1 < v i x := by simpa [σ] using hx0
      have hx_ne : ∀ j : Fin (m + 1), j ≠ i → v j x < 1 := fun j hj ↦ by
        have h1 : σ.symm j ≠ 0 := fun h0 ↦ hj (by
          have := congrArg σ h0; simpa [σ] using this)
        have h2 := hxlt (σ.symm j) h1
        simpa [σ] using h2
      refine ⟨x / (1 + x), ?_, fun j hj ↦ ?_⟩
      · have hgt : v i 1 < v i x := by rwa [map_one]
        have hadd : v i (1 + x) = v i x := by
          rw [seminorm_add_eq_max_of_ne (hv_u i) hgt.ne, max_eq_right hgt.le]
        rw [seminorm_div_of_field, hadd, div_self (by linarith)]
      · have hlt : v j x < v j 1 := by rw [map_one]; exact hx_ne j hj
        have hadd : v j (1 + x) = 1 := by
          rw [seminorm_add_eq_max_of_ne (hv_u j) hlt.ne', max_eq_left hlt.le, map_one]
        rw [seminorm_div_of_field, hadd, div_one]
        exact hx_ne j hj
    choose e he_eq he_lt using hex
    have hli : LinearIndependent F₀ e := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      by_contra hnot
      push Not at hnot
      obtain ⟨i₁, hi₁⟩ := hnot
      obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image
        (Finset.univ : Finset (Fin (m + 1)))
        (fun i ↦ v 0 (algebraMap F₀ L (c i))) Finset.univ_nonempty
      have hmax_all : ∀ i,
          v i₀ (algebraMap F₀ L (c i)) ≤ v i₀ (algebraMap F₀ L (c i₀)) := fun i ↦ by
        rw [hv_F₀ i₀ 0 (c i), hv_F₀ i₀ 0 (c i₀)]
        exact hi₀_max i (Finset.mem_univ i)
      have hc₀_pos : 0 < v i₀ (algebraMap F₀ L (c i₀)) := by
        have h1pos : 0 < v i₀ (algebraMap F₀ L (c i₁)) :=
          (seminorm_pos_iff_of_field (v i₀)).mpr
            (by rwa [ne_eq, map_eq_zero_iff _ (algebraMap F₀ L).injective])
        exact h1pos.trans_le (hmax_all i₁)
      have hsplit : algebraMap F₀ L (c i₀) * e i₀ =
          -(∑ i ∈ Finset.univ.erase i₀, algebraMap F₀ L (c i) * e i) := by
        have hsum : algebraMap F₀ L (c i₀) * e i₀ +
            ∑ i ∈ Finset.univ.erase i₀, algebraMap F₀ L (c i) * e i = 0 := by
          have := Finset.add_sum_erase Finset.univ (fun i ↦ c i • e i) (Finset.mem_univ i₀)
          simpa [Algebra.smul_def] using this.trans hc
        exact eq_neg_of_add_eq_zero_left hsum
      have hlhs : v i₀ (algebraMap F₀ L (c i₀) * e i₀) =
          v i₀ (algebraMap F₀ L (c i₀)) := by
        rw [map_mul, he_eq i₀, mul_one]
      have hrhs : v i₀ (-(∑ i ∈ Finset.univ.erase i₀, algebraMap F₀ L (c i) * e i)) <
          v i₀ (algebraMap F₀ L (c i₀)) := by
        rw [map_neg_eq_map]
        refine seminorm_sum_lt_of_forall_lt (hv_u i₀) _ _ hc₀_pos fun i hi ↦ ?_
        have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
        rw [map_mul]
        calc v i₀ (algebraMap F₀ L (c i)) * v i₀ (e i)
            ≤ v i₀ (algebraMap F₀ L (c i₀)) * v i₀ (e i) :=
              mul_le_mul_of_nonneg_right (hmax_all i) (apply_nonneg _ _)
          _ < v i₀ (algebraMap F₀ L (c i₀)) * 1 :=
              mul_lt_mul_of_pos_left (he_lt i i₀ hne.symm) hc₀_pos
          _ = v i₀ (algebraMap F₀ L (c i₀)) := mul_one _
      rw [← hsplit, hlhs] at hrhs
      exact lt_irrefl _ hrhs
    simpa [Fintype.card_fin] using hli.fintype_card_le_finrank

/-- Any set of ultrametric multiplicative seminorms on `L / K` extending `‖·‖` that all agree
on a subfield `F₀ ⊆ L` of finite codimension is finite. -/
theorem finite_of_agree_on_subfield {K F₀ L : Type*} [NontriviallyNormedField K]
    [Field F₀] [Field L] [Algebra K L] [Algebra F₀ L] [FiniteDimensional F₀ L]
    (S : Set (MulRingSeminorm L))
    (hS_u : ∀ v ∈ S, v.IsUltrametric)
    (hS_ext : ∀ v ∈ S, ∀ c : K, v (algebraMap K L c) = ‖c‖)
    (hS_F₀ : ∀ v₁ ∈ S, ∀ v₂ ∈ S, ∀ c : F₀,
      v₁ (algebraMap F₀ L c) = v₂ (algebraMap F₀ L c)) :
    S.Finite := by
  by_contra hinf
  obtain ⟨t, htS, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (Module.finrank F₀ L + 1)
  let e : Fin (Module.finrank F₀ L + 1) ≃ t :=
    (Fintype.equivFinOfCardEq (by simpa using hcard)).symm
  have hle := card_le_finrank_of_agree_on_subfield (K := K) (F₀ := F₀) (L := L)
    (fun i ↦ (e i).1)
    (fun i ↦ hS_u (e i).1 (htS (e i).2))
    (fun i c ↦ hS_ext (e i).1 (htS (e i).2) c)
    (fun i j c ↦ hS_F₀ (e i).1 (htS (e i).2) (e j).1 (htS (e j).2) c)
    (Subtype.val_injective.comp e.injective)
  omega

private lemma eval_stalk_isUnit_of_reductionCenter {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}} [Scheme.Over X (Spec (.of K))]
    [Scheme.Over 𝒳 (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] [IsIntegral 𝒳] {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    [IsOpenImmersion j] {p : X.BerkovichAnalytification K} (hp : p.point = genericPoint X)
    {q : 𝒳.presheaf.stalk (reductionCenter h𝒳 p)} (hq : IsUnit q) :
    p.seminorm ((X.residueFieldCongr hp.symm).hom ((X.residue (genericPoint X)).hom
      (j.functionFieldMap (algebraMap (𝒳.presheaf.stalk (reductionCenter h𝒳 p))
        𝒳.functionField q)))) = 1 := by
  obtain ⟨𝒰, hξ𝒰, s, hs⟩ := 𝒳.presheaf.exists_germ_eq q
  have hmem_basic : reductionCenter h𝒳 p ∈ 𝒳.basicOpen s := by
    rw [Scheme.mem_basicOpen 𝒳 s (reductionCenter h𝒳 p) hξ𝒰, hs]
    exact hq
  have heval1 := evalNorm_pullback_eq_one_of_mem_basicOpen_reductionCenter h𝒳 p s hmem_basic
  have hp_mem : p.point ∈ j ⁻¹ᵁ 𝒰 := mem_of_reductionCenter_mem h𝒳 hξ𝒰
  rw [Scheme.evalNorm_of_mem _ hp_mem] at heval1
  have hgen_mem : genericPoint X ∈ j ⁻¹ᵁ 𝒰 := hp ▸ hp_mem
  have _ : Nonempty 𝒰 := ⟨⟨reductionCenter h𝒳 p, hξ𝒰⟩⟩
  have _ : Nonempty (j ⁻¹ᵁ 𝒰) := ⟨⟨genericPoint X, hgen_mem⟩⟩
  have hgerm : j.functionFieldMap (algebraMap (𝒳.presheaf.stalk (reductionCenter h𝒳 p))
      𝒳.functionField q) =
      X.presheaf.germ (j ⁻¹ᵁ 𝒰) (genericPoint X) hgen_mem (j.app 𝒰 s) := by
    rw [← hs, Scheme.algebraMap_germ_eq_germToFunctionField 𝒳 hξ𝒰 s]
    exact ConcreteCategory.congr_hom (j.germToFunctionField_functionFieldMap 𝒰) s
  rw [hgerm]
  have hev : (X.residueFieldCongr hp.symm).hom
      ((X.residue (genericPoint X)).hom
        (X.presheaf.germ (j ⁻¹ᵁ 𝒰) (genericPoint X) hgen_mem (j.app 𝒰 s))) =
      X.evaluation (j ⁻¹ᵁ 𝒰) p.point hp_mem (j.app 𝒰 s) := by
    have hgen : ∀ {x y : X} (h : x = y) (hx : x ∈ j ⁻¹ᵁ 𝒰) (hy : y ∈ j ⁻¹ᵁ 𝒰),
        (X.residueFieldCongr h).hom (X.evaluation (j ⁻¹ᵁ 𝒰) x hx (j.app 𝒰 s)) =
          X.evaluation (j ⁻¹ᵁ 𝒰) y hy (j.app 𝒰 s) := by
      rintro x _ rfl _ _; simp
    exact hgen hp.symm hgen_mem hp_mem
  rw [hev]
  exact heval1

/-- **Gauss finiteness**: for any integral proper flat model `𝒳` of an integral finite-type
`K`-scheme `X`, and any special-fiber point `ξ` of top transcendence degree `X.varietyDim K`,
there are only finitely many Berkovich points `p ∈ X^{\mathrm{an}}` reducing to `ξ`. -/
theorem finite_reductionCenter_preimage_of_trdeg_eq {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}} [Scheme.Over X (Spec (.of K))]
    [Scheme.Over 𝒳 (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] [IsIntegral 𝒳] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j) {ξ : 𝒳}
    (hξ : (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) ξ =
      IsLocalRing.closedPoint (NormedField.valuationSubring K))
    (htr : let _ := (specialFiberResidueFieldHom K 𝒳 hξ).toAlgebra
      Algebra.trdeg (IsLocalRing.ResidueField (NormedField.valuationSubring K))
        (𝒳.residueField ξ) = (X.varietyDim K : Cardinal)) :
    ({p : X.BerkovichAnalytification K | reductionCenter h𝒳 p = ξ}).Finite := by
  let _ : IsOpenImmersion j := isOpenImmersion_of_isProperFlatModelOver K h𝒳
  let R := NormedField.valuationSubring K
  let κ := IsLocalRing.ResidueField R
  let _ : Algebra κ (𝒳.residueField ξ) := (specialFiberResidueFieldHom K 𝒳 hξ).toAlgebra
  let d := X.varietyDim K
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis κ (𝒳.residueField ξ)
  have hcard_s : #s = (d : Cardinal) := hs.cardinalMk_eq_trdeg.trans htr
  have hfin_s : Finite s :=
    Cardinal.lt_aleph0_iff_finite.mp (hcard_s.trans_lt (Cardinal.natCast_lt_aleph0))
  let _ : Fintype s := Fintype.ofFinite s
  have hfc : Fintype.card s = d := by
    rw [← Nat.cast_inj (R := Cardinal), ← Cardinal.mk_fintype, hcard_s]
  let e_s : Fin d ≃ s := (Fintype.equivFinOfCardEq hfc).symm
  let y : Fin d → 𝒳.residueField ξ := fun i ↦ (e_s i).1
  have hy_ind : AlgebraicIndependent κ y := hs.1.comp e_s e_s.injective
  choose t_stalk ht_stalk using fun i : Fin d ↦ Ideal.Quotient.mk_surjective (y i)
  let iB : 𝒳.presheaf.stalk ξ →+* X.functionField :=
    j.functionFieldMap.hom.comp (algebraMap (𝒳.presheaf.stalk ξ) 𝒳.functionField)
  have hiB : Function.Injective iB :=
    j.functionFieldMap.hom.injective.comp
      (IsFractionRing.injective (𝒳.presheaf.stalk ξ) 𝒳.functionField)
  have hL : ∀ c : R, iB (algebraMap R (𝒳.presheaf.stalk ξ) c) =
      algebraMap K X.functionField (c : K) := fun c ↦ by
    change j.functionFieldMap (algebraMap (𝒳.presheaf.stalk ξ) 𝒳.functionField
      (algebraMap R (𝒳.presheaf.stalk ξ) c)) = _
    rw [← IsScalarTower.algebraMap_apply R (𝒳.presheaf.stalk ξ) 𝒳.functionField c]
    exact baseRingToFunctionField_model_compat h𝒳 c
  have hF : ∀ c : R, (𝒳.residue ξ).hom (algebraMap R (𝒳.presheaf.stalk ξ) c) =
      algebraMap κ (𝒳.residueField ξ) (IsLocalRing.residue R c) := fun c ↦ by
    change (𝒳.residue ξ).hom (algebraMap R (𝒳.presheaf.stalk ξ) c) =
      specialFiberResidueFieldHom K 𝒳 hξ (IsLocalRing.residue R c)
    rw [specialFiberResidueFieldHom_residue]; rfl
  let t : Fin d → X.functionField := iB ∘ t_stalk
  have ht_ind : AlgebraicIndependent K t :=
    algebraicIndependent_lift_of_valuationSubring R iB hiB
      (algebraMap R (𝒳.presheaf.stalk ξ)) hL (𝒳.residue ξ).hom hF
      (by convert hy_ind using 1; ext i; exact ht_stalk i)
  have ht_tb : IsTranscendenceBasis K t :=
    ht_ind.isTranscendenceBasis_of_lift_trdeg_le_of_finite (by
      rw [← Scheme.cast_varietyDim_eq_trdeg_functionField K (X := X)]
      simp [d])
  let F₀ : IntermediateField K X.functionField := IntermediateField.adjoin K (Set.range t)
  have halg_F₀ : Algebra.IsAlgebraic F₀ X.functionField := ht_tb.isAlgebraic_field
  have hfin_F₀ : FiniteDimensional F₀ X.functionField := by
    obtain ⟨U, hU, _, _, htower, hfrac, hU_over⟩ :=
      TauCeti.AlgebraicGeometry.exists_affineOpen_isFractionRing (k := K) (X := X)
    have hftA : Algebra.FiniteType K Γ(X, U) := by
      have hSpec : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K Γ(X, U)))) := by
        rw [← hU_over]; infer_instance
      exact RingHom.finiteType_algebraMap.mp
        ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp hSpec)
    obtain ⟨S_gen, hS_gen⟩ := hftA.out
    let genSet : Set X.functionField :=
      algebraMap Γ(X, U) X.functionField '' (S_gen : Set Γ(X, U))
    have hgen_fin : genSet.Finite := S_gen.finite_toSet.image _
    let _ : Finite genSet := hgen_fin.to_subtype
    have hadj_top : IntermediateField.adjoin F₀ genSet = ⊤ := by
      rw [eq_top_iff]
      intro z _
      obtain ⟨⟨a, s₀⟩, hsz⟩ := IsLocalization.surj (nonZeroDivisors Γ(X, U)) z
      have hs0 : (s₀ : Γ(X, U)) ≠ 0 := nonZeroDivisors.ne_zero s₀.2
      have hsub : ∀ r : Γ(X, U), algebraMap Γ(X, U) X.functionField r ∈
          IntermediateField.adjoin F₀ genSet := by
        intro r
        have hr : r ∈ Algebra.adjoin K (S_gen : Set Γ(X, U)) := by
          rw [hS_gen]; trivial
        refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hr
        · intro x hx
          exact IntermediateField.subset_adjoin F₀ genSet ⟨x, hx, rfl⟩
        · intro c
          rw [← IsScalarTower.algebraMap_apply K Γ(X, U) X.functionField c]
          exact IntermediateField.algebraMap_mem _ (algebraMap K F₀ c)
        · intro x y _ _ hx hy; rw [map_add]; exact add_mem hx hy
        · intro x y _ _ hx hy; rw [map_mul]; exact mul_mem hx hy
      have hz_eq : z = algebraMap Γ(X, U) X.functionField a *
          (algebraMap Γ(X, U) X.functionField s₀)⁻¹ := by
        have hs_ne : algebraMap Γ(X, U) X.functionField s₀ ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective Γ(X, U) X.functionField)).mpr hs0
        rw [← hsz, mul_assoc, mul_inv_cancel₀ hs_ne, mul_one]
      rw [hz_eq]
      exact mul_mem (hsub a) (inv_mem (hsub s₀))
    have hfd := IntermediateField.finiteDimensional_adjoin (K := F₀) (S := genSet)
      (fun x _ ↦ Algebra.IsIntegral.isIntegral x)
    rw [hadj_top] at hfd
    exact Module.Finite.equiv (IntermediateField.topEquiv.toLinearEquiv)
  let Pset := {p : X.BerkovichAnalytification K | reductionCenter h𝒳 p = ξ}
  have hpt_gen : ∀ p ∈ Pset, p.point = genericPoint X := fun p hp ↦
    point_eq_genericPoint_of_reductionCenter_trdeg_eq h𝒳 (by
      have hξ' : reductionCenter h𝒳 p = ξ := hp
      subst hξ'
      exact htr.ge)
  let toSemi : Pset → MulRingSeminorm X.functionField := fun p ↦
    p.1.seminorm.comp (((X.residueFieldCongr (hpt_gen p.1 p.2).symm).hom).hom.comp
      (X.residue (genericPoint X)).hom)
  have htoSemi_inj : Function.Injective toSemi := by
    intro p₁ p₂ h
    apply Subtype.ext
    have h1 := hpt_gen p₁.1 p₁.2
    have h2 := hpt_gen p₂.1 p₂.2
    refine Scheme.BerkovichAnalytification.ext (h1.trans h2.symm) fun a ↦ ?_
    let g₁ : X.functionField →+* X.residueField p₁.1.point :=
      ((X.residueFieldCongr h1.symm).hom).hom.comp (X.residue (genericPoint X)).hom
    have hg₁_surj : Function.Surjective g₁ :=
      (ConcreteCategory.bijective_of_isIso (X.residueFieldCongr h1.symm).hom).surjective.comp
        Ideal.Quotient.mk_surjective
    obtain ⟨b, rfl⟩ := hg₁_surj a
    have heq := congrArg (fun v : MulRingSeminorm X.functionField ↦ v b) h
    refine heq.trans ?_
    change p₂.1.seminorm _ = p₂.1.seminorm _
    congr 1
    have hcongr_comp : ∀ {x y z : X} (hxy : x = y) (hyz : y = z) (u : X.residueField x),
        (X.residueFieldCongr (hxy.trans hyz)).hom u =
          (X.residueFieldCongr hyz).hom ((X.residueFieldCongr hxy).hom u) := by
      rintro x _ _ rfl rfl u; simp
    have htmp := hcongr_comp h1.symm (h1.trans h2.symm) ((X.residue (genericPoint X)).hom b)
    simpa [g₁] using htmp
  have htoSemi_u : ∀ p : Pset, (toSemi p).IsUltrametric := fun p ↦
    p.1.isUltrametric.comp _
  have htoSemi_ext : ∀ (p : Pset) (c : K),
      toSemi p (algebraMap K X.functionField c) = ‖c‖ := by
    intro p c
    have h1 := hpt_gen p.1 p.2
    change p.1.seminorm ((X.residueFieldCongr h1.symm).hom
      ((X.residue (genericPoint X)).hom (algebraMap K X.functionField c))) = ‖c‖
    have hresK : (X.residue (genericPoint X)).hom (algebraMap K X.functionField c) =
        algebraMap K (X.residueField (genericPoint X)) c := by
      change (X.residue (genericPoint X)) (algebraMap K X.functionField c) = _
      rw [Scheme.algebraMap_functionField_eq_baseRingToFunctionField,
        Scheme.baseRingToFunctionField_apply,
        Scheme.algebraMap_residueField_eq_residue_comp_baseRingToStalk,
        RingHom.comp_apply, Scheme.residue_baseRingToStalk]
      rfl
    have hmap : (X.residueFieldCongr h1.symm).hom
        ((X.residue (genericPoint X)).hom (algebraMap K X.functionField c)) =
        X.residueFieldFromBase K p.1.point c := by
      rw [hresK, residueFieldFromBase_eq_algebraMap]
      have hgen : ∀ {x y : X} (h : x = y),
          (X.residueFieldCongr h).hom (algebraMap K (X.residueField x) c) =
            algebraMap K (X.residueField y) c := by
        rintro x _ rfl; simp
      exact hgen h1.symm
    rw [hmap]
    exact p.1.extends_norm c
  have hgauss_poly : ∀ (p₁ p₂ : Pset) (P : MvPolynomial (Fin d) K),
      toSemi p₁ (MvPolynomial.aeval t P) = toSemi p₂ (MvPolynomial.aeval t P) := by
    intro p₁ p₂ P
    by_cases hP0 : P = 0
    · simp [hP0]
    · have hsupp : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hP0
      obtain ⟨m₀, hm₀, hmax⟩ := exists_div_mem_valuationSubring_of_finset R hsupp
        (fun m ↦ P.coeff m) (fun m hm ↦ MvPolynomial.mem_support_iff.mp hm)
      let c₀ : K := P.coeff m₀
      have hc₀ : c₀ ≠ 0 := MvPolynomial.mem_support_iff.mp hm₀
      let coeffQ : (Fin d →₀ ℕ) → R := fun m ↦
        if hm : m ∈ P.support then ⟨P.coeff m / c₀, hmax m hm⟩ else 0
      let Q : MvPolynomial (Fin d) R := ∑ m ∈ P.support, MvPolynomial.monomial m (coeffQ m)
      have hQcoeff : ∀ m, Q.coeff m = coeffQ m := fun m ↦ by
        simp only [Q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
        by_cases hm : m ∈ P.support
        · simp only [hm, ite_true]
        · simp only [hm, ite_false, coeffQ, dite_false]
      have hQmap : MvPolynomial.map R.subtype Q = MvPolynomial.C c₀⁻¹ * P := by
        ext m
        rw [MvPolynomial.coeff_map, hQcoeff, MvPolynomial.coeff_C_mul]
        by_cases hm : m ∈ P.support
        · simp only [coeffQ, hm, dite_true, ValuationSubring.coe_subtype, div_eq_inv_mul]
        · have h0 : P.coeff m = 0 := Classical.not_not.mp (mt MvPolynomial.mem_support_iff.mpr hm)
          simp only [coeffQ, hm, dite_false, map_zero, h0, mul_zero]
      let q_stalk : 𝒳.presheaf.stalk ξ :=
        MvPolynomial.eval₂ (algebraMap R (𝒳.presheaf.stalk ξ)) t_stalk Q
      have hq_unit : IsUnit q_stalk := by
        rw [← IsLocalRing.notMem_maximalIdeal]
        intro hmem
        have hres0 : (𝒳.residue ξ).hom q_stalk = 0 :=
          (Ideal.Quotient.eq_zero_iff_mem).mpr hmem
        have hevalF : MvPolynomial.aeval y (MvPolynomial.map (IsLocalRing.residue R) Q) = 0 := by
          rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
          have hcomp : (algebraMap κ (𝒳.residueField ξ)).comp (IsLocalRing.residue R) =
              (𝒳.residue ξ).hom.comp (algebraMap R (𝒳.presheaf.stalk ξ)) := by
            ext c; exact (hF c).symm
          rw [hcomp]
          have hy_eq : y = fun i ↦ (𝒳.residue ξ).hom (t_stalk i) :=
            funext fun i ↦ (ht_stalk i).symm
          rw [hy_eq, ← MvPolynomial.hom_eval₂]
          exact hres0
        have hQres0 : MvPolynomial.map (IsLocalRing.residue R) Q = 0 :=
          (algebraicIndependent_iff.mp hy_ind) _ hevalF
        have h01 : (0 : κ) = 1 := by
          have hcm := congrArg (fun f : MvPolynomial (Fin d) κ ↦ f.coeff m₀) hQres0
          rw [MvPolynomial.coeff_map, hQcoeff] at hcm
          have hQm₀ : coeffQ m₀ = 1 := by
            apply Subtype.ext
            simp only [coeffQ, hm₀, dite_true, Subring.coe_one, c₀, div_self hc₀]
          rw [hQm₀, map_one] at hcm
          exact hcm.symm
        exact zero_ne_one h01
      have hP_eq : MvPolynomial.aeval t P = algebraMap K X.functionField c₀ * iB q_stalk := by
        have h1 : iB q_stalk = MvPolynomial.aeval t (MvPolynomial.map R.subtype Q) := by
          rw [MvPolynomial.hom_eval₂, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
          have hcomp : iB.comp (algebraMap R (𝒳.presheaf.stalk ξ)) =
              (algebraMap K X.functionField).comp R.subtype := by
            ext c; exact hL c
          rw [hcomp]
          rfl
        rw [h1, hQmap, map_mul, MvPolynomial.aeval_C, ← mul_assoc, ← map_mul,
          mul_inv_cancel₀ hc₀, map_one, one_mul]
      have hval_one : ∀ p : Pset, toSemi p (iB q_stalk) = 1 := fun p ↦ by
        have hξp : reductionCenter h𝒳 p.1 = ξ := p.2
        have hq' : IsUnit ((𝒳.presheaf.stalkCongr (Inseparable.of_eq hξp)).inv q_stalk) :=
          hq_unit.map _
        have h1 := eval_stalk_isUnit_of_reductionCenter h𝒳 (hpt_gen p.1 p.2) hq'
        refine (?_ : toSemi p (iB q_stalk) = _).trans h1
        have hstalk_eq : ∀ {a b : 𝒳} (hab : a = b) (u : 𝒳.presheaf.stalk b),
            algebraMap (𝒳.presheaf.stalk a) 𝒳.functionField
              ((𝒳.presheaf.stalkCongr (Inseparable.of_eq hab)).inv u) =
            algebraMap (𝒳.presheaf.stalk b) 𝒳.functionField u := by
          rintro a _ rfl u; simp
        change p.1.seminorm ((X.residueFieldCongr (hpt_gen p.1 p.2).symm).hom
            ((X.residue (genericPoint X)).hom
              (j.functionFieldMap (algebraMap (𝒳.presheaf.stalk ξ) 𝒳.functionField q_stalk)))) =
          p.1.seminorm ((X.residueFieldCongr (hpt_gen p.1 p.2).symm).hom
            ((X.residue (genericPoint X)).hom
              (j.functionFieldMap
                (algebraMap (𝒳.presheaf.stalk (reductionCenter h𝒳 p.1)) 𝒳.functionField
                  ((𝒳.presheaf.stalkCongr (Inseparable.of_eq hξp)).inv q_stalk)))))
        rw [hstalk_eq hξp q_stalk]
      rw [hP_eq, map_mul, map_mul, htoSemi_ext p₁ c₀, htoSemi_ext p₂ c₀,
        hval_one p₁, hval_one p₂]
  have hagree_F₀ : ∀ (p₁ p₂ : Pset) (c : F₀),
      toSemi p₁ (algebraMap F₀ X.functionField c) =
        toSemi p₂ (algebraMap F₀ X.functionField c) := by
    intro p₁ p₂ c
    let ratSub : IntermediateField K X.functionField :=
      { carrier := {z | ∃ P Q : MvPolynomial (Fin d) K,
            MvPolynomial.aeval t Q ≠ 0 ∧ z = MvPolynomial.aeval t P / MvPolynomial.aeval t Q}
        mul_mem' := by
          rintro _ _ ⟨P₁, Q₁, hQ₁, rfl⟩ ⟨P₂, Q₂, hQ₂, rfl⟩
          refine ⟨P₁ * P₂, Q₁ * Q₂, by rw [map_mul]; exact mul_ne_zero hQ₁ hQ₂, ?_⟩
          rw [map_mul, map_mul, div_mul_div_comm]
        one_mem' := ⟨1, 1, by simp, by simp⟩
        add_mem' := by
          rintro _ _ ⟨P₁, Q₁, hQ₁, rfl⟩ ⟨P₂, Q₂, hQ₂, rfl⟩
          refine ⟨P₁ * Q₂ + P₂ * Q₁, Q₁ * Q₂,
            by rw [map_mul]; exact mul_ne_zero hQ₁ hQ₂, ?_⟩
          rw [map_add, map_mul, map_mul, map_mul, div_add_div _ _ hQ₁ hQ₂]
          ring
        zero_mem' := ⟨0, 1, by simp, by simp⟩
        inv_mem' := by
          rintro _ ⟨P, Q, hQ, rfl⟩
          by_cases hP : MvPolynomial.aeval t P = 0
          · exact ⟨0, 1, by simp, by simp [hP]⟩
          · exact ⟨Q, P, hP, by rw [inv_div]⟩
        algebraMap_mem' := fun a ↦ ⟨MvPolynomial.C a, 1, by simp, by simp⟩ }
    have hF₀_le : F₀ ≤ ratSub := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      exact ⟨MvPolynomial.X i, 1, by simp, by simp⟩
    obtain ⟨P, Q, _, hcz⟩ := hF₀_le c.2
    change toSemi p₁ (c : X.functionField) = toSemi p₂ (c : X.functionField)
    rw [hcz, seminorm_div_of_field, seminorm_div_of_field, hgauss_poly p₁ p₂ P,
      hgauss_poly p₁ p₂ Q]
  have hfin_range : (Set.range toSemi).Finite :=
    finite_of_agree_on_subfield (K := K) (F₀ := F₀) (L := X.functionField) (Set.range toSemi)
      (by rintro _ ⟨p, rfl⟩; exact htoSemi_u p)
      (by rintro _ ⟨p, rfl⟩ c; exact htoSemi_ext p c)
      (by rintro _ ⟨p₁, rfl⟩ _ ⟨p₂, rfl⟩ c; exact hagree_F₀ p₁ p₂ c)
  let _ : Finite (Set.range toSemi) := hfin_range.to_subtype
  have hfin_sub : Finite Pset := Finite.of_injective_finite_range htoSemi_inj
  exact Set.finite_coe_iff.mp hfin_sub

end RankOneIndependence

/-! ### Part 3: Finiteness of Maximal Special-Fiber Points and Top-Dimensional Reduction Points -/

section SpecialFiberFiniteness

private lemma range_specMap_residue (R : Type u) [CommRing R] [IsLocalRing R] :
    Set.range (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))) =
      {IsLocalRing.closedPoint R} := by
  ext x
  simp only [Set.mem_range]
  refine ⟨?_, fun hx ↦ ⟨IsLocalRing.closedPoint (IsLocalRing.ResidueField R), ?_⟩⟩
  · rintro ⟨y, rfl⟩
    rw [Subsingleton.elim y (IsLocalRing.closedPoint (IsLocalRing.ResidueField R))]
    exact IsLocalRing.comap_closedPoint (IsLocalRing.residue R)
  · rw [hx]
    exact IsLocalRing.comap_closedPoint (IsLocalRing.residue R)

/-- Any quasi-compact `K°`-scheme locally of finite type over `Spec K°` has only finitely many
specialization-maximal points in its special fiber. -/
theorem finite_maximal_specialFiber (K : Type u) [NormedField K] [IsUltrametricDist K]
    (𝒳 : Scheme.{u}) [Scheme.Over 𝒳 (Spec (.of (NormedField.valuationSubring K)))]
    [QuasiCompact (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))]
    [LocallyOfFiniteType (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))] :
    ({ξ : 𝒳 | (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) ξ =
        IsLocalRing.closedPoint (NormedField.valuationSubring K) ∧
      Maximal (fun z : 𝒳 ↦ (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) z =
        IsLocalRing.closedPoint (NormedField.valuationSubring K)) ξ}).Finite := by
  let R := NormedField.valuationSubring K
  let κ := IsLocalRing.ResidueField R
  let p𝒳 := 𝒳 ↘ Spec (.of R)
  let iκ : Spec (.of κ) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
  have _ : IsClosedImmersion iκ :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  let 𝒳s := pullback p𝒳 iκ
  let fst : 𝒳s ⟶ 𝒳 := pullback.fst p𝒳 iκ
  let snd : 𝒳s ⟶ Spec (.of κ) := pullback.snd p𝒳 iκ
  have _ : IsLocallyNoetherian 𝒳s := LocallyOfFiniteType.isLocallyNoetherian snd
  have _ : CompactSpace 𝒳s := QuasiCompact.compactSpace_of_compactSpace snd
  have _ : IsNoetherian 𝒳s := {}
  have hfin_comp : (irreducibleComponents 𝒳s).Finite :=
    finite_irreducibleComponents_of_isNoetherian
  have hrange : Set.range fst = {z : 𝒳 | p𝒳 z = IsLocalRing.closedPoint R} := by
    rw [Scheme.Pullback.range_fst, range_specMap_residue]
    rfl
  let Zmax : Set 𝒳s := {z : 𝒳s | IsMax z}
  have hZmax_fin : Zmax.Finite := by
    refine Set.Finite.of_finite_image (f := fun z : 𝒳s ↦ closure ({z} : Set 𝒳s)) ?_ ?_
    · refine hfin_comp.subset ?_
      rintro _ ⟨z, hz, rfl⟩
      refine ⟨isIrreducible_singleton.closure, fun s hs hsub ↦ ?_⟩
      obtain ⟨w, hw⟩ := QuasiSober.sober hs.closure isClosed_closure
      have hzw : w ⤳ z := by
        have hmem : z ∈ closure s := subset_closure (hsub (subset_closure rfl))
        rw [← hw] at hmem
        exact specializes_iff_mem_closure.mpr hmem
      have hle : z ≤ w := Scheme.le_iff_specializes.mpr hzw
      have heq : w = z := (hzw.antisymm (Scheme.le_iff_specializes.mp (hz hle))).eq
      have hcls : closure s ⊆ closure {z} := by rw [← hw, heq]
      exact subset_closure.trans hcls
    · intro a _ b _ hab
      dsimp only at hab
      have h1 : b ⤳ a := specializes_iff_mem_closure.mpr (by
        rw [← hab]; exact subset_closure rfl)
      have h2 : a ⤳ b := specializes_iff_mem_closure.mpr (by
        rw [hab]; exact subset_closure rfl)
      exact (h2.antisymm h1).eq
  refine (hZmax_fin.image fst).subset ?_
  rintro ξ ⟨hξ, hmax⟩
  have hmem : ξ ∈ Set.range fst := hrange.symm ▸ hξ
  obtain ⟨z, rfl⟩ := hmem
  refine ⟨z, fun w hle ↦ ?_, rfl⟩
  have hspec : fst w ⤳ fst z := (Scheme.le_iff_specializes.mp hle).map fst.continuous
  have hfw : p𝒳 (fst w) = IsLocalRing.closedPoint R := by
    have : fst w ∈ Set.range fst := ⟨w, rfl⟩
    rw [hrange] at this
    exact this
  have hle_X : fst w ≤ fst z := hmax.2 hfw (Scheme.le_iff_specializes.mpr hspec)
  have hspec_back : fst z ⤳ fst w := Scheme.le_iff_specializes.mp hle_X
  have heq_X : fst w = fst z := (hspec.antisymm hspec_back).eq
  exact le_of_eq (fst.isClosedEmbedding.injective heq_X)

/-- Any point `ξ` in the special fiber of a proper `K°`-scheme `𝒳` is the generic point of an
integral closed subscheme `ι : V ⟶ 𝒳` proper over `Spec κ(K°)` with dimension over `κ(K°)`
equal to `trdeg_{κ(K°)} κ(ξ)`. -/
theorem exists_integral_specialFiber_component (K : Type u) [NormedField K] [IsUltrametricDist K]
    (𝒳 : Scheme.{u}) [Scheme.Over 𝒳 (Spec (.of (NormedField.valuationSubring K)))]
    [IsProper (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))] {ξ : 𝒳}
    (hξ : (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) ξ =
      IsLocalRing.closedPoint (NormedField.valuationSubring K)) :
    ∃ (V : Scheme.{u})
      (_ : Scheme.Over V (Spec (.of (IsLocalRing.ResidueField (NormedField.valuationSubring K)))))
      (_ : IsIntegral V) (ι : V ⟶ 𝒳) (_ : IsClosedImmersion ι),
      IsProper (V ↘ Spec (.of (IsLocalRing.ResidueField (NormedField.valuationSubring K)))) ∧
      ι ≫ (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) =
        (V ↘ Spec (.of (IsLocalRing.ResidueField (NormedField.valuationSubring K)))) ≫
          Spec.map (CommRingCat.ofHom
            (IsLocalRing.residue (NormedField.valuationSubring K))) ∧
      ι (genericPoint V) = ξ ∧
      (let _ := (specialFiberResidueFieldHom K 𝒳 hξ).toAlgebra
       (V.varietyDim (IsLocalRing.ResidueField (NormedField.valuationSubring K)) : Cardinal) =
         Algebra.trdeg (IsLocalRing.ResidueField (NormedField.valuationSubring K))
           (𝒳.residueField ξ)) := by
  let R := NormedField.valuationSubring K
  let κ := IsLocalRing.ResidueField R
  let iκ : Spec (.of κ) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
  let f : Spec (𝒳.residueField ξ) ⟶ 𝒳 := 𝒳.fromSpecResidueField ξ
  have _ : QuasiCompact f := quasiCompact_of_noetherianSpace_source f
  let V : Scheme.{u} := f.image
  let ι : V ⟶ 𝒳 := f.imageι
  have _ : IsClosedImmersion ι := inferInstance
  have _ : IsSchemeTheoreticallyDominant f.toImage := inferInstance
  have hIntV : IsIntegral V := isIntegral_of_isSchemeTheoreticallyDominant f.toImage
  have hgenV : ι (genericPoint V) = ξ := by
    have hdom := f.toImage.genericPoint_eq_of_isDominant
    rw [← hdom, ← Scheme.Hom.comp_apply, Scheme.Hom.toImage_imageι]
    exact Scheme.fromSpecResidueField_apply ξ _
  have hker_le : IsLocalRing.maximalIdeal R ≤
      RingHom.ker (((Scheme.ΓSpecIso (.of R)).inv ≫
        (ι ≫ (𝒳 ↘ Spec (.of R))).appTop).hom) := by
    intro c hc
    rw [RingHom.mem_ker]
    apply f.toImage.app_injective ⊤
    rw [map_zero]
    have hcomp_app : ((Scheme.ΓSpecIso (.of R)).inv ≫ (ι ≫ (𝒳 ↘ Spec (.of R))).appTop ≫
        f.toImage.appTop) c =
        ((Scheme.ΓSpecIso (.of R)).inv ≫ (f ≫ (𝒳 ↘ Spec (.of R))).appTop) c := by
      rw [← Scheme.Hom.comp_appTop (f.toImage) (ι ≫ (𝒳 ↘ Spec (.of R))),
        ← Category.assoc, Scheme.Hom.toImage_imageι]
    change ((Scheme.ΓSpecIso (.of R)).inv ≫ (ι ≫ (𝒳 ↘ Spec (.of R))).appTop ≫
      f.toImage.appTop) c = 0
    rw [hcomp_app, Scheme.fromSpecResidueField_comp_over R 𝒳 ξ]
    have hnat := ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap R (𝒳.residueField ξ)))) c
    change ((Scheme.ΓSpecIso (.of R)).inv ≫
      (Spec.map (CommRingCat.ofHom (algebraMap R (𝒳.residueField ξ)))).appTop) c = 0
    rw [← hnat, CommRingCat.comp_apply, CommRingCat.ofHom_apply]
    have hres0 : algebraMap R (𝒳.residueField ξ) c = 0 := by
      rw [← specialFiberResidueFieldHom_residue K 𝒳 hξ c]
      have hrc : IsLocalRing.residue R c = 0 :=
        (Ideal.Quotient.eq_zero_iff_mem (I := IsLocalRing.maximalIdeal R)).mpr hc
      rw [hrc, map_zero]
    rw [hres0, map_zero]
  let φV : κ →+* Γ(V, ⊤) := Ideal.Quotient.lift (IsLocalRing.maximalIdeal R)
    ((Scheme.ΓSpecIso (.of R)).inv ≫ (ι ≫ (𝒳 ↘ Spec (.of R))).appTop).hom hker_le
  let pV : V ⟶ Spec (.of κ) := V.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φV)
  have hfac : ι ≫ (𝒳 ↘ Spec (.of R)) = pV ≫ iκ := by
    have hring : CommRingCat.ofHom (IsLocalRing.residue R) ≫ CommRingCat.ofHom φV =
        (Scheme.ΓSpecIso (.of R)).inv ≫ (ι ≫ (𝒳 ↘ Spec (.of R))).appTop := by
      ext c
      exact Ideal.Quotient.lift_mk (IsLocalRing.maximalIdeal R) _ hker_le
    have hSpec : Spec.map (CommRingCat.ofHom φV) ≫ iκ =
        Spec.map ((Scheme.ΓSpecIso (.of R)).inv ≫ (ι ≫ (𝒳 ↘ Spec (.of R))).appTop) := by
      dsimp only [iκ]
      rw [← Spec.map_comp, hring]
    calc ι ≫ (𝒳 ↘ Spec (.of R))
        = (ι ≫ (𝒳 ↘ Spec (.of R))) ≫ 𝟙 (Spec (.of R)) := (Category.comp_id _).symm
      _ = (ι ≫ (𝒳 ↘ Spec (.of R))) ≫
            Spec.map (Scheme.ΓSpecIso (.of R)).hom ≫
            Spec.map (Scheme.ΓSpecIso (.of R)).inv := by
          rw [← Spec.map_comp, Iso.inv_hom_id, Spec.map_id]
      _ = V.toSpecΓ ≫ Spec.map ((ι ≫ (𝒳 ↘ Spec (.of R))).appTop) ≫
            Spec.map (Scheme.ΓSpecIso (.of R)).inv := by
          rw [← Category.assoc, SpecMap_ΓSpecIso_hom, Scheme.toSpecΓ_naturality,
            Category.assoc]
      _ = V.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso (.of R)).inv ≫
            (ι ≫ (𝒳 ↘ Spec (.of R))).appTop) := by
          rw [← Spec.map_comp]
      _ = pV ≫ iκ := by
          rw [← hSpec, ← Category.assoc]; rfl
  let _ : Scheme.Over V (Spec (.of κ)) := ⟨pV⟩
  have _ : IsClosedImmersion iκ :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have hpropV : IsProper (V ↘ Spec (.of κ)) := by
    have : IsProper (pV ≫ iκ) := by rw [← hfac]; infer_instance
    exact IsProper.of_comp pV iκ
  have hdim_eq :
      let _ := (specialFiberResidueFieldHom K 𝒳 hξ).toAlgebra
      (V.varietyDim κ : Cardinal) = Algebra.trdeg κ (𝒳.residueField ξ) := by
    let _ : Algebra κ (𝒳.residueField ξ) := (specialFiberResidueFieldHom K 𝒳 hξ).toAlgebra
    rw [Scheme.cast_varietyDim_eq_trdeg_functionField κ]
    have _ : IsIso (ι.residueFieldMap (genericPoint V)) := inferInstance
    have _ : IsIso (V.residue (genericPoint V)) :=
      (ConcreteCategory.isIso_iff_bijective _).2
        ⟨(V.residue (genericPoint V)).hom.injective, Ideal.Quotient.mk_surjective⟩
    let eRes : V.functionField ≅ V.residueField (genericPoint V) :=
      asIso (V.residue (genericPoint V))
    let eIso : 𝒳.residueField ξ ≅ V.functionField :=
      𝒳.residueFieldCongr hgenV.symm ≪≫
        asIso (ι.residueFieldMap (genericPoint V)) ≪≫ eRes.symm
    let eAlg : 𝒳.residueField ξ ≃ₐ[κ] V.functionField :=
      AlgEquiv.ofRingEquiv (f := eIso.commRingCatIsoToRingEquiv) fun a ↦ by
        obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective a
        apply (ConcreteCategory.bijective_of_isIso eRes.hom).injective
        change (eIso.hom ≫ eRes.hom) (specialFiberResidueFieldHom K 𝒳 hξ
            (IsLocalRing.residue R c)) =
          eRes.hom (algebraMap κ V.functionField (IsLocalRing.residue R c))
        rw [specialFiberResidueFieldHom_residue]
        have hstep1 : (eIso.hom ≫ eRes.hom) (algebraMap R (𝒳.residueField ξ) c) =
            ι.residueFieldMap (genericPoint V)
              ((𝒳.residueFieldCongr hgenV.symm).hom
                (algebraMap R (𝒳.residueField ξ) c)) := by
          simp [eIso]
        rw [hstep1]
        have hstep2 : eRes.hom (algebraMap κ V.functionField (IsLocalRing.residue R c)) =
            algebraMap κ (V.residueField (genericPoint V)) (IsLocalRing.residue R c) := by
          change (V.residue (genericPoint V))
            (algebraMap κ V.functionField (IsLocalRing.residue R c)) = _
          rw [Scheme.algebraMap_functionField_eq_baseRingToFunctionField,
            Scheme.baseRingToFunctionField_apply,
            Scheme.algebraMap_residueField_eq_residue_comp_baseRingToStalk,
            RingHom.comp_apply, Scheme.residue_baseRingToStalk]
          rfl
        rw [hstep2]
        have hcongr_R : (𝒳.residueFieldCongr hgenV.symm).hom
            (algebraMap R (𝒳.residueField ξ) c) =
            algebraMap R (𝒳.residueField (ι (genericPoint V))) c := by
          have hgen : ∀ {x y : 𝒳} (h : x = y),
              (𝒳.residueFieldCongr h).hom (algebraMap R (𝒳.residueField x) c) =
                algebraMap R (𝒳.residueField y) c := by
            rintro x _ rfl; simp
          exact hgen hgenV.symm
        rw [hcongr_R]
        have hnat_ι : ι.residueFieldMap (genericPoint V)
            (algebraMap R (𝒳.residueField (ι (genericPoint V))) c) =
            V.Γevaluation (genericPoint V) ((ι ≫ (𝒳 ↘ Spec (.of R))).appTop
              ((Scheme.ΓSpecIso (.of R)).inv c)) := by
          rw [Scheme.algebraMap_residueField_eq_residue_comp_baseRingToStalk, RingHom.comp_apply,
            Scheme.residue_baseRingToStalk, Scheme.Modules.baseRingToGlobalSections_apply,
            ← ConcreteCategory.comp_apply, Scheme.Γevaluation_naturality,
            Scheme.Hom.comp_appTop]
          rfl
        rw [hnat_ι, Scheme.algebraMap_residueField_eq_residue_comp_baseRingToStalk,
          RingHom.comp_apply, Scheme.residue_baseRingToStalk,
          Scheme.Modules.baseRingToGlobalSections_apply]
        change V.Γevaluation (genericPoint V)
            (((Scheme.ΓSpecIso (.of R)).inv ≫ (ι ≫ (𝒳 ↘ Spec (.of R))).appTop) c) =
          V.Γevaluation (genericPoint V)
            (((Scheme.ΓSpecIso (.of κ)).inv ≫ pV.appTop) (IsLocalRing.residue R c))
        congr 1
        have hpV_app : (Scheme.ΓSpecIso (.of κ)).inv ≫ pV.appTop = CommRingCat.ofHom φV := by
          have hnatφ : (Scheme.ΓSpecIso (.of κ)).inv ≫
              (Spec.map (CommRingCat.ofHom φV)).appTop =
              CommRingCat.ofHom φV ≫ (Scheme.ΓSpecIso Γ(V, ⊤)).inv :=
            (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φV)).symm
          have htoΓ :
              (Scheme.ΓSpecIso Γ(V, ⊤)).inv ≫ V.toSpecΓ.appTop = 𝟙 Γ(V, ⊤) := by
            rw [Scheme.toSpecΓ_appTop V, Iso.inv_hom_id]
          have hstep : (Scheme.ΓSpecIso (.of κ)).inv ≫ pV.appTop =
              ((Scheme.ΓSpecIso (.of κ)).inv ≫
                (Spec.map (CommRingCat.ofHom φV)).appTop) ≫ V.toSpecΓ.appTop := by
            dsimp only [pV]
            rw [Scheme.Hom.comp_appTop, ← Category.assoc]
            rfl
          rw [hstep, hnatφ, Category.assoc, htoΓ]
          exact Category.comp_id (CommRingCat.ofHom φV)
        rw [hpV_app]
        exact (Ideal.Quotient.lift_mk (IsLocalRing.maximalIdeal R) _ hker_le).symm
    exact eAlg.trdeg_eq.symm
  exact ⟨V, ⟨pV⟩, hIntV, ι, inferInstance, hpropV, hfac, hgenV, hdim_eq⟩

/-- For an integral proper flat model `𝒳` of `X`, the set of Berkovich points reducing to
top-dimensional maximal special-fiber points is finite, and every point in it lies over the generic
point of `X`. -/
theorem finite_topDim_reduction_points {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}} [Scheme.Over X (Spec (.of K))]
    [Scheme.Over 𝒳 (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] [IsIntegral 𝒳] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j) :
    let S := {p : X.BerkovichAnalytification K |
      Maximal (fun z : 𝒳 ↦ (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) z =
        IsLocalRing.closedPoint (NormedField.valuationSubring K)) (reductionCenter h𝒳 p) ∧
      (let _ := (specialFiberResidueFieldHom K 𝒳
        (reductionCenter_over_eq_closedPoint h𝒳 p)).toAlgebra
       Algebra.trdeg (IsLocalRing.ResidueField (NormedField.valuationSubring K))
         (𝒳.residueField (reductionCenter h𝒳 p)) = (X.varietyDim K : Cardinal))}
    S.Finite ∧ ∀ p ∈ S, p.point = genericPoint X := by
  let _ : IsProper (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) := h𝒳.isProper_model
  let M := {ξ : 𝒳 | (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) ξ =
      IsLocalRing.closedPoint (NormedField.valuationSubring K) ∧
    Maximal (fun z : 𝒳 ↦ (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) z =
      IsLocalRing.closedPoint (NormedField.valuationSubring K)) ξ}
  have hM_fin : M.Finite := finite_maximal_specialFiber K 𝒳
  let Mtop := {ξ : 𝒳 | ∃ hξ : ξ ∈ M,
    let _ := (specialFiberResidueFieldHom K 𝒳 hξ.1).toAlgebra
    Algebra.trdeg (IsLocalRing.ResidueField (NormedField.valuationSubring K))
      (𝒳.residueField ξ) = (X.varietyDim K : Cardinal)}
  have hMtop_fin : Mtop.Finite := hM_fin.subset fun _ h ↦ h.1
  refine ⟨?_, fun p hp ↦ point_eq_genericPoint_of_reductionCenter_trdeg_eq h𝒳 hp.2.ge⟩
  have hsub : {p : X.BerkovichAnalytification K |
      Maximal (fun z : 𝒳 ↦ (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) z =
        IsLocalRing.closedPoint (NormedField.valuationSubring K)) (reductionCenter h𝒳 p) ∧
      (let _ := (specialFiberResidueFieldHom K 𝒳
        (reductionCenter_over_eq_closedPoint h𝒳 p)).toAlgebra
       Algebra.trdeg (IsLocalRing.ResidueField (NormedField.valuationSubring K))
         (𝒳.residueField (reductionCenter h𝒳 p)) = (X.varietyDim K : Cardinal))} ⊆
      ⋃ ξ ∈ Mtop, {p : X.BerkovichAnalytification K | reductionCenter h𝒳 p = ξ} := by
    intro p hp
    refine Set.mem_biUnion ?_ rfl
    exact ⟨⟨reductionCenter_over_eq_closedPoint h𝒳 p, hp.1⟩, hp.2⟩
  refine (hMtop_fin.biUnion fun ξ hξ ↦ ?_).subset hsub
  exact finite_reductionCenter_preimage_of_trdeg_eq h𝒳 hξ.1.1 hξ.2

end SpecialFiberFiniteness

end AlgebraicGeometry
