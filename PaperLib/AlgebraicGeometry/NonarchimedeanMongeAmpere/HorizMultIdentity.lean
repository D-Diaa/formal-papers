module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.HorizMultBridge

import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.LocalRing.Length
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.TensorProduct.Maps
import PaperLib.RingTheory.Henselian.CompleteValuation

/-!
# Horizontal Multiplicity Identity Helpers for Projective Curve Models

Provides supporting lemmas for the horizontal multiplicity identity on projective curve models:
1. `ker_henselianPolyOriginToValuationSubring`: exact kernel `(X)` for evaluation `A_H →+* K°`.
2. Idempotent splitting (`isUnit_or_zero_of_isIdempotentElem_of_isLocalRing`,
   `finrank_range_mulLeft_sum_idempotent`, `sum_idempotent_eq_of_cross_zero`).
3. `finrank_bt_eq_field`: comparison of `Bt`-rank and `K`-dimension via base change from `A_H`.
4. `finrank_eq_length_mul_finrank_residueField`: relation between `F`-dimension, local length,
   and residue-field degree for a finite `F`-algebra quotient of a local ring.
5. Chart-1 Gauss-point lemmas (`polynomialChartι_one_gaussPoint`,
   `specMap_modelChart1PolyHom_comp_polynomialChartι`,
   `mem_topSpecialFiberPoints_of_eq_gaussPoint`).
-/

public section

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.projectiveLine
open AlgebraicGeometry.CurveDegree AlgebraicGeometry.CurveHorizontalMult
open AlgebraicGeometry.CurveHorizontalMultBridge AlgebraicGeometry.CurveHorizontalMultScheme
open AlgebraicGeometry.CurveWeilCurve AlgebraicGeometry.FiberMultiplicity
open AlgebraicGeometry.GraphCompactification
open PaperLib.RingTheory
open scoped BigOperators TensorProduct

namespace AlgebraicGeometry.CurveHorizontalMultIdentity

section KernelEvaluation

lemma ker_henselianPolyOriginToValuationSubring {K : Type u} [NontriviallyNormedField K]
    [CompleteSpace K] [IsUltrametricDist K] :
    RingHom.ker (henselianPolyOriginToValuationSubring K) =
      henselianPolyOriginIdealX (NormedField.valuationSubring K) := by
  let R := NormedField.valuationSubring K
  let A := LocalPolyOrigin R
  let A_H := HenselianPolyOrigin R
  let Jt := localPolyOriginIdealX R
  let JtH := henselianPolyOriginIdealX R
  let φ : A_H →+* R := henselianPolyOriginToValuationSubring K
  have hle : JtH ≤ RingHom.ker φ := by
    change Ideal.span {polyToHenselianPolyOrigin K Polynomial.X} ≤ RingHom.ker φ
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact RingHom.mem_ker.mpr (by
      change henselianPolyOriginToValuationSubring K (polyToHenselianPolyOrigin K Polynomial.X) = 0
      rw [henselianPolyOriginToValuationSubring_poly]
      simp)
  have hunit : ∀ s : (originMaximalIdeal R).primeCompl,
      IsUnit (Polynomial.evalRingHom (0 : R) s.1) := fun s ↦ by
    rw [show Polynomial.evalRingHom (0 : R) s.1 = s.1.coeff 0 from
      (Polynomial.coeff_zero_eq_eval_zero s.1).symm]
    exact (notMem_originMaximalIdeal_iff_isUnit s.1).mp s.2
  let fA : A →+* R := IsLocalization.lift hunit
  have hfA_comp : φ.comp (algebraMap A A_H) = fA := by
    apply IsLocalization.ringHom_ext (originMaximalIdeal R).primeCompl
    apply Polynomial.ringHom_ext
    · intro r
      change φ (polyToHenselianPolyOrigin K (Polynomial.C r)) =
        fA (algebraMap (Polynomial R) A (Polynomial.C r))
      rw [henselianPolyOriginToValuationSubring_poly, IsLocalization.lift_eq]
      simp
    · change φ (polyToHenselianPolyOrigin K Polynomial.X) =
        fA (algebraMap (Polynomial R) A Polynomial.X)
      rw [henselianPolyOriginToValuationSubring_poly, IsLocalization.lift_eq]
      simp
  have _ : HenselianLocalRing R :=
    PaperLib.NormedField.henselianLocalRing_of_mem_iff_norm_le_one R fun _ ↦
      NormedField.mem_valuationSubring_iff
  let eMod := henselianPolyOriginModXEquiv R
  have _ : IsLocalRing (A_H ⧸ JtH) :=
    RingEquiv.isLocalRing eMod.symm
  let φbar : (A_H ⧸ JtH) →+* R := Ideal.Quotient.lift JtH φ hle
  let fromR : R →+* (A_H ⧸ JtH) :=
    (Ideal.Quotient.mk JtH).comp ((polyToHenselianPolyOrigin K).comp Polynomial.C)
  let g₁ : A_H →+* (A_H ⧸ JtH) := (fromR.comp φbar).comp (Ideal.Quotient.mk JtH)
  let g₂ : A_H →+* (A_H ⧸ JtH) := Ideal.Quotient.mk JtH
  have hg_agree : g₁.comp (algebraMap A A_H) = g₂.comp (algebraMap A A_H) := by
    apply IsLocalization.ringHom_ext (originMaximalIdeal R).primeCompl
    apply Polynomial.ringHom_ext
    · intro r
      have h1 : g₁ (algebraMap A A_H (algebraMap (Polynomial R) A (Polynomial.C r))) =
          fromR r := by
        change fromR (φ (polyToHenselianPolyOrigin K (Polynomial.C r))) = _
        rw [henselianPolyOriginToValuationSubring_poly]
        simp
      have h2 : g₂ (algebraMap A A_H (algebraMap (Polynomial R) A (Polynomial.C r))) =
          fromR r := rfl
      exact h1.trans h2.symm
    · have h1 : g₁ (algebraMap A A_H (algebraMap (Polynomial R) A Polynomial.X)) = 0 := by
        change fromR (φ (polyToHenselianPolyOrigin K Polynomial.X)) = 0
        rw [henselianPolyOriginToValuationSubring_poly]
        simp
      have h2 : g₂ (algebraMap A A_H (algebraMap (Polynomial R) A Polynomial.X)) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
      exact h1.trans h2.symm
  have hI_jac : (IsLocalRing.maximalIdeal A).map (g₁.comp (algebraMap A A_H)) ≤
      Ideal.jacobson ⊥ := by
    rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top, Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, hg_agree, RingHom.comp_apply]
    change Ideal.Quotient.mk JtH (algebraMap A A_H a) ∈ IsLocalRing.maximalIdeal (A_H ⧸ JtH)
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    obtain ⟨⟨p, s⟩, rfl⟩ := IsLocalization.mk'_surjective (originMaximalIdeal R).primeCompl a
    have hp : p ∈ originMaximalIdeal R := by
      rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff A (originMaximalIdeal R) p]
      have hmul := Ideal.mul_mem_right (algebraMap (Polynomial R) A s.1) _ ha
      change IsLocalization.mk' A p s * algebraMap (Polynomial R) A s.1 ∈
        IsLocalRing.maximalIdeal A at hmul
      rwa [IsLocalization.mk'_spec A p s] at hmul
    have hp0 : p.coeff 0 ∈ IsLocalRing.maximalIdeal R := (mem_originMaximalIdeal_iff p).mp hp
    have hu_R : IsUnit (φ (algebraMap A A_H (IsLocalization.mk' A p s))) := by
      have hsub : Ideal.Quotient.mk JtH (algebraMap A A_H (IsLocalization.mk' A p s)) =
          fromR (fA (IsLocalization.mk' A p s)) := by
        change g₂ (algebraMap A A_H (IsLocalization.mk' A p s)) = _
        have h12 : g₂ (algebraMap A A_H (IsLocalization.mk' A p s)) =
            g₁ (algebraMap A A_H (IsLocalization.mk' A p s)) :=
          congrArg (fun f : A →+* A_H ⧸ JtH ↦ f (IsLocalization.mk' A p s)) hg_agree.symm
        rw [h12]
        change fromR (φ (algebraMap A A_H (IsLocalization.mk' A p s))) = _
        rw [← RingHom.comp_apply φ (algebraMap A A_H), hfA_comp]
      rw [hsub] at hu
      have h0 : φbar (fromR (fA (IsLocalization.mk' A p s))) = fA (IsLocalization.mk' A p s) := by
        change φ (polyToHenselianPolyOrigin K (Polynomial.C _)) = _
        rw [henselianPolyOriginToValuationSubring_poly]
        simp
      have hmap := hu.map φbar
      rw [h0, ← hfA_comp, RingHom.comp_apply] at hmap
      exact hmap
    have hfa_unit : IsUnit (fA (IsLocalization.mk' A p s)) := by
      rwa [← hfA_comp]
    have hp_unit : IsUnit (p.coeff 0) := by
      have hmul : fA (IsLocalization.mk' A p s) * s.1.coeff 0 = p.coeff 0 := by
        have hsp := congrArg fA (IsLocalization.mk'_spec A p s)
        rw [map_mul, IsLocalization.lift_eq, IsLocalization.lift_eq] at hsp
        simpa only [Polynomial.coe_evalRingHom, ← Polynomial.coeff_zero_eq_eval_zero] using hsp
      rw [← hmul]
      exact hfa_unit.mul ((notMem_originMaximalIdeal_iff_isUnit s.1).mp s.2)
    exact ((IsLocalRing.mem_maximalIdeal _).mp hp0) hp_unit
  have hg_eq : g₁ = g₂ := TauCeti.Henselization.ringHom_ext_of_map_le_jacobson hg_agree hI_jac
  refine le_antisymm (fun x hx ↦ ?_) hle
  rw [RingHom.mem_ker] at hx
  have hx1 : g₁ x = 0 := by
    change fromR (φbar (Ideal.Quotient.mk JtH x)) = 0
    change fromR (φ x) = 0
    rw [hx, map_zero]
  rw [hg_eq] at hx1
  exact Ideal.Quotient.eq_zero_iff_mem.mp hx1

end KernelEvaluation

section IdempotentSplitting

lemma isUnit_or_zero_of_isIdempotentElem_of_isLocalRing {R : Type*} [CommRing R]
    [IsLocalRing R] {e : R} (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  have hmul : e * (1 - e) = 0 := by
    calc e * (1 - e) = e - e * e := by ring
      _ = 0 := by rw [he.eq, sub_self]
  by_cases he_mem : e ∈ IsLocalRing.maximalIdeal R
  · have h1e_unit : IsUnit (1 - e) := by
      by_contra hnu
      have h1e_mem : 1 - e ∈ IsLocalRing.maximalIdeal R :=
        (IsLocalRing.mem_maximalIdeal _).mpr hnu
      have h1_mem : (1 : R) ∈ IsLocalRing.maximalIdeal R := by
        simpa using Ideal.add_mem _ he_mem h1e_mem
      exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).mpr h1_mem)
    exact .inl (h1e_unit.mul_left_eq_zero.mp hmul)
  · have he_unit : IsUnit e := by
      by_contra hnu
      exact he_mem ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
    exact .inr (sub_eq_zero.mp ((IsUnit.mul_right_eq_zero he_unit).mp hmul)).symm

private def rangeMulLeftEquivPi {F R ι : Type*} [Field F] [CommRing R] [Algebra F R]
    (S : Finset ι) (e : ι → R)
    (he_idem : ∀ i, e i * e i = e i)
    (he_orth : ∀ i j, i ≠ j → e i * e j = 0) :
    LinearMap.range (LinearMap.mulLeft F (∑ i ∈ S, e i)) ≃ₗ[F]
      ∀ i : S, LinearMap.range (LinearMap.mulLeft F (e i.1)) :=
  { toFun := fun x i ↦ ⟨e i.1 * x.1, x.1, rfl⟩
    invFun := fun f ↦
      ⟨∑ i : S, (f i).1, ∑ i : S, (f i).1, by
        change (∑ j ∈ S, e j) * ∑ i : S, (f i).1 = ∑ i : S, (f i).1
        calc (∑ j ∈ S, e j) * ∑ i : S, (f i).1
            = ∑ j ∈ S.attach, (e j.1 * ∑ i ∈ S.attach, (f i).1) := by
              rw [Finset.sum_mul, Finset.univ_eq_attach,
                ← Finset.sum_attach S (fun j ↦ e j * ∑ i ∈ S.attach, (f i).1)]
          _ = ∑ i ∈ S.attach, (e i.1 * (f i).1) := by
              have hdist : ∑ j ∈ S.attach, (e j.1 * ∑ i ∈ S.attach, (f i).1) =
                  ∑ j ∈ S.attach, ∑ i ∈ S.attach, e j.1 * (f i).1 :=
                Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _
              rw [hdist, Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              obtain ⟨y, hy⟩ := (f i).2
              change e i.1 * y = (f i).1 at hy
              rw [← Finset.univ_eq_attach, Finset.sum_eq_single i (fun j _ hj ↦ by
                rw [← hy, ← mul_assoc, he_orth j.1 i.1 (fun h ↦ hj (Subtype.ext h)), zero_mul])
                (fun hi ↦ False.elim (hi (Finset.mem_univ _)))]
          _ = ∑ i : S, (f i).1 := by
              simp only [Finset.univ_eq_attach]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              obtain ⟨y, hy⟩ := (f i).2
              change e i.1 * y = (f i).1 at hy
              rw [← hy, ← mul_assoc, he_idem i.1]⟩
    map_add' := fun x y ↦ by ext i; exact mul_add (e i.1) x.1 y.1
    map_smul' := fun c x ↦ by
      ext i
      change e i.1 * (c • x.1) = c • (e i.1 * x.1)
      rw [Algebra.smul_def, Algebra.smul_def, mul_left_comm]
    left_inv := fun x ↦ by
      ext
      obtain ⟨y, hy⟩ := x.2
      change (∑ j ∈ S, e j) * y = x.1 at hy
      change ∑ i : S, e i.1 * x.1 = x.1
      rw [← hy, Finset.univ_eq_attach, ← Finset.sum_mul, Finset.sum_attach S (fun i ↦ e i)]
      have hsq : (∑ j ∈ S, e j) * (∑ k ∈ S, e k) = ∑ k ∈ S, e k := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mul_sum, Finset.sum_eq_single j (fun k _ hk ↦ he_orth j k hk.symm)
          (fun h ↦ False.elim (h hj)), he_idem j]
      rw [← mul_assoc, hsq]
    right_inv := fun f ↦ by
      ext i
      obtain ⟨y, hy⟩ := (f i).2
      change e i.1 * y = (f i).1 at hy
      change e i.1 * ∑ j : S, (f j).1 = (f i).1
      rw [Finset.mul_sum, Finset.sum_eq_single i (fun j _ hj ↦ by
        obtain ⟨z, hz⟩ := (f j).2
        change e j.1 * z = (f j).1 at hz
        rw [← hz, ← mul_assoc, he_orth i.1 j.1 (fun h ↦ hj (Subtype.ext h.symm)), zero_mul])
        (fun hi ↦ False.elim (hi (Finset.mem_univ _)))]
      rw [← hy, ← mul_assoc, he_idem i.1] }

lemma finrank_range_mulLeft_sum_idempotent {F R ι : Type*} [Field F] [CommRing R] [Algebra F R]
    [Module.Finite F R] (S : Finset ι) (e : ι → R)
    (he_idem : ∀ i, e i * e i = e i) (he_orth : ∀ i j, i ≠ j → e i * e j = 0) :
    Module.finrank F (LinearMap.range (LinearMap.mulLeft F (∑ i ∈ S, e i))) =
      ∑ i ∈ S, Module.finrank F (LinearMap.range (LinearMap.mulLeft F (e i))) := by
  classical
  have _ : ∀ i : S, Module.Finite F (LinearMap.range (LinearMap.mulLeft F (e i.1))) := fun i ↦
    Module.Finite.of_surjective (LinearMap.mulLeft F (e i.1)).rangeRestrict
      (fun ⟨_, y, rfl⟩ ↦ ⟨y, rfl⟩)
  rw [(rangeMulLeftEquivPi S e he_idem he_orth).finrank_eq, Module.finrank_pi_fintype]
  rw [Finset.univ_eq_attach, Finset.sum_attach S (fun i ↦
    Module.finrank F (LinearMap.range (LinearMap.mulLeft F (e i))))]

lemma sum_idempotent_eq_of_cross_zero {R ι κ : Type*} [CommRing R]
    [Fintype ι] [Fintype κ]
    (e : ι → R) (f : κ → R) (he_sum : ∑ i, e i = 1) (hf_sum : ∑ j, f j = 1)
    (S : Finset ι) (T : Finset κ)
    (h1 : ∀ i ∈ S, ∀ j ∉ T, e i * f j = 0)
    (h2 : ∀ i ∉ S, ∀ j ∈ T, e i * f j = 0) :
    ∑ i ∈ S, e i = ∑ j ∈ T, f j := by
  have hLHS : ∑ i ∈ S, e i = ∑ i ∈ S, ∑ j ∈ T, e i * f j := by
    calc ∑ i ∈ S, e i = ∑ i ∈ S, e i * ∑ j, f j := by simp [hf_sum]
      _ = ∑ i ∈ S, ∑ j, e i * f j := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum Finset.univ (fun j ↦ f j) (e i)
      _ = ∑ i ∈ S, ∑ j ∈ T, e i * f j := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [← Finset.sum_subset (Finset.subset_univ T) fun j _ hj ↦ h1 i hi j hj]
  have hRHS : ∑ j ∈ T, f j = ∑ i ∈ S, ∑ j ∈ T, e i * f j := by
    calc ∑ j ∈ T, f j = ∑ j ∈ T, (∑ i, e i) * f j := by simp [he_sum]
      _ = ∑ j ∈ T, ∑ i, e i * f j := by
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_mul Finset.univ (fun i ↦ e i) (f j)
      _ = ∑ j ∈ T, ∑ i ∈ S, e i * f j := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [← Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ h2 i hi j hj]
      _ = ∑ i ∈ S, ∑ j ∈ T, e i * f j := Finset.sum_comm
  exact hLHS.trans hRHS.symm

end IdempotentSplitting

section BtSide

lemma finrank_bt_eq_field {K : Type u} [NontriviallyNormedField K]
    [CompleteSpace K] [IsUltrametricDist K]
    (M : Type u) [AddCommGroup M]
    [Module (HenselianPolyOrigin (NormedField.valuationSubring K)) M]
    (hfree : Module.Free
      (Localization.AtPrime (henselianPolyOriginIdealX (NormedField.valuationSubring K)))
      (Localization.AtPrime (henselianPolyOriginIdealX (NormedField.valuationSubring K))
        ⊗[HenselianPolyOrigin (NormedField.valuationSubring K)] M))
    (hfin : Module.Finite
      (Localization.AtPrime (henselianPolyOriginIdealX (NormedField.valuationSubring K)))
      (Localization.AtPrime (henselianPolyOriginIdealX (NormedField.valuationSubring K))
        ⊗[HenselianPolyOrigin (NormedField.valuationSubring K)] M)) :
    let Bt := Localization.AtPrime (henselianPolyOriginIdealX (NormedField.valuationSubring K))
    let toK : HenselianPolyOrigin (NormedField.valuationSubring K) →+* K :=
      (NormedField.valuationSubring K).subtype.comp (henselianPolyOriginToValuationSubring K)
    let _ : Algebra (HenselianPolyOrigin (NormedField.valuationSubring K)) K := toK.toAlgebra
    Module.finrank Bt (Bt ⊗[HenselianPolyOrigin (NormedField.valuationSubring K)] M) =
      Module.finrank K (K ⊗[HenselianPolyOrigin (NormedField.valuationSubring K)] M) := by
  let A_H := HenselianPolyOrigin (NormedField.valuationSubring K)
  let Bt := Localization.AtPrime (henselianPolyOriginIdealX (NormedField.valuationSubring K))
  let toK : A_H →+* K :=
    (NormedField.valuationSubring K).subtype.comp (henselianPolyOriginToValuationSubring K)
  let _ : Algebra A_H K := toK.toAlgebra
  have hunit : ∀ s : (henselianPolyOriginIdealX (NormedField.valuationSubring K)).primeCompl,
      IsUnit (toK s.1) := fun s ↦ by
    apply IsUnit.mk0
    intro h0
    have hval0 : henselianPolyOriginToValuationSubring K s.1 = 0 := Subtype.ext h0
    have hker : s.1 ∈ RingHom.ker (henselianPolyOriginToValuationSubring K) := hval0
    rw [ker_henselianPolyOriginToValuationSubring] at hker
    exact s.2 hker
  let btToK : Bt →+* K := IsLocalization.lift hunit
  let _ : Algebra Bt K := btToK.toAlgebra
  have _ : IsScalarTower A_H Bt K := IsScalarTower.of_algebraMap_eq fun a ↦
    (IsLocalization.lift_eq hunit a).symm
  have _ : Module.Free Bt (Bt ⊗[A_H] M) := hfree
  have _ : Module.Finite Bt (Bt ⊗[A_H] M) := hfin
  let e : (K ⊗[Bt] (Bt ⊗[A_H] M)) ≃ₗ[K] (K ⊗[A_H] M) :=
    TensorProduct.AlgebraTensorModule.cancelBaseChange A_H Bt K K M
  dsimp only
  rw [← e.finrank_eq]
  exact (CurveHorizontalMult.free_and_finrank_baseChange (B := Bt) (E := K)
    (M := Bt ⊗[A_H] M)).2.symm

end BtSide

section LocalLengthFinrank

lemma finrank_eq_length_mul_finrank_residueField {F R₀ : Type u}
    [Field F] [CommRing R₀] [IsLocalRing R₀] (I : Ideal R₀) (hI : I ≠ ⊤)
    [Algebra F (R₀ ⧸ I)] [Module.Finite F (R₀ ⧸ I)] :
    let _ : Algebra F (IsLocalRing.ResidueField R₀) :=
      ((Ideal.Quotient.factor (IsLocalRing.le_maximalIdeal hI)).comp
        (algebraMap F (R₀ ⧸ I))).toAlgebra;
    Module.finrank F (R₀ ⧸ I) =
      (Module.length R₀ (R₀ ⧸ I)).toNat *
        Module.finrank F (IsLocalRing.ResidueField R₀) := by
  classical
  let M := R₀ ⧸ I
  have hI_le : I ≤ IsLocalRing.maximalIdeal R₀ := IsLocalRing.le_maximalIdeal hI
  let toRes : M →+* IsLocalRing.ResidueField R₀ := Ideal.Quotient.factor hI_le
  let _ : Algebra F (IsLocalRing.ResidueField R₀) := (toRes.comp (algebraMap F M)).toAlgebra
  have _ : Nontrivial M := Ideal.Quotient.nontrivial_iff.mpr hI
  have _ : IsLocalRing M := IsLocalRing.of_surjective' (Ideal.Quotient.mk I)
    Ideal.Quotient.mk_surjective
  have _ : IsLocalHom (algebraMap F M) := inferInstance
  have hlen_F : Module.length F M = (Module.finrank F M : ℕ∞) := by
    rw [Module.length_eq_rank, ← Module.finrank_eq_rank, Cardinal.toENat_nat]
  have hlen_M : Module.length R₀ M = Module.length M M :=
    Module.length_eq_of_surjective (S := R₀) (R := M) (M := M) Ideal.Quotient.mk_surjective
  have hm_eq :
      IsLocalRing.maximalIdeal M = (IsLocalRing.maximalIdeal R₀).map (Ideal.Quotient.mk I) := by
    refine (IsLocalRing.eq_maximalIdeal ?_).symm
    exact (IsLocalRing.maximalIdeal.isMaximal R₀).map_of_surjective_of_ker_le
      Ideal.Quotient.mk_surjective (by simpa [Ideal.mk_ker] using hI_le)
  have hmap_le : I ≤ IsLocalRing.maximalIdeal R₀ := hI_le
  let eRes : IsLocalRing.ResidueField M ≃ₐ[F] IsLocalRing.ResidueField R₀ :=
    { __ := (Ideal.quotEquivOfEq hm_eq).trans (DoubleQuot.quotQuotEquivQuotOfLE hmap_le)
      commutes' := fun c ↦ by
        change (DoubleQuot.quotQuotEquivQuotOfLE hmap_le)
          ((Ideal.quotEquivOfEq hm_eq) (Ideal.Quotient.mk _ (algebraMap F M c))) =
          toRes (algebraMap F M c)
        obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (algebraMap F M c)
        rw [← hr]
        rfl }
  have _ : Module.Finite F (IsLocalRing.ResidueField M) := Module.Finite.quotient F _
  have _ : Module.Finite F (IsLocalRing.ResidueField R₀) :=
    Module.Finite.equiv eRes.toLinearEquiv
  have _ : IsScalarTower F (IsLocalRing.ResidueField F) (IsLocalRing.ResidueField M) :=
    IsScalarTower.of_algebraMap_eq fun c ↦ by
      change algebraMap F (IsLocalRing.ResidueField M) c =
        algebraMap (IsLocalRing.ResidueField F) (IsLocalRing.ResidueField M)
          (IsLocalRing.residue F c)
      rfl
  have hlen_res : Module.length (IsLocalRing.ResidueField F) (IsLocalRing.ResidueField M) =
      (Module.finrank F (IsLocalRing.ResidueField R₀) : ℕ∞) := by
    rw [← Module.length_eq_of_surjective (S := F) (R := IsLocalRing.ResidueField F)
        (M := IsLocalRing.ResidueField M) (IsLocalRing.residue_surjective (R := F)),
      eRes.toLinearEquiv.length_eq, Module.length_eq_rank, ← Module.finrank_eq_rank,
      Cardinal.toENat_nat]
  have htot := IsLocalRing.length_restrictScalars F M M
  rw [hlen_F, ← hlen_M, hlen_res] at htot
  have hfin_pos : (Module.finrank F (IsLocalRing.ResidueField R₀) : ℕ∞) ≠ 0 := by
    have hpos : 0 < Module.finrank F (IsLocalRing.ResidueField R₀) := Module.finrank_pos
    exact Nat.cast_ne_zero.mpr hpos.ne'
  have hnat := congrArg ENat.toNat htot
  rw [ENat.toNat_natCast, ENat.toNat_mul, ENat.toNat_natCast] at hnat
  exact hnat

end LocalLengthFinrank

section Chart1GaussPoint

lemma polynomialChartι_one_gaussPoint (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] :
    let R := NormedField.valuationSubring K
    let κ := IsLocalRing.ResidueField R
    polynomialChartι R 1 ⟨polyGaussPrime R, isPrime_polyGaussPrime R⟩ =
      baseChangeProjMap R κ (genericPoint (projectiveLine κ)) := by
  let R := NormedField.valuationSubring K
  let κ := IsLocalRing.ResidueField R
  let PR := projectiveLine R
  let Pκ := projectiveLine κ
  let b : Pκ ⟶ PR := baseChangeProjMap R κ
  let ξ₀ : PR := b (genericPoint Pκ)
  let pG : Spec (.of (Polynomial R)) := ⟨polyGaussPrime R, isPrime_polyGaussPrime R⟩
  have hpG_comap : pG.asIdeal.comap Polynomial.C = IsLocalRing.maximalIdeal R := by
    ext r
    change Polynomial.C r ∈ polyGaussPrime R ↔ r ∈ IsLocalRing.maximalIdeal R
    rw [mem_polyGaussPrime_iff]
    refine ⟨fun h ↦ by simpa using h 0, fun hr i ↦ ?_⟩
    rcases i with _ | i
    · simpa using hr
    · simp
  have hpG_s : (PR ↘ Spec (.of R)) (polynomialChartι R 1 pG) = IsLocalRing.closedPoint R := by
    change (polynomialChartι R 1 ≫ (PR ↘ Spec (.of R))) pG = IsLocalRing.closedPoint R
    rw [polynomialChartι_over]
    apply PrimeSpectrum.ext
    exact hpG_comap
  let iκ : Spec (.of κ) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R κ))
  have hpbκ := isPullback_baseChangeProjMap R κ
  have hrange_b : Set.range b = {y : PR | (PR ↘ Spec (.of R)) y = IsLocalRing.closedPoint R} := by
    let isoPb := hpbκ.isoPullback
    have hfst : isoPb.hom ≫ pullback.fst (PR ↘ Spec (.of R)) iκ = b := by
      convert hpbκ.isoPullback_hom_fst
    have h1 : Set.range b = Set.range (pullback.fst (PR ↘ Spec (.of R)) iκ) := by
      ext y
      constructor
      · rintro ⟨z, rfl⟩
        exact ⟨isoPb.hom z, by rw [← Scheme.Hom.comp_apply, hfst]⟩
      · rintro ⟨z, rfl⟩
        refine ⟨isoPb.inv z, ?_⟩
        rw [← hfst, ← Scheme.Hom.comp_apply, Iso.inv_hom_id_assoc]
    rw [h1, Scheme.Pullback.range_fst]
    have hrange_iκ : Set.range iκ = {(IsLocalRing.closedPoint R : Spec (.of R))} := by
      ext x
      have hbot : ∀ q : Spec (.of κ), q.asIdeal = ⊥ := fun q ↦
        Ideal.ext fun a ↦ ⟨fun ha ↦ by_contra fun ha0 ↦
          q.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr
            (by simpa [inv_mul_cancel₀ (show (a : κ) ≠ 0 from ha0)] using
              q.asIdeal.mul_mem_left (a : κ)⁻¹ ha)),
          fun ha ↦ by rw [Ideal.mem_bot.mp ha]; exact q.asIdeal.zero_mem⟩
      constructor
      · rintro ⟨q, rfl⟩
        apply PrimeSpectrum.ext
        change Ideal.comap (IsLocalRing.residue R) q.asIdeal = IsLocalRing.maximalIdeal R
        rw [hbot q, ← RingHom.ker_eq_comap_bot, IsLocalRing.ker_residue]
      · intro hx
        change x = (IsLocalRing.closedPoint R : Spec (.of R)) at hx
        refine ⟨genericPoint (Spec (.of κ)), ?_⟩
        rw [hx]; apply PrimeSpectrum.ext
        change Ideal.comap (IsLocalRing.residue R) _ = IsLocalRing.maximalIdeal R
        rw [hbot _, ← RingHom.ker_eq_comap_bot, IsLocalRing.ker_residue]
    rw [hrange_iκ]
    rfl
  obtain ⟨z, hz⟩ : polynomialChartι R 1 pG ∈ Set.range b := hrange_b.symm ▸ hpG_s
  have hsp : ξ₀ ⤳ polynomialChartι R 1 pG := by
    have h := (genericPoint_specializes z).map b.continuous
    rwa [hz] at h
  have hmem_range : ξ₀ ∈ (polynomialChartι R 1).opensRange := by
    obtain ⟨w, hw1, rfl⟩ :=
      mem_closure_iff.mp (specializes_iff_mem_closure.mp hsp) _
        (polynomialChartι R 1).opensRange.isOpen ⟨pG, rfl⟩
    exact hw1
  obtain ⟨q₀, hq₀⟩ := hmem_range
  have hq₀_s : (PR ↘ Spec (.of R)) ξ₀ = IsLocalRing.closedPoint R :=
    (projectiveLine_gaussPoint_spec K).1
  have hq₀_comap : q₀.asIdeal.comap Polynomial.C = IsLocalRing.maximalIdeal R := by
    have h1 : (polynomialChartι R 1 ≫ (PR ↘ Spec (.of R))) q₀ = IsLocalRing.closedPoint R := by
      change (PR ↘ Spec (.of R)) (polynomialChartι R 1 q₀) = _
      rw [hq₀]
      exact hq₀_s
    rw [polynomialChartι_over] at h1
    exact congrArg PrimeSpectrum.asIdeal h1
  have hpG_le : pG.asIdeal ≤ q₀.asIdeal := by
    intro P hP
    rw [Polynomial.as_sum_range_C_mul_X_pow P]
    refine Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_right _ _ ?_
    exact hq₀_comap.ge ((mem_polyGaussPrime_iff P).mp hP i)
  have hq₀_le : q₀.asIdeal ≤ pG.asIdeal := by
    have hsp_q : q₀ ⤳ pG := by
      rw [← (polynomialChartι R 1).isOpenEmbedding.isInducing.specializes_iff, hq₀]
      exact hsp
    exact (PrimeSpectrum.le_iff_specializes _ _).mpr hsp_q
  have hq_eq : q₀ = pG := PrimeSpectrum.ext (le_antisymm hq₀_le hpG_le)
  change polynomialChartι R 1 pG = ξ₀
  rw [← hq₀, hq_eq]

private lemma chartSectionsEquiv_symm_C {R : Type u} [CommRing R] (r : R) :
    (chartSectionsEquiv R 1).symm (Polynomial.C r) =
      (projectiveLine R ↘ Spec (.of R)).appLE ⊤ (awayι R 1 ''ᵁ ⊤) le_top
        ((Scheme.ΓSpecIso (.of R)).inv r) := by
  apply (chartSectionsEquiv R 1).injective
  rw [RingEquiv.apply_symm_apply, chartSectionsEquiv_appLE, Iso.inv_hom_id_apply]

private lemma chartSectionsEquiv_symm_X_eq {R : Type u} [CommRing R] :
    let a₀ := HomogeneousLocalization.Away.mk (plGrading R) (coord_mem R 1) 1 (coord R 0)
      (by simpa using coord_mem R 0)
    (chartSectionsEquiv R 1).symm Polynomial.X =
      (projectiveLine R).presheaf.map (eqToHom (image_awayι_top R 1)).op
        (Proj.awayToSection (plGrading R) (coord R 1) a₀) := by
  intro a₀
  have ha₀ : (awayEquivPolynomial R 1) a₀ = Polynomial.X := by
    dsimp only [a₀]
    rw [awayEquivPolynomial_mk, show (0 : Fin 2) = (1 : Fin 2).rev from (Fin.rev_last 1).symm,
      dehomogenize_coord_rev]
  apply (chartSectionsEquiv R 1).injective
  rw [RingEquiv.apply_symm_apply, chartSectionsEquiv_awayToSection, ha₀]

private lemma chart1_lift_factor_apply {R : Type u} [CommRing R] {𝒳 : Scheme.{u}}
    [𝒳.Over (Spec (.of R))] (M : InvertibleSheaf 𝒳) (s₀ s₁ : Γ(M.obj, ⊤))
    (hcov : M.obj.nonvanishingLocus s₀ ⊔ M.obj.nonvanishingLocus s₁ = ⊤)
    (hU₁_aff : IsAffineOpen (M.obj.nonvanishingLocus s₁)) :
    let U₁ := M.obj.nonvanishingLocus s₁
    let D := Γ(𝒳, U₁)
    let ψ := pairToProjectiveLine R M s₀ s₁ hcov
    let W₁ := Proj.basicOpen (plGrading R) (coord R 1)
    let ι := polynomialChartι R 1
    let hpre : ψ ⁻¹ᵁ W₁ = U₁ := pairToProjectiveLine_preimage_basicOpen R M s₀ s₁ hcov 1
    ∃ g : CommRingCat.of (Polynomial R) ⟶ D,
      Spec.map g ≫ ι = hU₁_aff.fromSpec ≫ ψ ∧
      ∀ P : Polynomial R,
        g P = (ψ.appLE W₁ U₁ hpre.ge)
          ((projectiveLine R).presheaf.map (eqToHom (image_awayι_top R 1).symm).op
            ((chartSectionsEquiv R 1).symm P)) := by
  let U₁ := M.obj.nonvanishingLocus s₁
  let D := Γ(𝒳, U₁)
  let ψ := pairToProjectiveLine R M s₀ s₁ hcov
  let W₁ := Proj.basicOpen (plGrading R) (coord R 1)
  let W₁' := awayι R 1 ''ᵁ ⊤
  let ι := polynomialChartι R 1
  have hpre : ψ ⁻¹ᵁ W₁ = U₁ := pairToProjectiveLine_preimage_basicOpen R M s₀ s₁ hcov 1
  have hrange : Set.range (hU₁_aff.fromSpec ≫ ψ) ⊆ Set.range ι := by
    rintro _ ⟨q, rfl⟩
    have hq_mem : hU₁_aff.fromSpec q ∈ U₁ := (hU₁_aff.isoSpec.inv q).2
    have hψ_mem : ψ (hU₁_aff.fromSpec q) ∈ W₁ := by
      change hU₁_aff.fromSpec q ∈ ψ ⁻¹ᵁ W₁
      rw [hpre]
      exact hq_mem
    change (hU₁_aff.fromSpec ≫ ψ) q ∈ (ι.opensRange : Set (projectiveLine R))
    rw [opensRange_polynomialChartι]
    exact hψ_mem
  let f : Spec D ⟶ Spec (.of (Polynomial R)) :=
    IsOpenImmersion.lift ι (hU₁_aff.fromSpec ≫ ψ) hrange
  have hf_fac : f ≫ ι = hU₁_aff.fromSpec ≫ ψ :=
    IsOpenImmersion.lift_fac ι (hU₁_aff.fromSpec ≫ ψ) hrange
  let g : CommRingCat.of (Polynomial R) ⟶ D :=
    (Scheme.ΓSpecIso (.of (Polynomial R))).inv ≫ f.appTop ≫ (Scheme.ΓSpecIso D).hom
  have hf_eq_spec : Spec.map g = f := by
    have hpre_f := (Spec.map_preimage f).symm
    have happ_f : (Spec.map (Spec.preimage f)).appTop = f.appTop := by rw [← hpre_f]
    have hnat : (Spec.map (Spec.preimage f)).appTop ≫ (Scheme.ΓSpecIso D).hom =
        (Scheme.ΓSpecIso (.of (Polynomial R))).hom ≫ Spec.preimage f :=
      Scheme.ΓSpecIso_naturality (Spec.preimage f)
    have hg_eq : Spec.preimage f = g := by
      dsimp only [g]
      rw [← happ_f, hnat, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    rw [← hg_eq, ← hpre_f]
  refine ⟨g, hf_eq_spec ▸ hf_fac, fun P ↦ ?_⟩
  let a : Γ(projectiveLine R, W₁') := (chartSectionsEquiv R 1).symm P
  have ha_eq : (chartSectionsEquiv R 1) a = P := RingEquiv.apply_symm_apply _ P
  let ePoly : CommRingCat.of (HomogeneousLocalization.Away (plGrading R) (coord R 1)) ≅
      CommRingCat.of (Polynomial R) :=
    (awayEquivPolynomial R 1).toRingEquiv.toCommRingCatIso
  have hι_def : ι = Spec.map ePoly.hom ≫ awayι R 1 := polynomialChartι_def R 1
  have hpre_away : awayι R 1 ⁻¹ᵁ W₁' = ⊤ :=
    eq_top_iff.mpr fun q _ ↦ ⟨q, trivial, rfl⟩
  have hpre_ι : ι ⁻¹ᵁ W₁' = ⊤ := by
    rw [hι_def, Scheme.Hom.comp_preimage, hpre_away, Scheme.Hom.preimage_top]
  have hι_chart : ∀ x : Γ(projectiveLine R, W₁'),
      (Scheme.ΓSpecIso (.of (Polynomial R))).hom (ι.appLE W₁' ⊤ hpre_ι.ge x) =
        chartSectionsEquiv R 1 x := fun x ↦ by
    have hcomp_app : ι.appLE W₁' ⊤ hpre_ι.ge =
        ((awayι R 1).appIso ⊤).hom ≫ (Spec.map ePoly.hom).appTop := by
      have h1 := (Scheme.Hom.appLE_comp_appLE (Spec.map ePoly.hom) (awayι R 1) W₁' ⊤ ⊤
        hpre_away.ge (Scheme.Hom.preimage_top _).ge).symm
      have h2 : (Spec.map ePoly.hom).appLE ⊤ ⊤ (Scheme.Hom.preimage_top _).ge =
          (Spec.map ePoly.hom).appTop :=
        Scheme.Hom.appLE_eq_app _
      have haway_iso : (awayι R 1).appLE W₁' ⊤ hpre_away.ge = ((awayι R 1).appIso ⊤).hom :=
        (Scheme.Hom.appIso_hom' (awayι R 1) ⊤).symm
      rw [h2, haway_iso] at h1
      simpa only [← hι_def] using h1
    have hnat_e := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality ePoly.hom)
      (((awayι R 1).appIso ⊤).hom x)
    rw [hcomp_app, CommRingCat.comp_apply]
    refine (CommRingCat.comp_apply _ _ _ ▸ hnat_e).trans ?_
    rw [chartSectionsEquiv_apply R 1 x]
    rfl
  have hpre_fι : (f ≫ ι) ⁻¹ᵁ W₁' = ⊤ := by
    rw [Scheme.Hom.comp_preimage, hpre_ι, Scheme.Hom.preimage_top]
  have hL : g P = (Scheme.ΓSpecIso D).hom ((f ≫ ι).appLE W₁' ⊤ hpre_fι.ge a) := by
    rw [← ha_eq, ← hι_chart a]
    dsimp only [g]
    rw [CommRingCat.comp_apply, CommRingCat.comp_apply, Iso.hom_inv_id_apply]
    have hcomp := Scheme.Hom.appLE_comp_appLE f ι W₁' ⊤ ⊤ hpre_ι.ge (Scheme.Hom.preimage_top f).ge
    have hf_top : f.appLE ⊤ ⊤ (Scheme.Hom.preimage_top f).ge = f.appTop :=
      Scheme.Hom.appLE_eq_app f
    rw [hf_top] at hcomp
    exact congrArg (Scheme.ΓSpecIso D).hom (ConcreteCategory.congr_hom hcomp a)
  have hW1_eq : W₁' = W₁ := image_awayι_top R 1
  have hpre_from : hU₁_aff.fromSpec ⁻¹ᵁ U₁ = ⊤ :=
    eq_top_iff.mpr fun q _ ↦ (hU₁_aff.isoSpec.inv q).2
  have hpre_U₁W₁ : (hU₁_aff.fromSpec ≫ ψ) ⁻¹ᵁ W₁ = ⊤ := by
    rw [Scheme.Hom.comp_preimage, hpre, hpre_from]
  have hpre_U₁ : (hU₁_aff.fromSpec ≫ ψ) ⁻¹ᵁ W₁' = ⊤ := by
    rw [hW1_eq, hpre_U₁W₁]
  have hcongr_appLE : ∀ {g₁ g₂ : Spec D ⟶ projectiveLine R} (hg : g₁ = g₂)
      {hg₁ : ⊤ ≤ g₁ ⁻¹ᵁ W₁'} {hg₂ : ⊤ ≤ g₂ ⁻¹ᵁ W₁'},
      g₁.appLE W₁' ⊤ hg₁ a = g₂.appLE W₁' ⊤ hg₂ a := by
    rintro g₁ _ rfl _ _; rfl
  have h1 : (hU₁_aff.fromSpec ≫ ψ).appLE W₁' ⊤ hpre_U₁.ge =
      (projectiveLine R).presheaf.map (eqToHom hW1_eq.symm).op ≫
        (hU₁_aff.fromSpec ≫ ψ).appLE W₁ ⊤ hpre_U₁W₁.ge :=
    (Scheme.Hom.map_appLE (hU₁_aff.fromSpec ≫ ψ) hpre_U₁W₁.ge (eqToHom hW1_eq.symm).op).symm
  have h2 : (hU₁_aff.fromSpec ≫ ψ).appLE W₁ ⊤ hpre_U₁W₁.ge =
      ψ.appLE W₁ U₁ hpre.ge ≫ hU₁_aff.fromSpec.appLE U₁ ⊤ hpre_from.ge :=
    (Scheme.Hom.appLE_comp_appLE hU₁_aff.fromSpec ψ W₁ U₁ ⊤ hpre.ge hpre_from.ge).symm
  have hfrom_app :
      hU₁_aff.fromSpec.appLE U₁ ⊤ hpre_from.ge = (Scheme.ΓSpecIso D).inv := by
    have hsub : hU₁_aff.fromSpec.appLE U₁ ⊤ hpre_from.ge =
        U₁.ι.appLE U₁ ⊤ (Scheme.Opens.ι_preimage_self U₁).ge ≫
          hU₁_aff.isoSpec.inv.appTop := by
      have h3 := (Scheme.Hom.appLE_comp_appLE hU₁_aff.isoSpec.inv U₁.ι U₁ ⊤ ⊤
        (Scheme.Opens.ι_preimage_self U₁).ge (Scheme.Hom.preimage_top _).ge).symm
      have h4 : hU₁_aff.isoSpec.inv.appLE ⊤ ⊤ (Scheme.Hom.preimage_top _).ge =
          hU₁_aff.isoSpec.inv.appTop :=
        Scheme.Hom.appLE_eq_app hU₁_aff.isoSpec.inv
      rw [h4] at h3
      exact h3
    have hι_top : U₁.ι.appLE U₁ ⊤ (Scheme.Opens.ι_preimage_self U₁).ge = U₁.topIso.inv := by
      rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]; rfl
    rw [hsub, hι_top, hU₁_aff.isoSpec_inv_appTop, ← Category.assoc, Iso.inv_hom_id,
      Category.id_comp]
  have hcomp_all : (hU₁_aff.fromSpec ≫ ψ).appLE W₁' ⊤ hpre_U₁.ge ≫
      (Scheme.ΓSpecIso D).hom =
      (projectiveLine R).presheaf.map (eqToHom hW1_eq.symm).op ≫ ψ.appLE W₁ U₁ hpre.ge := by
    rw [h1, h2, hfrom_app, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hfac_a : (f ≫ ι).appLE W₁' ⊤ hpre_fι.ge a =
      (hU₁_aff.fromSpec ≫ ψ).appLE W₁' ⊤ hpre_U₁.ge a :=
    hcongr_appLE hf_fac
  calc g P = (Scheme.ΓSpecIso D).hom ((f ≫ ι).appLE W₁' ⊤ hpre_fι.ge a) := hL
    _ = (Scheme.ΓSpecIso D).hom ((hU₁_aff.fromSpec ≫ ψ).appLE W₁' ⊤ hpre_U₁.ge a) := by
        rw [hfac_a]
    _ = ((hU₁_aff.fromSpec ≫ ψ).appLE W₁' ⊤ hpre_U₁.ge ≫ (Scheme.ΓSpecIso D).hom) a := rfl
    _ = ((projectiveLine R).presheaf.map (eqToHom hW1_eq.symm).op ≫ ψ.appLE W₁ U₁ hpre.ge) a := by
        rw [hcomp_all]
    _ = (ψ.appLE W₁ U₁ hpre.ge)
          ((projectiveLine R).presheaf.map (eqToHom (image_awayι_top R 1).symm).op
            ((chartSectionsEquiv R 1).symm P)) :=
        CommRingCat.comp_apply _ _ _

lemma specMap_modelChart1PolyHom_comp_polynomialChartι {R : Type u} [CommRing R] {𝒳 : Scheme.{u}}
    [𝒳.Over (Spec (.of R))] (M : InvertibleSheaf 𝒳) (s₀ s₁ : Γ(M.obj, ⊤))
    (hcov : M.obj.nonvanishingLocus s₀ ⊔ M.obj.nonvanishingLocus s₁ = ⊤)
    (hU₁_aff : IsAffineOpen (M.obj.nonvanishingLocus s₁)) :
    Spec.map (CommRingCat.ofHom (modelChart1PolyHom (R := R) M s₀ s₁ hcov)) ≫
      polynomialChartι R 1 = hU₁_aff.fromSpec ≫ pairToProjectiveLine R M s₀ s₁ hcov := by
  let U₁ := M.obj.nonvanishingLocus s₁
  let ψ := pairToProjectiveLine R M s₀ s₁ hcov
  let W₁ := Proj.basicOpen (plGrading R) (coord R 1)
  let W₁' := awayι R 1 ''ᵁ ⊤
  have hpre : ψ ⁻¹ᵁ W₁ = U₁ := pairToProjectiveLine_preimage_basicOpen R M s₀ s₁ hcov 1
  obtain ⟨g, hg_fac, hg_apply⟩ := chart1_lift_factor_apply (R := R) M s₀ s₁ hcov hU₁_aff
  suffices hg_hom : g.hom = modelChart1PolyHom (R := R) M s₀ s₁ hcov by
    have hgm : CommRingCat.ofHom (modelChart1PolyHom (R := R) M s₀ s₁ hcov) = g :=
      CommRingCat.hom_ext hg_hom.symm
    rw [hgm, hg_fac]
  apply Polynomial.ringHom_ext
  · intro r
    change g (Polynomial.C r) = modelChart1PolyHom (R := R) M s₀ s₁ hcov (Polynomial.C r)
    rw [hg_apply, modelChart1PolyHom_C, chartSectionsEquiv_symm_C]
    have h2 : (projectiveLine R).presheaf.map (eqToHom (image_awayι_top R 1).symm).op
        ((projectiveLine R ↘ Spec (.of R)).appLE ⊤ W₁' le_top
          ((Scheme.ΓSpecIso (.of R)).inv r)) =
        (projectiveLine R ↘ Spec (.of R)).appLE ⊤ W₁ le_top
          ((Scheme.ΓSpecIso (.of R)).inv r) := by
      have hm := ConcreteCategory.congr_hom
        (Scheme.Hom.appLE_map (projectiveLine R ↘ Spec (.of R))
          (le_top : W₁' ≤ (projectiveLine R ↘ Spec (.of R)) ⁻¹ᵁ ⊤)
          (eqToHom (image_awayι_top R 1).symm).op)
        ((Scheme.ΓSpecIso (.of R)).inv r)
      exact (CommRingCat.comp_apply _ _ _).symm.trans hm
    have h3 : ψ.appLE W₁ U₁ hpre.ge
        ((projectiveLine R ↘ Spec (.of R)).appLE ⊤ W₁ le_top ((Scheme.ΓSpecIso (.of R)).inv r)) =
        (𝒳 ↘ Spec (.of R)).appLE ⊤ U₁ le_top ((Scheme.ΓSpecIso (.of R)).inv r) := by
      have hcomp := Scheme.Hom.appLE_comp_appLE ψ (projectiveLine R ↘ Spec (.of R))
        ⊤ W₁ U₁ le_top hpre.ge
      rw [← ConcreteCategory.comp_apply]
      refine (ConcreteCategory.congr_hom hcomp ((Scheme.ΓSpecIso (.of R)).inv r)).trans ?_
      exact congrArg (fun φ : 𝒳 ⟶ Spec (.of R) ↦
        φ.appLE ⊤ U₁ le_top ((Scheme.ΓSpecIso (.of R)).inv r))
        (pairToProjectiveLine_over R M s₀ s₁ hcov)
    exact (congrArg (ψ.appLE W₁ U₁ hpre.ge) h2).trans h3
  · change g Polynomial.X = modelChart1PolyHom (R := R) M s₀ s₁ hcov Polynomial.X
    rw [hg_apply, modelChart1PolyHom_X, chartSectionsEquiv_symm_X_eq, ← Functor.map_comp_apply,
      ← op_comp, eqToHom_trans, eqToHom_refl, op_id, CategoryTheory.Functor.map_id]
    exact awayToSection_comp_pairToProjectiveLine_appLE R M s₀ s₁ hcov 1

private lemma trdeg_ge_of_residueFieldMap {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {𝒳 𝒴 : Scheme.{u}}
    [Scheme.Over 𝒳 (Spec (.of (NormedField.valuationSubring K)))]
    [Scheme.Over 𝒴 (Spec (.of (NormedField.valuationSubring K)))]
    (ψ : 𝒳 ⟶ 𝒴)
    (hψ_over : ψ ≫ (𝒴 ↘ Spec (.of (NormedField.valuationSubring K))) =
      𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))
    {η : 𝒳} {y : 𝒴} (hηy : ψ η = y)
    (hy : (𝒴 ↘ Spec (.of (NormedField.valuationSubring K))) y =
      IsLocalRing.closedPoint (NormedField.valuationSubring K))
    (hη : (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) η =
      IsLocalRing.closedPoint (NormedField.valuationSubring K)) :
    (let _ := (specialFiberResidueFieldHom K 𝒴 hy).toAlgebra
     Algebra.trdeg (IsLocalRing.ResidueField (NormedField.valuationSubring K))
       (𝒴.residueField y)) ≤
    (let _ := (specialFiberResidueFieldHom K 𝒳 hη).toAlgebra
     Algebra.trdeg (IsLocalRing.ResidueField (NormedField.valuationSubring K))
       (𝒳.residueField η)) := by
  subst hηy
  let R := NormedField.valuationSubring K
  let κ := IsLocalRing.ResidueField R
  let _ : Algebra κ (𝒴.residueField (ψ η)) := (specialFiberResidueFieldHom K 𝒴 hy).toAlgebra
  let _ : Algebra κ (𝒳.residueField η) := (specialFiberResidueFieldHom K 𝒳 hη).toAlgebra
  have hcomm : ∀ a : κ, (ψ.residueFieldMap η).hom (algebraMap κ (𝒴.residueField (ψ η)) a) =
      algebraMap κ (𝒳.residueField η) a := fun a ↦ by
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective a
    change (ψ.residueFieldMap η).hom
        (specialFiberResidueFieldHom K 𝒴 hy (IsLocalRing.residue R c)) =
      specialFiberResidueFieldHom K 𝒳 hη (IsLocalRing.residue R c)
    rw [specialFiberResidueFieldHom_residue, specialFiberResidueFieldHom_residue]
    have _ : ψ.IsOver (Spec (.of R)) :=
      (Scheme.Hom.isOver_iff (f := ψ) (S := Spec (.of R))).mpr hψ_over
    exact Scheme.Hom.residueFieldMap_algebraMap R ψ η c
  let φ : 𝒴.residueField (ψ η) →ₐ[κ] 𝒳.residueField η :=
    { toRingHom := (ψ.residueFieldMap η).hom
      commutes' := hcomm }
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis κ (𝒴.residueField (ψ η))
  have hind : AlgebraicIndependent κ (φ ∘ ((↑) : s → 𝒴.residueField (ψ η))) := by
    rw [algebraicIndependent_iff]
    intro Q hQ
    have hcomp : MvPolynomial.aeval (φ ∘ ((↑) : s → 𝒴.residueField (ψ η))) Q =
        φ (MvPolynomial.aeval ((↑) : s → 𝒴.residueField (ψ η)) Q) :=
      (MvPolynomial.comp_aeval_apply ((↑) : s → 𝒴.residueField (ψ η)) φ Q).symm
    rw [hcomp] at hQ
    exact (algebraicIndependent_iff.mp hs.1) Q
      ((map_eq_zero_iff φ.toRingHom φ.toRingHom.injective).mp hQ)
  rw [← hs.cardinalMk_eq_trdeg]
  exact hind.cardinalMk_le_trdeg

lemma mem_topSpecialFiberPoints_of_eq_gaussPoint {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}}
    [X.Over (Spec (.of K))] [IsIntegral X] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] [IsIntegral 𝒳]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j) (hdim : X.varietyDim K = 1)
    (M : InvertibleSheaf 𝒳) (s₀ s₁ : Γ(M.obj, ⊤))
    (hcov : M.obj.nonvanishingLocus s₀ ⊔ M.obj.nonvanishingLocus s₁ = ⊤)
    {η : 𝒳}
    (hψη : pairToProjectiveLine (NormedField.valuationSubring K) M s₀ s₁ hcov η =
      baseChangeProjMap (NormedField.valuationSubring K)
        (IsLocalRing.ResidueField (NormedField.valuationSubring K))
        (genericPoint (projectiveLine
          (IsLocalRing.ResidueField (NormedField.valuationSubring K))))) :
    η ∈ topSpecialFiberPoints K 𝒳 := by
  let R := NormedField.valuationSubring K
  let κ := IsLocalRing.ResidueField R
  let PR := projectiveLine R
  let ψ := pairToProjectiveLine R M s₀ s₁ hcov
  have hψ_over : ψ ≫ (PR ↘ Spec (.of R)) = 𝒳 ↘ Spec (.of R) :=
    pairToProjectiveLine_over R M s₀ s₁ hcov
  obtain ⟨hξ₀_s, hξ₀_tr, _⟩ := projectiveLine_gaussPoint_spec K
  have hη_s : (𝒳 ↘ Spec (.of R)) η = IsLocalRing.closedPoint R := by
    have h1 : (𝒳 ↘ Spec (.of R)) η = (PR ↘ Spec (.of R)) (ψ η) := by
      rw [← hψ_over]; rfl
    rw [h1, hψη]
    exact hξ₀_s
  have hPR_dim : (projectiveLine K).varietyDim K = 1 := by
    have hkrull : topologicalKrullDim (projectiveLine K) = 1 :=
      (projectiveLine.isCurveOver K).topologicalKrullDim_eq_one
    have hvd := Scheme.topologicalKrullDim_eq_varietyDim K (X := projectiveLine K)
    rw [hkrull] at hvd
    exact Nat.cast_injective (R := ENat) (WithBot.coe_injective hvd.symm)
  have htr_le :
      (let _ := (specialFiberResidueFieldHom K 𝒳 hη_s).toAlgebra
       Algebra.trdeg κ (𝒳.residueField η)) ≤ 1 := by
    simpa [hdim] using trdeg_residueField_le_varietyDim_of_model K h𝒳 hη_s
  have htr_ge :
      1 ≤ (let _ := (specialFiberResidueFieldHom K 𝒳 hη_s).toAlgebra
           Algebra.trdeg κ (𝒳.residueField η)) := by
    have h := trdeg_ge_of_residueFieldMap ψ hψ_over hψη hξ₀_s hη_s
    have h1 : (let _ := (specialFiberResidueFieldHom K PR hξ₀_s).toAlgebra
        Algebra.trdeg κ (PR.residueField
          (baseChangeProjMap R κ (genericPoint (projectiveLine κ))))) = (1 : Cardinal) := by
      rw [hξ₀_tr, hPR_dim, Nat.cast_one]
    exact h1.symm.le.trans h
  exact ⟨hη_s, le_antisymm htr_le htr_ge⟩

end Chart1GaussPoint

end AlgebraicGeometry.CurveHorizontalMultIdentity
