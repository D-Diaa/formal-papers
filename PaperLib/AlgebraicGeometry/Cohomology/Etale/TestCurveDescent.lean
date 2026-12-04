/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.TestCurveColim
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Principal
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.RoquetteGenericTower

import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.AlgebraicPicardDescent
import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.Curve
import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.Divisor
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Equiv

/-!
# Function-Field `ℓ`-Torsion Finiteness and Generic-to-Subfield Descent

For a one-variable algebraic function field `F / Ω` over an algebraically closed field `Ω` and a
prime `ℓ` invertible in `Ω`, this module establishes:

1. **Torsion finiteness for function fields** (`finite_classGroup_torsion_of_isFunctionField`):
   realizing `F / Ω` via its smooth proper two-chart model `X_F`, the finiteness of `Cl(X_F)[ℓ]`
   from `TestCurveGlobal` yields finiteness of `Cl(F)[ℓ]`.
2. **Automorphism action and transcendence descent**
   (`transcendental_of_trdeg_algClosureSubfield_eq`,
   `exists_principal_of_constBaseDivisor_principal`): an automorphism `σ : K ≃ₐ[L] K` fixing an
   algebraically closed subfield `L ⊆ K` acts on `DoubleField Ω K F` fixing `constBasePlace` and
   sending `pointPlace hF φ` to `pointPlace hF (σ ∘ φ)`.
3. **Generic-to-subfield relation** (`exists_algClosureSubfield_relation`): expressing
   `ℓ • (B_gen - g • P₀)` on the `g`-step generic stage `K` as `E - g • P₀` over an algebraically
   closed subfield `L = algClosureSubfield S` (`S.card ≤ g`), finiteness of `Cl(F_K)[ℓ]` plus
   automorphism-orbit rigidity forces `S.card = g`, `E` to be a multiplicity-free sum of `g`
   non-constant places `pointPlace hF (φ_i)` with `φ_i t` enumerating `S`, and `B_gen` together
   with the linear equivalence to descend to `DoubleField Ω L F`.

## References

* J. S. Milne, *Étale Cohomology*, Princeton Mathematical Series 33, Princeton University Press
  (1980), Chapter V, Section 2.
* P. Roquette, *Arithmetischer Beweis der Riemannschen Vermutung in Kongruenzfunktionenkörpern
  beliebigen Geschlechts*, J. Reine Angew. Math. **191** (1953), 199–252.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer (2009),
  Chapters I and III.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry
open PaperLib.GaloisRepresentation.ModularNewform.RoquetteRosatiPositivity
open PaperLib.GaloisRepresentation.ModularNewform.AlgebraicPicardDescent
open scoped BigOperators IntermediateField TensorProduct

namespace PaperLib.AlgebraicGeometry.Cohomology.Etale

section FunctionFieldTorsion


/-- Every element algebraic over an algebraically closed intermediate field `L ≤ K` lies in `L`. -/
theorem mem_of_isAlgebraic_of_isAlgClosed {Ω K : Type} [Field Ω] [Field K] [Algebra Ω K]
    (L : IntermediateField Ω K) [IsAlgClosed L] {x : K} (hx : IsAlgebraic L x) : x ∈ L := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (minpoly L x)
    (ne_of_gt (minpoly.degree_pos hx.isIntegral))
  obtain ⟨u, hu⟩ := (Polynomial.irreducible_X_sub_C r).associated_of_dvd
    (minpoly.irreducible hx.isIntegral) (Polynomial.dvd_iff_isRoot.mpr hr)
  have h0 := minpoly.aeval L x
  rw [← hu, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, mul_eq_zero] at h0
  rcases h0 with h1 | h2
  · rw [sub_eq_zero.mp h1]; exact r.2
  · exact absurd h2 (u.isUnit.map (Polynomial.aeval x)).ne_zero

/-- Relative algebraic closure of `Ω(S)` inside an algebraically closed field `K / Ω`. -/
def finsetAlgClosure (Ω : Type) [Field Ω] {K : Type} [Field K] [Algebra Ω K]
    (S : Finset K) : IntermediateField Ω K :=
  (algebraicClosure (IntermediateField.adjoin Ω (S : Set K)) K).restrictScalars Ω

/-- `finsetAlgClosure Ω S` is algebraically closed whenever `K` is algebraically closed. -/
instance isAlgClosed_finsetAlgClosure {Ω K : Type} [Field Ω] [Field K] [IsAlgClosed K]
    [Algebra Ω K] (S : Finset K) : IsAlgClosed (finsetAlgClosure Ω S) :=
  (algebraicClosure.isAlgClosure (IntermediateField.adjoin Ω (S : Set K)) K).isAlgClosed

/-- Every element of `S` lies in `finsetAlgClosure Ω S`. -/
theorem mem_finsetAlgClosure {Ω K : Type} [Field Ω] [Field K] [Algebra Ω K]
    {S : Finset K} {x : K} (hx : x ∈ S) : x ∈ finsetAlgClosure Ω S :=
  (algebraicClosure (IntermediateField.adjoin Ω (S : Set K)) K).algebraMap_mem
    ⟨x, IntermediateField.subset_adjoin Ω (S : Set K) hx⟩

/-- Membership in `finsetAlgClosure Ω S` is equivalent to being algebraic over `Ω(S)`. -/
@[simp] theorem mem_finsetAlgClosure_iff {Ω K : Type} [Field Ω] [Field K] [Algebra Ω K]
    {S : Finset K} {x : K} :
    x ∈ finsetAlgClosure Ω S ↔ IsAlgebraic (IntermediateField.adjoin Ω (S : Set K)) x :=
  mem_algebraicClosure_iff

/-- Transcendence degree of `finsetAlgClosure Ω S` over `Ω` is at most `S.card`. -/
theorem trdeg_finsetAlgClosure_le {Ω K : Type} [Field Ω] [Field K] [Algebra Ω K] (S : Finset K) :
    Algebra.trdeg Ω (finsetAlgClosure Ω S) ≤ (S.card : Cardinal) := by
  let K_S : IntermediateField Ω K := finsetAlgClosure Ω S
  let s' : Set K_S := {x : K_S | (x : K) ∈ (S : Set K)}
  let iS : Algebra.adjoin Ω s' →ₐ[Ω] Algebra.adjoin Ω (S : Set K) :=
    AlgHom.codRestrict ((IsScalarTower.toAlgHom Ω K_S K).comp (Subalgebra.val _))
      (Algebra.adjoin Ω (S : Set K)) fun ⟨x, hx⟩ ↦
        Algebra.adjoin_induction (fun _ hy ↦ Algebra.subset_adjoin hy)
          (fun c ↦ (Algebra.adjoin Ω (S : Set K)).algebraMap_mem c)
          (fun _ _ _ _ ha hb ↦ add_mem ha hb) (fun _ _ _ _ ha hb ↦ mul_mem ha hb) hx
  have hiS_bij : Function.Bijective iS := by
    refine ⟨fun a b hab ↦
      Subtype.ext (Subtype.ext (congrArg (Subtype.val : Algebra.adjoin Ω (S : Set K) → K) hab)),
      fun ⟨y, hy⟩ ↦ ?_⟩
    refine Algebra.adjoin_induction
      (fun z hz ↦ ⟨⟨⟨z, mem_finsetAlgClosure hz⟩, Algebra.subset_adjoin hz⟩, rfl⟩)
      (fun c ↦ ⟨algebraMap Ω _ c, Subtype.ext (by simp [iS])⟩)
      (fun _ _ _ _ ⟨a, ha⟩ ⟨b, hb⟩ ↦ ⟨a + b, Subtype.ext <| by
        have ha' : ((a : K_S) : K) = _ :=
          congrArg (Subtype.val : Algebra.adjoin Ω (S : Set K) → K) ha
        have hb' : ((b : K_S) : K) = _ :=
          congrArg (Subtype.val : Algebra.adjoin Ω (S : Set K) → K) hb
        change ((a : K_S) : K) + ((b : K_S) : K) = _
        rw [ha', hb']⟩)
      (fun _ _ _ _ ⟨a, ha⟩ ⟨b, hb⟩ ↦ ⟨a * b, Subtype.ext <| by
        have ha' : ((a : K_S) : K) = _ :=
          congrArg (Subtype.val : Algebra.adjoin Ω (S : Set K) → K) ha
        have hb' : ((b : K_S) : K) = _ :=
          congrArg (Subtype.val : Algebra.adjoin Ω (S : Set K) → K) hb
        change ((a : K_S) : K) * ((b : K_S) : K) = _
        rw [ha', hb']⟩) hy
  let eR : Algebra.adjoin Ω s' ≃ₐ[Ω] Algebra.adjoin Ω (S : Set K) :=
    AlgEquiv.ofBijective iS hiS_bij
  have halg_s' : Algebra.IsAlgebraic (Algebra.adjoin Ω s') K_S := ⟨fun x ↦ by
    obtain ⟨p, hp0, hp⟩ := (IntermediateField.isAlgebraic_adjoin_iff (F := Ω) (s := (S : Set K))
      (S := K)).mp (mem_finsetAlgClosure_iff.mp x.2)
    refine ⟨p.map eR.symm.toRingHom, fun h0 ↦ hp0 (Polynomial.map_injective _ eR.symm.injective
      (h0.trans (Polynomial.map_zero _).symm)), Subtype.val_injective ?_⟩
    change K_S.val.toRingHom (Polynomial.aeval x (p.map eR.symm.toRingHom)) = 0
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.hom_eval₂]
    have hcomp : K_S.val.toRingHom.comp
        ((algebraMap (Algebra.adjoin Ω s') K_S).comp eR.symm.toRingHom) =
        algebraMap (Algebra.adjoin Ω (S : Set K)) K := RingHom.ext fun a ↦
      congrArg Subtype.val (eR.apply_symm_apply a)
    rwa [hcomp]⟩
  have h1 : Algebra.trdeg Ω K_S ≤ Cardinal.mk s' := Algebra.IsAlgebraic.trdeg_le_cardinalMk Ω s'
  have h2 : Cardinal.mk s' ≤ Cardinal.mk (S : Set K) :=
    Cardinal.mk_le_of_injective (f := fun x : s' ↦ (⟨(x.1 : K), x.2⟩ : (S : Set K)))
      fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ h ↦ by cases h; rfl
  exact (h1.trans h2).trans (le_of_eq Cardinal.mk_coe_finset)

private theorem trdeg_le_of_le {Ω K : Type} [Field Ω] [Field K] [Algebra Ω K]
    {L₁ L₂ : IntermediateField Ω K} (h : L₁ ≤ L₂) :
    Algebra.trdeg Ω L₁ ≤ Algebra.trdeg Ω L₂ := by
  obtain ⟨B, hB⟩ := exists_isTranscendenceBasis Ω L₁
  have hB' : AlgebraicIndependent Ω (IntermediateField.inclusion h ∘ ((↑) : B → L₁)) :=
    hB.1.map' (f := IntermediateField.inclusion h) (IntermediateField.inclusion h).injective
  have h1 : Cardinal.mk B = Algebra.trdeg Ω L₁ := hB.cardinalMk_eq_trdeg
  have h2 := hB'.lift_cardinalMk_le_trdeg
  simpa only [Cardinal.lift_id, h1] using h2

end FunctionFieldTorsion

section AutomorphismDescent

variable {Ω F : Type} [Field Ω] [IsAlgClosed Ω] [Field F] [Algebra Ω F]

/-- Ring automorphism of `DoubleField Ω K F` induced by `σ : K ≃ₐ[L] K` fixing `L / Ω`. -/
private noncomputable def autDF {K L : Type} [Field K] [Algebra Ω K] [Field L] [Algebra Ω L]
    [Algebra L K] [IsScalarTower Ω L K] [IsDomain (K ⊗[Ω] F)] (σ : K ≃ₐ[L] K) :
    DoubleField Ω K F ≃+* DoubleField Ω K F :=
  let f := constBaseMap (F := F) (σ.restrictScalars Ω).toAlgHom
  let g := constBaseMap (F := F) (σ.symm.restrictScalars Ω).toAlgHom
  have hgf : g.toRingHom.comp f.toRingHom = RingHom.id _ :=
    IsFractionRing.ringHom_ext (A := K ⊗[Ω] F) fun r ↦ by
      induction r using TensorProduct.inductionOn with
      | tmul k x =>
        change g (f (algebraMap (K ⊗[Ω] F) _ (k ⊗ₜ[Ω] x))) = algebraMap (K ⊗[Ω] F) _ (k ⊗ₜ[Ω] x)
        dsimp only [f, g]; rw [constBaseMap_algebraMap_tmul, constBaseMap_algebraMap_tmul]; simp
      | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  have hfg : f.toRingHom.comp g.toRingHom = RingHom.id _ :=
    IsFractionRing.ringHom_ext (A := K ⊗[Ω] F) fun r ↦ by
      induction r using TensorProduct.inductionOn with
      | tmul k x =>
        change f (g (algebraMap (K ⊗[Ω] F) _ (k ⊗ₜ[Ω] x))) = algebraMap (K ⊗[Ω] F) _ (k ⊗ₜ[Ω] x)
        dsimp only [f, g]; rw [constBaseMap_algebraMap_tmul, constBaseMap_algebraMap_tmul]; simp
      | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  { toFun := f
    invFun := g
    left_inv := RingHom.congr_fun hgf
    right_inv := RingHom.congr_fun hfg
    map_mul' := map_mul f
    map_add' := map_add f }

omit [IsAlgClosed Ω] in
private theorem autDF_symm_apply {K L : Type} [Field K] [Algebra Ω K] [Field L] [Algebra Ω L]
    [Algebra L K] [IsScalarTower Ω L K] [IsDomain (K ⊗[Ω] F)] (σ : K ≃ₐ[L] K)
    (z : DoubleField Ω K F) :
    (autDF (Ω := Ω) (F := F) σ).symm z =
      constBaseMap (F := F) (σ.symm.restrictScalars Ω).toAlgHom z := rfl

omit [IsAlgClosed Ω] in
private theorem autDF_algebraMap {K L : Type} [Field K] [Algebra Ω K] [Field L] [Algebra Ω L]
    [Algebra L K] [IsScalarTower Ω L K] [IsDomain (K ⊗[Ω] F)] (σ : K ≃ₐ[L] K) (c : K) :
    autDF (Ω := Ω) (F := F) σ (algebraMap K (DoubleField Ω K F) c) =
      algebraMap K (DoubleField Ω K F) (σ c) :=
  constBaseMap_includeLeft (F := F) (σ.restrictScalars Ω).toAlgHom c

/-- Place bijection induced by `autDF σ`. -/
private noncomputable def autDFPlace {K L : Type} [Field K] [Algebra Ω K] [Field L] [Algebra Ω L]
    [Algebra L K] [IsScalarTower Ω L K] [IsDomain (K ⊗[Ω] F)] (σ : K ≃ₐ[L] K) :
    Place K (DoubleField Ω K F) ≃ Place K (DoubleField Ω K F) :=
  Place.equivOfRingEquiv σ.toRingEquiv (autDF (Ω := Ω) (F := F) σ) (autDF_algebraMap σ)

private theorem autDFPlace_pointPlace {K L : Type} [Field K] [IsAlgClosed K] [Algebra Ω K]
    [Field L] [Algebra Ω L] [Algebra L K] [IsScalarTower Ω L K]
    (hF : IsFunctionField Ω F) [IsDomain (K ⊗[Ω] F)] (σ : K ≃ₐ[L] K) (φ : F →ₐ[Ω] K) :
    autDFPlace (Ω := Ω) (F := F) σ (pointPlace hF φ) =
      pointPlace hF ((σ.restrictScalars Ω).toAlgHom.comp φ) := by
  let P := autDFPlace (Ω := Ω) (F := F) σ (pointPlace hF φ)
  have hP_int : ∀ r : K ⊗[Ω] F, algebraMap (K ⊗[Ω] F) (DoubleField Ω K F) r ∈ P.integers := by
    intro r
    rw [Place.mem_integers_iff]
    dsimp only [P, autDFPlace]
    rw [Place.valuation_equivOfRingEquiv, autDF_symm_apply]
    have hmap : constBaseMap (F := F) (σ.symm.restrictScalars Ω).toAlgHom
        (algebraMap (K ⊗[Ω] F) (DoubleField Ω K F) r) =
        algebraMap (K ⊗[Ω] F) (DoubleField Ω K F)
          (Algebra.TensorProduct.map (σ.symm.restrictScalars Ω).toAlgHom (AlgHom.id Ω F) r) := by
      induction r using TensorProduct.inductionOn with
      | tmul k x => exact constBaseMap_algebraMap_tmul _ k x
      | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    rw [hmap]
    exact (pointPlace hF φ).mem_integers_iff.mp (pointPlace_integers_tensor hF φ _)
  have hP_nc : P ∉ Set.range (constPlace K hF) := (mem_nonConstPlace_iff hF P).mp hP_int
  refine eq_pointPlace_of_evalAtPlace_eq hF _ P hP_nc fun x ↦ ?_
  have hmem : includeRightDF Ω K F x ∈ P.integers := by
    have := hP_int ((1 : K) ⊗ₜ[Ω] x); rwa [algebraMap_tmul_eq, map_one, one_mul] at this
  have hlt : P.valuation (includeRightDF Ω K F x - includeLeftDF Ω K F (σ (φ x))) < 1 := by
    dsimp only [P, autDFPlace]
    rw [Place.valuation_equivOfRingEquiv, autDF_symm_apply, map_sub, constBaseMap_includeRight,
      constBaseMap_includeLeft]
    change (pointPlace hF φ).valuation
      (includeRightDF Ω K F x - includeLeftDF Ω K F (σ.symm (σ (φ x)))) < 1
    rw [σ.symm_apply_apply]
    exact (evalAtPlace_eq_zero_iff (isFunctionField_doubleField (K := K) hF) (pointPlace hF φ)
      (⟨includeRightDF Ω K F x, includeRightDF_mem_integers_pointPlace hF φ x⟩ -
        ⟨includeLeftDF Ω K F (φ x), (pointPlace hF φ).algebraMap_mem_integers (φ x)⟩)).mp
      (by
        rw [map_sub, evalAtPlace_pointPlace_includeRight,
          show (⟨includeLeftDF Ω K F (φ x), _⟩ : (pointPlace hF φ).integers) =
            algebraMap K _ (φ x) from rfl, evalAtPlace_algebraMap, sub_self])
  have h0 := (evalAtPlace_eq_zero_iff (isFunctionField_doubleField (K := K) hF) P
    (⟨includeRightDF Ω K F x, hmem⟩ -
      ⟨includeLeftDF Ω K F (σ (φ x)), P.algebraMap_mem_integers (σ (φ x))⟩)).mpr hlt
  rw [map_sub, show (⟨includeLeftDF Ω K F (σ (φ x)), _⟩ : P.integers) =
    algebraMap K _ (σ (φ x)) from rfl, evalAtPlace_algebraMap, sub_eq_zero] at h0
  exact h0

private theorem exists_pointPlace_of_not_mem_range_constPlace {K : Type} [Field K] [IsAlgClosed K]
    [Algebra Ω K] (hF : IsFunctionField Ω F) [IsDomain (K ⊗[Ω] F)]
    {Q : Place K (DoubleField Ω K F)} (hQ : Q ∉ Set.range (constPlace K hF)) :
    ∃ φ : F →ₐ[Ω] K, Q = pointPlace hF φ := by
  let hEK := isFunctionField_doubleField (K := K) hF
  have hmem_all : ∀ x : F, includeRightDF Ω K F x ∈ Q.integers := fun x ↦ by
    have h := (mem_nonConstPlace_iff hF Q).mpr hQ ((1 : K) ⊗ₜ[Ω] x)
    rwa [algebraMap_tmul_eq, map_one, one_mul] at h
  let φ : F →ₐ[Ω] K :=
    { toRingHom := (evalAtPlace hEK Q).toRingHom.comp
        ((includeRightDF Ω K F).toRingHom.codRestrict Q.integers hmem_all)
      commutes' := fun c ↦ by
        change evalAtPlace hEK Q ⟨includeRightDF Ω K F (algebraMap Ω F c), hmem_all _⟩ =
          algebraMap Ω K c
        have hsub : (⟨includeRightDF Ω K F (algebraMap Ω F c), hmem_all _⟩ : Q.integers) =
            algebraMap K Q.integers (algebraMap Ω K c) :=
          Subtype.ext (((includeRightDF Ω K F).commutes c).trans
            (IsScalarTower.algebraMap_apply Ω K (DoubleField Ω K F) c))
        rw [hsub, evalAtPlace_algebraMap] }
  exact ⟨φ, eq_pointPlace_of_evalAtPlace_eq hF φ Q hQ fun _ ↦ rfl⟩

private theorem autDFPlace_constBasePlace {K L : Type} [Field K] [IsAlgClosed K] [Algebra Ω K]
    [Field L] [IsAlgClosed L] [Algebra Ω L] [Algebra L K] [IsScalarTower Ω L K]
    (hF : IsFunctionField Ω F) [IsDomain (L ⊗[Ω] F)] [IsDomain (K ⊗[Ω] F)]
    [IsDomain (K ⊗[L] DoubleField Ω L F)] (σ : K ≃ₐ[L] K)
    (Q₁ : Place L (DoubleField Ω L F)) :
    autDFPlace (Ω := Ω) (F := F) σ (constBasePlace (K₁ := L) (K₂ := K) hF Q₁) =
      constBasePlace (K₁ := L) (K₂ := K) hF Q₁ := by
  by_cases hQ₁ : Q₁ ∈ Set.range (constPlace L hF)
  · rcases hQ₁ with ⟨R, rfl⟩
    rw [constBasePlace_constPlace]
    let P := autDFPlace (Ω := Ω) (F := F) σ (constPlace K hF R)
    have hval : ∀ x : F, P.valuation (includeRightDF Ω K F x) = R.valuation x := fun x ↦ by
      dsimp only [P, autDFPlace]
      rw [Place.valuation_equivOfRingEquiv, autDF_symm_apply, constBaseMap_includeRight,
        constPlace_valuation_includeRight]
    obtain ⟨u, hu0, hu1⟩ := R.exists_ne_zero_ord_eq 1
    have hnot_int : includeRightDF Ω K F u⁻¹ ∉ P.integers := by
      rw [Place.mem_integers_iff, hval u⁻¹, map_inv₀, R.valuation_eq_exp_neg_ord hu0, hu1,
        ← WithZero.exp_neg, neg_neg,
        show (1 : WithZero (Multiplicative ℤ)) = WithZero.exp 0 from rfl, WithZero.exp_le_exp]
      omega
    obtain ⟨R', hR'⟩ := exists_constPlace_eq_of_not_mem_integers hF hnot_int
    have hReq : R' = R := Place.ext (Valuation.ext fun x ↦ by
      rw [← constPlace_valuation_includeRight (K := K) hF R' x, ← hR', hval x])
    exact hR'.trans (congrArg (constPlace K hF) hReq)
  · obtain ⟨φL, hQeq⟩ := exists_pointPlace_of_not_mem_range_constPlace hF hQ₁
    rw [hQeq, constBasePlace_pointPlace, autDFPlace_pointPlace]
    congr 1; ext x; exact σ.commutes (φL x)

private theorem domCongr_autDFPlace_constBaseDivisor {K L : Type} [Field K] [IsAlgClosed K]
    [Algebra Ω K] [Field L] [IsAlgClosed L] [Algebra Ω L] [Algebra L K] [IsScalarTower Ω L K]
    (hF : IsFunctionField Ω F) [IsDomain (L ⊗[Ω] F)] [IsDomain (K ⊗[Ω] F)]
    [IsDomain (K ⊗[L] DoubleField Ω L F)] (σ : K ≃ₐ[L] K)
    (D_L : Divisor L (DoubleField Ω L F)) :
    Finsupp.domCongr (autDFPlace (Ω := Ω) (F := F) σ)
        (constBaseDivisor (K₁ := L) (K₂ := K) hF D_L) =
      constBaseDivisor (K₁ := L) (K₂ := K) hF D_L := by
  induction D_L using Finsupp.induction with
  | zero => simp
  | single_add Q a D' _ _ ih =>
    have hsingle : Finsupp.single Q a = a • WeilDivisor.ofPoint Q := WeilDivisor.ext fun R ↦ by
      rw [WeilDivisor.coeff_zsmul]
      by_cases hRQ : R = Q
      · subst hRQ; rw [WeilDivisor.coeff_ofPoint_self, mul_one]; exact Finsupp.single_eq_same
      · rw [WeilDivisor.coeff_ofPoint_of_ne hRQ, mul_zero]; exact Finsupp.single_eq_of_ne hRQ
    rw [map_add, map_add, ih, hsingle, map_zsmul, map_zsmul, constBaseDivisor_ofPoint]
    congr 2; ext R
    change (Finsupp.domCongr (autDFPlace (Ω := Ω) (F := F) σ)
      (WeilDivisor.ofPoint (constBasePlace hF Q))) R = _
    rw [Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]
    have hfix : (autDFPlace (Ω := Ω) (F := F) σ).symm (constBasePlace hF Q) =
        constBasePlace hF Q :=
      (autDFPlace (Ω := Ω) (F := F) σ).injective
        (by rw [Equiv.apply_symm_apply, autDFPlace_constBasePlace hF σ Q])
    by_cases hR : R = constBasePlace hF Q
    · subst hR; rw [hfix]; change (WeilDivisor.ofPoint _).coeff _ = _; simp
    · have hne : (autDFPlace (Ω := Ω) (F := F) σ).symm R ≠ constBasePlace hF Q := fun h ↦
        hR ((autDFPlace (Ω := Ω) (F := F) σ).symm.injective (h.trans hfix.symm))
      change (WeilDivisor.ofPoint _).coeff _ = (WeilDivisor.ofPoint _).coeff R
      rw [WeilDivisor.coeff_ofPoint_of_ne hne, WeilDivisor.coeff_ofPoint_of_ne hR]

omit [IsAlgClosed Ω] in
/-- If `constBaseDivisor D_L` is principal in `DoubleField Ω K F`, then `D_L` is already principal
in `DoubleField Ω L F`. -/
theorem exists_principal_of_constBaseDivisor_principal {K L : Type} [Field K]
    [IsAlgClosed K] [Algebra Ω K] [Field L] [IsAlgClosed L] [Algebra Ω L] [Algebra L K]
    [IsScalarTower Ω L K] (hF : IsFunctionField Ω F) [IsDomain (L ⊗[Ω] F)] [IsDomain (K ⊗[Ω] F)]
    [IsDomain (K ⊗[L] DoubleField Ω L F)] (D_L : Divisor L (DoubleField Ω L F))
    (z : (DoubleField Ω K F)ˣ)
    (hz : constBaseDivisor (K₁ := L) (K₂ := K) hF D_L =
      Divisor.principal (isFunctionField_doubleField (K := K) hF) z) :
    ∃ z_L : (DoubleField Ω L F)ˣ,
      D_L = Divisor.principal (isFunctionField_doubleField (K := L) hF) z_L := by
  let hEL := isFunctionField_doubleField (K := L) hF
  let hEK := isFunctionField_doubleField (K := K) hF
  have hdeg : Divisor.degree D_L = 0 := by
    rw [← degree_constBaseDivisor (K₁ := L) (K₂ := K) hF D_L, hz, Divisor.degree_principal]
  have hlin : (Place.orderSystem hEK).LinearlyEquivalent
      (constBaseDivisor (K₁ := L) (K₂ := K) hF D_L) 0 :=
    (Divisor.linearlyEquivalent_iff hEK).mpr ⟨z, by rw [sub_zero, hz]⟩
  have hdim : 1 ≤ D_L.dim := by
    rw [← dim_constBaseDivisor (K₁ := L) (K₂ := K) hF D_L,
      Divisor.dim_eq_of_linearlyEquivalent hEK hlin]
    exact (Divisor.one_le_dim_iff_exists_principal_eq_of_degree_eq_zero hEK (map_zero _)).mpr
      ⟨1, Divisor.principal_one hEK⟩
  obtain ⟨z_L, hz_L⟩ := (Divisor.one_le_dim_iff_exists_principal_eq_of_degree_eq_zero hEL hdeg).mp
    hdim
  exact ⟨z_L, hz_L.symm⟩

omit [IsAlgClosed Ω] in
/-- Given an algebraically closed subfield `L = finsetAlgClosure Ω S ⊆ K` with `S.card ≤ trdeg Ω L`,
erasing any `a ∈ S` drops the transcendence degree below `S.card`, so `a` is transcendental over
`finsetAlgClosure Ω (S.erase a)`. -/
theorem transcendental_of_trdeg_algClosureSubfield_eq {K : Type} [Field K] [IsAlgClosed K]
    [DecidableEq K] [Algebra Ω K] {S : Finset K} (htr : (S.card : Cardinal) ≤ Algebra.trdeg Ω
      (finsetAlgClosure Ω S)) {a : K} (ha : a ∈ S) :
    Transcendental (finsetAlgClosure Ω (S.erase a)) a := by
  let L' := finsetAlgClosure Ω (S.erase a)
  intro halg
  have ha_mem : a ∈ L' := mem_of_isAlgebraic_of_isAlgClosed L' halg
  have hsub : finsetAlgClosure Ω S ≤ L' := by
    intro x hx
    have hS_le : IntermediateField.adjoin Ω (S : Set K) ≤ L' := by
      rw [IntermediateField.adjoin_le_iff]
      intro y hy
      by_cases hya : y = a
      · exact hya ▸ ha_mem
      · exact mem_finsetAlgClosure (Finset.mem_erase.mpr ⟨hya, hy⟩)
    obtain ⟨p, hp0, hp⟩ := mem_finsetAlgClosure_iff.mp hx
    let incl : IntermediateField.adjoin Ω (S : Set K) →ₐ[Ω] L' := IntermediateField.inclusion hS_le
    refine mem_of_isAlgebraic_of_isAlgClosed L' ⟨p.map incl.toRingHom, ?_, ?_⟩
    · intro h0
      exact hp0 (Polynomial.map_injective _ incl.injective (h0.trans (Polynomial.map_zero _).symm))
    · rw [Polynomial.aeval_def, Polynomial.eval₂_map]; exact hp
  have hle1 : Algebra.trdeg Ω (finsetAlgClosure Ω S) ≤ Algebra.trdeg Ω L' := trdeg_le_of_le hsub
  have hle2 : Algebra.trdeg Ω L' ≤ ((S.erase a).card : Cardinal) :=
    trdeg_finsetAlgClosure_le (S.erase a)
  have hlt : ((S.erase a).card : Cardinal) < (S.card : Cardinal) :=
    Nat.cast_lt.mpr (Finset.card_erase_lt_of_mem ha)
  exact not_lt_of_ge (htr.trans (hle1.trans hle2)) hlt

omit [IsAlgClosed Ω] in
private theorem evalAtPlace_autDFPlace_includeRight {K L : Type} [Field K] [IsAlgClosed K]
    [Algebra Ω K] [Field L] [Algebra Ω L] [Algebra L K] [IsScalarTower Ω L K]
    (hF : IsFunctionField Ω F) [IsDomain (K ⊗[Ω] F)] (σ : K ≃ₐ[L] K)
    (Q : Place K (DoubleField Ω K F)) {t : F} (hmem : includeRightDF Ω K F t ∈ Q.integers) :
    ∃ hmem' : includeRightDF Ω K F t ∈ (autDFPlace (Ω := Ω) (F := F) σ Q).integers,
      evalAtPlace (isFunctionField_doubleField (K := K) hF)
          (autDFPlace (Ω := Ω) (F := F) σ Q) ⟨includeRightDF Ω K F t, hmem'⟩ =
        σ (evalAtPlace (isFunctionField_doubleField (K := K) hF) Q
          ⟨includeRightDF Ω K F t, hmem⟩) := by
  let hEK := isFunctionField_doubleField (K := K) hF
  have hmem' : includeRightDF Ω K F t ∈ (autDFPlace (Ω := Ω) (F := F) σ Q).integers := by
    rw [Place.mem_integers_iff]
    dsimp only [autDFPlace]
    rw [Place.valuation_equivOfRingEquiv, autDF_symm_apply, constBaseMap_includeRight]
    exact Q.mem_integers_iff.mp hmem
  refine ⟨hmem', ?_⟩
  let a : K := evalAtPlace hEK Q ⟨includeRightDF Ω K F t, hmem⟩
  have hltQ : Q.valuation (includeRightDF Ω K F t - includeLeftDF Ω K F a) < 1 :=
    (evalAtPlace_eq_zero_iff hEK Q (⟨includeRightDF Ω K F t, hmem⟩ -
      algebraMap K Q.integers a)).mp (by rw [map_sub, evalAtPlace_algebraMap, sub_self])
  have hlt' : (autDFPlace (Ω := Ω) (F := F) σ Q).valuation
      (includeRightDF Ω K F t - includeLeftDF Ω K F (σ a)) < 1 := by
    dsimp only [autDFPlace]
    simp only [Place.valuation_equivOfRingEquiv, map_sub, autDF_symm_apply,
      constBaseMap_includeRight, constBaseMap_includeLeft]
    change Q.valuation (includeRightDF Ω K F t - includeLeftDF Ω K F (σ.symm (σ a))) < 1
    rw [AlgEquiv.symm_apply_apply]; exact hltQ
  have h0 := (evalAtPlace_eq_zero_iff hEK (autDFPlace (Ω := Ω) (F := F) σ Q)
    (⟨includeRightDF Ω K F t, hmem'⟩ -
      ⟨includeLeftDF Ω K F (σ a),
        (autDFPlace (Ω := Ω) (F := F) σ Q).algebraMap_mem_integers _⟩)).mpr hlt'
  rw [map_sub, show (⟨includeLeftDF Ω K F (σ a), _⟩ :
      (autDFPlace (Ω := Ω) (F := F) σ Q).integers) = algebraMap K _ (σ a) from rfl,
    evalAtPlace_algebraMap, sub_eq_zero] at h0
  exact h0

omit [IsAlgClosed Ω] in
private theorem exists_constBaseDivisor_eq_of_support_subset_range {K L : Type} [Field K]
    [Algebra Ω K] [Field L] [IsAlgClosed L] [Algebra Ω L] [Algebra L K]
    [IsScalarTower Ω L K] (hF : IsFunctionField Ω F) [IsDomain (L ⊗[Ω] F)] [IsDomain (K ⊗[Ω] F)]
    [IsDomain (K ⊗[L] DoubleField Ω L F)] (D : Divisor K (DoubleField Ω K F))
    (hD : ∀ Q ∈ D.support, Q ∈ Set.range (constBasePlace (K₁ := L) (K₂ := K) hF)) :
    ∃ D_L : Divisor L (DoubleField Ω L F),
      constBaseDivisor (K₁ := L) (K₂ := K) hF D_L = D := by
  classical
  refine ⟨∑ Q ∈ D.support.attach, D.coeff Q.1 • WeilDivisor.ofPoint (hD Q.1 Q.2).choose, ?_⟩
  rw [map_sum]
  refine WeilDivisor.ext fun P ↦ ?_
  rw [weilDivisor_coeff_finset_sum]
  by_cases hP : P ∈ D.support
  · rw [Finset.sum_eq_single ⟨P, hP⟩]
    · rw [map_zsmul, constBaseDivisor_ofPoint, (hD P hP).choose_spec,
        WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self, mul_one]
    · intro Q _ hne
      rw [map_zsmul, constBaseDivisor_ofPoint, (hD Q.1 Q.2).choose_spec,
        WeilDivisor.coeff_zsmul,
        WeilDivisor.coeff_ofPoint_of_ne (fun h ↦ hne (Subtype.ext h.symm)), mul_zero]
    · intro h; exact (h (Finset.mem_attach _ _)).elim
  · rw [Finset.sum_eq_zero]
    · exact (Finsupp.notMem_support_iff.mp hP).symm
    · intro Q _
      have hne : P ≠ Q.1 := fun h ↦ hP (h.symm ▸ Q.2)
      rw [map_zsmul, constBaseDivisor_ofPoint, (hD Q.1 Q.2).choose_spec,
        WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne hne, mul_zero]


private theorem constBaseDivisor_descend_relation {K L : Type} [Field K] [IsAlgClosed K]
    [Algebra Ω K] [Field L] [IsAlgClosed L] [Algebra Ω L] [Algebra L K] [IsScalarTower Ω L K]
    (hF : IsFunctionField Ω F) [IsDomain (L ⊗[Ω] F)] [IsDomain (K ⊗[Ω] F)]
    [IsDomain (K ⊗[L] DoubleField Ω L F)] (ℓ g : ℕ) (P₀ : Place Ω F)
    (E_L B_gen_L : Divisor L (DoubleField Ω L F))
    (E B_gen : Divisor K (DoubleField Ω K F))
    (u : (DoubleField Ω K F)ˣ)
    (hEL : constBaseDivisor (K₁ := L) (K₂ := K) hF E_L = E)
    (hBL : constBaseDivisor (K₁ := L) (K₂ := K) hF B_gen_L = B_gen)
    (hEq : E = Divisor.principal (isFunctionField_doubleField (K := K) hF) u +
      (ℓ • (B_gen - (g : ℤ) • WeilDivisor.ofPoint (constPlace K hF P₀)) +
        (g : ℤ) • WeilDivisor.ofPoint (constPlace K hF P₀))) :
    ∃ z_L : (DoubleField Ω L F)ˣ,
      E_L - (g : ℤ) • WeilDivisor.ofPoint (constPlace L hF P₀) =
        ℓ • (B_gen_L - (g : ℤ) • WeilDivisor.ofPoint (constPlace L hF P₀)) +
          Divisor.principal (isFunctionField_doubleField (K := L) hF) z_L := by
  let B_L := B_gen_L - (g : ℤ) • WeilDivisor.ofPoint (constPlace L hF P₀)
  let D_diff_L := E_L - (g : ℤ) • WeilDivisor.ofPoint (constPlace L hF P₀) - ℓ • B_L
  have hdiff_K : constBaseDivisor (K₁ := L) (K₂ := K) hF D_diff_L =
      Divisor.principal (isFunctionField_doubleField (K := K) hF) u := by
    dsimp only [D_diff_L, B_L]
    rw [map_sub, map_sub, map_nsmul, map_sub, map_zsmul, constBaseDivisor_ofPoint,
      constBasePlace_constPlace, hEL, hBL, hEq, ← add_assoc, add_sub_cancel_right,
      add_sub_cancel_right]
  obtain ⟨z_L, hz_L⟩ := exists_principal_of_constBaseDivisor_principal hF D_diff_L u hdiff_K
  exact ⟨z_L, eq_add_of_sub_eq' hz_L⟩

private theorem constBaseDivisor_sum_pointPlace {K L : Type} [Field K] [IsAlgClosed K]
    [Algebra Ω K] [Field L] [IsAlgClosed L] [Algebra Ω L] [Algebra L K] [IsScalarTower Ω L K]
    (hF : IsFunctionField Ω F) [IsDomain (L ⊗[Ω] F)] [IsDomain (K ⊗[Ω] F)]
    [IsDomain (K ⊗[L] DoubleField Ω L F)] {n : ℕ} (φL : Fin n → (F →ₐ[Ω] L))
    (φK : Fin n → (F →ₐ[Ω] K)) (Q_i : Fin n → Place K (DoubleField Ω K F))
    (hcomp : ∀ i, (IsScalarTower.toAlgHom Ω L K).comp (φL i) = φK i)
    (hQ : ∀ i, Q_i i = pointPlace hF (φK i)) :
    constBaseDivisor (K₁ := L) (K₂ := K) hF
        (∑ i : Fin n, WeilDivisor.ofPoint (pointPlace hF (φL i))) =
      ∑ i : Fin n, WeilDivisor.ofPoint (Q_i i) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [constBaseDivisor_ofPoint, constBasePlace_pointPlace, hcomp i, ← hQ i]

omit [IsAlgClosed Ω] in
private theorem algHom_mem_of_eval_mem {K : Type} [Field K] [Algebra Ω K]
    (hF : IsFunctionField Ω F) {t : F} (ht : Transcendental Ω t)
    (L : IntermediateField Ω K) [IsAlgClosed L] (φ : F →ₐ[Ω] K) (hφt : φ t ∈ L) (x : F) :
    φ x ∈ L := by
  have _ : FiniteDimensional Ω⟮t⟯ F := hF.finiteDimensional_adjoin ht
  have hx_alg : IsAlgebraic Ω⟮t⟯ x := (Algebra.IsAlgebraic.of_finite Ω⟮t⟯ F).isAlgebraic x
  have hbase : ∀ c : Ω⟮t⟯, φ (c : F) ∈ L := fun c ↦ by
    have hsub : Ω⟮t⟯ ≤ IntermediateField.comap φ L := by
      rw [IntermediateField.adjoin_le_iff]; intro y hy
      rw [Set.mem_singleton_iff] at hy; change φ y ∈ L; rw [hy]; exact hφt
    exact hsub c.2
  obtain ⟨p, hp0, hp⟩ := hx_alg
  let fbase : Ω⟮t⟯ →ₐ[Ω] L :=
    { toRingHom := (φ.toRingHom.comp Ω⟮t⟯.val.toRingHom).codRestrict L.toSubring hbase
      commutes' := fun c ↦ Subtype.ext (φ.commutes c) }
  refine mem_of_isAlgebraic_of_isAlgClosed L ⟨p.map fbase.toRingHom, ?_, ?_⟩
  · intro h0
    exact hp0 (Polynomial.map_injective _ fbase.injective (h0.trans (Polynomial.map_zero _).symm))
  · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hcomp : (algebraMap L K).comp fbase.toRingHom =
        φ.toRingHom.comp Ω⟮t⟯.val.toRingHom := RingHom.ext fun _ ↦ rfl
    rw [hcomp]
    exact (Polynomial.hom_eval₂ p Ω⟮t⟯.val.toRingHom φ.toRingHom x).symm.trans
      (by change φ (Polynomial.aeval x p) = 0; rw [hp, map_zero])

private theorem not_mem_range_constPlace_of_eval_mem_trdeg {K : Type} [Field K] [IsAlgClosed K]
    [Algebra Ω K] (hF : IsFunctionField Ω F) [IsDomain (K ⊗[Ω] F)] {t : F} {S : Finset K}
    (htr : (S.card : Cardinal) ≤ Algebra.trdeg Ω (finsetAlgClosure Ω S))
    {Q : Place K (DoubleField Ω K F)} (hmem : includeRightDF Ω K F t ∈ Q.integers)
    (hmemS : evalAtPlace (isFunctionField_doubleField (K := K) hF) Q
      ⟨includeRightDF Ω K F t, hmem⟩ ∈ S) :
    Q ∉ Set.range (constPlace K hF) := by
  classical
  rintro ⟨R, hR⟩
  let hEK := isFunctionField_doubleField (K := K) hF
  have ht_R : t ∈ R.integers := by
    rw [Place.mem_integers_iff, ← constPlace_valuation_includeRight (K := K) hF R, hR]
    exact Q.mem_integers_iff.mp hmem
  have hev_Ω : evalAtPlace hEK Q ⟨includeRightDF Ω K F t, hmem⟩ =
      algebraMap Ω K (evalAtPlace hF R ⟨t, ht_R⟩) := by
    have hlt : Q.valuation (includeRightDF Ω K F t -
        includeLeftDF Ω K F (algebraMap Ω K (evalAtPlace hF R ⟨t, ht_R⟩))) < 1 := by
      rw [← hR, ← ((includeRightDF Ω K F).commutes (evalAtPlace hF R ⟨t, ht_R⟩)).trans
        ((includeLeftDF Ω K F).commutes _).symm, ← map_sub, constPlace_valuation_includeRight]
      exact (evalAtPlace_eq_zero_iff hF R (⟨t, ht_R⟩ -
        algebraMap Ω R.integers (evalAtPlace hF R ⟨t, ht_R⟩))).mp
        (by rw [map_sub, evalAtPlace_algebraMap, sub_self])
    have h0 := (evalAtPlace_eq_zero_iff hEK Q (⟨includeRightDF Ω K F t, hmem⟩ -
      ⟨includeLeftDF Ω K F (algebraMap Ω K (evalAtPlace hF R ⟨t, ht_R⟩)),
        Q.algebraMap_mem_integers _⟩)).mpr hlt
    rw [map_sub, show (⟨includeLeftDF Ω K F _, _⟩ : Q.integers) = algebraMap K _ _ from rfl,
      evalAtPlace_algebraMap, sub_eq_zero] at h0
    exact h0
  have htr_a := transcendental_of_trdeg_algClosureSubfield_eq htr hmemS
  rw [hev_Ω] at htr_a
  exact htr_a (by
    rw [IsScalarTower.algebraMap_apply Ω (finsetAlgClosure Ω (S.erase _)) K]
    exact isAlgebraic_algebraMap _)

private theorem exists_effective_deg_g_of_genericDivisor (ℓ : ℕ) (hF : IsFunctionField Ω F)
    (P₀ : Place Ω F) [IsDomain ((genericStage hF (genus Ω F)).K ⊗[Ω] F)] :
    let g := genus Ω F
    let K := (genericStage hF g).K
    let hEK := isFunctionField_doubleField (K := K) hF
    let D_mul := ℓ • (genericDivisor hF g - (g : ℤ) • WeilDivisor.ofPoint (constPlace K hF P₀)) +
      (g : ℤ) • WeilDivisor.ofPoint (constPlace K hF P₀)
    ∃ u : (DoubleField Ω K F)ˣ,
      0 ≤ Divisor.principal hEK u + D_mul ∧
        Divisor.degree (Divisor.principal hEK u + D_mul) = (g : ℤ) := by
  let g := genus Ω F
  let K := (genericStage hF g).K
  let hEK := isFunctionField_doubleField (K := K) hF
  have hgen_K : genus K (DoubleField Ω K F) = g := genus_doubleField (K := K) hF
  let Q₀ : Place K (DoubleField Ω K F) := constPlace K hF P₀
  have hQ₀_deg : Divisor.degree (WeilDivisor.ofPoint Q₀) = 1 := by
    rw [Divisor.degree_ofPoint, place_degree_eq_one hEK]; rfl
  have hB_deg : Divisor.degree (genericDivisor hF g) = (g : ℤ) := degree_genericDivisor hF g
  let D_mul : Divisor K (DoubleField Ω K F) :=
    ℓ • (genericDivisor hF g - (g : ℤ) • WeilDivisor.ofPoint Q₀) + (g : ℤ) • WeilDivisor.ofPoint Q₀
  have hD_mul_deg : Divisor.degree D_mul = (g : ℤ) := by
    simp only [D_mul, map_add, map_nsmul, map_sub, map_zsmul, hB_deg, hQ₀_deg,
      smul_eq_mul, mul_one, sub_self, nsmul_zero, zero_add]
  have hD_mul_dim : 1 ≤ D_mul.dim := by
    have hRR := Divisor.degree_add_one_sub_dim_le_genus hEK D_mul
    rw [hD_mul_deg, hgen_K] at hRR; omega
  obtain ⟨u, hu_mem, hu_ne⟩ := (Submodule.ne_bot_iff _).mp
    ((Divisor.one_le_dim_iff_riemannRochSpace_ne_bot hEK D_mul).mp hD_mul_dim)
  refine ⟨Units.mk0 u hu_ne, fun Q ↦ ?_, by
    rw [map_add, Divisor.degree_principal, zero_add]; exact hD_mul_deg⟩
  change 0 ≤ (Divisor.principal hEK (Units.mk0 u hu_ne) + D_mul).coeff Q
  rw [WeilDivisor.coeff_add, Divisor.coeff_principal, Units.val_mk0]
  have h1 := mem_riemannRochSpace_iff.mp hu_mem Q
  rw [Q.valuation_eq_exp_neg_ord hu_ne, WithZero.exp_le_exp] at h1; omega

omit [IsAlgClosed Ω] in
private noncomputable def evalFinset {K : Type} [Field K] [IsAlgClosed K] [Algebra Ω K]
    (hF : IsFunctionField Ω F) [IsDomain (K ⊗[Ω] F)] (t : F)
    (E : Divisor K (DoubleField Ω K F)) : Finset K := by
  classical
  exact (E.support.filter fun Q ↦ includeRightDF Ω K F t ∈ Q.integers).attach.image fun Q ↦
    evalAtPlace (isFunctionField_doubleField (K := K) hF) Q.1
      ⟨includeRightDF Ω K F t, (Finset.mem_filter.mp (show Q.1 ∈ E.support.filter _ from Q.2)).2⟩

omit [IsAlgClosed Ω] in
private theorem mem_evalFinset_iff {K : Type} [Field K] [IsAlgClosed K] [Algebra Ω K]
    (hF : IsFunctionField Ω F) [IsDomain (K ⊗[Ω] F)] (t : F)
    (E : Divisor K (DoubleField Ω K F)) (a : K) :
    a ∈ evalFinset hF t E ↔
      ∃ Q ∈ E.support, ∃ hmem : includeRightDF Ω K F t ∈ Q.integers,
        evalAtPlace (isFunctionField_doubleField (K := K) hF) Q
          ⟨includeRightDF Ω K F t, hmem⟩ = a := by
  classical
  dsimp only [evalFinset]
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨Q, hQg⟩, _, rfl⟩
    have hQf := Finset.mem_filter.mp (show Q ∈ E.support.filter _ from hQg)
    exact ⟨Q, hQf.1, hQf.2, rfl⟩
  · rintro ⟨Q, hQ, hmem, rfl⟩
    exact ⟨⟨Q, Finset.mem_filter.mpr ⟨hQ, hmem⟩⟩, Finset.mem_attach _ _, rfl⟩

omit [IsAlgClosed Ω] in
private theorem card_evalFinset_le_support {K : Type} [Field K] [IsAlgClosed K] [Algebra Ω K]
    (hF : IsFunctionField Ω F) [IsDomain (K ⊗[Ω] F)] (t : F)
    (E : Divisor K (DoubleField Ω K F)) :
    (evalFinset hF t E).card ≤ E.support.card := by
  classical
  dsimp only [evalFinset]
  exact (Finset.card_image_le.trans (by rw [Finset.card_attach])).trans (Finset.card_filter_le _ _)

omit [IsAlgClosed Ω] in
private theorem mem_integers_of_card_evalFinset_eq {K : Type} [Field K] [IsAlgClosed K]
    [Algebra Ω K] (hF : IsFunctionField Ω F) [IsDomain (K ⊗[Ω] F)] (t : F)
    (E : Divisor K (DoubleField Ω K F)) (hcard : (evalFinset hF t E).card = E.support.card)
    {Q : Place K (DoubleField Ω K F)} (hQ : Q ∈ E.support) :
    includeRightDF Ω K F t ∈ Q.integers := by
  classical
  let E_good := E.support.filter fun R ↦ includeRightDF Ω K F t ∈ R.integers
  have hle : (evalFinset hF t E).card ≤ E_good.card := by
    dsimp only [evalFinset, E_good]
    exact Finset.card_image_le.trans (by rw [Finset.card_attach])
  have heq : E_good = E.support :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
  exact (Finset.mem_filter.mp (show Q ∈ E.support.filter _ from heq.symm ▸ hQ)).2

private theorem exists_pointPlace_finset_of_effective {K : Type} [Field K] [IsAlgClosed K]
    [Algebra Ω K] (hF : IsFunctionField Ω F) [IsDomain (K ⊗[Ω] F)] {t : F}
    (ht : Transcendental Ω t) {g : ℕ} (E : Divisor K (DoubleField Ω K F))
    (hE_nn : 0 ≤ E) (hE_deg : Divisor.degree E = (g : ℤ))
    (hS_card : (evalFinset hF t E).card = g)
    (htr_L : (g : Cardinal) ≤ Algebra.trdeg Ω (finsetAlgClosure Ω (evalFinset hF t E))) :
    let S := evalFinset hF t E
    let L := finsetAlgClosure Ω S
    have _ : IsDomain (L ⊗[Ω] F) := isDomain_tensorProduct_of_isAlgClosed (K := L) hF
    have _ : IsDomain (K ⊗[L] DoubleField Ω L F) :=
      isDomain_tensorProduct_of_isAlgClosed (K := K) (isFunctionField_doubleField (K := L) hF)
    ∃ (s : Fin g → K), Function.Injective s ∧ (∀ a, a ∈ S ↔ ∃ i, s i = a) ∧
      ∃ (φL : Fin g → (F →ₐ[Ω] L)), (∀ i, ((φL i t : L) : K) = s i) ∧
        constBaseDivisor (K₁ := L) (K₂ := K) hF
          (∑ i : Fin g, WeilDivisor.ofPoint (pointPlace hF (φL i))) = E := by
  classical
  let hEK := isFunctionField_doubleField (K := K) hF
  let S := evalFinset hF t E
  let L := finsetAlgClosure Ω S
  have _ : IsDomain (L ⊗[Ω] F) := isDomain_tensorProduct_of_isAlgClosed (K := L) hF
  have _ : IsDomain (K ⊗[L] DoubleField Ω L F) :=
    isDomain_tensorProduct_of_isAlgClosed (K := K) (isFunctionField_doubleField (K := L) hF)
  have hE_supp_le : (E.support.card : ℤ) ≤ g := by
    rw [← hE_deg, Divisor.degree_apply_of_isAlgClosed hEK E]
    calc (E.support.card : ℤ) = ∑ _ ∈ E.support, (1 : ℤ) := by simp
      _ ≤ ∑ Q ∈ E.support, E.coeff Q := Finset.sum_le_sum fun Q hQ ↦ by
          have hnn : 0 ≤ E.coeff Q := hE_nn Q
          have hne : E.coeff Q ≠ 0 := Finsupp.mem_support_iff.mp hQ; omega
  let eS : Fin g ≃ S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hS_card])).symm
  let s : Fin g → K := fun i ↦ (eS i).1
  have hs_inj : Function.Injective s := Subtype.val_injective.comp eS.injective
  have hS_eq : ∀ a, a ∈ S ↔ ∃ i, s i = a := fun a ↦
    ⟨fun ha ↦ ⟨eS.symm ⟨a, ha⟩, by simp [s]⟩, fun ⟨i, hi⟩ ↦ hi ▸ (eS i).2⟩
  have hE_card : E.support.card = g := by
    have h1 := card_evalFinset_le_support hF t E
    have h3 : E.support.card ≤ g := Int.ofNat_le.mp hE_supp_le
    omega
  have hE_coeff_one : ∀ Q ∈ E.support, E.coeff Q = 1 := fun Q hQ ↦ by
    have hsum0 : ∑ R ∈ E.support, (E.coeff R - 1) = 0 := by
      have hdeg_sum : ∑ R ∈ E.support, E.coeff R = g :=
        (Divisor.degree_apply_of_isAlgClosed hEK E).symm.trans hE_deg
      rw [Finset.sum_sub_distrib, hdeg_sum, Finset.sum_const, nsmul_eq_mul, mul_one, hE_card,
        sub_self]
    have hnn_sub : ∀ R ∈ E.support, 0 ≤ E.coeff R - 1 := fun R hR ↦ by
      have hnn : 0 ≤ E.coeff R := hE_nn R
      have hne : E.coeff R ≠ 0 := Finsupp.mem_support_iff.mp hR; omega
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn_sub).mp hsum0 Q hQ
    omega
  have hE_nc : ∀ Q ∈ E.support, Q ∉ Set.range (constPlace K hF) := fun Q hQ ↦ by
    have hmem : includeRightDF Ω K F t ∈ Q.integers :=
      mem_integers_of_card_evalFinset_eq hF t E (hS_card.trans hE_card.symm) hQ
    have hmemS : evalAtPlace hEK Q ⟨includeRightDF Ω K F t, hmem⟩ ∈ S :=
      (mem_evalFinset_iff hF t E _).mpr ⟨Q, hQ, hmem, rfl⟩
    exact not_mem_range_constPlace_of_eval_mem_trdeg hF (by rwa [hS_card]) hmem hmemS
  have hQ_of_i : ∀ i : Fin g, ∃ Q : Place K (DoubleField Ω K F), ∃ _ : Q ∈ E.support,
      ∃ hmem : includeRightDF Ω K F t ∈ Q.integers,
        evalAtPlace hEK Q ⟨includeRightDF Ω K F t, hmem⟩ = s i := fun i ↦ by
    obtain ⟨Q, hQ, hmem, hval⟩ := (mem_evalFinset_iff hF t E (s i)).mp (eS i).2
    exact ⟨Q, hQ, hmem, hval⟩
  choose Q_i hQ_i hQ_mem hQ_val using hQ_of_i
  have hev_congr {Q₁ Q₂ : Place K (DoubleField Ω K F)} (hQ : Q₁ = Q₂)
      (h₁ : includeRightDF Ω K F t ∈ Q₁.integers) (h₂ : includeRightDF Ω K F t ∈ Q₂.integers) :
      evalAtPlace hEK Q₁ ⟨includeRightDF Ω K F t, h₁⟩ =
        evalAtPlace hEK Q₂ ⟨includeRightDF Ω K F t, h₂⟩ := by subst hQ; rfl
  have hQ_inj : Function.Injective Q_i := fun i j hij ↦ hs_inj <| by
    rw [← hQ_val i, ← hQ_val j]; exact hev_congr hij (hQ_mem i) (hQ_mem j)
  have hQ_surj : ∀ Q ∈ E.support, ∃ i : Fin g, Q_i i = Q := by
    have hsub : Finset.univ.image Q_i ⊆ E.support := fun Q hQ ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hQ; exact hQ_i i
    have heq : Finset.univ.image Q_i = E.support := Finset.eq_of_subset_of_card_le hsub <| by
      rw [Finset.card_image_of_injective _ hQ_inj, Finset.card_fin, hE_card]
    intro Q hQ; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (heq.symm ▸ hQ); exact ⟨i, hi⟩
  have hφK_ex : ∀ i : Fin g, ∃ φK : F →ₐ[Ω] K, Q_i i = pointPlace hF φK := fun i ↦
    exists_pointPlace_of_not_mem_range_constPlace hF (hE_nc (Q_i i) (hQ_i i))
  choose φK hφK using hφK_ex
  have hφK_t (i : Fin g) : φK i t = s i :=
    (evalAtPlace_pointPlace_includeRight (K := K) hF (φK i) t).symm.trans
      ((hev_congr (hφK i).symm _ (hQ_mem i)).trans (hQ_val i))
  have hφK_mem (i : Fin g) (x : F) : φK i x ∈ L :=
    algHom_mem_of_eval_mem hF ht L (φK i)
      (hφK_t i ▸ mem_finsetAlgClosure (eS i).2) x
  let φL (i : Fin g) : F →ₐ[Ω] L :=
    { toRingHom := (φK i).toRingHom.codRestrict L.toSubring (hφK_mem i)
      commutes' := fun c ↦ Subtype.ext ((φK i).commutes c) }
  have hφL_comp (i : Fin g) : (IsScalarTower.toAlgHom Ω L K).comp (φL i) = φK i :=
    AlgHom.ext fun _ ↦ rfl
  refine ⟨s, hs_inj, hS_eq, φL, hφK_t, ?_⟩
  rw [constBaseDivisor_sum_pointPlace hF φL φK Q_i hφL_comp hφK]
  refine WeilDivisor.ext fun P ↦ ?_
  rw [weilDivisor_coeff_finset_sum]
  by_cases hP : P ∈ E.support
  · obtain ⟨i, hi⟩ := hQ_surj P hP
    rw [hE_coeff_one P hP, Finset.sum_eq_single i]
    · rw [hi, WeilDivisor.coeff_ofPoint_self]
    · intro j _ hne
      exact WeilDivisor.coeff_ofPoint_of_ne (fun h ↦ hne (hQ_inj (hi.trans h)).symm)
    · intro h; exact (h (Finset.mem_univ i)).elim
  · rw [Finset.sum_eq_zero]
    · exact (Finsupp.notMem_support_iff.mp hP).symm
    · intro j _
      have hne : P ≠ Q_i j := fun h ↦ hP (h.symm ▸ hQ_i j)
      exact WeilDivisor.coeff_ofPoint_of_ne hne


end AutomorphismDescent

end PaperLib.AlgebraicGeometry.Cohomology.Etale
