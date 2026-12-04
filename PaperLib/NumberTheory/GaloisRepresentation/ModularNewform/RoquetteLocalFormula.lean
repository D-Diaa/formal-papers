module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.RoquetteResidueNorm
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.RoquetteRatInter

import TauCeti.FieldTheory.FunctionField.Frobenius
import TauCeti.FieldTheory.FunctionField.Place.Adic
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order

/-!
# General Local Graph Intersection Formula via Separating Norm Descent

Over an algebraically closed field `Ω` and algebraic function fields `M / Ω`, `F / Ω`, this module
descends `localGraphInter_principal_ratFunc` along a separating uniformizer `x` of `Q = f^* P`
avoiding the bad locus to prove the general local intersection formula on the graph `Γ_f`:

* `localGraphInter_principal`: for any finite morphism `f : F →ₐ[Ω] M`, any place `P : Place Ω M`,
  and any unit `z : (DoubleField Ω M F)ˣ` with `(graphPlace hM hF f).1.ord z = 0`,
  `localGraphInter f P (div z) + (constPlace F hM P).ord (swapDF z) = P.ord (evalAtGraph f z)`.

## References
* M. Deuring, *Arithmetische Theorie der Korrespondenzen algebraischer Funktionenkörper I*,
  J. Reine Angew. Math. **177** (1937), 161–191.
* P. Roquette, *Arithmetischer Beweis der Riemannschen Vermutung in Kongruenzfunktionenkörpern
  beliebigen Geschlechts*, J. Reine Angew. Math. **191** (1953), 199–252.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM **254**, Springer (2009).
-/

public section

open TauCeti TauCeti.AlgebraicGeometry
open scoped BigOperators IntermediateField Polynomial TensorProduct WithZero

namespace PaperLib.GaloisRepresentation.ModularNewform.RoquetteRosatiPositivity

universe u

section LocalGraphInterGeneral

variable {Ω M F : Type u} [Field Ω] [IsAlgClosed Ω] [Field M] [Field F]
  [Algebra Ω M] [Algebra Ω F]

omit [IsAlgClosed Ω] in
/-- Every element of `M ⊗[Ω] F` is a finite sum `∑ i, c_i ⊗ b_i` in a fixed `Ω`-basis `b` of `F`. -/
theorem exists_finsupp_tmul_basis {ι : Type*} (b : Module.Basis ι Ω F) (a : M ⊗[Ω] F) :
    ∃ c : ι →₀ M, a = c.sum fun i m ↦ m ⊗ₜ[Ω] b i := by
  induction a using TensorProduct.inductionOn with
  | tmul m y =>
    refine ⟨(b.repr y).mapRange (fun r ↦ algebraMap Ω M r * m) (by simp), ?_⟩
    rw [Finsupp.sum_mapRange_index (by simp)]
    conv_lhs => rw [← b.linearCombination_repr y, Finsupp.linearCombination_apply]
    rw [Finsupp.sum, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← TensorProduct.smul_tmul, Algebra.smul_def]
  | add _ _ h₁ h₂ =>
    obtain ⟨c₁, rfl⟩ := h₁
    obtain ⟨c₂, rfl⟩ := h₂
    refine ⟨c₁ + c₂, ?_⟩
    rw [Finsupp.sum_add_index' (by simp) (fun i _ _ ↦ TensorProduct.add_tmul _ _ _)]

/-- Restriction of a constant place along `doubleMapRight ι` is the constant place of the
restricted place. -/
private theorem constPlace_restrict_doubleMapRight {F₀ : Type u} [Field F₀] [Algebra Ω F₀]
    (_hM : IsFunctionField Ω M) (hF₀ : IsFunctionField Ω F₀) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F₀)] [IsDomain (M ⊗[Ω] F)]
    (ι : F₀ →ₐ[Ω] F) (Q₁ : Place Ω F) :
    let _ := ι.toRingHom.toAlgebra
    have _ : IsScalarTower Ω F₀ F := IsScalarTower.of_algebraMap_eq fun r ↦ (ι.commutes r).symm
    have _ := finiteDimensional_of_isFunctionField hF₀ hF ι
    let _ := (doubleMapRight (M := M) ι).toRingHom.toAlgebra
    have _ : IsScalarTower M (DoubleField Ω M F₀) (DoubleField Ω M F) :=
      IsScalarTower.of_algebraMap_eq fun m ↦ ((doubleMapRight (M := M) ι).commutes m).symm
    have _ := finiteDimensional_of_isFunctionField
      (isFunctionField_doubleField (K := M) hF₀) (isFunctionField_doubleField (K := M) hF)
      (doubleMapRight (M := M) ι)
    (constPlace M hF Q₁).restrict M (DoubleField Ω M F₀) =
      constPlace M hF₀ (Q₁.restrict Ω F₀) := by
  intro _ _ _ _ _ _
  let v := (constPlace M hF Q₁).restrict M (DoubleField Ω M F₀)
  let Q₀ := Q₁.restrict Ω F₀
  obtain ⟨π₀, hπ₀⟩ := Place.exists_isUniformizer Q₀
  have hπ₀_ord : Q₀.ord π₀ = 1 := Q₀.isUniformizer_iff_ord_eq_one.mp hπ₀
  have _hπ₀_ne : π₀ ≠ 0 := fun h0 ↦ by rw [h0, Q₀.ord_zero] at hπ₀_ord; omega
  have hinv_not : π₀⁻¹ ∉ Q₀.integers := by
    rw [Q₀.mem_integers_iff_ord_nonneg, Q₀.ord_inv]; omega
  have hnot_v : includeRightDF Ω M F₀ π₀⁻¹ ∉ v.integers := fun hmem ↦ by
    have h1 := (Place.mem_integers_restrict_iff (k := M) (F := DoubleField Ω M F₀)
      (constPlace M hF Q₁) (includeRightDF Ω M F₀ π₀⁻¹)).mp hmem
    change doubleMapRight (M := M) ι (includeRightDF Ω M F₀ π₀⁻¹) ∈ (constPlace M hF Q₁).integers
      at h1
    rw [doubleMapRight_includeRight, Place.mem_integers_iff, constPlace_valuation_includeRight,
      ← Place.mem_integers_iff] at h1
    exact hinv_not ((Place.mem_integers_restrict_iff (k := Ω) (F := F₀) Q₁ π₀⁻¹).mpr h1)
  obtain ⟨Q', hQ'⟩ := exists_constPlace_eq_of_not_mem_integers hF₀ hnot_v
  have hQ'_eq : Q' = Q₀ := by
    refine Place.eq_of_integers_le fun x hx ↦ ?_
    have h1 : includeRightDF Ω M F₀ x ∈ (constPlace M hF₀ Q').integers := by
      rw [Place.mem_integers_iff, constPlace_valuation_includeRight]
      exact Q'.mem_integers_iff.mp hx
    rw [← hQ'] at h1
    have h2 := (Place.mem_integers_restrict_iff (k := M) (F := DoubleField Ω M F₀)
      (constPlace M hF Q₁) (includeRightDF Ω M F₀ x)).mp h1
    change doubleMapRight (M := M) ι (includeRightDF Ω M F₀ x) ∈ (constPlace M hF Q₁).integers
      at h2
    rw [doubleMapRight_includeRight, Place.mem_integers_iff, constPlace_valuation_includeRight,
      ← Place.mem_integers_iff] at h2
    exact (Place.mem_integers_restrict_iff (k := Ω) (F := F₀) Q₁ x).mpr h2
  exact hQ'.trans (congrArg (constPlace M hF₀) hQ'_eq)

/-- Over `RatFunc Ω`, `1 ⊗ X - f₀ X ⊗ 1` has order `1` at `Γ_{f₀}`. -/
private theorem graphPlace_ratFunc_ord_sub_X_eq_one (hM : IsFunctionField Ω M)
    [IsDomain (M ⊗[Ω] RatFunc Ω)] (f₀ : RatFunc Ω →ₐ[Ω] M) :
    (graphPlace hM (IsFunctionField.ratFunc Ω) f₀).1.ord
      (includeRightDF Ω M (RatFunc Ω) RatFunc.X -
        includeLeftDF Ω M (RatFunc Ω) (f₀ RatFunc.X)) = 1 := by
  rw [graphPlace_ratFunc_eq hM f₀]
  let e := doubleFieldRatFuncEquiv (Ω := Ω) (M := M)
  let p : M[X] := Polynomial.X - Polynomial.C (f₀ RatFunc.X)
  have hp : Irreducible p := Polynomial.irreducible_X_sub_C (f₀ RatFunc.X)
  rw [show Place.mapEquiv e.symm (Place.adicOfIrreducible hp) =
    (Place.adicOfIrreducible hp).map e.symm from Place.mapEquiv_apply e.symm _,
    Place.ord_map, AlgEquiv.symm_symm, map_sub, doubleFieldRatFuncEquiv_includeRight_X,
    show e (includeLeftDF Ω M (RatFunc Ω) (f₀ RatFunc.X)) = RatFunc.C (f₀ RatFunc.X) from
      e.commutes (f₀ RatFunc.X),
    ← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub,
    Place.ord_adicOfIrreducible_algebraMap_irreducible hp hp, ite_eq_left Associated.rfl]

omit [IsAlgClosed Ω] in
/-- Given a separating uniformizer `x` of `Q = f^* P`, `doubleMapRight ι` is a finite separable
extension of double function fields. -/
private theorem isSeparable_doubleMapRight_of_separating (_hM : IsFunctionField Ω M)
    (hF : IsFunctionField Ω F) [IsDomain (M ⊗[Ω] F)] [IsDomain (M ⊗[Ω] RatFunc Ω)]
    {x : F} (hx_tr : Transcendental Ω x) [Algebra.IsSeparable Ω⟮x⟯ F] :
    let ι : RatFunc Ω →ₐ[Ω] F := IsFractionRing.liftAlgHom (g := Polynomial.aeval x)
      ((injective_iff_map_eq_zero _).mpr (transcendental_iff.mp hx_tr))
    let _ := (doubleMapRight (M := M) ι).toRingHom.toAlgebra
    Algebra.IsSeparable (DoubleField Ω M (RatFunc Ω)) (DoubleField Ω M F) := by
  let hRF := IsFunctionField.ratFunc Ω
  let ι : RatFunc Ω →ₐ[Ω] F := IsFractionRing.liftAlgHom (g := Polynomial.aeval x)
    ((injective_iff_map_eq_zero _).mpr (transcendental_iff.mp hx_tr))
  have hιX : ι RatFunc.X = x := by
    change IsFractionRing.liftAlgHom _ (algebraMap (Polynomial Ω) (RatFunc Ω) Polynomial.X) = x
    rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]; simp
  let α : DoubleField Ω M (RatFunc Ω) →ₐ[M] DoubleField Ω M F := doubleMapRight (M := M) ι
  let _ := ι.toRingHom.toAlgebra
  have _ : IsScalarTower Ω (RatFunc Ω) F :=
    IsScalarTower.of_algebraMap_eq fun r ↦ (ι.commutes r).symm
  have _ := finiteDimensional_of_isFunctionField hRF hF ι
  let _ := α.toRingHom.toAlgebra
  have _ : IsScalarTower M (DoubleField Ω M (RatFunc Ω)) (DoubleField Ω M F) :=
    IsScalarTower.of_algebraMap_eq fun m ↦ (α.commutes m).symm
  have _ := finiteDimensional_of_isFunctionField (isFunctionField_doubleField hRF)
    (isFunctionField_doubleField hF) α
  have hsep_ι : Algebra.IsSeparable (RatFunc Ω) F := by
    have hfr : ι.fieldRange = Ω⟮x⟯ := by
      apply le_antisymm
      · rintro _ ⟨q, rfl⟩
        obtain ⟨p₁, p₂, _, rfl⟩ := IsFractionRing.div_surjective (A := Polynomial Ω) q
        rw [map_div₀]
        have hp : ∀ r : Polynomial Ω, ι (algebraMap (Polynomial Ω) (RatFunc Ω) r) ∈ Ω⟮x⟯ :=
          fun r ↦ by
            change IsFractionRing.liftAlgHom _ _ ∈ _
            rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
            induction r using Polynomial.induction_on' with
            | add _ _ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
            | monomial d s =>
              rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
              simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_C,
                Polynomial.aeval_X]
              exact mul_mem (IntermediateField.algebraMap_mem _ s)
                (pow_mem (IntermediateField.mem_adjoin_simple_self _ x) d)
        exact div_mem (hp p₁) (hp p₂)
      · rw [IntermediateField.adjoin_le_iff]; rintro _ rfl; exact ⟨RatFunc.X, hιX⟩
    let eRF : RatFunc Ω ≃ₐ[Ω] Ω⟮x⟯ :=
      (AlgEquiv.ofInjectiveField ι).trans (IntermediateField.equivOfEq hfr)
    exact Algebra.IsSeparable.of_equiv_equiv eRF.symm.toRingEquiv (RingEquiv.refl F)
      (RingHom.ext fun u ↦ by
        obtain ⟨q, rfl⟩ := eRF.surjective u
        simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom, RingEquiv.refl_apply,
          AlgEquiv.coe_toRingEquiv, AlgEquiv.symm_apply_apply]; rfl)
  obtain ⟨y, hy⟩ := Field.exists_primitive_element (RatFunc Ω) F
  let Ky := (DoubleField Ω M (RatFunc Ω))⟮includeRightDF Ω M F y⟯
  have hgen : Ky = ⊤ := by
    have hright : ∀ u : F, includeRightDF Ω M F u ∈ Ky := by
      let L : IntermediateField (RatFunc Ω) F :=
        { carrier := {u : F | includeRightDF Ω M F u ∈ Ky}
          add_mem' := fun h₁ h₂ ↦ by simp only [Set.mem_ofPred_eq, map_add]; exact add_mem h₁ h₂
          zero_mem' := by simp
          mul_mem' := fun h₁ h₂ ↦ by simp only [Set.mem_ofPred_eq, map_mul]; exact mul_mem h₁ h₂
          one_mem' := by simp
          inv_mem' := fun _ h₁ ↦ by simp only [Set.mem_ofPred_eq, map_inv₀]; exact inv_mem h₁
          algebraMap_mem' := fun q ↦ by
            change includeRightDF Ω M F (ι q) ∈ Ky
            rw [← doubleMapRight_includeRight (M := M) ι q]
            exact IntermediateField.algebraMap_mem Ky (includeRightDF Ω M (RatFunc Ω) q) }
      have hle : (RatFunc Ω)⟮y⟯ ≤ L := by
        rw [IntermediateField.adjoin_le_iff]; rintro _ rfl
        exact IntermediateField.mem_adjoin_simple_self _ _
      exact fun u ↦ hle (hy ▸ trivial)
    rw [eq_top_iff]; intro u _
    have hsub : ∀ r : M ⊗[Ω] F, algebraMap (M ⊗[Ω] F) (DoubleField Ω M F) r ∈ Ky := fun r ↦ by
      induction r using TensorProduct.inductionOn with
      | tmul m u =>
        rw [algebraMap_tmul_eq]
        have hm : algebraMap M (DoubleField Ω M F) m ∈ Ky := by
          rw [← α.commutes m]
          exact IntermediateField.algebraMap_mem _ (algebraMap M (DoubleField Ω M (RatFunc Ω)) m)
        exact mul_mem hm (hright u)
      | add _ _ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
    obtain ⟨r₁, r₂, _, rfl⟩ := IsFractionRing.div_surjective (A := M ⊗[Ω] F) u
    exact div_mem (hsub r₁) (hsub r₂)
  have hmin : Polynomial.Separable (minpoly (RatFunc Ω) y) := Algebra.IsSeparable.isSeparable _ y
  have hy_sep : IsSeparable (DoubleField Ω M (RatFunc Ω)) (includeRightDF Ω M F y) :=
    (hmin.map (f := (includeRightDF Ω M (RatFunc Ω)).toRingHom)).of_dvd <| minpoly.dvd _ _ <| by
      have h1 := congrArg (includeRightDF Ω M F) (minpoly.aeval (RatFunc Ω) y)
      rw [map_zero] at h1
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← h1]
      have hcomm : α.toRingHom.comp (includeRightDF Ω M (RatFunc Ω)).toRingHom =
          (includeRightDF Ω M F).toRingHom.comp (algebraMap (RatFunc Ω) F) :=
        RingHom.ext fun q ↦ doubleMapRight_includeRight (M := M) ι q
      change Polynomial.eval₂ (α.toRingHom.comp (includeRightDF Ω M (RatFunc Ω)).toRingHom)
        (includeRightDF Ω M F y) (minpoly (RatFunc Ω) y) = _
      rw [hcomm]
      exact (Polynomial.hom_eval₂ (minpoly (RatFunc Ω) y) (algebraMap (RatFunc Ω) F)
        (includeRightDF Ω M F).toRingHom y).symm
  rw [← separableClosure.eq_top_iff, eq_top_iff, ← hgen, IntermediateField.adjoin_le_iff]
  rintro _ rfl; exact hy_sep

/-- Restriction of `graphPlace hM hF f` along `doubleMapRight ι` equals `graphPlace hM hRF (f ∘ ι)`,
with ramification index `1` when `ι X` is separating. -/
private theorem graphPlace_restrict_doubleMapRight (hM : IsFunctionField Ω M)
    (hF : IsFunctionField Ω F) [IsDomain (M ⊗[Ω] F)] [IsDomain (M ⊗[Ω] RatFunc Ω)]
    (f : F →ₐ[Ω] M) (ι : RatFunc Ω →ₐ[Ω] F)
    [Algebra (DoubleField Ω M (RatFunc Ω)) (DoubleField Ω M F)]
    [IsScalarTower M (DoubleField Ω M (RatFunc Ω)) (DoubleField Ω M F)]
    [FiniteDimensional (DoubleField Ω M (RatFunc Ω)) (DoubleField Ω M F)]
    (hα : ∀ z, algebraMap (DoubleField Ω M (RatFunc Ω)) (DoubleField Ω M F) z =
      doubleMapRight (M := M) ι z)
    {x : F} (hιX : ι RatFunc.X = x) (hx_tr : Transcendental Ω x) [Algebra.IsSeparable Ω⟮x⟯ F] :
    (graphPlace hM hF f).1.restrict M (DoubleField Ω M (RatFunc Ω)) =
      (graphPlace hM (IsFunctionField.ratFunc Ω) (f.comp ι)).1 ∧
    Place.ramificationIdx (DoubleField Ω M (RatFunc Ω)) (graphPlace hM hF f).1 = 1 := by
  let hRF := IsFunctionField.ratFunc Ω
  let f₀ : RatFunc Ω →ₐ[Ω] M := f.comp ι
  let α : DoubleField Ω M (RatFunc Ω) →ₐ[M] DoubleField Ω M F := doubleMapRight (M := M) ι
  let Γ := graphPlace hM hF f
  let Γ₀ := graphPlace hM hRF f₀
  have hres : Γ.1.restrict M (DoubleField Ω M (RatFunc Ω)) = Γ₀.1 := by
    let v0 := Γ.1.restrict M (DoubleField Ω M (RatFunc Ω))
    have hv0_nc : v0 ∉ Set.range (constPlace M hRF) := by
      rintro ⟨Q₁, hQ₁⟩
      have h1 : ∀ r : M ⊗[Ω] RatFunc Ω,
          algebraMap (M ⊗[Ω] RatFunc Ω) _ r ∈ v0.integers := fun r ↦ by
        rw [Place.mem_integers_restrict_iff, hα]
        induction r using TensorProduct.inductionOn with
        | tmul m q => rw [doubleMapRight_algebraMap_tmul]; exact Γ.2 _
        | add _ _ h₁ h₂ => rw [map_add, map_add]; exact add_mem h₁ h₂
      exact ((mem_nonConstPlace_iff hRF v0).mp h1) ⟨Q₁, hQ₁⟩
    let v0nc : NonConstPlace Ω M (RatFunc Ω) := ⟨v0, (mem_nonConstPlace_iff hRF v0).mpr hv0_nc⟩
    have hEq : v0nc = Γ₀ := by
      rw [graphPlace_eq_iff]; ext q
      have h1 : v0.valuation (includeRightDF Ω M (RatFunc Ω) q -
          includeLeftDF Ω M (RatFunc Ω) (f₀ q)) < 1 := by
        have hlt_up : Γ.1.valuation
            (α (includeRightDF Ω M (RatFunc Ω) q - includeLeftDF Ω M (RatFunc Ω) (f₀ q))) < 1 := by
          rw [map_sub, doubleMapRight_includeRight, includeLeftDF_apply, α.commutes]
          have hR : includeRightDF Ω M F (ι q) ∈ Γ.1.integers := by
            have := Γ.2 ((1 : M) ⊗ₜ[Ω] ι q); rwa [algebraMap_tmul_eq, map_one, one_mul] at this
          have hL := Γ.1.algebraMap_mem_integers (f₀ q)
          exact (evalAtGraph_eq_zero_iff hM hF f ⟨_, sub_mem hR hL⟩).mp (by
            rw [show (⟨includeRightDF Ω M F (ι q) - algebraMap M _ (f₀ q), sub_mem hR hL⟩ :
              Γ.1.integers) = ⟨_, hR⟩ - ⟨includeLeftDF Ω M F (f₀ q), hL⟩ from Subtype.ext rfl,
              map_sub, evalAtGraph_includeRight, evalAtGraph_includeLeft]
            exact sub_self (f (ι q)))
        have hval := Place.valuation_algebraMap_restrict (k := M)
          (F := DoubleField Ω M (RatFunc Ω)) (P' := Γ.1)
          (includeRightDF Ω M (RatFunc Ω) q - includeLeftDF Ω M (RatFunc Ω) (f₀ q))
        rw [hα] at hval
        rw [hval] at hlt_up
        by_contra hge; push Not at hge; exact hlt_up.not_ge (one_le_pow₀ hge)
      rw [← sub_eq_zero]
      have h2 := (IsLocalRing.residue_eq_zero_iff (R := v0.integers)
        ⟨includeRightDF Ω M (RatFunc Ω) q - includeLeftDF Ω M (RatFunc Ω) (f₀ q),
          v0.mem_integers_iff.mpr h1.le⟩).mpr (v0.mem_maximalIdeal_iff_valuation_lt_one.mpr h1)
      have h3 : (v0.residueHom v0nc.2) (1 ⊗ₜ[Ω] q - f₀ q ⊗ₜ[Ω] 1) = 0 := by
        rw [Place.residueHom_apply]
        convert h2 using 2; apply Subtype.ext
        change algebraMap (M ⊗[Ω] RatFunc Ω) _ (1 ⊗ₜ[Ω] q - f₀ q ⊗ₜ[Ω] 1) = _
        rw [map_sub, algebraMap_tmul_eq, algebraMap_tmul_eq, map_one, one_mul, map_one, mul_one]
        rfl
      rw [map_sub] at h3
      have hR : (v0.residueHom v0nc.2) (1 ⊗ₜ[Ω] q) = PrimeCorrField.rightHom v0nc q := rfl
      have hL : (v0.residueHom v0nc.2) (f₀ q ⊗ₜ[Ω] 1) = PrimeCorrField.leftHom v0nc (f₀ q) :=
        (v0.residueHom v0nc.2).commutes (f₀ q)
      rwa [hR, hL] at h3
    exact congrArg Subtype.val hEq
  refine ⟨hres, ?_⟩
  have h1 := Place.ord_algebraMap_restrict (k := M) (F := DoubleField Ω M (RatFunc Ω))
    (P' := Γ.1) (includeRightDF Ω M (RatFunc Ω) RatFunc.X -
      includeLeftDF Ω M (RatFunc Ω) (f₀ RatFunc.X))
  rw [hres] at h1
  have hbase := graphPlace_ratFunc_ord_sub_X_eq_one hM f₀
  have hup := graphPlace_ord_sub_eq_one hM hF f hx_tr
  have hmap : algebraMap (DoubleField Ω M (RatFunc Ω)) (DoubleField Ω M F)
      (includeRightDF Ω M (RatFunc Ω) RatFunc.X - includeLeftDF Ω M (RatFunc Ω) (f₀ RatFunc.X)) =
      includeRightDF Ω M F x - includeLeftDF Ω M F (f x) := by
    rw [hα, map_sub, doubleMapRight_includeRight, includeLeftDF_apply, α.commutes]
    simp [f₀, hιX, includeLeftDF_apply]
  rw [hmap, hup, hbase, mul_one] at h1
  exact_mod_cast h1.symm

/-- Compatibility of `localGraphInter` with `algNormDiv (doubleMapRight ι)` for any place `v` whose
`P`-fiber over `F` is avoided by the uniformizer `x` of `Q = f^* P`. -/
private theorem localGraphInter_algNormDiv_ofPoint (hM : IsFunctionField Ω M)
    (hF : IsFunctionField Ω F) [IsDomain (M ⊗[Ω] F)] [IsDomain (M ⊗[Ω] RatFunc Ω)]
    (f : F →ₐ[Ω] M) (P : Place Ω M) {x : F}
    (hxQ : (placeRestrictAlgHom hF hM f P).ord x = 1)
    (hx_tr : Transcendental Ω x) (v : Place M (DoubleField Ω M F))
    (havoid_const : ∀ Q₁ : Place Ω F, v = constPlace M hF Q₁ → Q₁ ≠ placeRestrictAlgHom hF hM f P →
      Q₁.ord x = 0)
    (havoid_nc : ∀ (vnc : NonConstPlace Ω M F), vnc.1 = v →
      ∀ w : Place Ω (PrimeCorrField vnc),
        placeRestrictAlgHom hM (PrimeCorrField.isFunctionField vnc hM hF)
          (PrimeCorrField.leftHom vnc) w = P →
        placeRestrictAlgHom hF (PrimeCorrField.isFunctionField vnc hM hF)
          (PrimeCorrField.rightHom vnc) w ≠ placeRestrictAlgHom hF hM f P →
        (placeRestrictAlgHom hF (PrimeCorrField.isFunctionField vnc hM hF)
          (PrimeCorrField.rightHom vnc) w).ord x = 0) :
    let hRF := IsFunctionField.ratFunc Ω
    let hE := isFunctionField_doubleField (K := M) hF
    let hERF := isFunctionField_doubleField (K := M) hRF
    let ι : RatFunc Ω →ₐ[Ω] F := IsFractionRing.liftAlgHom (g := Polynomial.aeval x)
      ((injective_iff_map_eq_zero _).mpr (transcendental_iff.mp hx_tr))
    let _ := (doubleMapRight (M := M) ι).toRingHom.toAlgebra
    have _ : IsScalarTower M (DoubleField Ω M (RatFunc Ω)) (DoubleField Ω M F) :=
      IsScalarTower.of_algebraMap_eq fun m ↦ ((doubleMapRight (M := M) ι).commutes m).symm
    have _ := finiteDimensional_of_isFunctionField hERF hE (doubleMapRight (M := M) ι)
    v.restrict M (DoubleField Ω M (RatFunc Ω)) ≠ (graphPlace hM hRF (f.comp ι)).1 →
    localGraphInter hM hRF (f.comp ι) P
        (algNormDiv hERF hE (doubleMapRight (M := M) ι) (WeilDivisor.ofPoint v)) =
      localGraphInter hM hF f P (WeilDivisor.ofPoint v) := by
  classical
  intro hRF hE hERF ι _ _ _ hv_not_over
  have hιX : ι RatFunc.X = x := by
    change IsFractionRing.liftAlgHom _ (algebraMap (Polynomial Ω) (RatFunc Ω) Polynomial.X) = x
    rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]; simp
  let f₀ : RatFunc Ω →ₐ[Ω] M := f.comp ι
  let α : DoubleField Ω M (RatFunc Ω) →ₐ[M] DoubleField Ω M F := doubleMapRight (M := M) ι
  let _ := ι.toRingHom.toAlgebra
  have _ : IsScalarTower Ω (RatFunc Ω) F :=
    IsScalarTower.of_algebraMap_eq fun r ↦ (ι.commutes r).symm
  have _ := finiteDimensional_of_isFunctionField hRF hF ι
  let Q : Place Ω F := placeRestrictAlgHom hF hM f P
  let Q₀ : Place Ω (RatFunc Ω) := placeRestrictAlgHom hRF hM f₀ P
  have hQ_res : Q.restrict Ω (RatFunc Ω) = Q₀ := (placeRestrictAlgHom_comp hRF hF hM ι f P).symm
  have heQ1 : Place.ramificationIdx (RatFunc Ω) Q = 1 ∧ Q₀.ord RatFunc.X = 1 := by
    have h1 := Place.ord_algebraMap_restrict (k := Ω) (F := RatFunc Ω) (P' := Q) RatFunc.X
    rw [show algebraMap (RatFunc Ω) F RatFunc.X = x from hιX, hQ_res, hxQ] at h1
    have he := Place.ramificationIdx_pos (RatFunc Ω) Q
    have he1 : Place.ramificationIdx (RatFunc Ω) Q = 1 := by
      have := Int.eq_one_of_mul_eq_one_right (by positivity) h1.symm; exact_mod_cast this
    rw [he1, Nat.cast_one, one_mul] at h1
    exact ⟨he1, h1.symm⟩
  by_cases hv : v ∈ Set.range (constPlace M hF)
  · rcases hv with ⟨Q₁, rfl⟩
    have hnorm_pt : algNormDiv hERF hE α (WeilDivisor.ofPoint (constPlace M hF Q₁)) =
        WeilDivisor.ofPoint (constPlace M hRF (Q₁.restrict Ω (RatFunc Ω))) := by
      change Divisor.norm (DoubleField Ω M (RatFunc Ω))
        (WeilDivisor.ofPoint (constPlace M hF Q₁)) = _
      rw [Divisor.norm_ofPoint, constPlace_restrict_doubleMapRight hM hRF hF ι Q₁]
      have hrel1 :
          Place.relativeDegree M (DoubleField Ω M (RatFunc Ω)) (constPlace M hF Q₁) = 1 := by
        have h1 := Place.finrank_mul_degree_eq_relativeDegree_mul_degree_restrict
          (k := M) (k' := M) (F := DoubleField Ω M (RatFunc Ω))
          (F' := DoubleField Ω M F) (constPlace M hF Q₁)
        rw [constPlace_restrict_doubleMapRight hM hRF hF ι Q₁, Module.finrank_self, one_mul,
          constPlace_degree, constPlace_degree, mul_one] at h1
        exact h1.symm
      rw [hrel1, Nat.cast_one, one_zsmul]
    rw [hnorm_pt, localGraphInter_ofPoint_constPlace, localGraphInter_ofPoint_constPlace]
    by_cases hQ₁ : Q₁ = Q
    · subst hQ₁; rw [hQ_res]
      let _ := f.toRingHom.toAlgebra
      have _ : IsScalarTower Ω F M := IsScalarTower.of_algebraMap_eq fun r ↦ (f.commutes r).symm
      have _ := finiteDimensional_of_isFunctionField hF hM f
      let _ := f₀.toRingHom.toAlgebra
      have _ : IsScalarTower Ω (RatFunc Ω) M :=
        IsScalarTower.of_algebraMap_eq fun r ↦ (f₀.commutes r).symm
      have _ := finiteDimensional_of_isFunctionField hRF hM f₀
      have _ : IsScalarTower (RatFunc Ω) F M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
      change (Divisor.conorm Ω M (WeilDivisor.ofPoint Q₀)).coeff P =
        (Divisor.conorm Ω M (WeilDivisor.ofPoint Q)).coeff P
      rw [Divisor.coeff_conorm, Divisor.coeff_conorm,
        show P.restrict Ω (RatFunc Ω) = Q₀ from rfl, show P.restrict Ω F = Q from rfl,
        WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_self, mul_one, mul_one]
      have hmul := Place.ramificationIdx_restrict_mul (k₁ := Ω) (F₀ := RatFunc Ω) (F₁ := F) P
      rw [show P.restrict Ω F = Q from rfl, heQ1.1, mul_one] at hmul
      exact_mod_cast hmul
    · have hQ₁_res_ne : Q₁.restrict Ω (RatFunc Ω) ≠ Q₀ := fun heq ↦ by
        have h1 := Place.ord_algebraMap_restrict (k := Ω) (F := RatFunc Ω) (P' := Q₁) RatFunc.X
        rw [show algebraMap (RatFunc Ω) F RatFunc.X = x from hιX, heq, heQ1.2, mul_one,
          havoid_const Q₁ rfl hQ₁] at h1
        have := Place.ramificationIdx_pos (RatFunc Ω) Q₁; omega
      let _ := f.toRingHom.toAlgebra
      have _ : IsScalarTower Ω F M := IsScalarTower.of_algebraMap_eq fun r ↦ (f.commutes r).symm
      have _ := finiteDimensional_of_isFunctionField hF hM f
      let _ := f₀.toRingHom.toAlgebra
      have _ : IsScalarTower Ω (RatFunc Ω) M :=
        IsScalarTower.of_algebraMap_eq fun r ↦ (f₀.commutes r).symm
      have _ := finiteDimensional_of_isFunctionField hRF hM f₀
      change (Divisor.conorm Ω M (WeilDivisor.ofPoint (Q₁.restrict Ω (RatFunc Ω)))).coeff P =
        (Divisor.conorm Ω M (WeilDivisor.ofPoint Q₁)).coeff P
      rw [Divisor.coeff_conorm, Divisor.coeff_conorm,
        show P.restrict Ω (RatFunc Ω) = Q₀ from rfl, show P.restrict Ω F = Q from rfl,
        WeilDivisor.coeff_ofPoint_of_ne (Ne.symm hQ₁_res_ne),
        WeilDivisor.coeff_ofPoint_of_ne (Ne.symm hQ₁), mul_zero, mul_zero]
  · let vnc : NonConstPlace Ω M F := ⟨v, (mem_nonConstPlace_iff hF v).mpr hv⟩
    let v₀ := v.restrict M (DoubleField Ω M (RatFunc Ω))
    have hv₀_nc : v₀ ∉ Set.range (constPlace M hRF) := by
      rintro ⟨Q₁, hQ₁⟩
      have h1 : ∀ r : M ⊗[Ω] RatFunc Ω, algebraMap (M ⊗[Ω] RatFunc Ω) _ r ∈ v₀.integers :=
        fun r ↦ by
          rw [Place.mem_integers_restrict_iff]
          change α (algebraMap (M ⊗[Ω] RatFunc Ω) _ r) ∈ v.integers
          induction r using TensorProduct.inductionOn with
          | tmul m q => rw [doubleMapRight_algebraMap_tmul]; exact vnc.2 _
          | add _ _ h₁ h₂ => rw [map_add, map_add]; exact add_mem h₁ h₂
      exact ((mem_nonConstPlace_iff hRF v₀).mp h1) ⟨Q₁, hQ₁⟩
    let v₀nc : NonConstPlace Ω M (RatFunc Ω) := ⟨v₀, (mem_nonConstPlace_iff hRF v₀).mpr hv₀_nc⟩
    have hv₀_ne : v₀nc ≠ graphPlace hM hRF f₀ := fun heq ↦ hv_not_over (congrArg Subtype.val heq)
    have hv_ne : vnc ≠ graphPlace hM hF f := by
      intro heq
      have hΓ_over : v = (graphPlace hM hF f).1 := congrArg Subtype.val heq
      -- Check `v₀ = Γ₀` via `graphPlace_eq_iff` directly:
      apply hv₀_ne; rw [graphPlace_eq_iff]; ext q
      have hsub : v₀.valuation (includeRightDF Ω M (RatFunc Ω) q -
          includeLeftDF Ω M (RatFunc Ω) (f₀ q)) < 1 := by
        have hlt_up : (graphPlace hM hF f).1.valuation
            (α (includeRightDF Ω M (RatFunc Ω) q - includeLeftDF Ω M (RatFunc Ω) (f₀ q))) < 1 := by
          rw [map_sub, doubleMapRight_includeRight, includeLeftDF_apply, α.commutes]
          have hR : includeRightDF Ω M F (ι q) ∈ (graphPlace hM hF f).1.integers := by
            have := (graphPlace hM hF f).2 ((1 : M) ⊗ₜ[Ω] ι q)
            rwa [algebraMap_tmul_eq, map_one, one_mul] at this
          have hL := (graphPlace hM hF f).1.algebraMap_mem_integers (f₀ q)
          exact (evalAtGraph_eq_zero_iff hM hF f ⟨_, sub_mem hR hL⟩).mp (by
            rw [show (⟨includeRightDF Ω M F (ι q) - algebraMap M _ (f₀ q), sub_mem hR hL⟩ :
              (graphPlace hM hF f).1.integers) = ⟨_, hR⟩ - ⟨includeLeftDF Ω M F (f₀ q), hL⟩ from
              Subtype.ext rfl, map_sub, evalAtGraph_includeRight, evalAtGraph_includeLeft]
            exact sub_self (f (ι q)))
        have hval := Place.valuation_algebraMap_restrict (k := M)
          (F := DoubleField Ω M (RatFunc Ω)) (P' := v)
          (includeRightDF Ω M (RatFunc Ω) q - includeLeftDF Ω M (RatFunc Ω) (f₀ q))
        change v.valuation (α _) = v₀.valuation _ ^ _ at hval
        rw [← hΓ_over, hval] at hlt_up
        by_contra hge; push Not at hge; exact hlt_up.not_ge (one_le_pow₀ hge)
      rw [← sub_eq_zero]
      have h2 := (IsLocalRing.residue_eq_zero_iff (R := v₀.integers)
        ⟨includeRightDF Ω M (RatFunc Ω) q - includeLeftDF Ω M (RatFunc Ω) (f₀ q),
          v₀.mem_integers_iff.mpr hsub.le⟩).mpr (v₀.mem_maximalIdeal_iff_valuation_lt_one.mpr hsub)
      have h3 : (v₀.residueHom v₀nc.2) (1 ⊗ₜ[Ω] q - f₀ q ⊗ₜ[Ω] 1) = 0 := by
        rw [Place.residueHom_apply]
        convert h2 using 2; apply Subtype.ext
        change algebraMap (M ⊗[Ω] RatFunc Ω) _ (1 ⊗ₜ[Ω] q - f₀ q ⊗ₜ[Ω] 1) = _
        rw [map_sub, algebraMap_tmul_eq, algebraMap_tmul_eq, map_one, one_mul, map_one, mul_one]
        rfl
      rw [map_sub] at h3
      have hR : (v₀.residueHom v₀nc.2) (1 ⊗ₜ[Ω] q) = PrimeCorrField.rightHom v₀nc q := rfl
      have hL : (v₀.residueHom v₀nc.2) (f₀ q ⊗ₜ[Ω] 1) = PrimeCorrField.leftHom v₀nc (f₀ q) :=
        (v₀.residueHom v₀nc.2).commutes (f₀ q)
      rwa [hR, hL] at h3
    let E := PrimeCorrField vnc
    let E₀ := PrimeCorrField v₀nc
    have hE' := PrimeCorrField.isFunctionField vnc hM hF
    have hE₀ := PrimeCorrField.isFunctionField v₀nc hM hRF
    let πM : v₀.ResidueField →ₐ[M] v.ResidueField :=
      IsScalarTower.toAlgHom M v₀.ResidueField v.ResidueField
    let π : E₀ →ₐ[Ω] E :=
      { toRingHom := πM.toRingHom
        commutes' := fun c ↦ πM.commutes (algebraMap Ω M c) }
    let _ : Algebra E₀ E := π.toRingHom.toAlgebra
    have _ : IsScalarTower M E₀ E := IsScalarTower.of_algebraMap_eq fun m ↦ (πM.commutes m).symm
    have _ : IsScalarTower Ω E₀ E := IsScalarTower.of_algebraMap_eq fun r ↦ (π.commutes r).symm
    have _ : FiniteDimensional E₀ E := finiteDimensional_of_isFunctionField hE₀ hE' π
    have hrel_deg : Place.relativeDegree M (DoubleField Ω M (RatFunc Ω)) v =
        Module.finrank E₀ E := by
      rw [Place.relativeDegree_def M (DoubleField Ω M (RatFunc Ω)) v]
      have halg : π.toRingHom.toAlgebra =
          (inferInstance : Algebra v₀.ResidueField v.ResidueField) :=
        Algebra.algebra_ext _ _ fun _ ↦ rfl
      exact (congrArg (fun a ↦ @Module.finrank v₀.ResidueField v.ResidueField _ _ a.toModule)
        halg).symm
    have hnorm_pt : algNormDiv hERF hE α (WeilDivisor.ofPoint v) =
        (Module.finrank E₀ E : ℤ) • WeilDivisor.ofPoint v₀nc.1 := by
      change Divisor.norm (DoubleField Ω M (RatFunc Ω)) (WeilDivisor.ofPoint v) = _
      rw [Divisor.norm_ofPoint, hrel_deg]
    rw [hnorm_pt, map_zsmul, localGraphInter_ofPoint_nonConst,
      show localGraphInter hM hF f P (WeilDivisor.ofPoint v) =
        localGraphInter hM hF f P (WeilDivisor.ofPoint vnc.1) from rfl,
      localGraphInter_ofPoint_nonConst]
    have _ : FiniteDimensional M E := v.finiteDimensional_residueField hE
    have _ : FiniteDimensional M E₀ := v₀.finiteDimensional_residueField hERF
    let S₀ := (Place.finite_setOf_restrict_eq (k' := Ω) (F' := E₀) Ω M P).toFinset
    let S := (Place.finite_setOf_restrict_eq (k' := Ω) (F' := E) Ω M P).toFinset
    have _ : Finite {w : Place Ω E₀ //
        placeRestrictAlgHom hM hE₀ (PrimeCorrField.leftHom v₀nc) w = P} :=
      Place.finite_setOf_restrict_eq (k' := Ω) (F' := E₀) Ω M P
    have _ : Finite {w : Place Ω E //
        placeRestrictAlgHom hM hE' (PrimeCorrField.leftHom vnc) w = P} :=
      Place.finite_setOf_restrict_eq (k' := Ω) (F' := E) Ω M P
    let _ := Fintype.ofFinite {w : Place Ω E₀ //
      placeRestrictAlgHom hM hE₀ (PrimeCorrField.leftHom v₀nc) w = P}
    let _ := Fintype.ofFinite {w : Place Ω E //
      placeRestrictAlgHom hM hE' (PrimeCorrField.leftHom vnc) w = P}
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
    have hsum₀ : ∑ w : {w : Place Ω E₀ //
        placeRestrictAlgHom hM hE₀ (PrimeCorrField.leftHom v₀nc) w = P},
        primePlaceInter hM hRF f₀ v₀nc w.1 = ∑ w₀ ∈ S₀, primePlaceInter hM hRF f₀ v₀nc w₀ :=
      Finset.sum_bij (fun w _ ↦ w.1) (fun w _ ↦ (Set.Finite.mem_toFinset _).mpr w.2)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun w₀ hw₀ ↦ ⟨⟨w₀, (Set.Finite.mem_toFinset _).mp hw₀⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    have hsum : ∑ w : {w : Place Ω E //
        placeRestrictAlgHom hM hE' (PrimeCorrField.leftHom vnc) w = P},
        primePlaceInter hM hF f vnc w.1 = ∑ w ∈ S, primePlaceInter hM hF f vnc w :=
      Finset.sum_bij (fun w _ ↦ w.1) (fun w _ ↦ (Set.Finite.mem_toFinset _).mpr w.2)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun w hw ↦ ⟨⟨w, (Set.Finite.mem_toFinset _).mp hw⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hsum₀, hsum, zsmul_eq_mul, Finset.mul_sum]
    rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := S₀) (g := fun w ↦ w.restrict Ω E₀)
      fun w hw ↦ (Set.Finite.mem_toFinset _).mpr (by
        change (w.restrict Ω E₀).restrict Ω M = P
        rw [Place.restrict_restrict (k₀ := Ω) (k₁ := Ω) (k₂ := Ω) (F₀ := M) (F₁ := E₀) w]
        exact (Set.Finite.mem_toFinset _).mp hw)]
    refine Finset.sum_congr rfl fun w₀ hw₀ ↦ ?_
    have hw₀P : placeRestrictAlgHom hM hE₀ (PrimeCorrField.leftHom v₀nc) w₀ = P :=
      (Set.Finite.mem_toFinset _).mp hw₀
    have hfib_eq : S.filter (fun w ↦ w.restrict Ω E₀ = w₀) =
        (Place.finite_setOf_restrict_eq (k' := Ω) (F' := E) Ω E₀ w₀).toFinset := by
      ext w; simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
        and_iff_right_iff_imp]
      intro hw_eq
      refine (Set.Finite.mem_toFinset _).mpr ?_
      change w.restrict Ω M = P
      rw [← Place.restrict_restrict (k₀ := Ω) (k₁ := Ω) (k₂ := Ω) (F₀ := M) (F₁ := E₀) w, hw_eq]
      exact hw₀P
    rw [hfib_eq]
    let fib₀ := (Place.finite_setOf_restrict_eq (k' := Ω) (F' := E) Ω E₀ w₀).toFinset
    have hright_comm : ∀ q : RatFunc Ω,
        algebraMap E₀ E (PrimeCorrField.rightHom v₀nc q) = PrimeCorrField.rightHom vnc (ι q) :=
      fun q ↦ by
        change IsLocalRing.ResidueField.map _ (v₀.residueHom v₀nc.2 (1 ⊗ₜ[Ω] q)) =
          v.residueHom vnc.2 (1 ⊗ₜ[Ω] ι q)
        rw [Place.residueHom_apply, Place.residueHom_apply, IsLocalRing.ResidueField.map_residue]
        refine congrArg (IsLocalRing.residue v.integers) (Subtype.ext ?_)
        change α (algebraMap (M ⊗[Ω] RatFunc Ω) _ (1 ⊗ₜ[Ω] q)) =
          algebraMap (M ⊗[Ω] F) _ (1 ⊗ₜ[Ω] ι q)
        exact doubleMapRight_algebraMap_tmul ι 1 q
    have hQw_res : ∀ w ∈ fib₀,
        (placeRestrictAlgHom hF hE' (PrimeCorrField.rightHom vnc) w).restrict Ω (RatFunc Ω) =
          placeRestrictAlgHom hRF hE₀ (PrimeCorrField.rightHom v₀nc) w₀ := fun w hw ↦ by
      have hw0 : w.restrict Ω E₀ = w₀ := (Set.Finite.mem_toFinset _).mp hw
      have hcomp : (PrimeCorrField.rightHom vnc).comp ι =
          (IsScalarTower.toAlgHom Ω E₀ E).comp (PrimeCorrField.rightHom v₀nc) :=
        AlgHom.ext fun q ↦ (hright_comm q).symm
      have h1 := (placeRestrictAlgHom_comp hRF hF hE' ι (PrimeCorrField.rightHom vnc) w).symm
      have h2 := placeRestrictAlgHom_comp hRF hE₀ hE' (PrimeCorrField.rightHom v₀nc)
        (IsScalarTower.toAlgHom Ω E₀ E) w
      have hres_toAlg : placeRestrictAlgHom hE₀ hE' (IsScalarTower.toAlgHom Ω E₀ E) w = w₀ := by
        rw [← hw0]
        refine Place.eq_of_integers_le fun y hy ↦ ?_
        have _ : Algebra.IsIntegral E₀ E := Algebra.IsIntegral.of_finite E₀ E
        exact (Place.mem_integers_restrict_iff (k := Ω) (F := E₀) w y).mpr
          ((Place.mem_integers_restrict_iff (k := Ω) (F := E₀) w y).mp hy)
      rw [hcomp] at h1
      exact h1.trans (h2.trans (by rw [hres_toAlg]))
    have hfib_P : ∀ w ∈ fib₀, placeRestrictAlgHom hM hE' (PrimeCorrField.leftHom vnc) w = P :=
      fun w hw ↦ by
        change w.restrict Ω M = P
        rw [← Place.restrict_restrict (k₀ := Ω) (k₁ := Ω) (k₂ := Ω) (F₀ := M) (F₁ := E₀) w,
          (Set.Finite.mem_toFinset _).mp hw]
        exact hw₀P
    by_cases hQ₀w₀ : placeRestrictAlgHom hRF hE₀ (PrimeCorrField.rightHom v₀nc) w₀ = Q₀
    · have hQw_eq_Q : ∀ w ∈ fib₀,
          placeRestrictAlgHom hF hE' (PrimeCorrField.rightHom vnc) w = Q := fun w hw ↦ by
        have hwP := hfib_P w hw
        by_contra hne
        have h1 := Place.ord_algebraMap_restrict (k := Ω) (F := RatFunc Ω)
          (P' := placeRestrictAlgHom hF hE' (PrimeCorrField.rightHom vnc) w) RatFunc.X
        rw [show algebraMap (RatFunc Ω) F RatFunc.X = x from hιX, hQw_res w hw, hQ₀w₀, heQ1.2,
          mul_one, havoid_nc vnc rfl w hwP hne] at h1
        have := Place.ramificationIdx_pos (RatFunc Ω)
          (placeRestrictAlgHom hF hE' (PrimeCorrField.rightHom vnc) w)
        omega
      have hsum_e : ∑ w ∈ fib₀, Place.ramificationIdx E₀ w = Module.finrank E₀ E := by
        have hfund := Place.sum_ramificationIdx_mul_relativeDegree_eq_finrank_of_isFunctionField
          (k' := Ω) (F' := E) Ω E₀ hE₀ w₀ (s := fib₀) (fun _ ↦ Set.Finite.mem_toFinset _)
        have h1 : ∑ w ∈ fib₀, Place.ramificationIdx E₀ w * Place.relativeDegree Ω E₀ w =
            ∑ w ∈ fib₀, Place.ramificationIdx E₀ w :=
          Finset.sum_congr rfl fun w _ ↦ by
            rw [relativeDegree_eq_one_of_isAlgClosed hE₀ hE' w, mul_one]
        rwa [h1] at hfund
      have hmul_eq : (Module.finrank E₀ E : ℤ) * primePlaceInter hM hRF f₀ v₀nc w₀ =
          ∑ w ∈ fib₀, (Place.ramificationIdx E₀ w : ℤ) * primePlaceInter hM hRF f₀ v₀nc w₀ := by
        rw [show (Module.finrank E₀ E : ℤ) = ∑ w ∈ fib₀, (Place.ramificationIdx E₀ w : ℤ) by
          exact_mod_cast hsum_e.symm, Finset.sum_mul]
      refine hmul_eq.trans (Finset.sum_congr rfl fun w hw ↦ ?_)
      have hwP := hfib_P w hw
      rw [primePlaceInter_eq_of_uniformizer hM hRF f₀ hv₀_ne w₀
          (by simpa [hw₀P] using hQ₀w₀) (by simpa [hw₀P] using heQ1.2),
        primePlaceInter_eq_of_uniformizer hM hF f hv_ne w
          (by simpa [hwP] using hQw_eq_Q w hw) (by simpa [hwP] using hxQ)]
      have hord := Place.ord_algebraMap_restrict (k := Ω) (F := E₀) (P' := w)
        (PrimeCorrField.rightHom v₀nc RatFunc.X - PrimeCorrField.leftHom v₀nc (f₀ RatFunc.X))
      rw [show w.restrict Ω E₀ = w₀ from (Set.Finite.mem_toFinset _).mp hw, map_sub,
        hright_comm RatFunc.X, hιX,
        show algebraMap E₀ E (PrimeCorrField.leftHom v₀nc (f₀ RatFunc.X)) =
          PrimeCorrField.leftHom vnc (f x) from by
          rw [show f₀ RatFunc.X = f x from by simp [f₀, hιX]]
          change algebraMap E₀ E (algebraMap M E₀ (f x)) = algebraMap M E (f x)
          exact (IsScalarTower.algebraMap_apply M E₀ E (f x)).symm] at hord
      exact hord.symm
    · rw [primePlaceInter_eq_zero_of_ne hM hRF f₀ v₀nc w₀ (by simpa [hw₀P] using hQ₀w₀), mul_zero]
      symm
      refine Finset.sum_eq_zero fun w hw ↦ ?_
      have hwP := hfib_P w hw
      refine primePlaceInter_eq_zero_of_ne hM hF f vnc w fun heq ↦ hQ₀w₀ ?_
      rw [hwP] at heq
      have h1 := hQw_res w hw
      rw [heq, hQ_res] at h1; exact h1.symm

private noncomputable def graphResidueEquivRes {F' : Type u} [Field F'] [Algebra Ω F']
    (hM : IsFunctionField Ω M) (hF' : IsFunctionField Ω F') [IsDomain (M ⊗[Ω] F')]
    (f : F' →ₐ[Ω] M) : (graphPlace hM hF' f).1.ResidueField ≃ₐ[M] M :=
  { (graphResidueEquiv hM hF' f).toRingEquiv with
    commutes' := (graphResidueEquiv hM hF' f).commutes }

private theorem evalAtGraph_eq_residue {F' : Type u} [Field F'] [Algebra Ω F']
    (hM : IsFunctionField Ω M) (hF' : IsFunctionField Ω F') [IsDomain (M ⊗[Ω] F')]
    (f : F' →ₐ[Ω] M) (x : (graphPlace hM hF' f).1.integers) :
    evalAtGraph hM hF' f x =
      graphResidueEquivRes hM hF' f (IsLocalRing.residue (graphPlace hM hF' f).1.integers x) := by
  let m := evalAtGraph hM hF' f x
  have hsub0 : evalAtGraph hM hF' f (x - ⟨includeLeftDF Ω M F' m,
      (graphPlace hM hF' f).1.algebraMap_mem_integers m⟩) = 0 := by
    rw [map_sub, evalAtGraph_includeLeft, sub_self]
  have hlt := (evalAtGraph_eq_zero_iff hM hF' f _).mp hsub0
  have hres0 : IsLocalRing.residue (graphPlace hM hF' f).1.integers
      (x - ⟨includeLeftDF Ω M F' m, (graphPlace hM hF' f).1.algebraMap_mem_integers m⟩) = 0 :=
    (IsLocalRing.residue_eq_zero_iff _).mpr
      ((graphPlace hM hF' f).1.mem_maximalIdeal_iff_valuation_lt_one.mpr hlt)
  rw [map_sub, sub_eq_zero] at hres0
  rw [hres0]
  exact ((graphResidueEquivRes hM hF' f).commutes m).symm

private theorem residueEquivOfEq_algebraMap {k E : Type*} [Field k] [Field E] [Algebra k E]
    {P₁ P₂ : Place k E} (h : P₁ = P₂) (c : k) :
    residueEquivOfEq h (algebraMap k P₁.ResidueField c) = algebraMap k P₂.ResidueField c := by
  subst h; rfl

private theorem evalAtGraph_norm_graph_factor {E₀ E : Type u} [Field E₀] [Field E]
    [Algebra M E₀] [Algebra M E] [Algebra E₀ E] [IsScalarTower M E₀ E] [FiniteDimensional E₀ E]
    {Γ₀ : Place M E₀} {Γ : Place M E} (eΓ₀ : Γ₀.ResidueField ≃ₐ[M] M)
    (eΓ : Γ.ResidueField ≃ₐ[M] M) (hΓ_over : Γ.restrict M E₀ = Γ₀) (r : Γ.ResidueField) :
    eΓ₀ (residueEquivOfEq hΓ_over (Algebra.norm (Γ.restrict M E₀).ResidueField r)) = eΓ r := by
  have hRes_eq : ∀ u : (Γ.restrict M E₀).ResidueField,
      eΓ₀ (residueEquivOfEq hΓ_over u) = eΓ (algebraMap _ Γ.ResidueField u) := fun u ↦ by
    let m : M := eΓ₀ (residueEquivOfEq hΓ_over u)
    have hu_eq : u = algebraMap M _ m := by
      apply (residueEquivOfEq hΓ_over).injective
      apply eΓ₀.injective
      rw [residueEquivOfEq_algebraMap hΓ_over m, eΓ₀.commutes]; rfl
    rw [hu_eq, residueEquivOfEq_algebraMap hΓ_over m, eΓ₀.commutes,
      show algebraMap (Γ.restrict M E₀).ResidueField Γ.ResidueField (algebraMap M _ m) =
          algebraMap M Γ.ResidueField m by
        change IsLocalRing.ResidueField.map _ (IsLocalRing.residue _ (algebraMap M _ m)) = _
        rw [IsLocalRing.ResidueField.map_residue]
        refine congrArg (IsLocalRing.residue Γ.integers) (Subtype.ext ?_)
        exact (IsScalarTower.algebraMap_apply M E₀ E m).symm,
      eΓ.commutes]
  let eRel : Γ.ResidueField ≃ₐ[(Γ.restrict M E₀).ResidueField] (Γ.restrict M E₀).ResidueField :=
    AlgEquiv.ofRingEquiv
      (f := eΓ.toRingEquiv.trans (eΓ₀.symm.toRingEquiv.trans (residueEquivOfEq hΓ_over).symm))
      fun c ↦ by
        apply (residueEquivOfEq hΓ_over).injective
        apply eΓ₀.injective
        change eΓ₀ (residueEquivOfEq hΓ_over ((residueEquivOfEq hΓ_over).symm
          (eΓ₀.symm (eΓ (algebraMap _ Γ.ResidueField c))))) = eΓ₀ (residueEquivOfEq hΓ_over c)
        rw [RingEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
        exact (hRes_eq c).symm
  rw [← Algebra.norm_eq_of_algEquiv eRel, Algebra.norm_self]
  change eΓ₀ (residueEquivOfEq hΓ_over ((residueEquivOfEq hΓ_over).symm
    (eΓ₀.symm (eΓ r)))) = eΓ r
  rw [RingEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]

private theorem evalAtGraph_norm_other_factor {E₀ E : Type u} [Field E₀] [Field E]
    [Algebra M E₀] [Algebra M E] [Algebra E₀ E] [IsScalarTower M E₀ E] [FiniteDimensional E₀ E]
    {Γ₀ : Place M E₀} (eΓ₀ : Γ₀.ResidueField ≃ₐ[M] M) (v : Place M E)
    (hv_eq : v.restrict M E₀ = Γ₀) (r : v.ResidueField) :
    eΓ₀ (residueEquivOfEq hv_eq (Algebra.norm (v.restrict M E₀).ResidueField r)) =
      Algebra.norm M r := by
  let eBase : (v.restrict M E₀).ResidueField ≃+* M :=
    (residueEquivOfEq hv_eq).trans eΓ₀.toRingEquiv
  have hcomm_M : (algebraMap M v.ResidueField).comp eBase.toRingHom =
      (RingEquiv.refl v.ResidueField).toRingHom.comp
        (algebraMap (v.restrict M E₀).ResidueField v.ResidueField) := by
    refine RingHom.ext fun c ↦ ?_
    let m : M := eBase c
    have hc_eq : c = algebraMap M _ m := by
      apply eBase.injective
      change m = eΓ₀ (residueEquivOfEq hv_eq (algebraMap M _ m))
      rw [residueEquivOfEq_algebraMap hv_eq m, eΓ₀.commutes]; rfl
    change algebraMap M v.ResidueField (eBase c) =
      algebraMap (v.restrict M E₀).ResidueField v.ResidueField c
    rw [hc_eq]
    have h2 : eBase (algebraMap M _ m) = m := by
      change eΓ₀ (residueEquivOfEq hv_eq (algebraMap M _ m)) = m
      rw [residueEquivOfEq_algebraMap hv_eq m, eΓ₀.commutes]; rfl
    rw [h2]
    change IsLocalRing.residue v.integers (algebraMap M v.integers m) =
      IsLocalRing.ResidueField.map _ (IsLocalRing.residue _ (algebraMap M _ m))
    rw [IsLocalRing.ResidueField.map_residue]
    refine congrArg (IsLocalRing.residue v.integers) (Subtype.ext ?_)
    exact IsScalarTower.algebraMap_apply M E₀ E m
  have hnorm := Algebra.norm_eq_of_equiv_equiv eBase (RingEquiv.refl v.ResidueField) hcomm_M r
  have h1 := congrArg eBase hnorm
  rw [RingEquiv.apply_symm_apply] at h1
  exact h1

/-- Factorization of `evalAtGraph` of the norm along a finite separable extension `E / E₀`. -/
private theorem evalAtGraph_norm_eq_mul_prod {E₀ E : Type u} [Field E₀] [Field E]
    [Algebra M E₀] [Algebra M E] [Algebra E₀ E] [IsScalarTower M E₀ E]
    [FiniteDimensional E₀ E] [Algebra.IsSeparable E₀ E] [DecidableEq (Place M E)]
    (hE₀ : IsFunctionField M E₀) (hE : IsFunctionField M E)
    {Γ₀ : Place M E₀} {Γ : Place M E}
    (eΓ₀ : Γ₀.ResidueField ≃ₐ[M] M) (eΓ : Γ.ResidueField ≃ₐ[M] M)
    (hΓ_over : Γ.restrict M E₀ = Γ₀) (hΓ_ram1 : Place.ramificationIdx E₀ Γ = 1)
    (z' : E) (hz'_Γ : z' ∈ Γ.integers)
    (hz'_int_over : ∀ v' : Place M E, v'.restrict M E₀ = Γ₀ → z' ∈ v'.integers) :
    ∃ hzN_mem : Algebra.norm E₀ z' ∈ Γ₀.integers,
      eΓ₀ (IsLocalRing.residue Γ₀.integers ⟨Algebra.norm E₀ z', hzN_mem⟩) =
        eΓ (IsLocalRing.residue Γ.integers ⟨z', hz'_Γ⟩) *
          ∏ v' ∈ ((Place.finite_setOf_restrict_eq (k' := M) (F' := E) M E₀ Γ₀).toFinset.erase
            Γ).attach,
            (Algebra.norm M (IsLocalRing.residue v'.1.integers
              ⟨z', hz'_int_over v'.1 ((Set.Finite.mem_toFinset _).mp
                (Finset.mem_of_mem_erase v'.2))⟩)) ^
              Place.ramificationIdx E₀ v'.1 := by
  obtain ⟨hzN_mem, hres_prod⟩ := residue_norm_eq_prod_pow hE₀ hE Γ₀ z' hz'_int_over
  refine ⟨hzN_mem, ?_⟩
  have h1 := congrArg eΓ₀ hres_prod
  rw [h1, map_prod]
  let fib := (Place.finite_setOf_restrict_eq (k' := M) (F' := E) M E₀ Γ₀).toFinset
  have hΓ_mem : Γ ∈ fib := (Set.Finite.mem_toFinset _).mpr hΓ_over
  rw [← Finset.mul_prod_erase fib.attach _ (Finset.mem_attach fib ⟨Γ, hΓ_mem⟩)]
  congr 1
  · rw [map_pow, hΓ_ram1, pow_one]
    exact evalAtGraph_norm_graph_factor eΓ₀ eΓ hΓ_over _
  · refine Finset.prod_bij (fun x hx ↦ ⟨x.1, Finset.mem_erase.mpr
        ⟨fun heq ↦ (Finset.mem_erase.mp hx).1 (Subtype.ext heq), x.2⟩⟩)
      (fun _ _ ↦ Finset.mem_attach _ _)
      (fun x₁ _ x₂ _ h ↦ Subtype.ext (Subtype.mk.inj h))
      (fun y _ ↦ ⟨⟨y.1, Finset.mem_of_mem_erase y.2⟩,
        Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp y.2).1 (congrArg Subtype.val h),
          Finset.mem_attach _ _⟩, Subtype.ext rfl⟩)
      fun x _ ↦ ?_
    rw [map_pow]; congr 1
    exact evalAtGraph_norm_other_factor eΓ₀ x.1 ((Set.Finite.mem_toFinset _).mp x.2) _

/-- Every extra factor (`v' ≠ Γ`, `v' | Γ₀`) in the norm factorization is a `P`-unit. -/
private theorem extra_factor_ord_eq_zero (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] [IsDomain (F ⊗[Ω] M)] [IsDomain (M ⊗[Ω] RatFunc Ω)]
    (f : F →ₐ[Ω] M) (P : Place Ω M) {ιIdx : Type*} (s : Finset ιIdx)
    (b : ιIdx → F) (c' : ιIdx → M) (hc'_int : ∀ i ∈ s, c' i ∈ P.integers)
    (hred_ne : reduceAtP hM P (algebraMap (M ⊗[Ω] F) (DoubleField Ω M F)
      (∑ i ∈ s, c' i ⊗ₜ[Ω] b i)) ≠ 0)
    (hred_z' : reduceAtP hM P (algebraMap (M ⊗[Ω] F) (DoubleField Ω M F)
      (∑ i ∈ s, c' i ⊗ₜ[Ω] b i)) =
      ∑ i ∈ s.attach, evalAtPlace hM P ⟨c' i.1, hc'_int i.1 i.2⟩ • b i.1)
    {x : F} (hxQ : (placeRestrictAlgHom hF hM f P).ord x = 1)
    (hx_tr : Transcendental Ω x)
    (hx_avoid_b : ∀ Q₁ : Place Ω F, Q₁ ≠ placeRestrictAlgHom hF hM f P →
      (∃ i ∈ s, Q₁.ord (b i) ≠ 0) → Q₁.ord x = 0)
    (hx_avoid_red : ∀ Q₁ : Place Ω F, Q₁ ≠ placeRestrictAlgHom hF hM f P →
      Q₁.ord (reduceAtP hM P (algebraMap (M ⊗[Ω] F) (DoubleField Ω M F)
        (∑ i ∈ s, c' i ⊗ₜ[Ω] b i))) ≠ 0 → Q₁.ord x = 0) :
    let hRF := IsFunctionField.ratFunc Ω
    let hE := isFunctionField_doubleField (K := M) hF
    let hERF := isFunctionField_doubleField (K := M) hRF
    let ι : RatFunc Ω →ₐ[Ω] F := IsFractionRing.liftAlgHom (g := Polynomial.aeval x)
      ((injective_iff_map_eq_zero _).mpr (transcendental_iff.mp hx_tr))
    let f₀ := f.comp ι
    let α := doubleMapRight (M := M) ι
    let _ := α.toRingHom.toAlgebra
    have _ : IsScalarTower M (DoubleField Ω M (RatFunc Ω)) (DoubleField Ω M F) :=
      IsScalarTower.of_algebraMap_eq fun m ↦ (α.commutes m).symm
    have _ := finiteDimensional_of_isFunctionField hERF hE α
    let a' : M ⊗[Ω] F := ∑ i ∈ s, c' i ⊗ₜ[Ω] b i
    let z' := algebraMap (M ⊗[Ω] F) (DoubleField Ω M F) a'
    ∀ (v' : Place M (DoubleField Ω M F)),
      v'.restrict M (DoubleField Ω M (RatFunc Ω)) = (graphPlace hM hRF f₀).1 →
      v' ∉ Set.range (constPlace M hF) → v' ≠ (graphPlace hM hF f).1 →
      ∀ (hz'_int : z' ∈ v'.integers),
      let nrm := Algebra.norm M (IsLocalRing.residue v'.integers ⟨z', hz'_int⟩)
      nrm ≠ 0 ∧ P.ord nrm = 0 := by
  classical
  intro hRF hE hERF ι f₀ α _ _ _ a' z' v' hv' hv'_nc hne hz'_int
  have hιX : ι RatFunc.X = x := by
    change IsFractionRing.liftAlgHom _ (algebraMap (Polynomial Ω) (RatFunc Ω) Polynomial.X) = x
    rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]; simp
  let Q : Place Ω F := placeRestrictAlgHom hF hM f P
  let Γ₀ := graphPlace hM hRF f₀
  let v'nc : NonConstPlace Ω M F := ⟨v', (mem_nonConstPlace_iff hF v').mpr hv'_nc⟩
  let L := PrimeCorrField v'nc
  have hL : IsFunctionField Ω L := PrimeCorrField.isFunctionField v'nc hM hF
  let res_z' : L := IsLocalRing.residue v'.integers ⟨z', hz'_int⟩
  have hres_sum : res_z' = ∑ i ∈ s,
      PrimeCorrField.leftHom v'nc (c' i) * PrimeCorrField.rightHom v'nc (b i) := by
    have h1 : res_z' = v'.residueHom v'nc.2 a' := by rw [Place.residueHom_apply]
    rw [h1, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show (c' i ⊗ₜ[Ω] b i : M ⊗[Ω] F) = (c' i ⊗ₜ[Ω] (1 : F)) * ((1 : M) ⊗ₜ[Ω] b i) by simp,
      map_mul]
    congr 1; exact (v'.residueHom v'nc.2).commutes (c' i)
  have hx_eq : PrimeCorrField.rightHom v'nc x = PrimeCorrField.leftHom v'nc (f x) := by
    have hlt_up : v'.valuation (includeRightDF Ω M F x - includeLeftDF Ω M F (f x)) < 1 := by
      have hval := Place.valuation_algebraMap_restrict (k := M)
        (F := DoubleField Ω M (RatFunc Ω)) (P' := v')
        (includeRightDF Ω M (RatFunc Ω) RatFunc.X - includeLeftDF Ω M (RatFunc Ω) (f₀ RatFunc.X))
      have hmap : α (includeRightDF Ω M (RatFunc Ω) RatFunc.X -
          includeLeftDF Ω M (RatFunc Ω) (f₀ RatFunc.X)) =
          includeRightDF Ω M F x - includeLeftDF Ω M F (f x) := by
        rw [map_sub, doubleMapRight_includeRight, includeLeftDF_apply, α.commutes]
        simp [f₀, hιX, includeLeftDF_apply]
      change v'.valuation (α _) = _ at hval
      rw [hmap, hv'] at hval
      have hlt0 : Γ₀.1.valuation (includeRightDF Ω M (RatFunc Ω) RatFunc.X -
          includeLeftDF Ω M (RatFunc Ω) (f₀ RatFunc.X)) < 1 := by
        have h1 : Γ₀.1.ord (includeRightDF Ω M (RatFunc Ω) RatFunc.X -
            includeLeftDF Ω M (RatFunc Ω) (f₀ RatFunc.X)) = 1 :=
          graphPlace_ratFunc_ord_sub_X_eq_one hM f₀
        exact (Γ₀.1.valuation_lt_one_iff_ord_pos (fun h0 ↦ by
          rw [h0, Γ₀.1.ord_zero] at h1; omega)).mpr (by omega)
      rw [hval]
      exact pow_lt_one₀ zero_le hlt0 (Place.ramificationIdx_pos _ _).ne'
    have h2 := (IsLocalRing.residue_eq_zero_iff (R := v'.integers)
      ⟨includeRightDF Ω M F x - includeLeftDF Ω M F (f x),
        v'.mem_integers_iff.mpr hlt_up.le⟩).mpr
      (v'.mem_maximalIdeal_iff_valuation_lt_one.mpr hlt_up)
    have h3 : (v'.residueHom v'nc.2) (1 ⊗ₜ[Ω] x - f x ⊗ₜ[Ω] 1) = 0 := by
      rw [Place.residueHom_apply]
      convert h2 using 2; apply Subtype.ext
      change algebraMap (M ⊗[Ω] F) _ (1 ⊗ₜ[Ω] x - f x ⊗ₜ[Ω] 1) = _
      rw [map_sub, algebraMap_tmul_eq, algebraMap_tmul_eq, map_one, one_mul, map_one, mul_one]
      rfl
    rw [map_sub] at h3
    have hR : (v'.residueHom v'nc.2) (1 ⊗ₜ[Ω] x) = PrimeCorrField.rightHom v'nc x := rfl
    have hL' : (v'.residueHom v'nc.2) (f x ⊗ₜ[Ω] 1) = PrimeCorrField.leftHom v'nc (f x) :=
      (v'.residueHom v'nc.2).commutes (f x)
    rw [hR, hL'] at h3
    exact sub_eq_zero.mp h3
  have _ : FiniteDimensional M L := v'.finiteDimensional_residueField hE
  have hw'_ord0 : ∀ w' : Place Ω L,
      placeRestrictAlgHom hM hL (PrimeCorrField.leftHom v'nc) w' = P →
      res_z' ≠ 0 ∧ w'.ord res_z' = 0 := by
    intro w' hw'P
    let Q₁ := placeRestrictAlgHom hF hL (PrimeCorrField.rightHom v'nc) w'
    have hQ₁_ne : Q₁ ≠ Q := fun hEq ↦ hne <| congrArg Subtype.val <|
      (graphPlace_eq_iff hM hF f v'nc).mpr <|
        algHom_eq_of_restrict_eq_of_uniformizer hF hL (PrimeCorrField.rightHom v'nc)
          ((PrimeCorrField.leftHom v'nc).comp f) w' hEq
          ((placeRestrictAlgHom_comp hF hM hL f (PrimeCorrField.leftHom v'nc) w').trans
            (by rw [hw'P])) hxQ hx_eq
    have hQ₁_pos : 0 < Q₁.ord x := by
      have h1 : w'.ord (PrimeCorrField.rightHom v'nc x) =
          w'.ord (PrimeCorrField.leftHom v'nc (f x)) := congrArg w'.ord hx_eq
      have hL_ord : 0 < w'.ord (PrimeCorrField.leftHom v'nc (f x)) := by
        have ha := Place.ord_algebraMap_restrict (k := Ω) (F := M) (P' := w') (f x)
        rw [show w'.restrict Ω M = P from hw'P] at ha
        let _ := f.toRingHom.toAlgebra
        have _ : IsScalarTower Ω F M := IsScalarTower.of_algebraMap_eq fun r ↦ (f.commutes r).symm
        have _ := finiteDimensional_of_isFunctionField hF hM f
        have hb := Place.ord_algebraMap_restrict (k := Ω) (F := F) (P' := P) x
        change P.ord (f x) = (Place.ramificationIdx F P : ℤ) * Q.ord x at hb
        change w'.ord (PrimeCorrField.leftHom v'nc (f x)) = _ at ha
        rw [ha, hb, hxQ, mul_one]
        have := Place.ramificationIdx_pos M w'
        have := Place.ramificationIdx_pos F P; positivity
      let _ := (PrimeCorrField.rightHom v'nc).toRingHom.toAlgebra
      have _ : IsScalarTower Ω F L :=
        IsScalarTower.of_algebraMap_eq fun r ↦ ((PrimeCorrField.rightHom v'nc).commutes r).symm
      have _ := finiteDimensional_of_isFunctionField hF hL (PrimeCorrField.rightHom v'nc)
      have hR_ord := Place.ord_algebraMap_restrict (k := Ω) (F := F) (P' := w') x
      change w'.ord (PrimeCorrField.rightHom v'nc x) =
        (Place.ramificationIdx F w' : ℤ) * Q₁.ord x at hR_ord
      rw [hR_ord] at h1
      have := Place.ramificationIdx_pos F w'; nlinarith
    have hb_int : ∀ i ∈ s, b i ∈ Q₁.integers := fun i hi ↦ by
      rw [Q₁.mem_integers_iff_ord_nonneg]
      by_contra hneg; push Not at hneg
      have := hx_avoid_b Q₁ hQ₁_ne ⟨i, hi, hneg.ne⟩; omega
    have hred_ord0 : Q₁.ord (reduceAtP hM P z') = 0 := by
      by_contra hne0
      have h0 : Q₁.ord x = 0 := hx_avoid_red Q₁ hQ₁_ne hne0
      omega
    have hred_int : reduceAtP hM P z' ∈ Q₁.integers :=
      Q₁.mem_integers_iff_ord_nonneg.mpr hred_ord0.ge
    have hred_ne' : reduceAtP hM P z' ≠ 0 := hred_ne
    have hred_ev_ne : evalAtPlace hF Q₁ ⟨reduceAtP hM P z', hred_int⟩ ≠ 0 := fun h0 ↦ by
      have hlt := (evalAtPlace_eq_zero_iff hF Q₁ _).mp h0
      have hpos := (Q₁.valuation_lt_one_iff_ord_pos hred_ne').mp hlt; omega
    have hL_mem : ∀ i ∈ s, PrimeCorrField.leftHom v'nc (c' i) ∈ w'.integers := fun i hi ↦
      (Place.mem_integers_restrict_iff (k := Ω) (F := M) w' (c' i)).mp
        ((show w'.restrict Ω M = P from hw'P).symm ▸ hc'_int i hi)
    have hR_mem : ∀ i ∈ s, PrimeCorrField.rightHom v'nc (b i) ∈ w'.integers := fun i hi ↦ by
      let _ := (PrimeCorrField.rightHom v'nc).toRingHom.toAlgebra
      have _ : IsScalarTower Ω F L :=
        IsScalarTower.of_algebraMap_eq fun r ↦ ((PrimeCorrField.rightHom v'nc).commutes r).symm
      have _ := finiteDimensional_of_isFunctionField hF hL (PrimeCorrField.rightHom v'nc)
      exact (Place.mem_integers_restrict_iff (k := Ω) (F := F) w' (b i)).mp (hb_int i hi)
    have hres_mem : res_z' ∈ w'.integers := by
      rw [hres_sum]; exact sum_mem fun i hi ↦ mul_mem (hL_mem i hi) (hR_mem i hi)
    have hev_eq : evalAtPlace hL w' ⟨res_z', hres_mem⟩ =
        evalAtPlace hF Q₁ ⟨reduceAtP hM P z', hred_int⟩ := by
      have hL_sum : (⟨res_z', hres_mem⟩ : w'.integers) =
          ∑ i ∈ s.attach,
            ⟨PrimeCorrField.leftHom v'nc (c' i.1), hL_mem i.1 i.2⟩ *
            ⟨PrimeCorrField.rightHom v'nc (b i.1), hR_mem i.1 i.2⟩ := by
        apply Subtype.ext; push_cast
        change res_z' = ∑ i ∈ s.attach,
          PrimeCorrField.leftHom v'nc (c' i.1) * PrimeCorrField.rightHom v'nc (b i.1)
        rw [hres_sum, ← Finset.sum_attach s]
      have hR_sum : (⟨reduceAtP hM P z', hred_int⟩ : Q₁.integers) =
          ∑ i ∈ s.attach,
            algebraMap Ω Q₁.integers (evalAtPlace hM P ⟨c' i.1, hc'_int i.1 i.2⟩) *
              ⟨b i.1, hb_int i.1 i.2⟩ := by
        apply Subtype.ext; push_cast
        change reduceAtP hM P z' = ∑ i ∈ s.attach,
          algebraMap Ω F (evalAtPlace hM P ⟨c' i.1, hc'_int i.1 i.2⟩) * b i.1
        rw [hred_z']
        exact Finset.sum_congr rfl fun i _ ↦ Algebra.smul_def _ _
      rw [hL_sum, hR_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul, map_mul, evalAtPlace_algebraMap,
        evalAtPlace_algHom_restrict hM hL (PrimeCorrField.leftHom v'nc) w' hw'P
          ⟨c' i.1, hc'_int i.1 i.2⟩ _,
        evalAtPlace_algHom_restrict hF hL (PrimeCorrField.rightHom v'nc) w' rfl
          ⟨b i.1, hb_int i.1 i.2⟩ _]
    have hres_ne : res_z' ≠ 0 := fun h0 ↦ hred_ev_ne <| by
      rw [← hev_eq, show (⟨res_z', hres_mem⟩ : w'.integers) = 0 from Subtype.ext h0, map_zero]
    have hval1 : w'.valuation res_z' = 1 :=
      le_antisymm (w'.mem_integers_iff.mp hres_mem)
        (not_lt.mp fun hlt ↦ hred_ev_ne (hev_eq ▸ (evalAtPlace_eq_zero_iff hL w' _).mpr hlt))
    exact ⟨hres_ne, ord_eq_zero_of_valuation_eq_one w' hres_ne hval1⟩
  obtain ⟨w₀, hw₀⟩ := Place.restrict_surjective (k := Ω) (F := M) (k' := Ω) (F' := L) hL P
  have hres_ne : res_z' ≠ 0 := (hw'_ord0 w₀ hw₀).1
  have hnrm_ne : Algebra.norm M res_z' ≠ 0 := (Algebra.norm_ne_zero_iff (R := M)).mpr hres_ne
  refine ⟨hnrm_ne, ?_⟩
  have h1 := Place.ord_norm M hM P (Units.mk0 res_z' hres_ne)
  rw [Units.val_mk0] at h1
  change P.ord (Algebra.norm M res_z') = 0
  rw [h1]
  refine Finset.sum_eq_zero fun w' hw' ↦ ?_
  rw [(hw'_ord0 w' ((Set.Finite.mem_toFinset _).mp hw')).2, mul_zero]

/-- Normalize a nonzero tensor `a ∈ M ⊗[Ω] F` at a place `P : Place Ω M` by a power of a
uniformizer `π` of `P` so its reduction at `P` is nonzero. -/
private theorem normalize_tensor_at_place (hM : IsFunctionField Ω M)
    [IsDomain (M ⊗[Ω] F)] [IsDomain (F ⊗[Ω] M)] (P : Place Ω M) (a : M ⊗[Ω] F)
    (ha0 : algebraMap (M ⊗[Ω] F) (DoubleField Ω M F) a ≠ 0) :
    let b := Module.Basis.ofVectorSpace Ω F
    ∃ (c : Module.Basis.ofVectorSpaceIndex Ω F →₀ M) (n : ℤ) (π : M),
      P.ord π = 1 ∧ π ≠ 0 ∧
      let c' := fun i ↦ π ^ (-n) * c i
      let a' : M ⊗[Ω] F := ∑ i ∈ c.support, c' i ⊗ₜ[Ω] b i
      let z' := algebraMap (M ⊗[Ω] F) (DoubleField Ω M F) a'
      ∃ (hc'_int : ∀ i ∈ c.support, c' i ∈ P.integers),
        z' = includeLeftDF Ω M F (π ^ (-n)) * algebraMap (M ⊗[Ω] F) (DoubleField Ω M F) a ∧
        z' ≠ 0 ∧
        swapDF Ω M F z' ∈ (constPlace F hM P).integers ∧
        reduceAtP hM P z' =
          ∑ i ∈ c.support.attach, evalAtPlace hM P ⟨c' i.1, hc'_int i.1 i.2⟩ • b i.1 ∧
        reduceAtP hM P z' ≠ 0 ∧
        (constPlace F hM P).ord (swapDF Ω M F z') = 0 := by
  classical
  let b := Module.Basis.ofVectorSpace Ω F
  obtain ⟨c, hc_eq⟩ := exists_finsupp_tmul_basis (M := M) b a
  have hc_ne : c ≠ 0 := fun h0 ↦ ha0 <| by
    rw [hc_eq, h0, Finsupp.sum_zero_index, map_zero]
  have hsupp_ne : c.support.Nonempty := Finsupp.support_nonempty_iff.mpr hc_ne
  let n : ℤ := c.support.inf' hsupp_ne fun i ↦ P.ord (c i)
  have hn_le : ∀ i ∈ c.support, n ≤ P.ord (c i) := fun i hi ↦ Finset.inf'_le _ hi
  obtain ⟨i₀, hi₀_mem, hi₀_eq⟩ := Finset.exists_mem_eq_inf' hsupp_ne fun i ↦ P.ord (c i)
  obtain ⟨π, hπ⟩ := Place.exists_isUniformizer P
  have hπ1 : P.ord π = 1 := (P.isUniformizer_iff_ord_eq_one).mp hπ
  have hπ0 : π ≠ 0 := fun h0 ↦ by rw [h0, P.ord_zero] at hπ1; omega
  let c' : Module.Basis.ofVectorSpaceIndex Ω F → M := fun i ↦ π ^ (-n) * c i
  have hc'_int : ∀ i ∈ c.support, c' i ∈ P.integers := fun i hi ↦ by
    rw [P.mem_integers_iff_ord_nonneg, P.ord_mul (zpow_ne_zero _ hπ0)
      (Finsupp.mem_support_iff.mp hi), P.ord_zpow π (-n), hπ1, mul_one]
    have := hn_le i hi; omega
  let a' : M ⊗[Ω] F := ∑ i ∈ c.support, c' i ⊗ₜ[Ω] b i
  let z' : DoubleField Ω M F := algebraMap (M ⊗[Ω] F) (DoubleField Ω M F) a'
  have hz'_eq : z' = includeLeftDF Ω M F (π ^ (-n)) *
      algebraMap (M ⊗[Ω] F) (DoubleField Ω M F) a := by
    change algebraMap (M ⊗[Ω] F) _ a' = includeLeftDF Ω M F (π ^ (-n)) * algebraMap (M ⊗[Ω] F) _ a
    rw [hc_eq, Finsupp.sum, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [algebraMap_tmul_eq, algebraMap_tmul_eq, show c' i = π ^ (-n) * c i from rfl,
      map_mul, mul_assoc]; rfl
  have hz'0 : z' ≠ 0 := by
    rw [hz'_eq]; exact mul_ne_zero ((map_ne_zero _).mpr (zpow_ne_zero _ hπ0)) ha0
  have hz'_int : swapDF Ω M F z' ∈ (constPlace F hM P).integers := by
    change swapDF Ω M F (algebraMap (M ⊗[Ω] F) _ a') ∈ _
    rw [map_sum, map_sum]
    refine sum_mem fun i hi ↦ ?_
    rw [algebraMap_tmul_eq, map_mul,
      show algebraMap M (DoubleField Ω M F) (c' i) = includeLeftDF Ω M F (c' i) from rfl,
      swapDF_includeLeft, swapDF_includeRight]
    refine mul_mem ?_ ((constPlace F hM P).algebraMap_mem_integers _)
    rw [Place.mem_integers_iff, constPlace_valuation_includeRight]
    exact P.mem_integers_iff.mp (hc'_int i hi)
  have hred_z' : reduceAtP hM P z' =
      ∑ i ∈ c.support.attach, evalAtPlace hM P ⟨c' i.1, hc'_int i.1 i.2⟩ • b i.1 := by
    change reduceAtP hM P (algebraMap (M ⊗[Ω] F) _ a') = _
    rw [map_sum, reduceAtP_sum hM P]
    rw [← Finset.sum_attach c.support]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hL : swapDF Ω M F (includeLeftDF Ω M F (c' i.1)) ∈ (constPlace F hM P).integers := by
      rw [swapDF_includeLeft, Place.mem_integers_iff, constPlace_valuation_includeRight]
      exact P.mem_integers_iff.mp (hc'_int i.1 i.2)
    have hR : swapDF Ω M F (includeRightDF Ω M F (b i.1)) ∈ (constPlace F hM P).integers := by
      rw [swapDF_includeRight]; exact (constPlace F hM P).algebraMap_mem_integers _
    rw [algebraMap_tmul_eq, show algebraMap M (DoubleField Ω M F) (c' i.1) =
        includeLeftDF Ω M F (c' i.1) from rfl,
      reduceAtP_mul hM P hL hR, reduceAtP_includeLeft hM P ⟨c' i.1, hc'_int i.1 i.2⟩,
      reduceAtP_includeRight, Algebra.smul_def]
  have hred_ne : reduceAtP hM P z' ≠ 0 := by
    intro h0; rw [hred_z'] at h0
    have hcoeff0 := congrArg (fun x ↦ b.repr x i₀) h0
    rw [map_zero, Finsupp.zero_apply, map_sum, Finsupp.finsetSum_apply] at hcoeff0
    have hsum_i0 : ∑ i ∈ c.support.attach,
        b.repr (evalAtPlace hM P ⟨c' i.1, hc'_int i.1 i.2⟩ • b i.1) i₀ =
        evalAtPlace hM P ⟨c' i₀, hc'_int i₀ hi₀_mem⟩ := by
      rw [Finset.sum_eq_single ⟨i₀, hi₀_mem⟩]
      · simp [b.repr_self]
      · intro i _ hne; simp [b.repr_self, show i.1 ≠ i₀ from fun h ↦ hne (Subtype.ext h)]
      · intro hnot; exact (hnot (Finset.mem_attach _ _)).elim
    rw [hsum_i0] at hcoeff0
    have hlt := (evalAtPlace_eq_zero_iff hM P ⟨c' i₀, hc'_int i₀ hi₀_mem⟩).mp hcoeff0
    have hc'0 : c' i₀ ≠ 0 := mul_ne_zero (zpow_ne_zero _ hπ0) (Finsupp.mem_support_iff.mp hi₀_mem)
    have hpos := (P.valuation_lt_one_iff_ord_pos hc'0).mp hlt
    rw [show c' i₀ = π ^ (-n) * c i₀ from rfl,
      P.ord_mul (zpow_ne_zero _ hπ0) (Finsupp.mem_support_iff.mp hi₀_mem),
      P.ord_zpow π (-n), hπ1, mul_one] at hpos
    omega
  exact ⟨c, n, π, hπ1, hπ0, hc'_int, hz'_eq, hz'0, hz'_int, hred_z', hred_ne,
    (reduceAtP_ne_zero_iff hM P hz'_int hz'0).mp hred_ne⟩

/-- Local intersection formula for a `P`-normalized integral tensor element. -/
private theorem localGraphInter_principal_normalized (hM : IsFunctionField Ω M)
    (hF : IsFunctionField Ω F) [IsDomain (M ⊗[Ω] F)] [IsDomain (F ⊗[Ω] M)]
    (f : F →ₐ[Ω] M) (P : Place Ω M) {ιIdx : Type*} (s : Finset ιIdx)
    (b : ιIdx → F) (c' : ιIdx → M) (hc'_int : ∀ i ∈ s, c' i ∈ P.integers)
    (hz'0 : algebraMap (M ⊗[Ω] F) (DoubleField Ω M F) (∑ i ∈ s, c' i ⊗ₜ[Ω] b i) ≠ 0)
    (hz'_int : swapDF Ω M F (algebraMap (M ⊗[Ω] F) (DoubleField Ω M F)
      (∑ i ∈ s, c' i ⊗ₜ[Ω] b i)) ∈ (constPlace F hM P).integers)
    (hred_z' : reduceAtP hM P (algebraMap (M ⊗[Ω] F) (DoubleField Ω M F)
      (∑ i ∈ s, c' i ⊗ₜ[Ω] b i)) =
      ∑ i ∈ s.attach, evalAtPlace hM P ⟨c' i.1, hc'_int i.1 i.2⟩ • b i.1)
    (hred_ne : reduceAtP hM P (algebraMap (M ⊗[Ω] F) (DoubleField Ω M F)
      (∑ i ∈ s, c' i ⊗ₜ[Ω] b i)) ≠ 0)
    (hev_z'_ne : evalAtGraph hM hF f
      ⟨algebraMap (M ⊗[Ω] F) (DoubleField Ω M F) (∑ i ∈ s, c' i ⊗ₜ[Ω] b i),
        (graphPlace hM hF f).2 _⟩ ≠ 0) :
    let hE := isFunctionField_doubleField (K := M) hF
    let a' : M ⊗[Ω] F := ∑ i ∈ s, c' i ⊗ₜ[Ω] b i
    let z' := algebraMap (M ⊗[Ω] F) (DoubleField Ω M F) a'
    localGraphInter hM hF f P (Divisor.principal hE (Units.mk0 z' hz'0)) =
      P.ord (evalAtGraph hM hF f ⟨z', (graphPlace hM hF f).2 a'⟩) := by
  classical
  dsimp only
  have _ : IsDomain (M ⊗[Ω] RatFunc Ω) :=
    isDomain_tensorProduct_of_isAlgClosed (K := M) (IsFunctionField.ratFunc Ω)
  have _ : IsDomain (RatFunc Ω ⊗[Ω] M) :=
    isDomain_tensorProduct_of_isAlgClosed (K := RatFunc Ω) hM
  let hRF := IsFunctionField.ratFunc Ω
  let hE := isFunctionField_doubleField (K := M) hF
  let hERF := isFunctionField_doubleField (K := M) hRF
  let Γ := graphPlace hM hF f
  let a' : M ⊗[Ω] F := ∑ i ∈ s, c' i ⊗ₜ[Ω] b i
  let z' : DoubleField Ω M F := algebraMap (M ⊗[Ω] F) (DoubleField Ω M F) a'
  let D' := Divisor.principal hE (Units.mk0 z' hz'0)
  have hΓ_ord0 : Γ.1.ord z' = 0 :=
    ord_eq_zero_of_valuation_eq_one Γ.1 hz'0
      (graphPlace_valuation_eq_one_of_evalAtGraph_ne_zero hM hF f ⟨z', Γ.2 a'⟩ hev_z'_ne)
  let T_poles : Finset (Place Ω F) :=
    s.biUnion fun i ↦ (Place.finite_setOf_ord_ne_zero hF (b i)).toFinset
  let T_red : Finset (Place Ω F) :=
    (Divisor.principal hF (Units.mk0 (reduceAtP hM P z') hred_ne)).support
  let T_div : Finset (Place Ω F) := D'.support.biUnion fun v ↦
    if hv : v ∈ Set.range (constPlace M hF) then {hv.choose}
    else
      let vnc : NonConstPlace Ω M F := ⟨v, (mem_nonConstPlace_iff hF v).mpr hv⟩
      let hL := PrimeCorrField.isFunctionField vnc hM hF
      have _ : FiniteDimensional M (PrimeCorrField vnc) := v.finiteDimensional_residueField hE
      ((Place.finite_setOf_restrict_eq (k' := Ω) (F' := PrimeCorrField vnc) Ω M P).toFinset).image
        (placeRestrictAlgHom hF hL (PrimeCorrField.rightHom vnc))
  let T : Finset (Place Ω F) := T_poles ∪ T_red ∪ T_div
  let Q : Place Ω F := placeRestrictAlgHom hF hM f P
  obtain ⟨x, hxQ, hxT⟩ := Q.exists_ord_eq_one_and_forall_mem_ord_eq_zero T
  obtain ⟨hx_tr, hx_sep⟩ := Q.transcendental_and_isSeparable_adjoin_of_ord_eq_one hF hxQ
  have _ : Algebra.IsSeparable Ω⟮x⟯ F := hx_sep
  let ι : RatFunc Ω →ₐ[Ω] F := IsFractionRing.liftAlgHom (g := Polynomial.aeval x)
    ((injective_iff_map_eq_zero _).mpr (transcendental_iff.mp hx_tr))
  let f₀ : RatFunc Ω →ₐ[Ω] M := f.comp ι
  let α : DoubleField Ω M (RatFunc Ω) →ₐ[M] DoubleField Ω M F := doubleMapRight (M := M) ι
  let _ : Algebra (RatFunc Ω) F := ι.toRingHom.toAlgebra
  have _ : IsScalarTower Ω (RatFunc Ω) F :=
    IsScalarTower.of_algebraMap_eq fun r ↦ (ι.commutes r).symm
  have _ : FiniteDimensional (RatFunc Ω) F := finiteDimensional_of_isFunctionField hRF hF ι
  let _ : Algebra (DoubleField Ω M (RatFunc Ω)) (DoubleField Ω M F) := α.toRingHom.toAlgebra
  have _ : IsScalarTower M (DoubleField Ω M (RatFunc Ω)) (DoubleField Ω M F) :=
    IsScalarTower.of_algebraMap_eq fun m ↦ (α.commutes m).symm
  have _ : FiniteDimensional (DoubleField Ω M (RatFunc Ω)) (DoubleField Ω M F) :=
    finiteDimensional_of_isFunctionField hERF hE α
  have _ : Algebra.IsSeparable (DoubleField Ω M (RatFunc Ω)) (DoubleField Ω M F) :=
    isSeparable_doubleMapRight_of_separating hM hF hx_tr
  let Γ₀ := graphPlace hM hRF f₀
  have hv'_nc : ∀ v' : Place M (DoubleField Ω M F),
      v'.restrict M (DoubleField Ω M (RatFunc Ω)) = Γ₀.1 →
      v' ∉ Set.range (constPlace M hF) := by
    intro v' hv' ⟨Q₁, hQ₁⟩
    apply (mem_nonConstPlace_iff hRF Γ₀.1).mp Γ₀.2
    refine ⟨Q₁.restrict Ω (RatFunc Ω), ?_⟩
    rw [← hv', ← hQ₁]
    exact (constPlace_restrict_doubleMapRight hM hRF hF ι Q₁).symm
  let zN : DoubleField Ω M (RatFunc Ω) := Algebra.norm (DoubleField Ω M (RatFunc Ω)) z'
  have hzN0 : zN ≠ 0 := (Algebra.norm_ne_zero_iff (R := DoubleField Ω M (RatFunc Ω))).mpr hz'0
  have hz'_int_over : ∀ v' : Place M (DoubleField Ω M F),
      v'.restrict M (DoubleField Ω M (RatFunc Ω)) = Γ₀.1 → z' ∈ v'.integers := fun v' hv' ↦
    ((mem_nonConstPlace_iff hF v').mpr (hv'_nc v' hv')) a'
  have hιX : ι RatFunc.X = x := by
    change IsFractionRing.liftAlgHom _ (algebraMap (Polynomial Ω) (RatFunc Ω) Polynomial.X) = x
    rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]; simp
  obtain ⟨hΓ_over, hΓ_ram1⟩ :=
    graphPlace_restrict_doubleMapRight hM hF f ι (fun _ ↦ rfl) hιX hx_tr
  obtain ⟨hzN_mem, hev_zN_res⟩ := evalAtGraph_norm_eq_mul_prod hERF hE
    (graphResidueEquivRes hM hRF f₀) (graphResidueEquivRes hM hF f) hΓ_over hΓ_ram1 z' (Γ.2 a')
    hz'_int_over
  let extra := ((Place.finite_setOf_restrict_eq (k' := M) (F' := DoubleField Ω M F)
      M (DoubleField Ω M (RatFunc Ω)) Γ₀.1).toFinset.erase Γ.1).attach
  have hev_zN : evalAtGraph hM hRF f₀ ⟨zN, hzN_mem⟩ =
      evalAtGraph hM hF f ⟨z', Γ.2 a'⟩ *
        ∏ v' ∈ extra,
          (Algebra.norm M (IsLocalRing.residue v'.1.integers
            ⟨z', hz'_int_over v'.1 ((Set.Finite.mem_toFinset _).mp
              (Finset.mem_of_mem_erase v'.2))⟩)) ^
            Place.ramificationIdx (DoubleField Ω M (RatFunc Ω)) v'.1 :=
    (evalAtGraph_eq_residue hM hRF f₀ ⟨zN, hzN_mem⟩).trans <|
      hev_zN_res.trans <| congrArg (· * _) (evalAtGraph_eq_residue hM hF f ⟨z', Γ.2 a'⟩).symm
  have hfact_ord0 : ∀ v' : Place M (DoubleField Ω M F),
      (hv' : v'.restrict M (DoubleField Ω M (RatFunc Ω)) = Γ₀.1) → v' ≠ Γ.1 →
      let nrm := Algebra.norm M (IsLocalRing.residue v'.integers ⟨z', hz'_int_over v' hv'⟩)
      nrm ≠ 0 ∧ P.ord nrm = 0 := fun v' hv' hne ↦
    extra_factor_ord_eq_zero hM hF f P s b c' hc'_int hred_ne hred_z'
      hxQ hx_tr
      (fun Q₁ hQ₁ ⟨i, hi, hord⟩ ↦ hxT Q₁ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨i, hi, (Set.Finite.mem_toFinset _).mpr hord⟩))) hQ₁)
      (fun Q₁ hQ₁ hord ↦ hxT Q₁ (Finset.mem_union_left _ (Finset.mem_union_right _ (by
        rw [Finsupp.mem_support_iff]
        change WeilDivisor.coeff (Divisor.principal hF (Units.mk0 (reduceAtP hM P z') hred_ne)) Q₁
          ≠ 0
        rw [Divisor.coeff_principal, Units.val_mk0]; exact hord))) hQ₁)
      v' hv' (hv'_nc v' hv') hne (hz'_int_over v' hv')
  have hextra_ne : ∏ v' ∈ extra,
      (Algebra.norm M (IsLocalRing.residue v'.1.integers
        ⟨z', hz'_int_over v'.1 ((Set.Finite.mem_toFinset _).mp
          (Finset.mem_of_mem_erase v'.2))⟩)) ^
        Place.ramificationIdx (DoubleField Ω M (RatFunc Ω)) v'.1 ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun v' _ ↦ pow_ne_zero _
      (hfact_ord0 v'.1 ((Set.Finite.mem_toFinset _).mp (Finset.mem_of_mem_erase v'.2))
        (Finset.ne_of_mem_erase v'.2)).1
  have hextra_ord : P.ord (∏ v' ∈ extra,
      (Algebra.norm M (IsLocalRing.residue v'.1.integers
        ⟨z', hz'_int_over v'.1 ((Set.Finite.mem_toFinset _).mp
          (Finset.mem_of_mem_erase v'.2))⟩)) ^
        Place.ramificationIdx (DoubleField Ω M (RatFunc Ω)) v'.1) = 0 := by
    rw [P.ord_prod extra fun v' _ ↦ pow_ne_zero _
      (hfact_ord0 v'.1 ((Set.Finite.mem_toFinset _).mp (Finset.mem_of_mem_erase v'.2))
        (Finset.ne_of_mem_erase v'.2)).1]
    refine Finset.sum_eq_zero fun v' _ ↦ ?_
    have hf0 := hfact_ord0 v'.1 ((Set.Finite.mem_toFinset _).mp (Finset.mem_of_mem_erase v'.2))
      (Finset.ne_of_mem_erase v'.2)
    rw [P.ord_pow _ _, hf0.2, mul_zero]
  have hev_zN_ne : evalAtGraph hM hRF f₀ ⟨zN, hzN_mem⟩ ≠ 0 := by
    rw [hev_zN]; exact mul_ne_zero hev_z'_ne hextra_ne
  have hΓ₀_ord0 : Γ₀.1.ord zN = 0 :=
    ord_eq_zero_of_valuation_eq_one Γ₀.1 hzN0
      (graphPlace_valuation_eq_one_of_evalAtGraph_ne_zero hM hRF f₀ ⟨zN, hzN_mem⟩ hev_zN_ne)
  have hord_eval_eq : P.ord (evalAtGraph hM hRF f₀ ⟨zN, hzN_mem⟩) =
      P.ord (evalAtGraph hM hF f ⟨z', Γ.2 a'⟩) := by
    rw [hev_zN, P.ord_mul hev_z'_ne hextra_ne, hextra_ord, add_zero]
  have hzN_red := reduceAtP_norm_doubleMapRight hM hRF hF P ι hz'_int
  have hzN_ordP : (constPlace (RatFunc Ω) hM P).ord (swapDF Ω M (RatFunc Ω) zN) = 0 :=
    (reduceAtP_ne_zero_iff hM P hzN_red.1 hzN0).mp (by
      rw [hzN_red.2]; exact (Algebra.norm_ne_zero_iff (R := RatFunc Ω)).mpr hred_ne)
  have hdiv_zN : Divisor.principal hERF (Units.mk0 zN hzN0) = algNormDiv hERF hE α D' := by
    symm
    exact (Divisor.norm_principal (DoubleField Ω M (RatFunc Ω)) hERF hE (Units.mk0 z' hz'0)).trans
      (congrArg (Divisor.principal hERF) (Units.ext (by
        rw [Algebra.coe_normUnits, Units.val_mk0, Units.val_mk0])))
  have hlgi_eq : localGraphInter hM hRF f₀ P (algNormDiv hERF hE α D') =
      localGraphInter hM hF f P D' := by
    conv_lhs => rw [WeilDivisor.eq_sum_coeff_smul_ofPoint D']
    conv_rhs => rw [WeilDivisor.eq_sum_coeff_smul_ofPoint D']
    rw [map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun v hvD ↦ ?_
    rw [map_zsmul, map_zsmul, map_zsmul]; congr 1
    refine localGraphInter_algNormDiv_ofPoint hM hF f P hxQ hx_tr v ?_ ?_ ?_
    · intro Q₁ hv_eq hQ₁
      refine hxT Q₁ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v, hvD, ?_⟩)) hQ₁
      rw [hv_eq, dite_eq_left ⟨Q₁, rfl⟩]
      have hch : (⟨Q₁, rfl⟩ : ∃ Q', constPlace M hF Q' = constPlace M hF Q₁).choose = Q₁ :=
        constPlace_injective (K := M) hF
          (⟨Q₁, rfl⟩ : ∃ Q', constPlace M hF Q' = constPlace M hF Q₁).choose_spec
      simp [hch]
    · intro vnc hvnc w hwP hQw
      refine hxT _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v, hvD, ?_⟩)) hQw
      rw [dite_eq_right (hvnc ▸ (mem_nonConstPlace_iff hF vnc.1).mp vnc.2)]
      subst hvnc
      exact Finset.mem_image.mpr ⟨w, (Set.Finite.mem_toFinset _).mpr hwP, rfl⟩
    · intro hv_over
      by_cases hvΓ : v = Γ.1
      · exact (Finsupp.mem_support_iff.mp hvD) (by
          change WeilDivisor.coeff (Divisor.principal hE (Units.mk0 z' hz'0)) v = 0
          rw [hvΓ, Divisor.coeff_principal, Units.val_mk0]; exact hΓ_ord0)
      · have hord0 := (hfact_ord0 v hv_over hvΓ).1
        have _ : FiniteDimensional M v.ResidueField := v.finiteDimensional_residueField hE
        have hv_val : v.valuation z' = 1 := by
          refine le_antisymm (v.mem_integers_iff.mp (hz'_int_over v hv_over))
            (not_lt.mp fun hlt ↦ ?_)
          have h0 : IsLocalRing.residue v.integers ⟨z', hz'_int_over v hv_over⟩ = 0 :=
            (IsLocalRing.residue_eq_zero_iff _).mpr
              (v.mem_maximalIdeal_iff_valuation_lt_one.mpr hlt)
          exact hord0 (by rw [h0, Algebra.norm_zero])
        exact (Finsupp.mem_support_iff.mp hvD) (by
          change WeilDivisor.coeff (Divisor.principal hE (Units.mk0 z' hz'0)) v = 0
          rw [Divisor.coeff_principal, Units.val_mk0]
          exact ord_eq_zero_of_valuation_eq_one v hz'0 hv_val)
  have hrf := localGraphInter_principal_ratFunc hM f₀ P (Units.mk0 zN hzN0) hΓ₀_ord0
  dsimp only at hrf
  rw [hdiv_zN, hlgi_eq] at hrf
  have hord0_u : (constPlace (RatFunc Ω) hM P).ord
      (swapDF Ω M (RatFunc Ω) (Units.mk0 zN hzN0 : DoubleField Ω M (RatFunc Ω))) = 0 := hzN_ordP
  have hev_u : evalAtGraph hM hRF f₀
      ⟨(Units.mk0 zN hzN0 : DoubleField Ω M (RatFunc Ω)),
        (graphPlace hM hRF f₀).1.mem_integers_iff_ord_nonneg.mpr hΓ₀_ord0.ge⟩ =
      evalAtGraph hM hRF f₀ ⟨zN, hzN_mem⟩ := rfl
  rw [hord0_u, add_zero, hev_u, hord_eval_eq] at hrf
  exact hrf

/-- Local intersection formula for an integral element `a ∈ M ⊗[Ω] F` not vanishing on `Γ_f`. -/
private theorem localGraphInter_principal_tensor_mem (hM : IsFunctionField Ω M)
    (hF : IsFunctionField Ω F) [IsDomain (M ⊗[Ω] F)] [IsDomain (F ⊗[Ω] M)]
    (f : F →ₐ[Ω] M) (P : Place Ω M) (a : M ⊗[Ω] F)
    (ha_ev : evalAtGraph hM hF f
      ⟨algebraMap (M ⊗[Ω] F) (DoubleField Ω M F) a, (graphPlace hM hF f).2 a⟩ ≠ 0) :
    let hE := isFunctionField_doubleField (K := M) hF
    let z := algebraMap (M ⊗[Ω] F) (DoubleField Ω M F) a
    have hz0 : z ≠ 0 := fun h0 ↦ ha_ev (by
      rw [show (⟨z, (graphPlace hM hF f).2 a⟩ : (graphPlace hM hF f).1.integers) = 0 from
        Subtype.ext h0, map_zero])
    localGraphInter hM hF f P (Divisor.principal hE (Units.mk0 z hz0)) +
      (constPlace F hM P).ord (swapDF Ω M F z) =
      P.ord (evalAtGraph hM hF f ⟨z, (graphPlace hM hF f).2 a⟩) := by
  classical
  dsimp only
  let hE := isFunctionField_doubleField (K := M) hF
  let Γ := graphPlace hM hF f
  let z := algebraMap (M ⊗[Ω] F) (DoubleField Ω M F) a
  have hz0 : z ≠ 0 := fun h0 ↦ ha_ev (by
    rw [show (⟨z, Γ.2 a⟩ : Γ.1.integers) = 0 from Subtype.ext h0, map_zero])
  let b := Module.Basis.ofVectorSpace Ω F
  obtain ⟨c, n, π, hπ1, hπ0, hc'_int, hz'_eq, hz'0, hz'_int, hred_z', hred_ne, hz'_ordP⟩ :=
    normalize_tensor_at_place hM P a hz0
  let c' : Module.Basis.ofVectorSpaceIndex Ω F → M := fun i ↦ π ^ (-n) * c i
  let a' : M ⊗[Ω] F := ∑ i ∈ c.support, c' i ⊗ₜ[Ω] b i
  let z' : DoubleField Ω M F := algebraMap (M ⊗[Ω] F) (DoubleField Ω M F) a'
  have hev_z' : evalAtGraph hM hF f ⟨z', Γ.2 a'⟩ =
      π ^ (-n) * evalAtGraph hM hF f ⟨z, Γ.2 a⟩ := by
    have hsub : (⟨z', Γ.2 a'⟩ : Γ.1.integers) =
        ⟨includeLeftDF Ω M F (π ^ (-n)), Γ.1.algebraMap_mem_integers _⟩ * ⟨z, Γ.2 a⟩ :=
      Subtype.ext hz'_eq
    rw [hsub, map_mul, evalAtGraph_includeLeft]
  have hev_z'_ne : evalAtGraph hM hF f ⟨z', Γ.2 a'⟩ ≠ 0 := by
    rw [hev_z']; exact mul_ne_zero (zpow_ne_zero _ hπ0) ha_ev
  have hgoal' := localGraphInter_principal_normalized hM hF f P c.support (fun i ↦ b i) c' hc'_int
    hz'0 hz'_int hred_z' hred_ne hev_z'_ne
  dsimp only at hgoal'
  have hdiv_eq : Divisor.principal hE (Units.mk0 z' hz'0) =
      Divisor.principal hE (Units.mk0 z hz0) := by
    have hu : Units.mk0 z' hz'0 =
        Units.mk0 (includeLeftDF Ω M F (π ^ (-n))) ((map_ne_zero _).mpr (zpow_ne_zero _ hπ0)) *
          Units.mk0 z hz0 := Units.ext hz'_eq
    rw [hu, Divisor.principal_mul,
      show Divisor.principal hE (Units.mk0 (includeLeftDF Ω M F (π ^ (-n))) _) = 0 from
        WeilDivisor.ext fun v ↦ by
          rw [Divisor.coeff_principal, Units.val_mk0, WeilDivisor.coeff_zero]
          exact v.ord_algebraMap _,
      zero_add]
  have hord_swap : (constPlace F hM P).ord (swapDF Ω M F z) = n := by
    rw [hz'_eq, map_mul, swapDF_includeLeft,
      (constPlace F hM P).ord_mul ((map_ne_zero _).mpr (zpow_ne_zero _ hπ0))
        ((map_ne_zero _).mpr hz0),
      constPlace_ord_includeRight, P.ord_zpow π (-n), hπ1, mul_one] at hz'_ordP
    omega
  rw [← hdiv_eq, hgoal', hev_z', P.ord_mul (zpow_ne_zero _ hπ0) ha_ev,
    P.ord_zpow π (-n), hπ1, mul_one, hord_swap]
  omega

/-- **General local intersection formula on the graph `Γ_f`**: for any finite morphism
`f : F →ₐ[Ω] M`, any place `P : Place Ω M`, and any unit `z : (DoubleField Ω M F)ˣ` with
`(graphPlace hM hF f).1.ord z = 0`,
`localGraphInter f P (div z) + (constPlace F hM P).ord (swapDF z) = P.ord (evalAtGraph f z)`. -/
theorem localGraphInter_principal (hM : IsFunctionField Ω M) (hF : IsFunctionField Ω F)
    [IsDomain (M ⊗[Ω] F)] [IsDomain (F ⊗[Ω] M)] (f : F →ₐ[Ω] M) (P : Place Ω M)
    (z : (DoubleField Ω M F)ˣ)
    (hz : (graphPlace hM hF f).1.ord (z : DoubleField Ω M F) = 0) :
    let hE := isFunctionField_doubleField (K := M) hF
    localGraphInter hM hF f P (Divisor.principal hE z) +
      (constPlace F hM P).ord (swapDF Ω M F z) =
      P.ord (evalAtGraph hM hF f
        ⟨z, (graphPlace hM hF f).1.mem_integers_iff_ord_nonneg.mpr hz.ge⟩) := by
  dsimp only
  let _hE := isFunctionField_doubleField (K := M) hF
  let _ : IsDedekindDomain (M ⊗[Ω] F) := isDedekindDomain_tensorProduct hF
  let Γ := graphPlace hM hF f
  let 𝔭 : IsDedekindDomain.HeightOneSpectrum (M ⊗[Ω] F) := Γ.1.center Γ.2
  have hΓ_ofPrime : Place.ofPrime M (DoubleField Ω M F) 𝔭 = Γ.1 :=
    Place.ofPrime_center M (DoubleField Ω M F) Γ.1 Γ.2
  have hmem_z : (z : DoubleField Ω M F) ∈ Γ.1.integers :=
    Γ.1.mem_integers_iff_ord_nonneg.mpr hz.ge
  obtain ⟨⟨a, ⟨b, hb_not⟩⟩, hab⟩ :=
    IsLocalization.surj 𝔭.asIdeal.primeCompl
      (⟨z, hΓ_ofPrime.symm ▸ hmem_z⟩ : (Place.ofPrime M (DoubleField Ω M F) 𝔭).integers)
  have hb_ev : evalAtGraph hM hF f ⟨algebraMap (M ⊗[Ω] F) _ b, Γ.2 b⟩ ≠ 0 := by
    intro h0
    have hlt := (evalAtGraph_eq_zero_iff hM hF f _).mp h0
    have hb0 : b ≠ 0 := fun h ↦ hb_not (h ▸ zero_mem _)
    have hb_mem : b ∈ 𝔭.asIdeal := by
      rw [Place.mem_center_asIdeal_iff_ord_pos Γ.1 Γ.2 hb0]
      have hb_img : algebraMap (M ⊗[Ω] F) (DoubleField Ω M F) b ≠ 0 := fun h ↦
        hb0 (IsFractionRing.injective (M ⊗[Ω] F) (DoubleField Ω M F) (h.trans (map_zero _).symm))
      exact (Γ.1.valuation_lt_one_iff_ord_pos hb_img).mp hlt
    exact hb_not hb_mem
  have hz_mul : (z : DoubleField Ω M F) * algebraMap (M ⊗[Ω] F) _ b =
      algebraMap (M ⊗[Ω] F) _ a := congrArg Subtype.val hab
  have ha_ev : evalAtGraph hM hF f ⟨algebraMap (M ⊗[Ω] F) _ a, Γ.2 a⟩ ≠ 0 := by
    have h1 : (⟨z, hmem_z⟩ : Γ.1.integers) * ⟨algebraMap (M ⊗[Ω] F) _ b, Γ.2 b⟩ =
        ⟨algebraMap (M ⊗[Ω] F) _ a, Γ.2 a⟩ := Subtype.ext hz_mul
    rw [← h1, map_mul]
    have hz_ev : evalAtGraph hM hF f ⟨z, hmem_z⟩ ≠ 0 := fun h0 ↦ by
      have hlt := (evalAtGraph_eq_zero_iff hM hF f ⟨z, hmem_z⟩).mp h0
      have hpos := (Γ.1.valuation_lt_one_iff_ord_pos z.ne_zero).mp hlt
      change Γ.1.ord (z : DoubleField Ω M F) = 0 at hz
      omega
    exact mul_ne_zero hz_ev hb_ev
  have ha0 : algebraMap (M ⊗[Ω] F) (DoubleField Ω M F) a ≠ 0 := fun h0 ↦ ha_ev (by
    rw [show (⟨algebraMap (M ⊗[Ω] F) _ a, Γ.2 a⟩ : Γ.1.integers) = 0 from Subtype.ext h0, map_zero])
  have hb0 : algebraMap (M ⊗[Ω] F) (DoubleField Ω M F) b ≠ 0 := fun h0 ↦ hb_ev (by
    rw [show (⟨algebraMap (M ⊗[Ω] F) _ b, Γ.2 b⟩ : Γ.1.integers) = 0 from Subtype.ext h0, map_zero])
  have hz_div : (z : DoubleField Ω M F) =
      algebraMap (M ⊗[Ω] F) _ a / algebraMap (M ⊗[Ω] F) _ b := eq_div_of_mul_eq hb0 hz_mul
  have hz_unit : z = Units.mk0 _ ha0 / Units.mk0 _ hb0 := Units.ext hz_div
  have hev_eq : evalAtGraph hM hF f
      ⟨z, (graphPlace hM hF f).1.mem_integers_iff_ord_nonneg.mpr hz.ge⟩ =
      evalAtGraph hM hF f ⟨algebraMap (M ⊗[Ω] F) _ a, Γ.2 a⟩ /
        evalAtGraph hM hF f ⟨algebraMap (M ⊗[Ω] F) _ b, Γ.2 b⟩ := by
    have h1 : (⟨z, hmem_z⟩ : Γ.1.integers) * ⟨algebraMap (M ⊗[Ω] F) _ b, Γ.2 b⟩ =
        ⟨algebraMap (M ⊗[Ω] F) _ a, Γ.2 a⟩ := Subtype.ext hz_mul
    exact eq_div_of_mul_eq hb_ev ((map_mul _ _ _).symm.trans (congrArg _ h1))
  have ha_form := localGraphInter_principal_tensor_mem hM hF f P a ha_ev
  have hb_form := localGraphInter_principal_tensor_mem hM hF f P b hb_ev
  dsimp only at ha_form hb_form
  rw [hev_eq, P.ord_div ha_ev hb_ev, hz_unit, Divisor.principal_div, map_sub, ← hz_unit, hz_div,
    map_div₀, (constPlace F hM P).ord_div ((map_ne_zero _).mpr ha0) ((map_ne_zero _).mpr hb0)]
  omega

end LocalGraphInterGeneral

end PaperLib.GaloisRepresentation.ModularNewform.RoquetteRosatiPositivity
