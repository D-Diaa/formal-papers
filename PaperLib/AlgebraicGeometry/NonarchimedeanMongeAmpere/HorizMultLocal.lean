module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.HorizMultIdentity

import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.LocalRing.Length
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Local Residue and Length Identification

Local residue-field and length lemmas on the affine chart `U₁ = D(s₁)` for a top-dimensional
special-fiber point `η` mapping to the Gauss point of `ℙ¹_R`.

## Main results

* `kv_tensor_unique_max_over_prime`: uniqueness of the maximal ideal `𝔮₀` of `κ(V_m) ⊗[C] D`
  lying over `p_η`, and a `κ(V_m)`-algebra equivalence between `(κ(V_m) ⊗[C] D) ⧸ 𝔮₀ ^ n₂`
  and `L_η ⧸ I_η`.
* `local_fiberMultiplicity_mul_residueDegree`: identifies the `κ(V_m)`-dimension of `L_η ⧸ I_η`
  with the product of `fiberMultiplicity η` and `specialFiberComponentDeg`.
* `kv_tensor_unique_max_and_finrank`: combines the above to express
  `Module.finrank κ(V_m) ((κ(V_m) ⊗[C] D) ⧸ 𝔮₀ ^ n₂)` as the product of the fiber multiplicity
  at `η` and the special-fiber component degree.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.projectiveLine
open AlgebraicGeometry.CurveDegree AlgebraicGeometry.CurveHorizontalMult
open AlgebraicGeometry.CurveHorizontalMultBridge AlgebraicGeometry.CurveHorizontalMultIdentity
open AlgebraicGeometry.CurveHorizontalMultScheme
open AlgebraicGeometry.CurveWeilCurve AlgebraicGeometry.FiberMultiplicity
open AlgebraicGeometry.GraphCompactification
open PaperLib.RingTheory
open scoped BigOperators TensorProduct

namespace AlgebraicGeometry.CurveHorizontalMultLocal

section LocalResidueAndLength

lemma unit_localization_of_comap {R D : Type u} [CommRing R] [CommRing D]
    (φ : R →+* D) {p₀ : Ideal R} {p_η : Ideal D} [p₀.IsPrime] [p_η.IsPrime]
    (hp_comap : p_η.comap φ = p₀) (s : p₀.primeCompl) :
    IsUnit (algebraMap D (Localization.AtPrime p_η) (φ s.1)) :=
  IsLocalization.map_units (Localization.AtPrime p_η)
    (⟨φ s.1, fun hmem ↦ s.2 (hp_comap ▸ (hmem : s.1 ∈ p_η.comap φ))⟩ : p_η.primeCompl)

private lemma polyGaussPrime_eq_map_C (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] :
    polyGaussPrime (NormedField.valuationSubring K) =
      (IsLocalRing.maximalIdeal (NormedField.valuationSubring K)).map Polynomial.C := by
  let R := NormedField.valuationSubring K
  ext P
  constructor
  · intro hP
    rw [Polynomial.as_sum_support_C_mul_X_pow P]
    refine Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_right _ _ ?_
    exact Ideal.mem_map_of_mem _ ((mem_polyGaussPrime_iff P).mp hP i)
  · intro hP
    induction hP using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨r, hr, rfl⟩ := hx
      rw [mem_polyGaussPrime_iff]
      intro i
      rcases i with _ | i
      · simpa using hr
      · simp
    | zero => exact (polyGaussPrime R).zero_mem
    | add _ _ _ _ ha hb => exact (polyGaussPrime R).add_mem ha hb
    | smul Q _ _ hx => exact (polyGaussPrime R).mul_mem_left Q hx

lemma vmToLη_maximalIdeal_le {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {D : Type u} [CommRing D]
    (φ : Polynomial (NormedField.valuationSubring K) →+* D)
    (p_η : Ideal D) [p_η.IsPrime]
    (hp_comap : p_η.comap φ = polyGaussPrime (NormedField.valuationSubring K)) :
    let R := NormedField.valuationSubring K
    let p₀ := polyGaussPrime R
    let Vm := Localization.AtPrime p₀
    let L_η := Localization.AtPrime p_η
    let _ : Algebra R D := (φ.comp Polynomial.C).toAlgebra
    let I_η : Ideal L_η := (IsLocalRing.maximalIdeal R).map (algebraMap R L_η)
    let hunit : ∀ s : p₀.primeCompl, IsUnit (algebraMap D L_η (φ s.1)) :=
      unit_localization_of_comap φ hp_comap
    let vmToLη : Vm →+* L_η := IsLocalization.lift (g := (algebraMap D L_η).comp φ) hunit
    (IsLocalRing.maximalIdeal Vm).map vmToLη ≤ I_η := by
  intro R p₀ Vm L_η _ I_η hunit vmToLη
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (p := p₀), Ideal.map_map,
    Ideal.map_le_iff_le_comap]
  intro P hP
  have hP_map : P ∈ (IsLocalRing.maximalIdeal R).map Polynomial.C :=
    (polyGaussPrime_eq_map_C K) ▸ hP
  clear hP
  rw [Ideal.mem_comap, RingHom.comp_apply]
  change vmToLη (algebraMap (Polynomial R) Vm P) ∈ I_η
  rw [IsLocalization.lift_eq, RingHom.comp_apply]
  induction hP_map using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨r, hr, rfl⟩ := hx
    exact Ideal.mem_map_of_mem _ hr
  | zero => simp [I_η.zero_mem]
  | add _ _ _ _ ha hb => simp only [map_add]; exact I_η.add_mem ha hb
  | smul Q _ _ hx =>
    rw [smul_eq_mul, map_mul, map_mul]
    exact I_η.mul_mem_left _ hx

/-- The local ring homomorphism `(κ[t]_0)^...` (model `V_m →+* 𝒪_{𝒳, η}`) induced by `φ`. -/
noncomputable def vmToLηHom {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {D : Type u} [CommRing D]
    (φ : Polynomial (NormedField.valuationSubring K) →+* D)
    (p_η : Ideal D) [p_η.IsPrime]
    (hp_comap : p_η.comap φ = polyGaussPrime (NormedField.valuationSubring K)) :
    Localization.AtPrime (polyGaussPrime (NormedField.valuationSubring K)) →+*
      Localization.AtPrime p_η :=
  IsLocalization.lift (g := (algebraMap D (Localization.AtPrime p_η)).comp φ)
    (unit_localization_of_comap φ hp_comap)

/-- The residue field map `κ(V_m) →+* 𝒪_{𝒳, η} ⧸ m_R 𝒪_{𝒳, η}` induced by `vmToLηHom`. -/
noncomputable def κVmToQuotIηHom {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {D : Type u} [CommRing D]
    (φ : Polynomial (NormedField.valuationSubring K) →+* D)
    (p_η : Ideal D) [p_η.IsPrime]
    (hp_comap : p_η.comap φ = polyGaussPrime (NormedField.valuationSubring K)) :
    IsLocalRing.ResidueField
        (Localization.AtPrime (polyGaussPrime (NormedField.valuationSubring K))) →+*
      Localization.AtPrime p_η ⧸
        (IsLocalRing.maximalIdeal (NormedField.valuationSubring K)).map
          ((algebraMap D (Localization.AtPrime p_η)).comp (φ.comp Polynomial.C)) :=
  Ideal.Quotient.lift
    (IsLocalRing.maximalIdeal
      (Localization.AtPrime (polyGaussPrime (NormedField.valuationSubring K))))
    ((Ideal.Quotient.mk _).comp (vmToLηHom φ p_η hp_comap))
    (fun _ hx ↦ Ideal.Quotient.eq_zero_iff_mem.mpr
      (vmToLη_maximalIdeal_le φ p_η hp_comap (Ideal.mem_map_of_mem _ hx)))

lemma mem_chart1_and_comap_of_eq_gaussPoint {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {𝒳 : Scheme.{u}}
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    (M : InvertibleSheaf 𝒳) (s₀ s₁ : Γ(M.obj, ⊤))
    (hcov : M.obj.nonvanishingLocus s₀ ⊔ M.obj.nonvanishingLocus s₁ = ⊤)
    (hU₁_aff : IsAffineOpen (M.obj.nonvanishingLocus s₁)) {η : 𝒳}
    (hψη : pairToProjectiveLine (NormedField.valuationSubring K) M s₀ s₁ hcov η =
      baseChangeProjMap (NormedField.valuationSubring K)
        (IsLocalRing.ResidueField (NormedField.valuationSubring K))
        (genericPoint (projectiveLine
          (IsLocalRing.ResidueField (NormedField.valuationSubring K))))) :
    ∃ hη_U₁ : η ∈ M.obj.nonvanishingLocus s₁,
      (hU₁_aff.primeIdealOf ⟨η, hη_U₁⟩).asIdeal.comap
        (modelChart1PolyHom (R := NormedField.valuationSubring K) M s₀ s₁ hcov) =
        polyGaussPrime (NormedField.valuationSubring K) := by
  let R := NormedField.valuationSubring K
  let U₁ := M.obj.nonvanishingLocus s₁
  let ψ := pairToProjectiveLine R M s₀ s₁ hcov
  let W₁ := Proj.basicOpen (plGrading R) (coord R 1)
  have hpre : ψ ⁻¹ᵁ W₁ = U₁ := pairToProjectiveLine_preimage_basicOpen R M s₀ s₁ hcov 1
  have hξ_rng : baseChangeProjMap R (IsLocalRing.ResidueField R)
      (genericPoint (projectiveLine (IsLocalRing.ResidueField R))) ∈
      (polynomialChartι R 1).opensRange := by
    rw [← polynomialChartι_one_gaussPoint K]
    exact ⟨⟨polyGaussPrime R, isPrime_polyGaussPrime R⟩, rfl⟩
  rw [opensRange_polynomialChartι] at hξ_rng
  have hη_U₁ : η ∈ U₁ := by
    rw [← hpre]
    change ψ η ∈ W₁
    rw [hψη]
    exact hξ_rng
  refine ⟨hη_U₁, ?_⟩
  let q : Spec Γ(𝒳, M.obj.nonvanishingLocus s₁) := hU₁_aff.primeIdealOf ⟨η, hη_U₁⟩
  let φ := modelChart1PolyHom (R := R) M s₀ s₁ hcov
  have hfac := specMap_modelChart1PolyHom_comp_polynomialChartι (R := R) M s₀ s₁ hcov hU₁_aff
  have hpt : polynomialChartι R 1 ((Spec.map (CommRingCat.ofHom φ)) q) =
      polynomialChartι R 1 ⟨polyGaussPrime R, isPrime_polyGaussPrime R⟩ := by
    change (Spec.map (CommRingCat.ofHom φ) ≫ polynomialChartι R 1) q = _
    rw [hfac, Scheme.Hom.comp_apply,
      hU₁_aff.fromSpec_primeIdealOf ⟨η, hη_U₁⟩, hψη, polynomialChartι_one_gaussPoint K]
  have hspec_eq : (Spec.map (CommRingCat.ofHom φ)) q =
      ⟨polyGaussPrime R, isPrime_polyGaussPrime R⟩ :=
    (polynomialChartι R 1).isOpenEmbedding.injective hpt
  exact congrArg PrimeSpectrum.asIdeal hspec_eq

private lemma finrank_fieldRange_congr_equiv {A B C D : Type*} [Field A] [Field B] [Field C]
    [Field D] (e₁ : A ≃+* C) (e₂ : B ≃+* D) (f : A →+* B) (g : C →+* D)
    (hcompat : ∀ x : A, e₂ (f x) = g (e₁ x)) :
    Module.finrank f.fieldRange B = Module.finrank g.fieldRange D := by
  let _ : Algebra f.fieldRange B := inferInstance
  let _ : Algebra g.fieldRange D := inferInstance
  have hmem : ∀ y : f.fieldRange, (e₂ y.1) ∈ g.fieldRange := by
    rintro ⟨_, a, rfl⟩
    exact ⟨e₁ a, (hcompat a).symm⟩
  let e_sub : f.fieldRange ≃+* g.fieldRange :=
    { toFun := fun y ↦ ⟨e₂ y.1, hmem y⟩
      invFun := fun z ↦ ⟨e₂.symm z.1, by
        obtain ⟨c, hc⟩ := z.2
        refine ⟨e₁.symm c, ?_⟩
        apply e₂.injective
        rw [hcompat, e₁.apply_symm_apply, hc, e₂.apply_symm_apply]⟩
      left_inv := fun y ↦ Subtype.ext (e₂.symm_apply_apply y.1)
      right_inv := fun z ↦ Subtype.ext (e₂.apply_symm_apply z.1)
      map_mul' := fun x y ↦ Subtype.ext (e₂.map_mul x.1 y.1)
      map_add' := fun x y ↦ Subtype.ext (e₂.map_add x.1 y.1) }
  exact Algebra.finrank_eq_of_equiv_equiv e_sub e₂ (RingHom.ext fun _ ↦ rfl)

private lemma finrank_eq_fieldRange_of_hom {A B : Type*} [Field A] [Field B] (f : A →+* B) :
    let _ : Algebra A B := f.toAlgebra
    Module.finrank A B = Module.finrank f.fieldRange B := by
  let _ : Algebra A B := f.toAlgebra
  let e₁ : A ≃+* f.fieldRange :=
    { toFun := fun a ↦ ⟨f a, a, rfl⟩
      invFun := fun b ↦ b.2.choose
      left_inv := fun a ↦ f.injective (⟨f a, a, rfl⟩ : f.fieldRange).2.choose_spec
      right_inv := fun b ↦ Subtype.ext b.2.choose_spec
      map_mul' := fun x y ↦ Subtype.ext (f.map_mul x y)
      map_add' := fun x y ↦ Subtype.ext (f.map_add x y) }
  exact Algebra.finrank_eq_of_equiv_equiv e₁ (RingEquiv.refl B) (RingHom.ext fun _ ↦ rfl)

private lemma finrank_residueField_eq_fiber_residueDegree {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    (M : InvertibleSheaf 𝒳) (s₀ s₁ : Γ(M.obj, ⊤))
    (hcov : M.obj.nonvanishingLocus s₀ ⊔ M.obj.nonvanishingLocus s₁ = ⊤)
    (hU₁_aff : IsAffineOpen (M.obj.nonvanishingLocus s₁)) {η : 𝒳}
    (hη : η ∈ topSpecialFiberPoints K 𝒳)
    (hη_U₁ : η ∈ M.obj.nonvanishingLocus s₁)
    (hp_comap : (hU₁_aff.primeIdealOf ⟨η, hη_U₁⟩).asIdeal.comap
      (modelChart1PolyHom (R := NormedField.valuationSubring K) M s₀ s₁ hcov) =
      polyGaussPrime (NormedField.valuationSubring K)) :
    let R := NormedField.valuationSubring K
    let p₀ := polyGaussPrime R
    let p_η := (hU₁_aff.primeIdealOf ⟨η, hη_U₁⟩).asIdeal
    let _ : Algebra p₀.ResidueField p_η.ResidueField :=
      (Ideal.ResidueField.map p₀ p_η
        (modelChart1PolyHom (R := R) M s₀ s₁ hcov) hp_comap.symm).toAlgebra
    (Module.finrank p₀.ResidueField p_η.ResidueField : ℤ) =
      @specialFiberComponentDeg K _ _ 𝒳 _ h𝒳.isProper_model η hη.choose M := by
  let _ : IsProper (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) := h𝒳.isProper_model
  let R := NormedField.valuationSubring K
  let κ := IsLocalRing.ResidueField R
  let PR := projectiveLine R
  let ψ := pairToProjectiveLine R M s₀ s₁ hcov
  let p₀ := polyGaussPrime R
  let D := Γ(𝒳, M.obj.nonvanishingLocus s₁)
  let φ := modelChart1PolyHom (R := R) M s₀ s₁ hcov
  let q₁ : Spec D := hU₁_aff.primeIdealOf ⟨η, hη_U₁⟩
  let p_η : Ideal D := q₁.asIdeal
  have _ : p₀.IsPrime := isPrime_polyGaussPrime R
  have _ : p_η.IsPrime := q₁.isPrime
  let q₀ : Spec (.of (Polynomial R)) := (Spec.map (CommRingCat.ofHom φ)) q₁
  have hq₀_as : q₀.asIdeal = p₀ := hp_comap
  have _ : q₀.asIdeal.IsPrime := q₀.isPrime
  have hq₀_eq : q₀ = ⟨p₀, isPrime_polyGaussPrime R⟩ := PrimeSpectrum.ext hq₀_as
  have hfac := specMap_modelChart1PolyHom_comp_polynomialChartι (R := R) M s₀ s₁ hcov hU₁_aff
  have hq₁_from : hU₁_aff.fromSpec q₁ = η := hU₁_aff.fromSpec_primeIdealOf ⟨η, hη_U₁⟩
  have hq₀_ι : polynomialChartι R 1 q₀ =
      baseChangeProjMap R κ (genericPoint (projectiveLine κ)) := by
    rw [hq₀_eq]
    exact polynomialChartι_one_gaussPoint K
  have hψη : ψ η = baseChangeProjMap R κ (genericPoint (projectiveLine κ)) := by
    calc ψ η = (hU₁_aff.fromSpec ≫ ψ) q₁ := by rw [Scheme.Hom.comp_apply, hq₁_from]
      _ = (Spec.map (CommRingCat.ofHom φ) ≫ polynomialChartι R 1) q₁ := by rw [hfac]
      _ = polynomialChartι R 1 q₀ := rfl
      _ = _ := hq₀_ι
  rw [specialFiberComponentDeg_of_pair 𝒳 M s₀ s₁ hcov hη]
  dsimp only [R, ψ] at hψη ⊢
  split_ifs with h
  swap
  · exact absurd hψη h
  congr 1
  rw [finrank_eq_fieldRange_of_hom]
  let e₀ : p₀.ResidueField ≃+* q₀.asIdeal.ResidueField :=
    RingEquiv.ofBijective (Ideal.ResidueField.map p₀ q₀.asIdeal (RingHom.id _) hq₀_as.symm)
      ⟨RingHom.injective _, fun y ↦ by
        refine ⟨Ideal.ResidueField.map q₀.asIdeal p₀ (RingHom.id _) hq₀_as y, ?_⟩
        have hid : (Ideal.ResidueField.map p₀ q₀.asIdeal (RingHom.id _) hq₀_as.symm).comp
            (Ideal.ResidueField.map q₀.asIdeal p₀ (RingHom.id _) hq₀_as) = RingHom.id _ := by
          apply Ideal.ResidueField.ringHom_ext
          apply RingHom.ext; intro x
          have h1 := Ideal.ResidueField.map_algebraMap q₀.asIdeal p₀ (RingHom.id _) hq₀_as x
          have h2 := Ideal.ResidueField.map_algebraMap p₀ q₀.asIdeal (RingHom.id _) hq₀_as.symm
            ((RingHom.id _) x)
          rw [RingHom.comp_apply]
          exact (congrArg (Ideal.ResidueField.map p₀ q₀.asIdeal (RingHom.id _) hq₀_as.symm)
            h1).trans h2
        exact RingHom.congr_fun hid y⟩
  let ι := polynomialChartι R 1
  have _ : IsIso (ι.residueFieldMap q₀) := inferInstance
  have _ : IsIso (hU₁_aff.fromSpec.residueFieldMap q₁) := inferInstance
  have hι_ψ : ι q₀ = ψ η := hq₀_ι.trans hψη.symm
  let e₁ : p₀.ResidueField ≃+* PR.residueField (ψ η) :=
    e₀.trans
      (((Scheme.Spec.residueFieldIso (.of (Polynomial R)) q₀).symm.commRingCatIsoToRingEquiv).trans
        (((asIso (ι.residueFieldMap q₀)).symm.commRingCatIsoToRingEquiv).trans
          ((PR.residueFieldCongr hι_ψ).commRingCatIsoToRingEquiv)))
  let e₂_symm : 𝒳.residueField η ≃+* p_η.ResidueField :=
    ((𝒳.residueFieldCongr hq₁_from.symm).commRingCatIsoToRingEquiv).trans
      (((asIso (hU₁_aff.fromSpec.residueFieldMap q₁)).commRingCatIsoToRingEquiv).trans
        ((Scheme.Spec.residueFieldIso D q₁).commRingCatIsoToRingEquiv))
  let e₂ : p_η.ResidueField ≃+* 𝒳.residueField η := e₂_symm.symm
  refine finrank_fieldRange_congr_equiv e₁ e₂ _ _ fun x ↦ ?_
  apply e₂_symm.injective
  have hl : e₂_symm (e₂ (Ideal.ResidueField.map p₀ p_η φ hp_comap.symm x)) =
      Ideal.ResidueField.map p₀ p_η φ hp_comap.symm x :=
    e₂_symm.apply_symm_apply _
  rw [hl]
  have key : (Spec.map (CommRingCat.ofHom φ)).residueFieldMap q₁ =
      (Scheme.Spec.residueFieldIso (.of (Polynomial R)) q₀).hom ≫
        CommRingCat.ofHom (Ideal.ResidueField.map q₀.asIdeal q₁.asIdeal φ rfl) ≫
        (Scheme.Spec.residueFieldIso D q₁).inv := by
    ext y
    obtain ⟨a, rfl⟩ := (Spec (.of (Polynomial R))).residue_surjective q₀ y
    have h := ConcreteCategory.congr_hom
      (Scheme.residue_residueFieldMap (Spec.map (CommRingCat.ofHom φ)) q₁) a
    rw [CommRingCat.comp_apply, CommRingCat.comp_apply] at h
    exact h.trans (congrArg (IsLocalRing.residue _)
      (Scheme.localRingHom_comp_stalkIso_apply (CommRingCat.ofHom φ) q₁ a).symm)
  have hcomp0 : (Ideal.ResidueField.map q₀.asIdeal q₁.asIdeal φ rfl).comp e₀.toRingHom =
      Ideal.ResidueField.map p₀ p_η φ hp_comap.symm := by
    apply Ideal.ResidueField.ringHom_ext
    apply RingHom.ext; intro a
    have h1 := Ideal.ResidueField.map_algebraMap p₀ q₀.asIdeal (RingHom.id _) hq₀_as.symm a
    have h2 := Ideal.ResidueField.map_algebraMap q₀.asIdeal q₁.asIdeal φ rfl ((RingHom.id _) a)
    have h3 := Ideal.ResidueField.map_algebraMap p₀ p_η φ hp_comap.symm a
    rw [RingHom.comp_apply]
    change Ideal.ResidueField.map q₀.asIdeal q₁.asIdeal φ rfl
      (Ideal.ResidueField.map p₀ q₀.asIdeal (RingHom.id _) hq₀_as.symm
        (algebraMap (Polynomial R) p₀.ResidueField a)) = _
    exact (congrArg (Ideal.ResidueField.map q₀.asIdeal q₁.asIdeal φ rfl) h1).trans
      (h2.trans h3.symm)
  let z₀ := (Scheme.Spec.residueFieldIso (.of (Polynomial R)) q₀).inv (e₀ x)
  have hz₀ : (Scheme.Spec.residueFieldIso (.of (Polynomial R)) q₀).hom z₀ = e₀ x :=
    (Scheme.Spec.residueFieldIso (.of (Polynomial R)) q₀).inv_hom_id_apply (e₀ x)
  have hspec_x : (Scheme.Spec.residueFieldIso D q₁).hom
      (((Spec.map (CommRingCat.ofHom φ)).residueFieldMap q₁).hom z₀) =
      Ideal.ResidueField.map p₀ p_η φ hp_comap.symm x := by
    have hk := ConcreteCategory.congr_hom key z₀
    simp only [CommRingCat.comp_apply, hz₀] at hk
    have hk2 : (Scheme.Spec.residueFieldIso D q₁).hom
        (((Spec.map (CommRingCat.ofHom φ)).residueFieldMap q₁).hom z₀) =
        Ideal.ResidueField.map q₀.asIdeal q₁.asIdeal φ rfl (e₀ x) := by
      rw [hk, CommRingCat.comp_apply, (Scheme.Spec.residueFieldIso D q₁).inv_hom_id_apply]
      rfl
    exact hk2.trans (RingHom.congr_fun hcomp0 x)
  let w₀ : PR.residueField (ι q₀) := (asIso (ι.residueFieldMap q₀)).inv z₀
  have hw₀ : (ι.residueFieldMap q₀).hom w₀ = z₀ :=
    (asIso (ι.residueFieldMap q₀)).inv_hom_id_apply z₀
  have he₁_eq : e₁ x = (PR.residueFieldCongr hι_ψ).hom w₀ := rfl
  have hnat : ∀ (a b : 𝒳) (hab : a = b) (z : PR.residueField (ψ a)),
      (𝒳.residueFieldCongr hab).hom ((ψ.residueFieldMap a).hom z) =
        (ψ.residueFieldMap b).hom ((PR.residueFieldCongr (congrArg ψ hab)).hom z) := by
    rintro a _ rfl z; simp
  have hψ_from : ι q₀ = ψ (hU₁_aff.fromSpec q₁) := by
    calc ι q₀ = (Spec.map (CommRingCat.ofHom φ) ≫ ι) q₁ := rfl
      _ = (hU₁_aff.fromSpec ≫ ψ) q₁ := by rw [hfac]
      _ = ψ (hU₁_aff.fromSpec q₁) := rfl
  have hstep1 : (𝒳.residueFieldCongr hq₁_from.symm).hom ((ψ.residueFieldMap η).hom (e₁ x)) =
      (ψ.residueFieldMap (hU₁_aff.fromSpec q₁)).hom
        ((PR.residueFieldCongr hψ_from).hom w₀) := by
    rw [he₁_eq, hnat η (hU₁_aff.fromSpec q₁) hq₁_from.symm ((PR.residueFieldCongr hι_ψ).hom w₀)]
    congr 1
    have ht : (PR.residueFieldCongr hι_ψ).hom ≫
        (PR.residueFieldCongr (congrArg ψ hq₁_from.symm)).hom =
        (PR.residueFieldCongr hψ_from).hom :=
      congrArg Iso.hom (Scheme.residueFieldCongr_trans hι_ψ (congrArg ψ hq₁_from.symm))
    rw [← CommRingCat.comp_apply, ht]
  have hstep2 : (hU₁_aff.fromSpec.residueFieldMap q₁).hom
      ((𝒳.residueFieldCongr hq₁_from.symm).hom ((ψ.residueFieldMap η).hom (e₁ x))) =
      ((Spec.map (CommRingCat.ofHom φ)).residueFieldMap q₁).hom z₀ := by
    rw [hstep1]
    have hc1' : (hU₁_aff.fromSpec.residueFieldMap q₁).hom
          ((ψ.residueFieldMap (hU₁_aff.fromSpec q₁)).hom
            ((PR.residueFieldCongr hψ_from).hom w₀)) =
        ((hU₁_aff.fromSpec ≫ ψ).residueFieldMap q₁).hom
          ((PR.residueFieldCongr hψ_from).hom w₀) :=
      (ConcreteCategory.congr_hom
        (Scheme.residueFieldMap_comp hU₁_aff.fromSpec ψ q₁)
        ((PR.residueFieldCongr hψ_from).hom w₀)).symm
    have hmap_congr : ∀ (f₁ f₂ : Spec D ⟶ PR) (hf : f₁ = f₂)
        (z : PR.residueField (f₂ q₁)),
        (f₁.residueFieldMap q₁).hom
          ((PR.residueFieldCongr (congrArg (fun g : Spec D ⟶ PR ↦ g q₁) hf.symm)).hom z) =
          (f₂.residueFieldMap q₁).hom z := by
      rintro f₁ _ rfl z; simp
    have hcon := hmap_congr (hU₁_aff.fromSpec ≫ ψ) (Spec.map (CommRingCat.ofHom φ) ≫ ι)
      hfac.symm w₀
    have hcon'' : ((Spec.map (CommRingCat.ofHom φ) ≫ ι).residueFieldMap q₁).hom w₀ =
        ((Spec.map (CommRingCat.ofHom φ)).residueFieldMap q₁).hom
          ((ι.residueFieldMap q₀).hom w₀) :=
      ConcreteCategory.congr_hom
        (Scheme.residueFieldMap_comp (Spec.map (CommRingCat.ofHom φ)) ι q₁) w₀
    calc (hU₁_aff.fromSpec.residueFieldMap q₁).hom
          ((ψ.residueFieldMap (hU₁_aff.fromSpec q₁)).hom
            ((PR.residueFieldCongr hψ_from).hom w₀))
        = ((hU₁_aff.fromSpec ≫ ψ).residueFieldMap q₁).hom
            ((PR.residueFieldCongr hψ_from).hom w₀) := hc1'
      _ = ((Spec.map (CommRingCat.ofHom φ) ≫ ι).residueFieldMap q₁).hom w₀ := hcon
      _ = ((Spec.map (CommRingCat.ofHom φ)).residueFieldMap q₁).hom
            ((ι.residueFieldMap q₀).hom w₀) := hcon''
      _ = ((Spec.map (CommRingCat.ofHom φ)).residueFieldMap q₁).hom z₀ := by rw [hw₀]
  symm
  change (Scheme.Spec.residueFieldIso D q₁).hom
      ((hU₁_aff.fromSpec.residueFieldMap q₁).hom
        ((𝒳.residueFieldCongr hq₁_from.symm).hom ((ψ.residueFieldMap η).hom (e₁ x)))) = _
  rw [hstep2, hspec_x]

private lemma length_quotient_eq_of_ringEquiv {A B : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* B) (I : Ideal A) :
    Module.length A (A ⧸ I) = Module.length B (B ⧸ I.map e.toRingHom) := by
  have _ : RingHomSurjective e.toRingHom := ⟨e.surjective⟩
  let f : (A ⧸ I) →ₛₗ[e.toRingHom] (B ⧸ I.map e.toRingHom) :=
    { toFun := Ideal.quotientMap (I.map e.toRingHom) e.toRingHom Ideal.le_comap_map
      map_add' := fun x y ↦ map_add (Ideal.quotientMap _ _ _) x y
      map_smul' := fun a x ↦ by
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
        change Ideal.quotientMap _ _ _ (Ideal.Quotient.mk I (a * y)) =
          e a • Ideal.quotientMap _ _ _ (Ideal.Quotient.mk I y)
        rw [Ideal.quotientMap_mk, Ideal.quotientMap_mk, map_mul]
        rfl }
  have hbij : Function.Bijective f := by
    let g := Ideal.quotientMap I e.symm.toRingHom fun x hx ↦ by
      rw [Ideal.mem_comap]
      obtain ⟨y, hy, hyx⟩ := (Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective).mp hx
      simpa [← hyx] using hy
    have hf_mk : ∀ a : A, f (Ideal.Quotient.mk I a) =
        Ideal.Quotient.mk (I.map e.toRingHom) (e a) := fun _ ↦ rfl
    have hg_mk : ∀ b : B, g (Ideal.Quotient.mk (I.map e.toRingHom) b) =
        Ideal.Quotient.mk I (e.symm b) := fun _ ↦ rfl
    refine ⟨fun x₁ x₂ h ↦ ?_, fun y ↦ ⟨g y, ?_⟩⟩
    · have h1 := congrArg g h
      obtain ⟨a₁, rfl⟩ := Ideal.Quotient.mk_surjective x₁
      obtain ⟨a₂, rfl⟩ := Ideal.Quotient.mk_surjective x₂
      rw [hf_mk, hf_mk, hg_mk, hg_mk, e.symm_apply_apply, e.symm_apply_apply] at h1
      exact h1
    · obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [hg_mk, hf_mk, e.apply_symm_apply]
  rw [Module.length, Module.length, WithBot.unbot_inj,
    Order.krullDim_eq_of_orderIso (Submodule.orderIsoMapComapOfBijective f hbij)]

private lemma local_length_eq_fiberMultiplicity {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}}
    [X.Over (Spec (.of K))] [IsIntegral X] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] [IsIntegral 𝒳]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j) (hdim : X.varietyDim K = 1)
    {U : 𝒳.Opens} (hU : IsAffineOpen U) {η : 𝒳}
    (hη : η ∈ topSpecialFiberPoints K 𝒳) (hηU : η ∈ U) :
    let R := NormedField.valuationSubring K
    let D := Γ(𝒳, U)
    let p_η := (hU.primeIdealOf ⟨η, hηU⟩).asIdeal
    let L_η := Localization.AtPrime p_η
    let _ : Algebra R D :=
      ((Scheme.ΓSpecIso (.of R)).inv ≫
        (𝒳 ↘ Spec (.of R)).appLE ⊤ U (le_top : U ≤ (𝒳 ↘ Spec (.of R)) ⁻¹ᵁ ⊤)).hom.toAlgebra
    (Module.length L_η
      (L_η ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R L_η))).toNat =
      (𝒳 ↘ Spec (.of R)).fiberMultiplicity η := by
  let _ : IsProper (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) := h𝒳.isProper_model
  let R := NormedField.valuationSubring K
  let D := Γ(𝒳, U)
  let p_η := (hU.primeIdealOf ⟨η, hηU⟩).asIdeal
  let L_η := Localization.AtPrime p_η
  let _ : Algebra R D :=
    ((Scheme.ΓSpecIso (.of R)).inv ≫
      (𝒳 ↘ Spec (.of R)).appLE ⊤ U (le_top : U ≤ (𝒳 ↘ Spec (.of R)) ⁻¹ᵁ ⊤)).hom.toAlgebra
  have hmax : Maximal (fun z : 𝒳 ↦ (𝒳 ↘ Spec (.of R)) z = IsLocalRing.closedPoint R) η :=
    maximal_specialFiber_of_trdeg_ge K 𝒳 1 (fun w hw ↦ by
      have _ : IsProper (𝒳 ↘ Spec (.of R)) := h𝒳.isProper_model
      simpa [hdim] using trdeg_residueField_le_varietyDim_of_model K h𝒳 hw)
      hη.1 hη.2.ge
  let _ := 𝒳.presheaf.algebra_section_stalk ⟨η, hηU⟩
  have _ : IsLocalization.AtPrime (𝒳.presheaf.stalk η) p_η := hU.isLocalization_stalk ⟨η, hηU⟩
  let e : L_η ≃+* 𝒳.presheaf.stalk η :=
    (IsLocalization.algEquiv p_η.primeCompl L_η (𝒳.presheaf.stalk η)).toRingEquiv
  have hO : ∀ c : R, 𝒳.presheaf.germ U η hηU (algebraMap R D c) =
      algebraMap R (𝒳.presheaf.stalk η) c := fun c ↦ by
    have h : (𝒳 ↘ Spec (.of R)).appLE ⊤ U (le_top : U ≤ (𝒳 ↘ Spec (.of R)) ⁻¹ᵁ ⊤)
        ((Scheme.ΓSpecIso (.of R)).inv c) =
        𝒳.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
          ((𝒳 ↘ Spec (.of R)).appTop ((Scheme.ΓSpecIso (.of R)).inv c)) := rfl
    change 𝒳.presheaf.germ U η hηU
        ((𝒳 ↘ Spec (.of R)).appLE ⊤ U (le_top : U ≤ (𝒳 ↘ Spec (.of R)) ⁻¹ᵁ ⊤)
          ((Scheme.ΓSpecIso (.of R)).inv c)) = _
    rw [h, 𝒳.presheaf.germ_res_apply (homOfLE (le_top : U ≤ ⊤)) η hηU,
      Scheme.algebraMap_stalk_eq_baseRingToStalk, Scheme.baseRingToStalk_apply,
      Scheme.Modules.baseRingToGlobalSections_apply]
  have hcommR : e.toRingHom.comp (algebraMap R L_η) = algebraMap R (𝒳.presheaf.stalk η) := by
    apply RingHom.ext; intro c
    change e (algebraMap D L_η (algebraMap R D c)) = _
    have hc : e (algebraMap D L_η (algebraMap R D c)) =
        algebraMap D (𝒳.presheaf.stalk η) (algebraMap R D c) :=
      (IsLocalization.algEquiv p_η.primeCompl L_η (𝒳.presheaf.stalk η)).commutes (algebraMap R D c)
    rw [hc]
    exact hO c
  have hfm := fiberMultiplicity_eq_length_maximalIdeal_map 𝒳 hη.1 hmax
  have hlen := length_quotient_eq_of_ringEquiv e
    ((IsLocalRing.maximalIdeal R).map (algebraMap R L_η))
  rw [Ideal.map_map, hcommR] at hlen
  exact (congrArg ENat.toNat hlen).trans hfm.symm

private lemma isLocalization_quotPow_of_nilradicalPow {F B : Type u} [Field F] [CommRing B]
    [Algebra F B] [Module.Finite F B] {n : ℕ} (hn_pos : 1 ≤ n) (hn : nilradical B ^ n = ⊥)
    (𝔮₀ : MaximalSpectrum B) :
    IsLocalization.AtPrime (B ⧸ 𝔮₀.asIdeal ^ n) 𝔮₀.asIdeal := by
  classical
  have _ : IsArtinianRing B := IsArtinianRing.of_finite F B
  let hB_equiv : B ≃ₐ[F] ∀ 𝔮 : MaximalSpectrum B, B ⧸ 𝔮.asIdeal ^ n :=
    (((AlgEquiv.quotientBot B B).symm.trans (Ideal.quotientEquivAlgOfEq B hn.symm)).trans
      (IsArtinianRing.quotNilradicalPowEquivPi B n)).restrictScalars F
  have hne_top : 𝔮₀.asIdeal ^ n ≠ ⊤ := fun htop ↦ by
    have hle : 𝔮₀.asIdeal ^ n ≤ 𝔮₀.asIdeal := Ideal.pow_le_self (by omega)
    rw [htop] at hle
    exact 𝔮₀.isMaximal.ne_top (eq_top_iff.mpr hle)
  have _ : Nontrivial (B ⧸ 𝔮₀.asIdeal ^ n) := Ideal.Quotient.nontrivial_iff.mpr hne_top
  refine ⟨fun s ↦ ?_, fun z ↦ ?_, @fun x y hxy ↦ ?_⟩
  · have hsup : Ideal.span {s.1} ⊔ 𝔮₀.asIdeal = ⊤ := by
      by_contra hne
      have heq := 𝔮₀.isMaximal.eq_of_le hne (le_sup_right : 𝔮₀.asIdeal ≤ _)
      have hs_mem : s.1 ∈ Ideal.span {s.1} ⊔ 𝔮₀.asIdeal :=
        Ideal.mem_sup_left (Ideal.mem_span_singleton_self s.1)
      rw [← heq] at hs_mem
      exact s.2 hs_mem
    rw [Ideal.eq_top_iff_one, Submodule.mem_sup] at hsup
    obtain ⟨u, hu, y, hy, huy⟩ := hsup
    rw [Ideal.mem_span_singleton] at hu
    obtain ⟨a, rfl⟩ := hu
    have hpow_mem : y ^ n ∈ 𝔮₀.asIdeal ^ n := Ideal.pow_mem_pow hy n
    have hgeom : (1 - y) * ∑ i ∈ Finset.range n, y ^ i = 1 - y ^ n := by
      linear_combination -geom_sum_mul y n
    have hay : 1 - y = s.1 * a := by linear_combination -huy
    rw [hay] at hgeom
    refine IsUnit.of_mul_eq_one
      (Ideal.Quotient.mk (𝔮₀.asIdeal ^ n) (a * ∑ i ∈ Finset.range n, y ^ i)) ?_
    change Ideal.Quotient.mk (𝔮₀.asIdeal ^ n) (s.1 * (a * ∑ i ∈ Finset.range n, y ^ i)) = 1
    rw [← mul_assoc, hgeom, ← map_one (Ideal.Quotient.mk (𝔮₀.asIdeal ^ n)), Ideal.Quotient.eq]
    simpa using (𝔮₀.asIdeal ^ n).neg_mem hpow_mem
  · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨⟨x, 1⟩, by simp⟩
  · have hsub : x - y ∈ 𝔮₀.asIdeal ^ n := Ideal.Quotient.eq.mp (by simpa using hxy)
    let f₀ : B := hB_equiv.symm (Pi.single 𝔮₀ 1)
    have hf₀_not : f₀ ∉ 𝔮₀.asIdeal := by
      intro hf₀_mem
      have hpow0 : (Ideal.Quotient.mk (𝔮₀.asIdeal ^ n) f₀) ^ n = 0 := by
        rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.pow_mem_pow hf₀_mem n
      have hmk1 : Ideal.Quotient.mk (𝔮₀.asIdeal ^ n) f₀ = 1 := by
        change (hB_equiv f₀) 𝔮₀ = 1
        dsimp only [f₀]
        rw [hB_equiv.apply_symm_apply, Pi.single_eq_same]
      rw [hmk1, one_pow] at hpow0
      exact one_ne_zero hpow0
    refine ⟨⟨f₀, hf₀_not⟩, hB_equiv.injective ?_⟩
    ext 𝔮
    change (hB_equiv (f₀ * x)) 𝔮 = (hB_equiv (f₀ * y)) 𝔮
    rw [map_mul, map_mul, show hB_equiv f₀ = Pi.single 𝔮₀ 1 from hB_equiv.apply_symm_apply _]
    by_cases h𝔮 : 𝔮 = 𝔮₀
    · subst h𝔮
      simp only [Pi.mul_apply, Pi.single_eq_same, one_mul]
      change Ideal.Quotient.mk (𝔮.asIdeal ^ n) x = Ideal.Quotient.mk (𝔮.asIdeal ^ n) y
      exact Ideal.Quotient.eq.mpr hsub
    · simp [h𝔮]

private lemma tensor_ringHom_ext {R A B S : Type*} [CommRing R] [CommRing A] [CommRing B]
    [CommRing S] [Algebra R A] [Algebra R B] {f g : (A ⊗[R] B) →+* S}
    (ha : ∀ a : A, f (a ⊗ₜ[R] 1) = g (a ⊗ₜ[R] 1))
    (hb : ∀ b : B, f (1 ⊗ₜ[R] b) = g (1 ⊗ₜ[R] b)) : f = g := by
  apply RingHom.ext; intro z
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    have hsplit : a ⊗ₜ[R] b = (a ⊗ₜ[R] (1 : B)) * ((1 : A) ⊗ₜ[R] b) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [hsplit, map_mul, map_mul, ha a, hb b]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

private lemma local_BK_equiv_quot_Iη {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] (D : Type u) [CommRing D]
    [Algebra (Localization.Away (1 : Polynomial (NormedField.valuationSubring K))) D]
    (φ : Polynomial (NormedField.valuationSubring K) →+* D)
    (hφ : ∀ P : Polynomial (NormedField.valuationSubring K),
      algebraMap (Localization.Away (1 : Polynomial (NormedField.valuationSubring K))) D
        (algebraMap _ _ P) = φ P)
    (p_η : Ideal D) [p_η.IsPrime]
    (hp_comap : p_η.comap φ = polyGaussPrime (NormedField.valuationSubring K)) :
    let R := NormedField.valuationSubring K
    let C := Localization.Away (1 : Polynomial R)
    let Vm := Localization.AtPrime (polyGaussPrime R)
    let κVm := IsLocalRing.ResidueField Vm
    let _ : Algebra C κVm := ((IsLocalRing.residue Vm).comp
      (awayToPolyGauss (K := K) (f := 1) (by simp))).toAlgebra
    let dToBK : D →+* (κVm ⊗[C] D) :=
      (Algebra.TensorProduct.includeRight (R := C) (A := κVm) (B := D)).toRingHom
    let L_η := Localization.AtPrime p_η
    let _ : Algebra R D := (φ.comp Polynomial.C).toAlgebra
    let I_η : Ideal L_η := (IsLocalRing.maximalIdeal R).map (algebraMap R L_η)
    let _ : Algebra κVm (L_η ⧸ I_η) := (κVmToQuotIηHom φ p_η hp_comap).toAlgebra
    ∀ (𝔮₀ : MaximalSpectrum (κVm ⊗[C] D))
      (_ : 𝔮₀.asIdeal.comap dToBK = p_η)
      (φ_loc : (κVm ⊗[C] D) →ₐ[κVm] (L_η ⧸ I_η))
      (_ : ∀ d : D, φ_loc (1 ⊗ₜ[C] d) = Ideal.Quotient.mk I_η (algebraMap D L_η d))
      (_ : ∀ s : 𝔮₀.asIdeal.primeCompl, IsUnit (φ_loc s.1)),
      Nonempty (Localization.AtPrime 𝔮₀.asIdeal ≃ₐ[κVm] (L_η ⧸ I_η)) := by
  intro R C Vm κVm _ dToBK L_η _ I_η _ 𝔮₀ h𝔮₀_comap φ_loc hφ_loc_d hunit_BK
  let L_BK := Localization.AtPrime 𝔮₀.asIdeal
  let iota : (κVm ⊗[C] D) →+* L_BK := algebraMap (κVm ⊗[C] D) L_BK
  let φ_R : L_BK →+* (L_η ⧸ I_η) := IsLocalization.lift hunit_BK
  have hφ_R_eq : ∀ z : κVm ⊗[C] D, φ_R (iota z) = φ_loc z :=
    IsLocalization.lift_eq hunit_BK
  have hunit_D : ∀ s : p_η.primeCompl,
      IsUnit (iota (dToBK s.1)) := fun s ↦ by
    refine IsLocalization.map_units L_BK
      (⟨dToBK s.1, fun hmem ↦ by
        have hmem' : s.1 ∈ 𝔮₀.asIdeal.comap dToBK := hmem
        rw [h𝔮₀_comap] at hmem'
        exact s.2 hmem'⟩ : 𝔮₀.asIdeal.primeCompl)
  let ψ_L : L_η →+* L_BK :=
    IsLocalization.lift (g := iota.comp dToBK) hunit_D
  have hψ_L_eq : ∀ w : D, ψ_L (algebraMap D L_η w) = iota (dToBK w) :=
    IsLocalization.lift_eq hunit_D
  have hI_ker : I_η ≤ RingHom.ker ψ_L := by
    rw [Ideal.map_le_iff_le_comap]
    intro r hr
    rw [Ideal.mem_comap, RingHom.mem_ker]
    have hR_Lη : algebraMap R L_η r = algebraMap D L_η (φ (Polynomial.C r)) := rfl
    have hdToBK_eq : dToBK (φ (Polynomial.C r)) = (1 : κVm) ⊗ₜ[C] φ (Polynomial.C r) := rfl
    rw [hR_Lη, hψ_L_eq, hdToBK_eq]
    have hCr : φ (Polynomial.C r) =
        algebraMap C D (algebraMap (Polynomial R) C (Polynomial.C r)) :=
      (hφ (Polynomial.C r)).symm
    have hr_res : algebraMap C κVm (algebraMap (Polynomial R) C (Polynomial.C r)) = 0 := by
      change IsLocalRing.residue Vm (awayToPolyGauss (K := K) (f := 1) (by simp)
        (algebraMap (Polynomial R) C (Polynomial.C r))) = 0
      rw [awayToPolyGauss_algebraMap, IsLocalRing.residue_eq_zero_iff,
        IsLocalization.AtPrime.to_map_mem_maximal_iff Vm (polyGaussPrime R), mem_polyGaussPrime_iff]
      intro i
      rcases i with _ | i
      · simpa using hr
      · simp
    rw [hCr, ← mul_one (algebraMap C D _), ← Algebra.smul_def, TensorProduct.tmul_smul,
      TensorProduct.smul_tmul', Algebra.smul_def, mul_one, hr_res,
      TensorProduct.zero_tmul, map_zero]
  have hφ_d : ∀ w : D, φ_R (iota (dToBK w)) =
      Ideal.Quotient.mk I_η (algebraMap D L_η w) := fun w ↦
    (hφ_R_eq (dToBK w)).trans (hφ_loc_d w)
  let ψ_bar : (L_η ⧸ I_η) →+* L_BK := Ideal.Quotient.lift I_η ψ_L hI_ker
  have hψ_bar_mk : ∀ x : L_η, ψ_bar (Ideal.Quotient.mk I_η x) = ψ_L x :=
    fun _ ↦ Ideal.Quotient.lift_mk I_η ψ_L hI_ker
  let F_hom : (κVm ⊗[C] D) →+* L_BK := (ψ_bar.comp φ_R).comp iota
  have hF_apply : ∀ z : κVm ⊗[C] D, F_hom z = ψ_bar (φ_R (iota z)) := fun _ ↦ rfl
  have hleft_d : ∀ w : D, F_hom (dToBK w) = iota (dToBK w) := fun w ↦ by
    rw [hF_apply, hφ_d w, hψ_bar_mk, hψ_L_eq]
  have hpoly_tmul : ∀ q : Polynomial R,
      (IsLocalRing.residue Vm (algebraMap (Polynomial R) Vm q)) ⊗ₜ[C] (1 : D) =
        dToBK (φ q) := fun q ↦ by
    have hcq : IsLocalRing.residue Vm (algebraMap (Polynomial R) Vm q) =
        algebraMap C κVm (algebraMap (Polynomial R) C q) := by
      change _ = IsLocalRing.residue Vm (awayToPolyGauss (K := K) (f := 1) (by simp)
        (algebraMap (Polynomial R) C q))
      rw [awayToPolyGauss_algebraMap]
    rw [hcq, ← mul_one (algebraMap C κVm _), ← Algebra.smul_def, TensorProduct.smul_tmul,
      Algebra.smul_def, mul_one, hφ q]
    rfl
  have hleft_k : ∀ k : κVm, F_hom (k ⊗ₜ[C] (1 : D)) = iota (k ⊗ₜ[C] (1 : D)) := fun k ↦ by
    obtain ⟨v, hv⟩ := IsLocalRing.residue_surjective k
    obtain ⟨⟨p, s⟩, hps⟩ := IsLocalization.mk'_surjective (polyGaussPrime R).primeCompl v
    have hvk : k = IsLocalRing.residue Vm (IsLocalization.mk' Vm p s) := by
      rw [← hv]; exact congrArg (IsLocalRing.residue Vm) hps.symm
    rw [hvk]
    have hs_not : φ s.1 ∉ p_η := fun hmem ↦ by
      have hmem' : s.1 ∈ p_η.comap φ := hmem
      rw [hp_comap] at hmem'
      exact s.2 hmem'
    have hunit_s : IsUnit (iota (dToBK (φ s.1))) := hunit_D ⟨φ s.1, hs_not⟩
    apply hunit_s.mul_left_injective
    have hsp : (algebraMap (Polynomial R) Vm s.1) * IsLocalization.mk' Vm p s =
        algebraMap (Polynomial R) Vm p := by
      rw [mul_comm]; exact IsLocalization.mk'_spec Vm p s
    let k_tmul : κVm ⊗[C] D := (IsLocalRing.residue Vm (IsLocalization.mk' Vm p s)) ⊗ₜ[C] (1 : D)
    have htmul_eq : dToBK (φ s.1) * k_tmul = dToBK (φ p) := by
      rw [← hpoly_tmul s.1, ← hpoly_tmul p, Algebra.TensorProduct.tmul_mul_tmul,
        one_mul, ← map_mul, hsp]
    calc F_hom k_tmul * iota (dToBK (φ s.1))
        = F_hom (dToBK (φ s.1)) * F_hom k_tmul := by rw [mul_comm, hleft_d (φ s.1)]
      _ = F_hom (dToBK (φ p)) := by rw [← F_hom.map_mul, htmul_eq]
      _ = iota (dToBK (φ p)) := hleft_d (φ p)
      _ = iota k_tmul * iota (dToBK (φ s.1)) := by rw [← htmul_eq, iota.map_mul, mul_comm]
  have hleft : ∀ x : L_BK, ψ_bar (φ_R x) = x := by
    have hhom : ψ_bar.comp φ_R = RingHom.id L_BK := by
      apply IsLocalization.ringHom_ext 𝔮₀.asIdeal.primeCompl
      rw [RingHom.id_comp]
      exact tensor_ringHom_ext hleft_k hleft_d
    exact fun x ↦ RingHom.congr_fun hhom x
  have hright : ∀ y : L_η ⧸ I_η, φ_R (ψ_bar y) = y := by
    have hhom : φ_R.comp ψ_bar = RingHom.id (L_η ⧸ I_η) := by
      apply Ideal.Quotient.ringHom_ext
      apply IsLocalization.ringHom_ext p_η.primeCompl
      apply RingHom.ext; intro d
      simp only [RingHom.comp_apply, RingHom.id_apply, hψ_bar_mk, hψ_L_eq]
      exact hφ_d d
    exact fun y ↦ RingHom.congr_fun hhom y
  exact ⟨{
    toFun := φ_R
    invFun := ψ_bar
    left_inv := hleft
    right_inv := hright
    map_mul' := map_mul φ_R
    map_add' := map_add φ_R
    commutes' := fun k ↦ (hφ_R_eq (algebraMap κVm (κVm ⊗[C] D) k)).trans (φ_loc.commutes k) }⟩

lemma kv_tensor_unique_max_over_prime {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] (D : Type u) [CommRing D]
    [Algebra (@Localization.Away (Polynomial (NormedField.valuationSubring K)) _ 1) D]
    [Module.Finite (@Localization.Away (Polynomial (NormedField.valuationSubring K)) _ 1) D]
    (φ : Polynomial (NormedField.valuationSubring K) →+* D)
    (hφ : ∀ P : Polynomial (NormedField.valuationSubring K),
      algebraMap (@Localization.Away (Polynomial (NormedField.valuationSubring K)) _ 1) D
        (algebraMap _ _ P) = φ P)
    (p_η : Ideal D) [p_η.IsPrime]
    (hp_comap : p_η.comap φ = polyGaussPrime (NormedField.valuationSubring K))
    {n₂ : ℕ} (hn₂_pos : 1 ≤ n₂)
    (hn₂ :
      let R := NormedField.valuationSubring K
      let C := Localization.Away (1 : Polynomial R)
      let Vm := Localization.AtPrime (polyGaussPrime R)
      let κVm := IsLocalRing.ResidueField Vm
      let _ : Algebra C κVm := ((IsLocalRing.residue Vm).comp
        (awayToPolyGauss (K := K) (f := 1) (by simp))).toAlgebra
      nilradical (κVm ⊗[C] D) ^ n₂ = ⊥) :
    let R := NormedField.valuationSubring K
    let C := Localization.Away (1 : Polynomial R)
    let Vm := Localization.AtPrime (polyGaussPrime R)
    let κVm := IsLocalRing.ResidueField Vm
    let _ : Algebra C κVm := ((IsLocalRing.residue Vm).comp
      (awayToPolyGauss (K := K) (f := 1) (by simp))).toAlgebra
    let dToBK : D →+* (κVm ⊗[C] D) :=
      (Algebra.TensorProduct.includeRight (R := C) (A := κVm) (B := D)).toRingHom
    let L_η := Localization.AtPrime p_η
    let _ : Algebra R D := (φ.comp Polynomial.C).toAlgebra
    let I_η : Ideal L_η := (IsLocalRing.maximalIdeal R).map (algebraMap R L_η)
    let _ : Algebra κVm (L_η ⧸ I_η) := (κVmToQuotIηHom φ p_η hp_comap).toAlgebra
    (∃! 𝔮₀ : MaximalSpectrum (κVm ⊗[C] D), 𝔮₀.asIdeal.comap dToBK = p_η) ∧
    ∀ 𝔮₀ : MaximalSpectrum (κVm ⊗[C] D), 𝔮₀.asIdeal.comap dToBK = p_η →
      Nonempty (((κVm ⊗[C] D) ⧸ 𝔮₀.asIdeal ^ n₂) ≃ₐ[κVm] (L_η ⧸ I_η)) := by
  classical
  intro R C Vm κVm _ dToBK L_η _ I_η _
  let vmToLη : Vm →+* L_η := vmToLηHom φ p_η hp_comap
  have _ : IsScalarTower C κVm (L_η ⧸ I_η) := by
    refine IsScalarTower.of_algebraMap_eq fun c ↦ ?_
    let P := awayOnePolyEquiv R c
    have hcP : algebraMap (Polynomial R) C P = c :=
      (awayOnePolyEquiv R).injective (by rw [awayOnePolyEquiv_algebraMap])
    rw [← hcP]
    change Ideal.Quotient.mk I_η (algebraMap D L_η (algebraMap C D
      (algebraMap (Polynomial R) C P))) =
      Ideal.Quotient.lift (IsLocalRing.maximalIdeal Vm)
        ((Ideal.Quotient.mk I_η).comp vmToLη) _
        (IsLocalRing.residue Vm (awayToPolyGauss (K := K) (f := 1) (by simp)
          (algebraMap (Polynomial R) C P)))
    rw [hφ P]
    have hC_Vm : awayToPolyGauss (K := K) (f := 1) (by simp)
        (algebraMap (Polynomial R) C P) = algebraMap (Polynomial R) Vm P := by
      rw [awayToPolyGauss_algebraMap]
    rw [hC_Vm]
    change Ideal.Quotient.mk I_η (algebraMap D L_η (φ P)) =
      Ideal.Quotient.mk I_η (vmToLη (algebraMap (Polynomial R) Vm P))
    dsimp only [vmToLη, vmToLηHom]
    rw [IsLocalization.lift_eq]
    rfl
  have _ : Module.Finite κVm (κVm ⊗[C] D) := Module.Finite.base_change C κVm D
  have _ : IsArtinianRing (κVm ⊗[C] D) := IsArtinianRing.of_finite κVm (κVm ⊗[C] D)
  let fL_D : D →ₐ[C] (L_η ⧸ I_η) :=
    { toRingHom := (Ideal.Quotient.mk I_η).comp (algebraMap D L_η)
      commutes' := fun _ ↦ rfl }
  let φ_loc_C : (κVm ⊗[C] D) →ₐ[C] (L_η ⧸ I_η) :=
    Algebra.TensorProduct.lift ((Algebra.ofId κVm (L_η ⧸ I_η)).restrictScalars C) fL_D
      (fun _ _ ↦ Commute.all _ _)
  let φ_loc : (κVm ⊗[C] D) →ₐ[κVm] (L_η ⧸ I_η) :=
    { toRingHom := φ_loc_C.toRingHom
      commutes' := fun k ↦ by
        change φ_loc_C (k ⊗ₜ[C] 1) = algebraMap κVm (L_η ⧸ I_η) k
        dsimp only [φ_loc_C]
        rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
        rfl }
  have hI_le_max : I_η ≤ IsLocalRing.maximalIdeal L_η := by
    rw [Ideal.map_le_iff_le_comap]
    intro r hr
    rw [Ideal.mem_comap]
    change algebraMap D L_η (φ (Polynomial.C r)) ∈ IsLocalRing.maximalIdeal L_η
    rw [IsLocalization.AtPrime.to_map_mem_maximal_iff L_η p_η, ← Ideal.mem_comap, hp_comap,
      mem_polyGaussPrime_iff]
    intro i
    rcases i with _ | i
    · simpa using hr
    · simp
  have hI_ne_top : I_η ≠ ⊤ := fun htop ↦
    (IsLocalRing.maximalIdeal.isMaximal L_η).ne_top (eq_top_iff.mpr (htop ▸ hI_le_max))
  have _ : Nontrivial (L_η ⧸ I_η) := Ideal.Quotient.nontrivial_iff.mpr hI_ne_top
  have _ : IsLocalRing (L_η ⧸ I_η) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk I_η) Ideal.Quotient.mk_surjective
  let 𝔮₀_id : Ideal (κVm ⊗[C] D) := (IsLocalRing.maximalIdeal (L_η ⧸ I_η)).comap φ_loc.toRingHom
  have h𝔮₀_prime : 𝔮₀_id.IsPrime := Ideal.IsPrime.comap φ_loc.toRingHom
  have h𝔮₀_max : 𝔮₀_id.IsMaximal := IsArtinianRing.isMaximal_of_isPrime 𝔮₀_id
  let 𝔮₀ : MaximalSpectrum (κVm ⊗[C] D) := ⟨𝔮₀_id, h𝔮₀_max⟩
  have h𝔮₀_comap : 𝔮₀.asIdeal.comap dToBK = p_η := by
    ext d
    change φ_loc (1 ⊗ₜ[C] d) ∈ IsLocalRing.maximalIdeal (L_η ⧸ I_η) ↔ d ∈ p_η
    have hval : φ_loc (1 ⊗ₜ[C] d) = Ideal.Quotient.mk I_η (algebraMap D L_η d) := by
      change φ_loc_C (1 ⊗ₜ[C] d) = _
      dsimp only [φ_loc_C]
      rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
      rfl
    rw [hval]
    have hmax_quot : IsLocalRing.maximalIdeal (L_η ⧸ I_η) =
        (IsLocalRing.maximalIdeal L_η).map (Ideal.Quotient.mk I_η) :=
      (IsLocalRing.eq_maximalIdeal
        ((IsLocalRing.maximalIdeal.isMaximal L_η).map_of_surjective_of_ker_le
          Ideal.Quotient.mk_surjective (by simpa [Ideal.mk_ker] using hI_le_max))).symm
    have hker_eq : Ideal.comap (Ideal.Quotient.mk I_η) ⊥ = I_η := by
      ext x; simp [Ideal.Quotient.eq_zero_iff_mem]
    rw [hmax_quot, ← Ideal.mem_comap (f := Ideal.Quotient.mk I_η),
      Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      hker_eq, sup_of_le_left hI_le_max]
    exact IsLocalization.AtPrime.to_map_mem_maximal_iff L_η p_η d
  have hclear : ∀ z : (κVm ⊗[C] D), ∃ (s : (polyGaussPrime R).primeCompl) (d₀ : D),
      (IsLocalRing.residue Vm (algebraMap (Polynomial R) Vm s.1)) • z = dToBK d₀ := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul k d =>
      obtain ⟨v, rfl⟩ := IsLocalRing.residue_surjective k
      obtain ⟨⟨p, s⟩, rfl⟩ := IsLocalization.mk'_surjective (polyGaussPrime R).primeCompl v
      refine ⟨s, φ p * d, ?_⟩
      have hsp : (algebraMap (Polynomial R) Vm s.1) * IsLocalization.mk' Vm p s =
          algebraMap (Polynomial R) Vm p := by
        rw [mul_comm]; exact IsLocalization.mk'_spec Vm p s
      have hres : IsLocalRing.residue Vm (algebraMap (Polynomial R) Vm s.1) *
          IsLocalRing.residue Vm (IsLocalization.mk' Vm p s) =
          IsLocalRing.residue Vm (algebraMap (Polynomial R) Vm p) := by
        rw [← map_mul, hsp]
      change (IsLocalRing.residue Vm (algebraMap (Polynomial R) Vm s.1) *
          IsLocalRing.residue Vm (IsLocalization.mk' Vm p s)) ⊗ₜ[C] d = 1 ⊗ₜ[C] (φ p * d)
      rw [hres]
      have hres_cp : IsLocalRing.residue Vm (algebraMap (Polynomial R) Vm p) =
          algebraMap C κVm (algebraMap (Polynomial R) C p) := by
        change _ = IsLocalRing.residue Vm (awayToPolyGauss (K := K) (f := 1) (by simp)
          (algebraMap (Polynomial R) C p))
        rw [awayToPolyGauss_algebraMap]
      rw [hres_cp, ← mul_one (algebraMap C κVm _), ← Algebra.smul_def, TensorProduct.smul_tmul,
        Algebra.smul_def, hφ p]
    | add x y hx hy =>
      obtain ⟨sx, dx, hdx⟩ := hx
      obtain ⟨sy, dy, hdy⟩ := hy
      refine ⟨sx * sy, φ sy.1 * dx + φ sx.1 * dy, ?_⟩
      have hmul_s : IsLocalRing.residue Vm (algebraMap (Polynomial R) Vm (sx * sy).1) =
          IsLocalRing.residue Vm (algebraMap (Polynomial R) Vm sx.1) *
            IsLocalRing.residue Vm (algebraMap (Polynomial R) Vm sy.1) := by
        simp [map_mul]
      have hact : ∀ (u : (polyGaussPrime R).primeCompl) (w : D),
          (IsLocalRing.residue Vm (algebraMap (Polynomial R) Vm u.1)) • dToBK w =
            dToBK (φ u.1 * w) := fun u w ↦ by
        have hcu : IsLocalRing.residue Vm (algebraMap (Polynomial R) Vm u.1) =
            algebraMap C κVm (algebraMap (Polynomial R) C u.1) := by
          change _ = IsLocalRing.residue Vm (awayToPolyGauss (K := K) (f := 1) (by simp)
            (algebraMap (Polynomial R) C u.1))
          rw [awayToPolyGauss_algebraMap]
        change ((IsLocalRing.residue Vm (algebraMap (Polynomial R) Vm u.1)) * 1) ⊗ₜ[C] w =
          1 ⊗ₜ[C] (φ u.1 * w)
        rw [mul_one, hcu, ← mul_one (algebraMap C κVm _), ← Algebra.smul_def,
          TensorProduct.smul_tmul, Algebra.smul_def, hφ u.1]
      have hx' : (IsLocalRing.residue Vm (algebraMap (Polynomial R) Vm (sx * sy).1)) • x =
          dToBK (φ sy.1 * dx) := by
        rw [hmul_s, mul_comm, mul_smul, hdx, hact]
      have hy' : (IsLocalRing.residue Vm (algebraMap (Polynomial R) Vm (sx * sy).1)) • y =
          dToBK (φ sx.1 * dy) := by
        rw [hmul_s, mul_smul, hdy, hact]
      rw [smul_add, hx', hy', map_add]
  have huniq : ∀ 𝔮 : MaximalSpectrum (κVm ⊗[C] D),
      𝔮.asIdeal.comap dToBK = p_η → 𝔮 = 𝔮₀ := by
    intro 𝔮 h𝔮
    apply MaximalSpectrum.ext
    ext z
    obtain ⟨s, d₀, hd₀⟩ := hclear z
    have hs_unit : IsUnit (IsLocalRing.residue Vm (algebraMap (Polynomial R) Vm s.1)) := by
      refine IsUnit.mk0 _ fun h0 ↦ s.2 ?_
      rw [IsLocalRing.residue_eq_zero_iff,
        IsLocalization.AtPrime.to_map_mem_maximal_iff Vm (polyGaussPrime R)] at h0
      exact h0
    have hmem_iff : ∀ I : Ideal (κVm ⊗[C] D),
        I.comap dToBK = p_η → (z ∈ I ↔ d₀ ∈ p_η) := fun I hI ↦ by
      constructor
      · intro hz
        rw [← hI, Ideal.mem_comap, ← hd₀, Algebra.smul_def]
        exact I.mul_mem_left _ hz
      · intro hd
        have hsm : (hs_unit.unit : κVm) • z ∈ I := by
          change (IsLocalRing.residue Vm (algebraMap (Polynomial R) Vm s.1)) • z ∈ I
          rw [hd₀, ← Ideal.mem_comap, hI]
          exact hd
        rw [Algebra.smul_def] at hsm
        have hback := I.mul_mem_left
          (algebraMap κVm (κVm ⊗[C] D) (hs_unit.unit⁻¹ : κVmˣ).1) hsm
        rw [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul] at hback
        exact hback
    exact (hmem_iff 𝔮.asIdeal h𝔮).trans (hmem_iff 𝔮₀.asIdeal h𝔮₀_comap).symm
  refine ⟨⟨𝔮₀, h𝔮₀_comap, huniq⟩, fun 𝔮 h𝔮 ↦ ?_⟩
  have h𝔮_eq : 𝔮 = 𝔮₀ := huniq 𝔮 h𝔮
  subst h𝔮_eq
  let Q₀ := (κVm ⊗[C] D) ⧸ 𝔮₀.asIdeal ^ n₂
  have _ : IsLocalization.AtPrime Q₀ 𝔮₀.asIdeal :=
    isLocalization_quotPow_of_nilradicalPow (F := κVm) (B := κVm ⊗[C] D) hn₂_pos hn₂ 𝔮₀
  let L_BK := Localization.AtPrime 𝔮₀.asIdeal
  let eQL : Q₀ ≃ₐ[κVm] L_BK :=
    { __ := (IsLocalization.algEquiv 𝔮₀.asIdeal.primeCompl Q₀ L_BK).toRingEquiv
      commutes' := fun k ↦ by
        change (IsLocalization.algEquiv 𝔮₀.asIdeal.primeCompl Q₀ L_BK)
          (algebraMap (κVm ⊗[C] D) Q₀ (algebraMap κVm (κVm ⊗[C] D) k)) =
          algebraMap (κVm ⊗[C] D) L_BK (algebraMap κVm (κVm ⊗[C] D) k)
        exact (IsLocalization.algEquiv 𝔮₀.asIdeal.primeCompl Q₀ L_BK).commutes _ }
  have hunit_BK : ∀ s : 𝔮₀.asIdeal.primeCompl, IsUnit (φ_loc s.1) := fun s ↦ by
    by_contra hnu
    exact s.2 ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
  have hφ_loc_d : ∀ d : D,
      φ_loc (1 ⊗ₜ[C] d) = Ideal.Quotient.mk I_η (algebraMap D L_η d) := fun d ↦ by
    change φ_loc_C (1 ⊗ₜ[C] d) = _
    dsimp only [φ_loc_C]
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    rfl
  obtain ⟨eLL⟩ := local_BK_equiv_quot_Iη D φ hφ p_η hp_comap 𝔮₀ h𝔮₀_comap φ_loc hφ_loc_d hunit_BK
  exact ⟨eQL.trans eLL⟩

lemma local_fiberMultiplicity_mul_residueDegree {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}}
    [X.Over (Spec (.of K))] [IsIntegral X] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] [IsIntegral 𝒳]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j) (hdim : X.varietyDim K = 1)
    (M : InvertibleSheaf 𝒳) (s₀ s₁ : Γ(M.obj, ⊤))
    (hcov : M.obj.nonvanishingLocus s₀ ⊔ M.obj.nonvanishingLocus s₁ = ⊤)
    (hU₁_aff : IsAffineOpen (M.obj.nonvanishingLocus s₁)) {η : 𝒳}
    (hη : η ∈ topSpecialFiberPoints K 𝒳) (hη_U₁ : η ∈ M.obj.nonvanishingLocus s₁)
    (hp_comap : (hU₁_aff.primeIdealOf ⟨η, hη_U₁⟩).asIdeal.comap
      (modelChart1PolyHom (R := NormedField.valuationSubring K) M s₀ s₁ hcov) =
      polyGaussPrime (NormedField.valuationSubring K))
    (hfin_loc :
      let R := NormedField.valuationSubring K
      let p₀ := polyGaussPrime R
      let p_η := (hU₁_aff.primeIdealOf ⟨η, hη_U₁⟩).asIdeal
      let _ : p_η.IsPrime := (hU₁_aff.primeIdealOf ⟨η, hη_U₁⟩).isPrime
      let L_η := Localization.AtPrime p_η
      let _ : Algebra R Γ(𝒳, M.obj.nonvanishingLocus s₁) :=
        ((modelChart1PolyHom (R := R) M s₀ s₁ hcov).comp Polynomial.C).toAlgebra
      let I_η : Ideal L_η := (IsLocalRing.maximalIdeal R).map (algebraMap R L_η)
      let _ : Algebra (IsLocalRing.ResidueField (Localization.AtPrime p₀)) (L_η ⧸ I_η) :=
        (κVmToQuotIηHom (modelChart1PolyHom (R := R) M s₀ s₁ hcov) p_η hp_comap).toAlgebra
      Module.Finite (IsLocalRing.ResidueField (Localization.AtPrime p₀)) (L_η ⧸ I_η)) :
    let R := NormedField.valuationSubring K
    let p₀ := polyGaussPrime R
    let p_η := (hU₁_aff.primeIdealOf ⟨η, hη_U₁⟩).asIdeal
    let _ : p_η.IsPrime := (hU₁_aff.primeIdealOf ⟨η, hη_U₁⟩).isPrime
    let L_η := Localization.AtPrime p_η
    let _ : Algebra R Γ(𝒳, M.obj.nonvanishingLocus s₁) :=
      ((modelChart1PolyHom (R := R) M s₀ s₁ hcov).comp Polynomial.C).toAlgebra
    let I_η : Ideal L_η := (IsLocalRing.maximalIdeal R).map (algebraMap R L_η)
    let _ : Algebra (IsLocalRing.ResidueField (Localization.AtPrime p₀)) (L_η ⧸ I_η) :=
      (κVmToQuotIηHom (modelChart1PolyHom (R := R) M s₀ s₁ hcov) p_η hp_comap).toAlgebra
    let _ : IsProper (𝒳 ↘ Spec (.of R)) := h𝒳.isProper_model
    (Module.finrank (IsLocalRing.ResidueField (Localization.AtPrime p₀)) (L_η ⧸ I_η) : ℤ) =
      ((𝒳 ↘ Spec (.of R)).fiberMultiplicity η : ℤ) *
        specialFiberComponentDeg K 𝒳 hη.choose M := by
  intro R p₀ p_η _ L_η _ I_η _ _
  let U₁ := M.obj.nonvanishingLocus s₁
  let D := Γ(𝒳, U₁)
  let φ := modelChart1PolyHom (R := R) M s₀ s₁ hcov
  let Vm := Localization.AtPrime p₀
  let κVm := IsLocalRing.ResidueField Vm
  have _ : p₀.IsPrime := isPrime_polyGaussPrime R
  have _ : Module.Finite κVm (L_η ⧸ I_η) := hfin_loc
  have hI_le_max : I_η ≤ IsLocalRing.maximalIdeal L_η := by
    rw [Ideal.map_le_iff_le_comap]
    intro r hr
    rw [Ideal.mem_comap]
    change algebraMap D L_η (φ (Polynomial.C r)) ∈ IsLocalRing.maximalIdeal L_η
    rw [IsLocalization.AtPrime.to_map_mem_maximal_iff L_η p_η, ← Ideal.mem_comap, hp_comap,
      mem_polyGaussPrime_iff]
    intro i
    rcases i with _ | i
    · simpa using hr
    · simp
  have hI_ne_top : I_η ≠ ⊤ := fun htop ↦
    (IsLocalRing.maximalIdeal.isMaximal L_η).ne_top (eq_top_iff.mpr (htop ▸ hI_le_max))
  have hmul := finrank_eq_length_mul_finrank_residueField (F := κVm) (R₀ := L_η) I_η hI_ne_top
  let κVmToQuot : κVm →+* (L_η ⧸ I_η) := algebraMap κVm (L_η ⧸ I_η)
  let vmToLη : Vm →+* L_η := vmToLηHom φ p_η hp_comap
  have hres_eq : ((Ideal.Quotient.factor (IsLocalRing.le_maximalIdeal hI_ne_top)).comp κVmToQuot) =
      Ideal.ResidueField.map p₀ p_η φ hp_comap.symm := by
    apply Ideal.ResidueField.ringHom_ext
    apply RingHom.ext; intro P
    change Ideal.Quotient.factor (IsLocalRing.le_maximalIdeal hI_ne_top)
        (Ideal.Quotient.mk I_η (vmToLη (algebraMap (Polynomial R) Vm P))) =
      Ideal.ResidueField.map p₀ p_η φ hp_comap.symm (algebraMap (Polynomial R) p₀.ResidueField P)
    dsimp only [vmToLη, vmToLηHom]
    rw [IsLocalization.lift_eq, RingHom.comp_apply, Ideal.ResidueField.map_algebraMap]
    rfl
  have hfin_res :
      (let _ : Algebra κVm (IsLocalRing.ResidueField L_η) :=
        ((Ideal.Quotient.factor (IsLocalRing.le_maximalIdeal hI_ne_top)).comp κVmToQuot).toAlgebra
       Module.finrank κVm (IsLocalRing.ResidueField L_η)) =
      (let _ : Algebra p₀.ResidueField p_η.ResidueField :=
        (Ideal.ResidueField.map p₀ p_η φ hp_comap.symm).toAlgebra
       Module.finrank p₀.ResidueField p_η.ResidueField) := by
    let f₁ : κVm →+* IsLocalRing.ResidueField L_η :=
      (Ideal.Quotient.factor (IsLocalRing.le_maximalIdeal hI_ne_top)).comp κVmToQuot
    let f₂ : κVm →+* IsLocalRing.ResidueField L_η :=
      Ideal.ResidueField.map p₀ p_η φ hp_comap.symm
    have heq : f₁ = f₂ := hres_eq
    change (let _ : Algebra κVm (IsLocalRing.ResidueField L_η) := f₁.toAlgebra
      Module.finrank κVm (IsLocalRing.ResidueField L_η)) =
      (let _ : Algebra κVm (IsLocalRing.ResidueField L_η) := f₂.toAlgebra
      Module.finrank κVm (IsLocalRing.ResidueField L_η))
    rw [heq]
  have hlen : (Module.length L_η (L_η ⧸ I_η)).toNat = (𝒳 ↘ Spec (.of R)).fiberMultiplicity η := by
    have halg_eq : (φ.comp Polynomial.C : R →+* D) =
        ((Scheme.ΓSpecIso (.of R)).inv ≫
          (𝒳 ↘ Spec (.of R)).appLE ⊤ U₁ (le_top : U₁ ≤ (𝒳 ↘ Spec (.of R)) ⁻¹ᵁ ⊤)).hom := by
      ext r
      exact modelChart1PolyHom_C M s₀ s₁ hcov r
    have h1 := local_length_eq_fiberMultiplicity h𝒳 hdim hU₁_aff hη hη_U₁
    dsimp only at h1
    rw [← halg_eq] at h1
    exact h1
  have hdeg := finrank_residueField_eq_fiber_residueDegree h𝒳 M s₀ s₁ hcov hU₁_aff hη hη_U₁
    hp_comap
  change ((Module.finrank κVm (L_η ⧸ I_η) : ℕ) : ℤ) = _
  rw [hmul, Nat.cast_mul, hlen]
  have hfin_res' :
      (let _ : Algebra κVm (IsLocalRing.ResidueField L_η) :=
        ((Ideal.Quotient.factor (IsLocalRing.le_maximalIdeal hI_ne_top)).comp
          (algebraMap κVm (L_η ⧸ I_η))).toAlgebra
       (Module.finrank κVm (IsLocalRing.ResidueField L_η) : ℤ)) =
      specialFiberComponentDeg K 𝒳 hη.choose M := by
    change ((let _ : Algebra κVm (IsLocalRing.ResidueField L_η) :=
        ((Ideal.Quotient.factor (IsLocalRing.le_maximalIdeal hI_ne_top)).comp κVmToQuot).toAlgebra
       Module.finrank κVm (IsLocalRing.ResidueField L_η) : ℕ) : ℤ) = _
    rw [hfin_res]
    exact hdeg
  rw [hfin_res']

lemma kv_tensor_unique_max_and_finrank {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}}
    [X.Over (Spec (.of K))] [IsIntegral X] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] [IsIntegral 𝒳]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j) (hdim : X.varietyDim K = 1)
    (M : InvertibleSheaf 𝒳) (s₀ s₁ : Γ(M.obj, ⊤))
    (hcov : M.obj.nonvanishingLocus s₀ ⊔ M.obj.nonvanishingLocus s₁ = ⊤)
    (hU₁_aff : IsAffineOpen (M.obj.nonvanishingLocus s₁)) {η : 𝒳}
    (hη : η ∈ topSpecialFiberPoints K 𝒳) (hη_U₁ : η ∈ M.obj.nonvanishingLocus s₁)
    (hp_comap : (hU₁_aff.primeIdealOf ⟨η, hη_U₁⟩).asIdeal.comap
      (modelChart1PolyHom (R := NormedField.valuationSubring K) M s₀ s₁ hcov) =
      polyGaussPrime (NormedField.valuationSubring K))
    [Algebra (@Localization.Away (Polynomial (NormedField.valuationSubring K)) _ 1)
      Γ(𝒳, M.obj.nonvanishingLocus s₁)]
    (hC_D : ∀ P : Polynomial (NormedField.valuationSubring K),
      algebraMap (Localization.Away (1 : Polynomial (NormedField.valuationSubring K)))
        Γ(𝒳, M.obj.nonvanishingLocus s₁) (algebraMap _ _ P) =
      modelChart1PolyHom (R := NormedField.valuationSubring K) M s₀ s₁ hcov P)
    [Module.Finite (@Localization.Away (Polynomial (NormedField.valuationSubring K)) _ 1)
      Γ(𝒳, M.obj.nonvanishingLocus s₁)]
    {n₂ : ℕ} (hn₂_pos : 1 ≤ n₂)
    (hn₂ :
      let R := NormedField.valuationSubring K
      let C := Localization.Away (1 : Polynomial R)
      let Vm := Localization.AtPrime (polyGaussPrime R)
      let κVm := IsLocalRing.ResidueField Vm
      let _ : Algebra C κVm := ((IsLocalRing.residue Vm).comp
        (awayToPolyGauss (K := K) (f := 1) (by simp))).toAlgebra
      nilradical (κVm ⊗[C] Γ(𝒳, M.obj.nonvanishingLocus s₁)) ^ n₂ = ⊥) :
    let R := NormedField.valuationSubring K
    let C := Localization.Away (1 : Polynomial R)
    let Vm := Localization.AtPrime (polyGaussPrime R)
    let κVm := IsLocalRing.ResidueField Vm
    let D := Γ(𝒳, M.obj.nonvanishingLocus s₁)
    let p_η := (hU₁_aff.primeIdealOf ⟨η, hη_U₁⟩).asIdeal
    let _ : Algebra C κVm := ((IsLocalRing.residue Vm).comp
      (awayToPolyGauss (K := K) (f := 1) (by simp))).toAlgebra
    let dToBK : D →+* (κVm ⊗[C] D) :=
      (Algebra.TensorProduct.includeRight (R := C) (A := κVm) (B := D)).toRingHom
    let _ : IsProper (𝒳 ↘ Spec (.of R)) := h𝒳.isProper_model
    (∃! 𝔮₀ : MaximalSpectrum (κVm ⊗[C] D), 𝔮₀.asIdeal.comap dToBK = p_η) ∧
    ∀ 𝔮₀ : MaximalSpectrum (κVm ⊗[C] D), 𝔮₀.asIdeal.comap dToBK = p_η →
      (Module.finrank κVm ((κVm ⊗[C] D) ⧸ 𝔮₀.asIdeal ^ n₂) : ℤ) =
        ((𝒳 ↘ Spec (.of R)).fiberMultiplicity η : ℤ) *
          specialFiberComponentDeg K 𝒳 hη.choose M := by
  intro R C Vm κVm D p_η _ dToBK _
  let φ := modelChart1PolyHom (R := R) M s₀ s₁ hcov
  have _ : p_η.IsPrime := (hU₁_aff.primeIdealOf ⟨η, hη_U₁⟩).isPrime
  obtain ⟨huniq, heq⟩ := kv_tensor_unique_max_over_prime D φ hC_D p_η hp_comap hn₂_pos hn₂
  refine ⟨huniq, fun 𝔮₀ h𝔮₀ ↦ ?_⟩
  obtain ⟨e𝔮₀⟩ := heq 𝔮₀ h𝔮₀
  let L_η := Localization.AtPrime p_η
  let _ : Algebra R D := (φ.comp Polynomial.C).toAlgebra
  let I_η : Ideal L_η := (IsLocalRing.maximalIdeal R).map (algebraMap R L_η)
  let _ : Algebra κVm (L_η ⧸ I_η) := (κVmToQuotIηHom φ p_η hp_comap).toAlgebra
  have hfin_loc : Module.Finite κVm (L_η ⧸ I_η) :=
    Module.Finite.equiv (e𝔮₀.toLinearEquiv : ((κVm ⊗[C] D) ⧸ 𝔮₀.asIdeal ^ n₂) ≃ₗ[κVm] (L_η ⧸ I_η))
  have hlocal := local_fiberMultiplicity_mul_residueDegree h𝒳 hdim M s₀ s₁ hcov hU₁_aff
    hη hη_U₁ hp_comap hfin_loc
  rw [← hlocal, ← e𝔮₀.toLinearEquiv.finrank_eq]

end LocalResidueAndLength

end AlgebraicGeometry.CurveHorizontalMultLocal
