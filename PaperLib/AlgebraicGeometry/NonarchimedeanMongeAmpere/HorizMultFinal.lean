module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.HorizMultLocal

import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Final Horizontal Multiplicity Identity for Projective Curve Models

Assembles the local residue/length computation (`HorizMultLocal`), the connected-component
rank splitting (`HorizMultRank`), the connected-component reduction-center bridge
(`HorizMultBridge`), and the CRT idempotent splitting (`HorizMultIdentity`)
into `horizontal_multiplicity_identity`.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.projectiveLine
open AlgebraicGeometry.CurveDegree AlgebraicGeometry.CurveHorizontalMult
open AlgebraicGeometry.CurveHorizontalMultBridge AlgebraicGeometry.CurveHorizontalMultIdentity
open AlgebraicGeometry.CurveHorizontalMultLocal AlgebraicGeometry.CurveHorizontalMultScheme
open AlgebraicGeometry.CurveWeilCurve AlgebraicGeometry.FiberMultiplicity
open AlgebraicGeometry.GraphCompactification
open PaperLib.RingTheory
open scoped BigOperators TensorProduct

namespace AlgebraicGeometry.CurveHorizontalMultFinal

section GaussPointFromFinite

private lemma closed_singleton_of_ne_genericPoint {κ : Type u} [Field κ] {V : Scheme.{u}}
    [V.Over (Spec (.of κ))] [IsIntegral V] [LocallyOfFiniteType (V ↘ Spec (.of κ))]
    (hdim : V.varietyDim κ = 1) {v : V} (hv : v ≠ genericPoint V) :
    IsClosed ({v} : Set V) := by
  rw [← closure_eq_iff_isClosed]
  refine subset_antisymm (fun w hw ↦ ?_) subset_closure
  by_contra hwv
  have hvw : v ⤳ w := specializes_iff_mem_closure.mpr hw
  have hgv : genericPoint V ⤳ v := genericPoint_specializes v
  let cw : IrreducibleCloseds V := ⟨closure {w}, isIrreducible_singleton.closure, isClosed_closure⟩
  let cv : IrreducibleCloseds V := ⟨closure {v}, isIrreducible_singleton.closure, isClosed_closure⟩
  let cg : IrreducibleCloseds V :=
    ⟨closure {genericPoint V}, isIrreducible_singleton.closure, isClosed_closure⟩
  have hchain1 : cw < cv := by
    refine lt_of_le_of_ne
      ((isClosed_closure.closure_subset_iff).mpr (Set.singleton_subset_iff.mpr hw)) fun heq ↦ ?_
    have hv_cl : v ∈ closure {w} := by
      have : v ∈ (cv : Set V) := subset_closure rfl
      rwa [← heq] at this
    exact hwv (hvw.antisymm (specializes_iff_mem_closure.mpr hv_cl)).eq.symm
  have hchain2 : cv < cg := by
    refine lt_of_le_of_ne
      ((isClosed_closure.closure_subset_iff).mpr
        (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp hgv))) fun heq ↦ ?_
    have hg_cl : genericPoint V ∈ closure {v} := by
      have : genericPoint V ∈ (cg : Set V) := subset_closure rfl
      rwa [← heq] at this
    exact hv (hgv.antisymm (specializes_iff_mem_closure.mpr hg_cl)).eq.symm
  have hkd1 : topologicalKrullDim V = (1 : WithBot ℕ∞) := by
    rw [Scheme.topologicalKrullDim_eq_varietyDim κ, hdim]; rfl
  have hle_one : ∀ c : IrreducibleCloseds V, Order.height c ≤ (1 : ℕ∞) := fun c ↦ by
    have hkd_le : (Order.height c : WithBot ℕ∞) ≤ topologicalKrullDim V :=
      Order.height_le_krullDim c
    rw [hkd1] at hkd_le
    exact WithBot.coe_le_coe.mp hkd_le
  have hlt_top : ∀ c : IrreducibleCloseds V, Order.height c < ⊤ := fun c ↦
    lt_of_le_of_lt (hle_one c) (by decide)
  have hlt1 : Order.height cw < Order.height cv := Order.height_strictMono hchain1 (hlt_top cw)
  have hlt2 : Order.height cv < Order.height cg := Order.height_strictMono hchain2 (hlt_top cv)
  obtain ⟨nw, hnw⟩ := WithTop.ne_top_iff_exists.mp (hlt_top cw).ne
  obtain ⟨nv, hnv⟩ := WithTop.ne_top_iff_exists.mp (hlt_top cv).ne
  obtain ⟨ng, hng⟩ := WithTop.ne_top_iff_exists.mp (hlt_top cg).ne
  have hng1 : ng ≤ 1 := by
    have := hle_one cg; rw [← hng] at this; exact WithTop.coe_le_coe.mp this
  have h12 : nw < nv := by rw [← hnw, ← hnv] at hlt1; exact WithTop.coe_lt_coe.mp hlt1
  have h23 : nv < ng := by rw [← hnv, ← hng] at hlt2; exact WithTop.coe_lt_coe.mp hlt2
  omega

private lemma eq_gaussPoint_of_isFinite_pair {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}}
    [X.Over (Spec (.of K))] [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    {j : X ⟶ 𝒳} (_h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    (M : InvertibleSheaf 𝒳) (s₀ s₁ : Γ(M.obj, ⊤))
    (hcov : M.obj.nonvanishingLocus s₀ ⊔ M.obj.nonvanishingLocus s₁ = ⊤)
    (hfin : IsFinite (pairToProjectiveLine (NormedField.valuationSubring K) M s₀ s₁ hcov))
    {η : 𝒳} (hη : η ∈ topSpecialFiberPoints K 𝒳) :
    pairToProjectiveLine (NormedField.valuationSubring K) M s₀ s₁ hcov η =
      baseChangeProjMap (NormedField.valuationSubring K)
        (IsLocalRing.ResidueField (NormedField.valuationSubring K))
        (genericPoint (projectiveLine
          (IsLocalRing.ResidueField (NormedField.valuationSubring K)))) := by
  classical
  let R := NormedField.valuationSubring K
  let κ := IsLocalRing.ResidueField R
  let PR := projectiveLine R
  let Pκ := projectiveLine κ
  let ψ := pairToProjectiveLine R M s₀ s₁ hcov
  let bκ : Pκ ⟶ PR := baseChangeProjMap R κ
  have hψ_over : ψ ≫ (PR ↘ Spec (.of R)) = 𝒳 ↘ Spec (.of R) :=
    pairToProjectiveLine_over R M s₀ s₁ hcov
  have hψη_s : (PR ↘ Spec (.of R)) (ψ η) = IsLocalRing.closedPoint R := by
    have h1 : (PR ↘ Spec (.of R)) (ψ η) = (𝒳 ↘ Spec (.of R)) η := by
      rw [← hψ_over]; rfl
    rw [h1]
    exact hη.1
  let iκ : Spec (.of κ) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R κ))
  have hpbκ := isPullback_baseChangeProjMap R κ
  have hrange_b : Set.range bκ = {y : PR | (PR ↘ Spec (.of R)) y = IsLocalRing.closedPoint R} := by
    let isoPb := hpbκ.isoPullback
    have hfst : isoPb.hom ≫ pullback.fst (PR ↘ Spec (.of R)) iκ = bκ := by
      convert hpbκ.isoPullback_hom_fst
    have h1 : Set.range bκ = Set.range (pullback.fst (PR ↘ Spec (.of R)) iκ) := by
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
  obtain ⟨y, hy⟩ : ψ η ∈ Set.range bκ := hrange_b.symm ▸ hψη_s
  rw [← hy]
  congr 1
  by_contra hy_ne
  have hPκ_dim : Pκ.varietyDim κ = 1 := by
    have hkrull : topologicalKrullDim Pκ = 1 :=
      (projectiveLine.isCurveOver κ).topologicalKrullDim_eq_one
    have hvd := Scheme.topologicalKrullDim_eq_varietyDim κ (X := Pκ)
    rw [hkrull] at hvd
    exact Nat.cast_injective (R := ENat) (WithBot.coe_injective hvd.symm)
  have hy_cl : IsClosed ({y} : Set Pκ) := closed_singleton_of_ne_genericPoint hPκ_dim hy_ne
  have _ : LocallyOfFiniteType (Pκ ↘ Spec (.of κ)) := inferInstance
  let _ : Algebra κ (Pκ.residueField y) := Pκ.residueFieldBaseAlgebra κ y
  have _ : FiniteDimensional κ (Pκ.residueField y) :=
    Scheme.finiteDimensional_residueField_of_isClosed κ hy_cl
  let _ : IsClosedImmersion bκ := isClosedImmersion_baseChangeProjMap_residue R
  have _ : IsIso (bκ.residueFieldMap y) := inferInstance
  have hy_s : (PR ↘ Spec (.of R)) (bκ y) = IsLocalRing.closedPoint R := by
    rw [hy]; exact hψη_s
  let _ : Algebra κ (PR.residueField (bκ y)) :=
    (specialFiberResidueFieldHom K PR hy_s).toAlgebra
  let e_b : PR.residueField (bκ y) ≃+* Pκ.residueField y :=
    (asIso (bκ.residueFieldMap y)).commRingCatIsoToRingEquiv
  have hcomm_b : ∀ a : κ, e_b (algebraMap κ (PR.residueField (bκ y)) a) =
      algebraMap κ (Pκ.residueField y) a := fun a ↦ by
    obtain ⟨c, rfl⟩ := IsLocalRing.residue_surjective a
    have hres_PR : algebraMap κ (PR.residueField (bκ y)) (IsLocalRing.residue R c) =
        algebraMap R (PR.residueField (bκ y)) c :=
      specialFiberResidueFieldHom_residue K PR hy_s c
    rw [hres_PR]
    have hspec : Spec.map (CommRingCat.ofHom (algebraMap R (PR.residueField (bκ y))) ≫
        bκ.residueFieldMap y) =
        Spec.map (CommRingCat.ofHom (IsLocalRing.residue R) ≫
          CommRingCat.ofHom (algebraMap κ (Pκ.residueField y))) := by
      rw [Spec.map_comp, Spec.map_comp,
        ← Scheme.fromSpecResidueField_comp_over R PR (bκ y),
        Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField_assoc,
        hpbκ.w, ← Category.assoc, ← Scheme.fromSpecResidueField_comp_over κ Pκ y]
      rfl
    have hhom := Spec.map_injective hspec
    exact congrArg (fun f : CommRingCat.of R ⟶ CommRingCat.of (Pκ.residueField y) ↦ f.hom c) hhom
  let _ : Algebra κ (𝒳.residueField η) :=
    (specialFiberResidueFieldHom K 𝒳 hη.1).toAlgebra
  have _ : ψ.IsOver (Spec (.of R)) :=
    (Scheme.Hom.isOver_iff (f := ψ) (S := Spec (.of R))).mpr hψ_over
  have hcongr_R : ∀ (u v : PR) (huv : u = v) (c : R),
      (PR.residueFieldCongr huv).hom.hom (algebraMap R (PR.residueField u) c) =
        algebraMap R (PR.residueField v) c := by
    rintro u _ rfl c
    simp
  have hcomm_ψ : ∀ a : κ,
      (ψ.residueFieldMap η).hom ((PR.residueFieldCongr hy).hom.hom
        (e_b.symm (algebraMap κ (Pκ.residueField y) a))) =
      algebraMap κ (𝒳.residueField η) a := fun a ↦ by
    rw [← hcomm_b a, e_b.symm_apply_apply]
    obtain ⟨c, rfl⟩ := IsLocalRing.residue_surjective a
    have hres1 : algebraMap κ (PR.residueField (bκ y)) (IsLocalRing.residue R c) =
        algebraMap R (PR.residueField (bκ y)) c :=
      specialFiberResidueFieldHom_residue K PR hy_s c
    have hres2 : algebraMap κ (𝒳.residueField η) (IsLocalRing.residue R c) =
        algebraMap R (𝒳.residueField η) c :=
      specialFiberResidueFieldHom_residue K 𝒳 hη.1 c
    rw [hres1, hres2, hcongr_R (bκ y) (ψ η) hy c]
    exact Scheme.Hom.residueFieldMap_algebraMap R ψ η c
  let f_res : Pκ.residueField y →+* 𝒳.residueField η :=
    ((ψ.residueFieldMap η).hom.comp (PR.residueFieldCongr hy).hom.hom).comp e_b.symm.toRingHom
  let _ : Algebra (Pκ.residueField y) (𝒳.residueField η) := f_res.toAlgebra
  have _ : IsScalarTower κ (Pκ.residueField y) (𝒳.residueField η) :=
    IsScalarTower.of_algebraMap_eq fun a ↦ (hcomm_ψ a).symm
  have _ : LocallyQuasiFinite ψ := inferInstance
  have hfin_map : (ψ.residueFieldMap η).hom.Finite := Scheme.Hom.finite_residueField ψ η
  have hfin_congr : (PR.residueFieldCongr hy).hom.hom.Finite :=
    RingHom.Finite.of_surjective _ (ConcreteCategory.bijective_of_isIso
      (PR.residueFieldCongr hy).hom).2
  have hfin_eb : e_b.symm.toRingHom.Finite :=
    RingHom.Finite.of_surjective _ e_b.symm.surjective
  have hfin_f : f_res.Finite := (hfin_map.comp hfin_congr).comp hfin_eb
  have _ : Module.Finite (Pκ.residueField y) (𝒳.residueField η) := hfin_f
  have _ : FiniteDimensional κ (𝒳.residueField η) :=
    Module.Finite.trans (Pκ.residueField y) (𝒳.residueField η)
  have _ : Algebra.IsAlgebraic κ (𝒳.residueField η) := Algebra.IsAlgebraic.of_finite κ _
  have htr0 : Algebra.trdeg κ (𝒳.residueField η) = 0 := _root_.trdeg_eq_zero
  exact one_ne_zero (hη.2.symm.trans htr0)

end GaussPointFromFinite

section IdempotentDimensionHelpers

private def rangeMulLeftEquivComponent {F B ι : Type*} [Field F] [CommRing B] [Algebra F B]
    [DecidableEq ι] {Q : ι → Type*} [∀ i, Semiring (Q i)] [∀ i, Algebra F (Q i)]
    (Ψ : B ≃ₐ[F] ∀ i : ι, Q i) (i₀ : ι) :
    LinearMap.range (LinearMap.mulLeft F (Ψ.symm (Pi.single i₀ 1))) ≃ₗ[F] Q i₀ :=
  { toFun := fun x ↦ (Ψ x.1) i₀
    invFun := fun q ↦ ⟨Ψ.symm (Pi.single i₀ q), Ψ.symm (Pi.single i₀ q), by
      change Ψ.symm (Pi.single i₀ 1) * Ψ.symm (Pi.single i₀ q) = Ψ.symm (Pi.single i₀ q)
      rw [← map_mul]
      congr 1
      ext j
      by_cases hj : j = i₀
      · subst hj; simp
      · simp [hj]⟩
    map_add' := fun x y ↦ by simp
    map_smul' := fun c x ↦ by simp
    left_inv := fun x ↦ by
      ext
      obtain ⟨y, hy⟩ := x.2
      change Ψ.symm (Pi.single i₀ 1) * y = x.1 at hy
      change Ψ.symm (Pi.single i₀ (Ψ x.1 i₀)) = x.1
      rw [← hy, map_mul, Ψ.apply_symm_apply]
      apply Ψ.injective
      rw [Ψ.apply_symm_apply]
      ext j
      by_cases hj : j = i₀
      · subst hj; simp
      · simp [hj]
    right_inv := fun q ↦ by simp }

private lemma finrank_range_mulLeft_equiv_component {F B ι : Type*} [Field F] [CommRing B]
    [Algebra F B] [DecidableEq ι] {Q : ι → Type*} [∀ i, Semiring (Q i)]
    [∀ i, Algebra F (Q i)] (Ψ : B ≃ₐ[F] ∀ i : ι, Q i) (i₀ : ι) :
    Module.finrank F (LinearMap.range (LinearMap.mulLeft F (Ψ.symm (Pi.single i₀ 1)))) =
      Module.finrank F (Q i₀) :=
  (rangeMulLeftEquivComponent Ψ i₀).finrank_eq

private lemma exists_prime_notMem_of_idempotent_ne_zero {B : Type*} [CommRing B] {u : B}
    (hu_idem : u * u = u) (hu_ne : u ≠ 0) :
    ∃ P : Ideal B, P.IsPrime ∧ u ∉ P := by
  by_contra h_all
  push Not at h_all
  have hu_nil : u ∈ nilradical B := by
    rw [nilradical, Ideal.radical_eq_sInf]
    refine Ideal.mem_sInf.mpr fun P hP ↦ h_all P hP.2
  obtain ⟨k, hk⟩ := hu_nil
  have hpow : ∀ m : ℕ, 1 ≤ m → u ^ m = u := fun m hm ↦ by
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m _ ih => rw [pow_succ, ih, hu_idem]
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have hk1 : (1 : B) = 0 := by simpa using hk
    exact hu_ne (by rw [← mul_one u, hk1, mul_zero])
  · exact hu_ne (by simpa [hpow k hk_pos] using hk)

private lemma piRight_congr_tmul_symm_piSingle {R F S ι : Type*}
    [CommRing R] [CommRing F] [Algebra R F] [CommRing S] [Algebra R S]
    [DecidableEq ι] [Fintype ι] {Dc : ι → Type*} [∀ i, CommRing (Dc i)] [∀ i, Algebra R (Dc i)]
    (e : S ≃ₐ[R] ∀ i, Dc i) (i₀ : ι) :
    (Algebra.TensorProduct.piRight R F F Dc)
      ((Algebra.TensorProduct.congr (AlgEquiv.refl : F ≃ₐ[F] F) e)
        ((1 : F) ⊗ₜ[R] e.symm (Pi.single i₀ 1))) = Pi.single i₀ 1 := by
  have h1 : (Algebra.TensorProduct.congr (AlgEquiv.refl : F ≃ₐ[F] F) e)
      ((1 : F) ⊗ₜ[R] e.symm (Pi.single i₀ 1)) = (1 : F) ⊗ₜ[R] Pi.single i₀ 1 := by
    change (1 : F) ⊗ₜ[R] e (e.symm (Pi.single i₀ 1)) = _
    rw [e.apply_symm_apply]
  rw [h1]
  change (fun i ↦ (1 : F) ⊗ₜ[R] Pi.single i₀ (1 : Dc i₀) i) = Pi.single i₀ 1
  ext i
  by_cases hi : i = i₀
  · subst hi
    rw [Pi.single_eq_same, Pi.single_eq_same]
    rfl
  · rw [Pi.single_eq_of_ne hi, TensorProduct.tmul_zero, Pi.single_eq_of_ne hi]

private lemma one_tmul_idem_of_idem {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] {x : B} (hx : x * x = x) :
    ((1 : A) ⊗ₜ[R] x) * ((1 : A) ⊗ₜ[R] x) = (1 : A) ⊗ₜ[R] x := by
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, hx]

private lemma algEquiv_symm_idem_of_idem {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (e : A ≃ₐ[R] B) {y : B} (hy : y * y = y) :
    e.symm y * e.symm y = e.symm y :=
  (map_mul e.symm y y).symm.trans (congrArg e.symm hy)

private lemma piSingle_idem_of_algEquiv {R S ι : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [DecidableEq ι] {Q : ι → Type*} [∀ i, Semiring (Q i)] [∀ i, Algebra R (Q i)]
    (Ψ : S ≃ₐ[R] ∀ i, Q i) (i : ι) :
    Ψ.symm (Pi.single i 1) * Ψ.symm (Pi.single i 1) = Ψ.symm (Pi.single i 1) := by
  apply Ψ.injective
  rw [map_mul, Ψ.apply_symm_apply]
  ext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

private lemma piSingle_orth_of_algEquiv {R S ι : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [DecidableEq ι] {Q : ι → Type*} [∀ i, Semiring (Q i)] [∀ i, Algebra R (Q i)]
    (Ψ : S ≃ₐ[R] ∀ i, Q i) {i k : ι} (hik : i ≠ k) :
    Ψ.symm (Pi.single i 1) * Ψ.symm (Pi.single k 1) = 0 := by
  apply Ψ.injective
  rw [map_mul, map_zero, Ψ.apply_symm_apply, Ψ.apply_symm_apply]
  ext j
  by_cases hj : j = i
  · subst hj; simp [hik.symm]
  · simp [hj]

private lemma piSingle_sum_of_algEquiv {R S ι : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [DecidableEq ι] [Fintype ι] {Q : ι → Type*} [∀ i, Semiring (Q i)] [∀ i, Algebra R (Q i)]
    (Ψ : S ≃ₐ[R] ∀ i, Q i) :
    (∑ i : ι, Ψ.symm (Pi.single i 1)) = 1 := by
  apply Ψ.injective
  rw [map_sum, map_one]
  ext i
  rw [Finset.sum_apply, Finset.sum_eq_single i
    (fun x _ hx ↦ by rw [Ψ.apply_symm_apply, Pi.single_eq_of_ne' hx])
    (fun h ↦ absurd (Finset.mem_univ i) h),
    Ψ.apply_symm_apply, Pi.single_eq_same, Pi.one_apply]

private lemma piSingle_mul_eq_zero_of_apply_eq_zero {R S ι : Type*}
    [CommRing R] [CommRing S] [Algebra R S] [DecidableEq ι]
    {Q : ι → Type*} [∀ i, CommRing (Q i)] [∀ i, Algebra R (Q i)]
    (Ψ : S ≃ₐ[R] ∀ i, Q i) (i : ι) {x : S} (hx : Ψ x i = 0) :
    Ψ.symm (Pi.single i 1) * x = 0 := by
  apply Ψ.injective
  rw [map_mul, map_zero, Ψ.apply_symm_apply]
  ext j
  by_cases hj : j = i
  · subst hj; simp [hx]
  · simp [hj]

private lemma cancelBaseChange_symm_one_tmul_one_tmul {C A_H κVm κBm D : Type u}
    [CommRing C] [CommRing A_H] [CommRing κVm] [CommRing κBm] [CommRing D]
    [Algebra C A_H] [Algebra C κVm] [Algebra C D] [Algebra C κBm]
    [Algebra A_H κBm] [Algebra κVm κBm]
    [IsScalarTower C A_H κBm] [IsScalarTower C κVm κBm] (d : D) :
    ((Algebra.TensorProduct.cancelBaseChange C A_H κBm κBm D).trans
      (Algebra.TensorProduct.cancelBaseChange C κVm κBm κBm D).symm).symm
        ((1 : κBm) ⊗ₜ[κVm] ((1 : κVm) ⊗ₜ[C] d)) =
    (1 : κBm) ⊗ₜ[A_H] ((1 : A_H) ⊗ₜ[C] d) := by
  rw [AlgEquiv.symm_trans_apply, AlgEquiv.symm_symm,
    Algebra.TensorProduct.cancelBaseChange_tmul, AlgEquiv.symm_apply_eq,
    Algebra.TensorProduct.cancelBaseChange_tmul, Algebra.smul_def, Algebra.smul_def,
    mul_one, mul_one, map_one, map_one]

private lemma mul_idem_mul_idem {A : Type*} [CommRing A] {a b : A}
    (ha : a * a = a) (hb : b * b = b) : (a * b) * (a * b) = a * b := by
  rw [mul_mul_mul_comm, ha, hb]

private abbrev compQuot (A_H : Type u) {C D : Type u} [CommRing C] [CommRing A_H] [CommRing D]
    [Algebra C A_H] [Algebra C D]
    [DiscreteTopology (ConnectedComponents (PrimeSpectrum (A_H ⊗[C] D)))]
    (c : ConnectedComponents (PrimeSpectrum (A_H ⊗[C] D))) : Type u :=
  (A_H ⊗[C] D) ⧸ PrimeSpectrum.connectedComponentsIdeal c

private noncomputable def compEquiv (A_H : Type u) {C D : Type u} [CommRing C] [CommRing A_H]
    [CommRing D] [Algebra C A_H] [Algebra C D]
    [Finite (ConnectedComponents (PrimeSpectrum (A_H ⊗[C] D)))]
    [DiscreteTopology (ConnectedComponents (PrimeSpectrum (A_H ⊗[C] D)))] :
    (A_H ⊗[C] D) ≃ₐ[A_H] ∀ c, compQuot A_H (C := C) (D := D) c :=
  TauCeti.HenselianLocalRing.algEquivPiQuotientConnectedComponentsIdeal
    (R := A_H) (S := A_H ⊗[C] D)

private noncomputable def crtEquiv (F Q : Type u) [Field F] [CommRing Q] [Algebra F Q]
    [IsArtinianRing Q] {n : ℕ} (hn : nilradical Q ^ n = ⊥) :
    Q ≃ₐ[F] ∀ 𝔮 : MaximalSpectrum Q, Q ⧸ 𝔮.asIdeal ^ n :=
  (((AlgEquiv.quotientBot Q Q).symm.trans
    (Ideal.quotientEquivAlgOfEq Q hn.symm)).trans
    (IsArtinianRing.quotNilradicalPowEquivPi Q n)).restrictScalars F

private noncomputable def kbBaseChangeEquiv (C A_H κVm κBm D : Type u)
    [CommRing C] [CommRing A_H] [CommRing κVm] [CommRing κBm] [CommRing D]
    [Algebra C A_H] [Algebra C κVm] [Algebra C D] [Algebra C κBm]
    [Algebra A_H κBm] [Algebra κVm κBm] [IsScalarTower C A_H κBm] [IsScalarTower C κVm κBm] :
    (κBm ⊗[A_H] (A_H ⊗[C] D)) ≃ₐ[κBm] (κBm ⊗[κVm] (κVm ⊗[C] D)) :=
  (Algebra.TensorProduct.cancelBaseChange C A_H κBm κBm D).trans
    (Algebra.TensorProduct.cancelBaseChange C κVm κBm κBm D).symm

private lemma exists_prime_connectedComponentsIdeal_comap_eq {C A_H κVm κBm D : Type u}
    [CommRing C] [CommRing A_H] [Field κVm] [Field κBm] [CommRing D]
    [Algebra C A_H] [Algebra C κVm] [Algebra C D] [Algebra C κBm]
    [Algebra A_H κBm] [Algebra κVm κBm]
    [IsScalarTower C A_H κBm] [IsScalarTower C κVm κBm]
    [IsArtinianRing (κVm ⊗[C] D)]
    [Finite (ConnectedComponents (PrimeSpectrum (A_H ⊗[C] D)))]
    [DiscreteTopology (ConnectedComponents (PrimeSpectrum (A_H ⊗[C] D)))]
    [DecidableEq (ConnectedComponents (PrimeSpectrum (A_H ⊗[C] D)))]
    [DecidableEq (MaximalSpectrum (κVm ⊗[C] D))]
    (n₂ : ℕ) (hn₂ : nilradical (κVm ⊗[C] D) ^ n₂ = ⊥)
    (c : ConnectedComponents (PrimeSpectrum (A_H ⊗[C] D)))
    (𝔮 : MaximalSpectrum (κVm ⊗[C] D))
    (hne0 :
      ((1 : κBm) ⊗ₜ[A_H] (compEquiv A_H (C := C) (D := D)).symm (Pi.single c 1)) *
        (kbBaseChangeEquiv C A_H κVm κBm D).symm
          ((1 : κBm) ⊗ₜ[κVm] (crtEquiv κVm (κVm ⊗[C] D) hn₂).symm (Pi.single 𝔮 1)) ≠ 0) :
    ∃ P_H : Ideal (A_H ⊗[C] D),
      P_H.IsPrime ∧
      PrimeSpectrum.connectedComponentsIdeal c ≤ P_H ∧
      P_H.comap (Algebra.TensorProduct.includeRight (R := C) (A := A_H) (B := D)).toRingHom =
        𝔮.asIdeal.comap
          (Algebra.TensorProduct.includeRight (R := C) (A := κVm) (B := D)).toRingHom := by
  let eDec := compEquiv A_H (C := C) (D := D)
  let e_CRT := crtEquiv κVm (κVm ⊗[C] D) hn₂
  let e_κBm := kbBaseChangeEquiv C A_H κVm κBm D
  let e_H := eDec.symm (Pi.single c 1)
  let e_𝔮 := e_CRT.symm (Pi.single 𝔮 1)
  let b_val : κBm ⊗[A_H] (A_H ⊗[C] D) := (1 : κBm) ⊗ₜ[A_H] e_H
  let f_val : κBm ⊗[A_H] (A_H ⊗[C] D) := e_κBm.symm ((1 : κBm) ⊗ₜ[κVm] e_𝔮)
  have hb_idem : b_val * b_val = b_val :=
    one_tmul_idem_of_idem (piSingle_idem_of_algEquiv eDec c)
  have hf_idem : f_val * f_val = f_val :=
    algEquiv_symm_idem_of_idem e_κBm (one_tmul_idem_of_idem (piSingle_idem_of_algEquiv e_CRT 𝔮))
  have hmul_idem : (b_val * f_val) * (b_val * f_val) = b_val * f_val :=
    mul_idem_mul_idem hb_idem hf_idem
  obtain ⟨𝔓, h𝔓_prime, h𝔓_not⟩ := exists_prime_notMem_of_idempotent_ne_zero hmul_idem hne0
  have hb_not : b_val ∉ 𝔓 := fun hb ↦ h𝔓_not (𝔓.mul_mem_right _ hb)
  have hf_not : f_val ∉ 𝔓 := fun hf ↦ h𝔓_not (𝔓.mul_mem_left _ hf)
  let to_κBm_H : (A_H ⊗[C] D) →+* (κBm ⊗[A_H] (A_H ⊗[C] D)) :=
    (Algebra.TensorProduct.includeRight (R := A_H) (A := κBm) (B := A_H ⊗[C] D)).toRingHom
  let to_κBm_BK : (κVm ⊗[C] D) →+* (κBm ⊗[A_H] (A_H ⊗[C] D)) :=
    (RingHomClass.toRingHom e_κBm.symm.toAlgHom).comp
      (Algebra.TensorProduct.includeRight (R := κVm) (A := κBm) (B := κVm ⊗[C] D)).toRingHom
  let P_H : Ideal (A_H ⊗[C] D) := 𝔓.comap to_κBm_H
  let P_BK : Ideal (κVm ⊗[C] D) := 𝔓.comap to_κBm_BK
  have hP_H_prime : P_H.IsPrime := Ideal.IsPrime.comap to_κBm_H
  have hP_BK_prime : P_BK.IsPrime := Ideal.IsPrime.comap to_κBm_BK
  have hcomp_le : PrimeSpectrum.connectedComponentsIdeal c ≤ P_H := by
    intro x hx
    have hx0 : eDec x c = 0 := by
      change TauCeti.HenselianLocalRing.algEquivPiQuotientConnectedComponentsIdeal
        (R := A_H) (S := A_H ⊗[C] D) x c = 0
      rw [TauCeti.HenselianLocalRing.algEquivPiQuotientConnectedComponentsIdeal_apply]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
    have hxm : e_H * x = 0 := piSingle_mul_eq_zero_of_apply_eq_zero eDec c hx0
    have hmem : e_H * x ∈ P_H := hxm.symm ▸ P_H.zero_mem
    exact (hP_H_prime.mem_or_mem hmem).resolve_left fun he ↦ by
      rw [Ideal.mem_comap] at he
      exact hb_not he
  have hP_BK_eq : P_BK = 𝔮.asIdeal := by
    have hpow_le : 𝔮.asIdeal ^ n₂ ≤ P_BK := by
      intro x hx
      have hx0 : e_CRT x 𝔮 = 0 := by
        change Ideal.Quotient.mk (𝔮.asIdeal ^ n₂) x = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
      have hxm : e_𝔮 * x = 0 := piSingle_mul_eq_zero_of_apply_eq_zero e_CRT 𝔮 hx0
      have hmem : e_𝔮 * x ∈ P_BK := hxm.symm ▸ P_BK.zero_mem
      exact (hP_BK_prime.mem_or_mem hmem).resolve_left fun he ↦ by
        rw [Ideal.mem_comap] at he
        exact hf_not he
    exact (𝔮.isMaximal.eq_of_le hP_BK_prime.ne_top (hP_BK_prime.le_of_pow_le hpow_le)).symm
  refine ⟨P_H, hP_H_prime, hcomp_le, ?_⟩
  rw [← hP_BK_eq]
  ext d
  rw [Ideal.mem_comap, Ideal.mem_comap, Ideal.mem_comap, Ideal.mem_comap]
  have hmap :
      to_κBm_H ((Algebra.TensorProduct.includeRight (R := C) (A := A_H) (B := D)).toRingHom d) =
      to_κBm_BK ((Algebra.TensorProduct.includeRight (R := C) (A := κVm) (B := D)).toRingHom d) :=
    (cancelBaseChange_symm_one_tmul_one_tmul d).symm
  rw [hmap]

private lemma idempotent_partition_finrank_eq {F M ι₁ ι₂ : Type*} [Field F] [CommRing M]
    [Algebra F M] [Module.Finite F M]
    [DecidableEq ι₁] [Fintype ι₁] [DecidableEq ι₂] [Finite ι₂]
    {Q₁ : ι₁ → Type*} [∀ i, Semiring (Q₁ i)] [∀ i, Algebra F (Q₁ i)]
    {Q₂ : ι₂ → Type*} [∀ j, Semiring (Q₂ j)] [∀ j, Algebra F (Q₂ j)]
    (Ψ₁ : M ≃ₐ[F] ∀ i, Q₁ i) (Ψ₂ : M ≃ₐ[F] ∀ j, Q₂ j)
    (P : ι₁ → Prop) [DecidablePred P] (j₀ : ι₂)
    (hcross : ∀ i j, ((P i ∧ j ≠ j₀) ∨ (¬ P i ∧ j = j₀)) →
      Ψ₁.symm (Pi.single i 1) * Ψ₂.symm (Pi.single j 1) = 0) :
    (∑ i with P i, Module.finrank F (Q₁ i)) = Module.finrank F (Q₂ j₀) := by
  let _ : Fintype ι₂ := Fintype.ofFinite _
  let b : ι₁ → M := fun i ↦ Ψ₁.symm (Pi.single i 1)
  let f : ι₂ → M := fun j ↦ Ψ₂.symm (Pi.single j 1)
  have hb_sum : ∑ i, b i = 1 := piSingle_sum_of_algEquiv Ψ₁
  have hf_sum : ∑ j, f j = 1 := piSingle_sum_of_algEquiv Ψ₂
  have hsum_eq : ∑ i with P i, b i = f j₀ := by
    have h1 : ∀ i ∈ Finset.univ.filter P, ∀ j ∉ ({j₀} : Finset ι₂), b i * f j = 0 := by
      intro i hi j hj
      exact hcross i j (.inl ⟨(Finset.mem_filter.mp hi).2, fun h ↦ hj (Finset.mem_singleton.mpr h)⟩)
    have h2 : ∀ i ∉ Finset.univ.filter P, ∀ j ∈ ({j₀} : Finset ι₂), b i * f j = 0 := by
      intro i hi j hj
      exact hcross i j (.inr ⟨fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩),
        Finset.mem_singleton.mp hj⟩)
    simpa using sum_idempotent_eq_of_cross_zero b f hb_sum hf_sum (Finset.univ.filter P) {j₀} h1 h2
  have hb_idem : ∀ i, b i * b i = b i := fun i ↦ piSingle_idem_of_algEquiv Ψ₁ i
  have hb_orth : ∀ i₁ i₂, i₁ ≠ i₂ → b i₁ * b i₂ = 0 :=
    fun _ _ hne ↦ piSingle_orth_of_algEquiv Ψ₁ hne
  have hL : (∑ i with P i, Module.finrank F (Q₁ i)) =
      Module.finrank F (LinearMap.range (LinearMap.mulLeft F (∑ i with P i, b i))) := by
    rw [finrank_range_mulLeft_sum_idempotent _ b hb_idem hb_orth]
    exact Finset.sum_congr rfl fun i _ ↦ (finrank_range_mulLeft_equiv_component Ψ₁ i).symm
  have hR : Module.finrank F (LinearMap.range (LinearMap.mulLeft F (f j₀))) =
      Module.finrank F (Q₂ j₀) := finrank_range_mulLeft_equiv_component Ψ₂ j₀
  rw [hL, hsum_eq, hR]

private lemma generic_bm_idempotent_rank_bridge {C A_H κVm κBm D : Type u}
    [CommRing C] [CommRing A_H] [Field κVm] [Field κBm] [CommRing D]
    [Algebra C A_H] [Algebra C κVm] [Algebra C D] [Algebra C κBm]
    [Algebra A_H κBm] [Algebra κVm κBm]
    [IsScalarTower C A_H κBm] [IsScalarTower C κVm κBm]
    [Module.Finite κVm (κVm ⊗[C] D)] [IsArtinianRing (κVm ⊗[C] D)]
    [Module.Finite A_H (A_H ⊗[C] D)]
    [DiscreteTopology (ConnectedComponents (PrimeSpectrum (A_H ⊗[C] D)))]
    [Fintype (ConnectedComponents (PrimeSpectrum (A_H ⊗[C] D)))]
    (n₂ : ℕ) (hn₂ : nilradical (κVm ⊗[C] D) ^ n₂ = ⊥)
    (P : ConnectedComponents (PrimeSpectrum (A_H ⊗[C] D)) → Prop) [DecidablePred P]
    (𝔮₀ : MaximalSpectrum (κVm ⊗[C] D))
    (hno_prime :
      ∀ c (𝔮 : MaximalSpectrum (κVm ⊗[C] D)),
        ((P c ∧ 𝔮 ≠ 𝔮₀) ∨ (¬ P c ∧ 𝔮 = 𝔮₀)) →
        ∀ P_H : Ideal (A_H ⊗[C] D),
          P_H.IsPrime →
          PrimeSpectrum.connectedComponentsIdeal c ≤ P_H →
          P_H.comap (Algebra.TensorProduct.includeRight (R := C) (A := A_H) (B := D)).toRingHom ≠
            𝔮.asIdeal.comap
              (Algebra.TensorProduct.includeRight (R := C) (A := κVm) (B := D)).toRingHom) :
    (∑ c with P c, Module.finrank κBm (κBm ⊗[A_H]
      ((A_H ⊗[C] D) ⧸ PrimeSpectrum.connectedComponentsIdeal c))) =
    Module.finrank κVm ((κVm ⊗[C] D) ⧸ 𝔮₀.asIdeal ^ n₂) := by
  classical
  have _ : Finite (MaximalSpectrum (κVm ⊗[C] D)) :=
    have _ : Finite {I : Ideal (κVm ⊗[C] D) // I.IsMaximal} :=
      (@IsArtinianRing.setOfPred_isMaximal_finite (κVm ⊗[C] D) _ inferInstance).to_subtype
    Finite.of_equiv _ (MaximalSpectrum.equivSubtype _).symm
  let _ : Fintype (MaximalSpectrum (κVm ⊗[C] D)) := Fintype.ofFinite _
  let Dc := compQuot A_H (C := C) (D := D)
  let e_κBm := kbBaseChangeEquiv C A_H κVm κBm D
  let eDec := compEquiv A_H (C := C) (D := D)
  let e_CRT := crtEquiv κVm (κVm ⊗[C] D) hn₂
  obtain ⟨e_κBm_pi, hb_def⟩ :
      ∃ Ψ₁ : (κBm ⊗[A_H] (A_H ⊗[C] D)) ≃ₐ[κBm] ∀ c, (κBm ⊗[A_H] Dc c),
        ∀ c, Ψ₁.symm (Pi.single c 1) = (1 : κBm) ⊗ₜ[A_H] eDec.symm (Pi.single c 1) := by
    let Ψ₁ : (κBm ⊗[A_H] (A_H ⊗[C] D)) ≃ₐ[κBm] ∀ c, (κBm ⊗[A_H] Dc c) :=
      (Algebra.TensorProduct.congr (AlgEquiv.refl : κBm ≃ₐ[κBm] κBm) eDec).trans
        (Algebra.TensorProduct.piRight A_H κBm κBm Dc)
    refine ⟨Ψ₁, fun c ↦ Ψ₁.injective ?_⟩
    exact (Ψ₁.apply_symm_apply _).trans (piRight_congr_tmul_symm_piSingle eDec c).symm
  obtain ⟨e_κVm_pi, hf_def⟩ :
      ∃ Ψ₂ : (κBm ⊗[A_H] (A_H ⊗[C] D)) ≃ₐ[κBm]
          ∀ 𝔮 : MaximalSpectrum (κVm ⊗[C] D), (κBm ⊗[κVm] ((κVm ⊗[C] D) ⧸ 𝔮.asIdeal ^ n₂)),
        ∀ 𝔮, Ψ₂.symm (Pi.single 𝔮 1) =
          e_κBm.symm ((1 : κBm) ⊗ₜ[κVm] e_CRT.symm (Pi.single 𝔮 1)) := by
    let Ψ₂ : (κBm ⊗[A_H] (A_H ⊗[C] D)) ≃ₐ[κBm]
        ∀ 𝔮 : MaximalSpectrum (κVm ⊗[C] D), (κBm ⊗[κVm] ((κVm ⊗[C] D) ⧸ 𝔮.asIdeal ^ n₂)) :=
      e_κBm.trans ((Algebra.TensorProduct.congr (AlgEquiv.refl : κBm ≃ₐ[κBm] κBm) e_CRT).trans
        (Algebra.TensorProduct.piRight κVm κBm κBm _))
    refine ⟨Ψ₂, fun 𝔮 ↦ Ψ₂.injective ?_⟩
    rw [Ψ₂.apply_symm_apply]
    have h0 : Ψ₂ (e_κBm.symm ((1 : κBm) ⊗ₜ[κVm] e_CRT.symm (Pi.single 𝔮 1))) =
        (Algebra.TensorProduct.piRight κVm κBm κBm _)
          ((Algebra.TensorProduct.congr (AlgEquiv.refl : κBm ≃ₐ[κBm] κBm) e_CRT)
            ((1 : κBm) ⊗ₜ[κVm] e_CRT.symm (Pi.single 𝔮 1))) := by
      dsimp only [Ψ₂]
      rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, e_κBm.apply_symm_apply]
    rw [h0]
    exact (piRight_congr_tmul_symm_piSingle e_CRT 𝔮).symm
  have hcross : ∀ c 𝔮, ((P c ∧ 𝔮 ≠ 𝔮₀) ∨ (¬ P c ∧ 𝔮 = 𝔮₀)) →
      e_κBm_pi.symm (Pi.single c 1) * e_κVm_pi.symm (Pi.single 𝔮 1) = 0 := by
    intro c 𝔮 hbad
    rw [hb_def c, hf_def 𝔮]
    by_contra hne0
    obtain ⟨P_H, hP_H_prime, hcomp_le, hD_eq⟩ :=
      exists_prime_connectedComponentsIdeal_comap_eq n₂ hn₂ c 𝔮 hne0
    exact hno_prime c 𝔮 hbad P_H hP_H_prime hcomp_le hD_eq
  have _ : Module.Finite κBm (κBm ⊗[A_H] (A_H ⊗[C] D)) := Module.Finite.base_change A_H κBm _
  have hpart := idempotent_partition_finrank_eq e_κBm_pi e_κVm_pi P 𝔮₀ hcross
  have hR : Module.finrank κBm (κBm ⊗[κVm] ((κVm ⊗[C] D) ⧸ 𝔮₀.asIdeal ^ n₂)) =
      Module.finrank κVm ((κVm ⊗[C] D) ⧸ 𝔮₀.asIdeal ^ n₂) := by
    let _ : Module.Finite κVm ((κVm ⊗[C] D) ⧸ 𝔮₀.asIdeal ^ n₂) := Module.Finite.quotient κVm _
    exact (free_and_finrank_baseChange (B := κVm) (E := κBm)
      (M := (κVm ⊗[C] D) ⧸ 𝔮₀.asIdeal ^ n₂)).2
  exact hpart.trans hR

end IdempotentDimensionHelpers

section TensorTowerAndSides

private noncomputable def vmToBm (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] :
    Localization.AtPrime (polyGaussPrime (NormedField.valuationSubring K)) →+*
      Localization.AtPrime (henselianPolyOriginIdealMax (NormedField.valuationSubring K)) :=
  let R := NormedField.valuationSubring K
  let Bm := Localization.AtPrime (henselianPolyOriginIdealMax R)
  let hGauss_Bm : ∀ s : (polyGaussPrime R).primeCompl,
      IsUnit (algebraMap (HenselianPolyOrigin R) Bm (polyToHenselianPolyOrigin K s.1)) :=
    fun s ↦ by
      have hnot : polyToHenselianPolyOrigin K s.1 ∉ henselianPolyOriginIdealMax R := by
        intro hmem
        have hmem' : s.1 ∈ (henselianPolyOriginIdealMax R).comap (polyToHenselianPolyOrigin K) :=
          hmem
        rw [henselianPolyOriginIdealMax_comap_poly] at hmem'
        exact s.2 hmem'
      exact IsLocalization.map_units Bm
        (⟨polyToHenselianPolyOrigin K s.1, hnot⟩ : (henselianPolyOriginIdealMax R).primeCompl)
  IsLocalization.lift (g := (algebraMap (HenselianPolyOrigin R) Bm).comp
    (polyToHenselianPolyOrigin K)) hGauss_Bm

private lemma vmToBm_maximalIdeal_le (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] :
    (IsLocalRing.maximalIdeal
        (Localization.AtPrime (polyGaussPrime (NormedField.valuationSubring K)))).map
        (vmToBm K) ≤
      IsLocalRing.maximalIdeal
        (Localization.AtPrime (henselianPolyOriginIdealMax (NormedField.valuationSubring K))) := by
  let R := NormedField.valuationSubring K
  let Vm := Localization.AtPrime (polyGaussPrime R)
  let Bm := Localization.AtPrime (henselianPolyOriginIdealMax R)
  rw [Ideal.map_le_iff_le_comap]
  intro x hx
  have hx_map : x ∈ Ideal.map (algebraMap (Polynomial _) Vm) (polyGaussPrime R) := by
    rwa [IsLocalization.AtPrime.map_eq_maximalIdeal (p := polyGaussPrime R)]
  refine (Ideal.map_le_iff_le_comap.mpr fun P hP ↦ ?_) hx_map
  rw [Ideal.mem_comap, Ideal.mem_comap]
  change IsLocalization.lift (M := (polyGaussPrime R).primeCompl)
    (g := (algebraMap (HenselianPolyOrigin R) Bm).comp (polyToHenselianPolyOrigin K)) _
    (algebraMap (Polynomial _) Vm P) ∈ IsLocalRing.maximalIdeal Bm
  rw [IsLocalization.lift_eq, RingHom.comp_apply,
    IsLocalization.AtPrime.to_map_mem_maximal_iff Bm (henselianPolyOriginIdealMax R),
    ← Ideal.mem_comap, henselianPolyOriginIdealMax_comap_poly]
  exact hP

private lemma vmToBm_isLocalHom (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] :
    IsLocalHom (vmToBm K) :=
  ⟨fun a ha ↦ by
    by_contra hnu
    have hmem : a ∈ IsLocalRing.maximalIdeal
        (Localization.AtPrime (polyGaussPrime (NormedField.valuationSubring K))) :=
      (IsLocalRing.mem_maximalIdeal _).mpr hnu
    have hmem' : vmToBm K a ∈ IsLocalRing.maximalIdeal
        (Localization.AtPrime (henselianPolyOriginIdealMax (NormedField.valuationSubring K))) :=
      vmToBm_maximalIdeal_le K (Ideal.mem_map_of_mem _ hmem)
    exact ((IsLocalRing.mem_maximalIdeal _).mp hmem') ha⟩

private noncomputable def κVmToκBm (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] :
    IsLocalRing.ResidueField
        (Localization.AtPrime (polyGaussPrime (NormedField.valuationSubring K))) →+*
      IsLocalRing.ResidueField
        (Localization.AtPrime (henselianPolyOriginIdealMax (NormedField.valuationSubring K))) :=
  let _ : IsLocalHom (vmToBm K) := vmToBm_isLocalHom K
  IsLocalRing.ResidueField.map (vmToBm K)

private lemma κBm_isScalarTower_C_κVm (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K]
    [Algebra (@Localization.Away (Polynomial (NormedField.valuationSubring K)) _ 1)
      (HenselianPolyOrigin (NormedField.valuationSubring K))]
    (hH_map : algebraMap
        (@Localization.Away (Polynomial (NormedField.valuationSubring K)) _ 1)
        (HenselianPolyOrigin (NormedField.valuationSubring K)) =
      awayToHenselianPolyOrigin (K := K) (f := 1) (by simp))
    [Algebra (@Localization.Away (Polynomial (NormedField.valuationSubring K)) _ 1)
      (IsLocalRing.ResidueField
        (Localization.AtPrime (polyGaussPrime (NormedField.valuationSubring K))))]
    (hκVm_map : algebraMap
        (@Localization.Away (Polynomial (NormedField.valuationSubring K)) _ 1)
        (IsLocalRing.ResidueField
          (Localization.AtPrime (polyGaussPrime (NormedField.valuationSubring K)))) =
      (IsLocalRing.residue
          (Localization.AtPrime (polyGaussPrime (NormedField.valuationSubring K)))).comp
        (awayToPolyGauss (K := K) (f := 1) (by simp)))
    [Algebra
      (IsLocalRing.ResidueField
        (Localization.AtPrime (polyGaussPrime (NormedField.valuationSubring K))))
      (IsLocalRing.ResidueField
        (Localization.AtPrime (henselianPolyOriginIdealMax (NormedField.valuationSubring K))))]
    (hκVm_κBm_map : algebraMap
        (IsLocalRing.ResidueField
          (Localization.AtPrime (polyGaussPrime (NormedField.valuationSubring K))))
        (IsLocalRing.ResidueField
          (Localization.AtPrime (henselianPolyOriginIdealMax (NormedField.valuationSubring K)))) =
      κVmToκBm K)
    [Algebra (@Localization.Away (Polynomial (NormedField.valuationSubring K)) _ 1)
      (IsLocalRing.ResidueField
        (Localization.AtPrime (henselianPolyOriginIdealMax (NormedField.valuationSubring K))))]
    (hC_κBm : algebraMap
        (@Localization.Away (Polynomial (NormedField.valuationSubring K)) _ 1)
        (IsLocalRing.ResidueField
          (Localization.AtPrime (henselianPolyOriginIdealMax (NormedField.valuationSubring K)))) =
      (algebraMap (HenselianPolyOrigin (NormedField.valuationSubring K))
        (IsLocalRing.ResidueField
          (Localization.AtPrime
            (henselianPolyOriginIdealMax (NormedField.valuationSubring K))))).comp
        (algebraMap (@Localization.Away (Polynomial (NormedField.valuationSubring K)) _ 1)
          (HenselianPolyOrigin (NormedField.valuationSubring K)))) :
    IsScalarTower (@Localization.Away (Polynomial (NormedField.valuationSubring K)) _ 1)
      (IsLocalRing.ResidueField
        (Localization.AtPrime (polyGaussPrime (NormedField.valuationSubring K))))
      (IsLocalRing.ResidueField
        (Localization.AtPrime (henselianPolyOriginIdealMax (NormedField.valuationSubring K)))) := by
  let R := NormedField.valuationSubring K
  let C := Localization.Away (1 : Polynomial R)
  let A_H := HenselianPolyOrigin R
  let Bm := Localization.AtPrime (henselianPolyOriginIdealMax R)
  let κBm := IsLocalRing.ResidueField Bm
  let Vm := Localization.AtPrime (polyGaussPrime R)
  let κVm := IsLocalRing.ResidueField Vm
  refine IsScalarTower.of_algebraMap_eq fun c ↦ ?_
  let P := awayOnePolyEquiv R c
  have hcP : algebraMap (Polynomial R) C P = c :=
    (awayOnePolyEquiv R).injective (by rw [awayOnePolyEquiv_algebraMap])
  rw [← hcP, hC_κBm, RingHom.comp_apply, hH_map, hκVm_map, hκVm_κBm_map]
  change IsLocalRing.residue Bm (algebraMap A_H Bm
      (awayToHenselianPolyOrigin (K := K) (f := 1) (by simp) (algebraMap _ C P))) =
    κVmToκBm K (IsLocalRing.residue Vm
      (awayToPolyGauss (K := K) (f := 1) (by simp) (algebraMap _ C P)))
  rw [awayToHenselianPolyOrigin_algebraMap, awayToPolyGauss_algebraMap]
  have hres_map : κVmToκBm K (IsLocalRing.residue Vm (algebraMap (Polynomial R) Vm P)) =
      IsLocalRing.residue Bm (vmToBm K (algebraMap (Polynomial R) Vm P)) := by
    let _ : IsLocalHom (vmToBm K) := vmToBm_isLocalHom K
    exact IsLocalRing.ResidueField.map_residue (vmToBm K) (algebraMap (Polynomial R) Vm P)
  change IsLocalRing.residue Bm (algebraMap A_H Bm (polyToHenselianPolyOrigin K P)) = _
  rw [hres_map]
  dsimp only [vmToBm]
  rw [IsLocalization.lift_eq]
  rfl

private lemma isUnit_one_coeff_zero (R : Type u) [Semiring R] :
    IsUnit ((1 : Polynomial R).coeff 0) := by simp

private lemma k_side_cross_zero {K : Type u} [NontriviallyNormedField K]
    [CompleteSpace K] [IsUltrametricDist K]
    (D : Type u) [CommRing D]
    [Algebra (@Localization.Away (Polynomial (NormedField.valuationSubring K)) _ 1) D]
    (Q₁ : Type u) [CommRing Q₁] [Algebra K Q₁] [IsArtinianRing Q₁] :
    let R := NormedField.valuationSubring K
    let C := Localization.Away (1 : Polynomial R)
    let A_H := HenselianPolyOrigin R
    let _ : Algebra C K := (awayToField (K := K) (f := 1) (isUnit_one_coeff_zero R)).toAlgebra
    let _ : Algebra C A_H :=
      (awayToHenselianPolyOrigin (K := K) (f := 1) (isUnit_one_coeff_zero R)).toAlgebra
    ∀ (eQ₁ : (K ⊗[C] D) ≃ₐ[K] Q₁) (n₁ : ℕ) (hn₁ : nilradical Q₁ ^ n₁ = ⊥),
    ∀ [Module.Finite A_H (A_H ⊗[C] D)]
      [Finite (ConnectedComponents (PrimeSpectrum (A_H ⊗[C] D)))]
      [DiscreteTopology (ConnectedComponents (PrimeSpectrum (A_H ⊗[C] D)))]
      [DecidableEq (ConnectedComponents (PrimeSpectrum (A_H ⊗[C] D)))]
      [DecidableEq (MaximalSpectrum Q₁)]
      (cOf : MaximalSpectrum Q₁ → ConnectedComponents (PrimeSpectrum (A_H ⊗[C] D))),
      (∀ 𝔪 : MaximalSpectrum Q₁,
        PrimeSpectrum.connectedComponentsIdeal (cOf 𝔪) ≤
          𝔪.asIdeal.comap ((RingHomClass.toRingHom eQ₁.toAlgHom).comp
            (Algebra.TensorProduct.map (henselianPolyOriginToFieldAlg K)
              (AlgHom.id C D)).toRingHom)) →
    let eDec := compEquiv A_H (C := C) (D := D)
    let dhToQ₁ : (A_H ⊗[C] D) →+* Q₁ :=
      (RingHomClass.toRingHom eQ₁.toAlgHom).comp
        (Algebra.TensorProduct.map (henselianPolyOriginToFieldAlg K) (AlgHom.id C D)).toRingHom
    let e_CRT := crtEquiv K Q₁ hn₁
    ∀ c (𝔪 : MaximalSpectrum Q₁), c ≠ cOf 𝔪 →
      dhToQ₁ (eDec.symm (Pi.single c 1)) * e_CRT.symm (Pi.single 𝔪 1) = 0 := by
  intro R C A_H _ _ eQ₁ n₁ hn₁ _ _ _ _ _ cOf hcOf eDec dhToQ₁ e_CRT c 𝔪 hcne
  let toK : A_H →+* K :=
    (NormedField.valuationSubring K).subtype.comp (henselianPolyOriginToValuationSubring K)
  let _ : Algebra A_H K := toK.toAlgebra
  have htoK_eq : ∀ a : A_H, toK a = henselianPolyOriginToFieldAlg K a := fun a ↦
    (henselianPolyOriginToFieldAlg_apply a).symm
  have _ : IsScalarTower C A_H K := IsScalarTower.of_algebraMap_eq fun c ↦ by
    change algebraMap C K c = toK (algebraMap C A_H c)
    rw [htoK_eq]
    exact ((henselianPolyOriginToFieldAlg K).commutes c).symm
  let e_H (c : ConnectedComponents (PrimeSpectrum (A_H ⊗[C] D))) : A_H ⊗[C] D :=
    eDec.symm (Pi.single c 1)
  let g_Q (c : ConnectedComponents (PrimeSpectrum (A_H ⊗[C] D))) : Q₁ := dhToQ₁ (e_H c)
  let e_𝔪 (𝔪 : MaximalSpectrum Q₁) : Q₁ := e_CRT.symm (Pi.single 𝔪 1)
  by_contra hne0
  have hg_idem : g_Q c * g_Q c = g_Q c := by
    change dhToQ₁ (e_H c) * dhToQ₁ (e_H c) = dhToQ₁ (e_H c)
    rw [← map_mul, piSingle_idem_of_algEquiv eDec c]
  have he_idem : e_𝔪 𝔪 * e_𝔪 𝔪 = e_𝔪 𝔪 :=
    piSingle_idem_of_algEquiv e_CRT 𝔪
  have hmul_idem : (g_Q c * e_𝔪 𝔪) * (g_Q c * e_𝔪 𝔪) = g_Q c * e_𝔪 𝔪 := by
    calc (g_Q c * e_𝔪 𝔪) * (g_Q c * e_𝔪 𝔪)
        = (g_Q c * g_Q c) * (e_𝔪 𝔪 * e_𝔪 𝔪) := by ring
      _ = g_Q c * e_𝔪 𝔪 := by rw [hg_idem, he_idem]
  obtain ⟨𝔓, h𝔓_prime, h𝔓_not⟩ := exists_prime_notMem_of_idempotent_ne_zero hmul_idem hne0
  have hg_not : g_Q c ∉ 𝔓 := fun hg ↦ h𝔓_not (𝔓.mul_mem_right _ hg)
  have he_not : e_𝔪 𝔪 ∉ 𝔓 := fun he ↦ h𝔓_not (𝔓.mul_mem_left _ he)
  have h𝔓_max : 𝔓.IsMaximal := IsArtinianRing.isMaximal_of_isPrime 𝔓
  have hpow_le : 𝔪.asIdeal ^ n₁ ≤ 𝔓 := by
    intro x hx
    have hx0 : e_CRT x 𝔪 = 0 := by
      change Ideal.Quotient.mk (𝔪.asIdeal ^ n₁) x = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
    have hxm : e_𝔪 𝔪 * x = 0 := piSingle_mul_eq_zero_of_apply_eq_zero e_CRT 𝔪 hx0
    have hmem : e_𝔪 𝔪 * x ∈ 𝔓 := hxm.symm ▸ 𝔓.zero_mem
    exact (h𝔓_prime.mem_or_mem hmem).resolve_left he_not
  have h𝔓_eq : 𝔓 = 𝔪.asIdeal :=
    (𝔪.isMaximal.eq_of_le h𝔓_max.ne_top (h𝔓_prime.le_of_pow_le hpow_le)).symm
  have hc_mem : PrimeSpectrum.connectedComponentsIdeal (cOf 𝔪) ≤ 𝔪.asIdeal.comap dhToQ₁ :=
    hcOf 𝔪
  have he_H_in : e_H c ∈ PrimeSpectrum.connectedComponentsIdeal (cOf 𝔪) := by
    have h0 : Ideal.Quotient.mk (PrimeSpectrum.connectedComponentsIdeal (cOf 𝔪)) (e_H c) = 0 := by
      rw [← TauCeti.HenselianLocalRing.algEquivPiQuotientConnectedComponentsIdeal_apply
        (R := A_H) (S := A_H ⊗[C] D)]
      change eDec (e_H c) (cOf 𝔪) = 0
      dsimp only [e_H]
      rw [eDec.apply_symm_apply, Pi.single_eq_of_ne hcne.symm]
    exact Ideal.Quotient.eq_zero_iff_mem.mp h0
  exact hg_not (h𝔓_eq ▸ hc_mem he_H_in)

private lemma k_side_sum_eq_bt_finrank {K : Type u} [NontriviallyNormedField K]
    [CompleteSpace K] [IsUltrametricDist K] (D : Type u) [CommRing D] [IsDomain D]
    [Algebra (@Localization.Away (Polynomial (NormedField.valuationSubring K)) _ 1) D]
    [Module.Finite (@Localization.Away (Polynomial (NormedField.valuationSubring K)) _ 1) D]
    [FaithfulSMul (@Localization.Away (Polynomial (NormedField.valuationSubring K)) _ 1) D]
    (Q₁ : Type u) [CommRing Q₁] [Algebra K Q₁] [Module.Finite K Q₁]
    [IsArtinianRing Q₁] [Fintype (MaximalSpectrum Q₁)] :
    let R := NormedField.valuationSubring K
    let C := Localization.Away (1 : Polynomial R)
    let A_H := HenselianPolyOrigin R
    let Bt := Localization.AtPrime (henselianPolyOriginIdealX R)
    let _ : Algebra C K := (awayToField (K := K) (f := 1) (isUnit_one_coeff_zero R)).toAlgebra
    let _ : Algebra C A_H :=
      (awayToHenselianPolyOrigin (K := K) (f := 1) (isUnit_one_coeff_zero R)).toAlgebra
    let _ : Module.Finite A_H (A_H ⊗[C] D) := Module.Finite.base_change C A_H D
    let _ : Finite (ConnectedComponents (PrimeSpectrum (A_H ⊗[C] D))) :=
      TauCeti.HenselianLocalRing.finite_connectedComponents_primeSpectrum_of_finite
        A_H (A_H ⊗[C] D)
    let _ : DiscreteTopology (ConnectedComponents (PrimeSpectrum (A_H ⊗[C] D))) :=
      TauCeti.HenselianLocalRing.discreteTopology_connectedComponents_primeSpectrum_of_finite
        A_H (A_H ⊗[C] D)
    ∀ (eQ₁ : (K ⊗[C] D) ≃ₐ[K] Q₁) (n₁ : ℕ), 0 < n₁ → nilradical Q₁ ^ n₁ = ⊥ →
    let dhToKCD : (A_H ⊗[C] D) →ₐ[C] (K ⊗[C] D) :=
      Algebra.TensorProduct.map (henselianPolyOriginToFieldAlg K) (AlgHom.id C D)
    let dhToQ₁ : (A_H ⊗[C] D) →+* Q₁ :=
      (RingHomClass.toRingHom eQ₁.toAlgHom).comp dhToKCD.toRingHom
    let _ : ∀ P : Prop, Decidable P := Classical.propDecidable
    ∀ (cOf : MaximalSpectrum Q₁ → ConnectedComponents (PrimeSpectrum (A_H ⊗[C] D))),
      (∀ 𝔪 : MaximalSpectrum Q₁,
        PrimeSpectrum.connectedComponentsIdeal (cOf 𝔪) ≤ 𝔪.asIdeal.comap dhToQ₁) →
    ∀ c : ConnectedComponents (PrimeSpectrum (A_H ⊗[C] D)),
      Module.finrank Bt (Bt ⊗[A_H]
        ((A_H ⊗[C] D) ⧸ PrimeSpectrum.connectedComponentsIdeal c)) =
      ∑ 𝔪 : MaximalSpectrum Q₁ with cOf 𝔪 = c, Module.finrank K (Q₁ ⧸ 𝔪.asIdeal ^ n₁) := by
  intro R C A_H Bt _ _ _ _ _ eQ₁ n₁ hn₁_pos hn₁ dhToKCD dhToQ₁ _ cOf hcOf c₀
  let _ : Fintype (ConnectedComponents (PrimeSpectrum (A_H ⊗[C] D))) := Fintype.ofFinite _
  let Dc := compQuot A_H (C := C) (D := D)
  let eDec := compEquiv A_H (C := C) (D := D)
  let _ : Algebra C (Localization.AtPrime (polyGaussPrime R)) :=
    (awayToPolyGauss (K := K) (f := 1) (by simp)).toAlgebra
  obtain ⟨_, hcomp, _, _⟩ :=
    finiteDomainDecomposition_rank_eq (K := K) (1 : Polynomial R) (by simp) D
  let toK : A_H →+* K :=
    (NormedField.valuationSubring K).subtype.comp (henselianPolyOriginToValuationSubring K)
  let _ : Algebra A_H K := toK.toAlgebra
  have htoK_eq : ∀ a : A_H, toK a = henselianPolyOriginToFieldAlg K a := fun a ↦
    (henselianPolyOriginToFieldAlg_apply a).symm
  have _ : IsScalarTower C A_H K := IsScalarTower.of_algebraMap_eq fun c ↦ by
    change algebraMap C K c = toK (algebraMap C A_H c)
    rw [htoK_eq]
    exact ((henselianPolyOriginToFieldAlg K).commutes c).symm
  have hBt_to_K : Module.finrank Bt (Bt ⊗[A_H] Dc c₀) = Module.finrank K (K ⊗[A_H] Dc c₀) := by
    let _ : Module.Finite A_H (Dc c₀) := Module.Finite.quotient A_H _
    have _ : Module.Free Bt (Bt ⊗[A_H] Dc c₀) := (hcomp c₀).1
    have _ : Module.Finite Bt (Bt ⊗[A_H] Dc c₀) := Module.Finite.base_change A_H Bt _
    exact finrank_bt_eq_field (Dc c₀) (hcomp c₀).1 inferInstance
  rw [hBt_to_K]
  let e_K_cancel : (K ⊗[A_H] (A_H ⊗[C] D)) ≃ₐ[K] (K ⊗[C] D) :=
    Algebra.TensorProduct.cancelBaseChange C A_H K K D
  let e_K_pi : (K ⊗[A_H] (A_H ⊗[C] D)) ≃ₐ[K] ∀ c, (K ⊗[A_H] Dc c) :=
    (Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[K] K) eDec).trans
      (Algebra.TensorProduct.piRight A_H K K Dc)
  let e_Q₁_pi : Q₁ ≃ₐ[K] ∀ c, (K ⊗[A_H] Dc c) :=
    eQ₁.symm.trans (e_K_cancel.symm.trans e_K_pi)
  let e_H (c : ConnectedComponents (PrimeSpectrum (A_H ⊗[C] D))) : A_H ⊗[C] D :=
    eDec.symm (Pi.single c 1)
  let g_Q (c : ConnectedComponents (PrimeSpectrum (A_H ⊗[C] D))) : Q₁ :=
    dhToQ₁ (e_H c)
  have hg_eq : ∀ c, e_Q₁_pi (g_Q c) = Pi.single c 1 := fun c ↦ by
    have hdh_eq : dhToKCD (e_H c) = e_K_cancel (1 ⊗ₜ[A_H] e_H c) := by
      have hcomm : ∀ x : A_H ⊗[C] D, dhToKCD x = e_K_cancel (1 ⊗ₜ[A_H] x) := fun x ↦ by
        induction x using TensorProduct.inductionOn with
        | tmul a d =>
          change (henselianPolyOriginToFieldAlg K a) ⊗ₜ[C] d =
            Algebra.TensorProduct.cancelBaseChange C A_H K K D ((1 : K) ⊗ₜ[A_H] (a ⊗ₜ[C] d))
          rw [Algebra.TensorProduct.cancelBaseChange_tmul, ← htoK_eq a]
          have hsmul : a • (1 : K) = toK a := by rw [Algebra.smul_def, mul_one]; rfl
          rw [hsmul]
        | add x y hx hy => rw [map_add, TensorProduct.tmul_add, map_add, hx, hy]
      exact hcomm (e_H c)
    have heq1 : eQ₁.symm (dhToQ₁ (e_H c)) = dhToKCD (e_H c) := eQ₁.symm_apply_apply _
    have heq2 : e_K_cancel.symm (dhToKCD (e_H c)) = (1 : K) ⊗ₜ[A_H] e_H c :=
      (AlgEquiv.symm_apply_eq e_K_cancel).mpr hdh_eq
    have hstep : e_Q₁_pi (g_Q c) = e_K_pi (e_K_cancel.symm (eQ₁.symm (dhToQ₁ (e_H c)))) := rfl
    rw [hstep, heq1, heq2]
    exact piRight_congr_tmul_symm_piSingle eDec c
  have hg_single : ∀ c, g_Q c = e_Q₁_pi.symm (Pi.single c 1) := fun c ↦
    e_Q₁_pi.injective ((hg_eq c).trans (e_Q₁_pi.apply_symm_apply (Pi.single c 1)).symm)
  have hfin_c₀ : Module.finrank K (K ⊗[A_H] Dc c₀) =
      Module.finrank K (LinearMap.range (LinearMap.mulLeft K (g_Q c₀))) := by
    rw [hg_single c₀]
    exact (finrank_range_mulLeft_equiv_component e_Q₁_pi c₀).symm
  let e_CRT := crtEquiv K Q₁ hn₁
  let e_𝔪 (𝔪 : MaximalSpectrum Q₁) : Q₁ := e_CRT.symm (Pi.single 𝔪 1)
  have hg_sum : ∑ c, g_Q c = 1 := by
    have hs : ∀ c, g_Q c = e_Q₁_pi.symm (Pi.single c 1) := hg_single
    simp_rw [hs]
    exact piSingle_sum_of_algEquiv e_Q₁_pi
  have he_sum : ∑ 𝔪, e_𝔪 𝔪 = 1 := piSingle_sum_of_algEquiv e_CRT
  have hcross : ∀ c (𝔪 : MaximalSpectrum Q₁), c ≠ cOf 𝔪 → g_Q c * e_𝔪 𝔪 = 0 :=
    k_side_cross_zero D Q₁ eQ₁ n₁ hn₁ cOf hcOf
  have hsum_eq : g_Q c₀ = ∑ 𝔪 ∈ Finset.univ.filter (fun 𝔪 ↦ cOf 𝔪 = c₀), e_𝔪 𝔪 := by
    have h1 : ∀ c ∈ ({c₀} : Finset _), ∀ 𝔪 ∉ Finset.univ.filter (fun 𝔪 ↦ cOf 𝔪 = c₀),
        g_Q c * e_𝔪 𝔪 = 0 := by
      intro c hc 𝔪 h𝔪
      rw [Finset.mem_singleton] at hc
      rw [Finset.mem_filter] at h𝔪
      exact hcross c 𝔪 fun heq ↦ h𝔪 ⟨Finset.mem_univ 𝔪, hc ▸ heq.symm⟩
    have h2 : ∀ c ∉ ({c₀} : Finset _), ∀ 𝔪 ∈ Finset.univ.filter (fun 𝔪 ↦ cOf 𝔪 = c₀),
        g_Q c * e_𝔪 𝔪 = 0 := by
      intro c hc 𝔪 h𝔪
      rw [Finset.mem_singleton] at hc
      rw [Finset.mem_filter] at h𝔪
      exact hcross c 𝔪 fun heq ↦ hc (heq.trans h𝔪.2)
    have hs := sum_idempotent_eq_of_cross_zero g_Q e_𝔪 hg_sum he_sum
      {c₀} (Finset.univ.filter (fun 𝔪 ↦ cOf 𝔪 = c₀)) h1 h2
    simpa using hs
  have he_idem : ∀ 𝔪, e_𝔪 𝔪 * e_𝔪 𝔪 = e_𝔪 𝔪 := fun 𝔪 ↦ piSingle_idem_of_algEquiv e_CRT 𝔪
  have he_orth : ∀ 𝔪₁ 𝔪₂, 𝔪₁ ≠ 𝔪₂ → e_𝔪 𝔪₁ * e_𝔪 𝔪₂ = 0 :=
    fun 𝔪₁ 𝔪₂ hne ↦ piSingle_orth_of_algEquiv e_CRT hne
  rw [hfin_c₀, hsum_eq, finrank_range_mulLeft_sum_idempotent _ e_𝔪 he_idem he_orth]
  refine Finset.sum_congr rfl fun 𝔪 _ ↦ ?_
  exact finrank_range_mulLeft_equiv_component e_CRT 𝔪

private lemma bm_side_cross_zero {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}}
    [X.Over (Spec (.of K))] [IsIntegral X] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] [IsIntegral 𝒳]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j) (hdim : X.varietyDim K = 1)
    (M : InvertibleSheaf 𝒳) (s₀ s₁ : Γ(M.obj, ⊤))
    (hcov : M.obj.nonvanishingLocus s₀ ⊔ M.obj.nonvanishingLocus s₁ = ⊤)
    (hfin : IsFinite (pairToProjectiveLine (NormedField.valuationSubring K) M s₀ s₁ hcov))
    (hU₁_aff : IsAffineOpen (M.obj.nonvanishingLocus s₁))
    {η : 𝒳} (_hη : η ∈ topSpecialFiberPoints K 𝒳)
    (hη_U₁ : η ∈ M.obj.nonvanishingLocus s₁)
    (hp_comap : (hU₁_aff.primeIdealOf ⟨η, hη_U₁⟩).asIdeal.comap
      (modelChart1PolyHom (R := NormedField.valuationSubring K) M s₀ s₁ hcov) =
      polyGaussPrime (NormedField.valuationSubring K))
    [Algebra (@Localization.Away (Polynomial (NormedField.valuationSubring K)) _ 1)
      Γ(𝒳, M.obj.nonvanishingLocus s₁)]
    [Module.Finite (@Localization.Away (Polynomial (NormedField.valuationSubring K)) _ 1)
      Γ(𝒳, M.obj.nonvanishingLocus s₁)]
    (hC_D : ∀ P : Polynomial (NormedField.valuationSubring K),
      algebraMap (@Localization.Away (Polynomial (NormedField.valuationSubring K)) _ 1)
        Γ(𝒳, M.obj.nonvanishingLocus s₁) (algebraMap _ _ P) =
      modelChart1PolyHom (R := NormedField.valuationSubring K) M s₀ s₁ hcov P) :
    let R := NormedField.valuationSubring K
    let C := Localization.Away (1 : Polynomial R)
    let A_H := HenselianPolyOrigin R
    let D : Type u := Γ(𝒳, M.obj.nonvanishingLocus s₁)
    let Vm := Localization.AtPrime (polyGaussPrime R)
    let κVm := IsLocalRing.ResidueField Vm
    let _ : Algebra C A_H :=
      (awayToHenselianPolyOrigin (K := K) (f := 1) (isUnit_one_coeff_zero R)).toAlgebra
    let _ : Algebra C κVm :=
      ((IsLocalRing.residue Vm).comp
        (awayToPolyGauss (K := K) (f := 1) (isUnit_one_coeff_zero R))).toAlgebra
    let _ : Module.Finite A_H (A_H ⊗[C] D) := Module.Finite.base_change C A_H D
    let _ : Finite (ConnectedComponents (PrimeSpectrum (A_H ⊗[C] D))) :=
      TauCeti.HenselianLocalRing.finite_connectedComponents_primeSpectrum_of_finite A_H (A_H ⊗[C] D)
    let _ : DiscreteTopology (ConnectedComponents (PrimeSpectrum (A_H ⊗[C] D))) :=
      TauCeti.HenselianLocalRing.discreteTopology_connectedComponents_primeSpectrum_of_finite
        A_H (A_H ⊗[C] D)
    ∀ (𝔮₀ : MaximalSpectrum (κVm ⊗[C] D)),
      𝔮₀.asIdeal.comap
        (Algebra.TensorProduct.includeRight (R := C) (A := κVm) (B := D)).toRingHom =
        (hU₁_aff.primeIdealOf ⟨η, hη_U₁⟩).asIdeal →
      (∀ 𝔮 : MaximalSpectrum (κVm ⊗[C] D),
        𝔮.asIdeal.comap
          (Algebra.TensorProduct.includeRight (R := C) (A := κVm) (B := D)).toRingHom =
          (hU₁_aff.primeIdealOf ⟨η, hη_U₁⟩).asIdeal → 𝔮 = 𝔮₀) →
      Maximal (fun z : 𝒳 ↦ (𝒳 ↘ Spec (.of R)) z = IsLocalRing.closedPoint R) η →
      ∀ (ηOf : ConnectedComponents (PrimeSpectrum (A_H ⊗[C] D)) →
          {ξ : 𝒳 | (𝒳 ↘ Spec (.of R)) ξ = IsLocalRing.closedPoint R ∧
            Maximal (fun z : 𝒳 ↦ (𝒳 ↘ Spec (.of R)) z = IsLocalRing.closedPoint R) ξ}),
      (∀ c (P : Ideal (A_H ⊗[C] D)) (hP : P.IsPrime),
        PrimeSpectrum.connectedComponentsIdeal c ≤ P →
        (𝒳 ↘ Spec (.of R)) (hU₁_aff.fromSpec ⟨P.comap
          (RingHomClass.toRingHom (Algebra.TensorProduct.includeRight (R := C) (A := A_H)
            (B := D))), hP.comap _⟩) = IsLocalRing.closedPoint R →
        hU₁_aff.fromSpec ⟨P.comap
          (RingHomClass.toRingHom (Algebra.TensorProduct.includeRight (R := C) (A := A_H)
            (B := D))), hP.comap _⟩ ∈ closure ({(ηOf c).1} : Set 𝒳)) →
      ∀ c (𝔮 : MaximalSpectrum (κVm ⊗[C] D)),
        (((ηOf c).1 = η ∧ 𝔮 ≠ 𝔮₀) ∨ ((ηOf c).1 ≠ η ∧ 𝔮 = 𝔮₀)) →
        ∀ P_H : Ideal (A_H ⊗[C] D),
          P_H.IsPrime →
          PrimeSpectrum.connectedComponentsIdeal c ≤ P_H →
          P_H.comap (Algebra.TensorProduct.includeRight (R := C) (A := A_H) (B := D)).toRingHom ≠
            𝔮.asIdeal.comap
              (Algebra.TensorProduct.includeRight (R := C) (A := κVm) (B := D)).toRingHom := by
  intro R C A_H D Vm κVm _ _ _ _ _ 𝔮₀ h𝔮₀_comap h𝔮₀_uniq hmax_η ηOf hP_cl c 𝔮 hbad
    P_H hP_H_prime hcomp_le hD_eq
  let φ := modelChart1PolyHom (R := R) M s₀ s₁ hcov
  let p_η := (hU₁_aff.primeIdealOf ⟨η, hη_U₁⟩).asIdeal
  have _ : p_η.IsPrime := (hU₁_aff.primeIdealOf ⟨η, hη_U₁⟩).isPrime
  let _ : Algebra (Polynomial R) D := φ.toAlgebra
  have _ : Module.Finite (Polynomial R) D := modelChart1PolyHom_finite M s₀ s₁ hcov hfin
  have _ : Algebra.IsIntegral (Polynomial R) D := Algebra.IsIntegral.of_finite (Polynomial R) D
  obtain ⟨hD_dom, _, _, _⟩ := modelChart1_domain_and_faithful h𝒳 hdim M s₀ s₁ hcov hfin
  have _ : IsDomain D := hD_dom
  let dToDH : D →+* (A_H ⊗[C] D) :=
    (Algebra.TensorProduct.includeRight (R := C) (A := A_H) (B := D)).toRingHom
  let dToBK : D →+* (κVm ⊗[C] D) :=
    (Algebra.TensorProduct.includeRight (R := C) (A := κVm) (B := D)).toRingHom
  let P_D : Ideal D := P_H.comap dToDH
  have hP_D_prime : P_D.IsPrime := hP_H_prime.comap dToDH
  have hP_D_poly : P_D.comap φ = polyGaussPrime R := by
    rw [show P_D = 𝔮.asIdeal.comap dToBK from hD_eq]
    ext P
    rw [Ideal.mem_comap, Ideal.mem_comap]
    have h1 : dToBK (φ P) = (algebraMap (Polynomial R) κVm P) ⊗ₜ[C] (1 : D) := by
      change (1 : κVm) ⊗ₜ[C] φ P = _
      rw [← hC_D P, ← mul_one (algebraMap C D _), ← Algebra.smul_def,
        ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
      change (algebraMap C κVm (algebraMap (Polynomial R) C P)) ⊗ₜ[C] (1 : D) = _
      have hCVm : algebraMap C κVm (algebraMap (Polynomial R) C P) =
          algebraMap (Polynomial R) κVm P := by
        change IsLocalRing.residue Vm (awayToPolyGauss (K := K) (f := 1) (by simp)
          (algebraMap (Polynomial R) C P)) = _
        rw [awayToPolyGauss_algebraMap]
        rfl
      rw [hCVm]
    have h2 : (algebraMap (Polynomial R) κVm P) ⊗ₜ[C] (1 : D) =
        algebraMap κVm (κVm ⊗[C] D) (algebraMap (Polynomial R) κVm P) := rfl
    rw [h1, h2]
    constructor
    · intro hmem
      by_contra hP_not
      have hu : IsUnit (algebraMap (Polynomial R) κVm P) := IsUnit.mk0 _ fun h0 ↦ by
        change IsLocalRing.residue Vm (algebraMap (Polynomial R) Vm P) = 0 at h0
        rw [IsLocalRing.residue_eq_zero_iff,
          IsLocalization.AtPrime.to_map_mem_maximal_iff Vm (polyGaussPrime R)] at h0
        exact hP_not h0
      exact 𝔮.isMaximal.ne_top (𝔮.asIdeal.eq_top_of_isUnit_mem hmem (hu.map _))
    · intro hP
      have h0 : algebraMap (Polynomial R) κVm P = 0 := by
        change IsLocalRing.residue Vm (algebraMap (Polynomial R) Vm P) = 0
        rw [IsLocalRing.residue_eq_zero_iff,
          IsLocalization.AtPrime.to_map_mem_maximal_iff Vm (polyGaussPrime R)]
        exact hP
      rw [h0, map_zero]
      exact 𝔮.asIdeal.zero_mem
  have hxP_s : (𝒳 ↘ Spec (.of R)) (hU₁_aff.fromSpec ⟨P_D, hP_D_prime⟩) =
      IsLocalRing.closedPoint R := by
    let _ : Algebra R D :=
      ((Scheme.ΓSpecIso (.of R)).inv ≫
        (𝒳 ↘ Spec (.of R)).appLE ⊤ (M.obj.nonvanishingLocus s₁) le_top).hom.toAlgebra
    have hfromSpec_over : (hU₁_aff.fromSpec ≫ (𝒳 ↘ Spec (.of R))) ⟨P_D, hP_D_prime⟩ =
        Spec.map (CommRingCat.ofHom (algebraMap R D)) ⟨P_D, hP_D_prime⟩ :=
      congrArg (fun f : Spec (.of D) ⟶ Spec (.of R) ↦ f ⟨P_D, hP_D_prime⟩)
        (fromSpec_over_base (M.obj.nonvanishingLocus s₁) hU₁_aff)
    change (hU₁_aff.fromSpec ≫ (𝒳 ↘ Spec (.of R))) ⟨P_D, hP_D_prime⟩ = _
    rw [hfromSpec_over]
    apply PrimeSpectrum.ext
    change P_D.comap (algebraMap R D) = IsLocalRing.maximalIdeal R
    have halg_R : ∀ r : R, algebraMap R D r = φ (Polynomial.C r) := fun r ↦
      (modelChart1PolyHom_C M s₀ s₁ hcov r).symm
    ext r
    rw [Ideal.mem_comap, halg_R r]
    change Polynomial.C r ∈ P_D.comap φ ↔ _
    rw [hP_D_poly, mem_polyGaussPrime_iff]
    refine ⟨fun h ↦ by simpa using h 0, fun hr i ↦ ?_⟩
    rcases i with _ | i
    · simpa using hr
    · simp
  have hcl_c : hU₁_aff.fromSpec ⟨P_D, hP_D_prime⟩ ∈ closure ({(ηOf c).1} : Set 𝒳) :=
    hP_cl c P_H hP_H_prime hcomp_le hxP_s
  rcases hbad with ⟨hη_eq, h𝔮_ne⟩ | ⟨hη_ne, h𝔮_eq⟩
  · have hp_not_eq : P_D ≠ p_η := fun heq ↦
      h𝔮_ne (h𝔮₀_uniq 𝔮 (hD_eq.symm.trans heq))
    have hcl_η : hU₁_aff.fromSpec ⟨P_D, hP_D_prime⟩ ∈ closure ({η} : Set 𝒳) :=
      hη_eq ▸ hcl_c
    have hsp_𝒳 : η ⤳ hU₁_aff.fromSpec ⟨P_D, hP_D_prime⟩ :=
      specializes_iff_mem_closure.mpr hcl_η
    have hsp_U₁ : (⟨η, hη_U₁⟩ : M.obj.nonvanishingLocus s₁) ⤳
        (⟨hU₁_aff.fromSpec ⟨P_D, hP_D_prime⟩,
          (hU₁_aff.isoSpec.inv ⟨P_D, hP_D_prime⟩).2⟩ : M.obj.nonvanishingLocus s₁) :=
      (M.obj.nonvanishingLocus s₁).ι.isOpenEmbedding.isInducing.specializes_iff.mp hsp_𝒳
    have hsp_spec : (hU₁_aff.primeIdealOf ⟨η, hη_U₁⟩) ⤳ ⟨P_D, hP_D_prime⟩ := by
      have h1 : hU₁_aff.isoSpec.inv (hU₁_aff.primeIdealOf ⟨η, hη_U₁⟩) = ⟨η, hη_U₁⟩ :=
        Subtype.ext (hU₁_aff.fromSpec_primeIdealOf ⟨η, hη_U₁⟩)
      have h2 : hU₁_aff.isoSpec.inv ⟨P_D, hP_D_prime⟩ =
          ⟨hU₁_aff.fromSpec ⟨P_D, hP_D_prime⟩, (hU₁_aff.isoSpec.inv ⟨P_D, hP_D_prime⟩).2⟩ := rfl
      refine (hU₁_aff.isoSpec.inv.homeomorph.isInducing.specializes_iff).mp ?_
      change hU₁_aff.isoSpec.inv (hU₁_aff.primeIdealOf ⟨η, hη_U₁⟩) ⤳
        hU₁_aff.isoSpec.inv ⟨P_D, hP_D_prime⟩
      rw [h1, h2]
      exact hsp_U₁
    have hp_le : p_η ≤ P_D := (PrimeSpectrum.le_iff_specializes _ _).mpr hsp_spec
    have hp_lt : p_η < P_D := lt_of_le_of_ne hp_le hp_not_eq.symm
    have hunder : p_η.under (Polynomial R) < P_D.under (Polynomial R) :=
      Ideal.IsIntegral.under_lt_under hp_lt
    have heq_under : p_η.under (Polynomial R) = P_D.under (Polynomial R) := by
      change p_η.comap φ = P_D.comap φ
      rw [hp_comap, hP_D_poly]
    exact hunder.ne heq_under
  · subst h𝔮_eq
    have hP_D_eq : P_D = p_η := hD_eq.trans h𝔮₀_comap
    have hfrom_eq : hU₁_aff.fromSpec ⟨P_D, hP_D_prime⟩ = η := by
      have hspec_eq : (⟨P_D, hP_D_prime⟩ : PrimeSpectrum D) =
          hU₁_aff.primeIdealOf ⟨η, hη_U₁⟩ :=
        PrimeSpectrum.ext hP_D_eq
      rw [hspec_eq]
      exact hU₁_aff.fromSpec_primeIdealOf ⟨η, hη_U₁⟩
    rw [hfrom_eq] at hcl_c
    have hsp : (ηOf c).1 ⤳ η := specializes_iff_mem_closure.mpr hcl_c
    have hle : η ≤ (ηOf c).1 := Scheme.le_iff_specializes.mp hsp
    have hle' : (ηOf c).1 ≤ η := hmax_η.2 (ηOf c).2.1 hle
    exact hη_ne (hsp.antisymm (Scheme.le_iff_specializes.mp hle')).eq

private lemma bm_side_sum_eq_kv_finrank {K : Type u} [NontriviallyNormedField K]
    [CompleteSpace K] [IsUltrametricDist K] {X 𝒳 : Scheme.{u}}
    [X.Over (Spec (.of K))] [IsIntegral X] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] [IsIntegral 𝒳]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j) (hdim : X.varietyDim K = 1)
    (M : InvertibleSheaf 𝒳) (s₀ s₁ : Γ(M.obj, ⊤))
    (hcov : M.obj.nonvanishingLocus s₀ ⊔ M.obj.nonvanishingLocus s₁ = ⊤)
    (hfin : IsFinite (pairToProjectiveLine (NormedField.valuationSubring K) M s₀ s₁ hcov))
    (hU₁_aff : IsAffineOpen (M.obj.nonvanishingLocus s₁))
    {η : 𝒳} (hη : η ∈ topSpecialFiberPoints K 𝒳)
    (hη_U₁ : η ∈ M.obj.nonvanishingLocus s₁)
    (hp_comap : (hU₁_aff.primeIdealOf ⟨η, hη_U₁⟩).asIdeal.comap
      (modelChart1PolyHom (R := NormedField.valuationSubring K) M s₀ s₁ hcov) =
      polyGaussPrime (NormedField.valuationSubring K))
    [Algebra (@Localization.Away (Polynomial (NormedField.valuationSubring K)) _ 1)
      Γ(𝒳, M.obj.nonvanishingLocus s₁)]
    (hCD_map : algebraMap (@Localization.Away (Polynomial (NormedField.valuationSubring K)) _ 1)
        Γ(𝒳, M.obj.nonvanishingLocus s₁) =
      (modelChart1PolyHom (R := NormedField.valuationSubring K) M s₀ s₁ hcov).comp
        (awayOnePolyEquiv (NormedField.valuationSubring K)).toRingHom)
    [Module.Finite (@Localization.Away (Polynomial (NormedField.valuationSubring K)) _ 1)
      Γ(𝒳, M.obj.nonvanishingLocus s₁)]
    [IsProper (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))] :
    let R := NormedField.valuationSubring K
    let C := Localization.Away (1 : Polynomial R)
    let A_H := HenselianPolyOrigin R
    let D : Type u := Γ(𝒳, M.obj.nonvanishingLocus s₁)
    let _ : Algebra C A_H :=
      (awayToHenselianPolyOrigin (K := K) (f := 1) (isUnit_one_coeff_zero R)).toAlgebra
    let _ : Module.Finite A_H (A_H ⊗[C] D) := Module.Finite.base_change C A_H D
    let _ : Finite (ConnectedComponents (PrimeSpectrum (A_H ⊗[C] D))) :=
      TauCeti.HenselianLocalRing.finite_connectedComponents_primeSpectrum_of_finite A_H (A_H ⊗[C] D)
    let _ : DiscreteTopology (ConnectedComponents (PrimeSpectrum (A_H ⊗[C] D))) :=
      TauCeti.HenselianLocalRing.discreteTopology_connectedComponents_primeSpectrum_of_finite
        A_H (A_H ⊗[C] D)
    let _ : Fintype (ConnectedComponents (PrimeSpectrum (A_H ⊗[C] D))) := Fintype.ofFinite _
    ∀ (ηOf : ConnectedComponents (PrimeSpectrum (A_H ⊗[C] D)) →
      {ξ : 𝒳 | (𝒳 ↘ Spec (.of R)) ξ = IsLocalRing.closedPoint R ∧
        Maximal (fun z : 𝒳 ↦ (𝒳 ↘ Spec (.of R)) z = IsLocalRing.closedPoint R) ξ}),
      (∀ c (P : Ideal (A_H ⊗[C] D)) (hP : P.IsPrime),
        PrimeSpectrum.connectedComponentsIdeal c ≤ P →
        (𝒳 ↘ Spec (.of R)) (hU₁_aff.fromSpec ⟨P.comap
          (RingHomClass.toRingHom (Algebra.TensorProduct.includeRight (R := C) (A := A_H)
            (B := D))), hP.comap _⟩) = IsLocalRing.closedPoint R →
        hU₁_aff.fromSpec ⟨P.comap
          (RingHomClass.toRingHom (Algebra.TensorProduct.includeRight (R := C) (A := A_H)
            (B := D))), hP.comap _⟩ ∈ closure ({(ηOf c).1} : Set 𝒳)) →
    let Bt := Localization.AtPrime (henselianPolyOriginIdealX R)
    let _ : ∀ P : Prop, Decidable P := Classical.propDecidable
    (∑ c : ConnectedComponents (PrimeSpectrum (A_H ⊗[C] D)) with (ηOf c).1 = η,
      (Module.finrank Bt (Bt ⊗[A_H]
        ((A_H ⊗[C] D) ⧸ PrimeSpectrum.connectedComponentsIdeal c)) : ℤ)) =
      ((𝒳 ↘ Spec (.of R)).fiberMultiplicity η : ℤ) *
        specialFiberComponentDeg K 𝒳 hη.choose M := by
  intro R C A_H D _ _ _ _ _ ηOf hP_cl Bt _
  let φ := modelChart1PolyHom (R := R) M s₀ s₁ hcov
  let p_η := (hU₁_aff.primeIdealOf ⟨η, hη_U₁⟩).asIdeal
  have _ : p_η.IsPrime := (hU₁_aff.primeIdealOf ⟨η, hη_U₁⟩).isPrime
  let _ : Algebra (Polynomial R) D := φ.toAlgebra
  have _ : Module.Finite (Polynomial R) D := modelChart1PolyHom_finite M s₀ s₁ hcov hfin
  have _ : Algebra.IsIntegral (Polynomial R) D := Algebra.IsIntegral.of_finite (Polynomial R) D
  obtain ⟨hD_dom, _, _, hφ_inj⟩ := modelChart1_domain_and_faithful h𝒳 hdim M s₀ s₁ hcov hfin
  have _ : IsDomain D := hD_dom
  have _ : FaithfulSMul C D := (faithfulSMul_iff_algebraMap_injective C D).mpr fun a b hab ↦ by
    apply (awayOnePolyEquiv R).injective
    apply hφ_inj
    have ha : φ (awayOnePolyEquiv R a) = algebraMap C D a := by
      rw [hCD_map]; rfl
    have hb : φ (awayOnePolyEquiv R b) = algebraMap C D b := by
      rw [hCD_map]; rfl
    rw [ha, hb, hab]
  obtain ⟨_, hcomp, _, _⟩ := by
    let _ : Algebra C (Localization.AtPrime (polyGaussPrime R)) :=
      (awayToPolyGauss (K := K) (f := 1) (by simp)).toAlgebra
    exact finiteDomainDecomposition_rank_eq (K := K) (1 : Polynomial R) (by simp) D
  have hC_D : ∀ P : Polynomial R, algebraMap C D (algebraMap (Polynomial R) C P) = φ P :=
    fun P ↦ by
      have ha : algebraMap C D (algebraMap (Polynomial R) C P) =
          φ (awayOnePolyEquiv R (algebraMap (Polynomial R) C P)) := by
        rw [hCD_map]; rfl
      rw [ha, awayOnePolyEquiv_algebraMap]
  let Vm := Localization.AtPrime (polyGaussPrime R)
  let κVm := IsLocalRing.ResidueField Vm
  let Bm := Localization.AtPrime (henselianPolyOriginIdealMax R)
  let κBm := IsLocalRing.ResidueField Bm
  let _ : Algebra C κVm :=
    ((IsLocalRing.residue Vm).comp (awayToPolyGauss (K := K) (f := 1) (by simp))).toAlgebra
  let _ : Algebra C K := (awayToField (K := K) (f := 1) (by simp)).toAlgebra
  have _ : Module.Finite κVm (κVm ⊗[C] D) := Module.Finite.base_change C κVm D
  have hArt : IsArtinianRing (κVm ⊗[C] D) := IsArtinianRing.of_finite κVm (κVm ⊗[C] D)
  have _ : Finite (MaximalSpectrum (κVm ⊗[C] D)) :=
    have _ : Finite {I : Ideal (κVm ⊗[C] D) // I.IsMaximal} :=
      (@IsArtinianRing.setOfPred_isMaximal_finite (κVm ⊗[C] D) _ hArt).to_subtype
    Finite.of_equiv _ (MaximalSpectrum.equivSubtype _).symm
  let _ : Fintype (MaximalSpectrum (κVm ⊗[C] D)) := Fintype.ofFinite _
  obtain ⟨n₂, hn₂_pos, hn₂⟩ : ∃ n₂ : ℕ, 1 ≤ n₂ ∧ nilradical (κVm ⊗[C] D) ^ n₂ = ⊥ := by
    obtain ⟨n, hn⟩ := IsArtinianRing.isNilpotent_nilradical (κVm ⊗[C] D)
    refine ⟨n + 1, Nat.succ_pos n, ?_⟩
    rw [pow_succ, hn, zero_mul, Ideal.zero_eq_bot]
  obtain ⟨⟨𝔮₀, h𝔮₀_comap, h𝔮₀_uniq⟩, h𝔮₀_deg⟩ :=
    kv_tensor_unique_max_and_finrank h𝒳 hdim M s₀ s₁ hcov hU₁_aff hη hη_U₁ hp_comap
      hC_D hn₂_pos hn₂
  rw [← h𝔮₀_deg 𝔮₀ h𝔮₀_comap]
  let Dc := compQuot A_H (C := C) (D := D)
  have hBt_eq_Bm : ∀ c, Module.finrank Bt (Bt ⊗[A_H] Dc c) =
      Module.finrank κBm (κBm ⊗[A_H] Dc c) := fun c ↦ by
    have _ : IsScalarTower A_H Bm κBm := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    let _ : Module.Finite A_H (Dc c) := Module.Finite.quotient A_H _
    have _ : Module.Free Bm (Bm ⊗[A_H] Dc c) := (hcomp c).2.1
    have _ : Module.Finite Bm (Bm ⊗[A_H] Dc c) := Module.Finite.base_change A_H Bm _
    have heBm : (κBm ⊗[Bm] (Bm ⊗[A_H] Dc c)) ≃ₗ[κBm] (κBm ⊗[A_H] Dc c) :=
      TensorProduct.AlgebraTensorModule.cancelBaseChange A_H Bm κBm κBm (Dc c)
    rw [(hcomp c).2.2, ← heBm.finrank_eq]
    exact (free_and_finrank_baseChange (B := Bm) (E := κBm) (M := Bm ⊗[A_H] Dc c)).2.symm
  have hLHS_nat :
      (∑ c with (ηOf c).1 = η, Module.finrank Bt (Bt ⊗[A_H] Dc c)) =
      ∑ c with (ηOf c).1 = η, Module.finrank κBm (κBm ⊗[A_H] Dc c) :=
    Finset.sum_congr rfl fun c _ ↦ hBt_eq_Bm c
  have hmax_η : Maximal (fun z : 𝒳 ↦ (𝒳 ↘ Spec (.of R)) z = IsLocalRing.closedPoint R) η :=
    maximal_specialFiber_of_trdeg_ge K 𝒳 1 (fun w hw ↦ by
      simpa [hdim] using trdeg_residueField_le_varietyDim_of_model K h𝒳 hw)
      hη.1 hη.2.ge
  let _ : Algebra κVm κBm := (κVmToκBm K).toAlgebra
  let _ : Algebra C κBm := ((algebraMap A_H κBm).comp (algebraMap C A_H)).toAlgebra
  have _ : IsScalarTower C A_H κBm := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower C κVm κBm := κBm_isScalarTower_C_κVm K rfl rfl rfl rfl
  have hrank_eq := generic_bm_idempotent_rank_bridge (C := C) (A_H := A_H) (κVm := κVm)
    (κBm := κBm) (D := D) n₂ hn₂ (fun c ↦ (ηOf c).1 = η) 𝔮₀ fun c 𝔮 hbad ↦
    bm_side_cross_zero h𝒳 hdim M s₀ s₁ hcov hfin hU₁_aff hη hη_U₁ hp_comap
      hC_D 𝔮₀ h𝔮₀_comap h𝔮₀_uniq hmax_η ηOf hP_cl c 𝔮 hbad
  have hfin_eq : (∑ c with (ηOf c).1 = η,
      Module.finrank Bt (Bt ⊗[A_H] Dc c)) =
    Module.finrank κVm ((κVm ⊗[C] D) ⧸ 𝔮₀.asIdeal ^ n₂) := hLHS_nat.trans hrank_eq
  rw [← Nat.cast_sum]
  refine congrArg (Nat.cast : ℕ → ℤ) ((Finset.sum_congr ?_ fun _ _ ↦ rfl).trans hfin_eq)
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

end TensorTowerAndSides

section MainIdentity

/-- On chart `U₁ = D(s₁)` for a finite basepoint-free pair `(s₀, s₁)` avoiding maximal
special-fiber intersections, the sum of Artinian local `K`-dimensions of `Q₁ = Γ(X, U₁_X)/(t₁)`
over maximal ideals `𝔪` whose reduction center lies in `V_η` equals `mult(η) * (M · V_η)` for
every top-dimensional special-fiber point `η`. -/
theorem horizontal_multiplicity_identity {K : Type u} [NontriviallyNormedField K]
    [CompleteSpace K] [IsUltrametricDist K] {X 𝒳 : Scheme.{u}}
    [X.Over (Spec (.of K))] [IsIntegral X] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] [IsIntegral 𝒳]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j) (hdim : X.varietyDim K = 1)
    (M : InvertibleSheaf 𝒳) (s₀ s₁ : Γ(M.obj, ⊤))
    (hcov : M.obj.nonvanishingLocus s₀ ⊔ M.obj.nonvanishingLocus s₁ = ⊤)
    (hfin : IsFinite (pairToProjectiveLine (NormedField.valuationSubring K) M s₀ s₁ hcov))
    (hs₀_avoid : ∀ ξ₁ ξ₂ : 𝒳,
      (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) ξ₁ =
        IsLocalRing.closedPoint (NormedField.valuationSubring K) →
      Maximal (fun z : 𝒳 ↦ (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) z =
        IsLocalRing.closedPoint (NormedField.valuationSubring K)) ξ₁ →
      (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) ξ₂ =
        IsLocalRing.closedPoint (NormedField.valuationSubring K) →
      Maximal (fun z : 𝒳 ↦ (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) z =
        IsLocalRing.closedPoint (NormedField.valuationSubring K)) ξ₂ →
      ξ₁ ≠ ξ₂ →
      closure ({ξ₁} : Set 𝒳) ∩ closure ({ξ₂} : Set 𝒳) ⊆
        (M.obj.nonvanishingLocus s₀ : Set 𝒳)) :
    let R := NormedField.valuationSubring K
    let M_X := (InvertibleSheaf.pullback j).obj M
    let s₀_X := j.pullbackSectionsLE M.obj ⊤ ⊤ le_top s₀
    let s₁_X := j.pullbackSectionsLE M.obj ⊤ ⊤ le_top s₁
    let U₁_X := M_X.obj.nonvanishingLocus s₁_X
    let t₁_X := InvertibleSheaf.sectionRatio M_X s₁_X s₀_X le_rfl
    let Q₁ := Γ(X, U₁_X) ⧸ Ideal.span {t₁_X}
    let _ : Algebra K Γ(X, U₁_X) :=
      ((Scheme.ΓSpecIso (.of K)).inv ≫
        (X ↘ Spec (.of K)).appLE ⊤ U₁_X le_top).hom.toAlgebra
    IsAffineOpen U₁_X ∧ Module.Finite K Q₁ ∧
      ∀ (hU₁X_aff : IsAffineOpen U₁_X) [Module.Finite K Q₁] (n₁ : ℕ),
        0 < n₁ → nilradical Q₁ ^ n₁ = ⊥ →
        ∀ (qOf : MaximalSpectrum Q₁ → X.BerkovichAnalytification K),
          (∀ 𝔪 : MaximalSpectrum Q₁,
            (qOf 𝔪).point = hU₁X_aff.fromSpec
              ⟨𝔪.asIdeal.comap (Ideal.Quotient.mk (Ideal.span {t₁_X})),
                (Ideal.comap_isMaximal_of_surjective _
                  Ideal.Quotient.mk_surjective).isPrime⟩) →
          let _ : IsArtinianRing Q₁ := IsArtinianRing.of_finite K Q₁
          let _ : Fintype (MaximalSpectrum Q₁) := Fintype.ofFinite _
          let _ : ∀ P : Prop, Decidable P := Classical.propDecidable
          let _ : IsProper (𝒳 ↘ Spec (.of R)) := h𝒳.isProper_model
          ∀ η : topSpecialFiberPoints K 𝒳,
            (∑ 𝔪 : MaximalSpectrum Q₁ with reductionCenter h𝒳 (qOf 𝔪) ∈ closure ({η.1} : Set 𝒳),
              (Module.finrank K (Q₁ ⧸ 𝔪.asIdeal ^ n₁) : ℤ)) =
            ((𝒳 ↘ Spec (.of R)).fiberMultiplicity η.1 : ℤ) *
              specialFiberComponentDeg K 𝒳 η.2.choose M := by
  classical
  intro R M_X s₀_X s₁_X U₁_X t₁_X Q₁ _
  let C := Localization.Away (1 : Polynomial R)
  let A_H := HenselianPolyOrigin R
  let U₁_𝒳 := M.obj.nonvanishingLocus s₁
  let D : Type u := Γ(𝒳, U₁_𝒳)
  let hU_eq : U₁_X = j ⁻¹ᵁ U₁_𝒳 := (j_appLE_sectionRatio j M s₀ s₁).1
  let _ : Algebra C D :=
    ((modelChart1PolyHom (R := R) M s₀ s₁ hcov).comp (awayOnePolyEquiv R).toRingHom).toAlgebra
  let _ : Algebra C K := (awayToField (K := K) (f := 1) (by simp)).toAlgebra
  let _ : Algebra C A_H := (awayToHenselianPolyOrigin (K := K) (f := 1) (by simp)).toAlgebra
  obtain ⟨hD_dom, _, _, hφ_inj⟩ := modelChart1_domain_and_faithful h𝒳 hdim M s₀ s₁ hcov hfin
  have _ : IsDomain D := hD_dom
  have _ : FaithfulSMul C D := (faithfulSMul_iff_algebraMap_injective C D).mpr fun a b hab ↦ by
    apply (awayOnePolyEquiv R).injective
    apply hφ_inj
    have ha : modelChart1PolyHom (R := R) M s₀ s₁ hcov (awayOnePolyEquiv R a) = algebraMap C D a :=
      rfl
    have hb : modelChart1PolyHom (R := R) M s₀ s₁ hcov (awayOnePolyEquiv R b) = algebraMap C D b :=
      rfl
    rw [ha, hb, hab]
  have _ : Module.Finite C D := modelChart1_module_finite_C_D M s₀ s₁ hcov hfin
  have _ : Module.Finite A_H (A_H ⊗[C] D) := Module.Finite.base_change C A_H D
  have _ : Finite (ConnectedComponents (PrimeSpectrum (A_H ⊗[C] D))) :=
    TauCeti.HenselianLocalRing.finite_connectedComponents_primeSpectrum_of_finite
      A_H (A_H ⊗[C] D)
  have _ : DiscreteTopology (ConnectedComponents (PrimeSpectrum (A_H ⊗[C] D))) :=
    TauCeti.HenselianLocalRing.discreteTopology_connectedComponents_primeSpectrum_of_finite
      A_H (A_H ⊗[C] D)
  let _ : Fintype (ConnectedComponents (PrimeSpectrum (A_H ⊗[C] D))) := Fintype.ofFinite _
  obtain ⟨hU₁_aff, hU₁X_aff0, eQ₁, cOf, ηOf, zOf, heQ₁, hcOf, hP_cl, hzOf, hred⟩ :=
    chart1_connectedComponent_reductionCenter h𝒳 hdim M s₀ s₁ hcov hfin hs₀_avoid
  have _ : Module.Finite K Q₁ :=
    Module.Finite.equiv (eQ₁.toLinearEquiv : (K ⊗[C] D) ≃ₗ[K] Q₁)
  refine ⟨hU₁X_aff0, ‹Module.Finite K Q₁›, fun hU₁X_aff {_} n₁ hn₁_pos hn₁ qOf hqOf η ↦ ?_⟩
  have _ : IsArtinianRing Q₁ := IsArtinianRing.of_finite K Q₁
  have _ : Fintype (MaximalSpectrum Q₁) := Fintype.ofFinite _
  let _ : DecidableEq (ConnectedComponents (PrimeSpectrum (A_H ⊗[C] D))) := Classical.decEq _
  let _ : DecidableEq (MaximalSpectrum Q₁) := Classical.decEq _
  have _ : IsProper (𝒳 ↘ Spec (.of R)) := h𝒳.isProper_model
  have hη_gauss := eq_gaussPoint_of_isFinite_pair h𝒳 M s₀ s₁ hcov hfin η.2
  obtain ⟨hη_U₁, hp_comap⟩ := mem_chart1_and_comap_of_eq_gaussPoint M s₀ s₁ hcov hU₁_aff hη_gauss
  have hmax_η : Maximal (fun z : 𝒳 ↦ (𝒳 ↘ Spec (.of R)) z = IsLocalRing.closedPoint R) η.1 :=
    maximal_specialFiber_of_trdeg_ge K 𝒳 1 (fun w hw ↦ by
      simpa [hdim] using trdeg_residueField_le_varietyDim_of_model K h𝒳 hw)
      η.2.1 η.2.2.ge
  have hfilter : ∀ 𝔪 : MaximalSpectrum Q₁,
      reductionCenter h𝒳 (qOf 𝔪) ∈ closure ({η.1} : Set 𝒳) ↔ (ηOf (cOf 𝔪)).1 = η.1 := by
    intro 𝔪
    have hq_pt : (qOf 𝔪).point = hU₁X_aff0.fromSpec
        ⟨𝔪.asIdeal.comap (Ideal.Quotient.mk (Ideal.span {t₁_X})),
          (Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective).isPrime⟩ := by
      have haff_eq : hU₁X_aff = hU₁X_aff0 := Subsingleton.elim _ _
      rw [← haff_eq]
      exact hqOf 𝔪
    obtain ⟨hred_z, _⟩ := hred 𝔪 (qOf 𝔪) hq_pt
    rw [hred_z]
    constructor
    · intro hcl
      have heq := (hzOf (cOf 𝔪)).2.2 ⟨η.1, η.2.1, hmax_η⟩ hcl
      exact (congrArg Subtype.val heq).symm
    · intro heq
      rw [← heq]
      exact (hzOf (cOf 𝔪)).2.1
  have hBt_side := k_side_sum_eq_bt_finrank D Q₁ eQ₁ n₁ hn₁_pos hn₁ cOf hcOf
  have hBm_side := bm_side_sum_eq_kv_finrank h𝒳 hdim M s₀ s₁ hcov hfin hU₁_aff
    η.2 hη_U₁ hp_comap rfl ηOf hP_cl
  let Bt := Localization.AtPrime (henselianPolyOriginIdealX R)
  let Dc := compQuot A_H (C := C) (D := D)
  have hsum_split :
      (∑ 𝔪 : MaximalSpectrum Q₁ with reductionCenter h𝒳 (qOf 𝔪) ∈ closure ({η.1} : Set 𝒳),
        (Module.finrank K (Q₁ ⧸ 𝔪.asIdeal ^ n₁) : ℤ)) =
      ∑ c with (ηOf c).1 = η.1, (Module.finrank Bt (Bt ⊗[A_H] Dc c) : ℤ) := by
    have hfilt_eq : Finset.univ.filter (fun 𝔪 ↦
          reductionCenter h𝒳 (qOf 𝔪) ∈ closure ({η.1} : Set 𝒳)) =
        Finset.univ.filter (fun 𝔪 ↦ (ηOf (cOf 𝔪)).1 = η.1) := by
      ext 𝔪; simp [hfilter 𝔪]
    rw [hfilt_eq]
    have hfiber := Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ.filter (fun 𝔪 : MaximalSpectrum Q₁ ↦ (ηOf (cOf 𝔪)).1 = η.1))
      (t := Finset.univ.filter (fun c : ConnectedComponents (PrimeSpectrum (A_H ⊗[C] D)) ↦
        (ηOf c).1 = η.1))
      (g := cOf)
      (f := fun 𝔪 ↦ (Module.finrank K (Q₁ ⧸ 𝔪.asIdeal ^ n₁) : ℤ))
      (fun 𝔪 h𝔪 ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h𝔪).2⟩)
    rw [← hfiber]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    have hsub : (Finset.univ.filter (fun 𝔪 ↦ (ηOf (cOf 𝔪)).1 = η.1)).filter
          (fun 𝔪 ↦ cOf 𝔪 = c) =
        Finset.univ.filter (fun 𝔪 ↦ cOf 𝔪 = c) := by
      ext 𝔪
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      intro hmc
      rw [hmc]
      exact (Finset.mem_filter.mp hc).2
    rw [hsub, ← Nat.cast_sum, hBt_side c]
  convert hsum_split.trans hBm_side

end MainIdentity

end AlgebraicGeometry.CurveHorizontalMultFinal
