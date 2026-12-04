module

public import PaperLib.FieldTheory.Transcendence.Ruled
public import PaperLib.RingTheory.Valuation.MinimalPairResidue
import PaperLib.RingTheory.Valuation.FundamentalInequality
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Ohm's Ruled Residue Theorem

This module proves Ohm's Ruled Residue Theorem for residue-transcendental valuations on ruled
dimension-one function fields `K / k`, together with its `ValuationSubring` formulation,
contrapositive non-ruledness criteria, and a concrete witness on `RatFunc ℚ`.

## Main results

- `Algebra.IsRuled.of_ringEquiv`: transport of ruledness along a commuting square of field
  equivalences.
- `AddValuation.isRuled_residueIntermediateField_adjoin_simple`: for a transcendental element
  `X ∈ K` whose simple extension `k(X)` is residue-transcendental under `v`, the residue subfield
  extension `k(X)v / kv` inside `v.ResidueField` is ruled.
- `AddValuation.isRuled_residueField_adjoin_simple`: specialization to `k(X) = K`, yielding
  `Algebra.IsRuled κ(v|_k) κ(v)`.
- `AddValuation.isRuled_residueField_of_isRuled`: Ohm's Ruled Residue Theorem for additive
  valuations — if `K / k` is ruled and `v` is residue-transcendental over `k`, then `κ(v) / κ(v|_k)`
  is ruled.
- `AddValuation.isRuled_residueField_of_isPurelyTranscendental`: purely transcendental
  specialization of Ohm's Ruled Residue Theorem.
- `ValuationSubring.isRuled_residueField_of_isRuled`: valuation-subring version of Ohm's Ruled
  Residue Theorem.
- `AddValuation.not_isRuled_of_not_isRuled_residueField`,
  `ValuationSubring.not_isRuled_of_not_isRuled_residueField`: contrapositive non-ruledness criteria.
- `AddValuation.ruledResidue_ratFunc_witness`: concrete non-trivial witness on `RatFunc ℚ` for the
  shifted `3`-adic Gauß valuation `ratThreeVal.shiftedGauss 0 (1 / 2)`.
-/

public section

open IsLocalRing PaperLib
open scoped IntermediateField

/-! ### 1. Transport of Finite-Dimensionality and Ruledness Along Ring Equivalences -/

section RingEquivTransport

private lemma finiteDimensional_of_ringEquiv {K₁ L₁ K₂ L₂ : Type*}
    [Field K₁] [Field L₁] [Algebra K₁ L₁] [Field K₂] [Field L₂] [Algebra K₂ L₂]
    (e₀ : K₁ ≃+* K₂) (e₁ : L₁ ≃+* L₂)
    (hcomm : (algebraMap K₂ L₂).comp e₀.toRingHom = e₁.toRingHom.comp (algebraMap K₁ L₁))
    [FiniteDimensional K₁ L₁] :
    FiniteDimensional K₂ L₂ := by
  classical
  have hfin : Module.Finite K₁ L₁ := inferInstance
  change Module.Finite K₂ L₂
  rw [Module.finite_def] at hfin ⊢
  obtain ⟨s, hs⟩ := hfin
  refine ⟨s.image e₁, _root_.eq_top_iff.mpr fun y _ ↦ ?_⟩
  have hx : e₁.symm y ∈ Submodule.span K₁ (s : Set L₁) := hs ▸ Submodule.mem_top
  rw [Submodule.mem_span_finset] at hx ⊢
  obtain ⟨f, hsupp, hf⟩ := hx
  refine ⟨fun z ↦ e₀ (f (e₁.symm z)), ?_, ?_⟩
  · intro z hz
    simp only [Function.mem_support, ne_eq, map_eq_zero] at hz
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨e₁.symm z, hsupp hz, e₁.apply_symm_apply z⟩)
  have hsum :
      ∑ z ∈ s.image e₁, e₀ (f (e₁.symm z)) • z =
        ∑ x ∈ s, e₀ (f x) • e₁ x := by
    rw [Finset.sum_image (fun a _ b _ h ↦ e₁.injective h)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp
  rw [hsum]
  have hmap := congrArg e₁ hf
  rw [e₁.apply_symm_apply, map_sum] at hmap
  rw [← hmap]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Algebra.smul_def, Algebra.smul_def, map_mul]
  have hc := congrFun (congrArg DFunLike.coe hcomm) (f x)
  exact congrArg (· * e₁ x) hc

private def ringEquivOfValuationSubringEq {K : Type*} [Field K]
    {B₁ B₂ : ValuationSubring K} (h : B₁ = B₂) : B₁ ≃+* B₂ :=
  RingEquiv.subringCongr (congrArg ValuationSubring.toSubring h)

/-- Ruledness is invariant under a commuting square of field isomorphisms. -/
theorem Algebra.IsRuled.of_ringEquiv {K₁ L₁ K₂ L₂ : Type*}
    [Field K₁] [Field L₁] [Algebra K₁ L₁] [Field K₂] [Field L₂] [Algebra K₂ L₂]
    (e₀ : K₁ ≃+* K₂) (e₁ : L₁ ≃+* L₂)
    (hcomm : (algebraMap K₂ L₂).comp e₀.toRingHom = e₁.toRingHom.comp (algebraMap K₁ L₁))
    [Algebra.IsRuled K₁ L₁] :
    Algebra.IsRuled K₂ L₂ := by
  obtain ⟨E₁, hfinE₁, hptE₁⟩ := (Algebra.isRuled_iff (K := K₁) (L := L₁)).mp ‹_›
  have hmem_K₂ : ∀ c : K₂, algebraMap K₂ L₂ c ∈ E₁.toSubfield.map e₁.toRingHom := by
    intro c
    refine ⟨algebraMap K₁ L₁ (e₀.symm c), E₁.algebraMap_mem _, ?_⟩
    have hc := congrFun (congrArg DFunLike.coe hcomm) (e₀.symm c)
    simpa using hc.symm
  let E₂ : IntermediateField K₂ L₂ :=
    (E₁.toSubfield.map e₁.toRingHom).toIntermediateField hmem_K₂
  let eE : E₁ ≃+* E₂ :=
    { toFun := fun x ↦ ⟨e₁ x.1, ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y ↦ ⟨e₁.symm y.1, by
        rcases y.2 with ⟨x, hx, hxy⟩
        have hxy' : e₁ x = y.1 := hxy
        have : e₁.symm y.1 = x := by rw [← hxy', e₁.symm_apply_apply]
        exact this ▸ hx⟩
      left_inv := fun x ↦ Subtype.ext (e₁.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e₁.apply_symm_apply y.1)
      map_mul' := fun x y ↦ Subtype.ext (map_mul e₁ x.1 y.1)
      map_add' := fun x y ↦ Subtype.ext (map_add e₁ x.1 y.1) }
  have hcommE : (algebraMap K₂ E₂).comp e₀.toRingHom = eE.toRingHom.comp (algebraMap K₁ E₁) := by
    ext c
    have hc := congrFun (congrArg DFunLike.coe hcomm) c
    simpa [eE] using hc
  have hfinE₂ : FiniteDimensional K₂ E₂ := finiteDimensional_of_ringEquiv e₀ eE hcommE
  obtain ⟨s, hs_ind, hs_top⟩ := (Algebra.isPurelyTranscendental_iff (K := E₁) (L := L₁)).mp hptE₁
  let X : s → L₂ := fun x ↦ e₁ x.1
  have hX_ind : AlgebraicIndependent E₂ X := by
    rw [algebraicIndependent_iff]
    intro P hP
    let Q : MvPolynomial s E₁ := MvPolynomial.map eE.symm.toRingHom P
    have heval : e₁ (MvPolynomial.aeval ((↑) : s → L₁) Q) = MvPolynomial.aeval X P := by
      change e₁.toRingHom (MvPolynomial.aeval ((↑) : s → L₁) Q) = MvPolynomial.aeval X P
      rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.hom_eval₂,
        MvPolynomial.eval₂_map]
      congr 1
      ext c
      change e₁ ((eE.symm c : E₁) : L₁) = (c : L₂)
      simp [eE]
    have hQ0 : MvPolynomial.aeval ((↑) : s → L₁) Q = 0 :=
      e₁.injective (by rw [heval, hP, map_zero])
    have hQ : Q = 0 := (algebraicIndependent_iff.mp hs_ind) Q hQ0
    have hmap_inj : Function.Injective (MvPolynomial.map eE.symm.toRingHom :
        MvPolynomial s E₂ → MvPolynomial s E₁) :=
      MvPolynomial.map_injective _ eE.symm.injective
    exact hmap_inj (by simpa [Q] using hQ)
  have hX_top : IntermediateField.adjoin E₂ (Set.range X) = ⊤ := by
    rw [_root_.eq_top_iff]
    intro y _
    let S : Subfield L₁ :=
      (IntermediateField.adjoin E₂ (Set.range X)).toSubfield.comap e₁.toRingHom
    have hsub : (IntermediateField.adjoin E₁ s : Set L₁) ⊆ S := by
      refine IntermediateField.adjoin_le_subfield E₁ s (K := S) ?_ ?_
      · rintro _ ⟨c, rfl⟩
        change e₁ (c : L₁) ∈ IntermediateField.adjoin E₂ (Set.range X)
        exact IntermediateField.algebraMap_mem _ (eE c)
      · intro x hx
        change e₁ x ∈ IntermediateField.adjoin E₂ (Set.range X)
        exact IntermediateField.subset_adjoin E₂ (Set.range X) ⟨⟨x, hx⟩, rfl⟩
    have hy1 : e₁.symm y ∈ S := hsub (by rw [hs_top]; trivial)
    change e₁ (e₁.symm y) ∈ IntermediateField.adjoin E₂ (Set.range X) at hy1
    rwa [e₁.apply_symm_apply] at hy1
  have hptE₂ : Algebra.IsPurelyTranscendental E₂ L₂ :=
    Algebra.IsPurelyTranscendental.of_algebraicIndependent hX_ind hX_top
  exact (Algebra.isRuled_iff (K := K₂) (L := L₂)).mpr ⟨E₂, hfinE₂, hptE₂⟩

end RingEquivTransport

/-! ### 2. Ohm's Ruled Residue Theorem for Additive Valuations -/

namespace AddValuation

section SimpleExtension

private lemma finiteDimensional_residueIntermediateField_aux {k Ω Γ : Type*}
    [Field k] [Field Ω] [Algebra k Ω]
    [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    (w : AddValuation Ω (WithTop Γ)) (Kα : IntermediateField k Ω) [FiniteDimensional k Kα] :
    FiniteDimensional ↥(w.residueSubfield (algebraMap k Ω))
      ↥(w.residueIntermediateField Kα) := by
  let Bα : ValuationSubring Kα := w.valuationSubring.comap Kα.val.toRingHom
  have hBα_comap : Bα.comap (algebraMap k Kα) = w.valuationSubring.comap (algebraMap k Ω) := by
    ext c
    change (algebraMap k Kα c : Ω) ∈ w.valuationSubring ↔ algebraMap k Ω c ∈ w.valuationSubring
    rfl
  have hfin_res :
      FiniteDimensional (IsLocalRing.ResidueField (Bα.comap (algebraMap k Kα)))
        (IsLocalRing.ResidueField Bα) :=
    ValuationSubring.finiteDimensional_residueField (K := k) (L := Kα)
      (A := Bα.comap (algebraMap k Kα)) (B := Bα)
  let e_base : IsLocalRing.ResidueField (Bα.comap (algebraMap k Kα)) ≃+*
      ↥(w.residueSubfield (algebraMap k Ω)) :=
    (IsLocalRing.ResidueField.mapEquiv (ringEquivOfValuationSubringEq hBα_comap)).trans
      (w.valuationSubring.residueFieldEquivResidueSubfield (algebraMap k Ω))
  let e_top : IsLocalRing.ResidueField Bα ≃+* ↥(w.residueIntermediateField Kα) :=
    w.valuationSubring.residueFieldEquivResidueSubfield Kα.val.toRingHom
  have hcomm_res :
      (algebraMap ↥(w.residueSubfield (algebraMap k Ω))
          ↥(w.residueIntermediateField Kα)).comp e_base.toRingHom =
        e_top.toRingHom.comp
          (algebraMap (IsLocalRing.ResidueField (Bα.comap (algebraMap k Kα)))
            (IsLocalRing.ResidueField Bα)) := by
    ext r
    obtain ⟨c, rfl⟩ := IsLocalRing.residue_surjective r
    change w.valuationSubring.residueEmbed (algebraMap k Ω)
        (IsLocalRing.ResidueField.mapEquiv (ringEquivOfValuationSubringEq hBα_comap)
          (IsLocalRing.residue _ c)) =
      w.valuationSubring.residueEmbed Kα.val.toRingHom
        (algebraMap (IsLocalRing.ResidueField (Bα.comap (algebraMap k Kα)))
          (IsLocalRing.ResidueField Bα) (IsLocalRing.residue _ c))
    have h1 :
        IsLocalRing.ResidueField.mapEquiv (ringEquivOfValuationSubringEq hBα_comap)
            (IsLocalRing.residue _ c) =
          IsLocalRing.residue (w.valuationSubring.comap (algebraMap k Ω))
            (ringEquivOfValuationSubringEq hBα_comap c) := rfl
    rw [h1, ValuationSubring.residueEmbed_residue]
    change IsLocalRing.residue w.valuationSubring ⟨algebraMap k Ω c.1, _⟩ =
      w.valuationSubring.residueEmbed Kα.val.toRingHom
        (IsLocalRing.residue Bα ⟨algebraMap k Kα c.1, _⟩)
    rw [ValuationSubring.residueEmbed_residue]
    rfl
  exact finiteDimensional_of_ringEquiv e_base e_top hcomm_res

private lemma isRuled_residueIntermediateField_of_adjoin_eq {k Ω Γ : Type*}
    [Field k] [Field Ω] [Algebra k Ω]
    [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    (w : AddValuation Ω (WithTop Γ)) (Kα L : IntermediateField k Ω)
    [FiniteDimensional ↥(w.residueSubfield (algebraMap k Ω)) ↥(w.residueIntermediateField Kα)]
    {Z' : w.ResidueField} (hZ'_trans : Transcendental ↥(w.residueIntermediateField Kα) Z')
    (hZ'_eq : w.residueIntermediateField L =
      ((w.residueIntermediateField Kα)⟮Z'⟯).restrictScalars
        ↥(w.residueSubfield (algebraMap k Ω))) :
    Algebra.IsRuled ↥(w.residueSubfield (algebraMap k Ω))
      ↥(w.residueIntermediateField L) := by
  let Eres := w.residueIntermediateField Kα
  let Mres := Eres⟮Z'⟯
  have hpt_Z' : Algebra.IsPurelyTranscendental ↥Eres ↥Mres :=
    PaperLib.AlgEquiv.isPurelyTranscendental (RatFunc.algEquivOfTranscendental Z' hZ'_trans)
  have hruled_Z' : Algebra.IsRuled ↥Eres ↥Mres :=
    Algebra.IsPurelyTranscendental.isRuled
  let _ : Algebra ↥(w.residueSubfield (algebraMap k Ω)) ↥Mres :=
    ((algebraMap ↥Eres ↥Mres).comp
      (algebraMap ↥(w.residueSubfield (algebraMap k Ω)) ↥Eres)).toAlgebra
  have htower_M :
      IsScalarTower ↥(w.residueSubfield (algebraMap k Ω)) ↥Eres ↥Mres :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hruled_M :
      Algebra.IsRuled ↥(w.residueSubfield (algebraMap k Ω)) ↥Mres :=
    Algebra.IsRuled.of_finiteDimensional_tower
      ↥(w.residueSubfield (algebraMap k Ω)) ↥Eres ↥Mres
  let eRestrict : ↥Mres ≃+*
      ↥(Mres.restrictScalars ↥(w.residueSubfield (algebraMap k Ω))) :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩
      invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  have hcomm_res :
      (algebraMap ↥(w.residueSubfield (algebraMap k Ω))
          ↥(Mres.restrictScalars ↥(w.residueSubfield (algebraMap k Ω)))).comp
          (RingEquiv.refl _).toRingHom =
        eRestrict.toRingHom.comp
          (algebraMap ↥(w.residueSubfield (algebraMap k Ω)) ↥Mres) := by
    ext c
    rfl
  have hruled_res :
      Algebra.IsRuled ↥(w.residueSubfield (algebraMap k Ω))
        ↥(Mres.restrictScalars ↥(w.residueSubfield (algebraMap k Ω))) :=
    Algebra.IsRuled.of_ringEquiv (RingEquiv.refl _) eRestrict hcomm_res
  exact PaperLib.AlgEquiv.isRuled (IntermediateField.equivOfEq hZ'_eq.symm)

/-- For an additive valuation `v` on `K` and a transcendental element `X ∈ K` over `k` such that
`v|_{k(X)}` is residue-transcendental over `k`, the residue field extension `k(X)v / kv` inside
`v.ResidueField` is ruled. -/
theorem isRuled_residueIntermediateField_adjoin_simple {k K Γ : Type*}
    [Field k] [Field K] [Algebra k K]
    [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    (v : AddValuation K (WithTop Γ)) {X : K} (hX : Transcendental k X)
    (hres : (v.comap (k⟮X⟯ : IntermediateField k K).val.toRingHom).IsResidueTranscendental k) :
    Algebra.IsRuled ↥(v.residueSubfield (algebraMap k K))
      ↥(v.residueIntermediateField (k⟮X⟯ : IntermediateField k K)) := by
  let Ω := AlgebraicClosure K
  obtain ⟨w, α, γ, hw, hmin⟩ := exists_divisibleHull_extension_and_isMinimalPair k v hX hres
  let X' : Ω := algebraMap K Ω X
  have hX' : Transcendental k X' :=
    (transcendental_algebraMap_iff (algebraMap K Ω).injective).mpr hX
  let ι : K →ₐ[k] Ω := IsScalarTower.toAlgHom k K Ω
  have himg : (k⟮X⟯ : IntermediateField k K).map ι = k⟮X'⟯ := by
    simpa [X', ι] using IntermediateField.adjoin_map k {X} ι
  let eX : ↥(k⟮X⟯ : IntermediateField k K) ≃ₐ[k] ↥(k⟮X'⟯ : IntermediateField k Ω) :=
    ((k⟮X⟯ : IntermediateField k K).equivMap ι).trans (IntermediateField.equivOfEq himg)
  have hcomap_eX :
      (w.comap (k⟮X'⟯ : IntermediateField k Ω).val.toRingHom).comap eX.toRingHom =
        (v.comap (k⟮X⟯ : IntermediateField k K).val.toRingHom).toDivisibleHull := by
    ext x
    change w (algebraMap K Ω (x : K)) = _
    rw [← comap_apply, hw, toDivisibleHull_comap]
    rfl
  have hres_hull :
      ((v.comap (k⟮X⟯ : IntermediateField k K).val.toRingHom).toDivisibleHull
        ).IsResidueTranscendental k := by
    rwa [isResidueTranscendental_def, valuationSubring_toDivisibleHull,
      ← isResidueTranscendental_def]
  have hres' :
      (w.comap (k⟮X'⟯ : IntermediateField k Ω).val.toRingHom).IsResidueTranscendental k :=
    (isResidueTranscendental_iff_of_algEquiv eX hcomap_eX).mp hres_hull
  obtain ⟨Z', hZ'_trans, hZ'_eq⟩ :=
    hmin.exists_transcendental_residueIntermediateField_adjoin_eq hX' hres'
  let Kα : IntermediateField k Ω := k⟮(α : Ω)⟯
  have hfin_Kα : FiniteDimensional k Kα :=
    IntermediateField.adjoin.finiteDimensional (mem_algebraicClosure_iff'.mp α.2)
  have hfin_resKα :
      FiniteDimensional ↥(w.residueSubfield (algebraMap k Ω))
        ↥(w.residueIntermediateField Kα) :=
    finiteDimensional_residueIntermediateField_aux w Kα
  have hruled_w :
      Algebra.IsRuled ↥(w.residueSubfield (algebraMap k Ω))
        ↥(w.residueIntermediateField (k⟮X'⟯ : IntermediateField k Ω)) :=
    isRuled_residueIntermediateField_of_adjoin_eq w Kα k⟮X'⟯ hZ'_trans hZ'_eq
  have hw_sub : w.valuationSubring.comap (algebraMap K Ω) = v.valuationSubring := by
    rw [← valuationSubring_comap, hw, valuationSubring_toDivisibleHull]
  have hsub_k :
      w.valuationSubring.comap (algebraMap k Ω) = v.valuationSubring.comap (algebraMap k K) := by
    rw [← hw_sub]
    ext c
    simp [IsScalarTower.algebraMap_apply k K Ω]
  have hsub_X :
      (w.valuationSubring.comap (k⟮X'⟯ : IntermediateField k Ω).val.toRingHom).comap
        eX.toRingHom = v.valuationSubring.comap (k⟮X⟯ : IntermediateField k K).val.toRingHom := by
    rw [← valuationSubring_comap, ← valuationSubring_comap, hcomap_eX,
      valuationSubring_toDivisibleHull, valuationSubring_comap]
  let e0 : ↥(w.residueSubfield (algebraMap k Ω)) ≃+* ↥(v.residueSubfield (algebraMap k K)) :=
    ((w.valuationSubring.residueFieldEquivResidueSubfield (algebraMap k Ω)).symm.trans
      (IsLocalRing.ResidueField.mapEquiv (ringEquivOfValuationSubringEq hsub_k))).trans
      (v.valuationSubring.residueFieldEquivResidueSubfield (algebraMap k K))
  let eX_val :
      ↥(w.valuationSubring.comap (k⟮X'⟯ : IntermediateField k Ω).val.toRingHom) ≃+*
        ↥(v.valuationSubring.comap (k⟮X⟯ : IntermediateField k K).val.toRingHom) :=
    { toFun := fun y ↦ ⟨eX.symm y.1, by
        have hy : eX (eX.symm y.1) ∈
            w.valuationSubring.comap (k⟮X'⟯ : IntermediateField k Ω).val.toRingHom := by
          simpa using y.2
        exact hsub_X ▸ (ValuationSubring.mem_comap.mpr hy)⟩
      invFun := fun x ↦ ⟨eX x.1, by
        have hx : x.1 ∈ (w.valuationSubring.comap
            (k⟮X'⟯ : IntermediateField k Ω).val.toRingHom).comap eX.toRingHom := hsub_X.symm ▸ x.2
        exact ValuationSubring.mem_comap.mp hx⟩
      left_inv := fun y ↦ Subtype.ext (eX.apply_symm_apply y.1)
      right_inv := fun x ↦ Subtype.ext (eX.symm_apply_apply x.1)
      map_mul' := fun x y ↦ Subtype.ext (_root_.map_mul eX.symm x.1 y.1)
      map_add' := fun x y ↦ Subtype.ext (_root_.map_add eX.symm x.1 y.1) }
  let e1 :
      ↥(w.residueIntermediateField (k⟮X'⟯ : IntermediateField k Ω)) ≃+*
        ↥(v.residueIntermediateField (k⟮X⟯ : IntermediateField k K)) :=
    ((w.valuationSubring.residueFieldEquivResidueSubfield
        (k⟮X'⟯ : IntermediateField k Ω).val.toRingHom).symm.trans
      (IsLocalRing.ResidueField.mapEquiv eX_val)).trans
      (v.valuationSubring.residueFieldEquivResidueSubfield
        (k⟮X⟯ : IntermediateField k K).val.toRingHom)
  have hcomm :
      (algebraMap ↥(v.residueSubfield (algebraMap k K))
          ↥(v.residueIntermediateField (k⟮X⟯ : IntermediateField k K))).comp e0.toRingHom =
        e1.toRingHom.comp
          (algebraMap ↥(w.residueSubfield (algebraMap k Ω))
            ↥(w.residueIntermediateField (k⟮X'⟯ : IntermediateField k Ω))) := by
    ext r
    obtain ⟨r₀, hr₀⟩ :=
      (w.valuationSubring.residueFieldEquivResidueSubfield (algebraMap k Ω)).surjective r
    subst hr₀
    obtain ⟨c, rfl⟩ := IsLocalRing.residue_surjective r₀
    have hcK : algebraMap k K c.1 ∈ v.valuationSubring := by
      have hc' : c.1 ∈ v.valuationSubring.comap (algebraMap k K) := hsub_k ▸ c.2
      exact ValuationSubring.mem_comap.mp hc'
    have hLHS :
        ((algebraMap ↥(v.residueSubfield (algebraMap k K))
            ↥(v.residueIntermediateField (k⟮X⟯ : IntermediateField k K)))
            (e0 (w.valuationSubring.residueFieldEquivResidueSubfield (algebraMap k Ω)
              (IsLocalRing.residue _ c))) : v.ResidueField) =
          IsLocalRing.residue v.valuationSubring ⟨algebraMap k K c.1, hcK⟩ := by
      change (v.valuationSubring.residueFieldEquivResidueSubfield (algebraMap k K)
          (IsLocalRing.ResidueField.mapEquiv (ringEquivOfValuationSubringEq hsub_k)
            ((w.valuationSubring.residueFieldEquivResidueSubfield (algebraMap k Ω)).symm
              (w.valuationSubring.residueFieldEquivResidueSubfield (algebraMap k Ω)
                (IsLocalRing.residue _ c)))) : v.ResidueField) = _
      rw [RingEquiv.symm_apply_apply, ValuationSubring.coe_residueFieldEquivResidueSubfield_apply]
      change v.valuationSubring.residueEmbed (algebraMap k K)
          (IsLocalRing.residue (v.valuationSubring.comap (algebraMap k K))
            ⟨c.1, hsub_k ▸ c.2⟩) = _
      rw [ValuationSubring.residueEmbed_residue]
    have hmem_X' :
        (algebraMap k ↥(k⟮X'⟯ : IntermediateField k Ω) c.1) ∈
          w.valuationSubring.comap (k⟮X'⟯ : IntermediateField k Ω).val.toRingHom := by
      change algebraMap k Ω c.1 ∈ w.valuationSubring
      exact c.2
    have hres_eq :
        algebraMap ↥(w.residueSubfield (algebraMap k Ω))
            ↥(w.residueIntermediateField (k⟮X'⟯ : IntermediateField k Ω))
            (w.valuationSubring.residueFieldEquivResidueSubfield (algebraMap k Ω)
              (IsLocalRing.residue _ c)) =
          w.valuationSubring.residueFieldEquivResidueSubfield
            (k⟮X'⟯ : IntermediateField k Ω).val.toRingHom
            (IsLocalRing.residue _ ⟨algebraMap k _ c.1, hmem_X'⟩) := by
      apply Subtype.ext
      rw [ValuationSubring.coe_residueFieldEquivResidueSubfield_apply,
        ValuationSubring.residueEmbed_residue]
      change (w.valuationSubring.residueFieldEquivResidueSubfield (algebraMap k Ω)
        (IsLocalRing.residue _ c) : w.ResidueField) = _
      rw [ValuationSubring.coe_residueFieldEquivResidueSubfield_apply,
        ValuationSubring.residueEmbed_residue]
      rfl
    have hRHS :
        (e1 (algebraMap ↥(w.residueSubfield (algebraMap k Ω))
            ↥(w.residueIntermediateField (k⟮X'⟯ : IntermediateField k Ω))
            (w.valuationSubring.residueFieldEquivResidueSubfield (algebraMap k Ω)
              (IsLocalRing.residue _ c))) : v.ResidueField) =
          IsLocalRing.residue v.valuationSubring ⟨algebraMap k K c.1, hcK⟩ := by
      rw [hres_eq]
      change (v.valuationSubring.residueFieldEquivResidueSubfield
          (k⟮X⟯ : IntermediateField k K).val.toRingHom
          (IsLocalRing.ResidueField.mapEquiv eX_val
            ((w.valuationSubring.residueFieldEquivResidueSubfield
                (k⟮X'⟯ : IntermediateField k Ω).val.toRingHom).symm
              (w.valuationSubring.residueFieldEquivResidueSubfield
                (k⟮X'⟯ : IntermediateField k Ω).val.toRingHom
                (IsLocalRing.residue _ ⟨algebraMap k _ c.1, hmem_X'⟩)))) : v.ResidueField) = _
      rw [RingEquiv.symm_apply_apply, ValuationSubring.coe_residueFieldEquivResidueSubfield_apply]
      change v.valuationSubring.residueEmbed (k⟮X⟯ : IntermediateField k K).val.toRingHom
          (IsLocalRing.residue _ (eX_val ⟨algebraMap k _ c.1, hmem_X'⟩)) = _
      rw [ValuationSubring.residueEmbed_residue]
      congr 1
      apply Subtype.ext
      change ((eX.symm (algebraMap k _ c.1) : ↥(k⟮X⟯ : IntermediateField k K)) : K) =
        algebraMap k K c.1
      rw [AlgEquiv.commutes]
      rfl
    exact hLHS.trans hRHS.symm
  exact Algebra.IsRuled.of_ringEquiv e0 e1 hcomm

/-- Specialization of `isRuled_residueIntermediateField_adjoin_simple` when `k(X) = K`: the
residue field extension `κ(v) / κ(v|_k)` is ruled. -/
theorem isRuled_residueField_adjoin_simple {k K Γ : Type*}
    [Field k] [Field K] [Algebra k K]
    [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    (v : AddValuation K (WithTop Γ)) {X : K} (hX : Transcendental k X)
    (htop : (k⟮X⟯ : IntermediateField k K) = ⊤) (hres : v.IsResidueTranscendental k) :
    Algebra.IsRuled (IsLocalRing.ResidueField (v.valuationSubring.comap (algebraMap k K)))
      v.ResidueField := by
  let eTop : ↥(k⟮X⟯ : IntermediateField k K) ≃ₐ[k] K :=
    (IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv
  have hcomap : v.comap eTop.toRingHom = v.comap (k⟮X⟯ : IntermediateField k K).val.toRingHom := by
    ext x; rfl
  have hres_X : (v.comap (k⟮X⟯ : IntermediateField k K).val.toRingHom).IsResidueTranscendental k :=
    (isResidueTranscendental_iff_of_algEquiv eTop hcomap).mpr hres
  have hruled_sub :
      Algebra.IsRuled ↥(v.residueSubfield (algebraMap k K))
        ↥(v.residueIntermediateField (k⟮X⟯ : IntermediateField k K)) :=
    v.isRuled_residueIntermediateField_adjoin_simple hX hres_X
  have hres_top :
      v.residueIntermediateField (k⟮X⟯ : IntermediateField k K) = ⊤ := by
    rw [htop, residueIntermediateField_eq]
    exact v.valuationSubring.residueIntermediateField_top
  let e0 : ↥(v.residueSubfield (algebraMap k K)) ≃+*
      IsLocalRing.ResidueField (v.valuationSubring.comap (algebraMap k K)) :=
    (v.valuationSubring.residueFieldEquivResidueSubfield (algebraMap k K)).symm
  let e1 : ↥(v.residueIntermediateField (k⟮X⟯ : IntermediateField k K)) ≃+* v.ResidueField :=
    ((IntermediateField.equivOfEq hres_top).trans IntermediateField.topEquiv).toRingEquiv
  have hcomm :
      (algebraMap (IsLocalRing.ResidueField (v.valuationSubring.comap (algebraMap k K)))
          v.ResidueField).comp e0.toRingHom =
        e1.toRingHom.comp
          (algebraMap ↥(v.residueSubfield (algebraMap k K))
            ↥(v.residueIntermediateField (k⟮X⟯ : IntermediateField k K))) := by
    ext r
    obtain ⟨r₀, rfl⟩ :=
      (v.valuationSubring.residueFieldEquivResidueSubfield (algebraMap k K)).surjective r
    obtain ⟨c, rfl⟩ := IsLocalRing.residue_surjective r₀
    change algebraMap (IsLocalRing.ResidueField (v.valuationSubring.comap (algebraMap k K)))
        v.ResidueField
        ((v.valuationSubring.residueFieldEquivResidueSubfield (algebraMap k K)).symm
          (v.valuationSubring.residueFieldEquivResidueSubfield (algebraMap k K)
            (IsLocalRing.residue _ c))) =
      (v.valuationSubring.residueFieldEquivResidueSubfield (algebraMap k K)
        (IsLocalRing.residue _ c) : v.ResidueField)
    rw [RingEquiv.symm_apply_apply, ValuationSubring.coe_residueFieldEquivResidueSubfield_apply,
      ValuationSubring.residueEmbed_residue]
    rfl
  exact Algebra.IsRuled.of_ringEquiv e0 e1 hcomm

end SimpleExtension

section OhmsTheorem

/-- **Ohm's Ruled Residue Theorem** (Ohm 1983): if `K / k` is ruled and `v` is a
residue-transcendental additive valuation on `K` over `k`, then the residue field extension
`κ(v) / κ(v|_k)` is ruled. -/
theorem isRuled_residueField_of_isRuled {k K Γ : Type*}
    [Field k] [Field K] [Algebra k K]
    [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    (v : AddValuation K (WithTop Γ)) (hres : v.IsResidueTranscendental k)
    [Algebra.IsRuled k K] :
    Algebra.IsRuled (IsLocalRing.ResidueField (v.valuationSubring.comap (algebraMap k K)))
      v.ResidueField := by
  have htr : Algebra.trdeg k K = 1 := ((isResidueTranscendental_iff k v).mp hres).1
  obtain ⟨E, hfinE, z, hz, htop⟩ :=
    (Algebra.isRuled_iff_exists_transcendental_adjoin_eq_top htr).mp ‹Algebra.IsRuled k K›
  have hE_alg : Algebra.IsAlgebraic k E := Algebra.IsAlgebraic.of_finite k E
  have hresE : v.IsResidueTranscendental E :=
    (v.isResidueTranscendental_iff_of_isAlgebraic_base (K := k) (k₁ := E)).mpr hres
  have hruledE :
      Algebra.IsRuled (IsLocalRing.ResidueField (v.valuationSubring.comap (algebraMap E K)))
        v.ResidueField :=
    v.isRuled_residueField_adjoin_simple hz htop hresE
  let B : ValuationSubring K := v.valuationSubring
  let BE : ValuationSubring E := B.comap (algebraMap E K)
  let Bk : ValuationSubring k := B.comap (algebraMap k K)
  have hBE_comap : BE.comap (algebraMap k E) = Bk := by
    ext c
    change (algebraMap k E c : K) ∈ B ↔ algebraMap k K c ∈ B
    rfl
  let eA : IsLocalRing.ResidueField Bk ≃+* IsLocalRing.ResidueField (BE.comap (algebraMap k E)) :=
    IsLocalRing.ResidueField.mapEquiv (ringEquivOfValuationSubringEq hBE_comap.symm)
  let _ : Algebra (IsLocalRing.ResidueField Bk) (IsLocalRing.ResidueField BE) :=
    ((algebraMap (IsLocalRing.ResidueField (BE.comap (algebraMap k E)))
      (IsLocalRing.ResidueField BE)).comp eA.toRingHom).toAlgebra
  have hfin_resE :
      FiniteDimensional (IsLocalRing.ResidueField Bk) (IsLocalRing.ResidueField BE) := by
    have hfin0 :
        FiniteDimensional (IsLocalRing.ResidueField (BE.comap (algebraMap k E)))
          (IsLocalRing.ResidueField BE) :=
      ValuationSubring.finiteDimensional_residueField (K := k) (L := E)
        (A := BE.comap (algebraMap k E)) (B := BE)
    have hcomm_A :
        (algebraMap (IsLocalRing.ResidueField Bk) (IsLocalRing.ResidueField BE)).comp
            eA.symm.toRingHom =
          (RingEquiv.refl (IsLocalRing.ResidueField BE)).toRingHom.comp
            (algebraMap (IsLocalRing.ResidueField (BE.comap (algebraMap k E)))
              (IsLocalRing.ResidueField BE)) := by
      ext r
      change algebraMap (IsLocalRing.ResidueField (BE.comap (algebraMap k E)))
          (IsLocalRing.ResidueField BE) (eA (eA.symm r)) = _
      simp
    exact finiteDimensional_of_ringEquiv eA.symm (RingEquiv.refl _) hcomm_A
  have htower :
      IsScalarTower (IsLocalRing.ResidueField Bk) (IsLocalRing.ResidueField BE)
        v.ResidueField := by
    refine .of_algebraMap_eq fun r ↦ ?_
    obtain ⟨c, rfl⟩ := IsLocalRing.residue_surjective r
    change IsLocalRing.residue B ⟨algebraMap k K c.1, _⟩ =
      IsLocalRing.residue B ⟨algebraMap E K (algebraMap k E c.1), _⟩
    rfl
  exact Algebra.IsRuled.of_finiteDimensional_tower
    (IsLocalRing.ResidueField Bk) (IsLocalRing.ResidueField BE) v.ResidueField

/-- Purely transcendental specialization of Ohm's Ruled Residue Theorem. -/
theorem isRuled_residueField_of_isPurelyTranscendental {k K Γ : Type*}
    [Field k] [Field K] [Algebra k K]
    [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    (v : AddValuation K (WithTop Γ)) (hres : v.IsResidueTranscendental k)
    [Algebra.IsPurelyTranscendental k K] :
    Algebra.IsRuled (IsLocalRing.ResidueField (v.valuationSubring.comap (algebraMap k K)))
      v.ResidueField := by
  have : Algebra.IsRuled k K := Algebra.IsPurelyTranscendental.isRuled
  exact v.isRuled_residueField_of_isRuled hres

/-- Contrapositive criterion: if a residue-transcendental valuation on `K / k` has non-ruled
residue field extension, then `K / k` is not ruled. -/
theorem not_isRuled_of_not_isRuled_residueField {k K Γ : Type*}
    [Field k] [Field K] [Algebra k K]
    [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    (v : AddValuation K (WithTop Γ)) (hres : v.IsResidueTranscendental k)
    (hnot : ¬ Algebra.IsRuled
      (IsLocalRing.ResidueField (v.valuationSubring.comap (algebraMap k K))) v.ResidueField) :
    ¬ Algebra.IsRuled k K :=
  fun _ ↦ hnot (v.isRuled_residueField_of_isRuled hres)

end OhmsTheorem

end AddValuation

/-! ### 3. ValuationSubring Formulation -/

namespace ValuationSubring

section ValuationSubringBridge

private noncomputable def addValOfValuationSubring {K : Type*} [Field K]
    (B : ValuationSubring K) :
    AddValuation K (WithTop (Additive B.ValueGroupˣ)ᵒᵈ) := by
  classical
  let f : K → WithTop (Additive B.ValueGroupˣ)ᵒᵈ :=
    fun x ↦ if hx : B.valuation x = 0 then ⊤
      else ((OrderDual.toDual (Additive.ofMul (Units.mk0 (B.valuation x) hx)) :
        (Additive B.ValueGroupˣ)ᵒᵈ) : WithTop (Additive B.ValueGroupˣ)ᵒᵈ)
  refine AddValuation.of f ?_ ?_ ?_ ?_
  · simp [f]
  · have h1 : B.valuation (1 : K) ≠ 0 := by rw [map_one]; exact one_ne_zero
    simp only [f, h1, ↓reduceDIte]
    have hu : Units.mk0 (B.valuation (1 : K)) h1 = 1 := by
      apply Units.ext
      simp
    rw [hu]
    rfl
  · intro x y
    by_cases hxy : B.valuation (x + y) = 0
    · simp only [f, hxy, ↓reduceDIte]
      exact _root_.le_top
    · by_cases hx : B.valuation x = 0
      · have hx0 : x = 0 := (Valuation.zero_iff B.valuation).mp hx
        subst hx0
        simp [f]
      · by_cases hy : B.valuation y = 0
        · have hy0 : y = 0 := (Valuation.zero_iff B.valuation).mp hy
          subst hy0
          simp [f]
        · simp only [f, hxy, hx, hy, ↓reduceDIte]
          have hle := B.valuation.map_add x y
          rcases le_max_iff.mp hle with h | h
          · exact le_trans (min_le_left _ _)
              (WithTop.coe_le_coe.mpr (OrderDual.toDual_le_toDual.mpr h))
          · exact le_trans (min_le_right _ _)
              (WithTop.coe_le_coe.mpr (OrderDual.toDual_le_toDual.mpr h))
  · intro x y
    by_cases hx : B.valuation x = 0
    · have hxy : B.valuation (x * y) = 0 := by rw [map_mul, hx, zero_mul]
      simp only [f, hx, hxy, ↓reduceDIte, top_add]
    · by_cases hy : B.valuation y = 0
      · have hxy : B.valuation (x * y) = 0 := by rw [map_mul, hy, mul_zero]
        simp only [f, hy, hxy, ↓reduceDIte, add_top]
      · have hxy : B.valuation (x * y) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hx hy
        simp only [f, hx, hy, hxy, ↓reduceDIte]
        rw [← WithTop.coe_add]
        congr 1
        apply OrderDual.ofDual.injective
        apply Additive.toMul.injective
        apply Units.ext
        simp [map_mul]

private lemma valuationSubring_addValOfValuationSubring {K : Type*} [Field K]
    (B : ValuationSubring K) :
    (addValOfValuationSubring B).valuationSubring = B := by
  classical
  ext x
  rw [AddValuation.mem_valuationSubring_iff, ← B.valuation_le_one_iff]
  change (0 : WithTop (Additive B.ValueGroupˣ)ᵒᵈ) ≤
      (if hx : B.valuation x = 0 then ⊤
        else ((OrderDual.toDual (Additive.ofMul (Units.mk0 (B.valuation x) hx)) :
          (Additive B.ValueGroupˣ)ᵒᵈ) : WithTop (Additive B.ValueGroupˣ)ᵒᵈ)) ↔
      B.valuation x ≤ 1
  by_cases hx : B.valuation x = 0
  · simp [hx]
  · simp only [hx, ↓reduceDIte]
    change ((0 : (Additive B.ValueGroupˣ)ᵒᵈ) : WithTop (Additive B.ValueGroupˣ)ᵒᵈ) ≤ _ ↔ _
    rw [WithTop.coe_le_coe]
    change (Units.mk0 (B.valuation x) hx : B.ValueGroupˣ) ≤ 1 ↔ B.valuation x ≤ 1
    rfl

/-- **Ohm's Ruled Residue Theorem** (`ValuationSubring` version): if `K / k` is ruled and `B` is
a residue-transcendental valuation subring of `K` over `k`, then the residue field extension
`κ(B) / κ(B ∩ k)` is ruled. -/
theorem isRuled_residueField_of_isRuled {k K : Type*} [Field k] [Field K] [Algebra k K]
    (B : ValuationSubring K) (hres : B.IsResidueTranscendental k) [Algebra.IsRuled k K] :
    Algebra.IsRuled (IsLocalRing.ResidueField (B.comap (algebraMap k K)))
      (IsLocalRing.ResidueField B) := by
  let v := addValOfValuationSubring B
  have hvB : v.valuationSubring = B := valuationSubring_addValOfValuationSubring B
  have hres_v : v.IsResidueTranscendental k := by
    rwa [AddValuation.isResidueTranscendental_def, hvB]
  have hruled_v :
      Algebra.IsRuled (IsLocalRing.ResidueField (v.valuationSubring.comap (algebraMap k K)))
        v.ResidueField :=
    v.isRuled_residueField_of_isRuled hres_v
  have hcomap_eq : v.valuationSubring.comap (algebraMap k K) = B.comap (algebraMap k K) := by
    rw [hvB]
  let e0 : IsLocalRing.ResidueField (v.valuationSubring.comap (algebraMap k K)) ≃+*
      IsLocalRing.ResidueField (B.comap (algebraMap k K)) :=
    IsLocalRing.ResidueField.mapEquiv (ringEquivOfValuationSubringEq hcomap_eq)
  let e1 : v.ResidueField ≃+* IsLocalRing.ResidueField B :=
    IsLocalRing.ResidueField.mapEquiv (ringEquivOfValuationSubringEq hvB)
  have hcomm :
      (algebraMap (IsLocalRing.ResidueField (B.comap (algebraMap k K)))
          (IsLocalRing.ResidueField B)).comp e0.toRingHom =
        e1.toRingHom.comp
          (algebraMap (IsLocalRing.ResidueField (v.valuationSubring.comap (algebraMap k K)))
            v.ResidueField) := by
    ext r
    obtain ⟨c, rfl⟩ := IsLocalRing.residue_surjective r
    rfl
  exact Algebra.IsRuled.of_ringEquiv e0 e1 hcomm

/-- Contrapositive `ValuationSubring` criterion: if a residue-transcendental valuation subring `B`
of `K / k` has non-ruled residue field extension, then `K / k` is not ruled. -/
theorem not_isRuled_of_not_isRuled_residueField {k K : Type*} [Field k] [Field K] [Algebra k K]
    (B : ValuationSubring K) (hres : B.IsResidueTranscendental k)
    (hnot : ¬ Algebra.IsRuled (IsLocalRing.ResidueField (B.comap (algebraMap k K)))
      (IsLocalRing.ResidueField B)) :
    ¬ Algebra.IsRuled k K :=
  fun _ ↦ hnot (B.isRuled_residueField_of_isRuled hres)

end ValuationSubringBridge

end ValuationSubring

/-! ### 4. Concrete Witness on `RatFunc ℚ` -/

namespace AddValuation

section Witness

/-- Non-trivial concrete witness of Ohm's Ruled Residue Theorem on `RatFunc ℚ`: the shifted
`3`-adic Gauß valuation `ratThreeVal.shiftedGauss 0 (1 / 2)` is residue-transcendental over `ℚ`,
and its residue field extension over `κ(v|_ℚ)` is ruled. -/
theorem ruledResidue_ratFunc_witness :
    let w : AddValuation (RatFunc ℚ) (WithTop ℚ) := ratThreeVal.shiftedGauss 0 (1 / 2 : ℚ)
    w.IsResidueTranscendental ℚ ∧
      Algebra.IsRuled
        (IsLocalRing.ResidueField (w.valuationSubring.comap (algebraMap ℚ (RatFunc ℚ))))
        w.ResidueField := by
  dsimp only
  let w : AddValuation (RatFunc ℚ) (WithTop ℚ) := ratThreeVal.shiftedGauss 0 (1 / 2 : ℚ)
  have h3_ne : (3 : ℚ) ≠ 0 := by norm_num
  have hv3 : ratThreeVal 3 = (1 : WithTop ℚ) := by
    have h3 : padicValRat 3 (3 : ℚ) = 1 := by
      have : Fact (Nat.Prime 3) := ⟨by decide⟩
      have h := padicValRat.self (p := 3) (by decide : 1 < 3)
      exact_mod_cast h
    simp [ratThreeVal_apply, h3_ne, h3]
  have hmem : (2 : ℕ) • (1 / 2 : ℚ) ∈ ratThreeVal.valueGroup := by
    rw [show (2 : ℕ) • (1 / 2 : ℚ) = 1 by norm_num]
    exact (ratThreeVal.mem_valueGroup_field_iff 1).mpr ⟨3, h3_ne, hv3⟩
  have hAlg : (DivisionRing.toRatAlgebra : Algebra ℚ (RatFunc ℚ)) =
      RatFunc.instAlgebraOfPolynomial ℚ ℚ := Subsingleton.elim _ _
  have hres : w.IsResidueTranscendental ℚ := by
    have h0 := (ratThreeVal.isResidueTranscendental_shiftedGauss_iff 0 (1 / 2)).mpr
      ⟨2, by norm_num, hmem⟩
    exact hAlg.symm ▸ h0
  have hruled : Algebra.IsRuled ℚ (RatFunc ℚ) := by
    have h0 : @Algebra.IsRuled ℚ (RatFunc ℚ) _ _ (RatFunc.instAlgebraOfPolynomial ℚ ℚ) :=
      PaperLib.RatFunc.instIsRuled ℚ
    exact hAlg.symm ▸ h0
  exact ⟨hres, w.isRuled_residueField_of_isRuled hres⟩

end Witness

end AddValuation
