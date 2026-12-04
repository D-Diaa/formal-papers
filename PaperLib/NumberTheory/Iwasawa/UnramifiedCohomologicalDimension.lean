module

public import PaperLib.NumberTheory.Iwasawa.KummerBrauer
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.CohomologicalDimension

import Mathlib.Algebra.Algebra.Shrink
import Mathlib.Algebra.Field.Shrink
import Mathlib.NumberTheory.NumberField.Cyclotomic.Embeddings
import TauCeti.NumberTheory.NumberField.SplitsCompletely.GaloisClosure
import TauCeti.NumberTheory.RamificationInertia.Tower
import TauCeti.RepresentationTheory.Homological.ContCohomology.Additive
import TauCeti.RepresentationTheory.Homological.ContCohomology.ClosedSubgroup
import TauCeti.RepresentationTheory.Homological.ContCohomology.ContinuousMulEquiv
import TauCeti.RepresentationTheory.Homological.ContCohomology.Functoriality
import TauCeti.RingTheory.Unramified.AlgEquiv
import TauCeti.Topology.Algebra.Group.Profinite.Sylow.CohomologicalDimension
import TauCeti.Topology.Algebra.Group.Profinite.Sylow.Existence

/-!
# Odd-Prime Cohomological Dimension of $S$-Ramified Galois Groups

For a number field $F$, an odd prime $\ell \ne 2$, and a set $S$ of height-one prime ideals of
$\mathcal{O}_F$ containing $S_\ell$, this module deduces from totally complex degree-$3$ Kummer
vanishing (`Iwasawa.subsingleton_h3_modEll_of_totallyComplex`) that
$\mathrm{cd}_\ell(G_{F, S}) \le 2$ and proves surjectivity of all twisted $H^2$ reduction maps
unconditionally from standard Lean axioms.

## Main declarations

* `Iwasawa.cohomologicalDimensionAt_unramifiedOutsideGaloisGroup_le_two`:
  $\mathrm{cd}_\ell(G_{F, S}) \le 2$ for odd $\ell \ne 2$ and $S \supseteq S_\ell$.
* `Iwasawa.surjective_castHom_h2_modPadicTateTwist`: surjectivity of finite-level transition maps
  $H^2_{\mathrm{cont}}(G_{F, S}, (\mathbb{Z} / \ell^{n + 1} \mathbb{Z})(i)) \to
  H^2_{\mathrm{cont}}(G_{F, S}, (\mathbb{Z} / \ell^n \mathbb{Z})(i))$ in arbitrary universe.
* `Iwasawa.surjective_toModHom_h2_padicTateTwist`: surjectivity of $\ell$-adic reduction maps
  $H^2_{\mathrm{cont}}(G_{F, S}, \mathbb{Z}_\ell(i)) \to
  H^2_{\mathrm{cont}}(G_{F, S}, (\mathbb{Z} / \ell^n \mathbb{Z})(i))$ in arbitrary universe.
-/

public section

noncomputable section

open CategoryTheory IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField TauCeti
  TauCeti.ContCohomology
open TauCeti.ContinuousCohomology hiding map_zero map_add map_smul
open scoped NumberField Topology

namespace PaperLib.NumberTheory.Iwasawa

universe u

/-! ### 1. Open-Subgroup $S$-Ramified Identification and $\mathrm{cd}_\ell(G_{F, S}) \le 2$ -/

section CohomologicalDimensionBound

/-- Pullback of a set $S$ of height-one prime ideals of $\mathcal{O}_F$ to $\mathcal{O}_E$. -/
@[expose]
def primesAbovePullback {F E : Type*} [Field F] [Field E]
    [Algebra F E] (S : Set (HeightOneSpectrum (𝓞 F))) : Set (HeightOneSpectrum (𝓞 E)) :=
  {u : HeightOneSpectrum (𝓞 E) | u.under (𝓞 F) ∈ S}

/-- Membership characterization for `primesAbovePullback`. -/
@[scoped simp]
theorem mem_primesAbovePullback_iff {F E : Type*} [Field F] [Field E]
    [Algebra F E] (S : Set (HeightOneSpectrum (𝓞 F))) (u : HeightOneSpectrum (𝓞 E)) :
    u ∈ primesAbovePullback (E := E) S ↔ u.under (𝓞 F) ∈ S :=
  Iff.rfl

/-- If $S_\ell \subseteq S$ over $F$, then $S_{E, \ell} \subseteq \text{primesAbovePullback } S$. -/
theorem primesAboveSet_le_primesAbovePullback {ℓ : ℕ} {F E : Type*} [Field F]
    [Field E] [Algebra F E] {S : Set (HeightOneSpectrum (𝓞 F))} (hSℓ : primesAboveSet F ℓ ⊆ S) :
    primesAboveSet E ℓ ⊆ primesAbovePullback (E := E) S := fun u hu ↦
  hSℓ <| mem_primesAboveSet_iff.mpr <| by
    change algebraMap (𝓞 F) (𝓞 E) (ℓ : 𝓞 F) ∈ u.asIdeal
    simpa using mem_primesAboveSet_iff.mp hu

private theorem isUnramifiedAt_int_tower {F E : Type} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] {S : Set (HeightOneSpectrum (𝓞 F))}
    (jE : E →ₐ[F] ↥(unramifiedOutsideMaximalField F S)) [Algebra E (AlgebraicClosure F)]
    (hjE : ∀ x : E, algebraMap E (AlgebraicClosure F) x =
      ((jE x : ↥(unramifiedOutsideMaximalField F S)) : AlgebraicClosure F))
    (M : IntermediateField F (AlgebraicClosure F)) [NumberField M]
    (hE_le_M : ∀ x : E, ((jE x : ↥(unramifiedOutsideMaximalField F S)) : AlgebraicClosure F) ∈ M)
    {v : HeightOneSpectrum (𝓞 F)} (hurM : Algebra.IsUnramifiedIn (𝓞 M) v.asIdeal)
    (P_E : Ideal (𝓞 E)) [P_E.IsPrime] [P_E.LiesOver v.asIdeal] :
    Algebra.IsUnramifiedAt (𝓞 F) P_E := by
  have aux : ∀ [Algebra (𝓞 E) (𝓞 M)] [IsScalarTower (𝓞 F) (𝓞 E) (𝓞 M)],
      (∀ a b : 𝓞 E, algebraMap (𝓞 E) (𝓞 M) a = algebraMap (𝓞 E) (𝓞 M) b → a = b) →
      Algebra.IsUnramifiedAt (𝓞 F) P_E := fun hinj ↦ by
    have h_inst1 : Algebra.IsIntegral (𝓞 E) (𝓞 M) :=
      ⟨fun y ↦ IsIntegral.tower_top (R := ℤ) (Algebra.IsIntegral.isIntegral (R := ℤ) y)⟩
    have h_inst2 : Module.IsTorsionFree (𝓞 E) (𝓞 M) :=
      Module.isTorsionFree_iff_algebraMap_injective.mpr hinj
    exact TauCeti.RamificationInertia.isUnramifiedAt_of_isUnramifiedIn (S := 𝓞 M) hurM P_E
  let mapIntEM : 𝓞 E →+* 𝓞 M :=
    { toFun := fun r ↦ ⟨⟨((jE (r : E) : ↥(unramifiedOutsideMaximalField F S)) : AlgebraicClosure F),
        hE_le_M (r : E)⟩,
        isIntegral_algHom_iff M.val.toRingHom.toIntAlgHom M.val.injective |>.mp
          (by
            have hr := r.2.map (Algebra.ofId E (AlgebraicClosure F)).toRingHom.toIntAlgHom
            change IsIntegral ℤ (algebraMap E (AlgebraicClosure F) (r : E)) at hr
            rw [hjE (r : E)] at hr
            exact hr)⟩
      map_one' := Subtype.ext (Subtype.ext (by
        change ((jE 1 : ↥(unramifiedOutsideMaximalField F S)) : AlgebraicClosure F) = 1
        rw [map_one]
        rfl))
      map_mul' := fun x y ↦ Subtype.ext (Subtype.ext (by
        change ((jE ((x : E) * (y : E)) : ↥(unramifiedOutsideMaximalField F S)) :
            AlgebraicClosure F) = _
        rw [map_mul]
        rfl))
      map_zero' := Subtype.ext (Subtype.ext (by
        change ((jE 0 : ↥(unramifiedOutsideMaximalField F S)) : AlgebraicClosure F) = 0
        rw [map_zero]
        rfl))
      map_add' := fun x y ↦ Subtype.ext (Subtype.ext (by
        change ((jE ((x : E) + (y : E)) : ↥(unramifiedOutsideMaximalField F S)) :
            AlgebraicClosure F) = _
        rw [map_add]
        rfl)) }
  let algEM : Algebra (𝓞 E) (𝓞 M) := mapIntEM.toAlgebra
  have hT : @IsScalarTower (𝓞 F) (𝓞 E) (𝓞 M) _ algEM.toSMul _ :=
    @IsScalarTower.of_algebraMap_eq (𝓞 F) (𝓞 E) (𝓞 M) _ _ _ _ algEM _ fun c ↦
      RingOfIntegers.ext <| Subtype.ext <| by
        change algebraMap F (AlgebraicClosure F) c =
          ((jE (algebraMap F E c) : ↥(unramifiedOutsideMaximalField F S)) : AlgebraicClosure F)
        rw [jE.commutes c]
        rfl
  exact @aux algEM hT fun a b hab ↦ RingOfIntegers.ext <| jE.injective <| Subtype.ext <|
      congrArg (fun m : 𝓞 M ↦ ((m : M) : AlgebraicClosure F)) hab

private theorem mem_unramifiedOutside_of_mem_openSubfield {F E : Type} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] {S : Set (HeightOneSpectrum (𝓞 F))}
    (jE : E →ₐ[F] ↥(unramifiedOutsideMaximalField F S)) [Algebra E (AlgebraicClosure F)]
    (hjE : ∀ x : E, algebraMap E (AlgebraicClosure F) x =
      ((jE x : ↥(unramifiedOutsideMaximalField F S)) : AlgebraicClosure F))
    (eAlg : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure F)
    (heAlg_base : ∀ x : E, eAlg (algebraMap E (AlgebraicClosure E) x) =
      ((jE x : ↥(unramifiedOutsideMaximalField F S)) : AlgebraicClosure F))
    (M : IntermediateField F (AlgebraicClosure F)) [NumberField M]
    (hurM : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → Algebra.IsUnramifiedIn (𝓞 M) v.asIdeal)
    (hE_le_M : ∀ x : E, ((jE x : ↥(unramifiedOutsideMaximalField F S)) : AlgebraicClosure F) ∈ M)
    {z : AlgebraicClosure E}
    (hz : z ∈ unramifiedOutsideMaximalField E (primesAbovePullback (E := E) S)) :
    eAlg z ∈ unramifiedOutsideMaximalField F S := by
  obtain ⟨L, ⟨hfinL, hgalL, hurL⟩, hzL, -⟩ := exists_galois_unramifiedOutside_pair hz
      (unramifiedOutsideMaximalField E (primesAbovePullback (E := E) S)).one_mem
  have h_inst3 : FiniteDimensional E L := hfinL
  have h_inst4 : IsGalois E L := hgalL
  have h_inst5 : FiniteDimensional F L := Module.Finite.trans E L
  have h_inst6 : NumberField L := NumberField.of_module_finite E L
  have hur_L_F : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S →
      Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal := by
    intro v hvS Q hQp hQl
    have h_inst7 : Q.IsPrime := hQp
    have h_inst8 : Q.LiesOver v.asIdeal := hQl
    let P_E : Ideal (𝓞 E) := Q.under (𝓞 E)
    have hPE_p : P_E.IsPrime := Q.comap_isPrime _
    have h_inst9 : P_E.IsPrime := hPE_p
    have h_inst10 : Q.LiesOver P_E := ⟨rfl⟩
    have hPE_lies : P_E.LiesOver v.asIdeal := ⟨by rw [hQl.over, Ideal.under_def, Ideal.under_def,
        IsScalarTower.algebraMap_eq (𝓞 F) (𝓞 E) (𝓞 L), Ideal.comap_comap]⟩
    have h_inst11 : P_E.LiesOver v.asIdeal := hPE_lies
    have hPE_ne : P_E ≠ ⊥ := fun hbot ↦ v.ne_bot (by
      rw [hPE_lies.over, Ideal.under_def, hbot]
      exact Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 E)))
    let uE : HeightOneSpectrum (𝓞 E) := ⟨P_E, hPE_p, hPE_ne⟩
    have huE_not : uE ∉ primesAbovePullback (E := E) S := by
      change uE.under (𝓞 F) ∉ S
      rwa [show uE.under (𝓞 F) = v from HeightOneSpectrum.ext hPE_lies.over.symm]
    have h_inst12 : Algebra.IsUnramifiedAt (𝓞 F) P_E :=
      isUnramifiedAt_int_tower jE hjE M hE_le_M (hurM v hvS) P_E
    have h_inst13 : Algebra.IsUnramifiedAt (𝓞 E) Q := hurL uE huE_not Q hQp ⟨rfl⟩
    exact Algebra.IsUnramifiedAt.comp P_E Q
  let jLF : L →ₐ[F] AlgebraicClosure F :=
    { eAlg.toRingHom.comp L.val.toRingHom with
      commutes' := fun c ↦ by
        change eAlg (algebraMap F (AlgebraicClosure E) c) = algebraMap F (AlgebraicClosure F) c
        rw [IsScalarTower.algebraMap_apply F E (AlgebraicClosure E), heAlg_base (algebraMap F E c),
          jE.commutes c]
        rfl }
  let LF : IntermediateField F (AlgebraicClosure F) := jLF.fieldRange
  let eLF_alg : L ≃ₐ[F] LF := jLF.equivFieldRange
  have h_inst14 : FiniteDimensional F LF := Module.Finite.equiv eLF_alg.toLinearEquiv
  have h_inst15 : NumberField LF := NumberField.of_module_finite F LF
  have hur_LF : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → Algebra.IsUnramifiedIn (𝓞 LF) v.asIdeal :=
    fun v hvS ↦ isUnramifiedIn_congr_ringEquiv eLF_alg.symm (hur_L_F v hvS)
  let N : IntermediateField F (AlgebraicClosure F) :=
    IntermediateField.normalClosure F LF (AlgebraicClosure F)
  have hfin_N : FiniteDimensional F N := normalClosure.is_finiteDimensional F LF _
  have hgal_N : IsGalois F N :=
    { to_isSeparable := Algebra.IsSeparable.of_integral F N
      to_normal := normalClosure.normal F LF _ }
  have h_inst16 : NumberField N := NumberField.of_module_finite F N
  have hLF_le_N : LF ≤ N := IntermediateField.le_normalClosure LF
  have hur_N : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S →
      Algebra.IsUnramifiedIn (𝓞 N) v.asIdeal := by
    intro v hvS
    let LFN : IntermediateField F N := LF.comap N.val
    let eLFN : LFN ≃ₐ[F] LF :=
      { toFun := fun x ↦ ⟨x.1.1, x.2⟩
        invFun := fun x ↦ ⟨⟨x.1, hLF_le_N x.2⟩, x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        commutes' := fun _ ↦ rfl }
    have hur_nc : Algebra.IsUnramifiedIn (𝓞 ↥(IntermediateField.normalClosure F LFN N))
        v.asIdeal :=
      (Ideal.isUnramifiedIn_normalClosure_iff v.asIdeal LFN).mpr
        (isUnramifiedIn_congr_ringEquiv eLFN (hur_LF v hvS))
    have hnc_top : IntermediateField.normalClosure F LFN N = ⊤ := by
      rw [eq_top_iff]
      intro x _
      let subN : IntermediateField F (AlgebraicClosure F) :=
        (IntermediateField.normalClosure F LFN N).map N.val
      have hLF_sub : LF ≤ subN := fun y hy ↦
        ⟨⟨y, hLF_le_N hy⟩, IntermediateField.le_normalClosure LFN hy, rfl⟩
      have h_inst17 : Normal F subN := Normal.of_algEquiv (IntermediateField.equivMap _ N.val)
      have hN_le : N ≤ subN := (IntermediateField.normalClosure_mono LF subN hLF_sub).trans_eq
          (IntermediateField.normalClosure_of_normal subN)
      obtain ⟨w, hw, hwx⟩ := hN_le x.2
      exact (Subtype.ext hwx : w = x) ▸ hw
    exact isUnramifiedIn_congr_ringEquiv
      (IntermediateField.topEquiv.symm.trans (IntermediateField.equivOfEq hnc_top).symm) hur_nc
  have hN_le : N ≤ unramifiedOutsideMaximalField F S := by
    rw [unramifiedOutsideMaximalField_def F]
    exact le_sSup ⟨hfin_N, hgal_N, hur_N⟩
  exact hN_le (hLF_le_N ⟨⟨z, hzL⟩, rfl⟩)

private theorem mem_unramifiedOutside_openSubfield_iff {F E : Type} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] {S : Set (HeightOneSpectrum (𝓞 F))}
    (W : OpenSubgroup (unramifiedOutsideGaloisGroup F S))
    (jE : E →ₐ[F] ↥(unramifiedOutsideMaximalField F S))
    [Algebra E (AlgebraicClosure F)]
    (hjE : ∀ x : E, algebraMap E (AlgebraicClosure F) x =
      ((jE x : ↥(unramifiedOutsideMaximalField F S)) : AlgebraicClosure F))
    (hE_fix : ∀ g : unramifiedOutsideGaloisGroup F S, g ∈ W ↔ ∀ x : E, g (jE x) = jE x)
    (eAlg : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure F)
    (heAlg_base : ∀ x : E, eAlg (algebraMap E (AlgebraicClosure E) x) =
      ((jE x : ↥(unramifiedOutsideMaximalField F S)) : AlgebraicClosure F))
    (z : AlgebraicClosure E) :
    z ∈ unramifiedOutsideMaximalField E (primesAbovePullback (E := E) S) ↔
      eAlg z ∈ unramifiedOutsideMaximalField F S := by
  obtain ⟨M, ⟨hfinM, hgalM, hurM⟩, _, hfix_le⟩ :=
    exists_galois_unramifiedOutside_fixing_le W.isOpen
  have h_inst18 : FiniteDimensional F M := hfinM
  have h_inst19 : IsGalois F M := hgalM
  have h_inst20 : NumberField M := NumberField.of_module_finite F M
  have hE_le_M : ∀ x : E, ((jE x : ↥(unramifiedOutsideMaximalField F S)) :
      AlgebraicClosure F) ∈ M := fun x ↦ by
    have hfix : ∀ τ ∈ (M.comap (unramifiedOutsideMaximalField F S).val).fixingSubgroup,
        τ • (jE x) = jE x := fun τ hτ ↦ (hE_fix τ).mp (hfix_le hτ) x
    exact (InfiniteGalois.fixedField_fixingSubgroup
      (M.comap (unramifiedOutsideMaximalField F S).val) ▸
        (IntermediateField.mem_fixedField_iff _ _).mpr hfix :
          jE x ∈ M.comap (unramifiedOutsideMaximalField F S).val)
  refine ⟨mem_unramifiedOutside_of_mem_openSubfield jE hjE eAlg heAlg_base M hurM hE_le_M,
    fun hzF ↦ ?_⟩
  obtain ⟨K, ⟨hfinK, hgalK, hurK⟩, hzK, -⟩ :=
    exists_galois_unramifiedOutside_pair hzF (unramifiedOutsideMaximalField F S).one_mem
  have h_inst21 : FiniteDimensional F K := hfinK
  have h_inst22 : IsGalois F K := hgalK
  let KM : IntermediateField F (AlgebraicClosure F) := K ⊔ M
  have h_inst23 : FiniteDimensional F KM := inferInstance
  have hgalKM : IsGalois F KM := inferInstance
  have h_inst24 : NumberField KM := NumberField.of_module_finite F KM
  have hurKM : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S →
      Algebra.IsUnramifiedIn (𝓞 KM) v.asIdeal :=
    fun v hv ↦ isUnramifiedIn_sup_of_subfields K M (hurK v hv) (hurM v hv)
  let L : IntermediateField E (AlgebraicClosure E) :=
    (KM.toSubfield.comap eAlg.toRingHom).toIntermediateField fun x ↦ by
      change eAlg (algebraMap E (AlgebraicClosure E) x) ∈ KM
      rw [heAlg_base x]
      exact (le_sup_right : M ≤ KM) (hE_le_M x)
  let eLF : L ≃ₐ[F] KM :=
    { toFun := fun y ↦ ⟨eAlg y.1, y.2⟩
      invFun := fun y ↦ ⟨eAlg.symm y.1, by
        change eAlg (eAlg.symm y.1) ∈ KM
        rw [eAlg.apply_symm_apply]
        exact y.2⟩
      left_inv := fun y ↦ Subtype.ext (eAlg.symm_apply_apply y.1)
      right_inv := fun y ↦ Subtype.ext (eAlg.apply_symm_apply y.1)
      map_mul' := fun y₁ y₂ ↦ Subtype.ext (eAlg.map_mul y₁.1 y₂.1)
      map_add' := fun y₁ y₂ ↦ Subtype.ext (eAlg.map_add y₁.1 y₂.1)
      commutes' := fun c ↦ Subtype.ext <| by
        change eAlg (algebraMap F L c) = algebraMap F (AlgebraicClosure F) c
        rw [IsScalarTower.algebraMap_apply F E L]
        exact (heAlg_base (algebraMap F E c)).trans (by
          rw [jE.commutes c]
          rfl) }
  have h_inst25 : FiniteDimensional F L := Module.Finite.equiv eLF.symm.toLinearEquiv
  have h_inst26 : FiniteDimensional E L := FiniteDimensional.right F E L
  have h_inst27 : NumberField L := NumberField.of_module_finite E L
  have hnormKM : KM.fixingSubgroup.Normal := (InfiniteGalois.normal_iff_isGalois KM).mpr hgalKM
  have hfixKM_eq : IntermediateField.fixedField KM.fixingSubgroup = KM :=
    InfiniteGalois.fixedField_fixingSubgroup KM
  have hstabKM : ∀ (α : Gal(AlgebraicClosure F/F)) {x : AlgebraicClosure F},
      x ∈ KM → α x ∈ KM := fun α {x} hx ↦ by
    rw [← hfixKM_eq, IntermediateField.mem_fixedField_iff]
    intro γ hγ
    have hconj : α⁻¹ * γ * α ∈ KM.fixingSubgroup := by
      simpa [mul_assoc] using hnormKM.conj_mem γ hγ α⁻¹
    have h1 : (α⁻¹ * γ * α) x = x := hconj ⟨x, hx⟩
    have h2 := congrArg α h1
    simpa [AlgEquiv.mul_apply] using h2
  have hnormL : L.fixingSubgroup.Normal := by
    refine ⟨fun σ hσ τ ⟨y, hy⟩ ↦ ?_⟩
    let τF : Gal(AlgebraicClosure F/F) :=
      { eAlg.symm.toRingEquiv.trans (τ⁻¹.toRingEquiv.trans eAlg.toRingEquiv) with
        commutes' := fun c ↦ by
          change eAlg (τ⁻¹ (eAlg.symm (algebraMap F (AlgebraicClosure F) c))) = _
          have hc : algebraMap F (AlgebraicClosure F) c =
              eAlg (algebraMap E (AlgebraicClosure E) (algebraMap F E c)) := by
            rw [heAlg_base (algebraMap F E c), jE.commutes c]
            rfl
          rw [hc, eAlg.symm_apply_apply, τ⁻¹.commutes (algebraMap F E c)] }
    have hmem : τ⁻¹ y ∈ L := by
      change eAlg (τ⁻¹ y) ∈ KM
      have h1 : eAlg (τ⁻¹ y) = τF (eAlg y) := by
        change eAlg (τ⁻¹ y) = eAlg (τ⁻¹ (eAlg.symm (eAlg y)))
        rw [eAlg.symm_apply_apply]
      rw [h1]
      exact hstabKM τF hy
    have h1 : σ (τ⁻¹ y) = τ⁻¹ y := hσ ⟨τ⁻¹ y, hmem⟩
    change τ (σ (τ⁻¹ y)) = y
    rw [h1]
    exact τ.apply_symm_apply y
  have h_inst28 : IsGalois E L := (InfiniteGalois.normal_iff_isGalois L).mp hnormL
  have hurL : ∀ u : HeightOneSpectrum (𝓞 E), u ∉ primesAbovePullback (E := E) S →
      Algebra.IsUnramifiedIn (𝓞 L) u.asIdeal := by
    intro u hu
    have hv_not : u.under (𝓞 F) ∉ S := hu
    have hur_L_F : Algebra.IsUnramifiedIn (𝓞 L) (u.under (𝓞 F)).asIdeal :=
      isUnramifiedIn_congr_ringEquiv eLF (hurKM (u.under (𝓞 F)) hv_not)
    refine TauCeti.RamificationInertia.isUnramifiedIn_of_forall_ramificationIdx_le
      (R := 𝓞 F) u.asIdeal fun r hrp hrl ↦ ?_
    have h_inst29 : r.IsPrime := hrp
    have h_inst30 : r.LiesOver u.asIdeal := hrl
    have hr_over : r.LiesOver (u.under (𝓞 F)).asIdeal := ⟨by
      change u.asIdeal.under (𝓞 F) = r.under (𝓞 F)
      rw [hrl.over, Ideal.under_def, Ideal.under_def, Ideal.comap_comap,
        ← IsScalarTower.algebraMap_eq (𝓞 F) (𝓞 E) (𝓞 L), ← Ideal.under_def]⟩
    have h_inst31 : Algebra.IsUnramifiedAt (𝓞 F) r := hur_L_F r hrp hr_over
    rw [Ideal.ramificationIdx_eq_one r (𝓞 F)]
    exact Nat.succ_le_of_lt (u.asIdeal.ramificationIdx_pos (𝓞 F))
  have hL_le : L ≤ unramifiedOutsideMaximalField E (primesAbovePullback (E := E) S) := by
    rw [unramifiedOutsideMaximalField_def E]
    exact le_sSup ⟨‹_›, ‹_›, hurL⟩
  have hz_mem : z ∈ L := (le_sup_left : K ≤ KM) hzK
  exact hL_le hz_mem

private def openSubgroupOutsideEquiv {F E : Type} [Field F] [NumberField F]
    [Field E] [Algebra F E] {S : Set (HeightOneSpectrum (𝓞 F))}
    (W : OpenSubgroup (unramifiedOutsideGaloisGroup F S))
    (jE : E →ₐ[F] ↥(unramifiedOutsideMaximalField F S))
    (hE_fix : ∀ g : unramifiedOutsideGaloisGroup F S, g ∈ W ↔ ∀ x : E, g (jE x) = jE x)
    (eClos : ↥(unramifiedOutsideMaximalField E (primesAbovePullback (E := E) S)) ≃+*
        ↥(unramifiedOutsideMaximalField F S))
    (heClos_base : ∀ x : E,
      eClos (algebraMap E (↥(unramifiedOutsideMaximalField E (primesAbovePullback (E := E) S))) x) =
          jE x) :
    unramifiedOutsideGaloisGroup E (primesAbovePullback (E := E) S) ≃ₜ* W.toSubgroup := by
  let G_E := unramifiedOutsideGaloisGroup E (primesAbovePullback (E := E) S)
  have heClos_symm_base : ∀ x : E,
      eClos.symm (jE x) = algebraMap E (↥(unramifiedOutsideMaximalField E (primesAbovePullback (E :=
          E) S))) x :=
    fun x ↦ eClos.injective (by rw [eClos.apply_symm_apply, heClos_base x])
  let toWFun (g : G_E) : unramifiedOutsideGaloisGroup F S :=
    { eClos.symm.trans (g.toRingEquiv.trans eClos) with
      commutes' := fun c ↦ by
        change eClos (g (eClos.symm (algebraMap F (↥(unramifiedOutsideMaximalField F S)) c))) =
          algebraMap F (↥(unramifiedOutsideMaximalField F S)) c
        rw [← jE.commutes c, heClos_symm_base (algebraMap F E c), g.commutes, heClos_base] }
  have htoW_mem : ∀ g : G_E, toWFun g ∈ W := fun g ↦
    (hE_fix (toWFun g)).mpr fun x ↦ by
      change eClos (g (eClos.symm (jE x))) = jE x
      rw [heClos_symm_base x, g.commutes x, heClos_base x]
  let mulEq : G_E ≃* W.toSubgroup :=
    { toFun := fun g ↦ ⟨toWFun g, htoW_mem g⟩
      invFun := fun w ↦
        { eClos.trans (w.1.toRingEquiv.trans eClos.symm) with
          commutes' := fun x ↦ by
            change eClos.symm (w.1 (eClos (algebraMap E _ x))) = algebraMap E _ x
            rw [heClos_base x, (hE_fix w.1).mp w.2 x, heClos_symm_base x] }
      left_inv := fun g ↦ AlgEquiv.ext fun z ↦ by
        change eClos.symm (eClos (g (eClos.symm (eClos z)))) = g z
        rw [eClos.symm_apply_apply, eClos.symm_apply_apply]
      right_inv := fun w ↦ Subtype.ext <| AlgEquiv.ext fun y ↦ by
        change eClos (eClos.symm (w.1 (eClos (eClos.symm y)))) = w.1 y
        rw [eClos.apply_symm_apply, eClos.apply_symm_apply]
      map_mul' := fun g₁ g₂ ↦ Subtype.ext <| AlgEquiv.ext fun y ↦ by
        change eClos (g₁ (g₂ (eClos.symm y))) =
          eClos (g₁ (eClos.symm (eClos (g₂ (eClos.symm y)))))
        rw [eClos.symm_apply_apply] }
  have hcont : Continuous mulEq := by
    refine Continuous.subtype_mk (continuous_of_continuousAt_one
      (W.toSubgroup.subtype.comp mulEq.toMonoidHom)
      (continuousAt_def.mpr fun N hN ↦ ?_)) _
    rw [map_one, krullTopology_mem_nhds_one_iff] at hN
    obtain ⟨M₀, hM₀, hM₀N⟩ := hN
    have h_inst32 : FiniteDimensional F M₀ := hM₀
    let bM := Module.finBasis F M₀
    let t : Set M₀ := Set.range bM
    have ht_fin : t.Finite := Set.finite_range bM
    rw [krullTopology_mem_nhds_one_iff]
    let tSub : Set (↥(unramifiedOutsideMaximalField F S)) := (Subtype.val : M₀ →
        ↥(unramifiedOutsideMaximalField F S)) '' t
    have htSub_fin : tSub.Finite := ht_fin.image _
    let tE : Set (↥(unramifiedOutsideMaximalField E (primesAbovePullback (E := E) S))) :=
        eClos.symm '' tSub
    have h_inst33 : Finite tE := (htSub_fin.image _).to_subtype
    refine ⟨IntermediateField.adjoin E tE,
      IntermediateField.finiteDimensional_adjoin fun y _ ↦ Algebra.IsIntegral.isIntegral y,
      fun g hg ↦ hM₀N fun y ↦ ?_⟩
    have hfix_sub : ∀ s ∈ tSub, (mulEq g).1 s = s := fun s hs ↦ by
      have hgs : g (eClos.symm s) = eClos.symm s :=
        (IntermediateField.mem_fixingSubgroup_iff _ _).mp hg _
          (IntermediateField.subset_adjoin E tE ⟨s, hs, rfl⟩)
      change eClos (g (eClos.symm s)) = s
      rw [hgs, eClos.apply_symm_apply]
    have hy_alg : y ∈ Algebra.adjoin F t :=
      (Submodule.span_le (p := (Algebra.adjoin F t).toSubmodule)).mpr
        Algebra.subset_adjoin (bM.mem_span y)
    have hy_fix :
        ∀ x ∈ Algebra.adjoin F t, (mulEq g).1 (x : ↥(unramifiedOutsideMaximalField F S)) = x :=
      fun x hx ↦ by
        induction hx using Algebra.adjoin_induction with
        | mem b hb => exact hfix_sub b.1 ⟨b, hb, rfl⟩
        | algebraMap c => exact (mulEq g).1.commutes c
        | add a b _ _ ha hb =>
          change (mulEq g).1 ((a : ↥(unramifiedOutsideMaximalField F S)) + (b :
              ↥(unramifiedOutsideMaximalField F S))) =
            (a : ↥(unramifiedOutsideMaximalField F S)) + (b : ↥(unramifiedOutsideMaximalField F S))
          rw [map_add, ha, hb]
        | mul a b _ _ ha hb =>
          change (mulEq g).1 ((a : ↥(unramifiedOutsideMaximalField F S)) * (b :
              ↥(unramifiedOutsideMaximalField F S))) =
            (a : ↥(unramifiedOutsideMaximalField F S)) * (b : ↥(unramifiedOutsideMaximalField F S))
          rw [map_mul, ha, hb]
    exact hy_fix y hy_alg
  have h_inst34 : T2Space (unramifiedOutsideGaloisGroup F S) := krullTopology_t2
  have h_inst35 : T2Space W.toSubgroup := inferInstance
  exact
    { toMulEquiv := mulEq
      continuous_toFun := hcont
      continuous_invFun :=
        (Continuous.homeoOfEquivCompactToT2 (f := mulEq.toEquiv) hcont).symm.continuous }

/-- Identification of the maximal $S_E$-ramified extension and Galois group of an open subfield
$E = F_S^W$ with $(F_S, W)$. -/
theorem exists_openSubfield_sClosureEquiv {F E : Type} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] {S : Set (HeightOneSpectrum (𝓞 F))}
    (W : OpenSubgroup (unramifiedOutsideGaloisGroup F S))
    (jE : E →ₐ[F] ↥(unramifiedOutsideMaximalField F S))
    (hE_fix : ∀ g : unramifiedOutsideGaloisGroup F S, g ∈ W ↔ ∀ x : E, g (jE x) = jE x) :
    ∃ (eClos : ↥(unramifiedOutsideMaximalField E (primesAbovePullback (E := E) S)) ≃+*
        ↥(unramifiedOutsideMaximalField F S))
      (eGrp : unramifiedOutsideGaloisGroup E (primesAbovePullback (E := E) S) ≃ₜ* W.toSubgroup),
      (∀ x : E,
        eClos (algebraMap E (↥(unramifiedOutsideMaximalField E (primesAbovePullback (E :=
            E) S))) x) = jE x) ∧
      ∀ (g : unramifiedOutsideGaloisGroup E (primesAbovePullback (E := E) S))
        (z : ↥(unramifiedOutsideMaximalField E (primesAbovePullback (E := E) S))),
        (eGrp g).1 (eClos z) = eClos (g z) := by
  have aux : ∀ [Algebra E (AlgebraicClosure F)] [IsScalarTower F E (AlgebraicClosure F)],
      (∀ x : E, algebraMap E (AlgebraicClosure F) x =
        ((jE x : ↥(unramifiedOutsideMaximalField F S)) : AlgebraicClosure F)) →
      ∃ eAlg : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure F,
        ∀ x : E, eAlg (algebraMap E (AlgebraicClosure E) x) =
          ((jE x : ↥(unramifiedOutsideMaximalField F S)) : AlgebraicClosure F) := fun hjE ↦ by
    have h_inst36 : Algebra.IsAlgebraic E (AlgebraicClosure F) :=
      Algebra.IsAlgebraic.tower_top (K := F) E
    have h_inst37 : IsAlgClosure E (AlgebraicClosure F) := ⟨inferInstance, inferInstance⟩
    let eAlg : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure F :=
      IsAlgClosure.equiv E (AlgebraicClosure E) (AlgebraicClosure F)
    exact ⟨eAlg, fun x ↦ (eAlg.commutes x).trans (hjE x)⟩
  let jEBar : E →ₐ[F] AlgebraicClosure F := (unramifiedOutsideMaximalField F S).val.comp jE
  let algE : Algebra E (AlgebraicClosure F) := jEBar.toRingHom.toAlgebra
  have hT : @IsScalarTower F E (AlgebraicClosure F) _ algE.toSMul _ :=
    @IsScalarTower.of_algebraMap_eq F E (AlgebraicClosure F) _ _ _ _ algE _ fun c ↦
      (jEBar.commutes c).symm
  obtain ⟨eAlg, heAlg_base⟩ := @aux algE hT fun _ ↦ rfl
  have hmem_iff := @mem_unramifiedOutside_openSubfield_iff F E _ _ _ _ _ S W jE algE
    (fun _ ↦ rfl) hE_fix eAlg heAlg_base
  let eClos : ↥(unramifiedOutsideMaximalField E (primesAbovePullback (E := E) S)) ≃+*
      ↥(unramifiedOutsideMaximalField F S) :=
    { toFun := fun z ↦ ⟨eAlg z.1, (hmem_iff z.1).mp z.2⟩
      invFun := fun y ↦ ⟨eAlg.symm y.1, (hmem_iff (eAlg.symm y.1)).mpr (by
        rw [eAlg.apply_symm_apply]
        exact y.2)⟩
      left_inv := fun z ↦ Subtype.ext (eAlg.symm_apply_apply z.1)
      right_inv := fun y ↦ Subtype.ext (eAlg.apply_symm_apply y.1)
      map_mul' := fun z₁ z₂ ↦ Subtype.ext (eAlg.map_mul z₁.1 z₂.1)
      map_add' := fun z₁ z₂ ↦ Subtype.ext (eAlg.map_add z₁.1 z₂.1) }
  have heClos_base : ∀ x : E,
      eClos (algebraMap E (↥(unramifiedOutsideMaximalField E (primesAbovePullback (E := E) S))) x) =
          jE x :=
    fun x ↦ Subtype.ext (heAlg_base x)
  let eGrp := openSubgroupOutsideEquiv W jE hE_fix eClos heClos_base
  refine ⟨eClos, eGrp, heClos_base, fun g z ↦ ?_⟩
  change eClos (g (eClos.symm (eClos z))) = eClos (g z)
  rw [eClos.symm_apply_apply]

/-- **Odd-prime $\ell$-cohomological dimension bound for $S$-ramified Galois groups**:
for every odd prime $\ell \ne 2$, every number field $F$ in universe zero, and every set $S$ of
height-one prime ideals of $\mathcal{O}_F$ with $S_\ell \subseteq S$,
$\mathrm{cd}_\ell(G_{F, S}) \le 2$. -/
theorem cohomologicalDimensionAt_unramifiedOutsideGaloisGroup_le_two {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    (hℓ2 : ℓ ≠ 2) (F : Type) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (hSℓ : primesAboveSet F ℓ ⊆ S) :
    cohomologicalDimensionAt.{0} ℓ (unramifiedOutsideGaloisGroup F S) ≤ 2 := by
  let G := unramifiedOutsideGaloisGroup F S
  let χ := unramifiedOutsideCyclotomicChar ℓ F S hSℓ
  obtain ⟨P, hP⟩ := exists_isProPSylow ℓ G
  have h_inst38 : CompactSpace P := isCompact_iff_compactSpace.mp hP.isClosed.isCompact
  rw [hP.cohomologicalDimensionAt_eq]
  refine (hP.isProP.cohomologicalDimensionAt_le_iff_subsingleton_cohomFp 2).mpr ?_
  let toMod1 : ZModTwist χ 1 ≃+ ModPadicTateTwist χ 1 1 :=
    { toFun := fun z ↦ ⟨z.val⟩
      invFun := fun w ↦ ⟨w.val⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  let eTwist : ZModTwist χ 1 ≃+ SClosureRootsAdd F S (ℓ ^ 1) :=
    toMod1.trans (modPadicTateTwistEquivSClosureRoots F S hSℓ 1)
  have heTwist_smul : ∀ (g : G) (z : ZModTwist χ 1), eTwist (g • z) = g • eTwist z := fun g z ↦ by
    have hsmul : toMod1 (g • z) = g • toMod1 z :=
      ModPadicTateTwist.ext (by
        dsimp only [toMod1, AddEquiv.coe_mk, Equiv.coe_fn_mk]
        rw [ModPadicTateTwist.val_smul, ZModTwist.val_smul, charScalar_apply, zpow_one])
    dsimp only [eTwist, AddEquiv.trans_apply]
    rw [hsmul, modPadicTateTwistEquivSClosureRoots_smul]
  have hcard_roots : Nat.card (SClosureRootsAdd F S (ℓ ^ 1)) = ℓ := by
    have h_inst39 : NeZero (ℓ ^ 1) := ⟨pow_ne_zero 1 hℓ.out.ne_zero⟩
    calc Nat.card (SClosureRootsAdd F S (ℓ ^ 1))
        = Nat.card (ZModTwist χ 1) := (Nat.card_congr eTwist.toEquiv).symm
      _ = Nat.card (ZMod (ℓ ^ 1)) := Nat.card_congr (ZModTwist.equiv χ 1).toEquiv
      _ = ℓ := by rw [Nat.card_zmod, pow_one]
  have h_inst40 : Finite (SClosureRootsAdd F S (ℓ ^ 1)) :=
    Nat.finite_of_card_ne_zero (by
      rw [hcard_roots]
      exact hℓ.out.ne_zero)
  let χP : P →ₜ* ℤ_[ℓ]ˣ := χ.comp (ContinuousMonoidHom.subgroupSubtype P)
  have hP_triv : ∀ (p : P) (r : SClosureRootsAdd F S (ℓ ^ 1)), p • r = r := fun p r ↦ by
    obtain ⟨z, rfl⟩ := eTwist.surjective r
    change p.1 • eTwist z = eTwist z
    rw [← heTwist_smul p.1 z]
    apply congrArg eTwist
    have htrivP := congrArg ZModTwist.val (hP.isProP.smul_zModTwist_one_eq_self χP p ⟨z.val⟩)
    exact ZModTwist.ext (by
      rw [ZModTwist.val_smul, charScalar_apply] at htrivP ⊢
      exact htrivP)
  refine (subsingleton_continuousCohomology_iff_subsingleton_cohomFp_of_natCard_eq
    (SClosureRootsAdd F S (ℓ ^ 1)) hcard_roots hP_triv 3).mp ?_
  rw [← res_ofDiscreteModule (S := P)]
  refine subsingleton_of_forall_eq 0 fun y ↦ ?_
  obtain ⟨W₀, hPW₀, x₀, rfl⟩ := exists_openSubgroup_le_resLE_eq
    (ofDiscreteModule_isSmoothDiscrete ℤ G (SClosureRootsAdd F S (ℓ ^ 1))) hP.isClosed y
  let ζbar : AlgebraicClosure F := (primRootTower ℓ F 1).1
  have hζbar : IsPrimitiveRoot ζbar ℓ := by
    have h : IsPrimitiveRoot ζbar (ℓ ^ 1) := (primRootTower ℓ F 1).2
    rwa [pow_one] at h
  have hζ_mem : ζbar ∈ unramifiedOutsideMaximalField F S :=
    kummer_mem_unramifiedOutsideMaximalField hSℓ 1 1 (by
      rw [pow_one]
      simpa using hζbar.pow_eq_one)
  let ζS : ↥(unramifiedOutsideMaximalField F S) := ⟨ζbar, hζ_mem⟩
  let rζ : SClosureRootsAdd F S (ℓ ^ 1) :=
    ⟨rootsOfUnity.mkOfPowEq ζS (Subtype.ext (by
      rw [pow_one]
      simpa using hζbar.pow_eq_one))⟩
  have hstab_open : IsOpen (MulAction.stabilizer G ζS : Set G) := by
    have hint : IsIntegral F ζS := Algebra.IsIntegral.isIntegral (R := F) ζS
    convert hint.isLocallyConstant_apply.isOpen_fiber ζS using 1
    ext g
    exact MulAction.mem_stabilizer_iff
  let W : OpenSubgroup G := ⟨W₀.toSubgroup ⊓ MulAction.stabilizer G ζS, W₀.isOpen.inter hstab_open⟩
  have hPW : P ≤ W.toSubgroup := fun p hp ↦ ⟨hPW₀ hp, by
    change p ζS = ζS
    have hr := hP_triv ⟨p, hp⟩ rζ
    exact congrArg
      (fun r : SClosureRootsAdd F S (ℓ ^ 1) ↦
        ((r.toMul : (↥(unramifiedOutsideMaximalField F S))ˣ) :
            ↥(unramifiedOutsideMaximalField F S))) hr⟩
  have hres_comp :
      (resLE hPW (ofDiscreteModule ℤ G (SClosureRootsAdd F S (ℓ ^ 1))) 3).hom
        ((resLE (inf_le_left : W.toSubgroup ≤ W₀.toSubgroup)
          (ofDiscreteModule ℤ G (SClosureRootsAdd F S (ℓ ^ 1))) 3).hom x₀) =
        (resLE hPW₀ (ofDiscreteModule ℤ G (SClosureRootsAdd F S (ℓ ^ 1))) 3).hom x₀ := by
    have hcomp := resLE_comp_resLE hPW (inf_le_left : W.toSubgroup ≤ W₀.toSubgroup)
      (ofDiscreteModule ℤ G (SClosureRootsAdd F S (ℓ ^ 1))) 3
    exact ConcreteCategory.congr_hom hcomp x₀
  rw [← hres_comp]
  let E : IntermediateField F (↥(unramifiedOutsideMaximalField F S)) :=
      IntermediateField.fixedField W.toSubgroup
  have hE_fix : E.fixingSubgroup = W.toSubgroup :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨W.toSubgroup, W.isClosed⟩
  have h_inst41 : FiniteDimensional F E := by
    rw [← InfiniteGalois.isOpen_iff_finite, hE_fix]
    exact W.isOpen
  have h_inst42 : NumberField E := NumberField.of_module_finite F E
  have hζ_in_E : ζS ∈ E := (IntermediateField.mem_fixedField_iff _ _).mpr fun g hg ↦ hg.2
  let ζE : E := ⟨ζS, hζ_in_E⟩
  have hζE_prim : IsPrimitiveRoot ζE ℓ :=
    IsPrimitiveRoot.of_map_of_injective (h := hζbar)
      ((unramifiedOutsideMaximalField F S).val.comp E.val).injective
  have h2_lt_ℓ : 2 < ℓ := lt_of_le_of_ne hℓ.out.two_le hℓ2.symm
  have h_inst43 : IsTotallyComplex E := nrRealPlaces_eq_zero_iff.mp
    (InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt h2_lt_ℓ hζE_prim)
  obtain ⟨eClos, eGrp, -, heGrp_comm⟩ := exists_openSubfield_sClosureEquiv W E.val fun g ↦ by
    change g ∈ W.toSubgroup ↔ g ∈ E.fixingSubgroup
    rw [hE_fix]
  let eRoots : SClosureRootsAdd E (primesAbovePullback (E := E) S) (ℓ ^ 1) ≃+
      SClosureRootsAdd F S (ℓ ^ 1) :=
    { toFun := fun r ↦
        ⟨⟨Units.map eClos.toRingHom.toMonoidHom r.toMul.1,
          (mem_rootsOfUnity (ℓ ^ 1) _).mpr (by
            rw [← map_pow, (mem_rootsOfUnity (ℓ ^ 1) r.toMul.1).mp r.toMul.2, map_one])⟩⟩
      invFun := fun r ↦
        ⟨⟨Units.map eClos.symm.toRingHom.toMonoidHom r.toMul.1,
          (mem_rootsOfUnity (ℓ ^ 1) _).mpr (by
            rw [← map_pow, (mem_rootsOfUnity (ℓ ^ 1) r.toMul.1).mp r.toMul.2, map_one])⟩⟩
      left_inv := fun r ↦ SClosureRootsAdd.ext <| rootsOfUnity.coe_injective <|
        eClos.symm_apply_apply
          ((r.toMul : (↥(unramifiedOutsideMaximalField E (primesAbovePullback (E := E) S)))ˣ) : _)
      right_inv := fun r ↦ SClosureRootsAdd.ext <| rootsOfUnity.coe_injective <|
        eClos.apply_symm_apply ((r.toMul : (↥(unramifiedOutsideMaximalField F S))ˣ) : _)
      map_add' := fun r₁ r₂ ↦ SClosureRootsAdd.ext <| rootsOfUnity.coe_injective <|
        eClos.map_mul
          ((r₁.toMul : (↥(unramifiedOutsideMaximalField E (primesAbovePullback (E := E) S)))ˣ) : _)
          ((r₂.toMul : (↥(unramifiedOutsideMaximalField E (primesAbovePullback (E := E) S)))ˣ) :
              _) }
  let eRootsLin : SClosureRootsAdd E (primesAbovePullback (E := E) S) (ℓ ^ 1) ≃ₗ[ℤ]
      SClosureRootsAdd F S (ℓ ^ 1) :=
    eRoots.toLinearEquiv fun (c : ℤ) m ↦ map_zsmul eRoots c m
  have heRoots_smul : ∀ (g : unramifiedOutsideGaloisGroup E (primesAbovePullback (E := E) S))
      (r : SClosureRootsAdd E (primesAbovePullback (E := E) S) (ℓ ^ 1)),
      eRoots (g • r) = eGrp g • eRoots r := fun g r ↦
    SClosureRootsAdd.ext <| rootsOfUnity.coe_injective <|
      (heGrp_comm g ((r.toMul : (↥(unramifiedOutsideMaximalField E (primesAbovePullback (E :=
          E) S)))ˣ) : _)).symm
  have h_inst44 : CompactSpace W.toSubgroup := isCompact_iff_compactSpace.mp W.isClosed.isCompact
  have h_inst45 : Subsingleton (continuousCohomology 3
      (ofDiscreteModule ℤ (unramifiedOutsideGaloisGroup E (primesAbovePullback (E := E) S))
        (SClosureRootsAdd E (primesAbovePullback (E := E) S) (ℓ ^ 1)))) :=
    subsingleton_h3_modEll_of_totallyComplex hℓ2 (primesAboveSet_le_primesAbovePullback hSℓ)
  have hsubW_disc : Subsingleton (continuousCohomology 3
      (ofDiscreteModule ℤ W.toSubgroup (SClosureRootsAdd F S (ℓ ^ 1)))) :=
    subsingleton_continuousCohomology_ofDiscreteModule_of_continuousMulEquiv eGrp.symm
      eRootsLin (fun w r ↦ by
        change eRoots (eGrp.symm w • r) = w • eRoots r
        rw [heRoots_smul, eGrp.apply_symm_apply]) 3
  have hsubW : Subsingleton (continuousCohomology 3
      (TopRep.res (W.toSubgroup.subtype : W.toSubgroup →* G)
        (ofDiscreteModule ℤ G (SClosureRootsAdd F S (ℓ ^ 1))))) := by
    rw [res_ofDiscreteModule]
    exact hsubW_disc
  have hxW0 : (resLE (inf_le_left : W.toSubgroup ≤ W₀.toSubgroup)
      (ofDiscreteModule ℤ G (SClosureRootsAdd F S (ℓ ^ 1))) 3).hom x₀ = 0 :=
    hsubW.elim _ 0
  rw [hxW0, map_zero]

end CohomologicalDimensionBound

/-! ### 2. Universe-Polymorphic Twisted $H^2$ Reduction Surjectivity -/

section TwistedReductionSurjectivity

private def zpowChar {ℓ : ℕ} [Fact ℓ.Prime] {G : Type*} [Group G] [TopologicalSpace G]
    (χ : G →ₜ* ℤ_[ℓ]ˣ) (i : ℤ) : G →ₜ* ℤ_[ℓ]ˣ where
  toFun g := χ g ^ i
  map_one' := by rw [map_one, one_zpow]
  map_mul' g h := by rw [map_mul, (Commute.all (χ g) (χ h)).mul_zpow]
  continuous_toFun := (continuous_zpow i).comp χ.continuous

private theorem surjective_castHom_h2_typeZero {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2)
    (F₀ : Type) [Field F₀] [NumberField F₀] (S₀ : Set (HeightOneSpectrum (𝓞 F₀)))
    (hS₀ℓ : primesAboveSet F₀ ℓ ⊆ S₀) (n : ℕ) (i : ℤ) :
    Function.Surjective
      (explicitCoeff2 (unramifiedOutsideGaloisGroup F₀ S₀)
        (ModPadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F₀ S₀ hS₀ℓ) (n + 1) i)
        (ModPadicTateTwist.castHom (unramifiedOutsideCyclotomicChar ℓ F₀ S₀ hS₀ℓ) i
          (Nat.le_succ n))
        continuous_of_discreteTopology) := by
  let G₀ := unramifiedOutsideGaloisGroup F₀ S₀
  let χ₀ := unramifiedOutsideCyclotomicChar ℓ F₀ S₀ hS₀ℓ
  have hcd := cohomologicalDimensionAt_unramifiedOutsideGaloisGroup_le_two hℓ2 F₀ S₀ hS₀ℓ
  have hsurjZ := ZModTwist.surjective_explicitCoeff2_reduce_of_cohomologicalDimensionAt_le_two
    (zpowChar χ₀ i) hcd (Nat.le_succ n)
  let toM (m : ℕ) : ZModTwist (zpowChar χ₀ i) m →+[G₀] ModPadicTateTwist χ₀ m i :=
    { toFun := fun z ↦ ⟨z.val⟩
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun g z ↦ ModPadicTateTwist.ext <| by
        rw [ModPadicTateTwist.val_smul, ZModTwist.val_smul, charScalar_apply]
        rfl }
  let fromM (m : ℕ) : ModPadicTateTwist χ₀ m i →+[G₀] ZModTwist (zpowChar χ₀ i) m :=
    { toFun := fun w ↦ ⟨w.val⟩
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun g w ↦ ZModTwist.ext <| by
        rw [ZModTwist.val_smul, ModPadicTateTwist.val_smul, charScalar_apply]
        rfl }
  intro y
  obtain ⟨zTop, hzTop⟩ := hsurjZ
    (explicitCoeff2 G₀ (ModPadicTateTwist χ₀ n i) (fromM n) continuous_of_discreteTopology y)
  refine ⟨explicitCoeff2 G₀ (ZModTwist (zpowChar χ₀ i) (n + 1)) (toM (n + 1))
    continuous_of_discreteTopology zTop, ?_⟩
  have hcomm : explicitCoeff2 G₀ (ModPadicTateTwist χ₀ (n + 1) i)
      (ModPadicTateTwist.castHom χ₀ i (Nat.le_succ n)) continuous_of_discreteTopology
      (explicitCoeff2 G₀ (ZModTwist (zpowChar χ₀ i) (n + 1)) (toM (n + 1))
        continuous_of_discreteTopology zTop) =
      explicitCoeff2 G₀ (ZModTwist (zpowChar χ₀ i) n) (toM n) continuous_of_discreteTopology
        (explicitCoeff2 G₀ (ZModTwist (zpowChar χ₀ i) (n + 1))
          (ZModTwist.reduce (zpowChar χ₀ i) (Nat.le_succ n))
          continuous_of_discreteTopology zTop) := by
    rw [explicitCoeff2_eq_explicitMap2, explicitCoeff2_eq_explicitMap2,
      explicitCoeff2_eq_explicitMap2, explicitCoeff2_eq_explicitMap2]
    have hl := (explicitMap2_comp G₀ (ZModTwist (zpowChar χ₀ i) (n + 1)) G₀
      (ModPadicTateTwist χ₀ (n + 1) i) (ContinuousMonoidHom.id G₀) (toM (n + 1)).toAddMonoidHom
      continuous_of_discreteTopology (fun g m ↦ (toM (n + 1)).map_smul g m) G₀
      (ModPadicTateTwist χ₀ n i) (ContinuousMonoidHom.id G₀)
      (ModPadicTateTwist.castHom χ₀ i (Nat.le_succ n)).toAddMonoidHom
      continuous_of_discreteTopology
      (fun g m ↦ (ModPadicTateTwist.castHom χ₀ i (Nat.le_succ n)).map_smul g m)).symm
    have hr := (explicitMap2_comp G₀ (ZModTwist (zpowChar χ₀ i) (n + 1)) G₀
      (ZModTwist (zpowChar χ₀ i) n) (ContinuousMonoidHom.id G₀)
      (ZModTwist.reduce (zpowChar χ₀ i) (Nat.le_succ n)).toAddMonoidHom
      continuous_of_discreteTopology
      (fun g m ↦ (ZModTwist.reduce (zpowChar χ₀ i) (Nat.le_succ n)).map_smul g m) G₀
      (ModPadicTateTwist χ₀ n i) (ContinuousMonoidHom.id G₀) (toM n).toAddMonoidHom
      continuous_of_discreteTopology (fun g m ↦ (toM n).map_smul g m)).symm
    exact DFunLike.congr_fun
      (hl.trans ((explicitMap2_congr_of_eq G₀ (ZModTwist (zpowChar χ₀ i) (n + 1)) G₀
        (ModPadicTateTwist χ₀ n i) _ _
        ((ModPadicTateTwist.castHom χ₀ i (Nat.le_succ n)).toAddMonoidHom.comp
          (toM (n + 1)).toAddMonoidHom)
        ((toM n).toAddMonoidHom.comp
          (ZModTwist.reduce (zpowChar χ₀ i) (Nat.le_succ n)).toAddMonoidHom)
        (ContinuousMonoidHom.ext fun _ ↦ rfl)
        (AddMonoidHom.ext fun z ↦ ModPadicTateTwist.ext (by simp [toM]))).trans hr.symm)) zTop
  have hinv : explicitCoeff2 G₀ (ZModTwist (zpowChar χ₀ i) n) (toM n)
      continuous_of_discreteTopology
      (explicitCoeff2 G₀ (ModPadicTateTwist χ₀ n i) (fromM n)
        continuous_of_discreteTopology y) = y := by
    rw [explicitCoeff2_eq_explicitMap2, explicitCoeff2_eq_explicitMap2]
    have hc := (explicitMap2_comp G₀ (ModPadicTateTwist χ₀ n i) G₀
      (ZModTwist (zpowChar χ₀ i) n) (ContinuousMonoidHom.id G₀) (fromM n).toAddMonoidHom
      continuous_of_discreteTopology (fun g m ↦ (fromM n).map_smul g m) G₀
      (ModPadicTateTwist χ₀ n i) (ContinuousMonoidHom.id G₀) (toM n).toAddMonoidHom
      continuous_of_discreteTopology (fun g m ↦ (toM n).map_smul g m)).symm
    exact DFunLike.congr_fun
      (hc.trans ((explicitMap2_congr_of_eq G₀ (ModPadicTateTwist χ₀ n i) G₀
        (ModPadicTateTwist χ₀ n i) _ (ContinuousMonoidHom.id G₀) _ (AddMonoidHom.id _)
        (hq := continuous_id) (hψ := fun _ _ ↦ rfl)
        (ContinuousMonoidHom.ext fun _ ↦ rfl) (AddMonoidHom.ext fun _ ↦ rfl)).trans
        (explicitMap2_id G₀ (ModPadicTateTwist χ₀ n i)))) y
  exact hcomm.trans
    ((congrArg (explicitCoeff2 G₀ (ZModTwist (zpowChar χ₀ i) n) (toM n)
      continuous_of_discreteTopology) hzTop).trans hinv)

private theorem formallyUnramified_of_bijective {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (hbij : Function.Bijective (algebraMap R S)) :
    Algebra.FormallyUnramified R S :=
  Algebra.FormallyUnramified.of_equiv (AlgEquiv.ofBijective (Algebra.ofId R S) hbij)

private theorem isUnramifiedIn_congr_ringEquiv_pair {F₁ E₁ F₂ E₂ : Type*}
    [Field F₁] [Field E₁] [Algebra F₁ E₁] [Field F₂] [Field E₂] [Algebra F₂ E₂]
    (eF : F₁ ≃+* F₂) (eE : E₁ ≃+* E₂)
    (he : ∀ c : F₁, eE (algebraMap F₁ E₁ c) = algebraMap F₂ E₂ (eF c))
    {v₂ : Ideal (𝓞 F₂)}
    (hur₁ : Algebra.IsUnramifiedIn (𝓞 E₁) (v₂.comap (RingOfIntegers.mapRingEquiv eF).toRingHom)) :
    Algebra.IsUnramifiedIn (𝓞 E₂) v₂ := by
  let eIntF : 𝓞 F₁ ≃+* 𝓞 F₂ := RingOfIntegers.mapRingEquiv eF
  let eIntE : 𝓞 E₁ ≃+* 𝓞 E₂ := RingOfIntegers.mapRingEquiv eE
  have aux : ∀ [Algebra (𝓞 F₁) (𝓞 E₂)] [Algebra (𝓞 F₂) (𝓞 F₁)],
      (∀ r : 𝓞 F₁, algebraMap (𝓞 F₁) (𝓞 E₂) r = algebraMap (𝓞 F₂) (𝓞 E₂) (eIntF r)) →
      (∀ r₂ : 𝓞 F₂, algebraMap (𝓞 F₂) (𝓞 F₁) r₂ = eIntF.symm r₂) →
      Algebra.IsUnramifiedIn (𝓞 E₂) v₂ := fun h12 h21 ↦ by
    let eAlg : 𝓞 E₁ ≃ₐ[𝓞 F₁] 𝓞 E₂ :=
      AlgEquiv.ofRingEquiv (f := eIntE) fun r ↦
        (RingOfIntegers.ext (he (r : F₁))).trans (h12 r).symm
    have hbij21 : Function.Bijective (algebraMap (𝓞 F₂) (𝓞 F₁)) := by
      have heq : (algebraMap (𝓞 F₂) (𝓞 F₁) : 𝓞 F₂ → 𝓞 F₁) = eIntF.symm := funext h21
      rw [heq]
      exact eIntF.symm.bijective
    have h_inst46 : Algebra.FormallyUnramified (𝓞 F₂) (𝓞 F₁) :=
      formallyUnramified_of_bijective hbij21
    intro Q₂ hQ₂p hQ₂l
    have h_inst47 : Q₂.IsPrime := hQ₂p
    let Q₁ : Ideal (𝓞 E₁) := Q₂.comap eIntE.toRingHom
    have hQ₁p : Q₁.IsPrime := hQ₂p.comap _
    have h_inst48 : Q₁.IsPrime := hQ₁p
    have hQ₁l : Q₁.LiesOver (v₂.comap eIntF.toRingHom) := ⟨by
      ext r
      simp only [Q₁, Ideal.mem_comap]
      have hcomm : eIntE.toRingHom (algebraMap (𝓞 F₁) (𝓞 E₁) r) =
          algebraMap (𝓞 F₂) (𝓞 E₂) (eIntF r) :=
        RingOfIntegers.ext (he (r : F₁))
      have hv : eIntF r ∈ v₂ ↔ algebraMap (𝓞 F₂) (𝓞 E₂) (eIntF r) ∈ Q₂ := by
        rw [hQ₂l.over, Ideal.under_def, Ideal.mem_comap]
      exact hv.trans (by rw [hcomm])⟩
    have hurQ₁ : Algebra.IsUnramifiedAt (𝓞 F₁) Q₁ := hur₁ Q₁ hQ₁p hQ₁l
    have h_inst49 : Algebra.IsUnramifiedAt (𝓞 F₁) Q₂ :=
      (AlgEquiv.isUnramifiedAt_iff_of_eq_comap eAlg (q := Q₂) (p := Q₁) rfl).mp hurQ₁
    have h_inst50 : IsScalarTower (𝓞 F₂) (𝓞 F₁) (Localization.AtPrime Q₂) :=
      IsScalarTower.of_algebraMap_eq fun r₂ ↦ by
        rw [IsScalarTower.algebraMap_apply (𝓞 F₁) (𝓞 E₂) (Localization.AtPrime Q₂),
          IsScalarTower.algebraMap_apply (𝓞 F₂) (𝓞 E₂) (Localization.AtPrime Q₂),
          h21 r₂, h12 (eIntF.symm r₂), eIntF.apply_symm_apply]
    exact Algebra.FormallyUnramified.comp (𝓞 F₂) (𝓞 F₁) (Localization.AtPrime Q₂)
  let alg12 : Algebra (𝓞 F₁) (𝓞 E₂) :=
    ((algebraMap (𝓞 F₂) (𝓞 E₂)).comp eIntF.toRingHom).toAlgebra
  let alg21 : Algebra (𝓞 F₂) (𝓞 F₁) := eIntF.symm.toRingHom.toAlgebra
  exact @aux alg12 alg21 (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Pullback of a height-one prime ideal along a ring equivalence of number fields. -/
@[expose]
def comapPlaceOfRingEquiv {K L : Type*} [Field K] [Field L]
    (e : K ≃+* L) (w : HeightOneSpectrum (𝓞 L)) : HeightOneSpectrum (𝓞 K) where
  asIdeal := w.asIdeal.comap (RingOfIntegers.mapRingEquiv e).toRingHom
  isPrime := w.isPrime.comap _
  ne_bot := fun hbot ↦ w.ne_bot <| Ideal.ext fun s ↦ by
    refine ⟨fun hs ↦ ?_, fun hs ↦ (Ideal.mem_bot.mp hs).symm ▸ w.asIdeal.zero_mem⟩
    have hpre : (RingOfIntegers.mapRingEquiv e).symm s ∈ (⊥ : Ideal (𝓞 K)) := by
      rw [← hbot, Ideal.mem_comap]
      change (RingOfIntegers.mapRingEquiv e)
        ((RingOfIntegers.mapRingEquiv e).symm s) ∈ w.asIdeal
      rwa [(RingOfIntegers.mapRingEquiv e).apply_symm_apply]
    have h0 := Ideal.mem_bot.mp hpre
    calc s = (RingOfIntegers.mapRingEquiv e) ((RingOfIntegers.mapRingEquiv e).symm s) :=
          ((RingOfIntegers.mapRingEquiv e).apply_symm_apply s).symm
      _ = 0 := by rw [h0, map_zero]

/-- Transport of membership in `unramifiedOutsideMaximalField` along a compatible pair of ring
equivalences of number fields and algebraic closures. -/
theorem mem_unramifiedOutside_ringEquiv {F₁ F₂ : Type*} [Field F₁] [NumberField F₁]
    [Field F₂] [NumberField F₂] (eF : F₁ ≃+* F₂)
    (eBar : AlgebraicClosure F₁ ≃+* AlgebraicClosure F₂)
    (heBar : ∀ c : F₁, eBar (algebraMap F₁ (AlgebraicClosure F₁) c) =
      algebraMap F₂ (AlgebraicClosure F₂) (eF c))
    {S₁ : Set (HeightOneSpectrum (𝓞 F₁))} {S₂ : Set (HeightOneSpectrum (𝓞 F₂))}
    (hS : ∀ v₂ : HeightOneSpectrum (𝓞 F₂), v₂ ∈ S₂ ↔ comapPlaceOfRingEquiv eF v₂ ∈ S₁)
    {z : AlgebraicClosure F₁} (hz : z ∈ unramifiedOutsideMaximalField F₁ S₁) :
    eBar z ∈ unramifiedOutsideMaximalField F₂ S₂ := by
  obtain ⟨M₁, ⟨hfin₁, hgal₁, hur₁⟩, hz₁, -⟩ :=
    exists_galois_unramifiedOutside_pair hz (unramifiedOutsideMaximalField F₁ S₁).one_mem
  have h_inst51 : FiniteDimensional F₁ M₁ := hfin₁
  have h_inst52 : IsGalois F₁ M₁ := hgal₁
  have h_inst53 : NumberField M₁ := NumberField.of_module_finite F₁ M₁
  let M₂ : IntermediateField F₂ (AlgebraicClosure F₂) :=
    (M₁.toSubfield.map eBar.toRingHom).toIntermediateField fun c ↦
      ⟨algebraMap F₁ (AlgebraicClosure F₁) (eF.symm c), M₁.algebraMap_mem _,
        (heBar (eF.symm c)).trans (congrArg _ (eF.apply_symm_apply c))⟩
  let eM : M₁ ≃+* M₂ :=
    { toFun := fun x ↦ ⟨eBar x.1, x.1, x.2, rfl⟩
      invFun := fun y ↦ ⟨eBar.symm y.1, by
        obtain ⟨x, hx, hxy⟩ := y.2
        have hxy' : eBar x = y.1 := hxy
        rwa [← hxy', eBar.symm_apply_apply]⟩
      left_inv := fun x ↦ Subtype.ext (eBar.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (eBar.apply_symm_apply y.1)
      map_mul' := fun x₁ x₂ ↦ Subtype.ext (eBar.map_mul x₁.1 x₂.1)
      map_add' := fun x₁ x₂ ↦ Subtype.ext (eBar.map_add x₁.1 x₂.1) }
  have h_inst54 : FiniteDimensional ℚ M₁ := Module.Finite.trans F₁ M₁
  let eMQ : M₁ ≃ₐ[ℚ] M₂ :=
    { eM with
      commutes' := fun q ↦ Subtype.ext <| by
        change eBar (algebraMap ℚ (AlgebraicClosure F₁) q) = algebraMap ℚ (AlgebraicClosure F₂) q
        simp }
  have h_inst55 : FiniteDimensional ℚ M₂ := Module.Finite.equiv eMQ.toLinearEquiv
  have hfin₂ : FiniteDimensional F₂ M₂ := FiniteDimensional.right ℚ F₂ M₂
  have h_inst56 : NumberField M₂ := NumberField.of_module_finite F₂ M₂
  have hnorm₁ : M₁.fixingSubgroup.Normal := (InfiniteGalois.normal_iff_isGalois M₁).mpr hgal₁
  have hfix₁_eq : IntermediateField.fixedField M₁.fixingSubgroup = M₁ :=
    InfiniteGalois.fixedField_fixingSubgroup M₁
  have hstab₁ : ∀ (α : Gal(AlgebraicClosure F₁/F₁)) {x : AlgebraicClosure F₁},
      x ∈ M₁ → α x ∈ M₁ := fun α {x} hx ↦ by
    rw [← hfix₁_eq, IntermediateField.mem_fixedField_iff]
    intro γ hγ
    have hconj : α⁻¹ * γ * α ∈ M₁.fixingSubgroup := by
      simpa [mul_assoc] using hnorm₁.conj_mem γ hγ α⁻¹
    have h1 : (α⁻¹ * γ * α) x = x := hconj ⟨x, hx⟩
    have h2 := congrArg α h1
    simpa [AlgEquiv.mul_apply] using h2
  have hnorm₂ : M₂.fixingSubgroup.Normal := by
    refine ⟨fun σ hσ τ ⟨y, hy⟩ ↦ ?_⟩
    obtain ⟨x, hx, rfl⟩ := hy
    let τ₁ : Gal(AlgebraicClosure F₁/F₁) :=
      { eBar.trans (τ⁻¹.toRingEquiv.trans eBar.symm) with
        commutes' := fun c ↦ by
          change eBar.symm (τ⁻¹ (eBar (algebraMap F₁ (AlgebraicClosure F₁) c))) = _
          rw [heBar c, τ⁻¹.commutes (eF c), ← heBar c, eBar.symm_apply_apply] }
    have hmem₂ : τ⁻¹ (eBar x) ∈ M₂ := ⟨τ₁ x, hstab₁ τ₁ hx, by simp [τ₁]⟩
    have h1 : σ (τ⁻¹ (eBar x)) = τ⁻¹ (eBar x) := hσ ⟨τ⁻¹ (eBar x), hmem₂⟩
    change τ (σ (τ⁻¹ (eBar x))) = eBar x
    rw [h1]
    exact τ.apply_symm_apply (eBar x)
  have hgal₂ : IsGalois F₂ M₂ := (InfiniteGalois.normal_iff_isGalois M₂).mp hnorm₂
  have hur₂ : ∀ v₂ : HeightOneSpectrum (𝓞 F₂), v₂ ∉ S₂ →
      Algebra.IsUnramifiedIn (𝓞 M₂) v₂.asIdeal := fun v₂ hv₂ ↦
    isUnramifiedIn_congr_ringEquiv_pair eF eM
      (fun c ↦ Subtype.ext (heBar c))
      (hur₁ (comapPlaceOfRingEquiv eF v₂) (mt (hS v₂).mpr hv₂))
  have hM₂_le : M₂ ≤ unramifiedOutsideMaximalField F₂ S₂ := by
    rw [unramifiedOutsideMaximalField_def F₂]
    exact le_sSup ⟨hfin₂, hgal₂, hur₂⟩
  exact hM₂_le ⟨z, hz₁, rfl⟩

/-- Compatibility of `localCyclotomicCharacter` under a ring equivalence of algebraic closures. -/
theorem localCyclotomicCharacter_congr_ringEquiv {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    {F₁ F₂ : Type*} [Field F₁] [CharZero F₁] [Field F₂] [CharZero F₂]
    (eBar : AlgebraicClosure F₁ ≃+* AlgebraicClosure F₂)
    (σ₁ : Field.absoluteGaloisGroup F₁) (σ₂ : Field.absoluteGaloisGroup F₂)
    (hcomm : ∀ z : AlgebraicClosure F₁, eBar ((galAut σ₁) z) = (galAut σ₂) (eBar z)) :
    localCyclotomicCharacter ℓ F₂ σ₂ = localCyclotomicCharacter ℓ F₁ σ₁ := by
  apply Units.ext
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  have h_inst57 : NeZero (ℓ ^ n) := ⟨pow_ne_zero n hℓ.out.ne_zero⟩
  let ζ₁ : AlgebraicClosure F₁ := (primRootTower ℓ F₁ n).1
  have hζ₁ : IsPrimitiveRoot ζ₁ (ℓ ^ n) := (primRootTower ℓ F₁ n).2
  let ζ₂ : AlgebraicClosure F₂ := eBar ζ₁
  have hζ₂ : IsPrimitiveRoot ζ₂ (ℓ ^ n) := hζ₁.map_of_injective eBar.injective
  let c₁ : ZMod (ℓ ^ n) := (((localCyclotomicCharacter ℓ F₁ σ₁ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]).toZModPow n)
  let c₂ : ZMod (ℓ ^ n) := (((localCyclotomicCharacter ℓ F₂ σ₂ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]).toZModPow n)
  have h1 : (galAut σ₂) ζ₂ = ζ₂ ^ c₁.val := by
    change (galAut σ₂) (eBar ζ₁) = (eBar ζ₁) ^ c₁.val
    rw [← hcomm ζ₁, apply_primRootTower ℓ n σ₁, map_pow]
  have h2 : (galAut σ₂) ζ₂ = ζ₂ ^ c₂.val := by
    dsimp only [c₂]
    rw [localCyclotomicCharacter_apply]
    exact cyclotomicCharacter.spec ℓ (galAut σ₂).toRingEquiv ζ₂ hζ₂.pow_eq_one
  exact ZMod.val_injective _ (hζ₂.pow_inj (ZMod.val_lt c₂) (ZMod.val_lt c₁) (h2.symm.trans h1))

private def algClosureEquivOfRingEquiv {K L : Type*} [Field K] [Field L] (eF : K ≃+* L) :
    {eBar : AlgebraicClosure K ≃+* AlgebraicClosure L //
      ∀ c : K, eBar (algebraMap K (AlgebraicClosure K) c) =
        algebraMap L (AlgebraicClosure L) (eF c)} := by
  have aux : ∀ [Algebra K L],
      Function.Surjective (algebraMap K L) →
      (∀ c : K, algebraMap K L c = eF c) →
      {eBar : AlgebraicClosure K ≃+* AlgebraicClosure L //
        ∀ c : K, eBar (algebraMap K (AlgebraicClosure K) c) =
          algebraMap L (AlgebraicClosure L) (eF c)} := fun hsurj hc ↦ by
    have h_inst58 : Algebra.IsAlgebraic K L :=
      ⟨fun x ↦ by
        obtain ⟨c, rfl⟩ := hsurj x
        exact isAlgebraic_algebraMap c⟩
    have h_inst59 : Algebra.IsAlgebraic K (AlgebraicClosure L) :=
      Algebra.IsAlgebraic.trans K L (AlgebraicClosure L)
    have h_inst60 : IsAlgClosure K (AlgebraicClosure L) := ⟨inferInstance, inferInstance⟩
    let eAlg : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure L :=
      IsAlgClosure.equiv K (AlgebraicClosure K) (AlgebraicClosure L)
    refine ⟨eAlg.toRingEquiv, fun c ↦ ?_⟩
    exact (eAlg.commutes c).trans
      ((IsScalarTower.algebraMap_apply K L (AlgebraicClosure L) c).trans
        (congrArg (algebraMap L (AlgebraicClosure L)) (hc c)))
  let algKL : Algebra K L := eF.toRingHom.toAlgebra
  exact @aux algKL eF.surjective fun _ ↦ rfl

/-- Existence of a universe-zero number-field model $(F_0, S_0)$ together with a continuous
character-preserving isomorphism $G_{F_0, S_0} \simeq_{\mathrm{top}} G_{F, S}$ and compatible
field and algebraic-closure equivalences. -/
theorem exists_shrink_unramifiedOutsideEquiv {ℓ : ℕ} [Fact ℓ.Prime]
    (F : Type u) [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
    (hSℓ : primesAboveSet F ℓ ⊆ S) :
    ∃ (F₀ : Type) (_ : Field F₀) (_ : NumberField F₀) (eF : F₀ ≃+* F)
      (eBar : AlgebraicClosure F₀ ≃+* AlgebraicClosure F)
      (S₀ : Set (HeightOneSpectrum (𝓞 F₀))) (hS₀ℓ : primesAboveSet F₀ ℓ ⊆ S₀)
      (eG : unramifiedOutsideGaloisGroup F₀ S₀ ≃ₜ* unramifiedOutsideGaloisGroup F S),
      (∀ c : F₀, eBar (algebraMap F₀ (AlgebraicClosure F₀) c) =
        algebraMap F (AlgebraicClosure F) (eF c)) ∧
      (∀ v₀ : HeightOneSpectrum (𝓞 F₀), v₀ ∈ S₀ ↔ comapPlaceOfRingEquiv eF.symm v₀ ∈ S) ∧
      (∀ v : HeightOneSpectrum (𝓞 F), v ∈ S ↔ comapPlaceOfRingEquiv eF v ∈ S₀) ∧
      (∀ σ₀ : Field.absoluteGaloisGroup F₀,
        ∃ σ : Field.absoluteGaloisGroup F,
          (∀ z : AlgebraicClosure F₀, eBar ((galAut σ₀) z) = (galAut σ) (eBar z)) ∧
          unramifiedOutsideMk F S σ = eG (unramifiedOutsideMk F₀ S₀ σ₀)) ∧
      (∀ g₀ : unramifiedOutsideGaloisGroup F₀ S₀,
        unramifiedOutsideCyclotomicChar ℓ F S hSℓ (eG g₀) =
          unramifiedOutsideCyclotomicChar ℓ F₀ S₀ hS₀ℓ g₀) := by
  have h_inst61 : Small.{0} F := small_of_injective (Module.finBasis ℚ F).repr.injective
  let F₀ : Type := Shrink.{0} F
  let eFAlg : F₀ ≃ₐ[ℚ] F := Shrink.algEquiv ℚ F
  let eF : F₀ ≃+* F := eFAlg.toRingEquiv
  have h_inst62 : FiniteDimensional ℚ F₀ := Module.Finite.equiv eFAlg.symm.toLinearEquiv
  have h_inst63 : CharZero F₀ :=
    ⟨fun a b hab ↦ Nat.cast_injective (R := F) <| by
      rw [← map_natCast eF.toRingHom a, ← map_natCast eF.toRingHom b, hab]⟩
  have h_inst64 : NumberField F₀ := {}
  let ⟨eBar, heBar⟩ := algClosureEquivOfRingEquiv eF
  have heBar_symm : ∀ c : F, eBar.symm (algebraMap F (AlgebraicClosure F) c) =
      algebraMap F₀ (AlgebraicClosure F₀) (eF.symm c) := fun c ↦ by
    apply eBar.injective
    rw [eBar.apply_symm_apply, heBar, eF.apply_symm_apply]
  let S₀ : Set (HeightOneSpectrum (𝓞 F₀)) :=
    {v₀ : HeightOneSpectrum (𝓞 F₀) | comapPlaceOfRingEquiv eF.symm v₀ ∈ S}
  have hS_fwd : ∀ v : HeightOneSpectrum (𝓞 F),
      v ∈ S ↔ comapPlaceOfRingEquiv eF v ∈ S₀ := fun v ↦ by
    change v ∈ S ↔ comapPlaceOfRingEquiv eF.symm (comapPlaceOfRingEquiv eF v) ∈ S
    have hid : comapPlaceOfRingEquiv eF.symm (comapPlaceOfRingEquiv eF v) = v := by
      apply HeightOneSpectrum.ext
      ext r
      change (RingOfIntegers.mapRingEquiv eF)
        ((RingOfIntegers.mapRingEquiv eF.symm) r) ∈ v.asIdeal ↔ r ∈ v.asIdeal
      have hr : (RingOfIntegers.mapRingEquiv eF)
          ((RingOfIntegers.mapRingEquiv eF.symm) r) = r :=
        RingOfIntegers.ext (eF.apply_symm_apply r.1)
      rw [hr]
    rw [hid]
  have hS_bwd : ∀ v₀ : HeightOneSpectrum (𝓞 F₀),
      v₀ ∈ S₀ ↔ comapPlaceOfRingEquiv eF.symm v₀ ∈ S := fun _ ↦ Iff.rfl
  have hS₀ℓ : primesAboveSet F₀ ℓ ⊆ S₀ := fun v₀ hv₀ ↦ by
    refine hSℓ (mem_primesAboveSet_iff.mpr ?_)
    have hm := mem_primesAboveSet_iff.mp hv₀
    change (RingOfIntegers.mapRingEquiv eF.symm) (ℓ : 𝓞 F) ∈ v₀.asIdeal
    rwa [map_natCast]
  let eClos : ↥(unramifiedOutsideMaximalField F₀ S₀) ≃+* ↥(unramifiedOutsideMaximalField F S) :=
    { toFun := fun z ↦ ⟨eBar z.1, mem_unramifiedOutside_ringEquiv eF eBar heBar hS_fwd z.2⟩
      invFun := fun y ↦ ⟨eBar.symm y.1, mem_unramifiedOutside_ringEquiv eF.symm
        eBar.symm heBar_symm hS_bwd y.2⟩
      left_inv := fun z ↦ Subtype.ext (eBar.symm_apply_apply z.1)
      right_inv := fun y ↦ Subtype.ext (eBar.apply_symm_apply y.1)
      map_mul' := fun z₁ z₂ ↦ Subtype.ext (eBar.map_mul z₁.1 z₂.1)
      map_add' := fun z₁ z₂ ↦ Subtype.ext (eBar.map_add z₁.1 z₂.1) }
  let G₀ := unramifiedOutsideGaloisGroup F₀ S₀
  let G := unramifiedOutsideGaloisGroup F S
  let mulEq : G₀ ≃* G :=
    { toFun := fun g₀ ↦
        { eClos.symm.trans (g₀.toRingEquiv.trans eClos) with
          commutes' := fun c ↦ by
            change eClos (g₀ (eClos.symm (algebraMap F (↥(unramifiedOutsideMaximalField F S)) c))) =
              algebraMap F (↥(unramifiedOutsideMaximalField F S)) c
            have hc0 : eClos.symm (algebraMap F (↥(unramifiedOutsideMaximalField F S)) c) =
                algebraMap F₀ (↥(unramifiedOutsideMaximalField F₀ S₀)) (eF.symm c) :=
              Subtype.ext (heBar_symm c)
            rw [hc0, g₀.commutes (eF.symm c)]
            exact Subtype.ext ((heBar (eF.symm c)).trans (congrArg _ (eF.apply_symm_apply c))) }
      invFun := fun g ↦
        { eClos.trans (g.toRingEquiv.trans eClos.symm) with
          commutes' := fun c₀ ↦ by
            change eClos.symm (g (eClos (algebraMap F₀ (↥(unramifiedOutsideMaximalField F₀ S₀))
                c₀))) =
              algebraMap F₀ (↥(unramifiedOutsideMaximalField F₀ S₀)) c₀
            have hc : eClos (algebraMap F₀ (↥(unramifiedOutsideMaximalField F₀ S₀)) c₀) =
                algebraMap F (↥(unramifiedOutsideMaximalField F S)) (eF c₀) :=
              Subtype.ext (heBar c₀)
            rw [hc, g.commutes (eF c₀)]
            exact Subtype.ext ((heBar_symm (eF c₀)).trans (congrArg _ (eF.symm_apply_apply c₀))) }
      left_inv := fun g₀ ↦ AlgEquiv.ext fun z ↦ Subtype.ext <| by
        change eBar.symm (eBar (g₀ ⟨eBar.symm (eBar z.1), _⟩).1) = (g₀ z).1
        rw [eBar.symm_apply_apply]
        exact congrArg (fun u : ↥(unramifiedOutsideMaximalField F₀ S₀) ↦ (g₀ u).1)
          (Subtype.ext (eBar.symm_apply_apply z.1))
      right_inv := fun g ↦ AlgEquiv.ext fun y ↦ Subtype.ext <| by
        change eBar (eBar.symm (g ⟨eBar (eBar.symm y.1), _⟩).1) = (g y).1
        rw [eBar.apply_symm_apply]
        exact congrArg (fun u : ↥(unramifiedOutsideMaximalField F S) ↦ (g u).1)
          (Subtype.ext (eBar.apply_symm_apply y.1))
      map_mul' := fun g₁ g₂ ↦ AlgEquiv.ext fun y ↦ Subtype.ext <| by
        change eBar (g₁ (g₂ ⟨eBar.symm y.1, _⟩)).1 =
          eBar (g₁ ⟨eBar.symm (eBar (g₂ ⟨eBar.symm y.1, _⟩).1), _⟩).1
        exact congrArg (fun u : ↥(unramifiedOutsideMaximalField F₀ S₀) ↦ eBar (g₁ u).1)
          (Subtype.ext (eBar.symm_apply_apply _).symm) }
  have hcont_mulEq : Continuous mulEq := by
    refine continuous_of_continuousAt_one mulEq.toMonoidHom
      (continuousAt_def.mpr fun N hN ↦ ?_)
    rw [map_one, krullTopology_mem_nhds_one_iff] at hN
    obtain ⟨M_sub, hM_fin, hMN⟩ := hN
    have h_inst65 : FiniteDimensional F M_sub := hM_fin
    have h_inst66 : FiniteDimensional ℚ M_sub := Module.Finite.trans F M_sub
    let bQ := Module.finBasis ℚ M_sub
    let t : Set M_sub := Set.range bQ
    have ht_fin : t.Finite := Set.finite_range bQ
    rw [krullTopology_mem_nhds_one_iff]
    let t₀ : Set (↥(unramifiedOutsideMaximalField F₀ S₀)) :=
      (fun x : M_sub ↦ eClos.symm (x : ↥(unramifiedOutsideMaximalField F S))) '' t
    have h_inst67 : Finite t₀ := (ht_fin.image _).to_subtype
    refine ⟨IntermediateField.adjoin F₀ t₀,
      IntermediateField.finiteDimensional_adjoin fun y _ ↦ Algebra.IsIntegral.isIntegral y,
      fun g₀ hg₀ ↦ hMN fun y ↦ ?_⟩
    have hfix_t : ∀ x ∈ t, mulEq g₀ (x : ↥(unramifiedOutsideMaximalField F S)) = x := fun x hx ↦ by
      have hg₀x : g₀ (eClos.symm x) = eClos.symm x :=
        (IntermediateField.mem_fixingSubgroup_iff _ _).mp hg₀ _
          (IntermediateField.subset_adjoin F₀ t₀ ⟨x, hx, rfl⟩)
      change eClos (g₀ (eClos.symm x)) = x
      rw [hg₀x, eClos.apply_symm_apply]
    have hy_alg : y ∈ Algebra.adjoin ℚ t :=
      (Submodule.span_le (p := (Algebra.adjoin ℚ t).toSubmodule)).mpr
        Algebra.subset_adjoin (bQ.mem_span y)
    have hy_fix :
        ∀ x ∈ Algebra.adjoin ℚ t, mulEq g₀ (x : ↥(unramifiedOutsideMaximalField F S)) = x :=
      fun x hx ↦ by
        induction hx using Algebra.adjoin_induction with
        | mem b hb => exact hfix_t b hb
        | algebraMap q =>
          change mulEq g₀ (algebraMap F (↥(unramifiedOutsideMaximalField F S)) (algebraMap ℚ F q)) =
              _
          exact (mulEq g₀).commutes _
        | add a b _ _ ha hb =>
          change mulEq g₀ ((a : ↥(unramifiedOutsideMaximalField F S)) + (b :
              ↥(unramifiedOutsideMaximalField F S))) =
            (a : ↥(unramifiedOutsideMaximalField F S)) + (b : ↥(unramifiedOutsideMaximalField F S))
          rw [map_add, ha, hb]
        | mul a b _ _ ha hb =>
          change mulEq g₀ ((a : ↥(unramifiedOutsideMaximalField F S)) * (b :
              ↥(unramifiedOutsideMaximalField F S))) =
            (a : ↥(unramifiedOutsideMaximalField F S)) * (b : ↥(unramifiedOutsideMaximalField F S))
          rw [map_mul, ha, hb]
    exact hy_fix y hy_alg
  have h_inst68 : T2Space G := krullTopology_t2
  let eG : G₀ ≃ₜ* G :=
    { toMulEquiv := mulEq
      continuous_toFun := hcont_mulEq
      continuous_invFun :=
        (Continuous.homeoOfEquivCompactToT2 (f := mulEq.toEquiv) hcont_mulEq).symm.continuous }
  have hlift_abs : ∀ σ₀ : Field.absoluteGaloisGroup F₀,
      ∃ σ : Field.absoluteGaloisGroup F,
        (∀ z : AlgebraicClosure F₀, eBar ((galAut σ₀) z) = (galAut σ) (eBar z)) ∧
        unramifiedOutsideMk F S σ = eG (unramifiedOutsideMk F₀ S₀ σ₀) := fun σ₀ ↦ by
    let σ : Field.absoluteGaloisGroup F :=
      ({ eBar.symm.trans ((galAut σ₀).toRingEquiv.trans eBar) with
        commutes' := fun c ↦ by
          change eBar ((galAut σ₀) (eBar.symm (algebraMap F (AlgebraicClosure F) c))) = _
          rw [heBar_symm c, (galAut σ₀).commutes (eF.symm c), heBar, eF.apply_symm_apply] } :
        Gal(AlgebraicClosure F/F))
    refine ⟨σ, fun z ↦ congrArg (fun u ↦ eBar ((galAut σ₀) u)) (eBar.symm_apply_apply z).symm, ?_⟩
    ext y
    have h1 : ((unramifiedOutsideMk F S σ y : ↥(unramifiedOutsideMaximalField F S)) :
        AlgebraicClosure F) =
        (galAut σ) y.1 := by
      rw [unramifiedOutsideMk_apply]
      exact (galAut σ).restrictNormal_commutes (unramifiedOutsideMaximalField F S) y
    have h2 : eBar ((unramifiedOutsideMk F₀ S₀ σ₀ (eClos.symm y) :
        ↥(unramifiedOutsideMaximalField F₀ S₀)) :
        AlgebraicClosure F₀) = eBar ((galAut σ₀) (eBar.symm y.1)) := by
      rw [unramifiedOutsideMk_apply]
      exact congrArg eBar
        ((galAut σ₀).restrictNormal_commutes (unramifiedOutsideMaximalField F₀ S₀) (eClos.symm y))
    exact h1.trans h2.symm
  let χ₀ := unramifiedOutsideCyclotomicChar ℓ F₀ S₀ hS₀ℓ
  let χ := unramifiedOutsideCyclotomicChar ℓ F S hSℓ
  have hχ_eq : ∀ g₀ : G₀, χ (eG g₀) = χ₀ g₀ := fun g₀ ↦ by
    obtain ⟨σ₀, rfl⟩ := surjective_unramifiedOutsideMk F₀ S₀ g₀
    obtain ⟨σ, hσ_comm, hmk⟩ := hlift_abs σ₀
    rw [← hmk, unramifiedOutsideCyclotomicChar_mk, unramifiedOutsideCyclotomicChar_mk]
    exact localCyclotomicCharacter_congr_ringEquiv eBar σ₀ σ hσ_comm
  exact ⟨F₀, inferInstance, inferInstance, eF, eBar, S₀, hS₀ℓ, eG, heBar, hS_bwd,
    hS_fwd, hlift_abs, hχ_eq⟩

/-- **Universe-polymorphic surjectivity of twisted finite-level $H^2$ transition maps**:
for every odd prime $\ell \ne 2$, every number field $F$ in any universe, every set $S \supseteq
S_\ell$ of height-one prime ideals of $\mathcal{O}_F$, every level $n \in \mathbb{N}$, and every
integer weight $i \in \mathbb{Z}$, the reduction homomorphism
$H^2_{\mathrm{cont}}(G_{F, S}, (\mathbb{Z} / \ell^{n + 1} \mathbb{Z})(i)) \to
H^2_{\mathrm{cont}}(G_{F, S}, (\mathbb{Z} / \ell^n \mathbb{Z})(i))$ is surjective. -/
theorem surjective_castHom_h2_modPadicTateTwist {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2)
    (F : Type u) [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
    (hSℓ : primesAboveSet F ℓ ⊆ S) (n : ℕ) (i : ℤ) :
    Function.Surjective
      (explicitCoeff2 (unramifiedOutsideGaloisGroup F S)
        (ModPadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) (n + 1) i)
        (ModPadicTateTwist.castHom (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) i
          (Nat.le_succ n))
        continuous_of_discreteTopology) := by
  obtain ⟨F₀, _, _, _, _, S₀, hS₀ℓ, eG, -, -, -, -, hχ_eq⟩ :=
    exists_shrink_unramifiedOutsideEquiv F S hSℓ
  let G₀ := unramifiedOutsideGaloisGroup F₀ S₀
  let G := unramifiedOutsideGaloisGroup F S
  let χ₀ := unramifiedOutsideCyclotomicChar ℓ F₀ S₀ hS₀ℓ
  let χ := unramifiedOutsideCyclotomicChar ℓ F S hSℓ
  let fMod (m : ℕ) : ModPadicTateTwist χ₀ m i →+ ModPadicTateTwist χ m i :=
    { toFun := fun x ↦ ⟨x.val⟩
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  let fModInv (m : ℕ) : ModPadicTateTwist χ m i →+ ModPadicTateTwist χ₀ m i :=
    { toFun := fun x ↦ ⟨x.val⟩
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have hfMod_smul (m : ℕ) : ∀ (g : G) (x : ModPadicTateTwist χ₀ m i),
      fMod m (eG.symm g • x) = g • fMod m x := fun g x ↦
    ModPadicTateTwist.ext (by
      simp only [fMod, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ModPadicTateTwist.val_smul]
      rw [← hχ_eq (eG.symm g), eG.apply_symm_apply])
  have hfModInv_smul (m : ℕ) : ∀ (g₀ : G₀) (x : ModPadicTateTwist χ m i),
      fModInv m (eG g₀ • x) = g₀ • fModInv m x := fun g₀ x ↦
    ModPadicTateTwist.ext (by
      simp only [fModInv, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ModPadicTateTwist.val_smul]
      rw [hχ_eq g₀])
  let toF (m : ℕ) := explicitMap2 G₀ (ModPadicTateTwist χ₀ m i) G (ModPadicTateTwist χ m i)
    (ContinuousMonoidHom.toContinuousMonoidHom eG.symm) (fMod m)
    continuous_of_discreteTopology (hfMod_smul m)
  let toF₀ (m : ℕ) := explicitMap2 G (ModPadicTateTwist χ m i) G₀ (ModPadicTateTwist χ₀ m i)
    (ContinuousMonoidHom.toContinuousMonoidHom eG) (fModInv m)
    continuous_of_discreteTopology (hfModInv_smul m)
  intro y
  obtain ⟨x₀, hx₀⟩ := surjective_castHom_h2_typeZero hℓ2 F₀ S₀ hS₀ℓ n i (toF₀ n y)
  refine ⟨toF (n + 1) x₀, ?_⟩
  have hcomm_top : explicitCoeff2 G (ModPadicTateTwist χ (n + 1) i)
      (ModPadicTateTwist.castHom χ i (Nat.le_succ n)) continuous_of_discreteTopology
      (toF (n + 1) x₀) = toF n (explicitCoeff2 G₀ (ModPadicTateTwist χ₀ (n + 1) i)
        (ModPadicTateTwist.castHom χ₀ i (Nat.le_succ n)) continuous_of_discreteTopology x₀) := by
    dsimp only [toF]
    rw [explicitCoeff2_eq_explicitMap2, explicitCoeff2_eq_explicitMap2]
    have hl := (explicitMap2_comp G₀ (ModPadicTateTwist χ₀ (n + 1) i) G
      (ModPadicTateTwist χ (n + 1) i) (ContinuousMonoidHom.toContinuousMonoidHom eG.symm)
      (fMod (n + 1)) continuous_of_discreteTopology (hfMod_smul (n + 1)) G
      (ModPadicTateTwist χ n i) (ContinuousMonoidHom.id G)
      (ModPadicTateTwist.castHom χ i (Nat.le_succ n)).toAddMonoidHom
      continuous_of_discreteTopology
      (fun g m ↦ (ModPadicTateTwist.castHom χ i (Nat.le_succ n)).map_smul g m)).symm
    have hr := (explicitMap2_comp G₀ (ModPadicTateTwist χ₀ (n + 1) i) G₀
      (ModPadicTateTwist χ₀ n i) (ContinuousMonoidHom.id G₀)
      (ModPadicTateTwist.castHom χ₀ i (Nat.le_succ n)).toAddMonoidHom
      continuous_of_discreteTopology
      (fun g m ↦ (ModPadicTateTwist.castHom χ₀ i (Nat.le_succ n)).map_smul g m) G
      (ModPadicTateTwist χ n i) (ContinuousMonoidHom.toContinuousMonoidHom eG.symm)
      (fMod n) continuous_of_discreteTopology (hfMod_smul n)).symm
    exact DFunLike.congr_fun
      (hl.trans ((explicitMap2_congr_of_eq G₀ (ModPadicTateTwist χ₀ (n + 1) i) G
        (ModPadicTateTwist χ n i) _ _ _ _
        (ContinuousMonoidHom.ext fun _ ↦ rfl) (AddMonoidHom.ext fun _ ↦ rfl)).trans hr.symm)) x₀
  have hinv_bot : toF n (toF₀ n y) = y := by
    dsimp only [toF, toF₀]
    have hc := (explicitMap2_comp G (ModPadicTateTwist χ n i) G₀ (ModPadicTateTwist χ₀ n i)
      (ContinuousMonoidHom.toContinuousMonoidHom eG) (fModInv n)
      continuous_of_discreteTopology (hfModInv_smul n) G (ModPadicTateTwist χ n i)
      (ContinuousMonoidHom.toContinuousMonoidHom eG.symm) (fMod n)
      continuous_of_discreteTopology (hfMod_smul n)).symm
    exact DFunLike.congr_fun
      (hc.trans ((explicitMap2_congr_of_eq G (ModPadicTateTwist χ n i) G (ModPadicTateTwist χ n i)
        _ (ContinuousMonoidHom.id G) _ (AddMonoidHom.id _)
        (hq := continuous_id) (hψ := fun _ _ ↦ rfl)
        (ContinuousMonoidHom.ext eG.apply_symm_apply) (AddMonoidHom.ext fun _ ↦ rfl)).trans
        (explicitMap2_id G (ModPadicTateTwist χ n i)))) y
  exact hcomm_top.trans ((congrArg (toF n) hx₀).trans hinv_bot)

/-- **Universe-polymorphic surjectivity of $\ell$-adic $H^2$ reduction maps**:
for every odd prime $\ell \ne 2$, every number field $F$ in any universe, every set $S \supseteq
S_\ell$ of height-one prime ideals of $\mathcal{O}_F$, every level $n \in \mathbb{N}$, and every
integer weight $i \in \mathbb{Z}$, the reduction homomorphism
$H^2_{\mathrm{cont}}(G_{F, S}, \mathbb{Z}_\ell(i)) \to
H^2_{\mathrm{cont}}(G_{F, S}, (\mathbb{Z} / \ell^n \mathbb{Z})(i))$ is surjective. -/
theorem surjective_toModHom_h2_padicTateTwist {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2)
    (F : Type u) [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
    (hSℓ : primesAboveSet F ℓ ⊆ S) (n : ℕ) (i : ℤ) :
    Function.Surjective
      (explicitCoeff2 (unramifiedOutsideGaloisGroup F S)
        (PadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) i)
        (PadicTateTwist.toModHom (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) n i)
        (PadicTateTwist.continuous_toModHom _ n i)) := by
  let G := unramifiedOutsideGaloisGroup F S
  let χ := unramifiedOutsideCyclotomicChar ℓ F S hSℓ
  intro x_n
  let xAbove : ∀ k : ℕ, H2 G (ModPadicTateTwist χ (n + k) i) :=
    Nat.rec x_n fun k yk ↦
      Classical.choose (surjective_castHom_h2_modPadicTateTwist hℓ2 F S hSℓ (n + k) i yk)
  have hxAbove_step : ∀ k : ℕ,
      explicitCoeff2 G (ModPadicTateTwist χ (n + k + 1) i)
        (ModPadicTateTwist.castHom χ i (Nat.le_succ (n + k)))
        continuous_of_discreteTopology (xAbove (k + 1)) = xAbove k := fun k ↦
    Classical.choose_spec
      (surjective_castHom_h2_modPadicTateTwist hℓ2 F S hSℓ (n + k) i (xAbove k))
  have hstep_lift : ∀ (k : ℕ) (zk : Z2 G (ModPadicTateTwist χ (n + k) i)),
      (zk : H2 G (ModPadicTateTwist χ (n + k) i)) = xAbove k →
      ∃ zk1 : Z2 G (ModPadicTateTwist χ (n + k + 1) i),
        (zk1 : H2 G (ModPadicTateTwist χ (n + k + 1) i)) = xAbove (k + 1) ∧
        ∀ p : G × G,
          ModPadicTateTwist.castHom χ i (Nat.le_succ (n + k)) (zk1.1 p) = zk.1 p := by
    intro k zk hzk
    let zRaw : Z2 G (ModPadicTateTwist χ (n + k + 1) i) := Quotient.out (xAbove (k + 1))
    have hzRaw_eq : (zRaw : H2 G (ModPadicTateTwist χ (n + k + 1) i)) = xAbove (k + 1) :=
      Quotient.out_eq' (xAbove (k + 1))
    let mapZ := cocyclesMap2 G (ModPadicTateTwist χ (n + k + 1) i) G
      (ModPadicTateTwist χ (n + k) i) (ContinuousMonoidHom.id G)
      (ModPadicTateTwist.castHom χ i (Nat.le_succ (n + k))).toAddMonoidHom
      continuous_of_discreteTopology
      (fun g m ↦ (ModPadicTateTwist.castHom χ i (Nat.le_succ (n + k))).map_smul g m) zRaw
    have hmapZ_class : (mapZ : H2 G (ModPadicTateTwist χ (n + k) i)) =
        (zk : H2 G (ModPadicTateTwist χ (n + k) i)) := by
      have h1 : explicitCoeff2 G (ModPadicTateTwist χ (n + k + 1) i)
          (ModPadicTateTwist.castHom χ i (Nat.le_succ (n + k))) continuous_of_discreteTopology
          (zRaw : H2 G _) = (mapZ : H2 G _) :=
        explicitCoeff2_mk G _ _ continuous_of_discreteTopology zRaw
      rw [← h1, hzRaw_eq, hxAbove_step k, hzk]
    have hdiff_B2 : (mapZ : G × G → ModPadicTateTwist χ (n + k) i) - zk ∈
        B2 G (ModPadicTateTwist χ (n + k) i) := H2pi_eq_iff.mp hmapZ_class
    obtain ⟨bk, hbk_cont, hbk_d1⟩ := mem_B2_iff.mp hdiff_B2
    let bLift : G → ModPadicTateTwist χ (n + k + 1) i :=
      fun g ↦ ⟨((bk g).val.val : ZMod (ℓ ^ (n + k + 1)))⟩
    have hbLift_cont : Continuous bLift :=
      (continuous_of_discreteTopology (f := fun m : ModPadicTateTwist χ (n + k) i ↦
        (⟨(m.val.val : ZMod (ℓ ^ (n + k + 1)))⟩ : ModPadicTateTwist χ (n + k + 1) i))).comp hbk_cont
    have hbLift_cast : ∀ g : G,
        ModPadicTateTwist.castHom χ i (Nat.le_succ (n + k)) (bLift g) = bk g := fun g ↦ by
      have h_inst69 : NeZero (ℓ ^ (n + k)) := ⟨pow_ne_zero (n + k) hℓ.out.ne_zero⟩
      ext1
      rw [ModPadicTateTwist.val_castHom]
      dsimp only [bLift]
      rw [map_natCast, ZMod.natCast_zmod_val]
    let d1Lift : Z2 G (ModPadicTateTwist χ (n + k + 1) i) :=
      ⟨d1 G (ModPadicTateTwist χ (n + k + 1) i) bLift,
        B2_le_Z2 G _ (mem_B2_iff.mpr ⟨bLift, hbLift_cont, rfl⟩)⟩
    have hd1Lift_zero : (d1Lift : H2 G (ModPadicTateTwist χ (n + k + 1) i)) = 0 :=
      H2pi_eq_zero_iff.mpr (mem_B2_iff.mpr ⟨bLift, hbLift_cont, rfl⟩)
    refine ⟨zRaw - d1Lift, ?_, fun ⟨g₁, g₂⟩ ↦ ?_⟩
    · rw [QuotientAddGroup.mk_sub, hzRaw_eq, hd1Lift_zero, sub_zero]
    · have hsub : (zRaw - d1Lift).1 (g₁, g₂) = zRaw.1 (g₁, g₂) - d1Lift.1 (g₁, g₂) := rfl
      rw [hsub, map_sub]
      have hd1_map := map_d1_apply
        (ModPadicTateTwist.castHom χ i (Nat.le_succ (n + k))).toAddMonoidHom
        (fun g m ↦ (ModPadicTateTwist.castHom χ i (Nat.le_succ (n + k))).map_smul g m)
        bLift g₁ g₂
      change ModPadicTateTwist.castHom χ i (Nat.le_succ (n + k)) (zRaw.1 (g₁, g₂)) -
        (ModPadicTateTwist.castHom χ i (Nat.le_succ (n + k))).toAddMonoidHom
          (d1 G _ bLift (g₁, g₂)) = _
      rw [hd1_map]
      have hfun : (fun x : G ↦
          (ModPadicTateTwist.castHom χ i (Nat.le_succ (n + k))).toAddMonoidHom (bLift x)) = bk :=
        funext hbLift_cast
      rw [hfun]
      have hd1_eq := congrFun hbk_d1 (g₁, g₂)
      have hmap_val : mapZ.1 (g₁, g₂) =
          ModPadicTateTwist.castHom χ i (Nat.le_succ (n + k)) (zRaw.1 (g₁, g₂)) :=
        cocyclesMap2_apply G _ G _ (ContinuousMonoidHom.id G) _ continuous_of_discreteTopology _
          zRaw g₁ g₂
      have hrhs :
          ((mapZ : G × G → ModPadicTateTwist χ (n + k) i) - zk.1) (g₁, g₂) =
            mapZ.1 (g₁, g₂) - zk.1 (g₁, g₂) := rfl
      rw [hrhs, hmap_val] at hd1_eq
      rw [hd1_eq, sub_sub_cancel]
  let zTower : ∀ k : ℕ,
      {z : Z2 G (ModPadicTateTwist χ (n + k) i) //
        (z : H2 G (ModPadicTateTwist χ (n + k) i)) = xAbove k} :=
    Nat.rec ⟨Quotient.out x_n, Quotient.out_eq' x_n⟩ fun k zk ↦
      ⟨Classical.choose (hstep_lift k zk.1 zk.2),
        (Classical.choose_spec (hstep_lift k zk.1 zk.2)).1⟩
  have hzTower_step : ∀ (k : ℕ) (p : G × G),
      ModPadicTateTwist.castHom χ i (Nat.le_succ (n + k)) ((zTower (k + 1)).1.1 p) =
        (zTower k).1.1 p := fun k ↦
    (Classical.choose_spec (hstep_lift k (zTower k).1 (zTower k).2)).2
  have hzTower_le : ∀ {a b : ℕ} (hab : a ≤ b) (p : G × G),
      ModPadicTateTwist.castHom χ i (Nat.add_le_add_left hab n) ((zTower b).1.1 p) =
        (zTower a).1.1 p := by
    intro a b hab p
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction d with
    | zero =>
      ext1
      simp
    | succ d ih =>
      have hcast_comp : ∀ (m₁ m₂ m₃ : ℕ) (h₁₂ : m₁ ≤ m₂) (h₂₃ : m₂ ≤ m₃)
          (w : ModPadicTateTwist χ m₃ i),
          ModPadicTateTwist.castHom χ i h₁₂ (ModPadicTateTwist.castHom χ i h₂₃ w) =
            ModPadicTateTwist.castHom χ i (h₁₂.trans h₂₃) w := fun m₁ m₂ m₃ h₁₂ h₂₃ w ↦ by
        ext1
        simp only [ModPadicTateTwist.val_castHom, ← RingHom.comp_apply, ZMod.castHom_comp]
      have h1 := hzTower_step (a + d) p
      have h2 := congrArg
        (ModPadicTateTwist.castHom χ i (Nat.add_le_add_left (Nat.le_add_right a d) n)) h1
      rw [hcast_comp] at h2
      exact h2.trans (ih (Nat.le_add_right a d))
  let zAtLevel (m : ℕ) : Z2 G (ModPadicTateTwist χ m i) :=
    cocyclesMap2 G (ModPadicTateTwist χ (n + m) i) G (ModPadicTateTwist χ m i)
      (ContinuousMonoidHom.id G)
      (ModPadicTateTwist.castHom χ i (Nat.le_add_left m n)).toAddMonoidHom
      continuous_of_discreteTopology
      (fun g x ↦ (ModPadicTateTwist.castHom χ i (Nat.le_add_left m n)).map_smul g x)
      (zTower m).1
  have hzAtLevel_val : ∀ (m : ℕ) (p : G × G),
      (zAtLevel m).1 p =
        ModPadicTateTwist.castHom χ i (Nat.le_add_left m n) ((zTower m).1.1 p) :=
    fun m ⟨g₁, g₂⟩ ↦
      cocyclesMap2_apply G _ G _ (ContinuousMonoidHom.id G) _ continuous_of_discreteTopology _
        (zTower m).1 g₁ g₂
  let s (m : ℕ) (p : G × G) : ZMod (ℓ ^ m) := ((zAtLevel m).1 p).val
  have hs_cont : ∀ m : ℕ, Continuous (s m) := fun m ↦
    (continuous_of_discreteTopology (f := ModPadicTateTwist.val)).comp
      (mem_Z2_iff.mp (zAtLevel m).2).1
  have hs_compat : ∀ (m : ℕ) (p : G × G),
      ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ m)) (ZMod (ℓ ^ m)) (s (m + 1) p) = s m p := by
    intro m p
    dsimp only [s]
    rw [hzAtLevel_val (m + 1) p, hzAtLevel_val m p, ModPadicTateTwist.val_castHom,
      ModPadicTateTwist.val_castHom, ← RingHom.comp_apply, ZMod.castHom_comp]
    have hstep := congrArg
      (fun w : ModPadicTateTwist χ (n + m) i ↦
        (ModPadicTateTwist.castHom χ i (Nat.le_add_left m n) w).val)
      (hzTower_step m p)
    simpa only [ModPadicTateTwist.val_castHom, ← RingHom.comp_apply, ZMod.castHom_comp] using hstep
  let zPadicFun (p : G × G) : PadicTateTwist χ i :=
    ⟨padicOfZModSeq ℓ (fun m ↦ s m p) (fun m ↦ hs_compat m p)⟩
  have hzPadic_mem : zPadicFun ∈ Z2 G (PadicTateTwist χ i) := by
    refine mem_Z2_iff.mpr
      ⟨(PadicTateTwist.isInducing_val χ i).continuous_iff.mpr
        (continuous_padicOfContinuousZMod ℓ s hs_cont hs_compat), fun g₁ g₂ g₃ ↦ ?_⟩
    ext1
    apply PadicInt.ext_of_toZModPow.mp
    intro m
    have hc := congrArg ModPadicTateTwist.val
      ((mem_Z2_iff.mp (zAtLevel m).2).2 g₁ g₂ g₃)
    have hz_mod : ∀ p : G × G, (zPadicFun p).val.toZModPow m = s m p :=
      fun p ↦ toZModPow_padicOfZModSeq ℓ (fun k ↦ s k p) (fun k ↦ hs_compat k p) m
    rw [PadicTateTwist.val_add, PadicTateTwist.val_add, PadicTateTwist.val_smul,
      map_add, map_add, map_mul, hz_mod, hz_mod, hz_mod, hz_mod]
    simpa only [ModPadicTateTwist.val_add, ModPadicTateTwist.val_smul, s] using hc
  let zPadic : Z2 G (PadicTateTwist χ i) := ⟨zPadicFun, hzPadic_mem⟩
  refine ⟨(zPadic : H2 G (PadicTateTwist χ i)), ?_⟩
  have hmk := explicitCoeff2_mk G (PadicTateTwist χ i) (PadicTateTwist.toModHom χ n i)
    (PadicTateTwist.continuous_toModHom χ n i) zPadic
  have hz0 : ((zTower 0).1 : H2 G (ModPadicTateTwist χ n i)) = x_n := (zTower 0).2
  refine hmk.trans ((congrArg (H2pi G _) (Subtype.ext (funext fun ⟨g₁, g₂⟩ ↦
    ModPadicTateTwist.ext ?_))).trans hz0)
  refine (congrArg ModPadicTateTwist.val
    (cocyclesMap2_apply G (PadicTateTwist χ i) G (ModPadicTateTwist χ n i)
      (ContinuousMonoidHom.id G) _ (PadicTateTwist.continuous_toModHom χ n i) _ zPadic g₁ g₂)).trans
    ?_
  change (PadicTateTwist.toModHom χ n i (zPadicFun (g₁, g₂))).val = _
  rw [PadicTateTwist.val_toModHom]
  dsimp only [zPadicFun]
  rw [toZModPow_padicOfZModSeq]
  dsimp only [s]
  rw [hzAtLevel_val n (g₁, g₂)]
  have hle0 := hzTower_le (Nat.zero_le n) (g₁, g₂)
  have heq_h : ModPadicTateTwist.castHom χ i (Nat.le_add_left n n)
      ((zTower n).1.1 (g₁, g₂)) =
      ModPadicTateTwist.castHom χ i (Nat.add_le_add_left (Nat.zero_le n) n)
        ((zTower n).1.1 (g₁, g₂)) := by
    ext1
    simp only [ModPadicTateTwist.val_castHom]
  rw [heq_h, hle0]

end TwistedReductionSurjectivity

end PaperLib.NumberTheory.Iwasawa

end
