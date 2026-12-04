module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.ExceptionalCurveDisjoint
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.SpaceCurveLocus
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.DimTwoChain

import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.PolyhedronGeometry
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Embedded Hypersurface Subphase 1a: Elimination of Regular Equimultiple Curves

This module proves termination of Subphase 1a in the embedded resolution of 3-dimensional
complete regular local hypersurfaces: starting from an `EmbeddedHypersurface` over `Spec S`
(`S` complete Noetherian local) whose maximal-multiplicity locus `equimultipleLocus H m` (`2 ≤ m`)
has all 1-dimensional components regular (`AllEquimultipleCurvesRegular H m`), a finite sequence
of regular equimultiple curve blowups eliminates every 1-dimensional component, reducing
`equimultipleLocus` to a 0-dimensional closed subset.

## Main declarations

* `AlgebraicGeometry.allEquimultipleCurvesRegular_of_curveBlowup`: blowing up a regular
  equimultiple curve preserves `AllEquimultipleCurvesRegular`.
* `AlgebraicGeometry.IsDim2PointBlowupStep`: stalk-level 2-dimensional point-blowup relation
  matching the step hypothesis of `DimTwoChain.no_infinite_dim2_pointBlowup_chain`, together with
  left/right transport across ring isomorphisms and extraction `exists_dim2_pointStep_chart_data`.
* `AlgebraicGeometry.SubphaseState`, `AlgebraicGeometry.PairwiseDisjointCurves`,
  `AlgebraicGeometry.CurveSeq`: explicit bundled state and finite curve-blowup sequence supporting
  tower conversion, indexing (`nthState`, `nthCenter`), and disjointness permanence.
* `AlgebraicGeometry.exists_curveSeq_zeroDim`: Subphase 1a termination — any `SubphaseState S m`
  (`2 ≤ m`) admits a finite `CurveSeq` reaching a state whose `equimultipleLocus` is 0-dimensional.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace IsLocalRing TauCeti.AlgebraicGeometry
open reesAlgebra
open scoped Polynomial MvPolynomial

namespace AlgebraicGeometry

/-! ### Section 1: Regularity Permanence Under Curve Blowups -/

section CurveRegularityPermanence

/-- On a scheme of Krull dimension `≤ 3`, any point of coheight `3` is closed. -/
private theorem isClosed_singleton_of_coheight_three {W : Scheme.{u}}
    (hdim : topologicalKrullDim W ≤ 3) {w : W} (hw : Order.coheight w = 3) :
    IsClosed ({w} : Set W) := by
  have hcl : closure ({w} : Set W) = {w} := by
    refine Set.Subset.antisymm (fun z hz ↦ ?_) subset_closure
    by_contra hne
    have hsp : w ⤳ z := specializes_iff_mem_closure.mpr hz
    have hlt := coheight_lt_of_specializes_ne_dim3 hdim hsp (Ne.symm hne)
    rw [hw] at hlt
    have hle : Order.coheight z ≤ 3 :=
      WithBot.coe_le_coe.mp ((TauCeti.coheight_le_topologicalKrullDim z).trans hdim)
    exact absurd (hlt.trans_le hle) (lt_irrefl _)
  rw [← hcl]
  exact isClosed_closure

/-- **Regularity permanence under regular equimultiple curve blowup**: if every equimultiple curve
of multiplicity `m` (`2 ≤ m`, `m = max mult`) is regular, then blowing up any such curve preserves
`AllEquimultipleCurvesRegular`. -/
theorem allEquimultipleCurvesRegular_of_curveBlowup {W X : Scheme.{u}} {ι : X ⟶ W}
    (H : EmbeddedHypersurface W X ι) (hEq : EquidimThree W) {m : ℕ} (hm : 2 ≤ m)
    (hmax : ∀ w : W, multAt H w ≤ m) (hclosed : IsClosed (equimultipleLocus H m))
    (hreg : AllEquimultipleCurvesRegular H m)
    {η : W} (hη : η ∈ equimultipleCurves H m)
    [IsRegular (Scheme.IdealSheafData.vanishingIdeal
      ⟨closure ({η} : Set W), isClosed_closure⟩).subscheme]
    (hI : (Scheme.IdealSheafData.vanishingIdeal
      ⟨closure ({η} : Set W), isClosed_closure⟩).comap ι ≠ ⊥) :
    AllEquimultipleCurvesRegular (H.strictTransform
      (Scheme.IdealSheafData.vanishingIdeal ⟨closure ({η} : Set W), isClosed_closure⟩) hI) m := by
  have _ := H.isNoetherianW
  have _ := H.isRegularW
  have _ := H.isClosedImmersion
  have _ := H.isIntegralX
  let I := Scheme.IdealSheafData.vanishingIdeal ⟨closure ({η} : Set W), isClosed_closure⟩
  let H' := H.strictTransform I hI
  have _ := H'.isNoetherianW
  have _ := H'.isRegularW
  have hEq' : EquidimThree I.blowup := hEq.blowup I
  intro η' ⟨hη'_mem, hη'_co⟩
  obtain ⟨hη₀_co, hη₀_mem⟩ := notMem_equimultipleLocus_vertical_curveBlowup H (by omega)
    hmax hclosed hη.2 hη.1 hI hη'_co hη'_mem
  by_cases hη₀_eq : I.blowupToBase η' = η
  · rw [isRegularCurve_iff_forall_ne]
    intro w' hw' hne
    have hsp : η' ⤳ w' := specializes_iff_mem_closure.mpr hw'
    have hco_gt : (2 : ℕ∞) < Order.coheight w' :=
      hη'_co ▸ coheight_lt_of_specializes_ne_dim3 H'.dimW hsp hne.symm
    have hco_le : Order.coheight w' ≤ 3 :=
      WithBot.coe_le_coe.mp ((TauCeti.coheight_le_topologicalKrullDim w').trans H'.dimW)
    have hco_w' : Order.coheight w' = 3 := le_antisymm hco_le (Order.succ_le_of_lt hco_gt)
    have hw'_cl : IsClosed ({w'} : Set I.blowup) :=
      isClosed_singleton_of_coheight_three H'.dimW hco_w'
    have hdim_w' : ringKrullDim (I.blowup.presheaf.stalk w') = 3 := hEq' w' hw'_cl
    have hη'_supp : I.blowupToBase η' ∈ (I.support : Set W) := by
      rw [hη₀_eq, Scheme.IdealSheafData.coe_support_vanishingIdeal]
      exact subset_closure rfl
    have hw₀_supp : I.blowupToBase w' ∈ (I.support : Set W) :=
      (hsp.map I.blowupToBase.continuous).mem_closed I.support.2 hη'_supp
    obtain ⟨f', hf'⟩ := H'.locallyPrincipal w'
    have _ : IsRegularLocalRing (I.blowup.presheaf.stalk w') :=
      H'.isRegularW.isRegularLocalRing_stalk w'
    obtain ⟨e', he'_m, he'_2, hexc_eq, hnot_w'⟩ :=
      exists_curveBlowup_exc_transverse H hEq hmax hclosed hη.2 hη.1 hI hw'_cl hw₀_supp hf'
    obtain ⟨hp_prime, hp_dim, hp_loc⟩ :=
      curve_prime_loc_props H' hη'_co hη'_mem hdim_w' hw'
    have he'_p : e' ∈ (Scheme.IdealSheafData.vanishingIdeal
        ⟨closure ({η'} : Set I.blowup), isClosed_closure⟩).stalkIdeal w' :=
      exc_stalkIdeal_le_curve_stalkIdeal_of_mem_support I hη'_supp hw'
        (hexc_eq ▸ Ideal.subset_span rfl)
    exact isRegularLocalRing_quotient_of_mem_prime_pow_mod_regParam hdim_w' he'_m he'_2 hm
      hnot_w' hp_dim he'_p (hp_loc hf')
  · have hnot : I.blowupToBase η' ∉ (I.support : Set W) := by
      intro hmem
      rw [Scheme.IdealSheafData.coe_support_vanishingIdeal] at hmem
      have hsp : η ⤳ I.blowupToBase η' := specializes_iff_mem_closure.mpr hmem
      have hlt := coheight_lt_of_specializes_ne_dim3 H.dimW hsp (Ne.symm hη₀_eq)
      rw [hη.2, hη₀_co] at hlt
      exact lt_irrefl _ hlt
    exact isRegularCurve_strictTransform_of_notMem_support H.dimW I hη₀_co hnot
      (hreg _ ⟨hη₀_mem, hη₀_co⟩)

end CurveRegularityPermanence

/-! ### Section 2: 2D Stalk Chart Extraction and `IsDim2PointBlowupStep` -/

section DimTwoPointStep

/-- Syntactic `toRingHom` form of `IsLocalRing.map_ringEquiv_maximalIdeal`. -/
private theorem map_maximalIdeal_toRingHom' {R S : Type u} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (e : R ≃+* S) :
    (maximalIdeal R).map e.toRingHom = maximalIdeal S :=
  IsLocalRing.map_ringEquiv_maximalIdeal e

/-- Predicate recording that a ring homomorphism `φ : A →+* A'` realizes a 2D point-blowup step
for `(f, f')` of multiplicity `m`, matching the step hypothesis of
`DimTwoChain.no_infinite_dim2_pointBlowup_chain`. -/
def IsDim2PointBlowupStep {A A' : Type u} [CommRing A] [CommRing A']
    [IsLocalRing A] (m : ℕ) (φ : A →+* A') (f : A) (f' : A') : Prop :=
  ∃ (a : A), a ∈ maximalIdeal A ∧ a ∉ maximalIdeal A ^ 2 ∧
    let B := (maximalIdeal A).affineBlowup a (Localization.Away a)
    ∃ (P : Ideal B) (_ : P.IsPrime), P.IsMaximal ∧
      P.comap (algebraMap A B) = maximalIdeal A ∧
      algebraMap A B a ∈ P ∧
      ∃ (e : Localization.AtPrime P ≃+* A') (u : A'),
        IsUnit u ∧
        φ = e.toRingHom.comp
          ((algebraMap B (Localization.AtPrime P)).comp (algebraMap A B)) ∧
        φ f = u * φ a ^ m * f'

/-- Right-composition of `IsDim2PointBlowupStep` with a ring isomorphism transporting `f'`. -/
theorem IsDim2PointBlowupStep.comp_equiv_right {A A' A'' : Type u}
    [CommRing A] [CommRing A'] [CommRing A''] [IsLocalRing A]
    {m : ℕ} {φ : A →+* A'} {f : A} {f' : A'}
    (h : IsDim2PointBlowupStep m φ f f') (e' : A' ≃+* A'')
    {v f'' : A''} (hv : IsUnit v) (hf' : e' f' = v * f'') :
    IsDim2PointBlowupStep m (e'.toRingHom.comp φ) f f'' := by
  obtain ⟨a, ha_m, ha_2, P, hP_prime, hP_max, hP_over, haP, e, u, hu, hφ, hφf⟩ := h
  refine ⟨a, ha_m, ha_2, P, hP_prime, hP_max, hP_over, haP, e.trans e', e' u * v,
    (hu.map e'.toRingHom).mul hv, ?_, ?_⟩
  · rw [hφ]; ext x; rfl
  · change e' (φ f) = e' u * v * (e' (φ a)) ^ m * f''
    rw [hφf, map_mul, map_mul, map_pow, hf']
    ring

/-- Auxiliary: ring isomorphism between affine blowups induced by a ring isomorphism `e₀ : A₀ ≃+* A`
of local rings sending `a₀` to `a`. -/
private noncomputable def affineBlowupEquivOfRingEquiv {A₀ A : Type u} [CommRing A₀] [CommRing A]
    [IsLocalRing A₀] [IsLocalRing A] (e₀ : A₀ ≃+* A) {a₀ : A₀} (ha₀ : a₀ ∈ maximalIdeal A₀) :
    (maximalIdeal A₀).affineBlowup a₀ (Localization.Away a₀) ≃+*
      (maximalIdeal A).affineBlowup (e₀ a₀) (Localization.Away (e₀ a₀)) := by
  let a : A := e₀ a₀
  have ha : a ∈ maximalIdeal A := by
    rw [← map_maximalIdeal_toRingHom' e₀]
    exact Ideal.mem_map_of_mem e₀.toRingHom ha₀
  have hM : (Submonoid.powers a₀).map e₀.toMonoidHom = Submonoid.powers a := by
    ext x
    simp only [Submonoid.mem_map, Submonoid.mem_powers_iff]
    constructor
    · rintro ⟨_, ⟨n, rfl⟩, rfl⟩; exact ⟨n, (map_pow e₀ a₀ n).symm⟩
    · rintro ⟨n, rfl⟩; exact ⟨a₀ ^ n, ⟨n, rfl⟩, map_pow e₀ a₀ n⟩
  let eAway : Localization.Away a₀ ≃+* Localization.Away a :=
    IsLocalization.ringEquivOfRingEquiv (Localization.Away a₀) (Localization.Away a) e₀ hM
  have heAway_alg : ∀ r : A₀,
      eAway (algebraMap A₀ (Localization.Away a₀) r) =
        algebraMap A (Localization.Away a) (e₀ r) := fun r ↦
    IsLocalization.ringEquivOfRingEquiv_eq _ r
  have heAway_symm_alg : ∀ r : A,
      eAway.symm (algebraMap A (Localization.Away a) r) =
        algebraMap A₀ (Localization.Away a₀) (e₀.symm r) := fun r ↦ by
    apply eAway.injective
    rw [eAway.apply_symm_apply, heAway_alg, e₀.apply_symm_apply]
  have hmem_fwd : ∀ z ∈ (maximalIdeal A₀).affineBlowup a₀ (Localization.Away a₀),
      eAway z ∈ (maximalIdeal A).affineBlowup a (Localization.Away a) := by
    intro z hz
    obtain ⟨n, y, hy, hzy⟩ := (Ideal.mem_affineBlowup_iff (S := Localization.Away a₀) ha₀).mp hz
    refine (Ideal.mem_affineBlowup_iff (S := Localization.Away a) ha).mpr ⟨n, e₀ y, ?_, ?_⟩
    · rw [← map_maximalIdeal_toRingHom' e₀, ← Ideal.map_pow]
      exact Ideal.mem_map_of_mem e₀.toRingHom hy
    · have h1 := congrArg eAway hzy
      rw [map_mul, map_pow, heAway_alg, heAway_alg] at h1
      exact h1
  have hmem_bwd : ∀ z ∈ (maximalIdeal A).affineBlowup a (Localization.Away a),
      eAway.symm z ∈ (maximalIdeal A₀).affineBlowup a₀ (Localization.Away a₀) := by
    intro z hz
    obtain ⟨n, y, hy, hzy⟩ := (Ideal.mem_affineBlowup_iff (S := Localization.Away a) ha).mp hz
    refine (Ideal.mem_affineBlowup_iff (S := Localization.Away a₀) ha₀).mpr ⟨n, e₀.symm y, ?_, ?_⟩
    · rw [← map_maximalIdeal_toRingHom' e₀.symm, ← Ideal.map_pow]
      exact Ideal.mem_map_of_mem e₀.symm.toRingHom hy
    · have h1 := congrArg eAway.symm hzy
      rw [map_mul, map_pow, heAway_symm_alg, heAway_symm_alg, e₀.symm_apply_apply] at h1
      exact h1
  exact
    { toFun := fun x ↦ ⟨eAway x.1, hmem_fwd x.1 x.2⟩
      invFun := fun y ↦ ⟨eAway.symm y.1, hmem_bwd y.1 y.2⟩
      left_inv := fun x ↦ Subtype.ext (eAway.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (eAway.apply_symm_apply y.1)
      map_mul' := fun x y ↦ Subtype.ext (eAway.map_mul x.1 y.1)
      map_add' := fun x y ↦ Subtype.ext (eAway.map_add x.1 y.1) }

private theorem affineBlowupEquivOfRingEquiv_algebraMap {A₀ A : Type u} [CommRing A₀] [CommRing A]
    [IsLocalRing A₀] [IsLocalRing A] (e₀ : A₀ ≃+* A) {a₀ : A₀} (ha₀ : a₀ ∈ maximalIdeal A₀)
    (r : A₀) :
    affineBlowupEquivOfRingEquiv e₀ ha₀
        (algebraMap A₀ ((maximalIdeal A₀).affineBlowup a₀ (Localization.Away a₀)) r) =
      algebraMap A ((maximalIdeal A).affineBlowup (e₀ a₀) (Localization.Away (e₀ a₀))) (e₀ r) := by
  apply Subtype.ext
  exact IsLocalization.ringEquivOfRingEquiv_eq _ r

/-- Left-composition of `IsDim2PointBlowupStep` with a ring isomorphism transporting `f₀`. -/
theorem IsDim2PointBlowupStep.comp_equiv_left {A₀ A A' : Type u}
    [CommRing A₀] [CommRing A] [CommRing A'] [IsLocalRing A₀] [IsLocalRing A]
    (e₀ : A₀ ≃+* A) {m : ℕ} {φ : A →+* A'} {f₀ : A₀} {f : A} {f' : A'}
    {v : A} (hv : IsUnit v) (hf₀ : e₀ f₀ = v * f)
    (h : IsDim2PointBlowupStep m φ f f') :
    IsDim2PointBlowupStep m (φ.comp e₀.toRingHom) f₀ f' := by
  obtain ⟨a, ha_m, ha_2, P, hP_prime, hP_max, hP_over, haP, e, u, hu, hφ, hφf⟩ := h
  let a₀ : A₀ := e₀.symm a
  have ha₀_eq : e₀ a₀ = a := e₀.apply_symm_apply a
  have ha₀_m : a₀ ∈ maximalIdeal A₀ := by
    rw [← map_maximalIdeal_toRingHom' e₀.symm]
    exact Ideal.mem_map_of_mem e₀.symm.toRingHom ha_m
  have ha₀_2 : a₀ ∉ maximalIdeal A₀ ^ 2 := by
    intro h2
    have h1 := Ideal.mem_map_of_mem e₀.toRingHom h2
    rw [Ideal.map_pow, map_maximalIdeal_toRingHom' e₀] at h1
    exact ha_2 (by simpa [a₀] using h1)
  have hgen : ∀ (a₁ : A) (ha₁_eq : e₀ a₀ = a₁)
      (P₁ : Ideal ((maximalIdeal A).affineBlowup a₁ (Localization.Away a₁)))
      [P₁.IsPrime], P₁.IsMaximal →
      let B₁ := (maximalIdeal A).affineBlowup a₁ (Localization.Away a₁)
      P₁.comap (algebraMap A B₁) = maximalIdeal A →
      algebraMap A B₁ a₁ ∈ P₁ →
      ∀ (e₁ : Localization.AtPrime P₁ ≃+* A'),
      φ = e₁.toRingHom.comp ((algebraMap B₁ (Localization.AtPrime P₁)).comp (algebraMap A B₁)) →
      φ f = u * φ a₁ ^ m * f' →
      IsDim2PointBlowupStep m (φ.comp e₀.toRingHom) f₀ f' := by
    intro a₁ ha₁_eq P₁ _ hP₁_max B₁ hP₁_over ha₁P₁ e₁ hφ₁ hφf₁
    subst ha₁_eq
    let B₀ := (maximalIdeal A₀).affineBlowup a₀ (Localization.Away a₀)
    let eB : B₀ ≃+* B₁ := affineBlowupEquivOfRingEquiv e₀ ha₀_m
    let P₀ : Ideal B₀ := P₁.comap eB.toRingHom
    have _ : P₀.IsPrime := Ideal.IsPrime.comap eB.toRingHom
    have hP₀_max : P₀.IsMaximal := Ideal.comap_isMaximal_of_surjective eB.toRingHom eB.surjective
    have hP₀_over : P₀.comap (algebraMap A₀ B₀) = maximalIdeal A₀ := by
      ext r
      have hmap_r : eB (algebraMap A₀ B₀ r) = algebraMap A B₁ (e₀ r) :=
        affineBlowupEquivOfRingEquiv_algebraMap e₀ ha₀_m r
      change eB (algebraMap A₀ B₀ r) ∈ P₁ ↔ r ∈ maximalIdeal A₀
      rw [hmap_r]
      change e₀ r ∈ P₁.comap (algebraMap A B₁) ↔ r ∈ maximalIdeal A₀
      rw [hP₁_over, ← map_maximalIdeal_toRingHom' e₀]
      constructor
      · intro hr
        have h1 := Ideal.mem_map_of_mem e₀.symm.toRingHom hr
        rw [Ideal.map_map] at h1
        have hcomp : e₀.symm.toRingHom.comp e₀.toRingHom = RingHom.id A₀ := by ext x; simp
        rw [hcomp, Ideal.map_id] at h1
        simpa using h1
      · exact Ideal.mem_map_of_mem e₀.toRingHom
    have ha₀P₀ : algebraMap A₀ B₀ a₀ ∈ P₀ := by
      change eB (algebraMap A₀ B₀ a₀) ∈ P₁
      rw [affineBlowupEquivOfRingEquiv_algebraMap]
      exact ha₁P₁
    have hP_map : P₀.primeCompl.map eB.toMonoidHom = P₁.primeCompl := by
      ext y
      simp only [Submonoid.mem_map, Ideal.mem_primeCompl_iff]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact hx
      · intro hy
        refine ⟨eB.symm y, ?_, eB.apply_symm_apply y⟩
        change eB (eB.symm y) ∉ P₁
        rw [eB.apply_symm_apply]
        exact hy
    let eLoc : Localization.AtPrime P₀ ≃+* Localization.AtPrime P₁ :=
      IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime P₀) (Localization.AtPrime P₁)
        eB hP_map
    refine ⟨a₀, ha₀_m, ha₀_2, P₀, inferInstance, hP₀_max, hP₀_over, ha₀P₀, eLoc.trans e₁,
      φ v * u, (hv.map φ).mul hu, ?_, ?_⟩
    · ext r
      have h1 : eLoc (algebraMap B₀ (Localization.AtPrime P₀) (algebraMap A₀ B₀ r)) =
          algebraMap B₁ (Localization.AtPrime P₁) (eB (algebraMap A₀ B₀ r)) :=
        IsLocalization.ringEquivOfRingEquiv_eq hP_map (algebraMap A₀ B₀ r)
      have h2 : eB (algebraMap A₀ B₀ r) = algebraMap A B₁ (e₀ r) :=
        affineBlowupEquivOfRingEquiv_algebraMap e₀ ha₀_m r
      change φ (e₀ r) = e₁ (eLoc (algebraMap B₀ (Localization.AtPrime P₀) (algebraMap A₀ B₀ r)))
      rw [h1, h2, hφ₁]
      rfl
    · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
      rw [hf₀, map_mul, hφf₁]
      ring
  exact hgen a ha₀_eq P hP_max hP_over haP e hφ hφf

/-- In a regular local ring `A` with `a ∈ 𝔪 \ 𝔪²` and `f ≠ 0`, `m = ordMax f`, there exists
`f_B ∈ A[𝔪/a]` with `algebraMap A B f = algebraMap A B a ^ m * f_B` and `f_B ∉ (a)`. -/
private theorem exists_strictTransform_pointBlowup_general {A : Type u} [CommRing A]
    [IsRegularLocalRing A] {a f : A} (ha_m : a ∈ maximalIdeal A) (ha_2 : a ∉ maximalIdeal A ^ 2)
    (hf0 : f ≠ 0) :
    let B := (maximalIdeal A).affineBlowup a (Localization.Away a)
    ∃ f_B : B,
      algebraMap A B f = algebraMap A B a ^ ordMax f * f_B ∧
      f_B ∉ Ideal.span {algebraMap A B a} := by
  intro B
  have ha0 : a ≠ 0 := fun h0 ↦ ha_2 (h0 ▸ zero_mem _)
  let m := ordMax f
  have hfm : f ∈ maximalIdeal A ^ m := mem_maximalIdeal_pow_ordMax hf0
  obtain ⟨inv_a, hinv_mul⟩ :=
    (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away a) a).exists_right_inv
  have hinv_pow : algebraMap A (Localization.Away a) a ^ m * inv_a ^ m = 1 := by
    rw [← mul_pow, hinv_mul, one_pow]
  have hfB_mem : algebraMap A (Localization.Away a) f * inv_a ^ m ∈ B := by
    refine (Ideal.mem_affineBlowup_iff (S := Localization.Away a) ha_m).mpr ⟨m, f, hfm, ?_⟩
    calc algebraMap A (Localization.Away a) a ^ m *
            (algebraMap A (Localization.Away a) f * inv_a ^ m)
          = algebraMap A (Localization.Away a) f *
              (algebraMap A (Localization.Away a) a ^ m * inv_a ^ m) := by ring
      _ = algebraMap A (Localization.Away a) f := by rw [hinv_pow, mul_one]
  let f_B : B := ⟨algebraMap A (Localization.Away a) f * inv_a ^ m, hfB_mem⟩
  have hf_eq : algebraMap A B f = algebraMap A B a ^ m * f_B := by
    apply Subtype.ext
    change algebraMap A (Localization.Away a) f =
      algebraMap A (Localization.Away a) a ^ m *
        (algebraMap A (Localization.Away a) f * inv_a ^ m)
    calc algebraMap A (Localization.Away a) f
          = algebraMap A (Localization.Away a) f * 1 := (mul_one _).symm
      _ = algebraMap A (Localization.Away a) f *
            (algebraMap A (Localization.Away a) a ^ m * inv_a ^ m) := by rw [hinv_pow]
      _ = algebraMap A (Localization.Away a) a ^ m *
            (algebraMap A (Localization.Away a) f * inv_a ^ m) := by ring
  refine ⟨f_B, hf_eq, fun hmem ↦ ?_⟩
  rw [Ideal.mem_span_singleton] at hmem
  obtain ⟨g_B, hg_eq⟩ := hmem
  obtain ⟨n, y, hy, hgy⟩ := (Ideal.mem_affineBlowup_iff (S := Localization.Away a) ha_m).mp g_B.2
  have hpow_nz : Submonoid.powers a ≤ nonZeroDivisors A := fun _ ⟨k, hk⟩ ↦
    hk ▸ pow_mem (mem_nonZeroDivisors_of_ne_zero ha0) k
  have hmul_A : a ^ n * f = a ^ (m + 1) * y := by
    apply IsLocalization.injective (Localization.Away a) hpow_nz
    have h1 := congrArg Subtype.val (hg_eq ▸ hf_eq)
    change algebraMap A (Localization.Away a) f =
      algebraMap A (Localization.Away a) a ^ m *
        (algebraMap A (Localization.Away a) a * g_B.1) at h1
    rw [map_mul, map_pow, map_mul, map_pow, h1, ← hgy, pow_succ]
    ring
  have hmul_mem : a ^ n * f ∈ maximalIdeal A ^ (n + m + 1) := by
    rw [hmul_A, show n + m + 1 = (m + 1) + n by omega, pow_add]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow ha_m _) hy
  have ha_ord : ordMax a = 1 := (ordMax_eq_iff ha0 1).mpr ⟨by rwa [pow_one], ha_2⟩
  have han_ord : ∀ k : ℕ, ordMax (a ^ k) = k := fun k ↦ by
    induction k with
    | zero =>
      rw [pow_zero]
      exact (ordMax_eq_iff one_ne_zero 0).mpr ⟨by simp, fun h ↦ by
        rw [pow_one] at h
        exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top ((Ideal.eq_top_iff_one _).mpr h)⟩
    | succ k ih => rw [pow_succ, ordMax_mul (pow_ne_zero k ha0) ha0, ih, ha_ord]
  have hge := (le_ordMax_iff (mul_ne_zero (pow_ne_zero n ha0) hf0) _).mpr hmul_mem
  rw [ordMax_mul (pow_ne_zero n ha0) hf0, han_ord n] at hge
  omega

/-- On a 2D regular local ring `A` with regular system of parameters `{a, b}`, the quotient
`B ⧸ (a)` of `B = (maximalIdeal A).affineBlowup a` is isomorphic to `Polynomial (ResidueField A)`.
-/
private noncomputable def dim2PointBlowupQuotEquiv {A : Type u} [CommRing A]
    [IsRegularLocalRing A] (hdim : ringKrullDim A = 2) {a b : A}
    (hspan : Ideal.span ({a, b} : Set A) = maximalIdeal A) :
    let B := (maximalIdeal A).affineBlowup a (Localization.Away a)
    (B ⧸ Ideal.span {algebraMap A B a}) ≃+* Polynomial (ResidueField A) := by
  intro B
  let tup : Fin 2 → A := ![a, b]
  have hrange : Ideal.span (Set.range tup) = maximalIdeal A := by
    rw [← hspan]; congr 1; ext t
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.exists_fin_two, tup]
    tauto
  have hrank : (maximalIdeal A).spanFinrank = 2 := by
    have h := (_root_.IsRegularLocalRing.spanFinrank_maximalIdeal (R := A)).trans hdim
    exact_mod_cast h
  have hset : maximalIdeal A = Ideal.span (tup '' {j : Fin 2 | (j : ℕ) < 2}) := by
    rw [← hrange]; congr 1; ext t
    simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq, Fin.exists_fin_two, tup]
    tauto
  let a' : A := tup (Fin.castLE (le_refl 2) (0 : Fin 2))
  have ha'_m : a' ∈ maximalIdeal A := hspan ▸ Ideal.subset_span (by simp [a', tup])
  let B' := (maximalIdeal A).affineBlowup a' (Localization.Away a')
  let _ : Algebra (A ⧸ maximalIdeal A) (B' ⧸ Ideal.span {algebraMap A B' a'}) :=
    IsRegularLocalRing.affineBlowupQuotientAlgebra ha'_m
  let e1 : (B' ⧸ Ideal.span {algebraMap A B' a'}) ≃ₐ[A ⧸ maximalIdeal A]
      MvPolynomial {j : Fin 2 // j ≠ 0} (A ⧸ maximalIdeal A) :=
    (IsRegularLocalRing.mvPolynomialAlgEquivAffineBlowupQuotient (le_refl 2)
      hrange hrank hset (0 : Fin 2)).symm
  let fTo : MvPolynomial {j : Fin 2 // j ≠ 0} (ResidueField A) →+* Polynomial (ResidueField A) :=
    MvPolynomial.eval₂Hom Polynomial.C (fun _ ↦ Polynomial.X)
  let fInv : Polynomial (ResidueField A) →+* MvPolynomial {j : Fin 2 // j ≠ 0} (ResidueField A) :=
    Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X ⟨1, by decide⟩)
  let toPoly : MvPolynomial {j : Fin 2 // j ≠ 0} (ResidueField A) ≃+*
      Polynomial (ResidueField A) :=
    { toFun := fTo
      invFun := fInv
      left_inv := fun p ↦ by
        have hcomp : fInv.comp fTo = RingHom.id _ := by
          apply MvPolynomial.ringHom_ext
          · intro c; simp [fTo, fInv]
          · rintro ⟨j, hj⟩
            have hj1 : j = 1 := by fin_cases j <;> simp_all
            subst hj1; simp [fTo, fInv]
        exact congrArg (fun φ : _ →+* _ ↦ φ p) hcomp
      right_inv := fun p ↦ by
        have hcomp : fTo.comp fInv = RingHom.id _ := by
          apply Polynomial.ringHom_ext
          · intro c; simp [fTo, fInv]
          · simp [fTo, fInv]
        exact congrArg (fun φ : _ →+* _ ↦ φ p) hcomp
      map_mul' := fTo.map_mul
      map_add' := fTo.map_add }
  exact e1.toRingEquiv.trans toPoly

/-- On a 2D regular local point-blowup chart `B = (maximalIdeal A).affineBlowup a`, the exceptional
principal ideal `(a)` is prime, and any prime `P` of `B` lying over `maximalIdeal A` with
regular 2-dimensional localization `Localization.AtPrime P` is maximal. -/
private theorem isPrime_exc_and_isMaximal_dim2 {A : Type u} [CommRing A] [IsRegularLocalRing A]
    (hdim : ringKrullDim A = 2) {a b : A}
    (hspan : Ideal.span ({a, b} : Set A) = maximalIdeal A)
    (P : Ideal ((maximalIdeal A).affineBlowup a (Localization.Away a))) [P.IsPrime]
    [IsRegularLocalRing (Localization.AtPrime P)]
    (hP_over : P.comap (algebraMap A _) = maximalIdeal A)
    (hP_dim : ringKrullDim (Localization.AtPrime P) = 2) :
    let B := (maximalIdeal A).affineBlowup a (Localization.Away a)
    (Ideal.span {algebraMap A B a}).IsPrime ∧ P.IsMaximal := by
  intro B
  have ha_m : a ∈ maximalIdeal A := hspan ▸ Ideal.subset_span (by simp)
  let ePoly : (B ⧸ Ideal.span {algebraMap A B a}) ≃+* Polynomial (ResidueField A) :=
    dim2PointBlowupQuotEquiv hdim hspan
  have hdom : IsDomain (B ⧸ Ideal.span {algebraMap A B a}) := ePoly.injective.isDomain
  have ha_prime : (Ideal.span {algebraMap A B a}).IsPrime :=
    (Ideal.Quotient.isDomain_iff_prime _).mp hdom
  refine ⟨ha_prime, ?_⟩
  have haP : algebraMap A B a ∈ P := by rw [← Ideal.mem_comap, hP_over]; exact ha_m
  have hle : Ideal.span {algebraMap A B a} ≤ P := (Ideal.span_singleton_le_iff_mem P).mpr haP
  have hne : P ≠ Ideal.span {algebraMap A B a} := by
    intro heq
    let T := Localization.AtPrime P
    have hsf2 : (maximalIdeal T).spanFinrank = 2 := by
      have h := (_root_.IsRegularLocalRing.spanFinrank_maximalIdeal (R := T)).trans hP_dim
      exact_mod_cast h
    have hmap_eq : ∀ {I J : Ideal B}, I = J →
        I.map (algebraMap B T) = J.map (algebraMap B T) := fun h ↦ by subst h; rfl
    have hmax_span : maximalIdeal T = Ideal.span {algebraMap B T (algebraMap A B a)} := by
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P T, hmap_eq heq, Ideal.map_span,
        Set.image_singleton]
    have hsf_le1 : (maximalIdeal T).spanFinrank ≤ 1 := by
      rw [hmax_span]
      calc (Ideal.span ({algebraMap B T (algebraMap A B a)} : Set T)).spanFinrank
          ≤ ({algebraMap B T (algebraMap A B a)} : Set T).ncard :=
            Submodule.spanFinrank_span_le_ncard_of_finite (Set.toFinite _)
        _ = 1 := Set.ncard_singleton _
    omega
  let π : B →+* Polynomial (ResidueField A) :=
    ePoly.toRingHom.comp (Ideal.Quotient.mk (Ideal.span {algebraMap A B a}))
  have hπ_surj : Function.Surjective π := ePoly.surjective.comp Ideal.Quotient.mk_surjective
  have hker : RingHom.ker π = Ideal.span {algebraMap A B a} := by
    ext x
    exact (map_eq_zero_iff ePoly ePoly.injective).trans Ideal.Quotient.eq_zero_iff_mem
  have hker_le : RingHom.ker π ≤ P := hker.symm ▸ hle
  let Q : Ideal (Polynomial (ResidueField A)) := P.map π
  have hQ_comap : Q.comap π = P := by
    rw [Ideal.comap_map_of_surjective π hπ_surj, ← RingHom.ker_eq_comap_bot,
      sup_eq_left.mpr hker_le]
  have _ : Q.IsPrime := by
    refine ⟨fun htop ↦ ‹P.IsPrime›.ne_top (by rw [← hQ_comap, htop, Ideal.comap_top]),
      fun {x y} hxy ↦ ?_⟩
    obtain ⟨bx, rfl⟩ := hπ_surj x
    obtain ⟨by', rfl⟩ := hπ_surj y
    have hmem : bx * by' ∈ P := by
      rw [← hQ_comap, Ideal.mem_comap, map_mul]; exact hxy
    exact (‹P.IsPrime›.mem_or_mem hmem).imp (Ideal.mem_map_of_mem π) (Ideal.mem_map_of_mem π)
  have hQ_ne_bot : Q ≠ ⊥ := by
    intro hbot
    apply hne
    rw [← hQ_comap, hbot, ← RingHom.ker_eq_comap_bot, hker]
  have _ : Q.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hQ_ne_bot
  exact hQ_comap ▸ Ideal.comap_isMaximal_of_surjective π hπ_surj

/-- Helper: transporting `J.stalkIdeal` along `stalkCongr`. -/
private theorem stalkIdeal_map_stalkCongr' {W : Scheme.{u}} (J : W.IdealSheafData)
    {x y : W} (h : x = y) :
    (J.stalkIdeal y).map (W.presheaf.stalkCongr (Inseparable.of_eq h.symm)).hom.hom =
      J.stalkIdeal x := by
  subst h; simp

/-- Helper: if `e : R ≃+* S` transports a prime principal ideal `Ideal.span {f}` to
`Ideal.span {e f}`, then `Ideal.span {e f}` is prime. -/
private theorem isPrime_span_ringEquiv {R S : Type u} [CommRing R] [CommRing S] (e : R ≃+* S)
    {f : R} (hf : (Ideal.span {f}).IsPrime) : (Ideal.span {e f}).IsPrime := by
  have hmap : (Ideal.span {f}).map e.toRingHom = Ideal.span {e f} := by
    rw [Ideal.map_span, Set.image_singleton]; rfl
  refine ⟨fun htop ↦ hf.ne_top ?_, fun {x y} hxy ↦ ?_⟩
  · have h1 := congrArg (Ideal.map e.symm.toRingHom) htop
    rw [← hmap, Ideal.map_map, Ideal.map_top] at h1
    have hcomp : e.symm.toRingHom.comp e.toRingHom = RingHom.id R := by ext r; simp
    rwa [hcomp, Ideal.map_id] at h1
  · have hmem : e.symm x * e.symm y ∈ Ideal.span {f} := by
      have h1 := Ideal.mem_map_of_mem e.symm.toRingHom hxy
      rw [← hmap, Ideal.map_map] at h1
      have hcomp : e.symm.toRingHom.comp e.toRingHom = RingHom.id R := by ext r; simp
      rw [hcomp, Ideal.map_id, map_mul] at h1
      exact h1
    rcases hf.mem_or_mem hmem with hx | hy
    · left; simpa [← hmap] using Ideal.mem_map_of_mem e.toRingHom hx
    · right; simpa [← hmap] using Ideal.mem_map_of_mem e.toRingHom hy

/-- Helper: abstract assembly of unit factorization and homomorphism equality from a saturated
principal equality `Ideal.span {eC f'} = Ideal.span {β f_B}`, avoiding `affineBlowup` unfolding. -/
private theorem assemble_dim2_unit_eq {A B T A' : Type u} [CommRing A] [CommRing B] [CommRing T]
    [CommRing A'] [IsDomain A'] (α : A →+* B) (β : B →+* T) (eC : A' ≃+* T) (φ : A →+* A')
    {a f : A} {f_B : B} {f' : A'} {m : ℕ} (hf'0 : f' ≠ 0)
    (hC_comp : eC.toRingHom.comp φ = β.comp α)
    (hfB_eq : α f = α a ^ m * f_B)
    (hspan_T : Ideal.span {eC f'} = Ideal.span {β f_B}) :
    ∃ u : A', IsUnit u ∧
      φ = eC.symm.toRingHom.comp (β.comp α) ∧
      φ f = u * φ a ^ m * f' := by
  have hspan_eq : Ideal.span {eC.symm (β f_B)} = Ideal.span {f'} := by
    have h1 := congrArg (Ideal.map eC.symm.toRingHom) hspan_T
    rw [Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton] at h1
    simpa using h1.symm
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp (hspan_eq ▸ Ideal.subset_span rfl)
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp (hspan_eq.symm ▸ Ideal.subset_span rfl)
  have huv : u * v = 1 := by
    apply mul_left_cancel₀ hf'0
    calc f' * (u * v) = (f' * u) * v := by ring
      _ = eC.symm (β f_B) * v := by rw [hu]
      _ = f' := hv.symm
      _ = f' * 1 := (mul_one _).symm
  have hu_unit : IsUnit u := isUnit_iff_exists_inv.mpr ⟨v, huv⟩
  have hu_eq : eC.symm (β f_B) = u * f' := by rw [hu, mul_comm]
  have hφ_eq : φ = eC.symm.toRingHom.comp (β.comp α) := by
    ext r
    have h1 := congrArg (fun ψ : A →+* T ↦ eC.symm (ψ r)) hC_comp
    simpa using h1
  refine ⟨u, hu_unit, hφ_eq, ?_⟩
  rw [hφ_eq]
  change eC.symm (β (α f)) = u * eC.symm (β (α a)) ^ m * f'
  rw [hfB_eq, map_mul, map_pow, map_mul, map_pow, hu_eq]
  ring

/-- Abstract ring-theoretic core of `dim2_pointStep_of_chart_eq`, separated from `Scheme` stalks
so `whnf` stays fast. -/
private theorem dim2_pointStep_core {A A' : Type u} [CommRing A] [IsRegularLocalRing A]
    [CommRing A'] [IsRegularLocalRing A'] {φ : A →+* A'} {a b f : A} {f' : A'} {m : ℕ}
    (hdim_A : ringKrullDim A = 2)
    (hspan : Ideal.span ({a, b} : Set A) = maximalIdeal A)
    (ha_m : a ∈ maximalIdeal A) (ha_2 : a ∉ maximalIdeal A ^ 2)
    (hf0 : f ≠ 0) (hf'0 : f' ≠ 0) (hord : ordMax f = m)
    (hf_prime : (Ideal.span {f}).IsPrime) (hf'_prime : (Ideal.span {f'}).IsPrime)
    (P : Ideal ((maximalIdeal A).affineBlowup a (Localization.Away a))) [P.IsPrime]
    (hP_over : P.comap
      (algebraMap A ((maximalIdeal A).affineBlowup a (Localization.Away a))) = maximalIdeal A)
    (hP_dim : ringKrullDim (Localization.AtPrime P) = 2)
    (eC : A' ≃+* Localization.AtPrime P)
    (hC_comp : eC.toRingHom.comp φ =
      (algebraMap ((maximalIdeal A).affineBlowup a (Localization.Away a))
        (Localization.AtPrime P)).comp
        (algebraMap A ((maximalIdeal A).affineBlowup a (Localization.Away a))))
    (hC_ker : (Ideal.span {f'}).map eC.toRingHom =
      (((Ideal.span {f}).map (algebraMap A (Localization.Away a))).comap
        (algebraMap ((maximalIdeal A).affineBlowup a (Localization.Away a))
          (Localization.Away a))).map
        (algebraMap ((maximalIdeal A).affineBlowup a (Localization.Away a))
          (Localization.AtPrime P))) :
    IsDim2PointBlowupStep m φ f f' := by
  let B := (maximalIdeal A).affineBlowup a (Localization.Away a)
  let T := Localization.AtPrime P
  have _ : IsRegularLocalRing T := IsRegularLocalRing.of_ringEquiv eC
  obtain ⟨ha_span_prime, hP_max⟩ := isPrime_exc_and_isMaximal_dim2 hdim_A hspan P hP_over hP_dim
  obtain ⟨f_B, hfB_eq, hfB_not_a⟩ := exists_strictTransform_pointBlowup_general ha_m ha_2 hf0
  rw [hord] at hfB_eq
  have heCf'_span : (Ideal.span {f'}).map eC.toRingHom = Ideal.span {eC f'} := by
    rw [Ideal.map_span, Set.image_singleton]; rfl
  have heCf'_ne0 : eC f' ≠ 0 := fun h0 ↦ hf'0 (eC.injective (h0.trans (map_zero eC).symm))
  have heCf'_prime : (Ideal.span {eC f'}).IsPrime := isPrime_span_ringEquiv eC hf'_prime
  have hsat := saturated_localization_eq_span_strictTransform ha_m hf_prime ha_span_prime hfB_eq
    hfB_not_a P heCf'_ne0 (hC_ker.symm.trans heCf'_span) heCf'_prime
  obtain ⟨u, hu_unit, hφ_eq, hφ_f⟩ := assemble_dim2_unit_eq
    (algebraMap A B) (algebraMap B T) eC φ hf'0 hC_comp hfB_eq hsat.2.1
  have haP : algebraMap A B a ∈ P := by rw [← Ideal.mem_comap, hP_over]; exact ha_m
  exact ⟨a, ha_m, ha_2, P, inferInstance, hP_max, hP_over, haP, eC.symm, u, hu_unit, hφ_eq, hφ_f⟩

/-- Pure-algebra assembly of `IsDim2PointBlowupStep` on a 2D regular local chart. -/
private theorem dim2_pointStep_of_chart_eq {W X : Scheme.{u}} {ι : X ⟶ W}
    (H : EmbeddedHypersurface W X ι) (I : W.IdealSheafData) [IsRegular I.subscheme]
    (hI : I.comap ι ≠ ⊥) {η' : I.blowup}
    (hη'_range : η' ∈ Set.range (I.blowupMap ι))
    (hdim_η : ringKrullDim (W.presheaf.stalk (I.blowupToBase η')) = 2)
    (hdim_η' : ringKrullDim (I.blowup.presheaf.stalk η') = 2)
    {m : ℕ} (hm : multAt H (I.blowupToBase η') = m)
    {f : W.presheaf.stalk (I.blowupToBase η')}
    (hf : ι.ker.stalkIdeal (I.blowupToBase η') = Ideal.span {f})
    {f' : I.blowup.presheaf.stalk η'}
    (hf' : (I.blowupMap ι).ker.stalkIdeal η' = Ideal.span {f'})
    {a b : W.presheaf.stalk (I.blowupToBase η')}
    (hspan : Ideal.span ({a, b} : Set (W.presheaf.stalk (I.blowupToBase η'))) =
      maximalIdeal (W.presheaf.stalk (I.blowupToBase η')))
    (ha_2 : a ∉ maximalIdeal (W.presheaf.stalk (I.blowupToBase η')) ^ 2)
    (J : Ideal (W.presheaf.stalk (I.blowupToBase η')))
    (hJ_I : J = I.stalkIdeal (I.blowupToBase η'))
    (hJ_max : J = maximalIdeal (W.presheaf.stalk (I.blowupToBase η')))
    (ha_I : a ∈ I.stalkIdeal (I.blowupToBase η'))
    (q : PrimeSpectrum ((I.stalkIdeal (I.blowupToBase η')).affineBlowup a (Localization.Away a)))
    (hψq : (affineBlowupι (Localization.Away a) ha_I ≫
      blowupStalkChart I (I.blowupToBase η')) q = η') :
    IsDim2PointBlowupStep m (I.blowupToBase.stalkMap η').hom f f' := by
  have _ := H.isNoetherianW
  have _ := H.isRegularW
  have _ := H.isClosedImmersion
  have _ := H.isIntegralX
  let H' := H.strictTransform I hI
  have _ := H'.isNoetherianW
  have _ := H'.isRegularW
  have _ := H'.isIntegralX
  have _ := H'.isClosedImmersion
  let η := I.blowupToBase η'
  let A := W.presheaf.stalk η
  let A' := I.blowup.presheaf.stalk η'
  have _ : IsRegularLocalRing A := H.isRegularW.isRegularLocalRing_stalk η
  have _ : IsRegularLocalRing A' := H'.isRegularW.isRegularLocalRing_stalk η'
  have hf0 : f ≠ 0 := fun h0 ↦ H.ker_stalkIdeal_ne_bot η (by rw [hf, h0, Ideal.span_singleton_zero])
  have hf'0 : f' ≠ 0 := fun h0 ↦
    H'.ker_stalkIdeal_ne_bot η' (by rw [hf', h0, Ideal.span_singleton_zero])
  have hη_range : η ∈ Set.range ι := by
    obtain ⟨z', hz'⟩ := hη'_range
    refine ⟨(I.comap ι).blowupToBase z', ?_⟩
    change ((I.comap ι).blowupToBase ≫ ι) z' = η
    rw [← I.blowupMap_blowupToBase]
    change I.blowupToBase (I.blowupMap ι z') = η
    rw [hz']
  have hf_prime : (Ideal.span {f}).IsPrime := hf ▸ isPrime_stalkIdeal_of_mem_range ι hη_range
  have hf'_prime : (Ideal.span {f'}).IsPrime :=
    hf' ▸ isPrime_stalkIdeal_of_mem_range (I.blowupMap ι) hη'_range
  have hord : ordMax f = m := by rw [← multAt_eq_ordMax H η hf, hm]
  let e_chart : A' ≃+* Localization.AtPrime q.asIdeal :=
    (I.blowup.presheaf.stalkCongr (Inseparable.of_eq hψq.symm)).commRingCatIsoToRingEquiv.trans
      (blowupStalkChartAffineEquiv I η ha_I q)
  have hcompat : e_chart.toRingHom.comp (I.blowupToBase.stalkMap η').hom =
      (algebraMap ((I.stalkIdeal η).affineBlowup a (Localization.Away a))
        (Localization.AtPrime q.asIdeal)).comp
        (algebraMap A ((I.stalkIdeal η).affineBlowup a (Localization.Away a))) :=
    blowupStalkChartAffineEquiv_comp_stalkMap_eq I ha_I q hψq
  have hq_over : q.asIdeal.comap
      (algebraMap A ((I.stalkIdeal η).affineBlowup a (Localization.Away a))) = maximalIdeal A :=
    comap_eq_maximalIdeal_of_blowupStalkChart I ha_I q hψq
  have hq_dim : ringKrullDim (Localization.AtPrime q.asIdeal) = 2 := by
    rw [← ringKrullDim_eq_of_ringEquiv e_chart]; exact hdim_η'
  have hker_map : (Ideal.span {f'}).map e_chart.toRingHom =
      (((Ideal.span {f}).map (algebraMap A (Localization.Away a))).comap
        (algebraMap ((I.stalkIdeal η).affineBlowup a (Localization.Away a))
          (Localization.Away a))).map
        (algebraMap ((I.stalkIdeal η).affineBlowup a (Localization.Away a))
          (Localization.AtPrime q.asIdeal)) := by
    have h1 := stalkIdeal_strictTransform_affineBlowup_eq ι I η ha_I q
    have h2 := stalkIdeal_map_stalkCongr' (I.blowupMap ι).ker hψq
    rw [← hf']
    change ((I.blowupMap ι).ker.stalkIdeal η').map
      ((blowupStalkChartAffineEquiv I η ha_I q).toRingHom.comp
        (I.blowup.presheaf.stalkCongr (Inseparable.of_eq hψq.symm)).hom.hom) = _
    rw [← Ideal.map_map, h2, h1, hf]
  have hI_max : I.stalkIdeal η = maximalIdeal A := hJ_I.symm.trans hJ_max
  have hcore : ∀ (K : Ideal A) (hK : K = maximalIdeal A) (ha_K : a ∈ K)
      (P : Ideal (K.affineBlowup a (Localization.Away a))) [P.IsPrime]
      (hP_over : P.comap (algebraMap A (K.affineBlowup a (Localization.Away a))) = maximalIdeal A)
      (hP_dim : ringKrullDim (Localization.AtPrime P) = 2)
      (eC : A' ≃+* Localization.AtPrime P),
      eC.toRingHom.comp (I.blowupToBase.stalkMap η').hom =
        (algebraMap (K.affineBlowup a (Localization.Away a)) (Localization.AtPrime P)).comp
          (algebraMap A (K.affineBlowup a (Localization.Away a))) →
      (Ideal.span {f'}).map eC.toRingHom =
        (((Ideal.span {f}).map (algebraMap A (Localization.Away a))).comap
          (algebraMap (K.affineBlowup a (Localization.Away a)) (Localization.Away a))).map
          (algebraMap (K.affineBlowup a (Localization.Away a)) (Localization.AtPrime P)) →
      IsDim2PointBlowupStep m (I.blowupToBase.stalkMap η').hom f f' := by
    intro K hK ha_K P _ hP_over hP_dim eC hC_comp hC_ker
    subst hK
    exact dim2_pointStep_core hdim_η hspan ha_K ha_2 hf0 hf'0 hord hf_prime hf'_prime
      P hP_over hP_dim eC hC_comp hC_ker
  have _ : q.asIdeal.IsPrime := q.2
  exact hcore (I.stalkIdeal η) hI_max ha_I q.asIdeal hq_over hq_dim e_chart hcompat hker_map

/-- **2D point-blowup stalk chart extraction**: if `I.stalkIdeal η = maximalIdeal (𝒪_{W, η})` at
a coheight-2 point `η = I.blowupToBase η'` with `ringKrullDim (𝒪_{I.blowup, η'}) = 2` and
`η' ∈ Set.range (I.blowupMap ι)`, then `(I.blowupToBase.stalkMap η').hom` satisfies
`IsDim2PointBlowupStep`. -/
theorem exists_dim2_pointStep_chart_data {W X : Scheme.{u}} {ι : X ⟶ W}
    (H : EmbeddedHypersurface W X ι) (I : W.IdealSheafData) [IsRegular I.subscheme]
    (hI : I.comap ι ≠ ⊥) {η' : I.blowup}
    (hη'_range : η' ∈ Set.range (I.blowupMap ι))
    (hI_η : I.stalkIdeal (I.blowupToBase η') =
      maximalIdeal (W.presheaf.stalk (I.blowupToBase η')))
    (hdim_η : ringKrullDim (W.presheaf.stalk (I.blowupToBase η')) = 2)
    (hdim_η' : ringKrullDim (I.blowup.presheaf.stalk η') = 2)
    {m : ℕ} (hm : multAt H (I.blowupToBase η') = m)
    {f : W.presheaf.stalk (I.blowupToBase η')}
    (hf : ι.ker.stalkIdeal (I.blowupToBase η') = Ideal.span {f})
    {f' : I.blowup.presheaf.stalk η'}
    (hf' : (I.blowupMap ι).ker.stalkIdeal η' = Ideal.span {f'}) :
    IsDim2PointBlowupStep m (I.blowupToBase.stalkMap η').hom f f' := by
  have _ := H.isNoetherianW
  have _ := H.isRegularW
  let η := I.blowupToBase η'
  let A := W.presheaf.stalk η
  have _ : IsRegularLocalRing A := H.isRegularW.isRegularLocalRing_stalk η
  have hsf2 : (maximalIdeal A).spanFinrank = 2 := by
    have h := (_root_.IsRegularLocalRing.spanFinrank_maximalIdeal (R := A)).trans hdim_η
    exact_mod_cast h
  obtain ⟨s₀, hs₀_card, hs₀_span⟩ :=
    Submodule.FG.exists_span_finset_card_eq_spanFinrank (maximalIdeal A).fg_of_isNoetherianRing
  rw [hsf2] at hs₀_card
  let eFin : Fin 2 ≃ s₀ := (Fintype.equivFinOfCardEq (by simpa using hs₀_card)).symm
  let x : Fin 2 → A := fun i ↦ (eFin i).1
  have hx_span : Ideal.span (Set.range x) = maximalIdeal A := by
    rw [← hs₀_span]; congr 1; ext t
    simp only [Set.mem_range, Finset.mem_coe, x]
    constructor
    · rintro ⟨i, rfl⟩; exact (eFin i).2
    · intro ht; exact ⟨eFin.symm ⟨t, ht⟩, by simp⟩
  have hx_pair : Ideal.span ({x 0, x 1} : Set A) = maximalIdeal A := by
    rw [← hx_span]; congr 1; ext t
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.exists_fin_two]
    tauto
  have hnot2 : ∀ i : Fin 2, x i ∉ maximalIdeal A ^ 2 := by
    intro i hi2
    let j : Fin 2 := if i = 0 then 1 else 0
    have hle : maximalIdeal A ≤ Ideal.span ({x j} : Set A) ⊔ maximalIdeal A ^ 2 := by
      conv_lhs => rw [← hx_pair]
      rw [Ideal.span_le]
      rintro _ (rfl | rfl)
      · fin_cases i
        · exact Ideal.mem_sup_right hi2
        · exact Ideal.mem_sup_left (Ideal.subset_span rfl)
      · fin_cases i
        · exact Ideal.mem_sup_left (Ideal.subset_span rfl)
        · exact Ideal.mem_sup_right hi2
    have hmul : maximalIdeal A ≤ Ideal.span ({x j} : Set A) ⊔ maximalIdeal A • maximalIdeal A := by
      simpa [smul_eq_mul, sq] using hle
    have heq : maximalIdeal A = Ideal.span ({x j} : Set A) :=
      le_antisymm (Submodule.le_of_le_smul_of_le_jacobson
        (maximalIdeal A).fg_of_isNoetherianRing (IsLocalRing.ringJacobson_eq_maximalIdeal A).ge
        hmul)
        (Ideal.span_le.mpr (by
          rintro _ rfl; exact hx_span ▸ Ideal.subset_span ⟨j, rfl⟩))
    have hle1 : (maximalIdeal A).spanFinrank ≤ 1 := by
      rw [heq]
      calc (Ideal.span ({x j} : Set A)).spanFinrank
          ≤ ({x j} : Set A).ncard :=
            Submodule.spanFinrank_span_le_ncard_of_finite (Set.toFinite _)
        _ = 1 := Set.ncard_singleton _
    omega
  have hx_span_I : Ideal.span (Set.range x) = I.stalkIdeal η := hx_span.trans hI_η.symm
  obtain ⟨u, hu, -⟩ := exists_blowupStalkChart_eq_of_blowupToBase_eq I η rfl
  obtain ⟨idx, q, hqk⟩ := TopologicalSpace.Opens.mem_iSup.mp
    ((iSup_opensRange_affineBlowupι (I := I.stalkIdeal η) hx_span_I).ge
      (show u ∈ (⊤ : (Proj (grade (I.stalkIdeal η))).Opens) from trivial))
  have ha_I : x idx ∈ I.stalkIdeal η := hx_span_I ▸ Ideal.subset_span ⟨idx, rfl⟩
  have hψq : (affineBlowupι (Localization.Away (x idx)) ha_I ≫ blowupStalkChart I η) q = η' := by
    change blowupStalkChart I η ((affineBlowupι (Localization.Away (x idx)) _) q) = η'
    rw [hqk, hu]
  fin_cases idx
  · exact dim2_pointStep_of_chart_eq H I hI hη'_range hdim_η hdim_η' hm hf hf'
      hx_pair (hnot2 0) (I.stalkIdeal η) rfl hI_η ha_I q hψq
  · have hx_swap : Ideal.span ({x 1, x 0} : Set A) = maximalIdeal A := by
      rw [Set.pair_comm]; exact hx_pair
    exact dim2_pointStep_of_chart_eq H I hI hη'_range hdim_η hdim_η' hm hf hf'
      hx_swap (hnot2 1) (I.stalkIdeal η) rfl hI_η ha_I q hψq

end DimTwoPointStep

/-! ### Section 3: Bundled Subphase State, Explicit Curve Sequences, and One-Round Blowup -/

section CurveSequences

/-- Predicate stating that all distinct coheight-2 equimultiple curves of multiplicity `≥ m` have
pairwise disjoint closures. -/
def PairwiseDisjointCurves {W X : Scheme.{u}} {ι : X ⟶ W}
    (H : EmbeddedHypersurface W X ι) (m : ℕ) : Prop :=
  ∀ η₁ ∈ equimultipleLocus H m, Order.coheight η₁ = 2 →
    ∀ η₂ ∈ equimultipleLocus H m, Order.coheight η₂ = 2 →
    η₁ ≠ η₂ → Disjoint (closure ({η₁} : Set W)) (closure ({η₂} : Set W))

/-- Bundled ambient hypersurface state for Subphase 1a (elimination of regular equimultiple curves
of maximal multiplicity `m` over a complete Noetherian local base `S`). -/
structure SubphaseState (S : Type u) [CommRing S] [IsLocalRing S] [IsNoetherianRing S]
    [IsAdicComplete (maximalIdeal S) S] (m : ℕ) where
  /-- Ambient regular 3-dimensional scheme. -/
  W : Scheme.{u}
  /-- Embedded integral hypersurface scheme. -/
  X : Scheme.{u}
  /-- Closed immersion of the hypersurface `X` into the ambient scheme `W`. -/
  ι : X ⟶ W
  H : EmbeddedHypersurface W X ι
  /-- Proper structural morphism from the ambient scheme `W` to `Spec S`. -/
  πS : W ⟶ Spec (.of S)
  hproper : IsProper πS
  hEq : EquidimThree W
  hregX : HasNonemptyOpenRegular X
  hD : HasNonvanishingDerivation H
  hmax : ∀ w : W, multAt H w ≤ m
  hregCurves : AllEquimultipleCurvesRegular H m

variable {S : Type u} [CommRing S] [IsLocalRing S] [IsNoetherianRing S]
  [IsAdicComplete (maximalIdeal S) S]

/-- The equimultiple locus `equimultipleLocus st.H m` is closed in `st.W`. -/
theorem SubphaseState.isClosed {m : ℕ} (st : SubphaseState S m) :
    IsClosed (equimultipleLocus st.H m) := by
  have _ := st.hproper
  exact isClosed_equimultipleLocus_complete st.H st.πS st.hregX m

/-- The vanishing ideal sheaf of a curve `closure {η}` on `st.W`. -/
noncomputable abbrev curveIdeal {W : Scheme.{u}} (η : W) : W.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal ⟨closure ({η} : Set W), isClosed_closure⟩

/-- Regularity instance on `(curveIdeal η).subscheme` for an equimultiple curve in `st`. -/
theorem SubphaseState.isRegular_curveIdeal {m : ℕ} (st : SubphaseState S m)
    {η : st.W} (hη : η ∈ equimultipleCurves st.H m) :
    IsRegular (curveIdeal η).subscheme :=
  (isRegularCurve_iff_isRegular st.W η).mp (st.hregCurves η hη)

/-- Permissibility and non-containment of `X` for `curveIdeal η`. -/
theorem SubphaseState.curveIdeal_comap_ne_bot {m : ℕ} (st : SubphaseState S m)
    {η : st.W} (hη : η ∈ equimultipleCurves st.H m) :
    (curveIdeal η).comap st.ι ≠ ⊥ := by
  have _ : IsRegular (curveIdeal η).subscheme := st.isRegular_curveIdeal hη
  exact (permissible_regularCurve_of_maxMult st.H st.hmax st.isClosed hη.2 hη.1).1

/-- Single regular equimultiple curve blowup step on a `SubphaseState`. -/
noncomputable def SubphaseState.blowupCurve {m : ℕ} (hm : 2 ≤ m) (st : SubphaseState S m)
    (η : st.W) (hη : η ∈ equimultipleCurves st.H m) : SubphaseState S m :=
  let _ := st.H.isNoetherianW
  let _ := st.H.isRegularW
  let _ := st.H.isClosedImmersion
  let _ := st.H.isIntegralX
  let _ := st.hproper
  let _ : IsRegular (curveIdeal η).subscheme := st.isRegular_curveIdeal hη
  let hperm := permissible_regularCurve_of_maxMult st.H st.hmax st.isClosed hη.2 hη.1
  let hI : (curveIdeal η).comap st.ι ≠ ⊥ := hperm.1
  { W := (curveIdeal η).blowup
    X := ((curveIdeal η).comap st.ι).blowup
    ι := (curveIdeal η).blowupMap st.ι
    H := st.H.strictTransform (curveIdeal η) hI
    πS := (curveIdeal η).blowupToBase ≫ st.πS
    hproper := inferInstance
    hEq := st.hEq.blowup (curveIdeal η)
    hregX := st.hregX.strictTransform st.H (curveIdeal η) hI
    hD := st.hD.strictTransform st.H (curveIdeal η) hI
    hmax := fun w' ↦
      (multAt_strictTransform_le_of_isRegular_subscheme st.H (curveIdeal η) hI
        hperm.2.2.1 w').trans (st.hmax _)
    hregCurves := allEquimultipleCurvesRegular_of_curveBlowup st.H st.hEq hm st.hmax
      st.isClosed st.hregCurves hη hI }

/-- Explicit finite sequence of regular equimultiple curve blowups starting from `st₀` and ending
at `st₁`. -/
inductive CurveSeq {m : ℕ} (hm : 2 ≤ m) :
    SubphaseState S m → SubphaseState S m → Type (u + 1)
  | nil (st : SubphaseState S m) : CurveSeq hm st st
  | cons {st₀ st₁ : SubphaseState S m} (η : st₀.W) (hη : η ∈ equimultipleCurves st₀.H m)
      (tail : CurveSeq hm (st₀.blowupCurve hm η hη) st₁) : CurveSeq hm st₀ st₁

/-- Number of curve blowups in a `CurveSeq`. -/
noncomputable def CurveSeq.length {m : ℕ} {hm : 2 ≤ m} :
    ∀ {st₀ st₁ : SubphaseState S m}, CurveSeq hm st₀ st₁ → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons _ _ t => t.length + 1

/-- Composite ambient projection morphism `st₁.W ⟶ st₀.W` of a `CurveSeq`. -/
noncomputable def CurveSeq.proj {m : ℕ} {hm : 2 ≤ m} :
    ∀ {st₀ st₁ : SubphaseState S m}, CurveSeq hm st₀ st₁ → (st₁.W ⟶ st₀.W)
  | _, _, .nil _ => 𝟙 _
  | _, _, .cons η _ t => t.proj ≫ (curveIdeal η).blowupToBase

/-- Every `CurveSeq` yields an `IsEmbeddedBlowupTower`. -/
theorem CurveSeq.toTower {m : ℕ} {hm : 2 ≤ m} :
    ∀ {st₀ st₁ : SubphaseState S m}, CurveSeq hm st₀ st₁ → IsEmbeddedBlowupTower st₁.H st₀.H
  | _, _, .nil _ => .refl
  | st₀, _, .cons η hη t => by
    have _ : IsRegular (curveIdeal η).subscheme := st₀.isRegular_curveIdeal hη
    exact .step (curveIdeal η) (st₀.curveIdeal_comap_ne_bot hη) t.toTower

/-- Concatenation of two `CurveSeq`s. -/
noncomputable def CurveSeq.append {m : ℕ} {hm : 2 ≤ m} :
    ∀ {st₀ st₁ st₂ : SubphaseState S m},
      CurveSeq hm st₀ st₁ → CurveSeq hm st₁ st₂ → CurveSeq hm st₀ st₂
  | _, _, _, .nil _, s₂ => s₂
  | _, _, _, .cons η hη t, s₂ => .cons η hη (t.append s₂)

/-- `proj` commutes with `append`. -/
theorem CurveSeq.proj_append {m : ℕ} {hm : 2 ≤ m} :
    ∀ {st₀ st₁ st₂ : SubphaseState S m} (s₁ : CurveSeq hm st₀ st₁) (s₂ : CurveSeq hm st₁ st₂),
      (s₁.append s₂).proj = s₂.proj ≫ s₁.proj
  | _, _, _, .nil _, s₂ => by simp [CurveSeq.append, CurveSeq.proj]
  | _, _, _, .cons η hη t, s₂ => by
    dsimp only [CurveSeq.append, CurveSeq.proj]
    rw [CurveSeq.proj_append t s₂]
    exact Category.assoc s₂.proj t.proj (curveIdeal η).blowupToBase

/-- The `k`-th intermediate `SubphaseState` along a `CurveSeq` (clamped at `st₁` for
`k ≥ seq.length`). -/
noncomputable def CurveSeq.nthState {m : ℕ} {hm : 2 ≤ m} :
    ∀ {st₀ st₁ : SubphaseState S m}, CurveSeq hm st₀ st₁ → ℕ → SubphaseState S m
  | st₀, _, .nil _, _ => st₀
  | st₀, _, .cons _ _ _, 0 => st₀
  | _, _, .cons _ _ t, k + 1 => t.nthState k

/-- The `0`-th state of a `CurveSeq` is its starting state. -/
@[simp]
theorem CurveSeq.nthState_zero {m : ℕ} {hm : 2 ≤ m} :
    ∀ {st₀ st₁ : SubphaseState S m} (seq : CurveSeq hm st₀ st₁), seq.nthState 0 = st₀
  | _, _, .nil _ => rfl
  | _, _, .cons _ _ _ => rfl

/-- The `seq.length`-th state of a `CurveSeq` is its ending state. -/
@[simp]
theorem CurveSeq.nthState_length {m : ℕ} {hm : 2 ≤ m} :
    ∀ {st₀ st₁ : SubphaseState S m} (seq : CurveSeq hm st₀ st₁),
      seq.nthState seq.length = st₁
  | _, _, .nil _ => rfl
  | _, _, .cons _ _ t => t.nthState_length

/-- The `k`-th curve center blown up along `seq` (for `k < seq.length`). -/
noncomputable def CurveSeq.nthCenter {m : ℕ} {hm : 2 ≤ m} :
    ∀ {st₀ st₁ : SubphaseState S m} (seq : CurveSeq hm st₀ st₁) (k : ℕ) (_ : k < seq.length),
      (seq.nthState k).W
  | _, _, .nil _, _, hk => absurd hk (Nat.not_lt_zero _)
  | _, _, .cons η _ _, 0, _ => η
  | _, _, .cons _ _ t, k + 1, hk => t.nthCenter k (Nat.lt_of_succ_lt_succ hk)

theorem CurveSeq.nthCenter_mem {m : ℕ} {hm : 2 ≤ m} :
    ∀ {st₀ st₁ : SubphaseState S m} (seq : CurveSeq hm st₀ st₁) (k : ℕ) (hk : k < seq.length),
      seq.nthCenter k hk ∈ equimultipleCurves (seq.nthState k).H m
  | _, _, .nil _, _, hk => absurd hk (Nat.not_lt_zero _)
  | _, _, .cons _ hη _, 0, _ => hη
  | _, _, .cons _ _ t, k + 1, hk => t.nthCenter_mem k (Nat.lt_of_succ_lt_succ hk)

theorem CurveSeq.nthState_succ {m : ℕ} {hm : 2 ≤ m} :
    ∀ {st₀ st₁ : SubphaseState S m} (seq : CurveSeq hm st₀ st₁) (k : ℕ) (hk : k < seq.length),
      seq.nthState (k + 1) =
        (seq.nthState k).blowupCurve hm (seq.nthCenter k hk) (seq.nthCenter_mem k hk)
  | _, _, .nil _, _, hk => absurd hk (Nat.not_lt_zero _)
  | _, _, .cons _ _ t, 0, _ => t.nthState_zero
  | _, _, .cons _ _ t, k + 1, hk => t.nthState_succ k (Nat.lt_of_succ_lt_succ hk)

/-- Pairwise disjointness of equimultiple curve closures is preserved at every step of a
`CurveSeq`. -/
theorem CurveSeq.preservesDisjoint_nth {m : ℕ} {hm : 2 ≤ m} :
    ∀ {st₀ st₁ : SubphaseState S m} (seq : CurveSeq hm st₀ st₁),
      PairwiseDisjointCurves st₀.H m →
      ∀ k : ℕ, PairwiseDisjointCurves (seq.nthState k).H m
  | _, _, .nil _, hdisj, _ => hdisj
  | _, _, .cons _ _ _, hdisj, 0 => hdisj
  | st₀, _, .cons η hη t, hdisj, k + 1 => by
    have _ : IsRegular (curveIdeal η).subscheme := st₀.isRegular_curveIdeal hη
    have hdisj₁ : PairwiseDisjointCurves (st₀.blowupCurve hm η hη).H m :=
      (disjoint_equimultipleCurves_of_curveBlowup st₀.H st₀.hEq (by omega) st₀.hmax
        st₀.isClosed hdisj hη.2 hη.1 (st₀.curveIdeal_comap_ne_bot hη)).1
    exact t.preservesDisjoint_nth hdisj₁ k

theorem CurveSeq.preservesDisjoint {m : ℕ} {hm : 2 ≤ m}
    {st₀ st₁ : SubphaseState S m} (seq : CurveSeq hm st₀ st₁)
    (hdisj : PairwiseDisjointCurves st₀.H m) :
    PairwiseDisjointCurves st₁.H m :=
  seq.nthState_length ▸ seq.preservesDisjoint_nth hdisj seq.length

/-- Induction invariant for `blowupCurveList`: every equimultiple curve `η'` maps to an
equimultiple curve `seq.proj η'` in `st₀`, with a stalk isomorphism if `seq.proj η' ∉ L` and a 2D
point-blowup step if `seq.proj η' ∈ L`. -/
private def CurveListSpec {m : ℕ} {hm : 2 ≤ m} {st₀ st₁ : SubphaseState S m}
    (seq : CurveSeq hm st₀ st₁) (L : List st₀.W) : Prop :=
  ∀ η' ∈ equimultipleCurves st₁.H m,
    seq.proj η' ∈ equimultipleCurves st₀.H m ∧
    (seq.proj η' ∉ L →
      ∃ e : st₀.W.presheaf.stalk (seq.proj η') ≃+* st₁.W.presheaf.stalk η',
        e.toRingHom = (seq.proj.stalkMap η').hom ∧
        (st₀.ι.ker.stalkIdeal (seq.proj η')).map e.toRingHom = st₁.ι.ker.stalkIdeal η') ∧
    (seq.proj η' ∈ L →
      ∀ {f : st₀.W.presheaf.stalk (seq.proj η')} {f' : st₁.W.presheaf.stalk η'},
        st₀.ι.ker.stalkIdeal (seq.proj η') = Ideal.span {f} →
        st₁.ι.ker.stalkIdeal η' = Ideal.span {f'} →
        IsDim2PointBlowupStep m (seq.proj.stalkMap η').hom f f')

/-- Helper: if `e : R ≃+* T` transports `Ideal.span {f}` to `Ideal.span {g}` with `g ≠ 0` in a
domain `T`, then `e f = u * g` for a unit `u : T`. -/
private theorem exists_isUnit_mul_of_map_span_eq {R T : Type u} [CommRing R] [CommRing T]
    [IsDomain T] (e : R ≃+* T) {f : R} {g : T} (hg0 : g ≠ 0)
    (hmap : (Ideal.span {f}).map e.toRingHom = Ideal.span {g}) :
    ∃ u : T, IsUnit u ∧ e f = u * g := by
  have hspan : Ideal.span {e f} = Ideal.span {g} := by
    rw [← hmap, Ideal.map_span, Set.image_singleton]; rfl
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp (hspan ▸ Ideal.subset_span rfl)
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp (hspan.symm ▸ Ideal.subset_span rfl)
  have huv : u * v = 1 := by
    apply mul_left_cancel₀ hg0
    calc g * (u * v) = (g * u) * v := by ring
      _ = e f * v := by rw [hu]
      _ = g := hv.symm
      _ = g * 1 := (mul_one _).symm
  exact ⟨u, isUnit_iff_exists_inv.mpr ⟨v, huv⟩, by rw [hu, mul_comm]⟩

/-- Helper: two distinct coheight-2 points on a scheme of dimension `≤ 3` do not lie in each
other's closures. -/
private theorem notMem_support_curveIdeal_of_ne_coheight_two {W : Scheme.{u}}
    (hdim : topologicalKrullDim W ≤ 3) {ξ ζ : W}
    (hξ : Order.coheight ξ = 2) (hζ : Order.coheight ζ = 2) (hne : ζ ≠ ξ) :
    ζ ∉ ((curveIdeal ξ).support : Set W) := by
  intro hmem
  rw [curveIdeal, Scheme.IdealSheafData.coe_support_vanishingIdeal] at hmem
  have hlt := coheight_lt_of_specializes_ne_dim3 hdim (specializes_iff_mem_closure.mpr hmem)
    (Ne.symm hne)
  rw [hξ, hζ] at hlt
  exact lt_irrefl _ hlt

/-- Blow up a `Nodup` list `L` of equimultiple curves of `st₀` sequentially (lifting remaining
curves to their unique strict transforms outside each blown-up curve), guaranteeing
`CurveListSpec`. -/
private theorem exists_blowupCurveList {m : ℕ} (hm : 2 ≤ m) :
    ∀ (n : ℕ) {st₀ : SubphaseState S m} (L : List st₀.W) (_ : L.length = n) (_ : L.Nodup)
      (_ : ∀ ξ ∈ L, ξ ∈ equimultipleCurves st₀.H m),
      ∃ (st₁ : SubphaseState S m) (seq : CurveSeq hm st₀ st₁), CurveListSpec seq L := by
  intro n
  induction n with
  | zero =>
    intro st₀ L hlen _ _
    cases L with
    | nil =>
      refine ⟨st₀, .nil st₀, fun η' hη' ↦ ⟨hη', fun _ ↦ ?_, fun h ↦ absurd h List.not_mem_nil⟩⟩
      refine ⟨RingEquiv.refl _, ?_, ?_⟩
      · change RingHom.id _ = (Scheme.Hom.stalkMap (𝟙 st₀.W) η').hom
        simp only [Scheme.Hom.stalkMap_id]; rfl
      · change (st₀.ι.ker.stalkIdeal η').map (RingHom.id _) = st₀.ι.ker.stalkIdeal η'
        simp
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro st₀ L hlen hnodup hsub
    cases L with
    | nil => simp at hlen
    | cons ξ rest =>
      have hrest_len : rest.length = n := Nat.succ.inj (by simpa using hlen)
      have hξ : ξ ∈ equimultipleCurves st₀.H m := hsub ξ (by simp)
      have hξ_not_rest : ξ ∉ rest := (List.nodup_cons.mp hnodup).1
      have hrest_nodup : rest.Nodup := (List.nodup_cons.mp hnodup).2
      have hrest_sub : ∀ ζ ∈ rest, ζ ∈ equimultipleCurves st₀.H m :=
        fun ζ hζ ↦ hsub ζ (by simp [hζ])
      let st₁ := st₀.blowupCurve hm ξ hξ
      let I := curveIdeal ξ
      let π₁ : st₁.W ⟶ st₀.W := I.blowupToBase
      have _ := st₀.H.isNoetherianW
      have _ := st₀.H.isRegularW
      have _ := st₀.H.isClosedImmersion
      have _ := st₀.H.isIntegralX
      have _ : IsRegular I.subscheme := st₀.isRegular_curveIdeal hξ
      have hI : I.comap st₀.ι ≠ ⊥ := st₀.curveIdeal_comap_ne_bot hξ
      -- Lift each `ζ ∈ rest` uniquely through `π₁` over `Ucompl = I.support.compl`.
      let Ucompl : st₀.W.Opens := I.support.compl
      have hdisj : Disjoint (Ucompl : Set st₀.W) (I.support : Set st₀.W) := disjoint_compl_left
      have hisoU : IsIso (π₁ ∣_ Ucompl) :=
        I.isIso_blowupToBase_restrict_of_disjoint_support hdisj
      have hbase_eq : ∀ x : (π₁ ⁻¹ᵁ Ucompl).toScheme, ((π₁ ∣_ Ucompl) x).1 = π₁ x.1 := fun x ↦
        congrArg (fun g : (π₁ ⁻¹ᵁ Ucompl).toScheme ⟶ st₀.W ↦ g x) (morphismRestrict_ι π₁ Ucompl)
      have hlift_ex : ∀ ζ : st₀.W, ζ ∉ (I.support : Set st₀.W) →
          ∃! ζ₁ : st₁.W, π₁ ζ₁ = ζ := by
        intro ζ hζ_not
        let u : Ucompl.toScheme := ⟨ζ, hζ_not⟩
        let v : (π₁ ⁻¹ᵁ Ucompl).toScheme := (@inv _ _ _ _ (π₁ ∣_ Ucompl) hisoU) u
        have hinv : (π₁ ∣_ Ucompl) v = u :=
          congrArg (fun g : Ucompl.toScheme ⟶ Ucompl.toScheme ↦ g u)
            (@IsIso.inv_hom_id _ _ _ _ (π₁ ∣_ Ucompl) hisoU)
        refine ⟨v.1, (hbase_eq v).symm.trans (congrArg Subtype.val hinv), fun w hw ↦ ?_⟩
        have hwU : w ∈ π₁ ⁻¹ᵁ Ucompl := show π₁ w ∈ Ucompl from hw.symm ▸ hζ_not
        let xw : (π₁ ⁻¹ᵁ Ucompl).toScheme := ⟨w, hwU⟩
        have hinj := (π₁ ∣_ Ucompl).homeomorph.injective
        have hval_eq : ((π₁ ∣_ Ucompl) xw).1 = ((π₁ ∣_ Ucompl) v).1 :=
          (hbase_eq xw).trans (hw.trans (congrArg Subtype.val hinv.symm))
        exact congrArg Subtype.val (hinj (Subtype.ext hval_eq))
      have hrest_not_supp : ∀ ζ ∈ rest, ζ ∉ (I.support : Set st₀.W) := fun ζ hζ ↦
        notMem_support_curveIdeal_of_ne_coheight_two st₀.H.dimW hξ.2 (hrest_sub ζ hζ).2
          (fun heq ↦ hξ_not_rest (heq ▸ hζ))
      let rest₁ : List st₁.W :=
        rest.pmap (fun ζ hζ ↦ Classical.choose (hlift_ex ζ hζ)) hrest_not_supp
      have hπ₁_lift : ∀ (ζ : st₀.W) (hζ : ζ ∉ (I.support : Set st₀.W)),
          π₁ (Classical.choose (hlift_ex ζ hζ)) = ζ :=
        fun ζ hζ ↦ (Classical.choose_spec (hlift_ex ζ hζ)).1
      have hmem_rest₁_iff : ∀ η₁ : st₁.W, η₁ ∈ rest₁ ↔ π₁ η₁ ∈ rest := by
        intro η₁
        simp only [rest₁, List.mem_pmap]
        constructor
        · rintro ⟨ζ, hζ, rfl⟩
          rw [hπ₁_lift ζ (hrest_not_supp ζ hζ)]
          exact hζ
        · intro hmem
          refine ⟨π₁ η₁, hmem, ?_⟩
          exact ((Classical.choose_spec (hlift_ex (π₁ η₁) (hrest_not_supp _ hmem))).2 η₁ rfl).symm
      have hrest₁_nodup : rest₁.Nodup := by
        have hmap : rest₁.map π₁ = rest := by
          dsimp only [rest₁]
          rw [List.map_pmap]
          have heq : (fun ζ hζ ↦ π₁ (Classical.choose (hlift_ex ζ hζ))) =
              (fun ζ (_ : ζ ∉ (I.support : Set st₀.W)) ↦ ζ) := by
            funext ζ hζ; exact hπ₁_lift ζ hζ
          rw [heq, List.pmap_eq_map, List.map_id']
        exact List.Nodup.of_map π₁ (hmap.symm ▸ hrest_nodup)
      have hrest₁_sub : ∀ η₁ ∈ rest₁, η₁ ∈ equimultipleCurves st₁.H m := by
        intro η₁ hη₁
        have hπ_mem : π₁ η₁ ∈ rest := (hmem_rest₁_iff η₁).mp hη₁
        have hπ_not : π₁ η₁ ∉ (I.support : Set st₀.W) := hrest_not_supp _ hπ_mem
        have hπ_cur : π₁ η₁ ∈ equimultipleCurves st₀.H m := hrest_sub _ hπ_mem
        obtain ⟨e, -, -, -⟩ := stalkIso_of_notMem_support st₀.ι I hπ_not
        have hco₁ : Order.coheight η₁ = 2 := by
          have hdim_eq : ringKrullDim (st₀.W.presheaf.stalk (π₁ η₁)) =
              ringKrullDim (st₁.W.presheaf.stalk η₁) := ringKrullDim_eq_of_ringEquiv e
          rw [ringKrullDim_stalk_eq_coheight (π₁ η₁), ringKrullDim_stalk_eq_coheight η₁,
            hπ_cur.2] at hdim_eq
          exact WithBot.coe_injective hdim_eq.symm
        have hmult₁ : multAt st₁.H η₁ = multAt st₀.H (π₁ η₁) :=
          multAt_strictTransform_eq_of_notMem_support st₀.H I hI hπ_not
        refine ⟨?_, hco₁⟩
        rw [mem_equimultipleLocus_iff, hmult₁]
        exact (mem_equimultipleLocus_iff st₀.H m _).mp hπ_cur.1
      have hrest₁_len : rest₁.length = n := by simp [rest₁, hrest_len]
      obtain ⟨st₂, tail, htail_spec⟩ := ih rest₁ hrest₁_len hrest₁_nodup hrest₁_sub
      refine ⟨st₂, .cons ξ hξ tail, fun η' hη' ↦ ?_⟩
      obtain ⟨hη₁_cur, htail_not, htail_in⟩ := htail_spec η' hη'
      let η₁ : st₁.W := tail.proj η'
      have hproj_eq : (CurveSeq.cons ξ hξ tail).proj η' = π₁ η₁ := rfl
      have hnot_vert := notMem_equimultipleLocus_vertical_curveBlowup st₀.H (by omega)
        st₀.hmax st₀.isClosed hξ.2 hξ.1 hI hη₁_cur.2 hη₁_cur.1
      have hη₀_co : Order.coheight (π₁ η₁) = 2 := hnot_vert.1
      have hη₀_mem : π₁ η₁ ∈ equimultipleLocus st₀.H m := hnot_vert.2
      have hη₀_cur : (CurveSeq.cons ξ hξ tail).proj η' ∈ equimultipleCurves st₀.H m :=
        ⟨hη₀_mem, hη₀_co⟩
      have hstalk_comp : ((CurveSeq.cons ξ hξ tail).proj.stalkMap η').hom =
          (tail.proj.stalkMap η').hom.comp (π₁.stalkMap η₁).hom := by
        change ((tail.proj ≫ π₁).stalkMap η').hom = _
        rw [Scheme.Hom.stalkMap_comp]
        rfl
      refine ⟨hη₀_cur, fun hnotL ↦ ?_, fun hinL ↦ ?_⟩
      · -- Case `π₁ η₁ ∉ ξ :: rest`: both `π₁` and `tail.proj` are stalk isos.
        have hne_ξ : π₁ η₁ ≠ ξ := fun h ↦ hnotL (by simp [hproj_eq, h])
        have hnot_rest : π₁ η₁ ∉ rest := fun h ↦ hnotL (by simp [hproj_eq, h])
        have hnot_supp : π₁ η₁ ∉ (I.support : Set st₀.W) :=
          notMem_support_curveIdeal_of_ne_coheight_two st₀.H.dimW hξ.2 hη₀_co hne_ξ
        have hη₁_not_rest₁ : η₁ ∉ rest₁ := fun h ↦ hnot_rest ((hmem_rest₁_iff η₁).mp h)
        obtain ⟨e₁, he₁_hom, he₁_ker, -⟩ := stalkIso_of_notMem_support st₀.ι I hnot_supp
        let e₁' : st₀.W.presheaf.stalk (π₁ η₁) ≃+* st₁.W.presheaf.stalk η₁ := e₁
        have he₁'_hom : e₁'.toRingHom = (π₁.stalkMap η₁).hom := he₁_hom
        have he₁'_ker :
            (st₀.ι.ker.stalkIdeal (π₁ η₁)).map e₁'.toRingHom = st₁.ι.ker.stalkIdeal η₁ := he₁_ker
        obtain ⟨e₂, he₂_hom, he₂_ker⟩ := htail_not hη₁_not_rest₁
        refine ⟨e₁'.trans e₂, ?_, ?_⟩
        · rw [hstalk_comp, ← he₁'_hom, ← he₂_hom]; rfl
        · change (st₀.ι.ker.stalkIdeal (π₁ η₁)).map (e₂.toRingHom.comp e₁'.toRingHom) = _
          rw [← Ideal.map_map, he₁'_ker, he₂_ker]
      · -- Case `π₁ η₁ ∈ ξ :: rest`: split into `π₁ η₁ = ξ` vs `π₁ η₁ ∈ rest`.
        intro f f' hf hf'
        have hf_eq : st₀.ι.ker.stalkIdeal (π₁ η₁) = Ideal.span {f} := hf
        rw [hproj_eq, List.mem_cons] at hinL
        rcases hinL with hEq_ξ | hIn_rest
        · -- `π₁ η₁ = ξ`: `π₁` is a 2D point-blowup step at `η₁`, and `tail.proj` is a stalk iso!
          have hη₁_not_rest₁ : η₁ ∉ rest₁ := fun h ↦
            hξ_not_rest (hEq_ξ ▸ (hmem_rest₁_iff η₁).mp h)
          obtain ⟨e₂, he₂_hom, he₂_ker⟩ := htail_not hη₁_not_rest₁
          obtain ⟨f₁, hf₁⟩ := st₁.H.locallyPrincipal η₁
          have hI_η₀ : I.stalkIdeal (π₁ η₁) = maximalIdeal (st₀.W.presheaf.stalk (π₁ η₁)) := by
            rw [hEq_ξ]; exact stalkIdeal_vanishingIdeal_closure_singleton_self ξ
          have hdim_η₀ : ringKrullDim (st₀.W.presheaf.stalk (π₁ η₁)) = 2 := by
            rw [ringKrullDim_stalk_eq_coheight (π₁ η₁), hη₀_co]; rfl
          have hdim_η₁ : ringKrullDim (st₁.W.presheaf.stalk η₁) = 2 := by
            rw [ringKrullDim_stalk_eq_coheight η₁, hη₁_cur.2]; rfl
          have hmult_η₀ : multAt st₀.H (π₁ η₁) = m :=
            le_antisymm (st₀.hmax (π₁ η₁)) hη₀_mem
          have hη₁_range : η₁ ∈ Set.range st₁.ι :=
            (one_le_multAt_iff st₁.H η₁).mp (le_trans (by omega) hη₁_cur.1)
          have hstep₁ : IsDim2PointBlowupStep m (π₁.stalkMap η₁).hom f f₁ :=
            exists_dim2_pointStep_chart_data st₀.H I hI hη₁_range hI_η₀ hdim_η₀ hdim_η₁
              hmult_η₀ hf_eq hf₁
          have _ := st₂.H.isRegularW.isRegularLocalRing_stalk η'
          have _ := st₁.H.isRegularW.isRegularLocalRing_stalk η₁
          have _ := st₀.H.isRegularW.isRegularLocalRing_stalk (π₁ η₁)
          have hf'0 : f' ≠ 0 := fun h0 ↦
            st₂.H.ker_stalkIdeal_ne_bot η' (by rw [hf', h0, Ideal.span_singleton_zero])
          obtain ⟨v, hv, hv_eq⟩ := exists_isUnit_mul_of_map_span_eq e₂ hf'0 (by
            rw [← hf₁, he₂_ker, hf'])
          rw [hstalk_comp, ← he₂_hom]
          exact hstep₁.comp_equiv_right e₂ hv hv_eq
        · -- `π₁ η₁ ∈ rest`: `π₁` is a stalk iso, and `tail.proj` is a 2D point-blowup step!
          have hη₁_in_rest₁ : η₁ ∈ rest₁ := (hmem_rest₁_iff η₁).mpr hIn_rest
          have hnot_supp : π₁ η₁ ∉ (I.support : Set st₀.W) := hrest_not_supp _ hIn_rest
          obtain ⟨e₁, he₁_hom, he₁_ker, -⟩ := stalkIso_of_notMem_support st₀.ι I hnot_supp
          let e₁' : st₀.W.presheaf.stalk (π₁ η₁) ≃+* st₁.W.presheaf.stalk η₁ := e₁
          have he₁'_hom : e₁'.toRingHom = (π₁.stalkMap η₁).hom := he₁_hom
          have he₁'_ker :
              (st₀.ι.ker.stalkIdeal (π₁ η₁)).map e₁'.toRingHom = st₁.ι.ker.stalkIdeal η₁ := he₁_ker
          obtain ⟨f₁, hf₁⟩ := st₁.H.locallyPrincipal η₁
          have hstep₂ : IsDim2PointBlowupStep m (tail.proj.stalkMap η').hom f₁ f' :=
            htail_in hη₁_in_rest₁ hf₁ hf'
          have _ := st₂.H.isRegularW.isRegularLocalRing_stalk η'
          have _ := st₁.H.isRegularW.isRegularLocalRing_stalk η₁
          have _ := st₀.H.isRegularW.isRegularLocalRing_stalk (π₁ η₁)
          have hf₁0 : f₁ ≠ 0 := fun h0 ↦
            st₁.H.ker_stalkIdeal_ne_bot η₁ (by rw [hf₁, h0, Ideal.span_singleton_zero])
          let f₀ : st₀.W.presheaf.stalk (π₁ η₁) := f
          have hmap_span : (Ideal.span {f₀}).map e₁'.toRingHom = Ideal.span {f₁} :=
            (congrArg (Ideal.map e₁'.toRingHom) hf_eq.symm).trans (he₁'_ker.trans hf₁)
          obtain ⟨v, hv, hv_eq⟩ := exists_isUnit_mul_of_map_span_eq e₁' hf₁0 hmap_span
          rw [hstalk_comp, ← he₁'_hom]
          exact hstep₂.comp_equiv_left e₁' hv hv_eq

/-- One full Subphase 1a round: blow up all equimultiple curves of `st₀` (finitely many), so every
equimultiple curve `η'` in `st₁` undergoes a genuine 2D point-blowup step from `seq.proj η'`. -/
private theorem exists_blowupAllCurvesRound {m : ℕ} (hm : 2 ≤ m) (st₀ : SubphaseState S m) :
    ∃ (st₁ : SubphaseState S m) (seq : CurveSeq hm st₀ st₁),
      ∀ η' ∈ equimultipleCurves st₁.H m,
        seq.proj η' ∈ equimultipleCurves st₀.H m ∧
        ∀ {f : st₀.W.presheaf.stalk (seq.proj η')} {f' : st₁.W.presheaf.stalk η'},
          st₀.ι.ker.stalkIdeal (seq.proj η') = Ideal.span {f} →
          st₁.ι.ker.stalkIdeal η' = Ideal.span {f'} →
          IsDim2PointBlowupStep m (seq.proj.stalkMap η').hom f f' := by
  have hfin : (equimultipleCurves st₀.H m).Finite :=
    finite_equimultipleCurves st₀.H hm st₀.isClosed
  let L : List st₀.W := hfin.toFinset.toList
  have hnodup : L.Nodup := Finset.nodup_toList _
  have hsub : ∀ ξ ∈ L, ξ ∈ equimultipleCurves st₀.H m := fun ξ hξ ↦
    hfin.mem_toFinset.mp (Finset.mem_toList.mp hξ)
  obtain ⟨st₁, seq, hspec⟩ := exists_blowupCurveList (st₀ := st₀) hm L.length L rfl hnodup hsub
  refine ⟨st₁, seq, fun η' hη' ↦ ?_⟩
  obtain ⟨hmem, -, hstep⟩ := hspec η' hη'
  exact ⟨hmem, hstep (Finset.mem_toList.mpr (hfin.mem_toFinset.mpr hmem))⟩

end CurveSequences

/-! ### Section 4: Finite-Level König's Lemma and Subphase 1a Termination -/

section Termination

/-- Existence of a chain of length `k` starting from `x ∈ V r` along maps `p`. -/
private def HasChainOfLen {α : ℕ → Type u} (V : ∀ n, Set (α n))
    (p : ∀ n, α (n + 1) → α n) : (r : ℕ) → α r → ℕ → Prop
  | r, x, 0 => x ∈ V r
  | r, x, k + 1 => x ∈ V r ∧ ∃ y, p r y = x ∧ HasChainOfLen V p (r + 1) y k

private theorem HasChainOfLen.mono {α : ℕ → Type u} {V : ∀ n, Set (α n)}
    {p : ∀ n, α (n + 1) → α n} :
    ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → ∀ {r : ℕ} {x : α r},
      HasChainOfLen V p r x k₂ → HasChainOfLen V p r x k₁
  | 0, 0, _, _, _, h => h
  | 0, _ + 1, _, _, _, h => h.1
  | _ + 1, 0, hle, _, _, _ => absurd hle (Nat.not_succ_le_zero _)
  | _ + 1, _ + 1, hle, _, _, ⟨hx, y, hy, htail⟩ =>
    ⟨hx, y, hy, HasChainOfLen.mono (Nat.le_of_succ_le_succ hle) htail⟩

private theorem exists_hasChainOfLen {α : ℕ → Type u} {V : ∀ n, Set (α n)}
    {p : ∀ n, α (n + 1) → α n} (hne : ∀ n, (V n).Nonempty)
    (hmaps : ∀ n x, x ∈ V (n + 1) → p n x ∈ V n) :
    ∀ (k r : ℕ), ∃ x : α r, HasChainOfLen V p r x k
  | 0, r => hne r
  | k + 1, r => by
    obtain ⟨y, hy⟩ := exists_hasChainOfLen hne hmaps k (r + 1)
    have hyV : y ∈ V (r + 1) := HasChainOfLen.mono (Nat.zero_le k) hy
    exact ⟨p r y, hmaps r y hyV, y, rfl, hy⟩

/-- Finite-level König's lemma: given nonempty finite sets `V n ⊆ α n` with maps
`p n : V (n + 1) → V n`, there exists an infinite compatible chain `x n ∈ V n` with
`p n (x (n + 1)) = x n`. -/
private theorem exists_infinite_chain_of_finite_levels {α : ℕ → Type u} {V : ∀ n, Set (α n)}
    {p : ∀ n, α (n + 1) → α n}
    (hfin : ∀ n, (V n).Finite) (hne : ∀ n, (V n).Nonempty)
    (hmaps : ∀ n x, x ∈ V (n + 1) → p n x ∈ V n) :
    ∃ x : ∀ n, α n, (∀ n, x n ∈ V n) ∧ (∀ n, p n (x (n + 1)) = x n) := by
  have hbase : ∃ x₀ : α 0, ∀ k : ℕ, HasChainOfLen V p 0 x₀ k := by
    let f : ℕ → V 0 := fun k ↦
      let h := exists_hasChainOfLen hne hmaps k 0
      ⟨Classical.choose h, HasChainOfLen.mono (Nat.zero_le k) (Classical.choose_spec h)⟩
    have _ : Finite (V 0) := (hfin 0).to_subtype
    obtain ⟨⟨x₀, hx₀⟩, hinf⟩ := Finite.exists_infinite_fiber f
    have hinf_set : (f ⁻¹' {⟨x₀, hx₀⟩}).Infinite := Set.infinite_coe_iff.mp hinf
    refine ⟨x₀, fun k ↦ ?_⟩
    obtain ⟨N, hN_mem, hN_gt⟩ := hinf_set.exists_gt k
    have hEq : Classical.choose (exists_hasChainOfLen hne hmaps N 0) = x₀ :=
      congrArg Subtype.val hN_mem
    exact HasChainOfLen.mono (Nat.le_of_lt hN_gt)
      (hEq ▸ Classical.choose_spec (exists_hasChainOfLen hne hmaps N 0))
  have hstep : ∀ (r : ℕ) (x : α r), (∀ k, HasChainOfLen V p r x k) →
      ∃ y : α (r + 1), p r y = x ∧ ∀ k, HasChainOfLen V p (r + 1) y k := by
    intro r x hx
    let g : ℕ → V (r + 1) := fun k ↦
      let h := (hx (k + 1)).2
      ⟨Classical.choose h, HasChainOfLen.mono (Nat.zero_le k) (Classical.choose_spec h).2⟩
    have _ : Finite (V (r + 1)) := (hfin (r + 1)).to_subtype
    obtain ⟨⟨y, hy⟩, hinf⟩ := Finite.exists_infinite_fiber g
    have hinf_set : (g ⁻¹' {⟨y, hy⟩}).Infinite := Set.infinite_coe_iff.mp hinf
    obtain ⟨k₀, hk₀⟩ := hinf_set.nonempty
    have hpy : p r y = x := by
      have hEq : Classical.choose (hx (k₀ + 1)).2 = y := congrArg Subtype.val hk₀
      exact hEq ▸ (Classical.choose_spec (hx (k₀ + 1)).2).1
    refine ⟨y, hpy, fun k ↦ ?_⟩
    obtain ⟨N, hN_mem, hN_gt⟩ := hinf_set.exists_gt k
    have hEq : Classical.choose (hx (N + 1)).2 = y := congrArg Subtype.val hN_mem
    exact HasChainOfLen.mono (Nat.le_of_lt hN_gt)
      (hEq ▸ (Classical.choose_spec (hx (N + 1)).2).2)
  let ch : ∀ n, {x : α n // ∀ k, HasChainOfLen V p n x k} :=
    Nat.rec ⟨Classical.choose hbase, Classical.choose_spec hbase⟩
      (fun r cur ↦ ⟨Classical.choose (hstep r cur.1 cur.2),
        (Classical.choose_spec (hstep r cur.1 cur.2)).2⟩)
  refine ⟨fun n ↦ (ch n).1, fun n ↦ (ch n).2 0, fun n ↦ ?_⟩
  exact (Classical.choose_spec (hstep n (ch n).1 (ch n).2)).1

/-- **Subphase 1a Termination (Elimination of Regular Equimultiple Curves)**:
starting from any `st₀ : SubphaseState S m` (`2 ≤ m`), there exists a finite sequence
`seq : CurveSeq hm st₀ st₁` of regular equimultiple curve blowups reaching a state `st₁` whose
equimultiple locus `equimultipleLocus st₁.H m` is 0-dimensional (every point is closed). -/
theorem exists_curveSeq_zeroDim {S : Type u} [CommRing S] [IsLocalRing S] [IsNoetherianRing S]
    [IsAdicComplete (maximalIdeal S) S] {m : ℕ} (hm : 2 ≤ m) (st₀ : SubphaseState S m) :
    ∃ (st₁ : SubphaseState S m) (_ : CurveSeq hm st₀ st₁),
      ∀ z ∈ equimultipleLocus st₁.H m, IsClosed ({z} : Set st₁.W) := by
  have hzero_of_empty : ∀ (st : SubphaseState S m),
      equimultipleCurves st.H m = ∅ →
      ∀ z ∈ equimultipleLocus st.H m, IsClosed ({z} : Set st.W) := by
    intro st hemp z hz
    have hge2 := PaperLib.AlgebraicGeometry.coheight_ge_two_of_mem_equimultipleLocus st.H hm hz
    have hle3 : Order.coheight z ≤ 3 :=
      WithBot.coe_le_coe.mp ((TauCeti.coheight_le_topologicalKrullDim z).trans st.H.dimW)
    have hne2 : Order.coheight z ≠ 2 := fun h2 ↦
      Set.eq_empty_iff_forall_notMem.mp hemp z ⟨hz, h2⟩
    have hco3 : Order.coheight z = 3 := by
      have hgt2 : (2 : ℕ∞) < Order.coheight z := lt_of_le_of_ne hge2 (Ne.symm hne2)
      exact le_antisymm hle3 (Order.succ_le_of_lt hgt2)
    exact isClosed_singleton_of_coheight_three st.H.dimW hco3
  let stepRec : ∀ n : ℕ, Σ (st : SubphaseState S m), CurveSeq hm st₀ st :=
    Nat.rec ⟨st₀, .nil st₀⟩ fun _ cur ↦
      let h := exists_blowupAllCurvesRound hm cur.1
      ⟨Classical.choose h, cur.2.append (Classical.choose (Classical.choose_spec h))⟩
  by_cases hex : ∃ n : ℕ, equimultipleCurves (stepRec n).1.H m = ∅
  · obtain ⟨n, hn⟩ := hex
    exact ⟨(stepRec n).1, (stepRec n).2, hzero_of_empty (stepRec n).1 hn⟩
  · exfalso
    push Not at hex
    let st : ℕ → SubphaseState S m := fun n ↦ (stepRec n).1
    let rSeq : ∀ n : ℕ, CurveSeq hm (st n) (st (n + 1)) := fun n ↦
      Classical.choose (Classical.choose_spec (exists_blowupAllCurvesRound hm (st n)))
    have hrSpec : ∀ n : ℕ, ∀ η' ∈ equimultipleCurves (st (n + 1)).H m,
        (rSeq n).proj η' ∈ equimultipleCurves (st n).H m ∧
        ∀ {f : (st n).W.presheaf.stalk ((rSeq n).proj η')}
          {f' : (st (n + 1)).W.presheaf.stalk η'},
          (st n).ι.ker.stalkIdeal ((rSeq n).proj η') = Ideal.span {f} →
          (st (n + 1)).ι.ker.stalkIdeal η' = Ideal.span {f'} →
          IsDim2PointBlowupStep m ((rSeq n).proj.stalkMap η').hom f f' := fun n ↦
      Classical.choose_spec (Classical.choose_spec (exists_blowupAllCurvesRound hm (st n)))
    let V : ∀ n, Set (st n).W := fun n ↦ equimultipleCurves (st n).H m
    have hfin : ∀ n, (V n).Finite := fun n ↦
      finite_equimultipleCurves (st n).H hm (st n).isClosed
    have hne : ∀ n, (V n).Nonempty := hex
    have hmaps : ∀ n x, x ∈ V (n + 1) → (rSeq n).proj x ∈ V n := fun n x hx ↦
      (hrSpec n x hx).1
    obtain ⟨η, hη_mem, hη_proj⟩ := exists_infinite_chain_of_finite_levels hfin hne hmaps
    -- Assemble the 2D regular local ring chain for `no_infinite_dim2_pointBlowup_chain`.
    let A : ℕ → Type u := fun n ↦ (st n).W.presheaf.stalk (η n)
    let _ : ∀ n, CommRing (A n) := fun n ↦ inferInstance
    let _ : ∀ n, IsRegularLocalRing (A n) := fun n ↦
      (st n).H.isRegularW.isRegularLocalRing_stalk (η n)
    have hdim : ∀ n, ringKrullDim (A n) = 2 := fun n ↦ by
      rw [ringKrullDim_stalk_eq_coheight (η n), (hη_mem n).2]; rfl
    let cIso : ∀ n, (st n).W.presheaf.stalk (η n) ≃+*
        (st n).W.presheaf.stalk ((rSeq n).proj (η (n + 1))) := fun n ↦
      ((st n).W.presheaf.stalkCongr (Inseparable.of_eq (hη_proj n).symm)).commRingCatIsoToRingEquiv
    let φ : ∀ n, A n →+* A (n + 1) := fun n ↦
      ((rSeq n).proj.stalkMap (η (n + 1))).hom.comp (cIso n).toRingHom
    have hloc : ∀ n, IsLocalHom (φ n) := fun n ↦
      ⟨fun a ha ↦ by
        have h1 : IsUnit ((cIso n) a) :=
          IsLocalHom.map_nonunit (f := ((rSeq n).proj.stalkMap (η (n + 1))).hom) ((cIso n) a) ha
        simpa using h1.map (cIso n).symm.toRingHom⟩
    let _ := hloc
    let f : ∀ n, A n := fun n ↦ Classical.choose ((st n).H.locallyPrincipal (η n))
    have hf : ∀ n, (st n).ι.ker.stalkIdeal (η n) = Ideal.span {f n} := fun n ↦
      Classical.choose_spec ((st n).H.locallyPrincipal (η n))
    have hord : ∀ n, f n ≠ 0 ∧ ordMax (f n) = m := fun n ↦ by
      have hf0 : f n ≠ 0 := fun h0 ↦
        (st n).H.ker_stalkIdeal_ne_bot (η n) (by rw [hf n, h0, Ideal.span_singleton_zero])
      have hmult : multAt (st n).H (η n) = m :=
        le_antisymm ((st n).hmax (η n)) (hη_mem n).1
      exact ⟨hf0, by rw [← multAt_eq_ordMax (st n).H (η n) (hf n), hmult]⟩
    have hη0_range : η 0 ∈ Set.range (st 0).ι :=
      (one_le_multAt_iff (st 0).H (η 0)).mp (by
        have := (hη_mem 0).1; rw [mem_equimultipleLocus_iff] at this; omega)
    have hf0_prime : Prime (f 0) := by
      have _ := (st 0).H.isIntegralX
      have _ := (st 0).H.isClosedImmersion
      exact (Ideal.span_singleton_prime (hord 0).1).mp
        (hf 0 ▸ isPrime_stalkIdeal_of_mem_range (st 0).ι hη0_range)
    have hE0 : ∃ E : Derivation ℤ (A 0) (A 0), E (f 0) ∉ Ideal.span {f 0} :=
      (st 0).hD (η 0) hη0_range (f 0) (hf 0)
    have hstep_chain : ∀ n, IsDim2PointBlowupStep m (φ n) (f n) (f (n + 1)) := by
      intro n
      have hker_tr : ((st n).ι.ker.stalkIdeal (η n)).map (cIso n).toRingHom =
          (st n).ι.ker.stalkIdeal ((rSeq n).proj (η (n + 1))) :=
        stalkIdeal_map_stalkCongr' (st n).ι.ker (hη_proj n)
      have hf_tr : (st n).ι.ker.stalkIdeal ((rSeq n).proj (η (n + 1))) =
          Ideal.span {(cIso n) (f n)} := by
        rw [← hker_tr, hf n, Ideal.map_span, Set.image_singleton]; rfl
      have hbase := (hrSpec n (η (n + 1)) (hη_mem (n + 1))).2 hf_tr (hf (n + 1))
      exact hbase.comp_equiv_left (cIso n) isUnit_one (one_mul _).symm
    exact no_infinite_dim2_pointBlowup_chain A hdim φ f hm hord hf0_prime hE0 hstep_chain

end Termination

end AlgebraicGeometry
