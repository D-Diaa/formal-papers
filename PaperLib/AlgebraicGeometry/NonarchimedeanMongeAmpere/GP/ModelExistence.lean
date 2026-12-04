module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.ModelSpreading
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.NoetherianNagata
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ProperModel
public import TauCeti.AlgebraicGeometry.Compactification.Basic

import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Valuation.ValuationRing
import TauCeti.AlgebraicGeometry.Compactification.BaseChange
import TauCeti.AlgebraicGeometry.Compactification.DenseReplacement.Basic
import TauCeti.AlgebraicGeometry.Compactification.SourceIso

/-!
# Existence of Integral Proper Flat Models Over `Spec K°`

Every integral proper variety `X` over a nontrivially normed ultrametric field `K` admits a dense
compactification over `Spec K°`, and every such dense compactification yields an integral proper
flat model `(𝒳, j)` of `X` over `Spec K°`.

## Main results

- `AlgebraicGeometry.flat_of_isIntegral_over_valuationSubring`
- `AlgebraicGeometry.gp_isProperFlatModelOver_of_denseCompactification`
- `AlgebraicGeometry.exists_denseCompactification_over_valuationSubring`
- `AlgebraicGeometry.gp_exists_isProperFlatModelOver`
-/

public section

universe u

open CategoryTheory Limits TopologicalSpace

namespace AlgebraicGeometry

section ModelExistence

/-- An integral scheme over `Spec K°` whose generic fiber is nonempty (witnessed by a morphism from
an integral `K`-scheme) is flat over `Spec K°`. -/
theorem flat_of_isIntegral_over_valuationSubring (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))]
    [Scheme.Over 𝒳 (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] [IsIntegral 𝒳] (j : X ⟶ 𝒳)
    (hj : j ≫ (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) =
      (X ↘ Spec (.of K)) ≫ NormedField.specValuationSubringMap K) :
    Flat (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) := by
  let R := NormedField.valuationSubring K
  let p : 𝒳 ⟶ Spec (.of R) := 𝒳 ↘ Spec (.of R)
  have hp_gen : (p (genericPoint 𝒳)).asIdeal = ⊥ := by
    have hsp : p (genericPoint 𝒳) ⤳ p (j (genericPoint X)) :=
      (genericPoint_specializes (j (genericPoint X))).map p.continuous
    have hImg : p (j (genericPoint X)) =
        NormedField.specValuationSubringMap K ((X ↘ Spec (.of K)) (genericPoint X)) :=
      congrArg (fun g : X ⟶ Spec (.of R) ↦ g (genericPoint X)) hj
    have hbot : (NormedField.specValuationSubringMap K
        ((X ↘ Spec (.of K)) (genericPoint X))).asIdeal = ⊥ := by
      have hq : ((X ↘ Spec (.of K)) (genericPoint X)).asIdeal = ⊥ :=
        (Ideal.eq_bot_or_top _).resolve_right
          ((X ↘ Spec (.of K)) (genericPoint X)).isPrime.ne_top
      rw [NormedField.specValuationSubringMap_def]
      change Ideal.comap R.subtype ((X ↘ Spec (.of K)) (genericPoint X)).asIdeal = ⊥
      rw [hq]
      ext r
      simp only [Ideal.mem_comap, Ideal.mem_bot]
      exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
    rw [hImg] at hsp
    have hle : (p (genericPoint 𝒳)).asIdeal ≤
        (NormedField.specValuationSubringMap K ((X ↘ Spec (.of K)) (genericPoint X))).asIdeal :=
      (PrimeSpectrum.le_iff_specializes (p (genericPoint 𝒳)) _).mpr hsp
    rw [hbot] at hle
    exact le_antisymm hle bot_le
  have _ : IsZariskiLocalAtSource @Flat.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @Flat.{u})
  refine (IsZariskiLocalAtSource.iff_of_openCover (P := @Flat.{u}) 𝒳.affineCover).mpr fun x ↦ ?_
  let U := 𝒳.affineCover.X x
  let fₓ : U ⟶ 𝒳 := 𝒳.affineCover.f x
  let e : U ≅ Spec Γ(U, ⊤) := U.isoSpec
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (e.inv ≫ fₓ ≫ p)
  have hFlatSpec : Flat (Spec.map φ) := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat.{u})]
    let _ : Algebra R Γ(U, ⊤) := φ.hom.toAlgebra
    change Module.Flat R Γ(U, ⊤)
    by_cases hU : Nonempty U
    · obtain ⟨y₀⟩ := hU
      have _ : Nonempty U := ⟨y₀⟩
      have _ : Nonempty (Spec Γ(U, ⊤)) := ⟨e.hom y₀⟩
      have _ : IsIntegral U := isIntegral_of_isOpenImmersion fₓ
      have _ : IsIntegral (Spec Γ(U, ⊤)) := isIntegral_of_isOpenImmersion e.inv
      have _ : IsDomain Γ(U, ⊤) := (affine_isIntegral_iff Γ(U, ⊤)).mp inferInstance
      have hgen_mem : genericPoint 𝒳 ∈ Set.range fₓ :=
        (genericPoint_specializes (fₓ y₀)).mem_open fₓ.isOpenEmbedding.isOpen_range ⟨y₀, rfl⟩
      obtain ⟨ηₓ, hηₓ⟩ := hgen_mem
      let η' : Spec Γ(U, ⊤) := e.hom ηₓ
      have hφ_inj : Function.Injective φ.hom := by
        rw [RingHom.injective_iff_ker_eq_bot]
        have hcomap : ((Spec.map φ) η').asIdeal = ⊥ := by
          have h1 : (Spec.map φ) η' = (e.inv ≫ fₓ ≫ p) η' := congrArg (fun g ↦ g η') hφ
          rw [h1]
          have h2 : e.inv η' = ηₓ :=
            congrArg (fun g : U ⟶ U ↦ g ηₓ) e.hom_inv_id
          change (p (fₓ (e.inv η'))).asIdeal = ⊥
          rw [h2, hηₓ, hp_gen]
        have hker_le : RingHom.ker φ.hom ≤ Ideal.comap φ.hom η'.asIdeal := fun r hr ↦ by
          rw [Ideal.mem_comap, RingHom.mem_ker.mp hr]
          exact η'.asIdeal.zero_mem
        exact le_antisymm (hker_le.trans hcomap.le) bot_le
      rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout]
      refine eq_bot_iff.mpr fun s hs ↦ ?_
      obtain ⟨⟨r, hr⟩, hrs⟩ := hs
      have hr0 : r ≠ 0 := nonZeroDivisors.ne_zero hr
      have hmul : φ.hom r * s = 0 := hrs
      have hφr0 : φ.hom r ≠ 0 := fun h ↦ hr0 (hφ_inj (h.trans (map_zero φ.hom).symm))
      exact (mul_eq_zero.mp hmul).resolve_left hφr0
    · have _ : Subsingleton Γ(U, ⊤) := not_nontrivial_iff_subsingleton.mp fun _ ↦ by
        obtain ⟨m, hm⟩ := Ideal.exists_maximal Γ(U, ⊤)
        exact hU ⟨e.inv ⟨m, hm.isPrime⟩⟩
      infer_instance
  have hcomp : fₓ ≫ p = e.hom ≫ Spec.map φ := by
    rw [hφ, Iso.hom_inv_id_assoc]
  change Flat (fₓ ≫ p)
  rw [hcomp]
  exact Flat.comp e.hom (Spec.map φ)

/-- Every dense compactification of `(X ↘ Spec K) ≫ specValuationSubringMap K` for an integral
proper `K`-variety `X` yields an integral proper flat model of `X` over `Spec K°`. -/
theorem gp_isProperFlatModelOver_of_denseCompactification (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] {X : Scheme.{u}} [Scheme.Over X (Spec (.of K))]
    [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
    (C : TauCeti.DenseCompactification
      ((X ↘ Spec (.of K)) ≫ NormedField.specValuationSubringMap K)) :
    let _ : Scheme.Over C.obj.Xbar (Spec (.of (NormedField.valuationSubring K))) := ⟨C.obj.p⟩
    IsIntegral C.obj.Xbar ∧ IsProperFlatModelOver K X C.obj.Xbar C.obj.j := by
  let _ : Scheme.Over C.obj.Xbar (Spec (.of (NormedField.valuationSubring K))) := ⟨C.obj.p⟩
  have hInt : IsIntegral C.obj.Xbar := isIntegral_of_isSchemeTheoreticallyDominant C.obj.j
  have hFlat : Flat C.obj.p :=
    flat_of_isIntegral_over_valuationSubring K C.obj.j C.obj.obj.ι_π
  have hpb : IsPullback C.obj.j (X ↘ Spec (.of K)) C.obj.p
      (NormedField.specValuationSubringMap K) := by
    let g := NormedField.specValuationSubringMap K
    let θ : X ⟶ pullback C.obj.p g := pullback.lift C.obj.j (X ↘ Spec (.of K)) C.obj.obj.ι_π
    have hθ_fst : θ ≫ pullback.fst C.obj.p g = C.obj.j := pullback.lift_fst _ _ _
    have hθ_snd : θ ≫ pullback.snd C.obj.p g = X ↘ Spec (.of K) := pullback.lift_snd _ _ _
    have _ : IsOpenImmersion g := gp_isOpenImmersion_specValuationSubringMap K
    have _ : IsOpenImmersion (pullback.fst C.obj.p g) := inferInstance
    have hopenθ : IsOpenImmersion θ := by
      have : IsOpenImmersion (θ ≫ pullback.fst C.obj.p g) := by
        rw [hθ_fst]; infer_instance
      exact IsOpenImmersion.of_comp θ (pullback.fst C.obj.p g)
    have hpropθ : IsProper θ := by
      have : IsProper (θ ≫ pullback.snd C.obj.p g) := by
        rw [hθ_snd]; infer_instance
      exact IsProper.of_comp θ (pullback.snd C.obj.p g)
    have hclosed : IsClosed (Set.range θ) := θ.isClosedMap.isClosed_range
    have hdense : DenseRange θ := by
      rw [denseRange_iff_closure_range]
      refine Set.eq_univ_iff_forall.mpr fun z ↦ mem_closure_iff.mpr fun U hU hzU ↦ ?_
      have hVopen : IsOpen (pullback.fst C.obj.p g '' U) :=
        (pullback.fst C.obj.p g).isOpenEmbedding.isOpenMap U hU
      have hVne : (pullback.fst C.obj.p g '' U).Nonempty := ⟨_, ⟨z, hzU, rfl⟩⟩
      have _ : IsDominant C.obj.j := inferInstance
      obtain ⟨x, hxV⟩ := C.obj.j.denseRange.exists_mem_open hVopen hVne
      obtain ⟨w, hwU, hwf⟩ := hxV
      have hweq : w = θ x := (pullback.fst C.obj.p g).isOpenEmbedding.injective <| by
        rw [hwf]
        exact (congrArg (fun φ : X ⟶ C.obj.Xbar ↦ φ x) hθ_fst).symm
      exact ⟨w, hwU, x, hweq.symm⟩
    have hsurj : Surjective θ := by
      rw [surjective_iff]
      intro z
      have hmem : z ∈ Set.range θ := by
        rw [← hclosed.closure_eq, hdense.closure_eq]
        trivial
      exact hmem
    have hIsoθ : IsIso θ :=
      (isIso_iff_isOpenImmersion_and_surjective θ).mpr ⟨hopenθ, hsurj⟩
    exact IsPullback.of_iso_pullback ⟨C.obj.obj.ι_π⟩ (@asIso _ _ _ _ θ hIsoθ) hθ_fst hθ_snd
  have hProp : IsProper C.obj.p := inferInstance
  exact ⟨hInt, (isProperFlatModelOver_iff K X C.obj.Xbar C.obj.j).mpr ⟨hProp, hFlat, hpb⟩⟩

/-- Every integral proper `K`-variety `X` admits a dense compactification over `Spec K°`. -/
theorem exists_denseCompactification_over_valuationSubring
    (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K]
    (X : Scheme.{u}) [Scheme.Over X (Spec (.of K))]
    [IsIntegral X] [IsProper (X ↘ Spec (.of K))] :
    Nonempty (TauCeti.DenseCompactification
      ((X ↘ Spec (.of K)) ≫ NormedField.specValuationSubringMap K)) := by
  obtain ⟨R₀, _, X₁, _, f₀, _, _, _, g, hpb₀⟩ :=
    exists_spreadingOut_over_noetherian_subring K X
  obtain ⟨C₀⟩ := exists_denseCompactification_of_isIntegral_isNoetherian f₀
  let i₀ : Spec (.of (NormedField.valuationSubring K)) ⟶ Spec (.of R₀) :=
    Spec.map (CommRingCat.ofHom R₀.subtype)
  let C₁ := (C₀.obj.baseChange i₀).precomp hpb₀.isoPullback.hom hpb₀.isoPullback_hom_snd
  exact ⟨TauCeti.Compactification.denseReplacement C₁⟩

/-- Every integral proper `K`-variety `X` admits an integral proper flat model over `Spec K°`. -/
theorem gp_exists_isProperFlatModelOver
    (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K]
    (X : Scheme.{u}) [Scheme.Over X (Spec (.of K))]
    [IsIntegral X] [IsProper (X ↘ Spec (.of K))] :
    ∃ (𝒳 : Scheme.{u})
      (_ : Scheme.Over 𝒳 (Spec (.of (NormedField.valuationSubring K))))
      (_ : IsIntegral 𝒳)
      (j : X ⟶ 𝒳),
      IsProperFlatModelOver K X 𝒳 j := by
  obtain ⟨C⟩ := exists_denseCompactification_over_valuationSubring K X
  let _ : Scheme.Over C.obj.Xbar (Spec (.of (NormedField.valuationSubring K))) := ⟨C.obj.p⟩
  obtain ⟨hInt, hMod⟩ := gp_isProperFlatModelOver_of_denseCompactification K C
  exact ⟨C.obj.Xbar, ⟨C.obj.p⟩, hInt, C.obj.j, hMod⟩

end ModelExistence

end AlgebraicGeometry
