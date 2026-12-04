module

public import PaperLib.AlgebraicGeometry.Birational.ResolventDegree.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import TauCeti.AlgebraicGeometry.AffineScheme
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Restrict
import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
import TauCeti.AlgebraicGeometry.Scheme.FunctionField
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint
import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.Basic
import TauCeti.RingTheory.KrullDimension.FiniteType

/-!
# Resolvent Degree Composition, Tower Flattening, and Witnesses

Builds on `PaperLib.AlgebraicGeometry.Birational.ResolventDegree.Basic` to establish pullback,
composition, tower flattening (Farb–Wolfson Lemma 2.7), and dominant composition (Wolfson
Lemma 4.10) for resolvent degree, together with concrete witnesses on affine lines and `Y² = X`.

## Main definitions

* `PaperLib.AlgebraicGeometry.quadCoverRing`: coordinate ring of `Y² = X` over `Spec K[X]`.

## Main results

* `PaperLib.AlgebraicGeometry.exists_finite_dominant_pullback_hasEssentialDimLe`: dominant
  pullback of essential dimension.
* `PaperLib.AlgebraicGeometry.HasResolventDegreeLe.comp`,
  `PaperLib.AlgebraicGeometry.HasResolventDegreeLe.of_tower`: composition and tower flattening.
* `PaperLib.AlgebraicGeometry.HasDominantResolventDegreeLe.comp`: composition of dominant
  resolvent degree.
* `PaperLib.AlgebraicGeometry.resolventDegree_id_polynomial`,
  `PaperLib.AlgebraicGeometry.dominantResolventDegree_fst_polynomial`,
  `PaperLib.AlgebraicGeometry.resolventDegree_quadCover`: concrete witnesses on `Spec K[X]` and
  `Spec (K[X][Y] ⧸ (Y² - X))`.

## References

* B. Farb and J. Wolfson, *Resolvent degree, Hilbert's 13th Problem and geometry*, Enseign. Math.
  65 (2019/2020), 303–376 (`doi:10.4171/lem/65-3/4-2`).
* J. Wolfson, *Tschirnhaus transformations after Hilbert*, Enseign. Math. 66 (2020/2021),
  489–540 (`doi:10.4171/lem/66-3/4-9`).
-/

public section

open CategoryTheory Limits AlgebraicGeometry
open scoped Polynomial

universe u

namespace PaperLib.AlgebraicGeometry

/-! ### 1. Pullback, Composition, and Tower Flattening Theorems -/

section CompositionAndTowers

private lemma eq_genericPoint_of_isFinite_of_isDominant_of_map_eq {P E : Scheme.{u}}
    [IsIntegral P] [IsIntegral E] (π : P ⟶ E) [IsFinite π] [IsDominant π]
    {y : P} (hy : π y = genericPoint E) : y = genericPoint P := by
  obtain ⟨_, ⟨U', hU, rfl⟩, hηU, -⟩ :=
    E.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (genericPoint E)) isOpen_univ
  let U : E.Opens := U'; have hU' : IsAffineOpen U := hU
  have hπU : IsAffineOpen (π ⁻¹ᵁ U) := hU'.preimage π
  have hyU : y ∈ π ⁻¹ᵁ U := by rw [Scheme.Hom.mem_preimage, hy]; exact hηU
  have hηP : genericPoint P ∈ π ⁻¹ᵁ U := by
    rw [Scheme.Hom.mem_preimage, π.genericPoint_eq_of_isDominant]; exact hηU
  have : Nonempty U := ⟨⟨genericPoint E, hηU⟩⟩
  have : Nonempty (π ⁻¹ᵁ U) := ⟨⟨y, hyU⟩⟩
  have : Nonempty (Spec (.of Γ(E, U))) := ⟨hU'.isoSpec.hom ⟨genericPoint E, hηU⟩⟩
  have : Nonempty (Spec (.of Γ(P, π ⁻¹ᵁ U))) := ⟨hπU.isoSpec.hom ⟨y, hyU⟩⟩
  let _ : Algebra Γ(E, U) Γ(P, π ⁻¹ᵁ U) := (π.app U).hom.toAlgebra
  have : IsDomain Γ(E, U) :=
    (affine_isIntegral_iff Γ(E, U)).mp (isIntegral_of_isOpenImmersion hU'.fromSpec)
  have : IsDomain Γ(P, π ⁻¹ᵁ U) :=
    (affine_isIntegral_iff Γ(P, π ⁻¹ᵁ U)).mp (isIntegral_of_isOpenImmersion hπU.fromSpec)
  have : Algebra.IsIntegral Γ(E, U) Γ(P, π ⁻¹ᵁ U) := by
    have : Module.Finite Γ(E, U) Γ(P, π ⁻¹ᵁ U) :=
      RingHom.finite_algebraMap.mpr (π.finite_app U hU')
    exact Algebra.IsIntegral.of_finite Γ(E, U) Γ(P, π ⁻¹ᵁ U)
  have hcomap_bot : PrimeSpectrum.comap (π.app U).hom (hπU.primeIdealOf ⟨y, hyU⟩) = ⊥ := by
    apply hU'.fromSpec.isOpenEmbedding.injective
    have hcomp := IsAffineOpen.SpecMap_appLE_fromSpec π hU' hπU le_rfl
    rw [← π.app_eq_appLE] at hcomp
    calc hU'.fromSpec (PrimeSpectrum.comap (π.app U).hom (hπU.primeIdealOf ⟨y, hyU⟩))
        = (Spec.map (π.app U) ≫ hU'.fromSpec) (hπU.primeIdealOf ⟨y, hyU⟩) := rfl
      _ = (hπU.fromSpec ≫ π) (hπU.primeIdealOf ⟨y, hyU⟩) := by rw [hcomp]
      _ = π y := by
            change π (hπU.fromSpec (hπU.primeIdealOf ⟨y, hyU⟩)) = π y
            rw [hπU.fromSpec_primeIdealOf]
      _ = genericPoint E := hy
      _ = hU'.fromSpec (⊥ : PrimeSpectrum Γ(E, U)) := by
            have : IsDominant hU'.fromSpec := IsOpenImmersion.isDominant hU'.fromSpec
            rw [← genericPoint_Spec_eq_bot Γ(E, U)]
            exact hU'.fromSpec.genericPoint_eq_of_isDominant.symm
  have hunder : ((hπU.primeIdealOf ⟨y, hyU⟩).asIdeal).under Γ(E, U) = ⊥ :=
    congrArg PrimeSpectrum.asIdeal hcomap_bot
  have hbot_y : hπU.primeIdealOf ⟨y, hyU⟩ = (⊥ : PrimeSpectrum Γ(P, π ⁻¹ᵁ U)) :=
    PrimeSpectrum.ext (Ideal.eq_bot_of_under_eq_bot hunder)
  have hbot_η : hπU.primeIdealOf ⟨genericPoint P, hηP⟩ = (⊥ : PrimeSpectrum Γ(P, π ⁻¹ᵁ U)) := by
    apply hπU.fromSpec.isOpenEmbedding.injective
    have : IsDominant hπU.fromSpec := IsOpenImmersion.isDominant hπU.fromSpec
    rw [hπU.fromSpec_primeIdealOf, ← genericPoint_Spec_eq_bot Γ(P, π ⁻¹ᵁ U)]
    exact hπU.fromSpec.genericPoint_eq_of_isDominant.symm
  have h1 := congrArg hπU.fromSpec (hbot_y.trans hbot_η.symm)
  simpa [hπU.fromSpec_primeIdealOf] using h1

private lemma exists_finite_pullback_closed_step {K : Type u} [Field K] {d : ℕ}
    {E P W Z Y' : Scheme.{u}}
    [Scheme.Over E (Spec (.of K))] [Scheme.Over P (Spec (.of K))]
    [instW : Scheme.Over W (Spec (.of K))] [instZ : Scheme.Over Z (Spec (.of K))]
    [Scheme.Over Y' (Spec (.of K))]
    [hE : Scheme.IsVarietyOver (X := E) K] [hP : Scheme.IsVarietyOver (X := P) K]
    [hW : Scheme.IsVarietyOver (X := W) K] [hZ : Scheme.IsVarietyOver (X := Z) K]
    [hY' : Scheme.IsVarietyOver (X := Y') K]
    (hdim : @Scheme.varietyDim K _ Z instZ hZ.toIsIntegral ≤ d)
    (g : W ⟶ Z) (h : E ⟶ Z) [IsFinite g] [IsDominant g]
    [hgK : Scheme.Hom.IsOver g (Spec (.of K))] [hhK : Scheme.Hom.IsOver h (Spec (.of K))]
    (πW : P ⟶ W) (πU : P ⟶ E) [IsFinite πU] [IsDominant πU]
    [Scheme.Hom.IsOver πU (Spec (.of K))]
    (hcomm : πW ≫ g = πU ≫ h) (hci : IsClosedImmersion (Limits.pullback.lift πW πU hcomm))
    (V : Y'.Opens) (hV : Nonempty V) [IsAffine V.toScheme] (ψ : V.toScheme ⟶ E)
    [hψK : Scheme.Hom.IsOver ψ (Spec (.of K))] :
    ∃ (P' : Scheme.{u}) (instP' : P'.Over (Spec (.of K))),
      @Scheme.IsVarietyOver P' K _ instP' ∧
      ∃ (πU' : P' ⟶ V.toScheme), IsFinite πU' ∧ IsDominant πU' ∧
        ∃ (ψ_P : P' ⟶ P), @Scheme.Hom.IsOver _ _ ψ_P (Spec (.of K)) instP' _ ∧
          ψ_P ≫ πU = πU' ≫ ψ ∧ (IsDominant ψ → IsDominant ψ_P) ∧
          @HasEssentialDimLe K _ P' V.toScheme instP' _ πU' d ∧
          @HasEssentialDimLe K _ P' Y' instP' _ (πU' ≫ V.ι) d := by
  have := hE.toIsIntegral; have := hP.toIsIntegral; have := hY'.toIsIntegral; have := hV
  have hclosed_πU : IsClosedMap πU :=
    UniversallyClosed.universally_isClosedMap _ _ _ IsPullback.of_id_snd
  have hsurj_πU : Surjective πU :=
    surjective_of_isDominant_of_isClosed_range πU hclosed_πU.isClosed_range
  let Q := Limits.pullback πU ψ
  have hfin_snd : IsFinite (Limits.pullback.snd πU ψ) := inferInstance
  have hsurj_snd : Surjective (Limits.pullback.snd πU ψ) := inferInstance
  have : IsAffine Q := isAffine_of_isAffineHom (Limits.pullback.snd πU ψ)
  obtain ⟨z, hz⟩ := hsurj_snd.1 (genericPoint V.toScheme)
  let 𝔭 : Ideal Γ(Q, ⊤) := (Q.isoSpec.hom z).asIdeal
  have h𝔭_prime : 𝔭.IsPrime := (Q.isoSpec.hom z).isPrime
  let R := Γ(Q, ⊤) ⧸ 𝔭
  have : IsDomain R := (Ideal.Quotient.isDomain_iff_prime 𝔭).mpr h𝔭_prime
  let P' : Scheme.{u} := Spec (.of R)
  let qmap : Γ(Q, ⊤) ⟶ .of R := CommRingCat.ofHom (Ideal.Quotient.mk 𝔭)
  let ι' : P' ⟶ Q := Spec.map qmap ≫ Q.isoSpec.inv
  have hι'_gen : ι' (genericPoint P') = z := by
    have hq_bot : Spec.map qmap (genericPoint P') = Q.isoSpec.hom z := by
      rw [genericPoint_Spec_eq_bot R]
      exact PrimeSpectrum.ext
        (by change Ideal.comap (Ideal.Quotient.mk 𝔭) ⊥ = 𝔭; exact Ideal.mk_ker)
    rw [Scheme.Hom.comp_apply, hq_bot, ← Scheme.Hom.comp_apply, Q.isoSpec.hom_inv_id]; rfl
  let πU' : P' ⟶ V.toScheme := ι' ≫ Limits.pullback.snd πU ψ
  let ψ_P : P' ⟶ P := ι' ≫ Limits.pullback.fst πU ψ
  have hfin_πU' : IsFinite πU' := inferInstance
  have hdom_πU' : IsDominant πU' := by
    rw [isDominant_iff_genericPoint_eq, Scheme.Hom.comp_apply, hι'_gen, hz]
  let instP' : P'.Over (Spec (.of K)) := ⟨πU' ≫ (V.toScheme ↘ Spec (.of K))⟩
  have hP' : @Scheme.IsVarietyOver P' K _ instP' := isVarietyOver_of_isFinite_target (K := K) πU'
  have hcomm_P : ψ_P ≫ πU = πU' ≫ ψ := by
    simp only [ψ_P, πU', Category.assoc, Limits.pullback.condition]
  have hψ_PK : @Scheme.Hom.IsOver _ _ ψ_P (Spec (.of K)) instP' _ := by
    rw [@Scheme.Hom.isOver_iff]
    change ψ_P ≫ (P ↘ Spec (.of K)) = πU' ≫ (V.toScheme ↘ Spec (.of K))
    rw [← comp_over πU (Spec (.of K)), ← Category.assoc, hcomm_P, Category.assoc, hψK.comp_over]
  have hdom_ψP : IsDominant ψ → IsDominant ψ_P := fun hψ ↦ by
    rw [isDominant_iff_genericPoint_eq]
    apply eq_genericPoint_of_isFinite_of_isDominant_of_map_eq πU
    rw [← Scheme.Hom.comp_apply ψ_P πU, hcomm_P, Scheme.Hom.comp_apply,
      πU'.genericPoint_eq_of_isDominant, ψ.genericPoint_eq_of_isDominant]
  have hcomm_Q : (Limits.pullback.fst πU ψ ≫ πW) ≫ g = Limits.pullback.snd πU ψ ≫ (ψ ≫ h) := by
    simp only [Category.assoc, hcomm, ← Limits.pullback.condition_assoc]
  let l_Q : Q ⟶ Limits.pullback g (ψ ≫ h) :=
    Limits.pullback.lift (Limits.pullback.fst πU ψ ≫ πW) (Limits.pullback.snd πU ψ) hcomm_Q
  let m₁ := Limits.pullback.map g (ψ ≫ h) g h (𝟙 W) ψ (𝟙 Z) (by simp) (by simp)
  have hpb₁ : IsPullback m₁ (Limits.pullback.snd g (ψ ≫ h)) (Limits.pullback.snd g h) ψ :=
    IsPullback.of_right (by simpa [m₁] using IsPullback.of_hasPullback g (ψ ≫ h))
      (by simp [m₁]) (IsPullback.of_hasPullback g h)
  have hpb₂ : IsPullback l_Q (Limits.pullback.fst πU ψ) m₁ (Limits.pullback.lift πW πU hcomm) :=
    IsPullback.of_right (by simpa [l_Q] using (IsPullback.of_hasPullback πU ψ).flip)
      (by apply Limits.pullback.hom_ext <;> simp [l_Q, m₁, Limits.pullback.condition.symm])
      hpb₁.flip
  have : IsClosedImmersion l_Q := MorphismProperty.of_isPullback hpb₂.flip hci
  have hcomm' : (ψ_P ≫ πW) ≫ g = πU' ≫ (ψ ≫ h) := by
    simp only [Category.assoc, hcomm, reassoc_of% hcomm_P]
  have hl_eq : ι' ≫ l_Q = Limits.pullback.lift (ψ_P ≫ πW) πU' hcomm' := by
    apply Limits.pullback.hom_ext <;> simp [l_Q, ψ_P, πU']
  have hci' : IsClosedImmersion (Limits.pullback.lift (ψ_P ≫ πW) πU' hcomm') := by
    rw [← hl_eq]; infer_instance
  have hψhK : (ψ ≫ h).IsOver (Spec (.of K)) := inferInstance
  have hπUVK : @Scheme.Hom.IsOver _ _ (πU' ≫ V.ι) (Spec (.of K)) instP' _ :=
    ⟨by simp only [Category.assoc, Scheme.Opens.ι_comp_over]; rfl⟩
  exact ⟨P', instP', hP', πU', hfin_πU', hdom_πU', ψ_P, hψ_PK, hcomm_P, hdom_ψP,
    @hasEssentialDimLe_of_closed_pullback K _ d P' V.toScheme W Z instP' _ instW instZ
      hP' inferInstance hW hZ hdim g (ψ ≫ h) ‹_› ‹_› hgK hψhK (ψ_P ≫ πW) πU' hfin_πU' hdom_πU'
      ⟨rfl⟩ hcomm' hci',
    @hasEssentialDimLe_comp_opens_of_closed_pullback K _ d P' Y' W Z instP' _ instW instZ
      hP' hY' hW hZ hdim V hV g (ψ ≫ h) ‹_› ‹_› hgK hψhK (ψ_P ≫ πW) πU' hfin_πU' hdom_πU'
      hπUVK hcomm' hci'⟩

/-- **Pullback of essential dimension**: given `f : X ⟶ Y` with `HasEssentialDimLe K f d` and a
dominant `K`-morphism `φ : Y' ⟶ Y` of `K`-varieties, there exists a `K`-variety `P'` with
dominant `K`-morphisms `f' : P' ⟶ Y'` (of essential dimension at most `d`) and `ψ : P' ⟶ X`
such that `ψ ≫ f = f' ≫ φ`. -/
theorem exists_finite_dominant_pullback_hasEssentialDimLe {K : Type u} [Field K] {d : ℕ}
    {X Y Y' : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    [Scheme.Over Y' (Spec (.of K))] [hY' : Scheme.IsVarietyOver (X := Y') K]
    {f : X ⟶ Y} (hf : HasEssentialDimLe K f d) (φ : Y' ⟶ Y) [hdom_φ : IsDominant φ]
    [hφK : Scheme.Hom.IsOver φ (Spec (.of K))] :
    ∃ (P' : Scheme.{u}) (instP' : P'.Over (Spec (.of K))),
      @Scheme.IsVarietyOver P' K _ instP' ∧
      ∃ (f' : P' ⟶ Y') (ψ : P' ⟶ X),
        IsDominant f' ∧ IsDominant ψ ∧
        @Scheme.Hom.IsOver _ _ f' (Spec (.of K)) instP' _ ∧
        @Scheme.Hom.IsOver _ _ ψ (Spec (.of K)) instP' _ ∧
        ψ ≫ f = f' ≫ φ ∧ @HasEssentialDimLe K _ P' Y' instP' _ f' d := by
  rw [hasEssentialDimLe_iff] at hf
  rcases hf with ⟨_, hX, hY, hfK, U, hU, W, Z, instW, instZ, hW, hZ, hdim,
    g, h, hfin, hdom_g, hgK, hhK, P, instP, hP, πW, πU, hdom_πU, hπWK, hπUK, hcomm, hci, hbir⟩
  have := hX.toIsIntegral; have := hY.toIsIntegral; have := hY'.toIsIntegral
  have := hP.toIsIntegral; have : Nonempty U := hU
  obtain ⟨e, he⟩ := hbir
  have : IsFinite g := hfin
  have : IsFinite πU := by rw [← Limits.pullback.lift_snd πW πU hcomm]; infer_instance
  have hne_src : Nonempty e.source := ⟨⟨_, e.dense_source.nonempty.some_mem⟩⟩
  obtain ⟨U₁, hU₁, hU₁_le⟩ := @exists_nonempty_open_preimage_le_of_isGenericallyFinite K _
    P U.toScheme instP _ hP inferInstance πU
    (IsGenericallyFinite.of_isFinite_of_isDominant πU) hπUK e.source hne_src
  obtain ⟨u₁, hu₁⟩ := hU₁
  let U_Y : Y.Opens := U.ι ''ᵁ U₁
  have hne_UY : Nonempty U_Y := ⟨⟨U.ι u₁, u₁, hu₁, rfl⟩⟩
  obtain ⟨y₀', hy₀'⟩ := φ.nonempty_preimage_of_isDominant U_Y
  obtain ⟨_, ⟨V', hV', rfl⟩, hy₀V', hV'_le⟩ :=
    Y'.isBasis_affineOpens.exists_subset_of_mem_open hy₀' (φ ⁻¹ᵁ U_Y).isOpen
  let V : Y'.Opens := V'; have hV_aff : IsAffineOpen V := hV'
  have : Nonempty V := ⟨⟨y₀', hy₀V'⟩⟩; have : IsAffine V.toScheme := hV_aff
  have hle_U : Set.range (V.ι ≫ φ) ⊆ Set.range U.ι := by
    rintro y ⟨x, rfl⟩; obtain ⟨u, _, hu_eq⟩ := hV'_le x.2; exact ⟨u, hu_eq⟩
  let ψ_U : V.toScheme ⟶ U.toScheme := IsOpenImmersion.lift U.ι (V.ι ≫ φ) hle_U
  have hψ_U_eq : ψ_U ≫ U.ι = V.ι ≫ φ := IsOpenImmersion.lift_fac U.ι (V.ι ≫ φ) hle_U
  have hψ_U_range : Set.range ψ_U ⊆ (U₁ : Set U.toScheme) := by
    rintro u ⟨x, rfl⟩; obtain ⟨u', hu', hu'_eq⟩ := hV'_le x.2
    have heq : ψ_U x = u' := U.ι.isOpenEmbedding.injective (by
      rw [← Scheme.Hom.comp_apply, hψ_U_eq, Scheme.Hom.comp_apply]; exact hu'_eq.symm)
    exact heq ▸ hu'
  have hψ_UK : ψ_U.IsOver (Spec (.of K)) := by
    rw [Scheme.Hom.isOver_iff]
    change ψ_U ≫ U.ι ≫ (Y ↘ Spec (.of K)) = V.ι ≫ (Y' ↘ Spec (.of K))
    rw [← Category.assoc, hψ_U_eq, Category.assoc, hφK.comp_over]
  have hdom_ψU : IsDominant ψ_U := by
    have : IsIntegral U.toScheme := isIntegral_of_isOpenImmersion U.ι
    have : IsIntegral V.toScheme := isIntegral_of_isOpenImmersion V.ι
    have : IsDominant V.ι := Opens.isDominant_ι (V.isOpen.dense ⟨y₀', hy₀V'⟩)
    rw [isDominant_iff_genericPoint_eq]; apply U.ι.isOpenEmbedding.injective
    rw [← Scheme.Hom.comp_apply, hψ_U_eq, Scheme.Hom.comp_apply, V.ι.genericPoint_eq_of_isDominant,
      φ.genericPoint_eq_of_isDominant, U.ι.genericPoint_eq_of_isDominant]
  obtain ⟨P', instP', hP', πU', _, _, ψ_P, _, hcomm_P, hdom_ψP, hed_πU', hed_f'⟩ :=
    @exists_finite_pullback_closed_step K _ d U.toScheme P W Z Y'
      inferInstance instP instW instZ inferInstance inferInstance hP hW hZ hY'
      hdim g h hfin hdom_g hgK hhK πW πU ‹IsFinite πU› hdom_πU hπUK hcomm hci
      V inferInstance inferInstance ψ_U hψ_UK
  have hπU'_K : @Scheme.Hom.IsOver _ _ πU' (Spec (.of K)) instP' _ := hed_πU'.2.2.2.1
  have hψP_range : Set.range ψ_P ⊆ Set.range e.source.ι := by
    change Set.range ψ_P ⊆ (e.source.ι.opensRange : Set P)
    rw [e.source.opensRange_ι]
    rintro p ⟨p', rfl⟩; apply hU₁_le; change πU (ψ_P p') ∈ U₁
    rw [← Scheme.Hom.comp_apply, hcomm_P, Scheme.Hom.comp_apply]; exact hψ_U_range ⟨πU' p', rfl⟩
  let ψ_src : P' ⟶ e.source.toScheme := IsOpenImmersion.lift e.source.ι ψ_P hψP_range
  have hψ_src_eq : ψ_src ≫ e.source.ι = ψ_P := IsOpenImmersion.lift_fac e.source.ι ψ_P hψP_range
  let ψ : P' ⟶ X := ψ_src ≫ e.iso.hom ≫ e.target.ι
  have hψ_dom : IsDominant ψ := by
    have : IsIntegral P' := hP'.toIsIntegral
    have : IsIntegral e.source.toScheme := isIntegral_of_isOpenImmersion e.source.ι
    have : IsDominant e.source.ι := Opens.isDominant_ι e.dense_source
    have : IsDominant e.target.ι := Opens.isDominant_ι e.dense_target
    have : IsDominant ψ_P := hdom_ψP hdom_ψU
    have : IsDominant (ψ_src ≫ e.source.ι) := by rw [hψ_src_eq]; exact hdom_ψP hdom_ψU
    have : IsDominant ψ_src := IsDominant.of_comp_of_isOpenImmersion ψ_src e.source.ι
    infer_instance
  have hψK : @Scheme.Hom.IsOver _ _ ψ (Spec (.of K)) instP' _ := by
    rw [@Scheme.Hom.isOver_iff]
    calc ψ ≫ (X ↘ Spec (.of K))
        = ψ_src ≫ (e.iso.hom ≫ e.target.ι ≫ f) ≫ (Y ↘ Spec (.of K)) := by
          simp only [ψ, comp_over f (Spec (.of K)), Category.assoc]
      _ = ψ_src ≫ (e.source.ι ≫ πU ≫ U.ι) ≫ (Y ↘ Spec (.of K)) := by rw [he]
      _ = (ψ_P ≫ πU) ≫ (U.toScheme ↘ Spec (.of K)) := by
          simp only [Category.assoc, reassoc_of% hψ_src_eq]; rfl
      _ = (πU' ≫ ψ_U) ≫ (U.toScheme ↘ Spec (.of K)) := by rw [hcomm_P]
      _ = πU' ≫ (ψ_U ≫ (U.toScheme ↘ Spec (.of K))) := Category.assoc πU' ψ_U _
      _ = πU' ≫ (V.toScheme ↘ Spec (.of K)) := by rw [hψ_UK.comp_over]
      _ = (let _ := instP'; P' ↘ Spec (.of K)) := hπU'_K.comp_over
  have hcompat : ψ ≫ f = (πU' ≫ V.ι) ≫ φ := by
    calc ψ ≫ f = ψ_src ≫ (e.iso.hom ≫ e.target.ι ≫ f) := by simp only [ψ, Category.assoc]
      _ = ψ_P ≫ πU ≫ U.ι := by rw [he, ← Category.assoc ψ_src, hψ_src_eq]
      _ = πU' ≫ ψ_U ≫ U.ι := by rw [← Category.assoc, hcomm_P, Category.assoc]
      _ = (πU' ≫ V.ι) ≫ φ := by rw [hψ_U_eq, Category.assoc]
  have hπUVK : @Scheme.Hom.IsOver _ _ (πU' ≫ V.ι) (Spec (.of K)) instP' _ :=
    ⟨by
      calc (πU' ≫ V.ι) ≫ (Y' ↘ Spec (.of K))
          = πU' ≫ (V.ι ≫ (Y' ↘ Spec (.of K))) := Category.assoc πU' V.ι (Y' ↘ Spec (.of K))
        _ = πU' ≫ (V.toScheme ↘ Spec (.of K)) := by rw [Scheme.Opens.ι_comp_over]
        _ = (let _ := instP'; P' ↘ Spec (.of K)) := hπU'_K.comp_over⟩
  exact ⟨P', instP', hP', πU' ≫ V.ι, ψ, hed_f'.1.isDominant, hψ_dom,
    hπUVK, hψK, hcompat, hed_f'⟩

private lemma isOver_chainComp {K : Type u} [Field K] :
    ∀ {r : ℕ} {E : Fin (r + 1) → Scheme.{u}} (instE : ∀ i, (E i).Over (Spec (.of K)))
      (step : ∀ i : Fin r, E i.succ ⟶ E i.castSucc),
      (∀ i : Fin r, @Scheme.Hom.IsOver _ _ (step i) (Spec (.of K))
        (instE i.succ) (instE i.castSucc)) →
      @Scheme.Hom.IsOver _ _ (chainComp step) (Spec (.of K)) (instE (Fin.last r)) (instE 0)
  | 0, E, instE, step, _ => by rw [chainComp_zero]; exact ⟨Category.id_comp _⟩
  | r + 1, E, instE, step, hstep => by
    rw [chainComp_succ]
    have h1 := hstep (Fin.last r)
    have h2 : @Scheme.Hom.IsOver _ _
        (chainComp (r := r) (E := fun i ↦ E i.castSucc) (fun i ↦ step i.castSucc))
        (Spec (.of K)) (instE (Fin.last r).castSucc) (instE ((0 : Fin (r + 1)).castSucc)) :=
      isOver_chainComp (fun i ↦ instE i.castSucc) (fun i ↦ step i.castSucc)
        (fun i ↦ hstep i.castSucc)
    have hc2 : chainComp (r := r) (E := fun i ↦ E i.castSucc) (fun i ↦ step i.castSucc) ≫
        (instE ((0 : Fin (r + 1)).castSucc)).hom = (instE (Fin.last r).castSucc).hom :=
      h2.comp_over
    exact ⟨by
      have heq0 : (instE ((0 : Fin (r + 1)).castSucc)).hom = (instE 0).hom := rfl
      calc (step (Fin.last r) ≫ chainComp (r := r) (E := fun i ↦ E i.castSucc)
              (fun i ↦ step i.castSucc)) ≫ (instE 0).hom
          = step (Fin.last r) ≫ (chainComp (r := r) (E := fun i ↦ E i.castSucc)
              (fun i ↦ step i.castSucc) ≫ (instE ((0 : Fin (r + 1)).castSucc)).hom) := by
            rw [heq0]; exact Category.assoc _ _ _
        _ = step (Fin.last r) ≫ (instE (Fin.last r).castSucc).hom := by rw [hc2]
        _ = (instE (Fin.last (r + 1))).hom := h1.comp_over⟩

private lemma isGenericallyFinite_chainComp {K : Type u} [Field K] {d : ℕ} :
    ∀ {r : ℕ} {E : Fin (r + 1) → Scheme.{u}} (instE : ∀ i, (E i).Over (Spec (.of K)))
      (hE : ∀ i, @Scheme.IsVarietyOver (E i) K _ (instE i))
      (step : ∀ i : Fin r, E i.succ ⟶ E i.castSucc),
      (∀ i : Fin r, @HasEssentialDimLe K _ (E i.succ) (E i.castSucc)
        (instE i.succ) (instE i.castSucc) (step i) d) →
      have : IsIntegral (E (Fin.last r)) := (hE (Fin.last r)).toIsIntegral
      have : IsIntegral (E 0) := (hE 0).toIsIntegral
      IsGenericallyFinite (chainComp step)
  | 0, E, instE, hE, step, _ => by
    have : IsIntegral (E (Fin.last 0)) := (hE (Fin.last 0)).toIsIntegral
    have : IsIntegral (E 0) := (hE 0).toIsIntegral
    rw [chainComp_zero]
    exact isGenericallyFinite_of_isBirational (𝟙 _)
  | r + 1, E, instE, hE, step, hstep => by
    have := (hE (Fin.last (r + 1))).toIsIntegral
    have := (hE (Fin.last r).castSucc).toIsIntegral
    have := (hE 0).toIsIntegral
    rw [chainComp_succ]
    have h1 : IsGenericallyFinite (step (Fin.last r)) := (hstep (Fin.last r)).1
    have h2 := isGenericallyFinite_chainComp (fun i ↦ instE i.castSucc) (fun i ↦ hE i.castSucc)
      (fun i ↦ step i.castSucc) (fun i ↦ hstep i.castSucc)
    exact h1.comp h2

private lemma exists_tower_pullback_of_hasResolventDegreeLe {K : Type u} [Field K] {d : ℕ} :
    ∀ {r : ℕ} {X Y Y' : Scheme.{u}}
      [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
      [Scheme.Over Y' (Spec (.of K))] [_hX : Scheme.IsVarietyOver (X := X) K]
      [_hY : Scheme.IsVarietyOver (X := Y) K] [_hY' : Scheme.IsVarietyOver (X := Y') K]
      {f : X ⟶ Y} [_hfK : Scheme.Hom.IsOver f (Spec (.of K))]
      (_hgf : IsGenericallyFinite f) (U : Y.Opens) (_hU : Nonempty U)
      (E : Fin (r + 1) → Scheme.{u}) (instE : ∀ i, (E i).Over (Spec (.of K)))
      (_hE : ∀ i, @Scheme.IsVarietyOver (E i) K _ (instE i))
      (e0 : E 0 ≅ U.toScheme) (_he0 : @Scheme.Hom.IsOver _ _ e0.hom (Spec (.of K)) (instE 0) _)
      (step : ∀ i : Fin r, E i.succ ⟶ E i.castSucc)
      (_hstep : ∀ i : Fin r, @HasEssentialDimLe K _ (E i.succ) (E i.castSucc)
        (instE i.succ) (instE i.castSucc) (step i) d)
      (toX : E (Fin.last r) ⟶ X)
      (_htoXK : @Scheme.Hom.IsOver _ _ toX (Spec (.of K)) (instE (Fin.last r)) _)
      (_hdom_toX : IsDominant toX) (_hcompat : toX ≫ f = chainComp step ≫ e0.hom ≫ U.ι)
      (φ : Y' ⟶ Y) [IsDominant φ] [Scheme.Hom.IsOver φ (Spec (.of K))],
      ∃ (P' : Scheme.{u}) (instP' : P'.Over (Spec (.of K))),
        @Scheme.IsVarietyOver P' K _ instP' ∧
        ∃ (f' : P' ⟶ Y') (ψ : P' ⟶ X),
          IsDominant f' ∧ IsDominant ψ ∧
          @Scheme.Hom.IsOver _ _ f' (Spec (.of K)) instP' _ ∧
          @Scheme.Hom.IsOver _ _ ψ (Spec (.of K)) instP' _ ∧
          ψ ≫ f = f' ≫ φ ∧ @HasResolventDegreeLe K _ P' Y' instP' _ f' d
  | 0, X, Y, Y', _, _, _, hX, hY, hY', f, hfK, hgf, U, hU, E, instE, hE, e0, _,
      step, _, toX, _, _, hcompat, φ, hdom_φ, hφK => by
    have := hX.toIsIntegral; have := hY.toIsIntegral
    obtain ⟨⟨u₀, hu₀⟩⟩ := hU; have : Nonempty U := ⟨⟨u₀, hu₀⟩⟩
    have : IsIntegral U.toScheme := isIntegral_of_isOpenImmersion U.ι
    have : IsIntegral (E 0) := (hE 0).toIsIntegral
    have : IsDominant U.ι := Opens.isDominant_ι (U.isOpen.dense ⟨u₀, hu₀⟩)
    have : IsBirational e0.hom := IsBirational.of_isIso e0.hom
    have : IsBirational U.ι := IsBirational.of_isOpenImmersion_of_isDominant U.ι
    have hbir_comp : IsBirational (toX ≫ f) := by
      have hce : chainComp step ≫ e0.hom ≫ U.ι = e0.hom ≫ U.ι := Category.id_comp _
      rw [hcompat, hce]; exact IsBirational.comp e0.hom U.ι
    have hbir_f : IsBirational f := @isBirational_of_comp_left_of_isGenericallyFinite K _
      (E 0) X Y (instE 0) _ _ (hE 0) hX hY toX f hgf hfK hbir_comp
    have hed0 : HasEssentialDimLe K f d :=
      (@HasEssentialDimLe.of_isBirational K _ X Y _ _ hX hY f hbir_f hfK).mono (Nat.zero_le d)
    obtain ⟨P', instP', hP', f', ψ, hdom_f', hdom_ψ, hf'K, hψK, hcomp_eq, hed⟩ :=
      exists_finite_dominant_pullback_hasEssentialDimLe hed0 φ
    exact ⟨P', instP', hP', f', ψ, hdom_f', hdom_ψ, hf'K, hψK, hcomp_eq, hed.hasResolventDegreeLe⟩
  | r + 1, X, Y, Y', _, _, _, hX, hY, hY', f, _, _, U, hU, E, instE, hE, e0, he0,
      step, hstep, toX, htoXK, hdom_toX, hcompat, φ, hdom_φ, hφK => by
    have := hX.toIsIntegral; have := hY.toIsIntegral; have := hY'.toIsIntegral
    obtain ⟨⟨u₀, hu₀⟩⟩ := hU; have : Nonempty U := ⟨⟨u₀, hu₀⟩⟩
    let E₀ : Fin (r + 1) → Scheme.{u} := fun i ↦ E i.castSucc
    let instE₀ : ∀ i, (E₀ i).Over (Spec (.of K)) := fun i ↦ instE i.castSucc
    have hE₀ : ∀ i, @Scheme.IsVarietyOver (E₀ i) K _ (instE₀ i) := fun i ↦ hE i.castSucc
    let step₀ : ∀ i : Fin r, E₀ i.succ ⟶ E₀ i.castSucc := fun i ↦ step i.castSucc
    have hstep₀ : ∀ i : Fin r, @HasEssentialDimLe K _ (E₀ i.succ) (E₀ i.castSucc)
        (instE₀ i.succ) (instE₀ i.castSucc) (step₀ i) d := fun i ↦ hstep i.castSucc
    let φ_r : E₀ (Fin.last r) ⟶ Y := chainComp step₀ ≫ e0.hom ≫ U.ι
    have : IsIntegral (E₀ (Fin.last r)) := (hE₀ (Fin.last r)).toIsIntegral
    have : IsIntegral (E₀ 0) := (hE₀ 0).toIsIntegral
    have : IsIntegral (E 0) := (hE 0).toIsIntegral
    have : IsIntegral U.toScheme := isIntegral_of_isOpenImmersion U.ι
    have hchain_K : @Scheme.Hom.IsOver _ _ (chainComp step₀) (Spec (.of K))
        (instE₀ (Fin.last r)) (instE₀ 0) :=
      isOver_chainComp instE₀ step₀ fun i ↦ (hstep₀ i).2.2.2.1
    have hφ_r_K : @Scheme.Hom.IsOver _ _ φ_r (Spec (.of K)) (instE₀ (Fin.last r)) _ :=
      ⟨by
        calc φ_r ≫ (Y ↘ Spec (.of K))
            = chainComp step₀ ≫ (e0.hom ≫ U.ι) ≫ (Y ↘ Spec (.of K)) :=
              Category.assoc (chainComp step₀) (e0.hom ≫ U.ι) (Y ↘ Spec (.of K))
          _ = chainComp step₀ ≫ e0.hom ≫ (U.ι ≫ (Y ↘ Spec (.of K))) :=
              congrArg (chainComp step₀ ≫ ·) (Category.assoc e0.hom U.ι (Y ↘ Spec (.of K)))
          _ = chainComp step₀ ≫ (e0.hom ≫ (U.toScheme ↘ Spec (.of K))) := by
              rw [Scheme.Opens.ι_comp_over]
          _ = chainComp step₀ ≫ (instE₀ 0).hom := by
              congr 1; exact he0.comp_over
          _ = (instE₀ (Fin.last r)).hom := hchain_K.comp_over⟩
    have : IsDominant U.ι := Opens.isDominant_ι (U.isOpen.dense ⟨u₀, hu₀⟩)
    have : IsBirational e0.hom := IsBirational.of_isIso e0.hom
    have : IsBirational U.ι := IsBirational.of_isOpenImmersion_of_isDominant U.ι
    have hgf_r : IsGenericallyFinite φ_r :=
      (isGenericallyFinite_chainComp instE₀ hE₀ step₀ hstep₀).comp
        (isGenericallyFinite_of_isBirational (e0.hom ≫ U.ι))
    obtain ⟨P₀, instP₀, _, f₀, ψ₀, _, hdom_ψ₀, _, hψ₀K, hcomp₀, hrd₀⟩ :=
      exists_tower_pullback_of_hasResolventDegreeLe (K := K) (d := d) hgf_r
        U ‹Nonempty U› E₀ instE₀ hE₀
        e0 he0 step₀ hstep₀ (𝟙 _) ⟨Category.id_comp _⟩ inferInstance (Category.id_comp _) φ
    rw [hasResolventDegreeLe_iff] at hrd₀
    rcases hrd₀ with ⟨_, _, _, _, U', hU', s, E', instE', hE', e0', he0', step', hstep',
      toP₀, htoP₀K, hdom_toP₀, hcompat₀⟩
    have := (hE' (Fin.last s)).toIsIntegral
    have hdom_ψ' : IsDominant (toP₀ ≫ ψ₀) := inferInstance
    have hψ'_K : @Scheme.Hom.IsOver _ _ (toP₀ ≫ ψ₀) (Spec (.of K)) (instE' (Fin.last s))
        (instE₀ (Fin.last r)) :=
      ⟨by rw [Category.assoc, hψ₀K.comp_over, htoP₀K.comp_over]⟩
    obtain ⟨P', instP', hP', step_top, ψ_top, _, hdom_ψtop, _, hψtop_K,
        hcomm_top, hed_top⟩ :=
      @exists_finite_dominant_pullback_hasEssentialDimLe K _ d (E (Fin.last (r + 1)))
        (E₀ (Fin.last r)) (E' (Fin.last s)) (instE (Fin.last (r + 1))) (instE₀ (Fin.last r))
        (instE' (Fin.last s)) (hE' (Fin.last s)) (step (Fin.last r)) (hstep (Fin.last r))
        (toP₀ ≫ ψ₀) hdom_ψ' hψ'_K
    obtain ⟨E'', instE'', hE'', e0'', he0'', step'', hstep'', hlast, htopK, hchain''⟩ :=
      hasResolventDegreeLe_snoc_step E' instE' hE' e0' he0' step' hstep' P' step_top hed_top
    let P_out := E'' (Fin.last (s + 1))
    let instP_out := instE'' (Fin.last (s + 1))
    have hP_out := hE'' (Fin.last (s + 1))
    have := hP_out.toIsIntegral; have := hP'.toIsIntegral
    have := (hE (Fin.last (r + 1))).toIsIntegral
    have : IsIntegral (E'' 0) := (hE'' 0).toIsIntegral
    have : IsIntegral U'.toScheme := isIntegral_of_isOpenImmersion U'.ι
    have ⟨u₀', hu₀'⟩ := hU'
    have : Nonempty U' := ⟨⟨u₀', hu₀'⟩⟩
    have : IsDominant U'.ι := Opens.isDominant_ι (U'.isOpen.dense ⟨u₀', hu₀'⟩)
    have : IsBirational e0''.hom := IsBirational.of_isIso e0''.hom
    have : IsBirational U'.ι := IsBirational.of_isOpenImmersion_of_isDominant U'.ι
    let f' : P_out ⟶ Y' := chainComp step'' ≫ e0''.hom ≫ U'.ι
    let ψ : P_out ⟶ X := eqToHom hlast ≫ ψ_top ≫ toX
    have hdom_f' : IsDominant f' := by
      have := (isGenericallyFinite_chainComp instE'' hE'' step'' hstep'').isDominant
      infer_instance
    have hdom_ψ : IsDominant ψ := inferInstance
    have hf'K : @Scheme.Hom.IsOver _ _ f' (Spec (.of K)) instP_out _ :=
      ⟨by
        have hc := (isOver_chainComp instE'' step'' fun i ↦ (hstep'' i).2.2.2.1).comp_over
        calc f' ≫ (Y' ↘ Spec (.of K))
            = chainComp step'' ≫ (e0''.hom ≫ U'.ι) ≫ (Y' ↘ Spec (.of K)) :=
              Category.assoc (chainComp step'') (e0''.hom ≫ U'.ι) (Y' ↘ Spec (.of K))
          _ = chainComp step'' ≫ e0''.hom ≫ (U'.ι ≫ (Y' ↘ Spec (.of K))) :=
              congrArg (chainComp step'' ≫ ·) (Category.assoc e0''.hom U'.ι (Y' ↘ Spec (.of K)))
          _ = chainComp step'' ≫ (e0''.hom ≫ (U'.toScheme ↘ Spec (.of K))) := by
              rw [Scheme.Opens.ι_comp_over]
          _ = chainComp step'' ≫ (instE'' 0).hom := by
              congr 1; exact he0''.comp_over
          _ = instP_out.hom := hc⟩
    have hψK : @Scheme.Hom.IsOver _ _ ψ (Spec (.of K)) instP_out _ :=
      ⟨by
        have h1 : toX ≫ (X ↘ Spec (.of K)) = (instE (Fin.last (r + 1))).hom := htoXK.comp_over
        have h2 : ψ_top ≫ (instE (Fin.last (r + 1))).hom = instP'.hom := hψtop_K.comp_over
        calc ψ ≫ (X ↘ Spec (.of K))
            = eqToHom hlast ≫ (ψ_top ≫ toX) ≫ (X ↘ Spec (.of K)) :=
              Category.assoc (eqToHom hlast) (ψ_top ≫ toX) (X ↘ Spec (.of K))
          _ = eqToHom hlast ≫ ψ_top ≫ (toX ≫ (X ↘ Spec (.of K))) :=
              congrArg (eqToHom hlast ≫ ·) (Category.assoc ψ_top toX (X ↘ Spec (.of K)))
          _ = eqToHom hlast ≫ ψ_top ≫ (instE (Fin.last (r + 1))).hom := by rw [h1]
          _ = eqToHom hlast ≫ instP'.hom := by rw [h2]
          _ = instP_out.hom := htopK⟩
    have hgf' : IsGenericallyFinite f' :=
      (isGenericallyFinite_chainComp instE'' hE'' step'' hstep'').comp
        (isGenericallyFinite_of_isBirational (e0''.hom ≫ U'.ι))
    have hcompat_eq : ψ ≫ f = f' ≫ φ := by
      calc ψ ≫ f = eqToHom hlast ≫ ψ_top ≫ (toX ≫ f) := by simp only [ψ, Category.assoc]
        _ = eqToHom hlast ≫ (ψ_top ≫ step (Fin.last r)) ≫ φ_r := by
            rw [hcompat, chainComp_succ]; simp only [Category.assoc]; rfl
        _ = eqToHom hlast ≫ step_top ≫ toP₀ ≫ (ψ₀ ≫ φ_r) := by
            rw [hcomm_top]; simp only [Category.assoc]
        _ = eqToHom hlast ≫ step_top ≫ (toP₀ ≫ f₀) ≫ φ := by
            rw [hcomp₀]; simp only [Category.assoc]
        _ = (eqToHom hlast ≫ step_top ≫ chainComp step' ≫ e0'.hom) ≫ U'.ι ≫ φ := by
            rw [hcompat₀]; simp only [Category.assoc]
        _ = f' ≫ φ := by rw [← hchain'']; simp only [f', Category.assoc]
    have hrd_f' : @HasResolventDegreeLe K _ P_out Y' instP_out _ f' d :=
      (hasResolventDegreeLe_iff K f' d).mpr
        ⟨hgf', hP_out, hY', hf'K, U', hU', s + 1, E'', instE'', hE'', e0'', he0'',
          step'', hstep'', 𝟙 _, ⟨Category.id_comp _⟩, inferInstance, Category.id_comp _⟩
    exact ⟨P_out, instP_out, hP_out, f', ψ, hdom_f', hdom_ψ, hf'K, hψK, hcompat_eq, hrd_f'⟩

private lemma hasResolventDegreeLe_stack_towers {K : Type u} [Field K] {d r : ℕ}
    {U_Y : Scheme.{u}} [Scheme.Over U_Y (Spec (.of K))] [U_Y.IsVarietyOver K]
    (E₁ : Fin (r + 1) → Scheme.{u}) (instE₁ : ∀ i, (E₁ i).Over (Spec (.of K)))
    (hE₁ : ∀ i, @Scheme.IsVarietyOver (E₁ i) K _ (instE₁ i))
    (e0₁ : E₁ 0 ≅ U_Y) (he0₁ : @Scheme.Hom.IsOver _ _ e0₁.hom (Spec (.of K)) (instE₁ 0) _)
    (step₁ : ∀ i : Fin r, E₁ i.succ ⟶ E₁ i.castSucc)
    (hstep₁ : ∀ i : Fin r, @HasEssentialDimLe K _ (E₁ i.succ) (E₁ i.castSucc)
      (instE₁ i.succ) (instE₁ i.castSucc) (step₁ i) d) :
    ∀ {s : ℕ} (E₂ : Fin (s + 1) → Scheme.{u}) (instE₂ : ∀ j, (E₂ j).Over (Spec (.of K)))
      (_hE₂ : ∀ j, @Scheme.IsVarietyOver (E₂ j) K _ (instE₂ j))
      (step₂ : ∀ j : Fin s, E₂ j.succ ⟶ E₂ j.castSucc)
      (_hstep₂ : ∀ j : Fin s, @HasEssentialDimLe K _ (E₂ j.succ) (E₂ j.castSucc)
        (instE₂ j.succ) (instE₂ j.castSucc) (step₂ j) d)
      (bridge : E₂ 0 ⟶ E₁ (Fin.last r))
      (_hbridge : @HasEssentialDimLe K _ (E₂ 0) (E₁ (Fin.last r))
        (instE₂ 0) (instE₁ (Fin.last r)) bridge d),
      ∃ (E' : Fin (r + s + 2) → Scheme.{u}) (instE' : ∀ k, (E' k).Over (Spec (.of K))),
        (∀ k, @Scheme.IsVarietyOver (E' k) K _ (instE' k)) ∧
        ∃ (e0' : E' 0 ≅ U_Y), @Scheme.Hom.IsOver _ _ e0'.hom (Spec (.of K)) (instE' 0) _ ∧
        ∃ (step' : ∀ k : Fin (r + s + 1), E' k.succ ⟶ E' k.castSucc),
          (∀ k : Fin (r + s + 1), @HasEssentialDimLe K _ (E' k.succ) (E' k.castSucc)
            (instE' k.succ) (instE' k.castSucc) (step' k) d) ∧
          ∃ (hlast : E' (Fin.last (r + s + 1)) = E₂ (Fin.last s)),
            eqToHom hlast ≫ (instE₂ (Fin.last s)).hom = (instE' (Fin.last (r + s + 1))).hom ∧
            chainComp step' ≫ e0'.hom =
              eqToHom hlast ≫ chainComp step₂ ≫ bridge ≫ chainComp step₁ ≫ e0₁.hom
  | 0, E₂, instE₂, hE₂, step₂, _, bridge, hbridge => by
    obtain ⟨E', instE', hE', e0', he0', step', hstep', hlast, heq_last, hchain⟩ :=
      hasResolventDegreeLe_snoc_step E₁ instE₁ hE₁ e0₁ he0₁ step₁ hstep₁ (E₂ 0) bridge hbridge
    refine ⟨E', instE', hE', e0', he0', step', hstep', hlast, heq_last, ?_⟩
    have h0 : chainComp step₂ ≫ bridge = bridge := Category.id_comp _
    rw [hchain, ← Category.assoc (chainComp step₂) bridge, h0]
  | s + 1, E₂, instE₂, hE₂, step₂, hstep₂, bridge, hbridge => by
    obtain ⟨E', instE', hE', e0', he0', step', hstep', hlast', heq_last', hchain'⟩ :=
      hasResolventDegreeLe_stack_towers E₁ instE₁ hE₁ e0₁ he0₁ step₁ hstep₁
        (fun j ↦ E₂ j.castSucc) (fun j ↦ instE₂ j.castSucc) (fun j ↦ hE₂ j.castSucc)
        (fun j ↦ step₂ j.castSucc) (fun j ↦ hstep₂ j.castSucc) bridge hbridge
    let bridge' : E₂ (Fin.last (s + 1)) ⟶ E' (Fin.last (r + s + 1)) :=
      step₂ (Fin.last s) ≫ eqToHom hlast'.symm
    have hbridge' : @HasEssentialDimLe K _ (E₂ (Fin.last (s + 1))) (E' (Fin.last (r + s + 1)))
        (instE₂ (Fin.last (s + 1))) (instE' (Fin.last (r + s + 1))) bridge' d :=
      hasEssentialDimLe_cast_eq rfl hlast' (Category.id_comp _) heq_last'
        (by simp [bridge']) (hstep₂ (Fin.last s))
    obtain ⟨E'', instE'', hE'', e0'', he0'', step'', hstep'', hlast'', heq_last'', hchain''⟩ :=
      hasResolventDegreeLe_snoc_step E' instE' hE' e0' he0' step' hstep'
        (E₂ (Fin.last (s + 1))) bridge' hbridge'
    refine ⟨E'', instE'', hE'', e0'', he0'', step'', hstep'', hlast'', heq_last'', ?_⟩
    have heq_sub : eqToHom hlast'.symm ≫ chainComp step' ≫ e0'.hom =
        (chainComp (r := s) (E := fun j ↦ E₂ j.castSucc) (fun j ↦ step₂ j.castSucc)) ≫
          bridge ≫ chainComp step₁ ≫ e0₁.hom := by
      rw [hchain', ← Category.assoc (eqToHom hlast'.symm), eqToHom_trans, eqToHom_refl,
        Category.id_comp]
    have hcs : (step₂ (Fin.last s) ≫
          chainComp (r := s) (E := fun j ↦ E₂ j.castSucc) (fun j ↦ step₂ j.castSucc)) =
        chainComp step₂ := (chainComp_succ step₂).symm
    have hassoc1 : step₂ (Fin.last s) ≫
          ((chainComp (r := s) (E := fun j ↦ E₂ j.castSucc) (fun j ↦ step₂ j.castSucc)) ≫
            bridge ≫ chainComp step₁ ≫ e0₁.hom) =
        (step₂ (Fin.last s) ≫
          chainComp (r := s) (E := fun j ↦ E₂ j.castSucc) (fun j ↦ step₂ j.castSucc)) ≫
          bridge ≫ chainComp step₁ ≫ e0₁.hom :=
      (Category.assoc _ _ _).symm
    have hstep_sub : step₂ (Fin.last s) ≫
          ((chainComp (r := s) (E := fun j ↦ E₂ j.castSucc) (fun j ↦ step₂ j.castSucc)) ≫
            bridge ≫ chainComp step₁ ≫ e0₁.hom) =
        chainComp step₂ ≫ bridge ≫ chainComp step₁ ≫ e0₁.hom :=
      hassoc1.trans (congrArg
        (fun f : E₂ (Fin.last (s + 1)) ⟶ E₂ 0 ↦ f ≫ bridge ≫ chainComp step₁ ≫ e0₁.hom) hcs)
    calc chainComp step'' ≫ e0''.hom
        = eqToHom hlast'' ≫ (step₂ (Fin.last s) ≫ eqToHom hlast'.symm) ≫
            chainComp step' ≫ e0'.hom := hchain''
      _ = eqToHom hlast'' ≫ step₂ (Fin.last s) ≫
            (eqToHom hlast'.symm ≫ chainComp step' ≫ e0'.hom) := by
          rw [Category.assoc (step₂ (Fin.last s))]
      _ = eqToHom hlast'' ≫ step₂ (Fin.last s) ≫
            ((chainComp (r := s) (E := fun j ↦ E₂ j.castSucc) (fun j ↦ step₂ j.castSucc)) ≫
              bridge ≫ chainComp step₁ ≫ e0₁.hom) := by
          rw [heq_sub]
      _ = eqToHom hlast'' ≫ chainComp step₂ ≫ bridge ≫ chainComp step₁ ≫ e0₁.hom := by
          rw [hstep_sub]

/-- **Tower composition**: if `f : X ⟶ Y` and `g : Y ⟶ Z` are generically finite `K`-morphisms
of `K`-varieties with `HasResolventDegreeLe K f d` and `HasResolventDegreeLe K g d`, then
`HasResolventDegreeLe K (f ≫ g) d`. -/
theorem HasResolventDegreeLe.comp {K : Type u} [Field K] {X Y Z : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))] [Scheme.Over Z (Spec (.of K))]
    {f : X ⟶ Y} {g : Y ⟶ Z} {d : ℕ}
    (hf : HasResolventDegreeLe K f d) (hg : HasResolventDegreeLe K g d) :
    HasResolventDegreeLe K (f ≫ g) d := by
  rw [hasResolventDegreeLe_iff] at hf hg
  rcases hf with ⟨hgf, hX, hY, hfK, U, hU, r, E, instE, hE, e0, he0, step, hstep,
    toX, htoXK, hdom_toX, hcompat⟩
  rcases hg with ⟨hgg, _, hZ, hgK, U_Z, hUZ, s, E₂, instE₂, hE₂, e0₂, he0₂, step₂, hstep₂,
    toY, htoYK, hdom_toY, hcompat₂⟩
  have := hX.toIsIntegral; have := hY.toIsIntegral; have := hZ.toIsIntegral
  obtain ⟨P', instP', hP', f', ψ, _, hdom_ψ, _, hψK, hcomp_eq, hrd'⟩ :=
    exists_tower_pullback_of_hasResolventDegreeLe (K := K) (d := d) hgf U hU E instE hE e0 he0
      step hstep toX htoXK hdom_toX hcompat toY
  rw [hasResolventDegreeLe_iff] at hrd'
  rcases hrd' with ⟨_, _, _, _, U', hU', r', E₁, instE₁, hE₁, e0₁, he0₁, step₁, hstep₁,
    toP', htoP'K, hdom_toP', hcompat₁⟩
  have ⟨u₀', hu₀'⟩ := hU'
  have : Nonempty U' := ⟨⟨u₀', hu₀'⟩⟩
  have := (hE₂ (Fin.last s)).toIsIntegral; have := (hE₁ 0).toIsIntegral
  have : IsIntegral U'.toScheme := isIntegral_of_isOpenImmersion U'.ι
  have : IsDominant U'.ι := Opens.isDominant_ι (U'.isOpen.dense ⟨u₀', hu₀'⟩)
  have : IsBirational e0₁.hom := IsBirational.of_isIso e0₁.hom
  have : IsBirational U'.ι := IsBirational.of_isOpenImmersion_of_isDominant U'.ι
  have : IsBirational (e0₁.hom ≫ U'.ι) := IsBirational.comp e0₁.hom U'.ι
  have hbridge_K : @Scheme.Hom.IsOver _ _ (e0₁.hom ≫ U'.ι) (Spec (.of K))
      (instE₁ 0) (instE₂ (Fin.last s)) :=
    ⟨by rw [Category.assoc, Scheme.Opens.ι_comp_over, he0₁.comp_over]⟩
  have hbridge_ed : @HasEssentialDimLe K _ (E₁ 0) (E₂ (Fin.last s))
      (instE₁ 0) (instE₂ (Fin.last s)) (e0₁.hom ≫ U'.ι) d :=
    (@HasEssentialDimLe.of_isBirational K _ (E₁ 0) (E₂ (Fin.last s)) (instE₁ 0)
      (instE₂ (Fin.last s)) (hE₁ 0) (hE₂ (Fin.last s)) (e0₁.hom ≫ U'.ι) _ hbridge_K).mono
      (Nat.zero_le d)
  obtain ⟨E_out, instE_out, hE_out, e0_out, he0_out, step_out, hstep_out, hlast, heq_last,
      hchain_out⟩ :=
    hasResolventDegreeLe_stack_towers E₂ instE₂ hE₂ e0₂ he0₂ step₂ hstep₂ E₁ instE₁ hE₁
      step₁ hstep₁ (e0₁.hom ≫ U'.ι) hbridge_ed
  let toX' : E_out (Fin.last (s + r' + 1)) ⟶ X := eqToHom hlast ≫ toP' ≫ ψ
  have htoX'K : @Scheme.Hom.IsOver _ _ toX' (Spec (.of K)) (instE_out (Fin.last (s + r' + 1))) _ :=
    ⟨by
      have h1 : ψ ≫ (X ↘ Spec (.of K)) = instP'.hom := hψK.comp_over
      have h2 : toP' ≫ instP'.hom = (instE₁ (Fin.last r')).hom := htoP'K.comp_over
      calc toX' ≫ (X ↘ Spec (.of K))
          = eqToHom hlast ≫ (toP' ≫ ψ) ≫ (X ↘ Spec (.of K)) :=
            Category.assoc (eqToHom hlast) (toP' ≫ ψ) (X ↘ Spec (.of K))
        _ = eqToHom hlast ≫ toP' ≫ (ψ ≫ (X ↘ Spec (.of K))) :=
            congrArg (eqToHom hlast ≫ ·) (Category.assoc toP' ψ (X ↘ Spec (.of K)))
        _ = eqToHom hlast ≫ toP' ≫ instP'.hom := by rw [h1]
        _ = eqToHom hlast ≫ (instE₁ (Fin.last r')).hom := by rw [h2]
        _ = (instE_out (Fin.last (s + r' + 1))).hom := heq_last⟩
  have := (hE₁ (Fin.last r')).toIsIntegral; have := hP'.toIsIntegral
  have hdom_toX' : IsDominant toX' := inferInstance
  have hcompat_out : toX' ≫ (f ≫ g) = chainComp step_out ≫ e0_out.hom ≫ U_Z.ι := by
    calc toX' ≫ (f ≫ g)
        = eqToHom hlast ≫ toP' ≫ (ψ ≫ f) ≫ g := by simp only [toX', Category.assoc]
      _ = eqToHom hlast ≫ (toP' ≫ f') ≫ (toY ≫ g) := by
          rw [hcomp_eq]; simp only [Category.assoc]
      _ = (eqToHom hlast ≫ chainComp step₁ ≫ (e0₁.hom ≫ U'.ι) ≫ chainComp step₂ ≫ e0₂.hom) ≫
            U_Z.ι := by rw [hcompat₁, hcompat₂]; simp only [Category.assoc]
      _ = chainComp step_out ≫ e0_out.hom ≫ U_Z.ι := by rw [← hchain_out, Category.assoc]
  rw [hasResolventDegreeLe_iff]
  exact ⟨hgf.comp hgg, hX, hZ, inferInstance, U_Z, hUZ, s + r' + 1, E_out, instE_out, hE_out,
    e0_out, he0_out, step_out, hstep_out, toX', htoX'K, hdom_toX', hcompat_out⟩

private lemma hasResolventDegreeLe_of_comp_left {K : Type u} [Field K] {d : ℕ}
    {E X Y : Scheme.{u}} [Scheme.Over E (Spec (.of K))] [Scheme.Over X (Spec (.of K))]
    [Scheme.Over Y (Spec (.of K))] [hE : Scheme.IsVarietyOver (X := E) K]
    [hX : Scheme.IsVarietyOver (X := X) K] [hY : Scheme.IsVarietyOver (X := Y) K]
    (toX : E ⟶ X) (f : X ⟶ Y) (hf : IsGenericallyFinite f)
    [htoX : Scheme.Hom.IsOver toX (Spec (.of K))] [Scheme.Hom.IsOver f (Spec (.of K))]
    [IsDominant toX] (hcomp : HasResolventDegreeLe K (toX ≫ f) d) :
    HasResolventDegreeLe K f d := by
  have := hE.toIsIntegral; have := hX.toIsIntegral; have := hY.toIsIntegral
  rw [hasResolventDegreeLe_iff] at hcomp ⊢
  rcases hcomp with ⟨_, _, _, _, U, hU, r, E', instE', hE', e0, he0, step, hstep,
    toE, htoEK, hdom_toE, hcompat⟩
  have := (hE' (Fin.last r)).toIsIntegral
  exact ⟨hf, hX, hY, inferInstance, U, hU, r, E', instE', hE', e0, he0, step, hstep,
    toE ≫ toX, ⟨by rw [Category.assoc, htoX.comp_over, htoEK.comp_over]⟩,
    inferInstance, by rw [Category.assoc, hcompat]⟩

private lemma isGenericallyFinite_chainComp_of_rd {K : Type u} [Field K] {d : ℕ} :
    ∀ {r : ℕ} {E : Fin (r + 1) → Scheme.{u}} (instE : ∀ i, (E i).Over (Spec (.of K)))
      (hE : ∀ i, @Scheme.IsVarietyOver (E i) K _ (instE i))
      (step : ∀ i : Fin r, E i.succ ⟶ E i.castSucc),
      (∀ i : Fin r, @HasResolventDegreeLe K _ (E i.succ) (E i.castSucc)
        (instE i.succ) (instE i.castSucc) (step i) d) →
      have : IsIntegral (E (Fin.last r)) := (hE (Fin.last r)).toIsIntegral
      have : IsIntegral (E 0) := (hE 0).toIsIntegral
      IsGenericallyFinite (chainComp step)
  | 0, E, instE, hE, step, _ => by
    have : IsIntegral (E (Fin.last 0)) := (hE (Fin.last 0)).toIsIntegral
    have : IsIntegral (E 0) := (hE 0).toIsIntegral
    rw [chainComp_zero]
    exact isGenericallyFinite_of_isBirational (𝟙 _)
  | r + 1, E, instE, hE, step, hstep => by
    have := (hE (Fin.last (r + 1))).toIsIntegral
    have := (hE (Fin.last r).castSucc).toIsIntegral; have := (hE 0).toIsIntegral
    rw [chainComp_succ]
    exact (hstep (Fin.last r)).1.comp (isGenericallyFinite_chainComp_of_rd
      (fun i ↦ instE i.castSucc) (fun i ↦ hE i.castSucc) (fun i ↦ step i.castSucc)
      (fun i ↦ hstep i.castSucc))

/-- **Tower flattening**: if `f : X ⟶ Y` is a generically finite `K`-morphism of `K`-varieties
factoring through a finite tower `E r ⟶ ⋯ ⟶ E 0 ≅ U ⊆ Y` of morphisms with
`HasResolventDegreeLe K (step i) d` (and `toX : E r ⟶ X` dominant), then
`HasResolventDegreeLe K f d`. -/
theorem HasResolventDegreeLe.of_tower {K : Type u} [Field K] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    [hX : Scheme.IsVarietyOver (X := X) K] [hY : Scheme.IsVarietyOver (X := Y) K]
    (f : X ⟶ Y) (hf : IsGenericallyFinite f) [hfK : Scheme.Hom.IsOver f (Spec (.of K))]
    {d : ℕ} (U : Y.Opens) (hU : Nonempty U) :
    ∀ {r : ℕ} (E : Fin (r + 1) → Scheme.{u}) (instE : ∀ i, (E i).Over (Spec (.of K)))
      (_ : ∀ i, @Scheme.IsVarietyOver (E i) K _ (instE i))
      (e0 : E 0 ≅ U.toScheme) (_ : @Scheme.Hom.IsOver _ _ e0.hom (Spec (.of K)) (instE 0) _)
      (step : ∀ i : Fin r, E i.succ ⟶ E i.castSucc)
      (_ : ∀ i : Fin r, @HasResolventDegreeLe K _ (E i.succ) (E i.castSucc)
        (instE i.succ) (instE i.castSucc) (step i) d)
      (toX : E (Fin.last r) ⟶ X)
      (_ : @Scheme.Hom.IsOver _ _ toX (Spec (.of K)) (instE (Fin.last r)) _)
      (_ : IsDominant toX) (_ : toX ≫ f = chainComp step ≫ e0.hom ≫ U.ι),
      HasResolventDegreeLe K f d
  | 0, E, instE, hE, e0, _, step, _, toX, _, _, hcompat => by
    have := hX.toIsIntegral; have := hY.toIsIntegral
    obtain ⟨⟨u₀, hu₀⟩⟩ := hU; have : Nonempty U := ⟨⟨u₀, hu₀⟩⟩
    have : IsIntegral U.toScheme := isIntegral_of_isOpenImmersion U.ι
    have : IsIntegral (E 0) := (hE 0).toIsIntegral
    have : IsDominant U.ι := Opens.isDominant_ι (U.isOpen.dense ⟨u₀, hu₀⟩)
    have : IsBirational e0.hom := IsBirational.of_isIso e0.hom
    have : IsBirational U.ι := IsBirational.of_isOpenImmersion_of_isDominant U.ι
    have hbir_comp : IsBirational (toX ≫ f) := by
      have hce : chainComp step ≫ e0.hom ≫ U.ι = e0.hom ≫ U.ι := Category.id_comp _
      rw [hcompat, hce]; exact IsBirational.comp e0.hom U.ι
    have hbir_f : IsBirational f := @isBirational_of_comp_left_of_isGenericallyFinite K _
      (E 0) X Y (instE 0) _ _ (hE 0) hX hY toX f hf hfK hbir_comp
    exact ((HasEssentialDimLe.of_isBirational f).hasResolventDegreeLe).mono (Nat.zero_le d)
  | r + 1, E, instE, hE, e0, he0, step, hstep, toX, htoXK, hdom_toX, hcompat => by
    have := hX.toIsIntegral; have := hY.toIsIntegral
    obtain ⟨⟨u₀, hu₀⟩⟩ := hU; have : Nonempty U := ⟨⟨u₀, hu₀⟩⟩
    let E₀ : Fin (r + 1) → Scheme.{u} := fun i ↦ E i.castSucc
    let instE₀ : ∀ i, (E₀ i).Over (Spec (.of K)) := fun i ↦ instE i.castSucc
    have hE₀ : ∀ i, @Scheme.IsVarietyOver (E₀ i) K _ (instE₀ i) := fun i ↦ hE i.castSucc
    let step₀ : ∀ i : Fin r, E₀ i.succ ⟶ E₀ i.castSucc := fun i ↦ step i.castSucc
    have hstep₀ : ∀ i : Fin r, @HasResolventDegreeLe K _ (E₀ i.succ) (E₀ i.castSucc)
        (instE₀ i.succ) (instE₀ i.castSucc) (step₀ i) d := fun i ↦ hstep i.castSucc
    let φ_r : E₀ (Fin.last r) ⟶ Y := chainComp step₀ ≫ e0.hom ≫ U.ι
    have : IsIntegral (E₀ (Fin.last r)) := (hE₀ (Fin.last r)).toIsIntegral
    have : IsIntegral (E₀ 0) := (hE₀ 0).toIsIntegral
    have : IsIntegral (E 0) := (hE 0).toIsIntegral
    have : IsIntegral U.toScheme := isIntegral_of_isOpenImmersion U.ι
    have : IsDominant U.ι := Opens.isDominant_ι (U.isOpen.dense ⟨u₀, hu₀⟩)
    have : IsBirational e0.hom := IsBirational.of_isIso e0.hom
    have : IsBirational U.ι := IsBirational.of_isOpenImmersion_of_isDominant U.ι
    have hgf_r : IsGenericallyFinite φ_r :=
      (isGenericallyFinite_chainComp_of_rd instE₀ hE₀ step₀ hstep₀).comp
        (isGenericallyFinite_of_isBirational (e0.hom ≫ U.ι))
    have hchain_K : @Scheme.Hom.IsOver _ _ (chainComp step₀) (Spec (.of K))
        (instE₀ (Fin.last r)) (instE₀ 0) :=
      isOver_chainComp instE₀ step₀ fun i ↦ (hstep₀ i).2.2.2.1
    have hφ_r_K : @Scheme.Hom.IsOver _ _ φ_r (Spec (.of K)) (instE₀ (Fin.last r)) _ :=
      ⟨by
        calc φ_r ≫ (Y ↘ Spec (.of K))
            = chainComp step₀ ≫ (e0.hom ≫ U.ι) ≫ (Y ↘ Spec (.of K)) :=
              Category.assoc (chainComp step₀) (e0.hom ≫ U.ι) (Y ↘ Spec (.of K))
          _ = chainComp step₀ ≫ e0.hom ≫ (U.ι ≫ (Y ↘ Spec (.of K))) :=
              congrArg (chainComp step₀ ≫ ·) (Category.assoc e0.hom U.ι (Y ↘ Spec (.of K)))
          _ = chainComp step₀ ≫ (e0.hom ≫ (U.toScheme ↘ Spec (.of K))) := by
              rw [Scheme.Opens.ι_comp_over]
          _ = chainComp step₀ ≫ (instE₀ 0).hom := by
              congr 1; exact he0.comp_over
          _ = (instE₀ (Fin.last r)).hom := hchain_K.comp_over⟩
    have hrd_φr : @HasResolventDegreeLe K _ (E₀ (Fin.last r)) Y (instE₀ (Fin.last r)) _ φ_r d :=
      @HasResolventDegreeLe.of_tower K _ (E₀ (Fin.last r)) Y (instE₀ (Fin.last r)) _
        (hE₀ (Fin.last r)) hY φ_r hgf_r hφ_r_K d U ‹Nonempty U› r E₀ instE₀ hE₀ e0 he0
        step₀ hstep₀ (𝟙 _) ⟨Category.id_comp _⟩ inferInstance (Category.id_comp _)
    have hrd_comp : @HasResolventDegreeLe K _ (E (Fin.last (r + 1))) Y
        (instE (Fin.last (r + 1))) _ (toX ≫ f) d := by
      have : toX ≫ f = step (Fin.last r) ≫ φ_r := by
        rw [hcompat, chainComp_succ]; rfl
      rw [this]
      exact @HasResolventDegreeLe.comp K _ (E (Fin.last (r + 1))) (E₀ (Fin.last r)) Y
        (instE (Fin.last (r + 1))) (instE₀ (Fin.last r)) _ (step (Fin.last r)) φ_r d
        (hstep (Fin.last r)) hrd_φr
    exact @hasResolventDegreeLe_of_comp_left K _ d (E (Fin.last (r + 1))) X Y
      (instE (Fin.last (r + 1))) _ _ (hE (Fin.last (r + 1))) hX hY toX f hf htoXK hfK
      hdom_toX hrd_comp

private lemma hasResolventDegreeLe_shrink_finite_tower {K : Type u} [Field K] {d : ℕ} :
    ∀ {r : ℕ} {Y : Scheme.{u}} [Scheme.Over Y (Spec (.of K))] [_hY : Y.IsVarietyOver K]
      (U : Y.Opens) (_hU : Nonempty U)
      (E : Fin (r + 1) → Scheme.{u}) (instE : ∀ i, (E i).Over (Spec (.of K)))
      (_hE : ∀ i, @Scheme.IsVarietyOver (E i) K _ (instE i))
      (e0 : E 0 ≅ U.toScheme) (_he0 : @Scheme.Hom.IsOver _ _ e0.hom (Spec (.of K)) (instE 0) _)
      (step : ∀ i : Fin r, E i.succ ⟶ E i.castSucc)
      (_hstep : ∀ i : Fin r, @HasEssentialDimLe K _ (E i.succ) (E i.castSucc)
        (instE i.succ) (instE i.castSucc) (step i) d)
      (O_U : U.toScheme.Opens) (_hO_U : Nonempty O_U),
      ∃ (U_good : U.toScheme.Opens) (_hUg_ne : Nonempty U_good),
        U_good ≤ O_U ∧ IsAffine U_good.toScheme ∧
        ∀ (Y_in : Scheme.{u}) [Y_in.Over (Spec (.of K))] [Y_in.IsVarietyOver K]
          (W₂ : Y_in.Opens) (_hW₂ : Nonempty W₂) [IsAffine W₂.toScheme]
          (ψ₀ : W₂.toScheme ⟶ U_good.toScheme) [ψ₀.IsOver (Spec (.of K))],
          ∃ (T : Scheme.{u}) (instT : T.Over (Spec (.of K))),
            @Scheme.IsVarietyOver T K _ instT ∧
            ∃ (ψ_T : T ⟶ E (Fin.last r)) (π_T : T ⟶ W₂.toScheme),
              IsFinite π_T ∧ IsDominant π_T ∧
              @Scheme.Hom.IsOver _ _ ψ_T (Spec (.of K)) instT (instE (Fin.last r)) ∧
              @Scheme.Hom.IsOver _ _ π_T (Spec (.of K)) instT _ ∧
              @HasResolventDegreeLe K _ T W₂.toScheme instT _ π_T d ∧
              ψ_T ≫ chainComp step ≫ e0.hom = π_T ≫ ψ₀ ≫ U_good.ι
  | 0, Y, _, hY, U, hU, E, instE, hE, e0, he0, step, _, O_U, hO_U => by
    have := hY.toIsIntegral; have := hU; obtain ⟨o₀, ho₀⟩ := hO_U
    obtain ⟨_, ⟨U_g', hUg_aff, rfl⟩, ho₀Ug, hUg_le⟩ :=
      U.toScheme.isBasis_affineOpens.exists_subset_of_mem_open ho₀ O_U.isOpen
    let U_good : U.toScheme.Opens := U_g'
    have hUg_ne : Nonempty U_good := ⟨⟨o₀, ho₀Ug⟩⟩; have : IsAffine U_good.toScheme := hUg_aff
    refine ⟨U_good, hUg_ne, hUg_le, hUg_aff, fun Y_in _ hY_in W₂ hW₂ _ ψ₀ hψ₀K ↦ ?_⟩
    have := hY_in.toIsIntegral; have := hW₂
    have : IsIntegral W₂.toScheme := isIntegral_of_isOpenImmersion W₂.ι
    have : IsIntegral U_good.toScheme := isIntegral_of_isOpenImmersion U_good.ι
    have : IsIntegral (E 0) := (hE 0).toIsIntegral
    let ψ_T : W₂.toScheme ⟶ E 0 := ψ₀ ≫ U_good.ι ≫ e0.inv
    have hψ_TK : @Scheme.Hom.IsOver _ _ ψ_T (Spec (.of K)) _ (instE 0) :=
      ⟨by change (ψ₀ ≫ U_good.ι ≫ e0.inv) ≫ (let _ := instE 0; E 0 ↘ Spec (.of K)) = _
          have he0inv : e0.inv ≫ (let _ := instE 0; E 0 ↘ Spec (.of K)) =
              U.toScheme ↘ Spec (.of K) := by
            rw [Iso.inv_comp_eq]; exact he0.comp_over.symm
          rw [Category.assoc, Category.assoc, he0inv, Scheme.Opens.ι_comp_over, hψ₀K.comp_over]⟩
    refine ⟨W₂.toScheme, inferInstance, inferInstance, ψ_T, 𝟙 W₂.toScheme,
      inferInstance, inferInstance, hψ_TK, ⟨Category.id_comp _⟩,
      ((HasEssentialDimLe.of_isBirational (𝟙 _)).hasResolventDegreeLe).mono (Nat.zero_le d),
      by rw [chainComp_zero, Category.id_comp, Category.assoc]; simp⟩
  | r + 1, Y, _, hY, U, hU, E, instE, hE, e0, he0, step, hstep, O_U, hO_U => by
    have := hY.toIsIntegral; have := hU
    have hstep_top := hstep (Fin.last r)
    rw [hasEssentialDimLe_iff] at hstep_top
    rcases hstep_top with ⟨_, hEt, hEc, htop_K, U_r, hUr, W_r, Z_r, instWr, instZr,
      hWr, hZr, hdim_r, g_r, h_r, hfin_r, hdom_gr, hgK_r, hhK_r, P_r, instPr, hPr,
      πW_r, πU_r, hdom_πUr, hπWrK, hπUrK, hcomm_r, hci_r, e_r, he_r⟩
    have := hEt.toIsIntegral; have := hEc.toIsIntegral; have := hPr.toIsIntegral; have := hUr
    have : IsFinite g_r := hfin_r
    have : IsFinite πU_r := by rw [← Limits.pullback.lift_snd πW_r πU_r hcomm_r]; infer_instance
    have hne_src_r : Nonempty e_r.source := ⟨⟨_, e_r.dense_source.nonempty.some_mem⟩⟩
    obtain ⟨U'_r, hUr', hUr'_le⟩ := @exists_nonempty_open_preimage_le_of_isGenericallyFinite
      K _ P_r U_r.toScheme instPr _ hPr inferInstance πU_r
      (IsGenericallyFinite.of_isFinite_of_isDominant πU_r) hπUrK e_r.source hne_src_r
    obtain ⟨u_r', hu_r'⟩ := hUr'
    let U_r_sub : (E (Fin.last r).castSucc).Opens := U_r.ι ''ᵁ U'_r
    have hne_Ur_sub : Nonempty U_r_sub := ⟨⟨U_r.ι u_r', u_r', hu_r', rfl⟩⟩
    let E₀ : Fin (r + 1) → Scheme.{u} := fun i ↦ E i.castSucc
    let instE₀ : ∀ i, (E₀ i).Over (Spec (.of K)) := fun i ↦ instE i.castSucc
    have hE₀ : ∀ i, @Scheme.IsVarietyOver (E₀ i) K _ (instE₀ i) := fun i ↦ hE i.castSucc
    let step₀ : ∀ i : Fin r, E₀ i.succ ⟶ E₀ i.castSucc := fun i ↦ step i.castSucc
    have hstep₀ : ∀ i : Fin r, @HasEssentialDimLe K _ (E₀ i.succ) (E₀ i.castSucc)
        (instE₀ i.succ) (instE₀ i.castSucc) (step₀ i) d := fun i ↦ hstep i.castSucc
    let e0₀ : E₀ 0 ≅ U.toScheme := e0
    have he0₀ : @Scheme.Hom.IsOver _ _ e0₀.hom (Spec (.of K)) (instE₀ 0) _ := he0
    let c₀ : E₀ (Fin.last r) ⟶ U.toScheme := chainComp step₀ ≫ e0₀.hom
    have : IsIntegral (E₀ 0) := (hE₀ 0).toIsIntegral
    have : IsIntegral (E 0) := (hE 0).toIsIntegral
    have : IsIntegral U.toScheme := isIntegral_of_isOpenImmersion U.ι
    have hc₀_K : @Scheme.Hom.IsOver _ _ c₀ (Spec (.of K)) (instE₀ (Fin.last r)) _ :=
      ⟨by change (chainComp step₀ ≫ e0₀.hom) ≫ _ = _
          rw [Category.assoc, he0₀.comp_over,
            (isOver_chainComp instE₀ step₀ fun i ↦ (hstep₀ i).2.2.2.1).comp_over]⟩
    have hc₀_gf : IsGenericallyFinite c₀ :=
      (isGenericallyFinite_chainComp instE₀ hE₀ step₀ hstep₀).comp
        (isGenericallyFinite_of_isBirational e0₀.hom)
    obtain ⟨O'_U, hO'_U, hO'_le⟩ :=
      exists_nonempty_open_preimage_le_of_isGenericallyFinite (K := K) c₀ hc₀_gf U_r_sub
    obtain ⟨o₀, ho₀⟩ := hO_U; obtain ⟨o', ho'⟩ := hO'_U
    let O_int : U.toScheme.Opens := O_U ⊓ O'_U
    have hO_int : Nonempty O_int := ⟨⟨genericPoint U.toScheme,
      (genericPoint_specializes o₀).mem_open O_U.isOpen ho₀,
      (genericPoint_specializes o').mem_open O'_U.isOpen ho'⟩⟩
    obtain ⟨U_good, hUg_ne, hUg_le, hUg_aff, ih_fun⟩ :=
      hasResolventDegreeLe_shrink_finite_tower (K := K) (d := d) U hU E₀ instE₀ hE₀ e0₀ he0₀
        step₀ hstep₀ O_int hO_int
    refine ⟨U_good, hUg_ne, hUg_le.trans inf_le_left, hUg_aff,
      fun Y_in _ hY_in W₂ hW₂ _ ψ₀ hψ₀K ↦ ?_⟩
    obtain ⟨T₀, instT₀, hT₀, ψ₀_T, π₀_T, hfin_π₀T, hdom_π₀T, hψ₀TK, hπ₀TK,
        hrd₀, hcompat₀⟩ := ih_fun Y_in W₂ hW₂ ψ₀
    have := hT₀.toIsIntegral
    have : IsAffine T₀ := isAffine_of_isAffineHom π₀_T
    have hψ₀T_range : Set.range ψ₀_T ⊆ Set.range U_r.ι := by
      rintro y ⟨t, rfl⟩
      have hc_mem : c₀ (ψ₀_T t) ∈ O'_U := by
        change (ψ₀_T ≫ c₀) t ∈ O'_U
        rw [hcompat₀]
        exact (hUg_le.trans inf_le_right) (ψ₀ (π₀_T t)).2
      obtain ⟨u, _, hu_eq⟩ := hO'_le hc_mem
      exact ⟨u, hu_eq⟩
    let ψ_U : T₀ ⟶ U_r.toScheme := IsOpenImmersion.lift U_r.ι ψ₀_T hψ₀T_range
    have hψU_eq : ψ_U ≫ U_r.ι = ψ₀_T := IsOpenImmersion.lift_fac U_r.ι ψ₀_T hψ₀T_range
    have hψU_range : Set.range ψ_U ⊆ (U'_r : Set U_r.toScheme) := by
      rintro u ⟨t, rfl⟩
      have hc_mem : c₀ (ψ₀_T t) ∈ O'_U := by
        change (ψ₀_T ≫ c₀) t ∈ O'_U
        rw [hcompat₀]
        exact (hUg_le.trans inf_le_right) (ψ₀ (π₀_T t)).2
      obtain ⟨u', hu', hu'_eq⟩ := hO'_le hc_mem
      have heq : ψ_U t = u' := U_r.ι.isOpenEmbedding.injective (by
        rw [← Scheme.Hom.comp_apply, hψU_eq]; exact hu'_eq.symm)
      exact heq ▸ hu'
    have hψU_K : @Scheme.Hom.IsOver _ _ ψ_U (Spec (.of K)) instT₀ _ :=
      ⟨by change ψ_U ≫ U_r.ι ≫ _ = _
          rw [← Category.assoc, hψU_eq]; exact hψ₀TK.comp_over⟩
    obtain ⟨t₀⟩ := (inferInstance : Nonempty T₀)
    have : IsAffine (⊤ : T₀.Opens).toScheme := isAffineOpen_top T₀
    have htop_ψU_K : @Scheme.Hom.IsOver _ _ (T₀.topIso.hom ≫ ψ_U) (Spec (.of K)) _ _ :=
      ⟨by change ((⊤ : T₀.Opens).ι ≫ ψ_U) ≫ _ = _
          rw [Category.assoc, hψU_K.comp_over, Scheme.Opens.ι_comp_over]⟩
    obtain ⟨T, instT, hT, πU_T, hfin_πUT, hdom_πUT, ψ_P, _, hcomm_P, _,
        hed_πUT, hed_top⟩ :=
      @exists_finite_pullback_closed_step K _ d U_r.toScheme P_r W_r Z_r T₀
        inferInstance instPr instWr instZr instT₀ inferInstance hPr hWr hZr hT₀
        hdim_r g_r h_r hfin_r hdom_gr hgK_r hhK_r πW_r πU_r _ hdom_πUr
        hπUrK hcomm_r hci_r (⊤ : T₀.Opens)
        ⟨⟨t₀, trivial⟩⟩ inferInstance (T₀.topIso.hom ≫ ψ_U) htop_ψU_K
    have hψP_range : Set.range ψ_P ⊆ Set.range e_r.source.ι := by
      change Set.range ψ_P ⊆ (e_r.source.ι.opensRange : Set P_r)
      rw [e_r.source.opensRange_ι]
      rintro p ⟨t, rfl⟩; apply hUr'_le; change πU_r (ψ_P t) ∈ U'_r
      rw [← Scheme.Hom.comp_apply, hcomm_P, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
      exact hψU_range ⟨_, rfl⟩
    let ψ_src : T ⟶ e_r.source.toScheme := IsOpenImmersion.lift e_r.source.ι ψ_P hψP_range
    have hψsrc_eq : ψ_src ≫ e_r.source.ι = ψ_P :=
      IsOpenImmersion.lift_fac e_r.source.ι ψ_P hψP_range
    let ψ_T : T ⟶ E (Fin.last (r + 1)) := ψ_src ≫ e_r.iso.hom ≫ e_r.target.ι
    let π_T : T ⟶ W₂.toScheme := πU_T ≫ T₀.topIso.hom ≫ π₀_T
    have := hT.toIsIntegral; have := hY_in.toIsIntegral
    have hfin_πT : IsFinite π_T := inferInstance
    have hdom_πT : IsDominant π_T := inferInstance
    have hψ_TK : @Scheme.Hom.IsOver _ _ ψ_T (Spec (.of K)) instT (instE (Fin.last (r + 1))) :=
      ⟨by
        have h_step : (let _ := instE (Fin.last (r + 1));
              E (Fin.last (r + 1)) ↘ Spec (.of K)) =
            step (Fin.last r) ≫ (let _ := instE (Fin.last r).castSucc;
              E (Fin.last r).castSucc ↘ Spec (.of K)) :=
          (htop_K.comp_over).symm
        calc ψ_T ≫ (let _ := instE (Fin.last (r + 1)); E (Fin.last (r + 1)) ↘ Spec (.of K))
            = ψ_src ≫ (e_r.iso.hom ≫ e_r.target.ι ≫ step (Fin.last r)) ≫
                (let _ := instE (Fin.last r).castSucc;
                  E (Fin.last r).castSucc ↘ Spec (.of K)) := by
              rw [h_step]; simp only [ψ_T, Category.assoc]
          _ = (ψ_src ≫ e_r.source.ι) ≫ πU_r ≫ U_r.ι ≫
                (let _ := instE (Fin.last r).castSucc;
                  E (Fin.last r).castSucc ↘ Spec (.of K)) := by
              rw [he_r]; simp only [Category.assoc]
          _ = πU_T ≫ (T₀.topIso.hom ≫ ψ_U) ≫ (U_r.toScheme ↘ Spec (.of K)) := by
              rw [hψsrc_eq, ← Category.assoc ψ_P, hcomm_P]
              simp only [Scheme.Opens.ι_comp_over, Category.assoc]
          _ = πU_T ≫ ((⊤ : T₀.Opens).toScheme ↘ Spec (.of K)) := by rw [htop_ψU_K.comp_over]
          _ = (instT).hom := hed_πUT.2.2.2.1.comp_over⟩
    have hπUT_top_K : @Scheme.Hom.IsOver _ _ (πU_T ≫ T₀.topIso.hom) (Spec (.of K)) instT instT₀ :=
      hed_top.2.2.2.1
    have hπ_TK : @Scheme.Hom.IsOver _ _ π_T (Spec (.of K)) instT _ :=
      ⟨by change (πU_T ≫ T₀.topIso.hom ≫ π₀_T) ≫ _ = _
          rw [Category.assoc, Category.assoc, hπ₀TK.comp_over, ← Category.assoc,
            hπUT_top_K.comp_over]⟩
    have hrd_πUT_top : @HasResolventDegreeLe K _ T T₀ instT instT₀ (πU_T ≫ T₀.topIso.hom) d :=
      hed_top.hasResolventDegreeLe
    have hrd_πT : @HasResolventDegreeLe K _ T W₂.toScheme instT _ π_T d := by
      have : IsIntegral W₂.toScheme := isIntegral_of_isOpenImmersion W₂.ι
      exact @HasResolventDegreeLe.comp K _ T T₀ W₂.toScheme instT instT₀ _
        (πU_T ≫ T₀.topIso.hom) π₀_T d hrd_πUT_top hrd₀
    have hcompat_eq : ψ_T ≫ chainComp step ≫ e0.hom = π_T ≫ ψ₀ ≫ U_good.ι := by
      calc ψ_T ≫ chainComp step ≫ e0.hom
          = ψ_src ≫ (e_r.iso.hom ≫ e_r.target.ι ≫ step (Fin.last r)) ≫ c₀ := by
            rw [chainComp_succ]; simp only [ψ_T, c₀, Category.assoc]; rfl
        _ = ψ_src ≫ (e_r.source.ι ≫ πU_r ≫ U_r.ι) ≫ c₀ := by rw [he_r]
        _ = (ψ_P ≫ πU_r) ≫ U_r.ι ≫ c₀ := by
            simp only [Category.assoc, reassoc_of% hψsrc_eq]
        _ = πU_T ≫ T₀.topIso.hom ≫ (ψ₀_T ≫ c₀) := by
            rw [← Category.assoc, hcomm_P]; simp only [Category.assoc, hψU_eq]
        _ = π_T ≫ ψ₀ ≫ U_good.ι := by
            rw [hcompat₀]; simp only [π_T, Category.assoc]
    exact ⟨T, instT, hT, ψ_T, π_T, hfin_πT, hdom_πT, hψ_TK, hπ_TK, hrd_πT, hcompat_eq⟩

/-- **Dominant resolvent degree composition**: if `π₁ : X ⟶ Y` and `π₂ : Y ⟶ Z` are dominant
`K`-morphisms of `K`-varieties with `HasDominantResolventDegreeLe K π₁ d` and
`HasDominantResolventDegreeLe K π₂ d`, then `HasDominantResolventDegreeLe K (π₁ ≫ π₂) d`. -/
theorem HasDominantResolventDegreeLe.comp {K : Type u} [Field K] {X Y Z : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))] [Scheme.Over Z (Spec (.of K))]
    {pi1 : X ⟶ Y} {pi2 : Y ⟶ Z} {d : ℕ}
    (h1 : HasDominantResolventDegreeLe K pi1 d) (h2 : HasDominantResolventDegreeLe K pi2 d) :
    HasDominantResolventDegreeLe K (pi1 ≫ pi2) d := by
  rw [hasDominantResolventDegreeLe_iff] at h1 h2 ⊢
  rcases h1 with ⟨hX, hY, hpi1K, hdom1, hm1⟩
  rcases h2 with ⟨_, hZ, hpi2K, hdom2, hm2⟩
  have := hX.toIsIntegral; have := hY.toIsIntegral; have := hZ.toIsIntegral
  refine ⟨hX, hZ, inferInstance, inferInstance, fun O hO ↦ ?_⟩
  obtain ⟨M₁, instM₁, hM₁, ι₁, _, hι₁K, hmeet₁, hrd₁⟩ := hm1 O hO
  rw [hasResolventDegreeLe_iff] at hrd₁
  rcases hrd₁ with ⟨_, _, _, _, U, hU, r, E, instE, hE, e0, he0, step, hstep,
    toM₁, htoM₁K, hdom_toM₁, hcompat₁⟩
  have := hM₁.toIsIntegral
  obtain ⟨m₁, hm₁_rng, hm₁O⟩ := hmeet₁
  obtain ⟨m₁₀, rfl⟩ := hm₁_rng
  have hO₁_ne : Nonempty (ι₁ ⁻¹ᵁ O) := ⟨⟨m₁₀, hm₁O⟩⟩
  obtain ⟨⟨u₀, hu₀⟩⟩ := hU; have : Nonempty U := ⟨⟨u₀, hu₀⟩⟩
  have : IsIntegral U.toScheme := isIntegral_of_isOpenImmersion U.ι
  have : IsIntegral (E 0) := (hE 0).toIsIntegral
  have : IsIntegral (E (Fin.last r)) := (hE (Fin.last r)).toIsIntegral
  have : IsBirational e0.hom := IsBirational.of_isIso e0.hom
  let c : E (Fin.last r) ⟶ U.toScheme := chainComp step ≫ e0.hom
  have hc_gf : IsGenericallyFinite c :=
    (isGenericallyFinite_chainComp instE hE step hstep).comp
      (isGenericallyFinite_of_isBirational e0.hom)
  have hc_K : @Scheme.Hom.IsOver _ _ c (Spec (.of K)) (instE (Fin.last r)) _ :=
    ⟨by change (chainComp step ≫ e0.hom) ≫ _ = _
        rw [Category.assoc, he0.comp_over,
          (isOver_chainComp instE step fun i ↦ (hstep i).2.2.2.1).comp_over]⟩
  have hO_Er_ne : Nonempty (toM₁ ⁻¹ᵁ (ι₁ ⁻¹ᵁ O)) :=
    toM₁.nonempty_preimage_of_isDominant (ι₁ ⁻¹ᵁ O)
  obtain ⟨O_U, hOU_ne, hOU_le⟩ :=
    @exists_nonempty_open_preimage_le_of_isGenericallyFinite K _ (E (Fin.last r)) U.toScheme
      (instE (Fin.last r)) _ (hE (Fin.last r)) inferInstance c hc_gf hc_K
      (toM₁ ⁻¹ᵁ (ι₁ ⁻¹ᵁ O)) hO_Er_ne
  obtain ⟨U_good, hUg_ne, hUg_le, _, shrink_fun⟩ :=
    hasResolventDegreeLe_shrink_finite_tower (K := K) (d := d) U ‹Nonempty U› E instE hE
      e0 he0 step hstep O_U hOU_ne
  have ⟨ug₀, hug₀⟩ := hUg_ne
  let U_Y : Y.Opens := U.ι ''ᵁ U_good
  have hUY_ne : Nonempty U_Y := ⟨⟨U.ι ug₀, ug₀, hug₀, rfl⟩⟩
  obtain ⟨M₂, instM₂, hM₂, ι₂, hci₂, hι₂K, hmeet₂, hrd₂⟩ := hm2 U_Y hUY_ne
  have := hM₂.toIsIntegral
  obtain ⟨y₂, hy₂_rng, hy₂_UY⟩ := hmeet₂
  obtain ⟨m₂, rfl⟩ := hy₂_rng
  obtain ⟨_, ⟨W₂', hW₂_aff, rfl⟩, hm₂W₂, hW₂_le⟩ :=
    M₂.isBasis_affineOpens.exists_subset_of_mem_open hy₂_UY (ι₂ ⁻¹ᵁ U_Y).isOpen
  let W₂ : M₂.Opens := W₂'; have hW₂_ne : Nonempty W₂ := ⟨⟨m₂, hm₂W₂⟩⟩
  have : IsAffine W₂.toScheme := hW₂_aff
  have hle_UY : Set.range (W₂.ι ≫ ι₂) ⊆ Set.range (U_good.ι ≫ U.ι) := by
    rintro y ⟨w, rfl⟩; obtain ⟨ug, hug, hug_eq⟩ := hW₂_le w.2
    exact ⟨⟨ug, hug⟩, hug_eq⟩
  let ψ₀ : W₂.toScheme ⟶ U_good.toScheme :=
    IsOpenImmersion.lift (U_good.ι ≫ U.ι) (W₂.ι ≫ ι₂) hle_UY
  have hψ₀_eq : ψ₀ ≫ U_good.ι ≫ U.ι = W₂.ι ≫ ι₂ :=
    IsOpenImmersion.lift_fac (U_good.ι ≫ U.ι) (W₂.ι ≫ ι₂) hle_UY
  have hψ₀K : ψ₀.IsOver (Spec (.of K)) :=
    ⟨by
      calc ψ₀ ≫ (U_good.toScheme ↘ Spec (.of K))
          = (ψ₀ ≫ U_good.ι ≫ U.ι) ≫ (Y ↘ Spec (.of K)) := by
            simp only [Scheme.Opens.ι_comp_over, Category.assoc]
        _ = W₂.ι ≫ (ι₂ ≫ (Y ↘ Spec (.of K))) := by rw [hψ₀_eq, Category.assoc]
        _ = W₂.toScheme ↘ Spec (.of K) := by rw [hι₂K.comp_over, Scheme.Opens.ι_comp_over]⟩
  obtain ⟨T, instT, hT, ψ_T, π_T, hfin_πT, hdom_πT, hψTK, _, hrd_πT, hcompat_T⟩ :=
    shrink_fun M₂ W₂ hW₂_ne ψ₀
  have := hT.toIsIntegral
  let κ : T ⟶ X := ψ_T ≫ toM₁ ≫ ι₁
  have : IsNoetherian X := Scheme.IsVarietyOver.isNoetherian K
  have : QuasiCompact κ := by
    have : IsNoetherian T := Scheme.IsVarietyOver.isNoetherian K
    infer_instance
  let M : Scheme.{u} := κ.image
  let ι : M ⟶ X := κ.imageι
  have hci_ι : IsClosedImmersion ι := inferInstance
  have hdom_toImg : IsDominant κ.toImage := inferInstance
  have : IrreducibleSpace M :=
    { toPreirreducibleSpace := ⟨by
        have hpre : IsPreirreducible (Set.univ : Set T) :=
          PreirreducibleSpace.isPreirreducible_univ
        have himg := (hpre.image (κ.toImage : T → M) κ.toImage.continuous.continuousOn).closure
        rwa [Set.image_univ, κ.toImage.denseRange.closure_range] at himg⟩
      toNonempty := ⟨κ.toImage (genericPoint T)⟩ }
  have hM_int : IsIntegral M := @isIntegral_of_irreducibleSpace_of_isReduced M _ _
  let instM : M.Over (Spec (.of K)) := ⟨ι ≫ (X ↘ Spec (.of K))⟩
  have hM_var : @Scheme.IsVarietyOver M K _ instM :=
    { toIsSeparated := MorphismProperty.comp_mem @IsSeparated ι _ inferInstance hX.toIsSeparated
      toLocallyOfFiniteType :=
        MorphismProperty.comp_mem @LocallyOfFiniteType ι _ inferInstance hX.toLocallyOfFiniteType
      toQuasiCompact :=
        MorphismProperty.comp_mem @QuasiCompact ι _ inferInstance hX.toQuasiCompact
      toIsIntegral := hM_int }
  have hιK : @Scheme.Hom.IsOver _ _ ι (Spec (.of K)) instM _ := ⟨rfl⟩
  have hmeet : (Set.range ι ∩ (O : Set X)).Nonempty := by
    refine ⟨κ (genericPoint T), ⟨κ.toImage (genericPoint T), by
      rw [← Scheme.Hom.comp_apply, κ.toImage_imageι]⟩, ?_⟩
    change ψ_T (genericPoint T) ∈ toM₁ ⁻¹ᵁ (ι₁ ⁻¹ᵁ O)
    apply hOU_le
    change (ψ_T ≫ chainComp step ≫ e0.hom) (genericPoint T) ∈ O_U
    rw [hcompat_T]
    exact hUg_le (ψ₀ (π_T (genericPoint T))).2
  have hκ_pi1 : κ ≫ pi1 = (π_T ≫ W₂.ι) ≫ ι₂ := by
    calc κ ≫ pi1 = ψ_T ≫ (toM₁ ≫ ι₁ ≫ pi1) := by simp only [κ, Category.assoc]
      _ = (ψ_T ≫ chainComp step ≫ e0.hom) ≫ U.ι := by rw [hcompat₁]; simp only [Category.assoc]
      _ = (π_T ≫ ψ₀ ≫ U_good.ι) ≫ U.ι := by rw [hcompat_T]
      _ = (π_T ≫ W₂.ι) ≫ ι₂ := by simp only [Category.assoc, hψ₀_eq]
  have hcomp_img : κ.toImage ≫ (ι ≫ pi1) = (π_T ≫ W₂.ι) ≫ ι₂ := by
    rw [← Category.assoc, κ.toImage_imageι, hκ_pi1]
  let P_fac := Limits.pullback (ι ≫ pi1) ι₂
  have : IsClosedImmersion (Limits.pullback.fst (ι ≫ pi1) ι₂) := inferInstance
  let l_fac : T ⟶ P_fac := Limits.pullback.lift κ.toImage (π_T ≫ W₂.ι) hcomp_img
  have hdom_fst : IsDominant (Limits.pullback.fst (ι ≫ pi1) ι₂) := by
    have hcomp_dom : IsDominant (l_fac ≫ Limits.pullback.fst (ι ≫ pi1) ι₂) := by
      rw [Limits.pullback.lift_fst]; exact hdom_toImg
    exact ⟨Dense.mono (Set.range_comp_subset_range l_fac (Limits.pullback.fst (ι ≫ pi1) ι₂))
      hcomp_dom.denseRange⟩
  have : IsReduced M := @isReduced_of_isIntegral M hM_int
  have : IsSchemeTheoreticallyDominant (Limits.pullback.fst (ι ≫ pi1) ι₂) := .of_isDominant _
  have : IsIso (Limits.pullback.fst (ι ≫ pi1) ι₂) :=
    IsClosedImmersion.isIso_iff_ker_eq_bot.mpr (Limits.pullback.fst (ι ≫ pi1) ι₂).ker_eq_bot
  let g_M : M ⟶ M₂ :=
    inv (Limits.pullback.fst (ι ≫ pi1) ι₂) ≫ Limits.pullback.snd (ι ≫ pi1) ι₂
  have hgM_eq : g_M ≫ ι₂ = ι ≫ pi1 := by
    dsimp [g_M]; rw [Category.assoc, ← Limits.pullback.condition, IsIso.inv_hom_id_assoc]
  have hκ_gM : κ.toImage ≫ g_M = π_T ≫ W₂.ι := by
    rw [← cancel_mono ι₂, Category.assoc, hgM_eq, hcomp_img]
  have hdom_W₂ι : IsDominant W₂.ι := Opens.isDominant_ι (W₂.isOpen.dense ⟨m₂, hm₂W₂⟩)
  have hdom_gM : IsDominant g_M := by
    have hcomp_dom : IsDominant (κ.toImage ≫ g_M) := by rw [hκ_gM]; infer_instance
    exact ⟨Dense.mono (Set.range_comp_subset_range κ.toImage g_M) hcomp_dom.denseRange⟩
  have hgM_K : @Scheme.Hom.IsOver _ _ g_M (Spec (.of K)) instM instM₂ :=
    ⟨by rw [← hι₂K.comp_over, ← Category.assoc, hgM_eq, Category.assoc, hpi1K.comp_over]; rfl⟩
  have hgf_πW₂ : IsGenericallyFinite (π_T ≫ W₂.ι) := by
    have : IsIntegral W₂.toScheme := isIntegral_of_isOpenImmersion W₂.ι
    exact (IsGenericallyFinite.of_isFinite_of_isDominant π_T).comp
      (isGenericallyFinite_of_isBirational W₂.ι)
  have hgf_gM : IsGenericallyFinite g_M := by
    refine ⟨hM_int, hM₂.toIsIntegral, hdom_gM, ?_⟩
    let _ : Algebra M₂.functionField M.functionField := g_M.functionFieldMap.hom.toAlgebra
    let _ : Algebra M.functionField T.functionField := κ.toImage.functionFieldMap.hom.toAlgebra
    let _ : Algebra M₂.functionField T.functionField :=
      (π_T ≫ W₂.ι).functionFieldMap.hom.toAlgebra
    have : IsScalarTower M₂.functionField M.functionField T.functionField :=
      .of_algebraMap_eq fun x ↦ by
        change (π_T ≫ W₂.ι).functionFieldMap x =
          κ.toImage.functionFieldMap (g_M.functionFieldMap x)
        have hcongr {A B : Scheme.{u}} [IrreducibleSpace A] [IrreducibleSpace B]
            {u₁ u₂ : A ⟶ B} [IsDominant u₁] [IsDominant u₂] (h : u₁ = u₂) :
            u₁.functionFieldMap = u₂.functionFieldMap := by subst h; rfl
        rw [hcongr hκ_gM.symm, Scheme.Hom.functionFieldMap_comp, CommRingCat.comp_apply]
    have := hgf_πW₂.finiteDimensional_functionField
    exact Module.Finite.of_injective (IsScalarTower.toAlgHom M₂.functionField M.functionField
      T.functionField).toLinearMap (FaithfulSMul.algebraMap_injective _ _)
  have hrd_gM : @HasResolventDegreeLe K _ M M₂ instM instM₂ g_M d := by
    have : IsIntegral W₂.toScheme := isIntegral_of_isOpenImmersion W₂.ι
    have hrd_W₂ι : @HasResolventDegreeLe K _ W₂.toScheme M₂ _ _ W₂.ι d :=
      ((HasEssentialDimLe.of_isBirational W₂.ι).hasResolventDegreeLe).mono (Nat.zero_le d)
    have hrd_comp : @HasResolventDegreeLe K _ T M₂ instT _ (κ.toImage ≫ g_M) d := by
      rw [hκ_gM]
      exact @HasResolventDegreeLe.comp K _ T W₂.toScheme M₂ instT _ _ π_T W₂.ι d hrd_πT hrd_W₂ι
    have hκK : @Scheme.Hom.IsOver _ _ κ (Spec (.of K)) instT _ :=
      ⟨by change (ψ_T ≫ toM₁ ≫ ι₁) ≫ _ = _
          rw [Category.assoc, Category.assoc, hι₁K.comp_over, htoM₁K.comp_over,
            hψTK.comp_over]⟩
    have htoImgK : @Scheme.Hom.IsOver _ _ κ.toImage (Spec (.of K)) instT instM :=
      ⟨by change κ.toImage ≫ ι ≫ (X ↘ Spec (.of K)) = _
          rw [← Category.assoc, κ.toImage_imageι, hκK.comp_over]⟩
    exact @hasResolventDegreeLe_of_comp_left K _ d T M M₂ instT instM instM₂
      hT hM_var hM₂ κ.toImage g_M hgf_gM htoImgK hgM_K hdom_toImg hrd_comp
  have hcomp_total : ι ≫ (pi1 ≫ pi2) = g_M ≫ (ι₂ ≫ pi2) := by
    rw [← Category.assoc, ← hgM_eq, Category.assoc]
  have hrd_total : @HasResolventDegreeLe K _ M Z instM _ (ι ≫ (pi1 ≫ pi2)) d := by
    rw [hcomp_total]
    exact @HasResolventDegreeLe.comp K _ M M₂ Z instM instM₂ _ g_M (ι₂ ≫ pi2) d hrd_gM hrd₂
  exact ⟨M, instM, hM_var, ι, hci_ι, hιK, hmeet, hrd_total⟩

end CompositionAndTowers

/-! ### 2. Concrete Non-Degenerate Witnesses -/

section Witnesses

/-- The identity morphism on the affine line `Spec K[X]` has resolvent degree `0`. -/
theorem resolventDegree_id_polynomial (K : Type u) [Field K] :
    resolventDegree K (𝟙 (Spec (.of K[X]))) = 0 := by
  have : (Spec (.of K[X])).IsVarietyOver K := inferInstance
  have hed : HasEssentialDimLe K (𝟙 (Spec (.of K[X]))) 0 :=
    HasEssentialDimLe.of_isBirational (𝟙 _)
  rw [resolventDegree_def]
  exact Nat.le_zero.mp (Nat.sInf_le hed.hasResolventDegreeLe)

/-- The projection `Spec K[X][Y] ⟶ Spec K[X]` has dominant resolvent degree `0` over any field
`K`, witnessed by Zariski-dense closed sections `Y = g(X)`. -/
theorem dominantResolventDegree_fst_polynomial (K : Type u) [Field K] :
    dominantResolventDegree K
      (Spec.map (CommRingCat.ofHom (Polynomial.C : K[X] →+* Polynomial K[X]))) = 0 := by
  classical
  let pi : Spec (.of (Polynomial K[X])) ⟶ Spec (.of K[X]) :=
    Spec.map (CommRingCat.ofHom Polynomial.C)
  have : Algebra.FiniteType K (Polynomial K[X]) := inferInstance
  have hV_X : (Spec (.of K[X])).IsVarietyOver K := inferInstance
  have hV_XY : (Spec (.of (Polynomial K[X]))).IsVarietyOver K := inferInstance
  have hpiK : pi.IsOver (Spec (.of K)) :=
    ⟨by rw [specOverSpec_over, specOverSpec_over, ← Spec.map_comp]; rfl⟩
  have hdom_pi : IsDominant pi := by
    dsimp [pi]; rw [isDominant_iff]
    change DenseRange (PrimeSpectrum.comap (Polynomial.C : K[X] →+* Polynomial K[X]))
    rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical,
      (RingHom.injective_iff_ker_eq_bot _).mp Polynomial.C_injective]
    exact bot_le
  rw [dominantResolventDegree_def]
  refine Nat.le_zero.mp (Nat.sInf_le ?_)
  change HasDominantResolventDegreeLe K pi 0
  rw [hasDominantResolventDegreeLe_iff]
  refine ⟨hV_XY, hV_X, hpiK, hdom_pi, fun O hO ↦ ?_⟩
  obtain ⟨x, hxO⟩ := hO
  obtain ⟨_, ⟨B, ⟨f, rfl⟩, rfl⟩, hxf, hf_le⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hxO O.isOpen
  have hf0 : f ≠ 0 := fun h0 ↦ by rw [h0] at hxf; exact hxf (Ideal.zero_mem x.asIdeal)
  have hinf : Infinite K[X] := Infinite.of_injective
    (fun n : ℕ ↦ (Polynomial.X : K[X]) ^ n)
    fun a b h ↦ by simpa using congrArg Polynomial.natDegree h
  obtain ⟨g, hg⟩ := Infinite.exists_notMem_finset f.roots.toFinset
  have hfg0 : f.eval g ≠ 0 :=
    fun h0 ↦ hg (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hf0).mpr h0))
  let ev : (CommRingCat.of (Polynomial K[X])) ⟶ CommRingCat.of K[X] :=
    CommRingCat.ofHom (Polynomial.evalRingHom g)
  let ι : Spec (.of K[X]) ⟶ Spec (.of (Polynomial K[X])) := Spec.map ev
  have hci : IsClosedImmersion ι :=
    IsClosedImmersion.spec_of_surjective ev fun p ↦ ⟨Polynomial.C p, Polynomial.eval_C⟩
  have hιK : ι.IsOver (Spec (.of K)) :=
    ⟨by rw [specOverSpec_over, specOverSpec_over, ← Spec.map_comp]; congr 1
        exact CommRingCat.hom_ext (RingHom.ext fun c ↦ by
          change Polynomial.eval g (Polynomial.C (algebraMap K K[X] c)) = _
          rw [Polynomial.eval_C]; rfl)⟩
  have hcomp_id : ι ≫ pi = 𝟙 (Spec (.of K[X])) := by
    dsimp [ι, pi]; rw [← Spec.map_comp]
    have hring : (CommRingCat.ofHom Polynomial.C ≫ ev) = 𝟙 (CommRingCat.of K[X]) :=
      CommRingCat.hom_ext (RingHom.ext fun p ↦ Polynomial.eval_C)
    rw [hring, Spec.map_id]
  let x₀ : Spec (.of K[X]) := (⊥ : PrimeSpectrum K[X])
  have hmeet : (Set.range ι ∩ (O : Set (Spec (.of (Polynomial K[X]))))).Nonempty := by
    refine ⟨ι x₀, ⟨x₀, rfl⟩, hf_le ?_⟩
    change f ∉ Ideal.comap (Polynomial.evalRingHom g) ⊥
    simpa [Ideal.mem_comap] using hfg0
  have hrd : HasResolventDegreeLe K (ι ≫ pi) 0 := by
    rw [hcomp_id]; exact (HasEssentialDimLe.of_isBirational (𝟙 _)).hasResolventDegreeLe
  exact ⟨Spec (.of K[X]), inferInstance, hV_X, ι, hci, hιK, hmeet, hrd⟩

/-- Coordinate ring of the affine double cover `Y² = X` over the affine line `Spec K[X]`. -/
noncomputable abbrev quadCoverRing (K : Type u) [Field K] :=
  Polynomial K[X] ⧸
    Ideal.span {(Polynomial.X : Polynomial K[X]) ^ 2 - Polynomial.C (Polynomial.X : K[X])}

private noncomputable def quadCoverEquiv (K : Type u) [Field K] :
    quadCoverRing K ≃ₐ[K] K[X] := by
  let I : Ideal (Polynomial K[X]) :=
    Ideal.span {(Polynomial.X : Polynomial K[X]) ^ 2 - Polynomial.C (Polynomial.X : K[X])}
  let sq : K[X] →ₐ[K] K[X] := Polynomial.aeval ((Polynomial.X : K[X]) ^ 2)
  let Φ : Polynomial K[X] →ₐ[K] K[X] :=
    Polynomial.eval₂AlgHom sq (Polynomial.X : K[X]) fun _ ↦ Commute.all _ _
  have hI_ker : ∀ a ∈ I, Φ a = 0 := by
    intro a ha
    have hker : I ≤ RingHom.ker Φ.toRingHom :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr <| show Φ _ = 0 from by
        rw [map_sub, map_pow, show Φ Polynomial.X = Polynomial.X from Polynomial.eval₂_X _ _,
          show Φ (Polynomial.C Polynomial.X) = sq Polynomial.X from Polynomial.eval₂_C _ _]
        simp [sq])
    exact hker ha
  let Φ' : quadCoverRing K →ₐ[K] K[X] := Ideal.Quotient.liftₐ I Φ hI_ker
  have hΦ'_mk : ∀ p : Polynomial K[X], Φ' (Ideal.Quotient.mk I p) = Φ p := fun _ ↦ rfl
  let Ψ : K[X] →ₐ[K] quadCoverRing K := Polynomial.aeval (Ideal.Quotient.mk I Polynomial.X)
  have hΨ_X : Ψ Polynomial.X = Ideal.Quotient.mk I Polynomial.X := by
    dsimp only [Ψ]; exact Polynomial.aeval_X _
  refine AlgEquiv.ofAlgHom Φ' Ψ ?_ ?_
  · apply Polynomial.algHom_ext
    change Φ' (Ψ Polynomial.X) = Polynomial.X
    rw [hΨ_X, hΦ'_mk]
    exact Polynomial.eval₂_X _ _
  · apply Ideal.Quotient.algHom_ext
    apply Polynomial.algHom_ext'
    · ext
      change Ψ (Φ (Polynomial.C Polynomial.X)) = Ideal.Quotient.mk I (Polynomial.C Polynomial.X)
      rw [show Φ (Polynomial.C Polynomial.X) = sq Polynomial.X from Polynomial.eval₂_C _ _]
      simp only [sq, Polynomial.aeval_X, map_pow, hΨ_X]
      rw [← map_pow, Ideal.Quotient.eq]
      exact Ideal.subset_span rfl
    · change Ψ (Φ Polynomial.X) = Ideal.Quotient.mk I Polynomial.X
      rw [show Φ Polynomial.X = Polynomial.X from Polynomial.eval₂_X _ _, hΨ_X]

private lemma quadCoverEquiv_algebraMap (K : Type u) [Field K] (p : K[X]) :
    quadCoverEquiv K ((algebraMap K[X] (quadCoverRing K) : K[X] →+* quadCoverRing K) p) =
      p.comp ((Polynomial.X : K[X]) ^ 2) := by
  let I : Ideal (Polynomial K[X]) :=
    Ideal.span {(Polynomial.X : Polynomial K[X]) ^ 2 - Polynomial.C (Polynomial.X : K[X])}
  have heq : (quadCoverEquiv K) (Ideal.Quotient.mk I (Polynomial.C p)) =
      Polynomial.eval₂ (Polynomial.aeval ((Polynomial.X : K[X]) ^ 2)).toRingHom
        (Polynomial.X : K[X]) (Polynomial.C p) := rfl
  change (quadCoverEquiv K) (Ideal.Quotient.mk I (Polynomial.C p)) = _
  rw [heq, Polynomial.eval₂_C]
  change Polynomial.eval₂ Polynomial.C ((Polynomial.X : K[X]) ^ 2) p =
    p.comp ((Polynomial.X : K[X]) ^ 2)
  rfl

/-- Over any algebraically closed field `K`, the finite degree-`2` cover
`Spec (K[X][Y] ⧸ (Y² - X)) ⟶ Spec K[X]` is non-birational and has resolvent degree `1`. -/
theorem resolventDegree_quadCover (K : Type u) [Field K] [IsAlgClosed K] :
    let pi2 : Spec (.of (quadCoverRing K)) ⟶ Spec (.of K[X]) :=
      Spec.map (CommRingCat.ofHom (algebraMap K[X] (quadCoverRing K)))
    let _ : (Spec (.of (quadCoverRing K))).Over (Spec (.of K)) := inferInstance
    resolventDegree K pi2 = 1 := by
  intro pi2 _
  classical
  let e := quadCoverEquiv K
  have : IsDomain (quadCoverRing K) := e.injective.isDomain e
  have : Algebra.FiniteType K (quadCoverRing K) :=
    Algebra.FiniteType.of_surjective (e.symm : K[X] →ₐ[K] quadCoverRing K) e.symm.surjective
  have hV_X : (Spec (.of K[X])).IsVarietyOver K := inferInstance
  have hV_Q : (Spec (.of (quadCoverRing K))).IsVarietyOver K := inferInstance
  have hpiK : pi2.IsOver (Spec (.of K)) :=
    ⟨by rw [specOverSpec_over, specOverSpec_over, ← Spec.map_comp]; rfl⟩
  let I : Ideal (Polynomial K[X]) :=
    Ideal.span {(Polynomial.X : Polynomial K[X]) ^ 2 - Polynomial.C (Polynomial.X : K[X])}
  let y : quadCoverRing K := Ideal.Quotient.mk I Polynomial.X
  have hy_sq : y ^ 2 = (algebraMap K[X] (quadCoverRing K) : K[X] →+* quadCoverRing K)
      Polynomial.X := by
    change Ideal.Quotient.mk I (Polynomial.X ^ 2) = Ideal.Quotient.mk I (Polynomial.C Polynomial.X)
    rw [Ideal.Quotient.eq]; exact Ideal.subset_span rfl
  have hfin_alg : Module.Finite K[X] (quadCoverRing K) := by
    have hyn : ∀ (m : ℕ) (a : K[X]),
        Ideal.Quotient.mk I (Polynomial.C a * Polynomial.X ^ m) ∈
          Submodule.span K[X] ({1, y} : Set (quadCoverRing K)) := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ihm =>
          intro a
          rcases m with _ | _ | m
          · have h0 : Ideal.Quotient.mk I (Polynomial.C a * Polynomial.X ^ 0) =
                a • (1 : quadCoverRing K) := by
              rw [pow_zero, ← Polynomial.smul_eq_C_mul]; rfl
            rw [h0]; exact Submodule.smul_mem _ a (Submodule.subset_span (by simp))
          · have h1 : Ideal.Quotient.mk I (Polynomial.C a * Polynomial.X ^ 1) = a • y := by
              rw [pow_one, ← Polynomial.smul_eq_C_mul]; rfl
            rw [h1]; exact Submodule.smul_mem _ a (Submodule.subset_span (by simp))
          · have h2 : Ideal.Quotient.mk I (Polynomial.C a * Polynomial.X ^ (m + 2)) =
                (Polynomial.X : K[X]) •
                  Ideal.Quotient.mk I (Polynomial.C a * Polynomial.X ^ m) := by
              have hpow : Polynomial.C a * Polynomial.X ^ (m + 2) =
                  Polynomial.X ^ 2 * (Polynomial.C a * Polynomial.X ^ m) := by ring
              rw [hpow, map_mul, show Ideal.Quotient.mk I (Polynomial.X ^ 2) = y ^ 2 from rfl,
                hy_sq]
              change Ideal.Quotient.mk I
                  (Polynomial.C (Polynomial.X : K[X]) * (Polynomial.C a * Polynomial.X ^ m)) = _
              rw [← Polynomial.smul_eq_C_mul]; rfl
            rw [h2]; exact Submodule.smul_mem _ (Polynomial.X : K[X]) (ihm m (by omega) a)
    let gens : Finset (quadCoverRing K) := insert 1 ({y} : Finset (quadCoverRing K))
    have hspan_gens : Submodule.span K[X] (gens : Set (quadCoverRing K)) = ⊤ := by
      rw [Finset.coe_insert, Finset.coe_singleton, Submodule.eq_top_iff']
      intro z
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
      rw [p.as_sum_support_C_mul_X_pow, map_sum]
      exact Submodule.sum_mem _ fun n _ ↦ hyn n (p.coeff n)
    exact ⟨⟨gens, hspan_gens⟩⟩
  have hfin_pi2 : IsFinite pi2 := by
    rw [IsFinite.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.finite_algebraMap]
    exact hfin_alg
  have hsq : ∀ p : K[X],
      e ((algebraMap K[X] (quadCoverRing K) : K[X] →+* quadCoverRing K) p) =
        p.comp ((Polynomial.X : K[X]) ^ 2) := quadCoverEquiv_algebraMap K
  have hinj :
      Function.Injective (algebraMap K[X] (quadCoverRing K) : K[X] →+* quadCoverRing K) := by
    intro a b hab
    rw [← sub_eq_zero]
    have hcomp :
        e ((algebraMap K[X] (quadCoverRing K) : K[X] →+* quadCoverRing K) (a - b)) = 0 := by
      rw [map_sub, hab, sub_self, map_zero]
    rw [hsq (a - b), Polynomial.comp_eq_zero_iff] at hcomp
    rcases hcomp with h | ⟨_, hdeg⟩
    · exact h
    · exfalso; simp at hdeg
  have hdom_pi2 : IsDominant pi2 := by
    dsimp [pi2]; rw [isDominant_iff]
    change DenseRange (PrimeSpectrum.comap (algebraMap K[X] (quadCoverRing K)))
    rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical,
      (RingHom.injective_iff_ker_eq_bot _).mp hinj]
    exact bot_le
  have hgf_pi2 : IsGenericallyFinite pi2 := IsGenericallyFinite.of_isFinite_of_isDominant pi2
  have hnb : ¬ IsBirational pi2 := by
    intro hbir
    have : IsIso pi2.functionFieldMap := inferInstance
    let y₀ := (Scheme.ΓSpecIso (.of (quadCoverRing K))).inv y
    let y_ff : (Spec (.of (quadCoverRing K))).functionField :=
      (Spec (.of (quadCoverRing K))).germToFunctionField ⊤ y₀
    have hsurj_ff : Function.Surjective pi2.functionFieldMap :=
      ((ConcreteCategory.isIso_iff_bijective pi2.functionFieldMap).mp inferInstance).2
    rcases hsurj_ff y_ff with ⟨z_ff, hz_ff⟩
    have := functionField_isFractionRing_of_isAffineOpen (Spec (.of K[X])) ⊤ (isAffineOpen_top _)
    have := functionField_isFractionRing_of_isAffineOpen
      (Spec (.of (quadCoverRing K))) ⊤ (isAffineOpen_top _)
    rcases IsLocalization.exists_mk'_eq
      (nonZeroDivisors Γ(Spec (.of K[X]), ⊤)) z_ff with ⟨a₀, ⟨b₀, hb₀⟩, hab⟩
    have hmul : (Spec (.of K[X])).germToFunctionField ⊤ a₀ =
        z_ff * (Spec (.of K[X])).germToFunctionField ⊤ (b₀ : Γ(Spec (.of K[X]), ⊤)) := by
      change algebraMap _ _ a₀ = z_ff * algebraMap _ _ (b₀ : Γ(Spec (.of K[X]), ⊤))
      rw [← hab, IsFractionRing.mk'_eq_div,
        div_mul_cancel₀ _ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb₀)]
    have hgerm_top : ∀ s : Γ(Spec (.of K[X]), ⊤),
        pi2.functionFieldMap ((Spec (.of K[X])).germToFunctionField ⊤ s) =
          (Spec (.of (quadCoverRing K))).germToFunctionField ⊤ (pi2.appTop s) := fun s ↦ by
      rw [← CommRingCat.comp_apply, pi2.germToFunctionField_functionFieldMap ⊤,
        CommRingCat.comp_apply]
      have hpre : pi2 ⁻¹ᵁ ⊤ = ⊤ := Scheme.Hom.preimage_top pi2
      rw [Scheme.Hom.appTop]
      change (Spec (.of (quadCoverRing K))).germToFunctionField (pi2 ⁻¹ᵁ ⊤) (pi2.app ⊤ s) =
        (Spec (.of (quadCoverRing K))).germToFunctionField ⊤
          ((Spec (.of (quadCoverRing K))).presheaf.map (eqToHom hpre.symm).op (pi2.app ⊤ s))
      exact ((Spec (.of (quadCoverRing K))).presheaf.germ_res_apply (eqToHom hpre.symm)
        (genericPoint _) (by trivial) (pi2.app ⊤ s)).symm
    have hmap := congrArg pi2.functionFieldMap hmul
    rw [map_mul, hz_ff, hgerm_top a₀, hgerm_top b₀] at hmap
    have hq_eq : pi2.appTop a₀ = y₀ * pi2.appTop b₀ :=
      IsFractionRing.injective Γ(Spec (.of (quadCoverRing K)), ⊤)
        (Spec (.of (quadCoverRing K))).functionField (by
          change (Spec (.of (quadCoverRing K))).germToFunctionField ⊤ (pi2.appTop a₀) =
            (Spec (.of (quadCoverRing K))).germToFunctionField ⊤ (y₀ * pi2.appTop b₀)
          rw [map_mul]; exact hmap)
    have hnat : ∀ s, (Scheme.ΓSpecIso (.of (quadCoverRing K))).hom (pi2.appTop s) =
        (algebraMap K[X] (quadCoverRing K) : K[X] →+* quadCoverRing K)
          ((Scheme.ΓSpecIso (.of K[X])).hom s) := fun s ↦ by
      have hn := ConcreteCategory.congr_hom
        (Scheme.ΓSpecIso_naturality
          (CommRingCat.ofHom (algebraMap K[X] (quadCoverRing K)))) s
      simpa only [pi2, CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply] using hn
    have hring_eq :
        (algebraMap K[X] (quadCoverRing K) : K[X] →+* quadCoverRing K)
            ((Scheme.ΓSpecIso (.of K[X])).hom a₀) =
          y * (algebraMap K[X] (quadCoverRing K) : K[X] →+* quadCoverRing K)
            ((Scheme.ΓSpecIso (.of K[X])).hom b₀) := by
      have h1 := congrArg (Scheme.ΓSpecIso (.of (quadCoverRing K))).hom hq_eq
      rw [map_mul, hnat a₀, hnat b₀, ← CommRingCat.comp_apply, Iso.inv_hom_id] at h1
      simpa using h1
    let a := (Scheme.ΓSpecIso (.of K[X])).hom a₀
    let b := (Scheme.ΓSpecIso (.of K[X])).hom b₀
    have hb_ne : b ≠ 0 := fun hb0 ↦ (nonZeroDivisors.ne_zero hb₀) <| by
      have h0 : (Scheme.ΓSpecIso (.of K[X])).hom b₀ = (Scheme.ΓSpecIso (.of K[X])).hom 0 := by
        rw [map_zero]; exact hb0
      exact (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of K[X])).hom).1 h0
    have he_y : e y = Polynomial.X := by
      change Polynomial.eval₂ (Polynomial.aeval ((Polynomial.X : K[X]) ^ 2)).toRingHom
        Polynomial.X Polynomial.X = _
      exact Polynomial.eval₂_X _ _
    have hpoly_eq : a.comp ((Polynomial.X : K[X]) ^ 2) =
        Polynomial.X * b.comp ((Polynomial.X : K[X]) ^ 2) := by
      have := congrArg e hring_eq
      rwa [map_mul, hsq a, hsq b, he_y] at this
    have hbc0 : b.comp ((Polynomial.X : K[X]) ^ 2) ≠ 0 := by
      intro h0
      rw [Polynomial.comp_eq_zero_iff] at h0
      rcases h0 with h | ⟨_, hdeg⟩
      · exact hb_ne h
      · simp at hdeg
    have hdeg : (a.comp ((Polynomial.X : K[X]) ^ 2)).natDegree =
        (Polynomial.X * b.comp ((Polynomial.X : K[X]) ^ 2)).natDegree :=
      congrArg Polynomial.natDegree hpoly_eq
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_mul hbc0,
      Polynomial.natDegree_comp] at hdeg
    simp only [Polynomial.natDegree_X_pow] at hdeg
    omega
  have hdim_X : (Spec (.of K[X])).varietyDim K = 1 := by
    have hfrac := functionField_isFractionRing_of_isAffineOpen (Spec (.of K[X])) ⊤
      (isAffineOpen_top _)
    let _ : Algebra K Γ(Spec (.of K[X]), ⊤) := ((Scheme.ΓSpecIso (.of K)).inv ≫
      (Spec (.of K[X]) ↘ Spec (.of K)).appLE ⊤ ⊤ le_top).hom.toAlgebra
    have : IsDomain Γ(Spec (.of K[X]), ⊤) :=
      (affine_isIntegral_iff _).mp (isIntegral_of_isOpenImmersion (isAffineOpen_top _).fromSpec)
    have : IsScalarTower K Γ(Spec (.of K[X]), ⊤) (Spec (.of K[X])).functionField :=
      .of_algebraMap_eq' (Scheme.baseRingToFunctionField_eq_comp_appLE K (Spec (.of K[X])) ⊤)
    have : Algebra.FiniteType K Γ(Spec (.of K[X]), ⊤) :=
      Scheme.Hom.finiteType_ΓSpecIso_inv_comp_appLE (Spec (.of K[X]) ↘ Spec (.of K))
        (isAffineOpen_top _)
    have hdim_ring : ringKrullDim Γ(Spec (.of K[X]), ⊤) = (Spec (.of K[X])).varietyDim K := by
      rw [TauCeti.ringKrullDim_eq_toNat_trdeg_of_isFractionRing K Γ(Spec (.of K[X]), ⊤)
        (Spec (.of K[X])).functionField, Scheme.varietyDim_def]
    have hring_eq : ringKrullDim Γ(Spec (.of K[X]), ⊤) = 1 := by
      rw [ringKrullDim_eq_of_ringEquiv (Scheme.ΓSpecIso (.of K[X])).commRingCatIsoToRingEquiv,
        Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add]
    rw [hring_eq] at hdim_ring
    exact_mod_cast hdim_ring.symm
  have hle : resolventDegree K pi2 ≤ 1 := hdim_X ▸ resolventDegree_le_varietyDim pi2 hgf_pi2
  have hge : 1 ≤ resolventDegree K pi2 := one_le_resolventDegree_of_not_isBirational pi2 hgf_pi2 hnb
  exact le_antisymm hle hge

end Witnesses

end PaperLib.AlgebraicGeometry
