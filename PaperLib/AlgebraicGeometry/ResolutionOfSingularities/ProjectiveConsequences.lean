module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.Purity.BlowupProjectivity
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.Purity.RegularNormalCrossings
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.Purity.VanDerWaerden

import PaperLib.AlgebraicGeometry.LineBundle.VeryAmple.Basic
import PaperLib.AlgebraicGeometry.LineBundle.VeryAmple.Permanence
import PaperLib.AlgebraicGeometry.LineBundle.VeryAmple.Segre
import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.Consequences
import PaperLib.Meta.Megatheorem
import TauCeti.AlgebraicGeometry.IdealSheaf.Product
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ClosedImmersion

/-!
# Projective, Simultaneous, and Birational-Domination Consequences of Hironaka's Resolution Theorems

Derives projective, multi-ideal, compactification, and birational-domination
`@[megatheorem_corollary]` consequences of Hironaka's characteristic-zero resolution theorems
(`Hironaka`) together with the (under standard Lean axioms) Van der Waerden purity and blowup-tower
projectivity
foundations in `Purity` and `Boundary`.

## Main declarations

### structural lemmas (under standard Lean axioms)
* `AlgebraicGeometry.dense_support_compl_finset_prod`: density of the support complement of a
  finite product of ideal sheaves with nowhere-dense supports.
* `AlgebraicGeometry.Scheme.Hom.exceptionalLocus_comp_of_isReduced`: exact exceptional-locus
  composition law `(g ≫ p).exceptionalLocus = g ⁻¹' p.exceptionalLocus ∪ g.exceptionalLocus` for
  surjective `g : Y ⟶ Z` into a reduced scheme `Z` followed by separated `p : Z ⟶ X`.
* `AlgebraicGeometry.IsProjective.pullback_spec`: projectivity of fiber products over `Spec R`
  via the Segre closed immersion.

### Characteristic-zero `@[megatheorem_corollary]` consequences
* `AlgebraicGeometry.exists_simultaneous_logResolution_fin_of_charZero`: simultaneous log
  resolution of an arbitrary finite family of nowhere-dense ideal sheaves by a blowup tower.
* `AlgebraicGeometry.exists_good_log_compactification_of_charZero`,
  `AlgebraicGeometry.exists_smooth_projective_completion_of_charZero`: smooth projective
  completions and good log compactifications with SNC boundary for smooth quasi-projective
  varieties.
* `AlgebraicGeometry.exists_projective_eliminationOfIndeterminacy_of_charZero`: projective
  elimination of indeterminacy with SNC exceptional divisor.
* `AlgebraicGeometry.exists_common_logResolution_of_charZero`,
  `AlgebraicGeometry.exists_projective_common_logResolution_of_charZero`,
  `AlgebraicGeometry.exists_integral_common_logResolution_with_purity_of_charZero`: common smooth
  dominating log resolutions of two birational models, with projectivity and purity refinements.
* `AlgebraicGeometry.exists_birational_sncRoof_of_charZero`: projective smooth birational roofs
  with SNC combined exceptional locus and Van der Waerden purity.
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry

/-! ### 1. standard Lean axioms Density, Exceptional-Locus, and Product-Projectivity Helpers -/

section StandardAxiomsHelpers

/-- The finite product of quasi-coherent ideal sheaves whose supports have dense open complements
again has dense open support complement. -/
theorem dense_support_compl_finset_prod {X : Scheme.{u}} {ι : Type*} (s : Finset ι)
    (I : ι → X.IdealSheafData) (hI : ∀ j ∈ s, Dense ((I j).support.compl : Set X)) :
    Dense ((∏ j ∈ s, I j).support.compl : Set X) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Scheme.IdealSheafData.one_eq_top, Scheme.IdealSheafData.support_top]
    simp [Closeds.compl]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have heq : ((I a * ∏ j ∈ s, I j).support.compl : Set X) =
        ((I a).support.compl : Set X) ∩ ((∏ j ∈ s, I j).support.compl : Set X) := by
      ext x; simp [Closeds.compl, Scheme.IdealSheafData.support_mul]
    exact heq ▸ Dense.inter_of_isOpen_left (hI a (Finset.mem_insert_self a s))
      (ih fun j hj ↦ hI j (Finset.mem_insert_of_mem hj)) (I a).support.compl.isOpen

private lemma dense_support_compl_vanishingIdeal_exceptionalLocus {X Y : Scheme.{u}}
    (p : X ⟶ Y) [IsBirational p] :
    Dense ((Scheme.IdealSheafData.vanishingIdeal
      ⟨p.exceptionalLocus, p.isClosed_exceptionalLocus⟩).support.compl : Set X) := by
  have heq : ((Scheme.IdealSheafData.vanishingIdeal
      ⟨p.exceptionalLocus, p.isClosed_exceptionalLocus⟩).support.compl : Set X) =
      (p ⁻¹ᵁ p.maxIsoOpen : Set X) := by
    ext x; simp [Closeds.compl, Scheme.Hom.exceptionalLocus_def]
  exact heq ▸ IsBirational.dense_preimage_maxIsoOpen p

private lemma isDominant_morphismRestrict_of_surjective {Y Z : Scheme.{u}} (g : Y ⟶ Z)
    [Surjective g] (V : Z.Opens) : IsDominant (g ∣_ V) := by
  have hsurj : Function.Surjective (g ∣_ V) := fun v ↦ by
    obtain ⟨y, hy⟩ := g.surjective v.1
    have hyV : y ∈ g ⁻¹ᵁ V := by change g y ∈ V; rw [hy]; exact v.2
    refine ⟨⟨y, hyV⟩, Subtype.ext ?_⟩
    exact (congrArg (fun f : (g ⁻¹ᵁ V).toScheme ⟶ Z ↦ f ⟨y, hyV⟩)
      (morphismRestrict_ι g V)).trans hy
  exact ⟨hsurj.denseRange⟩

/-- **Exact composition law for exceptional loci through a reduced scheme**: if `g : Y ⟶ Z` is a
surjective morphism into a reduced scheme `Z` and `p : Z ⟶ X` is separated, then
`(g ≫ p).exceptionalLocus = g ⁻¹' p.exceptionalLocus ∪ g.exceptionalLocus`. -/
theorem Scheme.Hom.exceptionalLocus_comp_of_isReduced {Y Z X : Scheme.{u}}
    [IsReduced Z] (g : Y ⟶ Z) (p : Z ⟶ X) [Surjective g] [IsSeparated p] :
    (g ≫ p).exceptionalLocus = g ⁻¹' p.exceptionalLocus ∪ g.exceptionalLocus := by
  refine Set.Subset.antisymm (Scheme.Hom.exceptionalLocus_comp_subset g p) ?_
  let W : X.Opens := (g ≫ p).maxIsoOpen
  let a : ((g ≫ p) ⁻¹ᵁ W).toScheme ⟶ (p ⁻¹ᵁ W).toScheme := g ∣_ (p ⁻¹ᵁ W)
  let b : (p ⁻¹ᵁ W).toScheme ⟶ W.toScheme := p ∣_ W
  have hab : IsIso (a ≫ b) :=
    (morphismRestrict_comp g p W) ▸ (g ≫ p).isIso_morphismRestrict_maxIsoOpen
  let e := asIso (a ≫ b)
  let r : (p ⁻¹ᵁ W).toScheme ⟶ ((g ≫ p) ⁻¹ᵁ W).toScheme := b ≫ e.inv
  have har : a ≫ r = 𝟙 _ := by dsimp only [r]; rw [← Category.assoc]; exact e.hom_inv_id
  have hra_b : (r ≫ a) ≫ b = 𝟙 _ ≫ b := by
    dsimp only [r]; rw [Category.assoc, Category.id_comp]
    change b ≫ (e.inv ≫ e.hom) = b; rw [e.inv_hom_id, Category.comp_id]
  have : IsReduced (p ⁻¹ᵁ W).toScheme := isReduced_of_isOpenImmersion (p ⁻¹ᵁ W).ι
  have : IsSeparated b :=
    MorphismProperty.of_isPullback (P := @IsSeparated) (isPullback_morphismRestrict p W).flip
      inferInstance
  have : IsDominant a := isDominant_morphismRestrict_of_surjective g (p ⁻¹ᵁ W)
  have hra : r ≫ a = 𝟙 _ := ext_of_isDominant_of_isSeparated b hra_b a (by
    rw [← Category.assoc, har, Category.id_comp, Category.comp_id])
  have ha_iso : IsIso a := ⟨⟨r, har, hra⟩⟩
  have hb_iso : IsIso b := IsIso.of_isIso_comp_left a b
  have hW_p : W ≤ p.maxIsoOpen := p.le_maxIsoOpen_iff.mpr hb_iso
  have hW_g : p ⁻¹ᵁ W ≤ g.maxIsoOpen := g.le_maxIsoOpen_iff.mpr ha_iso
  rintro y (hy₁ | hy₂)
  · rw [Scheme.Hom.mem_exceptionalLocus_iff]; exact fun hyW ↦ hy₁ (hW_p hyW)
  · rw [Scheme.Hom.mem_exceptionalLocus_iff]; exact fun hyW ↦ hy₂ (hW_g hyW)

private lemma exists_closedImmersion_projectiveSpace_of_isProjective {R : Type u} [CommRing R]
    {X : Scheme.{u}} [Scheme.Over X (Spec (.of R))] [IsProjective (X ↘ Spec (.of R))] :
    ∃ (n : ℕ) (i : X ⟶ projectiveSpace R n),
      IsClosedImmersion i ∧ i.IsOver (Spec (.of R)) := by
  obtain ⟨M, _, _, hMfin, i, hi, hi_eq⟩ :=
    (isProjective_iff_exists_proj_symmetricAlgebra (X ↘ Spec (.of R))).mp ‹_›
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin' R M
  let π : (Fin (n + 1) → R) →ₗ[R] M := g.comp (LinearMap.funLeft R R (Fin.castLE (Nat.le_succ n)))
  have hπ : Function.Surjective π := fun m ↦ by
    obtain ⟨v, rfl⟩ := hg m
    exact ⟨fun j ↦ if h : j.1 < n then v ⟨j.1, h⟩ else 0, congrArg g (funext fun k ↦ by simp [k.2])⟩
  have hsurj : Function.Surjective (SymmetricAlgebra.gradedMap R π) := fun b ↦ by
    have htop : Algebra.adjoin R (Set.range (SymmetricAlgebra.ι R M ∘ π)) ≤
        (SymmetricAlgebra.map R π).range := Algebra.adjoin_le <| by
      rintro _ ⟨v, rfl⟩; exact ⟨SymmetricAlgebra.ι R _ v, SymmetricAlgebra.map_apply_ι R π v⟩
    rw [hπ.range_comp, SymmetricAlgebra.adjoin_range_ι] at htop
    obtain ⟨a, ha⟩ := htop Algebra.mem_top
    exact ⟨a, (SymmetricAlgebra.gradedMap_apply R π a).trans ha⟩
  let mProj := Proj.map (SymmetricAlgebra.gradedMap R π)
    (HomogeneousIdeal.irrelevant_le_map_of_surjective _ hsurj)
  have : IsClosedImmersion mProj := Proj.isClosedImmersion_map _ _ hsurj
  let e := projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun R (Fin (n + 1)))
  refine ⟨n, i ≫ mProj ≫ e.hom, inferInstance, ⟨?_⟩⟩
  rw [Category.assoc, Category.assoc, comp_over e.hom (Spec (.of R))]
  have hm_over : mProj ≫ (Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (n + 1) → R)) ↘
      Spec (.of R)) = TauCeti.SymmetricAlgebra.projToSpec R M := by
    change mProj ≫ TauCeti.SymmetricAlgebra.projToSpec R (Fin (n + 1) → R) = _
    rw [← Proj.toSpecCoeff_homogeneousSubmodule, ← Proj.toSpecCoeff_homogeneousSubmodule]
    exact Proj.map_toSpecCoeff (f := SymmetricAlgebra.gradedMap R π)
      (hf := HomogeneousIdeal.irrelevant_le_map_of_surjective _ hsurj)
      (hR := fun r ↦ Subtype.ext <| by
        rw [GradedRingHom.gradedZeroRingHom_apply_coe, SymmetricAlgebra.gradedMap_apply,
          SetLike.GradeZero.coe_algebraMap, SetLike.GradeZero.coe_algebraMap, AlgHom.commutes])
  rw [hm_over, hi_eq]

private lemma isClosedImmersion_pullback_map_of_isClosedImmersion {S X₁ X₂ Y₁ Y₂ : Scheme.{u}}
    (f₁ : X₁ ⟶ S) (f₂ : X₂ ⟶ S) (g₁ : Y₁ ⟶ S) (g₂ : Y₂ ⟶ S)
    (i₁ : X₁ ⟶ Y₁) (i₂ : X₂ ⟶ Y₂) [IsClosedImmersion i₁] [IsClosedImmersion i₂]
    (h₁ : i₁ ≫ g₁ = f₁) (h₂ : i₂ ≫ g₂ = f₂) :
    IsClosedImmersion (pullback.map f₁ f₂ g₁ g₂ i₁ i₂ (𝟙 S)
      (by rw [Category.comp_id, h₁]) (by rw [Category.comp_id, h₂])) := by
  let m₁ := pullback.map f₁ f₂ g₁ f₂ i₁ (𝟙 X₂) (𝟙 S) (by rw [Category.comp_id, h₁]) (by simp)
  let m₂ := pullback.map g₁ f₂ g₁ g₂ (𝟙 Y₁) i₂ (𝟙 S) (by simp) (by rw [Category.comp_id, h₂])
  have hcomp : pullback.map f₁ f₂ g₁ g₂ i₁ i₂ (𝟙 S)
      (by rw [Category.comp_id, h₁]) (by rw [Category.comp_id, h₂]) = m₁ ≫ m₂ := by
    apply pullback.hom_ext <;> simp [m₁, m₂]
  have hpb₁ : IsPullback (pullback.fst f₁ f₂) m₁ i₁ (pullback.fst g₁ f₂) :=
    (IsPullback.of_right (by simpa [m₁, h₁] using (IsPullback.of_hasPullback f₁ f₂).flip)
      (by simp [m₁]) (IsPullback.of_hasPullback g₁ f₂).flip).flip
  have hpb₂ : IsPullback (pullback.snd g₁ f₂) m₂ i₂ (pullback.snd g₁ g₂) :=
    (IsPullback.of_right (by simpa [m₂, h₂] using IsPullback.of_hasPullback g₁ f₂)
      (by simp [m₂]) (IsPullback.of_hasPullback g₁ g₂)).flip
  have : IsClosedImmersion m₁ := MorphismProperty.of_isPullback hpb₁ ‹_›
  have : IsClosedImmersion m₂ := MorphismProperty.of_isPullback hpb₂ ‹_›
  rw [hcomp]; infer_instance

/-- **Projectivity of fiber products over `Spec R`**: if `X` and `Z` are projective over `Spec R`,
then their fiber product `X ×_{Spec R} Z` is projective over `Spec R` (via the Segre closed
immersion). -/
theorem IsProjective.pullback_spec {R : Type u} [CommRing R] {X Z : Scheme.{u}}
    [Scheme.Over X (Spec (.of R))] [Scheme.Over Z (Spec (.of R))]
    [IsProjective (X ↘ Spec (.of R))] [IsProjective (Z ↘ Spec (.of R))] :
    IsProjective (pullback.fst (X ↘ Spec (.of R)) (Z ↘ Spec (.of R)) ≫ (X ↘ Spec (.of R))) := by
  obtain ⟨n, iX, _, _⟩ := exists_closedImmersion_projectiveSpace_of_isProjective (R := R) (X := X)
  obtain ⟨m, iZ, _, _⟩ := exists_closedImmersion_projectiveSpace_of_isProjective (R := R) (X := Z)
  let pX := X ↘ Spec (.of R); let pZ := Z ↘ Spec (.of R)
  let pN := projectiveSpace R n ↘ Spec (.of R); let pM := projectiveSpace R m ↘ Spec (.of R)
  let φ : pullback pX pZ ⟶ pullback pN pM :=
    pullback.map pX pZ pN pM iX iZ (𝟙 (Spec (.of R)))
      (by rw [Category.comp_id, comp_over iX (Spec (.of R))])
      (by rw [Category.comp_id, comp_over iZ (Spec (.of R))])
  have : IsClosedImmersion φ :=
    isClosedImmersion_pullback_map_of_isClosedImmersion pX pZ pN pM iX iZ
      (comp_over iX (Spec (.of R))) (comp_over iZ (Spec (.of R)))
  let ι : pullback pX pZ ⟶ projectiveSpace R (n * m + n + m) := φ ≫ segreEmbedding R n m
  have : IsClosedImmersion ι := inferInstance
  have hover : pullback.fst pN pM ≫ pN = pullback pN pM ↘ Spec (.of R) := pullback.condition
  have hfac : ι ≫ (projectiveSpace R (n * m + n + m) ↘ Spec (.of R)) =
      pullback.fst pX pZ ≫ pX := by
    dsimp only [ι, φ]
    rw [Category.assoc, segreEmbedding_over, ← hover, ← Category.assoc,
      pullback.lift_fst, Category.assoc, comp_over iX (Spec (.of R))]
  rw [← hfac]
  exact IsProjective.comp_closedImmersion ι (projectiveSpace R (n * m + n + m) ↘ Spec (.of R))

private lemma isClosedImmersion_pullback_to_pullback_over {S X Y₁ Y₂ : Scheme.{u}}
    [Scheme.Over X S] [Scheme.Over Y₁ S] [Scheme.Over Y₂ S] [IsSeparated (X ↘ S)]
    (f₁ : Y₁ ⟶ X) (f₂ : Y₂ ⟶ X) [Scheme.Hom.IsOver f₁ S] [Scheme.Hom.IsOver f₂ S] :
    IsClosedImmersion (pullback.lift (pullback.fst f₁ f₂) (pullback.snd f₁ f₂)
      (by rw [← comp_over f₁ S, ← comp_over f₂ S, ← Category.assoc, ← Category.assoc,
        pullback.condition]) :
      pullback f₁ f₂ ⟶ pullback (Y₁ ↘ S) (Y₂ ↘ S)) := by
  let ι : pullback f₁ f₂ ⟶ pullback (Y₁ ↘ S) (Y₂ ↘ S) :=
    pullback.lift (pullback.fst f₁ f₂) (pullback.snd f₁ f₂)
      (by rw [← comp_over f₁ S, ← comp_over f₂ S, ← Category.assoc, ← Category.assoc,
        pullback.condition])
  let π : pullback (Y₁ ↘ S) (Y₂ ↘ S) ⟶ pullback (X ↘ S) (X ↘ S) :=
    pullback.map (Y₁ ↘ S) (Y₂ ↘ S) (X ↘ S) (X ↘ S) f₁ f₂ (𝟙 S)
      (by rw [Category.comp_id, comp_over f₁ S]) (by rw [Category.comp_id, comp_over f₂ S])
  let Δ : X ⟶ pullback (X ↘ S) (X ↘ S) := pullback.diagonal (X ↘ S)
  have hcomm : ι ≫ π = (pullback.fst f₁ f₂ ≫ f₁) ≫ Δ := by
    apply pullback.hom_ext
    · simp [ι, π, Δ]
    · simp [ι, π, Δ, pullback.condition]
  have hpb : IsPullback ι (pullback.fst f₁ f₂ ≫ f₁) π Δ :=
    IsPullback.of_isLimit (PullbackCone.IsLimit.mk hcomm (fun s ↦
      pullback.lift (s.fst ≫ pullback.fst (Y₁ ↘ S) (Y₂ ↘ S))
        (s.fst ≫ pullback.snd (Y₁ ↘ S) (Y₂ ↘ S)) (by
          have h1 : (s.fst ≫ pullback.fst (Y₁ ↘ S) (Y₂ ↘ S)) ≫ f₁ = s.snd := by
            simpa [π, Δ, Category.assoc] using
              congrArg (· ≫ pullback.fst (X ↘ S) (X ↘ S)) s.condition
          have h2 : (s.fst ≫ pullback.snd (Y₁ ↘ S) (Y₂ ↘ S)) ≫ f₂ = s.snd := by
            simpa [π, Δ, Category.assoc] using
              congrArg (· ≫ pullback.snd (X ↘ S) (X ↘ S)) s.condition
          exact h1.trans h2.symm))
      (fun s ↦ by apply pullback.hom_ext <;> simp [ι])
      (fun s ↦ by
        simp only [pullback.lift_fst_assoc]
        simpa [π, Δ, Category.assoc] using
          congrArg (· ≫ pullback.fst (X ↘ S) (X ↘ S)) s.condition)
      (fun s m hm₁ _ ↦ by
        apply pullback.hom_ext
        · simpa [ι, Category.assoc] using congrArg (· ≫ pullback.fst (Y₁ ↘ S) (Y₂ ↘ S)) hm₁
        · simpa [ι, Category.assoc] using congrArg (· ≫ pullback.snd (Y₁ ↘ S) (Y₂ ↘ S)) hm₁))
  exact MorphismProperty.of_isPullback hpb.flip inferInstance

end StandardAxiomsHelpers

/-! ### 2. Arbitrary Finite Family Simultaneous Log Resolution -/

section SimultaneousFin

/-- **Simultaneous Log Resolution of an Arbitrary Finite Family of Ideal Sheaves**: given a
reduced, separated scheme `X` of finite type over a field `k` of characteristic zero and a finite
family `I : Fin q → X.IdealSheafData` of quasi-coherent ideal sheaves with nowhere-dense supports,
there exists a finite modification blowup tower `f : Y ⟶ X` over `k` that is a log resolution of
`(X, ∏ j, I j)` with SNC exceptional divisor `E` cutting out `f.exceptionalLocus`, combined SNC
boundary `((∏ j, (I j).comap f) * E).radical`, and each `(I j).comap f` individually an effective
Cartier divisor whose radical is an SNC divisor on `Y` over `k`. -/
@[megatheorem_corollary]
theorem exists_simultaneous_logResolution_fin_of_charZero (k : Type u) [Field k] [CharZero k]
    (X : Scheme.{u}) [X.Over (Spec (.of k))] [IsReduced X] [IsSeparated (X ↘ Spec (.of k))]
    [QuasiCompact (X ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
    {q : ℕ} (I : Fin q → X.IdealSheafData) (hI : ∀ j, Dense ((I j).support.compl : Set X)) :
    ∃ (Y : Scheme.{u}) (_ : Y.Over (Spec (.of k))) (f : Y ⟶ X) (_ : f.IsOver (Spec (.of k)))
      (n : ℕ) (E : Y.IdealSheafData),
      IsLogResolution k (Finset.univ.prod I) f ∧ IsBlowupTower n f ∧
        E.IsNormalCrossings k ∧ (E.support : Set Y) = f.exceptionalLocus ∧
        ((Finset.univ.prod fun j ↦ (I j).comap f) * E).radical.IsNormalCrossings k ∧
        ∀ j, ((I j).comap f).IsEffectiveCartier ∧ ((I j).comap f).radical.IsNormalCrossings k := by
  have hprod : Dense ((Finset.univ.prod I).support.compl : Set X) :=
    dense_support_compl_finset_prod Finset.univ I fun j _ ↦ hI j
  obtain ⟨Y, _, f, _, n, E, hf_log, hf_tower, hE_nc, hcomb_nc, hE_supp⟩ :=
    hironaka_logResolution k X (Finset.univ.prod I) hprod
  have : IsRegular Y := hf_log.isRegular_source
  have hcomap_prod : (Finset.univ.prod I).comap f = Finset.univ.prod fun j ↦ (I j).comap f :=
    Scheme.IdealSheafData.comap_prod Finset.univ I f
  refine ⟨Y, inferInstance, f, inferInstance, n, E, hf_log, hf_tower, hE_nc, hE_supp,
    hcomap_prod ▸ hcomb_nc, fun j ↦ ?_⟩
  have hsplit : (Finset.univ.prod I).comap f =
      (I j).comap f * ∏ i ∈ Finset.univ.erase j, (I i).comap f := by
    rw [hcomap_prod, Finset.mul_prod_erase Finset.univ (fun i ↦ (I i).comap f) (Finset.mem_univ j)]
  have hcart_j : ((I j).comap f).IsEffectiveCartier :=
    Scheme.IdealSheafData.isEffectiveCartier_of_mul_left (hsplit ▸ hf_log.isEffectiveCartier_comap)
  have hnc_j : ((I j).comap f).radical.IsNormalCrossings k :=
    hf_log.isNormalCrossings_radical_comap.radical_of_isEffectiveCartier_of_le_radical hcart_j <| by
      rw [hsplit, Scheme.IdealSheafData.radical_mul]; exact inf_le_left
  exact ⟨hcart_j, hnc_j⟩

end SimultaneousFin

/-! ### 3. Smooth Projective Completions and Good Log Compactifications -/

section ProjectiveCompactification

/-- **Good Log Compactification of Smooth Quasi-Projective Varieties**: every smooth
quasi-projective `k`-scheme `U` over a field `k` of characteristic zero embeds as a dense
quasi-compact open subscheme `j : U ⟶ Y` of a smooth projective `k`-scheme `Y` whose boundary
`(Set.range j)ᶜ` is cut out by a simple normal crossings divisor `D` on `Y` over `k`. -/
@[megatheorem_corollary]
theorem exists_good_log_compactification_of_charZero (k : Type u) [Field k] [CharZero k]
    (U : Scheme.{u}) [U.Over (Spec (.of k))] [Smooth (U ↘ Spec (.of k))]
    [IsQuasiProjective (U ↘ Spec (.of k))] :
    ∃ (Y : Scheme.{u}) (_ : Y.Over (Spec (.of k))) (j : U ⟶ Y) (_ : j.IsOver (Spec (.of k)))
      (D : Y.IdealSheafData),
      Smooth (Y ↘ Spec (.of k)) ∧ IsProjective (Y ↘ Spec (.of k)) ∧
        IsOpenImmersion j ∧ QuasiCompact j ∧ Dense (Set.range j) ∧
        D.IsNormalCrossings k ∧ (D.support : Set Y) = (Set.range j)ᶜ := by
  have hregU : IsRegular U := IsRegular.of_smooth (U ↘ Spec (.of k))
  have : IsReduced U := Scheme.isReduced_of_regularLocus_eq_univ U.regularLocus_eq_univ
  obtain ⟨Xbar, j₀, p, hj₀_open, hj₀_qc, hj₀_dom, hj₀_dense, hp_proj, hj₀p⟩ :=
    (isQuasiProjective_iff_exists_isOpenImmersion_isProjective (U ↘ Spec (.of k))).mp ‹_›
  have : IsReduced Xbar := IsSchemeTheoreticallyDominant.isReduced j₀
  let _ : Xbar.Over (Spec (.of k)) := ⟨p⟩
  have : IsProjective (Xbar ↘ Spec (.of k)) := hp_proj
  have : IsProper (Xbar ↘ Spec (.of k)) := isProper_of_isProjective (Xbar ↘ Spec (.of k))
  let Z : Closeds Xbar := ⟨(Set.range j₀)ᶜ, j₀.isOpenEmbedding.isOpen_range.isClosed_compl⟩
  let I : Xbar.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal Z
  have hI : Dense (I.support.compl : Set Xbar) := by
    have heq : (I.support.compl : Set Xbar) = Set.range j₀ := by ext x; simp [Closeds.compl, I, Z]
    rwa [heq]
  obtain ⟨Y, _, f, _, n, E, hf_log, hf_tower, hE_nc, -, -⟩ := hironaka_logResolution k Xbar I hI
  have hU_sub : (j₀.opensRange : Set Xbar) ⊆ Xbar.regularLocus ∩ (I.support : Set Xbar)ᶜ := by
    rintro _ ⟨x, rfl⟩
    exact ⟨Scheme.mem_regularLocus.mpr ((isRegularLocalRing_stalk_iff_of_isOpenImmersion j₀ x).mpr
      (hregU.isRegularLocalRing_stalk x)), by simp [I, Z]⟩
  have : IsIso (f ∣_ j₀.opensRange) :=
    hf_log.isIso_morphismRestrict_of_subset_regularLocus_diff_support j₀.opensRange hU_sub
  let j : U ⟶ Y :=
    (IsOpenImmersion.isoOfRangeEq j₀ j₀.opensRange.ι (by simp)).hom ≫
      inv (f ∣_ j₀.opensRange) ≫ (f ⁻¹ᵁ j₀.opensRange).ι
  have hj_f : j ≫ f = j₀ := by
    dsimp only [j]
    rw [Category.assoc, Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc,
      IsOpenImmersion.isoOfRangeEq_hom_fac]
  have : j.IsOver (Spec (.of k)) := ⟨by
    rw [← CategoryTheory.comp_over (f := f), ← Category.assoc, hj_f]; exact hj₀p⟩
  have hj_qc : QuasiCompact j := by
    have hqcU : QuasiCompact j₀.opensRange.ι := by
      rw [← IsOpenImmersion.isoOfRangeEq_inv_fac j₀ j₀.opensRange.ι (by simp)]; infer_instance
    have : QuasiCompact (f ⁻¹ᵁ j₀.opensRange).ι :=
      MorphismProperty.of_isPullback (P := @QuasiCompact)
        (isPullback_morphismRestrict f j₀.opensRange) hqcU
    infer_instance
  have hrange_j : Set.range j = f ⁻¹' Set.range j₀ := by
    let iso : U ≅ (f ⁻¹ᵁ j₀.opensRange).toScheme :=
      IsOpenImmersion.isoOfRangeEq j₀ j₀.opensRange.ι (by simp) ≪≫
        (asIso (f ∣_ j₀.opensRange)).symm
    have hsurj : Function.Surjective iso.hom :=
      (ConcreteCategory.bijective_of_isIso (Scheme.forgetToTop.map iso.hom)).2
    rw [show j = iso.hom ≫ (f ⁻¹ᵁ j₀.opensRange).ι by simp [j, iso], Scheme.Hom.comp_base,
      TopCat.coe_comp, Set.range_comp, hsurj.range_eq, Set.image_univ, Scheme.Opens.range_ι]
    rfl
  let D : Y.IdealSheafData := (I.comap f).radical
  have hD_supp : (D.support : Set Y) = (Set.range j)ᶜ := by
    dsimp only [D, I, Z]
    rw [Scheme.IdealSheafData.support_radical, Scheme.IdealSheafData.support_comap,
      Closeds.coe_preimage, Scheme.IdealSheafData.coe_support_vanishingIdeal,
      Closeds.coe_mk, Set.preimage_compl, hrange_j]
  exact ⟨Y, inferInstance, j, inferInstance, D, hE_nc.smooth_over,
    hf_tower.isProjective_over (R := k), inferInstance, hj_qc,
    hrange_j ▸ (IsModification.toIsBirational (f := f)).dense_preimage (W := j₀.opensRange)
      hj₀_dense, hf_log.isNormalCrossings_radical_comap, hD_supp⟩

/-- **Smooth Projective Completion of Smooth Quasi-Projective Varieties**: every smooth
quasi-projective `k`-scheme `U` over a field `k` of characteristic zero embeds as a dense
quasi-compact open subscheme `ι : U ⟶ Y` of a smooth projective `k`-scheme `Y`. -/
@[megatheorem_corollary]
theorem exists_smooth_projective_completion_of_charZero (k : Type u) [Field k] [CharZero k]
    (U : Scheme.{u}) [U.Over (Spec (.of k))] [Smooth (U ↘ Spec (.of k))]
    [IsQuasiProjective (U ↘ Spec (.of k))] :
    ∃ (Y : Scheme.{u}) (_ : Y.Over (Spec (.of k))) (ι : U ⟶ Y) (_ : ι.IsOver (Spec (.of k))),
      Smooth (Y ↘ Spec (.of k)) ∧ IsProjective (Y ↘ Spec (.of k)) ∧
        IsOpenImmersion ι ∧ QuasiCompact ι ∧ Dense (Set.range ι) := by
  obtain ⟨Y, _, ι, _, _, hY_sm, hY_proj, hι_open, hι_qc, hι_dense, -, -⟩ :=
    exists_good_log_compactification_of_charZero k U
  exact ⟨Y, inferInstance, ι, inferInstance, hY_sm, hY_proj, hι_open, hι_qc, hι_dense⟩

end ProjectiveCompactification

/-! ### 4. Projective Elimination of Indeterminacy with SNC Exceptional Divisor -/

section ProjectiveIndeterminacy

/-- **Projective Elimination of Indeterminacy with SNC Exceptional Divisor**: given reduced
projective `X` and projective `Z` over a characteristic-zero field `k`, a dense open subscheme
`U ⊆ X`, and a `k`-morphism `p : U ⟶ Z`, there exist a smooth projective `k`-scheme `Y`, a
projective desingularization `π : Y ⟶ X` over `k`, a `k`-morphism `ψ : Y ⟶ Z`, and an SNC divisor
`E` on `Y` over `k` cutting out `π.exceptionalLocus`, such that `ψ` extends `p` over `π ⁻¹ᵁ U`
and `π` restricts to an isomorphism over every open `V ≤ U` contained in `X.regularLocus`. -/
@[megatheorem_corollary]
theorem exists_projective_eliminationOfIndeterminacy_of_charZero (k : Type u) [Field k]
    [CharZero k] {X Z : Scheme.{u}} [Scheme.Over X (Spec (.of k))]
    [Scheme.Over Z (Spec (.of k))] [IsReduced X] [IsProjective (X ↘ Spec (.of k))]
    [IsProjective (Z ↘ Spec (.of k))] (U : X.Opens) (hU : Dense (U : Set X))
    (p : U.toScheme ⟶ Z) [p.IsOver (Spec (.of k))] :
    ∃ (Y : Scheme.{u}) (_ : Y.Over (Spec (.of k))) (π : Y ⟶ X) (_ : π.IsOver (Spec (.of k)))
      (ψ : Y ⟶ Z) (_ : ψ.IsOver (Spec (.of k))) (E : Y.IdealSheafData),
      Smooth (Y ↘ Spec (.of k)) ∧ IsProjective (Y ↘ Spec (.of k)) ∧
        IsProjective π ∧ IsDesingularization π ∧
        (π ⁻¹ᵁ U).ι ≫ ψ = (π ∣_ U) ≫ p ∧
        (∀ V : X.Opens, V ≤ U → (V : Set X) ⊆ X.regularLocus → IsIso (π ∣_ V)) ∧
        E.IsNormalCrossings k ∧ (E.support : Set Y) = π.exceptionalLocus := by
  have : IsProper (X ↘ Spec (.of k)) := isProper_of_isProjective (X ↘ Spec (.of k))
  have : IsProper (Z ↘ Spec (.of k)) := isProper_of_isProjective (Z ↘ Spec (.of k))
  let P := pullback (X ↘ Spec (.of k)) (Z ↘ Spec (.of k))
  let γ : U.toScheme ⟶ P :=
    pullback.lift U.ι p (by rw [CategoryTheory.comp_over, CategoryTheory.comp_over])
  have : QuasiCompact γ := quasiCompact_of_opens_of_field k U γ
  have : IsReduced U.toScheme := isReduced_of_isOpenImmersion U.ι
  have : IsReduced γ.image := Scheme.Hom.isReduced_image γ
  let pr₁ : γ.image ⟶ X := γ.imageι ≫ pullback.fst (X ↘ Spec (.of k)) (Z ↘ Spec (.of k))
  let pr₂ : γ.image ⟶ Z := γ.imageι ≫ pullback.snd (X ↘ Spec (.of k)) (Z ↘ Spec (.of k))
  have : IsProper pr₁ := inferInstance
  let _ : γ.image.Over (Spec (.of k)) := ⟨pr₁ ≫ (X ↘ Spec (.of k))⟩
  have : pr₁.IsOver (Spec (.of k)) := ⟨rfl⟩
  have : pr₂.IsOver (Spec (.of k)) := ⟨by
    change pr₂ ≫ (Z ↘ Spec (.of k)) = pr₁ ≫ (X ↘ Spec (.of k))
    dsimp only [pr₁, pr₂]; rw [Category.assoc, Category.assoc, pullback.condition]⟩
  have : IsProjective (γ.image ↘ Spec (.of k)) := by
    change IsProjective ((γ.imageι ≫ pullback.fst (X ↘ Spec (.of k)) (Z ↘ Spec (.of k))) ≫ _)
    rw [Category.assoc]; have := IsProjective.pullback_spec (R := k) (X := X) (Z := Z)
    exact IsProjective.comp_closedImmersion γ.imageι _
  have : IsProper (γ.image ↘ Spec (.of k)) := isProper_of_isProjective (γ.image ↘ Spec (.of k))
  have hγ_fst : γ ≫ pullback.fst (X ↘ Spec (.of k)) (Z ↘ Spec (.of k)) =
      (Iso.refl U.toScheme).hom ≫ U.ι := by simp [γ]
  obtain ⟨h₁, h₁_ι, h₁_res⟩ := exists_iso_preimage_imageι_comp
    (pullback.fst (X ↘ Spec (.of k)) (Z ↘ Spec (.of k))) U γ (Iso.refl U.toScheme) hγ_fst
  obtain ⟨hpr₁_iso, -, hpr₁_dense⟩ := isIso_morphismRestrict_and_range_of_iso
    (pullback.fst (X ↘ Spec (.of k)) (Z ↘ Spec (.of k))) U γ (Iso.refl U.toScheme) hγ_fst
  have : IsModification pr₁ := { exists_isIso_morphismRestrict := ⟨U, hU, hpr₁_dense, hpr₁_iso⟩ }
  have hpr_eq : (pr₁ ⁻¹ᵁ U).ι ≫ pr₂ = (pr₁ ∣_ U) ≫ p := by
    dsimp only [pr₁, pr₂]
    rw [← cancel_epi h₁.hom, ← Category.assoc, h₁_ι, ← Category.assoc, γ.toImage_imageι,
      pullback.lift_snd, ← Category.assoc, h₁_res, Iso.refl_hom, Category.id_comp]
  let I₀ : γ.image.IdealSheafData :=
    Scheme.IdealSheafData.vanishingIdeal ⟨pr₁.exceptionalLocus, pr₁.isClosed_exceptionalLocus⟩
  obtain ⟨Y, _, g, _, n, Eg, hg_log, hg_tower, hEg_nc, hcomb_nc, hEg_supp⟩ :=
    hironaka_logResolution k γ.image I₀ (dense_support_compl_vanishingIdeal_exceptionalLocus pr₁)
  let π : Y ⟶ X := g ≫ pr₁; let ψ : Y ⟶ Z := g ≫ pr₂
  let E : Y.IdealSheafData := ((I₀.comap g) * Eg).radical
  have hY_proj : IsProjective (Y ↘ Spec (.of k)) := hg_tower.isProjective_over (R := k)
  have hπψ : (π ⁻¹ᵁ U).ι ≫ ψ = (π ∣_ U) ≫ p := by
    change (g ⁻¹ᵁ (pr₁ ⁻¹ᵁ U)).ι ≫ (g ≫ pr₂) = ((g ≫ pr₁) ∣_ U) ≫ p
    rw [← Category.assoc, ← morphismRestrict_ι, Category.assoc, hpr_eq, ← Category.assoc,
      ← morphismRestrict_comp]; rfl
  have hE_supp : (E.support : Set Y) = π.exceptionalLocus := by
    dsimp only [E, I₀, π]
    rw [Scheme.Hom.exceptionalLocus_comp_of_isReduced g pr₁, Scheme.IdealSheafData.support_radical,
      Scheme.IdealSheafData.support_mul, Closeds.coe_sup, Scheme.IdealSheafData.support_comap,
      Closeds.coe_preimage, Scheme.IdealSheafData.coe_support_vanishingIdeal, Closeds.coe_mk,
      hEg_supp]
  refine ⟨Y, inferInstance, π, inferInstance, ψ, inferInstance, E, hEg_nc.smooth_over, hY_proj,
    IsProjective.of_comp_spec (R := k) π, IsDesingularization.comp g pr₁, hπψ,
    fun V hVU hVreg ↦ ?_, hcomb_nc, hE_supp⟩
  have hV_le_max : V ≤ pr₁.maxIsoOpen := hVU.trans (pr₁.le_maxIsoOpen_iff.mpr hpr₁_iso)
  have hpr₁V : IsIso (pr₁ ∣_ V) := pr₁.le_maxIsoOpen_iff.mp hV_le_max
  have hsub : (pr₁ ⁻¹ᵁ V : Set γ.image) ⊆ γ.image.regularLocus ∩ (I₀.support : Set γ.image)ᶜ := by
    intro z hz
    refine ⟨preimage_subset_regularLocus_of_isIso_morphismRestrict pr₁ V hVreg hz, ?_⟩
    simp only [I₀, Scheme.IdealSheafData.coe_support_vanishingIdeal, Closeds.coe_mk,
      Set.mem_compl_iff, Scheme.Hom.mem_exceptionalLocus_iff, not_not]
    exact hV_le_max hz
  have hgV := hg_log.isIso_morphismRestrict_of_subset_regularLocus_diff_support (pr₁ ⁻¹ᵁ V) hsub
  change IsIso ((g ≫ pr₁) ∣_ V); rw [morphismRestrict_comp]
  exact IsIso.comp_isIso' hgV hpr₁V

end ProjectiveIndeterminacy

/-! ### 5. Common Smooth Dominating Log Resolution of Two Birational Models -/

section CommonLogResolution

@[megatheorem_corollary]
private theorem exists_common_logResolution_core (k : Type u) [Field k] [CharZero k]
    {X Y₁ Y₂ : Scheme.{u}} [Scheme.Over X (Spec (.of k))] [Scheme.Over Y₁ (Spec (.of k))]
    [Scheme.Over Y₂ (Spec (.of k))] [IsReduced X] [IsSeparated (X ↘ Spec (.of k))]
    [QuasiCompact (X ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
    (f₁ : Y₁ ⟶ X) (f₂ : Y₂ ⟶ X)
    [Scheme.Hom.IsOver f₁ (Spec (.of k))] [Scheme.Hom.IsOver f₂ (Spec (.of k))]
    [IsProper f₁] [IsProper f₂] [IsBirational f₁] [IsBirational f₂]
    (I₁ : Y₁.IdealSheafData) (I₂ : Y₂.IdealSheafData)
    (hI₁ : Dense (I₁.support.compl : Set Y₁)) (hI₂ : Dense (I₂.support.compl : Set Y₂)) :
    ∃ (W : Scheme.{u}) (_ : W.Over (Spec (.of k))) (g₁ : W ⟶ Y₁) (_ : g₁.IsOver (Spec (.of k)))
      (g₂ : W ⟶ Y₂) (_ : g₂.IsOver (Spec (.of k))) (E : W.IdealSheafData),
      Smooth (W ↘ Spec (.of k)) ∧ IsDesingularization g₁ ∧ IsDesingularization g₂ ∧
        g₁ ≫ f₁ = g₂ ≫ f₂ ∧
        (I₁.comap g₁).IsEffectiveCartier ∧ (I₂.comap g₂).IsEffectiveCartier ∧
        (I₁.comap g₁).radical.IsNormalCrossings k ∧ (I₂.comap g₂).radical.IsNormalCrossings k ∧
        E.IsNormalCrossings k ∧
        (E.support : Set W) = g₁.exceptionalLocus ∪ g₂.exceptionalLocus ∧
        (((I₁.comap g₁) * (I₂.comap g₂) * E).radical).IsNormalCrossings k ∧
        (IsProjective (Y₁ ↘ Spec (.of k)) → IsProjective (Y₂ ↘ Spec (.of k)) →
          IsProjective (W ↘ Spec (.of k)) ∧ IsProjective g₁ ∧ IsProjective g₂) := by
  let U : X.Opens := f₁.maxIsoOpen ⊓ f₂.maxIsoOpen
  have hU : Dense (U : Set X) :=
    Dense.inter_of_isOpen_left (IsBirational.dense_maxIsoOpen f₁)
      (IsBirational.dense_maxIsoOpen f₂) f₁.maxIsoOpen.isOpen
  have hf₁U : IsIso (f₁ ∣_ U) := f₁.le_maxIsoOpen_iff.mp inf_le_left
  have hf₂U : IsIso (f₂ ∣_ U) := f₂.le_maxIsoOpen_iff.mp inf_le_right
  let U₁ : Y₁.Opens := f₁ ⁻¹ᵁ U; let U₂ : Y₂.Opens := f₂ ⁻¹ᵁ U
  have hU₁ : Dense (U₁ : Set Y₁) := (inferInstance : IsBirational f₁).dense_preimage hU
  have hU₂ : Dense (U₂ : Set Y₂) := (inferInstance : IsBirational f₂).dense_preimage hU
  let e₁ : U.toScheme ≅ U₁.toScheme := (asIso (f₁ ∣_ U)).symm
  let e₂ : U.toScheme ≅ U₂.toScheme := (asIso (f₂ ∣_ U)).symm
  have he₁f₁ : (e₁.hom ≫ U₁.ι) ≫ f₁ = U.ι := by
    rw [Category.assoc, ← morphismRestrict_ι, ← Category.assoc]; exact e₁.hom_inv_id_assoc U.ι
  have he₂f₂ : (e₂.hom ≫ U₂.ι) ≫ f₂ = U.ι := by
    rw [Category.assoc, ← morphismRestrict_ι, ← Category.assoc]; exact e₂.hom_inv_id_assoc U.ι
  let γ : U.toScheme ⟶ pullback f₁ f₂ :=
    pullback.lift (e₁.hom ≫ U₁.ι) (e₂.hom ≫ U₂.ι) (he₁f₁.trans he₂f₂.symm)
  have : QuasiCompact γ := quasiCompact_of_opens_of_field k U γ
  have : IsReduced U.toScheme := isReduced_of_isOpenImmersion U.ι
  have : IsReduced γ.image := Scheme.Hom.isReduced_image γ
  let p₁ : γ.image ⟶ Y₁ := γ.imageι ≫ pullback.fst f₁ f₂
  let p₂ : γ.image ⟶ Y₂ := γ.imageι ≫ pullback.snd f₁ f₂
  have : IsProper p₁ := inferInstance; have : IsProper p₂ := inferInstance
  have hp_comm : p₁ ≫ f₁ = p₂ ≫ f₂ := by
    dsimp only [p₁, p₂]; rw [Category.assoc, Category.assoc, pullback.condition]
  let _ : γ.image.Over (Spec (.of k)) := ⟨p₁ ≫ (Y₁ ↘ Spec (.of k))⟩
  have : p₁.IsOver (Spec (.of k)) := ⟨rfl⟩
  have : p₂.IsOver (Spec (.of k)) := ⟨by
    change p₂ ≫ (Y₂ ↘ Spec (.of k)) = p₁ ≫ (Y₁ ↘ Spec (.of k))
    rw [← comp_over f₂ (Spec (.of k)), ← comp_over f₁ (Spec (.of k)), ← Category.assoc,
      ← Category.assoc, hp_comm]⟩
  have : IsSeparated (Y₁ ↘ Spec (.of k)) := by rw [← comp_over f₁ (Spec (.of k))]; infer_instance
  have : QuasiCompact (Y₁ ↘ Spec (.of k)) := by rw [← comp_over f₁ (Spec (.of k))]; infer_instance
  have : LocallyOfFiniteType (Y₁ ↘ Spec (.of k)) := by
    rw [← comp_over f₁ (Spec (.of k))]; infer_instance
  have : IsSeparated (Y₂ ↘ Spec (.of k)) := by rw [← comp_over f₂ (Spec (.of k))]; infer_instance
  have : IsSeparated (γ.image ↘ Spec (.of k)) := by
    change IsSeparated (p₁ ≫ (Y₁ ↘ Spec (.of k))); infer_instance
  have : QuasiCompact (γ.image ↘ Spec (.of k)) := by
    change QuasiCompact (p₁ ≫ (Y₁ ↘ Spec (.of k))); infer_instance
  have : LocallyOfFiniteType (γ.image ↘ Spec (.of k)) := by
    change LocallyOfFiniteType (p₁ ≫ (Y₁ ↘ Spec (.of k))); infer_instance
  obtain ⟨hp₁_iso, -, hp₁_dense⟩ :=
    isIso_morphismRestrict_and_range_of_iso (pullback.fst f₁ f₂) U₁ γ e₁ (pullback.lift_fst _ _ _)
  obtain ⟨hp₂_iso, -, hp₂_dense⟩ :=
    isIso_morphismRestrict_and_range_of_iso (pullback.snd f₁ f₂) U₂ γ e₂ (pullback.lift_snd _ _ _)
  have : IsModification p₁ := { exists_isIso_morphismRestrict := ⟨U₁, hU₁, hp₁_dense, hp₁_iso⟩ }
  have : IsModification p₂ := { exists_isIso_morphismRestrict := ⟨U₂, hU₂, hp₂_dense, hp₂_iso⟩ }
  let J₁ : γ.image.IdealSheafData := I₁.comap p₁; let J₂ : γ.image.IdealSheafData := I₂.comap p₂
  let K₁ : γ.image.IdealSheafData :=
    Scheme.IdealSheafData.vanishingIdeal ⟨p₁.exceptionalLocus, p₁.isClosed_exceptionalLocus⟩
  let K₂ : γ.image.IdealSheafData :=
    Scheme.IdealSheafData.vanishingIdeal ⟨p₂.exceptionalLocus, p₂.isClosed_exceptionalLocus⟩
  have hJ₁ : Dense (J₁.support.compl : Set γ.image) := by
    dsimp only [J₁]; rw [Scheme.IdealSheafData.compl_support_comap]
    exact (IsModification.toIsBirational (f := p₁)).dense_preimage hI₁
  have hJ₂ : Dense (J₂.support.compl : Set γ.image) := by
    dsimp only [J₂]; rw [Scheme.IdealSheafData.compl_support_comap]
    exact (IsModification.toIsBirational (f := p₂)).dense_preimage hI₂
  let J : γ.image.IdealSheafData := (J₁ * J₂) * (K₁ * K₂)
  have hJ : Dense (J.support.compl : Set γ.image) :=
    dense_support_compl_mul (dense_support_compl_mul hJ₁ hJ₂)
      (dense_support_compl_mul (dense_support_compl_vanishingIdeal_exceptionalLocus p₁)
        (dense_support_compl_vanishingIdeal_exceptionalLocus p₂))
  obtain ⟨W, _, h, _, n, Eh, hh_log, hh_tower, hEh_nc, hcomb_nc, hEh_supp⟩ :=
    hironaka_logResolution k γ.image J hJ
  have : IsRegular W := hh_log.isRegular_source
  let g₁ : W ⟶ Y₁ := h ≫ p₁; let g₂ : W ⟶ Y₂ := h ≫ p₂
  have hg_comm : g₁ ≫ f₁ = g₂ ≫ f₂ :=
    (Category.assoc h p₁ f₁).trans ((congrArg (h ≫ ·) hp_comm).trans (Category.assoc h p₂ f₂).symm)
  have hJ_comap : J.comap h =
      ((I₁.comap g₁) * (I₂.comap g₂)) * ((K₁.comap h) * (K₂.comap h)) := by
    dsimp only [J, J₁, J₂, g₁, g₂]
    simp only [Scheme.IdealSheafData.comap_mul, Scheme.IdealSheafData.comap_comp]
  have hJ_cart :
      (((I₁.comap g₁) * (I₂.comap g₂)) * ((K₁.comap h) * (K₂.comap h))).IsEffectiveCartier :=
    hJ_comap ▸ hh_log.isEffectiveCartier_comap
  have hI₁₂_cart := Scheme.IdealSheafData.isEffectiveCartier_of_mul_left hJ_cart
  have hK₁₂_cart := Scheme.IdealSheafData.isEffectiveCartier_of_mul_right hJ_cart
  have hI₁_cart := Scheme.IdealSheafData.isEffectiveCartier_of_mul_left hI₁₂_cart
  have hI₂_cart := Scheme.IdealSheafData.isEffectiveCartier_of_mul_right hI₁₂_cart
  let B : W.IdealSheafData := ((K₁.comap h) * (K₂.comap h)) * Eh
  have hB_cart : B.IsEffectiveCartier :=
    TauCeti.isEffectiveCartier_mul hK₁₂_cart hEh_nc.isEffectiveCartier
  let E : W.IdealSheafData := B.radical
  have hcomb_nc' : (((I₁.comap g₁) * (I₂.comap g₂)) * B).radical.IsNormalCrossings k :=
    (by rw [hJ_comap, mul_assoc] : ((J.comap h) * Eh).radical = _) ▸ hcomb_nc
  have hE_nc : E.IsNormalCrossings k :=
    hcomb_nc'.radical_of_isEffectiveCartier_of_le_radical hB_cart <| by
      rw [Scheme.IdealSheafData.radical_mul]; exact inf_le_right
  have hI₁_nc : (I₁.comap g₁).radical.IsNormalCrossings k :=
    hcomb_nc'.radical_of_isEffectiveCartier_of_le_radical hI₁_cart <| by
      rw [Scheme.IdealSheafData.radical_mul, Scheme.IdealSheafData.radical_mul]
      exact inf_le_of_left_le inf_le_left
  have hI₂_nc : (I₂.comap g₂).radical.IsNormalCrossings k :=
    hcomb_nc'.radical_of_isEffectiveCartier_of_le_radical hI₂_cart <| by
      rw [Scheme.IdealSheafData.radical_mul, Scheme.IdealSheafData.radical_mul]
      exact inf_le_of_left_le inf_le_right
  have hE_supp : (E.support : Set W) = g₁.exceptionalLocus ∪ g₂.exceptionalLocus := by
    dsimp only [E, B, K₁, K₂, g₁, g₂]
    rw [Scheme.Hom.exceptionalLocus_comp_of_isReduced h p₁,
      Scheme.Hom.exceptionalLocus_comp_of_isReduced h p₂,
      Scheme.IdealSheafData.support_radical, Scheme.IdealSheafData.support_mul,
      Scheme.IdealSheafData.support_mul, Closeds.coe_sup, Closeds.coe_sup,
      Scheme.IdealSheafData.support_comap, Scheme.IdealSheafData.support_comap,
      Closeds.coe_preimage, Closeds.coe_preimage,
      Scheme.IdealSheafData.coe_support_vanishingIdeal,
      Scheme.IdealSheafData.coe_support_vanishingIdeal, Closeds.coe_mk, Closeds.coe_mk, hEh_supp]
    ext w; simp only [Set.mem_union]; tauto
  have hcomb_E : (((I₁.comap g₁) * (I₂.comap g₂) * E).radical).IsNormalCrossings k := by
    have heq : ((I₁.comap g₁) * (I₂.comap g₂) * E).radical =
        (((I₁.comap g₁) * (I₂.comap g₂)) * B).radical := by
      dsimp only [E]
      rw [Scheme.IdealSheafData.radical_mul, radical_radical,
        ← Scheme.IdealSheafData.radical_mul]
    exact heq.symm ▸ hcomb_nc'
  refine ⟨W, inferInstance, g₁, inferInstance, g₂, inferInstance, E, hEh_nc.smooth_over,
    IsDesingularization.comp h p₁, IsDesingularization.comp h p₂, hg_comm,
    hI₁_cart, hI₂_cart, hI₁_nc, hI₂_nc, hE_nc, hE_supp, hcomb_E, fun hpY₁ hpY₂ ↦ ?_⟩
  let ι : pullback f₁ f₂ ⟶ pullback (Y₁ ↘ Spec (.of k)) (Y₂ ↘ Spec (.of k)) :=
    pullback.lift (pullback.fst f₁ f₂) (pullback.snd f₁ f₂)
      (by rw [← comp_over f₁ (Spec (.of k)), ← comp_over f₂ (Spec (.of k)), ← Category.assoc,
        ← Category.assoc, pullback.condition])
  have : IsClosedImmersion ι :=
    isClosedImmersion_pullback_to_pullback_over (S := Spec (.of k)) f₁ f₂
  have hΓ_proj : IsProjective (γ.image ↘ Spec (.of k)) := by
    have hfac : (γ.imageι ≫ ι) ≫
        (pullback.fst (Y₁ ↘ Spec (.of k)) (Y₂ ↘ Spec (.of k)) ≫ (Y₁ ↘ Spec (.of k))) =
        γ.image ↘ Spec (.of k) := by
      rw [Category.assoc, ← Category.assoc ι, pullback.lift_fst]; rfl
    rw [← hfac]
    have : IsProjective (pullback.fst (Y₁ ↘ Spec (.of k)) (Y₂ ↘ Spec (.of k)) ≫
        (Y₁ ↘ Spec (.of k))) := IsProjective.pullback_spec
    exact IsProjective.comp_closedImmersion (γ.imageι ≫ ι) _
  have hW_proj : IsProjective (W ↘ Spec (.of k)) := hh_tower.isProjective_over (R := k)
  exact ⟨hW_proj, IsProjective.of_comp_spec (R := k) g₁, IsProjective.of_comp_spec (R := k) g₂⟩

/-- **Common Smooth Dominating Log Resolution of Two Birational Models**: given a reduced,
separated finite-type `k`-scheme `X` over a characteristic-zero field `k`, two proper birational
`k`-morphisms `f₁ : Y₁ ⟶ X` and `f₂ : Y₂ ⟶ X`, and nowhere-dense ideal sheaves `I₁` on `Y₁` and
`I₂` on `Y₂`, there exist a smooth `k`-scheme `W`, desingularizations `g₁ : W ⟶ Y₁` and
`g₂ : W ⟶ Y₂` over `k` with `g₁ ≫ f₁ = g₂ ≫ f₂` principalizing `I₁` and `I₂` to SNC divisors,
and an SNC divisor `E` on `W` over `k` cutting out `g₁.exceptionalLocus ∪ g₂.exceptionalLocus`
with combined SNC boundary `(((I₁.comap g₁) * (I₂.comap g₂) * E).radical)`. -/
@[megatheorem_corollary]
theorem exists_common_logResolution_of_charZero (k : Type u) [Field k] [CharZero k]
    {X Y₁ Y₂ : Scheme.{u}} [Scheme.Over X (Spec (.of k))] [Scheme.Over Y₁ (Spec (.of k))]
    [Scheme.Over Y₂ (Spec (.of k))] [IsReduced X] [IsSeparated (X ↘ Spec (.of k))]
    [QuasiCompact (X ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
    (f₁ : Y₁ ⟶ X) (f₂ : Y₂ ⟶ X)
    [Scheme.Hom.IsOver f₁ (Spec (.of k))] [Scheme.Hom.IsOver f₂ (Spec (.of k))]
    [IsProper f₁] [IsProper f₂] [IsBirational f₁] [IsBirational f₂]
    (I₁ : Y₁.IdealSheafData) (I₂ : Y₂.IdealSheafData)
    (hI₁ : Dense (I₁.support.compl : Set Y₁)) (hI₂ : Dense (I₂.support.compl : Set Y₂)) :
    ∃ (W : Scheme.{u}) (_ : W.Over (Spec (.of k))) (g₁ : W ⟶ Y₁) (_ : g₁.IsOver (Spec (.of k)))
      (g₂ : W ⟶ Y₂) (_ : g₂.IsOver (Spec (.of k))) (E : W.IdealSheafData),
      Smooth (W ↘ Spec (.of k)) ∧ IsDesingularization g₁ ∧ IsDesingularization g₂ ∧
        g₁ ≫ f₁ = g₂ ≫ f₂ ∧
        (I₁.comap g₁).IsEffectiveCartier ∧ (I₂.comap g₂).IsEffectiveCartier ∧
        (I₁.comap g₁).radical.IsNormalCrossings k ∧ (I₂.comap g₂).radical.IsNormalCrossings k ∧
        E.IsNormalCrossings k ∧
        (E.support : Set W) = g₁.exceptionalLocus ∪ g₂.exceptionalLocus ∧
        (((I₁.comap g₁) * (I₂.comap g₂) * E).radical).IsNormalCrossings k := by
  obtain ⟨W, _, g₁, _, g₂, _, E, hsm, hd₁, hd₂, hcomm, hc₁, hc₂, hnc₁, hnc₂, hE, hEsupp,
    hcomb, -⟩ := exists_common_logResolution_core k f₁ f₂ I₁ I₂ hI₁ hI₂
  exact ⟨W, inferInstance, g₁, inferInstance, g₂, inferInstance, E, hsm, hd₁, hd₂, hcomm,
    hc₁, hc₂, hnc₁, hnc₂, hE, hEsupp, hcomb⟩

/-- **Projective Common Smooth Dominating Log Resolution of Two Birational Models**: in the setting
of `exists_common_logResolution_of_charZero`, when `Y₁` and `Y₂` are additionally projective over
`Spec (.of k)`, the common smooth dominating resolution `W` may be chosen projective over
`Spec (.of k)` with both dominating morphisms `g₁ : W ⟶ Y₁` and `g₂ : W ⟶ Y₂` projective. -/
@[megatheorem_corollary]
theorem exists_projective_common_logResolution_of_charZero (k : Type u) [Field k] [CharZero k]
    {X Y₁ Y₂ : Scheme.{u}} [Scheme.Over X (Spec (.of k))] [Scheme.Over Y₁ (Spec (.of k))]
    [Scheme.Over Y₂ (Spec (.of k))] [IsReduced X] [IsSeparated (X ↘ Spec (.of k))]
    [QuasiCompact (X ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
    [IsProjective (Y₁ ↘ Spec (.of k))] [IsProjective (Y₂ ↘ Spec (.of k))]
    (f₁ : Y₁ ⟶ X) (f₂ : Y₂ ⟶ X)
    [Scheme.Hom.IsOver f₁ (Spec (.of k))] [Scheme.Hom.IsOver f₂ (Spec (.of k))]
    [IsProper f₁] [IsProper f₂] [IsBirational f₁] [IsBirational f₂]
    (I₁ : Y₁.IdealSheafData) (I₂ : Y₂.IdealSheafData)
    (hI₁ : Dense (I₁.support.compl : Set Y₁)) (hI₂ : Dense (I₂.support.compl : Set Y₂)) :
    ∃ (W : Scheme.{u}) (_ : W.Over (Spec (.of k))) (g₁ : W ⟶ Y₁) (_ : g₁.IsOver (Spec (.of k)))
      (g₂ : W ⟶ Y₂) (_ : g₂.IsOver (Spec (.of k))) (E : W.IdealSheafData),
      Smooth (W ↘ Spec (.of k)) ∧ IsProjective (W ↘ Spec (.of k)) ∧
        IsProjective g₁ ∧ IsProjective g₂ ∧
        IsDesingularization g₁ ∧ IsDesingularization g₂ ∧
        g₁ ≫ f₁ = g₂ ≫ f₂ ∧
        (I₁.comap g₁).IsEffectiveCartier ∧ (I₂.comap g₂).IsEffectiveCartier ∧
        (I₁.comap g₁).radical.IsNormalCrossings k ∧ (I₂.comap g₂).radical.IsNormalCrossings k ∧
        E.IsNormalCrossings k ∧
        (E.support : Set W) = g₁.exceptionalLocus ∪ g₂.exceptionalLocus ∧
        (((I₁.comap g₁) * (I₂.comap g₂) * E).radical).IsNormalCrossings k := by
  obtain ⟨W, _, g₁, _, g₂, _, E, hsm, hd₁, hd₂, hcomm, hc₁, hc₂, hnc₁, hnc₂, hE, hEsupp, hcomb,
    hproj⟩ := exists_common_logResolution_core k f₁ f₂ I₁ I₂ hI₁ hI₂
  obtain ⟨hW_proj, hg₁_proj, hg₂_proj⟩ := hproj inferInstance inferInstance
  exact ⟨W, inferInstance, g₁, inferInstance, g₂, inferInstance, E, hsm, hW_proj,
    hg₁_proj, hg₂_proj, hd₁, hd₂, hcomm, hc₁, hc₂, hnc₁, hnc₂, hE, hEsupp, hcomb⟩

/-- **Integral Common Smooth Dominating Log Resolution with Van der Waerden Purity**: in the
setting of `exists_common_logResolution_of_charZero`, when `Y₁` and `Y₂` are additionally integral
and locally factorial (for instance, regular), the common smooth dominating resolution `W` is
integral and both exceptional loci `g₁.exceptionalLocus` and `g₂.exceptionalLocus` have pure
codimension one in `W`. -/
@[megatheorem_corollary]
theorem exists_integral_common_logResolution_with_purity_of_charZero (k : Type u) [Field k]
    [CharZero k] {X Y₁ Y₂ : Scheme.{u}} [Scheme.Over X (Spec (.of k))]
    [Scheme.Over Y₁ (Spec (.of k))] [Scheme.Over Y₂ (Spec (.of k))] [IsReduced X]
    [IsSeparated (X ↘ Spec (.of k))] [QuasiCompact (X ↘ Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] [IsIntegral Y₁] [IsIntegral Y₂]
    [IsLocallyFactorial Y₁] [IsLocallyFactorial Y₂] (f₁ : Y₁ ⟶ X) (f₂ : Y₂ ⟶ X)
    [Scheme.Hom.IsOver f₁ (Spec (.of k))] [Scheme.Hom.IsOver f₂ (Spec (.of k))]
    [IsProper f₁] [IsProper f₂] [IsBirational f₁] [IsBirational f₂]
    (I₁ : Y₁.IdealSheafData) (I₂ : Y₂.IdealSheafData)
    (hI₁ : Dense (I₁.support.compl : Set Y₁)) (hI₂ : Dense (I₂.support.compl : Set Y₂)) :
    ∃ (W : Scheme.{u}) (_ : W.Over (Spec (.of k))) (_ : IsIntegral W)
      (g₁ : W ⟶ Y₁) (_ : g₁.IsOver (Spec (.of k)))
      (g₂ : W ⟶ Y₂) (_ : g₂.IsOver (Spec (.of k))) (E : W.IdealSheafData),
      Smooth (W ↘ Spec (.of k)) ∧ IsDesingularization g₁ ∧ IsDesingularization g₂ ∧
        g₁ ≫ f₁ = g₂ ≫ f₂ ∧
        HasPureCodimensionOne g₁.exceptionalLocus ∧ HasPureCodimensionOne g₂.exceptionalLocus ∧
        (I₁.comap g₁).IsEffectiveCartier ∧ (I₂.comap g₂).IsEffectiveCartier ∧
        (I₁.comap g₁).radical.IsNormalCrossings k ∧ (I₂.comap g₂).radical.IsNormalCrossings k ∧
        E.IsNormalCrossings k ∧
        (E.support : Set W) = g₁.exceptionalLocus ∪ g₂.exceptionalLocus ∧
        (((I₁.comap g₁) * (I₂.comap g₂) * E).radical).IsNormalCrossings k := by
  obtain ⟨W, _, g₁, _, g₂, _, E, hsm, hd₁, hd₂, hcomm, hc₁, hc₂, hnc₁, hnc₂, hE, hEsupp,
    hcomb, -⟩ := exists_common_logResolution_core k f₁ f₂ I₁ I₂ hI₁ hI₂
  have : IsIntegral W := IsDesingularization.isIntegral_source g₁
  have : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian (W ↘ Spec (.of k))
  exact ⟨W, inferInstance, inferInstance, g₁, inferInstance, g₂, inferInstance, E, hsm, hd₁, hd₂,
    hcomm, hasPureCodimensionOne_exceptionalLocus g₁, hasPureCodimensionOne_exceptionalLocus g₂,
    hc₁, hc₂, hnc₁, hnc₂, hE, hEsupp, hcomb⟩

end CommonLogResolution

/-! ### 6. Projective Smooth Birational Roof with SNC Combined Exceptional Locus & Purity -/

section BirationalSNCRoof

/-- **Projective Smooth Birational Roof with SNC Combined Exceptional Locus and Van der Waerden
Purity**: given integral smooth projective `k`-schemes `Y₁, Y₂` over a characteristic-zero field
`k` and a `k`-isomorphism `e : U₁ ≅ U₂` between dense open subschemes `U₁ ⊆ Y₁` and `U₂ ⊆ Y₂`,
there exist an integral smooth projective `k`-scheme `W`, projective desingularizations
`ν₁ : W ⟶ Y₁` and `ν₂ : W ⟶ Y₂` over `k`, and an SNC divisor `E` on `W` over `k` such that
`ν₁ ⁻¹ᵁ U₁ = ν₂ ⁻¹ᵁ U₂`, `(ν₁ ⁻¹ᵁ U₁).ι ≫ ν₂ = (ν₁ ∣_ U₁) ≫ e.hom ≫ U₂.ι`, both `ν₁` and `ν₂`
restrict to isomorphisms over `U₁` and `U₂` with pure codimension-one exceptional loci, and
`(E.support : Set W) = ν₁.exceptionalLocus ∪ ν₂.exceptionalLocus`. -/
@[megatheorem_corollary]
theorem exists_birational_sncRoof_of_charZero (k : Type u) [Field k] [CharZero k]
    {Y₁ Y₂ : Scheme.{u}} [Scheme.Over Y₁ (Spec (.of k))] [Scheme.Over Y₂ (Spec (.of k))]
    [IsIntegral Y₁] [IsIntegral Y₂]
    [Smooth (Y₁ ↘ Spec (.of k))] [Smooth (Y₂ ↘ Spec (.of k))]
    [IsProjective (Y₁ ↘ Spec (.of k))] [IsProjective (Y₂ ↘ Spec (.of k))]
    (U₁ : Y₁.Opens) (U₂ : Y₂.Opens) (hU₁ : Dense (U₁ : Set Y₁)) (hU₂ : Dense (U₂ : Set Y₂))
    (e : U₁.toScheme ≅ U₂.toScheme) [e.hom.IsOver (Spec (.of k))] :
    ∃ (W : Scheme.{u}) (_ : W.Over (Spec (.of k))) (_ : IsIntegral W)
      (ν₁ : W ⟶ Y₁) (_ : ν₁.IsOver (Spec (.of k)))
      (ν₂ : W ⟶ Y₂) (_ : ν₂.IsOver (Spec (.of k))) (E : W.IdealSheafData),
      Smooth (W ↘ Spec (.of k)) ∧ IsProjective (W ↘ Spec (.of k)) ∧
        IsProjective ν₁ ∧ IsProjective ν₂ ∧
        IsDesingularization ν₁ ∧ IsDesingularization ν₂ ∧
        IsIso (ν₁ ∣_ U₁) ∧ IsIso (ν₂ ∣_ U₂) ∧
        ν₁ ⁻¹ᵁ U₁ = ν₂ ⁻¹ᵁ U₂ ∧
        (ν₁ ⁻¹ᵁ U₁).ι ≫ ν₂ = (ν₁ ∣_ U₁) ≫ e.hom ≫ U₂.ι ∧
        HasPureCodimensionOne ν₁.exceptionalLocus ∧
        HasPureCodimensionOne ν₂.exceptionalLocus ∧
        E.IsNormalCrossings k ∧
        (E.support : Set W) = ν₁.exceptionalLocus ∪ ν₂.exceptionalLocus := by
  have : IsProper (Y₁ ↘ Spec (.of k)) := isProper_of_isProjective (Y₁ ↘ Spec (.of k))
  have : IsProper (Y₂ ↘ Spec (.of k)) := isProper_of_isProjective (Y₂ ↘ Spec (.of k))
  have : IsRegular Y₁ := IsRegular.of_smooth (Y₁ ↘ Spec (.of k))
  have : IsRegular Y₂ := IsRegular.of_smooth (Y₂ ↘ Spec (.of k))
  let P := pullback (Y₁ ↘ Spec (.of k)) (Y₂ ↘ Spec (.of k))
  let γ : U₁.toScheme ⟶ P := pullback.lift U₁.ι (e.hom ≫ U₂.ι) (by
    rw [Category.assoc, CategoryTheory.comp_over, CategoryTheory.comp_over,
      CategoryTheory.comp_over])
  have : QuasiCompact γ := quasiCompact_of_opens_of_field k U₁ γ
  have : IsReduced U₁.toScheme := isReduced_of_isOpenImmersion U₁.ι
  have : IsReduced γ.image := Scheme.Hom.isReduced_image γ
  let pr₁ : γ.image ⟶ Y₁ := γ.imageι ≫ pullback.fst (Y₁ ↘ Spec (.of k)) (Y₂ ↘ Spec (.of k))
  let pr₂ : γ.image ⟶ Y₂ := γ.imageι ≫ pullback.snd (Y₁ ↘ Spec (.of k)) (Y₂ ↘ Spec (.of k))
  have : IsProper pr₁ := inferInstance; have : IsProper pr₂ := inferInstance
  let _ : γ.image.Over (Spec (.of k)) := ⟨pr₁ ≫ (Y₁ ↘ Spec (.of k))⟩
  have : pr₁.IsOver (Spec (.of k)) := ⟨rfl⟩
  have : pr₂.IsOver (Spec (.of k)) := ⟨by
    change pr₂ ≫ (Y₂ ↘ Spec (.of k)) = pr₁ ≫ (Y₁ ↘ Spec (.of k))
    dsimp only [pr₁, pr₂]; rw [Category.assoc, Category.assoc, pullback.condition]⟩
  have : IsProjective (γ.image ↘ Spec (.of k)) := by
    change IsProjective ((γ.imageι ≫ pullback.fst (Y₁ ↘ Spec (.of k)) (Y₂ ↘ Spec (.of k))) ≫ _)
    rw [Category.assoc]; have := IsProjective.pullback_spec (R := k) (X := Y₁) (Z := Y₂)
    exact IsProjective.comp_closedImmersion γ.imageι _
  have : IsProper (γ.image ↘ Spec (.of k)) := isProper_of_isProjective (γ.image ↘ Spec (.of k))
  have hγ_fst : γ ≫ pullback.fst (Y₁ ↘ Spec (.of k)) (Y₂ ↘ Spec (.of k)) =
      (Iso.refl U₁.toScheme).hom ≫ U₁.ι := by simp [γ]
  have hγ_snd : γ ≫ pullback.snd (Y₁ ↘ Spec (.of k)) (Y₂ ↘ Spec (.of k)) = e.hom ≫ U₂.ι := by
    simp [γ]
  obtain ⟨h₁, h₁_ι, h₁_res⟩ := exists_iso_preimage_imageι_comp
    (pullback.fst (Y₁ ↘ Spec (.of k)) (Y₂ ↘ Spec (.of k))) U₁ γ (Iso.refl U₁.toScheme) hγ_fst
  obtain ⟨hpr₁_iso, hpr₁_range, hpr₁_dense⟩ := isIso_morphismRestrict_and_range_of_iso
    (pullback.fst (Y₁ ↘ Spec (.of k)) (Y₂ ↘ Spec (.of k))) U₁ γ (Iso.refl U₁.toScheme) hγ_fst
  obtain ⟨hpr₂_iso, hpr₂_range, hpr₂_dense⟩ := isIso_morphismRestrict_and_range_of_iso
    (pullback.snd (Y₁ ↘ Spec (.of k)) (Y₂ ↘ Spec (.of k))) U₂ γ e hγ_snd
  have : IsModification pr₁ := { exists_isIso_morphismRestrict := ⟨U₁, hU₁, hpr₁_dense, hpr₁_iso⟩ }
  have : IsModification pr₂ := { exists_isIso_morphismRestrict := ⟨U₂, hU₂, hpr₂_dense, hpr₂_iso⟩ }
  have hpre_eq : pr₁ ⁻¹ᵁ U₁ = pr₂ ⁻¹ᵁ U₂ := SetLike.coe_injective (hpr₁_range.trans hpr₂_range.symm)
  have hpr_eq : (pr₁ ⁻¹ᵁ U₁).ι ≫ pr₂ = (pr₁ ∣_ U₁) ≫ e.hom ≫ U₂.ι := by
    dsimp only [pr₁, pr₂]
    rw [← cancel_epi h₁.hom, ← Category.assoc, h₁_ι, ← Category.assoc, γ.toImage_imageι,
      pullback.lift_snd, ← Category.assoc, h₁_res, Iso.refl_hom, Category.id_comp]
  let K₁ : γ.image.IdealSheafData :=
    Scheme.IdealSheafData.vanishingIdeal ⟨pr₁.exceptionalLocus, pr₁.isClosed_exceptionalLocus⟩
  let K₂ : γ.image.IdealSheafData :=
    Scheme.IdealSheafData.vanishingIdeal ⟨pr₂.exceptionalLocus, pr₂.isClosed_exceptionalLocus⟩
  obtain ⟨W, _, g, _, n, Eg, hg_log, hg_tower, hEg_nc, hcomb_nc, hEg_supp⟩ :=
    hironaka_logResolution k γ.image (K₁ * K₂) (dense_support_compl_mul
      (dense_support_compl_vanishingIdeal_exceptionalLocus pr₁)
      (dense_support_compl_vanishingIdeal_exceptionalLocus pr₂))
  let ν₁ : W ⟶ Y₁ := g ≫ pr₁; let ν₂ : W ⟶ Y₂ := g ≫ pr₂
  let E : W.IdealSheafData := (((K₁ * K₂).comap g) * Eg).radical
  have hW_proj : IsProjective (W ↘ Spec (.of k)) := hg_tower.isProjective_over (R := k)
  have hν₁_desing : IsDesingularization ν₁ := IsDesingularization.comp g pr₁
  have hν₂_desing : IsDesingularization ν₂ := IsDesingularization.comp g pr₂
  have : IsIntegral W := IsDesingularization.isIntegral_source ν₁
  have : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian (W ↘ Spec (.of k))
  have hν_pre : ν₁ ⁻¹ᵁ U₁ = ν₂ ⁻¹ᵁ U₂ := by
    change g ⁻¹ᵁ (pr₁ ⁻¹ᵁ U₁) = g ⁻¹ᵁ (pr₂ ⁻¹ᵁ U₂); rw [hpre_eq]
  have hν_eq : (ν₁ ⁻¹ᵁ U₁).ι ≫ ν₂ = (ν₁ ∣_ U₁) ≫ e.hom ≫ U₂.ι := by
    change (g ⁻¹ᵁ (pr₁ ⁻¹ᵁ U₁)).ι ≫ (g ≫ pr₂) = ((g ≫ pr₁) ∣_ U₁) ≫ e.hom ≫ U₂.ι
    rw [← Category.assoc, ← morphismRestrict_ι, Category.assoc, hpr_eq, ← Category.assoc,
      ← morphismRestrict_comp]; rfl
  have hU₁_sub : (pr₁ ⁻¹ᵁ U₁ : Set γ.image) ⊆
      γ.image.regularLocus ∩ ((K₁ * K₂).support : Set γ.image)ᶜ := by
    intro z hz
    refine ⟨preimage_subset_regularLocus_of_isIso_morphismRestrict pr₁ U₁
      (by rw [Y₁.regularLocus_eq_univ]; exact Set.subset_univ _) hz, ?_⟩
    rw [Scheme.IdealSheafData.support_mul, Closeds.coe_sup, Set.mem_compl_iff, Set.mem_union]
    rintro (hz₁ | hz₂)
    · simp only [K₁, Scheme.IdealSheafData.coe_support_vanishingIdeal, Closeds.coe_mk,
        Scheme.Hom.mem_exceptionalLocus_iff] at hz₁
      exact hz₁ (pr₁.le_maxIsoOpen_iff.mpr hpr₁_iso hz)
    · simp only [K₂, Scheme.IdealSheafData.coe_support_vanishingIdeal, Closeds.coe_mk,
        Scheme.Hom.mem_exceptionalLocus_iff] at hz₂
      have hz' : z ∈ pr₂ ⁻¹ᵁ U₂ := hpre_eq ▸ hz
      exact hz₂ (pr₂.le_maxIsoOpen_iff.mpr hpr₂_iso hz')
  have hgU₁ :=
    hg_log.isIso_morphismRestrict_of_subset_regularLocus_diff_support (pr₁ ⁻¹ᵁ U₁) hU₁_sub
  have hgU₂ : IsIso (g ∣_ pr₂ ⁻¹ᵁ U₂) := hpre_eq ▸ hgU₁
  have hν₁U₁ : IsIso (ν₁ ∣_ U₁) := by
    change IsIso ((g ≫ pr₁) ∣_ U₁); rw [morphismRestrict_comp]
    exact IsIso.comp_isIso' hgU₁ hpr₁_iso
  have hν₂U₂ : IsIso (ν₂ ∣_ U₂) := by
    change IsIso ((g ≫ pr₂) ∣_ U₂); rw [morphismRestrict_comp]
    exact IsIso.comp_isIso' hgU₂ hpr₂_iso
  have hE_supp : (E.support : Set W) = ν₁.exceptionalLocus ∪ ν₂.exceptionalLocus := by
    dsimp only [E, K₁, K₂, ν₁, ν₂]
    rw [Scheme.Hom.exceptionalLocus_comp_of_isReduced g pr₁,
      Scheme.Hom.exceptionalLocus_comp_of_isReduced g pr₂,
      Scheme.IdealSheafData.support_radical, Scheme.IdealSheafData.support_mul,
      Scheme.IdealSheafData.comap_mul, Scheme.IdealSheafData.support_mul,
      Closeds.coe_sup, Closeds.coe_sup, Scheme.IdealSheafData.support_comap,
      Scheme.IdealSheafData.support_comap, Closeds.coe_preimage, Closeds.coe_preimage,
      Scheme.IdealSheafData.coe_support_vanishingIdeal,
      Scheme.IdealSheafData.coe_support_vanishingIdeal, Closeds.coe_mk, Closeds.coe_mk, hEg_supp]
    ext w; simp only [Set.mem_union]; tauto
  exact ⟨W, inferInstance, inferInstance, ν₁, inferInstance, ν₂, inferInstance, E,
    hEg_nc.smooth_over, hW_proj, IsProjective.of_comp_spec (R := k) ν₁,
    IsProjective.of_comp_spec (R := k) ν₂, hν₁_desing, hν₂_desing, hν₁U₁, hν₂U₂,
    hν_pre, hν_eq, hasPureCodimensionOne_exceptionalLocus_of_isRegular ν₁,
    hasPureCodimensionOne_exceptionalLocus_of_isRegular ν₂, hcomb_nc, hE_supp⟩

end BirationalSNCRoof

end AlgebraicGeometry
