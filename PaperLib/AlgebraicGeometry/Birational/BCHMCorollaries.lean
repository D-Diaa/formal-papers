module

public import PaperLib.AlgebraicGeometry.MinimalModelProgram.RelativePositivity
public import PaperLib.AlgebraicGeometry.MinimalModelProgram.SectionRingInvariance
public import PaperLib.AlgebraicGeometry.MinimalModelProgram.Singularities
import PaperLib.AlgebraicGeometry.MinimalModelProgram.BirationalRoof
import PaperLib.AlgebraicGeometry.Morphisms.Projective
import PaperLib.AlgebraicGeometry.Picard.Ample
import TauCeti.AlgebraicGeometry.IdealSheaf.Section
import PaperLib.Meta.Megatheorem

/-!
# BCHM Small $\mathbb{Q}$-Factorializations, Pluricanonical Transfers, and Base/Sharpness Witnesses

Characteristic-zero `@[megatheorem_corollary]` consequences of Birkar–Cascini–Hacon–McKernan
(2010), building on `BCHM`, `Singularities`, `SectionRingInvariance`, and `RelativePositivity`:

- **Small $\mathbb{Q}$-factorialization (`@[megatheorem_corollary]`)**:
  - `bchm_exists_small_qFactorialization` (BCHM 2010, Cor. 1.4.3): deduced from the relative BCHM
    minimal model pillar `bchm_exists_relLogMinimalModel` applied to $\pi = \mathrm{id}_X : X \to X$
    (over which every $\mathbb{R}$-Cartier divisor is relatively $\mathbb{R}$-ample, hence
    relatively $\mathbb{R}$-big and relatively $\mathbb{R}$-pseudo-effective).
- **Standard `@[megatheorem_corollary]` consequences**:
  - Section ring invariance + finite generation transfers on log minimal models, log canonical
    models, common-roof modifications, and small $\mathbb{Q}$-factorializations
    (`bchm_models_sectionRing_algEquiv`, `bchm_pluricanonicalRing_invariance_of_common_roof`).
- **Base cases and sharpness witnesses (under standard Lean axioms)**:
  - Mori fiber space and small $\mathbb{Q}$-factorialization base cases on $\mathbb{P}^1_k$,
    non-pseudo-effectivity sharpness for Mori fiber spaces on $\mathrm{Spec}\,k$, and
    klt-sharpness for small $\mathbb{Q}$-factorialization on $(\mathbb{P}^1_k, [\infty])$.

## Main results

- `PaperLib.AlgebraicGeometry.Birational.bchm_exists_small_qFactorialization`: BCHM Cor. 1.4.3
  proved as an `@[megatheorem_corollary]` from `bchm_exists_relLogMinimalModel`.
- `PaperLib.AlgebraicGeometry.Birational.bchm_models_sectionRing_algEquiv`,
  `PaperLib.AlgebraicGeometry.Birational.bchm_pluricanonicalRing_invariance_of_common_roof`:
  `@[megatheorem_corollary]` section ring invariance and finite generation transfers.
- `PaperLib.AlgebraicGeometry.Birational.bchm_moriFiberSpace_baseCase_projectiveLine`,
  `PaperLib.AlgebraicGeometry.Birational.bchm_small_qFactorialization_baseCase_projectiveLine`,
  `PaperLib.AlgebraicGeometry.Birational.bchm_exists_small_qFactorialization_projectiveLine`,
  `PaperLib.AlgebraicGeometry.Birational.bchm_moriFiberSpace_sharpness_spec`,
  `PaperLib.AlgebraicGeometry.Birational`
  `.bchm_small_qFactorialization_sharpness_not_klt_projectiveLine`:
  base cases and hypothesis-sharpness counterexamples under standard Lean axioms.

## References

- C. Birkar, P. Cascini, C. D. Hacon, and J. McKernan, *Existence of minimal models for varieties
  of log general type*, J. Amer. Math. Soc. **23** (2010), no. 2, 405–468,
  `DOI: 10.1090/s0894-0347-09-00649-3`.
- J. Kollár and S. Mori, *Birational Geometry of Algebraic Varieties*, Cambridge Tracts in
  Mathematics **134**, Cambridge University Press, 1998, `DOI: 10.1017/cbo9780511662560`.
-/

public section

open AlgebraicGeometry TauCeti.AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace PaperLib.AlgebraicGeometry.Birational

noncomputable section

/-! ### Part 1: Small $\mathbb{Q}$-Factorializations from Relative BCHM -/

section SmallQFactorialization

private lemma isRAmple_of_isRCartier_of_isAffine {V : Scheme.{u}}
    [IsIntegral V] [IsNoetherian V] [IsAffine V]
    {D : SchemeRealWeilDivisor V} (hD : D.IsRCartier) : D.IsRAmple := by
  have hamp_cls : ∀ a : LineBundleClass V, a.IsAmple := fun a ↦ by
    obtain ⟨M, rfl⟩ := LineBundleClass.mk_surjective a
    obtain ⟨N, _, hgg⟩ := LineBundleClass.isAmple_one.exists_forall_ge_isGloballyGenerated M
    have hM_gg : M.IsGloballyGenerated := (hgg N le_rfl M (by simp)).1
    simpa using LineBundleClass.isAmple_one.mul_of_isGloballyGenerated hM_gg
  obtain ⟨C, rfl⟩ := hD
  induction C using TensorProduct.inductionOn with
  | tmul r A =>
    rw [Scheme.RealCartierDivisor.toSchemeRealWeilDivisor_tmul]
    let t : ℝ := |r| + 1
    have ht : 0 < t := by positivity
    have htr : 0 < t - r := by have := le_abs_self r; linarith
    have hneg : WeilDivisor.toRealWeilDivisor (-A).toWeilDivisor =
        -WeilDivisor.toRealWeilDivisor A.toWeilDivisor := by
      rw [← Scheme.CartierDivisor.toWeilDivisorHom_apply, map_neg, map_neg,
        Scheme.CartierDivisor.toWeilDivisorHom_apply]
    have hsplit : r • WeilDivisor.toRealWeilDivisor A.toWeilDivisor =
        t • WeilDivisor.toRealWeilDivisor A.toWeilDivisor +
        (t - r) • WeilDivisor.toRealWeilDivisor (-A).toWeilDivisor := by
      rw [hneg, smul_neg, sub_smul]; abel
    rw [hsplit]
    exact ((SchemeRealWeilDivisor.isRAmple_of_isAmple (hamp_cls _)).smul ht).add
      ((SchemeRealWeilDivisor.isRAmple_of_isAmple (hamp_cls _)).smul htr)
  | add C₁ C₂ h₁ h₂ => rw [map_add]; exact h₁.add h₂

private lemma isRelRAmple_id_of_isRCartier {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
    {D : SchemeRealWeilDivisor X} (hD : D.IsRCartier) :
    SchemeRealWeilDivisor.IsRelRAmple (𝟙 X) D := by
  refine ⟨hD, fun x ↦ ?_⟩
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  refine ⟨U, hxU, hU, ?_⟩
  intro _
  have hpre : (𝟙 X) ⁻¹ᵁ U = U := by ext; rfl
  have : IsAffine ((𝟙 X) ⁻¹ᵁ U).toScheme := hpre ▸ hU
  exact isRAmple_of_isRCartier_of_isAffine (SchemeRealWeilDivisor.restrict_isRCartier _ hD)

/-- **BCHM Existence of Small $\mathbb{Q}$-Factorializations** (Birkar–Cascini–Hacon–McKernan 2010,
*J. Amer. Math. Soc.* 23(2), 405–468, Corollary 1.4.3): let $X$ be a normal projective variety over
a field $k$ of characteristic zero, and let $(X, \Delta)$ be a klt pair. Then there exists a small
projective modification $f : Y \to X$ over $k$ from a $\mathbb{Q}$-factorial normal projective
variety $Y$, with compatible canonical divisor $K_Y$ and strict-transform boundary $\Delta_Y$,
such that $(Y, \Delta_Y)$ is klt and crepant: $K_Y + \Delta_Y = f^*(K_X + \Delta)$. -/
@[megatheorem_corollary]
theorem bchm_exists_small_qFactorialization (k : Type u) [Field k] [CharZero k]
    (X : Scheme.{u}) [X.Over (Spec (.of k))] [IsIntegral X] [IsNormalScheme X] [IsNoetherian X]
    [X.IsProjectiveOver k] (K_X : SchemeWeilDivisor X) (Δ : SchemeRealWeilDivisor X)
    (hklt : SchemeWeilDivisor.IsKlt k K_X Δ) :
    ∃ (Y : Scheme.{u}) (_ : Y.Over (Spec (.of k))) (_ : IsIntegral Y) (_ : IsNormalScheme Y)
      (_ : IsNoetherian Y) (_ : Y.IsProjectiveOver k) (f : Y ⟶ X) (_ : f.IsOver (Spec (.of k)))
      (_ : IsModification f) (K_Y : SchemeWeilDivisor Y) (Δ_Y : SchemeRealWeilDivisor Y),
      Scheme.IsQFactorial Y ∧
      AlgebraicGeometry.IsProjective f ∧
      (∀ y : CodimensionOnePoint Y, (y : Y) ∉ f.exceptionalLocus) ∧
      (∀ (y : CodimensionOnePoint Y) (x : CodimensionOnePoint X),
        f (y : Y) = (x : X) → K_Y y = K_X x ∧ Δ_Y y = Δ x) ∧
      WeilDivisor.toRealWeilDivisor K_Y + Δ_Y =
        SchemeRealWeilDivisor.pullbackRCartier f
          (WeilDivisor.toRealWeilDivisor K_X + Δ) (hklt.isRCartier k) ∧
      SchemeWeilDivisor.IsKlt k K_Y Δ_Y := by
  have : AlgebraicGeometry.IsProjective (𝟙 X) := AlgebraicGeometry.isProjective_id X
  have : Scheme.Hom.IsOver (𝟙 X) (Spec (.of k)) := ⟨Category.id_comp _⟩
  have hrelAmp : SchemeRealWeilDivisor.IsRelRAmple (𝟙 X)
      (WeilDivisor.toRealWeilDivisor K_X + Δ) :=
    isRelRAmple_id_of_isRCartier (hklt.isRCartier k)
  have hrelBig : SchemeRealWeilDivisor.IsRelRBig (𝟙 X)
      (WeilDivisor.toRealWeilDivisor K_X + Δ) := hrelAmp.isRelRBig
  obtain ⟨Y, hOY, hIY, hNY, hNoY, hSY, hPY, f, hf_over, hf_proj, φ, hBir, hφ_over, hφ, K_Y,
    hrelMM, hklt_Y, -⟩ := bchm_exists_relLogMinimalModel k X X (𝟙 X) K_X Δ hklt
      hrelBig.isRelRPseudoEffective (.inr hrelBig)
  have : AlgebraicGeometry.IsProjective (X ↘ Spec (.of k)) :=
    (Scheme.isProjectiveOver_iff_isProjective k X).mp inferInstance
  have : X.IsSeparated := Scheme.IsSeparated.of_isSeparated (X ↘ Spec (.of k))
  let e := φ.partialIso
  have he_over : e.IsOver (𝟙 X) f :=
    @Scheme.RationalMap.isOver_of_toRationalMap_eq X Y X
      ⟨𝟙 X⟩ ⟨f⟩ _ _ φ hφ_over e φ.toRationalMap_partialIso
  have he_eq : e.iso.hom ≫ e.target.ι ≫ f = e.source.ι := by
    simpa [Scheme.PartialIso.IsOver, Category.assoc] using he_over
  have hrange : Set.range (e.iso.hom ≫ e.target.ι) ⊆ Set.range (f ⁻¹ᵁ e.source).ι := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    change f ((e.iso.hom ≫ e.target.ι) x) ∈ e.source
    have hpt : f ((e.iso.hom ≫ e.target.ι) x) = e.source.ι x :=
      congrArg (fun g : e.source.toScheme ⟶ X ↦ g x) he_eq
    rw [hpt]; exact x.2
  let s : e.source.toScheme ⟶ (f ⁻¹ᵁ e.source).toScheme :=
    IsOpenImmersion.lift (f ⁻¹ᵁ e.source).ι (e.iso.hom ≫ e.target.ι) hrange
  have hs_ι : s ≫ (f ⁻¹ᵁ e.source).ι = e.iso.hom ≫ e.target.ι :=
    IsOpenImmersion.lift_fac (f ⁻¹ᵁ e.source).ι (e.iso.hom ≫ e.target.ι) hrange
  have hs_comp : s ≫ (f ∣_ e.source) = 𝟙 e.source.toScheme := by
    rw [← cancel_mono e.source.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, hs_ι,
      Category.assoc, he_eq, Category.id_comp]
  have : IsOpenImmersion (s ≫ (f ⁻¹ᵁ e.source).ι) := by rw [hs_ι]; infer_instance
  have : IsOpenImmersion s := IsOpenImmersion.of_comp s (f ⁻¹ᵁ e.source).ι
  have : IsClosedImmersion s := s.isClosedImmersion_of_comp_eq_id hs_comp
  have hne_src : Nonempty e.source.toScheme := e.dense_source.nonempty.to_subtype
  have hne_pre : Nonempty (f ⁻¹ᵁ e.source).toScheme := ⟨s hne_src.some⟩
  have : IsIntegral (f ⁻¹ᵁ e.source).toScheme := inferInstance
  have hs_univ : Set.range s = Set.univ :=
    isClopen_iff.mp ⟨s.isClosedEmbedding.isClosed_range, s.isOpenEmbedding.isOpen_range⟩
      |>.resolve_left (Set.range_nonempty s).ne_empty
  have : IsIso s :=
    isIso_of_isOpenImmersion_of_opensRange_eq_top s (Opens.ext hs_univ)
  have : IsIso (f ∣_ e.source) := by
    have hinv : f ∣_ e.source = inv s := by
      rw [← Category.id_comp (f ∣_ e.source), ← IsIso.inv_hom_id s, Category.assoc, hs_comp,
        Category.comp_id]
    rw [hinv]; infer_instance
  have hdY : Dense ((f ⁻¹ᵁ e.source : Y.Opens) : Set Y) :=
    (f ⁻¹ᵁ e.source).isOpen.dense ⟨(f ⁻¹ᵁ e.source).ι hne_pre.some, hne_pre.some.2⟩
  have : IsBirational f := ⟨⟨e.source, e.dense_source, hdY, inferInstance⟩⟩
  have : IsModification f := IsBirational.isModification f
  have hcomp_id : φ.comp f.toRationalMap = Scheme.RationalMap.id X := by
    rw [Scheme.RationalMap.comp_toRationalMap, ← φ.toRationalMap_partialIso,
      Scheme.PartialIso.toRationalMap, ← Scheme.RationalMap.compHom_toRationalMap]
    exact Scheme.PartialMap.toRationalMap_eq_iff.mpr
      ⟨e.source, e.dense_source, le_rfl, le_top, by
        simp only [Scheme.PartialMap.restrict, Scheme.PartialMap.compHom,
          Scheme.PartialIso.toPartialMap, Scheme.PartialMap.id, Category.assoc]
        change X.homOfLE le_rfl ≫ e.iso.hom ≫ e.target.ι ≫ f =
          X.homOfLE le_top ≫ (⊤ : X.Opens).ι
        rw [he_eq, X.homOfLE_ι le_rfl, X.homOfLE_ι le_top]⟩
  let hf_bc := isBirationalContraction_toRationalMap_of_isModification f
  have hcodim_inv : ∀ y : CodimensionOnePoint Y, hf_bc.codimOneMap (hφ.codimOneMap y) = y := by
    intro y
    refine hφ.codimOneMap_injective ?_
    have h1 := codimOneMap_comp hφ hf_bc (hφ.codimOneMap y)
    have h2 : (isBirationalContraction_comp hφ hf_bc).codimOneMap (hφ.codimOneMap y) =
        hφ.codimOneMap y := by
      have hspec := (isBirationalContraction_comp hφ hf_bc).codimOneMap_spec (hφ.codimOneMap y)
      have hff : Scheme.RationalMap.functionFieldRingEquiv (φ.comp f.toRationalMap) =
          RingEquiv.refl X.functionField := by
        have hcongr : ∀ {ψ₁ ψ₂ : X ⤏ X} [ψ₁.IsBirational] [ψ₂.IsBirational], ψ₁ = ψ₂ →
            Scheme.RationalMap.functionFieldRingEquiv ψ₁ =
              Scheme.RationalMap.functionFieldRingEquiv ψ₂ := by rintro _ _ _ _ rfl; rfl
        exact (hcongr hcomp_id).trans Scheme.RationalMap.functionFieldRingEquiv_id
      rw [hff] at hspec
      refine CodimensionOnePoint.valuationSubring_injective ?_
      rw [← hspec]; ext q; rfl
    exact h1.symm.trans h2
  have hsmall : ∀ y : CodimensionOnePoint Y, (y : Y) ∉ f.exceptionalLocus := fun y ↦ by
    have h := (codimOneMap_toRationalMap_of_isModification f (hφ.codimOneMap y)).1
    rwa [hcodim_inv y] at h
  have hf_map : ∀ y : CodimensionOnePoint Y, f (y : Y) = (hφ.codimOneMap y : X) := fun y ↦ by
    have h := (codimOneMap_toRationalMap_of_isModification f (hφ.codimOneMap y)).2
    rwa [hcodim_inv y] at h
  let Δ_Y := SchemeRealWeilDivisor.birationalPushforward φ hφ Δ
  obtain ⟨_, _, _, _, hQF, hφ', hKY_eq, -, -⟩ :=
    (isRelLogMinimalModel_iff k _ _ _ _ _ _).mp hrelMM
  have hagree : ∀ (y : CodimensionOnePoint Y) (x : CodimensionOnePoint X),
      f (y : Y) = (x : X) → K_Y y = K_X x ∧ Δ_Y y = Δ x := fun y x hfx ↦ by
    have hx : x = hφ.codimOneMap y := Subtype.ext (hfx.symm.trans (hf_map y))
    subst hx
    exact ⟨hKY_eq y, SchemeRealWeilDivisor.birationalPushforward_apply φ hφ Δ y⟩
  have hcrep : WeilDivisor.toRealWeilDivisor K_Y + Δ_Y =
      SchemeRealWeilDivisor.pullbackRCartier f
        (WeilDivisor.toRealWeilDivisor K_X + Δ) (hklt.isRCartier k) := by
    ext y
    rw [pullbackRCartier_apply_of_notMem_exceptionalLocus f (hklt.isRCartier k) (hsmall y)
      (hf_map y)]
    simp only [Finsupp.coe_add, Pi.add_apply, WeilDivisor.toRealWeilDivisor_apply,
      SchemeRealWeilDivisor.birationalPushforward_apply, Δ_Y]
    rw [hKY_eq y]
  exact ⟨Y, hOY, hIY, hNY, hNoY, hPY, f, hf_over, inferInstance, K_Y, Δ_Y, hQF, hf_proj,
    hsmall, hagree, hcrep, hklt_Y⟩

end SmallQFactorialization

/-! ### Part 2: Standard `@[megatheorem_corollary]` Consequences -/

section Corollaries

variable (k : Type u) [Field k] [CharZero k]
  (X : Scheme.{u}) [X.Over (Spec (.of k))] [IsIntegral X] [IsNormalScheme X] [IsNoetherian X]
  [X.IsProjectiveOver k]

/-- **Log Minimal Models, Log Canonical Models, and Small $\mathbb{Q}$-Factorializations Preserve
Finitely Generated Canonical Rings**: combining BCHM with `SectionRingInvariance`, for any
projective klt $\mathbb{Q}$-pair $(X, \Delta)$ over a characteristic-zero field $k$, the log
canonical ring transfers as a $k$-algebra isomorphism of finitely generated $k$-algebras to any
BCHM log minimal model (when $K_X + \Delta$ is $\mathbb{R}$-pseudo-effective and either $\Delta$
is big or $K_X + \Delta$ is $\mathbb{R}$-big), log canonical model (when $K_X + \Delta$ is
$\mathbb{R}$-big), and small $\mathbb{Q}$-factorialization. -/
@[megatheorem_corollary]
theorem bchm_models_sectionRing_algEquiv (K_X : SchemeWeilDivisor X)
    (Δ : SchemeRatWeilDivisor X)
    (hklt : SchemeWeilDivisor.IsKlt k K_X (RatWeilDivisor.toRealWeilDivisor Δ)) :
    (SchemeRealWeilDivisor.IsRPseudoEffective
        (WeilDivisor.toRealWeilDivisor K_X + RatWeilDivisor.toRealWeilDivisor Δ) →
      (SchemeRealWeilDivisor.IsBigWeilDivisor (RatWeilDivisor.toRealWeilDivisor Δ) ∨
        SchemeRealWeilDivisor.IsRBig
          (WeilDivisor.toRealWeilDivisor K_X + RatWeilDivisor.toRealWeilDivisor Δ)) →
      ∃ (Y : Scheme.{u}) (_ : Y.Over (Spec (.of k))) (_ : IsIntegral Y) (_ : IsNormalScheme Y)
        (_ : IsNoetherian Y) (_ : Y.IsSeparated) (_ : Y.IsProjectiveOver k) (φ : X ⤏ Y)
        (_ : φ.IsBirational) (_ : φ.IsOver (X ↘ Spec (.of k)) (Y ↘ Spec (.of k)))
        (hφ : Scheme.RationalMap.IsBirationalContraction φ) (K_Y : SchemeWeilDivisor Y),
        SchemeWeilDivisor.IsLogMinimalModel k K_X (RatWeilDivisor.toRealWeilDivisor Δ) φ K_Y ∧
        Nonempty (divisorSectionRing k
          (WeilDivisor.toRealWeilDivisor K_X + RatWeilDivisor.toRealWeilDivisor Δ) ≃ₐ[k]
          divisorSectionRing k (WeilDivisor.toRealWeilDivisor K_Y +
            SchemeRealWeilDivisor.birationalPushforward φ hφ
              (RatWeilDivisor.toRealWeilDivisor Δ))) ∧
        Algebra.FiniteType k (divisorSectionRing k (WeilDivisor.toRealWeilDivisor K_Y +
          SchemeRealWeilDivisor.birationalPushforward φ hφ
            (RatWeilDivisor.toRealWeilDivisor Δ)))) ∧
    (SchemeRealWeilDivisor.IsRBig
        (WeilDivisor.toRealWeilDivisor K_X + RatWeilDivisor.toRealWeilDivisor Δ) →
      ∃ (Z : Scheme.{u}) (_ : Z.Over (Spec (.of k))) (_ : IsIntegral Z) (_ : IsNormalScheme Z)
        (_ : IsNoetherian Z) (_ : Z.IsSeparated) (_ : Z.IsProjectiveOver k) (ψ : X ⤏ Z)
        (_ : ψ.IsBirational) (_ : ψ.IsOver (X ↘ Spec (.of k)) (Z ↘ Spec (.of k)))
        (hψ : Scheme.RationalMap.IsBirationalContraction ψ) (K_Z : SchemeWeilDivisor Z),
        SchemeWeilDivisor.IsLogCanonicalModel k K_X (RatWeilDivisor.toRealWeilDivisor Δ) ψ K_Z ∧
        Nonempty (divisorSectionRing k
          (WeilDivisor.toRealWeilDivisor K_X + RatWeilDivisor.toRealWeilDivisor Δ) ≃ₐ[k]
          divisorSectionRing k (WeilDivisor.toRealWeilDivisor K_Z +
            SchemeRealWeilDivisor.birationalPushforward ψ hψ
              (RatWeilDivisor.toRealWeilDivisor Δ))) ∧
        Algebra.FiniteType k (divisorSectionRing k (WeilDivisor.toRealWeilDivisor K_Z +
          SchemeRealWeilDivisor.birationalPushforward ψ hψ
            (RatWeilDivisor.toRealWeilDivisor Δ)))) ∧
    (∃ (Y : Scheme.{u}) (_ : Y.Over (Spec (.of k))) (_ : IsIntegral Y) (_ : IsNormalScheme Y)
      (_ : IsNoetherian Y) (_ : Y.IsProjectiveOver k) (f : Y ⟶ X) (_ : f.IsOver (Spec (.of k)))
      (_ : IsModification f) (K_Y : SchemeWeilDivisor Y) (Δ_Y : SchemeRealWeilDivisor Y),
      Scheme.IsQFactorial Y ∧
      AlgebraicGeometry.IsProjective f ∧
      (∀ y : CodimensionOnePoint Y, (y : Y) ∉ f.exceptionalLocus) ∧
      SchemeWeilDivisor.IsKlt k K_Y Δ_Y ∧
      Nonempty (divisorSectionRing k
        (WeilDivisor.toRealWeilDivisor K_X + RatWeilDivisor.toRealWeilDivisor Δ) ≃ₐ[k]
        divisorSectionRing k (WeilDivisor.toRealWeilDivisor K_Y + Δ_Y)) ∧
      Algebra.FiniteType k (divisorSectionRing k (WeilDivisor.toRealWeilDivisor K_Y + Δ_Y))) := by
  have hftX := bchm_finiteType_canonicalRing k X K_X Δ hklt
  refine ⟨fun hpseff hbig ↦ ?_, fun hbig ↦ ?_, ?_⟩
  · obtain ⟨Y, hOY, hIY, hNY, hNoY, hSY, hPY, φ, hBir, hOφ, hφ, K_Y, hMM, -, -⟩ :=
      bchm_exists_logMinimalModel k X K_X (RatWeilDivisor.toRealWeilDivisor Δ) hklt hpseff hbig
    let e := divisorSectionRingAlgEquivOfLogMinimalModel k hφ hMM
    exact ⟨Y, hOY, hIY, hNY, hNoY, hSY, hPY, φ, hBir, hOφ, hφ, K_Y, hMM, ⟨e⟩,
      (finiteType_divisorSectionRing_iff_of_isLogMinimalModel k hφ hMM).mpr hftX⟩
  · obtain ⟨Z, hOZ, hIZ, hNZ, hNoZ, hSZ, hPZ, ψ, hBir, hOψ, hψ, K_Z, hLCM, -⟩ :=
      bchm_exists_logCanonicalModel k X K_X (RatWeilDivisor.toRealWeilDivisor Δ) hklt hbig
    let e := divisorSectionRingAlgEquivOfLogCanonicalModel k hψ hLCM
    exact ⟨Z, hOZ, hIZ, hNZ, hNoZ, hSZ, hPZ, ψ, hBir, hOψ, hψ, K_Z, hLCM, ⟨e⟩,
      (finiteType_divisorSectionRing_iff_of_isLogCanonicalModel k hψ hLCM).mpr hftX⟩
  · obtain ⟨Y, hOY, hIY, hNY, hNoY, hPY, f, hOf, hMod, K_Y, Δ_Y, hQF, hProj, hSmall, _, hCrep,
      hKltY⟩ :=
      bchm_exists_small_qFactorialization k X K_X (RatWeilDivisor.toRealWeilDivisor Δ) hklt
    let e₀ := divisorSectionRingPullbackAddExceptionalAlgEquiv k f
      (WeilDivisor.toRealWeilDivisor K_X + RatWeilDivisor.toRealWeilDivisor Δ) (hklt.isRCartier k)
      0 le_rfl (SchemeRealWeilDivisor.isExceptionalFor_zero f)
    let e : divisorSectionRing k
        (WeilDivisor.toRealWeilDivisor K_X + RatWeilDivisor.toRealWeilDivisor Δ) ≃ₐ[k]
        divisorSectionRing k (WeilDivisor.toRealWeilDivisor K_Y + Δ_Y) :=
      e₀.trans (Subalgebra.equivOfEq _ _
        (congrArg (divisorSectionRing k) (by rw [add_zero, hCrep])))
    exact ⟨Y, hOY, hIY, hNY, hNoY, hPY, f, hOf, hMod, K_Y, Δ_Y, hQF, hProj, hSmall, hKltY, ⟨e⟩,
      Algebra.FiniteType.equiv hftX e⟩

end Corollaries

section CommonRoofCorollaries

/-- **Birational Invariance and Finite Generation of Pluricanonical Rings Across Common Roofs**:
given two projective klt varieties $(X_1, K_1)$ and $(X_2, K_2)$ over a characteristic-zero field
$k$ dominated by a common $k$-modification $W$ with effective exceptional discrepancy divisors,
their canonical rings $R(X_1, K_1)$ and $R(X_2, K_2)$ are isomorphic finitely generated
$k$-algebras. -/
@[megatheorem_corollary]
theorem bchm_pluricanonicalRing_invariance_of_common_roof (k : Type u) [Field k] [CharZero k]
    {W X₁ X₂ : Scheme.{u}} [Scheme.Over W (Spec (.of k))] [Scheme.Over X₁ (Spec (.of k))]
    [Scheme.Over X₂ (Spec (.of k))] [IsIntegral W] [IsNormalScheme W] [IsNoetherian W]
    [IsIntegral X₁] [IsNormalScheme X₁] [IsNoetherian X₁] [Scheme.IsProjectiveOver (X := X₁) k]
    [IsIntegral X₂] [IsNormalScheme X₂] [IsNoetherian X₂] [Scheme.IsProjectiveOver (X := X₂) k]
    (p₁ : W ⟶ X₁) [Scheme.Hom.IsOver p₁ (Spec (.of k))] [IsModification p₁]
    (p₂ : W ⟶ X₂) [Scheme.Hom.IsOver p₂ (Spec (.of k))] [IsModification p₂]
    (K_W : SchemeWeilDivisor W) (K₁ : SchemeWeilDivisor X₁) (K₂ : SchemeWeilDivisor X₂)
    (hklt₁ : SchemeWeilDivisor.IsKlt k K₁ 0) (hklt₂ : SchemeWeilDivisor.IsKlt k K₂ 0)
    (hge₁ : 0 ≤ WeilDivisor.toRealWeilDivisor K_W -
      SchemeRealWeilDivisor.pullbackRCartier p₁ (WeilDivisor.toRealWeilDivisor K₁)
        (by simpa using hklt₁.isRCartier k))
    (hex₁ : SchemeRealWeilDivisor.IsExceptionalFor p₁ (WeilDivisor.toRealWeilDivisor K_W -
      SchemeRealWeilDivisor.pullbackRCartier p₁ (WeilDivisor.toRealWeilDivisor K₁)
        (by simpa using hklt₁.isRCartier k)))
    (hge₂ : 0 ≤ WeilDivisor.toRealWeilDivisor K_W -
      SchemeRealWeilDivisor.pullbackRCartier p₂ (WeilDivisor.toRealWeilDivisor K₂)
        (by simpa using hklt₂.isRCartier k))
    (hex₂ : SchemeRealWeilDivisor.IsExceptionalFor p₂ (WeilDivisor.toRealWeilDivisor K_W -
      SchemeRealWeilDivisor.pullbackRCartier p₂ (WeilDivisor.toRealWeilDivisor K₂)
        (by simpa using hklt₂.isRCartier k))) :
    Nonempty (divisorSectionRing k (WeilDivisor.toRealWeilDivisor K₁) ≃ₐ[k]
      divisorSectionRing k (WeilDivisor.toRealWeilDivisor K₂)) ∧
    Algebra.FiniteType k (divisorSectionRing k (WeilDivisor.toRealWeilDivisor K₁)) ∧
    Algebra.FiniteType k (divisorSectionRing k (WeilDivisor.toRealWeilDivisor K₂)) := by
  have hRC₁ : SchemeRealWeilDivisor.IsRCartier (WeilDivisor.toRealWeilDivisor K₁) := by
    simpa using hklt₁.isRCartier k
  have hRC₂ : SchemeRealWeilDivisor.IsRCartier (WeilDivisor.toRealWeilDivisor K₂) := by
    simpa using hklt₂.isRCartier k
  exact ⟨⟨divisorSectionRingAlgEquivOfCommonRoof k p₁ p₂ K_W K₁ K₂
      hRC₁ hRC₂ hge₁ hex₁ hge₂ hex₂⟩,
    bchm_finiteType_canonicalRing_zero k X₁ K₁ hklt₁,
    bchm_finiteType_canonicalRing_zero k X₂ K₂ hklt₂⟩

end CommonRoofCorollaries

/-! ### Part 3: Base Cases and Sharpness Counterexamples (under standard Lean axioms) -/

section BaseCasesAndSharpness

/-- **Base Case (under standard Lean axioms) for BCHM Mori Fiber Spaces**: on
$\mathbb{P}^1_{\mathbb{Q}}$,
$(\mathbb{P}^1_{\mathbb{Q}}, 0)$ is klt, $K_{\mathbb{P}^1_{\mathbb{Q}}}$ is not
$\mathbb{R}$-pseudo-effective, and $\mathrm{id}_{\mathbb{P}^1_{\mathbb{Q}}}$ together with
$\mathbb{P}^1_{\mathbb{Q}} \to \mathrm{Spec}\,\mathbb{Q}$ realizes a klt Mori fiber space. -/
theorem bchm_moriFiberSpace_baseCase_projectiveLine :
    SchemeWeilDivisor.IsKlt ℚ (projectiveLineCanonicalDivisor ℚ) 0 ∧
      ¬ SchemeRealWeilDivisor.IsRPseudoEffective
        (WeilDivisor.toRealWeilDivisor (projectiveLineCanonicalDivisor ℚ) + 0) ∧
      SchemeWeilDivisor.IsMoriFiberSpace ℚ (projectiveLineCanonicalDivisor ℚ) 0
        (projectiveLine ℚ ↘ Spec (.of ℚ)) := by
  refine ⟨(isTerminal_projectiveLine ℚ).isKlt ℚ, ?_, isMoriFiberSpace_projectiveLine ℚ⟩
  simpa using (bchm_sharpness_not_isRPseudoEffective_projectiveLine_rat).2.1

/-- **Base Case (under standard Lean axioms) for Small $\mathbb{Q}$-Factorialization**: on
$\mathbb{P}^1_k$ over any
field $k$, the identity morphism $\mathrm{id}_{\mathbb{P}^1_k}$ is a small projective crepant
$\mathbb{Q}$-factorialization of $(\mathbb{P}^1_k, 0)$. -/
theorem bchm_small_qFactorialization_baseCase_projectiveLine (k : Type u) [Field k] :
    let f : projectiveLine k ⟶ projectiveLine k := 𝟙 (projectiveLine k)
    let hklt : SchemeWeilDivisor.IsKlt k (projectiveLineCanonicalDivisor k) 0 :=
      (isTerminal_projectiveLine k).isKlt k
    Scheme.IsQFactorial (projectiveLine k) ∧
      AlgebraicGeometry.IsProjective f ∧
      (∀ y : CodimensionOnePoint (projectiveLine k), (y : projectiveLine k) ∉ f.exceptionalLocus) ∧
      WeilDivisor.toRealWeilDivisor (projectiveLineCanonicalDivisor k) + 0 =
        SchemeRealWeilDivisor.pullbackRCartier f
          (WeilDivisor.toRealWeilDivisor (projectiveLineCanonicalDivisor k) + 0)
          (hklt.isRCartier k) := by
  intro f hklt
  refine ⟨isQFactorial_projectiveLine k, AlgebraicGeometry.isProjective_id _, fun y hy ↦ ?_,
    (SchemeRealWeilDivisor.pullbackRCartier_id _ _).symm⟩
  rw [f.exceptionalLocus_eq_empty_of_isIso] at hy
  exact hy

/-- **Sharpness (under standard Lean axioms) of Non-Pseudo-Effectivity for Mori Fiber Spaces**
(Birkar–Cascini–Hacon–McKernan 2010, Cor. 1.3.3): on $\mathrm{Spec}\,k$ over any field $k$,
$(\mathrm{Spec}\,k, 0)$ is klt, $K = 0$ is $\mathbb{R}$-pseudo-effective, and no projective variety
$Y$ birational to $\mathrm{Spec}\,k$ over $k$ admits a Mori fiber space $q : Y \to T$. -/
theorem bchm_moriFiberSpace_sharpness_spec (k : Type u) [Field k] :
    SchemeWeilDivisor.IsKlt k (0 : SchemeWeilDivisor (Spec (.of k))) 0 ∧
      SchemeRealWeilDivisor.IsRPseudoEffective
        (WeilDivisor.toRealWeilDivisor (0 : SchemeWeilDivisor (Spec (.of k))) + 0) ∧
      ¬ ∃ (Y T : Scheme.{u}) (_ : Y.Over (Spec (.of k))) (_ : T.Over (Spec (.of k)))
          (_ : IsIntegral Y) (_ : IsNormalScheme Y) (_ : IsNoetherian Y) (_ : Y.IsSeparated)
          (_ : Y.IsProjectiveOver k) (_ : T.IsProjectiveOver k) (φ : Spec (.of k) ⤏ Y)
          (_ : φ.IsBirational) (_ : φ.IsOver (Spec (.of k) ↘ Spec (.of k)) (Y ↘ Spec (.of k)))
          (hφ : Scheme.RationalMap.IsBirationalContraction φ) (K_Y : SchemeWeilDivisor Y)
          (q : Y ⟶ T),
          SchemeWeilDivisor.IsMoriFiberSpace k K_Y
            (SchemeRealWeilDivisor.birationalPushforward φ hφ 0) q := by
  refine ⟨(bchm_baseCase_spec_self k).2.2.1,
    by simpa using (SchemeRealWeilDivisor.isRNef_zero (X := Spec (.of k))).isRPseudoEffective, ?_⟩
  rintro ⟨Y, T, hOY, hOT, hIY, hNY, hNoY, hSY, hPY, _hPT, φ, hBir, hOφ, hφ, K_Y, q, hmfs⟩
  obtain ⟨g, hg, hφg⟩ := hOφ.exists_partialMap_over
  have hdom : g.domain = ⊤ := eq_top_iff.mpr fun x _ ↦ by
    obtain ⟨y, hy⟩ := g.dense_domain.nonempty
    exact Subsingleton.elim y x ▸ hy
  have : IsDominant g.hom := by
    have : g.toRationalMap.IsBirational := hφg.symm ▸ hBir
    exact (g.isDominant_toRationalMap_iff).mp inferInstance
  let eDom : Spec (.of k) ≅ g.domain :=
    (Spec (.of k)).topIso.symm ≪≫ (Spec (.of k)).isoOfEq hdom.symm
  let j : Spec (.of k) ⟶ Y := eDom.hom ≫ g.hom
  have hj_comp : j ≫ (Y ↘ Spec (.of k)) = 𝟙 (Spec (.of k)) := by
    have hg_over : g.hom ≫ (Y ↘ Spec (.of k)) = g.domain.ι ≫ (Spec (.of k) ↘ Spec (.of k)) :=
      hg.over
    have heDom_ι : eDom.hom ≫ g.domain.ι = 𝟙 (Spec (.of k)) := by
      dsimp [eDom]
      rw [Category.assoc, Scheme.isoOfEq_hom_ι]
      exact (Spec (.of k)).topIso.inv_hom_id
    have hspec : (Spec (.of k) ↘ Spec (.of k)) = 𝟙 (Spec (.of k)) := by
      change Spec.map (CommRingCat.ofHom (algebraMap k k)) = 𝟙 (Spec (.of k))
      simp [Algebra.algebraMap_self]
    rw [Category.assoc, hg_over, ← Category.assoc, heDom_ι, Category.id_comp, hspec]
  have : IsClosedImmersion j := j.isClosedImmersion_of_comp_eq_id hj_comp
  have : IsDominant j := inferInstance
  have hsurj_j : Function.Surjective j := Set.range_eq_univ.mp <| by
    rw [← j.isClosedEmbedding.isClosed_range.closure_eq, j.denseRange.closure_eq]
  have hsubY : Subsingleton Y := ⟨fun y₁ y₂ ↦ by
    obtain ⟨x₁, rfl⟩ := hsurj_j y₁; obtain ⟨x₂, rfl⟩ := hsurj_j y₂
    rw [Subsingleton.elim x₁ x₂]⟩
  have hfc := hmfs.isFiberContraction
  have hsurj_q : Function.Surjective q := q.surjective
  have hsubT : Subsingleton T := ⟨fun t₁ t₂ ↦ by
    obtain ⟨y₁, rfl⟩ := hsurj_q t₁; obtain ⟨y₂, rfl⟩ := hsurj_q t₂
    rw [Subsingleton.elim y₁ y₂]⟩
  have hinj_q : Function.Injective q := fun _ _ _ ↦ Subsingleton.elim _ _
  have hclosed_q : IsClosedMap q := fun s _ ↦
    (Set.eq_empty_or_nonempty (q '' s)).elim (fun h ↦ h ▸ isClosed_empty)
      (fun ⟨t, ht⟩ ↦ (Set.eq_univ_of_forall fun u ↦ Subsingleton.elim t u ▸ ht) ▸ isClosed_univ)
  have hbase : IsIso q.base := (TopCat.isIso_iff_isHomeomorph q.base).mpr
    (isHomeomorph_iff_continuous_isClosedMap_bijective.mpr
      ⟨q.continuous, hclosed_q, hinj_q, hsurj_q⟩)
  have : IsIso q.c := hfc.isIso_c
  have : IsIso q.toPshHom := AlgebraicGeometry.PresheafedSpace.isIso_of_components q.toPshHom
  have : IsIso q := (isIso_iff_isIso_stalkMap q).mpr
    ⟨hbase, fun y ↦ inferInstanceAs (IsIso (q.toPshHom.stalkMap y))⟩
  exact hfc.not_isBirational inferInstance

/-- **Full Existential Base Case (under standard Lean axioms) for
`bchm_exists_small_qFactorialization`**: over any field $k$, $(\mathbb{P}^1_k, 0)$ satisfies the
complete conclusion of `bchm_exists_small_qFactorialization` via $\mathrm{id}_{\mathbb{P}^1_k}$. -/
theorem bchm_exists_small_qFactorialization_projectiveLine (k : Type u) [Field k] :
    let hklt : SchemeWeilDivisor.IsKlt k (projectiveLineCanonicalDivisor k) 0 :=
      (isTerminal_projectiveLine k).isKlt k
    ∃ (Y : Scheme.{u}) (_ : Y.Over (Spec (.of k))) (_ : IsIntegral Y) (_ : IsNormalScheme Y)
      (_ : IsNoetherian Y) (_ : Y.IsProjectiveOver k) (f : Y ⟶ projectiveLine k)
      (_ : f.IsOver (Spec (.of k))) (_ : IsModification f) (K_Y : SchemeWeilDivisor Y)
      (Δ_Y : SchemeRealWeilDivisor Y),
      Scheme.IsQFactorial Y ∧
      AlgebraicGeometry.IsProjective f ∧
      (∀ y : CodimensionOnePoint Y, (y : Y) ∉ f.exceptionalLocus) ∧
      (∀ (y : CodimensionOnePoint Y) (x : CodimensionOnePoint (projectiveLine k)),
        f (y : Y) = (x : projectiveLine k) →
          K_Y y = projectiveLineCanonicalDivisor k x ∧
          Δ_Y y = (0 : SchemeRealWeilDivisor (projectiveLine k)) x) ∧
      WeilDivisor.toRealWeilDivisor K_Y + Δ_Y =
        SchemeRealWeilDivisor.pullbackRCartier f
          (WeilDivisor.toRealWeilDivisor (projectiveLineCanonicalDivisor k) + 0)
          (hklt.isRCartier k) ∧
      SchemeWeilDivisor.IsKlt k K_Y Δ_Y := by
  intro hklt
  refine ⟨projectiveLine k, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, 𝟙 (projectiveLine k), inferInstance, inferInstance,
    projectiveLineCanonicalDivisor k, 0, isQFactorial_projectiveLine k,
    AlgebraicGeometry.isProjective_id _, fun y hy ↦ ?_, fun y x h ↦ ?_,
    (SchemeRealWeilDivisor.pullbackRCartier_id _ _).symm, hklt⟩
  · rw [Scheme.Hom.exceptionalLocus_eq_empty_of_isIso (𝟙 (projectiveLine k))] at hy
    exact hy
  · exact ⟨congrArg (projectiveLineCanonicalDivisor k) (Subtype.ext h), rfl⟩

/-- **Sharpness (under standard Lean axioms) of the klt Hypothesis in
`bchm_exists_small_qFactorialization`**: over any field $k$, taking the boundary
$\Delta = [\infty]$ on $\mathbb{P}^1_k$ gives a log canonical pair $(\mathbb{P}^1_k, [\infty])$
that is not klt, and no modification $f : Y \to \mathbb{P}^1_k$ admits a klt strict-transform
boundary $\Delta_Y$ agreeing with $\Delta$ on codimension-one points mapped to $X^{(1)}$. -/
theorem bchm_small_qFactorialization_sharpness_not_klt_projectiveLine (k : Type u) [Field k] :
    let Δ : SchemeRealWeilDivisor (projectiveLine k) :=
      Finsupp.single (projectiveLineInfinityCodimOne k) (1 : ℝ)
    SchemeWeilDivisor.IsLogCanonical k (projectiveLineCanonicalDivisor k) Δ ∧
      ¬ SchemeWeilDivisor.IsKlt k (projectiveLineCanonicalDivisor k) Δ ∧
      ¬ ∃ (Y : Scheme.{u}) (_ : Y.Over (Spec (.of k))) (_ : IsIntegral Y)
          (_ : IsNormalScheme Y) (_ : IsNoetherian Y) (_ : Y.IsProjectiveOver k)
          (f : Y ⟶ projectiveLine k) (_ : IsModification f)
          (K_Y : SchemeWeilDivisor Y) (Δ_Y : SchemeRealWeilDivisor Y),
          (∀ (y : CodimensionOnePoint Y) (x : CodimensionOnePoint (projectiveLine k)),
            f (y : Y) = (x : projectiveLine k) → Δ_Y y = Δ x) ∧
          SchemeWeilDivisor.IsKlt k K_Y Δ_Y := by
  classical
  intro Δ
  have hlc : SchemeWeilDivisor.IsLogCanonical k (projectiveLineCanonicalDivisor k) Δ := by
    rw [SchemeWeilDivisor.isLogCanonical_iff]
    refine isEpsLogCanonical_projectiveLine_of_forall_le k (Finsupp.single_nonneg.mpr zero_le_one)
      fun x ↦ ?_
    by_cases hx : x = projectiveLineInfinityCodimOne k
    · subst hx; simp [Δ]
    · simp [Δ, Finsupp.single_eq_of_ne hx]
  have hnotklt : ¬ SchemeWeilDivisor.IsKlt k (projectiveLineCanonicalDivisor k) Δ :=
    SchemeWeilDivisor.not_isKlt_of_exists_coeff_ge_one k
      ⟨projectiveLineInfinityCodimOne k, by simp [Δ]⟩
  refine ⟨hlc, hnotklt, ?_⟩
  rintro ⟨Y, hOY, hIY, hNY, hNoY, hPY, f, hMod, K_Y, Δ_Y, hagree, hkltY⟩
  have : IsIso f := isIso_of_isModification_projectiveLine k f
  let y : CodimensionOnePoint Y :=
    ⟨(inv f) (projectiveLineInfinityCodimOne k : projectiveLine k),
      (coheight_eq_of_isOpenImmersion (inv f)).trans (projectiveLineInfinityCodimOne k).2⟩
  have hfy : f (y : Y) = (projectiveLineInfinityCodimOne k : projectiveLine k) := by
    change (inv f ≫ f) (projectiveLineInfinityCodimOne k : projectiveLine k) = _
    rw [IsIso.inv_hom_id]
    rfl
  have hΔy : 1 ≤ Δ_Y y := by
    rw [hagree y (projectiveLineInfinityCodimOne k) hfy]
    simp [Δ]
  exact SchemeWeilDivisor.not_isKlt_of_exists_coeff_ge_one k ⟨y, hΔy⟩ hkltY

end BaseCasesAndSharpness

end

end PaperLib.AlgebraicGeometry.Birational
