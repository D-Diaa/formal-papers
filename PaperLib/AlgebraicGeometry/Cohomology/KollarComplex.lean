module

public import PaperLib.AlgebraicGeometry.Cohomology.KollarCanonicalBridge
public import PaperLib.AlgebraicGeometry.Cohomology.KollarEnoki
public import PaperLib.AlgebraicGeometry.Cohomology.KollarProjectiveGaga
public import PaperLib.AlgebraicGeometry.Cohomology.KollarUniverse

import PaperLib.AlgebraicGeometry.Cohomology.CastelnuovoMumford
import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence

/-!
# Complex Projective Kollár Injectivity

This module closes the bridge between Enoki's analytic Kollár injectivity theorem
(`KollarEnoki.kollar_injectivity_dolbeault`), Serre GAGA for invertible sheaves on smooth
projective `ℂ`-schemes (`KollarProjectiveGaga`), and the algebraic canonical-twist comparison
(`KollarCanonicalBridge`), establishing `kollar_injectivity_complex` over `ℂ : Type 0` for all
relative dimensions `d : ℕ` and all cohomological degrees `q : ℕ`.
-/

open CategoryTheory TauCeti TauCeti.AlgebraicGeometry
open scoped ContDiff Manifold MonoidalCategory

public section

namespace AlgebraicGeometry.Kollar

private lemma subsingleton_dolbeaultBundleCohomology_zero_succ {M : Type} [TopologicalSpace M]
    [ChartedSpace (Fin 0 → ℂ) M] [IsManifold 𝓘(ℂ, Fin 0 → ℂ) ∞ M]
    (L : HolomorphicLineBundle (Fin 0 → ℂ) M) (q' : ℕ) :
    Subsingleton ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ)
      (ComplexShape.up ℕ) (q' + 1)).obj (dolbeaultBundleComplex L 0)) := by
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨za, rfl⟩ :=
    (ModuleCat.epi_iff_surjective ((dolbeaultBundleComplex L 0).homologyπ (q' + 1))).mp
      inferInstance a
  obtain ⟨zb, rfl⟩ :=
    (ModuleCat.epi_iff_surjective ((dolbeaultBundleComplex L 0).homologyπ (q' + 1))).mp
      inferInstance b
  have hX0 : Subsingleton (BundleDolbeaultForm L ⊤ 0 (q' + 1)) :=
    ⟨fun α β ↦ (bundleDolbeaultForm_eq_zero_of_lt α (Or.inr (Nat.succ_pos q'))).trans
      (bundleDolbeaultForm_eq_zero_of_lt β (Or.inr (Nat.succ_pos q'))).symm⟩
  exact congrArg ((dolbeaultBundleComplex L 0).homologyπ (q' + 1)) <|
    (ModuleCat.mono_iff_injective ((dolbeaultBundleComplex L 0).sc (q' + 1)).iCycles).mp
      inferInstance (@Subsingleton.elim _ hX0 _ _)

private lemma injective_cohomologyFunctor_zero_effectiveCartier {X : Scheme.{0}}
    (M L : InvertibleSheaf X) (D : X.IdealSheafData) (hD : D.IsEffectiveCartier) :
    Function.Injective ((Scheme.Modules.cohomologyFunctor X 0).map
      (D.effectiveCartierTensorComplex (M.obj ⊗ (L.tensorProduct hD.toInvertibleSheaf.dual).obj)).f)
    := by
  let K := L.tensorProduct hD.toInvertibleSheaf.dual
  let F := M.obj ⊗ K.obj
  have _ : M.obj.IsLocallyFree :=
    let _ : TauCeti.SheafOfModules.IsInvertible (R := X.ringCatSheaf) M.obj := M.property
    inferInstance
  have _ : K.obj.IsLocallyFree :=
    let _ : TauCeti.SheafOfModules.IsInvertible (R := X.ringCatSheaf) K.obj := K.property
    inferInstance
  have _ : F.IsLocallyFree := TauCeti.SheafOfModules.isLocallyFree_tensorObj
  have _ : (M.tensorProduct K).obj.IsFiniteType :=
    let _ : TauCeti.SheafOfModules.IsInvertible (R := X.ringCatSheaf) (M.tensorProduct K).obj :=
      (M.tensorProduct K).property
    inferInstance
  have _ : F.IsFiniteType := SheafOfModules.IsFiniteType.of_iso (R := X.ringCatSheaf)
    (InvertibleSheaf.tensorProductObjIso M K)
  have _ : Mono (D.effectiveCartierTensorComplex F).f :=
    (D.shortExact_effectiveCartierTensorComplex F).mono_f
  rw [Scheme.Modules.cohomologyFunctor_map]
  exact Scheme.Modules.cohomologyMap_injective (D.effectiveCartierTensorComplex F).f

/-- **Kollár's injectivity theorem over `ℂ : Type 0`**: for any smooth projective `ℂ`-scheme `X`
of relative dimension `d`, semi-ample invertible sheaf `L` (witnessed by `r > 0` with `L^{⊗ r}`
globally generated), effective Cartier divisor `D ∈ |m L|` (`m > 0`), and degree `q : ℕ`,
`H^q(X, ω_{X/ℂ} ⊗ L) ⟶ H^q(X, ω_{X/ℂ} ⊗ L(D))` is injective. -/
theorem kollar_injectivity_complex {d : ℕ}
    (X : Scheme.{0}) [Scheme.Over X (Spec (.of ℂ))]
    [SmoothOfRelativeDimension d (X ↘ Spec (.of ℂ))] [X.IsProjectiveOver ℂ]
    (L : InvertibleSheaf X) (hL : ∃ r : ℕ, 0 < r ∧ (L.npow r).IsGloballyGenerated)
    (D : X.IdealSheafData) (hD : D.IsEffectiveCartier) (m : ℕ) (hm : 0 < m)
    (hEq : LineBundleClass.mk hD.toInvertibleSheaf = (LineBundleClass.mk L)⁻¹ ^ m)
    (q : ℕ) :
    let +zeta _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of ℂ))
    Function.Injective ((Scheme.Modules.cohomologyFunctor X q).map
      (D.effectiveCartierTensorComplex
        ((canonicalSheaf ℂ X).obj ⊗ (L.tensorProduct hD.toInvertibleSheaf.dual).obj)).f) := by
  let _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of ℂ))
  cases q with
  | zero => exact injective_cohomologyFunctor_zero_effectiveCartier (canonicalSheaf ℂ X) L D hD
  | succ q' =>
    have _ : CompactSpace (X.Analytification ℂ) := compactSpace_smoothAnalytification X
    have _ : T2Space (X.Analytification ℂ) := t2Space_smoothAnalytification X
    have _ : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X
        ((canonicalSheaf ℂ X).obj ⊗ L.obj) :=
      (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X).prop_of_iso
        (InvertibleSheaf.tensorProductObjIso (canonicalSheaf ℂ X) L)
        ((canonicalSheaf ℂ X).tensorProduct L).property
    have hGaga := bijective_gagaComparison_of_isProjectiveOver_isInvertible X d
      subsingleton_H_holomorphicStructureSheaf_complexProjectiveSpace
      ((canonicalSheaf ℂ X).obj ⊗ L.obj) (q' + 1)
    cases d with
    | zero =>
      refine injective_cohomologyMap_canonical_effectiveCartier_of_dolbeault X 0 L D hD m (q' + 1)
        hEq hGaga fun s _ ↦ ?_
      have _ := subsingleton_dolbeaultBundleCohomology_zero_succ
        (analytifyLineBundle (smoothAnalytificationComparison X 0) L) q'
      exact fun a b _ ↦ Subsingleton.elim a b
    | succ d' =>
      obtain ⟨σ, hσ⟩ := exists_isKahler_smoothAnalytification X (d' + 1)
      obtain ⟨r, hr, hgen⟩ := hL
      obtain ⟨N, f, hf⟩ := exists_basepointFree_analytifyGlobalSectionNpow_of_compactSpace
        (smoothAnalytificationComparison X (d' + 1)) L r hgen
      refine injective_cohomologyMap_canonical_effectiveCartier_of_dolbeault X (d' + 1) L D hD m
        (q' + 1) hEq hGaga fun s hs ↦ ?_
      have hDenseAll := dense_nonvanishing_analytifyGlobalSectionNpow X (d' + 1) L m s hs
      have hDense : Dense {x : X.Analytification ℂ |
          ∃ (i : (analytifyLineBundle (smoothAnalytificationComparison X (d' + 1)) L).ι)
            (hi : x ∈ (analytifyLineBundle (smoothAnalytificationComparison X (d' + 1)) L).cover i),
            (analytifyGlobalSectionNpow (smoothAnalytificationComparison X (d' + 1)) L m s).sec i
              ⟨x, hi⟩ ≠ 0} :=
        hDenseAll.mono fun p hp ↦ by
          obtain ⟨i, hi⟩ :=
            (analytifyLineBundle (smoothAnalytificationComparison X (d' + 1)) L).exists_mem_cover p
          exact ⟨i, hi, hp i hi⟩
      exact kollar_injectivity_dolbeault hσ
        (analytifyLineBundle (smoothAnalytificationComparison X (d' + 1)) L) m r hm hr
        (analytifyGlobalSectionNpow (smoothAnalytificationComparison X (d' + 1)) L m s) hDense
        f hf (q' + 1)

end AlgebraicGeometry.Kollar

end
