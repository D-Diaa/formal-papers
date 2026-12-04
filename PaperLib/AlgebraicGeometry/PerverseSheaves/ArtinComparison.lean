module

public import PaperLib.AlgebraicGeometry.PerverseSheaves.ArtinComparison.BaseCases

import Mathlib.LinearAlgebra.Dimension.Finite
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveLine.Basic

/-!
# Sharpness Counterexamples for Artin Comparison and Affine Weak Lefschetz

Building on `PaperLib.AlgebraicGeometry.PerverseSheaves.ArtinComparison.BaseCases` (which
provides the analytic singular cohomology interface and base-case witnesses under standard Lean
axioms), this module establishes hypothesis-sharpness counterexamples under standard Lean axioms
for Artin's étale–singular comparison theorem and the Artin–Grothendieck affine Weak Lefschetz
theorem:

* **Quasi-compactness in Artin comparison**: The countably infinite disjoint union
  `countablyInfiniteComplexPoints = ∐ (n : ℕ), Spec (.of ℂ)` over `Spec (.of ℂ)` is smooth,
  separated, and locally of finite type, fails `QuasiCompact`, and has infinite-dimensional
  degree-`0` rational analytic singular cohomology.
* **Boundary degree `r = d - 1` in Weak Lefschetz**: For `d = 1`, the two-point closed immersion
  `Spec (.of (k × k)) ⟶ projectiveSpace k 1` (with affine open complement `𝔾_{m,k}`) satisfies
  `finrank H^0(ℙ¹_k) = 1 < 2 = finrank H^0(Spec (k × k))`, so pullback on degree-`0`
  $\ell$-adic cohomology is not surjective at `r = d - 1 = 0`.
* **Affineness of the open complement in Weak Lefschetz**: Over any field `k`,
  `projectiveSpace k 1` is not affine, so the empty closed immersion
  `(∅ : Scheme.{u}) ⟶ projectiveSpace k 1` has non-affine open complement `projectiveSpace k 1`
  and fails injectivity on degree-`0` $\ell$-adic cohomology at `r = d - 1 = 0`.

## Main declarations

* `AlgebraicGeometry.countablyInfiniteComplexPoints`,
  `AlgebraicGeometry.instOverCountablyInfiniteComplexPoints`,
  `AlgebraicGeometry.not_finiteDimensional_analytificationSingular_coproduct_spec_complex`
* `AlgebraicGeometry.not_surjective_weak_lefschetz_projectiveLine_twoPoints`,
  `AlgebraicGeometry.not_isAffine_projectiveSpace_one`,
  `AlgebraicGeometry.not_injective_weak_lefschetz_projectiveLine_empty`
-/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry

/-! ### Hypothesis-sharpness counterexamples under standard Lean axioms -/

section SharpnessCounterexamples

/-- Countably infinite disjoint union `∐ (n : ℕ), Spec (.of ℂ)` of copies of `Spec (.of ℂ)`. -/
noncomputable abbrev countablyInfiniteComplexPoints : Scheme.{0} :=
  ∐ (fun _ : ℕ ↦ Spec (.of ℂ))

/-- Canonical structure morphism `countablyInfiniteComplexPoints ⟶ Spec (.of ℂ)` collapsing every
copy to `Spec (.of ℂ)`. -/
noncomputable scoped instance instOverCountablyInfiniteComplexPoints :
    Scheme.Over countablyInfiniteComplexPoints (Spec (.of ℂ)) :=
  ⟨Sigma.desc (fun _ : ℕ ↦ 𝟙 (Spec (.of ℂ)))⟩

private noncomputable def analytificationCountablyInfiniteComplexPointsHomeomorph :
    countablyInfiniteComplexPoints.Analytification ℂ ≃ₜ (Σ (_ : ℕ), PUnit.{1}) := by
  let F : ℕ → Scheme.{0} := fun _ ↦ Spec (.of ℂ)
  let pt : Spec (.of ℂ) := IsLocalRing.closedPoint ℂ
  have hover : ∀ n : ℕ, Sigma.ι F n ≫ (countablyInfiniteComplexPoints ↘ Spec (.of ℂ)) =
      𝟙 (Spec (.of ℂ)) := fun n ↦ Sigma.ι_comp_desc (fun _ : ℕ ↦ 𝟙 (Spec (.of ℂ))) n
  let toFun : countablyInfiniteComplexPoints.Analytification ℂ → Σ (_ : ℕ), PUnit.{1} :=
    fun p ↦ ⟨((sigmaMk F).symm p.toScheme).1, PUnit.unit⟩
  let invFun : (Σ (_ : ℕ), PUnit.{1}) → countablyInfiniteComplexPoints.Analytification ℂ :=
    fun x ↦ Scheme.Analytification.mk (Sigma.ι F x.1) (hover x.1)
  have hleft : Function.LeftInverse invFun toFun := fun p ↦ by
    let n : ℕ := ((sigmaMk F).symm p.toScheme).1
    have hrange : Set.range p.hom ⊆ Set.range (Sigma.ι F n) := by
      rintro _ ⟨q, rfl⟩; rw [Scheme.Analytification.hom_apply_eq_toScheme]
      exact ⟨((sigmaMk F).symm p.toScheme).2,
        (sigmaMk_mk F n _).symm.trans ((sigmaMk F).apply_symm_apply p.toScheme)⟩
    let u : Spec (.of ℂ) ⟶ Spec (.of ℂ) := IsOpenImmersion.lift (Sigma.ι F n) p.hom hrange
    have hu_fac : u ≫ Sigma.ι F n = p.hom := IsOpenImmersion.lift_fac _ _ _
    have hu_id : u = 𝟙 (Spec (.of ℂ)) := by
      have h1 : u ≫ (Sigma.ι F n ≫ (countablyInfiniteComplexPoints ↘ Spec (.of ℂ))) =
          𝟙 (Spec (.of ℂ)) := by rw [← Category.assoc, hu_fac, p.over]
      simpa [hover n] using h1
    ext1; change Sigma.ι F n = p.hom; rw [← hu_fac, hu_id, Category.id_comp]
  have hright : Function.RightInverse invFun toFun := fun ⟨n, u⟩ ↦ by
    cases u; dsimp only [toFun, invFun]
    rw [show (Scheme.Analytification.mk (Sigma.ι F n) (hover n)).toScheme =
        sigmaMk F (⟨n, pt⟩ : Σ i, F i) from (sigmaMk_mk F n pt).symm, (sigmaMk F).symm_apply_apply]
  have hcont_to : Continuous toFun := by
    rw [continuous_discrete_rng]; rintro ⟨n, u⟩; cases u
    rw [show toFun ⁻¹' {⟨n, PUnit.unit⟩} =
        Scheme.Analytification.toScheme ⁻¹' ((Sigma.ι F n).opensRange : Set _) by
      ext p; simp only [Set.mem_preimage, Set.mem_singleton_iff, SetLike.mem_coe,
        Scheme.Hom.mem_opensRange]
      refine ⟨fun h ↦ ⟨((sigmaMk F).symm p.toScheme).2, ?_⟩, fun ⟨q, hq⟩ ↦ ?_⟩
      · have hn : ((sigmaMk F).symm p.toScheme).1 = n := congrArg Sigma.fst h
        rw [← hn, ← sigmaMk_mk]; exact (sigmaMk F).apply_symm_apply p.toScheme
      · dsimp only [toFun]
        rw [show p.toScheme = sigmaMk F (⟨n, q⟩ : Σ i, F i) by rw [sigmaMk_mk, hq],
          (sigmaMk F).symm_apply_apply]]
    exact (Sigma.ι F n).opensRange.isOpen.preimage Scheme.Analytification.continuous_toScheme
  exact ⟨⟨toFun, invFun, hleft, hright⟩, hcont_to, continuous_of_discreteTopology⟩

/-- **Sharpness counterexample 1 for Artin comparison (`QuasiCompact` is strictly necessary)**:
`countablyInfiniteComplexPoints = ∐ (n : ℕ), Spec (.of ℂ)` over `Spec (.of ℂ)` is smooth,
separated, and locally of finite type, fails `QuasiCompact`, and has infinite-dimensional
degree-`0` rational analytic singular cohomology. -/
theorem not_finiteDimensional_analytificationSingular_coproduct_spec_complex :
    Smooth (countablyInfiniteComplexPoints ↘ Spec (.of ℂ)) ∧
    IsSeparated (countablyInfiniteComplexPoints ↘ Spec (.of ℂ)) ∧
    LocallyOfFiniteType (countablyInfiniteComplexPoints ↘ Spec (.of ℂ)) ∧
    ¬ QuasiCompact (countablyInfiniteComplexPoints ↘ Spec (.of ℂ)) ∧
    ¬ FiniteDimensional ℚ
      (countablyInfiniteComplexPoints.AnalytificationSingularCohomology ℚ 0) := by
  let F : ℕ → Scheme.{0} := fun _ ↦ Spec (.of ℂ)
  let pt : Spec (.of ℂ) := IsLocalRing.closedPoint ℂ
  have hsm0 : SmoothOfRelativeDimension 0 (countablyInfiniteComplexPoints ↘ Spec (.of ℂ)) :=
    smoothOfRelativeDimension_of_openCover _ 0 (sigmaOpenCover F) fun i ↦ by
      let n : ℕ := i
      change SmoothOfRelativeDimension 0
        (Sigma.ι F n ≫ Sigma.desc (fun _ : ℕ ↦ 𝟙 (Spec (.of ℂ))))
      rw [Sigma.ι_comp_desc]; infer_instance
  have hsmooth : Smooth (countablyInfiniteComplexPoints ↘ Spec (.of ℂ)) := hsm0.smooth
  have : DiscreteTopology (Spec (.of ℂ) : Type 0) := inferInstance
  have : DiscreteTopology (Σ _ : ℕ, (Spec (.of ℂ) : Type 0)) := inferInstance
  have hsep : IsSeparated (countablyInfiniteComplexPoints ↘ Spec (.of ℂ)) := by
    constructor
    have : DiscreteTopology (countablyInfiniteComplexPoints : Type 0) :=
      (sigmaMk F).symm.isEmbedding.discreteTopology
    have : T2Space (countablyInfiniteComplexPoints : Type 0) := inferInstance
    let f := countablyInfiniteComplexPoints ↘ Spec (.of ℂ)
    have hrange : Set.range (pullback.diagonal f).base =
        { z | (pullback.fst f f) z = (pullback.snd f f) z } := by
      ext z; simp only [Set.mem_range, Set.mem_ofPred_eq]; constructor
      · rintro ⟨x, rfl⟩
        change (pullback.diagonal f ≫ pullback.fst f f) x =
          (pullback.diagonal f ≫ pullback.snd f f) x; simp
      · intro heq
        let n : ℕ := ((sigmaMk F).symm ((pullback.fst f f) z)).1
        let ιn : F n ⟶ countablyInfiniteComplexPoints := Sigma.ι F n
        have hx : (pullback.fst f f) z = ιn pt := by
          rw [← (sigmaMk F).apply_symm_apply ((pullback.fst f f) z),
            show (sigmaMk F).symm ((pullback.fst f f) z) = (⟨n, pt⟩ : Σ i, F i) from
              Sigma.ext rfl (heq_of_eq (Subsingleton.elim _ _)), sigmaMk_mk]
        let g : pullback (ιn ≫ f) (ιn ≫ f) ⟶ pullback f f :=
          pullback.map _ _ f f ιn ιn (𝟙 (Spec (.of ℂ))) (Category.comp_id _) (Category.comp_id _)
        obtain ⟨w, hw⟩ : z ∈ Set.range g := by
          rw [Scheme.Pullback.range_map]; exact ⟨⟨pt, hx.symm⟩, ⟨pt, hx.symm.trans heq⟩⟩
        have hsub : Subsingleton (pullback (ιn ≫ f) (ιn ≫ f) : Scheme.{0}) := by
          have hfac : ιn ≫ f = 𝟙 (Spec (.of ℂ)) :=
            Sigma.ι_comp_desc (fun _ : ℕ ↦ 𝟙 (Spec (.of ℂ))) n
          have hcond : pullback.fst (𝟙 (Spec (.of ℂ))) (𝟙 (Spec (.of ℂ))) =
              pullback.snd (𝟙 (Spec (.of ℂ))) (𝟙 (Spec (.of ℂ))) := by
            simpa only [Category.comp_id] using
              pullback.condition (f := 𝟙 (Spec (.of ℂ))) (g := 𝟙 (Spec (.of ℂ)))
          let e : (pullback (ιn ≫ f) (ιn ≫ f) : Scheme.{0}) ≅ Spec (.of ℂ) :=
            pullback.congrHom hfac hfac ≪≫
              ⟨pullback.fst _ _, pullback.lift (𝟙 _) (𝟙 _) rfl,
                by apply pullback.hom_ext <;> simp [hcond], by simp⟩
          exact e.hom.homeomorph.toEquiv.subsingleton_congr.mpr inferInstance
        have hdiag_g : pullback.diagonal (ιn ≫ f) ≫ g = ιn ≫ pullback.diagonal f := by
          apply pullback.hom_ext <;> simp [g]
        refine ⟨ιn pt, ?_⟩
        rw [← Scheme.Hom.comp_apply, ← hdiag_g, Scheme.Hom.comp_apply,
          Subsingleton.elim (pullback.diagonal (ιn ≫ f) pt) w, hw]
    exact IsClosedImmersion.of_isPreimmersion (pullback.diagonal f)
      (hrange ▸ isClosed_eq (pullback.fst f f).continuous (pullback.snd f f).continuous)
  have hnotqc : ¬ QuasiCompact (countablyInfiniteComplexPoints ↘ Spec (.of ℂ)) := fun hqc ↦ by
    have : CompactSpace (countablyInfiniteComplexPoints : Type 0) :=
      QuasiCompact.compactSpace_of_compactSpace (countablyInfiniteComplexPoints ↘ Spec (.of ℂ))
    have : CompactSpace (Σ _ : ℕ, (Spec (.of ℂ) : Type 0)) := (sigmaMk F).symm.compactSpace
    have : Finite (Σ _ : ℕ, (Spec (.of ℂ) : Type 0)) :=
      Set.finite_univ_iff.mp isCompact_univ.finite_of_discrete
    have : Finite ℕ := Finite.of_injective (fun n : ℕ ↦ (⟨n, pt⟩ : Σ _ : ℕ, Spec (.of ℂ)))
      fun _ _ h ↦ congrArg Sigma.fst h
    exact not_finite ℕ
  have hnotfin : ¬ FiniteDimensional ℚ
      (countablyInfiniteComplexPoints.AnalytificationSingularCohomology ℚ 0) := fun hfin ↦ by
    let e := (singularCohomologyLinearEquivOfHomeomorph
        analytificationCountablyInfiniteComplexPointsHomeomorph.symm ℚ 0).trans
      (singularCohomologyZeroSigmaPUnitLinearEquiv ℕ ℚ)
    have : FiniteDimensional ℚ (ℕ → ℚ) := e.finiteDimensional
    have hlin : LinearIndependent ℚ (fun n : ℕ ↦ Pi.single (M := fun _ : ℕ ↦ ℚ) n (1 : ℚ)) := by
      rw [linearIndependent_iff']; intro s c hsum i hi
      have hval := congrFun hsum i
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
        mul_zero, Pi.zero_apply] at hval
      simpa [Finset.sum_ite_eq, hi] using hval
    have : Finite ℕ := hlin.finite; exact not_finite ℕ
  exact ⟨hsmooth, hsep, inferInstance, hnotqc, hnotfin⟩

/-- **Sharpness counterexample 2 for Weak Lefschetz (sharpness of `r < d - 1` vs `r = d - 1`)**:
for `d = 1`, `X = projectiveSpace k 1`, and `Y = Spec (.of (k × k))` embedded as
`{[1 : 0], [0 : 1]}` over any field `k` and prime `ℓ`,
`finrank H^0(ℙ¹_k) = 1 < 2 = finrank H^0(Y)`, so
$i^* : H^0(\mathbb{P}^1_k, \overline{\mathbb{Q}}_\ell) \to
 H^0(\mathrm{Spec}(k \times k), \overline{\mathbb{Q}}_\ell)$ is **not surjective** at the
boundary degree `r = d - 1 = 0` in the Artin–Grothendieck affine Weak Lefschetz theorem. -/
theorem not_surjective_weak_lefschetz_projectiveLine_twoPoints (k : Type u) [Field k]
    (ℓ : ℕ) [Fact ℓ.Prime] :
    Module.finrank (AlgebraicClosure ℚ_[ℓ])
      ((projectiveSpace k 1).EllAdicCohomologyAlgClosed ℓ 0) <
    Module.finrank (AlgebraicClosure ℚ_[ℓ])
      ((Spec (.of (k × k))).EllAdicCohomologyAlgClosed ℓ 0) ∧
    ¬ Function.Surjective
      ((projectiveLineTwoPointsImmersion k).ellAdicCohomologyAlgClosedPullback ℓ 0) := by
  have h1 := finrank_ellAdicCohomologyAlgClosed_zero_projectiveSpace k 1 ℓ
  have h2 := finrank_ellAdicCohomologyAlgClosed_zero_spec_prod_field k ℓ
  refine ⟨by omega, fun hsurj ↦ ?_⟩
  have : FiniteDimensional (AlgebraicClosure ℚ_[ℓ])
      ((projectiveSpace k 1).EllAdicCohomologyAlgClosed ℓ 0) :=
    Module.finite_of_finrank_pos (by omega)
  have hle := LinearMap.finrank_le_finrank_of_surjective hsurj
  omega

/-- Over any field `k`, `projectiveSpace k 1` is not affine: its global sections reduce to `k`
(`TauCeti.AlgebraicGeometry.projectiveLine.bijective_baseRingToGlobalSections`), while it carries
two distinct `k`-points. -/
theorem not_isAffine_projectiveSpace_one (k : Type u) [Field k] :
    ¬ IsAffine (projectiveSpace k 1) := fun hAff ↦ by
  have : IsAffine (TauCeti.AlgebraicGeometry.projectiveLine k) :=
    IsAffine.of_isIso (projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun k (Fin 2))).hom
  let eRing := RingEquiv.ofBijective _
    (TauCeti.AlgebraicGeometry.projectiveLine.bijective_baseRingToGlobalSections k)
  let eSpec : TauCeti.AlgebraicGeometry.projectiveLine k ≅ Spec (.of k) :=
    (TauCeti.AlgebraicGeometry.projectiveLine k).isoSpec ≪≫
      Scheme.Spec.mapIso eRing.toCommRingCatIso.op
  have : Subsingleton (TauCeti.AlgebraicGeometry.projectiveLine k) :=
    eSpec.hom.homeomorph.toEquiv.subsingleton_congr.mpr inferInstance
  let pt : Spec (.of k) := IsLocalRing.closedPoint k
  have hnot : TauCeti.AlgebraicGeometry.projectiveLine.infinitySection k pt ∉
      Set.range (TauCeti.AlgebraicGeometry.projectiveLine.polynomialChartι k 0) := by
    change _ ∈ (Set.range (TauCeti.AlgebraicGeometry.projectiveLine.polynomialChartι k 0))ᶜ
    rw [← TauCeti.AlgebraicGeometry.projectiveLine.range_infinitySection k]; exact ⟨pt, rfl⟩
  exact hnot ⟨Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : k))) pt,
    Subsingleton.elim _ _⟩

/-- **Sharpness counterexample 3 for Weak Lefschetz (`IsAffine U` is strictly necessary)**:
for `d = 1`, `X = projectiveSpace k 1`, `Y = ∅` (with open complement `U = projectiveSpace k 1`,
which is **not affine**), the pullback
$i^* : H^0(\mathbb{P}^1_k, \overline{\mathbb{Q}}_\ell) \to
 H^0(\emptyset, \overline{\mathbb{Q}}_\ell)$ is **not injective** at `r = d - 1 = 0`. -/
theorem not_injective_weak_lefschetz_projectiveLine_empty (k : Type u) [Field k]
    (ℓ : ℕ) [Fact ℓ.Prime] :
    let i : (∅ : Scheme.{u}) ⟶ projectiveSpace k 1 := emptyIsInitial.to _
    IsProper (projectiveSpace k 1 ↘ Spec (.of k)) ∧
    SmoothOfRelativeDimension 1 (projectiveSpace k 1 ↘ Spec (.of k)) ∧
    IsClosedImmersion i ∧
    IsOpenImmersion (𝟙 (projectiveSpace k 1)) ∧
    Set.range (𝟙 (projectiveSpace k 1) : projectiveSpace k 1 ⟶ projectiveSpace k 1).base =
      (Set.range i.base)ᶜ ∧
    ¬ IsAffine (projectiveSpace k 1) ∧
    ¬ Function.Injective (i.ellAdicCohomologyAlgClosedPullback ℓ 0) := by
  intro i
  have : IsClosedImmersion i := inferInstance
  have hrange : Set.range (𝟙 (projectiveSpace k 1) : _ ⟶ _).base = (Set.range i.base)ᶜ := by
    ext x; simp only [Scheme.Hom.id_base, TopCat.hom_id, ContinuousMap.coe_id, Set.range_id,
      Set.mem_univ, Set.mem_compl_iff, Set.mem_range, true_iff]
    rintro ⟨y, _⟩; exact isEmptyElim y
  have hnotinj : ¬ Function.Injective (i.ellAdicCohomologyAlgClosedPullback ℓ 0) := fun hinj ↦ by
    have : Nontrivial ((projectiveSpace k 1).EllAdicCohomologyAlgClosed ℓ 0) :=
      Module.nontrivial_of_finrank_pos (by
        rw [finrank_ellAdicCohomologyAlgClosed_zero_projectiveSpace]; exact Nat.one_pos)
    obtain ⟨x, y, hxy⟩ := exists_pair_ne ((projectiveSpace k 1).EllAdicCohomologyAlgClosed ℓ 0)
    exact hxy (hinj (Subsingleton.elim _ _))
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, hrange,
    not_isAffine_projectiveSpace_one k, hnotinj⟩

end SharpnessCounterexamples

end AlgebraicGeometry
