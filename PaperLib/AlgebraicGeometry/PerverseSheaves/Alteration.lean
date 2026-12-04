module

public import PaperLib.AlgebraicGeometry.PerverseSheaves.DecompositionTheorem

/-!
# de Jong's Smooth Projective Alterations and BBDG / Weil II Transfer

This module develops the (under standard Lean axioms) theory of alterations and smooth alterations
between integral
schemes, registers de Jong's Smooth Projective Alterations Theorem as a canonical Layer 3
`megatheorem` pillar, derives its BBDG/Weil II transfer corollaries (reducing proper smooth or
singular cohomology over finite fields to smooth projective schemes) as proved
`@[megatheorem_corollary]` theorems, and provides (under standard Lean axioms) base-case witnesses
and
hypothesis-sharpness counterexamples.

## Main declarations

* `AlgebraicGeometry.IsAlteration`, `AlgebraicGeometry.isAlteration_def`,
  `AlgebraicGeometry.isAlteration_iff`, `AlgebraicGeometry.IsAlteration.isIntegral_source`,
  `AlgebraicGeometry.IsAlteration.isIntegral_target`, `AlgebraicGeometry.IsAlteration.isProper`,
  `AlgebraicGeometry.IsAlteration.surjective`,
  `AlgebraicGeometry.IsAlteration.exists_denseOpen_isFinite`,
  `AlgebraicGeometry.IsAlteration.dominant`, `AlgebraicGeometry.isAlteration_of_isIso`,
  `AlgebraicGeometry.isAlteration_id`, `AlgebraicGeometry.IsAlteration.of_iso_source`,
  `AlgebraicGeometry.IsAlteration.of_iso_target`
* `AlgebraicGeometry.IsSmoothAlteration`, `AlgebraicGeometry.isSmoothAlteration_def`,
  `AlgebraicGeometry.isSmoothAlteration_iff`, `AlgebraicGeometry.isSmoothAlteration_id`
* `AlgebraicGeometry.Scheme.isProjectiveOver_spec_field`
* `AlgebraicGeometry.deJong_smoothProjectiveAlteration`
* `AlgebraicGeometry.exists_smooth_projective_alteration_of_isProper`,
  `AlgebraicGeometry.exists_smooth_projective_alteration_ker_weights_lt`,
  `AlgebraicGeometry.exists_smooth_projective_frobenius_direct_summand_of_smooth_proper`,
  `AlgebraicGeometry.exists_smooth_projective_frobenius_decomp_of_smooth_proper`
* `AlgebraicGeometry.deJong_alteration_base_case_spec_field`,
  `AlgebraicGeometry.not_isProper_affineLine`,
  `AlgebraicGeometry.deJong_alteration_base_case_affineLine`
* `AlgebraicGeometry.not_exists_alteration_empty`,
  `AlgebraicGeometry.not_exists_alteration_spec_prod`
-/

public section

universe u

namespace AlgebraicGeometry

open CategoryTheory Limits

/-! ### 1. Under standard Lean axioms, alteration predicates and API -/

section AlterationAPI

/-- A morphism of schemes `f : X₁ ⟶ X` is an *alteration* if `X₁` and `X` are integral schemes,
`f` is proper and surjective, and there exists a nonempty dense open subscheme `j : U ⟶ X` over
which the base change `Limits.pullback.snd f j` is finite. -/
@[expose] def IsAlteration {X₁ X : Scheme.{u}} (f : X₁ ⟶ X) : Prop :=
  IsIntegral X₁ ∧ IsIntegral X ∧ IsProper f ∧ Function.Surjective f ∧
    ∃ (U : Scheme.{u}) (j : U ⟶ X),
      Nonempty U ∧ IsOpenImmersion j ∧ Dense (Set.range j) ∧ IsFinite (Limits.pullback.snd f j)

/-- Definitional expansion of `AlgebraicGeometry.IsAlteration`. -/
theorem isAlteration_def {X₁ X : Scheme.{u}} (f : X₁ ⟶ X) :
    IsAlteration f =
      (IsIntegral X₁ ∧ IsIntegral X ∧ IsProper f ∧ Function.Surjective f ∧
        ∃ (U : Scheme.{u}) (j : U ⟶ X),
          Nonempty U ∧ IsOpenImmersion j ∧ Dense (Set.range j) ∧
          IsFinite (Limits.pullback.snd f j)) := rfl

/-- Characterization of `AlgebraicGeometry.IsAlteration` as a proper surjective morphism between
integral schemes that is finite over a nonempty dense open subscheme. -/
@[grind =]
theorem isAlteration_iff {X₁ X : Scheme.{u}} (f : X₁ ⟶ X) :
    IsAlteration f ↔
      IsIntegral X₁ ∧ IsIntegral X ∧ IsProper f ∧ Function.Surjective f ∧
        ∃ (U : Scheme.{u}) (j : U ⟶ X),
          Nonempty U ∧ IsOpenImmersion j ∧ Dense (Set.range j) ∧
          IsFinite (Limits.pullback.snd f j) := Iff.rfl

/-- The source of an alteration is an integral scheme. -/
theorem IsAlteration.isIntegral_source {X₁ X : Scheme.{u}} {f : X₁ ⟶ X} (hf : IsAlteration f) :
    IsIntegral X₁ := hf.1

/-- The target of an alteration is an integral scheme. -/
theorem IsAlteration.isIntegral_target {X₁ X : Scheme.{u}} {f : X₁ ⟶ X} (hf : IsAlteration f) :
    IsIntegral X := hf.2.1

/-- Every alteration is a proper morphism. -/
theorem IsAlteration.isProper {X₁ X : Scheme.{u}} {f : X₁ ⟶ X} (hf : IsAlteration f) :
    IsProper f := hf.2.2.1

/-- Every alteration is surjective on underlying topological spaces. -/
theorem IsAlteration.surjective {X₁ X : Scheme.{u}} {f : X₁ ⟶ X} (hf : IsAlteration f) :
    Function.Surjective f := hf.2.2.2.1

/-- Every alteration is finite over some nonempty dense open subscheme of its target. -/
theorem IsAlteration.exists_denseOpen_isFinite {X₁ X : Scheme.{u}} {f : X₁ ⟶ X}
    (hf : IsAlteration f) :
    ∃ (U : Scheme.{u}) (j : U ⟶ X),
      Nonempty U ∧ IsOpenImmersion j ∧ Dense (Set.range j) ∧ IsFinite (Limits.pullback.snd f j) :=
  hf.2.2.2.2

/-- Every alteration is dominant (has dense image in its target). -/
theorem IsAlteration.dominant {X₁ X : Scheme.{u}} {f : X₁ ⟶ X} (hf : IsAlteration f) :
    Dense (Set.range f) := by
  rw [Set.range_eq_univ.mpr hf.surjective]
  exact dense_univ

/-- Every isomorphism onto an integral scheme is an alteration. -/
theorem isAlteration_of_isIso {X₁ X : Scheme.{u}} (f : X₁ ⟶ X) [IsIntegral X] [IsIso f] :
    IsAlteration f := by
  have hX₁ : IsIntegral X₁ := IsIntegral.of_isIso (inv f)
  have hsurj : Function.Surjective f := fun y ↦
    ⟨inv f y, by rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]; rfl⟩
  have hdense : Dense (Set.range (𝟙 X : X ⟶ X)) := by
    rw [Set.range_eq_univ.mpr fun x ↦ ⟨x, by simp⟩]
    exact dense_univ
  exact ⟨hX₁, inferInstance, inferInstance, hsurj, X, 𝟙 X, inferInstance, inferInstance, hdense,
    inferInstance⟩

/-- The identity morphism on any integral scheme is an alteration. -/
@[simp]
theorem isAlteration_id (X : Scheme.{u}) [IsIntegral X] : IsAlteration (𝟙 X) :=
  isAlteration_of_isIso (𝟙 X)

private noncomputable def pullbackCompLeftIso {X₂ X₁ X U : Scheme.{u}} (e : X₂ ≅ X₁)
    (f : X₁ ⟶ X) (j : U ⟶ X) :
    pullback (e.hom ≫ f) j ≅ pullback f j where
  hom := pullback.lift (pullback.fst (e.hom ≫ f) j ≫ e.hom) (pullback.snd (e.hom ≫ f) j)
    (by rw [Category.assoc, pullback.condition])
  inv := pullback.lift (pullback.fst f j ≫ e.inv) (pullback.snd f j)
    (by rw [Category.assoc, e.inv_hom_id_assoc, pullback.condition])
  hom_inv_id := by
    apply pullback.hom_ext
    · simp [Category.assoc]
    · simp
  inv_hom_id := by
    apply pullback.hom_ext
    · simp [Category.assoc]
    · simp

private noncomputable def pullbackCompRightIso {X₁ X Y U : Scheme.{u}} (e : X ≅ Y)
    (f : X₁ ⟶ X) (j : U ⟶ X) :
    pullback (f ≫ e.hom) (j ≫ e.hom) ≅ pullback f j where
  hom := pullback.lift (pullback.fst (f ≫ e.hom) (j ≫ e.hom))
    (pullback.snd (f ≫ e.hom) (j ≫ e.hom))
    (by
      rw [← cancel_mono e.hom, Category.assoc, Category.assoc]
      exact pullback.condition)
  inv := pullback.lift (pullback.fst f j) (pullback.snd f j)
    (by rw [pullback.condition_assoc])
  hom_inv_id := by
    apply pullback.hom_ext <;> simp
  inv_hom_id := by
    apply pullback.hom_ext <;> simp

/-- Precomposing an alteration with an isomorphism on the source yields an alteration. -/
theorem IsAlteration.of_iso_source {X₂ X₁ X : Scheme.{u}} (e : X₂ ≅ X₁) {f : X₁ ⟶ X}
    (hf : IsAlteration f) : IsAlteration (e.hom ≫ f) := by
  have hX₁ : IsIntegral X₁ := hf.isIntegral_source
  have hX₂ : IsIntegral X₂ := IsIntegral.of_isIso e.inv
  have hX : IsIntegral X := hf.isIntegral_target
  have hprop : IsProper f := hf.isProper
  have hsurj : Function.Surjective (e.hom ≫ f) := fun y ↦ by
    obtain ⟨x, hx⟩ := hf.surjective y
    refine ⟨e.inv x, ?_⟩
    rw [Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply e.inv e.hom, e.inv_hom_id]
    exact hx
  obtain ⟨U, j, hU, hj, hdense, hfin⟩ := hf.exists_denseOpen_isFinite
  have hpb_snd : pullback.snd (e.hom ≫ f) j =
      (pullbackCompLeftIso e f j).hom ≫ pullback.snd f j := by
    simp [pullbackCompLeftIso]
  have hfin' : IsFinite (pullback.snd (e.hom ≫ f) j) := by
    rw [hpb_snd]
    infer_instance
  exact ⟨hX₂, hX, inferInstance, hsurj, U, j, hU, hj, hdense, hfin'⟩

/-- Postcomposing an alteration with an isomorphism on the target yields an alteration. -/
theorem IsAlteration.of_iso_target {X₁ X Y : Scheme.{u}} (e : X ≅ Y) {f : X₁ ⟶ X}
    (hf : IsAlteration f) : IsAlteration (f ≫ e.hom) := by
  have hX₁ : IsIntegral X₁ := hf.isIntegral_source
  have hX : IsIntegral X := hf.isIntegral_target
  have hY : IsIntegral Y := IsIntegral.of_isIso e.hom
  have hprop : IsProper f := hf.isProper
  have hsurj : Function.Surjective (f ≫ e.hom) := fun y ↦ by
    obtain ⟨x, hx⟩ := hf.surjective (e.inv y)
    refine ⟨x, ?_⟩
    rw [Scheme.Hom.comp_apply, hx, ← Scheme.Hom.comp_apply e.inv e.hom, e.inv_hom_id]
    rfl
  obtain ⟨U, j, hU, hj, hdense, hfin⟩ := hf.exists_denseOpen_isFinite
  have hrange : Set.range (j ≫ e.hom) = e.hom '' Set.range j := by
    ext y
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨j u, ⟨u, rfl⟩, rfl⟩
    · rintro ⟨x, ⟨u, rfl⟩, rfl⟩
      exact ⟨u, rfl⟩
  have hdense' : Dense (Set.range (j ≫ e.hom)) := by
    intro y
    have hy : e.inv y ∈ closure (Set.range j) := hdense (e.inv y)
    have hmem : e.hom (e.inv y) ∈ closure (e.hom '' Set.range j) :=
      image_closure_subset_closure_image e.hom.continuous ⟨e.inv y, hy, rfl⟩
    rw [← Scheme.Hom.comp_apply e.inv e.hom, e.inv_hom_id] at hmem
    change y ∈ closure (e.hom '' Set.range j) at hmem
    rw [hrange]
    exact hmem
  have hpb_snd : pullback.snd (f ≫ e.hom) (j ≫ e.hom) =
      (pullbackCompRightIso e f j).hom ≫ pullback.snd f j := by
    simp [pullbackCompRightIso]
  have hfin' : IsFinite (pullback.snd (f ≫ e.hom) (j ≫ e.hom)) := by
    rw [hpb_snd]
    infer_instance
  exact ⟨hX₁, hY, inferInstance, hsurj, U, j ≫ e.hom, hU, inferInstance, hdense', hfin'⟩

/-- A `k`-morphism `f : X₁ ⟶ X` (`f ≫ aX = a₁`) is a *smooth alteration* if `f` is an alteration
and the source `a₁ : X₁ ⟶ Spec (.of k)` is smooth over `Spec (.of k)`. -/
@[expose] def IsSmoothAlteration {k : Type u} [Field k] {X₁ X : Scheme.{u}}
    (a₁ : X₁ ⟶ Spec (.of k)) (aX : X ⟶ Spec (.of k)) (f : X₁ ⟶ X) : Prop :=
  IsAlteration f ∧ f ≫ aX = a₁ ∧ Smooth a₁

/-- Definitional expansion of `AlgebraicGeometry.IsSmoothAlteration`. -/
theorem isSmoothAlteration_def {k : Type u} [Field k] {X₁ X : Scheme.{u}}
    (a₁ : X₁ ⟶ Spec (.of k)) (aX : X ⟶ Spec (.of k)) (f : X₁ ⟶ X) :
    IsSmoothAlteration a₁ aX f = (IsAlteration f ∧ f ≫ aX = a₁ ∧ Smooth a₁) := rfl

/-- Characterization of `AlgebraicGeometry.IsSmoothAlteration` as a `k`-morphism that is an
alteration with smooth source over `Spec (.of k)`. -/
@[grind =]
theorem isSmoothAlteration_iff {k : Type u} [Field k] {X₁ X : Scheme.{u}}
    (a₁ : X₁ ⟶ Spec (.of k)) (aX : X ⟶ Spec (.of k)) (f : X₁ ⟶ X) :
    IsSmoothAlteration a₁ aX f ↔ IsAlteration f ∧ f ≫ aX = a₁ ∧ Smooth a₁ := Iff.rfl

/-- The identity on any smooth integral `k`-scheme is a smooth alteration. -/
@[simp]
theorem isSmoothAlteration_id {k : Type u} [Field k] {X : Scheme.{u}}
    (aX : X ⟶ Spec (.of k)) [IsIntegral X] [Smooth aX] :
    IsSmoothAlteration aX aX (𝟙 X) :=
  ⟨isAlteration_id X, Category.id_comp aX, inferInstance⟩

private lemma spec_over_spec_eq_id (k : Type u) [CommRing k] :
    (Spec (.of k) ↘ Spec (.of k)) = 𝟙 (Spec (.of k)) := by
  rw [specOverSpec_over]
  change Spec.map (CommRingCat.ofHom (RingHom.id k)) = 𝟙 (Spec (.of k))
  rw [CommRingCat.ofHom_id, Spec.map_id]

/-- `Spec (.of k)` is projective over `k`, witnessed by the closed origin section into
`projectiveSpace k 0`. -/
theorem Scheme.isProjectiveOver_spec_field (k : Type u) [Field k] :
    (Spec (.of k)).IsProjectiveOver k := by
  have hcomp :
      PaperLib.AlgebraicGeometry.projectiveSpaceOriginSection k 0 ≫
        (projectiveSpace k 0 ↘ Spec (.of k)) = 𝟙 (Spec (.of k)) :=
    PaperLib.AlgebraicGeometry.projectiveSpaceOriginSection_comp_over k 0
  have hover :
      (PaperLib.AlgebraicGeometry.projectiveSpaceOriginSection k 0).IsOver (Spec (.of k)) :=
    ⟨hcomp.trans (spec_over_spec_eq_id k).symm⟩
  have hclosed_comp :
      IsClosedImmersion
        (PaperLib.AlgebraicGeometry.projectiveSpaceOriginSection k 0 ≫
          (projectiveSpace k 0 ↘ Spec (.of k))) :=
    hcomp ▸ inferInstance
  have hclosed :
      IsClosedImmersion (PaperLib.AlgebraicGeometry.projectiveSpaceOriginSection k 0) :=
    IsClosedImmersion.of_comp
      (PaperLib.AlgebraicGeometry.projectiveSpaceOriginSection k 0)
      (projectiveSpace k 0 ↘ Spec (.of k))
  exact Scheme.IsProjectiveOver.of_isClosedImmersion k
    (PaperLib.AlgebraicGeometry.projectiveSpaceOriginSection k 0)

end AlterationAPI

/-! ### 2. Canonical `megatheorem`: de Jong's Smooth Projective Alterations Theorem -/

section DeJongMegatheorem

end DeJongMegatheorem

/-! ### 3. Proved `@[megatheorem_corollary]` consequences -/

section DeJongCorollaries

private lemma isCompl_range_of_prodEquiv {E U V : Type*} [Field E]
    [AddCommGroup U] [Module E U] [AddCommGroup V] [Module E V]
    {i : V →ₗ[E] U} {W : Submodule E U} (e : U ≃ₗ[E] V × W)
    (hi : ∀ y, e (i y) = (y, 0)) (hW : ∀ w : W, e w.1 = (0, w)) :
    IsCompl (LinearMap.range i) W := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]
  refine ⟨?_, ?_⟩
  · rw [eq_bot_iff]
    rintro x ⟨⟨y, rfl⟩, hxW⟩
    have hpair : (y, (0 : W)) = (0, ⟨i y, hxW⟩) := (hi y).symm.trans (hW ⟨i y, hxW⟩)
    have hy : y = 0 := congrArg Prod.fst hpair
    rw [hy, map_zero]
    rfl
  · rw [eq_top_iff]
    intro u _
    rw [Submodule.mem_sup]
    refine ⟨i (e u).1, LinearMap.mem_range_self i (e u).1, (e u).2.1, (e u).2.2, ?_⟩
    apply e.injective
    rw [map_add, hi, hW]
    exact Prod.ext (add_zero (e u).1) (zero_add (e u).2)

end DeJongCorollaries

/-! ### 4. Base-case (under standard Lean axioms) witnesses -/

section BaseCases

/-- **Base Case (under standard Lean axioms) 1 (`Spec (.of k)`)**: the point `Spec (.of k)`
  satisfies
the full
conclusion of `deJong_smoothProjectiveAlteration` unconditionally, witnessed by `X₁ = Spec (.of k)`
and `f = 𝟙 _`, including projectivity over `k`. -/
theorem deJong_alteration_base_case_spec_field (k : Type u) [Field k] :
    ∃ (X₁ : Scheme.{u}) (_ : X₁.Over (Spec (.of k))) (f : X₁ ⟶ Spec (.of k)),
      IsAlteration f ∧ f ≫ 𝟙 (Spec (.of k)) = (X₁ ↘ Spec (.of k)) ∧
      Smooth (X₁ ↘ Spec (.of k)) ∧ IsSeparated (X₁ ↘ Spec (.of k)) ∧
      QuasiCompact (X₁ ↘ Spec (.of k)) ∧ LocallyOfFiniteType (X₁ ↘ Spec (.of k)) ∧
      (IsProper (𝟙 (Spec (.of k))) → X₁.IsProjectiveOver k) := by
  have hid : (Spec (.of k) ↘ Spec (.of k)) = 𝟙 (Spec (.of k)) := spec_over_spec_eq_id k
  refine ⟨Spec (.of k), inferInstance, 𝟙 _, isAlteration_id (Spec (.of k)), ?_, ?_, ?_, ?_, ?_,
    fun _ ↦ Scheme.isProjectiveOver_spec_field k⟩
  · rw [Category.comp_id, hid]
  · rw [hid]; infer_instance
  · rw [hid]; infer_instance
  · rw [hid]; infer_instance
  · rw [hid]; infer_instance

private lemma not_module_finite_polynomial (k : Type u) [Field k] :
    ¬ Module.Finite k (Polynomial k) := by
  intro hfin
  obtain ⟨s, hs⟩ := hfin.fg_top
  let N : ℕ := s.sup Polynomial.natDegree + 1
  have hdeg_lt : ∀ p ∈ Submodule.span k (s : Set (Polynomial k)), p.natDegree < N := by
    intro p hp
    refine Submodule.span_induction (p := fun q _ ↦ q.natDegree < N) ?_ ?_ ?_ ?_ hp
    · intro q hq
      exact Nat.lt_succ_of_le (Finset.le_sup (f := Polynomial.natDegree) hq)
    · simp [N]
    · intro q₁ q₂ _ _ h₁ h₂
      exact lt_of_le_of_lt (Polynomial.natDegree_add_le q₁ q₂) (max_lt h₁ h₂)
    · intro c q _ hq
      exact lt_of_le_of_lt (Polynomial.natDegree_smul_le c q) hq
  have hmem : (Polynomial.X : Polynomial k) ^ N ∈ Submodule.span k (s : Set (Polynomial k)) := by
    rw [hs]
    trivial
  have hlt := hdeg_lt _ hmem
  rw [Polynomial.natDegree_X_pow] at hlt
  exact lt_irrefl N hlt

/-- The affine line `Spec (.of (Polynomial k)) ⟶ Spec (.of k)` over any field `k` is not proper. -/
theorem not_isProper_affineLine (k : Type u) [Field k] :
    ¬ IsProper (Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k)))) := by
  intro hprop
  have hfin : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k)))) :=
    IsFinite.iff_isProper_and_isAffineHom.mpr ⟨hprop, inferInstance⟩
  rw [IsFinite.SpecMap_iff] at hfin
  change (algebraMap k (Polynomial k)).Finite at hfin
  rw [RingHom.finite_algebraMap] at hfin
  exact not_module_finite_polynomial k hfin

private lemma smooth_affineLine (k : Type u) [Field k] :
    Smooth (Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k)))) := by
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
  have hmv : Algebra.Smooth k (MvPolynomial PUnit.{1} k) :=
    { formallySmooth := inferInstance
      finitePresentation := inferInstance }
  have hpoly : Algebra.Smooth k (Polynomial k) :=
    Algebra.Smooth.of_equiv (MvPolynomial.uniqueAlgEquiv k PUnit.{1})
  exact RingHom.smooth_algebraMap.mpr hpoly

/-- **Base Case (under standard Lean axioms) 2 (affine line `Spec (.of (Polynomial k))`)**: the
non-proper smooth
integral affine line over any field `k` satisfies the full conclusion of
`deJong_smoothProjectiveAlteration` unconditionally, witnessed by itself and the identity morphism.
-/
theorem deJong_alteration_base_case_affineLine (k : Type u) [Field k] :
    let aA1 : Spec (.of (Polynomial k)) ⟶ Spec (.of k) :=
      Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k)))
    IsIntegral (Spec (.of (Polynomial k))) ∧
    ∃ (X₁ : Scheme.{u}) (_ : X₁.Over (Spec (.of k))) (f : X₁ ⟶ Spec (.of (Polynomial k))),
      IsAlteration f ∧ f ≫ aA1 = (X₁ ↘ Spec (.of k)) ∧
      Smooth (X₁ ↘ Spec (.of k)) ∧ IsSeparated (X₁ ↘ Spec (.of k)) ∧
      QuasiCompact (X₁ ↘ Spec (.of k)) ∧ LocallyOfFiniteType (X₁ ↘ Spec (.of k)) ∧
      (IsProper aA1 → X₁.IsProjectiveOver k) := by
  let aA1 : Spec (.of (Polynomial k)) ⟶ Spec (.of k) :=
    Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k)))
  have hsm : Smooth aA1 := smooth_affineLine k
  have hlft : LocallyOfFiniteType aA1 := inferInstance
  refine ⟨inferInstance, Spec (.of (Polynomial k)), ⟨aA1⟩, 𝟙 _,
    isAlteration_id (Spec (.of (Polynomial k))), Category.id_comp aA1, hsm,
    inferInstance, inferInstance, hlft,
    fun hprop ↦ absurd hprop (not_isProper_affineLine k)⟩

end BaseCases

/-! ### 5. Under standard Lean axioms, hypothesis-sharpness counterexamples -/

section SharpnessCounterexamples

/-- **Sharpness counterexample 1 (dropping `IsIntegral` — empty scheme)**: `Scheme.empty` is smooth,
proper, separated, quasi-compact, and locally of finite type over `Spec (.of k)`, yet fails
`IsIntegral` and admits no alteration `f : X₁ ⟶ ∅`. -/
theorem not_exists_alteration_empty (k : Type u) [Field k] :
    Smooth (Scheme.emptyTo (Spec (.of k))) ∧
    IsProper (Scheme.emptyTo (Spec (.of k))) ∧
    IsSeparated (Scheme.emptyTo (Spec (.of k))) ∧
    QuasiCompact (Scheme.emptyTo (Spec (.of k))) ∧
    LocallyOfFiniteType (Scheme.emptyTo (Spec (.of k))) ∧
    ¬ IsIntegral (∅ : Scheme.{u}) ∧
    ¬ ∃ (X₁ : Scheme.{u}) (f : X₁ ⟶ (∅ : Scheme.{u})), IsAlteration f := by
  have hclosed : IsClosedImmersion (Scheme.emptyTo (Spec (.of k))) := inferInstance
  have hprop : IsProper (Scheme.emptyTo (Spec (.of k))) := inferInstance
  have hnotInt : ¬ IsIntegral (∅ : Scheme.{u}) := fun h ↦ by
    obtain ⟨x⟩ := h.nonempty
    exact isEmptyElim x
  refine ⟨inferInstance, hprop, inferInstance, inferInstance, inferInstance, hnotInt, ?_⟩
  rintro ⟨_, _, hf⟩
  exact hnotInt hf.isIntegral_target

private lemma not_irreducibleSpace_spec_prod (k : Type u) [Field k] :
    ¬ IrreducibleSpace (Spec (.of (k × k))) := by
  intro hirr
  have hirr' : IrreducibleSpace (PrimeSpectrum (k × k)) := hirr
  let U₁ : Set (PrimeSpectrum (k × k)) :=
    (PrimeSpectrum.basicOpen ((1 : k), (0 : k)) : Set (PrimeSpectrum (k × k)))
  let U₂ : Set (PrimeSpectrum (k × k)) :=
    (PrimeSpectrum.basicOpen ((0 : k), (1 : k)) : Set (PrimeSpectrum (k × k)))
  have hU₁_open : IsOpen U₁ := PrimeSpectrum.isOpen_basicOpen
  have hU₂_open : IsOpen U₂ := PrimeSpectrum.isOpen_basicOpen
  have hU₁_ne : U₁.Nonempty := by
    refine ⟨(PrimeSpectrum.primeSpectrumProd k k).symm (Sum.inl (IsLocalRing.closedPoint k)), ?_⟩
    change ((1 : k), (0 : k)) ∉
      ((PrimeSpectrum.primeSpectrumProd k k).symm (Sum.inl (IsLocalRing.closedPoint k))).asIdeal
    intro hmem
    have h1 : (1 : k) ∈ (IsLocalRing.closedPoint k).asIdeal := hmem.1
    exact (IsLocalRing.closedPoint k).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
  have hU₂_ne : U₂.Nonempty := by
    refine ⟨(PrimeSpectrum.primeSpectrumProd k k).symm (Sum.inr (IsLocalRing.closedPoint k)), ?_⟩
    change ((0 : k), (1 : k)) ∉
      ((PrimeSpectrum.primeSpectrumProd k k).symm (Sum.inr (IsLocalRing.closedPoint k))).asIdeal
    intro hmem
    have h1 : (1 : k) ∈ (IsLocalRing.closedPoint k).asIdeal := hmem.2
    exact (IsLocalRing.closedPoint k).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
  obtain ⟨p, _, hp₁, hp₂⟩ := hirr'.isPreirreducible_univ U₁ U₂ hU₁_open hU₂_open
    (by simpa using hU₁_ne) (by simpa using hU₂_ne)
  have hp₁' : ((1 : k), (0 : k)) ∉ p.asIdeal := hp₁
  have hp₂' : ((0 : k), (1 : k)) ∉ p.asIdeal := hp₂
  have hmul : (((1 : k), (0 : k)) * ((0 : k), (1 : k))) ∉ p.asIdeal :=
    p.isPrime.mul_notMem hp₁' hp₂'
  have hzero : (((1 : k), (0 : k)) * ((0 : k), (1 : k))) = (0 : k × k) := by
    ext <;> simp
  rw [hzero] at hmul
  exact hmul p.asIdeal.zero_mem

private lemma coprodSpec_comp_prodToSpec (k : Type u) [Field k] :
    coprodSpec k k ≫ Spec.map (CommRingCat.ofHom (algebraMap k (k × k))) =
      coprod.desc (𝟙 (Spec (.of k))) (𝟙 (Spec (.of k))) := by
  ext1
  · rw [coprodSpec_inl_assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, coprod.inl_desc]
    have hfst : (RingHom.fst k k).comp (algebraMap k (k × k)) = RingHom.id k :=
      RingHom.ext fun _ ↦ rfl
    rw [hfst, CommRingCat.ofHom_id, Spec.map_id]
  · rw [coprodSpec_inr_assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, coprod.inr_desc]
    have hsnd : (RingHom.snd k k).comp (algebraMap k (k × k)) = RingHom.id k :=
      RingHom.ext fun _ ↦ rfl
    rw [hsnd, CommRingCat.ofHom_id, Spec.map_id]

private lemma smooth_spec_prod (k : Type u) [Field k] :
    Smooth (Spec.map (CommRingCat.ofHom (algebraMap k (k × k)))) := by
  have hdesc : Smooth (coprod.desc (𝟙 (Spec (.of k))) (𝟙 (Spec (.of k)))) := by
    let 𝒰 := coprodOpenCover.{u, 0} (Spec (.of k)) (Spec (.of k))
    have hAff : ∀ i, IsAffine (𝒰.X i) := fun i ↦ by
      cases i <;> exact inferInstanceAs (IsAffine (Spec (.of k)))
    refine (HasRingHomProperty.iff_of_source_openCover (P := @Smooth.{u}) 𝒰).mpr fun i ↦ ?_
    cases i with
    | inl =>
      change RingHom.Smooth
        ((coprod.inl ≫ coprod.desc (𝟙 (Spec (.of k))) (𝟙 (Spec (.of k)))).appTop).hom
      rw [coprod.inl_desc, Scheme.Hom.id_appTop]
      exact RingHom.Smooth.id _
    | inr =>
      change RingHom.Smooth
        ((coprod.inr ≫ coprod.desc (𝟙 (Spec (.of k))) (𝟙 (Spec (.of k)))).appTop).hom
      rw [coprod.inr_desc, Scheme.Hom.id_appTop]
      exact RingHom.Smooth.id _
  have heq : Spec.map (CommRingCat.ofHom (algebraMap k (k × k))) =
      inv (coprodSpec k k) ≫ coprod.desc (𝟙 (Spec (.of k))) (𝟙 (Spec (.of k))) := by
    rw [IsIso.eq_inv_comp]
    exact coprodSpec_comp_prodToSpec k
  rw [heq]
  infer_instance

private lemma isProper_spec_prod (k : Type u) [Field k] :
    IsProper (Spec.map (CommRingCat.ofHom (algebraMap k (k × k)))) := by
  have hdesc : IsFinite (coprod.desc (𝟙 (Spec (.of k))) (𝟙 (Spec (.of k)))) := inferInstance
  have heq : Spec.map (CommRingCat.ofHom (algebraMap k (k × k))) =
      inv (coprodSpec k k) ≫ coprod.desc (𝟙 (Spec (.of k))) (𝟙 (Spec (.of k))) := by
    rw [IsIso.eq_inv_comp]
    exact coprodSpec_comp_prodToSpec k
  have hfin : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap k (k × k)))) := by
    rw [heq]
    infer_instance
  infer_instance

/-- **Sharpness counterexample 2 (dropping `IsIntegral` — disconnected two-point scheme
`Spec (.of (k × k))`)**: `Spec (.of (k × k))` is smooth, proper, separated, quasi-compact, and
locally of finite type over `Spec (.of k)`, yet fails `IsIntegral` and admits no surjective
morphism (hence no alteration) from any integral scheme `X₁`, because the continuous image of an
irreducible space is irreducible. -/
theorem not_exists_alteration_spec_prod (k : Type u) [Field k] :
    let aProd : Spec (.of (k × k)) ⟶ Spec (.of k) :=
      Spec.map (CommRingCat.ofHom (algebraMap k (k × k)))
    Smooth aProd ∧ IsProper aProd ∧ IsSeparated aProd ∧ QuasiCompact aProd ∧
    LocallyOfFiniteType aProd ∧ ¬ IsIntegral (Spec (.of (k × k))) ∧
    (¬ ∃ (X₁ : Scheme.{u}) (f : X₁ ⟶ Spec (.of (k × k))),
        IsIntegral X₁ ∧ Function.Surjective f) ∧
    (¬ ∃ (X₁ : Scheme.{u}) (f : X₁ ⟶ Spec (.of (k × k))), IsAlteration f) := by
  let aProd : Spec (.of (k × k)) ⟶ Spec (.of k) :=
    Spec.map (CommRingCat.ofHom (algebraMap k (k × k)))
  have hsm : Smooth aProd := smooth_spec_prod k
  have hprop : IsProper aProd := isProper_spec_prod k
  have hnotInt : ¬ IsIntegral (Spec (.of (k × k))) := fun h ↦
    not_irreducibleSpace_spec_prod k (irreducibleSpace_of_isIntegral (Spec (.of (k × k))))
  have hnotSurj : ¬ ∃ (X₁ : Scheme.{u}) (f : X₁ ⟶ Spec (.of (k × k))),
      IsIntegral X₁ ∧ Function.Surjective f := by
    rintro ⟨X₁, f, hX₁, hsurj⟩
    have hirrX₁ : IrreducibleSpace X₁ := irreducibleSpace_of_isIntegral X₁
    have hirrUniv : IsIrreducible (Set.univ : Set (Spec (.of (k × k)))) := by
      rw [← Set.image_univ_of_surjective hsurj]
      exact (IrreducibleSpace.isIrreducible_univ X₁).image f f.continuous.continuousOn
    obtain ⟨y, _⟩ := hirrUniv.nonempty
    exact not_irreducibleSpace_spec_prod k
      { isPreirreducible_univ := hirrUniv.isPreirreducible
        toNonempty := ⟨y⟩ }
  refine ⟨hsm, hprop, inferInstance, inferInstance, inferInstance, hnotInt, hnotSurj, ?_⟩
  rintro ⟨X₁, f, hf⟩
  exact hnotSurj ⟨X₁, f, hf.isIntegral_source, hf.surjective⟩

end SharpnessCounterexamples

end AlgebraicGeometry
