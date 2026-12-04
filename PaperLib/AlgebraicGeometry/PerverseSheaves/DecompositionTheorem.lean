module

public import PaperLib.AlgebraicGeometry.Analytification.ProjectiveSpace
public import PaperLib.AlgebraicGeometry.PerverseSheaves.DecompositionTheorem.FormallySplit
public import PaperLib.AlgebraicGeometry.PerverseSheaves.WeilPurity

/-!
# The BBDG Decomposition Theorem: Base Cases and Hypothesis Sharpness

Building on `DecompositionTheorem.FormallySplit` (semisimple objects, formally split complexes,
semisimple complexes relative to a $t$-structure, and derived-category witnesses) and `WeilPurity`
(algebraically closed $\ell$-adic cohomology, geometric Frobenius endomorphisms, and $\iota$-weight
bounds), this module establishes Frobenius invariance of pullback kernels on $\ell$-adic cohomology,
unconditional base-case witnesses for Frobenius-equivariant retraction and top-weight kernel bounds
(for sectioned morphisms, isomorphisms, and projective space over a finite field), and
hypothesis-sharpness counterexamples showing that surjectivity cannot be omitted.

## Main declarations

* `PaperLib.AlgebraicGeometry.ellAdicCohomologyAlgClosedPullback_ker_invariant`
* `PaperLib.AlgebraicGeometry.bbdg_base_case_of_section`,
  `PaperLib.AlgebraicGeometry.bbdg_base_case_isIso`,
  `PaperLib.AlgebraicGeometry.projectiveSpaceOriginSection`,
  `PaperLib.AlgebraicGeometry.projectiveSpaceOriginSection_def`,
  `PaperLib.AlgebraicGeometry.projectiveSpaceOriginSection_comp_over`,
  `PaperLib.AlgebraicGeometry.bbdg_base_case_projectiveSpace_to_spec`
* `PaperLib.AlgebraicGeometry.isProper_emptyToSpec`,
  `PaperLib.AlgebraicGeometry.smooth_emptyToSpec`,
  `PaperLib.AlgebraicGeometry.not_exists_retraction_emptyToSpec_zero`,
  `PaperLib.AlgebraicGeometry.not_hasIotaWeightsLE_ker_emptyToSpec_zero`
-/

public section

universe u

namespace PaperLib.AlgebraicGeometry

open _root_.AlgebraicGeometry CategoryTheory Limits

/-! ### 1. Frobenius invariance of the pullback kernel -/

section PullbackKerInvariant

/-- The kernel of the pullback on algebraically closed $\ell$-adic cohomology along the geometric
base change of any `k`-morphism `f : X ⟶ Y` (`f ≫ b = a`) is invariant under
`geometricFrobeniusEnd b ℓ n`. -/
theorem ellAdicCohomologyAlgClosedPullback_ker_invariant
    {k : Type u} [Field k] [Finite k] {X Y : Scheme.{u}}
    {a : X ⟶ Spec (.of k)} {b : Y ⟶ Spec (.of k)}
    (f : X ⟶ Y) (hf : f ≫ b = a) (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) :
    ∀ x ∈ LinearMap.ker ((geometricBaseChangeMap f hf).ellAdicCohomologyAlgClosedPullback ℓ n),
      geometricFrobeniusEnd b ℓ n x ∈
        LinearMap.ker ((geometricBaseChangeMap f hf).ellAdicCohomologyAlgClosedPullback ℓ n) := by
  intro x hx
  rw [LinearMap.mem_ker] at hx ⊢
  have hcomm := LinearMap.congr_fun
    (ellAdicCohomologyAlgClosedPullback_comm_geometricFrobeniusEnd f hf ℓ n) x
  simp only [LinearMap.comp_apply] at hcomm
  rw [hcomm, hx, map_zero]

end PullbackKerInvariant

/-! ### 2. Base-case witnesses and sharpness counterexamples -/

section BaseCasesAndSharpness

private lemma hasIotaWeightsLE_of_ker_eq_bot {E V : Type*} [Field E]
    [AddCommGroup V] [Module E V] {F : V →ₗ[E] V} {W : Submodule E V}
    (hW : ∀ x ∈ W, F x ∈ W) (hbot : W = ⊥) (ι : E →+* ℂ) (q d : ℕ) (w : ℤ) :
    Module.End.HasIotaWeightsLE ι q d w (F.restrict hW) := by
  intro α hα
  rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff] at hα
  obtain ⟨⟨v, hvW⟩, _, hv_ne⟩ := hα
  rw [hbot, Submodule.mem_bot] at hvW
  exact absurd (Subtype.ext hvW) hv_ne

/-- **Base Case (sectioned morphisms)**: any `k`-morphism `f : X ⟶ Y` (`f ≫ b = a`) admitting a
section `s : Y ⟶ X` (`s ≫ f = 𝟙 Y`) satisfies the BBDG Frobenius-equivariant retraction and
top-weight kernel conclusions unconditionally, with explicit retraction `s̄^*` and trivial kernel
`ker (f̄^*) = ⊥`. -/
theorem bbdg_base_case_of_section
    {k : Type u} [Field k] [Finite k] {X Y : Scheme.{u}}
    {a : X ⟶ Spec (.of k)} {b : Y ⟶ Spec (.of k)}
    (f : X ⟶ Y) (hf : f ≫ b = a) (s : Y ⟶ X) (hs : s ≫ f = 𝟙 Y)
    (ℓ : ℕ) [Fact ℓ.Prime] (ι : AlgebraicClosure ℚ_[ℓ] →+* ℂ) (n : ℕ) :
    let hs_over : s ≫ a = b := by rw [← hf, ← Category.assoc, hs, Category.id_comp]
    let r := (geometricBaseChangeMap s hs_over).ellAdicCohomologyAlgClosedPullback ℓ n
    r.comp ((geometricBaseChangeMap f hf).ellAdicCohomologyAlgClosedPullback ℓ n) = LinearMap.id ∧
    r.comp (geometricFrobeniusEnd a ℓ n) = (geometricFrobeniusEnd b ℓ n).comp r ∧
    LinearMap.ker ((geometricBaseChangeMap f hf).ellAdicCohomologyAlgClosedPullback ℓ n) = ⊥ ∧
    Module.End.HasIotaWeightsLE ι (Nat.card k) 1 ((n : ℤ) - 1)
      ((geometricFrobeniusEnd b ℓ n).restrict
        (ellAdicCohomologyAlgClosedPullback_ker_invariant f hf ℓ n)) := by
  have hs_over : s ≫ a = b := by rw [← hf, ← Category.assoc, hs, Category.id_comp]
  let r := (geometricBaseChangeMap s hs_over).ellAdicCohomologyAlgClosedPullback ℓ n
  have hcomp_id :
      geometricBaseChangeMap s hs_over ≫ geometricBaseChangeMap f hf =
        𝟙 (geometricBaseChange b) := by
    rw [← geometricBaseChangeMap_comp, ← geometricBaseChangeMap_id b]
    congr 1
  have hret : r.comp ((geometricBaseChangeMap f hf).ellAdicCohomologyAlgClosedPullback ℓ n) =
      LinearMap.id := by
    dsimp only [r]
    rw [← Scheme.Hom.ellAdicCohomologyAlgClosedPullback_comp, hcomp_id,
      Scheme.Hom.ellAdicCohomologyAlgClosedPullback_id]
  have hker : LinearMap.ker
      ((geometricBaseChangeMap f hf).ellAdicCohomologyAlgClosedPullback ℓ n) = ⊥ :=
    LinearMap.ker_eq_bot.mpr (Function.LeftInverse.injective fun y ↦ LinearMap.congr_fun hret y)
  exact ⟨hret,
    ellAdicCohomologyAlgClosedPullback_comm_geometricFrobeniusEnd s hs_over ℓ n,
    hker, hasIotaWeightsLE_of_ker_eq_bot _ hker ι (Nat.card k) 1 ((n : ℤ) - 1)⟩

/-- **Base Case 1 (isomorphisms)**: for any isomorphism `f : X ⟶ Y` over `Spec (.of k)`,
`(inv f)̄^*` is an explicit Frobenius-equivariant retraction of `f̄^*` and `ker (f̄^*) = ⊥`
vacuously has $\iota$-punctual weights `≤ n - 1`. -/
theorem bbdg_base_case_isIso
    {k : Type u} [Field k] [Finite k] {X Y : Scheme.{u}}
    {a : X ⟶ Spec (.of k)} {b : Y ⟶ Spec (.of k)}
    (f : X ⟶ Y) (hf : f ≫ b = a) [IsIso f]
    (ℓ : ℕ) [Fact ℓ.Prime] (ι : AlgebraicClosure ℚ_[ℓ] →+* ℂ) (n : ℕ) :
    let hinv : inv f ≫ a = b := by rw [← hf, IsIso.inv_hom_id_assoc]
    let r := (geometricBaseChangeMap (inv f) hinv).ellAdicCohomologyAlgClosedPullback ℓ n
    r.comp ((geometricBaseChangeMap f hf).ellAdicCohomologyAlgClosedPullback ℓ n) = LinearMap.id ∧
    r.comp (geometricFrobeniusEnd a ℓ n) = (geometricFrobeniusEnd b ℓ n).comp r ∧
    LinearMap.ker ((geometricBaseChangeMap f hf).ellAdicCohomologyAlgClosedPullback ℓ n) = ⊥ ∧
    Module.End.HasIotaWeightsLE ι (Nat.card k) 1 ((n : ℤ) - 1)
      ((geometricFrobeniusEnd b ℓ n).restrict
        (ellAdicCohomologyAlgClosedPullback_ker_invariant f hf ℓ n)) :=
  bbdg_base_case_of_section f hf (inv f) (IsIso.inv_hom_id f) ℓ ι n

/-- The canonical `k`-rational origin section `[1 : 0 : … : 0] : Spec (.of k) ⟶ projectiveSpace k d`
lying in the `0`-th standard affine chart `D₊(Z₀)`. -/
@[expose] noncomputable def projectiveSpaceOriginSection (k : Type u) [CommRing k] (d : ℕ) :
    Spec (.of k) ⟶ projectiveSpace k d :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (0 : Fin d → k)).toRingHom) ≫
    (projectiveSpaceChartIsoSpec k d 0).inv ≫
    projectiveSpaceChartι k d 0

/-- Definitional expansion of `PaperLib.AlgebraicGeometry.projectiveSpaceOriginSection`. -/
theorem projectiveSpaceOriginSection_def (k : Type u) [CommRing k] (d : ℕ) :
    projectiveSpaceOriginSection k d =
      Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (0 : Fin d → k)).toRingHom) ≫
        (projectiveSpaceChartIsoSpec k d 0).inv ≫
        projectiveSpaceChartι k d 0 := rfl

/-- The origin section is a section of the structure morphism `ℙ^d_k ↘ Spec k`. -/
@[simp]
theorem projectiveSpaceOriginSection_comp_over (k : Type u) [CommRing k] (d : ℕ) :
    projectiveSpaceOriginSection k d ≫ (projectiveSpace k d ↘ Spec (.of k)) =
      𝟙 (Spec (.of k)) := by
  rw [projectiveSpaceOriginSection_def, Category.assoc, Category.assoc,
    comp_over (projectiveSpaceChartι k d 0) (Spec (.of k)),
    comp_over (projectiveSpaceChartIsoSpec k d 0).inv (Spec (.of k)),
    specOverSpec_over, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have hcomp : (MvPolynomial.aeval (0 : Fin d → k)).toRingHom.comp
      (algebraMap k (MvPolynomial (Fin d) k)) = RingHom.id k :=
    RingHom.ext fun c ↦ MvPolynomial.aeval_C (0 : Fin d → k) c
  rw [hcomp, CommRingCat.ofHom_id, Spec.map_id]

/-- **Base Case 2 (projective space `ℙ^d_k → Spec k`)**: for every `d : ℕ`, the structure
morphism `projectiveSpace k d ↘ Spec (.of k)` is surjective and satisfies the BBDG
Frobenius-equivariant retraction and top-weight kernel conclusions unconditionally via the explicit
origin section `projectiveSpaceOriginSection k d`. -/
theorem bbdg_base_case_projectiveSpace_to_spec
    (k : Type u) [Field k] [Finite k] (d : ℕ) (ℓ : ℕ) [Fact ℓ.Prime]
    (ι : AlgebraicClosure ℚ_[ℓ] →+* ℂ) (n : ℕ) :
    let f := projectiveSpace k d ↘ Spec (.of k)
    let hs : projectiveSpaceOriginSection k d ≫ f = 𝟙 (Spec (.of k)) :=
      projectiveSpaceOriginSection_comp_over k d
    let r :=
      (geometricBaseChangeMap (projectiveSpaceOriginSection k d)
        hs).ellAdicCohomologyAlgClosedPullback ℓ n
    Function.Surjective f ∧
    r.comp ((geometricBaseChangeMap f
      (Category.comp_id f)).ellAdicCohomologyAlgClosedPullback ℓ n) = LinearMap.id ∧
    r.comp (geometricFrobeniusEnd f ℓ n) =
      (geometricFrobeniusEnd (𝟙 (Spec (.of k))) ℓ n).comp r ∧
    LinearMap.ker ((geometricBaseChangeMap f
      (Category.comp_id f)).ellAdicCohomologyAlgClosedPullback ℓ n) = ⊥ ∧
    Module.End.HasIotaWeightsLE ι (Nat.card k) 1 ((n : ℤ) - 1)
      ((geometricFrobeniusEnd (𝟙 (Spec (.of k))) ℓ n).restrict
        (ellAdicCohomologyAlgClosedPullback_ker_invariant f (Category.comp_id f) ℓ n)) := by
  let f := projectiveSpace k d ↘ Spec (.of k)
  exact ⟨fun y ↦ ⟨projectiveSpaceOriginSection k d y,
      congrArg (fun g : Spec (.of k) ⟶ Spec (.of k) ↦ g y)
        (projectiveSpaceOriginSection_comp_over k d)⟩,
    bbdg_base_case_of_section f (Category.comp_id f) (projectiveSpaceOriginSection k d)
      (projectiveSpaceOriginSection_comp_over k d) ℓ ι n⟩

private lemma isEmpty_spec_punit : IsEmpty (Spec (.of PUnit.{u + 1})) :=
  ⟨fun x ↦ x.asIdeal.ne_top_iff_one.mp x.isPrime.ne_top
    (Subsingleton.elim (1 : PUnit.{u + 1}) 0 ▸ x.asIdeal.zero_mem)⟩

private lemma subsingleton_ellAdicCohomologyAlgClosed_emptyToSpec (k : Type u) [Field k]
    (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) :
    Subsingleton ((geometricBaseChange (emptyToSpec k)).EllAdicCohomologyAlgClosed ℓ n) := by
  have : IsEmpty (geometricBaseChange (emptyToSpec k)) :=
    ⟨fun x ↦ isEmpty_spec_punit.false
      ((pullback.fst (emptyToSpec k)
        (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))) x)⟩
  exact Scheme.instSubsingletonEllAdicCohomologyAlgClosedOfIsEmpty _ _ _

/-- `emptyToSpec k : Spec (.of PUnit) ⟶ Spec (.of k)` is a proper morphism. -/
theorem isProper_emptyToSpec (k : Type u) [CommRing k] : IsProper (emptyToSpec k) := by
  have : IsEmpty (Spec (.of PUnit.{u + 1})) := isEmpty_spec_punit
  have : IsClosedImmersion (emptyToSpec k) := inferInstance
  infer_instance

/-- `emptyToSpec k : Spec (.of PUnit) ⟶ Spec (.of k)` is an open immersion, hence smooth. -/
theorem smooth_emptyToSpec (k : Type u) [CommRing k] : Smooth (emptyToSpec k) := by
  have hsurj : Function.Surjective
      (CommRingCat.ofHom
        { toFun := fun _ : k ↦ PUnit.unit, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
          map_zero' := rfl, map_add' := fun _ _ ↦ rfl }).hom :=
    fun _ ↦ ⟨0, Subsingleton.elim _ _⟩
  have : IsOpenImmersion (emptyToSpec k) := by
    rw [emptyToSpec_def, isOpenImmersion_SpecMap_iff_of_surjective _ hsurj]
    exact ⟨1, by simp [IsIdempotentElem], by ext x; simp⟩
  infer_instance

private lemma nontrivial_ellAdicCohomologyAlgClosed_zero_spec_field (k : Type u) [Field k]
    (ℓ : ℕ) [Fact ℓ.Prime] :
    Nontrivial ((geometricBaseChange (𝟙 (Spec (.of k)))).EllAdicCohomologyAlgClosed ℓ 0) :=
  ((Scheme.ellAdicCohomologyAlgClosedIsoOfIso (geometricBaseChangeSpecFieldIso k) ℓ 0).symm.trans
    (Scheme.ellAdicCohomologyAlgClosedZeroSpecFieldLinearEquiv (AlgebraicClosure k) ℓ)
    ).symm.injective.nontrivial

/-- **Sharpness counterexample 1 (dropping surjectivity in direct-summand splitting)**:
`emptyToSpec k` is proper and smooth between smooth proper `k`-schemes yet fails surjectivity, and
no linear retraction of `(emptyToSpec k)̄^*` exists in degree `0`. -/
theorem not_exists_retraction_emptyToSpec_zero
    (k : Type u) [Field k] (ℓ : ℕ) [Fact ℓ.Prime] :
    IsProper (emptyToSpec k) ∧ Smooth (emptyToSpec k) ∧
    ¬ Function.Surjective (emptyToSpec k) ∧
    ¬ ∃ r : (geometricBaseChange (emptyToSpec k)).EllAdicCohomologyAlgClosed ℓ 0 →ₗ[
            AlgebraicClosure ℚ_[ℓ]]
          (geometricBaseChange (𝟙 (Spec (.of k)))).EllAdicCohomologyAlgClosed ℓ 0,
      r.comp ((geometricBaseChangeMap (emptyToSpec k)
        (Category.comp_id (emptyToSpec k))).ellAdicCohomologyAlgClosedPullback ℓ 0) =
        LinearMap.id := by
  refine ⟨isProper_emptyToSpec k, smooth_emptyToSpec k, ?_, ?_⟩
  · intro hsurj
    obtain ⟨x, _⟩ := hsurj (IsLocalRing.closedPoint k)
    exact isEmpty_spec_punit.false x
  · rintro ⟨r, hret⟩
    have := subsingleton_ellAdicCohomologyAlgClosed_emptyToSpec k ℓ 0
    have := nontrivial_ellAdicCohomologyAlgClosed_zero_spec_field k ℓ
    obtain ⟨v, hv⟩ := exists_ne
      (0 : (geometricBaseChange (𝟙 (Spec (.of k)))).EllAdicCohomologyAlgClosed ℓ 0)
    have h1 := LinearMap.congr_fun hret v
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1
    have h0 : (geometricBaseChangeMap (emptyToSpec k)
        (Category.comp_id (emptyToSpec k))).ellAdicCohomologyAlgClosedPullback ℓ 0 v = 0 :=
      Subsingleton.elim _ _
    rw [h0, map_zero] at h1
    exact hv h1.symm

/-- **Sharpness counterexample 2 (dropping surjectivity in the top-weight kernel bound)**: for
`emptyToSpec k`, the degree-`0` kernel of `(emptyToSpec k)̄^*` is all of
$H^0(\mathrm{Spec}\,\overline{k}, \overline{\mathbb{Q}}_\ell)$ and has Frobenius eigenvalue `1`,
violating `HasIotaWeightsLE ι (Nat.card k) 1 (0 - 1)`. -/
theorem not_hasIotaWeightsLE_ker_emptyToSpec_zero
    (k : Type u) [Field k] [Finite k] (ℓ : ℕ) [Fact ℓ.Prime]
    (ι : AlgebraicClosure ℚ_[ℓ] →+* ℂ) :
    ¬ Module.End.HasIotaWeightsLE ι (Nat.card k) 1 (((0 : ℕ) : ℤ) - 1)
      ((geometricFrobeniusEnd (𝟙 (Spec (.of k))) ℓ 0).restrict
        (ellAdicCohomologyAlgClosedPullback_ker_invariant
          (emptyToSpec k) (Category.comp_id (emptyToSpec k)) ℓ 0)) := by
  intro hle
  have := subsingleton_ellAdicCohomologyAlgClosed_emptyToSpec k ℓ 0
  have := nontrivial_ellAdicCohomologyAlgClosed_zero_spec_field k ℓ
  obtain ⟨v, hv⟩ := exists_ne
    (0 : (geometricBaseChange (𝟙 (Spec (.of k)))).EllAdicCohomologyAlgClosed ℓ 0)
  have hv_mem : v ∈ LinearMap.ker ((geometricBaseChangeMap (emptyToSpec k)
      (Category.comp_id (emptyToSpec k))).ellAdicCohomologyAlgClosedPullback ℓ 0) :=
    Subsingleton.elim _ _
  have hFrob : geometricFrobeniusEnd (𝟙 (Spec (.of k))) ℓ 0 = LinearMap.id := by
    rw [geometricFrobeniusEnd_def, geometricFrobenius_spec_field,
      Scheme.Hom.ellAdicCohomologyAlgClosedPullback_id]
  have heig1 : Module.End.HasEigenvalue
      ((geometricFrobeniusEnd (𝟙 (Spec (.of k))) ℓ 0).restrict
        (ellAdicCohomologyAlgClosedPullback_ker_invariant
          (emptyToSpec k) (Category.comp_id (emptyToSpec k)) ℓ 0)) 1 := by
    rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff]
    refine ⟨⟨v, hv_mem⟩, ?_, fun h0 ↦ hv (congrArg Subtype.val h0)⟩
    rw [Module.End.mem_eigenspace_iff]
    apply Subtype.ext
    change geometricFrobeniusEnd (𝟙 (Spec (.of k))) ℓ 0 v = (1 : AlgebraicClosure ℚ_[ℓ]) • v
    rw [hFrob, LinearMap.id_apply, one_smul]
  have h1 := hle 1 heig1
  rw [map_one, norm_one] at h1
  have hq : (1 : ℝ) < (Nat.card k : ℝ) := by exact_mod_cast (Finite.one_lt_card (α := k))
  have hlt : (Nat.card k : ℝ) ^ (((1 : ℕ) : ℝ) * ((((0 : ℕ) : ℤ) - 1 : ℤ) : ℝ) / 2) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hq (by norm_num)
  exact not_lt_of_ge h1 hlt

end BaseCasesAndSharpness

end PaperLib.AlgebraicGeometry
