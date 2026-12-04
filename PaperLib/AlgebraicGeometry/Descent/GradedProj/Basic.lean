module

public import PaperLib.AlgebraicGeometry.Descent.GradedProj.ScalarExt
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.BaseChange
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.DescentDatum

/-!
# Intrinsic Scheme Descent Datum on Projective Spectra

We construct the intrinsic scheme descent datum `D.proj ℬ` on $\mathrm{Proj}(\mathcal{B}) \to
\mathrm{Spec}(S)$ over $\mathrm{Spec}(S) \to \mathrm{Spec}(R)$ attached to an arbitrary graded
algebra descent datum $D$ on an $\mathbb{N}$-graded $S$-algebra $(B, \mathcal{B})$ (without any
flatness assumption on $S$ over $R$), together with the scalar-restriction isomorphism
`projRestrictScalarsIso`, the action-space fiber-product identification `projActionIso`, and
contravariant functoriality `Hom.proj`.

## Main declarations

* `TauCeti.Algebra.DescentDatum.projRestrictScalarsIso`: canonical scheme isomorphism between
  $\mathrm{Proj}$ of $\mathcal{B}$ restricted to $R$ and $\mathrm{Proj}(\mathcal{B})$.
* `TauCeti.Algebra.DescentDatum.isPullback_proj_leftScalar`,
  `TauCeti.Algebra.DescentDatum.projActionIso`: fiber-product identification
  $\mathrm{Proj}(S \otimes_R \mathcal{B}) \cong \mathrm{Spec}(S) \times_{\mathrm{Spec}(R)}
  \mathrm{Proj}(\mathcal{B})$.
* `TauCeti.Algebra.DescentDatum.proj`: intrinsic scheme descent datum on
  $\mathrm{Proj}(\mathcal{B})$ relative to $\mathrm{Spec}(S) \to \mathrm{Spec}(R)$.
* `TauCeti.Algebra.DescentDatum.Hom.proj`, `TauCeti.Algebra.DescentDatum.Hom.id_proj`,
  `TauCeti.Algebra.DescentDatum.Hom.comp_proj`: contravariant functoriality of `D.proj` on graded
  morphisms of algebra descent data.
-/

public section

open CategoryTheory Limits AlgebraicGeometry
open scoped TensorProduct

namespace TauCeti.Algebra.DescentDatum

universe u

@[reassoc] private theorem map_toSpecCoeff_of_gradedAlgHom {S B C : Type u} [CommRing S]
    [CommRing B] [Algebra S B] [CommRing C] [Algebra S C] {ℬ : ℕ → Submodule S B}
    {𝒞 : ℕ → Submodule S C} [GradedAlgebra ℬ] [GradedAlgebra 𝒞] (φ : ℬ →ₐᵍ[S] 𝒞)
    (hφ : HomogeneousIdeal.irrelevant 𝒞 ≤ (HomogeneousIdeal.irrelevant ℬ).map φ.toGradedRingHom) :
    Proj.map φ.toGradedRingHom hφ ≫ Proj.toSpecCoeff ℬ = Proj.toSpecCoeff 𝒞 :=
  Proj.map_toSpecCoeff ℬ φ.toGradedRingHom hφ fun s ↦ Subtype.ext <| by
    change φ (algebraMap S (ℬ 0) s : B) = (algebraMap S (𝒞 0) s : C)
    rw [SetLike.GradeZero.coe_algebraMap, SetLike.GradeZero.coe_algebraMap]; exact φ.commutes s

section ProjDescent

variable {R S B : Type u} [CommRing R] [CommRing S] [Algebra R S]
  [CommRing B] [Algebra R B] [Algebra S B] [IsScalarTower R S B]

variable (R) in
private noncomputable def gradedRestrictScalarsId (ℬ : ℕ → Submodule S B) :
    ℬ →+*ᵍ fun n ↦ (ℬ n).restrictScalars R where toRingHom := RingHom.id B; map_mem := id

variable (R) in
private noncomputable def gradedUnrestrictScalarsId (ℬ : ℕ → Submodule S B) :
    (fun n ↦ (ℬ n).restrictScalars R) →+*ᵍ ℬ where toRingHom := RingHom.id B; map_mem := id

variable (R) in
private theorem rightInverse_gradedRestrictScalarsId (ℬ : ℕ → Submodule S B) :
    Function.RightInverse (gradedUnrestrictScalarsId R ℬ) (gradedRestrictScalarsId R ℬ) :=
  fun _ ↦ rfl

variable (R) in
private theorem leftInverse_gradedRestrictScalarsId (ℬ : ℕ → Submodule S B) :
    Function.LeftInverse (gradedUnrestrictScalarsId R ℬ) (gradedRestrictScalarsId R ℬ) :=
  fun _ ↦ rfl

variable (R) in
/-- Canonical scheme isomorphism between `Proj` of `ℬ` restricted to `R` and `Proj ℬ`. -/
noncomputable def projRestrictScalarsIso (ℬ : ℕ → Submodule S B) [GradedAlgebra ℬ] :
    Proj (fun n ↦ (ℬ n).restrictScalars R) ≅ Proj ℬ :=
  Proj.mapIso (gradedRestrictScalarsId R ℬ) (gradedUnrestrictScalarsId R ℬ)
    (rightInverse_gradedRestrictScalarsId R ℬ) (leftInverse_gradedRestrictScalarsId R ℬ)

variable (R) in
/-- The forward morphism of `projRestrictScalarsIso R ℬ` is `Proj.map` of the identity
graded ring homomorphism. -/
theorem projRestrictScalarsIso_hom_eq (ℬ : ℕ → Submodule S B) [GradedAlgebra ℬ] :
    (projRestrictScalarsIso R ℬ).hom =
      Proj.map
        ({ toRingHom := RingHom.id B, map_mem := id } :
          ℬ →+*ᵍ fun n ↦ (ℬ n).restrictScalars R)
        (HomogeneousIdeal.irrelevant_le_map_of_surjective _ Function.surjective_id) :=
  Proj.mapIso_hom _ _ _ _

variable (R) in
/-- The inverse morphism of `projRestrictScalarsIso R ℬ` is `Proj.map` of the identity
graded ring homomorphism. -/
theorem projRestrictScalarsIso_inv_eq (ℬ : ℕ → Submodule S B) [GradedAlgebra ℬ] :
    (projRestrictScalarsIso R ℬ).inv =
      Proj.map
        ({ toRingHom := RingHom.id B, map_mem := id } :
          (fun n ↦ (ℬ n).restrictScalars R) →+*ᵍ ℬ)
        (HomogeneousIdeal.irrelevant_le_map_of_surjective _ Function.surjective_id) :=
  Proj.mapIso_inv _ _ _ _

variable (R) in
private theorem projRestrictScalarsIso_hom (ℬ : ℕ → Submodule S B) [GradedAlgebra ℬ] :
    (projRestrictScalarsIso R ℬ).hom =
      Proj.map (gradedRestrictScalarsId R ℬ)
        (HomogeneousIdeal.irrelevant_le_map_of_surjective _
          (rightInverse_gradedRestrictScalarsId R ℬ).surjective) := Proj.mapIso_hom _ _ _ _

variable (R) in
/-- Compatibility of `projRestrictScalarsIso R ℬ` with the structure morphisms to `Spec R`. -/
@[reassoc (attr := simp)]
theorem projRestrictScalarsIso_hom_toSpecCoeff (ℬ : ℕ → Submodule S B) [GradedAlgebra ℬ] :
    (projRestrictScalarsIso R ℬ).hom ≫ Proj.toSpecCoeff ℬ ≫ Spec.algebraMap R S =
      Proj.toSpecCoeff (fun n ↦ (ℬ n).restrictScalars R) := by
  let _ : CommRing ((ℬ 0).restrictScalars R) :=
    SetLike.GradeZero.instCommRing fun n ↦ (ℬ n).restrictScalars R
  rw [projRestrictScalarsIso_hom, Proj.toSpecCoeff_def, Proj.toSpecCoeff_def,
    Category.assoc, Proj.map_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  congr 2; apply CommRingCat.hom_ext; apply RingHom.ext; intro r; apply Subtype.ext
  exact (IsScalarTower.algebraMap_apply R S B r).symm

variable (R) in
/-- `Proj (leftScalarGrading R S ℬ)` is the scheme fiber product `Spec S ×_{Spec R} Proj ℬ`. -/
theorem isPullback_proj_leftScalar (ℬ : ℕ → Submodule S B) [GradedAlgebra ℬ] :
    IsPullback
      (Proj.toSpecCoeff (leftScalarGrading R S ℬ))
      (Proj.baseChangeProjection (fun n ↦ (ℬ n).restrictScalars R) S ≫
        (projRestrictScalarsIso R ℬ).hom)
      (Spec.algebraMap R S)
      (Proj.toSpecCoeff ℬ ≫ Spec.algebraMap R S) := by
  refine (Proj.isPullback_baseChange (fun n ↦ (ℬ n).restrictScalars R) S).flip.of_iso
    (Iso.refl _) (Iso.refl _) (projRestrictScalarsIso R ℬ) (Iso.refl _)
    (by simp) (by simp) (by simp) ?_
  rw [Iso.refl_hom, Category.comp_id]; exact (projRestrictScalarsIso_hom_toSpecCoeff R ℬ).symm

variable (R) in
/-- Canonical scheme isomorphism `Proj (leftScalarGrading R S ℬ) ≅ Spec S ×_{Spec R} Proj ℬ`. -/
noncomputable def projActionIso (ℬ : ℕ → Submodule S B) [GradedAlgebra ℬ] :
    Proj (leftScalarGrading R S ℬ) ≅
      pullback (Spec.algebraMap R S) (Proj.toSpecCoeff ℬ ≫ Spec.algebraMap R S) :=
  (isPullback_proj_leftScalar R ℬ).isoPullback

/-- Composing `(projActionIso R ℬ).hom` with the first pullback projection recovers the structure
morphism `Proj.toSpecCoeff (leftScalarGrading R S ℬ)`. -/
@[reassoc (attr := simp)] theorem projActionIso_hom_fst (ℬ : ℕ → Submodule S B) [GradedAlgebra ℬ] :
    (projActionIso R ℬ).hom ≫
        pullback.fst (Spec.algebraMap R S) (Proj.toSpecCoeff ℬ ≫ Spec.algebraMap R S) =
      Proj.toSpecCoeff (leftScalarGrading R S ℬ) :=
  IsPullback.isoPullback_hom_fst (isPullback_proj_leftScalar R ℬ)

/-- Composing `(projActionIso R ℬ).hom` with the second pullback projection recovers the base-change
projection followed by `(projRestrictScalarsIso R ℬ).hom`. -/
@[reassoc (attr := simp)] theorem projActionIso_hom_snd (ℬ : ℕ → Submodule S B) [GradedAlgebra ℬ] :
    (projActionIso R ℬ).hom ≫
        pullback.snd (Spec.algebraMap R S) (Proj.toSpecCoeff ℬ ≫ Spec.algebraMap R S) =
      Proj.baseChangeProjection (fun n ↦ (ℬ n).restrictScalars R) S ≫
        (projRestrictScalarsIso R ℬ).hom :=
  IsPullback.isoPullback_hom_snd (isPullback_proj_leftScalar R ℬ)

/-- Composing `(projActionIso R ℬ).inv` with `Proj.toSpecCoeff (leftScalarGrading R S ℬ)` recovers
the first pullback projection. -/
@[reassoc (attr := simp)]
theorem projActionIso_inv_toSpecCoeff (ℬ : ℕ → Submodule S B) [GradedAlgebra ℬ] :
    (projActionIso R ℬ).inv ≫ Proj.toSpecCoeff (leftScalarGrading R S ℬ) = pullback.fst _ _ :=
  IsPullback.isoPullback_inv_fst (isPullback_proj_leftScalar R ℬ)

@[reassoc] private theorem projActionIso_inv_snd (ℬ : ℕ → Submodule S B) [GradedAlgebra ℬ] :
    (projActionIso R ℬ).inv ≫ Proj.baseChangeProjection (fun n ↦ (ℬ n).restrictScalars R) S ≫
        (projRestrictScalarsIso R ℬ).hom = pullback.snd _ _ := by
  rw [← cancel_epi (projActionIso R ℬ).hom, Iso.hom_inv_id_assoc, projActionIso_hom_snd]

private theorem isPullback_proj_leftScalar₃ (ℬ : ℕ → Submodule S B) [GradedAlgebra ℬ] :
    IsPullback
      (Proj.toSpecCoeff (leftScalarGrading R S (leftScalarGrading R S ℬ)))
      (Proj.baseChangeProjection (fun n ↦ (leftScalarGrading R S ℬ n).restrictScalars R) S ≫
        (projRestrictScalarsIso R (leftScalarGrading R S ℬ)).hom ≫ (projActionIso R ℬ).hom)
      (Spec.algebraMap R S)
      (pullback.fst (Spec.algebraMap R S)
        (Proj.toSpecCoeff ℬ ≫ Spec.algebraMap R S) ≫ Spec.algebraMap R S) := by
  refine (isPullback_proj_leftScalar R (leftScalarGrading R S ℬ)).of_iso
    (Iso.refl _) (Iso.refl _) (projActionIso R ℬ) (Iso.refl _)
    (by simp) (by simp) (by simp) ?_
  rw [Iso.refl_hom, Category.comp_id, projActionIso_hom_fst_assoc]

private noncomputable def projActionIso₃ (ℬ : ℕ → Submodule S B) [GradedAlgebra ℬ] :
    Proj (leftScalarGrading R S (leftScalarGrading R S ℬ)) ≅
      pullback (Spec.algebraMap R S)
        (pullback.fst (Spec.algebraMap R S)
          (Proj.toSpecCoeff ℬ ≫ Spec.algebraMap R S) ≫ Spec.algebraMap R S) :=
  (isPullback_proj_leftScalar₃ (R := R) ℬ).isoPullback

private noncomputable def gradedMulLeft (ℬ : ℕ → Submodule S B) [GradedAlgebra ℬ] :
    leftScalarGrading R S ℬ →ₐᵍ[S] ℬ :=
  GradedAlgHom.liftEquiv _ _ { toAlgHom := AlgHom.id R B, map_mem := id }

private theorem coe_gradedMulLeft (ℬ : ℕ → Submodule S B) [GradedAlgebra ℬ] :
    ⇑(gradedMulLeft (R := R) ℬ) = (Algebra.TensorProduct.mulLeft : S ⊗[R] B →ₐ[S] B) := by
  ext x; induction x using TensorProduct.inductionOn with
  | tmul s b =>
    rw [gradedMulLeft, GradedAlgHom.liftEquiv_tmul]
    change s • b = Algebra.TensorProduct.mulLeft (s ⊗ₜ[R] b); simp [Algebra.smul_def]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

variable (R) in
private noncomputable def gradedMapIdLeft {C : Type u} [CommRing C] [Algebra R C] [Algebra S C]
    [IsScalarTower R S C] (ℬ : ℕ → Submodule S B) {𝒞 : ℕ → Submodule S C}
    [GradedAlgebra ℬ] [GradedAlgebra 𝒞]
    (θ : ℬ →+*ᵍ 𝒞) (hθR : ∀ r : R, θ.toRingHom (algebraMap R B r) = algebraMap R C r) :
    leftScalarGrading R S ℬ →ₐᵍ[S] leftScalarGrading R S 𝒞 :=
  GradedAlgHom.liftEquiv _ _
    { toAlgHom := (Algebra.TensorProduct.includeRight : C →ₐ[R] S ⊗[R] C).comp
        (AlgHom.mk θ.toRingHom hθR)
      map_mem hb := Submodule.tmul_mem_baseChange_of_mem 1 (θ.map_mem hb) }

variable (R) in
private theorem coe_gradedMapIdLeft {C : Type u} [CommRing C] [Algebra R C] [Algebra S C]
    [IsScalarTower R S C] (ℬ : ℕ → Submodule S B) {𝒞 : ℕ → Submodule S C}
    [GradedAlgebra ℬ] [GradedAlgebra 𝒞]
    (θ : ℬ →+*ᵍ 𝒞) (hθR : ∀ r : R, θ.toRingHom (algebraMap R B r) = algebraMap R C r) :
    ⇑(gradedMapIdLeft R (S := S) ℬ θ hθR) =
      Algebra.TensorProduct.map (AlgHom.id R S) (AlgHom.mk θ.toRingHom hθR) := by
  ext x; induction x using TensorProduct.inductionOn with
  | tmul s b =>
    rw [gradedMapIdLeft, GradedAlgHom.liftEquiv_tmul]
    change s • ((1 : S) ⊗ₜ[R] θ b) = s ⊗ₜ[R] θ b
    simp [Algebra.smul_def, Algebra.TensorProduct.algebraMap_apply]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

variable (R) in
private theorem irrelevant_le_map_gradedMapIdLeft {C : Type u} [CommRing C] [Algebra R C]
    [Algebra S C] [IsScalarTower R S C] (ℬ : ℕ → Submodule S B) {𝒞 : ℕ → Submodule S C}
    [GradedAlgebra ℬ] [GradedAlgebra 𝒞]
    (θ : ℬ →+*ᵍ 𝒞) (hθR : ∀ r : R, θ.toRingHom (algebraMap R B r) = algebraMap R C r)
    (hθ : HomogeneousIdeal.irrelevant 𝒞 ≤ (HomogeneousIdeal.irrelevant ℬ).map θ) :
    HomogeneousIdeal.irrelevant (leftScalarGrading R S 𝒞) ≤
      (HomogeneousIdeal.irrelevant (leftScalarGrading R S ℬ)).map
        (gradedMapIdLeft R (S := S) ℬ θ hθR).toGradedRingHom := by
  refine le_trans (HomogeneousIdeal.irrelevant_le_map_comp
    (HomogeneousIdeal.irrelevant_le_map_comp hθ
      (HomogeneousIdeal.irrelevant_le_map_of_surjective (gradedRestrictScalarsId R 𝒞)
        Function.surjective_id))
    (HomogeneousIdeal.irrelevant_le_map_baseChangeMap S fun n ↦ (𝒞 n).restrictScalars R)) ?_
  let ιℬ := (TauCeti.GradedAlgebra.baseChangeMap S fun n ↦ (ℬ n).restrictScalars R).comp
    (gradedRestrictScalarsId R ℬ)
  have hcomm : (TauCeti.GradedAlgebra.baseChangeMap S fun n ↦ (𝒞 n).restrictScalars R).comp
      ((gradedRestrictScalarsId R 𝒞).comp θ) =
      (gradedMapIdLeft R (S := S) ℬ θ hθR).toGradedRingHom.comp ιℬ := by
    ext b; change 1 ⊗ₜ[R] θ b = gradedMapIdLeft R (S := S) ℬ θ hθR (1 ⊗ₜ[R] b)
    rw [coe_gradedMapIdLeft]; rfl
  rw [hcomm, ← HomogeneousIdeal.map_map]
  exact HomogeneousIdeal.map_mono _ (HomogeneousIdeal.map_irrelevant_le_irrelevant ιℬ)

private theorem projActionIso₃_hom_lift (ℬ : ℕ → Submodule S B) [GradedAlgebra ℬ]
    (θ : ℬ →+*ᵍ leftScalarGrading R S ℬ)
    (hθR : ∀ r : R, θ.toRingHom (algebraMap R B r) = algebraMap R (S ⊗[R] B) r)
    (hθ : HomogeneousIdeal.irrelevant (leftScalarGrading R S ℬ) ≤
      (HomogeneousIdeal.irrelevant ℬ).map θ)
    (a : pullback (Spec.algebraMap R S)
      (Proj.toSpecCoeff ℬ ≫ Spec.algebraMap R S) ⟶ Proj ℬ)
    (ha : a = (projActionIso R ℬ).inv ≫ Proj.map θ hθ) (h) :
    (projActionIso₃ (R := R) ℬ).hom ≫ pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ a) h =
      Proj.map (gradedMapIdLeft R (S := S) ℬ θ hθR).toGradedRingHom
        (irrelevant_le_map_gradedMapIdLeft R ℬ θ hθR hθ) ≫ (projActionIso R ℬ).hom := by
  subst ha; refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, pullback.lift_fst, Category.assoc, projActionIso_hom_fst, projActionIso₃,
      IsPullback.isoPullback_hom_fst (isPullback_proj_leftScalar₃ (R := R) ℬ)]
    exact (map_toSpecCoeff_of_gradedAlgHom (gradedMapIdLeft R (S := S) ℬ θ hθR) _).symm
  · let _ : GradedRing fun n ↦ (ℬ n).restrictScalars R :=
      inferInstanceAs (GradedRing fun n ↦ (ℬ n).restrictScalars R)
    let _ : GradedRing fun n ↦ (leftScalarGrading R S ℬ n).restrictScalars R :=
      inferInstanceAs (GradedRing fun n ↦ (leftScalarGrading R S ℬ n).restrictScalars R)
    rw [Category.assoc, pullback.lift_snd, Category.assoc, projActionIso_hom_snd]
    have h3 : (projActionIso₃ (R := R) ℬ).hom ≫ pullback.snd _ _ =
        Proj.baseChangeProjection (fun n ↦ (leftScalarGrading R S ℬ n).restrictScalars R) S ≫
          (projRestrictScalarsIso R (leftScalarGrading R S ℬ)).hom ≫ (projActionIso R ℬ).hom :=
      IsPullback.isoPullback_hom_snd (isPullback_proj_leftScalar₃ (R := R) ℬ)
    have hsnd3 : (projActionIso₃ (R := R) ℬ).hom ≫
        (pullback.snd _ _ ≫ (projActionIso R ℬ).inv ≫ Proj.map θ hθ) =
        Proj.baseChangeProjection (fun n ↦ (leftScalarGrading R S ℬ n).restrictScalars R) S ≫
          (projRestrictScalarsIso R (leftScalarGrading R S ℬ)).hom ≫ Proj.map θ hθ := by
      rw [← Category.assoc, h3]; simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [hsnd3, Proj.baseChangeProjection_def, projRestrictScalarsIso_hom,
      Proj.baseChangeProjection_def, projRestrictScalarsIso_hom]
    simp only [← Proj.map_comp]; refine Proj.map_congr ?_ _ _
    ext b; change 1 ⊗ₜ[R] θ b = gradedMapIdLeft R (S := S) ℬ θ hθR (1 ⊗ₜ[R] b)
    rw [coe_gradedMapIdLeft]; rfl

private theorem surjective_gradedMulLeft (ℬ : ℕ → Submodule S B) [GradedAlgebra ℬ] :
    Function.Surjective (gradedMulLeft (R := R) ℬ).toGradedRingHom := fun b ↦
  ⟨1 ⊗ₜ[R] b, by change gradedMulLeft (R := R) ℬ (1 ⊗ₜ[R] b) = b; rw [coe_gradedMulLeft]; simp⟩

private theorem lift_projActionIso_inv (ℬ : ℕ → Submodule S B) [GradedAlgebra ℬ] (h) :
    pullback.lift (Over.mk (Proj.toSpecCoeff ℬ)).hom (𝟙 (Over.mk (Proj.toSpecCoeff ℬ)).left) h ≫
        (projActionIso R ℬ).inv =
      Proj.map (gradedMulLeft (R := R) ℬ).toGradedRingHom
        (HomogeneousIdeal.irrelevant_le_map_of_surjective _ (surjective_gradedMulLeft ℬ)) := by
  dsimp only [Over.mk_left, Over.mk_hom]
  rw [Iso.comp_inv_eq]; refine pullback.hom_ext ?_ ?_
  · rw [pullback.lift_fst, Category.assoc, projActionIso_hom_fst]
    exact (map_toSpecCoeff_of_gradedAlgHom (gradedMulLeft (R := R) ℬ) _).symm
  · let _ : GradedRing fun n ↦ (ℬ n).restrictScalars R :=
      inferInstanceAs (GradedRing fun n ↦ (ℬ n).restrictScalars R)
    rw [pullback.lift_snd, Category.assoc, projActionIso_hom_snd, Proj.baseChangeProjection_def,
      projRestrictScalarsIso_hom, ← Proj.map_comp (ℬ := fun n ↦ (ℬ n).restrictScalars R),
      ← Proj.map_comp (ℬ := leftScalarGrading R S ℬ)]
    change 𝟙 (Proj ℬ) = _; rw [← Proj.map_id]; refine Proj.map_congr ?_ _ _
    ext b; change b = gradedMulLeft (R := R) ℬ (1 ⊗ₜ[R] b); rw [coe_gradedMulLeft]; simp

/-- **Intrinsic scheme descent datum on `Proj ℬ`.** With no flatness assumption on `S` over `R`, a
graded algebra descent datum `D` on `(B, ℬ)` along `R → S` induces a scheme descent datum on
`Over.mk (Proj.toSpecCoeff ℬ)` relative to `Spec.algebraMap R S`. -/
noncomputable def proj (D : DescentDatum R S B) (ℬ : ℕ → Submodule S B) [GradedAlgebra ℬ]
    [D.IsGraded ℬ] :
    TauCeti.DescentDatum (Spec.algebraMap R S) (Over.mk (Proj.toSpecCoeff ℬ)) where
  act := (projActionIso R ℬ).inv ≫
    Proj.map (D.gradedCoaction ℬ).toGradedRingHom (D.irrelevant_le_map_gradedCoaction ℬ)
  act_hom := by
    have hcoeff : Proj.map (D.gradedCoaction ℬ).toGradedRingHom
        (D.irrelevant_le_map_gradedCoaction ℬ) ≫ (Over.mk (Proj.toSpecCoeff ℬ)).hom =
        Proj.toSpecCoeff (leftScalarGrading R S ℬ) :=
      map_toSpecCoeff_of_gradedAlgHom (D.gradedCoaction ℬ) (D.irrelevant_le_map_gradedCoaction ℬ)
    rw [Category.assoc, hcoeff, projActionIso_inv_toSpecCoeff]; rfl
  lift_act := by
    rw [reassoc_of% lift_projActionIso_inv ℬ _, ← Proj.map_comp (ℬ := leftScalarGrading R S ℬ)]
    change _ = 𝟙 (Proj ℬ); rw [← Proj.map_id]; refine Proj.map_congr ?_ _ _
    ext b; simp only [GradedRingHom.comp_apply, GradedRingHom.id_apply]
    change gradedMulLeft (R := R) ℬ (D.gradedCoaction ℬ b) = b
    rw [coe_gradedCoaction, coe_gradedMulLeft]; exact D.counit_coaction b
  act_assoc := by
    dsimp only [Over.mk_left, Over.mk_hom]
    let _ : GradedRing fun n ↦ (ℬ n).restrictScalars R :=
      inferInstanceAs (GradedRing fun n ↦ (ℬ n).restrictScalars R)
    let θ := (D.gradedCoaction ℬ).toGradedRingHom
    have hθR : ∀ r : R, θ.toRingHom (algebraMap R B r) = algebraMap R (S ⊗[R] B) r := fun r ↦ by
      change D.gradedCoaction ℬ (algebraMap R B r) = _
      rw [coe_gradedCoaction]; exact (D.coaction.restrictScalars R).commutes r
    let ι := (TauCeti.GradedAlgebra.baseChangeMap S fun n ↦ (ℬ n).restrictScalars R).comp
      (gradedRestrictScalarsId R ℬ)
    have hιR : ∀ r : R, ι.toRingHom (algebraMap R B r) = algebraMap R (S ⊗[R] B) r :=
      (Algebra.TensorProduct.includeRight : B →ₐ[R] S ⊗[R] B).commutes
    have hι_irr : HomogeneousIdeal.irrelevant (leftScalarGrading R S ℬ) ≤
        (HomogeneousIdeal.irrelevant ℬ).map ι :=
      HomogeneousIdeal.irrelevant_le_map_comp
        (HomogeneousIdeal.irrelevant_le_map_of_surjective _ Function.surjective_id)
        (HomogeneousIdeal.irrelevant_le_map_baseChangeMap S fun n ↦ (ℬ n).restrictScalars R)
    have hsnd : pullback.snd (Spec.algebraMap R S)
        (Proj.toSpecCoeff ℬ ≫ Spec.algebraMap R S) =
        (projActionIso R ℬ).inv ≫ Proj.map ι hι_irr := by
      rw [← projActionIso_inv_snd, Proj.baseChangeProjection_def, projRestrictScalarsIso_hom,
        ← Proj.map_comp (ℬ := fun n ↦ (ℬ n).restrictScalars R)]
    rw [← cancel_epi (projActionIso₃ (R := R) ℬ).hom,
      reassoc_of% projActionIso₃_hom_lift ℬ θ hθR (D.irrelevant_le_map_gradedCoaction ℬ) _ rfl,
      reassoc_of% projActionIso₃_hom_lift ℬ ι hιR hι_irr _ hsnd]
    simp only [Iso.hom_inv_id_assoc, ← Proj.map_comp (ℬ := leftScalarGrading R S ℬ)]
    refine Proj.map_congr ?_ _ _
    ext b; simp only [GradedRingHom.comp_apply]
    change gradedMapIdLeft R (S := S) ℬ θ hθR (D.gradedCoaction ℬ b) =
      gradedMapIdLeft R (S := S) ℬ ι hιR (D.gradedCoaction ℬ b)
    rw [coe_gradedCoaction, coe_gradedMapIdLeft, coe_gradedMapIdLeft]
    have hθ_eq : AlgHom.mk θ.toRingHom hθR = D.coaction.restrictScalars R :=
      AlgHom.ext fun x ↦ by change D.gradedCoaction ℬ x = D.coaction x; rw [coe_gradedCoaction]
    rw [hθ_eq, show AlgHom.mk ι.toRingHom hιR = Algebra.TensorProduct.includeRight from
      AlgHom.ext fun _ ↦ rfl]; exact D.coassoc b

/-- Definitional formula for the action morphism `(D.proj ℬ).act` as `(projActionIso R ℬ).inv`
followed by `Proj.map` of the graded coaction `D.gradedCoaction ℬ`. -/
theorem proj_act_def (D : DescentDatum R S B) (ℬ : ℕ → Submodule S B) [GradedAlgebra ℬ]
    [D.IsGraded ℬ] :
    (D.proj ℬ).act = (projActionIso R ℬ).inv ≫
      Proj.map (D.gradedCoaction ℬ).toGradedRingHom (D.irrelevant_le_map_gradedCoaction ℬ) :=
  (rfl)

/-- Precomposing `(D.proj ℬ).act` with `(projActionIso R ℬ).hom` yields `Proj.map` of the graded
coaction `D.gradedCoaction ℬ`. -/
@[reassoc (attr := simp)]
theorem projActionIso_hom_proj_act (D : DescentDatum R S B) (ℬ : ℕ → Submodule S B)
    [GradedAlgebra ℬ] [D.IsGraded ℬ] :
    (projActionIso R ℬ).hom ≫ (D.proj ℬ).act =
      Proj.map (D.gradedCoaction ℬ).toGradedRingHom (D.irrelevant_le_map_gradedCoaction ℬ) := by
  rw [proj_act_def, Iso.hom_inv_id_assoc]

section HomProj

variable {B' : Type u} [CommRing B'] [Algebra R B'] [Algebra S B'] [IsScalarTower R S B']

private theorem projActionIso_hom_map (ℬ : ℕ → Submodule S B) (ℬ' : ℕ → Submodule S B')
    [GradedAlgebra ℬ] [GradedAlgebra ℬ'] (f : ℬ →ₐᵍ[S] ℬ')
    (hf : HomogeneousIdeal.irrelevant ℬ' ≤
      (HomogeneousIdeal.irrelevant ℬ).map f.toGradedRingHom)
    (hfR : ∀ r : R, f.toGradedRingHom.toRingHom (algebraMap R B r) = algebraMap R B' r) (h₁ h₂) :
    (projActionIso R ℬ').hom ≫
        pullback.map _ _ _ _ (𝟙 _) (Proj.map f.toGradedRingHom hf) (𝟙 _) h₁ h₂ =
      Proj.map (gradedMapIdLeft R (S := S) ℬ f.toGradedRingHom hfR).toGradedRingHom
        (irrelevant_le_map_gradedMapIdLeft R ℬ f.toGradedRingHom hfR hf) ≫
        (projActionIso R ℬ).hom := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, pullback.lift_fst, Category.comp_id, projActionIso_hom_fst,
      Category.assoc, projActionIso_hom_fst]
    exact (map_toSpecCoeff_of_gradedAlgHom
      (gradedMapIdLeft R (S := S) ℬ f.toGradedRingHom hfR) _).symm
  · let _ : GradedRing fun n ↦ (ℬ n).restrictScalars R :=
      inferInstanceAs (GradedRing fun n ↦ (ℬ n).restrictScalars R)
    let _ : GradedRing fun n ↦ (ℬ' n).restrictScalars R :=
      inferInstanceAs (GradedRing fun n ↦ (ℬ' n).restrictScalars R)
    rw [Category.assoc, pullback.lift_snd, Category.assoc, projActionIso_hom_snd,
      projActionIso_hom_snd_assoc, Proj.baseChangeProjection_def, Proj.baseChangeProjection_def,
      projRestrictScalarsIso_hom, projRestrictScalarsIso_hom]
    simp only [← Proj.map_comp]; refine Proj.map_congr ?_ _ _
    ext b; change 1 ⊗ₜ[R] f b = gradedMapIdLeft R (S := S) ℬ f.toGradedRingHom hfR (1 ⊗ₜ[R] b)
    rw [coe_gradedMapIdLeft]; rfl

/-- Contravariant functoriality of `D.proj`: a graded morphism of algebra descent data satisfying
the irrelevant-ideal condition induces a morphism of scheme descent data on `Proj`. -/
noncomputable def Hom.proj {D : DescentDatum R S B} {D' : DescentDatum R S B'}
    {ℬ : ℕ → Submodule S B} {ℬ' : ℕ → Submodule S B'}
    [GradedAlgebra ℬ] [GradedAlgebra ℬ'] [D.IsGraded ℬ] [D'.IsGraded ℬ']
    (f : D.Hom D') (hf_mem : ∀ {n : ℕ} {b : B}, b ∈ ℬ n → f.toAlgHom b ∈ ℬ' n)
    (hf_irr : HomogeneousIdeal.irrelevant ℬ' ≤
      (HomogeneousIdeal.irrelevant ℬ).map
        { toRingHom := f.toAlgHom.toRingHom, map_mem := hf_mem }) :
    TauCeti.DescentDatum.Hom (D'.proj ℬ') (D.proj ℬ) where
  hom := Over.homMk (Proj.map { toRingHom := f.toAlgHom.toRingHom, map_mem := hf_mem } hf_irr)
    (map_toSpecCoeff_of_gradedAlgHom { toAlgHom := f.toAlgHom, map_mem := hf_mem } hf_irr)
  map_act := by
    let fg : ℬ →ₐᵍ[S] ℬ' := { toAlgHom := f.toAlgHom, map_mem := hf_mem }
    have hfR : ∀ r : R, fg.toGradedRingHom.toRingHom (algebraMap R B r) = algebraMap R B' r :=
      (f.toAlgHom.restrictScalars R).commutes
    rw [← cancel_epi (projActionIso R ℬ').hom]
    have hmap := projActionIso_hom_map ℬ ℬ' fg hf_irr hfR (by simp) <| by
      rw [Category.comp_id]
      exact (map_toSpecCoeff_of_gradedAlgHom_assoc fg hf_irr (Spec.algebraMap R S)).symm
    change ((projActionIso R ℬ').hom ≫ pullback.map _ _ _
      (Proj.toSpecCoeff ℬ ≫ Spec.algebraMap R S) (𝟙 _)
      (Proj.map fg.toGradedRingHom hf_irr) (𝟙 _) _ _) ≫ (D.proj ℬ).act =
      (projActionIso R ℬ').hom ≫ (D'.proj ℬ').act ≫ Proj.map fg.toGradedRingHom hf_irr
    rw [hmap, Category.assoc, projActionIso_hom_proj_act, projActionIso_hom_proj_act_assoc,
      ← Proj.map_comp (ℬ := leftScalarGrading R S ℬ), ← Proj.map_comp (ℬ := ℬ')]
    refine Proj.map_congr ?_ _ _; ext b; simp only [GradedRingHom.comp_apply]
    change gradedMapIdLeft R (S := S) ℬ fg.toGradedRingHom hfR (D.gradedCoaction ℬ b) =
      D'.gradedCoaction ℬ' (f.toAlgHom b)
    rw [coe_gradedCoaction, coe_gradedCoaction, coe_gradedMapIdLeft]
    exact (f.coaction_toAlgHom b).symm

/-- The underlying scheme morphism of `(f.proj hf_mem hf_irr).hom` is `Proj.map` of the graded
ring homomorphism induced by `f`. -/
@[simp] theorem Hom.proj_hom_left {D : DescentDatum R S B} {D' : DescentDatum R S B'}
    {ℬ : ℕ → Submodule S B} {ℬ' : ℕ → Submodule S B'}
    [GradedAlgebra ℬ] [GradedAlgebra ℬ'] [D.IsGraded ℬ] [D'.IsGraded ℬ']
    (f : D.Hom D') (hf_mem : ∀ {n : ℕ} {b : B}, b ∈ ℬ n → f.toAlgHom b ∈ ℬ' n)
    (hf_irr : HomogeneousIdeal.irrelevant ℬ' ≤
      (HomogeneousIdeal.irrelevant ℬ).map
        { toRingHom := f.toAlgHom.toRingHom, map_mem := hf_mem }) :
    (f.proj hf_mem hf_irr).hom.left =
      Proj.map { toRingHom := f.toAlgHom.toRingHom, map_mem := hf_mem } hf_irr := (rfl)

/-- `Hom.proj` sends the identity morphism of an algebra descent datum to the identity morphism of
the induced scheme descent datum `D.proj ℬ`. -/
@[simp] theorem Hom.id_proj (D : DescentDatum R S B) (ℬ : ℕ → Submodule S B) [GradedAlgebra ℬ]
    [D.IsGraded ℬ] (hm : ∀ {n : ℕ} {b : B}, b ∈ ℬ n → (Hom.id D).toAlgHom b ∈ ℬ n) (hirr) :
    (Hom.id D).proj (ℬ := ℬ) (ℬ' := ℬ) hm hirr =
      TauCeti.DescentDatum.Hom.id (D.proj ℬ) := by
  refine TauCeti.DescentDatum.Hom.ext (Over.OverMorphism.ext ?_)
  rw [Hom.proj_hom_left, TauCeti.DescentDatum.Hom.id_hom, Over.id_left]
  exact (Proj.map_congr (GradedRingHom.ext fun b ↦ by simp) hirr
    (HomogeneousIdeal.irrelevant_le_map_of_surjective (GradedRingHom.id ℬ)
      Function.surjective_id)).trans Proj.map_id

/-- `Hom.proj` sends compositions of graded morphisms of algebra descent data to compositions
in contravariant order. -/
theorem Hom.comp_proj {B'' : Type u} [CommRing B''] [Algebra R B''] [Algebra S B'']
    [IsScalarTower R S B''] {D : DescentDatum R S B} {D' : DescentDatum R S B'}
    {D'' : DescentDatum R S B''} {ℬ : ℕ → Submodule S B} {ℬ' : ℕ → Submodule S B'}
    {ℬ'' : ℕ → Submodule S B''} [GradedAlgebra ℬ] [GradedAlgebra ℬ'] [GradedAlgebra ℬ'']
    [D.IsGraded ℬ] [D'.IsGraded ℬ'] [D''.IsGraded ℬ''] (g : D'.Hom D'') (f : D.Hom D')
    (hg_mem : ∀ {n : ℕ} {b : B'}, b ∈ ℬ' n → g.toAlgHom b ∈ ℬ'' n)
    (hf_mem : ∀ {n : ℕ} {b : B}, b ∈ ℬ n → f.toAlgHom b ∈ ℬ' n)
    (hgf_mem : ∀ {n : ℕ} {b : B}, b ∈ ℬ n → (g.comp f).toAlgHom b ∈ ℬ'' n)
    (hg_irr) (hf_irr) (hgf_irr) :
    (g.comp f).proj (ℬ := ℬ) (ℬ' := ℬ'') hgf_mem hgf_irr =
      (f.proj (ℬ := ℬ) (ℬ' := ℬ') hf_mem hf_irr).comp
        (g.proj (ℬ := ℬ') (ℬ' := ℬ'') hg_mem hg_irr) := by
  refine TauCeti.DescentDatum.Hom.ext (Over.OverMorphism.ext ?_)
  rw [Hom.proj_hom_left, TauCeti.DescentDatum.Hom.comp_hom, Over.comp_left,
    Hom.proj_hom_left, Hom.proj_hom_left, ← Proj.map_comp (ℬ := ℬ')]
  exact Proj.map_congr (GradedRingHom.ext fun b ↦ by simp) _ _

end HomProj

end ProjDescent

end TauCeti.Algebra.DescentDatum
