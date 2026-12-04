module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ContinuousMetric

/-!
# Monoidal Metric Coherence for Non-Archimedean Model Metrics

Coherence lemmas for `ContinuousMetric.twist`, `ContinuousMetric.ofIso`,
`ContinuousMetric.tensorProduct`, and `ContinuousMetric.pow` with respect to invertible-sheaf
isomorphisms, unitors, associators, tensor powers, and scalar rescalings.

## Main declarations

- `AlgebraicGeometry.ContinuousMetric.pow_twist`, `ContinuousMetric.ofIso_twist`,
  `ContinuousMetric.ofIso_ofIso`, `ContinuousMetric.ofIso_refl`,
  `ContinuousMetric.ofIso_relPotential`, `ContinuousMetric.ofIso_metricDist`,
  `ContinuousMetric.ofIso_le_ofIso_iff`: monoidal and isomorphism transport identities for
  continuous metrics.
- `AlgebraicGeometry.ModelMetric`: internal monoidal coherence constructions (`tensorCongrLeft`,
  `tensorCongrRight`, `tensorTrivialLeft`, `powMulIso`, `trivialOneSection`, `scalarIso`) and
  norm transport lemmas used by `ModelMetric.Induced` and `ModelMetric.ModelFunction`.
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry
open scoped Topology ENNReal NNReal TensorProduct

namespace AlgebraicGeometry

section ModelMetricAPI

variable {K : Type u} [NormedField K]

/-- Twisting a continuous metric commutes with taking `ℕ`-tensor powers. -/
theorem ContinuousMetric.pow_twist {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {L : InvertibleSheaf X} (m : ContinuousMetric K L)
    (φ : C(X.BerkovichAnalytification K, ℝ)) (n : ℕ) :
    (m.twist φ).pow n = (m.pow n).twist (n • φ) := by
  rw [← ContinuousMetric.twist_relPotential (m.pow n) ((m.twist φ).pow n),
    ContinuousMetric.relPotential_pow, ContinuousMetric.relPotential_twist]

/-- Twisting commutes with transport along an isomorphism of invertible sheaves. -/
@[simp, grind =]
theorem ContinuousMetric.ofIso_twist {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {L₁ L₂ : InvertibleSheaf X} (e : L₁ ≅ L₂) (m : ContinuousMetric K L₁)
    (φ : C(X.BerkovichAnalytification K, ℝ)) :
    (m.twist φ).ofIso e = (m.ofIso e).twist φ := by
  ext U s p; rfl

/-- Transporting a continuous metric sequentially along `e₁` and `e₂` agrees with transport along
`e₁ ≪≫ e₂`. -/
@[simp, grind =]
theorem ContinuousMetric.ofIso_ofIso {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {L₁ L₂ L₃ : InvertibleSheaf X} (e₁ : L₁ ≅ L₂) (e₂ : L₂ ≅ L₃) (m : ContinuousMetric K L₁) :
    (m.ofIso e₁).ofIso e₂ = m.ofIso (e₁ ≪≫ e₂) := by
  ext U s p; rfl

/-- Transporting a continuous metric along the identity isomorphism `Iso.refl L` is the identity. -/
@[simp, grind =]
theorem ContinuousMetric.ofIso_refl {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {L : InvertibleSheaf X} (m : ContinuousMetric K L) :
    m.ofIso (Iso.refl L) = m := by
  ext U s p; rfl

/-- Relative potentials are invariant under transporting both metrics along the same isomorphism. -/
@[simp, grind =]
theorem ContinuousMetric.ofIso_relPotential {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {L₁ L₂ : InvertibleSheaf X} (e : L₁ ≅ L₂) (m₁ m₂ : ContinuousMetric K L₁) :
    (m₁.ofIso e).relPotential (m₂.ofIso e) = m₁.relPotential m₂ := by
  have h : (m₁.ofIso e).twist (m₁.relPotential m₂) = m₂.ofIso e := by
    rw [← ContinuousMetric.ofIso_twist, ContinuousMetric.twist_relPotential]
  rw [← h, ContinuousMetric.relPotential_twist]

/-- The uniform metric distance is invariant under transporting both metrics along `e`. -/
@[simp, grind =]
theorem ContinuousMetric.ofIso_metricDist {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {L₁ L₂ : InvertibleSheaf X} (e : L₁ ≅ L₂) (m₁ m₂ : ContinuousMetric K L₁) :
    (m₁.ofIso e).metricDist (m₂.ofIso e) = m₁.metricDist m₂ := by
  simp only [ContinuousMetric.metricDist_def, ContinuousMetric.ofIso_relPotential]

/-- Transporting continuous metrics along an isomorphism preserves and reflects their ordering. -/
@[simp, grind =]
theorem ContinuousMetric.ofIso_le_ofIso_iff {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {L₁ L₂ : InvertibleSheaf X} (e : L₁ ≅ L₂) {m₁ m₂ : ContinuousMetric K L₁} :
    m₁.ofIso e ≤ m₂.ofIso e ↔ m₁ ≤ m₂ := by
  simp only [ContinuousMetric.le_iff_relPotential_nonneg, ContinuousMetric.ofIso_relPotential]

namespace ModelMetric

/-- Applying `e.hom` after `e.inv` on sections over `U` is the identity. -/
lemma app_inv_hom_self {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N) (U : X.Opens)
    (y : Γ(N, U)) : e.hom.app U (e.inv.app U y) = y := by
  have h := congrArg (fun φ : N ⟶ N ↦ φ.app U y) e.inv_hom_id
  simpa only [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.id_app,
    ConcreteCategory.comp_apply, ConcreteCategory.id_apply] using h

/-- Applying `e.inv` after `e.hom` on sections over `U` is the identity. -/
lemma app_hom_inv_self {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N) (U : X.Opens)
    (x : Γ(M, U)) : e.inv.app U (e.hom.app U x) = x := by
  have h := congrArg (fun φ : M ⟶ M ↦ φ.app U x) e.hom_inv_id
  simpa only [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.id_app,
    ConcreteCategory.comp_apply, ConcreteCategory.id_apply] using h

/-- Two continuous metrics on `L` agree if at every Berkovich point they assign the same norm to
some locally nonvanishing section. -/
lemma norm_eq_of_local_nonvanishing {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {L : InvertibleSheaf X} {m₁ m₂ : ContinuousMetric K L}
    (h : ∀ p : X.BerkovichAnalytification K, ∃ (U : X.Opens) (s : Γ(L.obj, U)),
      p.point ∈ L.obj.nonvanishingLocus s ∧ m₁.norm U s p = m₂.norm U s p) :
    m₁ = m₂ := by
  rw [← ContinuousMetric.relPotential_eq_zero_iff]
  ext p
  obtain ⟨U, s, hs, hnorm⟩ := h p
  rw [ContinuousMetric.relPotential_apply_of_mem_nonvanishingLocus m₁ m₂ hs, hnorm,
    div_self (m₂.norm_pos_of_mem_nonvanishingLocus U s p hs).ne', Real.log_one]
  rfl

/-- Every point `x ∈ X` admits an open neighborhood `W` carrying simultaneously nonvanishing
sections of two invertible sheaves `L₁` and `L₂`. -/
lemma exists_localFramePair {X : Scheme.{u}} (L₁ L₂ : InvertibleSheaf X) (x : X) :
    ∃ (W : X.Opens) (e₁ : Γ(L₁.obj, W)) (e₂ : Γ(L₂.obj, W)),
      x ∈ L₁.obj.nonvanishingLocus e₁ ∧ x ∈ L₂.obj.nonvanishingLocus e₂ := by
  obtain ⟨V₁, t₁, hx₁⟩ := Scheme.Modules.exists_mem_trivialization L₁.obj x
  obtain ⟨V₂, t₂, hx₂⟩ := Scheme.Modules.exists_mem_trivialization L₂.obj x
  refine ⟨V₁ ⊓ V₂,
    L₁.obj.presheaf.map (homOfLE inf_le_left : V₁ ⊓ V₂ ⟶ V₁).op
      (Scheme.Modules.trivializationGenerator L₁.obj t₁),
    L₂.obj.presheaf.map (homOfLE inf_le_right : V₁ ⊓ V₂ ⟶ V₂).op
      (Scheme.Modules.trivializationGenerator L₂.obj t₂), ?_, ?_⟩
  · rw [Scheme.Modules.nonvanishingLocus_map,
      Scheme.Modules.nonvanishingLocus_trivializationGenerator]; exact ⟨⟨hx₁, hx₂⟩, hx₁⟩
  · rw [Scheme.Modules.nonvanishingLocus_map,
      Scheme.Modules.nonvanishingLocus_trivializationGenerator]; exact ⟨⟨hx₁, hx₂⟩, hx₂⟩

/-- Lift an isomorphism of underlying `𝒪_X`-modules to an isomorphism of invertible sheaves. -/
noncomputable def invIsoMk {X : Scheme.{u}} {L₁ L₂ : InvertibleSheaf X}
    (e : L₁.obj ≅ L₂.obj) : L₁ ≅ L₂ :=
  ObjectProperty.isoMk (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X) e

/-- Left congruence isomorphism `L₁ ⊗ L₂ ≅ L₁' ⊗ L₂` induced by `e : L₁ ≅ L₁'`. -/
noncomputable def tensorCongrLeft {X : Scheme.{u}} {L₁ L₁' L₂ : InvertibleSheaf X}
    (e : L₁ ≅ L₁') : L₁.tensorProduct L₂ ≅ L₁'.tensorProduct L₂ :=
  invIsoMk (ContinuousMetric.tensorObjIso L₁ L₂ ≪≫
    (CategoryTheory.MonoidalCategory.tensorIso
      ((TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X).ι.mapIso e) (Iso.refl L₂.obj)) ≪≫
    (ContinuousMetric.tensorObjIso L₁' L₂).symm)

/-- Right congruence isomorphism `L₁ ⊗ L₂ ≅ L₁ ⊗ L₂'` induced by `e : L₂ ≅ L₂'`. -/
noncomputable def tensorCongrRight {X : Scheme.{u}} {L₁ L₂ L₂' : InvertibleSheaf X}
    (e : L₂ ≅ L₂') : L₁.tensorProduct L₂ ≅ L₁.tensorProduct L₂' :=
  invIsoMk (ContinuousMetric.tensorObjIso L₁ L₂ ≪≫
    (CategoryTheory.MonoidalCategory.tensorIso (Iso.refl L₁.obj)
      ((TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X).ι.mapIso e)) ≪≫
    (ContinuousMetric.tensorObjIso L₁ L₂').symm)

/-- Left unitor isomorphism `𝒪_X ⊗ L ≅ L` for invertible sheaves. -/
noncomputable def tensorTrivialLeft {X : Scheme.{u}} (L : InvertibleSheaf X) :
    (InvertibleSheaf.trivial X).tensorProduct L ≅ L :=
  invIsoMk (ContinuousMetric.tensorObjIso (InvertibleSheaf.trivial X) L ≪≫
    MonoidalCategory.whiskerRightIso (InvertibleSheaf.trivialObjIsoUnit X) L.obj ≪≫ λ_ L.obj)

/-- Right unitor isomorphism `L ⊗ 𝒪_X ≅ L` for invertible sheaves. -/
noncomputable def tensorTrivialRight {X : Scheme.{u}} (L : InvertibleSheaf X) :
    L.tensorProduct (InvertibleSheaf.trivial X) ≅ L :=
  invIsoMk (ContinuousMetric.tensorObjIso L (InvertibleSheaf.trivial X) ≪≫
    MonoidalCategory.whiskerLeftIso L.obj (InvertibleSheaf.trivialObjIsoUnit X) ≪≫ ρ_ L.obj)

/-- Associator isomorphism `(L₁ ⊗ L₂) ⊗ L₃ ≅ L₁ ⊗ (L₂ ⊗ L₃)` for invertible sheaves. -/
noncomputable def tensorAssoc {X : Scheme.{u}} (L₁ L₂ L₃ : InvertibleSheaf X) :
    (L₁.tensorProduct L₂).tensorProduct L₃ ≅ L₁.tensorProduct (L₂.tensorProduct L₃) :=
  invIsoMk (ContinuousMetric.tensorObjIso _ _ ≪≫
    MonoidalCategory.whiskerRightIso (ContinuousMetric.tensorObjIso L₁ L₂) L₃.obj ≪≫
    α_ L₁.obj L₂.obj L₃.obj ≪≫
    MonoidalCategory.whiskerLeftIso L₁.obj (ContinuousMetric.tensorObjIso L₂ L₃).symm ≪≫
    (ContinuousMetric.tensorObjIso _ _).symm)

/-- Power additivity isomorphism `L^a ⊗ L^b ≅ L^(a + b)` for invertible sheaves. -/
noncomputable def powAddIso {X : Scheme.{u}} (L : InvertibleSheaf X) (a : ℕ) :
    ∀ b : ℕ, (L.npow a).tensorProduct (L.npow b) ≅ L.npow (a + b)
  | 0 => tensorTrivialRight (L.npow a)
  | b + 1 => (tensorAssoc (L.npow a) (L.npow b) L).symm ≪≫ tensorCongrLeft (powAddIso L a b)

/-- Power multiplicativity isomorphism `(L^a)^b ≅ L^(a * b)` for invertible sheaves. -/
noncomputable def powMulIso {X : Scheme.{u}} (L : InvertibleSheaf X) (a : ℕ) :
    ∀ b : ℕ, (L.npow a).npow b ≅ L.npow (a * b)
  | 0 => Iso.refl _
  | b + 1 => tensorCongrLeft (powMulIso L a b) ≪≫ powAddIso L (a * b) a

/-- Applying `tensorObjIso.hom` to `tensorSection W s₁ s₂` yields the lax-monoidal product
`μ (s₁ ⊗ₜ s₂)`. -/
lemma tensorObjIso_hom_tensorSection {X : Scheme.{u}} {L₁ L₂ : InvertibleSheaf X}
    (W : X.Opens) (s₁ : Γ(L₁.obj, W)) (s₂ : Γ(L₂.obj, W)) :
    (ContinuousMetric.tensorObjIso L₁ L₂).hom.app W (ContinuousMetric.tensorSection W s₁ s₂) =
      Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor W) L₁.obj L₂.obj
        ((show (Scheme.Modules.sectionsFunctor W).obj L₁.obj from s₁) ⊗ₜ[Γ(X, W)]
          (show (Scheme.Modules.sectionsFunctor W).obj L₂.obj from s₂)) := by
  rw [ContinuousMetric.tensorSection_eq_μ]
  exact app_inv_hom_self (ContinuousMetric.tensorObjIso L₁ L₂) W _

/-- Left congruence `tensorCongrLeft e` acts on a tensor section `s₁ ⊗ s₂` by applying `e.hom`
to the left factor. -/
lemma tensorCongrLeft_hom_tensorSection {X : Scheme.{u}} {L₁ L₁' L₂ : InvertibleSheaf X}
    (e : L₁ ≅ L₁') (W : X.Opens) (s₁ : Γ(L₁.obj, W)) (s₂ : Γ(L₂.obj, W)) :
    (tensorCongrLeft (L₂ := L₂) e).hom.hom.app W (ContinuousMetric.tensorSection W s₁ s₂) =
      ContinuousMetric.tensorSection W (e.hom.hom.app W s₁) s₂ := by
  change (ContinuousMetric.tensorObjIso L₁' L₂).inv.app W
    ((e.hom.hom ⊗ₘ 𝟙 L₂.obj).app W
      ((ContinuousMetric.tensorObjIso L₁ L₂).hom.app W
        (ContinuousMetric.tensorSection W s₁ s₂))) = _
  rw [tensorObjIso_hom_tensorSection, ContinuousMetric.tensorSection_eq_μ]
  have hnat := ConcreteCategory.congr_hom
    (Functor.LaxMonoidal.μ_natural (Scheme.Modules.sectionsFunctor W) e.hom.hom (𝟙 L₂.obj))
    ((show (Scheme.Modules.sectionsFunctor W).obj L₁.obj from s₁) ⊗ₜ[Γ(X, W)]
      (show (Scheme.Modules.sectionsFunctor W).obj L₂.obj from s₂))
  exact congrArg ((ContinuousMetric.tensorObjIso L₁' L₂).inv.app W) hnat.symm

private lemma tensorCongrLeft_inv_tensorSection {X : Scheme.{u}} {L₁ L₁' L₂ : InvertibleSheaf X}
    (e : L₁ ≅ L₁') (W : X.Opens) (s₁ : Γ(L₁'.obj, W)) (s₂ : Γ(L₂.obj, W)) :
    (tensorCongrLeft (L₂ := L₂) e).inv.hom.app W (ContinuousMetric.tensorSection W s₁ s₂) =
      ContinuousMetric.tensorSection W (e.inv.hom.app W s₁) s₂ := by
  change (ContinuousMetric.tensorObjIso L₁ L₂).inv.app W
    ((e.inv.hom ⊗ₘ 𝟙 L₂.obj).app W
      ((ContinuousMetric.tensorObjIso L₁' L₂).hom.app W
        (ContinuousMetric.tensorSection W s₁ s₂))) = _
  rw [tensorObjIso_hom_tensorSection, ContinuousMetric.tensorSection_eq_μ]
  have hnat := ConcreteCategory.congr_hom
    (Functor.LaxMonoidal.μ_natural (Scheme.Modules.sectionsFunctor W) e.inv.hom (𝟙 L₂.obj))
    ((show (Scheme.Modules.sectionsFunctor W).obj L₁'.obj from s₁) ⊗ₜ[Γ(X, W)]
      (show (Scheme.Modules.sectionsFunctor W).obj L₂.obj from s₂))
  exact congrArg ((ContinuousMetric.tensorObjIso L₁ L₂).inv.app W) hnat.symm

/-- Right congruence `tensorCongrRight e` acts on a tensor section `s₁ ⊗ s₂` by applying `e.hom`
to the right factor. -/
lemma tensorCongrRight_hom_tensorSection {X : Scheme.{u}} {L₁ L₂ L₂' : InvertibleSheaf X}
    (e : L₂ ≅ L₂') (W : X.Opens) (s₁ : Γ(L₁.obj, W)) (s₂ : Γ(L₂.obj, W)) :
    (tensorCongrRight (L₁ := L₁) e).hom.hom.app W (ContinuousMetric.tensorSection W s₁ s₂) =
      ContinuousMetric.tensorSection W s₁ (e.hom.hom.app W s₂) := by
  change (ContinuousMetric.tensorObjIso L₁ L₂').inv.app W
    ((𝟙 L₁.obj ⊗ₘ e.hom.hom).app W
      ((ContinuousMetric.tensorObjIso L₁ L₂).hom.app W
        (ContinuousMetric.tensorSection W s₁ s₂))) = _
  rw [tensorObjIso_hom_tensorSection, ContinuousMetric.tensorSection_eq_μ]
  have hnat := ConcreteCategory.congr_hom
    (Functor.LaxMonoidal.μ_natural (Scheme.Modules.sectionsFunctor W) (𝟙 L₁.obj) e.hom.hom)
    ((show (Scheme.Modules.sectionsFunctor W).obj L₁.obj from s₁) ⊗ₜ[Γ(X, W)]
      (show (Scheme.Modules.sectionsFunctor W).obj L₂.obj from s₂))
  exact congrArg ((ContinuousMetric.tensorObjIso L₁ L₂').inv.app W) hnat.symm

private lemma tensorCongrRight_inv_tensorSection {X : Scheme.{u}} {L₁ L₂ L₂' : InvertibleSheaf X}
    (e : L₂ ≅ L₂') (W : X.Opens) (s₁ : Γ(L₁.obj, W)) (s₂ : Γ(L₂'.obj, W)) :
    (tensorCongrRight (L₁ := L₁) e).inv.hom.app W (ContinuousMetric.tensorSection W s₁ s₂) =
      ContinuousMetric.tensorSection W s₁ (e.inv.hom.app W s₂) := by
  change (ContinuousMetric.tensorObjIso L₁ L₂).inv.app W
    ((𝟙 L₁.obj ⊗ₘ e.inv.hom).app W
      ((ContinuousMetric.tensorObjIso L₁ L₂').hom.app W
        (ContinuousMetric.tensorSection W s₁ s₂))) = _
  rw [tensorObjIso_hom_tensorSection, ContinuousMetric.tensorSection_eq_μ]
  have hnat := ConcreteCategory.congr_hom
    (Functor.LaxMonoidal.μ_natural (Scheme.Modules.sectionsFunctor W) (𝟙 L₁.obj) e.inv.hom)
    ((show (Scheme.Modules.sectionsFunctor W).obj L₁.obj from s₁) ⊗ₜ[Γ(X, W)]
      (show (Scheme.Modules.sectionsFunctor W).obj L₂'.obj from s₂))
  exact congrArg ((ContinuousMetric.tensorObjIso L₁ L₂).inv.app W) hnat.symm

/-- Transporting the left factor of a tensor-product metric along `e : L₁ ≅ L₁'` agrees with
transporting the tensor product along `tensorCongrLeft e`. -/
lemma tensorProduct_ofIso_left {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {L₁ L₁' L₂ : InvertibleSheaf X} (e : L₁ ≅ L₁')
    (m₁ : ContinuousMetric K L₁) (m₂ : ContinuousMetric K L₂) :
    (m₁.ofIso e).tensorProduct m₂ = (m₁.tensorProduct m₂).ofIso (tensorCongrLeft e) := by
  refine norm_eq_of_local_nonvanishing fun p ↦ ?_
  obtain ⟨W, s₁, s₂, h₁, h₂⟩ := exists_localFramePair L₁' L₂ p.point
  refine ⟨W, ContinuousMetric.tensorSection W s₁ s₂,
    ContinuousMetric.mem_nonvanishingLocus_tensorSection_of_mem h₁ h₂, ?_⟩
  rw [ContinuousMetric.tensorProduct_norm_tensorSection, ContinuousMetric.ofIso_norm,
    ContinuousMetric.ofIso_norm, tensorCongrLeft_inv_tensorSection,
    ContinuousMetric.tensorProduct_norm_tensorSection]

/-- Transporting the right factor of a tensor-product metric along `e : L₂ ≅ L₂'` agrees with
transporting the tensor product along `tensorCongrRight e`. -/
lemma tensorProduct_ofIso_right {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {L₁ L₂ L₂' : InvertibleSheaf X} (e : L₂ ≅ L₂')
    (m₁ : ContinuousMetric K L₁) (m₂ : ContinuousMetric K L₂) :
    m₁.tensorProduct (m₂.ofIso e) = (m₁.tensorProduct m₂).ofIso (tensorCongrRight e) := by
  refine norm_eq_of_local_nonvanishing fun p ↦ ?_
  obtain ⟨W, s₁, s₂, h₁, h₂⟩ := exists_localFramePair L₁ L₂' p.point
  refine ⟨W, ContinuousMetric.tensorSection W s₁ s₂,
    ContinuousMetric.mem_nonvanishingLocus_tensorSection_of_mem h₁ h₂, ?_⟩
  rw [ContinuousMetric.tensorProduct_norm_tensorSection, ContinuousMetric.ofIso_norm,
    ContinuousMetric.ofIso_norm, tensorCongrRight_inv_tensorSection,
    ContinuousMetric.tensorProduct_norm_tensorSection]

/-- The canonical unit section `1` of the trivial invertible sheaf `𝒪_X` on an open `U`. -/
noncomputable def trivialOneSection {X : Scheme.{u}} (U : X.Opens) :
    Γ((InvertibleSheaf.trivial X).obj, U) :=
  (InvertibleSheaf.trivialObjIsoUnit X).inv.app U
    (show Γ(𝟙_ X.Modules, U) from
      Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor U) (1 : Γ(X, U)))

private lemma trivialObjIsoUnit_hom_trivialOneSection {X : Scheme.{u}} (U : X.Opens) :
    (InvertibleSheaf.trivialObjIsoUnit X).hom.app U (trivialOneSection U) =
      (show Γ(𝟙_ X.Modules, U) from (1 : Γ(X, U))) := by
  have h1 : (InvertibleSheaf.trivialObjIsoUnit X).hom.app U (trivialOneSection U) =
      (show Γ(𝟙_ X.Modules, U) from
        Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor U) (1 : Γ(X, U))) :=
    app_inv_hom_self (InvertibleSheaf.trivialObjIsoUnit X) U _
  rw [h1]
  exact ConcreteCategory.congr_hom (Scheme.Modules.sectionsFunctor_ε U) (1 : Γ(X, U))

/-- The canonical unit section `trivialOneSection U` of `𝒪_X` is nonvanishing at every `x ∈ U`. -/
lemma trivialOneSection_nonvanishing {X : Scheme.{u}} (U : X.Opens) {x : X} (hx : x ∈ U) :
    x ∈ (InvertibleSheaf.trivial X).obj.nonvanishingLocus (trivialOneSection U) := by
  rw [← Scheme.Modules.nonvanishingLocus_hom_app (InvertibleSheaf.trivialObjIsoUnit X),
    trivialObjIsoUnit_hom_trivialOneSection]
  change x ∈ Scheme.Modules.nonvanishingLocus (SheafOfModules.unit X.ringCatSheaf) (1 : Γ(X, U))
  rw [Scheme.Modules.nonvanishingLocus_unit, Scheme.basicOpen_one]
  exact hx

/-- The trivial metric assigns norm `1` to `trivialOneSection U` at every point above `U`. -/
lemma trivialMetric_norm_trivialOneSection {X : Scheme.{u}} [X.Over (Spec (.of K))]
    (U : X.Opens) {p : X.BerkovichAnalytification K} (hp : p.point ∈ U) :
    (ContinuousMetric.trivialMetric K X).norm U (trivialOneSection U) p = 1 := by
  change X.evalNorm K U
    ((InvertibleSheaf.trivialObjIsoUnit X).hom.app U (trivialOneSection U)) p = 1
  rw [trivialObjIsoUnit_hom_trivialOneSection]
  exact X.evalNorm_one hp

/-- Tensoring a metric `m` on the left with `trivialMetric` agrees with transporting `m` along
`(tensorTrivialLeft L).symm`. -/
lemma tensorProduct_trivialLeft {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {L : InvertibleSheaf X} (m : ContinuousMetric K L) :
    (ContinuousMetric.trivialMetric K X).tensorProduct m =
      m.ofIso (tensorTrivialLeft L).symm := by
  refine norm_eq_of_local_nonvanishing fun p ↦ ?_
  obtain ⟨V, t, hpV⟩ := Scheme.Modules.exists_mem_trivialization L.obj p.point
  let s := Scheme.Modules.trivializationGenerator L.obj t
  have hs : p.point ∈ L.obj.nonvanishingLocus s := by
    rw [Scheme.Modules.nonvanishingLocus_trivializationGenerator]; exact hpV
  refine ⟨V, ContinuousMetric.tensorSection V (trivialOneSection V) s,
    ContinuousMetric.mem_nonvanishingLocus_tensorSection_of_mem
      (trivialOneSection_nonvanishing V hpV) hs, ?_⟩
  rw [ContinuousMetric.tensorProduct_norm_tensorSection,
    trivialMetric_norm_trivialOneSection V hpV, one_mul, ContinuousMetric.ofIso_norm]
  have hhom : (tensorTrivialLeft L).hom.hom.app V
      (ContinuousMetric.tensorSection V (trivialOneSection V) s) = s := by
    change (λ_ L.obj).hom.app V
      (((InvertibleSheaf.trivialObjIsoUnit X).hom ▷ L.obj).app V
        ((ContinuousMetric.tensorObjIso (InvertibleSheaf.trivial X) L).hom.app V
          (ContinuousMetric.tensorSection V (trivialOneSection V) s))) = s
    rw [tensorObjIso_hom_tensorSection, ← MonoidalCategory.tensorHom_id]
    let s' : (Scheme.Modules.sectionsFunctor V).obj L.obj := s
    let t1' : (Scheme.Modules.sectionsFunctor V).obj (InvertibleSheaf.trivial X).obj :=
      trivialOneSection V
    have hlu := ConcreteCategory.congr_hom
      (Functor.LaxMonoidal.left_unitality (Scheme.Modules.sectionsFunctor V) L.obj)
      ((1 : Γ(X, V)) ⊗ₜ[Γ(X, V)] s')
    have hnat := ConcreteCategory.congr_hom
      (Functor.LaxMonoidal.μ_natural (Scheme.Modules.sectionsFunctor V)
        (InvertibleSheaf.trivialObjIsoUnit X).hom (𝟙 L.obj))
      (t1' ⊗ₜ[Γ(X, V)] s')
    have he1 : (InvertibleSheaf.trivialObjIsoUnit X).hom.app V (trivialOneSection V) =
        (show Γ(𝟙_ X.Modules, V) from
          Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor V) (1 : Γ(X, V))) :=
      app_inv_hom_self (InvertibleSheaf.trivialObjIsoUnit X) V _
    have hstep : (((InvertibleSheaf.trivialObjIsoUnit X).hom ⊗ₘ 𝟙 L.obj).app V)
        (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor V)
          (InvertibleSheaf.trivial X).obj L.obj (t1' ⊗ₜ[Γ(X, V)] s')) =
        Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor V) (𝟙_ X.Modules) L.obj
          (Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor V) (1 : Γ(X, V)) ⊗ₜ[Γ(X, V)]
            s') := by
      refine hnat.symm.trans ?_
      change Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor V) (𝟙_ X.Modules) L.obj
        ((show (Scheme.Modules.sectionsFunctor V).obj (𝟙_ X.Modules) from
          (InvertibleSheaf.trivialObjIsoUnit X).hom.app V (trivialOneSection V)) ⊗ₜ[Γ(X, V)]
          s') = _
      rw [he1]
    rw [hstep]
    have hlu' : (λ_ L.obj).hom.app V
        (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor V) (𝟙_ X.Modules) L.obj
          (Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor V) (1 : Γ(X, V)) ⊗ₜ[Γ(X, V)]
            s')) = (1 : Γ(X, V)) • s := hlu.symm
    exact hlu'.trans (one_smul Γ(X, V) s)
  exact congrArg (fun x ↦ m.norm V x p) hhom.symm

private lemma tensorProduct_trivialRight {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {L : InvertibleSheaf X} (m : ContinuousMetric K L) :
    m.tensorProduct (ContinuousMetric.trivialMetric K X) =
      m.ofIso (tensorTrivialRight L).symm := by
  refine norm_eq_of_local_nonvanishing fun p ↦ ?_
  obtain ⟨V, t, hpV⟩ := Scheme.Modules.exists_mem_trivialization L.obj p.point
  let s := Scheme.Modules.trivializationGenerator L.obj t
  have hs : p.point ∈ L.obj.nonvanishingLocus s := by
    rw [Scheme.Modules.nonvanishingLocus_trivializationGenerator]; exact hpV
  refine ⟨V, ContinuousMetric.tensorSection V s (trivialOneSection V),
    ContinuousMetric.mem_nonvanishingLocus_tensorSection_of_mem hs
      (trivialOneSection_nonvanishing V hpV), ?_⟩
  rw [ContinuousMetric.tensorProduct_norm_tensorSection,
    trivialMetric_norm_trivialOneSection V hpV, mul_one, ContinuousMetric.ofIso_norm]
  have hhom : (tensorTrivialRight L).hom.hom.app V
      (ContinuousMetric.tensorSection V s (trivialOneSection V)) = s := by
    change (ρ_ L.obj).hom.app V
      ((L.obj ◁ (InvertibleSheaf.trivialObjIsoUnit X).hom).app V
        ((ContinuousMetric.tensorObjIso L (InvertibleSheaf.trivial X)).hom.app V
          (ContinuousMetric.tensorSection V s (trivialOneSection V)))) = s
    rw [tensorObjIso_hom_tensorSection, ← MonoidalCategory.id_tensorHom]
    let s' : (Scheme.Modules.sectionsFunctor V).obj L.obj := s
    let t1' : (Scheme.Modules.sectionsFunctor V).obj (InvertibleSheaf.trivial X).obj :=
      trivialOneSection V
    have hru := ConcreteCategory.congr_hom
      (Functor.LaxMonoidal.right_unitality (Scheme.Modules.sectionsFunctor V) L.obj)
      (s' ⊗ₜ[Γ(X, V)] (1 : Γ(X, V)))
    have hnat := ConcreteCategory.congr_hom
      (Functor.LaxMonoidal.μ_natural (Scheme.Modules.sectionsFunctor V)
        (𝟙 L.obj) (InvertibleSheaf.trivialObjIsoUnit X).hom)
      (s' ⊗ₜ[Γ(X, V)] t1')
    have he1 : (InvertibleSheaf.trivialObjIsoUnit X).hom.app V (trivialOneSection V) =
        (show Γ(𝟙_ X.Modules, V) from
          Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor V) (1 : Γ(X, V))) :=
      app_inv_hom_self (InvertibleSheaf.trivialObjIsoUnit X) V _
    have hstep : ((𝟙 L.obj ⊗ₘ (InvertibleSheaf.trivialObjIsoUnit X).hom).app V)
        (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor V)
          L.obj (InvertibleSheaf.trivial X).obj (s' ⊗ₜ[Γ(X, V)] t1')) =
        Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor V) L.obj (𝟙_ X.Modules)
          (s' ⊗ₜ[Γ(X, V)]
            Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor V) (1 : Γ(X, V))) := by
      refine hnat.symm.trans ?_
      change Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor V) L.obj (𝟙_ X.Modules)
        (s' ⊗ₜ[Γ(X, V)] (show (Scheme.Modules.sectionsFunctor V).obj (𝟙_ X.Modules) from
          (InvertibleSheaf.trivialObjIsoUnit X).hom.app V (trivialOneSection V))) = _
      rw [he1]
    rw [hstep]
    have hru' : (ρ_ L.obj).hom.app V
        (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor V) L.obj (𝟙_ X.Modules)
          (s' ⊗ₜ[Γ(X, V)]
            Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor V) (1 : Γ(X, V)))) =
        (1 : Γ(X, V)) • s := hru.symm
    exact hru'.trans (one_smul Γ(X, V) s)
  exact congrArg (fun x ↦ m.norm V x p) hhom.symm

private lemma tensorProduct_assoc {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {L₁ L₂ L₃ : InvertibleSheaf X}
    (m₁ : ContinuousMetric K L₁) (m₂ : ContinuousMetric K L₂) (m₃ : ContinuousMetric K L₃) :
    (m₁.tensorProduct m₂).tensorProduct m₃ =
      (m₁.tensorProduct (m₂.tensorProduct m₃)).ofIso (tensorAssoc L₁ L₂ L₃).symm := by
  refine norm_eq_of_local_nonvanishing fun p ↦ ?_
  obtain ⟨V₁, s₁, s₂, h₁, h₂⟩ := exists_localFramePair L₁ L₂ p.point
  obtain ⟨V₃, t₃, hp₃⟩ := Scheme.Modules.exists_mem_trivialization L₃.obj p.point
  let W : X.Opens := V₁ ⊓ V₃
  let e₁ := L₁.obj.presheaf.map (homOfLE inf_le_left : W ⟶ V₁).op s₁
  let e₂ := L₂.obj.presheaf.map (homOfLE inf_le_left : W ⟶ V₁).op s₂
  let e₃ := L₃.obj.presheaf.map (homOfLE inf_le_right : W ⟶ V₃).op
    (Scheme.Modules.trivializationGenerator L₃.obj t₃)
  have he₁ : p.point ∈ L₁.obj.nonvanishingLocus e₁ := by
    rw [Scheme.Modules.nonvanishingLocus_map]
    exact ⟨⟨L₁.obj.nonvanishingLocus_le s₁ h₁, hp₃⟩, h₁⟩
  have he₂ : p.point ∈ L₂.obj.nonvanishingLocus e₂ := by
    rw [Scheme.Modules.nonvanishingLocus_map]
    exact ⟨⟨L₁.obj.nonvanishingLocus_le s₁ h₁, hp₃⟩, h₂⟩
  have he₃ : p.point ∈ L₃.obj.nonvanishingLocus e₃ := by
    rw [Scheme.Modules.nonvanishingLocus_map,
      Scheme.Modules.nonvanishingLocus_trivializationGenerator]
    exact ⟨⟨L₁.obj.nonvanishingLocus_le s₁ h₁, hp₃⟩, hp₃⟩
  refine ⟨W, ContinuousMetric.tensorSection W (ContinuousMetric.tensorSection W e₁ e₂) e₃,
    ContinuousMetric.mem_nonvanishingLocus_tensorSection_of_mem
      (ContinuousMetric.mem_nonvanishingLocus_tensorSection_of_mem he₁ he₂) he₃, ?_⟩
  rw [ContinuousMetric.tensorProduct_norm_tensorSection,
    ContinuousMetric.tensorProduct_norm_tensorSection, ContinuousMetric.ofIso_norm]
  have hhom : (tensorAssoc L₁ L₂ L₃).hom.hom.app W
      (ContinuousMetric.tensorSection W (ContinuousMetric.tensorSection W e₁ e₂) e₃) =
      ContinuousMetric.tensorSection W e₁ (ContinuousMetric.tensorSection W e₂ e₃) := by
    change (ContinuousMetric.tensorObjIso L₁ (L₂.tensorProduct L₃)).inv.app W
      ((L₁.obj ◁ (ContinuousMetric.tensorObjIso L₂ L₃).inv).app W
        ((α_ L₁.obj L₂.obj L₃.obj).hom.app W
          (((ContinuousMetric.tensorObjIso L₁ L₂).hom ▷ L₃.obj).app W
            ((ContinuousMetric.tensorObjIso (L₁.tensorProduct L₂) L₃).hom.app W
              (ContinuousMetric.tensorSection W
                (ContinuousMetric.tensorSection W e₁ e₂) e₃))))) = _
    rw [tensorObjIso_hom_tensorSection,
      ← MonoidalCategory.tensorHom_id, ← MonoidalCategory.id_tensorHom]
    let e₁' : (Scheme.Modules.sectionsFunctor W).obj L₁.obj := e₁
    let e₂' : (Scheme.Modules.sectionsFunctor W).obj L₂.obj := e₂
    let e₃' : (Scheme.Modules.sectionsFunctor W).obj L₃.obj := e₃
    let e₁₂' : (Scheme.Modules.sectionsFunctor W).obj (L₁.tensorProduct L₂).obj :=
      ContinuousMetric.tensorSection W e₁ e₂
    have hassoc := ConcreteCategory.congr_hom
      (Functor.LaxMonoidal.associativity (Scheme.Modules.sectionsFunctor W) L₁.obj L₂.obj L₃.obj)
      ((e₁' ⊗ₜ[Γ(X, W)] e₂') ⊗ₜ[Γ(X, W)] e₃')
    have hnatL := ConcreteCategory.congr_hom
      (Functor.LaxMonoidal.μ_natural (Scheme.Modules.sectionsFunctor W)
        (ContinuousMetric.tensorObjIso L₁ L₂).hom (𝟙 L₃.obj))
      (e₁₂' ⊗ₜ[Γ(X, W)] e₃')
    have hnatR := ConcreteCategory.congr_hom
      (Functor.LaxMonoidal.μ_natural (Scheme.Modules.sectionsFunctor W)
        (𝟙 L₁.obj) (ContinuousMetric.tensorObjIso L₂ L₃).inv)
      (e₁' ⊗ₜ[Γ(X, W)] Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor W) L₂.obj L₃.obj
        (e₂' ⊗ₜ[Γ(X, W)] e₃'))
    have hcancel12 : (ContinuousMetric.tensorObjIso L₁ L₂).hom.app W
        (ContinuousMetric.tensorSection W e₁ e₂) =
        Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor W) L₁.obj L₂.obj
          (e₁' ⊗ₜ[Γ(X, W)] e₂') :=
      tensorObjIso_hom_tensorSection W e₁ e₂
    have h1 : (((ContinuousMetric.tensorObjIso L₁ L₂).hom ⊗ₘ 𝟙 L₃.obj).app W)
        (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor W) (L₁.tensorProduct L₂).obj L₃.obj
          (e₁₂' ⊗ₜ[Γ(X, W)] e₃')) =
        Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor W) (L₁.obj ⊗ L₂.obj) L₃.obj
          (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor W) L₁.obj L₂.obj
            (e₁' ⊗ₜ[Γ(X, W)] e₂') ⊗ₜ[Γ(X, W)] e₃') := by
      refine hnatL.symm.trans ?_
      change Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor W) (L₁.obj ⊗ L₂.obj) L₃.obj
        ((show (Scheme.Modules.sectionsFunctor W).obj (L₁.obj ⊗ L₂.obj) from
          (ContinuousMetric.tensorObjIso L₁ L₂).hom.app W
            (ContinuousMetric.tensorSection W e₁ e₂)) ⊗ₜ[Γ(X, W)] e₃') = _
      rw [hcancel12]
    rw [h1]
    have h2 : ((α_ L₁.obj L₂.obj L₃.obj).hom.app W)
        (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor W) (L₁.obj ⊗ L₂.obj) L₃.obj
          (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor W) L₁.obj L₂.obj
            (e₁' ⊗ₜ[Γ(X, W)] e₂') ⊗ₜ[Γ(X, W)] e₃')) =
        Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor W) L₁.obj (L₂.obj ⊗ L₃.obj)
          (e₁' ⊗ₜ[Γ(X, W)] Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor W) L₂.obj L₃.obj
            (e₂' ⊗ₜ[Γ(X, W)] e₃')) := hassoc
    rw [h2, ContinuousMetric.tensorSection_eq_μ W e₁]
    refine congrArg ((ContinuousMetric.tensorObjIso L₁ (L₂.tensorProduct L₃)).inv.app W) ?_
    refine hnatR.symm.trans ?_
    change Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor W) L₁.obj (L₂.tensorProduct L₃).obj
      (e₁' ⊗ₜ[Γ(X, W)] (show (Scheme.Modules.sectionsFunctor W).obj (L₂.tensorProduct L₃).obj from
        (ContinuousMetric.tensorObjIso L₂ L₃).inv.app W
          (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor W) L₂.obj L₃.obj
            (e₂' ⊗ₜ[Γ(X, W)] e₃')))) = _
    rw [ContinuousMetric.tensorSection_eq_μ W e₂ e₃]
  change _ = (m₁.tensorProduct (m₂.tensorProduct m₃)).norm W
    ((tensorAssoc L₁ L₂ L₃).hom.hom.app W _) p
  rw [hhom, ContinuousMetric.tensorProduct_norm_tensorSection,
    ContinuousMetric.tensorProduct_norm_tensorSection, mul_assoc]

/-- The first power metric `m.pow 1` is `m` transported along `(tensorTrivialLeft L).symm`. -/
lemma pow_one_eq_ofIso {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {L : InvertibleSheaf X} (m : ContinuousMetric K L) :
    m.pow 1 = m.ofIso (tensorTrivialLeft L).symm :=
  tensorProduct_trivialLeft m

private lemma pow_add_eq_ofIso {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {L : InvertibleSheaf X} (m : ContinuousMetric K L) (a b : ℕ) :
    ((m.pow a).tensorProduct (m.pow b)).ofIso (powAddIso L a b) = m.pow (a + b) := by
  induction b with
  | zero =>
    change ((m.pow a).tensorProduct (ContinuousMetric.trivialMetric K X)).ofIso
      (tensorTrivialRight (L.npow a)) = m.pow a
    rw [tensorProduct_trivialRight, ContinuousMetric.ofIso_ofIso, Iso.symm_self_id,
      ContinuousMetric.ofIso_refl]
  | succ b ih =>
    change ((m.pow a).tensorProduct ((m.pow b).tensorProduct m)).ofIso
      ((tensorAssoc (L.npow a) (L.npow b) L).symm ≪≫ tensorCongrLeft (powAddIso L a b)) =
      (m.pow (a + b)).tensorProduct m
    rw [← ContinuousMetric.ofIso_ofIso, ← tensorProduct_assoc, ← tensorProduct_ofIso_left, ih]

/-- Transporting `(m.pow a).pow b` along `powMulIso L a b` yields `m.pow (a * b)`. -/
lemma pow_mul_eq_ofIso {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {L : InvertibleSheaf X} (m : ContinuousMetric K L) (a b : ℕ) :
    ((m.pow a).pow b).ofIso (powMulIso L a b) = m.pow (a * b) := by
  induction b with
  | zero =>
    change (ContinuousMetric.trivialMetric K X).ofIso (Iso.refl _) =
      ContinuousMetric.trivialMetric K X
    exact ContinuousMetric.ofIso_refl _
  | succ b ih =>
    change (((m.pow a).pow b).tensorProduct (m.pow a)).ofIso
      (tensorCongrLeft (powMulIso L a b) ≪≫ powAddIso L (a * b) a) =
      m.pow (a * b + a)
    rw [← ContinuousMetric.ofIso_ofIso, ← tensorProduct_ofIso_left, ih, pow_add_eq_ofIso]

/-- Transporting `m.pow a` along `eqToIso (congrArg L.npow h)` for `h : a = b` yields `m.pow b`. -/
lemma ofIso_eqToIso_pow {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {L : InvertibleSheaf X} (m : ContinuousMetric K L) {a b : ℕ} (h : a = b) :
    (m.pow a).ofIso (eqToIso (congrArg L.npow h)) = m.pow b := by
  subst h
  exact ContinuousMetric.ofIso_refl _

/-- Automorphism of an invertible sheaf `L` over `Spec K` given by multiplication by `a ∈ Kˣ`. -/
noncomputable def scalarIso {X : Scheme.{u}} [X.Over (Spec (.of K))] (a : Kˣ)
    (L : InvertibleSheaf X) : L ≅ L := by
  let sc (r : K) (U : X.Opens) : Γ(X, U) :=
    X.presheaf.map (homOfLE le_top : U ⟶ ⊤).op
      ((X ↘ Spec (.of K)).appTop ((Scheme.ΓSpecIso (.of K)).inv r))
  have hsc_nat : ∀ (r : K) {U V : (X.Opens)ᵒᵖ} (i : U ⟶ V),
      X.ringCatSheaf.obj.map i (show X.ringCatSheaf.obj.obj U from sc r (unop U)) =
        (show X.ringCatSheaf.obj.obj V from sc r (unop V)) := by
    intro r U V i
    dsimp only [sc]
    change (X.presheaf.map (homOfLE le_top).op ≫ X.presheaf.map i) _ = _
    rw [← Functor.map_comp]
    rfl
  let mkHom (r : K) : L.obj ⟶ L.obj :=
    ⟨{ app := fun U ↦
         let c : X.ringCatSheaf.obj.obj U := sc r (unop U)
         ModuleCat.ofHom (R := X.ringCatSheaf.obj.obj U)
           { toFun := fun s ↦ c • s
             map_add' := fun s₁ s₂ ↦ smul_add c s₁ s₂
             map_smul' := fun d s ↦ by
               simp only [RingHom.id_apply]
               rw [smul_smul, smul_smul]
               congr 1
               exact mul_comm (sc r (unop U)) (show Γ(X, unop U) from d) }
       naturality := fun {U V} i ↦ by
         ext s
         change (show X.ringCatSheaf.obj.obj V from sc r (unop V)) • L.obj.val.map i s =
           L.obj.val.map i ((show X.ringCatSheaf.obj.obj U from sc r (unop U)) • s)
         rw [PresheafOfModules.map_smul, hsc_nat r i] }⟩
  have hsc_mul : ∀ (r₁ r₂ : K) (U : X.Opens), sc r₁ U * sc r₂ U = sc (r₁ * r₂) U :=
    fun r₁ r₂ U ↦ by dsimp only [sc]; rw [← map_mul, ← map_mul, ← map_mul]
  have hsc_one : ∀ U : X.Opens, sc 1 U = 1 := fun U ↦ by
    dsimp only [sc]; rw [map_one, map_one, map_one]
  refine invIsoMk
    { hom := mkHom (a : K)
      inv := mkHom ((a⁻¹ : Kˣ) : K)
      hom_inv_id := by
        ext U s
        change sc ((a⁻¹ : Kˣ) : K) U • (sc (a : K) U • s) = s
        rw [smul_smul, hsc_mul, Units.inv_mul, hsc_one, one_smul]
      inv_hom_id := by
        ext U s
        change sc (a : K) U • (sc ((a⁻¹ : Kˣ) : K) U • s) = s
        rw [smul_smul, hsc_mul, Units.mul_inv, hsc_one, one_smul] }

private lemma evalNorm_scalarIso {X : Scheme.{u}} [X.Over (Spec (.of K))] (r : K) (U : X.Opens)
    {p : X.BerkovichAnalytification K} (hp : p.point ∈ U) :
    X.evalNorm K U (X.presheaf.map (homOfLE le_top).op
      ((X ↘ Spec (.of K)).appTop ((Scheme.ΓSpecIso (.of K)).inv r))) p = ‖r‖ := by
  rw [X.evalNorm_res le_top _ hp, X.evalNorm_of_mem _ trivial]
  have hev : X.evaluation ⊤ p.point trivial
      ((X ↘ Spec (.of K)).appTop ((Scheme.ΓSpecIso (.of K)).inv r)) =
      X.residueFieldFromBase K p.point r := by
    rw [Scheme.residueFieldFromBase_eq_Γevaluation K X p.point]; rfl
  rw [hev, p.extends_norm]

/-- Applying `scalarIso a L` multiplies the metric norm of any local section by `‖(a : K)‖`. -/
lemma scalarIso_norm {X : Scheme.{u}} [X.Over (Spec (.of K))] (a : Kˣ)
    {L : InvertibleSheaf X} (m : ContinuousMetric K L) (U : X.Opens) (s : Γ(L.obj, U))
    (p : X.BerkovichAnalytification K) :
    m.norm U ((scalarIso a L).hom.hom.app U s) p = ‖(a : K)‖ * m.norm U s p := by
  let cU : Γ(X, U) := X.presheaf.map (homOfLE le_top : U ⟶ ⊤).op
    ((X ↘ Spec (.of K)).appTop ((Scheme.ΓSpecIso (.of K)).inv (a : K)))
  have hact : (scalarIso a L).hom.hom.app U s = cU • s := rfl
  rw [hact]
  by_cases hp : p.point ∈ U
  · rw [m.norm_smul, evalNorm_scalarIso (a : K) U hp]
  · rw [m.norm_of_notMem U _ p hp, m.norm_of_notMem U s p hp, mul_zero]

end ModelMetric

end ModelMetricAPI

end AlgebraicGeometry
