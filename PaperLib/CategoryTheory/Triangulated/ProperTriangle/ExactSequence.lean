module

public import PaperLib.CategoryTheory.Triangulated.ProperTriangle.Basic

/-!
# Proper-Class Exact Sequences, Composition of Inflations/Deflations, and Resolutions

Develops Beligiannis's calculus of `ξ`-inflations, `ξ`-deflations, `ξ`-exact sequences,
resolutions, coresolutions, and finite `ξ`-exact sequences for a proper class of triangles `ξ`
in a pretriangulated or triangulated category.

## Main declarations

* `PaperLib.CategoryTheory.Triangulated.ProperClass.comp_inflation_mem`,
  `PaperLib.CategoryTheory.Triangulated.ProperClass.octahedron_triangle_mem`,
  `PaperLib.CategoryTheory.Triangulated.ProperClass.comp_deflation_mem`,
  `PaperLib.CategoryTheory.Triangulated.ProperClass.octahedron'_triangle_mem`: closure of
  `ξ`-inflations and `ξ`-deflations under composition and octahedral third-column membership.
* `PaperLib.CategoryTheory.Triangulated.isContravariantHomExact_iff_surj`,
  `PaperLib.CategoryTheory.Triangulated.isCovariantHomExact_iff_surj`,
  `PaperLib.CategoryTheory.Triangulated.isContravariantHomExact_shift_iff`,
  `PaperLib.CategoryTheory.Triangulated.isCovariantHomExact_shift_iff`,
  `PaperLib.CategoryTheory.Triangulated.isContravariantHomExactAt_biproduct_iff`,
  `PaperLib.CategoryTheory.Triangulated.isCovariantHomExactAt_biproduct_iff`: surjectivity,
  shift, and biproduct criteria for relative `Hom`-exactness.
* `PaperLib.CategoryTheory.Triangulated.ProperClass.ExactSeq`,
  `PaperLib.CategoryTheory.Triangulated.ProperClass.Resolution`,
  `PaperLib.CategoryTheory.Triangulated.ProperClass.Coresolution`,
  `PaperLib.CategoryTheory.Triangulated.ProperClass.FiniteExactSeq`: two-sided `ξ`-exact
  sequences, one-sided resolutions and coresolutions, and finite `ξ`-exact sequences together
  with their structural API.

## References

* A. Beligiannis, *Relative Homological Algebra and Purity in Triangulated Categories*,
  J. Algebra 227 (2000), no. 1, 268–361, doi:10.1006/jabr.1999.8237.
* A. Neeman, *Triangulated Categories*, Annals of Mathematics Studies 148, Princeton University
  Press, 2001, doi:10.1515/9781400837212.
* D. Happel, *Triangulated Categories in the Representation of Finite Dimensional Algebras*,
  LMS Lecture Note Series 119, Cambridge University Press, 1988, doi:10.1017/cbo9780511629228.
-/

public section

universe v u

namespace PaperLib.CategoryTheory.Triangulated

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.Pretriangulated
  _root_.CategoryTheory.Triangulated Preadditive ZeroObject

section HomExactAPI

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- For a shift-stable property `𝒳`, a distinguished triangle `T` is contravariantly
`𝒳`-`Hom`-exact if and only if every morphism from `T.obj₁` into an object of `𝒳` factors
through `T.mor₁`. -/
theorem isContravariantHomExact_iff_surj {𝒳 : ObjectProperty C} [𝒳.IsStableUnderShift ℤ]
    {T : Triangle C} (hT : T ∈ distTriang C) :
    IsContravariantHomExact 𝒳 T ↔
      ∀ ⦃X : C⦄, 𝒳 X → ∀ φ : T.obj₁ ⟶ X, ∃ ψ : T.obj₂ ⟶ X, T.mor₁ ≫ ψ = φ := by
  refine ⟨fun h _ hX φ ↦ (h hX).2.2 φ, fun h ↦
    (isContravariantHomExact_iff_zero hT).mpr fun X hX ψ ↦ ?_⟩
  have hX' : 𝒳 (X⟦(-1 : ℤ)⟧) := 𝒳.le_shift (-1 : ℤ) X hX
  let e := shiftFunctorCompIsoId C (1 : ℤ) (-1 : ℤ) (add_neg_cancel 1)
  obtain ⟨b, hb⟩ := h hX' (e.inv.app T.obj₁ ≫ ψ⟦(-1 : ℤ)⟧')
  apply (shiftFunctor C (-1 : ℤ)).map_injective
  rw [Functor.map_comp, Functor.map_zero]
  have h1 : ψ⟦(-1 : ℤ)⟧' = e.hom.app T.obj₁ ≫ (T.mor₁ ≫ b) := by
    rw [hb, ← Category.assoc, e.hom_inv_id_app, Category.id_comp]
  have hnat : (T.mor₁⟦(1 : ℤ)⟧')⟦(-1 : ℤ)⟧' ≫ e.hom.app T.obj₂ =
      e.hom.app T.obj₁ ≫ T.mor₁ :=
    e.hom.naturality T.mor₁
  calc
    T.mor₃⟦(-1 : ℤ)⟧' ≫ ψ⟦(-1 : ℤ)⟧'
        = T.mor₃⟦(-1 : ℤ)⟧' ≫ (e.hom.app T.obj₁ ≫ T.mor₁) ≫ b := by
          rw [h1, Category.assoc]
    _ = (T.mor₃⟦(-1 : ℤ)⟧' ≫ (T.mor₁⟦(1 : ℤ)⟧')⟦(-1 : ℤ)⟧') ≫ e.hom.app T.obj₂ ≫ b := by
          rw [← hnat, Category.assoc, Category.assoc]
    _ = 0 := by
          rw [← Functor.map_comp, comp_distTriang_mor_zero₃₁ _ hT, Functor.map_zero,
            zero_comp]

/-- For a shift-stable property `𝒳`, a distinguished triangle `T` is covariantly
`𝒳`-`Hom`-exact if and only if every morphism from an object of `𝒳` into `T.obj₃` factors
through `T.mor₂`. -/
theorem isCovariantHomExact_iff_surj {𝒳 : ObjectProperty C} [𝒳.IsStableUnderShift ℤ]
    {T : Triangle C} (hT : T ∈ distTriang C) :
    IsCovariantHomExact 𝒳 T ↔
      ∀ ⦃X : C⦄, 𝒳 X → ∀ φ : X ⟶ T.obj₃, ∃ ψ : X ⟶ T.obj₂, ψ ≫ T.mor₂ = φ := by
  refine ⟨fun h _ hX φ ↦ (h hX).2.2 φ, fun h ↦
    (isCovariantHomExact_iff_zero hT).mpr fun X hX ψ ↦ ?_⟩
  obtain ⟨b, rfl⟩ := h hX ψ
  rw [Category.assoc, comp_distTriang_mor_zero₂₃ _ hT, comp_zero]

/-- Contravariant `𝒳`-`Hom`-exactness of distinguished triangles is invariant under shifts when `𝒳`
is shift-stable. -/
theorem isContravariantHomExact_shift_iff {𝒳 : ObjectProperty C} [𝒳.IsStableUnderShift ℤ]
    {T : Triangle C} (hT : T ∈ distTriang C) (k : ℤ) :
    IsContravariantHomExact 𝒳 ((Triangle.shiftFunctor C k).obj T) ↔
      IsContravariantHomExact 𝒳 T := by
  have hTk : (Triangle.shiftFunctor C k).obj T ∈ distTriang C := Triangle.shift_distinguished T hT k
  simp only [isContravariantHomExact_iff_surj hTk, isContravariantHomExact_iff_surj hT]
  dsimp only [Triangle.shiftFunctor, Triangle.mk]
  refine ⟨fun h X hX φ ↦ ?_, fun h X hX φ ↦ ?_⟩
  · obtain ⟨ψ, hψ⟩ := h (𝒳.le_shift k X hX) (k.negOnePow • φ⟦k⟧')
    rw [Linear.units_smul_comp] at hψ
    have hψ' : T.mor₁⟦k⟧' ≫ ψ = φ⟦k⟧' := by
      have := congrArg (k.negOnePow⁻¹ • ·) hψ
      rwa [inv_smul_smul, inv_smul_smul] at this
    refine ⟨(shiftFunctor C k).preimage ψ, (shiftFunctor C k).map_injective ?_⟩
    simpa [Functor.map_comp] using hψ'
  · let e := shiftFunctorCompIsoId C (-k) k (neg_add_cancel k)
    let φ' : T.obj₁ ⟶ X⟦(-k : ℤ)⟧ :=
      (shiftFunctor C k).preimage (k.negOnePow⁻¹ • (φ ≫ e.inv.app X))
    obtain ⟨b, hb⟩ := h (𝒳.le_shift (-k : ℤ) X hX) φ'
    refine ⟨b⟦k⟧' ≫ e.hom.app X, ?_⟩
    rw [Linear.units_smul_comp, ← Category.assoc, ← Functor.map_comp, hb]
    dsimp only [φ']
    rw [Functor.map_preimage, Linear.units_smul_comp, smul_smul, mul_inv_cancel, one_smul,
      Category.assoc, e.inv_hom_id_app]
    dsimp only [Functor.id_obj]
    rw [Category.comp_id]

/-- Covariant `𝒳`-`Hom`-exactness of distinguished triangles is invariant under shifts when `𝒳`
is shift-stable. -/
theorem isCovariantHomExact_shift_iff {𝒳 : ObjectProperty C} [𝒳.IsStableUnderShift ℤ]
    {T : Triangle C} (hT : T ∈ distTriang C) (k : ℤ) :
    IsCovariantHomExact 𝒳 ((Triangle.shiftFunctor C k).obj T) ↔
      IsCovariantHomExact 𝒳 T := by
  have hTk : (Triangle.shiftFunctor C k).obj T ∈ distTriang C := Triangle.shift_distinguished T hT k
  rw [isCovariantHomExact_iff_surj hTk, isCovariantHomExact_iff_surj hT]
  dsimp only [Triangle.shiftFunctor, Triangle.mk]
  refine ⟨fun h X hX φ ↦ ?_, fun h X hX φ ↦ ?_⟩
  · obtain ⟨ψ, hψ⟩ := h (𝒳.le_shift k X hX) (k.negOnePow • φ⟦k⟧')
    rw [Linear.comp_units_smul] at hψ
    have hψ' : ψ ≫ T.mor₂⟦k⟧' = φ⟦k⟧' := by
      have := congrArg (k.negOnePow⁻¹ • ·) hψ
      rwa [inv_smul_smul, inv_smul_smul] at this
    refine ⟨(shiftFunctor C k).preimage ψ, (shiftFunctor C k).map_injective ?_⟩
    simpa [Functor.map_comp] using hψ'
  · let e := shiftFunctorCompIsoId C (-k) k (neg_add_cancel k)
    let φ' : X⟦(-k : ℤ)⟧ ⟶ T.obj₃ :=
      (shiftFunctor C k).preimage (k.negOnePow⁻¹ • (e.hom.app X ≫ φ))
    obtain ⟨b, hb⟩ := h (𝒳.le_shift (-k : ℤ) X hX) φ'
    refine ⟨e.inv.app X ≫ b⟦k⟧', ?_⟩
    rw [Linear.comp_units_smul, Category.assoc, ← Functor.map_comp, hb]
    dsimp only [φ']
    rw [Functor.map_preimage, Linear.comp_units_smul, smul_smul, mul_inv_cancel, one_smul,
      ← Category.assoc, e.inv_hom_id_app]
    dsimp only [Functor.id_obj]
    rw [Category.id_comp]

private noncomputable def biproductTriangleIsoMk (T₁ T₂ : Triangle C) :
    biproductTriangle T₁ T₂ ≅
      Triangle.mk (biprod.map T₁.mor₁ T₂.mor₁) (biprod.map T₁.mor₂ T₂.mor₂)
        (biprod.map T₁.mor₃ T₂.mor₃ ≫
          biprod.desc (biprod.inl⟦(1 : ℤ)⟧') (biprod.inr⟦(1 : ℤ)⟧')) :=
  Iso.refl (biproductTriangle T₁ T₂)

/-- Contravariant `Hom`-exactness at `X` for a binary biproduct of triangles is equivalent to
contravariant `Hom`-exactness at `X` for both factors. -/
theorem isContravariantHomExactAt_biproduct_iff (X : C) (T₁ T₂ : Triangle C) :
    IsContravariantHomExactAt X (biproductTriangle T₁ T₂) ↔
      IsContravariantHomExactAt X T₁ ∧ IsContravariantHomExactAt X T₂ := by
  let T' := Triangle.mk (biprod.map T₁.mor₁ T₂.mor₁) (biprod.map T₁.mor₂ T₂.mor₂)
    (biprod.map T₁.mor₃ T₂.mor₃ ≫
      biprod.desc (biprod.inl⟦(1 : ℤ)⟧') (biprod.inr⟦(1 : ℤ)⟧'))
  have he : IsContravariantHomExactAt X (biproductTriangle T₁ T₂) ↔
      IsContravariantHomExactAt X T' :=
    ⟨fun h ↦ h.of_iso (biproductTriangleIsoMk T₁ T₂),
      fun h ↦ h.of_iso (biproductTriangleIsoMk T₁ T₂).symm⟩
  rw [he]
  dsimp only [T', Triangle.mk]
  refine ⟨fun ⟨hi, hex, hs⟩ ↦ ⟨⟨fun φ₁ φ₂ hφ ↦ ?_, fun φ ↦ ⟨fun hφ ↦ ?_, fun ⟨ψ, hψ⟩ ↦ ?_⟩,
        fun φ ↦ ?_⟩,
      ⟨fun φ₁ φ₂ hφ ↦ ?_, fun φ ↦ ⟨fun hφ ↦ ?_, fun ⟨ψ, hψ⟩ ↦ ?_⟩, fun φ ↦ ?_⟩⟩,
    fun ⟨⟨hi₁, hex₁, hs₁⟩, ⟨hi₂, hex₂, hs₂⟩⟩ ↦
      ⟨fun φ₁ φ₂ hφ ↦ ?_, fun φ ↦ ⟨fun hφ ↦ ?_, fun ⟨ψ, hψ⟩ ↦ ?_⟩, fun φ ↦ ?_⟩⟩
  · have h := hi (show biprod.map T₁.mor₂ T₂.mor₂ ≫ biprod.desc φ₁ 0 =
        biprod.map T₁.mor₂ T₂.mor₂ ≫ biprod.desc φ₂ 0 by apply biprod.hom_ext' <;> simp [hφ])
    simpa using congrArg (biprod.inl ≫ ·) h
  · obtain ⟨ψ, hψ⟩ := (hex (biprod.desc φ 0)).mp (by apply biprod.hom_ext' <;> simp [hφ])
    exact ⟨biprod.inl ≫ ψ, by simpa [Category.assoc] using congrArg (biprod.inl ≫ ·) hψ⟩
  · simpa [Category.assoc] using congrArg (biprod.inl ≫ ·)
      ((hex (biprod.desc φ 0)).mpr ⟨biprod.desc ψ 0, by apply biprod.hom_ext' <;> simp [hψ]⟩)
  · obtain ⟨ψ, hψ⟩ := hs (biprod.fst ≫ φ)
    exact ⟨biprod.inl ≫ ψ, by simpa [Category.assoc] using congrArg (biprod.inl ≫ ·) hψ⟩
  · have h := hi (show biprod.map T₁.mor₂ T₂.mor₂ ≫ biprod.desc 0 φ₁ =
        biprod.map T₁.mor₂ T₂.mor₂ ≫ biprod.desc 0 φ₂ by apply biprod.hom_ext' <;> simp [hφ])
    simpa using congrArg (biprod.inr ≫ ·) h
  · obtain ⟨ψ, hψ⟩ := (hex (biprod.desc 0 φ)).mp (by apply biprod.hom_ext' <;> simp [hφ])
    exact ⟨biprod.inr ≫ ψ, by simpa [Category.assoc] using congrArg (biprod.inr ≫ ·) hψ⟩
  · simpa [Category.assoc] using congrArg (biprod.inr ≫ ·)
      ((hex (biprod.desc 0 φ)).mpr ⟨biprod.desc 0 ψ, by apply biprod.hom_ext' <;> simp [hψ]⟩)
  · obtain ⟨ψ, hψ⟩ := hs (biprod.snd ≫ φ)
    exact ⟨biprod.inr ≫ ψ, by simpa [Category.assoc] using congrArg (biprod.inr ≫ ·) hψ⟩
  · apply biprod.hom_ext'
    · exact hi₁ (by simpa [Category.assoc] using congrArg (biprod.inl ≫ ·) hφ)
    · exact hi₂ (by simpa [Category.assoc] using congrArg (biprod.inr ≫ ·) hφ)
  · obtain ⟨ψ₁, hψ₁⟩ := (hex₁ (biprod.inl ≫ φ)).mp
      (by simpa [Category.assoc] using congrArg (biprod.inl ≫ ·) hφ)
    obtain ⟨ψ₂, hψ₂⟩ := (hex₂ (biprod.inr ≫ φ)).mp
      (by simpa [Category.assoc] using congrArg (biprod.inr ≫ ·) hφ)
    exact ⟨biprod.desc ψ₁ ψ₂, by apply biprod.hom_ext' <;> simp [hψ₁, hψ₂]⟩
  · apply biprod.hom_ext'
    · simpa [Category.assoc] using (hex₁ (biprod.inl ≫ φ)).mpr
        ⟨biprod.inl ≫ ψ, by simpa [Category.assoc] using congrArg (biprod.inl ≫ ·) hψ⟩
    · simpa [Category.assoc] using (hex₂ (biprod.inr ≫ φ)).mpr
        ⟨biprod.inr ≫ ψ, by simpa [Category.assoc] using congrArg (biprod.inr ≫ ·) hψ⟩
  · obtain ⟨ψ₁, hψ₁⟩ := hs₁ (biprod.inl ≫ φ)
    obtain ⟨ψ₂, hψ₂⟩ := hs₂ (biprod.inr ≫ φ)
    exact ⟨biprod.desc ψ₁ ψ₂, by apply biprod.hom_ext' <;> simp [hψ₁, hψ₂]⟩

/-- Covariant `Hom`-exactness at `X` for a binary biproduct of triangles is equivalent to
covariant `Hom`-exactness at `X` for both factors. -/
theorem isCovariantHomExactAt_biproduct_iff (X : C) (T₁ T₂ : Triangle C) :
    IsCovariantHomExactAt X (biproductTriangle T₁ T₂) ↔
      IsCovariantHomExactAt X T₁ ∧ IsCovariantHomExactAt X T₂ := by
  let T' := Triangle.mk (biprod.map T₁.mor₁ T₂.mor₁) (biprod.map T₁.mor₂ T₂.mor₂)
    (biprod.map T₁.mor₃ T₂.mor₃ ≫
      biprod.desc (biprod.inl⟦(1 : ℤ)⟧') (biprod.inr⟦(1 : ℤ)⟧'))
  have he : IsCovariantHomExactAt X (biproductTriangle T₁ T₂) ↔
      IsCovariantHomExactAt X T' :=
    ⟨fun h ↦ h.of_iso (biproductTriangleIsoMk T₁ T₂),
      fun h ↦ h.of_iso (biproductTriangleIsoMk T₁ T₂).symm⟩
  rw [he]
  dsimp only [T', Triangle.mk]
  refine ⟨fun ⟨hi, hex, hs⟩ ↦ ⟨⟨fun φ₁ φ₂ hφ ↦ ?_, fun φ ↦ ⟨fun hφ ↦ ?_, fun ⟨ψ, hψ⟩ ↦ ?_⟩,
        fun φ ↦ ?_⟩,
      ⟨fun φ₁ φ₂ hφ ↦ ?_, fun φ ↦ ⟨fun hφ ↦ ?_, fun ⟨ψ, hψ⟩ ↦ ?_⟩, fun φ ↦ ?_⟩⟩,
    fun ⟨⟨hi₁, hex₁, hs₁⟩, ⟨hi₂, hex₂, hs₂⟩⟩ ↦
      ⟨fun φ₁ φ₂ hφ ↦ ?_, fun φ ↦ ⟨fun hφ ↦ ?_, fun ⟨ψ, hψ⟩ ↦ ?_⟩, fun φ ↦ ?_⟩⟩
  · have h := hi (show biprod.lift φ₁ 0 ≫ biprod.map T₁.mor₁ T₂.mor₁ =
        biprod.lift φ₂ 0 ≫ biprod.map T₁.mor₁ T₂.mor₁ by apply biprod.hom_ext <;> simp [hφ])
    simpa using congrArg (· ≫ biprod.fst) h
  · obtain ⟨ψ, hψ⟩ := (hex (biprod.lift φ 0)).mp (by
      apply biprod.hom_ext <;> simp [Category.assoc, hφ])
    exact ⟨ψ ≫ biprod.fst, by simpa [Category.assoc] using congrArg (· ≫ biprod.fst) hψ⟩
  · simpa [Category.assoc] using congrArg (· ≫ biprod.fst)
      ((hex (biprod.lift φ 0)).mpr ⟨biprod.lift ψ 0, by apply biprod.hom_ext <;> simp [hψ]⟩)
  · obtain ⟨ψ, hψ⟩ := hs (φ ≫ biprod.inl)
    exact ⟨ψ ≫ biprod.fst, by simpa [Category.assoc] using congrArg (· ≫ biprod.fst) hψ⟩
  · have h := hi (show biprod.lift 0 φ₁ ≫ biprod.map T₁.mor₁ T₂.mor₁ =
        biprod.lift 0 φ₂ ≫ biprod.map T₁.mor₁ T₂.mor₁ by apply biprod.hom_ext <;> simp [hφ])
    simpa using congrArg (· ≫ biprod.snd) h
  · obtain ⟨ψ, hψ⟩ := (hex (biprod.lift 0 φ)).mp (by
      apply biprod.hom_ext <;> simp [Category.assoc, hφ])
    exact ⟨ψ ≫ biprod.snd, by simpa [Category.assoc] using congrArg (· ≫ biprod.snd) hψ⟩
  · simpa [Category.assoc] using congrArg (· ≫ biprod.snd)
      ((hex (biprod.lift 0 φ)).mpr ⟨biprod.lift 0 ψ, by apply biprod.hom_ext <;> simp [hψ]⟩)
  · obtain ⟨ψ, hψ⟩ := hs (φ ≫ biprod.inr)
    exact ⟨ψ ≫ biprod.snd, by simpa [Category.assoc] using congrArg (· ≫ biprod.snd) hψ⟩
  · apply biprod.hom_ext
    · exact hi₁ (by simpa [Category.assoc] using congrArg (· ≫ biprod.fst) hφ)
    · exact hi₂ (by simpa [Category.assoc] using congrArg (· ≫ biprod.snd) hφ)
  · obtain ⟨ψ₁, hψ₁⟩ := (hex₁ (φ ≫ biprod.fst)).mp
      (by simpa [Category.assoc] using congrArg (· ≫ biprod.fst) hφ)
    obtain ⟨ψ₂, hψ₂⟩ := (hex₂ (φ ≫ biprod.snd)).mp
      (by simpa [Category.assoc] using congrArg (· ≫ biprod.snd) hφ)
    exact ⟨biprod.lift ψ₁ ψ₂, by apply biprod.hom_ext <;> simp [hψ₁, hψ₂]⟩
  · apply biprod.hom_ext
    · simpa [Category.assoc] using (hex₁ (φ ≫ biprod.fst)).mpr
        ⟨ψ ≫ biprod.fst, by simpa [Category.assoc] using congrArg (· ≫ biprod.fst) hψ⟩
    · simpa [Category.assoc] using (hex₂ (φ ≫ biprod.snd)).mpr
        ⟨ψ ≫ biprod.snd, by simpa [Category.assoc] using congrArg (· ≫ biprod.snd) hψ⟩
  · obtain ⟨ψ₁, hψ₁⟩ := hs₁ (φ ≫ biprod.fst)
    obtain ⟨ψ₂, hψ₂⟩ := hs₂ (φ ≫ biprod.snd)
    exact ⟨biprod.lift ψ₁ ψ₂, by apply biprod.hom_ext <;> simp [hψ₁, hψ₂]⟩

/-- Contravariant `𝒳`-`Hom`-exactness distributes over binary biproducts of triangles. -/
theorem isContravariantHomExact_biproduct_iff (𝒳 : ObjectProperty C) (T₁ T₂ : Triangle C) :
    IsContravariantHomExact 𝒳 (biproductTriangle T₁ T₂) ↔
      IsContravariantHomExact 𝒳 T₁ ∧ IsContravariantHomExact 𝒳 T₂ :=
  ⟨fun h ↦ ⟨fun X hX ↦ ((isContravariantHomExactAt_biproduct_iff X T₁ T₂).mp (h hX)).1,
      fun X hX ↦ ((isContravariantHomExactAt_biproduct_iff X T₁ T₂).mp (h hX)).2⟩,
   fun ⟨h₁, h₂⟩ X hX ↦ (isContravariantHomExactAt_biproduct_iff X T₁ T₂).mpr ⟨h₁ hX, h₂ hX⟩⟩

/-- Covariant `𝒳`-`Hom`-exactness distributes over binary biproducts of triangles. -/
theorem isCovariantHomExact_biproduct_iff (𝒳 : ObjectProperty C) (T₁ T₂ : Triangle C) :
    IsCovariantHomExact 𝒳 (biproductTriangle T₁ T₂) ↔
      IsCovariantHomExact 𝒳 T₁ ∧ IsCovariantHomExact 𝒳 T₂ :=
  ⟨fun h ↦ ⟨fun X hX ↦ ((isCovariantHomExactAt_biproduct_iff X T₁ T₂).mp (h hX)).1,
      fun X hX ↦ ((isCovariantHomExactAt_biproduct_iff X T₁ T₂).mp (h hX)).2⟩,
   fun ⟨h₁, h₂⟩ X hX ↦ (isCovariantHomExactAt_biproduct_iff X T₁ T₂).mpr ⟨h₁ hX, h₂ hX⟩⟩

end HomExactAPI

namespace ProperClass

section Composition

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]

/-- In an octahedron built from two triangles in a proper class `ξ`, the third-column triangle
`Z₁₂ ⟶ Z₁₃ ⟶ Z₂₃ ⟶ Z₁₂⟦1⟧` also lies in `ξ`. -/
theorem octahedron_triangle_mem (ξ : ProperClass C)
    {X₁ X₂ X₃ Z₁₂ Z₂₃ Z₁₃ : C} {u₁₂ : X₁ ⟶ X₂} {u₂₃ : X₂ ⟶ X₃} {u₁₃ : X₁ ⟶ X₃}
    {comm : u₁₂ ≫ u₂₃ = u₁₃} {v₁₂ : X₂ ⟶ Z₁₂} {w₁₂ : Z₁₂ ⟶ X₁⟦(1 : ℤ)⟧}
    (h₁₂ : Triangle.mk u₁₂ v₁₂ w₁₂ ∈ ξ)
    {v₂₃ : X₃ ⟶ Z₂₃} {w₂₃ : Z₂₃ ⟶ X₂⟦(1 : ℤ)⟧}
    (h₂₃ : Triangle.mk u₂₃ v₂₃ w₂₃ ∈ ξ)
    {v₁₃ : X₃ ⟶ Z₁₃} {w₁₃ : Z₁₃ ⟶ X₁⟦(1 : ℤ)⟧}
    {h₁₃ : Triangle.mk u₁₃ v₁₃ w₁₃ ∈ distTriang C}
    (o : Octahedron comm (ξ.distinguished h₁₂) (ξ.distinguished h₂₃) h₁₃) :
    Triangle.mk o.m₁ o.m₃ (w₂₃ ≫ v₁₂⟦(1 : ℤ)⟧') ∈ ξ := by
  obtain ⟨d⟩ := exists_cobaseChange (ξ.distinguished h₂₃) v₁₂
  exact ξ.mem_of_mor₃_eq (ξ.cobaseChange_mem v₁₂ h₂₃ d) o.mem rfl

/-- Composition of `ξ`-inflations ([Be00, Prop. 2.4]): if `u₁₂` and `u₂₃` are the first morphisms
of triangles in `ξ`, then any distinguished triangle on `u₁₃ = u₁₂ ≫ u₂₃` belongs to `ξ`. -/
theorem comp_inflation_mem (ξ : ProperClass C)
    {X₁ X₂ X₃ Z₁₂ Z₂₃ Z₁₃ : C} {u₁₂ : X₁ ⟶ X₂} {u₂₃ : X₂ ⟶ X₃} {u₁₃ : X₁ ⟶ X₃}
    (comm : u₁₂ ≫ u₂₃ = u₁₃) {v₁₂ : X₂ ⟶ Z₁₂} {w₁₂ : Z₁₂ ⟶ X₁⟦(1 : ℤ)⟧}
    (h₁₂ : Triangle.mk u₁₂ v₁₂ w₁₂ ∈ ξ)
    {v₂₃ : X₃ ⟶ Z₂₃} {w₂₃ : Z₂₃ ⟶ X₂⟦(1 : ℤ)⟧}
    (h₂₃ : Triangle.mk u₂₃ v₂₃ w₂₃ ∈ ξ)
    {v₁₃ : X₃ ⟶ Z₁₃} {w₁₃ : Z₁₃ ⟶ X₁⟦(1 : ℤ)⟧}
    (h₁₃ : Triangle.mk u₁₃ v₁₃ w₁₃ ∈ distTriang C) :
    Triangle.mk u₁₃ v₁₃ w₁₃ ∈ ξ := by
  let o := _root_.CategoryTheory.Triangulated.someOctahedron comm (ξ.distinguished h₁₂)
    (ξ.distinguished h₂₃) h₁₃
  obtain ⟨d_bc⟩ := exists_baseChange (ξ.distinguished h₂₃) o.m₃
  obtain ⟨d_cc⟩ := exists_cobaseChange h₁₃ u₁₂
  have h_left : Triangle.mk u₁₂ d_cc.η d_cc.θ ∈ ξ :=
    ξ.mem_of_mor₁_eq h₁₂ d_cc.vert_left rfl
  have h_bot : Triangle.mk d_cc.f' d_cc.g' (w₁₃ ≫ u₁₂⟦(1 : ℤ)⟧') ∈ ξ :=
    ξ.mem_of_mor₃_eq (ξ.baseChange_mem o.m₃ h₂₃ d_bc) d_cc.horiz_bot o.comm₄.symm
  obtain ⟨d₁⟩ := exists_baseChange h₁₃ d_cc.g'
  obtain ⟨d₂⟩ := exists_baseChange d_cc.vert_left (-d_cc.υ)
  exact ξ.saturated h₁₃ d₁ (ξ.mem_of_mor₂_eq h_bot d₁.vert_right rfl)
    (ξ.mem_of_mor₃_eq (ξ.baseChange_mem (-d_cc.υ) h_left d₂) d₁.horiz_top
      (by rw [d_cc.comm_g', neg_comp]))

/-- In a rotated octahedron built from two triangles in a proper class `ξ`, the third-column
triangle `Z₁₂ ⟶ Z₁₃ ⟶ Z₂₃ ⟶ Z₁₂⟦1⟧` also lies in `ξ`. -/
theorem octahedron'_triangle_mem (ξ : ProperClass C)
    {X₁ X₂ X₃ Z₁₂ Z₂₃ Z₁₃ : C} {u₁₂ : X₁ ⟶ X₂} {u₂₃ : X₂ ⟶ X₃} {u₁₃ : X₁ ⟶ X₃}
    {comm : u₁₂ ≫ u₂₃ = u₁₃} {v₁₂ : Z₁₂ ⟶ X₁} {w₁₂ : X₂ ⟶ Z₁₂⟦(1 : ℤ)⟧}
    (h₁₂ : Triangle.mk v₁₂ u₁₂ w₁₂ ∈ ξ)
    {v₂₃ : Z₂₃ ⟶ X₂} {w₂₃ : X₃ ⟶ Z₂₃⟦(1 : ℤ)⟧}
    (h₂₃ : Triangle.mk v₂₃ u₂₃ w₂₃ ∈ ξ)
    {v₁₃ : Z₁₃ ⟶ X₁} {w₁₃ : X₃ ⟶ Z₁₃⟦(1 : ℤ)⟧}
    {h₁₃ : Triangle.mk v₁₃ u₁₃ w₁₃ ∈ distTriang C}
    (o : Octahedron' comm (ξ.distinguished h₁₂) (ξ.distinguished h₂₃) h₁₃) :
    Triangle.mk o.m₁ o.m₃ (v₂₃ ≫ w₁₂) ∈ ξ := by
  obtain ⟨d⟩ := exists_baseChange (ξ.distinguished h₁₂) v₂₃
  exact ξ.mem_of_mor₃_eq (ξ.baseChange_mem v₂₃ h₁₂ d) o.mem rfl

/-- Composition of `ξ`-deflations (dual to `comp_inflation_mem`): if `u₁₂` and `u₂₃` are the
second morphisms of triangles in `ξ`, then any distinguished triangle with second morphism
`u₁₃ = u₁₂ ≫ u₂₃` belongs to `ξ`. -/
theorem comp_deflation_mem (ξ : ProperClass C)
    {X₁ X₂ X₃ Z₁₂ Z₂₃ Z₁₃ : C} {u₁₂ : X₁ ⟶ X₂} {u₂₃ : X₂ ⟶ X₃} {u₁₃ : X₁ ⟶ X₃}
    (comm : u₁₂ ≫ u₂₃ = u₁₃) {v₁₂ : Z₁₂ ⟶ X₁} {w₁₂ : X₂ ⟶ Z₁₂⟦(1 : ℤ)⟧}
    (h₁₂ : Triangle.mk v₁₂ u₁₂ w₁₂ ∈ ξ)
    {v₂₃ : Z₂₃ ⟶ X₂} {w₂₃ : X₃ ⟶ Z₂₃⟦(1 : ℤ)⟧}
    (h₂₃ : Triangle.mk v₂₃ u₂₃ w₂₃ ∈ ξ)
    {v₁₃ : Z₁₃ ⟶ X₁} {w₁₃ : X₃ ⟶ Z₁₃⟦(1 : ℤ)⟧}
    (h₁₃ : Triangle.mk v₁₃ u₁₃ w₁₃ ∈ distTriang C) :
    Triangle.mk v₁₃ u₁₃ w₁₃ ∈ ξ := by
  let o := _root_.CategoryTheory.Triangulated.someOctahedron' comm (ξ.distinguished h₁₂)
    (ξ.distinguished h₂₃) h₁₃
  obtain ⟨d_cc⟩ := exists_cobaseChange (ξ.distinguished h₁₂) o.m₁
  obtain ⟨d_bc⟩ := exists_baseChange h₁₃ u₂₃
  have h_right : Triangle.mk d_bc.δ u₂₃ d_bc.ζ ∈ ξ :=
    ξ.mem_of_mor₂_eq h₂₃ d_bc.vert_right rfl
  have h_top : Triangle.mk d_bc.f' d_bc.g' (u₂₃ ≫ w₁₃) ∈ ξ :=
    ξ.mem_of_mor₃_eq (ξ.cobaseChange_mem o.m₁ h₁₂ d_cc) d_bc.horiz_top o.comm₂
  exact ξ.saturated h₁₃ d_bc h_right h_top

end Composition

section Sequences

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- A two-sided **`ξ`-exact sequence** in `C` is a `ℤ`-indexed sequence of objects `obj n` and
kernel/image objects `ker n` equipped with triangles
`ker (n + 1) ⟶ obj n ⟶ ker n ⟶ (ker (n + 1))⟦1⟧` in `ξ` for every `n : ℤ`. -/
structure ExactSeq (ξ : ProperClass C) where
  /-- Term at integer degree `n`. -/ obj : ℤ → C
  /-- Kernel/image object at degree `n`. -/ ker : ℤ → C
  /-- Inclusion morphism `ker (n + 1) ⟶ obj n`. -/ mor₁ : ∀ n : ℤ, ker (n + 1) ⟶ obj n
  /-- Projection morphism `obj n ⟶ ker n`. -/ mor₂ : ∀ n : ℤ, obj n ⟶ ker n
  /-- Connecting morphism `ker n ⟶ (ker (n + 1))⟦1⟧`. -/
  mor₃ : ∀ n : ℤ, ker n ⟶ (ker (n + 1))⟦(1 : ℤ)⟧
  /-- Each constituent triangle belongs to `ξ`. -/
  mem : ∀ n : ℤ, Triangle.mk (mor₁ n) (mor₂ n) (mor₃ n) ∈ ξ

namespace ExactSeq

variable {ξ : ProperClass C}

/-- The constituent `ξ`-triangle at degree `n : ℤ` of an `ExactSeq ξ`. -/
@[expose, simps!]
def triangle (S : ExactSeq ξ) (n : ℤ) : Triangle C :=
  Triangle.mk (S.mor₁ n) (S.mor₂ n) (S.mor₃ n)

lemma triangle_mem (S : ExactSeq ξ) (n : ℤ) : S.triangle n ∈ ξ := S.mem n

/-- The differential `d_{n+1} : obj (n + 1) ⟶ obj n` given by `mor₂ (n + 1) ≫ mor₁ n`. -/
@[expose]
def diff (S : ExactSeq ξ) (n : ℤ) : S.obj (n + 1) ⟶ S.obj n :=
  S.mor₂ (n + 1) ≫ S.mor₁ n

lemma diff_def (S : ExactSeq ξ) (n : ℤ) : S.diff n = S.mor₂ (n + 1) ≫ S.mor₁ n := rfl

/-- Consecutive differentials in a `ξ`-exact sequence compose to zero. -/
lemma diff_comp_diff (S : ExactSeq ξ) (n : ℤ) : S.diff (n + 1) ≫ S.diff n = 0 := by
  rw [diff_def, diff_def, Category.assoc, ← Category.assoc (S.mor₁ (n + 1))]
  have hz : S.mor₁ (n + 1) ≫ S.mor₂ (n + 1) = 0 :=
    comp_distTriang_mor_zero₁₂ _ (ξ.distinguished (S.mem (n + 1)))
  rw [hz, zero_comp, comp_zero]

/-- An `ExactSeq ξ` is contravariantly `𝒳`-`Hom`-exact if each constituent triangle is. -/
def IsContravariantHomExact (S : ExactSeq ξ) (𝒳 : ObjectProperty C) : Prop :=
  ∀ n : ℤ, PaperLib.CategoryTheory.Triangulated.IsContravariantHomExact 𝒳 (S.triangle n)

/-- An `ExactSeq ξ` is covariantly `𝒳`-`Hom`-exact if each constituent triangle is. -/
def IsCovariantHomExact (S : ExactSeq ξ) (𝒳 : ObjectProperty C) : Prop :=
  ∀ n : ℤ, PaperLib.CategoryTheory.Triangulated.IsCovariantHomExact 𝒳 (S.triangle n)

lemma isContravariantHomExact_iff (S : ExactSeq ξ) (𝒳 : ObjectProperty C) :
    S.IsContravariantHomExact 𝒳 ↔
      ∀ n : ℤ, PaperLib.CategoryTheory.Triangulated.IsContravariantHomExact 𝒳 (S.triangle n) :=
  Iff.rfl

lemma isCovariantHomExact_iff (S : ExactSeq ξ) (𝒳 : ObjectProperty C) :
    S.IsCovariantHomExact 𝒳 ↔
      ∀ n : ℤ, PaperLib.CategoryTheory.Triangulated.IsCovariantHomExact 𝒳 (S.triangle n) :=
  Iff.rfl

lemma IsContravariantHomExact.mono {S : ExactSeq ξ} {𝒳 𝒴 : ObjectProperty C} (hXY : 𝒳 ≤ 𝒴)
    (h : S.IsContravariantHomExact 𝒴) : S.IsContravariantHomExact 𝒳 := fun n ↦ (h n).mono hXY

lemma IsCovariantHomExact.mono {S : ExactSeq ξ} {𝒳 𝒴 : ObjectProperty C} (hXY : 𝒳 ≤ 𝒴)
    (h : S.IsCovariantHomExact 𝒴) : S.IsCovariantHomExact 𝒳 := fun n ↦ (h n).mono hXY

/-- Object-wise `k`-shift of a two-sided `ξ`-exact sequence. -/
@[expose]
noncomputable def shiftObj (S : ExactSeq ξ) (k : ℤ) : ExactSeq ξ where
  obj n := (S.obj n)⟦k⟧
  ker n := (S.ker n)⟦k⟧
  mor₁ n := ((Triangle.shiftFunctor C k).obj (S.triangle n)).mor₁
  mor₂ n := ((Triangle.shiftFunctor C k).obj (S.triangle n)).mor₂
  mor₃ n := ((Triangle.shiftFunctor C k).obj (S.triangle n)).mor₃
  mem n := ξ.shift_mem k (S.mem n)

@[simp] lemma shiftObj_obj (S : ExactSeq ξ) (k n : ℤ) :
    (S.shiftObj k).obj n = (S.obj n)⟦k⟧ := rfl
@[simp] lemma shiftObj_ker (S : ExactSeq ξ) (k n : ℤ) :
    (S.shiftObj k).ker n = (S.ker n)⟦k⟧ := rfl
@[simp] lemma shiftObj_triangle (S : ExactSeq ξ) (k n : ℤ) :
    (S.shiftObj k).triangle n = (Triangle.shiftFunctor C k).obj (S.triangle n) := rfl

/-- Binary biproduct of two `ξ`-exact sequences. -/
@[expose]
noncomputable def biprod (S₁ S₂ : ExactSeq ξ) : ExactSeq ξ where
  obj n := _root_.CategoryTheory.Limits.biprod (S₁.obj n) (S₂.obj n)
  ker n := _root_.CategoryTheory.Limits.biprod (S₁.ker n) (S₂.ker n)
  mor₁ n := (biproductTriangle (S₁.triangle n) (S₂.triangle n)).mor₁
  mor₂ n := (biproductTriangle (S₁.triangle n) (S₂.triangle n)).mor₂
  mor₃ n := (biproductTriangle (S₁.triangle n) (S₂.triangle n)).mor₃
  mem n := ξ.biproduct_mem (S₁.mem n) (S₂.mem n)

@[simp] lemma biprod_obj (S₁ S₂ : ExactSeq ξ) (n : ℤ) :
    (S₁.biprod S₂).obj n = (S₁.obj n ⊞ S₂.obj n) := rfl
@[simp] lemma biprod_ker (S₁ S₂ : ExactSeq ξ) (n : ℤ) :
    (S₁.biprod S₂).ker n = (S₁.ker n ⊞ S₂.ker n) := rfl
@[simp] lemma biprod_triangle (S₁ S₂ : ExactSeq ξ) (n : ℤ) :
    (S₁.biprod S₂).triangle n = biproductTriangle (S₁.triangle n) (S₂.triangle n) := rfl

/-- Constant periodic `ξ`-exact sequence built from a single triangle `A ⟶ G ⟶ A ⟶ A⟦1⟧`
in `ξ`. -/
@[expose]
def ofPeriodic {A G : C} (f : A ⟶ G) (g : G ⟶ A) (h : A ⟶ A⟦(1 : ℤ)⟧)
    (hT : Triangle.mk f g h ∈ ξ) : ExactSeq ξ where
  obj _ := G
  ker _ := A
  mor₁ _ := f
  mor₂ _ := g
  mor₃ _ := h
  mem _ := hT

@[simp] lemma ofPeriodic_obj {A G : C} (f : A ⟶ G) (g : G ⟶ A) (h : A ⟶ A⟦(1 : ℤ)⟧)
    (hT : Triangle.mk f g h ∈ ξ) (n : ℤ) : (ofPeriodic f g h hT).obj n = G := rfl
@[simp] lemma ofPeriodic_ker {A G : C} (f : A ⟶ G) (g : G ⟶ A) (h : A ⟶ A⟦(1 : ℤ)⟧)
    (hT : Triangle.mk f g h ∈ ξ) (n : ℤ) : (ofPeriodic f g h hT).ker n = A := rfl
@[simp] lemma ofPeriodic_triangle {A G : C} (f : A ⟶ G) (g : G ⟶ A) (h : A ⟶ A⟦(1 : ℤ)⟧)
    (hT : Triangle.mk f g h ∈ ξ) (n : ℤ) :
    (ofPeriodic f g h hT).triangle n = Triangle.mk f g h := rfl

private noncomputable def splitAtZeroObj (A : C) : ℤ → C
  | Int.ofNat 0 => A
  | Int.negSucc 0 => A
  | _ => 0

private noncomputable def splitAtZeroKer (A : C) : ℤ → C
  | Int.ofNat 0 => A
  | _ => 0

private noncomputable def splitAtZeroMor₁ (A : C) :
    ∀ n : ℤ, splitAtZeroKer A (n + 1) ⟶ splitAtZeroObj A n
  | Int.ofNat 0 => (0 : 0 ⟶ A)
  | Int.ofNat (_ + 1) => 0
  | Int.negSucc 0 => 𝟙 A
  | Int.negSucc (_ + 1) => 0

private noncomputable def splitAtZeroMor₂ (A : C) :
    ∀ n : ℤ, splitAtZeroObj A n ⟶ splitAtZeroKer A n
  | Int.ofNat 0 => 𝟙 A
  | Int.ofNat (_ + 1) => 0
  | Int.negSucc 0 => (0 : A ⟶ 0)
  | Int.negSucc (_ + 1) => 0

/-- Canonical split `ξ`-exact sequence centered at `A`: `... ⟶ 0 ⟶ A --1--> A ⟶ 0 ⟶ ...` with
`ker 0 = A`, `obj 0 = A`, `obj (-1) = A`, and `0` in all other terms and kernels. -/
noncomputable def splitAtZero (ξ : ProperClass C) (A : C) : ExactSeq ξ where
  obj := splitAtZeroObj A
  ker := splitAtZeroKer A
  mor₁ := splitAtZeroMor₁ A
  mor₂ := splitAtZeroMor₂ A
  mor₃ _ := 0
  mem n := by
    cases n with
    | ofNat m =>
      cases m with
      | zero => exact ξ.contractible₁_mem A
      | succ k =>
        refine ξ.mem_of_iso (ξ.contractible_mem (0 : C)) ?_
        exact Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _)
          ((isZero_zero C).eq_of_src _ _) ((isZero_zero C).eq_of_src _ _)
          ((isZero_zero C).eq_of_src _ _)
    | negSucc m =>
      cases m with
      | zero => exact ξ.contractible_mem A
      | succ k =>
        change Triangle.mk (0 : splitAtZeroKer A (Int.negSucc (k + 1) + 1) ⟶ 0) 0 0 ∈ ξ
        have hk : Int.negSucc (k + 1) + 1 = Int.negSucc k := by lia
        refine ξ.mem_of_iso (ξ.contractible_mem (0 : C)) ?_
        exact Triangle.isoMk _ _ (eqToIso (by rw [hk]; rfl)) (Iso.refl _) (Iso.refl _)
          ((isZero_zero C).eq_of_src _ _) ((isZero_zero C).eq_of_src _ _)
          ((isZero_zero C).eq_of_src _ _)

@[simp] lemma splitAtZero_ker_zero (ξ : ProperClass C) (A : C) :
    (splitAtZero ξ A).ker 0 = A := by dsimp [splitAtZero, splitAtZeroKer]; rfl
@[simp] lemma splitAtZero_obj_zero (ξ : ProperClass C) (A : C) :
    (splitAtZero ξ A).obj 0 = A := by dsimp [splitAtZero, splitAtZeroObj]; rfl
@[simp] lemma splitAtZero_obj_negOne (ξ : ProperClass C) (A : C) :
    (splitAtZero ξ A).obj (-1) = A := by dsimp [splitAtZero, splitAtZeroObj]; rfl
@[simp] lemma splitAtZero_mor₃ (ξ : ProperClass C) (A : C) (n : ℤ) :
    (splitAtZero ξ A).mor₃ n = 0 := by dsimp [splitAtZero]; rfl

lemma splitAtZero_obj_of_ne (ξ : ProperClass C) (A : C) {n : ℤ} (h0 : n ≠ 0) (h1 : n ≠ -1) :
    (splitAtZero ξ A).obj n = 0 := by
  dsimp [splitAtZero, splitAtZeroObj]
  cases n with
  | ofNat m => cases m with | zero => exact absurd rfl h0 | succ _ => rfl
  | negSucc m => cases m with | zero => exact absurd rfl h1 | succ _ => rfl

lemma splitAtZero_ker_of_ne_zero (ξ : ProperClass C) (A : C) {n : ℤ} (hn : n ≠ 0) :
    (splitAtZero ξ A).ker n = 0 := by
  dsimp [splitAtZero, splitAtZeroKer]
  cases n with
  | ofNat m => cases m with | zero => exact absurd rfl hn | succ _ => rfl
  | negSucc _ => rfl

lemma splitAtZero_obj_mem (ξ : ProperClass C) {𝒳 : ObjectProperty C} (h0 : 𝒳 (0 : C))
    {A : C} (hA : 𝒳 A) (n : ℤ) : 𝒳 ((splitAtZero ξ A).obj n) := by
  cases n with
  | ofNat m => cases m with | zero => exact hA | succ _ => exact h0
  | negSucc m => cases m with | zero => exact hA | succ _ => exact h0

lemma splitAtZero_isSplitTriangle (ξ : ProperClass C) (A : C) (n : ℤ) :
    IsSplitTriangle ((splitAtZero ξ A).triangle n) :=
  ⟨ξ.distinguished ((splitAtZero ξ A).mem n), rfl⟩

lemma splitAtZero_isContravariantHomExact (ξ : ProperClass C) (𝒳 : ObjectProperty C) (A : C) :
    (splitAtZero ξ A).IsContravariantHomExact 𝒳 := fun n ↦
  (splitAtZero_isSplitTriangle ξ A n).isContravariantHomExact 𝒳

lemma splitAtZero_isCovariantHomExact (ξ : ProperClass C) (𝒳 : ObjectProperty C) (A : C) :
    (splitAtZero ξ A).IsCovariantHomExact 𝒳 := fun n ↦
  (splitAtZero_isSplitTriangle ξ A n).isCovariantHomExact 𝒳

end ExactSeq

/-- A **`ξ`-resolution** of `A` is an `ℕ`-indexed `ξ`-exact sequence `... ⟶ X₁ ⟶ X₀ ⟶ A ⟶ 0`
realized by triangles `ker (n + 1) ⟶ obj n ⟶ ker n ⟶ (ker (n + 1))⟦1⟧` in `ξ` with
`ker 0 = A`. -/
structure Resolution (ξ : ProperClass C) (A : C) where
  /-- Term `X_n` at degree `n : ℕ`. -/ obj : ℕ → C
  /-- Kernel object `K_n` at degree `n : ℕ`. -/ ker : ℕ → C
  /-- Identification `K_0 = A`. -/ ker_zero : ker 0 = A
  /-- Inclusion morphism `K_{n+1} ⟶ X_n`. -/ mor₁ : ∀ n : ℕ, ker (n + 1) ⟶ obj n
  /-- Projection morphism `X_n ⟶ K_n`. -/ mor₂ : ∀ n : ℕ, obj n ⟶ ker n
  /-- Connecting morphism `K_n ⟶ K_{n+1}⟦1⟧`. -/
  mor₃ : ∀ n : ℕ, ker n ⟶ (ker (n + 1))⟦(1 : ℤ)⟧
  /-- Each constituent triangle belongs to `ξ`. -/
  mem : ∀ n : ℕ, Triangle.mk (mor₁ n) (mor₂ n) (mor₃ n) ∈ ξ

namespace Resolution

variable {ξ : ProperClass C} {A : C}

/-- The `n`-th constituent triangle of a `ξ`-resolution. -/
@[expose, simps!]
def triangle (R : Resolution ξ A) (n : ℕ) : Triangle C :=
  Triangle.mk (R.mor₁ n) (R.mor₂ n) (R.mor₃ n)

/-- A `ξ`-resolution is contravariantly `𝒳`-`Hom`-exact if each constituent triangle is. -/
def IsContravariantHomExact (R : Resolution ξ A) (𝒳 : ObjectProperty C) : Prop :=
  ∀ n : ℕ, PaperLib.CategoryTheory.Triangulated.IsContravariantHomExact 𝒳 (R.triangle n)

lemma isContravariantHomExact_iff (R : Resolution ξ A) (𝒳 : ObjectProperty C) :
    R.IsContravariantHomExact 𝒳 ↔
      ∀ n : ℕ, PaperLib.CategoryTheory.Triangulated.IsContravariantHomExact 𝒳 (R.triangle n) :=
  Iff.rfl

/-- Shifting a `ξ`-resolution forward by one step yields a `ξ`-resolution of `R.ker 1`. -/
@[expose]
def tail (R : Resolution ξ A) : Resolution ξ (R.ker 1) where
  obj n := R.obj (n + 1)
  ker n := R.ker (n + 1)
  ker_zero := rfl
  mor₁ n := R.mor₁ (n + 1)
  mor₂ n := R.mor₂ (n + 1)
  mor₃ n := R.mor₃ (n + 1)
  mem n := R.mem (n + 1)

@[simp] lemma tail_obj (R : Resolution ξ A) (n : ℕ) : R.tail.obj n = R.obj (n + 1) := rfl
@[simp] lemma tail_ker (R : Resolution ξ A) (n : ℕ) : R.tail.ker n = R.ker (n + 1) := rfl
@[simp] lemma tail_triangle (R : Resolution ξ A) (n : ℕ) :
    R.tail.triangle n = R.triangle (n + 1) := rfl

lemma tail_isContravariantHomExact {R : Resolution ξ A} {𝒳 : ObjectProperty C}
    (h : R.IsContravariantHomExact 𝒳) : R.tail.IsContravariantHomExact 𝒳 :=
  fun n ↦ h (n + 1)

/-- Prepending a triangle `B ⟶ X₀ ⟶ A ⟶ B⟦1⟧ ∈ ξ` to a `ξ`-resolution of `B` yields a
`ξ`-resolution of `A`. -/
@[expose]
def cons {B X₀ : C} (f : B ⟶ X₀) (g : X₀ ⟶ A) (h : A ⟶ B⟦(1 : ℤ)⟧)
    (hT : Triangle.mk f g h ∈ ξ) (R : Resolution ξ B) : Resolution ξ A where
  obj n := match n with | 0 => X₀ | k + 1 => R.obj k
  ker n := match n with | 0 => A | k + 1 => R.ker k
  ker_zero := rfl
  mor₁ n := match n with | 0 => (eqToHom R.ker_zero) ≫ f | k + 1 => R.mor₁ k
  mor₂ n := match n with | 0 => g | k + 1 => R.mor₂ k
  mor₃ n := match n with | 0 => h ≫ (eqToHom R.ker_zero.symm)⟦(1 : ℤ)⟧' | k + 1 => R.mor₃ k
  mem n := by
    cases n with
    | zero =>
      refine ξ.mem_of_iso hT ?_
      exact Triangle.isoMk _ _ (eqToIso R.ker_zero.symm) (Iso.refl _) (Iso.refl _)
        (by simp) (by simp) (by simp)
    | succ k => exact R.mem k

lemma cons_isContravariantHomExact {B X₀ : C} {f : B ⟶ X₀} {g : X₀ ⟶ A} {h : A ⟶ B⟦(1 : ℤ)⟧}
    {hT : Triangle.mk f g h ∈ ξ} {R : Resolution ξ B} {𝒳 : ObjectProperty C}
    (h0 : PaperLib.CategoryTheory.Triangulated.IsContravariantHomExact 𝒳 (Triangle.mk f g h))
    (hR : R.IsContravariantHomExact 𝒳) :
    (cons f g h hT R).IsContravariantHomExact 𝒳 := by
  intro n; cases n with
  | zero =>
    refine h0.of_iso ?_
    dsimp only [cons, triangle]
    exact Triangle.isoMk _ _ (eqToIso R.ker_zero.symm) (Iso.refl _) (Iso.refl _)
      (by simp) (by simp) (by simp)
  | succ k => exact hR k

end Resolution

/-- `HasResolution ξ 𝒳 𝒴 A` asserts that `A` admits a contravariantly `𝒴`-`Hom`-exact
`ξ`-resolution with terms in `𝒳`. -/
def HasResolution (ξ : ProperClass C) (𝒳 𝒴 : ObjectProperty C) (A : C) : Prop :=
  ∃ R : Resolution ξ A, (∀ n : ℕ, 𝒳 (R.obj n)) ∧ R.IsContravariantHomExact 𝒴

lemma hasResolution_def (ξ : ProperClass C) (𝒳 𝒴 : ObjectProperty C) (A : C) :
    HasResolution ξ 𝒳 𝒴 A ↔
      ∃ R : Resolution ξ A, (∀ n : ℕ, 𝒳 (R.obj n)) ∧ R.IsContravariantHomExact 𝒴 := Iff.rfl

lemma HasResolution.mono_terms {ξ : ProperClass C} {𝒳₁ 𝒳₂ 𝒴 : ObjectProperty C}
    (h : 𝒳₁ ≤ 𝒳₂) {A : C} (hR : HasResolution ξ 𝒳₁ 𝒴 A) : HasResolution ξ 𝒳₂ 𝒴 A :=
  let ⟨R, hobj, hex⟩ := hR; ⟨R, fun n ↦ h _ (hobj n), hex⟩

lemma HasResolution.mono_hom {ξ : ProperClass C} {𝒳 𝒴₁ 𝒴₂ : ObjectProperty C}
    (h : 𝒴₁ ≤ 𝒴₂) {A : C} (hR : HasResolution ξ 𝒳 𝒴₂ A) : HasResolution ξ 𝒳 𝒴₁ A :=
  let ⟨R, hobj, hex⟩ := hR; ⟨R, hobj, fun n ↦ (hex n).mono h⟩

/-- A **`ξ`-coresolution** of `A` is an `ℕ`-indexed `ξ`-exact sequence `0 ⟶ A ⟶ X⁰ ⟶ X¹ ⟶ ...`
realized by triangles `coker n ⟶ obj n ⟶ coker (n + 1) ⟶ (coker n)⟦1⟧` in `ξ` with
`coker 0 = A`. -/
structure Coresolution (ξ : ProperClass C) (A : C) where
  /-- Term `X^n` at degree `n : ℕ`. -/ obj : ℕ → C
  /-- Cokernel object `K^n` at degree `n : ℕ`. -/ coker : ℕ → C
  /-- Identification `K^0 = A`. -/ coker_zero : coker 0 = A
  /-- Inclusion morphism `K^n ⟶ X^n`. -/ mor₁ : ∀ n : ℕ, coker n ⟶ obj n
  /-- Projection morphism `X^n ⟶ K^{n+1}`. -/ mor₂ : ∀ n : ℕ, obj n ⟶ coker (n + 1)
  /-- Connecting morphism `K^{n+1} ⟶ K^n⟦1⟧`. -/
  mor₃ : ∀ n : ℕ, coker (n + 1) ⟶ (coker n)⟦(1 : ℤ)⟧
  /-- Each constituent triangle belongs to `ξ`. -/
  mem : ∀ n : ℕ, Triangle.mk (mor₁ n) (mor₂ n) (mor₃ n) ∈ ξ

namespace Coresolution

variable {ξ : ProperClass C} {A : C}

/-- The `n`-th constituent triangle of a `ξ`-coresolution. -/
@[expose, simps!]
def triangle (R : Coresolution ξ A) (n : ℕ) : Triangle C :=
  Triangle.mk (R.mor₁ n) (R.mor₂ n) (R.mor₃ n)

/-- A `ξ`-coresolution is contravariantly `𝒳`-`Hom`-exact if each constituent triangle is. -/
def IsContravariantHomExact (R : Coresolution ξ A) (𝒳 : ObjectProperty C) : Prop :=
  ∀ n : ℕ, PaperLib.CategoryTheory.Triangulated.IsContravariantHomExact 𝒳 (R.triangle n)

lemma isContravariantHomExact_iff (R : Coresolution ξ A) (𝒳 : ObjectProperty C) :
    R.IsContravariantHomExact 𝒳 ↔
      ∀ n : ℕ, PaperLib.CategoryTheory.Triangulated.IsContravariantHomExact 𝒳 (R.triangle n) :=
  Iff.rfl

/-- Shifting a `ξ`-coresolution forward by one step yields a `ξ`-coresolution of `R.coker 1`. -/
@[expose]
def tail (R : Coresolution ξ A) : Coresolution ξ (R.coker 1) where
  obj n := R.obj (n + 1)
  coker n := R.coker (n + 1)
  coker_zero := rfl
  mor₁ n := R.mor₁ (n + 1)
  mor₂ n := R.mor₂ (n + 1)
  mor₃ n := R.mor₃ (n + 1)
  mem n := R.mem (n + 1)

@[simp] lemma tail_obj (R : Coresolution ξ A) (n : ℕ) : R.tail.obj n = R.obj (n + 1) := rfl
@[simp] lemma tail_coker (R : Coresolution ξ A) (n : ℕ) :
    R.tail.coker n = R.coker (n + 1) := rfl
@[simp] lemma tail_triangle (R : Coresolution ξ A) (n : ℕ) :
    R.tail.triangle n = R.triangle (n + 1) := rfl

lemma tail_isContravariantHomExact {R : Coresolution ξ A} {𝒳 : ObjectProperty C}
    (h : R.IsContravariantHomExact 𝒳) : R.tail.IsContravariantHomExact 𝒳 :=
  fun n ↦ h (n + 1)

/-- Prepending a triangle `A ⟶ X⁰ ⟶ B ⟶ A⟦1⟧ ∈ ξ` to a `ξ`-coresolution of `B` yields a
`ξ`-coresolution of `A`. -/
@[expose]
def cons {X₀ B : C} (f : A ⟶ X₀) (g : X₀ ⟶ B) (h : B ⟶ A⟦(1 : ℤ)⟧)
    (hT : Triangle.mk f g h ∈ ξ) (R : Coresolution ξ B) : Coresolution ξ A where
  obj n := match n with | 0 => X₀ | k + 1 => R.obj k
  coker n := match n with | 0 => A | k + 1 => R.coker k
  coker_zero := rfl
  mor₁ n := match n with | 0 => f | k + 1 => R.mor₁ k
  mor₂ n := match n with | 0 => g ≫ eqToHom R.coker_zero.symm | k + 1 => R.mor₂ k
  mor₃ n := match n with | 0 => eqToHom R.coker_zero ≫ h | k + 1 => R.mor₃ k
  mem n := by
    cases n with
    | zero =>
      refine ξ.mem_of_iso hT ?_
      exact Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (eqToIso R.coker_zero.symm)
        (by simp) (by simp) (by simp)
    | succ k => exact R.mem k

lemma cons_isContravariantHomExact {X₀ B : C} {f : A ⟶ X₀} {g : X₀ ⟶ B} {h : B ⟶ A⟦(1 : ℤ)⟧}
    {hT : Triangle.mk f g h ∈ ξ} {R : Coresolution ξ B} {𝒳 : ObjectProperty C}
    (h0 : PaperLib.CategoryTheory.Triangulated.IsContravariantHomExact 𝒳 (Triangle.mk f g h))
    (hR : R.IsContravariantHomExact 𝒳) :
    (cons f g h hT R).IsContravariantHomExact 𝒳 := by
  intro n; cases n with
  | zero =>
    refine h0.of_iso ?_
    dsimp only [cons, triangle]
    exact Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (eqToIso R.coker_zero.symm)
      (by simp) (by simp) (by simp)
  | succ k => exact hR k

end Coresolution

/-- `HasCoresolution ξ 𝒳 𝒴 A` asserts that `A` admits a contravariantly `𝒴`-`Hom`-exact
`ξ`-coresolution with terms in `𝒳`. -/
def HasCoresolution (ξ : ProperClass C) (𝒳 𝒴 : ObjectProperty C) (A : C) : Prop :=
  ∃ R : Coresolution ξ A, (∀ n : ℕ, 𝒳 (R.obj n)) ∧ R.IsContravariantHomExact 𝒴

lemma hasCoresolution_def (ξ : ProperClass C) (𝒳 𝒴 : ObjectProperty C) (A : C) :
    HasCoresolution ξ 𝒳 𝒴 A ↔
      ∃ R : Coresolution ξ A, (∀ n : ℕ, 𝒳 (R.obj n)) ∧ R.IsContravariantHomExact 𝒴 := Iff.rfl

lemma HasCoresolution.mono_terms {ξ : ProperClass C} {𝒳₁ 𝒳₂ 𝒴 : ObjectProperty C}
    (h : 𝒳₁ ≤ 𝒳₂) {A : C} (hR : HasCoresolution ξ 𝒳₁ 𝒴 A) : HasCoresolution ξ 𝒳₂ 𝒴 A :=
  let ⟨R, hobj, hex⟩ := hR; ⟨R, fun n ↦ h _ (hobj n), hex⟩

lemma HasCoresolution.mono_hom {ξ : ProperClass C} {𝒳 𝒴₁ 𝒴₂ : ObjectProperty C}
    (h : 𝒴₁ ≤ 𝒴₂) {A : C} (hR : HasCoresolution ξ 𝒳 𝒴₂ A) : HasCoresolution ξ 𝒳 𝒴₁ A :=
  let ⟨R, hobj, hex⟩ := hR; ⟨R, hobj, fun n ↦ (hex n).mono h⟩

namespace ExactSeq

variable {ξ : ProperClass C}

/-- Extract the nonnegative-degree `ξ`-resolution of `S.ker 0` from a two-sided `ExactSeq ξ`. -/
@[expose]
def toResolution (S : ExactSeq ξ) : Resolution ξ (S.ker 0) where
  obj n := S.obj n
  ker n := S.ker n
  ker_zero := rfl
  mor₁ n := S.mor₁ n
  mor₂ n := S.mor₂ n
  mor₃ n := S.mor₃ n
  mem n := S.mem n

@[simp] lemma toResolution_obj (S : ExactSeq ξ) (n : ℕ) : S.toResolution.obj n = S.obj n := rfl
@[simp] lemma toResolution_ker (S : ExactSeq ξ) (n : ℕ) : S.toResolution.ker n = S.ker n := rfl
@[simp] lemma toResolution_triangle (S : ExactSeq ξ) (n : ℕ) :
    S.toResolution.triangle n = S.triangle n := rfl

lemma toResolution_isContravariantHomExact (S : ExactSeq ξ) {𝒳 : ObjectProperty C}
    (h : S.IsContravariantHomExact 𝒳) : S.toResolution.IsContravariantHomExact 𝒳 :=
  fun n ↦ h n

private abbrev negKer {A : C} (R : Resolution ξ A) (L : Coresolution ξ A) : ℤ → C
  | Int.ofNat n => R.ker n
  | Int.negSucc m => L.coker (m + 1)

private lemma negKer_zero_eq {A : C} (R : Resolution ξ A) (L : Coresolution ξ A) :
    negKer R L (Int.negSucc 0 + 1) = L.coker 0 := by
  change negKer R L 0 = L.coker 0
  exact R.ker_zero.trans L.coker_zero.symm

private lemma negKer_succ_eq {A : C} (R : Resolution ξ A) (L : Coresolution ξ A) (m : ℕ) :
    negKer R L (Int.negSucc (m + 1) + 1) = L.coker (m + 1) := by
  have h : Int.negSucc (m + 1) + 1 = Int.negSucc m := by lia
  rw [h]

private abbrev spliceObj {A : C} (R : Resolution ξ A) (L : Coresolution ξ A) : ℤ → C
  | Int.ofNat k => R.obj k
  | Int.negSucc m => L.obj m

private def spliceMor₁ {A : C} (R : Resolution ξ A) (L : Coresolution ξ A) :
    ∀ n : ℤ, negKer R L (n + 1) ⟶ spliceObj R L n
  | Int.ofNat k => R.mor₁ k
  | Int.negSucc 0 => eqToHom (negKer_zero_eq R L) ≫ L.mor₁ 0
  | Int.negSucc (k + 1) => eqToHom (negKer_succ_eq R L k) ≫ L.mor₁ (k + 1)

private def spliceMor₂ {A : C} (R : Resolution ξ A) (L : Coresolution ξ A) :
    ∀ n : ℤ, spliceObj R L n ⟶ negKer R L n
  | Int.ofNat k => R.mor₂ k
  | Int.negSucc m => L.mor₂ m

private def spliceMor₃ {A : C} (R : Resolution ξ A) (L : Coresolution ξ A) :
    ∀ n : ℤ, negKer R L n ⟶ (negKer R L (n + 1))⟦(1 : ℤ)⟧
  | Int.ofNat k => R.mor₃ k
  | Int.negSucc 0 => L.mor₃ 0 ≫ (eqToHom (negKer_zero_eq R L).symm)⟦(1 : ℤ)⟧'
  | Int.negSucc (k + 1) => L.mor₃ (k + 1) ≫ (eqToHom (negKer_succ_eq R L k).symm)⟦(1 : ℤ)⟧'

private lemma spliceMor₁_negZero {A : C} (R : Resolution ξ A) (L : Coresolution ξ A) :
    spliceMor₁ R L (Int.negSucc 0) = eqToHom (negKer_zero_eq R L) ≫ L.mor₁ 0 := rfl

private lemma spliceMor₁_negSucc_succ {A : C} (R : Resolution ξ A) (L : Coresolution ξ A)
    (k : ℕ) :
    spliceMor₁ R L (Int.negSucc (k + 1)) = eqToHom (negKer_succ_eq R L k) ≫ L.mor₁ (k + 1) := by
  dsimp [spliceMor₁]

private lemma spliceMor₂_neg {A : C} (R : Resolution ξ A) (L : Coresolution ξ A) (m : ℕ) :
    spliceMor₂ R L (Int.negSucc m) = L.mor₂ m := by
  dsimp [spliceMor₂]

private lemma spliceMor₃_negZero {A : C} (R : Resolution ξ A) (L : Coresolution ξ A) :
    spliceMor₃ R L (Int.negSucc 0) = L.mor₃ 0 ≫ (eqToHom (negKer_zero_eq R L).symm)⟦(1 : ℤ)⟧' :=
  rfl

private lemma spliceMor₃_negSucc_succ {A : C} (R : Resolution ξ A) (L : Coresolution ξ A)
    (k : ℕ) :
    spliceMor₃ R L (Int.negSucc (k + 1)) =
      L.mor₃ (k + 1) ≫ (eqToHom (negKer_succ_eq R L k).symm)⟦(1 : ℤ)⟧' := by
  dsimp [spliceMor₃]

private noncomputable def spliceNegZeroIso {A : C} (R : Resolution ξ A) (L : Coresolution ξ A) :
    L.triangle 0 ≅
      Triangle.mk (spliceMor₁ R L (Int.negSucc 0)) (spliceMor₂ R L (Int.negSucc 0))
        (spliceMor₃ R L (Int.negSucc 0)) := by
  refine Triangle.isoMk _ _ (eqToIso (negKer_zero_eq R L).symm) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_
  · dsimp only [Coresolution.triangle, Triangle.mk]
    rw [Iso.refl_hom, Category.comp_id, spliceMor₁_negZero, eqToIso.hom, ← Category.assoc,
      eqToHom_trans, eqToHom_refl, Category.id_comp]
  · dsimp only [Coresolution.triangle, Triangle.mk]
    rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp, spliceMor₂_neg]
  · dsimp only [Coresolution.triangle, Triangle.mk]
    rw [Iso.refl_hom, Category.id_comp, spliceMor₃_negZero, eqToIso.hom]

private noncomputable def spliceNegSuccIso {A : C} (R : Resolution ξ A) (L : Coresolution ξ A)
    (k : ℕ) :
    L.triangle (k + 1) ≅
      Triangle.mk (spliceMor₁ R L (Int.negSucc (k + 1))) (spliceMor₂ R L (Int.negSucc (k + 1)))
        (spliceMor₃ R L (Int.negSucc (k + 1))) := by
  refine Triangle.isoMk _ _ (eqToIso (negKer_succ_eq R L k).symm) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_
  · dsimp only [Coresolution.triangle, Triangle.mk]
    rw [Iso.refl_hom, Category.comp_id, spliceMor₁_negSucc_succ, eqToIso.hom, ← Category.assoc,
      eqToHom_trans, eqToHom_refl, Category.id_comp]
  · dsimp only [Coresolution.triangle, Triangle.mk]
    rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp, spliceMor₂_neg]
  · dsimp only [Coresolution.triangle, Triangle.mk]
    rw [Iso.refl_hom, Category.id_comp, spliceMor₃_negSucc_succ, eqToIso.hom]

/-- Splice a `ξ`-resolution and a `ξ`-coresolution of `A` into a two-sided `ExactSeq ξ` with
kernel `A` at degree `0`. -/
def splice {A : C} (R : Resolution ξ A) (L : Coresolution ξ A) : ExactSeq ξ where
  obj := spliceObj R L
  ker := negKer R L
  mor₁ := spliceMor₁ R L
  mor₂ := spliceMor₂ R L
  mor₃ := spliceMor₃ R L
  mem n := by
    cases n with
    | ofNat k => exact R.mem k
    | negSucc m =>
      cases m with
      | zero => exact ξ.mem_of_iso (L.mem 0) (spliceNegZeroIso R L)
      | succ k => exact ξ.mem_of_iso (L.mem (k + 1)) (spliceNegSuccIso R L k)

@[simp] lemma splice_ker_zero {A : C} (R : Resolution ξ A) (L : Coresolution ξ A) :
    (splice R L).ker 0 = A := by dsimp [splice, negKer]; exact R.ker_zero
@[simp] lemma splice_obj_natCast {A : C} (R : Resolution ξ A) (L : Coresolution ξ A) (k : ℕ) :
    (splice R L).obj (k : ℤ) = R.obj k := by dsimp [splice, spliceObj]
@[simp] lemma splice_obj_negSucc {A : C} (R : Resolution ξ A) (L : Coresolution ξ A) (m : ℕ) :
    (splice R L).obj (Int.negSucc m) = L.obj m := by dsimp [splice, spliceObj]
@[simp] lemma splice_ker_natCast {A : C} (R : Resolution ξ A) (L : Coresolution ξ A) (k : ℕ) :
    (splice R L).ker (k : ℤ) = R.ker k := by dsimp [splice, negKer]
@[simp] lemma splice_ker_negSucc {A : C} (R : Resolution ξ A) (L : Coresolution ξ A) (m : ℕ) :
    (splice R L).ker (Int.negSucc m) = L.coker (m + 1) := by dsimp [splice, negKer]
@[simp] lemma splice_triangle_natCast {A : C} (R : Resolution ξ A) (L : Coresolution ξ A) (k : ℕ) :
    (splice R L).triangle (k : ℤ) = R.triangle k := by
  dsimp [splice, triangle, Resolution.triangle, spliceMor₁, spliceMor₂, spliceMor₃]

lemma splice_obj_mem {A : C} (R : Resolution ξ A) (L : Coresolution ξ A)
    {𝒳 : ObjectProperty C} (hR : ∀ n, 𝒳 (R.obj n)) (hL : ∀ n, 𝒳 (L.obj n)) (n : ℤ) :
    𝒳 ((splice R L).obj n) := by
  cases n with | ofNat k => exact hR k | negSucc m => exact hL m

lemma splice_isContravariantHomExact {A : C} (R : Resolution ξ A) (L : Coresolution ξ A)
    {𝒳 : ObjectProperty C} (hR : R.IsContravariantHomExact 𝒳)
    (hL : L.IsContravariantHomExact 𝒳) :
    (splice R L).IsContravariantHomExact 𝒳 := by
  intro n; cases n with
  | ofNat k => exact hR k
  | negSucc m =>
    cases m with
    | zero => exact (hL 0).of_iso (spliceNegZeroIso R L)
    | succ k => exact (hL (k + 1)).of_iso (spliceNegSuccIso R L k)

/-- Extract the negative-degree `ξ`-coresolution of `S.ker 0` from a two-sided `ExactSeq ξ`. -/
@[expose]
def toCoresolution (S : ExactSeq ξ) : Coresolution ξ (S.ker 0) where
  obj n := S.obj (Int.negSucc n)
  coker n := match n with | 0 => S.ker 0 | m + 1 => S.ker (Int.negSucc m)
  coker_zero := rfl
  mor₁ n := match n with
    | 0 => eqToHom (by change S.ker 0 = S.ker (Int.negSucc 0 + 1); rfl) ≫ S.mor₁ (Int.negSucc 0)
    | m + 1 => eqToHom (by
        have h : Int.negSucc (m + 1) + 1 = Int.negSucc m := by lia
        change S.ker (Int.negSucc m) = S.ker (Int.negSucc (m + 1) + 1); rw [h]) ≫
      S.mor₁ (Int.negSucc (m + 1))
  mor₂ n := S.mor₂ (Int.negSucc n)
  mor₃ n := match n with
    | 0 => S.mor₃ (Int.negSucc 0) ≫
      (eqToHom (by change S.ker (Int.negSucc 0 + 1) = S.ker 0; rfl))⟦(1 : ℤ)⟧'
    | m + 1 => S.mor₃ (Int.negSucc (m + 1)) ≫ (eqToHom (by
        have h : Int.negSucc (m + 1) + 1 = Int.negSucc m := by lia
        change S.ker (Int.negSucc (m + 1) + 1) = S.ker (Int.negSucc m); rw [h]))⟦(1 : ℤ)⟧'
  mem n := by
    cases n with
    | zero =>
      refine ξ.mem_of_iso (S.mem (Int.negSucc 0)) ?_
      exact Triangle.isoMk _ _
        (eqToIso (by change S.ker (Int.negSucc 0 + 1) = S.ker 0; rfl))
        (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by simp)
    | succ m =>
      have h : Int.negSucc (m + 1) + 1 = Int.negSucc m := by lia
      refine ξ.mem_of_iso (S.mem (Int.negSucc (m + 1))) ?_
      exact Triangle.isoMk _ _
        (eqToIso (by change S.ker (Int.negSucc (m + 1) + 1) = S.ker (Int.negSucc m); rw [h]))
        (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by simp)

@[simp] lemma toCoresolution_obj (S : ExactSeq ξ) (n : ℕ) :
    S.toCoresolution.obj n = S.obj (Int.negSucc n) := rfl

@[simp] lemma toCoresolution_coker_zero (S : ExactSeq ξ) :
    S.toCoresolution.coker 0 = S.ker 0 := rfl

@[simp] lemma toCoresolution_coker_succ (S : ExactSeq ξ) (m : ℕ) :
    S.toCoresolution.coker (m + 1) = S.ker (Int.negSucc m) := rfl

@[simp] lemma toCoresolution_mor₂ (S : ExactSeq ξ) (n : ℕ) :
    S.toCoresolution.mor₂ n = S.mor₂ (Int.negSucc n) := rfl

lemma toCoresolution_isContravariantHomExact (S : ExactSeq ξ) {𝒳 : ObjectProperty C}
    (h : S.IsContravariantHomExact 𝒳) : S.toCoresolution.IsContravariantHomExact 𝒳 := by
  intro n; cases n with
  | zero =>
    refine (h (Int.negSucc 0)).of_iso ?_
    dsimp only [toCoresolution, Coresolution.triangle, triangle]
    exact Triangle.isoMk _ _
      (eqToIso (by change S.ker (Int.negSucc 0 + 1) = S.ker 0; rfl))
      (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by simp)
  | succ m =>
    have hidx : Int.negSucc (m + 1) + 1 = Int.negSucc m := by lia
    refine (h (Int.negSucc (m + 1))).of_iso ?_
    dsimp only [toCoresolution, Coresolution.triangle, triangle]
    exact Triangle.isoMk _ _
      (eqToIso (by change S.ker (Int.negSucc (m + 1) + 1) = S.ker (Int.negSucc m); rw [hidx]))
      (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by simp)

end ExactSeq

/-- A finite **`ξ`-exact sequence** `0 ⟶ B ⟶ X_{n-1} ⟶ ... ⟶ X_0 ⟶ A ⟶ 0` of length `n` in `C`,
realized by `n` triangles `ker (k + 1) ⟶ obj k ⟶ ker k ⟶ (ker (k + 1))⟦1⟧` in `ξ` with
`ker 0 = A` and `ker n = B`. -/
structure FiniteExactSeq (ξ : ProperClass C) (B A : C) (n : ℕ) where
  /-- Term `X_k` at index `k : Fin n`. -/ obj : Fin n → C
  /-- Kernel object `K_k` at index `k : Fin (n + 1)`. -/ ker : Fin (n + 1) → C
  /-- Right boundary identification `K_0 = A`. -/ ker_zero : ker 0 = A
  /-- Left boundary identification `K_n = B`. -/ ker_last : ker (Fin.last n) = B
  /-- Inclusion morphism `K_{k+1} ⟶ X_k`. -/ mor₁ : ∀ k : Fin n, ker k.succ ⟶ obj k
  /-- Projection morphism `X_k ⟶ K_k`. -/ mor₂ : ∀ k : Fin n, obj k ⟶ ker k.castSucc
  /-- Connecting morphism `K_k ⟶ K_{k+1}⟦1⟧`. -/
  mor₃ : ∀ k : Fin n, ker k.castSucc ⟶ (ker k.succ)⟦(1 : ℤ)⟧
  /-- Each constituent triangle belongs to `ξ`. -/
  mem : ∀ k : Fin n, Triangle.mk (mor₁ k) (mor₂ k) (mor₃ k) ∈ ξ

namespace FiniteExactSeq

variable {ξ : ProperClass C}

/-- The `k`-th constituent triangle of a finite `ξ`-exact sequence. -/
@[expose, simps!]
def triangle {B A : C} {n : ℕ} (S : FiniteExactSeq ξ B A n) (k : Fin n) : Triangle C :=
  Triangle.mk (S.mor₁ k) (S.mor₂ k) (S.mor₃ k)

/-- Build a length-`1` finite `ξ`-exact sequence `0 ⟶ B ⟶ X ⟶ A ⟶ 0` from a triangle
`B ⟶ X ⟶ A ⟶ B⟦1⟧` in `ξ`. -/
@[expose]
def ofTriangle {B X A : C} (f : B ⟶ X) (g : X ⟶ A) (h : A ⟶ B⟦(1 : ℤ)⟧)
    (hT : Triangle.mk f g h ∈ ξ) : FiniteExactSeq ξ B A 1 where
  obj _ := X
  ker := Fin.cases A (fun _ ↦ B)
  ker_zero := rfl
  ker_last := rfl
  mor₁ := Fin.cases f (fun i ↦ Fin.elim0 i)
  mor₂ := Fin.cases g (fun i ↦ Fin.elim0 i)
  mor₃ := Fin.cases h (fun i ↦ Fin.elim0 i)
  mem := Fin.cases hT (fun i ↦ Fin.elim0 i)

@[simp] lemma ofTriangle_obj {B X A : C} {f : B ⟶ X} {g : X ⟶ A} {h : A ⟶ B⟦(1 : ℤ)⟧}
    {hT : Triangle.mk f g h ∈ ξ} (k : Fin 1) : (ofTriangle f g h hT).obj k = X := rfl

/-- Extract the triangle `B ⟶ S.obj 0 ⟶ A ⟶ B⟦1⟧ ∈ ξ` from a length-`1` finite `ξ`-exact
sequence. -/
theorem exists_triangle_ofOne {B A : C} (S : FiniteExactSeq ξ B A 1) :
    ∃ (f : B ⟶ S.obj 0) (g : S.obj 0 ⟶ A) (h : A ⟶ B⟦(1 : ℤ)⟧),
      Triangle.mk f g h ∈ ξ := by
  have hk0 : S.ker (0 : Fin 1).castSucc = A := (congrArg S.ker rfl).trans S.ker_zero
  have hk1 : S.ker (0 : Fin 1).succ = B := (congrArg S.ker rfl).trans S.ker_last
  refine ⟨eqToHom hk1.symm ≫ S.mor₁ 0, S.mor₂ 0 ≫ eqToHom hk0,
    eqToHom hk0.symm ≫ S.mor₃ 0 ≫ (eqToHom hk1)⟦(1 : ℤ)⟧',
    ξ.mem_of_iso (S.mem 0) ?_⟩
  exact Triangle.isoMk _ _ (eqToIso hk1) (Iso.refl _) (eqToIso hk0)
    (by simp) (by simp) (by simp)

/-- Any isomorphism `B ≅ A` induces a length-`1` finite `ξ`-exact sequence `0 ⟶ B ⟶ A ⟶ 0`. -/
@[expose]
noncomputable def ofIso (ξ : ProperClass C) {B A : C} (e : B ≅ A) :
    FiniteExactSeq ξ 0 A 1 :=
  ofTriangle (0 : 0 ⟶ B) e.hom 0 (ξ.mem_of_iso (ξ.contractible₁_mem A)
    (Triangle.isoMk _ _ (Iso.refl _) e.symm (Iso.refl _) (by simp) (by simp) (by simp)))

@[simp] lemma ofIso_obj (ξ : ProperClass C) {B A : C} (e : B ≅ A) (k : Fin 1) :
    (ofIso ξ e).obj k = B := rfl

/-- In a length-`1` finite `ξ`-exact sequence `0 ⟶ 0 ⟶ X ⟶ A ⟶ 0`, the middle term `X` is
isomorphic to `A`. -/
noncomputable def isoOfZeroOne {A : C} (S : FiniteExactSeq ξ 0 A 1) : S.obj 0 ≅ A := by
  classical
  have hk0 : S.ker (0 : Fin 1).castSucc = A := (congrArg S.ker rfl).trans S.ker_zero
  have hk1 : S.ker (0 : Fin 1).succ = 0 := (congrArg S.ker rfl).trans S.ker_last
  have hT : Triangle.mk (eqToHom hk1.symm ≫ S.mor₁ 0) (S.mor₂ 0 ≫ eqToHom hk0)
      (eqToHom hk0.symm ≫ S.mor₃ 0 ≫ (eqToHom hk1)⟦(1 : ℤ)⟧') ∈ distTriang C :=
    ξ.distinguished (ξ.mem_of_iso (S.mem 0) (Triangle.isoMk _ _
      (eqToIso hk1) (Iso.refl _) (eqToIso hk0) (by simp) (by simp) (by simp)))
  have : IsIso (S.mor₂ 0 ≫ eqToHom hk0) :=
    (Triangle.isZero₁_iff_isIso₂ _ hT).mp (isZero_zero C)
  exact asIso (S.mor₂ 0 ≫ eqToHom hk0)

@[simp] lemma isoOfZeroOne_hom {A : C} (S : FiniteExactSeq ξ 0 A 1) :
    S.isoOfZeroOne.hom = S.mor₂ 0 ≫ eqToHom S.ker_zero := by
  dsimp [isoOfZeroOne]

/-- Build a length-`2` finite `ξ`-exact sequence `0 ⟶ X₁ ⟶ X₀ ⟶ A ⟶ 0` from a triangle
`X₁ ⟶ X₀ ⟶ A ⟶ X₁⟦1⟧ ∈ ξ`. -/
@[expose]
noncomputable def ofZeroTriangle {X₁ X₀ A : C} (f : X₁ ⟶ X₀) (g : X₀ ⟶ A) (h : A ⟶ X₁⟦(1 : ℤ)⟧)
    (hT : Triangle.mk f g h ∈ ξ) : FiniteExactSeq ξ 0 A 2 where
  obj i := match i with | ⟨0, _⟩ => X₀ | ⟨1, _⟩ => X₁
  ker i := match i with | ⟨0, _⟩ => A | ⟨1, _⟩ => X₁ | ⟨2, _⟩ => 0
  ker_zero := rfl
  ker_last := rfl
  mor₁ k := match k with | ⟨0, _⟩ => f | ⟨1, _⟩ => (0 : (0 : C) ⟶ X₁)
  mor₂ k := match k with | ⟨0, _⟩ => g | ⟨1, _⟩ => 𝟙 X₁
  mor₃ k := match k with | ⟨0, _⟩ => h | ⟨1, _⟩ => 0
  mem k := match k with
    | ⟨0, _⟩ => hT
    | ⟨1, _⟩ => ξ.contractible₁_mem X₁

@[simp] lemma ofZeroTriangle_obj_zero {X₁ X₀ A : C} {f : X₁ ⟶ X₀} {g : X₀ ⟶ A}
    {h : A ⟶ X₁⟦(1 : ℤ)⟧} {hT : Triangle.mk f g h ∈ ξ} :
    (ofZeroTriangle f g h hT).obj 0 = X₀ := by rfl

@[simp] lemma ofZeroTriangle_obj_one {X₁ X₀ A : C} {f : X₁ ⟶ X₀} {g : X₀ ⟶ A}
    {h : A ⟶ X₁⟦(1 : ℤ)⟧} {hT : Triangle.mk f g h ∈ ξ} :
    (ofZeroTriangle f g h hT).obj 1 = X₁ := by rfl

/-- Extract the triangle `S.obj 1 ⟶ S.obj 0 ⟶ A ⟶ (S.obj 1)⟦1⟧ ∈ ξ` from a length-`2` finite
`ξ`-exact sequence `0 ⟶ S.obj 1 ⟶ S.obj 0 ⟶ A ⟶ 0`. -/
theorem exists_triangle_ofZeroTwo {A : C} (S : FiniteExactSeq ξ 0 A 2) :
    ∃ (f : S.obj 1 ⟶ S.obj 0) (g : S.obj 0 ⟶ A) (h : A ⟶ (S.obj 1)⟦(1 : ℤ)⟧),
      Triangle.mk f g h ∈ ξ := by
  have hk00 : S.ker (0 : Fin 2).castSucc = A := S.ker_zero
  have hk01 : S.ker (0 : Fin 2).succ = S.ker 1 := rfl
  have hk10 : S.ker (1 : Fin 2).castSucc = S.ker 1 := rfl
  have hk11 : S.ker (1 : Fin 2).succ = 0 := S.ker_last
  have hT1 : Triangle.mk (eqToHom hk11.symm ≫ S.mor₁ 1) (S.mor₂ 1 ≫ eqToHom hk10)
      (eqToHom hk10.symm ≫ S.mor₃ 1 ≫ (eqToHom hk11)⟦(1 : ℤ)⟧') ∈ distTriang C :=
    ξ.distinguished (ξ.mem_of_iso (S.mem 1) (Triangle.isoMk _ _
      (eqToIso hk11) (Iso.refl _) (eqToIso hk10) (by simp) (by simp) (by simp)))
  have : IsIso (S.mor₂ 1 ≫ eqToHom hk10) :=
    (Triangle.isZero₁_iff_isIso₂ _ hT1).mp (isZero_zero C)
  let e : S.obj 1 ≅ S.ker 1 := asIso (S.mor₂ 1 ≫ eqToHom hk10)
  refine ⟨e.hom ≫ eqToHom hk01.symm ≫ S.mor₁ 0, S.mor₂ 0 ≫ eqToHom hk00,
    eqToHom hk00.symm ≫ S.mor₃ 0 ≫ (eqToHom hk01 ≫ e.inv)⟦(1 : ℤ)⟧',
    ξ.mem_of_iso (S.mem 0) ?_⟩
  refine Triangle.isoMk _ _ ((eqToIso hk01).trans e.symm) (Iso.refl _) (eqToIso hk00) ?_ ?_ ?_
  · simp
  · simp
  · simp

/-- Extract the two constituent triangles `B ⟶ S.obj 1 ⟶ K ⟶ B⟦1⟧ ∈ ξ` and
`K ⟶ S.obj 0 ⟶ A ⟶ K⟦1⟧ ∈ ξ` from a length-`2` finite `ξ`-exact sequence
`0 ⟶ B ⟶ S.obj 1 ⟶ S.obj 0 ⟶ A ⟶ 0`. -/
theorem exists_triangles_ofTwo {B A : C} (S : FiniteExactSeq ξ B A 2) :
    ∃ (K : C) (f₁ : B ⟶ S.obj 1) (g₁ : S.obj 1 ⟶ K) (h₁ : K ⟶ B⟦(1 : ℤ)⟧)
      (f₀ : K ⟶ S.obj 0) (g₀ : S.obj 0 ⟶ A) (h₀ : A ⟶ K⟦(1 : ℤ)⟧),
      Triangle.mk f₁ g₁ h₁ ∈ ξ ∧ Triangle.mk f₀ g₀ h₀ ∈ ξ := by
  have hk00 : S.ker (0 : Fin 2).castSucc = A := S.ker_zero
  have hk01 : S.ker (0 : Fin 2).succ = S.ker 1 := rfl
  have hk10 : S.ker (1 : Fin 2).castSucc = S.ker 1 := rfl
  have hk11 : S.ker (1 : Fin 2).succ = B := S.ker_last
  refine ⟨S.ker 1, eqToHom hk11.symm ≫ S.mor₁ 1, S.mor₂ 1 ≫ eqToHom hk10,
    eqToHom hk10.symm ≫ S.mor₃ 1 ≫ (eqToHom hk11)⟦(1 : ℤ)⟧',
    eqToHom hk01.symm ≫ S.mor₁ 0, S.mor₂ 0 ≫ eqToHom hk00,
    eqToHom hk00.symm ≫ S.mor₃ 0 ≫ (eqToHom hk01)⟦(1 : ℤ)⟧', ?_, ?_⟩
  · exact ξ.mem_of_iso (S.mem 1) (Triangle.isoMk _ _
      (eqToIso hk11) (Iso.refl _) (eqToIso hk10) (by simp) (by simp) (by simp))
  · exact ξ.mem_of_iso (S.mem 0) (Triangle.isoMk _ _
      (eqToIso hk01) (Iso.refl _) (eqToIso hk00) (by simp) (by simp) (by simp))

/-- Prepend a single triangle `K ⟶ X₀ ⟶ A ⟶ K⟦1⟧ ∈ ξ` onto a finite `ξ`-exact sequence
`0 ⟶ B ⟶ ... ⟶ K ⟶ 0`. -/
@[expose]
def cons {B K X₀ A : C} {n : ℕ} (f : K ⟶ X₀) (g : X₀ ⟶ A) (h : A ⟶ K⟦(1 : ℤ)⟧)
    (hT : Triangle.mk f g h ∈ ξ) (S : FiniteExactSeq ξ B K n) :
    FiniteExactSeq ξ B A (n + 1) where
  obj := Fin.cons X₀ S.obj
  ker := Fin.cons A S.ker
  ker_zero := rfl
  ker_last := by simpa [Fin.succ_last] using S.ker_last
  mor₁ := Fin.cases (eqToHom S.ker_zero ≫ f) S.mor₁
  mor₂ := Fin.cases g S.mor₂
  mor₃ := Fin.cases (h ≫ (eqToHom S.ker_zero.symm)⟦(1 : ℤ)⟧') S.mor₃
  mem k := by
    induction k using Fin.cases with
    | zero =>
      refine ξ.mem_of_iso hT ?_
      have h₁ : K = @Fin.cons (n + 1) (fun _ ↦ C) A S.ker (0 : Fin (n + 1)).succ := S.ker_zero.symm
      refine Triangle.isoMk _ _ (eqToIso h₁) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_
      · change f ≫ 𝟙 X₀ = (eqToIso S.ker_zero.symm).hom ≫ (eqToHom S.ker_zero ≫ f)
        rw [Category.comp_id, eqToIso.hom, ← Category.assoc, eqToHom_trans, eqToHom_refl,
          Category.id_comp]
      · change g ≫ 𝟙 A = 𝟙 X₀ ≫ g
        rw [Category.comp_id, Category.id_comp]
      · change h ≫ (eqToIso S.ker_zero.symm).hom⟦(1 : ℤ)⟧' =
          𝟙 A ≫ (h ≫ (eqToHom S.ker_zero.symm)⟦(1 : ℤ)⟧')
        rw [Category.id_comp, eqToIso.hom]
    | succ j => exact S.mem j

@[simp] lemma cons_obj_zero {B K X₀ A : C} {n : ℕ} {f : K ⟶ X₀} {g : X₀ ⟶ A}
    {h : A ⟶ K⟦(1 : ℤ)⟧} {hT : Triangle.mk f g h ∈ ξ} (S : FiniteExactSeq ξ B K n) :
    (cons f g h hT S).obj 0 = X₀ := rfl

@[simp] lemma cons_obj_succ {B K X₀ A : C} {n : ℕ} {f : K ⟶ X₀} {g : X₀ ⟶ A}
    {h : A ⟶ K⟦(1 : ℤ)⟧} {hT : Triangle.mk f g h ∈ ξ} (S : FiniteExactSeq ξ B K n)
    (k : Fin n) : (cons f g h hT S).obj k.succ = S.obj k := rfl

/-- Drop the initial triangle at `0` from a finite `ξ`-exact sequence of length `n + 1`. -/
@[expose]
def tail {B A : C} {n : ℕ} (S : FiniteExactSeq ξ B A (n + 1)) :
    FiniteExactSeq ξ B (S.ker 1) n where
  obj k := S.obj k.succ
  ker k := S.ker k.succ
  ker_zero := rfl
  ker_last := by simpa [Fin.succ_last] using S.ker_last
  mor₁ k := S.mor₁ k.succ
  mor₂ k := S.mor₂ k.succ
  mor₃ k := S.mor₃ k.succ
  mem k := S.mem k.succ

@[simp] lemma tail_obj {B A : C} {n : ℕ} (S : FiniteExactSeq ξ B A (n + 1)) (k : Fin n) :
    S.tail.obj k = S.obj k.succ := rfl

/-- Drop the last triangle at index `n` from a finite `ξ`-exact sequence of length `n + 1`. -/
@[expose]
def dropLast {B A : C} {n : ℕ} (S : FiniteExactSeq ξ B A (n + 1)) :
    FiniteExactSeq ξ (S.ker (Fin.last n).castSucc) A n where
  obj k := S.obj k.castSucc
  ker k := S.ker k.castSucc
  ker_zero := S.ker_zero
  ker_last := rfl
  mor₁ k := S.mor₁ k.castSucc
  mor₂ k := S.mor₂ k.castSucc
  mor₃ k := S.mor₃ k.castSucc
  mem k := S.mem k.castSucc

@[simp] lemma dropLast_obj {B A : C} {n : ℕ} (S : FiniteExactSeq ξ B A (n + 1)) (k : Fin n) :
    S.dropLast.obj k = S.obj k.castSucc := rfl

/-- Append a single triangle `B ⟶ X_n ⟶ K ⟶ B⟦1⟧ ∈ ξ` at the left end of a finite `ξ`-exact
sequence `0 ⟶ K ⟶ ... ⟶ A ⟶ 0`. -/
@[expose]
def snoc {B X K A : C} {n : ℕ} (S : FiniteExactSeq ξ K A n)
    (f : B ⟶ X) (g : X ⟶ K) (h : K ⟶ B⟦(1 : ℤ)⟧) (hT : Triangle.mk f g h ∈ ξ) :
    FiniteExactSeq ξ B A (n + 1) where
  obj := @Fin.snoc n (fun _ ↦ C) S.obj X
  ker := @Fin.snoc (n + 1) (fun _ ↦ C) S.ker B
  ker_zero := by
    rw [← Fin.castSucc_zero, Fin.snoc_castSucc (α := fun _ ↦ C) B S.ker]
    exact S.ker_zero
  ker_last := Fin.snoc_last (α := fun _ ↦ C) B S.ker
  mor₁ := Fin.lastCases
    (eqToHom (by rw [Fin.succ_last, Fin.snoc_last (α := fun _ ↦ C) B S.ker]) ≫ f ≫
      eqToHom (Fin.snoc_last (α := fun _ ↦ C) X S.obj).symm)
    (fun k ↦ eqToHom (by rw [Fin.succ_castSucc, Fin.snoc_castSucc (α := fun _ ↦ C) B S.ker]) ≫
      S.mor₁ k ≫ eqToHom (Fin.snoc_castSucc (α := fun _ ↦ C) X S.obj k).symm)
  mor₂ := Fin.lastCases
    (eqToHom (Fin.snoc_last (α := fun _ ↦ C) X S.obj) ≫ g ≫
      eqToHom (by rw [Fin.snoc_castSucc (α := fun _ ↦ C) B S.ker, S.ker_last]))
    (fun k ↦ eqToHom (Fin.snoc_castSucc (α := fun _ ↦ C) X S.obj k) ≫ S.mor₂ k ≫
      eqToHom (Fin.snoc_castSucc (α := fun _ ↦ C) B S.ker k.castSucc).symm)
  mor₃ := Fin.lastCases
    (eqToHom (Eq.symm (by rw [Fin.snoc_castSucc (α := fun _ ↦ C) B S.ker, S.ker_last])) ≫ h ≫
      (eqToHom (Eq.symm (by rw [Fin.succ_last, Fin.snoc_last (α := fun _ ↦ C) B S.ker])))⟦(1 : ℤ)⟧')
    (fun k ↦ eqToHom (Fin.snoc_castSucc (α := fun _ ↦ C) B S.ker k.castSucc) ≫ S.mor₃ k ≫
      (eqToHom (Eq.symm (by
        rw [Fin.succ_castSucc, Fin.snoc_castSucc (α := fun _ ↦ C) B S.ker])))⟦(1 : ℤ)⟧')
  mem k := by
    induction k using Fin.lastCases with
    | last =>
      refine ξ.mem_of_iso hT ?_
      have h₁ : B = @Fin.snoc (n + 1) (fun _ ↦ C) S.ker B (Fin.last n).succ :=
        Eq.symm (by rw [Fin.succ_last, Fin.snoc_last (α := fun _ ↦ C) B S.ker])
      have h₂ : X = @Fin.snoc n (fun _ ↦ C) S.obj X (Fin.last n) :=
        (Fin.snoc_last (α := fun _ ↦ C) X S.obj).symm
      have h₃ : K = @Fin.snoc (n + 1) (fun _ ↦ C) S.ker B (Fin.last n).castSucc :=
        Eq.symm (by rw [Fin.snoc_castSucc (α := fun _ ↦ C) B S.ker, S.ker_last])
      refine Triangle.isoMk _ _ (eqToIso h₁) (eqToIso h₂) (eqToIso h₃) ?_ ?_ ?_ <;>
        (dsimp only [Triangle.mk]
         rw [Fin.lastCases_last, eqToIso.hom, eqToIso.hom, ← Category.assoc, eqToHom_trans,
           eqToHom_refl, Category.id_comp])
    | cast k =>
      refine ξ.mem_of_iso (S.mem k) ?_
      have h₁ : S.ker k.succ = @Fin.snoc (n + 1) (fun _ ↦ C) S.ker B k.castSucc.succ :=
        Eq.symm (by rw [Fin.succ_castSucc, Fin.snoc_castSucc (α := fun _ ↦ C) B S.ker])
      have h₂ : S.obj k = @Fin.snoc n (fun _ ↦ C) S.obj X k.castSucc :=
        (Fin.snoc_castSucc (α := fun _ ↦ C) X S.obj k).symm
      have h₃ : S.ker k.castSucc = @Fin.snoc (n + 1) (fun _ ↦ C) S.ker B k.castSucc.castSucc :=
        (Fin.snoc_castSucc (α := fun _ ↦ C) B S.ker k.castSucc).symm
      refine Triangle.isoMk _ _ (eqToIso h₁) (eqToIso h₂) (eqToIso h₃) ?_ ?_ ?_ <;>
        (dsimp only [Triangle.mk]
         rw [Fin.lastCases_castSucc, eqToIso.hom, eqToIso.hom, ← Category.assoc, eqToHom_trans,
           eqToHom_refl, Category.id_comp])

@[simp] lemma snoc_obj_castSucc {B X K A : C} {n : ℕ} (S : FiniteExactSeq ξ K A n)
    {f : B ⟶ X} {g : X ⟶ K} {h : K ⟶ B⟦(1 : ℤ)⟧} {hT : Triangle.mk f g h ∈ ξ}
    (k : Fin n) : (S.snoc f g h hT).obj k.castSucc = S.obj k :=
  Fin.snoc_castSucc (α := fun _ ↦ C) X S.obj k

@[simp] lemma snoc_obj_last {B X K A : C} {n : ℕ} (S : FiniteExactSeq ξ K A n)
    {f : B ⟶ X} {g : X ⟶ K} {h : K ⟶ B⟦(1 : ℤ)⟧} {hT : Triangle.mk f g h ∈ ξ} :
    (S.snoc f g h hT).obj (Fin.last n) = X :=
  Fin.snoc_last (α := fun _ ↦ C) X S.obj

/-- Pad a finite `ξ`-exact sequence `0 ⟶ 0 ⟶ X_{n-1} ⟶ ... ⟶ X_0 ⟶ A ⟶ 0` on the left by a
zero object, increasing its length from `n` to `n + 1`. -/
@[expose]
noncomputable def extendZeroOne {A : C} {n : ℕ} (S : FiniteExactSeq ξ 0 A n) :
    FiniteExactSeq ξ 0 A (n + 1) :=
  S.snoc (0 : (0 : C) ⟶ 0) (0 : (0 : C) ⟶ 0) 0 (ξ.mem_of_iso (ξ.contractible_mem (0 : C))
    (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _)
      ((isZero_zero C).eq_of_src _ _) ((isZero_zero C).eq_of_src _ _)
      ((isZero_zero C).eq_of_src _ _)))

/-- Pad a finite `ξ`-exact sequence `0 ⟶ 0 ⟶ X_{n-1} ⟶ ... ⟶ X_0 ⟶ A ⟶ 0` on the left by `m`
zero objects, increasing its length from `n` to `n + m`. -/
@[expose]
noncomputable def extendZeroLeft {A : C} {n : ℕ} (S : FiniteExactSeq ξ 0 A n) :
    ∀ m : ℕ, FiniteExactSeq ξ 0 A (n + m)
  | 0 => S
  | m + 1 => (S.extendZeroLeft m).extendZeroOne

/-- Reindex a finite `ξ`-exact sequence along an equality of lengths. -/
@[expose]
def cast {B A : C} {n m : ℕ} (h : n = m) (S : FiniteExactSeq ξ B A n) :
    FiniteExactSeq ξ B A m where
  obj i := S.obj (i.cast h.symm)
  ker i := S.ker (i.cast (congrArg (· + 1) h.symm))
  ker_zero := S.ker_zero
  ker_last := by
    have : (Fin.last m).cast (congrArg (· + 1) h.symm) = Fin.last n := by
      ext; simp [h]
    rw [this]; exact S.ker_last
  mor₁ i := eqToHom (congrArg S.ker (by ext; simp)) ≫ S.mor₁ (i.cast h.symm)
  mor₂ i := S.mor₂ (i.cast h.symm) ≫ eqToHom (congrArg S.ker (by ext; simp))
  mor₃ i := eqToHom (congrArg S.ker (by ext; simp)) ≫ S.mor₃ (i.cast h.symm) ≫
    (eqToHom (congrArg S.ker (by ext; simp)))⟦(1 : ℤ)⟧'
  mem i := by
    refine ξ.mem_of_iso (S.mem (i.cast h.symm)) ?_
    have h₁ : S.ker ((i.cast h.symm).succ) =
        S.ker (i.succ.cast (congrArg (· + 1) h.symm)) :=
      congrArg S.ker (by ext; simp)
    have h₃ : S.ker ((i.cast h.symm).castSucc) =
        S.ker (i.castSucc.cast (congrArg (· + 1) h.symm)) :=
      congrArg S.ker (by ext; simp)
    refine Triangle.isoMk _ _ (eqToIso h₁) (Iso.refl _) (eqToIso h₃) ?_ ?_ ?_
    · dsimp only [Triangle.mk]
      rw [Iso.refl_hom, Category.comp_id, eqToIso.hom, ← Category.assoc, eqToHom_trans,
        eqToHom_refl, Category.id_comp]
    · dsimp only [Triangle.mk]
      rw [Iso.refl_hom, Category.id_comp, eqToIso.hom]
    · dsimp only [Triangle.mk]
      rw [eqToIso.hom, eqToIso.hom, ← Category.assoc, eqToHom_trans, eqToHom_refl, eqToHom_refl,
        Category.id_comp]

@[simp] lemma cast_obj {B A : C} {n m : ℕ} (h : n = m) (S : FiniteExactSeq ξ B A n)
    (i : Fin m) : (S.cast h).obj i = S.obj (i.cast h.symm) := rfl

/-- Take the initial segment of length `k ≤ n` from a finite `ξ`-exact sequence of length `n`,
yielding `0 ⟶ S.ker ⟨k, _⟩ ⟶ X_{k-1} ⟶ ... ⟶ X_0 ⟶ A ⟶ 0`. -/
@[expose]
def take {B A : C} {n : ℕ} (S : FiniteExactSeq ξ B A n) (k : ℕ) (hk : k ≤ n) :
    FiniteExactSeq ξ (S.ker ⟨k, Nat.lt_succ_of_le hk⟩) A k where
  obj i := S.obj (i.castLE hk)
  ker i := S.ker (i.castLE (Nat.succ_le_succ hk))
  ker_zero := S.ker_zero
  ker_last := rfl
  mor₁ i := S.mor₁ (i.castLE hk)
  mor₂ i := S.mor₂ (i.castLE hk)
  mor₃ i := S.mor₃ (i.castLE hk)
  mem i := S.mem (i.castLE hk)

@[simp] lemma take_obj {B A : C} {n : ℕ} (S : FiniteExactSeq ξ B A n) (k : ℕ) (hk : k ≤ n)
    (i : Fin k) : (S.take k hk).obj i = S.obj (i.castLE hk) := rfl

/-- Drop the initial `k ≤ n` triangles of a finite `ξ`-exact sequence of length `n`, yielding
`0 ⟶ B ⟶ X_{n-1} ⟶ ... ⟶ X_k ⟶ S.ker ⟨k, _⟩ ⟶ 0`. -/
@[expose]
def drop {B A : C} {n : ℕ} (S : FiniteExactSeq ξ B A n) (k : ℕ) (hk : k ≤ n) :
    FiniteExactSeq ξ B (S.ker ⟨k, Nat.lt_succ_of_le hk⟩) (n - k) where
  obj i := S.obj ⟨k + i.1, by omega⟩
  ker i := S.ker ⟨k + i.1, by omega⟩
  ker_zero := by congr 1
  ker_last := by
    have hlast : (⟨k + (Fin.last (n - k)).1, by omega⟩ : Fin (n + 1)) = Fin.last n := by
      ext; simp [Nat.add_sub_of_le hk]
    rw [hlast]; exact S.ker_last
  mor₁ i := eqToHom (congrArg S.ker (by ext; dsimp; omega)) ≫ S.mor₁ ⟨k + i.1, by omega⟩
  mor₂ i := S.mor₂ ⟨k + i.1, by omega⟩
  mor₃ i := S.mor₃ ⟨k + i.1, by omega⟩ ≫
    (eqToHom (congrArg S.ker (by ext; dsimp; omega)))⟦(1 : ℤ)⟧'
  mem i := by
    refine ξ.mem_of_iso (S.mem ⟨k + i.1, by omega⟩) ?_
    have h₁ : S.ker (⟨k + i.1, by omega⟩ : Fin n).succ = S.ker ⟨k + i.succ.1, by omega⟩ :=
      congrArg S.ker (by ext; dsimp; omega)
    refine Triangle.isoMk _ _ (eqToIso h₁) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_
    · dsimp only [Triangle.mk]
      rw [Iso.refl_hom, Category.comp_id, eqToIso.hom, ← Category.assoc, eqToHom_trans,
        eqToHom_refl, Category.id_comp]
    · dsimp only [Triangle.mk]
      rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp]
    · dsimp only [Triangle.mk]
      rw [Iso.refl_hom, Category.id_comp, eqToIso.hom]

@[simp] lemma drop_obj {B A : C} {n : ℕ} (S : FiniteExactSeq ξ B A n) (k : ℕ) (hk : k ≤ n)
    (i : Fin (n - k)) : (S.drop k hk).obj i = S.obj ⟨k + i.1, by omega⟩ := rfl

/-- Splice two finite `ξ`-exact sequences `0 ⟶ B ⟶ ... ⟶ K ⟶ 0` (length `m`) and
`0 ⟶ K ⟶ ... ⟶ A ⟶ 0` (length `k`) into a length `k + m` finite `ξ`-exact sequence
`0 ⟶ B ⟶ ... ⟶ A ⟶ 0`. -/
def append {B K A : C} : ∀ {k m : ℕ},
    FiniteExactSeq ξ B K m → FiniteExactSeq ξ K A k → FiniteExactSeq ξ B A (k + m)
  | 0, m, S₁, S₂ =>
    let hKA : K = A := S₂.ker_last.symm.trans S₂.ker_zero
    let_helper (S₁.cast (Nat.zero_add m).symm) hKA
  | k + 1, m, S₁, S₂ =>
    let tail' : FiniteExactSeq ξ B (S₂.ker 1) (k + m) := append S₁ S₂.tail
    let h01 : S₂.ker (0 : Fin (k + 1)).succ = S₂.ker 1 := congrArg S₂.ker (by ext; rfl)
    let h00 : S₂.ker (0 : Fin (k + 1)).castSucc = A :=
      (congrArg S₂.ker (Fin.castSucc_zero)).trans S₂.ker_zero
    let T0 : Triangle.mk (eqToHom h01.symm ≫ S₂.mor₁ 0) (S₂.mor₂ 0 ≫ eqToHom h00)
        (eqToHom h00.symm ≫ S₂.mor₃ 0 ≫ (eqToHom h01)⟦(1 : ℤ)⟧') ∈ ξ :=
      ξ.mem_of_iso (S₂.mem 0) (Triangle.isoMk _ _ (eqToIso h01) (Iso.refl _) (eqToIso h00)
        (by
          dsimp only [Triangle.mk]
          rw [Iso.refl_hom, Category.comp_id, eqToIso.hom, ← Category.assoc, eqToHom_trans,
            eqToHom_refl, Category.id_comp])
        (by dsimp only [Triangle.mk]; rw [Iso.refl_hom, Category.id_comp, eqToIso.hom])
        (by
          dsimp only [Triangle.mk]
          rw [eqToIso.hom, eqToIso.hom, ← Category.assoc, eqToHom_trans, eqToHom_refl,
            Category.id_comp]))
    (cons (eqToHom h01.symm ≫ S₂.mor₁ 0) (S₂.mor₂ 0 ≫ eqToHom h00)
      (eqToHom h00.symm ≫ S₂.mor₃ 0 ≫ (eqToHom h01)⟦(1 : ℤ)⟧') T0 tail').cast
      (Nat.succ_add k m).symm
where
  let_helper {B K A' : C} {m : ℕ} (S : FiniteExactSeq ξ B K m) (h : K = A') :
      FiniteExactSeq ξ B A' m :=
    h ▸ S

lemma append_obj_lt {B K A : C} : ∀ {k m : ℕ}
    (S₁ : FiniteExactSeq ξ B K m) (S₂ : FiniteExactSeq ξ K A k)
    (i : Fin (k + m)) (hi : i.1 < k), (S₁.append S₂).obj i = S₂.obj ⟨i.1, hi⟩
  | 0, _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, m, S₁, S₂, i, hi => by
    dsimp only [append]
    rcases i with ⟨v, hv⟩
    cases v with
    | zero =>
      have hi0 : (⟨0, hv⟩ : Fin (k + 1 + m)).cast (Nat.succ_add k m) = 0 := Fin.ext rfl
      have hi0' : (⟨0, hi⟩ : Fin (k + 1)) = 0 := Fin.ext rfl
      rw [cast_obj, hi0, cons_obj_zero, hi0']
    | succ j =>
      have hij : (⟨j + 1, hv⟩ : Fin (k + 1 + m)).cast (Nat.succ_add k m) = Fin.succ ⟨j, by omega⟩ :=
        Fin.ext rfl
      rw [cast_obj, hij, cons_obj_succ]
      dsimp at hi
      have hrec := append_obj_lt S₁ S₂.tail ⟨j, by omega⟩ (by dsimp; omega)
      simpa [tail_obj] using hrec

lemma append_obj_ge {B K A : C} : ∀ {k m : ℕ}
    (S₁ : FiniteExactSeq ξ B K m) (S₂ : FiniteExactSeq ξ K A k)
    (i : Fin (k + m)) (hi : k ≤ i.1), (S₁.append S₂).obj i = S₁.obj ⟨i.1 - k, by omega⟩
  | 0, m, S₁, S₂, i, _ => by
    have hKA : K = A := S₂.ker_last.symm.trans S₂.ker_zero
    subst hKA
    dsimp only [append, append.let_helper]
    rw [cast_obj]
    congr 1
  | k + 1, m, S₁, S₂, i, hi => by
    dsimp only [append]
    rcases i with ⟨v, hv⟩
    cases v with
    | zero => exact absurd hi (by dsimp; omega)
    | succ j =>
      have hij : (⟨j + 1, hv⟩ : Fin (k + 1 + m)).cast (Nat.succ_add k m) = Fin.succ ⟨j, by omega⟩ :=
        Fin.ext rfl
      rw [cast_obj, hij, cons_obj_succ]
      dsimp at hi
      have hrec := append_obj_ge S₁ S₂.tail ⟨j, by omega⟩ (by dsimp; omega)
      simpa [Nat.succ_sub_succ] using hrec

end FiniteExactSeq

end Sequences

end ProperClass

end PaperLib.CategoryTheory.Triangulated
