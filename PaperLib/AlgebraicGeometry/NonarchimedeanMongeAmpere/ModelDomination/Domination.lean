module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ModelDomination.GenericFiber

import TauCeti.AlgebraicGeometry.Morphisms.Flat.Image
import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.Basic

/-!
# Common Dominating Proper Flat Models and Clearing Denominators

Under standard Lean axioms, model-domination and denominator-clearing infrastructure for proper
flat models over the
valuation ring `K°` of a nontrivially valued ultrametric field `K`:

1. **Common dominating proper flat model**: any two proper flat models `(𝒳₁, j₁)` and `(𝒳₂, j₂)`
   of a separated quasi-compact `K`-scheme `X` are dominated by the scheme-theoretic closure of
   the diagonal inside `𝒳₁ ×_{Spec K°} 𝒳₂`.
2. **Clearing denominators**: any morphism `ψ : j^* ℒ₂ ⟶ j^* ℒ₁` between generic fibers of
   invertible sheaves on a proper flat model extends after multiplying by `ϖ^N` to a global
   morphism `φ : ℒ₂ ⟶ ℒ₁` on `𝒳`.

## Main declarations

- `AlgebraicGeometry.exists_common_dominating_model`: existence of a common dominating proper flat
  model for any two proper flat models of a separated quasi-compact `K`-scheme.
- `AlgebraicGeometry.scalarEndo`, `scalarEndo_app`, `scalarEndo_mul`, `scalarEndo_naturality`,
  `hom_app_naturality`: global scalar multiplication endomorphisms on `Scheme.Modules`.
- `AlgebraicGeometry.exists_pow_extend_hom`: clearing denominators to extend a generic-fiber
  morphism of invertible sheaves to a global morphism on a proper flat model.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry
open scoped Topology ENNReal NNReal

namespace AlgebraicGeometry

section CommonDominatingModel

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]

private lemma eqToIso_subscheme_hom_subschemeι {Y : Scheme.{u}} {I J : Y.IdealSheafData}
    (h : I = J) : (eqToIso (congrArg Scheme.IdealSheafData.subscheme h)).hom ≫ J.subschemeι =
    I.subschemeι := by
  subst h; simp

private lemma subschemeMap_imageι {U V W : Scheme.{u}} {f : U ⟶ W}
    (g : V ⟶ W) :
    Scheme.IdealSheafData.subschemeMap (f.ker.comap g) f.ker g (f.ker.le_map_comap g) ≫
      f.imageι = (f.ker.comap g).subschemeι ≫ g :=
  Scheme.IdealSheafData.subschemeMap_subschemeι ..

/-- Any two proper flat models `(𝒳₁, j₁)` and `(𝒳₂, j₂)` of a separated quasi-compact `K`-scheme
`X` admit a common dominating proper flat model `(𝒳, j)` with `Spec K°`-morphisms `πᵢ : 𝒳 ⟶ 𝒳ᵢ`
satisfying `j ≫ πᵢ = jᵢ`. -/
theorem exists_common_dominating_model {X 𝒳₁ 𝒳₂ : Scheme.{u}} [X.Over (Spec (.of K))]
    [IsSeparated (X ↘ Spec (.of K))] [QuasiCompact (X ↘ Spec (.of K))]
    [Scheme.Over 𝒳₁ (Spec (.of (NormedField.valuationSubring K)))]
    [Scheme.Over 𝒳₂ (Spec (.of (NormedField.valuationSubring K)))]
    {j₁ : X ⟶ 𝒳₁} {j₂ : X ⟶ 𝒳₂}
    (h₁ : IsProperFlatModelOver K X 𝒳₁ j₁) (h₂ : IsProperFlatModelOver K X 𝒳₂ j₂) :
    ∃ (𝒳 : Scheme.{u}) (_ : 𝒳.Over (Spec (.of (NormedField.valuationSubring K))))
      (j : X ⟶ 𝒳) (_ : IsProperFlatModelOver K X 𝒳 j) (π₁ : 𝒳 ⟶ 𝒳₁) (π₂ : 𝒳 ⟶ 𝒳₂),
      j ≫ π₁ = j₁ ∧ j ≫ π₂ = j₂ ∧
      π₁ ≫ (𝒳₁ ↘ Spec (.of (NormedField.valuationSubring K))) =
        (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) ∧
      π₂ ≫ (𝒳₂ ↘ Spec (.of (NormedField.valuationSubring K))) =
        (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) := by
  let R := NormedField.valuationSubring K
  let S : Scheme.{u} := Spec (.of R)
  let sK : Spec (.of K) ⟶ S := NormedField.specValuationSubringMap K
  let f₁ : 𝒳₁ ⟶ S := 𝒳₁ ↘ S
  let f₂ : 𝒳₂ ⟶ S := 𝒳₂ ↘ S
  have _ : IsProper f₁ := h₁.isProper_model
  have _ : IsProper f₂ := h₂.isProper_model
  let P : Scheme.{u} := pullback f₁ f₂
  let p₁ : P ⟶ 𝒳₁ := pullback.fst f₁ f₂
  let p₂ : P ⟶ 𝒳₂ := pullback.snd f₁ f₂
  let fP : P ⟶ S := p₁ ≫ f₁
  have hfP₂ : fP = p₂ ≫ f₂ := pullback.condition
  let Δ : X ⟶ P := pullback.lift j₁ j₂ (by rw [h₁.isPullback.w, h₂.isPullback.w])
  have hΔ_over : Δ ≫ fP = (X ↘ Spec (.of K)) ≫ sK := by
    change Δ ≫ p₁ ≫ f₁ = _
    rw [← Category.assoc, pullback.lift_fst, h₁.isPullback.w]
  have _ : IsProper p₁ := inferInstance
  have _ : IsProper fP := MorphismProperty.comp_mem _ p₁ f₁ inferInstance inferInstance
  have _ : QuasiCompact Δ := by
    have _ : QuasiCompact (Δ ≫ fP) := by
      rw [hΔ_over]
      exact MorphismProperty.comp_mem _ (X ↘ Spec (.of K)) sK inferInstance inferInstance
    exact QuasiCompact.of_comp (f := Δ) (g := fP)
  let 𝒳 : Scheme.{u} := Δ.image
  let ι : 𝒳 ⟶ P := Δ.imageι
  let j : X ⟶ 𝒳 := Δ.toImage
  let _ : 𝒳.Over S := ⟨ι ≫ fP⟩
  let π₁ : 𝒳 ⟶ 𝒳₁ := ι ≫ p₁
  let π₂ : 𝒳 ⟶ 𝒳₂ := ι ≫ p₂
  have hproper : IsProper (𝒳 ↘ S) :=
    MorphismProperty.comp_mem _ ι fP inferInstance inferInstance
  have hflat : Flat (𝒳 ↘ S) :=
    Δ.flat_imageι_comp fP (X ↘ Spec (.of K)) (by
      change Δ ≫ fP = (X ↘ Spec (.of K)) ≫ Spec.map (CommRingCat.ofHom (algebraMap R K))
      exact hΔ_over)
  -- Identify the generic fiber of `𝒳` with `X` via base change of `Δ.ker` along the open
  -- immersion `X ×_K X ⟶ 𝒳₁ ×_{K°} 𝒳₂`.
  let XK : Scheme.{u} := pullback (X ↘ Spec (.of K)) (X ↘ Spec (.of K))
  let q₁ : XK ⟶ X := pullback.fst (X ↘ Spec (.of K)) (X ↘ Spec (.of K))
  let q₂ : XK ⟶ X := pullback.snd (X ↘ Spec (.of K)) (X ↘ Spec (.of K))
  let fXK : XK ⟶ Spec (.of K) := q₁ ≫ (X ↘ Spec (.of K))
  let iU : XK ⟶ P := pullback.lift (q₁ ≫ j₁) (q₂ ≫ j₂) (by
    rw [Category.assoc, h₁.isPullback.w, Category.assoc, h₂.isPullback.w,
      ← Category.assoc, ← Category.assoc, pullback.condition])
  have hiU_w : iU ≫ fP = fXK ≫ sK := by
    change iU ≫ p₁ ≫ f₁ = q₁ ≫ (X ↘ Spec (.of K)) ≫ sK
    rw [← Category.assoc, pullback.lift_fst, Category.assoc, h₁.isPullback.w]
  have hiU_pb : IsPullback iU fXK fP sK := by
    refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk hiU_w
      (fun c ↦ pullback.lift
        (h₁.isPullback.lift (c.fst ≫ p₁) c.snd (by simpa [fP, Category.assoc] using c.condition))
        (h₂.isPullback.lift (c.fst ≫ p₂) c.snd
          (by simpa [fP, hfP₂, Category.assoc] using c.condition))
        (by rw [h₁.isPullback.lift_snd, h₂.isPullback.lift_snd]))
      ?_ ?_ ?_)
    · intro c
      apply pullback.hom_ext
      · simp only [iU, q₁, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
        exact h₁.isPullback.lift_fst _ _ _
      · simp only [iU, q₂, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]
        exact h₂.isPullback.lift_fst _ _ _
    · intro c
      simp only [fXK, q₁, pullback.lift_fst_assoc]
      exact h₁.isPullback.lift_snd _ _ _
    · intro c m hm₁ hm₂
      apply pullback.hom_ext
      · apply h₁.isPullback.hom_ext
        · simpa [iU, p₁, Category.assoc] using congrArg (· ≫ p₁) hm₁
        · simpa [fXK, q₁, Category.assoc] using hm₂
      · apply h₂.isPullback.hom_ext
        · simpa [iU, p₂, Category.assoc] using congrArg (· ≫ p₂) hm₁
        · rw [pullback.lift_snd, h₂.isPullback.lift_snd, ← hm₂]
          simp only [fXK, q₁, Category.assoc, pullback.condition]
  have _ : IsOpenImmersion sK := isOpenImmersion_specValSubringMap K
  have _ : IsOpenImmersion iU := MorphismProperty.of_isPullback hiU_pb.flip inferInstance
  let diag : X ⟶ XK := pullback.diagonal (X ↘ Spec (.of K))
  have hdiag_iU : diag ≫ iU = Δ := by
    apply pullback.hom_ext <;> simp [diag, iU, Δ, q₁, q₂]
  have hdiag_pb : IsPullback diag (𝟙 X) iU Δ :=
    (IsPullback.of_horiz_isIso_mono (fst := 𝟙 X) (snd := diag) (f := Δ) (g := iU)
      ⟨by rw [Category.id_comp, hdiag_iU]⟩).flip
  have hker : diag.ker = Δ.ker.comap iU :=
    Scheme.IdealSheafData.ker_eq_comap_of_isPullback_of_isOpenImmersion iU hdiag_pb
  have hdiag_img : IsPullback (Scheme.IdealSheafData.subschemeMap (Δ.ker.comap iU) Δ.ker iU
      (Δ.ker.le_map_comap iU))
      ((Δ.ker.comap iU).subschemeι ≫ fXK) (ι ≫ fP) sK :=
    Scheme.IdealSheafData.isPullback_subschemeMap_comap Δ.ker fP hiU_pb
  let eDiag : X ≅ (Δ.ker.comap iU).subscheme :=
    asIso diag.toImage ≪≫ eqToIso (congrArg Scheme.IdealSheafData.subscheme hker)
  have heDiag_ι : eDiag.hom ≫ (Δ.ker.comap iU).subschemeι = diag := by
    have heq := eqToIso_subscheme_hom_subschemeι hker
    dsimp only [eDiag]
    rw [Iso.trans_hom, asIso_hom, Category.assoc, heq]
    exact diag.toImage_imageι
  have heDiag_comp : eDiag.hom ≫
      Scheme.IdealSheafData.subschemeMap (Δ.ker.comap iU) Δ.ker iU (Δ.ker.le_map_comap iU) = j := by
    rw [← cancel_mono ι]
    dsimp only [ι, j]
    rw [Category.assoc, subschemeMap_imageι iU, ← Category.assoc, heDiag_ι, hdiag_iU]
    exact Δ.toImage_imageι.symm
  have heDiag_over : eDiag.hom ≫ (Δ.ker.comap iU).subschemeι ≫ fXK = (X ↘ Spec (.of K)) := by
    rw [← Category.assoc, heDiag_ι]
    simp [diag, fXK, q₁]
  have hpb_j : IsPullback j (X ↘ Spec (.of K)) (𝒳 ↘ S) sK := by
    have hleft : IsPullback eDiag.hom (X ↘ Spec (.of K))
        ((Δ.ker.comap iU).subschemeι ≫ fXK) (𝟙 (Spec (.of K))) :=
      IsPullback.of_horiz_isIso ⟨by rw [heDiag_over, Category.comp_id]⟩
    have hpaste := hleft.paste_horiz hdiag_img
    rw [heDiag_comp, Category.id_comp] at hpaste
    exact hpaste
  have hmodel : IsProperFlatModelOver K X 𝒳 j := by
    rw [isProperFlatModelOver_def]
    exact ⟨hproper, hflat, hpb_j⟩
  refine ⟨𝒳, inferInstance, j, hmodel, π₁, π₂, ?_, ?_, ?_, ?_⟩
  · change Δ.toImage ≫ Δ.imageι ≫ p₁ = j₁
    rw [Scheme.Hom.toImage_imageι_assoc]; exact pullback.lift_fst _ _ _
  · change Δ.toImage ≫ Δ.imageι ≫ p₂ = j₂
    rw [Scheme.Hom.toImage_imageι_assoc]; exact pullback.lift_snd _ _ _
  · rfl
  · change ι ≫ p₂ ≫ f₂ = ι ≫ fP
    rw [hfP₂]

end CommonDominatingModel

section ClearingDenominators

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]

/-- Multiplication by a global regular function `a ∈ Γ(Y, ⊤)` on a sheaf of modules `M`. -/
@[expose] noncomputable def scalarEndo {Y : Scheme.{u}} (a : Γ(Y, ⊤)) (M : Y.Modules) : M ⟶ M :=
  ⟨{ app := fun U ↦
       let c : Y.ringCatSheaf.obj.obj U :=
         Y.presheaf.map (homOfLE (le_top : unop U ≤ ⊤)).op a
       ModuleCat.ofHom (R := Y.ringCatSheaf.obj.obj U)
         { toFun := fun s ↦ c • s
           map_add' := fun s₁ s₂ ↦ smul_add c s₁ s₂
           map_smul' := fun d s ↦ by
             simp only [RingHom.id_apply]
             rw [smul_smul, smul_smul]
             congr 1
             exact mul_comm (show Γ(Y, unop U) from c) (show Γ(Y, unop U) from d) }
     naturality := fun {U V} i ↦ by
       ext s
       change (show Y.ringCatSheaf.obj.obj V from
           Y.presheaf.map (homOfLE (le_top : unop V ≤ ⊤)).op a) • M.val.map i s =
         M.val.map i ((show Y.ringCatSheaf.obj.obj U from
           Y.presheaf.map (homOfLE (le_top : unop U ≤ ⊤)).op a) • s)
       rw [PresheafOfModules.map_smul]
       congr 1
       change _ = (Y.presheaf.map (homOfLE (le_top : unop U ≤ ⊤)).op ≫ Y.presheaf.map i) a
       rw [← Functor.map_comp]
       rfl }⟩

/-- On sections over an open `U ⊆ Y`, `scalarEndo a M` acts by scalar multiplication by the
restriction of `a` to `U`. -/
@[simp, grind =]
theorem scalarEndo_app {Y : Scheme.{u}} (a : Γ(Y, ⊤)) (M : Y.Modules) (U : Y.Opens)
    (s : Γ(M, U)) :
    (scalarEndo a M).app U s =
      Y.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op a • s := by
  rfl

/-- Composing `scalarEndo a M` followed by `scalarEndo b M` equals `scalarEndo (b * a) M`. -/
theorem scalarEndo_mul {Y : Scheme.{u}} (a b : Γ(Y, ⊤)) (M : Y.Modules) :
    scalarEndo a M ≫ scalarEndo b M = scalarEndo (b * a) M := by
  ext U s
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, scalarEndo_app,
    map_mul, smul_smul]

/-- Scalar multiplication by a global regular function `a ∈ Γ(Y, ⊤)` is natural with respect to
any morphism `φ : M ⟶ N` of sheaves of modules on `Y`. -/
theorem scalarEndo_naturality {Y : Scheme.{u}} (a : Γ(Y, ⊤)) {M N : Y.Modules} (φ : M ⟶ N) :
    φ ≫ scalarEndo a N = scalarEndo a M ≫ φ := by
  ext U s
  simp [scalarEndo_app, Scheme.Modules.Hom.app_smul]

/-- A morphism `φ : M ⟶ N` of sheaves of modules on `Y` commutes with restriction along any
inclusion `i : V ⟶ U` of opens of `Y`. -/
theorem hom_app_naturality {Y : Scheme.{u}} {M N : Y.Modules} (φ : M ⟶ N)
    {U V : Y.Opens} (i : V ⟶ U) (s : Γ(M, U)) :
    N.presheaf.map i.op (φ.app U s) = φ.app V (M.presheaf.map i.op s) :=
  (φ.mapPresheaf.naturality_apply i.op s).symm

/-- **Clearing denominators**: for any morphism `ψ : j^* ℒ₂ ⟶ j^* ℒ₁` between the generic fibers
of invertible sheaves on a proper flat model `(𝒳, j)` and any uniformizer `ϖ ∈ K°` with
`IsLocalization.Away ϖ K`, there exist `N : ℕ` and `φ : ℒ₂.obj ⟶ ℒ₁.obj` whose pullback along
`j` equals `ψ` multiplied by `j^*(ϖ_𝒳 ^ N)`. -/
theorem exists_pow_extend_hom {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] {j : X ⟶ 𝒳}
    (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    {ϖ : NormedField.valuationSubring K} [IsLocalization.Away ϖ K]
    (ℒ₁ ℒ₂ : InvertibleSheaf 𝒳)
    (ψ : (Scheme.Modules.pullback j).obj ℒ₂.obj ⟶ (Scheme.Modules.pullback j).obj ℒ₁.obj) :
    ∃ (N : ℕ) (φ : ℒ₂.obj ⟶ ℒ₁.obj),
      (Scheme.Modules.pullback j).map φ =
        ψ ≫ scalarEndo (j.appTop ((gmUniformizer K 𝒳 ϖ) ^ N))
          ((Scheme.Modules.pullback j).obj ℒ₁.obj) := by
  have _ : IsProper (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) := h𝒳.isProper_model
  have _ : CompactSpace 𝒳 := QuasiCompact.compactSpace_of_compactSpace
    (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))
  let ϖ𝒳 : Γ(𝒳, ⊤) := gmUniformizer K 𝒳 ϖ
  -- Cover `𝒳` by affine opens trivializing both `ℒ₁` and `ℒ₂`.
  have hcov : ∀ x : 𝒳, ∃ (U : 𝒳.affineOpens) (s₁ : Γ(ℒ₁.obj, U)) (s₂ : Γ(ℒ₂.obj, U)),
      x ∈ U.1 ∧ U.1 ≤ ℒ₁.obj.nonvanishingLocus s₁ ∧ U.1 ≤ ℒ₂.obj.nonvanishingLocus s₂ := by
    intro x
    obtain ⟨V₁, tr₁, hx₁⟩ := Scheme.Modules.exists_mem_trivialization ℒ₁.obj x
    obtain ⟨V₂, tr₂, hx₂⟩ := Scheme.Modules.exists_mem_trivialization ℒ₂.obj x
    obtain ⟨U, hU, hxU, hUV⟩ := exists_isAffineOpen_mem_and_subset (U := V₁ ⊓ V₂) ⟨hx₁, hx₂⟩
    let s₁ := ℒ₁.obj.presheaf.map (homOfLE (hUV.trans inf_le_left) : U ⟶ V₁).op
      (Scheme.Modules.trivializationGenerator ℒ₁.obj tr₁)
    let s₂ := ℒ₂.obj.presheaf.map (homOfLE (hUV.trans inf_le_right) : U ⟶ V₂).op
      (Scheme.Modules.trivializationGenerator ℒ₂.obj tr₂)
    refine ⟨⟨U, hU⟩, s₁, s₂, hxU, ?_, ?_⟩
    · intro y hy
      rw [Scheme.Modules.nonvanishingLocus_map,
        Scheme.Modules.nonvanishingLocus_trivializationGenerator]
      exact ⟨hy, (hUV hy).1⟩
    · intro y hy
      rw [Scheme.Modules.nonvanishingLocus_map,
        Scheme.Modules.nonvanishingLocus_trivializationGenerator]
      exact ⟨hy, (hUV hy).2⟩
  choose U s₁ s₂ hxU hs₁ hs₂ using hcov
  -- By compactness of `𝒳`, extract a finite subcover `S : Finset 𝒳`.
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover (fun x : 𝒳 ↦ (U x : Set 𝒳))
    (fun x ↦ (U x).1.isOpen) (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hxU x⟩)
  -- On each `U x`, clear the denominator of the unique `f_x ∈ Γ(X, j⁻¹ U x)` with
  -- `ψ (j^* s₂ x) = f_x • j^* s₁ x`.
  have hclear : ∀ x : 𝒳, ∃ (n : ℕ) (g : Γ(𝒳, U x)),
      j.app (U x) ((𝒳.presheaf.map (homOfLE (le_top : (U x).1 ≤ ⊤)).op ϖ𝒳) ^ n) •
        ψ.app (j ⁻¹ᵁ (U x)) (j.pullbackSections ℒ₂.obj (U x) (s₂ x)) =
      j.app (U x) g • j.pullbackSections ℒ₁.obj (U x) (s₁ x) := by
    intro x
    have hnv : j ⁻¹ᵁ (U x) ≤ ((Scheme.Modules.pullback j).obj ℒ₁.obj).nonvanishingLocus
        (j.pullbackSections ℒ₁.obj (U x) (s₁ x)) := fun y hy ↦
      mem_nonvanishingLocus_pullbackSections j ℒ₁ (s₁ x) (hs₁ x hy)
    obtain ⟨f, hf⟩ := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus hnv
      (ψ.app (j ⁻¹ᵁ (U x)) (j.pullbackSections ℒ₂.obj (U x) (s₂ x)))
    dsimp only at hf
    let ϖU : Γ(𝒳, U x) := 𝒳.presheaf.map (homOfLE (le_top : (U x).1 ≤ ⊤)).op ϖ𝒳
    have hlocU := h𝒳.isLocalization_away_app (ϖ := ϖ) (U x)
    let _ := (j.app (U x)).hom.toAlgebra
    have _ : IsLocalization.Away ϖU Γ(X, j ⁻¹ᵁ (U x)) := hlocU
    obtain ⟨⟨g, ⟨_, n, rfl⟩⟩, hgf⟩ := IsLocalization.surj (Submonoid.powers ϖU) f
    refine ⟨n, g, ?_⟩
    have hmul : j.app (U x) (ϖU ^ n) * f = j.app (U x) g := by
      have hgf' : f * j.app (U x) (ϖU ^ n) = j.app (U x) g := hgf
      rw [mul_comm] at hgf'
      exact hgf'
    rw [← hf, smul_smul, hmul]
  choose n g hg using hclear
  classical
  let N : ℕ := S.sup n
  let g' (x : S) : Γ(𝒳, U x.1) :=
    (𝒳.presheaf.map (homOfLE (le_top : (U x.1).1 ≤ ⊤)).op ϖ𝒳) ^ (N - n x.1) * g x.1
  have hg' : ∀ x : S,
      j.app (U x.1) ((𝒳.presheaf.map (homOfLE (le_top : (U x.1).1 ≤ ⊤)).op ϖ𝒳) ^ N) •
        ψ.app (j ⁻¹ᵁ (U x.1)) (j.pullbackSections ℒ₂.obj (U x.1) (s₂ x.1)) =
      j.app (U x.1) (g' x) • j.pullbackSections ℒ₁.obj (U x.1) (s₁ x.1) := by
    intro x
    have hle : n x.1 ≤ N := Finset.le_sup (f := n) x.2
    have hexp : N - n x.1 + n x.1 = N := Nat.sub_add_cancel hle
    dsimp only [g']
    rw [map_mul, mul_smul, ← hg x.1, smul_smul, ← map_mul, ← pow_add, hexp]
  have hres_ϖ : ∀ (W : 𝒳.Opens),
      j.app W (𝒳.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (ϖ𝒳 ^ N)) =
        X.presheaf.map (homOfLE (le_top : j ⁻¹ᵁ W ≤ ⊤)).op (j.appTop (ϖ𝒳 ^ N)) := by
    intro W
    exact ConcreteCategory.congr_hom (j.naturality (homOfLE (le_top : W ≤ ⊤)).op) (ϖ𝒳 ^ N)
  let ψN : (Scheme.Modules.pullback j).obj ℒ₂.obj ⟶ (Scheme.Modules.pullback j).obj ℒ₁.obj :=
    ψ ≫ scalarEndo (j.appTop (ϖ𝒳 ^ N)) ((Scheme.Modules.pullback j).obj ℒ₁.obj)
  have hgluing : ∀ (W : 𝒳.Opens) (t : Γ(ℒ₂.obj, W)),
      ∃! u : Γ(ℒ₁.obj, W),
        j.pullbackSections ℒ₁.obj W u =
          ψN.app (j ⁻¹ᵁ W) (j.pullbackSections ℒ₂.obj W t) := by
    intro W t
    refine existsUnique_of_exists_of_unique ?_ fun u₁ u₂ h₁ h₂ ↦
      h𝒳.pullbackSections_injective ℒ₁ W (h₁.trans h₂.symm)
    let V : S → 𝒳.Opens := fun x ↦ W ⊓ (U x.1).1
    have hV_le_W : ∀ x : S, V x ≤ W := fun _ ↦ inf_le_left
    have hV_le_U : ∀ x : S, V x ≤ (U x.1).1 := fun _ ↦ inf_le_right
    have hV_cov : ⨆ x : S, V x = W := by
      refine le_antisymm (iSup_le hV_le_W) fun y hy ↦ ?_
      have hyU := hS (Set.mem_univ y)
      rw [Set.mem_iUnion₂] at hyU
      obtain ⟨x, hxS, hyx⟩ := hyU
      exact Opens.mem_iSup.mpr ⟨⟨x, hxS⟩, hy, hyx⟩
    have hlocal : ∀ x : S, ∃ u : Γ(ℒ₁.obj, V x),
        j.pullbackSections ℒ₁.obj (V x) u =
          ψN.app (j ⁻¹ᵁ (V x)) (j.pullbackSections ℒ₂.obj (V x)
            (ℒ₂.obj.presheaf.map (homOfLE (hV_le_W x)).op t)) := by
      intro x
      let s₂V : Γ(ℒ₂.obj, V x) :=
        ℒ₂.obj.presheaf.map (homOfLE (hV_le_U x)).op (s₂ x.1)
      let s₁V : Γ(ℒ₁.obj, V x) :=
        ℒ₁.obj.presheaf.map (homOfLE (hV_le_U x)).op (s₁ x.1)
      have hs₂V : V x ≤ ℒ₂.obj.nonvanishingLocus s₂V := fun y hy ↦ by
        rw [Scheme.Modules.nonvanishingLocus_map]
        exact ⟨hy, hs₂ x.1 hy.2⟩
      obtain ⟨r, hr⟩ := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus hs₂V
        (ℒ₂.obj.presheaf.map (homOfLE (hV_le_W x)).op t)
      dsimp only at hr
      let gV : Γ(𝒳, V x) := 𝒳.presheaf.map (homOfLE (hV_le_U x)).op (g' x)
      refine ⟨(r * gV) • s₁V, ?_⟩
      rw [map_smulₛₗ, map_mul, mul_smul, ← hr, map_smulₛₗ,
        Scheme.Modules.Hom.app_smul ψN]
      congr 1
      have hres_eq := congrArg (((Scheme.Modules.pullback j).obj ℒ₁.obj).presheaf.map
        ((Opens.map j.base).map (homOfLE (hV_le_U x))).op) (hg' x)
      rw [Scheme.Modules.map_smul, Scheme.Modules.map_smul,
        Scheme.Hom.pullbackSections_restrict,
        hom_app_naturality ψ ((Opens.map j.base).map (homOfLE (hV_le_U x))),
        Scheme.Hom.pullbackSections_restrict] at hres_eq
      have hnat_g : X.presheaf.map ((Opens.map j.base).map (homOfLE (hV_le_U x))).op
          (j.app (U x.1) (g' x)) = j.app (V x) gV :=
        (ConcreteCategory.congr_hom (j.naturality (homOfLE (hV_le_U x)).op) (g' x)).symm
      have hnat_ϖ : X.presheaf.map ((Opens.map j.base).map (homOfLE (hV_le_U x))).op
          (j.app (U x.1) ((𝒳.presheaf.map (homOfLE (le_top : (U x.1).1 ≤ ⊤)).op ϖ𝒳) ^ N)) =
          X.presheaf.map (homOfLE (le_top : j ⁻¹ᵁ (V x) ≤ ⊤)).op (j.appTop (ϖ𝒳 ^ N)) := by
        have h1 := (ConcreteCategory.congr_hom (j.naturality (homOfLE (hV_le_U x)).op)
          ((𝒳.presheaf.map (homOfLE (le_top : (U x.1).1 ≤ ⊤)).op ϖ𝒳) ^ N)).symm
        dsimp only [Quiver.Hom.unop_op] at h1
        rw [← ConcreteCategory.comp_apply, h1, ConcreteCategory.comp_apply, map_pow,
          ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp,
          show homOfLE (hV_le_U x) ≫ homOfLE (le_top : (U x.1).1 ≤ ⊤) =
            homOfLE (le_top : V x ≤ ⊤) from Subsingleton.elim _ _,
          ← map_pow, hres_ϖ]
      rw [hnat_g, hnat_ϖ] at hres_eq
      exact hres_eq.symm
    choose u_loc hu_loc using hlocal
    have hcompat : ∀ x y : S,
        ℒ₁.obj.presheaf.map (homOfLE (inf_le_left : V x ⊓ V y ≤ V x)).op (u_loc x) =
        ℒ₁.obj.presheaf.map (homOfLE (inf_le_right : V x ⊓ V y ≤ V y)).op (u_loc y) := by
      intro x y
      apply h𝒳.pullbackSections_injective ℒ₁ (V x ⊓ V y)
      rw [← Scheme.Hom.pullbackSections_restrict, ← Scheme.Hom.pullbackSections_restrict,
        hu_loc x, hu_loc y,
        hom_app_naturality ψN ((Opens.map j.base).map (homOfLE inf_le_left)),
        hom_app_naturality ψN ((Opens.map j.base).map (homOfLE inf_le_right)),
        Scheme.Hom.pullbackSections_restrict, Scheme.Hom.pullbackSections_restrict]
      congr 2
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp,
        ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]
      rfl
    obtain ⟨u, hu, -⟩ :=
      TopCat.Sheaf.existsUnique_gluing' (⟨ℒ₁.obj.presheaf, ℒ₁.obj.isSheaf⟩ :
        TopCat.Sheaf AddCommGrpCat 𝒳) (fun x ↦ V x) W
        (fun x ↦ homOfLE (hV_le_W x)) hV_cov.ge u_loc hcompat
    refine ⟨u, ?_⟩
    refine TopCat.Presheaf.IsSheaf.section_ext ((Scheme.Modules.pullback j).obj ℒ₁.obj).isSheaf
      fun z hz ↦ ?_
    have hzW : j z ∈ W := hz
    rw [← hV_cov] at hzW
    obtain ⟨x, hzx⟩ := Opens.mem_iSup.mp hzW
    refine ⟨j ⁻¹ᵁ (V x), Set.preimage_mono (hV_le_W x), hzx, ?_⟩
    have h1 := Scheme.Hom.pullbackSections_restrict j ℒ₁.obj W (homOfLE (hV_le_W x)) u
    have h2 := hom_app_naturality ψN ((Opens.map j.base).map (homOfLE (hV_le_W x)))
      (j.pullbackSections ℒ₂.obj W t)
    have h3 := Scheme.Hom.pullbackSections_restrict j ℒ₂.obj W (homOfLE (hV_le_W x)) t
    change ((Scheme.Modules.pullback j).obj ℒ₁.obj).presheaf.map
        ((Opens.map j.base).map (homOfLE (hV_le_W x))).op (j.pullbackSections ℒ₁.obj W u) =
      ((Scheme.Modules.pullback j).obj ℒ₁.obj).presheaf.map
        ((Opens.map j.base).map (homOfLE (hV_le_W x))).op
        (ψN.app (j ⁻¹ᵁ W) (j.pullbackSections ℒ₂.obj W t))
    rw [h1, hu x, hu_loc x, h2, h3]
  choose φ_fun hφ_spec _ using hgluing
  have hφ_add : ∀ (W : 𝒳.Opens) (t₁ t₂ : Γ(ℒ₂.obj, W)),
      φ_fun W (t₁ + t₂) = φ_fun W t₁ + φ_fun W t₂ := fun W t₁ t₂ ↦ by
    apply h𝒳.pullbackSections_injective ℒ₁ W
    rw [hφ_spec W (t₁ + t₂), map_add, map_add, map_add, ← hφ_spec W t₁, ← hφ_spec W t₂]
  have hφ_smul : ∀ (W : 𝒳.Opens) (r : Γ(𝒳, W)) (t : Γ(ℒ₂.obj, W)),
      φ_fun W (r • t) = r • φ_fun W t := fun W r t ↦ by
    apply h𝒳.pullbackSections_injective ℒ₁ W
    rw [hφ_spec W (r • t), map_smulₛₗ, Scheme.Modules.Hom.app_smul, map_smulₛₗ, ← hφ_spec W t]
  have hφ_nat : ∀ {U V : 𝒳.Opens} (i : V ⟶ U) (t : Γ(ℒ₂.obj, U)),
      ℒ₁.obj.presheaf.map i.op (φ_fun U t) = φ_fun V (ℒ₂.obj.presheaf.map i.op t) :=
    fun {U V} i t ↦ by
      apply h𝒳.pullbackSections_injective ℒ₁ V
      rw [hφ_spec V _, ← Scheme.Hom.pullbackSections_restrict j ℒ₁.obj U i (φ_fun U t),
        hφ_spec U t, hom_app_naturality ψN ((Opens.map j.base).map i),
        Scheme.Hom.pullbackSections_restrict j ℒ₂.obj U i t]
  let φ : ℒ₂.obj ⟶ ℒ₁.obj :=
    ⟨{ app := fun U ↦
         ModuleCat.ofHom (R := 𝒳.ringCatSheaf.obj.obj U)
           { toFun := φ_fun (unop U)
             map_add' := fun t₁ t₂ ↦ hφ_add (unop U) t₁ t₂
             map_smul' := fun r t ↦ by
               simp only [RingHom.id_apply]
               exact hφ_smul (unop U) r t }
       naturality := fun {U V} i ↦ by
         ext t
         exact (hφ_nat i.unop t).symm }⟩
  refine ⟨N, φ, ?_⟩
  apply Scheme.Modules.pullback_hom_ext
  intro U t
  rw [Scheme.Hom.pullbackSections_naturality]
  exact hφ_spec U t

end ClearingDenominators

end AlgebraicGeometry
