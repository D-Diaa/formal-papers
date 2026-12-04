module

public import PaperLib.Analysis.CStarAlgebra.Groupoid.Convolution
public import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Full C⋆-Algebra of a Locally Compact Hausdorff Étale Groupoid

This module constructs the full groupoid C⋆-algebra `CStarAlgebra.GroupoidFullCStar C` (written
$C^*(G)$)
of a locally compact Hausdorff étale topological groupoid $G = \mathrm{Quiver.Total}\ C$ as the
universal enveloping C⋆-algebra of the convolution ⋆-algebra `CStarAlgebra.GroupoidConvolution C`,
establishes its universal property for non-unital ⋆-homomorphisms into arbitrary non-unital
C⋆-algebras, and constructs the canonical contractive diagonal embedding
`CStarAlgebra.GroupoidFullCStar.diagFullHom : C₀(C, ℂ) →⋆ₙₐ[ℂ] GroupoidFullCStar C`.
(Isometry of `diagFullHom` and injectivity of `toFullCStar` are proved in
`PaperLib.Analysis.CStarAlgebra.Groupoid.RegularRep` using the left regular representations.)

## Main declarations

* `CStarAlgebra.GroupoidConvolution.envelopingSeminorm_le_iNorm`,
  `CStarAlgebra.GroupoidConvolution.envelopingSeminorm_le_norm_of_isBisection`,
  `CStarAlgebra.GroupoidConvolution.envelopingSeminorm_diagConvHom_le`,
  `CStarAlgebra.GroupoidConvolution.norm_starHom_le_iNorm`: enveloping-seminorm bounds from
  Renault's
  $I$-norm.
* `CStarAlgebra.GroupoidFullCStar`, `CStarAlgebra.GroupoidFullCStar.toFullCStar`,
  `CStarAlgebra.GroupoidFullCStar.fullCStarLiftEquiv`,
  `CStarAlgebra.GroupoidFullCStar.existsUnique_lift`:
  the full groupoid C⋆-algebra $C^*(G)$ and its universal property.
* `CStarAlgebra.GroupoidFullCStar.extendDiagHom`, `CStarAlgebra.GroupoidFullCStar.diagFullHom`,
  `CStarAlgebra.GroupoidFullCStar.diagFullHom_toZeroAtInfty`,
  `CStarAlgebra.GroupoidFullCStar.norm_diagFullHom_le`: canonical diagonal embedding of
  $C_0(G^{(0)})$.
* `CStarAlgebra.GroupoidFullCStar.discreteBool_fullCStar_witness`: concrete norm-`1` projection
  witness
  showing nontriviality of `GroupoidFullCStar (Discrete Bool)`.
-/

@[expose] public section

open CategoryTheory Filter Set Topology
open scoped CompactlySupported ZeroAtInfty

open TauCeti TopologicalGroupoid

namespace CStarAlgebra

/-! ### Enveloping C⋆-seminorm bounds on `GroupoidConvolution C` -/

namespace GroupoidConvolution

section EnvelopingBounds
variable {C : Type*} [Category C] [IsGroupoid C] [TopologicalSpace C]
  [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C] [T2Space (Quiver.Total C)]
  [LocallyCompactSpace (Quiver.Total C)]

/-- The enveloping C⋆-seminorm on `GroupoidConvolution C` is bounded by `iNorm`. -/
theorem envelopingSeminorm_le_iNorm (f : GroupoidConvolution C) :
    StarAlgebra.envelopingSeminorm (GroupoidConvolution C) f ≤ iNorm f :=
  StarAlgebra.envelopingSeminorm_le_iff.mpr fun p ↦ cstarSeminorm_le_iNorm p f

/-- The enveloping C⋆-seminorm is bounded by the uniform norm on bisection-supported elements. -/
theorem envelopingSeminorm_le_norm_of_isBisection {B : Set (Quiver.Total C)} (hB : IsBisection B)
    {f : GroupoidConvolution C} (hfB : tsupport (f : Quiver.Total C → ℂ) ⊆ B) :
    StarAlgebra.envelopingSeminorm (GroupoidConvolution C) f ≤ ‖f.toZeroAtInfty‖ :=
  StarAlgebra.envelopingSeminorm_le_iff.mpr fun p ↦ cstarSeminorm_le_norm_of_isBisection p hB hfB

/-- The enveloping C⋆-seminorm is contractive on `diagConvHom C`. -/
theorem envelopingSeminorm_diagConvHom_le (h : C_c(C, ℂ)) :
    StarAlgebra.envelopingSeminorm (GroupoidConvolution C) (diagConvHom C h) ≤ ‖h.toZeroAtInfty‖ :=
  StarAlgebra.envelopingSeminorm_le_iff.mpr fun p ↦ cstarSeminorm_diagConvHom_le p h

/-- Every non-unital ⋆-algebra homomorphism out of `GroupoidConvolution C` into a non-unital
C⋆-algebra is bounded by Renault's `I`-norm. -/
theorem norm_starHom_le_iNorm {B F : Type*} [NonUnitalCStarAlgebra B]
    [FunLike F (GroupoidConvolution C) B] [NonUnitalAlgHomClass F ℂ (GroupoidConvolution C) B]
    [StarHomClass F (GroupoidConvolution C) B] (π : F) (f : GroupoidConvolution C) :
    ‖π f‖ ≤ iNorm f := cstarSeminorm_le_iNorm (CStarSeminorm.ofStarHom π) f

/-- Every non-unital ⋆-algebra homomorphism out of `GroupoidConvolution C` into a non-unital
C⋆-algebra is contractive on the diagonal subalgebra `C_c(C, ℂ)`. -/
theorem norm_starHom_diagConvHom_le {B F : Type*} [NonUnitalCStarAlgebra B]
    [FunLike F (GroupoidConvolution C) B] [NonUnitalAlgHomClass F ℂ (GroupoidConvolution C) B]
    [StarHomClass F (GroupoidConvolution C) B] (π : F) (h : C_c(C, ℂ)) :
    ‖π (diagConvHom C h)‖ ≤ ‖h.toZeroAtInfty‖ :=
  cstarSeminorm_diagConvHom_le (CStarSeminorm.ofStarHom π) h

end EnvelopingBounds

end GroupoidConvolution

/-! ### The full groupoid C⋆-algebra `GroupoidFullCStar C` -/

/-- The full groupoid C⋆-algebra `C*(G)` of a locally compact Hausdorff étale topological groupoid
`G = Quiver.Total C`, defined as the universal enveloping C⋆-algebra of `GroupoidConvolution C`. -/
abbrev GroupoidFullCStar (C : Type*) [Category C] [IsGroupoid C] [TopologicalSpace C]
    [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C] [T2Space (Quiver.Total C)]
    [LocallyCompactSpace (Quiver.Total C)] : Type _ :=
  StarAlgebra.EnvelopingCStarAlgebra (GroupoidConvolution C)

namespace GroupoidFullCStar

section UniversalProperty
variable {C : Type*} [Category C] [IsGroupoid C] [TopologicalSpace C]
  [TopologicalSpace (Quiver.Total C)] [IsEtaleGroupoid C] [T2Space (Quiver.Total C)]
  [LocallyCompactSpace (Quiver.Total C)]

variable (C) in
/-- Canonical non-unital ⋆-homomorphism `GroupoidConvolution C →⋆ₙₐ[ℂ] GroupoidFullCStar C`. -/
noncomputable def toFullCStar : GroupoidConvolution C →⋆ₙₐ[ℂ] GroupoidFullCStar C :=
  StarAlgebra.toEnvelopingNonUnital (GroupoidConvolution C)

/-- Definitional unfolding of `toFullCStar`. -/
theorem toFullCStar_def :
    toFullCStar C = StarAlgebra.toEnvelopingNonUnital (GroupoidConvolution C) := rfl

/-- The full C⋆-norm on `GroupoidConvolution C` equals `StarAlgebra.envelopingSeminorm`. -/
@[simp, grind =] theorem norm_toFullCStar (f : GroupoidConvolution C) :
    ‖toFullCStar C f‖ = StarAlgebra.envelopingSeminorm (GroupoidConvolution C) f :=
  StarAlgebra.norm_toEnvelopingNonUnital f

/-- The full C⋆-norm is bounded by Renault's `I`-norm. -/
theorem norm_toFullCStar_le_iNorm (f : GroupoidConvolution C) :
    ‖toFullCStar C f‖ ≤ f.iNorm := by
  rw [norm_toFullCStar]; exact GroupoidConvolution.envelopingSeminorm_le_iNorm f

/-- On bisection-supported functions, the full C⋆-norm is bounded by the uniform norm. -/
theorem norm_toFullCStar_le_norm_of_isBisection {B : Set (Quiver.Total C)} (hB : IsBisection B)
    {f : GroupoidConvolution C} (hfB : tsupport (f : Quiver.Total C → ℂ) ⊆ B) :
    ‖toFullCStar C f‖ ≤ ‖f.toZeroAtInfty‖ := by
  rw [norm_toFullCStar]; exact GroupoidConvolution.envelopingSeminorm_le_norm_of_isBisection hB hfB

/-- The image of `GroupoidConvolution C` is dense in `GroupoidFullCStar C`. -/
theorem denseRange_toFullCStar : DenseRange (toFullCStar C) :=
  StarAlgebra.denseRange_toEnvelopingNonUnital

/-- Non-unital ⋆-homomorphisms out of `GroupoidFullCStar C` are determined on
`GroupoidConvolution C`. -/
@[ext] theorem hom_ext {B : Type*} [NonUnitalCStarAlgebra B]
    {Φ Ψ : GroupoidFullCStar C →⋆ₙₐ[ℂ] B}
    (h : Φ.comp (toFullCStar C) = Ψ.comp (toFullCStar C)) : Φ = Ψ :=
  StarAlgebra.envelopingNonUnital_hom_ext h

/-- **Universal property of `GroupoidFullCStar C`**: precomposition with `toFullCStar C` gives an
equivalence `(GroupoidFullCStar C →⋆ₙₐ[ℂ] B) ≃ (GroupoidConvolution C →⋆ₙₐ[ℂ] B)` for every
non-unital C⋆-algebra `B`. -/
noncomputable def fullCStarLiftEquiv {B : Type*} [NonUnitalCStarAlgebra B] :
    (GroupoidFullCStar C →⋆ₙₐ[ℂ] B) ≃ (GroupoidConvolution C →⋆ₙₐ[ℂ] B) :=
  StarAlgebra.envelopingNonUnitalLiftEquiv

@[simp, grind =] theorem fullCStarLiftEquiv_apply {B : Type*} [NonUnitalCStarAlgebra B]
    (Φ : GroupoidFullCStar C →⋆ₙₐ[ℂ] B) (f : GroupoidConvolution C) :
    fullCStarLiftEquiv Φ f = Φ (toFullCStar C f) := rfl

@[simp, grind =] theorem fullCStarLiftEquiv_symm_apply {B : Type*} [NonUnitalCStarAlgebra B]
    (π : GroupoidConvolution C →⋆ₙₐ[ℂ] B) (f : GroupoidConvolution C) :
    fullCStarLiftEquiv.symm π (toFullCStar C f) = π f :=
  StarAlgebra.envelopingNonUnitalLiftEquiv_symm_apply π f

@[simp] theorem fullCStarLiftEquiv_symm_comp {B : Type*} [NonUnitalCStarAlgebra B]
    (π : GroupoidConvolution C →⋆ₙₐ[ℂ] B) :
    (fullCStarLiftEquiv.symm π).comp (toFullCStar C) = π :=
  StarAlgebra.envelopingNonUnitalLiftEquiv_symm_comp π

/-- Every non-unital ⋆-homomorphism `π : GroupoidConvolution C →⋆ₙₐ[ℂ] B` into a non-unital
C⋆-algebra extends uniquely to `GroupoidFullCStar C →⋆ₙₐ[ℂ] B`. -/
theorem existsUnique_lift {B : Type*} [NonUnitalCStarAlgebra B]
    (π : GroupoidConvolution C →⋆ₙₐ[ℂ] B) :
    ∃! Φ : GroupoidFullCStar C →⋆ₙₐ[ℂ] B, Φ.comp (toFullCStar C) = π :=
  ⟨fullCStarLiftEquiv.symm π, fullCStarLiftEquiv_symm_comp π,
    fun _ h ↦ hom_ext (h.trans (fullCStarLiftEquiv_symm_comp π).symm)⟩

/-! ### Canonical diagonal embedding `C₀(C, ℂ) →⋆ₙₐ[ℂ] GroupoidFullCStar C` -/

/-- The underlying continuous linear extension `C₀(C, ℂ) →L[ℂ] B` of `π ∘ diagConvHom C`. -/
noncomputable def extendDiagCLM {B : Type*} [NonUnitalCStarAlgebra B]
    (π : GroupoidConvolution C →⋆ₙₐ[ℂ] B) : C₀(C, ℂ) →L[ℂ] B :=
  LinearMap.extendOfNorm
    ({ toFun := fun h : C_c(C, ℂ) ↦ π (GroupoidConvolution.diagConvHom C h)
       map_add' := fun h₁ h₂ ↦ by rw [map_add, map_add]
       map_smul' := fun c h ↦ by simp only [map_smul, RingHom.id_apply] } : C_c(C, ℂ) →ₗ[ℂ] B)
    (CompactlySupportedContinuousMap.toZeroAtInftyLinearMap C ℂ ℂ)

private theorem denseRange_toZeroAtInfty_obj :
    DenseRange (CompactlySupportedContinuousMap.toZeroAtInftyLinearMap C ℂ ℂ) :=
  have := t2Space_of_isTopologicalGroupoid (C := C)
  have := locallyCompactSpace_of_isEtaleGroupoid (C := C)
  CompactlySupportedContinuousMap.denseRange_toZeroAtInfty

theorem extendDiagCLM_toZeroAtInfty {B : Type*} [NonUnitalCStarAlgebra B]
    (π : GroupoidConvolution C →⋆ₙₐ[ℂ] B) (h : C_c(C, ℂ)) :
    extendDiagCLM π h.toZeroAtInfty = π (GroupoidConvolution.diagConvHom C h) :=
  LinearMap.extendOfNorm_eq denseRange_toZeroAtInfty_obj
    ⟨1, fun g ↦ by
      change ‖π (GroupoidConvolution.diagConvHom C g)‖ ≤ 1 * ‖g.toZeroAtInfty‖
      rw [one_mul]; exact GroupoidConvolution.norm_starHom_diagConvHom_le π g⟩ h

theorem norm_extendDiagCLM_le {B : Type*} [NonUnitalCStarAlgebra B]
    (π : GroupoidConvolution C →⋆ₙₐ[ℂ] B) (h : C₀(C, ℂ)) :
    ‖extendDiagCLM π h‖ ≤ ‖h‖ :=
  (LinearMap.norm_extendOfNorm_apply_le denseRange_toZeroAtInfty_obj 1
    (fun g ↦ by
      change ‖π (GroupoidConvolution.diagConvHom C g)‖ ≤ 1 * ‖g.toZeroAtInfty‖
      rw [one_mul]; exact GroupoidConvolution.norm_starHom_diagConvHom_le π g) h).trans_eq
    (one_mul ‖h‖)

/-- Canonical extension of the diagonal restriction `π ∘ diagConvHom C` of any non-unital
⋆-homomorphism `π : GroupoidConvolution C →⋆ₙₐ[ℂ] B` to a continuous contractive non-unital
⋆-algebra homomorphism `C₀(C, ℂ) →⋆ₙₐ[ℂ] B`. -/
noncomputable def extendDiagHom {B : Type*} [NonUnitalCStarAlgebra B]
    (π : GroupoidConvolution C →⋆ₙₐ[ℂ] B) : C₀(C, ℂ) →⋆ₙₐ[ℂ] B where
  toFun := extendDiagCLM π
  map_smul' c h := (extendDiagCLM π).map_smul c h
  map_zero' := (extendDiagCLM π).map_zero
  map_add' h₁ h₂ := (extendDiagCLM π).map_add h₁ h₂
  map_mul' h₁ h₂ := by
    have hdense := denseRange_toZeroAtInfty_obj (C := C)
    refine hdense.induction_on h₁
      (isClosed_eq ((extendDiagCLM π).continuous.comp (continuous_id.mul continuous_const))
        ((extendDiagCLM π).continuous.mul continuous_const)) fun g₁ ↦ ?_
    refine hdense.induction_on h₂
      (isClosed_eq ((extendDiagCLM π).continuous.comp (continuous_const.mul continuous_id))
        (continuous_const.mul (extendDiagCLM π).continuous)) fun g₂ ↦ ?_
    change extendDiagCLM π (g₁.toZeroAtInfty * g₂.toZeroAtInfty) =
      extendDiagCLM π g₁.toZeroAtInfty * extendDiagCLM π g₂.toZeroAtInfty
    rw [← CompactlySupportedContinuousMap.toZeroAtInfty_mul,
      extendDiagCLM_toZeroAtInfty, extendDiagCLM_toZeroAtInfty, extendDiagCLM_toZeroAtInfty,
      map_mul, map_mul]
  map_star' h := by
    refine (denseRange_toZeroAtInfty_obj (C := C)).induction_on h
      (isClosed_eq ((extendDiagCLM π).continuous.comp continuous_star)
        (continuous_star.comp (extendDiagCLM π).continuous)) fun g ↦ ?_
    change extendDiagCLM π (star g.toZeroAtInfty) = star (extendDiagCLM π g.toZeroAtInfty)
    rw [← CompactlySupportedContinuousMap.toZeroAtInfty_star,
      extendDiagCLM_toZeroAtInfty, extendDiagCLM_toZeroAtInfty,
      StarHomClass.map_star, StarHomClass.map_star]

@[simp, grind =] theorem extendDiagHom_toZeroAtInfty {B : Type*} [NonUnitalCStarAlgebra B]
    (π : GroupoidConvolution C →⋆ₙₐ[ℂ] B) (h : C_c(C, ℂ)) :
    extendDiagHom π h.toZeroAtInfty = π (GroupoidConvolution.diagConvHom C h) :=
  extendDiagCLM_toZeroAtInfty π h

theorem norm_extendDiagHom_le {B : Type*} [NonUnitalCStarAlgebra B]
    (π : GroupoidConvolution C →⋆ₙₐ[ℂ] B) (h : C₀(C, ℂ)) : ‖extendDiagHom π h‖ ≤ ‖h‖ :=
  norm_extendDiagCLM_le π h

theorem continuous_extendDiagHom {B : Type*} [NonUnitalCStarAlgebra B]
    (π : GroupoidConvolution C →⋆ₙₐ[ℂ] B) : Continuous (extendDiagHom π) :=
  (extendDiagCLM π).continuous

/-- Uniqueness of continuous extension of `π ∘ diagConvHom C` to `C₀(C, ℂ)`. -/
theorem extendDiagHom_unique {B : Type*} [NonUnitalCStarAlgebra B]
    (π : GroupoidConvolution C →⋆ₙₐ[ℂ] B) (ψ : C₀(C, ℂ) →⋆ₙₐ[ℂ] B) (hψ : Continuous ψ)
    (heq : ∀ h : C_c(C, ℂ), ψ h.toZeroAtInfty = π (GroupoidConvolution.diagConvHom C h)) :
    ψ = extendDiagHom π := by
  ext h
  exact (denseRange_toZeroAtInfty_obj (C := C)).induction_on h
    (isClosed_eq hψ (continuous_extendDiagHom π)) fun g ↦ by
      change ψ g.toZeroAtInfty = extendDiagHom π g.toZeroAtInfty
      rw [extendDiagHom_toZeroAtInfty]; exact heq g

variable (C) in
/-- Canonical diagonal non-unital ⋆-algebra homomorphism `C₀(C, ℂ) →⋆ₙₐ[ℂ] GroupoidFullCStar C`
extending `toFullCStar C ∘ diagConvHom C` from `C_c(C, ℂ)` to `C₀(C, ℂ)`. -/
noncomputable def diagFullHom : C₀(C, ℂ) →⋆ₙₐ[ℂ] GroupoidFullCStar C :=
  extendDiagHom (toFullCStar C)

/-- Definitional unfolding of `diagFullHom`. -/
theorem diagFullHom_def : diagFullHom C = extendDiagHom (toFullCStar C) := rfl

@[simp, grind =] theorem diagFullHom_toZeroAtInfty (h : C_c(C, ℂ)) :
    diagFullHom C h.toZeroAtInfty = toFullCStar C (GroupoidConvolution.diagConvHom C h) :=
  extendDiagHom_toZeroAtInfty (toFullCStar C) h

theorem norm_diagFullHom_le (h : C₀(C, ℂ)) : ‖diagFullHom C h‖ ≤ ‖h‖ :=
  norm_extendDiagHom_le (toFullCStar C) h

theorem continuous_diagFullHom : Continuous (diagFullHom C) :=
  continuous_extendDiagHom (toFullCStar C)

/-- Postcomposing `diagFullHom C` with any non-unital ⋆-homomorphism `Φ : C*(G) →⋆ₙₐ[ℂ] B` yields
the canonical diagonal extension of `Φ ∘ toFullCStar C`. -/
theorem comp_diagFullHom {B : Type*} [NonUnitalCStarAlgebra B]
    (Φ : GroupoidFullCStar C →⋆ₙₐ[ℂ] B) :
    Φ.comp (diagFullHom C) = extendDiagHom (Φ.comp (toFullCStar C)) :=
  extendDiagHom_unique (Φ.comp (toFullCStar C)) (Φ.comp (diagFullHom C))
    ((StarAlgebra.continuous_starHom Φ).comp continuous_diagFullHom) fun h ↦ by
      simp [diagFullHom_toZeroAtInfty]

end UniversalProperty

/-! ### Concrete non-vacuity witness on `Discrete Bool` -/

section Witness

/-- Concrete non-vacuity witness on `Discrete Bool`: the image of `discreteBoolTrueIndicator` in
`GroupoidFullCStar (Discrete Bool)` is a self-adjoint projection of norm `1`, so
`GroupoidFullCStar (Discrete Bool)` is nontrivial. -/
theorem discreteBool_fullCStar_witness :
    let _ := (UnitGroupoid.arrowHomeomorph Bool).isEmbedding.t2Space
    let _ := (UnitGroupoid.arrowHomeomorph Bool).symm.compactSpace
    let p := toFullCStar (Discrete Bool) GroupoidConvolution.discreteBoolTrueIndicator
    star p = p ∧ p * p = p ∧ ‖p‖ = 1 ∧ Nontrivial (GroupoidFullCStar (Discrete Bool)) := by
  let _ := (UnitGroupoid.arrowHomeomorph Bool).isEmbedding.t2Space
  let _ := (UnitGroupoid.arrowHomeomorph Bool).symm.compactSpace
  obtain ⟨hmul, hstar, hidem, hiNorm⟩ := GroupoidConvolution.discreteBool_convolution_witness
  let u : Quiver.Total (Discrete Bool) := ⟨Discrete.mk true, Discrete.mk true, 𝟙 _⟩
  let ev : GroupoidConvolution (Discrete Bool) →⋆ₙₐ[ℂ] ℂ :=
    { toFun := fun f ↦ f u
      map_smul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      map_mul' := fun f g ↦ hmul f g true
      map_star' := fun f ↦ by simp [u, GroupoidConvolution.star_apply] }
  let p := toFullCStar (Discrete Bool) GroupoidConvolution.discreteBoolTrueIndicator
  have hnorm : ‖p‖ = 1 := le_antisymm
    ((norm_toFullCStar_le_iNorm _).trans_eq hiNorm)
    (by
      have h1 : ‖ev GroupoidConvolution.discreteBoolTrueIndicator‖ ≤ ‖p‖ := by
        simpa only [p, norm_toFullCStar] using
          StarAlgebra.norm_starHom_le_envelopingSeminorm ev
            GroupoidConvolution.discreteBoolTrueIndicator
      have hev : ev GroupoidConvolution.discreteBoolTrueIndicator = 1 := by
        change (if true then (1 : ℂ) else 0) = 1; simp
      rw [hev, norm_one] at h1; exact h1)
  refine ⟨by rw [← StarHomClass.map_star, hstar], by rw [← map_mul, hidem], hnorm,
    ⟨⟨p, 0, fun h0 ↦ by simp [h0] at hnorm⟩⟩⟩

end Witness

end GroupoidFullCStar

end CStarAlgebra
