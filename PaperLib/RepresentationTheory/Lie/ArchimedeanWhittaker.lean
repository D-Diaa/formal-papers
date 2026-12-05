module

public import PaperLib.Geometry.Lie.BorelIwasawa.Basic
public import PaperLib.Geometry.Lie.MatrixLieGroup.Basic
public import Mathlib.Algebra.Lie.UniversalEnveloping
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.RepresentationTheory.Basic
public import TauCeti.Algebra.Lie.Matrix.Single
public import TauCeti.Geometry.Lie.Adjoint.Units.Basic
public import TauCeti.Geometry.Lie.EnvelopingAlgebra.Basic
public import TauCeti.Geometry.Lie.Exponential.Derivative.Basic
public import TauCeti.Geometry.Lie.Exponential.Units.Compatibility
public import TauCeti.Geometry.Lie.Iwasawa
public import TauCeti.Geometry.Manifold.Algebra.ComplexSmoothFunctions
public import TauCeti.Geometry.Manifold.Instances.GeneralLinearGroup
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Positive
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Basic

import TauCeti.Algebra.Lie.UniversalEnveloping.Basic

/-!
# Archimedean Whittaker Functions, Iwasawa Coordinates, and Enveloping Actions on GL(n, R)

Foundational structures for Archimedean Whittaker functions on `GL (Fin n) ℝ` for arbitrary
`n : ℕ`, strictly under standard Lean axioms and reusing the canonical `PaperLib` and
`TauCeti` right-orthogonal Iwasawa decomposition, Lie-group exponential compatibility, and
enveloping-algebra actions:

1. **Subgroup identifications & NAK Iwasawa homeomorphism**:
   `PaperLib.Matrix.orthogonalMatrixSubgroup`, `Matrix.GL.orthogonalEquivUnitary`,
   `Matrix.GL.iwasawaNAKHomeomorph`, unique decomposition `g = n * a * k`, projections
   `iwasawaN`, `iwasawaA`, `iwasawaK`, and smoothness `contMDiff_iwasawaN`.
2. **Smooth functions, right translation & enveloping algebra**: `SmoothFun n`,
   `rightTranslateRep`, directional derivative `rightLieDeriv`, `rightLieOp`, complexified action
   `complexLieOp`, and universal enveloping action `rightUEAAction` commuting with left
   translations.
3. **Unipotent characters, smooth Whittaker space, moderate growth & scaling shift**:
   `unipotentChar`, `unipotentCharHom`, `IsWhittakerEquivariant`, `whittakerSmoothSubmodule`,
   `HasModerateGrowth`, and diagonal scaling isomorphism `whittakerScaleEquiv`.

## Relation to `PaperLib.Geometry.Lie.BorelIwasawa.DiffOp`

`SmoothFun n` packages complex-valued functions satisfying `SmoothOnGL` (`smoothOnGL_iff_contMDiff`)
as `ContMDiffMap` elements. On `SmoothFun n`, `rightLieDeriv` / `rightLieOp` differentiates along
the exponential curve `g * expGL (t • X)` (via `TauCeti.leftInvariantDerivationToEnd`) and lifts
to `UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ)` (`rightUEAAction`), whereas
`PaperLib.Geometry.Lie.BorelIwasawa.DiffOp` differentiates `GL (Fin n) ℝ → ℂ` along `1 + t • X`
(`matDiffOp`) and lifts to `FreeAlgebra ℂ (Matrix (Fin n) (Fin n) ℝ)` (`diffAlgEval`).

See `PaperLib.RepresentationTheory.Lie.ArchimedeanWhittakerModules` for radial derivatives,
`K`-finiteness, `(𝔤_ℂ, K)`-module homomorphisms, and `ArchimedeanWhittakerSpace`.

## Source correspondence
- `sec:archimedean-whittaker` (`ArchimedeanWhittaker.tex`).
-/

public section

noncomputable section

open Matrix PaperLib.Matrix Manifold
open scoped ContDiff Manifold Matrix.Norms.Operator

/-! ### 1. Orthogonal-Unitary Identification and NAK Iwasawa Homeomorphism -/

namespace Matrix

/-- On real matrices, `PaperLib.Matrix.orthogonalMatrixSubgroup ι` equals
`unitarySubgroup (GL ι ℝ)`. -/
theorem orthogonalMatrixSubgroup_eq_unitarySubgroup (ι : Type*) [Fintype ι] [DecidableEq ι] :
    PaperLib.Matrix.orthogonalMatrixSubgroup ι = unitarySubgroup (GL ι ℝ) := by
  ext g
  rw [PaperLib.Matrix.mem_orthogonalMatrixSubgroup_iff, TauCeti.mem_unitarySubgroup_GL_iff]
  exact ⟨mul_eq_one_comm.mp, mul_eq_one_comm.mp⟩

end Matrix

namespace Matrix.GL

variable {n : ℕ}

/-- Multiplicative isomorphism identifying `PaperLib.Matrix.orthogonalMatrixSubgroup ι` with
`unitarySubgroup (GL ι ℝ)`. -/
def orthogonalEquivUnitary (ι : Type*) [Fintype ι] [DecidableEq ι] :
    PaperLib.Matrix.orthogonalMatrixSubgroup ι ≃* unitarySubgroup (GL ι ℝ) :=
  MulEquiv.subgroupCongr (Matrix.orthogonalMatrixSubgroup_eq_unitarySubgroup ι)

/-- Definitional unfolding of `Matrix.GL.orthogonalEquivUnitary`. -/
theorem orthogonalEquivUnitary_def (ι : Type*) [Fintype ι] [DecidableEq ι] :
    orthogonalEquivUnitary ι =
      MulEquiv.subgroupCongr (Matrix.orthogonalMatrixSubgroup_eq_unitarySubgroup ι) := by
  rw [orthogonalEquivUnitary]

/-- Coercion to `GL ι ℝ` of `orthogonalEquivUnitary ι k`. -/
@[simp] theorem coe_orthogonalEquivUnitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : PaperLib.Matrix.orthogonalMatrixSubgroup ι) :
    ((orthogonalEquivUnitary ι k : unitarySubgroup (GL ι ℝ)) : GL ι ℝ) = k := by
  rw [orthogonalEquivUnitary]; rfl

/-- Coercion to `GL ι ℝ` of `(orthogonalEquivUnitary ι).symm k`. -/
@[simp] theorem coe_orthogonalEquivUnitary_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : unitarySubgroup (GL ι ℝ)) :
    (((orthogonalEquivUnitary ι).symm k : PaperLib.Matrix.orthogonalMatrixSubgroup ι) :
      GL ι ℝ) = k := by rw [orthogonalEquivUnitary]; rfl

private def orthogonalHomeomorphUnitary (ι : Type*) [Fintype ι] [DecidableEq ι] :
    PaperLib.Matrix.orthogonalMatrixSubgroup ι ≃ₜ unitarySubgroup (GL ι ℝ) where
  toEquiv := (orthogonalEquivUnitary ι).toEquiv
  continuous_toFun := continuous_induced_dom.subtype_mk _
  continuous_invFun := continuous_induced_dom.subtype_mk _

/-- The `$NAK$` Iwasawa homeomorphism on `GL (Fin n) ℝ`, mapping `N × A × K` homeomorphically
onto `GL (Fin n) ℝ` via `(x, y, k) ↦ x * y * k`. -/
def iwasawaNAKHomeomorph (n : ℕ) :
    TauCeti.upperUnitriangularGroup (Fin n) ℝ × TauCeti.posDiagonalSubgroup (Fin n) ℝ ×
        PaperLib.Matrix.orthogonalMatrixSubgroup (Fin n) ≃ₜ GL (Fin n) ℝ :=
  ((Homeomorph.refl _).prodCongr
    ((Homeomorph.refl _).prodCongr (orthogonalHomeomorphUnitary (Fin n)))).trans
    (PaperLib.Matrix.GeneralLinearGroup.rightIwasawaDiffeomorph n).toHomeomorph

/-- Evaluation of `iwasawaNAKHomeomorph n` as a product `x * a * k` in `GL (Fin n) ℝ`. -/
@[simp] theorem iwasawaNAKHomeomorph_apply
    (x : TauCeti.upperUnitriangularGroup (Fin n) ℝ × TauCeti.posDiagonalSubgroup (Fin n) ℝ ×
      PaperLib.Matrix.orthogonalMatrixSubgroup (Fin n)) :
    iwasawaNAKHomeomorph n x =
      (x.1 : GL (Fin n) ℝ) * (x.2.1 : GL (Fin n) ℝ) * (x.2.2 : GL (Fin n) ℝ) := by
  rw [iwasawaNAKHomeomorph]
  change (PaperLib.Matrix.GeneralLinearGroup.rightIwasawaDiffeomorph n)
      (x.1, x.2.1, orthogonalEquivUnitary (Fin n) x.2.2) = _
  rw [PaperLib.Matrix.GeneralLinearGroup.rightIwasawaDiffeomorph_apply, coe_orthogonalEquivUnitary]

/-- Every element of `GL (Fin n) ℝ` factors uniquely as `n * a * k`. -/
theorem existsUnique_iwasawaNAK (g : GL (Fin n) ℝ) :
    ∃! x : TauCeti.upperUnitriangularGroup (Fin n) ℝ × TauCeti.posDiagonalSubgroup (Fin n) ℝ ×
        PaperLib.Matrix.orthogonalMatrixSubgroup (Fin n),
      (x.1 : GL (Fin n) ℝ) * (x.2.1 : GL (Fin n) ℝ) * (x.2.2 : GL (Fin n) ℝ) = g := by
  obtain ⟨y, hy, huniq⟩ := PaperLib.Matrix.GeneralLinearGroup.existsUnique_rightIwasawa g
  refine ⟨(y.1, y.2.1, (orthogonalEquivUnitary (Fin n)).symm y.2.2), ?_, ?_⟩
  · simpa only [coe_orthogonalEquivUnitary_symm] using hy
  · intro x hx
    have hxy := huniq (x.1, x.2.1, orthogonalEquivUnitary (Fin n) x.2.2) (by
      simpa only [coe_orthogonalEquivUnitary] using hx)
    have h1 := congrArg Prod.fst hxy
    have h2 := congrArg (fun p ↦ p.2.1) hxy
    have h3 := congrArg (fun p ↦ (orthogonalEquivUnitary (Fin n)).symm p.2.2) hxy
    simp only [MulEquiv.symm_apply_apply] at h3
    exact Prod.ext h1 (Prod.ext h2 h3)

/-- The upper-unitriangular `N`-factor of `g : GL (Fin n) ℝ` in its `NAK` decomposition. -/
def iwasawaN (g : GL (Fin n) ℝ) : TauCeti.upperUnitriangularGroup (Fin n) ℝ :=
  ((iwasawaNAKHomeomorph n).symm g).1

/-- The positive-diagonal `A`-factor of `g : GL (Fin n) ℝ` in its `NAK` decomposition. -/
def iwasawaA (g : GL (Fin n) ℝ) : TauCeti.posDiagonalSubgroup (Fin n) ℝ :=
  ((iwasawaNAKHomeomorph n).symm g).2.1

/-- The orthogonal `K`-factor of `g : GL (Fin n) ℝ` in its `NAK` decomposition. -/
def iwasawaK (g : GL (Fin n) ℝ) : PaperLib.Matrix.orthogonalMatrixSubgroup (Fin n) :=
  ((iwasawaNAKHomeomorph n).symm g).2.2

/-- Definitional unfolding of `Matrix.GL.iwasawaN`. -/
theorem iwasawaN_def (g : GL (Fin n) ℝ) :
    iwasawaN g = ((iwasawaNAKHomeomorph n).symm g).1 := by rw [iwasawaN]

/-- Definitional unfolding of `Matrix.GL.iwasawaA`. -/
theorem iwasawaA_def (g : GL (Fin n) ℝ) :
    iwasawaA g = ((iwasawaNAKHomeomorph n).symm g).2.1 := by rw [iwasawaA]

/-- Definitional unfolding of `Matrix.GL.iwasawaK`. -/
theorem iwasawaK_def (g : GL (Fin n) ℝ) :
    iwasawaK g = ((iwasawaNAKHomeomorph n).symm g).2.2 := by rw [iwasawaK]

/-- Reconstruction of `g` from its `NAK` Iwasawa factors `iwasawaN g * iwasawaA g * iwasawaK g`. -/
@[simp] theorem iwasawaN_mul_iwasawaA_mul_iwasawaK (g : GL (Fin n) ℝ) :
    (iwasawaN g : GL (Fin n) ℝ) * (iwasawaA g : GL (Fin n) ℝ) * (iwasawaK g : GL (Fin n) ℝ) =
      g := by
  rw [iwasawaN_def, iwasawaA_def, iwasawaK_def, ← iwasawaNAKHomeomorph_apply]
  exact (iwasawaNAKHomeomorph n).apply_symm_apply g

/-- Continuity of the `N`-factor projection `iwasawaN` on `GL (Fin n) ℝ`. -/
@[fun_prop] theorem continuous_iwasawaN (n : ℕ) :
    Continuous (iwasawaN : GL (Fin n) ℝ → TauCeti.upperUnitriangularGroup (Fin n) ℝ) :=
  continuous_fst.comp (iwasawaNAKHomeomorph n).continuous_invFun

/-- Continuity of the `A`-factor projection `iwasawaA` on `GL (Fin n) ℝ`. -/
@[fun_prop] theorem continuous_iwasawaA (n : ℕ) :
    Continuous (iwasawaA : GL (Fin n) ℝ → TauCeti.posDiagonalSubgroup (Fin n) ℝ) :=
  continuous_fst.comp (continuous_snd.comp (iwasawaNAKHomeomorph n).continuous_invFun)

/-- Continuity of the `K`-factor projection `iwasawaK` on `GL (Fin n) ℝ`. -/
@[fun_prop] theorem continuous_iwasawaK (n : ℕ) :
    Continuous (iwasawaK : GL (Fin n) ℝ → PaperLib.Matrix.orthogonalMatrixSubgroup (Fin n)) :=
  continuous_snd.comp (continuous_snd.comp (iwasawaNAKHomeomorph n).continuous_invFun)

/-- Characterization of `(iwasawaNAKHomeomorph n).symm g` as the unique triple multiplying to
`g`. -/
theorem iwasawaNAKHomeomorph_symm_eq_iff {g : GL (Fin n) ℝ}
    {x : TauCeti.upperUnitriangularGroup (Fin n) ℝ}
    {a : TauCeti.posDiagonalSubgroup (Fin n) ℝ}
    {k : PaperLib.Matrix.orthogonalMatrixSubgroup (Fin n)} :
    (iwasawaNAKHomeomorph n).symm g = (x, a, k) ↔
      (x : GL (Fin n) ℝ) * (a : GL (Fin n) ℝ) * (k : GL (Fin n) ℝ) = g := by
  rw [(iwasawaNAKHomeomorph n).symm_apply_eq, iwasawaNAKHomeomorph_apply, eq_comm]

private lemma iwasawaNAKHomeomorph_symm_mul_left_unipotent
    (x : TauCeti.upperUnitriangularGroup (Fin n) ℝ) (g : GL (Fin n) ℝ) :
    (iwasawaNAKHomeomorph n).symm ((x : GL (Fin n) ℝ) * g) =
      (x * iwasawaN g, iwasawaA g, iwasawaK g) := by
  rw [iwasawaNAKHomeomorph_symm_eq_iff]; simp only [Subgroup.coe_mul, mul_assoc]
  rw [← mul_assoc (iwasawaN g : GL (Fin n) ℝ), iwasawaN_mul_iwasawaA_mul_iwasawaK]

/-- Left multiplication by `x ∈ N` shifts `iwasawaN` on the left by `x`. -/
@[simp] theorem iwasawaN_mul_left_unipotent (x : TauCeti.upperUnitriangularGroup (Fin n) ℝ)
    (g : GL (Fin n) ℝ) : iwasawaN ((x : GL (Fin n) ℝ) * g) = x * iwasawaN g := by
  rw [iwasawaN_def, iwasawaNAKHomeomorph_symm_mul_left_unipotent]

/-- Left multiplication by `x ∈ N` preserves `iwasawaA`. -/
@[simp] theorem iwasawaA_mul_left_unipotent (x : TauCeti.upperUnitriangularGroup (Fin n) ℝ)
    (g : GL (Fin n) ℝ) : iwasawaA ((x : GL (Fin n) ℝ) * g) = iwasawaA g := by
  rw [iwasawaA_def, iwasawaNAKHomeomorph_symm_mul_left_unipotent]

/-- Left multiplication by `x ∈ N` preserves `iwasawaK`. -/
@[simp] theorem iwasawaK_mul_left_unipotent (x : TauCeti.upperUnitriangularGroup (Fin n) ℝ)
    (g : GL (Fin n) ℝ) : iwasawaK ((x : GL (Fin n) ℝ) * g) = iwasawaK g := by
  rw [iwasawaK_def, iwasawaNAKHomeomorph_symm_mul_left_unipotent]

private lemma iwasawaNAKHomeomorph_symm_mul_right_orthogonal (g : GL (Fin n) ℝ)
    (k : PaperLib.Matrix.orthogonalMatrixSubgroup (Fin n)) :
    (iwasawaNAKHomeomorph n).symm (g * (k : GL (Fin n) ℝ)) =
      (iwasawaN g, iwasawaA g, iwasawaK g * k) := by
  rw [iwasawaNAKHomeomorph_symm_eq_iff]
  simp only [Subgroup.coe_mul, ← mul_assoc, iwasawaN_mul_iwasawaA_mul_iwasawaK]

/-- Right multiplication by `k ∈ O(n)` preserves `iwasawaN`. -/
@[simp] theorem iwasawaN_mul_right_orthogonal (g : GL (Fin n) ℝ)
    (k : PaperLib.Matrix.orthogonalMatrixSubgroup (Fin n)) :
    iwasawaN (g * (k : GL (Fin n) ℝ)) = iwasawaN g := by
  rw [iwasawaN_def, iwasawaNAKHomeomorph_symm_mul_right_orthogonal]

/-- Right multiplication by `k ∈ O(n)` preserves `iwasawaA`. -/
@[simp] theorem iwasawaA_mul_right_orthogonal (g : GL (Fin n) ℝ)
    (k : PaperLib.Matrix.orthogonalMatrixSubgroup (Fin n)) :
    iwasawaA (g * (k : GL (Fin n) ℝ)) = iwasawaA g := by
  rw [iwasawaA_def, iwasawaNAKHomeomorph_symm_mul_right_orthogonal]

/-- Right multiplication by `k ∈ O(n)` multiplies `iwasawaK` on the right by `k`. -/
@[simp] theorem iwasawaK_mul_right_orthogonal (g : GL (Fin n) ℝ)
    (k : PaperLib.Matrix.orthogonalMatrixSubgroup (Fin n)) :
    iwasawaK (g * (k : GL (Fin n) ℝ)) = iwasawaK g * k := by
  rw [iwasawaK_def, iwasawaNAKHomeomorph_symm_mul_right_orthogonal]

/-- The `N`-factor of the identity matrix is `1`. -/
@[simp] theorem iwasawaN_one (n : ℕ) : iwasawaN (1 : GL (Fin n) ℝ) = 1 := by
  rw [iwasawaN_def, show (iwasawaNAKHomeomorph n).symm 1 = (1, 1, 1) from
    iwasawaNAKHomeomorph_symm_eq_iff.mpr (by simp)]

section

attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup
attribute [local instance] Matrix.linftyOpTopologicalSpace

/-- The map `g ↦ (iwasawaN g : GL (Fin n) ℝ)` is smooth on `GL (Fin n) ℝ`. -/
theorem contMDiff_iwasawaN (n : ℕ) :
    ContMDiff 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) ∞
      (fun g : GL (Fin n) ℝ ↦ (iwasawaN g : GL (Fin n) ℝ)) := by
  have hu := (TauCeti.Lie.upperUnitriangularEmbeddedLieSubgroupData
    (n := Fin n) (𝕜 := ℝ)).contMDiff_subtypeVal
  refine (hu.comp (contMDiff_fst.comp
    (PaperLib.Matrix.GeneralLinearGroup.rightIwasawaDiffeomorph n).symm.contMDiff)).congr fun g ↦ ?_
  rw [iwasawaN_def, iwasawaNAKHomeomorph]
  rfl


/-! ### 2. Smooth Function Space, Right Translation, and Enveloping Algebra Action -/

/-- Smooth complex-valued functions on `GL (Fin n) ℝ`. -/
abbrev SmoothFun (n : ℕ) := C^∞⟮𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ), GL (Fin n) ℝ; 𝓘(ℝ, ℂ), ℂ⟯

/-- Right translation by `g₀ : GL (Fin n) ℝ` on `SmoothFun n`, sending `f` to `g ↦ f (g * g₀)`. -/
def rightTranslate (g₀ : GL (Fin n) ℝ) : SmoothFun n →ₐ[ℂ] SmoothFun n :=
  ContMDiffMap.compRightComplexAlgHom (smoothRightMul 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) g₀)

/-- Definitional unfolding of `Matrix.GL.rightTranslate`. -/
theorem rightTranslate_def (g₀ : GL (Fin n) ℝ) : rightTranslate g₀ =
    ContMDiffMap.compRightComplexAlgHom
      (smoothRightMul 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) g₀) := by rw [rightTranslate]

/-- Pointwise evaluation of `rightTranslate g₀ f`. -/
@[simp] theorem rightTranslate_apply (g₀ : GL (Fin n) ℝ) (f : SmoothFun n) (g : GL (Fin n) ℝ) :
    rightTranslate g₀ f g = f (g * g₀) := by
  rw [rightTranslate_def, ContMDiffMap.compRightComplexAlgHom_apply]; rfl

/-- Right translation by `1` is the identity on `SmoothFun n`. -/
@[simp] theorem rightTranslate_one (f : SmoothFun n) :
    rightTranslate (1 : GL (Fin n) ℝ) f = f := by ext; simp

/-- Composition law for right translation: `R_{g₁ * g₂} = R_{g₁} ∘ R_{g₂}`. -/
theorem rightTranslate_mul (g₁ g₂ : GL (Fin n) ℝ) (f : SmoothFun n) :
    rightTranslate (g₁ * g₂) f = rightTranslate g₁ (rightTranslate g₂ f) := by
  ext; simp [mul_assoc]

/-- The right-regular representation of `GL (Fin n) ℝ` on `SmoothFun n`. -/
def rightTranslateRep (n : ℕ) : Representation ℂ (GL (Fin n) ℝ) (SmoothFun n) where
  toFun g₀ := (rightTranslate g₀).toLinearMap
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp [mul_assoc]

/-- Definitional unfolding of `Matrix.GL.rightTranslateRep`. -/
theorem rightTranslateRep_def (n : ℕ) : rightTranslateRep n =
    { toFun := fun g₀ ↦ (rightTranslate g₀).toLinearMap
      map_one' := by ext; simp
      map_mul' := fun _ _ ↦ by ext; simp [mul_assoc] } := by rw [rightTranslateRep]

/-- Evaluation of `rightTranslateRep n g₀ f` as `rightTranslate g₀ f`. -/
@[simp] theorem rightTranslateRep_apply (g₀ : GL (Fin n) ℝ) (f : SmoothFun n) :
    rightTranslateRep n g₀ f = rightTranslate g₀ f := by rw [rightTranslateRep]; rfl

/-- Left translation by `g₀ : GL (Fin n) ℝ` on `SmoothFun n`, sending `f` to `g ↦ f (g₀ * g)`. -/
def leftTranslate (g₀ : GL (Fin n) ℝ) : SmoothFun n →ₐ[ℂ] SmoothFun n :=
  ContMDiffMap.compRightComplexAlgHom (smoothLeftMul 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) g₀)

/-- Definitional unfolding of `Matrix.GL.leftTranslate`. -/
theorem leftTranslate_def (g₀ : GL (Fin n) ℝ) : leftTranslate g₀ =
    ContMDiffMap.compRightComplexAlgHom
      (smoothLeftMul 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) g₀) := by rw [leftTranslate]

/-- Pointwise evaluation of `leftTranslate g₀ f`. -/
@[simp] theorem leftTranslate_apply (g₀ : GL (Fin n) ℝ) (f : SmoothFun n) (g : GL (Fin n) ℝ) :
    leftTranslate g₀ f g = f (g₀ * g) := by
  rw [leftTranslate_def, ContMDiffMap.compRightComplexAlgHom_apply]; rfl

/-- Left translation by `1` is the identity on `SmoothFun n`. -/
@[simp] theorem leftTranslate_one (f : SmoothFun n) :
    leftTranslate (1 : GL (Fin n) ℝ) f = f := by ext; simp

/-- Composition law for left translation: `L_{g₁ * g₂} = L_{g₂} ∘ L_{g₁}`. -/
theorem leftTranslate_mul (g₁ g₂ : GL (Fin n) ℝ) (f : SmoothFun n) :
    leftTranslate (g₁ * g₂) f = leftTranslate g₂ (leftTranslate g₁ f) := by
  ext; simp [mul_assoc]

/-- Left and right translations commute on `SmoothFun n`. -/
theorem leftTranslate_rightTranslate (x y : GL (Fin n) ℝ) (f : SmoothFun n) :
    leftTranslate x (rightTranslate y f) = rightTranslate y (leftTranslate x f) := by
  ext; simp [mul_assoc]

/-- Left-invariant directional derivative along `X : Matrix (Fin n) (Fin n) ℝ` on
`GL (Fin n) ℝ → ℂ`. -/
def rightLieDeriv (X : Matrix (Fin n) (Fin n) ℝ) (f : GL (Fin n) ℝ → ℂ) (g : GL (Fin n) ℝ) : ℂ :=
  deriv (fun t : ℝ ↦ f (g * PaperLib.Matrix.expGL (t • X))) 0

/-- Definitional unfolding of `Matrix.GL.rightLieDeriv`. -/
theorem rightLieDeriv_def (X : Matrix (Fin n) (Fin n) ℝ) (f : GL (Fin n) ℝ → ℂ)
    (g : GL (Fin n) ℝ) :
    rightLieDeriv X f g = deriv (fun t : ℝ ↦ f (g * PaperLib.Matrix.expGL (t • X))) 0 := by
  rw [rightLieDeriv]

/-- `rightLieDeriv X` vanishes on the zero function. -/
@[simp] theorem rightLieDeriv_zero_fun (X : Matrix (Fin n) (Fin n) ℝ) :
    rightLieDeriv X (0 : GL (Fin n) ℝ → ℂ) = 0 := by ext; simp [rightLieDeriv_def]

/-- Additivity of `rightLieDeriv X` at a point where both functions are differentiable along
`t ↦ g * expGL (t • X)`. -/
theorem rightLieDeriv_add_fun (X : Matrix (Fin n) (Fin n) ℝ) {f₁ f₂ : GL (Fin n) ℝ → ℂ}
    {g : GL (Fin n) ℝ}
    (hf₁ : DifferentiableAt ℝ (fun t : ℝ ↦ f₁ (g * PaperLib.Matrix.expGL (t • X))) 0)
    (hf₂ : DifferentiableAt ℝ (fun t : ℝ ↦ f₂ (g * PaperLib.Matrix.expGL (t • X))) 0) :
    rightLieDeriv X (f₁ + f₂) g = rightLieDeriv X f₁ g + rightLieDeriv X f₂ g := by
  rw [rightLieDeriv_def, rightLieDeriv_def, rightLieDeriv_def]; exact deriv_add hf₁ hf₂

/-- Complex scalar linearity of `rightLieDeriv X` at a point where `f` is differentiable along
`t ↦ g * expGL (t • X)`. -/
theorem rightLieDeriv_smul_fun (X : Matrix (Fin n) (Fin n) ℝ) (c : ℂ) {f : GL (Fin n) ℝ → ℂ}
    {g : GL (Fin n) ℝ}
    (hf : DifferentiableAt ℝ (fun t : ℝ ↦ f (g * PaperLib.Matrix.expGL (t • X))) 0) :
    rightLieDeriv X (c • f) g = c * rightLieDeriv X f g := by
  rw [rightLieDeriv_def, rightLieDeriv_def]; exact deriv_const_mul c hf

/-- Leibniz rule for `rightLieDeriv X` at a point where both factors are differentiable along
`t ↦ g * expGL (t • X)`. -/
theorem rightLieDeriv_mul_fun (X : Matrix (Fin n) (Fin n) ℝ) {f₁ f₂ : GL (Fin n) ℝ → ℂ}
    {g : GL (Fin n) ℝ}
    (hf₁ : DifferentiableAt ℝ (fun t : ℝ ↦ f₁ (g * PaperLib.Matrix.expGL (t • X))) 0)
    (hf₂ : DifferentiableAt ℝ (fun t : ℝ ↦ f₂ (g * PaperLib.Matrix.expGL (t • X))) 0) :
    rightLieDeriv X (f₁ * f₂) g = rightLieDeriv X f₁ g * f₂ g + f₁ g * rightLieDeriv X f₂ g := by
  rw [rightLieDeriv_def, rightLieDeriv_def, rightLieDeriv_def]
  have hm := deriv_mul hf₁ hf₂; rw [Pi.mul_def] at hm
  simpa only [Pi.mul_apply, zero_smul, PaperLib.Matrix.expGL_zero, mul_one] using hm

private lemma expGL_eq_expUnit (Y : Matrix (Fin n) (Fin n) ℝ) :
    PaperLib.Matrix.expGL Y = TauCeti.expUnit Y :=
  Units.ext ((PaperLib.Matrix.coe_expGL Y).trans (TauCeti.expUnit_coe Y).symm)

section

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Canonical Lie algebra isomorphism identifying `Matrix (Fin n) (Fin n) ℝ` with
left-invariant derivations on `GL (Fin n) ℝ`. -/
def matrixLieEquivDerivation (n : ℕ) : Matrix (Fin n) (Fin n) ℝ ≃ₗ⁅ℝ⁆
    LeftInvariantDerivation 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) (GL (Fin n) ℝ) :=
  (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := Matrix (Fin n) (Fin n) ℝ)).symm

/-- Definitional unfolding of `Matrix.GL.matrixLieEquivDerivation`. -/
theorem matrixLieEquivDerivation_def (n : ℕ) : matrixLieEquivDerivation n =
    (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := Matrix (Fin n) (Fin n) ℝ)).symm := by
  rw [matrixLieEquivDerivation]

private lemma lieExp_smul_matrixLieEquivDerivation (X : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    lieExp (t • matrixLieEquivDerivation n X) = PaperLib.Matrix.expGL (t • X) := by
  rw [lieExp_eq_expUnit, map_smul, matrixLieEquivDerivation_def,
    show unitsLieAlgebraEquiv ((TauCeti.Lie.unitsLieAlgebraLieEquiv
      (R := Matrix (Fin n) (Fin n) ℝ)).symm X) = X by
      rw [← TauCeti.Lie.unitsLieAlgebraLieEquiv_apply, LieEquiv.apply_symm_apply],
    expGL_eq_expUnit]

private lemma hasDerivAt_realSmooth_mul_expGL (X : Matrix (Fin n) (Fin n) ℝ)
    (u : C^∞⟮𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ), GL (Fin n) ℝ; ℝ⟯) (g : GL (Fin n) ℝ) :
    HasDerivAt (fun t : ℝ ↦ u (g * PaperLib.Matrix.expGL (t • X)))
      (TauCeti.leftInvariantDerivationToEnd 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) (GL (Fin n) ℝ)
        (matrixLieEquivDerivation n X) u g) 0 := by
  have h0 := LeftInvariantDerivation.hasDerivAt_apply_mul_lieExp_smul
    (matrixLieEquivDerivation n X) u g 0
  simp only [zero_smul, lieExp_zero, mul_one, lieExp_smul_matrixLieEquivDerivation] at h0
  rwa [LeftInvariantDerivation.leftInvariantDerivationToEnd_apply]

/-- For `f : SmoothFun n`, `t ↦ f (g * PaperLib.Matrix.expGL (t • X))` is differentiable at
`0` with derivative given by `TauCeti.leftInvariantDerivationToEnd` on the real and imaginary
parts. -/
theorem hasDerivAt_smoothFun_mul_expGL (X : Matrix (Fin n) (Fin n) ℝ) (f : SmoothFun n)
    (g : GL (Fin n) ℝ) :
    HasDerivAt (fun t : ℝ ↦ f (g * PaperLib.Matrix.expGL (t • X)))
      ((TauCeti.leftInvariantDerivationToEnd 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) (GL (Fin n) ℝ)
          (matrixLieEquivDerivation n X) f.re g : ℂ) +
        Complex.I *
          (TauCeti.leftInvariantDerivationToEnd 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) (GL (Fin n) ℝ)
            (matrixLieEquivDerivation n X) f.im g : ℂ)) 0 := by
  refine ((hasDerivAt_realSmooth_mul_expGL X f.re g).ofReal_comp.add
    ((hasDerivAt_realSmooth_mul_expGL X f.im g).ofReal_comp.const_mul
      Complex.I)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
  simp only [Pi.add_apply, ContMDiffMap.re_apply, ContMDiffMap.im_apply, mul_comm Complex.I,
    Complex.re_add_im]

/-- Bridge between `rightLieDeriv` and `TauCeti.leftInvariantDerivationToEnd`. -/
theorem rightLieDeriv_eq_re_add_I_im_tauCeti (X : Matrix (Fin n) (Fin n) ℝ) (f : SmoothFun n) :
    rightLieDeriv X f =
      ⇑(ContMDiffMap.ofReal
          (TauCeti.leftInvariantDerivationToEnd 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) (GL (Fin n) ℝ)
            (matrixLieEquivDerivation n X) f.re) +
        Complex.I • ContMDiffMap.ofReal
          (TauCeti.leftInvariantDerivationToEnd 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) (GL (Fin n) ℝ)
            (matrixLieEquivDerivation n X) f.im)) := by
  ext g; rw [rightLieDeriv_def, (hasDerivAt_smoothFun_mul_expGL X f g).deriv]
  simp only [ContMDiffMap.coe_add, Pi.add_apply, ContMDiffMap.complex_smul_apply,
    ContMDiffMap.ofReal_apply]

/-- Directional differentiation along a real matrix `X` preserves smoothness on `GL (Fin n) ℝ`. -/
theorem contMDiff_rightLieDeriv (X : Matrix (Fin n) (Fin n) ℝ) (f : SmoothFun n) :
    ContMDiff 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) 𝓘(ℝ, ℂ) ∞ (rightLieDeriv X f) := by
  rw [rightLieDeriv_eq_re_add_I_im_tauCeti]; exact ContMDiffMap.contMDiff _

/-- For `f : SmoothFun n`, `t ↦ f (g * PaperLib.Matrix.expGL (t • X))` has derivative
`rightLieDeriv X f g` at `t = 0`. -/
theorem hasDerivAt_rightLieDeriv (X : Matrix (Fin n) (Fin n) ℝ) (f : SmoothFun n)
    (g : GL (Fin n) ℝ) :
    HasDerivAt (fun t : ℝ ↦ f (g * PaperLib.Matrix.expGL (t • X))) (rightLieDeriv X f g) 0 := by
  rw [rightLieDeriv_eq_re_add_I_im_tauCeti]
  simpa only [ContMDiffMap.coe_add, Pi.add_apply, ContMDiffMap.complex_smul_apply,
    ContMDiffMap.ofReal_apply] using hasDerivAt_smoothFun_mul_expGL X f g

/-- `rightLieDeriv X` as a `ℂ`-linear endomorphism of `SmoothFun n`. -/
def rightLieOp (n : ℕ) (X : Matrix (Fin n) (Fin n) ℝ) : Module.End ℂ (SmoothFun n) where
  toFun f := ⟨rightLieDeriv X f, contMDiff_rightLieDeriv X f⟩
  map_add' f₁ f₂ := by
    ext g; simp only [ContMDiffMap.coeFn_mk, ContMDiffMap.coe_add]
    exact rightLieDeriv_add_fun X (hasDerivAt_rightLieDeriv X f₁ g).differentiableAt
      (hasDerivAt_rightLieDeriv X f₂ g).differentiableAt
  map_smul' c f := by
    ext g; simp only [RingHom.id_apply]
    rw [ContMDiffMap.complex_smul_apply c ⟨rightLieDeriv X f, _⟩ g, ContMDiffMap.coeFn_mk,
      show (⇑(c • f) : GL (Fin n) ℝ → ℂ) = c • (⇑f : GL (Fin n) ℝ → ℂ) from
        funext fun x ↦ ContMDiffMap.complex_smul_apply c f x]
    exact rightLieDeriv_smul_fun X c (hasDerivAt_rightLieDeriv X f g).differentiableAt

/-- Definitional unfolding of `Matrix.GL.rightLieOp`. -/
theorem rightLieOp_def (n : ℕ) (X : Matrix (Fin n) (Fin n) ℝ) (f : SmoothFun n) :
    rightLieOp n X f = ⟨rightLieDeriv X f, contMDiff_rightLieDeriv X f⟩ := by rw [rightLieOp]; rfl

/-- Pointwise evaluation of `rightLieOp n X f` as `rightLieDeriv X f`. -/
@[simp] theorem rightLieOp_apply (X : Matrix (Fin n) (Fin n) ℝ) (f : SmoothFun n)
    (g : GL (Fin n) ℝ) : rightLieOp n X f g = rightLieDeriv X f g := by rw [rightLieOp_def]; rfl

/-- Real part of `rightLieOp n X f` in terms of `TauCeti.leftInvariantDerivationToEnd`. -/
theorem rightLieOp_re (X : Matrix (Fin n) (Fin n) ℝ) (f : SmoothFun n) :
    (rightLieOp n X f).re =
      TauCeti.leftInvariantDerivationToEnd 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) (GL (Fin n) ℝ)
        (matrixLieEquivDerivation n X) f.re := by
  ext; simp [ContMDiffMap.re_apply, rightLieDeriv_eq_re_add_I_im_tauCeti]

/-- Imaginary part of `rightLieOp n X f` in terms of `TauCeti.leftInvariantDerivationToEnd`. -/
theorem rightLieOp_im (X : Matrix (Fin n) (Fin n) ℝ) (f : SmoothFun n) :
    (rightLieOp n X f).im =
      TauCeti.leftInvariantDerivationToEnd 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) (GL (Fin n) ℝ)
        (matrixLieEquivDerivation n X) f.im := by
  ext; simp [ContMDiffMap.im_apply, rightLieDeriv_eq_re_add_I_im_tauCeti]

/-- Additivity of `rightLieOp n` in the matrix direction `X`. -/
theorem rightLieOp_add_mat (X Y : Matrix (Fin n) (Fin n) ℝ) :
    rightLieOp n (X + Y) = rightLieOp n X + rightLieOp n Y :=
  LinearMap.ext fun _ ↦ ContMDiffMap.ext_re_im
    (by simp [rightLieOp_re, map_add]) (by simp [rightLieOp_im, map_add])

/-- Real scalar homogeneity of `rightLieOp n` in the matrix direction `X`. -/
theorem rightLieOp_smul_mat (r : ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    rightLieOp n (r • X) = r • rightLieOp n X :=
  LinearMap.ext fun _ ↦ ContMDiffMap.ext_re_im
    (by simp [rightLieOp_re, map_smul]) (by simp [rightLieOp_im, map_smul])

/-- `rightLieOp n 0` is the zero endomorphism. -/
@[simp] theorem rightLieOp_zero_mat (n : ℕ) : rightLieOp n 0 = 0 := by
  simpa using rightLieOp_smul_mat (n := n) 0 0

/-- Negation of the matrix direction negates `rightLieOp`. -/
theorem rightLieOp_neg_mat (X : Matrix (Fin n) (Fin n) ℝ) :
    rightLieOp n (-X) = -rightLieOp n X := by simpa using rightLieOp_smul_mat (n := n) (-1) X

/-- Subtraction in the matrix direction distributes across `rightLieOp`. -/
theorem rightLieOp_sub_mat (X Y : Matrix (Fin n) (Fin n) ℝ) :
    rightLieOp n (X - Y) = rightLieOp n X - rightLieOp n Y := by
  rw [sub_eq_add_neg, rightLieOp_add_mat, rightLieOp_neg_mat, sub_eq_add_neg]

/-- Leibniz product rule for `rightLieOp n X` on `SmoothFun n`. -/
theorem rightLieOp_mul (X : Matrix (Fin n) (Fin n) ℝ) (f₁ f₂ : SmoothFun n) :
    rightLieOp n X (f₁ * f₂) = rightLieOp n X f₁ * f₂ + f₁ * rightLieOp n X f₂ := by
  ext g; simp only [rightLieOp_apply, ContMDiffMap.coe_add, Pi.add_apply, ContMDiffMap.coe_mul,
    Pi.mul_apply]
  exact rightLieDeriv_mul_fun X (hasDerivAt_rightLieDeriv X f₁ g).differentiableAt
    (hasDerivAt_rightLieDeriv X f₂ g).differentiableAt

/-- Lie-bracket identity `[rightLieOp n X, rightLieOp n Y] = rightLieOp n ⁅X, Y⁆`. -/
theorem rightLieOp_lie (X Y : Matrix (Fin n) (Fin n) ℝ) :
    ⁅rightLieOp n X, rightLieOp n Y⁆ = rightLieOp n ⁅X, Y⁆ := by
  let D := TauCeti.leftInvariantDerivationToEnd 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) (GL (Fin n) ℝ)
  have hmap (u : C^∞⟮𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ), GL (Fin n) ℝ; ℝ⟯) :
      D (matrixLieEquivDerivation n X) (D (matrixLieEquivDerivation n Y) u) -
        D (matrixLieEquivDerivation n Y) (D (matrixLieEquivDerivation n X) u) =
      D (matrixLieEquivDerivation n ⁅X, Y⁆) u := by
    have h := congrArg (· u)
      (D.map_lie (x := matrixLieEquivDerivation n X) (y := matrixLieEquivDerivation n Y))
    rw [← LieEquiv.map_lie] at h
    simpa only [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, mul_apply_eq_comp] using
      h.symm
  refine LinearMap.ext fun f ↦ ContMDiffMap.ext_re_im ?_ ?_ <;>
    · rw [LieRing.of_associative_ring_bracket]
      simp only [LinearMap.sub_apply, mul_apply_eq_comp, map_sub, rightLieOp_re, rightLieOp_im]
      exact hmap _

/-- Left-translation equivariance of `rightLieOp n X`. -/
theorem rightLieOp_comp_leftTranslate (X : Matrix (Fin n) (Fin n) ℝ) (x : GL (Fin n) ℝ)
    (f : SmoothFun n) :
    rightLieOp n X (leftTranslate x f) = leftTranslate x (rightLieOp n X f) := by
  ext; simp only [rightLieOp_apply, leftTranslate_apply, rightLieDeriv_def, mul_assoc]

/-- Adjoint equivariance of `rightLieOp` under right translation by `k : GL (Fin n) ℝ`. -/
theorem rightTranslate_rightLieOp (k : GL (Fin n) ℝ) (X : Matrix (Fin n) (Fin n) ℝ)
    (f : SmoothFun n) :
    rightTranslate k (rightLieOp n X f) =
      rightLieOp n ((k : Matrix (Fin n) (Fin n) ℝ) * X * (k⁻¹ : Matrix (Fin n) (Fin n) ℝ))
        (rightTranslate k f) := by
  ext g; simp only [rightTranslate_apply, rightLieOp_apply, rightLieDeriv_def]
  congr 1; funext t
  have hconj : k * PaperLib.Matrix.expGL (t • X) =
      PaperLib.Matrix.expGL (t • ((k : Matrix (Fin n) (Fin n) ℝ) * X *
        (k⁻¹ : Matrix (Fin n) (Fin n) ℝ))) * k := by
    rw [show t • ((k : Matrix (Fin n) (Fin n) ℝ) * X * (k⁻¹ : Matrix (Fin n) (Fin n) ℝ)) =
      (k : Matrix (Fin n) (Fin n) ℝ) * (t • X) * ((k⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)
      by simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc], expGL_eq_expUnit, expGL_eq_expUnit]
    apply Units.ext; simp only [Units.val_mul, TauCeti.expUnit_coe]
    rw [NormedSpace.exp_units_conj k (t • X), mul_assoc, ← Units.val_mul k⁻¹ k, inv_mul_cancel,
      Units.val_one, mul_one]
  rw [mul_assoc g k, hconj, ← mul_assoc]

/-- The complexified Lie algebra action `𝔤_ℂ = Matrix (Fin n) (Fin n) ℂ →ₗ⁅ℂ⁆ End ℂ (SmoothFun n)`
sending `X + i Y` to `rightLieOp n X + i • rightLieOp n Y`. -/
def complexLieOp (n : ℕ) : Matrix (Fin n) (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ (SmoothFun n) where
  toFun Z := rightLieOp n (Z.map Complex.re) + Complex.I • rightLieOp n (Z.map Complex.im)
  map_add' Z₁ Z₂ := by
    rw [show (Z₁ + Z₂).map Complex.re = Z₁.map Complex.re + Z₂.map Complex.re by ext; simp,
      show (Z₁ + Z₂).map Complex.im = Z₁.map Complex.im + Z₂.map Complex.im by ext; simp,
      rightLieOp_add_mat, rightLieOp_add_mat, smul_add]; abel
  map_smul' c Z := by
    rw [show (c • Z).map Complex.re = c.re • Z.map Complex.re - c.im • Z.map Complex.im by
        ext; simp [Complex.mul_re],
      show (c • Z).map Complex.im = c.re • Z.map Complex.im + c.im • Z.map Complex.re by
        ext; simp [Complex.mul_im]]
    simp only [rightLieOp_sub_mat, rightLieOp_add_mat, rightLieOp_smul_mat]
    ext; simp only [RingHom.id_apply, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, ContMDiffMap.coe_add, Pi.add_apply, ContMDiffMap.coe_sub, Pi.sub_apply,
      ContMDiffMap.complex_smul_apply, ContMDiffMap.coe_smul, Pi.smul_apply, Complex.real_smul]
    rw [show c = (c.re : ℂ) + (c.im : ℂ) * Complex.I from (Complex.re_add_im c).symm]
    ring_nf; simp [Complex.I_sq]; ring
  map_lie' {Z₁ Z₂} := by
    rw [show ⁅Z₁, Z₂⁆.map Complex.re =
        ⁅Z₁.map Complex.re, Z₂.map Complex.re⁆ - ⁅Z₁.map Complex.im, Z₂.map Complex.im⁆ by
        ext; simp [LieRing.of_associative_ring_bracket, Matrix.mul_apply, Complex.mul_re,
          Finset.sum_sub_distrib]; ring,
      show ⁅Z₁, Z₂⁆.map Complex.im =
        ⁅Z₁.map Complex.re, Z₂.map Complex.im⁆ + ⁅Z₁.map Complex.im, Z₂.map Complex.re⁆ by
        ext; simp [LieRing.of_associative_ring_bracket, Matrix.mul_apply, Complex.mul_im,
          Finset.sum_add_distrib]; ring,
      rightLieOp_sub_mat, rightLieOp_add_mat]
    simp only [← rightLieOp_lie]
    ext; simp only [LieRing.of_associative_ring_bracket, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, mul_apply_eq_comp, ContMDiffMap.coe_add, Pi.add_apply,
      ContMDiffMap.coe_sub, Pi.sub_apply, ContMDiffMap.complex_smul_apply, map_add, map_smul]
    ring_nf; simp [Complex.I_sq]; ring

/-- Definitional unfolding of `Matrix.GL.complexLieOp`. -/
theorem complexLieOp_def (n : ℕ) (Z : Matrix (Fin n) (Fin n) ℂ) : complexLieOp n Z =
    rightLieOp n (Z.map Complex.re) + Complex.I • rightLieOp n (Z.map Complex.im) := by
  rw [complexLieOp]; rfl

/-- Pointwise evaluation of `complexLieOp n Z f`. -/
theorem complexLieOp_apply (n : ℕ) (Z : Matrix (Fin n) (Fin n) ℂ) (f : SmoothFun n)
    (g : GL (Fin n) ℝ) : complexLieOp n Z f g =
    rightLieDeriv (Z.map Complex.re) f g + Complex.I * rightLieDeriv (Z.map Complex.im) f g := by
  rw [complexLieOp_def]; simp

/-- Restriction of `complexLieOp n` to real matrices recovers `rightLieOp n`. -/
@[simp] theorem complexLieOp_ofReal (X : Matrix (Fin n) (Fin n) ℝ) :
    complexLieOp n (X.map Complex.ofRealHom) = rightLieOp n X := by
  rw [complexLieOp_def, show (X.map Complex.ofRealHom).map Complex.re = X by ext; simp,
    show (X.map Complex.ofRealHom).map Complex.im = 0 by ext; simp, rightLieOp_zero_mat,
    smul_zero, add_zero]

/-- Left-translation equivariance of `complexLieOp n Z`. -/
theorem complexLieOp_comp_leftTranslate (Z : Matrix (Fin n) (Fin n) ℂ) (x : GL (Fin n) ℝ)
    (f : SmoothFun n) :
    complexLieOp n Z (leftTranslate x f) = leftTranslate x (complexLieOp n Z f) := by
  rw [complexLieOp_def]; simp only [LinearMap.add_apply, LinearMap.smul_apply,
    rightLieOp_comp_leftTranslate, map_add, map_smul]

/-- Adjoint equivariance of `complexLieOp` under right translation by `k : GL (Fin n) ℝ`. -/
theorem rightTranslate_complexLieOp (k : GL (Fin n) ℝ) (Z : Matrix (Fin n) (Fin n) ℂ)
    (f : SmoothFun n) :
    rightTranslate k (complexLieOp n Z f) =
      complexLieOp n ((k : Matrix (Fin n) (Fin n) ℝ).map Complex.ofRealHom * Z *
          ((k⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).map Complex.ofRealHom)
        (rightTranslate k f) := by
  rw [complexLieOp_def, complexLieOp_def,
    show (((k : Matrix (Fin n) (Fin n) ℝ).map Complex.ofRealHom * Z *
      ((k⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).map Complex.ofRealHom).map Complex.re) =
      (k : Matrix (Fin n) (Fin n) ℝ) * (Z.map Complex.re) * (k⁻¹ : Matrix (Fin n) (Fin n) ℝ) by
      ext; simp [Matrix.mul_apply, Complex.re_sum, Finset.sum_mul, Matrix.coe_units_inv],
    show (((k : Matrix (Fin n) (Fin n) ℝ).map Complex.ofRealHom * Z *
      ((k⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).map Complex.ofRealHom).map Complex.im) =
      (k : Matrix (Fin n) (Fin n) ℝ) * (Z.map Complex.im) * (k⁻¹ : Matrix (Fin n) (Fin n) ℝ) by
      ext; simp [Matrix.mul_apply, Complex.im_sum, Finset.sum_mul, Matrix.coe_units_inv]]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
    rightTranslate_rightLieOp]

/-- The action of `UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ)` on `SmoothFun n`
via left-invariant differential operators. -/
def rightUEAAction (n : ℕ) :
    UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ) →ₐ[ℂ] Module.End ℂ (SmoothFun n) :=
  UniversalEnvelopingAlgebra.lift ℂ (complexLieOp n)

/-- Definitional unfolding of `Matrix.GL.rightUEAAction`. -/
theorem rightUEAAction_def (n : ℕ) :
    rightUEAAction n = UniversalEnvelopingAlgebra.lift ℂ (complexLieOp n) := by rw [rightUEAAction]

/-- On canonical Lie-algebra generators `ι ℂ Z`, `rightUEAAction n` reduces to `complexLieOp n Z`.
-/
theorem rightUEAAction_ι (Z : Matrix (Fin n) (Fin n) ℂ) :
    rightUEAAction n (UniversalEnvelopingAlgebra.ι ℂ Z) = complexLieOp n Z :=
  UniversalEnvelopingAlgebra.lift_ι_apply ℂ (complexLieOp n) Z

/-- Evaluation of `rightUEAAction n` on `mkAlgHom ℂ _ (TensorAlgebra.ι ℂ Z)`. -/
@[simp] theorem rightUEAAction_mkAlgHom_ι (Z : Matrix (Fin n) (Fin n) ℂ) :
    rightUEAAction n
        (UniversalEnvelopingAlgebra.mkAlgHom ℂ (Matrix (Fin n) (Fin n) ℂ) (TensorAlgebra.ι ℂ Z)) =
      complexLieOp n Z := UniversalEnvelopingAlgebra.lift_ι_apply' ℂ (complexLieOp n) Z

/-- Real Lie algebra embedding `Matrix (Fin n) (Fin n) ℝ →ₗ⁅ℝ⁆ Matrix (Fin n) (Fin n) ℂ`. -/
def realToComplexMatrixLieHom (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ →ₗ⁅ℝ⁆ Matrix (Fin n) (Fin n) ℂ where
  toFun X := X.map Complex.ofRealHom
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  map_lie' {_ _} := by ext; simp [LieRing.of_associative_ring_bracket, Matrix.mul_apply]

/-- Definitional unfolding of `Matrix.GL.realToComplexMatrixLieHom`. -/
theorem realToComplexMatrixLieHom_def (n : ℕ) (X : Matrix (Fin n) (Fin n) ℝ) :
    realToComplexMatrixLieHom n X = X.map Complex.ofRealHom := by
  rw [realToComplexMatrixLieHom]; rfl

/-- Real Lie algebra homomorphism from `Matrix (Fin n) (Fin n) ℝ` into `U(𝔤_ℂ)`. -/
def realToComplexUEALieHom (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ →ₗ⁅ℝ⁆ UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ) where
  toFun X := UniversalEnvelopingAlgebra.ι ℂ (realToComplexMatrixLieHom n X)
  map_add' _ _ := by simp
  map_smul' r X := by
    rw [map_smul, ← smul_one_smul ℂ r (realToComplexMatrixLieHom n X), map_smul, smul_one_smul,
      RingHom.id_apply]
  map_lie' {_ _} := by rw [LieHom.map_lie, LieHom.map_lie]

/-- Definitional unfolding of `Matrix.GL.realToComplexUEALieHom`. -/
theorem realToComplexUEALieHom_def (n : ℕ) (X : Matrix (Fin n) (Fin n) ℝ) :
    realToComplexUEALieHom n X = UniversalEnvelopingAlgebra.ι ℂ (realToComplexMatrixLieHom n X) :=
  by rw [realToComplexUEALieHom]; rfl

/-- Algebra map embedding the real enveloping algebra of `𝔤` into `U(𝔤_ℂ)`. -/
def realToComplexUEA (n : ℕ) : UniversalEnvelopingAlgebra ℝ (Matrix (Fin n) (Fin n) ℝ) →ₐ[ℝ]
    UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ) :=
  UniversalEnvelopingAlgebra.lift ℝ (realToComplexUEALieHom n)

/-- Definitional unfolding of `Matrix.GL.realToComplexUEA`. -/
theorem realToComplexUEA_def (n : ℕ) :
    realToComplexUEA n = UniversalEnvelopingAlgebra.lift ℝ (realToComplexUEALieHom n) := by
  rw [realToComplexUEA]

/-- On real Lie-algebra generators `ι ℝ X`, `realToComplexUEA n` maps to `ι ℂ` of the complexified
matrix. -/
theorem realToComplexUEA_ι (X : Matrix (Fin n) (Fin n) ℝ) :
    realToComplexUEA n (UniversalEnvelopingAlgebra.ι ℝ X) =
      UniversalEnvelopingAlgebra.ι ℂ (realToComplexMatrixLieHom n X) :=
  UniversalEnvelopingAlgebra.lift_ι_apply ℝ (realToComplexUEALieHom n) X

private lemma rightUEAAction_real_part (n : ℕ)
    (proj : SmoothFun n → C^∞⟮𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ), GL (Fin n) ℝ; ℝ⟯)
    (hι : ∀ X f, proj (rightLieOp n X f) =
      TauCeti.leftInvariantDerivationToEnd 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) (GL (Fin n) ℝ)
        (matrixLieEquivDerivation n X) (proj f))
    (hadd : ∀ f₁ f₂, proj (f₁ + f₂) = proj f₁ + proj f₂)
    (hsmul : ∀ (r : ℝ) f, proj (r • f) = r • proj f)
    (u : UniversalEnvelopingAlgebra ℝ (Matrix (Fin n) (Fin n) ℝ)) (f : SmoothFun n) :
    proj (rightUEAAction n (realToComplexUEA n u) f) =
      TauCeti.envelopingAction 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) (GL (Fin n) ℝ)
        (UniversalEnvelopingAlgebra.lift ℝ
          ((UniversalEnvelopingAlgebra.ι ℝ).comp (matrixLieEquivDerivation n).toLieHom) u)
        (proj f) := by
  induction u using TauCeti.UniversalEnvelopingAlgebra.induction_ι generalizing f with
  | ι X =>
    rw [realToComplexUEA_ι, rightUEAAction_ι, realToComplexMatrixLieHom_def, complexLieOp_ofReal,
      UniversalEnvelopingAlgebra.lift_ι_apply]
    simp only [LieHom.comp_apply, LieEquiv.coe_toLieHom]
    rw [LeftInvariantDerivation.envelopingAction_ι,
      LeftInvariantDerivation.leftInvariantDerivationToEnd_apply, hι,
      LeftInvariantDerivation.leftInvariantDerivationToEnd_apply]
  | algebraMap r =>
    rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes,
      IsScalarTower.algebraMap_apply ℝ ℂ (UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ))
        r, AlgHom.commutes]
    simp only [Module.algebraMap_end_apply]; rw [algebraMap_smul, hsmul]
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, hadd, ha, hb]
  | mul a b ha hb =>
    rw [map_mul, map_mul, mul_apply_eq_comp, ha, hb, map_mul, map_mul, mul_apply_eq_comp]

/-- Compatibility of `rightUEAAction` on real enveloping elements with `TauCeti.envelopingAction`
on real parts. -/
theorem rightUEAAction_real_re (n : ℕ)
    (u : UniversalEnvelopingAlgebra ℝ (Matrix (Fin n) (Fin n) ℝ)) (f : SmoothFun n) :
    (rightUEAAction n (realToComplexUEA n u) f).re =
      TauCeti.envelopingAction 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) (GL (Fin n) ℝ)
        (UniversalEnvelopingAlgebra.lift ℝ
          ((UniversalEnvelopingAlgebra.ι ℝ).comp (matrixLieEquivDerivation n).toLieHom) u) f.re :=
  rightUEAAction_real_part n ContMDiffMap.re rightLieOp_re
    (fun _ _ ↦ by ext; simp [ContMDiffMap.re_apply])
    (fun _ _ ↦ by ext; simp [ContMDiffMap.re_apply]) u f

/-- Compatibility of `rightUEAAction` on real enveloping elements with `TauCeti.envelopingAction`
on imaginary parts. -/
theorem rightUEAAction_real_im (n : ℕ)
    (u : UniversalEnvelopingAlgebra ℝ (Matrix (Fin n) (Fin n) ℝ)) (f : SmoothFun n) :
    (rightUEAAction n (realToComplexUEA n u) f).im =
      TauCeti.envelopingAction 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) (GL (Fin n) ℝ)
        (UniversalEnvelopingAlgebra.lift ℝ
          ((UniversalEnvelopingAlgebra.ι ℝ).comp (matrixLieEquivDerivation n).toLieHom) u) f.im :=
  rightUEAAction_real_part n ContMDiffMap.im rightLieOp_im
    (fun _ _ ↦ by ext; simp [ContMDiffMap.im_apply])
    (fun _ _ ↦ by ext; simp [ContMDiffMap.im_apply]) u f

/-- Left-translation equivariance of `rightUEAAction`. -/
theorem rightUEAAction_apply_comp_leftTranslate (x : GL (Fin n) ℝ)
    (u : UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ)) (f : SmoothFun n) :
    rightUEAAction n u (leftTranslate x f) = leftTranslate x (rightUEAAction n u f) := by
  induction u using TauCeti.UniversalEnvelopingAlgebra.induction_ι generalizing f with
  | ι Z => rw [rightUEAAction_ι]; exact complexLieOp_comp_leftTranslate Z x f
  | algebraMap c => ext; simp [Module.algebraMap_end_apply]
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | mul a b ha hb => simp only [map_mul, mul_apply_eq_comp, ha, hb]

end

end

/-! ### 3. Unipotent Characters, Whittaker Submodule, Moderate Growth, and Scaling Shift -/

/-- Row index `i` (`< n - 1`) of the `i`-th superdiagonal entry in `Fin n`. -/
def superDiagRow (i : Fin (n - 1)) : Fin n := ⟨i.1, by omega⟩

/-- Column index `i + 1` of the `i`-th superdiagonal entry in `Fin n`. -/
def superDiagCol (i : Fin (n - 1)) : Fin n := ⟨i.1 + 1, by omega⟩

/-- Definitional unfolding of `Matrix.GL.superDiagRow`. -/
theorem superDiagRow_def (i : Fin (n - 1)) : superDiagRow i = ⟨i.1, by omega⟩ := by
  rw [superDiagRow]

/-- Definitional unfolding of `Matrix.GL.superDiagCol`. -/
theorem superDiagCol_def (i : Fin (n - 1)) : superDiagCol i = ⟨i.1 + 1, by omega⟩ := by
  rw [superDiagCol]

/-- Natural-number value of `superDiagRow i` equals `i.1`. -/
@[simp] theorem superDiagRow_val (i : Fin (n - 1)) : (superDiagRow i : ℕ) = i.1 := by
  rw [superDiagRow_def]

/-- Natural-number value of `superDiagCol i` equals `i.1 + 1`. -/
@[simp] theorem superDiagCol_val (i : Fin (n - 1)) : (superDiagCol i : ℕ) = i.1 + 1 := by
  rw [superDiagCol_def]

/-- Every superdiagonal row index is strictly less than its corresponding column index. -/
theorem superDiagRow_lt_superDiagCol (i : Fin (n - 1)) : superDiagRow i < superDiagCol i :=
  Fin.lt_def.mpr (by simp)

/-- Standard nondegenerate additive character on the upper-unitriangular group `N ≤ GL (Fin n) ℝ`,
sending `x` to `exp (2πi ∑ i, c i * x_{i, i+1})`. -/
def unipotentChar (c : Fin (n - 1) → ℝ) (x : TauCeti.upperUnitriangularGroup (Fin n) ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin (n - 1), (c i : ℂ) *
    ((((x : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)
      (superDiagRow i) (superDiagCol i) : ℝ) : ℂ))

/-- Definitional unfolding of `Matrix.GL.unipotentChar`. -/
theorem unipotentChar_def (c : Fin (n - 1) → ℝ) (x : TauCeti.upperUnitriangularGroup (Fin n) ℝ) :
    unipotentChar c x = Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin (n - 1), (c i : ℂ) *
      ((((x : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)
        (superDiagRow i) (superDiagCol i) : ℝ) : ℂ)) := by rw [unipotentChar]

private lemma upperUnitriangular_mul_superDiag
    (x y : TauCeti.upperUnitriangularGroup (Fin n) ℝ) (i : Fin (n - 1)) :
    (((x * y : TauCeti.upperUnitriangularGroup (Fin n) ℝ) : GL (Fin n) ℝ) :
        Matrix (Fin n) (Fin n) ℝ) (superDiagRow i) (superDiagCol i) =
      (((x : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) (superDiagRow i) (superDiagCol i)) +
        (((y : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) (superDiagRow i) (superDiagCol i)) := by
  simp only [Subgroup.coe_mul, Units.val_mul, Matrix.mul_apply]
  have hne : superDiagRow i ≠ superDiagCol i := (superDiagRow_lt_superDiagCol i).ne
  have hterm (k : Fin n) :
      ((x : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) (superDiagRow i) k *
        ((y : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) k (superDiagCol i) =
      (if k = superDiagRow i then
        ((y : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) (superDiagRow i) (superDiagCol i) else 0)
        + (if k = superDiagCol i then
        ((x : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) (superDiagRow i) (superDiagCol i)
        else 0) := by
    by_cases hk1 : k = superDiagRow i
    · subst hk1; simp [TauCeti.UpperUnitriangularGroup.apply_diag, hne]
    · by_cases hk2 : k = superDiagCol i
      · subst hk2; simp [TauCeti.UpperUnitriangularGroup.apply_diag, hne.symm]
      · simp only [hk1, ↓reduceIte, hk2, add_zero]
        have h1 : k.1 ≠ i.1 := fun h ↦ hk1 (Fin.ext h)
        have h2 : k.1 ≠ i.1 + 1 := fun h ↦ hk2 (Fin.ext h)
        rcases (by simp only [Fin.lt_def, superDiagRow_val, superDiagCol_val]; omega :
          k < superDiagRow i ∨ superDiagCol i < k) with hlt | hgt
        · exact mul_eq_zero_of_left (TauCeti.UpperUnitriangularGroup.isUpperTriangular x hlt) _
        · exact mul_eq_zero_of_right _ (TauCeti.UpperUnitriangularGroup.isUpperTriangular y hgt)
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, add_comm]

/-- Value of `unipotentChar c` at the identity matrix `1 ∈ N`. -/
@[simp] theorem unipotentChar_one (c : Fin (n - 1) → ℝ) : unipotentChar c 1 = 1 := by
  rw [unipotentChar_def]; simp [Matrix.one_apply_ne (superDiagRow_lt_superDiagCol _).ne]

/-- Multiplicativity of `unipotentChar c` on `N`. -/
theorem unipotentChar_mul (c : Fin (n - 1) → ℝ) (x y : TauCeti.upperUnitriangularGroup (Fin n) ℝ) :
    unipotentChar c (x * y) = unipotentChar c x * unipotentChar c y := by
  rw [unipotentChar_def, unipotentChar_def, unipotentChar_def, ← Complex.exp_add]; congr 1
  simp_rw [upperUnitriangular_mul_superDiag, Complex.ofReal_add, mul_add, Finset.sum_add_distrib,
    mul_add]

/-- Inversion property `unipotentChar c x⁻¹ = (unipotentChar c x)⁻¹`. -/
theorem unipotentChar_inv (c : Fin (n - 1) → ℝ) (x : TauCeti.upperUnitriangularGroup (Fin n) ℝ) :
    unipotentChar c x⁻¹ = (unipotentChar c x)⁻¹ :=
  eq_inv_of_mul_eq_one_right (by rw [← unipotentChar_mul, mul_inv_cancel, unipotentChar_one])

/-- Unitarity of `unipotentChar c`: `‖unipotentChar c x‖ = 1` for all `x ∈ N`. -/
@[simp] theorem norm_unipotentChar (c : Fin (n - 1) → ℝ)
    (x : TauCeti.upperUnitriangularGroup (Fin n) ℝ) : ‖unipotentChar c x‖ = 1 := by
  rw [unipotentChar_def]
  have harg : 2 * (Real.pi : ℂ) * Complex.I * ∑ i : Fin (n - 1), (c i : ℂ) *
      ((((x : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)
        (superDiagRow i) (superDiagCol i) : ℝ) : ℂ) =
      ((2 * Real.pi * ∑ i : Fin (n - 1), c i * (((x : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)
        (superDiagRow i) (superDiagCol i)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

/-- Unitary character `N →* ℂˣ` attached to `unipotentChar c`. -/
def unipotentCharHom (c : Fin (n - 1) → ℝ) : TauCeti.upperUnitriangularGroup (Fin n) ℝ →* ℂˣ where
  toFun x := ⟨unipotentChar c x, unipotentChar c x⁻¹,
    by rw [← unipotentChar_mul, mul_inv_cancel, unipotentChar_one],
    by rw [← unipotentChar_mul, inv_mul_cancel, unipotentChar_one]⟩
  map_one' := Units.ext (unipotentChar_one c)
  map_mul' x y := Units.ext (unipotentChar_mul c x y)

/-- Definitional unfolding of `Matrix.GL.unipotentCharHom`. -/
theorem unipotentCharHom_def (c : Fin (n - 1) → ℝ) (x : TauCeti.upperUnitriangularGroup (Fin n) ℝ) :
    (unipotentCharHom c x : ℂ) = unipotentChar c x := by rw [unipotentCharHom]; rfl

/-- Coercion of `unipotentCharHom c x` to `ℂ` equals `unipotentChar c x`. -/
@[simp] theorem coe_unipotentCharHom (c : Fin (n - 1) → ℝ)
    (x : TauCeti.upperUnitriangularGroup (Fin n) ℝ) :
    (unipotentCharHom c x : ℂ) = unipotentChar c x := by rw [unipotentCharHom_def]

section
variable {ψ : TauCeti.upperUnitriangularGroup (Fin n) ℝ →* ℂˣ}

/-- Left `(N, ψ)`-Whittaker equivariance for functions `GL (Fin n) ℝ → ℂ`. -/
def IsWhittakerEquivariant (ψ : TauCeti.upperUnitriangularGroup (Fin n) ℝ →* ℂˣ)
    (f : GL (Fin n) ℝ → ℂ) : Prop :=
  ∀ (x : TauCeti.upperUnitriangularGroup (Fin n) ℝ) (g : GL (Fin n) ℝ),
    f ((x : GL (Fin n) ℝ) * g) = (ψ x : ℂ) * f g

/-- Equational characterization of `Matrix.GL.IsWhittakerEquivariant`. -/
theorem isWhittakerEquivariant_def (ψ : TauCeti.upperUnitriangularGroup (Fin n) ℝ →* ℂˣ)
    (f : GL (Fin n) ℝ → ℂ) : IsWhittakerEquivariant ψ f ↔
      ∀ (x : TauCeti.upperUnitriangularGroup (Fin n) ℝ) (g : GL (Fin n) ℝ),
        f ((x : GL (Fin n) ℝ) * g) = (ψ x : ℂ) * f g := Iff.rfl

/-- The zero function is `(N, ψ)`-Whittaker equivariant. -/
theorem isWhittakerEquivariant_zero (ψ : TauCeti.upperUnitriangularGroup (Fin n) ℝ →* ℂˣ) :
    IsWhittakerEquivariant ψ (0 : GL (Fin n) ℝ → ℂ) := fun _ _ ↦ by simp

/-- Sums of `(N, ψ)`-Whittaker equivariant functions are `(N, ψ)`-Whittaker equivariant. -/
theorem isWhittakerEquivariant_add {f₁ f₂ : GL (Fin n) ℝ → ℂ} (h₁ : IsWhittakerEquivariant ψ f₁)
    (h₂ : IsWhittakerEquivariant ψ f₂) : IsWhittakerEquivariant ψ (f₁ + f₂) := fun x g ↦ by
  simp only [Pi.add_apply, h₁ x g, h₂ x g, mul_add]

/-- Complex scalar multiples of `(N, ψ)`-Whittaker equivariant functions are `(N, ψ)`-Whittaker
equivariant. -/
theorem isWhittakerEquivariant_smul (a : ℂ) {f : GL (Fin n) ℝ → ℂ}
    (h : IsWhittakerEquivariant ψ f) : IsWhittakerEquivariant ψ (a • f) := fun x g ↦ by
  simp only [Pi.smul_apply, smul_eq_mul, h x g]; ring

/-- Right translation preserves `(N, ψ)`-Whittaker equivariance. -/
theorem isWhittakerEquivariant_rightTranslate {f : GL (Fin n) ℝ → ℂ}
    (h : IsWhittakerEquivariant ψ f) (g₀ : GL (Fin n) ℝ) :
    IsWhittakerEquivariant ψ (fun g ↦ f (g * g₀)) := fun x g ↦ by
  dsimp only; rw [mul_assoc, h x (g * g₀)]

/-- `rightLieDeriv X` preserves `(N, ψ)`-Whittaker equivariance on functions differentiable along
`t ↦ g * expGL (t • X)`. -/
theorem isWhittakerEquivariant_rightLieDeriv (X : Matrix (Fin n) (Fin n) ℝ) {f : GL (Fin n) ℝ → ℂ}
    (h : IsWhittakerEquivariant ψ f)
    (hd : ∀ g : GL (Fin n) ℝ,
      DifferentiableAt ℝ (fun t : ℝ ↦ f (g * PaperLib.Matrix.expGL (t • X))) 0) :
    IsWhittakerEquivariant ψ (rightLieDeriv X f) := fun x g ↦ by
  rw [rightLieDeriv_def, rightLieDeriv_def]
  have hfun : (fun t : ℝ ↦ f ((x : GL (Fin n) ℝ) * g * PaperLib.Matrix.expGL (t • X))) =
      fun t : ℝ ↦ (ψ x : ℂ) * f (g * PaperLib.Matrix.expGL (t • X)) := by
    funext t; rw [mul_assoc, h x (g * PaperLib.Matrix.expGL (t • X))]
  rw [hfun, (hd g).hasDerivAt.const_mul (ψ x : ℂ) |>.deriv]

end

/-- Moderate growth (polynomial growth in `‖g‖ + ‖g⁻¹‖`, where `‖·‖` is the matrix operator
norm from `Matrix.Norms.Operator`) for functions on `GL (Fin n) ℝ`. -/
def HasModerateGrowth (f : GL (Fin n) ℝ → ℂ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ g : GL (Fin n) ℝ,
    ‖f g‖ ≤ C * (‖(g : Matrix (Fin n) (Fin n) ℝ)‖ + ‖(g⁻¹ : Matrix (Fin n) (Fin n) ℝ)‖) ^ k

/-- Quantifier characterization of `Matrix.GL.HasModerateGrowth`. -/
theorem hasModerateGrowth_def (f : GL (Fin n) ℝ → ℂ) : HasModerateGrowth f ↔
    ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ g : GL (Fin n) ℝ,
      ‖f g‖ ≤ C * (‖(g : Matrix (Fin n) (Fin n) ℝ)‖ + ‖(g⁻¹ : Matrix (Fin n) (Fin n) ℝ)‖) ^ k :=
  Iff.rfl

private lemma one_le_norm_add_norm_inv (hn : 0 < n) (g : GL (Fin n) ℝ) :
    1 ≤ ‖(g : Matrix (Fin n) (Fin n) ℝ)‖ + ‖(g⁻¹ : Matrix (Fin n) (Fin n) ℝ)‖ := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hmul : (1 : ℝ) ≤ ‖(g : Matrix (Fin n) (Fin n) ℝ)‖ * ‖(g⁻¹ : Matrix (Fin n) (Fin n) ℝ)‖ := by
    rw [← norm_one (α := Matrix (Fin n) (Fin n) ℝ),
      ← Units.val_one (α := Matrix (Fin n) (Fin n) ℝ), ← mul_inv_cancel g, Units.val_mul,
      Matrix.coe_units_inv]
    exact norm_mul_le _ _
  by_contra hlt; nlinarith [lt_of_not_ge hlt, norm_nonneg (g : Matrix (Fin n) (Fin n) ℝ),
    norm_nonneg (g⁻¹ : Matrix (Fin n) (Fin n) ℝ)]

/-- The zero function on `GL (Fin n) ℝ` has moderate growth. -/
theorem hasModerateGrowth_zero (n : ℕ) : HasModerateGrowth (0 : GL (Fin n) ℝ → ℂ) :=
  ⟨1, one_pos, 0, fun _ ↦ by simp⟩

/-- Constant functions on `GL (Fin n) ℝ` have moderate growth. -/
theorem hasModerateGrowth_const (c : ℂ) : HasModerateGrowth (fun _ : GL (Fin n) ℝ ↦ c) :=
  ⟨‖c‖ + 1, by positivity, 0, fun _ ↦ by simp⟩

/-- Sums of moderate-growth functions on `GL (Fin n) ℝ` have moderate growth. -/
theorem hasModerateGrowth_add {f₁ f₂ : GL (Fin n) ℝ → ℂ} (h₁ : HasModerateGrowth f₁)
    (h₂ : HasModerateGrowth f₂) : HasModerateGrowth (f₁ + f₂) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨‖(f₁ + f₂) 1‖ + 1, by positivity, 0, fun g ↦ ?_⟩
    rw [Subsingleton.elim g 1, pow_zero, mul_one]; linarith
  obtain ⟨C₁, hC₁, k₁, hf₁⟩ := h₁; obtain ⟨C₂, hC₂, k₂, hf₂⟩ := h₂
  refine ⟨C₁ + C₂, add_pos hC₁ hC₂, max k₁ k₂, fun g ↦ ?_⟩
  have h1 := one_le_norm_add_norm_inv hn g
  calc ‖(f₁ + f₂) g‖ ≤ ‖f₁ g‖ + ‖f₂ g‖ := norm_add_le _ _
    _ ≤ C₁ * _ ^ k₁ + C₂ * _ ^ k₂ := add_le_add (hf₁ g) (hf₂ g)
    _ ≤ (C₁ + C₂) * _ ^ max k₁ k₂ := by
      rw [add_mul]; exact add_le_add
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (le_max_left _ _)) hC₁.le)
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (le_max_right _ _)) hC₂.le)

/-- Scalar multiples of moderate-growth functions on `GL (Fin n) ℝ` have moderate growth. -/
theorem hasModerateGrowth_smul (a : ℂ) {f : GL (Fin n) ℝ → ℂ} (h : HasModerateGrowth f) :
    HasModerateGrowth (a • f) := by
  obtain ⟨C, hC, k, hf⟩ := h
  refine ⟨(‖a‖ + 1) * C, mul_pos (by positivity) hC, k, fun g ↦ ?_⟩
  simpa only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_assoc] using mul_le_mul
    (by linarith [norm_nonneg a] : ‖a‖ ≤ ‖a‖ + 1) (hf g) (norm_nonneg _) (by positivity)

/-- Negations of moderate-growth functions on `GL (Fin n) ℝ` have moderate growth. -/
theorem hasModerateGrowth_neg {f : GL (Fin n) ℝ → ℂ} (h : HasModerateGrowth f) :
    HasModerateGrowth (-f) := by simpa using hasModerateGrowth_smul (-1 : ℂ) h

/-- Differences of moderate-growth functions on `GL (Fin n) ℝ` have moderate growth. -/
theorem hasModerateGrowth_sub {f₁ f₂ : GL (Fin n) ℝ → ℂ} (h₁ : HasModerateGrowth f₁)
    (h₂ : HasModerateGrowth f₂) : HasModerateGrowth (f₁ - f₂) := by
  rw [sub_eq_add_neg]; exact hasModerateGrowth_add h₁ (hasModerateGrowth_neg h₂)

/-- Products of moderate-growth functions on `GL (Fin n) ℝ` have moderate growth. -/
theorem hasModerateGrowth_mul {f₁ f₂ : GL (Fin n) ℝ → ℂ} (h₁ : HasModerateGrowth f₁)
    (h₂ : HasModerateGrowth f₂) : HasModerateGrowth (f₁ * f₂) := by
  obtain ⟨C₁, hC₁, k₁, hf₁⟩ := h₁; obtain ⟨C₂, hC₂, k₂, hf₂⟩ := h₂
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, k₁ + k₂, fun g ↦ ?_⟩
  let b := ‖(g : Matrix (Fin n) (Fin n) ℝ)‖ + ‖(g⁻¹ : Matrix (Fin n) (Fin n) ℝ)‖
  rw [Pi.mul_apply, norm_mul, pow_add,
    show C₁ * C₂ * (b ^ k₁ * b ^ k₂) = (C₁ * b ^ k₁) * (C₂ * b ^ k₂) by ring]
  exact mul_le_mul (hf₁ g) (hf₂ g) (norm_nonneg _) (by positivity)

private lemma hasModerateGrowth_comp_mul {f : GL (Fin n) ℝ → ℂ} (h : HasModerateGrowth f)
    (g₀ : GL (Fin n) ℝ) (φ : GL (Fin n) ℝ → GL (Fin n) ℝ)
    (hφ : ∀ g : GL (Fin n) ℝ,
      ‖(φ g : Matrix (Fin n) (Fin n) ℝ)‖ + ‖((φ g)⁻¹ : Matrix (Fin n) (Fin n) ℝ)‖ ≤
        (max ‖(g₀ : Matrix (Fin n) (Fin n) ℝ)‖ ‖(g₀⁻¹ : Matrix (Fin n) (Fin n) ℝ)‖ + 1) *
          (‖(g : Matrix (Fin n) (Fin n) ℝ)‖ + ‖(g⁻¹ : Matrix (Fin n) (Fin n) ℝ)‖)) :
    HasModerateGrowth (fun g ↦ f (φ g)) := by
  obtain ⟨C, hC, k, hf⟩ := h
  let M₀ := max ‖(g₀ : Matrix (Fin n) (Fin n) ℝ)‖ ‖(g₀⁻¹ : Matrix (Fin n) (Fin n) ℝ)‖ + 1
  refine ⟨C * M₀ ^ k, mul_pos hC (pow_pos (by positivity) _), k, fun g ↦ (hf (φ g)).trans ?_⟩
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hφ g) _) hC.le

/-- Right translation preserves moderate growth on `GL (Fin n) ℝ`. -/
theorem hasModerateGrowth_rightTranslate {f : GL (Fin n) ℝ → ℂ} (h : HasModerateGrowth f)
    (g₀ : GL (Fin n) ℝ) : HasModerateGrowth (fun g ↦ f (g * g₀)) := by
  refine hasModerateGrowth_comp_mul h g₀ (· * g₀) fun g ↦ ?_
  rw [← Matrix.coe_units_inv (g * g₀), _root_.mul_inv_rev, Units.val_mul, Units.val_mul,
    Matrix.coe_units_inv, Matrix.coe_units_inv]
  nlinarith [norm_mul_le (g : Matrix (Fin n) (Fin n) ℝ) (g₀ : Matrix (Fin n) (Fin n) ℝ),
    norm_mul_le (g₀⁻¹ : Matrix (Fin n) (Fin n) ℝ) (g⁻¹ : Matrix (Fin n) (Fin n) ℝ),
    le_max_left ‖(g₀ : Matrix (Fin n) (Fin n) ℝ)‖ ‖(g₀⁻¹ : Matrix (Fin n) (Fin n) ℝ)‖,
    le_max_right ‖(g₀ : Matrix (Fin n) (Fin n) ℝ)‖ ‖(g₀⁻¹ : Matrix (Fin n) (Fin n) ℝ)‖,
    norm_nonneg (g : Matrix (Fin n) (Fin n) ℝ), norm_nonneg (g⁻¹ : Matrix (Fin n) (Fin n) ℝ)]

/-- Left translation preserves moderate growth on `GL (Fin n) ℝ`. -/
theorem hasModerateGrowth_leftTranslate {f : GL (Fin n) ℝ → ℂ} (h : HasModerateGrowth f)
    (g₀ : GL (Fin n) ℝ) : HasModerateGrowth (fun g ↦ f (g₀ * g)) := by
  refine hasModerateGrowth_comp_mul h g₀ (g₀ * ·) fun g ↦ ?_
  rw [← Matrix.coe_units_inv (g₀ * g), _root_.mul_inv_rev, Units.val_mul, Units.val_mul,
    Matrix.coe_units_inv, Matrix.coe_units_inv]
  nlinarith [norm_mul_le (g₀ : Matrix (Fin n) (Fin n) ℝ) (g : Matrix (Fin n) (Fin n) ℝ),
    norm_mul_le (g⁻¹ : Matrix (Fin n) (Fin n) ℝ) (g₀⁻¹ : Matrix (Fin n) (Fin n) ℝ),
    le_max_left ‖(g₀ : Matrix (Fin n) (Fin n) ℝ)‖ ‖(g₀⁻¹ : Matrix (Fin n) (Fin n) ℝ)‖,
    le_max_right ‖(g₀ : Matrix (Fin n) (Fin n) ℝ)‖ ‖(g₀⁻¹ : Matrix (Fin n) (Fin n) ℝ)‖,
    norm_nonneg (g : Matrix (Fin n) (Fin n) ℝ), norm_nonneg (g⁻¹ : Matrix (Fin n) (Fin n) ℝ)]

/-- Diagonal scaling profile `r ↦ ∏_{j ≥ r} c_j` conjugating the standard unit character `ψ₁`
to `ψ_c`. -/
def whittakerScaleDiag (c : Fin (n - 1) → ℝ) (r : Fin n) : ℝ :=
  ∏ j : Fin (n - 1), if r.1 ≤ j.1 then c j else 1

/-- Definitional unfolding of `Matrix.GL.whittakerScaleDiag`. -/
theorem whittakerScaleDiag_def (c : Fin (n - 1) → ℝ) (r : Fin n) :
    whittakerScaleDiag c r = ∏ j : Fin (n - 1), if r.1 ≤ j.1 then c j else 1 := by
  rw [whittakerScaleDiag]

/-- Nonvanishing of `whittakerScaleDiag c r` whenever all components `c i` are nonzero. -/
theorem whittakerScaleDiag_ne_zero {c : Fin (n - 1) → ℝ} (hc : ∀ i, c i ≠ 0) (r : Fin n) :
    whittakerScaleDiag c r ≠ 0 := by
  rw [whittakerScaleDiag_def, Finset.prod_ne_zero_iff]
  intro j _; split_ifs <;> [exact hc j; exact one_ne_zero]

/-- Ratio recurrence along superdiagonal indices: `d_i = c_i * d_{i+1}`. -/
theorem whittakerScaleDiag_superDiag (c : Fin (n - 1) → ℝ) (i : Fin (n - 1)) :
    whittakerScaleDiag c (superDiagRow i) = c i * whittakerScaleDiag c (superDiagCol i) := by
  rw [whittakerScaleDiag_def, whittakerScaleDiag_def]
  simp only [superDiagRow_val, superDiagCol_val, Nat.add_one_le_iff]
  have hL := Finset.mul_prod_erase Finset.univ (fun j : Fin (n - 1) ↦
    if i.1 ≤ j.1 then c j else 1) (Finset.mem_univ i)
  have hR := Finset.mul_prod_erase Finset.univ (fun j : Fin (n - 1) ↦
    if i.1 < j.1 then c j else 1) (Finset.mem_univ i)
  simp only [le_refl, ↓reduceIte, lt_self_iff_false, one_mul] at hL hR
  rw [← hL, ← hR]; congr 1; refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hne : j.1 ≠ i.1 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
  simp [Nat.le_iff_lt_or_eq.trans (or_iff_left hne.symm)]

/-- Invertible diagonal matrix `a_c ∈ GL (Fin n) ℝ` implementing the Whittaker character
conjugation shift `Ξ_c`. -/
def whittakerScaleMatrix (c : Fin (n - 1) → ℝ) (hc : ∀ i, c i ≠ 0) : GL (Fin n) ℝ :=
  TauCeti.diagGL fun r ↦ Units.mk0 (whittakerScaleDiag c r) (whittakerScaleDiag_ne_zero hc r)

/-- Definitional unfolding of `Matrix.GL.whittakerScaleMatrix`. -/
theorem whittakerScaleMatrix_def (c : Fin (n - 1) → ℝ) (hc : ∀ i, c i ≠ 0) :
    whittakerScaleMatrix c hc = TauCeti.diagGL fun r ↦
      Units.mk0 (whittakerScaleDiag c r) (whittakerScaleDiag_ne_zero hc r) := by
  rw [whittakerScaleMatrix]

/-- Matrix coercion of `whittakerScaleMatrix c hc` as a diagonal matrix. -/
@[simp] theorem coe_whittakerScaleMatrix (c : Fin (n - 1) → ℝ) (hc : ∀ i, c i ≠ 0) :
    (whittakerScaleMatrix c hc : Matrix (Fin n) (Fin n) ℝ) =
      Matrix.diagonal (whittakerScaleDiag c) := by
  rw [whittakerScaleMatrix_def, TauCeti.diagGL_coe]; rfl

/-- Matrix coercion of the inverse `(whittakerScaleMatrix c hc)⁻¹`. -/
theorem coe_whittakerScaleMatrix_inv (c : Fin (n - 1) → ℝ) (hc : ∀ i, c i ≠ 0) :
    ((whittakerScaleMatrix c hc)⁻¹ : Matrix (Fin n) (Fin n) ℝ) =
      Matrix.diagonal fun r ↦ (whittakerScaleDiag c r)⁻¹ := by
  rw [← Matrix.coe_units_inv, whittakerScaleMatrix_def, ← map_inv, TauCeti.diagGL_coe]; rfl

private lemma diag_conj_mem_upperUnitriangular (d : Fin n → ℝ) (hd : ∀ r, d r ≠ 0)
    (a : GL (Fin n) ℝ) (ha : (a : Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal d)
    (hainv : ((a⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal fun r ↦ (d r)⁻¹)
    (x : TauCeti.upperUnitriangularGroup (Fin n) ℝ) :
    a * (x : GL (Fin n) ℝ) * a⁻¹ ∈ TauCeti.upperUnitriangularGroup (Fin n) ℝ := by
  rw [TauCeti.UpperUnitriangularGroup.mem_iff, Matrix.isUpperUnitriangular_def]
  have hmat : ((a * (x : GL (Fin n) ℝ) * a⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
      Matrix.diagonal d * ((x : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *
        Matrix.diagonal fun r ↦ (d r)⁻¹ := by rw [Units.val_mul, Units.val_mul, hainv, ha]
  rw [hmat]; refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩ <;>
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
  · rw [TauCeti.UpperUnitriangularGroup.isUpperTriangular x hij, mul_zero, zero_mul]
  · rw [TauCeti.UpperUnitriangularGroup.apply_diag, mul_one, mul_inv_cancel₀ (hd i)]

/-- Conjugation of `x ∈ N` by `whittakerScaleMatrix c hc` inside `N`. -/
def whittakerScaleConj (c : Fin (n - 1) → ℝ) (hc : ∀ i, c i ≠ 0)
    (x : TauCeti.upperUnitriangularGroup (Fin n) ℝ) :
    TauCeti.upperUnitriangularGroup (Fin n) ℝ :=
  ⟨whittakerScaleMatrix c hc * (x : GL (Fin n) ℝ) * (whittakerScaleMatrix c hc)⁻¹,
    diag_conj_mem_upperUnitriangular (whittakerScaleDiag c) (whittakerScaleDiag_ne_zero hc)
      (whittakerScaleMatrix c hc) (coe_whittakerScaleMatrix c hc)
      (by rw [Matrix.coe_units_inv, coe_whittakerScaleMatrix_inv]) x⟩

/-- Definitional unfolding of `Matrix.GL.whittakerScaleConj`. -/
theorem whittakerScaleConj_def (c : Fin (n - 1) → ℝ) (hc : ∀ i, c i ≠ 0)
    (x : TauCeti.upperUnitriangularGroup (Fin n) ℝ) :
    (whittakerScaleConj c hc x : GL (Fin n) ℝ) =
      whittakerScaleMatrix c hc * (x : GL (Fin n) ℝ) * (whittakerScaleMatrix c hc)⁻¹ := by
  rw [whittakerScaleConj]

/-- Conjugation by `whittakerScaleMatrix c hc` intertwines `ψ₁` with `ψ_c`. -/
theorem unipotentChar_ones_whittakerScaleConj (c : Fin (n - 1) → ℝ) (hc : ∀ i, c i ≠ 0)
    (x : TauCeti.upperUnitriangularGroup (Fin n) ℝ) :
    unipotentChar (fun _ ↦ 1) (whittakerScaleConj c hc x) = unipotentChar c x := by
  rw [unipotentChar_def, unipotentChar_def]; congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hentry : (((whittakerScaleConj c hc x : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)
      (superDiagRow i) (superDiagCol i)) = c i * (((x : GL (Fin n) ℝ) :
        Matrix (Fin n) (Fin n) ℝ) (superDiagRow i) (superDiagCol i)) := by
    rw [whittakerScaleConj_def, Units.val_mul, Units.val_mul, Matrix.coe_units_inv,
      coe_whittakerScaleMatrix_inv, coe_whittakerScaleMatrix, Matrix.mul_diagonal,
      Matrix.diagonal_mul, whittakerScaleDiag_superDiag]
    field_simp [whittakerScaleDiag_ne_zero hc (superDiagCol i)]
  rw [hentry]; push_cast; ring

section

attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup
attribute [local instance] Matrix.linftyOpTopologicalSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {ψ : TauCeti.upperUnitriangularGroup (Fin n) ℝ →* ℂˣ}

/-- The `ℂ`-submodule of smooth functions `f : SmoothFun n` satisfying left `(N, ψ)`-Whittaker
equivariance. -/
def whittakerSmoothSubmodule (n : ℕ)
    (ψ : TauCeti.upperUnitriangularGroup (Fin n) ℝ →* ℂˣ) : Submodule ℂ (SmoothFun n) where
  carrier := {f : SmoothFun n | IsWhittakerEquivariant ψ f}
  zero_mem' := isWhittakerEquivariant_zero ψ
  add_mem' h₁ h₂ := isWhittakerEquivariant_add h₁ h₂
  smul_mem' a _ h := fun x g ↦ by
    simp only [ContMDiffMap.complex_smul_apply]
    simpa [Pi.smul_apply, smul_eq_mul] using isWhittakerEquivariant_smul a h x g

/-- Definitional unfolding of `Matrix.GL.whittakerSmoothSubmodule` as a set. -/
theorem whittakerSmoothSubmodule_def (n : ℕ)
    (ψ : TauCeti.upperUnitriangularGroup (Fin n) ℝ →* ℂˣ) :
    (whittakerSmoothSubmodule n ψ : Set (SmoothFun n)) =
      {f : SmoothFun n | IsWhittakerEquivariant ψ f} := by rw [whittakerSmoothSubmodule]; rfl

/-- Membership characterization in `whittakerSmoothSubmodule n ψ`. -/
@[simp] theorem mem_whittakerSmoothSubmodule_iff {f : SmoothFun n} :
    f ∈ whittakerSmoothSubmodule n ψ ↔ IsWhittakerEquivariant ψ f := Iff.rfl

/-- `whittakerSmoothSubmodule n ψ` is stable under right translations. -/
theorem rightTranslate_mem_whittakerSmoothSubmodule {f : SmoothFun n}
    (hf : f ∈ whittakerSmoothSubmodule n ψ) (g₀ : GL (Fin n) ℝ) :
    rightTranslate g₀ f ∈ whittakerSmoothSubmodule n ψ := by
  rw [mem_whittakerSmoothSubmodule_iff] at hf ⊢
  exact fun x g ↦ by simpa only [rightTranslate_apply] using
    isWhittakerEquivariant_rightTranslate hf g₀ x g

/-- `whittakerSmoothSubmodule n ψ` is stable under real directional derivatives `rightLieOp`. -/
theorem rightLieOp_mem_whittakerSmoothSubmodule (X : Matrix (Fin n) (Fin n) ℝ) {f : SmoothFun n}
    (hf : f ∈ whittakerSmoothSubmodule n ψ) :
    rightLieOp n X f ∈ whittakerSmoothSubmodule n ψ := by
  rw [mem_whittakerSmoothSubmodule_iff] at hf ⊢
  intro x g; rw [rightLieOp_apply, rightLieOp_apply]
  exact isWhittakerEquivariant_rightLieDeriv X hf
    (fun h ↦ (hasDerivAt_rightLieDeriv X f h).differentiableAt) x g

/-- `whittakerSmoothSubmodule n ψ` is stable under complexified Lie operators `complexLieOp`. -/
theorem complexLieOp_mem_whittakerSmoothSubmodule (Z : Matrix (Fin n) (Fin n) ℂ) {f : SmoothFun n}
    (hf : f ∈ whittakerSmoothSubmodule n ψ) :
    complexLieOp n Z f ∈ whittakerSmoothSubmodule n ψ := by
  rw [complexLieOp_def, LinearMap.add_apply, LinearMap.smul_apply]
  exact Submodule.add_mem _ (rightLieOp_mem_whittakerSmoothSubmodule _ hf)
    (Submodule.smul_mem _ _ (rightLieOp_mem_whittakerSmoothSubmodule _ hf))

/-- `whittakerSmoothSubmodule n ψ` is stable under the universal enveloping action
`rightUEAAction`. -/
theorem rightUEAAction_mem_whittakerSmoothSubmodule
    (u : UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ)) {f : SmoothFun n}
    (hf : f ∈ whittakerSmoothSubmodule n ψ) :
    rightUEAAction n u f ∈ whittakerSmoothSubmodule n ψ := by
  induction u using TauCeti.UniversalEnvelopingAlgebra.induction_ι generalizing f with
  | ι Z => rw [rightUEAAction_ι]; exact complexLieOp_mem_whittakerSmoothSubmodule Z hf
  | algebraMap c => simpa [Module.algebraMap_end_apply] using Submodule.smul_mem _ c hf
  | add a b ha hb =>
    simpa only [map_add, LinearMap.add_apply] using Submodule.add_mem _ (ha hf) (hb hf)
  | mul a b ha hb => simpa only [map_mul, mul_apply_eq_comp] using ha (hb hf)

/-- The right-translation representation of `GL (Fin n) ℝ` on `whittakerSmoothSubmodule n ψ`. -/
def whittakerRightTranslateRep (n : ℕ) (ψ : TauCeti.upperUnitriangularGroup (Fin n) ℝ →* ℂˣ) :
    Representation ℂ (GL (Fin n) ℝ) (whittakerSmoothSubmodule n ψ) where
  toFun g₀ :=
    { toFun := fun f ↦ ⟨rightTranslate g₀ f.1, rightTranslate_mem_whittakerSmoothSubmodule f.2 g₀⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun c _ ↦ Subtype.ext (map_smul _ c _) }
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp [mul_assoc]

/-- Definitional unfolding of `Matrix.GL.whittakerRightTranslateRep`. -/
theorem whittakerRightTranslateRep_def (n : ℕ)
    (ψ : TauCeti.upperUnitriangularGroup (Fin n) ℝ →* ℂˣ) (g₀ : GL (Fin n) ℝ)
    (f : whittakerSmoothSubmodule n ψ) :
    (whittakerRightTranslateRep n ψ g₀ f : SmoothFun n) = rightTranslate g₀ f.1 := by
  rw [whittakerRightTranslateRep]; rfl

/-- Pointwise evaluation of `whittakerRightTranslateRep n ψ g₀ f`. -/
@[simp] theorem whittakerRightTranslateRep_apply (g₀ : GL (Fin n) ℝ)
    (f : whittakerSmoothSubmodule n ψ) (g : GL (Fin n) ℝ) :
    ((whittakerRightTranslateRep n ψ g₀ f : whittakerSmoothSubmodule n ψ) : SmoothFun n) g =
      f.1 (g * g₀) := by rw [whittakerRightTranslateRep_def, rightTranslate_apply]

private lemma leftTranslate_whittakerScale_mem {c : Fin (n - 1) → ℝ} (hc : ∀ i, c i ≠ 0)
    {f : SmoothFun n} (hf : f ∈ whittakerSmoothSubmodule n (unipotentCharHom (fun _ ↦ 1))) :
    leftTranslate (whittakerScaleMatrix c hc) f ∈
      whittakerSmoothSubmodule n (unipotentCharHom c) := by
  rw [mem_whittakerSmoothSubmodule_iff] at hf ⊢; intro x g
  rw [leftTranslate_apply, leftTranslate_apply,
    show whittakerScaleMatrix c hc * ((x : GL (Fin n) ℝ) * g) =
      (whittakerScaleConj c hc x : GL (Fin n) ℝ) * (whittakerScaleMatrix c hc * g) by
      rw [whittakerScaleConj_def]; group,
    hf, coe_unipotentCharHom, coe_unipotentCharHom, unipotentChar_ones_whittakerScaleConj]

private lemma leftTranslate_whittakerScale_inv_mem {c : Fin (n - 1) → ℝ} (hc : ∀ i, c i ≠ 0)
    {f : SmoothFun n} (hf : f ∈ whittakerSmoothSubmodule n (unipotentCharHom c)) :
    leftTranslate (whittakerScaleMatrix c hc)⁻¹ f ∈
      whittakerSmoothSubmodule n (unipotentCharHom (fun _ ↦ 1)) := by
  rw [mem_whittakerSmoothSubmodule_iff] at hf ⊢; intro x g
  rw [leftTranslate_apply, leftTranslate_apply]
  let x' : TauCeti.upperUnitriangularGroup (Fin n) ℝ :=
    ⟨(whittakerScaleMatrix c hc)⁻¹ * (x : GL (Fin n) ℝ) * whittakerScaleMatrix c hc,
      diag_conj_mem_upperUnitriangular (fun r ↦ (whittakerScaleDiag c r)⁻¹)
        (fun r ↦ inv_ne_zero (whittakerScaleDiag_ne_zero hc r)) (whittakerScaleMatrix c hc)⁻¹
        (by rw [Matrix.coe_units_inv, coe_whittakerScaleMatrix_inv])
        (by simp only [inv_inv, coe_whittakerScaleMatrix]) x⟩
  have hconj : whittakerScaleConj c hc x' = x :=
    Subtype.ext (Units.ext (by simp [whittakerScaleConj_def, x', mul_assoc]))
  rw [show (whittakerScaleMatrix c hc)⁻¹ * ((x : GL (Fin n) ℝ) * g) =
    (x' : GL (Fin n) ℝ) * ((whittakerScaleMatrix c hc)⁻¹ * g) by simp [x', mul_assoc],
    hf x', coe_unipotentCharHom, coe_unipotentCharHom,
    ← unipotentChar_ones_whittakerScaleConj c hc x', hconj]

/-- Diagonal character-shift isomorphism `Ξ_c` between smooth Whittaker spaces for `ψ₁` and
`ψ_c` (`∀ i, c i ≠ 0`), acting by left translation by `whittakerScaleMatrix c hc`. -/
def whittakerScaleEquiv (c : Fin (n - 1) → ℝ) (hc : ∀ i, c i ≠ 0) :
    whittakerSmoothSubmodule n (unipotentCharHom (fun _ ↦ 1)) ≃ₗ[ℂ]
      whittakerSmoothSubmodule n (unipotentCharHom c) where
  toFun f :=
    ⟨leftTranslate (whittakerScaleMatrix c hc) f.1, leftTranslate_whittakerScale_mem hc f.2⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' a _ := Subtype.ext (map_smul _ a _)
  invFun f :=
    ⟨leftTranslate (whittakerScaleMatrix c hc)⁻¹ f.1, leftTranslate_whittakerScale_inv_mem hc f.2⟩
  left_inv _ := Subtype.ext (by ext; simp [← mul_assoc])
  right_inv _ := Subtype.ext (by ext; simp [← mul_assoc])

/-- Definitional unfolding of `Matrix.GL.whittakerScaleEquiv`. -/
theorem whittakerScaleEquiv_def (c : Fin (n - 1) → ℝ) (hc : ∀ i, c i ≠ 0)
    (f : whittakerSmoothSubmodule n (unipotentCharHom (fun _ ↦ 1))) :
    (whittakerScaleEquiv c hc f : SmoothFun n) =
      leftTranslate (whittakerScaleMatrix c hc) f.1 := by rw [whittakerScaleEquiv]; rfl

/-- Pointwise evaluation of `whittakerScaleEquiv c hc f`. -/
@[simp] theorem whittakerScaleEquiv_apply (c : Fin (n - 1) → ℝ) (hc : ∀ i, c i ≠ 0)
    (f : whittakerSmoothSubmodule n (unipotentCharHom (fun _ ↦ 1))) (g : GL (Fin n) ℝ) :
    ((whittakerScaleEquiv c hc f : whittakerSmoothSubmodule n (unipotentCharHom c)) :
        SmoothFun n) g = f.1 (whittakerScaleMatrix c hc * g) := by
  rw [whittakerScaleEquiv_def, leftTranslate_apply]

/-- Pointwise evaluation of `(whittakerScaleEquiv c hc).symm f`. -/
@[simp] theorem whittakerScaleEquiv_symm_apply (c : Fin (n - 1) → ℝ) (hc : ∀ i, c i ≠ 0)
    (f : whittakerSmoothSubmodule n (unipotentCharHom c)) (g : GL (Fin n) ℝ) :
    (((whittakerScaleEquiv c hc).symm f :
        whittakerSmoothSubmodule n (unipotentCharHom (fun _ ↦ 1))) : SmoothFun n) g =
      f.1 ((whittakerScaleMatrix c hc)⁻¹ * g) := by rw [whittakerScaleEquiv]; simp

/-- `whittakerScaleEquiv c hc` intertwines right translations. -/
theorem whittakerScaleEquiv_rightTranslate (c : Fin (n - 1) → ℝ) (hc : ∀ i, c i ≠ 0)
    (g₀ : GL (Fin n) ℝ) (f : whittakerSmoothSubmodule n (unipotentCharHom (fun _ ↦ 1))) :
    (whittakerScaleEquiv c hc
        (whittakerRightTranslateRep n (unipotentCharHom (fun _ ↦ 1)) g₀ f) : SmoothFun n) =
      (whittakerRightTranslateRep n (unipotentCharHom c) g₀ (whittakerScaleEquiv c hc f) :
        SmoothFun n) := by ext; simp [mul_assoc]

/-- `whittakerScaleEquiv c hc` intertwines the universal enveloping action `rightUEAAction`. -/
theorem whittakerScaleEquiv_rightUEAAction (c : Fin (n - 1) → ℝ) (hc : ∀ i, c i ≠ 0)
    (u : UniversalEnvelopingAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ))
    (f : whittakerSmoothSubmodule n (unipotentCharHom (fun _ ↦ 1))) :
    (whittakerScaleEquiv c hc ⟨rightUEAAction n u f.1,
        rightUEAAction_mem_whittakerSmoothSubmodule u f.2⟩ : SmoothFun n) =
      rightUEAAction n u (whittakerScaleEquiv c hc f : SmoothFun n) :=
  (rightUEAAction_apply_comp_leftTranslate (whittakerScaleMatrix c hc) u f.1).symm

/-- `whittakerScaleEquiv c hc` preserves moderate growth. -/
theorem hasModerateGrowth_whittakerScaleEquiv (c : Fin (n - 1) → ℝ) (hc : ∀ i, c i ≠ 0)
    (f : whittakerSmoothSubmodule n (unipotentCharHom (fun _ ↦ 1)))
    (hf : HasModerateGrowth (f.1 : GL (Fin n) ℝ → ℂ)) :
    HasModerateGrowth ((whittakerScaleEquiv c hc f : SmoothFun n) : GL (Fin n) ℝ → ℂ) := by
  simpa only [show ((whittakerScaleEquiv c hc f : SmoothFun n) : GL (Fin n) ℝ → ℂ) =
    fun g ↦ f.1 (whittakerScaleMatrix c hc * g) from
      funext fun g ↦ whittakerScaleEquiv_apply c hc f g] using
    hasModerateGrowth_leftTranslate hf (whittakerScaleMatrix c hc)

end

end Matrix.GL
